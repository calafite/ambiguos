# 03 — Value Representation, Perceus RC, LLVM 21 Codegen & `amb_rts.c`

## 1. 64-Bit Value Representation & Tagging Scheme

Every `RBoxed` value (`AmbVal`, represented as `ptr` or `i64` in LLVM and `uintptr_t` in C99) uses **low-bit pointer tagging** tailored to 64-bit aligned heap allocations (`malloc` / `amb_alloc` guarantees 8-byte alignment, so heap pointer bits `2..0` are always `000`):

| Low Bits (`val & 3`) | Encoding | Meaning | Heap Alloc? |
| :--- | :--- | :--- | :---: |
| **`0b00`** (`val != 0`) | Raw 64-bit `AmbObj*` pointer | Boxed heap object (`CON`, `PAP`, `FLOAT`, `BIGINT`, `STRING`, `ARRAY`) | Yes |
| **`0b01`** or **`0b11`** (`(val & 1) == 1`) | `(int64_t)n << 1 \| 1` | **63-bit signed fixnum** (`[-2^62, 2^62 - 1]`); untagged via `(int64_t)v >> 1` | **No** |
| **`0b10`** (`(val & 3) == 2`) | `(payload << 8) \| (subkind << 2) \| 2` | Immediate scalar / nullary ctor / erased token: | **No** |
| — `subkind == 0` | `(tag << 8) \| 0x02` | **Nullary constructor** (`tag ∈ 0..65535`: `Unit`, `False`, `True`, `Zero`, `Nothing`, `[]`, `LT`...) | **No** |
| — `subkind == 1` | `((uint32_t)cp << 8) \| 0x06` | **`Char`** (21-bit Unicode codepoint `0..0x10FFFF`) | **No** |
| — `subkind == 2` | `0x0A` (`10`) | **`□` (`AMB_ERASED_UNIT`)** — erased type, proof, or world token | **No** |

**Key Payoffs**:
- Dereferencing any heap pointer requires **zero untagging shift/mask** (`(val & 3) == 0` directly points to `AmbObj`).
- `Int`, `Char`, `Bool`, `Ordering`, `Zero`, `Nothing`, `[]`, `Unit` fit in a single 64-bit register with **zero `malloc` calls and zero Perceus `inc`/`dec` traffic** (`amb_inc`/`amb_dec` return immediately on `(v & 3) != 0`!).
- `Int` arithmetic uses hardware 63-bit overflow detection and promotes seamlessly to `AMB_KIND_BIGINT` on overflow (preserving `AST.Literal (LitInt Integer)` arbitrary-precision semantics).

---

## 2. Heap Object Header & Layouts (`rts/amb_rts.h`)

All heap-allocated objects share a compact **8-byte header**:

```c
typedef uintptr_t AmbVal;

typedef enum {
    AMB_KIND_CON     = 0,  // Data constructor with num_ptrs AmbVal fields + trailing raw bytes
    AMB_KIND_PAP     = 1,  // Partial application / closure
    AMB_KIND_FLOAT   = 2,  // Boxed IEEE 754 double (when not unboxed by M7)
    AMB_KIND_BIGINT  = 3,  // Arbitrary-precision signed limb integer
    AMB_KIND_STRING  = 4,  // Immutable UTF-8 string (List Char compatible!)
    AMB_KIND_ARRAY   = 5   // CoW array of AmbVal (M8)
} AmbKind;

#define AMB_RC_IMMORTAL UINT32_MAX

typedef struct {
    uint32_t rc;           // 1 = unique; >1 = shared; UINT32_MAX = static immortal (.rodata)
    uint16_t tag;          // Constructor tag (0..65535)
    uint8_t  kind;         // AmbKind
    uint8_t  num_ptrs;     // Number of leading AmbVal fields traced by amb_dec
} AmbObj;
```

### 2.1 Concrete Subtype Layouts
1. **`AmbCon` (`AMB_KIND_CON`)**: `AmbObj hdr; AmbVal fields[];` (followed by optional raw scalar bytes if unboxed fields are packed). `hdr.tag = ctorIndex`, `hdr.num_ptrs = ctorArity`.
2. **`AmbPap` (`AMB_KIND_PAP`)**:
   ```c
   typedef struct {
       AmbObj hdr;         // kind = AMB_KIND_PAP, num_ptrs = n_captured
       void*  fn_clos;     // Slow-entry wrapper `AmbVal (*)(AmbObj* pap, AmbVal arg)` (or multi-arg dispatch)
       void*  fn_fast;     // Direct `@fn_fast` pointer
       uint16_t arity;     // Total runtime arity of fn_fast
       uint16_t n_args;    // Number of captured arguments currently stored
       AmbVal args[];      // Flexible array: n_args AmbVal slots
   } AmbPap;
   ```
   *(Note: Since `hdr.num_ptrs` is a `uint8_t`, `n_args <= 255`; if a closure captures $> 255$ fields, `amb_dec` reads `pap->n_args` directly when `hdr.kind == AMB_KIND_PAP`!)*
3. **`AmbFloat` (`AMB_KIND_FLOAT`)**: `AmbObj hdr; double value;` (`num_ptrs = 0`). Static float constants can sit in `.rodata` with `rc = AMB_RC_IMMORTAL`.
4. **`AmbBigInt` (`AMB_KIND_BIGINT`)**: `AmbObj hdr; int32_t sign_len; uint64_t limbs[];` (`num_ptrs = 0`, `|sign_len|` = limb count, sign encoded in sign bit). Pure C99 64-bit limb arithmetic (~180 LOC in `amb_rts.c`) needs zero external GMP dependency.
5. **`AmbString` (`AMB_KIND_STRING`) — `List Char` Interoperability**:
   ```c
   typedef struct {
       AmbObj hdr;         // kind = AMB_KIND_STRING, num_ptrs = 0
                           // CRITICAL: hdr.tag = 0 if byte_len == 0, else hdr.tag = 1 !
       uint64_t byte_len;  // UTF-8 byte length
       uint64_t char_len;  // Cached Unicode codepoint count
       const char* data;   // Points into .rodata (if slice/literal) or trailing inline bytes
       AmbObj* owner;      // Optional backing AmbString kept alive by slice (NULL for static/self-owned)
   } AmbString;
   ```
   - **Why `hdr.tag = (byte_len == 0 ? 0 : 1)` solves `List Char` duality**:
     - Empty `""` lowers to immediate `[]` (`tag 0` immediate `0x02`), OR if an empty `AmbString` slice exists, `hdr.tag == 0`!
     - Any non-empty `AmbString` has `hdr.tag == 1` — the **exact same constructor tag as `(:)` (`Cons`)**!
     - Therefore, polymorphic `List a` functions (`length`, `map`, `filter`, `reverse`) testing `tag == 0` vs `tag == 1` work in **$O(1)$ with zero extra tag branch** even when given `"hello"`!
     - Only when projecting field `0` (`head`) or field `1` (`tail`) inside a `List` `(:)` branch, the helper `amb_list_proj_head(v)` / `amb_list_proj_tail(v)` checks `if (obj->kind == AMB_KIND_STRING)` (inline fast check) and decodes 1 UTF-8 `Char` (`head`) + returns an $O(1)$ UTF-8 `AmbString` slice (`tail`, `owner`-refcounted; `""` returns immediate `[]`)!
     - And every `String`-consuming `PrimOp` (`StringAppend`, `StringLength`, `IOPutStrLn`, etc.) accepts *both* `AMB_KIND_STRING` *and* `Cons`/`Nil` lists of `Char` (matching `Evaluation.Primitive.valueToText`).
     - Static string literals emit directly into `.rodata` with `rc = AMB_RC_IMMORTAL`, requiring **zero heap allocation**.

---

## 3. Perceus Reference Counting, Borrow Inference & `reset`/`reuse` (M5)

### 3.1 Ownership & Calling Convention Rules
Every `RBoxed` parameter and return value follows strict Perceus ownership:
- **Owned (`paramBorrowed = False`)**: The callee receives ownership of one reference count (`+1`) and is responsible for consuming or `dec`-ing it before returning. Return values are always **owned** (`+1`).
- **Borrowed (`paramBorrowed = True`)**: The caller retains ownership across the call; the callee may read/match fields without `dec`-ing the borrowed argument, and must `inc` a field only if it escapes into a return value, constructor, closure, or owned call argument!
- **Scalar/Immediate/Immortal fast path**:
  ```c
  static inline void amb_inc(AmbVal v) {
      if ((v & 3) == 0 && v != 0) {
          AmbObj* o = (AmbObj*)v;
          if (o->rc != AMB_RC_IMMORTAL) o->rc++;
      }
  }
  static inline void amb_dec(AmbVal v) {
      if ((v & 3) == 0 && v != 0) {
          AmbObj* o = (AmbObj*)v;
          if (o->rc != AMB_RC_IMMORTAL && --o->rc == 0) amb_free_slow(o);
      }
  }
  ```
  Single-threaded non-atomic `++` / `--` keeps RC overhead to 2–3 predicted instructions on hot paths.

### 3.2 Backward Liveness & RC Insertion Algorithm (`src/Compiler/Perceus.hs`)
Operating top-down / bottom-up on `LCNF` `Code` with explicit ownership environments:
1. Compute the live-variable set `LiveOut` at every program point.
2. **At variable uses** (arguments to `LValApp`, `LValDirect` owned params, `LValCtor`, `LValPap`, `CReturn`, `CJump` owned params):
   - If `v` is needed again in `LiveOut` (i.e. NOT its last use), emit `inc v` before the operation; otherwise transfer ownership (`move`) with **zero `inc` and zero `dec`**!
   - If `v` is a **borrowed** variable being passed to an **owned** slot or returned, always emit `inc v`.
3. **At earliest dead points**:
   - Whenever an owned bound variable `x` (parameter, `CLet` result, or `AltCtor` field) is NOT live in a branch (`x ∉ LiveIn(branch)`), emit `dec x` immediately at branch entry (never hold dead heap graphs across recursive calls!).
4. **At `CCase` projections**:
   - Scrutinizing a borrowed `x` projects fields as borrowed (`proj` needs no `inc` unless a field escapes).
   - Scrutinizing an owned `x` at its last use opens a **`reset`/`reuse` window**!

### 3.3 Interprocedural Borrow Inference
Iterate to a fixed point over each mutually recursive SCC of `FunDecl`s:
- Initialize all `RBoxed` parameters as `paramBorrowed = True`.
- Scan `funBody`: mark parameter `p` as **Owned (`False`)** if `p` is:
  - Returned directly (`CReturn (AVar p)`),
  - Stored in a constructor or PAP (`LValCtor`, `LValPap`),
  - Passed to an Owned parameter of a callee,
  - Passed to an unknown closure (`LValApp`), OR
  - Target of `LValReset p` (needs unique ownership to mutate in place).
- Repeat until no parameter changes within the SCC.
- **Payoff**: Functions like `length`, `listEq`, `natEq`, `vhead`, `head`, `StringLength`, and dictionary projections automatically infer `@borrowed` parameters and execute with **zero `inc`/`dec` instructions**!

### 3.4 `reset` / `reuse` — Functional But In-Place (FBIP) Mutation
Consider `map` (`prelude.amb:403-405`):
```haskell
map f (x : xs) = f x : map f xs
```
In `Perceus.hs`:
1. In the `AltCtor (:)` branch, `xs_cell` (owned, last use!) is scrutinized to bind `x` and `xs`, and the branch allocates a `Ctor (:)` of size 2 fields (`num_ptrs = 2`).
2. `Perceus` emits:
   ```text
   AltCtor (:) [x, xs] ->
     inc x; inc xs;                  // keep fields alive before resetting container
     let rtok = reset xs_cell        // if rc == 1: keeps block (sets fields safe) & returns ptr;
                                     // else: decs xs_cell and returns NULL!
     let fx   = app f [x]
     let fxs  = direct @map_fast [f, xs]
     let cell = reuse rtok (:) [fx, fxs]   // if rtok != NULL: writes tag=1, fx, fxs in place!
     return cell
   ```
3. **Exact `amb_reset` / `amb_reuse` Contract (`amb_rts.c`)**:
   - `AmbVal amb_reset(AmbObj* obj, uint8_t min_ptrs)`:
     - If `(obj & 3) != 0 || obj == 0` → return `0`.
     - If `obj->rc == 1 && obj->kind == AMB_KIND_CON && obj->num_ptrs >= min_ptrs` → return `(AmbVal)obj` (**unique! reuse in place with zero `malloc`/`free`!** Note: `AMB_KIND_STRING` and `AMB_RC_IMMORTAL` fail this check cleanly and return `0`!).
     - Otherwise (`rc > 1` or `AMB_KIND_STRING` or `IMMORTAL`) → `amb_dec((AmbVal)obj)` and return `0`.
   - `AmbVal amb_reuse(AmbVal tok, uint16_t tag, uint8_t num_ptrs)`:
     - If `tok != 0`: reset `((AmbObj*)tok)->tag = tag; ((AmbObj*)tok)->num_ptrs = num_ptrs;` and return `tok`.
     - Else: `amb_alloc_con(tag, num_ptrs)` (`rc = 1`).
   - Result: `map`, `filter`, `vmap`, and balanced-tree updates mutate unique cells **100% in place** (`reuse_hits == length xs`) while remaining pure when shared!

---

## 4. Textual LLVM 21 Opaque-Pointer (`ptr`) Codegen (`src/Compiler/Codegen/LLVM.hs`)

### 4.1 LLVM Conventions
- **Header**: `target datalayout` / `target triple` auto-probed from `clang -print-effective-triple` (e.g., `x86_64-unknown-linux-gnu`), LLVM 21 opaque pointers (`ptr` everywhere, **no** typed `i8*` or `bitcast`).
- **Calling Conventions**:
  - Top-level `@amb_<name>_fast(...)`: `define fastcc i64 @amb_map_fast(i64 %f, i64 %xs)` (or `ptr` / `i64` uniformly: using `i64` for `AmbVal` and `ptr` for raw RTS pointers avoids `inttoptr`/`ptrtoint` except at heap dereference!).
  - Slow closure wrapper `@amb_<name>_clos(ptr %pap, i64 %arg)` uses `ccc` or `fastcc` consistently with `amb_apply1`.
  - Self-tail-calls lower to `br label %loop_hdr` + `phi`. Mutual tail calls (`isEvenNat`/`isOddNat`) lower to `musttail call fastcc i64 @amb_isOddNat_fast(...)` followed immediately by `ret i64`.
- **Switch / Tag Dispatch**:
  - `CCase v alts` extracts tag inline:
    - If `(v & 3) == 2`: `tag = (v >> 8) & 0xffff` (immediate nullary ctor).
    - If `(v & 3) == 0`: `tag = load i16, ptr (getelementptr %AmbObj, ptr %p, i32 0, i32 1)`.
    - Dispatch via `switch i16 %tag, label %default [ i16 0, label %alt0  i16 1, label %alt1 ... ]`.

### 4.2 Mapping All 54 `PrimOp`s (`src/AST.hs`)

| `PrimOp` Group | Exact `AST.PrimOp` Constructors (54 Total) | LLVM 21 / `amb_rts.c` Lowering |
| :--- | :--- | :--- |
| **Int Arith (7)** | `IntAdd`, `IntSub`, `IntMul`, `IntNeg`, `IntDiv`, `IntMod`, `IntPow` | Fast inline `llvm.sadd/ssub/smul.with.overflow.i63` (on shifted `(a >> 1)` or tag-adjusted `a + (b ^ 1)` trick) spilling to `@amb_int_add/sub/mul/neg`; floored `div`/`mod` + `pow` call `@amb_int_div/mod/pow` (handling `BigInt`, `b == 0 -> 0`, `pow < 0 -> 0`). |
| **Int/Bool Cmp (7)** | `IntEq`, `IntNeq`, `IntLt`, `IntLe`, `IntGt`, `IntGe`, `BoolEq` | Inline fast path when `(a & 1) & (b & 1)`: single `icmp eq/ne/slt/sle/sgt/sge i64 %a, %b`, select `True (0x102)` / `False (0x02)`; fallback `@amb_int_cmp` if `BigInt`. `BoolEq` is single `icmp eq i64 %a, %b`. |
| **Loop Fold (1)** | `IntFold` | Lowered in `LIR` (`01-erasure-and-lir.md`) to tail `LLetRec` loop (zero RTS helper needed). |
| **Float Arith/Math (15)** | `FloatAdd`, `FloatSub`, `FloatMul`, `FloatDiv`, `FloatNeg`, `FloatEq`, `FloatLt`, `FloatLe`, `FloatGt`, `FloatGe`, `FloatSqrt`, `FloatSin`, `FloatCos`, `FloatExp`, `FloatLog` | Unbox `double` (`RF64` in M7, or load from `AmbFloat` in M4); `fadd/fsub/fmul/fdiv/fneg`, `fcmp oeq/olt/ole/ogt/oge`, and LLVM intrinsics `llvm.sqrt.f64`, `llvm.sin.f64`, `llvm.cos.f64`, `llvm.exp.f64`, `llvm.log.f64`. |
| **Conversions (4)** | `NatToInt`, `IntToFloat`, `FloatToInt`, `FloatTruncate` | `@amb_nat_to_int` (counts `Succ` chain -> fixnum/bigint); `sitofp i64 -> double` (or `@amb_bigint_to_double`); `@amb_float_to_int` (`round`/`trunc`, returning `0` on `NaN`/`Inf`). |
| **Char Ops (3)** | `CharEq`, `CharToInt`, `IntToChar` | `CharEq`: `icmp eq i64`; `CharToInt`: `lshr %c, 8` then fixnum tag; `IntToChar`: bounds check `0 <= n <= 0x10FFFF` (else `'\0'`), `(n << 8) | 0x06`. |
| **String Ops (10)** | `StringAppend`, `StringLength`, `StringEq`, `StringIndex`, `StringSlice`, `StringToList`, `ListToString`, `IntToString`, `FloatToString`, `CharToString` | `@amb_str_append`, `@amb_str_len`, `@amb_str_eq`, `@amb_str_index` (returns `Nothing` / `Just c`), `@amb_str_slice`, `@amb_str_to_list`, `@amb_list_to_str`, `@amb_int_to_str`, `@amb_float_to_str`, `@amb_char_to_str`. All accept both `AmbString` and `List Char`. |
| **IO Ops (7)** | `IOPure`, `IOBind`, `IOPutStr`, `IOPutStrLn`, `IOGetLine`, `IOReadFile`, `IOWriteFile` | `IOPure`/`IOBind` erased to world-token thunks in `LIR`; the 5 effectful ops call `@amb_io_putstr`, `@amb_io_putstrln`, `@amb_io_getline`, `@amb_io_readfile`, `@amb_io_writefile` taking `(args..., i64 %world)`. |

*(Count check: $7 + 7 + 1 + 15 + 4 + 3 + 10 + 7 = 54$ `PrimOp`s — 100% coverage of `src/AST.hs:70-80`.)*

---

## 5. `rts/amb_rts.c` API & Debug Instrumentation (`AMB_RTS_DEBUG=1`)

Core runtime functions exposed in `rts/amb_rts.h`:
- **Memory & Perceus**: `amb_alloc_con`, `amb_alloc_pap`, `amb_alloc_float`, `amb_inc`, `amb_dec`, `amb_free_slow`, `amb_reset`, `amb_reuse`, `amb_apply1(AmbVal fn, AmbVal a1)` .. `amb_apply4(...)`.
- **List/String Interop**: `amb_list_proj_head(AmbVal xs)`, `amb_list_proj_tail(AmbVal xs)`, plus the 10 string RTS primitives.
- **BigInt & Total Primitives**: `amb_int_add/sub/mul/div/mod/pow/neg/cmp`, `amb_nat_to_int`, `amb_float_to_int`, `amb_float_trunc`.
- **IO Entrypoint**: `amb_run_main(AmbVal (*entry_fn)(void))` (initializes RTS counters, executes `amb_apply1(entry_fn(), AMB_ERASED_UNIT)`, decrements result, and runs leak assertions if debug mode is active).
- **Debug Mode (`AMB_RTS_DEBUG=1` env var or `-DAMB_DEBUG` compile flag)**:
  - Tracks `live_objects`, `total_allocs`, `total_frees`, `reuse_hits`, `reuse_misses`.
  - Poisons freed slots with `0xDEADBEEFDEADBEEF` before `free` so any use-after-free fails loudly under ASan or tag check.
  - At process exit, if `live_objects != 0`, dumps remaining object tags/kinds and exits non-zero!
  - `AMB_RTS_FORCE_SHARE=1` forces `amb_reset` to treat objects as shared (`rc > 1`), exercising the slow allocation path deterministically on every test!
