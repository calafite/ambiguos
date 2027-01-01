# Command line and REPL

From a checkout, run any command below as `cabal run ambiguos -- <arguments>`.

| Command | Description |
| :--- | :--- |
| `ambiguos [file.amb]` | Start the REPL, loading and checking `file.amb` first if given |
| `ambiguos check [--core] [--trust] <file.amb>...` | Check files and their imports |
| `ambiguos run <file.amb>` | Check a file and execute `main :: IO a` in the interpreter |
| `ambiguos compile <file.amb> [-o out] [--emit-...]` | Compile `main :: IO a` to a native executable |
| `ambiguos format <file.amb>` | Print the formatted source to standard output |
| `ambiguos --help` | Print a summary of the commands |

A file does not import the prelude by itself; see the start of the
[language tour](language.md#tour).

## check

```sh
ambiguos check prelude.amb bindings.amb filter.amb chuddy.amb
ambiguos check --trust program.amb
```

Every command that checks a program runs both the elaborator and the
[independent Core](trusted-core.md), so they all refuse the same programs.

- `--core` adds the words `core verified` to the answer. It does not check more.
- `--trust` prints the [trust footprint](trusted-core.md#trust-footprint): the
  axioms, partial definitions and `byRun` facts that the file depends on.

The exit status is nonzero if any file is refused.

### The Core step budget

The Core may spend 10000 steps on one comparison, and a check that runs out is an
error. `--core-steps <n>` raises the limit for any command that checks a program,
including the REPL, and may stand before or after the file:

```sh
ambiguos check --core-steps 1000000 paper/benchmarks/bench_prime_kernel.amb
```

A larger budget lets the Core look for longer. It never accepts an unfinished check.

## compile

```sh
ambiguos compile program.amb -o program
./program
```

The program must have no unsolved goals. The default target links an executable
with `clang -O2` and the C runtime, so `clang` must be installed. Without `-o`, the
output is named after the input file.

| Flag | Output |
| :--- | :--- |
| `--emit-exe` | Native executable (the default) |
| `--emit-ll` | LLVM 21 IR for `main` |
| `--emit-lir` | Erased intermediate representation |
| `--emit-lcnf` | The program in A-normal form (LCNF) |
| `--emit-closed-lcnf` | LCNF after closure conversion |

The textual stages are deterministic. They are described in
[architecture.md](architecture.md#native-compilation).

When the binary is called directly from `dist-newstyle`, it finds the runtime
sources only if the working directory is the repository root.

## format

`format` respects declared operator fixities, and its output parses back to the
same syntax tree, including explicit `{e}` and `{{e}}` arguments. Comments are not part
of the syntax tree, so **formatting drops them**.

## REPL

| Command | Alias | Description |
| :--- | :--- | :--- |
| `<name> = <term>` | — | Typecheck, infer/generalise type, and bind a global definition. |
| `<name> :: <type> = <term>` | — | Typecheck against an explicit signature and bind a global definition. |
| `<expr>` | — | Infer the normalised type of `<expr>` and evaluate it to normal form. |
| `:load <file>` | `:l` | Reset context, then load and verify `<file>`. |
| `:add <file>` | `:a` | Load and verify `<file>`, layering definitions onto the current context. |
| `:reload` | `:r` | Reload the most recently loaded file from an empty context. |
| `:type <expr>` | `:t` | Synthesize and display the normalised type of `<expr>`. |
| `:info <ident>` | `:i` | Show signature, definition, or constructor summary for `<ident>`. |
| `:browse` | `:env` | List all data types and symbols currently in scope with their types. |
| `:goals` | — | Re-print unsolved goals from the most recent statement. |
| `:hole [name]` | — | Inspect a specific hole (`?name` or numeric id) or all unsolved goals. |
| `:split <var> [?hole]` | — | Type-directed case split on `<var>` in a goal, omitting impossible branches. |
| `:set +implicits \| -implicits` | — | Show or hide implicit `{...}` and instance `{{...}}` arguments in output. |
| `:paste` | — | Enter multi-line paste mode (finish with an empty line or `Ctrl-D`). |
| `:!<command>` | — | Execute a system shell command. |
| `:help` | `:?` | Show summary of REPL commands and statement forms. |
| `quit` | — | Exit the interactive session. |

The prompt also accepts declarations, and completes names with the Tab key. The REPL
shows a proof as it stands and does not run it. An expression that contains a
`case` without an explicit motive inside an unannotated lambda is rejected, because
the Core cannot read it.
