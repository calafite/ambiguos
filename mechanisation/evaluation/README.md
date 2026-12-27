# Evaluation of the certificate command on public theorems

author: Walter Linhares

created: 2026-12-27

modified: 2026-12-27

## Question

Tomar's study of native facts in public packages (data: doi:10.5281/zenodo.23818393, version 1.1.0) lists, for each fact which its converter
could not prove again, the constants which blocked it. In the runs on the corpus and on the random sample, the constant behind `while`
and `repeat` loops is among the obstacles of 264 facts and the only one listed for 61. We tried the command on these 61.
For 13 of them another run of the study lists a second constant, and no run proves any of them.

## Results

| facts | package and commit | Lean | least depth for the loop | outcome |
|---|---|---|---|---|
| 4 SHA-256 test vectors | `emberian/minidregg` at `307b13ea` | 4.30.0 | 52, 55, 63 and 63 | proved, for the translated statement |
| 1 insertion orders | `tejasvi/smale6-six-bodies-generic-v4` at `84bbcf27`, sections 3 to 5 | 4.35.0-rc3 | 6 | out of memory |
| 56 charts | the same, sections 6 to 9 | 4.35.0-rc3 | 16 or 31, for the inverse alone | stuck on a sort; out of memory with the converter of the study |

- The 56 chart facts are one statement for two lists of masses, two primes and fourteen charts.
- Every one of the 61 statements mentions a function which runs the loop. `#certify` keeps statements and so refuses them all;
  the attempts use the variant `#certify_translation`, or its search at a fixed depth.
- The chart facts sort lists by well-founded recursion, which the kernel does not compute even for two entries (`ChartParts.lean`). We also unrolled
  the loop first and gave the result to `kdecide` of the study, which handles the sort. All 56 then went over the memory limit.
- Limits: 3500 MB of memory and 600 seconds for each run, on a laptop with 8 GB.
- Theorems named `Probe` are ours. They show which part of a fact computes, and are not counted.

## Files

- `select_facts.py` reads the data of the study and writes `facts.tsv`, the 61 facts.
- `Depths.lean` defines `#depths`, which tries a theorem at the depths given.
- `Sha.lean`, `Order.lean` and `ChartParts.lean` hold the attempts, with their output in `results/`.
- `run_charts.py` measures the 56 chart facts, with the output in `results/charts.tsv`. Depth 256 was tried as well as the least depth.

## Running it again

Compile `LambdaP/Certify.lean` and `Depths.lean` with the toolchain of the package, build the module of the fact there, and put both on `LEAN_PATH`:

    ulimit -s unlimited
    lean -M 3500 --tstack=1000000 Sha.lean

The large stack is needed: with the usual one the kernel reports deep recursion before it uses the memory. `run_charts.py` also needs the library
`NativeTrust` of the study. For the SHA-256 vectors we compiled `Compiler/Sha256Vectors.lean` without its import of `Theory.AssertCompiled` and
without the four `#assert_compiled` lines, which need the rest of the package; its theorems are unchanged.
