[**По-русски**](README.ru.md) · [Papers and overview](../README.md)

# Replaying the computational proofs

## Five-player threshold with four or more resources

[New paper](../en/Sukhorukov-threshold.pdf) · [Separate guide](threshold/README.md) · [Expected output](threshold/expected.txt)

From `supplement/`, run `python3 -B threshold/run.py` with Python 3.10+ and its standard library. The runner checks the 38,913 leaves of the tree and four five-player examples. For the main example it verifies [all 15,360 moves](threshold/witnesses/main-all.csv) and confirms that every profile admits a profitable move. The full suite below also runs this check.

## Earlier paper on three resources

The [short paper](../en/Sukhorukov-short.pdf) explains why a counterexample for five players would satisfy one of the tested systems of inequalities. Each certificate records a derivation of a contradiction. The verifiers reconstruct the inputs and replay those derivations with exact arithmetic. Z3 was used during the search. No solver, network access or third-party Python packages are needed for replay.

## Quick start

Run the commands on this page **from `supplement/`**. Use Python 3.10 or later with assertions enabled. Leave `PYTHONOPTIMIZE` unset and omit `-O` and `-OO`. The full suite needs a C++17 compiler named `c++` on the search path and space for a temporary copy of this directory. The programs and machine-readable data are shared between the two languages.

```sh
python3 -B experiments/short1217/check_four.py
python3 -B run_checks.py --jobs 3
```

The first command is a standalone check of the four-resource counterexample. It enumerates 4,096 profiles with 18 possible deviations per profile. Its first output line is

```text
PASS 4096 profiles, 73728 moves, minimum 2/475
```

The second command runs the complete suite in a temporary directory, including the first check. It compares the deterministic outputs with the supplied reference files. Use `--jobs 1` to reduce simultaneous memory use. A successful run ends with

```text
PASS 103 certificates, 13345858 RUP clauses
All checks passed / Все проверки пройдены
```

## Five players on three resources

To inspect this proof separately, leave the traces compressed and run

```sh
python3 -B experiments/negative1215/all_five.py --list > cases.txt
python3 -B experiments/pivot1215/five_cover.py cases.txt
python3 -B experiments/negative1215/all_five.py --jobs 3
```

[The first program](experiments/negative1215/all_five.py) reconstructs the formulas. The list records the case, file, assertion count and SHA-256 digest. [The coverage check](experiments/pivot1215/five_cover.py) enumerates the expected families and matches their identifiers. The last command checks the 103 traces, including the exact arithmetic steps and the final empty clause. Compare the [list](experiments/negative1215/all_five-list.log) and [full log](experiments/negative1215/all_five.log). The three small `.lst` files preserve the order of the trace names used in the original computations.

| Family | Certificates | RUP clauses |
|---|---:|---:|
| `three` | 1 | 8,157 |
| `four` | 7 | 369,015 |
| `five` | 9 | 1,312,980 |
| `full` | 3 | 608,095 |
| `remaining` | 2 | 491,463 |
| `duel` | 22 | 595,606 |
| `dualtarget` | 20 | 3,374,545 |
| `combined` | 39 | 6,585,997 |
| **Total** | **103** | **13,345,858** |

RUP stands for reverse unit propagation. The checker temporarily assumes that every literal in the proposed clause is false. If unit propagation forces a contradiction, the clause follows. For an empty clause no temporary assumptions are needed. Repeated runs share the same [verification core](archive/before-2026-12-14/problems/three-resource-sharing/experiments/rank-extension/). Keep the `archive/` directory in place.

## Other checks

| Command | Scope |
|---|---|
| `python3 -B experiments/pivot1216/check_figures.py` | Numerical examples in the two figures of the full paper. |
| `python3 -B -m unittest discover -s experiments -v` | Four tests for the two-action construction, including ties. |
| `python3 -B experiments/pivot1215/two_paths.py` | Both finite comparison trees for the two distinguished players in the menu argument. |
| `python3 -B experiments/positive1216/two-min.py replay` | Two certificates for Theorem 5 of the full paper, totaling 118,251 RUP clauses. See the [reference output](experiments/positive1216/two-min/stdout.txt). |
| `python3 -B verify.py` | A weight-dispersion bound, the four-resource example, the alternative four-player argument for close rewards and the three-player fixed-background certificate. Running this command directly writes audit reports under `output/`. |

For the [separate five-player proof with three identical rows](../en/details/five-certificate.pdf), run

```sh
cd problems/three-resource-sharing/experiments/rank-extension
python3 -B proof-replay.py
python3 -B proof-controls.py
```

Compare the [recorded result](problems/three-resource-sharing/experiments/rank-extension/proof-result.json). The controls should reject all five deliberately corrupted variants. This separate trace and the two traces for Theorem 5 are outside the count of 103.

## What the checks establish

The finite proofs cover systems of necessary inequalities over real parameters. Their validity for the game also depends on the derivations, symmetries and case splits in the papers. Tests of examples and algorithms have the narrower scope stated in the table. The [Lean proofs](../lean/README.md) cover four and five players with three resources and four players with any finite number of resources at least four. Independent human expert review is pending. The unrestricted three-resource question for six or more players remains open in this work.
