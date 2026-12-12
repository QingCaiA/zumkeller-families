# Verification record

The [build record](build.txt), [complete clean build, declarations and kernel transcript](lean.txt), and [separate numerical cross-check](experiment.txt) were generated on 13 December 2026, using Windows, Lean 4.19.0 (commit `6caaee842e94`), Lake 5.0.0 and Python 3.12.14.

| Check | Result |
|---|---|
| Git dependency pins | 10 revisions matched, tracked files unmodified |
| Normal Lake build | `lake build ZFamily` exited 0 |
| Fresh objects | 10 modules of ZFamily including the root, 15 imported modules of ZTower, all built with warnings as errors |
| [Audit.lean](../Audit.lean) | 51 public theorem types and 51 corresponding `#print axioms` reports, plus definitions |
| [Replay.lean](../Replay.lean) | 552 constants checked, including 499 theorem constants |
| ZFamily share of replay | 252 constants including 233 theorem constants |
| Transitive axiom audit | Only `propext`, `Classical.choice` and `Quot.sound` allowed |
| [verify.py](../verify.py) | PASS |

The total count includes private proofs and automatically generated declarations. It does not count independent discoveries.

## Reproduce

Use a Git checkout, the [pinned toolchain](../lean-toolchain) on PATH, Git and Python 3.10 or later. The scripts use the Python standard library. Commands below run from the repository root. With an existing matching package cache, omit the cache download. On a completely fresh checkout, the first command obtains external packages and the mathlib cache, which can be large.

```sh
lake exe cache get
lake build ZFamily
python -X utf8 verify.py
python -X utf8 experiment.py
```

Use `python3` when appropriate. Set `LEAN_NUM_THREADS=1` to limit parallelism. Keep the checked-in [manifest](../lake-manifest.json) intact. The development build used an independent local copy of the already cached matching dependencies. The ordinary build log records the final incremental Lake invocation. The clean transcript contains the separate, exhaustive proof rebuild.

## What the checks establish

The verifier checks the pinned Git revisions and tracked files, screens source tokens, follows local imports and checks coverage of the public declarations. SHA-256 digests in the transcript use LF line endings. They cover the proof sources, build metadata and verification drivers. The experiment, prose and generated logs are outside this digest list.

The driver removes inherited `LEAN_PATH` and sets it to an empty output directory plus the pinned external package libraries, excluding the project and its tower dependency. It compiles the two libraries from source in dependency order with `-j1 -DwarningAsError=true`. The replay driver reads those objects as data, constructs an initial environment using only external imports and rejects local imports in that environment, pre-existing or duplicate names, missing dependencies, local axioms, quotient primitives, and unsafe or partial declarations. It passes the collected constants to Lean's `Environment.replay`, checks their presence after replay, then uses `CollectAxioms` on every declaration.

The trust boundary includes the Lean kernel and toolchain, the system running them and the pinned external mathlib packages. The extra replay uses the Lean kernel again. It does not rederive mathlib from foundational axioms or certify the priority review.

The two Boolean tests are transparent mathematical expressions. They use finite enumeration including powersets. No Lean proof imports computed answers from the Python experiment. [experiment.py](../experiment.py) compares subset-sum and coefficient calculations on the finite domain printed in its log. Agreement provides an implementation check only.
