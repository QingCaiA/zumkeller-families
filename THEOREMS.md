# Statement and proof map

All names below have prefix `ZFamily.`. See [Audit.lean](Audit.lean) for the statement list and [the transcript](verification/lean.txt) for the elaborated types, definitions and transitive axiom reports. The [Chinese research note](RESULTS.zh-CN.md) explains the notation and argument. The [prior-work report](PRIORITY.zh-CN.md) distinguishes new claims from components with precedents.

## Primary statements

| Source | Declaration | Quantifiers and conclusion |
|---|---|---|
| [Structure](ZFamily/Structure.lean#L72) | `clark_iff` | On all positive even integers, the conjecture is equivalent to the envelope inequality for all positive cofactors and all candidate widths. |
| [Families](ZFamily/Families.lean#L64) | `checkFamily_correct` | For every positive $b$, one Boolean is equivalent to the implication for every positive even $Q$-factor, every prime fresh for the product and every nonnegative exponent. |
| [Families](ZFamily/Families.lean#L79) | `band_family_test` | For every fixed $b,d>0$, bounded checks suffice for all coprime cores with $S\le d(R-a)$ and all fresh towers. |
| [Cubic](ZFamily/Cubic.lean#L205) | `practical_limit_cubic` | Every even positive $Q$-divisor of any failure satisfies the filtered count inequality. No coprimality needed. |
| [Limit](ZFamily/Limit.lean#L86) | `Core.limit` | For each coprime core, every positive rational lower bound $V/U$ on $(R-a)/S$ gives the displayed count requirement in the note. |
| [Threshold](ZFamily/Threshold.lean#L204) | `counter_window`, `counter_transfer`, `threshold_test` | Width and top minimum bound the range of possible failures, transport a failure to another admissible base and yield a sufficient test at the first feasible odd width. |
| [Examples](ZFamily/Examples.lean#L163) | `obstruction140`, `obstruction70`, `safe70` | Divisibility, large-prime counts and size for all possible failures in these classes. Each disjunct in `safe70` suffices for equivalence. |

## Supporting results and specializations

| Source | Declarations | Role |
|---|---|---|
| [Coeff](ZFamily/Coeff.lean#L72) | `total_product`, `diff_product` | Separate all divisor blocks of a coprime product for either convention and any signed target. |
| [Practical](ZFamily/Practical.lean#L51) | `practical_full`, `practical_extend` | Derive full coverage and classical absorption using quotient and remainder. |
| [Practical](ZFamily/Practical.lean#L106) | `practical_limit` | Simpler count estimate $5S<8\omega(b)$ via the previous square estimate. |
| [Cubic](ZFamily/Cubic.lean#L120) | `sigma_cube_bound`, `maximal_extension` | Cube estimate with weights advancing by three. Existence of a practical enlargement with a rough cofactor. |
| [Band](ZFamily/Band.lean#L37) | `Band.join`, `sigma_extend`, `Core.proper_parity`, `Core.extend` | Join two difference intervals, track parity and divisor sums, then absorb one whole prime power. |
| [Limit](ZFamily/Limit.lean#L10) | `Core.odd`, `Core.mass` | Even sum forces a proper balance. A failed top block demands a strict lower bound on the other blocks. |
| [Threshold](ZFamily/Threshold.lean#L22) | `OddBudget.mono`, `core_of_quasi`, `budget_of_balance`, `Core.balance` | Necessity for arbitrary coprime factors with even first factor, sufficiency with central coverage. |
| [Threshold](ZFamily/Threshold.lean#L96) | `zum_budget`, `half_budget` | Exact two-cap formulas on the positive even $Q$-part. |
| [Threshold](ZFamily/Threshold.lean#L140) | `width_spec`, `peak_spec`, `width_iff`, `peak_iff`, `peak_antitone`, `peak_le_width` | Minima, feasibility at odd bounds and monotonicity on the feasible range. |
| [Threshold](ZFamily/Threshold.lean#L170) | `zum_width`, `half_peak`, `Core.width_obstruction` | Translate to $W,T$ and locate the obstruction with gaps. |
| [Threshold](ZFamily/Threshold.lean#L267) | `width_finite`, `width_pos_iff` | An odd relation exists exactly for even $\sigma(b)$, with finite search bound. |
| [Structure](ZFamily/Structure.lean#L14) | `le_envelope`, `envelope_spec`, `practical_decomposition` | Realize the extremal base when it exists and decompose every positive even number. |
| [Families](ZFamily/Families.lean#L31) | `tower_cutoff`, `quasiTest_correct` | Filter the outer range even when the prime is not fresh. Check $Q$ by finite sets. |
| [Examples](ZFamily/Examples.lean#L34) | `fiveSeven_core`, `fiveSeven_ratio` | Use the previously proved two missing sums to obtain radius $S-10$ and the ratio $947/1767$ after the parity test. |
| [Examples](ZFamily/Examples.lean#L77) | `fiveSeven_limit`, `fiveSeven_safe`, `fiveSeven_size` | For $a=2\cdot5^{i+1}7^{j+1}$ and $\gcd(a,b)=1$, both actual exponents must be even in a failure. Count only sufficiently large prime factors of $b$. |

## External proof inputs

The dependency [zumkeller-towers at 292f68e](https://github.com/QingCaiA/zumkeller-towers/tree/292f68e8caa1d42c0e6a2aecfb0a7aeda193e256/ZTower) supplies the positive divisor conventions, `Diff`, `Zum`, `Half`, `QuasiPractical`, transfer, the fixed-base carry test `checkBase_correct`, `practical_divisor_bound`, `outside_mass`, `practical_prime_limit`, `FiveSeven.spectrum` and `FiveSeven.odd_sum`, among other lemmas. The verifier recompiles and replays its entire imported closure together with this project. These inputs are credited to that version.
