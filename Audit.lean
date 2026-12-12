import ZFamily

#print ZTower.total
#print ZTower.Diff
#print ZTower.layer
#print ZTower.Zum
#print ZTower.Half
#print ZTower.QuasiPractical
#print ZTower.FiveSeven.base
#print ZTower.weight
#print ZTower.states
#print ZTower.checkBase

-- Band.lean
#print ZFamily.Band
#print ZFamily.Core
#check @ZFamily.Band.join
#print axioms ZFamily.Band.join
#check @ZFamily.sigma_extend
#print axioms ZFamily.sigma_extend
#check @ZFamily.Core.proper_parity
#print axioms ZFamily.Core.proper_parity
#check @ZFamily.Core.extend
#print axioms ZFamily.Core.extend

-- Coeff.lean
#check @ZFamily.total_product
#print axioms ZFamily.total_product
#check @ZFamily.diff_product
#print axioms ZFamily.diff_product

-- Cubic.lean
#check @ZFamily.sigma_cube_bound
#print axioms ZFamily.sigma_cube_bound
#check @ZFamily.maximal_extension
#print axioms ZFamily.maximal_extension
#check @ZFamily.practical_limit_cubic
#print axioms ZFamily.practical_limit_cubic

-- Examples.lean
#check @ZFamily.fiveSeven_core
#print axioms ZFamily.fiveSeven_core
#check @ZFamily.fiveSeven_ratio
#print axioms ZFamily.fiveSeven_ratio
#check @ZFamily.fiveSeven_limit
#print axioms ZFamily.fiveSeven_limit
#check @ZFamily.fiveSeven_safe
#print axioms ZFamily.fiveSeven_safe
#check @ZFamily.fiveSeven_size
#print axioms ZFamily.fiveSeven_size

#check @ZFamily.obstruction140
#print axioms ZFamily.obstruction140
#check @ZFamily.obstruction70
#print axioms ZFamily.obstruction70
#check @ZFamily.safe70
#print axioms ZFamily.safe70

-- Families.lean
#print ZFamily.Towers
#check @ZFamily.tower_cutoff
#print axioms ZFamily.tower_cutoff
#print ZFamily.quasiTest
#check @ZFamily.quasiTest_correct
#print axioms ZFamily.quasiTest_correct
#print ZFamily.checkFamily
#check @ZFamily.checkFamily_correct
#print axioms ZFamily.checkFamily_correct
#check @ZFamily.band_family_test
#print axioms ZFamily.band_family_test

-- Limit.lean
#check @ZFamily.Core.odd
#print axioms ZFamily.Core.odd
#check @ZFamily.Core.mass
#print axioms ZFamily.Core.mass
#check @ZFamily.Core.limit
#print axioms ZFamily.Core.limit

-- Practical.lean
#check @ZFamily.practical_full
#print axioms ZFamily.practical_full
#check @ZFamily.practical_extend
#print axioms ZFamily.practical_extend
#check @ZFamily.practical_limit
#print axioms ZFamily.practical_limit

-- Structure.lean
#print ZFamily.envelope
#check @ZFamily.le_envelope
#print axioms ZFamily.le_envelope
#check @ZFamily.envelope_spec
#print axioms ZFamily.envelope_spec
#check @ZFamily.practical_decomposition
#print axioms ZFamily.practical_decomposition
#print ZFamily.Candidate
#check @ZFamily.clark_iff
#print axioms ZFamily.clark_iff

-- Threshold.lean
#print ZFamily.OddBudget
#check @ZFamily.OddBudget.mono
#print axioms ZFamily.OddBudget.mono
#check @ZFamily.core_of_quasi
#print axioms ZFamily.core_of_quasi
#check @ZFamily.budget_of_balance
#print axioms ZFamily.budget_of_balance
#check @ZFamily.Core.balance
#print axioms ZFamily.Core.balance
#check @ZFamily.zum_budget
#print axioms ZFamily.zum_budget
#check @ZFamily.half_budget
#print axioms ZFamily.half_budget
#print ZFamily.width
#print ZFamily.peak
#check @ZFamily.width_spec
#print axioms ZFamily.width_spec
#check @ZFamily.peak_spec
#print axioms ZFamily.peak_spec
#check @ZFamily.width_iff
#print axioms ZFamily.width_iff
#check @ZFamily.peak_iff
#print axioms ZFamily.peak_iff
#check @ZFamily.peak_antitone
#print axioms ZFamily.peak_antitone
#check @ZFamily.peak_le_width
#print axioms ZFamily.peak_le_width
#check @ZFamily.zum_width
#print axioms ZFamily.zum_width
#check @ZFamily.half_peak
#print axioms ZFamily.half_peak
#check @ZFamily.Core.width_obstruction
#print axioms ZFamily.Core.width_obstruction
#check @ZFamily.counter_window
#print axioms ZFamily.counter_window
#check @ZFamily.counter_transfer
#print axioms ZFamily.counter_transfer
#check @ZFamily.threshold_test
#print axioms ZFamily.threshold_test
#check @ZFamily.width_finite
#print axioms ZFamily.width_finite
#check @ZFamily.width_pos_iff
#print axioms ZFamily.width_pos_iff
