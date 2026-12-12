import ZFamily.Coeff
import ZFamily.Practical
import ZFamily.Band

/-!
The two minima in this file refer only to weighted odd relations among
the divisors of b, independently of partitions on the other factor a.
-/

namespace ZFamily

open ZTower Finset

/-- All coefficients have bound S. The coefficient of b has extra bound T. -/
def OddBudget (b S T : ℕ) : Prop :=
  ∃ f : ℕ → ℤ,
    (∀ d ∈ b.divisors, Odd (f d) ∧ (f d).natAbs ≤ S) ∧
    (f b).natAbs ≤ T ∧ ∑ d ∈ b.divisors, (d : ℤ) * f d = 0

variable {a b c R S T U V : ℕ}

theorem OddBudget.mono (h : OddBudget b S T) (hS : S ≤ U) (hT : T ≤ V) :
    OddBudget b U V := by
  obtain ⟨f, hf, ht, hz⟩ := h
  exact ⟨f, fun d hd => ⟨(hf d hd).1, (hf d hd).2.trans hS⟩, ht.trans hT, hz⟩

private theorem band_of_interval {s : Finset ℕ} (h : ∀ y ≤ total s, ∃ t ⊆ s, total t = y) :
    Band s (total s) := by
  intro z hle hp
  obtain ⟨t, ht, he⟩ := h (((total s : ℤ) - z) / 2).toNat (by omega)
  exact ⟨t, ht, by omega⟩

theorem core_of_quasi (ha : 0 < a) (he : Even a) (hq : QuasiPractical a) :
    Core a (total a.divisors) := by
  have h := total_proper_add ha
  refine ⟨ha, he, by omega, le_rfl, rfl, band_of_interval (practical_full ha he hq), ?_⟩
  rw [show total a.divisors - a = total a.properDivisors by omega]
  exact band_of_interval hq

/-- No requirement on the subset sums of a is needed for necessity. -/
theorem budget_of_balance (ha : 0 < a) (he : Even a) (hb : 0 < b) (hc : a.Coprime b)
    (u : Bool) (hz : Diff (layer u (a*b)) 0) :
    Even (total a.divisors) ∨ OddBudget b (total a.divisors) (total (layer u a)) := by
  by_cases h : Even (total a.divisors)
  · exact Or.inl h
  have ho := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp h)
  obtain ⟨f, hf, hsum⟩ := (diff_product ha hb hc u 0).mp hz
  refine Or.inr ⟨f, ?_, ?_, hsum⟩
  · intro d hd
    have hfull : Diff a.divisors (f d) := by
      have hd' := hf d hd
      split at hd'
      · cases u
        · exact hd'
        · exact diff_transfer ha he hd'
      · exact hd'
    have := diff_bounds hfull
    obtain ⟨_, _, heq⟩ := hfull
    exact ⟨Int.odd_iff.mpr (by omega), by omega⟩
  · have ht := hf b (Nat.mem_divisors_self b hb.ne')
    rw [if_pos rfl] at ht
    have := diff_bounds ht
    omega

/-- Conversely, an available pair of central intervals suffices. -/
theorem Core.balance (h : Core a R) (hb : 0 < b) (hc : a.Coprime b) (u : Bool)
    (ok : Even (total a.divisors) ∨ OddBudget b R (if u then R - a else R)) :
    Diff (layer u (a*b)) 0 := by
  apply (diff_product h.pos hb hc u 0).mpr
  have hsum := total_proper_add h.pos
  have he := Nat.even_iff.mp h.even
  by_cases hp : Even (total a.divisors)
  · have := Nat.even_iff.mp hp
    refine ⟨fun _ => 0, ?_, by simp⟩
    intro d _
    split
    · cases u
      · exact h.full 0 (by omega) (by omega)
      · exact h.proper 0 (by omega) (by omega)
    · exact h.full 0 (by omega) (by omega)
  · have ho := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hp)
    obtain ⟨f, hf, ht, hz⟩ := ok.resolve_left hp
    refine ⟨f, ?_, hz⟩
    intro d hd
    have hodd := Int.odd_iff.mp (hf d hd).1
    have hfull := h.full (f d) (hf d hd).2 (by omega)
    by_cases eq : d = b
    · rw [if_pos eq]
      cases u
      · exact hfull
      · subst d
        exact h.proper (f b) ht (by omega)
    · rw [if_neg eq]
      exact hfull

theorem zum_budget (ha : 0 < a) (he : Even a) (hq : QuasiPractical a)
    (hb : 0 < b) (hc : a.Coprime b) :
    Zum (a*b) ↔ Even (total a.divisors) ∨
      OddBudget b (total a.divisors) (total a.divisors) :=
  ⟨budget_of_balance ha he hb hc false, (core_of_quasi ha he hq).balance hb hc false⟩

theorem half_budget (ha : 0 < a) (he : Even a) (hq : QuasiPractical a)
    (hb : 0 < b) (hc : a.Coprime b) :
    Half (a*b) ↔ Even (total a.divisors) ∨
      OddBudget b (total a.divisors) (total a.divisors - a) := by
  have ht := total_proper_add ha
  constructor
  · rw [show total a.divisors - a = total a.properDivisors by omega]
    exact budget_of_balance ha he hb hc true
  · exact (core_of_quasi ha he hq).balance hb hc true

private noncomputable def leastOdd (P : ℕ → Prop) : ℕ := by
  classical
  exact if h : ∃ n, Odd n ∧ P n then Nat.find h else 0

private theorem leastOdd_spec {P : ℕ → Prop} (h : 0 < leastOdd P) :
    Odd (leastOdd P) ∧ P (leastOdd P) := by
  classical
  unfold leastOdd at *
  split
  · next hex => exact Nat.find_spec hex
  · next hex => rw [dif_neg hex] at h; omega

private theorem leastOdd_le {P : ℕ → Prop} {n : ℕ} (hn : Odd n) (hp : P n) :
    0 < leastOdd P ∧ leastOdd P ≤ n := by
  classical
  have hex : ∃ m, Odd m ∧ P m := ⟨n, hn, hp⟩
  unfold leastOdd
  rw [dif_pos hex]
  have := Nat.odd_iff.mp (Nat.find_spec hex).1
  exact ⟨by omega, Nat.find_min' hex ⟨hn, hp⟩⟩

/-- Minimum odd uniform bound, with zero reserved for impossibility. -/
noncomputable def width (b : ℕ) := leastOdd (fun S => OddBudget b S S)

/-- Minimum odd bound at the top divisor under uniform bound S.
As for width, zero denotes an empty feasible set. -/
noncomputable def peak (b S : ℕ) := leastOdd (fun T => OddBudget b S T)

theorem width_spec (h : 0 < width b) :
    Odd (width b) ∧ OddBudget b (width b) (width b) :=
  leastOdd_spec h

theorem peak_spec (h : 0 < peak b S) :
    Odd (peak b S) ∧ OddBudget b S (peak b S) :=
  leastOdd_spec h

theorem width_iff (ho : Odd S) :
    OddBudget b S S ↔ 0 < width b ∧ width b ≤ S := by
  constructor
  · exact fun h => leastOdd_le ho h
  · rintro ⟨hp, hle⟩
    exact (width_spec hp).2.mono hle hle

theorem peak_iff (ho : Odd T) :
    OddBudget b S T ↔ 0 < peak b S ∧ peak b S ≤ T := by
  constructor
  · exact fun h => leastOdd_le ho h
  · rintro ⟨hp, hle⟩
    exact (peak_spec hp).2.mono le_rfl hle

theorem peak_antitone (hp : 0 < peak b S) (hle : S ≤ U) :
    0 < peak b U ∧ peak b U ≤ peak b S :=
  (peak_iff (peak_spec hp).1).mp ((peak_spec hp).2.mono hle le_rfl)

theorem peak_le_width (hp : 0 < width b) (hle : width b ≤ S) :
    0 < peak b S ∧ peak b S ≤ width b :=
  (peak_iff (width_spec hp).1).mp ((width_spec hp).2.mono hle le_rfl)

theorem zum_width (ha : 0 < a) (he : Even a) (hq : QuasiPractical a)
    (hb : 0 < b) (hc : a.Coprime b) :
    Zum (a*b) ↔ Even (total a.divisors) ∨
      0 < width b ∧ width b ≤ total a.divisors := by
  rw [zum_budget ha he hq hb hc]
  by_cases h : Even (total a.divisors)
  · simp [h]
  · rw [width_iff (Nat.not_even_iff_odd.mp h)]

theorem half_peak (ha : 0 < a) (he : Even a) (hq : QuasiPractical a)
    (hb : 0 < b) (hc : a.Coprime b) :
    Half (a*b) ↔ Even (total a.divisors) ∨
      0 < peak b (total a.divisors) ∧ peak b (total a.divisors) ≤ total a.divisors - a := by
  rw [half_budget ha he hq hb hc]
  by_cases h : Even (total a.divisors)
  · simp [h]
  · have ht := total_proper_add ha
    have := Nat.even_iff.mp he
    have := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp h)
    rw [peak_iff (show Odd (total a.divisors - a) from Nat.odd_iff.mpr (by omega))]

theorem Core.width_obstruction (h : Core a R) (hb : 0 < b) (hc : a.Coprime b)
    (hz : Zum (a*b)) (hf : ¬ Half (a*b)) :
    Odd (total a.divisors) ∧ R - a < width b ∧ width b ≤ total a.divisors := by
  have ho : ¬Even (total a.divisors) := fun he => hf (h.balance hb hc true (Or.inl he))
  have ok := (budget_of_balance h.pos h.even hb hc false hz).resolve_left ho
  obtain ⟨hp, hle⟩ := (width_iff (Nat.not_even_iff_odd.mp ho)).mp ok
  refine ⟨Nat.not_even_iff_odd.mp ho, ?_, hle⟩
  by_contra! htop
  have hR := htop.trans (Nat.sub_le R a)
  exact hf (h.balance hb hc true (Or.inr ((width_spec hp).2.mono hR htop)))

/-- The upper endpoint follows even with the smaller top minimum in place
of the uniform minimum. The subtraction by three uses oddness. -/
theorem counter_window (ha : 0 < a) (he : Even a) (hq : QuasiPractical a)
    (hb : 0 < b) (hc : a.Coprime b) (hz : Zum (a*b)) (hf : ¬ Half (a*b)) :
    let S := total a.divisors
    Odd S ∧ 0 < width b ∧ width b ≤ S ∧
      S - a < peak b S ∧ peak b S ≤ width b ∧
      S ≤ 2 * peak b S - 3 ∧ S ≤ 2 * width b - 3 := by
  obtain ⟨ho, hlt, hle⟩ := (core_of_quasi ha he hq).width_obstruction hb hc hz hf
  have hp : 0 < width b := by omega
  obtain ⟨ht, hut⟩ := peak_le_width hp hle
  have hgt : total a.divisors - a < peak b (total a.divisors) :=
    lt_of_not_ge fun h => hf ((half_peak ha he hq hb hc).mpr (Or.inr ⟨ht, h⟩))
  have := hq.sigma_lower ha he
  have := Nat.odd_iff.mp (peak_spec ht).1
  have := Nat.even_iff.mp he
  have := Nat.odd_iff.mp ho
  exact ⟨ho, hp, hle, hgt, hut, by omega, by omega⟩

/-- Preserve failure by reducing the full and proper totals, keeping the
new full total above the threshold. Neither factor has to divide the other. -/
theorem counter_transfer (ha : 0 < a) (he : Even a) (hq : QuasiPractical a)
    (hb : 0 < b) (hab : a.Coprime b) (hz : Zum (a*b)) (hf : ¬ Half (a*b))
    (hc : 0 < c) (hec : Even c) (hqc : QuasiPractical c) (hcb : c.Coprime b)
    (ho : Odd (total c.divisors)) (hw : width b ≤ total c.divisors)
    (hS : total c.divisors ≤ total a.divisors)
    (hT : total c.divisors - c ≤ total a.divisors - a) :
    Zum (c*b) ∧ ¬ Half (c*b) := by
  obtain ⟨_, hp, _⟩ := counter_window ha he hq hb hab hz hf
  refine ⟨(zum_width hc hec hqc hb hcb).mpr (Or.inr ⟨hp, hw⟩), ?_⟩
  intro hh
  have okt := ((half_budget hc hec hqc hb hcb).mp hh).resolve_left
    (Nat.not_even_iff_odd.mpr ho)
  exact hf ((half_budget ha he hq hb hab).mpr (Or.inr (okt.mono hS hT)))

/-- One test entirely on b suffices simultaneously for all first factors.
It is vacuous if no odd relation exists (the uniform minimum is then zero). -/
theorem threshold_test (hb : 0 < b)
    (h : 2 * peak b (width b) ≤ width b + 1) :
    ∀ a : ℕ, 0 < a → Even a → QuasiPractical a → a.Coprime b →
      Zum (a*b) → Half (a*b) := by
  intro a ha he hq hc hz
  by_contra hf
  obtain ⟨_, hp, hle, _, _, hlim, _⟩ := counter_window ha he hq hb hc hz hf
  have hi := peak_antitone (peak_le_width hp le_rfl).1 hle
  omega

private theorem odd_sum_mod (s : Finset ℕ) (f : ℕ → ℤ) (hf : ∀ d ∈ s, Odd (f d)) :
    (∑ d ∈ s, (d : ℤ) * f d) % 2 = (total s : ℤ) % 2 := by
  induction s using Finset.induction_on with
  | empty => simp [total]
  | insert d s hn ih =>
    have hs := ih fun i hi => hf i (mem_insert_of_mem hi)
    have hd := Int.odd_iff.mp (hf d (mem_insert_self d s))
    rw [sum_insert hn, total_def, sum_insert hn, ← total_def, Nat.cast_add,
      Int.add_emod, hs, Int.mul_emod, hd, mul_one, Int.emod_emod, ← Int.add_emod]

private theorem even_of_width (h : 0 < width b) : Even (total b.divisors) := by
  obtain ⟨f, hf, _, hz⟩ := (width_spec h).2
  have hm := odd_sum_mod b.divisors f (fun d hd => (hf d hd).1)
  rw [hz] at hm
  exact Nat.even_iff.mpr (by omega)

/-- Feasibility and an explicit finite search bound. For the converse construction,
use all ones except at the unit divisor, which absorbs the signed excess. -/
theorem width_finite (hb : 0 < b) :
    Even (total b.divisors) ↔ 0 < width b ∧ width b < total b.divisors := by
  constructor
  · intro he
    let S := total b.divisors
    have hs : 2 ≤ S := by
      have hh := total_proper_add hb
      have := Nat.even_iff.mp he
      unfold S
      omega
    have ho : Odd (S - 1) := by
      have h : S % 2 = 0 := Nat.even_iff.mp he
      exact Nat.odd_iff.mpr (by omega)
    have one : 1 ∈ b.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hb.ne'⟩
    let f (d : ℕ) : ℤ := 1 - if d = 1 then (S : ℤ) else 0
    have hcoeff (d : ℕ) : Odd (f d) ∧ (f d).natAbs ≤ S - 1 := by
      have h : S % 2 = 0 := Nat.even_iff.mp he
      rw [Int.odd_iff]
      unfold f
      split <;> constructor <;> omega
    have hz : ∑ d ∈ b.divisors, (d : ℤ) * f d = 0 := by
      unfold f
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', if_pos one, Nat.cast_one, one_mul]
      rw [← Nat.cast_sum]
      exact sub_self _
    have hr := (width_iff (b := b) ho).mp ⟨f, fun d _ => hcoeff d, (hcoeff b).2, hz⟩
    change 0 < width b ∧ width b < S
    omega
  · exact fun h => even_of_width h.1

theorem width_pos_iff (hb : 0 < b) : 0 < width b ↔ Even (total b.divisors) :=
  ⟨even_of_width, fun h => ((width_finite hb).mp h).1⟩

end ZFamily
