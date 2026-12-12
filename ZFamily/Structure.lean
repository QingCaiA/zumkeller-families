import ZFamily.Cubic
import ZFamily.Threshold

namespace ZFamily
open ZTower Finset

/-- Largest positive even quasi-practical integer with prescribed divisor sum.
If no such integer exists, the supremum of the empty finite set is zero. -/
noncomputable def envelope (S : ℕ) : ℕ := by
  classical
  exact ((range (S+1)).filter fun a => 0 < a ∧ Even a ∧ QuasiPractical a ∧
    total a.divisors = S).sup id

theorem le_envelope {a : ℕ} (ha : 0 < a) (he : Even a) (hq : QuasiPractical a) :
    a ≤ envelope (total a.divisors) := by
  classical
  have := total_proper_add ha
  unfold envelope
  exact le_sup (f := id) (b := a) (mem_filter.mpr
    ⟨mem_range.mpr (by omega), ha, he, hq, rfl⟩)

theorem envelope_spec {S : ℕ} (h : 0 < envelope S) :
    Even (envelope S) ∧ QuasiPractical (envelope S) ∧ total (envelope S).divisors = S := by
  classical
  let t := (range (S+1)).filter fun a => 0 < a ∧ Even a ∧ QuasiPractical a ∧
    total a.divisors = S
  have hn : t.Nonempty := by
    by_contra! eq
    change 0 < t.sup id at h
    simp [Finset.not_nonempty_iff_eq_empty.mp eq] at h
  obtain ⟨a,ha,eq⟩ := Finset.exists_mem_eq_sup t hn id
  change envelope S = a at eq
  rw [eq]
  exact (mem_filter.mp ha).2.2

private theorem coprime_rough {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (rough : ∀ p ∈ b.primeFactors, total a.divisors + 2 ≤ p) :
    a.Coprime b := by
  apply Nat.coprime_of_dvd
  intro p hp d e
  have := rough p (Nat.mem_primeFactors.mpr ⟨hp,e,hb.ne'⟩)
  have := Nat.le_of_dvd ha d
  have := total_proper_add ha
  omega

theorem practical_decomposition {n : ℕ} (hn : 0 < n) (he : Even n) :
    ∃ a b : ℕ, n = a*b ∧ 0 < a ∧ Even a ∧ QuasiPractical a ∧
      0 < b ∧ a.Coprime b ∧ ∀ p ∈ b.primeFactors, total a.divisors + 2 ≤ p := by
  obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
  have hm : 0 < m := by omega
  have hq : QuasiPractical 2 := by
    intro y le
    have : total (2:ℕ).properDivisors = 1 := by decide
    rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl
    · exact ⟨∅,empty_subset _,by decide⟩
    · exact ⟨_,Subset.rfl,this⟩
  obtain ⟨u,hu,du,q,rough⟩ := maximal_extension (by decide) (by decide) hq hm
  have hb := Nat.div_pos (Nat.le_of_dvd hm du) hu
  have ha := Nat.mul_pos (by decide : 0 < 2) hu
  exact ⟨2*u, m/u, by rw [mul_assoc, Nat.mul_div_cancel' du], ha,
    (show Even (2:ℕ) by decide).mul_right _, q, hb, coprime_rough ha hb rough, rough⟩

/-- For each cofactor this predicate selects a bounded set of odd widths.
The admissibility test does not use Zum or Half. -/
def Candidate (b S : ℕ) : Prop :=
  Odd S ∧ 0 < width b ∧ width b ≤ S ∧ S ≤ 2 * width b - 3 ∧
  19*S + 55 < 24*b.primeFactors.card ∧
  (∀ p ∈ b.primeFactors, S + 2 ≤ p)

/-- An exact reformulation. The maximum on the left summand of the target
inequality depends only on S. The other term is a coefficient minimum on b. -/
theorem clark_iff :
    (∀ n : ℕ, 0 < n → Even n → Zum n → Half n) ↔
      ∀ b : ℕ, 0 < b → ∀ S : ℕ, Candidate b S → envelope S + peak b S ≤ S := by
  constructor
  · intro all b hb S c
    obtain ⟨ho, hw, le, _, _, rough⟩ := c
    have hpeak := peak_le_width hw le
    by_cases pos : 0 < envelope S
    · obtain ⟨he,hq,ht⟩ := envelope_spec pos
      have hc := coprime_rough pos hb (ht.symm ▸ rough)
      have hz := (zum_width pos he hq hb hc).mpr (Or.inr ⟨hw, ht.symm ▸ le⟩)
      have hh := all _ (Nat.mul_pos pos hb) (he.mul_right _) hz
      have h := (half_peak pos he hq hb hc).mp hh
      rw [ht] at h
      have := (h.resolve_left (Nat.not_even_iff_odd.mpr ho)).2
      have := total_proper_add pos
      omega
    · omega
  · intro test n hn he hz
    by_contra hf
    obtain ⟨a,b,rfl,ha,ev,q,hb,hc,rough⟩ := practical_decomposition hn he
    obtain ⟨ho,hw,le,gt,_,_,win⟩ := counter_window ha ev q hb hc hz hf
    have bound := practical_limit_cubic ha ev q hb hz hf
    have count := card_le_card (filter_subset
      (fun p => total a.divisors + 1 < p) b.primeFactors)
    have h := test b hb _ ⟨ho, hw, le, win, by omega, rough⟩
    have := le_envelope ha ev q
    omega

end ZFamily
