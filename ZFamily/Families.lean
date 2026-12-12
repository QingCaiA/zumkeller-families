import ZFamily.Limit
import ZTower.Checker

/-!
The finite tests below use the carry test of the pinned tower library.
The new cutoffs depend on counts of distinct primes, never on exponents.
-/
namespace ZFamily
open ZTower Finset

def Towers (m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ p ∣ m → ∀ k : ℕ, Zum (m * p^k) → Half (m * p^k)

private theorem extra {b p : ℕ} (hb : 0 < b) (hp : p.Prime) (k t : ℕ) :
    ((b * p^k).primeFactors.filter fun q => t < q).card ≤
      (b.primeFactors.filter fun q => t < q).card + 1 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.primeFactors_mul hb.ne' (pow_pos hp.pos _).ne',
      Nat.primeFactors_prime_pow (Nat.succ_ne_zero k) hp]
    apply le_trans _ (card_insert_le p _)
    apply card_le_card
    intro q hq
    obtain ⟨mem,lt⟩ := mem_filter.mp hq
    rcases mem_union.mp mem with m | m
    · exact mem_insert_of_mem (mem_filter.mpr ⟨m, lt⟩)
    · exact mem_insert.mpr (Or.inl (mem_singleton.mp m))

/-- Necessary conditions even without any coprimality assumptions. -/
theorem tower_cutoff {a b p k : ℕ} (ha : 0 < a) (he : Even a)
    (hq : QuasiPractical a) (hb : 0 < b) (hp : p.Prime)
    (hz : Zum (a*b*p^k)) (hf : ¬ Half (a*b*p^k)) :
    19*a + 6 < 12*b.primeFactors.card ∧
    19*total a.divisors + 55 <
      24*((b.primeFactors.filter fun q => total a.divisors + 1 < q).card + 1) := by
  rw [mul_assoc] at hz hf
  have h := practical_limit_cubic ha he hq (Nat.mul_pos hb (pow_pos hp.pos _)) hz hf
  have := extra hb hp k (total a.divisors + 1)
  have := card_le_card (filter_subset (fun q => total a.divisors + 1 < q) b.primeFactors)
  have := hq.sigma_lower ha he
  omega

/-- This finite predicate has the same meaning as quasi-practicality. -/
noncomputable def quasiTest (a : ℕ) : Bool :=
  (List.range (total a.properDivisors + 1)).all fun y =>
    decide (∃ t ∈ a.properDivisors.powerset, total t = y)

theorem quasiTest_correct (a : ℕ) : quasiTest a = true ↔ QuasiPractical a := by
  simp only [quasiTest, List.all_eq_true, List.mem_range, Nat.lt_succ_iff,
    decide_eq_true_eq, mem_powerset, QuasiPractical]

/-- Reference Boolean expression. All uses of powersets and ranges are finite. -/
noncomputable def checkFamily (b : ℕ) : Bool :=
  (List.range b.primeFactors.card).all fun a =>
    decide (0 < a → Even a → quasiTest a = true →
      19*a + 6 < 12*b.primeFactors.card →
      19*total a.divisors + 55 <
        24*((b.primeFactors.filter fun q => total a.divisors + 1 < q).card + 1) →
      checkBase (a*b) = true)

/-- Only b is fixed. The even quasi-practical factor and the fresh prime
and its exponent all range independently of any size bound. -/
theorem checkFamily_correct {b : ℕ} (hb : 0 < b) :
    checkFamily b = true ↔
      ∀ a : ℕ, 0 < a → Even a → QuasiPractical a → Towers (a*b) := by
  simp only [checkFamily, List.all_eq_true, List.mem_range, decide_eq_true_eq, quasiTest_correct]
  constructor
  · intro check a ha he hq p hp hc k hz
    by_contra hf
    obtain ⟨l,r⟩ := tower_cutoff ha he hq hb hp hz hf
    have ok := check a (by omega) ha he hq l r
    exact hf ((checkBase_correct (Nat.mul_pos ha hb) (he.mul_right _)).mp ok p hp hc k hz)
  · intro h a _ ha he hq _ _
    exact (checkBase_correct (Nat.mul_pos ha hb) (he.mul_right _)).mpr (h a ha he hq)

/-- A finite test also works with holes. Fix the cofactor b and any
integer d controlling the ratio of the full sum to the proper radius. -/
theorem band_family_test {b d : ℕ} (hb : 0 < b) (hd : 0 < d) :
    (∀ a R : ℕ, Core a R → a.Coprime b → total a.divisors ≤ d*(R-a) → Towers (a*b)) ↔
    ∀ R ≤ 3*d^3*(b.primeFactors.card + 1), ∀ a ≤ R,
      Core a R → a.Coprime b → total a.divisors ≤ d*(R-a) →
      (3*d^2 + 3*d + 1)*(R-1) <
        3*d^3*((b.primeFactors.filter fun q => R+1 < q).card + 1) →
      checkBase (a*b) = true := by
  constructor
  · intro all R _ a _ h hc ratio _
    exact (checkBase_correct (Nat.mul_pos h.pos hb) (h.even.mul_right _)).mpr
      (all a R h hc ratio)
  · intro test a R h hc ratio p hp fresh k z
    by_contra f
    have hap : ¬ p ∣ a := fun e => fresh (dvd_mul_of_dvd_left e _)
    have cop := hc.mul_right ((hp.coprime_iff_not_dvd.mpr hap).symm.pow_right k)
    have bound := h.limit (Nat.mul_pos hb (pow_pos hp.pos k)) cop hd
      (show 0 < 1 by decide) (by simpa using ratio)
      (by rwa [← mul_assoc]) (by rwa [← mul_assoc])
    simp only [one_pow, mul_one] at bound
    have cut := bound.trans_le (Nat.mul_le_mul_left _ (extra hb hp k (R+1)))
    have cmp := Nat.mul_le_mul_left (3*d^3) (Nat.add_le_add_right
      (card_le_card (filter_subset (fun q => R+1 < q) b.primeFactors)) 1)
    have low := Nat.le_mul_of_pos_left (R-1) (show 0 < 3*d^2 + 3*d + 1 by omega)
    have ok := test R (by omega) a h.lower h hc ratio cut
    exact f ((checkBase_correct (Nat.mul_pos h.pos hb) (h.even.mul_right _)).mp
      ok p hp fresh k z)

end ZFamily
