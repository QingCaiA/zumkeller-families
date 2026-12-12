import ZTower.PrimeLimit

namespace ZFamily

open ZTower Finset

private theorem member_le_value {s : Finset ℕ} {x : ℕ} (h : x ∈ s) : x ≤ total s :=
  single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) h

/-- A finite collection of coins smaller than `n` that covers all weights
below `n` already covers all weights up to its total. -/
private theorem cover_up_to_total (n : ℕ) (s : Finset ℕ)
    (upper : ∀ x ∈ s, x < n)
    (small : ∀ y < n, ∃ t ⊆ s, total t = y) :
    ∀ y ≤ total s, ∃ t ⊆ s, total t = y := by
  induction n generalizing s with
  | zero =>
    have es : s = ∅ := eq_empty_iff_forall_not_mem.mpr fun x hx => Nat.not_lt_zero _ (upper x hx)
    subst s
    intro y hy
    simp [total] at hy
    exact ⟨∅, Subset.rfl, by simp [total, hy]⟩
  | succ n ih =>
    intro y hy
    by_cases low : y < n+1
    · exact small y low
    have up' : ∀ x ∈ s.erase n, x < n := by
      intro x hx
      obtain ⟨hne, hm⟩ := mem_erase.mp hx
      exact lt_of_le_of_ne (Nat.le_of_lt_succ (upper x hm)) hne
    have sm' : ∀ z < n, ∃ t ⊆ s.erase n, total t = z := by
      intro z hz
      obtain ⟨t, ht, hval⟩ := small z (by omega)
      refine ⟨t, ?_, hval⟩
      intro x hx
      have := member_le_value hx
      exact mem_erase.mpr ⟨by omega, ht hx⟩
    by_cases hn : n ∈ s
    · have hsum : n + total (s.erase n) = total s :=
        add_sum_erase s (fun i => i) hn
      obtain ⟨t, ht, hval⟩ := ih _ up' sm' (y - n) (by omega)
      have hn' : n ∉ t := fun h => (mem_erase.mp (ht h)).1 rfl
      refine ⟨insert n t, insert_subset hn (ht.trans (erase_subset _ _)), ?_⟩
      rw [total_def, sum_insert hn', ← total_def, hval]
      omega
    · have h := ih _ up' sm'
      rw [erase_eq_of_not_mem hn] at h
      exact h y hy

/-- Even quasi-practical numbers have a full interval of divisor sums. -/
theorem practical_full {a : ℕ} (ha : 0 < a) (he : Even a) (hq : QuasiPractical a) :
    ∀ y ≤ total a.divisors, ∃ s ⊆ a.divisors, total s = y := by
  intro y hy
  have lo := hq.sigma_lower ha he
  have hs := total_proper_add ha
  by_cases h : y < a
  · obtain ⟨s, hsub, hval⟩ := hq y (by omega)
    exact ⟨s, hsub.trans Nat.properDivisors_subset_divisors, hval⟩
  obtain ⟨s, hsub, hval⟩ := hq (y - a) (by omega)
  have hnot : a ∉ s := fun h' => (Nat.mem_properDivisors.mp (hsub h')).2.false
  refine ⟨insert a s, insert_subset (Nat.mem_divisors.mpr ⟨dvd_refl a, ha.ne'⟩)
    (hsub.trans Nat.properDivisors_subset_divisors), ?_⟩
  rw [total_def, sum_insert hnot, ← total_def, hval]
  omega

/-- Absorb any sufficiently small factor, with no coprimality or primality condition. -/
theorem practical_extend {a b : ℕ} (ha : 0 < a) (he : Even a) (hq : QuasiPractical a)
    (hb : 0 < b) (le : b ≤ total a.divisors + 1) : QuasiPractical (a*b) := by
  refine cover_up_to_total (a*b) _ (fun _ hx => (Nat.mem_properDivisors.mp hx).2) ?_
  intro y hy
  have hdiv : y / b < a := (Nat.div_lt_iff_lt_mul hb).mpr hy
  have hmod := Nat.mod_lt y hb
  have lo := hq.sigma_lower ha he
  have hs := total_proper_add ha
  obtain ⟨s, hsub, hval⟩ := practical_full ha he hq (y % b) (by omega)
  obtain ⟨t, hts, htv⟩ := hq (y / b) (by omega)
  have hsmall : ∀ x ∈ s, x < b := by
    intro x hx
    have := member_le_value hx
    omega
  have hS : s ⊆ (a*b).properDivisors := by
    intro x hx
    exact Nat.mem_properDivisors.mpr
      ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors (hsub hx)) _,
       (hsmall x hx).trans_le (Nat.le_mul_of_pos_left _ ha)⟩
  have hT : t.image (b * ·) ⊆ (a*b).properDivisors := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    obtain ⟨hdv, hlt⟩ := Nat.mem_properDivisors.mp (hts hd)
    rw [mul_comm a b]
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left b hdv,
      Nat.mul_lt_mul_of_pos_left hlt hb⟩
  have disj : Disjoint s (t.image (b * ·)) := by
    refine disjoint_left.mpr ?_
    intro x hx h'
    obtain ⟨d, hd, rfl⟩ := mem_image.mp h'
    exact not_le_of_gt (hsmall _ hx) (Nat.le_mul_of_pos_right b
      (Nat.pos_of_mem_properDivisors (hts hd)))
  refine ⟨s ∪ t.image (b * ·), union_subset hS hT, ?_⟩
  have add : total (s ∪ t.image (b * ·)) = total s + total (t.image (b * ·)) :=
    sum_union disj
  rw [add, total_scale hb, hval, htv, Nat.mod_add_div]

/-- The number of distinct primes in the cofactor dominates the full divisor sum
of every even quasi-practical divisor of a counterexample. -/
theorem practical_limit {a b : ℕ} (ha : 0 < a) (he : Even a) (hq : QuasiPractical a)
    (hb : 0 < b) (hz : Zum (a*b)) (hf : ¬ Half (a*b)) :
    5 * total a.divisors < 8 * b.primeFactors.card := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases small : b.minFac ≤ total a.divisors + 1
    · have h1 : b ≠ 1 := by
        intro h
        have count := practical_prime_count ha he hb hq hz hf
        simp [h] at count
      have prime := Nat.minFac_prime h1
      have dvd := Nat.minFac_dvd b
      have rem := Nat.div_pos (Nat.le_of_dvd hb dvd) prime.pos
      have lt := Nat.div_lt_self hb prime.one_lt
      have lifted := practical_extend ha he hq prime.pos small
      have eq : a * b.minFac * (b / b.minFac) = a*b := by
        rw [mul_assoc, Nat.mul_div_cancel' dvd]
      have next := ih _ lt (Nat.mul_pos ha prime.pos) (he.mul_right _) lifted rem
        (eq.symm ▸ hz) (eq.symm ▸ hf)
      have wt := total_mono_sub (Nat.divisors_subset_of_dvd (Nat.mul_pos ha prime.pos).ne'
        (Nat.dvd_mul_right a b.minFac))
      have ct := card_le_card (Nat.primeFactors_mono (Nat.div_dvd_of_dvd dvd) hb.ne')
      omega
    · have bound := practical_prime_limit ha he hb hq hz hf
      omega

end ZFamily
