import ZTower.FiveSeven
import ZFamily.Limit
import ZFamily.Structure

/-!
The non-practical family with positive powers of 5 and 7.
In `base i j` the actual exponents are `i+1` and `j+1`.
-/

namespace ZFamily
open ZTower ZTower.FiveSeven

private theorem two_holes_band {s : Finset ℕ} (h : TwoHoles s) (hs : 10 ≤ total s) :
    Band s (total s - 10) := by
  intro z hz hp
  let y := (((total s : ℤ) - z) / 2).toNat
  obtain ⟨t, ht, he⟩ := (h y).mpr (by unfold y; omega)
  refine ⟨t, ht, ?_⟩
  unfold y at he
  omega

private theorem scaled_lower {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hd : u ∣ v) :
    ∃ k : ℕ, 0 < k ∧ v = u * k ∧ k * total u.divisors ≤ total v.divisors := by
  obtain ⟨k, rfl⟩ := hd
  have hk : 0 < k := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_left k u) hv
  have hs := total_mono_sub (scaled_divisors_subset hu hk)
  rw [total_scale hk] at hs
  exact ⟨k, hk, rfl, hs⟩

private theorem base_pos (i j : ℕ) : 0 < base i j := by
  unfold base
  exact Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) _)) (pow_pos (by decide) _)

theorem fiveSeven_core (i j : ℕ) : Core (base i j) (total (base i j).divisors - 10) := by
  have hp := base_pos i j
  have hd : 70 ∣ base i j := by
    change 2 * 5^1 * 7^1 ∣ 2 * 5^(i+1) * 7^(j+1)
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (by omega)))
      (pow_dvd_pow _ (by omega))
  obtain ⟨k, hk, he, hs⟩ := scaled_lower (by decide) hp hd
  rw [show total (70 : ℕ).divisors = 144 by decide] at hs
  have hsum := total_proper_add hp
  have hev : Even (base i j) :=
    ((show Even (2 : ℕ) by decide).mul_right _).mul_right _
  obtain ⟨h₁,h₂⟩ := spectrum i j
  refine ⟨hp, hev, by omega, by omega, by omega, two_holes_band h₂ (by omega), ?_⟩
  rw [show total (base i j).divisors - 10 - base i j =
    total (base i j).properDivisors - 10 by omega]
  exact two_holes_band h₁ (by omega)

private theorem sigma_2450 : total (2450 : ℕ).divisors = 5301 := by
  rw [show (2450 : ℕ) = 2 * 5^2 * 7^2 by decide]
  rw [sigma_extend (a := 2 * 5^2) (by decide) Nat.prime_seven (by decide) 2,
    sigma_extend (a := 2) (by decide) Nat.prime_five (by decide) 2]
  decide

private theorem base_multiple {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    2450 ∣ base i j := by
  change 2 * 5^2 * 7^2 ∣ 2 * 5^(i+1) * 7^(j+1)
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (by omega)))
    (pow_dvd_pow _ (by omega))

/-- The smallest base still possible after the parity test is 2450.
At that base the proper radius is 2841 and the divisor sum is 5301. -/
theorem fiveSeven_ratio {i j : ℕ} (hi : Odd i) (hj : Odd j) :
    5301 ≤ total (base i j).divisors ∧
    947 * total (base i j).divisors ≤
      1767 * (total (base i j).divisors - 10 - base i j) := by
  rw [Nat.odd_iff] at hi hj
  have hd := base_multiple (show 1 ≤ i by omega) (show 1 ≤ j by omega)
  obtain ⟨k, hk, he, hs⟩ := scaled_lower (by decide) (base_pos i j) hd
  rw [sigma_2450] at hs
  constructor <;> omega

/-- Exponent restrictions and a lower bound growing with the divisor sum.
The number of primes counts distinct factors of the cofactor alone. -/
theorem fiveSeven_limit {i j b : ℕ} (hb : 0 < b) (hc : (base i j).Coprime b)
    (hz : Zum (base i j * b)) (hf : ¬ Half (base i j * b)) :
    Even (i+1) ∧ Even (j+1) ∧
    14473685681 * (total (base i j).divisors - 11) <
      16551253989 * (b.primeFactors.filter fun p => total (base i j).divisors - 9 < p).card ∧
    4626 ≤ (b.primeFactors.filter fun p => 5292 < p).card := by
  have h := fiveSeven_core i j
  obtain ⟨hi,hj⟩ := (odd_sum i j).mp (h.odd hb hc hf)
  obtain ⟨hs,hr⟩ := fiveSeven_ratio hi hj
  have hl := h.limit hb hc (by decide : 0 < 1767) (by decide : 0 < 947) hr hz hf
  change 14473685681 * (total (base i j).divisors - 11) <
    16551253989 * (b.primeFactors.filter fun p => total (base i j).divisors - 10 + 1 < p).card at hl
  rw [show total (base i j).divisors - 10 + 1 = total (base i j).divisors - 9 by omega] at hl
  have hsub : (b.primeFactors.filter fun p => total (base i j).divisors - 9 < p) ⊆
      (b.primeFactors.filter fun p => 5292 < p) := by
    intro p hp
    obtain ⟨hm,ht⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hm, by omega⟩
  have := Finset.card_le_card hsub
  rw [Nat.odd_iff] at hi hj
  rw [Nat.even_iff, Nat.even_iff]
  omega

/-- A uniform exclusion for arbitrary exponents in the cofactor. -/
theorem fiveSeven_safe {i j b : ℕ} (hb : 0 < b) (hc : (base i j).Coprime b)
    (few : (b.primeFactors.filter fun p => 5292 < p).card ≤ 4625) :
    Zum (base i j * b) ↔ Half (base i j * b) := by
  have h := fiveSeven_core i j
  refine ⟨fun hz => ?_, half_zum (Nat.mul_pos h.pos hb) (h.even.mul_right _)⟩
  by_contra hf
  have := (fiveSeven_limit hb hc hz hf).2.2.2
  omega

private theorem largeFactors_power {b t k : ℕ} (hb : 0 < b)
    (hk : k ≤ (b.primeFactors.filter fun p => t < p).card) :
    (t + 1)^k ≤ b := by
  let s := b.primeFactors.filter fun p => t < p
  have hd : (∏ p ∈ s, p) ∣ b :=
    dvd_trans (Finset.prod_dvd_prod_of_subset s b.primeFactors (fun p => p)
      (Finset.filter_subset _ _))
      (Nat.prod_primeFactors_dvd b)
  calc
    _ ≤ (t+1)^s.card := Nat.pow_le_pow_right (by omega) hk
    _ = ∏ _p ∈ s, (t+1) := (Finset.prod_const (t+1)).symm
    _ ≤ ∏ p ∈ s, p := Finset.prod_le_prod' (fun _ hp => (Finset.mem_filter.mp hp).2)
    _ ≤ b := Nat.le_of_dvd hb hd

/-- Numerical size obstruction for the entire family. -/
theorem fiveSeven_size {i j b : ℕ} (hb : 0 < b) (hc : (base i j).Coprime b)
    (hz : Zum (base i j * b)) (hf : ¬ Half (base i j * b)) :
    2450 * 5293^4626 ≤ base i j * b := by
  obtain ⟨hi,hj,_,hk⟩ := fiveSeven_limit hb hc hz hf
  rw [Nat.even_iff] at hi hj
  have hd := base_multiple (show 1 ≤ i by omega) (show 1 ≤ j by omega)
  have ht := largeFactors_power hb hk
  rw [show 5292 + 1 = (5293 : ℕ) by decide] at ht
  exact Nat.mul_le_mul (Nat.le_of_dvd (fiveSeven_core i j).pos hd) ht


private theorem square_of_odd_sum {p a : ℕ} (hp : p.Prime) (ho : Odd p)
    (ha : 0 < a) (hd : p ∣ a) (hs : Odd (total a.divisors)) : p^2 ∣ a := by
  obtain ⟨m, rfl⟩ := hd
  have hm : 0 < m := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_left m p) ha
  rw [sq]
  apply Nat.mul_dvd_mul_left p
  by_contra hn
  have h := tower_parity hm hp ho hn 1
  rw [pow_one, mul_comm m p, Nat.odd_iff.mp hs] at h
  omega

private theorem monotone_large {m n t : ℕ} (hn : 0 < n) (hd : m ∣ n) :
    (m.primeFactors.filter fun p => t < p).card ≤
      (n.primeFactors.filter fun p => t < p).card := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨h,l⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨Nat.primeFactors_mono hd hn.ne' h, l⟩

private theorem sigma_4900 : total (4900 : ℕ).divisors = 12369 := by
  rw [show (4900 : ℕ) = 2^2 * 5^2 * 7^2 by decide]
  rw [sigma_extend (a := 2^2 * 5^2) (by decide) Nat.prime_seven (by decide) 2,
    sigma_extend (a := 2^2) (by decide) Nat.prime_five (by decide) 2]
  decide

/-- The higher two-adic case. Three small primes must enter the practical
part, and the two odd primes must then occur at least twice. -/
theorem obstruction140 {n : ℕ} (hn : 0 < n) (hd : 140 ∣ n)
    (hz : Zum n) (hf : ¬ Half n) :
    4900 ∣ n ∧ 9795 ≤ (n.primeFactors.filter fun p => 12370 < p).card ∧
    4900 * 12371^9795 ≤ n := by
  have he := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 140) hd)
  obtain ⟨a,b,rfl,ha,ea,hq,hb,hc,rough⟩ := practical_decomposition hn he
  have odd := (core_of_quasi ha ea hq).odd hb hc hf
  have take (p : ℕ) (hp : p.Prime) (le : p ≤ total a.divisors+1) : p.Coprime b := by
    apply hp.coprime_iff_not_dvd.mpr
    intro d
    have := rough p (Nat.mem_primeFactors.mpr ⟨hp,d,hb.ne'⟩)
    omega
  have low := hq.sigma_lower ha ea
  have := Nat.even_iff.mp ea
  have c4 := (take 2 Nat.prime_two (by omega)).pow_left 2
  have ha4 : 4 ∣ a := c4.dvd_of_dvd_mul_right (dvd_trans (by decide : 4 ∣ 140) hd)
  have size := Nat.le_of_dvd ha ha4
  have ha5 := (take 5 Nat.prime_five (by omega)).dvd_of_dvd_mul_right
    (dvd_trans (by decide : 5 ∣ 140) hd)
  have ha7 := (take 7 Nat.prime_seven (by omega)).dvd_of_dvd_mul_right
    (dvd_trans (by decide : 7 ∣ 140) hd)
  have ha25 := square_of_odd_sum Nat.prime_five (by decide) ha ha5 odd
  have ha49 := square_of_odd_sum Nat.prime_seven (by decide) ha ha7 odd
  have large : 4900 ∣ a := (show Nat.Coprime 100 49 by decide).mul_dvd_of_dvd_of_dvd
    ((show Nat.Coprime 4 25 by decide).mul_dvd_of_dvd_of_dvd ha4 ha25) ha49
  have s := total_mono_sub (Nat.divisors_subset_of_dvd ha.ne' large)
  rw [sigma_4900] at s
  have cut := practical_limit_cubic ha ea hq hb hz hf
  have sub : (b.primeFactors.filter fun p => total a.divisors + 1 < p) ⊆
      (b.primeFactors.filter fun p => 12370 < p) := by
    intro p h
    obtain ⟨mem,gt⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨mem,by omega⟩
  have := Finset.card_le_card sub
  have count : 9795 ≤ (b.primeFactors.filter fun p => 12370 < p).card := by omega
  have lower := largeFactors_power hb count
  rw [show 12370 + 1 = (12371 : ℕ) by decide] at lower
  exact ⟨dvd_mul_of_dvd_left large _,
    count.trans (monotone_large hn (Nat.dvd_mul_left b a)),
    Nat.mul_le_mul (Nat.le_of_dvd ha large) lower⟩


private theorem weaken_size {u v x y r s m : ℕ} (h1 : u ≤ v) (h2 : x ≤ y)
    (hy : 0 < y) (h3 : r ≤ s) (h : v * y^s ≤ m) : u * x^r ≤ m :=
  (Nat.mul_le_mul h1 ((Nat.pow_le_pow_left h2 r).trans (Nat.pow_le_pow_right hy h3))).trans h

/-- All positive multiples of 70, with no restriction on the exponent of two. -/
theorem obstruction70 {n : ℕ} (hn : 0 < n) (hd : 70 ∣ n)
    (hz : Zum n) (hf : ¬ Half n) :
    2450 ∣ n ∧ 4626 ≤ (n.primeFactors.filter fun p => 5292 < p).card ∧
    2450 * 5293^4626 ≤ n := by
  obtain ⟨m,rfl⟩ := hd
  by_cases h2 : 2 ∣ m
  · have h140 : 140 ∣ 70*m := Nat.mul_dvd_mul_left 70 h2
    obtain ⟨hn4,count,size⟩ := obstruction140 hn h140 hz hf
    have sub : ((70*m).primeFactors.filter fun p => 12370 < p) ⊆
        ((70*m).primeFactors.filter fun p => 5292 < p) := by
      intro p h
      obtain ⟨mem,gt⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨mem,by omega⟩
    refine ⟨dvd_trans (by decide : 2450 ∣ 4900) hn4,
      (le_trans (by decide : 4626 ≤ 9795) count).trans (Finset.card_le_card sub), ?_⟩
    exact weaken_size (u := 2450) (v := 4900) (x := 5293) (y := 12371)
      (r := 4626) (s := 9795) (by decide) (by decide) (by decide) (by decide) size
  have hm : m ≠ 0 := by omega
  obtain ⟨i,y,hy,ey⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm 5 (by decide)
  have yn : y ≠ 0 := fun h => hm (by rw [ey,h,mul_zero])
  obtain ⟨j,b,hb,eb⟩ := Nat.exists_eq_pow_mul_and_not_dvd yn 7 (by decide)
  have bn : b ≠ 0 := fun h => yn (by rw [eb,h,mul_zero])
  have by' : b ∣ y := ⟨_, eb.trans (mul_comm _ _)⟩
  have bm : b ∣ m := by'.trans ⟨_, ey.trans (mul_comm _ _)⟩
  have c2 := Nat.prime_two.coprime_iff_not_dvd.mpr (fun d => h2 (d.trans bm))
  have c5 := Nat.prime_five.coprime_iff_not_dvd.mpr (fun d => hy (d.trans by'))
  have c7 := Nat.prime_seven.coprime_iff_not_dvd.mpr hb
  have cop : (base i j).Coprime b :=
    ((c2.symm.mul_right (c5.symm.pow_right _)).mul_right (c7.symm.pow_right _)).symm
  have eq : 70*m = base i j * b := by rw [ey,eb]; unfold base; ring
  rw [eq] at hn hz hf ⊢
  have bp := Nat.pos_of_ne_zero bn
  obtain ⟨hi,hj,_,ct⟩ := fiveSeven_limit bp cop hz hf
  rw [Nat.even_iff] at hi hj
  exact ⟨dvd_mul_of_dvd_left (base_multiple (by omega) (by omega)) _,
    ct.trans (monotone_large hn (Nat.dvd_mul_left b _)), fiveSeven_size bp cop hz hf⟩

theorem safe70 {n : ℕ} (hn : 0 < n) (hd : 70 ∣ n)
    (safe : ¬ 2450 ∣ n ∨ (n.primeFactors.filter fun p => 5292 < p).card ≤ 4625 ∨
      n < 2450 * 5293^4626) :
    Zum n ↔ Half n := by
  refine ⟨fun z => ?_, half_zum hn (even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 70) hd))⟩
  by_contra f
  obtain ⟨d,c,l⟩ := obstruction70 hn hd z f
  rcases safe with h | h | h
  · exact h d
  · exact (not_lt_of_ge c) (Nat.lt_succ_of_le h)
  · exact (not_lt_of_ge l) h

end ZFamily
