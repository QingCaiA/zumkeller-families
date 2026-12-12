import ZFamily.Band
import ZFamily.Coeff
import ZFamily.Cubic

namespace ZFamily
open ZTower Finset

variable {a R b U V : ℕ}

theorem Core.odd (h : Core a R) (hb : 0 < b) (hc : a.Coprime b)
    (hf : ¬ Half (a*b)) : Odd (total a.divisors) := by
  apply Nat.not_even_iff_odd.mp
  intro he
  have p := Nat.even_iff.mp he
  have q := Nat.even_iff.mp h.even
  have s := total_proper_add h.pos
  apply hf
  apply (diff_product h.pos hb hc true 0).mpr
  refine ⟨fun _ => 0, ?_, by simp⟩
  intro d _
  by_cases e : d = b
  · rw [if_pos e]
    exact h.proper 0 (by simp) (by omega)
  · rw [if_neg e]
    exact h.full 0 (by simp) (by omega)

/-- A missing top coefficient forces the sum of all smaller blocks to be large. -/
theorem Core.mass (h : Core a R) (hb : 0 < b) (hc : a.Coprime b)
    (hz : Zum (a*b)) (hf : ¬ Half (a*b)) :
    b * (total a.divisors + (R-a)) < total (a*b).divisors := by
  obtain ⟨f,H,eq⟩ := (diff_product h.pos hb hc false 0).mp hz
  simp only [ite_self] at H
  have mem := Nat.mem_divisors_self b hb.ne'
  have gap : R-a < (f b).natAbs := by
    by_contra! le
    apply hf
    refine (diff_product h.pos hb hc true 0).mpr ⟨f,?_,eq⟩
    intro d hd
    split
    · next e =>
      subst d
      have hpar : Diff a.divisors (f b) := H b mem
      obtain ⟨_,_,he⟩ := hpar
      have := total_proper_add h.pos
      have := Nat.even_iff.mp h.even
      exact h.proper _ le (by omega)
    · exact H d hd
  rw [← Nat.insert_self_properDivisors hb.ne', sum_insert Nat.properDivisors.not_self_mem] at eq
  have cost : b * (f b).natAbs ≤ total b.properDivisors * total a.divisors := by
    have ex : (b : ℤ) * f b = -∑ d ∈ b.properDivisors, (d : ℤ) * f d := by omega
    have e : b * (f b).natAbs = (∑ d ∈ b.properDivisors, (d : ℤ) * f d).natAbs := by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_neg] using congrArg Int.natAbs ex
    have bound (s : Finset ℕ) : (∑ d ∈ s, (d : ℤ) * f d).natAbs ≤
        ∑ d ∈ s, ((d : ℤ) * f d).natAbs := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert d s hn ih =>
        rw [sum_insert hn, sum_insert hn]
        exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
    rw [e]
    refine le_trans (bound _) ?_
    rw [total_def, Finset.sum_mul]
    apply sum_le_sum
    intro d hd
    have hbound := diff_bounds (H d (Nat.properDivisors_subset_divisors hd))
    change -(total a.divisors : ℤ) ≤ f d ∧ f d ≤ total a.divisors at hbound
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [total_product h.pos hb hc, ← total_proper_add hb]
  have lt := (Nat.mul_lt_mul_of_pos_left gap hb).trans_le cost
  nlinarith only [lt]

private theorem compare_cube {S T k r : ℕ}
    (hk : 0 < k) (hi : (U+V)*S < U*T) (lo : k*T^3 ≤ (k+3*r)*S^3) :
    (3*U^2*V + 3*U*V^2 + V^3)*k < 3*U^3*r := by
  have mul := Nat.mul_le_mul_left (U^3) lo
  have lt := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hi (by decide : 3 ≠ 0)) hk
  have eq : U^3 * (k*T^3) = k * (U*T)^3 := by ring
  rw [eq] at mul
  have h := lt.trans_le mul
  apply Nat.lt_of_mul_lt_mul_right (a := S^3)
  nlinarith only [h]


/-- V/U is any lower bound on the ratio of proper radius to full divisor sum. -/
theorem Core.limit (h : Core a R) (hb : 0 < b) (hc : a.Coprime b)
    (hu : 0 < U) (_hv : 0 < V) (hr : V * total a.divisors ≤ U * (R-a))
    (hz : Zum (a*b)) (hf : ¬ Half (a*b)) :
    (3*U^2*V + 3*U*V^2 + V^3)*(R-1) < 3*U^3*(b.primeFactors.filter fun p => R+1 < p).card := by
  induction b using Nat.strong_induction_on generalizing a R with
  | h b ih =>
    have mass := h.mass hb hc hz hf
    have ne : b ≠ 1 := by
      intro e
      simp [e] at mass
    let p := b.minFac
    have hp : p.Prime := Nat.minFac_prime ne
    have hd : p ∣ b := Nat.minFac_dvd _
    by_cases small : p ≤ R + 1
    · obtain ⟨e,c,hpc,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb.ne' p hp.ne_one
      have he : e ≠ 0 := by
        rintro rfl
        simp [eq] at hd
        exact hpc hd
      have hc0 : 0 < c := Nat.pos_of_dvd_of_pos ⟨p^e,eq.trans (mul_comm _ _)⟩ hb
      have clt : c < b := by
        rw [eq]
        simpa using Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow he hp.one_lt) hc0
      have hpa : ¬ p ∣ a := hp.coprime_iff_not_dvd.mp
        (hc.symm.of_dvd hd (dvd_refl _))
      have cd : c ∣ b := ⟨_,eq.trans (mul_comm _ _)⟩
      have cop : (a * p^e).Coprime c := ((hc.of_dvd (dvd_refl _) cd).symm.mul_right
        ((hp.coprime_iff_not_dvd.mpr hpc).symm.pow_right e)).symm
      have weight : p^e ≤ total (p^e).divisors := by
        have := total_proper_add (pow_pos hp.pos e)
        omega
      have hR : R ≤ R * total (p^e).divisors :=
        Nat.le_mul_of_pos_right _ ((pow_pos hp.pos e).trans_le weight)
      have ratio : V * total (a * p^e).divisors ≤
          U * (R * total (p^e).divisors - a * p^e) := by
        rw [sigma_extend h.pos hp hpa, ← mul_assoc]
        apply (Nat.mul_le_mul_right _ hr).trans
        rw [mul_assoc, Nat.sub_mul]
        exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ weight) _)
      have prod : a * p^e * c = a*b := by rw [mul_assoc, ← eq]
      have recBound := ih _ clt (h.extend hp hpa small e) hc0 cop ratio
        (prod.symm ▸ hz) (prod.symm ▸ hf)
      refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hR 1))
        (recBound.trans_le (Nat.mul_le_mul_left _ (card_le_card ?_)))
      intro q hq
      obtain ⟨m,l⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨Nat.primeFactors_mono cd hb.ne' m, by omega⟩
    · have le := h.lower
      have apos := h.pos
      have all : (b.primeFactors.filter fun q => R+1 < q) = b.primeFactors := by
        apply filter_true_of_mem
        intro q hq
        obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hq
        exact lt_of_lt_of_le (lt_of_not_ge small) (Nat.minFac_le_of_dvd pr.two_le d)
      rw [all]
      have hodd := Nat.odd_iff.mp (h.odd hb hc hf)
      have pa := h.parity
      have ev := Nat.even_iff.mp h.even
      have ls := sigma_cube_bound (k := R-1) h.pos hb (by omega) (by
        intro q hmem
        obtain ⟨hq,hqb,_⟩ := Nat.mem_primeFactors.mp hmem
        have qq : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqb
        omega)
      refine compare_cube (by omega) ?_ ls
      calc
        _ = U * (b * total a.divisors) + b * (V * total a.divisors) := by ring
        _ ≤ U * (b * total a.divisors) + b * (U * (R-a)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left b hr) _
        _ = U * (b * (total a.divisors + (R-a))) := by ring
        _ < _ := Nat.mul_lt_mul_of_pos_left mass hu

end ZFamily
