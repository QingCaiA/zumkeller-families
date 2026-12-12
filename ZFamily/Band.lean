import ZTower.Center
import ZTower.PrimeLimit

/-!
The two radii measure intervals of attainable differences, counting only
the parity of the relevant divisor sum. A power of a fresh prime enlarges
both intervals when the unscaled full interval bridges adjacent translates.
-/

namespace ZFamily
open ZTower

def Band (s : Finset ℕ) (R : ℕ) : Prop :=
  ∀ z : ℤ, z.natAbs ≤ R → z % 2 = (total s : ℤ) % 2 → Diff s z

structure Core (a R : ℕ) : Prop where
  pos : 0 < a
  even : Even a
  lower : a ≤ R
  upper : R ≤ total a.divisors
  parity : R % 2 = total a.divisors % 2
  full : Band a.divisors R
  proper : Band a.properDivisors (R - a)

private theorem split_interval {p R T y : ℕ} (hp : 0 < p) (hlim : p ≤ R + 1)
    (hy : y ≤ R + p * T) :
    ∃ u v : ℕ, u ≤ R ∧ v ≤ T ∧ y = u + p * v := by
  by_cases h : y / p ≤ T
  · have := Nat.mod_lt y hp
    exact ⟨y % p, y / p, by omega, h, (Nat.mod_add_div y p).symm⟩
  · have hlt : p * T ≤ y :=
      (Nat.mul_le_mul_left p (le_of_not_ge h)).trans (Nat.mul_div_le y p)
    exact ⟨y - p * T, T, by omega, le_rfl, by omega⟩

/-- Translate the two intervals to start at zero and divide the lattice
spacing by two. The last block may be used up to its endpoint. -/
theorem Band.join {s t : Finset ℕ} {p R T : ℕ}
    (hs : Band s R) (ht : Band t T)
    (hr : R % 2 = total s % 2) (hq : T % 2 = total t % 2)
    (hp : 0 < p) (hlim : p ≤ R + 1)
    (hd : Disjoint s (t.image (p * ·))) :
    Band (s ∪ t.image (p * ·)) (R + p * T) := by
  intro z habs hz
  rw [blocks_total hp hd] at hz
  have hpar : (R + p * T) % 2 = (total s + p * total t) % 2 := by
    rw [Nat.add_mod, Nat.mul_mod p T, hr, hq, ← Nat.mul_mod, ← Nat.add_mod]
  let y := ((z + ↑(R + p * T)) / 2).toNat
  have hy : y ≤ R + p * T := by unfold y; omega
  have hzy : z = 2 * (y : ℤ) - ↑(R + p * T) := by unfold y; omega
  obtain ⟨u, v, hu, hv, he⟩ := split_interval hp hlim hy
  refine (diff_blocks hp hd z).mpr ⟨2 * (u : ℤ) - R, 2 * (v : ℤ) - T,
    hs _ (by omega) (by omega), ht _ (by omega) (by omega), ?_⟩
  rw [hzy, he]
  simp only [Nat.cast_add, Nat.cast_mul]
  ring

private theorem sigma_one : total (1 : ℕ).divisors = 1 := by simp [total]

private theorem sigma_step {p : ℕ} (hp : p.Prime) (k : ℕ) :
    total (p^(k+1)).divisors = 1 + p * total (p^k).divisors := by
  simpa only [one_mul, sigma_one] using
    total_factor (show 0 < 1 by decide) hp hp.not_dvd_one k

theorem sigma_extend {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (hc : ¬ p ∣ a) (k : ℕ) :
    total (a * p^k).divisors = total a.divisors * total (p^k).divisors := by
  induction k with
  | zero => simp only [pow_zero, sigma_one, mul_one]
  | succ k ih =>
    rw [total_factor ha hp hc, ih, sigma_step hp k]
    ring

theorem Core.proper_parity {a R : ℕ} (h : Core a R) :
    (R - a) % 2 = total a.properDivisors % 2 := by
  have := total_proper_add h.pos
  have := h.parity
  have := h.lower
  omega

/-- Absorb the entire prime power without any condition on its height. -/
theorem Core.extend {a R p : ℕ} (h : Core a R) (hp : p.Prime) (hc : ¬ p ∣ a)
    (hlim : p ≤ R + 1) (k : ℕ) :
    Core (a * p^k) (R * total (p^k).divisors) := by
  induction k with
  | zero => simpa only [pow_zero, sigma_one, mul_one] using h
  | succ k ih =>
    have hR : R * total (p^(k+1)).divisors = R + p * (R * total (p^k).divisors) := by
      rw [sigma_step hp k]
      ring
    have ha : a * p^(k+1) = p * (a * p^k) := by rw [pow_succ]; ring
    refine ⟨Nat.mul_pos h.pos (pow_pos hp.pos _), h.even.mul_right _, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hR, ha]
      exact (Nat.mul_le_mul_left p ih.lower).trans (Nat.le_add_left _ _)
    · rw [sigma_extend h.pos hp hc]
      exact Nat.mul_le_mul_right _ h.upper
    · rw [sigma_extend h.pos hp hc, Nat.mul_mod R, h.parity, ← Nat.mul_mod]
    · change Band (layer false (a * p^(k+1))) _
      rw [layer_split h.pos hp false k, hR]
      exact h.full.join ih.full h.parity ih.parity hp.pos hlim (blocks_disjoint hc _)
    · have hle := Nat.mul_le_mul_left p ih.lower
      change Band (layer true (a * p^(k+1))) _
      rw [layer_split h.pos hp true k, hR, ha,
        show R + p * (R * total (p^k).divisors) - p * (a * p^k) =
            R + p * (R * total (p^k).divisors - a * p^k) by rw [Nat.mul_sub]; omega]
      exact h.full.join ih.proper h.parity ih.proper_parity hp.pos hlim (blocks_disjoint hc _)

end ZFamily
