import ZTower.Center
import ZTower.Primes

/-!
Group the divisors of a coprime product by their component dividing the
second factor. Only its largest component sees the deletion of the product.
-/

namespace ZFamily

open ZTower Finset

variable {a b : ℕ}

private theorem mem_layer {x n : ℕ} (hn : 0 < n) (u : Bool) :
    x ∈ layer u n ↔ x ∣ n ∧ (u = true → x < n) := by
  cases u <;> simp [layer, Nat.mem_divisors, Nat.mem_properDivisors, hn.ne']

private theorem split_layer (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (u : Bool) :
    layer u (a * b) = b.divisors.biUnion (fun d =>
      (layer (if d = b then u else false) a).image (d * ·)) := by
  ext x
  rw [mem_layer (Nat.mul_pos ha hb), Finset.mem_biUnion]
  constructor
  · rintro ⟨hx, hlt⟩
    have he : x.gcd b * x.gcd a = x := by
      rw [mul_comm, ← hc.gcd_mul, Nat.gcd_eq_left hx]
    refine ⟨x.gcd b, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hb.ne'⟩,
      Finset.mem_image.mpr ⟨x.gcd a, (mem_layer ha _).mpr
      ⟨Nat.gcd_dvd_right _ _, ?_⟩, he⟩⟩
    split
    · next heq =>
        intro hu
        rw [heq] at he
        apply (Nat.mul_lt_mul_left hb).mp
        rw [he, mul_comm b]
        exact hlt hu
    · simp
  · rintro ⟨d, hd, hy⟩
    obtain ⟨y, hya, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hya, hlt⟩ := (mem_layer ha _).mp hya
    have hdb := Nat.dvd_of_mem_divisors hd
    rw [mul_comm a b]
    refine ⟨Nat.mul_dvd_mul hdb hya, fun hu => ?_⟩
    by_cases h : d = b
    · rw [if_pos h] at hlt
      rw [h]
      exact Nat.mul_lt_mul_of_pos_left (hlt hu) hb
    · exact (Nat.mul_le_mul_left d (Nat.le_of_dvd ha hya)).trans_lt
        (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne (Nat.le_of_dvd hb hdb) h) ha)

private theorem sum_scaled (hc : a.Coprime b) {s : ℕ → Finset ℕ}
    (hs : ∀ d ∈ b.divisors, ∀ x ∈ s d, x ∣ a) :
    total (b.divisors.biUnion fun d => (s d).image (d * ·)) =
      ∑ d ∈ b.divisors, d * total (s d) := by
  have sep : Set.PairwiseDisjoint (↑b.divisors) (fun d => (s d).image (d * ·)) := by
    intro d hd e he hne
    refine Finset.disjoint_left.mpr ?_
    intro n hn hn'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hn'
    have hdy := hc.symm.of_dvd (Nat.dvd_of_mem_divisors hd) (hs e he y hy)
    have hex := hc.symm.of_dvd (Nat.dvd_of_mem_divisors he) (hs d hd x hx)
    apply hne
    exact Nat.dvd_antisymm
      (hdy.dvd_of_dvd_mul_right (by rw [heq]; exact Nat.dvd_mul_right d x))
      (hex.dvd_of_dvd_mul_right (by rw [← heq]; exact Nat.dvd_mul_right e y))
  rw [total_def, Finset.sum_biUnion sep]
  exact Finset.sum_congr rfl fun d hd => total_scale (Nat.pos_of_mem_divisors hd) (s d)

/-- Multiplicativity of the sum of divisors, in the same notation as the partitions. -/
theorem total_product (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    total (a * b).divisors = total a.divisors * total b.divisors := by
  have h := split_layer ha hb hc false
  simp only [ite_self, layer, Bool.false_eq_true, if_false] at h
  rw [h, sum_scaled hc (s := fun _ => a.divisors)
    (fun _ _ _ hx => Nat.dvd_of_mem_divisors hx), ← Finset.sum_mul, mul_comm]
  rfl

/-- All signed differences on the product. The coefficients are independent
choices from divisor difference sets of the first factor. -/
theorem diff_product (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (u : Bool) (z : ℤ) :
    Diff (layer u (a * b)) z ↔
      ∃ f : ℕ → ℤ,
        (∀ d ∈ b.divisors, Diff (layer (if d = b then u else false) a) (f d)) ∧
        ∑ d ∈ b.divisors, (d : ℤ) * f d = z := by
  let s (d : ℕ) := layer (if d = b then u else false) a
  let blocks (t : ℕ → Finset ℕ) := b.divisors.biUnion fun d => (t d).image (d * ·)
  have hs : ∀ d ∈ b.divisors, ∀ x ∈ s d, x ∣ a :=
    fun _ _ _ hx => ((mem_layer ha _).mp hx).1
  have combine (t : ℕ → Finset ℕ) (ht : ∀ d ∈ b.divisors, t d ⊆ s d) :
      (total (blocks s) : ℤ) - 2 * total (blocks t) =
        ∑ d ∈ b.divisors, (d : ℤ) * ((total (s d) : ℤ) - 2 * total (t d)) := by
    unfold blocks
    rw [sum_scaled hc hs, sum_scaled hc (s := t) (fun d hd x hx => hs d hd x (ht d hd hx)),
      Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    simp only [Nat.cast_mul]
    ring
  rw [split_layer ha hb hc u]
  change Diff (blocks s) z ↔ ∃ f : ℕ → ℤ,
    (∀ d ∈ b.divisors, Diff (s d) (f d)) ∧ ∑ d ∈ b.divisors, (d : ℤ) * f d = z
  constructor
  · rintro ⟨v, hv, hz⟩
    let t (d : ℕ) := (s d).filter fun x => d * x ∈ v
    have ht : ∀ d ∈ b.divisors, t d ⊆ s d := fun _ _ => Finset.filter_subset _ _
    have hv' : blocks t = v := by
      ext y
      constructor
      · intro hy
        obtain ⟨d, _, h⟩ := Finset.mem_biUnion.mp hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
        exact (Finset.mem_filter.mp hx).2
      · intro hy
        obtain ⟨d, hd, h⟩ := Finset.mem_biUnion.mp (hv hy)
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_image.mpr
          ⟨x, Finset.mem_filter.mpr ⟨hx, hy⟩, rfl⟩⟩
    refine ⟨fun d => (total (s d) : ℤ) - 2 * total (t d),
      fun d hd => ⟨t d, ht d hd, rfl⟩, ?_⟩
    rw [← combine t ht, hv', hz]
  · rintro ⟨f, hf, hz⟩
    have choosePart : ∀ d, ∃ v ⊆ s d, d ∈ b.divisors →
        (total (s d) : ℤ) - 2 * total v = f d := by
      intro d
      by_cases h : d ∈ b.divisors
      · obtain ⟨v, hv, he⟩ := hf d h
        exact ⟨v, hv, fun _ => he⟩
      · exact ⟨∅, Finset.empty_subset _, fun hd => (h hd).elim⟩
    obtain ⟨t, ht⟩ := Classical.axiomOfChoice choosePart
    refine ⟨blocks t, Finset.biUnion_mono (fun d _ => Finset.image_subset_image (ht d).1), ?_⟩
    rw [combine t (fun d _ => (ht d).1), ← hz]
    exact Finset.sum_congr rfl fun d hd => congrArg ((d : ℤ) * ·) ((ht d).2 hd)

end ZFamily
