import ZFamily.Practical

namespace ZFamily

open ZTower Finset

/- A step of size three is possible because primes above three skip both
even numbers and multiples of three.  The extra unit of slack at primes
congruent to 2 mod 3 pays for a possible gap of only two. -/
private def room (k p : ℕ) := k+2 ≤ p ∧ (k+3 ≤ p ∨ p % 3 = 1)

private theorem advance {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hk : 2 ≤ k)
    (h : room k p) (lt : p < q) : room (k+3) q := by
  unfold room at *
  have p2 := hp.eq_two_or_odd
  have q2 := hq.eq_two_or_odd
  have p3 : p % 3 ≠ 0 := by
    intro hz
    have := (Nat.dvd_prime hp).mp (Nat.dvd_iff_mod_eq_zero.mpr hz)
    omega
  have q3 : q % 3 ≠ 0 := by
    intro hz
    have := (Nat.dvd_prime hq).mp (Nat.dvd_iff_mod_eq_zero.mpr hz)
    omega
  by_cases large : p + 4 ≤ q
  · omega
  have gap : q = p + 2 := by omega
  omega

private theorem cube_step {p k u v : ℕ} (hp : k+2 ≤ p)
    (h : (p-1)*v ≤ p*u) : k*v^3 ≤ (k+3)*u^3 := by
  have poly : k*p^3 ≤ (k+3)*(p-1)^3 := by
    let x := p-1
    have bound : k+1 ≤ x := by unfold x; omega
    have mul := Nat.mul_le_mul_right (3*x^2+3*x+1) bound
    change k*p^3 ≤ (k+3)*x^3
    rw [show p = x+1 by omega]
    linarith only [mul, Nat.zero_le x]
  have pow := Nat.pow_le_pow_left h 3
  rw [Nat.mul_pow, Nat.mul_pow] at pow
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0 < p-1 by omega) (n := 3))
  calc
    _ = k*((p-1)^3*v^3) := by ring
    _ ≤ k*(p^3*u^3) := Nat.mul_le_mul_left k pow
    _ = (k*p^3)*u^3 := by ring
    _ ≤ ((k+3)*(p-1)^3)*u^3 := Nat.mul_le_mul_right _ poly
    _ = _ := by ring

private theorem one_support {x t p : ℕ} (hx : 0 < x) (ht : 0 < t)
    (support : t.primeFactors = {p}) :
    (p-1)*total (x*t).divisors ≤ p*(t*total x.divisors) := by
  have t1 : t ≠ 1 := by
    intro heq
    have h : p ∈ t.primeFactors := by rw [support]; exact mem_singleton_self _
    simp [heq] at h
  have mem : t.minFac ∈ t.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime t1, Nat.minFac_dvd t, ht.ne'⟩
  have bound := outside_mass hx ht
  rw [support, mem_singleton] at mem
  rw [support, mem, card_singleton, one_mul] at bound
  let s := x.divisors.image (t * ·)
  have rest : total ((x*t).divisors \ s) + t*total x.divisors = total (x*t).divisors := by
    rw [← total_scale ht]
    exact sum_sdiff (scaled_divisors_subset hx ht)
  rw [Nat.sub_mul, one_mul, Nat.sub_le_iff_le_add]
  calc
    _ = p*(total ((x*t).divisors \ s) + t*total x.divisors) := congrArg (p * ·) rest.symm
    _ = _ := by rw [mul_add]
    _ ≤ _ := by simpa only [add_comm] using Nat.add_le_add_right bound (p*(t*total x.divisors))

private theorem cube_all {a b k : ℕ} (ha : 0 < a) (hb : 0 < b) (hk : 2 ≤ k)
    (allowed : ∀ p ∈ b.primeFactors, room k p) :
    k*(total (a*b).divisors)^3 ≤ (k + 3*b.primeFactors.card)*(b*total a.divisors)^3 := by
  induction b using Nat.strong_induction_on generalizing k with
  | h b ih =>
    by_cases stop : b = 1
    · simp [stop]
    let p := b.minFac
    have hp : p.Prime := Nat.minFac_prime stop
    have pin : p ∈ b.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd _, hb.ne'⟩
    obtain ⟨e, c, absent, factor⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb.ne' p hp.ne_one
    have eh : e ≠ 0 := by
      intro zero
      rw [zero, pow_zero, one_mul] at factor
      exact absent (factor ▸ Nat.dvd_of_mem_primeFactors pin)
    let t := p^e
    have ht : 0 < t := Nat.pow_pos hp.pos
    have ht1 : 1 < t := Nat.one_lt_pow eh hp.one_lt
    have hc : 0 < c := Nat.pos_of_mul_pos_left (show 0 < t*c from factor ▸ hb)
    have lc : c < b := by
      rw [factor]
      exact lt_of_eq_of_lt (one_mul c).symm (Nat.mul_lt_mul_of_pos_right ht1 hc)
    have onlyP : t.primeFactors = {p} := Nat.primeFactors_prime_pow eh hp
    have fresh : p ∉ c.primeFactors := fun h => absent (Nat.dvd_of_mem_primeFactors h)
    have add : b.primeFactors = insert p c.primeFactors := by
      rw [factor, Nat.primeFactors_mul ht.ne' hc.ne', onlyP, ← insert_eq]
    have next : ∀ q ∈ c.primeFactors, room (k+3) q := by
      intro q hq
      have pr := Nat.prime_of_mem_primeFactors hq
      have inc : q ∈ b.primeFactors := by rw [add]; exact mem_insert_of_mem hq
      have le : p ≤ q := Nat.minFac_le_of_dvd pr.two_le (Nat.dvd_of_mem_primeFactors inc)
      exact advance hp pr hk (allowed p pin) (lt_of_le_of_ne le (fun eq => fresh (eq ▸ hq)))
    have first := cube_step (allowed p pin).1 (one_support (Nat.mul_pos ha hc) ht onlyP)
    have tail := ih c lc hc (show 2 ≤ k+3 by omega) next
    have size : k+3*b.primeFactors.card = k+3+3*c.primeFactors.card := by
      rw [add, card_insert_of_not_mem fresh]
      omega
    have eq : a*b = a*c*t := by rw [factor]; unfold t; ring
    rw [eq, size]
    refine first.trans ?_
    rw [Nat.mul_pow, mul_left_comm (k+3) (t^3)]
    refine (Nat.mul_le_mul_left (t^3) tail).trans ?_
    rw [factor]
    unfold t
    exact le_of_eq (by ring)

/-- Relative cubic bound for the divisor sum.  Each prime factor of the
cofactor must be at least `k+3`. There is no coprimality requirement. -/
theorem sigma_cube_bound {a b k : ℕ} (ha : 0 < a) (hb : 0 < b) (hk : 2 ≤ k)
    (low : ∀ p ∈ b.primeFactors, k+3 ≤ p) :
    k*(total (a*b).divisors)^3 ≤ (k + 3*b.primeFactors.card)*(b*total a.divisors)^3 := by
  apply cube_all ha hb hk
  intro p hp
  have := low p hp
  exact ⟨by omega, Or.inl this⟩

private theorem numeric_limit {s r : ℕ} (hs : 3 ≤ s)
    (estimate : (s-1)*(3*s+3)^3 ≤ 8*(s-1+3*r)*s^3) : 19*s+55 < 24*r := by
  by_cases small : s = 3
  · subst s
    norm_num at estimate
    omega
  by_contra! neg
  have left := Nat.mul_le_mul_right (s^3) neg
  have right := Nat.mul_le_mul_right s (Nat.pow_le_pow_left (show 4 ≤ s by omega) 2)
  have dec : s-1+1 = s := by omega
  have ca := congrArg (fun x : ℕ => x*(3*s+3)^3) dec
  have cb := congrArg (fun x : ℕ => x*s^3) dec
  dsimp only at ca cb
  linarith only [ca, cb, left, right, estimate, hs]

private theorem terminal_limit {a b : ℕ} (ha : 0 < a) (he : Even a)
    (hq : QuasiPractical a) (hb : 0 < b) (hz : Zum (a*b)) (hf : ¬ Half (a*b))
    (rough : ∀ p ∈ b.primeFactors, total a.divisors+2 ≤ p) :
    19*total a.divisors + 55 < 24*b.primeFactors.card := by
  let s := total a.divisors
  have sl : 2*a ≤ s+1 := hq.sigma_lower ha he
  have ae := Nat.even_iff.mp he
  have hs : 3 ≤ s := by omega
  have inc : b*(3*s+3) ≤ 2*total (a*b).divisors := by
    calc
      _ ≤ b*(2*(2*s-a+2)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*(b*(2*s-a+2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 (practical_divisor_bound ha he hb hq hz hf)
  have low : ∀ p ∈ b.primeFactors, s-1+3 ≤ p := by
    intro p hp
    have : s+2 ≤ p := rough p hp
    omega
  have upper := sigma_cube_bound ha hb (show 2 ≤ s-1 by omega) low
  apply numeric_limit hs
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hb (n := 3))
  calc
    _ = (s-1)*(b*(3*s+3))^3 := by ring
    _ ≤ (s-1)*(2*total (a*b).divisors)^3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left inc _)
    _ = 8*((s-1)*(total (a*b).divisors)^3) := by ring
    _ ≤ 8*((s-1+3*b.primeFactors.card)*(b*s)^3) := Nat.mul_le_mul_left 8 upper
    _ = _ := by ring

/-- Enlarge a chosen practical part until no prime of the remaining
cofactor can be absorbed. -/
theorem maximal_extension {a b : ℕ} (ha : 0 < a) (he : Even a)
    (hq : QuasiPractical a) (hb : 0 < b) :
    ∃ u : ℕ, 0 < u ∧ u ∣ b ∧ QuasiPractical (a*u) ∧
      ∀ p ∈ (b/u).primeFactors, total (a*u).divisors+2 ≤ p := by
  classical
  let choices := b.divisors.filter fun d => QuasiPractical (a*d)
  have nonempty : choices.Nonempty := by
    refine ⟨1, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, hb.ne'⟩, ?_⟩⟩
    simpa using hq
  let u := choices.max' nonempty
  obtain ⟨div, qu⟩ := mem_filter.mp (choices.max'_mem nonempty)
  have hu : 0 < u := Nat.pos_of_mem_divisors div
  have dub : u ∣ b := Nat.dvd_of_mem_divisors div
  have hau := Nat.mul_pos ha hu
  have eau := he.mul_right u
  have rough : ∀ p ∈ (b/u).primeFactors, total (a*u).divisors+2 ≤ p := by
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    by_contra! h
    have ext := practical_extend hau eau qu pr.pos (by omega)
    have du : u*p ∣ b := (Nat.dvd_div_iff_mul_dvd dub).mp (Nat.dvd_of_mem_primeFactors hp)
    have input : u*p ∈ choices := by
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨du, hb.ne'⟩, ?_⟩
      rw [← mul_assoc]
      exact ext
    have cap : u*p ≤ u := choices.le_max' _ input
    exact not_le_of_gt (lt_of_eq_of_lt (mul_one u).symm
      (Nat.mul_lt_mul_of_pos_left pr.one_lt hu)) cap
  exact ⟨u, hu, dub, qu, rough⟩

/-- In any counterexample, even after choosing an arbitrary even
quasi-practical divisor, its cofactor must retain many distinct prime factors. -/
theorem practical_limit_cubic {a b : ℕ} (ha : 0 < a) (he : Even a)
    (hq : QuasiPractical a) (hb : 0 < b) (hz : Zum (a*b)) (hf : ¬ Half (a*b)) :
    19*total a.divisors + 55 <
      24*(b.primeFactors.filter fun p => total a.divisors + 1 < p).card := by
  obtain ⟨u, hu, dub, qu, rough⟩ := maximal_extension ha he hq hb
  have hau := Nat.mul_pos ha hu
  have eau := he.mul_right u
  have rem := Nat.div_pos (Nat.le_of_dvd hb dub) hu
  have eq : a*u*(b/u) = a*b := by rw [mul_assoc, Nat.mul_div_cancel' dub]
  have sharp := terminal_limit hau eau qu rem (eq.symm ▸ hz) (eq.symm ▸ hf) rough
  have wt := total_mono_sub (Nat.divisors_subset_of_dvd hau.ne' (Nat.dvd_mul_right a u))
  have ct : (b/u).primeFactors.card ≤
      (b.primeFactors.filter fun p => total a.divisors + 1 < p).card := by
    apply card_le_card
    intro p hp
    have low := rough p hp
    exact mem_filter.mpr ⟨Nat.primeFactors_mono (Nat.div_dvd_of_dvd dub) hb.ne' hp, by omega⟩
  omega

end ZFamily
