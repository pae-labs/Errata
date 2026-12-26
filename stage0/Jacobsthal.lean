import OAI.NumberTheory.Jacobsthal.Model

/-!
# Stage 0 evidence: a quadratic bound for Jacobsthal's function

Small instances checked against the upstream definitions `IsJacobsthalBound`
and `JacobsthalQuadratic`. This file imports the upstream definitions only; it
does not import any module that proves the theorem, so nothing here is derived
from it.

The preprint's introduction defines, for a positive integer `n`, `j(n)` as the
least positive integer `m` such that every interval of `m` consecutive integers
contains an integer coprime to `n`, and
`h(k) = sup { j(n) : n ≥ 1, ω(n) ≤ k }`, where `ω(n)` is the number of distinct
prime divisors of `n` and `ω(1) = 0`. The theorem tested here is the quadratic
bound `h(k) ≪ k²`.

Under that reading `IsJacobsthalBound k m` should say `h(k) ≤ m`. The values
below were worked out by hand from the preprint's wording before being stated
against the upstream definition.

* `h(0) = 1`: only `n = 1` has no prime divisor, and every integer is coprime
  to `1`. The preprint defines `h` for `k ≥ 1`; this is the boundary case.
* `h(1) = 2`: a prime cannot divide two consecutive integers, and `0` is not
  coprime to `2`.
* `h(2) = 4`: `2, 3, 4` are all not coprime to `6`; among four consecutive
  integers two primes cannot cover everything, because the same prime would
  have to divide two integers at distance `2` twice over, forcing both primes
  to be `2`.
* `h(3) ≥ 6`: `2, 3, 4, 5, 6` are all not coprime to `30`.
* `h(4) ≥ 10`: `2, …, 10` are all not coprime to `210`.

The `#print axioms` queries at the end are read by `scripts/stage0.sh`.
-/

namespace Refuto.Stage0.Jacobsthal

open OAI.Erdos970.NumberTheoryLean.Targets

/-! ## Helpers -/

/-- An integer that is not coprime to `n > 0` is divisible by a prime factor of `n`. -/
private theorem exists_factor {n : ℕ} (hn : 0 < n) {x : ℤ} (h : ¬ x.natAbs.Coprime n) :
    ∃ p ∈ n.primeFactors, (p : ℤ) ∣ x := by
  obtain ⟨p, hp, hpx, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩, Int.natCast_dvd.mpr hpx⟩

/-- A number dividing two terms of an interval divides the distance between them. -/
private theorem dvd_gap {p : ℕ} {a : ℤ} {i j : ℕ} (hi : (p : ℤ) ∣ a + (i : ℤ))
    (hj : (p : ℤ) ∣ a + (j : ℤ)) (hij : i ≤ j) : p ∣ j - i := by
  have h := dvd_sub hj hi
  rw [add_sub_add_left_eq_sub, ← Nat.cast_sub hij] at h
  exact Int.natCast_dvd_natCast.mp h

/-- A bound stays a bound when the interval gets longer. -/
private theorem bound_mono {k m m' : ℕ} (h : IsJacobsthalBound k m) (hm : m ≤ m') :
    IsJacobsthalBound k m' := fun n hn hk a =>
  let ⟨i, hi, hc⟩ := h n hn hk a
  ⟨i, lt_of_lt_of_le hi hm, hc⟩

private theorem primeFactors_six : Nat.primeFactors 6 = {2, 3} := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
  rfl

private theorem primeFactors_thirty : Nat.primeFactors 30 = {2, 3, 5} := by
  rw [show (30 : ℕ) = 6 * 5 from rfl, Nat.primeFactors_mul (by norm_num) (by norm_num),
    primeFactors_six, Nat.prime_five.primeFactors]
  rfl

private theorem primeFactors_twoHundredTen : Nat.primeFactors 210 = {2, 3, 5, 7} := by
  rw [show (210 : ℕ) = 30 * 7 from rfl, Nat.primeFactors_mul (by norm_num) (by norm_num),
    primeFactors_thirty, (show Nat.Prime 7 by norm_num).primeFactors]
  rfl

/-! ## No prime divisor: `h(0) = 1` -/

/-- Every interval of length one contains an integer coprime to `1`. -/
theorem bound_zero_one : IsJacobsthalBound 0 1 := by
  intro n hn hk a
  have h1 : n = 1 := by
    have hempty : n.primeFactors = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
    rcases Nat.primeFactors_eq_empty.mp hempty with h | h
    · omega
    · exact h
  subst h1
  exact ⟨0, by norm_num, Nat.coprime_one_right _⟩

/-- The empty interval contains nothing, so `0` is not a bound. -/
theorem not_bound_zero_zero : ¬ IsJacobsthalBound 0 0 := by
  intro h
  obtain ⟨i, hi, -⟩ := h 1 (by norm_num) (by simp) 0
  omega

/-- `h(0) = 1`. -/
theorem bound_zero_iff (m : ℕ) : IsJacobsthalBound 0 m ↔ 1 ≤ m := by
  constructor
  · intro h
    by_contra hm
    exact not_bound_zero_zero (bound_mono h (by omega))
  · exact bound_mono bound_zero_one

/-! ## One prime divisor: `h(1) = 2` -/

/-- A prime power cannot be non-coprime to two consecutive integers. -/
theorem bound_one_two : IsJacobsthalBound 1 2 := by
  intro n hn hk a
  by_contra hno
  have hno' : ∀ i : ℕ, i < 2 → ¬ (a + (i : ℤ)).natAbs.Coprime n :=
    fun i hi hc => hno ⟨i, hi, hc⟩
  obtain ⟨p, hp, dp⟩ := exists_factor hn (hno' 0 (by norm_num))
  obtain ⟨q, hq, dq⟩ := exists_factor hn (hno' 1 (by norm_num))
  obtain rfl : p = q := Finset.card_le_one.mp hk p hp q hq
  have h := dvd_gap dp dq (by norm_num)
  exact (Nat.mem_primeFactors.mp hp).1.ne_one (Nat.dvd_one.mp h)

/-- `0` is not coprime to `2`. -/
theorem not_bound_one_one : ¬ IsJacobsthalBound 1 1 := by
  intro h
  obtain ⟨i, hi, hc⟩ := h 2 (by norm_num) (by rw [Nat.prime_two.primeFactors]; rfl) 0
  interval_cases i
  revert hc
  decide

/-- `h(1) = 2`. -/
theorem bound_one_iff (m : ℕ) : IsJacobsthalBound 1 m ↔ 2 ≤ m := by
  constructor
  · intro h
    by_contra hm
    exact not_bound_one_one (bound_mono h (by omega))
  · exact bound_mono bound_one_two

/-! ## Two prime divisors: `h(2) = 4` -/

/-- Two primes cannot cover four consecutive integers. -/
theorem bound_two_four : IsJacobsthalBound 2 4 := by
  intro n hn hk a
  by_contra hno
  have hno' : ∀ i : ℕ, i < 4 → ¬ (a + (i : ℤ)).natAbs.Coprime n :=
    fun i hi hc => hno ⟨i, hi, hc⟩
  obtain ⟨p0, h0, d0⟩ := exists_factor hn (hno' 0 (by norm_num))
  obtain ⟨p1, h1, d1⟩ := exists_factor hn (hno' 1 (by norm_num))
  obtain ⟨p2, h2, d2⟩ := exists_factor hn (hno' 2 (by norm_num))
  obtain ⟨p3, h3, d3⟩ := exists_factor hn (hno' 3 (by norm_num))
  have pr0 := (Nat.mem_primeFactors.mp h0).1
  have pr1 := (Nat.mem_primeFactors.mp h1).1
  have pr2 := (Nat.mem_primeFactors.mp h2).1
  -- Neighbours are covered by different primes.
  have ne01 : p0 ≠ p1 := by
    rintro rfl
    exact pr0.ne_one (Nat.dvd_one.mp (dvd_gap d0 d1 (by norm_num)))
  have ne12 : p1 ≠ p2 := by
    rintro rfl
    exact pr1.ne_one (Nat.dvd_one.mp (dvd_gap d1 d2 (by norm_num)))
  have ne23 : p2 ≠ p3 := by
    rintro rfl
    exact pr2.ne_one (Nat.dvd_one.mp (dvd_gap d2 d3 (by norm_num)))
  -- With at most two primes available, positions 0 and 2 share one, and so do 1 and 3.
  have e02 : p0 = p2 := by
    by_contra hne
    have := Finset.two_lt_card_iff.mpr ⟨p0, p1, p2, h0, h1, h2, ne01, hne, ne12⟩
    omega
  have e13 : p1 = p3 := by
    by_contra hne
    have := Finset.two_lt_card_iff.mpr ⟨p1, p2, p3, h1, h2, h3, ne12, hne, ne23⟩
    omega
  subst e02 e13
  -- A prime dividing two integers at distance two is `2`; so both primes are `2`.
  have t0 : p0 = 2 :=
    (Nat.prime_dvd_prime_iff_eq pr0 Nat.prime_two).mp (dvd_gap d0 d2 (by norm_num))
  have t1 : p1 = 2 :=
    (Nat.prime_dvd_prime_iff_eq pr1 Nat.prime_two).mp (dvd_gap d1 d3 (by norm_num))
  exact ne01 (t0.trans t1.symm)

/-- `2, 3, 4` are all not coprime to `6`. -/
theorem not_bound_two_three : ¬ IsJacobsthalBound 2 3 := by
  intro h
  obtain ⟨i, hi, hc⟩ := h 6 (by norm_num) (by rw [primeFactors_six]; decide) 2
  interval_cases i <;> revert hc <;> decide

/-- `h(2) = 4`. -/
theorem bound_two_iff (m : ℕ) : IsJacobsthalBound 2 m ↔ 4 ≤ m := by
  constructor
  · intro h
    by_contra hm
    exact not_bound_two_three (bound_mono h (by omega))
  · exact bound_mono bound_two_four

/-! ## Lower bounds for three and four prime divisors -/

/-- `2, 3, 4, 5, 6` are all not coprime to `30`, so `h(3) ≥ 6`. -/
theorem not_bound_three_five : ¬ IsJacobsthalBound 3 5 := by
  intro h
  obtain ⟨i, hi, hc⟩ := h 30 (by norm_num) (by rw [primeFactors_thirty]; decide) 2
  interval_cases i <;> revert hc <;> decide

/-- `2, …, 10` are all not coprime to `210`, so `h(4) ≥ 10`. -/
theorem not_bound_four_nine : ¬ IsJacobsthalBound 4 9 := by
  intro h
  obtain ⟨i, hi, hc⟩ := h 210 (by norm_num) (by rw [primeFactors_twoHundredTen]; decide) 2
  interval_cases i <;> revert hc <;> decide

/-! ## The statement of the theorem -/

/-- The formal statement says `h(k) ≤ C · k²` for one natural number `C` and every `k ≥ 1`. -/
theorem quadratic_iff_nat :
    JacobsthalQuadratic ↔ ∃ C : ℕ, ∀ k : ℕ, 0 < k → IsJacobsthalBound k (C * k ^ 2) := by
  constructor
  · rintro ⟨C, -, h⟩
    refine ⟨⌈C⌉₊, fun k hk => ?_⟩
    obtain ⟨m, hb, hm⟩ := h k hk
    refine bound_mono hb ?_
    have hle : (m : ℝ) ≤ (⌈C⌉₊ : ℝ) * (k : ℝ) ^ 2 :=
      hm.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (sq_nonneg _))
    exact_mod_cast hle
  · rintro ⟨N, h⟩
    refine ⟨N + 1, by positivity, fun k hk => ⟨N * k ^ 2, h k hk, ?_⟩⟩
    push_cast
    nlinarith [sq_nonneg (k : ℝ)]

end Refuto.Stage0.Jacobsthal

#print axioms Refuto.Stage0.Jacobsthal.bound_zero_one
#print axioms Refuto.Stage0.Jacobsthal.not_bound_zero_zero
#print axioms Refuto.Stage0.Jacobsthal.bound_zero_iff
#print axioms Refuto.Stage0.Jacobsthal.bound_one_two
#print axioms Refuto.Stage0.Jacobsthal.not_bound_one_one
#print axioms Refuto.Stage0.Jacobsthal.bound_one_iff
#print axioms Refuto.Stage0.Jacobsthal.bound_two_four
#print axioms Refuto.Stage0.Jacobsthal.not_bound_two_three
#print axioms Refuto.Stage0.Jacobsthal.bound_two_iff
#print axioms Refuto.Stage0.Jacobsthal.not_bound_three_five
#print axioms Refuto.Stage0.Jacobsthal.not_bound_four_nine
#print axioms Refuto.Stage0.Jacobsthal.quadratic_iff_nat
