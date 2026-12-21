-- fuzz-upstream: openai-math
import OAI.NumberTheory.Jacobsthal.Model

namespace Refuto.Oracle.Jacobsthal
open OAI.Erdos970.NumberTheoryLean.Targets

-- A bound still works with fewer allowed prime divisors and longer intervals.
theorem bound_monotone (k₁ k₂ m₁ m₂ : ℕ) :
    k₁ ≤ k₂ → m₁ ≤ m₂ →
    IsJacobsthalBound k₂ m₁ → IsJacobsthalBound k₁ m₂ := sorry

-- With no prime divisors, every integer is coprime to the only eligible modulus, 1.
theorem bound_with_no_prime_divisors (m : ℕ) :
    IsJacobsthalBound 0 m ↔ 0 < m := sorry

-- Two consecutive integers suffice for a prime power, and modulus 2 requires two.
theorem bound_with_one_prime_divisor (m : ℕ) :
    IsJacobsthalBound 1 m ↔ 2 ≤ m := sorry

-- Each interval must contain an integer avoiding every prime in any allowed set.
theorem bound_iff_avoiding_prime_sets (k m : ℕ) :
    IsJacobsthalBound k m ↔
      ∀ s : Finset ℕ, s.card ≤ k →
        (∀ p ∈ s, Nat.Prime p) →
        ∀ a : ℤ, ∃ i : ℕ, i < m ∧
          ∀ p ∈ s, ¬ p ∣ (a + (i : ℤ)).natAbs := sorry

-- Translating by a multiple of the modulus lets us check only nonnegative starts.
theorem bound_iff_nonnegative_starts (k m : ℕ) :
    IsJacobsthalBound k m ↔
      ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
        ∀ a : ℕ, ∃ i : ℕ, i < m ∧ (a + i).Coprime n := sorry

-- The prime divisors of (2k)! cover every integer from 2 through 2k and number at most k.
theorem bound_at_least_twice_prime_count (k m : ℕ) :
    IsJacobsthalBound k m → 2 * k ≤ m := sorry

-- Among k+1 offsets spaced by k! that avoid the small primes, each larger prime rules out at most one.
theorem factorial_interval_bound (k : ℕ) :
    IsJacobsthalBound k ((k + 1) * Nat.factorial k) := sorry

-- Each of r disjoint blocks of length m contributes a distinct coprime integer.
theorem bound_gives_multiple_coprime_offsets (k m r : ℕ) :
    IsJacobsthalBound k m →
      ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
        ∀ a : ℤ, ∃ s : Finset ℕ, r ≤ s.card ∧
          ∀ i ∈ s, i < r * m ∧ (a + (i : ℤ)).natAbs.Coprime n := sorry

-- A quadratic bound for all sufficiently large indices extends to all positive indices by increasing its constant.
theorem quadratic_iff_eventual_quadratic_bounds :
    JacobsthalQuadratic ↔
      ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, 0 < K ∧
        ∀ k : ℕ, K ≤ k →
          ∃ m : ℕ, IsJacobsthalBound k m ∧
            (m : ℝ) ≤ C * (k : ℝ) ^ 2 := sorry

end Refuto.Oracle.Jacobsthal
