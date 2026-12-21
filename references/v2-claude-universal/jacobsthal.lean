-- fuzz-upstream: openai-math
import OAI.NumberTheory.Jacobsthal.Model

namespace Refuto.Oracle.Jacobsthal
open OAI.Erdos970.NumberTheoryLean.Targets

-- Enlarging the window length preserves being a Jacobsthal bound (j(n) is the least such m).
theorem isJacobsthalBound_mono_right {k m m' : ℕ} (h : IsJacobsthalBound k m) (hm : m ≤ m') :
    IsJacobsthalBound k m' := sorry

-- Being a bound for ω(n) ≤ k implies being a bound for ω(n) ≤ k' when k' ≤ k (h is monotone in k).
theorem isJacobsthalBound_anti_left {k k' m : ℕ} (h : IsJacobsthalBound k m) (hk : k' ≤ k) :
    IsJacobsthalBound k' m := sorry

-- ω(n) = 0 forces n = 1, so j(1) = 1, i.e. h(0) = 1: bounds for k = 0 are exactly m ≥ 1.
theorem isJacobsthalBound_zero_iff : ∀ m : ℕ, IsJacobsthalBound 0 m ↔ 1 ≤ m := sorry

-- No k admits the window length 0 (n = 1 is always allowed and j(1) = 1 > 0).
theorem not_isJacobsthalBound_zero : ∀ k : ℕ, ¬ IsJacobsthalBound k 0 := sorry

-- For prime powers j(p^e) = 2, so h(1) = 2: bounds for k = 1 are exactly m ≥ 2.
theorem isJacobsthalBound_one_iff : ∀ m : ℕ, IsJacobsthalBound 1 m ↔ 2 ≤ m := sorry

-- j(6) = 4 (the block 2,3,4 avoids units mod 6), so for k ≥ 2 every bound is at least 4.
theorem four_le_of_isJacobsthalBound :
    ∀ k m : ℕ, 2 ≤ k → IsJacobsthalBound k m → 4 ≤ m := sorry

-- j(30) = 6 (the block 2,…,6 avoids units mod 30), so for k ≥ 3 every bound is at least 6.
theorem six_le_of_isJacobsthalBound :
    ∀ k m : ℕ, 3 ≤ k → IsJacobsthalBound k m → 6 ≤ m := sorry

-- Trivial CRT lower bound h(k) ≥ k + 1: k primes can cover k consecutive integers.
theorem succ_le_of_isJacobsthalBound :
    ∀ k m : ℕ, IsJacobsthalBound k m → k + 1 ≤ m := sorry

-- The quadratic bound target follows from having k² as a Jacobsthal bound for every k ≥ 1 (C = 1).
theorem jacobsthalQuadratic_of_sq_bound
    (h : ∀ k : ℕ, 0 < k → IsJacobsthalBound k (k ^ 2)) : JacobsthalQuadratic := sorry

end Refuto.Oracle.Jacobsthal
