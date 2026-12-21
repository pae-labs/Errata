-- fuzz-upstream: openai-math
import OAI.NumberTheory.EgyptianFractions.Defs

namespace Refuto.Oracle.EgyptianFractions
open OAI.Problem337

-- N(1, b) = 1 for every b ≥ 2 (stated in the introduction)
theorem egyptianLength_one_eq_one :
    ∀ b : ℕ, 2 ≤ b → egyptianLength 1 b = 1 := sorry

-- for 1 ≤ a < b, N(a, b) = 1 exactly when a/b is a unit fraction, i.e. a ∣ b
theorem egyptianLength_eq_one_iff_dvd :
    ∀ a b : ℕ, 1 ≤ a → a < b → (egyptianLength a b = 1 ↔ a ∣ b) := sorry

-- the empty sum never represents a positive fraction a/b, so length 0 is never admissible
theorem zero_not_mem_egyptianLengths :
    ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (0 : ℕ) ∉ egyptianLengths a b := sorry

-- if a/b is not a unit fraction, every admissible expansion of a/b has at least two terms
theorem two_le_of_mem_egyptianLengths_of_not_dvd :
    ∀ a b k : ℕ, 1 ≤ a → a < b → ¬ a ∣ b → k ∈ egyptianLengths a b → 2 ≤ k := sorry

-- N(a, b) depends only on the rational a/b: it is invariant under scaling numerator and denominator
theorem egyptianLength_mul_left :
    ∀ a b c : ℕ, 1 ≤ c → egyptianLength (c * a) (c * b) = egyptianLength a b := sorry

-- N(b) is the maximum of N(a, b) over 1 ≤ a < b, so it bounds each N(a, b)
theorem egyptianLength_le_maxEgyptianLength :
    ∀ a b : ℕ, 1 ≤ a → a < b → egyptianLength a b ≤ maxEgyptianLength b := sorry

-- N(b) ≥ 1 for every b ≥ 2 (witnessed by N(1, b) = 1)
theorem one_le_maxEgyptianLength :
    ∀ b : ℕ, 2 ≤ b → 1 ≤ maxEgyptianLength b := sorry

-- 1 has no expansion into at most two distinct unit fractions with a denominator ≥ 2, so D(k) is empty for k ≤ 2
theorem D_eq_empty_of_le_two :
    ∀ k : ℕ, k ≤ 2 → D k = ∅ := sorry

-- 1 = 1/2 + 1/3 + 1/6, and splitting the last term preserves this, so 2 ∈ D(k) for all k ≥ 3
theorem two_mem_D_of_three_le :
    ∀ k : ℕ, 3 ≤ k → (2 : ℕ) ∈ D k := sorry

-- v(k) is the least missing denominator ≥ 2, so v(k) ≥ 2 whenever some denominator is missing
theorem two_le_v_of_nonempty :
    ∀ k : ℕ, (missingDenominators k).Nonempty → 2 ≤ v k := sorry

end Refuto.Oracle.EgyptianFractions
