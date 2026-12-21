-- fuzz-upstream: openai-math
import OAI.NumberTheory.EgyptianFractions.Defs

namespace Refuto.Oracle.EgyptianFractions
open OAI.Problem337

-- The denominator at zero-based index i is at least i + 2.
theorem egyptian_denominator_index_bound :
    ∀ {k : ℕ} {x : ℚ} {n : Fin k → ℕ},
      IsEgyptianExpansion x n → ∀ i : Fin k, i.val + 2 ≤ n i := sorry

-- Scaling the numerator and denominator by the same positive factor preserves all possible lengths.
theorem egyptian_lengths_common_factor :
    ∀ a b c : ℕ, 1 ≤ a → a < b → 1 ≤ c →
      egyptianLengths (c * a) (c * b) = egyptianLengths a b := sorry

-- A proper positive fraction has minimum length one exactly when its numerator divides its denominator.
theorem egyptian_length_one_iff_dvd :
    ∀ a b : ℕ, 1 ≤ a → a < b →
      (egyptianLength a b = 1 ↔ a ∣ b) := sorry

-- A positive minimum length is an attainable length that bounds every attainable length from below.
theorem egyptian_length_eq_iff_least :
    ∀ a b k : ℕ, 1 ≤ a → a < b → 1 ≤ k →
      (egyptianLength a b = k ↔
        k ∈ egyptianLengths a b ∧
          ∀ j : ℕ, j ∈ egyptianLengths a b → k ≤ j) := sorry

-- A bound on the maximum is equivalent to a bound on every positive proper numerator.
theorem max_egyptian_length_le_iff :
    ∀ b l : ℕ, 2 ≤ b →
      (maxEgyptianLength b ≤ l ↔
        ∀ a : ℕ, 1 ≤ a → a < b → egyptianLength a b ≤ l) := sorry

-- Passing to a positive multiple of the denominator can only increase the maximum length.
theorem max_egyptian_length_le_multiple :
    ∀ b c : ℕ, 2 ≤ b → 1 ≤ c →
      maxEgyptianLength b ≤ maxEgyptianLength (c * b) := sorry

-- For lengths of at least two, F counts expansions of one with every denominator at least two.
theorem one_expansion_count_eq_egyptian_count :
    ∀ k : ℕ, 2 ≤ k →
      F k = ({n : Fin k → ℕ | IsEgyptianExpansion (1 : ℚ) n}).ncard := sorry

-- Doubling the denominators of a one-expansion and prepending 2 adds one term.
theorem double_mem_next_denominator_set :
    ∀ k m : ℕ, 2 ≤ k → m ∈ D k → 2 * m ∈ D (k + 1) := sorry

-- The first missing denominator is absent and every eligible smaller denominator occurs.
theorem least_missing_denominator_eq_iff :
    ∀ k m : ℕ, 1 ≤ k → 2 ≤ m →
      (v k = m ↔ m ∉ D k ∧
        ∀ d : ℕ, 2 ≤ d → d < m → d ∈ D k) := sorry

-- Applying two exponentials to the slope times the length recovers the first missing denominator.
theorem prescribed_slope_double_exp :
    ∀ k : ℕ, 1 ≤ k → 2 ≤ v k →
      Real.exp (Real.exp ((k : ℝ) * prescribedSlope k)) = (v k : ℝ) := sorry

end Refuto.Oracle.EgyptianFractions
