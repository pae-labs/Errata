-- fuzz-upstream: openai-math
import OAI.NumberTheory.EgyptianFractions.Defs

namespace Refuto.Oracle.EgyptianFractions
open OAI.Problem337

-- N(1, 2) = 1: 1/2 is already a unit fraction with denominator ≥ 2
theorem egyptianLength_one_two : egyptianLength 1 2 = 1 := sorry

-- N(1, b) = 1 for b ≥ 2 (stated in the introduction), smallest nontrivial instance b = 5
theorem egyptianLength_one_five : egyptianLength 1 5 = 1 := sorry

-- 2/3 = 1/2 + 1/6 is an admissible expansion (denominators ≥ 2, strictly increasing)
theorem isEgyptianExpansion_two_thirds :
    IsEgyptianExpansion ((2 : ℚ) / (3 : ℚ)) (![2, 6] : Fin 2 → ℕ) := sorry

-- 2/3 is not a unit fraction, so length 1 is not achievable
theorem one_not_mem_egyptianLengths_two_three : (1 : ℕ) ∉ egyptianLengths 2 3 := sorry

-- N(2, 3) = 2
theorem egyptianLength_two_three : egyptianLength 2 3 = 2 := sorry

-- N(4, 5) = 3: 4/5 = 1/2 + 1/4 + 1/20, and no expansion of length ≤ 2 exists
theorem egyptianLength_four_five : egyptianLength 4 5 = 3 := sorry

-- N(2) = max over a = 1 of N(a, 2) = 1
theorem maxEgyptianLength_two : maxEgyptianLength 2 = 1 := sorry

-- N(3) = max(N(1,3), N(2,3)) = 2
theorem maxEgyptianLength_three : maxEgyptianLength 3 = 2 := sorry

-- N(5) = max(1, 2, 2, 3) = 3
theorem maxEgyptianLength_five : maxEgyptianLength 5 = 3 := sorry

-- the only expansion of 1 into three distinct unit fractions is 1/2 + 1/3 + 1/6, so 6 is a denominator but 4 is not
theorem six_mem_D_three_and_four_not : (6 : ℕ) ∈ D 3 ∧ (4 : ℕ) ∉ D 3 := sorry

end Refuto.Oracle.EgyptianFractions
