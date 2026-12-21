-- fuzz-upstream: openai-math
-- The claims of ../EgyptianFractions.lean, importing OAI.NumberTheory.EgyptianFractions.Defs, the module the planted edits change, in place of ComparatorChallenges.EgyptianFractions.
import OAI.NumberTheory.EgyptianFractions.Defs

/- OpenAI, Short Egyptian fractions (2026), §1, §§6–8.
Finite checks of minimum length, counting, exact markers, and first absence.
They do not test eventual growth, the coefficient 257 / log 2, or the slope bounds. -/
namespace Refuto.Oracle.EgyptianFractions

open OAI.Problem337

-- 5/6 = 1/2 + 1/3, and 6/5 is not an integer denominator.
theorem five_sixths_length_agrees : egyptianLength 5 6 = 2 := sorry

theorem five_sixths_witness_agrees :
    IsEgyptianExpansion (5 / 6 : ℚ) (![2, 3] : Fin 2 → ℕ) := sorry

-- For b = 4 the three lengths are 1, 1, 2: the last uses 1/2 + 1/4.
-- The unreduced middle fraction 2/4 is included.
theorem denominator_four_max_agrees : maxEgyptianLength 4 = 2 := sorry

-- Denominator 1 is admitted for expansions of one, unlike proper fractions.
theorem singleton_one_tuple_agrees :
    OneExpansions 1 = {(![1] : Fin 1 → ℕ)} := sorry

-- At length two one cannot use 1, and 1/2 + 1/3 < 1.
-- At length three the least denominator must be 2 (otherwise even
-- 1/3 + 1/4 + 1/5 < 1). The next is at most 4; 4 would force a
-- repeated 4, so the only sorted tuple is (2, 3, 6).
theorem no_two_term_one_agrees : F 2 = 0 := sorry

theorem three_term_tuple_agrees :
    OneExpansions 3 = {(![2, 3, 6] : Fin 3 → ℕ)} := sorry

theorem three_term_count_agrees : F 3 = 1 := sorry

-- Split 1/3 as 1/4 + 1/12, leaving the original largest denominator 6.
theorem largest_marker_padding_agrees :
    IsOneExpansion (![2, 3, 6] : Fin 3 → ℕ) ∧
    IsOneExpansion (![2, 4, 6, 12] : Fin 4 → ℕ) := sorry

-- 1/2 + 1/3 leaves 1/6, which is 1/7 + 1/42. This checks a concrete
-- exact marker and the length parameter, not Proposition 8.1's inequality.
theorem seven_marker_length_agrees : 7 ∈ D 4 ∧ 7 ∉ D 3 := sorry

-- The unique triple gives exactly 2, 3, 6 as eligible denominators.
-- In particular, 4 is missing even though a larger denominator occurs.
theorem three_term_markers_agree : D 3 = ({2, 3, 6} : Set ℕ) := sorry

theorem first_missing_at_three_agrees : v 3 = 4 := sorry

end Refuto.Oracle.EgyptianFractions
