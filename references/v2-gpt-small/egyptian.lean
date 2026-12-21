-- fuzz-upstream: openai-math
import OAI.NumberTheory.EgyptianFractions.Defs

namespace Refuto.Oracle.EgyptianFractions
open OAI.Problem337

def oracleDenominatorPair (a b : ℕ) : Fin 2 → ℕ :=
  fun i => if i = 0 then a else b

-- Egyptian expansions require increasing denominators, even when another ordering has the same sum.
theorem egyptian_expansion_checks_order :
    IsEgyptianExpansion (5 / 6 : ℚ) (oracleDenominatorPair 2 3) ∧
    ¬ IsEgyptianExpansion (5 / 6 : ℚ) (oracleDenominatorPair 3 2) := sorry

-- The admissible lengths for one half include both one and two.
theorem one_half_has_two_admissible_lengths :
    1 ∈ egyptianLengths 1 2 ∧ 2 ∈ egyptianLengths 1 2 := sorry

-- The minimum lengths of one half and four fifths are one and three.
theorem small_minimum_egyptian_lengths :
    egyptianLength 1 2 = 1 ∧ egyptianLength 4 5 = 3 := sorry

-- For denominator three, the maximum is attained at numerator two and equals two.
theorem max_egyptian_length_three :
    maxEgyptianLength 3 = 2 ∧ egyptianLength 2 3 = 2 := sorry

-- The singleton denominator one represents unity, while repeating denominator two is forbidden.
theorem one_expansions_check_singleton_and_repetition :
    (fun _ : Fin 1 => (1 : ℕ)) ∈ OneExpansions 1 ∧
    oracleDenominatorPair 2 2 ∉ OneExpansions 2 := sorry

-- The numbers of unity expansions of lengths one, two, and three are one, zero, and one.
theorem first_three_unity_expansion_counts :
    F 1 = 1 ∧ F 2 = 0 ∧ F 3 = 1 := sorry

-- The three-term unity expansion uses exactly the denominators two, three, and six.
theorem three_term_unity_denominators :
    D 3 = ({2, 3, 6} : Set ℕ) := sorry

-- Four is missing from three-term unity expansions, and six occurs.
theorem three_term_missing_denominator_membership :
    4 ∈ missingDenominators 3 ∧ 6 ∉ missingDenominators 3 := sorry

-- The least missing denominators for two and three terms are two and four.
theorem first_missing_denominators_at_two_and_three :
    v 2 = 2 ∧ v 3 = 4 := sorry

-- At three terms the prescribed slope is the iterated natural logarithm of four divided by three.
theorem prescribed_slope_at_three :
    prescribedSlope 3 = Real.log (Real.log (4 : ℝ)) / (3 : ℝ) := sorry

end Refuto.Oracle.EgyptianFractions
