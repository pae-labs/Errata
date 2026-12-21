-- fuzz-upstream: openai-math
import OAI.NumberTheory.Jacobsthal.Model

namespace Refuto.Oracle.Jacobsthal
open OAI.Erdos970.NumberTheoryLean.Targets

-- The integer 1 is the only positive integer with no prime divisors, and every integer is coprime to it.
theorem jacobsthal_bound_zero_one : IsJacobsthalBound 0 1 := sorry

-- The singleton interval containing 2 has no integer coprime to 2.
theorem jacobsthal_not_bound_one_one : ¬ IsJacobsthalBound 1 1 := sorry

-- Two consecutive integers cannot both be divisible by the same prime.
theorem jacobsthal_bound_one_two : IsJacobsthalBound 1 2 := sorry

-- Every integer from 2 through 4 shares a prime divisor with 6.
theorem jacobsthal_not_bound_two_three : ¬ IsJacobsthalBound 2 3 := sorry

-- Any four consecutive integers contain one coprime to each given positive integer with at most two prime divisors.
theorem jacobsthal_bound_two_four : IsJacobsthalBound 2 4 := sorry

-- Every integer from 2 through 6 shares a prime divisor with 30.
theorem jacobsthal_not_bound_three_five : ¬ IsJacobsthalBound 3 5 := sorry

-- Any six consecutive integers contain one coprime to each given positive integer with at most three prime divisors.
theorem jacobsthal_bound_three_six : IsJacobsthalBound 3 6 := sorry

-- Every integer from 2 through 10 shares a prime divisor with 210.
theorem jacobsthal_not_bound_four_nine : ¬ IsJacobsthalBound 4 9 := sorry

-- Any ten consecutive integers contain one coprime to each given positive integer with at most four prime divisors.
theorem jacobsthal_bound_four_ten : IsJacobsthalBound 4 10 := sorry

-- Every integer from 114 through 126 shares a prime divisor with 2310.
theorem jacobsthal_not_bound_five_thirteen : ¬ IsJacobsthalBound 5 13 := sorry

end Refuto.Oracle.Jacobsthal
