-- fuzz-upstream: openai-math
import OAI.NumberTheory.Jacobsthal.Model

namespace Refuto.Oracle.Jacobsthal
open OAI.Erdos970.NumberTheoryLean.Targets

-- Any m ≥ 1 is an admissible bound for k = 0: only n = 1 qualifies, and every integer is coprime to 1 (h(0) = 1).
theorem bound_zero_one : IsJacobsthalBound 0 1 := sorry

-- No window of length 0 works, since n = 1 always qualifies (so j(n) ≥ 1 and h(k) ≥ 1).
theorem not_bound_length_zero (k : ℕ) : ¬ IsJacobsthalBound k 0 := sorry

-- h(1) = 2, upper half: for a prime power n, one of any two consecutive integers is coprime to n.
theorem bound_one_two : IsJacobsthalBound 1 2 := sorry

-- h(1) = 2, lower half: with n = 2 and a = 0, the single integer 0 is not coprime to 2.
theorem not_bound_one_one : ¬ IsJacobsthalBound 1 1 := sorry

-- h(2) = 4, upper half: if n has at most two prime factors, any 4 consecutive integers contain one coprime to n.
theorem bound_two_four : IsJacobsthalBound 2 4 := sorry

-- h(2) = 4, lower half: j(6) = 4, since 2, 3, 4 all share a factor with 6.
theorem not_bound_two_three : ¬ IsJacobsthalBound 2 3 := sorry

-- h(3) ≥ 6: j(30) = 6, since 2, 3, 4, 5, 6 all share a factor with 30.
theorem not_bound_three_five : ¬ IsJacobsthalBound 3 5 := sorry

-- h(4) ≥ 10: j(210) = 10, since 2, …, 10 all share a factor with 210.
theorem not_bound_four_nine : ¬ IsJacobsthalBound 4 9 := sorry

-- Monotonicity: a longer window is still admissible, and a bound for k also works for every k' ≤ k.
theorem bound_mono (k k' m m' : ℕ) (hk : k' ≤ k) (hm : m ≤ m') :
    IsJacobsthalBound k m → IsJacobsthalBound k' m' := sorry

end Refuto.Oracle.Jacobsthal
