-- fuzz-upstream: openai-math
-- The claims of ../Jacobsthal.lean, importing OAI.NumberTheory.Jacobsthal.Model, the module the planted edits change, in place of ComparatorChallenges.Jacobsthal.
import OAI.NumberTheory.Jacobsthal.Model

/- OpenAI, A quadratic bound for Jacobsthal's function (2026), §1, p. 2.
These probes check the bound predicate over arbitrary integer translates and
at most k distinct primes. They do not test the existence of a uniform
quadratic constant or the paper's additional iterated-logarithm saving. -/
namespace Refuto.Oracle.Jacobsthal

open OAI.Erdos970.NumberTheoryLean.Targets

-- A prime cannot divide both of two consecutive integers; n = 1 poses
-- no obstruction. The one-point interval [-2,-2] is covered modulo 2.
theorem one_prime_upper_agrees : IsJacobsthalBound 1 2 := sorry

theorem one_prime_lower_agrees : ¬ IsJacobsthalBound 1 1 := sorry

-- Among four consecutive integers, if 2 is one of the two primes, the
-- remaining two odd positions differ by 2 and cannot both be divisible by
-- the other prime. Without 2 there is at most one multiple of a prime ≥ 5
-- and at most two multiples of 3. Prime powers do not change coverage.
theorem two_prime_upper_agrees : IsJacobsthalBound 2 4 := sorry

-- Modulo 10, the translated interval [-6,-4] is covered by 2, 5, 2.
theorem two_prime_lower_agrees : ¬ IsJacobsthalBound 2 3 := sorry

-- Modulo 30, [2,6] is covered by 2, 3, 2, 5, 2, respectively.
theorem three_prime_lower_agrees : ¬ IsJacobsthalBound 3 5 := sorry

end Refuto.Oracle.Jacobsthal
