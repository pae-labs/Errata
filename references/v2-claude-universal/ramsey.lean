-- fuzz-upstream: ten-proofs
-- fuzz-open: ErdosProblems.MulticolourTriangleRamsey SimpleGraph Refuto.Fuzz.Oracle.TriangleRamsey
import ComparatorChallenges.I_MulticolorTriangleRamsey

namespace Refuto.Fuzz.Oracle.TriangleRamsey
open ErdosProblems.MulticolourTriangleRamsey SimpleGraph

-- Adding vertices preserves forcing: restricting a colouring of K_m to K_n (n ≤ m) keeps colour classes triangle-free.
theorem forces_mono_vertices :
    ∀ k n m : ℕ, n ≤ m → ForcesMonochromaticTriangle n k → ForcesMonochromaticTriangle m k := sorry

-- Colourings need not use every colour, so forcing with k+1 colours implies forcing with k colours.
theorem forces_anti_colours :
    ∀ k n : ℕ, ForcesMonochromaticTriangle n (k + 1) → ForcesMonochromaticTriangle n k := sorry

-- Literal reading at k = 0: K_n has a 0-colouring iff it has no edges, i.e. n ≤ 1; so forcing holds iff n ≥ 2.
theorem forces_zero_colours_iff :
    ∀ n : ℕ, ForcesMonochromaticTriangle n 0 ↔ 2 ≤ n := sorry

-- With one colour the colour class is all of K_n, which contains a triangle iff n ≥ 3.
theorem forces_one_colour_iff :
    ∀ n : ℕ, ForcesMonochromaticTriangle n 1 ↔ 3 ≤ n := sorry

-- Classical R(3,3) = 6: two colours force a monochromatic triangle exactly from 6 vertices on.
theorem forces_two_colours_iff :
    ∀ n : ℕ, ForcesMonochromaticTriangle n 2 ↔ 6 ≤ n := sorry

-- R_k(3) is the least forcing N: no smaller N forces a monochromatic triangle.
theorem not_forces_below_triangleRamseyNumber :
    ∀ k n : ℕ, n < triangleRamseyNumber k → ¬ ForcesMonochromaticTriangle n k := sorry

-- R_k(3) is finite (Ramsey's theorem), so K_{R_k(3)} itself forces a monochromatic triangle.
theorem forces_at_triangleRamseyNumber :
    ∀ k : ℕ, ForcesMonochromaticTriangle (triangleRamseyNumber k) k := sorry

-- Colouring 2^k binary vectors by first differing coordinate gives no monochromatic triangle, so R_k(3) > 2^k.
theorem two_pow_lt_triangleRamseyNumber :
    ∀ k : ℕ, 2 ^ k < triangleRamseyNumber k := sorry

-- Two copies of an extremal k-colouring joined by a new colour: R_{k+1}(3) - 1 ≥ 2 (R_k(3) - 1).
theorem triangleRamseyNumber_doubling :
    ∀ k : ℕ, 2 * triangleRamseyNumber k ≤ triangleRamseyNumber (k + 1) + 1 := sorry

-- Standard neighbourhood recursion R_k ≤ k (R_{k-1} - 1) + 2 yields the factorial upper bound.
theorem triangleRamseyNumber_le_three_mul_factorial :
    ∀ k : ℕ, triangleRamseyNumber k ≤ 3 * Nat.factorial k := sorry

end Refuto.Fuzz.Oracle.TriangleRamsey
