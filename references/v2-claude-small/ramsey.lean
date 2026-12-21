-- fuzz-upstream: ten-proofs
-- fuzz-open: ErdosProblems.MulticolourTriangleRamsey SimpleGraph Refuto.Fuzz.Oracle.TriangleRamsey
import ComparatorChallenges.I_MulticolorTriangleRamsey

namespace Refuto.Fuzz.Oracle.TriangleRamsey
open ErdosProblems.MulticolourTriangleRamsey SimpleGraph

-- R_0(3) = 2: with no colours, K_1 has the empty (triangle-free) colouring, K_2 has no colouring at all.
theorem triangleRamseyNumber_zero : triangleRamseyNumber 0 = 2 := sorry

-- R_1(3) = 3: one colour; K_2 has no triangle, K_3 is a monochromatic triangle.
theorem triangleRamseyNumber_one : triangleRamseyNumber 1 = 3 := sorry

-- R_2(3) = 6: the classical two-colour triangle Ramsey number (smallest case in the stated range k ≥ 2).
theorem triangleRamseyNumber_two : triangleRamseyNumber 2 = 6 := sorry

-- Every 2-colouring of K_6 contains a monochromatic triangle.
theorem forces_six_two : ForcesMonochromaticTriangle 6 2 := sorry

-- Some 2-colouring of K_5 (the pentagon/pentagram colouring) has no monochromatic triangle.
theorem not_forces_five_two : ¬ ForcesMonochromaticTriangle 5 2 := sorry

-- With a single colour, K_3 itself is a monochromatic triangle.
theorem forces_three_one : ForcesMonochromaticTriangle 3 1 := sorry

-- On two vertices no triangle exists, so with at least one colour nothing is forced.
theorem not_forces_two_of_pos : ∀ k : ℕ, 1 ≤ k → ¬ ForcesMonochromaticTriangle 2 k := sorry

-- On one vertex the empty colouring exists for any number of colours (including zero) and is triangle-free.
theorem not_forces_one : ∀ k : ℕ, ¬ ForcesMonochromaticTriangle 1 k := sorry

-- Forcing is upward closed in the number of vertices (restrict a colouring of K_{n+1} to K_n).
theorem forces_succ_of_forces :
    ∀ n k : ℕ, ForcesMonochromaticTriangle n k → ForcesMonochromaticTriangle (n + 1) k := sorry

end Refuto.Fuzz.Oracle.TriangleRamsey
