-- fuzz-upstream: ten-proofs
-- fuzz-open: ErdosProblems.MulticolourTriangleRamsey SimpleGraph Refuto.Fuzz.Oracle.TriangleRamsey
import ComparatorChallenges.I_MulticolorTriangleRamsey

namespace Refuto.Fuzz.Oracle.TriangleRamsey
open ErdosProblems.MulticolourTriangleRamsey SimpleGraph

-- A colouring is triangle-free exactly when no colour contains all three edges of a triangle.
theorem triangle_free_iff_no_monochromatic_triangle :
    ∀ {n k : ℕ} (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)),
      TriangleFree C ↔
        ∀ (colour : Fin k) (a b c : Fin n),
          (C.labelGraph colour).Adj a b →
          (C.labelGraph colour).Adj b c →
          ¬ (C.labelGraph colour).Adj c a := sorry

-- Splitting colour classes of a triangle-free colouring preserves triangle-freeness.
theorem triangle_free_of_colour_graph_containment :
    ∀ {n k l : ℕ}
      (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k))
      (D : SimpleGraph.TopEdgeLabeling (Fin n) (Fin l)),
      (∀ i : Fin k, ∃ j : Fin l, C.labelGraph i ≤ D.labelGraph j) →
      TriangleFree D → TriangleFree C := sorry

-- Adding vertices preserves the property of forcing a monochromatic triangle.
theorem forces_monochromatic_triangle_mono_vertices :
    ∀ {n m k : ℕ}, n ≤ m →
      ForcesMonochromaticTriangle n k → ForcesMonochromaticTriangle m k := sorry

-- A forcing result for a larger palette applies to any smaller palette because colours may go unused.
theorem forces_monochromatic_triangle_antitone_colours :
    ∀ {n k l : ℕ}, k ≤ l →
      ForcesMonochromaticTriangle n l → ForcesMonochromaticTriangle n k := sorry

-- With zero colours forcing starts at the first edge, and with one colour it starts at the first triangle.
theorem forces_monochromatic_triangle_small_palettes :
    ∀ n k : ℕ, k ≤ 1 →
      (ForcesMonochromaticTriangle n k ↔ k + 2 ≤ n) := sorry

-- The forcing vertex counts are exactly those at or above the Ramsey number.
theorem forces_monochromatic_triangle_iff_ramsey_number_le :
    ∀ n k : ℕ, ForcesMonochromaticTriangle n k ↔ triangleRamseyNumber k ≤ n := sorry

-- Two triangle-free colourings can be joined by giving every edge between them a fresh colour.
theorem avoiding_colourings_join_with_fresh_colour :
    ∀ {n m k : ℕ},
      ¬ ForcesMonochromaticTriangle n k →
      ¬ ForcesMonochromaticTriangle m k →
      ¬ ForcesMonochromaticTriangle (n + m) (k + 1) := sorry

-- A sufficiently large neighbourhood in one colour either closes a triangle or forces one in the remaining colours.
theorem forces_monochromatic_triangle_succ_colour_bound :
    ∀ {n k : ℕ}, ForcesMonochromaticTriangle n k →
      ForcesMonochromaticTriangle ((k + 1) * (n - 1) + 2) (k + 1) := sorry

-- Doubling a triangle-free construction with each fresh colour gives a lower bound for every palette size.
theorem triangle_ramsey_number_exponential_lower_bound :
    ∀ k : ℕ, (2 : ℕ) ^ k + 1 ≤ triangleRamseyNumber k := sorry

end Refuto.Fuzz.Oracle.TriangleRamsey
