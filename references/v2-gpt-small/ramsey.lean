-- fuzz-upstream: ten-proofs
-- fuzz-open: ErdosProblems.MulticolourTriangleRamsey SimpleGraph Refuto.Fuzz.Oracle.TriangleRamsey
import ComparatorChallenges.I_MulticolorTriangleRamsey

namespace Refuto.Fuzz.Oracle.TriangleRamsey
open ErdosProblems.MulticolourTriangleRamsey SimpleGraph

-- With zero colours, the empty colouring exists on at most one vertex, and two vertices force vacuously.
theorem zero_colour_forcing_boundary :
    ¬ ForcesMonochromaticTriangle 0 0 ∧
      ¬ ForcesMonochromaticTriangle 1 0 ∧
      ForcesMonochromaticTriangle 2 0 := sorry

-- With one colour, the forcing threshold lies between two and three vertices.
theorem one_colour_forcing_boundary :
    ¬ ForcesMonochromaticTriangle 2 1 ∧
      ForcesMonochromaticTriangle 3 1 := sorry

-- Two edges of colour zero and one edge of colour one form a triangle-free colouring of K₃.
theorem two_one_split_is_triangle_free :
    ∃ C : SimpleGraph.TopEdgeLabeling (Fin 3) (Fin 2),
      (C.labelGraph (0 : Fin 2)).Adj (0 : Fin 3) 1 ∧
      (C.labelGraph (0 : Fin 2)).Adj (1 : Fin 3) 2 ∧
      (C.labelGraph (1 : Fin 2)).Adj (0 : Fin 3) 2 ∧
      TriangleFree C := sorry

-- Three vertices admit a triangle-free colouring from a palette of four colours.
theorem three_vertices_do_not_force_with_four_colours :
    ¬ ForcesMonochromaticTriangle 3 4 := sorry

-- A triangle in any of the three colours violates triangle-freeness even when all edges to vertex three have a different colour.
theorem triangle_in_any_colour_violates_triangle_freeness :
    ∀ colour : Fin 3,
      ∃ C : SimpleGraph.TopEdgeLabeling (Fin 4) (Fin 3),
        (∀ u v : Fin 4, u < v →
          (C.labelGraph (if v = 3 then colour + 1 else colour)).Adj u v) ∧
        ¬ TriangleFree C := sorry

-- Colouring the edges of a pentagon zero and its diagonals one avoids monochromatic triangles.
theorem pentagon_colouring_is_triangle_free :
    ∃ C : SimpleGraph.TopEdgeLabeling (Fin 5) (Fin 2),
      (∀ u v : Fin 5,
        (C.labelGraph (0 : Fin 2)).Adj u v ↔ u + 1 = v ∨ v + 1 = u) ∧
      TriangleFree C := sorry

-- Every two-colouring of the edges of K₆ contains a monochromatic triangle.
theorem six_vertices_force_with_two_colours :
    ForcesMonochromaticTriangle 6 2 := sorry

-- Two is the least forcing order for the empty palette.
theorem zero_colour_ramsey_number :
    triangleRamseyNumber 0 = 2 := sorry

-- Three is the least forcing order for a one-colour palette.
theorem one_colour_ramsey_number :
    triangleRamseyNumber 1 = 3 := sorry

-- Six is the least forcing order for a two-colour palette.
theorem two_colour_ramsey_number :
    triangleRamseyNumber 2 = 6 := sorry

end Refuto.Fuzz.Oracle.TriangleRamsey
