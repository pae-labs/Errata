-- fuzz-upstream: ten-proofs
-- fuzz-open: ErdosProblems.MulticolourTriangleRamsey SimpleGraph Refuto.Fuzz.Oracle.TriangleRamsey
import ComparatorChallenges.I_MulticolorTriangleRamsey

/-!
OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*
(updated August 6, 2026), ch. 9, §1 (printed p. 230; PDF p. 234) and
Proposition 3.1 (printed p. 233; PDF p. 237). An edge coloring need not
use every color. With no colors K₁ has the empty coloring, but K₂ cannot
be colored, so the least forcing order is two under the literal definition.
At one color it is three. At two colors a pentagon and its complement are
both triangle-free. At any vertex of K₆ three neighbors share the same
color on their incident edges to that vertex. Either a pair among the
three has that color, or all three pairs have the other color. Therefore
the least forcing order for two colors is six.

These agreements check the common edge-coloring and Ramsey-number inputs
of the root, explicit-bound and logarithmic formulations, not their
asymptotic conclusions or the formalization's explicit constant.
-/
namespace Refuto.Fuzz.Oracle.TriangleRamsey

open ErdosProblems.MulticolourTriangleRamsey SimpleGraph

theorem triangle_free_agrees : ∀ (n k : ℕ) (C : TopEdgeLabeling (Fin n) (Fin k)),
    TriangleFree C ↔ ∀ (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z),
      ¬ (C.get x y hxy = C.get x z hxz ∧ C.get x z hxz = C.get y z hyz) := sorry

theorem zero_colour_forcing_agrees : ∀ (n : ℕ),
    ForcesMonochromaticTriangle n 0 ↔ 2 ≤ n := sorry

theorem one_colour_forcing_agrees : ∀ (n : ℕ),
    ForcesMonochromaticTriangle n 1 ↔ 3 ≤ n := sorry

theorem two_colour_threshold_agrees :
    ¬ ForcesMonochromaticTriangle 5 2 ∧ ForcesMonochromaticTriangle 6 2 := sorry

theorem base_ramsey_numbers_agree :
    triangleRamseyNumber 0 = 2 ∧ triangleRamseyNumber 1 = 3 ∧ triangleRamseyNumber 2 = 6 := sorry

end Refuto.Fuzz.Oracle.TriangleRamsey
