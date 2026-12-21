-- fuzz-upstream: ten-proofs
-- fuzz-open: TwoDegenerateGraphs Refuto.Fuzz.Oracle.TwoDegenerate
-- fuzz-close: (simp [IsDegenerate, IsTwoDegenerate, neighborsWithin, RefDegenerate, refInside] <;> decide)
import ComparatorChallenges.J_TwoDegenerateGraphs

/-!
# Reference reading for the 2-degenerate sample

Written from `[claim].reading` of `developments/two-degenerate.toml`: "A graph H is
r-degenerate if every nonempty subgraph of H has a vertex of degree at most r":
every nonempty vertex set s has a vertex with at most r neighbours inside s.

Each `theorem` is an agreement claim closed by `sorry`; a verifier refutes one
by finding a graph on `Fin n` where the two sides differ.
-/

namespace Refuto.Fuzz.Oracle.TwoDegenerate

open TwoDegenerateGraphs

def refInside {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : Finset (Fin n)) (v : Fin n) :
    Finset (Fin n) :=
  s.filter (fun u => G.Adj v u)

def RefDegenerate {n : ℕ} (r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  ∀ s : Finset (Fin n), s.Nonempty → ∃ v ∈ s, (refInside G s v).card ≤ r

theorem inside_agrees : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : Finset (Fin n))
    (v w : Fin n), w ∈ neighborsWithin G s v ↔ w ∈ refInside G s v := sorry

theorem degenerate_agrees : ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    IsDegenerate r G ↔ RefDegenerate r G := sorry

theorem two_degenerate_agrees : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    IsTwoDegenerate G ↔ RefDegenerate 2 G := sorry

end Refuto.Fuzz.Oracle.TwoDegenerate
