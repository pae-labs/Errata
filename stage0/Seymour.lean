import OAI.Combinatorics.SecondNeighborhood.Model

/-!
# Stage 0 evidence: Seymour's second neighborhood conjecture

Small instances checked against the upstream definitions `IsOriented`,
`firstNeighbors`, `secondNeighbors` and `GoodVertex`. This file imports the
upstream definitions only; it does not import the module that proves the
theorem, so nothing here is derived from it.

The preprint's introduction defines, for a vertex `v` of an oriented graph
(no loops, no pair of opposite arcs),
`N₁⁺(v) = {u : v → u}` and
`N₂⁺(v) = {w ∉ {v} ∪ N₁⁺(v) : v → u → w for some u}`,
the vertices at directed distance exactly two, each counted once. The expected
values below were worked out by hand from that reading before being stated
against the upstream definitions.

The `#print axioms` queries at the end are read by `scripts/stage0.sh`.
-/

namespace Refuto.Stage0.Seymour

open OAI.SeymourSecondNeighborhood

/-- One vertex, no arcs. -/
def single : Fin 1 → Fin 1 → Prop := fun _ _ => False

/-- The directed triangle `0 → 1 → 2 → 0`. -/
def cycle3 : Fin 3 → Fin 3 → Prop := fun i j => j = i + 1

/-- The transitive triangle `0 → 1`, `1 → 2`, `0 → 2`. -/
def trans3 : Fin 3 → Fin 3 → Prop := fun i j => i < j

/-! ## One vertex: both neighborhoods are empty -/

theorem single_isOriented : IsOriented single :=
  ⟨fun _ h => h, fun h _ => h⟩

theorem single_first (v : Fin 1) : firstNeighbors single v = ∅ := by
  simp [firstNeighbors, single]

theorem single_second (v : Fin 1) : secondNeighbors single v = ∅ := by
  simp [secondNeighbors, single]

/-! ## Directed triangle: a nonempty instance of the hypothesis with arcs -/

theorem cycle3_isOriented : IsOriented cycle3 := by
  constructor
  · unfold cycle3; decide
  · unfold cycle3; decide

theorem cycle3_first_zero : firstNeighbors cycle3 0 = {1} := by
  ext w
  simp [firstNeighbors, cycle3]

/-- Distance exactly two from `0` is `{2}`. -/
theorem cycle3_second_zero : secondNeighbors cycle3 0 = {2} := by
  ext w
  simp [secondNeighbors, cycle3]
  revert w
  decide

theorem cycle3_good_zero : GoodVertex cycle3 0 := by
  simp [GoodVertex, cycle3_first_zero, cycle3_second_zero]

/-! ## Transitive triangle: a first neighbor is not counted again -/

theorem trans3_isOriented : IsOriented trans3 := by
  constructor
  · unfold trans3; decide
  · unfold trans3; decide

theorem trans3_first_zero : firstNeighbors trans3 0 = {1, 2} := by
  ext w
  simp [firstNeighbors, trans3]
  revert w
  decide

/-- `2` is reached by `0 → 1 → 2`, but it is already a first neighbor of `0`,
so it is not in the second neighborhood. -/
theorem trans3_second_zero : secondNeighbors trans3 0 = ∅ := by
  ext w
  simp [secondNeighbors, trans3]
  revert w
  decide

/-- The predicate is not trivially true: the source `0` has two first
neighbors and no second neighbor. -/
theorem trans3_not_good_zero : ¬ GoodVertex trans3 0 := by
  simp [GoodVertex, trans3_first_zero, trans3_second_zero]

/-- The sink `2` has no out-neighbors, so it satisfies the conclusion. -/
theorem trans3_good_two : GoodVertex trans3 2 := by
  have h : firstNeighbors trans3 2 = ∅ := by
    ext w
    simp [firstNeighbors, trans3]
    revert w
    decide
  simp [GoodVertex, h]

/-- Nothing is at distance two from the sink `2`, although `1` has an
in-neighbor: a second neighbor must be reached through a first neighbor. -/
theorem trans3_second_two : secondNeighbors trans3 2 = ∅ := by
  ext w
  simp [secondNeighbors, trans3]
  revert w
  decide

/-- One arc `0 → 1` among three vertices. `1` has no out-neighbor, so nothing
is at distance two from `0`; in particular the isolated vertex `2` is not.
Added after the generated edit that drops "`u → w`" from the second layer
survived every other instance (stage0/sorted/all.tsv). -/
theorem arc01_second_zero : secondNeighbors (fun i j : Fin 3 => i = 0 ∧ j = 1) 0 = ∅ := by
  ext w
  simp [secondNeighbors]
  all_goals (revert w; decide)

/-- The path `0 → 1 → 2`. Its middle vertex `1` has one first neighbor, `2`,
and no second neighbor, so it is not good: `1 ≤ 0` fails. Added after the
blind rewrite's edit `good-off-by-one` (a vertex is good when its first layer
exceeds its second by at most one) survived every other instance. -/
theorem path3_not_good_one : ¬ GoodVertex (fun i j : Fin 3 => i.val + 1 = j.val) 1 := by
  have h1 : firstNeighbors (fun i j : Fin 3 => i.val + 1 = j.val) 1 = {2} := by
    ext w
    simp [firstNeighbors]
    all_goals (revert w; decide)
  have h2 : secondNeighbors (fun i j : Fin 3 => i.val + 1 = j.val) 1 = ∅ := by
    ext w
    simp [secondNeighbors]
    all_goals (revert w; decide)
  simp [GoodVertex, h1, h2]

/-! ## Relations the hypothesis must reject -/

/-- A loop is not allowed. -/
theorem loop_not_isOriented : ¬ IsOriented (fun _ _ : Fin 1 => True) :=
  fun h => h.loopless 0 trivial

/-- A pair of opposite arcs is not allowed. -/
theorem twoCycle_not_isOriented : ¬ IsOriented (fun i j : Fin 2 => i ≠ j) :=
  fun h => h.asymmetric (u := 0) (v := 1) (by decide) (by decide)

end Refuto.Stage0.Seymour

#print axioms Refuto.Stage0.Seymour.single_isOriented
#print axioms Refuto.Stage0.Seymour.single_first
#print axioms Refuto.Stage0.Seymour.single_second
#print axioms Refuto.Stage0.Seymour.cycle3_isOriented
#print axioms Refuto.Stage0.Seymour.cycle3_first_zero
#print axioms Refuto.Stage0.Seymour.cycle3_second_zero
#print axioms Refuto.Stage0.Seymour.cycle3_good_zero
#print axioms Refuto.Stage0.Seymour.trans3_isOriented
#print axioms Refuto.Stage0.Seymour.trans3_first_zero
#print axioms Refuto.Stage0.Seymour.trans3_second_zero
#print axioms Refuto.Stage0.Seymour.trans3_not_good_zero
#print axioms Refuto.Stage0.Seymour.trans3_good_two
#print axioms Refuto.Stage0.Seymour.trans3_second_two
#print axioms Refuto.Stage0.Seymour.arc01_second_zero
#print axioms Refuto.Stage0.Seymour.path3_not_good_one
#print axioms Refuto.Stage0.Seymour.loop_not_isOriented
#print axioms Refuto.Stage0.Seymour.twoCycle_not_isOriented
