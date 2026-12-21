/-- The source `0` of the transitive triangle has no second neighbor, so the reversed inequality `0 ≤ 2` holds and `0` is a good vertex. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ ¬ OAI.SeymourSecondNeighborhood.GoodVertex Refuto.Stage0.Seymour.trans3 0 := by
  intro h
  apply h
  unfold OAI.SeymourSecondNeighborhood.GoodVertex
  rw [Refuto.Stage0.Seymour.trans3_second_zero]
  simp
