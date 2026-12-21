/-- In the directed triangle both neighborhoods of `0` have one element, and `1 < 1` is false. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ OAI.SeymourSecondNeighborhood.GoodVertex Refuto.Stage0.Seymour.cycle3 0 := by
  intro h
  unfold OAI.SeymourSecondNeighborhood.GoodVertex at h
  rw [Refuto.Stage0.Seymour.cycle3_first_zero, Refuto.Stage0.Seymour.cycle3_second_zero] at h
  simp at h
