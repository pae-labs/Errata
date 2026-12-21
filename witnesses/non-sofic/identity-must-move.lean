/-- The identity now has to move more than half of the points, and it moves none. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ SoficGroups.GoodOn Refuto.Stage0.NonSofic.trivialModel {1} (1 / 2) := by
  intro h
  have h1 : SoficGroups.normalizedHamming (Refuto.Stage0.NonSofic.trivialModel.action 1) 1 = 0 :=
    Refuto.Stage0.NonSofic.hamming_self _
  have h2 := h.separated 1 (Finset.mem_singleton_self _)
  rw [h1] at h2
  norm_num at h2
