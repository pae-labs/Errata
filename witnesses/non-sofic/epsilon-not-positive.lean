/-- At `ε = 0` and `F = {1}` a model would need a distance below `0`, and distances are not negative. -/
theorem Refuto.Stage0.Mutant.proved : ¬ SoficGroups.Sofic Unit := by
  intro h
  obtain ⟨M, hM⟩ := h.approximation {1} 0 (by norm_num)
  have h1 := hM.multiplicative 1 (Finset.mem_singleton_self _) 1 (Finset.mem_singleton_self _)
  have h2 : 0 ≤ SoficGroups.normalizedHamming (M.action (1 * 1)) (M.action 1 * M.action 1) := by
    unfold SoficGroups.normalizedHamming
    positivity
  linarith
