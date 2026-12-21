/-- Without the division the transposition on three points is at distance `2`, not `2/3`. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ (SoficGroups.normalizedHamming (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 1 = 2 / 3) := by
  intro h
  have hc : hammingDist (fun y => (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) y)
      (fun y => (1 : Equiv.Perm (Fin 3)) y) = 2 := by decide
  unfold SoficGroups.normalizedHamming at h
  rw [hc] at h
  norm_num at h
