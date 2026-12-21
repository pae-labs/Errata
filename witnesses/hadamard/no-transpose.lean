/-- The square of the order-four matrix has diagonal entry `1 - 1 + 1 - 1 = 0`, not `4`. -/
theorem Refuto.Stage0.Mutant.proved : ¬ OAI.CirculantHadamard.IsSignHadamard Refuto.Stage0.Hadamard.H4 := by
  intro h
  have h00 := congrFun (congrFun h.2 0) 0
  rw [Refuto.Stage0.Hadamard.H4_eq_literal] at h00
  simp [Matrix.mul_apply, Fin.sum_univ_four] at h00
