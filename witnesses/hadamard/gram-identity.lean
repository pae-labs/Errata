/-- The Gram matrix of the order-four matrix is `4 • I`, whose diagonal entry `4` is not `1`. -/
theorem Refuto.Stage0.Mutant.proved : ¬ OAI.CirculantHadamard.IsSignHadamard Refuto.Stage0.Hadamard.H4 := by
  intro h
  have h00 := congrFun (congrFun h.2 0) 0
  rw [Refuto.Stage0.Hadamard.H4_gram] at h00
  simp at h00
