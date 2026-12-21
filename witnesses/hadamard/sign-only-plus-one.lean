/-- With `-1` no longer a sign, the entry `H4 0 3 = -1` of the order-four matrix is not a sign. -/
theorem Refuto.Stage0.Mutant.proved : ¬ OAI.CirculantHadamard.IsSignHadamard Refuto.Stage0.Hadamard.H4 := by
  intro h
  have h03 : Refuto.Stage0.Hadamard.H4 0 3 = 1 := h.1 0 3
  have hval : Refuto.Stage0.Hadamard.H4 0 3 = -1 := rfl
  rw [hval] at h03
  norm_num at h03
