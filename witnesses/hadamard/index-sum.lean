/-- A matrix of the form `h (j + i)` is symmetric, but `H4 0 1 = 1` and `H4 1 0 = -1`. -/
theorem Refuto.Stage0.Mutant.proved : ¬ OAI.CirculantHadamard.IsCirculant Refuto.Stage0.Hadamard.H4 := by
  rintro ⟨h, hh⟩
  have h01 : Refuto.Stage0.Hadamard.H4 0 1 = h (1 + 0) := hh 0 1
  have h10 : Refuto.Stage0.Hadamard.H4 1 0 = h (0 + 1) := hh 1 0
  have v01 : Refuto.Stage0.Hadamard.H4 0 1 = 1 := rfl
  have v10 : Refuto.Stage0.Hadamard.H4 1 0 = -1 := rfl
  have hidx : (1 + 0 : Fin 4) = 0 + 1 := by decide
  rw [v01] at h01
  rw [v10, ← hidx, ← h01] at h10
  norm_num at h10
