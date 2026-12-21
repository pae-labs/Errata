/-- Without the sign condition, `√2 • I` is a circulant matrix of order two with Gram matrix `2 • I`. -/
theorem Refuto.Stage0.Mutant.proved : ¬ ¬ OAI.CirculantHadamard.ExistsRealCirculantHadamard 2 := by
  intro h
  apply h
  refine ⟨Refuto.Stage0.Hadamard.rowCirculant ![Real.sqrt 2, 0], ⟨_, fun _ _ => rfl⟩, trivial, ?_⟩
  have hneg : (-1 : Fin 2) = 1 := by decide
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hneg, hsq]
