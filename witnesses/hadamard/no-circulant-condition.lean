/-- Without the circulant condition, the sign matrix with rows `[1, 1]` and `[1, -1]` is a Hadamard matrix of order two. -/
theorem Refuto.Stage0.Mutant.proved : ¬ ¬ OAI.CirculantHadamard.ExistsRealCirculantHadamard 2 := by
  intro h
  apply h
  refine ⟨!![1, 1; 1, -1], fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [OAI.CirculantHadamard.IsSign]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
