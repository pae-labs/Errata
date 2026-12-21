/-- With the lower bound gone, the trivial zero `−2` is a zero with real part below `1`. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ ∀ n : ℕ, riemannZeta (-2 * (n + 1)) = 0 ∧ ¬ IsNontrivialZero (-2 * (n + 1)) := by
  intro h
  refine (h 0).2 ⟨(h 0).1, ?_⟩
  norm_num
