/-- `ζ` vanishes to order one at `−2`, so `ζ'` does not vanish there: its order of vanishing is `0`, not `1`. -/
theorem Refuto.Stage0.Mutant.proved : ¬ ∀ n : ℕ, zeroMult (-2 * (n + 1)) = 1 := by
  intro h
  have h0 := h 0
  have hord := Refuto.Stage0.Zeta23.analyticOrderAt_zeta_trivial_zero 0
  have hζ : riemannZeta (-2 * ((0 : ℕ) + 1)) = 0 := riemannZeta_neg_two_mul_nat_add_one 0
  have hne : (-2 : ℂ) * ((0 : ℕ) + 1) ≠ 1 := by norm_num
  have hA : AnalyticAt ℂ riemannZeta (-2 * ((0 : ℕ) + 1)) := analyticOn_riemannZeta _ hne
  have h2 := hA.analyticOrderAt_deriv_add_one
  have hfun : (fun x => riemannZeta x - riemannZeta (-2 * ((0 : ℕ) + 1))) = riemannZeta := by
    funext x
    rw [hζ, sub_zero]
  rw [hfun, hord] at h2
  unfold zeroMult at h0
  generalize analyticOrderAt (deriv riemannZeta) (-2 * ((0 : ℕ) + 1)) = a at h2 h0
  cases a with
  | top => simp at h2
  | coe a =>
    have h4 : a + 1 = 1 := by exact_mod_cast h2
    have h5 : a = 0 := by omega
    subst h5
    simp at h0
