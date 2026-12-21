open MvPolynomial Statement Refuto.Stage0.VpVnp in
/-- If `g` need not be in VP, every family is in VNP with no bits; here `g_n = 0`. -/
theorem Refuto.Stage0.Mutant.proved.{u} : ¬ ∀ (F : Type u) [Field F], manyVars F ∉ VNP F := by
  intro h
  refine h (ULift.{u} ℚ) ⟨fun _ => 0, fun _ => 0, Set.mem_univ _, fun n => ?_⟩
  show (0 : MvPolynomial (Fin (2 ^ n)) (ULift.{u} ℚ)) = ∑ e : Fin 0 → Bool,
    aeval (Sum.elim X fun i => if e i then 1 else 0)
      (0 : MvPolynomial (Fin (2 ^ n) ⊕ Fin 0) (ULift.{u} ℚ))
  simp
