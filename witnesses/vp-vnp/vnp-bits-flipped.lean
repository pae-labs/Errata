open MvPolynomial Statement Refuto.Stage0.VpVnp in
/-- Exchanging the values of the two bits only renames the bit vectors, so the sum over all of them is the same. -/
theorem Refuto.Stage0.Mutant.proved.{u} {F : Type u} [CommSemiring F] (f : Family F) :
    f ∈ VNP F ↔ ∃ (r : ℕ → ℕ) (g : ∀ n, MvPolynomial (f.vars n ⊕ Fin (r n)) F),
      ({ vars := fun n => f.vars n ⊕ Fin (r n), poly := g } : Family F) ∈ VP F ∧
        ∀ n, f.poly n = bitSum (r n) (g n) := by
  have key : ∀ {V : Type} (r : ℕ) (g : MvPolynomial (V ⊕ Fin r) F),
      bitSum r g = ∑ e : Fin r → Bool, aeval (Sum.elim X fun i => if e i then 0 else 1) g := by
    intro V r g
    have h : ∀ b : Fin 2, ((b : ℕ) : MvPolynomial V F) =
        if (finTwoEquiv.trans Equiv.boolNot) b then 0 else 1 := by
      intro b
      fin_cases b <;> simp [finTwoEquiv]
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => finTwoEquiv.trans Equiv.boolNot) _ _
      fun e => ?_
    have h2 : (fun i => ((e i : ℕ) : MvPolynomial V F)) =
        fun i => if (Equiv.piCongrRight (fun _ => finTwoEquiv.trans Equiv.boolNot) e) i
          then 0 else 1 :=
      funext fun i => h (e i)
    rw [h2]
  constructor
  · rintro ⟨r, g, hg, h⟩
    exact ⟨r, g, hg, fun n => (h n).trans (key _ _).symm⟩
  · rintro ⟨r, g, hg, h⟩
    exact ⟨r, g, hg, fun n => (h n).trans (key _ _)⟩
