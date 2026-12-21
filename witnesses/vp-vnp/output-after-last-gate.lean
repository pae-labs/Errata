/-- The output may now be the entry after the last gate, which nothing constrains: every polynomial has a circuit with no gates. -/
theorem Refuto.Stage0.Mutant.proved.{u} :
    ¬ ∀ {R : Type u} {V : Type} [CommSemiring R] (f : MvPolynomial V R), ¬ Statement.Computes f 0 :=
  fun h => h (R := PUnit.{u + 1}) (V := Unit) 0
    ⟨fun _ => 0, fun k hk => absurd hk (Nat.not_lt_zero k), 0, le_refl 0, rfl⟩
