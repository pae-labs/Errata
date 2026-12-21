open MvPolynomial Statement in
/-- One more entry of the list has to be a gate, and a list of gates can always be continued with a constant: the circuits with two gates are the same as before. -/
theorem Refuto.Stage0.Mutant.proved.{u} {R : Type u} {V : Type} [CommSemiring R]
    (f : MvPolynomial V R) :
    Computes f 2 ↔ ∃ g : MvPolynomial V R, ((∃ v : V, g = X v) ∨ ∃ a : R, g = C a) ∧
      (f = g ∨ (∃ v : V, f = X v) ∨ (∃ a : R, f = C a) ∨ f = g + g ∨ f = g * g) := by
  constructor
  · rintro ⟨l, hl, k, hk, rfl⟩
    have h0 : (∃ v : V, l 0 = X v) ∨ ∃ a : R, l 0 = C a := by
      rcases hl 0 (by omega) with h | h | ⟨i, hi, -⟩ | ⟨i, hi, -⟩
      · exact Or.inl h
      · exact Or.inr h
      · omega
      · omega
    refine ⟨l 0, h0, ?_⟩
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact Or.inl rfl
    · rcases hl 1 (by omega) with h | h | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · obtain rfl : i = 0 := by omega
        obtain rfl : j = 0 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · obtain rfl : i = 0 := by omega
        obtain rfl : j = 0 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · rintro ⟨g, hg, hf⟩
    refine ⟨fun k => if k = 0 then g else if k = 1 then f else C 0, fun k hk => ?_, 1,
      by omega, by simp⟩
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    · rcases hg with h | h
      · exact Or.inl (by simpa using h)
      · exact Or.inr (Or.inl (by simpa using h))
    · rcases hf with h | h | h | h | h
      · rcases hg with ⟨v, hv⟩ | ⟨a, ha⟩
        · exact Or.inl ⟨v, by simp [h, hv]⟩
        · exact Or.inr (Or.inl ⟨a, by simp [h, ha]⟩)
      · exact Or.inl (by simpa using h)
      · exact Or.inr (Or.inl (by simpa using h))
      · exact Or.inr (Or.inr (Or.inl ⟨0, by omega, 0, by omega, by simpa using h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨0, by omega, 0, by omega, by simpa using h⟩))
    · exact Or.inr (Or.inl ⟨0, by simp⟩)
