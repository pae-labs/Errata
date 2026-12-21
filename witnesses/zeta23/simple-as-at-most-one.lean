/-- A zero in a window has multiplicity at least one, so "at most one" is "exactly one" and `N0simple` still counts the zeros on the line where `ζ'` does not vanish. -/
theorem Refuto.Stage0.Mutant.proved : ∀ T₁ T₂ : ℝ,
    N0simple T₁ T₂ = {ρ : ℂ | riemannZeta ρ = 0 ∧ deriv riemannZeta ρ ≠ 0 ∧ ρ.re = 1 / 2 ∧
      T₁ < ρ.im ∧ ρ.im ≤ T₂}.ncard := by
  intro T₁ T₂
  unfold N0simple
  congr 1
  ext ρ
  constructor
  · rintro ⟨⟨hmem, hre⟩, hm⟩
    change ρ.re = 1 / 2 at hre
    change zeroMult ρ ≤ 1 at hm
    obtain ⟨⟨hζ, -⟩, him⟩ := (Refuto.Stage0.Zeta23.mem_zerosIn_iff T₁ T₂ ρ).mp hmem
    have hm1 : zeroMult ρ = 1 :=
      le_antisymm hm (Refuto.Stage0.Zeta23.one_le_zeroMult_of_mem hmem)
    exact ⟨hζ, ((Refuto.Stage0.Zeta23.zeroMult_eq_one_iff
      (Refuto.Stage0.Zeta23.ne_one_of_zero hζ)).mp hm1).2, hre, him.1, him.2⟩
  · rintro ⟨hζ, hd, hre, h1, h2⟩
    have hnt : IsNontrivialZero ρ := ⟨hζ, by rw [hre]; norm_num, by rw [hre]; norm_num⟩
    exact ⟨⟨⟨hnt, h1, h2⟩, hre⟩, ((Refuto.Stage0.Zeta23.zeroMult_eq_one_iff
      (Refuto.Stage0.Zeta23.ne_one_of_zero hζ)).mpr ⟨hζ, hd⟩).le⟩
