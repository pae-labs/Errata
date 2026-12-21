/-- With `j ≤ 2` the pair `0, 1` must also agree with position `2`, which has the other colour. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ OAI.QuantitativeVanDerWaerden.MonoAP Refuto.Stage0.VanDerWaerden.c8 2 0 1 := by
  intro h
  exact absurd (h 2 (le_refl 2)) (by decide)
