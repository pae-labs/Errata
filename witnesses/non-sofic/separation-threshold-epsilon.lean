/-- At `ε = 1/4` the generator only has to move more than `1/4` of the points, and it moves `2/3`. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ ¬ SoficGroups.GoodOn Refuto.Stage0.NonSofic.swapModel {Refuto.Stage0.NonSofic.gen} (1 / 4) := by
  intro hn
  apply hn
  refine ⟨fun g hg h hh => ?_, fun g hg _ => ?_⟩
  · rw [Finset.mem_singleton] at hg hh
    subst hg; subst hh
    have h1 : Refuto.Stage0.NonSofic.swapModel.action
        (Refuto.Stage0.NonSofic.gen * Refuto.Stage0.NonSofic.gen) =
        Refuto.Stage0.NonSofic.swapModel.action Refuto.Stage0.NonSofic.gen *
          Refuto.Stage0.NonSofic.swapModel.action Refuto.Stage0.NonSofic.gen := by
      rw [Refuto.Stage0.NonSofic.gen_mul_gen, Refuto.Stage0.NonSofic.swapModel.map_one,
        Refuto.Stage0.NonSofic.swapModel_gen]
      decide
    rw [h1, Refuto.Stage0.NonSofic.hamming_self]
    norm_num
  · rw [Finset.mem_singleton] at hg
    subst hg
    rw [Refuto.Stage0.NonSofic.swapModel_dist]
    norm_num
