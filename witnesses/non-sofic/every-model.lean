/-- Every model would have to be good, and the trivial model of the group with two elements is not good on its generator. -/
theorem Refuto.Stage0.Mutant.proved : ¬ SoficGroups.Sofic Refuto.Stage0.NonSofic.Z2 := fun h =>
  Refuto.Stage0.NonSofic.trivialModel_not_goodOn
    (h.approximation {Refuto.Stage0.NonSofic.gen} (1 / 2) (by norm_num) (by norm_num)
      Refuto.Stage0.NonSofic.trivialModel)
