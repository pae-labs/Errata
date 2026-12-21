/-- For `g = (0 1)` and `h = (1 2)` the image of `g * h` is now compared with `h * g`; the two 3-cycles differ at every point. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ SoficGroups.GoodOn Refuto.Stage0.NonSofic.natS3 Finset.univ (1 / 2) := by
  intro h
  have h1 : SoficGroups.normalizedHamming
      (Refuto.Stage0.NonSofic.natS3.action (Equiv.swap 0 1 * Equiv.swap 1 2))
      (Refuto.Stage0.NonSofic.natS3.action (Equiv.swap 1 2) *
        Refuto.Stage0.NonSofic.natS3.action (Equiv.swap 0 1)) = 1 := by
    rw [Refuto.Stage0.NonSofic.hamming_of_count (n := 3) (k := 3) (by decide)]
    norm_num
  have h2 := h.multiplicative (Equiv.swap 0 1) (Finset.mem_univ _)
    (Equiv.swap 1 2) (Finset.mem_univ _)
  rw [h1] at h2
  norm_num at h2
