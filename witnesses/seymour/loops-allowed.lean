/-- A loop is its own opposite arc, so the `asymmetric` field still rules it out. -/
theorem Refuto.Stage0.Mutant.proved :
    ¬ OAI.SeymourSecondNeighborhood.IsOriented (fun _ _ : Fin 1 => True) :=
  fun h => h.asymmetric (u := 0) (v := 0) trivial trivial
