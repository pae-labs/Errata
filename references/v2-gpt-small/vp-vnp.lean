-- fuzz-upstream: formal-math-vp-vnp
import Statement

namespace Refuto.Fuzz.Oracle.VpVnp
open MvPolynomial Statement

noncomputable def oracle_x_plus_one : MvPolynomial (Fin 1) ℚ :=
  X (0 : Fin 1) + 1

noncomputable def oracle_three_variable_family : Family ℚ where
  vars := fun _ => Fin 3
  fin := fun _ => inferInstance
  poly := fun _ => X (0 : Fin 3)

-- The constant −3 requires exactly one gate.
theorem negative_constant_gate_threshold :
    ¬ Computes (C (-3 : ℚ) : MvPolynomial (Fin 1) ℚ) 0 ∧
      Computes (C (-3 : ℚ) : MvPolynomial (Fin 1) ℚ) 1 := sorry

-- Computing x + 1 requires a variable gate, a constant gate, and an addition gate.
theorem x_plus_one_gate_threshold :
    ¬ Computes oracle_x_plus_one 2 ∧ Computes oracle_x_plus_one 3 := sorry

-- Two successive squarings compute x⁴ in three gates, and two gates do not suffice.
theorem fourth_power_gate_threshold :
    ¬ Computes ((X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ 4) 2 ∧
      Computes ((X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ 4) 3 := sorry

-- The 2 × 2 permanent contains the diagonal and off-diagonal products with positive signs.
theorem perm_two_expansion :
    perm ℚ 2 = X (0, 0) * X (1, 1) + X (0, 1) * X (1, 0) := sorry

-- The transposition gives the sole Hamiltonian cycle on two vertices.
theorem hc_two_expansion :
    hc ℚ 2 = X (0, 1) * X (1, 0) := sorry

-- The two directed cycles on three vertices each contribute one monomial.
theorem hc_three_expansion :
    hc ℚ 3 =
      X (0, 1) * X (1, 2) * X (2, 0) +
      X (0, 2) * X (1, 0) * X (2, 1) := sorry

-- For c = 2 and m = 2, the strict gate bound first holds at five gates.
theorem beyond_two_gate_threshold :
    ¬ Beyond (2 : ℝ) 2 4 ∧ Beyond (2 : ℝ) 2 5 := sorry

-- Laurent-series approximation of x + 1 still requires three gates.
theorem x_plus_one_approximation_threshold :
    ¬ Approximates oracle_x_plus_one 2 ∧ Approximates oracle_x_plus_one 3 := sorry

-- A family consisting of a single variable in an ambient set of three variables lies in VP and its closure.
theorem three_variable_family_in_vp_and_vp_bar :
    oracle_three_variable_family ∈ VP ℚ ∧
      oracle_three_variable_family ∈ VPBar ℚ := sorry

-- The three-variable family belongs to VNP using zero witness bits.
theorem three_variable_family_in_vnp :
    oracle_three_variable_family ∈ VNP ℚ := sorry

end Refuto.Fuzz.Oracle.VpVnp
