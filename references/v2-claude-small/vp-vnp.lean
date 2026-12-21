-- fuzz-upstream: formal-math-vp-vnp
import Statement

namespace Refuto.Fuzz.Oracle.VpVnp
open MvPolynomial Statement

-- A single variable is computed by a circuit with one gate (variables count as gates).
theorem computes_X_one :
    Computes (X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) 1 := sorry

-- No circuit of size 0 computes anything, since a circuit must contain f as one of its gates.
theorem not_computes_zero_size :
    ¬ Computes (X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) 0 := sorry

-- The sum of a gate with itself is allowed, so x + x needs only 2 gates.
theorem computes_X_add_self_two :
    Computes (X (0 : Fin 1) + X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) 2 := sorry

-- Threshold: x + x is neither a variable nor a constant, so 1 gate is not enough.
theorem not_computes_X_add_self_one :
    ¬ Computes (X (0 : Fin 1) + X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) 1 := sorry

-- Threshold: x0 * x1 needs 3 gates (two variables and one product); 2 gates are not enough.
theorem computes_X_mul_X_three :
    Computes (X (0 : Fin 2) * X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) 3 := sorry

theorem not_computes_X_mul_X_two :
    ¬ Computes (X (0 : Fin 2) * X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) 2 := sorry

-- PERM_2 is the sum over both permutations of Fin 2.
theorem perm_two :
    perm ℚ 2 =
      (X ((0 : Fin 2), (0 : Fin 2)) * X ((1 : Fin 2), (1 : Fin 2)) +
        X ((1 : Fin 2), (0 : Fin 2)) * X ((0 : Fin 2), (1 : Fin 2)) :
        MvPolynomial (Fin 2 × Fin 2) ℚ) := sorry

-- HC_2 sums only over the (2-1)! = 1 cyclic permutation (the swap); the identity is excluded.
theorem hc_two :
    hc ℚ 2 =
      (X ((0 : Fin 2), (1 : Fin 2)) * X ((1 : Fin 2), (0 : Fin 2)) :
        MvPolynomial (Fin 2 × Fin 2) ℚ) := sorry

-- The constant family 1 (no variables) is in VP, and in VNP via r(n) = 0.
theorem const_one_mem_VP :
    ({ vars := fun _ => Fin 0, poly := fun _ => 1 } : Family ℚ) ∈ VP ℚ := sorry

theorem const_one_mem_VNP :
    ({ vars := fun _ => Fin 0, poly := fun _ => 1 } : Family ℚ) ∈ VNP ℚ := sorry

-- The variable count is the size of the variable set, even when unused: 2^n variables is not in VP.
theorem zero_poly_exp_vars_not_mem_VP :
    ({ vars := fun n => Fin (2 ^ n), poly := fun _ => 0 } : Family ℚ) ∉ VP ℚ := sorry

end Refuto.Fuzz.Oracle.VpVnp
