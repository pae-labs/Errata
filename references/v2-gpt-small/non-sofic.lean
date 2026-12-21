-- fuzz-upstream: ten-proofs
-- fuzz-open: SoficGroups Refuto.Fuzz.Oracle.SoficModels
import ComparatorChallenges.D_NonSoficGroup

namespace Refuto.Fuzz.Oracle.SoficModels
open SoficGroups

def oracle_swap01 : Equiv.Perm (Fin 3) :=
  Equiv.swap (0 : Fin 3) 1

def oracle_swap12 : Equiv.Perm (Fin 3) :=
  Equiv.swap (1 : Fin 3) 2

noncomputable def oracle_three_elements : Finset (Equiv.Perm (Fin 3)) := by
  classical
  exact {1, oracle_swap01, oracle_swap12}

def oracle_exact_model : PermutationModel (Equiv.Perm (Fin 3)) where
  size := 3
  size_pos := by decide
  action := fun g => g
  map_one := rfl

def oracle_one_point_model : PermutationModel (Equiv.Perm (Fin 3)) where
  size := 1
  size_pos := by decide
  action := fun _ => 1
  map_one := rfl

def oracle_mixed_defect_model : PermutationModel (Equiv.Perm (Fin 3)) where
  size := 3
  size_pos := by decide
  action := fun g =>
    if g 0 = 0 then
      if g 1 = 1 then 1 else oracle_swap12
    else oracle_swap01
  map_one := by
    change (if (0 : Fin 3) = 0 then
      (if (1 : Fin 3) = 1 then 1 else oracle_swap12) else oracle_swap01) = 1
    simp

def oracle_cycle_on_four : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2

def oracle_square_defect_model : PermutationModel (Equiv.Perm (Fin 3)) where
  size := 4
  size_pos := by decide
  action := fun g => if g 0 = 0 then 1 else oracle_cycle_on_four
  map_one := by
    change (if (0 : Fin 3) = 0 then 1 else oracle_cycle_on_four) = 1
    simp

-- The identity has zero Hamming distance from itself on a one-point set.
theorem hamming_one_point_identity :
    normalizedHamming (1 : Equiv.Perm (Fin 1)) 1 = 0 := sorry

-- A transposition on three points moves exactly two thirds of the points.
theorem hamming_transposition_on_three :
    normalizedHamming oracle_swap01 1 = (2 : ℝ) / 3 := sorry

-- The transposition and its product with the adjacent transposition disagree at two points.
theorem hamming_transposition_and_cycle :
    normalizedHamming oracle_swap01 (oracle_swap01 * oracle_swap12) =
      (2 : ℝ) / 3 := sorry

-- Disjoint transpositions on four points disagree at every point.
theorem hamming_disjoint_transpositions_on_four :
    normalizedHamming (Equiv.swap (0 : Fin 4) 1) (Equiv.swap (2 : Fin 4) 3) =
      1 := sorry

-- The one-point model is good on the identity singleton at tolerance one half.
theorem good_on_identity_singleton :
    GoodOn oracle_one_point_model ({1} : Finset (Equiv.Perm (Fin 3)))
      ((1 : ℝ) / 2) := sorry

-- The exact action is good on the identity and two adjacent transpositions at tolerance one half.
theorem good_on_adjacent_transpositions :
    GoodOn oracle_exact_model oracle_three_elements ((1 : ℝ) / 2) := sorry

-- Moving exactly two thirds of the points fails separation at tolerance one third.
theorem not_good_on_at_separation_boundary :
    ¬ GoodOn oracle_exact_model oracle_three_elements ((1 : ℝ) / 3) := sorry

-- The mixed product must be checked even though it lies outside the test set.
theorem not_good_on_with_mixed_product_defect :
    ¬ GoodOn oracle_mixed_defect_model oracle_three_elements ((1 : ℝ) / 2) := sorry

-- A square defect on exactly three quarters of the points fails at tolerance three quarters.
theorem not_good_on_at_product_boundary :
    ¬ GoodOn oracle_square_defect_model
      ({oracle_swap01} : Finset (Equiv.Perm (Fin 3))) ((3 : ℝ) / 4) := sorry

-- The same square defect and moved fraction satisfy both bounds at tolerance seven eighths.
theorem good_on_above_product_boundary :
    GoodOn oracle_square_defect_model
      ({oracle_swap01} : Finset (Equiv.Perm (Fin 3))) ((7 : ℝ) / 8) := sorry

end Refuto.Fuzz.Oracle.SoficModels
