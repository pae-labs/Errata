-- fuzz-upstream: openai-math
-- fuzz-open: OAI.CirculantHadamard Refuto.Fuzz.Oracle.CirculantHadamard
import OAI.LinearAlgebra.CirculantHadamard.Model

namespace Refuto.Fuzz.Oracle.CirculantHadamard
open OAI.CirculantHadamard

def cyclic_three : RealMatrix 3 :=
  fun i j => if j = i then 2 else if j = i + 1 then 0 else -1

def triangular_signs_three : RealMatrix 3 :=
  fun i j => if i ≤ j then 1 else -1

def hadamard_two : RealMatrix 2 :=
  fun i j => if i = 1 ∧ j = 1 then -1 else 1

def cyclic_hadamard_four : RealMatrix 4 :=
  fun i j => if j = i + 1 then -1 else 1

-- The real numbers 1 and −1 are signs, while 0 and 2 are excluded.
theorem real_sign_examples :
    IsSign (1 : ℝ) ∧ IsSign (-1 : ℝ) ∧
      ¬ IsSign (0 : ℝ) ∧ ¬ IsSign (2 : ℝ) := sorry

-- Cyclic shifts of the row (2, 0, −1) give an order-three circulant.
theorem cyclic_three_is_circulant :
    IsCirculant cyclic_three := sorry

-- Constant ordinary diagonals can fail the wraparound condition for circulants.
theorem triangular_signs_three_is_not_circulant :
    ¬ IsCirculant triangular_signs_three := sorry

-- The order-two matrix with rows (1, 1) and (1, −1) is Hadamard and fails circulancy.
theorem hadamard_two_is_noncirculant :
    IsSignHadamard hadamard_two ∧ ¬ IsCirculant hadamard_two := sorry

-- The order-four matrix 2I has the required Gram matrix but fails the entry condition.
theorem twice_identity_four_is_not_sign_hadamard :
    ¬ IsSignHadamard ((2 : ℝ) • (1 : RealMatrix 4)) := sorry

-- The order-two all-ones matrix fails Hadamard orthogonality.
theorem all_ones_two_is_not_sign_hadamard :
    ¬ IsSignHadamard (fun (_ _ : Fin 2) => (1 : ℝ)) := sorry

-- One negative entry per row at cyclic offset one gives a circulant Hadamard matrix of order four.
theorem cyclic_hadamard_four_is_circulant_and_sign_hadamard :
    IsCirculant cyclic_hadamard_four ∧ IsSignHadamard cyclic_hadamard_four := sorry

-- The single-entry matrix [1] witnesses existence at order one.
theorem exists_real_circulant_hadamard_one :
    ExistsRealCirculantHadamard 1 := sorry

-- Two cyclically shifted sign rows of length two have nonzero inner product.
theorem no_real_circulant_hadamard_two :
    ¬ ExistsRealCirculantHadamard 2 := sorry

-- A real circulant Hadamard matrix exists at order four.
theorem exists_real_circulant_hadamard_four :
    ExistsRealCirculantHadamard 4 := sorry

end Refuto.Fuzz.Oracle.CirculantHadamard
