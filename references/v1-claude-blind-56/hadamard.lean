-- fuzz-upstream: openai-math
-- fuzz-open: OAI.CirculantHadamard Refuto.Fuzz.Oracle.CirculantHadamard
-- The claims of ../CirculantHadamard.lean, importing OAI.LinearAlgebra.CirculantHadamard.Model, the module the planted edits change, in place of ComparatorChallenges.CirculantHadamard.
import OAI.LinearAlgebra.CirculantHadamard.Model

/-!
OpenAI, *The circulant Hadamard conjecture* (September 23, 2026), §1,
p. 1, Theorem 1.1 and its definitions; §2, p. 4, eq. (2.1); §4, p. 11,
opening paragraph of the proof of Theorem 1.1.

The order-four example uses the paper's row (1, 1, 1, -1), with its
cyclic shifts written out using the paper's column-minus-row indexing.
Distinct rows disagree in two entries, so their dot product is zero.
The order-two comparison matrix has orthogonal sign rows, but its diagonal
is not constant, so it is not circulant. All-one rows have nonzero mutual
inner products; 2I has the correct Gram matrix but does not have sign
entries. At order two, a circulant sign matrix has row inner product ±2;
at order three, a sum of three signs cannot vanish.

These cases check the matrix predicates and the classification at positive
orders up to four. They do not test the classification at larger orders.
-/
namespace Refuto.Fuzz.Oracle.CirculantHadamard

open OAI.CirculantHadamard

def orderFourMatrix : RealMatrix 4 :=
  !![1, 1, 1, -1;
     -1, 1, 1, 1;
     1, -1, 1, 1;
     1, 1, -1, 1]

def orderTwoMatrix : RealMatrix 2 := !![1, 1; 1, -1]

theorem order_four_circulant_agrees : IsCirculant orderFourMatrix := sorry

theorem order_four_hadamard_agrees : IsSignHadamard orderFourMatrix := sorry

theorem order_two_hadamard_agrees : IsSignHadamard orderTwoMatrix := sorry

theorem order_two_matrix_not_circulant : ¬ IsCirculant orderTwoMatrix := sorry

theorem all_ones_not_hadamard :
    ¬ IsSignHadamard (fun _ _ : Fin 4 => (1 : ℝ)) := sorry

theorem scaled_identity_not_sign_hadamard :
    ¬ IsSignHadamard ((2 : ℝ) • (1 : RealMatrix 4)) := sorry

theorem order_one_exists : ExistsRealCirculantHadamard 1 := sorry

theorem order_two_does_not_exist : ¬ ExistsRealCirculantHadamard 2 := sorry

theorem order_three_does_not_exist : ¬ ExistsRealCirculantHadamard 3 := sorry

theorem order_four_exists : ExistsRealCirculantHadamard 4 := sorry

end Refuto.Fuzz.Oracle.CirculantHadamard
