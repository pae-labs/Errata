-- fuzz-upstream: ten-proofs
-- fuzz-open: SoficGroups Refuto.Fuzz.Oracle.SoficModels
import ComparatorChallenges.D_NonSoficGroup

namespace Refuto.Fuzz.Oracle.SoficModels
open SoficGroups

-- Auxiliary: a model of Z/2 on `Fin (n+2)` where the generator acts by the transposition (0 1).
def swapModel (n : ℕ) : PermutationModel (Multiplicative (ZMod 2)) where
  size := n + 2
  size_pos := Nat.succ_pos _
  action := fun g => if g = 1 then 1 else Equiv.swap (0 : Fin (n + 2)) 1
  map_one := by simp

-- Auxiliary: the trivial one-point model, in which every element acts as the identity.
def trivModel (G : Type) [Group G] : PermutationModel G where
  size := 1
  size_pos := Nat.one_pos
  action := fun _ => 1
  map_one := rfl

-- d_H is the fraction of moved points: a transposition on 2 points differs from 1 everywhere.
theorem hamming_swap_fin_two :
    normalizedHamming (Equiv.swap (0 : Fin 2) 1) (1 : Equiv.Perm (Fin 2)) = 1 := sorry

-- d_H is normalized by |Y|: a transposition on 4 points moves exactly half of them.
theorem hamming_swap_fin_four :
    normalizedHamming (Equiv.swap (0 : Fin 4) 1) (1 : Equiv.Perm (Fin 4)) = 1 / 2 := sorry

-- A 3-cycle on 3 points moves every point, so d_H(p, 1) = 1.
theorem hamming_rotate_three :
    normalizedHamming (finRotate 3) (1 : Equiv.Perm (Fin 3)) = 1 := sorry

-- d_H compares p z with q z: (0 1) and (0 2) on Fin 3 disagree at every point.
theorem hamming_two_swaps_fin_three :
    normalizedHamming (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (0 : Fin 3) 2) = 1 := sorry

-- d_H(p, p) = 0.
theorem hamming_self_zero :
    normalizedHamming (1 : Equiv.Perm (Fin 5)) (1 : Equiv.Perm (Fin 5)) = 0 := sorry

-- The regular action of Z/2 on 2 points is good on all of Z/2 at ε = 1/2:
-- it is exactly multiplicative, and the non-identity element moves everything.
theorem swapModel_zero_goodOn_univ :
    GoodOn (swapModel 0) (Finset.univ : Finset (Multiplicative (ZMod 2))) (1 / 2) := sorry

-- Separation is strict (1 - ε < d_H): moving half of 4 points fails at ε = 1/2.
theorem swapModel_two_not_goodOn_half :
    ¬ GoodOn (swapModel 2) ({Multiplicative.ofAdd (1 : ZMod 2)} : Finset (Multiplicative (ZMod 2)))
      (1 / 2) := sorry

-- The same model passes just above the threshold, at ε = 3/5.
theorem swapModel_two_goodOn_three_fifths :
    GoodOn (swapModel 2) ({Multiplicative.ofAdd (1 : ZMod 2)} : Finset (Multiplicative (ZMod 2)))
      (3 / 5) := sorry

-- A non-identity element acting trivially violates separation, so the trivial model is not good.
theorem trivModel_not_goodOn :
    ¬ GoodOn (trivModel (Multiplicative (ZMod 2)))
      ({Multiplicative.ofAdd (1 : ZMod 2)} : Finset (Multiplicative (ZMod 2))) (1 / 2) := sorry

-- The trivial group is sofic: the one-point model works for every F and ε.
theorem unit_sofic : Sofic Unit := sorry

end Refuto.Fuzz.Oracle.SoficModels
