-- fuzz-upstream: ten-proofs
-- fuzz-open: SoficGroups Refuto.Fuzz.Oracle.SoficModels
import ComparatorChallenges.D_NonSoficGroup

/-!
OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*
(updated August 6, 2026), ch. 3, §§1–2 (printed pp. 79, 83; PDF pp. 83,
87). Normalized Hamming distance divides the number of disagreements by the
size of the model set. A transposition moves two of four points, two
separate transpositions move all four, and a 3-cycle moves three.

The group of order two has an exact permutation model using two disjoint
transpositions for its nonidentity element. Using one transposition instead
is still exactly multiplicative, but separation requires error strictly
above 1/2. Using a 3-cycle gives a multiplicativity defect of 3/4 upon
squaring that element and a separation defect of 1/4. These are local tests
of the predicate negated in the published existence declaration. They do
not check the Leavitt algebra witness or finite presentation of a nonsofic
group.
-/
namespace Refuto.Fuzz.Oracle.SoficModels

open SoficGroups

abbrev TwoGroup := Multiplicative (ZMod 2)

def fourPointModel (p : Equiv.Perm (Fin 4)) : PermutationModel TwoGroup where
  size := 4
  size_pos := by decide
  action g := if g = 1 then 1 else p
  map_one := by simp

def oneSwap : Equiv.Perm (Fin 4) := Equiv.swap 0 1

def twoSwaps : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

def threeCycle : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2

theorem normalized_disagreements_agree :
    normalizedHamming oneSwap 1 = 1 / 2 ∧
      normalizedHamming twoSwaps 1 = 1 ∧ normalizedHamming threeCycle 1 = 3 / 4 := sorry

theorem exact_model_agrees : ∀ (ε : ℝ), 0 < ε → ε < 1 →
    GoodOn (fourPointModel twoSwaps) Finset.univ ε := sorry

theorem separation_boundary_agrees : ∀ (ε : ℝ),
    GoodOn (fourPointModel oneSwap) Finset.univ ε ↔ 1 / 2 < ε := sorry

theorem multiplication_boundary_agrees : ∀ (ε : ℝ),
    GoodOn (fourPointModel threeCycle) Finset.univ ε ↔ 3 / 4 < ε := sorry

theorem two_group_sofic_agrees : Sofic TwoGroup := sorry

end Refuto.Fuzz.Oracle.SoficModels
