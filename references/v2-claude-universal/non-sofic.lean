-- fuzz-upstream: ten-proofs
-- fuzz-open: SoficGroups Refuto.Fuzz.Oracle.SoficModels
import ComparatorChallenges.D_NonSoficGroup

namespace Refuto.Fuzz.Oracle.SoficModels
open SoficGroups

-- d_H(p, q) is the fraction of points where p and q differ: |{z | p z ≠ q z}| / |Y|
theorem normalizedHamming_eq_card_filter :
    ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (p q : Equiv.Perm Y),
      normalizedHamming p q =
        ((Finset.univ.filter (fun y => p y ≠ q y)).card : ℝ) / Fintype.card Y := sorry

-- d_H is a fraction: it always lies in [0, 1]
theorem normalizedHamming_mem_Icc :
    ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (p q : Equiv.Perm Y),
      0 ≤ normalizedHamming p q ∧ normalizedHamming p q ≤ 1 := sorry

-- d_H separates points: d_H(p, q) = 0 exactly when p = q
theorem normalizedHamming_eq_zero_iff :
    ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (p q : Equiv.Perm Y),
      normalizedHamming p q = 0 ↔ p = q := sorry

-- d_H is symmetric and satisfies the triangle inequality (a pseudometric on Sym(Y))
theorem normalizedHamming_symm_triangle :
    ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (p q r : Equiv.Perm Y),
      normalizedHamming p q = normalizedHamming q p ∧
        normalizedHamming p r ≤ normalizedHamming p q + normalizedHamming q r := sorry

-- d_H is bi-invariant: left and right multiplication by a permutation preserve it
theorem normalizedHamming_bi_invariant :
    ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (p q r : Equiv.Perm Y),
      normalizedHamming (r * p) (r * q) = normalizedHamming p q ∧
        normalizedHamming (p * r) (q * r) = normalizedHamming p q := sorry

-- one finite stage is monotone: good on F at ε implies good on any F' ⊆ F at any ε' ≥ ε
theorem goodOn_mono :
    ∀ {G : Type} [Group G] (M : PermutationModel G) (F F' : Finset G) (ε ε' : ℝ),
      GoodOn M F ε → F' ⊆ F → ε ≤ ε' → GoodOn M F' ε' := sorry

-- the trivial group (indeed any subsingleton group) is sofic
theorem sofic_of_subsingleton :
    ∀ (G : Type) [Group G] [Subsingleton G], Sofic G := sorry

-- in a sofic group every non-identity element acts nontrivially in some permutation model
theorem sofic_exists_model_action_ne_one :
    ∀ (G : Type) [Group G] [Sofic G] (g : G), g ≠ 1 →
      ∃ M : PermutationModel G, M.action g ≠ 1 := sorry

-- a sofic model good on {g} with ε < 1/2 makes a non-identity g move more than half the points
theorem goodOn_singleton_moves_half :
    ∀ {G : Type} [Group G] (M : PermutationModel G) (g : G) (ε : ℝ),
      GoodOn M {g} ε → g ≠ 1 → ε ≤ 1 / 2 →
        1 / 2 ≤ normalizedHamming (M.action g) 1 := sorry

end Refuto.Fuzz.Oracle.SoficModels
