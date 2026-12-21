-- fuzz-upstream: ten-proofs
-- fuzz-open: SoficGroups Refuto.Fuzz.Oracle.SoficModels
import ComparatorChallenges.D_NonSoficGroup

namespace Refuto.Fuzz.Oracle.SoficModels
open SoficGroups

-- Normalized Hamming distance and the fraction of agreement points sum to one.
theorem normalized_hamming_add_agreement_fraction :
    ∀ {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
      (p q : Equiv.Perm Y),
      normalizedHamming p q +
        ((Finset.univ.filter (fun y : Y => p y = q y)).card : ℝ) /
          (Fintype.card Y : ℝ) = 1 := sorry

-- Composing both permutations on either side by the same permutation preserves distance.
theorem normalized_hamming_biinvariant :
    ∀ {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
      (p q r : Equiv.Perm Y),
      normalizedHamming (r * p) (r * q) = normalizedHamming p q ∧
      normalizedHamming (p * r) (q * r) = normalizedHamming p q := sorry

-- Every permutation model acts on a nonempty set and sends the group identity to the identity permutation.
theorem permutation_model_nonempty_and_unital :
    ∀ {G : Type*} [Group G] [Countable G] (M : PermutationModel G),
      Nonempty (Fin M.size) ∧ M.action (1 : G) = 1 := sorry

-- Product errors and fixed points of nonidentity elements must each be strictly below the point budget.
theorem good_on_iff_point_counts :
    ∀ {G : Type*} [Group G] [Countable G]
      (M : PermutationModel G) (F : Finset G) (ε : ℝ),
      0 < ε → ε < 1 →
      (GoodOn M F ε ↔
        (∀ g ∈ F, ∀ h ∈ F,
          ((Finset.univ.filter (fun z : Fin M.size =>
            M.action (g * h) z ≠ M.action g (M.action h z))).card : ℝ) <
              ε * (M.size : ℝ)) ∧
        (∀ g ∈ F, g ≠ 1 →
          ((Finset.univ.filter (fun z : Fin M.size =>
            M.action g z = z)).card : ℝ) < ε * (M.size : ℝ))) := sorry

-- Adding the identity to the test set imposes no further conditions.
theorem good_on_insert_one_iff :
    ∀ {G : Type*} [Group G] [Countable G] [DecidableEq G]
      (M : PermutationModel G) (F : Finset G) (ε : ℝ),
      0 < ε → ε < 1 →
      (GoodOn M (insert (1 : G) F) ε ↔ GoodOn M F ε) := sorry

-- When one point exhausts the error budget, tested products are exact and tested nonidentity elements act without fixed points.
theorem good_on_iff_exact_below_one_point :
    ∀ {G : Type*} [Group G] [Countable G]
      (M : PermutationModel G) (F : Finset G) (ε : ℝ),
      0 < ε → ε < 1 → ε ≤ 1 / (M.size : ℝ) →
      (GoodOn M F ε ↔
        (∀ g ∈ F, ∀ h ∈ F, M.action (g * h) = M.action g * M.action h) ∧
        (∀ g ∈ F, g ≠ 1 → ∀ z : Fin M.size, M.action g z ≠ z)) := sorry

-- Right multiplication by a tested nonidentity element gives images at distance greater than one minus twice the tolerance.
theorem good_on_separates_right_translates :
    ∀ {G : Type*} [Group G] [Countable G]
      (M : PermutationModel G) (F : Finset G) (ε : ℝ),
      0 < ε → ε < 1 → GoodOn M F ε →
      ∀ g ∈ F, ∀ h ∈ F, h ≠ 1 →
        1 - 2 * ε < normalizedHamming (M.action (g * h)) (M.action g) := sorry

-- The left regular action gives sofic approximations for every finite group.
theorem finite_groups_are_sofic :
    ∀ (G : Type*) [Group G] [Finite G], Sofic G := sorry

-- Restricting the permutation models to a subgroup preserves soficity.
theorem sofic_subgroup_closure :
    ∀ (G : Type*) [Group G] [Countable G] (K : Subgroup G),
      Sofic G → Sofic K := sorry

-- For a countable group, the finite tests are equivalent to a sequence with product errors tending to zero and nonidentity distances tending to one.
theorem sofic_iff_sequence_of_permutation_models :
    ∀ (G : Type*) [Group G] [Countable G],
      Sofic G ↔
        ∃ M : ℕ → PermutationModel G,
          (∀ g h : G,
            Filter.Tendsto
              (fun n : ℕ => normalizedHamming ((M n).action (g * h))
                ((M n).action g * (M n).action h))
              Filter.atTop (nhds (0 : ℝ))) ∧
          (∀ g : G, g ≠ 1 →
            Filter.Tendsto
              (fun n : ℕ => normalizedHamming ((M n).action g) 1)
              Filter.atTop (nhds (1 : ℝ))) := sorry

end Refuto.Fuzz.Oracle.SoficModels
