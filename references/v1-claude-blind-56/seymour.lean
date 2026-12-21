-- fuzz-upstream: openai-math
-- fuzz-open: OAI.SeymourSecondNeighborhood Refuto.Fuzz.Oracle.Seymour
-- fuzz-close: (intro hc; exact absurd (hc.mpr (by simp only [RefOriented]; decide)) (by rintro ⟨⟩; repeat (first | (rename_i h; revert h)); decide))
-- fuzz-close: (intro hc; exact absurd (hc.mp (by constructor <;> decide)) (by simp only [RefOriented]; decide))
-- fuzz-close: (simp [firstNeighbors, secondNeighbors, GoodVertex, refFirst, refSecond, RefGood] <;> decide)
-- fuzz-prove: (simp only [RefOriented]; decide)
import OAI.Combinatorics.SecondNeighborhood.Model

/-!
# Reference reading for the Seymour sample

Written from `[claim].reading` of `samples/seymour.toml`, not from the upstream
definitions: for a vertex `v` of an oriented graph (no loops, no pair of
opposite arcs), `N₁⁺(v) = {u : v → u}` and
`N₂⁺(v) = {w ∉ {v} ∪ N₁⁺(v) : v → u → w for some u}`; a vertex is good when
`|N₁⁺(v)| ≤ |N₂⁺(v)|`.

Each `theorem` is an agreement claim closed by `sorry`. The search refutes
one by finding a relation on `Fin n` where the two sides differ. The last
three assume the reference's own `RefOriented`, because the main theorem is
about oriented graphs only; an upstream edit that changes the definitions
outside them is, within the theorem's hypotheses, no change.
-/

namespace Refuto.Fuzz.Oracle.Seymour

open OAI.SeymourSecondNeighborhood

def RefOriented {n : ℕ} (r : Fin n → Fin n → Prop) : Prop :=
  (∀ v, ¬ r v v) ∧ ∀ u v, r u v → ¬ r v u

def refFirst {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun u => r v u)

def refSecond {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun w => w ∉ ({v} : Finset (Fin n)) ∪ refFirst r v ∧ ∃ u, r v u ∧ r u w)

def RefGood {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] (v : Fin n) : Prop :=
  (refFirst r v).card ≤ (refSecond r v).card

theorem oriented_agrees : ∀ (n : ℕ) (r : Fin n → Fin n → Prop) [DecidableRel r],
    IsOriented r ↔ RefOriented r := sorry

theorem first_agrees : ∀ (n : ℕ) (r : Fin n → Fin n → Prop) [DecidableRel r]
    (hr : RefOriented r) (v w : Fin n), w ∈ firstNeighbors r v ↔ w ∈ refFirst r v := sorry

theorem second_agrees : ∀ (n : ℕ) (r : Fin n → Fin n → Prop) [DecidableRel r]
    (hr : RefOriented r) (v w : Fin n), w ∈ secondNeighbors r v ↔ w ∈ refSecond r v := sorry

theorem good_agrees : ∀ (n : ℕ) (r : Fin n → Fin n → Prop) [DecidableRel r]
    (hr : RefOriented r) (v : Fin n), GoodVertex r v ↔ RefGood r v := sorry

end Refuto.Fuzz.Oracle.Seymour
