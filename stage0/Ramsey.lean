import ComparatorChallenges.I_MulticolorTriangleRamsey

/-!
# Stage 0 evidence: multicolour triangle Ramsey numbers (Erdős problem 183)

Small instances checked against the upstream definitions `TriangleFree`,
`ForcesMonochromaticTriangle` and `triangleRamseyNumber`. This file imports the
upstream challenge module, which holds those definitions and the theorem
statements closed with `sorry`. It uses the definitions only: it does not
import the solution module and does not use any of the `sorry`-ed theorems, so
nothing here is derived from the upstream proof.

The reading comes from chapter 9 of the manuscript
(https://cdn.openai.com/pdf/ten-proofs-oai.pdf, "Super-exponential lower
bounds for R(3, …, 3)"), whose abstract and section 1 define `R_k(3)` as "the
least integer N such that every coloring of E(K_N) with k colors contains a
monochromatic triangle". A colouring with `k` colours is read as a map from
the edges to a set of `k` colours that need not use all of them, and a
monochromatic triangle as three vertices whose three edges have one colour.

Expected values, worked out by hand from that wording before being stated
against the upstream definitions:

* `R_0(3) = 2`. The manuscript states its theorem for `k ≥ 2` and gives no
  value for `k = 0`; this is what its definition gives when read literally.
  With no colours, `K_0` and `K_1` have no edge, so the empty colouring exists
  and has no triangle; `K_2` has an edge and no colouring, so "every colouring
  contains a monochromatic triangle" holds vacuously. The manuscript itself
  uses the colouring of `K_1` with no colours as triangle-free (Proposition
  3.1, stage `j = 0`), and `R_0(3) - 1 = 1` is the neutral value for its
  product inequality `R_{k+l}(3) - 1 ≥ (R_k(3) - 1)(R_l(3) - 1)`.
* `R_1(3) = 3`. One colour makes every triangle monochromatic, and `K_2` has
  no triangle.
* `R_2(3) = 6`. The pentagon colouring of `K_5` (sides one colour, diagonals
  the other) has no monochromatic triangle. In `K_6` a vertex has five edges,
  three of them of one colour; either two of their far ends are joined in that
  colour, or the three far ends form a triangle of the other colour.
* `R_3(3) = 17` (Greenwood and Gleason 1955, cited by the manuscript as
  [GG55]). Colour the edge `{x, y}` of `K_16`, with vertices the elements of
  `GF(16)`, by the coset of the nonzero cubes that contains `x + y`; each of
  the three cosets is sum-free, so there is no monochromatic triangle. In
  `K_17` a vertex has sixteen edges, six of them of one colour; either two of
  their far ends are joined in that colour, or the six far ends use two
  colours only and the case of `K_6` applies.

The `#print axioms` queries at the end are read by `scripts/stage0.sh`.
-/

namespace Refuto.Stage0.Ramsey

open SimpleGraph ErdosProblems.MulticolourTriangleRamsey

/-! ## The reading of `TriangleFree` -/

/-- A colouring is triangle-free exactly when no three distinct vertices have
their three edges of one colour. -/
theorem triangleFree_iff_no_monochromatic_triangle {n k : ℕ}
    (C : TopEdgeLabeling (Fin n) (Fin k)) :
    TriangleFree C ↔
      ∀ (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z),
        ¬ (C.get x y hxy = C.get x z hxz ∧ C.get x z hxz = C.get y z hyz) := by
  constructor
  · rintro h x y z hxy hxz hyz ⟨h1, h2⟩
    refine h (C.get x y hxy) {x, y, z} (is3Clique_triple_iff.2 ?_)
    exact ⟨(TopEdgeLabeling.labelGraph_adj x y).2 ⟨hxy, rfl⟩,
      (TopEdgeLabeling.labelGraph_adj x z).2 ⟨hxz, h1.symm⟩,
      (TopEdgeLabeling.labelGraph_adj y z).2 ⟨hyz, (h1.trans h2).symm⟩⟩
  · intro h c t ht
    obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := is3Clique_iff.1 ht
    rw [TopEdgeLabeling.labelGraph_adj] at hxy hxz hyz
    obtain ⟨hxy, e1⟩ := hxy
    obtain ⟨hxz, e2⟩ := hxz
    obtain ⟨hyz, e3⟩ := hyz
    exact h x y z hxy hxz hyz ⟨e1.trans e2.symm, e2.trans e3.symm⟩

/-! ## Helpers -/

/-- The colouring of `K_n` that gives the edge `{x, y}` the colour `f x y`. -/
def ofFun {n k : ℕ} (f : Fin n → Fin n → Fin k) (hf : ∀ x y, f y x = f x y) :
    TopEdgeLabeling (Fin n) (Fin k) :=
  EdgeLabeling.mk (fun x y _ => f x y) (fun x y _ => hf x y)

theorem ofFun_get {n k : ℕ} (f : Fin n → Fin n → Fin k) (hf : ∀ x y, f y x = f x y)
    (x y : Fin n) (h : x ≠ y) : (ofFun f hf).get x y h = f x y :=
  rfl

/-- A monochromatic triangle in every colouring of `K_n` gives one in every
colouring of a larger complete graph, by restriction to the first `n`
vertices. -/
theorem forces_mono {n m k : ℕ} (h : ForcesMonochromaticTriangle n k) (hnm : n ≤ m) :
    ForcesMonochromaticTriangle m k := by
  intro C hC
  rw [triangleFree_iff_no_monochromatic_triangle] at hC
  refine h (C.pullback (Fin.castLEEmb hnm)) ?_
  rw [triangleFree_iff_no_monochromatic_triangle]
  intro x y z hxy hxz hyz
  exact hC (Fin.castLE hnm x) (Fin.castLE hnm y) (Fin.castLE hnm z)
    (fun e => hxy (Fin.castLE_injective hnm e)) (fun e => hxz (Fin.castLE_injective hnm e))
    (fun e => hyz (Fin.castLE_injective hnm e))

/-- The Ramsey number is `m` once `K_m` forces a monochromatic triangle and no
smaller complete graph does. -/
theorem ramsey_eq {k m : ℕ} (h : ForcesMonochromaticTriangle m k)
    (hlt : ∀ n, n < m → ¬ ForcesMonochromaticTriangle n k) : triangleRamseyNumber k = m := by
  have hmem : ForcesMonochromaticTriangle (triangleRamseyNumber k) k :=
    Nat.sInf_mem (s := {n : ℕ | ForcesMonochromaticTriangle n k}) ⟨m, h⟩
  have hle : triangleRamseyNumber k ≤ m :=
    Nat.sInf_le (s := {n : ℕ | ForcesMonochromaticTriangle n k}) h
  exact le_antisymm hle (Nat.le_of_not_lt fun hl => hlt _ hl hmem)

/-- Six vertices whose edges use only the colours `a` and `b` span a
monochromatic triangle: one of them has three edges of one colour `c` to the
others, and the three far ends either have an edge of colour `c` or form a
triangle of the other colour. -/
theorem not_triangleFree_of_six {n k : ℕ} (C : TopEdgeLabeling (Fin n) (Fin k))
    (a b : Fin k) (S : Finset (Fin n)) (hS : 5 < S.card)
    (hab : ∀ x ∈ S, ∀ y ∈ S, ∀ h : x ≠ y, C.get x y h = a ∨ C.get x y h = b) :
    ¬ TriangleFree C := by
  intro hC
  rw [triangleFree_iff_no_monochromatic_triangle] at hC
  obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  let g : Fin n → Fin k := fun x => if h : v ≠ x then C.get v x h else a
  have hg : ∀ x ∈ S.erase v, g x ∈ ({a, b} : Finset (Fin k)) := by
    intro x hx
    have hvx : v ≠ x := (Finset.ne_of_mem_erase hx).symm
    simp only [g, dif_pos hvx, Finset.mem_insert, Finset.mem_singleton]
    exact hab v hv x (Finset.mem_of_mem_erase hx) hvx
  have hcard : ({a, b} : Finset (Fin k)).card * 2 < (S.erase v).card := by
    have h1 := Finset.card_le_two (a := a) (b := b)
    have h2 := Finset.card_erase_of_mem hv
    omega
  obtain ⟨c, hc, hlt⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hg hcard
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 hlt
  obtain ⟨hxS, hx⟩ := Finset.mem_filter.1 hx
  obtain ⟨hyS, hy⟩ := Finset.mem_filter.1 hy
  obtain ⟨hzS, hz⟩ := Finset.mem_filter.1 hz
  have hvx : v ≠ x := (Finset.ne_of_mem_erase hxS).symm
  have hvy : v ≠ y := (Finset.ne_of_mem_erase hyS).symm
  have hvz : v ≠ z := (Finset.ne_of_mem_erase hzS).symm
  simp only [g, dif_pos hvx] at hx
  simp only [g, dif_pos hvy] at hy
  simp only [g, dif_pos hvz] at hz
  have hc' : c = a ∨ c = b := by simpa using hc
  have key : ∀ p q : Fin k, (p = a ∨ p = b) → (q = a ∨ q = b) → p ≠ c → q ≠ c → p = q := by
    intro p q hp hq hpc hqc
    rcases hc' with h | h <;> rcases hp with hp | hp <;> rcases hq with hq | hq <;>
      simp_all
  have hxy2 := hab x (Finset.mem_of_mem_erase hxS) y (Finset.mem_of_mem_erase hyS) hxy
  have hxz2 := hab x (Finset.mem_of_mem_erase hxS) z (Finset.mem_of_mem_erase hzS) hxz
  have hyz2 := hab y (Finset.mem_of_mem_erase hyS) z (Finset.mem_of_mem_erase hzS) hyz
  by_cases h1 : C.get x y hxy = c
  · exact hC v x y hvx hvy hxy ⟨hx.trans hy.symm, hy.trans h1.symm⟩
  by_cases h2 : C.get x z hxz = c
  · exact hC v x z hvx hvz hxz ⟨hx.trans hz.symm, hz.trans h2.symm⟩
  by_cases h3 : C.get y z hyz = c
  · exact hC v y z hvy hvz hyz ⟨hy.trans hz.symm, hz.trans h3.symm⟩
  exact hC x y z hxy hxz hyz ⟨key _ _ hxy2 hxz2 h1 h2, key _ _ hxz2 hyz2 h2 h3⟩

/-! ## No colours: `R_0(3) = 2` -/

/-- `K_1` has no edge, so it has a colouring with no colours, and that
colouring has no triangle. -/
theorem not_forces_one_zero : ¬ ForcesMonochromaticTriangle 1 0 := by
  intro h
  have hE : ∀ e : (⊤ : SimpleGraph (Fin 1)).edgeSet, False := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_edgeSet, top_adj] at he
      exact he (Subsingleton.elim x y)
  exact h (fun e => (hE e).elim) (fun c => c.elim0)

/-- `K_2` has an edge, so it has no colouring with no colours, and the
condition holds vacuously. -/
theorem forces_two_zero : ForcesMonochromaticTriangle 2 0 := by
  intro C _
  exact (C.get 0 1 (by decide)).elim0

theorem ramsey_zero : triangleRamseyNumber 0 = 2 :=
  ramsey_eq forces_two_zero fun _ hn h => not_forces_one_zero (forces_mono h (by omega))

/-! ## One colour: `R_1(3) = 3` -/

/-- Two vertices span no triangle. -/
theorem not_forces_two_one : ¬ ForcesMonochromaticTriangle 2 1 := by
  intro h
  exact h (fun _ => 0) fun _ => cliqueFree_of_card_lt (by simp)

/-- With one colour the triangle `K_3` is monochromatic. -/
theorem forces_three_one : ForcesMonochromaticTriangle 3 1 := by
  intro C hC
  rw [triangleFree_iff_no_monochromatic_triangle] at hC
  exact hC 0 1 2 (by decide) (by decide) (by decide)
    ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

theorem ramsey_one : triangleRamseyNumber 1 = 3 :=
  ramsey_eq forces_three_one fun _ hn h => not_forces_two_one (forces_mono h (by omega))

/-! ## Two colours: `R_2(3) = 6` -/

/-- `K_3` with two colours available and all three edges of colour 0. -/
def mono3 : TopEdgeLabeling (Fin 3) (Fin 2) := fun _ => 0

/-- A colouring need not use every colour: the triangle with all edges of
colour 0 is monochromatic although colour 1 is unused. -/
theorem mono3_not_triangleFree : ¬ TriangleFree mono3 := by
  rw [triangleFree_iff_no_monochromatic_triangle]
  intro h
  exact h 0 1 2 (by decide) (by decide) (by decide) ⟨rfl, rfl⟩

/-- `K_3` with the edge `{0, 1}` of colour 1 and the other two of colour 0. -/
def mixed3 : TopEdgeLabeling (Fin 3) (Fin 2) :=
  ofFun (fun x y => if x + y = 1 then 1 else 0) (by decide)

/-- A triangle with two colours on its edges is not monochromatic. -/
theorem mixed3_triangleFree : TriangleFree mixed3 := by
  rw [triangleFree_iff_no_monochromatic_triangle]
  simp only [mixed3, ofFun_get]
  decide

/-- The pentagon colouring of `K_5`: the sides `{x, x + 1}` get colour 0 and
the diagonals colour 1. -/
def pentagon : TopEdgeLabeling (Fin 5) (Fin 2) :=
  ofFun (fun x y => if y = x + 1 ∨ x = y + 1 then 0 else 1) (by decide)

theorem pentagon_triangleFree : TriangleFree pentagon := by
  rw [triangleFree_iff_no_monochromatic_triangle]
  simp only [pentagon, ofFun_get]
  decide

theorem not_forces_five_two : ¬ ForcesMonochromaticTriangle 5 2 :=
  fun h => h pentagon pentagon_triangleFree

/-- Every colouring of `K_6` with two colours has a monochromatic triangle. -/
theorem forces_six_two : ForcesMonochromaticTriangle 6 2 := by
  intro C
  refine not_triangleFree_of_six C 0 1 Finset.univ (by simp) ?_
  intro x _ y _ hxy
  generalize C.get x y hxy = p
  revert p
  decide

theorem ramsey_two : triangleRamseyNumber 2 = 6 :=
  ramsey_eq forces_six_two fun _ hn h => not_forces_five_two (forces_mono h (by omega))

/-! ## Three colours: `R_3(3) = 17` -/

/-- The colour of a nonzero element `d` of `GF(16) = F_2[t] / (t^4 + t + 1)`,
written as a number below 16 by its bits: 0 for the cubes
`{1, 8, 10, 12, 15}`, 1 for `t` times a cube `{2, 3, 7, 11, 13}`, and 2 for
`t^2` times a cube `{4, 5, 6, 9, 14}`. -/
def cubeClass (d : ℕ) : Fin 3 :=
  if d = 1 ∨ d = 8 ∨ d = 10 ∨ d = 12 ∨ d = 15 then 0
  else if d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 11 ∨ d = 13 then 1
  else 2

/-- The Greenwood–Gleason colouring of `K_16`: the edge `{x, y}` gets the
class of `x + y` in `GF(16)`, which is the bitwise exclusive or. -/
def clebsch : TopEdgeLabeling (Fin 16) (Fin 3) :=
  ofFun (fun x y => cubeClass (x.val ^^^ y.val)) (fun x y => by rw [Nat.xor_comm])

theorem clebsch_triangleFree : TriangleFree clebsch := by
  rw [triangleFree_iff_no_monochromatic_triangle]
  simp only [clebsch, ofFun_get]
  decide

theorem not_forces_sixteen_three : ¬ ForcesMonochromaticTriangle 16 3 :=
  fun h => h clebsch clebsch_triangleFree

/-- Every colouring of `K_17` with three colours has a monochromatic triangle:
vertex 0 has six edges of one colour `c`, and their far ends either have an
edge of colour `c` or use the other two colours only. -/
theorem forces_seventeen_three : ForcesMonochromaticTriangle 17 3 := by
  intro C hC
  have hC' := (triangleFree_iff_no_monochromatic_triangle C).1 hC
  have others : ∀ c : Fin 3, ∃ a b : Fin 3, ∀ p, p ≠ c → p = a ∨ p = b := by decide
  let g : Fin 17 → Fin 3 := fun x => if h : (0 : Fin 17) ≠ x then C.get 0 x h else 0
  have hcard : (Finset.univ : Finset (Fin 3)).card * 5 <
      ((Finset.univ : Finset (Fin 17)).erase 0).card := by simp
  obtain ⟨c, -, hlt⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun x _ => Finset.mem_univ (g x)) hcard
  obtain ⟨a, b, hab⟩ := others c
  refine not_triangleFree_of_six C a b _ hlt ?_ hC
  intro x hx y hy hxy
  refine hab _ fun e => ?_
  obtain ⟨hx0, hxc⟩ := Finset.mem_filter.1 hx
  obtain ⟨hy0, hyc⟩ := Finset.mem_filter.1 hy
  have hx0' : (0 : Fin 17) ≠ x := (Finset.ne_of_mem_erase hx0).symm
  have hy0' : (0 : Fin 17) ≠ y := (Finset.ne_of_mem_erase hy0).symm
  simp only [g, dif_pos hx0'] at hxc
  simp only [g, dif_pos hy0'] at hyc
  exact hC' 0 x y hx0' hy0' hxy ⟨hxc.trans hyc.symm, hyc.trans e.symm⟩

theorem ramsey_three : triangleRamseyNumber 3 = 17 :=
  ramsey_eq forces_seventeen_three fun _ hn h =>
    not_forces_sixteen_three (forces_mono h (by omega))

end Refuto.Stage0.Ramsey

#print axioms Refuto.Stage0.Ramsey.triangleFree_iff_no_monochromatic_triangle
#print axioms Refuto.Stage0.Ramsey.mono3_not_triangleFree
#print axioms Refuto.Stage0.Ramsey.mixed3_triangleFree
#print axioms Refuto.Stage0.Ramsey.pentagon_triangleFree
#print axioms Refuto.Stage0.Ramsey.not_forces_one_zero
#print axioms Refuto.Stage0.Ramsey.forces_two_zero
#print axioms Refuto.Stage0.Ramsey.ramsey_zero
#print axioms Refuto.Stage0.Ramsey.not_forces_two_one
#print axioms Refuto.Stage0.Ramsey.forces_three_one
#print axioms Refuto.Stage0.Ramsey.ramsey_one
#print axioms Refuto.Stage0.Ramsey.not_forces_five_two
#print axioms Refuto.Stage0.Ramsey.forces_six_two
#print axioms Refuto.Stage0.Ramsey.ramsey_two
#print axioms Refuto.Stage0.Ramsey.not_forces_sixteen_three
#print axioms Refuto.Stage0.Ramsey.forces_seventeen_three
#print axioms Refuto.Stage0.Ramsey.ramsey_three
