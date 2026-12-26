import ComparatorChallenges.J_TwoDegenerateGraphs

/-!
# Stage 0 evidence: a 2-degenerate counterexample to Erdős problem 146

Small instances checked against the upstream definitions `neighborsWithin`,
`IsDegenerate`, `IsTwoDegenerate` and `DegeneracyConjectureStatement`. This
file imports the upstream challenge module, which holds the definitions and
the two target statements closed with `sorry`. It does not import the module
that proves them, and it never uses the two `sorry`-ed theorems, so nothing
here is derived from the upstream proof.

The reading is taken from chapter 10 of "Ten Advances in Mathematics and
Theoretical Computer Science" (OpenAI,
https://cdn.openai.com/pdf/ten-proofs-oai.pdf), section 1.2:

* "A graph `H` is `r`-degenerate if every nonempty subgraph of `H` has a
  vertex of degree at most `r`."
* Erdős conjectured that every fixed bipartite `r`-degenerate graph `H`
  satisfies `ex(n, H) = O(n^(2 - 1/r))`.
* Theorem 1.2: there are a fixed connected bipartite 2-degenerate graph `H`
  and constants `c, ε > 0` with `ex(n, H) ≥ c n^(3/2 + ε)` for all large `n`.

Section 6 builds `H` in layers: `V₀` has `L₀ ≥ 4` vertices, `Vᵢ` is the set of
pairs of `Vᵢ₋₁`, and each pair is joined to its two members.

The expected values below were worked out by hand from that wording before
being stated against the upstream definitions. A vertex of degree at most `r`
in the subgraph induced on `s` is a vertex of `s` with at most `r` neighbours
inside `s`; passing to a non-induced subgraph only lowers degrees, so "every
subgraph" and "every induced subgraph" give the same notion.

The concrete instances are closed by `decide` over all vertex subsets, after
`neighborsWithin` (defined with a classical filter) is rewritten to a
decidable filter by the helper `within_eq`.

The `#print axioms` queries at the end are read by `scripts/stage0.sh`.
-/

namespace Refuto.Stage0.TwoDegenerate

open TwoDegenerateGraphs

/-! ## Helpers (not instances) -/

theorem mem_within {V : Type*} (G : SimpleGraph V) (s : Finset V) (v w : V) :
    w ∈ neighborsWithin G s v ↔ w ∈ s ∧ G.Adj v w := by
  simp [neighborsWithin]

theorem within_eq {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V)
    (v : V) : neighborsWithin G s v = s.filter (G.Adj v) := by
  ext w
  simp [mem_within]

/-! ## The graphs -/

/-- The star `K_{1,3}`: centre `0`, leaves `1, 2, 3`. -/
def star : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun a b => a = 0 ∧ b ≠ 0

instance : DecidableRel star.Adj := by unfold star; infer_instance

/-- The 4-cycle `0 - 1 - 2 - 3 - 0`. -/
def c4 : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun a b => b = a + 1

instance : DecidableRel c4.Adj := by unfold c4; infer_instance

/-- `K_4` on `0, 1, 2, 3` with a pendant vertex `4` attached to `0`. -/
def k4pendant : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun a b => (a.val < 4 ∧ b.val < 4) ∨ (a = 4 ∧ b = 0)

instance : DecidableRel k4pendant.Adj := by unfold k4pendant; infer_instance

/-- `K_{3,3}` with sides `{0, 1, 2}` and `{3, 4, 5}`. -/
def k33 : SimpleGraph (Fin 6) := SimpleGraph.fromRel fun a b => a.val < 3 ∧ 3 ≤ b.val

instance : DecidableRel k33.Adj := by unfold k33; infer_instance

/-- The edges of `layer`: each pair vertex with its two members. -/
def layerEdges : List (Fin 10 × Fin 10) :=
  [(4, 0), (4, 1), (5, 0), (5, 2), (6, 0), (6, 3), (7, 1), (7, 2), (8, 1), (8, 3), (9, 2), (9, 3)]

/-- The first two layers of the paper's graph for `L₀ = 4`: base vertices
`0, 1, 2, 3` and one vertex for each of the six pairs, `4 = {0, 1}`,
`5 = {0, 2}`, `6 = {0, 3}`, `7 = {1, 2}`, `8 = {1, 3}`, `9 = {2, 3}`, joined to
its two members. -/
def layer : SimpleGraph (Fin 10) := SimpleGraph.fromRel fun a b => (a, b) ∈ layerEdges

instance : DecidableRel layer.Adj := by unfold layer; infer_instance

/-! ## `neighborsWithin`: the neighbours of `v` that lie in `s` -/

/-- Inside the whole star, the centre has the three leaves as neighbours. -/
theorem star_within_univ : neighborsWithin star Finset.univ 0 = {1, 2, 3} := by
  rw [within_eq]
  decide +kernel

/-- Inside `{0, 1}` the centre has one neighbour: leaves outside the set are
not counted, and the centre is not its own neighbour. -/
theorem star_within_pair : neighborsWithin star {0, 1} 0 = {1} := by
  rw [within_eq]
  decide +kernel

/-! ## `IsDegenerate`: boundary cases -/

/-- A graph with no vertices has no nonempty subgraph. -/
theorem empty_degenerate_zero : IsDegenerate 0 (⊥ : SimpleGraph (Fin 0)) := by
  simp only [IsDegenerate, within_eq]
  decide +kernel

/-- Three vertices and no edge: every vertex has degree 0. -/
theorem edgeless_degenerate_zero : IsDegenerate 0 (⊥ : SimpleGraph (Fin 3)) := by
  simp only [IsDegenerate, within_eq]
  decide +kernel

/-- A single edge: both ends have degree 1, so it is not 0-degenerate. -/
theorem edge_not_degenerate_zero : ¬ IsDegenerate 0 (⊤ : SimpleGraph (Fin 2)) := by
  simp only [IsDegenerate, within_eq]
  decide +kernel

/-! ## `IsDegenerate`: small graphs -/

/-- A tree is 1-degenerate although its centre has degree 3: one vertex of
small degree in each subgraph is enough. -/
theorem star_degenerate_one : IsDegenerate 1 star := by
  simp only [IsDegenerate, within_eq]
  decide +kernel

/-- In the 4-cycle every vertex has degree 2. -/
theorem c4_not_degenerate_one : ¬ IsDegenerate 1 c4 := by
  simp only [IsDegenerate, within_eq]
  decide +kernel

theorem c4_twoDegenerate : IsTwoDegenerate c4 := by
  simp only [IsTwoDegenerate, IsDegenerate, within_eq]
  decide +kernel

/-- The whole graph has a vertex of degree 1, but the subgraph `K_4` has
minimum degree 3: every subgraph counts, not only the whole graph. -/
theorem k4pendant_not_twoDegenerate : ¬ IsTwoDegenerate k4pendant := by
  simp only [IsTwoDegenerate, IsDegenerate, within_eq]
  decide +kernel

/-- `K_{3,3}` has minimum degree 3. It is connected and bipartite, both sides
have maximum degree 3, and `ex(n, K_{3,3})` has order `n^(5/3)`, so a
predicate that accepted it would make the main theorem easy. -/
theorem k33_not_twoDegenerate : ¬ IsTwoDegenerate k33 := by
  simp only [IsTwoDegenerate, IsDegenerate, within_eq]
  decide +kernel

theorem k33_degenerate_three : IsDegenerate 3 k33 := by
  simp only [IsDegenerate, within_eq]
  decide +kernel

/-! ## The paper's layered graph, first two layers -/

/-- A subgraph with a pair vertex has that vertex of degree at most 2; a
subgraph of base vertices only has no edge. The base vertices have degree 3. -/
theorem layer_twoDegenerate : IsTwoDegenerate layer := by
  simp only [IsTwoDegenerate, IsDegenerate, within_eq]
  decide +kernel

/-- The 6-cycle `0 - {0,1} - 1 - {1,2} - 2 - {0,2} - 0` has minimum degree 2. -/
theorem layer_not_degenerate_one : ¬ IsDegenerate 1 layer := by
  simp only [IsDegenerate, within_eq]
  decide +kernel

/-! ## The paper's sentence, in Mathlib's vocabulary -/

/-- For a finite graph, `IsDegenerate r G` says that every nonempty subgraph
(induced or not) has a vertex of degree at most `r`. -/
theorem isDegenerate_iff_subgraph {V : Type*} [Finite V] (r : ℕ) (G : SimpleGraph V) :
    IsDegenerate r G ↔
      ∀ G' : G.Subgraph, G'.verts.Nonempty →
        ∃ v ∈ G'.verts, (G'.neighborSet v).ncard ≤ r := by
  constructor
  · intro h G' hne
    have hfin : G'.verts.Finite := Set.toFinite _
    obtain ⟨v, hv, hc⟩ := h hfin.toFinset (by simpa using hne)
    refine ⟨v, by simpa using hv, le_trans ?_ hc⟩
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ (Finset.finite_toSet _)
    intro w hw
    have hadj : G'.Adj v w := hw
    simp only [Finset.mem_coe, mem_within, Set.Finite.mem_toFinset]
    exact ⟨G'.edge_vert hadj.symm, hadj.adj_sub⟩
  · intro h s hs
    obtain ⟨v, hv, hc⟩ := h ((⊤ : G.Subgraph).induce (s : Set V)) (by simpa using hs)
    refine ⟨v, by simpa using hv, le_trans ?_ hc⟩
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ (Set.toFinite _)
    intro w hw
    simp only [Finset.mem_coe, mem_within] at hw
    have hv' : v ∈ s := by simpa using hv
    simp [hv', hw.1, hw.2]

/-! ## `DegeneracyConjectureStatement` -/

/-- The case `r = 2` of the formal conjecture is the bound `O(n^(3/2))` for
every bipartite 2-degenerate graph: `2 - 1/2` is computed in the reals. -/
theorem conjecture_two_degenerate (h : DegeneracyConjectureStatement) (q : ℕ)
    (H : SimpleGraph (Fin q)) (hb : H.IsBipartite) (hd : IsTwoDegenerate H) :
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (SimpleGraph.extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  have key := h 2 q H (by norm_num) hb hd
  have e : ((2 : ℕ) : ℝ) - 1 / ((2 : ℕ) : ℝ) = (3 : ℝ) / 2 := by norm_num
  rwa [e] at key

/-- A graph as in Theorem 1.2 (bipartite, 2-degenerate, `ex(n, H) ≥ c n^(3/2 + ε)`
for large `n`) refutes the formal conjecture. The hypothesis is a part of the
upstream statement `twoDegenerateExtremalCounterexample`; it is assumed here,
not used as a theorem. -/
theorem counterexample_refutes_conjecture
    (hex : ∃ (q : ℕ) (H : SimpleGraph (Fin q)), H.IsBipartite ∧ IsTwoDegenerate H ∧
      ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ᶠ n : ℕ in Filter.atTop,
        c * (n : ℝ) ^ ((3 : ℝ) / 2 + ε) ≤ (SimpleGraph.extremalNumber n H : ℝ)) :
    ¬ DegeneracyConjectureStatement := by
  intro hconj
  obtain ⟨q, H, hb, hd, c, ε, hc, hε, hlow⟩ := hex
  obtain ⟨C, hC⟩ := (conjecture_two_degenerate hconj q H hb hd).bound
  have hgrow : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ ε) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, ⟨h1, h2, h3⟩, hn⟩ :=
    ((hlow.and (hC.and (hgrow.eventually_gt_atTop (C / c)))).and
      (Filter.eventually_gt_atTop 0)).exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hn' _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hpos.le] at h2
  rw [Real.rpow_add hn'] at h1
  have h4 : c * (n : ℝ) ^ ε ≤ C := by
    by_contra hlt
    rw [not_le] at hlt
    nlinarith [mul_lt_mul_of_pos_right hlt hpos]
  have h5 : (n : ℝ) ^ ε ≤ C / c := by
    rw [le_div_iff₀ hc]
    linarith
  linarith

end Refuto.Stage0.TwoDegenerate

#print axioms Refuto.Stage0.TwoDegenerate.star_within_univ
#print axioms Refuto.Stage0.TwoDegenerate.star_within_pair
#print axioms Refuto.Stage0.TwoDegenerate.empty_degenerate_zero
#print axioms Refuto.Stage0.TwoDegenerate.edgeless_degenerate_zero
#print axioms Refuto.Stage0.TwoDegenerate.edge_not_degenerate_zero
#print axioms Refuto.Stage0.TwoDegenerate.star_degenerate_one
#print axioms Refuto.Stage0.TwoDegenerate.c4_not_degenerate_one
#print axioms Refuto.Stage0.TwoDegenerate.c4_twoDegenerate
#print axioms Refuto.Stage0.TwoDegenerate.k4pendant_not_twoDegenerate
#print axioms Refuto.Stage0.TwoDegenerate.k33_not_twoDegenerate
#print axioms Refuto.Stage0.TwoDegenerate.k33_degenerate_three
#print axioms Refuto.Stage0.TwoDegenerate.layer_twoDegenerate
#print axioms Refuto.Stage0.TwoDegenerate.layer_not_degenerate_one
#print axioms Refuto.Stage0.TwoDegenerate.isDegenerate_iff_subgraph
#print axioms Refuto.Stage0.TwoDegenerate.conjecture_two_degenerate
#print axioms Refuto.Stage0.TwoDegenerate.counterexample_refutes_conjecture
