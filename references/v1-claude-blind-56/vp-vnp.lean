-- fuzz-upstream: formal-math-vp-vnp
-- The claims of ../VpVnp.lean, importing Statement, the module the planted edits change, in place of Challenge.
import Statement

/-!
Source: Claude (Anthropic), “VP ≠ VNP over every field”, `vp-vnp/paper.pdf`
in https://github.com/anthropics/formal-math/tree/main/vp-vnp, §§1 and 1.3.
Corollary 1.2 (Appendix M, Corollary M.4) is published as `Solution.separation`
in `Challenge`, with type `Statement.Separation`: VP is a proper subset of VNP
for every field.

Two permutations give the 2-by-2 permanent, but only the transposition is a
single cycle. At size three only the two 3-cycles contribute to HC. The release
indexes the permanent in the transpose orientation, which gives the same terms
by inversion of the permutation. For circuits the reference uses the lists
`[x, x*x]` and `[x, y, x+y]`; a one-gate list can only be an input or constant,
and a two-gate list cannot combine two different variables. For VP ⊆ VNP,
a zero-bit witness leaves one term, the original polynomial.

These checks cover small polynomials and circuits, and inclusion, not strict
separation or the asymptotic gate lower bounds. They do not settle the empty HC
convention, how unused variables are counted, or the exact encoding of a
polynomial bound. Reindexing the full Boolean cube does not change its sum.
-/
namespace Refuto.Fuzz.Oracle.VpVnp

open MvPolynomial Statement

theorem permanent_two (F : Type) [CommSemiring F] :
    perm F 2 = X (0, 0) * X (1, 1) + X (0, 1) * X (1, 0) := sorry

theorem hamiltonian_two (F : Type) [CommSemiring F] :
    hc F 2 = X (0, 1) * X (1, 0) := sorry

theorem hamiltonian_three (F : Type) [CommSemiring F] :
    hc F 3 = X (0, 1) * X (1, 2) * X (2, 0) + X (0, 2) * X (1, 0) * X (2, 1) := sorry

private noncomputable abbrev x : MvPolynomial (Fin 2) ℚ := X 0
private noncomputable abbrev y : MvPolynomial (Fin 2) ℚ := X 1

theorem no_gate_cannot_output_constant : ¬ Computes (C 1 : MvPolynomial (Fin 2) ℚ) 0 := sorry

theorem square_needs_two_gates : Computes (x * x) 2 ∧ ¬ Computes (x * x) 1 := sorry

theorem sum_needs_three_gates : Computes (x + y) 3 ∧ ¬ Computes (x + y) 2 := sorry

theorem vp_in_vnp (F : Type) [Field F] : VP F ⊆ VNP F := sorry

end Refuto.Fuzz.Oracle.VpVnp
