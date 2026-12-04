module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature
public import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Gauss–Legendre Quadrature, Affine Probability Rules, and Pólya–Steklov Convergence

Develops the classical `n`-point Gauss–Legendre quadrature nodes
`PaperLib.Polynomial.gaussLegendreNode` and weights `PaperLib.Polynomial.gaussLegendreWeight` on
`[-1, 1]` by specializing `PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature` to
`α = 0, β = 0`, bridges them directly to `PaperLib.Polynomial.legendre`
(`PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre`) and to
`Quadrature.gaussLegendreUnitNodes` / `Quadrature.gaussLegendreUnitRule` on `[0, 1]`
(`PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto`), introduces the affine-rescaled
nodes `PaperLib.Polynomial.gaussLegendreProbNode` and probability weights
`PaperLib.Polynomial.gaussLegendreProbWeight` for `TauCeti.Probability.uniformMeasure a b`
(including symmetric intervals `[-Δ, Δ]`), proves Pólya–Steklov uniform-error bounds and
continuous-function convergence alongside high-order `C^{2n}` smooth error estimates, and exhibits
explicit low-order (`n = 1, 2`) formulas and general degree-`2n` sharpness witnesses.

## Main declarations

* **Standard `[-1, 1]` Gauss–Legendre nodes & weights**: `PaperLib.Polynomial.gaussLegendreNode`,
  `PaperLib.Polynomial.gaussLegendreNode_def`,
  `PaperLib.Polynomial.strictMono_gaussLegendreNode`,
  `PaperLib.Polynomial.injective_gaussLegendreNode`,
  `PaperLib.Polynomial.gaussLegendreNode_mem_Ioo`,
  `PaperLib.Polynomial.gaussLegendreNode_mem_Icc`,
  `PaperLib.Polynomial.gaussLegendreNode_rev`,
  `PaperLib.Polynomial.aeval_legendre_gaussLegendreNode`,
  `PaperLib.Polynomial.eval_map_legendre_gaussLegendreNode`,
  `PaperLib.Polynomial.mem_roots_map_legendre_iff`,
  `PaperLib.Polynomial.eq_gaussLegendreNode_of_strictMono_roots`,
  `PaperLib.Polynomial.gaussLegendreWeight`, `PaperLib.Polynomial.gaussLegendreWeight_def`,
  `PaperLib.Polynomial.gaussLegendreWeight_eq_integral_basis`,
  `PaperLib.Polynomial.gaussLegendreWeight_eq_integral_basis_sq`,
  `PaperLib.Polynomial.gaussLegendreWeight_pos`, `PaperLib.Polynomial.sum_gaussLegendreWeight`,
  `PaperLib.Polynomial.gaussLegendreWeight_rev`,
  `PaperLib.Polynomial.integral_poly_eq_sum_gaussLegendreWeight`,
  `PaperLib.Polynomial.integral_poly_eq_sum_gaussLegendreWeight_of_natDegree_lt`,
  `PaperLib.Polynomial.sum_gaussLegendreWeight_mul_legendre_mul`.
* **Affine probability rules on `[a, b]` and `[-Δ, Δ]`**:
  `PaperLib.Polynomial.gaussLegendreProbNode`, `PaperLib.Polynomial.gaussLegendreProbNode_def`,
  `PaperLib.Polynomial.gaussLegendreProbNode_neg_one_one`,
  `PaperLib.Polynomial.gaussLegendreProbNode_zero_one`,
  `PaperLib.Polynomial.gaussLegendreProbNode_neg_pos`,
  `PaperLib.Polynomial.strictMono_gaussLegendreProbNode`,
  `PaperLib.Polynomial.injective_gaussLegendreProbNode`,
  `PaperLib.Polynomial.gaussLegendreProbNode_mem_Ioo`,
  `PaperLib.Polynomial.gaussLegendreProbNode_mem_Icc`,
  `PaperLib.Polynomial.gaussLegendreProbNode_symm`,
  `PaperLib.Polynomial.gaussLegendreProbWeight`, `PaperLib.Polynomial.gaussLegendreProbWeight_def`,
  `PaperLib.Polynomial.gaussLegendreProbWeight_pos`,
  `PaperLib.Polynomial.gaussLegendreProbWeight_nonneg`,
  `PaperLib.Polynomial.sum_gaussLegendreProbWeight`,
  `PaperLib.Polynomial.gaussLegendreProbWeight_rev`,
  `PaperLib.Polynomial.integral_uniformMeasure_poly_eq_sum_gaussLegendre`,
  `PaperLib.Polynomial.integral_uniformMeasure_poly_eq_sum_gaussLegendre_of_natDegree_lt`,
  `PaperLib.Polynomial.integral_Icc_eq_sum_gaussLegendre`,
  `PaperLib.Polynomial.integral_Icc_eq_sum_gaussLegendre_of_natDegree_lt`,
  `PaperLib.Polynomial.integral_Icc_neg_pos_eq_sum_gaussLegendre`,
  `PaperLib.Polynomial.sum_gaussLegendreProbWeight_mul_probLegendreFun_mul`.
* **Bridge to `GaussLegendreLobatto` on `[0, 1]`**:
  `PaperLib.Polynomial.shiftedLegendreReal_eq_map_legendre_comp`,
  `PaperLib.Polynomial.eval_shiftedLegendreReal_eq_aeval_legendre`,
  `PaperLib.Polynomial.eval_shiftedLegendreReal_one_add_div_two`,
  `PaperLib.Polynomial.gaussLegendreUnitNodes_eq_gaussLegendreProbNode`,
  `PaperLib.Polynomial.gaussLegendreUnitNodes_eq_one_add_jacobiZero_div_two`,
  `PaperLib.Polynomial.gaussLegendreUnitRule_weights_eq_gaussLegendreProbWeight`,
  `PaperLib.Polynomial.gaussLegendreUnitRule_weights_eq_half_gaussJacobiWeight`,
  `PaperLib.Polynomial.gaussLegendreUnitRule_eval_eq_sum_gaussLegendreProbWeight`,
  `PaperLib.Polynomial.gaussLegendreUnitRule_evalInterval_eq_sum_gaussLegendreProbWeight`.
* **Error bounds & Pólya–Steklov convergence**:
  `PaperLib.Polynomial.abs_integral_uniformMeasure_sub_sum_gaussLegendre_le`,
  `PaperLib.Polynomial.abs_integral_uniformMeasure_sub_sum_gaussLegendre_le_of_natDegree_lt`,
  `PaperLib.Polynomial.abs_integral_Icc_sub_sum_gaussLegendre_le`,
  `PaperLib.Polynomial.abs_integral_Icc_neg_pos_sub_sum_gaussLegendre_le`,
  `PaperLib.Polynomial.tendsto_sum_gaussLegendreProbWeight_mul_eq_integral_uniformMeasure`,
  `PaperLib.Polynomial.tendsto_interval_sum_gaussLegendreProbWeight_mul_eq_integral`,
  `PaperLib.Polynomial.norm_integral_sub_sum_gaussLegendreProbWeight_le_of_contDiff`,
  `PaperLib.Polynomial.abs_integral_uniformMeasure_sub_sum_gaussLegendre_le_of_contDiff`.
* **Low-order formulas & sharpness witnesses**:
  `PaperLib.Polynomial.gaussLegendreNode_one_zero`,
  `PaperLib.Polynomial.gaussLegendreWeight_one_zero`,
  `PaperLib.Polynomial.gaussLegendreProbNode_one_zero`,
  `PaperLib.Polynomial.gaussLegendreProbWeight_one_zero`,
  `PaperLib.Polynomial.gaussLegendreNode_two_zero`,
  `PaperLib.Polynomial.gaussLegendreNode_two_one`,
  `PaperLib.Polynomial.gaussLegendreWeight_two_zero`,
  `PaperLib.Polynomial.gaussLegendreWeight_two_one`,
  `PaperLib.Polynomial.gaussLegendreProbWeight_two_zero`,
  `PaperLib.Polynomial.gaussLegendreProbWeight_two_one`,
  `PaperLib.Polynomial.integral_poly_two_ne_sum_gaussLegendreWeight_one`,
  `PaperLib.Polynomial.integral_uniformMeasure_sub_midpoint_sq_ne_sum_gaussLegendre_one`,
  `PaperLib.Polynomial.not_exact_deg_two_mul_gaussLegendreWeight`.
-/

public section

open Polynomial

noncomputable section

open Finset MeasureTheory TauCeti.Probability
open scoped Nat

namespace PaperLib.Polynomial

/-! ### 1. Standard `[-1, 1]` Gauss–Legendre Nodes, Weights, and Exactness -/

section StandardGaussLegendre

/-- The `j`-th Gauss–Legendre node on `(-1, 1)` (`j : Fin n`), defined as `jacobiZero 0 0 n j`,
the `j`-th smallest real root of the `n`-th Legendre polynomial `P_n`. -/
@[expose] def gaussLegendreNode (n : ℕ) (j : Fin n) : ℝ :=
  jacobiZero 0 0 n j

/-- Definitional characterization of `PaperLib.Polynomial.gaussLegendreNode`. -/
theorem gaussLegendreNode_def (n : ℕ) (j : Fin n) :
    gaussLegendreNode n j = jacobiZero 0 0 n j :=
  rfl

/-- The Gauss–Legendre nodes `gaussLegendreNode n` are strictly increasing. -/
theorem strictMono_gaussLegendreNode (n : ℕ) : StrictMono (gaussLegendreNode n) :=
  strictMono_jacobiZero (by norm_num) (by norm_num) n

/-- The Gauss–Legendre nodes `gaussLegendreNode n` are pairwise distinct. -/
theorem injective_gaussLegendreNode (n : ℕ) : Function.Injective (gaussLegendreNode n) :=
  (strictMono_gaussLegendreNode n).injective

/-- Every Gauss–Legendre node `gaussLegendreNode n j` lies strictly inside `(-1, 1)`. -/
theorem gaussLegendreNode_mem_Ioo (n : ℕ) (j : Fin n) :
    gaussLegendreNode n j ∈ Set.Ioo (-1 : ℝ) 1 :=
  jacobiZero_mem_Ioo (by norm_num) (by norm_num) n j

/-- Every Gauss–Legendre node `gaussLegendreNode n j` lies in `[-1, 1]`. -/
theorem gaussLegendreNode_mem_Icc (n : ℕ) (j : Fin n) :
    gaussLegendreNode n j ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (gaussLegendreNode_mem_Ioo n j)

/-- Reflection symmetry of the standard Gauss–Legendre nodes: `x_j = -x_{n - 1 - j}`. -/
theorem gaussLegendreNode_rev (n : ℕ) (j : Fin n) :
    gaussLegendreNode n j = -gaussLegendreNode n j.rev :=
  jacobiZero_eq_neg_jacobiZero_rev (by norm_num) (by norm_num) n j

/-- Every Gauss–Legendre node `gaussLegendreNode n j` is a real root of
`PaperLib.Polynomial.legendre n`. -/
@[simp]
theorem aeval_legendre_gaussLegendreNode (n : ℕ) (j : Fin n) :
    aeval (gaussLegendreNode n j) (legendre n) = 0 := by
  rw [aeval_legendre_eq_eval_jacobiPoly]
  exact eval_jacobiZero (by norm_num) (by norm_num) n j

/-- Evaluation of `(legendre n).map (algebraMap ℚ ℝ)` at `gaussLegendreNode n j` vanishes. -/
theorem eval_map_legendre_gaussLegendreNode (n : ℕ) (j : Fin n) :
    ((legendre n).map (algebraMap ℚ ℝ)).eval (gaussLegendreNode n j) = 0 := by
  rw [eval_map, ← aeval_def]
  exact aeval_legendre_gaussLegendreNode n j

/-- Membership in the real root multiset of `legendre n` is equivalent to being
`gaussLegendreNode n j` for some `j : Fin n`. -/
theorem mem_roots_map_legendre_iff {n : ℕ} {x : ℝ} :
    x ∈ ((legendre n).map (algebraMap ℚ ℝ)).roots ↔ ∃ j : Fin n, gaussLegendreNode n j = x := by
  rw [legendre_map_eq_jacobiPoly ℝ n]
  exact mem_roots_jacobiPoly_iff_exists_jacobiZero (by norm_num) (by norm_num)

/-- Uniqueness characterization of `gaussLegendreNode n`: any strictly increasing `n`-tuple of
real roots of `legendre n` coincides with `gaussLegendreNode n`. -/
theorem eq_gaussLegendreNode_of_strictMono_roots {n : ℕ} {ξ : Fin n → ℝ}
    (hmono : StrictMono ξ) (hroot : ∀ j, aeval (ξ j) (legendre n) = 0) :
    ξ = gaussLegendreNode n := by
  classical
  have hmem : ∀ j : Fin n, ξ j ∈ (jacobiPoly ℝ 0 0 n).roots.toFinset := fun j ↦ by
    rw [Multiset.mem_toFinset, mem_roots (jacobiPoly_ne_zero_of_gt_neg_one (by norm_num) 0 n),
      IsRoot.def, ← aeval_legendre_eq_eval_jacobiPoly]
    exact hroot j
  have hmem_gl :
      ∀ j : Fin n, gaussLegendreNode n j ∈ (jacobiPoly ℝ 0 0 n).roots.toFinset := fun j ↦ by
    rw [Multiset.mem_toFinset]
    exact jacobiZero_mem_roots (by norm_num) (by norm_num) n j
  have hcard : (jacobiPoly ℝ 0 0 n).roots.toFinset.card = n :=
    card_roots_toFinset_jacobiPoly (by norm_num) (by norm_num) n
  rw [Finset.orderEmbOfFin_unique hcard hmem hmono,
    Finset.orderEmbOfFin_unique hcard hmem_gl (strictMono_gaussLegendreNode n)]

/-- The `j`-th Gauss–Legendre quadrature weight on `[-1, 1]` (`j : Fin n`), defined as
`gaussJacobiWeight 0 0 n j`. -/
@[expose] def gaussLegendreWeight (n : ℕ) (j : Fin n) : ℝ :=
  gaussJacobiWeight 0 0 n j

/-- Definitional characterization of `PaperLib.Polynomial.gaussLegendreWeight`. -/
theorem gaussLegendreWeight_def (n : ℕ) (j : Fin n) :
    gaussLegendreWeight n j = gaussJacobiWeight 0 0 n j :=
  rfl

/-- Integral representation of `gaussLegendreWeight n j` via the `j`-th Lagrange basis
polynomial on `gaussLegendreNode n`. -/
theorem gaussLegendreWeight_eq_integral_basis (n : ℕ) (j : Fin n) :
    gaussLegendreWeight n j =
      ∫ x in (-1 : ℝ)..1, (Lagrange.basis Finset.univ (gaussLegendreNode n) j).eval x := by
  have hnode : gaussLegendreNode n = jacobiZero 0 0 n := rfl
  rw [hnode, gaussLegendreWeight_def, gaussJacobiWeight_def]
  simp [jacobiWeight_def]

/-- Squared Lagrange basis representation of `gaussLegendreWeight n j`. -/
theorem gaussLegendreWeight_eq_integral_basis_sq (n : ℕ) (j : Fin n) :
    gaussLegendreWeight n j =
      ∫ x in (-1 : ℝ)..1, (Lagrange.basis Finset.univ (gaussLegendreNode n) j).eval x ^ 2 := by
  have hnode : gaussLegendreNode n = jacobiZero 0 0 n := rfl
  rw [hnode, gaussLegendreWeight_def,
    gaussJacobiWeight_eq_integral_basis_sq (α := 0) (β := 0) (by norm_num) (by norm_num) n j]
  simp [jacobiWeight_def]

/-- Strict positivity of every standard Gauss–Legendre quadrature weight. -/
theorem gaussLegendreWeight_pos (n : ℕ) (j : Fin n) : 0 < gaussLegendreWeight n j :=
  gaussJacobiWeight_pos (by norm_num) (by norm_num) n j

/-- For `0 < n`, the standard Gauss–Legendre quadrature weights on `[-1, 1]` sum to `2`. -/
theorem sum_gaussLegendreWeight {n : ℕ} (hn : 0 < n) :
    ∑ j : Fin n, gaussLegendreWeight n j = 2 := by
  simpa [gaussLegendreWeight_def, jacobiNormSq_zero_zero] using
    sum_gaussJacobiWeight (α := 0) (β := 0) (by norm_num) (by norm_num) hn

/-- **Gauss–Legendre quadrature exactness on `[-1, 1]`**: for every `p : ℝ[X]` of degree
strictly less than `2 * n`, `∫ x in (-1)..1, p.eval x = ∑ j, w_j * p.eval x_j`. -/
theorem integral_poly_eq_sum_gaussLegendreWeight (n : ℕ) {p : ℝ[X]}
    (hp : p.degree < (2 * n : ℕ)) :
    ∫ x in (-1 : ℝ)..1, p.eval x =
      ∑ j : Fin n, gaussLegendreWeight n j * p.eval (gaussLegendreNode n j) := by
  have hnode : gaussLegendreNode n = jacobiZero 0 0 n := rfl
  rw [hnode]
  simpa [jacobiWeight_def, gaussLegendreWeight_def] using
    integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight (α := 0) (β := 0)
      (by norm_num) (by norm_num) n hp

/-- Convenience corollary of `integral_poly_eq_sum_gaussLegendreWeight` phrased via
`Polynomial.natDegree`. -/
theorem integral_poly_eq_sum_gaussLegendreWeight_of_natDegree_lt {n : ℕ} {p : ℝ[X]}
    (hp : p.natDegree < 2 * n) :
    ∫ x in (-1 : ℝ)..1, p.eval x =
      ∑ j : Fin n, gaussLegendreWeight n j * p.eval (gaussLegendreNode n j) :=
  integral_poly_eq_sum_gaussLegendreWeight n
    (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hp))

/-- Symmetry of the standard Gauss–Legendre weights: `w_{n - 1 - j} = w_j`. -/
theorem gaussLegendreWeight_rev (n : ℕ) (j : Fin n) :
    gaussLegendreWeight n j.rev = gaussLegendreWeight n j := by
  let L : ℝ[X] := Lagrange.basis Finset.univ (gaussLegendreNode n) j
  let Lrev : ℝ[X] := L.comp (-X)
  have hdeg : Lrev.natDegree < 2 * n := by
    have hn : 0 < n := Fin.pos j
    have hL : L.natDegree ≤ n - 1 := by
      have hd := Lagrange.natDegree_basis (injective_gaussLegendreNode n).injOn (mem_univ j)
      simp only [card_univ, Fintype.card_fin] at hd
      change L.natDegree = n - 1 at hd
      exact hd.le
    have hLrev : Lrev.natDegree ≤ n - 1 :=
      (natDegree_comp_le.trans (by simp)).trans hL
    omega
  have heval : ∀ i : Fin n,
      Lrev.eval (gaussLegendreNode n i) = if i = j.rev then (1 : ℝ) else 0 := fun i ↦ by
    simp only [Lrev, eval_comp, eval_neg, eval_X, gaussLegendreNode_rev n i, neg_neg]
    by_cases hij : i = j.rev
    · subst hij
      simpa using Lagrange.eval_basis_self (injective_gaussLegendreNode n).injOn (mem_univ j)
    · have hij' : j ≠ i.rev := fun h ↦ hij (by rw [h, Fin.rev_rev])
      simpa [hij] using
        Lagrange.eval_basis_of_ne (v := gaussLegendreNode n) hij' (mem_univ i.rev)
  have hquad := integral_poly_eq_sum_gaussLegendreWeight_of_natDegree_lt hdeg
  have hsum : ∑ i : Fin n, gaussLegendreWeight n i * Lrev.eval (gaussLegendreNode n i) =
      gaussLegendreWeight n j.rev := by
    rw [Finset.sum_eq_single j.rev]
    · simp [heval j.rev]
    · intro i _ hi
      simp [heval i, hi]
    · simp
  have hint : ∫ x in (-1 : ℝ)..1, Lrev.eval x = ∫ x in (-1 : ℝ)..1, L.eval x := by
    simp_rw [Lrev, eval_comp, eval_neg, eval_X]
    simpa using intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) (fun x ↦ L.eval x)
  calc gaussLegendreWeight n j.rev
      = ∑ i : Fin n, gaussLegendreWeight n i * Lrev.eval (gaussLegendreNode n i) := hsum.symm
    _ = ∫ x in (-1 : ℝ)..1, Lrev.eval x := hquad.symm
    _ = ∫ x in (-1 : ℝ)..1, L.eval x := hint
    _ = gaussLegendreWeight n j := (gaussLegendreWeight_eq_integral_basis n j).symm

/-- Discrete orthogonality of classical Legendre polynomials on the `n`-point Gauss–Legendre rule
for all `m, k < n`. -/
theorem sum_gaussLegendreWeight_mul_legendre_mul {n m k : ℕ} (hm : m < n) (hk : k < n) :
    ∑ j : Fin n, gaussLegendreWeight n j *
        aeval (gaussLegendreNode n j) (legendre m) *
        aeval (gaussLegendreNode n j) (legendre k) =
      if m = k then 2 / (2 * (m : ℝ) + 1) else 0 := by
  simp_rw [aeval_legendre_eq_eval_jacobiPoly, gaussLegendreWeight_def, gaussLegendreNode_def]
  rw [sum_gaussJacobiWeight_mul_jacobiPoly_mul (α := 0) (β := 0)
    (by norm_num) (by norm_num) hm hk, jacobiNormSq_zero_zero]

end StandardGaussLegendre

/-! ### 2. Affine Rescaled Nodes, Probability Weights, and `uniformMeasure` Quadrature -/

section AffineProbabilityQuadrature

/-- The `j`-th Gauss–Legendre node on `(a, b)`, obtained by rescaling `gaussLegendreNode n j`
from `[-1, 1]` via `x ↦ (a + b) / 2 + ((b - a) / 2) * x`. -/
@[expose] def gaussLegendreProbNode (a b : ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  (a + b) / 2 + (b - a) / 2 * gaussLegendreNode n j

/-- Definitional characterization of `PaperLib.Polynomial.gaussLegendreProbNode`. -/
theorem gaussLegendreProbNode_def (a b : ℝ) (n : ℕ) (j : Fin n) :
    gaussLegendreProbNode a b n j = (a + b) / 2 + (b - a) / 2 * gaussLegendreNode n j :=
  rfl

/-- On `[-1, 1]`, `gaussLegendreProbNode (-1) 1 n j` equals `gaussLegendreNode n j`. -/
theorem gaussLegendreProbNode_neg_one_one (n : ℕ) (j : Fin n) :
    gaussLegendreProbNode (-1) 1 n j = gaussLegendreNode n j := by
  simp [gaussLegendreProbNode_def]

/-- On `[0, 1]`, `gaussLegendreProbNode 0 1 n j` equals `(1 + gaussLegendreNode n j) / 2`. -/
theorem gaussLegendreProbNode_zero_one (n : ℕ) (j : Fin n) :
    gaussLegendreProbNode 0 1 n j = (1 + gaussLegendreNode n j) / 2 := by
  simp [gaussLegendreProbNode_def]
  ring

/-- On a symmetric interval `[-Δ, Δ]`, `gaussLegendreProbNode (-Δ) Δ n j = Δ * x_j`. -/
@[simp]
theorem gaussLegendreProbNode_neg_pos (Δ : ℝ) (n : ℕ) (j : Fin n) :
    gaussLegendreProbNode (-Δ) Δ n j = Δ * gaussLegendreNode n j := by
  simp [gaussLegendreProbNode_def]

/-- For `a < b`, the rescaled Gauss–Legendre nodes `gaussLegendreProbNode a b n` are strictly
increasing. -/
theorem strictMono_gaussLegendreProbNode {a b : ℝ} (hab : a < b) (n : ℕ) :
    StrictMono (gaussLegendreProbNode a b n) := fun i j hij ↦ by
  have hba : 0 < (b - a) / 2 := by linarith
  simpa [gaussLegendreProbNode_def] using
    mul_lt_mul_of_pos_left (strictMono_gaussLegendreNode n hij) hba

/-- For `a < b`, the rescaled Gauss–Legendre nodes `gaussLegendreProbNode a b n` are pairwise
distinct. -/
theorem injective_gaussLegendreProbNode {a b : ℝ} (hab : a < b) (n : ℕ) :
    Function.Injective (gaussLegendreProbNode a b n) :=
  (strictMono_gaussLegendreProbNode hab n).injective

/-- For `a < b`, every rescaled Gauss–Legendre node lies in `(a, b)`. -/
theorem gaussLegendreProbNode_mem_Ioo {a b : ℝ} (hab : a < b) (n : ℕ) (j : Fin n) :
    gaussLegendreProbNode a b n j ∈ Set.Ioo a b := by
  have hx := gaussLegendreNode_mem_Ioo n j
  have hba : 0 < (b - a) / 2 := by linarith
  rw [gaussLegendreProbNode_def]
  refine ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩

/-- For `a ≤ b`, every rescaled Gauss–Legendre node lies in `[a, b]`. -/
theorem gaussLegendreProbNode_mem_Icc {a b : ℝ} (hab : a ≤ b) (n : ℕ) (j : Fin n) :
    gaussLegendreProbNode a b n j ∈ Set.Icc a b := by
  have hx := gaussLegendreNode_mem_Icc n j
  have hba : 0 ≤ (b - a) / 2 := by linarith
  rw [gaussLegendreProbNode_def]
  refine ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩

/-- Midpoint reflection symmetry of the rescaled Gauss–Legendre nodes on `[a, b]`. -/
theorem gaussLegendreProbNode_symm (a b : ℝ) (n : ℕ) (j : Fin n) :
    gaussLegendreProbNode a b n j + gaussLegendreProbNode a b n j.rev = a + b := by
  simp only [gaussLegendreProbNode_def]
  rw [gaussLegendreNode_rev n j.rev, Fin.rev_rev]
  ring

/-- The `j`-th probability-normalized Gauss–Legendre quadrature weight,
`gaussLegendreProbWeight n j = (1 / 2) * gaussLegendreWeight n j`. -/
@[expose] def gaussLegendreProbWeight (n : ℕ) (j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * gaussLegendreWeight n j

/-- Definitional characterization of `PaperLib.Polynomial.gaussLegendreProbWeight`. -/
theorem gaussLegendreProbWeight_def (n : ℕ) (j : Fin n) :
    gaussLegendreProbWeight n j = (1 / 2 : ℝ) * gaussLegendreWeight n j :=
  rfl

/-- Strict positivity of every probability-normalized Gauss–Legendre weight. -/
theorem gaussLegendreProbWeight_pos (n : ℕ) (j : Fin n) : 0 < gaussLegendreProbWeight n j :=
  mul_pos (by norm_num) (gaussLegendreWeight_pos n j)

/-- Nonnegativity of every probability-normalized Gauss–Legendre weight. -/
theorem gaussLegendreProbWeight_nonneg (n : ℕ) (j : Fin n) : 0 ≤ gaussLegendreProbWeight n j :=
  (gaussLegendreProbWeight_pos n j).le

/-- For `0 < n`, the probability-normalized Gauss–Legendre weights sum to `1`. -/
theorem sum_gaussLegendreProbWeight {n : ℕ} (hn : 0 < n) :
    ∑ j : Fin n, gaussLegendreProbWeight n j = 1 := by
  simp_rw [gaussLegendreProbWeight_def, ← Finset.mul_sum, sum_gaussLegendreWeight hn]
  norm_num

/-- Symmetry of the probability-normalized Gauss–Legendre weights: `w_{n - 1 - j} = w_j`. -/
theorem gaussLegendreProbWeight_rev (n : ℕ) (j : Fin n) :
    gaussLegendreProbWeight n j.rev = gaussLegendreProbWeight n j := by
  simp only [gaussLegendreProbWeight_def, gaussLegendreWeight_rev]

private lemma affine_poly_degree_lt {a b : ℝ} (hab : a < b) {d : ℕ} {p : ℝ[X]}
    (hp : p.degree < (d : ℕ)) :
    (p.comp (C ((a + b) / 2) + C ((b - a) / 2) * X)).degree < (d : ℕ) := by
  by_cases hp0 : p = 0
  · simp [hp0]
  · have hlin_deg : (C ((a + b) / 2) + C ((b - a) / 2) * X).natDegree = 1 := by
      have hne : (b - a) / 2 ≠ 0 := by linarith
      rw [add_comm, natDegree_add_C, natDegree_C_mul_X _ hne]
    have hcomp_le : (p.comp (C ((a + b) / 2) + C ((b - a) / 2) * X)).natDegree ≤ p.natDegree :=
      (natDegree_comp_le (p := p) (q := C ((a + b) / 2) + C ((b - a) / 2) * X)).trans
        (by rw [hlin_deg, mul_one])
    have hp_nat : p.natDegree < d := (natDegree_lt_iff_degree_lt hp0).mpr hp
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hcomp_le.trans_lt hp_nat)

/-- **Gauss–Legendre quadrature exactness for `uniformMeasure a b`**: for `a < b` and every
polynomial `p : ℝ[X]` of degree strictly less than `2 * n`,
`∫ x, p.eval x ∂(uniformMeasure a b) = ∑ j, w_j * p.eval (x_j)`. -/
theorem integral_uniformMeasure_poly_eq_sum_gaussLegendre {a b : ℝ} (hab : a < b) (n : ℕ)
    {p : ℝ[X]} (hp : p.degree < (2 * n : ℕ)) :
    ∫ x, p.eval x ∂(uniformMeasure a b) =
      ∑ j : Fin n, gaussLegendreProbWeight n j * p.eval (gaussLegendreProbNode a b n j) := by
  let q : ℝ[X] := p.comp (C ((a + b) / 2) + C ((b - a) / 2) * X)
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hc : (b - a) / 2 ≠ 0 := by linarith
  have hsub := intervalIntegral.smul_integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
    (f := fun x ↦ p.eval x) ((b - a) / 2) ((a + b) / 2)
  rw [smul_eq_mul, show (b - a) / 2 * (-1 : ℝ) + (a + b) / 2 = a by ring,
    show (b - a) / 2 * (1 : ℝ) + (a + b) / 2 = b by ring] at hsub
  have hq_ev : ∀ u : ℝ, q.eval u = p.eval ((b - a) / 2 * u + (a + b) / 2) := fun u ↦ by
    simp only [q, eval_comp, eval_add, eval_mul, eval_C, eval_X]
    ring_nf
  have hint_eq :
      (b - a)⁻¹ * ∫ x in a..b, p.eval x = (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, q.eval u := by
    simp_rw [hq_ev]
    rw [← hsub]
    field_simp [hba, hc]
  rw [integral_uniformMeasure hab.le, smul_eq_mul, hint_eq,
    integral_poly_eq_sum_gaussLegendreWeight n (affine_poly_degree_lt hab hp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, gaussLegendreProbWeight_def,
    gaussLegendreProbNode_def]
  ring

/-- Convenience corollary of `integral_uniformMeasure_poly_eq_sum_gaussLegendre` phrased via
`Polynomial.natDegree`. -/
theorem integral_uniformMeasure_poly_eq_sum_gaussLegendre_of_natDegree_lt {a b : ℝ} (hab : a < b)
    {n : ℕ} {p : ℝ[X]} (hp : p.natDegree < 2 * n) :
    ∫ x, p.eval x ∂(uniformMeasure a b) =
      ∑ j : Fin n, gaussLegendreProbWeight n j * p.eval (gaussLegendreProbNode a b n j) :=
  integral_uniformMeasure_poly_eq_sum_gaussLegendre hab n
    (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hp))

/-- **Gauss–Legendre quadrature exactness on `[a, b]`**: for `a ≤ b` and every polynomial `p`
of degree strictly less than `2 * n`,
`∫ x in a..b, p.eval x = (b - a) * ∑ j, w_j * p.eval (x_j)`. -/
theorem integral_Icc_eq_sum_gaussLegendre {a b : ℝ} (hab : a ≤ b) (n : ℕ) {p : ℝ[X]}
    (hp : p.degree < (2 * n : ℕ)) :
    ∫ x in a..b, p.eval x =
      (b - a) *
        ∑ j : Fin n, gaussLegendreProbWeight n j * p.eval (gaussLegendreProbNode a b n j) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hquad := integral_uniformMeasure_poly_eq_sum_gaussLegendre hlt n hp
    rw [integral_uniformMeasure hab, smul_eq_mul] at hquad
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    calc ∫ x in a..b, p.eval x
        = (b - a) * ((b - a)⁻¹ * ∫ x in a..b, p.eval x) := by field_simp [hba]
      _ = _ := by rw [hquad]

/-- Convenience corollary of `integral_Icc_eq_sum_gaussLegendre` phrased via
`Polynomial.natDegree`. -/
theorem integral_Icc_eq_sum_gaussLegendre_of_natDegree_lt {a b : ℝ} (hab : a ≤ b) {n : ℕ}
    {p : ℝ[X]} (hp : p.natDegree < 2 * n) :
    ∫ x in a..b, p.eval x =
      (b - a) * ∑ j : Fin n, gaussLegendreProbWeight n j * p.eval (gaussLegendreProbNode a b n j) :=
  integral_Icc_eq_sum_gaussLegendre hab n
    (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hp))

/-- **Symmetric-interval Gauss–Legendre quadrature exactness on `[-Δ, Δ]`**: for `0 < Δ` and
every polynomial `p : ℝ[X]` with `p.natDegree < 2 * n`,
`(2 * Δ)⁻¹ * ∫ x in (-Δ)..Δ, p.eval x = ∑ j, gaussLegendreProbWeight n j * p.eval (Δ * x_j)`. -/
theorem integral_Icc_neg_pos_eq_sum_gaussLegendre {Δ : ℝ} (hΔ : 0 < Δ) {n : ℕ} {p : ℝ[X]}
    (hp : p.natDegree < 2 * n) :
    (2 * Δ)⁻¹ * ∫ x in (-Δ)..Δ, p.eval x =
      ∑ j : Fin n, gaussLegendreProbWeight n j * p.eval (Δ * jacobiZero 0 0 n j) := by
  have hquad := integral_uniformMeasure_poly_eq_sum_gaussLegendre_of_natDegree_lt
    (show -Δ < Δ by linarith) hp
  rw [integral_uniformMeasure (show -Δ ≤ Δ by linarith), smul_eq_mul,
    show Δ - -Δ = 2 * Δ by ring] at hquad
  simpa [gaussLegendreProbNode_neg_pos, gaussLegendreNode_def] using hquad

/-- Discrete orthonormality of `probLegendreFun a b` on the `n`-point probability Gauss–Legendre
quadrature rule for `a < b` and `m, k < n`. -/
theorem sum_gaussLegendreProbWeight_mul_probLegendreFun_mul {a b : ℝ} (hab : a < b)
    {n m k : ℕ} (hm : m < n) (hk : k < n) :
    ∑ j : Fin n, gaussLegendreProbWeight n j *
        probLegendreFun a b m (gaussLegendreProbNode a b n j) *
        probLegendreFun a b k (gaussLegendreProbNode a b n j) =
      if m = k then 1 else 0 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have harg : ∀ j : Fin n, (2 * gaussLegendreProbNode a b n j - (a + b)) / (b - a) =
      gaussLegendreNode n j := fun j ↦ by
    rw [gaussLegendreProbNode_def]
    field_simp [hba]
    ring
  have hsum : ∑ j : Fin n, gaussLegendreProbWeight n j *
        probLegendreFun a b m (gaussLegendreProbNode a b n j) *
        probLegendreFun a b k (gaussLegendreProbNode a b n j) =
      ((1 / 2 : ℝ) * Real.sqrt (2 * (m : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1)) *
        ∑ j : Fin n, gaussLegendreWeight n j *
          aeval (gaussLegendreNode n j) (legendre m) *
          aeval (gaussLegendreNode n j) (legendre k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [probLegendreFun_def, harg j, gaussLegendreProbWeight_def]
    ring
  rw [hsum, sum_gaussLegendreWeight_mul_legendre_mul hm hk]
  split_ifs with hmk
  · subst hmk
    have hpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    calc ((1 / 2 : ℝ) * Real.sqrt (2 * (m : ℝ) + 1) * Real.sqrt (2 * (m : ℝ) + 1)) *
          (2 / (2 * (m : ℝ) + 1))
        = (1 / 2 : ℝ) * (Real.sqrt (2 * (m : ℝ) + 1) * Real.sqrt (2 * (m : ℝ) + 1)) *
            (2 / (2 * (m : ℝ) + 1)) := by ring
      _ = (1 / 2 : ℝ) * (2 * (m : ℝ) + 1) * (2 / (2 * (m : ℝ) + 1)) := by
            rw [Real.mul_self_sqrt hpos.le]
      _ = 1 := by field_simp [hpos.ne']
  · simp

end AffineProbabilityQuadrature

/-! ### 3. Direct Bridge to `GaussLegendreLobatto` on `[0, 1]` -/

section UnitIntervalBridge

/-- Algebraic bridge between `Quadrature.shiftedLegendreReal n` on `[0, 1]` and
`PaperLib.Polynomial.legendre n` on `[-1, 1]`: `P̃ₙ(X) = Pₙ(1 - 2X)` in `ℝ[X]`. -/
theorem shiftedLegendreReal_eq_map_legendre_comp (n : ℕ) :
    Quadrature.shiftedLegendreReal n = ((legendre n).map (algebraMap ℚ ℝ)).comp (1 - 2 * X) := by
  have hq := congrArg (_root_.Polynomial.map (algebraMap ℚ ℝ))
    (shiftedLegendre_map_eq_legendre_comp n)
  have hcast : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ :=
    RingHom.ext fun _ ↦ rfl
  rw [_root_.Polynomial.map_map, hcast, ← Quadrature.shiftedLegendreReal_def] at hq
  simpa [_root_.Polynomial.map_comp, _root_.Polynomial.map_sub, _root_.Polynomial.map_mul,
    map_one, map_X, map_ofNat] using hq

/-- Pointwise bridge between `Quadrature.shiftedLegendreReal n` on `[0, 1]` and `legendre n`:
`(shiftedLegendreReal n).eval t = aeval (1 - 2 * t) (legendre n)`. -/
theorem eval_shiftedLegendreReal_eq_aeval_legendre (n : ℕ) (t : ℝ) :
    (Quadrature.shiftedLegendreReal n).eval t = aeval (1 - 2 * t) (legendre n) := by
  rw [shiftedLegendreReal_eq_map_legendre_comp, eval_comp, eval_sub, eval_one, eval_mul,
    eval_ofNat, eval_X, eval_map, ← aeval_def]

/-- Evaluation of `Quadrature.shiftedLegendreReal n` at `(1 + x) / 2`:
`(shiftedLegendreReal n).eval ((1 + x) / 2) = (-1)^n * aeval x (legendre n)`. -/
theorem eval_shiftedLegendreReal_one_add_div_two (n : ℕ) (x : ℝ) :
    (Quadrature.shiftedLegendreReal n).eval ((1 + x) / 2) =
      (-1 : ℝ) ^ n * aeval x (legendre n) := by
  rw [eval_shiftedLegendreReal_eq_aeval_legendre,
    show 1 - 2 * ((1 + x) / 2) = -x by ring, aeval_neg_legendre]

/-- Exact node identification between `Quadrature.gaussLegendreUnitNodes M` on `[0, 1]` and
`gaussLegendreProbNode 0 1 (M + 1)` (the `(M + 1)`-point rescaled Jacobi zeros). -/
theorem gaussLegendreUnitNodes_eq_gaussLegendreProbNode (M : ℕ) (j : Fin (M + 1)) :
    Quadrature.gaussLegendreUnitNodes M j = gaussLegendreProbNode 0 1 (M + 1) j := by
  have hEq : gaussLegendreProbNode 0 1 (M + 1) = Quadrature.gaussLegendreUnitNodes M := by
    refine Quadrature.eq_gaussLegendreUnitNodes_of_strictMono_roots
      (strictMono_gaussLegendreProbNode zero_lt_one (M + 1)) fun i ↦ ?_
    rw [gaussLegendreProbNode_zero_one, eval_shiftedLegendreReal_one_add_div_two,
      aeval_legendre_gaussLegendreNode, mul_zero]
  exact (congrFun hEq j).symm

/-- Direct formula expressing `Quadrature.gaussLegendreUnitNodes M j` in terms of
`jacobiZero 0 0 (M + 1) j`. -/
theorem gaussLegendreUnitNodes_eq_one_add_jacobiZero_div_two (M : ℕ) (j : Fin (M + 1)) :
    Quadrature.gaussLegendreUnitNodes M j = (1 + jacobiZero 0 0 (M + 1) j) / 2 := by
  rw [gaussLegendreUnitNodes_eq_gaussLegendreProbNode, gaussLegendreProbNode_zero_one,
    gaussLegendreNode_def]

/-- Exact weight identification between `(Quadrature.gaussLegendreUnitRule M).weights j` and
`gaussLegendreProbWeight (M + 1) j`. -/
theorem gaussLegendreUnitRule_weights_eq_gaussLegendreProbWeight (M : ℕ) (j : Fin (M + 1)) :
    (Quadrature.gaussLegendreUnitRule M).weights j = gaussLegendreProbWeight (M + 1) j := by
  let L : ℝ[X] := Lagrange.basis Finset.univ (Quadrature.gaussLegendreUnitNodes M) j
  have hinj : Set.InjOn (Quadrature.gaussLegendreUnitNodes M)
      (Finset.univ : Finset (Fin (M + 1))) :=
    (Quadrature.injective_gaussLegendreUnitNodes M).injOn
  have hdeg : L.natDegree < 2 * (M + 1) := by
    have hd := Lagrange.natDegree_basis hinj (mem_univ j)
    simp only [card_univ, Fintype.card_fin, add_tsub_cancel_right] at hd
    change L.natDegree = M at hd
    omega
  rw [Quadrature.gaussLegendreUnitRule_weights,
    integral_Icc_eq_sum_gaussLegendre_of_natDegree_lt zero_le_one hdeg, sub_zero, one_mul,
    Finset.sum_eq_single j]
  · rw [← gaussLegendreUnitNodes_eq_gaussLegendreProbNode,
      Lagrange.eval_basis_self hinj (mem_univ j), mul_one]
  · intro i _ hi
    rw [← gaussLegendreUnitNodes_eq_gaussLegendreProbNode,
      Lagrange.eval_basis_of_ne (v := Quadrature.gaussLegendreUnitNodes M) hi.symm (mem_univ i),
      mul_zero]
  · simp

/-- Direct formula expressing `(Quadrature.gaussLegendreUnitRule M).weights j` as
`(1 / 2) * gaussJacobiWeight 0 0 (M + 1) j`. -/
theorem gaussLegendreUnitRule_weights_eq_half_gaussJacobiWeight (M : ℕ) (j : Fin (M + 1)) :
    (Quadrature.gaussLegendreUnitRule M).weights j =
      (1 / 2 : ℝ) * gaussJacobiWeight 0 0 (M + 1) j := by
  rw [gaussLegendreUnitRule_weights_eq_gaussLegendreProbWeight, gaussLegendreProbWeight_def,
    gaussLegendreWeight_def]

/-- Evaluation of `Quadrature.gaussLegendreUnitRule M` on any vector-valued integrand matches the
`[0, 1]` probability-weighted Gauss–Legendre sum. -/
theorem gaussLegendreUnitRule_eval_eq_sum_gaussLegendreProbWeight
    {E : Type*} [AddCommMonoid E] [Module ℝ E] (M : ℕ) (f : ℝ → E) :
    (Quadrature.gaussLegendreUnitRule M).eval f =
      ∑ j : Fin (M + 1),
        gaussLegendreProbWeight (M + 1) j • f (gaussLegendreProbNode 0 1 (M + 1) j) := by
  rw [Quadrature.UnitRule.eval_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Quadrature.gaussLegendreUnitRule_nodes,
    gaussLegendreUnitRule_weights_eq_gaussLegendreProbWeight,
    gaussLegendreUnitNodes_eq_gaussLegendreProbNode]

/-- Affine interval evaluation `(Quadrature.gaussLegendreUnitRule M).evalInterval a (b - a) f`
matches the rescaled Gauss–Legendre sum on `[a, b]`. -/
theorem gaussLegendreUnitRule_evalInterval_eq_sum_gaussLegendreProbWeight
    {E : Type*} [AddCommMonoid E] [Module ℝ E] (M : ℕ) (a b : ℝ) (f : ℝ → E) :
    (Quadrature.gaussLegendreUnitRule M).evalInterval a (b - a) f =
      (b - a) • ∑ j : Fin (M + 1),
        gaussLegendreProbWeight (M + 1) j • f (gaussLegendreProbNode a b (M + 1) j) := by
  rw [Quadrature.UnitRule.evalInterval_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Quadrature.gaussLegendreUnitRule_nodes,
    gaussLegendreUnitRule_weights_eq_gaussLegendreProbWeight,
    gaussLegendreUnitNodes_eq_gaussLegendreProbNode, gaussLegendreProbNode_zero_one,
    gaussLegendreProbNode_def]
  congr 2
  ring

end UnitIntervalBridge

/-! ### 4. Continuous & Smooth Error Bounds and Pólya–Steklov Convergence -/

section ConvergenceAndErrorBounds

private lemma integrable_of_continuousOn_uniformMeasure {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    Integrable f (uniformMeasure a b) :=
  integrable_uniformMeasure (hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)

/-- **Continuous Gauss–Legendre quadrature error bound (Pólya–Steklov bound)** on `[a, b]`:
if `a < b`, `0 < n`, `f` is continuous on `[a, b]`, and `p` is a polynomial of degree `< 2 * n`
satisfying `|f(x) - p(x)| ≤ ε` on `[a, b]`, then the `n`-point probability Gauss–Legendre error
with respect to `uniformMeasure a b` is at most `2 * ε`. -/
theorem abs_integral_uniformMeasure_sub_sum_gaussLegendre_le {a b : ℝ} (hab : a < b)
    {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    {p : ℝ[X]} (hp : p.degree < (2 * n : ℕ)) {ε : ℝ}
    (hε : ∀ x ∈ Set.Icc a b, |f x - p.eval x| ≤ ε) :
    |∫ x, f x ∂(uniformMeasure a b) -
        ∑ j : Fin n, gaussLegendreProbWeight n j * f (gaussLegendreProbNode a b n j)| ≤
      2 * ε := by
  have _ : IsProbabilityMeasure (uniformMeasure a b) := isProbabilityMeasure_uniformMeasure hab
  have hf_int : Integrable f (uniformMeasure a b) :=
    integrable_of_continuousOn_uniformMeasure hf
  have hp_int : Integrable (fun x ↦ p.eval x) (uniformMeasure a b) :=
    integrable_of_continuousOn_uniformMeasure p.continuous.continuousOn
  have hsplit :
      ∫ x, f x ∂(uniformMeasure a b) -
          ∑ j : Fin n, gaussLegendreProbWeight n j * f (gaussLegendreProbNode a b n j) =
        (∫ x, (f x - p.eval x) ∂(uniformMeasure a b)) -
          ∑ j : Fin n, gaussLegendreProbWeight n j *
            (f (gaussLegendreProbNode a b n j) - p.eval (gaussLegendreProbNode a b n j)) := by
    rw [integral_sub hf_int hp_int, integral_uniformMeasure_poly_eq_sum_gaussLegendre hab n hp]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  have hint_le : |∫ x, (f x - p.eval x) ∂(uniformMeasure a b)| ≤ ε := by
    have hnorm : ‖∫ x, (f x - p.eval x) ∂(uniformMeasure a b)‖ ≤
        ∫ x, ‖f x - p.eval x‖ ∂(uniformMeasure a b) :=
      norm_integral_le_integral_norm _
    have hmono : ∫ x, ‖f x - p.eval x‖ ∂(uniformMeasure a b) ≤
        ∫ _, ε ∂(uniformMeasure a b) := by
      refine integral_mono_ae (hf_int.sub hp_int).norm (integrable_const ε) ?_
      exact ae_mem_Ioc_uniformMeasure.mono fun x hx ↦ by
        simpa [Real.norm_eq_abs] using hε x (Set.Ioc_subset_Icc_self hx)
    have hconst : ∫ _, ε ∂(uniformMeasure a b) = ε := by simp
    rw [← Real.norm_eq_abs]
    exact hnorm.trans (hmono.trans_eq hconst)
  have hsum_le :
      |∑ j : Fin n, gaussLegendreProbWeight n j *
          (f (gaussLegendreProbNode a b n j) - p.eval (gaussLegendreProbNode a b n j))| ≤ ε := by
    calc |∑ j : Fin n, gaussLegendreProbWeight n j *
            (f (gaussLegendreProbNode a b n j) - p.eval (gaussLegendreProbNode a b n j))|
        ≤ ∑ j : Fin n, |gaussLegendreProbWeight n j *
            (f (gaussLegendreProbNode a b n j) - p.eval (gaussLegendreProbNode a b n j))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, gaussLegendreProbWeight n j *
            |f (gaussLegendreProbNode a b n j) - p.eval (gaussLegendreProbNode a b n j)| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (gaussLegendreProbWeight_nonneg n j)]
      _ ≤ ∑ j : Fin n, gaussLegendreProbWeight n j * ε := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (hε _ (gaussLegendreProbNode_mem_Icc hab.le n j))
            (gaussLegendreProbWeight_nonneg n j)
      _ = ε := by
          rw [← Finset.sum_mul, sum_gaussLegendreProbWeight hn, one_mul]
  rw [hsplit]
  exact (abs_sub _ _).trans (by linarith)

/-- Convenience corollary of `abs_integral_uniformMeasure_sub_sum_gaussLegendre_le` phrased via
`Polynomial.natDegree` (automatically yielding `0 < n`). -/
theorem abs_integral_uniformMeasure_sub_sum_gaussLegendre_le_of_natDegree_lt {a b : ℝ}
    (hab : a < b) {n : ℕ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    {p : ℝ[X]} (hp : p.natDegree < 2 * n) {ε : ℝ}
    (hε : ∀ x ∈ Set.Icc a b, |f x - p.eval x| ≤ ε) :
    |∫ x, f x ∂(uniformMeasure a b) -
        ∑ j : Fin n, gaussLegendreProbWeight n j * f (gaussLegendreProbNode a b n j)| ≤
      2 * ε :=
  abs_integral_uniformMeasure_sub_sum_gaussLegendre_le hab (by omega) hf
    (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hp)) hε

/-- Continuous Gauss–Legendre error bound for unnormalized integrals over `[a, b]` (`a < b`). -/
theorem abs_integral_Icc_sub_sum_gaussLegendre_le {a b : ℝ} (hab : a < b)
    {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    {p : ℝ[X]} (hp : p.degree < (2 * n : ℕ)) {ε : ℝ}
    (hε : ∀ x ∈ Set.Icc a b, |f x - p.eval x| ≤ ε) :
    |(∫ x in a..b, f x) -
        (b - a) * ∑ j : Fin n, gaussLegendreProbWeight n j * f (gaussLegendreProbNode a b n j)| ≤
      2 * (b - a) * ε := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hu := abs_integral_uniformMeasure_sub_sum_gaussLegendre_le hab hn hf hp hε
  rw [integral_uniformMeasure hab.le, smul_eq_mul] at hu
  have hfac : (∫ x in a..b, f x) -
        (b - a) * ∑ j : Fin n, gaussLegendreProbWeight n j * f (gaussLegendreProbNode a b n j) =
      (b - a) * ((b - a)⁻¹ * (∫ x in a..b, f x) -
        ∑ j : Fin n, gaussLegendreProbWeight n j * f (gaussLegendreProbNode a b n j)) := by
    field_simp [hba.ne']
  rw [hfac, abs_mul, abs_of_pos hba]
  calc (b - a) * |(b - a)⁻¹ * (∫ x in a..b, f x) -
          ∑ j : Fin n, gaussLegendreProbWeight n j * f (gaussLegendreProbNode a b n j)|
      ≤ (b - a) * (2 * ε) := mul_le_mul_of_nonneg_left hu hba.le
    _ = 2 * (b - a) * ε := by ring

/-- Symmetric-interval `[ -Δ, Δ ]` version of `abs_integral_uniformMeasure_sub_sum_gaussLegendre_le`
for `0 < Δ`. -/
theorem abs_integral_Icc_neg_pos_sub_sum_gaussLegendre_le {Δ : ℝ} (hΔ : 0 < Δ)
    {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-Δ) Δ))
    {p : ℝ[X]} (hp : p.degree < (2 * n : ℕ)) {ε : ℝ}
    (hε : ∀ x ∈ Set.Icc (-Δ) Δ, |f x - p.eval x| ≤ ε) :
    |(2 * Δ)⁻¹ * (∫ x in (-Δ)..Δ, f x) -
        ∑ j : Fin n, gaussLegendreProbWeight n j * f (Δ * jacobiZero 0 0 n j)| ≤
      2 * ε := by
  have hu := abs_integral_uniformMeasure_sub_sum_gaussLegendre_le (show -Δ < Δ by linarith)
    hn hf hp hε
  rw [integral_uniformMeasure (show -Δ ≤ Δ by linarith), smul_eq_mul,
    show Δ - -Δ = 2 * Δ by ring] at hu
  simpa [gaussLegendreProbNode_neg_pos, gaussLegendreNode_def] using hu

/-- **Pólya–Steklov convergence theorem** for `uniformMeasure a b`: for every `a < b` and every
function `f` continuous on `[a, b]`, the `n`-point probability Gauss–Legendre quadrature sums
converge to `∫ x, f x ∂(uniformMeasure a b)` as `n → ∞`. -/
theorem tendsto_sum_gaussLegendreProbWeight_mul_eq_integral_uniformMeasure {a b : ℝ}
    (hab : a < b) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∑ j : Fin n, gaussLegendreProbWeight n j * f (gaussLegendreProbNode a b n j))
      Filter.atTop (nhds (∫ x, f x ∂(uniformMeasure a b))) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨p, hp_near⟩ := exists_polynomial_near_of_continuousOn a b f hf (δ / 3) (by positivity)
  refine ⟨p.natDegree + 1, fun n hn ↦ ?_⟩
  have hn0 : 0 < n := by omega
  have hp_deg : p.natDegree < 2 * n := by omega
  have hbound := abs_integral_uniformMeasure_sub_sum_gaussLegendre_le_of_natDegree_lt hab hf hp_deg
    (fun x hx ↦ by
      rw [abs_sub_comm]
      exact (hp_near x hx).le)
  rw [Real.dist_eq, abs_sub_comm]
  linarith

/-- **Pólya–Steklov convergence theorem** for unnormalized interval integrals on `[a, b]`
(`a ≤ b`). -/
theorem tendsto_interval_sum_gaussLegendreProbWeight_mul_eq_integral {a b : ℝ}
    (hab : a ≤ b) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (b - a) * ∑ j : Fin n, gaussLegendreProbWeight n j * f (gaussLegendreProbNode a b n j))
      Filter.atTop (nhds (∫ x in a..b, f x)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have ht := tendsto_sum_gaussLegendreProbWeight_mul_eq_integral_uniformMeasure hlt hf
    have hmul := ht.const_mul (b - a)
    have hint : (b - a) * ∫ x, f x ∂(uniformMeasure a b) = ∫ x in a..b, f x := by
      rw [integral_uniformMeasure hab, smul_eq_mul,
        mul_inv_cancel_left₀ (sub_ne_zero.mpr hlt.ne')]
    rwa [hint] at hmul

/-- **High-order `C^{2n}` Banach-space Gauss–Legendre quadrature error bound**: for `a < b`,
`0 < n`, and `f : ℝ → E` of class `C^{2n}` on `[a, b]` with `‖f^{(2n)}‖ ≤ B`, the `n`-point
Gauss–Legendre error on `[a, b]` is at most `2 * B / (2n)! * (b - a) ^ (2n + 1)`. -/
theorem norm_integral_sub_sum_gaussLegendreProbWeight_le_of_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b B : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n) {f : ℝ → E}
    (hf : ContDiffOn ℝ (2 * n) f (Set.Icc a b))
    (hB : ∀ s ∈ Set.Icc a b, ‖iteratedDerivWithin (2 * n) f (Set.Icc a b) s‖ ≤ B) :
    ‖(∫ t in a..b, f t) -
        (b - a) • ∑ j : Fin n,
          gaussLegendreProbWeight n j • f (gaussLegendreProbNode a b n j)‖ ≤
      2 * B / ((2 * n).factorial : ℝ) * (b - a) ^ (2 * n + 1) := by
  obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_eq_add_one] at hM
  subst hM
  have h2n_nat : 2 * M + 1 + 1 = 2 * (M + 1) := by ring
  have h2n_pow : 2 * M + 1 + 2 = 2 * (M + 1) + 1 := by ring
  have h2n_cast :
      ((2 * M + 1 : ℕ) : WithTop ℕ∞) + 1 = (2 : WithTop ℕ∞) * ((M + 1 : ℕ) : WithTop ℕ∞) := by
    rw [show (1 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) from rfl,
      show (2 : WithTop ℕ∞) = ((2 : ℕ) : WithTop ℕ∞) from rfl,
      ← Nat.cast_add, ← Nat.cast_mul, h2n_nat]
  have hb : a + (b - a) = b := by ring
  have hf' : ContDiffOn ℝ (((2 * M + 1 : ℕ) : WithTop ℕ∞) + 1) f (Set.Icc a (a + (b - a))) := by
    rw [hb, h2n_cast]
    exact hf
  have hB' : ∀ s ∈ Set.Icc a (a + (b - a)),
      ‖iteratedDerivWithin (2 * M + 1 + 1) f (Set.Icc a (a + (b - a))) s‖ ≤ B := by
    rw [hb, h2n_nat]
    exact hB
  have hQ := Quadrature.UnitRule.norm_integral_sub_evalInterval_le_of_contDiff
    (Q := Quadrature.gaussLegendreUnitRule M)
    (Quadrature.isInUnitInterval_gaussLegendreUnitRule M)
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule M)
    (t₀ := a) (dt := b - a) (B := B) (sub_pos.mpr hab) hf' hB'
  rw [hb, h2n_nat, h2n_pow, Quadrature.weightNorm_gaussLegendreUnitRule,
    gaussLegendreUnitRule_evalInterval_eq_sum_gaussLegendreProbWeight] at hQ
  simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using hQ

/-- **High-order `C^{2n}` probability-measure Gauss–Legendre error bound**: for `a < b`,
`0 < n`, and `f : ℝ → ℝ` of class `C^{2n}` on `[a, b]` with `|f^{(2n)}| ≤ B`,
`|∫ x, f x ∂(uniformMeasure a b) - ∑ j, w_j * f(x_j)| ≤ 2 * B / (2n)! * (b - a) ^ (2n)`. -/
theorem abs_integral_uniformMeasure_sub_sum_gaussLegendre_le_of_contDiff
    {a b B : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (2 * n) f (Set.Icc a b))
    (hB : ∀ s ∈ Set.Icc a b, ‖iteratedDerivWithin (2 * n) f (Set.Icc a b) s‖ ≤ B) :
    |∫ x, f x ∂(uniformMeasure a b) -
        ∑ j : Fin n, gaussLegendreProbWeight n j * f (gaussLegendreProbNode a b n j)| ≤
      2 * B / ((2 * n).factorial : ℝ) * (b - a) ^ (2 * n) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hQ := norm_integral_sub_sum_gaussLegendreProbWeight_le_of_contDiff hab hn hf hB
  rw [Real.norm_eq_abs] at hQ
  have hmul :
      |∫ x, f x ∂(uniformMeasure a b) -
          ∑ j : Fin n, gaussLegendreProbWeight n j * f (gaussLegendreProbNode a b n j)| =
        (b - a)⁻¹ * |(∫ t in a..b, f t) -
          (b - a) • ∑ j : Fin n,
            gaussLegendreProbWeight n j • f (gaussLegendreProbNode a b n j)| := by
    rw [integral_uniformMeasure hab.le]
    simp only [smul_eq_mul]
    have hfac : ((b - a)⁻¹ * (∫ t in a..b, f t)) -
          ∑ j : Fin n, gaussLegendreProbWeight n j * f (gaussLegendreProbNode a b n j) =
        (b - a)⁻¹ * ((∫ t in a..b, f t) -
          (b - a) * ∑ j : Fin n,
            gaussLegendreProbWeight n j * f (gaussLegendreProbNode a b n j)) := by
      field_simp [hba.ne']
    rw [hfac, abs_mul, abs_of_pos (inv_pos.mpr hba)]
  rw [hmul]
  calc (b - a)⁻¹ * |(∫ t in a..b, f t) - (b - a) • ∑ j : Fin n,
          gaussLegendreProbWeight n j • f (gaussLegendreProbNode a b n j)|
      ≤ (b - a)⁻¹ * (2 * B / ((2 * n).factorial : ℝ) * (b - a) ^ (2 * n + 1)) :=
        mul_le_mul_of_nonneg_left hQ (inv_nonneg.mpr hba.le)
    _ = 2 * B / ((2 * n).factorial : ℝ) * (b - a) ^ (2 * n) := by
        rw [pow_succ']
        field_simp [hba.ne']

end ConvergenceAndErrorBounds

/-! ### 5. Explicit Low-Order Formulas and Degree-`2n` Sharpness Witnesses -/

section Witnesses

/-- The unique `1`-point Gauss–Legendre node on `[-1, 1]` is `0`. -/
theorem gaussLegendreNode_one_zero : gaussLegendreNode 1 0 = 0 := by
  have h := jacobiZero_legendre_one
  simpa [gaussLegendreNode_def] using h.1

/-- The unique `1`-point standard Gauss–Legendre weight on `[-1, 1]` is `2`. -/
theorem gaussLegendreWeight_one_zero : gaussLegendreWeight 1 0 = 2 :=
  gaussJacobiWeight_legendre_one

/-- The unique `1`-point probability Gauss–Legendre node on `[a, b]` is `(a + b) / 2`. -/
theorem gaussLegendreProbNode_one_zero (a b : ℝ) :
    gaussLegendreProbNode a b 1 0 = (a + b) / 2 := by
  simp [gaussLegendreProbNode_def, gaussLegendreNode_one_zero]

/-- The unique `1`-point probability Gauss–Legendre weight is `1`. -/
theorem gaussLegendreProbWeight_one_zero : gaussLegendreProbWeight 1 0 = 1 := by
  rw [gaussLegendreProbWeight_def, gaussLegendreWeight_one_zero]
  norm_num

/-- First node of the `2`-point Gauss–Legendre rule on `[-1, 1]`: `-(√3)⁻¹`. -/
theorem gaussLegendreNode_two_zero : gaussLegendreNode 2 0 = -(Real.sqrt 3)⁻¹ := by
  have h := gaussLegendreUnitNodes_eq_gaussLegendreProbNode 1 0
  rw [Quadrature.gaussLegendreUnitNodes_one_zero, gaussLegendreProbNode_zero_one] at h
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  field_simp [hpos.ne'] at h ⊢
  linarith

/-- Second node of the `2`-point Gauss–Legendre rule on `[-1, 1]`: `(√3)⁻¹`. -/
theorem gaussLegendreNode_two_one : gaussLegendreNode 2 1 = (Real.sqrt 3)⁻¹ := by
  have h := gaussLegendreUnitNodes_eq_gaussLegendreProbNode 1 1
  rw [Quadrature.gaussLegendreUnitNodes_one_one, gaussLegendreProbNode_zero_one] at h
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  field_simp [hpos.ne'] at h ⊢
  linarith

/-- First weight of the `2`-point standard Gauss–Legendre rule on `[-1, 1]` is `1`. -/
theorem gaussLegendreWeight_two_zero : gaussLegendreWeight 2 0 = 1 := by
  have h := gaussLegendreUnitRule_weights_eq_gaussLegendreProbWeight 1 0
  rw [Quadrature.gaussLegendreUnitRule_one_weights_zero, gaussLegendreProbWeight_def] at h
  linarith

/-- Second weight of the `2`-point standard Gauss–Legendre rule on `[-1, 1]` is `1`. -/
theorem gaussLegendreWeight_two_one : gaussLegendreWeight 2 1 = 1 := by
  have h := gaussLegendreUnitRule_weights_eq_gaussLegendreProbWeight 1 1
  rw [Quadrature.gaussLegendreUnitRule_one_weights_one, gaussLegendreProbWeight_def] at h
  linarith

/-- First weight of the `2`-point probability Gauss–Legendre rule is `1 / 2`. -/
theorem gaussLegendreProbWeight_two_zero : gaussLegendreProbWeight 2 0 = 1 / 2 := by
  rw [gaussLegendreProbWeight_def, gaussLegendreWeight_two_zero, mul_one]

/-- Second weight of the `2`-point probability Gauss–Legendre rule is `1 / 2`. -/
theorem gaussLegendreProbWeight_two_one : gaussLegendreProbWeight 2 1 = 1 / 2 := by
  rw [gaussLegendreProbWeight_def, gaussLegendreWeight_two_one, mul_one]

/-- Non-vacuity witness for `n = 1`: the midpoint rule integrates `x` against `uniformMeasure a b`
exactly to `(a + b) / 2`. -/
private theorem integral_uniformMeasure_poly_one_witness {a b : ℝ} (hab : a < b) :
    ∫ x, x ∂(uniformMeasure a b) =
      gaussLegendreProbWeight 1 0 * gaussLegendreProbNode a b 1 0 := by
  simpa [Fin.sum_univ_one] using
    integral_uniformMeasure_poly_eq_sum_gaussLegendre_of_natDegree_lt (n := 1) hab
      (p := X) (by simp)

/-- Degree-`2n` failure witness at `n = 1`: `p(x) = x^2` has `∫_{-1}^1 x^2 dx = 2 / 3 ≠ 0`,
whereas the `1`-point Gauss–Legendre sum evaluates `0^2 = 0`. -/
theorem integral_poly_two_ne_sum_gaussLegendreWeight_one :
    ∫ x in (-1 : ℝ)..1, (X ^ 2 : ℝ[X]).eval x ≠
      ∑ j : Fin 1, gaussLegendreWeight 1 j * (X ^ 2 : ℝ[X]).eval (gaussLegendreNode 1 j) := by
  have hlhs : ∫ x in (-1 : ℝ)..1, (X ^ 2 : ℝ[X]).eval x = 2 / 3 := by
    simp only [eval_pow, eval_X, integral_pow]
    norm_num
  have hrhs :
      ∑ j : Fin 1, gaussLegendreWeight 1 j * (X ^ 2 : ℝ[X]).eval (gaussLegendreNode 1 j) = 0 := by
    simp [gaussLegendreNode_one_zero]
  rw [hlhs, hrhs]
  norm_num

/-- Degree-`2n` failure witness at `n = 1` on `[a, b]` (`a < b`): the variance polynomial
`(x - (a + b) / 2)^2` has `uniformMeasure a b`-integral `(b - a)^2 / 12 > 0` while its
`1`-point Gauss–Legendre sum vanishes. -/
theorem integral_uniformMeasure_sub_midpoint_sq_ne_sum_gaussLegendre_one {a b : ℝ} (hab : a < b) :
    ∫ x, ((X - C ((a + b) / 2)) ^ 2 : ℝ[X]).eval x ∂(uniformMeasure a b) ≠
      ∑ j : Fin 1, gaussLegendreProbWeight 1 j *
        ((X - C ((a + b) / 2)) ^ 2 : ℝ[X]).eval (gaussLegendreProbNode a b 1 j) := by
  have hrhs :
      ∑ j : Fin 1, gaussLegendreProbWeight 1 j *
        ((X - C ((a + b) / 2)) ^ 2 : ℝ[X]).eval (gaussLegendreProbNode a b 1 j) = 0 := by
    simp [gaussLegendreProbNode_one_zero]
  have hvar :
      ∫ x, ((X - C ((a + b) / 2)) ^ 2 : ℝ[X]).eval x ∂(uniformMeasure a b) =
        (b - a) ^ 2 / 12 := by
    have hvar' := variance_id_uniformMeasure hab
    rw [ProbabilityTheory.variance_eq_integral measurable_id.aemeasurable] at hvar'
    simp only [id_eq] at hvar'
    rw [integral_id_uniformMeasure hab] at hvar'
    simpa [eval_pow, eval_sub, eval_X, eval_C] using hvar'
  rw [hvar, hrhs]
  have hba : 0 < b - a := sub_pos.mpr hab
  positivity

/-- **Sharpness of exactness degree `2n - 1` for every `n : ℕ`**: the degree-`2n` polynomial
`P_n(X)^2` has `natDegree = 2 * n` and strictly positive integral `2 / (2n + 1)` on `[-1, 1]`,
whereas its `n`-point Gauss–Legendre quadrature sum vanishes. -/
theorem not_exact_deg_two_mul_gaussLegendreWeight (n : ℕ) :
    ∃ p : ℝ[X], p.natDegree = 2 * n ∧
      ∫ x in (-1 : ℝ)..1, p.eval x ≠
        ∑ j : Fin n, gaussLegendreWeight n j * p.eval (gaussLegendreNode n j) := by
  let P : ℝ[X] := (legendre n).map (algebraMap ℚ ℝ)
  refine ⟨P ^ 2, ?_, ?_⟩
  · have hPne : P ≠ 0 := by
      rw [show P = jacobiPoly ℝ 0 0 n from legendre_map_eq_jacobiPoly ℝ n]
      exact jacobiPoly_ne_zero_of_gt_neg_one (by norm_num) 0 n
    rw [natDegree_pow' (by simp [hPne]), natDegree_map_legendre, mul_comm]
  · have hint : ∫ x in (-1 : ℝ)..1, (P ^ 2).eval x = 2 / (2 * (n : ℝ) + 1) := by
      have hsq : ∀ x : ℝ, (P ^ 2).eval x = aeval x (legendre n) * aeval x (legendre n) := fun x ↦ by
        rw [eval_pow, sq, eval_map, aeval_def]
      simp_rw [hsq]
      rw [integral_aeval_legendre_mul n n, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hsum :
        ∑ j : Fin n, gaussLegendreWeight n j * (P ^ 2).eval (gaussLegendreNode n j) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [eval_pow, eval_map_legendre_gaussLegendreNode, zero_pow (by norm_num), mul_zero]
    rw [hint, hsum]
    positivity

end Witnesses

end PaperLib.Polynomial
