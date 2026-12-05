module

public import PaperLib.Analysis.Spectral.PolyharmonicSpectrum.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Affine Coordinate Multipliers and Higher-Order Polyharmonic Commutators

For a finite-dimensional real inner product space $E$, an open set $\Omega \subseteq E$, and
vectors $q, a \in E$, this module studies pointwise multiplication by the affine coordinate
functional $\ell(x) = \langle q, x - a \rangle$ on smooth compactly supported test functions
$\mathcal{D}(\Omega) = C^\infty_c(\Omega)$ and its continuous linear extension $M_\ell$ to the
polyharmonic Sobolev completions $H^p_0(\Omega)$ (`PaperLib.PDE.PolySobolevH0`) when $\Omega$ is
bounded. We prove exact commutator identities between $\ell$, the iterated Laplacians $\Delta^m$
and $(-\Delta)^m$, directional derivatives $\partial_v$, and the polyharmonic bilinear forms
$B_r$ and $\mathcal{B}_r$.

## Main definitions

* `PaperLib.PDE.affineCoord`, `PaperLib.PDE.affineCoordMulTest`,
  `PaperLib.PDE.PolySobolevH0.affineCoordMulL`.

## Main results

* Affine coordinate functional and test-function multiplier:
  `PaperLib.PDE.contDiff_affineCoord`, `PaperLib.PDE.fderiv_affineCoord`,
  `PaperLib.PDE.gradient_affineCoord`, `PaperLib.PDE.laplacian_affineCoord`,
  `PaperLib.PDE.lineDeriv_affineCoord`, `PaperLib.PDE.affineCoordMulTest_apply`,
  `PaperLib.PDE.lineDerivCLM_affineCoordMulTest`.
* Iterated Laplacian commutator formulas on $\mathcal{D}(\Omega)$:
  `PaperLib.PDE.iteratedLaplacian_affineCoordMul`,
  `PaperLib.PDE.negIteratedLaplacian_affineCoordMul`.
* Test-function polyharmonic form commutator identities:
  `PaperLib.PDE.polyharmonicTestForm_one_affineCoordMulTest_sub`,
  `PaperLib.PDE.polyharmonicTestForm_affineCoordMulTest_sub`,
  `PaperLib.PDE.two_mul_polyharmonicTestForm_one_affineCoordMulTest_lineDerivCLM`,
  `PaperLib.PDE.polyharmonicTestForm_lineDerivCLM_le`.
* Bounded extension to $H^p_0(\Omega)$ and operator algebra on bounded domains:
  `PaperLib.PDE.PolySobolevH0.norm_ofTestFunctionₗ_affineCoordMulTest_le`,
  `PaperLib.PDE.PolySobolevH0.affineCoordMulL_ofTestFunctionₗ`,
  `PaperLib.PDE.PolySobolevH0.norm_affineCoordMulL_le`,
  `PaperLib.PDE.PolySobolevH0.toLowerLeL_affineCoordMulL`,
  `PaperLib.PDE.PolySobolevH0.partialDerivLeL_affineCoordMulL`,
  `PaperLib.PDE.PolySobolevH0.affineCoordMulL_add_left`,
  `PaperLib.PDE.PolySobolevH0.affineCoordMulL_smul_left`,
  `PaperLib.PDE.PolySobolevH0.affineCoordMulL_sum`,
  `PaperLib.PDE.PolySobolevH0.affineCoordMulL_sub_origin`,
  `PaperLib.PDE.PolySobolevH0.continuous_affineCoordMulL_left`.
* Extended polyharmonic commutator identities on $H^p_0(\Omega)$:
  `PaperLib.PDE.PolySobolevH0.energyForm_one_affineCoordMulL_sub`,
  `PaperLib.PDE.PolySobolevH0.energyForm_affineCoordMulL_sub`,
  `PaperLib.PDE.PolySobolevH0.two_mul_energyForm_one_affineCoordMulL_partialDerivL`,
  `PaperLib.PDE.PolySobolevH0.sum_energyForm_one_affineCoordMulL_sub`,
  `PaperLib.PDE.PolySobolevH0.sum_energyForm_affineCoordMulL_sub`.

## References

* Vladimir G. Maz'ja, *Sobolev Spaces*, Springer, 1985, DOI `10.1007/978-3-662-09922-3`.
* Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer, 2010, DOI `10.1007/978-0-387-70914-7`.
* Armin Schikorra, "Nonlinear commutators for the fractional p-Laplacian and applications",
  *Mathematische Annalen*, 366(1--2), 695--720, 2015, DOI `10.1007/s00208-015-1347-0`.
* Yanping Chen, Yong Ding, and Guixiang Hong, "Commutators with fractional differentiation and
  new characterizations of BMO-Sobolev spaces", *Analysis & PDE*, 9(6), 1497--1522, 2016,
  DOI `10.2140/apde.2016.9.1497`.
-/

public section
noncomputable section

namespace PaperLib.PDE

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TauCeti.PDE
open TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient RealInnerProductSpace Topology

/-! ### 1. Affine Coordinate Functional and Test-Function Multiplier -/

section AffineCoordBasic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- The affine coordinate functional `ℓ(x) = ⟪q, x - a⟫_ℝ` on a real inner product space `E`. -/
def affineCoord (q a x : E) : ℝ := ⟪q, x - a⟫_ℝ

/-- Definitional unfolding of `affineCoord`. -/
theorem affineCoord_def (q a x : E) : affineCoord q a x = ⟪q, x - a⟫_ℝ := by rw [affineCoord]

private lemma affineCoord_eq_innerSL_sub (q a x : E) :
    affineCoord q a x = innerSL ℝ q x - ⟪q, a⟫_ℝ := by simp [affineCoord, inner_sub_right]

/-- The affine coordinate functional `x ↦ ⟪q, x - a⟫_ℝ` is smooth (`C^∞`). -/
theorem contDiff_affineCoord (q a : E) : ContDiff ℝ ∞ (affineCoord q a) := by
  rw [funext (affineCoord_eq_innerSL_sub q a)]; exact (innerSL ℝ q).contDiff.sub contDiff_const

private lemma hasFDerivAt_affineCoord (q a x : E) :
    HasFDerivAt (affineCoord q a) (innerSL ℝ q) x := by
  rw [funext (affineCoord_eq_innerSL_sub q a)]; exact (innerSL ℝ q).hasFDerivAt.sub_const ⟪q, a⟫_ℝ

/-- The Fréchet derivative of `affineCoord q a` at every point `x` is `innerSL ℝ q`. -/
@[simp] theorem fderiv_affineCoord (q a x : E) :
    fderiv ℝ (affineCoord q a) x = innerSL ℝ q := (hasFDerivAt_affineCoord q a x).fderiv

/-- The directional derivative of `affineCoord q a` at `x` in direction `v` equals `⟪q, v⟫_ℝ`. -/
@[simp] theorem lineDeriv_affineCoord (q a x v : E) :
    lineDeriv ℝ (affineCoord q a) x v = ⟪q, v⟫_ℝ :=
  ((hasFDerivAt_affineCoord q a x).hasLineDerivAt v).lineDeriv

/-- Continuous linear multiplication `φ ↦ (x ↦ ⟪q, x - a⟫_ℝ * φ x)` on `𝓓(Ω, ℝ)`. -/
def affineCoordMulTest (Ω : Opens E) (q a : E) : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ) :=
  TestFunction.smulLeftCLM (contDiff_affineCoord q a)

/-- Pointwise evaluation of `affineCoordMulTest`. -/
@[simp] theorem affineCoordMulTest_apply {Ω : Opens E} (q a : E) (φ : 𝓓(Ω, ℝ)) (x : E) :
    affineCoordMulTest Ω q a φ x = ⟪q, x - a⟫_ℝ * φ x := by simp [affineCoordMulTest, affineCoord]

/-- Coercion of `affineCoordMulTest Ω q a φ` to a function `E → ℝ`. -/
theorem coe_affineCoordMulTest {Ω : Opens E} (q a : E) (φ : 𝓓(Ω, ℝ)) :
    (affineCoordMulTest Ω q a φ : E → ℝ) = fun x ↦ ⟪q, x - a⟫_ℝ * φ x :=
  funext (affineCoordMulTest_apply q a φ)

/-- Product rule for directional derivatives of `affineCoordMulTest`:
`∂_v (ℓ φ) = ℓ (∂_v φ) + ⟪q, v⟫_ℝ • φ`. -/
theorem lineDerivCLM_affineCoordMulTest {Ω : Opens E} (q a v : E) (φ : 𝓓(Ω, ℝ)) :
    TestFunction.lineDerivCLM ℝ v (affineCoordMulTest Ω q a φ) =
      affineCoordMulTest Ω q a (TestFunction.lineDerivCLM ℝ v φ) + ⟪q, v⟫_ℝ • φ := by
  ext x
  have hdiff : DifferentiableOn ℝ (affineCoord q a) Ω :=
    ((contDiff_affineCoord q a).differentiable (by simp)).differentiableOn
  have h := TestFunction.lineDeriv_fun_smul_of_differentiableOn hdiff φ x v
  simp only [add_apply, smul_apply, affineCoordMulTest_apply]
  rw [TestFunction.lineDerivCLM_apply_of_le le_top, TestFunction.lineDerivCLM_apply_of_le le_top,
    coe_affineCoordMulTest]
  simpa [affineCoord, smul_eq_mul] using h

private lemma affineCoordMulTest_zero_left {Ω : Opens E} (a : E) (φ : 𝓓(Ω, ℝ)) :
    affineCoordMulTest Ω 0 a φ = 0 := by ext x; simp

private lemma affineCoordMulTest_add_left {Ω : Opens E} (q₁ q₂ a : E) (φ : 𝓓(Ω, ℝ)) :
    affineCoordMulTest Ω (q₁ + q₂) a φ =
      affineCoordMulTest Ω q₁ a φ + affineCoordMulTest Ω q₂ a φ := by
  ext x; simp [inner_add_left, add_mul]

private lemma affineCoordMulTest_smul_left {Ω : Opens E} (c : ℝ) (q a : E) (φ : 𝓓(Ω, ℝ)) :
    affineCoordMulTest Ω (c • q) a φ = c • affineCoordMulTest Ω q a φ := by
  ext x; simp [inner_smul_left, mul_assoc]

private lemma affineCoordMulTest_sub_origin {Ω : Opens E} (q a : E) (φ : 𝓓(Ω, ℝ)) :
    affineCoordMulTest Ω q a φ = affineCoordMulTest Ω q 0 φ - ⟪q, a⟫_ℝ • φ := by
  ext x; simp [inner_sub_right, sub_mul]

private lemma norm_add_sq_le (u v : E) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have hsub : 0 ≤ ‖u - v‖ ^ 2 := sq_nonneg _
  rw [← real_inner_self_eq_norm_sq] at hsub ⊢
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm v u,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm v u,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hsub
  linarith

private lemma affineCoord_sq_le_diam_sq {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    (q a : E) (φ : 𝓓(Ω, ℝ)) {x : E} (hx : x ∈ tsupport (φ : E → ℝ)) :
    ⟪q, x - a⟫_ℝ ^ 2 ≤ Metric.diam (insert a (Ω : Set E)) ^ 2 * ‖q‖ ^ 2 := by
  have hxΩ : x ∈ (Ω : Set E) := φ.tsupport_subset hx
  have hdist : ‖x - a‖ ≤ Metric.diam (insert a (Ω : Set E)) := by
    rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem (hΩ.insert a)
      (Set.mem_insert_of_mem a hxΩ) (Set.mem_insert a _)
  have hinn : |⟪q, x - a⟫_ℝ| ≤ Metric.diam (insert a (Ω : Set E)) * ‖q‖ :=
    (Real.norm_eq_abs _).symm.trans_le <| (norm_inner_le_norm q (x - a)).trans <|
      (mul_le_mul_of_nonneg_left hdist (norm_nonneg q)).trans_eq (mul_comm _ _)
  calc ⟪q, x - a⟫_ℝ ^ 2 = |⟪q, x - a⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ (Metric.diam (insert a (Ω : Set E)) * ‖q‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hinn 2
    _ = Metric.diam (insert a (Ω : Set E)) ^ 2 * ‖q‖ ^ 2 := mul_pow _ _ 2
end AffineCoordBasic

section AffineCoordGradient
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
/-- The gradient of `affineCoord q a` at every point `x` equals `q`. -/
@[simp] theorem gradient_affineCoord (q a x : E) : ∇ (affineCoord q a) x = q :=
  ext_inner_right ℝ fun v ↦ by rw [inner_gradient_left, fderiv_affineCoord, innerSL_apply_apply]

private lemma gradient_affineCoord_mul {g : E → ℝ} {x : E} (q a : E)
    (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y ↦ ⟪q, y - a⟫_ℝ * g y) x = ⟪q, x - a⟫_ℝ • ∇ g x + g x • q := by
  refine ext_inner_right ℝ fun v ↦ ?_
  have h := (hasFDerivAt_affineCoord q a x).fun_mul hg.hasFDerivAt
  rw [inner_gradient_left, show (fun y ↦ ⟪q, y - a⟫_ℝ * g y) =
    fun y ↦ affineCoord q a y * g y from rfl, h.fderiv]
  simp [affineCoord, inner_add_left, inner_smul_left, inner_gradient_left]
end AffineCoordGradient

section AffineCoordLaplacian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
/-- The Laplacian of `affineCoord q a` vanishes identically. -/
@[simp] theorem laplacian_affineCoord (q a x : E) : Δ (affineCoord q a) x = 0 := by
  rw [_root_.TauCeti.laplacian_eq_traceL,
    show fderiv ℝ (affineCoord q a) = fun _ ↦ innerSL ℝ q from funext (fderiv_affineCoord q a),
    fderiv_const_apply, map_zero]

/-! ### 2. Iterated Laplacian Commutator Formulas on Test Functions -/

variable {Ω : Opens E}
private lemma coe_iterate_laplacianCLM (m : ℕ) (φ : 𝓓(Ω, ℝ)) :
    (((LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ))^[m] φ : 𝓓(Ω, ℝ)) : E → ℝ) =
      iteratedLaplacian m (φ : E → ℝ) := by
  induction m with
  | zero => rfl
  | succ m ih => ext x; rw [Function.iterate_succ_apply', TestFunction.laplacianCLM_apply, ih,
      ← iteratedLaplacian_succ]

private lemma lineDerivCLM_iterate_laplacianCLM (m : ℕ) (v : E) (φ : 𝓓(Ω, ℝ)) :
    TestFunction.lineDerivCLM ℝ v ((LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ))^[m] φ) =
      (LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ))^[m] (TestFunction.lineDerivCLM ℝ v φ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    rw [← TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, TestFunction.lineDerivOp_laplacianCLM,
      TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, ih]

private lemma laplacianCLM_affineCoordMulTest (q a : E) (φ : 𝓓(Ω, ℝ)) :
    LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ) (affineCoordMulTest Ω q a φ) =
      affineCoordMulTest Ω q a (LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ) φ) +
        (2 : ℝ) • TestFunction.lineDerivCLM ℝ q φ := by
  ext x; rw [TestFunction.laplacianCLM_apply, coe_affineCoordMulTest]
  have hf : ContDiffAt ℝ 2 (affineCoord q a) x :=
    ((contDiff_affineCoord q a).of_le (by simp)).contDiffAt
  have hg : ContDiffAt ℝ 2 (φ : E → ℝ) x := (φ.contDiff.of_le (by simp)).contDiffAt
  rw [show (fun y ↦ ⟪q, y - a⟫_ℝ * (φ : E → ℝ) y) = fun y ↦ affineCoord q a y * (φ : E → ℝ) y
    from rfl, hf.laplacian_fun_mul hg, gradient_affineCoord, laplacian_affineCoord,
    real_inner_comm (∇ (φ : E → ℝ) x) q, inner_gradient_left, mul_zero, add_zero]
  simp only [add_apply, smul_apply, affineCoordMulTest_apply, TestFunction.laplacianCLM_apply,
    affineCoord, smul_eq_mul]
  rw [← TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, TestFunction.lineDerivOp_apply_eq_fderiv]

private lemma iterate_laplacianCLM_affineCoordMulTest (m : ℕ) (q a : E) (φ : 𝓓(Ω, ℝ)) :
    (LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ))^[m + 1] (affineCoordMulTest Ω q a φ) =
      affineCoordMulTest Ω q a ((LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ))^[m + 1] φ) +
        (2 * (m + 1 : ℝ)) •
          (LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ))^[m] (TestFunction.lineDerivCLM ℝ q φ) := by
  let L := LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ)
  change L^[m + 1] (affineCoordMulTest Ω q a φ) = affineCoordMulTest Ω q a (L^[m + 1] φ) +
    (2 * (m + 1 : ℝ)) • L^[m] (TestFunction.lineDerivCLM ℝ q φ)
  induction m with
  | zero => simpa [L] using laplacianCLM_affineCoordMulTest q a φ
  | succ m ih =>
    rw [Function.iterate_succ_apply' L (m + 1), ih, map_add, map_smul]; dsimp only [L]
    rw [laplacianCLM_affineCoordMulTest, lineDerivCLM_iterate_laplacianCLM (m + 1) q φ,
      ← Function.iterate_succ_apply' (LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ)) (m + 1),
      ← Function.iterate_succ_apply' (LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ)) m,
      add_assoc, ← add_smul]
    push_cast; congr 2; ring

/-- **Exact commutator for `iteratedLaplacian` and affine coordinate multiplication**:
`Δ^{m+1}(ℓ φ) = ℓ Δ^{m+1} φ + 2(m + 1) Δ^m (∂_q φ)`. -/
theorem iteratedLaplacian_affineCoordMul (m : ℕ) (q a : E) (φ : 𝓓(Ω, ℝ)) (x : E) :
    iteratedLaplacian (m + 1) (affineCoordMulTest Ω q a φ : E → ℝ) x =
      ⟪q, x - a⟫_ℝ * iteratedLaplacian (m + 1) (φ : E → ℝ) x +
        2 * (m + 1 : ℝ) *
          iteratedLaplacian m ((TestFunction.lineDerivCLM ℝ q φ : 𝓓(Ω, ℝ)) : E → ℝ) x := by
  have h := DFunLike.congr_fun (iterate_laplacianCLM_affineCoordMulTest m q a φ) x
  rw [add_apply, smul_apply, affineCoordMulTest_apply, smul_eq_mul,
    congrFun (coe_iterate_laplacianCLM (m + 1) (affineCoordMulTest Ω q a φ)) x,
    congrFun (coe_iterate_laplacianCLM (m + 1) φ) x,
    congrFun (coe_iterate_laplacianCLM m (TestFunction.lineDerivCLM ℝ q φ)) x] at h
  exact h

/-- **Exact commutator for `negIteratedLaplacian` and affine coordinate multiplication**:
`(-Δ)^{m+1}(ℓ φ) = ℓ (-Δ)^{m+1} φ - 2(m + 1) (-Δ)^m (∂_q φ)`. -/
theorem negIteratedLaplacian_affineCoordMul (m : ℕ) (q a : E) (φ : 𝓓(Ω, ℝ)) (x : E) :
    negIteratedLaplacian (m + 1) (affineCoordMulTest Ω q a φ : E → ℝ) x =
      ⟪q, x - a⟫_ℝ * negIteratedLaplacian (m + 1) (φ : E → ℝ) x -
        2 * (m + 1 : ℝ) *
          negIteratedLaplacian m ((TestFunction.lineDerivCLM ℝ q φ : 𝓓(Ω, ℝ)) : E → ℝ) x := by
  rw [negIteratedLaplacian_def, negIteratedLaplacian_def, negIteratedLaplacian_def,
    iteratedLaplacian_affineCoordMul, pow_succ]
  ring

private lemma polyharmonicGradSq_zero (u : E → ℝ) (x : E) :
    polyharmonicGradSq 0 u x = u x ^ 2 := by simpa using polyharmonicGradSq_two_mul 0 u x

private lemma polyharmonicGradSq_one (u : E → ℝ) (x : E) :
    polyharmonicGradSq 1 u x = ‖∇ u x‖ ^ 2 := by
  simpa using polyharmonicGradSq_two_mul_add_one 0 u x

private lemma mul_iteratedLaplacian_sq_le (hΩ : Bornology.IsBounded (Ω : Set E)) (m : ℕ)
    (q a : E) (φ : 𝓓(Ω, ℝ)) (x : E) :
    (⟪q, x - a⟫_ℝ * iteratedLaplacian m (φ : E → ℝ) x) ^ 2 ≤
      Metric.diam (insert a (Ω : Set E)) ^ 2 * ‖q‖ ^ 2 *
        polyharmonicGradSq (2 * m) (φ : E → ℝ) x := by
  rw [polyharmonicGradSq_two_mul]
  by_cases hx : x ∈ tsupport (φ : E → ℝ)
  · rw [mul_pow]; exact mul_le_mul_of_nonneg_right (affineCoord_sq_le_diam_sq hΩ q a φ hx)
      (sq_nonneg _)
  · have hev : iteratedLaplacian m (φ : E → ℝ) =ᶠ[𝓝 x] 0 := by
      simpa only [iteratedLaplacian_zero_fun] using
        iteratedLaplacian_congr_nhds m (notMem_tsupport_iff_eventuallyEq.mp hx)
    simp [hev.self_of_nhds]

private lemma smul_grad_iteratedLaplacian_sq_le (hΩ : Bornology.IsBounded (Ω : Set E)) (m : ℕ)
    (q a : E) (φ : 𝓓(Ω, ℝ)) (x : E) :
    ‖⟪q, x - a⟫_ℝ • ∇ (iteratedLaplacian m (φ : E → ℝ)) x‖ ^ 2 ≤
      Metric.diam (insert a (Ω : Set E)) ^ 2 * ‖q‖ ^ 2 *
        polyharmonicGradSq (2 * m + 1) (φ : E → ℝ) x := by
  rw [polyharmonicGradSq_two_mul_add_one, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  by_cases hx : x ∈ tsupport (φ : E → ℝ)
  · exact mul_le_mul_of_nonneg_right (affineCoord_sq_le_diam_sq hΩ q a φ hx) (sq_nonneg _)
  · have hev : iteratedLaplacian m (φ : E → ℝ) =ᶠ[𝓝 x] 0 := by
      simpa only [iteratedLaplacian_zero_fun] using
        iteratedLaplacian_congr_nhds m (notMem_tsupport_iff_eventuallyEq.mp hx)
    have h0 : ∇ (iteratedLaplacian m (φ : E → ℝ)) x = 0 := by rw [gradient, hev.fderiv_eq]; simp
    simp [h0]
end AffineCoordLaplacian

/-! ### 3. Polyharmonic Test-Form Commutator Identities -/

section TestFormCommutator
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {Ω : Opens E}
private lemma integrable_mul_test (α β : 𝓓(Ω, ℝ)) :
    Integrable (fun x ↦ (α : E → ℝ) x * (β : E → ℝ) x) volume :=
  (α.continuous.mul β.continuous).integrable_of_hasCompactSupport α.hasCompactSupport.mul_right

private lemma integral_mul_lineDerivCLM (v : E) (α β : 𝓓(Ω, ℝ)) :
    ∫ x, (α : E → ℝ) x * ((TestFunction.lineDerivCLM ℝ v β : 𝓓(Ω, ℝ)) : E → ℝ) x ∂volume =
      -∫ x, ((TestFunction.lineDerivCLM ℝ v α : 𝓓(Ω, ℝ)) : E → ℝ) x *
        (β : E → ℝ) x ∂volume := by
  have hweak : HasWeakLineDerivOn volume Ω (β : E → ℝ)
      (fun x ↦ ((TestFunction.lineDerivCLM ℝ v β : 𝓓(Ω, ℝ)) : E → ℝ) x) v := by
    refine ((hasWeakFDerivOn_testFunction (μ := volume) β).hasWeakLineDerivOn v
      ).congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
    change innerSL ℝ (∇ (β : E → ℝ) x) v = ((TestFunction.lineDerivCLM ℝ v β : 𝓓(Ω, ℝ)) : E → ℝ) x
    rw [innerSL_apply_apply, inner_gradient_left, ← TestFunction.lineDerivOp_eq_lineDerivCLM ℝ,
      TestFunction.lineDerivOp_apply_eq_fderiv]
  have hstep := hweak.integral_lineDeriv_smul_eq_neg_integral_smul α
  simp only [smul_eq_mul, TestFunction.coe_lineDerivCLM] at hstep ⊢
  linarith

private lemma two_mul_polyharmonicTestForm_zero_affineCoordMulTest_lineDerivCLM
    (q a : E) (φ : 𝓓(Ω, ℝ)) :
    2 * polyharmonicTestForm Ω 0 (affineCoordMulTest Ω q a φ)
          (TestFunction.lineDerivCLM ℝ q φ) =
      -(‖q‖ ^ 2 * polyharmonicTestForm Ω 0 φ φ) := by
  rw [polyharmonicTestForm_eq_integral_mul_negIteratedLaplacian,
    polyharmonicTestForm_eq_integral_mul_negIteratedLaplacian]
  simp only [negIteratedLaplacian_zero]
  have hibp := integral_mul_lineDerivCLM q (affineCoordMulTest Ω q a φ) φ
  rw [lineDerivCLM_affineCoordMulTest, real_inner_self_eq_norm_sq] at hibp
  have hsplit : ∫ x, ((affineCoordMulTest Ω q a (TestFunction.lineDerivCLM ℝ q φ) +
        ‖q‖ ^ 2 • φ : 𝓓(Ω, ℝ)) : E → ℝ) x * (φ : E → ℝ) x ∂volume =
      (∫ x, (affineCoordMulTest Ω q a φ : E → ℝ) x *
        ((TestFunction.lineDerivCLM ℝ q φ : 𝓓(Ω, ℝ)) : E → ℝ) x ∂volume) +
        ‖q‖ ^ 2 * ∫ x, (φ : E → ℝ) x * (φ : E → ℝ) x ∂volume := by
    have heq : (fun x ↦ ((affineCoordMulTest Ω q a (TestFunction.lineDerivCLM ℝ q φ) +
          ‖q‖ ^ 2 • φ : 𝓓(Ω, ℝ)) : E → ℝ) x * (φ : E → ℝ) x) =
        fun x ↦ (affineCoordMulTest Ω q a φ : E → ℝ) x *
          ((TestFunction.lineDerivCLM ℝ q φ : 𝓓(Ω, ℝ)) : E → ℝ) x +
            ‖q‖ ^ 2 * ((φ : E → ℝ) x * (φ : E → ℝ) x) := by
      ext x; simp only [add_apply, smul_apply, affineCoordMulTest_apply, smul_eq_mul]; ring
    rw [heq, integral_add (integrable_mul_test _ _) ((integrable_mul_test φ φ).const_mul _),
      integral_const_mul]
  linarith

private lemma polyharmonicTestForm_succ_affineCoordMulTest_sub (m : ℕ) (q a : E) (φ : 𝓓(Ω, ℝ)) :
    polyharmonicTestForm Ω (m + 1) (affineCoordMulTest Ω q a φ) (affineCoordMulTest Ω q a φ) -
        polyharmonicTestForm Ω (m + 1) φ
          (affineCoordMulTest Ω q a (affineCoordMulTest Ω q a φ)) =
      -2 * (m + 1 : ℝ) * polyharmonicTestForm Ω m (affineCoordMulTest Ω q a φ)
          (TestFunction.lineDerivCLM ℝ q φ) := by
  rw [polyharmonicTestForm_comm Ω (m + 1) φ,
    polyharmonicTestForm_eq_integral_mul_negIteratedLaplacian,
    polyharmonicTestForm_eq_integral_mul_negIteratedLaplacian,
    polyharmonicTestForm_eq_integral_mul_negIteratedLaplacian]
  have hint1 : Integrable (fun x ↦ (affineCoordMulTest Ω q a φ : E → ℝ) x *
      negIteratedLaplacian (m + 1) (affineCoordMulTest Ω q a φ : E → ℝ) x) volume := by
    simp_rw [← coe_negIteratedLaplacianTest]; exact integrable_mul_test _ _
  have hint2 : Integrable (fun x ↦
      (affineCoordMulTest Ω q a (affineCoordMulTest Ω q a φ) : E → ℝ) x *
        negIteratedLaplacian (m + 1) (φ : E → ℝ) x) volume := by
    simp_rw [← coe_negIteratedLaplacianTest]; exact integrable_mul_test _ _
  rw [← integral_sub hint1 hint2, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [negIteratedLaplacian_affineCoordMul, affineCoordMulTest_apply]; ring

private lemma two_mul_polyharmonicTestForm_succ_affineCoordMulTest_lineDerivCLM
    (s : ℕ) (q a : E) (φ : 𝓓(Ω, ℝ)) :
    2 * polyharmonicTestForm Ω (s + 1) (affineCoordMulTest Ω q a φ)
          (TestFunction.lineDerivCLM ℝ q φ) =
      -(‖q‖ ^ 2 * polyharmonicTestForm Ω (s + 1) φ φ) -
        2 * (s + 1 : ℝ) * polyharmonicTestForm Ω s
          (TestFunction.lineDerivCLM ℝ q φ) (TestFunction.lineDerivCLM ℝ q φ) := by
  let ℓφ : 𝓓(Ω, ℝ) := affineCoordMulTest Ω q a φ
  let ψ : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ q φ
  let χ : 𝓓(Ω, ℝ) := negIteratedLaplacianTest (s + 1) φ
  have h1 : polyharmonicTestForm Ω (s + 1) ℓφ ψ =
      (∫ x, (affineCoordMulTest Ω q a χ : E → ℝ) x * (ψ : E → ℝ) x ∂volume) -
        2 * (s + 1 : ℝ) * polyharmonicTestForm Ω s ψ ψ := by
    rw [polyharmonicTestForm_comm Ω (s + 1) ℓφ ψ,
      polyharmonicTestForm_eq_integral_mul_negIteratedLaplacian,
      polyharmonicTestForm_eq_integral_mul_negIteratedLaplacian]
    have heq : (fun x ↦ (ψ : E → ℝ) x * negIteratedLaplacian (s + 1) (ℓφ : E → ℝ) x) =
        fun x ↦ (affineCoordMulTest Ω q a χ : E → ℝ) x * (ψ : E → ℝ) x -
          (2 * (s + 1 : ℝ)) * ((ψ : E → ℝ) x * negIteratedLaplacian s (ψ : E → ℝ) x) := by
      ext x; dsimp only [ℓφ, ψ, χ]
      rw [negIteratedLaplacian_affineCoordMul, affineCoordMulTest_apply,
        negIteratedLaplacianTest_apply]; ring
    have hint_ψs : Integrable (fun x ↦ (ψ : E → ℝ) x * negIteratedLaplacian s (ψ : E → ℝ) x)
        volume := by simp_rw [← coe_negIteratedLaplacianTest]; exact integrable_mul_test _ _
    rw [heq, integral_sub (integrable_mul_test _ _) (hint_ψs.const_mul _), integral_const_mul]
  have hibp := integral_mul_lineDerivCLM q (affineCoordMulTest Ω q a χ) φ
  rw [lineDerivCLM_affineCoordMulTest, real_inner_self_eq_norm_sq,
    lineDerivCLM_negIteratedLaplacianTest] at hibp
  have hsplit : ∫ x, ((affineCoordMulTest Ω q a (negIteratedLaplacianTest (s + 1) ψ) +
        ‖q‖ ^ 2 • χ : 𝓓(Ω, ℝ)) : E → ℝ) x * (φ : E → ℝ) x ∂volume =
      polyharmonicTestForm Ω (s + 1) ℓφ ψ + ‖q‖ ^ 2 * polyharmonicTestForm Ω (s + 1) φ φ := by
    rw [polyharmonicTestForm_eq_integral_mul_negIteratedLaplacian,
      polyharmonicTestForm_eq_integral_mul_negIteratedLaplacian]
    have heq : (fun x ↦ ((affineCoordMulTest Ω q a (negIteratedLaplacianTest (s + 1) ψ) +
          ‖q‖ ^ 2 • χ : 𝓓(Ω, ℝ)) : E → ℝ) x * (φ : E → ℝ) x) =
        fun x ↦ (ℓφ : E → ℝ) x * (negIteratedLaplacianTest (s + 1) ψ : E → ℝ) x +
          ‖q‖ ^ 2 * ((φ : E → ℝ) x * (χ : E → ℝ) x) := by
      ext x; dsimp only [ℓφ, χ]
      simp only [add_apply, smul_apply, affineCoordMulTest_apply, smul_eq_mul]; ring
    rw [heq, integral_add (integrable_mul_test _ _) ((integrable_mul_test φ χ).const_mul _),
      integral_const_mul]
    simp only [χ, coe_negIteratedLaplacianTest]
  linarith

/-- **Order-`1` test-function commutator identity**:
`B₁(ℓ φ, ℓ φ) - B₁(φ, ℓ² φ) = ‖q‖² B₀(φ, φ)`. -/
theorem polyharmonicTestForm_one_affineCoordMulTest_sub (q a : E) (φ : 𝓓(Ω, ℝ)) :
    polyharmonicTestForm Ω 1 (affineCoordMulTest Ω q a φ) (affineCoordMulTest Ω q a φ) -
        polyharmonicTestForm Ω 1 φ (affineCoordMulTest Ω q a (affineCoordMulTest Ω q a φ)) =
      ‖q‖ ^ 2 * polyharmonicTestForm Ω 0 φ φ := by
  rw [polyharmonicTestForm_succ_affineCoordMulTest_sub 0 q a φ]
  have h := two_mul_polyharmonicTestForm_zero_affineCoordMulTest_lineDerivCLM q a φ
  push_cast; linarith

/-- **Higher-order test-function commutator identity** (`r ≥ 2`):
`B_r(ℓ φ, ℓ φ) - B_r(φ, ℓ² φ) = r ‖q‖² B_{r-1}(φ, φ) + 2 r (r - 1) B_{r-2}(∂_q φ, ∂_q φ)`. -/
theorem polyharmonicTestForm_affineCoordMulTest_sub {r : ℕ} (hr : 2 ≤ r) (q a : E) (φ : 𝓓(Ω, ℝ)) :
    polyharmonicTestForm Ω r (affineCoordMulTest Ω q a φ) (affineCoordMulTest Ω q a φ) -
        polyharmonicTestForm Ω r φ (affineCoordMulTest Ω q a (affineCoordMulTest Ω q a φ)) =
      (r : ℝ) * ‖q‖ ^ 2 * polyharmonicTestForm Ω (r - 1) φ φ +
        2 * (r : ℝ) * ((r : ℝ) - 1) * polyharmonicTestForm Ω (r - 2)
          (TestFunction.lineDerivCLM ℝ q φ) (TestFunction.lineDerivCLM ℝ q φ) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hsub := polyharmonicTestForm_succ_affineCoordMulTest_sub (s + 1) q a φ
  have htwo := two_mul_polyharmonicTestForm_succ_affineCoordMulTest_lineDerivCLM s q a φ
  rw [show s + 2 = s + 1 + 1 from rfl, show s + 1 + 1 - 1 = s + 1 by omega,
    show s + 1 + 1 - 2 = s by omega, hsub]
  have hmul := congrArg (fun t : ℝ ↦ -((s + 1 + 1 : ℕ) : ℝ) * t) htwo
  push_cast at hmul ⊢; linarith

/-- **Mixed Dirichlet–derivative test-function identity**:
`2 B₁(ℓ φ, ∂_q φ) = -‖q‖² B₁(φ, φ) - 2 B₀(∂_q φ, ∂_q φ)`. -/
theorem two_mul_polyharmonicTestForm_one_affineCoordMulTest_lineDerivCLM
    (q a : E) (φ : 𝓓(Ω, ℝ)) :
    2 * polyharmonicTestForm Ω 1 (affineCoordMulTest Ω q a φ) (TestFunction.lineDerivCLM ℝ q φ) =
      -(‖q‖ ^ 2 * polyharmonicTestForm Ω 1 φ φ) -
        2 * polyharmonicTestForm Ω 0 (TestFunction.lineDerivCLM ℝ q φ)
          (TestFunction.lineDerivCLM ℝ q φ) := by
  simpa using two_mul_polyharmonicTestForm_succ_affineCoordMulTest_lineDerivCLM 0 q a φ

/-- Directional-derivative energy bound on `𝓓(Ω, ℝ)`:
`B_k(∂_v φ, ∂_v φ) ≤ ‖v‖² B_{k+1}(φ, φ)`. -/
theorem polyharmonicTestForm_lineDerivCLM_le (k : ℕ) (v : E) (φ : 𝓓(Ω, ℝ)) :
    polyharmonicTestForm Ω k (TestFunction.lineDerivCLM ℝ v φ)
        (TestFunction.lineDerivCLM ℝ v φ) ≤
      ‖v‖ ^ 2 * polyharmonicTestForm Ω (k + 1) φ φ := by
  by_cases hv : v = 0
  · subst hv; simp [show (TestFunction.lineDerivCLM ℝ (0 : E) : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ)) φ = 0 by
      rw [← TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, LineDeriv.lineDerivOp_left_zero]]
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let e : E := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos), inv_mul_cancel₀ hvpos.ne']
  have horth : Orthonormal ℝ ((↑) : ({e} : Set E) → E) := ⟨fun x ↦ by
    simp [Set.mem_singleton_iff.mp x.2, he], fun x y hxy ↦
      absurd (Subtype.ext (x.2.trans y.2.symm)) hxy⟩
  obtain ⟨u, b, hsu, hb⟩ := horth.exists_orthonormalBasis_extension
  have hsingle : polyharmonicTestForm Ω k (TestFunction.lineDerivCLM ℝ e φ)
      (TestFunction.lineDerivCLM ℝ e φ) ≤ polyharmonicTestForm Ω (k + 1) φ φ := by
    rw [← sum_polyharmonicTestForm_lineDerivCLM b Ω k φ φ, ← show b ⟨e, hsu rfl⟩ = e by simp [hb]]
    exact Finset.single_le_sum (fun i _ ↦ polyharmonicTestForm_self_nonneg Ω k
      (TestFunction.lineDerivCLM ℝ (b i) φ)) (Finset.mem_univ (⟨e, hsu rfl⟩ : u))
  have hmul : polyharmonicTestForm Ω k (TestFunction.lineDerivCLM ℝ v φ)
      (TestFunction.lineDerivCLM ℝ v φ) = ‖v‖ ^ 2 * polyharmonicTestForm Ω k
        (TestFunction.lineDerivCLM ℝ e φ) (TestFunction.lineDerivCLM ℝ e φ) := by
    nth_rw 1 2 [show v = ‖v‖ • e by simp [e, smul_smul, mul_inv_cancel₀ hvpos.ne']]
    simp only [TestFunction.lineDerivCLM_smul, smul_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul]; ring
  exact hmul.le.trans (mul_le_mul_of_nonneg_left hsingle (sq_nonneg _))
end TestFormCommutator

/-! ### 4. Bounded Extension `PolySobolevH0.affineCoordMulL` on Bounded Domains -/

section BoundedExtension
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]
namespace PolySobolevH0
variable {Ω : Opens E}
private lemma integrable_polyharmonicGradSq (k : ℕ) (ψ : 𝓓(Ω, ℝ)) :
    Integrable (polyharmonicGradSq k (ψ : E → ℝ)) volume := by
  refine (continuousOn_univ.mp <| continuousOn_polyharmonicGradSq k isOpen_univ
    (ψ.contDiff.contDiffOn.of_le (WithTop.coe_le_coe.2 le_top))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport.isCompact fun x hx ↦ ?_)
  by_contra hnot
  have hq : ∀ q, iteratedLaplacian q (ψ : E → ℝ) =ᶠ[𝓝 x] 0 := fun q ↦ by
    simpa only [iteratedLaplacian_zero_fun] using
      iteratedLaplacian_congr_nhds q (notMem_tsupport_iff_eventuallyEq.mp hnot)
  apply hx; rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
  · rw [polyharmonicGradSq_two_mul, (hq q).self_of_nhds, Pi.zero_apply, sq, mul_zero]
  · rw [polyharmonicGradSq_two_mul_add_one, show ∇ (iteratedLaplacian q (ψ : E → ℝ)) x = 0 by
      rw [gradient, (hq q).fderiv_eq]; simp, norm_zero, sq, mul_zero]

private lemma polyharmonicTestForm_two_mul_succ_add_one_affineCoordMulTest_le
    (hΩ : Bornology.IsBounded (Ω : Set E)) (n : ℕ) (q a : E) (φ : 𝓓(Ω, ℝ)) :
    polyharmonicTestForm Ω (2 * (n + 1) + 1) (affineCoordMulTest Ω q a φ)
        (affineCoordMulTest Ω q a φ) ≤
      (4 * Metric.diam (insert a (Ω : Set E)) ^ 2 + 4 +
          8 * ((2 * (n + 1) + 1 : ℕ) : ℝ) ^ 2) * ‖q‖ ^ 2 *
        (polyharmonicTestForm Ω (2 * (n + 1) + 1) φ φ +
          polyharmonicTestForm Ω (2 * (n + 1) + 1 - 1) φ φ) := by
  set D := Metric.diam (insert a (Ω : Set E))
  let ℓφ : 𝓓(Ω, ℝ) := affineCoordMulTest Ω q a φ
  let dφ : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ q φ
  have hform : ∀ (j : ℕ) (ψ : 𝓓(Ω, ℝ)),
      polyharmonicTestForm Ω j ψ ψ = ∫ x, polyharmonicGradSq j (ψ : E → ℝ) x ∂volume := fun j ψ ↦ by
    rw [polyharmonicTestForm_apply]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ polyharmonicGradInner_self j _ x)
  have hgrad_eq : ∀ x : E, ∇ (iteratedLaplacian (n + 1) (ℓφ : E → ℝ)) x =
      (⟪q, x - a⟫_ℝ • ∇ (iteratedLaplacian (n + 1) (φ : E → ℝ)) x +
        iteratedLaplacian (n + 1) (φ : E → ℝ) x • q) +
        (2 * (n + 1 : ℝ)) • ∇ (iteratedLaplacian n (dφ : E → ℝ)) x := fun x ↦ by
    let α : 𝓓(Ω, ℝ) := (LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ))^[n + 1] φ
    let β : 𝓓(Ω, ℝ) := (LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ))^[n] dφ
    have hfn : iteratedLaplacian (n + 1) (ℓφ : E → ℝ) =
        (fun y ↦ ⟪q, y - a⟫_ℝ * (α : E → ℝ) y) + (2 * (n + 1 : ℝ)) • (β : E → ℝ) := by
      ext y; dsimp only [ℓφ, dφ, α, β]
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coe_iterate_laplacianCLM,
        coe_iterate_laplacianCLM]
      exact iteratedLaplacian_affineCoordMul n q a φ y
    have hd1 : DifferentiableAt ℝ (fun y ↦ ⟪q, y - a⟫_ℝ * (α : E → ℝ) y) x :=
      (((contDiff_affineCoord q a).differentiable (by simp)) x).mul
        (α.contDiff.differentiable (by simp) x)
    have hd2 : DifferentiableAt ℝ ((2 * (n + 1 : ℝ)) • (β : E → ℝ)) x :=
      (β.contDiff.differentiable (by simp) x).const_smul _
    rw [hfn, _root_.TauCeti.gradient_add hd1 hd2,
      gradient_affineCoord_mul q a (α.contDiff.differentiable (by simp) x),
      _root_.TauCeti.gradient_const_smul, conj_trivial]
    simp only [α, β, coe_iterate_laplacianCLM]
  have hi1 := (integrable_polyharmonicGradSq (2 * (n + 1) + 1) φ).const_mul (4 * D ^ 2 * ‖q‖ ^ 2)
  have hi2 := (integrable_polyharmonicGradSq (2 * (n + 1)) φ).const_mul (4 * ‖q‖ ^ 2)
  have hi12 : Integrable
      (fun x ↦ 4 * D ^ 2 * ‖q‖ ^ 2 * polyharmonicGradSq (2 * (n + 1) + 1) (φ : E → ℝ) x +
        4 * ‖q‖ ^ 2 * polyharmonicGradSq (2 * (n + 1)) (φ : E → ℝ) x) volume := hi1.add hi2
  have hi3 := (integrable_polyharmonicGradSq (2 * n + 1) dφ).const_mul (8 * (n + 1 : ℝ) ^ 2)
  have hle : polyharmonicTestForm Ω (2 * (n + 1) + 1) ℓφ ℓφ ≤
      4 * D ^ 2 * ‖q‖ ^ 2 * polyharmonicTestForm Ω (2 * (n + 1) + 1) φ φ +
        4 * ‖q‖ ^ 2 * polyharmonicTestForm Ω (2 * (n + 1)) φ φ +
        8 * (n + 1 : ℝ) ^ 2 * polyharmonicTestForm Ω (2 * n + 1) dφ dφ :=
    calc polyharmonicTestForm Ω (2 * (n + 1) + 1) ℓφ ℓφ
        = ∫ x, polyharmonicGradSq (2 * (n + 1) + 1) (ℓφ : E → ℝ) x ∂volume := hform _ ℓφ
      _ ≤ ∫ x, ((4 * D ^ 2 * ‖q‖ ^ 2 * polyharmonicGradSq (2 * (n + 1) + 1) (φ : E → ℝ) x +
            4 * ‖q‖ ^ 2 * polyharmonicGradSq (2 * (n + 1)) (φ : E → ℝ) x) +
            8 * (n + 1 : ℝ) ^ 2 * polyharmonicGradSq (2 * n + 1) (dφ : E → ℝ) x) ∂volume := by
          refine integral_mono (integrable_polyharmonicGradSq _ ℓφ) (hi12.add hi3) fun x ↦ ?_
          dsimp only; rw [polyharmonicGradSq_two_mul_add_one, hgrad_eq x]
          have ha1 := norm_add_sq_le
            (⟪q, x - a⟫_ℝ • ∇ (iteratedLaplacian (n + 1) (φ : E → ℝ)) x +
              iteratedLaplacian (n + 1) (φ : E → ℝ) x • q)
            ((2 * (n + 1 : ℝ)) • ∇ (iteratedLaplacian n (dφ : E → ℝ)) x)
          have ha2 := norm_add_sq_le
            (⟪q, x - a⟫_ℝ • ∇ (iteratedLaplacian (n + 1) (φ : E → ℝ)) x)
            (iteratedLaplacian (n + 1) (φ : E → ℝ) x • q)
          have hb1 := smul_grad_iteratedLaplacian_sq_le hΩ (n + 1) q a φ x
          have hb2 : ‖iteratedLaplacian (n + 1) (φ : E → ℝ) x • q‖ ^ 2 =
              ‖q‖ ^ 2 * polyharmonicGradSq (2 * (n + 1)) (φ : E → ℝ) x := by
            rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm, polyharmonicGradSq_two_mul]
          have hb3 : ‖(2 * (n + 1 : ℝ)) • ∇ (iteratedLaplacian n (dφ : E → ℝ)) x‖ ^ 2 =
              4 * (n + 1 : ℝ) ^ 2 * polyharmonicGradSq (2 * n + 1) (dφ : E → ℝ) x := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
              polyharmonicGradSq_two_mul_add_one]; ring
          linarith
      _ = _ := by
          rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul,
            integral_const_mul, integral_const_mul, ← hform, ← hform, ← hform]
  have hderiv := mul_le_mul_of_nonneg_left (polyharmonicTestForm_lineDerivCLM_le (2 * n + 1) q φ)
    (by positivity : 0 ≤ 8 * (n + 1 : ℝ) ^ 2)
  rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega] at hderiv
  rw [show 2 * (n + 1) + 1 - 1 = 2 * (n + 1) by omega]
  set X₁ : ℝ := ‖q‖ ^ 2 * polyharmonicTestForm Ω (2 * (n + 1) + 1) φ φ
  set X₂ : ℝ := ‖q‖ ^ 2 * polyharmonicTestForm Ω (2 * (n + 1)) φ φ
  have hX₁ : 0 ≤ X₁ := mul_nonneg (sq_nonneg ‖q‖) (polyharmonicTestForm_self_nonneg Ω _ φ)
  have hX₂ : 0 ≤ X₂ := mul_nonneg (sq_nonneg ‖q‖) (polyharmonicTestForm_self_nonneg Ω _ φ)
  have hn_le : (n + 1 : ℝ) ^ 2 ≤ ((2 * (n + 1) + 1 : ℕ) : ℝ) ^ 2 := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  calc polyharmonicTestForm Ω (2 * (n + 1) + 1) ℓφ ℓφ
      ≤ 4 * D ^ 2 * X₁ + (4 + 8 * (n + 1 : ℝ) ^ 2) * X₂ := by
        dsimp only [dφ] at hle; dsimp only [X₁, X₂] at *; linarith
    _ ≤ (4 * D ^ 2 + 4 + 8 * ((2 * (n + 1) + 1 : ℕ) : ℝ) ^ 2) * (X₁ + X₂) := by
        nlinarith [sq_nonneg D]
    _ = _ := by dsimp only [X₁, X₂]; ring

private lemma polyharmonicTestForm_affineCoordMulTest_le (hΩ : Bornology.IsBounded (Ω : Set E))
    (k : ℕ) (q a : E) (φ : 𝓓(Ω, ℝ)) :
    polyharmonicTestForm Ω k (affineCoordMulTest Ω q a φ) (affineCoordMulTest Ω q a φ) ≤
      (4 * Metric.diam (insert a (Ω : Set E)) ^ 2 + 4 + 8 * (k : ℝ) ^ 2) * ‖q‖ ^ 2 *
        (polyharmonicTestForm Ω k φ φ + polyharmonicTestForm Ω (k - 1) φ φ) := by
  set D := Metric.diam (insert a (Ω : Set E))
  let ℓφ : 𝓓(Ω, ℝ) := affineCoordMulTest Ω q a φ
  let dφ : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ q φ
  have hform : ∀ (j : ℕ) (ψ : 𝓓(Ω, ℝ)),
      polyharmonicTestForm Ω j ψ ψ = ∫ x, polyharmonicGradSq j (ψ : E → ℝ) x ∂volume := fun j ψ ↦ by
    rw [polyharmonicTestForm_apply]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ polyharmonicGradInner_self j _ x)
  have hint_pair : ∀ (c₁ : ℝ) (j₁ : ℕ) (ψ₁ : 𝓓(Ω, ℝ)) (c₂ : ℝ) (j₂ : ℕ) (ψ₂ : 𝓓(Ω, ℝ)),
      (∀ x, polyharmonicGradSq k (ℓφ : E → ℝ) x ≤
        c₁ * polyharmonicGradSq j₁ (ψ₁ : E → ℝ) x + c₂ * polyharmonicGradSq j₂ (ψ₂ : E → ℝ) x) →
        polyharmonicTestForm Ω k ℓφ ℓφ ≤
          c₁ * polyharmonicTestForm Ω j₁ ψ₁ ψ₁ + c₂ * polyharmonicTestForm Ω j₂ ψ₂ ψ₂ := by
    intro c₁ j₁ ψ₁ c₂ j₂ ψ₂ hpt
    have hi1 := (integrable_polyharmonicGradSq j₁ ψ₁).const_mul c₁
    have hi2 := (integrable_polyharmonicGradSq j₂ ψ₂).const_mul c₂
    calc polyharmonicTestForm Ω k ℓφ ℓφ
        = ∫ x, polyharmonicGradSq k (ℓφ : E → ℝ) x ∂volume := hform k ℓφ
      _ ≤ ∫ x, (c₁ * polyharmonicGradSq j₁ (ψ₁ : E → ℝ) x +
            c₂ * polyharmonicGradSq j₂ (ψ₂ : E → ℝ) x) ∂volume :=
          integral_mono (integrable_polyharmonicGradSq k ℓφ) (hi1.add hi2) hpt
      _ = c₁ * polyharmonicTestForm Ω j₁ ψ₁ ψ₁ + c₂ * polyharmonicTestForm Ω j₂ ψ₂ ψ₂ := by
          rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul, ← hform, ← hform]
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · cases m with
    | zero =>
      have hle := hint_pair (D ^ 2 * ‖q‖ ^ 2) 0 φ 0 0 φ fun x ↦ by
        have h0 := mul_iteratedLaplacian_sq_le hΩ 0 q a φ x
        rw [show 2 * 0 = 0 from rfl, iteratedLaplacian_zero] at h0
        rw [polyharmonicGradSq_zero, zero_mul, add_zero]
        simpa only [ℓφ, affineCoordMulTest_apply] using h0
      set X : ℝ := ‖q‖ ^ 2 * polyharmonicTestForm Ω 0 φ φ
      have hX : 0 ≤ X := mul_nonneg (sq_nonneg ‖q‖) (polyharmonicTestForm_self_nonneg Ω 0 φ)
      calc polyharmonicTestForm Ω 0 ℓφ ℓφ
          ≤ D ^ 2 * X := by simpa only [X, mul_assoc, zero_mul, add_zero] using hle
        _ ≤ (4 * D ^ 2 + 4 + 8 * ((2 * 0 : ℕ) : ℝ) ^ 2) * (X + X) := by
            push_cast; nlinarith [sq_nonneg D]
        _ = _ := by dsimp only [X]; ring
    | succ m =>
      have hle := hint_pair (2 * D ^ 2 * ‖q‖ ^ 2) (2 * (m + 1)) φ (8 * (m + 1 : ℝ) ^ 2) (2 * m) dφ
        fun x ↦ by
          rw [polyharmonicGradSq_two_mul, polyharmonicGradSq_two_mul (q := m)]
          dsimp only [ℓφ, dφ]; rw [iteratedLaplacian_affineCoordMul]
          have hpt := mul_iteratedLaplacian_sq_le hΩ (m + 1) q a φ x
          have h2sq : ∀ u v : ℝ, (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := fun u v ↦ by
            nlinarith [sq_nonneg (u - v)]
          nlinarith [h2sq (⟪q, x - a⟫_ℝ * iteratedLaplacian (m + 1) (φ : E → ℝ) x)
            (2 * (m + 1 : ℝ) *
              iteratedLaplacian m ((TestFunction.lineDerivCLM ℝ q φ : 𝓓(Ω, ℝ)) : E → ℝ) x), hpt]
      have hderiv := mul_le_mul_of_nonneg_left (polyharmonicTestForm_lineDerivCLM_le (2 * m) q φ)
        (by positivity : 0 ≤ 8 * (m + 1 : ℝ) ^ 2)
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
      set X₁ : ℝ := ‖q‖ ^ 2 * polyharmonicTestForm Ω (2 * (m + 1)) φ φ
      set X₂ : ℝ := ‖q‖ ^ 2 * polyharmonicTestForm Ω (2 * m + 1) φ φ
      have hX₁ : 0 ≤ X₁ := mul_nonneg (sq_nonneg ‖q‖) (polyharmonicTestForm_self_nonneg Ω _ φ)
      have hX₂ : 0 ≤ X₂ := mul_nonneg (sq_nonneg ‖q‖) (polyharmonicTestForm_self_nonneg Ω _ φ)
      have hm_le : (m + 1 : ℝ) ^ 2 ≤ ((2 * (m + 1) : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      calc polyharmonicTestForm Ω (2 * (m + 1)) ℓφ ℓφ
          ≤ 2 * D ^ 2 * X₁ + 8 * (m + 1 : ℝ) ^ 2 * X₂ := by
            dsimp only [dφ] at hle; dsimp only [X₁, X₂] at *; linarith
        _ ≤ (4 * D ^ 2 + 4 + 8 * ((2 * (m + 1) : ℕ) : ℝ) ^ 2) * (X₁ + X₂) := by
            nlinarith [sq_nonneg D]
        _ = _ := by dsimp only [X₁, X₂]; ring
  · cases m with
    | zero =>
      have hle := hint_pair (2 * D ^ 2 * ‖q‖ ^ 2) 1 φ (2 * ‖q‖ ^ 2) 0 φ fun x ↦ by
        dsimp only [ℓφ]
        rw [polyharmonicGradSq_one, coe_affineCoordMulTest,
          gradient_affineCoord_mul q a (φ.contDiff.differentiable (by simp) x)]
        have h1 := norm_add_sq_le (⟪q, x - a⟫_ℝ • ∇ (φ : E → ℝ) x) ((φ : E → ℝ) x • q)
        have h2 := smul_grad_iteratedLaplacian_sq_le hΩ 0 q a φ x
        rw [show 2 * 0 + 1 = 1 from rfl, iteratedLaplacian_zero] at h2
        have h3 : ‖(φ : E → ℝ) x • q‖ ^ 2 = ‖q‖ ^ 2 * polyharmonicGradSq 0 (φ : E → ℝ) x := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm, polyharmonicGradSq_zero]
        linarith
      set X₁ : ℝ := ‖q‖ ^ 2 * polyharmonicTestForm Ω 1 φ φ
      set X₂ : ℝ := ‖q‖ ^ 2 * polyharmonicTestForm Ω 0 φ φ
      have hX₁ : 0 ≤ X₁ := mul_nonneg (sq_nonneg ‖q‖) (polyharmonicTestForm_self_nonneg Ω 1 φ)
      have hX₂ : 0 ≤ X₂ := mul_nonneg (sq_nonneg ‖q‖) (polyharmonicTestForm_self_nonneg Ω 0 φ)
      simpa only [Nat.mul_zero, zero_add, Nat.sub_self] using calc
        polyharmonicTestForm Ω 1 ℓφ ℓφ ≤ 2 * D ^ 2 * X₁ + 2 * X₂ := by
          simpa only [X₁, X₂, mul_assoc] using hle
        _ ≤ (4 * D ^ 2 + 4 + 8 * (1 : ℝ) ^ 2) * (X₁ + X₂) := by nlinarith [sq_nonneg D]
        _ = (4 * D ^ 2 + 4 + 8 * ((1 : ℕ) : ℝ) ^ 2) * ‖q‖ ^ 2 *
              (polyharmonicTestForm Ω 1 φ φ + polyharmonicTestForm Ω 0 φ φ) := by
          dsimp only [X₁, X₂]; push_cast; ring
    | succ n =>
      exact polyharmonicTestForm_two_mul_succ_add_one_affineCoordMulTest_le hΩ n q a φ

/-- **Boundedness of affine coordinate multiplication in the `H^p_0(Ω)` norm** on bounded `Ω`:
`‖ofTestFunctionₗ p (ℓ φ)‖ ≤ (p + 2) (2 diam(insert a Ω) + 3p + 2) ‖q‖ ‖ofTestFunctionₗ p φ‖`. -/
theorem norm_ofTestFunctionₗ_affineCoordMulTest_le (hΩ : Bornology.IsBounded (Ω : Set E))
    (p : ℕ) (q a : E) (φ : 𝓓(Ω, ℝ)) :
    ‖ofTestFunctionₗ p (affineCoordMulTest Ω q a φ)‖ ≤
      (p + 2 : ℝ) * (2 * Metric.diam (insert a (Ω : Set E)) + 3 * (p : ℝ) + 2) * ‖q‖ *
        ‖ofTestFunctionₗ p φ‖ := by
  let D := Metric.diam (insert a (Ω : Set E))
  have hD : 0 ≤ D := Metric.diam_nonneg
  let C : ℝ := (p + 2 : ℝ) * (2 * D + 3 * (p : ℝ) + 2)
  have hC : 0 ≤ C := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, mul_pow,
    norm_ofTestFunctionₗ_sq, norm_ofTestFunctionₗ_sq]
  have hterm_le : ∀ k ∈ Finset.range (p + 1), polyharmonicTestForm Ω k φ φ ≤
      ∑ r ∈ Finset.range (p + 1), polyharmonicTestForm Ω r φ φ := fun k hk ↦
    Finset.single_le_sum (fun r _ ↦ polyharmonicTestForm_self_nonneg Ω r φ) hk
  have hk_bound : ∀ k ∈ Finset.range (p + 1),
      polyharmonicTestForm Ω k (affineCoordMulTest Ω q a φ) (affineCoordMulTest Ω q a φ) ≤
        2 * (4 * D ^ 2 + 4 + 8 * (p : ℝ) ^ 2) * ‖q‖ ^ 2 *
          ∑ r ∈ Finset.range (p + 1), polyharmonicTestForm Ω r φ φ := by
    intro k hk
    have hkp : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 := hterm_le k hk
    have h2 := hterm_le (k - 1) (Finset.mem_range.mpr (by omega))
    have hstep := polyharmonicTestForm_affineCoordMulTest_le hΩ k q a φ
    have hsum_nn : 0 ≤ polyharmonicTestForm Ω k φ φ + polyharmonicTestForm Ω (k - 1) φ φ :=
      add_nonneg (polyharmonicTestForm_self_nonneg Ω k φ)
        (polyharmonicTestForm_self_nonneg Ω (k - 1) φ)
    calc polyharmonicTestForm Ω k (affineCoordMulTest Ω q a φ) (affineCoordMulTest Ω q a φ)
        ≤ (4 * D ^ 2 + 4 + 8 * (k : ℝ) ^ 2) * ‖q‖ ^ 2 *
            (polyharmonicTestForm Ω k φ φ + polyharmonicTestForm Ω (k - 1) φ φ) := hstep
      _ ≤ (4 * D ^ 2 + 4 + 8 * (p : ℝ) ^ 2) * ‖q‖ ^ 2 *
            (polyharmonicTestForm Ω k φ φ + polyharmonicTestForm Ω (k - 1) φ φ) := by gcongr
      _ ≤ (4 * D ^ 2 + 4 + 8 * (p : ℝ) ^ 2) * ‖q‖ ^ 2 *
            (2 * ∑ r ∈ Finset.range (p + 1), polyharmonicTestForm Ω r φ φ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * (4 * D ^ 2 + 4 + 8 * (p : ℝ) ^ 2) * ‖q‖ ^ 2 *
            ∑ r ∈ Finset.range (p + 1), polyharmonicTestForm Ω r φ φ := by ring
  calc ∑ r ∈ Finset.range (p + 1),
        polyharmonicTestForm Ω r (affineCoordMulTest Ω q a φ) (affineCoordMulTest Ω q a φ)
      ≤ ∑ _r ∈ Finset.range (p + 1),
          2 * (4 * D ^ 2 + 4 + 8 * (p : ℝ) ^ 2) * ‖q‖ ^ 2 *
            ∑ j ∈ Finset.range (p + 1), polyharmonicTestForm Ω j φ φ :=
        Finset.sum_le_sum hk_bound
    _ = ((p + 1 : ℝ) * (2 * (4 * D ^ 2 + 4 + 8 * (p : ℝ) ^ 2))) * ‖q‖ ^ 2 *
          ∑ j ∈ Finset.range (p + 1), polyharmonicTestForm Ω j φ φ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ C ^ 2 * ‖q‖ ^ 2 * ∑ j ∈ Finset.range (p + 1), polyharmonicTestForm Ω j φ φ := by
        have hS : 0 ≤ ∑ j ∈ Finset.range (p + 1), polyharmonicTestForm Ω j φ φ :=
          Finset.sum_nonneg fun j _ ↦ polyharmonicTestForm_self_nonneg Ω j φ
        have hCsq : (p + 1 : ℝ) * (2 * (4 * D ^ 2 + 4 + 8 * (p : ℝ) ^ 2)) ≤ C ^ 2 := by
          dsimp only [C]; have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
          nlinarith [sq_nonneg D, sq_nonneg (p : ℝ), mul_nonneg hD hp0]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCsq (sq_nonneg ‖q‖)) hS

/-- Continuous linear extension `M_ℓ : H^p_0(Ω) →L[ℝ] H^p_0(Ω)` of pointwise multiplication by
`x ↦ ⟪q, x - a⟫_ℝ` on a bounded open set `Ω`. -/
def affineCoordMulL (hΩ : Bornology.IsBounded (Ω : Set E)) (p : ℕ) (q a : E) :
    PolySobolevH0 Ω p →L[ℝ] PolySobolevH0 Ω p :=
  (LinearMap.mkContinuous
    ((ofTestFunctionₗ p).comp ((affineCoordMulTest Ω q a).toLinearMap.comp
      (PrePolySobolev.ofPre p).toLinearMap))
    ((p + 2 : ℝ) * (2 * Metric.diam (insert a (Ω : Set E)) + 3 * (p : ℝ) + 2) * ‖q‖)
    fun u ↦ by
      obtain ⟨φ, rfl⟩ := (PrePolySobolev.toPre p).surjective u
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        ContinuousLinearMap.coe_coe, PrePolySobolev.ofPre_toPre,
        ← UniformSpace.Completion.norm_coe (PrePolySobolev.toPre p φ),
        ← ofTestFunctionₗ_apply p φ]
      exact norm_ofTestFunctionₗ_affineCoordMulTest_le hΩ p q a φ).fromCompletion

/-- Evaluation of `affineCoordMulL` on embedded test functions. -/
@[simp] theorem affineCoordMulL_ofTestFunctionₗ (hΩ : Bornology.IsBounded (Ω : Set E))
    (p : ℕ) (q a : E) (φ : 𝓓(Ω, ℝ)) :
    affineCoordMulL hΩ p q a (ofTestFunctionₗ p φ) =
      ofTestFunctionₗ p (affineCoordMulTest Ω q a φ) := by
  simp only [affineCoordMulL, ofTestFunctionₗ_apply, ContinuousLinearMap.fromCompletion_apply_coe,
    LinearMap.mkContinuous_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ContinuousLinearMap.coe_coe, PrePolySobolev.ofPre_toPre]

/-- Norm bound for `affineCoordMulL` on `H^p_0(Ω)`. -/
theorem norm_affineCoordMulL_le (hΩ : Bornology.IsBounded (Ω : Set E)) (p : ℕ) (q a : E)
    (u : PolySobolevH0 Ω p) :
    ‖affineCoordMulL hΩ p q a u‖ ≤
      (p + 2 : ℝ) * (2 * Metric.diam (insert a (Ω : Set E)) + 3 * (p : ℝ) + 2) * ‖q‖ * ‖u‖ :=
  u.induction_on (isClosed_le (by fun_prop) (by fun_prop)) fun φ ↦ by
    rw [affineCoordMulL_ofTestFunctionₗ]
    exact norm_ofTestFunctionₗ_affineCoordMulTest_le hΩ p q a φ

/-- Forgetful embeddings `toLowerLeL` commute with `affineCoordMulL`. -/
theorem toLowerLeL_affineCoordMulL (hΩ : Bornology.IsBounded (Ω : Set E)) {r p : ℕ} (h : r ≤ p)
    (q a : E) (u : PolySobolevH0 Ω p) :
    toLowerLeL h (affineCoordMulL hΩ p q a u) = affineCoordMulL hΩ r q a (toLowerLeL h u) :=
  u.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ by simp

/-- One-step forgetful embedding `toLowerL` commutes with `affineCoordMulL`. -/
theorem toLowerL_affineCoordMulL (hΩ : Bornology.IsBounded (Ω : Set E)) (r : ℕ) (q a : E)
    (u : PolySobolevH0 Ω (r + 1)) :
    toLowerL r (affineCoordMulL hΩ (r + 1) q a u) = affineCoordMulL hΩ r q a (toLowerL r u) :=
  u.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ by simp

/-- Product rule for `partialDerivL` applied to `affineCoordMulL`:
`∂_v (M_ℓ u) = M_ℓ (∂_v u) + ⟪q, v⟫_ℝ • toLowerL r u`. -/
theorem partialDerivL_affineCoordMulL (hΩ : Bornology.IsBounded (Ω : Set E)) (r : ℕ)
    (q a v : E) (u : PolySobolevH0 Ω (r + 1)) :
    partialDerivL v r (affineCoordMulL hΩ (r + 1) q a u) =
      affineCoordMulL hΩ r q a (partialDerivL v r u) + ⟪q, v⟫_ℝ • toLowerL r u :=
  u.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ by
    simp [lineDerivCLM_affineCoordMulTest]

/-- Product rule for `partialDerivLeL` applied to `affineCoordMulL`:
`∂_v (M_ℓ u) = M_ℓ (∂_v u) + ⟪q, v⟫_ℝ • π_{r, p} u`. -/
theorem partialDerivLeL_affineCoordMulL (hΩ : Bornology.IsBounded (Ω : Set E)) {r p : ℕ}
    (hp : r + 1 ≤ p) (q a v : E) (u : PolySobolevH0 Ω p) :
    partialDerivLeL hp v (affineCoordMulL hΩ p q a u) = affineCoordMulL hΩ r q a
        (partialDerivLeL hp v u) + ⟪q, v⟫_ℝ • toLowerLeL (Nat.le_of_succ_le hp) u :=
  u.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ by
    simp [lineDerivCLM_affineCoordMulTest]

/-- Compatibility of `partialDerivLeL` with forgetful maps `toLowerLeL`. -/
@[simp] theorem toLowerLeL_partialDerivLeL {r k p : ℕ} (hrk : r ≤ k) (hkp : k + 1 ≤ p)
    (v : E) (u : PolySobolevH0 Ω p) : toLowerLeL hrk (partialDerivLeL hkp v u) =
      partialDerivLeL (Nat.le_trans (Nat.succ_le_succ hrk) hkp) v u :=
  u.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ by simp

/-- Independence of `energyForm` on `partialDerivLeL` from the intermediate Sobolev level. -/
theorem energyForm_partialDerivLeL_eq {s k₁ k₂ p : ℕ} (hs₁ : s ≤ k₁) (hs₂ : s ≤ k₂)
    (hk₁ : k₁ + 1 ≤ p) (hk₂ : k₂ + 1 ≤ p) (v : E) (u w : PolySobolevH0 Ω p) :
    energyForm hs₁ (partialDerivLeL hk₁ v u) (partialDerivLeL hk₁ v w) =
      energyForm hs₂ (partialDerivLeL hk₂ v u) (partialDerivLeL hk₂ v w) :=
  u.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦
    w.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun ψ ↦ by simp

/-- Self-adjointness of `affineCoordMulL` with respect to the `L²` energy form `energyForm 0`. -/
theorem energyForm_zero_affineCoordMulL (hΩ : Bornology.IsBounded (Ω : Set E)) (p : ℕ)
    (q a : E) (u v : PolySobolevH0 Ω p) :
    energyForm (Nat.zero_le p) (affineCoordMulL hΩ p q a u) v =
      energyForm (Nat.zero_le p) u (affineCoordMulL hΩ p q a v) :=
  u.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦
    v.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun ψ ↦ by
      simp only [affineCoordMulL_ofTestFunctionₗ, energyForm_ofTestFunctionₗ,
        polyharmonicTestForm_eq_integral_mul_negIteratedLaplacian, negIteratedLaplacian_zero,
        affineCoordMulTest_apply]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; ring)

/-- Vanishing of `affineCoordMulL` for the zero direction vector. -/
@[simp] theorem affineCoordMulL_zero_left (hΩ : Bornology.IsBounded (Ω : Set E)) (p : ℕ) (a : E)
    (u : PolySobolevH0 Ω p) : affineCoordMulL hΩ p 0 a u = 0 :=
  u.induction_on (isClosed_eq (by fun_prop) continuous_const) fun φ ↦ by
    simp [affineCoordMulTest_zero_left]

/-- Additivity of `affineCoordMulL` in the direction vector `q`. -/
theorem affineCoordMulL_add_left (hΩ : Bornology.IsBounded (Ω : Set E)) (p : ℕ) (q₁ q₂ a : E)
    (u : PolySobolevH0 Ω p) : affineCoordMulL hΩ p (q₁ + q₂) a u =
      affineCoordMulL hΩ p q₁ a u + affineCoordMulL hΩ p q₂ a u :=
  u.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ by
    simp [affineCoordMulTest_add_left]

/-- Scalar homogeneity of `affineCoordMulL` in the direction vector `q`. -/
theorem affineCoordMulL_smul_left (hΩ : Bornology.IsBounded (Ω : Set E)) (p : ℕ) (c : ℝ)
    (q a : E) (u : PolySobolevH0 Ω p) :
    affineCoordMulL hΩ p (c • q) a u = c • affineCoordMulL hΩ p q a u :=
  u.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ by
    simp [affineCoordMulTest_smul_left]

/-- Negation in the direction vector `q` for `affineCoordMulL`. -/
theorem affineCoordMulL_neg_left (hΩ : Bornology.IsBounded (Ω : Set E)) (p : ℕ) (q a : E)
    (u : PolySobolevH0 Ω p) : affineCoordMulL hΩ p (-q) a u = -affineCoordMulL hΩ p q a u := by
  simpa using affineCoordMulL_smul_left hΩ p (-1) q a u

/-- Subtraction in the direction vector `q` for `affineCoordMulL`. -/
theorem affineCoordMulL_sub_left (hΩ : Bornology.IsBounded (Ω : Set E)) (p : ℕ) (q₁ q₂ a : E)
    (u : PolySobolevH0 Ω p) : affineCoordMulL hΩ p (q₁ - q₂) a u =
      affineCoordMulL hΩ p q₁ a u - affineCoordMulL hΩ p q₂ a u := by
  rw [sub_eq_add_neg, affineCoordMulL_add_left, affineCoordMulL_neg_left, sub_eq_add_neg]

/-- Finite-sum linearity of `affineCoordMulL` in the direction vector `q`. -/
theorem affineCoordMulL_sum {ι : Type*} (hΩ : Bornology.IsBounded (Ω : Set E)) (p : ℕ)
    (s : Finset ι) (f : ι → E) (a : E) (u : PolySobolevH0 Ω p) :
    affineCoordMulL hΩ p (∑ i ∈ s, f i) a u = ∑ i ∈ s, affineCoordMulL hΩ p (f i) a u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, affineCoordMulL_add_left, ih, Finset.sum_insert hi]

/-- Basepoint shift decomposition: `M_{⟪q, · - a⟫} u = M_{⟪q, ·⟫} u - ⟪q, a⟫_ℝ • u`. -/
theorem affineCoordMulL_sub_origin (hΩ : Bornology.IsBounded (Ω : Set E)) (p : ℕ) (q a : E)
    (u : PolySobolevH0 Ω p) :
    affineCoordMulL hΩ p q a u = affineCoordMulL hΩ p q 0 u - ⟪q, a⟫_ℝ • u :=
  u.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ by
    rw [affineCoordMulL_ofTestFunctionₗ, affineCoordMulTest_sub_origin, map_sub, map_smul,
      affineCoordMulL_ofTestFunctionₗ]

/-- Continuity of `q ↦ affineCoordMulL hΩ p q a u` from `E` to `H^p_0(Ω)`. -/
theorem continuous_affineCoordMulL_left (hΩ : Bornology.IsBounded (Ω : Set E)) (p : ℕ) (a : E)
    (u : PolySobolevH0 Ω p) : Continuous (fun q : E ↦ affineCoordMulL hΩ p q a u) :=
  ({ toFun := fun q ↦ affineCoordMulL hΩ p q a u
     map_add' := fun q₁ q₂ ↦ affineCoordMulL_add_left hΩ p q₁ q₂ a u
     map_smul' := fun c q ↦ by simp [affineCoordMulL_smul_left] } :
      E →ₗ[ℝ] PolySobolevH0 Ω p).continuous_of_finiteDimensional

/-! ### 5. Extended Polyharmonic Commutator Identities on `H^p_0(Ω)` -/

/-- **Order-`1` polyharmonic commutator identity on `H^p_0(Ω)`** (`p ≥ 1`):
`B₁(M_ℓ u, M_ℓ u) - B₁(u, M_ℓ² u) = ‖q‖² B₀(u, u)`. -/
theorem energyForm_one_affineCoordMulL_sub (hΩ : Bornology.IsBounded (Ω : Set E)) {p : ℕ}
    (hp : 1 ≤ p) (q a : E) (u : PolySobolevH0 Ω p) :
    energyForm hp (affineCoordMulL hΩ p q a u) (affineCoordMulL hΩ p q a u) -
        energyForm hp u (affineCoordMulL hΩ p q a (affineCoordMulL hΩ p q a u)) =
      ‖q‖ ^ 2 * energyForm (Nat.zero_le p) u u :=
  u.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ by
    simpa only [affineCoordMulL_ofTestFunctionₗ, energyForm_ofTestFunctionₗ] using
      polyharmonicTestForm_one_affineCoordMulTest_sub q a φ

/-- **Higher-order polyharmonic commutator identity on `H^p_0(Ω)`** (`2 ≤ r ≤ p`):
`B_r(M_ℓ u, M_ℓ u) - B_r(u, M_ℓ² u) = r ‖q‖² B_{r-1}(u, u) + 2 r (r - 1) B_{r-2}(∂_q u, ∂_q u)`. -/
theorem energyForm_affineCoordMulL_sub (hΩ : Bornology.IsBounded (Ω : Set E)) {r p : ℕ}
    (hr : 2 ≤ r) (hrp : r ≤ p) (q a : E) (u : PolySobolevH0 Ω p) :
    energyForm hrp (affineCoordMulL hΩ p q a u) (affineCoordMulL hΩ p q a u) -
        energyForm hrp u (affineCoordMulL hΩ p q a (affineCoordMulL hΩ p q a u)) =
      (r : ℝ) * ‖q‖ ^ 2 * energyForm (by omega : r - 1 ≤ p) u u + 2 * (r : ℝ) * ((r : ℝ) - 1) *
        energyForm (le_refl (r - 2)) (partialDerivLeL (by omega : (r - 2) + 1 ≤ p) q u)
          (partialDerivLeL (by omega : (r - 2) + 1 ≤ p) q u) :=
  u.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ by
    simpa only [affineCoordMulL_ofTestFunctionₗ, partialDerivLeL_ofTestFunctionₗ,
      energyForm_ofTestFunctionₗ] using polyharmonicTestForm_affineCoordMulTest_sub hr q a φ

/-- **Mixed Dirichlet–derivative commutator identity on `H^p_0(Ω)`** (`p ≥ 2`):
`2 B₁(M_ℓ u, ∂_q u) = -‖q‖² B₁(u, u) - 2 B₀(∂_q u, ∂_q u)`. -/
theorem two_mul_energyForm_one_affineCoordMulL_partialDerivL
    (hΩ : Bornology.IsBounded (Ω : Set E)) {p : ℕ} (hp : 2 ≤ p) (q a : E) (u : PolySobolevH0 Ω p) :
    2 * energyForm (le_refl 1) (toLowerLeL (by omega : 1 ≤ p) (affineCoordMulL hΩ p q a u))
          (partialDerivLeL hp q u) = -(‖q‖ ^ 2 * energyForm (by omega : 1 ≤ p) u u) -
        2 * energyForm (Nat.zero_le 1) (partialDerivLeL hp q u) (partialDerivLeL hp q u) :=
  u.induction_on (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ by
    simpa only [affineCoordMulL_ofTestFunctionₗ, toLowerLeL_ofTestFunctionₗ,
      partialDerivLeL_ofTestFunctionₗ, energyForm_ofTestFunctionₗ] using
        two_mul_polyharmonicTestForm_one_affineCoordMulTest_lineDerivCLM q a φ

/-- Orthonormal-basis trace of the order-`1` commutator identity on `H^p_0(Ω)` (`p ≥ 1`):
`∑ i, (B₁(M_{b_i} u, M_{b_i} u) - B₁(u, M_{b_i}² u)) = (dim E) B₀(u, u)`. -/
theorem sum_energyForm_one_affineCoordMulL_sub {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (hΩ : Bornology.IsBounded (Ω : Set E)) {p : ℕ} (hp : 1 ≤ p)
    (a : E) (u : PolySobolevH0 Ω p) :
    ∑ i : ι, (energyForm hp (affineCoordMulL hΩ p (b i) a u) (affineCoordMulL hΩ p (b i) a u) -
        energyForm hp u (affineCoordMulL hΩ p (b i) a (affineCoordMulL hΩ p (b i) a u))) =
      (Module.finrank ℝ E : ℝ) * energyForm (Nat.zero_le p) u u := by
  have hcard : (Fintype.card ι : ℝ) = (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast (Module.finrank_eq_card_basis b.toBasis).symm
  simp_rw [energyForm_one_affineCoordMulL_sub hΩ hp _ a u, b.orthonormal.norm_eq_one, one_pow,
    one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]

/-- Orthonormal-basis trace of the higher-order commutator identity on `H^p_0(Ω)` (`2 ≤ r ≤ p`):
`∑ i, (B_r(M_{b_i} u, M_{b_i} u) - B_r(u, M_{b_i}² u)) = r (2r + dim E - 2) B_{r-1}(u, u)`. -/
theorem sum_energyForm_affineCoordMulL_sub {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (hΩ : Bornology.IsBounded (Ω : Set E)) {r p : ℕ}
    (hr : 2 ≤ r) (hrp : r ≤ p) (a : E) (u : PolySobolevH0 Ω p) :
    ∑ i : ι, (energyForm hrp (affineCoordMulL hΩ p (b i) a u) (affineCoordMulL hΩ p (b i) a u) -
        energyForm hrp u (affineCoordMulL hΩ p (b i) a (affineCoordMulL hΩ p (b i) a u))) =
      (r : ℝ) * (2 * (r : ℝ) + (Module.finrank ℝ E : ℝ) - 2) *
        energyForm (by omega : r - 1 ≤ p) u u := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hcard : (Fintype.card ι : ℝ) = (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast (Module.finrank_eq_card_basis b.toBasis).symm
  simp_rw [energyForm_affineCoordMulL_sub hΩ hr hrp _ a u, b.orthonormal.norm_eq_one, one_pow,
    mul_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum]
  rw [sum_energyForm_partialDerivLeL b (le_refl (s + 2 - 2)) (by omega : (s + 2 - 2) + 1 ≤ p) u u,
    hcard, show energyForm (Nat.le_trans (Nat.succ_le_succ (le_refl s)) (by omega : s + 1 ≤ p))
      u u = energyForm (by omega : s + 2 - 1 ≤ p) u u from rfl]; push_cast; ring
end PolySobolevH0
end BoundedExtension

end PaperLib.PDE
