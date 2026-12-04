/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.InnerProductSpace.OperatorTikhonov
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

import PaperLib.Analysis.Convex.HessianTaylor
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Levenberg–Marquardt Steps, Local Error Bounds, and Quadratic Convergence

Coordinate-free Levenberg–Marquardt (LM) steps via operator-level Tikhonov regularization
(`ContinuousLinearMap.tikhonovOp`), local error bounds
`PaperLib.Optimization.IsLocalErrorBoundOn`, algebraic equivalence with perturbed Newton steps for
invertible Jacobians, local error bounds near nonsingular zeros of $C^2$ maps, finite-dimensional
quadratic convergence under the quadratic damping law $\mu_k = \mu_0 \|f(x_k)\|^2$
(Kanzow–Yamashita–Fukushima), and concrete 2D nonsingular, non-isolated manifold, and scalar
quadratic sharpness witnesses.

## Main declarations

* `PaperLib.Optimization.opLmStep`, `PaperLib.Optimization.levenbergMarquardtStep`,
  `PaperLib.Optimization.lmIter`, `PaperLib.Optimization.IsLocalErrorBoundOn`,
  `PaperLib.Optimization.HasFDerivAt.levenbergMarquardtStep_eq`: LM step, iteration sequence, and
  local error bound predicate with definitional and evaluation API.
* `PaperLib.Optimization.opLmStep_eq_neg_inverse_comp_adjoint`,
  `PaperLib.Optimization.opLmStep_eq_pnm_of_isInvertible`,
  `PaperLib.Optimization.levenbergMarquardtStep_eq_pnm_of_isInvertible`,
  `PaperLib.Optimization.isInvertible_fderiv_on_ball`,
  `PaperLib.Optimization.isLocalErrorBoundOn_of_isInvertible_fderiv`:
  normal-operator formula, LM-as-pNM reduction, Jacobian invertibility on a ball, and local error
  bound near a nonsingular zero.
* `PaperLib.Optimization.exists_lm_oneStep_bounds`,
  `PaperLib.Optimization.exists_ball_lm_quadratic_convergence`,
  `PaperLib.Optimization.exists_ball_lm_quadratic_convergence_of_isClosed`: single-step two-sided
  LM bounds and Kanzow–Yamashita–Fukushima quadratic convergence of LM with
  $\mu_k = \mu_0 \|f(x_k)\|^2$ under a local error bound on finite-dimensional real inner product
  spaces.
* `PaperLib.Optimization.exists_nonsingular_finTwo_localErrorBound_and_lm_quadratic_convergence`,
  `PaperLib.Optimization.exists_manifold_finTwo_localErrorBound_and_lm_quadratic_convergence`,
  `PaperLib.Optimization.not_isLocalErrorBoundOn_sq`,
  `PaperLib.Optimization.abs_lmIter_sq_ge_half_mul`,
  `PaperLib.Optimization.not_exists_ball_lm_quadratic_sq`: concrete 2D nonsingular and non-isolated
  manifold witnesses and scalar $x \mapsto x^2$ sharpness counterexample.

## References

- C. Kanzow, N. Yamashita, and M. Fukushima, *Levenberg–Marquardt methods with strong local
  convergence properties for solving nonlinear equations with convex constraints*,
  J. Comput. Appl. Math. 172 (2004), 375–397, `doi:10.1016/j.cam.2004.02.013`.
- N. Yamashita and M. Fukushima, *On the rate of convergence of the Levenberg–Marquardt method*,
  Computing Suppl. 15 (2001), 239–249, `doi:10.1007/978-3-7091-6217-0_18`.
- J.-Y. Fan and Y.-X. Yuan, *On the quadratic convergence of the Levenberg–Marquardt method
  without nonsingularity assumption*, Computing 74 (2005), 23–39,
  `doi:10.1007/s00607-004-0083-1`.
- J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed.,
  Springer (2006), `doi:10.1007/978-0-387-40065-5`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace PaperLib.Optimization

/-! ### 1. Levenberg–Marquardt step, iteration, and local error bound -/

section Defs

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Linearized Levenberg–Marquardt step `-(J† J + μ I)⁻¹ J† y` for a bounded linear operator
`J : E →L[ℝ] F`, damping parameter `μ : ℝ`, and residual `y : F`, defined via
`ContinuousLinearMap.tikhonovOp` for `0 < μ` and `0` for `μ ≤ 0`. -/
@[expose] def opLmStep (J : E →L[ℝ] F) (μ : ℝ) (y : F) : E :=
  if h : 0 < μ then -J.tikhonovOp h y else 0

/-- Definitional formula for `PaperLib.Optimization.opLmStep`. -/
theorem opLmStep_def (J : E →L[ℝ] F) (μ : ℝ) (y : F) :
    opLmStep J μ y = if h : 0 < μ then -J.tikhonovOp h y else 0 := rfl

/-- Evaluation of `PaperLib.Optimization.opLmStep` when `0 < μ`. -/
theorem opLmStep_of_pos (J : E →L[ℝ] F) {μ : ℝ} (hμ : 0 < μ) (y : F) :
    opLmStep J μ y = -J.tikhonovOp hμ y := by simp [opLmStep_def, hμ]

/-- Evaluation of `PaperLib.Optimization.opLmStep` when `μ ≤ 0`. -/
theorem opLmStep_of_nonpos (J : E →L[ℝ] F) {μ : ℝ} (hμ : μ ≤ 0) (y : F) :
    opLmStep J μ y = 0 := by simp [opLmStep_def, not_lt.mpr hμ]

@[simp, grind =]
theorem opLmStep_zero_right (J : E →L[ℝ] F) (μ : ℝ) : opLmStep J μ 0 = 0 := by
  by_cases hμ : 0 < μ
  · simp [opLmStep_of_pos J hμ]
  · simp [opLmStep_of_nonpos J (not_lt.mp hμ)]

@[simp, grind =]
theorem opLmStep_zero_param (J : E →L[ℝ] F) (y : F) : opLmStep J 0 y = 0 :=
  opLmStep_of_nonpos J le_rfl y

@[simp, grind =]
theorem opLmStep_zero_op (μ : ℝ) (y : F) : opLmStep (0 : E →L[ℝ] F) μ y = 0 := by
  by_cases hμ : 0 < μ
  · rw [opLmStep_of_pos _ hμ]
    have h0 : (0 : E →L[ℝ] F).tikhonovOp hμ y = 0 := by
      symm; rw [ContinuousLinearMap.eq_tikhonovOp_iff_normal_eq,
        ContinuousLinearMap.tikhonovNormalOp_apply]; simp
    simp [h0]
  · simp [opLmStep_of_nonpos _ (not_lt.mp hμ)]

/-- Linearity sign symmetry of `PaperLib.Optimization.opLmStep` in its target argument. -/
theorem opLmStep_neg_right (J : E →L[ℝ] F) (μ : ℝ) (y : F) :
    opLmStep J μ (-y) = -opLmStep J μ y := by
  by_cases hμ : 0 < μ
  · simp [opLmStep_of_pos J hμ]
  · simp [opLmStep_of_nonpos J (not_lt.mp hμ)]

/-- Nonlinear Levenberg–Marquardt step `opLmStep (fderiv ℝ f x) μ (f x)` of `f : E → F` at `x : E`
with damping parameter `μ : ℝ`. -/
@[expose] def levenbergMarquardtStep (f : E → F) (μ : ℝ) (x : E) : E :=
  opLmStep (fderiv ℝ f x) μ (f x)

/-- Definitional formula for `PaperLib.Optimization.levenbergMarquardtStep`. -/
theorem levenbergMarquardtStep_def (f : E → F) (μ : ℝ) (x : E) :
    levenbergMarquardtStep f μ x = opLmStep (fderiv ℝ f x) μ (f x) := rfl

@[simp, grind =]
theorem levenbergMarquardtStep_zero_fun (μ : ℝ) (x : E) :
    levenbergMarquardtStep (0 : E → F) μ x = 0 := by simp [levenbergMarquardtStep_def]

/-- Every zero of `f` has vanishing Levenberg–Marquardt step. -/
theorem levenbergMarquardtStep_of_eq_zero {f : E → F} {x : E} (hx : f x = 0) (μ : ℝ) :
    levenbergMarquardtStep f μ x = 0 := by simp [levenbergMarquardtStep_def, hx]

/-- Evaluation of `PaperLib.Optimization.levenbergMarquardtStep` when `μ ≤ 0`. -/
theorem levenbergMarquardtStep_of_nonpos (f : E → F) {μ : ℝ} (hμ : μ ≤ 0) (x : E) :
    levenbergMarquardtStep f μ x = 0 := opLmStep_of_nonpos (fderiv ℝ f x) hμ (f x)

/-- Levenberg–Marquardt iteration sequence `x_{k+1} = x_k + levenbergMarquardtStep f (μFun x_k) x_k`
generated from `x₀ : E` with state-dependent damping schedule `μFun : E → ℝ`. -/
@[expose] def lmIter (f : E → F) (μFun : E → ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => let x := lmIter f μFun x₀ k; x + levenbergMarquardtStep f (μFun x) x

/-- Definitional characterization of `PaperLib.Optimization.lmIter` as iterated
Levenberg–Marquardt updates. -/
theorem lmIter_def (f : E → F) (μFun : E → ℝ) (x₀ : E) (k : ℕ) :
    lmIter f μFun x₀ k = (fun x ↦ x + levenbergMarquardtStep f (μFun x) x)^[k] x₀ := by
  induction k with | zero => rfl | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact congrArg (fun x ↦ x + levenbergMarquardtStep f (μFun x) x) ih

@[simp, grind =]
theorem lmIter_zero (f : E → F) (μFun : E → ℝ) (x₀ : E) : lmIter f μFun x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem lmIter_succ (f : E → F) (μFun : E → ℝ) (x₀ : E) (k : ℕ) :
    lmIter f μFun x₀ (k + 1) =
      lmIter f μFun x₀ k +
        levenbergMarquardtStep f (μFun (lmIter f μFun x₀ k)) (lmIter f μFun x₀ k) := rfl

@[simp, grind =]
theorem lmIter_zero_fun (μFun : E → ℝ) (x₀ : E) (k : ℕ) :
    lmIter (0 : E → F) μFun x₀ k = x₀ := by
  induction k with | zero => rfl | succ k ih => simp [ih]

/-- Starting `lmIter` at a zero `x₀` of `f` produces the constant sequence `x₀`. -/
theorem lmIter_of_eq_zero {f : E → F} {x₀ : E} (hx₀ : f x₀ = 0) (μFun : E → ℝ) (k : ℕ) :
    lmIter f μFun x₀ k = x₀ := by
  induction k with | zero => rfl | succ k ih => simp [ih, levenbergMarquardtStep_of_eq_zero hx₀]

end Defs

/-- Evaluation of `PaperLib.Optimization.levenbergMarquardtStep` when `f` has Fréchet derivative
`J` at `x`. -/
theorem HasFDerivAt.levenbergMarquardtStep_eq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {f : E → F} {J : E →L[ℝ] F} {x : E} (hf : HasFDerivAt f J x) (μ : ℝ) :
    levenbergMarquardtStep f μ x = opLmStep J μ (f x) := by
  rw [levenbergMarquardtStep_def, hf.fderiv]

section ErrorBoundDef

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- **Local error bound condition**: `f : E → F` satisfies a local error bound on `U : Set E`
relative to `XStar : Set E` with constant `c > 0` when `XStar` is nonempty and
`Metric.infDist x XStar ≤ c * ‖f x‖` for every `x ∈ U`. -/
@[expose] def IsLocalErrorBoundOn (f : E → F) (XStar U : Set E) (c : ℝ) : Prop :=
  0 < c ∧ XStar.Nonempty ∧ ∀ x ∈ U, Metric.infDist x XStar ≤ c * ‖f x‖

/-- Definitional equality for `PaperLib.Optimization.IsLocalErrorBoundOn`. -/
theorem isLocalErrorBoundOn_def (f : E → F) (XStar U : Set E) (c : ℝ) :
    IsLocalErrorBoundOn f XStar U c =
      (0 < c ∧ XStar.Nonempty ∧ ∀ x ∈ U, Metric.infDist x XStar ≤ c * ‖f x‖) := rfl

@[grind =] theorem isLocalErrorBoundOn_iff {f : E → F} {XStar U : Set E} {c : ℝ} :
    IsLocalErrorBoundOn f XStar U c ↔
      0 < c ∧ XStar.Nonempty ∧ ∀ x ∈ U, Metric.infDist x XStar ≤ c * ‖f x‖ := Iff.rfl

/-- Positivity of the error-bound constant `c` under `IsLocalErrorBoundOn`. -/
theorem IsLocalErrorBoundOn.c_pos {f : E → F} {XStar U : Set E} {c : ℝ}
    (h : IsLocalErrorBoundOn f XStar U c) : 0 < c := h.1

/-- Nonemptiness of `XStar` under `IsLocalErrorBoundOn`. -/
theorem IsLocalErrorBoundOn.nonempty {f : E → F} {XStar U : Set E} {c : ℝ}
    (h : IsLocalErrorBoundOn f XStar U c) : XStar.Nonempty := h.2.1

/-- Pointwise distance bound `Metric.infDist x XStar ≤ c * ‖f x‖` for `x ∈ U`. -/
theorem IsLocalErrorBoundOn.infDist_le {f : E → F} {XStar U : Set E} {c : ℝ}
    (h : IsLocalErrorBoundOn f XStar U c) {x : E} (hx : x ∈ U) :
    Metric.infDist x XStar ≤ c * ‖f x‖ := h.2.2 x hx

/-- Domain monotonicity of `IsLocalErrorBoundOn`. -/
theorem IsLocalErrorBoundOn.mono {f : E → F} {XStar U V : Set E} {c : ℝ}
    (h : IsLocalErrorBoundOn f XStar U c) (hVU : V ⊆ U) : IsLocalErrorBoundOn f XStar V c :=
  ⟨h.1, h.2.1, fun x hx ↦ h.2.2 x (hVU hx)⟩

/-- Constant monotonicity of `IsLocalErrorBoundOn`. -/
theorem IsLocalErrorBoundOn.of_le {f : E → F} {XStar U : Set E} {c₁ c₂ : ℝ}
    (h : IsLocalErrorBoundOn f XStar U c₁) (hle : c₁ ≤ c₂) : IsLocalErrorBoundOn f XStar U c₂ :=
  ⟨h.1.trans_le hle, h.2.1, fun x hx ↦
    (h.2.2 x hx).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg (f x)))⟩

end ErrorBoundDef

/-! ### 2. LM-as-pNM equivalence and local error bound from nonsingular Jacobian -/

section PNMAndNonsingular

section PNM

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Invertibility of the Tikhonov normal operator `J† J + μ I` for `0 < μ`. -/
theorem isInvertible_tikhonovNormalOp (J : E →L[ℝ] F) {μ : ℝ} (hμ : 0 < μ) :
    (J.tikhonovNormalOp μ).IsInvertible :=
  ⟨J.tikhonovNormalEquiv hμ, J.coe_tikhonovNormalEquiv hμ⟩

/-- Normal-equation inverse characterization of `opLmStep`: for `0 < μ`,
`opLmStep J μ y = -((J.adjoint.comp J + μ • ContinuousLinearMap.id ℝ E).inverse.comp J.adjoint) y`.
-/
theorem opLmStep_eq_neg_inverse_comp_adjoint (J : E →L[ℝ] F) {μ : ℝ} (hμ : 0 < μ) (y : F) :
    opLmStep J μ y =
      -((J.adjoint.comp J + μ • ContinuousLinearMap.id ℝ E).inverse.comp J.adjoint) y := by
  have he : (J.tikhonovNormalEquiv hμ : E →L[ℝ] E) =
      J.adjoint.comp J + μ • ContinuousLinearMap.id ℝ E := by
    rw [J.coe_tikhonovNormalEquiv hμ, J.tikhonovNormalOp_def]; rfl
  rw [opLmStep_of_pos J hμ, ContinuousLinearMap.tikhonovOp_apply, ContinuousLinearMap.comp_apply,
    ← he, ContinuousLinearMap.inverse_equiv]
  rfl

/-- If `J : E →L[ℝ] F` is invertible, then its Hilbert-space adjoint `J.adjoint : F →L[ℝ] E` is
invertible with inverse `J.inverse.adjoint`. -/
theorem isInvertible_adjoint_of_isInvertible {J : E →L[ℝ] F} (hJ : J.IsInvertible) :
    J.adjoint.IsInvertible ∧ J.adjoint.inverse = J.inverse.adjoint := by
  have h1 : J.adjoint.comp J.inverse.adjoint = ContinuousLinearMap.id ℝ E := by
    rw [← ContinuousLinearMap.adjoint_comp, hJ.inverse_comp_self, ContinuousLinearMap.adjoint_id]
  have h2 : J.inverse.adjoint.comp J.adjoint = ContinuousLinearMap.id ℝ F := by
    rw [← ContinuousLinearMap.adjoint_comp, hJ.self_comp_inverse, ContinuousLinearMap.adjoint_id]
  exact ⟨ContinuousLinearMap.IsInvertible.of_inverse h1 h2, ContinuousLinearMap.inverse_eq h1 h2⟩

/-- **LM-as-pNM equivalence**: if `J : E →L[ℝ] F` is invertible and `0 < μ`, then
`J + μ • J.adjoint.inverse` is invertible and
`opLmStep J μ y = -(J + μ • J.adjoint.inverse).inverse y`. -/
theorem opLmStep_eq_pnm_of_isInvertible {J : E →L[ℝ] F} (hJ : J.IsInvertible) {μ : ℝ}
    (hμ : 0 < μ) (y : F) :
    (J + μ • J.adjoint.inverse).IsInvertible ∧
      opLmStep J μ y = -(J + μ • J.adjoint.inverse).inverse y := by
  obtain ⟨hJadj, -⟩ := isInvertible_adjoint_of_isInvertible hJ
  let N : E →L[ℝ] E := J.tikhonovNormalOp μ
  have hN : N.IsInvertible := isInvertible_tikhonovNormalOp J hμ
  let P : E →L[ℝ] F := J + μ • J.adjoint.inverse
  let Q : F →L[ℝ] E := N.inverse.comp J.adjoint
  have hJP : J.adjoint.comp P = N := by
    dsimp [P, N]
    rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul, hJadj.self_comp_inverse,
      ContinuousLinearMap.tikhonovNormalOp_def]
    rfl
  have hP_fact : J.adjoint.inverse.comp N = P := by
    rw [← hJP, ← ContinuousLinearMap.comp_assoc, hJadj.inverse_comp_self,
      ContinuousLinearMap.id_comp]
  have hPQ : P.comp Q = ContinuousLinearMap.id ℝ F := by
    rw [← hP_fact, ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc N,
      hN.self_comp_inverse, ContinuousLinearMap.id_comp, hJadj.inverse_comp_self]
  have hQP : Q.comp P = ContinuousLinearMap.id ℝ E := by
    rw [show Q.comp P = N.inverse.comp (J.adjoint.comp P) by rfl, hJP, hN.inverse_comp_self]
  refine ⟨ContinuousLinearMap.IsInvertible.of_inverse hPQ hQP, ?_⟩
  rw [opLmStep_eq_neg_inverse_comp_adjoint J hμ y, ContinuousLinearMap.inverse_eq hPQ hQP]
  simp [Q, N, ContinuousLinearMap.tikhonovNormalOp_def]

/-- **Nonlinear LM-as-pNM equivalence**: if `fderiv ℝ f x` is invertible and `0 < μ`, then
`fderiv ℝ f x + μ • (fderiv ℝ f x).adjoint.inverse` is invertible and
`levenbergMarquardtStep f μ x = -(fderiv ℝ f x + μ • (fderiv ℝ f x).adjoint.inverse).inverse (f x)`.
-/
theorem levenbergMarquardtStep_eq_pnm_of_isInvertible {f : E → F} {x : E}
    (hJ : (fderiv ℝ f x).IsInvertible) {μ : ℝ} (hμ : 0 < μ) :
    (fderiv ℝ f x + μ • (fderiv ℝ f x).adjoint.inverse).IsInvertible ∧
      levenbergMarquardtStep f μ x =
        -(fderiv ℝ f x + μ • (fderiv ℝ f x).adjoint.inverse).inverse (f x) :=
  opLmStep_eq_pnm_of_isInvertible hJ hμ (f x)

end PNM

section Nonsingular

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma inv_norm_pos_of_lt {L : E →L[ℝ] F} {m M R : ℝ}
    (hm : ‖L.inverse‖⁻¹ / 2 = m) (hM0 : 0 ≤ M) (hR : 0 < R) (hMR : M * R / 2 < m) :
    0 < m ∧ 0 < ‖L.inverse‖ := by
  have hm_pos : 0 < m := lt_of_le_of_lt (by positivity) hMR
  refine ⟨hm_pos, ?_⟩
  by_contra hle
  have h0 : ‖L.inverse‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
  rw [h0, inv_zero, zero_div] at hm; linarith

/-- **Invertibility persistence on a ball**: if `f` is `C^2` on `B_R(x*)`, `Df(x*)` is invertible
with `m = ‖Df(x*)⁻¹‖⁻¹ / 2`, `‖D²f(z)‖ ≤ M` on `B_R(x*)`, and `M * R / 2 < m`, then `Df(x)` is
invertible for every `x ∈ B_R(x*)`. -/
theorem isInvertible_fderiv_on_ball [CompleteSpace E] {f : E → F} {xStar : E} {R m M : ℝ}
    (hR : 0 < R) (hf : ContDiffOn ℝ 2 f (Metric.ball xStar R))
    (hinv : (fderiv ℝ f xStar).IsInvertible) (hm : ‖(fderiv ℝ f xStar).inverse‖⁻¹ / 2 = m)
    (hM : ∀ z ∈ Metric.ball xStar R, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M)
    (hMR : M * R / 2 < m) {x : E} (hx : x ∈ Metric.ball xStar R) :
    (fderiv ℝ f x).IsInvertible := by
  have hxStar_mem : xStar ∈ Metric.ball xStar R := Metric.mem_ball_self hR
  have hM0 : 0 ≤ M := (norm_nonneg (fderiv ℝ (fderiv ℝ f) xStar)).trans (hM xStar hxStar_mem)
  obtain ⟨-, hinv_norm_pos⟩ := inv_norm_pos_of_lt hm hM0 hR hMR
  have hf1 : ∀ z ∈ Metric.ball xStar R, DifferentiableAt ℝ (fderiv ℝ f) z := fun z hz ↦
    ((hf.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have hdiff : ‖fderiv ℝ f x - fderiv ℝ f xStar‖ ≤ M * R :=
    (Convex.norm_image_sub_le_of_norm_fderiv_le hf1 hM (convex_ball xStar R) hxStar_mem hx).trans
      (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using (Metric.mem_ball.mp hx).le) hM0)
  have hmul_lt : ‖(fderiv ℝ f xStar).inverse‖ * ‖fderiv ℝ f x - fderiv ℝ f xStar‖ < 1 :=
    (mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)).trans_lt <|
      (mul_lt_mul_of_pos_left (by linarith) hinv_norm_pos).trans_eq
        (mul_inv_cancel₀ hinv_norm_pos.ne')
  exact hinv.of_mul_norm_sub_lt le_rfl hmul_lt

/-- **Local error bound from a nonsingular Jacobian**: if `x* ∈ XStar`, `f(x*) = 0`, `f` is
`C^2` on `B_R(x*)` with `R > 0`, `Df(x*)` is invertible with `m = ‖Df(x*)⁻¹‖⁻¹ / 2`,
`‖D²f(z)‖ ≤ M` on `B_R(x*)`, and `M * R / 2 < m`, then `f` satisfies `IsLocalErrorBoundOn` on
`B_R(x*)` relative to `XStar` with constant `(m - M * R / 2)⁻¹`. -/
theorem isLocalErrorBoundOn_of_isInvertible_fderiv [CompleteSpace F] {f : E → F} {XStar : Set E}
    {xStar : E} {R m M : ℝ} (hxStar : xStar ∈ XStar) (hfxStar : f xStar = 0)
    (hR : 0 < R) (hf : ContDiffOn ℝ 2 f (Metric.ball xStar R))
    (hinv : (fderiv ℝ f xStar).IsInvertible) (hm : ‖(fderiv ℝ f xStar).inverse‖⁻¹ / 2 = m)
    (hM : ∀ z ∈ Metric.ball xStar R, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M)
    (hMR : M * R / 2 < m) :
    IsLocalErrorBoundOn f XStar (Metric.ball xStar R) (m - M * R / 2)⁻¹ := by
  have hxStar_mem : xStar ∈ Metric.ball xStar R := Metric.mem_ball_self hR
  have hM0 : 0 ≤ M := (norm_nonneg (fderiv ℝ (fderiv ℝ f) xStar)).trans (hM xStar hxStar_mem)
  obtain ⟨hm_pos, hinv_norm_pos⟩ := inv_norm_pos_of_lt hm hM0 hR hMR
  have hden_pos : 0 < m - M * R / 2 := sub_pos.mpr hMR
  have hlower : ∀ v : E, 2 * m * ‖v‖ ≤ ‖fderiv ℝ f xStar v‖ := fun v ↦ by
    rw [show 2 * m = ‖(fderiv ℝ f xStar).inverse‖⁻¹ by linarith, inv_mul_le_iff₀ hinv_norm_pos]
    calc ‖v‖ = ‖(fderiv ℝ f xStar).inverse (fderiv ℝ f xStar v)‖ := by rw [hinv.inverse_apply_self]
      _ ≤ ‖(fderiv ℝ f xStar).inverse‖ * ‖fderiv ℝ f xStar v‖ := ContinuousLinearMap.le_opNorm _ _
  refine ⟨inv_pos.mpr hden_pos, ⟨xStar, hxStar⟩, fun x hx ↦ ?_⟩
  have htay : ‖f x - fderiv ℝ f xStar (x - xStar)‖ ≤ (M / 2) * ‖x - xStar‖ ^ 2 := by
    simpa [Convex.taylorRemainder_def, hfxStar] using Convex.norm_taylorRemainder_le_of_convex
      Metric.isOpen_ball hf (convex_ball xStar R) Subset.rfl hM hx hxStar_mem
  have hrev : ‖fderiv ℝ f xStar (x - xStar)‖ - ‖f x - fderiv ℝ f xStar (x - xStar)‖ ≤ ‖f x‖ := by
    have htri : ‖fderiv ℝ f xStar (x - xStar)‖ ≤ ‖f x‖ + ‖f x - fderiv ℝ f xStar (x - xStar)‖ :=
      (by congr 1; abel : ‖fderiv ℝ f xStar (x - xStar)‖ =
        ‖f x - (f x - fderiv ℝ f xStar (x - xStar))‖).trans_le (norm_sub_le _ _)
    linarith
  have hx_lt : ‖x - xStar‖ < R := by simpa [dist_eq_norm] using Metric.mem_ball.mp hx
  have hMR_le : M * ‖x - xStar‖ ≤ M * R := mul_le_mul_of_nonneg_left hx_lt.le hM0
  have hfx_ge : (m - M * R / 2) * ‖x - xStar‖ ≤ ‖f x‖ := by
    have hlo := hlower (x - xStar)
    have h1 : (2 * m - M / 2 * ‖x - xStar‖) * ‖x - xStar‖ ≤ ‖f x‖ := by nlinarith
    exact (mul_le_mul_of_nonneg_right (by linarith : m - M * R / 2 ≤ 2 * m - M / 2 * ‖x - xStar‖)
      (norm_nonneg _)).trans h1
  exact (Metric.infDist_le_dist_of_mem hxStar).trans
    ((dist_eq_norm x xStar).le.trans ((le_inv_mul_iff₀ hden_pos).mpr (by linarith)))

end Nonsingular

end PNMAndNonsingular

/-! ### 3. Kanzow–Yamashita–Fukushima quadratic convergence under local error bound -/

section QuadraticConvergence

private lemma exists_fderiv_and_hessian_bounds_on_closedBall {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {xStar : E} {R : ℝ}
    (hR : 0 < R) (hf : ContDiffOn ℝ 2 f (Metric.ball xStar R)) :
    ∃ L₁ L₂ : ℝ, 0 ≤ L₁ ∧ 0 ≤ L₂ ∧
      (∀ z ∈ Metric.closedBall xStar (R / 2), ‖fderiv ℝ f z‖ ≤ L₁) ∧
      (∀ z ∈ Metric.closedBall xStar (R / 2), ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ L₂) := by
  let K : Set E := Metric.closedBall xStar (R / 2)
  have hKR : K ⊆ Metric.ball xStar R := Metric.closedBall_subset_ball (by linarith)
  have hcont1 : ContinuousOn (fun z ↦ ‖fderiv ℝ f z‖) K :=
    ((hf.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by norm_num)).mono hKR).norm
  have hcont2 : ContinuousOn (fun z ↦ ‖fderiv ℝ (fderiv ℝ f) z‖) K :=
    continuous_norm.comp_continuousOn fun z hz ↦
      (((hf.contDiffAt (Metric.isOpen_ball.mem_nhds (hKR hz))).fderiv_right (m := 1)
        (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hK_ne : K.Nonempty := ⟨xStar, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨z₁, -, hmax1⟩ := (isCompact_closedBall xStar (R / 2)).exists_isMaxOn hK_ne hcont1
  obtain ⟨z₂, -, hmax2⟩ := (isCompact_closedBall xStar (R / 2)).exists_isMaxOn hK_ne hcont2
  exact ⟨‖fderiv ℝ f z₁‖, ‖fderiv ℝ (fderiv ℝ f) z₂‖, norm_nonneg (fderiv ℝ f z₁),
    norm_nonneg (fderiv ℝ (fderiv ℝ f) z₂), fun z hz ↦ hmax1 hz, fun z hz ↦ hmax2 hz⟩

private lemma eq_zero_of_mem_closure_ball {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {XStar : Set E} {xStar y : E} {R : ℝ}
    (hf : ContDiffOn ℝ 2 f (Metric.ball xStar R)) (hXStar : ∀ z ∈ XStar, f z = 0)
    (hy_cl : y ∈ closure XStar) (hyR : y ∈ Metric.ball xStar R) : f y = 0 := by
  have hfcont := hf.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hyR)
  have : NeBot (𝓝[XStar] y) := mem_closure_iff_nhdsWithin_neBot.mp hy_cl
  exact tendsto_nhds_unique (hfcont.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' ((eventually_nhdsWithin_of_forall hXStar).mono fun _ h ↦ h.symm))

private lemma lm_oneStep_errorBound {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {f : E → F} {XStar : Set E} {xStar : E} {R c μ₀ L₁ L₂ : ℝ}
    (hxStar : xStar ∈ XStar) (hXStar : ∀ z ∈ XStar, f z = 0) (hR : 0 < R)
    (hf : ContDiffOn ℝ 2 f (Metric.ball xStar R))
    (heb : IsLocalErrorBoundOn f XStar (Metric.ball xStar R) c)
    (hμ₀ : 0 < μ₀) (hL₁ : ∀ z ∈ Metric.closedBall xStar (R / 2), ‖fderiv ℝ f z‖ ≤ L₁)
    (hL₂ : ∀ z ∈ Metric.closedBall xStar (R / 2), ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ L₂)
    {x : E} (hx : x ∈ Metric.ball xStar (R / 4)) :
    let d := levenbergMarquardtStep f (μ₀ * ‖f x‖ ^ 2) x
    ‖d‖ ≤ c * Real.sqrt (L₂ ^ 2 / (4 * μ₀) + L₁ ^ 2) * Metric.infDist x XStar ∧
      ‖f x + fderiv ℝ f x d‖ ≤
        Real.sqrt (L₂ ^ 2 / 4 + μ₀ * L₁ ^ 2) * Metric.infDist x XStar ^ 2 := by
  classical
  let K : Set E := Metric.closedBall xStar (R / 2)
  have hKR : K ⊆ Metric.ball xStar R := Metric.closedBall_subset_ball (by linarith)
  have hxR : x ∈ Metric.ball xStar R := Metric.ball_subset_ball (by linarith) hx
  have hxK : x ∈ K :=
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))) hx
  let δ : ℝ := Metric.infDist x XStar
  let C₁ : ℝ := Real.sqrt (L₂ ^ 2 / 4 + μ₀ * L₁ ^ 2)
  let C₂ : ℝ := c * Real.sqrt (L₂ ^ 2 / (4 * μ₀) + L₁ ^ 2)
  by_cases hfx0 : f x = 0
  · have hzero : levenbergMarquardtStep f 0 x = 0 := levenbergMarquardtStep_of_eq_zero hfx0 0
    dsimp only
    simp [hfx0, hzero, mul_nonneg, Metric.infDist_nonneg, Real.sqrt_nonneg, heb.c_pos.le]
  · have hμ : 0 < μ₀ * ‖f x‖ ^ 2 := mul_pos hμ₀ (pow_pos (norm_pos_iff.mpr hfx0) 2)
    obtain ⟨y, hy_cl, hy_dist⟩ := Metric.exists_mem_closure_infDist_eq_dist heb.nonempty x
    have hy_ball : y ∈ Metric.ball xStar (R / 2) := by
      have hdx : dist x xStar < R / 4 := Metric.mem_ball.mp hx
      have hδx : δ ≤ dist x xStar := Metric.infDist_le_dist_of_mem hxStar
      rw [Metric.mem_ball]
      calc dist y xStar ≤ dist y x + dist x xStar := dist_triangle y x xStar
        _ = δ + dist x xStar := by dsimp [δ]; rw [dist_comm y x, hy_dist]
        _ < R / 2 := by linarith
    have hyK : y ∈ K := Metric.ball_subset_closedBall hy_ball
    have hfy0 : f y = 0 := eq_zero_of_mem_closure_ball hf hXStar hy_cl (hKR hyK)
    have hlip : ‖f x‖ ≤ L₁ * δ := by
      have hf1 : ∀ z ∈ K, DifferentiableAt ℝ f z := fun z hz ↦
        (hf.differentiableOn (by norm_num)).differentiableAt (Metric.isOpen_ball.mem_nhds (hKR hz))
      have hsub := Convex.norm_image_sub_le_of_norm_fderiv_le hf1 hL₁
        (convex_closedBall xStar (R / 2)) hyK hxK
      rwa [hfy0, sub_zero, ← dist_eq_norm, ← hy_dist] at hsub
    have hδ_pos : 0 < δ := by
      by_contra hle
      have hδ0 : δ = 0 := le_antisymm (not_lt.mp hle) Metric.infDist_nonneg
      rw [hδ0, mul_zero] at hlip
      exact hfx0 (norm_eq_zero.mp (le_antisymm hlip (norm_nonneg _)))
    have htay : ‖fderiv ℝ f x (x - y) - f x‖ ≤ (L₂ / 2) * δ ^ 2 := by
      have hb := Convex.norm_taylorRemainder_le_of_convex Metric.isOpen_ball hf
        (convex_closedBall xStar (R / 2)) hKR hL₂ hyK hxK
      have heq : Convex.taylorRemainder f y x = fderiv ℝ f x (x - y) - f x := by
        rw [Convex.taylorRemainder_def, hfy0, zero_sub, ← neg_sub x y, map_neg]; abel
      calc ‖fderiv ℝ f x (x - y) - f x‖ ≤ (L₂ / 2) * ‖y - x‖ ^ 2 := by rwa [← heq]
        _ = (L₂ / 2) * δ ^ 2 := by rw [norm_sub_rev y x]; dsimp [δ]; rw [← dist_eq_norm, hy_dist]
    let J := fderiv ℝ f x; let g₀ := J.tikhonovOp hμ (f x)
    let d := levenbergMarquardtStep f (μ₀ * ‖f x‖ ^ 2) x
    have hd_eq : d = -g₀ := by
      dsimp [d, g₀, J]; rw [levenbergMarquardtStep_def, opLmStep_of_pos _ hμ]
    have hopt := J.tikhonovQuadObjective_tikhonovOp_le hμ (f x) (x - y)
    rw [ContinuousLinearMap.tikhonovQuadObjective_def,
      ContinuousLinearMap.tikhonovQuadObjective_def] at hopt
    have hres_eq : ‖J g₀ - f x‖ = ‖f x + J d‖ := by
      rw [hd_eq, map_neg, norm_sub_rev, add_comm]; congr 1; abel
    have hxy_norm : ‖x - y‖ = δ := by dsimp [δ]; rw [← dist_eq_norm, hy_dist]
    let A : ℝ := L₂ ^ 2 / 4 + μ₀ * L₁ ^ 2
    have hquad : ‖f x + J d‖ ^ 2 + (μ₀ * ‖f x‖ ^ 2) * ‖d‖ ^ 2 ≤ A * δ ^ 4 := by
      rw [← hres_eq, ← show ‖g₀‖ = ‖d‖ by rw [hd_eq, norm_neg]]
      exact hopt.trans <| (add_le_add (pow_le_pow_left₀ (norm_nonneg _) htay 2)
        (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hlip 2) hμ₀.le)
          (by rw [hxy_norm]) (sq_nonneg _) (by positivity))).trans_eq (by dsimp [A]; ring)
    have hres_le : ‖f x + J d‖ ≤ C₁ * δ ^ 2 := le_of_sq_le_sq (by
      have h1 : ‖f x + J d‖ ^ 2 ≤ A * δ ^ 4 := by
        linarith [mul_nonneg (by positivity : 0 ≤ μ₀ * ‖f x‖ ^ 2) (sq_nonneg ‖d‖)]
      exact h1.trans_eq (by dsimp [C₁]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring))
      (by positivity)
    have hstep_le : ‖d‖ ≤ C₂ * δ := by
      refine le_of_sq_le_sq ?_
        (mul_nonneg (mul_nonneg heb.c_pos.le (Real.sqrt_nonneg _)) Metric.infDist_nonneg)
      have hc2 : 0 < c ^ 2 := pow_pos heb.c_pos 2
      have h1 : δ ^ 2 / c ^ 2 ≤ ‖f x‖ ^ 2 := (div_le_iff₀' hc2).mpr
        ((pow_le_pow_left₀ Metric.infDist_nonneg (heb.infDist_le hxR) 2).trans_eq (mul_pow _ _ _))
      have hμ_low : (μ₀ / c ^ 2) * δ ^ 2 ≤ μ₀ * ‖f x‖ ^ 2 :=
        (by ring : (μ₀ / c ^ 2) * δ ^ 2 = μ₀ * (δ ^ 2 / c ^ 2)).trans_le
          (mul_le_mul_of_nonneg_left h1 hμ₀.le)
      have h2 : (μ₀ / c ^ 2) * δ ^ 2 * ‖d‖ ^ 2 ≤ A * δ ^ 4 :=
        (mul_le_mul_of_nonneg_right hμ_low (sq_nonneg ‖d‖)).trans
          (by linarith [sq_nonneg ‖f x + J d‖])
      refine ((le_div_iff₀' (by positivity)).mpr h2).trans_eq ?_
      dsimp [C₂, A]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hμ₀.ne', heb.c_pos.ne', hδ_pos.ne']
    exact ⟨hstep_le, hres_le⟩

private lemma lm_quadratic_step_of_ball {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {f : E → F} {XStar : Set E} {xStar : E}
    {R c μ₀ L₁ L₂ r : ℝ} (hxStar : xStar ∈ XStar) (hXStar : ∀ z ∈ XStar, f z = 0) (hR : 0 < R)
    (hf : ContDiffOn ℝ 2 f (Metric.ball xStar R))
    (heb : IsLocalErrorBoundOn f XStar (Metric.ball xStar R) c) (hμ₀ : 0 < μ₀)
    (hL₂0 : 0 ≤ L₂) (hL₁ : ∀ z ∈ Metric.closedBall xStar (R / 2), ‖fderiv ℝ f z‖ ≤ L₁)
    (hL₂ : ∀ z ∈ Metric.closedBall xStar (R / 2), ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ L₂)
    (hr_mul : (1 + 2 * (c * Real.sqrt (L₂ ^ 2 / (4 * μ₀) + L₁ ^ 2))) * r ≤ R / 4)
    {x₀ : E} (k : ℕ) :
    let x := lmIter f (fun z ↦ μ₀ * ‖f z‖ ^ 2) x₀
    let C₁ := Real.sqrt (L₂ ^ 2 / 4 + μ₀ * L₁ ^ 2)
    let C₂ := c * Real.sqrt (L₂ ^ 2 / (4 * μ₀) + L₁ ^ 2)
    x k ∈ Metric.ball xStar (R / 4) → Metric.infDist (x k) XStar ≤ r →
      ‖x (k + 1) - x k‖ ≤ C₂ * Metric.infDist (x k) XStar ∧
        Metric.infDist (x (k + 1)) XStar ≤
          c * (C₁ + L₂ / 2 * C₂ ^ 2) * Metric.infDist (x k) XStar ^ 2 := by
  intro x C₁ C₂ hxk hδk_le
  have hC₂0 : 0 ≤ C₂ := mul_nonneg heb.c_pos.le (Real.sqrt_nonneg _)
  have hK_sub : Metric.closedBall xStar (R / 2) ⊆ Metric.ball xStar R :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨hstep_le, hres_le⟩ := lm_oneStep_errorBound hxStar hXStar hR hf heb hμ₀ hL₁ hL₂ hxk
  have hstep_r : ‖x (k + 1) - x k‖ ≤ C₂ * Metric.infDist (x k) XStar := by
    simpa [x, lmIter_succ, C₂] using hstep_le
  have hstep_R4 : ‖x (k + 1) - x k‖ ≤ R / 4 :=
    hstep_r.trans ((mul_le_mul_of_nonneg_left hδk_le hC₂0).trans (by nlinarith))
  have hxk_K : x k ∈ Metric.closedBall xStar (R / 2) :=
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))) hxk
  have hxk1_K : x (k + 1) ∈ Metric.closedBall xStar (R / 2) := Metric.ball_subset_closedBall <| by
    rw [Metric.mem_ball]
    calc dist (x (k + 1)) xStar ≤ ‖x (k + 1) - x k‖ + dist (x k) xStar := by
          rw [← dist_eq_norm]; exact dist_triangle _ _ _
      _ < R / 4 + R / 4 := add_lt_add_of_le_of_lt hstep_R4 (Metric.mem_ball.mp hxk)
      _ = R / 2 := by ring
  have htay : ‖f (x (k + 1)) - f (x k) - fderiv ℝ f (x k) (x (k + 1) - x k)‖ ≤
      (L₂ / 2) * ‖x (k + 1) - x k‖ ^ 2 := by
    simpa [Convex.taylorRemainder_def] using Convex.norm_taylorRemainder_le_of_convex
      Metric.isOpen_ball hf (convex_closedBall xStar (R / 2)) hK_sub hL₂ hxk1_K hxk_K
  have hfk1 : ‖f (x (k + 1))‖ ≤ (C₁ + L₂ / 2 * C₂ ^ 2) * Metric.infDist (x k) XStar ^ 2 := by
    have hlin : f (x (k + 1)) = (f (x k) + fderiv ℝ f (x k) (x (k + 1) - x k)) +
        (f (x (k + 1)) - f (x k) - fderiv ℝ f (x k) (x (k + 1) - x k)) := by abel
    have hres_k : ‖f (x k) + fderiv ℝ f (x k) (x (k + 1) - x k)‖ ≤
        C₁ * Metric.infDist (x k) XStar ^ 2 := by simpa [x, lmIter_succ, C₁] using hres_le
    calc ‖f (x (k + 1))‖
        ≤ ‖f (x k) + fderiv ℝ f (x k) (x (k + 1) - x k)‖ +
            ‖f (x (k + 1)) - f (x k) - fderiv ℝ f (x k) (x (k + 1) - x k)‖ := by
          nth_rw 1 [hlin]; exact norm_add_le _ _
      _ ≤ C₁ * Metric.infDist (x k) XStar ^ 2 +
            (L₂ / 2) * (C₂ * Metric.infDist (x k) XStar) ^ 2 :=
          add_le_add hres_k (htay.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hstep_r 2) (by positivity)))
      _ = (C₁ + L₂ / 2 * C₂ ^ 2) * Metric.infDist (x k) XStar ^ 2 := by ring
  refine ⟨hstep_r, (heb.infDist_le (hK_sub hxk1_K)).trans <|
    (mul_le_mul_of_nonneg_left hfk1 heb.c_pos.le).trans_eq (by ring)⟩

/-- **Single-step Levenberg–Marquardt bounds under a local error bound**: under the hypotheses
of `exists_ball_lm_quadratic_convergence`, there exist constants `C₂, Kq, c_d, r_δ > 0` such that
at every `x ∈ Metric.ball xStar (R / 4)` with `Metric.infDist x XStar ≤ r_δ`, the LM step `d`
with `μ(x) = μ₀ * ‖f x‖ ^ 2` satisfies `c_d * δ ≤ ‖d‖ ≤ C₂ * δ`, `x + d ∈ Metric.ball xStar
(R / 2)`, and `Metric.infDist (x + d) XStar ≤ Kq * δ ^ 2`, where `δ = Metric.infDist x XStar`. -/
theorem exists_lm_oneStep_bounds {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {f : E → F} {XStar : Set E} {xStar : E} {R c μ₀ : ℝ}
    (hxStar : xStar ∈ XStar) (hXStar : ∀ z ∈ XStar, f z = 0) (hR : 0 < R)
    (hf : ContDiffOn ℝ 2 f (Metric.ball xStar R))
    (heb : IsLocalErrorBoundOn f XStar (Metric.ball xStar R) c) (hμ₀ : 0 < μ₀) :
    ∃ C₂ > 0, ∃ Kq > 0, ∃ c_d > 0, ∃ r_δ > 0,
      ∀ x ∈ Metric.ball xStar (R / 4), Metric.infDist x XStar ≤ r_δ →
        let d := levenbergMarquardtStep f (μ₀ * ‖f x‖ ^ 2) x
        c_d * Metric.infDist x XStar ≤ ‖d‖ ∧
        ‖d‖ ≤ C₂ * Metric.infDist x XStar ∧
        x + d ∈ Metric.ball xStar (R / 2) ∧
        Metric.infDist (x + d) XStar ≤ Kq * Metric.infDist x XStar ^ 2 := by
  obtain ⟨L₁₀, L₂, -, hL₂0, hL₁₀, hL₂⟩ :=
    exists_fderiv_and_hessian_bounds_on_closedBall hR hf
  let L₁ : ℝ := max L₁₀ 1
  have hL₁_ge1 : (1 : ℝ) ≤ L₁ := le_max_right _ _
  have hL₁_pos : 0 < L₁ := lt_of_lt_of_le zero_lt_one hL₁_ge1
  have hL₁ : ∀ z ∈ Metric.closedBall xStar (R / 2), ‖fderiv ℝ f z‖ ≤ L₁ :=
    fun z hz ↦ (hL₁₀ z hz).trans (le_max_left _ _)
  let C₁ : ℝ := Real.sqrt (L₂ ^ 2 / 4 + μ₀ * L₁ ^ 2)
  let C₂ : ℝ := c * Real.sqrt (L₂ ^ 2 / (4 * μ₀) + L₁ ^ 2)
  let Kq : ℝ := c * (C₁ + L₂ / 2 * C₂ ^ 2)
  let c_d : ℝ := 1 / (2 * c * L₁)
  have hc_pos : 0 < c := heb.c_pos
  have hC₁_pos : 0 < C₁ := Real.sqrt_pos.mpr (by positivity)
  have hC₂_pos : 0 < C₂ := mul_pos hc_pos (Real.sqrt_pos.mpr (by positivity))
  have hKq_pos : 0 < Kq := mul_pos hc_pos (by positivity)
  have hcd_pos : 0 < c_d := by positivity
  let r_δ : ℝ := min (R / (4 * C₂)) (1 / (2 * c * C₁))
  have hr_δ_pos : 0 < r_δ := lt_min (by positivity) (by positivity)
  refine ⟨C₂, hC₂_pos, Kq, hKq_pos, c_d, hcd_pos, r_δ, hr_δ_pos, fun x hx hδ_le ↦ ?_⟩
  let δ : ℝ := Metric.infDist x XStar
  let d : E := levenbergMarquardtStep f (μ₀ * ‖f x‖ ^ 2) x
  obtain ⟨hstep_le, hres_le⟩ := lm_oneStep_errorBound hxStar hXStar hR hf heb hμ₀ hL₁ hL₂ hx
  have hstep_le' : ‖d‖ ≤ C₂ * δ := hstep_le
  have hres_le' : ‖f x + fderiv ℝ f x d‖ ≤ C₁ * δ ^ 2 := hres_le
  have hxR : x ∈ Metric.ball xStar R := Metric.ball_subset_ball (by linarith) hx
  have hxK : x ∈ Metric.closedBall xStar (R / 2) :=
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))) hx
  have hδ_C₂ : C₂ * δ ≤ R / 4 := by
    have h1 : δ ≤ R / (4 * C₂) := hδ_le.trans (min_le_left _ _)
    calc C₂ * δ ≤ C₂ * (R / (4 * C₂)) := mul_le_mul_of_nonneg_left h1 hC₂_pos.le
      _ = R / 4 := by field_simp [hC₂_pos.ne']
  have hxd_R2 : x + d ∈ Metric.ball xStar (R / 2) := by
    rw [Metric.mem_ball]
    calc dist (x + d) xStar ≤ ‖d‖ + dist x xStar := by
          rw [dist_eq_norm, dist_eq_norm, show x + d - xStar = d + (x - xStar) by abel]
          exact norm_add_le _ _
      _ < R / 4 + R / 4 := add_lt_add_of_le_of_lt (hstep_le'.trans hδ_C₂) (Metric.mem_ball.mp hx)
      _ = R / 2 := by ring
  have hxd_K : x + d ∈ Metric.closedBall xStar (R / 2) := Metric.ball_subset_closedBall hxd_R2
  have hK_sub : Metric.closedBall xStar (R / 2) ⊆ Metric.ball xStar R :=
    Metric.closedBall_subset_ball (by linarith)
  have htay : ‖f (x + d) - f x - fderiv ℝ f x d‖ ≤ (L₂ / 2) * ‖d‖ ^ 2 := by
    simpa [Convex.taylorRemainder_def, add_sub_cancel_left] using
      Convex.norm_taylorRemainder_le_of_convex Metric.isOpen_ball hf
        (convex_closedBall xStar (R / 2)) hK_sub hL₂ hxd_K hxK
  have hfx_next : ‖f (x + d)‖ ≤ (C₁ + L₂ / 2 * C₂ ^ 2) * δ ^ 2 := by
    have hlin : f (x + d) = (f x + fderiv ℝ f x d) + (f (x + d) - f x - fderiv ℝ f x d) := by abel
    calc ‖f (x + d)‖
        ≤ ‖f x + fderiv ℝ f x d‖ + ‖f (x + d) - f x - fderiv ℝ f x d‖ := by
          nth_rw 1 [hlin]; exact norm_add_le _ _
      _ ≤ C₁ * δ ^ 2 + (L₂ / 2) * (C₂ * δ) ^ 2 :=
          add_le_add hres_le' (htay.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hstep_le' 2) (by positivity)))
      _ = (C₁ + L₂ / 2 * C₂ ^ 2) * δ ^ 2 := by ring
  have hinf_next : Metric.infDist (x + d) XStar ≤ Kq * δ ^ 2 :=
    (heb.infDist_le (hK_sub hxd_K)).trans <|
      (mul_le_mul_of_nonneg_left hfx_next hc_pos.le).trans_eq (by dsimp [Kq]; ring)
  have hlow_d : c_d * δ ≤ ‖d‖ := by
    have hC₁δ : C₁ * δ ≤ 1 / (2 * c) := by
      have h1 : δ ≤ 1 / (2 * c * C₁) := hδ_le.trans (min_le_right _ _)
      calc C₁ * δ ≤ C₁ * (1 / (2 * c * C₁)) := mul_le_mul_of_nonneg_left h1 hC₁_pos.le
        _ = 1 / (2 * c) := by field_simp [hC₁_pos.ne', hc_pos.ne']
    have hfx_ge : c⁻¹ * δ ≤ ‖f x‖ := (inv_mul_le_iff₀ hc_pos).mpr (heb.infDist_le hxR)
    have htri : ‖f x‖ ≤ ‖f x + fderiv ℝ f x d‖ + ‖fderiv ℝ f x d‖ := by
      have h1 : f x = (f x + fderiv ℝ f x d) - fderiv ℝ f x d := by abel
      calc ‖f x‖ = ‖(f x + fderiv ℝ f x d) - fderiv ℝ f x d‖ := congrArg norm h1
        _ ≤ ‖f x + fderiv ℝ f x d‖ + ‖fderiv ℝ f x d‖ := norm_sub_le _ _
    have hJd_ge : (1 / (2 * c)) * δ ≤ ‖fderiv ℝ f x d‖ := by
      have h1 : c⁻¹ * δ - C₁ * δ ^ 2 ≤ ‖fderiv ℝ f x d‖ := by linarith
      have h2 : (1 / (2 * c)) * δ ≤ c⁻¹ * δ - C₁ * δ ^ 2 := by
        have hsub : (1 / (2 * c) : ℝ) ≤ c⁻¹ - C₁ * δ := by
          rw [one_div] at hC₁δ ⊢; linarith [show (c : ℝ)⁻¹ - (2 * c)⁻¹ = (2 * c)⁻¹ by
            field_simp [hc_pos.ne']; ring]
        calc (1 / (2 * c)) * δ ≤ (c⁻¹ - C₁ * δ) * δ :=
              mul_le_mul_of_nonneg_right hsub Metric.infDist_nonneg
          _ = c⁻¹ * δ - C₁ * δ ^ 2 := by ring
      exact h2.trans h1
    have hJd_le : ‖fderiv ℝ f x d‖ ≤ L₁ * ‖d‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hL₁ x hxK)
        (norm_nonneg _))
    calc c_d * δ = (1 / (2 * c) * δ) / L₁ := by dsimp [c_d]; ring
      _ ≤ ‖fderiv ℝ f x d‖ / L₁ := div_le_div_of_nonneg_right hJd_ge hL₁_pos.le
      _ ≤ (L₁ * ‖d‖) / L₁ := div_le_div_of_nonneg_right hJd_le hL₁_pos.le
      _ = ‖d‖ := by field_simp [hL₁_pos.ne']
  exact ⟨hlow_d, hstep_le', hxd_R2, hinf_next⟩

private lemma lm_tail_dist_le {E : Type*} [NormedAddCommGroup E] {x : ℕ → E} {xLim : E}
    {δ : ℕ → ℝ} {C₂ : ℝ} (hC₂ : 0 ≤ C₂) (hxLim : Tendsto x atTop (𝓝 xLim))
    (hstep : ∀ j : ℕ, ‖x (j + 1) - x j‖ ≤ C₂ * δ j) (hδ_nonneg : ∀ j : ℕ, 0 ≤ δ j)
    (hδ_shift : ∀ k m : ℕ, δ (k + m) ≤ (1 / 2 : ℝ) ^ m * δ k) (k : ℕ) :
    ‖x (k + 1) - xLim‖ ≤ 2 * C₂ * δ (k + 1) := by
  have hsum : ∀ m : ℕ, ‖x (k + 1) - x (k + 1 + m)‖ ≤ 2 * C₂ * δ (k + 1) := fun m ↦ by
    have htri : ‖x (k + 1) - x (k + 1 + m)‖ ≤
        ∑ i ∈ Finset.range m, ‖x (k + 1 + i + 1) - x (k + 1 + i)‖ := by
      induction m with
      | zero => simp
      | succ m ihm =>
          rw [Finset.sum_range_succ, ← Nat.add_assoc]
          exact ((by congr 1; abel : ‖x (k + 1) - x (k + 1 + m + 1)‖ =
            ‖(x (k + 1) - x (k + 1 + m)) - (x (k + 1 + m + 1) - x (k + 1 + m))‖).trans_le
            (norm_sub_le _ _)).trans (by gcongr)
    have hgeom : (∑ i ∈ Finset.range m, ‖x (k + 1 + i + 1) - x (k + 1 + i)‖) ≤
        ∑ i ∈ Finset.range m, (C₂ * δ (k + 1)) * (1 / 2 : ℝ) ^ i := Finset.sum_le_sum fun i _ ↦
      (hstep _).trans <| (mul_le_mul_of_nonneg_left (hδ_shift (k + 1) i) hC₂).trans_eq (by ring)
    have hgeom_sum : (∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i) ≤ 2 := by
      have hgs : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ n :=
        fun n ↦ by induction n with
          | zero => norm_num | succ n ihn => rw [Finset.sum_range_succ, ihn, pow_succ]; ring
      rw [hgs m]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m by positivity]
    calc ‖x (k + 1) - x (k + 1 + m)‖
        ≤ (C₂ * δ (k + 1)) * ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i := by
          rw [Finset.mul_sum]; exact htri.trans hgeom
      _ ≤ (C₂ * δ (k + 1)) * 2 :=
          mul_le_mul_of_nonneg_left hgeom_sum (mul_nonneg hC₂ (hδ_nonneg (k + 1)))
      _ = 2 * C₂ * δ (k + 1) := by ring
  have hshift : Tendsto (fun m ↦ x (k + 1 + m)) atTop (𝓝 xLim) :=
    ((tendsto_add_atTop_iff_nat (k + 1)).mpr hxLim).congr fun m ↦ congrArg x (Nat.add_comm m _)
  exact le_of_tendsto (by simpa only [dist_eq_norm] using
    (tendsto_const_nhds (x := x (k + 1))).dist hshift) (Eventually.of_forall hsum)

/-- **Kanzow–Yamashita–Fukushima quadratic convergence of Levenberg–Marquardt**: on
finite-dimensional real inner product spaces, if `f` is `C^2` on `B_R(x*)`, `x* ∈ XStar`,
`f` vanishes on `XStar`, and `f` satisfies a local error bound on `B_R(x*)` relative to `XStar`
with constant `c > 0`, then for every `μ₀ > 0` there exist `r ∈ (0, R]` and `Q > 0` such that
starting from any `x₀ ∈ B_r(x*)`, the LM iteration with damping `μ(x) = μ₀ * ‖f x‖ ^ 2` stays in
`B_R(x*)`, converges to a zero `xLim ∈ closure XStar ∩ B_R(x*)` of `f`, and satisfies both
`Metric.infDist (x (k + 1)) XStar ≤ Q * Metric.infDist (x k) XStar ^ 2` and
`‖x (k + 1) - xLim‖ ≤ Q * ‖x k - xLim‖ ^ 2` for all `k : ℕ`. -/
theorem exists_ball_lm_quadratic_convergence {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {f : E → F} {XStar : Set E} {xStar : E}
    {R c μ₀ : ℝ} (hxStar : xStar ∈ XStar) (hXStar : ∀ z ∈ XStar, f z = 0) (hR : 0 < R)
    (hf : ContDiffOn ℝ 2 f (Metric.ball xStar R))
    (heb : IsLocalErrorBoundOn f XStar (Metric.ball xStar R) c) (hμ₀ : 0 < μ₀) :
    ∃ r > 0, r ≤ R ∧ ∃ Q > 0, ∀ x₀ ∈ Metric.ball xStar r,
      let x := lmIter f (fun x ↦ μ₀ * ‖f x‖ ^ 2) x₀
      (∀ k : ℕ, x k ∈ Metric.ball xStar R) ∧
      ∃ xLim ∈ closure XStar ∩ Metric.ball xStar R,
        f xLim = 0 ∧
        Tendsto x atTop (𝓝 xLim) ∧
        (∀ k : ℕ, Metric.infDist (x (k + 1)) XStar ≤ Q * Metric.infDist (x k) XStar ^ 2) ∧
        (∀ k : ℕ, ‖x (k + 1) - xLim‖ ≤ Q * ‖x k - xLim‖ ^ 2) := by
  obtain ⟨L₁, L₂, -, hL₂0, hL₁, hL₂⟩ := exists_fderiv_and_hessian_bounds_on_closedBall hR hf
  let C₁ : ℝ := Real.sqrt (L₂ ^ 2 / 4 + μ₀ * L₁ ^ 2)
  let C₂ : ℝ := c * Real.sqrt (L₂ ^ 2 / (4 * μ₀) + L₁ ^ 2)
  let Kq : ℝ := c * (C₁ + L₂ / 2 * C₂ ^ 2)
  have hC₂0 : 0 ≤ C₂ := mul_nonneg heb.c_pos.le (Real.sqrt_nonneg _)
  have hKq0 : 0 ≤ Kq := mul_nonneg heb.c_pos.le (by positivity)
  let Q : ℝ := max 1 (max Kq (2 * C₂ * Kq))
  let r : ℝ := min (R / (4 * (1 + 2 * C₂))) (1 / (2 * (Kq + 1)))
  have hr_pos : 0 < r := lt_min (div_pos hR (by positivity)) (div_pos one_pos (by positivity))
  have hr_mul_C₂ : (1 + 2 * C₂) * r ≤ R / 4 := by
    have hpos : 0 < 1 + 2 * C₂ := by positivity
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hpos.le).trans_eq (by field_simp [hpos.ne'])
  have hr_mul_Kq : Kq * r ≤ 1 / 2 := by
    have hpos : 0 < Kq + 1 := by positivity
    exact (mul_le_mul (by linarith) (min_le_right _ _) hr_pos.le hpos.le).trans_eq
      (by field_simp [hpos.ne'])
  refine ⟨r, hr_pos, by nlinarith, Q, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x₀ hx₀ ↦ ?_⟩
  let x : ℕ → E := lmIter f (fun x ↦ μ₀ * ‖f x‖ ^ 2) x₀
  let δ : ℕ → ℝ := fun k ↦ Metric.infDist (x k) XStar
  have hδ₀_lt : δ 0 < r := (Metric.infDist_le_dist_of_mem hxStar).trans_lt (Metric.mem_ball.mp hx₀)
  have hball_of_disp : ∀ k, ‖x k - x₀‖ ≤ 2 * C₂ * (1 - (1 / 2 : ℝ) ^ k) * δ 0 →
      x k ∈ Metric.ball xStar (R / 4) := fun k hdisp ↦ by
    have hdisp_r : ‖x k - x₀‖ ≤ 2 * C₂ * r := hdisp.trans <|
      (mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_self 1 (by positivity)) (by positivity))
        hδ₀_lt.le Metric.infDist_nonneg (by positivity)).trans_eq (by ring)
    rw [Metric.mem_ball]
    calc dist (x k) xStar ≤ ‖x k - x₀‖ + dist x₀ xStar := by
          rw [← dist_eq_norm]; exact dist_triangle _ _ _
      _ < 2 * C₂ * r + r := add_lt_add_of_le_of_lt hdisp_r (Metric.mem_ball.mp hx₀)
      _ ≤ R / 4 := by linarith
  have hδ_le_r_of : ∀ k, δ k ≤ (1 / 2 : ℝ) ^ k * δ 0 → δ k ≤ r := fun k hpow ↦
    hpow.trans <| (mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) (by norm_num))
      Metric.infDist_nonneg).trans (by linarith)
  have hstep : ∀ k, x k ∈ Metric.ball xStar (R / 4) → δ k ≤ r →
      ‖x (k + 1) - x k‖ ≤ C₂ * δ k ∧ δ (k + 1) ≤ Kq * δ k ^ 2 := fun k ↦
    lm_quadratic_step_of_ball hxStar hXStar hR hf heb hμ₀ hL₂0 hL₁ hL₂ hr_mul_C₂ k
  have hinv : ∀ k : ℕ,
      ‖x k - x₀‖ ≤ 2 * C₂ * (1 - (1 / 2 : ℝ) ^ k) * δ 0 ∧ δ k ≤ (1 / 2 : ℝ) ^ k * δ 0 := fun k ↦ by
    induction k with | zero => simp [x] | succ k ih =>
      obtain ⟨hstep_k, hδk1_quad⟩ := hstep k (hball_of_disp k ih.1) (hδ_le_r_of k ih.2)
      have hdisp_k1 : ‖x (k + 1) - x₀‖ ≤ 2 * C₂ * (1 - (1 / 2 : ℝ) ^ (k + 1)) * δ 0 :=
        ((by
          rw [show x (k + 1) - x₀ = (x (k + 1) - x k) + (x k - x₀) by abel]
          exact norm_add_le _ _ :
          ‖x (k + 1) - x₀‖ ≤ ‖x (k + 1) - x k‖ + ‖x k - x₀‖).trans
          (add_le_add hstep_k ih.1)).trans <|
          (add_le_add (mul_le_mul_of_nonneg_left ih.2 hC₂0) le_rfl).trans_eq
            (by rw [pow_succ]; ring)
      have hhalf := (mul_le_mul_of_nonneg_left (hδ_le_r_of k ih.2) hKq0).trans hr_mul_Kq
      have hδk1_pow : δ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) * δ 0 :=
        ((hδk1_quad.trans_eq (by ring)).trans <|
          (mul_le_mul_of_nonneg_right hhalf Metric.infDist_nonneg).trans
            (mul_le_mul_of_nonneg_left ih.2 (by positivity))).trans_eq (by rw [pow_succ]; ring)
      exact ⟨hdisp_k1, hδk1_pow⟩
  have hball_R4 : ∀ k : ℕ, x k ∈ Metric.ball xStar (R / 4) := fun k ↦ hball_of_disp k (hinv k).1
  have hδ_le_r : ∀ k : ℕ, δ k ≤ r := fun k ↦ hδ_le_r_of k (hinv k).2
  have hstep_all : ∀ k : ℕ, ‖x (k + 1) - x k‖ ≤ C₂ * δ k ∧ δ (k + 1) ≤ Kq * δ k ^ 2 :=
    fun k ↦ hstep k (hball_R4 k) (hδ_le_r k)
  have hcauchy : CauchySeq x := cauchySeq_of_le_geometric (1 / 2 : ℝ) (C₂ * δ 0) (by norm_num)
    fun k ↦ by rw [dist_eq_norm, norm_sub_rev]; exact (hstep_all k).1.trans <|
      (mul_le_mul_of_nonneg_left (hinv k).2 hC₂0).trans_eq (by ring)
  obtain ⟨xLim, hxLim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hxLim_R : xLim ∈ Metric.ball xStar R := by
    have hR4 := le_of_tendsto (hxLim.dist tendsto_const_nhds)
      (Eventually.of_forall fun k ↦ (Metric.mem_ball.mp (hball_R4 k)).le)
    rw [Metric.mem_ball]; linarith
  have hxLim_cl : xLim ∈ closure XStar := (Metric.mem_closure_iff_infDist_zero heb.nonempty).mpr <|
    tendsto_nhds_unique ((Metric.continuous_infDist_pt XStar).continuousAt.tendsto.comp hxLim) <|
      squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun k ↦ (hinv k).2) <| by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (δ 0)
  have hfxLim : f xLim = 0 := eq_zero_of_mem_closure_ball hf hXStar hxLim_cl hxLim_R
  have hδ_shift : ∀ k m : ℕ, δ (k + m) ≤ (1 / 2 : ℝ) ^ m * δ k := fun k m ↦ by
    induction m with | zero => simp | succ m ih =>
      have hhalf := (mul_le_mul_of_nonneg_left (hδ_le_r (k + m)) hKq0).trans hr_mul_Kq
      calc δ (k + (m + 1)) ≤ (Kq * δ (k + m)) * δ (k + m) := by
            rw [← Nat.add_assoc]; exact (hstep_all (k + m)).2.trans_eq (by ring)
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * δ k) :=
            (mul_le_mul_of_nonneg_right hhalf Metric.infDist_nonneg).trans
              (mul_le_mul_of_nonneg_left ih (by positivity))
        _ = (1 / 2 : ℝ) ^ (m + 1) * δ k := by rw [pow_succ]; ring
  have htail := lm_tail_dist_le hC₂0 hxLim (fun j ↦ (hstep_all j).1)
    (fun _ ↦ Metric.infDist_nonneg) hδ_shift
  refine ⟨fun k ↦ Metric.ball_subset_ball (by linarith) (hball_R4 k),
    xLim, ⟨hxLim_cl, hxLim_R⟩, hfxLim, hxLim,
    fun k ↦ (hstep_all k).2.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg _)), fun k ↦ ?_⟩
  have hδ_le_norm : δ k ≤ ‖x k - xLim‖ := Metric.infDist_closure.symm.trans_le <|
    (Metric.infDist_le_dist_of_mem hxLim_cl).trans_eq (dist_eq_norm _ _)
  have h2C₂Kq_le_Q : 2 * C₂ * Kq ≤ Q := (le_max_right _ _).trans (le_max_right _ _)
  calc ‖x (k + 1) - xLim‖ ≤ 2 * C₂ * δ (k + 1) := htail k
    _ ≤ (2 * C₂ * Kq) * δ k ^ 2 :=
        (mul_le_mul_of_nonneg_left (hstep_all k).2 (by positivity)).trans_eq (by ring)
    _ ≤ Q * ‖x k - xLim‖ ^ 2 := by gcongr; exact Metric.infDist_nonneg

/-- Closed-solution-set specialization of `exists_ball_lm_quadratic_convergence`: when `XStar` is
closed, the limit point `xLim` lies in `XStar ∩ B_R(x*)`. -/
theorem exists_ball_lm_quadratic_convergence_of_isClosed {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {f : E → F} {XStar : Set E} {xStar : E}
    {R c μ₀ : ℝ} (hxStar : xStar ∈ XStar) (hclosed : IsClosed XStar)
    (hXStar : ∀ z ∈ XStar, f z = 0) (hR : 0 < R)
    (hf : ContDiffOn ℝ 2 f (Metric.ball xStar R))
    (heb : IsLocalErrorBoundOn f XStar (Metric.ball xStar R) c) (hμ₀ : 0 < μ₀) :
    ∃ r > 0, r ≤ R ∧ ∃ Q > 0, ∀ x₀ ∈ Metric.ball xStar r,
      let x := lmIter f (fun x ↦ μ₀ * ‖f x‖ ^ 2) x₀
      (∀ k : ℕ, x k ∈ Metric.ball xStar R) ∧
      ∃ xLim ∈ XStar ∩ Metric.ball xStar R, f xLim = 0 ∧ Tendsto x atTop (𝓝 xLim) ∧
        (∀ k : ℕ, Metric.infDist (x (k + 1)) XStar ≤ Q * Metric.infDist (x k) XStar ^ 2) ∧
        (∀ k : ℕ, ‖x (k + 1) - xLim‖ ≤ Q * ‖x k - xLim‖ ^ 2) := by
  obtain ⟨r, hr, hrR, Q, hQ, hconv⟩ :=
    exists_ball_lm_quadratic_convergence hxStar hXStar hR hf heb hμ₀
  refine ⟨r, hr, hrR, Q, hQ, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨hball, xLim, ⟨hxLim_cl, hxLim_R⟩, hfxLim, htend, hquad1, hquad2⟩ := hconv x₀ hx₀
  rw [hclosed.closure_eq] at hxLim_cl
  exact ⟨hball, xLim, ⟨hxLim_cl, hxLim_R⟩, hfxLim, htend, hquad1, hquad2⟩

end QuadraticConvergence

/-! ### 4. Concrete 2D witnesses and `x ↦ x²` sharpness counterexample -/

section Witnesses

private lemma norm_euclideanSingle_one {n : ℕ} (i : Fin n) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp

private lemma abs_euclideanProj_le {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    |EuclideanSpace.proj i x| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

/-- **Nonsingular 2D witness**: the nonlinear map `f(x₁, x₂) = (x₁ + x₂², x₂)` on
`EuclideanSpace ℝ (Fin 2)` vanishes at `0`, has invertible Jacobian `Df(0) = id` (`m = 1 / 2`)
and bounded second derivative `‖D²f(z)‖ ≤ 2`, satisfies `IsLocalErrorBoundOn f {0} (B_{1/4}(0)) 4`,
and exhibits local quadratic convergence of LM with `μ(x) = ‖f x‖²` on a ball around `0`. -/
theorem exists_nonsingular_finTwo_localErrorBound_and_lm_quadratic_convergence :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      (∀ x, (f x) 0 = x 0 + x 1 ^ 2 ∧ (f x) 1 = x 1) ∧
      f 0 = 0 ∧
      fderiv ℝ f 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      (fderiv ℝ f 0).IsInvertible ∧
      IsLocalErrorBoundOn f {0} (Metric.ball 0 (1 / 4)) 4 ∧
      ∃ r > 0, r ≤ 1 / 4 ∧ ∃ Q > 0, ∀ x₀ ∈ Metric.ball 0 r,
        let x := lmIter f (fun x ↦ 1 * ‖f x‖ ^ 2) x₀
        (∀ k : ℕ, x k ∈ Metric.ball 0 (1 / 4)) ∧
        Tendsto x atTop (𝓝 0) ∧
        (∀ k : ℕ, ‖x (k + 1)‖ ≤ Q * ‖x k‖ ^ 2) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x + (p₁ x ^ 2) • e₀
  have hcoord : ∀ x : EuclideanSpace ℝ (Fin 2),
      (f x) 0 = x 0 + x 1 ^ 2 ∧ (f x) 1 = x 1 := fun x ↦ by dsimp [f, e₀, p₁]; simp
  have hf0 : f 0 = 0 := by simp [f, p₁]
  have hfderiv_eq : fderiv ℝ f = fun x ↦
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) + (2 * p₁ x) • (p₁.smulRight e₀) := by
    ext1 x
    have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ p₁ z ^ 2) ((2 * p₁ x) • p₁) x :=
      ((by simpa using hasDerivAt_pow 2 (p₁ x) :
        HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * p₁ x) (p₁ x)).comp_hasFDerivAt x p₁.hasFDerivAt)
    have hsmul : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (p₁ z ^ 2) • e₀)
        ((2 * p₁ x) • (p₁.smulRight e₀)) x := by
      convert hp.smul_const e₀ using 1; ext v; simp [ContinuousLinearMap.smulRight_apply, smul_smul]
    exact ((hasFDerivAt_id x).add hsmul).fderiv
  have hfderiv0 : fderiv ℝ f 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [hfderiv_eq]; ext v; simp [p₁]
  have hinv0 : (fderiv ℝ f 0).IsInvertible := by
    rw [hfderiv0]; exact ⟨ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)), rfl⟩
  have hm : ‖(fderiv ℝ f 0).inverse‖⁻¹ / 2 = (1 / 2 : ℝ) := by
    rw [hfderiv0, ContinuousLinearMap.inverse_id, ContinuousLinearMap.norm_id]; norm_num
  have hcd : ContDiff ℝ 2 f := contDiff_id.add ((p₁.contDiff.pow 2).smul contDiff_const)
  have hhess : ∀ z : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ 2 := fun z ↦ by
    let B : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ((2 : ℝ) • p₁).smulRight (p₁.smulRight e₀)
    have hderiv2 : HasFDerivAt (fderiv ℝ f) B z := by
      rw [show fderiv ℝ f = fun x ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) + B x from
        by ext x u v; simp [hfderiv_eq, B, ContinuousLinearMap.smulRight_apply, smul_smul]]
      exact B.hasFDerivAt.const_add _
    rw [hderiv2.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [show B u v = (2 * p₁ u * p₁ v) • e₀ by
      simp [B, ContinuousLinearMap.smulRight_apply, smul_smul, mul_assoc],
      norm_smul, norm_euclideanSingle_one 0, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hu := abs_euclideanProj_le 1 u; have hv := abs_euclideanProj_le 1 v; gcongr
  have heb_raw := isLocalErrorBoundOn_of_isInvertible_fderiv
    (XStar := ({0} : Set (EuclideanSpace ℝ (Fin 2)))) (xStar := 0) (R := 1 / 4) (m := 1 / 2)
    (M := 2) (Set.mem_singleton 0) hf0 (by norm_num) hcd.contDiffOn hinv0 hm (fun z _ ↦ hhess z)
    (by norm_num)
  have heb : IsLocalErrorBoundOn f {0} (Metric.ball 0 (1 / 4)) 4 := by
    convert heb_raw using 1; norm_num
  obtain ⟨r, hr, hrR, Q, hQ, hconv⟩ := exists_ball_lm_quadratic_convergence_of_isClosed
    (Set.mem_singleton (0 : EuclideanSpace ℝ (Fin 2))) isClosed_singleton
    (fun z hz ↦ by simp [Set.mem_singleton_iff.mp hz, hf0]) (by norm_num) hcd.contDiffOn heb
    (by norm_num : (0 : ℝ) < 1)
  refine ⟨f, hcoord, hf0, hfderiv0, hinv0, heb, r, hr, hrR, Q, hQ, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨hball, xLim, ⟨hxLim_mem, -⟩, -, htend, -, hquad⟩ := hconv x₀ hx₀
  rw [Set.mem_singleton_iff] at hxLim_mem; subst hxLim_mem
  exact ⟨hball, htend, fun k ↦ by simpa only [sub_zero] using hquad k⟩

/-- **Non-isolated manifold 2D witness**: on `EuclideanSpace ℝ (Fin 2)`, the map
`f(x₁, x₂) = (x₂ - x₁², 0)` has singular Jacobian `Df(0)` and a closed, non-isolated zero
manifold `XStar = {x | x₂ = x₁²}`, yet satisfies `IsLocalErrorBoundOn f XStar (B_1(0)) 1` and
local quadratic convergence of LM with `μ(x) = ‖f x‖²` to `XStar`. -/
theorem exists_manifold_finTwo_localErrorBound_and_lm_quadratic_convergence :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (XStar : Set (EuclideanSpace ℝ (Fin 2))),
      (∀ x, (f x) 0 = x 1 - x 0 ^ 2 ∧ (f x) 1 = 0) ∧ 0 ∈ XStar ∧ IsClosed XStar ∧
      (∀ ε > 0, ∃ z ∈ XStar, z ≠ 0 ∧ ‖z‖ < ε) ∧ (∀ z ∈ XStar, f z = 0) ∧
      ¬ (fderiv ℝ f 0).IsInvertible ∧ IsLocalErrorBoundOn f XStar (Metric.ball 0 1) 1 ∧
      ∃ r > 0, r ≤ 1 ∧ ∃ Q > 0, ∀ x₀ ∈ Metric.ball 0 r,
        let x := lmIter f (fun x ↦ 1 * ‖f x‖ ^ 2) x₀
        (∀ k : ℕ, x k ∈ Metric.ball 0 1) ∧
        ∃ xLim ∈ XStar ∩ Metric.ball 0 1, f xLim = 0 ∧ Tendsto x atTop (𝓝 xLim) ∧
          (∀ k : ℕ, Metric.infDist (x (k + 1)) XStar ≤ Q * Metric.infDist (x k) XStar ^ 2) ∧
          (∀ k : ℕ, ‖x (k + 1) - xLim‖ ≤ Q * ‖x k - xLim‖ ^ 2) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (p₁ x - p₀ x ^ 2) • e₀
  let XStar : Set (EuclideanSpace ℝ (Fin 2)) := {x : EuclideanSpace ℝ (Fin 2) | x 1 = x 0 ^ 2}
  have hcoord : ∀ x : EuclideanSpace ℝ (Fin 2),
      (f x) 0 = x 1 - x 0 ^ 2 ∧ (f x) 1 = 0 := fun x ↦ by dsimp [f, e₀, p₀, p₁]; simp
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ XStar := by simp [XStar]
  have hclosed : IsClosed XStar := by
    have hpre : XStar = (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 - x 0 ^ 2) ⁻¹' {(0 : ℝ)} := by
      ext x; simp only [XStar, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hpre]; exact isClosed_singleton.preimage (p₁.continuous.sub (p₀.continuous.pow 2))
  have hnoniso : ∀ ε > 0, ∃ z ∈ XStar, z ≠ 0 ∧ ‖z‖ < ε := fun ε hε ↦ by
    let t : ℝ := min (ε / 4) (1 / 2)
    have ht_pos : 0 < t := lt_min (by positivity) (by norm_num)
    let z : EuclideanSpace ℝ (Fin 2) := t • e₀ + (t ^ 2) • e₁
    have hz0 : z 0 = t := by dsimp [z, e₀, e₁]; simp
    have hz1 : z 1 = t ^ 2 := by dsimp [z, e₀, e₁]; simp
    refine ⟨z, by simp [XStar, hz0, hz1], fun h0 ↦ by
      linarith [show t = 0 by rw [← hz0, h0]; simp], ?_⟩
    have hz_norm : ‖z‖ ≤ t + t ^ 2 := (norm_add_le _ _).trans_eq <| by
      rw [norm_smul, norm_smul, norm_euclideanSingle_one 0, norm_euclideanSingle_one 1,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht_pos, abs_of_nonneg (sq_nonneg t)]; ring
    have ht_le1 : t ≤ 1 / 2 := min_le_right _ _
    have ht_le_eps : t ≤ ε / 4 := min_le_left _ _
    linarith [show t ^ 2 ≤ t by nlinarith]
  have hXStar_zero : ∀ z ∈ XStar, f z = 0 := fun z hz ↦ by
    have hzeq : p₁ z - p₀ z ^ 2 = 0 := sub_eq_zero.mpr hz; simp [f, hzeq]
  have hf_deriv0 : HasFDerivAt f (p₁.smulRight e₀) 0 := by
    have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ p₀ z ^ 2)
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
      simpa using (p₀.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 2)))).pow 2
    simpa [ContinuousLinearMap.smulRight_apply] using (p₁.hasFDerivAt.sub hsq).smul_const e₀
  have hnot_inv : ¬ (fderiv ℝ f 0).IsInvertible := fun hinv ↦ by
    have he0_ne : e₀ ≠ 0 := fun h0 ↦ by
      have h1 : ‖e₀‖ = 0 := by rw [h0, norm_zero]
      rw [norm_euclideanSingle_one 0] at h1; norm_num at h1
    have hmap : fderiv ℝ f 0 e₀ = 0 := by
      rw [hf_deriv0.fderiv, ContinuousLinearMap.smulRight_apply, show p₁ e₀ = 0 by
        change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (1 : Fin 2) = 0
        rw [PiLp.single_apply]; norm_num]
      simp
    exact he0_ne (hinv.injective (by simpa using hmap))
  have heb : IsLocalErrorBoundOn f XStar (Metric.ball 0 1) 1 := by
    refine ⟨one_pos, ⟨0, h0_mem⟩, fun x _ ↦ ?_⟩
    let y : EuclideanSpace ℝ (Fin 2) := x + (p₀ x ^ 2 - p₁ x) • e₁
    have hy0 : y 0 = x 0 := by dsimp [y, e₁]; simp
    have hy1 : y 1 = x 0 ^ 2 := by dsimp [y, e₁, p₀, p₁]; simp
    have hdist : dist x y = ‖f x‖ := by
      rw [dist_eq_norm, show x - y = (p₁ x - p₀ x ^ 2) • e₁ by dsimp [y]; module,
        norm_smul, norm_smul, norm_euclideanSingle_one 1, norm_euclideanSingle_one 0]
    rw [one_mul, ← hdist]; exact Metric.infDist_le_dist_of_mem (by simp [XStar, hy0, hy1])
  have hcd : ContDiff ℝ 2 f := (p₁.contDiff.sub (p₀.contDiff.pow 2)).smul contDiff_const
  obtain ⟨r, hr, hrR, Q, hQ, hconv⟩ := exists_ball_lm_quadratic_convergence_of_isClosed
    h0_mem hclosed hXStar_zero one_pos hcd.contDiffOn heb one_pos
  exact ⟨f, XStar, hcoord, h0_mem, hclosed, hnoniso, hXStar_zero, hnot_inv, heb,
    r, hr, hrR, Q, hQ, hconv⟩

/-- **Sharpness counterexample (`f(x) = x²`)**: the scalar quadratic map `x ↦ x ^ 2` fails the
local error bound condition relative to `{0}` on every open ball `Metric.ball 0 R` and for every
constant `c > 0`. -/
theorem not_isLocalErrorBoundOn_sq {R c : ℝ} (hR : 0 < R) (hc : 0 < c) :
    ¬ IsLocalErrorBoundOn (fun x : ℝ ↦ x ^ 2) {0} (Metric.ball 0 R) c := by
  intro h; let x : ℝ := min (R / 2) (1 / (2 * c))
  have hx_pos : 0 < x := lt_min (by positivity) (by positivity)
  have hle := h.infDist_le (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    exact (min_le_left _ _).trans_lt (by linarith))
  rw [Metric.infDist_singleton, Real.dist_eq, sub_zero, abs_of_pos hx_pos, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg x)] at hle
  have hcx : c * x ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le).trans_eq (by field_simp [hc.ne'])
  linarith [(by ring : c * x ^ 2 = (c * x) * x).trans_le (mul_le_mul_of_nonneg_right hcx hx_pos.le)]

private lemma opLmStep_real_smul_id (a : ℝ) {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    opLmStep (a • ContinuousLinearMap.id ℝ ℝ) μ y = -(a * y / (a ^ 2 + μ)) := by
  rw [opLmStep_of_pos _ hμ]
  have hden : 0 < a ^ 2 + μ := by positivity
  suffices (a • ContinuousLinearMap.id ℝ ℝ).tikhonovOp hμ y = a * y / (a ^ 2 + μ) by rw [this]
  symm
  rw [ContinuousLinearMap.eq_tikhonovOp_iff_normal_eq, ContinuousLinearMap.tikhonovNormalOp_apply,
    map_smulₛₗ, ContinuousLinearMap.adjoint_id, starRingEnd_apply, star_trivial]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    RCLike.ofReal_real_eq_id, id_eq]
  field_simp [hden.ne']

/-- Explicit closed-form LM update on `f(x) = x²` with `μ(x) = μ₀ * (x ^ 2) ^ 2`. -/
theorem lmIter_sq_succ_eq {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (x₀ : ℝ) (k : ℕ) :
    let x := lmIter (fun t : ℝ ↦ t ^ 2) (fun t ↦ μ₀ * ‖t ^ 2‖ ^ 2) x₀
    x (k + 1) = (2 + μ₀ * x k ^ 2) / (4 + μ₀ * x k ^ 2) * x k := by
  dsimp only; set xk := lmIter (fun t : ℝ ↦ t ^ 2) (fun t ↦ μ₀ * ‖t ^ 2‖ ^ 2) x₀ k
  rw [lmIter_succ]
  by_cases hxk : xk = 0
  · change xk + levenbergMarquardtStep (fun t : ℝ ↦ t ^ 2) (μ₀ * ‖xk ^ 2‖ ^ 2) xk =
      (2 + μ₀ * xk ^ 2) / (4 + μ₀ * xk ^ 2) * xk
    rw [hxk, levenbergMarquardtStep_of_eq_zero (by norm_num) _]; norm_num
  · have hμ : 0 < μ₀ * ‖xk ^ 2‖ ^ 2 :=
      mul_pos hμ₀ (pow_pos (norm_pos_iff.mpr (pow_ne_zero 2 hxk)) 2)
    have hfderiv : fderiv ℝ (fun t : ℝ ↦ t ^ 2) xk = (2 * xk) • ContinuousLinearMap.id ℝ ℝ := by
      have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * xk) xk := by simpa using hasDerivAt_pow 2 xk
      ext; simp [hd.hasFDerivAt.fderiv, mul_comm]
    rw [levenbergMarquardtStep_def, hfderiv, opLmStep_real_smul_id (2 * xk) hμ,
      show ‖xk ^ 2‖ = xk ^ 2 by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg xk)]]
    have hden : 0 < 4 + μ₀ * xk ^ 2 := by positivity
    have hden2 : 0 < (2 * xk) ^ 2 + μ₀ * (xk ^ 2) ^ 2 := by positivity
    field_simp [hden.ne', hden2.ne', hxk]; ring

/-- Linear lower bound `|x_{k+1}| ≥ (1 / 2) * |x_k|` along LM iterates on `f(x) = x²` with
`μ(x) = μ₀ * ‖x ^ 2‖ ^ 2` (`μ₀ > 0`), showing that quadratic convergence fails. -/
theorem abs_lmIter_sq_ge_half_mul {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (x₀ : ℝ) (k : ℕ) :
    let x := lmIter (fun t : ℝ ↦ t ^ 2) (fun t ↦ μ₀ * ‖t ^ 2‖ ^ 2) x₀
    (1 / 2 : ℝ) * |x k| ≤ |x (k + 1)| := by
  dsimp only; set xk := lmIter (fun t : ℝ ↦ t ^ 2) (fun t ↦ μ₀ * ‖t ^ 2‖ ^ 2) x₀ k
  rw [lmIter_sq_succ_eq hμ₀ x₀ k, abs_mul]
  have hden : 0 < 4 + μ₀ * xk ^ 2 := by positivity
  have hge : 1 / 2 ≤ |(2 + μ₀ * xk ^ 2) / (4 + μ₀ * xk ^ 2)| := by
    rw [abs_of_pos (div_pos (by positivity) hden), le_div_iff₀ hden]; nlinarith [sq_nonneg xk]
  exact mul_le_mul_of_nonneg_right hge (abs_nonneg xk)

/-- Non-quadratic convergence of LM on `f(x) = x²`: for every `μ₀ > 0`, there do not exist
`r > 0` and `Q > 0` such that `|x_{k+1}| ≤ Q * |x_k| ^ 2` for all `x₀ ∈ Metric.ball 0 r` and
all `k : ℕ`. -/
theorem not_exists_ball_lm_quadratic_sq {μ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    ¬ ∃ r > 0, ∃ Q > 0, ∀ x₀ ∈ Metric.ball (0 : ℝ) r,
      ∀ k : ℕ,
        let x := lmIter (fun t : ℝ ↦ t ^ 2) (fun t ↦ μ₀ * ‖t ^ 2‖ ^ 2) x₀
        |x (k + 1)| ≤ Q * |x k| ^ 2 := by
  rintro ⟨r, hr, Q, hQ, hquad⟩; let x₀ : ℝ := min (r / 2) (1 / (4 * Q))
  have hx₀_pos : 0 < x₀ := lt_min (by positivity) (by positivity)
  have h0 := hquad x₀ (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx₀_pos]
    exact (min_le_left _ _).trans_lt (by linarith)) 0
  have hhalf := abs_lmIter_sq_ge_half_mul hμ₀ x₀ 0
  dsimp only at h0 hhalf; simp only [lmIter_zero, abs_of_pos hx₀_pos] at h0 hhalf
  have hQx : Q * x₀ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hQ.le).trans_eq (by field_simp [hQ.ne'])
  nlinarith

end Witnesses

end PaperLib.Optimization
