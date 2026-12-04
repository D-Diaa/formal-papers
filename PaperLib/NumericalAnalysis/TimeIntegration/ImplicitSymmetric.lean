/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.SymmetricFlow

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.DSlope.Integral
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Implicit One-Step Flows, Smooth Divided Differences, and Local ODE Flows

This module develops the analytic infrastructure for applying the Hairer–Lubich–Wanner even-order
symmetry theorem to nonlinear implicit one-step numerical schemes on open domains `U ⊆ E`, all
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Smooth divided differences**: unconditional swap symmetry of `dslope`, exact identification
   of `logDivDiff` with `dslope Real.log 1` and its real-analyticity and `C^n`/`C^∞` smoothness on
   `(0, ∞)`, and the integral representation and joint `C^n`/`C^∞` regularity of
   `(r₀, r₁) ↦ dslope V r₀ r₁` on convex open subsets of `ℝ`.
2. **Picard-resolved implicit one-step flows**: definition of `implicitOneStepFlow fDisc τ x` as
   the Picard fixed-point limit on real Banach spaces, local Banach contraction and Implicit
   Function Theorem `C^(n+1)` regularity (`exists_ball_implicitOneStepFlow_spec`), local
   time-reversibility for swap-symmetric `fDisc`, and order-1 and order-2 local accuracy.
3. **Canonical local autonomous ODE flows**: `HasLocalIntegralCurveOn` and `localODEFlow` on open
   subsets `U`, local uniqueness for `C¹` vector fields, finite-dimensional `C^(n+1)` regularity and
   time-symmetry via smooth compactly supported bump localization, and the master second-order
   theorem `isOfOrderOn_two_implicitOneStepFlow_localODEFlow`.
4. **Riccati blow-up benchmarks**: positive order-2 symmetry for the geometric-mean scheme
   `x₁ * x₀` versus asymmetry of backward Euler `x₁ ^ 2` on `(0, ∞)` for `x' = x ^ 2`.

## Main definitions

- `NumericalAnalysis.implicitOneStepFlow`: Picard-resolved implicit one-step numerical flow.
- `NumericalAnalysis.HasLocalIntegralCurveOn`: reachability along a local integral curve in `U`.
- `NumericalAnalysis.localODEFlow`: canonical local autonomous ODE flow on `U`.
- `NumericalAnalysis.riccatiGeomMeanDisc`, `NumericalAnalysis.riccatiBackwardEulerDisc`:
  geometric-mean and backward-Euler discretizations for the scalar Riccati ODE `x' = x ^ 2`.

## Main results

- `NumericalAnalysis.dslope_comm`, `NumericalAnalysis.logDivDiff_eq_dslope_log`,
  `NumericalAnalysis.analyticAt_logDivDiff`, `NumericalAnalysis.contDiffAt_logDivDiff`,
  `NumericalAnalysis.contDiffOn_logDivDiff`, `NumericalAnalysis.dslope_eq_intervalIntegral_deriv`,
  `NumericalAnalysis.contDiffOn_enat_uncurry_dslope`,
  `NumericalAnalysis.contDiffOn_uncurry_dslope`, `NumericalAnalysis.contDiffOn_top_uncurry_dslope`.
- `NumericalAnalysis.exists_ball_implicitOneStepFlow_spec`,
  `NumericalAnalysis.isSymmetricOneStepOn_implicitOneStepFlow`,
  `NumericalAnalysis.isOfOrderOn_one_implicitOneStepFlow`,
  `NumericalAnalysis.isOfOrderOn_two_implicitOneStepFlow`.
- `NumericalAnalysis.HasLocalIntegralCurveOn.unique`,
  `NumericalAnalysis.HasLocalIntegralCurveOn.localODEFlow_eq`,
  `NumericalAnalysis.exists_ball_localODEFlow_spec`,
  `NumericalAnalysis.isSymmetricOneStepOn_localODEFlow`,
  `NumericalAnalysis.isOfOrderOn_two_implicitOneStepFlow_localODEFlow`.
- `NumericalAnalysis.isSymmetricOneStepOn_implicitOneStepFlow_riccatiGeomMeanDisc`,
  `NumericalAnalysis.isOfOrderOn_two_riccatiGeomMeanDisc`,
  `NumericalAnalysis.not_swap_symm_riccatiBackwardEulerDisc`,
  `NumericalAnalysis.not_isSymmetricOneStepOn_implicitOneStepFlow_riccatiBackwardEulerDisc`.

## References

- Ernst Hairer, Christian Lubich, and Gerhard Wanner, *Geometric Numerical Integration:
  Structure-Preserving Algorithms for Ordinary Differential Equations*, Springer Series in
  Computational Mathematics **31**, Springer-Verlag, Berlin, 2002,
  `doi:10.1007/978-3-662-05018-7`.
- Ernst Hairer, Syvert Paul Nørsett, and Gerhard Wanner, *Solving Ordinary Differential Equations
  I: Nonstiff Problems*, 2nd ed., Springer Series in Computational Mathematics **8**,
  Springer-Verlag, Berlin, 1993, `doi:10.1007/978-3-540-78862-1`.

## Tags

implicit one-step method, symmetric integrator, divided difference, Picard iteration, implicit
function theorem, local ODE flow, Riccati equation
-/

public section

open Filter
open scoped Interval NNReal Topology

namespace NumericalAnalysis

/-! ### 1. Smooth Divided Differences and Analyticity of `logDivDiff` -/

section SmoothDividedDifferences

/-- Unconditional swap symmetry of `dslope`: for any map `f : 𝕜 → E` from a nontrivially normed
field `𝕜` to a normed `𝕜`-space `E` and any `a, b : 𝕜`, `dslope f a b = dslope f b a`. -/
theorem dslope_comm {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (f : 𝕜 → E) (a b : 𝕜) : dslope f a b = dslope f b a := by
  rcases eq_or_ne b a with rfl | h
  · rfl
  · rw [dslope_of_ne f h, dslope_of_ne f h.symm, slope_comm]

/-- Exact representation of the logarithmic divided-difference kernel `logDivDiff` via `dslope` of
`Real.log` at base point `1`: `logDivDiff z = dslope Real.log 1 z` for every `z : ℝ`. -/
theorem logDivDiff_eq_dslope_log (z : ℝ) : logDivDiff z = dslope Real.log 1 z := by
  rcases eq_or_ne z 1 with rfl | hz
  · rw [logDivDiff_one, dslope_same, Real.deriv_log, inv_one]
  · rw [logDivDiff_of_ne_one hz, dslope_of_ne Real.log hz, slope_def_field, Real.log_one, sub_zero]

/-- Real-analyticity of `logDivDiff` at every `z > 0`. -/
theorem analyticAt_logDivDiff {z : ℝ} (hz : 0 < z) : AnalyticAt ℝ logDivDiff z := by
  rw [funext logDivDiff_eq_dslope_log]
  exact (analyticAt_log hz).dslope 1

/-- Pointwise `C^n` / `C^∞` / `C^ω` smoothness of `logDivDiff` at every `z > 0`. -/
theorem contDiffAt_logDivDiff {n : WithTop ℕ∞} {z : ℝ} (hz : 0 < z) :
    ContDiffAt ℝ n logDivDiff z := (analyticAt_logDivDiff hz).contDiffAt

/-- Smoothness of `logDivDiff` of any regularity order `n : WithTop ℕ∞` on `(0, ∞)`. -/
theorem contDiffOn_logDivDiff {n : WithTop ℕ∞} : ContDiffOn ℝ n logDivDiff (Set.Ioi 0) :=
  fun _ hz ↦ (contDiffAt_logDivDiff hz).contDiffWithinAt

/-- Integral representation of `dslope` on a convex open subset `U ⊆ ℝ`: for `V` of class `C¹` on
`U` and `r₀, r₁ ∈ U`, `dslope V r₀ r₁ = ∫ s in 0..1, deriv V ((1 - s) * r₀ + s * r₁)`. -/
theorem dslope_eq_intervalIntegral_deriv {V : ℝ → ℝ} {U : Set ℝ} (hU_open : IsOpen U)
    (hU_conv : Convex ℝ U) (hV : ContDiffOn ℝ 1 V U) {r₀ r₁ : ℝ} (hr₀ : r₀ ∈ U)
    (hr₁ : r₁ ∈ U) :
    dslope V r₀ r₁ = ∫ s in (0 : ℝ)..1, deriv V ((1 - s) * r₀ + s * r₁) := by
  rw [TauCeti.dslope_eq_integral_deriv hU_open hV (hU_conv.segment_subset hr₀ hr₁)]
  exact intervalIntegral.integral_congr fun s _ ↦ congrArg (deriv V) (by simp [smul_eq_mul]; ring)

/-- Joint `C^k` smoothness (for any `k : ℕ∞`, covering both finite `C^n` and `C^∞`) of the
two-point divided difference `(r₀, r₁) ↦ dslope V r₀ r₁` on `U ×ˢ U` when `U ⊆ ℝ` is convex and
open and `V` is of class `C^(k+1)` on `U`. -/
theorem contDiffOn_enat_uncurry_dslope {V : ℝ → ℝ} {U : Set ℝ} {k : ℕ∞}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hV : ContDiffOn ℝ ((k + 1 : ℕ∞) : WithTop ℕ∞) V U) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ dslope V p.1 p.2) (U ×ˢ U) := by
  have hV1 : ContDiffOn ℝ 1 V U := hV.of_le (by norm_cast; exact le_add_self)
  have hderiv : ContDiffOn ℝ (k : WithTop ℕ∞) (deriv V) U :=
    hV.deriv_of_isOpen hU_open (by norm_cast)
  let F : (ℝ × ℝ) → ℝ → ℝ := fun p s ↦ deriv V ((1 - s) * p.1 + s * p.2)
  have hseg : ∀ z ∈ (U ×ˢ U) ×ˢ ([[(0 : ℝ), 1]] : Set ℝ),
      (1 - z.2) * z.1.1 + z.2 * z.1.2 ∈ U := by
    rintro ⟨⟨r₀, r₁⟩, s⟩ ⟨⟨hr₀, hr₁⟩, hs⟩
    rw [Set.uIcc_of_le zero_le_one] at hs
    exact hU_conv hr₀ hr₁ (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have haff : ContDiff ℝ (k : WithTop ℕ∞)
      (fun z : (ℝ × ℝ) × ℝ ↦ (1 - z.2) * z.1.1 + z.2 * z.1.2) :=
    ((contDiff_const.sub contDiff_snd).mul (contDiff_fst.comp contDiff_fst)).add
      (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))
  exact ((hderiv.comp haff.contDiffOn hseg : ContDiffOn ℝ (k : WithTop ℕ∞) (Function.uncurry F)
    _).parametric_intervalIntegral (hU_open.prod hU_open)).congr
    fun p hp ↦ dslope_eq_intervalIntegral_deriv hU_open hU_conv hV1 hp.1 hp.2

/-- Joint `C^n` smoothness of the two-point divided difference `(r₀, r₁) ↦ dslope V r₀ r₁` on
`U ×ˢ U` when `U ⊆ ℝ` is convex and open and `V` is of class `C^(n+1)` on `U`. -/
theorem contDiffOn_uncurry_dslope {V : ℝ → ℝ} {U : Set ℝ} {n : ℕ} (hU_open : IsOpen U)
    (hU_conv : Convex ℝ U) (hV : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) V U) :
    ContDiffOn ℝ ((n : ℕ) : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ dslope V p.1 p.2) (U ×ˢ U) :=
  contDiffOn_enat_uncurry_dslope (k := (n : ℕ∞)) hU_open hU_conv (by simpa using hV)

/-- Joint `C^∞` smoothness of `(r₀, r₁) ↦ dslope V r₀ r₁` on `U ×ˢ U` when `U ⊆ ℝ` is convex and
open and `V` is of class `C^∞` (`(⊤ : ℕ∞)`) on `U`. -/
theorem contDiffOn_top_uncurry_dslope {V : ℝ → ℝ} {U : Set ℝ} (hU_open : IsOpen U)
    (hU_conv : Convex ℝ U) (hV : ContDiffOn ℝ (⊤ : ℕ∞) V U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ dslope V p.1 p.2) (U ×ˢ U) :=
  contDiffOn_enat_uncurry_dslope (k := ⊤) hU_open hU_conv (by simpa using hV)

end SmoothDividedDifferences

/-! ### 2. Picard-Resolved Implicit One-Step Flow on Banach Spaces -/

section ImplicitPicardDef

/-- Picard-resolved implicit one-step numerical flow associated with an autonomous discrete vector
field `fDisc : E → E → E`: at step size `τ` and state `x`, `implicitOneStepFlow fDisc τ x` is the
limit as `k → ∞` of the Picard iterates `(fun y ↦ x + τ • fDisc y x)^[k] x`. -/
@[expose] noncomputable def implicitOneStepFlow {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] (fDisc : E → E → E) (τ : ℝ) (x : E) : E :=
  limUnder Filter.atTop (fun k ↦ (fun y ↦ x + τ • fDisc y x)^[k] x)

/-- Definitional unfolding of `implicitOneStepFlow`. -/
lemma implicitOneStepFlow_def {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (fDisc : E → E → E) (τ : ℝ) (x : E) :
    implicitOneStepFlow fDisc τ x =
      limUnder Filter.atTop (fun k ↦ (fun y ↦ x + τ • fDisc y x)^[k] x) := rfl

/-- At step size `τ = 0`, every Picard iterate equals `x`, so `implicitOneStepFlow fDisc 0 x = x`
unconditionally on any Hausdorff (`T2Space`) topological real module `E`. -/
@[simp, grind =] theorem implicitOneStepFlow_zero {E : Type*} [TopologicalSpace E] [T2Space E]
    [AddCommGroup E] [Module ℝ E] (fDisc : E → E → E) (x : E) :
    implicitOneStepFlow fDisc 0 x = x := by
  rw [implicitOneStepFlow_def]
  have hiter : ∀ k : ℕ, ((fun y : E ↦ x + (0 : ℝ) • fDisc y x)^[k] x) = x := fun k ↦ by
    cases k with | zero => rfl | succ k => simp [Function.iterate_succ_apply']
  simp_rw [hiter]; exact tendsto_const_nhds.limUnder_eq

/-- Algebraic division form of the implicit one-step equation for `τ ≠ 0`: if
`implicitOneStepFlow fDisc τ x - x = τ • fDisc (implicitOneStepFlow fDisc τ x) x`, then
`τ⁻¹ • (implicitOneStepFlow fDisc τ x - x) = fDisc (implicitOneStepFlow fDisc τ x) x`. -/
theorem inv_smul_implicitOneStepFlow_sub_of_sub_eq {E : Type*} [TopologicalSpace E]
    [AddCommGroup E] [Module ℝ E] {fDisc : E → E → E} {τ : ℝ} {x : E} (hτ : τ ≠ 0)
    (heq : implicitOneStepFlow fDisc τ x - x = τ • fDisc (implicitOneStepFlow fDisc τ x) x) :
    τ⁻¹ • (implicitOneStepFlow fDisc τ x - x) = fDisc (implicitOneStepFlow fDisc τ x) x := by
  rw [heq, inv_smul_smul₀ hτ]

end ImplicitPicardDef

section TaylorOneBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exists_closedBall_bound_and_lipschitz {fDisc : E → E → E} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 (Function.uncurry fDisc) (U ×ˢ U)) {x₀ : E}
    (hx₀ : x₀ ∈ U) :
    ∃ R₁ > 0, ∃ M > 0, ∃ L > 0, Metric.closedBall x₀ R₁ ⊆ U ∧
      (∀ y ∈ Metric.closedBall x₀ R₁, ∀ z ∈ Metric.closedBall x₀ R₁, ‖fDisc y z‖ ≤ M) ∧
      (∀ y₁ ∈ Metric.closedBall x₀ R₁, ∀ y₂ ∈ Metric.closedBall x₀ R₁,
        ∀ z ∈ Metric.closedBall x₀ R₁, ‖fDisc y₁ z - fDisc y₂ z‖ ≤ L * ‖y₁ - y₂‖) := by
  let F : E × E → E := Function.uncurry fDisc
  have hUU : IsOpen (U ×ˢ U) := hU.prod hU
  have hx₀UU : (x₀, x₀) ∈ U ×ˢ U := ⟨hx₀, hx₀⟩
  let M : ℝ := ‖F (x₀, x₀)‖ + 1
  let L : ℝ := ‖fderiv ℝ F (x₀, x₀)‖ + 1
  obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hUU.mem_nhds hx₀UU)
    (Filter.inter_mem
      ((hf.continuousOn.continuousAt (hUU.mem_nhds hx₀UU)).norm.preimage_mem_nhds
        (Iio_mem_nhds (lt_add_one _)))
      (((hf.continuousOn_fderiv_of_isOpen hUU le_rfl).continuousAt
        (hUU.mem_nhds hx₀UU)).norm.preimage_mem_nhds (Iio_mem_nhds (lt_add_one _)))))
  let R₁ : ℝ := η / 2
  have hR₁_pos : 0 < R₁ := half_pos hη
  have hpair_mem : ∀ {y z : E}, y ∈ Metric.closedBall x₀ R₁ → z ∈ Metric.closedBall x₀ R₁ →
      (y, z) ∈ Metric.ball (x₀, x₀) η := fun hy hz ↦ by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(Metric.mem_closedBall.mp hy).trans_lt (half_lt_self hη),
      (Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hη)⟩
  have hcb_U : Metric.closedBall x₀ R₁ ⊆ U := fun y hy ↦
    (hη_sub (hpair_mem hy (Metric.mem_closedBall_self hR₁_pos.le))).1.1
  refine ⟨R₁, hR₁_pos, M, by positivity, L, by positivity, hcb_U,
    fun y hy z hz ↦ (hη_sub (hpair_mem hy hz)).2.1.le, fun y₁ hy₁ y₂ hy₂ z hz ↦ ?_⟩
  let inlMap : E →L[ℝ] E × E := ContinuousLinearMap.inl ℝ E E
  refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun y ↦ F (y, z)) (f' := fun y ↦ (fderiv ℝ F (y, z)).comp inlMap)
    (s := Metric.closedBall x₀ R₁) ?_ (fun y hy ↦ ?_) (convex_closedBall x₀ R₁) hy₂ hy₁
  · intro y hy
    have hdiff : DifferentiableAt ℝ F (y, z) :=
      (hf.contDiffAt (hUU.mem_nhds ⟨hcb_U hy, hcb_U hz⟩)).differentiableAt one_ne_zero
    have hmap : HasFDerivAt (fun w : E ↦ (w, z)) inlMap y :=
      ((hasFDerivAt_id y).prodMk (hasFDerivAt_const z y)).congr_fderiv (by ext v <;> rfl)
    exact (hdiff.hasFDerivAt.comp y hmap).hasFDerivWithinAt
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    calc ‖((fderiv ℝ F (y, z)).comp inlMap) v‖
        ≤ ‖fderiv ℝ F (y, z)‖ * ‖(v, (0 : E))‖ := ContinuousLinearMap.le_opNorm _ (v, 0)
      _ ≤ L * ‖v‖ := by
        rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]
        exact mul_le_mul_of_nonneg_right (hη_sub (hpair_mem hy hz)).2.2.le (norm_nonneg v)

private theorem exists_ball_taylor_one_bound {φ : ℝ → E → E} {f : E → E} {x₀ : E} {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ)
    (hφ_cd : ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) (Function.uncurry φ)
      (Set.Ioo (-δ) δ ×ˢ Metric.ball x₀ r))
    (hφ_init : ∀ x ∈ Metric.ball x₀ r, φ 0 x = x ∧ HasDerivAt (fun τ ↦ φ τ x) (f x) 0) :
    ∃ r' > 0, ∃ δ' > 0, ∃ M_φ ≥ 0, r' ≤ r ∧
      ∀ x ∈ Metric.ball x₀ r', ∀ τ, |τ| < δ' → ‖φ τ x - (x + τ • f x)‖ ≤ M_φ * |τ| ^ 2 := by
  let W : Set (ℝ × E) := Set.Ioo (-δ) δ ×ˢ Metric.ball x₀ r
  have hW : IsOpen W := isOpen_Ioo.prod Metric.isOpen_ball
  have hx₀W : ((0 : ℝ), x₀) ∈ W := ⟨⟨neg_lt_zero.mpr hδ, hδ⟩, Metric.mem_ball_self hr⟩
  let v : ℝ × E → E := fun z ↦ fderiv ℝ (Function.uncurry φ) z (1, 0)
  have hv_cd : ContDiffOn ℝ 1 v W :=
    (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : E))).contDiff.comp_contDiffOn
      (hφ_cd.fderiv_of_isOpen hW (by norm_cast))
  let M_φ : ℝ := ‖fderiv ℝ v (0, x₀)‖ + 1
  obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hW.mem_nhds hx₀W)
    (((hv_cd.continuousOn_fderiv_of_isOpen hW le_rfl).continuousAt
      (hW.mem_nhds hx₀W)).norm.preimage_mem_nhds (Iio_mem_nhds (lt_add_one _))))
  refine ⟨min r (η / 2), lt_min hr (half_pos hη), min δ (η / 2), lt_min hδ (half_pos hη),
    M_φ, by positivity, min_le_left _ _, fun x hx τ hτ ↦ ?_⟩
  obtain ⟨hφ0, hφ'0⟩ := hφ_init x (Metric.ball_subset_ball (min_le_left _ _) hx)
  have hs_abs : ∀ s ∈ ([[0, τ]] : Set ℝ), |s| ≤ |τ| := fun s hs ↦ by
    rcases le_total 0 τ with h0 | h0
    · rw [Set.uIcc_of_le h0] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg h0]; exact hs.2
    · rw [Set.uIcc_of_ge h0] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos h0]; linarith [hs.1]
  have hmem_η : ∀ s ∈ ([[0, τ]] : Set ℝ), (s, x) ∈ Metric.ball ((0 : ℝ), x₀) η := fun s hs ↦ by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero]
    exact ⟨(hs_abs s hs).trans_lt (hτ.trans_le ((min_le_right _ _).trans (half_le_self hη.le))),
      (Metric.mem_ball.mp hx).trans_le ((min_le_right _ _).trans (half_le_self hη.le))⟩
  have hslice_deriv : ∀ t, HasDerivAt (fun u : ℝ ↦ (u, x)) ((1 : ℝ), (0 : E)) t := fun t ↦
    ((hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)).hasDerivAt
  have hφ_deriv : ∀ s ∈ ([[0, τ]] : Set ℝ), HasDerivAt (fun t ↦ φ t x) (v (s, x)) s := fun s hs ↦ by
    have hsW : (s, x) ∈ W := (hη_sub (hmem_η s hs)).1
    have hd := (((hφ_cd.of_le (by norm_cast)).contDiffAt (hW.mem_nhds hsW)).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt s (hslice_deriv s)
    simpa [v, Function.comp_def] using hd
  have hv0 : v (0, x) = f x := (hφ_deriv 0 Set.left_mem_uIcc).unique hφ'0
  have hv_diff_le : ∀ s ∈ ([[0, τ]] : Set ℝ), ‖v (s, x) - f x‖ ≤ M_φ * |τ| := fun s hs ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t ↦ v (t, x)) (f' := fun t ↦ fderiv ℝ v (t, x) (1, 0)) (s := [[0, τ]])
      (fun t ht ↦ by
        have htW : (t, x) ∈ W := (hη_sub (hmem_η t ht)).1
        have hd := ((hv_cd.contDiffAt (hW.mem_nhds htW)).differentiableAt
          one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hslice_deriv t)
        exact (by simpa [Function.comp_def] using hd : HasDerivAt _ _ t).hasDerivWithinAt)
      (fun t ht ↦ by
        calc ‖fderiv ℝ v (t, x) (1, 0)‖
            ≤ ‖fderiv ℝ v (t, x)‖ * ‖((1 : ℝ), (0 : E))‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ M_φ * 1 := by
            rw [Prod.norm_def, Real.norm_eq_abs, abs_one, norm_zero, max_eq_left zero_le_one]
            exact mul_le_mul_of_nonneg_right (hη_sub (hmem_η t ht)).2.le zero_le_one
          _ = M_φ := mul_one M_φ)
      (convex_uIcc 0 τ) Set.left_mem_uIcc hs
    rw [hv0, sub_zero, Real.norm_eq_abs] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left (hs_abs s hs) (by positivity))
  have hmvt_φ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t ↦ φ t x - (x + t • f x)) (f' := fun t ↦ v (t, x) - f x) (s := [[0, τ]])
    (fun t ht ↦ ((hφ_deriv t ht).sub
      (((hasDerivAt_id t).smul_const (f x) |>.congr_deriv (one_smul ℝ (f x))).const_add
        x)).hasDerivWithinAt)
    hv_diff_le (convex_uIcc 0 τ) Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [hφ0, Real.norm_eq_abs, sq, mul_assoc] using hmvt_φ

end TaylorOneBound

section ImplicitBanachFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem picard_fixedPoint_on_closedBall {fDisc : E → E → E} {x₀ : E} {R₁ M L : ℝ}
    (hR₁ : 0 < R₁) (hM : 0 < M) (hL : 0 < L)
    (hM_bd : ∀ y ∈ Metric.closedBall x₀ R₁, ∀ z ∈ Metric.closedBall x₀ R₁, ‖fDisc y z‖ ≤ M)
    (hL_lip : ∀ y₁ ∈ Metric.closedBall x₀ R₁, ∀ y₂ ∈ Metric.closedBall x₀ R₁,
      ∀ z ∈ Metric.closedBall x₀ R₁, ‖fDisc y₁ z - fDisc y₂ z‖ ≤ L * ‖y₁ - y₂‖)
    {z : E} (hz : z ∈ Metric.ball x₀ (R₁ / 2)) {τ : ℝ}
    (hτ : |τ| < min (1 / (2 * L)) (R₁ / (2 * M))) :
    implicitOneStepFlow fDisc τ z ∈ Metric.closedBall x₀ R₁ ∧
      implicitOneStepFlow fDisc τ z - z = τ • fDisc (implicitOneStepFlow fDisc τ z) z ∧
      ∀ y ∈ Metric.closedBall x₀ R₁, y - z = τ • fDisc y z →
        y = implicitOneStepFlow fDisc τ z := by
  let S : Set E := Metric.closedBall x₀ R₁
  have hzS : z ∈ S :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_le_self hR₁.le) hz)
  let T : E → E := fun y ↦ z + τ • fDisc y z
  have hmaps : Set.MapsTo T S S := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, show T y - x₀ = (z - x₀) + τ • fDisc y z by
      dsimp [T]; abel]
    have hτM : |τ| * M ≤ R₁ / 2 := by
      have hmul := mul_lt_mul_of_pos_right (lt_of_lt_of_le hτ (min_le_right _ _)) hM
      exact ((by field_simp [hM.ne'] : R₁ / (2 * M) * M = R₁ / 2) ▸ hmul).le
    calc ‖(z - x₀) + τ • fDisc y z‖ ≤ ‖z - x₀‖ + ‖τ • fDisc y z‖ := norm_add_le _ _
      _ = dist z x₀ + |τ| * ‖fDisc y z‖ := by rw [dist_eq_norm, norm_smul, Real.norm_eq_abs]
      _ ≤ R₁ / 2 + |τ| * M := add_le_add (Metric.mem_ball.mp hz).le
          (mul_le_mul_of_nonneg_left (hM_bd y hy z hzS) (abs_nonneg τ))
      _ ≤ R₁ / 2 + R₁ / 2 := add_le_add le_rfl hτM
      _ = R₁ := add_halves R₁
  have hlip_half : ∀ y₁ ∈ S, ∀ y₂ ∈ S, dist (T y₁) (T y₂) ≤ (1 / 2 : ℝ) * dist y₁ y₂ := by
    intro y₁ hy₁ y₂ hy₂
    have hτL : |τ| * L ≤ 1 / 2 := by
      have hmul := mul_lt_mul_of_pos_right (lt_of_lt_of_le hτ (min_le_left _ _)) hL
      exact ((by field_simp [hL.ne'] : 1 / (2 * L) * L = 1 / 2) ▸ hmul).le
    calc dist (T y₁) (T y₂) = |τ| * ‖fDisc y₁ z - fDisc y₂ z‖ := by
          dsimp [T]; rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
            Real.norm_eq_abs]
      _ ≤ |τ| * (L * ‖y₁ - y₂‖) :=
        mul_le_mul_of_nonneg_left (hL_lip y₁ hy₁ y₂ hy₂ z hzS) (abs_nonneg τ)
      _ = (|τ| * L) * dist y₁ y₂ := by rw [dist_eq_norm, mul_assoc]
      _ ≤ (1 / 2) * dist y₁ y₂ := mul_le_mul_of_nonneg_right hτL dist_nonneg
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict T S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
    change dist (T y₁.1) (T y₂.1) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist y₁.1 y₂.1
    simpa using hlip_half y₁.1 y₁.2 y₂.1 y₂.2
  obtain ⟨y_star, hy_star_S, hfix, htend, _⟩ :=
    hcontr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps hzS (edist_ne_top z (T z))
  have hlim : implicitOneStepFlow fDisc τ z = y_star := by
    rw [implicitOneStepFlow_def]; exact htend.limUnder_eq
  have heq_star : y_star - z = τ • fDisc y_star z :=
    sub_eq_of_eq_add' (hfix : z + τ • fDisc y_star z = y_star).symm
  refine ⟨hlim ▸ hy_star_S, hlim ▸ heq_star, fun y hyS hy_eq ↦ ?_⟩
  rw [hlim]
  have hTy : T y = y := by dsimp [T]; rw [← hy_eq, add_sub_cancel]
  have hdist_le : dist y y_star ≤ (1 / 2 : ℝ) * dist y y_star := by
    simpa [hTy, hfix.eq] using hlip_half y hyS y_star hy_star_S
  exact dist_le_zero.mp (by linarith [dist_nonneg (x := y) (y := y_star)])

/-- Local Banach contraction, Implicit Function Theorem `C^(n+1)` regularity, and uniqueness of the
Picard-resolved implicit one-step flow `implicitOneStepFlow fDisc` on a real Banach space `E`. -/
theorem exists_ball_implicitOneStepFlow_spec {fDisc : E → E → E} {U : Set E} {n : ℕ}
    (hU : IsOpen U)
    (hf : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry fDisc) (U ×ˢ U))
    {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ R₀ > 0, ∃ r₀ > 0, ∃ δ₀ > 0, r₀ ≤ R₀ ∧ Metric.ball x₀ R₀ ⊆ U ∧
      ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry (implicitOneStepFlow fDisc))
        (Set.Ioo (-δ₀) δ₀ ×ˢ Metric.ball x₀ r₀) ∧
      (∀ x ∈ Metric.ball x₀ r₀, ∀ τ, |τ| < δ₀ →
        implicitOneStepFlow fDisc τ x ∈ Metric.ball x₀ R₀ ∧
          implicitOneStepFlow fDisc τ x - x =
            τ • fDisc (implicitOneStepFlow fDisc τ x) x) ∧
      (∀ τ, |τ| < δ₀ → ∀ y ∈ Metric.ball x₀ R₀, ∀ z ∈ Metric.ball x₀ R₀,
        y - z = τ • fDisc y z → y = implicitOneStepFlow fDisc τ z) := by
  -- Step 1: Extract a closed ball where `fDisc` is uniformly bounded and Lipschitz in `y`.
  obtain ⟨R₁, hR₁, M, hM, L, hL, hcb_U, hM_bd, hL_lip⟩ :=
    exists_closedBall_bound_and_lipschitz hU (hf.of_le (by norm_cast; omega)) hx₀
  let R₀ : ℝ := R₁ / 2
  have hR₀_pos : 0 < R₀ := half_pos hR₁
  have hR₀_U : Metric.ball x₀ R₀ ⊆ U :=
    (Metric.ball_subset_ball (half_le_self hR₁.le)).trans
      (Metric.ball_subset_closedBall.trans hcb_U)
  let δ₁ : ℝ := min (1 / (2 * L)) (R₁ / (2 * M))
  have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by positivity)
  -- Step 2: Apply the Implicit Function Theorem to `G ((τ, x), y) = y - x - τ • fDisc y x`.
  let G : (ℝ × E) × E → E := fun p ↦ p.2 - p.1.2 - p.1.1 • fDisc p.2 p.1.2
  let u₀ : (ℝ × E) × E := ((0, x₀), x₀)
  have hdom_open : IsOpen ((Set.univ ×ˢ U) ×ˢ U : Set ((ℝ × E) × E)) :=
    (isOpen_univ.prod hU).prod hU
  have hG_cd : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) G u₀ := by
    have hf_comp : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞)
        (fun p : (ℝ × E) × E ↦ fDisc p.2 p.1.2) ((Set.univ ×ˢ U) ×ˢ U) :=
      hf.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)).contDiffOn
        fun p hp ↦ ⟨hp.2, hp.1.2⟩
    exact ((contDiff_snd.contDiffOn.sub (contDiff_snd.comp contDiff_fst).contDiffOn).sub
      ((contDiff_fst.comp contDiff_fst).contDiffOn.smul hf_comp)).contDiffAt
      (hdom_open.mem_nhds ⟨⟨trivial, hx₀⟩, hx₀⟩)
  have hpn : ((n + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by simp
  have hDG_inr : fderiv ℝ G u₀ ∘L ContinuousLinearMap.inr ℝ (ℝ × E) E =
      ContinuousLinearMap.id ℝ E := by
    let j : E → (ℝ × E) × E := fun y ↦ ((0, x₀), y)
    have hj : HasFDerivAt j (ContinuousLinearMap.inr ℝ (ℝ × E) E) x₀ :=
      ((hasFDerivAt_const ((0 : ℝ), x₀) x₀).prodMk (hasFDerivAt_id x₀)).congr_fderiv
        (by ext v <;> rfl)
    have hfun_eq : (G ∘ j) = fun y : E ↦ y - x₀ := by ext y; simp [G, j]
    have hcomp2 : HasFDerivAt (G ∘ j) (ContinuousLinearMap.id ℝ E) x₀ := by
      rw [hfun_eq]; exact (hasFDerivAt_id x₀).sub_const x₀
    exact ((hG_cd.differentiableAt hpn).hasFDerivAt.comp x₀ hj).unique hcomp2
  have hif₂ : (fderiv ℝ G u₀ ∘L ContinuousLinearMap.inr ℝ (ℝ × E) E).IsInvertible := by
    rw [hDG_inr]; exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ E)
  let ψ : ℝ × E → E := hG_cd.implicitFunction hpn hif₂
  have hψ_self : ψ (0, x₀) = x₀ := hG_cd.implicitFunction_apply_self hpn hif₂
  have hψ_cd0 : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) ψ (0, x₀) :=
    hG_cd.contDiffAt_implicitFunction hpn hif₂
  -- Step 3: Match the implicit function `ψ` with the Picard fixed point on `(-δ₀, δ₀) × B(x₀, r₀)`.
  have hψ_ev_ball : ∀ᶠ q in 𝓝 ((0 : ℝ), x₀), ψ q ∈ Metric.ball x₀ R₀ :=
    hψ_cd0.continuousAt.preimage_mem_nhds (by rw [hψ_self]; exact Metric.ball_mem_nhds x₀ hR₀_pos)
  obtain ⟨η_ψ, hη_ψ, hη_ψ_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hψ_cd0.eventually (by simp))
      (Filter.inter_mem (hG_cd.eventually_apply_implicitFunction hpn hif₂) hψ_ev_ball))
  let r₀ : ℝ := min R₀ η_ψ
  let δ₀ : ℝ := min δ₁ η_ψ
  have hr₀_le : r₀ ≤ R₀ := min_le_left _ _
  have hW_sub : ∀ q ∈ Set.Ioo (-δ₀) δ₀ ×ˢ Metric.ball x₀ r₀,
      q ∈ Metric.ball ((0 : ℝ), x₀) η_ψ := by
    rintro ⟨τ, x⟩ ⟨hτ, hx⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨⟨by linarith [hτ.1, min_le_right δ₁ η_ψ], lt_of_lt_of_le hτ.2 (min_le_right _ _)⟩,
      lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right _ _)⟩
  have hGu₀ : G u₀ = 0 := by simp [G, u₀]
  have hψ_eq_Φ : ∀ q ∈ Set.Ioo (-δ₀) δ₀ ×ˢ Metric.ball x₀ r₀,
      ψ q = implicitOneStepFlow fDisc q.1 q.2 := by
    rintro ⟨τ, x⟩ hq
    obtain ⟨_, hGq, hψ_in_R₀⟩ := hη_ψ_sub (hW_sub (τ, x) hq)
    rw [hGu₀] at hGq
    have hx_R₀ : x ∈ Metric.ball x₀ R₀ := Metric.ball_subset_ball hr₀_le hq.2
    have hτ_δ₁ : |τ| < δ₁ := lt_of_lt_of_le (abs_lt.mpr hq.1) (min_le_left _ _)
    have hψ_in_S : ψ (τ, x) ∈ Metric.closedBall x₀ R₁ :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_le_self hR₁.le) hψ_in_R₀)
    exact (picard_fixedPoint_on_closedBall hR₁ hM hL hM_bd hL_lip hx_R₀ hτ_δ₁).2.2
      (ψ (τ, x)) hψ_in_S (sub_eq_zero.mp hGq)
  refine ⟨R₀, hR₀_pos, r₀, lt_min hR₀_pos hη_ψ, δ₀, lt_min hδ₁_pos hη_ψ, hr₀_le, hR₀_U, ?_, ?_, ?_⟩
  · have hψ_cd_on : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) ψ
        (Set.Ioo (-δ₀) δ₀ ×ˢ Metric.ball x₀ r₀) :=
      fun q hq ↦ ContDiffAt.contDiffWithinAt (hη_ψ_sub (hW_sub q hq)).1
    exact hψ_cd_on.congr fun q hq ↦ (hψ_eq_Φ q hq).symm
  · intro x hx τ hτ
    have hq : (τ, x) ∈ Set.Ioo (-δ₀) δ₀ ×ˢ Metric.ball x₀ r₀ := ⟨abs_lt.mp hτ, hx⟩
    have hτ_δ₁ : |τ| < δ₁ := lt_of_lt_of_le hτ (min_le_left _ _)
    have hx_R₀ : x ∈ Metric.ball x₀ R₀ := Metric.ball_subset_ball hr₀_le hx
    refine ⟨?_, (picard_fixedPoint_on_closedBall hR₁ hM hL hM_bd hL_lip hx_R₀ hτ_δ₁).2.1⟩
    rw [← hψ_eq_Φ (τ, x) hq]; exact (hη_ψ_sub (hW_sub (τ, x) hq)).2.2
  · intro τ hτ y hy z hz hyz
    have hτ_δ₁ : |τ| < δ₁ := lt_of_lt_of_le hτ (min_le_left _ _)
    have hyS : y ∈ Metric.closedBall x₀ R₁ :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_le_self hR₁.le) hy)
    exact (picard_fixedPoint_on_closedBall hR₁ hM hL hM_bd hL_lip hz hτ_δ₁).2.2 y hyS hyz

/-- If an autonomous `C¹` discrete vector field `fDisc` on an open set `U` in a real Banach space
is swap-symmetric on `U` (`fDisc x y = fDisc y x` for all `x, y ∈ U`), then its Picard-resolved
implicit one-step flow `implicitOneStepFlow fDisc` is locally time-symmetric on `U`. -/
theorem isSymmetricOneStepOn_implicitOneStepFlow {fDisc : E → E → E} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 (Function.uncurry fDisc) (U ×ˢ U))
    (hsym : ∀ x ∈ U, ∀ y ∈ U, fDisc x y = fDisc y x) :
    IsSymmetricOneStepOn (implicitOneStepFlow fDisc) U := by
  classical
  let fDiscU : ℝ → E → E → E := fun _ x₁ x₀ ↦ if x₁ ∈ U ∧ x₀ ∈ U then fDisc x₁ x₀ else 0
  have hfU_sym : ∀ τ x₁ x₀, fDiscU (-τ) x₀ x₁ = fDiscU τ x₁ x₀ := fun τ x₁ x₀ ↦ by
    by_cases h10 : x₁ ∈ U ∧ x₀ ∈ U
    · simp [fDiscU, h10.1, h10.2, hsym x₀ h10.2 x₁ h10.1]
    · have h01 : ¬ (x₀ ∈ U ∧ x₁ ∈ U) := fun h ↦ h10 ⟨h.2, h.1⟩
      simp [fDiscU, h10, h01]
  refine isSymmetricOneStepOn_of_locallyUnique_oneStep hfU_sym
    (fun x _ ↦ implicitOneStepFlow_zero fDisc x) fun x₀ hx₀ ↦ ?_
  obtain ⟨R₀, hR₀, r₀, hr₀, δ₀, hδ₀, hr₀_le, hR₀_U, _, hsol, huniq⟩ :=
    exists_ball_implicitOneStepFlow_spec (n := 0) hU (by simpa using hf) hx₀
  refine ⟨R₀, hR₀, r₀, hr₀, δ₀, hδ₀, hR₀_U, ?_, ?_⟩
  · intro x hx τ hτ_pos hτ_lt
    obtain ⟨hΦ_mem, hΦ_eq⟩ := hsol x hx τ hτ_lt
    have hxU : x ∈ U := hR₀_U (Metric.ball_subset_ball hr₀_le hx)
    have hΦU : implicitOneStepFlow fDisc τ x ∈ U := hR₀_U hΦ_mem
    refine ⟨hΦ_mem, ?_⟩
    simp only [fDiscU, hΦU, hxU, and_self, ↓reduceIte]
    exact inv_smul_implicitOneStepFlow_sub_of_sub_eq (abs_pos.mp hτ_pos) hΦ_eq
  · intro τ hτ_pos hτ_lt y hy z hz hyz
    have hyU : y ∈ U := hR₀_U hy
    have hzU : z ∈ U := hR₀_U hz
    simp only [fDiscU, hyU, hzU, and_self, ↓reduceIte] at hyz
    exact huniq τ hτ_lt y hy z hz (by rw [← hyz, smul_inv_smul₀ (abs_pos.mp hτ_pos)])

/-- First-order local accuracy on a real Banach space: if `fDisc` is `C¹` on `U ×ˢ U` and
consistent with `f` (`fDisc x x = f x` on `U`), and `φ` is locally `C²` around `(0, x₀)` solving
`φ 0 x = x` and `(d/dτ) φ τ x|_{τ=0} = f x` for each `x₀ ∈ U`, then `implicitOneStepFlow fDisc`
has local order at least `1` relative to `φ` on `U`. -/
theorem isOfOrderOn_one_implicitOneStepFlow {fDisc : E → E → E} {f : E → E} {φ : ℝ → E → E}
    {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 (Function.uncurry fDisc) (U ×ˢ U))
    (hcons : ∀ x ∈ U, fDisc x x = f x)
    (hφ : ∀ x₀ ∈ U, ∃ r > 0, ∃ δ > 0, Metric.ball x₀ r ⊆ U ∧
      ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) (Function.uncurry φ)
        (Set.Ioo (-δ) δ ×ˢ Metric.ball x₀ r) ∧
      ∀ x ∈ Metric.ball x₀ r, φ 0 x = x ∧ HasDerivAt (fun τ ↦ φ τ x) (f x) 0) :
    IsOfOrderOn (implicitOneStepFlow fDisc) φ 1 U := by
  rw [isOfOrderOn_iff]
  intro x₀ hx₀
  obtain ⟨R₁, hR₁, M, hM, L, hL, hcb_U, hM_bd, hL_lip⟩ :=
    exists_closedBall_bound_and_lipschitz hU hf hx₀
  have hball_R₁_U : Metric.ball x₀ R₁ ⊆ U := Metric.ball_subset_closedBall.trans hcb_U
  have hf_R₁ : ContDiffOn ℝ ((0 + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry fDisc)
      (Metric.ball x₀ R₁ ×ˢ Metric.ball x₀ R₁) :=
    (by simpa using hf : ContDiffOn ℝ ((0 + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry fDisc)
      (U ×ˢ U)).mono (Set.prod_mono hball_R₁_U hball_R₁_U)
  obtain ⟨R₀, _, r_Φ, hr_Φ, δ_Φ, hδ_Φ, hr_Φ_le, hR₀_R₁, _, hsol, _⟩ :=
    exists_ball_implicitOneStepFlow_spec Metric.isOpen_ball hf_R₁ (Metric.mem_ball_self hR₁)
  obtain ⟨r_φ, hr_φ, δ_φ, hδ_φ, _, hφ_cd, hφ_init⟩ := hφ x₀ hx₀
  obtain ⟨r_φ', hr_φ', δ_φ', hδ_φ', M_φ, hM_φ, _, hφ_rem⟩ :=
    exists_ball_taylor_one_bound hr_φ hδ_φ hφ_cd hφ_init
  let r_out : ℝ := min r_Φ r_φ'
  have hball_out_R₁ : Metric.ball x₀ r_out ⊆ Metric.ball x₀ R₁ :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans
      ((Metric.ball_subset_ball hr_Φ_le).trans hR₀_R₁)
  refine ⟨r_out, lt_min hr_Φ hr_φ', min δ_Φ δ_φ', lt_min hδ_Φ hδ_φ', L * M + M_φ, by positivity,
    hball_out_R₁.trans hball_R₁_U, fun x hx τ hτ ↦ ?_⟩
  have hx_cb : x ∈ Metric.closedBall x₀ R₁ := Metric.ball_subset_closedBall (hball_out_R₁ hx)
  obtain ⟨hΦ_R₀, hΦ_eq⟩ :=
    hsol x (Metric.ball_subset_ball (min_le_left _ _) hx) τ (lt_of_lt_of_le hτ (min_le_left _ _))
  have hΦ_cb : implicitOneStepFlow fDisc τ x ∈ Metric.closedBall x₀ R₁ :=
    Metric.ball_subset_closedBall (hR₀_R₁ hΦ_R₀)
  have hstep_norm : ‖implicitOneStepFlow fDisc τ x - x‖ ≤ M * |τ| := by
    rw [hΦ_eq, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM_bd _ hΦ_cb x hx_cb) (abs_nonneg τ)
  have hid : implicitOneStepFlow fDisc τ x - (x + τ • f x) =
      τ • (fDisc (implicitOneStepFlow fDisc τ x) x - fDisc x x) := by
    rw [← sub_sub, hΦ_eq, ← hcons x (hcb_U hx_cb), ← smul_sub]
  have hterm1 : ‖implicitOneStepFlow fDisc τ x - (x + τ • f x)‖ ≤ L * M * |τ| ^ 2 := by
    rw [hid, norm_smul, Real.norm_eq_abs]
    calc |τ| * ‖fDisc (implicitOneStepFlow fDisc τ x) x - fDisc x x‖
        ≤ |τ| * (L * ‖implicitOneStepFlow fDisc τ x - x‖) :=
          mul_le_mul_of_nonneg_left (hL_lip _ hΦ_cb x hx_cb x hx_cb) (abs_nonneg τ)
      _ ≤ |τ| * (L * (M * |τ|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep_norm hL.le) (abs_nonneg τ)
      _ = L * M * |τ| ^ 2 := by ring
  have hterm2 := hφ_rem x (Metric.ball_subset_ball (min_le_right _ _) hx) τ
    (lt_of_lt_of_le hτ (min_le_right _ _))
  calc ‖implicitOneStepFlow fDisc τ x - φ τ x‖
      = ‖(implicitOneStepFlow fDisc τ x - (x + τ • f x)) - (φ τ x - (x + τ • f x))‖ := by abel_nf
    _ ≤ ‖implicitOneStepFlow fDisc τ x - (x + τ • f x)‖ + ‖φ τ x - (x + τ • f x)‖ :=
          norm_sub_le _ _
    _ ≤ L * M * |τ| ^ 2 + M_φ * |τ| ^ 2 := add_le_add hterm1 hterm2
    _ = (L * M + M_φ) * |τ| ^ (1 + 1) := by ring

/-- Second-order local accuracy on a real Banach space: if `fDisc` is `C³`, consistent with `f`
(`fDisc x x = f x`), and swap-symmetric on `U`, and `φ` is locally time-symmetric on `U` and
locally `C³` solving `(d/dτ) φ τ x|_{τ=0} = f x`, then `implicitOneStepFlow fDisc` has local order
at least `2` relative to `φ` on `U`. -/
theorem isOfOrderOn_two_implicitOneStepFlow {fDisc : E → E → E} {f : E → E} {φ : ℝ → E → E}
    {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ((3 : ℕ) : WithTop ℕ∞) (Function.uncurry fDisc) (U ×ˢ U))
    (hcons : ∀ x ∈ U, fDisc x x = f x)
    (hsym : ∀ x ∈ U, ∀ y ∈ U, fDisc x y = fDisc y x)
    (hφ_sym : IsSymmetricOneStepOn φ U)
    (hφ_reg : ∀ x₀ ∈ U, ∃ r > 0, ∃ δ > 0, Metric.ball x₀ r ⊆ U ∧
      ContDiffOn ℝ ((3 : ℕ) : WithTop ℕ∞) (Function.uncurry φ)
        (Set.Ioo (-δ) δ ×ˢ Metric.ball x₀ r) ∧
      ∀ x ∈ Metric.ball x₀ r, HasDerivAt (fun τ ↦ φ τ x) (f x) 0) :
    IsOfOrderOn (implicitOneStepFlow fDisc) φ 2 U := by
  have hf1 : ContDiffOn ℝ 1 (Function.uncurry fDisc) (U ×ˢ U) := hf.of_le (by norm_cast)
  have hΦ_sym : IsSymmetricOneStepOn (implicitOneStepFlow fDisc) U :=
    isSymmetricOneStepOn_implicitOneStepFlow hU hf1 hsym
  have hφ_zero : ∀ x ∈ U, φ 0 x = x := (isSymmetricOneStepOn_iff.mp hφ_sym).1
  have hOrd1 : IsOfOrderOn (implicitOneStepFlow fDisc) φ 1 U := by
    refine isOfOrderOn_one_implicitOneStepFlow hU hf1 hcons fun x₀ hx₀ ↦ ?_
    obtain ⟨r, hr, δ, hδ, hball, hcd, hd0⟩ := hφ_reg x₀ hx₀
    exact ⟨r, hr, δ, hδ, hball, hcd.of_le (by norm_cast),
      fun x hx ↦ ⟨hφ_zero x (hball hx), hd0 x hx⟩⟩
  rw [isOfOrderOn_iff]; intro x₀ hx₀
  obtain ⟨_, _, r_Φ, hr_Φ, δ_Φ, hδ_Φ, _, _, hΦ_cd, _, _⟩ :=
    exists_ball_implicitOneStepFlow_spec (n := 2) hU hf hx₀
  obtain ⟨r_φ, hr_φ, δ_φ, hδ_φ, hball_φ, hφ_cd, _⟩ := hφ_reg x₀ hx₀
  let V : Set E := Metric.ball x₀ (min r_Φ r_φ)
  have hV_open : IsOpen V := Metric.isOpen_ball
  have hVU : V ⊆ U := (Metric.ball_subset_ball (min_le_right _ _)).trans hball_φ
  have hOrd2_V : IsOfOrderOn (implicitOneStepFlow fDisc) φ 2 V :=
    (hΦ_sym.mono_open hV_open hVU).isOfOrderOn_two_of_one hV_open (lt_min hδ_Φ hδ_φ)
      (hφ_sym.mono_open hV_open hVU)
      (hΦ_cd.mono (Set.prod_mono
        (Set.Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
        (Metric.ball_subset_ball (min_le_left _ _))))
      (hφ_cd.mono (Set.prod_mono
        (Set.Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _))
        (Metric.ball_subset_ball (min_le_right _ _))))
      (hOrd1.mono_open hV_open hVU)
  obtain ⟨r', hr', δ', hδ', C, hC, hball_V, hbound⟩ :=
    isOfOrderOn_iff.mp hOrd2_V x₀ (Metric.mem_ball_self (lt_min hr_Φ hr_φ))
  exact ⟨r', hr', δ', hδ', C, hC, hball_V.trans hVU, hbound⟩

end ImplicitBanachFlow

/-! ### 3. Canonical Local Autonomous ODE Flow on Open Subsets -/

section LocalODEFlowNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Predicate stating that `y` is reached from `x` at time `τ` along an integral curve `γ` of the
autonomous ODE `γ' t = f (γ t)` remaining inside `U` on an open time interval `(a, b)` containing
`0` and `τ`. -/
@[expose] def HasLocalIntegralCurveOn (f : E → E) (U : Set E) (τ : ℝ) (x y : E) : Prop :=
  ∃ a < 0, ∃ b > 0, Set.uIcc 0 τ ⊆ Set.Ioo a b ∧
    ∃ γ : ℝ → E, γ 0 = x ∧ γ τ = y ∧ ∀ t ∈ Set.Ioo a b, γ t ∈ U ∧ HasDerivAt γ (f (γ t)) t

/-- Definitional unfolding of `HasLocalIntegralCurveOn`. -/
lemma hasLocalIntegralCurveOn_def (f : E → E) (U : Set E) (τ : ℝ) (x y : E) :
    HasLocalIntegralCurveOn f U τ x y = (∃ a < 0, ∃ b > 0, Set.uIcc 0 τ ⊆ Set.Ioo a b ∧
      ∃ γ : ℝ → E, γ 0 = x ∧ γ τ = y ∧ ∀ t ∈ Set.Ioo a b, γ t ∈ U ∧ HasDerivAt γ (f (γ t)) t) := rfl

/-- Equivalence characterization of `HasLocalIntegralCurveOn`. -/
lemma hasLocalIntegralCurveOn_iff {f : E → E} {U : Set E} {τ : ℝ} {x y : E} :
    HasLocalIntegralCurveOn f U τ x y ↔ ∃ a < 0, ∃ b > 0, Set.uIcc 0 τ ⊆ Set.Ioo a b ∧
      ∃ γ : ℝ → E, γ 0 = x ∧ γ τ = y ∧ ∀ t ∈ Set.Ioo a b, γ t ∈ U ∧ HasDerivAt γ (f (γ t)) t :=
  Iff.rfl

/-- Canonical local autonomous ODE flow on a subset `U ⊆ E`: selects a terminal state `y` satisfying
`HasLocalIntegralCurveOn f U τ x y` whenever one exists, and defaults to `x` otherwise. -/
@[expose] noncomputable def localODEFlow (f : E → E) (U : Set E) (τ : ℝ) (x : E) : E := by
  classical exact if h : ∃ y, HasLocalIntegralCurveOn f U τ x y then h.choose else x

/-- Definitional unfolding of `localODEFlow`. -/
lemma localODEFlow_def (f : E → E) (U : Set E) (τ : ℝ) (x : E) :
    localODEFlow f U τ x =
      (by classical exact if h : ∃ y, HasLocalIntegralCurveOn f U τ x y then h.choose else x) :=
  rfl

/-- Unconditional zero-time identity `localODEFlow f U 0 x = x`. -/
@[simp, grind =] theorem localODEFlow_zero (f : E → E) (U : Set E) (x : E) :
    localODEFlow f U 0 x = x := by
  rw [localODEFlow_def]; classical
  split_ifs with h
  · obtain ⟨_, _, _, _, _, γ, hγ0, hγτ, _⟩ := h.choose_spec; exact hγτ.symm.trans hγ0
  · rfl

/-- Uniqueness of terminal states of local integral curves on an open subset `U` for a `C¹`
autonomous vector field `f`: if `HasLocalIntegralCurveOn f U τ x y₁` and
`HasLocalIntegralCurveOn f U τ x y₂`, then `y₁ = y₂`. -/
theorem HasLocalIntegralCurveOn.unique {f : E → E} {U : Set E} {τ : ℝ} {x y₁ y₂ : E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (h₁ : HasLocalIntegralCurveOn f U τ x y₁)
    (h₂ : HasLocalIntegralCurveOn f U τ x y₂) : y₁ = y₂ := by
  -- Step 1: Restrict both curves to the common open interval `I` containing `0` and `τ`.
  obtain ⟨a₁, ha₁, b₁, hb₁, hsub₁, γ₁, hγ₁0, hγ₁τ, hγ₁⟩ := h₁
  obtain ⟨a₂, ha₂, b₂, hb₂, hsub₂, γ₂, hγ₂0, hγ₂τ, hγ₂⟩ := h₂
  let I : Set ℝ := Set.Ioo (max a₁ a₂) (min b₁ b₂)
  have hI_sub₁ : I ⊆ Set.Ioo a₁ b₁ := fun t ht ↦
    ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  have hI_sub₂ : I ⊆ Set.Ioo a₂ b₂ := fun t ht ↦
    ⟨lt_of_le_of_lt (le_max_right _ _) ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
  have h0_I : (0 : ℝ) ∈ I := ⟨max_lt ha₁ ha₂, lt_min hb₁ hb₂⟩
  have hτ_u : τ ∈ Set.uIcc 0 τ := Set.right_mem_uIcc
  have hτ_I : τ ∈ I := ⟨max_lt (hsub₁ hτ_u).1 (hsub₂ hτ_u).1,
    lt_min (hsub₁ hτ_u).2 (hsub₂ hτ_u).2⟩
  have hI_conn : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Ioo
  -- Step 2: Show the coincidence locus `A = {t ∈ I | γ₁ t = γ₂ t}` is clopen in `I`.
  let A : Set I := {t : I | γ₁ t.1 = γ₂ t.1}
  have hγ₁_cont : Continuous (fun t : I ↦ γ₁ t.1) :=
    continuousOn_iff_continuous_domRestrict.mp fun s hs ↦
      (hγ₁ s (hI_sub₁ hs)).2.continuousAt.continuousWithinAt
  have hγ₂_cont : Continuous (fun t : I ↦ γ₂ t.1) :=
    continuousOn_iff_continuous_domRestrict.mp fun s hs ↦
      (hγ₂ s (hI_sub₂ hs)).2.continuousAt.continuousWithinAt
  have hA_open : IsOpen A := by
    rw [isOpen_iff_mem_nhds]; intro t₀ ht₀
    let z₀ : E := γ₁ t₀.1
    have hz₀_U : z₀ ∈ U := (hγ₁ t₀.1 (hI_sub₁ t₀.2)).1
    let L : ℝ := ‖fderiv ℝ f z₀‖ + 1
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hz₀_U)
      (((hf.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt
        (hU.mem_nhds hz₀_U)).norm.preimage_mem_nhds (Iio_mem_nhds (lt_add_one _))))
    have hlip_ball : LipschitzOnWith L.toNNReal f (Metric.ball z₀ ρ) := by
      refine LipschitzOnWith.of_dist_le_mul fun w₁ hw₁ w₂ hw₂ ↦ ?_
      rw [Real.coe_toNNReal L (by positivity), dist_eq_norm, dist_eq_norm]
      exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := f) (f' := fderiv ℝ f) (s := Metric.ball z₀ ρ)
        (fun w hw ↦ ((hf.contDiffAt (hU.mem_nhds (hρ_sub hw).1)).differentiableAt
          one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
        (fun w hw ↦ (hρ_sub hw).2.le) (convex_ball z₀ ρ) hw₂ hw₁
    have hI_nhds : I ∈ 𝓝 t₀.1 := isOpen_Ioo.mem_nhds t₀.2
    have hγ₁_ball : ∀ᶠ s in 𝓝 t₀.1, γ₁ s ∈ Metric.ball z₀ ρ :=
      (hγ₁ t₀.1 (hI_sub₁ t₀.2)).2.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds z₀ hρ)
    have hγ₂_ball : ∀ᶠ s in 𝓝 t₀.1, γ₂ s ∈ Metric.ball z₀ ρ :=
      (hγ₂ t₀.1 (hI_sub₂ t₀.2)).2.continuousAt.preimage_mem_nhds
        (by rw [show γ₂ t₀.1 = z₀ from ht₀.symm]; exact Metric.ball_mem_nhds z₀ hρ)
    have hev_eq : γ₁ =ᶠ[𝓝 t₀.1] γ₂ :=
      ODE_solution_unique_of_eventually (v := fun _ ↦ f) (s := fun _ ↦ Metric.ball z₀ ρ)
        (Filter.Eventually.of_forall fun _ ↦ hlip_ball)
        (by filter_upwards [hI_nhds, hγ₁_ball] with s hsI hsB
            exact ⟨(hγ₁ s (hI_sub₁ hsI)).2, hsB⟩)
        (by filter_upwards [hI_nhds, hγ₂_ball] with s hsI hsB
            exact ⟨(hγ₂ s (hI_sub₂ hsI)).2, hsB⟩) ht₀
    exact continuous_subtype_val.continuousAt.eventually hev_eq
  have hA_univ : A = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_eq hγ₁_cont hγ₂_cont, hA_open⟩ ⟨⟨0, h0_I⟩, hγ₁0.trans hγ₂0.symm⟩
  have hτ_mem_A : (⟨τ, hτ_I⟩ : I) ∈ A := hA_univ ▸ Set.mem_univ _
  exact hγ₁τ.symm.trans (hτ_mem_A.trans hγ₂τ)

/-- On an open subset `U` where `f` is `C¹`, `localODEFlow f U τ x` equals `y` for *every* witness
`y` satisfying `HasLocalIntegralCurveOn f U τ x y` (eliminating any `Classical.choice`
dependence). -/
theorem HasLocalIntegralCurveOn.localODEFlow_eq {f : E → E} {U : Set E} {τ : ℝ} {x y : E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (h : HasLocalIntegralCurveOn f U τ x y) :
    localODEFlow f U τ x = y := by
  rw [localODEFlow_def]; classical
  split_ifs with hex
  · exact hex.choose_spec.unique hU hf h
  · exact False.elim (hex ⟨y, h⟩)

end LocalODEFlowNormed

section LocalODEFlowFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma uIcc_zero_subset_Ioo {δ τ : ℝ} (hδ : 0 < δ) (hτ : τ ∈ Set.Ioo (-δ) δ) :
    Set.uIcc 0 τ ⊆ Set.Ioo (-δ) δ := fun s hs ↦ by
  rcases le_total 0 τ with h0 | h0
  · rw [Set.uIcc_of_le h0] at hs; exact ⟨(neg_lt_zero.mpr hδ).trans_le hs.1, hs.2.trans_lt hτ.2⟩
  · rw [Set.uIcc_of_ge h0] at hs; exact ⟨hτ.1.trans_le hs.1, hs.2.trans_lt hδ⟩

/-- Smooth bump localization of `localODEFlow` on a finite-dimensional real normed space: if
`U ⊆ E` is open and `f` is `C^(n+1)` on `U`, then around every `x₀ ∈ U` there exist `r₀ > 0` and
`δ₀ > 0` with `Metric.ball x₀ r₀ ⊆ U` such that `Function.uncurry (localODEFlow f U)` is jointly
`C^(n+1)` on `(-δ₀, δ₀) × Metric.ball x₀ r₀` and solves `(d/ds) localODEFlow f U s x|_{s=τ} =
f (localODEFlow f U τ x)` in `U`. -/
theorem exists_ball_localODEFlow_spec {f : E → E} {U : Set E} {n : ℕ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f U) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ r₀ > 0, ∃ δ₀ > 0, Metric.ball x₀ r₀ ⊆ U ∧
      ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry (localODEFlow f U))
        (Set.Ioo (-δ₀) δ₀ ×ˢ Metric.ball x₀ r₀) ∧
      ∀ x ∈ Metric.ball x₀ r₀, ∀ τ ∈ Set.Ioo (-δ₀) δ₀,
        localODEFlow f U τ x ∈ U ∧
          HasDerivAt (fun s ↦ localODEFlow f U s x) (f (localODEFlow f U τ x)) τ := by
  -- Step 1: Localize `f` via a smooth compactly supported bump function `χ` inside `B(x₀, 2R) ⊆ U`.
  obtain ⟨η, hη, hη_U⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx₀)
  let R : ℝ := η / 3
  have hR_pos : 0 < R := by positivity
  have hcb2R_U : Metric.closedBall x₀ (2 * R) ⊆ U := fun y hy ↦
    hη_U (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy).trans_lt (by dsimp [R]; linarith)))
  let χ : ContDiffBump x₀ :=
    { rIn := R, rOut := 2 * R, rIn_pos := hR_pos, rIn_lt_rOut := by linarith }
  let v : E → E := fun y ↦ χ y • f y
  have hv_cd : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) v :=
    hf.contDiff_smul_of_tsupport_subset hU χ.contDiff.contDiffOn (χ.tsupport_eq.symm ▸ hcb2R_U)
  have hv_cpt : HasCompactSupport v :=
    HasCompactSupport.intro (ProperSpace.isCompact_closedBall x₀ (2 * R)) fun y hy ↦ by
      simp [v, χ.zero_of_le_dist (le_of_not_ge (Metric.mem_closedBall.not.mp hy))]
  -- Step 2: Form the global `C^(n+1)` flow `ψ` of `v` via `TauCeti.flowOfLipschitz`.
  obtain ⟨K_lip, hv_lip⟩ :=
    (hv_cd.of_le (by norm_cast; omega)).lipschitzWith_of_hasCompactSupport hv_cpt one_ne_zero
  let ψ : Flow ℝ E := TauCeti.flowOfLipschitz v hv_lip
  have hψ_cd : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry ψ) :=
    TauCeti.contDiff_flowOfLipschitz n v hv_lip (by exact_mod_cast hv_cd)
  -- Step 3: Keep trajectories inside `B(x₀, R)` on `(-ρ, ρ) × B(x₀, r₀)` to match `localODEFlow`.
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp
    (hψ_cd.continuous.continuousAt.preimage_mem_nhds (x := ((0 : ℝ), x₀))
      (by simpa [ψ] using Metric.ball_mem_nhds x₀ hR_pos))
  let r₀ : ℝ := min R ρ
  have hr₀_U : Metric.ball x₀ r₀ ⊆ U :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans
      (Metric.ball_subset_closedBall.trans
        ((Metric.closedBall_subset_closedBall (by linarith)).trans hcb2R_U))
  have hψ_in_R : ∀ x ∈ Metric.ball x₀ r₀, ∀ t ∈ Set.Ioo (-ρ) ρ, ψ t x ∈ Metric.ball x₀ R := by
    intro x hx t ht
    change Function.uncurry ψ (t, x) ∈ Metric.ball x₀ R
    apply hρ_sub
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨ht, lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right _ _)⟩
  have hf1 : ContDiffOn ℝ 1 f U := hf.of_le (by norm_cast; omega)
  have hψ_ode : ∀ x ∈ Metric.ball x₀ r₀, ∀ t ∈ Set.Ioo (-ρ) ρ,
      ψ t x ∈ U ∧ HasDerivAt (fun s ↦ ψ s x) (f (ψ t x)) t := fun x hx t ht ↦ by
    have hmem_R : ψ t x ∈ Metric.closedBall x₀ R :=
      Metric.ball_subset_closedBall (hψ_in_R x hx t ht)
    have hmem_U : ψ t x ∈ U :=
      ((Metric.closedBall_subset_closedBall (by linarith)).trans hcb2R_U) hmem_R
    have hv_eq : v (ψ t x) = f (ψ t x) := by
      dsimp [v]; rw [χ.one_of_mem_closedBall hmem_R, one_smul]
    exact ⟨hmem_U, hv_eq ▸ TauCeti.hasDerivAt_flowOfLipschitz hv_lip x t⟩
  have hloc_eq_ψ : ∀ x ∈ Metric.ball x₀ r₀, ∀ τ ∈ Set.Ioo (-ρ) ρ,
      localODEFlow f U τ x = ψ τ x := fun x hx τ hτ ↦
    HasLocalIntegralCurveOn.localODEFlow_eq hU hf1 ⟨-ρ, neg_lt_zero.mpr hρ, ρ, hρ,
      uIcc_zero_subset_Ioo hρ hτ, fun s ↦ ψ s x, Flow.map_zero_apply ψ x, rfl, hψ_ode x hx⟩
  refine ⟨r₀, lt_min hR_pos hρ, ρ, hρ, hr₀_U,
    hψ_cd.contDiffOn.congr (fun q hq ↦ hloc_eq_ψ q.2 hq.2 q.1 hq.1), fun x hx τ hτ ↦ ?_⟩
  have heq_τ := hloc_eq_ψ x hx τ hτ
  obtain ⟨hmem_U, hderiv_ψ⟩ := hψ_ode x hx τ hτ
  refine ⟨heq_τ.symm ▸ hmem_U, ?_⟩
  rw [heq_τ]
  exact hderiv_ψ.congr_of_eventuallyEq
    (by filter_upwards [isOpen_Ioo.mem_nhds hτ] with s hs using hloc_eq_ψ x hx s hs)

/-- On a finite-dimensional real normed space, the canonical local ODE flow `localODEFlow f U` of a
`C¹` vector field `f` on an open set `U` is locally time-symmetric on `U`. -/
theorem isSymmetricOneStepOn_localODEFlow {f : E → E} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) :
    IsSymmetricOneStepOn (localODEFlow f U) U := by
  rw [isSymmetricOneStepOn_iff]
  refine ⟨fun x _ ↦ localODEFlow_zero f U x, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨r₀, hr₀, δ₀, hδ₀, hr₀_U, _, hode⟩ :=
    exists_ball_localODEFlow_spec (n := 0) hU (by simpa using hf) hx₀
  refine ⟨r₀, hr₀, δ₀ / 2, half_pos hδ₀, hr₀_U, fun x hx τ hτ ↦ ?_⟩
  have hcurve : HasLocalIntegralCurveOn f U (-τ) (localODEFlow f U τ x) x := by
    refine ⟨-(δ₀ / 2), neg_lt_zero.mpr (half_pos hδ₀), δ₀ / 2, half_pos hδ₀,
      uIcc_zero_subset_Ioo (half_pos hδ₀) (abs_lt.mp (by simpa using hτ)),
      fun t ↦ localODEFlow f U (t + τ) x, by simp, by simp, fun t ht ↦ ?_⟩
    have hτ_ioo := abs_lt.mp hτ
    obtain ⟨hmem_U, hd⟩ := hode x hx (t + τ)
      ⟨by linarith [ht.1, hτ_ioo.1], by linarith [ht.2, hτ_ioo.2]⟩
    have hd' : HasDerivAt (fun s ↦ localODEFlow f U s x) (f (localODEFlow f U (t + τ) x))
        (id t + τ) := hd
    exact ⟨hmem_U, by simpa [Function.comp_def] using hd'.scomp t ((hasDerivAt_id t).add_const τ)⟩
  exact hcurve.localODEFlow_eq hU hf

/-- Master finite-dimensional theorem for consistent swap-symmetric implicit one-step schemes: if
`U ⊆ E` is open, `fDisc` is `C³` on `U ×ˢ U`, consistent with `f` (`fDisc x x = f x` on `U`), and
swap-symmetric on `U` (`fDisc x y = fDisc y x` on `U`), then `implicitOneStepFlow fDisc` is locally
time-symmetric on `U` and has local order at least `2` relative to `localODEFlow f U` on `U`. -/
theorem isOfOrderOn_two_implicitOneStepFlow_localODEFlow {fDisc : E → E → E} {f : E → E}
    {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ((3 : ℕ) : WithTop ℕ∞) (Function.uncurry fDisc) (U ×ˢ U))
    (hcons : ∀ x ∈ U, fDisc x x = f x)
    (hsym : ∀ x ∈ U, ∀ y ∈ U, fDisc x y = fDisc y x) :
    IsSymmetricOneStepOn (implicitOneStepFlow fDisc) U ∧
      IsOfOrderOn (implicitOneStepFlow fDisc) (localODEFlow f U) 2 U := by
  have hf_vec : ContDiffOn ℝ ((3 : ℕ) : WithTop ℕ∞) f U :=
    (hf.comp (contDiff_id.prodMk contDiff_id).contDiffOn fun x hx ↦ ⟨hx, hx⟩).congr
      fun x hx ↦ (hcons x hx).symm
  have hΦ_sym : IsSymmetricOneStepOn (implicitOneStepFlow fDisc) U :=
    isSymmetricOneStepOn_implicitOneStepFlow hU (hf.of_le (by norm_cast)) hsym
  have hφ_sym : IsSymmetricOneStepOn (localODEFlow f U) U :=
    isSymmetricOneStepOn_localODEFlow hU (hf_vec.of_le (by norm_cast))
  refine ⟨hΦ_sym, isOfOrderOn_two_implicitOneStepFlow hU hf hcons hsym hφ_sym fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨r₀, hr₀, δ₀, hδ₀, hr₀_U, hcd, hode⟩ :=
    exists_ball_localODEFlow_spec (n := 2) hU hf_vec hx₀
  refine ⟨r₀, hr₀, δ₀, hδ₀, hr₀_U, hcd, fun x hx ↦ ?_⟩
  have hd0 := (hode x hx 0 ⟨neg_lt_zero.mpr hδ₀, hδ₀⟩).2
  rwa [localODEFlow_zero] at hd0

end LocalODEFlowFiniteDim

/-! ### 4. Nonlinear Riccati Benchmark on `(0, ∞)` -/

section RiccatiBenchmark

/-- Symmetric geometric-mean discrete vector field `riccatiGeomMeanDisc x₁ x₀ = x₁ * x₀` for the
nonlinear blow-up Riccati ODE `x' = x ^ 2` on `(0, ∞)`. -/
@[expose] def riccatiGeomMeanDisc (x₁ x₀ : ℝ) : ℝ := x₁ * x₀

/-- Definitional unfolding of `riccatiGeomMeanDisc`. -/
lemma riccatiGeomMeanDisc_def (x₁ x₀ : ℝ) : riccatiGeomMeanDisc x₁ x₀ = x₁ * x₀ := rfl

/-- Pointwise evaluation of `riccatiGeomMeanDisc`. -/
@[simp, grind =] lemma riccatiGeomMeanDisc_apply (x₁ x₀ : ℝ) :
    riccatiGeomMeanDisc x₁ x₀ = x₁ * x₀ := rfl

/-- Backward-Euler discrete vector field `riccatiBackwardEulerDisc x₁ x₀ = x₁ ^ 2` for the
nonlinear Riccati ODE `x' = x ^ 2` on `(0, ∞)`. -/
@[expose] def riccatiBackwardEulerDisc : ℝ → ℝ → ℝ := fun x₁ _ ↦ x₁ ^ 2

/-- Definitional unfolding of `riccatiBackwardEulerDisc`. -/
lemma riccatiBackwardEulerDisc_def (x₁ x₀ : ℝ) : riccatiBackwardEulerDisc x₁ x₀ = x₁ ^ 2 := rfl

/-- Pointwise evaluation of `riccatiBackwardEulerDisc`. -/
@[simp, grind =] lemma riccatiBackwardEulerDisc_apply (x₁ x₀ : ℝ) :
    riccatiBackwardEulerDisc x₁ x₀ = x₁ ^ 2 := rfl

private lemma contDiffOn_riccatiGeomMeanDisc (n : WithTop ℕ∞) (U : Set ℝ) :
    ContDiffOn ℝ n (Function.uncurry riccatiGeomMeanDisc) (U ×ˢ U) :=
  (contDiff_fst.mul contDiff_snd).contDiffOn

/-- The Picard-resolved implicit one-step flow of the symmetric geometric-mean Riccati
discretization `riccatiGeomMeanDisc` is locally time-symmetric on `(0, ∞)`. -/
theorem isSymmetricOneStepOn_implicitOneStepFlow_riccatiGeomMeanDisc :
    IsSymmetricOneStepOn (implicitOneStepFlow riccatiGeomMeanDisc) (Set.Ioi 0) :=
  (isOfOrderOn_two_implicitOneStepFlow_localODEFlow (f := fun x : ℝ ↦ x ^ 2) isOpen_Ioi
    (contDiffOn_riccatiGeomMeanDisc ((3 : ℕ) : WithTop ℕ∞) (Set.Ioi 0))
    (fun x _ ↦ (sq x).symm) (fun x _ y _ ↦ mul_comm x y)).1

/-- The Picard-resolved implicit one-step flow of `riccatiGeomMeanDisc` has local order at least
`2` relative to the canonical local Riccati ODE flow `localODEFlow (fun x ↦ x ^ 2) (Set.Ioi 0)` on
`(0, ∞)`. -/
theorem isOfOrderOn_two_riccatiGeomMeanDisc :
    IsOfOrderOn (implicitOneStepFlow riccatiGeomMeanDisc)
      (localODEFlow (fun x : ℝ ↦ x ^ 2) (Set.Ioi 0)) 2 (Set.Ioi 0) :=
  (isOfOrderOn_two_implicitOneStepFlow_localODEFlow (f := fun x : ℝ ↦ x ^ 2) isOpen_Ioi
    (contDiffOn_riccatiGeomMeanDisc ((3 : ℕ) : WithTop ℕ∞) (Set.Ioi 0))
    (fun x _ ↦ (sq x).symm) (fun x _ y _ ↦ mul_comm x y)).2

/-- The backward-Euler Riccati discrete vector field `riccatiBackwardEulerDisc` is not
swap-symmetric on `(0, ∞)`. -/
theorem not_swap_symm_riccatiBackwardEulerDisc :
    ¬ ∀ x ∈ Set.Ioi (0 : ℝ), ∀ y ∈ Set.Ioi (0 : ℝ),
      riccatiBackwardEulerDisc x y = riccatiBackwardEulerDisc y x := by
  intro hsym
  have h12 := hsym 1 zero_lt_one 2 zero_lt_two
  norm_num [riccatiBackwardEulerDisc] at h12

/-- The Picard-resolved implicit one-step flow of `riccatiBackwardEulerDisc` is not locally
time-symmetric on `(0, ∞)`. -/
theorem not_isSymmetricOneStepOn_implicitOneStepFlow_riccatiBackwardEulerDisc :
    ¬ IsSymmetricOneStepOn (implicitOneStepFlow riccatiBackwardEulerDisc) (Set.Ioi 0) := by
  intro hsym
  obtain ⟨r_sym, hr_sym, δ_sym, hδ_sym, _, hinv⟩ :=
    (isSymmetricOneStepOn_iff.mp hsym).2 1 zero_lt_one
  obtain ⟨_, _, r₀, hr₀, δ₀, hδ₀, _, _, hΦ_cd, hsol, _⟩ :=
    exists_ball_implicitOneStepFlow_spec (fDisc := riccatiBackwardEulerDisc) (U := Set.Ioi (0 : ℝ))
      (n := 0) isOpen_Ioi (contDiff_fst.pow 2).contDiffOn (x₀ := 1) zero_lt_one
  have hΦ_cont : ContinuousAt (Function.uncurry (implicitOneStepFlow riccatiBackwardEulerDisc))
      (0, 1) := hΦ_cd.continuousOn.continuousAt
    ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds
      ⟨⟨neg_lt_zero.mpr hδ₀, hδ₀⟩, Metric.mem_ball_self hr₀⟩)
  have hslice_cont : Filter.Tendsto
      (fun τ : ℝ ↦ implicitOneStepFlow riccatiBackwardEulerDisc τ 1) (𝓝 0) (𝓝 1) := by
    have h1 := hΦ_cont.tendsto.comp
      (continuous_id.prodMk (continuous_const (y := (1 : ℝ)))).continuousAt
    rw [Function.uncurry_apply_pair, implicitOneStepFlow_zero] at h1; exact h1
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), |τ| < δ_sym ∧ |τ| < δ₀ ∧
      implicitOneStepFlow riccatiBackwardEulerDisc τ 1 ∈ Metric.ball (1 : ℝ) r₀ := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ_sym) hδ_sym,
      Ioo_mem_nhds (neg_lt_zero.mpr hδ₀) hδ₀,
      hslice_cont.eventually (Metric.ball_mem_nhds 1 hr₀)] with τ h1 h2 h3
    exact ⟨abs_lt.mpr h1, abs_lt.mpr h2, h3⟩
  obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhds_iff.mp hev
  let τ : ℝ := η / 2
  have hτ_pos : 0 < τ := half_pos hη
  have hτ_mem : τ ∈ Metric.ball (0 : ℝ) η := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ_pos]; exact half_lt_self hη
  obtain ⟨hτ_sym, hτ_δ₀, hy₁_r₀⟩ := hη_sub hτ_mem
  let y₁ : ℝ := implicitOneStepFlow riccatiBackwardEulerDisc τ 1
  have hfwd : y₁ - 1 = τ * y₁ ^ 2 := by
    simpa [y₁, smul_eq_mul] using (hsol 1 (Metric.mem_ball_self hr₀) τ hτ_δ₀).2
  have hbwd_inv : implicitOneStepFlow riccatiBackwardEulerDisc (-τ) y₁ = 1 :=
    hinv 1 (Metric.mem_ball_self hr_sym) τ hτ_sym
  have hbwd : 1 - y₁ = (-τ) * (1 : ℝ) ^ 2 := by
    simpa [hbwd_inv, smul_eq_mul] using (hsol y₁ hy₁_r₀ (-τ) (by simpa using hτ_δ₀)).2
  rw [show y₁ = 1 + τ by linarith] at hfwd
  nlinarith [sq_pos_of_pos hτ_pos]

end RiccatiBenchmark

end NumericalAnalysis
