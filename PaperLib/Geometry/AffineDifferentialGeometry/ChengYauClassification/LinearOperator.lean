/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.ChartPullback
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Linearized Cheng–Yau Operator and Uniform Chart Coefficient Bounds

For an admissible weight `v : WeightedC2Alpha D r₀` and parameters `p, c : ℝ`, this file defines
the linearized elliptic operator
`L_{u,p,c} η = tr(g_u⁻¹ D²η) + p ⟪g_u⁻¹ ∇(log(-u)), ∇η⟫ - c η`
for `u = weightedPotential D v`, derives its Blaschke-chart pullback expression and uniform
ellipticity / `C^{0,1/2}` coefficient bounds, and constructs it as a bounded linear map
`linearOpCLM : WeightedC2Alpha D r₀ →L[ℝ] WeightedC0Alpha D r₀`.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace InnerProductSpace Gradient NNReal ContDiff
open Set Filter Topology Metric

namespace TauCeti

section LinearizedOperator

variable {n : ℕ} (D : SmoothStrictlyConvexDomain n)

local notation "E" => EuclideanSpace ℝ (Fin n)

private lemma ringInverse_comp_self' {A : E →L[ℝ] E} (hU : IsUnit A) :
    Ring.inverse A ∘L A = ContinuousLinearMap.id ℝ E :=
  Ring.inverse_mul_cancel A hU

private lemma self_comp_ringInverse' {A : E →L[ℝ] E} (hU : IsUnit A) :
    A ∘L Ring.inverse A = ContinuousLinearMap.id ℝ E :=
  Ring.mul_inverse_cancel A hU

/-- Parameterized linearized elliptic operator associated to a potential `u : E → ℝ`:
`L_{u,p,c} η(x) = tr(g_u(x)⁻¹ D²η(x)) + p ⟪g_u(x)⁻¹ ∇(log(-u))(x), ∇η(x)⟫ - c η(x)`. -/
def linearOp (u : E → ℝ) (p c : ℝ) (η : E → ℝ) (x : E) : ℝ :=
  LinearMap.trace ℝ E ((Ring.inverse (blaschkeMetricOf u x) ∘L fderiv ℝ (∇ η) x).toLinearMap) +
    p * ⟪Ring.inverse (blaschkeMetricOf u x) (∇ (fun y ↦ Real.log (-u y)) x), ∇ η x⟫_ℝ -
    c * η x

/-- The Cheng–Yau linearized operator at `u` (linearization of `-log((-u)^{n+2} det(D²u))`
under `u ↦ u e^{t η}`): `p = 2` and `c = 2 (n + 1)`. -/
def chengYauLinearOp (u : E → ℝ) (η : E → ℝ) (x : E) : ℝ :=
  linearOp u 2 (2 * ((n : ℝ) + 1)) η x

@[simp]
lemma chengYauLinearOp_eq_linearOp (u η : E → ℝ) (x : E) :
    chengYauLinearOp u η x = linearOp u 2 (2 * ((n : ℝ) + 1)) η x := rfl

@[simp]
lemma linearOp_const (u : E → ℝ) (p c k : ℝ) (x : E) :
    linearOp u p c (fun _ ↦ k) x = -c * k := by
  have hg : ∇ (fun _ : E ↦ k) = fun _ ↦ (0 : E) := by
    ext y i
    simp [gradient]
  simp [linearOp, hg]

lemma linearOp_add {u η₁ η₂ : E → ℝ} {p c : ℝ} {x : E}
    (h₁ : ContDiffAt ℝ 2 η₁ x) (h₂ : ContDiffAt ℝ 2 η₂ x) :
    linearOp u p c (fun y ↦ η₁ y + η₂ y) x =
      linearOp u p c η₁ x + linearOp u p c η₂ x := by
  have hg_ev : ∇ (fun y ↦ η₁ y + η₂ y) =ᶠ[𝓝 x] fun y ↦ ∇ η₁ y + ∇ η₂ y := by
    filter_upwards [h₁.eventually (by decide), h₂.eventually (by decide)] with y hy₁ hy₂
    exact gradient_add_apply (hy₁.differentiableAt (by norm_num))
      (hy₂.differentiableAt (by norm_num))
  have hdg₁ : DifferentiableAt ℝ (∇ η₁) x :=
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp _
      (h₁.fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num)
  have hdg₂ : DifferentiableAt ℝ (∇ η₂) x :=
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp _
      (h₂.fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num)
  have hgrad : ∇ (fun y ↦ η₁ y + η₂ y) x = ∇ η₁ x + ∇ η₂ x := hg_ev.eq_of_nhds
  have hhess : fderiv ℝ (∇ (fun y ↦ η₁ y + η₂ y)) x = fderiv ℝ (∇ η₁) x + fderiv ℝ (∇ η₂) x := by
    rw [hg_ev.fderiv_eq]
    exact (hdg₁.hasFDerivAt.add hdg₂.hasFDerivAt).fderiv
  simp only [linearOp, hgrad, hhess, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.toLinearMap_add, map_add, inner_add_right]
  ring

lemma linearOp_smul {u η : E → ℝ} {p c a : ℝ} {x : E} (hη : ContDiffAt ℝ 2 η x) :
    linearOp u p c (fun y ↦ a * η y) x = a * linearOp u p c η x := by
  have hg_ev : ∇ (fun y ↦ a * η y) =ᶠ[𝓝 x] fun y ↦ a • ∇ η y := by
    filter_upwards [hη.eventually (by decide)] with y hy
    exact gradient_const_mul_apply (hy.differentiableAt (by norm_num))
  have hdg : DifferentiableAt ℝ (∇ η) x :=
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp _
      (hη.fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num)
  have hgrad : ∇ (fun y ↦ a * η y) x = a • ∇ η x := hg_ev.eq_of_nhds
  have hhess : fderiv ℝ (∇ (fun y ↦ a * η y)) x = a • fderiv ℝ (∇ η) x := by
    rw [hg_ev.fderiv_eq]
    exact (hdg.hasFDerivAt.const_smul a).fderiv
  simp only [linearOp, hgrad, hhess, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul, inner_smul_right]
  ring

/-- Chart expression of `linearOp` for `u = weightedPotential D v` in the Blaschke chart centered
at `x₀`. -/
lemma linearOp_chartMap_eq {r₀ : D.ChartRadius} {v : WeightedC2Alpha D r₀}
    (hv : IsAdmissibleWeight D r₀ v) {p c : ℝ} {η : E → ℝ} {x₀ y : E}
    (hx₀ : x₀ ∈ D.domain) (hy : y ∈ closedBall (0 : E) (2 * r₀.val))
    (hη : ContDiffAt ℝ 2 η (D.chartMap x₀ y)) :
    linearOp (weightedPotential D v) p c η (D.chartMap x₀ y) =
      LinearMap.trace ℝ E ((Ring.inverse (pulledBackMetricOf D v x₀ y) ∘L
        fderiv ℝ (∇ (η ∘ D.chartMap x₀)) y).toLinearMap) +
      p * ⟪Ring.inverse (pulledBackMetricOf D v x₀ y)
        (chartLogGrad₀ D x₀ y + ∇ (v ∘ D.chartMap x₀) y), ∇ (η ∘ D.chartMap x₀) y⟫_ℝ -
      c * (η ∘ D.chartMap x₀) y := by
  set x := D.chartMap x₀ y
  have hx : x ∈ D.domain := r₀.mapsTo x₀ hx₀ hy
  set S := D.chartInvSqrt x₀
  have hS : S.toLinearMap.IsSymmetric :=
    isSymmetric_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀) (D.posDef_blaschkeMetric hx₀)
  have hSU : IsUnit S :=
    isUnit_of_forall_inner_pos (posDef_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀)
      (D.posDef_blaschkeMetric hx₀))
  set g_u := blaschkeMetricOf (weightedPotential D v) x
  have hgU : IsUnit g_u :=
    isUnit_of_forall_inner_pos (posDef_blaschkeMetricOf_weightedPotential D hv hx)
  have hA_eq : Ring.inverse (pulledBackMetricOf D v x₀ y) =
      Ring.inverse S ∘L Ring.inverse g_u ∘L Ring.inverse S := by
    have hU_pb : IsUnit (pulledBackMetricOf D v x₀ y) := by
      change IsUnit (S ∘L g_u ∘L S)
      exact hSU.mul (hgU.mul hSU)
    have hprod : (pulledBackMetricOf D v x₀ y) ∘L
        (Ring.inverse S ∘L Ring.inverse g_u ∘L Ring.inverse S) = ContinuousLinearMap.id ℝ E := by
      change (S ∘L g_u ∘L S) ∘L (Ring.inverse S ∘L Ring.inverse g_u ∘L Ring.inverse S) = _
      calc (S ∘L g_u ∘L S) ∘L (Ring.inverse S ∘L Ring.inverse g_u ∘L Ring.inverse S)
          = S ∘L g_u ∘L (S ∘L Ring.inverse S) ∘L Ring.inverse g_u ∘L Ring.inverse S := by
            simp only [ContinuousLinearMap.comp_assoc]
        _ = S ∘L (g_u ∘L Ring.inverse g_u) ∘L Ring.inverse S := by
            rw [self_comp_ringInverse' hSU, ContinuousLinearMap.id_comp,
              ContinuousLinearMap.comp_assoc]
        _ = ContinuousLinearMap.id ℝ E := by
            rw [self_comp_ringInverse' hgU, ContinuousLinearMap.id_comp,
              self_comp_ringInverse' hSU]
    calc Ring.inverse (pulledBackMetricOf D v x₀ y)
        = Ring.inverse (pulledBackMetricOf D v x₀ y) ∘L ContinuousLinearMap.id ℝ E := by simp
      _ = Ring.inverse (pulledBackMetricOf D v x₀ y) ∘L ((pulledBackMetricOf D v x₀ y) ∘L
            (Ring.inverse S ∘L Ring.inverse g_u ∘L Ring.inverse S)) := by rw [← hprod]
      _ = (Ring.inverse (pulledBackMetricOf D v x₀ y) ∘L pulledBackMetricOf D v x₀ y) ∘L
            (Ring.inverse S ∘L Ring.inverse g_u ∘L Ring.inverse S) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = Ring.inverse S ∘L Ring.inverse g_u ∘L Ring.inverse S := by
            rw [ringInverse_comp_self' hU_pb, ContinuousLinearMap.id_comp]
  have hhess : fderiv ℝ (∇ (η ∘ D.chartMap x₀)) y = S ∘L fderiv ℝ (∇ η) x ∘L S :=
    fderiv_gradient_comp_affine_apply hS hη
  have hgrad : ∇ (η ∘ D.chartMap x₀) y = S (∇ η x) :=
    gradient_comp_affine_apply hS (hη.differentiableAt (by norm_num))
  have htrace : LinearMap.trace ℝ E ((Ring.inverse (pulledBackMetricOf D v x₀ y) ∘L
      fderiv ℝ (∇ (η ∘ D.chartMap x₀)) y).toLinearMap) =
      LinearMap.trace ℝ E ((Ring.inverse g_u ∘L fderiv ℝ (∇ η) x).toLinearMap) := by
    rw [hA_eq, hhess]
    have hsimp : (Ring.inverse S ∘L Ring.inverse g_u ∘L Ring.inverse S) ∘L
        (S ∘L fderiv ℝ (∇ η) x ∘L S) =
        Ring.inverse S ∘L (Ring.inverse g_u ∘L fderiv ℝ (∇ η) x) ∘L S := by
      calc (Ring.inverse S ∘L Ring.inverse g_u ∘L Ring.inverse S) ∘L
            (S ∘L fderiv ℝ (∇ η) x ∘L S)
          = Ring.inverse S ∘L Ring.inverse g_u ∘L (Ring.inverse S ∘L S) ∘L
              fderiv ℝ (∇ η) x ∘L S := by simp only [ContinuousLinearMap.comp_assoc]
        _ = Ring.inverse S ∘L (Ring.inverse g_u ∘L fderiv ℝ (∇ η) x) ∘L S := by
            rw [ringInverse_comp_self' hSU, ContinuousLinearMap.id_comp]
            simp only [ContinuousLinearMap.comp_assoc]
    rw [hsimp, trace_conj_ringInverse hSU]
  have hlog_eq : chartLogGrad₀ D x₀ y + ∇ (v ∘ D.chartMap x₀) y =
      S (∇ (fun z ↦ Real.log (-weightedPotential D v z)) x) := by
    have hlog_ev : (fun z ↦ Real.log (-weightedPotential D v z)) =ᶠ[𝓝 x]
        fun z ↦ Real.log (-D.u₀ z) + v z := by
      filter_upwards [D.isOpen_domain.mem_nhds hx] with z hz
      rw [weightedPotential_apply, ← neg_mul, Real.log_mul (D.neg_u₀_pos_of_mem hz).ne'
        (Real.exp_pos _).ne', Real.log_exp]
    have hdu₀ : DifferentiableAt ℝ (fun z ↦ Real.log (-D.u₀ z)) x :=
      (hasFDerivAt_log_neg
        ((D.contDiffOn_u₀.contDiffAt (D.isOpen_domain.mem_nhds hx)).differentiableAt (by simp))
        (D.neg_u₀_pos_of_mem hx)).differentiableAt
    have hdv : DifferentiableAt ℝ v x :=
      (v.contDiffOn.contDiffAt (D.isOpen_domain.mem_nhds hx)).differentiableAt (by norm_num)
    have hgrad_sum : ∇ (fun z ↦ Real.log (-weightedPotential D v z)) x =
        ∇ (fun z ↦ Real.log (-D.u₀ z)) x + ∇ v x := by
      have heq_f : fderiv ℝ (fun z ↦ Real.log (-weightedPotential D v z)) x =
          fderiv ℝ (fun z ↦ Real.log (-D.u₀ z) + v z) x := hlog_ev.fderiv_eq
      rw [gradient, heq_f]
      exact gradient_add_apply hdu₀ hdv
    have hgv : ∇ (v ∘ D.chartMap x₀) y = S (∇ v x) := gradient_comp_affine_apply hS hdv
    rw [hgrad_sum, map_add, chartLogGrad₀_eq_chartInvSqrt D hx₀ hx, hgv]
  have hdrift : ⟪Ring.inverse (pulledBackMetricOf D v x₀ y)
      (chartLogGrad₀ D x₀ y + ∇ (v ∘ D.chartMap x₀) y), ∇ (η ∘ D.chartMap x₀) y⟫_ℝ =
      ⟪Ring.inverse g_u (∇ (fun z ↦ Real.log (-weightedPotential D v z)) x), ∇ η x⟫_ℝ := by
    rw [hA_eq, hlog_eq, hgrad]
    simp only [ContinuousLinearMap.comp_apply]
    have hLS : Ring.inverse S (S (∇ (fun z ↦ Real.log (-weightedPotential D v z)) x)) =
        ∇ (fun z ↦ Real.log (-weightedPotential D v z)) x := by
      simpa [ContinuousLinearMap.comp_apply] using
        DFunLike.congr_fun (Ring.inverse_mul_cancel S hSU) _
    rw [hLS]
    have hs := hS (Ring.inverse S (Ring.inverse g_u
      (∇ (fun z ↦ Real.log (-weightedPotential D v z)) x))) (∇ η x)
    change ⟪S (Ring.inverse S (Ring.inverse g_u
        (∇ (fun z ↦ Real.log (-weightedPotential D v z)) x))), ∇ η x⟫_ℝ =
      ⟪Ring.inverse S (Ring.inverse g_u
        (∇ (fun z ↦ Real.log (-weightedPotential D v z)) x)), S (∇ η x)⟫_ℝ at hs
    rw [← hs]
    have hRS : S (Ring.inverse S (Ring.inverse g_u
        (∇ (fun z ↦ Real.log (-weightedPotential D v z)) x))) =
        Ring.inverse g_u (∇ (fun z ↦ Real.log (-weightedPotential D v z)) x) := by
      simpa [ContinuousLinearMap.comp_apply] using
        DFunLike.congr_fun (Ring.mul_inverse_cancel S hSU) _
    rw [hRS]
  rw [linearOp, htrace, hdrift]
  rfl

/-- Uniform ellipticity of `pulledBackMetricOf D v x₀ y` and its inverse on `closedBall 0 (2 * r₀)`
for an admissible weight `v`. -/
lemma pulledBackMetricOf_elliptic {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀)
    {v : WeightedC2Alpha D r₀} {lam_g Lam_g : ℝ} (hlam : 0 < lam_g) (hLam : lam_g ≤ Lam_g)
    (heq : ∀ x ∈ D.domain, ∀ w : E,
      lam_g * ⟪D.blaschkeMetric x w, w⟫_ℝ ≤
        ⟪blaschkeMetricOf (weightedPotential D v) x w, w⟫_ℝ ∧
      ⟪blaschkeMetricOf (weightedPotential D v) x w, w⟫_ℝ ≤
        Lam_g * ⟪D.blaschkeMetric x w, w⟫_ℝ)
    {x₀ y : E} (hx₀ : x₀ ∈ D.domain) (hy : y ∈ closedBall (0 : E) (2 * r₀.val)) :
    (∀ w : E, (lam_g / 2) * ‖w‖ ^ 2 ≤ ⟪pulledBackMetricOf D v x₀ y w, w⟫_ℝ ∧
      ⟪pulledBackMetricOf D v x₀ y w, w⟫_ℝ ≤ (2 * Lam_g) * ‖w‖ ^ 2) ∧
    (∀ w : E, (2 * Lam_g)⁻¹ * ‖w‖ ^ 2 ≤
      ⟪Ring.inverse (pulledBackMetricOf D v x₀ y) w, w⟫_ℝ ∧
      ⟪Ring.inverse (pulledBackMetricOf D v x₀ y) w, w⟫_ℝ ≤ (lam_g / 2)⁻¹ * ‖w‖ ^ 2) ∧
    ‖Ring.inverse (pulledBackMetricOf D v x₀ y)‖ ≤ 2 / lam_g := by
  have hx : D.chartMap x₀ y ∈ D.domain := r₀.mapsTo x₀ hx₀ hy
  have hS₀ := isSymmetric_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀)
    (D.posDef_blaschkeMetric hx₀)
  have hG_ell : ∀ w : E, (lam_g / 2) * ‖w‖ ^ 2 ≤ ⟪pulledBackMetricOf D v x₀ y w, w⟫_ℝ ∧
      ⟪pulledBackMetricOf D v x₀ y w, w⟫_ℝ ≤ (2 * Lam_g) * ‖w‖ ^ 2 := fun w ↦ by
    have h1 : ⟪pulledBackMetricOf D v x₀ y w, w⟫_ℝ =
        ⟪blaschkeMetricOf (weightedPotential D v) (D.chartMap x₀ y) (D.chartInvSqrt x₀ w),
          D.chartInvSqrt x₀ w⟫_ℝ := hS₀ _ w
    have h2 : ⟪D.pulledBackMetric x₀ y w, w⟫_ℝ =
        ⟪D.blaschkeMetric (D.chartMap x₀ y) (D.chartInvSqrt x₀ w), D.chartInvSqrt x₀ w⟫_ℝ :=
      hS₀ _ w
    have h0 := hr₀.elliptic x₀ hx₀ y hy w
    have hu := heq _ hx (D.chartInvSqrt x₀ w)
    rw [h1]
    rw [← h2] at hu
    have hLam_pos : 0 < Lam_g := hlam.trans_le hLam
    constructor <;> nlinarith
  have hId_sym : (ContinuousLinearMap.id ℝ E).toLinearMap.IsSymmetric := fun _ _ ↦ rfl
  have hId_pos : ∀ w : E, w ≠ 0 → 0 < ⟪ContinuousLinearMap.id ℝ E w, w⟫_ℝ := fun w hw ↦ by
    simpa [real_inner_self_eq_norm_sq] using sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hinv := inner_ringInverse_bounds_of_equiv hId_sym hId_pos
    (isSymmetric_pulledBackMetricOf D v hx₀ hy) (lam := lam_g / 2) (Lam := 2 * Lam_g)
    (half_pos hlam) (by linarith)
    (fun w ↦ by simpa [real_inner_self_eq_norm_sq] using hG_ell w)
  have hId_inv : Ring.inverse (ContinuousLinearMap.id ℝ E) = ContinuousLinearMap.id ℝ E :=
    Ring.inverse_one (E →L[ℝ] E)
  have hA_ell : ∀ w : E, (2 * Lam_g)⁻¹ * ‖w‖ ^ 2 ≤
      ⟪Ring.inverse (pulledBackMetricOf D v x₀ y) w, w⟫_ℝ ∧
      ⟪Ring.inverse (pulledBackMetricOf D v x₀ y) w, w⟫_ℝ ≤ (lam_g / 2)⁻¹ * ‖w‖ ^ 2 := fun w ↦ by
    simpa [hId_inv, real_inner_self_eq_norm_sq] using hinv.2 w
  have hA_sym : (Ring.inverse (pulledBackMetricOf D v x₀ y)).toLinearMap.IsSymmetric :=
    isSymmetric_ringInverse (isSymmetric_pulledBackMetricOf D v hx₀ hy)
      (isUnit_of_forall_inner_pos hinv.1)
  have hA_norm : ‖Ring.inverse (pulledBackMetricOf D v x₀ y)‖ ≤ 2 / lam_g := by
    refine norm_le_of_isSymmetric_of_inner_le hA_sym (by positivity) fun w ↦ ?_
    have hw := hA_ell w
    have hLam_pos : 0 < Lam_g := hlam.trans_le hLam
    rw [abs_of_nonneg (le_trans (by positivity) hw.1)]
    have hinv_eq : (lam_g / 2)⁻¹ = 2 / lam_g := by field_simp [hlam.ne']
    rw [hinv_eq] at hw
    exact hw.2
  exact ⟨hG_ell, hA_ell, hA_norm⟩

private lemma differentiableAt_pulledBackMetric {r₀ : D.ChartRadius} {x₀ y : E}
    (hx₀ : x₀ ∈ D.domain) (hy : y ∈ closedBall (0 : E) (2 * r₀.val)) :
    DifferentiableAt ℝ (D.pulledBackMetric x₀) y := by
  have hx : D.chartMap x₀ y ∈ D.domain := r₀.mapsTo x₀ hx₀ hy
  have hu : ContDiffAt ℝ 3 D.u₀ (D.chartMap x₀ y) :=
    (D.contDiffOn_u₀.contDiffAt (D.isOpen_domain.mem_nhds hx)).of_le (by simp)
  have hinv : DifferentiableAt ℝ (fun z ↦ (-D.u₀ z)⁻¹) (D.chartMap x₀ y) :=
    (hu.differentiableAt (by norm_num)).neg.inv (D.neg_u₀_pos_of_mem hx).ne'
  have hhess : DifferentiableAt ℝ (fderiv ℝ (∇ D.u₀)) (D.chartMap x₀ y) := by
    have hgrad : ContDiffAt ℝ 2 (∇ D.u₀) (D.chartMap x₀ y) :=
      (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp _
        (hu.fderiv_right (m := 2) (by norm_num))
    exact (hgrad.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg : DifferentiableAt ℝ D.blaschkeMetric (D.chartMap x₀ y) := hinv.smul hhess
  have hconj : DifferentiableAt ℝ
      (fun z ↦ D.chartInvSqrt x₀ ∘L D.blaschkeMetric z ∘L D.chartInvSqrt x₀) (D.chartMap x₀ y) :=
    ((ContinuousLinearMap.compL ℝ E E E (D.chartInvSqrt x₀)).hasFDerivAt.comp _
      (((ContinuousLinearMap.compL ℝ E E E).flip (D.chartInvSqrt x₀)).hasFDerivAt.comp _
        hg.hasFDerivAt)).differentiableAt
  exact hconj.comp y ((D.contDiff_chartMap x₀).contDiffAt.differentiableAt (by simp))

private lemma norm_iteratedFDeriv_two_eq' (g : E → ℝ) (y : E) :
    ‖iteratedFDeriv ℝ 2 g y‖ = ‖fderiv ℝ (fderiv ℝ g) y‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]

private lemma holderOnWith_fderiv_gradient_chart {r₀ : D.ChartRadius} (w : WeightedC2Alpha D r₀)
    {x₀ : E} (hx₀ : x₀ ∈ D.domain) :
    HolderOnWith ‖w‖.toNNReal weightedAlpha (fderiv ℝ (∇ (w ∘ D.chartMap x₀)))
      (closedBall (0 : E) r₀.val) := by
  have hsub : closedBall (0 : E) r₀.val ⊆ closedBall (0 : E) (2 * r₀.val) :=
    closedBall_subset_closedBall (by linarith [r₀.pos])
  have hw_b := w.chart_bounds_le_norm hx₀
  have hw_n : 0 ≤ ‖w‖ := norm_nonneg w
  rw [holderOnWith_iff_dist_le]
  intro y₁ hy₁ y₂ hy₂
  rw [Real.coe_toNNReal _ hw_n, dist_eq_norm]
  have hc : ∀ y ∈ closedBall (0 : E) r₀.val, fderiv ℝ (∇ (w ∘ D.chartMap x₀)) y =
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ (w ∘ D.chartMap x₀)) y) := fun y hy ↦
    ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.hasFDerivAt.comp y
      (((w.contDiffAt_chart hx₀ (hsub hy)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hnorm_eq : ‖fderiv ℝ (∇ (w ∘ D.chartMap x₀)) y₁ -
      fderiv ℝ (∇ (w ∘ D.chartMap x₀)) y₂‖ =
      ‖fderiv ℝ (fderiv ℝ (w ∘ D.chartMap x₀)) y₁ -
        fderiv ℝ (fderiv ℝ (w ∘ D.chartMap x₀)) y₂‖ := by
    rw [hc y₁ hy₁, hc y₂ hy₂, ← ContinuousLinearMap.comp_sub]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
      rw [ContinuousLinearMap.comp_apply]
      change ‖(InnerProductSpace.toDual ℝ E).symm _‖ ≤ _
      rw [LinearIsometryEquiv.norm_map]
      exact ContinuousLinearMap.le_opNorm _ z
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
      have h := ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ (w ∘ D.chartMap x₀)) y₁ -
          fderiv ℝ (fderiv ℝ (w ∘ D.chartMap x₀)) y₂)).le_opNorm z
      rw [ContinuousLinearMap.comp_apply] at h
      change ‖(InnerProductSpace.toDual ℝ E).symm _‖ ≤ _ at h
      rwa [LinearIsometryEquiv.norm_map] at h
  have hnorm_it : ‖fderiv ℝ (fderiv ℝ (w ∘ D.chartMap x₀)) y₁ -
      fderiv ℝ (fderiv ℝ (w ∘ D.chartMap x₀)) y₂‖ ≤
      ‖iteratedFDeriv ℝ 2 (w ∘ D.chartMap x₀) y₁ -
        iteratedFDeriv ℝ 2 (w ∘ D.chartMap x₀) y₂‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z₁ ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z₂ ↦ ?_
    have hev : (fderiv ℝ (fderiv ℝ (w ∘ D.chartMap x₀)) y₁ -
        fderiv ℝ (fderiv ℝ (w ∘ D.chartMap x₀)) y₂) z₁ z₂ =
        (iteratedFDeriv ℝ 2 (w ∘ D.chartMap x₀) y₁ -
          iteratedFDeriv ℝ 2 (w ∘ D.chartMap x₀) y₂) ![z₁, z₂] := by
      simp [iteratedFDeriv_two_apply]
    rw [hev]
    calc ‖(iteratedFDeriv ℝ 2 (w ∘ D.chartMap x₀) y₁ -
            iteratedFDeriv ℝ 2 (w ∘ D.chartMap x₀) y₂) ![z₁, z₂]‖
        ≤ ‖iteratedFDeriv ℝ 2 (w ∘ D.chartMap x₀) y₁ -
            iteratedFDeriv ℝ 2 (w ∘ D.chartMap x₀) y₂‖ * ∏ i : Fin 2, ‖![z₁, z₂] i‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 2 (w ∘ D.chartMap x₀) y₁ -
            iteratedFDeriv ℝ 2 (w ∘ D.chartMap x₀) y₂‖ * ‖z₁‖ * ‖z₂‖ := by
          simp [Fin.prod_univ_two, mul_assoc]
  have hH2 := hw_b.2.2.2.dist_le hy₁ hy₂
  rw [Real.coe_toNNReal _ hw_n, dist_eq_norm] at hH2
  exact (hnorm_eq.trans_le hnorm_it).trans hH2

/-- Uniform ellipticity, pointwise bounds, and `C^{0,1/2}` Hölder bounds on `closedBall 0 r₀.val`
for the chart-pulled-back principal matrix `A^u_{x₀}` and drift `b^u_{x₀} = p • A^u_{x₀} H^u_{x₀}`
of an admissible potential `u = weightedPotential D v`. -/
lemma exists_chart_coeff_bounds {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀)
    {v : WeightedC2Alpha D r₀} (hv : IsAdmissibleWeight D r₀ v) (p : ℝ) :
    ∃ (lam Lam M_A K_A M_b K_b : ℝ),
      0 < lam ∧ lam ≤ Lam ∧ 0 ≤ M_A ∧ 0 ≤ K_A ∧ 0 ≤ M_b ∧ 0 ≤ K_b ∧
      ∀ x₀ ∈ D.domain,
        (∀ y ∈ closedBall (0 : E) (2 * r₀.val),
          (∀ w : E, lam * ‖w‖ ^ 2 ≤ ⟪Ring.inverse (pulledBackMetricOf D v x₀ y) w, w⟫_ℝ ∧
            ⟪Ring.inverse (pulledBackMetricOf D v x₀ y) w, w⟫_ℝ ≤ Lam * ‖w‖ ^ 2) ∧
          ‖Ring.inverse (pulledBackMetricOf D v x₀ y)‖ ≤ M_A) ∧
        HolderOnWith K_A.toNNReal weightedAlpha
          (fun y ↦ Ring.inverse (pulledBackMetricOf D v x₀ y)) (closedBall (0 : E) r₀.val) ∧
        (∀ y ∈ closedBall (0 : E) r₀.val,
          ‖p • Ring.inverse (pulledBackMetricOf D v x₀ y)
            (chartLogGrad₀ D x₀ y + ∇ (v ∘ D.chartMap x₀) y)‖ ≤ M_b) ∧
        HolderOnWith K_b.toNNReal weightedAlpha
          (fun y ↦ p • Ring.inverse (pulledBackMetricOf D v x₀ y)
            (chartLogGrad₀ D x₀ y + ∇ (v ∘ D.chartMap x₀) y)) (closedBall (0 : E) r₀.val) := by
  obtain ⟨lam_g, Lam_g, hlam_g, hLam_g, heq⟩ := hv.equiv
  obtain ⟨M_G0, hM_G0⟩ := hr₀.metric_C2
  set M_G := max M_G0 0
  set M_v := ‖v‖
  have hMG : 0 ≤ M_G := le_max_right _ _
  have hMv : 0 ≤ M_v := norm_nonneg v
  set d_r : ℝ := (2 * r₀.val) ^ (1 / 2 : ℝ)
  have hr₀_pos : 0 < r₀.val := r₀.pos
  have hdr : 0 ≤ d_r := Real.rpow_nonneg (by linarith) _
  set K_H0 : ℝ := 4 * d_r
  set K_gV : ℝ := M_v * d_r
  set K_G : ℝ := M_G * d_r + 2 * (K_H0 * M_v + Real.sqrt 2 * K_gV) + 2 * M_v * K_gV + M_v
  set M_A : ℝ := 2 / lam_g
  set K_A : ℝ := M_A ^ 2 * K_G
  set M_H : ℝ := Real.sqrt 2 + M_v
  set K_H : ℝ := K_H0 + K_gV
  set M_b : ℝ := |p| * M_A * M_H
  set K_b : ℝ := |p| * (K_A * M_H + M_A * K_H)
  have hLam_pos : 0 < Lam_g := hlam_g.trans_le hLam_g
  have hlam_le : (2 * Lam_g)⁻¹ ≤ (lam_g / 2)⁻¹ := by
    rw [inv_le_inv₀ (by positivity) (half_pos hlam_g)]
    linarith
  refine ⟨(2 * Lam_g)⁻¹, (lam_g / 2)⁻¹, M_A, K_A, M_b, K_b, by positivity, hlam_le,
    by positivity, by positivity, by positivity, by positivity, fun x₀ hx₀ ↦ ?_⟩
  have hell : ∀ y ∈ closedBall (0 : E) (2 * r₀.val),
      (∀ w : E, (2 * Lam_g)⁻¹ * ‖w‖ ^ 2 ≤ ⟪Ring.inverse (pulledBackMetricOf D v x₀ y) w, w⟫_ℝ ∧
        ⟪Ring.inverse (pulledBackMetricOf D v x₀ y) w, w⟫_ℝ ≤ (lam_g / 2)⁻¹ * ‖w‖ ^ 2) ∧
      ‖Ring.inverse (pulledBackMetricOf D v x₀ y)‖ ≤ M_A := fun y hy ↦ by
    have h := pulledBackMetricOf_elliptic D hr₀ hlam_g hLam_g heq hx₀ hy
    exact ⟨h.2.1, h.2.2⟩
  have hsub : closedBall (0 : E) r₀.val ⊆ closedBall (0 : E) (2 * r₀.val) :=
    closedBall_subset_closedBall (by linarith [r₀.pos])
  have hG0_H : HolderOnWith (M_G * d_r).toNNReal weightedAlpha (D.pulledBackMetric x₀)
      (closedBall (0 : E) r₀.val) :=
    holderOnWith_closedBall_of_norm_fderiv_le r₀.pos
      (fun y hy ↦ differentiableAt_pulledBackMetric D hx₀ (hsub hy)) hMG
      (fun y hy ↦ (hM_G0 x₀ hx₀ y (hsub hy)).2.1.trans (le_max_left _ _))
  have hH0_diff : ∀ y ∈ closedBall (0 : E) r₀.val, DifferentiableAt ℝ (chartLogGrad₀ D x₀) y := by
    intro y hy
    have hyU : y ∈ D.chartMap x₀ ⁻¹' D.domain := r₀.mapsTo x₀ hx₀ (hsub hy)
    have hlog : ContDiffAt ℝ 2 (fun z ↦ Real.log (-D.u₀ (D.chartMap x₀ z))) y := by
      have hu : ContDiffAt ℝ 2 (fun z ↦ -D.u₀ (D.chartMap x₀ z)) y :=
        (((D.contDiffOn_u₀.contDiffAt (D.isOpen_domain.mem_nhds hyU)).of_le (by simp)).comp y
          ((D.contDiff_chartMap x₀).contDiffAt.of_le (by simp))).neg
      exact hu.log (D.neg_u₀_pos_of_mem hyU).ne'
    exact ((InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp y
      (hlog.fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num)
  have hH0_M : ∀ y ∈ closedBall (0 : E) r₀.val, ‖chartLogGrad₀ D x₀ y‖ ≤ Real.sqrt 2 :=
    fun y hy ↦ norm_chartLogGrad₀_le D hr₀ hx₀ (hsub hy)
  have hH0_H : HolderOnWith K_H0.toNNReal weightedAlpha (chartLogGrad₀ D x₀)
      (closedBall (0 : E) r₀.val) :=
    holderOnWith_closedBall_of_norm_fderiv_le r₀.pos hH0_diff (by norm_num)
      (fun y hy ↦ norm_fderiv_chartLogGrad₀_le D hr₀ hx₀ (hsub hy))
  have hv_b := v.chart_bounds_le_norm hx₀
  have hgV_M : ∀ y ∈ closedBall (0 : E) r₀.val, ‖∇ (v ∘ D.chartMap x₀) y‖ ≤ M_v := fun y hy ↦ by
    simpa [gradient, LinearIsometryEquiv.norm_map] using hv_b.2.1 y hy
  have hgV_diff : ∀ y ∈ closedBall (0 : E) r₀.val,
      DifferentiableAt ℝ (∇ (v ∘ D.chartMap x₀)) y := fun y hy ↦
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp y
      ((v.contDiffAt_chart hx₀ (hsub hy)).fderiv_right (m := 1) (by norm_num))).differentiableAt
        (by norm_num)
  have hgV_H : HolderOnWith K_gV.toNNReal weightedAlpha (∇ (v ∘ D.chartMap x₀))
      (closedBall (0 : E) r₀.val) :=
    holderOnWith_closedBall_of_norm_fderiv_le r₀.pos hgV_diff hMv fun y hy ↦ by
      rw [← norm_fderiv_fderiv_eq_norm_fderiv_gradient (v.contDiffAt_chart hx₀ (hsub hy)),
        ← norm_iteratedFDeriv_two_eq']
      exact hv_b.2.2.1 y hy
  have hD2V_H : HolderOnWith M_v.toNNReal weightedAlpha (fderiv ℝ (∇ (v ∘ D.chartMap x₀)))
      (closedBall (0 : E) r₀.val) :=
    holderOnWith_fderiv_gradient_chart D v hx₀
  -- Combine into Hölder bound for `G^u = pulledBackMetricOf D v x₀` on `closedBall 0 r₀.val`.
  let R1 : E →L[ℝ] E →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.smulRightL ℝ E E).comp
      (InnerProductSpace.toDual ℝ E).toContinuousLinearMap
  have hR1_norm : ‖R1‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
    change ‖⟪u, z⟫_ℝ • w‖ ≤ 1 * ‖u‖ * ‖w‖ * ‖z‖
    rw [norm_smul, Real.norm_eq_abs, one_mul]
    calc |⟪u, z⟫_ℝ| * ‖w‖ ≤ (‖u‖ * ‖z‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm u z) (norm_nonneg w)
      _ = ‖u‖ * ‖w‖ * ‖z‖ := by ring
  have hH_t1 := holderOnWith_bilinear_apply R1 (Real.sqrt_nonneg 2) hMv (by positivity)
    (by positivity) hH0_M hgV_M hH0_H hgV_H
  have hH_t2 := holderOnWith_bilinear_apply R1 hMv (Real.sqrt_nonneg 2) (by positivity)
    (by positivity) hgV_M hH0_M hgV_H hH0_H
  have hH_t3 := holderOnWith_bilinear_apply R1 hMv hMv (by positivity) (by positivity)
    hgV_M hgV_M hgV_H hgV_H
  have hGu_H : HolderOnWith K_G.toNNReal weightedAlpha (pulledBackMetricOf D v x₀)
      (closedBall (0 : E) r₀.val) := by
    rw [holderOnWith_iff_dist_le]
    intro y₁ hy₁ y₂ hy₂
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
    have hsplit : ∀ y ∈ closedBall (0 : E) r₀.val, pulledBackMetricOf D v x₀ y =
        D.pulledBackMetric x₀ y - R1 (chartLogGrad₀ D x₀ y) (∇ (v ∘ D.chartMap x₀) y) -
        R1 (∇ (v ∘ D.chartMap x₀) y) (chartLogGrad₀ D x₀ y) -
        R1 (∇ (v ∘ D.chartMap x₀) y) (∇ (v ∘ D.chartMap x₀) y) -
        fderiv ℝ (∇ (v ∘ D.chartMap x₀)) y := fun y hy ↦ by
      refine ContinuousLinearMap.ext fun w ↦ ?_
      rw [pulledBackMetricOf_apply D v hx₀ (hsub hy) w]
      rfl
    rw [hsplit y₁ hy₁, hsplit y₂ hy₂]
    have h0 := hG0_H.dist_le hy₁ hy₂
    have h1 := hH_t1.dist_le hy₁ hy₂
    have h2 := hH_t2.dist_le hy₁ hy₂
    have h3 := hH_t3.dist_le hy₁ hy₂
    have h4 := hD2V_H.dist_le hy₁ hy₂
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm] at h0 h1 h2 h3 h4
    have hsub5 : ∀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ : E →L[ℝ] E,
        ‖(a₁ - b₁ - c₁ - d₁ - e₁) - (a₂ - b₂ - c₂ - d₂ - e₂)‖ ≤
          ‖a₁ - a₂‖ + ‖b₁ - b₂‖ + ‖c₁ - c₂‖ + ‖d₁ - d₂‖ + ‖e₁ - e₂‖ := by
      intro a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂
      have heq' : (a₁ - b₁ - c₁ - d₁ - e₁) - (a₂ - b₂ - c₂ - d₂ - e₂) =
          (a₁ - a₂) - (b₁ - b₂) - (c₁ - c₂) - (d₁ - d₂) - (e₁ - e₂) := by abel
      rw [heq']
      linarith [norm_sub_le ((a₁ - a₂) - (b₁ - b₂) - (c₁ - c₂) - (d₁ - d₂)) (e₁ - e₂),
        norm_sub_le ((a₁ - a₂) - (b₁ - b₂) - (c₁ - c₂)) (d₁ - d₂),
        norm_sub_le ((a₁ - a₂) - (b₁ - b₂)) (c₁ - c₂),
        norm_sub_le (a₁ - a₂) (b₁ - b₂)]
    have hsum := (hsub5 _ _ _ _ _ _ _ _ _ _).trans
      (add_le_add (add_le_add (add_le_add (add_le_add h0 h1) h2) h3) h4)
    have hR1_le : ∀ x : ℝ, 0 ≤ x → ‖R1‖ * x ≤ x := fun x hx ↦ by
      simpa using mul_le_mul_of_nonneg_right hR1_norm hx
    have hrp : 0 ≤ dist y₁ y₂ ^ (weightedAlpha : ℝ) := by positivity
    have h1' := hR1_le (K_H0 * M_v + Real.sqrt 2 * K_gV) (by positivity)
    have h2' := hR1_le (K_gV * Real.sqrt 2 + M_v * K_H0) (by positivity)
    have h3' := hR1_le (K_gV * M_v + M_v * K_gV) (by positivity)
    have hcoef : M_G * d_r + ‖R1‖ * (K_H0 * M_v + Real.sqrt 2 * K_gV) +
        ‖R1‖ * (K_gV * Real.sqrt 2 + M_v * K_H0) +
        ‖R1‖ * (K_gV * M_v + M_v * K_gV) + M_v ≤ K_G := by
      dsimp only [K_G]; linarith
    have hbound :
        (M_G * d_r) * dist y₁ y₂ ^ (weightedAlpha : ℝ) +
          (‖R1‖ * (K_H0 * M_v + Real.sqrt 2 * K_gV)) * dist y₁ y₂ ^ (weightedAlpha : ℝ) +
          (‖R1‖ * (K_gV * Real.sqrt 2 + M_v * K_H0)) * dist y₁ y₂ ^ (weightedAlpha : ℝ) +
          (‖R1‖ * (K_gV * M_v + M_v * K_gV)) * dist y₁ y₂ ^ (weightedAlpha : ℝ) +
          M_v * dist y₁ y₂ ^ (weightedAlpha : ℝ) ≤
        K_G * dist y₁ y₂ ^ (weightedAlpha : ℝ) := by
      calc _ = (M_G * d_r + ‖R1‖ * (K_H0 * M_v + Real.sqrt 2 * K_gV) +
            ‖R1‖ * (K_gV * Real.sqrt 2 + M_v * K_H0) +
            ‖R1‖ * (K_gV * M_v + M_v * K_gV) + M_v) * dist y₁ y₂ ^ (weightedAlpha : ℝ) := by ring
        _ ≤ K_G * dist y₁ y₂ ^ (weightedAlpha : ℝ) := mul_le_mul_of_nonneg_right hcoef hrp
    exact hsum.trans hbound
  -- Hölder bound for `A^u = Ring.inverse ∘ G^u`.
  have hAu_H : HolderOnWith K_A.toNNReal weightedAlpha
      (fun y ↦ Ring.inverse (pulledBackMetricOf D v x₀ y)) (closedBall (0 : E) r₀.val) := by
    rw [holderOnWith_iff_dist_le]
    intro y₁ hy₁ y₂ hy₂
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
    have hU : ∀ y ∈ closedBall (0 : E) r₀.val, IsUnit (pulledBackMetricOf D v x₀ y) := fun y hy ↦
      isUnit_of_forall_inner_pos fun w hw ↦
        lt_of_lt_of_le (mul_pos (half_pos hlam_g) (sq_pos_of_pos (norm_pos_iff.mpr hw)))
          ((pulledBackMetricOf_elliptic D hr₀ hlam_g hLam_g heq hx₀ (hsub hy)).1 w).1
    rw [ringInverse_sub_ringInverse (hU y₁ hy₁) (hU y₂ hy₂)]
    have hGdist := hGu_H.dist_le hy₂ hy₁
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_comm] at hGdist
    have hA1 := (hell y₁ (hsub hy₁)).2
    have hA2 := (hell y₂ (hsub hy₂)).2
    calc ‖Ring.inverse (pulledBackMetricOf D v x₀ y₁) ∘L
            (pulledBackMetricOf D v x₀ y₂ - pulledBackMetricOf D v x₀ y₁) ∘L
            Ring.inverse (pulledBackMetricOf D v x₀ y₂)‖
        ≤ ‖Ring.inverse (pulledBackMetricOf D v x₀ y₁)‖ *
            ‖(pulledBackMetricOf D v x₀ y₂ - pulledBackMetricOf D v x₀ y₁) ∘L
              Ring.inverse (pulledBackMetricOf D v x₀ y₂)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖Ring.inverse (pulledBackMetricOf D v x₀ y₁)‖ *
            (‖pulledBackMetricOf D v x₀ y₂ - pulledBackMetricOf D v x₀ y₁‖ *
              ‖Ring.inverse (pulledBackMetricOf D v x₀ y₂)‖) := by
            gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M_A * ((K_G * dist y₁ y₂ ^ (weightedAlpha : ℝ)) * M_A) := by gcongr
      _ = K_A * dist y₁ y₂ ^ (weightedAlpha : ℝ) := by dsimp only [K_A]; ring
  -- Pointwise and Hölder bounds for `b^u = p • A^u (H₀ + ∇V)`.
  have hHu_M : ∀ y ∈ closedBall (0 : E) r₀.val,
      ‖chartLogGrad₀ D x₀ y + ∇ (v ∘ D.chartMap x₀) y‖ ≤ M_H := fun y hy ↦
    (norm_add_le _ _).trans (add_le_add (hH0_M y hy) (hgV_M y hy))
  have hHu_H : HolderOnWith K_H.toNNReal weightedAlpha
      (fun y ↦ chartLogGrad₀ D x₀ y + ∇ (v ∘ D.chartMap x₀) y) (closedBall (0 : E) r₀.val) := by
    intro y₁ hy₁ y₂ hy₂
    have h1 := hH0_H y₁ hy₁ y₂ hy₂
    have h2 := hgV_H y₁ hy₁ y₂ hy₂
    calc edist (chartLogGrad₀ D x₀ y₁ + ∇ (v ∘ D.chartMap x₀) y₁)
          (chartLogGrad₀ D x₀ y₂ + ∇ (v ∘ D.chartMap x₀) y₂)
        ≤ edist (chartLogGrad₀ D x₀ y₁) (chartLogGrad₀ D x₀ y₂) +
            edist (∇ (v ∘ D.chartMap x₀) y₁) (∇ (v ∘ D.chartMap x₀) y₂) :=
          edist_add_add_le _ _ _ _
      _ ≤ (K_H0.toNNReal : ENNReal) * edist y₁ y₂ ^ (weightedAlpha : ℝ) +
            (K_gV.toNNReal : ENNReal) * edist y₁ y₂ ^ (weightedAlpha : ℝ) := add_le_add h1 h2
      _ = (K_H.toNNReal : ENNReal) * edist y₁ y₂ ^ (weightedAlpha : ℝ) := by
          rw [← add_mul, ← ENNReal.coe_add]
          congr 2
          rw [← NNReal.coe_inj, NNReal.coe_add, Real.coe_toNNReal _ (by positivity),
            Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  have hb_M : ∀ y ∈ closedBall (0 : E) r₀.val,
      ‖p • Ring.inverse (pulledBackMetricOf D v x₀ y)
        (chartLogGrad₀ D x₀ y + ∇ (v ∘ D.chartMap x₀) y)‖ ≤ M_b := fun y hy ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    calc |p| * ‖Ring.inverse (pulledBackMetricOf D v x₀ y)
            (chartLogGrad₀ D x₀ y + ∇ (v ∘ D.chartMap x₀) y)‖
        ≤ |p| * (‖Ring.inverse (pulledBackMetricOf D v x₀ y)‖ *
            ‖chartLogGrad₀ D x₀ y + ∇ (v ∘ D.chartMap x₀) y‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ |p| * (M_A * M_H) := by
          gcongr
          · exact (hell y (hsub hy)).2
          · exact hHu_M y hy
      _ = M_b := by dsimp only [M_b]; ring
  have hb_H : HolderOnWith K_b.toNNReal weightedAlpha
      (fun y ↦ p • Ring.inverse (pulledBackMetricOf D v x₀ y)
        (chartLogGrad₀ D x₀ y + ∇ (v ∘ D.chartMap x₀) y)) (closedBall (0 : E) r₀.val) := by
    let ev : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.id ℝ (E →L[ℝ] E)
    have hev_norm : ‖ev‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hprod := holderOnWith_bilinear_apply ev (by positivity : 0 ≤ M_A) (by positivity : 0 ≤ M_H)
      (by positivity : 0 ≤ K_A) (by positivity : 0 ≤ K_H)
      (fun y hy ↦ (hell y (hsub hy)).2) hHu_M hAu_H hHu_H
    rw [holderOnWith_iff_dist_le]
    intro y₁ hy₁ y₂ hy₂
    rw [Real.coe_toNNReal _ (by positivity)]
    have h1 := hprod.dist_le hy₁ hy₂
    rw [Real.coe_toNNReal _ (by positivity)] at h1
    rw [dist_smul₀, Real.norm_eq_abs]
    calc |p| * dist (ev (Ring.inverse (pulledBackMetricOf D v x₀ y₁))
            (chartLogGrad₀ D x₀ y₁ + ∇ (v ∘ D.chartMap x₀) y₁))
          (ev (Ring.inverse (pulledBackMetricOf D v x₀ y₂))
            (chartLogGrad₀ D x₀ y₂ + ∇ (v ∘ D.chartMap x₀) y₂))
        ≤ |p| * (‖ev‖ * (K_A * M_H + M_A * K_H) * dist y₁ y₂ ^ (weightedAlpha : ℝ)) := by
          gcongr
      _ ≤ |p| * (1 * (K_A * M_H + M_A * K_H) * dist y₁ y₂ ^ (weightedAlpha : ℝ)) := by gcongr
      _ = K_b * dist y₁ y₂ ^ (weightedAlpha : ℝ) := by dsimp only [K_b]; ring
  exact ⟨hell, hAu_H, hb_M, hb_H⟩

lemma exists_linearOp_chart_bounds {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀)
    {v : WeightedC2Alpha D r₀} (hv : IsAdmissibleWeight D r₀ v) (p c : ℝ) :
    ∃ (C_pt C_ho : ℝ), 0 ≤ C_pt ∧ 0 ≤ C_ho ∧ ∀ η : WeightedC2Alpha D r₀, ∀ x₀ ∈ D.domain,
      (∀ y ∈ closedBall (0 : E) r₀.val,
        |linearOp (weightedPotential D v) p c η (D.chartMap x₀ y)| ≤ C_pt * ‖η‖) ∧
      HolderOnWith (C_ho * ‖η‖).toNNReal weightedAlpha
        (fun y ↦ linearOp (weightedPotential D v) p c η (D.chartMap x₀ y))
        (closedBall (0 : E) r₀.val) := by
  obtain ⟨lam, Lam, M_A, K_A, M_b, K_b, _, _, hMA, hKA, hMb, hKb, hc_all⟩ :=
    exists_chart_coeff_bounds D hr₀ hv p
  set d_r : ℝ := (2 * r₀.val) ^ (1 / 2 : ℝ)
  have hdr : 0 ≤ d_r := Real.rpow_nonneg (by linarith [r₀.pos]) _
  set C_pt : ℝ := (n : ℝ) * M_A + M_b + |c|
  set C_ho : ℝ := (n : ℝ) * (K_A + M_A) + (K_b + M_b * d_r) + |c| * d_r
  have hsub : closedBall (0 : E) r₀.val ⊆ closedBall (0 : E) (2 * r₀.val) :=
    closedBall_subset_closedBall (by linarith [r₀.pos])
  let trBilin : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂
      { toFun := fun A ↦
          { toFun := fun B ↦ LinearMap.trace ℝ E (A ∘L B).toLinearMap
            map_add' := fun B₁ B₂ ↦ by
              simp [ContinuousLinearMap.comp_add, ContinuousLinearMap.toLinearMap_add]
            map_smul' := fun r B ↦ by
              simp [ContinuousLinearMap.toLinearMap_smul] }
        map_add' := fun A₁ A₂ ↦ by
          ext B
          simp [ContinuousLinearMap.add_comp, ContinuousLinearMap.toLinearMap_add]
        map_smul' := fun r A ↦ by
          ext B
          simp [ContinuousLinearMap.smul_comp, ContinuousLinearMap.toLinearMap_smul] }
      (n : ℝ)
      fun A B ↦ by
        change |LinearMap.trace ℝ E (A ∘L B).toLinearMap| ≤ (n : ℝ) * ‖A‖ * ‖B‖
        rw [trace_toLinearMap_eq_coordMatrix_trace, Matrix.trace]
        simp only [Matrix.diag_apply]
        calc |∑ i : Fin n, coordMatrix (A ∘L B) i i|
            ≤ ∑ i : Fin n, |coordMatrix (A ∘L B) i i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin n, ‖A‖ * ‖B‖ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [coordMatrix_apply]
              set ei : E := EuclideanSpace.single i (1 : ℝ)
              have h1 : ‖ei‖ = 1 := by
                have hsq : ‖ei‖ ^ 2 = 1 := by
                  dsimp only [ei]
                  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_right]; simp
                nlinarith [norm_nonneg ei]
              calc |⟪(A ∘L B) ei, ei⟫_ℝ|
                  ≤ ‖(A ∘L B) ei‖ * ‖ei‖ := abs_real_inner_le_norm _ _
                _ ≤ (‖A ∘L B‖ * ‖ei‖) * ‖ei‖ := by gcongr; exact (A ∘L B).le_opNorm ei
                _ ≤ ‖A‖ * ‖B‖ := by
                    rw [h1, mul_one, mul_one]; exact ContinuousLinearMap.opNorm_comp_le A B
          _ = (n : ℝ) * ‖A‖ * ‖B‖ := by simp [mul_assoc]
  have htr_norm : ‖trBilin‖ ≤ (n : ℝ) :=
    LinearMap.mkContinuous₂_norm_le _ (Nat.cast_nonneg n) _
  let innBilin : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hinn_norm : ‖innBilin‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ ?_
    change |⟪a, b⟫_ℝ| ≤ 1 * ‖a‖ * ‖b‖
    simpa [one_mul] using abs_real_inner_le_norm a b
  refine ⟨C_pt, C_ho, by positivity, by positivity, fun η x₀ hx₀ ↦ ?_⟩
  have hη_b := η.chart_bounds_le_norm hx₀
  have hη_n : 0 ≤ ‖η‖ := norm_nonneg η
  obtain ⟨hA_ell, hA_H, hb_M, hb_H⟩ := hc_all x₀ hx₀
  have heq_chart : ∀ y ∈ closedBall (0 : E) r₀.val,
      linearOp (weightedPotential D v) p c η (D.chartMap x₀ y) =
        trBilin (Ring.inverse (pulledBackMetricOf D v x₀ y))
          (fderiv ℝ (∇ (η ∘ D.chartMap x₀)) y) +
        innBilin (p • Ring.inverse (pulledBackMetricOf D v x₀ y)
          (chartLogGrad₀ D x₀ y + ∇ (v ∘ D.chartMap x₀) y))
          (∇ (η ∘ D.chartMap x₀) y) -
        c * (η ∘ D.chartMap x₀) y := fun y hy ↦ by
    have hx : D.chartMap x₀ y ∈ D.domain := r₀.mapsTo x₀ hx₀ (hsub hy)
    rw [linearOp_chartMap_eq D hv hx₀ (hsub hy)
      (η.contDiffOn.contDiffAt (D.isOpen_domain.mem_nhds hx))]
    change _ = LinearMap.trace ℝ E _ +
      ⟪p • Ring.inverse (pulledBackMetricOf D v x₀ y)
        (chartLogGrad₀ D x₀ y + ∇ (v ∘ D.chartMap x₀) y),
        ∇ (η ∘ D.chartMap x₀) y⟫_ℝ - _
    rw [inner_smul_left, RCLike.conj_to_real]
  have hg_M : ∀ y ∈ closedBall (0 : E) r₀.val, ‖∇ (η ∘ D.chartMap x₀) y‖ ≤ ‖η‖ := fun y hy ↦ by
    simpa [gradient, LinearIsometryEquiv.norm_map] using hη_b.2.1 y hy
  have hD2_M : ∀ y ∈ closedBall (0 : E) r₀.val,
      ‖fderiv ℝ (∇ (η ∘ D.chartMap x₀)) y‖ ≤ ‖η‖ := fun y hy ↦ by
    rw [← norm_fderiv_fderiv_eq_norm_fderiv_gradient (η.contDiffAt_chart hx₀ (hsub hy)),
      ← norm_iteratedFDeriv_two_eq']
    exact hη_b.2.2.1 y hy
  refine ⟨fun y hy ↦ ?_, ?_⟩
  · rw [heq_chart y hy]
    set t1 : ℝ := trBilin (Ring.inverse (pulledBackMetricOf D v x₀ y))
        (fderiv ℝ (∇ (η ∘ D.chartMap x₀)) y)
    set t2 : ℝ := innBilin (p • Ring.inverse (pulledBackMetricOf D v x₀ y)
        (chartLogGrad₀ D x₀ y + ∇ (v ∘ D.chartMap x₀) y)) (∇ (η ∘ D.chartMap x₀) y)
    set t3 : ℝ := c * (η ∘ D.chartMap x₀) y
    have h1 : |t1| ≤ (n : ℝ) * M_A * ‖η‖ := by
      rw [← Real.norm_eq_abs]
      calc ‖t1‖ ≤ ‖trBilin‖ * ‖Ring.inverse (pulledBackMetricOf D v x₀ y)‖ *
            ‖fderiv ℝ (∇ (η ∘ D.chartMap x₀)) y‖ := trBilin.le_opNorm₂ _ _
        _ ≤ (n : ℝ) * M_A * ‖η‖ := by
            gcongr
            · exact (hA_ell y (hsub hy)).2
            · exact hD2_M y hy
    have h2 : |t2| ≤ M_b * ‖η‖ := by
      rw [← Real.norm_eq_abs]
      calc ‖t2‖ ≤ ‖innBilin‖ * ‖p • Ring.inverse (pulledBackMetricOf D v x₀ y)
            (chartLogGrad₀ D x₀ y + ∇ (v ∘ D.chartMap x₀) y)‖ *
            ‖∇ (η ∘ D.chartMap x₀) y‖ := innBilin.le_opNorm₂ _ _
        _ ≤ 1 * M_b * ‖η‖ := by
            gcongr
            · exact hb_M y hy
            · exact hg_M y hy
        _ = M_b * ‖η‖ := by ring
    have h3 : |t3| ≤ |c| * ‖η‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hη_b.1 y hy) (abs_nonneg c)
    calc |t1 + t2 - t3| ≤ |t1 + t2| + |t3| := abs_sub _ _
      _ ≤ |t1| + |t2| + |t3| := by linarith [abs_add_le t1 t2]
      _ ≤ (n : ℝ) * M_A * ‖η‖ + M_b * ‖η‖ + |c| * ‖η‖ := by linarith
      _ = C_pt * ‖η‖ := by dsimp only [C_pt]; ring
  · have hη_H : HolderOnWith (‖η‖ * d_r).toNNReal weightedAlpha (η ∘ D.chartMap x₀)
        (closedBall (0 : E) r₀.val) :=
      holderOnWith_closedBall_of_norm_fderiv_le r₀.pos
        (fun y hy ↦ (η.contDiffAt_chart hx₀ (hsub hy)).differentiableAt (by norm_num))
        hη_n hη_b.2.1
    have hg_H : HolderOnWith (‖η‖ * d_r).toNNReal weightedAlpha (∇ (η ∘ D.chartMap x₀))
        (closedBall (0 : E) r₀.val) :=
      holderOnWith_closedBall_of_norm_fderiv_le r₀.pos
        (fun y hy ↦ ((InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp y
          ((η.contDiffAt_chart hx₀ (hsub hy)).fderiv_right (m := 1)
            (by norm_num))).differentiableAt (by norm_num))
        hη_n hD2_M
    have hD2_H := holderOnWith_fderiv_gradient_chart D η hx₀
    have hH_tr := holderOnWith_bilinear_apply trBilin hMA hη_n hKA hη_n
      (fun y hy ↦ (hA_ell y (hsub hy)).2) hD2_M hA_H hD2_H
    have hH_in := holderOnWith_bilinear_apply innBilin hMb hη_n hKb (by positivity)
      hb_M hg_M hb_H hg_H
    rw [holderOnWith_iff_dist_le]
    intro y₁ hy₁ y₂ hy₂
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, heq_chart y₁ hy₁, heq_chart y₂ hy₂]
    have h1 := hH_tr.dist_le hy₁ hy₂
    have h2 := hH_in.dist_le hy₁ hy₂
    have h3 := hη_H.dist_le hy₁ hy₂
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq] at h1 h2 h3
    have htri : ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ,
        |(a₁ + b₁ - c₁) - (a₂ + b₂ - c₂)| ≤ |a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂| := by
      intro a₁ a₂ b₁ b₂ c₁ c₂
      have : (a₁ + b₁ - c₁) - (a₂ + b₂ - c₂) = (a₁ - a₂) + (b₁ - b₂) - (c₁ - c₂) := by ring
      rw [this]
      linarith [abs_sub ((a₁ - a₂) + (b₁ - b₂)) (c₁ - c₂), abs_add_le (a₁ - a₂) (b₁ - b₂)]
    have h3c : |c * (η ∘ D.chartMap x₀) y₁ - c * (η ∘ D.chartMap x₀) y₂| ≤
        |c| * (‖η‖ * d_r) * dist y₁ y₂ ^ (weightedAlpha : ℝ) := by
      rw [← mul_sub, abs_mul]
      calc |c| * |(η ∘ D.chartMap x₀) y₁ - (η ∘ D.chartMap x₀) y₂|
          ≤ |c| * (‖η‖ * d_r * dist y₁ y₂ ^ (weightedAlpha : ℝ)) :=
            mul_le_mul_of_nonneg_left h3 (abs_nonneg c)
        _ = |c| * (‖η‖ * d_r) * dist y₁ y₂ ^ (weightedAlpha : ℝ) := by ring
    have hsum := (htri _ _ _ _ _ _).trans (add_le_add (add_le_add h1 h2) h3c)
    have hrp : 0 ≤ dist y₁ y₂ ^ (weightedAlpha : ℝ) := by positivity
    have htr_le : ‖trBilin‖ * (K_A * ‖η‖ + M_A * ‖η‖) ≤ (n : ℝ) * (K_A + M_A) * ‖η‖ := by
      calc ‖trBilin‖ * (K_A * ‖η‖ + M_A * ‖η‖)
          ≤ (n : ℝ) * (K_A * ‖η‖ + M_A * ‖η‖) :=
            mul_le_mul_of_nonneg_right htr_norm (by positivity)
        _ = (n : ℝ) * (K_A + M_A) * ‖η‖ := by ring
    have hin_le : ‖innBilin‖ * (K_b * ‖η‖ + M_b * (‖η‖ * d_r)) ≤
        (K_b + M_b * d_r) * ‖η‖ := by
      calc ‖innBilin‖ * (K_b * ‖η‖ + M_b * (‖η‖ * d_r))
          ≤ 1 * (K_b * ‖η‖ + M_b * (‖η‖ * d_r)) :=
            mul_le_mul_of_nonneg_right hinn_norm (by positivity)
        _ = (K_b + M_b * d_r) * ‖η‖ := by ring
    have hcoef : ‖trBilin‖ * (K_A * ‖η‖ + M_A * ‖η‖) +
        ‖innBilin‖ * (K_b * ‖η‖ + M_b * (‖η‖ * d_r)) + |c| * (‖η‖ * d_r) ≤ C_ho * ‖η‖ := by
      dsimp only [C_ho]; linarith
    exact hsum.trans (by nlinarith)

/-- Underlying linear map of `linearOpCLM`. -/
def linearOpLinearMap {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀)
    (v : WeightedC2Alpha D r₀) (hv : IsAdmissibleWeight D r₀ v) (p c : ℝ) :
    WeightedC2Alpha D r₀ →ₗ[ℝ] WeightedC0Alpha D r₀ where
  toFun η :=
    { toFun := fun x ↦ @ite _ (x ∈ D.domain) (Classical.propDecidable _)
        (linearOp (weightedPotential D v) p c η x) 0
      zero_outside := fun x hx ↦ by simp [hx]
      bounded := by
        obtain ⟨C_pt, C_ho, hCpt, hCho, hbd⟩ := exists_linearOp_chart_bounds D hr₀ hv p c
        have hsub : closedBall (0 : E) r₀.val ⊆ closedBall (0 : E) (2 * r₀.val) :=
          closedBall_subset_closedBall (by linarith [r₀.pos])
        refine ⟨max C_pt C_ho * ‖η‖, fun x₀ hx₀ ↦ ⟨fun y hy ↦ ?_, ?_⟩⟩
        · have hx : D.chartMap x₀ y ∈ D.domain := r₀.mapsTo x₀ hx₀ (hsub hy)
          simp only [hx, ↓reduceIte]
          exact ((hbd η x₀ hx₀).1 y hy).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg η))
        · intro y₁ hy₁ y₂ hy₂
          have hx₁ : D.chartMap x₀ y₁ ∈ D.domain := r₀.mapsTo x₀ hx₀ (hsub hy₁)
          have hx₂ : D.chartMap x₀ y₂ ∈ D.domain := r₀.mapsTo x₀ hx₀ (hsub hy₂)
          change edist (@ite _ (D.chartMap x₀ y₁ ∈ D.domain) (Classical.propDecidable _) _ 0)
            (@ite _ (D.chartMap x₀ y₂ ∈ D.domain) (Classical.propDecidable _) _ 0) ≤ _
          simp only [hx₁, hx₂, ↓reduceIte]
          refine ((hbd η x₀ hx₀).2 y₁ hy₁ y₂ hy₂).trans
            (mul_le_mul_of_nonneg_right ?_ (by positivity))
          exact ENNReal.coe_le_coe.mpr (Real.toNNReal_le_toNNReal
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg η))) }
  map_add' η₁ η₂ := by
    apply WeightedC0Alpha.ext_on_domain
    intro x hx
    change @ite _ (x ∈ D.domain) (Classical.propDecidable _)
        (linearOp (weightedPotential D v) p c (fun y ↦ η₁ y + η₂ y) x) 0 =
      @ite _ (x ∈ D.domain) (Classical.propDecidable _)
        (linearOp (weightedPotential D v) p c η₁ x) 0 +
      @ite _ (x ∈ D.domain) (Classical.propDecidable _)
        (linearOp (weightedPotential D v) p c η₂ x) 0
    simp only [hx, ↓reduceIte]
    exact linearOp_add (η₁.contDiffOn.contDiffAt (D.isOpen_domain.mem_nhds hx))
      (η₂.contDiffOn.contDiffAt (D.isOpen_domain.mem_nhds hx))
  map_smul' a η := by
    apply WeightedC0Alpha.ext_on_domain
    intro x hx
    change @ite _ (x ∈ D.domain) (Classical.propDecidable _)
        (linearOp (weightedPotential D v) p c (fun y ↦ a * η y) x) 0 =
      a * @ite _ (x ∈ D.domain) (Classical.propDecidable _)
        (linearOp (weightedPotential D v) p c η x) 0
    simp only [hx, ↓reduceIte]
    exact linearOp_smul (η.contDiffOn.contDiffAt (D.isOpen_domain.mem_nhds hx))

lemma linearOpLinearMap_apply {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀)
    (v : WeightedC2Alpha D r₀) (hv : IsAdmissibleWeight D r₀ v) (p c : ℝ)
    (η : WeightedC2Alpha D r₀) {x : E} (hx : x ∈ D.domain) :
    linearOpLinearMap D hr₀ v hv p c η x = linearOp (weightedPotential D v) p c η x := by
  change @ite _ (x ∈ D.domain) (Classical.propDecidable _) _ 0 = _
  simp only [hx, ↓reduceIte]

/-- The linearized elliptic operator `L_{u_v,p,c}` as a continuous linear map
`WeightedC2Alpha D r₀ →L[ℝ] WeightedC0Alpha D r₀`. -/
def linearOpCLM {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀)
    (v : WeightedC2Alpha D r₀) (hv : IsAdmissibleWeight D r₀ v) (p c : ℝ) :
    WeightedC2Alpha D r₀ →L[ℝ] WeightedC0Alpha D r₀ :=
  LinearMap.mkContinuous (linearOpLinearMap D hr₀ v hv p c)
    ((exists_linearOp_chart_bounds D hr₀ hv p c).choose +
      (exists_linearOp_chart_bounds D hr₀ hv p c).choose_spec.choose)
    fun η ↦ by
      have hspec := (exists_linearOp_chart_bounds D hr₀ hv p c).choose_spec.choose_spec
      set C_pt := (exists_linearOp_chart_bounds D hr₀ hv p c).choose
      set C_ho := (exists_linearOp_chart_bounds D hr₀ hv p c).choose_spec.choose
      have hsub : closedBall (0 : E) r₀.val ⊆ closedBall (0 : E) (2 * r₀.val) :=
        closedBall_subset_closedBall (by linarith [r₀.pos])
      refine WeightedC0Alpha.norm_le_of_forall_chartC0AlphaNorm_le _ fun x₀ hx₀ ↦ ?_
      have hne : Nonempty (closedBall (0 : E) r₀.val) := ⟨⟨0, mem_closedBall_self r₀.pos.le⟩⟩
      have h1 : (⨆ y : closedBall (0 : E) r₀.val,
          |(linearOpLinearMap D hr₀ v hv p c η) (D.chartMap x₀ y)|) ≤ C_pt * ‖η‖ := by
        refine ciSup_le fun y ↦ ?_
        have hx : D.chartMap x₀ y.1 ∈ D.domain := r₀.mapsTo x₀ hx₀ (hsub y.2)
        rw [linearOpLinearMap_apply D hr₀ v hv p c η hx]
        exact (hspec.2.2 η x₀ hx₀).1 y.1 y.2
      have h2 : (nnHolderNorm weightedAlpha ((closedBall (0 : E) r₀.val).domRestrict
          ((linearOpLinearMap D hr₀ v hv p c η).toFun ∘ D.chartMap x₀)) : ℝ) ≤
          C_ho * ‖η‖ := by
        have hH : HolderOnWith (C_ho * ‖η‖).toNNReal weightedAlpha
            ((linearOpLinearMap D hr₀ v hv p c η).toFun ∘ D.chartMap x₀)
            (closedBall (0 : E) r₀.val) := by
          intro y₁ hy₁ y₂ hy₂
          have hx₁ : D.chartMap x₀ y₁ ∈ D.domain := r₀.mapsTo x₀ hx₀ (hsub hy₁)
          have hx₂ : D.chartMap x₀ y₂ ∈ D.domain := r₀.mapsTo x₀ hx₀ (hsub hy₂)
          change edist (linearOpLinearMap D hr₀ v hv p c η (D.chartMap x₀ y₁))
            (linearOpLinearMap D hr₀ v hv p c η (D.chartMap x₀ y₂)) ≤ _
          rw [linearOpLinearMap_apply D hr₀ v hv p c η hx₁,
            linearOpLinearMap_apply D hr₀ v hv p c η hx₂]
          exact (hspec.2.2 η x₀ hx₀).2 y₁ hy₁ y₂ hy₂
        have hle := hH.holderWith.nnholderNorm_le
        exact (NNReal.coe_le_coe.mpr hle).trans_eq
          (Real.coe_toNNReal _ (mul_nonneg hspec.2.1 (norm_nonneg η)))
      change (⨆ y : closedBall (0 : E) r₀.val,
          |(linearOpLinearMap D hr₀ v hv p c η) (D.chartMap x₀ y)|) +
        (nnHolderNorm weightedAlpha ((closedBall (0 : E) r₀.val).domRestrict
          ((linearOpLinearMap D hr₀ v hv p c η).toFun ∘ D.chartMap x₀)) : ℝ) ≤
        (C_pt + C_ho) * ‖η‖
      linarith

@[simp]
lemma linearOpCLM_apply {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀)
    (v : WeightedC2Alpha D r₀) (hv : IsAdmissibleWeight D r₀ v) (p c : ℝ)
    (η : WeightedC2Alpha D r₀) {x : E} (hx : x ∈ D.domain) :
    linearOpCLM D hr₀ v hv p c η x = linearOp (weightedPotential D v) p c η x :=
  linearOpLinearMap_apply D hr₀ v hv p c η hx

end LinearizedOperator

end TauCeti
