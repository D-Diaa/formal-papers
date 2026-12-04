/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.Hadamard.Visibility
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Completeness
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Trajectory
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Busemann Functions, Visibility Angles, and the Hopf Parametrization

Busemann functions (`Riemannian.busemannRay`, `Riemannian.busemannNormalized`), horospheres
(`Riemannian.horosphere`), the visibility angle (`Riemannian.visibilityAngle`) with its sharp
`2κ`-Lipschitz bound under `K ≥ -κ²`, the Hopf parametrization (`Riemannian.hopfMap`), and
constant-curvature sharpness and Euclidean witnesses on Hadamard manifolds, under standard Lean
axioms.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Metric Set
open PaperLib.Geometry.Riemannian TauCeti TauCeti.Manifold Topology
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

namespace Riemannian

/-! ### 1. Busemann Functions and Horospheres -/

section Busemann

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [MetricSpace X] [ChartedSpace H X] [SimplyConnectedSpace X] [IsManifold I ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)]
  [IsRiemannianManifold I X] [CompleteSpace X]

omit [I.Boundaryless] [SimplyConnectedSpace X] [IsRiemannianManifold I X] [CompleteSpace X] in
/-- The **Busemann function** associated to a unit tangent vector `v ∈ SX`, defined as the
decreasing limit `lim_{t → ∞} (dist q (c_v(t)) - t) = inf_{t ∈ ℝ} (dist q (c_v(t)) - t)`. -/
def busemannRay (_hK : HasNonposSectionalCurvature I X) (v : UnitTangentBundle I X) (q : X) : ℝ :=
  ⨅ t : ℝ, dist q (maximalGeodesic I X v.1.proj v.1.2 t) - t

omit [I.Boundaryless] [SimplyConnectedSpace X] [IsRiemannianManifold I X] [CompleteSpace X] in
/-- Definitional formula for `busemannRay`. -/
theorem busemannRay_def (hK : HasNonposSectionalCurvature I X) (v : UnitTangentBundle I X)
    (q : X) :
    busemannRay hK v q = ⨅ t : ℝ, dist q (maximalGeodesic I X v.1.proj v.1.2 t) - t := by
  rfl

/-- Along a unit-speed geodesic `c_v`, `t ↦ dist q (c_v t) - t` is antitone on `ℝ`. -/
theorem antitone_dist_maximalGeodesic_sub (hK : HasNonposSectionalCurvature I X)
    (v : UnitTangentBundle I X) (q : X) :
    Antitone (fun t : ℝ ↦ dist q (maximalGeodesic I X v.1.proj v.1.2 t) - t) := by
  intro s t hst
  have hv : ‖v.1.2‖ = 1 := (mem_unitTangentSet_iff I X).mp v.2
  have hd := dist_triangle q (maximalGeodesic I X v.1.proj v.1.2 s)
    (maximalGeodesic I X v.1.proj v.1.2 t)
  rw [isIsometricLine_maximalGeodesic_of_unit hK hv s t, abs_of_nonpos (sub_nonpos.mpr hst)] at hd
  linarith

/-- On a Hadamard manifold, `dist q (c_v t) - t → busemannRay hK v q` as `t → ∞`. -/
theorem tendsto_dist_maximalGeodesic_sub_busemannRay (hK : HasNonposSectionalCurvature I X)
    (v : UnitTangentBundle I X) (q : X) :
    Tendsto (fun t : ℝ ↦ dist q (maximalGeodesic I X v.1.proj v.1.2 t) - t)
      atTop (𝓝 (busemannRay hK v q)) := by
  rw [busemannRay_def]
  refine tendsto_atTop_ciInf (antitone_dist_maximalGeodesic_sub hK v q) ⟨-dist q v.1.proj, ?_⟩
  rintro _ ⟨t, rfl⟩
  have hv : ‖v.1.2‖ = 1 := (mem_unitTangentSet_iff I X).mp v.2
  have h1 := dist_triangle v.1.proj q (maximalGeodesic I X v.1.proj v.1.2 t)
  have h0 : dist v.1.proj (maximalGeodesic I X v.1.proj v.1.2 t) = |t| := by
    simpa [maximalGeodesic_zero] using isIsometricLine_maximalGeodesic_of_unit hK hv 0 t
  rw [h0, dist_comm v.1.proj q] at h1
  linarith [le_abs_self t]

/-- The Busemann function of `v` vanishes at the basepoint `v.1.proj`. -/
@[simp]
theorem busemannRay_self (hK : HasNonposSectionalCurvature I X) (v : UnitTangentBundle I X) :
    busemannRay hK v v.1.proj = 0 := by
  have hv : ‖v.1.2‖ = 1 := (mem_unitTangentSet_iff I X).mp v.2
  have hev : (fun t : ℝ ↦ dist v.1.proj (maximalGeodesic I X v.1.proj v.1.2 t) - t) =ᶠ[atTop]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h0 := isIsometricLine_maximalGeodesic_of_unit hK hv 0 t
    rw [maximalGeodesic_zero, zero_sub, abs_neg, abs_of_nonneg ht] at h0; linarith
  exact tendsto_nhds_unique (tendsto_dist_maximalGeodesic_sub_busemannRay hK v v.1.proj)
    (tendsto_const_nhds.congr' hev.symm)

/-- The Busemann function is `1`-Lipschitz in `q`. -/
theorem abs_busemannRay_sub_le_dist (hK : HasNonposSectionalCurvature I X)
    (v : UnitTangentBundle I X) (q₁ q₂ : X) :
    |busemannRay hK v q₁ - busemannRay hK v q₂| ≤ dist q₁ q₂ := by
  have hlim := ((tendsto_dist_maximalGeodesic_sub_busemannRay hK v q₁).sub
    (tendsto_dist_maximalGeodesic_sub_busemannRay hK v q₂)).abs
  refine le_of_tendsto hlim (Eventually.of_forall fun t ↦ ?_)
  rw [sub_sub_sub_cancel_right]
  exact abs_dist_sub_le q₁ q₂ (maximalGeodesic I X v.1.proj v.1.2 t)

/-- The **normalized Busemann function** `b_ξ(q, p)`, normalized to vanish at `q = p`. -/
def busemannNormalized (hK : HasNonposSectionalCurvature I X) (ξ : VisualBoundary I X)
    (q p : X) : ℝ :=
  busemannRay hK (visualRayUnitTangent hK p ξ) q

/-- Definitional formula for `busemannNormalized`. -/
theorem busemannNormalized_def (hK : HasNonposSectionalCurvature I X) (ξ : VisualBoundary I X)
    (q p : X) :
    busemannNormalized hK ξ q p = busemannRay hK (visualRayUnitTangent hK p ξ) q := by
  rfl

/-- The **horosphere** centered at `ξ ∈ ∂X` passing through `p ∈ X`. -/
def horosphere (hK : HasNonposSectionalCurvature I X) (ξ : VisualBoundary I X) (p : X) : Set X :=
  {q | busemannNormalized hK ξ q p = 0}

/-- Definitional formula for `horosphere`. -/
theorem horosphere_def (hK : HasNonposSectionalCurvature I X) (ξ : VisualBoundary I X) (p : X) :
    horosphere hK ξ p = {q | busemannNormalized hK ξ q p = 0} := by
  rfl

/-- Membership characterization for `horosphere`. -/
@[simp]
theorem mem_horosphere_iff (hK : HasNonposSectionalCurvature I X) (ξ : VisualBoundary I X)
    (p q : X) :
    q ∈ horosphere hK ξ p ↔ busemannNormalized hK ξ q p = 0 := by
  rfl

/-- Normalization `b_ξ(p, p) = 0`. -/
@[simp]
theorem busemannNormalized_self (hK : HasNonposSectionalCurvature I X) (ξ : VisualBoundary I X)
    (p : X) :
    busemannNormalized hK ξ p p = 0 := by
  rw [busemannNormalized_def]
  simpa only [visualRayUnitTangent_proj] using busemannRay_self hK (visualRayUnitTangent hK p ξ)

private theorem dist_visualRay_eq (hK : HasNonposSectionalCurvature I X)
    (p : X) (ξ : VisualBoundary I X) {T : ℝ} (hT : 0 ≤ T) :
    dist p (visualRay hK p ξ T) = T := by
  rw [visualRay_def]
  have := isIsometricLine_maximalGeodesic_of_unit hK (norm_visualRayDir hK p ξ) 0 T
  rwa [maximalGeodesic_zero, zero_sub, abs_neg, abs_of_nonneg hT] at this

private theorem tendsto_dist_visualRay_sub (hK : HasNonposSectionalCurvature I X)
    (ξ : VisualBoundary I X) (q p : X) :
    Tendsto (fun t : ℝ ↦ dist q (visualRay hK p ξ t) - t) atTop
      (𝓝 (busemannNormalized hK ξ q p)) := by
  rw [busemannNormalized_def]
  exact (tendsto_dist_maximalGeodesic_sub_busemannRay hK (visualRayUnitTangent hK p ξ) q).congr
    fun t ↦ by rw [visualRayUnitTangent_def, visualRay_def]

/-- Along `t ↦ visualRay hK p ξ t`, the normalized Busemann function satisfies
`b_ξ(c_{p, ξ}(t), p) = -t` for all `t : ℝ`. -/
theorem busemannNormalized_visualRay (hK : HasNonposSectionalCurvature I X)
    (ξ : VisualBoundary I X) (p : X) (t : ℝ) :
    busemannNormalized hK ξ (visualRay hK p ξ t) p = -t := by
  have hev : (fun s : ℝ ↦ dist (visualRay hK p ξ t) (visualRay hK p ξ s) - s) =ᶠ[atTop]
      fun _ ↦ -t := by
    filter_upwards [eventually_ge_atTop t] with s hs
    rw [visualRay_def, visualRay_def,
      isIsometricLine_maximalGeodesic_of_unit hK (norm_visualRayDir hK p ξ) t s,
      abs_of_nonpos (sub_nonpos.mpr hs)]; ring
  exact tendsto_nhds_unique (tendsto_dist_visualRay_sub hK ξ (visualRay hK p ξ t) p)
    (tendsto_const_nhds.congr' hev.symm)

/-- The normalized Busemann function is `1`-Lipschitz in its first point argument. -/
theorem abs_busemannNormalized_sub_le (hK : HasNonposSectionalCurvature I X)
    (ξ : VisualBoundary I X) (q₁ q₂ p : X) :
    |busemannNormalized hK ξ q₁ p - busemannNormalized hK ξ q₂ p| ≤ dist q₁ q₂ :=
  abs_busemannRay_sub_le_dist hK (visualRayUnitTangent hK p ξ) q₁ q₂

private theorem busemannNormalized_maximalGeodesic_eq_neg_integral
    (hK : HasNonposSectionalCurvature I X) (ξ : VisualBoundary I X)
    (p : X) (v : TangentSpace I p) (t : ℝ) :
    busemannNormalized hK ξ (maximalGeodesic I X p v t) p =
      -∫ s in (0 : ℝ)..t,
        ⟪visualRayDir hK (maximalGeodesic I X p v s) ξ,
          curveVelocity I (maximalGeodesic I X p v) s⟫_ℝ := by
  let _ : IsContinuousRiemannianBundle E (fun x : X ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
      (V := fun x : X ↦ TangentSpace I x)
  set γ := maximalGeodesic I X p v
  set z₀ : TangentBundle I X := TotalSpace.mk' E p v
  have hcomp : ∀ s : ℝ, completeGeodesicFlow I X s z₀ =
      TotalSpace.mk' E (γ s) (curveVelocity I γ s) := fun s ↦
    completeGeodesicFlow_eq_mk_curveVelocity (I := I) (M := X) (z := z₀)
      ((geodesicInterval_eq_univ_of_completeSpace (I := I) p v) ▸ mem_univ s)
  have hvel_cont : Continuous (fun s : ℝ ↦
      (TotalSpace.mk' E (γ s) (curveVelocity I γ s) : TangentBundle I X)) :=
    ((continuous_completeGeodesicFlow (isGeodesicallyCompleteAt_of_completeSpace (I := I))).comp
      (continuous_id.prodMk continuous_const)).congr hcomp
  have hγ_cont : Continuous γ :=
    (FiberBundle.continuous_proj E (TangentSpace I)).comp hvel_cont
  have hnorm_vel : ∀ s : ℝ, ‖curveVelocity I γ s‖ = ‖v‖ := fun s ↦ by
    have h := completeGeodesicFlow_norm_snd (I := I) (M := X) s z₀; rwa [hcomp s] at h
  set R : ℝ := |t| * ‖v‖ + 1
  have hne : ∀ {T : ℝ}, R < T → ∀ s ∈ uIcc (0 : ℝ) t, γ s ≠ visualRay hK p ξ T := by
    intro T hT s hs heq
    have hs_abs : |s| ≤ |t| := by
      rcases le_total 0 t with ht | ht
      · rw [uIcc_of_le ht] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg ht]; exact hs.2
      · rw [uIcc_of_ge ht] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos ht]; linarith [hs.1]
    have hd1 : dist p (γ s) = |s| * ‖v‖ := by
      simpa [γ, maximalGeodesic_zero] using dist_maximalGeodesic_eq_abs_mul_norm hK p v 0 s
    have hT0 : 0 ≤ T := by linarith [mul_nonneg (abs_nonneg t) (norm_nonneg v)]
    rw [heq, dist_visualRay_eq hK p ξ hT0] at hd1
    linarith [mul_le_mul_of_nonneg_right hs_abs (norm_nonneg v)]
  have hcont_integrand : ∀ {T : ℝ}, R < T → ContinuousOn (fun s ↦
      ⟪hadamardDir hK (γ s) (visualRay hK p ξ T), curveVelocity I γ s⟫_ℝ) (uIcc 0 t) := by
    intro T hT
    have hlog : ContinuousOn (fun s ↦
        (TotalSpace.mk' E (γ s) (hadamardLog hK (γ s) (visualRay hK p ξ T)) :
          TangentBundle I X)) (uIcc 0 t) :=
      ((continuous_hadamardLog_totalSpace hK).comp (hγ_cont.prodMk continuous_const)).continuousOn
    have hinv : ContinuousOn (fun s ↦ (dist (γ s) (visualRay hK p ξ T))⁻¹) (uIcc 0 t) :=
      (hγ_cont.dist continuous_const).continuousOn.inv₀ fun s hs ↦
        dist_ne_zero.mpr (hne hT s hs)
    exact (hinv.mul (hlog.inner_bundle hvel_cont.continuousOn)).congr fun s _ ↦ by
      simp only [Pi.mul_apply, hadamardDir_def, real_inner_smul_left]
  have hftc : ∀ᶠ T in atTop, dist (γ t) (visualRay hK p ξ T) - T =
      -∫ s in (0 : ℝ)..t, ⟪hadamardDir hK (γ s) (visualRay hK p ξ T), curveVelocity I γ s⟫_ℝ := by
    filter_upwards [eventually_gt_atTop R] with T hT
    have hT0 : 0 ≤ T := by linarith [mul_nonneg (abs_nonneg t) (norm_nonneg v)]
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun r ↦ dist (visualRay hK p ξ T) (γ r))
        (-⟪hadamardDir hK (γ s) (visualRay hK p ξ T), curveVelocity I γ s⟫_ℝ) s := by
      intro s hs
      have hneq := hne hT s hs
      have hd := hasDerivAt_comp_geodesic (I := I) (M := X) (f := dist (visualRay hK p ξ T))
        (q := p) (v := v) (t := s) ((contMDiffAt_dist_hadamard hK hneq).mdifferentiableAt (by simp))
      rwa [mgradient_dist_eq_neg_hadamardDir hK hneq, inner_neg_left] at hd
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_integrand hT).neg.intervalIntegrable
    rw [intervalIntegral.integral_neg, show γ 0 = p from maximalGeodesic_zero p v,
      dist_comm (visualRay hK p ξ T) p, dist_visualRay_eq hK p ξ hT0,
      dist_comm (visualRay hK p ξ T) (γ t)] at hint
    exact hint.symm
  have hlim_rhs : Tendsto (fun T : ℝ ↦
      -∫ s in (0 : ℝ)..t, ⟪hadamardDir hK (γ s) (visualRay hK p ξ T), curveVelocity I γ s⟫_ℝ)
      atTop (𝓝 (-∫ s in (0 : ℝ)..t, ⟪visualRayDir hK (γ s) ξ, curveVelocity I γ s⟫_ℝ)) := by
    apply Tendsto.neg
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ ‖v‖) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [eventually_gt_atTop R] with T hT
      exact ((hcont_integrand hT).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [eventually_gt_atTop R] with T hT
      filter_upwards with s hs
      rw [Real.norm_eq_abs]
      calc |⟪hadamardDir hK (γ s) (visualRay hK p ξ T), curveVelocity I γ s⟫_ℝ|
          ≤ ‖hadamardDir hK (γ s) (visualRay hK p ξ T)‖ * ‖curveVelocity I γ s‖ :=
            abs_real_inner_le_norm _ _
        _ = ‖v‖ := by
            rw [norm_hadamardDir hK (hne hT s (Set.uIoc_subset_uIcc hs)), hnorm_vel s, one_mul]
    · filter_upwards with s _
      exact (tendsto_hadamardDir_visualRay hK p (γ s) ξ).inner tendsto_const_nhds
  exact tendsto_nhds_unique (tendsto_dist_visualRay_sub hK ξ (γ t) p)
    (hlim_rhs.congr' (hftc.mono fun _ h ↦ h.symm))

/-- Antisymmetry of the normalized Busemann function: `b_ξ(p, q) = -b_ξ(q, p)`. -/
theorem busemannNormalized_symm (hK : HasNonposSectionalCurvature I X) (ξ : VisualBoundary I X)
    (p q : X) :
    busemannNormalized hK ξ p q = -busemannNormalized hK ξ q p := by
  set z : TangentBundle I X := TotalSpace.mk' E p (hadamardLog hK p q)
  set w : TangentBundle I X := TotalSpace.mk' E q (hadamardLog hK q p)
  have hcomp_all := isGeodesicallyCompleteAt_of_completeSpace (I := I) (M := X)
  have hI_z := geodesicInterval_eq_univ_of_completeSpace (I := I) p (hadamardLog hK p q)
  have hI_w := geodesicInterval_eq_univ_of_completeSpace (I := I) q (hadamardLog hK q p)
  have hq : maximalGeodesic I X p (hadamardLog hK p q) 1 = q := by
    rw [← riemannianExp_smul, one_smul, riemannianExp_hadamardLog]
  have hp : maximalGeodesic I X q (hadamardLog hK q p) 1 = p := by
    rw [← riemannianExp_smul, one_smul, riemannianExp_hadamardLog]
  have hrev_flow : ∀ s : ℝ,
      completeGeodesicFlow I X s (TotalSpace.mk' E (completeGeodesicFlow I X 1 z).proj
        (-(completeGeodesicFlow I X 1 z).2)) =
      TotalSpace.mk' E (completeGeodesicFlow I X (1 - s) z).proj
        (-(completeGeodesicFlow I X (1 - s) z).2) := fun s ↦ by
    rw [← completeGeodesicFlow_neg_flip (I := I) (M := X) (z := z) (t := 1) (hI_z ▸ mem_univ 1),
      ← completeGeodesicFlow_add hcomp_all s (-1), show s + -1 = -(1 - s) by ring]
    exact completeGeodesicFlow_neg_flip (I := I) (M := X) (z := z) (t := 1 - s)
      (hI_z ▸ mem_univ (1 - s))
  have hw_eq : w = TotalSpace.mk' E (completeGeodesicFlow I X 1 z).proj
      (-(completeGeodesicFlow I X 1 z).2) := by
    have hproj_p : (completeGeodesicFlow I X 1
        (TotalSpace.mk' E (completeGeodesicFlow I X 1 z).proj
          (-(completeGeodesicFlow I X 1 z).2))).proj = p := by
      rw [hrev_flow 1, sub_self, completeGeodesicFlow_zero]
    rw [completeGeodesicFlow_proj, ← riemannianExp_smul, one_smul] at hproj_p
    have hexp : ∀ (y : X) (hy : y = q) (u : TangentSpace I y),
        riemannianExp I X y u = p → w = TotalSpace.mk' E y u := by
      rintro y rfl u hu
      have : hadamardLog hK y p = u := by rw [← hu, hadamardLog_riemannianExp]
      rw [← this]
    exact hexp _ ((completeGeodesicFlow_proj 1 z).trans hq) _ hproj_p
  have hinner_rev : ∀ s : ℝ,
      ⟪visualRayDir hK (maximalGeodesic I X q (hadamardLog hK q p) s) ξ,
        curveVelocity I (maximalGeodesic I X q (hadamardLog hK q p)) s⟫_ℝ =
      -⟪visualRayDir hK (maximalGeodesic I X p (hadamardLog hK p q) (1 - s)) ξ,
        curveVelocity I (maximalGeodesic I X p (hadamardLog hK p q)) (1 - s)⟫_ℝ := fun s ↦ by
    have hmk : TotalSpace.mk' E (maximalGeodesic I X q (hadamardLog hK q p) s)
        (curveVelocity I (maximalGeodesic I X q (hadamardLog hK q p)) s) =
      TotalSpace.mk' E (maximalGeodesic I X p (hadamardLog hK p q) (1 - s))
        (-curveVelocity I (maximalGeodesic I X p (hadamardLog hK p q)) (1 - s)) := by
      rw [← completeGeodesicFlow_eq_mk_curveVelocity (z := w) (hI_w ▸ mem_univ s), hw_eq,
        hrev_flow s, completeGeodesicFlow_eq_mk_curveVelocity (z := z) (hI_z ▸ mem_univ (1 - s))]
    have haux : ∀ (a b : TangentBundle I X), a = b →
        ⟪visualRayDir hK a.proj ξ, a.2⟫_ℝ = ⟪visualRayDir hK b.proj ξ, b.2⟫_ℝ :=
      fun _ _ h ↦ by rw [h]
    simpa [inner_neg_right] using haux _ _ hmk
  have h1 := busemannNormalized_maximalGeodesic_eq_neg_integral hK ξ q (hadamardLog hK q p) 1
  have h2 := busemannNormalized_maximalGeodesic_eq_neg_integral hK ξ p (hadamardLog hK p q) 1
  rw [hp] at h1; rw [hq] at h2; rw [h1, h2, neg_neg]
  simp_rw [hinner_rev]
  rw [intervalIntegral.integral_neg, neg_neg,
    intervalIntegral.integral_comp_sub_left (fun s ↦
      ⟪visualRayDir hK (maximalGeodesic I X p (hadamardLog hK p q) s) ξ,
        curveVelocity I (maximalGeodesic I X p (hadamardLog hK p q)) s⟫_ℝ) (1 : ℝ)]
  norm_num

/-- Cocycle identity for the normalized Busemann function:
`b_ξ(p, q) = b_ξ(p, r) + b_ξ(r, q)`. -/
theorem busemannNormalized_cocycle (hK : HasNonposSectionalCurvature I X) (ξ : VisualBoundary I X)
    (p q r : X) :
    busemannNormalized hK ξ p q =
      busemannNormalized hK ξ p r + busemannNormalized hK ξ r q := by
  have hle : ∀ a b c : X, busemannNormalized hK ξ a b ≤
      busemannNormalized hK ξ a c + busemannNormalized hK ξ c b := by
    intro a b c
    have hstep : ∀ t : ℝ, 0 ≤ t →
        busemannNormalized hK ξ (visualRay hK c ξ t) b ≤ busemannNormalized hK ξ c b - t := by
      intro t ht
      have hcont_geod : Continuous (fun u : TangentSpace I c ↦ maximalGeodesic I X c u t) :=
        ((FiberBundle.continuous_proj E (TangentSpace I)).comp
          ((continuous_completeGeodesicFlow
            (isGeodesicallyCompleteAt_of_completeSpace (I := I) (M := X))).comp
            (continuous_const.prodMk
              (FiberBundle.continuous_totalSpaceMk (F := E) (E := TangentSpace I) c)))).congr
          fun u ↦ completeGeodesicFlow_proj t (TotalSpace.mk' E c u)
      have hgeod_lim : Tendsto (fun s : ℝ ↦
          maximalGeodesic I X c (hadamardDir hK c (visualRay hK b ξ s)) t)
          atTop (𝓝 (visualRay hK c ξ t)) := by
        rw [visualRay_def]
        exact (hcont_geod.tendsto _).comp (tendsto_hadamardDir_visualRay hK b c ξ)
      have hdist0 : Tendsto (fun s : ℝ ↦ dist (visualRay hK c ξ t)
          (maximalGeodesic I X c (hadamardDir hK c (visualRay hK b ξ s)) t)) atTop (𝓝 0) := by
        simpa [dist_self] using (tendsto_const_nhds (x := visualRay hK c ξ t)).dist hgeod_lim
      have hlim_r : Tendsto (fun s : ℝ ↦
          dist (visualRay hK c ξ t)
            (maximalGeodesic I X c (hadamardDir hK c (visualRay hK b ξ s)) t) +
          (dist c (visualRay hK b ξ s) - s) - t)
          atTop (𝓝 (busemannNormalized hK ξ c b - t)) := by
        simpa [zero_add] using (hdist0.add (tendsto_dist_visualRay_sub hK ξ c b)).sub
          tendsto_const_nhds
      refine le_of_tendsto_of_tendsto (tendsto_dist_visualRay_sub hK ξ (visualRay hK c ξ t) b)
        hlim_r ?_
      filter_upwards [eventually_gt_atTop (dist c b + t)] with s hs
      have hds : t < dist c (visualRay hK b ξ s) := by
        have htri := dist_triangle b c (visualRay hK b ξ s)
        rw [dist_visualRay_eq hK b ξ (by linarith [dist_nonneg (x := c) (y := b)]),
          dist_comm b c] at htri
        linarith
      have hne : c ≠ visualRay hK b ξ s := fun heq ↦ by rw [← heq, dist_self] at hds; linarith
      have hseg := isIsometricLine_maximalGeodesic_of_unit hK (norm_hadamardDir hK hne) t
        (dist c (visualRay hK b ξ s))
      rw [maximalGeodesic_hadamardDir_dist hK c (visualRay hK b ξ s),
        abs_of_nonpos (sub_nonpos.mpr hds.le)] at hseg
      have htri := dist_triangle (visualRay hK c ξ t)
        (maximalGeodesic I X c (hadamardDir hK c (visualRay hK b ξ s)) t) (visualRay hK b ξ s)
      linarith
    refine ge_of_tendsto ((tendsto_dist_visualRay_sub hK ξ a c).add tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h1 : busemannNormalized hK ξ a b - busemannNormalized hK ξ (visualRay hK c ξ t) b ≤
        dist a (visualRay hK c ξ t) :=
      (le_abs_self _).trans (abs_busemannNormalized_sub_le hK ξ a (visualRay hK c ξ t) b)
    linarith [hstep t ht]
  refine le_antisymm (hle p q r) ?_
  have hrev := hle q p r
  rw [busemannNormalized_symm hK ξ q p, busemannNormalized_symm hK ξ q r,
    busemannNormalized_symm hK ξ r p] at hrev
  linarith

/-- Translation along the unit geodesic flow shifts the Busemann function centered at `v⁻` by
`+t`. -/
theorem busemannNormalized_pastEndpoint_unitGeodesicFlow
    (hK : HasNonposSectionalCurvature I X) (p₀ : X) (t : ℝ) (v : UnitTangentBundle I X) :
    busemannNormalized hK (pastEndpoint I X v) (unitGeodesicFlow I X t v).1.proj p₀ =
      busemannNormalized hK (pastEndpoint I X v) v.1.proj p₀ + t := by
  rw [busemannNormalized_cocycle hK (pastEndpoint I X v) (unitGeodesicFlow I X t v).1.proj p₀
    v.1.proj]
  have hproj : (unitGeodesicFlow I X t v).1.proj =
      visualRay hK v.1.proj (pastEndpoint I X v) (-t) := by
    rw [unitGeodesicFlow_val, completeGeodesicFlow_proj, visualRay_def]
    have hflip : visualRayUnitTangent hK v.1.proj (pastEndpoint I X v) =
        flipUnitTangent I X v := by
      rw [pastEndpoint_def]
      exact visualRayUnitTangent_futureEndpoint_of_proj_eq hK (by rw [flipUnitTangent_val])
    have hdir : visualRayDir hK v.1.proj (pastEndpoint I X v) = -v.1.2 := by
      have h1 : (visualRayUnitTangent hK v.1.proj (pastEndpoint I X v)).1 =
          (flipUnitTangent I X v).1 := congrArg Subtype.val hflip
      rw [visualRayUnitTangent_def, flipUnitTangent_val] at h1
      exact TotalSpace.mk_inj.mp h1
    rw [hdir, maximalGeodesic_neg]; simp
  rw [hproj, busemannNormalized_visualRay, neg_neg, add_comm]

/-- Joint continuity of the normalized Busemann function `(ξ, q, p) ↦ b_ξ(q, p)`. -/
theorem continuous_busemannNormalized (hK : HasNonposSectionalCurvature I X) :
    Continuous (fun x : VisualBoundary I X × X × X ↦ busemannNormalized hK x.1 x.2.1 x.2.2) := by
  let _ : IsContinuousRiemannianBundle E (fun x : X ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
      (V := fun x : X ↦ TangentSpace I x)
  let base : (VisualBoundary I X × X × X) × ℝ → X := fun w ↦
    maximalGeodesic I X w.1.2.2 (hadamardLog hK w.1.2.2 w.1.2.1) w.2
  have hvel_cont : Continuous (fun w : (VisualBoundary I X × X × X) × ℝ ↦
      (TotalSpace.mk' E (base w)
        (curveVelocity I (maximalGeodesic I X w.1.2.2 (hadamardLog hK w.1.2.2 w.1.2.1)) w.2) :
        TangentBundle I X)) :=
    ((continuous_completeGeodesicFlow
      (isGeodesicallyCompleteAt_of_completeSpace (I := I) (M := X))).comp
      (continuous_snd.prodMk ((continuous_hadamardLog_totalSpace hK).comp
        (((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_fst))))))).congr fun w ↦
      completeGeodesicFlow_eq_mk_curveVelocity (I := I) (M := X)
        (z := TotalSpace.mk' E w.1.2.2 (hadamardLog hK w.1.2.2 w.1.2.1))
        ((geodesicInterval_eq_univ_of_completeSpace (I := I)
          w.1.2.2 (hadamardLog hK w.1.2.2 w.1.2.1)) ▸ mem_univ w.2)
  have hray_cont : Continuous (fun w : (VisualBoundary I X × X × X) × ℝ ↦
      (TotalSpace.mk' E (base w) (visualRayDir hK (base w) w.1.1) : TangentBundle I X)) :=
    (continuous_subtype_val.comp ((continuous_visualRayUnitTangent hK).comp
      (((FiberBundle.continuous_proj E (TangentSpace I)).comp hvel_cont).prodMk
        (continuous_fst.comp continuous_fst)))).congr fun w ↦ by
      dsimp only [Function.comp_apply]; rw [visualRayUnitTangent_def]
  let f : (VisualBoundary I X × X × X) → ℝ → ℝ := fun x s ↦
    ⟪visualRayDir hK (maximalGeodesic I X x.2.2 (hadamardLog hK x.2.2 x.2.1) s) x.1,
      curveVelocity I (maximalGeodesic I X x.2.2 (hadamardLog hK x.2.2 x.2.1)) s⟫_ℝ
  have hf_cont : Continuous f.uncurry := hray_cont.inner_bundle hvel_cont
  have hint_cont := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hf_cont (0 : ℝ) (1 : ℝ)).neg
  refine hint_cont.congr fun x ↦ ?_
  have h1 : maximalGeodesic I X x.2.2 (hadamardLog hK x.2.2 x.2.1) 1 = x.2.1 := by
    rw [← riemannianExp_smul, one_smul, riemannianExp_hadamardLog]
  dsimp only [Pi.neg_apply, f]
  rw [← busemannNormalized_maximalGeodesic_eq_neg_integral hK x.1 x.2.2
    (hadamardLog hK x.2.2 x.2.1) 1, h1]

/-- First derivative of `b_ξ(·, p)` along any geodesic `t ↦ maximalGeodesic I X q u t` at `t = 0`:
`(d/dt)|_{t=0} b_ξ(γ(t), p) = -⟪u, visualRayDir hK q ξ⟫_ℝ`. -/
theorem hasDerivAt_busemannNormalized_comp_geodesic (hK : HasNonposSectionalCurvature I X)
    (ξ : VisualBoundary I X) (p q : X) (u : TangentSpace I q) :
    HasDerivAt (fun t : ℝ ↦ busemannNormalized hK ξ (maximalGeodesic I X q u t) p)
      (-⟪u, visualRayDir hK q ξ⟫_ℝ) 0 := by
  let _ : IsContinuousRiemannianBundle E (fun x : X ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
      (V := fun x : X ↦ TangentSpace I x)
  set γ := maximalGeodesic I X q u
  set z₀ : TangentBundle I X := TotalSpace.mk' E q u
  have hI := geodesicInterval_eq_univ_of_completeSpace (I := I) q u
  have hvel_cont : Continuous (fun s : ℝ ↦
      (TotalSpace.mk' E (γ s) (curveVelocity I γ s) : TangentBundle I X)) :=
    ((continuous_completeGeodesicFlow (isGeodesicallyCompleteAt_of_completeSpace (I := I))).comp
      (continuous_id.prodMk continuous_const)).congr fun s ↦
        completeGeodesicFlow_eq_mk_curveVelocity (I := I) (M := X) (z := z₀) (hI ▸ mem_univ s)
  have hray_cont : Continuous (fun s : ℝ ↦
      (TotalSpace.mk' E (γ s) (visualRayDir hK (γ s) ξ) : TangentBundle I X)) :=
    (continuous_subtype_val.comp ((continuous_visualRayUnitTangent hK).comp
      (((FiberBundle.continuous_proj E (TangentSpace I)).comp hvel_cont).prodMk
        (continuous_const (y := ξ))))).congr fun s ↦ by
      dsimp only [Function.comp_apply]; rw [visualRayUnitTangent_def]
  have hf_cont : Continuous (fun s : ℝ ↦ ⟪visualRayDir hK (γ s) ξ, curveVelocity I γ s⟫_ℝ) :=
    hray_cont.inner_bundle hvel_cont
  have hd_int := (intervalIntegral.integral_hasDerivAt_right
    (hf_cont.intervalIntegrable 0 0)
    (hf_cont.stronglyMeasurableAtFilter volume (𝓝 0)) hf_cont.continuousAt).neg.add_const
    (busemannNormalized hK ξ q p)
  have hval0 : ⟪visualRayDir hK (γ 0) ξ, curveVelocity I γ 0⟫_ℝ = ⟪u, visualRayDir hK q ξ⟫_ℝ := by
    have hcomp := completeGeodesicFlow_eq_mk_curveVelocity (I := I) (M := X) (z := z₀)
      (hI ▸ mem_univ 0)
    rw [completeGeodesicFlow_zero] at hcomp
    have haux : ∀ (a b : TangentBundle I X), a = b →
        ⟪visualRayDir hK a.proj ξ, a.2⟫_ℝ = ⟪visualRayDir hK b.proj ξ, b.2⟫_ℝ :=
      fun _ _ h ↦ by rw [h]
    rw [← haux _ _ hcomp, real_inner_comm]
  rw [hval0] at hd_int
  refine hd_int.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [Pi.neg_apply]
  rw [busemannNormalized_cocycle hK ξ (γ t) p q,
    busemannNormalized_maximalGeodesic_eq_neg_integral hK ξ q u t]

/-- Invariance of the normalized Busemann function under smooth Riemannian isometries. -/
theorem busemannNormalized_map
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
    {Y : Type*} [MetricSpace Y] [ChartedSpace H' Y] [SimplyConnectedSpace Y] [IsManifold J ∞ Y]
    [RiemannianBundle (fun y : Y ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : Y ↦ TangentSpace J y)]
    [IsRiemannianManifold J Y] [CompleteSpace Y]
    (Φ : RiemannianIsometry I J X Y)
    (hKX : HasNonposSectionalCurvature I X) (hKY : HasNonposSectionalCurvature J Y)
    (ξ : VisualBoundary I X) (q p : X) :
    busemannNormalized hKY (RiemannianIsometry.visualBoundaryHomeomorph Φ ξ) (Φ q) (Φ p) =
      busemannNormalized hKX ξ q p := by
  have h1 := (tendsto_dist_visualRay_sub hKY (RiemannianIsometry.visualBoundaryHomeomorph Φ ξ)
    (Φ q) (Φ p)).congr fun t ↦ by
    have hdist : dist (Φ q) (Φ (visualRay hKX p ξ t)) = dist q (visualRay hKX p ξ t) :=
      (Φ : X ≃ᵢ Y).dist_eq q (visualRay hKX p ξ t)
    rw [visualRay_map Φ hKX hKY p ξ t, hdist]
  exact tendsto_nhds_unique h1 (tendsto_dist_visualRay_sub hKX ξ q p)

end Busemann

/-! ### 2. Visibility Angle and Sharp `2κ`-Lipschitz Regularity -/

section VisibilityAngle

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [MetricSpace X] [ChartedSpace H X] [SimplyConnectedSpace X] [IsManifold I ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)]
  [IsRiemannianManifold I X] [CompleteSpace X]

/-- The **visibility angle** `∠_q(ξ, η)` between two ideal boundary points `ξ, η ∈ ∂X` viewed from
`q ∈ X`, defined as the angle in `T_q X` between `visualRayDir hK q ξ` and
`visualRayDir hK q η`. -/
def visibilityAngle (hK : HasNonposSectionalCurvature I X) (q : X)
    (ξ η : VisualBoundary I X) : ℝ :=
  InnerProductGeometry.angle (visualRayDir hK q ξ) (visualRayDir hK q η)

/-- Definitional formula for `visibilityAngle`. -/
theorem visibilityAngle_def (hK : HasNonposSectionalCurvature I X) (q : X)
    (ξ η : VisualBoundary I X) :
    visibilityAngle hK q ξ η =
      InnerProductGeometry.angle (visualRayDir hK q ξ) (visualRayDir hK q η) := by
  rfl

/-- The visibility angle is nonnegative. -/
theorem visibilityAngle_nonneg (hK : HasNonposSectionalCurvature I X) (q : X)
    (ξ η : VisualBoundary I X) :
    0 ≤ visibilityAngle hK q ξ η :=
  InnerProductGeometry.angle_nonneg _ _

/-- The visibility angle is at most `π`. -/
theorem visibilityAngle_le_pi (hK : HasNonposSectionalCurvature I X) (q : X)
    (ξ η : VisualBoundary I X) :
    visibilityAngle hK q ξ η ≤ Real.pi :=
  InnerProductGeometry.angle_le_pi _ _

/-- The visibility angle of a boundary point with itself is `0`. -/
@[simp]
theorem visibilityAngle_self (hK : HasNonposSectionalCurvature I X) (q : X)
    (ξ : VisualBoundary I X) :
    visibilityAngle hK q ξ ξ = 0 := by
  rw [visibilityAngle_def]
  exact InnerProductGeometry.angle_self fun h ↦
    (zero_ne_one : (0 : ℝ) ≠ 1) (by simpa [h] using norm_visualRayDir hK q ξ)

/-- Symmetry of the visibility angle. -/
theorem visibilityAngle_comm (hK : HasNonposSectionalCurvature I X) (q : X)
    (ξ η : VisualBoundary I X) :
    visibilityAngle hK q ξ η = visibilityAngle hK q η ξ :=
  InnerProductGeometry.angle_comm _ _

/-- The visibility angle `∠_q(ξ, η)` vanishes if and only if `ξ = η`. -/
theorem visibilityAngle_eq_zero_iff (hK : HasNonposSectionalCurvature I X) (q : X)
    (ξ η : VisualBoundary I X) :
    visibilityAngle hK q ξ η = 0 ↔ ξ = η := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; exact visibilityAngle_self hK q ξ⟩
  have h1 := norm_visualRayDir hK q ξ
  have h2 := norm_visualRayDir hK q η
  rcases (InnerProductGeometry.angle_eq_zero_iff.mp h0).2 with ⟨c, hc, hce⟩
  have hc1 : c = 1 := by
    have hn := congrArg norm hce
    rw [norm_smul, Real.norm_of_nonneg hc.le, h1, h2, mul_one] at hn
    exact hn.symm
  rw [hc1, one_smul] at hce
  rw [← futureEndpoint_visualRayUnitTangent hK q ξ,
    ← futureEndpoint_visualRayUnitTangent hK q η]
  congr 1; apply Subtype.ext
  rw [visualRayUnitTangent_def, visualRayUnitTangent_def]
  exact TotalSpace.mk_inj.mpr hce.symm

/-- Finite-distance hinge angles along visual rays converge to the visibility angle. -/
theorem tendsto_hadamardAngle_visualRay (hK : HasNonposSectionalCurvature I X)
    (q p₁ p₂ : X) (ξ η : VisualBoundary I X) :
    Tendsto (fun T : ℝ ↦ hadamardAngle hK q (visualRay hK p₁ ξ T) (visualRay hK p₂ η T))
      atTop (𝓝 (visibilityAngle hK q ξ η)) := by
  have hlim : Tendsto (fun T : ℝ ↦
      Real.arccos (⟪hadamardDir hK q (visualRay hK p₁ ξ T),
        hadamardDir hK q (visualRay hK p₂ η T)⟫_ℝ))
      atTop (𝓝 (Real.arccos ⟪visualRayDir hK q ξ, visualRayDir hK q η⟫_ℝ)) :=
    (Real.continuous_arccos.tendsto _).comp
      ((tendsto_hadamardDir_visualRay hK p₁ q ξ).inner (tendsto_hadamardDir_visualRay hK p₂ q η))
  have hval : Real.arccos ⟪visualRayDir hK q ξ, visualRayDir hK q η⟫_ℝ =
      visibilityAngle hK q ξ η := by
    rw [visibilityAngle_def, InnerProductGeometry.angle,
      norm_visualRayDir hK q ξ, norm_visualRayDir hK q η, mul_one, div_one]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (max (dist q p₁) (dist q p₂))] with T hT
  have hne : ∀ (p' : X) (ζ : VisualBoundary I X), dist q p' < T → visualRay hK p' ζ T ≠ q :=
    fun p' ζ hlt heq ↦ by
      have h0 := dist_visualRay_eq hK p' ζ (dist_nonneg.trans hlt.le)
      rw [heq, dist_comm] at h0; linarith
  have hne1 := hne p₁ ξ ((le_max_left _ _).trans_lt hT)
  have hne2 := hne p₂ η ((le_max_right _ _).trans_lt hT)
  rw [hadamardAngle_eq_angle_hadamardDir hK hne1 hne2, InnerProductGeometry.angle,
    norm_hadamardDir hK hne1.symm, norm_hadamardDir hK hne2.symm, mul_one, div_one]

/-- Triangle inequality for the visibility angle. -/
theorem visibilityAngle_triangle (hK : HasNonposSectionalCurvature I X) (q : X)
    (ξ η ζ : VisualBoundary I X) :
    visibilityAngle hK q ξ ζ ≤ visibilityAngle hK q ξ η + visibilityAngle hK q η ζ :=
  InnerProductGeometry.angle_le_angle_add_angle _ _ _

/-- Joint continuity of the visibility angle `(q, ξ, η) ↦ ∠_q(ξ, η)`. -/
theorem continuous_visibilityAngle (hK : HasNonposSectionalCurvature I X) :
    Continuous (fun x : X × VisualBoundary I X × VisualBoundary I X ↦
      visibilityAngle hK x.1 x.2.1 x.2.2) := by
  let _ : IsContinuousRiemannianBundle E (fun x : X ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
      (V := fun x : X ↦ TangentSpace I x)
  have hu₁ : Continuous (fun x : X × VisualBoundary I X × VisualBoundary I X ↦
      (TotalSpace.mk' E x.1 (visualRayDir hK x.1 x.2.1) : TangentBundle I X)) :=
    (continuous_subtype_val.comp ((continuous_visualRayUnitTangent hK).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).congr fun x ↦ by
        dsimp only [Function.comp_apply]; rw [visualRayUnitTangent_def]
  have hu₂ : Continuous (fun x : X × VisualBoundary I X × VisualBoundary I X ↦
      (TotalSpace.mk' E x.1 (visualRayDir hK x.1 x.2.2) : TangentBundle I X)) :=
    (continuous_subtype_val.comp ((continuous_visualRayUnitTangent hK).comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).congr fun x ↦ by
        dsimp only [Function.comp_apply]; rw [visualRayUnitTangent_def]
  exact (Real.continuous_arccos.comp (hu₁.inner_bundle hu₂)).congr fun x ↦ by
    dsimp only [Function.comp_apply]
    rw [visibilityAngle_def, InnerProductGeometry.angle,
      norm_visualRayDir hK x.1 x.2.1, norm_visualRayDir hK x.1 x.2.2, mul_one, div_one]

/-- Invariance of the visibility angle under smooth Riemannian isometries. -/
theorem visibilityAngle_map
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
    {Y : Type*} [MetricSpace Y] [ChartedSpace H' Y] [SimplyConnectedSpace Y] [IsManifold J ∞ Y]
    [RiemannianBundle (fun y : Y ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : Y ↦ TangentSpace J y)]
    [IsRiemannianManifold J Y] [CompleteSpace Y]
    (Φ : RiemannianIsometry I J X Y)
    (hKX : HasNonposSectionalCurvature I X) (hKY : HasNonposSectionalCurvature J Y)
    (q : X) (ξ η : VisualBoundary I X) :
    visibilityAngle hKY (Φ q) (RiemannianIsometry.visualBoundaryHomeomorph Φ ξ)
      (RiemannianIsometry.visualBoundaryHomeomorph Φ η) = visibilityAngle hKX q ξ η := by
  have h1 := (tendsto_hadamardAngle_visualRay hKY (Φ q) (Φ q) (Φ q)
    (RiemannianIsometry.visualBoundaryHomeomorph Φ ξ)
    (RiemannianIsometry.visualBoundaryHomeomorph Φ η)).congr fun T ↦ by
    rw [visualRay_map Φ hKX hKY q ξ T, visualRay_map Φ hKX hKY q η T,
      hadamardAngle_map Φ hKX hKY q (visualRay hKX q ξ T) (visualRay hKX q η T)]
  exact tendsto_nhds_unique h1 (tendsto_hadamardAngle_visualRay hKX q q q ξ η)

private theorem tendsto_tanh_atTop :
    Tendsto (fun u : ℝ ↦ Real.sinh u / Real.cosh u) atTop (𝓝 1) := by
  have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-2 * u)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun u : ℝ ↦ -(2 * u)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((tendsto_const_mul_atTop_of_pos (two_pos : (0 : ℝ) < 2)).mpr
        tendsto_id)
    exact (Real.tendsto_exp_atBot.comp h2).congr fun u ↦ by
      dsimp only [Function.comp_apply]; congr 1; ring
  have hq : Tendsto (fun u : ℝ ↦ (1 - Real.exp (-2 * u)) / (1 + Real.exp (-2 * u)))
      atTop (𝓝 ((1 - 0) / (1 + 0))) :=
    (tendsto_const_nhds.sub hexp).div (tendsto_const_nhds.add hexp) (by norm_num)
  rw [sub_zero, add_zero, div_one] at hq
  refine hq.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u _
  rw [Real.sinh_eq, Real.cosh_eq, div_div_div_cancel_right₀ two_ne_zero]
  have hpos : Real.exp u + Real.exp (-u) ≠ 0 := by positivity
  have h1add : 1 + Real.exp (-2 * u) ≠ 0 := by positivity
  rw [div_eq_div_iff h1add hpos]
  have hmul : Real.exp (-2 * u) * Real.exp u = Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [show Real.exp (-u) = Real.exp (-2 * u) * Real.exp u from hmul.symm]; ring

private theorem abs_hessian_dist_le (hK : HasNonposSectionalCurvature I X)
    {x z : X} (hnez : z ≠ x) {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ V : TangentSpace I z, hessian I (dist x) z V V ≤ M * ‖V‖ ^ 2)
    (V W : TangentSpace I z) :
    |hessian I (dist x) z V W| ≤ M * ‖V‖ * ‖W‖ := by
  let _ : IsManifold I 2 X := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : X ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hf2 : ContMDiffAt I 𝓘(ℝ) 2 (dist x) z :=
    (contMDiffAt_dist_hadamard hK hnez).of_le (by simp)
  have hpsd : ∀ U : TangentSpace I z, 0 ≤ hessian I (dist x) z U U := fun U ↦ by
    have h1 := abs_real_inner_le_norm U (mgradient I (dist x) z)
    rw [norm_mgradient_dist_hadamard hK hnez, mul_one] at h1
    have hcs : ⟪U, mgradient I (dist x) z⟫_ℝ ^ 2 ≤ ‖U‖ ^ 2 := by
      have := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg U)).mpr h1; rwa [sq_abs] at this
    exact (mul_nonneg (inv_nonneg.mpr dist_nonneg) (sub_nonneg.mpr hcs)).trans
      (hessian_dist_ge_inv_dist hK hnez U)
  have hsymm : hessian I (dist x) z W V = hessian I (dist x) z V W := hessian_symm z hf2 W V
  have hquad : ∀ a : ℝ, 0 ≤ hessian I (dist x) z V V +
      2 * a * hessian I (dist x) z V W + a ^ 2 * hessian I (dist x) z W W := fun a ↦ by
    have h := hpsd (V + a • W)
    rw [hessian_add_left, hessian_add_right, hessian_add_right,
      hessian_smul_left, hessian_smul_right, hessian_smul_right, hessian_smul_left, hsymm] at h
    linarith
  have hcs_sq : hessian I (dist x) z V W ^ 2 ≤
      hessian I (dist x) z V V * hessian I (dist x) z W W := by
    by_cases hW : hessian I (dist x) z W W = 0
    · have h0 : hessian I (dist x) z V W = 0 := by
        by_contra hne
        have h := hquad (-(hessian I (dist x) z V V + 1) / (2 * hessian I (dist x) z V W))
        rw [hW, mul_zero, add_zero] at h
        have hm : 2 * (-(hessian I (dist x) z V V + 1) / (2 * hessian I (dist x) z V W)) *
            hessian I (dist x) z V W = -(hessian I (dist x) z V V + 1) := by field_simp [hne]
        linarith
      rw [h0, zero_pow two_ne_zero, hW, mul_zero]
    · have hWp : 0 < hessian I (dist x) z W W := lt_of_le_of_ne (hpsd W) (Ne.symm hW)
      have hm := mul_nonneg hWp.le (hquad (-hessian I (dist x) z V W / hessian I (dist x) z W W))
      have hid : hessian I (dist x) z W W * (hessian I (dist x) z V V +
          2 * (-hessian I (dist x) z V W / hessian I (dist x) z W W) * hessian I (dist x) z V W +
          (-hessian I (dist x) z V W / hessian I (dist x) z W W) ^ 2 *
            hessian I (dist x) z W W) =
          hessian I (dist x) z V V * hessian I (dist x) z W W - hessian I (dist x) z V W ^ 2 := by
        field_simp [hWp.ne']; ring
      linarith
  have hprod : hessian I (dist x) z V V * hessian I (dist x) z W W ≤ (M * ‖V‖ * ‖W‖) ^ 2 :=
    (mul_le_mul (hle V) (hle W) (hpsd W) (mul_nonneg hM (sq_nonneg _))).trans_eq (by ring)
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
  exact hcs_sq.trans hprod

private theorem abs_visibilityAngle_sub_le_pos (hK : HasNonposSectionalCurvature I X)
    {κ : ℝ} (hK₂ : HasSectionalCurvatureGe I X (-(κ ^ 2))) (hκ : 0 < κ)
    (p q : X) (ξ η : VisualBoundary I X) :
    |visibilityAngle hK q ξ η - visibilityAngle hK p ξ η| ≤ 2 * κ * dist p q := by
  by_cases hpq : p = q
  · subst hpq; simp
  let _ : IsManifold I 2 X := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) X := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 1 X := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : X ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  set L : ℝ := dist p q; have hL : 0 < L := dist_pos.mpr hpq
  set u : TangentSpace I p := hadamardDir hK p q; have hu : ‖u‖ = 1 := norm_hadamardDir hK hpq
  set γ : ℝ → X := maximalGeodesic I X p u
  have hvel_norm : ∀ t : ℝ, ‖curveVelocity I γ t‖ = 1 := fun t ↦ by
    rw [norm_curveVelocity_maximalGeodesic, hu]
  have hstep : ∀ T : ℝ, L + 1 < T →
      |hadamardAngle hK q (visualRay hK p ξ T) (visualRay hK p η T) -
        hadamardAngle hK p (visualRay hK p ξ T) (visualRay hK p η T)| ≤
      2 * (κ * (Real.cosh (κ * (T - L)) / Real.sinh (κ * (T - L)))) * L := by
    intro T hT
    set x₁ := visualRay hK p ξ T; set x₂ := visualRay hK p η T
    set M : ℝ := κ * (Real.cosh (κ * (T - L)) / Real.sinh (κ * (T - L)))
    have hTL : 0 < T - L := by linarith
    have hshTL : 0 < Real.sinh (κ * (T - L)) := Real.sinh_pos_iff.mpr (mul_pos hκ hTL)
    have hM_nn : 0 ≤ M := by positivity
    have hdist_ge : ∀ t ∈ Icc (0 : ℝ) L, T - L ≤ dist x₁ (γ t) ∧ T - L ≤ dist x₂ (γ t) := by
      intro t ht
      have hdpγ : dist p (γ t) = t := by
        have := isIsometricLine_maximalGeodesic_of_unit hK hu 0 t
        rwa [maximalGeodesic_zero, zero_sub, abs_neg, abs_of_nonneg ht.1] at this
      have h1 := dist_triangle p (γ t) x₁; have h2 := dist_triangle p (γ t) x₂
      rw [hdpγ, dist_visualRay_eq hK p ξ (by linarith), dist_comm (γ t) x₁] at h1
      rw [hdpγ, dist_visualRay_eq hK p η (by linarith), dist_comm (γ t) x₂] at h2
      exact ⟨by linarith [ht.2], by linarith [ht.2]⟩
    have hne1 : ∀ t ∈ Icc (0 : ℝ) L, γ t ≠ x₁ := fun t ht h ↦ by
      have h1 := (hdist_ge t ht).1; rw [h, dist_self] at h1; linarith
    have hne2 : ∀ t ∈ Icc (0 : ℝ) L, γ t ≠ x₂ := fun t ht h ↦ by
      have h2 := (hdist_ge t ht).2; rw [h, dist_self] at h2; linarith
    have hhess_le : ∀ (x : X) {t : ℝ}, T - L ≤ dist x (γ t) →
        ∀ V : TangentSpace I (γ t), hessian I (dist x) (γ t) V V ≤ M * ‖V‖ ^ 2 := by
      intro x t hdt V
      have hne : γ t ≠ x := fun heq ↦ by rw [heq, dist_self] at hdt; linarith
      have hcoth : Real.cosh (κ * dist x (γ t)) / Real.sinh (κ * dist x (γ t)) ≤
          Real.cosh (κ * (T - L)) / Real.sinh (κ * (T - L)) := by
        have hsh2 : 0 < Real.sinh (κ * dist x (γ t)) :=
          Real.sinh_pos_iff.mpr (mul_pos hκ (hTL.trans_le hdt))
        rw [div_le_div_iff₀ hsh2 hshTL]
        have hsub := Real.sinh_sub (κ * dist x (γ t)) (κ * (T - L))
        have hnn : 0 ≤ Real.sinh (κ * dist x (γ t) - κ * (T - L)) :=
          Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hdt hκ.le))
        linarith
      have h3 : 0 ≤ ‖V‖ ^ 2 - ⟪V, mgradient I (dist x) (γ t)⟫_ℝ ^ 2 := by
        have hc := abs_real_inner_le_norm V (mgradient I (dist x) (γ t))
        rw [norm_mgradient_dist_hadamard hK hne, mul_one] at hc
        have := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg V)).mpr hc; rw [sq_abs] at this; linarith
      calc hessian I (dist x) (γ t) V V
          ≤ κ * (Real.cosh (κ * dist x (γ t)) / Real.sinh (κ * dist x (γ t))) *
              (‖V‖ ^ 2 - ⟪V, mgradient I (dist x) (γ t)⟫_ℝ ^ 2) :=
            hessian_dist_le_coth_of_hasSectionalCurvatureGe hK hK₂ hκ hne V
        _ ≤ M * (‖V‖ ^ 2 - ⟪V, mgradient I (dist x) (γ t)⟫_ℝ ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoth hκ.le) h3
        _ ≤ M * ‖V‖ ^ 2 := mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hM_nn
    set σ₁ := mgradient I (dist x₁); set σ₂ := mgradient I (dist x₂)
    set g : ℝ → ℝ := fun t ↦ ⟪σ₁ (γ t), σ₂ (γ t)⟫_ℝ
    have hg_bd : ∀ t ∈ Icc (0 : ℝ) L, |g t| ≤ 1 := fun t ht ↦ by
      calc |g t| ≤ ‖σ₁ (γ t)‖ * ‖σ₂ (γ t)‖ := abs_real_inner_le_norm _ _
        _ = 1 := by
            rw [norm_mgradient_dist_hadamard hK (hne1 t ht),
              norm_mgradient_dist_hadamard hK (hne2 t ht), mul_one]
    have hg_deriv : ∀ t ∈ Icc (0 : ℝ) L, ∃ g' : ℝ,
        HasDerivAt g g' t ∧ |g'| ≤ 2 * M * Real.sqrt (1 - g t ^ 2) := by
      intro t ht
      have hf1 : ContMDiffAt I 𝓘(ℝ) 2 (dist x₁) (γ t) :=
        (contMDiffAt_dist_hadamard hK (hne1 t ht)).of_le (by simp)
      have hf2 : ContMDiffAt I 𝓘(ℝ) 2 (dist x₂) (γ t) :=
        (contMDiffAt_dist_hadamard hK (hne2 t ht)).of_le (by simp)
      have hσ1 : ContMDiffAt I I.tangent 1 (fun y ↦ (⟨y, σ₁ y⟩ : TangentBundle I X)) (γ t) :=
        contMDiffAt_mgradient (n := 1)
          (by simpa only [show (1 : ℕ∞ω) + 1 = 2 by norm_num] using hf1)
      have hσ2 : ContMDiffAt I I.tangent 1 (fun y ↦ (⟨y, σ₂ y⟩ : TangentBundle I X)) (γ t) :=
        contMDiffAt_mgradient (n := 1)
          (by simpa only [show (1 : ℕ∞ω) + 1 = 2 by norm_num] using hf2)
      have hcd_f : ContMDiffAt I 𝓘(ℝ) 1 (fun y ↦ ⟪σ₁ y, σ₂ y⟫_ℝ) (γ t) :=
        ContMDiffAt.inner_bundle (IB := I) (F := E)
          (E := fun y : X ↦ TangentSpace I y) (b := id) hσ1 hσ2
      have hmd_f := hcd_f.mdifferentiableAt (by simp)
      have hd_raw : HasDerivAt g (mvfderiv I (fun y ↦ ⟪σ₁ y, σ₂ y⟫_ℝ) (γ t)
          (curveVelocity I γ t)) t := by
        have hd := hasDerivAt_comp_geodesic (I := I) (M := X)
          (f := fun y ↦ ⟪σ₁ y, σ₂ y⟫_ℝ) (q := p) (v := u) (t := t) hmd_f
        rwa [inner_mgradient] at hd
      let Xv : Π y : X, TangentSpace I y :=
        fun y ↦ by classical exact if hy : y = γ t then hy ▸ curveVelocity I γ t else 0
      have hmc := (isMetricCompatible_leviCivitaConnection (I := I) (M := X)).mvfderiv_inner_eq
        (x := γ t) Xv (hσ1.mdifferentiableAt (by simp)) (hσ2.mdifferentiableAt (by simp))
      have hXv : Xv (γ t) = curveVelocity I γ t := by simp [Xv]
      dsimp only at hmc; rw [hXv] at hmc
      have hg'_eq : mvfderiv I (fun y ↦ ⟪σ₁ y, σ₂ y⟫_ℝ) (γ t) (curveVelocity I γ t) =
          hessian I (dist x₁) (γ t) (curveVelocity I γ t) (σ₂ (γ t)) +
            hessian I (dist x₂) (γ t) (curveVelocity I γ t) (σ₁ (γ t)) := by
        rw [hmc, hessian_def, hessian_def, real_inner_comm (σ₁ (γ t))]
      refine ⟨_, hg'_eq ▸ hd_raw, ?_⟩
      have hterm : ∀ {x : X} (hne : γ t ≠ x) (hf : ContMDiffAt I 𝓘(ℝ) 2 (dist x) (γ t))
          (hdt : T - L ≤ dist x (γ t)) (a : TangentSpace I (γ t)) (ha : ‖a‖ = 1)
          (hga : ⟪mgradient I (dist x) (γ t), a⟫_ℝ = g t),
          |hessian I (dist x) (γ t) (curveVelocity I γ t) a| ≤ M * Real.sqrt (1 - g t ^ 2) := by
        intro x hne hf hdt a ha hga
        set w := a - g t • mgradient I (dist x) (γ t)
        have hw_n : ‖w‖ = Real.sqrt (1 - g t ^ 2) := by
          rw [← Real.sqrt_sq (norm_nonneg w)]; congr 1
          rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, ha,
            norm_mgradient_dist_hadamard hK hne, mul_one, real_inner_smul_right,
            real_inner_comm (y := a), hga, sq_abs]; ring
        have hdecomp : a = w + g t • mgradient I (dist x) (γ t) := by simp [w]
        rw [hdecomp, hessian_add_right, hessian_smul_right,
          hessian_symm (γ t) hf (curveVelocity I γ t) (mgradient I (dist x) (γ t)),
          hessian_dist_mgradient_hadamard hK hne, mul_zero, add_zero]
        have := abs_hessian_dist_le hK hne hM_nn (hhess_le x hdt) (curveVelocity I γ t) w
        rwa [hvel_norm t, mul_one, hw_n] at this
      have hh1 := hterm (hne1 t ht) hf1 (hdist_ge t ht).1 (σ₂ (γ t))
        (norm_mgradient_dist_hadamard hK (hne2 t ht)) rfl
      have hh2 := hterm (hne2 t ht) hf2 (hdist_ge t ht).2 (σ₁ (γ t))
        (norm_mgradient_dist_hadamard hK (hne1 t ht)) (real_inner_comm _ _)
      calc |hessian I (dist x₁) (γ t) (curveVelocity I γ t) (σ₂ (γ t)) +
            hessian I (dist x₂) (γ t) (curveVelocity I γ t) (σ₁ (γ t))|
          ≤ |hessian I (dist x₁) (γ t) (curveVelocity I γ t) (σ₂ (γ t))| +
            |hessian I (dist x₂) (γ t) (curveVelocity I γ t) (σ₁ (γ t))| := abs_add_le _ _
        _ ≤ 2 * M * Real.sqrt (1 - g t ^ 2) := by linarith
    have heps : ∀ ε ∈ Ioo (0 : ℝ) 1,
        |Real.arccos ((1 - ε) * g L) - Real.arccos ((1 - ε) * g 0)| ≤ 2 * M * L := by
      intro ε hε
      set c : ℝ := 1 - ε
      have hc0 : 0 < c := by linarith [hε.2]
      have hc1 : c < 1 := by linarith [hε.1]
      have hderiv_arccos : ∀ t ∈ Icc (0 : ℝ) L, ∃ h' : ℝ,
          HasDerivWithinAt (fun r ↦ Real.arccos (c * g r)) h' (Icc 0 L) t ∧ ‖h'‖ ≤ 2 * M := by
        intro t ht
        obtain ⟨g', hg', hbd⟩ := hg_deriv t ht
        have hcg_abs : |c * g t| < 1 := by
          rw [abs_mul, abs_of_pos hc0]
          calc c * |g t| ≤ c * 1 := mul_le_mul_of_nonneg_left (hg_bd t ht) hc0.le
            _ < 1 := by linarith
        have hne1 : c * g t ≠ 1 := fun h ↦ by rw [h, abs_one] at hcg_abs; exact lt_irrefl _ hcg_abs
        have hne_neg1 : c * g t ≠ -1 := fun h ↦ by
          rw [h, abs_neg, abs_one] at hcg_abs; exact lt_irrefl _ hcg_abs
        have hcomp : HasDerivWithinAt (fun r ↦ Real.arccos (c * g r))
            (-(1 / Real.sqrt (1 - (c * g t) ^ 2)) * (c * g')) (Icc 0 L) t := by
          have ha := Real.hasDerivAt_arccos hne_neg1 hne1
          exact (ha.comp t (hg'.const_mul c)).hasDerivWithinAt
        refine ⟨-(1 / Real.sqrt (1 - (c * g t) ^ 2)) * (c * g'), hcomp, ?_⟩
        have hdenom_pos : 0 < Real.sqrt (1 - (c * g t) ^ 2) := Real.sqrt_pos.mpr <| by
          have : (c * g t) ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (c * g t)]
          linarith
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_one, abs_mul, abs_of_pos hc0,
          abs_of_pos hdenom_pos, one_div, inv_mul_le_iff₀ hdenom_pos]
        have hsq_le : 1 - g t ^ 2 ≤ 1 - (c * g t) ^ 2 := by
          have : c ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg (g t)]
        calc c * |g'| ≤ 1 * (2 * M * Real.sqrt (1 - g t ^ 2)) :=
              mul_le_mul hc1.le hbd (abs_nonneg _) zero_le_one
          _ ≤ Real.sqrt (1 - (c * g t) ^ 2) * (2 * M) := by
              rw [one_mul, mul_comm (Real.sqrt _)]
              exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq_le) (by positivity)
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r ↦ Real.arccos (c * g r))
        (f' := fun r ↦ if hr : r ∈ Icc (0 : ℝ) L then (hderiv_arccos r hr).choose else 0)
        (fun t ht ↦ by simp only [ht, ↓reduceDIte]; exact (hderiv_arccos t ht).choose_spec.1)
        (fun t ht ↦ by simp only [ht, ↓reduceDIte]; exact (hderiv_arccos t ht).choose_spec.2)
        (convex_Icc 0 L) ⟨le_rfl, hL.le⟩ ⟨hL.le, le_rfl⟩
      rwa [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos hL] at hmvt
    have hlim_eps : Tendsto (fun ε : ℝ ↦
        |Real.arccos ((1 - ε) * g L) - Real.arccos ((1 - ε) * g 0)|)
        (𝓝[>] 0) (𝓝 |Real.arccos (g L) - Real.arccos (g 0)|) := by
      have hlin : ∀ a : ℝ, Tendsto (fun ε : ℝ ↦ (1 - ε) * a) (𝓝[>] 0) (𝓝 a) := fun a ↦ by
        have h0 : Tendsto (fun ε : ℝ ↦ (1 - ε) * a) (𝓝 0) (𝓝 ((1 - 0) * a)) :=
          ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_id).mul_const a
        rw [sub_zero, one_mul] at h0; exact h0.mono_left nhdsWithin_le_nhds
      exact (((Real.continuous_arccos.tendsto _).comp (hlin (g L))).sub
        ((Real.continuous_arccos.tendsto _).comp (hlin (g 0)))).abs
    have harccos_le : |Real.arccos (g L) - Real.arccos (g 0)| ≤ 2 * M * L :=
      le_of_tendsto hlim_eps (Filter.mem_of_superset (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))
        heps)
    have hg_eq : ∀ t ∈ Icc (0 : ℝ) L, Real.arccos (g t) = hadamardAngle hK (γ t) x₁ x₂ := by
      intro t ht
      have hgt : g t = Real.cos (hadamardAngle hK (γ t) x₁ x₂) := by
        rw [cos_hadamardAngle hK (hne1 t ht).symm (hne2 t ht).symm]
        dsimp only [g, σ₁, σ₂]
        rw [mgradient_dist_eq_neg_hadamardDir hK (hne1 t ht),
          mgradient_dist_eq_neg_hadamardDir hK (hne2 t ht),
          inner_neg_left, inner_neg_right, neg_neg]
      rw [hgt, Real.arccos_cos (hadamardAngle_nonneg hK _ _ _) (hadamardAngle_le_pi hK _ _ _)]
    rw [hg_eq L ⟨hL.le, le_rfl⟩, hg_eq 0 ⟨le_rfl, hL.le⟩] at harccos_le
    dsimp only [γ, u, L] at harccos_le
    rwa [maximalGeodesic_hadamardDir_dist hK p q, maximalGeodesic_zero] at harccos_le
  have hlim_l := ((tendsto_hadamardAngle_visualRay hK q p p ξ η).sub
    (tendsto_hadamardAngle_visualRay hK p p p ξ η)).abs
  have hcoth_lim : Tendsto (fun u : ℝ ↦ Real.cosh u / Real.sinh u) atTop (𝓝 1) := by
    have hinv := tendsto_tanh_atTop.inv₀ one_ne_zero
    rw [inv_one] at hinv; exact hinv.congr fun u ↦ inv_div _ _
  have hlim_r : Tendsto (fun T : ℝ ↦
      2 * (κ * (Real.cosh (κ * (T - L)) / Real.sinh (κ * (T - L)))) * L)
      atTop (𝓝 (2 * κ * L)) := by
    have harg : Tendsto (fun T : ℝ ↦ κ * (T - L)) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hκ).mpr
        ((tendsto_id.atTop_add (tendsto_const_nhds (x := -L))).congr fun T ↦ by
          dsimp only [id_eq]; ring)
    simpa [mul_one] using (((hcoth_lim.comp harg).const_mul κ).const_mul 2).mul_const L
  exact le_of_tendsto_of_tendsto hlim_l hlim_r ((eventually_gt_atTop (L + 1)).mono hstep)

/-- **Sharp `2κ`-Lipschitz regularity of the visibility angle.** On a Hadamard manifold with
sectional curvature bounded below by `-κ²` (`0 ≤ κ`), the visibility angle satisfies
`|∠_q(ξ, η) - ∠_p(ξ, η)| ≤ 2κ · d(p, q)` for all `p, q ∈ X` and `ξ, η ∈ ∂X`. -/
theorem abs_visibilityAngle_sub_le (hK : HasNonposSectionalCurvature I X)
    {κ : ℝ} (hK₂ : HasSectionalCurvatureGe I X (-(κ ^ 2))) (hκ : 0 ≤ κ)
    (p q : X) (ξ η : VisualBoundary I X) :
    |visibilityAngle hK q ξ η - visibilityAngle hK p ξ η| ≤ 2 * κ * dist p q := by
  rcases hκ.eq_or_lt with rfl | hκ_pos
  · by_contra hgt; push Not at hgt; rw [mul_zero, zero_mul] at hgt
    by_cases hpq : p = q
    · subst hpq; simp at hgt
    have hd : 0 < dist p q := dist_pos.mpr hpq
    set κ' : ℝ := |visibilityAngle hK q ξ η - visibilityAngle hK p ξ η| / (4 * dist p q)
    have hκ' : 0 < κ' := by positivity
    have hK₂' : HasSectionalCurvatureGe I X (-(κ' ^ 2)) :=
      (hasSectionalCurvatureGe_iff I X _).mpr fun x u v hli ↦
        (show -(κ' ^ 2) ≤ -(0 ^ 2 : ℝ) by nlinarith).trans
          ((hasSectionalCurvatureGe_iff I X _).mp hK₂ x u v hli)
    have hle := abs_visibilityAngle_sub_le_pos hK hK₂' hκ' p q ξ η
    have h2 : 2 * κ' * dist p q =
        |visibilityAngle hK q ξ η - visibilityAngle hK p ξ η| / 2 := by
      dsimp only [κ']; field_simp [hd.ne']; ring
    linarith
  · exact abs_visibilityAngle_sub_le_pos hK hK₂ hκ_pos p q ξ η

end VisibilityAngle

/-! ### 3. The Hopf Parametrization -/

section HopfMap

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [MetricSpace X] [ChartedSpace H X] [SimplyConnectedSpace X] [IsManifold I ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)]
  [IsRiemannianManifold I X] [CompleteSpace X]

/-- The **Hopf parametrization** `SX → ∂²X × ℝ` based at `p₀ ∈ X`, sending a unit tangent vector
`v` to `((v⁻, v⁺), b_{v⁻}(π(v), p₀))`. -/
def hopfMap (hK : HasNonposSectionalCurvature I X) (p₀ : X) (v : UnitTangentBundle I X) :
    VisualBoundaryDiagCompl I X × ℝ :=
  (endpointMap hK v, busemannNormalized hK (pastEndpoint I X v) v.1.proj p₀)

/-- Definitional formula for `hopfMap`. -/
theorem hopfMap_def (hK : HasNonposSectionalCurvature I X) (p₀ : X) (v : UnitTangentBundle I X) :
    hopfMap hK p₀ v =
      (endpointMap hK v, busemannNormalized hK (pastEndpoint I X v) v.1.proj p₀) := by
  rfl

/-- Continuity of the Hopf parametrization. -/
theorem continuous_hopfMap (hK : HasNonposSectionalCurvature I X) (p₀ : X) :
    Continuous (hopfMap hK p₀) :=
  (continuous_endpointMap hK).prodMk ((continuous_busemannNormalized hK).comp
    ((continuous_pastEndpoint I X).prodMk
      (((FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_subtype_val).prodMk
        continuous_const)))

/-- Equivariance of `hopfMap` under the unit geodesic flow. -/
@[simp]
theorem hopfMap_unitGeodesicFlow (hK : HasNonposSectionalCurvature I X) (p₀ : X)
    (t : ℝ) (v : UnitTangentBundle I X) :
    hopfMap hK p₀ (unitGeodesicFlow I X t v) =
      ((hopfMap hK p₀ v).1, (hopfMap hK p₀ v).2 + t) := by
  refine Prod.ext (endpointMap_unitGeodesicFlow hK t v) ?_
  simp only [hopfMap_def, pastEndpoint_unitGeodesicFlow]
  exact busemannNormalized_pastEndpoint_unitGeodesicFlow hK p₀ t v

/-- Under strictly negative upper sectional curvature `K ≤ -κ₁² < 0`, the Hopf parametrization
`hopfMap hK p₀ : SX → ∂²X × ℝ` is a bijection. -/
theorem bijective_hopfMap_of_hasSectionalCurvatureLe (hK : HasNonposSectionalCurvature I X)
    {κ₁ : ℝ} (hK₁ : HasSectionalCurvatureLe I X (-(κ₁ ^ 2))) (hκ₁ : 0 < κ₁) (p₀ : X) :
    Function.Bijective (hopfMap hK p₀) := by
  refine ⟨fun v w hvw ↦ ?_, fun ⟨x, t⟩ ↦ ?_⟩
  · obtain ⟨s, rfl⟩ := eq_unitGeodesicFlow_of_endpointMap_eq hK hK₁ hκ₁ (congrArg Prod.fst hvw)
    have h2 : (hopfMap hK p₀ v).2 = (hopfMap hK p₀ (unitGeodesicFlow I X s v)).2 :=
      congrArg Prod.snd hvw
    rw [hopfMap_unitGeodesicFlow] at h2
    rw [show s = 0 by linarith, unitGeodesicFlow_zero]
  · obtain ⟨v, hv⟩ := surjective_endpointMap_of_hasSectionalCurvatureLe hK hK₁ hκ₁ x
    refine ⟨unitGeodesicFlow I X (t - (hopfMap hK p₀ v).2) v, ?_⟩
    rw [hopfMap_unitGeodesicFlow]
    exact Prod.ext hv (by ring)

end HopfMap

/-! ### 4. Constant-Curvature Sharpness and Euclidean Witnesses -/

section SharpnessWitnesses

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [MetricSpace X] [ChartedSpace H X] [SimplyConnectedSpace X] [IsManifold I ∞ X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)]
  [IsRiemannianManifold I X] [CompleteSpace X]

private theorem visualRayDir_futureEndpoint_mk (hK : HasNonposSectionalCurvature I X)
    (p : X) {u : TangentSpace I p} (hu : ‖u‖ = 1) :
    visualRayDir hK p
      (futureEndpoint I X ⟨TotalSpace.mk' E p u, (mem_unitTangentSet_iff I X).mpr hu⟩) = u :=
  (visualRayDir_futureEndpoint_of_proj_eq hK (p := p)
    (v := ⟨TotalSpace.mk' E p u, (mem_unitTangentSet_iff I X).mpr hu⟩) rfl).trans
    (eq_of_heq (TauCeti.heq_tangentSpaceCast rfl u))

/-- On a Hadamard manifold of constant sectional curvature `-κ²` (`κ > 0`), for orthonormal
`u, w ∈ T_p X` and opposite ideal endpoints `ξ = (p, u)⁺`, `η = (p, -u)⁺`, the visibility angle
along `γ(t) = exp_p(t • w)` satisfies `∠_{γ(t)}(ξ, η) ≤ 2 * arcsin (1 / cosh (κ * t))`. -/
theorem visibilityAngle_le_two_arcsin_inv_cosh_of_constCurv
    {κ : ℝ} (hconst : (leviCivitaConnection I X).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (-(κ ^ 2)))
    (hκ : 0 < κ) (p : X) {u w : TangentSpace I p}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : ⟪u, w⟫_ℝ = 0) (t : ℝ) :
    let hK : HasNonposSectionalCurvature I X :=
      hasSectionalCurvatureLe_neg_sq_imp_nonpos
        (hasSectionalCurvatureLe_of_hasConstantSectionalCurvature hconst)
    let ξ : VisualBoundary I X :=
      futureEndpoint I X ⟨TotalSpace.mk' E p u, (mem_unitTangentSet_iff I X).mpr hu⟩
    let η : VisualBoundary I X :=
      futureEndpoint I X ⟨TotalSpace.mk' E p (-u),
        (mem_unitTangentSet_iff I X).mpr (by rwa [norm_neg])⟩
    visibilityAngle hK (maximalGeodesic I X p w t) ξ η ≤
      2 * Real.arcsin (1 / Real.cosh (κ * t)) := by
  intro hK ξ η
  have hK₁ : HasSectionalCurvatureLe I X (-(κ ^ 2)) :=
    hasSectionalCurvatureLe_of_hasConstantSectionalCurvature hconst
  have hpos : ∀ {w' : TangentSpace I p} (hw' : ‖w'‖ = 1) (huw' : ⟪u, w'⟫_ℝ = 0)
      {s : ℝ} (hs : 0 < s),
      visibilityAngle hK (maximalGeodesic I X p w' s) ξ η ≤
        2 * Real.arcsin (1 / Real.cosh (κ * s)) := by
    intro w' hw' huw' s hs
    set q := maximalGeodesic I X p w' s
    have hdpq : dist p q = s := by
      have := isIsometricLine_maximalGeodesic_of_unit hK hw' 0 s
      rwa [maximalGeodesic_zero, zero_sub, abs_neg, abs_of_pos hs] at this
    have hpq : p ≠ q := fun h ↦ by rw [h, dist_self] at hdpq; linarith
    have hhalf : ∀ {u' : TangentSpace I p} (hu' : ‖u'‖ = 1) (huw'' : ⟪u', w'⟫_ℝ = 0),
        let ζ : VisualBoundary I X :=
          futureEndpoint I X ⟨TotalSpace.mk' E p u', (mem_unitTangentSet_iff I X).mpr hu'⟩
        InnerProductGeometry.angle (visualRayDir hK q ζ) (hadamardDir hK q p) ≤
          Real.arcsin (1 / Real.cosh (κ * s)) := by
      intro u' hu' huw'' ζ
      have hdir_ζ : visualRayDir hK p ζ = u' := visualRayDir_futureEndpoint_mk hK p hu'
      have hlim_ang : Tendsto (fun T : ℝ ↦ hadamardAngle hK q (visualRay hK p ζ T) p) atTop
          (𝓝 (InnerProductGeometry.angle (visualRayDir hK q ζ) (hadamardDir hK q p))) := by
        have hlim := (Real.continuous_arccos.tendsto _).comp
          ((tendsto_hadamardDir_visualRay hK p q ζ).inner
            (tendsto_const_nhds (x := hadamardDir hK q p)))
        have hval : Real.arccos ⟪visualRayDir hK q ζ, hadamardDir hK q p⟫_ℝ =
            InnerProductGeometry.angle (visualRayDir hK q ζ) (hadamardDir hK q p) := by
          rw [InnerProductGeometry.angle, norm_visualRayDir hK q ζ,
            norm_hadamardDir hK hpq.symm, mul_one, div_one]
        rw [hval] at hlim
        refine hlim.congr' ?_
        filter_upwards [eventually_gt_atTop s] with T hT
        have hne : visualRay hK p ζ T ≠ q := fun heq ↦ by
          have h0 := dist_visualRay_eq hK p ζ (hs.le.trans hT.le); rw [heq, hdpq] at h0; linarith
        dsimp only [Function.comp_apply]
        rw [hadamardAngle_eq_angle_hadamardDir hK hne hpq, InnerProductGeometry.angle,
          norm_hadamardDir hK hne.symm, norm_hadamardDir hK hpq.symm, mul_one, div_one]
      have hlim_sin : Tendsto (fun T : ℝ ↦ Real.sinh (κ * T) /
            Real.sqrt ((Real.cosh (κ * T) * Real.cosh (κ * s)) ^ 2 - 1))
          atTop (𝓝 (1 / Real.cosh (κ * s))) := by
        have htanh := tendsto_tanh_atTop.comp ((tendsto_const_mul_atTop_of_pos hκ).mpr tendsto_id)
        have hch_atTop : Tendsto (fun T : ℝ ↦ Real.cosh (κ * T)) atTop atTop :=
          tendsto_atTop_mono (fun T ↦ by
              dsimp only [Function.comp_apply, id_eq]
              rw [Real.cosh_eq]; linarith [Real.exp_pos (-(κ * T))])
            ((Real.tendsto_exp_atTop.comp
              ((tendsto_const_mul_atTop_of_pos hκ).mpr tendsto_id)).atTop_div_const zero_lt_two)
        have hsqrt : Tendsto (fun T : ℝ ↦
            Real.sqrt (Real.cosh (κ * s) ^ 2 - 1 / Real.cosh (κ * T) ^ 2))
            atTop (𝓝 (Real.cosh (κ * s))) := by
          have hch_sq : Tendsto (fun T : ℝ ↦ Real.cosh (κ * T) ^ 2) atTop atTop :=
            (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hch_atTop
          have h := (Real.continuous_sqrt.tendsto (Real.cosh (κ * s) ^ 2 - 0)).comp
            ((tendsto_const_nhds (x := Real.cosh (κ * s) ^ 2)).sub
              ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hch_sq))
          rwa [sub_zero, Real.sqrt_sq (Real.cosh_pos _).le] at h
        refine (htanh.div hsqrt (Real.cosh_pos _).ne').congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _
        have hcT : 0 < Real.cosh (κ * T) := Real.cosh_pos _
        dsimp only [Function.comp_apply, Pi.div_apply, id_eq]; rw [div_div]; congr 1
        nth_rw 1 [← Real.sqrt_sq hcT.le]
        rw [← Real.sqrt_mul (sq_nonneg _)]; congr 1; field_simp [hcT.ne']
      refine le_of_tendsto_of_tendsto hlim_ang ((Real.continuous_arcsin.tendsto _).comp hlim_sin) ?_
      filter_upwards [eventually_gt_atTop s] with T hT
      have hT0 : 0 < T := hs.trans hT
      set cT := visualRay hK p ζ T
      have hdcT : dist p cT = T := dist_visualRay_eq hK p ζ hT0.le
      have hcTp : cT ≠ p := fun h ↦ by rw [h, dist_self] at hdcT; linarith
      have hqcT : q ≠ cT := fun h ↦ by rw [← h, hdpq] at hdcT; linarith
      have hright : hadamardAngle hK p q cT = Real.pi / 2 := by
        rw [hadamardAngle_def, show q = riemannianExp I X p (s • w') from
            (riemannianExp_smul p w' s).symm,
          show cT = riemannianExp I X p (T • u') by
            rw [show cT = visualRay hK p ζ T from rfl, visualRay_def, hdir_ζ, ← riemannianExp_smul],
          hadamardLog_riemannianExp, hadamardLog_riemannianExp,
          ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
          real_inner_smul_left, real_inner_smul_right, real_inner_comm, huw'', mul_zero, mul_zero]
      have hsin_le := sin_hadamardAngle_le_sinh_div_sinh hK₁ hκ hqcT hcTp hpq hright
      have hcosh_ge := cosh_mul_dist_ge_of_hasSectionalCurvatureLe hK₁ hκ q cT p
      dsimp only at hcosh_ge
      rw [hright, Real.cos_pi_div_two, mul_zero, sub_zero, dist_comm cT p, hdcT,
        dist_comm q p, hdpq] at hcosh_ge
      have hsh_ge : Real.sqrt ((Real.cosh (κ * T) * Real.cosh (κ * s)) ^ 2 - 1) ≤
          Real.sinh (κ * dist q cT) := by
        rw [← Real.sqrt_sq (Real.sinh_nonneg_iff.mpr (mul_nonneg hκ.le dist_nonneg))]
        refine Real.sqrt_le_sqrt ?_
        have hcs := Real.cosh_sq_sub_sinh_sq (κ * dist q cT)
        nlinarith [(sq_le_sq₀ (by positivity) (Real.cosh_pos _).le).mpr hcosh_ge]
      have hsqrt_pos : 0 < Real.sqrt ((Real.cosh (κ * T) * Real.cosh (κ * s)) ^ 2 - 1) := by
        refine Real.sqrt_pos.mpr ?_
        have h1 : 1 < Real.cosh (κ * T) := Real.one_lt_cosh.mpr (mul_pos hκ hT0).ne'
        have h2 : 1 < Real.cosh (κ * s) := Real.one_lt_cosh.mpr (mul_pos hκ hs).ne'
        have hmul : 1 < Real.cosh (κ * T) * Real.cosh (κ * s) := one_lt_mul_of_lt_of_le h1 h2.le
        nlinarith
      have hsin_le' : Real.sin (hadamardAngle hK q cT p) ≤
          Real.sinh (κ * T) / Real.sqrt ((Real.cosh (κ * T) * Real.cosh (κ * s)) ^ 2 - 1) := by
        rw [dist_comm cT p, hdcT] at hsin_le
        exact hsin_le.trans (div_le_div_of_nonneg_left
          (Real.sinh_nonneg_iff.mpr (mul_nonneg hκ.le hT0.le)) hsqrt_pos hsh_ge)
      have hang_le : hadamardAngle hK q cT p ≤ Real.pi / 2 := by
        linarith [hadamardAngle_sum_le_pi hK hqcT hcTp hpq, hadamardAngle_nonneg hK cT p q, hright]
      rw [← Real.arcsin_sin (by linarith [hadamardAngle_nonneg hK q cT p, Real.pi_pos]) hang_le]
      exact Real.arcsin_le_arcsin hsin_le'
    have h1 := hhalf hu huw'
    have h2 := hhalf (u' := -u) (by rwa [norm_neg]) (by rw [inner_neg_left, huw', neg_zero])
    dsimp only at h1 h2
    have htri := InnerProductGeometry.angle_le_angle_add_angle
      (visualRayDir hK q ξ) (hadamardDir hK q p) (visualRayDir hK q η)
    rw [InnerProductGeometry.angle_comm (hadamardDir hK q p)] at htri
    rw [visibilityAngle_def]
    linarith
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [show maximalGeodesic I X p w t = maximalGeodesic I X p (-w) (-t) by
        rw [maximalGeodesic_neg]; simp,
      show Real.cosh (κ * t) = Real.cosh (κ * (-t)) by rw [mul_neg, Real.cosh_neg]]
    exact hpos (by rwa [norm_neg]) (by rw [inner_neg_right, huw, neg_zero]) (neg_pos.mpr ht)
  · rw [mul_zero, Real.cosh_zero, div_one, Real.arcsin_one]
    linarith [visibilityAngle_le_pi hK (maximalGeodesic I X p w 0) ξ η]
  · exact hpos hw huw ht

private theorem two_mul_tanh_le_pi_sub_two_arcsin {x : ℝ} (hx : 0 ≤ x) :
    2 * (Real.sinh x / Real.cosh x) ≤ Real.pi - 2 * Real.arcsin (1 / Real.cosh x) := by
  have h1 : Real.pi - 2 * Real.arcsin (1 / Real.cosh x) = 2 * Real.arccos (1 / Real.cosh x) := by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]; ring
  rw [h1]
  have hsin : Real.sin (Real.arccos (1 / Real.cosh x)) = Real.sinh x / Real.cosh x := by
    rw [Real.sin_arccos]
    have hch : 0 < Real.cosh x := Real.cosh_pos x
    rw [← Real.sqrt_sq (div_nonneg (Real.sinh_nonneg_iff.mpr hx) hch.le)]
    congr 1; have hcs := Real.cosh_sq_sub_sinh_sq x; field_simp [hch.ne']; linarith
  linarith [Real.sin_le (Real.arccos_nonneg (1 / Real.cosh x))]

private theorem tendsto_two_tanh_div_right (κ : ℝ) :
    Tendsto (fun t : ℝ ↦ 2 * (Real.sinh (κ * t) / Real.cosh (κ * t)) / t)
      (𝓝[>] 0) (𝓝 (2 * κ)) := by
  have hsh : HasDerivAt (fun t : ℝ ↦ Real.sinh (κ * t)) (Real.cosh (κ * 0) * κ) 0 :=
    (Real.hasDerivAt_sinh _).comp 0 ((hasDerivAt_id 0).const_mul κ |>.congr_deriv (mul_one κ))
  have hch : HasDerivAt (fun t : ℝ ↦ Real.cosh (κ * t)) (Real.sinh (κ * 0) * κ) 0 :=
    (Real.hasDerivAt_cosh _).comp 0 ((hasDerivAt_id 0).const_mul κ |>.congr_deriv (mul_one κ))
  have hdiv : HasDerivAt (fun t : ℝ ↦ Real.sinh (κ * t) / Real.cosh (κ * t)) κ 0 := by
    have h := hsh.div hch (Real.cosh_pos _).ne'
    have hval : (Real.cosh (κ * 0) * κ * Real.cosh (κ * 0) -
        Real.sinh (κ * 0) * (Real.sinh (κ * 0) * κ)) / Real.cosh (κ * 0) ^ 2 = κ := by
      simp [mul_zero, Real.cosh_zero, Real.sinh_zero]
    rw [hval] at h
    exact h
  refine (hdiv.const_mul 2).tendsto_slope_zero_right.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp [mul_zero, Real.sinh_zero, div_eq_inv_mul, mul_comm]

private theorem exists_opposite_ray_bound_of_constCurv [Nonempty X]
    (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ}
    (hconst : (leviCivitaConnection I X).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (-(κ ^ 2)))
    (hκ : 0 < κ) :
    let hK : HasNonposSectionalCurvature I X :=
      hasSectionalCurvatureLe_neg_sq_imp_nonpos
        (hasSectionalCurvatureLe_of_hasConstantSectionalCurvature hconst)
    ∃ (p : X) (w : TangentSpace I p) (ξ η : VisualBoundary I X),
      ‖w‖ = 1 ∧ visibilityAngle hK p ξ η = Real.pi ∧
        ∀ t : ℝ, 0 ≤ t →
          visibilityAngle hK (maximalGeodesic I X p w t) ξ η ≤
            Real.pi - 2 * (Real.sinh (κ * t) / Real.cosh (κ * t)) := by
  intro hK
  let p : X := Classical.arbitrary X
  have hdim_p : 2 ≤ Module.finrank ℝ (TangentSpace I p) := hdim
  let b := stdOrthonormalBasis ℝ (TangentSpace I p)
  let u : TangentSpace I p := b ⟨0, by omega⟩
  let w : TangentSpace I p := b ⟨1, by omega⟩
  have hu : ‖u‖ = 1 := b.orthonormal.1 _
  have hw : ‖w‖ = 1 := b.orthonormal.1 _
  have huw : ⟪u, w⟫_ℝ = 0 := b.orthonormal.2 (by intro h; simp at h)
  let ξ : VisualBoundary I X :=
    futureEndpoint I X ⟨TotalSpace.mk' E p u, (mem_unitTangentSet_iff I X).mpr hu⟩
  let η : VisualBoundary I X :=
    futureEndpoint I X ⟨TotalSpace.mk' E p (-u),
      (mem_unitTangentSet_iff I X).mpr (by rwa [norm_neg])⟩
  refine ⟨p, w, ξ, η, hw, ?_, fun t ht ↦ ?_⟩
  · rw [visibilityAngle_def, visualRayDir_futureEndpoint_mk hK p hu,
      visualRayDir_futureEndpoint_mk hK p (by rwa [norm_neg]),
      InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_self
        (fun h ↦ zero_ne_one (by rwa [h, norm_zero] at hu)), sub_zero]
  · linarith [visibilityAngle_le_two_arcsin_inv_cosh_of_constCurv hconst hκ p hu hw huw t,
      two_mul_tanh_le_pi_sub_two_arcsin (mul_nonneg hκ.le ht)]

/-- **Sharpness of the `2κ`-Lipschitz constant:** on any Hadamard manifold of dimension `≥ 2` with
constant sectional curvature `-κ²` (`κ > 0`), no constant `C < 2 * κ` is a Lipschitz constant for
`visibilityAngle`. -/
theorem not_lipschitz_lt_two_mul_kappa_visibilityAngle_of_constCurv [Nonempty X]
    (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ}
    (hconst : (leviCivitaConnection I X).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (-(κ ^ 2)))
    (hκ : 0 < κ) {C : ℝ} (hC : C < 2 * κ) :
    let hK : HasNonposSectionalCurvature I X :=
      hasSectionalCurvatureLe_neg_sq_imp_nonpos
        (hasSectionalCurvatureLe_of_hasConstantSectionalCurvature hconst)
    ∃ p q : X, ∃ ξ η : VisualBoundary I X,
      C * dist p q < |visibilityAngle hK q ξ η - visibilityAngle hK p ξ η| := by
  intro hK
  obtain ⟨p, w, ξ, η, hw, hang_p, hbd⟩ :=
    exists_opposite_ray_bound_of_constCurv hdim hconst hκ
  obtain ⟨t, htC, ht0⟩ :=
    (((tendsto_two_tanh_div_right κ).eventually (lt_mem_nhds hC)).and self_mem_nhdsWithin).exists
  refine ⟨p, maximalGeodesic I X p w t, ξ, η, ?_⟩
  have hd : dist p (maximalGeodesic I X p w t) = t := by
    have := isIsometricLine_maximalGeodesic_of_unit hK hw 0 t
    rwa [maximalGeodesic_zero, zero_sub, abs_neg, abs_of_pos ht0] at this
  have hCt : C * t < 2 * (Real.sinh (κ * t) / Real.cosh (κ * t)) := (lt_div_iff₀ ht0).mp htC
  rw [hd, hang_p, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (visibilityAngle_le_pi hK _ _ _))]
  linarith [hbd t ht0.le]

/-- **Non-differentiability of the visibility angle:** on any Hadamard manifold of dimension `≥ 2`
with constant sectional curvature `-κ²` (`κ > 0`), there exist `p ∈ X` and `ξ, η ∈ ∂X` such that
`q ↦ ∠_q(ξ, η)` is not manifold-differentiable at `p`. -/
theorem not_mdifferentiableAt_visibilityAngle_of_constCurv [Nonempty X]
    (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ}
    (hconst : (leviCivitaConnection I X).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (-(κ ^ 2)))
    (hκ : 0 < κ) :
    let hK : HasNonposSectionalCurvature I X :=
      hasSectionalCurvatureLe_neg_sq_imp_nonpos
        (hasSectionalCurvatureLe_of_hasConstantSectionalCurvature hconst)
    ∃ p : X, ∃ ξ η : VisualBoundary I X,
      ¬ MDifferentiableAt I 𝓘(ℝ, ℝ) (fun q ↦ visibilityAngle hK q ξ η) p := by
  intro hK
  obtain ⟨p, w, ξ, η, _, hang_p, hbd⟩ :=
    exists_opposite_ray_bound_of_constCurv hdim hconst hκ
  refine ⟨p, ξ, η, fun hmd ↦ ?_⟩
  set f : ℝ → ℝ := fun t ↦ visibilityAngle hK (maximalGeodesic I X p w t) ξ η
  have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I (maximalGeodesic I X p w) 0 :=
    (isGeodesicCurve_maximalGeodesic p w).contMDiff_infty.contMDiffAt.mdifferentiableAt (by simp)
  have hmd0 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun q ↦ visibilityAngle hK q ξ η)
      (maximalGeodesic I X p w 0) := by rwa [maximalGeodesic_zero]
  have hf_diff : DifferentiableAt ℝ f 0 :=
    mdifferentiableAt_iff_differentiableAt.mp (hmd0.comp (0 : ℝ) hγ_md)
  have hf0 : f 0 = Real.pi := by dsimp only [f]; rw [maximalGeodesic_zero, hang_p]
  have hmax : IsLocalMax f 0 :=
    Filter.Eventually.of_forall fun t ↦ hf0 ▸ visibilityAngle_le_pi hK _ _ _
  have hlim_l : Tendsto (fun t : ℝ ↦ (f t - Real.pi) / t) (𝓝[>] 0) (𝓝 0) := by
    refine (hmax.deriv_eq_zero ▸ hf_diff.hasDerivAt).tendsto_slope_zero_right.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [hf0, div_eq_inv_mul]
  have hle : (0 : ℝ) ≤ -(2 * κ) := by
    refine le_of_tendsto_of_tendsto hlim_l (tendsto_two_tanh_div_right κ).neg ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [← neg_div, div_le_div_iff_of_pos_right ht]
    linarith [hbd t ht.le]
  linarith

/-- **Concrete hyperbolic sharpness witness on `ℍ²`:** on
`UpperHalfSpace (EuclideanSpace ℝ (Fin 1))` (`K ≡ -1`, `κ = 1`), the visibility angle is
`2`-Lipschitz, fails every Lipschitz constant `C < 2`, and fails to be manifold-differentiable at
a point. -/
theorem upperHalfSpace_visibilityAngle_sharpness_witness :
    let E₁ := EuclideanSpace ℝ (Fin 1)
    let J := 𝓘(ℝ, WithLp 2 (E₁ × ℝ))
    let _ : MetricSpace (UpperHalfSpace E₁) :=
      MetricSpace.ofRiemannianMetric J (UpperHalfSpace E₁)
    let _ : CompleteSpace (UpperHalfSpace E₁) :=
      UpperHalfSpace.completeSpace_of_riemannianMetric
    let hK : HasNonposSectionalCurvature J (UpperHalfSpace E₁) :=
      hasNonposSectionalCurvature_upperHalfSpace
    (∀ p q : UpperHalfSpace E₁, ∀ ξ η : VisualBoundary J (UpperHalfSpace E₁),
      |visibilityAngle hK q ξ η - visibilityAngle hK p ξ η| ≤ 2 * dist p q) ∧
      (∀ C < (2 : ℝ), ∃ p q : UpperHalfSpace E₁, ∃ ξ η : VisualBoundary J (UpperHalfSpace E₁),
        C * dist p q < |visibilityAngle hK q ξ η - visibilityAngle hK p ξ η|) ∧
      (∃ p : UpperHalfSpace E₁, ∃ ξ η : VisualBoundary J (UpperHalfSpace E₁),
        ¬ MDifferentiableAt J 𝓘(ℝ, ℝ) (fun q ↦ visibilityAngle hK q ξ η) p) := by
  intro E₁ J instMS instCS hK
  have hconst : (leviCivitaConnection J (UpperHalfSpace E₁)).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) (-(1 ^ 2 : ℝ)) := by
    simpa only [one_pow] using UpperHalfSpace.hasConstantSectionalCurvature (E := E₁)
  have hge1 : HasSectionalCurvatureGe J (UpperHalfSpace E₁) (-(1 ^ 2 : ℝ)) :=
    hasSectionalCurvatureGe_of_hasConstantSectionalCurvature hconst
  have _ : Nonempty (UpperHalfSpace E₁) :=
    ⟨UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) zero_lt_one⟩
  have hdim : 2 ≤ Module.finrank ℝ (WithLp 2 (E₁ × ℝ)) := by
    have hfin := Module.finrank_prod (R := ℝ) (M := E₁) (M' := ℝ)
    have hlp : Module.finrank ℝ (WithLp 2 (E₁ × ℝ)) = Module.finrank ℝ (E₁ × ℝ) :=
      (WithLp.linearEquiv 2 ℝ (E₁ × ℝ)).finrank_eq
    rw [hlp, hfin, finrank_euclideanSpace_fin, Module.finrank_self]
  refine ⟨fun p q ξ η ↦ ?_, fun C hC ↦ ?_, ?_⟩
  · simpa [mul_one] using abs_visibilityAngle_sub_le hK hge1 zero_le_one p q ξ η
  · exact not_lipschitz_lt_two_mul_kappa_visibilityAngle_of_constCurv hdim hconst zero_lt_one
      (by linarith)
  · exact not_mdifferentiableAt_visibilityAngle_of_constCurv hdim hconst zero_lt_one

/-- **Concrete Euclidean Busemann witness on `ℝ²`:** for the standard unit ray `v = (0, e₀)` in
`EuclideanSpace ℝ (Fin 2)`, the normalized Busemann function is the linear functional
`b_ξ(q, 0) = -⟪q, e₀⟫_ℝ` and its horosphere through `0` is the orthogonal line `⟪q, e₀⟫_ℝ = 0`. -/
theorem euclideanSpace_busemannNormalized_witness :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let I₂ := 𝓘(ℝ, E₂)
    let hK : HasNonposSectionalCurvature I₂ E₂ := hasNonposSectionalCurvature_model_space
    let _ : SimplyConnectedSpace E₂ :=
      let _ : SimplyConnectedSpace (Set.univ : Set E₂) :=
        @SimplyConnectedSpace.ofContractible _ _
          ((convex_univ : Convex ℝ (Set.univ : Set E₂)).contractibleSpace ⟨0, trivial⟩)
      (Homeomorph.Set.univ E₂).symm.toHomotopyEquiv.simplyConnectedSpace
    let e₀ : E₂ := EuclideanSpace.single 0 1
    let e₁ : E₂ := EuclideanSpace.single 1 1
    let u₀ : TangentSpace I₂ (0 : E₂) := (NormedSpace.fromTangentSpace (0 : E₂)).symm e₀
    ∃ hu₀ : ‖u₀‖ = 1,
      let ξ : VisualBoundary I₂ E₂ :=
        futureEndpoint I₂ E₂ ⟨TotalSpace.mk' E₂ (0 : E₂) u₀,
          (mem_unitTangentSet_iff I₂ E₂).mpr hu₀⟩
      busemannNormalized hK ξ e₀ 0 = -1 ∧
        busemannNormalized hK ξ e₁ 0 = 0 ∧
        e₁ ∈ horosphere hK ξ 0 ∧
        (∀ q : E₂, busemannNormalized hK ξ q 0 = -⟪q, e₀⟫_ℝ) := by
  intro E₂ I₂ hK instSC e₀ e₁ u₀
  have he₀ : ‖e₀‖ = 1 := EuclideanSpace.orthonormal_single.1 0
  have he₀₁ : ⟪e₁, e₀⟫_ℝ = 0 := EuclideanSpace.orthonormal_single.2 (by decide : (1 : Fin 2) ≠ 0)
  have hu₀ : ‖u₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
      inner_tangentSpace_vectorSpace (F := E₂), ContinuousLinearEquiv.apply_symm_apply,
      real_inner_self_eq_norm_sq, he₀, one_pow]
  refine ⟨hu₀, ?_⟩; intro ξ
  have hray : ∀ t : ℝ, visualRay hK (0 : E₂) ξ t = t • e₀ := fun t ↦ by
    rw [visualRay_def, visualRayDir_futureEndpoint_mk hK (0 : E₂) hu₀, ← riemannianExp_smul,
      riemannianExp_model_space, zero_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  have hformula : ∀ q : E₂, busemannNormalized hK ξ q 0 = -⟪q, e₀⟫_ℝ := by
    intro q
    have hlim := (tendsto_dist_visualRay_sub hK ξ q 0).congr fun t ↦ by rw [hray t]
    have hdiv_dist : Tendsto (fun t : ℝ ↦ dist q (t • e₀) / t) atTop (𝓝 1) := by
      have h1 : Tendsto (fun t : ℝ ↦ ‖q‖ / t + 1) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds.div_atTop tendsto_id).add
          (tendsto_const_nhds (x := (1 : ℝ)))
      have h2 : Tendsto (fun t : ℝ ↦ 1 - ‖q‖ / t) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.div_atTop tendsto_id)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h1 ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have htri := dist_triangle (0 : E₂) q (t • e₀)
        rw [dist_zero_left, dist_zero_left, norm_smul, Real.norm_of_nonneg ht.le, he₀,
          mul_one] at htri
        rw [sub_le_iff_le_add, ← add_div, one_le_div ht]; linarith
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have htri := dist_triangle q (0 : E₂) (t • e₀)
        rw [dist_zero_right, dist_zero_left, norm_smul, Real.norm_of_nonneg ht.le, he₀,
          mul_one] at htri
        rw [div_le_iff₀ ht]; field_simp [ht.ne']; linarith
    have hq := ((tendsto_const_nhds (x := ‖q‖ ^ 2).div_atTop tendsto_id).sub
      (tendsto_const_nhds (x := 2 * ⟪q, e₀⟫_ℝ))).div
        (hdiv_dist.add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)
    rw [zero_sub, show (1 : ℝ) + 1 = 2 by norm_num, neg_div,
      mul_div_cancel_left₀ _ two_ne_zero] at hq
    have hlim2 : Tendsto (fun t : ℝ ↦ dist q (t • e₀) - t) atTop (𝓝 (-⟪q, e₀⟫_ℝ)) := by
      refine hq.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hpos' : dist q (t • e₀) / t + 1 ≠ 0 := by
        have := div_nonneg (dist_nonneg (x := q) (y := t • e₀)) ht.le; linarith
      have hdsq : dist q (t • e₀) ^ 2 = ‖q‖ ^ 2 - 2 * t * ⟪q, e₀⟫_ℝ + t ^ 2 := by
        rw [dist_eq_norm, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht.le, he₀, mul_one,
          real_inner_smul_right]; ring
      dsimp only [Pi.div_apply, id_eq]; rw [div_eq_iff hpos']; field_simp [ht.ne']; nlinarith
    exact tendsto_nhds_unique hlim hlim2
  exact ⟨by rw [hformula, real_inner_self_eq_norm_sq, he₀, one_pow],
    by rw [hformula, he₀₁, neg_zero],
    by rw [mem_horosphere_iff, hformula, he₀₁, neg_zero], hformula⟩

end SharpnessWitnesses

end Riemannian

end
