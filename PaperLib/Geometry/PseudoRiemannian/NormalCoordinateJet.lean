/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.Conformal.WeylCurvature
public import PaperLib.Geometry.PseudoRiemannian.NormalCoordinates
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Basic

import Mathlib.Analysis.Calculus.TaylorIntegral
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Coordinates
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerBounds

/-!
# Normal Coordinate Metric Jet Expansion (2nd and 3rd Order)

This module develops the higher-order Taylor jet of the coordinate metric `c.metricAt` in a
Riemann normal coordinate chart `c : NormalChart g p e` around `p` for a smooth symmetric
nondegenerate pseudo-Riemannian metric `g`:

* `PseudoRiemannian.NormalChart.fderiv_fderiv_metricAt_zero`: the quadratic term
  `(1 / 2) D²G_0(r, r)(u, w) = -(1 / 3) g_p(R(e u, e r)(e r), e w)`.
* `PseudoRiemannian.NormalChart.fderiv_fderiv_fderiv_metricAt_zero`: the cubic term
  `(1 / 6) D³G_0(r, r, r)(u, w) = -(1 / 6) g_p((∇_{e r} R)(e u, e r)(e r), e w)`.
* `PseudoRiemannian.NormalChart.exists_cubic_taylor_bound`: the uniform `O(‖r‖^4 ‖u‖ ‖w‖)`
  fourth-order remainder estimate on a smaller coordinate ball around `0`.
* `PseudoRiemannian.NormalChart.fderiv_fderiv_metricAt_zero_of_curvatureTensor_eq_zero`,
  `PseudoRiemannian.NormalChart.fderiv_fderiv_fderiv_metricAt_zero_of_curvatureTensor_eq_zero`,
  `PseudoRiemannian.NormalChart.minkowskiMetric3_normalChart_jet_witness`: flat-metric and
  3D Minkowski jet vanishing witnesses.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set TauCeti
  TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace PseudoRiemannian

open TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric

namespace NormalChart

section MetricJet

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {p : M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {e : F ≃L[ℝ] TangentSpace I p}

omit [FiniteDimensional ℝ E] in
private lemma apply_eq_of_point_eq {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
    {g₀ : ContMDiffNondegenerateMetric (I := I₀) (M := M₀)}
    {x y : M₀} (hxy : x = y)
    {u : TangentSpace I₀ x} {u' : TangentSpace I₀ y} (hu : (u : E₀) = (u' : E₀))
    {w : TangentSpace I₀ x} {w' : TangentSpace I₀ y} (hw : (w : E₀) = (w' : E₀)) :
    g₀ x u w = g₀ y u' w' := by
  subst hxy; have hu' : u = u' := hu; have hw' : w = w' := hw; rw [hu', hw']

private lemma extChartAt_ballOpens_eq (c : NormalChart g p e) (x : c.ballOpens) :
    extChartAt 𝓘(ℝ, F) x = extChartAt 𝓘(ℝ, F) c.zeroPt := by
  simp [extChartAt, Opens.chartAt_eq]

private lemma extChartAt_ballOpens_apply (c : NormalChart g p e) (x : c.ballOpens) :
    extChartAt 𝓘(ℝ, F) c.zeroPt x = (x : F) := by
  simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]

private lemma mem_baseSet_ballOpens (c : NormalChart g p e) (x : c.ballOpens) :
    x ∈ (trivializationAt F (TangentSpace 𝓘(ℝ, F)) c.zeroPt).baseSet := by
  simp [TangentBundle.trivializationAt_baseSet, Opens.chartAt_eq,
    OpenPartialHomeomorph.subtypeRestr_source]

private lemma baseSet_ballOpens_eq_univ (c : NormalChart g p e) :
    (trivializationAt F (TangentSpace 𝓘(ℝ, F)) c.zeroPt).baseSet = univ :=
  eq_univ_iff_forall.mpr (c.mem_baseSet_ballOpens)

omit [FiniteDimensional ℝ F] in
private lemma fderiv_fderiv_comp_clm {W₁ W₂ : Type*}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
    (L : W₁ →L[ℝ] W₂) {H₀ : F → W₁} {x : F}
    (hDH : DifferentiableAt ℝ (fderiv ℝ H₀) x)
    (hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ H₀ y) (r a : F) :
    fderiv ℝ (fderiv ℝ fun y ↦ L (H₀ y)) x r a = L (fderiv ℝ (fderiv ℝ H₀) x r a) := by
  have heq : (fderiv ℝ fun y ↦ L (H₀ y)) =ᶠ[𝓝 x] fun y ↦ L.comp (fderiv ℝ H₀ y) :=
    hev.mono fun y hy ↦ (L.hasFDerivAt.comp y hy.hasFDerivAt).fderiv
  have hL := HasFDerivAt.clm_comp (c := fun _ : F ↦ L) (d := fderiv ℝ H₀)
    (hasFDerivAt_const L x) hDH.hasFDerivAt
  rw [heq.fderiv_eq, hL.fderiv]
  simp

omit [FiniteDimensional ℝ F] in
private lemma fderiv_fderiv_fderiv_comp_clm {W₁ W₂ : Type*}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
    (L : W₁ →L[ℝ] W₂) {H₀ : F → W₁} {x : F}
    (hD2H : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ H₀)) x)
    (hev1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ H₀ y)
    (hev2 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fderiv ℝ H₀) y) (a b d : F) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ fun y ↦ L (H₀ y))) x a b d =
      L (fderiv ℝ (fderiv ℝ (fderiv ℝ H₀)) x a b d) := by
  let L₁ : (F →L[ℝ] W₁) →L[ℝ] (F →L[ℝ] W₂) := ContinuousLinearMap.compL ℝ F W₁ W₂ L
  let L₂ : (F →L[ℝ] F →L[ℝ] W₁) →L[ℝ] (F →L[ℝ] F →L[ℝ] W₂) :=
    ContinuousLinearMap.compL ℝ F (F →L[ℝ] W₁) (F →L[ℝ] W₂) L₁
  have heq1 : (fderiv ℝ fun y ↦ L (H₀ y)) =ᶠ[𝓝 x] fun y ↦ L₁ (fderiv ℝ H₀ y) :=
    hev1.mono fun y hy ↦ (L.hasFDerivAt.comp y hy.hasFDerivAt).fderiv
  have hD1_eq : fderiv ℝ (fderiv ℝ fun y ↦ L (H₀ y)) =ᶠ[𝓝 x]
      fun y ↦ L₂ (fderiv ℝ (fderiv ℝ H₀) y) := by
    filter_upwards [heq1.eventuallyEq_nhds, hev2] with y hy hevy
    exact hy.fderiv_eq.trans ((L₁.hasFDerivAt.comp y hevy.hasFDerivAt).fderiv)
  have hL2 : HasFDerivAt (fun y ↦ L₂ (fderiv ℝ (fderiv ℝ H₀) y))
      (L₂.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ H₀)) x)) x :=
    L₂.hasFDerivAt.comp x hD2H.hasFDerivAt
  rw [hD1_eq.fderiv_eq, hL2.fderiv]
  rfl

private lemma fderiv_radial_eq (c : NormalChart g p e) [I.Boundaryless] [T2Space M]
    (u w : F) :
    EqOn (fun y : F ↦ fderiv ℝ c.metricAt y u y w + c.metricAt y u w - c.metricAt 0 u w) 0
      (Metric.ball (0 : F) c.radius) := fun y hy ↦ by
  have heq : (fun z : F ↦ c.metricAt z z w - c.metricAt 0 z w) =ᶠ[𝓝 y] 0 :=
    eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz ↦ by
      simp [c.gauss_radial_lemma hz w]
  have hd : DifferentiableAt ℝ c.metricAt y := (c.contDiffAt_metricAt hy).differentiableAt (by simp)
  let L₁ : F →L[ℝ] ℝ := ((fderiv ℝ c.metricAt y).flip y + c.metricAt y).flip w
  let L₂ : F →L[ℝ] ℝ := (c.metricAt 0).flip w
  have h1 : HasFDerivAt (fun z : F ↦ c.metricAt z z w) L₁ y := by
    have ha := (hd.hasFDerivAt.clm_apply (hasFDerivAt_id y)).clm_apply (hasFDerivAt_const w y)
    exact ha.congr_fderiv (ContinuousLinearMap.ext fun a ↦ by simp [L₁, add_comm])
  have h2 : HasFDerivAt (fun z : F ↦ c.metricAt 0 z w) L₂ y := by
    have ha := ((hasFDerivAt_const (c.metricAt 0) y).clm_apply (hasFDerivAt_id y)).clm_apply
      (hasFDerivAt_const w y)
    exact ha.congr_fderiv (ContinuousLinearMap.ext fun a ↦ by simp [L₂])
  have h0 := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).congr_of_eventuallyEq heq
  have hu := congrArg (fun Φ : F →L[ℝ] ℝ ↦ Φ u) ((h1.sub h2).unique h0)
  simp only [L₁, L₂, sub_apply, ContinuousLinearMap.flip_apply, add_apply,
    zero_apply] at hu
  exact hu

private lemma hasFDerivAt_radial_first (c : NormalChart g p e) {y : F}
    (hy : y ∈ Metric.ball (0 : F) c.radius) (u w : F) :
    HasFDerivAt
      (fun z : F ↦ fderiv ℝ c.metricAt z u z w + c.metricAt z u w - c.metricAt 0 u w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp
        (((ContinuousLinearMap.apply ℝ (F →L[ℝ] ℝ) y).comp
          ((fderiv ℝ (fderiv ℝ c.metricAt) y).flip u)) +
        (fderiv ℝ c.metricAt y u + (fderiv ℝ c.metricAt y).flip u))) y := by
  have hycd := c.contDiffAt_metricAt hy
  have hyG : DifferentiableAt ℝ c.metricAt y := hycd.differentiableAt (by simp)
  have hyDG : DifferentiableAt ℝ (fderiv ℝ c.metricAt) y :=
    (hycd.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hA : HasFDerivAt (fun z : F ↦ fderiv ℝ c.metricAt z u z w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp
        (((ContinuousLinearMap.apply ℝ (F →L[ℝ] ℝ) y).comp
          ((fderiv ℝ (fderiv ℝ c.metricAt) y).flip u)) + fderiv ℝ c.metricAt y u)) y := by
    have ha := ((hyDG.hasFDerivAt.clm_apply (hasFDerivAt_const u y)).clm_apply
      (hasFDerivAt_id y)).clm_apply (hasFDerivAt_const w y)
    refine ha.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.flip_apply, add_apply,
      ContinuousLinearMap.id_apply]
    exact add_comm _ _
  have hB : HasFDerivAt (fun z : F ↦ c.metricAt z u w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp ((fderiv ℝ c.metricAt y).flip u)) y := by
    have hb := (hyG.hasFDerivAt.clm_apply (hasFDerivAt_const u y)).clm_apply (hasFDerivAt_const w y)
    exact hb.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  refine ((hA.add hB).sub_const (c.metricAt 0 u w)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [add_assoc]

private lemma radial_first_deriv_eq_zero [I.Boundaryless] [T2Space M]
    (c : NormalChart g p e) {y : F} (hy : y ∈ Metric.ball (0 : F) c.radius) (a u w : F) :
    fderiv ℝ (fderiv ℝ c.metricAt) y a u y w + fderiv ℝ c.metricAt y u a w +
      fderiv ℝ c.metricAt y a u w = 0 := by
  have hev : (fun z : F ↦ fderiv ℝ c.metricAt z u z w + c.metricAt z u w - c.metricAt 0 u w) =ᶠ[𝓝 y]
      fun _ : F ↦ (0 : ℝ) :=
    eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) (c.fderiv_radial_eq u w)
  have h0 := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).congr_of_eventuallyEq hev
  have h := congrArg (fun Φ : F →L[ℝ] ℝ ↦ Φ a) ((c.hasFDerivAt_radial_first hy u w).unique h0)
  simpa [add_assoc] using h

private lemma fderiv_fderiv_metricAt_apply_comm (c : NormalChart g p e) {y : F}
    (hy : y ∈ Metric.ball (0 : F) c.radius) (a b u w : F) :
    fderiv ℝ (fderiv ℝ c.metricAt) y a b u w = fderiv ℝ (fderiv ℝ c.metricAt) y a b w u := by
  have hcd := c.contDiffAt_metricAt hy
  have hDG : DifferentiableAt ℝ (fderiv ℝ c.metricAt) y :=
    (hcd.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hc : ∀ᶠ z in 𝓝 y, ∀ p q, fderiv ℝ c.metricAt z b p q = fderiv ℝ c.metricAt z b q p := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz p q
    exact fderiv_apply_apply_comm
      ((c.eventually_isSymm_metricAt hz).mono fun w hw p' q' ↦ hw.eq p' q') b p q
  rw [← fderiv_clm_apply_const_apply hDG b a]
  exact fderiv_apply_apply_comm hc a u w

private lemma fderiv_fderiv_metricAt_zero_cyclic [I.Boundaryless] [T2Space M]
    (c : NormalChart g p e) (a b u w : F) :
    fderiv ℝ (fderiv ℝ c.metricAt) 0 a b u w + fderiv ℝ (fderiv ℝ c.metricAt) 0 b u a w +
      fderiv ℝ (fderiv ℝ c.metricAt) 0 u a b w = 0 := by
  have h0 : (0 : F) ∈ Metric.ball (0 : F) c.radius := Metric.mem_ball_self c.radius_pos
  have hcd := c.contDiffAt_metricAt h0
  let evalW₀ : (F →L[ℝ] F →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ F (F →L[ℝ] ℝ) ℝ (ContinuousLinearMap.apply ℝ ℝ w)
  let M_w (z : F) : F →L[ℝ] ℝ := evalW₀ (c.metricAt z)
  have hM_cd : ContDiffOn ℝ ∞ M_w (Metric.ball (0 : F) c.radius) :=
    evalW₀.contDiff.comp_contDiffOn c.contDiffOn_metricAt
  have hM0 : ContDiffAt ℝ ∞ M_w 0 := hM_cd.contDiffAt (Metric.isOpen_ball.mem_nhds h0)
  have hev_G_diff : ∀ᶠ z in 𝓝 (0 : F), DifferentiableAt ℝ c.metricAt z :=
    eventually_of_mem (Metric.isOpen_ball.mem_nhds h0) fun z hz ↦
      (c.contDiffAt_metricAt hz).differentiableAt (by simp)
  have hDG0 : DifferentiableAt ℝ (fderiv ℝ c.metricAt) 0 :=
    (hcd.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hM1_eq (y : F) (hy : y ∈ Metric.ball (0 : F) c.radius) (p₁ p₂ : F) :
      fderiv ℝ M_w y p₁ p₂ = fderiv ℝ c.metricAt y p₁ p₂ w := by
    have hd := (c.contDiffAt_metricAt hy).differentiableAt (by simp)
    rw [show fderiv ℝ M_w y = fderiv ℝ (evalW₀ ∘ c.metricAt) y from rfl,
      (evalW₀.hasFDerivAt.comp y hd.hasFDerivAt).fderiv]
    rfl
  have hM2_eq (p₁ p₂ p₃ : F) :
      fderiv ℝ (fderiv ℝ M_w) 0 p₁ p₂ p₃ = fderiv ℝ (fderiv ℝ c.metricAt) 0 p₁ p₂ p₃ w :=
    congrArg (· p₃) (fderiv_fderiv_comp_clm evalW₀ hDG0 hev_G_diff p₁ p₂)
  have hev : (fun y : F ↦ fderiv ℝ (fderiv ℝ M_w) y a u y +
      fderiv ℝ M_w y u a + fderiv ℝ M_w y a u) =ᶠ[𝓝 (0 : F)]
      fun _ : F ↦ (0 : ℝ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds h0] with y hy
    have hDGy : DifferentiableAt ℝ (fderiv ℝ c.metricAt) y :=
      ((c.contDiffAt_metricAt hy).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have hev_y : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ c.metricAt z :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz ↦
        (c.contDiffAt_metricAt hz).differentiableAt (by simp)
    rw [congrArg (· y) (fderiv_fderiv_comp_clm evalW₀ hDGy hev_y a u), hM1_eq y hy u a,
      hM1_eq y hy a u]
    exact c.radial_first_deriv_eq_zero hy a u w
  have hM1_cd : ContDiffAt ℝ ∞ (fderiv ℝ M_w) 0 := hM0.fderiv_right (m := ∞) (by simp)
  have hM2_cd : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ M_w)) 0 :=
    hM1_cd.fderiv_right (m := ∞) (by simp)
  have hDM : DifferentiableAt ℝ (fderiv ℝ M_w) 0 := hM1_cd.differentiableAt (by simp)
  have hA : HasFDerivAt (fun y : F ↦ fderiv ℝ (fderiv ℝ M_w) y a u y)
      (fderiv ℝ (fderiv ℝ M_w) 0 a u) 0 := by
    let K : F → F →L[ℝ] ℝ := fun y ↦ fderiv ℝ (fderiv ℝ M_w) y a u
    have hK_cont : ContinuousAt K 0 :=
      (hM2_cd.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const
    rw [← hasFDerivWithinAt_univ]
    have hclm := HasFDerivWithinAt.clm_apply_of_eq_zero (s := univ) hK_cont.continuousWithinAt
      (hasFDerivAt_id (0 : F)).hasFDerivWithinAt rfl
    exact hclm.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [K])
  have hB : HasFDerivAt (fun y : F ↦ fderiv ℝ M_w y u a)
      (((fderiv ℝ (fderiv ℝ M_w) 0).flip u).flip a) 0 := by
    have hb := (hDM.hasFDerivAt.clm_apply (hasFDerivAt_const u 0)).clm_apply (hasFDerivAt_const a 0)
    exact hb.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  have hC : HasFDerivAt (fun y : F ↦ fderiv ℝ M_w y a u)
      (((fderiv ℝ (fderiv ℝ M_w) 0).flip a).flip u) 0 := by
    have hc := (hDM.hasFDerivAt.clm_apply (hasFDerivAt_const a 0)).clm_apply (hasFDerivAt_const u 0)
    exact hc.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  have hzero := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : F)).congr_of_eventuallyEq hev
  have hder := congrArg (fun Φ : F →L[ℝ] ℝ ↦ Φ b) (((hA.add hB).add hC).unique hzero)
  simp only [add_apply, ContinuousLinearMap.flip_apply, zero_apply] at hder
  rw [hM2_eq a u b, hM2_eq b u a, hM2_eq b a u] at hder
  have hs1 : fderiv ℝ (fderiv ℝ c.metricAt) 0 a u b w = fderiv ℝ (fderiv ℝ c.metricAt) 0 u a b w :=
    by rw [(hcd.isSymmSndFDerivAt (by simp)).eq a u]
  have hs2 : fderiv ℝ (fderiv ℝ c.metricAt) 0 b a u w = fderiv ℝ (fderiv ℝ c.metricAt) 0 a b u w :=
    by rw [(hcd.isSymmSndFDerivAt (by simp)).eq b a]
  linarith

private lemma fderiv_fderiv_fderiv_metricAt_zero_cyclic [I.Boundaryless] [T2Space M]
    (c : NormalChart g p e) (a b d u w : F) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) 0 b a u d w +
      fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) 0 d a u b w +
      fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) 0 d b u a w +
      fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) 0 d b a u w = 0 := by
  have h0 : (0 : F) ∈ Metric.ball (0 : F) c.radius := Metric.mem_ball_self c.radius_pos
  let evalW : (F →L[ℝ] F →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ F (F →L[ℝ] ℝ) ℝ (ContinuousLinearMap.apply ℝ ℝ w)
  let M_w : F → F →L[ℝ] ℝ := fun z ↦ evalW (c.metricAt z)
  have hM_cd : ContDiffOn ℝ ∞ M_w (Metric.ball (0 : F) c.radius) :=
    evalW.contDiff.comp_contDiffOn c.contDiffOn_metricAt
  have hM_at (y : F) (hy : y ∈ Metric.ball (0 : F) c.radius) : ContDiffAt ℝ ∞ M_w y :=
    hM_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hy)
  have hev_G_diff (y : F) (hy : y ∈ Metric.ball (0 : F) c.radius) :
      ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ c.metricAt z :=
    eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz ↦
      (c.contDiffAt_metricAt hz).differentiableAt (by simp)
  have hev_DG_diff (y : F) (hy : y ∈ Metric.ball (0 : F) c.radius) :
      ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (fderiv ℝ c.metricAt) z :=
    eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz ↦
      ((c.contDiffAt_metricAt hz).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hM1_eq (y : F) (hy : y ∈ Metric.ball (0 : F) c.radius) (p₁ p₂ : F) :
      fderiv ℝ M_w y p₁ p₂ = fderiv ℝ c.metricAt y p₁ p₂ w := by
    have hd := (c.contDiffAt_metricAt hy).differentiableAt (by simp)
    rw [show fderiv ℝ M_w y = fderiv ℝ (evalW ∘ c.metricAt) y from rfl,
      (evalW.hasFDerivAt.comp y hd.hasFDerivAt).fderiv]
    rfl
  have hM2_eq (y : F) (hy : y ∈ Metric.ball (0 : F) c.radius) (p₁ p₂ p₃ : F) :
      fderiv ℝ (fderiv ℝ M_w) y p₁ p₂ p₃ = fderiv ℝ (fderiv ℝ c.metricAt) y p₁ p₂ p₃ w := by
    have hd := ((c.contDiffAt_metricAt hy).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)
    exact congrArg (· p₃) (fderiv_fderiv_comp_clm evalW hd (hev_G_diff y hy) p₁ p₂)
  have hM3_eq (p₁ p₂ p₃ p₄ : F) :
      fderiv ℝ (fderiv ℝ (fderiv ℝ M_w)) 0 p₁ p₂ p₃ p₄ =
        fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) 0 p₁ p₂ p₃ p₄ w := by
    have hD2G := (((c.contDiffAt_metricAt h0).fderiv_right (m := ∞) (by simp)).fderiv_right
      (m := ∞) (by simp)).differentiableAt (by simp)
    exact congrArg (· p₄)
      (fderiv_fderiv_fderiv_comp_clm evalW hD2G (hev_G_diff 0 h0) (hev_DG_diff 0 h0) p₁ p₂ p₃)
  have hD3 (y : F) (hy : y ∈ Metric.ball (0 : F) c.radius) :
      fderiv ℝ (fderiv ℝ (fderiv ℝ M_w)) y b a u y +
        fderiv ℝ (fderiv ℝ M_w) y a u b +
        fderiv ℝ (fderiv ℝ M_w) y b u a +
        fderiv ℝ (fderiv ℝ M_w) y b a u = 0 := by
    have hyM := hM_at y hy
    have hD2y : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ M_w)) y :=
      ((hyM.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
        (by simp)).differentiableAt (by simp)
    have hDMy : DifferentiableAt ℝ (fderiv ℝ M_w) y :=
      (hyM.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have hA : HasFDerivAt (fun z : F ↦ fderiv ℝ (fderiv ℝ M_w) z a u z)
        ((ContinuousLinearMap.apply ℝ ℝ y).comp
          (((fderiv ℝ (fderiv ℝ (fderiv ℝ M_w)) y).flip a).flip u) +
          (fderiv ℝ (fderiv ℝ M_w) y a u)) y := by
      have hK₀ : HasFDerivAt (fun z : F ↦ fderiv ℝ (fderiv ℝ M_w) z a u)
          (((fderiv ℝ (fderiv ℝ (fderiv ℝ M_w)) y).flip a).flip u) y := by
        have hk := (hD2y.hasFDerivAt.clm_apply (hasFDerivAt_const a y)).clm_apply
          (hasFDerivAt_const u y)
        exact hk.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
          simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply])
      have ha := hK₀.clm_apply (hasFDerivAt_id y)
      refine ha.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply]
      exact add_comm _ _
    have hB : HasFDerivAt (fun z : F ↦ fderiv ℝ M_w z u a)
        (((fderiv ℝ (fderiv ℝ M_w) y).flip u).flip a) y := by
      have hb := (hDMy.hasFDerivAt.clm_apply (hasFDerivAt_const u y)).clm_apply
        (hasFDerivAt_const a y)
      exact hb.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
    have hC : HasFDerivAt (fun z : F ↦ fderiv ℝ M_w z a u)
        (((fderiv ℝ (fderiv ℝ M_w) y).flip a).flip u) y := by
      have hc := (hDMy.hasFDerivAt.clm_apply (hasFDerivAt_const a y)).clm_apply
        (hasFDerivAt_const u y)
      exact hc.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
    have hevy : (fun z : F ↦ fderiv ℝ (fderiv ℝ M_w) z a u z +
        fderiv ℝ M_w z u a + fderiv ℝ M_w z a u) =ᶠ[𝓝 y] fun _ : F ↦ (0 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      rw [hM2_eq z hz a u z, hM1_eq z hz u a, hM1_eq z hz a u]
      exact c.radial_first_deriv_eq_zero hz a u w
    have hzy := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).congr_of_eventuallyEq hevy
    have hder := congrArg (fun Φ : F →L[ℝ] ℝ ↦ Φ b) (((hA.add hB).add hC).unique hzy)
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.flip_apply, zero_apply] at hder
    linarith
  have hev2 : (fun y : F ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ M_w)) y b a u y +
      fderiv ℝ (fderiv ℝ M_w) y a u b +
      fderiv ℝ (fderiv ℝ M_w) y b u a +
      fderiv ℝ (fderiv ℝ M_w) y b a u) =ᶠ[𝓝 (0 : F)] fun _ : F ↦ (0 : ℝ) :=
    eventually_of_mem (Metric.isOpen_ball.mem_nhds h0) hD3
  have hM0 := hM_at 0 h0
  have hM1_cd : ContDiffAt ℝ ∞ (fderiv ℝ M_w) 0 := hM0.fderiv_right (m := ∞) (by simp)
  have hM2_cd : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ M_w)) 0 :=
    hM1_cd.fderiv_right (m := ∞) (by simp)
  have hM3_cd : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ (fderiv ℝ M_w))) 0 :=
    hM2_cd.fderiv_right (m := ∞) (by simp)
  have hD2_diff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ M_w)) 0 :=
    hM2_cd.differentiableAt (by simp)
  have hT1 : HasFDerivAt (fun y : F ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ M_w)) y b a u y)
      ((fderiv ℝ (fderiv ℝ (fderiv ℝ M_w)) 0) b a u) 0 := by
    let K : F → F →L[ℝ] ℝ := fun y ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ M_w)) y b a u
    have hK_cont : ContinuousAt K 0 :=
      ((hM3_cd.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const).clm_apply
        continuousAt_const
    rw [← hasFDerivWithinAt_univ]
    have hclm := HasFDerivWithinAt.clm_apply_of_eq_zero (s := univ) hK_cont.continuousWithinAt
      (hasFDerivAt_id (0 : F)).hasFDerivWithinAt rfl
    exact hclm.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [K])
  have hT2 : HasFDerivAt (fun y : F ↦ fderiv ℝ (fderiv ℝ M_w) y a u b)
      ((((fderiv ℝ (fderiv ℝ (fderiv ℝ M_w)) 0).flip a).flip u).flip b) 0 := by
    have ht := ((hD2_diff.hasFDerivAt.clm_apply (hasFDerivAt_const a 0)).clm_apply
      (hasFDerivAt_const u 0)).clm_apply (hasFDerivAt_const b 0)
    exact ht.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  have hT3 : HasFDerivAt (fun y : F ↦ fderiv ℝ (fderiv ℝ M_w) y b u a)
      ((((fderiv ℝ (fderiv ℝ (fderiv ℝ M_w)) 0).flip b).flip u).flip a) 0 := by
    have ht := ((hD2_diff.hasFDerivAt.clm_apply (hasFDerivAt_const b 0)).clm_apply
      (hasFDerivAt_const u 0)).clm_apply (hasFDerivAt_const a 0)
    exact ht.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  have hT4 : HasFDerivAt (fun y : F ↦ fderiv ℝ (fderiv ℝ M_w) y b a u)
      ((((fderiv ℝ (fderiv ℝ (fderiv ℝ M_w)) 0).flip b).flip a).flip u) 0 := by
    have ht := ((hD2_diff.hasFDerivAt.clm_apply (hasFDerivAt_const b 0)).clm_apply
      (hasFDerivAt_const a 0)).clm_apply (hasFDerivAt_const u 0)
    exact ht.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  have hzero := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : F)).congr_of_eventuallyEq hev2
  have hder := congrArg (fun Φ : F →L[ℝ] ℝ ↦ Φ d)
    ((((hT1.add hT2).add hT3).add hT4).unique hzero)
  simp only [add_apply, ContinuousLinearMap.flip_apply, zero_apply] at hder
  rw [hM3_eq b a u d, hM3_eq d a u b, hM3_eq d b u a, hM3_eq d b a u] at hder
  exact hder

private lemma fderiv_fderiv_fderiv_metricAt_symm_12 (c : NormalChart g p e) {y : F}
    (hy : y ∈ Metric.ball (0 : F) c.radius) (a b d : F) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) y a b d =
      fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) y b a d := by
  have hDG := (c.contDiffAt_metricAt hy).fderiv_right (m := ∞) (by simp)
  exact congrArg (· d) ((hDG.isSymmSndFDerivAt (by simp)).eq a b)

private lemma fderiv_fderiv_fderiv_metricAt_symm_23 (c : NormalChart g p e) {y : F}
    (hy : y ∈ Metric.ball (0 : F) c.radius) (a b d : F) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) y a b d =
      fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) y a d b :=
  fderiv_fderiv_fderiv_apply_comm (c.contDiffAt_metricAt hy) (by simp) a b d

private lemma fderiv_fderiv_fderiv_metricAt_apply_comm (c : NormalChart g p e) {y : F}
    (hy : y ∈ Metric.ball (0 : F) c.radius) (d a b u w : F) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) y d a b u w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) y d a b w u := by
  have hcd := c.contDiffAt_metricAt hy
  have hD2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) y :=
    ((hcd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)
  have hc : ∀ᶠ z in 𝓝 y, ∀ p q,
      fderiv ℝ (fderiv ℝ c.metricAt) z d a p q = fderiv ℝ (fderiv ℝ c.metricAt) z d a q p := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz p q
    exact c.fderiv_fderiv_metricAt_apply_comm hz d a p q
  have hcomm := fderiv_apply_apply_comm hc b u w
  have hfd : fderiv ℝ (fun z ↦ fderiv ℝ (fderiv ℝ c.metricAt) z d a) y b =
      fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) y b d a := by
    rw [fderiv_clm_apply_const_apply (hD2.clm_apply (differentiableAt_const d)) a b,
      fderiv_clm_apply_const_apply hD2 d b]
  rw [hfd] at hcomm
  rw [c.fderiv_fderiv_fderiv_metricAt_symm_12 hy d a,
    c.fderiv_fderiv_fderiv_metricAt_symm_23 hy a d b]
  have hstep : fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) y b d a =
      fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) y a b d := by
    rw [c.fderiv_fderiv_fderiv_metricAt_symm_23 hy b d a,
      c.fderiv_fderiv_fderiv_metricAt_symm_12 hy b a d]
  rw [← hstep]
  exact hcomm

private lemma christoffelMap_ballOpens_eq
    (c : NormalChart g p e) (y : c.ballOpens) (v q : F) :
    christoffelMap (finBasis ℝ F)
        (c.pullbackMetric.leviCivitaConnection.isCovariantDerivativeOn
          (s := (trivializationAt F (TangentSpace 𝓘(ℝ, F)) c.zeroPt).baseSet)) y v q =
      christoffelSecondKind c.metricAt (y : F) q v := by
  have hy_src : y ∈ (extChartAt 𝓘(ℝ, F) c.zeroPt).source := by
    rw [← c.extChartAt_ballOpens_eq y]; exact mem_extChartAt_source y
  have hy_int : extChartAt 𝓘(ℝ, F) c.zeroPt y ∈ interior (range ↑𝓘(ℝ, F)) := by
    rw [ModelWithCorners.range_eq_univ, interior_univ]; exact mem_univ _
  have hcr := c.pullbackMetric.isLeviCivitaConnection_leviCivitaConnection
    |>.christoffelMap_apply_eq_christoffelSecondKind (finBasis ℝ F)
      (x₀ := c.zeroPt) (y := y) hy_src hy_int v q
  rw [c.extChartAt_ballOpens_apply y] at hcr
  have hcm : c.pullbackMetric.chartMetric c.zeroPt =ᶠ[𝓝 (y : F)] c.metricAt := by
    filter_upwards [Metric.isOpen_ball.mem_nhds y.2] with z hz
    have hzt : z ∈ (extChartAt 𝓘(ℝ, F) c.zeroPt).target := by
      rwa [Opens.extChartAt_opens_target c.ballOpens c.zeroPt]
    have hsymm : (extChartAt 𝓘(ℝ, F) c.zeroPt).symm z = ⟨z, hz⟩ := by
      ext; exact c.ballOpens.coe_extChartAt_symm_apply c.zeroPt hzt
    ext u w
    rw [c.metricAt_eq_pullbackMetric hz u w, c.pullbackMetric.chartMetric_apply hzt, hsymm,
      c.symm_trivializationAt_ballOpens, c.symm_trivializationAt_ballOpens]
  simpa only [christoffelSecondKind_def, hcm.eq_of_nhds, hcm.fderiv_eq] using hcr

private lemma fderiv_christoffelSecondKind_apply [I.Boundaryless] [T2Space M]
    (c : NormalChart g p e) (a q v w : F) :
    c.metricAt 0 (fderiv ℝ (christoffelSecondKind c.metricAt) 0 a q v) w =
      (1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ c.metricAt) 0 a q v w +
        fderiv ℝ (fderiv ℝ c.metricAt) 0 a v q w -
        fderiv ℝ (fderiv ℝ c.metricAt) 0 a w q v) := by
  have h0 : (0 : F) ∈ Metric.ball (0 : F) c.radius := Metric.mem_ball_self c.radius_pos
  have hcd := c.contDiffAt_metricAt h0
  have hev_dg : ∀ᶠ z in 𝓝 (0 : F), DifferentiableAt ℝ c.metricAt z :=
    eventually_of_mem (Metric.isOpen_ball.mem_nhds h0) fun z hz ↦
      (c.contDiffAt_metricAt hz).differentiableAt (by simp)
  have hev_eq := eventuallyEq_apply_christoffelSecondKind hev_dg (c.nondegenerate_metricAt h0) q v w
  have hΓcd : ContDiffAt ℝ ∞ (christoffelSecondKind c.metricAt) 0 :=
    contDiffAt_christoffelSecondKind hcd (by simp) (c.nondegenerate_metricAt h0)
  have hΓdiff : DifferentiableAt ℝ (christoffelSecondKind c.metricAt) 0 :=
    hΓcd.differentiableAt (by simp)
  have hGdiff : DifferentiableAt ℝ c.metricAt 0 := hcd.differentiableAt (by simp)
  have hLHS : HasFDerivAt (fun y : F ↦ c.metricAt y (christoffelSecondKind c.metricAt y q v) w)
      ((c.metricAt 0).comp
        (fderiv ℝ (fun y : F ↦ christoffelSecondKind c.metricAt y q v) 0) |>.flip w) 0 := by
    have h1 := (hGdiff.hasFDerivAt.clm_apply
      ((hΓdiff.hasFDerivAt.clm_apply (hasFDerivAt_const q 0)).clm_apply
        (hasFDerivAt_const v 0))).clm_apply (hasFDerivAt_const w 0)
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
    simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply, c.fderiv_metricAt_zero, c.christoffelSecondKind_zero,
      zero_apply, map_zero, add_zero, fderiv_clm_apply_const_apply₂ hΓdiff]
  have hDGdiff : DifferentiableAt ℝ (fderiv ℝ c.metricAt) 0 :=
    (hcd.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hD1_diff (p₁ p₂ : F) :
      DifferentiableAt ℝ (fun y : F ↦ fderiv ℝ (fun y' ↦ c.metricAt y' p₁ p₂) y) 0 :=
    (((hcd.clm_apply contDiffAt_const).clm_apply contDiffAt_const).fderiv_right
      (m := ∞) (by simp)).differentiableAt (by simp)
  have hpart_diff (p₁ p₂ d : F) :
      DifferentiableAt ℝ (fun y : F ↦ fderiv ℝ (fun y' ↦ c.metricAt y' p₁ p₂) y d) 0 :=
    (hD1_diff p₁ p₂).clm_apply (differentiableAt_const d)
  have hpart_val (p₁ p₂ d : F) :
      fderiv ℝ (fun y : F ↦ fderiv ℝ (fun y' ↦ c.metricAt y' p₁ p₂) y d) 0 a =
        fderiv ℝ (fderiv ℝ c.metricAt) 0 a d p₁ p₂ := by
    rw [fderiv_clm_apply_const_apply (hD1_diff p₁ p₂) d a,
      fderiv_fderiv_clm_apply_const_apply₂ hev_dg hDGdiff p₁ p₂ a d]
  have hL_val : fderiv ℝ (fun y : F ↦ c.metricAt y (christoffelSecondKind c.metricAt y q v) w) 0 a =
      c.metricAt 0 (fderiv ℝ (christoffelSecondKind c.metricAt) 0 a q v) w := by
    rw [hLHS.fderiv]
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      fderiv_clm_apply_const_apply₂ hΓdiff]
  rw [← hL_val, hev_eq.fderiv_eq]
  have hf_add := (hpart_diff v w q).hasFDerivAt.add (hpart_diff q w v).hasFDerivAt
  have hf_sub := hf_add.sub (hpart_diff q v w).hasFDerivAt
  have h1 := (hf_sub.const_mul (2⁻¹ : ℝ)).fderiv
  have h2 := congrArg (fun Φ : F →L[ℝ] ℝ ↦ Φ a) h1
  simp only [smul_apply, sub_apply, add_apply, smul_eq_mul] at h2
  change fderiv ℝ (fun y ↦ 2⁻¹ * (fderiv ℝ (fun y' ↦ c.metricAt y' v w) y q +
      fderiv ℝ (fun y' ↦ c.metricAt y' q w) y v -
      fderiv ℝ (fun y' ↦ c.metricAt y' q v) y w)) 0 a = _ at h2
  rw [h2, hpart_val v w q, hpart_val q w v, hpart_val q v w]
  norm_num

private lemma curvatureTensor_pullbackMetric_zero [I.Boundaryless] [T2Space M]
    (c : NormalChart g p e) (a b w : F) :
    c.pullbackMetric.leviCivitaConnection.curvatureTensor c.zeroPt
      ((trivializationAt F (TangentSpace 𝓘(ℝ, F)) c.zeroPt).symm c.zeroPt a)
      ((trivializationAt F (TangentSpace 𝓘(ℝ, F)) c.zeroPt).symm c.zeroPt b)
      ((trivializationAt F (TangentSpace 𝓘(ℝ, F)) c.zeroPt).symm c.zeroPt w) =
      (trivializationAt F (TangentSpace 𝓘(ℝ, F)) c.zeroPt).symm c.zeroPt
        (fderiv ℝ (christoffelSecondKind c.metricAt) 0 a b w -
          fderiv ℝ (christoffelSecondKind c.metricAt) 0 b a w) := by
  let tr := trivializationAt F (TangentSpace 𝓘(ℝ, F)) c.zeroPt
  let cov := c.pullbackMetric.leviCivitaConnection
  have hcurv := cov.curvatureTensor_symm_trivializationAt (Module.finBasis ℝ F) c.zeroPt
    (mem_extChartAt_source c.zeroPt) a b w
  have h0_val : (c.zeroPt : F) = 0 := rfl
  have hΓ0 (p₁ p₂ : F) :
      christoffelMap (Module.finBasis ℝ F) (cov.isCovariantDerivativeOn (s := tr.baseSet))
        c.zeroPt p₁ p₂ = 0 := by
    rw [c.christoffelMap_ballOpens_eq c.zeroPt p₁ p₂, h0_val, c.christoffelSecondKind_zero]
    simp
  have hmvf (d₁ d₂ : F) :
      mvfderiv 𝓘(ℝ, F)
        (christoffelMap (Module.finBasis ℝ F) (cov.isCovariantDerivativeOn (s := tr.baseSet)))
        c.zeroPt (tr.symm c.zeroPt d₁) w d₂ =
        fderiv ℝ (christoffelSecondKind c.metricAt) 0 d₁ d₂ w := by
    have hev : christoffelMap (Module.finBasis ℝ F)
        (cov.isCovariantDerivativeOn (s := tr.baseSet)) =ᶠ[𝓝 c.zeroPt]
        fun z : c.ballOpens ↦ (christoffelSecondKind c.metricAt (z : F)).flip := by
      filter_upwards with z; ext p₁ p₂; exact c.christoffelMap_ballOpens_eq z p₁ p₂
    have hΓ_sm : ContDiffOn ℝ ∞ (christoffelSecondKind c.metricAt) (Metric.ball (0 : F) c.radius) :=
      contDiffOn_christoffelSecondKind Metric.isOpen_ball c.contDiffOn_metricAt (by simp)
        fun _ hz ↦ c.nondegenerate_metricAt hz
    have hΓ_diff : DifferentiableAt ℝ (christoffelSecondKind c.metricAt) 0 :=
      (hΓ_sm.contDiffAt (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self c.radius_pos))).differentiableAt (by simp)
    let flipL : (F →L[ℝ] F →L[ℝ] F) →L[ℝ] (F →L[ℝ] F →L[ℝ] F) :=
      (ContinuousLinearMap.flipₗᵢ ℝ F F F).toContinuousLinearEquiv.toContinuousLinearMap
    have hflip : DifferentiableAt ℝ (fun z : F ↦ (christoffelSecondKind c.metricAt z).flip) 0 :=
      flipL.differentiableAt.comp 0 hΓ_diff
    have hsub : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, F →L[ℝ] F →L[ℝ] F)
        (fun z : c.ballOpens ↦ (christoffelSecondKind c.metricAt (z : F)).flip) c.zeroPt
        ((fderiv ℝ (fun z : F ↦ (christoffelSecondKind c.metricAt z).flip) 0).comp
          (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : c.ballOpens → F) c.zeroPt)) :=
      hflip.hasFDerivAt.hasMFDerivAt.comp c.zeroPt
        (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)).hasMFDerivAt
    rw [mvfderiv, hev.mfderiv_eq, hsub.mfderiv]
    simp only [ContinuousLinearMap.comp_apply, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
    change fderiv ℝ (fun z : F ↦ flipL (christoffelSecondKind c.metricAt z)) 0
        ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) c.zeroPt) (tr.symm c.zeroPt d₁)) w d₂ = _
    have ht1 : (tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) c.zeroPt) (tr.symm c.zeroPt d₁) = d₁ := by
      rw [c.symm_trivializationAt_ballOpens, ContinuousLinearEquiv.apply_symm_apply,
        NormedSpace.fromTangentSpace_symm_apply]
    rw [ht1, show fderiv ℝ (fun z : F ↦ flipL (christoffelSecondKind c.metricAt z)) 0 =
        flipL.comp (fderiv ℝ (christoffelSecondKind c.metricAt) 0) from
      (flipL.hasFDerivAt.comp 0 hΓ_diff.hasFDerivAt).fderiv]
    rfl
  rw [hcurv, hmvf a b, hmvf b a, hΓ0 w b, hΓ0 0 a, hΓ0 w a, hΓ0 0 b, add_zero, sub_zero]

private lemma isLocalIsometry_mfderiv_curvatureTensor
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [T2Space M₁] [IsManifold I₁ ∞ M₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [T2Space M₂] [IsManifold I₂ ∞ M₂]
    {g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁)}
    {g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)}
    {f : M₁ → M₂} (hf : g₁.IsLocalIsometry g₂ f) (x : M₁)
    (u v w : TangentSpace I₁ x) :
    mfderiv I₁ I₂ f x (g₁.leviCivitaConnection.curvatureTensor x u v w) =
      g₂.leviCivitaConnection.curvatureTensor (f x)
        (mfderiv I₁ I₂ f x u) (mfderiv I₁ I₂ f x v) (mfderiv I₁ I₂ f x w) := by
  let _ : IsManifold I₁ (minSmoothness ℝ 2) M₁ := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I₂ (minSmoothness ℝ 2) M₂ := IsManifold.of_le (n := ∞) (by simp)
  let df := mfderiv I₁ I₂ f
  let pb := VectorField.mpullback I₁ I₂ f
  have extSec (s : TangentSpace I₁ x) :
      ∃ X : Π y : M₂, TangentSpace I₂ y,
        CMDiff ∞ (fun y ↦ TotalSpace.mk' E₂ y (X y)) ∧
        CMDiff ∞ (fun y ↦ TotalSpace.mk' E₁ y (pb X y)) ∧
        X (f x) = df x s ∧ pb X x = s := by
    obtain ⟨X, hX, hXu⟩ := exists_contMDiff_section_eq I₂ E₂ ∞ (df x s)
    refine ⟨X, hX, hX.mpullback_vectorField hf.contMDiff hf.isInvertible_mfderiv (by simp),
      hXu, ?_⟩
    dsimp only [pb]
    rw [VectorField.mpullback_apply, hXu, (hf.isInvertible_mfderiv x).inverse_apply_self]
  let c₁ := g₁.leviCivitaConnection; let c₂ := g₂.leviCivitaConnection
  have h₁ := g₁.isLeviCivitaConnection_leviCivitaConnection
  have h₂ := g₂.isLeviCivitaConnection_leviCivitaConnection
  obtain ⟨X, hX, hX', hXu, hxX⟩ := extSec u
  obtain ⟨Y, hY, hY', hYv, hxY⟩ := extSec v
  obtain ⟨Z, hZ, hZ', hZw, hxZ⟩ := extSec w
  have md {A : Π y : M₂, TangentSpace I₂ y}
      (hA : CMDiff ∞ (fun y ↦ TotalSpace.mk' E₂ y (A y))) (z : M₂) :
      MDiffAt (fun y ↦ TotalSpace.mk' E₂ y (A y)) z := (hA z).mdifferentiableAt (by simp)
  have hp {A B : Π y : M₂, TangentSpace I₂ y}
      (hB : CMDiff ∞ (fun y ↦ TotalSpace.mk' E₂ y (B y))) :
      (fun y ↦ c₁ (pb B) y (pb A y)) = pb (fun z ↦ c₂ B z (A z)) := funext fun y ↦
    hf.mpullback_apply_mpullback_of_isLeviCivitaConnection h₁ h₂ (md hB (f y))
  have hbr := (VectorField.mpullback_mlieBracket (f := f) (V := X) (W := Y) (x₀ := x) (n := ∞)
    (md hX (f x)) (md hY (f x)) (hf.contMDiff x) (by simp)).symm
  dsimp only [pb] at hp hX' hY' hZ' hxX hxY hxZ
  rw [← hXu, ← hYv, ← hZw, ← hxX, ← hxY, ← hxZ, c₁.curvatureTensor_apply x hX' hY' hZ',
    c₂.curvatureTensor_apply (f x) hX hY hZ, curvatureOperator_apply, curvatureOperator_apply,
    hp hZ, hp hZ, hbr, map_sub, map_sub,
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection h₁ h₂ (md (c₂.contMDiff_apply hY
      (by simpa using hZ)) (f x)), hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection h₁ h₂
      (md (c₂.contMDiff_apply hX (by simpa using hZ)) (f x)),
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection h₁ h₂ (md hZ (f x)),
    hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback]

private lemma isLocalIsometry_mfderiv_derivCurvatureTensor
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [T2Space M₁] [IsManifold I₁ ∞ M₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [T2Space M₂] [IsManifold I₂ ∞ M₂]
    {g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁)}
    {g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)}
    {f : M₁ → M₂} (hf : g₁.IsLocalIsometry g₂ f) (x : M₁)
    (v u w s : TangentSpace I₁ x) :
    mfderiv I₁ I₂ f x
        (g₁.leviCivitaConnection.derivCurvatureTensor g₁.leviCivitaConnection x v u w s) =
      g₂.leviCivitaConnection.derivCurvatureTensor g₂.leviCivitaConnection (f x)
        (mfderiv I₁ I₂ f x v) (mfderiv I₁ I₂ f x u)
        (mfderiv I₁ I₂ f x w) (mfderiv I₁ I₂ f x s) := by
  let df := mfderiv I₁ I₂ f
  let pb := VectorField.mpullback I₁ I₂ f
  have extSec (q : TangentSpace I₁ x) :
      ∃ X : Π y : M₂, TangentSpace I₂ y,
        CMDiff ∞ (fun y ↦ TotalSpace.mk' E₂ y (X y)) ∧
        CMDiff ∞ (fun y ↦ TotalSpace.mk' E₁ y (pb X y)) ∧
        X (f x) = df x q ∧ pb X x = q := by
    obtain ⟨X, hX, hXq⟩ := exists_contMDiff_section_eq I₂ E₂ ∞ (df x q)
    refine ⟨X, hX, hX.mpullback_vectorField hf.contMDiff hf.isInvertible_mfderiv (by simp),
      hXq, ?_⟩
    dsimp only [pb]
    rw [VectorField.mpullback_apply, hXq, (hf.isInvertible_mfderiv x).inverse_apply_self]
  let c₁ := g₁.leviCivitaConnection; let c₂ := g₂.leviCivitaConnection
  have h₁ := g₁.isLeviCivitaConnection_leviCivitaConnection
  have h₂ := g₂.isLeviCivitaConnection_leviCivitaConnection
  obtain ⟨Y, hY, hY', hYu, hxY⟩ := extSec u
  obtain ⟨Z, hZ, hZ', hZw, hxZ⟩ := extSec w
  obtain ⟨W, hW, hW', hWs, hxW⟩ := extSec s
  have hR := c₂.contMDiff_curvatureOperator hY hZ hW
  have hcurv_pb : curvatureOperator c₁ (pb Y) (pb Z) (pb W) =
      pb (curvatureOperator c₂ Y Z W) := funext fun y ↦ by
    apply (hf.isInvertible_mfderiv y).injective
    dsimp only [pb]
    rw [← c₁.curvatureTensor_apply y hY' hZ' hW',
      isLocalIsometry_mfderiv_curvatureTensor hf y,
      hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback,
      hf.mfderiv_apply_mpullback, ← c₂.curvatureTensor_apply (f y) hY hZ hW]
  rw [← hYu, ← hZw, ← hWs, derivCurvatureTensor_apply _ _ (f x) _ hY hZ hW,
    ← hxY, ← hxZ, ← hxW, derivCurvatureTensor_apply _ _ x v hY' hZ' hW', hcurv_pb]
  have hR_md : MDiffAt (T% (curvatureOperator g₂.leviCivitaConnection Y Z W)) (f x) := by
    simpa only [c₂] using (hR (f x)).mdifferentiableAt (by simp)
  dsimp only [pb, c₁, c₂]
  rw [map_sub, map_sub, map_sub,
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection h₁ h₂ hR_md,
    isLocalIsometry_mfderiv_curvatureTensor hf x,
    isLocalIsometry_mfderiv_curvatureTensor hf x,
    isLocalIsometry_mfderiv_curvatureTensor hf x,
    hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback,
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection h₁ h₂
      ((hY (f x)).mdifferentiableAt (by simp)),
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection h₁ h₂
      ((hZ (f x)).mdifferentiableAt (by simp)),
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection h₁ h₂
      ((hW (f x)).mdifferentiableAt (by simp))]

private lemma riemannTensor_normalChart_eq [I.Boundaryless] [T2Space M]
    (c : NormalChart g p e) (u r w : F) :
    g.riemannTensor g.leviCivitaConnection p (e u) (e r) (e r) (e w) =
      -(3 / 2 : ℝ) * fderiv ℝ (fderiv ℝ c.metricAt) 0 r r u w := by
  let tr := trivializationAt F (TangentSpace 𝓘(ℝ, F)) c.zeroPt
  let v (q : F) := tr.symm c.zeroPt q
  have hv_map (q : F) :
      (mfderiv 𝓘(ℝ, F) I (Subtype.val ∘ c.toDiffeomorph) c.zeroPt (v q) : E) = (e q : E) := by
    have htr : v q = (tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) c.zeroPt).symm
        ((NormedSpace.fromTangentSpace (0 : F)).symm q) :=
      c.symm_trivializationAt_ballOpens c.zeroPt q
    rw [htr]
    exact c.mfderiv_val_comp_toDiffeomorph_zero q
  have hfp : (Subtype.val ∘ c.toDiffeomorph) c.zeroPt = p := c.toDiffeomorph_zero
  have hiso := c.isLocalIsometry_val_comp_toDiffeomorph
  have hrm : g.riemannTensor g.leviCivitaConnection p (e u) (e r) (e r) (e w) =
      c.pullbackMetric c.zeroPt
        (c.pullbackMetric.leviCivitaConnection.curvatureTensor c.zeroPt (v u) (v r) (v r))
        (v w) := by
    have hnat := isLocalIsometry_mfderiv_curvatureTensor hiso c.zeroPt (v u) (v r) (v r)
    have h_eq : ∀ (x : M) (hx : x = p)
        (a₁ a₂ a₃ a₄ : TangentSpace I x) (b₁ b₂ b₃ b₄ : TangentSpace I p),
        (a₁ : E) = (b₁ : E) → (a₂ : E) = (b₂ : E) → (a₃ : E) = (b₃ : E) → (a₄ : E) = (b₄ : E) →
        g x (g.leviCivitaConnection.curvatureTensor x a₁ a₂ a₃) a₄ =
          g p (g.leviCivitaConnection.curvatureTensor p b₁ b₂ b₃) b₄ := by
      rintro x rfl a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ h₁ h₂ h₃ h₄
      have e₁ : a₁ = b₁ := h₁; have e₂ : a₂ = b₂ := h₂; have e₃ : a₃ = b₃ := h₃
      have e₄ : a₄ = b₄ := h₄; rw [e₁, e₂, e₃, e₄]
    rw [g.riemannTensor_apply, ← hiso.apply_mfderiv c.zeroPt _ (v w), hnat]
    exact (h_eq _ hfp _ _ _ _ (e u) (e r) (e r) (e w)
      (hv_map u) (hv_map r) (hv_map r) (hv_map w)).symm
  rw [hrm, c.curvatureTensor_pullbackMetric_zero u r r]
  have hmet (q₁ q₂ : F) : c.pullbackMetric c.zeroPt (v q₁) (v q₂) = c.metricAt 0 q₁ q₂ := by
    have htr (q : F) : v q = (tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) c.zeroPt).symm
        ((NormedSpace.fromTangentSpace (0 : F)).symm q) :=
      c.symm_trivializationAt_ballOpens c.zeroPt q
    rw [htr q₁, htr q₂, ← c.metricAt_eq_pullbackMetric (Metric.mem_ball_self c.radius_pos)]
  rw [hmet _ w, map_sub, sub_apply, c.fderiv_christoffelSecondKind_apply u r r w,
    c.fderiv_christoffelSecondKind_apply r u r w]
  have h0 : (0 : F) ∈ Metric.ball (0 : F) c.radius := Metric.mem_ball_self c.radius_pos
  have hc2 : fderiv ℝ (fderiv ℝ c.metricAt) 0 r u r w =
      fderiv ℝ (fderiv ℝ c.metricAt) 0 u r r w := by
    rw [((c.contDiffAt_metricAt h0).isSymmSndFDerivAt (by simp)).eq r u]
  have hc3 : fderiv ℝ (fderiv ℝ c.metricAt) 0 r w r u =
      fderiv ℝ (fderiv ℝ c.metricAt) 0 r w u r :=
    c.fderiv_fderiv_metricAt_apply_comm h0 r w r u
  have hcy1 := c.fderiv_fderiv_metricAt_zero_cyclic r u r w
  have hcy2 := c.fderiv_fderiv_metricAt_zero_cyclic r w r u
  have hcd := c.contDiffAt_metricAt h0
  have hs_sym (a b p₁ p₂ : F) :
      fderiv ℝ (fderiv ℝ c.metricAt) 0 a b p₁ p₂ =
        fderiv ℝ (fderiv ℝ c.metricAt) 0 a b p₂ p₁ :=
    c.fderiv_fderiv_metricAt_apply_comm h0 a b p₁ p₂
  have hs_ab (a b : F) :
      fderiv ℝ (fderiv ℝ c.metricAt) 0 a b = fderiv ℝ (fderiv ℝ c.metricAt) 0 b a :=
    (hcd.isSymmSndFDerivAt (by simp)).eq a b
  have hcy_uw := c.fderiv_fderiv_metricAt_zero_cyclic u w r r
  have h_1 : fderiv ℝ (fderiv ℝ c.metricAt) 0 w r u r =
      fderiv ℝ (fderiv ℝ c.metricAt) 0 r w u r := by rw [hs_ab w r]
  have h_2 : fderiv ℝ (fderiv ℝ c.metricAt) 0 r u w r =
      fderiv ℝ (fderiv ℝ c.metricAt) 0 r u r w := hs_sym r u w r
  have h_a : fderiv ℝ (fderiv ℝ c.metricAt) 0 w r r u =
      fderiv ℝ (fderiv ℝ c.metricAt) 0 r w u r := by rw [hs_ab w r, hs_sym r w r u]
  have h_b : fderiv ℝ (fderiv ℝ c.metricAt) 0 r w r u =
      fderiv ℝ (fderiv ℝ c.metricAt) 0 r w u r := hs_sym r w r u
  have h_c : fderiv ℝ (fderiv ℝ c.metricAt) 0 r r w u =
      fderiv ℝ (fderiv ℝ c.metricAt) 0 r r u w := hs_sym r r w u
  linarith

/-- **Quadratic normal-coordinate jet of the metric.** At the origin `0 : F`,
`(1 / 2) * D²G_0(r, r)(u, w) = -(1 / 3) * Rm_0(e u, e r, e r, e w)`. -/
theorem fderiv_fderiv_metricAt_zero [I.Boundaryless] [T2Space M]
    (c : NormalChart g p e) (r u w : F) :
    (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ c.metricAt) 0 r r u w =
      -(1 / 3 : ℝ) * g.riemannTensor g.leviCivitaConnection p (e u) (e r) (e r) (e w) := by
  rw [c.riemannTensor_normalChart_eq u r w]; ring

private lemma deriv_fderiv_christoffelSecondKind_apply [I.Boundaryless] [T2Space M]
    (c : NormalChart g p e) (r a q v w : F) :
    c.metricAt 0 (fderiv ℝ (fderiv ℝ (christoffelSecondKind c.metricAt)) 0 r a q v) w =
      (1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) 0 r a q v w +
        fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) 0 r a v q w -
        fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) 0 r a w q v) := by
  have h0 : (0 : F) ∈ Metric.ball (0 : F) c.radius := Metric.mem_ball_self c.radius_pos
  have hcd := c.contDiffAt_metricAt h0
  have hev_dg : ∀ᶠ z in 𝓝 (0 : F), DifferentiableAt ℝ c.metricAt z :=
    eventually_of_mem (Metric.isOpen_ball.mem_nhds h0) fun z hz ↦
      (c.contDiffAt_metricAt hz).differentiableAt (by simp)
  have hΓcd : ContDiffAt ℝ ∞ (christoffelSecondKind c.metricAt) 0 :=
    contDiffAt_christoffelSecondKind hcd (by simp) (c.nondegenerate_metricAt h0)
  have hΓ_ev : ∀ᶠ y in 𝓝 (0 : F),
      c.metricAt y (christoffelSecondKind c.metricAt y q v) w =
        2⁻¹ * (fderiv ℝ (fun y' ↦ c.metricAt y' v w) y q +
          fderiv ℝ (fun y' ↦ c.metricAt y' q w) y v -
          fderiv ℝ (fun y' ↦ c.metricAt y' q v) y w) :=
    eventuallyEq_apply_christoffelSecondKind hev_dg (c.nondegenerate_metricAt h0) q v w
  have hD2G_diff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) 0 :=
    ((hcd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)
  have hDG_ev : ∀ᶠ y in 𝓝 (0 : F), DifferentiableAt ℝ (fderiv ℝ c.metricAt) y :=
    eventually_of_mem (Metric.isOpen_ball.mem_nhds h0) fun y hy ↦
      ((c.contDiffAt_metricAt hy).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hΓ_ev_diff : ∀ᶠ y in 𝓝 (0 : F), DifferentiableAt ℝ (christoffelSecondKind c.metricAt) y :=
    eventually_of_mem (Metric.isOpen_ball.mem_nhds h0) fun y hy ↦
      (show ContDiffAt ℝ ∞ (christoffelSecondKind c.metricAt) y from
        contDiffAt_christoffelSecondKind (c.contDiffAt_metricAt hy) (by simp)
          (c.nondegenerate_metricAt hy)).differentiableAt (by simp)
  have hΓ_diff : DifferentiableAt ℝ (christoffelSecondKind c.metricAt) 0 :=
    hΓcd.differentiableAt (by simp)
  have hDΓ_diff : DifferentiableAt ℝ (fderiv ℝ (christoffelSecondKind c.metricAt)) 0 :=
    (hΓcd.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hG_diff : DifferentiableAt ℝ c.metricAt 0 := hcd.differentiableAt (by simp)
  let Φ (y : F) : F →L[ℝ] ℝ :=
    fderiv ℝ (fun z : F ↦ c.metricAt z (christoffelSecondKind c.metricAt z q v) w) y
  let Ψ (y : F) : F →L[ℝ] ℝ :=
    (c.metricAt y).flip w |>.comp (fderiv ℝ (fun z ↦ christoffelSecondKind c.metricAt z q v) y)
  have hΦ_eq : Φ =ᶠ[𝓝 (0 : F)] fun y ↦
      (((fderiv ℝ c.metricAt y).flip (christoffelSecondKind c.metricAt y q v)).flip w) + Ψ y := by
    filter_upwards [hev_dg, hΓ_ev_diff] with y hyg hyΓ
    have hd1 := (hyg.hasFDerivAt.clm_apply
      ((hyΓ.hasFDerivAt.clm_apply (hasFDerivAt_const q y)).clm_apply
        (hasFDerivAt_const v y))).clm_apply (hasFDerivAt_const w y)
    rw [show Φ y = _ from hd1.fderiv]
    ext d
    simp only [Ψ, ContinuousLinearMap.comp_zero, zero_add, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      fderiv_clm_apply_const_apply₂ hyΓ]
    ring
  have hzero_term : HasFDerivAt
      (fun y ↦ (((fderiv ℝ c.metricAt y).flip (christoffelSecondKind c.metricAt y q v)).flip w))
      (0 : F →L[ℝ] F →L[ℝ] ℝ) 0 := by
    let evalW₀ : (F →L[ℝ] F →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] ℝ) :=
      ContinuousLinearMap.compL ℝ F (F →L[ℝ] ℝ) ℝ (ContinuousLinearMap.apply ℝ ℝ w)
    let L_ew : (F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] F →L[ℝ] ℝ) :=
      ContinuousLinearMap.compL ℝ F (F →L[ℝ] F →L[ℝ] ℝ) (F →L[ℝ] ℝ) evalW₀
    let flipOuter : (F →L[ℝ] F →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] F →L[ℝ] ℝ) :=
      (ContinuousLinearMap.flipₗᵢ ℝ F F ℝ).toContinuousLinearEquiv.toContinuousLinearMap
    let P (y : F) : F →L[ℝ] F →L[ℝ] ℝ := (flipOuter.comp L_ew) (fderiv ℝ c.metricAt y)
    have hDG_0_diff : DifferentiableAt ℝ (fderiv ℝ c.metricAt) 0 :=
      (hcd.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have hP_diff : DifferentiableAt ℝ P 0 :=
      (flipOuter.comp L_ew).differentiableAt.comp 0 hDG_0_diff
    have h1 := hP_diff.hasFDerivAt.clm_apply
      ((hΓ_diff.hasFDerivAt.clm_apply (hasFDerivAt_const q 0)).clm_apply
        (hasFDerivAt_const v 0))
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ ?_)
    simp [P, evalW₀, L_ew, flipOuter, c.fderiv_metricAt_zero, c.christoffelSecondKind_zero]
  have hΨ_deriv : HasFDerivAt Ψ
      ((ContinuousLinearMap.compL ℝ F F ℝ ((c.metricAt 0).flip w)).comp
        (fderiv ℝ (fderiv ℝ (fun z : F ↦ christoffelSecondKind c.metricAt z q v)) 0)) 0 := by
    have hG_fl : HasFDerivAt (fun y : F ↦ (c.metricAt y).flip w) (0 : F →L[ℝ] F →L[ℝ] ℝ) 0 := by
      have hg := (ContinuousLinearMap.flipₗᵢ ℝ F F ℝ).toContinuousLinearEquiv.toContinuousLinearMap
        |>.hasFDerivAt.comp 0 hG_diff.hasFDerivAt
      have hg2 := hg.clm_apply (hasFDerivAt_const w 0)
      refine hg2.congr_fderiv (ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ ?_)
      simp [c.fderiv_metricAt_zero]
    have hΓ_2 :
        DifferentiableAt ℝ (fderiv ℝ fun z : F ↦ christoffelSecondKind c.metricAt z q v) 0 :=
      (((hΓcd.clm_apply contDiffAt_const).clm_apply contDiffAt_const).fderiv_right
        (m := ∞) (by simp)).differentiableAt (by simp)
    have h2 := hG_fl.clm_comp hΓ_2.hasFDerivAt
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ ?_)
    simp
  have hL_fderiv : fderiv ℝ Φ 0 r a =
      c.metricAt 0 (fderiv ℝ (fderiv ℝ (christoffelSecondKind c.metricAt)) 0 r a q v) w := by
    rw [(hzero_term.add hΨ_deriv).congr_of_eventuallyEq hΦ_eq |>.fderiv]
    simp only [zero_add, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply]
    rw [fderiv_fderiv_clm_apply_const_apply₂ hΓ_ev_diff hDΓ_diff q v r a]
  let eval₃ (d p₁ p₂ : F) : (F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.apply ℝ ℝ p₂).comp
      (ContinuousLinearMap.apply ℝ (F →L[ℝ] ℝ) p₁)).comp
      (ContinuousLinearMap.apply ℝ (F →L[ℝ] F →L[ℝ] ℝ) d)
  let L_rhs : (F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (2⁻¹ : ℝ) • (eval₃ q v w + eval₃ v q w - eval₃ w q v)
  have hR_val : (fun y : F ↦ c.metricAt y (christoffelSecondKind c.metricAt y q v) w) =ᶠ[𝓝 0]
      fun y : F ↦ L_rhs (fderiv ℝ c.metricAt y) := by
    filter_upwards [hΓ_ev, hev_dg] with y hy hyg
    rw [hy]
    simp only [L_rhs, eval₃, smul_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul, fderiv_clm_apply_const_apply₂ hyg]
  have hR_eq : Φ =ᶠ[𝓝 (0 : F)] fderiv ℝ (fun y : F ↦ L_rhs (fderiv ℝ c.metricAt y)) :=
    hR_val.eventuallyEq_nhds.mono fun _ hy ↦ hy.fderiv_eq
  rw [← hL_fderiv, hR_eq.fderiv_eq, fderiv_fderiv_comp_clm L_rhs hD2G_diff hDG_ev r a]
  simp only [L_rhs, eval₃, smul_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul]
  ring

private def radialCurvatureCoord (c : NormalChart g p e) (u r z : F) : F :=
  fderiv ℝ (christoffelSecondKind c.metricAt) z u r r -
    fderiv ℝ (christoffelSecondKind c.metricAt) z r u r +
    christoffelSecondKind c.metricAt z u (christoffelSecondKind c.metricAt z r r) -
    christoffelSecondKind c.metricAt z r (christoffelSecondKind c.metricAt z u r)

private lemma curvatureOperator_ballOpens_eq_radialCurvatureCoord
    (c : NormalChart g p e) (u r : F) (y : c.ballOpens) :
    curvatureOperator c.pullbackMetric.leviCivitaConnection
        (fun z : c.ballOpens ↦
          (trivializationAt F (TangentSpace 𝓘(ℝ, F)) c.zeroPt).symm z u)
        (fun z : c.ballOpens ↦
          (trivializationAt F (TangentSpace 𝓘(ℝ, F)) c.zeroPt).symm z r)
        (fun z : c.ballOpens ↦
          (trivializationAt F (TangentSpace 𝓘(ℝ, F)) c.zeroPt).symm z r) y =
      (trivializationAt F (TangentSpace 𝓘(ℝ, F)) c.zeroPt).symm y
        (c.radialCurvatureCoord u r (y : F)) := by
  let tr := trivializationAt F (TangentSpace 𝓘(ℝ, F)) c.zeroPt
  let cov := c.pullbackMetric.leviCivitaConnection
  let X (q : F) : Π z : c.ballOpens, TangentSpace 𝓘(ℝ, F) z := fun z ↦ tr.symm z q
  have hX (q : F) : CMDiff ∞ (T% (X q)) :=
    contMDiffOn_univ.mp (c.baseSet_ballOpens_eq_univ ▸ contMDiffOn_symm_baseSet q)
  let Γ_F := christoffelSecondKind c.metricAt
  have hΓ_cd : ContDiffOn ℝ ∞ Γ_F (Metric.ball (0 : F) c.radius) :=
    contDiffOn_christoffelSecondKind Metric.isOpen_ball c.contDiffOn_metricAt (by simp)
      fun _ hz ↦ c.nondegenerate_metricAt hz
  have hy_src : y ∈ (extChartAt 𝓘(ℝ, F) c.zeroPt).source := by
    rw [← c.extChartAt_ballOpens_eq y]; exact mem_extChartAt_source y
  have hcurv := cov.curvatureTensor_symm_trivializationAt (Module.finBasis ℝ F) c.zeroPt
    hy_src u r r
  have hΓ_y (p₁ p₂ : F) :
      christoffelMap (Module.finBasis ℝ F) (cov.isCovariantDerivativeOn (s := tr.baseSet))
        y p₁ p₂ = Γ_F (y : F) p₂ p₁ :=
    c.christoffelMap_ballOpens_eq y p₁ p₂
  have hev : christoffelMap (Module.finBasis ℝ F)
      (cov.isCovariantDerivativeOn (s := tr.baseSet)) =ᶠ[𝓝 y]
      fun z : c.ballOpens ↦ (Γ_F (z : F)).flip := by
    filter_upwards with z; ext p₁ p₂; exact c.christoffelMap_ballOpens_eq z p₁ p₂
  have hΓ_diff : DifferentiableAt ℝ Γ_F (y : F) :=
    (hΓ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds y.2)).differentiableAt (by simp)
  let flipL : (F →L[ℝ] F →L[ℝ] F) →L[ℝ] (F →L[ℝ] F →L[ℝ] F) :=
    (ContinuousLinearMap.flipₗᵢ ℝ F F F).toContinuousLinearEquiv.toContinuousLinearMap
  have hflip : DifferentiableAt ℝ (fun z : F ↦ (Γ_F z).flip) (y : F) :=
    flipL.differentiableAt.comp (y : F) hΓ_diff
  have hsub : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, F →L[ℝ] F →L[ℝ] F)
      (fun z : c.ballOpens ↦ (Γ_F (z : F)).flip) y
      ((fderiv ℝ (fun z : F ↦ (Γ_F z).flip) (y : F)).comp
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : c.ballOpens → F) y)) :=
    hflip.hasFDerivAt.hasMFDerivAt.comp y
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)).hasMFDerivAt
  have hmvf (d₁ d₂ : F) :
      mvfderiv 𝓘(ℝ, F)
        (christoffelMap (Module.finBasis ℝ F) (cov.isCovariantDerivativeOn (s := tr.baseSet)))
        y (tr.symm y d₁) r d₂ = fderiv ℝ Γ_F (y : F) d₁ d₂ r := by
    rw [mvfderiv, hev.mfderiv_eq, hsub.mfderiv]
    simp only [ContinuousLinearMap.comp_apply, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
    change fderiv ℝ (fun z : F ↦ flipL (Γ_F z)) (y : F)
        ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) y) (tr.symm y d₁)) r d₂ = _
    have ht1 : (tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) y) (tr.symm y d₁) = d₁ := by
      rw [c.symm_trivializationAt_ballOpens, ContinuousLinearEquiv.apply_symm_apply,
        NormedSpace.fromTangentSpace_symm_apply]
    rw [ht1, show fderiv ℝ (fun z : F ↦ flipL (Γ_F z)) (y : F) =
        flipL.comp (fderiv ℝ Γ_F (y : F)) from
      (flipL.hasFDerivAt.comp (y : F) hΓ_diff.hasFDerivAt).fderiv]
    rfl
  rw [← cov.curvatureTensor_apply y (hX u) (hX r) (hX r)]
  change cov.curvatureTensor y (tr.symm y u) (tr.symm y r) (tr.symm y r) = _
  rw [hcurv, hmvf u r, hmvf r u, hΓ_y r r, hΓ_y (Γ_F (y : F) r r) u,
    hΓ_y r u, hΓ_y (Γ_F (y : F) u r) r]
  rfl

private lemma differentiableAt_radialCurvatureCoord_zero (c : NormalChart g p e) (u r : F) :
    DifferentiableAt ℝ (c.radialCurvatureCoord u r) 0 := by
  have h0_mem : (0 : F) ∈ Metric.ball (0 : F) c.radius := Metric.mem_ball_self c.radius_pos
  have hΓ_0_cd : ContDiffAt ℝ ∞ (christoffelSecondKind c.metricAt) 0 :=
    contDiffAt_christoffelSecondKind (c.contDiffAt_metricAt h0_mem) (by simp)
      (c.nondegenerate_metricAt h0_mem)
  have hDΓ_0_diff : DifferentiableAt ℝ (fderiv ℝ (christoffelSecondKind c.metricAt)) 0 :=
    (hΓ_0_cd.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hΓ_0_diff : DifferentiableAt ℝ (christoffelSecondKind c.metricAt) 0 :=
    hΓ_0_cd.differentiableAt (by simp)
  have hL₁ : DifferentiableAt ℝ
      (fun z ↦ fderiv ℝ (christoffelSecondKind c.metricAt) z u r r) 0 :=
    ((hDΓ_0_diff.clm_apply (differentiableAt_const u)).clm_apply
      (differentiableAt_const r)).clm_apply (differentiableAt_const r)
  have hL₂ : DifferentiableAt ℝ
      (fun z ↦ fderiv ℝ (christoffelSecondKind c.metricAt) z r u r) 0 :=
    ((hDΓ_0_diff.clm_apply (differentiableAt_const r)).clm_apply
      (differentiableAt_const u)).clm_apply (differentiableAt_const r)
  have hQ (a₁ a₂ a₃ : F) :
      DifferentiableAt ℝ (fun z ↦ christoffelSecondKind c.metricAt z a₁
        (christoffelSecondKind c.metricAt z a₂ a₃)) 0 :=
    (hΓ_0_diff.clm_apply (differentiableAt_const a₁)).clm_apply
      ((hΓ_0_diff.clm_apply (differentiableAt_const a₂)).clm_apply (differentiableAt_const a₃))
  exact ((hL₁.sub hL₂).add (hQ u r r)).sub (hQ r u r)

private lemma fderiv_radialCurvatureCoord_zero [I.Boundaryless] [T2Space M]
    (c : NormalChart g p e) (u r : F) :
    fderiv ℝ (c.radialCurvatureCoord u r) 0 r =
      fderiv ℝ (fderiv ℝ (christoffelSecondKind c.metricAt)) 0 r u r r -
        fderiv ℝ (fderiv ℝ (christoffelSecondKind c.metricAt)) 0 r r u r := by
  have h0_mem : (0 : F) ∈ Metric.ball (0 : F) c.radius := Metric.mem_ball_self c.radius_pos
  have hΓ_0_cd : ContDiffAt ℝ ∞ (christoffelSecondKind c.metricAt) 0 :=
    contDiffAt_christoffelSecondKind (c.contDiffAt_metricAt h0_mem) (by simp)
      (c.nondegenerate_metricAt h0_mem)
  have hDΓ_0_diff : DifferentiableAt ℝ (fderiv ℝ (christoffelSecondKind c.metricAt)) 0 :=
    (hΓ_0_cd.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hΓ_0_diff : DifferentiableAt ℝ (christoffelSecondKind c.metricAt) 0 :=
    hΓ_0_cd.differentiableAt (by simp)
  have hL (p₁ p₂ p₃ : F) :
      HasFDerivAt (fun z ↦ fderiv ℝ (christoffelSecondKind c.metricAt) z p₁ p₂ p₃)
        (((ContinuousLinearMap.apply ℝ F p₃).comp
          (ContinuousLinearMap.apply ℝ (F →L[ℝ] F) p₂)).comp
          (ContinuousLinearMap.apply ℝ (F →L[ℝ] F →L[ℝ] F) p₁) |>.comp
          (fderiv ℝ (fderiv ℝ (christoffelSecondKind c.metricAt)) 0)) 0 :=
    (((hDΓ_0_diff.hasFDerivAt.clm_apply (hasFDerivAt_const p₁ 0)).clm_apply
      (hasFDerivAt_const p₂ 0)).clm_apply (hasFDerivAt_const p₃ 0)).congr_fderiv
        (ContinuousLinearMap.ext fun z ↦ by simp)
  have hQ (a₁ a₂ a₃ : F) :
      HasFDerivAt (fun z ↦ christoffelSecondKind c.metricAt z a₁
        (christoffelSecondKind c.metricAt z a₂ a₃)) (0 : F →L[ℝ] F) 0 := by
    have ha := (hΓ_0_diff.hasFDerivAt.clm_apply (hasFDerivAt_const a₁ 0)).clm_apply
      ((hΓ_0_diff.hasFDerivAt.clm_apply (hasFDerivAt_const a₂ 0)).clm_apply
        (hasFDerivAt_const a₃ 0))
    refine ha.congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
    simp [c.christoffelSecondKind_zero]
  have hR_fd := ((((hL u r r).sub (hL r u r)).add (hQ u r r)).sub
    (hQ r u r)).congr_of_eventuallyEq (f := c.radialCurvatureCoord u r)
    (Eventually.of_forall fun _ ↦ rfl)
  rw [hR_fd.fderiv]
  simp

private lemma derivCurvatureTensor_normalChart_eq [I.Boundaryless] [T2Space M]
    (c : NormalChart g p e) (r u w : F) :
    g p (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection p
        (e r) (e u) (e r) (e r)) (e w) =
      -fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) 0 r r r u w := by
  let tr := trivializationAt F (TangentSpace 𝓘(ℝ, F)) c.zeroPt
  let cov := c.pullbackMetric.leviCivitaConnection
  let v (q : F) : TangentSpace 𝓘(ℝ, F) c.zeroPt := tr.symm c.zeroPt q
  have hv_map (q : F) :
      (mfderiv 𝓘(ℝ, F) I (Subtype.val ∘ c.toDiffeomorph) c.zeroPt (v q) : E) = (e q : E) := by
    have htr : v q = (tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) c.zeroPt).symm
        ((NormedSpace.fromTangentSpace (0 : F)).symm q) :=
      c.symm_trivializationAt_ballOpens c.zeroPt q
    rw [htr]; exact c.mfderiv_val_comp_toDiffeomorph_zero q
  have hfp : (Subtype.val ∘ c.toDiffeomorph) c.zeroPt = p := c.toDiffeomorph_zero
  have hiso := c.isLocalIsometry_val_comp_toDiffeomorph
  have hnat_pair : g p (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection p
      (e r) (e u) (e r) (e r)) (e w) =
      c.pullbackMetric c.zeroPt (cov.derivCurvatureTensor cov c.zeroPt (v r) (v u) (v r) (v r))
        (v w) := by
    have hnat := isLocalIsometry_mfderiv_derivCurvatureTensor hiso c.zeroPt (v r) (v u) (v r) (v r)
    have h_eq : ∀ (x : M) (hx : x = p)
        (a₁ a₂ a₃ a₄ a₅ : TangentSpace I x) (b₁ b₂ b₃ b₄ b₅ : TangentSpace I p),
        (a₁ : E) = (b₁ : E) → (a₂ : E) = (b₂ : E) → (a₃ : E) = (b₃ : E) →
        (a₄ : E) = (b₄ : E) → (a₅ : E) = (b₅ : E) →
        g x (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection x a₁ a₂ a₃ a₄) a₅ =
          g p (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection p
            b₁ b₂ b₃ b₄) b₅ := by
      rintro x rfl a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ h₁ h₂ h₃ h₄ h₅
      have e₁ : a₁ = b₁ := h₁; have e₂ : a₂ = b₂ := h₂; have e₃ : a₃ = b₃ := h₃
      have e₄ : a₄ = b₄ := h₄; have e₅ : a₅ = b₅ := h₅
      rw [e₁, e₂, e₃, e₄, e₅]
    rw [← hiso.apply_mfderiv c.zeroPt _ (v w), hnat]
    exact (h_eq _ hfp _ _ _ _ _ (e r) (e u) (e r) (e r) (e w)
      (hv_map r) (hv_map u) (hv_map r) (hv_map r) (hv_map w)).symm
  let X (q : F) : Π y : c.ballOpens, TangentSpace 𝓘(ℝ, F) y := fun y ↦ tr.symm y q
  have hX (q : F) : CMDiff ∞ (T% (X q)) :=
    contMDiffOn_univ.mp (c.baseSet_ballOpens_eq_univ ▸ contMDiffOn_symm_baseSet q)
  have hcov_zero (q₁ q₂ : F) : cov (X q₁) c.zeroPt (X q₂ c.zeroPt) = 0 := by
    rw [covariantDerivative_symm_apply_symm (Module.finBasis ℝ F)
      (cov.isCovariantDerivativeOn (s := tr.baseSet)) (c.mem_baseSet_ballOpens c.zeroPt) q₁ q₂,
      c.christoffelMap_ballOpens_eq c.zeroPt q₁ q₂]
    change tr.symm c.zeroPt (christoffelSecondKind c.metricAt 0 q₂ q₁) = 0
    rw [c.christoffelSecondKind_zero]
    simp only [zero_apply]
    change (trivializationAt F (TangentSpace 𝓘(ℝ, F)) c.zeroPt).symm c.zeroPt 0 = 0
    rw [c.symm_trivializationAt_ballOpens]
    simp
  have hdR := cov.derivCurvatureTensor_apply cov c.zeroPt (v r) (hX u) (hX r) (hX r)
  change cov.derivCurvatureTensor cov c.zeroPt (X r c.zeroPt) (X u c.zeroPt)
    (X r c.zeroPt) (X r c.zeroPt) = _ at hdR
  rw [hcov_zero u r, hcov_zero r r, map_zero, LinearMap.zero_apply, LinearMap.zero_apply,
    map_zero, LinearMap.zero_apply, map_zero, sub_zero, sub_zero, sub_zero] at hdR
  have hcomp_R : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, F)
      (fun y : c.ballOpens ↦ c.radialCurvatureCoord u r (y : F)) c.zeroPt
      ((fderiv ℝ (c.radialCurvatureCoord u r) 0).comp
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : c.ballOpens → F) c.zeroPt)) :=
    (c.differentiableAt_radialCurvatureCoord_zero u r).hasFDerivAt.hasMFDerivAt.comp c.zeroPt
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)).hasMFDerivAt
  have hcov_R : cov (curvatureOperator cov (X u) (X r) (X r)) c.zeroPt (X r c.zeroPt) =
      tr.symm c.zeroPt (fderiv ℝ (c.radialCurvatureCoord u r) 0 r) := by
    have hR_eq : curvatureOperator cov (X u) (X r) (X r) =
        fun y : c.ballOpens ↦ tr.symm y (c.radialCurvatureCoord u r (y : F)) :=
      funext (c.curvatureOperator_ballOpens_eq_radialCurvatureCoord u r)
    rw [hR_eq, covariantDerivative_symm_comp_apply_symm (Module.finBasis ℝ F)
      (cov.isCovariantDerivativeOn (s := tr.baseSet)) (c.mem_baseSet_ballOpens c.zeroPt)
      hcomp_R.mdifferentiableAt r, c.christoffelMap_ballOpens_eq c.zeroPt]
    have h0Γ : christoffelSecondKind c.metricAt (c.zeroPt : F) r
        (c.radialCurvatureCoord u r (c.zeroPt : F)) = 0 := by
      change christoffelSecondKind c.metricAt 0 r (c.radialCurvatureCoord u r 0) = 0
      simp [c.christoffelSecondKind_zero]
    rw [h0Γ, add_zero, mvfderiv, hcomp_R.mfderiv]
    simp only [mfderiv_subtype_val]
    have ht1 : (tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) c.zeroPt) (tr.symm c.zeroPt r) = r := by
      rw [c.symm_trivializationAt_ballOpens, ContinuousLinearEquiv.apply_symm_apply,
        NormedSpace.fromTangentSpace_symm_apply]
    change tr.symm c.zeroPt (fderiv ℝ (c.radialCurvatureCoord u r) 0
      ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) c.zeroPt) (tr.symm c.zeroPt r))) = _
    rw [ht1]
  have h0_mem : (0 : F) ∈ Metric.ball (0 : F) c.radius := Metric.mem_ball_self c.radius_pos
  have hmet (q₁ q₂ : F) : c.pullbackMetric c.zeroPt (v q₁) (v q₂) = c.metricAt 0 q₁ q₂ := by
    have htr (q : F) : v q = (tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) c.zeroPt).symm
        ((NormedSpace.fromTangentSpace (0 : F)).symm q) :=
      c.symm_trivializationAt_ballOpens c.zeroPt q
    rw [htr q₁, htr q₂, ← c.metricAt_eq_pullbackMetric h0_mem]
  rw [hnat_pair, hdR, hcov_R]
  change c.pullbackMetric c.zeroPt (v (fderiv ℝ (c.radialCurvatureCoord u r) 0 r)) (v w) = _
  rw [hmet, c.fderiv_radialCurvatureCoord_zero, map_sub, sub_apply,
    c.deriv_fderiv_christoffelSecondKind_apply r u r r w,
    c.deriv_fderiv_christoffelSecondKind_apply r r u r w]
  have hcy1 := c.fderiv_fderiv_fderiv_metricAt_zero_cyclic r r r u w
  have hcy2 := c.fderiv_fderiv_fderiv_metricAt_zero_cyclic r r w r u
  have hcy3 := c.fderiv_fderiv_fderiv_metricAt_zero_cyclic r r u w r
  have hs1 : fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) 0 r u r r w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) 0 r r u r w :=
    congrArg (fun Φ : F →L[ℝ] F →L[ℝ] ℝ ↦ Φ r w)
      (c.fderiv_fderiv_fderiv_metricAt_symm_23 h0_mem r u r)
  have hs2 : fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) 0 r r w u r =
      fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) 0 r r w r u :=
    c.fderiv_fderiv_fderiv_metricAt_apply_comm h0_mem r r w u r
  have hs3 : fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) 0 w r r r u =
      fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) 0 r r w r u := by
    rw [c.fderiv_fderiv_fderiv_metricAt_symm_12 h0_mem w r r,
      c.fderiv_fderiv_fderiv_metricAt_symm_23 h0_mem r w r]
  have hs4 : fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) 0 r r r w u =
      fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) 0 r r r u w :=
    c.fderiv_fderiv_fderiv_metricAt_apply_comm h0_mem r r r w u
  have hs5 : fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) 0 u r w r r =
      fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) 0 r u w r r := by
    rw [c.fderiv_fderiv_fderiv_metricAt_symm_12 h0_mem u r w]
  have hs6 : fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) 0 u r r w r =
      fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) 0 r r u r w := by
    rw [c.fderiv_fderiv_fderiv_metricAt_symm_12 h0_mem u r r,
      c.fderiv_fderiv_fderiv_metricAt_symm_23 h0_mem r u r,
      c.fderiv_fderiv_fderiv_metricAt_apply_comm h0_mem r r u w r]
  linarith

/-- **Cubic normal-coordinate jet of the metric.** At the origin `0 : F`,
`(1 / 6) * D³G_0(r, r, r)(u, w) = -(1 / 6) * g_p((∇_{e r} R)(e u, e r)(e r), e w)`. -/
theorem fderiv_fderiv_fderiv_metricAt_zero [I.Boundaryless] [T2Space M]
    (c : NormalChart g p e) (r u w : F) :
    (1 / 6 : ℝ) * fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) 0 r r r u w =
      -(1 / 6 : ℝ) * g p
        (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection p
          (e r) (e u) (e r) (e r))
        (e w) := by
  rw [c.derivCurvatureTensor_normalChart_eq r u w]; ring

/-- **Fourth-order Taylor remainder bound (cubic normal-coordinate metric jet).** There exist
`r₀ ∈ (0, c.radius)` and `C > 0` such that for all `r ∈ Metric.ball 0 r₀` and `u, w : F`,
`|G_r(u, w) - (G_0(u, w) - (1/3) Rm_0(u, r, r, w) - (1/6) (∇_r Rm)_0(u, r, r, w))|` is at
most `C ‖r‖^4 ‖u‖ ‖w‖`. -/
theorem exists_cubic_taylor_bound [I.Boundaryless] [T2Space M] (c : NormalChart g p e) :
    ∃ r₀ ∈ Ioo (0 : ℝ) c.radius, ∃ C > 0,
      ∀ r ∈ Metric.ball (0 : F) r₀, ∀ u w : F,
        |c.metricAt r u w - (c.metricAt 0 u w -
          (1 / 3 : ℝ) * g.riemannTensor g.leviCivitaConnection p (e u) (e r) (e r) (e w) -
          (1 / 6 : ℝ) * g p
            (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection p
              (e r) (e u) (e r) (e r))
            (e w))| ≤ C * ‖r‖ ^ 4 * ‖u‖ * ‖w‖ := by
  let r₀ : ℝ := c.radius / 2
  have hr₀_mem : r₀ ∈ Ioo (0 : ℝ) c.radius := ⟨half_pos c.radius_pos, half_lt_self c.radius_pos⟩
  have hK_sub : Metric.closedBall (0 : F) r₀ ⊆ Metric.ball (0 : F) c.radius :=
    Metric.closedBall_subset_ball (half_lt_self c.radius_pos)
  have hcont4 : ContinuousOn (iteratedFDeriv ℝ 4 c.metricAt) (Metric.closedBall (0 : F) r₀) :=
    (ContinuousOn.continuousOn_iteratedFDeriv c.contDiffOn_metricAt Metric.isOpen_ball
      (by simp)).mono hK_sub
  obtain ⟨M₄, hM₄⟩ := (isCompact_closedBall (0 : F) r₀).exists_bound_of_continuousOn hcont4
  let M : ℝ := max M₄ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  let C : ℝ := max (M / 24) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨r₀, hr₀_mem, C, hC_pos, fun r hr u w ↦ ?_⟩
  have hr_ball : r ∈ Metric.ball (0 : F) r₀ := hr
  rw [Metric.mem_ball, dist_zero_right] at hr_ball
  have hcd_seg : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (3 + 1) c.metricAt (0 + t • r) := fun t ht ↦ by
    have ht_ball : 0 + t • r ∈ Metric.closedBall (0 : F) r₀ := by
      rw [zero_add, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      exact (mul_le_mul ht.2 hr_ball.le (norm_nonneg r) zero_le_one).trans_eq (one_mul r₀)
    exact (c.contDiffOn_metricAt.contDiffAt (Metric.isOpen_ball.mem_nhds (hK_sub ht_ball))).of_le
      (by simp)
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv hcd_seg
  rw [zero_add] at htay
  have h0_mem : (0 : F) ∈ Metric.ball (0 : F) c.radius := Metric.mem_ball_self c.radius_pos
  have hcd0 := c.contDiffAt_metricAt h0_mem
  have hD2_diff : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 c.metricAt) 0 :=
    (hcd0.of_le (by simp : ((3 : ℕ) : WithTop ℕ∞) ≤ ∞)).differentiableAt_iteratedFDeriv
      (WithTop.coe_lt_coe.2 (by norm_num : ((2 : ℕ) : ℕ∞) < 3))
  have hD2_0_diff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) 0 :=
    ((hcd0.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)
  have hsum : (∑ k ∈ Finset.range 4,
      (Nat.factorial k : ℝ)⁻¹ • iteratedFDeriv ℝ k c.metricAt 0 (fun _ ↦ r)) u w =
      c.metricAt 0 u w -
        (1 / 3 : ℝ) * g.riemannTensor g.leviCivitaConnection p (e u) (e r) (e r) (e w) -
        (1 / 6 : ℝ) * g p
          (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection p
            (e r) (e u) (e r) (e r)) (e w) := by
    have hk0 : (iteratedFDeriv ℝ 0 c.metricAt 0 (fun _ ↦ r)) u w = c.metricAt 0 u w := by
      rw [iteratedFDeriv_zero_apply]
    have hk1 : (iteratedFDeriv ℝ 1 c.metricAt 0 (fun _ ↦ r)) u w = 0 := by
      rw [iteratedFDeriv_one_apply, c.fderiv_metricAt_zero, zero_apply, zero_apply, zero_apply]
    have hk2 : (iteratedFDeriv ℝ 2 c.metricAt 0 (fun _ ↦ r)) u w =
        fderiv ℝ (fderiv ℝ c.metricAt) 0 r r u w := by
      rw [iteratedFDeriv_two_apply]
    have hk3 : (iteratedFDeriv ℝ 3 c.metricAt 0 (fun _ ↦ r)) u w =
        fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) 0 r r r u w := by
      rw [iteratedFDeriv_succ_apply_left]
      have heq : (fun z ↦ iteratedFDeriv ℝ 2 c.metricAt z (Fin.tail fun _ : Fin 3 ↦ r)) =
          fun z ↦ fderiv ℝ (fderiv ℝ c.metricAt) z r r := funext fun z ↦ by
        rw [iteratedFDeriv_two_apply]; rfl
      have hL : fderiv ℝ (iteratedFDeriv ℝ 2 c.metricAt) 0 r (Fin.tail fun _ : Fin 3 ↦ r) =
          fderiv ℝ (fun z ↦ iteratedFDeriv ℝ 2 c.metricAt z (Fin.tail fun _ : Fin 3 ↦ r)) 0 r := by
        rw [← hD2_diff.iteratedFDeriv_succ_apply_left', iteratedFDeriv_succ_apply_left]
      rw [hL, heq, fderiv_clm_apply_const_apply₂ hD2_0_diff r r r]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat, smul_apply, add_apply, smul_eq_mul, hk0, hk1, hk2, hk3]
    have hfat3 : (Nat.factorial 3 : ℝ)⁻¹ = (1 / 6 : ℝ) := by norm_num
    have hfat2 : (2 : ℝ)⁻¹ = (1 / 2 : ℝ) := by norm_num
    rw [hfat3, hfat2, add_zero, c.fderiv_fderiv_metricAt_zero r u w,
      c.fderiv_fderiv_fderiv_metricAt_zero r u w]
    ring
  let Rem := (Nat.factorial 3 : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
    (1 - t) ^ 3 • iteratedFDeriv ℝ 4 c.metricAt (0 + t • r) (fun _ ↦ r)
  have hdiff_eq : c.metricAt r u w - (c.metricAt 0 u w -
      (1 / 3 : ℝ) * g.riemannTensor g.leviCivitaConnection p (e u) (e r) (e r) (e w) -
      (1 / 6 : ℝ) * g p
        (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection p
          (e r) (e u) (e r) (e r)) (e w)) = Rem u w := by
    rw [← hsum]
    have h1 := congrArg (fun Φ : F →L[ℝ] F →L[ℝ] ℝ ↦ Φ u w) htay
    simp only [add_apply, show (3 + 1 : ℕ) = 4 from rfl] at h1
    change c.metricAt r u w = _ + Rem u w at h1
    linarith
  have hbound_int : ∀ᵐ s ∂MeasureTheory.volume.restrict (Ioc (0 : ℝ) 1),
      ‖(1 - s) ^ 3 • iteratedFDeriv ℝ 4 c.metricAt (0 + s • r) (fun _ ↦ r)‖ ≤
        (M * ‖r‖ ^ 4) * (1 - s) ^ (3 : ℝ) := by
    refine (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
    have hs_mem : 0 + s • r ∈ Metric.closedBall (0 : F) r₀ := by
      rw [zero_add, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hs.1.le]
      exact (mul_le_mul hs.2 hr_ball.le (norm_nonneg r) zero_le_one).trans_eq (one_mul r₀)
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h1s 3)]
    have hnorm4 : ‖iteratedFDeriv ℝ 4 c.metricAt (0 + s • r) (fun _ ↦ r)‖ ≤ M * ‖r‖ ^ 4 := by
      calc ‖iteratedFDeriv ℝ 4 c.metricAt (0 + s • r) (fun _ ↦ r)‖
          ≤ ‖iteratedFDeriv ℝ 4 c.metricAt (0 + s • r)‖ * ∏ _i : Fin 4, ‖r‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ M * ‖r‖ ^ 4 := by
            rw [Finset.prod_const, Finset.card_fin]
            exact mul_le_mul_of_nonneg_right ((hM₄ _ hs_mem).trans (le_max_left _ _))
              (pow_nonneg (norm_nonneg r) 4)
    calc (1 - s) ^ 3 * ‖iteratedFDeriv ℝ 4 c.metricAt (0 + s • r) (fun _ ↦ r)‖
        ≤ (1 - s) ^ 3 * (M * ‖r‖ ^ 4) := mul_le_mul_of_nonneg_left hnorm4 (pow_nonneg h1s 3)
      _ = (M * ‖r‖ ^ 4) * (1 - s) ^ (3 : ℝ) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have hint_norm := TauCeti.intervalIntegral.norm_integral_le_of_norm_le_mul_sub_rpow_left
    (by norm_num : (-1 : ℝ) < 3) zero_le_one hbound_int
  have hRem_norm : ‖Rem‖ ≤ (M / 24) * ‖r‖ ^ 4 := by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial 3 : ℝ)⁻¹)]
    calc (Nat.factorial 3 : ℝ)⁻¹ * ‖∫ t in (0 : ℝ)..1,
            (1 - t) ^ 3 • iteratedFDeriv ℝ 4 c.metricAt (0 + t • r) (fun _ ↦ r)‖
        ≤ (Nat.factorial 3 : ℝ)⁻¹ * (M * ‖r‖ ^ 4 * ((1 - 0 : ℝ) ^ ((3 : ℝ) + 1) / (3 + 1))) :=
          mul_le_mul_of_nonneg_left hint_norm (by positivity)
      _ = (M / 24) * ‖r‖ ^ 4 := by norm_num; ring
  rw [hdiff_eq, ← Real.norm_eq_abs]
  calc ‖Rem u w‖ ≤ ‖Rem u‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖Rem‖ * ‖u‖) * ‖w‖ := mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _)
        (norm_nonneg w)
    _ ≤ ((M / 24) * ‖r‖ ^ 4 * ‖u‖) * ‖w‖ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRem_norm (norm_nonneg u))
          (norm_nonneg w)
    _ ≤ (C * ‖r‖ ^ 4 * ‖u‖) * ‖w‖ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg r) 4))
          (norm_nonneg u)) (norm_nonneg w)
    _ = C * ‖r‖ ^ 4 * ‖u‖ * ‖w‖ := by ring

section FlatWitnesses

/-- In a normal coordinate chart for a flat metric (`curvatureTensor = 0`), the quadratic and
cubic Taylor coefficients of `c.metricAt` at `0` both vanish. -/
theorem fderiv_fderiv_metricAt_zero_of_curvatureTensor_eq_zero [I.Boundaryless] [T2Space M]
    (c : NormalChart g p e) (hflat : ∀ x : M, g.leviCivitaConnection.curvatureTensor x = 0)
    (r u w : F) :
    fderiv ℝ (fderiv ℝ c.metricAt) 0 r r u w = 0 := by
  have h := c.fderiv_fderiv_metricAt_zero r u w
  simp only [riemannTensor_apply, hflat p, LinearMap.zero_apply, map_zero, zero_apply] at h
  linarith

/-- In a normal coordinate chart for a flat metric (`curvatureTensor = 0`), the cubic Taylor
coefficient of `c.metricAt` at `0` vanishes. -/
theorem fderiv_fderiv_fderiv_metricAt_zero_of_curvatureTensor_eq_zero [I.Boundaryless] [T2Space M]
    (c : NormalChart g p e) (hflat : ∀ x : M, g.leviCivitaConnection.curvatureTensor x = 0)
    (r u w : F) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) 0 r r r u w = 0 := by
  have h := c.fderiv_fderiv_fderiv_metricAt_zero r u w
  rw [g.leviCivitaConnection.derivCurvatureTensor_eq_zero_of_curvatureTensor_eq_zero
    g.leviCivitaConnection hflat p] at h
  simp only [LinearMap.zero_apply, zero_apply, map_zero] at h
  linarith

end FlatWitnesses

end MetricJet

section MinkowskiWitness

/-- **3D Minkowski normal-coordinate jet witness**: in any normal coordinate chart of
`(ℝ^{2,1}, minkowskiMetric3)`, the first, second, and third derivatives of `c.metricAt` at `0`
all vanish. -/
theorem minkowskiMetric3_normalChart_jet_witness (p : EuclideanSpace ℝ (Fin 3))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : F ≃L[ℝ] TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p)
    (c : NormalChart TauCeti.Manifold.minkowskiMetric3 p e) (r u w : F) :
    fderiv ℝ c.metricAt 0 = 0 ∧
      fderiv ℝ (fderiv ℝ c.metricAt) 0 r r u w = 0 ∧
      fderiv ℝ (fderiv ℝ (fderiv ℝ c.metricAt)) 0 r r r u w = 0 := by
  have hflat : ∀ x : EuclideanSpace ℝ (Fin 3),
      TauCeti.Manifold.minkowskiMetric3.leviCivitaConnection.curvatureTensor x = 0 := fun x ↦ by
    let m := TauCeti.Manifold.minkowskiMetric3
    have h0 : m.IsLeviCivitaConnection (CovariantDerivative.leviCivitaConnection
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :=
      ⟨isMetricCompatible_iff_derivBilinearTensor_eq_zero.2
        ((isParallelBilin_iff_derivBilinearTensor_eq_zero _ _).1
          minkowskiMetric3_parallelBilin_witnesses.1), torsion_leviCivitaConnection_eq_zero _⟩
    exact (m.leviCivitaConnection.curvatureTensor_congr (fun _ hσ y ↦
      ContinuousLinearMap.ext fun v ↦ m.isLeviCivitaConnection_leviCivitaConnection.uniqueness h0
        ((hσ y).mdifferentiableAt (by simp)) v) x).trans
      (curvatureTensor_leviCivitaConnection_model_space x)
  exact ⟨c.fderiv_metricAt_zero,
    c.fderiv_fderiv_metricAt_zero_of_curvatureTensor_eq_zero hflat r u w,
    c.fderiv_fderiv_fderiv_metricAt_zero_of_curvatureTensor_eq_zero hflat r u w⟩

end MinkowskiWitness

end NormalChart

end PseudoRiemannian

end
