/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.NormalCoordinateJet

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.LocalIsometry
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Coordinates
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerBounds

/-!
# Synge's Coordinate World Function and Hadamard Rescaling

This module develops the coordinate exponential map `coordExp`, coordinate logarithm `coordLog`,
Synge's coordinate world function `coordWorldSq`, and the smooth Hadamard rescaling
`rescaledWorldSq` in a Riemann normal coordinate chart `c : NormalChart g p e` for a smooth
symmetric nondegenerate pseudo-Riemannian metric `g` of arbitrary signature:

* `PseudoRiemannian.NormalChart.coordExp`, `coordExp_apply_of_mem`, `coordExp_apply_of_notMem`,
  `coordExp_zero_vel`: the normal-chart coordinate exponential map.
* `PseudoRiemannian.NormalChart.coordLog`, `exists_coordExpLog_nbhd`: the coordinate logarithm
  `(x, y) ↦ exp_x⁻¹(y)` and its open inverse neighborhood near `(0, 0)`.
* `PseudoRiemannian.NormalChart.coordWorldSq`, `coordWorldSq_def`, `coordWorldSq_apply`,
  `rescaledWorldSq`, `rescaledWorldSq_zero`, `contDiffAt_rescaledWorldSq`,
  `hasDerivAt_rescaledWorldSq_zero`, `coordWorldSq_smul_eq`, `eventually_coordWorldSq_smul_eq`:
  Synge's coordinate world function `G_x(log_x y, log_x y)` and its smooth Hadamard rescaling
  `σ(ε x, ε y) / ε²`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Module Set
  TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace PseudoRiemannian

open TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric

namespace NormalChart

private def coordExpDerivEquiv (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (F × F) ≃L[ℝ] (F × F) :=
  (ContinuousLinearEquiv.refl ℝ F).skewProd (ContinuousLinearEquiv.refl ℝ F)
    (ContinuousLinearMap.id ℝ F)

private lemma coordExpDerivEquiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u v : F) : coordExpDerivEquiv F (u, v) = (u, u + v) := by
  simp [coordExpDerivEquiv, add_comm]

section WorldFunction

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {p : M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {e : F ≃L[ℝ] TangentSpace I p}

/-- The **coordinate exponential map** `(x, v) ↦ exp_x(v)` read in a normal coordinate chart `c`,
totalized to `x` outside `Metric.ball 0 c.radius` and outside `c.pullbackMetric.expDomain`. -/
def coordExp (c : NormalChart g p e) (x v : F) : F := by
  classical
  exact if hx : x ∈ Metric.ball (0 : F) c.radius then
    (c.pullbackMetric.exp ⟨x, hx⟩
      ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) (⟨x, hx⟩ : c.ballOpens)).symm
        ((NormedSpace.fromTangentSpace x).symm v)) : F)
  else x

theorem coordExp_apply_of_mem (c : NormalChart g p e) {x : F}
    (hx : x ∈ Metric.ball (0 : F) c.radius) (v : F) :
    coordExp c x v =
      (c.pullbackMetric.exp ⟨x, hx⟩
        ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) (⟨x, hx⟩ : c.ballOpens)).symm
          ((NormedSpace.fromTangentSpace x).symm v)) : F) := by
  classical
  change (if hx' : x ∈ Metric.ball (0 : F) c.radius then _ else x) = _
  exact dite_eq_left hx

theorem coordExp_apply_of_notMem (c : NormalChart g p e) {x : F}
    (hx : x ∉ Metric.ball (0 : F) c.radius) (v : F) :
    coordExp c x v = x := by
  classical
  change (if hx' : x ∈ Metric.ball (0 : F) c.radius then _ else x) = _
  exact dite_eq_right hx

@[simp] theorem coordExp_zero_vel (c : NormalChart g p e) (x : F) :
    coordExp c x 0 = x := by
  by_cases hx : x ∈ Metric.ball (0 : F) c.radius
  · rw [c.coordExp_apply_of_mem hx]; simp [c.pullbackMetric.exp_zero ⟨x, hx⟩]
  · exact c.coordExp_apply_of_notMem hx 0

private def coordExpDomain (c : NormalChart g p e) : Set (F × F) :=
  {q : F × F | ∃ hx : q.1 ∈ Metric.ball (0 : F) c.radius,
    ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) (⟨q.1, hx⟩ : c.ballOpens)).symm
      ((NormedSpace.fromTangentSpace q.1).symm q.2)) ∈
        c.pullbackMetric.expDomain ⟨q.1, hx⟩}

private lemma mem_baseSet_ballOpens_wf (c : NormalChart g p e) (x : c.ballOpens) :
    x ∈ (trivializationAt F (TangentSpace 𝓘(ℝ, F)) c.zeroPt).baseSet := by
  simp [TangentBundle.trivializationAt_baseSet, Opens.chartAt_eq,
    OpenPartialHomeomorph.subtypeRestr_source]

private lemma extChartAt_tangent_target_wf (c : NormalChart g p e) :
    (extChartAt (𝓘(ℝ, F).tangent) (zeroSection F (TangentSpace 𝓘(ℝ, F)) c.zeroPt)).target =
      Metric.ball (0 : F) c.radius ×ˢ univ := by
  rw [FiberBundle.extChartAt_target]
  have hproj : (zeroSection F (TangentSpace 𝓘(ℝ, F)) c.zeroPt).proj = c.zeroPt := rfl
  rw [hproj, show (trivializationAt F (TangentSpace 𝓘(ℝ, F)) c.zeroPt).baseSet = univ from
    eq_univ_iff_forall.mpr c.mem_baseSet_ballOpens_wf,
    preimage_univ, inter_univ, Opens.extChartAt_opens_target c.ballOpens c.zeroPt]; rfl

private lemma extChartAt_tangent_symm_wf (c : NormalChart g p e) {x : F}
    (hx : x ∈ Metric.ball (0 : F) c.radius) (v : F) :
    (extChartAt (𝓘(ℝ, F).tangent) (zeroSection F (TangentSpace 𝓘(ℝ, F)) c.zeroPt)).symm (x, v) =
      TotalSpace.mk' F ⟨x, hx⟩
        ((trivializationAt F (TangentSpace 𝓘(ℝ, F)) c.zeroPt).symm ⟨x, hx⟩ v) := by
  have hxt : x ∈ (extChartAt 𝓘(ℝ, F) c.zeroPt).target := by
    rwa [Opens.extChartAt_opens_target c.ballOpens c.zeroPt]
  have hsymm0 : (extChartAt 𝓘(ℝ, F) c.zeroPt).symm x = ⟨x, hx⟩ :=
    Subtype.ext (c.ballOpens.coe_extChartAt_symm_apply c.zeroPt hxt)
  rw [FiberBundle.extChartAt]
  dsimp [zeroSection]
  change (trivializationAt F (TangentSpace 𝓘(ℝ, F)) c.zeroPt).toPartialEquiv.symm
    ((extChartAt 𝓘(ℝ, F) c.zeroPt).symm x, v) = _
  rw [hsymm0]
  exact ((trivializationAt F (TangentSpace 𝓘(ℝ, F)) c.zeroPt).toPretrivialization.mk_symm
    (c.mem_baseSet_ballOpens_wf ⟨x, hx⟩) v).symm

private lemma coordExpDomain_eq_preimage (c : NormalChart g p e) :
    coordExpDomain c =
      (extChartAt (𝓘(ℝ, F).tangent)
        (zeroSection F (TangentSpace 𝓘(ℝ, F)) c.zeroPt)).target ∩
      (extChartAt (𝓘(ℝ, F).tangent)
        (zeroSection F (TangentSpace 𝓘(ℝ, F)) c.zeroPt)).symm ⁻¹'
          {z : TangentBundle 𝓘(ℝ, F) c.ballOpens |
            z.2 ∈ c.pullbackMetric.expDomain z.proj} := by
  ext ⟨x, v⟩
  simp only [coordExpDomain, mem_ofPred_eq, mem_inter_iff, c.extChartAt_tangent_target_wf,
    mem_prod, mem_univ, and_true, mem_preimage]
  refine ⟨fun ⟨hx, hdom⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hdom⟩ ↦ ⟨hx, ?_⟩⟩
  · rwa [c.extChartAt_tangent_symm_wf hx v, c.symm_trivializationAt_ballOpens]
  · rwa [c.extChartAt_tangent_symm_wf hx v, c.symm_trivializationAt_ballOpens] at hdom

private lemma isOpen_coordExpDomain (c : NormalChart g p e) : IsOpen (coordExpDomain c) := by
  rw [coordExpDomain_eq_preimage]
  let z₀ : TangentBundle 𝓘(ℝ, F) c.ballOpens := zeroSection F (TangentSpace 𝓘(ℝ, F)) c.zeroPt
  exact (continuousOn_extChartAt_symm z₀).isOpen_inter_preimage
    (isOpen_extChartAt_target z₀) c.pullbackMetric.isOpen_setOf_mem_expDomain

private lemma zero_mem_coordExpDomain (c : NormalChart g p e) :
    ((0 : F), (0 : F)) ∈ coordExpDomain c := by
  refine ⟨Metric.mem_ball_self c.radius_pos, ?_⟩
  change ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) c.zeroPt).symm
    ((NormedSpace.fromTangentSpace (0 : F)).symm 0)) ∈ c.pullbackMetric.expDomain c.zeroPt
  rw [map_zero, map_zero]
  exact c.pullbackMetric.zero_mem_expDomain c.zeroPt

private lemma contDiffOn_coordExp_prod (c : NormalChart g p e) :
    ContDiffOn ℝ ∞ (fun q : F × F ↦ (q.1, coordExp c q.1 q.2)) (coordExpDomain c) := by
  let z₀ : TangentBundle 𝓘(ℝ, F) c.ballOpens := zeroSection F (TangentSpace 𝓘(ℝ, F)) c.zeroPt
  let χ := extChartAt (𝓘(ℝ, F).tangent) z₀
  let Φ : TangentBundle 𝓘(ℝ, F) c.ballOpens → c.ballOpens × c.ballOpens :=
    fun z ↦ (z.proj, c.pullbackMetric.exp z.proj z.2)
  let ι : c.ballOpens × c.ballOpens → F × F := Prod.map Subtype.val Subtype.val
  have hcomp : ContMDiffOn 𝓘(ℝ, F × F) 𝓘(ℝ, F × F) ∞ (ι ∘ Φ ∘ χ.symm) (coordExpDomain c) := by
    rw [coordExpDomain_eq_preimage]
    have hι : ContMDiff (𝓘(ℝ, F).prod 𝓘(ℝ, F)) 𝓘(ℝ, F × F) ∞ ι :=
      (contMDiff_subtype_val.comp contMDiff_fst).prodMk_space
        (contMDiff_subtype_val.comp contMDiff_snd)
    exact hι.comp_contMDiffOn (c.pullbackMetric.contMDiffOn_prodMk_proj_exp.comp
      ((contMDiffOn_extChartAt_symm z₀).mono inter_subset_left) fun _ h ↦ h.2)
  refine (contMDiffOn_iff_contDiffOn.mp hcomp).congr fun q ⟨hx, _⟩ ↦ ?_
  change (q.1, coordExp c q.1 q.2) = ι (Φ (χ.symm (q.1, q.2)))
  rw [c.extChartAt_tangent_symm_wf hx q.2]
  dsimp only [Φ, ι, Prod.map_apply, TotalSpace.mk']
  rw [c.coordExp_apply_of_mem hx, c.symm_trivializationAt_ballOpens]

private lemma hasDerivAt_coordExp_smul (c : NormalChart g p e) {x : F}
    (hx : x ∈ Metric.ball (0 : F) c.radius) (v : F) :
    HasDerivAt (fun t : ℝ ↦ coordExp c x (t • v)) v 0 := by
  let x₀ : c.ballOpens := ⟨x, hx⟩
  let v₀ : TangentSpace 𝓘(ℝ, F) x₀ :=
    (tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) x₀).symm ((NormedSpace.fromTangentSpace x).symm v)
  let η : ℝ → c.ballOpens := fun t ↦ c.pullbackMetric.exp x₀ (t • v₀)
  have hη_eq : (fun t : ℝ ↦ coordExp c x (t • v)) = Subtype.val ∘ η := funext fun t ↦ by
    rw [Function.comp_apply, c.coordExp_apply_of_mem hx]; simp only [η, x₀, v₀, map_smul]
  have hη_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) η 0 := by
    simpa only [η, ContinuousLinearMap.smulRight_apply, one_apply_eq_self] using
      (c.pullbackMetric.contMDiffAt_exp_comp ((1 : ℝ →L[ℝ] ℝ).smulRight v₀) (z := 0)
        (by rw [map_zero]; exact c.pullbackMetric.zero_mem_expDomain x₀)).mdifferentiableAt
        (by simp)
  have hval_md : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : c.ballOpens → F) (η 0) :=
    contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)
  have hdiff : DifferentiableAt ℝ (Subtype.val ∘ η) 0 := (hval_md.comp 0 hη_md).differentiableAt
  have hmap := curveVelocityWithin_map hval_md uniqueDiffWithinAt_univ hη_md.mdifferentiableWithinAt
  rw [curveVelocityWithin_univ, curveVelocityWithin_univ,
    show η 0 = x₀ by simp [η, c.pullbackMetric.exp_zero], mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe, c.pullbackMetric.curveVelocity_exp_smul_zero x₀ v₀] at hmap
  have h1 := congrArg (fun q : TangentSpace 𝓘(ℝ, F) (x₀ : F) ↦ (q : F)) hmap
  rw [curveVelocity_eq_deriv] at h1
  change deriv (Subtype.val ∘ η) 0 = (tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) x₀ v₀ : F) at h1
  rw [tangentSpaceOpenEquiv_apply] at h1
  have hv0 : deriv (Subtype.val ∘ η) 0 = v := by
    dsimp only [v₀] at h1; rw [tangentSpaceOpenEquiv_symm_apply] at h1; exact h1
  rw [hη_eq, ← hv0]; exact hdiff.hasDerivAt

private lemma hasFDerivAt_coordExp_prod_zero (c : NormalChart g p e) :
    HasFDerivAt (fun q : F × F ↦ (q.1, coordExp c q.1 q.2))
      (coordExpDerivEquiv F : (F × F) →L[ℝ] (F × F)) ((0 : F), (0 : F)) := by
  let Ψ : F × F → F × F := fun q ↦ (q.1, coordExp c q.1 q.2)
  have hΨ_diff : DifferentiableAt ℝ Ψ (0, 0) :=
    ((c.contDiffOn_coordExp_prod.contDiffAt
      (c.isOpen_coordExpDomain.mem_nhds c.zero_mem_coordExpDomain)).differentiableAt (by simp))
  refine hΨ_diff.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_)
  rw [ContinuousLinearEquiv.coe_coe, coordExpDerivEquiv_apply,
    show (u, v) = (u, (0 : F)) + ((0 : F), v) by ext <;> simp, map_add]
  have h1 : fderiv ℝ Ψ (0, 0) (u, (0 : F)) = (u, u) := by
    have hu : HasDerivAt (fun t : ℝ ↦ t • u) u 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
    have hΨ0 : HasFDerivAt Ψ (fderiv ℝ Ψ (0, 0)) ((0 : ℝ) • u, (0 : F)) := by
      simpa only [zero_smul] using hΨ_diff.hasFDerivAt
    have hR : HasDerivAt (Ψ ∘ fun t : ℝ ↦ (t • u, (0 : F))) (u, u) 0 := by
      have hfun : (Ψ ∘ fun t : ℝ ↦ (t • u, (0 : F))) = fun t : ℝ ↦ (t • u, t • u) :=
        funext fun t ↦ Prod.ext rfl (c.coordExp_zero_vel (t • u))
      exact hfun ▸ hu.prodMk hu
    exact (hΨ0.comp_hasDerivAt (0 : ℝ)
      (hu.prodMk (hasDerivAt_const (0 : ℝ) (0 : F)))).unique hR
  have h2 : fderiv ℝ Ψ (0, 0) ((0 : F), v) = ((0 : F), v) := by
    have hv : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hΨ0 : HasFDerivAt Ψ (fderiv ℝ Ψ (0, 0)) ((0 : F), (0 : ℝ) • v) := by
      simpa only [zero_smul] using hΨ_diff.hasFDerivAt
    have hR : HasDerivAt (Ψ ∘ fun t : ℝ ↦ ((0 : F), t • v)) ((0 : F), v) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : F)).prodMk
        (c.hasDerivAt_coordExp_smul (Metric.mem_ball_self c.radius_pos) v)
    exact (hΨ0.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) (0 : F)).prodMk hv)).unique hR
  rw [h1, h2]; ext <;> simp

private def coordExpHomeomorph (c : NormalChart g p e) :
    OpenPartialHomeomorph (F × F) (F × F) :=
  (((c.contDiffOn_coordExp_prod.contDiffAt
    (c.isOpen_coordExpDomain.mem_nhds c.zero_mem_coordExpDomain)).toOpenPartialHomeomorph
      (fun q : F × F ↦ (q.1, coordExp c q.1 q.2))
      c.hasFDerivAt_coordExp_prod_zero (by simp)).restrOpen
    (coordExpDomain c) c.isOpen_coordExpDomain)

private lemma coordExpHomeomorph_coe (c : NormalChart g p e) :
    (coordExpHomeomorph c : F × F → F × F) = fun q : F × F ↦ (q.1, coordExp c q.1 q.2) := rfl

private lemma zero_mem_coordExpHomeomorph_source (c : NormalChart g p e) :
    ((0 : F), (0 : F)) ∈ (coordExpHomeomorph c).source :=
  ⟨(c.contDiffOn_coordExp_prod.contDiffAt (c.isOpen_coordExpDomain.mem_nhds
    c.zero_mem_coordExpDomain)).mem_toOpenPartialHomeomorph_source
    c.hasFDerivAt_coordExp_prod_zero (by simp), c.zero_mem_coordExpDomain⟩

private lemma zero_mem_coordExpHomeomorph_target (c : NormalChart g p e) :
    ((0 : F), (0 : F)) ∈ (coordExpHomeomorph c).target := by
  have hz := (coordExpHomeomorph c).map_source c.zero_mem_coordExpHomeomorph_source
  change (coordExpHomeomorph c) ((0 : F), (0 : F)) ∈ (coordExpHomeomorph c).target at hz
  rw [coordExpHomeomorph_coe] at hz
  simpa [coordExp_zero_vel] using hz

private lemma coordExpHomeomorph_source_subset (c : NormalChart g p e) :
    (coordExpHomeomorph c).source ⊆ coordExpDomain c := fun _ h ↦ h.2

private lemma contDiffOn_coordExpHomeomorph_symm (c : NormalChart g p e) :
    ContDiffOn ℝ ∞ (coordExpHomeomorph c).symm (coordExpHomeomorph c).target := by
  have hcd := c.contDiffOn_coordExp_prod.contDiffAt
    (c.isOpen_coordExpDomain.mem_nhds c.zero_mem_coordExpDomain)
  have hstrict := hcd.hasStrictFDerivAt c.hasFDerivAt_coordExp_prod_zero (by simp)
  intro y hy
  exact (hstrict.contDiffAt_toOpenPartialHomeomorph_symm hy.1
    (c.contDiffOn_coordExp_prod.contDiffAt
      (c.isOpen_coordExpDomain.mem_nhds ((coordExpHomeomorph c).map_target hy).2))).contDiffWithinAt

/-- The **coordinate logarithm** `(x, y) ↦ exp_x⁻¹(y)` read in a normal coordinate chart `c`,
defined as the second component of the local inverse of `(x, v) ↦ (x, coordExp c x v)` near
`(0, 0)`. -/
def coordLog (c : NormalChart g p e) (x y : F) : F :=
  ((coordExpHomeomorph c).symm (x, y)).2

private lemma coordLog_def_priv (c : NormalChart g p e) (x y : F) :
    coordLog c x y = ((coordExpHomeomorph c).symm (x, y)).2 := rfl

private lemma fst_coordExpHomeomorph_symm (c : NormalChart g p e) {x y : F}
    (hxy : (x, y) ∈ (coordExpHomeomorph c).target) :
    ((coordExpHomeomorph c).symm (x, y)).1 = x := by
  simpa [coordExpHomeomorph_coe] using congrArg Prod.fst ((coordExpHomeomorph c).right_inv hxy)

private lemma coordExp_coordLog (c : NormalChart g p e) {x y : F}
    (hxy : (x, y) ∈ (coordExpHomeomorph c).target) :
    coordExp c x (coordLog c x y) = y := by
  have h := congrArg Prod.snd ((coordExpHomeomorph c).right_inv hxy)
  simpa [coordExpHomeomorph_coe, c.fst_coordExpHomeomorph_symm hxy, c.coordLog_def_priv] using h

private lemma coordLog_coordExp (c : NormalChart g p e) {x v : F}
    (hxv : (x, v) ∈ (coordExpHomeomorph c).source) :
    coordLog c x (coordExp c x v) = v := by
  simpa [coordExpHomeomorph_coe, c.coordLog_def_priv] using
    congrArg Prod.snd ((coordExpHomeomorph c).left_inv hxv)

private lemma coordLog_self_of_mem (c : NormalChart g p e) {x : F}
    (hx : (x, (0 : F)) ∈ (coordExpHomeomorph c).source) :
    coordLog c x x = 0 := by
  have h := c.coordLog_coordExp hx; rwa [coordExp_zero_vel] at h

private lemma contDiffOn_coordLog (c : NormalChart g p e) :
    ContDiffOn ℝ ∞ (fun q : F × F ↦ coordLog c q.1 q.2) (coordExpHomeomorph c).target :=
  (contDiff_snd.comp_contDiffOn c.contDiffOn_coordExpHomeomorph_symm).congr fun _ _ ↦
    c.coordLog_def_priv _ _

private lemma contDiffAt_coordLog (c : NormalChart g p e) {x y : F}
    (hxy : (x, y) ∈ (coordExpHomeomorph c).target) :
    ContDiffAt ℝ ∞ (fun q : F × F ↦ coordLog c q.1 q.2) (x, y) :=
  c.contDiffOn_coordLog.contDiffAt ((coordExpHomeomorph c).open_target.mem_nhds hxy)

private lemma coordExp_zero_base [I.Boundaryless] [T2Space M] (c : NormalChart g p e) {z : F}
    (hz : z ∈ Metric.ball (0 : F) c.radius) :
    coordExp c 0 z = z ∧ ((0 : F), z) ∈ coordExpDomain c := by
  rcases eq_or_ne z 0 with rfl | hz0
  · exact ⟨c.coordExp_zero_vel 0, c.zero_mem_coordExpDomain⟩
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hzr : ‖z‖ < c.radius := by simpa [Metric.mem_ball, dist_zero_right] using hz
    let α : ℝ := (1 + c.radius / ‖z‖) / 2
    have hα1 : 1 < α := by
      have h1 : 1 < c.radius / ‖z‖ := (one_lt_div hpos).mpr hzr
      dsimp [α]; linarith
    have hα_pos : 0 < α := zero_lt_one.trans hα1
    have hr1_mem : α • z ∈ Metric.ball (0 : F) c.radius := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
      have hmul : (1 + c.radius / ‖z‖) / 2 * ‖z‖ = (‖z‖ + c.radius) / 2 := by field_simp
      rw [show α = (1 + c.radius / ‖z‖) / 2 from rfl, hmul]; linarith
    let γ₁ : ℝ → c.ballOpens :=
      fun s ↦ if hs : |s| ≤ 1 then ⟨s • (α • z), c.smul_mem_ball hr1_mem hs⟩ else c.zeroPt
    have hmaps : MapsTo (fun t : ℝ ↦ α⁻¹ * t + 0) (Ioo (-α) α) (Ioo (-1 : ℝ) 1) := fun t ht ↦ by
      dsimp only; rw [add_zero, mem_Ioo]
      refine ⟨?_, ?_⟩
      · calc (-1 : ℝ) = α⁻¹ * (-α) := by field_simp [hα_pos.ne']
          _ < α⁻¹ * t := mul_lt_mul_of_pos_left ht.1 (inv_pos.mpr hα_pos)
      · calc α⁻¹ * t < α⁻¹ * α := mul_lt_mul_of_pos_left ht.2 (inv_pos.mpr hα_pos)
          _ = 1 := inv_mul_cancel₀ hα_pos.ne'
    have hgeo₂ := (c.isPseudoGeodesicCurveOn_radialRay_Ioo hr1_mem).comp_affine α⁻¹ 0
      (uniqueDiffOn_Ioo (-α) α) hmaps
    let γ₂ : ℝ → c.ballOpens := γ₁ ∘ (fun t : ℝ ↦ α⁻¹ * t + 0)
    have hγ₂_val : ∀ t ∈ Ioo (-α) α, (γ₂ t : F) = t • z := fun t ht ↦ by
      have habs : |α⁻¹ * t| ≤ 1 := abs_le.mpr (by
        have hm := hmaps ht; dsimp only at hm; rw [add_zero, mem_Ioo] at hm
        exact ⟨hm.1.le, hm.2.le⟩)
      simp only [γ₂, Function.comp_apply, add_zero, γ₁, dite_eq_left habs, smul_smul]
      congr 1; field_simp [hα_pos.ne']
    have h0_mem : (0 : ℝ) ∈ Ioo (-α) α := ⟨by linarith, hα_pos⟩
    have h1_mem : (1 : ℝ) ∈ Ioo (-α) α := ⟨by linarith, hα1⟩
    let v₀ : TangentSpace 𝓘(ℝ, F) c.zeroPt :=
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) c.zeroPt).symm
        ((NormedSpace.fromTangentSpace (0 : F)).symm z)
    have hγ₂_0 : γ₂ 0 = c.zeroPt := Subtype.ext (by simpa [zero_smul] using hγ₂_val 0 h0_mem)
    have hγ₂_vel0 : curveVelocityWithin 𝓘(ℝ, F) γ₂ (Ioo (-α) α) 0 = v₀ := by
      have hmap := curveVelocityWithin_map (I := 𝓘(ℝ, F)) (J := 𝓘(ℝ, F))
        (f := (Subtype.val : c.ballOpens → F))
        (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
        ((uniqueDiffOn_Ioo (-α) α) 0 h0_mem) (hgeo₂.mdifferentiableOn 0 h0_mem)
      change curveVelocityWithin 𝓘(ℝ, F) (Subtype.val ∘ γ₂) (Ioo (-α) α) 0 =
        mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) Subtype.val (γ₂ 0)
          (curveVelocityWithin 𝓘(ℝ, F) γ₂ (Ioo (-α) α) 0) at hmap
      rw [hγ₂_0, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at hmap
      have hd : HasDerivAt (fun t : ℝ ↦ t • z) z 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const z
      have hγ₂_val' : EqOn (Subtype.val ∘ γ₂) (fun t ↦ t • z) (Ioo (-α) α) := hγ₂_val
      have hsc : (curveVelocityWithin 𝓘(ℝ, F) ((Subtype.val : c.ballOpens → F) ∘ γ₂)
          (Ioo (-α) α) 0 : F) = z := by
        rw [curveVelocityWithin_eq_derivWithin, derivWithin_congr hγ₂_val' (hγ₂_val' h0_mem),
          derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds h0_mem), hd.deriv]
      have h1 := congrArg (fun q : TangentSpace 𝓘(ℝ, F) (c.zeroPt : F) ↦ (q : F)) hmap
      apply (tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) c.zeroPt).injective
      rw [tangentSpaceOpenEquiv_apply, ← h1, hsc]
      exact (tangentSpaceOpenEquiv_symm_apply c.zeroPt _).symm
    have hfrom : c.pullbackMetric.IsPseudoGeodesicCurveOnFrom γ₂ (Ioo (-α) α) c.zeroPt v₀ :=
      ⟨hgeo₂, h0_mem, by rw [hγ₂_0, hγ₂_vel0]⟩
    have hsub_int : Ioo (-α) α ⊆ c.pullbackMetric.pseudoGeodesicInterval c.zeroPt v₀ :=
      hfrom.subset_pseudoGeodesicInterval
    have hv₀_dom : v₀ ∈ c.pullbackMetric.expDomain c.zeroPt :=
      c.pullbackMetric.mem_expDomain_iff.mpr (hsub_int h1_mem)
    have hmax := (c.pullbackMetric.isPseudoGeodesicCurveOnFrom_maximalPseudoGeodesic
      c.zeroPt v₀).mono (uniqueDiffOn_Ioo (-α) α) hsub_int h0_mem
    have hexp1 : c.pullbackMetric.exp c.zeroPt v₀ = γ₂ 1 := by
      rw [c.pullbackMetric.exp_def]
      exact (hfrom.eqOn_of_inter hmax (by simpa [max_self, min_self] using h1_mem)).symm
    refine ⟨?_, Metric.mem_ball_self c.radius_pos, hv₀_dom⟩
    rw [c.coordExp_apply_of_mem (Metric.mem_ball_self c.radius_pos)]
    change (c.pullbackMetric.exp c.zeroPt v₀ : F) = z
    rw [hexp1, hγ₂_val 1 h1_mem, one_smul]

private lemma coordLog_zero_base [I.Boundaryless] [T2Space M] (c : NormalChart g p e) {z : F}
    (hz : z ∈ Metric.ball (0 : F) c.radius)
    (hz_src : ((0 : F), z) ∈ (coordExpHomeomorph c).source) :
    coordLog c 0 z = z := by
  have h := c.coordLog_coordExp hz_src
  rwa [(c.coordExp_zero_base hz).1] at h

/-- **Synge's coordinate world function (squared geodesic distance / 2x-normalized)**
`coordWorldSq c x y = c.metricAt x (coordLog c x y) (coordLog c x y)`. -/
def coordWorldSq (c : NormalChart g p e) (x y : F) : ℝ :=
  c.metricAt x (coordLog c x y) (coordLog c x y)

theorem coordWorldSq_def (c : NormalChart g p e) (x y : F) :
    coordWorldSq c x y = c.metricAt x (coordLog c x y) (coordLog c x y) := by rfl

@[simp, grind =] theorem coordWorldSq_apply (c : NormalChart g p e) (x y : F) :
    coordWorldSq c x y = c.metricAt x (coordLog c x y) (coordLog c x y) := by rfl

private noncomputable def coordLogDeriv (c : NormalChart g p e) (p₀ q₀ : F) : F →L[ℝ] F :=
  fderiv ℝ (fun z ↦ coordLog c p₀ z) q₀

private lemma coordLogDeriv_eq_fderiv_inr (c : NormalChart g p e) {p₀ q₀ : F}
    (hpq : (p₀, q₀) ∈ (coordExpHomeomorph c).target) :
    coordLogDeriv c p₀ q₀ =
      (fderiv ℝ (fun r : F × F ↦ coordLog c r.1 r.2) (p₀, q₀)).comp
        (ContinuousLinearMap.inr ℝ F F) := by
  have hd : DifferentiableAt ℝ (fun r : F × F ↦ coordLog c r.1 r.2) (p₀, q₀) :=
    (c.contDiffAt_coordLog hpq).differentiableAt (by simp)
  have hinr : HasFDerivAt (fun z : F ↦ (p₀, z)) (ContinuousLinearMap.inr ℝ F F) q₀ :=
    (hasFDerivAt_const p₀ q₀).prodMk (hasFDerivAt_id q₀)
  exact (hd.hasFDerivAt.comp q₀ hinr).fderiv

private lemma coordLogDeriv_diag (c : NormalChart g p e) {x : F}
    (hx_ball : x ∈ Metric.ball (0 : F) c.radius)
    (hx_src : (x, (0 : F)) ∈ (coordExpHomeomorph c).source) :
    coordLogDeriv c x x = ContinuousLinearMap.id ℝ F := by
  have hx_tgt : (x, x) ∈ (coordExpHomeomorph c).target := by
    have h := (coordExpHomeomorph c).map_source hx_src
    change (coordExpHomeomorph c) (x, (0 : F)) ∈ (coordExpHomeomorph c).target at h
    simpa [coordExpHomeomorph_coe, coordExp_zero_vel] using h
  have hlog_diff : DifferentiableAt ℝ (fun z : F ↦ coordLog c x z) x := by
    have h := (c.contDiffAt_coordLog hx_tgt).differentiableAt (by simp)
    exact h.comp x ((differentiableAt_const x).prodMk differentiableAt_id)
  have hexp_diff : DifferentiableAt ℝ (fun v : F ↦ coordExp c x v) 0 := by
    have hcd : ContDiffAt ℝ ∞ (fun q : F × F ↦ (q.1, coordExp c q.1 q.2)) (x, (0 : F)) :=
      c.contDiffOn_coordExp_prod.contDiffAt
        (c.isOpen_coordExpDomain.mem_nhds (c.coordExpHomeomorph_source_subset hx_src))
    have h2 : ContDiffAt ℝ ∞ (fun q : F × F ↦ coordExp c q.1 q.2) (x, (0 : F)) :=
      contDiffAt_snd.comp (x, (0 : F)) hcd
    exact (h2.differentiableAt (by simp)).comp 0
      ((differentiableAt_const x).prodMk differentiableAt_id)
  have hev : (fun v : F ↦ coordLog c x (coordExp c x v)) =ᶠ[𝓝 (0 : F)] id := by
    have hnh : (fun v : F ↦ (x, v)) ⁻¹' (coordExpHomeomorph c).source ∈ 𝓝 (0 : F) :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        ((coordExpHomeomorph c).open_source.mem_nhds hx_src)
    filter_upwards [hnh] with v hv
    exact c.coordLog_coordExp hv
  have hlog0 : HasFDerivAt (fun z : F ↦ coordLog c x z)
      (fderiv ℝ (fun z : F ↦ coordLog c x z) x) (coordExp c x 0) := by
    rw [coordExp_zero_vel]
    exact hlog_diff.hasFDerivAt
  have hcomp := (hlog0.comp (0 : F) hexp_diff.hasFDerivAt).congr_of_eventuallyEq hev.symm
  have hid := hcomp.unique (hasFDerivAt_id (0 : F))
  ext v
  have hv_deriv : fderiv ℝ (fun w : F ↦ coordExp c x w) 0 v = v := by
    have hcurve : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hexp0 : HasFDerivAt (fun w : F ↦ coordExp c x w)
        (fderiv ℝ (fun w : F ↦ coordExp c x w) 0) ((0 : ℝ) • v) := by
      simpa only [zero_smul] using hexp_diff.hasFDerivAt
    have hc := hexp0.comp_hasDerivAt 0 hcurve
    exact hc.unique (c.hasDerivAt_coordExp_smul hx_ball v)
  have hv_comp := congrArg (fun L : F →L[ℝ] F ↦ L v) hid
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hv_deriv] at hv_comp
  exact hv_comp

private def V_map (c : NormalChart g p e) (ε : ℝ) (x y : F) : F :=
  ∫ s in (0 : ℝ)..1, coordLogDeriv c (ε • x) (ε • ((1 - s) • x + s • y)) (y - x)

/-- **Hadamard-rescaled world function** `σ(εx, εy) / ε²`, defined smoothly across `ε = 0` via the
Hadamard integral `V_map c ε x y`. -/
def rescaledWorldSq (c : NormalChart g p e) (ε : ℝ) (x y : F) : ℝ :=
  c.metricAt (ε • x) (V_map c ε x y) (V_map c ε x y)

/-- At `ε = 0`, `rescaledWorldSq c 0 x y = c.metricAt 0 (y - x) (y - x)`. -/
@[simp] theorem rescaledWorldSq_zero (c : NormalChart g p e) (x y : F) :
    rescaledWorldSq c 0 x y = c.metricAt 0 (y - x) (y - x) := by
  have h0 : coordLogDeriv c 0 0 = ContinuousLinearMap.id ℝ F :=
    c.coordLogDeriv_diag (Metric.mem_ball_self c.radius_pos) c.zero_mem_coordExpHomeomorph_source
  have hV : V_map c 0 x y = y - x := by
    simp [V_map, zero_smul, h0]
  rw [rescaledWorldSq, zero_smul, hV]

private lemma exists_rescaled_ball (c : NormalChart g p e) (x₀ y₀ : F) :
    ∃ r_b : ℝ, 0 < r_b ∧
      ∀ ε ∈ Ioo (-r_b) r_b, ∀ x ∈ Metric.ball x₀ 1, ∀ y ∈ Metric.ball y₀ 1, ∀ s ∈ Icc (0 : ℝ) 1,
        ε • x ∈ Metric.ball (0 : F) c.radius ∧
        (ε • x, ε • ((1 - s) • x + s • y)) ∈ (coordExpHomeomorph c).target := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp (coordExpHomeomorph c).open_target
    ((0 : F), (0 : F)) c.zero_mem_coordExpHomeomorph_target
  let R : ℝ := max ‖x₀‖ ‖y₀‖ + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let r_b : ℝ := min (c.radius / R) (δ / R)
  refine ⟨r_b, lt_min (div_pos c.radius_pos hR_pos) (div_pos hδ_pos hR_pos),
    fun ε hε x hx y hy s hs ↦ ?_⟩
  have hε_abs : |ε| < r_b := abs_lt.mpr hε
  have hmem_le {z z₀ : F} (hz : z ∈ Metric.ball z₀ 1) (hz₀ : ‖z₀‖ ≤ max ‖x₀‖ ‖y₀‖) : ‖z‖ ≤ R := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    calc ‖z‖ = ‖(z - z₀) + z₀‖ := by congr 1; abel
      _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ 1 + max ‖x₀‖ ‖y₀‖ := add_le_add hz.le hz₀
      _ = R := by dsimp [R]; ring
  have hx_le := hmem_le hx (le_max_left _ _)
  have hy_le := hmem_le hy (le_max_right _ _)
  have hconv_le : ‖(1 - s) • x + s • y‖ ≤ R :=
    (norm_add_le _ _).trans <| by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg hs.1]
      exact (add_le_add (mul_le_mul_of_nonneg_left hx_le (sub_nonneg.mpr hs.2))
        (mul_le_mul_of_nonneg_left hy_le hs.1)).trans_eq (by ring)
  have hbound {w : F} {B : ℝ} (hw : ‖w‖ ≤ R) (hrB : r_b ≤ B / R) : ‖ε • w‖ < B := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |ε| * ‖w‖ ≤ |ε| * R := mul_le_mul_of_nonneg_left hw (abs_nonneg ε)
      _ < r_b * R := mul_lt_mul_of_pos_right hε_abs hR_pos
      _ ≤ (B / R) * R := mul_le_mul_of_nonneg_right hrB hR_pos.le
      _ = B := div_mul_cancel₀ _ hR_pos.ne'
  have h1c := hbound hx_le (min_le_left _ _)
  have h1d := hbound hx_le (min_le_right _ _)
  have h2d := hbound hconv_le (min_le_right _ _)
  refine ⟨by rwa [Metric.mem_ball, dist_zero_right], hδ ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, dist_zero_right]
  exact ⟨h1d, h2d⟩

/-- Near `(0, x₀, y₀)`, the Hadamard-rescaled world function `(ε, x, y) ↦ rescaledWorldSq c ε x y`
is smooth (`C^∞`). -/
theorem contDiffAt_rescaledWorldSq (c : NormalChart g p e) (x₀ y₀ : F) :
    ContDiffAt ℝ ∞ (fun q : ℝ × F × F ↦ rescaledWorldSq c q.1 q.2.1 q.2.2) (0, x₀, y₀) := by
  obtain ⟨r_b, hr_pos, hball⟩ := c.exists_rescaled_ball x₀ y₀
  let U : Set (ℝ × F × F) := Ioo (-r_b) r_b ×ˢ (Metric.ball x₀ 1 ×ˢ Metric.ball y₀ 1)
  have hU_open : IsOpen U := isOpen_Ioo.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hU_mem : ((0 : ℝ), x₀, y₀) ∈ U :=
    ⟨⟨neg_lt_zero.mpr hr_pos, hr_pos⟩, Metric.mem_ball_self one_pos, Metric.mem_ball_self one_pos⟩
  have hF_log_deriv : ContDiffOn ℝ ∞ (fderiv ℝ fun r : F × F ↦ coordLog c r.1 r.2)
      (coordExpHomeomorph c).target :=
    c.contDiffOn_coordLog.fderiv_of_isOpen (coordExpHomeomorph c).open_target (by simp)
  let γ_pt : (ℝ × F × F) × ℝ → F × F := fun qs ↦
    (qs.1.1 • qs.1.2.1, qs.1.1 • ((1 - qs.2) • qs.1.2.1 + qs.2 • qs.1.2.2))
  have hγ_cd : ContDiff ℝ ∞ γ_pt :=
    ((contDiff_fst.comp contDiff_fst).smul
      (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).prodMk
      ((contDiff_fst.comp contDiff_fst).smul
        (((contDiff_const.sub contDiff_snd).smul
          (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).add
          (contDiff_snd.smul (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))))
  have hγ_maps : MapsTo γ_pt (U ×ˢ Icc (0 : ℝ) 1) (coordExpHomeomorph c).target := fun qs hqs ↦
    (hball qs.1.1 hqs.1.1 qs.1.2.1 hqs.1.2.1 qs.1.2.2 hqs.1.2.2 qs.2 hqs.2).2
  let Ψ : (ℝ × F × F) → ℝ → F := fun q s ↦
    ((fderiv ℝ (fun r : F × F ↦ coordLog c r.1 r.2) (γ_pt (q, s))).comp
      (ContinuousLinearMap.inr ℝ F F)) (q.2.2 - q.2.1)
  have hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ.uncurry (U ×ˢ Icc (0 : ℝ) 1) := by
    have hinr : ContDiffOn ℝ ∞ (fun _ : (ℝ × F × F) × ℝ ↦ ContinuousLinearMap.inr ℝ F F)
        (U ×ˢ Icc (0 : ℝ) 1) := contDiffOn_const
    have hD := ((hF_log_deriv.comp hγ_cd.contDiffOn hγ_maps).clm_comp hinr).clm_apply
      ((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).sub
        (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).contDiffOn
    exact hD.of_le le_rfl
  have hV_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × F × F ↦ ∫ s in Ioc (0 : ℝ) 1, Ψ q s ∂MeasureTheory.volume) U :=
    hΨ_cd.parametric_integral hU_open isCompact_Icc Ioc_subset_Icc_self (by simp)
  have hV_eq : ∀ q ∈ U, V_map c q.1 q.2.1 q.2.2 = ∫ s in Ioc (0 : ℝ) 1, Ψ q s := fun q hq ↦ by
    rw [V_map, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [c.coordLogDeriv_eq_fderiv_inr
      (hball q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2 s (Ioc_subset_Icc_self hs)).2]
  have hV_at : ContDiffAt ℝ ∞ (fun q : ℝ × F × F ↦ V_map c q.1 q.2.1 q.2.2) (0, x₀, y₀) :=
    ((hV_cd.of_le le_rfl).congr hV_eq).contDiffAt (hU_open.mem_nhds hU_mem)
  have hM_at : ContDiffAt ℝ ∞ (fun q : ℝ × F × F ↦ c.metricAt (q.1 • q.2.1)) (0, x₀, y₀) :=
    (c.contDiffAt_metricAt (by rw [zero_smul]; exact Metric.mem_ball_self c.radius_pos)).comp
      (0, x₀, y₀) (contDiffAt_fst.smul (contDiffAt_fst.comp (0, x₀, y₀) contDiffAt_snd))
  exact (hM_at.clm_apply hV_at).clm_apply hV_at

private lemma fderiv_coordLogDeriv_zero [I.Boundaryless] [T2Space M] (c : NormalChart g p e) :
    fderiv ℝ (fun q : F × F ↦ coordLogDeriv c q.1 q.2) ((0 : F), (0 : F)) = 0 := by
  let Φ : F × F → F →L[ℝ] F := fun q ↦
    (fderiv ℝ (fun r : F × F ↦ coordLog c r.1 r.2) q).comp (ContinuousLinearMap.inr ℝ F F)
  have hΦ_cd : ContDiffAt ℝ ∞ Φ ((0 : F), (0 : F)) :=
    ((c.contDiffOn_coordLog.fderiv_of_isOpen (coordExpHomeomorph c).open_target
      (by simp)).contDiffAt ((coordExpHomeomorph c).open_target.mem_nhds
      c.zero_mem_coordExpHomeomorph_target)).clm_comp
      (contDiffAt_const (c := ContinuousLinearMap.inr ℝ F F))
  have hΦ_diff : DifferentiableAt ℝ Φ (0, 0) := hΦ_cd.differentiableAt (by simp)
  have h_eq : (fun q : F × F ↦ coordLogDeriv c q.1 q.2) =ᶠ[𝓝 ((0 : F), (0 : F))] Φ := by
    filter_upwards [(coordExpHomeomorph c).open_target.mem_nhds
      c.zero_mem_coordExpHomeomorph_target] with q hq
    exact c.coordLogDeriv_eq_fderiv_inr hq
  rw [h_eq.fderiv_eq]
  refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
  rw [show (u, v) = (u, u) + ((0 : F), v - u) by ext <;> simp, map_add]
  have h_diag : fderiv ℝ Φ (0, 0) (u, u) = 0 := by
    have hu : HasDerivAt (fun t : ℝ ↦ t • u) u 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
    have hΦ0 : HasFDerivAt Φ (fderiv ℝ Φ (0, 0)) ((0 : ℝ) • u, (0 : ℝ) • u) := by
      simpa only [zero_smul] using hΦ_diff.hasFDerivAt
    have hsrc : ∀ᶠ t : ℝ in 𝓝 0, (t • u, (0 : F)) ∈ (coordExpHomeomorph c).source :=
      ((continuous_id.smul continuous_const).prodMk continuous_const).continuousAt.preimage_mem_nhds
        (by simpa [zero_smul] using
          (coordExpHomeomorph c).open_source.mem_nhds c.zero_mem_coordExpHomeomorph_source)
    have hball : ∀ᶠ t : ℝ in 𝓝 0, t • u ∈ Metric.ball (0 : F) c.radius :=
      (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
        (by simpa [zero_smul] using Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self c.radius_pos))
    have htgt : ∀ᶠ t : ℝ in 𝓝 0, (t • u, t • u) ∈ (coordExpHomeomorph c).target :=
      ((continuous_id.smul continuous_const).prodMk
        (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
        (by simpa [zero_smul] using
          (coordExpHomeomorph c).open_target.mem_nhds c.zero_mem_coordExpHomeomorph_target)
    have hev : (Φ ∘ fun t : ℝ ↦ (t • u, t • u)) =ᶠ[𝓝 (0 : ℝ)]
        fun _ ↦ ContinuousLinearMap.id ℝ F := by
      filter_upwards [hsrc, hball, htgt] with t hts htb htt
      dsimp only [Function.comp_def, Φ]
      rw [← c.coordLogDeriv_eq_fderiv_inr htt]; exact c.coordLogDeriv_diag htb hts
    exact (hΦ0.comp_hasDerivAt (0 : ℝ) (hu.prodMk hu)).unique
      ((hasDerivAt_const (0 : ℝ) (ContinuousLinearMap.id ℝ F)).congr_of_eventuallyEq hev)
  have h_vert : fderiv ℝ Φ (0, 0) ((0 : F), v - u) = 0 := by
    let w' := v - u
    have hw : HasDerivAt (fun t : ℝ ↦ t • w') w' 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w'
    have hΦ0 : HasFDerivAt Φ (fderiv ℝ Φ (0, 0)) ((0 : F), (0 : ℝ) • w') := by
      simpa only [zero_smul] using hΦ_diff.hasFDerivAt
    have hsrc0 : (fun z : F ↦ ((0 : F), z)) ⁻¹' (coordExpHomeomorph c).source ∈ 𝓝 (0 : F) :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        ((coordExpHomeomorph c).open_source.mem_nhds c.zero_mem_coordExpHomeomorph_source)
    have hz_eq : (fun z : F ↦ coordLog c 0 z) =ᶠ[𝓝 (0 : F)] id := by
      filter_upwards [hsrc0, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self c.radius_pos)]
        with z hzs hzb
      exact c.coordLog_zero_base hzb hzs
    have hderiv_id : (fun z : F ↦ fderiv ℝ (fun r ↦ coordLog c 0 r) z) =ᶠ[𝓝 (0 : F)]
        fun _ ↦ ContinuousLinearMap.id ℝ F := by
      filter_upwards [hz_eq.eventuallyEq_nhds] with z hz; rw [hz.fderiv_eq, fderiv_id]
    have htgt : ∀ᶠ t : ℝ in 𝓝 0, ((0 : F), t • w') ∈ (coordExpHomeomorph c).target :=
      (continuous_const.prodMk (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
        (by simpa [zero_smul] using
          (coordExpHomeomorph c).open_target.mem_nhds c.zero_mem_coordExpHomeomorph_target)
    have hmem0 : ∀ᶠ t : ℝ in 𝓝 0,
        fderiv ℝ (fun r ↦ coordLog c 0 r) (t • w') = ContinuousLinearMap.id ℝ F :=
      ((continuous_id.smul continuous_const).continuousAt (x := (0 : ℝ)) |>.tendsto.mono_right
        (by simp [zero_smul])).eventually hderiv_id
    have hev : (Φ ∘ fun t : ℝ ↦ ((0 : F), t • w')) =ᶠ[𝓝 (0 : ℝ)]
        fun _ ↦ ContinuousLinearMap.id ℝ F := by
      filter_upwards [htgt, hmem0] with t htt htz
      dsimp only [Function.comp_def, Φ]
      rw [← c.coordLogDeriv_eq_fderiv_inr htt]; exact htz
    exact (hΦ0.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) (0 : F)).prodMk hw)).unique
      ((hasDerivAt_const (0 : ℝ) (ContinuousLinearMap.id ℝ F)).congr_of_eventuallyEq hev)
  rw [h_diag, h_vert, add_zero]; rfl

/-- The first `ε`-derivative of `rescaledWorldSq c ε x y` at `ε = 0` vanishes. -/
@[simp] theorem hasDerivAt_rescaledWorldSq_zero [I.Boundaryless] [T2Space M]
    (c : NormalChart g p e) (x y : F) :
    HasDerivAt (fun ε : ℝ ↦ rescaledWorldSq c ε x y) 0 0 := by
  obtain ⟨r_b, hr_pos, hball⟩ := c.exists_rescaled_ball x y
  let U : Set ℝ := Ioo (-r_b) r_b
  have hU_open : IsOpen U := isOpen_Ioo
  have hU_mem : (0 : ℝ) ∈ U := ⟨neg_lt_zero.mpr hr_pos, hr_pos⟩
  let F_log : F × F → F := fun r ↦ coordLog c r.1 r.2
  have hF_log_deriv : ContDiffOn ℝ ∞ (fderiv ℝ F_log) (coordExpHomeomorph c).target :=
    c.contDiffOn_coordLog.fderiv_of_isOpen (coordExpHomeomorph c).open_target (by simp)
  let γ : ℝ × ℝ → F × F := fun εs ↦ (εs.1 • x, εs.1 • ((1 - εs.2) • x + εs.2 • y))
  have hγ_cd : ContDiff ℝ ∞ γ :=
    (contDiff_fst.smul contDiff_const).prodMk
      (contDiff_fst.smul (((contDiff_const.sub contDiff_snd).smul contDiff_const).add
        (contDiff_snd.smul contDiff_const)))
  have hγ_maps : MapsTo γ (U ×ˢ Icc (0 : ℝ) 1) (coordExpHomeomorph c).target := fun εs hεs ↦
    (hball εs.1 hεs.1 x (Metric.mem_ball_self one_pos) y (Metric.mem_ball_self one_pos)
      εs.2 hεs.2).2
  let ψ : ℝ → ℝ → F := fun ε s ↦
    ((fderiv ℝ F_log (γ (ε, s))).comp (ContinuousLinearMap.inr ℝ F F)) (y - x)
  have hψ_cd : ContDiffOn ℝ 1 ψ.uncurry (U ×ˢ Icc (0 : ℝ) 1) :=
    (((hF_log_deriv.comp hγ_cd.contDiffOn hγ_maps).clm_comp contDiffOn_const).clm_apply
      contDiffOn_const).of_le (by simp)
  have hfd_int := hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
    (hU_open.mem_nhds hU_mem) isCompact_Icc (by simp) Ioc_subset_Icc_self hψ_cd
  let Φ : F × F → F →L[ℝ] F := fun q ↦ (fderiv ℝ F_log q).comp (ContinuousLinearMap.inr ℝ F F)
  have hΦ_diff : DifferentiableAt ℝ Φ (0, 0) :=
    ((hF_log_deriv.contDiffAt ((coordExpHomeomorph c).open_target.mem_nhds
      c.zero_mem_coordExpHomeomorph_target)).clm_comp contDiffAt_const).differentiableAt (by simp)
  have hΦ_0 : fderiv ℝ Φ (0, 0) = 0 := by
    have heq : (fun q : F × F ↦ coordLogDeriv c q.1 q.2) =ᶠ[𝓝 ((0 : F), (0 : F))] Φ := by
      filter_upwards [(coordExpHomeomorph c).open_target.mem_nhds
        c.zero_mem_coordExpHomeomorph_target] with q hq
      exact c.coordLogDeriv_eq_fderiv_inr hq
    rw [← heq.fderiv_eq]; exact c.fderiv_coordLogDeriv_zero
  have hV_deriv : HasDerivAt (fun ε ↦ V_map c ε x y) 0 0 := by
    have hV_eq : (fun ε ↦ V_map c ε x y) =ᶠ[𝓝 (0 : ℝ)] fun ε ↦ ∫ s in Ioc (0 : ℝ) 1, ψ ε s := by
      filter_upwards [hU_open.mem_nhds hU_mem] with ε hε
      rw [V_map, intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [c.coordLogDeriv_eq_fderiv_inr (hball ε hε x (Metric.mem_ball_self one_pos) y
        (Metric.mem_ball_self one_pos) s (Ioc_subset_Icc_self hs)).2]
    have hderiv0 : ∫ s in Ioc (0 : ℝ) 1, fderiv ℝ (fun ε ↦ ψ ε s) 0 = 0 := by
      have hzero : ∀ s ∈ Ioc (0 : ℝ) 1, fderiv ℝ (fun ε ↦ ψ ε s) 0 = 0 := fun s _ ↦ by
        have h1 : HasDerivAt (fun ε : ℝ ↦ ε • x) x 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const x
        have h2 : HasDerivAt (fun ε : ℝ ↦ ε • ((1 - s) • x + s • y))
            ((1 - s) • x + s • y) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const ((1 - s) • x + s • y)
        have hΦ0 : HasFDerivAt Φ (fderiv ℝ Φ (0, 0)) (γ (0, s)) := by
          simpa [γ, zero_smul] using hΦ_diff.hasFDerivAt
        have happly := ((hΦ0.comp_hasDerivAt 0 (HasDerivAt.prodMk h1 h2)).clm_apply
          (hasDerivAt_const (0 : ℝ) (y - x)))
        rw [hΦ_0, zero_apply, zero_apply, map_zero, zero_add] at happly
        simpa [ψ, Φ, γ] using happly.hasFDerivAt.fderiv
      rw [setIntegral_congr_fun measurableSet_Ioc hzero, MeasureTheory.integral_zero]
    simpa [hderiv0] using hfd_int.hasDerivAt.congr_of_eventuallyEq hV_eq
  have hM_deriv : HasDerivAt (fun ε : ℝ ↦ c.metricAt (ε • x)) 0 0 := by
    have hcd := (c.contDiffAt_metricAt (Metric.mem_ball_self c.radius_pos)).differentiableAt
      (by simp)
    have hcurve : HasDerivAt (fun ε : ℝ ↦ ε • x) x 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const x
    have hM0 : HasFDerivAt c.metricAt (fderiv ℝ c.metricAt 0) ((0 : ℝ) • x) := by
      simpa only [zero_smul] using hcd.hasFDerivAt
    simpa [Function.comp_def, c.fderiv_metricAt_zero] using hM0.comp_hasDerivAt 0 hcurve
  have h0 : V_map c 0 x y = y - x := by
    have h0' := c.coordLogDeriv_diag (Metric.mem_ball_self c.radius_pos)
      c.zero_mem_coordExpHomeomorph_source
    simp [V_map, zero_smul, h0']
  simpa [rescaledWorldSq, h0, zero_smul] using (hM_deriv.clm_apply hV_deriv).clm_apply hV_deriv

/-- **Hadamard rescaling identity for `coordWorldSq`**: on any open convex set `U` inside the
target of `coordExpHomeomorph c` where `coordLog c z z = 0`, whenever `ε • x, ε • y ∈ U`,
`coordWorldSq c (ε • x) (ε • y) = ε ^ 2 * rescaledWorldSq c ε x y`. -/
theorem coordWorldSq_smul_eq (c : NormalChart g p e) {U : Set F}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hlog_cd : ContDiffOn ℝ ∞ (fun q : F × F ↦ coordLog c q.1 q.2) (U ×ˢ U))
    (hlog_self : ∀ z ∈ U, coordLog c z z = 0)
    {ε : ℝ} {x y : F} (hx : ε • x ∈ U) (hy : ε • y ∈ U) :
    coordWorldSq c (ε • x) (ε • y) = ε ^ 2 * rescaledWorldSq c ε x y := by
  let p₀ := ε • x
  let f : F → F := fun z ↦ coordLog c p₀ z
  have hf_cd : ContDiffOn ℝ ∞ f U :=
    hlog_cd.comp ((contDiff_const.prodMk contDiff_id).contDiffOn) fun z hz ↦ ⟨hx, hz⟩
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, ε • ((1 - s) • x + s • y) ∈ U := fun s hs ↦ by
    have hmem := hU_conv hx hy (sub_nonneg.mpr hs.2) hs.1 (by ring)
    convert hmem using 1; simp only [smul_add, smul_smul]; congr 1 <;> ring_nf
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ f (ε • ((1 - t) • x + t • y)))
        (ε • (fderiv ℝ f (ε • ((1 - s) • x + s • y)) (y - x))) s := fun s hs ↦ by
    have hf_diff := (hf_cd.contDiffAt (hU_open.mem_nhds (hseg s hs))).differentiableAt (by simp)
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) • x) ((-1 : ℝ) • x) s := by
      simpa using ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).smul_const x
    have h2 : HasDerivAt (fun t : ℝ ↦ t • y) ((1 : ℝ) • y) s := (hasDerivAt_id s).smul_const y
    have hsum : HasDerivAt (fun t : ℝ ↦ (1 - t) • x + t • y) (y - x) s := by
      convert HasDerivAt.add h1 h2 using 1; simp; abel
    simpa [Function.comp_def, map_smul] using
      hf_diff.hasFDerivAt.comp_hasDerivAt s (hsum.const_smul ε)
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ ε • (fderiv ℝ f (ε • ((1 - s) • x + s • y)) (y - x))) volume 0 1 := by
    have hDf : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf_cd.fderiv_of_isOpen hU_open (by simp)
    have hline_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ ε • ((1 - t) • x + t • y)) :=
      contDiff_const.smul (((contDiff_const.sub contDiff_id).smul contDiff_const).add
        (contDiff_id.smul contDiff_const))
    exact (continuousOn_const.smul ((hDf.continuousOn.comp hline_cd.continuous.continuousOn
      hseg).clm_apply continuousOn_const)).intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hderiv s (by simpa only [Set.uIcc_of_le zero_le_one] using hs)) hint
  have h0_eq : ε • ((1 - (0 : ℝ)) • x + (0 : ℝ) • y) = p₀ := by simp [p₀]
  have h1_eq : ε • ((1 - (1 : ℝ)) • x + (1 : ℝ) • y) = ε • y := by simp
  have hf0 : f p₀ = 0 := hlog_self p₀ hx
  rw [h0_eq, h1_eq, hf0, sub_zero, intervalIntegral.integral_smul] at hftc
  rw [coordWorldSq_apply, show coordLog c (ε • x) (ε • y) = ε • V_map c ε x y from hftc.symm,
    rescaledWorldSq]
  simp only [map_smul, smul_apply, smul_eq_mul]; ring

/-- Near `ε = 0`, `coordWorldSq c (ε • x) (ε • y) = ε ^ 2 * rescaledWorldSq c ε x y`. -/
theorem eventually_coordWorldSq_smul_eq (c : NormalChart g p e) (x y : F) :
    ∀ᶠ ε : ℝ in 𝓝 0, coordWorldSq c (ε • x) (ε • y) = ε ^ 2 * rescaledWorldSq c ε x y := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp (coordExpHomeomorph c).open_target
    ((0 : F), (0 : F)) c.zero_mem_coordExpHomeomorph_target
  have hsrc_open : IsOpen ((fun z : F ↦ (z, (0 : F))) ⁻¹' (coordExpHomeomorph c).source) :=
    (coordExpHomeomorph c).open_source.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.isOpen_iff.mp hsrc_open 0
    c.zero_mem_coordExpHomeomorph_source
  let r := min δ δ₂
  have hr_pos : 0 < r := lt_min hδ_pos hδ₂_pos
  have hball_tgt : Metric.ball (0 : F) r ×ˢ Metric.ball (0 : F) r ⊆
      (coordExpHomeomorph c).target := fun ⟨a, b⟩ ⟨ha, hb⟩ ↦ hδ <| by
    rw [Metric.mem_ball, dist_zero_right] at ha hb
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, dist_zero_right]
    exact ⟨ha.trans_le (min_le_left _ _), hb.trans_le (min_le_left _ _)⟩
  have hcd := c.contDiffOn_coordLog.mono hball_tgt
  have hself : ∀ z ∈ Metric.ball (0 : F) r, coordLog c z z = 0 := fun z hz ↦
    c.coordLog_self_of_mem (hδ₂ (Metric.ball_subset_ball (min_le_right _ _) hz))
  have hnh (z : F) : (fun ε : ℝ ↦ ε • z) ⁻¹' Metric.ball (0 : F) r ∈ 𝓝 (0 : ℝ) :=
    (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (by simpa [zero_smul] using hr_pos))
  filter_upwards [hnh x, hnh y] with ε hxε hyε
  exact c.coordWorldSq_smul_eq Metric.isOpen_ball (convex_ball (0 : F) r) hcd hself hxε hyε

/-- There exist open neighborhoods `S, T ⊆ F × F` of `(0, 0)` on which `(x, v) ↦ coordExp c x v`
and `(x, y) ↦ coordLog c x y` are smooth, mutually inverse, and satisfy `coordLog c x x = 0` and
`coordLog c 0 y = y`. -/
theorem exists_coordExpLog_nbhd [I.Boundaryless] [T2Space M] (c : NormalChart g p e) :
    ∃ S T : Set (F × F), IsOpen S ∧ IsOpen T ∧
      ((0 : F), (0 : F)) ∈ S ∧ ((0 : F), (0 : F)) ∈ T ∧
      (∀ x v : F, (x, v) ∈ S → x ∈ Metric.ball (0 : F) c.radius) ∧
      (∀ (x : F) (hx : x ∈ Metric.ball (0 : F) c.radius) (v : F), (x, v) ∈ S →
        ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) (⟨x, hx⟩ : c.ballOpens)).symm
          ((NormedSpace.fromTangentSpace x).symm v)) ∈ c.pullbackMetric.expDomain ⟨x, hx⟩) ∧
      ContDiffOn ℝ ∞ (fun q : F × F ↦ (q.1, coordExp c q.1 q.2)) S ∧
      ContDiffOn ℝ ∞ (fun q : F × F ↦ coordLog c q.1 q.2) T ∧
      (∀ x v : F, (x, v) ∈ S → coordLog c x (coordExp c x v) = v) ∧
      (∀ x y : F, (x, y) ∈ T → coordExp c x (coordLog c x y) = y) ∧
      (∀ x : F, (x, (0 : F)) ∈ S → coordLog c x x = 0) ∧
      (∀ y : F, y ∈ Metric.ball (0 : F) c.radius → ((0 : F), y) ∈ S →
        coordLog c 0 y = y) := by
  refine ⟨(coordExpHomeomorph c).source, (coordExpHomeomorph c).target,
    (coordExpHomeomorph c).open_source, (coordExpHomeomorph c).open_target,
    c.zero_mem_coordExpHomeomorph_source, c.zero_mem_coordExpHomeomorph_target,
    fun x v hxv ↦ (c.coordExpHomeomorph_source_subset hxv).1,
    fun x hx v hxv ↦ (c.coordExpHomeomorph_source_subset hxv).2,
    c.contDiffOn_coordExp_prod.mono c.coordExpHomeomorph_source_subset,
    c.contDiffOn_coordLog,
    fun x v hxv ↦ c.coordLog_coordExp hxv,
    fun x y hxy ↦ c.coordExp_coordLog hxy,
    fun x hx ↦ c.coordLog_self_of_mem hx,
    fun y hy hys ↦ c.coordLog_zero_base hy hys⟩

end WorldFunction

end NormalChart

end PseudoRiemannian

end
