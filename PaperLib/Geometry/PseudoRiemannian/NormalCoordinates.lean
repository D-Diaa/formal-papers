/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.ExponentialMap
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.LocalIsometry
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Pseudo-Riemannian Riemann Normal Coordinates and Gauss's Radial Lemma

This module develops Riemann normal coordinate charts `PseudoRiemannian.NormalChart` for a smooth
symmetric nondegenerate metric `g : ContMDiffNondegenerateMetric (I := I) (M := M)` of arbitrary
signature without `[RiemannianBundle]`: existence around any point and linear frame, the coordinate
metric `NormalChart.metricAt`, radial geodesics, vanishing of Christoffel symbols and first metric
derivatives at the origin, and Gauss's radial lemma `G(r)(r, w) = G(0)(r, w)`.

## Main declarations

* `PseudoRiemannian.NormalChart`, `PseudoRiemannian.exists_normalChart`,
  `NormalChart.ballOpens`, `NormalChart.zeroPt`, `NormalChart.toDiffeomorph_zero`,
  `NormalChart.mfderiv_val_comp_toDiffeomorph_zero`: Riemann normal coordinate charts.
* `NormalChart.pullbackMetric`, `NormalChart.pullbackMetric_apply`,
  `NormalChart.isLocalIsometry_toDiffeomorph`, `NormalChart.isLocalIsometry_val_comp_toDiffeomorph`,
  `NormalChart.metricAt`, `NormalChart.metricAt_eq_pullbackMetric`, `NormalChart.metricAt_apply`,
  `NormalChart.metricAt_zero`, `NormalChart.isSymm_metricAt`, `NormalChart.nondegenerate_metricAt`,
  `NormalChart.contDiffOn_metricAt`, `NormalChart.contDiffAt_metricAt`: pullback metric and smooth
  coordinate metric tensor on the normal coordinate ball.
* `NormalChart.smul_mem_ball`, `NormalChart.isPseudoGeodesicCurveOn_radialRay_Ioo`,
  `NormalChart.isPseudoGeodesicCurveOn_radialRay`: radial rays as pullback-metric geodesics.
* `NormalChart.christoffelSecondKind_radial_self`, `NormalChart.christoffelSecondKind_zero`,
  `NormalChart.fderiv_metricAt_zero`, `NormalChart.gauss_radial_lemma`: vanishing first jet and
  Gauss's radial lemma.
-/

public section

open Bundle CovariantDerivative Filter Function Manifold Module Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace PseudoRiemannian

open TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A **Riemann normal coordinate chart** around `p : M` adapted to a continuous linear
equivalence `e : F ≃L[ℝ] TangentSpace I p`: a smooth diffeomorphism `φ` from an open ball
`B(0, δ) ⊆ F` onto an open neighborhood `U` of `p` given by `φ(v) = g.exp p (e v)`. -/
structure NormalChart (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (p : M)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : F ≃L[ℝ] TangentSpace I p) where
  /-- Positive coordinate ball radius. -/
  radius : ℝ
  /-- Positivity of the coordinate ball radius. -/
  radius_pos : 0 < radius
  /-- The frame maps `Metric.ball 0 radius` into `g.expDomain p`. -/
  mapsTo_expDomain : MapsTo e (Metric.ball (0 : F) radius) (g.expDomain p)
  /-- Open normal neighborhood of `p` in `M`. -/
  nbhd : Opens M
  /-- `p` belongs to the normal neighborhood. -/
  mem_nbhd : p ∈ nbhd
  /-- Smooth diffeomorphism `B(0, radius) ≃ₘ[𝓘(ℝ, F), I] nbhd` induced by `v ↦ g.exp p (e v)`. -/
  toDiffeomorph :
    Diffeomorph 𝓘(ℝ, F) I (⟨Metric.ball (0 : F) radius, Metric.isOpen_ball⟩ : Opens F) nbhd ∞
  /-- On `B(0, radius)`, the chart map agrees with `v ↦ g.exp p (e v)`. -/
  coe_toDiffeomorph (v : (⟨Metric.ball (0 : F) radius, Metric.isOpen_ball⟩ : Opens F)) :
    (toDiffeomorph v : M) = g.exp p (e v.1)

section NormalChartTheory

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {p : M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {e : F ≃L[ℝ] TangentSpace I p}

/-- **Existence of Riemann normal coordinate charts.** On a boundaryless Hausdorff smooth
manifold, every point `p` and linear frame `e : F ≃L[ℝ] T_p M` admit a normal coordinate chart. -/
theorem exists_normalChart [I.Boundaryless] [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (p : M)
    (e : F ≃L[ℝ] TangentSpace I p) :
    Nonempty (NormalChart g p e) := by
  let φ₀ : F → M := fun v ↦ g.exp p (e v)
  have hU₀ : IsOpen (e ⁻¹' g.expDomain p) := (g.isOpen_expDomain p).preimage e.continuous
  have h0U₀ : (0 : F) ∈ e ⁻¹' g.expDomain p := by
    change e 0 ∈ g.expDomain p; rw [map_zero]; exact g.zero_mem_expDomain p
  have hd : IsLocalDiffeomorphAt 𝓘(ℝ, F) I ∞ φ₀ 0 := g.isLocalDiffeomorphAt_exp_comp_zero p e
  have hinj : InjOn φ₀ hd.localInverse.target := fun v hv w hw hvw ↦ by
    rw [← hd.localInverse_left_inv hv, ← hd.localInverse_left_inv hw, hvw]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hd.eventually
    (Filter.inter_mem (hd.localInverse.open_target.mem_nhds hd.localInverse_mem_target)
      (hU₀.mem_nhds h0U₀)))
  have hd_on : IsLocalDiffeomorphOn 𝓘(ℝ, F) I ∞ φ₀ (Metric.ball (0 : F) δ) := fun v ↦ (hball v.2).1
  let Ψ := hd_on.partialDiffeomorphOfInjOn Metric.isOpen_ball (hinj.mono fun _ hv ↦ (hball hv).2.1)
  have hsrc : (⟨Metric.ball (0 : F) δ, Metric.isOpen_ball⟩ : Opens F) = ⟨Ψ.source, Ψ.open_source⟩ :=
    Opens.ext (IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source hd_on _ _).symm
  have hpU : p ∈ (⟨Ψ.target, Ψ.open_target⟩ : Opens M) := by
    change p ∈ Ψ.target; rw [IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target]
    exact ⟨0, Metric.mem_ball_self hδ, by simp [φ₀]⟩
  have hcast : ∀ {U₁ U₂ : Opens F} (_ : U₁ = U₂)
      (Φ₀ : Diffeomorph 𝓘(ℝ, F) I U₂ (⟨Ψ.target, Ψ.open_target⟩ : Opens M) ∞),
      (∀ w : U₂, (Φ₀ w : M) = Ψ w.1) →
      ∃ Φ : Diffeomorph 𝓘(ℝ, F) I U₁ (⟨Ψ.target, Ψ.open_target⟩ : Opens M) ∞,
        ∀ v : U₁, (Φ v : M) = Ψ v.1 := by rintro U₁ _ rfl Φ₀ hΦ₀; exact ⟨Φ₀, hΦ₀⟩
  obtain ⟨Φ, hΦ⟩ := hcast hsrc Ψ.toDiffeomorphSourceTarget Ψ.toDiffeomorphSourceTarget_apply_coe
  exact ⟨⟨δ, hδ, fun _ hv ↦ (hball hv).2.2, ⟨Ψ.target, Ψ.open_target⟩, hpU, Φ,
    fun v ↦ (hΦ v).trans (by rw [IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn])⟩⟩

namespace NormalChart

/-- The open ball `B(0, c.radius)` as an `Opens F`. -/
abbrev ballOpens (c : NormalChart g p e) : Opens F :=
  ⟨Metric.ball (0 : F) c.radius, Metric.isOpen_ball⟩

/-- The origin `0` inside `c.ballOpens`. -/
abbrev zeroPt (c : NormalChart g p e) : c.ballOpens :=
  ⟨0, Metric.mem_ball_self c.radius_pos⟩

/-- The center `0` of a normal coordinate chart maps to `p`. -/
@[simp] theorem toDiffeomorph_zero [I.Boundaryless] [T2Space M] (c : NormalChart g p e) :
    (c.toDiffeomorph c.zeroPt : M) = p := by
  rw [c.coe_toDiffeomorph, map_zero, g.exp_zero]

private lemma mfderiv_toDiffeomorph_eq [I.Boundaryless] [T2Space M]
    (c : NormalChart g p e) (y' : c.ballOpens) (v : F) :
    (tangentSpaceOpenEquiv (I := I) (c.toDiffeomorph y')
      (mfderiv 𝓘(ℝ, F) I c.toDiffeomorph y'
        ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) y').symm
          ((NormedSpace.fromTangentSpace (y' : F)).symm v))) : E) =
    (mfderiv 𝓘(ℝ, F) I (fun z : F ↦ g.exp p (e z)) (y' : F) v : E) := by
  have hexp : MDifferentiableAt 𝓘(ℝ, F) I (fun z : F ↦ g.exp p (e z)) (y' : F) :=
    (g.contMDiffAt_exp_comp e.toContinuousLinearMap (c.mapsTo_expDomain y'.2)).mdifferentiableAt
      (by simp)
  have hfun : (Subtype.val : c.nbhd → M) ∘ c.toDiffeomorph =
      (fun z : F ↦ g.exp p (e z)) ∘ Subtype.val := funext c.coe_toDiffeomorph
  let w := (tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) y').symm
    ((NormedSpace.fromTangentSpace (y' : F)).symm v)
  have hc1 := mfderiv_comp_apply y'
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    (c.toDiffeomorph.contMDiff.mdifferentiableAt (by simp)) w
  rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at hc1; rw [← hc1]
  have hc2 := mfderiv_comp_apply y' hexp
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)) w
  rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at hc2
  have hheq : HEq (mfderiv 𝓘(ℝ, F) I ((Subtype.val : c.nbhd → M) ∘ c.toDiffeomorph) y' w)
      (mfderiv 𝓘(ℝ, F) I ((fun z : F ↦ g.exp p (e z)) ∘ (Subtype.val : c.ballOpens → F)) y' w) := by
    rw [hfun]
  exact eq_of_heq (hheq.trans (heq_of_eq hc2))

/-- At the origin, the differential of `v ↦ φ(v) : B(0, δ) → M` is `e`. -/
theorem mfderiv_val_comp_toDiffeomorph_zero [I.Boundaryless] [T2Space M]
    (c : NormalChart g p e) (u : F) :
    (mfderiv 𝓘(ℝ, F) I (fun v : c.ballOpens ↦ (c.toDiffeomorph v : M)) c.zeroPt
      ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) c.zeroPt).symm
        ((NormedSpace.fromTangentSpace (0 : F)).symm u)) : E) = (e u : E) := by
  let w := (tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) c.zeroPt).symm
    ((NormedSpace.fromTangentSpace (0 : F)).symm u)
  have hc1 := mfderiv_comp_apply c.zeroPt
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    (c.toDiffeomorph.contMDiff.mdifferentiableAt (by simp)) w
  rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at hc1
  exact (congrArg (fun z : TangentSpace I _ ↦ (z : E)) hc1).trans
    ((c.mfderiv_toDiffeomorph_eq c.zeroPt u).trans
      (g.mfderiv_exp_comp_apply_zero p e.toContinuousLinearMap u))

/-- The **pullback metric** on `c.ballOpens = B(0, c.radius)` induced from `g|_U` along
`c.toDiffeomorph`. -/
def pullbackMetric (c : NormalChart g p e) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, F)) (M := c.ballOpens) where
  toContMDiffSection :=
    ⟨fun x ↦ (ContinuousLinearMap.precomp ℝ (mfderiv 𝓘(ℝ, F) I c.toDiffeomorph x)).comp
        ((g.restrictOpenTangentSpace c.nbhd (c.toDiffeomorph x)).comp
          (mfderiv 𝓘(ℝ, F) I c.toDiffeomorph x)),
      fun x₀ ↦ Bundle.contMDiffAt_bilinearForm_pullback (n := ∞)
        ((g.restrictOpenTangentSpace c.nbhd).contMDiff (c.toDiffeomorph x₀))
        (by simpa using c.toDiffeomorph.contMDiff.contMDiffAt (x := x₀))⟩
  symm x := ⟨fun v w ↦
    (g.restrictOpenTangentSpace c.nbhd).apply_comm (c.toDiffeomorph x)
      (mfderiv 𝓘(ℝ, F) I c.toDiffeomorph x v) (mfderiv 𝓘(ℝ, F) I c.toDiffeomorph x w)⟩
  nondegenerate x := by
    obtain ⟨A, hA⟩ := c.toDiffeomorph.isInvertible_mfderiv (x := x) (by simp)
    convert ((g.restrictOpenTangentSpace c.nbhd).nondegenerate (c.toDiffeomorph x)).congr
      A.symm.toLinearEquiv using 1
    ext v w
    have hAv : A v = mfderiv 𝓘(ℝ, F) I c.toDiffeomorph x v := DFunLike.congr_fun hA v
    have hAw : A w = mfderiv 𝓘(ℝ, F) I c.toDiffeomorph x w := DFunLike.congr_fun hA w
    change g.restrictOpenTangentSpace c.nbhd (c.toDiffeomorph x)
        (mfderiv 𝓘(ℝ, F) I c.toDiffeomorph x v) (mfderiv 𝓘(ℝ, F) I c.toDiffeomorph x w) =
      ((g.restrictOpenTangentSpace c.nbhd (c.toDiffeomorph x)).toBilinForm.congr
        A.symm.toLinearEquiv) v w
    simp [LinearMap.BilinForm.congr_apply, hAv, hAw]

@[simp] theorem pullbackMetric_apply (c : NormalChart g p e) (x : c.ballOpens)
    (v w : TangentSpace 𝓘(ℝ, F) x) :
    c.pullbackMetric x v w =
      g (c.toDiffeomorph x)
        (tangentSpaceOpenEquiv (I := I) (c.toDiffeomorph x)
          (mfderiv 𝓘(ℝ, F) I c.toDiffeomorph x v))
        (tangentSpaceOpenEquiv (I := I) (c.toDiffeomorph x)
          (mfderiv 𝓘(ℝ, F) I c.toDiffeomorph x w)) :=
  g.restrictOpenTangentSpace_apply c.nbhd (c.toDiffeomorph x) _ _

/-- `c.toDiffeomorph` is a smooth local isometry from `c.pullbackMetric` to
`g.restrictOpenTangentSpace c.nbhd`. -/
theorem isLocalIsometry_toDiffeomorph (c : NormalChart g p e) :
    c.pullbackMetric.IsLocalIsometry (g.restrictOpenTangentSpace c.nbhd) c.toDiffeomorph where
  contMDiff := c.toDiffeomorph.contMDiff
  isInvertible_mfderiv _ := c.toDiffeomorph.isInvertible_mfderiv (by simp)
  apply_mfderiv _ _ _ := by simp

/-- Composing `c.toDiffeomorph` with `Subtype.val : c.nbhd → M` is a local isometry into
`(M, g)`. -/
theorem isLocalIsometry_val_comp_toDiffeomorph (c : NormalChart g p e) :
    c.pullbackMetric.IsLocalIsometry g (Subtype.val ∘ c.toDiffeomorph) :=
  (g.isLocalIsometry_subtype_val c.nbhd).comp c.isLocalIsometry_toDiffeomorph

/-- The **coordinate metric** `G : F → F →L[ℝ] F →L[ℝ] ℝ` of a normal chart `c`, defined as
`c.pullbackMetric.chartMetric c.zeroPt` (smooth on `Metric.ball 0 c.radius`). -/
def metricAt (c : NormalChart g p e) : F → F →L[ℝ] F →L[ℝ] ℝ :=
  c.pullbackMetric.chartMetric c.zeroPt

private lemma chartAt_ballOpens_eq (c : NormalChart g p e) (x : c.ballOpens) :
    chartAt F x = chartAt F c.zeroPt := by simp [Opens.chartAt_eq]

private lemma extChartAt_ballOpens_eq (c : NormalChart g p e) (x : c.ballOpens) :
    extChartAt 𝓘(ℝ, F) x = extChartAt 𝓘(ℝ, F) c.zeroPt := by
  simp [extChartAt, c.chartAt_ballOpens_eq x]

private lemma extChartAt_ballOpens_target (c : NormalChart g p e) :
    (extChartAt 𝓘(ℝ, F) c.zeroPt).target = Metric.ball (0 : F) c.radius :=
  Opens.extChartAt_opens_target c.ballOpens c.zeroPt

private lemma extChartAt_ballOpens_apply (c : NormalChart g p e) (x : c.ballOpens) :
    extChartAt 𝓘(ℝ, F) c.zeroPt x = (x : F) := by
  simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]

/-- In the normal coordinate ball chart, `trivializationAt.symm` equals the canonical tangent
space equivalence. -/
theorem symm_trivializationAt_ballOpens (c : NormalChart g p e) (x : c.ballOpens) (u : F) :
    (trivializationAt F (TangentSpace 𝓘(ℝ, F)) c.zeroPt).symm x u =
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) x).symm
        ((NormedSpace.fromTangentSpace (x : F)).symm u) := by
  have hx : x ∈ (trivializationAt F (TangentSpace 𝓘(ℝ, F)) c.zeroPt).baseSet := by
    simp [TangentBundle.trivializationAt_baseSet, Opens.chartAt_eq,
      OpenPartialHomeomorph.subtypeRestr_source]
  have hx' : x ∈ (chartAt F c.zeroPt).source := by simpa using hx
  rw [tangentSpaceOpenEquiv_symm_apply,
    ← (trivializationAt F (TangentSpace 𝓘(ℝ, F)) c.zeroPt).symmL_apply (R := ℝ) hx,
    TangentBundle.symmL_trivializationAt_eq_core hx', tangentBundleCore_coordChange_achart]
  have h2 : EqOn (↑(extChartAt 𝓘(ℝ, F) x) ∘ ↑(extChartAt 𝓘(ℝ, F) c.zeroPt).symm) id
      (Metric.ball (0 : F) c.radius) := fun z hz ↦ by
    rw [Function.comp_apply, c.extChartAt_ballOpens_eq x]
    exact (extChartAt 𝓘(ℝ, F) c.zeroPt).right_inv (c.extChartAt_ballOpens_target ▸ hz)
  have hev : (↑(extChartAt 𝓘(ℝ, F) x) ∘ ↑(extChartAt 𝓘(ℝ, F) c.zeroPt).symm) =ᶠ[𝓝 (x : F)] id :=
    Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds x.2) h2
  have hfd : fderivWithin ℝ (↑(extChartAt 𝓘(ℝ, F) x) ∘ ↑(extChartAt 𝓘(ℝ, F) c.zeroPt).symm)
      (range ↑𝓘(ℝ, F)) ((extChartAt 𝓘(ℝ, F) c.zeroPt) x) u = u := by
    rw [c.extChartAt_ballOpens_apply x, ModelWithCorners.range_eq_univ 𝓘(ℝ, F), fderivWithin_univ,
      hev.fderiv_eq, fderiv_id]; rfl
  exact hfd

/-- On `Metric.ball 0 c.radius`, `c.metricAt y` agrees with `c.pullbackMetric ⟨y, hy⟩`. -/
theorem metricAt_eq_pullbackMetric (c : NormalChart g p e) {y : F}
    (hy : y ∈ Metric.ball (0 : F) c.radius) (u w : F) :
    c.metricAt y u w =
      c.pullbackMetric ⟨y, hy⟩
        ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) (⟨y, hy⟩ : c.ballOpens)).symm
          ((NormedSpace.fromTangentSpace y).symm u))
        ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) (⟨y, hy⟩ : c.ballOpens)).symm
          ((NormedSpace.fromTangentSpace y).symm w)) := by
  have hyt : y ∈ (extChartAt 𝓘(ℝ, F) c.zeroPt).target := by rwa [c.extChartAt_ballOpens_target]
  have hsymm : (extChartAt 𝓘(ℝ, F) c.zeroPt).symm y = ⟨y, hy⟩ := by
    ext; exact c.ballOpens.coe_extChartAt_symm_apply c.zeroPt hyt
  rw [metricAt, c.pullbackMetric.chartMetric_apply hyt, hsymm,
    c.symm_trivializationAt_ballOpens, c.symm_trivializationAt_ballOpens]

omit [FiniteDimensional ℝ E] in
private lemma apply_eq_of_point_eq {x y : M} (hxy : x = y)
    {u : TangentSpace I x} {u' : TangentSpace I y} (hu : (u : E) = (u' : E))
    {w : TangentSpace I x} {w' : TangentSpace I y} (hw : (w : E) = (w' : E)) :
    g x u w = g y u' w' := by
  subst hxy; have hu' : u = u' := hu; have hw' : w = w' := hw; rw [hu', hw']

/-- On `Metric.ball 0 c.radius`, `c.metricAt y u w` is the pullback of `g` along
`z ↦ g.exp p (e z)`. -/
theorem metricAt_apply [I.Boundaryless] [T2Space M] (c : NormalChart g p e) {y : F}
    (hy : y ∈ Metric.ball (0 : F) c.radius) (u w : F) :
    c.metricAt y u w =
      g (g.exp p (e y))
        (mfderiv 𝓘(ℝ, F) I (fun z : F ↦ g.exp p (e z)) y u)
        (mfderiv 𝓘(ℝ, F) I (fun z : F ↦ g.exp p (e z)) y w) := by
  rw [c.metricAt_eq_pullbackMetric hy, pullbackMetric_apply]
  exact apply_eq_of_point_eq (g := g) (c.coe_toDiffeomorph ⟨y, hy⟩)
    (c.mfderiv_toDiffeomorph_eq ⟨y, hy⟩ u) (c.mfderiv_toDiffeomorph_eq ⟨y, hy⟩ w)

/-- At the origin `0 : F`, `c.metricAt 0 u w = g p (e u) (e w)`. -/
@[simp] theorem metricAt_zero [I.Boundaryless] [T2Space M]
    (c : NormalChart g p e) (u w : F) :
    c.metricAt 0 u w = g p (e u) (e w) := by
  rw [c.metricAt_apply (Metric.mem_ball_self c.radius_pos)]
  exact apply_eq_of_point_eq (g := g) (by rw [map_zero, g.exp_zero])
    (g.mfderiv_exp_comp_apply_zero p e.toContinuousLinearMap u)
    (g.mfderiv_exp_comp_apply_zero p e.toContinuousLinearMap w)

/-- On `Metric.ball 0 c.radius`, `c.metricAt y` is symmetric. -/
theorem isSymm_metricAt (c : NormalChart g p e) {y : F}
    (hy : y ∈ Metric.ball (0 : F) c.radius) :
    (c.metricAt y).toBilinForm.IsSymm :=
  LinearMap.BilinForm.isSymm_iff.mpr
    (c.pullbackMetric.isSymm_chartMetric (c.extChartAt_ballOpens_target ▸ hy))

/-- On `Metric.ball 0 c.radius`, `c.metricAt y` is symmetric near `y`. -/
theorem eventually_isSymm_metricAt (c : NormalChart g p e) {y : F}
    (hy : y ∈ Metric.ball (0 : F) c.radius) :
    ∀ᶠ z in 𝓝 y, (c.metricAt z).toBilinForm.IsSymm :=
  eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun _ hz ↦ c.isSymm_metricAt hz

/-- On `Metric.ball 0 c.radius`, `c.metricAt y` is nondegenerate. -/
theorem nondegenerate_metricAt (c : NormalChart g p e) {y : F}
    (hy : y ∈ Metric.ball (0 : F) c.radius) :
    (c.metricAt y).toBilinForm.Nondegenerate :=
  c.pullbackMetric.nondegenerate_chartMetric (c.extChartAt_ballOpens_target ▸ hy)

/-- The coordinate metric `c.metricAt` is smooth (`C^∞`) on `Metric.ball 0 c.radius`. -/
theorem contDiffOn_metricAt (c : NormalChart g p e) :
    ContDiffOn ℝ ∞ c.metricAt (Metric.ball (0 : F) c.radius) :=
  c.extChartAt_ballOpens_target ▸ c.pullbackMetric.contDiffOn_chartMetric c.zeroPt

/-- At every point of `Metric.ball 0 c.radius`, `c.metricAt` is smooth (`C^∞`). -/
theorem contDiffAt_metricAt (c : NormalChart g p e) {y : F}
    (hy : y ∈ Metric.ball (0 : F) c.radius) :
    ContDiffAt ℝ ∞ c.metricAt y :=
  c.contDiffOn_metricAt.contDiffAt (Metric.isOpen_ball.mem_nhds hy)

/-- For every `r ∈ Metric.ball 0 c.radius` and `t ∈ [-1, 1]`, `t • r ∈ Metric.ball 0 c.radius`. -/
theorem smul_mem_ball (c : NormalChart g p e) {r : F} (hr : r ∈ Metric.ball (0 : F) c.radius)
    {t : ℝ} (ht : |t| ≤ 1) : t • r ∈ Metric.ball (0 : F) c.radius := by
  rw [Metric.mem_ball, dist_zero_right] at hr ⊢
  calc ‖t • r‖ = |t| * ‖r‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ 1 * ‖r‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg r)
    _ < c.radius := by linarith

private lemma isPseudoGeodesicCurveOn_congr
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
    {g₀ : ContMDiffNondegenerateMetric (I := I₀) (M := M₀)} {γ₁ γ₂ : ℝ → M₀} {s : Set ℝ}
    (h₁ : g₀.IsPseudoGeodesicCurveOn γ₁ s) (heq : EqOn γ₂ γ₁ s) :
    g₀.IsPseudoGeodesicCurveOn γ₂ s := by
  have hs := h₁.uniqueDiffOn; rw [isPseudoGeodesicCurveOn_iff_chart hs] at h₁ ⊢
  refine ⟨h₁.1.congr heq, fun r hr ↦ ?_⟩
  have heq_chart : EqOn (extChartAt I₀ (γ₂ r) ∘ γ₂) (extChartAt I₀ (γ₁ r) ∘ γ₁) s :=
    fun t ht ↦ by simp [heq hr, heq ht]
  have hd1 : EqOn (derivWithin (extChartAt I₀ (γ₂ r) ∘ γ₂) s)
      (derivWithin (extChartAt I₀ (γ₁ r) ∘ γ₁) s) s :=
    fun t ht ↦ derivWithin_congr heq_chart (heq_chart ht)
  rw [derivWithin_congr hd1 (hd1 hr), hd1 hr, heq hr]; exact h₁.2 r hr

private lemma isPseudoGeodesicCurveOn_radialRay_Ioo_of_maps [I.Boundaryless] [T2Space M]
    (c : NormalChart g p e) {r : F} {a b : ℝ}
    (hmaps : ∀ t ∈ Ioo a b, t • r ∈ Metric.ball (0 : F) c.radius) {γ : ℝ → c.ballOpens}
    (hval : EqOn ((Subtype.val : c.ballOpens → F) ∘ γ) (fun t : ℝ ↦ t • r) (Ioo a b)) :
    c.pullbackMetric.IsPseudoGeodesicCurveOn γ (Ioo a b) := by
  have hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ γ (Ioo a b) := by
    rw [← TauCeti.ContMDiffOn.subtypeVal_comp_iff c.ballOpens]
    exact ((contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const)).contMDiffOn).congr hval
  have hsub_int : Ioo a b ⊆ g.pseudoGeodesicInterval p (e r) := fun t ht ↦
    g.mem_pseudoGeodesicInterval_iff_smul_mem_expDomain.mpr
      (by rw [← map_smul]; exact c.mapsTo_expDomain (hmaps t ht))
  have hgeoM := isPseudoGeodesicCurveOn_congr (γ₂ := (Subtype.val ∘ c.toDiffeomorph) ∘ γ)
    ((g.isPseudoGeodesicCurveOnFrom_maximalPseudoGeodesic p (e r)).isPseudoGeodesicCurveOn
      |>.mono (uniqueDiffOn_Ioo _ _) hsub_int) fun t ht ↦ by
        simp only [Function.comp_apply]
        rw [c.coe_toDiffeomorph, show (γ t : F) = t • r from hval ht, map_smul, g.exp_smul]
  exact ⟨uniqueDiffOn_Ioo _ _, hγ_smooth.of_le (by simp), fun t ht ↦
    (c.isLocalIsometry_val_comp_toDiffeomorph.accelerationWithin_comp_eq_zero_iff
      c.pullbackMetric.isLeviCivitaConnection_leviCivitaConnection
      g.isLeviCivitaConnection_leviCivitaConnection (uniqueDiffOn_Ioo _ _)
      (hγ_smooth.of_le (by simp)) ht).mp (hgeoM.accelerationWithin_eq_zero t ht)⟩

private lemma exists_radial_Ioo_mem_ball (c : NormalChart g p e) {r : F}
    (hr : r ∈ Metric.ball (0 : F) c.radius) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo (-ε) (1 + ε), t • r ∈ Metric.ball (0 : F) c.radius := by
  rcases eq_or_ne r 0 with rfl | hr0
  · exact ⟨1, one_pos, fun _ _ ↦ by simp [c.radius_pos]⟩
  · have hpos : 0 < ‖r‖ := norm_pos_iff.mpr hr0
    have hlt : 1 < c.radius / ‖r‖ := by
      rw [lt_div_iff₀ hpos, one_mul]; simpa [Metric.mem_ball, dist_zero_right] using hr
    refine ⟨(c.radius / ‖r‖ - 1) / 2, by linarith, fun t ht ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, ← lt_div_iff₀ hpos]
    exact abs_lt.mpr ⟨by linarith [ht.1, div_pos c.radius_pos hpos], by linarith [ht.2]⟩

/-- **Radial rays are geodesics of `c.pullbackMetric`.** For `r ∈ Metric.ball 0 c.radius`, the
radial ray `t ↦ t • r` (clamped outside `[-1, 1]`) is a geodesic on `Ioo (-1) 1`. -/
theorem isPseudoGeodesicCurveOn_radialRay_Ioo [I.Boundaryless] [T2Space M]
    (c : NormalChart g p e) {r : F} (hr : r ∈ Metric.ball (0 : F) c.radius) :
    c.pullbackMetric.IsPseudoGeodesicCurveOn
      (fun t : ℝ ↦ if ht : |t| ≤ 1 then ⟨t • r, c.smul_mem_ball hr ht⟩ else c.zeroPt)
      (Ioo (-1 : ℝ) 1) :=
  c.isPseudoGeodesicCurveOn_radialRay_Ioo_of_maps
    (fun _ ht ↦ c.smul_mem_ball hr (abs_le.mpr ⟨ht.1.le, ht.2.le⟩))
    (fun _ ht ↦ by simp [abs_le.mpr ⟨ht.1.le, ht.2.le⟩])

/-- Radial rays on `[0, 1]` are geodesics of `c.pullbackMetric`. -/
theorem isPseudoGeodesicCurveOn_radialRay [I.Boundaryless] [T2Space M]
    (c : NormalChart g p e) {r : F} (hr : r ∈ Metric.ball (0 : F) c.radius) :
    c.pullbackMetric.IsPseudoGeodesicCurveOn
      (fun t : ℝ ↦ if ht : t ∈ Icc (0 : ℝ) 1 then
        ⟨t • r, c.smul_mem_ball hr (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)⟩ else c.zeroPt)
      (Icc (0 : ℝ) 1) := by
  obtain ⟨ε, hε, hball_ext⟩ := c.exists_radial_Ioo_mem_ball hr
  let γ₁ : ℝ → c.ballOpens :=
    fun t ↦ if ht : t ∈ Ioo (-ε) (1 + ε) then ⟨t • r, hball_ext t ht⟩ else c.zeroPt
  have hval : EqOn ((Subtype.val : c.ballOpens → F) ∘ γ₁) (fun t : ℝ ↦ t • r)
      (Ioo (-ε) (1 + ε)) := fun t ht ↦ congrArg Subtype.val (dite_eq_left ht)
  refine isPseudoGeodesicCurveOn_congr
    ((c.isPseudoGeodesicCurveOn_radialRay_Ioo_of_maps hball_ext hval).mono
      (uniqueDiffOn_Icc zero_lt_one) (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    fun t ht ↦ ?_
  have ht' : t ∈ Ioo (-ε) (1 + ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hleft : (if h : t ∈ Icc (0 : ℝ) 1 then
      (⟨t • r, c.smul_mem_ball hr (abs_le.mpr ⟨by linarith [h.1], h.2⟩)⟩ : c.ballOpens)
      else c.zeroPt) = ⟨t • r, c.smul_mem_ball hr (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)⟩ :=
    dite_eq_left ht
  have hright : γ₁ t = ⟨t • r, hball_ext t ht'⟩ := dite_eq_left ht'
  rw [hleft, hright]

/-- In the normal coordinate ball chart, `pullbackMetric.chartMetric x` agrees with `c.metricAt`
on a neighborhood of `x`. -/
theorem chartMetric_ballOpens_eq (c : NormalChart g p e) (x : c.ballOpens) :
    c.pullbackMetric.chartMetric x =ᶠ[𝓝 (x : F)] c.metricAt := by
  filter_upwards [Metric.isOpen_ball.mem_nhds x.2] with z hz
  have hz' : z ∈ (extChartAt 𝓘(ℝ, F) c.zeroPt).target := by rwa [c.extChartAt_ballOpens_target]
  have hz_x : z ∈ (extChartAt 𝓘(ℝ, F) x).target := by rwa [c.extChartAt_ballOpens_eq]
  have hsym_x : (extChartAt 𝓘(ℝ, F) x).symm z = ⟨z, hz⟩ := by
    rw [c.extChartAt_ballOpens_eq]; ext; exact c.ballOpens.coe_extChartAt_symm_apply c.zeroPt hz'
  have hsym_0 : (extChartAt 𝓘(ℝ, F) c.zeroPt).symm z = ⟨z, hz⟩ := by
    ext; exact c.ballOpens.coe_extChartAt_symm_apply c.zeroPt hz'
  have htriv (v : F) :
      (trivializationAt F (TangentSpace 𝓘(ℝ, F)) x).symm ⟨z, hz⟩ v =
        (trivializationAt F (TangentSpace 𝓘(ℝ, F)) c.zeroPt).symm ⟨z, hz⟩ v := by
    have hach : achart F x = achart F c.zeroPt := by
      ext1; exact c.chartAt_ballOpens_eq x
    rw [TangentBundle.trivializationAt_eq_localTriv, TangentBundle.trivializationAt_eq_localTriv,
      hach]
  ext u w
  rw [metricAt, c.pullbackMetric.chartMetric_apply hz_x, c.pullbackMetric.chartMetric_apply hz',
    hsym_x, hsym_0, htriv u, htriv w]

/-- In normal coordinates, `Γ_r(r, r) = 0` for every `r ∈ Metric.ball 0 c.radius`. -/
theorem christoffelSecondKind_radial_self [I.Boundaryless] [T2Space M]
    (c : NormalChart g p e) {r : F} (hr : r ∈ Metric.ball (0 : F) c.radius) :
    christoffelSecondKind c.metricAt r r r = 0 := by
  obtain ⟨ε, hε, hball_ext⟩ := c.exists_radial_Ioo_mem_ball hr
  let γ₁ : ℝ → c.ballOpens :=
    fun t ↦ if ht : t ∈ Ioo (-ε) (1 + ε) then ⟨t • r, hball_ext t ht⟩ else c.zeroPt
  have hval : EqOn ((Subtype.val : c.ballOpens → F) ∘ γ₁) (fun t : ℝ ↦ t • r)
      (Ioo (-ε) (1 + ε)) := fun t ht ↦ congrArg Subtype.val (dite_eq_left ht)
  have hgeo := c.isPseudoGeodesicCurveOn_radialRay_Ioo_of_maps hball_ext hval
  rw [isPseudoGeodesicCurveOn_iff_chart (uniqueDiffOn_Ioo _ _)] at hgeo
  have h1mem : (1 : ℝ) ∈ Ioo (-ε) (1 + ε) := ⟨by linarith, by linarith⟩
  have heq1 := hgeo.2 1 h1mem
  have hγ1 : γ₁ 1 = ⟨r, hr⟩ :=
    Subtype.ext ((congrArg Subtype.val (dite_eq_left h1mem)).trans (one_smul ℝ r))
  have hchart_eq : EqOn (extChartAt 𝓘(ℝ, F) (γ₁ 1) ∘ γ₁) (fun t : ℝ ↦ t • r)
      (Ioo (-ε) (1 + ε)) := fun t ht ↦ by
    rw [Function.comp_apply, c.extChartAt_ballOpens_eq, c.extChartAt_ballOpens_apply]; exact hval ht
  have hd1_eq : EqOn (derivWithin (extChartAt 𝓘(ℝ, F) (γ₁ 1) ∘ γ₁) (Ioo (-ε) (1 + ε)))
      (fun _ : ℝ ↦ r) (Ioo (-ε) (1 + ε)) := fun t ht ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ s • r) r t := by simpa using (hasDerivAt_id t).smul_const r
    rw [derivWithin_congr hchart_eq (hchart_eq ht),
      derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht), hd.deriv]
  have hd2_1 : derivWithin (derivWithin (extChartAt 𝓘(ℝ, F) (γ₁ 1) ∘ γ₁) (Ioo (-ε) (1 + ε)))
      (Ioo (-ε) (1 + ε)) 1 = 0 := by
    rw [derivWithin_congr hd1_eq (hd1_eq h1mem), derivWithin_fun_const]; simp
  have hd1_1 : derivWithin (extChartAt 𝓘(ℝ, F) (γ₁ 1) ∘ γ₁) (Ioo (-ε) (1 + ε)) 1 = r :=
    hd1_eq h1mem
  rw [hd2_1, hd1_1, zero_add] at heq1
  have hcr := c.pullbackMetric.isLeviCivitaConnection_leviCivitaConnection
    |>.christoffelMap_apply_eq_christoffelSecondKind (finBasis ℝ F)
      (x₀ := γ₁ 1) (y := γ₁ 1) (mem_extChartAt_source _)
      (by rw [ModelWithCorners.range_eq_univ, interior_univ]; exact mem_univ _) r r
  have hcm_eq := c.chartMetric_ballOpens_eq (γ₁ 1)
  have hpt : (extChartAt 𝓘(ℝ, F) (γ₁ 1)) (γ₁ 1) = r := by
    rw [c.extChartAt_ballOpens_eq, c.extChartAt_ballOpens_apply, hγ1]
  rw [hcr, hpt] at heq1
  have hγ1_val : (γ₁ 1 : F) = r := by rw [hγ1]
  rw [hγ1_val] at hcm_eq
  rw [christoffelSecondKind_def, hcm_eq.self_of_nhds, hcm_eq.fderiv_eq,
    ← christoffelSecondKind_def] at heq1
  exact heq1

/-- At the origin `0 : F` of a normal chart, all Christoffel symbols vanish. -/
@[simp] theorem christoffelSecondKind_zero [I.Boundaryless] [T2Space M]
    (c : NormalChart g p e) :
    christoffelSecondKind c.metricAt 0 = 0 := by
  have hself : ∀ v : F, christoffelSecondKind c.metricAt 0 v v = 0 := fun v ↦ by
    have hΓ : ContDiffAt ℝ ∞ (christoffelSecondKind c.metricAt) 0 :=
      contDiffAt_christoffelSecondKind (c.contDiffAt_metricAt (Metric.mem_ball_self c.radius_pos))
        (by simp) (c.nondegenerate_metricAt (Metric.mem_ball_self c.radius_pos))
    have htv : Continuous (fun t : ℝ ↦ t • v) := continuous_id.smul continuous_const
    have hΓ0 : ContinuousAt (christoffelSecondKind c.metricAt) ((fun t : ℝ ↦ t • v) 0) := by
      simpa only [zero_smul] using hΓ.continuousAt
    have hcomp : ContinuousAt (fun t : ℝ ↦ christoffelSecondKind c.metricAt (t • v)) 0 :=
      ContinuousAt.comp hΓ0 htv.continuousAt
    have hcont : ContinuousAt (fun t : ℝ ↦ christoffelSecondKind c.metricAt (t • v) v v) 0 :=
      (hcomp.clm_apply continuousAt_const).clm_apply continuousAt_const
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        christoffelSecondKind c.metricAt (t • v) v v = 0 := by
      have hball : (fun t : ℝ ↦ t • v) ⁻¹' Metric.ball (0 : F) c.radius ∈ 𝓝 (0 : ℝ) :=
        htv.continuousAt.preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds (by simpa [zero_smul] using c.radius_pos))
      filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with t ht ht0
      have htne : t ≠ 0 := ht0
      have h0 := c.christoffelSecondKind_radial_self ht
      simp only [map_smul, smul_apply, smul_eq_zero, htne, false_or] at h0
      exact h0
    have hlim := tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    simpa only [zero_smul] using hlim
  ext u v
  have hpol := hself (u + v)
  simp only [map_add, add_apply, hself u, hself v, zero_add, add_zero] at hpol
  rw [christoffelSecondKind_comm (c.eventually_isSymm_metricAt (Metric.mem_ball_self c.radius_pos))
    v u, ← two_smul ℝ, smul_eq_zero] at hpol
  exact hpol.resolve_left two_ne_zero

/-- At the origin `0 : F` of a normal chart, all first partial derivatives of `c.metricAt`
vanish: `fderiv ℝ c.metricAt 0 = 0`. -/
@[simp] theorem fderiv_metricAt_zero [I.Boundaryless] [T2Space M] (c : NormalChart g p e) :
    fderiv ℝ c.metricAt 0 = 0 := by
  ext u v w
  rw [fderiv_apply_eq_christoffelSecondKind_add
    (c.eventually_isSymm_metricAt (Metric.mem_ball_self c.radius_pos))
    (c.nondegenerate_metricAt (Metric.mem_ball_self c.radius_pos))]
  simp [c.christoffelSecondKind_zero]

/-- **Gauss's radial lemma in normal coordinates.** For every `r ∈ Metric.ball 0 c.radius` and
every `w : F`, `c.metricAt r r w = c.metricAt 0 r w`. -/
theorem gauss_radial_lemma [I.Boundaryless] [T2Space M] (c : NormalChart g p e)
    {r : F} (hr : r ∈ Metric.ball (0 : F) c.radius) (w : F) :
    c.metricAt r r w = c.metricAt 0 r w := by
  have hspeed (y : F) (hy : y ∈ Metric.ball (0 : F) c.radius) :
      c.metricAt y y y = c.metricAt 0 y y := by
    let γ : ℝ → c.ballOpens :=
      fun t ↦ if ht : t ∈ Icc (0 : ℝ) 1 then
        ⟨t • y, c.smul_mem_ball hy (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)⟩ else c.zeroPt
    have hgeo := c.isPseudoGeodesicCurveOn_radialRay hy
    have hconst := hgeo.apply_curveVelocityWithin_eq_of_isPreconnected isPreconnected_Icc
      ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    have hvel (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        c.pullbackMetric (γ t) (curveVelocityWithin 𝓘(ℝ, F) γ (Icc 0 1) t)
          (curveVelocityWithin 𝓘(ℝ, F) γ (Icc 0 1) t) = c.metricAt (t • y) y y := by
      have hsub : EqOn ((Subtype.val : c.ballOpens → F) ∘ γ) (fun s : ℝ ↦ s • y) (Icc 0 1) :=
        fun s hs ↦ congrArg Subtype.val (dite_eq_left hs)
      have hsm := c.smul_mem_ball hy (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
      have hv_eq : (curveVelocityWithin 𝓘(ℝ, F) γ (Icc 0 1) t : F) =
          ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) (⟨t • y, hsm⟩ : c.ballOpens)).symm
            ((NormedSpace.fromTangentSpace (t • y)).symm y) : F) := by
        have hd : HasDerivWithinAt (fun s : ℝ ↦ s • y) y (Icc 0 1) t := by
          simpa using ((hasDerivAt_id t).smul_const y).hasDerivWithinAt
        have hmap := curveVelocityWithin_map (I := 𝓘(ℝ, F)) (J := 𝓘(ℝ, F))
          (f := (Subtype.val : c.ballOpens → F))
          (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
          ((uniqueDiffOn_Icc zero_lt_one) t ht) (hgeo.mdifferentiableOn t ht)
        rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at hmap
        have hsc : (curveVelocityWithin 𝓘(ℝ, F) ((Subtype.val : c.ballOpens → F) ∘ γ)
            (Icc 0 1) t : F) = y := by
          rw [curveVelocityWithin_eq_derivWithin, derivWithin_congr hsub (hsub ht),
            hd.derivWithin ((uniqueDiffOn_Icc zero_lt_one) t ht)]
        have h1 : (curveVelocityWithin 𝓘(ℝ, F) γ (Icc 0 1) t : F) = y := by
          have h1' := congrArg (fun q : TangentSpace 𝓘(ℝ, F) (γ t : F) ↦ (q : F)) hmap
          rw [tangentSpaceOpenEquiv_apply] at h1'
          exact h1'.symm.trans hsc
        rw [tangentSpaceOpenEquiv_symm_apply]
        exact h1
      have hγt : γ t = ⟨t • y, hsm⟩ := dite_eq_left ht
      rw [c.metricAt_eq_pullbackMetric hsm y y]
      exact apply_eq_of_point_eq (g := c.pullbackMetric) hγt hv_eq (by exact hv_eq)
    simpa only [one_smul, zero_smul] using
      (hvel 1 ⟨zero_le_one, le_rfl⟩).symm.trans
        (hconst.trans (hvel 0 ⟨le_rfl, zero_le_one⟩))
  have hpde (y : F) (hy : y ∈ Metric.ball (0 : F) c.radius) :
      fderiv ℝ c.metricAt y y y w + c.metricAt y y w = c.metricAt 0 y w := by
    have hdiff : DifferentiableAt ℝ c.metricAt y :=
      (c.contDiffAt_metricAt hy).differentiableAt (by simp)
    have hspd_ev : (fun z : F ↦ c.metricAt z z z) =ᶠ[𝓝 y] fun z : F ↦ c.metricAt 0 z z :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) hspeed
    let L : F →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ y).comp ((fderiv ℝ c.metricAt y).flip y) +
        (2 : ℝ) • c.metricAt y y
    have hL : HasFDerivAt (fun z : F ↦ c.metricAt z z z) L y := by
      have h1 := (hdiff.hasFDerivAt.clm_apply (hasFDerivAt_id y)).clm_apply (hasFDerivAt_id y)
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply, add_apply,
        smul_apply, smul_eq_mul, id]
      have hsymm := (c.isSymm_metricAt hy).eq v y
      change c.metricAt y v y = c.metricAt y y v at hsymm
      rw [hsymm]; ring
    have hR : HasFDerivAt (fun z : F ↦ c.metricAt 0 z z)
        ((2 : ℝ) • c.metricAt 0 y) y := by
      have h2 := ((hasFDerivAt_const (c.metricAt 0) y).clm_apply (hasFDerivAt_id y)).clm_apply
        (hasFDerivAt_id y)
      refine h2.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        add_apply, ContinuousLinearMap.flip_apply, zero_apply,
        add_zero, smul_apply, smul_eq_mul, id]
      have hsymm := (c.isSymm_metricAt (Metric.mem_ball_self c.radius_pos)).eq v y
      change c.metricAt 0 v y = c.metricAt 0 y v at hsymm
      rw [hsymm]; ring
    have hder := congrArg (fun Φ : F →L[ℝ] ℝ ↦ Φ w) (hL.unique (hR.congr_of_eventuallyEq hspd_ev))
    have hkos : fderiv ℝ c.metricAt y w y y = 2 * fderiv ℝ c.metricAt y y y w := by
      have h0 : c.metricAt y (christoffelSecondKind c.metricAt y y y) w = 0 := by
        rw [c.christoffelSecondKind_radial_self hy, map_zero, zero_apply]
      rw [apply_christoffelSecondKind (c.nondegenerate_metricAt hy),
        christoffelFirstKind_apply] at h0
      linarith
    simp only [L, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.flip_apply, smul_apply,
      smul_eq_mul] at hder
    linarith
  obtain ⟨ε, hε, hball_ext⟩ := c.exists_radial_Ioo_mem_ball hr
  let φ : ℝ → ℝ := fun t ↦ t * (c.metricAt (t • r) r w - c.metricAt 0 r w)
  have hφ_deriv (t : ℝ) (ht : t ∈ Ioo (-ε) (1 + ε)) : HasDerivAt φ 0 t := by
    have hball : t • r ∈ Metric.ball (0 : F) c.radius := hball_ext t ht
    have hlin : HasDerivAt (fun s : ℝ ↦ s • r) r t := by
      simpa using (hasDerivAt_id t).smul_const r
    have hG : HasDerivAt (fun s : ℝ ↦ c.metricAt (s • r) r w - c.metricAt 0 r w)
        (fderiv ℝ c.metricAt (t • r) r r w) t := by
      have hd : HasFDerivAt (fun s : ℝ ↦ c.metricAt (s • r) r w - c.metricAt 0 r w)
          ((1 : ℝ →L[ℝ] ℝ).smulRight (fderiv ℝ c.metricAt (t • r) r r w)) t := by
        have h := (((((c.contDiffAt_metricAt hball).differentiableAt (by simp)).hasFDerivAt.comp
          t hlin.hasFDerivAt).clm_apply (hasFDerivAt_const r t)).clm_apply
            (hasFDerivAt_const w t)).sub_const (c.metricAt 0 r w)
        exact h.congr_fderiv (ContinuousLinearMap.ext fun a ↦ by simp)
      simpa using hd.hasDerivAt
    refine ((hasDerivAt_id t).mul hG).congr_deriv ?_
    have hpd := hpde (t • r) hball
    simp only [map_smul, smul_apply, smul_eq_mul] at hpd
    have hmul : t * fderiv ℝ c.metricAt (t • r) r r w + c.metricAt (t • r) r w -
        c.metricAt 0 r w = 0 := by
      rcases eq_or_ne t 0 with rfl | ht0
      · simp
      · have hpd' := congrArg (· * t⁻¹) hpd
        field_simp at hpd' ⊢; linarith
    change 1 * (c.metricAt (t • r) r w - c.metricAt 0 r w) +
      t * fderiv ℝ c.metricAt (t • r) r r w = 0
    linarith
  have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1) := fun t ht ↦
    (hφ_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt
  have hφ_right : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt φ 0 (Ici t) t := fun t ht ↦
    (hφ_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivWithinAt
  have hconst := constant_of_has_deriv_right_zero hφ_cont hφ_right 1 ⟨zero_le_one, le_rfl⟩
  simpa [φ, sub_eq_zero] using hconst

end NormalChart

end NormalChartTheory

end PseudoRiemannian

end
