/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Boundary.Charts
public import TauCeti.KnotTheory.SeifertSurface.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Diffeomorph
import TauCeti.Geometry.Manifold.Boundary.Collar.Diffeomorph
import TauCeti.Geometry.Manifold.Boundary.Collar.Local
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Immersion.Diffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Smooth inward pushes into the interior of a bordered surface

Given a compact smooth 2-manifold `M` with boundary modelled on `EuclideanHalfSpace 2`, we equip
its manifold interior with a boundaryless smooth `E2`-manifold structure
(`TauCeti.InteriorManifold M`) and construct a smooth 1-parameter family of injective maps
`F : ℝ → M → M` with everywhere invertible differential such that `F 0 = id` and
`F 1 (M) ⊆ interior M`. We also provide the immersion composition lemma through a boundaryless
intermediate manifold and extract a smooth boundary diffeomorphism `∂S ≃ₘ S¹` from a Seifert
surface.

## Main definitions and results

* `TauCeti.InteriorManifold`: boundaryless smooth 2-manifold structure on the interior of `M`.
* `TauCeti.exists_globalInwardPush`: constructs the smooth 1-parameter inward push `F` and its
  lift `fInt : M → InteriorManifold M`.
* `TauCeti.isSmoothEmbedding_comp_interiorManifold`: composes a smooth embedding of a bordered
  manifold into `InteriorManifold M` with a smooth embedding of `M` into a boundaryless manifold.
* `TauCeti.boundaryDiffeomorphCircle_of_seifertSurface`: produces a smooth diffeomorphism
  `∂S ≃ₘ S¹` compatible with the Seifert surface embedding.
-/

noncomputable section

open Metric Module Set Function Filter Topology Manifold
open scoped Manifold ContDiff

namespace TauCeti

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private local instance : Fact (finrank ℝ E2 = 2) := ⟨finrank_euclideanSpace_fin⟩

private local instance : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩

/-! ### Part 1: Boundaryless smooth manifold structure on the interior of `M` -/

/-- Wrapper around the manifold interior of a surface with boundary, carrying a boundaryless `E2`
atlas without clashing with the subtype `EuclideanHalfSpace 2` charted-space instance. -/
public structure InteriorManifold (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] where
  /-- The underlying point of the manifold interior. -/
  val : ↥((𝓡∂ 2).interior M)

namespace InteriorManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]

public instance instTopologicalSpace : TopologicalSpace (InteriorManifold M) :=
  TopologicalSpace.induced InteriorManifold.val inferInstance

/-- The canonical inclusion `InteriorManifold M → M`. -/
@[expose] public def coeM (x : InteriorManifold M) : M := x.val.1

@[simp] public theorem coeM_mk (x : ↥((𝓡∂ 2).interior M)) : coeM ⟨x⟩ = x.1 := rfl

public theorem coeM_injective : Injective (coeM (M := M)) := fun a b h => by
  cases a
  cases b
  congr
  exact Subtype.ext h

private theorem isOpenEmbedding_val : IsOpenEmbedding (InteriorManifold.val (M := M)) where
  eq_induced := rfl
  injective := fun a b h => by cases a; cases b; cases h; rfl
  isOpen_range := by
    convert isOpen_univ
    ext y
    exact ⟨fun _ => mem_univ _, fun _ => ⟨⟨y⟩, rfl⟩⟩

public theorem isOpenEmbedding_coeM [IsManifold (𝓡∂ 2) 1 M] :
    IsOpenEmbedding (coeM (M := M)) :=
  ((𝓡∂ 2).isOpen_interior (M := M) one_ne_zero).isOpenEmbedding_subtypeVal.comp
    isOpenEmbedding_val

public theorem continuous_coeM [IsManifold (𝓡∂ 2) 1 M] : Continuous (coeM (M := M)) :=
  isOpenEmbedding_coeM.continuous

public instance instT2Space [T2Space M] : T2Space (InteriorManifold M) :=
  isOpenEmbedding_val.isEmbedding.t2Space

public instance instSecondCountable [SecondCountableTopology M] :
    SecondCountableTopology (InteriorManifold M) :=
  isOpenEmbedding_val.isEmbedding.secondCountableTopology

/-- Interior chart of `InteriorManifold M` induced by a half-space chart `e` of `M`. -/
@[expose] public def chartOf [IsManifold (𝓡∂ 2) ∞ M] (x₀ : InteriorManifold M)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2))
    (he : e ∈ atlas (EuclideanHalfSpace 2) M) :
    OpenPartialHomeomorph (InteriorManifold M) (EuclideanSpace ℝ (Fin 2)) where
  toFun := fun x => (e x.val.1).1
  invFun := fun v => by
    let _ := he
    classical
    exact if hv : 0 < v 0 ∧ (𝓡∂ 2).symm v ∈ e.target then
      ⟨⟨e.symm ((𝓡∂ 2).symm v), by
        have hsrc : e.symm ((𝓡∂ 2).symm v) ∈ e.source := e.map_target hv.2
        change (𝓡∂ 2).IsInteriorPoint (e.symm ((𝓡∂ 2).symm v))
        rw [ModelWithCorners.isInteriorPoint_euclideanHalfSpace_iff hsrc,
          e.right_inv hv.2, modelWithCornersEuclideanHalfSpace_symm_apply_of_le hv.1.le]
        exact hv.1⟩⟩
    else x₀
  source := {x : InteriorManifold M | x.val.1 ∈ e.source}
  target := {v : EuclideanSpace ℝ (Fin 2) | 0 < v 0 ∧ (𝓡∂ 2).symm v ∈ e.target}
  map_source' := fun x hx => by
    have hpos : 0 < (e x.val.1).1 0 :=
      (ModelWithCorners.isInteriorPoint_euclideanHalfSpace_iff hx).1 x.val.2
    refine ⟨hpos, ?_⟩
    have hsymm : (𝓡∂ 2).symm (e x.val.1).1 = e x.val.1 := (𝓡∂ 2).left_inv (e x.val.1)
    rw [hsymm]
    exact e.map_source hx
  map_target' := fun v hv => by
    have hv' : 0 < v 0 ∧ (𝓡∂ 2).symm v ∈ e.target := hv
    simp only [mem_ofPred_eq, dite_eq_left hv']
    exact e.map_target hv'.2
  left_inv' := fun x hx => by
    have hpos : 0 < (e x.val.1).1 0 :=
      (ModelWithCorners.isInteriorPoint_euclideanHalfSpace_iff hx).1 x.val.2
    have hsymm : (𝓡∂ 2).symm (e x.val.1).1 = e x.val.1 := (𝓡∂ 2).left_inv (e x.val.1)
    have hv : 0 < (e x.val.1).1 0 ∧ (𝓡∂ 2).symm (e x.val.1).1 ∈ e.target :=
      ⟨hpos, by rw [hsymm]; exact e.map_source hx⟩
    simp only [dite_eq_left hv]
    cases x with | mk val =>
    congr 1
    apply Subtype.ext
    dsimp only
    rw [hsymm, e.left_inv hx]
  right_inv' := fun v hv => by
    have hv' : 0 < v 0 ∧ (𝓡∂ 2).symm v ∈ e.target := hv
    simp only [dite_eq_left hv']
    rw [e.right_inv hv'.2, modelWithCornersEuclideanHalfSpace_symm_apply_of_le hv'.1.le]
  open_source := e.open_source.preimage continuous_coeM
  open_target := by
    have h1 : IsOpen {v : EuclideanSpace ℝ (Fin 2) | 0 < v 0} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous
    have hsub : {v : EuclideanSpace ℝ (Fin 2) | 0 < v 0} ⊆ range (𝓡∂ 2) := fun v hv => by
      rw [range_modelWithCornersEuclideanHalfSpace]
      have hv' : 0 < v 0 := hv
      exact hv'.le
    have hcont : ContinuousOn (𝓡∂ 2).symm {v : EuclideanSpace ℝ (Fin 2) | 0 < v 0} :=
      (𝓡∂ 2).continuousOn_symm.mono hsub
    exact hcont.isOpen_inter_preimage h1 e.open_target
  continuousOn_toFun :=
    continuous_subtype_val.comp_continuousOn
      (e.continuousOn_toFun.comp continuous_coeM.continuousOn fun _ hx => hx)
  continuousOn_invFun := by
    have hsub : {v : EuclideanSpace ℝ (Fin 2) | 0 < v 0 ∧ (𝓡∂ 2).symm v ∈ e.target} ⊆
        range (𝓡∂ 2) := fun v hv => by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hv.1.le
    have hsymm : ContinuousOn (fun v : EuclideanSpace ℝ (Fin 2) => e.symm ((𝓡∂ 2).symm v))
        {v : EuclideanSpace ℝ (Fin 2) | 0 < v 0 ∧ (𝓡∂ 2).symm v ∈ e.target} :=
      e.continuousOn_invFun.comp ((𝓡∂ 2).continuousOn_symm.mono hsub) (fun _ hv => hv.2)
    refine (isOpenEmbedding_coeM.isEmbedding.continuousOn_iff).2 ?_
    refine hsymm.congr fun v hv => ?_
    have hv' : 0 < v 0 ∧ (𝓡∂ 2).symm v ∈ e.target := hv
    simp only [Function.comp_apply, coeM, dite_eq_left hv']

@[simp] public theorem chartOf_apply [IsManifold (𝓡∂ 2) ∞ M] (x₀ : InteriorManifold M)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2))
    (he : e ∈ atlas (EuclideanHalfSpace 2) M) (x : InteriorManifold M) :
    chartOf x₀ e he x = (e x.val.1).1 := rfl

private theorem chartOf_symm_apply [IsManifold (𝓡∂ 2) ∞ M] (x₀ : InteriorManifold M)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2))
    (he : e ∈ atlas (EuclideanHalfSpace 2) M) {v : E2}
    (hv : v ∈ (chartOf x₀ e he).target) :
    coeM ((chartOf x₀ e he).symm v) = e.symm ((𝓡∂ 2).symm v) := by
  have hv' : 0 < v 0 ∧ (𝓡∂ 2).symm v ∈ e.target := hv
  change coeM ((chartOf x₀ e he).invFun v) = e.symm ((𝓡∂ 2).symm v)
  dsimp only [chartOf]
  simp only [coeM, dite_eq_left hv']

public noncomputable instance instChartedSpace [IsManifold (𝓡∂ 2) ∞ M] :
    ChartedSpace (EuclideanSpace ℝ (Fin 2)) (InteriorManifold M) where
  atlas := {c | ∃ (x₀ : InteriorManifold M)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2))
    (he : e ∈ atlas (EuclideanHalfSpace 2) M), c = chartOf x₀ e he}
  chartAt x := chartOf x (chartAt (EuclideanHalfSpace 2) x.val.1) (chart_mem_atlas _ x.val.1)
  mem_chart_source x := mem_chart_source (EuclideanHalfSpace 2) x.val.1
  chart_mem_atlas x := ⟨x, chartAt (EuclideanHalfSpace 2) x.val.1, chart_mem_atlas _ x.val.1, rfl⟩

public instance instIsManifold [IsManifold (𝓡∂ 2) ∞ M] :
    IsManifold (𝓡 2) ∞ (InteriorManifold M) := by
  refine isManifold_of_contDiffOn (𝓡 2) ∞ (InteriorManifold M) fun c₁ c₂ hc₁ hc₂ => ?_
  rcases hc₁ with ⟨x₁, e₁, he₁, rfl⟩
  rcases hc₂ with ⟨x₂, e₂, he₂, rfl⟩
  have hcomp : e₁.symm ≫ₕ e₂ ∈ contDiffGroupoid ∞ (𝓡∂ 2) :=
    HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓡∂ 2)) he₁ he₂
  have hcd : ContDiffOn ℝ ∞ ((𝓡∂ 2) ∘ (e₁.symm ≫ₕ e₂) ∘ (𝓡∂ 2).symm)
      ((𝓡∂ 2).symm ⁻¹' (e₁.symm ≫ₕ e₂).source ∩ range (𝓡∂ 2)) := hcomp.1
  intro v hv
  have hv' : v ∈ ((chartOf x₁ e₁ he₁).symm ≫ₕ chartOf x₂ e₂ he₂).source := hv.1
  have hv1 : 0 < v 0 ∧ (𝓡∂ 2).symm v ∈ e₁.target := hv'.1
  have hv2 : e₁.symm ((𝓡∂ 2).symm v) ∈ e₂.source := by
    have h2 : coeM ((chartOf x₁ e₁ he₁).symm v) ∈ e₂.source := hv'.2
    rwa [chartOf_symm_apply x₁ e₁ he₁ hv'.1] at h2
  have hsrc : v ∈ (𝓡∂ 2).symm ⁻¹' (e₁.symm ≫ₕ e₂).source ∩ range (𝓡∂ 2) := by
    refine ⟨⟨hv1.2, hv2⟩, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hv1.1.le
  have hsub : (𝓡 2).symm ⁻¹' ((chartOf x₁ e₁ he₁).symm ≫ₕ chartOf x₂ e₂ he₂).source ∩ range (𝓡 2) ⊆
      (𝓡∂ 2).symm ⁻¹' (e₁.symm ≫ₕ e₂).source ∩ range (𝓡∂ 2) := by
    intro w hw
    have hw' : w ∈ ((chartOf x₁ e₁ he₁).symm ≫ₕ chartOf x₂ e₂ he₂).source := hw.1
    have hw1 : 0 < w 0 ∧ (𝓡∂ 2).symm w ∈ e₁.target := hw'.1
    have hw2 : e₁.symm ((𝓡∂ 2).symm w) ∈ e₂.source := by
      have h2 : coeM ((chartOf x₁ e₁ he₁).symm w) ∈ e₂.source := hw'.2
      rwa [chartOf_symm_apply x₁ e₁ he₁ hw'.1] at h2
    exact ⟨⟨hw1.2, hw2⟩, by rw [range_modelWithCornersEuclideanHalfSpace]; exact hw1.1.le⟩
  have heq : EqOn ((𝓡 2) ∘ ((chartOf x₁ e₁ he₁).symm ≫ₕ chartOf x₂ e₂ he₂) ∘ (𝓡 2).symm)
      ((𝓡∂ 2) ∘ (e₁.symm ≫ₕ e₂) ∘ (𝓡∂ 2).symm)
      ((𝓡 2).symm ⁻¹' ((chartOf x₁ e₁ he₁).symm ≫ₕ chartOf x₂ e₂ he₂).source ∩ range (𝓡 2)) := by
    intro w hw
    have hw' : w ∈ ((chartOf x₁ e₁ he₁).symm ≫ₕ chartOf x₂ e₂ he₂).source := hw.1
    change (e₂ (coeM ((chartOf x₁ e₁ he₁).symm w))).1 = (e₂ (e₁.symm ((𝓡∂ 2).symm w))).1
    rw [chartOf_symm_apply x₁ e₁ he₁ hw'.1]
  exact ((hcd v hsrc).mono hsub).congr heq (heq hv)

public instance instLocallyCompactSpace [IsManifold (𝓡∂ 2) ∞ M] :
    LocallyCompactSpace (InteriorManifold M) :=
  ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) (InteriorManifold M)

public instance instSigmaCompactSpace [IsManifold (𝓡∂ 2) ∞ M] [SecondCountableTopology M] :
    SigmaCompactSpace (InteriorManifold M) :=
  inferInstance

private theorem writtenInExtChartAt_coeM_eventuallyEq [IsManifold (𝓡∂ 2) ∞ M]
    (x : InteriorManifold M) :
    writtenInExtChartAt (𝓡 2) (𝓡∂ 2) x coeM =ᶠ[𝓝 (extChartAt (𝓡 2) x x)] id := by
  let e := chartAt (EuclideanHalfSpace 2) x.val.1
  let c := chartOf x e (chart_mem_atlas _ x.val.1)
  have hc_eq : chartAt (EuclideanSpace ℝ (Fin 2)) x = c := rfl
  have hmem : extChartAt (𝓡 2) x x ∈ c.target := by
    simpa only [extChartAt_coe, modelWithCornersSelf_coe, id_eq, Function.comp_apply, hc_eq] using
      c.map_source (mem_chart_source (EuclideanHalfSpace 2) x.val.1)
  filter_upwards [c.open_target.mem_nhds hmem] with v hv
  have hv' : 0 < v 0 ∧ (𝓡∂ 2).symm v ∈ e.target := hv
  simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm,
    modelWithCornersSelf_coe_symm, id_eq, Function.comp_apply, hc_eq]
  change (e (coeM (c.symm v))).1 = v
  rw [chartOf_symm_apply x e (chart_mem_atlas _ x.val.1) hv, e.right_inv hv'.2,
    modelWithCornersEuclideanHalfSpace_symm_apply_of_le hv'.1.le]

public theorem contMDiff_coeM [IsManifold (𝓡∂ 2) ∞ M] :
    ContMDiff (𝓡 2) (𝓡∂ 2) ∞ (coeM (M := M)) := by
  let _ : IsManifold (𝓡∂ 2) 1 M := IsManifold.of_le (n := ∞) (m := 1) (by simp)
  intro x
  refine contMDiffAt_iff.2 ⟨continuous_coeM.continuousAt, ?_⟩
  have heq := writtenInExtChartAt_coeM_eventuallyEq x
  exact contDiffWithinAt_id.congr_of_eventuallyEq
    (heq.filter_mono nhdsWithin_le_nhds) heq.self_of_nhds

/-- The tangent-space equivalence induced by the inclusion `coeM : InteriorManifold M → M`. -/
public def mfderivCoeMEquiv [IsManifold (𝓡∂ 2) ∞ M] (x : InteriorManifold M) :
    TangentSpace (𝓡 2) x ≃L[ℝ] TangentSpace (𝓡∂ 2) (coeM x) :=
  (tangentSpaceCastModel (𝓡 2) x).trans (tangentSpaceCastModel (𝓡∂ 2) (coeM x)).symm

public theorem mfderiv_coeM_eq_equiv [IsManifold (𝓡∂ 2) ∞ M] (x : InteriorManifold M) :
    mfderiv (𝓡 2) (𝓡∂ 2) coeM x = (mfderivCoeMEquiv x : _ →L[ℝ] _) := by
  have hmd : MDifferentiableAt (𝓡 2) (𝓡∂ 2) coeM x :=
    (contMDiff_coeM x).mdifferentiableAt (by simp)
  have heq := writtenInExtChartAt_coeM_eventuallyEq x
  have hrg : range (𝓡 2) = univ := range_id
  rw [hmd.mfderiv,
    (heq.filter_mono nhdsWithin_le_nhds).fderivWithin_eq heq.self_of_nhds,
    hrg, fderivWithin_univ, fderiv_id]
  ext v
  rfl

public theorem isInvertible_mfderiv_coeM [IsManifold (𝓡∂ 2) ∞ M] (x : InteriorManifold M) :
    (mfderiv (𝓡 2) (𝓡∂ 2) coeM x).IsInvertible :=
  ⟨mfderivCoeMEquiv x, (mfderiv_coeM_eq_equiv x).symm⟩

public theorem isSmoothEmbedding_coeM [IsManifold (𝓡∂ 2) ∞ M] :
    IsSmoothEmbedding (𝓡 2) (𝓡∂ 2) ∞ (coeM (M := M)) := by
  let _ : IsManifold (𝓡∂ 2) 1 M := IsManifold.of_le (n := ∞) (m := 1) (by simp)
  refine ⟨TauCeti.isImmersion_iff_forall_isImmersionAt.2 fun x => ?_,
    isOpenEmbedding_coeM.isEmbedding⟩
  let e := chartAt (EuclideanHalfSpace 2) x.val.1
  let c := chartOf x e (chart_mem_atlas _ x.val.1)
  have hx : x ∈ c.source := mem_chart_source (EuclideanHalfSpace 2) x.val.1
  have hfx : coeM x ∈ e.source := hx
  have hc_atlas : c ∈ atlas (EuclideanSpace ℝ (Fin 2)) (InteriorManifold M) :=
    ⟨x, e, chart_mem_atlas _ x.val.1, rfl⟩
  let Q : (E2 × PUnit.{1}) ≃L[ℝ] E2 := ContinuousLinearEquiv.prodUnique ℝ E2 PUnit.{1}
  refine (IsImmersionAtOfComplement.mk_of_charts Q c e hx hfx
    (IsManifold.subset_maximalAtlas hc_atlas)
    (IsManifold.subset_maximalAtlas (chart_mem_atlas _ x.val.1))
    (fun _ hy => hy) fun v hv => ?_).isImmersionAt
  have hv_c : v ∈ c.target := by
    simpa [OpenPartialHomeomorph.extend_target'] using hv
  have hv' : 0 < v 0 ∧ (𝓡∂ 2).symm v ∈ e.target := hv_c
  change (e (coeM (c.symm v))).1 = v
  rw [chartOf_symm_apply x e (chart_mem_atlas _ x.val.1) hv_c, e.right_inv hv'.2,
    modelWithCornersEuclideanHalfSpace_symm_apply_of_le hv'.1.le]

end InteriorManifold

/-! ### Part 2: Smooth 1-parameter inward push of `M` into `InteriorManifold M` -/

section InwardPush

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [CompactSpace M] [T2Space M]

/-- Smooth clamping function `α : ℝ → ℝ` with `α 0 = 0`, `α 1 = 1`, and values in `[0, 1]`. -/
private def pushRamp : ContDiffBump (1 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private theorem pushRamp_zero : pushRamp 0 = 0 :=
  pushRamp.zero_of_le_dist (by simp [pushRamp, Real.dist_eq]; norm_num)

private theorem pushRamp_one : pushRamp 1 = 1 :=
  pushRamp.one_of_mem_closedBall (by simp [pushRamp])

omit [CompactSpace M] in
/-- Local inward push supported inside a product collar chart `(φ, V, ε)` around a boundary point
`x₀`. For every `τ : ℝ` it is a smooth injective self-map of `M` with invertible `mfderiv`
everywhere, equal to `id` at `τ = 0`, preserving `interior M`, fixing or pushing inward every
boundary point at `τ = 1`, and strictly pushing a neighborhood `W` of `x₀` into `interior M`. -/
private theorem exists_localInwardPush {x₀ : M} (hx₀ : x₀ ∈ (𝓡∂ 2).boundary M) :
    ∃ (W : Set M) (P : ℝ → M → M),
      IsOpen W ∧ x₀ ∈ W ∧
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × M => P p.1 p.2) ∧
      (∀ y, P 0 y = y) ∧
      (∀ τ, Injective (P τ)) ∧
      (∀ τ y, (mfderiv (𝓡∂ 2) (𝓡∂ 2) (P τ) y).IsInvertible) ∧
      (∀ τ y, y ∈ (𝓡∂ 2).interior M → P τ y ∈ (𝓡∂ 2).interior M) ∧
      (∀ y ∈ (𝓡∂ 2).boundary M, P 1 y = y ∨ P 1 y ∈ (𝓡∂ 2).interior M) ∧
      (∀ y ∈ W, P 1 y ∈ (𝓡∂ 2).interior M) := by
  classical
  let _ : IsManifold (𝓡∂ 2) 1 M := IsManifold.of_le (n := ∞) (m := 1) (by simp)
  obtain ⟨φ, V, ε, hx₀φ, hφ⟩ :=
    exists_isProductCollarChart_of_mem_boundary (n := 1) (k := ∞) hx₀
  have hε : 0 < ε := hφ.height_pos
  set u₀ : E1 := (φ x₀).1
  have hu₀V : u₀ ∈ V := hφ.fst_mem_base hx₀φ
  obtain ⟨R, hR, hRV⟩ := Metric.isOpen_iff.1 hφ.isOpen_base u₀ hu₀V
  set r : ℝ := R / 3
  have hr : 0 < r := by positivity
  have hclosedV : closedBall u₀ (2 * r) ⊆ V :=
    (closedBall_subset_ball (by dsimp only [r]; linarith)).trans hRV
  let η : ContDiffBump u₀ := ⟨r, 2 * r, hr, by linarith⟩
  let β : ContDiffBump (0 : ℝ) := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  have hβsupp : HasCompactSupport (deriv β) := β.hasCompactSupport.deriv
  obtain ⟨B₀, hB₀⟩ :=
    (β.contDiff.continuous_deriv (n := ∞) (by simp)).bounded_above_of_compact_support hβsupp
  set B : ℝ := max B₀ 1
  have hB1 : 1 ≤ B := le_max_right _ _
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hderivβ : ∀ t : ℝ, |deriv β t| ≤ B := fun t => by
    have ht : |deriv β t| ≤ B₀ := by simpa [Real.norm_eq_abs] using hB₀ t
    exact ht.trans (le_max_left B₀ 1)
  set c : ℝ := min (ε / 4) (1 / (2 * B))
  have hc_pos : 0 < c := lt_min (by linarith) (by positivity)
  have hc_ε : c ≤ ε / 4 := min_le_left _ _
  have hc_B : c * B ≤ 1 / 2 := by
    have hle : c ≤ 1 / (2 * B) := min_le_right _ _
    calc c * B ≤ (1 / (2 * B)) * B := mul_le_mul_of_nonneg_right hle hBpos.le
      _ = 1 / 2 := by field_simp [hBpos.ne']
  let s : ℝ → E1 → ℝ → ℝ := fun τ u t => t + c * pushRamp τ * η u * β t
  have hs_cd : ContDiff ℝ ∞ (fun q : ℝ × E1 × ℝ => s q.1 q.2.1 q.2.2) := by
    dsimp only [s]
    have h1 : ContDiff ℝ ∞ (fun q : ℝ × E1 × ℝ => q.2.2) :=
      contDiff_snd.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ (fun q : ℝ × E1 × ℝ => pushRamp q.1) :=
      pushRamp.contDiff.comp contDiff_fst
    have h3 : ContDiff ℝ ∞ (fun q : ℝ × E1 × ℝ => η q.2.1) :=
      η.contDiff.comp (contDiff_fst.comp contDiff_snd)
    have h4 : ContDiff ℝ ∞ (fun q : ℝ × E1 × ℝ => β q.2.2) :=
      β.contDiff.comp (contDiff_snd.comp contDiff_snd)
    exact h1.add (((contDiff_const.mul h2).mul h3).mul h4)
  have hs_deriv_pos : ∀ τ u t, 1 / 2 ≤ deriv (s τ u) t := by
    intro τ u t
    have hd : HasDerivAt (s τ u) (1 + c * pushRamp τ * η u * deriv β t) t := by
      have hβd : HasDerivAt β (deriv β t) t :=
        (β.contDiff.differentiable (n := ∞) (by simp) t).hasDerivAt
      have hsum := (hasDerivAt_id t).add (hβd.const_mul (c * pushRamp τ * η u))
      exact hsum
    rw [hd.deriv]
    have hprod_nn : 0 ≤ c * pushRamp τ * η u :=
      mul_nonneg (mul_nonneg hc_pos.le pushRamp.nonneg) η.nonneg
    have hprod_le : c * pushRamp τ * η u ≤ c := by
      have h1 : pushRamp τ * η u ≤ 1 := by
        calc pushRamp τ * η u ≤ 1 * 1 :=
              mul_le_mul pushRamp.le_one η.le_one η.nonneg zero_le_one
          _ = 1 := one_mul 1
      calc c * pushRamp τ * η u = c * (pushRamp τ * η u) := by ring
        _ ≤ c * 1 := mul_le_mul_of_nonneg_left h1 hc_pos.le
        _ = c := mul_one c
    have hneg : -(1 / 2) ≤ c * pushRamp τ * η u * deriv β t := by
      have habs : |c * pushRamp τ * η u * deriv β t| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg hprod_nn]
        calc c * pushRamp τ * η u * |deriv β t|
            ≤ c * B := mul_le_mul hprod_le (hderivβ t) (abs_nonneg _) hc_pos.le
          _ ≤ 1 / 2 := hc_B
      linarith [(abs_le.1 habs).1]
    linarith
  have hs_strictMono : ∀ τ u, StrictMono (s τ u) := fun τ u =>
    strictMono_of_deriv_pos fun t => lt_of_lt_of_le (by norm_num) (hs_deriv_pos τ u t)
  have hs_ge : ∀ τ u t, t ≤ s τ u t := fun τ u t => by
    dsimp only [s]
    have : 0 ≤ c * pushRamp τ * η u * β t :=
      mul_nonneg (mul_nonneg (mul_nonneg hc_pos.le pushRamp.nonneg) η.nonneg) β.nonneg
    linarith
  have hs_lt_ε : ∀ τ u t, 0 ≤ t → t < ε → s τ u t < ε := by
    intro τ u t ht0 htε
    by_cases ht : t < ε / 2
    · dsimp only [s]
      have hle : c * pushRamp τ * η u * β t ≤ c := by
        have h1 : pushRamp τ * η u * β t ≤ 1 := by
          have h0 : pushRamp τ * η u ≤ 1 := by
            calc pushRamp τ * η u ≤ 1 * 1 :=
                  mul_le_mul pushRamp.le_one η.le_one η.nonneg zero_le_one
              _ = 1 := one_mul 1
          calc pushRamp τ * η u * β t ≤ 1 * 1 :=
                mul_le_mul h0 β.le_one β.nonneg zero_le_one
            _ = 1 := one_mul 1
        calc c * pushRamp τ * η u * β t = c * (pushRamp τ * η u * β t) := by ring
          _ ≤ c * 1 := mul_le_mul_of_nonneg_left h1 hc_pos.le
          _ = c := mul_one c
      linarith
    · have hβ0 : β t = 0 := β.zero_of_le_dist (by
        simp only [β, Real.dist_eq, sub_zero, abs_of_nonneg ht0]
        linarith)
      simp only [s, hβ0, mul_zero, add_zero]
      exact htε
  have hs_eq_of_off : ∀ τ u t,
      (u ∉ closedBall u₀ (2 * r) ∨ ε / 2 ≤ t) → 0 ≤ t → s τ u t = t := by
    intro τ u t h ht0
    rcases h with hu | ht
    · have hη0 : η u = 0 := η.zero_of_le_dist (by
        rw [mem_closedBall, not_le] at hu
        exact hu.le)
      simp [s, hη0]
    · have hβ0 : β t = 0 := β.zero_of_le_dist (by
        simpa [β, Real.dist_eq, abs_of_nonneg ht0] using ht)
      simp [s, hβ0]
  let P : ℝ → M → M := fun τ y =>
    if _ : y ∈ φ.source then
      φ.symm ((φ y).1, EuclideanHalfSpace.normalRay (s τ (φ y).1 ((φ y).2.1 0)))
    else y
  have hP_mem_target : ∀ τ {y : M} (hy : y ∈ φ.source),
      ((φ y).1, EuclideanHalfSpace.normalRay (s τ (φ y).1 ((φ y).2.1 0))) ∈ φ.target := by
    intro τ y hy
    have ht0 : 0 ≤ (φ y).2.1 0 := (φ y).2.2
    have htε : (φ y).2.1 0 < ε := by
      have hm := hφ.target_eq ▸ φ.map_source hy
      exact EuclideanHalfSpace.mem_normalIio.1 hm.2
    have hs0 : 0 ≤ s τ (φ y).1 ((φ y).2.1 0) := ht0.trans (hs_ge τ _ _)
    refine hφ.mk_mem_target hy ?_
    rw [EuclideanHalfSpace.mem_normalIio, EuclideanHalfSpace.normalRay_coe_apply,
      max_eq_left hs0]
    exact hs_lt_ε τ _ _ ht0 htε
  have hP_mem_source : ∀ τ {y : M}, y ∈ φ.source → P τ y ∈ φ.source := fun τ y hy => by
    simp only [P, dite_eq_left hy]
    exact φ.map_target (hP_mem_target τ hy)
  have hφ_P : ∀ τ {y : M} (hy : y ∈ φ.source),
      φ (P τ y) = ((φ y).1, EuclideanHalfSpace.normalRay (s τ (φ y).1 ((φ y).2.1 0))) := by
    intro τ y hy
    simp only [P, dite_eq_left hy, φ.right_inv (hP_mem_target τ hy)]
  let Kbox : Set (E1 × EuclideanHalfSpace 1) :=
    closedBall u₀ (2 * r) ×ˢ (EuclideanHalfSpace.normalRay '' Icc (0 : ℝ) (ε / 2))
  have hKbox_sub : Kbox ⊆ φ.target := by
    rintro ⟨u, w⟩ ⟨hu, t, ht, rfl⟩
    rw [hφ.target_eq]
    refine ⟨hclosedV hu, ?_⟩
    rw [EuclideanHalfSpace.mem_normalIio, EuclideanHalfSpace.normalRay_coe_apply,
      max_eq_left ht.1]
    linarith [ht.2]
  have hKbox_compact : IsCompact Kbox :=
    (isCompact_closedBall u₀ (2 * r)).prod
      (isCompact_Icc.image EuclideanHalfSpace.continuous_normalRay)
  let K : Set M := φ.symm '' Kbox
  have hK_compact : IsCompact K :=
    hKbox_compact.image_of_continuousOn (φ.continuousOn_invFun.mono hKbox_sub)
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hP_eq_self_off_K : ∀ τ y, y ∉ K → P τ y = y := by
    intro τ y hyK
    by_cases hy : y ∈ φ.source
    · have hnot : φ y ∉ Kbox := fun h => hyK ⟨φ y, h, φ.left_inv hy⟩
      have hor : (φ y).1 ∉ closedBall u₀ (2 * r) ∨ ε / 2 ≤ (φ y).2.1 0 := by
        by_contra h
        push Not at h
        refine hnot ⟨h.1, (φ y).2.1 0, ⟨(φ y).2.2, h.2.le⟩, ?_⟩
        exact EuclideanHalfSpace.normalRay_normalCoord (φ y).2
      have hseq : s τ (φ y).1 ((φ y).2.1 0) = (φ y).2.1 0 :=
        hs_eq_of_off τ _ _ hor (φ y).2.2
      simp only [P, dite_eq_left hy, hseq, EuclideanHalfSpace.normalRay_normalCoord, Prod.mk.eta,
        φ.left_inv hy]
    · simp only [P, dite_eq_right hy]
  have hmul_cd : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : ℝ × ℝ => q.1 * q.2) :=
    (contDiff_fst.mul contDiff_snd).contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
  have hadd_cd : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : ℝ × ℝ => q.1 + q.2) :=
    (contDiff_fst.add contDiff_snd).contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
  -- Smoothness of `(τ, y) ↦ P τ y` on `ℝ × M`.
  have hP_smooth : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × M => P p.1 p.2) := by
    intro ⟨τ, y⟩
    by_cases hy : y ∈ φ.source
    · have hopen : IsOpen (univ ×ˢ φ.source : Set (ℝ × M)) := isOpen_univ.prod φ.open_source
      have hφ_cd : ContMDiffAt (𝓘(ℝ).prod (𝓡∂ 2)) ((𝓡 1).prod (𝓡∂ 1)) ∞
          (fun p : ℝ × M => φ p.2) (τ, y) :=
        ((hφ.contMDiffOn y hy).contMDiffAt (φ.open_source.mem_nhds hy)).comp (τ, y)
          contMDiffAt_snd
      have hcoord : ContMDiffAt (𝓘(ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E1) ∞
          (fun p : ℝ × M => (φ p.2).1) (τ, y) := hφ_cd.fst
      have ht_cd : ContMDiffAt (𝓘(ℝ).prod (𝓡∂ 2)) 𝓘(ℝ) ∞
          (fun p : ℝ × M => ((φ p.2).2.1 0 : ℝ)) (τ, y) := by
        have hproj : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (fun w : EuclideanHalfSpace 1 => w.1 0) :=
          (EuclideanSpace.proj (0 : Fin 1)).contDiff.contMDiff.comp (𝓡∂ 1).contMDiff
        exact (hproj ((φ y).2)).comp (τ, y) hφ_cd.snd
      have hs_val : ContMDiffAt (𝓘(ℝ).prod (𝓡∂ 2)) 𝓘(ℝ) ∞
          (fun p : ℝ × M => s p.1 (φ p.2).1 ((φ p.2).2.1 0)) (τ, y) := by
        have h2 : ContMDiffAt (𝓘(ℝ).prod (𝓡∂ 2)) 𝓘(ℝ) ∞
            (fun p : ℝ × M => pushRamp p.1) (τ, y) :=
          (pushRamp.contDiff.contMDiff.contMDiffAt).comp (τ, y) contMDiffAt_fst
        have h3 : ContMDiffAt (𝓘(ℝ).prod (𝓡∂ 2)) 𝓘(ℝ) ∞
            (fun p : ℝ × M => η (φ p.2).1) (τ, y) :=
          (η.contDiff.contMDiff.contMDiffAt).comp (τ, y) hcoord
        have h4 : ContMDiffAt (𝓘(ℝ).prod (𝓡∂ 2)) 𝓘(ℝ) ∞
            (fun p : ℝ × M => β ((φ p.2).2.1 0)) (τ, y) :=
          (β.contDiff.contMDiff.contMDiffAt).comp (τ, y) ht_cd
        have hc2 := (hmul_cd _).comp (τ, y) ((contMDiffAt_const (c := c)).prodMk h2)
        have hc23 := (hmul_cd _).comp (τ, y) (hc2.prodMk h3)
        have hc234 := (hmul_cd _).comp (τ, y) (hc23.prodMk h4)
        exact (hadd_cd _).comp (τ, y) (ht_cd.prodMk hc234)
      have hray_cd : ContMDiffAt (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 1) ∞
          (fun p : ℝ × M => EuclideanHalfSpace.normalRay (s p.1 (φ p.2).1 ((φ p.2).2.1 0)))
          (τ, y) := by
        let toE1 : ℝ →L[ℝ] E1 :=
          (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm.toContinuousLinearMap
        have hto : ContMDiffAt (𝓘(ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E1) ∞
            (fun p : ℝ × M => toE1 (s p.1 (φ p.2).1 ((φ p.2).2.1 0))) (τ, y) :=
          toE1.contDiff.contMDiff.contMDiffAt.comp (τ, y) hs_val
        have hmem_range : ∀ p : ℝ × M,
            toE1 (s p.1 (φ p.2).1 ((φ p.2).2.1 0)) ∈ range (𝓡∂ 1) := by
          intro p
          rw [range_modelWithCornersEuclideanHalfSpace]
          change 0 ≤ s p.1 (φ p.2).1 ((φ p.2).2.1 0)
          exact (φ p.2).2.2.trans (hs_ge _ _ _)
        have hsymm := (𝓡∂ 1).contMDiffOn_symm (n := ∞) _ (hmem_range (τ, y))
        have hcomp : ContMDiffAt (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 1) ∞
            (fun p : ℝ × M => (𝓡∂ 1).symm (toE1 (s p.1 (φ p.2).1 ((φ p.2).2.1 0)))) (τ, y) :=
          contMDiffWithinAt_univ.1
            (hsymm.comp (τ, y) hto.contMDiffWithinAt (fun p _ => hmem_range p))
        refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
        exact EuclideanHalfSpace.normalRay_eq_symm _
      have hpair : ContMDiffAt (𝓘(ℝ).prod (𝓡∂ 2)) ((𝓡 1).prod (𝓡∂ 1)) ∞
          (fun p : ℝ × M => ((φ p.2).1,
            EuclideanHalfSpace.normalRay (s p.1 (φ p.2).1 ((φ p.2).2.1 0)))) (τ, y) :=
        hcoord.prodMk hray_cd
      have hsymm_at : ContMDiffAt ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ φ.symm
          ((φ y).1, EuclideanHalfSpace.normalRay (s τ (φ y).1 ((φ y).2.1 0))) :=
        (hφ.contMDiffOn_symm _ (hP_mem_target τ hy)).contMDiffAt
          (φ.open_target.mem_nhds (hP_mem_target τ hy))
      refine (hsymm_at.comp (τ, y) hpair).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds ⟨mem_univ τ, hy⟩] with p hp
      simp only [P, Function.comp_apply, dite_eq_left hp.2]
    · have hyK : y ∉ K := fun h => by
        rcases h with ⟨q, hq, rfl⟩
        exact hy (φ.map_target (hKbox_sub hq))
      have hopen : IsOpen (univ ×ˢ Kᶜ : Set (ℝ × M)) := isOpen_univ.prod hK_closed.isOpen_compl
      refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds ⟨mem_univ τ, hyK⟩] with p hp
      exact hP_eq_self_off_K p.1 p.2 hp.2
  -- Invertibility of `mfderiv (P τ) y` for every `τ, y`.
  have hP_inv : ∀ τ y, (mfderiv (𝓡∂ 2) (𝓡∂ 2) (P τ) y).IsInvertible := by
    intro τ y
    by_cases hyK : y ∉ K
    · have heq : P τ =ᶠ[𝓝 y] id := by
        filter_upwards [hK_closed.isOpen_compl.mem_nhds hyK] with z hz
        exact hP_eq_self_off_K τ z hz
      rw [heq.mfderiv_eq, mfderiv_id]
      exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
    · push Not at hyK
      rcases hyK with ⟨q, hq, rfl⟩
      set y := φ.symm q
      have hy : y ∈ φ.source := φ.map_target (hKbox_sub hq)
      have hPy : P τ y ∈ φ.source := hP_mem_source τ hy
      let g : E1 × EuclideanHalfSpace 1 → E1 × EuclideanHalfSpace 1 := fun p =>
        (p.1, EuclideanHalfSpace.normalRay (s τ p.1 (p.2.1 0)))
      let J := (𝓡 1).prod (𝓡∂ 1)
      let gE : E1 × E1 → E1 × E1 := fun p =>
        (p.1, (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm (s τ p.1 (p.2 0)))
      have hgE_cd : ContDiff ℝ ∞ gE := by
        refine contDiff_fst.prodMk ?_
        let toE1 : ℝ →L[ℝ] E1 :=
          (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm.toContinuousLinearMap
        exact toE1.contDiff.comp <|
          hs_cd.comp (contDiff_const.prodMk (contDiff_fst.prodMk
            ((EuclideanSpace.proj (0 : Fin 1)).contDiff.comp contDiff_snd)))
      have hg_cd : ContMDiff J J ∞ g := by
        refine contMDiff_fst.prodMk ?_
        let toE1 : ℝ →L[ℝ] E1 :=
          (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm.toContinuousLinearMap
        have hproj : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (fun w : EuclideanHalfSpace 1 => w.1 0) :=
          (EuclideanSpace.proj (0 : Fin 1)).contDiff.contMDiff.comp (𝓡∂ 1).contMDiff
        have ht1 : ContMDiff J 𝓘(ℝ) ∞ (fun p : E1 × EuclideanHalfSpace 1 => p.2.1 0) :=
          hproj.comp contMDiff_snd
        have hs1 : ContMDiff J 𝓘(ℝ) ∞ (fun p : E1 × EuclideanHalfSpace 1 => s τ p.1 (p.2.1 0)) :=
          hadd_cd.comp (ht1.prodMk
            (hmul_cd.comp
              ((hmul_cd.comp (contMDiff_const.prodMk
                (η.contDiff.contMDiff.comp contMDiff_fst))).prodMk
              (β.contDiff.contMDiff.comp ht1))))
        have hto : ContMDiff J 𝓘(ℝ, E1) ∞
            (fun p : E1 × EuclideanHalfSpace 1 => toE1 (s τ p.1 (p.2.1 0))) :=
          toE1.contDiff.contMDiff.comp hs1
        have hrg : ∀ p : E1 × EuclideanHalfSpace 1, toE1 (s τ p.1 (p.2.1 0)) ∈ range (𝓡∂ 1) := by
          intro p
          rw [range_modelWithCornersEuclideanHalfSpace]
          change 0 ≤ s τ p.1 (p.2.1 0)
          exact p.2.2.trans (hs_ge _ _ _)
        refine ((𝓡∂ 1).contMDiffOn_symm.comp_contMDiff hto hrg).congr fun p => ?_
        exact EuclideanHalfSpace.normalRay_eq_symm _
      have hg_written : ∀ p ∈ range J, writtenInExtChartAt J J (φ y) g p = gE p := by
        intro p hp
        have hp2 : 0 ≤ p.2 0 := by
          rw [ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace] at hp
          exact hp.2
        have hs0 : 0 ≤ s τ p.1 (p.2 0) := hp2.trans (hs_ge _ _ _)
        have hJsymm : (J.symm p).2.1 0 = p.2 0 := by
          change ((𝓡∂ 1).symm p.2).1 0 = p.2 0
          rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le hp2]
        apply Prod.ext
        · rfl
        · ext i
          rw [Subsingleton.elim i 0]
          change (EuclideanHalfSpace.normalRay (s τ p.1 ((J.symm p).2.1 0))).1 0 = s τ p.1 (p.2 0)
          rw [hJsymm, EuclideanHalfSpace.normalRay_coe_apply, max_eq_left hs0]
      have hg_inj : Injective (mfderiv J J g (φ y)) := by
        have hmd : MDifferentiableAt J J g (φ y) := (hg_cd (φ y)).mdifferentiableAt (by simp)
        rw [hmd.mfderiv]
        have hmem : J (φ y) ∈ range J := mem_range_self _
        have hfd : fderivWithin ℝ (writtenInExtChartAt J J (φ y) g) (range J)
              (extChartAt J (φ y) (φ y)) = fderiv ℝ gE (J (φ y)) := by
          have hext : extChartAt J (φ y) (φ y) = J (φ y) := rfl
          rw [hext]
          have h1 : fderivWithin ℝ (writtenInExtChartAt J J (φ y) g) (range J) (J (φ y)) =
              fderivWithin ℝ gE (range J) (J (φ y)) :=
            fderivWithin_congr hg_written (hg_written _ hmem)
          rw [h1, (hgE_cd.differentiable (by simp) _).hasFDerivAt.hasFDerivWithinAt.fderivWithin
            (J.uniqueDiffOn _ hmem)]
        rw [hfd]
        have hgE_inj : Injective (fderiv ℝ gE (J (φ y))) := by
          intro v₁ v₂ hv
          have hfst : v₁.1 = v₂.1 := by
            have hcomp : (fderiv ℝ gE (J (φ y)) v₁).1 = (fderiv ℝ gE (J (φ y)) v₂).1 :=
              congrArg Prod.fst hv
            have hd1 : HasFDerivAt (Prod.fst ∘ gE) (ContinuousLinearMap.fst ℝ E1 E1) (J (φ y)) :=
              hasFDerivAt_fst
            have hd2 := hasFDerivAt_fst.comp (J (φ y))
              (hgE_cd.differentiable (by simp) _).hasFDerivAt
            have heq' := hd1.unique hd2
            have hv1 : v₁.1 = (fderiv ℝ gE (J (φ y)) v₁).1 :=
              congrFun (congrArg DFunLike.coe heq') v₁
            have hv2 : v₂.1 = (fderiv ℝ gE (J (φ y)) v₂).1 :=
              congrFun (congrArg DFunLike.coe heq') v₂
            exact hv1.trans (hcomp.trans hv2.symm)
          apply Prod.ext hfst
          ext i
          rw [Subsingleton.elim i 0]
          let p₀ : E1 × E1 := J (φ y)
          let diff : E1 × E1 := v₁ - v₂
          have hdiff_fst : diff.1 = 0 := sub_eq_zero.2 hfst
          have hdiff_zero : fderiv ℝ gE p₀ diff = 0 := by
            simp only [diff, map_sub, sub_eq_zero]
            exact hv
          have hslice : HasDerivAt (fun t : ℝ => gE (p₀.1, p₀.2 + t • EuclideanSpace.single 0 1))
              (fderiv ℝ gE p₀ (0, EuclideanSpace.single 0 1)) 0 := by
            have hlin : HasDerivAt (fun t : ℝ => (p₀.1, p₀.2 + t • EuclideanSpace.single 0 1))
                ((0 : E1), EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) (1 : ℝ)) 0 := by
              have h2 : HasDerivAt
                  (fun t : ℝ => p₀.2 + t • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) 1)
                  (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) 1) 0 := by
                have ha := ((hasDerivAt_id (0 : ℝ)).smul_const
                  (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) 1)).const_add p₀.2
                simpa only [one_smul, id_eq] using ha
              exact (hasDerivAt_const (0 : ℝ) p₀.1).prodMk h2
            have hfg : HasFDerivAt gE (fderiv ℝ gE p₀)
                (p₀.1, p₀.2 + (0 : ℝ) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) 1) := by
              simpa using (hgE_cd.differentiable (by simp) p₀).hasFDerivAt
            exact hfg.comp_hasDerivAt 0 hlin
          have hslice_eval : HasDerivAt
              (fun t : ℝ => (gE (p₀.1, p₀.2 + t • EuclideanSpace.single 0 1)).2 0)
              ((fderiv ℝ gE p₀ (0, EuclideanSpace.single 0 1)).2 0) 0 :=
            ((EuclideanSpace.proj (0 : Fin 1)).comp
              (ContinuousLinearMap.snd ℝ E1 E1)).hasFDerivAt.comp_hasDerivAt 0 hslice
          have hslice_s : HasDerivAt
              (fun t : ℝ => (gE (p₀.1, p₀.2 + t • EuclideanSpace.single 0 1)).2 0)
              (deriv (s τ p₀.1) (p₀.2 0)) 0 := by
            have heq_fn : (fun t : ℝ => (gE (p₀.1, p₀.2 + t • EuclideanSpace.single 0 1)).2 0) =
                fun t => s τ p₀.1 (p₀.2 0 + t) := by
              funext t
              simp [gE, PiLp.add_apply, PiLp.smul_apply]
            rw [heq_fn]
            have hsd : HasDerivAt (s τ p₀.1) (deriv (s τ p₀.1) (p₀.2 0)) (p₀.2 0) :=
              ((hs_cd.comp (contDiff_const.prodMk
                (contDiff_const.prodMk contDiff_id))).differentiable (by simp) _).hasDerivAt
            have hadd : HasDerivAt (fun t : ℝ => p₀.2 0 + t) 1 (0 : ℝ) :=
              (hasDerivAt_id (0 : ℝ)).const_add (p₀.2 0)
            have hc := HasDerivAt.comp (x := (0 : ℝ)) (by simpa only [add_zero] using hsd) hadd
            rw [mul_one] at hc
            exact hc
          have hderiv_eq : (fderiv ℝ gE p₀ (0, EuclideanSpace.single 0 1)).2 0 =
              deriv (s τ p₀.1) (p₀.2 0) := hslice_eval.unique hslice_s
          have hdiff_eq : diff = (diff.2 0) • ((0 : E1), EuclideanSpace.single 0 1) := by
            apply Prod.ext
            · simp [hdiff_fst]
            · ext j
              rw [Subsingleton.elim j 0]
              simp
          have hmul0 : diff.2 0 * deriv (s τ p₀.1) (p₀.2 0) = 0 := by
            rw [← hderiv_eq]
            have := congrArg (fun w : E1 × E1 => w.2 0) hdiff_zero
            rw [hdiff_eq, map_smul] at this
            simpa [smul_eq_mul] using this
          have hdpos : deriv (s τ p₀.1) (p₀.2 0) ≠ 0 :=
            (lt_of_lt_of_le (by norm_num) (hs_deriv_pos τ p₀.1 (p₀.2 0))).ne'
          have hdiff0 : diff.2 0 = 0 := (mul_eq_zero.1 hmul0).resolve_right hdpos
          exact sub_eq_zero.1 hdiff0
        exact ((tangentSpaceCastModel J (g (φ y))).symm.injective.comp hgE_inj).comp
          (tangentSpaceCastModel J (φ y)).injective
      have hφ_at : MDifferentiableAt (𝓡∂ 2) J φ y :=
        ((hφ.contMDiffOn y hy).contMDiffAt (φ.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
      have hφ_Py : MDifferentiableAt (𝓡∂ 2) J φ (P τ y) :=
        ((hφ.contMDiffOn _ hPy).contMDiffAt (φ.open_source.mem_nhds hPy)).mdifferentiableAt
          (by simp)
      have hφs_at : MDifferentiableAt J (𝓡∂ 2) φ.symm (φ y) :=
        ((hφ.contMDiffOn_symm _ (φ.map_source hy)).contMDiffAt
          (φ.open_target.mem_nhds (φ.map_source hy))).mdifferentiableAt (by simp)
      have hP_at : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (P τ) y :=
        ((hP_smooth (τ, y)).comp y (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt
          (by simp)
      have hconj : φ ∘ P τ =ᶠ[𝓝 y] g ∘ φ := by
        filter_upwards [φ.open_source.mem_nhds hy] with z hz
        simp only [Function.comp_apply, hφ_P τ hz, g]
      have hφ_inj : Injective (mfderiv (𝓡∂ 2) J φ y) := by
        have hid : φ.symm ∘ φ =ᶠ[𝓝 y] id := by
          filter_upwards [φ.open_source.mem_nhds hy] with z hz
          exact φ.left_inv hz
        have hcomp := mfderiv_comp y hφs_at hφ_at
        rw [hid.mfderiv_eq, mfderiv_id] at hcomp
        exact Injective.of_comp (f := mfderiv J (𝓡∂ 2) φ.symm (φ y)) (by
          change Injective ((mfderiv J (𝓡∂ 2) φ.symm (φ y)).comp (mfderiv (𝓡∂ 2) J φ y))
          rw [← hcomp]
          exact injective_id)
      have hP_inj : Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (P τ) y) := by
        have hc1 := mfderiv_comp y hφ_Py hP_at
        have hc2 := mfderiv_comp y ((hg_cd (φ y)).mdifferentiableAt (by simp)) hφ_at
        rw [hconj.mfderiv_eq] at hc1
        have hcomp_eq : (mfderiv (𝓡∂ 2) J φ (P τ y)).comp (mfderiv (𝓡∂ 2) (𝓡∂ 2) (P τ) y) =
            (mfderiv J J g (φ y)).comp (mfderiv (𝓡∂ 2) J φ y) := hc1.symm.trans hc2
        exact Injective.of_comp (f := mfderiv (𝓡∂ 2) J φ (P τ y)) (by
          change Injective ((mfderiv (𝓡∂ 2) J φ (P τ y)).comp (mfderiv (𝓡∂ 2) (𝓡∂ 2) (P τ) y))
          rw [hcomp_eq]
          exact hg_inj.comp hφ_inj)
      exact ⟨(LinearMap.linearEquivOfInjective
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) (P τ) y).toLinearMap hP_inj rfl).toContinuousLinearEquiv,
        ContinuousLinearMap.ext fun w => LinearMap.linearEquivOfInjective_apply hP_inj rfl w⟩
  let W : Set M := {y ∈ φ.source | (φ y).1 ∈ ball u₀ r}
  have hW_open : IsOpen W :=
    φ.continuousOn_toFun.isOpen_inter_preimage φ.open_source
      (isOpen_ball.preimage continuous_fst)
  have hx₀W : x₀ ∈ W := ⟨hx₀φ, mem_ball_self hr⟩
  refine ⟨W, P, hW_open, hx₀W, hP_smooth, ?_, ?_, hP_inv, ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ φ.source
    · simp only [P, dite_eq_left hy, s, pushRamp_zero, mul_zero, zero_mul, add_zero,
        EuclideanHalfSpace.normalRay_normalCoord, Prod.mk.eta, φ.left_inv hy]
    · simp only [P, dite_eq_right hy]
  · intro τ y₁ y₂ heq
    by_cases h1 : y₁ ∈ φ.source <;> by_cases h2 : y₂ ∈ φ.source
    · have hφeq : φ (P τ y₁) = φ (P τ y₂) := congrArg φ heq
      rw [hφ_P τ h1, hφ_P τ h2] at hφeq
      have hfst : (φ y₁).1 = (φ y₂).1 := (Prod.mk.inj hφeq).1
      have hsnd : EuclideanHalfSpace.normalRay (s τ (φ y₁).1 ((φ y₁).2.1 0)) =
          EuclideanHalfSpace.normalRay (s τ (φ y₂).1 ((φ y₂).2.1 0)) := (Prod.mk.inj hφeq).2
      have h0 : s τ (φ y₁).1 ((φ y₁).2.1 0) = s τ (φ y₁).1 ((φ y₂).2.1 0) := by
        have hval := congrArg (fun w : EuclideanHalfSpace 1 => w.1 0) hsnd
        rw [EuclideanHalfSpace.normalRay_coe_apply, EuclideanHalfSpace.normalRay_coe_apply,
          max_eq_left ((φ y₁).2.2.trans (hs_ge _ _ _)),
          max_eq_left ((φ y₂).2.2.trans (hs_ge _ _ _)), ← hfst] at hval
        exact hval
      have ht : (φ y₁).2.1 0 = (φ y₂).2.1 0 := (hs_strictMono τ (φ y₁).1).injective h0
      have hφ12 : φ y₁ = φ y₂ := Prod.ext hfst <| by
        rw [← EuclideanHalfSpace.normalRay_normalCoord (φ y₁).2,
          ← EuclideanHalfSpace.normalRay_normalCoord (φ y₂).2, ht]
      exact (φ.left_inv h1).symm.trans (congrArg φ.symm hφ12 |>.trans (φ.left_inv h2))
    · exfalso
      have hPy1 : P τ y₁ ∈ φ.source := hP_mem_source τ h1
      have hPy2 : P τ y₂ = y₂ := by simp only [P, dite_eq_right h2]
      rw [heq, hPy2] at hPy1
      exact h2 hPy1
    · exfalso
      have hPy2 : P τ y₂ ∈ φ.source := hP_mem_source τ h2
      have hPy1 : P τ y₁ = y₁ := by simp only [P, dite_eq_right h1]
      rw [← heq, hPy1] at hPy2
      exact h1 hPy2
    · have hPy1 : P τ y₁ = y₁ := by simp only [P, dite_eq_right h1]
      have hPy2 : P τ y₂ = y₂ := by simp only [P, dite_eq_right h2]
      rwa [hPy1, hPy2] at heq
  · intro τ y hyint
    by_cases hy : y ∈ φ.source
    · have hPy : P τ y ∈ φ.source := hP_mem_source τ hy
      have hnotb : y ∉ (𝓡∂ 2).boundary M := fun hb =>
        ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint y).1 hb hyint
      have htpos : 0 < (φ y).2.1 0 :=
        lt_of_le_of_ne (φ y).2.2 (Ne.symm fun h => hnotb ((hφ.mem_boundary_iff y hy).2 h))
      have hspos : 0 < s τ (φ y).1 ((φ y).2.1 0) := lt_of_lt_of_le htpos (hs_ge _ _ _)
      have hPnotb : P τ y ∉ (𝓡∂ 2).boundary M := by
        rw [hφ.mem_boundary_iff _ hPy, hφ_P τ hy]
        simp only [EuclideanHalfSpace.normalRay_coe_apply, max_eq_left hspos.le]
        exact hspos.ne'
      rw [← ModelWithCorners.compl_boundary]
      exact hPnotb
    · simpa only [P, dite_eq_right hy] using hyint
  · intro y hyb
    by_cases hy : y ∈ φ.source
    · have ht0 : (φ y).2.1 0 = 0 := (hφ.mem_boundary_iff y hy).1 hyb
      have hβ0 : β 0 = 1 := β.one_of_mem_closedBall (by simp [β]; linarith)
      by_cases hη0 : η (φ y).1 = 0
      · left
        have hseq : s 1 (φ y).1 ((φ y).2.1 0) = (φ y).2.1 0 := by simp [s, hη0]
        simp only [P, dite_eq_left hy, hseq, EuclideanHalfSpace.normalRay_normalCoord, Prod.mk.eta,
          φ.left_inv hy]
      · right
        have hηpos : 0 < η (φ y).1 := lt_of_le_of_ne η.nonneg (Ne.symm hη0)
        have hspos : 0 < s 1 (φ y).1 ((φ y).2.1 0) := by
          simp only [s, ht0, pushRamp_one, hβ0, zero_add, mul_one]
          exact mul_pos hc_pos hηpos
        have hPy : P 1 y ∈ φ.source := hP_mem_source 1 hy
        have hPnotb : P 1 y ∉ (𝓡∂ 2).boundary M := by
          rw [hφ.mem_boundary_iff _ hPy, hφ_P 1 hy]
          simp only [EuclideanHalfSpace.normalRay_coe_apply, max_eq_left hspos.le]
          exact hspos.ne'
        rw [← ModelWithCorners.compl_boundary]
        exact hPnotb
    · left
      simp only [P, dite_eq_right hy]
  · rintro y ⟨hy, hyu⟩
    have hη1 : η (φ y).1 = 1 := η.one_of_mem_closedBall (ball_subset_closedBall hyu)
    have hPy : P 1 y ∈ φ.source := hP_mem_source 1 hy
    have hspos : 0 < s 1 (φ y).1 ((φ y).2.1 0) := by
      by_cases ht : (φ y).2.1 0 = 0
      · have hβ0 : β 0 = 1 := β.one_of_mem_closedBall (by simp [β]; linarith)
        simpa [s, ht, pushRamp_one, hη1, hβ0] using hc_pos
      · exact lt_of_lt_of_le (lt_of_le_of_ne (φ y).2.2 (Ne.symm ht)) (hs_ge _ _ _)
    have hPnotb : P 1 y ∉ (𝓡∂ 2).boundary M := by
      rw [hφ.mem_boundary_iff _ hPy, hφ_P 1 hy]
      simp only [EuclideanHalfSpace.normalRay_coe_apply, max_eq_left hspos.le]
      exact hspos.ne'
    rw [← ModelWithCorners.compl_boundary]
    exact hPnotb

/-- Global smooth 1-parameter inward push `F : ℝ × M → M` with `F 0 = id` and
`range (F 1) ⊆ int M`, whose lifted endpoint `fInt : M → InteriorManifold M` is a smooth
topological embedding with everywhere invertible differential. -/
public theorem exists_globalInwardPush :
    ∃ (F : ℝ → M → M) (fInt : M → InteriorManifold M),
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × M => F p.1 p.2) ∧
      (∀ y, F 0 y = y) ∧
      (∀ τ, Injective (F τ)) ∧
      (∀ τ y, (mfderiv (𝓡∂ 2) (𝓡∂ 2) (F τ) y).IsInvertible) ∧
      (∀ y, InteriorManifold.coeM (fInt y) = F 1 y) ∧
      ContMDiff (𝓡∂ 2) (𝓡 2) ∞ fInt ∧
      IsEmbedding fInt ∧
      (∀ y, (mfderiv (𝓡∂ 2) (𝓡 2) fInt y).IsInvertible) := by
  let _ : IsManifold (𝓡∂ 2) 1 M := IsManifold.of_le (n := ∞) (m := 1) (by simp)
  have hB_closed : IsClosed ((𝓡∂ 2).boundary M) := (𝓡∂ 2).isClosed_boundary one_ne_zero
  have hB_compact : IsCompact ((𝓡∂ 2).boundary M) := hB_closed.isCompact
  choose W P hW_open hxW hP_cd hP0 hP_inj hP_inv hP_int hP_dich hP_W using
    fun x : ↥((𝓡∂ 2).boundary M) => exists_localInwardPush x.2
  have hcover : (𝓡∂ 2).boundary M ⊆ ⋃ x : ↥((𝓡∂ 2).boundary M), W x :=
    fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hxW ⟨y, hy⟩⟩
  obtain ⟨t, ht⟩ := hB_compact.elim_finite_subcover W hW_open hcover
  have hlist : ∀ (L : List ↥((𝓡∂ 2).boundary M)),
      ∃ F : ℝ → M → M,
        ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × M => F p.1 p.2) ∧
        (∀ y, F 0 y = y) ∧
        (∀ τ, Injective (F τ)) ∧
        (∀ τ y, (mfderiv (𝓡∂ 2) (𝓡∂ 2) (F τ) y).IsInvertible) ∧
        (∀ y, y ∈ (𝓡∂ 2).interior M → F 1 y ∈ (𝓡∂ 2).interior M) ∧
        (∀ y ∈ (𝓡∂ 2).boundary M, (∃ x ∈ L, y ∈ W x) → F 1 y ∈ (𝓡∂ 2).interior M) := by
    intro L
    induction L with
    | nil =>
      refine ⟨fun _ y => y, contMDiff_snd, fun _ => rfl, fun _ => injective_id, fun _ y => ?_,
        fun _ hy => hy, fun _ _ ⟨_, hx, _⟩ => (List.not_mem_nil hx).elim⟩
      change (mfderiv (𝓡∂ 2) (𝓡∂ 2) id y).IsInvertible
      rw [mfderiv_id]
      exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
    | cons x rest ih =>
      obtain ⟨F, hF_cd, hF0, hF_inj, hF_inv, hF_int, hF_cov⟩ := ih
      refine ⟨fun τ y => F τ (P x τ y), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hF_cd.comp (contMDiff_fst.prodMk (hP_cd x))
      · intro y
        dsimp only
        rw [hP0 x y, hF0 y]
      · intro τ
        exact (hF_inj τ).comp (hP_inj x τ)
      · intro τ y
        have hP_at : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (P x τ) y :=
          ((hP_cd x (τ, y)).comp y (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt
            (by simp)
        have hF_at : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (F τ) (P x τ y) :=
          ((hF_cd (τ, P x τ y)).comp (P x τ y)
            (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
        obtain ⟨e₁, he₁⟩ := hP_inv x τ y
        obtain ⟨e₂, he₂⟩ := hF_inv τ (P x τ y)
        refine ⟨e₁.trans e₂, ?_⟩
        change (e₂.toContinuousLinearMap.comp e₁.toContinuousLinearMap) =
          mfderiv (𝓡∂ 2) (𝓡∂ 2) (F τ ∘ P x τ) y
        rw [he₁, he₂, ← mfderiv_comp y hF_at hP_at]
      · intro y hy
        exact hF_int _ (hP_int x 1 y hy)
      · rintro y hyb ⟨z, hz, hyW⟩
        rcases List.mem_cons.1 hz with rfl | hz'
        · exact hF_int _ (hP_W z y hyW)
        · dsimp only
          rcases hP_dich x y hyb with heq | hint
          · rw [heq]
            exact hF_cov y hyb ⟨z, hz', hyW⟩
          · exact hF_int _ hint
  obtain ⟨F, hF_cd, hF0, hF_inj, hF_inv, hF_int, hF_cov⟩ := hlist t.toList
  have hF1_int : ∀ y : M, F 1 y ∈ (𝓡∂ 2).interior M := by
    intro y
    by_cases hyb : y ∈ (𝓡∂ 2).boundary M
    · obtain ⟨x, hxt, hyW⟩ := mem_iUnion₂.1 (ht hyb)
      exact hF_cov y hyb ⟨x, Finset.mem_toList.2 hxt, hyW⟩
    · refine hF_int y ?_
      rw [← ModelWithCorners.compl_boundary]
      exact hyb
  let fInt : M → InteriorManifold M := fun y => ⟨⟨F 1 y, hF1_int y⟩⟩
  have hcoe : InteriorManifold.coeM ∘ fInt = F 1 := funext fun _ => rfl
  have hfInt_cd : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ fInt := by
    rw [InteriorManifold.isSmoothEmbedding_coeM.contMDiff_iff_comp, hcoe]
    exact hF_cd.comp (contMDiff_const.prodMk contMDiff_id)
  have hfInt_inj : Injective fInt := Injective.of_comp (f := InteriorManifold.coeM) (by
    rw [hcoe]; exact hF_inj 1)
  have hfInt_emb : IsEmbedding fInt :=
    (hfInt_cd.continuous.isClosedEmbedding hfInt_inj).isEmbedding
  have hfInt_inv : ∀ y, (mfderiv (𝓡∂ 2) (𝓡 2) fInt y).IsInvertible := by
    intro y
    have hcomp := mfderiv_comp y
      ((InteriorManifold.contMDiff_coeM (fInt y)).mdifferentiableAt (by simp))
      ((hfInt_cd y).mdifferentiableAt (by simp))
    rw [hcoe, InteriorManifold.mfderiv_coeM_eq_equiv] at hcomp
    obtain ⟨e, he⟩ := hF_inv 1 y
    refine ⟨e.trans (InteriorManifold.mfderivCoeMEquiv (fInt y)).symm, ?_⟩
    apply ContinuousLinearMap.ext
    intro v
    have hv := congrArg (fun L : TangentSpace (𝓡∂ 2) y →L[ℝ] TangentSpace (𝓡∂ 2) (F 1 y) => L v)
      (he.trans hcomp)
    have hinv := congrArg (InteriorManifold.mfderivCoeMEquiv (fInt y)).symm hv
    change (InteriorManifold.mfderivCoeMEquiv (fInt y)).symm
        ((e : TangentSpace (𝓡∂ 2) y →L[ℝ] TangentSpace (𝓡∂ 2) (F 1 y)) v) =
      (mfderiv (𝓡∂ 2) (𝓡 2) fInt y) v
    rw [hinv]
    change (InteriorManifold.mfderivCoeMEquiv (fInt y)).symm
      ((InteriorManifold.mfderivCoeMEquiv (fInt y)) ((mfderiv (𝓡∂ 2) (𝓡 2) fInt y) v)) = _
    exact (InteriorManifold.mfderivCoeMEquiv (fInt y)).symm_apply_apply _
  exact ⟨F, fInt, hF_cd, hF0, hF_inj, hF_inv, fun _ => rfl, hfInt_cd, hfInt_emb, hfInt_inv⟩

end InwardPush

/-! ### Part 3: Immersion composition through `InteriorManifold` and Seifert boundary -/

section CompositionAndBoundary

/-- Composing a smooth immersion from a manifold with boundary into a boundaryless manifold with a
smooth immersion between boundaryless manifolds produces a smooth immersion. -/
private theorem isImmersionAt_comp_of_boundaryless_mid
    {D : Type} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
    [IsManifold (𝓡∂ 2) ∞ D]
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {N : Type} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℝ, E') ∞ N]
    {e : D → X} {g : X → N} {w : D}
    (he : IsImmersionAt (𝓡∂ 2) (𝓡 2) ∞ e w)
    (hg : IsImmersionAt (𝓡 2) 𝓘(ℝ, E') ∞ g (e w)) :
    IsImmersionAt (𝓡∂ 2) 𝓘(ℝ, E') ∞ (g ∘ e) w := by
  let φ₁ := he.domChart
  let ψ₁ := he.codChart
  let Q₁ : (E2 × he.complement) ≃L[ℝ] E2 := he.equiv
  let φ₂ := hg.domChart
  let ψ₂ := hg.codChart
  let Q₂ : (E2 × hg.complement) ≃L[ℝ] E' := hg.equiv
  let U : Set D := φ₁.source ∩ e ⁻¹' φ₂.source
  have hU_open : IsOpen U :=
    he.continuousOn.isOpen_inter_preimage φ₁.open_source φ₂.open_source
  have hwU : w ∈ U := ⟨he.mem_domChart_source, hg.mem_domChart_source⟩
  let φ₁' : OpenPartialHomeomorph D (EuclideanHalfSpace 2) := φ₁.restrOpen U hU_open
  have hφ₁'_max : φ₁' ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ D := by
    refine φ₁'.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact (contMDiffOn_of_mem_maximalAtlas he.domChart_mem_maximalAtlas).mono inter_subset_left
    · have hsub : φ₁'.target ⊆ φ₁.target := by
        intro z hz
        exact hz.1
      exact (contMDiffOn_symm_of_mem_maximalAtlas he.domChart_mem_maximalAtlas).mono hsub
  let τ : OpenPartialHomeomorph E2 E2 := φ₂.symm.trans ψ₁
  have hτ_cd : ContDiffOn ℝ ∞ τ τ.source := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (contMDiffOn_of_mem_maximalAtlas he.codChart_mem_maximalAtlas).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hg.domChart_mem_maximalAtlas).mono inter_subset_left)
      fun _ hz => hz.2
  have hτs_cd : ContDiffOn ℝ ∞ τ.symm τ.target := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (contMDiffOn_of_mem_maximalAtlas hg.domChart_mem_maximalAtlas).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas he.codChart_mem_maximalAtlas).mono inter_subset_left)
      fun _ hz => hz.2
  let τProd : OpenPartialHomeomorph (E2 × hg.complement) (E2 × hg.complement) :=
    τ.prod (OpenPartialHomeomorph.refl hg.complement)
  let σ : OpenPartialHomeomorph E' E' :=
    Q₂.symm.toHomeomorph.toOpenPartialHomeomorph.trans
      (τProd.trans Q₂.toHomeomorph.toOpenPartialHomeomorph)
  have hσ_cd : ContDiffOn ℝ ∞ σ σ.source := by
    have hsrc : τProd.source = τ.source ×ˢ (univ : Set hg.complement) := rfl
    have hprod_cd : ContDiffOn ℝ ∞ τProd τProd.source := by
      rw [hsrc]
      exact (hτ_cd.comp (contDiffOn_fst (s := τ.source ×ˢ (univ : Set hg.complement)))
        fun _ hp => hp.1).prodMk contDiffOn_snd
    exact Q₂.contDiff.comp_contDiffOn
      (hprod_cd.comp Q₂.symm.contDiff.contDiffOn fun _ hy => hy.2.1)
  have hσs_cd : ContDiffOn ℝ ∞ σ.symm σ.target := by
    have htgt : τProd.target = τ.target ×ˢ (univ : Set hg.complement) := rfl
    have hprods_cd : ContDiffOn ℝ ∞ τProd.symm τProd.target := by
      rw [htgt]
      exact (hτs_cd.comp (contDiffOn_fst (s := τ.target ×ˢ (univ : Set hg.complement)))
        fun _ hp => hp.1).prodMk contDiffOn_snd
    exact Q₂.contDiff.comp_contDiffOn
      (hprods_cd.comp Q₂.symm.contDiff.contDiffOn fun _ hy => hy.1.2)
  let χ : OpenPartialHomeomorph N E' := ψ₂.trans σ
  have hχ_max : χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') ∞ N := by
    refine χ.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact (contMDiffOn_iff_contDiffOn.2 hσ_cd).comp
        ((contMDiffOn_of_mem_maximalAtlas hg.codChart_mem_maximalAtlas).mono inter_subset_left)
        fun _ hy => hy.2
    · exact (contMDiffOn_symm_of_mem_maximalAtlas hg.codChart_mem_maximalAtlas).comp
        ((contMDiffOn_iff_contDiffOn.2 hσs_cd).mono inter_subset_left)
        fun _ hy => hy.2
  let Q₃ : (E2 × (he.complement × hg.complement)) ≃L[ℝ] E' :=
    ((ContinuousLinearEquiv.prodAssoc ℝ E2 he.complement hg.complement).symm.trans
      (Q₁.prodCongr (ContinuousLinearEquiv.refl ℝ hg.complement))).trans Q₂
  have hψ₂_g : ∀ x ∈ φ₂.source, ψ₂ (g x) = Q₂ (φ₂ x, 0) := by
    intro x hx
    have hmem : φ₂ x ∈ (φ₂.extend (𝓡 2)).target := by
      simpa [OpenPartialHomeomorph.extend_target'] using φ₂.map_source hx
    have h := hg.writtenInCharts hmem
    simpa only [φ₂, ψ₂, Q₂, Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_eq, hg.domChart.left_inv hx] using h
  have hge_w : g (e w) ∈ χ.source := by
    refine ⟨hg.mem_codChart_source, trivial, ?_, trivial⟩
    have h1 : ψ₂ (g (e w)) = Q₂ (φ₂ (e w), 0) := hψ₂_g (e w) hg.mem_domChart_source
    change (Q₂.symm (ψ₂ (g (e w)))) ∈ τProd.source
    rw [h1, Q₂.symm_apply_apply]
    refine ⟨⟨φ₂.map_source hg.mem_domChart_source, ?_⟩, mem_univ _⟩
    change φ₂.symm (φ₂ (e w)) ∈ ψ₁.source
    rw [φ₂.left_inv hg.mem_domChart_source]
    exact he.mem_codChart_source
  refine IsImmersionAt.mk_of_continuousAt (hg.continuousAt.comp he.continuousAt) Q₃ φ₁' χ
    ⟨he.mem_domChart_source, hwU⟩ hge_w hφ₁'_max hχ_max fun v hv => ?_
  have hv_mem : (𝓡∂ 2).symm v ∈ φ₁'.target := ((φ₁'.extend_target (I := 𝓡∂ 2)).subset hv).1
  have hv_rg : v ∈ range (𝓡∂ 2) := ((φ₁'.extend_target (I := 𝓡∂ 2)).subset hv).2
  set d : D := φ₁'.symm ((𝓡∂ 2).symm v)
  have hd_src : d ∈ φ₁'.source := φ₁'.map_target hv_mem
  have hd_φ₁ : d ∈ φ₁.source := hd_src.1
  have hd_U : d ∈ U := hd_src.2
  have hed_φ₂ : e d ∈ φ₂.source := hd_U.2
  have hd_eq : (φ₁.extend (𝓡∂ 2)).symm v = d := rfl
  have hv_φ₁ : v ∈ (φ₁.extend (𝓡∂ 2)).target := by
    rw [φ₁.extend_target (I := 𝓡∂ 2)]
    refine ⟨?_, hv_rg⟩
    have hsym : φ₁ d = (𝓡∂ 2).symm v := by
      have h := φ₁'.right_inv hv_mem
      simpa [d, φ₁'] using h
    change (𝓡∂ 2).symm v ∈ φ₁.target
    rw [← hsym]
    exact φ₁.map_source hd_φ₁
  have h1 : ψ₁ (e d) = Q₁ (v, 0) := by
    have h := he.writtenInCharts hv_φ₁
    have h' : ψ₁ (e ((φ₁.extend (𝓡∂ 2)).symm v)) = Q₁ (v, 0) := by
      simpa only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
        modelWithCornersSelf_coe, id_eq] using h
    rwa [hd_eq] at h'
  have h2 : ψ₂ (g (e d)) = Q₂ (φ₂ (e d), 0) := hψ₂_g (e d) hed_φ₂
  have hd_ext : (φ₁'.extend (𝓡∂ 2)).symm v = d := rfl
  change σ (ψ₂ (g (e ((φ₁'.extend (𝓡∂ 2)).symm v)))) = Q₃ (v, 0)
  rw [hd_ext, h2]
  change Q₂ (τ (Q₂.symm (Q₂ (φ₂ (e d), 0))).1, (Q₂.symm (Q₂ (φ₂ (e d), 0))).2) = Q₃ (v, 0)
  rw [Q₂.symm_apply_apply]
  change Q₂ (ψ₁ (φ₂.symm (φ₂ (e d))), 0) = Q₃ (v, 0)
  rw [φ₂.left_inv hed_φ₂, h1]
  rfl

/-- Composing a smooth embedding of a bordered surface into `InteriorManifold M` with a smooth
embedding of `M` into a boundaryless manifold `N` yields a smooth embedding into `N`. -/
public theorem isSmoothEmbedding_comp_interiorManifold
    {D : Type} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
    [IsManifold (𝓡∂ 2) ∞ D]
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M]
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {N : Type} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℝ, E') ∞ N]
    {e : D → InteriorManifold M} {Φ : M → N}
    (he : IsSmoothEmbedding (𝓡∂ 2) (𝓡 2) ∞ e)
    (hΦ : IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, E') ∞ Φ) :
    IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, E') ∞ (Φ ∘ InteriorManifold.coeM ∘ e) := by
  let _ : IsManifold (𝓡∂ 2) 1 M := IsManifold.of_le (n := ∞) (m := 1) (by simp)
  have hg_cd : ContMDiff (𝓡 2) 𝓘(ℝ, E') ∞ (Φ ∘ InteriorManifold.coeM) :=
    hΦ.contMDiff.comp InteriorManifold.contMDiff_coeM
  have hg_inj : ∀ x : InteriorManifold M,
      Injective (mfderiv (𝓡 2) 𝓘(ℝ, E') (Φ ∘ InteriorManifold.coeM) x) := by
    intro x
    rw [mfderiv_comp x (hΦ.contMDiff.mdifferentiableAt (by simp))
      (InteriorManifold.contMDiff_coeM.mdifferentiableAt (by simp))]
    have hΦ_inj : Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E') Φ (InteriorManifold.coeM x)) :=
      hΦ.isImmersion.mfderiv_injective (by simp) _
    obtain ⟨ec, hec⟩ := InteriorManifold.isInvertible_mfderiv_coeM x
    rw [← hec]
    exact hΦ_inj.comp ec.injective
  have hg_imm : IsImmersion (𝓡 2) 𝓘(ℝ, E') ∞ (Φ ∘ InteriorManifold.coeM) :=
    hg_cd.isImmersion_of_injective_mfderiv (by simp) hg_inj
  refine ⟨TauCeti.isImmersion_iff_forall_isImmersionAt.2 fun w => ?_,
    (hΦ.isEmbedding.comp InteriorManifold.isOpenEmbedding_coeM.isEmbedding).comp he.isEmbedding⟩
  exact isImmersionAt_comp_of_boundaryless_mid (g := Φ ∘ InteriorManifold.coeM) (e := e)
    (he.isImmersion.isImmersionAt w) (hg_imm.isImmersionAt (e w))

/-- Every Seifert surface `S` for a smooth knot `K` in a sphere has its boundary smoothly
diffeomorphic to `Circle`, compatibly with `S.toFun` and `K`. -/
public theorem boundaryDiffeomorphCircle_of_seifertSurface
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    [Fact (finrank ℝ E = n + 1)]
    {K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}
    (S : SeifertSurface K) [IsManifold (𝓡∂ 2) 1 S.carrier] :
    ∃ σ : ↥((𝓡∂ 2).boundary S.carrier) ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle,
      ∀ x : ↥((𝓡∂ 2).boundary S.carrier), K (σ x) = S.toFun x.1 := by
  let _ : ChartedSpace (EuclideanHalfSpace (1 + 1)) S.carrier :=
    inferInstanceAs (ChartedSpace (EuclideanHalfSpace 2) S.carrier)
  let _ : IsManifold (𝓡∂ (1 + 1)) ∞ S.carrier :=
    inferInstanceAs (IsManifold (𝓡∂ 2) ∞ S.carrier)
  let _ : IsManifold (𝓡∂ (1 + 1)) 1 S.carrier :=
    inferInstanceAs (IsManifold (𝓡∂ 2) 1 S.carrier)
  let _ : IsManifold (𝓡 1) ∞ ↥((𝓡∂ 2).boundary S.carrier) :=
    isManifold_boundary (n := 1) (k := ∞) S.carrier
  have hsub := isSmoothEmbedding_subtypeVal_boundary (n := 1) (k := ∞) S.carrier
  let b : ↥((𝓡∂ 2).boundary S.carrier) → sphere (0 : E) 1 := S.toFun ∘ Subtype.val
  have hb_emb : IsEmbedding b := S.isSmoothEmbedding.isEmbedding.comp IsEmbedding.subtypeVal
  have hb_range : range b = range K := by
    rw [range_comp, Subtype.range_coe_subtype, ofPred_mem_eq, S.image_boundary]
  have hb_cd : ContMDiff (𝓡 1) (𝓡 n) ∞ b :=
    S.isSmoothEmbedding.contMDiff.comp hsub.contMDiff
  have hb_inj_deriv : ∀ x : ↥((𝓡∂ 2).boundary S.carrier), Injective (mfderiv (𝓡 1) (𝓡 n) b x) := by
    intro x
    rw [mfderiv_comp x (S.isSmoothEmbedding.contMDiff.mdifferentiableAt (by simp))
      (hsub.contMDiff.mdifferentiableAt (by simp))]
    exact (S.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) _).comp
      (hsub.isImmersion.mfderiv_injective (by simp) _)
  have hb_imm : IsImmersion (𝓡 1) (𝓡 n) ∞ b :=
    hb_cd.isImmersion_of_injective_mfderiv (by simp) hb_inj_deriv
  let e : ↥((𝓡∂ 2).boundary S.carrier) ≃ₜ Circle :=
    (hb_emb.toHomeomorph).trans
      ((Homeomorph.setCongr hb_range).trans K.isSmoothEmbedding.isEmbedding.toHomeomorph.symm)
  have hKe : K ∘ e = b := by
    funext x
    change K (K.isSmoothEmbedding.isEmbedding.toHomeomorph.symm
        ⟨b x, hb_range ▸ mem_range_self x⟩) = b x
    exact congrArg Subtype.val
      (K.isSmoothEmbedding.isEmbedding.toHomeomorph.apply_symm_apply
        ⟨b x, hb_range ▸ mem_range_self x⟩)
  refine ⟨e.diffeomorphOfImmersions hb_imm K.isSmoothEmbedding.isImmersion hKe, fun x => ?_⟩
  rw [Homeomorph.diffeomorphOfImmersions_apply]
  exact congrFun hKe x

end CompositionAndBoundary

end TauCeti
