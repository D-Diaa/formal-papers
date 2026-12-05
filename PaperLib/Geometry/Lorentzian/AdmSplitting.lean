/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.Lorentzian.ProductSpacetime
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.Flow.Eulerian
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.Topology.VectorBundle.Pullback

import Mathlib.Analysis.InnerProductSpace.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Interior
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.LinearAlgebra.Alternating.TopDegree
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Covector
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Arnowitt--Deser--Misner 3+1 Metric Splitting and World-History Gauge Maps

This module develops the Arnowitt--Deser--Misner (ADM) `(n + 1)`-splitting of Lorentzian metrics
on `M × ℝ`, time-preserving world-history diffeomorphisms induced by smooth spatial isotopies,
and the pullback characterization of number-density currents:
1. **ADM `(n + 1)`-metric and unit normal**: `SpatialTangent`, `admMetric`,
   `isLorentzianMetric_admMetric`, `admNormalTimeOrientation`, and `admMatrix_det`.
2. **World-history diffeomorphisms and gauge transformation**: `worldHistoryDiffeomorph`, its
   differential formulas, and `admMetric_pullback_timePreserving`.
3. **Pullback number-density current**: `numberDensityCurrent_adm_iff`.
-/

public section
open Bundle FiberBundle Manifold Metric Matrix Module Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Matrix Topology
noncomputable section

namespace Lorentzian

section SpatialBundle

/-- Canonical smooth first projection `M × ℝ → M`. -/
abbrev spatialProjMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] : C^∞⟮I.prod 𝓘(ℝ, ℝ), M × ℝ; I, M⟯ :=
  ⟨Prod.fst, contMDiff_fst⟩

/-- The spatial tangent bundle over `M × ℝ` (`(spatialProjMap I M) *ᵖ (TangentSpace I)`). -/
abbrev SpatialTangent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] : M × ℝ → Type _ :=
  ((spatialProjMap I M : C^∞⟮I.prod 𝓘(ℝ, ℝ), M × ℝ; I, M⟯) : M × ℝ → M) *ᵖ (TangentSpace I)

/-- Canonical fiberwise continuous linear equivalence `TangentSpace I p.1 ≃L[ℝ] SpatialTangent`. -/
def spatialTangentEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] (p : M × ℝ) :
    TangentSpace I p.1 ≃L[ℝ] SpatialTangent I M p :=
  ContinuousLinearEquiv.refl ℝ (TangentSpace I p.1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A smooth section of `SpatialTangent I M` induces a smooth map into `TangentBundle I M`. -/
theorem contMDiff_spatialShift_tangent (β : Cₛ^∞⟮I.prod 𝓘(ℝ, ℝ); E, SpatialTangent I M⟯) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) I.tangent ∞ (fun p : M × ℝ ↦ TotalSpace.mk' E p.1 (β p)) :=
  ((Bundle.Pullback.contMDiff_iff (I' := I.prod 𝓘(ℝ, ℝ)) (I := I)
    (spatialProjMap I M) (spatialProjMap I M).contMDiff).mp β.contMDiff).2

private def spatialBilinBase (p : M × ℝ)
    (B : SpatialTangent I M p →L[ℝ] SpatialTangent I M p →L[ℝ] ℝ) :
    TangentSpace I p.1 →L[ℝ] TangentSpace I p.1 →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (spatialTangentEquiv p).toContinuousLinearMap).comp
    (B.comp (spatialTangentEquiv p).toContinuousLinearMap)

private theorem trivializationAt_spatialBilinearForm_eq {p₀ q : M × ℝ}
    (hq : q.1 ∈ (chartAt H p₀.1).source)
    (B : SpatialTangent I M q →L[ℝ] SpatialTangent I M q →L[ℝ] ℝ) :
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun b : M × ℝ ↦ SpatialTangent I M b →L[ℝ] SpatialTangent I M b →L[ℝ] ℝ) p₀ ⟨q, B⟩).2 =
      (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p₀.1
        ⟨q.1, spatialBilinBase q B⟩).2 := by
  have hq₁ : q.1 ∈ (trivializationAt E (TangentSpace I : M → Type _) p₀.1).baseSet := by simpa
  have hq₁' : q ∈ (trivializationAt E (SpatialTangent I M) p₀).baseSet := hq₁
  have hq₁'' : q ∈ (trivializationAt (E →L[ℝ] ℝ)
      (fun x : M × ℝ ↦ SpatialTangent I M x →L[ℝ] ℝ) p₀).baseSet := ⟨hq₁', mem_univ q⟩
  have hq₁''' : q.1 ∈ (trivializationAt (E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) p₀.1).baseSet := ⟨hq₁, mem_univ q.1⟩
  ext v w; simp only [hom_trivializationAt_apply]
  rw [ContinuousLinearMap.inCoordinates_eq hq₁' hq₁'',
    ContinuousLinearMap.inCoordinates_eq hq₁ hq₁''']
  simp only [trivializationAt, FiberBundle.pullback_trivializationAt',
    Trivialization.continuousLinearEquivAt_pullback, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, Trivialization.continuousLinearEquivAt_apply,
    Trivialization.continuousLinearEquivAt_symm_apply, hom_trivializationAt_apply]
  rw [ContinuousLinearMap.inCoordinates_eq hq₁' (mem_univ q),
    ContinuousLinearMap.inCoordinates_eq hq₁ (mem_univ q.1)]
  simp only [trivializationAt, FiberBundle.pullback_trivializationAt',
    Trivialization.continuousLinearEquivAt_pullback, spatialBilinBase]; rfl

private theorem contMDiff_spatialMetric_base
    (γ : ContMDiffRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) ∞ E (SpatialTangent I M)) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        q.1 (spatialBilinBase q (γ.inner q))) := fun p₀ ↦
  contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_fst,
    ((contMDiffAt_section_iff p₀).mp (γ.contMDiff p₀)).congr_of_eventuallyEq <| by
      filter_upwards [continuousAt_fst.preimage_mem_nhds
        ((chartAt H p₀.1).open_source.mem_nhds (mem_chart_source H p₀.1))] with q hq
      exact (trivializationAt_spatialBilinearForm_eq hq (γ.inner q)).symm⟩

/-- Package a smooth time-dependent spatial vector field as a section of `SpatialTangent I M`. -/
def spatialShiftOfContMDiff (β : ∀ p : M × ℝ, TangentSpace I p.1)
    (hβ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I.tangent ∞ (fun p : M × ℝ ↦ TotalSpace.mk' E p.1 (β p))) :
    Cₛ^∞⟮I.prod 𝓘(ℝ, ℝ); E, SpatialTangent I M⟯ :=
  ⟨β, (Bundle.Pullback.contMDiff_iff (I' := I.prod 𝓘(ℝ, ℝ)) (I := I)
    (spatialProjMap I M) (spatialProjMap I M).contMDiff).mpr ⟨contMDiff_id, hβ⟩⟩

@[simp] theorem spatialShiftOfContMDiff_apply (β : ∀ p : M × ℝ, TangentSpace I p.1)
    (hβ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I.tangent ∞ (fun p : M × ℝ ↦ TotalSpace.mk' E p.1 (β p)))
    (p : M × ℝ) : spatialShiftOfContMDiff β hβ p = β p := by rfl

/-- Package a smooth symmetric positive-definite time-dependent bilinear form on `TangentSpace I`
as a smooth Riemannian metric on `SpatialTangent I M`. -/
def spatialRiemannianMetricOfContMDiff [FiniteDimensional ℝ E]
    (b : ∀ p : M × ℝ, TangentSpace I p.1 →L[ℝ] TangentSpace I p.1 →L[ℝ] ℝ)
    (hsymm : ∀ p v w, b p v w = b p w v) (hpos : ∀ p v, v ≠ 0 → 0 < b p v v)
    (hb : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M × ℝ ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.1 (b p))) :
    ContMDiffRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) ∞ E (SpatialTangent I M) where
  inner := b; symm := hsymm; pos := hpos
  isVonNBounded p := by
    let e := VectorBundle.continuousLinearEquivAt ℝ E (fun x : M ↦ TangentSpace I x) p.1
    let : IsNormableSpace ℝ (TangentSpace I p.1) := e.isNormableSpace
    let b₀ : TangentSpace I p.1 →L[ℝ] TangentSpace I p.1 →L[ℝ] ℝ := b p
    let c := b₀.bilinearComp e.symm.toContinuousLinearMap e.symm.toContinuousLinearMap
    have hc : Bornology.IsVonNBounded ℝ {v : E | c v v < 1} :=
      c.isVonNBounded_setOf_lt_one_of_pos fun v hv ↦ by
        have hv' : e.symm v ≠ 0 := fun h0 ↦ hv (e.symm.injective (by simpa using h0))
        simpa only [c, b₀, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe]
          using hpos p (e.symm v) hv'
    refine (hc.image e.symm.toContinuousLinearMap).subset fun v hv ↦ ?_
    let v' : TangentSpace I p.1 := v; change (b p v') v' < 1 at hv
    exact ⟨e v', by simpa [c, b₀] using hv, e.symm_apply_apply v'⟩
  contMDiff p₀ := by
    let s : ∀ q : M × ℝ, SpatialTangent I M q →L[ℝ] SpatialTangent I M q →L[ℝ] ℝ := fun q ↦ b q
    change ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) ((I.prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) q (s q)) p₀
    rw [contMDiffAt_section_iff p₀]
    refine (contMDiffAt_totalSpace_iff.mp (hb p₀)).2.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.preimage_mem_nhds
      ((chartAt H p₀.1).open_source.mem_nhds (mem_chart_source H p₀.1))] with q hq
    exact (trivializationAt_spatialBilinearForm_eq hq (s q)).trans rfl

@[simp] theorem spatialRiemannianMetricOfContMDiff_inner [FiniteDimensional ℝ E]
    (b : ∀ p : M × ℝ, TangentSpace I p.1 →L[ℝ] TangentSpace I p.1 →L[ℝ] ℝ)
    (hsymm : ∀ p v w, b p v w = b p w v) (hpos : ∀ p v, v ≠ 0 → 0 < b p v v)
    (hb : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M × ℝ ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.1 (b p)))
    (p : M × ℝ) : (spatialRiemannianMetricOfContMDiff b hsymm hpos hb).inner p = b p := by rfl

/-- View a static smooth Riemannian metric on `M` as a metric on `SpatialTangent I M`. -/
def spatialRiemannianMetricOfStatic
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    ContMDiffRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) ∞ E (SpatialTangent I M) where
  inner p := g_M.inner p.1; symm p := g_M.symm p.1
  pos p := g_M.pos p.1; isVonNBounded p := g_M.isVonNBounded p.1
  contMDiff p₀ := by
    let s : ∀ q : M × ℝ, SpatialTangent I M q →L[ℝ] SpatialTangent I M q →L[ℝ] ℝ :=
      fun q ↦ g_M.inner q.1
    change ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) ((I.prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) q (s q)) p₀
    rw [contMDiffAt_section_iff p₀]; refine (contMDiffAt_totalSpace_iff.mp
      ((g_M.contMDiff.comp contMDiff_fst) p₀)).2.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.preimage_mem_nhds
      ((chartAt H p₀.1).open_source.mem_nhds (mem_chart_source H p₀.1))] with q hq
    exact (trivializationAt_spatialBilinearForm_eq hq (s q)).trans rfl

@[simp] theorem spatialRiemannianMetricOfStatic_inner
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (p : M × ℝ) :
    (spatialRiemannianMetricOfStatic g_M).inner p = g_M.inner p.1 := by rfl

end SpatialBundle

section AdmMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

private def admBilin (α : C^∞⟮I.prod 𝓘(ℝ, ℝ), M × ℝ; ℝ⟯)
    (β : Cₛ^∞⟮I.prod 𝓘(ℝ, ℝ); E, SpatialTangent I M⟯)
    (γ : ContMDiffRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) ∞ E (SpatialTangent I M)) (p : M × ℝ) :
    TangentSpace (I.prod 𝓘(ℝ, ℝ)) p →L[ℝ] TangentSpace (I.prod 𝓘(ℝ, ℝ)) p →L[ℝ] ℝ :=
  let e := tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p
  let fstL := (spatialTangentEquiv p).toContinuousLinearMap.comp
    (ContinuousLinearMap.fst ℝ (TangentSpace I p.1) (TangentSpace 𝓘(ℝ, ℝ) p.2))
  let sndL := (NormedSpace.fromTangentSpace p.2).toContinuousLinearMap.comp
    (ContinuousLinearMap.snd ℝ (TangentSpace I p.1) (TangentSpace 𝓘(ℝ, ℝ) p.2))
  let spatialProj := fstL + ContinuousLinearMap.smulRight sndL (β p)
  let b₁ := (ContinuousLinearMap.precomp ℝ spatialProj).comp ((γ.inner p).comp spatialProj)
  (ContinuousLinearMap.precomp ℝ e.toContinuousLinearMap).comp
    ((b₁ - ((α p) ^ 2) • (sndL.smulRight sndL)).comp e.toContinuousLinearMap)

private theorem admBilin_apply (α : C^∞⟮I.prod 𝓘(ℝ, ℝ), M × ℝ; ℝ⟯)
    (β : Cₛ^∞⟮I.prod 𝓘(ℝ, ℝ); E, SpatialTangent I M⟯)
    (γ : ContMDiffRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) ∞ E (SpatialTangent I M))
    (p : M × ℝ) (v w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    admBilin α β γ p v w =
      γ.inner p (spatialTangentEquiv p (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).1 +
          NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).2 •
            β p)
        (spatialTangentEquiv p (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).1 +
          NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).2 •
            β p) -
        (α p) ^ 2 *
          NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).2 *
          NormedSpace.fromTangentSpace p.2
            (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).2 := by
  simp only [admBilin, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe]; ring

private theorem contMDiff_admBilin (α : C^∞⟮I.prod 𝓘(ℝ, ℝ), M × ℝ; ℝ⟯)
    (β : Cₛ^∞⟮I.prod 𝓘(ℝ, ℝ); E, SpatialTangent I M⟯)
    (γ : ContMDiffRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) ∞ E (SpatialTangent I M)) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) ((I.prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ)) ∞
      (fun p ↦ TotalSpace.mk' (E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ) p (admBilin α β γ p)) := by
  intro p₀; rw [contMDiffAt_section_iff]
  let T := trivializationAt E (TangentSpace I : M → Type _) p₀.1
  have hγ_coord := (contMDiffAt_totalSpace_iff.mp (contMDiff_spatialMetric_base γ p₀)).2
  have hβ_coord : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
      (fun q : M × ℝ ↦ (T ⟨q.1, (spatialTangentEquiv q).symm (β q)⟩).2) p₀ :=
    (contMDiffAt_totalSpace_iff.mp (contMDiff_spatialShift_tangent β p₀)).2
  let fstL := ContinuousLinearMap.fst ℝ E ℝ; let sndL := ContinuousLinearMap.snd ℝ E ℝ
  let spatialCoord : (M × ℝ) → (E × ℝ →L[ℝ] E) := fun q ↦ fstL +
    (ContinuousLinearMap.smulRightL ℝ (E × ℝ) E sndL)
      ((T ⟨q.1, (spatialTangentEquiv q).symm (β q)⟩).2)
  have hspatial : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E × ℝ →L[ℝ] E) ∞ spatialCoord p₀ :=
    contMDiffAt_const.add ((ContinuousLinearMap.smulRightL ℝ (E × ℝ) E
      sndL).contDiff.contMDiff.contMDiffAt.comp p₀ hβ_coord)
  let postCoord : (M × ℝ) → (E × ℝ →L[ℝ] E →L[ℝ] ℝ) := fun q ↦
    ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p₀.1
      ⟨q.1, spatialBilinBase q (γ.inner q)⟩).2).comp (spatialCoord q)
  have hpost := ((ContinuousLinearMap.compL ℝ (E × ℝ) E
    (E →L[ℝ] ℝ)).contDiff.contMDiff.contMDiffAt.comp p₀ hγ_coord).clm_apply hspatial
  let precompL := (ContinuousLinearMap.compL ℝ (E × ℝ) E ℝ).flip
  let b₁Coord : (M × ℝ) → (E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ) := fun q ↦
    (precompL (spatialCoord q)).comp (postCoord q)
  have hpre := precompL.contDiff.contMDiff.contMDiffAt.comp p₀ hspatial
  have hb₁ := ((ContinuousLinearMap.compL ℝ (E × ℝ) (E →L[ℝ] ℝ)
    (E × ℝ →L[ℝ] ℝ)).contDiff.contMDiff.contMDiffAt.comp p₀ hpre).clm_apply hpost
  refine (hb₁.sub (((α.contMDiff p₀).pow 2).smul
    (contMDiffAt_const (c := sndL.smulRight sndL)))).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ)) : M × ℝ → Type _)
    p₀).open_baseSet.mem_nhds (mem_baseSet_trivializationAt (E × ℝ)
      (TangentSpace (I.prod 𝓘(ℝ, ℝ)) : M × ℝ → Type _) p₀)] with q hq
  have hq₁ : q.1 ∈ T.baseSet := by
    simp only [T, TangentBundle.trivializationAt_baseSet] at hq ⊢; exact hq.1
  have hq₂ : q.2 ∈ (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) p₀.2).baseSet := by simp
  have hq' : q ∈ (chartAt (ModelProd H ℝ) p₀).source := by simpa using hq
  have hsymm₂ (r : ℝ) : NormedSpace.fromTangentSpace q.2
      ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) p₀.2).symmL ℝ q.2 r) = r := by
    rw [Trivialization.symmL_apply _ hq₂]
    have hs := (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) p₀.2).symm_apply_apply_mk hq₂
      ((NormedSpace.fromTangentSpace q.2).symm r)
    rw [trivializationAt_model_space_apply] at hs
    exact congrArg (NormedSpace.fromTangentSpace q.2) hs
  have hβ_eq : T.symmL ℝ q.1 ((T ⟨q.1, (spatialTangentEquiv q).symm (β q)⟩).2) =
      (spatialTangentEquiv q).symm (β q) := by
    rw [Trivialization.symmL_apply _ hq₁]; exact T.symm_apply_apply_mk hq₁ _
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  simp only [hom_trivializationAt_apply]; rw [inCoordinates_apply_eq₂ hq hq (by simp)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_apply, admBilin_apply]
  rw [← Trivialization.symmL_apply (R := ℝ) _ hq, ← Trivialization.symmL_apply (R := ℝ) _ hq,
    tangentSpaceProdEquiv_symmL_trivializationAt (I := I) (J := 𝓘(ℝ, ℝ)) hq',
    tangentSpaceProdEquiv_symmL_trivializationAt (I := I) (J := 𝓘(ℝ, ℝ)) hq',
    hsymm₂ v.2, hsymm₂ w.2]
  simp only [sub_apply, Function.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRightL_apply_apply,
    ContinuousLinearMap.smulRight_apply, add_apply, precompL, fstL, sndL, spatialCoord]
  rw [inCoordinates_apply_eq₂ hq₁ hq₁ (by simp)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_apply, spatialBilinBase, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply, ContinuousLinearEquiv.coe_coe]
  have harg (z : E × ℝ) : spatialTangentEquiv q (T.symmL ℝ q.1
      (z.1 + z.2 • (T ⟨q.1, (spatialTangentEquiv q).symm (β q)⟩).2)) =
      spatialTangentEquiv q (T.symmL ℝ q.1 z.1) + z.2 • β q := by
    rw [map_add, map_smul, hβ_eq, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  rw [← Trivialization.symmL_apply (R := ℝ) _ hq₁, ← Trivialization.symmL_apply (R := ℝ) _ hq₁,
    harg v, harg w]
  simp only [map_add, map_smul, Pi.smul_apply', smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_snd', smul_eq_mul, T]; ring

private def admIsoEquiv (α : C^∞⟮I.prod 𝓘(ℝ, ℝ), M × ℝ; ℝ⟯) (hα : ∀ p, 0 < α p)
    (β : Cₛ^∞⟮I.prod 𝓘(ℝ, ℝ); E, SpatialTangent I M⟯) (p : M × ℝ) :
    TangentSpace (I.prod 𝓘(ℝ, ℝ)) p ≃ₗ[ℝ] (SpatialTangent I M p × ℝ) :=
  let e := tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p
  { toFun := fun v ↦
      (spatialTangentEquiv p (e v).1 + NormedSpace.fromTangentSpace p.2 (e v).2 • β p,
        α p * NormedSpace.fromTangentSpace p.2 (e v).2)
    invFun := fun u ↦ e.symm ((spatialTangentEquiv p).symm (u.1 - ((α p)⁻¹ * u.2) • β p),
      (NormedSpace.fromTangentSpace p.2).symm ((α p)⁻¹ * u.2))
    left_inv := fun v ↦ e.injective <| by
      rw [ContinuousLinearEquiv.apply_symm_apply]; ext <;> simp [inv_mul_cancel_left₀ (hα p).ne']
    right_inv := fun u ↦ by ext <;> simp [mul_inv_cancel_left₀ (hα p).ne']
    map_add' := fun v w ↦ by ext <;> simp [add_smul, mul_add]; abel
    map_smul' := fun c v ↦ by
      ext; · simp [smul_add, smul_smul]
      · simp only [map_smul, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring }

private theorem admIsoEquiv_apply (α : C^∞⟮I.prod 𝓘(ℝ, ℝ), M × ℝ; ℝ⟯) (hα : ∀ p, 0 < α p)
    (β : Cₛ^∞⟮I.prod 𝓘(ℝ, ℝ); E, SpatialTangent I M⟯) (p : M × ℝ)
    (v : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) : admIsoEquiv α hα β p v =
      (spatialTangentEquiv p (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).1 +
          NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).2 •
            β p,
        α p * NormedSpace.fromTangentSpace p.2
          (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).2) := rfl

/-- The **Arnowitt--Deser--Misner (ADM) `(n + 1)`-metric** on `M × ℝ` associated to positive lapse
`α`, shift `β`, and spatial Riemannian metric `γ`. -/
def admMetric (α : C^∞⟮I.prod 𝓘(ℝ, ℝ), M × ℝ; ℝ⟯) (hα : ∀ p, 0 < α p)
    (β : Cₛ^∞⟮I.prod 𝓘(ℝ, ℝ); E, SpatialTangent I M⟯)
    (γ : ContMDiffRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) ∞ E (SpatialTangent I M)) :
    ContMDiffNondegenerateMetric (I := I.prod 𝓘(ℝ, ℝ)) (M := M × ℝ) where
  toContMDiffSection := { toFun := admBilin α β γ, contMDiff_toFun := contMDiff_admBilin α β γ }
  symm p := ⟨fun v w ↦ by
    change admBilin α β γ p v w = admBilin α β γ p w v
    rw [admBilin_apply, admBilin_apply, γ.symm]; ring⟩
  nondegenerate p := by
    let e := admIsoEquiv α hα β p
    have heq (v w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
        admBilin α β γ p v w = γ.inner p (e v).1 (e w).1 - (e v).2 * (e w).2 := by
      rw [admBilin_apply, admIsoEquiv_apply, admIsoEquiv_apply]; ring
    have hleft (v : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) (hv : ∀ w, admBilin α β γ p v w = 0) :
        v = 0 := e.injective <| by
      rw [map_zero]
      have h1 : (e v).1 = 0 := by
        by_contra hne; have h := hv (e.symm ((e v).1, 0))
        rw [heq, e.apply_symm_apply] at h; simp only [mul_zero, sub_zero] at h
        exact (γ.pos p _ hne).ne' h
      have h2 : (e v).2 = 0 := by
        have h := hv (e.symm (0, 1)); rw [heq, e.apply_symm_apply, h1] at h
        simp only [map_zero, mul_one, zero_sub, neg_eq_zero] at h; exact h
      exact Prod.ext h1 h2
    exact ⟨hleft, fun v hv ↦ hleft v fun w ↦ (by rw [admBilin_apply, admBilin_apply, γ.symm]; ring :
      admBilin α β γ p v w = admBilin α β γ p w v).trans (hv w)⟩

/-- Evaluation of `admMetric α hα β γ` in orthogonal-shift form. -/
@[simp] theorem admMetric_apply (α : C^∞⟮I.prod 𝓘(ℝ, ℝ), M × ℝ; ℝ⟯) {hα : ∀ p, 0 < α p}
    (β : Cₛ^∞⟮I.prod 𝓘(ℝ, ℝ); E, SpatialTangent I M⟯)
    (γ : ContMDiffRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) ∞ E (SpatialTangent I M))
    (p : M × ℝ) (v w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    admMetric α hα β γ p v w =
      γ.inner p (spatialTangentEquiv p (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).1 +
          NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).2 •
            β p)
        (spatialTangentEquiv p (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).1 +
          NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).2 •
            β p) -
        (α p) ^ 2 *
          NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).2 *
          NormedSpace.fromTangentSpace p.2
            (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).2 :=
  admBilin_apply α β γ p v w

/-- Expanded ADM coordinate form of `admMetric α hα β γ`. -/
theorem admMetric_apply_expand (α : C^∞⟮I.prod 𝓘(ℝ, ℝ), M × ℝ; ℝ⟯) {hα : ∀ p, 0 < α p}
    (β : Cₛ^∞⟮I.prod 𝓘(ℝ, ℝ); E, SpatialTangent I M⟯)
    (γ : ContMDiffRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) ∞ E (SpatialTangent I M))
    (p : M × ℝ) (v w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    let v₁ := spatialTangentEquiv p (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).1
    let τ₁ := NormedSpace.fromTangentSpace p.2
      (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).2
    let v₂ := spatialTangentEquiv p (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).1
    let τ₂ := NormedSpace.fromTangentSpace p.2
      (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).2
    admMetric α hα β γ p v w = (γ.inner p (β p) (β p) - (α p) ^ 2) * τ₁ * τ₂ +
      τ₁ * γ.inner p (β p) v₂ + τ₂ * γ.inner p v₁ (β p) + γ.inner p v₁ v₂ := by
  intro v₁ τ₁ v₂ τ₂; rw [admMetric_apply]
  simp only [v₁, v₂, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]; ring

/-- Unit-time evaluation: `-g_p((u, 1), (u, 1)) = (α p)² - γ_p(β_p + u, β_p + u)`. -/
theorem admMetric_apply_unitTime (α : C^∞⟮I.prod 𝓘(ℝ, ℝ), M × ℝ; ℝ⟯) {hα : ∀ p, 0 < α p}
    (β : Cₛ^∞⟮I.prod 𝓘(ℝ, ℝ); E, SpatialTangent I M⟯)
    (γ : ContMDiffRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) ∞ E (SpatialTangent I M))
    (p : M × ℝ) (u : TangentSpace I p.1) :
    -admMetric α hα β γ p
        ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p).symm
          (u, (NormedSpace.fromTangentSpace p.2).symm 1))
        ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p).symm
          (u, (NormedSpace.fromTangentSpace p.2).symm 1)) =
      (α p) ^ 2 - γ.inner p (β p + spatialTangentEquiv p u) (β p + spatialTangentEquiv p u) := by
  rw [admMetric_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  simp only [one_smul, mul_one]; rw [add_comm (spatialTangentEquiv p u) (β p)]; ring

/-- **Lorentzian signature of the ADM metric**: `(M × ℝ, admMetric α hα β γ)` has signature
`(dim M, 1)` everywhere. -/
theorem isLorentzianMetric_admMetric [FiniteDimensional ℝ E]
    (α : C^∞⟮I.prod 𝓘(ℝ, ℝ), M × ℝ; ℝ⟯) {hα : ∀ p, 0 < α p}
    (β : Cₛ^∞⟮I.prod 𝓘(ℝ, ℝ); E, SpatialTangent I M⟯)
    (γ : ContMDiffRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) ∞ E (SpatialTangent I M)) :
    IsLorentzianMetric (Module.finrank ℝ E) (admMetric α hα β γ) := by
  rw [isLorentzianMetric_iff]; intro p
  have : FiniteDimensional ℝ (SpatialTangent I M p) :=
    (spatialTangentEquiv p).toLinearEquiv.finiteDimensional
  let Q₁ : QuadraticForm ℝ (SpatialTangent I M p) := (γ.inner p).toBilinForm.toQuadraticMap
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ); let eL := admIsoEquiv α hα β p
  let e : ((admMetric α hα β γ p).toBilinForm.toQuadraticMap).IsometryEquiv (Q₁.prod (-Qsq)) :=
    { toLinearEquiv := eL
      map_app' := fun v ↦ by
        change γ.inner p (eL v).1 (eL v).1 + -((eL v).2 * (eL v).2) = admMetric α hα β γ p v v
        rw [admMetric_apply, admIsoEquiv_apply]; ring }
  obtain ⟨hneg₁, hr₁⟩ :=
    (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Q₁).mp fun v hv ↦ γ.pos p v hv
  have hpos₁ := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q₁
    (QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr hr₁)
  rw [hneg₁, add_zero, ← (spatialTangentEquiv p).toLinearEquiv.finrank_eq] at hpos₁
  obtain ⟨hneg₂, hr₂⟩ := (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp
    fun r hr ↦ mul_self_pos.mpr hr
  have hpos₂ := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq
    (QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr hr₂)
  rw [hneg₂, add_zero, Module.finrank_self] at hpos₂
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, QuadraticMap.Equivalent.sigPos_eq ⟨e⟩,
      QuadraticForm.sigPos_prod]; change sigPos Q₁ + sigPos (-Qsq) = Module.finrank ℝ E
    rw [sigPos_neg, hpos₁, hneg₂, add_zero]; rfl
  · rw [ContMDiffNondegenerateMetric.signature_snd, QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩,
      QuadraticForm.sigNeg_prod]; change sigNeg Q₁ + sigNeg (-Qsq) = 1
    rw [sigNeg_neg, hneg₁, hpos₂, zero_add]

/-- The canonical future-directed timelike normal field `n = (-β_p, 1)` for `admMetric`. -/
def admNormalTimeOrientation (α : C^∞⟮I.prod 𝓘(ℝ, ℝ), M × ℝ; ℝ⟯) (hα : ∀ p, 0 < α p)
    (β : Cₛ^∞⟮I.prod 𝓘(ℝ, ℝ); E, SpatialTangent I M⟯)
    (γ : ContMDiffRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) ∞ E (SpatialTangent I M)) :
    TimeOrientation (admMetric α hα β γ) :=
  let v1 : ∀ p : M × ℝ, TangentSpace I p.1 := fun p ↦ -(spatialTangentEquiv p).symm (β p)
  let v2 : ∀ p : M × ℝ, TangentSpace 𝓘(ℝ, ℝ) p.2 :=
    fun p ↦ (NormedSpace.fromTangentSpace p.2).symm 1
  { timeField :=
      { toFun := fun p ↦ (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p).symm (v1 p, v2 p)
        contMDiff_toFun := by
          have hv2 : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ).tangent ∞
              (fun p : M × ℝ ↦ TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ, ℝ)) p.2 (v2 p)) :=
            fun p₀ ↦ contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_snd,
              (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
                (Filter.Eventually.of_forall fun p ↦ by
                  dsimp only; rw [trivializationAt_model_space_apply]; rfl)⟩
          have heq : (fun p : M × ℝ ↦ TotalSpace.mk' (E × ℝ)
              (E := TangentSpace (I.prod 𝓘(ℝ, ℝ))) p
              ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p).symm (v1 p, v2 p))) =
            (equivTangentBundleProd I M 𝓘(ℝ, ℝ) ℝ).symm ∘ fun p ↦
              (TotalSpace.mk' E p.1 (v1 p),
                TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ, ℝ)) p.2 (v2 p)) :=
            funext fun p ↦ by simp only [Function.comp_apply, tangentSpaceProdEquiv_symm_apply]; rfl
          rw [heq]; exact (contMDiff_equivTangentBundleProd_symm (I := I) (M := M)
            (I' := 𝓘(ℝ, ℝ)) (M' := ℝ)).comp ((contMDiff_spatialShift_tangent (-β)).prodMk hv2) }
    timelike := fun p ↦ by
      change admMetric α hα β γ p
        ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p).symm (v1 p, v2 p))
        ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p).symm (v1 p, v2 p)) < 0
      rw [admMetric_apply, ContinuousLinearEquiv.apply_symm_apply]
      simp only [v1, v2, map_neg, ContinuousLinearEquiv.apply_symm_apply, one_smul, neg_add_cancel,
        map_zero, mul_one, zero_sub, Left.neg_neg_iff]; exact sq_pos_of_pos (hα p) }

theorem admNormalTimeOrientation_apply (α : C^∞⟮I.prod 𝓘(ℝ, ℝ), M × ℝ; ℝ⟯)
    {hα : ∀ p, 0 < α p} (β : Cₛ^∞⟮I.prod 𝓘(ℝ, ℝ); E, SpatialTangent I M⟯)
    (γ : ContMDiffRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) ∞ E (SpatialTangent I M)) (p : M × ℝ) :
    tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p (admNormalTimeOrientation α hα β γ p) =
      (-(spatialTangentEquiv p).symm (β p), (NormedSpace.fromTangentSpace p.2).symm 1) :=
  (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p).apply_symm_apply _

/-- The normal vector `n = (-β_p, 1)` has Lorentzian squared norm `-(α p)²`. -/
theorem admMetric_normal_self (α : C^∞⟮I.prod 𝓘(ℝ, ℝ), M × ℝ; ℝ⟯) {hα : ∀ p, 0 < α p}
    (β : Cₛ^∞⟮I.prod 𝓘(ℝ, ℝ); E, SpatialTangent I M⟯)
    (γ : ContMDiffRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) ∞ E (SpatialTangent I M)) (p : M × ℝ) :
    admMetric α hα β γ p (admNormalTimeOrientation α hα β γ p)
        (admNormalTimeOrientation α hα β γ p) = -(α p) ^ 2 := by
  rw [admMetric_apply, admNormalTimeOrientation_apply]; simp

/-- The normal vector `n = (-β_p, 1)` is strictly timelike everywhere. -/
theorem admMetric_normal_self_neg (α : C^∞⟮I.prod 𝓘(ℝ, ℝ), M × ℝ; ℝ⟯) {hα : ∀ p, 0 < α p}
    (β : Cₛ^∞⟮I.prod 𝓘(ℝ, ℝ); E, SpatialTangent I M⟯)
    (γ : ContMDiffRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) ∞ E (SpatialTangent I M)) (p : M × ℝ) :
    admMetric α hα β γ p (admNormalTimeOrientation α hα β γ p)
        (admNormalTimeOrientation α hα β γ p) < 0 :=
  (admMetric_normal_self α β γ p).symm ▸ neg_lt_zero.mpr (sq_pos_of_pos (hα p))

/-- The normal vector `n = (-β_p, 1)` is orthogonal to every horizontal spatial vector `(v, 0)`. -/
theorem admMetric_normal_horiz (α : C^∞⟮I.prod 𝓘(ℝ, ℝ), M × ℝ; ℝ⟯) {hα : ∀ p, 0 < α p}
    (β : Cₛ^∞⟮I.prod 𝓘(ℝ, ℝ); E, SpatialTangent I M⟯)
    (γ : ContMDiffRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) ∞ E (SpatialTangent I M))
    (p : M × ℝ) (v : TangentSpace I p.1) :
    admMetric α hα β γ p (admNormalTimeOrientation α hα β γ p)
        ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p).symm (v, 0)) = 0 := by
  rw [admMetric_apply, admNormalTimeOrientation_apply, ContinuousLinearEquiv.apply_symm_apply]
  simp only [map_neg, ContinuousLinearEquiv.apply_symm_apply, one_smul, neg_add_cancel, map_zero,
    zero_apply, mul_zero, sub_zero]

/-- Horizontal spatial vectors `(v, 0)` are orthogonal to the normal vector `n = (-β_p, 1)`. -/
theorem admMetric_horiz_normal (α : C^∞⟮I.prod 𝓘(ℝ, ℝ), M × ℝ; ℝ⟯) {hα : ∀ p, 0 < α p}
    (β : Cₛ^∞⟮I.prod 𝓘(ℝ, ℝ); E, SpatialTangent I M⟯)
    (γ : ContMDiffRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) ∞ E (SpatialTangent I M))
    (p : M × ℝ) (v : TangentSpace I p.1) :
    admMetric α hα β γ p ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p).symm (v, 0))
        (admNormalTimeOrientation α hα β γ p) = 0 :=
  (ContMDiffNondegenerateMetric.apply_comm _ _ _ _).trans (admMetric_normal_horiz α β γ p v)

/-- Pairing `admNormalTimeOrientation` with any tangent vector `w` gives `-(α p)² * w_time`. -/
theorem admMetric_normal_apply (α : C^∞⟮I.prod 𝓘(ℝ, ℝ), M × ℝ; ℝ⟯) {hα : ∀ p, 0 < α p}
    (β : Cₛ^∞⟮I.prod 𝓘(ℝ, ℝ); E, SpatialTangent I M⟯)
    (γ : ContMDiffRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) ∞ E (SpatialTangent I M))
    (p : M × ℝ) (w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    admMetric α hα β γ p (admNormalTimeOrientation α hα β γ p) w = -(α p) ^ 2 *
      NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).2 := by
  rw [admMetric_apply, admNormalTimeOrientation_apply]; simp

/-- Characterization of future-pointing causal vectors for `admNormalTimeOrientation`. -/
theorem isFutureCausalVector_admNormal_iff (α : C^∞⟮I.prod 𝓘(ℝ, ℝ), M × ℝ; ℝ⟯)
    {hα : ∀ p, 0 < α p} (β : Cₛ^∞⟮I.prod 𝓘(ℝ, ℝ); E, SpatialTangent I M⟯)
    (γ : ContMDiffRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) ∞ E (SpatialTangent I M))
    (p : M × ℝ) (w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    IsFutureCausalVector (admNormalTimeOrientation α hα β γ) p w ↔
      γ.inner p (spatialTangentEquiv p (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).1 +
          NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).2 •
            β p)
        (spatialTangentEquiv p (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).1 +
          NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).2 •
            β p) ≤
        ((α p) * NormedSpace.fromTangentSpace p.2
          (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).2) ^ 2 ∧
      0 < NormedSpace.fromTangentSpace p.2
        (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).2 := by
  rw [isFutureCausalVector_iff, admMetric_apply, admMetric_normal_apply]
  have hpos : 0 < (α p) ^ 2 := sq_pos_of_pos (hα p)
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩

end AdmMetric

section AdmMatrix

/-- The `(n + 1) × (n + 1)` ADM metric matrix `G` associated to `Γ`, `b`, and `a`. -/
def admMatrix {n : ℕ} (Γ : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (a : ℝ) :
    Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks Γ (Matrix.of fun i (_ : Fin 1) ↦ (Γ *ᵥ b) i)
    (Matrix.of fun (_ : Fin 1) j ↦ (Γ *ᵥ b) j)
    (Matrix.of fun _ _ : Fin 1 ↦ dotProduct b (Γ *ᵥ b) - a ^ 2)

@[simp] theorem admMatrix_inl_inl {n : ℕ} (Γ : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (a : ℝ)
    (i j : Fin n) : admMatrix Γ b a (Sum.inl i) (Sum.inl j) = Γ i j := by rfl

@[simp] theorem admMatrix_inl_inr {n : ℕ} (Γ : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (a : ℝ)
    (i : Fin n) (k : Fin 1) : admMatrix Γ b a (Sum.inl i) (Sum.inr k) = (Γ *ᵥ b) i := by rfl

@[simp] theorem admMatrix_inr_inl {n : ℕ} (Γ : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (a : ℝ)
    (k : Fin 1) (j : Fin n) : admMatrix Γ b a (Sum.inr k) (Sum.inl j) = (Γ *ᵥ b) j := by rfl

@[simp] theorem admMatrix_inr_inr {n : ℕ} (Γ : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (a : ℝ)
    (k l : Fin 1) :
    admMatrix Γ b a (Sum.inr k) (Sum.inr l) = dotProduct b (Γ *ᵥ b) - a ^ 2 := by rfl

/-- When `Γ` is symmetric, `admMatrix Γ b a` factors by block congruence `Uᵀ * D * U`. -/
theorem admMatrix_eq_transpose_mul_mul {n : ℕ} {Γ : Matrix (Fin n) (Fin n) ℝ}
    (hΓ : Γ.IsSymm) (b : Fin n → ℝ) (a : ℝ) :
    let U : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks 1 (Matrix.of fun i (_ : Fin 1) ↦ b i) 0 1
    let D : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks Γ 0 0 (Matrix.of fun _ _ : Fin 1 ↦ -a ^ 2)
    admMatrix Γ b a = Uᵀ * D * U := by
  intro U D; rw [admMatrix, Matrix.fromBlocks_transpose, Matrix.transpose_one,
    Matrix.transpose_zero, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  ext (i | k) (j | l)
  · simp
  · simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hΓ.apply, mul_comm]
  · obtain rfl := Subsingleton.elim k 0; obtain rfl := Subsingleton.elim l 0
    simp only [mulVec, dotProduct, Finset.mul_sum, Fin.isValue, fromBlocks_apply₂₂, of_apply,
      one_mul, Matrix.mul_zero, add_zero, mul_one, Matrix.zero_mul, Matrix.mul_one, transpose_one,
      zero_add, Matrix.add_apply, Matrix.mul_apply, transpose_apply, Finset.sum_mul]
    have hs : ∑ x, ∑ y, b x * (Γ x y * b y) = ∑ j, ∑ j₁, b j₁ * Γ j₁ j * b j :=
      Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith

/-- **ADM block determinant identity**: `det G = -a² det Γ`. -/
theorem admMatrix_det {n : ℕ} (Γ : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (a : ℝ) :
    (admMatrix Γ b a).det = -a ^ 2 * Γ.det := by
  let U : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks 1 (Matrix.of fun i (_ : Fin 1) ↦ -b i) 0 1
  have hU_det : U.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  have hprod : admMatrix Γ b a * U = Matrix.fromBlocks Γ 0
      (Matrix.of fun (_ : Fin 1) j ↦ (Γ *ᵥ b) j) (Matrix.of fun _ _ : Fin 1 ↦ -a ^ 2) := by
    rw [admMatrix, Matrix.fromBlocks_multiply]; ext (i | k) (j | l)
    · simp
    · simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
    · simp
    · obtain rfl := Subsingleton.elim k 0; obtain rfl := Subsingleton.elim l 0
      simp only [mul_one, mulVec, dotProduct, Matrix.mul_zero, add_zero, Matrix.mul_one,
        Finset.mul_sum, Fin.isValue, fromBlocks_apply₂₂, Matrix.add_apply, Matrix.mul_apply,
        of_apply, mul_neg, Finset.sum_mul, Finset.sum_neg_distrib]
      have hs : ∑ x, ∑ y, Γ x y * b y * b x = ∑ x, ∑ y, b x * (Γ x y * b y) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
  rw [← mul_one (admMatrix Γ b a).det, ← hU_det, ← Matrix.det_mul, hprod,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one]; simp [mul_comm]

/-- Block determinant identity for any `(n + 1) × (n + 1)` matrix with ADM block entries. -/
theorem det_eq_of_admMatrix {n : ℕ} (G : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ)
    (Γ : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (a : ℝ)
    (h11 : ∀ i j, G (Sum.inl i) (Sum.inl j) = Γ i j)
    (h12 : ∀ i, G (Sum.inl i) (Sum.inr 0) = (Γ *ᵥ b) i)
    (h21 : ∀ j, G (Sum.inr 0) (Sum.inl j) = (Γ *ᵥ b) j)
    (h22 : G (Sum.inr 0) (Sum.inr 0) = dotProduct b (Γ *ᵥ b) - a ^ 2) :
    G.det = -a ^ 2 * Γ.det := by
  rw [show G = admMatrix Γ b a from by
    ext (i | k) (j | l)
    · exact h11 i j
    · obtain rfl := Fin.eq_zero l; exact h12 i
    · obtain rfl := Fin.eq_zero k; exact h21 j
    · obtain rfl := Fin.eq_zero k; obtain rfl := Fin.eq_zero l; exact h22, admMatrix_det]

end AdmMatrix

section WorldHistory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The **world-history time-preserving diffeomorphism** `Ψ(x, t) = (h t x, t)` on `M × ℝ`. -/
def worldHistoryDiffeomorph (h : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ h p.1 p.2))
    (hh' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ (h p.1).symm p.2)) :
    (M × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (M × ℝ) where
  toFun p := (h p.2 p.1, p.2); invFun p := ((h p.2).symm p.1, p.2)
  left_inv p := Prod.ext ((h p.2).symm_apply_apply p.1) rfl
  right_inv p := Prod.ext ((h p.2).apply_symm_apply p.1) rfl
  contMDiff_toFun := (hh.comp (contMDiff_snd.prodMk contMDiff_fst)).prodMk contMDiff_snd
  contMDiff_invFun := (hh'.comp (contMDiff_snd.prodMk contMDiff_fst)).prodMk contMDiff_snd

@[simp] theorem worldHistoryDiffeomorph_apply (h : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ h p.1 p.2))
    (hh' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ (h p.1).symm p.2)) (x : M) (t : ℝ) :
    worldHistoryDiffeomorph h hh hh' (x, t) = (h t x, t) := by rfl

@[simp] theorem worldHistoryDiffeomorph_symm_apply (h : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ h p.1 p.2))
    (hh' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ (h p.1).symm p.2)) (y : M) (t : ℝ) :
    (worldHistoryDiffeomorph h hh hh').symm (y, t) = ((h t).symm y, t) := by rfl

/-- The pulled-back lapse `α ∘ O` along a time-preserving diffeomorphism `O(x, t) = (O t x, t)`. -/
def pullbackTimePreservingLapse (O : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hO : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ O p.1 p.2))
    (hO' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ (O p.1).symm p.2))
    (α : C^∞⟮I.prod 𝓘(ℝ, ℝ), M × ℝ; ℝ⟯) : C^∞⟮I.prod 𝓘(ℝ, ℝ), M × ℝ; ℝ⟯ :=
  α.comp (worldHistoryDiffeomorph O hO hO').toContMDiffMap

@[simp] theorem pullbackTimePreservingLapse_apply (O : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hO : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ O p.1 p.2))
    (hO' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ (O p.1).symm p.2))
    (α : C^∞⟮I.prod 𝓘(ℝ, ℝ), M × ℝ; ℝ⟯) (x : M) (t : ℝ) :
    pullbackTimePreservingLapse O hO hO' α (x, t) = α (O t x, t) := by rfl

theorem pullbackTimePreservingLapse_pos (O : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hO : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ O p.1 p.2))
    (hO' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ (O p.1).symm p.2))
    {α : C^∞⟮I.prod 𝓘(ℝ, ℝ), M × ℝ; ℝ⟯} (hα : ∀ p, 0 < α p) :
    ∀ p, 0 < pullbackTimePreservingLapse O hO hO' α p :=
  fun p ↦ hα (worldHistoryDiffeomorph O hO hO' p)

/-- **Pushforward tangent formula** for `Ψ(x, t) = (h t x, t)`:
`dΨ_{(x, t)}(v, τ) = (d(h t)_x v + τ • eulerianField I h t (h t x), τ)`. -/
theorem worldHistoryDiffeomorph_mfderiv_apply (h : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ h p.1 p.2))
    (hh' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ (h p.1).symm p.2))
    (x : M) (t : ℝ) (w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (x, t)) :
    tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (h t x, t)
        (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (worldHistoryDiffeomorph h hh hh') (x, t) w) =
      (mfderiv I I (h t) x (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (x, t) w).1 +
          NormedSpace.fromTangentSpace t
              (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (x, t) w).2 •
            eulerianField I (fun u ↦ (h u).toEquiv) t (h t x),
        (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (x, t) w).2) := by
  let e := fun p : M × ℝ ↦ tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p
  let f : M × ℝ → M := fun p ↦ h p.2 p.1
  have hf : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) I f (x, t) :=
    ((hh.comp (contMDiff_snd.prodMk contMDiff_fst)).mdifferentiable (by simp)) (x, t)
  let w₁ := (e (x, t) w).1; let w₂ := (e (x, t) w).2; let τ := NormedSpace.fromTangentSpace t w₂
  have ht_deriv : mfderiv 𝓘(ℝ, ℝ) I (fun z : ℝ ↦ h z x) t w₂ =
      τ • eulerianField I (fun u ↦ (h u).toEquiv) t (h t x) := by
    have hvec : w₂ = τ • (NormedSpace.fromTangentSpace t).symm 1 :=
      (NormedSpace.fromTangentSpace t).injective (by simp [τ, w₂])
    rw [hvec, map_smul]; congr 1; exact curveVelocity_apply.symm.trans
      (eulerianField_apply_apply (I := I) (φ := fun u ↦ (h u).toEquiv) (t := t) x).symm
  have hpeq := congrArg (fun p ↦ mfderiv I I (h t) x p.1 +
      mfderiv 𝓘(ℝ, ℝ) I (fun z : ℝ ↦ h z x) t p.2)
    (tangentSpaceProdEquiv_apply (I := I) (J := 𝓘(ℝ, ℝ)) (x, t) w).symm
  have hf_eq : mfderiv (I.prod 𝓘(ℝ, ℝ)) I f (x, t) w = mfderiv I I (h t) x w₁ +
      τ • eulerianField I (fun u ↦ (h u).toEquiv) t (h t x) :=
    (mfderiv_prod_eq_add_apply (I := I) (I' := 𝓘(ℝ, ℝ)) (v := w) hf).trans
      (hpeq.trans (congrArg (mfderiv I I (h t) x w₁ + ·) ht_deriv))
  have hsnd : mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) Prod.snd (x, t) w = w₂ := by
    rw [mfderiv_snd]; exact (congrArg Prod.snd (tangentSpaceProdEquiv_apply _ w)).symm
  have hprod : mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
      (worldHistoryDiffeomorph h hh hh') (x, t) = (mfderiv (I.prod 𝓘(ℝ, ℝ)) I f (x, t)).prod
        (mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) Prod.snd (x, t)) :=
    mfderiv_prodMk hf (mdifferentiableAt_snd (I := I) (I' := 𝓘(ℝ, ℝ)) (x := (x, t)))
  rw [hprod]; change e (h t x, t) (mfderiv (I.prod 𝓘(ℝ, ℝ)) I f (x, t) w,
    mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) Prod.snd (x, t) w) = _
  exact (tangentSpaceProdEquiv_apply (I := I) (J := 𝓘(ℝ, ℝ)) (h t x, t) _).trans
    (Prod.ext hf_eq hsnd)

/-- Pushforward of `∂_t = (0, 1)` under `Ψ(x, t) = (h t x, t)`. -/
theorem worldHistoryDiffeomorph_pushforward_dt (h : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ h p.1 p.2))
    (hh' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ (h p.1).symm p.2)) (x : M) (t : ℝ) :
    mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (worldHistoryDiffeomorph h hh hh') (x, t)
        ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (x, t)).symm
          (0, (NormedSpace.fromTangentSpace t).symm 1)) =
      (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (h t x, t)).symm
        (eulerianField I (fun u ↦ (h u).toEquiv) t (h t x),
          (NormedSpace.fromTangentSpace t).symm 1) :=
  (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (h t x, t)).injective <| by
    rw [worldHistoryDiffeomorph_mfderiv_apply]; simp

/-- Pushforward of a horizontal spatial vector `(v, 0)` under `Ψ(x, t) = (h t x, t)`. -/
theorem worldHistoryDiffeomorph_pushforward_horiz (h : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ h p.1 p.2))
    (hh' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ (h p.1).symm p.2))
    (x : M) (t : ℝ) (v : TangentSpace I x) :
    mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (worldHistoryDiffeomorph h hh hh') (x, t)
        ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (x, t)).symm (v, 0)) =
      (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (h t x, t)).symm (mfderiv I I (h t) x v, 0) :=
  (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (h t x, t)).injective <| by
    rw [worldHistoryDiffeomorph_mfderiv_apply]; simp

/-- Pushforward of `∂_t = (0, 1)` under the inverse world-history diffeomorphism `Ψ⁻¹`. -/
theorem worldHistoryDiffeomorph_symm_mfderiv_dt (h : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ h p.1 p.2))
    (hh' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ (h p.1).symm p.2)) (x : M) (t : ℝ) :
    mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (worldHistoryDiffeomorph h hh hh').symm (h t x, t)
        ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (h t x, t)).symm
          (0, (NormedSpace.fromTangentSpace t).symm 1)) =
      (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (x, t)).symm
        (-mfderiv I I (h t).symm (h t x) (eulerianField I (fun u ↦ (h u).toEquiv) t (h t x)),
          (NormedSpace.fromTangentSpace t).symm 1) := by
  let e := fun p : M × ℝ ↦ tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p
  let Ψ := worldHistoryDiffeomorph h hh hh'
  let X := eulerianField I (fun u ↦ (h u).toEquiv) t (h t x)
  let u₀ := (e (x, t)).symm
    (-mfderiv I I (h t).symm (h t x) X, (NormedSpace.fromTangentSpace t).symm 1)
  have hpush : mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Ψ (x, t) u₀ =
      (e (h t x, t)).symm (0, (NormedSpace.fromTangentSpace t).symm 1) :=
    (e (h t x, t)).injective <| by
      rw [worldHistoryDiffeomorph_mfderiv_apply, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply]; ext
      · simp only [ContinuousLinearEquiv.apply_symm_apply, one_smul]
        exact (congrArg (· + X) ((mfderiv I I (h t) x).map_neg _)).trans
          (neg_add_eq_zero.mpr ((h t).mfderiv_apply_mfderiv_symm_apply (by simp) x X))
      · simp
  rw [← hpush]; exact Ψ.mfderiv_symm_apply_mfderiv_apply (by simp) (x, t) u₀

variable [IsManifold I ∞ M]

/-- The transformed shift `d(O_t⁻¹)(β + eulerianField I O t)` under `O(x, t) = (O t x, t)`. -/
def pullbackTimePreservingShift (O : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hO : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ O p.1 p.2))
    (hO' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ (O p.1).symm p.2))
    (β : Cₛ^∞⟮I.prod 𝓘(ℝ, ℝ); E, SpatialTangent I M⟯) :
    Cₛ^∞⟮I.prod 𝓘(ℝ, ℝ); E, SpatialTangent I M⟯ :=
  spatialShiftOfContMDiff
    (fun p : M × ℝ ↦ mfderiv I I (O p.2).symm (O p.2 p.1)
      ((spatialTangentEquiv (O p.2 p.1, p.2)).symm (β (O p.2 p.1, p.2)) +
        eulerianField I (fun u ↦ (O u).toEquiv) p.2 (O p.2 p.1)))
    (by
      let Ψ := worldHistoryDiffeomorph O hO hO'; let g : M × ℝ → M := fun p ↦ O p.2 p.1
      have hg : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I ∞ g := hO.comp (contMDiff_snd.prodMk contMDiff_fst)
      have hβ' : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I.tangent ∞
          (fun p : M × ℝ ↦ TotalSpace.mk' E (g p) ((spatialTangentEquiv (g p, p.2)).symm
            (β (g p, p.2)))) := (contMDiff_spatialShift_tangent β).comp Ψ.contMDiff
      have heul : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I.tangent ∞
          (fun p : M × ℝ ↦ TotalSpace.mk' E (g p)
            (eulerianField I (fun u ↦ (O u).toEquiv) p.2 (g p))) :=
        (contMDiff_eulerianField (m := ∞) (n := ∞) le_rfl hO hO').comp (contMDiff_snd.prodMk hg)
      intro p₀; let T := trivializationAt E (TangentSpace I : M → Type _)
      have hsum_coord : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
          (fun p : M × ℝ ↦ (T (g p₀) ⟨g p, (spatialTangentEquiv (g p, p.2)).symm (β (g p, p.2)) +
              eulerianField I (fun u ↦ (O u).toEquiv) p.2 (g p)⟩).2) p₀ := by
        refine ((contMDiffAt_totalSpace_iff.mp (hβ' p₀)).2.add
          (contMDiffAt_totalSpace_iff.mp (heul p₀)).2).congr_of_eventuallyEq ?_
        filter_upwards [(hg p₀).continuousAt.preimage_mem_nhds
          ((T (g p₀)).open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ (g p₀)))] with p hp
        have hp' : g p ∈ (T (g p₀)).baseSet := hp
        have hlin (y : TangentSpace I (g p)) :
            (T (g p₀) ⟨g p, y⟩).2 = (T (g p₀)).linearMapAt ℝ (g p) y := by
          simp only [T, Trivialization.linearMapAt_apply, hp', ↓reduceIte]
        dsimp only [Pi.add_apply]; rw [hlin, hlin, hlin, map_add]
      have hO'_uncurry : ContMDiff ((I.prod 𝓘(ℝ, ℝ)).prod I) I ∞
          (Function.uncurry fun (p : M × ℝ) (y : M) ↦ (O p.2).symm y) :=
        hO'.comp ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
      have hL : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E →L[ℝ] E) ∞
          (inTangentCoordinates I I g Prod.fst
            (fun p ↦ mfderiv I I (O p.2).symm (g p)) p₀) p₀ := by
        rw [← (funext fun p ↦ (O p.2).symm_apply_apply p.1 :
          (fun p : M × ℝ ↦ (O p.2).symm (g p)) = Prod.fst)]
        exact ContMDiffAt.mfderiv (fun (p : M × ℝ) (y : M) ↦ (O p.2).symm y) g
          (hO'_uncurry (p₀, g p₀)) (hg p₀) (by simp)
      rw [contMDiffAt_totalSpace_iff]
      refine ⟨contMDiffAt_fst, (hL.clm_apply hsum_coord).congr_of_eventuallyEq ?_⟩
      filter_upwards [continuousAt_fst.preimage_mem_nhds
          ((T p₀.1).open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ p₀.1)),
        (hg p₀).continuousAt.preimage_mem_nhds
          ((T (g p₀)).open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ (g p₀)))]
        with p hp₁ hp₂
      classical
      have hp₁' : p.1 ∈ (T p₀.1).baseSet := hp₁
      simp only [T, inTangentCoordinates, ContinuousLinearMap.inCoordinates, Function.comp_apply,
        ContinuousLinearMap.coe_comp, Trivialization.continuousLinearMapAt_apply,
        Trivialization.linearMapAt_apply, hp₁', ↓reduceIte]
      let v_p : TangentSpace I (g p) := (spatialTangentEquiv (g p, p.2)).symm (β (g p, p.2)) +
        eulerianField I (fun u ↦ (O u).toEquiv) p.2 (g p)
      have hv_symm : (T (g p₀)).symmL ℝ (g p) ((T (g p₀) ⟨g p, v_p⟩).2) = v_p := by
        rw [Trivialization.symmL_apply _ hp₂]; exact (T (g p₀)).symm_apply_apply_mk hp₂ v_p
      exact congrArg (fun u ↦ (T p₀.1 ⟨p.1, mfderiv I I (O p.2).symm (g p) u⟩).2) hv_symm.symm)

@[simp] theorem pullbackTimePreservingShift_apply (O : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hO : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ O p.1 p.2))
    (hO' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ (O p.1).symm p.2))
    (β : Cₛ^∞⟮I.prod 𝓘(ℝ, ℝ); E, SpatialTangent I M⟯) (x : M) (t : ℝ) :
    pullbackTimePreservingShift O hO hO' β (x, t) =
      spatialTangentEquiv (x, t) (mfderiv I I (O t).symm (O t x)
        ((spatialTangentEquiv (O t x, t)).symm (β (O t x, t)) +
          eulerianField I (fun u ↦ (O u).toEquiv) t (O t x))) := by rfl

private def pullbackSpatialTangentMap (O : ℝ → (M ≃ₘ⟮I, I⟯ M)) (p : M × ℝ) :
    SpatialTangent I M p →L[ℝ] SpatialTangent I M (O p.2 p.1, p.2) :=
  (spatialTangentEquiv (O p.2 p.1, p.2)).toContinuousLinearMap.comp
    ((mfderiv I I (O p.2) p.1).comp (spatialTangentEquiv p).symm.toContinuousLinearMap)

/-- The pulled-back time-dependent spatial Riemannian metric `O_t^* γ` on `SpatialTangent I M`. -/
def pullbackTimePreservingSpatialMetric (O : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hO : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ O p.1 p.2))
    (γ : ContMDiffRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) ∞ E (SpatialTangent I M)) :
    ContMDiffRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) ∞ E (SpatialTangent I M) where
  inner p := (ContinuousLinearMap.precomp ℝ (pullbackSpatialTangentMap O p)).comp
    ((γ.inner (O p.2 p.1, p.2)).comp (pullbackSpatialTangentMap O p))
  symm p v w := γ.symm (O p.2 p.1, p.2) _ _
  pos p v hv := γ.pos (O p.2 p.1, p.2) _ fun hzero ↦ hv <| by
    have h0 : mfderiv I I (O p.2) p.1 ((spatialTangentEquiv p).symm v) = 0 :=
      (spatialTangentEquiv (O p.2 p.1, p.2)).injective
        (by simpa [pullbackSpatialTangentMap] using hzero)
    have hinv := (O p.2).mfderiv_symm_apply_mfderiv_apply (by simp) p.1
      ((spatialTangentEquiv p).symm v)
    rw [h0, map_zero] at hinv
    exact (spatialTangentEquiv p).symm.injective (hinv.symm.trans (map_zero _).symm)
  isVonNBounded p := by
    let invMap : SpatialTangent I M (O p.2 p.1, p.2) →L[ℝ] SpatialTangent I M p :=
      (spatialTangentEquiv p).toContinuousLinearMap.comp
        ((mfderiv I I (O p.2).symm (O p.2 p.1)).comp
          (spatialTangentEquiv (O p.2 p.1, p.2)).symm.toContinuousLinearMap)
    refine ((γ.isVonNBounded (O p.2 p.1, p.2)).image invMap).subset ?_
    intro v hv; refine ⟨pullbackSpatialTangentMap O p v, hv, ?_⟩
    have hinv := (congrArg (mfderiv I I (O p.2).symm (O p.2 p.1))
      (ContinuousLinearEquiv.symm_apply_apply (spatialTangentEquiv (O p.2 p.1, p.2)) _)).trans
      ((O p.2).mfderiv_symm_apply_mfderiv_apply (by simp) p.1 ((spatialTangentEquiv p).symm v))
    exact (congrArg (spatialTangentEquiv p) hinv).trans (ContinuousLinearEquiv.apply_symm_apply _ v)
  contMDiff p₀ := by
    let innerFun : ∀ p : M × ℝ, SpatialTangent I M p →L[ℝ] SpatialTangent I M p →L[ℝ] ℝ :=
      fun p ↦ (ContinuousLinearMap.precomp ℝ (pullbackSpatialTangentMap O p)).comp
        ((γ.inner (O p.2 p.1, p.2)).comp (pullbackSpatialTangentMap O p))
    change ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) ((I.prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) q (innerFun q)) p₀
    rw [contMDiffAt_section_iff p₀]; let f : M × ℝ → M := fun p ↦ O p.2 p.1
    have hf : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I ∞ f := hO.comp (contMDiff_snd.prodMk contMDiff_fst)
    have hb := ((contMDiff_spatialMetric_base γ).comp (hf.prodMk contMDiff_snd)) p₀
    have hO_uncurry : ContMDiff ((I.prod 𝓘(ℝ, ℝ)).prod I) I ∞
        (Function.uncurry fun (p : M × ℝ) (x : M) ↦ O p.2 x) :=
      hO.comp ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
    have hL := ContMDiffAt.mfderiv (m := ∞) (n := ∞) (fun (p : M × ℝ) (x : M) ↦ O p.2 x) Prod.fst
      (hO_uncurry (p₀, p₀.1)) contMDiffAt_fst (by simp)
    refine (Bundle.contMDiffAt_trivializationAt_bilinearForm_pullback
      continuousAt_fst hb hL).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.preimage_mem_nhds
      ((chartAt H p₀.1).open_source.mem_nhds (mem_chart_source H p₀.1))] with q hq
    have hbase : spatialBilinBase q (innerFun q) =
        (ContinuousLinearMap.precomp ℝ (mfderiv I I (O q.2) q.1)).comp
          ((spatialBilinBase (f q, q.2) (γ.inner (f q, q.2))).comp (mfderiv I I (O q.2) q.1)) :=
      ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ by
        simp [innerFun, spatialBilinBase, pullbackSpatialTangentMap, f]
    exact (trivializationAt_spatialBilinearForm_eq hq (innerFun q)).trans (by rw [hbase])

@[simp] theorem pullbackTimePreservingSpatialMetric_inner (O : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hO : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ O p.1 p.2))
    (γ : ContMDiffRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) ∞ E (SpatialTangent I M))
    (x : M) (t : ℝ) (v w : SpatialTangent I M (x, t)) :
    (pullbackTimePreservingSpatialMetric O hO γ).inner (x, t) v w =
      γ.inner (O t x, t) (spatialTangentEquiv (O t x, t)
          (mfderiv I I (O t) x ((spatialTangentEquiv (x, t)).symm v)))
        (spatialTangentEquiv (O t x, t)
          (mfderiv I I (O t) x ((spatialTangentEquiv (x, t)).symm w))) := by
  simp [pullbackTimePreservingSpatialMetric, pullbackSpatialTangentMap]

/-- **Gauge covariance of the ADM metric under time-preserving diffeomorphisms**: pulling back
`admMetric α hα β γ` along `Ψ(x, t) = (O t x, t)` yields `admMetric` with lapse `α ∘ Ψ`,
spatial metric `O_t^* γ`, and shift `d(O_t⁻¹)(β + eulerianField I O t)`. -/
theorem admMetric_pullback_timePreserving (α : C^∞⟮I.prod 𝓘(ℝ, ℝ), M × ℝ; ℝ⟯)
    {hα : ∀ p, 0 < α p} (β : Cₛ^∞⟮I.prod 𝓘(ℝ, ℝ); E, SpatialTangent I M⟯)
    (γ : ContMDiffRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) ∞ E (SpatialTangent I M))
    (O : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hO : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ O p.1 p.2))
    (hO' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ (O p.1).symm p.2)) :
    (admMetric α hα β γ).pullbackDiffeomorph (worldHistoryDiffeomorph O hO hO') =
      admMetric (pullbackTimePreservingLapse O hO hO' α)
        (pullbackTimePreservingLapse_pos O hO hO' hα) (pullbackTimePreservingShift O hO hO' β)
        (pullbackTimePreservingSpatialMetric O hO γ) := by
  ext ⟨x, t⟩ w₁ w₂; rw [ContMDiffNondegenerateMetric.pullbackDiffeomorph_apply]
  let e := fun p : M × ℝ ↦ tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p
  let dΨ := mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (worldHistoryDiffeomorph O hO hO') (x, t)
  set v₁ := (e (x, t) w₁).1; set τ₁ := NormedSpace.fromTangentSpace t (e (x, t) w₁).2
  set v₂ := (e (x, t) w₂).1; set τ₂ := NormedSpace.fromTangentSpace t (e (x, t) w₂).2
  set X := eulerianField I (fun u ↦ (O u).toEquiv) t (O t x)
  let βx := (spatialTangentEquiv (O t x, t)).symm (β (O t x, t))
  have hL : admMetric α hα β γ (worldHistoryDiffeomorph O hO hO' (x, t)) (dΨ w₁) (dΨ w₂) =
      γ.inner (O t x, t) (spatialTangentEquiv (O t x, t) (mfderiv I I (O t) x v₁ + τ₁ • X) +
          τ₁ • β (O t x, t))
        (spatialTangentEquiv (O t x, t) (mfderiv I I (O t) x v₂ + τ₂ • X) +
          τ₂ • β (O t x, t)) - α (O t x, t) ^ 2 * τ₁ * τ₂ := by
    rw [admMetric_apply]
    change γ.inner (O t x, t) (spatialTangentEquiv (O t x, t) (e (O t x, t) (dΨ w₁)).1 +
        NormedSpace.fromTangentSpace t (e (O t x, t) (dΨ w₁)).2 • β (O t x, t))
      (spatialTangentEquiv (O t x, t) (e (O t x, t) (dΨ w₂)).1 +
        NormedSpace.fromTangentSpace t (e (O t x, t) (dΨ w₂)).2 • β (O t x, t)) -
      α (O t x, t) ^ 2 * NormedSpace.fromTangentSpace t (e (O t x, t) (dΨ w₁)).2 *
        NormedSpace.fromTangentSpace t (e (O t x, t) (dΨ w₂)).2 = _
    rw [worldHistoryDiffeomorph_mfderiv_apply O hO hO' x t w₁,
      worldHistoryDiffeomorph_mfderiv_apply O hO hO' x t w₂]
  rw [show mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (worldHistoryDiffeomorph O hO hO') (x, t) =
    dΨ from rfl, hL, admMetric_apply, pullbackTimePreservingSpatialMetric_inner,
    pullbackTimePreservingLapse_apply]
  let β' := pullbackTimePreservingShift O hO hO' β (x, t)
  have harg (v : TangentSpace I x) (τ : ℝ) :
      spatialTangentEquiv (O t x, t) (mfderiv I I (O t) x
        ((spatialTangentEquiv (x, t)).symm (spatialTangentEquiv (x, t) v + τ • β'))) =
      spatialTangentEquiv (O t x, t) (mfderiv I I (O t) x v + τ • X) + τ • β (O t x, t) := by
    let u_s : TangentSpace I x := mfderiv I I (O t).symm (O t x) (βx + X)
    have hin : (spatialTangentEquiv (x, t)).symm (spatialTangentEquiv (x, t) v + τ • β') =
        v + τ • u_s := by
      rw [map_add, map_smul, ContinuousLinearEquiv.symm_apply_apply]; dsimp only [β']
      rw [pullbackTimePreservingShift_apply]
      exact congrArg (v + τ • ·) (ContinuousLinearEquiv.symm_apply_apply _ u_s)
    rw [hin, map_add, map_smul, (O t).mfderiv_apply_mfderiv_symm_apply (by simp) x (βx + X),
      smul_add, show mfderiv I I (O t) x v + (τ • βx + τ • X) =
        (mfderiv I I (O t) x v + τ • X) + τ • βx by abel,
      map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  change _ = γ.inner (O t x, t)
      (spatialTangentEquiv (O t x, t) (mfderiv I I (O t) x
        ((spatialTangentEquiv (x, t)).symm (spatialTangentEquiv (x, t) v₁ + τ₁ • β'))))
      (spatialTangentEquiv (O t x, t) (mfderiv I I (O t) x
        ((spatialTangentEquiv (x, t)).symm (spatialTangentEquiv (x, t) v₂ + τ₂ • β')))) -
      α (O t x, t) ^ 2 * τ₁ * τ₂
  rw [harg v₁ τ₁, harg v₂ τ₂]

@[simp] theorem admNormalTimeOrientation_pullback_timePreserving_apply
    (α : C^∞⟮I.prod 𝓘(ℝ, ℝ), M × ℝ; ℝ⟯) {hα : ∀ p, 0 < α p}
    (β : Cₛ^∞⟮I.prod 𝓘(ℝ, ℝ); E, SpatialTangent I M⟯)
    (γ : ContMDiffRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) ∞ E (SpatialTangent I M))
    (O : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hO : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ O p.1 p.2))
    (hO' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ (O p.1).symm p.2)) (x : M) (t : ℝ) :
    (admNormalTimeOrientation α hα β γ).pullbackDiffeomorph
        (worldHistoryDiffeomorph O hO hO') (x, t) =
      admNormalTimeOrientation (pullbackTimePreservingLapse O hO hO' α)
        (pullbackTimePreservingLapse_pos O hO hO' hα) (pullbackTimePreservingShift O hO hO' β)
        (pullbackTimePreservingSpatialMetric O hO γ) (x, t) := by
  let e := fun p : M × ℝ ↦ tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p
  apply (e (x, t)).injective
  set N := (admNormalTimeOrientation α hα β γ).pullbackDiffeomorph
    (worldHistoryDiffeomorph O hO hO') (x, t)
  have h1 := congrArg (e (O t x, t)) (mfderiv_pullbackDiffeomorph_timeOrientation
    (admNormalTimeOrientation α hα β γ) (worldHistoryDiffeomorph O hO hO') (x, t))
  rw [worldHistoryDiffeomorph_mfderiv_apply, worldHistoryDiffeomorph_apply,
    admNormalTimeOrientation_apply, Prod.mk.injEq] at h1
  rw [admNormalTimeOrientation_apply]; refine Prod.ext ?_ h1.2
  let βx := (spatialTangentEquiv (O t x, t)).symm (β (O t x, t))
  have h11 : mfderiv I I (O t) x (e (x, t) N).1 =
      -(βx + eulerianField I (fun u ↦ (O u).toEquiv) t (O t x)) := by
    have hτ : NormedSpace.fromTangentSpace t (e (x, t) N).2 = 1 := by rw [h1.2]; simp
    have h1a := h1.1; rw [hτ, one_smul] at h1a
    exact (eq_sub_iff_add_eq.mpr h1a).trans (by dsimp [βx]; abel)
  have hinv := (O t).mfderiv_symm_apply_mfderiv_apply (by simp) x (e (x, t) N).1
  rw [h11, map_neg] at hinv; rw [pullbackTimePreservingShift_apply]
  exact hinv.symm.trans (congrArg Neg.neg
    (ContinuousLinearEquiv.symm_apply_apply (spatialTangentEquiv (x, t)) _).symm)

/-- Gauge covariance of `admNormalTimeOrientation` under time-preserving diffeomorphisms. -/
theorem admNormalTimeOrientation_pullback_timePreserving
    (α : C^∞⟮I.prod 𝓘(ℝ, ℝ), M × ℝ; ℝ⟯) {hα : ∀ p, 0 < α p}
    (β : Cₛ^∞⟮I.prod 𝓘(ℝ, ℝ); E, SpatialTangent I M⟯)
    (γ : ContMDiffRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) ∞ E (SpatialTangent I M))
    (O : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hO : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ O p.1 p.2))
    (hO' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ (O p.1).symm p.2)) :
    (admNormalTimeOrientation α hα β γ).pullbackDiffeomorph (worldHistoryDiffeomorph O hO hO') =
      (admMetric_pullback_timePreserving α (hα := hα) β γ O hO hO').symm ▸
        admNormalTimeOrientation (pullbackTimePreservingLapse O hO hO' α)
          (pullbackTimePreservingLapse_pos O hO hO' hα) (pullbackTimePreservingShift O hO hO' β)
          (pullbackTimePreservingSpatialMetric O hO γ) := by
  have hcast {g₁ g₂ : ContMDiffNondegenerateMetric (I := I.prod 𝓘(ℝ, ℝ)) (M := M × ℝ)}
      (hg : g₁ = g₂) (T : TimeOrientation g₁) (p : M × ℝ) : (hg ▸ T).timeField p = T.timeField p :=
    by subst hg; rfl
  ext ⟨x, t⟩; exact (admNormalTimeOrientation_pullback_timePreserving_apply α (hα := hα) β γ O hO
    hO' x t).trans (hcast (admMetric_pullback_timePreserving α (hα := hα) β γ O hO hO').symm _
      (x, t)).symm

end WorldHistory

section NumberDensityCurrent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Lift a time-dependent spatial `d`-form `Ω : ℝ → RoughForm I M ℝ d` to `M × ℝ`. -/
def spatialLiftRoughForm {d : ℕ} (Ω : ℝ → RoughForm I M ℝ d) :
    RoughForm (I.prod 𝓘(ℝ, ℝ)) (M × ℝ) ℝ d :=
  fun p ↦ (Ω p.2 p.1).compContinuousLinearMap
    ((ContinuousLinearMap.fst ℝ (TangentSpace I p.1) (TangentSpace 𝓘(ℝ, ℝ) p.2)).comp
      (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p).toContinuousLinearMap)

@[simp] theorem spatialLiftRoughForm_apply {d : ℕ} (Ω : ℝ → RoughForm I M ℝ d)
    (p : M × ℝ) (w : Fin d → TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    spatialLiftRoughForm Ω p w =
      Ω p.2 p.1 (fun i ↦ (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p (w i)).1) := by rfl

/-- The spacetime current vector field `J(y, t) = (J_hor(y, t), J0(y, t))` on `M × ℝ`. -/
def admCurrentField (J_hor : ∀ p : M × ℝ, TangentSpace I p.1) (J0 : M × ℝ → ℝ) :
    ∀ p : M × ℝ, TangentSpace (I.prod 𝓘(ℝ, ℝ)) p :=
  fun p ↦ (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p).symm
    (J_hor p, (NormedSpace.fromTangentSpace p.2).symm (J0 p))

theorem admCurrentField_apply (J_hor : ∀ p : M × ℝ, TangentSpace I p.1) (J0 : M × ℝ → ℝ)
    (p : M × ℝ) : tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p (admCurrentField J_hor J0 p) =
      (J_hor p, (NormedSpace.fromTangentSpace p.2).symm (J0 p)) :=
  (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p).apply_symm_apply _

private def pointSpatialField (y : M) (W : TangentSpace I y) (p : M × ℝ) : TangentSpace I p.1 := by
  classical
  exact if hp : p.1 = y then hp ▸ W else 0

@[simp] private theorem pointSpatialField_self (y : M) (W : TangentSpace I y) (t : ℝ) :
    pointSpatialField y W (y, t) = W := by
  classical
  simp [pointSpatialField]

variable [IsManifold I ∞ M]

/-- The coordinate `1`-form `dt` on `M × ℝ`. -/
def dtSmoothForm : SmoothForm (I.prod 𝓘(ℝ, ℝ)) (M × ℝ) ℝ 1 :=
  SmoothForm.mpullback Prod.snd contMDiff_snd SmoothForm.realLineCoordForm

/-- The underlying rough `1`-form `dt` on `M × ℝ`. -/
def dtRoughForm : RoughForm (I.prod 𝓘(ℝ, ℝ)) (M × ℝ) ℝ 1 := (dtSmoothForm (I := I) (M := M)).1

@[simp] theorem dtRoughForm_apply (p : M × ℝ) (w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    (dtRoughForm (I := I) (M := M)) p ![w] =
      NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).2 :=
  by rw [dtRoughForm, dtSmoothForm, SmoothForm.mpullback_snd_apply,
    SmoothForm.realLineCoordForm_apply]; rfl

/-- The spacetime `(d + 1)`-form `ε = dt ∧ Ω_t` on `M × ℝ`. -/
def admSpacetimeVolumeForm {d : ℕ} (Ω : ℝ → RoughForm I M ℝ d) :
    RoughForm (I.prod 𝓘(ℝ, ℝ)) (M × ℝ) ℝ (d + 1) := fun p ↦
  let w := (dtRoughForm (I := I) (M := M)).wedge (spatialLiftRoughForm Ω) p
  { toAlternatingMap := w.toAlternatingMap.domDomCongr (finCongr (Nat.add_comm 1 d))
    cont := w.cont.comp (continuous_pi fun _ ↦ continuous_apply _) }

private theorem dtRoughForm_interior_admCurrentField
    (J_hor : ∀ p : M × ℝ, TangentSpace I p.1) (J0 : M × ℝ → ℝ) :
    (dtRoughForm (I := I) (M := M)).interior (admCurrentField J_hor J0) =
      RoughForm.ofFunction (I.prod 𝓘(ℝ, ℝ)) J0 := by
  ext p v; rw [RoughForm.interior_apply, (by ext i; fin_cases i; rfl :
    Matrix.vecCons (admCurrentField J_hor J0 p) v = ![admCurrentField J_hor J0 p]),
    RoughForm.ofFunction_apply, dtRoughForm_apply, admCurrentField_apply]; simp

private theorem admSpacetimeVolumeForm_interior_apply_zero (Ω : ℝ → RoughForm I M ℝ 0)
    (J_hor : ∀ p : M × ℝ, TangentSpace I p.1) (J0 : M × ℝ → ℝ)
    (p : M × ℝ) (w : Fin 0 → TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    (admSpacetimeVolumeForm Ω).interior (admCurrentField J_hor J0) p w = J0 p * Ω p.2 p.1 ![] := by
  have hlift : spatialLiftRoughForm Ω =
      RoughForm.ofFunction (I.prod 𝓘(ℝ, ℝ)) (fun q : M × ℝ ↦ Ω q.2 q.1 ![]) := by
    ext q u; simp only [spatialLiftRoughForm_apply, RoughForm.ofFunction_apply]; congr 1; ext i
    fin_cases i
  rw [RoughForm.interior_apply]
  change ((dtRoughForm (I := I) (M := M)).wedge (spatialLiftRoughForm Ω) p)
    (Matrix.vecCons (admCurrentField J_hor J0 p) w ∘ finCongr (Nat.add_comm 1 0)) = _
  rw [(by ext i; fin_cases i; rfl : Matrix.vecCons (admCurrentField J_hor J0 p) w ∘
    finCongr (Nat.add_comm 1 0) = ![admCurrentField J_hor J0 p]), hlift, RoughForm.wedge_ofFunction]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [dtRoughForm_apply, admCurrentField_apply]; simp [mul_comm]

private theorem admSpacetimeVolumeForm_interior_apply_succ {l : ℕ}
    (Ω : ℝ → RoughForm I M ℝ (l + 1)) (J_hor : ∀ p : M × ℝ, TangentSpace I p.1) (J0 : M × ℝ → ℝ)
    (p : M × ℝ) (w : Fin (l + 1) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    (admSpacetimeVolumeForm Ω).interior (admCurrentField J_hor J0) p w =
      J0 p * Ω p.2 p.1 (fun i ↦ (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p (w i)).1) -
        ((dtRoughForm (I := I) (M := M)).wedge
          ((spatialLiftRoughForm Ω).interior (admCurrentField J_hor J0))) p
          (w ∘ Fin.cast (show 1 + l = l + 1 by omega)) := by
  let w' : Fin (1 + l) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) p :=
    w ∘ Fin.cast (show 1 + l = l + 1 by omega)
  have hcast : Matrix.vecCons (admCurrentField J_hor J0 p) w ∘ finCongr (Nat.add_comm 1 (l + 1)) =
      Matrix.vecCons (admCurrentField J_hor J0 p) w' := by
    ext i; cases i using Fin.cases with | zero => rfl | succ j => simp [w', Matrix.cons_val_succ]
  rw [RoughForm.interior_apply]
  change ((dtRoughForm (I := I) (M := M)).wedge (spatialLiftRoughForm Ω) p)
    (Matrix.vecCons (admCurrentField J_hor J0 p) w ∘ finCongr (Nat.add_comm 1 (l + 1))) = _
  rw [hcast, ← RoughForm.interior_apply (k := 1 + l) (admCurrentField J_hor J0)
    ((dtRoughForm (I := I) (M := M)).wedge (spatialLiftRoughForm Ω)) p w',
    RoughForm.interior_wedge_apply (k := 0) (l := l), dtRoughForm_interior_admCurrentField,
    RoughForm.ofFunction_wedge_apply]
  simp only [zero_add, pow_one, neg_smul, one_smul, ← sub_eq_add_neg, w', Function.comp_apply,
    Fin.cast_cast, Fin.cast_eq_self, spatialLiftRoughForm_apply]

private theorem mpullback_worldHistory_interior_horiz {d : ℕ} (h : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ h p.1 p.2))
    (hh' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ (h p.1).symm p.2))
    (Ω : ℝ → RoughForm I M ℝ d) (J_hor : ∀ p : M × ℝ, TangentSpace I p.1) (J0 : M × ℝ → ℝ)
    (x : M) (t : ℝ) (v : Fin d → TangentSpace I x) :
    mpullback (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (worldHistoryDiffeomorph h hh hh')
        ((admSpacetimeVolumeForm Ω).interior (admCurrentField J_hor J0)) (x, t)
        (fun i ↦ (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (x, t)).symm (v i, 0)) =
      mpullback I I (h t) (fun y ↦ J0 (y, t) • Ω t y) x v := by
  let e := fun p : M × ℝ ↦ tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p
  rw [mpullback_apply, (funext fun i ↦
    worldHistoryDiffeomorph_pushforward_horiz h hh hh' x t (v i) :
      (fun i ↦ mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (worldHistoryDiffeomorph h hh hh') (x, t)
        ((e (x, t)).symm (v i, 0))) = fun i ↦ (e (h t x, t)).symm (mfderiv I I (h t) x (v i), 0)),
    worldHistoryDiffeomorph_apply]
  cases d with
  | zero =>
    rw [admSpacetimeVolumeForm_interior_apply_zero, mpullback_apply]
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]; congr 2; ext i; fin_cases i
  | succ l =>
    rw [admSpacetimeVolumeForm_interior_apply_succ, mpullback_apply]
    let u := fun i : Fin (l + 1) ↦ (e (h t x, t)).symm (mfderiv I I (h t) x (v i), 0)
    have hwedge0 : ((dtRoughForm (I := I) (M := M)).wedge
          ((spatialLiftRoughForm Ω).interior (admCurrentField J_hor J0))) (h t x, t)
          (u ∘ Fin.cast (show 1 + l = l + 1 by omega)) = 0 := by
      rw [RoughForm.wedge_apply]
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ ↦ smul_eq_zero_of_right _ ?_)
      rw [(by ext i; fin_cases i; rfl :
          (fun i : Fin 1 ↦ (u ∘ Fin.cast (show 1 + l = l + 1 by omega)) (σ (Fin.castAdd l i))) =
            ![u ((σ (Fin.castAdd l 0)).cast (show 1 + l = l + 1 by omega))]),
        dtRoughForm_apply]; simp [u, e]
    rw [hwedge0, sub_zero]; simp [e]

private theorem mpullback_worldHistory_interior_eulerian {d : ℕ} (h : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ h p.1 p.2))
    (hh' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ (h p.1).symm p.2))
    (Ω : ℝ → RoughForm I M ℝ d) (J0 : M × ℝ → ℝ)
    (x : M) (t : ℝ) (w : Fin d → TangentSpace (I.prod 𝓘(ℝ, ℝ)) (x, t)) :
    mpullback (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (worldHistoryDiffeomorph h hh hh')
        ((admSpacetimeVolumeForm Ω).interior
          (admCurrentField (fun q ↦ J0 q • eulerianField I (fun u ↦ (h u).toEquiv) q.2 q.1) J0))
        (x, t) w =
      mpullback I I (h t) (fun y ↦ J0 (y, t) • Ω t y) x
        (fun i ↦ (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (x, t) (w i)).1) := by
  let e := fun p : M × ℝ ↦ tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p
  let X := fun q : M × ℝ ↦ eulerianField I (fun u ↦ (h u).toEquiv) q.2 q.1
  cases d with
  | zero =>
    rw [mpullback_apply, worldHistoryDiffeomorph_apply,
      admSpacetimeVolumeForm_interior_apply_zero, mpullback_apply]
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]; congr 2; ext i; fin_cases i
  | succ l =>
    let V₀ := (e (h t x, t)).symm (X (h t x, t), (NormedSpace.fromTangentSpace t).symm 1)
    let Vfield : ∀ q : M × ℝ, TangentSpace (I.prod 𝓘(ℝ, ℝ)) q := admCurrentField X (fun _ ↦ 1)
    have hVfield : Vfield (h t x, t) = V₀ := (e (h t x, t)).injective <| by
      rw [admCurrentField_apply, ContinuousLinearEquiv.apply_symm_apply]
    have hcur : ((admSpacetimeVolumeForm Ω).interior (admCurrentField (fun q ↦ J0 q • X q) J0))
        (h t x, t) = J0 (h t x, t) • ((admSpacetimeVolumeForm Ω).interior Vfield) (h t x, t) := by
      ext u; rw [RoughForm.interior_apply, ContinuousAlternatingMap.smul_apply,
        RoughForm.interior_apply, hVfield]
      have hJ : admCurrentField (fun q ↦ J0 q • X q) J0 (h t x, t) = J0 (h t x, t) • V₀ :=
        (e (h t x, t)).injective <| by
          rw [admCurrentField_apply, map_smul, ContinuousLinearEquiv.apply_symm_apply]
          ext <;> simp [← map_smul]
      rw [hJ]; exact (admSpacetimeVolumeForm Ω (h t x, t)).toAlternatingMap.map_vecCons_smul u _ _
    let u_horiz : Fin (l + 1) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) (h t x, t) :=
      fun i ↦ (e (h t x, t)).symm (mfderiv I I (h t) x (e (x, t) (w i)).1, 0)
    let τ : Fin (l + 1) → ℝ := fun i ↦ NormedSpace.fromTangentSpace t (e (x, t) (w i)).2
    have hu_eq : (fun i ↦ mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
        (worldHistoryDiffeomorph h hh hh') (x, t) (w i)) = fun i ↦ u_horiz i + τ i • V₀ := by
      funext i; apply (e (h t x, t)).injective
      rw [worldHistoryDiffeomorph_mfderiv_apply, map_add, map_smul,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
      refine Prod.ext rfl ?_; simp only [Prod.snd_add, zero_add]
      change _ = (τ i • (NormedSpace.fromTangentSpace t).symm 1 : TangentSpace 𝓘(ℝ, ℝ) t)
      rw [← map_smul, smul_eq_mul, mul_one, ContinuousLinearEquiv.symm_apply_apply]
    rw [mpullback_apply, hu_eq, worldHistoryDiffeomorph_apply, hcur,
      ContinuousAlternatingMap.smul_apply, RoughForm.interior_apply, hVfield]
    change J0 (h t x, t) • (admSpacetimeVolumeForm Ω (h t x, t))
      (Matrix.vecCons V₀ (fun i ↦ u_horiz i + τ i • V₀)) = _
    have hsum : (admSpacetimeVolumeForm Ω (h t x, t))
        (Matrix.vecCons V₀ (fun i ↦ u_horiz i + τ i • V₀)) =
        (admSpacetimeVolumeForm Ω (h t x, t)) (Matrix.vecCons V₀ u_horiz) := by
      let α₀ := ((admSpacetimeVolumeForm Ω).interior Vfield) (h t x, t)
      have hα₀ : α₀.toAlternatingMap.toMultilinearMap (u_horiz + fun i ↦ τ i • V₀) =
          (admSpacetimeVolumeForm Ω (h t x, t))
            (Matrix.vecCons V₀ (fun i ↦ u_horiz i + τ i • V₀)) := by
        simp [α₀, RoughForm.interior_apply, hVfield]; rfl
      have hfin : α₀.toAlternatingMap.toMultilinearMap
            ((Finset.univ : Finset (Fin (l + 1))).piecewise u_horiz (fun i ↦ τ i • V₀)) =
          (admSpacetimeVolumeForm Ω (h t x, t)) (Matrix.vecCons V₀ u_horiz) := by
        simp [α₀, RoughForm.interior_apply, hVfield]
      rw [← hα₀, α₀.toAlternatingMap.toMultilinearMap.map_add_univ u_horiz (fun i ↦ τ i • V₀),
        ← hfin]
      refine Finset.sum_eq_single Finset.univ (fun s _ hs ↦ ?_) (by simp)
      obtain ⟨k, hk⟩ : ∃ k, k ∉ s := by
        by_contra hnot; push Not at hnot; exact hs (Finset.eq_univ_iff_forall.mpr hnot)
      let g := s.piecewise u_horiz (fun i ↦ τ i • V₀)
      have hg_eq : g = Function.update g k (τ k • V₀) := by
        ext i; by_cases hik : i = k
        · subst hik; simp [g, hk]
        · simp [Function.update_of_ne hik]
      have hvec_upd : Matrix.vecCons V₀ (Function.update g k (τ k • V₀)) =
          Function.update (Matrix.vecCons V₀ g) k.succ (τ k • V₀) := by
        ext i; cases i using Fin.cases with
        | zero => simp [Function.update_of_ne (Fin.succ_ne_zero k).symm]
        | succ j => simp [Function.update_apply]
      change α₀.toAlternatingMap.toMultilinearMap g = 0
      rw [(by simp [α₀, RoughForm.interior_apply, hVfield] : α₀.toAlternatingMap.toMultilinearMap g
            = (admSpacetimeVolumeForm Ω (h t x, t)) (Matrix.vecCons V₀ g)), hg_eq, hvec_upd,
        (admSpacetimeVolumeForm Ω (h t x, t)).map_update_smul,
        (admSpacetimeVolumeForm Ω (h t x, t)).map_eq_zero_of_eq _ (by
          rw [Function.update_of_ne (Fin.succ_ne_zero k).symm, Function.update_self,
            Matrix.cons_val_zero]) (Fin.succ_ne_zero k).symm, smul_zero]
    rw [hsum]; have h1 := mpullback_worldHistory_interior_horiz h hh hh' Ω X (fun _ ↦ 1) x t
      (fun i ↦ (e (x, t) (w i)).1)
    rw [mpullback_apply, (funext fun i ↦ worldHistoryDiffeomorph_pushforward_horiz h hh hh' x t _ :
        (fun i ↦ mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (worldHistoryDiffeomorph h hh hh')
          (x, t) ((e (x, t)).symm ((e (x, t) (w i)).1, 0))) = u_horiz),
      worldHistoryDiffeomorph_apply, RoughForm.interior_apply,
      show admCurrentField X (fun _ ↦ 1) (h t x, t) = V₀ from hVfield] at h1
    change J0 (h t x, t) • (admSpacetimeVolumeForm Ω (h t x, t)) (Matrix.vecCons V₀ u_horiz) = _
    rw [show (admSpacetimeVolumeForm Ω (h t x, t)) (Matrix.vecCons V₀ u_horiz) =
      mpullback I I (h t) (fun y ↦ Ω t y) x (fun i ↦ (e (x, t) (w i)).1) by
      simpa only [one_smul] using h1, mpullback_apply, mpullback_apply]; rfl

private theorem mpullback_worldHistory_interior_pureHoriz_dt {l : ℕ} (h : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ h p.1 p.2))
    (hh' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ (h p.1).symm p.2))
    (Ω : ℝ → RoughForm I M ℝ (l + 1)) (x : M) (t : ℝ) (W : TangentSpace I (h t x))
    (v : Fin l → TangentSpace I x) :
    mpullback (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (worldHistoryDiffeomorph h hh hh')
        ((admSpacetimeVolumeForm Ω).interior
          (admCurrentField (pointSpatialField (h t x) W) (fun _ ↦ 0))) (x, t)
        (Matrix.vecCons ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (x, t)).symm
            (0, (NormedSpace.fromTangentSpace t).symm 1))
          (fun j ↦ (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (x, t)).symm (v j, 0))) =
      -Ω t (h t x) (Matrix.vecCons W (fun j ↦ mfderiv I I (h t) x (v j))) := by
  let e := fun p : M × ℝ ↦ tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p
  let u₀ := (e (h t x, t)).symm
    (eulerianField I (fun u ↦ (h u).toEquiv) t (h t x), (NormedSpace.fromTangentSpace t).symm 1)
  let u' : Fin l → TangentSpace (I.prod 𝓘(ℝ, ℝ)) (h t x, t) :=
    fun j ↦ (e (h t x, t)).symm (mfderiv I I (h t) x (v j), 0)
  rw [mpullback_apply, (funext fun i ↦ by
      obtain rfl | ⟨k, rfl⟩ := Fin.eq_zero_or_eq_succ i
      · exact worldHistoryDiffeomorph_pushforward_dt h hh hh' x t
      · exact worldHistoryDiffeomorph_pushforward_horiz h hh hh' x t (v k) :
      (fun i ↦ mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (worldHistoryDiffeomorph h hh hh')
        (x, t) (Matrix.vecCons ((e (x, t)).symm (0, (NormedSpace.fromTangentSpace t).symm 1))
          (fun j ↦ (e (x, t)).symm (v j, 0)) i)) = Matrix.vecCons u₀ u'),
    worldHistoryDiffeomorph_apply, admSpacetimeVolumeForm_interior_apply_succ]
  simp only [zero_mul, zero_sub, neg_inj]
  have h1 : (dtRoughForm (I := I) (M := M) (h t x, t)) ![u₀] = 1 := by
    rw [dtRoughForm_apply, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  have h0 (j : Fin l) : (dtRoughForm (I := I) (M := M) (h t x, t)) ![u' j] = 0 := by
    rw [dtRoughForm_apply, ContinuousLinearEquiv.apply_symm_apply, map_zero]
  rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply',
    (rfl : Matrix.vecCons u₀ u' ∘ Fin.cast (show 1 + l = l + 1 by omega) =
      Matrix.vecCons u₀ u' ∘ Fin.cast (Nat.add_comm 1 l)),
    ContinuousAlternatingMap.pairedWedge_apply_vecCons_of_forall (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (dtRoughForm (I := I) (M := M) (h t x, t))
      (((spatialLiftRoughForm Ω).interior
        (admCurrentField (pointSpatialField (h t x) W) (fun _ ↦ 0))) (h t x, t)) u₀ u' h0,
    h1, ContinuousLinearMap.mul_apply', one_mul, RoughForm.interior_apply,
    spatialLiftRoughForm_apply]
  congr 1; ext i; obtain rfl | ⟨k, rfl⟩ := Fin.eq_zero_or_eq_succ i
  · rw [Matrix.cons_val_zero, admCurrentField_apply]; simp
  · simp [u', e]

/-- **Pullback number-density current characterization**: on `M × ℝ` with `dim M = d`, for a
nonvanishing spatial `d`-form family `Ω_t`, reference `d`-form `n₀`, `ε = dt ∧ Ω_t`,
`Ψ(x, t) = (h t x, t)`, and `J = (J_hor, J0)`, we have `Ψ^* (ι_J ε) = π^* n₀` iff
`(h_t^* (J0(·, t) • Ω_t))_x = n₀_x` and `J_hor(y, t) = J0(y, t) • eulerianField I h t y`. -/
theorem numberDensityCurrent_adm_iff [FiniteDimensional ℝ E]
    {d : ℕ} (hd : Module.finrank ℝ E = d) (h : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ h p.1 p.2))
    (hh' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ (h p.1).symm p.2))
    (Ω : ℝ → SmoothForm I M ℝ d) (hΩ : ∀ t y, (Ω t).1 y ≠ 0) (n₀ : SmoothForm I M ℝ d)
    (J_hor : ∀ p : M × ℝ, TangentSpace I p.1) (J0 : M × ℝ → ℝ) :
    mpullback (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (worldHistoryDiffeomorph h hh hh')
        ((admSpacetimeVolumeForm (fun t ↦ (Ω t).1)).interior (admCurrentField J_hor J0)) =
      mpullback (I.prod 𝓘(ℝ, ℝ)) I Prod.fst n₀.1 ↔
    (∀ t x, mpullback I I (h t) (fun y ↦ J0 (y, t) • (Ω t).1 y) x = n₀.1 x) ∧
      (∀ t y, J_hor (y, t) = J0 (y, t) • eulerianField I (fun u ↦ (h u).toEquiv) t y) := by
  let e := fun p : M × ℝ ↦ tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p
  let Ωr : ℝ → RoughForm I M ℝ d := fun t ↦ (Ω t).1
  let X : ℝ → (y : M) → TangentSpace I y := fun t y ↦ eulerianField I (fun u ↦ (h u).toEquiv) t y
  have hfst_pull (x : M) (t : ℝ) (w : Fin d → TangentSpace (I.prod 𝓘(ℝ, ℝ)) (x, t)) :
      mpullback (I.prod 𝓘(ℝ, ℝ)) I Prod.fst n₀.1 (x, t) w =
        n₀.1 x (fun i ↦ (e (x, t) (w i)).1) := by
    rw [mpullback_apply]; congr 1; funext i; rw [mfderiv_fst, tangentSpaceProdEquiv_apply]; rfl
  constructor
  · intro heq
    have hpull (t : ℝ) (x : M) : mpullback I I (h t) (fun y ↦ J0 (y, t) • Ωr t y) x = n₀.1 x := by
      ext v
      have h1 := congrArg (fun η : RoughForm (I.prod 𝓘(ℝ, ℝ)) (M × ℝ) ℝ d ↦
        η (x, t) (fun i ↦ (e (x, t)).symm (v i, 0))) heq
      rw [mpullback_worldHistory_interior_horiz h hh hh' Ωr J_hor J0 x t v, hfst_pull] at h1
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using h1
    refine ⟨hpull, fun t y ↦ ?_⟩
    cases d with
    | zero =>
      have : Subsingleton (TangentSpace I y) :=
        Module.finrank_zero_iff.mp (show Module.finrank ℝ (TangentSpace I y) = 0 from hd)
      exact Subsingleton.elim _ _
    | succ l =>
      obtain ⟨x, rfl⟩ := (h t).surjective y
      let W : TangentSpace I (h t x) := J_hor (h t x, t) - J0 (h t x, t) • X t (h t x)
      refine sub_eq_zero.mp (by_contra fun hW_ne ↦ ?_)
      have hcurry : ((Ω t).1 (h t x)).toAlternatingMap.curryLeft W = 0 := by
        ext u; let v : Fin l → TangentSpace I x := fun j ↦ mfderiv I I (h t).symm (h t x) (u j)
        have hu : (fun j ↦ mfderiv I I (h t) x (v j)) = u :=
          funext fun j ↦ (h t).mfderiv_apply_mfderiv_symm_apply (by simp) x (u j)
        let Ψ := worldHistoryDiffeomorph h hh hh'
        let w : Fin (l + 1) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) (x, t) := Matrix.vecCons
          ((e (x, t)).symm (0, (NormedSpace.fromTangentSpace t).symm 1))
          (fun j ↦ (e (x, t)).symm (v j, 0))
        let J₁ := admCurrentField (fun q ↦ J0 q • X q.2 q.1) J0
        let J₂ := admCurrentField (pointSpatialField (h t x) W) (fun _ ↦ 0)
        have hinter_at : ((admSpacetimeVolumeForm Ωr).interior (admCurrentField J_hor J0))
              (Ψ (x, t)) = ((admSpacetimeVolumeForm Ωr).interior J₁) (Ψ (x, t)) +
              ((admSpacetimeVolumeForm Ωr).interior J₂) (Ψ (x, t)) := by
          ext u; rw [ContinuousAlternatingMap.add_apply, RoughForm.interior_apply,
            RoughForm.interior_apply, RoughForm.interior_apply, worldHistoryDiffeomorph_apply]
          have hpt : admCurrentField J_hor J0 (h t x, t) = J₁ (h t x, t) + J₂ (h t x, t) :=
            (e (h t x, t)).injective <| by
              rw [map_add, admCurrentField_apply, admCurrentField_apply, admCurrentField_apply]
              refine Prod.ext ?_ (by simp only [Prod.snd_add, map_zero, add_zero])
              change J_hor (h t x, t) =
                J0 (h t x, t) • X t (h t x) + pointSpatialField (h t x) W (h t x, t)
              rw [pointSpatialField_self]; exact (add_sub_cancel _ _).symm
          rw [hpt]
          exact (admSpacetimeVolumeForm Ωr (h t x, t)).toAlternatingMap.map_vecCons_add u _ _
        have h1 := congrArg (fun η : RoughForm _ _ ℝ (l + 1) ↦ η (x, t) w) heq
        rw [mpullback_apply, hinter_at, ContinuousAlternatingMap.add_apply, ← mpullback_apply,
          ← mpullback_apply, mpullback_worldHistory_interior_eulerian h hh hh' Ωr J0 x t w,
          hfst_pull, hpull t x, (n₀.1 x).map_coord_zero 0 (by simp [w, e]), zero_add,
          mpullback_worldHistory_interior_pureHoriz_dt h hh hh' Ωr x t W v, hu, neg_eq_zero] at h1
        exact h1
      exact hΩ t (h t x) <| ContinuousAlternatingMap.toAlternatingMap_injective <|
        AlternatingMap.eq_zero_of_curryLeft_eq_zero (hd : Module.finrank ℝ _ = _)
          ((Ω t).1 (h t x)).toAlternatingMap hW_ne hcurry
  · rintro ⟨hpull, hJ⟩
    have hJ_eq : admCurrentField J_hor J0 = admCurrentField (fun q ↦ J0 q • X q.2 q.1) J0 := by
      ext ⟨y, t⟩; apply (e (y, t)).injective
      rw [admCurrentField_apply, admCurrentField_apply]; exact Prod.ext (hJ t y) rfl
    rw [hJ_eq]; ext ⟨x, t⟩ w
    rw [mpullback_worldHistory_interior_eulerian h hh hh' Ωr J0 x t w, hpull t x, hfst_pull]

end NumberDensityCurrent

end Lorentzian
