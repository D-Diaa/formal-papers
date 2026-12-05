/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetTrace
public import PaperLib.NumericalAnalysis.WeakGalerkin.Mesh
public import PaperLib.NumericalAnalysis.WeakGalerkin.TransportCalculus

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Cell-to-Face Sobolev Traces, Velocity Face Traces, and Polytopal Gauss--Green

Constructs the cell-to-face $H^1(K) \to L^2(e)$ trace operator and single-valued transport
velocity face trace on $d$-dimensional Weak Galerkin polytopal partitions (`PolytopalPartition`),
establishes continuous boundary consistency, internal sub-facet trace continuity across shared
sub-cell interfaces, interior mesh-face trace continuity across adjacent elements, normal
velocity oscillation bounds under Wang--Ye shape regularity, cellwise polytopal Sobolev
Gauss--Green integration by parts for $\mathrm{div}(\beta u)$, and the uniform scaled trace
inequality $\|v\|_{L^2(e)}^2 \le C_{\mathrm{tr}}(h_K^{-1}\|v\|_{L^2(K)}^2 +
h_K\|\nabla v\|_{L^2(K)}^2)$.

## Main declarations

* `WeakGalerkin.cellFaceTrace`, `WeakGalerkin.cellFaceTrace_def`,
  `WeakGalerkin.cellFaceTrace_add`, `WeakGalerkin.cellFaceTrace_smul`,
  `WeakGalerkin.cellFaceTrace_zero`, `WeakGalerkin.cellFaceTrace_ae_eq_subFacetTrace`,
  `WeakGalerkin.cellFaceTrace_ae_eq_of_continuousOn`
* `WeakGalerkin.internalSubFacet_facetTrace_ae_eq`,
  `WeakGalerkin.cellFaceTrace_eq_of_isInteriorFace`
* `WeakGalerkin.faceVecTrace`, `WeakGalerkin.norm_faceVecTrace_le`,
  `WeakGalerkin.faceVecTrace_ae_eq_subPoly`,
  `WeakGalerkin.abs_inner_faceVecTrace_sub_le_on_subFacet`,
  `WeakGalerkin.exists_faceVelNormal_const_bound`
* `WeakGalerkin.setIntegral_cell_fluxWeakDiv_mul`,
  `WeakGalerkin.exists_cellFaceTrace_scaled_bound`

## Formalization notes

None.
-/

public section
noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Module Set TauCeti TestFunction
  TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace WeakGalerkin
/-! ### 1. Cell-to-Face Sobolev Trace Operator -/

section CellFaceTrace

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma nontrivialEuclid (T : PolytopalPartition d Ω) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  have : NeZero d := ⟨T.dim_pos.ne'⟩; inferInstance

private def extSubFacetsOnFace (T : PolytopalPartition d Ω) (K : T.Cell) (e : T.Face) :
    Finset (Σ j : T.SubCell K, T.SubFacetIdx K j) := by
  classical
  exact Finset.univ.filter fun p ↦
    p ∉ T.internalSubFacets K ∧ T.subNormal K p.1 p.2 = T.outNormal K e

private lemma mem_extSubFacetsOnFace_iff {T : PolytopalPartition d Ω} {K : T.Cell} {e : T.Face}
    {p : Σ j : T.SubCell K, T.SubFacetIdx K j} :
    p ∈ extSubFacetsOnFace T K e ↔
      p ∉ T.internalSubFacets K ∧ T.subNormal K p.1 p.2 = T.outNormal K e := by
  classical
  simp [extSubFacetsOnFace]

private lemma measurableSet_face_inter_subFacet (T : PolytopalPartition d Ω) (K : T.Cell)
    (e : T.Face) (p : Σ j : T.SubCell K, T.SubFacetIdx K j) :
    MeasurableSet (T.face e ∩ T.subFacet K p.1 p.2) :=
  (T.measurableSet_face e).inter
    (TauCeti.measurableSet_polyhedronFacet (T.subNormal K p.1) (T.subOffset K p.1) p.2)

private lemma ae_mem_extSubFacetsOnFace (T : PolytopalPartition d Ω) (K : T.Cell)
    (e : T.Face) (he : e ∈ T.cellFaces K) :
    ∀ᵐ x ∂(μHE[d - 1].restrict (T.face e)),
      ∃ p ∈ extSubFacetsOnFace T K e, x ∈ T.face e ∩ T.subFacet K p.1 p.2 := by
  rw [ae_restrict_iff' (T.measurableSet_face e)]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1
    (ae_eq_set.1 (T.face_ae_eq_biUnion_externalSubFacet K e he)).1] with x hx hxe
  by_contra hnot; refine hx ⟨hxe, fun hmem ↦ ?_⟩
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hmem; exact hnot ⟨p, mem_extSubFacetsOnFace_iff.2 hp, hxp⟩

private def restrictSubFacetToPieceL (T : PolytopalPartition d Ω) (K : T.Cell) (e : T.Face)
    (p : Σ j : T.SubCell K, T.SubFacetIdx K j) :
    Lp ℝ 2 ((μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
        Measure (EuclideanSpace ℝ (Fin d))).restrict (T.subFacet K p.1 p.2)) →L[ℝ]
      Lp ℝ 2 (μHE[d - 1].restrict (T.face e ∩ T.subFacet K p.1 p.2)) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by
    rw [one_smul]; exact Measure.restrict_mono inter_subset_right (le_of_eq (by simp)))

private lemma norm_restrictSubFacetToPieceL_le (T : PolytopalPartition d Ω) (K : T.Cell)
    (e : T.Face) (p : Σ j : T.SubCell K, T.SubFacetIdx K j)
    (f : Lp ℝ 2 ((μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
        Measure (EuclideanSpace ℝ (Fin d))).restrict (T.subFacet K p.1 p.2))) :
    ‖restrictSubFacetToPieceL T K e p f‖ ≤ ‖f‖ := by
  dsimp only [restrictSubFacetToPieceL]
  exact (ContinuousLinearMap.le_opNorm _ f).trans (mul_le_of_le_one_left (norm_nonneg f) (by
    simpa using Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top
      (μ := μHE[d - 1].restrict (T.face e ∩ T.subFacet K p.1 p.2))
      (ν := (μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
        Measure (EuclideanSpace ℝ (Fin d))).restrict (T.subFacet K p.1 p.2))
      (by rw [one_smul]; exact Measure.restrict_mono inter_subset_right (le_of_eq (by simp)))))

private def subFacetCellTraceL (T : PolytopalPartition d Ω) (K : T.Cell) (e : T.Face)
    (p : Σ j : T.SubCell K, T.SubFacetIdx K j) :
    W1p volume (T.cell K) 2 →L[ℝ] Lp ℝ 2 (μHE[d - 1].restrict (T.face e)) :=
  have := nontrivialEuclid T; let extFace :=
    (extendByZeroLpₗᵢ ℝ μHE[d - 1] (measurableSet_face_inter_subFacet T K e p).nullMeasurableSet
      inter_subset_left).toContinuousLinearMap
  extFace.comp ((restrictSubFacetToPieceL T K e p).comp
    ((W1p.polyhedronFacetTrace (by simp) (T.isBounded_subPoly K p.1) p.2).comp
      (W1p.restrictL (T.subPoly_subset K p.1))))

private lemma subFacetCellTraceL_ae_mem [Nontrivial (EuclideanSpace ℝ (Fin d))]
    (T : PolytopalPartition d Ω) (K : T.Cell) (e : T.Face)
    (p : Σ j : T.SubCell K, T.SubFacetIdx K j) (u : W1p volume (T.cell K) 2) :
    subFacetCellTraceL T K e p u =ᵐ[μHE[d - 1].restrict (T.face e ∩ T.subFacet K p.1 p.2)]
      W1p.polyhedronFacetTrace (by simp) (T.isBounded_subPoly K p.1) p.2
        (W1p.restrictL (T.subPoly_subset K p.1) u) := by
  have h1 := coeFn_extendByZeroLpₗᵢ_restrict ℝ
    (measurableSet_face_inter_subFacet T K e p).nullMeasurableSet
    inter_subset_left (restrictSubFacetToPieceL T K e p
      (W1p.polyhedronFacetTrace (by simp) (T.isBounded_subPoly K p.1) p.2
        (W1p.restrictL (T.subPoly_subset K p.1) u)))
  dsimp only [restrictSubFacetToPieceL] at h1
  exact h1.trans (Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top _ _)

private lemma subFacetCellTraceL_ae_notMem
    (T : PolytopalPartition d Ω) (K : T.Cell) (e : T.Face)
    (p : Σ j : T.SubCell K, T.SubFacetIdx K j) (u : W1p volume (T.cell K) 2) :
    ∀ᵐ x ∂(μHE[d - 1].restrict (T.face e)),
      x ∉ T.face e ∩ T.subFacet K p.1 p.2 → subFacetCellTraceL T K e p u x = 0 :=
  ae_extendByZeroLpₗᵢ_eq_zero_of_notMem ℝ
    (measurableSet_face_inter_subFacet T K e p).nullMeasurableSet inter_subset_left _

/-- Cell-to-face Sobolev trace operator $W^{1,2}(K) \to_L L^2(e, \mathcal{H}^{d-1})$ on a
polytopal partition `T`, obtained by patching the convex sub-polyhedron facet traces over all
external sub-facets of `K` incident to `e` with outward normal `T.outNormal K e`. -/
def cellFaceTrace (T : PolytopalPartition d Ω) (K : T.Cell) (e : T.Face) :
    W1p volume (T.cell K) 2 →L[ℝ] Lp ℝ 2 (μHE[d - 1].restrict (T.face e)) :=
  ∑ p ∈ extSubFacetsOnFace T K e, subFacetCellTraceL T K e p

/-- Unfolded sum characterization of `cellFaceTrace`. -/
theorem cellFaceTrace_def (T : PolytopalPartition d Ω) (K : T.Cell) (e : T.Face)
    (u : W1p volume (T.cell K) 2) :
    cellFaceTrace T K e u =
      (@Finset.filter _ (fun p : Σ j : T.SubCell K, T.SubFacetIdx K j ↦
          p ∉ T.internalSubFacets K ∧ T.subNormal K p.1 p.2 = T.outNormal K e)
        (Classical.decPred _) Finset.univ).sum fun p ↦
        (extendByZeroLpₗᵢ ℝ μHE[d - 1] ((T.measurableSet_face e).inter
            (TauCeti.measurableSet_polyhedronFacet (T.subNormal K p.1)
              (T.subOffset K p.1) p.2)).nullMeasurableSet
          inter_subset_left)
          (Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by
            rw [one_smul]; exact Measure.restrict_mono inter_subset_right (le_of_eq (by simp)))
            (have : NeZero d := ⟨T.dim_pos.ne'⟩;
              W1p.polyhedronFacetTrace (F := EuclideanSpace ℝ (Fin d)) (p := 2) (by simp)
                (T.isBounded_subPoly K p.1) p.2 (W1p.restrictL (T.subPoly_subset K p.1) u))) := by
  dsimp only [cellFaceTrace, extSubFacetsOnFace, subFacetCellTraceL, restrictSubFacetToPieceL]
  rw [sum_apply]; exact Finset.sum_congr (by congr 1) fun _ _ ↦ rfl

@[simp] theorem cellFaceTrace_add (T : PolytopalPartition d Ω) (K : T.Cell) (e : T.Face)
    (u v : W1p volume (T.cell K) 2) :
    cellFaceTrace T K e (u + v) = cellFaceTrace T K e u + cellFaceTrace T K e v :=
  map_add (cellFaceTrace T K e) u v

theorem cellFaceTrace_smul (T : PolytopalPartition d Ω) (K : T.Cell) (e : T.Face)
    (c : ℝ) (u : W1p volume (T.cell K) 2) :
    cellFaceTrace T K e (c • u) = c • cellFaceTrace T K e u :=
  map_smul (cellFaceTrace T K e) c u

@[simp] theorem cellFaceTrace_zero (T : PolytopalPartition d Ω) (K : T.Cell) (e : T.Face) :
    cellFaceTrace T K e 0 = 0 := map_zero (cellFaceTrace T K e)

/-- On each external sub-facet piece `T.face e ∩ T.subFacet K p.1 p.2` with outward normal
`T.outNormal K e`, `cellFaceTrace T K e u` agrees $\mathcal{H}^{d-1}$-a.e. with the
sub-polyhedron facet trace of `u|_{P_{K, p.1}}`. -/
theorem cellFaceTrace_ae_eq_subFacetTrace (T : PolytopalPartition d Ω) (K : T.Cell)
    (e : T.Face) (p : Σ j : T.SubCell K, T.SubFacetIdx K j)
    (hp_ext : p ∉ T.internalSubFacets K) (hp_norm : T.subNormal K p.1 p.2 = T.outNormal K e)
    (u : W1p volume (T.cell K) 2) :
    cellFaceTrace T K e u =ᵐ[μHE[d - 1].restrict (T.face e ∩ T.subFacet K p.1 p.2)]
      (have : NeZero d := ⟨T.dim_pos.ne'⟩;
        W1p.polyhedronFacetTrace (by simp) (T.isBounded_subPoly K p.1) p.2
          (W1p.restrictL (T.subPoly_subset K p.1) u)) := by
  classical
  have := nontrivialEuclid T
  have hp_mem : p ∈ extSubFacetsOnFace T K e := mem_extSubFacetsOnFace_iff.2 ⟨hp_ext, hp_norm⟩
  have hsum : cellFaceTrace T K e u =ᵐ[μHE[d - 1].restrict (T.face e)]
      fun x ↦ ∑ q ∈ extSubFacetsOnFace T K e, subFacetCellTraceL T K e q u x := by
    dsimp only [cellFaceTrace]; rw [sum_apply]
    exact Lp.coeFn_fun_finsetSum (extSubFacetsOnFace T K e) (fun q ↦ subFacetCellTraceL T K e q u)
  have hother : ∀ q : {q // q ∈ extSubFacetsOnFace T K e},
      ∀ᵐ x ∂(μHE[d - 1].restrict (T.face e ∩ T.subFacet K p.1 p.2)),
        q.1 ≠ p → subFacetCellTraceL T K e q.1 u x = 0 := by
    rintro ⟨q, hq⟩; by_cases hqp : q = p
    · exact Eventually.of_forall fun _ hne ↦ absurd hqp hne
    · have hnull : (μHE[d - 1].restrict (T.face e ∩ T.subFacet K p.1 p.2))
          (T.face e ∩ T.subFacet K q.1 q.2) = 0 := by
        rw [Measure.restrict_apply (measurableSet_face_inter_subFacet T K e q)]
        exact measure_mono_null (fun x hx ↦ Set.mem_inter hx.2.2 hx.1.2)
          (T.externalSubFacet_pairwise_null K p q hp_ext
            (mem_extSubFacetsOnFace_iff.1 hq).1 (Ne.symm hqp))
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (inter_subset_left : T.face e ∩ T.subFacet K p.1 p.2 ⊆ T.face e)
        (subFacetCellTraceL_ae_notMem T K e q u),
        measure_eq_zero_iff_ae_notMem.1 hnull] with x hx1 hx2 _; exact hx1 hx2
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (inter_subset_left : T.face e ∩ T.subFacet K p.1 p.2 ⊆ T.face e) hsum,
    subFacetCellTraceL_ae_mem T K e p u, ae_all_iff.2 hother] with x hx_sum hx_p hx_rest
  rw [hx_sum, ← Finset.sum_coe_sort (extSubFacetsOnFace T K e)
    (fun q ↦ subFacetCellTraceL T K e q u x), Finset.sum_eq_single ⟨p, hp_mem⟩]
  · exact hx_p
  · intro q _ hne; exact hx_rest q fun hqp ↦ hne (Subtype.ext hqp)
  · intro hnot
    exact absurd (Finset.mem_univ (⟨p, hp_mem⟩ : {q // q ∈ extSubFacetsOnFace T K e})) hnot

/-- Classical boundary consistency: if `g` is continuous on `closure (T.cell K)` and agrees a.e.
on `T.cell K` with `W1p.value u`, then `cellFaceTrace T K e u` agrees $\mathcal{H}^{d-1}$-a.e.
on `T.face e` with `g`. -/
theorem cellFaceTrace_ae_eq_of_continuousOn (T : PolytopalPartition d Ω) (K : T.Cell)
    (e : T.Face) (he : e ∈ T.cellFaces K) {u : W1p volume (T.cell K) 2}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContinuousOn g (closure (T.cell K : Set (EuclideanSpace ℝ (Fin d)))))
    (hu : W1p.value u =ᵐ[volume.restrict (T.cell K : Set (EuclideanSpace ℝ (Fin d)))] g) :
    cellFaceTrace T K e u =ᵐ[μHE[d - 1].restrict (T.face e)] g := by
  have := nontrivialEuclid T; have hpiece : ∀ p : {p // p ∈ extSubFacetsOnFace T K e},
      ∀ᵐ x ∂(μHE[d - 1].restrict (T.face e)),
        x ∈ T.face e ∩ T.subFacet K p.1.1 p.1.2 → cellFaceTrace T K e u x = g x := by
    rintro ⟨p, hp⟩; obtain ⟨hp_ext, hp_norm⟩ := mem_extSubFacetsOnFace_iff.1 hp
    have hae_piece : cellFaceTrace T K e u
        =ᵐ[μHE[d - 1].restrict (T.face e ∩ T.subFacet K p.1 p.2)] g :=
      (cellFaceTrace_ae_eq_subFacetTrace T K e p hp_ext hp_norm u).trans
        (ae_mono (Measure.restrict_mono inter_subset_right (le_of_eq (by simp)))
          (W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (by simp)
            (T.isBounded_subPoly K p.1) p.2
            (hg.mono (closure_mono (T.subPoly_subset K p.1)))
            ((W1p.value_restrictL_ae (T.subPoly_subset K p.1) u).trans
              (ae_restrict_of_ae_restrict_of_subset (T.subPoly_subset K p.1) hu))))
    rw [EventuallyEq, ae_restrict_iff' (measurableSet_face_inter_subFacet T K e p)] at hae_piece
    rw [ae_restrict_iff' (T.measurableSet_face e)]
    filter_upwards [hae_piece] with x hx _ hxp; exact hx hxp
  filter_upwards [ae_mem_extSubFacetsOnFace T K e he, ae_all_iff.2 hpiece]
    with x ⟨p, hp, hxp⟩ hpx; exact hpx ⟨p, hp⟩ hxp

end CellFaceTrace
section InteriorContinuity

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma polyhedronFacetTrace_contDiff_mul_testFun [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {κ : Type*} [Finite κ] {ν : κ → EuclideanSpace ℝ (Fin d)} {c : κ → ℝ}
    (hbdd : Bornology.IsBounded (TauCeti.openPolyhedron ν c)) (j : κ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_top : MemLp ψ ⊤ ((μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
      Measure (EuclideanSpace ℝ (Fin d))).restrict (TauCeti.polyhedronFacet ν c j)))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    W1p.polyhedronFacetTrace (F := EuclideanSpace ℝ (Fin d)) (p := 2) (by simp) hbdd j
        (w1pInfMul (w1pTopOfContDiff hbdd (hψ.of_le (by simp)))
          (W1p.restrictL (le_top : openPolyhedronOpens ν c ≤ ⊤)
            (W1p.ofTestFunctionₗ volume ⊤ 2 φ))) =
      ((ContinuousLinearMap.mul ℝ ℝ).holderL ((μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
          Measure (EuclideanSpace ℝ (Fin d))).restrict (TauCeti.polyhedronFacet ν c j))
        ⊤ 2 2 (hψ_top.toLp ψ))
        (W1p.polyhedronFacetTrace (F := EuclideanSpace ℝ (Fin d)) (p := 2) (by simp) hbdd j
          (W1p.restrictL (le_top : openPolyhedronOpens ν c ≤ ⊤)
            (W1p.ofTestFunctionₗ volume ⊤ 2 φ))) := by
  refine Lp.ext ?_
  set wφ := W1p.restrictL (le_top : openPolyhedronOpens ν c ≤ ⊤)
    (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have hval_φ := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
    (le_top : openPolyhedronOpens ν c ≤ ⊤) φ
  have hval_mul : W1p.value (w1pInfMul (w1pTopOfContDiff hbdd (hψ.of_le (by simp))) wφ)
      =ᵐ[volume.restrict (TauCeti.openPolyhedron ν c)] fun y ↦ ψ y * φ y := by
    filter_upwards [value_w1pInfMul_ae (w1pTopOfContDiff hbdd (hψ.of_le (by simp))) wφ,
      value_w1pTopOfContDiff_ae (Ω := openPolyhedronOpens ν c) hbdd
        (hψ.of_le (by simp)), hval_φ] with y hm hψv hφv
    rw [hm, hψv, hφv]
  have htr₁ := W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (by simp) hbdd j
    (hψ.continuous.mul φ.continuous).continuousOn hval_mul
  have htr_φ := W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (by simp) hbdd j
    φ.continuous.continuousOn hval_φ
  have htr₂ : ((ContinuousLinearMap.mul ℝ ℝ).holderL _ ⊤ 2 2 (hψ_top.toLp ψ))
      (W1p.polyhedronFacetTrace (by simp) hbdd j wφ)
      =ᵐ[(μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
        Measure (EuclideanSpace ℝ (Fin d))).restrict (TauCeti.polyhedronFacet ν c j)]
      fun y ↦ ψ y * φ y := by
    simp only [ContinuousLinearMap.holderL_apply_apply]
    filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (p := ⊤) (q := 2) (r := 2)
      (hψ_top.toLp ψ) _, hψ_top.coeFn_toLp, htr_φ] with y hy1 hy2 hy3
    rw [hy1, ContinuousLinearMap.mul_apply', hy2, hy3]
  exact htr₁.trans htr₂.symm

private lemma polyhedronFacetTrace_contDiff_mul_ae [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {κ : Type*} [Finite κ] {ν : κ → EuclideanSpace ℝ (Fin d)} {c : κ → ℝ}
    (hbdd : Bornology.IsBounded (TauCeti.openPolyhedron ν c)) (j : κ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (w : W1p volume (openPolyhedronOpens ν c) 2) :
    W1p.polyhedronFacetTrace (by simp) hbdd j
        (w1pInfMul (w1pTopOfContDiff hbdd (hψ.of_le (by simp))) w)
      =ᵐ[(μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
          Measure (EuclideanSpace ℝ (Fin d))).restrict (TauCeti.polyhedronFacet ν c j)]
      fun y ↦ ψ y * W1p.polyhedronFacetTrace (by simp) hbdd j w y := by
  let μj : Measure (EuclideanSpace ℝ (Fin d)) :=
    (μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
      Measure (EuclideanSpace ℝ (Fin d))).restrict (TauCeti.polyhedronFacet ν c j)
  obtain ⟨Mψ, hMψ⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hψ.continuous.continuousOn
  have hψ_top : MemLp ψ ⊤ μj := memLp_top_of_bound hψ.continuous.aestronglyMeasurable Mψ
      ((ae_restrict_iff' (TauCeti.measurableSet_polyhedronFacet ν c j)).2
        (Eventually.of_forall fun y hy ↦ by
          simpa [Real.norm_eq_abs] using hMψ y (frontier_subset_closure hy.1)))
  let L₁ := (W1p.polyhedronFacetTrace (F := EuclideanSpace ℝ (Fin d)) (p := 2) (ν := ν) (c := c)
    (by simp) hbdd j).comp (w1pInfMul (w1pTopOfContDiff hbdd (hψ.of_le (by simp))))
  let L₂ := ((ContinuousLinearMap.mul ℝ ℝ).holderL μj ⊤ 2 2 (hψ_top.toLp ψ)).comp
    (W1p.polyhedronFacetTrace (F := EuclideanSpace ℝ (Fin d)) (p := 2) (ν := ν) (c := c)
      (by simp) hbdd j)
  have hL : L₁ = L₂ := ContinuousLinearMap.ext fun z ↦ DenseRange.induction_on
    (W1p.denseRange_restrictL_ofTestFunctionₗ_openPolyhedron
      (F := EuclideanSpace ℝ (Fin d)) (p := 2) (by simp) hbdd (ν := ν) (c := c)) z
    (isClosed_eq L₁.continuous L₂.continuous)
    (polyhedronFacetTrace_contDiff_mul_testFun hbdd j hψ hψ_top)
  change L₁ w =ᵐ[μj] _; rw [hL]
  simp only [L₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (p := ⊤) (q := 2) (r := 2)
    (hψ_top.toLp ψ) _, hψ_top.coeFn_toLp] with y hy1 hy2
  rw [hy1, ContinuousLinearMap.mul_apply', hy2]

private lemma restrictL_localizeL_eq_w1pInfMul
    {U : Opens (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hballU : Metric.ball x r ⊆ (U : Set (EuclideanSpace ℝ (Fin d))))
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_supp : tsupport ψ ⊆ Metric.ball x r)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ y, ‖ψ y‖ ≤ M) (hgM : ∀ y, ‖∇ ψ y‖ ≤ M)
    {κ : Type*} [Finite κ] {ν : κ → EuclideanSpace ℝ (Fin d)} {c : κ → ℝ}
    (hbdd : Bornology.IsBounded (TauCeti.openPolyhedron ν c))
    (hsub : openPolyhedronOpens ν c ≤ U) (u : W1p volume U 2) :
    let B : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball x r, Metric.isOpen_ball⟩
    let u_loc := W1p.localizeL (le_top : B ≤ ⊤) ψ hψ hM (fun y _ ↦ hψM y) (fun y _ ↦ hgM y)
      (by simpa [B] using hψ_supp) (W1p.restrictL (show B ≤ U from hballU) u)
    W1p.restrictL (le_top : openPolyhedronOpens ν c ≤ ⊤) u_loc =
      w1pInfMul (w1pTopOfContDiff hbdd (hψ.of_le (by simp))) (W1p.restrictL hsub u) := by
  intro B u_loc
  refine W1p.ext_value (Lp.ext ?_)
  have hloc_val := W1p.value_localizeL_ae (le_top : B ≤ ⊤) hψ hM
    (fun y _ ↦ hψM y) (fun y _ ↦ hgM y) (by simpa [B] using hψ_supp)
    (W1p.restrictL (show B ≤ U from hballU) u)
  have hB_ae : ∀ᵐ y ∂(volume.restrict (TauCeti.openPolyhedron ν c)),
      y ∈ (B : Set (EuclideanSpace ℝ (Fin d))) →
        W1p.value (W1p.restrictL (show B ≤ U from hballU) u) y = W1p.value u y :=
    ((ae_restrict_iff' B.isOpen.measurableSet).1
      (W1p.value_restrictL_ae (show B ≤ U from hballU) u)).filter_mono ae_restrict_le
  filter_upwards [W1p.value_restrictL_ae (le_top : openPolyhedronOpens ν c ≤ ⊤) u_loc,
    ae_restrict_of_ae_restrict_of_subset (subset_univ _) hloc_val,
    value_w1pInfMul_ae (w1pTopOfContDiff hbdd (hψ.of_le (by simp))) (W1p.restrictL hsub u),
    value_w1pTopOfContDiff_ae (Ω := openPolyhedronOpens ν c) hbdd
      (hψ.of_le (by simp)), W1p.value_restrictL_ae hsub u, hB_ae]
    with y hy1 hy2 hy3 hyψ hyp hyB
  rw [hy1, hy2, hy3, hyψ, hyp]
  by_cases hy_mem : y ∈ (B : Set (EuclideanSpace ℝ (Fin d)))
  · simp only [Set.indicator_of_mem hy_mem, smul_eq_mul]; rw [hyB hy_mem]
  · simp only [Set.indicator_of_notMem hy_mem]
    rw [image_eq_zero_of_notMem_tsupport (fun hs ↦ hy_mem (hψ_supp hs)), zero_mul]

private lemma lp_restrict_ae_eq_of_clm_eq {α : Type*} [MeasurableSpace α]
    {μ μ₁ μ₂ : Measure α} (hle₁ : μ ≤ (1 : ℝ≥0∞) • μ₁) (hle₂ : μ ≤ (1 : ℝ≥0∞) • μ₂)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T₁ : E →L[ℝ] Lp ℝ 2 μ₁) (T₂ : E →L[ℝ] Lp ℝ 2 μ₂)
    (hL : (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top hle₁).comp T₁ =
          (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top hle₂).comp T₂)
    (w : E) : (T₁ w : α → ℝ) =ᵐ[μ] (T₂ w : α → ℝ) := by
  have h1 := Lp.coeFn_LpToLpOfMeasureLeSMul (p := 2) (c := 1) ENNReal.one_ne_top hle₁ (T₁ w)
  have h2 := Lp.coeFn_LpToLpOfMeasureLeSMul (p := 2) (c := 1) ENNReal.one_ne_top hle₂ (T₂ w)
  have h12 : (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top hle₁
      (T₁ w) : α → ℝ) =
      (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top hle₂
        (T₂ w) : α → ℝ) :=
    congrArg (fun f : Lp ℝ 2 μ ↦ (f : α → ℝ)) (DFunLike.congr_fun hL w)
  exact h1.symm.trans ((EventuallyEq.of_eq h12).trans h2)

private lemma lp_clm_eq_of_dense_testFun {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (L₁ L₂ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2 →L[ℝ] Lp ℝ 2 μ)
    (hφ : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ),
      (L₁ (W1p.ofTestFunctionₗ volume ⊤ 2 φ) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ]
        L₂ (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) : L₁ = L₂ :=
  ContinuousLinearMap.ext fun z ↦
    DenseRange.induction_on (W1p.denseRange_ofTestFunctionₗ_top (mu := volume)
      (E := EuclideanSpace ℝ (Fin d)) (by simp : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞))) z
      (isClosed_eq L₁.continuous L₂.continuous) fun φ ↦ Lp.ext (hφ φ)

private lemma polyhedronFacetTrace_top_testFun_ae_eq [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {κ₁ κ₂ : Type*} [Finite κ₁] [Finite κ₂]
    {ν₁ : κ₁ → EuclideanSpace ℝ (Fin d)} {c₁ : κ₁ → ℝ}
    (hbdd₁ : Bornology.IsBounded (TauCeti.openPolyhedron ν₁ c₁)) (j₁ : κ₁)
    {ν₂ : κ₂ → EuclideanSpace ℝ (Fin d)} {c₂ : κ₂ → ℝ}
    (hbdd₂ : Bornology.IsBounded (TauCeti.openPolyhedron ν₂ c₂)) (j₂ : κ₂)
    {F : Set (EuclideanSpace ℝ (Fin d))}
    (hF_sub : F ⊆ TauCeti.polyhedronFacet ν₁ c₁ j₁ ∩ TauCeti.polyhedronFacet ν₂ c₂ j₂)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    W1p.polyhedronFacetTrace (by simp) hbdd₁ j₁
        (W1p.restrictL (le_top : openPolyhedronOpens ν₁ c₁ ≤ ⊤)
          (W1p.ofTestFunctionₗ volume ⊤ 2 φ))
      =ᵐ[(μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
        Measure (EuclideanSpace ℝ (Fin d))).restrict F]
      W1p.polyhedronFacetTrace (by simp) hbdd₂ j₂
        (W1p.restrictL (le_top : openPolyhedronOpens ν₂ c₂ ≤ ⊤)
          (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) := by
  let μF : Measure (EuclideanSpace ℝ (Fin d)) :=
    (μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict F
  have hle₁ : μF ≤ (μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
      Measure (EuclideanSpace ℝ (Fin d))).restrict (TauCeti.polyhedronFacet ν₁ c₁ j₁) :=
    Measure.restrict_mono (hF_sub.trans inter_subset_left) le_rfl
  have hle₂ : μF ≤ (μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
      Measure (EuclideanSpace ℝ (Fin d))).restrict (TauCeti.polyhedronFacet ν₂ c₂ j₂) :=
    Measure.restrict_mono (hF_sub.trans inter_subset_right) le_rfl
  exact EventuallyEq.trans
    (ae_mono hle₁ (W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (p := 2) (by simp) hbdd₁ j₁
      φ.continuous.continuousOn (W1p.value_restrictL_ofTestFunctionₗ_ae
        (le_top : openPolyhedronOpens ν₁ c₁ ≤ ⊤) φ)))
    (EventuallyEq.symm (ae_mono hle₂ (W1p.polyhedronFacetTrace_ae_eq_of_continuousOn
      (p := 2) (by simp) hbdd₂ j₂ φ.continuous.continuousOn
      (W1p.value_restrictL_ofTestFunctionₗ_ae (le_top : openPolyhedronOpens ν₂ c₂ ≤ ⊤) φ))))

private lemma polyhedronFacetTrace_top_ae_eq_of_subset [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {κ₁ κ₂ : Type*} [Finite κ₁] [Finite κ₂]
    {ν₁ : κ₁ → EuclideanSpace ℝ (Fin d)} {c₁ : κ₁ → ℝ}
    (hbdd₁ : Bornology.IsBounded (TauCeti.openPolyhedron ν₁ c₁)) (j₁ : κ₁)
    {ν₂ : κ₂ → EuclideanSpace ℝ (Fin d)} {c₂ : κ₂ → ℝ}
    (hbdd₂ : Bornology.IsBounded (TauCeti.openPolyhedron ν₂ c₂)) (j₂ : κ₂)
    {F : Set (EuclideanSpace ℝ (Fin d))}
    (hF_sub : F ⊆ TauCeti.polyhedronFacet ν₁ c₁ j₁ ∩ TauCeti.polyhedronFacet ν₂ c₂ j₂)
    (w : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2) :
    W1p.polyhedronFacetTrace (by simp) hbdd₁ j₁
        (W1p.restrictL (le_top : openPolyhedronOpens ν₁ c₁ ≤ ⊤) w)
      =ᵐ[(μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
        Measure (EuclideanSpace ℝ (Fin d))).restrict F]
      W1p.polyhedronFacetTrace (by simp) hbdd₂ j₂
        (W1p.restrictL (le_top : openPolyhedronOpens ν₂ c₂ ≤ ⊤) w) := by
  let μF : Measure (EuclideanSpace ℝ (Fin d)) :=
    (μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict F
  have hle₁' : μF ≤ (1 : ℝ≥0∞) • ((μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
      Measure (EuclideanSpace ℝ (Fin d))).restrict (TauCeti.polyhedronFacet ν₁ c₁ j₁)) := by
    rw [one_smul]; exact Measure.restrict_mono (hF_sub.trans inter_subset_left) le_rfl
  have hle₂' : μF ≤ (1 : ℝ≥0∞) • ((μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
      Measure (EuclideanSpace ℝ (Fin d))).restrict (TauCeti.polyhedronFacet ν₂ c₂ j₂)) := by
    rw [one_smul]; exact Measure.restrict_mono (hF_sub.trans inter_subset_right) le_rfl
  let T₁ := (W1p.polyhedronFacetTrace (p := 2) (by simp) hbdd₁ j₁).comp
    (W1p.restrictL (le_top : openPolyhedronOpens ν₁ c₁ ≤ ⊤))
  let T₂ := (W1p.polyhedronFacetTrace (p := 2) (by simp) hbdd₂ j₂).comp
    (W1p.restrictL (le_top : openPolyhedronOpens ν₂ c₂ ≤ ⊤))
  let L₁ := (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top hle₁').comp T₁
  let L₂ := (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top hle₂').comp T₂
  have hL : L₁ = L₂ := lp_clm_eq_of_dense_testFun L₁ L₂ fun φ ↦
    EventuallyEq.trans
      (Lp.coeFn_LpToLpOfMeasureLeSMul (p := 2) (c := 1) ENNReal.one_ne_top hle₁' _)
      (EventuallyEq.trans (polyhedronFacetTrace_top_testFun_ae_eq hbdd₁ j₁ hbdd₂ j₂ hF_sub φ)
        (EventuallyEq.symm
          (Lp.coeFn_LpToLpOfMeasureLeSMul (p := 2) (c := 1) ENNReal.one_ne_top hle₂' _)))
  exact lp_restrict_ae_eq_of_clm_eq hle₁' hle₂' T₁ T₂ hL w

private lemma polyhedronFacetTrace_ae_eq_on_ball_of_subset [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {U : Opens (EuclideanSpace ℝ (Fin d))} {κ₁ κ₂ : Type*} [Finite κ₁] [Finite κ₂]
    {ν₁ : κ₁ → EuclideanSpace ℝ (Fin d)} {c₁ : κ₁ → ℝ}
    (hbdd₁ : Bornology.IsBounded (TauCeti.openPolyhedron ν₁ c₁))
    (hsub₁ : openPolyhedronOpens ν₁ c₁ ≤ U) (j₁ : κ₁)
    {ν₂ : κ₂ → EuclideanSpace ℝ (Fin d)} {c₂ : κ₂ → ℝ}
    (hbdd₂ : Bornology.IsBounded (TauCeti.openPolyhedron ν₂ c₂))
    (hsub₂ : openPolyhedronOpens ν₂ c₂ ≤ U) (j₂ : κ₂)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ TauCeti.polyhedronFacet ν₁ c₁ j₁ ∩ TauCeti.polyhedronFacet ν₂ c₂ j₂)
    (u : W1p volume U 2) {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hballU : Metric.ball x r ⊆ (U : Set (EuclideanSpace ℝ (Fin d)))) :
    W1p.polyhedronFacetTrace (by simp) hbdd₁ j₁ (W1p.restrictL hsub₁ u)
      =ᵐ[μHE[d - 1].restrict (Metric.ball x (r / 2) ∩ E)]
      W1p.polyhedronFacetTrace (by simp) hbdd₂ j₂ (W1p.restrictL hsub₂ u) := by
  let B : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball x r, Metric.isOpen_ball⟩
  obtain ⟨ψ, M, hψ, -, hψ1, -, hψ_supp, hM, hψM, hgM⟩ :=
    (isCompact_closedBall x (r / 2)).exists_contDiff_cutoff_with_bounds
      Metric.isOpen_ball (Metric.closedBall_subset_ball (half_lt_self hr))
  let u_loc : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2 :=
    W1p.localizeL (le_top : B ≤ ⊤) ψ hψ hM (fun y _ ↦ hψM y) (fun y _ ↦ hgM y)
      (by simpa [B] using hψ_supp) (W1p.restrictL (show B ≤ U from hballU) u)
  let S₁₂ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x (r / 2) ∩ E
  have hle₁ : μHE[d - 1].restrict S₁₂ ≤ ((μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
      Measure (EuclideanSpace ℝ (Fin d))).restrict (TauCeti.polyhedronFacet ν₁ c₁ j₁)) :=
    Measure.restrict_mono (inter_subset_right.trans (hE_sub.trans inter_subset_left))
      (le_of_eq (by simp))
  have hle₂ : μHE[d - 1].restrict S₁₂ ≤ ((μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :
      Measure (EuclideanSpace ℝ (Fin d))).restrict (TauCeti.polyhedronFacet ν₂ c₂ j₂)) :=
    Measure.restrict_mono (inter_subset_right.trans (hE_sub.trans inter_subset_right))
      (le_of_eq (by simp))
  have hrm₁ := restrictL_localizeL_eq_w1pInfMul hballU hψ hψ_supp hM hψM hgM hbdd₁ hsub₁ u
  have hrm₂ := restrictL_localizeL_eq_w1pInfMul hballU hψ hψ_supp hM hψM hgM hbdd₂ hsub₂ u
  have hmul₁ := ae_mono hle₁
    (polyhedronFacetTrace_contDiff_mul_ae hbdd₁ j₁ hψ (W1p.restrictL hsub₁ u))
  have hmul₂ := ae_mono hle₂
    (polyhedronFacetTrace_contDiff_mul_ae hbdd₂ j₂ hψ (W1p.restrictL hsub₂ u))
  have hmid := ae_mono
    (Measure.restrict_mono (le_rfl : S₁₂ ⊆ Metric.ball x (r / 2) ∩ E)
      (le_of_eq (by simp : (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) =
        μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1])))
    (polyhedronFacetTrace_top_ae_eq_of_subset hbdd₁ j₁ hbdd₂ j₂
      ((inter_subset_right (s := Metric.ball x (r / 2))).trans hE_sub) u_loc)
  filter_upwards [hmul₁, hmul₂, hmid,
    ae_restrict_mem (Metric.isOpen_ball.measurableSet.inter hE_meas)] with y hy1 hy2 hym hyS
  have hψ1y : ψ y = 1 := interior_subset (hψ1 (Metric.ball_subset_closedBall hyS.1))
  have h1 : W1p.polyhedronFacetTrace (by simp) hbdd₁ j₁
      (W1p.restrictL (le_top : openPolyhedronOpens ν₁ c₁ ≤ ⊤) u_loc) y =
      ψ y * W1p.polyhedronFacetTrace (by simp) hbdd₁ j₁ (W1p.restrictL hsub₁ u) y := by
    dsimp only [u_loc, B] at hrm₁ ⊢; rw [hrm₁]; exact hy1
  have h2 : W1p.polyhedronFacetTrace (by simp) hbdd₂ j₂
      (W1p.restrictL (le_top : openPolyhedronOpens ν₂ c₂ ≤ ⊤) u_loc) y =
      ψ y * W1p.polyhedronFacetTrace (by simp) hbdd₂ j₂ (W1p.restrictL hsub₂ u) y := by
    dsimp only [u_loc, B] at hrm₂ ⊢; rw [hrm₂]; exact hy2
  calc W1p.polyhedronFacetTrace (by simp) hbdd₁ j₁ (W1p.restrictL hsub₁ u) y
      = ψ y * W1p.polyhedronFacetTrace (by simp) hbdd₁ j₁ (W1p.restrictL hsub₁ u) y := by
          rw [hψ1y, one_mul]
    _ = W1p.polyhedronFacetTrace (by simp) hbdd₁ j₁
          (W1p.restrictL (le_top : openPolyhedronOpens ν₁ c₁ ≤ ⊤) u_loc) y := h1.symm
    _ = W1p.polyhedronFacetTrace (by simp) hbdd₂ j₂
          (W1p.restrictL (le_top : openPolyhedronOpens ν₂ c₂ ≤ ⊤) u_loc) y := hym
    _ = ψ y * W1p.polyhedronFacetTrace (by simp) hbdd₂ j₂ (W1p.restrictL hsub₂ u) y := h2
    _ = W1p.polyhedronFacetTrace (by simp) hbdd₂ j₂ (W1p.restrictL hsub₂ u) y := by
          rw [hψ1y, one_mul]

private lemma polyhedronFacetTrace_ae_eq_of_ae_ball [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {U : Opens (EuclideanSpace ℝ (Fin d))} {κ₁ κ₂ : Type*} [Finite κ₁] [Finite κ₂]
    {ν₁ : κ₁ → EuclideanSpace ℝ (Fin d)} {c₁ : κ₁ → ℝ}
    (hbdd₁ : Bornology.IsBounded (TauCeti.openPolyhedron ν₁ c₁))
    (hsub₁ : openPolyhedronOpens ν₁ c₁ ≤ U) (j₁ : κ₁)
    {ν₂ : κ₂ → EuclideanSpace ℝ (Fin d)} {c₂ : κ₂ → ℝ}
    (hbdd₂ : Bornology.IsBounded (TauCeti.openPolyhedron ν₂ c₂))
    (hsub₂ : openPolyhedronOpens ν₂ c₂ ≤ U) (j₂ : κ₂)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ TauCeti.polyhedronFacet ν₁ c₁ j₁ ∩ TauCeti.polyhedronFacet ν₂ c₂ j₂)
    (u : W1p volume U 2)
    (hae_ball : ∀ᵐ x ∂(μHE[d - 1].restrict E),
      ∃ r > 0, Metric.ball x r ⊆ (U : Set (EuclideanSpace ℝ (Fin d)))) :
    W1p.polyhedronFacetTrace (by simp) hbdd₁ j₁ (W1p.restrictL hsub₁ u)
      =ᵐ[μHE[d - 1].restrict E]
      W1p.polyhedronFacetTrace (by simp) hbdd₂ j₂ (W1p.restrictL hsub₂ u) := by
  let Good : Set (EuclideanSpace ℝ (Fin d)) :=
    {x ∈ E | ∃ r > 0, Metric.ball x r ⊆ (U : Set (EuclideanSpace ℝ (Fin d)))}
  let rOf : Good → ℝ := fun x ↦ x.2.2.choose
  obtain ⟨S, hS_count, hS_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : Good ↦ Metric.ball x.1 (rOf x / 2)) (fun _ ↦ Metric.isOpen_ball)
  have h_each : ∀ x : Good, ∀ᵐ y ∂(μHE[d - 1].restrict E), y ∈ Metric.ball x.1 (rOf x / 2) →
        W1p.polyhedronFacetTrace (by simp) hbdd₁ j₁ (W1p.restrictL hsub₁ u) y =
          W1p.polyhedronFacetTrace (by simp) hbdd₂ j₂ (W1p.restrictL hsub₂ u) y := by
    intro x; have hb := polyhedronFacetTrace_ae_eq_on_ball_of_subset hbdd₁ hsub₁ j₁ hbdd₂ hsub₂ j₂
      hE_meas hE_sub u x.2.2.choose_spec.1 x.2.2.choose_spec.2
    rw [EventuallyEq, ae_restrict_iff' (Metric.isOpen_ball.measurableSet.inter hE_meas)] at hb
    rw [ae_restrict_iff' hE_meas]; filter_upwards [hb] with y hy hyE hyB; exact hy ⟨hyB, hyE⟩
  filter_upwards [ae_restrict_mem hE_meas, hae_ball,
    (ae_ball_iff hS_count).2 fun x _ ↦ h_each x] with y hyE hyr hyS
  have hyG : y ∈ Good := ⟨hyE, hyr⟩
  have hy_union : y ∈ ⋃ x : Good, Metric.ball x.1 (rOf x / 2) :=
    mem_iUnion.2 ⟨⟨y, hyG⟩, Metric.mem_ball_self (half_pos hyG.2.choose_spec.1)⟩
  rw [← hS_cov] at hy_union; obtain ⟨x, hxS, hyB⟩ := mem_iUnion₂.1 hy_union; exact hyS x hxS hyB

/-- Across any internal sub-facet `p ∈ T.internalSubFacets K` with partner
`q = T.internalPartner K p hp`, the two sub-polyhedron facet traces of `u : W1p volume (T.cell K) 2`
agree $\mathcal{H}^{d-1}$-almost everywhere on `T.subFacet K p.1 p.2`. -/
theorem internalSubFacet_facetTrace_ae_eq (T : PolytopalPartition d Ω) (K : T.Cell)
    (p : Σ j : T.SubCell K, T.SubFacetIdx K j) (hp : p ∈ T.internalSubFacets K)
    (u : W1p volume (T.cell K) 2) :
    (have : NeZero d := ⟨T.dim_pos.ne'⟩;
      W1p.polyhedronFacetTrace (by simp) (T.isBounded_subPoly K p.1) p.2
        (W1p.restrictL (T.subPoly_subset K p.1) u))
      =ᵐ[μHE[d - 1].restrict (T.subFacet K p.1 p.2)]
      (have : NeZero d := ⟨T.dim_pos.ne'⟩; W1p.polyhedronFacetTrace (by simp)
          (T.isBounded_subPoly K (T.internalPartner K p hp).1) (T.internalPartner K p hp).2
          (W1p.restrictL (T.subPoly_subset K (T.internalPartner K p hp).1) u)) := by
  have := nontrivialEuclid T; let q := T.internalPartner K p hp
  exact polyhedronFacetTrace_ae_eq_of_ae_ball
    (T.isBounded_subPoly K p.1) (T.subPoly_subset K p.1) p.2
    (T.isBounded_subPoly K q.1) (T.subPoly_subset K q.1) q.2
    (TauCeti.measurableSet_polyhedronFacet (T.subNormal K p.1) (T.subOffset K p.1) p.2)
    (by rw [T.internalPartner_facet_eq K p hp, inter_self]) u
    ((T.internalSubFacet_ae_ball K p hp).mono fun _ ⟨r, hr, hball, _⟩ ↦ ⟨r, hr, hball⟩)

/-- On any interior mesh face `e ∈ T.intFaces` shared by cells `K` and `L`, the
cell-to-face traces from `K` and `L` of any global `u : W1p volume Ω 2` agree as elements of
`Lp ℝ 2 (μHE[d - 1].restrict (T.face e))`. -/
theorem cellFaceTrace_eq_of_isInteriorFace (T : PolytopalPartition d Ω) {e : T.Face}
    (he : e ∈ T.intFaces) {K L : T.Cell}
    (hK : e ∈ T.cellFaces K) (hL : e ∈ T.cellFaces L) (u : W1p volume Ω 2) :
    cellFaceTrace T K e (W1p.restrictL (T.cell_le K) u) =
      cellFaceTrace T L e (W1p.restrictL (T.cell_le L) u) := by
  have := nontrivialEuclid T; refine Lp.ext ?_
  obtain ⟨K', L', -, -, -, hae_int⟩ := T.intFaces_spec e he
  have hpair : ∀ (p : {p // p ∈ extSubFacetsOnFace T K e})
      (q : {q // q ∈ extSubFacetsOnFace T L e}),
      ∀ᵐ x ∂(μHE[d - 1].restrict (T.face e)), x ∈ T.face e ∩ T.subFacet K p.1.1 p.1.2 →
        x ∈ T.face e ∩ T.subFacet L q.1.1 q.1.2 →
        cellFaceTrace T K e (W1p.restrictL (T.cell_le K) u) x =
          cellFaceTrace T L e (W1p.restrictL (T.cell_le L) u) x := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩
    obtain ⟨hp_ext, hp_norm⟩ := mem_extSubFacetsOnFace_iff.1 hp
    obtain ⟨hq_ext, hq_norm⟩ := mem_extSubFacetsOnFace_iff.1 hq
    let Epq := T.face e ∩ (T.subFacet K p.1 p.2 ∩ T.subFacet L q.1 q.2)
    have hEpq_meas : MeasurableSet Epq := (T.measurableSet_face e).inter
        ((TauCeti.measurableSet_polyhedronFacet (T.subNormal K p.1) (T.subOffset K p.1) p.2).inter
          (TauCeti.measurableSet_polyhedronFacet (T.subNormal L q.1) (T.subOffset L q.1) q.2))
    have hmid := polyhedronFacetTrace_ae_eq_of_ae_ball
      (T.isBounded_subPoly K p.1) ((T.subPoly_subset K p.1).trans (T.cell_le K)) p.2
      (T.isBounded_subPoly L q.1) ((T.subPoly_subset L q.1).trans (T.cell_le L)) q.2
      hEpq_meas inter_subset_right u ((ae_restrict_of_ae_restrict_of_subset
        (inter_subset_left : Epq ⊆ T.face e) hae_int).mono fun _ ⟨_, _, r, hr, hb, _⟩ ↦ ⟨r, hr, hb⟩)
    have hK_tr := ae_restrict_of_ae_restrict_of_subset
      (show Epq ⊆ T.face e ∩ T.subFacet K p.1 p.2 from fun x hx ↦ ⟨hx.1, hx.2.1⟩)
      (cellFaceTrace_ae_eq_subFacetTrace T K e p hp_ext hp_norm (W1p.restrictL (T.cell_le K) u))
    have hL_tr := ae_restrict_of_ae_restrict_of_subset
      (show Epq ⊆ T.face e ∩ T.subFacet L q.1 q.2 from fun x hx ↦ ⟨hx.1, hx.2.2⟩)
      (cellFaceTrace_ae_eq_subFacetTrace T L e q hq_ext hq_norm (W1p.restrictL (T.cell_le L) u))
    rw [W1p.restrictL_restrictL (T.cell_le K) (T.subPoly_subset K p.1)] at hK_tr
    rw [W1p.restrictL_restrictL (T.cell_le L) (T.subPoly_subset L q.1)] at hL_tr
    have hcomb := EventuallyEq.trans hK_tr (EventuallyEq.trans hmid (EventuallyEq.symm hL_tr))
    rw [EventuallyEq, ae_restrict_iff' hEpq_meas] at hcomb
    rw [ae_restrict_iff' (T.measurableSet_face e)]
    filter_upwards [hcomb] with x hx _ hxp hxq; exact hx ⟨hxp.1, hxp.2, hxq.2⟩
  filter_upwards [ae_mem_extSubFacetsOnFace T K e hK, ae_mem_extSubFacetsOnFace T L e hL,
    ae_all_iff.2 fun p : {p // p ∈ extSubFacetsOnFace T K e} ↦
      ae_all_iff.2 fun q : {q // q ∈ extSubFacetsOnFace T L e} ↦ hpair p q]
    with x ⟨p, hp, hxp⟩ ⟨q, hq, hxq⟩ hpq; exact hpq ⟨p, hp⟩ ⟨q, hq⟩ hxp hxq

end InteriorContinuity

/-! ### 3. Single-Valued Velocity Face Trace and Normal Oscillation Bounds -/

section FaceVelocityTrace

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private def hasFaceSubPolyMem (T : PolytopalPartition d Ω) (e : T.Face)
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ (K : T.Cell) (j : T.SubCell K), e ∈ T.cellFaces K ∧ x ∈ closure (T.subPoly K j)

/-- Single-valued transport velocity trace $\beta|_e : \mathbb{R}^d \to \mathbb{R}^d$ on mesh
face `e`, evaluated via the continuous sub-polyhedron closure trace `vecClosureTrace` on any
sub-cell incident to `e` whose closure contains `x`. -/
def faceVecTrace (T : PolytopalPartition d Ω) (β : Fin d → W1p volume Ω ⊤) (e : T.Face)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : hasFaceSubPolyMem T e x then
    vecClosureTrace β (T.subPoly h.choose h.choose_spec.choose)
      (T.isOpen_subPoly _ _) (T.convex_subPoly _ _)
      ((T.subPoly_subset _ _).trans (T.cell_le _)) x
  else 0

/-- Uniform $L^\infty$ Euclidean norm bound `‖faceVecTrace T β e x‖ ≤ vecLInfNorm β`. -/
theorem norm_faceVecTrace_le (T : PolytopalPartition d Ω) (β : Fin d → W1p volume Ω ⊤)
    (e : T.Face) {x : EuclideanSpace ℝ (Fin d)} :
    ‖faceVecTrace T β e x‖ ≤ vecLInfNorm β := by
  classical
  simp only [faceVecTrace]; split_ifs with h
  · exact norm_vecClosureTrace_le β _ _ _ h.choose_spec.choose_spec.2
  · rw [norm_zero]; exact vecLInfNorm_nonneg β

/-- On each external sub-facet piece `T.face e ∩ T.subFacet K p.1 p.2`,
`faceVecTrace T β e` agrees $\mathcal{H}^{d-1}$-a.e. with
`vecClosureTrace β (T.subPoly K p.1)`. -/
theorem faceVecTrace_ae_eq_subPoly (T : PolytopalPartition d Ω) (K : T.Cell)
    (e : T.Face) (he : e ∈ T.cellFaces K) (p : Σ j : T.SubCell K, T.SubFacetIdx K j)
    (hp_ext : p ∉ T.internalSubFacets K)
    (β : Fin d → W1p volume Ω ⊤) :
    faceVecTrace T β e =ᵐ[μHE[d - 1].restrict (T.face e ∩ T.subFacet K p.1 p.2)]
      vecClosureTrace β (T.subPoly K p.1) (T.isOpen_subPoly K p.1) (T.convex_subPoly K p.1)
        ((T.subPoly_subset K p.1).trans (T.cell_le K)) := by
  classical
  have hpiece_meas := measurableSet_face_inter_subFacet T K e p
  have hfold : ∀ {x : EuclideanSpace ℝ (Fin d)} (hmem : hasFaceSubPolyMem T e x),
      faceVecTrace T β e x = vecClosureTrace β (T.subPoly hmem.choose hmem.choose_spec.choose)
        (T.isOpen_subPoly _ _) (T.convex_subPoly _ _)
        ((T.subPoly_subset _ _).trans (T.cell_le _)) x := by
    intro x _; simp only [faceVecTrace]; split_ifs; rfl
  by_cases hint : e ∈ T.intFaces
  · obtain ⟨_, _, -, -, -, hae_int⟩ := T.intFaces_spec e hint
    have hae_Ω : ∀ᵐ x ∂(μHE[d - 1].restrict (T.face e ∩ T.subFacet K p.1 p.2)),
        x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (inter_subset_left : T.face e ∩ T.subFacet K p.1 p.2 ⊆ T.face e) hae_int] with x
        ⟨_, _, r, hr, hball, _⟩; exact hball (Metric.mem_ball_self hr)
    filter_upwards [ae_restrict_mem hpiece_meas, hae_Ω] with x hx hxΩ
    have hx_cl : x ∈ closure (T.subPoly K p.1) := frontier_subset_closure hx.2.1
    have hmem : hasFaceSubPolyMem T e x := ⟨K, p.1, he, hx_cl⟩; rw [hfold hmem]
    exact vecClosureTrace_eq_of_mem_inter_closure β _ _ _ _ _ _
      hmem.choose_spec.choose_spec.2 hx_cl hxΩ
  · have hbdry : e ∈ T.bdryFaces := T.not_mem_intFaces_iff_mem_bdryFaces.1 hint
    obtain ⟨_, -, huniq⟩ := T.bdryFaces_spec e hbdry
    have hq_bad : ∀ q₀ : Σ j : T.SubCell K, T.SubFacetIdx K j,
        ∀ᵐ x ∂(μHE[d - 1].restrict (T.face e ∩ T.subFacet K p.1 p.2)),
          x ∈ T.subFacet K q₀.1 q₀.2 → q₀.1 ≠ p.1 →
            x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
      intro q₀
      by_cases hq₀_int : q₀ ∈ T.internalSubFacets K
      · have hball_ae := T.internalSubFacet_ae_ball K q₀ hq₀_int
        have hq_meas := TauCeti.measurableSet_polyhedronFacet
          (T.subNormal K q₀.1) (T.subOffset K q₀.1) q₀.2
        rw [ae_restrict_iff' hq_meas] at hball_ae; rw [ae_restrict_iff' hpiece_meas]
        filter_upwards [hball_ae] with x hx _ hxq _
        obtain ⟨r, hr, hball, _⟩ := hx hxq; exact T.cell_le K (hball (Metric.mem_ball_self hr))
      · by_cases hqp : q₀ = p
        · exact Eventually.of_forall fun _ _ hne ↦ absurd (congrArg Sigma.fst hqp) hne
        · have hnull : (μHE[d - 1].restrict (T.face e ∩ T.subFacet K p.1 p.2))
              (T.subFacet K q₀.1 q₀.2) = 0 := by
            have hq₀_meas : MeasurableSet (T.subFacet K q₀.1 q₀.2) :=
              TauCeti.measurableSet_polyhedronFacet
                (T.subNormal K q₀.1) (T.subOffset K q₀.1) q₀.2
            rw [Measure.restrict_apply hq₀_meas]
            exact measure_mono_null (fun x ⟨hxq, hxp⟩ ↦ Set.mem_inter hxp.2 hxq)
              (T.externalSubFacet_pairwise_null K p q₀ hp_ext hq₀_int (Ne.symm hqp))
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hxnot hxq _
          exact absurd hxq hxnot
    filter_upwards [ae_restrict_mem hpiece_meas, ae_all_iff.2 hq_bad] with x hx hq_all
    have hx_cl : x ∈ closure (T.subPoly K p.1) := frontier_subset_closure hx.2.1
    have hmem : hasFaceSubPolyMem T e x := ⟨K, p.1, he, hx_cl⟩; rw [hfold hmem]
    set K₀ := hmem.choose; set j₀ := hmem.choose_spec.choose
    have hx₀ : x ∈ closure (T.subPoly K₀ j₀) := hmem.choose_spec.choose_spec.2
    have hK₀_eq : K₀ = K := (huniq K₀ hmem.choose_spec.choose_spec.1).trans (huniq K he).symm
    subst hK₀_eq; by_cases hj₀ : j₀ = p.1
    · rw [hj₀]
    · have hnot_open : x ∉ T.subPoly K₀ j₀ := fun h_in ↦ Set.disjoint_left.1
        ((T.subPoly_pairwise_disjoint K₀ hj₀).closure_right (T.isOpen_subPoly K₀ j₀)) h_in hx_cl
      have hx_fr : x ∈ frontier (T.subPoly K₀ j₀) := by
        rw [(T.isOpen_subPoly K₀ j₀).frontier_eq]; exact ⟨hx₀, hnot_open⟩
      obtain ⟨i₀, hxi₀⟩ := mem_iUnion.1
        ((TauCeti.frontier_openPolyhedron_eq_iUnion_polyhedronFacet
          (T.subNormal K₀ j₀) (T.subOffset K₀ j₀)).subset hx_fr)
      exact vecClosureTrace_eq_of_mem_inter_closure β _ _ _ _ _ _ hx₀ hx_cl
        (hq_all ⟨j₀, i₀⟩ hxi₀ hj₀)

/-- Lipschitz normal oscillation bound for `faceVecTrace` along each external sub-facet piece
`T.face e ∩ T.subFacet K p.1 p.2`. -/
theorem abs_inner_faceVecTrace_sub_le_on_subFacet (T : PolytopalPartition d Ω) (K : T.Cell)
    (e : T.Face) (he : e ∈ T.cellFaces K) (p : Σ j : T.SubCell K, T.SubFacetIdx K j)
    (hp_ext : p ∉ T.internalSubFacets K)
    (β : Fin d → W1p volume Ω ⊤) :
    ∀ᵐ x ∂(μHE[d - 1].restrict (T.face e ∩ T.subFacet K p.1 p.2)),
      ∀ᵐ y ∂(μHE[d - 1].restrict (T.face e ∩ T.subFacet K p.1 p.2)),
        |⟪faceVecTrace T β e x, T.outNormal K e⟫_ℝ - ⟪faceVecTrace T β e y, T.outNormal K e⟫_ℝ| ≤
          vecW1InfSeminorm β * ‖x - y‖ := by
  filter_upwards [faceVecTrace_ae_eq_subPoly T K e he p hp_ext β,
    ae_restrict_mem (measurableSet_face_inter_subFacet T K e p)] with x hfx hxS
  filter_upwards [faceVecTrace_ae_eq_subPoly T K e he p hp_ext β,
    ae_restrict_mem (measurableSet_face_inter_subFacet T K e p)] with y hfy hyS
  rw [hfx, hfy, ← dist_eq_norm]
  exact abs_inner_vecClosureTrace_sub_le β _ _ _ (T.outNormal_norm K e he)
    (frontier_subset_closure hxS.2.1) (frontier_subset_closure hyS.2.1)

private inductive StepPath {α : Type*} (R : α → α → Prop) : ℕ → α → α → Prop
  | refl (a : α) : StepPath R 0 a a
  | head {n : ℕ} {a b c : α} : R a b → StepPath R n b c → StepPath R (n + 1) a c

private lemma StepPath.trans {α : Type*} {R : α → α → Prop} {m n : ℕ} {a b c : α}
    (h1 : StepPath R m a b) (h2 : StepPath R n b c) : StepPath R (m + n) a c := by
  induction h1 with
  | refl => simpa using h2
  | head h _ ih => simpa [Nat.succ_add] using StepPath.head h (ih h2)

private lemma StepPath.exists_verts {α : Type*} {R : α → α → Prop} {n : ℕ} {a b : α}
    (h : StepPath R n a b) : ∃ f : Fin (n + 1) → α, f 0 = a ∧ f (Fin.last n) = b ∧
      ∀ k : Fin (n + 1), StepPath R k.1 a (f k) ∧ StepPath R (n - k.1) (f k) b := by
  induction h with
  | refl a => exact ⟨fun _ ↦ a, rfl, rfl, fun ⟨v, _⟩ ↦ by
      cases v with | zero => exact ⟨.refl a, .refl a⟩ | succ _ => omega⟩
  | @head n a b c hab hbc ih =>
    obtain ⟨g, -, hglast, hg⟩ := ih
    refine ⟨Fin.cons a g, rfl, by simpa using hglast, Fin.cases ?_ fun i ↦ ?_⟩
    · simpa using ⟨StepPath.refl a, StepPath.head hab hbc⟩
    · obtain ⟨h1, h2⟩ := hg i; simpa using ⟨StepPath.head hab h1, h2⟩

private lemma exists_stepPath_le_card_of_reflTransGen {α : Type*} [Fintype α] {R : α → α → Prop}
    {a b : α} (h : Relation.ReflTransGen R a b) : ∃ k ≤ Fintype.card α, StepPath R k a b := by
  classical
  have hex : ∃ k : ℕ, StepPath R k a b := by
    induction h with
    | refl => exact ⟨0, StepPath.refl a⟩
    | tail _ hbc ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, hk.trans (.head hbc (.refl _))⟩
  let k₀ := Nat.find hex; have hk₀ : StepPath R k₀ a b := Nat.find_spec hex
  refine ⟨k₀, ?_, hk₀⟩; by_contra hgt; push Not at hgt; obtain ⟨f, -, -, hf⟩ := hk₀.exists_verts
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simp only [Fintype.card_fin]; omega : Fintype.card α < Fintype.card (Fin (k₀ + 1)))
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · exact Nat.find_min hex (by omega) ((hf i).1.trans (hfeq ▸ (hf j).2))
  · exact Nat.find_min hex (by omega) ((hf j).1.trans (hfeq.symm ▸ (hf i).2))

private lemma subPoly_vtrace_diam_bound (T : PolytopalPartition d Ω) (K : T.Cell) (j : T.SubCell K)
    (β : Fin d → W1p volume Ω ⊤) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (T.subPoly K j)) (hy : y ∈ closure (T.subPoly K j)) :
    ‖vecClosureTrace β (T.subPoly K j) (T.isOpen_subPoly K j) (T.convex_subPoly K j)
        ((T.subPoly_subset K j).trans (T.cell_le K)) x -
      vecClosureTrace β (T.subPoly K j) (T.isOpen_subPoly K j) (T.convex_subPoly K j)
        ((T.subPoly_subset K j).trans (T.cell_le K)) y‖ ≤
      vecW1InfSeminorm β * T.cellDiam K :=
  (norm_vecClosureTrace_sub_le β (T.isOpen_subPoly K j) (T.convex_subPoly K j)
    ((T.subPoly_subset K j).trans (T.cell_le K)) hx hy).trans
    (mul_le_mul_of_nonneg_left (by
      rw [T.cellDiam_def, ← Metric.diam_closure]
      exact Metric.dist_le_diam_of_mem (T.cell_isBounded K).closure
        (closure_mono (T.subPoly_subset K j) hx) (closure_mono (T.subPoly_subset K j) hy))
      (vecW1InfSeminorm_nonneg β))

private lemma subPoly_vtrace_step_bound (T : PolytopalPartition d Ω) (K : T.Cell) {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (β : Fin d → W1p volume Ω ⊤) {a b : T.SubCell K}
    {xₐ x_b : EuclideanSpace ℝ (Fin d)}
    (hxₐ : xₐ ∈ closure (T.subPoly K a)) (hx_b : x_b ∈ closure (T.subPoly K b))
    (hadj : ∃ q, ∃ hq : q ∈ T.internalSubFacets K, q.1 = a ∧ (T.internalPartner K q hq).1 = b ∧
      (ρ₀ * T.cellDiam K) ^ (d - 1) ≤ (μHE[d - 1]).real (T.subFacet K q.1 q.2)) :
    ‖vecClosureTrace β (T.subPoly K a) (T.isOpen_subPoly K a) (T.convex_subPoly K a)
        ((T.subPoly_subset K a).trans (T.cell_le K)) xₐ -
      vecClosureTrace β (T.subPoly K b) (T.isOpen_subPoly K b) (T.convex_subPoly K b)
        ((T.subPoly_subset K b).trans (T.cell_le K)) x_b‖ ≤
      2 * (vecW1InfSeminorm β * T.cellDiam K) := by
  obtain ⟨q, hq, rfl, hqb, harea⟩ := hadj
  have hreal_pos : 0 < (μHE[d - 1]).real (T.subFacet K q.1 q.2) :=
    (pow_pos (mul_pos hρ₀ (T.cellDiam_pos K)) _).trans_le harea
  rw [Measure.real_def] at hreal_pos
  have : NeZero (μHE[d - 1].restrict (T.subFacet K q.1 q.2)) :=
    ⟨Measure.measure_univ_ne_zero.1 (by
      rw [Measure.restrict_apply_univ]; exact (ENNReal.toReal_pos_iff.1 hreal_pos).1.ne')⟩
  have hae_in : ∀ᵐ z ∂(μHE[d - 1].restrict (T.subFacet K q.1 q.2)),
      z ∈ T.subFacet K q.1 q.2 ∧ z ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    filter_upwards [ae_restrict_mem (TauCeti.measurableSet_polyhedronFacet (T.subNormal K q.1)
      (T.subOffset K q.1) q.2), T.internalSubFacet_ae_ball K q hq] with z hzF ⟨r, hr, hball, _⟩
    exact ⟨hzF, T.cell_le K (hball (Metric.mem_ball_self hr))⟩
  obtain ⟨z, hzF, hzΩ⟩ := hae_in.exists; let q' := T.internalPartner K q hq
  have hz_cl_a : z ∈ closure (T.subPoly K q.1) := frontier_subset_closure hzF.1
  have hz_cl_b : z ∈ closure (T.subPoly K b) := by
    rw [← hqb]; have hzF' : z ∈ T.subFacet K q'.1 q'.2 := by
      simp only [T.subFacet_def]; rw [T.internalPartner_facet_eq K q hq]; exact hzF
    exact frontier_subset_closure hzF'.1
  let f : T.SubCell K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun j ↦
    vecClosureTrace β (T.subPoly K j) (T.isOpen_subPoly K j) (T.convex_subPoly K j)
      ((T.subPoly_subset K j).trans (T.cell_le K))
  have hbridge : f q.1 z = f b z :=
    vecClosureTrace_eq_of_mem_inter_closure β _ _ _ _ _ _ hz_cl_a hz_cl_b hzΩ
  change dist (f q.1 xₐ) (f b x_b) ≤ 2 * (vecW1InfSeminorm β * T.cellDiam K)
  calc dist (f q.1 xₐ) (f b x_b) ≤ dist (f q.1 xₐ) (f q.1 z) + dist (f b z) (f b x_b) := by
        rw [hbridge]; exact dist_triangle _ _ _
    _ ≤ vecW1InfSeminorm β * T.cellDiam K + vecW1InfSeminorm β * T.cellDiam K := by
        rw [dist_eq_norm, dist_eq_norm]; exact add_le_add
          (subPoly_vtrace_diam_bound T K q.1 β hxₐ hz_cl_a)
          (subPoly_vtrace_diam_bound T K b β hz_cl_b hx_b)
    _ = 2 * (vecW1InfSeminorm β * T.cellDiam K) := by ring

/-- Under `(N_sub, ρ₀)`-shape regularity, there exists a constant `C_β > 0` depending only on
`N_sub` such that on every mesh face `e ∈ T.cellFaces K`, the normal velocity trace
`⟪faceVecTrace T β e x, T.outNormal K e⟫` lies within `C_β * vecW1InfSeminorm β * T.cellDiam K` of
a facewise constant `c_e` $\mathcal{H}^{d-1}$-a.e. on `T.face e`. -/
theorem exists_faceVelNormal_const_bound (d N_sub : ℕ) :
    ∃ C_β > 0, ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))} (T : PolytopalPartition d Ω) {ρ₀ : ℝ},
      T.IsShapeRegular N_sub ρ₀ → ∀ (K : T.Cell) (e : T.Face), e ∈ T.cellFaces K →
        ∀ (β : Fin d → W1p volume Ω ⊤), ∃ c_e : ℝ, ∀ᵐ x ∂(μHE[d - 1].restrict (T.face e)),
            |⟪faceVecTrace T β e x, T.outNormal K e⟫_ℝ - c_e| ≤
              C_β * vecW1InfSeminorm β * T.cellDiam K := by
  refine ⟨2 * (N_sub : ℝ) + 1, by positivity, fun {Ω} T {ρ₀} hreg K e he β ↦ ?_⟩
  obtain ⟨hρ₀, -, hcard_sub, -, -, -, hconn⟩ := (T.isShapeRegular_iff).1 hreg
  have hdiam_pos : 0 < T.cellDiam K := T.cellDiam_pos K
  let vtrace : T.SubCell K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun j ↦
    vecClosureTrace β (T.subPoly K j) (T.isOpen_subPoly K j) (T.convex_subPoly K j)
      ((T.subPoly_subset K j).trans (T.cell_le K))
  let adj : T.SubCell K → T.SubCell K → Prop := fun a b ↦
    ∃ q, ∃ hq : q ∈ T.internalSubFacets K, q.1 = a ∧ (T.internalPartner K q hq).1 = b ∧
      (ρ₀ * T.cellDiam K) ^ (d - 1) ≤ (μHE[d - 1]).real (T.subFacet K q.1 q.2)
  have hchain : ∀ (k : ℕ) (a b : T.SubCell K) (xₐ x_b : EuclideanSpace ℝ (Fin d)),
      xₐ ∈ closure (T.subPoly K a) → x_b ∈ closure (T.subPoly K b) → StepPath adj k a b →
        ‖vtrace a xₐ - vtrace b x_b‖ ≤ (2 * (k : ℝ) + 1) * (vecW1InfSeminorm β * T.cellDiam K) := by
    intro k a b xₐ x_b hxₐ hx_b hrel; induction hrel generalizing xₐ x_b with
    | refl a => simpa using subPoly_vtrace_diam_bound T K a β hxₐ hx_b
    | @head n a c b hac _ ih =>
      obtain ⟨xc, hxc⟩ := (T.subPoly_nonempty K c).closure; rw [← dist_eq_norm]
      calc dist (vtrace a xₐ) (vtrace b x_b)
          ≤ dist (vtrace a xₐ) (vtrace c xc) + dist (vtrace c xc) (vtrace b x_b) :=
            dist_triangle _ _ _
        _ ≤ 2 * (vecW1InfSeminorm β * T.cellDiam K) +
              (2 * (n : ℝ) + 1) * (vecW1InfSeminorm β * T.cellDiam K) := by
            rw [dist_eq_norm, dist_eq_norm]
            exact add_le_add (subPoly_vtrace_step_bound T K hρ₀ β hxₐ hxc hac) (ih xc x_b hxc hx_b)
        _ = (2 * ((n + 1 : ℕ) : ℝ) + 1) * (vecW1InfSeminorm β * T.cellDiam K) := by push_cast; ring
  have hpiece : ∀ p : {p // p ∈ extSubFacetsOnFace T K e},
      ∀ᵐ x ∂(μHE[d - 1].restrict (T.face e)),
        x ∈ T.face e ∩ T.subFacet K p.1.1 p.1.2 → faceVecTrace T β e x = vtrace p.1.1 x := by
    rintro ⟨p, hp⟩; obtain ⟨hp_ext, -⟩ := mem_extSubFacetsOnFace_iff.1 hp
    have hae := faceVecTrace_ae_eq_subPoly T K e he p hp_ext β
    rw [EventuallyEq, ae_restrict_iff' (measurableSet_face_inter_subFacet T K e p)] at hae
    rw [ae_restrict_iff' (T.measurableSet_face e)]
    filter_upwards [hae] with x hx _ hxp; exact hx hxp
  have hcov : ∀ᵐ x ∂(μHE[d - 1].restrict (T.face e)),
      ∃ p ∈ extSubFacetsOnFace T K e, x ∈ T.face e ∩ T.subFacet K p.1 p.2 ∧
        faceVecTrace T β e x = vtrace p.1 x := by
    filter_upwards [ae_mem_extSubFacetsOnFace T K e he, ae_all_iff.2 hpiece]
      with x ⟨p, hp, hxp⟩ hpx; exact ⟨p, hp, hxp, hpx ⟨p, hp⟩ hxp⟩
  have : NeZero (μHE[d - 1].restrict (T.face e)) := ⟨Measure.measure_univ_ne_zero.1 (by
    rw [Measure.restrict_apply_univ]; exact (T.face_hausdorff_pos e).ne')⟩
  obtain ⟨x₀, p₀, _, hxp₀, hx₀_eq⟩ := hcov.exists
  refine ⟨⟪faceVecTrace T β e x₀, T.outNormal K e⟫_ℝ, ?_⟩
  filter_upwards [hcov] with x ⟨p, _, hxp, hx_eq⟩
  obtain ⟨k, hk_le, hrel⟩ := exists_stepPath_le_card_of_reflTransGen (hconn K p.1 p₀.1)
  have hk_real : (k : ℝ) ≤ (N_sub : ℝ) := by exact_mod_cast hk_le.trans (hcard_sub K)
  rw [hx_eq, hx₀_eq, ← inner_sub_left]
  calc |⟪vtrace p.1 x - vtrace p₀.1 x₀, T.outNormal K e⟫_ℝ|
      ≤ ‖vtrace p.1 x - vtrace p₀.1 x₀‖ * ‖T.outNormal K e‖ := abs_real_inner_le_norm _ _
    _ = ‖vtrace p.1 x - vtrace p₀.1 x₀‖ := by rw [T.outNormal_norm K e he, mul_one]
    _ ≤ (2 * (k : ℝ) + 1) * (vecW1InfSeminorm β * T.cellDiam K) :=
        hchain k p.1 p₀.1 x x₀
          (frontier_subset_closure hxp.2.1) (frontier_subset_closure hxp₀.2.1) hrel
    _ ≤ (2 * (N_sub : ℝ) + 1) * (vecW1InfSeminorm β * T.cellDiam K) :=
        mul_le_mul_of_nonneg_right (by linarith)
          (mul_nonneg (vecW1InfSeminorm_nonneg β) hdiam_pos.le)
    _ = (2 * (N_sub : ℝ) + 1) * vecW1InfSeminorm β * T.cellDiam K := by ring

end FaceVelocityTrace

/-! ### 4. Cellwise Polytopal Sobolev Gauss--Green and Scaled Trace Bound -/

section CellGaussGreenAndScaledTrace

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma setIntegral_ae_biUnion_finset_null {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {A : Set α} (s : Finset ι) {B : ι → Set α}
    (hB_meas : ∀ i ∈ s, MeasurableSet (B i))
    (hae : A =ᵐ[μ] ⋃ i ∈ s, B i)
    (hnull : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → μ (B i ∩ B j) = 0)
    {f : α → ℝ} (hf : IntegrableOn f A μ) :
    ∫ x in A, f x ∂μ = ∑ i ∈ s, ∫ x in B i, f x ∂μ := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty =>
    rw [setIntegral_congr_set
      (hae.trans (by simp : (⋃ i ∈ (∅ : Finset ι), B i) =ᵐ[μ] (∅ : Set α))),
      setIntegral_empty, Finset.sum_empty]
  | @insert a s ha ih =>
    have hf_union : IntegrableOn f (⋃ i ∈ insert a s, B i) μ := hf.congr_set_ae hae.symm
    have hdisj : AEDisjoint μ (B a) (⋃ i ∈ s, B i) := by
      rw [AEDisjoint, Set.inter_iUnion₂]
      exact (measure_biUnion_null_iff s.countable_toSet).2 fun i hi ↦
        hnull a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    have hs_int := hf_union.mono_set
      (iUnion₂_mono' fun i hi ↦ ⟨i, Finset.mem_insert_of_mem hi, subset_rfl⟩)
    rw [setIntegral_congr_set hae, Finset.set_biUnion_insert, Finset.sum_insert ha,
      setIntegral_union₀ hdisj (s.measurableSet_biUnion fun i hi ↦
        hB_meas i (Finset.mem_insert_of_mem hi)).nullMeasurableSet
        (hf_union.mono_set (subset_biUnion_of_mem (Finset.mem_insert_self a s))) hs_int,
      ih (fun i hi ↦ hB_meas i (Finset.mem_insert_of_mem hi)) Filter.EventuallyEqSet.rfl
        (fun i hi j hj hij ↦ hnull i (Finset.mem_insert_of_mem hi)
          j (Finset.mem_insert_of_mem hj) hij) hs_int]

private def subFacetFluxIntegrand [Nontrivial (EuclideanSpace ℝ (Fin d))]
    (T : PolytopalPartition d Ω) (K : T.Cell)
    (β : Fin d → W1p volume Ω ⊤) (u : W1p volume (T.cell K) 2)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (p : Σ j : T.SubCell K, T.SubFacetIdx K j)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪vecClosureTrace β (T.subPoly K p.1) (T.isOpen_subPoly K p.1) (T.convex_subPoly K p.1)
      ((T.subPoly_subset K p.1).trans (T.cell_le K)) y,
    T.subNormal K p.1 p.2⟫_ℝ *
    W1p.polyhedronFacetTrace (by simp) (T.isBounded_subPoly K p.1) p.2
      (W1p.restrictL (T.subPoly_subset K p.1) u) y * χ y

private lemma sum_extSubFacets_eq_sum_cellFaces [Nontrivial (EuclideanSpace ℝ (Fin d))]
    (T : PolytopalPartition d Ω) (K : T.Cell)
    (β : Fin d → W1p volume Ω ⊤) (u : W1p volume (T.cell K) 2)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint_sub : ∀ p : Σ j : T.SubCell K, T.SubFacetIdx K j,
      IntegrableOn (subFacetFluxIntegrand T K β u χ p) (T.subFacet K p.1 p.2) μHE[d - 1]) :
    ∑ p ∈ (by classical exact Finset.univ.filter (fun p : Σ j : T.SubCell K, T.SubFacetIdx K j ↦
        p ∉ T.internalSubFacets K)),
      ∫ y in T.subFacet K p.1 p.2, subFacetFluxIntegrand T K β u χ p y ∂μHE[d - 1] =
      ∑ e ∈ (T.cellFaces K).attach, ∫ y in T.face e.1,
          ⟪faceVecTrace T β e.1 y, T.outNormal K e.1⟫_ℝ *
            cellFaceTrace T K e.1 u y * χ y ∂μHE[d - 1] := by
  classical
  let S_ext := Finset.univ.filter (fun p : Σ j : T.SubCell K, T.SubFacetIdx K j ↦
    p ∉ T.internalSubFacets K)
  have hp_decomp : ∀ p ∈ S_ext,
      (∫ y in T.subFacet K p.1 p.2, subFacetFluxIntegrand T K β u χ p y ∂μHE[d - 1]) =
      ∑ e ∈ (T.cellFaces K).attach, if T.outNormal K e.1 = T.subNormal K p.1 p.2 then
          ∫ y in T.face e.1 ∩ T.subFacet K p.1 p.2, subFacetFluxIntegrand T K β u χ p y ∂μHE[d - 1]
        else 0 := by
    intro p hp; have hp_ext : p ∉ T.internalSubFacets K := (Finset.mem_filter.1 hp).2
    let Fe := (T.cellFaces K).attach.filter fun e ↦ T.outNormal K e.1 = T.subNormal K p.1 p.2
    have hae_p : T.subFacet K p.1 p.2 =ᵐ[μHE[d - 1]]
        ⋃ e ∈ Fe, (T.face e.1 ∩ T.subFacet K p.1 p.2) :=
      Filter.EventuallyEqSet.trans (T.externalSubFacet_ae_eq_biUnion K p hp_ext)
        (Filter.EventuallyEqSet.of_eq (by
          ext y; simp only [Fe, T.subFacet_def, mem_iUnion, Finset.mem_filter, Finset.mem_attach,
            true_and, mem_ofPred_eq, Subtype.exists, exists_prop, and_assoc]))
    rw [← Finset.sum_filter]; exact setIntegral_ae_biUnion_finset_null Fe
      (fun e _ ↦ measurableSet_face_inter_subFacet T K e.1 p) hae_p
      (fun e₁ _ e₂ _ hne ↦ measure_mono_null (fun x hx ↦ Set.mem_inter hx.1.1 hx.2.1)
        (T.face_pairwise_null fun heq ↦ hne (Subtype.ext heq))) (hint_sub p)
  rw [Finset.sum_congr rfl hp_decomp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_; let Sp := extSubFacetsOnFace T K e.1
  have hpiece_ae : ∀ p ∈ Sp, subFacetFluxIntegrand T K β u χ p
      =ᵐ[μHE[d - 1].restrict (T.face e.1 ∩ T.subFacet K p.1 p.2)]
      fun y ↦ ⟪faceVecTrace T β e.1 y, T.outNormal K e.1⟫_ℝ *
        cellFaceTrace T K e.1 u y * χ y := by
    intro p hp; obtain ⟨hp_ext, hp_norm⟩ := mem_extSubFacetsOnFace_iff.1 hp
    filter_upwards [faceVecTrace_ae_eq_subPoly T K e.1 e.2 p hp_ext β,
      cellFaceTrace_ae_eq_subFacetTrace T K e.1 p hp_ext hp_norm u] with y hyv hyt
    simp only [subFacetFluxIntegrand]; rw [hyv, hyt, hp_norm]
  have hae_e : T.face e.1 =ᵐ[μHE[d - 1]] ⋃ p ∈ Sp, (T.face e.1 ∩ T.subFacet K p.1 p.2) :=
    (T.face_ae_eq_biUnion_externalSubFacet K e.1 e.2).trans (Filter.EventuallyEqSet.of_eq (by
      ext y; simp only [Sp, extSubFacetsOnFace, T.subFacet_def, mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, mem_ofPred_eq]))
  have hfilt : S_ext.filter (fun p ↦ T.outNormal K e.1 = T.subNormal K p.1 p.2) = Sp := by
    ext p; simp only [S_ext, Sp, extSubFacetsOnFace, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [← Finset.sum_filter, hfilt, Finset.sum_congr rfl fun p hp ↦
    setIntegral_congr_ae (measurableSet_face_inter_subFacet T K e.1 p)
      ((ae_restrict_iff' (measurableSet_face_inter_subFacet T K e.1 p)).1 (hpiece_ae p hp))]
  exact (setIntegral_ae_biUnion_finset_null Sp
    (fun p _ ↦ measurableSet_face_inter_subFacet T K e.1 p) hae_e
    (fun p₁ hp₁ p₂ hp₂ hne ↦ measure_mono_null (fun x hx ↦ Set.mem_inter hx.1.2 hx.2.2)
      (T.externalSubFacet_pairwise_null K p₁ p₂
        (mem_extSubFacetsOnFace_iff.1 hp₁).1 (mem_extSubFacetsOnFace_iff.1 hp₂).1 hne))
    ((integrableOn_finset_iUnion.2 fun p hp ↦
      ((hint_sub p).mono_set inter_subset_right).congr_fun_ae (hpiece_ae p hp)).congr_set_ae
      hae_e)).symm

private lemma sum_intSubFacets_eq_zero [Nontrivial (EuclideanSpace ℝ (Fin d))]
    (T : PolytopalPartition d Ω) (K : T.Cell)
    (β : Fin d → W1p volume Ω ⊤) (u : W1p volume (T.cell K) 2)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∑ p ∈ (by classical exact Finset.univ.filter (fun p : Σ j : T.SubCell K, T.SubFacetIdx K j ↦
        p ∈ T.internalSubFacets K)),
      ∫ y in T.subFacet K p.1 p.2, subFacetFluxIntegrand T K β u χ p y ∂μHE[d - 1] = 0 := by
  classical
  let subInt : (Σ j : T.SubCell K, T.SubFacetIdx K j) → ℝ := fun p ↦
    ∫ y in T.subFacet K p.1 p.2, subFacetFluxIntegrand T K β u χ p y ∂μHE[d - 1]
  let S_int := Finset.univ.filter (fun p : Σ j : T.SubCell K, T.SubFacetIdx K j ↦
    p ∈ T.internalSubFacets K)
  change ∑ p ∈ S_int, subInt p = 0; rw [← Finset.sum_coe_sort S_int subInt]
  have hmem_S : ∀ x : {p // p ∈ S_int}, x.1 ∈ T.internalSubFacets K :=
    fun x ↦ (Finset.mem_filter.1 x.2).2
  let swap : {p // p ∈ S_int} → {p // p ∈ S_int} := fun x ↦ ⟨T.internalPartner K x.1 (hmem_S x),
      Finset.mem_filter.2 ⟨Finset.mem_univ _, T.internalPartner_mem K x.1 (hmem_S x)⟩⟩
  have hanti : ∀ x : {p // p ∈ S_int}, subInt x.1 + subInt (swap x).1 = 0 := by
    intro x; let p := x.1; have hp : p ∈ T.internalSubFacets K := hmem_S x
    let q := T.internalPartner K p hp; change subInt p + subInt q = 0
    have hq_fac : T.subFacet K q.1 q.2 = T.subFacet K p.1 p.2 := T.internalPartner_facet_eq K p hp
    have hv_ae : vecClosureTrace β (T.subPoly K q.1) (T.isOpen_subPoly K q.1)
          (T.convex_subPoly K q.1) ((T.subPoly_subset K q.1).trans (T.cell_le K))
        =ᵐ[μHE[d - 1].restrict (T.subFacet K p.1 p.2)]
        vecClosureTrace β (T.subPoly K p.1) (T.isOpen_subPoly K p.1)
          (T.convex_subPoly K p.1) ((T.subPoly_subset K p.1).trans (T.cell_le K)) := by
      filter_upwards [ae_restrict_mem (TauCeti.measurableSet_polyhedronFacet (T.subNormal K p.1)
        (T.subOffset K p.1) p.2), T.internalSubFacet_ae_ball K p hp] with y hyF ⟨r, hr, hball, _⟩
      exact vecClosureTrace_eq_of_mem_inter_closure β _ _ _ _ _ _
        (frontier_subset_closure (by rwa [hq_fac] : y ∈ T.subFacet K q.1 q.2).1)
        (frontier_subset_closure hyF.1) (T.cell_le K (hball (Metric.mem_ball_self hr)))
    have hq_eq : subInt q = -subInt p := by
      dsimp only [subInt, subFacetFluxIntegrand]; rw [hq_fac, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [internalSubFacet_facetTrace_ae_eq T K p hp u, hv_ae] with y hy_tr hy_v
      rw [hy_tr, hy_v, T.internalPartner_normal K p hp, inner_neg_right]; ring
    linarith
  have hsum_eq : ∑ x : {p // p ∈ S_int}, subInt (swap x).1 =
      ∑ x : {p // p ∈ S_int}, subInt x.1 :=
    Equiv.sum_comp ⟨swap, swap, fun x ↦ Subtype.ext (T.internalPartner_invol K x.1 (hmem_S x)),
      fun x ↦ Subtype.ext (T.internalPartner_invol K x.1 (hmem_S x))⟩ (fun x ↦ subInt x.1)
  have h2 : ∑ x : {p // p ∈ S_int}, (subInt x.1 + subInt (swap x).1) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ hanti x
  rw [Finset.sum_add_distrib, hsum_eq] at h2; linarith

/-- **Cellwise polytopal Sobolev Gauss--Green integration by parts** for `fluxWeakDiv βK u` on
`T.cell K`, canceling all paired internal sub-facets and assembling boundary contributions over
`T.cellFaces K` against `faceVecTrace` and `cellFaceTrace`. -/
theorem setIntegral_cell_fluxWeakDiv_mul (T : PolytopalPartition d Ω) (K : T.Cell)
    (β : Fin d → W1p volume Ω ⊤) (u : W1p volume (T.cell K) 2)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : ContDiff ℝ 1 χ) :
    ∫ x in (T.cell K : Set (EuclideanSpace ℝ (Fin d))),
        fluxWeakDiv (fun i ↦ W1p.restrictL (T.cell_le K) (β i)) u x * χ x =
      -(∫ x in (T.cell K : Set (EuclideanSpace ℝ (Fin d))), W1p.value u x *
            (∑ i : Fin d, W1p.value (β i) x * fderiv ℝ χ x (EuclideanSpace.single i (1 : ℝ)))) +
        ∑ e ∈ (T.cellFaces K).attach, ∫ y in T.face e.1,
            ⟪faceVecTrace T β e.1 y, T.outNormal K e.1⟫_ℝ *
              cellFaceTrace T K e.1 u y * χ y ∂μHE[d - 1] := by
  classical
  have := nontrivialEuclid T
  let βK : Fin d → W1p volume (T.cell K) ⊤ := fun i ↦ W1p.restrictL (T.cell_le K) (β i)
  have hK_cpt := (T.cell_isBounded K).isCompact_closure
  have hfin_K : IsFiniteMeasure (volume.restrict (T.cell K : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono subset_closure).trans_lt hK_cpt.measure_lt_top⟩
  obtain ⟨Mχ, hMχ⟩ := hK_cpt.exists_bound_of_continuousOn hχ.continuous.continuousOn
  have hint_lhs : IntegrableOn (fun x ↦ fluxWeakDiv βK u x * χ x)
      (T.cell K : Set (EuclideanSpace ℝ (Fin d))) volume :=
    ((MemLp.of_bound (p := 2) hχ.continuous.aestronglyMeasurable Mχ
      ((ae_restrict_mem (T.cell K).isOpen.measurableSet).mono fun x hx ↦
        hMχ x (subset_closure hx))).integrable_mul (Lp.memLp (fluxWeakDiv βK u))).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hint_rhs : IntegrableOn (fun x ↦ W1p.value u x *
      (∑ i : Fin d, W1p.value (β i) x * fderiv ℝ χ x (EuclideanSpace.single i (1 : ℝ))))
      (T.cell K : Set (EuclideanSpace ℝ (Fin d))) volume := by
    have hterm_mem : ∀ i : Fin d, MemLp (fun x ↦
        W1p.value (β i) x * fderiv ℝ χ x (EuclideanSpace.single i (1 : ℝ))) 2
        (volume.restrict (T.cell K : Set (EuclideanSpace ℝ (Fin d)))) := by
      intro i; obtain ⟨Md, hMd⟩ := hK_cpt.exists_bound_of_continuousOn
        ((hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
      refine MemLp.of_bound (((Lp.aestronglyMeasurable (W1p.value (β i))).mono_measure
          (Measure.restrict_mono (T.cell_le K) le_rfl)).mul
        ((hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable)
        (‖W1p.value (β i)‖ * Md) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (T.cell_le K)
          (Lp.ae_norm_le_norm_top (W1p.value (β i))),
        ae_restrict_mem (T.cell K).isOpen.measurableSet] with x hβi hxK
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hβi) (hMd x (subset_closure hxK))
        (abs_nonneg _) (norm_nonneg _)
    have hsum_mem : ∀ s : Finset (Fin d), MemLp (fun x ↦ ∑ i ∈ s,
        W1p.value (β i) x * fderiv ℝ χ x (EuclideanSpace.single i (1 : ℝ))) 2
        (volume.restrict (T.cell K : Set (EuclideanSpace ℝ (Fin d)))) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact MemLp.zero
      | @insert i s hi ih => simp_rw [Finset.sum_insert hi]; exact (hterm_mem i).add ih
    exact ((hsum_mem Finset.univ).integrable_mul (Lp.memLp (W1p.value u))).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hvec_eq : ∀ (j : T.SubCell K) (y : EuclideanSpace ℝ (Fin d)),
      y ∈ closure (T.subPoly K j) →
        vecClosureTrace βK (T.subPoly K j) (T.isOpen_subPoly K j) (T.convex_subPoly K j)
          (T.subPoly_subset K j) y =
        vecClosureTrace β (T.subPoly K j) (T.isOpen_subPoly K j) (T.convex_subPoly K j)
          ((T.subPoly_subset K j).trans (T.cell_le K)) y := by
    intro j y hy
    have hsub_j : T.subPoly K j ⊆ (T.cell K : Set (EuclideanSpace ℝ (Fin d))) := by
      simpa only [← T.subPoly_def] using T.subPoly_subset K j
    refine PiLp.ext fun i ↦ ?_
    change vecClosureTrace βK (T.subPoly K j) (T.isOpen_subPoly K j) (T.convex_subPoly K j)
      hsub_j y i = _; simp only [vecClosureTrace_apply]
    refine w1pInfClosureTrace_eq_of_continuousOn (βK i) (T.isOpen_subPoly K j)
      (T.convex_subPoly K j) hsub_j
      (continuousOn_w1pInfClosureTrace (β i) (T.subPoly K j) (T.isOpen_subPoly K j)
        (T.convex_subPoly K j) ((T.subPoly_subset K j).trans (T.cell_le K))) ?_ hy
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (T.subPoly_subset K j)
        (W1p.value_restrictL_ae (T.cell_le K) (β i)),
      ae_restrict_of_ae_restrict_of_subset ((T.subPoly_subset K j).trans (T.cell_le K))
        (W1p.ae_eq_preciseRepresentative (β i)),
      ae_restrict_mem (T.isOpen_subPoly K j).measurableSet] with z hz1 hz2 hzP
    rw [hz1, hz2, w1pInfClosureTrace_eq_preciseRepresentative_of_mem (β i)
      (T.isOpen_subPoly K j) (T.convex_subPoly K j)
      ((T.subPoly_subset K j).trans (T.cell_le K)) hzP]
  have hsub_gg : ∀ j : T.SubCell K,
      ∫ x in T.subPoly K j, fluxWeakDiv βK u x * χ x = -(∫ x in T.subPoly K j, W1p.value u x *
            (∑ i : Fin d, W1p.value (β i) x * fderiv ℝ χ x (EuclideanSpace.single i (1 : ℝ)))) +
          ∑ r : T.SubFacetIdx K j,
            ∫ y in T.subFacet K j r, subFacetFluxIntegrand T K β u χ ⟨j, r⟩ y ∂μHE[d - 1] := by
    intro j; have hgg := setIntegral_openPolyhedron_fluxWeakDiv_mul
      (Ω := T.cell K) (T.subNormal_norm K j) (T.subNormal_pairwise_ne K j)
      (T.isBounded_subPoly K j) (T.subPoly_subset K j) βK u hχ
    simp only [← T.subPoly_def K j] at hgg; rw [hgg]; congr 1
    · congr 1; refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.2 fun i : Fin d ↦
        ae_restrict_of_ae_restrict_of_subset (T.subPoly_subset K j)
          (W1p.value_restrictL_ae (T.cell_le K) (β i))] with x hx
      exact congrArg (W1p.value u x * ·) (Finset.sum_congr rfl fun i _ ↦ by rw [hx i])
    · refine Finset.sum_congr rfl fun r _ ↦ setIntegral_congr_fun
        (TauCeti.measurableSet_polyhedronFacet (T.subNormal K j) (T.subOffset K j) r) fun y hy ↦ ?_
      simp only [subFacetFluxIntegrand]; rw [hvec_eq j y (frontier_subset_closure hy.1)]
  have hint_subTerm : ∀ p : Σ j : T.SubCell K, T.SubFacetIdx K j,
      IntegrableOn (subFacetFluxIntegrand T K β u χ p) (T.subFacet K p.1 p.2) μHE[d - 1] := by
    intro p; have hp_meas := TauCeti.measurableSet_polyhedronFacet
      (T.subNormal K p.1) (T.subOffset K p.1) p.2
    have hfin_p : IsFiniteMeasure (μHE[d - 1].restrict (T.subFacet K p.1 p.2)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact T.subFacet_hausdorff_lt_top K p.1 p.2⟩
    let vt := vecClosureTrace β (T.subPoly K p.1) (T.isOpen_subPoly K p.1)
      (T.convex_subPoly K p.1) ((T.subPoly_subset K p.1).trans (T.cell_le K))
    have hsub_cl : T.subFacet K p.1 p.2 ⊆ closure (T.subPoly K p.1) :=
      fun _ hy ↦ frontier_subset_closure hy.1
    have hbdd_coeff : MemLp (fun y ↦ ⟪vt y, T.subNormal K p.1 p.2⟫_ℝ * χ y) 2
        (μHE[d - 1].restrict (T.subFacet K p.1 p.2)) := by
      refine MemLp.of_bound (p := 2) (((continuous_id.inner continuous_const).comp_continuousOn
        ((continuousOn_vecClosureTrace β (T.subPoly K p.1) (T.isOpen_subPoly K p.1)
          (T.convex_subPoly K p.1) ((T.subPoly_subset K p.1).trans (T.cell_le K))).mono
          hsub_cl)).mul hχ.continuous.continuousOn |>.aestronglyMeasurable hp_meas)
        (vecLInfNorm β * Mχ) ?_
      filter_upwards [ae_restrict_mem hp_meas] with y hy
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul ?_ (hMχ y (closure_mono (T.subPoly_subset K p.1) (hsub_cl hy)))
        (abs_nonneg _) (vecLInfNorm_nonneg β)
      calc |⟪vt y, T.subNormal K p.1 p.2⟫_ℝ|
          ≤ ‖vt y‖ * ‖T.subNormal K p.1 p.2‖ := abs_real_inner_le_norm _ _
        _ = ‖vt y‖ := by rw [T.subNormal_norm K p.1 p.2, mul_one]
        _ ≤ vecLInfNorm β := norm_vecClosureTrace_le β _ _ _ (hsub_cl hy)
    have htr_mem : MemLp (W1p.polyhedronFacetTrace (by simp) (T.isBounded_subPoly K p.1) p.2
        (W1p.restrictL (T.subPoly_subset K p.1) u)) 2
        (μHE[d - 1].restrict (T.subFacet K p.1 p.2)) := by
      simpa only [finrank_euclideanSpace_fin, ← T.subFacet_def] using
        Lp.memLp (W1p.polyhedronFacetTrace (by simp) (T.isBounded_subPoly K p.1) p.2
          (W1p.restrictL (T.subPoly_subset K p.1) u))
    exact (hbdd_coeff.integrable_mul htr_mem).congr
      (Eventually.of_forall fun y ↦ by dsimp only [Pi.mul_apply, subFacetFluxIntegrand, vt]; ring)
  rw [T.sum_setIntegral_subPoly_eq K hint_lhs, T.sum_setIntegral_subPoly_eq K hint_rhs]
  simp_rw [hsub_gg]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_sigma', Finset.univ_sigma_univ,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p ↦ p ∈ T.internalSubFacets K),
    sum_intSubFacets_eq_zero T K β u χ, zero_add]
  exact congrArg _ (sum_extSubFacets_eq_sum_cellFaces T K β u hint_subTerm)

private lemma setIntegral_polyhedronFacet_sq_le_of_ball_subset
    [Nontrivial (EuclideanSpace ℝ (Fin d))] {κ : Type*} [Fintype κ]
    {ν : κ → EuclideanSpace ℝ (Fin d)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) {c : κ → ℝ}
    (hbdd : Bornology.IsBounded (TauCeti.openPolyhedron ν c))
    {x₀ : EuclideanSpace ℝ (Fin d)} {ρ₀ hK : ℝ} (hρ₀ : 0 < ρ₀) (hhK : 0 < hK)
    (hball : Metric.ball x₀ (ρ₀ * hK) ⊆ TauCeti.openPolyhedron ν c)
    (hdiam : ∀ x ∈ closure (TauCeti.openPolyhedron ν c), ‖x - x₀‖ ≤ hK)
    (w : W1p volume (openPolyhedronOpens ν c) 2) :
    ∑ i : κ, ‖W1p.polyhedronFacetTrace (by simp) hbdd i w‖ ^ 2 ≤
      (((d : ℝ) + 1) / ρ₀) * (hK⁻¹ * ‖W1p.value w‖ ^ 2 + hK * ‖W1p.gradient w‖ ^ 2) := by
  let P := openPolyhedronOpens ν c
  have hsupport : ∀ (i : κ) (x : EuclideanSpace ℝ (Fin d)),
      x ∈ TauCeti.polyhedronFacet ν c i → ρ₀ * hK ≤ ⟪x - x₀, ν i⟫_ℝ := by
    intro i x hx; rw [inner_sub_left, hx.2]
    have hle : ∀ r : ℝ, 0 < r → r < ρ₀ * hK → r ≤ c i - ⟪x₀, ν i⟫_ℝ := by
      intro r hr hr_lt
      have hz_lt : ⟪x₀ + r • ν i, ν i⟫_ℝ < c i := hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hr.le, hν i, mul_one]; exact hr_lt) i
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν i] at hz_lt; linarith
    by_contra hlt; push Not at hlt
    by_cases hnonpos : c i - ⟪x₀, ν i⟫_ℝ ≤ 0
    · linarith [hle ((ρ₀ * hK) / 2) (by positivity) (half_lt_self (mul_pos hρ₀ hhK))]
    · push Not at hnonpos; set r := (c i - ⟪x₀, ν i⟫_ℝ + ρ₀ * hK) / 2
      have hr_le := hle r (by dsimp only [r]; linarith) (by dsimp only [r]; linarith)
      dsimp only [r] at hr_le; linarith
  let tr := W1p.polyhedronFacetTrace (F := EuclideanSpace ℝ (Fin d)) (p := 2) (by simp) hbdd
  have htest : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ),
      ∑ i : κ, ‖tr i (W1p.restrictL (le_top : P ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ))‖ ^ 2 ≤
      (((d : ℝ) + 1) / ρ₀) * (hK⁻¹ * ‖W1p.value (W1p.restrictL (le_top : P ≤ ⊤)
          (W1p.ofTestFunctionₗ volume ⊤ 2 φ))‖ ^ 2 +
         hK * ‖W1p.gradient (W1p.restrictL (le_top : P ≤ ⊤)
          (W1p.ofTestFunctionₗ volume ⊤ 2 φ))‖ ^ 2) := by
    intro φ; set wφ := W1p.restrictL (le_top : P ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
    have hval_φ : W1p.value wφ =ᵐ[volume.restrict (TauCeti.openPolyhedron ν c)] (φ : _ → ℝ) :=
      W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2) (le_top : P ≤ ⊤) φ
    have hgrad_φ : W1p.gradient wφ =ᵐ[volume.restrict (TauCeti.openPolyhedron ν c)]
        ∇ (φ : _ → ℝ) :=
      (W1p.gradient_restrictL_ae (le_top : P ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)).trans
        (ae_restrict_of_ae_restrict_of_subset (subset_univ _) (by
          rw [W1p.gradient_ofTestFunctionₗ];
          exact gradientTestFunctionLp_apply_ae (mu := volume) 2 φ))
    let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ (φ x ^ 2) • (x - x₀)
    have hφ_c1 : ContDiff ℝ 1 (φ : EuclideanSpace ℝ (Fin d) → ℝ) := φ.contDiff.of_le (by simp)
    have hΦ_c1 : ContDiff ℝ 1 Φ := (hφ_c1.pow 2).smul (contDiff_id.sub contDiff_const)
    have hgg := TauCeti.setIntegral_openPolyhedron_trace_fderiv hν hdist c hbdd hΦ_c1
    let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
    have hdiv_eq : ∀ x : EuclideanSpace ℝ (Fin d), LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
        (d : ℝ) * φ x ^ 2 + 2 * φ x * ⟪∇ (φ : _ → ℝ) x, x - x₀⟫_ℝ := by
      intro x
      have hd_sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ φ y ^ 2)
          ((2 * φ x) • fderiv ℝ (φ : _ → ℝ) x) x := by
        simpa [Nat.cast_ofNat] using (hφ_c1.differentiable one_ne_zero x).hasFDerivAt.pow 2
      have hdΦ : HasFDerivAt Φ ((φ x ^ 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
          ((2 * φ x) • fderiv ℝ (φ : _ → ℝ) x).smulRight (x - x₀)) x :=
        hd_sq.smul ((hasFDerivAt_id x).sub_const x₀)
      rw [hdΦ.fderiv, ContinuousLinearMap.toLinearMap_add, map_add]
      have h1 : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (((φ x ^ 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :
            EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
            EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = (d : ℝ) * φ x ^ 2 := by
        change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) ((φ x ^ 2) • LinearMap.id) = _
        rw [map_smul, LinearMap.trace_id, finrank_euclideanSpace_fin, smul_eq_mul, mul_comm]
      have h2 : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          ((((2 * φ x) • fderiv ℝ (φ : _ → ℝ) x).smulRight (x - x₀) :
            EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
            EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
          2 * φ x * ⟪∇ (φ : _ → ℝ) x, x - x₀⟫_ℝ := by
        rw [(hφ_c1.differentiable one_ne_zero x).hasGradientAt.hasFDerivAt.fderiv,
          LinearMap.trace_eq_sum_inner _ b]
        simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
          smul_apply, toDual_apply_apply, smul_eq_mul, inner_smul_right, mul_assoc]
        rw [← Finset.mul_sum, ← Finset.mul_sum, b.sum_inner_mul_inner, ← mul_assoc]
      rw [h1, h2]
    have hK_cpt := hbdd.isCompact_closure
    have hg_cont : Continuous (∇ (φ : _ → ℝ)) :=
      (toDual ℝ _).symm.continuous.comp (hφ_c1.continuous_fderiv one_ne_zero)
    have hint_φ2 : IntegrableOn (fun x ↦ φ x ^ 2) (TauCeti.openPolyhedron ν c) volume :=
      (φ.continuous.pow 2).continuousOn.integrableOn_compact hK_cpt |>.mono_set subset_closure
    have hint_g2 : IntegrableOn (fun x ↦ ‖∇ (φ : _ → ℝ) x‖ ^ 2)
        (TauCeti.openPolyhedron ν c) volume :=
      (hg_cont.norm.pow 2).continuousOn.integrableOn_compact hK_cpt |>.mono_set subset_closure
    have hbulk_le : ∫ x in TauCeti.openPolyhedron ν c,
            LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
              (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≤
          ((d : ℝ) + 1) * (∫ x in TauCeti.openPolyhedron ν c, φ x ^ 2) +
            hK ^ 2 * (∫ x in TauCeti.openPolyhedron ν c, ‖∇ (φ : _ → ℝ) x‖ ^ 2) := by
      simp_rw [hdiv_eq]; rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hint_φ2.const_mul _) (hint_g2.const_mul _)]
      refine setIntegral_mono_on
        ((by fun_prop : Continuous fun x ↦
            (d : ℝ) * φ x ^ 2 + 2 * φ x * ⟪∇ (φ : _ → ℝ) x, x - x₀⟫_ℝ).continuousOn
          |>.integrableOn_compact hK_cpt |>.mono_set subset_closure)
        ((hint_φ2.const_mul _).add (hint_g2.const_mul _))
        (TauCeti.isOpen_openPolyhedron ν c).measurableSet fun x hx ↦ ?_
      have h1 : |⟪∇ (φ : _ → ℝ) x, x - x₀⟫_ℝ| ≤ ‖∇ (φ : _ → ℝ) x‖ * hK :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hdiam x (subset_closure hx)) (norm_nonneg _))
      have hcs : |2 * φ x * ⟪∇ (φ : _ → ℝ) x, x - x₀⟫_ℝ| ≤
          φ x ^ 2 + hK ^ 2 * ‖∇ (φ : _ → ℝ) x‖ ^ 2 := by
        have h2 : |2 * φ x * ⟪∇ (φ : _ → ℝ) x, x - x₀⟫_ℝ| ≤
            2 * |φ x| * (‖∇ (φ : _ → ℝ) x‖ * hK) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
        nlinarith [sq_abs (φ x), sq_nonneg (|φ x| - hK * ‖∇ (φ : _ → ℝ) x‖)]
      linarith [le_abs_self (2 * φ x * ⟪∇ (φ : _ → ℝ) x, x - x₀⟫_ℝ)]
    have hbdry_ge : (ρ₀ * hK) * ∑ i : κ, ‖tr i wφ‖ ^ 2 ≤
        ∑ i : κ, ∫ x in TauCeti.polyhedronFacet ν c i,
          ⟪Φ x, ν i⟫_ℝ ∂μHE[finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Lp.integral_norm_sq_eq_norm_sq, ← integral_const_mul]
      simp only [finrank_euclideanSpace_fin]
      have htr_i : tr i wφ =ᵐ[μHE[d - 1].restrict (TauCeti.polyhedronFacet ν c i)] (φ : _ → ℝ) := by
        simpa only [finrank_euclideanSpace_fin] using
          W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (by simp) hbdd i
            φ.continuous.continuousOn hval_φ
      have hfin_Fi : IsFiniteMeasure (μHE[d - 1].restrict (TauCeti.polyhedronFacet ν c i)) :=
        ⟨by rw [Measure.restrict_apply_univ]; simpa only [finrank_euclideanSpace_fin] using
              TauCeti.euclideanHausdorffMeasure_polyhedronFacet_lt_top hν c hbdd i⟩
      have hFi_cpt : IsCompact (TauCeti.polyhedronFacet ν c i) :=
        Metric.isCompact_of_isClosed_isBounded (TauCeti.isClosed_polyhedronFacet ν c i)
          (hbdd.closure.subset (inter_subset_left.trans frontier_subset_closure))
      have hint_cont_i : ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, Continuous f →
          IntegrableOn f (TauCeti.polyhedronFacet ν c i) μHE[d - 1] := by
        intro f hf; obtain ⟨Mf, hMf⟩ := hFi_cpt.exists_bound_of_continuousOn hf.continuousOn
        exact memLp_one_iff_integrable.1 (MemLp.of_bound (p := 1) hf.aestronglyMeasurable Mf
          ((ae_restrict_mem (TauCeti.measurableSet_polyhedronFacet ν c i)).mono fun x hx ↦
            hMf x hx))
      have hint_lhs_i : IntegrableOn (fun x ↦ (ρ₀ * hK) * ‖tr i wφ x‖ ^ 2)
          (TauCeti.polyhedronFacet ν c i) μHE[d - 1] :=
        (hint_cont_i (by fun_prop : Continuous fun x ↦ (ρ₀ * hK) * φ x ^ 2)).congr_fun_ae
          (htr_i.mono fun x hx ↦ by dsimp only; rw [hx, Real.norm_eq_abs, sq_abs])
      refine setIntegral_mono_ae_restrict hint_lhs_i
        (hint_cont_i (hΦ_c1.continuous.inner continuous_const)) ?_
      filter_upwards [htr_i,
        ae_restrict_mem (TauCeti.measurableSet_polyhedronFacet ν c i)] with x hx hxF
      rw [hx, Real.norm_eq_abs, sq_abs]; simp only [Φ, real_inner_smul_left]
      have hsup := hsupport i x hxF; nlinarith [sq_nonneg (φ x)]
    have hval_norm : ∫ x in TauCeti.openPolyhedron ν c, φ x ^ 2 = ‖W1p.value wφ‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae
        (hval_φ.mono fun x hx ↦ by dsimp only; rw [hx, Real.norm_eq_abs, sq_abs])
    have hgrad_norm : ∫ x in TauCeti.openPolyhedron ν c, ‖∇ (φ : _ → ℝ) x‖ ^ 2 =
        ‖W1p.gradient wφ‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae (hgrad_φ.mono fun x hx ↦ by dsimp only; rw [hx])
    have hcomb : (ρ₀ * hK) * ∑ i : κ, ‖tr i wφ‖ ^ 2 ≤
        ((d : ℝ) + 1) * ‖W1p.value wφ‖ ^ 2 + hK ^ 2 * ‖W1p.gradient wφ‖ ^ 2 := by
      rw [hgg, hval_norm, hgrad_norm] at hbulk_le; exact hbdry_ge.trans hbulk_le
    rw [← mul_le_mul_iff_right₀ (mul_pos hρ₀ hhK)]
    have hid : (ρ₀ * hK) * ((((d : ℝ) + 1) / ρ₀) *
          (hK⁻¹ * ‖W1p.value wφ‖ ^ 2 + hK * ‖W1p.gradient wφ‖ ^ 2)) =
        ((d : ℝ) + 1) * ‖W1p.value wφ‖ ^ 2 + ((d : ℝ) + 1) * (hK ^ 2 * ‖W1p.gradient wφ‖ ^ 2) := by
      field_simp [hρ₀.ne', hhK.ne']
    have hge : 1 * (hK ^ 2 * ‖W1p.gradient wφ‖ ^ 2) ≤
        ((d : ℝ) + 1) * (hK ^ 2 * ‖W1p.gradient wφ‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by positivity)
    refine hcomb.trans ?_; rw [hid]; linarith
  have hd := W1p.denseRange_restrictL_ofTestFunctionₗ_openPolyhedron
    (F := EuclideanSpace ℝ (Fin d)) (p := 2) (by simp) hbdd (ν := ν) (c := c)
  have hcont_lhs : Continuous fun z : W1p volume P 2 ↦ ∑ i : κ, ‖tr i z‖ ^ 2 := by fun_prop
  have hcont_rhs : Continuous fun z : W1p volume P 2 ↦
      (((d : ℝ) + 1) / ρ₀) * (hK⁻¹ * ‖W1p.value z‖ ^ 2 + hK * ‖W1p.gradient z‖ ^ 2) := by
    have h1 : Continuous fun z : W1p volume P 2 ↦ ‖W1p.value z‖ := by
      simpa only [W1p.valueL_apply] using
        (W1p.valueL (mu := volume) (Omega := P) (p := 2)).continuous.norm
    have h2 : Continuous fun z : W1p volume P 2 ↦ ‖W1p.gradient z‖ := by
      simpa only [W1p.gradientL_apply] using
        (W1p.gradientL (mu := volume) (Omega := P) (p := 2)).continuous.norm
    fun_prop
  exact DenseRange.induction_on hd w (isClosed_le hcont_lhs hcont_rhs) htest

private lemma norm_restrictL_two_le {U V : Opens (EuclideanSpace ℝ (Fin d))} (hU : U ≤ V)
    (u : W1p volume V 2) :
    ‖W1p.value (W1p.restrictL hU u)‖ ≤ ‖W1p.value u‖ ∧
      ‖W1p.gradient (W1p.restrictL hU u)‖ ≤ ‖W1p.gradient u‖ := by
  have hle : volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))) ≤
      (1 : ℝ≥0∞) • volume.restrict (V : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [one_smul]; exact Measure.restrict_mono hU le_rfl
  refine ⟨?_, ?_⟩
  · rw [W1p.value_restrictL]
    simpa using (ContinuousLinearMap.le_opNorm _ (W1p.value u)).trans
      (mul_le_of_le_one_left (norm_nonneg _)
        (by simpa using Lp.norm_LpToLpOfMeasureLeSMul_le (p := 2) (c := 1) ENNReal.one_ne_top hle))
  · rw [W1p.gradient_restrictL]
    simpa using (ContinuousLinearMap.le_opNorm _ (W1p.gradient u)).trans
      (mul_le_of_le_one_left (norm_nonneg _)
        (by simpa using Lp.norm_LpToLpOfMeasureLeSMul_le (p := 2) (c := 1) ENNReal.one_ne_top hle))

/-- **Uniform scaled cell-to-face trace inequality**: for `d ≥ 1` and `(N_sub, ρ₀)`-shape-regular
`T`, there exists `C_tr > 0` depending only on `(d, N_sub, ρ₀)` such that for all `K : T.Cell`,
`e : T.Face`, and `u : W1p volume (T.cell K) 2`, the `L²` trace norm squared on `T.face e`
is bounded by `C_tr * ((T.cellDiam K)⁻¹ * ‖W1p.value u‖ ^ 2 + T.cellDiam K * ‖W1p.gradient u‖ ^ 2)`.
-/
theorem exists_cellFaceTrace_scaled_bound (d N_sub : ℕ) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ C_tr > 0, ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))} (T : PolytopalPartition d Ω),
      T.IsShapeRegular N_sub ρ₀ → ∀ (K : T.Cell) (e : T.Face)
        (u : W1p volume (T.cell K) 2),
        ‖cellFaceTrace T K e u‖ ^ 2 ≤
          C_tr * ((T.cellDiam K)⁻¹ * ‖W1p.value u‖ ^ 2 + T.cellDiam K * ‖W1p.gradient u‖ ^ 2) := by
  refine ⟨(((N_sub : ℝ) ^ 2 + 1) * ((N_sub : ℝ) + 1) * ((d : ℝ) + 1)) / ρ₀,
    by positivity, fun {Ω} T hreg K e u ↦ ?_⟩
  have := nontrivialEuclid T
  obtain ⟨-, -, hcard_sub, -, hcard_fac, hball_sub, -⟩ := (T.isShapeRegular_iff).1 hreg
  have hdiam_pos : 0 < T.cellDiam K := T.cellDiam_pos K; let Sp := extSubFacetsOnFace T K e
  let E := (T.cellDiam K)⁻¹ * ‖W1p.value u‖ ^ 2 + T.cellDiam K * ‖W1p.gradient u‖ ^ 2
  let subTr := fun (j : T.SubCell K) (i : T.SubFacetIdx K j) ↦
    W1p.polyhedronFacetTrace (by simp) (T.isBounded_subPoly K j) i
      (W1p.restrictL (T.subPoly_subset K j) u)
  have hSp_card : (Sp.card : ℝ) ≤ (N_sub : ℝ) ^ 2 + 1 := by
    have hnat : (Sp.card : ℝ) ≤ ((N_sub * N_sub : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_le_univ Sp).trans (by
        rw [Fintype.card_sigma]; exact (Finset.sum_le_sum fun j _ ↦ hcard_fac K j).trans
          (by simpa using Nat.mul_le_mul_right N_sub (hcard_sub K)))
    push_cast at hnat; linarith
  have hpiece_norm : ∀ p : Σ j : T.SubCell K, T.SubFacetIdx K j,
      ‖subFacetCellTraceL T K e p u‖ ^ 2 ≤ ‖subTr p.1 p.2‖ ^ 2 := fun p ↦
    pow_le_pow_left₀ (norm_nonneg _) (by
      rw [show subFacetCellTraceL T K e p u = extendByZeroLpₗᵢ ℝ μHE[d - 1]
        (measurableSet_face_inter_subFacet T K e p).nullMeasurableSet inter_subset_left
        (restrictSubFacetToPieceL T K e p (subTr p.1 p.2)) from rfl, LinearIsometry.norm_map]
      exact norm_restrictSubFacetToPieceL_le T K e p _) 2
  have hsub_bound : ∀ j : T.SubCell K, ∑ i : T.SubFacetIdx K j, ‖subTr j i‖ ^ 2 ≤
      (((d : ℝ) + 1) / ρ₀) * E := fun j ↦ by
    obtain ⟨x₀, hx₀⟩ := hball_sub K j
    obtain ⟨hval_le, hgrad_le⟩ := norm_restrictL_two_le
      (show T.subPolyOpens K j ≤ T.cell K from T.subPoly_subset K j) u
    exact (setIntegral_polyhedronFacet_sq_le_of_ball_subset (T.subNormal_norm K j)
      (T.subNormal_pairwise_ne K j) (T.isBounded_subPoly K j) hρ₀ hdiam_pos hx₀ (fun x hx ↦ by
        rw [← dist_eq_norm, T.cellDiam_def, ← Metric.diam_closure]
        exact Metric.dist_le_diam_of_mem (T.cell_isBounded K).closure
          (closure_mono (T.subPoly_subset K j) hx) (closure_mono (T.subPoly_subset K j)
            (subset_closure (hx₀ (Metric.mem_ball_self (mul_pos hρ₀ hdiam_pos))))))
      (W1p.restrictL (T.subPoly_subset K j) u)).trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hval_le 2)
        (inv_nonneg.2 hdiam_pos.le))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hgrad_le 2) hdiam_pos.le))
      (by positivity))
  have hcs : ‖cellFaceTrace T K e u‖ ^ 2 ≤
      (Sp.card : ℝ) * ∑ p ∈ Sp, ‖subFacetCellTraceL T K e p u‖ ^ 2 := by
    dsimp only [cellFaceTrace]; rw [sum_apply]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Sp _) 2).trans sq_sum_le_card_mul_sum_sq
  have hsum_all : ∑ p ∈ Sp, ‖subFacetCellTraceL T K e p u‖ ^ 2 ≤
      ((N_sub : ℝ) + 1) * (((d : ℝ) + 1) / ρ₀) * E := by
    have h0 : (Fintype.card (T.SubCell K) : ℝ) ≤ (N_sub : ℝ) := by exact_mod_cast hcard_sub K
    calc ∑ p ∈ Sp, ‖subFacetCellTraceL T K e p u‖ ^ 2
        ≤ ∑ p : Σ j : T.SubCell K, T.SubFacetIdx K j, ‖subTr p.1 p.2‖ ^ 2 :=
          (Finset.sum_le_sum fun p _ ↦ hpiece_norm p).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Sp) fun _ _ _ ↦ sq_nonneg _)
      _ = ∑ j : T.SubCell K, ∑ i : T.SubFacetIdx K j, ‖subTr j i‖ ^ 2 := by
          rw [← Finset.univ_sigma_univ, Finset.sum_sigma']
      _ ≤ (Fintype.card (T.SubCell K) : ℝ) * (((d : ℝ) + 1) / ρ₀) * E :=
          (Finset.sum_le_sum fun j _ ↦ hsub_bound j).trans_eq (by simp [mul_assoc])
      _ ≤ ((N_sub : ℝ) + 1) * (((d : ℝ) + 1) / ρ₀) * E := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
  exact hcs.trans ((mul_le_mul hSp_card hsum_all (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (by positivity)).trans_eq (by ring))

end CellGaussGreenAndScaledTrace

end WeakGalerkin
