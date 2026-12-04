/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteVolume.TPFA.DiscreteSobolev

import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Spatial Translation Equicontinuity on Admissible TPFA Meshes

Develops the Eymard--Gallouët--Herbin (`[EGH00, Lemma 9.3]`) spatial $L^2$ and $L^1$ translation
equicontinuity estimates on $d$-dimensional admissible TPFA polyhedral finite-volume meshes
(`PaperLib.NumericalAnalysis.TPFA.AdmissibleMesh`), both globally on $\Omega$ and locally on adapted
subdomains $\Omega_i$:

* Swept-face prism sets (`faceSweep`) and their exact $d$-dimensional Lebesgue volume formula
  $\mathrm{vol}(S_\sigma(\xi)) = |\langle \xi, \nu_\sigma \rangle|\, m_\sigma$
  (`volume_real_faceSweep`).
* Segment-crossing face decomposition and telescoping along generic segments inside $\Omega$,
  yielding sharp global and subdomain $L^2$ translation bounds with constant
  $|\xi|(|\xi| + 2\,\mathrm{size}_{\mathcal{T}})$ independent of both ambient dimension $d$ and
  mesh regularity (`setIntegral_sq_cellInterp_add_sub_le`,
  `setIntegral_sq_cellInterp_add_sub_le_subDiscrete`).
* $L^1$ translation bounds on compact subsets via Cauchy--Schwarz
  (`setIntegral_abs_cellInterp_add_sub_le`, `setIntegral_abs_cellInterp_add_sub_le_subDiscrete`).

## Main declarations

* `PaperLib.NumericalAnalysis.TPFA.AdmissibleMesh.faceSweep`,
  `AdmissibleMesh.volume_real_faceSweep`
* `PaperLib.NumericalAnalysis.TPFA.AdmissibleMesh.setIntegral_sq_cellInterp_add_sub_le`,
  `AdmissibleMesh.setIntegral_sq_cellInterp_add_sub_le_subDiscrete`,
  `AdmissibleMesh.setIntegral_abs_cellInterp_add_sub_le`,
  `AdmissibleMesh.setIntegral_abs_cellInterp_add_sub_le_subDiscrete`
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.NumericalAnalysis.TPFA

namespace AdmissibleMesh

section SpatialTranslation

variable {d : ℕ} {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))} (M : AdmissibleMesh d Ω ΓD ΓN)

private lemma volume_frontier_cell_eq_zero'' (K : M.Cell) :
    volume (frontier (M.cell K)) = 0 := by
  rw [M.frontier_cell_eq K]
  refine (measure_biUnion_null_iff (M.cellFaces K).countable_toSet).2 fun σ _ ↦ ?_
  refine measure_mono_null (M.face_subset_hyperplane σ) ?_
  have hm : MeasurableSet
      {x : EuclideanSpace ℝ (Fin d) | ⟪x, M.faceNormal σ⟫ = M.faceOffset σ} :=
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
  rw [TauCeti.volume_eq_lintegral_volume_hyperplaneSection (M.faceNormal σ) (M.faceNormal_norm σ)
    hm.nullMeasurableSet]
  have hae : ∀ᵐ t : ℝ ∂volume, t ≠ M.faceOffset σ := by
    rw [ae_iff]; simp only [not_ne_iff, ofPred_eq_eq_singleton, Real.volume_singleton]
  refine (lintegral_congr_ae <| hae.mono fun t ht ↦ ?_).trans lintegral_zero
  have h0 : {y : (ℝ ∙ M.faceNormal σ)ᗮ |
      (y : EuclideanSpace ℝ (Fin d)) + t • M.faceNormal σ ∈
        {x | ⟪x, M.faceNormal σ⟫ = M.faceOffset σ}} = ∅ := by
    ext y; simp [inner_add_left, real_inner_smul_left, M.faceNormal_norm σ,
      Submodule.mem_orthogonal_singleton_iff_inner_left.1 y.2, ht]
  change volume _ = 0; rw [h0, measure_empty]

/-- Segment-crossing sweep set $S_\sigma(\xi) = \{x \in \mathbb{R}^d \mid \exists s \in [0, 1],\;
x + s \xi \in \sigma\}$ of face `σ` along displacement `ξ`. -/
@[expose]
def faceSweep (σ : M.Face) (ξ : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∃ s ∈ Icc (0 : ℝ) 1, x + s • ξ ∈ M.face σ}

theorem faceSweep_def (σ : M.Face) (ξ : EuclideanSpace ℝ (Fin d)) :
    M.faceSweep σ ξ = {x | ∃ s ∈ Icc (0 : ℝ) 1, x + s • ξ ∈ M.face σ} := rfl

private lemma isCompact_prism (S : Set (EuclideanSpace ℝ (Fin d))) (hS : IsCompact S)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    IsCompact {x | ∃ s ∈ Icc (0 : ℝ) 1, x + s • ξ ∈ S} := by
  have heq : {x | ∃ s ∈ Icc (0 : ℝ) 1, x + s • ξ ∈ S} =
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.2 - p.1 • ξ) '' (Icc (0 : ℝ) 1 ×ˢ S) := by
    ext x; constructor
    · rintro ⟨s, hs, hx⟩
      exact ⟨(s, x + s • ξ), ⟨hs, hx⟩, by simp⟩
    · rintro ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩
      exact ⟨s, hs, by simpa using hy⟩
  rw [heq]
  exact (isCompact_Icc.prod hS).image (by fun_prop)

private lemma isCompact_faceSweep (σ : M.Face) (ξ : EuclideanSpace ℝ (Fin d)) :
    IsCompact (M.faceSweep σ ξ) :=
  isCompact_prism (M.face σ) (M.isCompact_face σ) ξ

private lemma measurableSet_faceSweep (σ : M.Face) (ξ : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (M.faceSweep σ ξ) :=
  (isCompact_faceSweep M σ ξ).measurableSet

/-- Exact $d$-dimensional Lebesgue measure of the prism `{x | ∃ s ∈ [0, 1], x + s • ξ ∈ S}`
swept by a compact subset `S` of the hyperplane `{y | ⟪y, ν⟫ = c}` (`‖ν‖ = 1`):
`volume (prism S ξ) = ENNReal.ofReal |⟪ξ, ν⟫| * μHE[d - 1] S`. -/
private lemma volume_prism_hyperplane {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1) {c : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_comp : IsCompact S)
    (hS_sub : S ⊆ {y | ⟪y, ν⟫ = c}) (ξ : EuclideanSpace ℝ (Fin d)) :
    volume {x | ∃ s ∈ Icc (0 : ℝ) 1, x + s • ξ ∈ S} =
      ENNReal.ofReal |⟪ξ, ν⟫| * μHE[d - 1] S := by
  set P := {x : EuclideanSpace ℝ (Fin d) | ∃ s ∈ Icc (0 : ℝ) 1, x + s • ξ ∈ S}
  have hP_meas : MeasurableSet P := (isCompact_prism S hS_comp ξ).measurableSet
  rw [TauCeti.volume_eq_lintegral_volume_hyperplaneSection ν hν hP_meas.nullMeasurableSet]
  set α := ⟪ξ, ν⟫
  by_cases hα : α = 0
  · rw [hα, abs_zero, ENNReal.ofReal_zero, zero_mul]
    have hae : ∀ᵐ t : ℝ ∂volume, t ≠ c := by
      rw [ae_iff]; simp only [not_ne_iff, ofPred_eq_eq_singleton, Real.volume_singleton]
    refine (lintegral_congr_ae <| hae.mono fun t ht ↦ ?_).trans lintegral_zero
    have h0 : {w : (ℝ ∙ ν)ᗮ | (w : EuclideanSpace ℝ (Fin d)) + t • ν ∈ P} = ∅ := by
      ext w; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨s, _, hmem⟩
      have h1 := (hS_sub hmem).out
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hν, Submodule.mem_orthogonal_singleton_iff_inner_left.1 w.2,
        show ⟪ξ, ν⟫ = 0 from hα] at h1
      exact ht (by linarith)
    change volume _ = 0; rw [h0, measure_empty]
  · have horth {v : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hvr : ⟪v, ν⟫ = r) :
        v - r • ν ∈ (ℝ ∙ ν)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hν, hvr]; ring
    let ξ_perp : (ℝ ∙ ν)ᗮ := ⟨ξ - α • ν, horth rfl⟩
    let A : Set (ℝ ∙ ν)ᗮ := {u | (u : EuclideanSpace ℝ (Fin d)) + c • ν ∈ S}
    have hA_vol : volume A = μHE[d - 1] S := by
      have hmap := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ S)
        (TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hν c)
      rw [finrank_euclideanSpace_fin, Measure.restrict_apply hS_comp.measurableSet,
        inter_eq_left.2 hS_sub,
        Measure.map_apply (TauCeti.isometry_smul_add_coe c).continuous.measurable
          hS_comp.measurableSet,
        show (fun u : (ℝ ∙ ν)ᗮ ↦ c • ν + (u : EuclideanSpace ℝ (Fin d))) ⁻¹' S = A by
          ext; simp [A, add_comm]] at hmap
      exact hmap.symm
    let J : Set ℝ := Icc (min (c - α) c) (max (c - α) c)
    have hJ_mem (t : ℝ) : t ∈ J ↔ (c - t) / α ∈ Icc (0 : ℝ) 1 := by
      simp only [J, mem_Icc]
      rcases lt_or_gt_of_ne hα with hneg | hpos
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        constructor
        · intro ⟨ht1, ht2⟩
          refine ⟨div_nonneg_of_nonpos (by linarith) hneg.le, ?_⟩
          rw [div_le_iff_of_neg hneg]; linarith
        · intro ⟨hs0, hs1⟩
          have h1 : c - t ≤ 0 := by
            by_contra hgt; push Not at hgt
            linarith [div_neg_of_pos_of_neg hgt hneg]
          have h2 : α ≤ c - t := by rwa [div_le_iff_of_neg hneg, one_mul] at hs1
          exact ⟨by linarith, by linarith⟩
      · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        constructor
        · intro ⟨ht1, ht2⟩
          exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith)⟩
        · intro ⟨hs0, hs1⟩
          have h1 : 0 ≤ c - t := ((div_nonneg_iff.1 hs0).resolve_right
            fun h ↦ absurd h.2 (not_le.2 hpos)).1
          have h2 : c - t ≤ α := by rwa [div_le_one hpos] at hs1
          exact ⟨by linarith, by linarith⟩
    have hsec (t : ℝ) :
        volume {w : (ℝ ∙ ν)ᗮ | (w : EuclideanSpace ℝ (Fin d)) + t • ν ∈ P} =
          J.indicator (fun _ ↦ μHE[d - 1] S) t := by
      by_cases ht : t ∈ J
      · rw [indicator_of_mem ht]
        set s₀ := (c - t) / α
        have hs₀ : s₀ ∈ Icc (0 : ℝ) 1 := (hJ_mem t).1 ht
        have hts : t + s₀ * α = c := by dsimp [s₀]; rw [div_mul_cancel₀ _ hα]; ring
        have hset : {w : (ℝ ∙ ν)ᗮ | (w : EuclideanSpace ℝ (Fin d)) + t • ν ∈ P} =
            (fun w : (ℝ ∙ ν)ᗮ ↦ s₀ • ξ_perp + w) ⁻¹' A := by
          ext w; simp only [mem_ofPred_eq, mem_preimage, A]
          constructor
          · rintro ⟨s, hs, hmem⟩
            have h1 := (hS_sub hmem).out
            rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
              real_inner_self_eq_norm_sq, hν,
              Submodule.mem_orthogonal_singleton_iff_inner_left.1 w.2] at h1
            have hss : s = s₀ := by
              dsimp [s₀]; rw [eq_div_iff hα]; linarith
            subst hss
            convert hmem using 1
            simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, ξ_perp, ← hts]
            module
          · intro hmem
            refine ⟨s₀, hs₀, ?_⟩
            convert hmem using 1
            simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, ξ_perp, ← hts]
            module
        rw [hset, measure_preimage_add volume _ A, hA_vol]
      · rw [indicator_of_notMem ht]
        have h0 : {w : (ℝ ∙ ν)ᗮ | (w : EuclideanSpace ℝ (Fin d)) + t • ν ∈ P} = ∅ := by
          ext w; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨s, hs, hmem⟩
          have h1 := (hS_sub hmem).out
          rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, hν,
            Submodule.mem_orthogonal_singleton_iff_inner_left.1 w.2] at h1
          have hs_eq : s = (c - t) / α := by rw [eq_div_iff hα]; linarith
          exact ht ((hJ_mem t).2 (hs_eq ▸ hs))
        change volume _ = 0; rw [h0, measure_empty]
    simp_rw [hsec]
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
    have hlen : max (c - α) c - min (c - α) c = |α| := by
      rcases le_total α 0 with hle | hle
      · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos hle]; ring
      · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg hle]; ring
    rw [hlen, mul_comm]

/-- Exact Lebesgue volume of `M.faceSweep σ ξ`:
$\mathrm{vol}(S_\sigma(\xi)) = |\langle \xi, \nu_\sigma \rangle|\, m_\sigma$. -/
theorem volume_real_faceSweep (σ : M.Face) (ξ : EuclideanSpace ℝ (Fin d)) :
    volume.real (M.faceSweep σ ξ) = |⟪ξ, M.faceNormal σ⟫| * M.faceMeasure σ := by
  have hvol := volume_prism_hyperplane (M.faceNormal_norm σ) (M.isCompact_face σ)
    (M.face_subset_hyperplane σ) ξ
  simp only [Measure.real, faceSweep_def, hvol, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), faceMeasure_def]

/-- When `⟪ξ, M.faceNormal σ⟫ = 0`, `M.faceSweep σ ξ` is Lebesgue-null. -/
private lemma volume_faceSweep_eq_zero_of_ortho {σ : M.Face} {ξ : EuclideanSpace ℝ (Fin d)}
    (horth : ⟪ξ, M.faceNormal σ⟫ = 0) : volume (M.faceSweep σ ξ) = 0 := by
  rw [faceSweep_def, volume_prism_hyperplane (M.faceNormal_norm σ) (M.isCompact_face σ)
    (M.face_subset_hyperplane σ) ξ, horth, abs_zero, ENNReal.ofReal_zero, zero_mul]

/-- The sweep of the intersection `M.face σ ∩ M.face σ'` of two distinct faces is Lebesgue-null. -/
private lemma volume_inter_face_prism_eq_zero {σ σ' : M.Face} (hne : σ ≠ σ')
    (ξ : EuclideanSpace ℝ (Fin d)) :
    volume {x | ∃ s ∈ Icc (0 : ℝ) 1, x + s • ξ ∈ M.face σ ∩ M.face σ'} = 0 := by
  rw [volume_prism_hyperplane (M.faceNormal_norm σ)
    ((M.isCompact_face σ).inter (M.isCompact_face σ'))
    (inter_subset_left.trans (M.face_subset_hyperplane σ)) ξ,
    M.face_pairwise_null hne, mul_zero]

/-- Exceptional Lebesgue-null set of base points `x` whose segment `[x, x + ξ]` starts or ends on
a cell frontier, meets a face parallel to `ξ`, or passes through a ridge `face σ ∩ face σ'`. -/
private def badShiftSet (ξ : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  (⋃ K : M.Cell, frontier (M.cell K)) ∪
    (⋃ K : M.Cell, (fun x ↦ x + ξ) ⁻¹' frontier (M.cell K)) ∪
    (⋃ (σ : M.Face) (_ : ⟪ξ, M.faceNormal σ⟫ = 0), M.faceSweep σ ξ) ∪
    ⋃ (σ : M.Face) (σ' : M.Face) (_ : σ ≠ σ'),
      {x | ∃ s ∈ Icc (0 : ℝ) 1, x + s • ξ ∈ M.face σ ∩ M.face σ'}

private lemma volume_badShiftSet_eq_zero (ξ : EuclideanSpace ℝ (Fin d)) :
    volume (M.badShiftSet ξ) = 0 := by
  unfold badShiftSet
  refine measure_union_null (measure_union_null (measure_union_null ?_ ?_) ?_) ?_
  · exact measure_iUnion_null (volume_frontier_cell_eq_zero'' M)
  · refine measure_iUnion_null fun K ↦ ?_
    rw [measure_preimage_add_right]
    exact volume_frontier_cell_eq_zero'' M K
  · refine measure_iUnion_null fun σ ↦ ?_
    by_cases h : ⟪ξ, M.faceNormal σ⟫ = 0
    · simp [h, volume_faceSweep_eq_zero_of_ortho M h]
    · simp [h]
  · refine measure_iUnion_null fun σ ↦ measure_iUnion_null fun σ' ↦ measure_iUnion_null fun hne ↦ ?_
    exact volume_inter_face_prism_eq_zero M hne ξ

/-- Along any open time interval `(a, b)` where `s ↦ x + s • ξ` stays inside `Ω` and avoids every
face `M.face σ`, the segment maps `(a, b)` into a single cell `M.cell K`. -/
private lemma exists_cell_of_open_interval_avoid_faces {x ξ : EuclideanSpace ℝ (Fin d)}
    {a b : ℝ} (hab : a < b)
    (hΩ_seg : ∀ s ∈ Ioo a b, x + s • ξ ∈ Ω)
    (havoid : ∀ s ∈ Ioo a b, ∀ σ : M.Face, x + s • ξ ∉ M.face σ) :
    ∃ K : M.Cell, ∀ s ∈ Ioo a b, x + s • ξ ∈ M.cell K := by
  let mid := (a + b) / 2
  have hmid : mid ∈ Ioo a b := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  have hnot_fr (s : ℝ) (hs : s ∈ Ioo a b) (C : M.Cell) : x + s • ξ ∉ frontier (M.cell C) := by
    rw [M.frontier_cell_eq C]
    intro hmem
    obtain ⟨σ, _, hxσ⟩ := mem_iUnion₂.1 hmem
    exact havoid s hs σ hxσ
  obtain ⟨K, hxcl⟩ := mem_iUnion.1 (M.iUnion_closure_cell.symm ▸ subset_closure (hΩ_seg mid hmid))
  have hxK : x + mid • ξ ∈ M.cell K := by
    rcases (closure_eq_interior_union_frontier (s := M.cell K) ▸ hxcl) with hint | hfr
    · rwa [(M.isOpen_cell K).interior_eq] at hint
    · exact absurd hfr (hnot_fr mid hmid K)
  refine ⟨K, fun s hs ↦ ?_⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • ξ
  have hγ_cont : Continuous γ := by fun_prop
  have hconn : IsPreconnected (Ioo a b) := isPreconnected_Ioo
  let U : Set ℝ := γ ⁻¹' M.cell K
  let V : Set ℝ := γ ⁻¹' (closure (M.cell K))ᶜ
  have hUo : IsOpen U := (M.isOpen_cell K).preimage hγ_cont
  have hVo : IsOpen V := isClosed_closure.isOpen_compl.preimage hγ_cont
  have hcov : Ioo a b ⊆ U ∪ V := fun t ht ↦ by
    by_cases h : γ t ∈ M.cell K
    · exact Or.inl h
    · refine Or.inr fun hcl ↦ ?_
      rcases (closure_eq_interior_union_frontier (s := M.cell K) ▸ hcl) with hint | hfr
      · exact h ((M.isOpen_cell K).interior_eq ▸ hint)
      · exact hnot_fr t ht K hfr
  have hdisj : Disjoint U V :=
    Set.disjoint_left.2 fun t htU htV ↦ htV (subset_closure htU)
  rcases hconn.subset_or_subset hUo hVo hdisj hcov with hsubU | hsubV
  · exact hsubU hs
  · exact absurd (subset_closure hxK) (hsubV hmid)

/-- Endpoint limit along an open segment `(a, b)` inside a set `S`: both endpoints lie in
`closure S`. -/
private lemma mem_closure_of_seg_Ioo {x ξ : EuclideanSpace ℝ (Fin d)} {a b : ℝ} (hab : a < b)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hseg : ∀ s ∈ Ioo a b, x + s • ξ ∈ S) :
    x + a • ξ ∈ closure S ∧ x + b • ξ ∈ closure S := by
  have hcont : Continuous (fun s : ℝ ↦ x + s • ξ) := by fun_prop
  have hsub : (fun s : ℝ ↦ x + s • ξ) '' Ioo a b ⊆ S := by
    rintro _ ⟨s, hs, rfl⟩; exact hseg s hs
  have hcl : closure ((fun s : ℝ ↦ x + s • ξ) '' Ioo a b) ⊆ closure S := closure_mono hsub
  have ha : a ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact ⟨le_rfl, hab.le⟩
  have hb : b ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact ⟨hab.le, le_rfl⟩
  exact ⟨hcl (image_closure_subset_closure_image hcont ⟨a, ha, rfl⟩),
    hcl (image_closure_subset_closure_image hcont ⟨b, hb, rfl⟩)⟩

/-- If `x + s₀ • ξ ∈ M.face σ`, `x + s • ξ ∈ M.cell K` for `s ∈ (a, s₀)` (`a < s₀`), and
`x + s • ξ ∈ M.cell L` for `s ∈ (s₀, b)` (`s₀ < b`), and `x + s₀ • ξ` belongs to no other face
`σ' ≠ σ`, then `K ≠ L`, `σ ∈ M.intFaces`, `σ ∈ M.cellFaces K`, `σ ∈ M.cellFaces L`, and
`0 < ⟪ξ, M.outNormal K σ⟫`. -/
private lemma crossing_face_props {x ξ : EuclideanSpace ℝ (Fin d)} {a s₀ b : ℝ}
    (has₀ : a < s₀) (hs₀b : s₀ < b) {σ : M.Face} (hxσ : x + s₀ • ξ ∈ M.face σ)
    (huniq : ∀ σ' : M.Face, x + s₀ • ξ ∈ M.face σ' → σ' = σ)
    {K L : M.Cell} (hK_seg : ∀ s ∈ Ioo a s₀, x + s • ξ ∈ M.cell K)
    (hL_seg : ∀ s ∈ Ioo s₀ b, x + s • ξ ∈ M.cell L) :
    K ≠ L ∧ σ ∈ M.intFaces ∧ σ ∈ M.cellFaces K ∧ σ ∈ M.cellFaces L ∧
      0 < ⟪ξ, M.outNormal K σ⟫ := by
  have hclK : x + s₀ • ξ ∈ closure (M.cell K) := (mem_closure_of_seg_Ioo has₀ hK_seg).2
  have hclL : x + s₀ • ξ ∈ closure (M.cell L) := (mem_closure_of_seg_Ioo hs₀b hL_seg).1
  have hnot_mem_cell (C : M.Cell) : x + s₀ • ξ ∉ M.cell C := by
    obtain ⟨C₀, hC₀⟩ := M.incidentCells_nonempty σ
    have hσC₀ := M.mem_incidentCells_iff.1 hC₀
    have hfrC₀ : x + s₀ • ξ ∈ frontier (M.cell C₀) :=
      M.frontier_cell_eq C₀ ▸ mem_biUnion hσC₀ hxσ
    intro hxC
    by_cases hCC₀ : C = C₀
    · subst hCC₀; exact hfrC₀.2 (mem_interior_iff_mem_nhds.2 ((M.isOpen_cell C).mem_nhds hxC))
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (M.isOpen_cell C) _ hxC
      obtain ⟨y, hyC₀, hyd⟩ := Metric.mem_closure_iff.1 hfrC₀.1 r hr
      exact (M.cell_pairwise_disjoint hCC₀).le_bot ⟨hball (by rwa [mem_ball, dist_comm]), hyC₀⟩
  have hσK : σ ∈ M.cellFaces K := by
    have hfrK : x + s₀ • ξ ∈ frontier (M.cell K) :=
      ⟨hclK, fun hi ↦ hnot_mem_cell K (interior_subset hi)⟩
    obtain ⟨σ', hσ'K, hxσ'⟩ := mem_iUnion₂.1 (M.frontier_cell_eq K ▸ hfrK)
    rwa [← huniq σ' hxσ']
  have hσL : σ ∈ M.cellFaces L := by
    have hfrL : x + s₀ • ξ ∈ frontier (M.cell L) :=
      ⟨hclL, fun hi ↦ hnot_mem_cell L (interior_subset hi)⟩
    obtain ⟨σ', hσ'L, hxσ'⟩ := mem_iUnion₂.1 (M.frontier_cell_eq L ▸ hfrL)
    rwa [← huniq σ' hxσ']
  let s₁ := (a + s₀) / 2
  have hs₁ : s₁ ∈ Ioo a s₀ := ⟨by dsimp [s₁]; linarith, by dsimp [s₁]; linarith⟩
  have hposK : 0 < ⟪(x + s₀ • ξ) - (x + s₁ • ξ), M.outNormal K σ⟫ :=
    M.outNormal_strict_outward K σ hσK _ (hK_seg s₁ hs₁) _ hxσ
  rw [show (x + s₀ • ξ) - (x + s₁ • ξ) = (s₀ - s₁) • ξ by module, real_inner_smul_left] at hposK
  have hinner_pos : 0 < ⟪ξ, M.outNormal K σ⟫ := by
    have hs₀1 : 0 < s₀ - s₁ := by linarith [hs₁.2]
    nlinarith
  let s₂ := (s₀ + b) / 2
  have hs₂ : s₂ ∈ Ioo s₀ b := ⟨by dsimp [s₂]; linarith, by dsimp [s₂]; linarith⟩
  have hposL : 0 < ⟪(x + s₀ • ξ) - (x + s₂ • ξ), M.outNormal L σ⟫ :=
    M.outNormal_strict_outward L σ hσL _ (hL_seg s₂ hs₂) _ hxσ
  rw [show (x + s₀ • ξ) - (x + s₂ • ξ) = (s₀ - s₂) • ξ by module, real_inner_smul_left] at hposL
  have hinnerL_neg : ⟪ξ, M.outNormal L σ⟫ < 0 := by
    have hs₀2 : s₀ - s₂ < 0 := by linarith [hs₂.1]
    nlinarith
  have hKL : K ≠ L := fun heq ↦ by subst heq; linarith
  have hint : σ ∈ M.intFaces := by
    rcases M.mem_int_or_dir_or_neu σ with hi | hd | hn
    · exact hi
    · obtain ⟨⟨_, _, hu⟩, -⟩ := M.dirFaces_spec σ hd
      exact absurd ((hu K hσK).trans (hu L hσL).symm) hKL
    · obtain ⟨⟨_, _, hu⟩, -⟩ := M.neuFaces_spec σ hn
      exact absurd ((hu K hσK).trans (hu L hσL).symm) hKL
  exact ⟨hKL, hint, hσK, hσL, hinner_pos⟩

/-- Pointwise crossing & telescoping bound for a point `x ∉ M.badShiftSet ξ` whose segment
`[x, x + ξ]` lies inside `Ω`. -/
private lemma pointwise_segment_telescoping {x ξ : EuclideanSpace ℝ (Fin d)}
    (hx_good : x ∉ M.badShiftSet ξ) (hseg_Ω : ∀ s ∈ Icc (0 : ℝ) 1, x + s • ξ ∈ Ω) :
    ∃ F : Finset M.Face,
      F ⊆ M.intFaces ∧
      (∀ σ ∈ F, x ∈ M.faceSweep σ ξ ∧ 0 < |⟪ξ, M.faceNormal σ⟫| ∧
        ∃ K L : M.Cell, K ≠ L ∧ σ ∈ M.cellFaces K ∧ σ ∈ M.cellFaces L ∧
          (∃ s₁ ∈ Ioo (0 : ℝ) 1, x + s₁ • ξ ∈ M.cell K) ∧
          (∃ s₂ ∈ Ioo (0 : ℝ) 1, x + s₂ • ξ ∈ M.cell L)) ∧
      (∀ (u : M.Cell → ℝ) (uDir : M.Face → ℝ),
        |M.cellInterp u (x + ξ) - M.cellInterp u x| ≤
          ∑ σ ∈ F, |u (M.faceCell σ) - M.mirror u uDir (M.faceCell σ) σ|) ∧
      ∑ σ ∈ F, M.distFace σ * |⟪ξ, M.faceNormal σ⟫| ≤ ‖ξ‖ * (‖ξ‖ + 2 * M.meshSize) := by
  classical
  have hx_not_fr0 : ∀ K : M.Cell, x ∉ frontier (M.cell K) := fun K h ↦
    hx_good (Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨K, h⟩))))
  have hx_not_fr1 : ∀ K : M.Cell, x + ξ ∉ frontier (M.cell K) := fun K h ↦
    hx_good (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨K, h⟩))))
  have hx_not_ortho : ∀ σ : M.Face, ⟪ξ, M.faceNormal σ⟫ = 0 → x ∉ M.faceSweep σ ξ :=
    fun σ ho hsw ↦ hx_good (Or.inl (Or.inr (mem_iUnion.2 ⟨σ, mem_iUnion.2 ⟨ho, hsw⟩⟩)))
  have hx_not_ridge : ∀ σ σ' : M.Face, σ ≠ σ' →
      ∀ s ∈ Icc (0 : ℝ) 1, x + s • ξ ∉ M.face σ ∩ M.face σ' :=
    fun σ σ' hne s hs hmem ↦
      hx_good (Or.inr (mem_iUnion.2 ⟨σ, mem_iUnion.2 ⟨σ', mem_iUnion.2 ⟨hne, s, hs, hmem⟩⟩⟩))
  have h_unique_time (σ : M.Face) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc (0 : ℝ) 1)
      (h1 : x + s₁ • ξ ∈ M.face σ) (h2 : x + s₂ • ξ ∈ M.face σ) : s₁ = s₂ := by
    have horth_ne : ⟪ξ, M.faceNormal σ⟫ ≠ 0 := fun ho ↦
      hx_not_ortho σ ho ⟨s₁, hs₁, h1⟩
    have eq1 := (M.face_subset_hyperplane σ h1).out
    have eq2 := (M.face_subset_hyperplane σ h2).out
    rw [inner_add_left, real_inner_smul_left] at eq1 eq2
    exact mul_right_cancel₀ horth_ne (by linarith)
  have h_not_end0 (σ : M.Face) : x + (0 : ℝ) • ξ ∉ M.face σ := by
    rw [zero_smul, add_zero]
    intro hxσ
    exact hx_not_fr0 (M.faceCell σ)
      (M.frontier_cell_eq _ ▸ mem_biUnion (M.mem_cellFaces_faceCell σ) hxσ)
  have h_not_end1 (σ : M.Face) : x + (1 : ℝ) • ξ ∉ M.face σ := by
    rw [one_smul]
    intro hxσ
    exact hx_not_fr1 (M.faceCell σ)
      (M.frontier_cell_eq _ ▸ mem_biUnion (M.mem_cellFaces_faceCell σ) hxσ)
  let F : Finset M.Face := Finset.univ.filter fun σ ↦ x ∈ M.faceSweep σ ξ
  have hF_time : ∀ σ ∈ F, ∃! s : ℝ, s ∈ Ioo (0 : ℝ) 1 ∧ x + s • ξ ∈ M.face σ := fun σ hσ ↦ by
    obtain ⟨s, hs, hxσ⟩ := (Finset.mem_filter.1 hσ).2
    have hs0 : s ≠ 0 := fun h0 ↦ h_not_end0 σ (h0 ▸ hxσ)
    have hs1 : s ≠ 1 := fun h1 ↦ h_not_end1 σ (h1 ▸ hxσ)
    have hs_ioo : s ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hs.1 hs0.symm, lt_of_le_of_ne hs.2 hs1⟩
    exact ⟨s, ⟨hs_ioo, hxσ⟩, fun s' ⟨_, hxσ'⟩ ↦ h_unique_time σ hs hxσ hxσ' |>.symm⟩
  let sOf (σ : M.Face) : ℝ :=
    if h : σ ∈ F then (hF_time σ h).choose else 0
  have hsOf_spec {σ : M.Face} (hσ : σ ∈ F) :
      sOf σ ∈ Ioo (0 : ℝ) 1 ∧ x + sOf σ • ξ ∈ M.face σ := by
    dsimp [sOf]; rw [dite_eq_left hσ]; exact (hF_time σ hσ).choose_spec.1
  have hsOf_inj : Set.InjOn sOf F := fun σ₁ hσ₁ σ₂ hσ₂ heq ↦ by
    by_contra hne
    have h1 := (hsOf_spec hσ₁).2
    have h2 := heq ▸ (hsOf_spec hσ₂).2
    exact hx_not_ridge σ₁ σ₂ hne (sOf σ₁) (Ioo_subset_Icc_self (hsOf_spec hσ₁).1) ⟨h1, h2⟩
  let Tset : Finset ℝ := F.image sOf
  let k := Tset.card
  let tOrd : Fin k ≃o Tset := Tset.orderIsoOfFin rfl
  let p : Fin (k + 2) → ℝ := fun j ↦
    if hj0 : j.1 = 0 then 0
    else if hj1 : j.1 = k + 1 then 1
    else (tOrd ⟨j.1 - 1, by omega⟩ : ℝ)
  have hp_zero : p 0 = 0 := by simp [p]
  have hp_last : p (Fin.last (k + 1)) = 1 := by simp [p]
  have hp_strict : StrictMono p := by
    intro a b hab
    change a.1 < b.1 at hab
    dsimp only [p]
    split_ifs with ha0 ha1 hb0 hb1 hb0' hb1'
    · omega
    · exact zero_lt_one
    · obtain ⟨σ, hσ, hval⟩ := Finset.mem_image.1 (tOrd ⟨b.1 - 1, _⟩).2
      rw [← hval]; exact (hsOf_spec hσ).1.1
    · omega
    · omega
    · omega
    · omega
    · obtain ⟨σ, hσ, hval⟩ := Finset.mem_image.1 (tOrd ⟨a.1 - 1, _⟩).2
      rw [← hval]; exact (hsOf_spec hσ).1.2
    · exact tOrd.strictMono (by change a.1 - 1 < b.1 - 1; omega)
  have hp_mem_Icc (j : Fin (k + 2)) : p j ∈ Icc (0 : ℝ) 1 := by
    refine ⟨hp_zero ▸ hp_strict.monotone (Fin.zero_le j),
      hp_last ▸ hp_strict.monotone (Fin.le_last j)⟩
  have h_no_face (j : Fin (k + 1)) (s : ℝ) (hs : s ∈ Ioo (p j.castSucc) (p j.succ))
      (σ : M.Face) : x + s • ξ ∉ M.face σ := by
    intro hxσ
    have hs_icc : s ∈ Icc (0 : ℝ) 1 :=
      ⟨(hp_mem_Icc j.castSucc).1.trans hs.1.le, hs.2.le.trans (hp_mem_Icc j.succ).2⟩
    have hσF : σ ∈ F := Finset.mem_filter.2 ⟨Finset.mem_univ σ, s, hs_icc, hxσ⟩
    have hs_eq : s = sOf σ := by
      have h1 := (hF_time σ hσF).choose_spec.2 s ⟨⟨(hp_mem_Icc j.castSucc).1.trans_lt hs.1,
        hs.2.trans_le (hp_mem_Icc j.succ).2⟩, hxσ⟩
      dsimp [sOf]
      rw [dite_eq_left hσF]
      exact h1
    have hsT : s ∈ Tset := hs_eq ▸ Finset.mem_image_of_mem sOf hσF
    let idx : Fin k := tOrd.symm ⟨s, hsT⟩
    have hp_idx : p ⟨idx.1 + 1, by omega⟩ = s := by
      dsimp [p]
      have h2 : idx.1 + 1 ≠ k + 1 := by have := idx.2; omega
      rw [ite_eq_right h2]
      exact congrArg Subtype.val (tOrd.apply_symm_apply ⟨s, hsT⟩)
    rw [← hp_idx] at hs
    have hlt1 := hp_strict.lt_iff_lt.1 hs.1
    have hlt2 := hp_strict.lt_iff_lt.1 hs.2
    change j.1 < idx.1 + 1 at hlt1
    change idx.1 + 1 < j.1 + 1 at hlt2
    omega
  have h_cell_interval (j : Fin (k + 1)) :
      ∃ K : M.Cell, ∀ s ∈ Ioo (p j.castSucc) (p j.succ), x + s • ξ ∈ M.cell K :=
    exists_cell_of_open_interval_avoid_faces M (hp_strict j.castSucc_lt_succ)
      (fun s hs ↦ hseg_Ω s ⟨(hp_mem_Icc j.castSucc).1.trans hs.1.le,
        hs.2.le.trans (hp_mem_Icc j.succ).2⟩) (h_no_face j)
  choose C_of hC_of using h_cell_interval
  have hx0_mem : x ∈ M.cell (C_of 0) := by
    have hcl := (mem_closure_of_seg_Ioo (hp_strict (Fin.castSucc_lt_succ (i := (0 : Fin (k + 1)))))
      (hC_of 0)).1
    rw [Fin.castSucc_zero, hp_zero, zero_smul, add_zero] at hcl
    rcases (closure_eq_interior_union_frontier (s := M.cell (C_of 0)) ▸ hcl) with hi | hfr
    · exact (M.isOpen_cell _).interior_eq ▸ hi
    · exact absurd hfr (hx_not_fr0 _)
  have hx1_mem : x + ξ ∈ M.cell (C_of (Fin.last k)) := by
    have hcl := (mem_closure_of_seg_Ioo (hp_strict (Fin.castSucc_lt_succ (i := Fin.last k)))
      (hC_of (Fin.last k))).2
    rw [show p (Fin.last k).succ = 1 from hp_last, one_smul] at hcl
    rcases (closure_eq_interior_union_frontier (s := M.cell (C_of (Fin.last k))) ▸ hcl) with
      hi | hfr
    · exact (M.isOpen_cell _).interior_eq ▸ hi
    · exact absurd hfr (hx_not_fr1 _)
  have hbij_face (i : Fin k) : ∃! σ : M.Face, σ ∈ F ∧ sOf σ = (tOrd i : ℝ) := by
    obtain ⟨σ, hσ, hval⟩ := Finset.mem_image.1 (tOrd i).2
    exact ⟨σ, ⟨hσ, hval⟩, fun σ' ⟨hσ', hval'⟩ ↦ hsOf_inj hσ' hσ (hval'.trans hval.symm)⟩
  let σOf (i : Fin k) : M.Face := (hbij_face i).choose
  have hσOf_mem (i : Fin k) : σOf i ∈ F := (hbij_face i).choose_spec.1.1
  have hsOf_σOf (i : Fin k) : sOf (σOf i) = (tOrd i : ℝ) := (hbij_face i).choose_spec.1.2
  have hp_mid (i : Fin k) : p ⟨i.1 + 1, by omega⟩ = sOf (σOf i) := by
    rw [hsOf_σOf i]; dsimp [p]
    have h2 : i.1 + 1 ≠ k + 1 := by have := i.2; omega
    rw [ite_eq_right h2]
  have hcross (i : Fin k) :
      let jL : Fin (k + 1) := ⟨i.1, by omega⟩
      let jR : Fin (k + 1) := ⟨i.1 + 1, by omega⟩
      C_of jL ≠ C_of jR ∧ σOf i ∈ M.intFaces ∧
        σOf i ∈ M.cellFaces (C_of jL) ∧ σOf i ∈ M.cellFaces (C_of jR) ∧
        0 < ⟪ξ, M.outNormal (C_of jL) (σOf i)⟫ := by
    intro jL jR
    have hpsucc : p jL.succ = sOf (σOf i) := hp_mid i
    have hpcast : p jR.castSucc = sOf (σOf i) := hp_mid i
    refine crossing_face_props M
      (hpsucc ▸ hp_strict jL.castSucc_lt_succ)
      (hpcast ▸ hp_strict jR.castSucc_lt_succ)
      (hsOf_spec (hσOf_mem i)).2
      (fun σ' hxσ' ↦ by_contra fun hne ↦ hx_not_ridge σ' (σOf i) hne _
        (Ioo_subset_Icc_self (hsOf_spec (hσOf_mem i)).1) ⟨hxσ', (hsOf_spec (hσOf_mem i)).2⟩)
      (fun s hs ↦ hC_of jL s (hpsucc.symm ▸ hs))
      (fun s hs ↦ hC_of jR s (hpcast.symm ▸ hs))
  let eF : Fin k ≃ F :=
    { toFun := fun i ↦ ⟨σOf i, hσOf_mem i⟩
      invFun := fun σ ↦ tOrd.symm ⟨sOf σ.1, Finset.mem_image_of_mem sOf σ.2⟩
      left_inv := fun i ↦ by simp [hsOf_σOf]
      right_inv := fun ⟨σ, hσ⟩ ↦ Subtype.ext <| by
        set i := tOrd.symm ⟨sOf σ, Finset.mem_image_of_mem sOf hσ⟩
        have hti : (tOrd i : ℝ) = sOf σ :=
          congrArg Subtype.val (tOrd.apply_symm_apply ⟨sOf σ, Finset.mem_image_of_mem sOf hσ⟩)
        exact ((hbij_face i).choose_spec.2 σ ⟨hσ, hti.symm⟩).symm }
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro σ hσ
    obtain ⟨i, hi⟩ := eF.surjective ⟨σ, hσ⟩
    have h := (hcross i).2.1
    rwa [show σOf i = σ from congrArg Subtype.val hi] at h
  · intro σ hσ
    obtain ⟨i, hi⟩ := eF.surjective ⟨σ, hσ⟩
    have hσ_eq : σOf i = σ := congrArg Subtype.val hi
    obtain ⟨hKL, hint, hK, hL, hpos⟩ := hcross i
    rw [hσ_eq] at hint hK hL hpos
    have horth_ne : |⟪ξ, M.faceNormal σ⟫| = ⟪ξ, M.outNormal (C_of ⟨i.1, by omega⟩) σ⟫ := by
      rcases M.outNormal_parallel _ σ hK with hp | hn
      · rw [hp] at hpos ⊢; exact abs_of_pos hpos
      · rw [hn, inner_neg_right] at hpos ⊢; rw [abs_of_neg (by linarith)]
    let jL : Fin (k + 1) := ⟨i.1, by omega⟩
    let jR : Fin (k + 1) := ⟨i.1 + 1, by omega⟩
    let sL := (p jL.castSucc + p jL.succ) / 2
    let sR := (p jR.castSucc + p jR.succ) / 2
    have hsL : sL ∈ Ioo (p jL.castSucc) (p jL.succ) := by
      have := hp_strict jL.castSucc_lt_succ
      exact ⟨by dsimp [sL]; linarith, by dsimp [sL]; linarith⟩
    have hsR : sR ∈ Ioo (p jR.castSucc) (p jR.succ) := by
      have := hp_strict jR.castSucc_lt_succ
      exact ⟨by dsimp [sR]; linarith, by dsimp [sR]; linarith⟩
    refine ⟨(Finset.mem_filter.1 hσ).2, horth_ne ▸ hpos,
      C_of jL, C_of jR, hKL, hK, hL,
      ⟨sL, ⟨(hp_mem_Icc jL.castSucc).1.trans_lt hsL.1, hsL.2.trans_le (hp_mem_Icc jL.succ).2⟩,
        hC_of jL sL hsL⟩,
      ⟨sR, ⟨(hp_mem_Icc jR.castSucc).1.trans_lt hsR.1, hsR.2.trans_le (hp_mem_Icc jR.succ).2⟩,
        hC_of jR sR hsR⟩⟩
  · intro u uDir
    rw [M.cellInterp_apply_of_mem u hx1_mem, M.cellInterp_apply_of_mem u hx0_mem]
    have htel : ∀ m : ℕ, (hm : m ≤ k) →
        |u (C_of ⟨m, by omega⟩) - u (C_of 0)| ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < m),
            |u (C_of ⟨i.1 + 1, by omega⟩) - u (C_of ⟨i.1, by omega⟩)| := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hmk : m < k := Nat.lt_of_succ_le hm
        have hset : (Finset.univ.filter fun i : Fin k ↦ i.1 < m + 1) =
            insert ⟨m, hmk⟩ (Finset.univ.filter fun i : Fin k ↦ i.1 < m) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        have hnot : (⟨m, hmk⟩ : Fin k) ∉ Finset.univ.filter (fun i : Fin k ↦ i.1 < m) := by simp
        rw [hset, Finset.sum_insert hnot]
        calc |u (C_of ⟨m + 1, by omega⟩) - u (C_of 0)|
            = |(u (C_of ⟨m + 1, by omega⟩) - u (C_of ⟨m, by omega⟩)) +
                (u (C_of ⟨m, by omega⟩) - u (C_of 0))| := by ring_nf
          _ ≤ |u (C_of ⟨m + 1, by omega⟩) - u (C_of ⟨m, by omega⟩)| +
                |u (C_of ⟨m, by omega⟩) - u (C_of 0)| := abs_add_le _ _
          _ ≤ |u (C_of ⟨m + 1, by omega⟩) - u (C_of ⟨m, by omega⟩)| +
                ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < m),
                  |u (C_of ⟨i.1 + 1, by omega⟩) - u (C_of ⟨i.1, by omega⟩)| :=
              add_le_add_right (ih hmk.le) _
    have h1 := htel k le_rfl
    simp only [Fin.is_lt, Finset.filter_true_of_mem (fun _ _ ↦ trivial)] at h1
    refine h1.trans (le_of_eq ?_)
    rw [← Finset.sum_coe_sort F, ← Equiv.sum_comp eF]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [eF]
    obtain ⟨hKL, hint, hK, hL, -⟩ := hcross i
    have hfc := M.mem_cellFaces_faceCell (σOf i)
    obtain ⟨_, _, _, hiff, -⟩ := M.intFaces_spec (σOf i) hint
    obtain ⟨L', hne', hL'⟩ := M.otherCell_of_mem_intFaces hint hfc
    rw [M.mirror_int u uDir hint hne' hfc hL']
    rcases (hiff (C_of ⟨i.1, by omega⟩)).1 hK with hk | hk <;>
      rcases (hiff (C_of ⟨i.1 + 1, by omega⟩)).1 hL with hl | hl <;>
      rcases (hiff (M.faceCell (σOf i))).1 hfc with hf | hf <;>
      rcases (hiff L').1 hL' with hm | hm
    all_goals
      first
      | exact absurd (hk.trans hl.symm) hKL
      | exact absurd (hf.trans hm.symm) hne'
      | (rw [hk, hl, hf, hm]; exact abs_sub_comm _ _)
      | rw [hk, hl, hf, hm]
  · rw [← Finset.sum_coe_sort F, ← Equiv.sum_comp eF]
    have hterm (i : Fin k) :
        M.distFace (σOf i) * |⟪ξ, M.faceNormal (σOf i)⟫| =
          ⟪ξ, M.center (C_of ⟨i.1 + 1, by omega⟩) - M.center (C_of ⟨i.1, by omega⟩)⟫ := by
      obtain ⟨hKL, hint, hK, hL, hpos⟩ := hcross i
      have horth_eq : |⟪ξ, M.faceNormal (σOf i)⟫| =
          ⟪ξ, M.outNormal (C_of ⟨i.1, by omega⟩) (σOf i)⟫ := by
        rcases M.outNormal_parallel _ (σOf i) hK with hp | hn
        · rw [hp] at hpos ⊢; exact abs_of_pos hpos
        · rw [hn, inner_neg_right] at hpos ⊢; rw [abs_of_neg (by linarith)]
      rw [horth_eq, M.center_sub_center_eq_distFace_smul hint hKL hK hL, real_inner_smul_right]
    simp_rw [eF, Equiv.coe_fn_mk, hterm]
    have hsum_tel : ∀ m : ℕ, (hm : m ≤ k) →
        (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < m),
            ⟪ξ, M.center (C_of ⟨i.1 + 1, by omega⟩) - M.center (C_of ⟨i.1, by omega⟩)⟫) =
          ⟪ξ, M.center (C_of ⟨m, by omega⟩) - M.center (C_of 0)⟫ := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hmk : m < k := Nat.lt_of_succ_le hm
        have hset : (Finset.univ.filter fun i : Fin k ↦ i.1 < m + 1) =
            insert ⟨m, hmk⟩ (Finset.univ.filter fun i : Fin k ↦ i.1 < m) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        have hnot : (⟨m, hmk⟩ : Fin k) ∉ Finset.univ.filter (fun i : Fin k ↦ i.1 < m) := by simp
        rw [hset, Finset.sum_insert hnot, ih hmk.le, ← inner_add_right]
        congr 1; abel
    have hsum_all := hsum_tel k le_rfl
    simp only [Fin.is_lt, Finset.filter_true_of_mem (fun _ _ ↦ trivial)] at hsum_all
    rw [hsum_all]
    have hcs := real_inner_le_norm ξ (M.center (C_of (Fin.last k)) - M.center (C_of 0))
    refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg ξ))
    have hd0 : ‖x - M.center (C_of 0)‖ ≤ M.meshSize := by
      rw [← dist_eq_norm]
      exact (Metric.dist_le_diam_of_mem (M.cell_isBounded _) hx0_mem
        (M.center_mem _)).trans (M.diam_cell_le_meshSize _)
    have hd1 : ‖M.center (C_of (Fin.last k)) - (x + ξ)‖ ≤ M.meshSize := by
      rw [← dist_eq_norm]
      exact (Metric.dist_le_diam_of_mem (M.cell_isBounded _) (M.center_mem _)
        hx1_mem).trans (M.diam_cell_le_meshSize _)
    calc ‖M.center (C_of (Fin.last k)) - M.center (C_of 0)‖
        = ‖(M.center (C_of (Fin.last k)) - (x + ξ)) + ξ + (x - M.center (C_of 0))‖ := by
          congr 1; abel
      _ ≤ ‖M.center (C_of (Fin.last k)) - (x + ξ)‖ + ‖ξ‖ + ‖x - M.center (C_of 0)‖ := by
          linarith [norm_add_le
            ((M.center (C_of (Fin.last k)) - (x + ξ)) + ξ) (x - M.center (C_of 0)),
            norm_add_le (M.center (C_of (Fin.last k)) - (x + ξ)) ξ]
      _ ≤ M.meshSize + ‖ξ‖ + M.meshSize := by linarith
      _ = ‖ξ‖ + 2 * M.meshSize := by ring

/-- Core weighted translation estimate over a subset `S` of faces: if for a.e. `x ∈ K_set`,
`[x, x + ξ] ⊆ Ω` and every crossed internal face belongs to `S`, then
`∫ x in K_set, |M.cellInterp u (x + ξ) - M.cellInterp u x| ^ 2 ≤
  ‖ξ‖ * (‖ξ‖ + 2 * M.meshSize) * ∑ σ ∈ S, a_σ (u_{K_σ} - u_{K_σ, σ}) ^ 2`. -/
private lemma setIntegral_sq_cellInterp_add_sub_le_of_faceSubset
    {K_set : Set (EuclideanSpace ℝ (Fin d))} (hK_meas : MeasurableSet K_set)
    {ξ : EuclideanSpace ℝ (Fin d)} (hseg_Ω : ∀ x ∈ K_set, ∀ s ∈ Icc (0 : ℝ) 1, x + s • ξ ∈ Ω)
    (S : Finset M.Face)
    (hS_cross : ∀ x ∈ K_set, x ∉ M.badShiftSet ξ → ∀ σ ∈ M.intFaces,
      ∀ K L : M.Cell, K ≠ L → σ ∈ M.cellFaces K → σ ∈ M.cellFaces L →
        (∃ s₁ ∈ Ioo (0 : ℝ) 1, x + s₁ • ξ ∈ M.cell K) →
        (∃ s₂ ∈ Ioo (0 : ℝ) 1, x + s₂ • ξ ∈ M.cell L) → σ ∈ S)
    (u : M.Cell → ℝ) (uDir : M.Face → ℝ) :
    ∫ x in K_set, |M.cellInterp u (x + ξ) - M.cellInterp u x| ^ 2 ≤
      ‖ξ‖ * (‖ξ‖ + 2 * M.meshSize) *
        ∑ σ ∈ S,
          M.transmissivity σ * (u (M.faceCell σ) - M.mirror u uDir (M.faceCell σ) σ) ^ 2 := by
  classical
  by_cases hξ : ξ = 0
  · subst hξ; simp
  let S_pos := S.filter fun σ ↦ 0 < |⟪ξ, M.faceNormal σ⟫|
  let g (σ : M.Face) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
    (M.faceSweep σ ξ).indicator
      (fun _ ↦ (u (M.faceCell σ) - M.mirror u uDir (M.faceCell σ) σ) ^ 2 /
        (M.distFace σ * |⟪ξ, M.faceNormal σ⟫|)) x
  have hg_nonneg (σ : M.Face) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ g σ x := by
    dsimp [g]; by_cases hx : x ∈ M.faceSweep σ ξ
    · rw [indicator_of_mem hx]
      exact div_nonneg (sq_nonneg _) (mul_nonneg (M.distFace_pos σ).le (abs_nonneg _))
    · simp [hx]
  have hg_int (σ : M.Face) : Integrable (g σ) volume :=
    (integrable_indicator_iff (measurableSet_faceSweep M σ ξ)).2
      (integrableOn_const (isCompact_faceSweep M σ ξ).measure_lt_top.ne)
  have hae_bad : ∀ᵐ x ∂volume.restrict K_set, x ∉ M.badShiftSet ξ := by
    rw [ae_iff, Measure.restrict_apply' hK_meas]
    exact measure_mono_null (fun x hx ↦ not_not.1 hx.1) (volume_badShiftSet_eq_zero M ξ)
  have hae_le : ∀ᵐ x ∂volume.restrict K_set,
      |M.cellInterp u (x + ξ) - M.cellInterp u x| ^ 2 ≤
        ‖ξ‖ * (‖ξ‖ + 2 * M.meshSize) * ∑ σ ∈ S_pos, g σ x := by
    filter_upwards [ae_restrict_mem hK_meas, hae_bad] with x hxK hx_good
    obtain ⟨F, hF_int, hF_spec, hF_diff, hF_tel⟩ :=
      pointwise_segment_telescoping M hx_good (hseg_Ω x hxK)
    have hF_sub : F ⊆ S_pos := fun σ hσ ↦ by
      obtain ⟨_, hpos, K, L, hKL, hK, hL, hs1, hs2⟩ := hF_spec σ hσ
      exact Finset.mem_filter.2 ⟨hS_cross x hxK hx_good σ (hF_int hσ) K L hKL hK hL hs1 hs2, hpos⟩
    set w := fun σ : M.Face ↦ M.distFace σ * |⟪ξ, M.faceNormal σ⟫|
    set δu := fun σ : M.Face ↦ |u (M.faceCell σ) - M.mirror u uDir (M.faceCell σ) σ|
    have hw_pos : ∀ σ ∈ F, 0 < w σ := fun σ hσ ↦
      mul_pos (M.distFace_pos σ) (hF_spec σ hσ).2.1
    have hcs : (∑ σ ∈ F, δu σ) ^ 2 ≤
        (∑ σ ∈ F, w σ) * ∑ σ ∈ F, δu σ ^ 2 / w σ := by
      have hrw : ∑ σ ∈ F, δu σ =
          ∑ σ ∈ F, Real.sqrt (w σ) * (δu σ / Real.sqrt (w σ)) :=
        Finset.sum_congr rfl fun σ hσ ↦ by
          rw [mul_div_cancel₀ _ (Real.sqrt_pos.2 (hw_pos σ hσ)).ne']
      rw [hrw]
      refine (Finset.sum_mul_sq_le_sq_mul_sq F (fun σ ↦ Real.sqrt (w σ))
        (fun σ ↦ δu σ / Real.sqrt (w σ))).trans_eq ?_
      congr 1
      · exact Finset.sum_congr rfl fun σ hσ ↦ Real.sq_sqrt (hw_pos σ hσ).le
      · exact Finset.sum_congr rfl fun σ hσ ↦ by
          rw [div_pow, Real.sq_sqrt (hw_pos σ hσ).le]
    have hsum_F_le : ∑ σ ∈ F, δu σ ^ 2 / w σ ≤ ∑ σ ∈ S_pos, g σ x := by
      have heqF : ∑ σ ∈ F, δu σ ^ 2 / w σ = ∑ σ ∈ F, g σ x :=
        Finset.sum_congr rfl fun σ hσ ↦ by
          dsimp [g, δu, w]
          rw [indicator_of_mem (hF_spec σ hσ).1, sq_abs]
      rw [heqF]
      exact Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun σ _ _ ↦ hg_nonneg σ x
    calc |M.cellInterp u (x + ξ) - M.cellInterp u x| ^ 2
        ≤ (∑ σ ∈ F, δu σ) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hF_diff u uDir) 2
      _ ≤ (∑ σ ∈ F, w σ) * ∑ σ ∈ F, δu σ ^ 2 / w σ := hcs
      _ ≤ (‖ξ‖ * (‖ξ‖ + 2 * M.meshSize)) * ∑ σ ∈ S_pos, g σ x :=
          mul_le_mul hF_tel hsum_F_le
            (Finset.sum_nonneg fun σ hσ ↦ div_nonneg (sq_nonneg _) (hw_pos σ hσ).le)
            (mul_nonneg (norm_nonneg ξ) (by linarith [norm_nonneg ξ, M.meshSize_pos]))
  have hint_lhs : IntegrableOn (fun x ↦ |M.cellInterp u (x + ξ) - M.cellInterp u x| ^ 2)
      K_set volume := by
    have hm1 : MemLp (fun x ↦ M.cellInterp u (x + ξ)) 2 volume :=
      (M.memLp_cellInterp u 2 le_rfl).comp_measurePreserving (measurePreserving_add_right volume ξ)
    have hm2 : MemLp (M.cellInterp u) 2 volume := M.memLp_cellInterp u 2 le_rfl
    have hsub : MemLp (fun x ↦ M.cellInterp u (x + ξ) - M.cellInterp u x) 2 volume := hm1.sub hm2
    have hint_all :
        Integrable (fun x ↦ |M.cellInterp u (x + ξ) - M.cellInterp u x| ^ 2) volume := by
      simpa only [Real.norm_eq_abs] using hsub.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    exact hint_all.integrableOn
  have hint_sum_all : Integrable (fun x ↦ ∑ σ ∈ S_pos, g σ x) volume := by
    have hfn : (fun x ↦ ∑ σ ∈ S_pos, g σ x) = ∑ σ ∈ S_pos, g σ := by ext x; simp
    rw [hfn]
    exact Finset.induction_on S_pos (by simp) fun σ t hσt iht ↦ by
      rw [Finset.sum_insert hσt]; exact (hg_int σ).add iht
  have hconst_nn : 0 ≤ ‖ξ‖ * (‖ξ‖ + 2 * M.meshSize) :=
    mul_nonneg (norm_nonneg ξ) (by linarith [norm_nonneg ξ, M.meshSize_pos])
  calc ∫ x in K_set, |M.cellInterp u (x + ξ) - M.cellInterp u x| ^ 2
      ≤ ∫ x in K_set, ‖ξ‖ * (‖ξ‖ + 2 * M.meshSize) * ∑ σ ∈ S_pos, g σ x :=
        integral_mono_ae hint_lhs (hint_sum_all.const_mul _).integrableOn hae_le
    _ = ‖ξ‖ * (‖ξ‖ + 2 * M.meshSize) * ∫ x in K_set, ∑ σ ∈ S_pos, g σ x :=
        integral_const_mul _ _
    _ ≤ ‖ξ‖ * (‖ξ‖ + 2 * M.meshSize) * ∫ x, ∑ σ ∈ S_pos, g σ x :=
        mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hint_sum_all
            (Eventually.of_forall fun x ↦ Finset.sum_nonneg fun σ _ ↦ hg_nonneg σ x))
          hconst_nn
    _ = ‖ξ‖ * (‖ξ‖ + 2 * M.meshSize) *
          ∑ σ ∈ S_pos, M.transmissivity σ *
            (u (M.faceCell σ) - M.mirror u uDir (M.faceCell σ) σ) ^ 2 := by
        congr 1
        have hsum_int : ∀ t : Finset M.Face, t ⊆ S_pos →
            ∫ x, (∑ σ ∈ t, g σ x) =
              ∑ σ ∈ t, M.transmissivity σ *
                (u (M.faceCell σ) - M.mirror u uDir (M.faceCell σ) σ) ^ 2 := by
          intro t ht
          induction t using Finset.induction_on with
          | empty => simp
          | @insert σ t hσt iht =>
            simp_rw [Finset.sum_insert hσt]
            have ht_int : Integrable (fun x ↦ ∑ τ ∈ t, g τ x) volume := by
              have hfn : (fun x ↦ ∑ τ ∈ t, g τ x) = ∑ τ ∈ t, g τ := by ext x; simp
              rw [hfn]
              exact Finset.induction_on t (by simp) fun τ r hτr ihr ↦ by
                rw [Finset.sum_insert hτr]; exact (hg_int τ).add ihr
            rw [integral_add (hg_int σ) ht_int, iht (Finset.insert_subset_iff.1 ht).2]
            congr 1
            dsimp [g]
            rw [integral_indicator (measurableSet_faceSweep M σ ξ), setIntegral_const,
              smul_eq_mul, M.volume_real_faceSweep σ ξ, M.transmissivity_def]
            have hpos : 0 < |⟪ξ, M.faceNormal σ⟫| :=
              (Finset.mem_filter.1 ((Finset.insert_subset_iff.1 ht).1)).2
            have hd_ne := (M.distFace_pos σ).ne'
            have hp_ne := hpos.ne'
            field_simp
        exact hsum_int S_pos Subset.rfl
    _ ≤ ‖ξ‖ * (‖ξ‖ + 2 * M.meshSize) *
          ∑ σ ∈ S, M.transmissivity σ *
            (u (M.faceCell σ) - M.mirror u uDir (M.faceCell σ) σ) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun σ _ _ ↦
            mul_nonneg (M.transmissivity_pos σ).le (sq_nonneg _))
          hconst_nn

/-- **Spatial $L^2$ translation equicontinuity (`[EGH00, Lemma 9.3]`)**: for any measurable set
`K_set` and shift `ξ` such that the segment `[x, x + ξ]` stays in `Ω` for every `x ∈ K_set`,
$\int_{K_{\mathrm{set}}} |u_{\mathcal{T}}(x + \xi) - u_{\mathcal{T}}(x)|^2\,dx
  \le |\xi|(|\xi| + 2\,\mathrm{size}_{\mathcal{T}})\,|u|_{1, \mathcal{T}}^2$. -/
theorem setIntegral_sq_cellInterp_add_sub_le {K_set : Set (EuclideanSpace ℝ (Fin d))}
    (hK_meas : MeasurableSet K_set) {ξ : EuclideanSpace ℝ (Fin d)}
    (hseg_Ω : ∀ x ∈ K_set, ∀ s ∈ Icc (0 : ℝ) 1, x + s • ξ ∈ Ω)
    (u : M.Cell → ℝ) (uDir : M.Face → ℝ) :
    ∫ x in K_set, |M.cellInterp u (x + ξ) - M.cellInterp u x| ^ 2 ≤
      ‖ξ‖ * (‖ξ‖ + 2 * M.meshSize) * M.discreteH1SeminormSq u uDir := by
  refine (setIntegral_sq_cellInterp_add_sub_le_of_faceSubset M hK_meas hseg_Ω M.intFaces
    (fun _ _ _ _ hσ _ _ _ _ _ _ _ ↦ hσ) u uDir).trans ?_
  gcongr
  · exact mul_nonneg (norm_nonneg ξ) (by linarith [norm_nonneg ξ, M.meshSize_pos])
  · rw [M.discreteH1SeminormSq_def]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun σ _ ↦ mul_nonneg (M.transmissivity_pos σ).le (sq_nonneg _))

/-- **Subdomain spatial $L^2$ translation equicontinuity**: on an adapted mesh where subdomains
`Ωsub` are pairwise disjoint and `Ωsub i ⊆ Ω`, for any measurable `K_set` and shift `ξ` whose
segments `[x, x + ξ]` stay inside `Ωsub i`,
$\int_{K_{\mathrm{set}}} |u_{\mathcal{T}}(x + \xi) - u_{\mathcal{T}}(x)|^2\,dx
  \le |\xi|(|\xi| + 2\,\mathrm{size}_{\mathcal{T}})\,|u|_{1, \mathcal{E}_i}^2$. -/
theorem setIntegral_sq_cellInterp_add_sub_le_subDiscrete {ι : Type*}
    {Ωsub : ι → Set (EuclideanSpace ℝ (Fin d))} (hadapt : M.IsAdaptedToSubdomains Ωsub)
    (hdisj : Pairwise (Function.onFun Disjoint Ωsub)) {i : ι} (hsub_Ω : Ωsub i ⊆ Ω)
    {K_set : Set (EuclideanSpace ℝ (Fin d))} (hK_meas : MeasurableSet K_set)
    {ξ : EuclideanSpace ℝ (Fin d)}
    (hseg_sub : ∀ x ∈ K_set, ∀ s ∈ Icc (0 : ℝ) 1, x + s • ξ ∈ Ωsub i)
    (u : M.Cell → ℝ) (uDir : M.Face → ℝ) :
    ∫ x in K_set, |M.cellInterp u (x + ξ) - M.cellInterp u x| ^ 2 ≤
      ‖ξ‖ * (‖ξ‖ + 2 * M.meshSize) * M.subDiscreteH1SeminormSq hadapt i u uDir := by
  rw [M.subDiscreteH1SeminormSq_def]
  refine setIntegral_sq_cellInterp_add_sub_le_of_faceSubset M hK_meas
    (fun x hx s hs ↦ hsub_Ω (hseg_sub x hx s hs)) (M.subFaces hadapt i) ?_ u uDir
  intro x hx _ σ hσ K L hKL hK hL ⟨s₁, hs₁, hxK⟩ ⟨s₂, hs₂, hxL⟩
  have hcell_sub_idx {C : M.Cell} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
      (hmem : x + s • ξ ∈ M.cell C) : M.subIdx hadapt C = i := by
    by_contra hne
    exact (hdisj hne).le_bot
      ⟨M.cell_subset_subIdx hadapt C hmem, hseg_sub x hx s (Ioo_subset_Icc_self hs)⟩
  have hKi : M.subIdx hadapt K = i := hcell_sub_idx hs₁ hxK
  have hLi : M.subIdx hadapt L = i := hcell_sub_idx hs₂ hxL
  classical
  refine Finset.mem_sdiff.2 ⟨Finset.mem_biUnion.2 ⟨K, (M.mem_subCells_iff hadapt).2 hKi, hK⟩, ?_⟩
  intro hiface
  obtain ⟨_, K', L', hK', hL', hne_idx⟩ :=
    (@Finset.mem_filter _ _ (Classical.decPred _) _ _).1 hiface |>.2
  obtain ⟨_, _, _, hiff, -⟩ := M.intFaces_spec σ hσ
  have heq_idx (A : M.Cell) (hA : σ ∈ M.cellFaces A) : M.subIdx hadapt A = i := by
    rcases (hiff K).1 hK with rfl | rfl <;> rcases (hiff L).1 hL with rfl | rfl <;>
      rcases (hiff A).1 hA with rfl | rfl
    all_goals first | exact absurd rfl hKL | exact hKi | exact hLi
  exact hne_idx ((heq_idx K' hK').trans (heq_idx L' hL').symm)

private lemma setIntegral_abs_le_sqrt_measure_mul_sq
    {K_set : Set (EuclideanSpace ℝ (Fin d))} (hK_meas : MeasurableSet K_set)
    (hK_fin : volume K_set < ⊤) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : MemLp g 2 (volume.restrict K_set)) :
    ∫ x in K_set, |g x| ≤ Real.sqrt (volume.real K_set) * Real.sqrt (∫ x in K_set, (g x) ^ 2) := by
  have : IsFiniteMeasure (volume.restrict K_set) := ⟨by simpa [Measure.restrict_apply_univ]⟩
  have h1 : MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) (ENNReal.ofReal 2)
      (volume.restrict K_set) := memLp_const 1
  have hga : MemLp (fun x ↦ |g x|) (ENNReal.ofReal 2) (volume.restrict K_set) := by
    rw [ENNReal.ofReal_ofNat]
    simpa only [Real.norm_eq_abs] using hg.norm
  have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two h1 hga
  simp only [norm_one, one_mul, Real.norm_eq_abs, abs_abs] at hcs
  refine hcs.trans ?_
  have hr1 : (∫ _ in K_set, (1 : ℝ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt (volume.real K_set) := by
    rw [Real.one_rpow, setIntegral_const, smul_eq_mul, mul_one, ← Real.sqrt_eq_rpow]
  have hr2 : (∫ x in K_set, |g x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
      Real.sqrt (∫ x in K_set, (g x) ^ 2) := by
    rw [← Real.sqrt_eq_rpow]
    congr 1
    exact setIntegral_congr_fun hK_meas fun x _ ↦ by
      rw [Real.rpow_two, sq_abs]
  rw [hr1, hr2]

/-- **Spatial $L^1$ translation equicontinuity**: for any compact `K_set` whose shifted segments
`[x, x + ξ]` stay inside `Ω`,
$\int_{K_{\mathrm{set}}} |u_{\mathcal{T}}(x + \xi) - u_{\mathcal{T}}(x)|\,dx
  \le \sqrt{\mathrm{vol}(K_{\mathrm{set}})}\,
    \sqrt{|\xi|(|\xi| + 2\,\mathrm{size}_{\mathcal{T}})}\,
    \sqrt{|u|_{1, \mathcal{T}}^2}$. -/
theorem setIntegral_abs_cellInterp_add_sub_le {K_set : Set (EuclideanSpace ℝ (Fin d))}
    (hK_cpt : IsCompact K_set) {ξ : EuclideanSpace ℝ (Fin d)}
    (hseg_Ω : ∀ x ∈ K_set, ∀ s ∈ Icc (0 : ℝ) 1, x + s • ξ ∈ Ω)
    (u : M.Cell → ℝ) (uDir : M.Face → ℝ) :
    ∫ x in K_set, |M.cellInterp u (x + ξ) - M.cellInterp u x| ≤
      Real.sqrt (volume.real K_set) *
        Real.sqrt (‖ξ‖ * (‖ξ‖ + 2 * M.meshSize)) *
        Real.sqrt (M.discreteH1SeminormSq u uDir) := by
  have hm1 : MemLp (fun x ↦ M.cellInterp u (x + ξ)) 2 volume :=
    (M.memLp_cellInterp u 2 le_rfl).comp_measurePreserving (measurePreserving_add_right volume ξ)
  have hm_diff : MemLp (fun x ↦ M.cellInterp u (x + ξ) - M.cellInterp u x) 2
      (volume.restrict K_set) :=
    ((hm1.sub (M.memLp_cellInterp u 2 le_rfl)).restrict K_set)
  have hcs := setIntegral_abs_le_sqrt_measure_mul_sq hK_cpt.measurableSet hK_cpt.measure_lt_top
    hm_diff
  have hsq_eq : (∫ x in K_set, (M.cellInterp u (x + ξ) - M.cellInterp u x) ^ 2) =
      ∫ x in K_set, |M.cellInterp u (x + ξ) - M.cellInterp u x| ^ 2 := by
    simp_rw [sq_abs]
  rw [hsq_eq] at hcs
  have hl2 := M.setIntegral_sq_cellInterp_add_sub_le hK_cpt.measurableSet hseg_Ω u uDir
  have hnn : 0 ≤ ‖ξ‖ * (‖ξ‖ + 2 * M.meshSize) :=
    mul_nonneg (norm_nonneg ξ) (by linarith [norm_nonneg ξ, M.meshSize_pos])
  calc ∫ x in K_set, |M.cellInterp u (x + ξ) - M.cellInterp u x|
      ≤ Real.sqrt (volume.real K_set) *
          Real.sqrt (∫ x in K_set, |M.cellInterp u (x + ξ) - M.cellInterp u x| ^ 2) := hcs
    _ ≤ Real.sqrt (volume.real K_set) *
          Real.sqrt (‖ξ‖ * (‖ξ‖ + 2 * M.meshSize) * M.discreteH1SeminormSq u uDir) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl2) (Real.sqrt_nonneg _)
    _ = Real.sqrt (volume.real K_set) *
          Real.sqrt (‖ξ‖ * (‖ξ‖ + 2 * M.meshSize)) *
          Real.sqrt (M.discreteH1SeminormSq u uDir) := by
        rw [Real.sqrt_mul hnn, mul_assoc]

/-- **Subdomain spatial $L^1$ translation equicontinuity**: on an adapted mesh with pairwise
disjoint subdomains `Ωsub i ⊆ Ω`, for any compact `K_set` whose shifted segments stay in `Ωsub i`,
$\int_{K_{\mathrm{set}}} |u_{\mathcal{T}}(x + \xi) - u_{\mathcal{T}}(x)|\,dx
  \le \sqrt{\mathrm{vol}(K_{\mathrm{set}})}\,
    \sqrt{|\xi|(|\xi| + 2\,\mathrm{size}_{\mathcal{T}})}\,
    \sqrt{|u|_{1, \mathcal{E}_i}^2}$. -/
theorem setIntegral_abs_cellInterp_add_sub_le_subDiscrete {ι : Type*}
    {Ωsub : ι → Set (EuclideanSpace ℝ (Fin d))} (hadapt : M.IsAdaptedToSubdomains Ωsub)
    (hdisj : Pairwise (Function.onFun Disjoint Ωsub)) {i : ι} (hsub_Ω : Ωsub i ⊆ Ω)
    {K_set : Set (EuclideanSpace ℝ (Fin d))} (hK_cpt : IsCompact K_set)
    {ξ : EuclideanSpace ℝ (Fin d)}
    (hseg_sub : ∀ x ∈ K_set, ∀ s ∈ Icc (0 : ℝ) 1, x + s • ξ ∈ Ωsub i)
    (u : M.Cell → ℝ) (uDir : M.Face → ℝ) :
    ∫ x in K_set, |M.cellInterp u (x + ξ) - M.cellInterp u x| ≤
      Real.sqrt (volume.real K_set) *
        Real.sqrt (‖ξ‖ * (‖ξ‖ + 2 * M.meshSize)) *
        Real.sqrt (M.subDiscreteH1SeminormSq hadapt i u uDir) := by
  have hm1 : MemLp (fun x ↦ M.cellInterp u (x + ξ)) 2 volume :=
    (M.memLp_cellInterp u 2 le_rfl).comp_measurePreserving (measurePreserving_add_right volume ξ)
  have hm_diff : MemLp (fun x ↦ M.cellInterp u (x + ξ) - M.cellInterp u x) 2
      (volume.restrict K_set) :=
    ((hm1.sub (M.memLp_cellInterp u 2 le_rfl)).restrict K_set)
  have hcs := setIntegral_abs_le_sqrt_measure_mul_sq hK_cpt.measurableSet hK_cpt.measure_lt_top
    hm_diff
  have hsq_eq : (∫ x in K_set, (M.cellInterp u (x + ξ) - M.cellInterp u x) ^ 2) =
      ∫ x in K_set, |M.cellInterp u (x + ξ) - M.cellInterp u x| ^ 2 := by
    simp_rw [sq_abs]
  rw [hsq_eq] at hcs
  have hl2 := M.setIntegral_sq_cellInterp_add_sub_le_subDiscrete hadapt hdisj hsub_Ω
    hK_cpt.measurableSet hseg_sub u uDir
  have hnn : 0 ≤ ‖ξ‖ * (‖ξ‖ + 2 * M.meshSize) :=
    mul_nonneg (norm_nonneg ξ) (by linarith [norm_nonneg ξ, M.meshSize_pos])
  calc ∫ x in K_set, |M.cellInterp u (x + ξ) - M.cellInterp u x|
      ≤ Real.sqrt (volume.real K_set) *
          Real.sqrt (∫ x in K_set, |M.cellInterp u (x + ξ) - M.cellInterp u x| ^ 2) := hcs
    _ ≤ Real.sqrt (volume.real K_set) *
          Real.sqrt (‖ξ‖ * (‖ξ‖ + 2 * M.meshSize) *
            M.subDiscreteH1SeminormSq hadapt i u uDir) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl2) (Real.sqrt_nonneg _)
    _ = Real.sqrt (volume.real K_set) *
          Real.sqrt (‖ξ‖ * (‖ξ‖ + 2 * M.meshSize)) *
          Real.sqrt (M.subDiscreteH1SeminormSq hadapt i u uDir) := by
        rw [Real.sqrt_mul hnn, mul_assoc]

end SpatialTranslation

end AdmissibleMesh

end PaperLib.NumericalAnalysis.TPFA
