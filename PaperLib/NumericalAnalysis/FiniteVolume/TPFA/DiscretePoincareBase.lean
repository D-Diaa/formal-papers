/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteVolume.TPFA.DiscreteTranslation

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Ray-Exit and Convex Poincaré--Wirtinger Inequalities on Admissible TPFA Meshes

Develops mesh-uniform discrete Poincaré and Poincaré--Wirtinger inequalities (`[EGH00, Lemma 9.1 /
10.2]`) on $d$-dimensional admissible TPFA polyhedral finite-volume meshes
(`PaperLib.NumericalAnalysis.TPFA.AdmissibleMesh`), where every constant depends only on the
domain geometry $(\Omega, \Gamma^{\mathrm{D}}, d)$ and is completely independent of the mesh
$\mathcal{T}$, its mesh size $\mathrm{size}_{\mathcal{T}}$, and its regularity
$\mathrm{reg}_{\mathcal{T}}$:

1. **Ray-to-Dirichlet $L^2$ bound** (`AdmissibleMesh.setIntegral_sq_cellInterp_le_of_rayExit`):
   if rays in a fixed unit direction $e$ from a measurable subset $S \subseteq \Omega$ exit
   $\Omega$ through the Dirichlet boundary $\Gamma^{\mathrm{D}}$ within distance $R$, then
   $\int_S (u_{\mathcal{T}})^2 \le (\mathrm{diam}\,\Omega)\, R \, |u|_{1, \mathcal{T}}^2$
   (zero Dirichlet trace), using direct telescoping of face crossings along rays.
2. **Full-Dirichlet discrete Poincaré inequality (`[EGH00, Lemma 9.1]`)**
   (`AdmissibleMesh.setIntegral_sq_cellInterp_le_of_neuFaces_empty`): when $\partial\Omega \subseteq
   \Gamma^{\mathrm{D}}$ (in particular whenever $\mathcal{E}^{\mathrm{N}} = \emptyset$ and
   $\partial\Omega = \Gamma^{\mathrm{D}} \cup \overline{\Gamma^{\mathrm{N}}}$) on an open bounded
   domain $\Omega$,
   $\int_\Omega (u_{\mathcal{T}})^2 \le (\mathrm{diam}\,\Omega)^2 |u|_{1, \mathcal{T}}^2$.
3. **Convex Poincaré--Wirtinger inequality**
   (`AdmissibleMesh.setIntegral_sq_cellInterp_sub_avg_le_of_convex`): on any bounded measurable
   convex subset $U \subseteq \Omega$ with $\mathrm{vol}(U) > 0$, averaging the spatial translation
   estimate of `DiscreteTranslation` yields a uniform bound on
   $\int_U (u_{\mathcal{T}} - \bar u_U)^2$ depending only on $\mathrm{diam}\,U$, $\mathrm{diam}\,
   \Omega$, and $\mathrm{vol}(U)$.

The global mesh-uniform mixed-Dirichlet discrete Poincaré theorem on connected bounded Lipschitz
domains and its concrete 2D witness are built on top of this module in
`PaperLib.NumericalAnalysis.FiniteVolume.TPFA.DiscretePoincare`.

## Main declarations

* `PaperLib.NumericalAnalysis.TPFA.AdmissibleMesh.setIntegral_sq_cellInterp_le_of_rayExit`
* `PaperLib.NumericalAnalysis.TPFA.AdmissibleMesh.setIntegral_sq_cellInterp_le_of_neuFaces_empty`
* `PaperLib.NumericalAnalysis.TPFA.AdmissibleMesh.setIntegral_sq_cellInterp_sub_avg_le_of_convex`
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.NumericalAnalysis.TPFA

/-! ### 1. Ray-to-Dirichlet Geometry and Full-Dirichlet Discrete Poincaré (`[EGH00, Lemma 9.1]`) -/

section RayExit

private lemma isBounded_domain {d : ℕ} {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (M : AdmissibleMesh d Ω ΓD ΓN) : Bornology.IsBounded Ω := by
  have hcl : Bornology.IsBounded (closure Ω) := by
    rw [← M.iUnion_closure_cell]
    exact isBounded_iUnion.2 fun K ↦ (M.cell_isBounded K).closure
  exact hcl.subset subset_closure

private lemma diam_domain_pos {d : ℕ} {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (M : AdmissibleMesh d Ω ΓD ΓN) : 0 < Metric.diam Ω := by
  obtain ⟨K⟩ := M.cellNonempty
  obtain ⟨σ, hσ⟩ := M.cellFaces_nonempty K
  have hK_pos : 0 < Metric.diam (M.cell K) :=
    (M.distCellFace_pos hσ).trans (M.distCellFace_lt_diam hσ)
  exact hK_pos.trans_le (Metric.diam_mono (M.cell_subset K) (isBounded_domain M))

private lemma meshSize_le_diam_domain {d : ℕ} {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (M : AdmissibleMesh d Ω ΓD ΓN) : M.meshSize ≤ Metric.diam Ω := by
  rw [M.meshSize_def]
  exact Finset.sup'_le _ _ fun K _ ↦ Metric.diam_mono (M.cell_subset K) (isBounded_domain M)

private lemma volume_frontier_cell_eq_zero_poinc {d : ℕ} {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (M : AdmissibleMesh d Ω ΓD ΓN) (K : M.Cell) :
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

private lemma isCompact_rayPrism {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) (hS : IsCompact S)
    (e : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    IsCompact {x | ∃ s ∈ Icc (0 : ℝ) R, x + s • e ∈ S} := by
  have heq : {x | ∃ s ∈ Icc (0 : ℝ) R, x + s • e ∈ S} =
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.2 - p.1 • e) '' (Icc (0 : ℝ) R ×ˢ S) := by
    ext x; constructor
    · rintro ⟨s, hs, hx⟩; exact ⟨(s, x + s • e), ⟨hs, hx⟩, by simp⟩
    · rintro ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩; exact ⟨s, hs, by simpa using hy⟩
  rw [heq]
  exact (isCompact_Icc.prod hS).image (by fun_prop)

private lemma rayPrism_eq_faceSweep {d : ℕ} {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (M : AdmissibleMesh d Ω ΓD ΓN) (σ : M.Face) (e : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) :
    {x | ∃ s ∈ Icc (0 : ℝ) R, x + s • e ∈ M.face σ} = M.faceSweep σ (R • e) := by
  rw [M.faceSweep_def]
  ext x; constructor
  · rintro ⟨s, ⟨hs0, hsR⟩, hx⟩
    refine ⟨s / R, ⟨div_nonneg hs0 hR.le, (div_le_one hR).2 hsR⟩, ?_⟩
    rwa [smul_smul, div_mul_cancel₀ _ hR.ne']
  · rintro ⟨t, ⟨ht0, ht1⟩, hx⟩
    refine ⟨t * R, ⟨mul_nonneg ht0 hR.le, by nlinarith⟩, ?_⟩
    rwa [← smul_smul]

private lemma volume_rayPrism_subset_null {d : ℕ} {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1)
    {c : ℝ} {S : Set (EuclideanSpace ℝ (Fin d))} (hS_comp : IsCompact S)
    (hS_sub : S ⊆ {y | ⟪y, ν⟫ = c}) (hS_null : μHE[d - 1] S = 0)
    (e : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    volume {x | ∃ s ∈ Icc (0 : ℝ) R, x + s • e ∈ S} = 0 := by
  set P := {x : EuclideanSpace ℝ (Fin d) | ∃ s ∈ Icc (0 : ℝ) R, x + s • e ∈ S}
  have hP_meas : MeasurableSet P := (isCompact_rayPrism S hS_comp e R).measurableSet
  rw [TauCeti.volume_eq_lintegral_volume_hyperplaneSection ν hν hP_meas.nullMeasurableSet]
  set α := ⟪e, ν⟫
  by_cases hα : α = 0
  · have hae : ∀ᵐ t : ℝ ∂volume, t ≠ c := by
      rw [ae_iff]; simp only [not_ne_iff, ofPred_eq_eq_singleton, Real.volume_singleton]
    refine (lintegral_congr_ae <| hae.mono fun t ht ↦ ?_).trans lintegral_zero
    have h0 : {w : (ℝ ∙ ν)ᗮ | (w : EuclideanSpace ℝ (Fin d)) + t • ν ∈ P} = ∅ := by
      ext w; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨s, _, hmem⟩
      have h1 := (hS_sub hmem).out
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hν, Submodule.mem_orthogonal_singleton_iff_inner_left.1 w.2,
        show ⟪e, ν⟫ = 0 from hα] at h1
      exact ht (by linarith)
    change volume _ = 0; rw [h0, measure_empty]
  · have horth : e - α • ν ∈ (ℝ ∙ ν)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hν]; ring
    let e_perp : (ℝ ∙ ν)ᗮ := ⟨e - α • ν, horth⟩
    let A : Set (ℝ ∙ ν)ᗮ := {u | (u : EuclideanSpace ℝ (Fin d)) + c • ν ∈ S}
    have hA_vol : volume A = 0 := by
      have hmap := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ S)
        (TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hν c)
      rw [finrank_euclideanSpace_fin, Measure.restrict_apply hS_comp.measurableSet,
        inter_eq_left.2 hS_sub,
        Measure.map_apply (TauCeti.isometry_smul_add_coe c).continuous.measurable
          hS_comp.measurableSet,
        show (fun u : (ℝ ∙ ν)ᗮ ↦ c • ν + (u : EuclideanSpace ℝ (Fin d))) ⁻¹' S = A by
          ext; simp [A, add_comm]] at hmap
      exact hmap.symm.trans hS_null
    refine (lintegral_congr fun t ↦ ?_).trans lintegral_zero
    set s₀ := (c - t) / α
    have hts : t + s₀ * α = c := by dsimp [s₀]; rw [div_mul_cancel₀ _ hα]; ring
    have hsub : {w : (ℝ ∙ ν)ᗮ | (w : EuclideanSpace ℝ (Fin d)) + t • ν ∈ P} ⊆
        (fun w : (ℝ ∙ ν)ᗮ ↦ s₀ • e_perp + w) ⁻¹' A := by
      rintro w ⟨s, _, hmem⟩
      have h1 := (hS_sub hmem).out
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hν,
        Submodule.mem_orthogonal_singleton_iff_inner_left.1 w.2] at h1
      have hss : s = s₀ := by dsimp [s₀]; rw [eq_div_iff hα]; linarith
      subst hss
      change ((s₀ • e_perp + w : (ℝ ∙ ν)ᗮ) : EuclideanSpace ℝ (Fin d)) + c • ν ∈ S
      convert hmem using 1
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, e_perp, ← hts]; module
    exact measure_mono_null hsub (by rw [measure_preimage_add volume _ A, hA_vol])

private def badRaySet {d : ℕ} {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (M : AdmissibleMesh d Ω ΓD ΓN) (e : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  (⋃ K : M.Cell, frontier (M.cell K)) ∪
    (⋃ (σ : M.Face) (_ : ⟪e, M.faceNormal σ⟫ = 0),
      {x | ∃ s ∈ Icc (0 : ℝ) R, x + s • e ∈ M.face σ}) ∪
    ⋃ (σ : M.Face) (σ' : M.Face) (_ : σ ≠ σ'),
      {x | ∃ s ∈ Icc (0 : ℝ) R, x + s • e ∈ M.face σ ∩ M.face σ'}

private lemma volume_badRaySet_eq_zero {d : ℕ} {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (M : AdmissibleMesh d Ω ΓD ΓN) (e : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    volume (badRaySet M e R) = 0 := by
  unfold badRaySet
  refine measure_union_null (measure_union_null ?_ ?_) ?_
  · exact measure_iUnion_null (volume_frontier_cell_eq_zero_poinc M)
  · refine measure_iUnion_null fun σ ↦ ?_
    by_cases h : ⟪e, M.faceNormal σ⟫ = 0
    · simp only [h, iUnion_true]
      rw [rayPrism_eq_faceSweep M σ e hR]
      have hfin : volume (M.faceSweep σ (R • e)) < ⊤ :=
        (isCompact_rayPrism (M.face σ) (M.isCompact_face σ) (R • e) 1).measure_lt_top
      have hreal : volume.real (M.faceSweep σ (R • e)) = 0 := by
        rw [M.volume_real_faceSweep σ (R • e), real_inner_smul_left, h, mul_zero, abs_zero,
          zero_mul]
      exact (ENNReal.toReal_eq_zero_iff _).1 hreal |>.resolve_right hfin.ne
    · simp [h]
  · refine measure_iUnion_null fun σ ↦ measure_iUnion_null fun σ' ↦ measure_iUnion_null fun hne ↦ ?_
    exact volume_rayPrism_subset_null (M.faceNormal_norm σ)
      ((M.isCompact_face σ).inter (M.isCompact_face σ'))
      (inter_subset_left.trans (M.face_subset_hyperplane σ)) (M.face_pairwise_null hne) e R

private lemma exists_cell_of_open_interval_avoid_faces_ray {d : ℕ}
    {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))} (M : AdmissibleMesh d Ω ΓD ΓN)
    {x e : EuclideanSpace ℝ (Fin d)} {a b : ℝ} (hab : a < b)
    (hΩ_seg : ∀ s ∈ Ioo a b, x + s • e ∈ Ω)
    (havoid : ∀ s ∈ Ioo a b, ∀ σ : M.Face, x + s • e ∉ M.face σ) :
    ∃ K : M.Cell, ∀ s ∈ Ioo a b, x + s • e ∈ M.cell K := by
  let mid := (a + b) / 2
  have hmid : mid ∈ Ioo a b := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  have hnot_fr (s : ℝ) (hs : s ∈ Ioo a b) (C : M.Cell) : x + s • e ∉ frontier (M.cell C) := by
    rw [M.frontier_cell_eq C]
    intro hmem
    obtain ⟨σ, _, hxσ⟩ := mem_iUnion₂.1 hmem
    exact havoid s hs σ hxσ
  obtain ⟨K, hxcl⟩ := mem_iUnion.1 (M.iUnion_closure_cell.symm ▸ subset_closure (hΩ_seg mid hmid))
  have hxK : x + mid • e ∈ M.cell K := by
    rcases (closure_eq_interior_union_frontier (s := M.cell K) ▸ hxcl) with hint | hfr
    · rwa [(M.isOpen_cell K).interior_eq] at hint
    · exact absurd hfr (hnot_fr mid hmid K)
  refine ⟨K, fun s hs ↦ ?_⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • e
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

private lemma mem_closure_of_seg_Ioo_ray {d : ℕ} {x e : EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (hab : a < b) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hseg : ∀ s ∈ Ioo a b, x + s • e ∈ S) :
    x + a • e ∈ closure S ∧ x + b • e ∈ closure S := by
  have hcont : Continuous (fun s : ℝ ↦ x + s • e) := by fun_prop
  have hsub : (fun s : ℝ ↦ x + s • e) '' Ioo a b ⊆ S := by
    rintro _ ⟨s, hs, rfl⟩; exact hseg s hs
  have hcl : closure ((fun s : ℝ ↦ x + s • e) '' Ioo a b) ⊆ closure S := closure_mono hsub
  have ha : a ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact ⟨le_rfl, hab.le⟩
  have hb : b ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact ⟨hab.le, le_rfl⟩
  exact ⟨hcl (image_closure_subset_closure_image hcont ⟨a, ha, rfl⟩),
    hcl (image_closure_subset_closure_image hcont ⟨b, hb, rfl⟩)⟩

private lemma not_mem_cell_of_mem_face {d : ℕ} {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (M : AdmissibleMesh d Ω ΓD ΓN) {σ : M.Face} {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ M.face σ) (C : M.Cell) : z ∉ M.cell C := by
  obtain ⟨C₀, hC₀⟩ := M.incidentCells_nonempty σ
  have hσC₀ := M.mem_incidentCells_iff.1 hC₀
  have hfrC₀ : z ∈ frontier (M.cell C₀) := M.frontier_cell_eq C₀ ▸ mem_biUnion hσC₀ hz
  intro hzC
  by_cases hCC₀ : C = C₀
  · subst hCC₀; exact hfrC₀.2 (mem_interior_iff_mem_nhds.2 ((M.isOpen_cell C).mem_nhds hzC))
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (M.isOpen_cell C) _ hzC
    obtain ⟨y, hyC₀, hyd⟩ := Metric.mem_closure_iff.1 hfrC₀.1 r hr
    exact (M.cell_pairwise_disjoint hCC₀).le_bot ⟨hball (by rwa [mem_ball, dist_comm]), hyC₀⟩

private lemma crossing_intFace_ray {d : ℕ} {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (M : AdmissibleMesh d Ω ΓD ΓN) {x e : EuclideanSpace ℝ (Fin d)} {a s₀ b : ℝ}
    (has₀ : a < s₀) (hs₀b : s₀ < b) {σ : M.Face} (hxσ : x + s₀ • e ∈ M.face σ)
    (huniq : ∀ σ' : M.Face, x + s₀ • e ∈ M.face σ' → σ' = σ)
    {K L : M.Cell} (hK_seg : ∀ s ∈ Ioo a s₀, x + s • e ∈ M.cell K)
    (hL_seg : ∀ s ∈ Ioo s₀ b, x + s • e ∈ M.cell L) :
    K ≠ L ∧ σ ∈ M.intFaces ∧ σ ∈ M.cellFaces K ∧ σ ∈ M.cellFaces L ∧
      0 < ⟪e, M.outNormal K σ⟫ := by
  have hclK : x + s₀ • e ∈ closure (M.cell K) := (mem_closure_of_seg_Ioo_ray has₀ hK_seg).2
  have hclL : x + s₀ • e ∈ closure (M.cell L) := (mem_closure_of_seg_Ioo_ray hs₀b hL_seg).1
  have hσK : σ ∈ M.cellFaces K := by
    have hfrK : x + s₀ • e ∈ frontier (M.cell K) :=
      ⟨hclK, fun hi ↦ not_mem_cell_of_mem_face M hxσ K (interior_subset hi)⟩
    obtain ⟨σ', hσ'K, hxσ'⟩ := mem_iUnion₂.1 (M.frontier_cell_eq K ▸ hfrK)
    rwa [← huniq σ' hxσ']
  have hσL : σ ∈ M.cellFaces L := by
    have hfrL : x + s₀ • e ∈ frontier (M.cell L) :=
      ⟨hclL, fun hi ↦ not_mem_cell_of_mem_face M hxσ L (interior_subset hi)⟩
    obtain ⟨σ', hσ'L, hxσ'⟩ := mem_iUnion₂.1 (M.frontier_cell_eq L ▸ hfrL)
    rwa [← huniq σ' hxσ']
  let s₁ := (a + s₀) / 2
  have hs₁ : s₁ ∈ Ioo a s₀ := ⟨by dsimp [s₁]; linarith, by dsimp [s₁]; linarith⟩
  have hposK : 0 < ⟪(x + s₀ • e) - (x + s₁ • e), M.outNormal K σ⟫ :=
    M.outNormal_strict_outward K σ hσK _ (hK_seg s₁ hs₁) _ hxσ
  rw [show (x + s₀ • e) - (x + s₁ • e) = (s₀ - s₁) • e by module, real_inner_smul_left] at hposK
  have hinner_pos : 0 < ⟪e, M.outNormal K σ⟫ := by
    have : 0 < s₀ - s₁ := by linarith [hs₁.2]
    nlinarith
  let s₂ := (s₀ + b) / 2
  have hs₂ : s₂ ∈ Ioo s₀ b := ⟨by dsimp [s₂]; linarith, by dsimp [s₂]; linarith⟩
  have hposL : 0 < ⟪(x + s₀ • e) - (x + s₂ • e), M.outNormal L σ⟫ :=
    M.outNormal_strict_outward L σ hσL _ (hL_seg s₂ hs₂) _ hxσ
  rw [show (x + s₀ • e) - (x + s₂ • e) = (s₀ - s₂) • e by module, real_inner_smul_left] at hposL
  have hinnerL_neg : ⟪e, M.outNormal L σ⟫ < 0 := by
    have : s₀ - s₂ < 0 := by linarith [hs₂.1]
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

private lemma pointwise_ray_telescoping {d : ℕ} {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (M : AdmissibleMesh d Ω ΓD ΓN) {x e : EuclideanSpace ℝ (Fin d)} {R t : ℝ}
    (he : ‖e‖ = 1) (ht0 : 0 < t) (htR : t ≤ R)
    (hx_good : x ∉ badRaySet M e R)
    (hseg_Ω : ∀ s ∈ Ico (0 : ℝ) t, x + s • e ∈ Ω)
    (hexit : x + t • e ∈ ΓD) :
    ∃ F : Finset M.Face,
      (∀ σ ∈ F, σ ∈ M.intFaces ∨ σ ∈ M.dirFaces) ∧
      (∀ σ ∈ F, (∃ s ∈ Icc (0 : ℝ) R, x + s • e ∈ M.face σ) ∧ 0 < |⟪e, M.faceNormal σ⟫|) ∧
      (∀ u : M.Cell → ℝ,
        |M.cellInterp u x| ≤
          ∑ σ ∈ F, |u (M.faceCell σ) - M.mirror u (fun _ ↦ 0) (M.faceCell σ) σ|) ∧
      ∑ σ ∈ F, M.distFace σ * |⟪e, M.faceNormal σ⟫| ≤ Metric.diam Ω := by
  classical
  have hx_not_fr0 : ∀ K : M.Cell, x ∉ frontier (M.cell K) := fun K h ↦
    hx_good (Or.inl (Or.inl (mem_iUnion.2 ⟨K, h⟩)))
  have hx_not_ortho : ∀ σ : M.Face, ⟪e, M.faceNormal σ⟫ = 0 →
      ¬ ∃ s ∈ Icc (0 : ℝ) R, x + s • e ∈ M.face σ := fun σ ho hsw ↦
    hx_good (Or.inl (Or.inr (mem_iUnion.2 ⟨σ, mem_iUnion.2 ⟨ho, hsw⟩⟩)))
  have hx_not_ridge : ∀ σ σ' : M.Face, σ ≠ σ' →
      ∀ s ∈ Icc (0 : ℝ) R, x + s • e ∉ M.face σ ∩ M.face σ' :=
    fun σ σ' hne s hs hmem ↦
      hx_good (Or.inr (mem_iUnion.2 ⟨σ, mem_iUnion.2 ⟨σ', mem_iUnion.2 ⟨hne, s, hs, hmem⟩⟩⟩))
  have h_unique_time (σ : M.Face) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc (0 : ℝ) R)
      (h1 : x + s₁ • e ∈ M.face σ) (h2 : x + s₂ • e ∈ M.face σ) : s₁ = s₂ := by
    have horth_ne : ⟪e, M.faceNormal σ⟫ ≠ 0 := fun ho ↦ hx_not_ortho σ ho ⟨s₁, hs₁, h1⟩
    have eq1 := (M.face_subset_hyperplane σ h1).out
    have eq2 := (M.face_subset_hyperplane σ h2).out
    rw [inner_add_left, real_inner_smul_left] at eq1 eq2
    exact mul_right_cancel₀ horth_ne (by linarith)
  obtain ⟨σD, hσD_dir, hx_σD⟩ := mem_iUnion₂.1 (M.iUnion_dirFaces.symm ▸ hexit)
  have hσD_uniq : ∀ σ' : M.Face, x + t • e ∈ M.face σ' → σ' = σD := fun σ' hσ' ↦ by
    by_contra hne
    exact hx_not_ridge σ' σD hne t ⟨ht0.le, htR⟩ ⟨hσ', hx_σD⟩
  let Fint : Finset M.Face := Finset.univ.filter fun σ ↦
    ∃ s ∈ Ioo (0 : ℝ) t, x + s • e ∈ M.face σ
  have hσD_not_Fint : σD ∉ Fint := by
    intro hmem
    obtain ⟨s, hs, hxs⟩ := (Finset.mem_filter.1 hmem).2
    have heq := h_unique_time σD ⟨hs.1.le, hs.2.le.trans htR⟩ hxs hx_σD
    linarith [hs.2]
  have hFint_time : ∀ σ ∈ Fint, ∃! s : ℝ, s ∈ Ioo (0 : ℝ) t ∧ x + s • e ∈ M.face σ :=
    fun σ hσ ↦ by
      obtain ⟨s, hs, hxσ⟩ := (Finset.mem_filter.1 hσ).2
      exact ⟨s, ⟨hs, hxσ⟩, fun s' ⟨_, hxσ'⟩ ↦
        (h_unique_time σ ⟨hs.1.le, hs.2.le.trans htR⟩ hxσ hxσ').symm⟩
  let sOf (σ : M.Face) : ℝ := if h : σ ∈ Fint then (hFint_time σ h).choose else 0
  have hsOf_spec {σ : M.Face} (hσ : σ ∈ Fint) :
      sOf σ ∈ Ioo (0 : ℝ) t ∧ x + sOf σ • e ∈ M.face σ := by
    dsimp [sOf]; rw [dite_eq_left hσ]; exact (hFint_time σ hσ).choose_spec.1
  have hsOf_inj : Set.InjOn sOf Fint := fun σ₁ hσ₁ σ₂ hσ₂ heq ↦ by
    by_contra hne
    have h1 := (hsOf_spec hσ₁).2
    have h2 := heq ▸ (hsOf_spec hσ₂).2
    exact hx_not_ridge σ₁ σ₂ hne (sOf σ₁)
      ⟨(hsOf_spec hσ₁).1.1.le, (hsOf_spec hσ₁).1.2.le.trans htR⟩ ⟨h1, h2⟩
  let Tset : Finset ℝ := Fint.image sOf
  let k := Tset.card
  let tOrd : Fin k ≃o Tset := Tset.orderIsoOfFin rfl
  let p : Fin (k + 2) → ℝ := fun j ↦
    if hj0 : j.1 = 0 then 0
    else if hj1 : j.1 = k + 1 then t
    else (tOrd ⟨j.1 - 1, by omega⟩ : ℝ)
  have hp_zero : p 0 = 0 := by simp [p]
  have hp_last : p (Fin.last (k + 1)) = t := by simp [p]
  have hp_strict : StrictMono p := by
    intro a b hab
    change a.1 < b.1 at hab
    dsimp only [p]
    split_ifs with ha0 ha1 hb0 hb1 hb0' hb1'
    · omega
    · exact ht0
    · obtain ⟨σ, hσ, hval⟩ := Finset.mem_image.1 (tOrd ⟨b.1 - 1, _⟩).2
      rw [← hval]; exact (hsOf_spec hσ).1.1
    · omega
    · omega
    · omega
    · omega
    · obtain ⟨σ, hσ, hval⟩ := Finset.mem_image.1 (tOrd ⟨a.1 - 1, _⟩).2
      rw [← hval]; exact (hsOf_spec hσ).1.2
    · exact tOrd.strictMono (by change a.1 - 1 < b.1 - 1; omega)
  have hp_mem_Icc (j : Fin (k + 2)) : p j ∈ Icc (0 : ℝ) t :=
    ⟨hp_zero ▸ hp_strict.monotone (Fin.zero_le j), hp_last ▸ hp_strict.monotone (Fin.le_last j)⟩
  have h_no_face (j : Fin (k + 1)) (s : ℝ) (hs : s ∈ Ioo (p j.castSucc) (p j.succ))
      (σ : M.Face) : x + s • e ∉ M.face σ := by
    intro hxσ
    have hs_ioo : s ∈ Ioo (0 : ℝ) t :=
      ⟨(hp_mem_Icc j.castSucc).1.trans_lt hs.1, hs.2.trans_le (hp_mem_Icc j.succ).2⟩
    have hσF : σ ∈ Fint := Finset.mem_filter.2 ⟨Finset.mem_univ σ, s, hs_ioo, hxσ⟩
    have hs_eq : s = sOf σ := by
      have h1 := (hFint_time σ hσF).choose_spec.2 s ⟨hs_ioo, hxσ⟩
      dsimp [sOf]; rw [dite_eq_left hσF]; exact h1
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
      ∃ K : M.Cell, ∀ s ∈ Ioo (p j.castSucc) (p j.succ), x + s • e ∈ M.cell K :=
    exists_cell_of_open_interval_avoid_faces_ray M (hp_strict j.castSucc_lt_succ)
      (fun s hs ↦ hseg_Ω s ⟨(hp_mem_Icc j.castSucc).1.trans hs.1.le,
        hs.2.trans_le (hp_mem_Icc j.succ).2⟩) (h_no_face j)
  choose C_of hC_of using h_cell_interval
  have hx0_mem : x ∈ M.cell (C_of 0) := by
    have hcl := (mem_closure_of_seg_Ioo_ray
      (hp_strict (Fin.castSucc_lt_succ (i := (0 : Fin (k + 1))))) (hC_of 0)).1
    rw [Fin.castSucc_zero, hp_zero, zero_smul, add_zero] at hcl
    rcases (closure_eq_interior_union_frontier (s := M.cell (C_of 0)) ▸ hcl) with hi | hfr
    · exact (M.isOpen_cell _).interior_eq ▸ hi
    · exact absurd hfr (hx_not_fr0 _)
  have hσD_cell : σD ∈ M.cellFaces (C_of (Fin.last k)) := by
    have hcl := (mem_closure_of_seg_Ioo_ray (hp_strict (Fin.castSucc_lt_succ (i := Fin.last k)))
      (hC_of (Fin.last k))).2
    rw [show p (Fin.last k).succ = t from hp_last] at hcl
    have hfr : x + t • e ∈ frontier (M.cell (C_of (Fin.last k))) :=
      ⟨hcl, fun hi ↦ not_mem_cell_of_mem_face M hx_σD _ (interior_subset hi)⟩
    obtain ⟨σ', hσ'C, hxσ'⟩ := mem_iUnion₂.1 (M.frontier_cell_eq _ ▸ hfr)
    rwa [← hσD_uniq σ' hxσ']
  have hσD_inner_pos : 0 < ⟪e, M.outNormal (C_of (Fin.last k)) σD⟫ := by
    let jlast := Fin.last k
    let sMid := (p jlast.castSucc + t) / 2
    have hlt : p jlast.castSucc < t := hp_last ▸ hp_strict jlast.castSucc_lt_succ
    have hsMid : sMid ∈ Ioo (p jlast.castSucc) (p jlast.succ) := by
      rw [show p jlast.succ = t from hp_last]
      exact ⟨by dsimp [sMid]; linarith, by dsimp [sMid]; linarith⟩
    have hpos := M.outNormal_strict_outward _ σD hσD_cell _ (hC_of jlast sMid hsMid) _ hx_σD
    rw [show (x + t • e) - (x + sMid • e) = (t - sMid) • e by module, real_inner_smul_left] at hpos
    have : 0 < t - sMid := by dsimp [sMid]; linarith
    nlinarith
  have hσD_fc : M.faceCell σD = C_of (Fin.last k) :=
    Finset.mem_singleton.1 (M.incidentCells_ext
      (M.not_mem_intFaces_of_dir_or_neu (Or.inl hσD_dir)) hσD_cell ▸
        M.faceCell_mem_incidentCells σD)
  have hbij_face (i : Fin k) : ∃! σ : M.Face, σ ∈ Fint ∧ sOf σ = (tOrd i : ℝ) := by
    obtain ⟨σ, hσ, hval⟩ := Finset.mem_image.1 (tOrd i).2
    exact ⟨σ, ⟨hσ, hval⟩, fun σ' ⟨hσ', hval'⟩ ↦ hsOf_inj hσ' hσ (hval'.trans hval.symm)⟩
  let σOf (i : Fin k) : M.Face := (hbij_face i).choose
  have hσOf_mem (i : Fin k) : σOf i ∈ Fint := (hbij_face i).choose_spec.1.1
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
        0 < ⟪e, M.outNormal (C_of jL) (σOf i)⟫ := by
    intro jL jR
    have hpsucc : p jL.succ = sOf (σOf i) := hp_mid i
    have hpcast : p jR.castSucc = sOf (σOf i) := hp_mid i
    refine crossing_intFace_ray M
      (hpsucc ▸ hp_strict jL.castSucc_lt_succ)
      (hpcast ▸ hp_strict jR.castSucc_lt_succ)
      (hsOf_spec (hσOf_mem i)).2
      (fun σ' hxσ' ↦ by_contra fun hne ↦ hx_not_ridge σ' (σOf i) hne _
        ⟨(hsOf_spec (hσOf_mem i)).1.1.le, (hsOf_spec (hσOf_mem i)).1.2.le.trans htR⟩
        ⟨hxσ', (hsOf_spec (hσOf_mem i)).2⟩)
      (fun s hs ↦ hC_of jL s (hpsucc.symm ▸ hs))
      (fun s hs ↦ hC_of jR s (hpcast.symm ▸ hs))
  let eF : Fin k ≃ Fint :=
    { toFun := fun i ↦ ⟨σOf i, hσOf_mem i⟩
      invFun := fun σ ↦ tOrd.symm ⟨sOf σ.1, Finset.mem_image_of_mem sOf σ.2⟩
      left_inv := fun i ↦ by simp [hsOf_σOf]
      right_inv := fun ⟨σ, hσ⟩ ↦ Subtype.ext <| by
        set i := tOrd.symm ⟨sOf σ, Finset.mem_image_of_mem sOf hσ⟩
        have hti : (tOrd i : ℝ) = sOf σ :=
          congrArg Subtype.val (tOrd.apply_symm_apply ⟨sOf σ, Finset.mem_image_of_mem sOf hσ⟩)
        exact ((hbij_face i).choose_spec.2 σ ⟨hσ, hti.symm⟩).symm }
  let F : Finset M.Face := insert σD Fint
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro σ hσ
    rcases Finset.mem_insert.1 hσ with rfl | hσint
    · exact Or.inr hσD_dir
    · obtain ⟨i, hi⟩ := eF.surjective ⟨σ, hσint⟩
      have h := (hcross i).2.1
      rw [show σOf i = σ from congrArg Subtype.val hi] at h
      exact Or.inl h
  · intro σ hσ
    rcases Finset.mem_insert.1 hσ with rfl | hσint
    · refine ⟨⟨t, ⟨ht0.le, htR⟩, hx_σD⟩, ?_⟩
      rcases M.outNormal_parallel _ σ hσD_cell with hp | hn
      · rw [hp] at hσD_inner_pos; exact abs_pos.2 hσD_inner_pos.ne'
      · rw [hn, inner_neg_right] at hσD_inner_pos; exact abs_pos.2 (by linarith)
    · obtain ⟨i, hi⟩ := eF.surjective ⟨σ, hσint⟩
      have hσ_eq : σOf i = σ := congrArg Subtype.val hi
      obtain ⟨_, _, hK, _, hpos⟩ := hcross i
      rw [hσ_eq] at hK hpos
      refine ⟨⟨sOf σ, ⟨(hsOf_spec hσint).1.1.le, (hsOf_spec hσint).1.2.le.trans htR⟩,
        (hsOf_spec hσint).2⟩, ?_⟩
      rcases M.outNormal_parallel _ σ hK with hp | hn
      · rw [hp] at hpos; exact abs_pos.2 hpos.ne'
      · rw [hn, inner_neg_right] at hpos; exact abs_pos.2 (by linarith)
  · intro u
    rw [M.cellInterp_apply_of_mem u hx0_mem, Finset.sum_insert hσD_not_Fint]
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
            Fin.ext_iff]; omega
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
    have hsum_eq : ∑ i : Fin k, |u (C_of ⟨i.1 + 1, by omega⟩) - u (C_of ⟨i.1, by omega⟩)| =
        ∑ σ ∈ Fint, |u (M.faceCell σ) - M.mirror u (fun _ ↦ 0) (M.faceCell σ) σ| := by
      rw [← Finset.sum_coe_sort Fint, ← Equiv.sum_comp eF]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [eF]
      obtain ⟨hKL, hint, hK, hL, -⟩ := hcross i
      have hfc := M.mem_cellFaces_faceCell (σOf i)
      obtain ⟨_, _, _, hiff, -⟩ := M.intFaces_spec (σOf i) hint
      obtain ⟨L', hne', hL'⟩ := M.otherCell_of_mem_intFaces hint hfc
      rw [M.mirror_int u (fun _ ↦ 0) hint hne' hfc hL']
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
    have hdir_term : |u (M.faceCell σD) - M.mirror u (fun _ ↦ 0) (M.faceCell σD) σD| =
        |u (C_of (Fin.last k))| := by
      rw [M.mirror_dir u (fun _ ↦ 0) _ hσD_dir, sub_zero, hσD_fc]
    rw [hdir_term, ← hsum_eq]
    calc |u (C_of 0)|
        = |u (C_of (Fin.last k)) - (u (C_of (Fin.last k)) - u (C_of 0))| := by ring_nf
      _ ≤ |u (C_of (Fin.last k))| + |u (C_of (Fin.last k)) - u (C_of 0)| := abs_sub _ _
      _ ≤ |u (C_of (Fin.last k))| +
            ∑ i : Fin k, |u (C_of ⟨i.1 + 1, by omega⟩) - u (C_of ⟨i.1, by omega⟩)| :=
          add_le_add_right h1 _
  · rw [Finset.sum_insert hσD_not_Fint, ← Finset.sum_coe_sort Fint, ← Equiv.sum_comp eF]
    have hterm (i : Fin k) :
        M.distFace (σOf i) * |⟪e, M.faceNormal (σOf i)⟫| =
          ⟪e, M.center (C_of ⟨i.1 + 1, by omega⟩) - M.center (C_of ⟨i.1, by omega⟩)⟫ := by
      obtain ⟨hKL, hint, hK, hL, hpos⟩ := hcross i
      have horth_eq : |⟪e, M.faceNormal (σOf i)⟫| =
          ⟪e, M.outNormal (C_of ⟨i.1, by omega⟩) (σOf i)⟫ := by
        rcases M.outNormal_parallel _ (σOf i) hK with hp | hn
        · rw [hp] at hpos ⊢; exact abs_of_pos hpos
        · rw [hn, inner_neg_right] at hpos ⊢; rw [abs_of_neg (by linarith)]
      rw [horth_eq, M.center_sub_center_eq_distFace_smul hint hKL hK hL, real_inner_smul_right]
    have hdir_dist :
        M.distFace σD * |⟪e, M.faceNormal σD⟫| =
          ⟪e, M.boundaryProj (C_of (Fin.last k)) σD - M.center (C_of (Fin.last k))⟫ := by
      have horth_eq : |⟪e, M.faceNormal σD⟫| = ⟪e, M.outNormal (C_of (Fin.last k)) σD⟫ := by
        rcases M.outNormal_parallel _ σD hσD_cell with hp | hn
        · rw [hp] at hσD_inner_pos ⊢; exact abs_of_pos hσD_inner_pos
        · rw [hn, inner_neg_right] at hσD_inner_pos ⊢; rw [abs_of_neg (by linarith)]
      rw [horth_eq, M.distFace_ext_eq (M.not_mem_intFaces_of_dir_or_neu (Or.inl hσD_dir)) hσD_cell,
        M.boundaryProj_def, add_sub_cancel_left, real_inner_smul_right]
    simp_rw [eF, Equiv.coe_fn_mk, hterm]
    have hsum_tel : ∀ m : ℕ, (hm : m ≤ k) →
        (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < m),
            ⟪e, M.center (C_of ⟨i.1 + 1, by omega⟩) - M.center (C_of ⟨i.1, by omega⟩)⟫) =
          ⟪e, M.center (C_of ⟨m, by omega⟩) - M.center (C_of 0)⟫ := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hmk : m < k := Nat.lt_of_succ_le hm
        have hset : (Finset.univ.filter fun i : Fin k ↦ i.1 < m + 1) =
            insert ⟨m, hmk⟩ (Finset.univ.filter fun i : Fin k ↦ i.1 < m) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        have hnot : (⟨m, hmk⟩ : Fin k) ∉ Finset.univ.filter (fun i : Fin k ↦ i.1 < m) := by simp
        rw [hset, Finset.sum_insert hnot, ih hmk.le, ← inner_add_right]
        congr 1; abel
    have hsum_all := hsum_tel k le_rfl
    simp only [Fin.is_lt, Finset.filter_true_of_mem (fun _ _ ↦ trivial)] at hsum_all
    have hlast_eq : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := rfl
    rw [hdir_dist, hsum_all, hlast_eq, ← inner_add_right,
      show (M.boundaryProj (C_of (Fin.last k)) σD - M.center (C_of (Fin.last k))) +
          (M.center (C_of (Fin.last k)) - M.center (C_of 0)) =
        M.boundaryProj (C_of (Fin.last k)) σD - M.center (C_of 0) by abel]
    have hproj_cl : M.boundaryProj (C_of (Fin.last k)) σD ∈ closure Ω :=
      frontier_subset_closure ((M.dirFaces_spec σD hσD_dir).2.1
        (M.boundaryProj_mem_and_dist (Or.inl hσD_dir) hσD_cell).1)
    have hc0_cl : M.center (C_of 0) ∈ closure Ω :=
      subset_closure (M.cell_subset _ (M.center_mem _))
    calc ⟪e, M.boundaryProj (C_of (Fin.last k)) σD - M.center (C_of 0)⟫
        ≤ ‖e‖ * ‖M.boundaryProj (C_of (Fin.last k)) σD - M.center (C_of 0)‖ :=
          real_inner_le_norm _ _
      _ = dist (M.boundaryProj (C_of (Fin.last k)) σD) (M.center (C_of 0)) := by
          rw [he, one_mul, dist_eq_norm]
      _ ≤ Metric.diam (closure Ω) :=
          Metric.dist_le_diam_of_mem (isBounded_domain M).closure hproj_cl hc0_cl
      _ = Metric.diam Ω := Metric.diam_closure Ω

namespace AdmissibleMesh

variable {d : ℕ} {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))} (M : AdmissibleMesh d Ω ΓD ΓN)

/-- **Ray-to-Dirichlet $L^2$ bound (`[EGH00, Lemma 9.1]`)**:
let `e` be a unit vector, `R > 0`, and `S ⊆ Ω` be measurable such that for every `x ∈ S`, the ray
`s ↦ x + s • e` stays in `Ω` on `[0, t)` and hits `ΓD` at some `t ∈ (0, R]`. Then for every
discrete cell field `u : M.Cell → ℝ`,
$\int_S (u_{\mathcal{T}}(x))^2\,dx \le (\mathrm{diam}\,\Omega)\, R \, |u|_{1, \mathcal{T}}^2$
(with zero Dirichlet boundary values). -/
theorem setIntegral_sq_cellInterp_le_of_rayExit {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_meas : MeasurableSet S) {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) {R : ℝ}
    (hR : 0 < R)
    (hray : ∀ x ∈ S, ∃ t ∈ Ioc (0 : ℝ) R, (∀ s ∈ Ico (0 : ℝ) t, x + s • e ∈ Ω) ∧ x + t • e ∈ ΓD)
    (u : M.Cell → ℝ) :
    ∫ x in S, (M.cellInterp u x) ^ 2 ≤
      Metric.diam Ω * R * M.discreteH1SeminormSq u (fun _ ↦ 0) := by
  classical
  let D : Finset M.Face := (M.intFaces ∪ M.dirFaces).filter fun σ ↦ 0 < |⟪e, M.faceNormal σ⟫|
  let prism (σ : M.Face) : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∃ s ∈ Icc (0 : ℝ) R, x + s • e ∈ M.face σ}
  let g (σ : M.Face) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
    (prism σ).indicator
      (fun _ ↦ (u (M.faceCell σ) - M.mirror u (fun _ ↦ 0) (M.faceCell σ) σ) ^ 2 /
        (M.distFace σ * |⟪e, M.faceNormal σ⟫|)) x
  have hg_nonneg (σ : M.Face) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ g σ x := by
    dsimp [g]; by_cases hx : x ∈ prism σ
    · rw [indicator_of_mem hx]
      exact div_nonneg (sq_nonneg _) (mul_nonneg (M.distFace_pos σ).le (abs_nonneg _))
    · simp [hx]
  have hprism_cpt (σ : M.Face) : IsCompact (prism σ) :=
    isCompact_rayPrism (M.face σ) (M.isCompact_face σ) e R
  have hg_int (σ : M.Face) : Integrable (g σ) volume :=
    (integrable_indicator_iff (hprism_cpt σ).measurableSet).2
      (integrableOn_const (hprism_cpt σ).measure_lt_top.ne)
  have hae_bad : ∀ᵐ x ∂volume.restrict S, x ∉ badRaySet M e R := by
    rw [ae_iff, Measure.restrict_apply' hS_meas]
    exact measure_mono_null (fun x hx ↦ not_not.1 hx.1) (volume_badRaySet_eq_zero M e hR)
  have hae_le : ∀ᵐ x ∂volume.restrict S,
      (M.cellInterp u x) ^ 2 ≤ Metric.diam Ω * ∑ σ ∈ D, g σ x := by
    filter_upwards [ae_restrict_mem hS_meas, hae_bad] with x hxS hx_good
    obtain ⟨t, ⟨ht0, htR⟩, hseg, hexit⟩ := hray x hxS
    obtain ⟨F, hF_sub0, hF_spec, hF_val, hF_tel⟩ :=
      pointwise_ray_telescoping M he ht0 htR hx_good hseg hexit
    have hF_sub : F ⊆ D := fun σ hσ ↦
      Finset.mem_filter.2 ⟨Finset.mem_union.2 (hF_sub0 σ hσ), (hF_spec σ hσ).2⟩
    set w := fun σ : M.Face ↦ M.distFace σ * |⟪e, M.faceNormal σ⟫|
    set δu := fun σ : M.Face ↦ |u (M.faceCell σ) - M.mirror u (fun _ ↦ 0) (M.faceCell σ) σ|
    have hw_pos : ∀ σ ∈ F, 0 < w σ := fun σ hσ ↦
      mul_pos (M.distFace_pos σ) (hF_spec σ hσ).2
    have hcs : (∑ σ ∈ F, δu σ) ^ 2 ≤ (∑ σ ∈ F, w σ) * ∑ σ ∈ F, δu σ ^ 2 / w σ := by
      have hrw : ∑ σ ∈ F, δu σ = ∑ σ ∈ F, Real.sqrt (w σ) * (δu σ / Real.sqrt (w σ)) :=
        Finset.sum_congr rfl fun σ hσ ↦ by
          rw [mul_div_cancel₀ _ (Real.sqrt_pos.2 (hw_pos σ hσ)).ne']
      rw [hrw]
      refine (Finset.sum_mul_sq_le_sq_mul_sq F (fun σ ↦ Real.sqrt (w σ))
        (fun σ ↦ δu σ / Real.sqrt (w σ))).trans_eq ?_
      congr 1
      · exact Finset.sum_congr rfl fun σ hσ ↦ Real.sq_sqrt (hw_pos σ hσ).le
      · exact Finset.sum_congr rfl fun σ hσ ↦ by rw [div_pow, Real.sq_sqrt (hw_pos σ hσ).le]
    have hsum_F_le : ∑ σ ∈ F, δu σ ^ 2 / w σ ≤ ∑ σ ∈ D, g σ x := by
      have heqF : ∑ σ ∈ F, δu σ ^ 2 / w σ = ∑ σ ∈ F, g σ x :=
        Finset.sum_congr rfl fun σ hσ ↦ by
          dsimp [g, δu, w, prism]
          rw [indicator_of_mem (hF_spec σ hσ).1, sq_abs]
      rw [heqF]
      exact Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun σ _ _ ↦ hg_nonneg σ x
    calc (M.cellInterp u x) ^ 2
        = |M.cellInterp u x| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ σ ∈ F, δu σ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hF_val u) 2
      _ ≤ (∑ σ ∈ F, w σ) * ∑ σ ∈ F, δu σ ^ 2 / w σ := hcs
      _ ≤ Metric.diam Ω * ∑ σ ∈ D, g σ x :=
          mul_le_mul hF_tel hsum_F_le
            (Finset.sum_nonneg fun σ hσ ↦ div_nonneg (sq_nonneg _) (hw_pos σ hσ).le)
            Metric.diam_nonneg
  have hint_lhs : IntegrableOn (fun x ↦ (M.cellInterp u x) ^ 2) S volume := by
    have h2 : Integrable (fun x ↦ (M.cellInterp u x) ^ 2) volume := by
      have hm := (M.memLp_cellInterp u 2 le_rfl).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
      simpa only [Real.norm_eq_abs, sq_abs] using hm
    exact h2.integrableOn
  have hint_sum_all : Integrable (fun x ↦ ∑ σ ∈ D, g σ x) volume := by
    have hfn : (fun x ↦ ∑ σ ∈ D, g σ x) = ∑ σ ∈ D, g σ := by ext x; simp
    rw [hfn]
    exact Finset.induction_on D (by simp) fun σ t hσt iht ↦ by
      rw [Finset.sum_insert hσt]; exact (hg_int σ).add iht
  calc ∫ x in S, (M.cellInterp u x) ^ 2
      ≤ ∫ x in S, Metric.diam Ω * ∑ σ ∈ D, g σ x :=
        integral_mono_ae hint_lhs (hint_sum_all.const_mul _).integrableOn hae_le
    _ = Metric.diam Ω * ∫ x in S, ∑ σ ∈ D, g σ x := integral_const_mul _ _
    _ ≤ Metric.diam Ω * ∫ x, ∑ σ ∈ D, g σ x :=
        mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hint_sum_all
            (Eventually.of_forall fun x ↦ Finset.sum_nonneg fun σ _ ↦ hg_nonneg σ x))
          Metric.diam_nonneg
    _ = Metric.diam Ω * (R * ∑ σ ∈ D, M.transmissivity σ *
          (u (M.faceCell σ) - M.mirror u (fun _ ↦ 0) (M.faceCell σ) σ) ^ 2) := by
        congr 1
        have hsum_int : ∀ t : Finset M.Face, t ⊆ D →
            ∫ x, (∑ σ ∈ t, g σ x) =
              R * ∑ σ ∈ t, M.transmissivity σ *
                (u (M.faceCell σ) - M.mirror u (fun _ ↦ 0) (M.faceCell σ) σ) ^ 2 := by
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
            rw [integral_add (hg_int σ) ht_int, iht (Finset.insert_subset_iff.1 ht).2, mul_add]
            congr 1
            dsimp [g]
            rw [integral_indicator (hprism_cpt σ).measurableSet, setIntegral_const, smul_eq_mul,
              show prism σ = M.faceSweep σ (R • e) from rayPrism_eq_faceSweep M σ e hR,
              M.volume_real_faceSweep σ (R • e), real_inner_smul_left, abs_mul, abs_of_pos hR,
              M.transmissivity_def]
            have hpos : 0 < |⟪e, M.faceNormal σ⟫| :=
              (Finset.mem_filter.1 ((Finset.insert_subset_iff.1 ht).1)).2
            have hd_ne := (M.distFace_pos σ).ne'
            have hp_ne := hpos.ne'
            field_simp
        exact hsum_int D Subset.rfl
    _ ≤ Metric.diam Ω * R * M.discreteH1SeminormSq u (fun _ ↦ 0) := by
        rw [mul_assoc, M.discreteH1SeminormSq_eq_sum_univ]
        refine mul_le_mul_of_nonneg_left ?_ Metric.diam_nonneg
        refine mul_le_mul_of_nonneg_left ?_ hR.le
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D) fun σ _ _ ↦
          mul_nonneg (M.transmissivity_pos σ).le (sq_nonneg _)

/-- **Full-Dirichlet discrete Poincaré inequality (`[EGH00, Lemma 9.1]`)**:
on an open domain `Ω` whose boundary is partitioned by `ΓD ∪ closure ΓN` with `M.neuFaces = ∅`,
$\int_\Omega (u_{\mathcal{T}}(x))^2\,dx \le (\mathrm{diam}\,\Omega)^2\, |u|_{1, \mathcal{T}}^2$
for every discrete cell field `u : M.Cell → ℝ`, with constant independent of the mesh `M`. -/
theorem setIntegral_sq_cellInterp_le_of_neuFaces_empty (hΩ_open : IsOpen Ω)
    (hpart : frontier Ω ⊆ ΓD ∪ closure ΓN) (hneu : M.neuFaces = ∅) (u : M.Cell → ℝ) :
    ∫ x in Ω, (M.cellInterp u x) ^ 2 ≤
      (Metric.diam Ω) ^ 2 * M.discreteH1SeminormSq u (fun _ ↦ 0) := by
  have hfr_sub : frontier Ω ⊆ ΓD := by
    have hcl_empty : closure ΓN = ∅ := by
      rw [← M.iUnion_neuFaces, hneu]; simp
    simpa [hcl_empty] using hpart
  have hΩ_bdd : Bornology.IsBounded Ω := isBounded_domain M
  have hdiam_pos : 0 < Metric.diam Ω := diam_domain_pos M
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, M.dim_pos⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  rw [sq]
  refine M.setIntegral_sq_cellInterp_le_of_rayExit hΩ_open.measurableSet he hdiam_pos ?_ u
  intro x hxΩ
  let E : Set ℝ := {s : ℝ | 0 ≤ s ∧ x + s • e ∉ Ω}
  have hE_ne : E.Nonempty := by
    refine ⟨Metric.diam Ω + 1, by linarith, fun hmem ↦ ?_⟩
    have hdist : dist (x + (Metric.diam Ω + 1) • e) x ≤ Metric.diam Ω :=
      Metric.dist_le_diam_of_mem hΩ_bdd hmem hxΩ
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one,
      Real.norm_of_nonneg (by linarith)] at hdist
    linarith
  have hE_bdd : BddBelow E := ⟨0, fun _ hs ↦ hs.1⟩
  let t : ℝ := sInf E
  have ht_pos : 0 < t := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ_open x hxΩ
    have hr_le : r ≤ t := le_csInf hE_ne fun s ⟨hs0, hsnot⟩ ↦ by
      by_contra hlt; push Not at hlt
      refine hsnot (hball ?_)
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one,
        Real.norm_of_nonneg hs0]
      exact hlt
    exact hr.trans_le hr_le
  have hseg : ∀ s ∈ Ico (0 : ℝ) t, x + s • e ∈ Ω := fun s ⟨hs0, hst⟩ ↦ by
    by_contra hsnot
    exact (csInf_le hE_bdd ⟨hs0, hsnot⟩).not_gt hst
  have ht_cl : x + t • e ∈ closure Ω :=
    (mem_closure_of_seg_Ioo_ray ht_pos fun s hs ↦ hseg s ⟨hs.1.le, hs.2⟩).2
  have ht_not : x + t • e ∉ Ω := by
    intro hmem
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ_open (x + t • e) hmem
    obtain ⟨s, hsE, hst⟩ := exists_lt_of_csInf_lt hE_ne (lt_add_of_pos_right t hr)
    have hts : t ≤ s := csInf_le hE_bdd hsE
    refine hsE.2 (hball ?_)
    rw [mem_ball, dist_eq_norm, show (x + s • e) - (x + t • e) = (s - t) • e by module,
      norm_smul, he, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith
  have ht_le : t ≤ Metric.diam Ω := by
    have hdist : dist (x + t • e) x ≤ Metric.diam (closure Ω) :=
      Metric.dist_le_diam_of_mem hΩ_bdd.closure ht_cl (subset_closure hxΩ)
    rw [Metric.diam_closure Ω, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one,
      Real.norm_of_nonneg ht_pos.le] at hdist
    exact hdist
  exact ⟨t, ⟨ht_pos, ht_le⟩, hseg, hfr_sub ⟨ht_cl, by rwa [hΩ_open.interior_eq]⟩⟩

end AdmissibleMesh

end RayExit

/-! ### 2. Convex Poincaré--Wirtinger Inequality -/

section ConvexPoincareWirtinger

/-- **Convex discrete Poincaré--Wirtinger inequality**:
on any bounded measurable convex subset `U ⊆ Ω` with strictly positive Lebesgue measure,
letting $\bar u_U = \mathrm{vol}(U)^{-1} \int_U u_{\mathcal{T}}(y)\,dy$,
$\int_U (u_{\mathcal{T}}(x) - \bar u_U)^2\,dx
  \le \frac{\mathrm{vol}(\overline{B}(0, \mathrm{diam}\,U))}{2\,\mathrm{vol}(U)}\,
      \mathrm{diam}(U)\, (\mathrm{diam}(U) + 2\,\mathrm{diam}(\Omega))\,
      |u|_{1, \mathcal{T}}^2$,
with constant completely independent of the mesh `M`, `M.meshSize`, and `M.regularity`. -/
theorem AdmissibleMesh.setIntegral_sq_cellInterp_sub_avg_le_of_convex {d : ℕ}
    {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))} (M : AdmissibleMesh d Ω ΓD ΓN)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_meas : MeasurableSet U) (hU_conv : Convex ℝ U)
    (hU_sub : U ⊆ Ω) (hU_pos : 0 < volume.real U) (u : M.Cell → ℝ) (uDir : M.Face → ℝ) :
    let avgU := (volume.real U)⁻¹ * ∫ y in U, M.cellInterp u y
    ∫ x in U, (M.cellInterp u x - avgU) ^ 2 ≤
      (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) (Metric.diam U)) /
        (2 * volume.real U)) *
        (Metric.diam U * (Metric.diam U + 2 * Metric.diam Ω)) *
        M.discreteH1SeminormSq u uDir := by
  intro avgU
  have hΩ_bdd : Bornology.IsBounded Ω := isBounded_domain M
  have hU_bdd : Bornology.IsBounded U := hΩ_bdd.subset hU_sub
  have hU_lt_top : volume U < ⊤ := hU_bdd.measure_lt_top
  have hU_fin : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU_lt_top.ne
  have h2U_pos : 0 < 2 * volume.real U := by positivity
  let f : EuclideanSpace ℝ (Fin d) → ℝ := M.cellInterp u
  have hf_int : IntegrableOn f U volume := (M.integrable_cellInterp u).integrableOn
  have hf2_int : IntegrableOn (fun x ↦ (f x) ^ 2) U volume := by
    have h2 : Integrable (fun x ↦ (f x) ^ 2) volume := by
      have hm := (M.memLp_cellInterp u 2 le_rfl).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
      simpa only [Real.norm_eq_abs, sq_abs] using hm
    exact h2.integrableOn
  have hvar : ∫ x in U, (f x - avgU) ^ 2 =
      (2 * volume.real U)⁻¹ * ∫ x in U, ∫ y in U, (f y - f x) ^ 2 := by
    have hlhs : ∫ x in U, (f x - avgU) ^ 2 =
        (∫ x in U, (f x) ^ 2) - volume.real U * avgU ^ 2 := by
      have hexp : (fun x ↦ (f x - avgU) ^ 2) =
          fun x ↦ ((f x) ^ 2 - 2 * avgU * f x) + avgU ^ 2 := by ext x; ring
      have hsub_int : IntegrableOn (fun x ↦ (f x) ^ 2 - 2 * avgU * f x) U volume :=
        hf2_int.sub (hf_int.const_mul (2 * avgU))
      rw [hexp, integral_add (μ := volume.restrict U) hsub_int (integrableOn_const hU_lt_top.ne),
        integral_sub (μ := volume.restrict U) hf2_int (hf_int.const_mul (2 * avgU)),
        integral_const_mul, setIntegral_const, smul_eq_mul]
      have havg : ∫ x in U, f x = volume.real U * avgU := by
        dsimp [avgU, f]
        rw [← mul_assoc, mul_inv_cancel₀ hU_pos.ne', one_mul]
      rw [havg]; ring
    have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
        ∫ y in U, (f y - f x) ^ 2 =
          ((∫ y in U, (f y) ^ 2) - 2 * f x * (∫ y in U, f y)) + volume.real U * (f x) ^ 2 := by
      intro x
      have hexp : (fun y ↦ (f y - f x) ^ 2) =
          fun y ↦ ((f y) ^ 2 - 2 * f x * f y) + (f x) ^ 2 := by ext y; ring
      have hsub_int : IntegrableOn (fun y ↦ (f y) ^ 2 - 2 * f x * f y) U volume :=
        hf2_int.sub (hf_int.const_mul (2 * f x))
      rw [hexp, integral_add (μ := volume.restrict U) hsub_int (integrableOn_const hU_lt_top.ne),
        integral_sub (μ := volume.restrict U) hf2_int (hf_int.const_mul (2 * f x)),
        integral_const_mul, setIntegral_const, smul_eq_mul]
    have hrhs : ∫ x in U, ∫ y in U, (f y - f x) ^ 2 =
        2 * volume.real U * ((∫ x in U, (f x) ^ 2) - volume.real U * avgU ^ 2) := by
      simp_rw [hinner]
      have h1 : IntegrableOn (fun x ↦ 2 * f x * ∫ y in U, f y) U volume :=
        (hf_int.const_mul 2).mul_const _
      have hsub_int : IntegrableOn
          (fun x ↦ (∫ y in U, (f y) ^ 2) - 2 * f x * ∫ y in U, f y) U volume :=
        (integrableOn_const hU_lt_top.ne).sub h1
      rw [integral_add (μ := volume.restrict U) hsub_int (hf2_int.const_mul (volume.real U)),
        integral_sub (μ := volume.restrict U) (integrableOn_const hU_lt_top.ne) h1,
        setIntegral_const, smul_eq_mul, integral_mul_const, integral_const_mul,
        integral_const_mul]
      have havg : ∫ y in U, f y = volume.real U * avgU := by
        dsimp [avgU, f]
        rw [← mul_assoc, mul_inv_cancel₀ hU_pos.ne', one_mul]
      rw [havg]; ring
    rw [hlhs, hrhs, ← mul_assoc, inv_mul_cancel₀ h2U_pos.ne', one_mul]
  let B : Set (EuclideanSpace ℝ (Fin d)) :=
    closedBall (0 : EuclideanSpace ℝ (Fin d)) (Metric.diam U)
  have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
  have hB_fin : volume B < ⊤ := (isCompact_closedBall 0 (Metric.diam U)).measure_lt_top
  have hB_isfin : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hB_fin.ne
  have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      U.indicator (fun z ↦ |f z - f p.1| ^ 2) (p.1 + p.2))
      ((volume.restrict U).prod (volume.restrict B)) := by
    have hf_bdd : ∃ C : ℝ, ∀ z, |f z| ≤ C := by
      let C : ℝ := Finset.univ.sup' Finset.univ_nonempty fun K : M.Cell ↦ |u K|
      refine ⟨C, fun z ↦ ?_⟩
      by_cases hz : ∃ K : M.Cell, z ∈ M.cell K
      · obtain ⟨K, hK⟩ := hz
        rw [show f z = u K from M.cellInterp_apply_of_mem u hK]
        exact Finset.le_sup' (fun K : M.Cell ↦ |u K|) (Finset.mem_univ K)
      · push Not at hz
        rw [show f z = 0 from M.cellInterp_apply_of_not_mem u hz, abs_zero]
        obtain ⟨K₀⟩ := M.cellNonempty
        exact (abs_nonneg (u K₀)).trans
          (Finset.le_sup' (fun K : M.Cell ↦ |u K|) (Finset.mem_univ K₀))
    obtain ⟨C, hC⟩ := hf_bdd
    have hcomp : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        U.indicator (fun z ↦ |f z - f p.1| ^ 2) (p.1 + p.2)) =
        ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 + p.2) ⁻¹' U).indicator
          (fun p ↦ |f (p.1 + p.2) - f p.1| ^ 2) := by
      ext ⟨x, ξ⟩; by_cases h : x + ξ ∈ U <;> simp [h]
    have hmeas_fn : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        U.indicator (fun z ↦ |f z - f p.1| ^ 2) (p.1 + p.2)) := by
      rw [hcomp]
      refine Measurable.indicator ?_ (hU_meas.preimage measurable_add)
      exact (continuous_abs.measurable.comp (((M.measurable_cellInterp u).comp measurable_add).sub
        ((M.measurable_cellInterp u).comp measurable_fst))).pow_const 2
    refine Integrable.of_bound hmeas_fn.aestronglyMeasurable ((2 * C) ^ 2)
      (Eventually.of_forall fun ⟨x, ξ⟩ ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases h : x + ξ ∈ U
    · rw [indicator_of_mem h, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (by linarith [hC (x + ξ), hC x])) 2
    · rw [indicator_of_notMem h, abs_zero]; positivity
  have h_double : ∫ x in U, ∫ y in U, (f y - f x) ^ 2 =
      ∫ ξ in B, ∫ x in U ∩ (fun z ↦ z + ξ) ⁻¹' U, |f (x + ξ) - f x| ^ 2 := by
    have hstep1 : ∀ x ∈ U, ∫ y in U, (f y - f x) ^ 2 =
        ∫ ξ in B, U.indicator (fun z ↦ |f z - f x| ^ 2) (x + ξ) := by
      intro x hxU
      rw [← integral_indicator hU_meas, ← integral_indicator hB_meas]
      have hshift : ∫ y, U.indicator (fun y ↦ (f y - f x) ^ 2) y =
          ∫ ξ, U.indicator (fun z ↦ |f z - f x| ^ 2) (x + ξ) := by
        have h1 : (fun y ↦ U.indicator (fun y ↦ (f y - f x) ^ 2) y) =
            fun y ↦ U.indicator (fun z ↦ |f z - f x| ^ 2) y := by
          ext y; by_cases hy : y ∈ U <;> simp [hy, sq_abs]
        rw [h1]
        exact (integral_add_left_eq_self (fun z ↦ U.indicator (fun w ↦ |f w - f x| ^ 2) z) x).symm
      rw [hshift]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      by_cases hξB : ξ ∈ B
      · rw [indicator_of_mem hξB]
      · rw [indicator_of_notMem hξB]
        refine indicator_of_notMem (fun hxξU ↦ hξB ?_) _
        rw [mem_closedBall_zero_iff]
        have hd := Metric.dist_le_diam_of_mem hU_bdd hxξU hxU
        rwa [dist_eq_norm, add_sub_cancel_left] at hd
    rw [setIntegral_congr_fun hU_meas hstep1, integral_integral_swap hprod_int]
    refine setIntegral_congr_fun hB_meas fun ξ _ ↦ ?_
    have hmeas_pre : MeasurableSet ((fun z : EuclideanSpace ℝ (Fin d) ↦ z + ξ) ⁻¹' U) :=
      hU_meas.preimage (measurable_id.add_const ξ)
    rw [← setIntegral_indicator hmeas_pre]
    refine setIntegral_congr_fun hU_meas fun x _ ↦ ?_
    by_cases hx : x + ξ ∈ U <;> simp [hx]
  have hinner_le : ∀ ξ ∈ B,
      ∫ x in U ∩ (fun z ↦ z + ξ) ⁻¹' U, |f (x + ξ) - f x| ^ 2 ≤
        Metric.diam U * (Metric.diam U + 2 * Metric.diam Ω) * M.discreteH1SeminormSq u uDir := by
    intro ξ hξB
    have hξ_le : ‖ξ‖ ≤ Metric.diam U := by simpa [B, mem_closedBall_zero_iff] using hξB
    have hmeas_K : MeasurableSet (U ∩ (fun z ↦ z + ξ) ⁻¹' U) :=
      hU_meas.inter (hU_meas.preimage (measurable_id.add_const ξ))
    have hseg : ∀ x ∈ U ∩ (fun z ↦ z + ξ) ⁻¹' U, ∀ s ∈ Icc (0 : ℝ) 1, x + s • ξ ∈ Ω := by
      intro x ⟨hxU, hxξU⟩ s ⟨hs0, hs1⟩
      have hconv_mem : (1 - s) • x + s • (x + ξ) ∈ U :=
        hU_conv hxU hxξU (sub_nonneg.2 hs1) hs0 (sub_add_cancel 1 s)
      have heq : (1 - s) • x + s • (x + ξ) = x + s • ξ := by module
      exact hU_sub (heq ▸ hconv_mem)
    have htr := M.setIntegral_sq_cellInterp_add_sub_le hmeas_K hseg u uDir
    refine htr.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (M.discreteH1SeminormSq_nonneg u uDir)
    have hms : M.meshSize ≤ Metric.diam Ω := meshSize_le_diam_domain M
    exact mul_le_mul hξ_le (by linarith) (by linarith [norm_nonneg ξ, M.meshSize_pos])
      Metric.diam_nonneg
  rw [hvar, h_double]
  have hint_outer : IntegrableOn
      (fun ξ ↦ ∫ x in U ∩ (fun z ↦ z + ξ) ⁻¹' U, |f (x + ξ) - f x| ^ 2) B volume := by
    refine hprod_int.integral_prod_right.congr (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    have hmeas_pre : MeasurableSet ((fun z : EuclideanSpace ℝ (Fin d) ↦ z + ξ) ⁻¹' U) :=
      hU_meas.preimage (measurable_id.add_const ξ)
    rw [← setIntegral_indicator hmeas_pre]
    refine setIntegral_congr_fun hU_meas fun x _ ↦ ?_
    by_cases hx : x + ξ ∈ U <;> simp [hx]
  have hmono := setIntegral_mono_on hint_outer (integrableOn_const hB_fin.ne) hB_meas hinner_le
  rw [setIntegral_const, smul_eq_mul] at hmono
  calc (2 * volume.real U)⁻¹ *
          ∫ ξ in B, ∫ x in U ∩ (fun z ↦ z + ξ) ⁻¹' U, |f (x + ξ) - f x| ^ 2
      ≤ (2 * volume.real U)⁻¹ *
          (volume.real B * (Metric.diam U * (Metric.diam U + 2 * Metric.diam Ω) *
            M.discreteH1SeminormSq u uDir)) :=
        mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 h2U_pos.le)
    _ = volume.real B / (2 * volume.real U) *
          (Metric.diam U * (Metric.diam U + 2 * Metric.diam Ω)) *
          M.discreteH1SeminormSq u uDir := by ring

end ConvexPoincareWirtinger

end PaperLib.NumericalAnalysis.TPFA
