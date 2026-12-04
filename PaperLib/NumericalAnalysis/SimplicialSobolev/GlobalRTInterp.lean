module

public import PaperLib.NumericalAnalysis.SimplicialSobolev.GlobalRTSpace
public import PaperLib.NumericalAnalysis.SimplicialSobolev.LocalRTApprox

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Global $H(\mathrm{div}; \Omega)$ Raviart–Thomas Interpolant

Constructs the global Brezzi–Fortin Raviart–Thomas interpolant
`globalRTInterpL : (Fin 2 → TauCeti.W1p volume Omega 2) →L[ℝ] globalRTSpace Omega mesh k` on
conforming triangulations `mesh` of bounded regular-open domains `Omega ⊆ ℝ²`, proves
elementwise $\mathcal{P}_k$-divergence preservation, and establishes optimal global $O(h^m)$
$L^2(\Omega)$ approximation bounds (`1 ≤ m ≤ k + 1`).

## Main declarations

* `FiniteElement.SimplicialSobolev.globalRTInterpL`,
  `FiniteElement.SimplicialSobolev.globalRTAt_globalRTInterpL`.
* `FiniteElement.SimplicialSobolev.setIntegral_div_globalRTInterpL_mul`,
  `FiniteElement.SimplicialSobolev.exists_global_rtInterp_approx_bound`.
-/

public section

noncomputable section

namespace FiniteElement.SimplicialSobolev

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open FiniteElement FiniteElement.TaylorHood
open PaperLib.FiniteElement.TaylorHood
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

section GlobalRTInterp

private lemma integrable_norm_sq {E : Type*} [NormedAddCommGroup E] {μ : Measure Vec2}
    (f : Lp E 2 μ) : Integrable (fun x ↦ ‖(f : Vec2 → E) x‖ ^ 2) μ := by
  simpa using (Lp.memLp f).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top

private lemma euclideanHausdorffMeasure_one_singleton (z : Vec2) :
    (μHE[1] : Measure Vec2) {z} = 0 := by
  have h01 := Measure.euclideanHausdorffMeasure_zero_or_top (X := Vec2) (by norm_num : 0 < 1) {z}
  have hne : (μHE[0] : Measure Vec2) {z} ≠ ⊤ := by
    rw [Measure.euclideanHausdorffMeasure_zero, Measure.hausdorffMeasure_zero_singleton]
    exact ENNReal.one_ne_top
  exact h01.resolve_right hne

private lemma isCompact_triangleEdge (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    IsCompact (triangleEdge T i) := by
  rw [triangleEdge_def, segment_eq_image]
  exact isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const))

private instance instIsFiniteMeasureEdge (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    IsFiniteMeasure ((μHE[1] : Measure Vec2).restrict (triangleEdge T i)) :=
  ⟨by rw [Measure.restrict_apply_univ, euclideanHausdorffMeasure_one_triangleEdge]
      exact ENNReal.ofReal_lt_top⟩

private lemma memLp_of_cont_isBounded {E : Type*} [NormedAddCommGroup E]
    {S : Set Vec2} (hSm : MeasurableSet S) (hSb : IsBounded S)
    {f : Vec2 → E} (hf : Continuous f) : MemLp f 2 (volume.restrict S) := by
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono subset_closure) hSb.isCompact_closure.measure_lt_top⟩
  obtain ⟨M, hM⟩ := hSb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M
    ((ae_restrict_iff' hSm).mpr (Eventually.of_forall fun x hx ↦ hM x (subset_closure hx)))

private lemma memLp_edge_of_cont (T : Affine.Triangle ℝ Vec2) (i : Fin 3)
    {f : Vec2 → ℝ} (hf : Continuous f) :
    MemLp f 2 ((μHE[1] : Measure Vec2).restrict (triangleEdge T i)) := by
  obtain ⟨M, hM⟩ := (isCompact_triangleEdge T i).exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M
    ((ae_restrict_iff' (isCompact_triangleEdge T i).measurableSet).mpr (Eventually.of_forall hM))

private lemma integrableOn_edge_cont {T : Affine.Triangle ℝ Vec2} {i : Fin 3}
    {f : Vec2 → ℝ} (hf : Continuous f) :
    IntegrableOn f (triangleEdge T i) (μHE[1] : Measure Vec2) :=
  (memLp_edge_of_cont T i hf).integrable one_le_two

private lemma memLp_lineDeriv_testFunction {Omega : Opens Vec2} (φ : 𝓓(Omega, ℝ)) (ν : Vec2) :
    MemLp (fun x ↦ lineDeriv ℝ (φ : Vec2 → ℝ) x ν) 2 (volume.restrict (Omega : Set Vec2)) := by
  have hm := TauCeti.memLp_testFunction (mu := volume) 2 (TestFunction.lineDerivCLM ℝ ν φ)
  rwa [show ((TestFunction.lineDerivCLM ℝ ν φ : 𝓓(Omega, ℝ)) : Vec2 → ℝ) =
    fun x ↦ lineDeriv ℝ (φ : Vec2 → ℝ) x ν from
      funext fun _ ↦ TestFunction.lineDerivCLM_apply_of_le le_top] at hm

private lemma triangleEdge_subset_closedInterior (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    triangleEdge T i ⊆ T.closedInterior := by
  have hne : (TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T)).Nonempty :=
    openTriangle_eq_openPolyhedron T ▸ nonempty_openTriangle T
  rw [← polyhedronFacet_triangle_eq_triangleEdge,
    TauCeti.polyhedronFacet_eq_closedPolyhedron_inter hne i, closedInterior_eq_closedPolyhedron]
  exact inter_subset_left

private lemma mem_triangleEdge_iff_inner_eq (T : Affine.Triangle ℝ Vec2) (i : Fin 3) {x : Vec2}
    (hx : x ∈ T.closedInterior) :
    x ∈ triangleEdge T i ↔ ⟪x, triangleNormal T i⟫_ℝ = triangleOffset T i := by
  have hne : (TauCeti.openPolyhedron (triangleNormal T) (triangleOffset T)).Nonempty :=
    openTriangle_eq_openPolyhedron T ▸ nonempty_openTriangle T
  rw [← polyhedronFacet_triangle_eq_triangleEdge,
    TauCeti.polyhedronFacet_eq_closedPolyhedron_inter hne i, mem_inter_iff,
    TauCeti.mem_polyhedronHyperplane_iff, ← closedInterior_eq_closedPolyhedron]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩

private lemma inner_triangleNormal_of_mem_relintSegment (T : Affine.Triangle ℝ Vec2) (i : Fin 3)
    {x : Vec2} (hx : x ∈ relintSegment (T.points (i + 1)) (T.points (i + 2))) :
    ⟪x, triangleNormal T i⟫_ℝ = triangleOffset T i ∧
    ∀ j : Fin 3, j ≠ i → ⟪x, triangleNormal T j⟫_ℝ < triangleOffset T j := by
  obtain ⟨t, ⟨ht0, ht1⟩, htx⟩ := mem_relintSegment_iff.mp hx
  let w : Fin 3 → ℝ := fun j ↦ if j = i then 0 else if j = i + 1 then 1 - t else t
  have hwi : w i = 0 := by simp [w]
  have hw1 : w (i + 1) = 1 - t := by simp [w, show i + 1 ≠ i by fin_cases i <;> decide]
  have hw2 : w (i + 2) = t := by
    simp [w, show i + 2 ≠ i by fin_cases i <;> decide,
      show i + 2 ≠ i + 1 by fin_cases i <;> decide]
  have hsum : ∑ j : Fin 3, w j = 1 := by
    rw [Fin.sum_univ_three]; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at hwi hw1 hw2 <;>
      rw [hwi, hw1, hw2] <;> ring
  have hcomb : Finset.univ.affineCombination ℝ T.points w = x := by
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hsum 0,
      Finset.weightedVSubOfPoint_apply]
    simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, Fin.sum_univ_three]; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] at hwi hw1 hw2 htx <;>
      · rw [hwi, hw1, hw2, ← htx]; module
  refine ⟨by have h := triangleOffset_sub_inner_affineCombination T i hsum; rw [hcomb, hwi] at h
             linarith, fun j hji ↦ ?_⟩
  have h := triangleOffset_sub_inner_affineCombination T j hsum; rw [hcomb] at h
  have hd := div_pos (mul_pos two_pos (triangleArea_pos T)) (triangleEdgeLength_pos T j)
  have hwj : 0 < w j := by
    rcases show j = i + 1 ∨ j = i + 2 by revert hji; fin_cases i <;> fin_cases j <;> decide with
      rfl | rfl
    · rw [hw1]; linarith
    · rw [hw2]; exact ht0
  linarith [mul_pos hd hwj]

private lemma segment_eq_segment_endpoints {a b c d : Vec2} (hab : a ≠ b)
    (heq : segment ℝ a b = segment ℝ c d) : (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  have hpar : ∀ {p q x : Vec2}, x ∈ segment ℝ p q →
      ∃ t ∈ Icc (0 : ℝ) 1, (1 - t) • p + t • q = x := fun hx ↦ by rwa [segment_eq_image] at hx
  obtain ⟨tc, ⟨htc0, htc1⟩, htc⟩ := hpar (heq ▸ left_mem_segment ℝ c d)
  obtain ⟨td, ⟨htd0, htd1⟩, htd⟩ := hpar (heq ▸ right_mem_segment ℝ c d)
  obtain ⟨u, ⟨hu0, hu1⟩, hu⟩ := hpar (heq.symm ▸ left_mem_segment ℝ a b)
  obtain ⟨v, ⟨hv0, hv1⟩, hv⟩ := hpar (heq.symm ▸ right_mem_segment ℝ a b)
  have ha_s : (1 - u) * tc + u * td = 0 := (smul_eq_zero.mp (by
    have h1 : (1 - u) • c + u • d - a = ((1 - u) * tc + u * td) • (b - a) := by
      rw [← htc, ← htd]; module
    rw [hu, sub_self] at h1; exact h1.symm)).resolve_right (sub_ne_zero.mpr hab.symm)
  have hb_s : (1 - v) * (1 - tc) + v * (1 - td) = 0 := (smul_eq_zero.mp (by
    have h1 : (1 - v) • c + v • d - b = ((1 - v) * (1 - tc) + v * (1 - td)) • (a - b) := by
      rw [← htc, ← htd]; module
    rw [hv, sub_self] at h1; exact h1.symm)).resolve_right (sub_ne_zero.mpr hab)
  have ha_c : tc = 0 ∨ td = 0 := by
    have h2 : u * td = 0 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu1) htc0, mul_nonneg hu0 htd0]
    rcases eq_or_ne u 0 with rfl | hu_ne
    · exact Or.inl (by linarith)
    · exact Or.inr ((mul_eq_zero.mp h2).resolve_left hu_ne)
  have hb_c : tc = 1 ∨ td = 1 := by
    have h2 : v * (1 - td) = 0 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hv1) (sub_nonneg.mpr htc1),
        mul_nonneg hv0 (sub_nonneg.mpr htd1)]
    rcases eq_or_ne v 0 with rfl | hv_ne
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith [(mul_eq_zero.mp h2).resolve_left hv_ne])
  rcases ha_c with htc' | htd' <;> rcases hb_c with htc'' | htd''
  · linarith
  · exact Or.inl ⟨by rw [← htc, htc']; module, by rw [← htd, htd'']; module⟩
  · exact Or.inr ⟨by rw [← htc, htc'']; module, by rw [← htd, htd']; module⟩
  · linarith

private lemma relintSegment_eq_of_triangleEdge_eq {T₁ T₂ : Affine.Triangle ℝ Vec2} {i₁ i₂ : Fin 3}
    (heq : triangleEdge T₁ i₁ = triangleEdge T₂ i₂) :
    relintSegment (T₁.points (i₁ + 1)) (T₁.points (i₁ + 2)) =
      relintSegment (T₂.points (i₂ + 1)) (T₂.points (i₂ + 2)) := by
  have hab : T₁.points (i₁ + 1) ≠ T₁.points (i₁ + 2) :=
    T₁.independent.injective.ne (by fin_cases i₁ <;> decide)
  rcases segment_eq_segment_endpoints hab (by simpa [triangleEdge_def] using heq) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, relintSegment_symm]

private lemma setIntegral_triangleEdge_bump_pos {T : Affine.Triangle ℝ Vec2} {i : Fin 3}
    {z : Vec2} (hz : z ∈ triangleEdge T i) {g : Vec2 → ℝ} (hg_cont : Continuous g)
    (hg_nonneg : ∀ y ∈ triangleEdge T i, 0 ≤ g y) (hg_pos : 0 < g z) :
    0 < ∫ y in triangleEdge T i, g y ∂(μHE[1] : Measure Vec2) := by
  have hab : T.points (i + 1) ≠ T.points (i + 2) :=
    T.independent.injective.ne (by fin_cases i <;> decide)
  rw [triangleEdge_def, setIntegral_segment_euclideanHausdorffMeasure_one _ _ hab, smul_eq_mul]
  refine mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)) ?_
  let γ : ℝ → Vec2 := fun t ↦ (1 - t) • T.points (i + 1) + t • T.points (i + 2)
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  obtain ⟨t₀, ht₀, rfl⟩ := (by rwa [triangleEdge_def, segment_eq_image] at hz :
    ∃ t ∈ Icc (0 : ℝ) 1, γ t = z)
  exact intervalIntegral.integral_pos zero_lt_one (hg_cont.comp hγ_cont).continuousOn
    (fun t ht ↦ hg_nonneg (γ t)
      (by rw [triangleEdge_def, segment_eq_image]; exact ⟨t, Set.Ioc_subset_Icc_self ht, rfl⟩))
    ⟨t₀, ht₀, hg_pos⟩

private lemma isOpen_edgeUnion {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    {e : Set Vec2} {T₁ T₂ : Affine.Triangle ℝ Vec2} (hT₁ : T₁ ∈ mesh) (hT₂ : T₂ ∈ mesh)
    (hne : T₁ ≠ T₂) {i₁ i₂ : Fin 3} (hi₁ : triangleEdge T₁ i₁ = e)
    (hi₂ : triangleEdge T₂ i₂ = e) :
    IsOpen (openTriangle T₁ ∪ openTriangle T₂ ∪
      relintSegment (T₁.points (i₁ + 1)) (T₁.points (i₁ + 2))) := by
  rw [isOpen_iff_mem_nhds]; intro z hz
  rcases hz with (hz1 | hz2) | hz_seg
  · exact Filter.mem_of_superset ((isOpen_openTriangle T₁).mem_nhds hz1)
      (Set.subset_union_left.trans Set.subset_union_left)
  · exact Filter.mem_of_superset ((isOpen_openTriangle T₂).mem_nhds hz2)
      (Set.subset_union_right.trans Set.subset_union_left)
  · have hopp := opposite_triangleNormal_of_shared_edge hconf hT₁ hT₂ hne (hi₁.trans hi₂.symm)
    have hz_seg₂ : z ∈ relintSegment (T₂.points (i₂ + 1)) (T₂.points (i₂ + 2)) := by
      rw [← relintSegment_eq_of_triangleEdge_eq (hi₁.trans hi₂.symm)]; exact hz_seg
    have hc_eq : triangleOffset T₂ i₂ = -triangleOffset T₁ i₁ := by
      rw [← (inner_triangleNormal_of_mem_relintSegment T₂ i₂ hz_seg₂).1, hopp, inner_neg_right,
        (inner_triangleNormal_of_mem_relintSegment T₁ i₁ hz_seg).1]
    have hopen_alt (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
        IsOpen (⋂ j ∈ (Finset.univ.erase i : Finset (Fin 3)),
          {y : Vec2 | ⟪y, triangleNormal T j⟫_ℝ < triangleOffset T j}) :=
      isOpen_biInter_finset fun j _ ↦
        isOpen_lt (continuous_id.inner continuous_const) continuous_const
    have hz_alt1 : z ∈ ⋂ j ∈ (Finset.univ.erase i₁ : Finset (Fin 3)),
        {y : Vec2 | ⟪y, triangleNormal T₁ j⟫_ℝ < triangleOffset T₁ j} :=
      mem_biInter fun j hj ↦ (inner_triangleNormal_of_mem_relintSegment T₁ i₁ hz_seg).2 j
        (Finset.ne_of_mem_erase hj)
    have hz_alt2 : z ∈ ⋂ j ∈ (Finset.univ.erase i₂ : Finset (Fin 3)),
        {y : Vec2 | ⟪y, triangleNormal T₂ j⟫_ℝ < triangleOffset T₂ j} :=
      mem_biInter fun j hj ↦ (inner_triangleNormal_of_mem_relintSegment T₂ i₂ hz_seg₂).2 j
        (Finset.ne_of_mem_erase hj)
    refine Filter.mem_of_superset (((hopen_alt T₁ i₁).inter (hopen_alt T₂ i₂)).mem_nhds
      ⟨hz_alt1, hz_alt2⟩) fun y ⟨hy1, hy2⟩ ↦ ?_
    rcases lt_trichotomy ⟪y, triangleNormal T₁ i₁⟫_ℝ (triangleOffset T₁ i₁) with hlt | heq | hgt
    · left; left; rw [openTriangle_eq_openPolyhedron, TauCeti.mem_openPolyhedron_iff]
      intro j; by_cases hji : j = i₁
      · exact hji ▸ hlt
      · exact mem_iInter₂.mp hy1 j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    · right; have hy_cl : y ∈ T₁.closedInterior := by
        rw [closedInterior_eq_closedPolyhedron, TauCeti.mem_closedPolyhedron_iff]
        intro j; by_cases hji : j = i₁
        · exact hji ▸ heq.le
        · exact (mem_iInter₂.mp hy1 j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)).le
      have hy_ed : y ∈ segment ℝ (T₁.points (i₁ + 1)) (T₁.points (i₁ + 2)) := by
        rw [← triangleEdge_def]; exact (mem_triangleEdge_iff_inner_eq T₁ i₁ hy_cl).mpr heq
      rcases eq_or_ne y (T₁.points (i₁ + 1)) with rfl | hne1
      · exfalso
        have hidx : ((i₁ + 2 : Fin 3) + 2) = i₁ + 1 := by fin_cases i₁ <;> decide
        have h2 := (inner_point_succ_two_triangleNormal T₁ (i₁ + 2)).symm
        rw [hidx] at h2
        have hlt : ⟪T₁.points (i₁ + 1), triangleNormal T₁ (i₁ + 2)⟫_ℝ <
            triangleOffset T₁ (i₁ + 2) := mem_iInter₂.mp hy1 (i₁ + 2)
          (Finset.mem_erase.mpr ⟨by fin_cases i₁ <;> decide, Finset.mem_univ _⟩)
        linarith
      · rcases eq_or_ne y (T₁.points (i₁ + 2)) with rfl | hne2
        · exfalso
          have hidx : ((i₁ + 1 : Fin 3) + 1) = i₁ + 2 := by fin_cases i₁ <;> decide
          have hp2 := (triangleOffset_def T₁ (i₁ + 1)).symm
          rw [hidx] at hp2
          have hlt : ⟪T₁.points (i₁ + 2), triangleNormal T₁ (i₁ + 1)⟫_ℝ <
              triangleOffset T₁ (i₁ + 1) := mem_iInter₂.mp hy1 (i₁ + 1)
            (Finset.mem_erase.mpr ⟨by fin_cases i₁ <;> decide, Finset.mem_univ _⟩)
          linarith
        · obtain ⟨t, ⟨ht0, ht1⟩, hty⟩ := (by rwa [segment_eq_image] at hy_ed :
            ∃ t ∈ Icc (0 : ℝ) 1, (1 - t) • T₁.points (i₁ + 1) + t • T₁.points (i₁ + 2) = y)
          refine mem_relintSegment_iff.mpr ⟨t, ⟨lt_of_le_of_ne ht0 fun h0 ↦ hne1 ?_,
            lt_of_le_of_ne ht1 fun h1 ↦ hne2 ?_⟩, hty⟩
          · rw [← hty, ← h0]; module
          · rw [← hty, h1]; module
    · left; right; rw [openTriangle_eq_openPolyhedron, TauCeti.mem_openPolyhedron_iff]
      intro j; by_cases hji : j = i₂
      · rw [hji, hopp, inner_neg_right, hc_eq]; linarith
      · exact mem_iInter₂.mp hy2 j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)

private lemma setIntegral_cutoff_trace_diff_eq_zero {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2))
    {e : Set Vec2} (he : e ∈ interiorEdges (Omega : Set Vec2) mesh)
    {T₁ T₂ : Affine.Triangle ℝ Vec2} (hT₁ : T₁ ∈ mesh) (hT₂ : T₂ ∈ mesh) (hne : T₁ ≠ T₂)
    {i₁ i₂ : Fin 3} (hi₁ : triangleEdge T₁ i₁ = e) (hi₂ : triangleEdge T₂ i₂ = e)
    (w : TauCeti.W1p volume Omega 2) {g : Vec2 → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (n : ℕ) :
    let a := T₁.points (i₁ + 1)
    let b := T₁.points (i₁ + 2)
    let r : ℝ := ‖b - a‖ / (4 * (n + 1 : ℝ))
    let ba : ContDiffBump a := ⟨r / 2, r, by
      have hab : a ≠ b := T₁.independent.injective.ne (by fin_cases i₁ <;> decide)
      have : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
      positivity, by
      have hab : a ≠ b := T₁.independent.injective.ne (by fin_cases i₁ <;> decide)
      have : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
      have : 0 < r := by positivity
      linarith⟩
    let bb : ContDiffBump b := ⟨r / 2, r, ba.rIn_pos, ba.rIn_lt_rOut⟩
    let hsub₁ := openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT₁
    let hsub₂ := openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT₂
    let tr₁ : Vec2 → ℝ := triangleEdgeTrace T₁ i₁ (TauCeti.W1p.restrictL hsub₁ w)
    let tr₂ : Vec2 → ℝ := triangleEdgeTrace T₂ i₂ (TauCeti.W1p.restrictL hsub₂ w)
    ∫ y in e, ((1 - ba y - bb y) * g y) * (tr₁ y - tr₂ y) ∂(μHE[1] : Measure Vec2) = 0 := by
  classical
  intro a b r ba bb hsub₁ hsub₂ tr₁ tr₂
  have hab : a ≠ b := T₁.independent.injective.ne (by fin_cases i₁ <;> decide)
  have hnab_pos : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  have hr : 0 < r := by positivity
  have hrel_om : relintSegment a b ⊆ (Omega : Set Vec2) := by
    obtain ⟨_, _, _, _, j₁, _, _, _, hj₁, _, _, hrel_sub⟩ :=
      exists_two_triangles_of_mem_interiorEdges hconf hreg he
    rw [relintSegment_eq_of_triangleEdge_eq (hi₁.trans hj₁.symm)]; exact hrel_sub
  let U_e : Set Vec2 := openTriangle T₁ ∪ openTriangle T₂ ∪ relintSegment a b
  have hUe_open : IsOpen U_e := isOpen_edgeUnion hconf hT₁ hT₂ hne hi₁ hi₂
  have hUe_sub : U_e ⊆ (Omega : Set Vec2) :=
    Set.union_subset (Set.union_subset hsub₁ hsub₂) hrel_om
  let ν := triangleNormal T₁ i₁
  have hopp := opposite_triangleNormal_of_shared_edge hconf hT₁ hT₂ hne (hi₁.trans hi₂.symm)
  let K : Set Vec2 := e \ (Metric.ball a (r / 2) ∪ Metric.ball b (r / 2))
  have hK_comp : IsCompact K :=
    (hi₁ ▸ isCompact_triangleEdge T₁ i₁).diff (Metric.isOpen_ball.union Metric.isOpen_ball)
  have hK_sub : K ⊆ U_e := fun z ⟨hze, hz_not⟩ ↦ by
    right; have hze' : z ∈ segment ℝ a b := by rwa [← triangleEdge_def, hi₁]
    obtain ⟨t, ⟨ht0, ht1⟩, htz⟩ := (by rwa [segment_eq_image] at hze' :
      ∃ t ∈ Icc (0 : ℝ) 1, (1 - t) • a + t • b = z)
    have hza : z ≠ a := fun h ↦ hz_not (Or.inl (h ▸ Metric.mem_ball_self (half_pos hr)))
    have hzb : z ≠ b := fun h ↦ hz_not (Or.inr (h ▸ Metric.mem_ball_self (half_pos hr)))
    refine mem_relintSegment_iff.mpr ⟨t, ⟨lt_of_le_of_ne ht0 fun h0 ↦ hza ?_,
      lt_of_le_of_ne ht1 fun h1 ↦ hzb ?_⟩, htz⟩
    · rw [← htz, ← h0]; module
    · rw [← htz, h1]; module
  obtain ⟨ρ, hρ_cd, _, hρ_one, hρ_csupp, hρ_tsupp⟩ :=
    hK_comp.exists_contDiff_cutoff hUe_open hK_sub
  let φ_fn : Vec2 → ℝ := fun x ↦ ρ x * (1 - ba x - bb x) * g x
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ_fn :=
    (hρ_cd.mul ((contDiff_const.sub ba.contDiff).sub bb.contDiff)).mul hg
  have hφ_tsupp : tsupport φ_fn ⊆ U_e :=
    (tsupport_mul_subset_left (f := fun x ↦ ρ x * (1 - ba x - bb x)) (g := g)).trans
      ((tsupport_mul_subset_left (f := ρ) (g := fun x ↦ 1 - ba x - bb x)).trans hρ_tsupp)
  have hφ_csupp : HasCompactSupport φ_fn := (hρ_csupp.mul_right).mul_right
  let φ : 𝓓(Omega, ℝ) := ⟨φ_fn, hφ_cd, hφ_csupp, hφ_tsupp.trans hUe_sub⟩
  have hφ_e : ∀ y ∈ e, φ y = (1 - ba y - bb y) * g y := fun y hye ↦ by
    change ρ y * (1 - ba y - bb y) * g y = _
    by_cases hyb : y ∈ Metric.ball a (r / 2) ∪ Metric.ball b (r / 2)
    · have hr_le : r ≤ ‖b - a‖ / 4 :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
          (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
      rcases hyb with hya | hyb'
      · have hba1 := ba.one_of_mem_closedBall (Metric.ball_subset_closedBall hya)
        have hbb0 : bb y = 0 := by
          by_contra hne0; have hm : y ∈ Function.support bb := hne0
          rw [bb.support_eq, Metric.mem_ball] at hm
          have hd := dist_triangle a y b; rw [dist_eq_norm, norm_sub_rev] at hd
          have hya' : dist a y < r / 2 := by simpa [dist_comm] using Metric.mem_ball.mp hya
          have hbb_r : bb.rOut = r := rfl
          linarith [hm, hya', hd, hr_le]
        change ρ y * (1 - (ba : Vec2 → ℝ) y - (bb : Vec2 → ℝ) y) * g y = _
        rw [hba1, hbb0]; ring
      · have hbb1 := bb.one_of_mem_closedBall (Metric.ball_subset_closedBall hyb')
        have hba0 : ba y = 0 := by
          by_contra hne0; have hm : y ∈ Function.support ba := hne0
          rw [ba.support_eq, Metric.mem_ball] at hm
          have hd := dist_triangle a y b; rw [dist_eq_norm, norm_sub_rev] at hd
          have hyb'' : dist y b < r / 2 := Metric.mem_ball.mp hyb'
          have hba_r : ba.rOut = r := rfl
          rw [dist_comm] at hm
          linarith [hm, hyb'', hd, hr_le]
        change ρ y * (1 - (ba : Vec2 → ℝ) y - (bb : Vec2 → ℝ) y) * g y = _
        rw [hba0, hbb1]; ring
    · have hρ1 : ρ y = 1 := interior_subset (hρ_one ⟨hye, hyb⟩)
      rw [hρ1, one_mul]
  have hφ_other_edge : ∀ (T : Affine.Triangle ℝ Vec2) (j : Fin 3),
      (T = T₁ ∧ j ≠ i₁) ∨ (T = T₂ ∧ j ≠ i₂) → ∀ y ∈ triangleEdge T j, φ y = 0 := by
    intro T j hcase y hyj
    refine image_eq_zero_of_notMem_tsupport fun hts ↦ ?_
    have hyU := hφ_tsupp hts
    have hdisj12 : Disjoint T₁.closedInterior (openTriangle T₂) := by
      rw [← closure_openTriangle T₁]
      exact ((hconf.2.1 T₁ hT₁ T₂ hT₂ hne).closure_left (isOpen_openTriangle T₂))
    have hdisj21 : Disjoint T₂.closedInterior (openTriangle T₁) := by
      rw [← closure_openTriangle T₂]
      exact ((hconf.2.1 T₁ hT₁ T₂ hT₂ hne).symm.closure_left (isOpen_openTriangle T₁))
    rcases hcase with ⟨hTT, hji⟩ | ⟨hTT, hji⟩
    · rw [hTT] at hyj
      have hy_cl := triangleEdge_subset_closedInterior T₁ j hyj
      rcases hyU with (hy1 | hy2) | hy_seg
      · linarith [(mem_triangleEdge_iff_inner_eq T₁ j hy_cl).mp hyj,
          (TauCeti.mem_openPolyhedron_iff.mp (openTriangle_eq_openPolyhedron T₁ ▸ hy1)) j]
      · exact Set.disjoint_left.mp hdisj12 hy_cl hy2
      · linarith [(mem_triangleEdge_iff_inner_eq T₁ j hy_cl).mp hyj,
          (inner_triangleNormal_of_mem_relintSegment T₁ i₁ hy_seg).2 j hji]
    · rw [hTT] at hyj
      have hy_cl := triangleEdge_subset_closedInterior T₂ j hyj
      rcases hyU with (hy1 | hy2) | hy_seg
      · exact Set.disjoint_left.mp hdisj21 hy_cl hy1
      · linarith [(mem_triangleEdge_iff_inner_eq T₂ j hy_cl).mp hyj,
          (TauCeti.mem_openPolyhedron_iff.mp (openTriangle_eq_openPolyhedron T₂ ▸ hy2)) j]
      · have hy_seg2 : y ∈ relintSegment (T₂.points (i₂ + 1)) (T₂.points (i₂ + 2)) := by
          rw [← relintSegment_eq_of_triangleEdge_eq (hi₁.trans hi₂.symm)]; exact hy_seg
        linarith [(mem_triangleEdge_iff_inner_eq T₂ j hy_cl).mp hyj,
          (inner_triangleNormal_of_mem_relintSegment T₂ i₂ hy_seg2).2 j hji]
  have h_ibp_tri (T : Affine.Triangle ℝ Vec2) (hsubT : openTriangleOpens T ≤ Omega)
      (i : Fin 3) (hother : ∀ j ≠ i, ∀ y ∈ triangleEdge T j, φ y = 0) :
      (∫ x in openTriangle T,
          (lineDeriv ℝ (φ : Vec2 → ℝ) x ν * (TauCeti.W1p.value w : Vec2 → ℝ) x +
            (φ : Vec2 → ℝ) x * ⟪(TauCeti.W1p.gradient w : Vec2 → Vec2) x, ν⟫_ℝ)) =
        ⟪ν, triangleNormal T i⟫_ℝ *
          ∫ y in triangleEdge T i,
            (φ : Vec2 → ℝ) y * triangleEdgeTrace T i (TauCeti.W1p.restrictL hsubT w) y
              ∂(μHE[1] : Measure Vec2) := by
    have hibp := setIntegral_openTriangle_fderiv_mul_add_inner_grad T
      (TauCeti.W1p.restrictL hsubT w) (φ.contDiff.of_le (by simp)) ν
    have hlhs : ∫ x in openTriangle T,
          (fderiv ℝ (φ : Vec2 → ℝ) x ν *
              (TauCeti.W1p.value (TauCeti.W1p.restrictL hsubT w) : Vec2 → ℝ) x +
            (φ : Vec2 → ℝ) x *
              ⟪ν, (TauCeti.W1p.gradient (TauCeti.W1p.restrictL hsubT w) : Vec2 → Vec2) x⟫_ℝ) =
        ∫ x in openTriangle T,
          (lineDeriv ℝ (φ : Vec2 → ℝ) x ν * (TauCeti.W1p.value w : Vec2 → ℝ) x +
            (φ : Vec2 → ℝ) x * ⟪(TauCeti.W1p.gradient w : Vec2 → Vec2) x, ν⟫_ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_restrictL_ae hsubT w,
        TauCeti.W1p.gradient_restrictL_ae hsubT w] with x hv hg
      rw [hv, hg, real_inner_comm ν,
        (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
    rw [← hlhs, hibp]
    refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun h ↦ False.elim (h (Finset.mem_univ i)))
    rw [setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by rw [hother j hji y hy, zero_mul],
      mul_zero]
  have hF_int : IntegrableOn (fun x ↦
      lineDeriv ℝ (φ : Vec2 → ℝ) x ν * (TauCeti.W1p.value w : Vec2 → ℝ) x +
        (φ : Vec2 → ℝ) x * ⟪(TauCeti.W1p.gradient w : Vec2 → Vec2) x, ν⟫_ℝ)
      (Omega : Set Vec2) volume := by
    have h1 : IntegrableOn (fun x ↦ lineDeriv ℝ (φ : Vec2 → ℝ) x ν *
        (TauCeti.W1p.value w : Vec2 → ℝ) x) (Omega : Set Vec2) volume :=
      (memLp_lineDeriv_testFunction φ ν).integrable_mul (Lp.memLp _)
    have h2 : IntegrableOn (fun x ↦ (φ : Vec2 → ℝ) x *
        ⟪(TauCeti.W1p.gradient w : Vec2 → Vec2) x, ν⟫_ℝ) (Omega : Set Vec2) volume := by
      have h2' : IntegrableOn (fun x ↦ (φ : Vec2 → ℝ) x *
          ⟪ν, (TauCeti.W1p.gradient w : Vec2 → Vec2) x⟫_ℝ) (Omega : Set Vec2) volume := by
        rw [IntegrableOn]
        exact (TauCeti.memLp_testFunction (mu := volume) 2 φ).integrable_mul
          ((Lp.memLp (TauCeti.W1p.gradient w)).const_inner ν)
      exact h2'.congr_fun (fun x _ ↦ by rw [real_inner_comm]) Omega.isOpen.measurableSet
    exact h1.add h2
  have h_om_zero : (∫ x in (Omega : Set Vec2),
      (lineDeriv ℝ (φ : Vec2 → ℝ) x ν * (TauCeti.W1p.value w : Vec2 → ℝ) x +
        (φ : Vec2 → ℝ) x * ⟪(TauCeti.W1p.gradient w : Vec2 → Vec2) x, ν⟫_ℝ)) = 0 := by
    have hid := ((TauCeti.W1p.hasWeakFDerivOn w).hasWeakLineDerivOn ν
      ).integral_lineDeriv_smul_eq_neg_integral_smul φ
    rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := volume) φ ν,
      ← TauCeti.setIntegral_smul_eq_integral_smul (μ := volume) φ] at hid
    simp_rw [smul_eq_mul, innerSL_apply_apply] at hid
    have h1 : IntegrableOn (fun x ↦ lineDeriv ℝ (φ : Vec2 → ℝ) x ν *
        (TauCeti.W1p.value w : Vec2 → ℝ) x) (Omega : Set Vec2) volume :=
      (memLp_lineDeriv_testFunction φ ν).integrable_mul (Lp.memLp _)
    have h2 : IntegrableOn (fun x ↦ (φ : Vec2 → ℝ) x *
        ⟪ν, (TauCeti.W1p.gradient w : Vec2 → Vec2) x⟫_ℝ) (Omega : Set Vec2) volume := by
      rw [IntegrableOn]
      exact (TauCeti.memLp_testFunction (mu := volume) 2 φ).integrable_mul
        ((Lp.memLp (TauCeti.W1p.gradient w)).const_inner ν)
    have hcomm : ∫ x in (Omega : Set Vec2),
          (lineDeriv ℝ (φ : Vec2 → ℝ) x ν * (TauCeti.W1p.value w : Vec2 → ℝ) x +
            (φ : Vec2 → ℝ) x * ⟪(TauCeti.W1p.gradient w : Vec2 → Vec2) x, ν⟫_ℝ) =
        ∫ x in (Omega : Set Vec2),
          (lineDeriv ℝ (φ : Vec2 → ℝ) x ν * (TauCeti.W1p.value w : Vec2 → ℝ) x +
            (φ : Vec2 → ℝ) x * ⟪ν, (TauCeti.W1p.gradient w : Vec2 → Vec2) x⟫_ℝ) :=
      setIntegral_congr_fun Omega.isOpen.measurableSet fun x _ ↦ by rw [real_inner_comm]
    have hid' : ∫ x in (Omega : Set Vec2),
          lineDeriv ℝ (φ : Vec2 → ℝ) x ν * (TauCeti.W1p.value w : Vec2 → ℝ) x =
        -∫ x in (Omega : Set Vec2),
          (φ : Vec2 → ℝ) x * ⟪ν, (TauCeti.W1p.gradient w : Vec2 → Vec2) x⟫_ℝ := by
      rw [hid, neg_inj]
      exact setIntegral_congr_fun Omega.isOpen.measurableSet fun x _ ↦ by rw [real_inner_comm]
    rw [hcomm, integral_add h1 h2, hid', neg_add_cancel]
  have hrel_null : (volume : Measure Vec2) (relintSegment a b) = 0 := by
    let L : AffineSubspace ℝ Vec2 := affineSpan ℝ ({a, b} : Set Vec2)
    refine measure_mono_null (fun x hx ↦ ?_)
      (Measure.addHaar_affineSubspace volume L fun htop ↦ ?_)
    · obtain ⟨t, _, rfl⟩ := mem_relintSegment_iff.mp hx
      exact (show (1 - t) • a + t • b = AffineMap.lineMap a b t by
        rw [AffineMap.lineMap_apply_module']; module) ▸
        AffineMap.lineMap_mem_affineSpan_pair (k := ℝ) t a b
    · have hfr : Module.finrank ℝ L.direction ≤ 1 := by
        rw [direction_affineSpan]
        have hv : vectorSpan ℝ ({a, b} : Set Vec2) = ℝ ∙ (b - a) := by
          rw [vectorSpan_pair, Submodule.span_singleton_eq_span_singleton]
          exact ⟨-1, by simp⟩
        rw [hv, finrank_span_singleton (sub_ne_zero.mpr hab.symm)]
      have htop_fr : Module.finrank ℝ L.direction = 2 := by
        rw [htop, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]
      omega
  let F : Vec2 → ℝ := fun x ↦
    lineDeriv ℝ (φ : Vec2 → ℝ) x ν * (TauCeti.W1p.value w : Vec2 → ℝ) x +
      (φ : Vec2 → ℝ) x * ⟪(TauCeti.W1p.gradient w : Vec2 → Vec2) x, ν⟫_ℝ
  have h_om_12 : ∫ x in (Omega : Set Vec2), F x =
      ∫ x in openTriangle T₁ ∪ openTriangle T₂, F x := by
    have hsub12 : openTriangle T₁ ∪ openTriangle T₂ ⊆ (Omega : Set Vec2) :=
      Set.union_subset hsub₁ hsub₂
    rw [← integral_indicator Omega.isOpen.measurableSet, ← integral_indicator
      ((isOpen_openTriangle T₁).union (isOpen_openTriangle T₂)).measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr hrel_null] with x hx_not_rel
    by_cases hx12 : x ∈ openTriangle T₁ ∪ openTriangle T₂
    · rw [Set.indicator_of_mem (hsub12 hx12), Set.indicator_of_mem hx12]
    · rw [Set.indicator_of_notMem hx12]
      by_cases hx_om : x ∈ (Omega : Set Vec2)
      · rw [Set.indicator_of_mem hx_om]
        have hnot_ts : x ∉ tsupport (φ : Vec2 → ℝ) := fun hts ↦ by
          rcases hφ_tsupp hts with h12 | hseg
          · exact hx12 h12
          · exact hx_not_rel hseg
        have h0 : (φ : Vec2 → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hnot_ts
        have hld0 : lineDeriv ℝ (φ : Vec2 → ℝ) x ν = 0 := by
          rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
            (notMem_tsupport_iff_eventuallyEq.mp hnot_ts).fderiv_eq]; simp
        dsimp only [F]; rw [h0, hld0]; ring
      · rw [Set.indicator_of_notMem hx_om]
  have hsum12 : ∫ x in openTriangle T₁ ∪ openTriangle T₂, F x =
      ∫ y in e, ((1 - ba y - bb y) * g y) * (tr₁ y - tr₂ y) ∂(μHE[1] : Measure Vec2) := by
    have hed1_c : IsCompact (triangleEdge T₁ i₁) := isCompact_triangleEdge T₁ i₁
    have hint_tr1 :
        IntegrableOn (fun y ↦ (φ : Vec2 → ℝ) y * tr₁ y) e (μHE[1] : Measure Vec2) := by
      have h1 : MemLp tr₁ 2 ((μHE[1] : Measure Vec2).restrict e) := by
        rw [← hi₁]; exact Lp.memLp _
      have h2 : MemLp (φ : Vec2 → ℝ) 2 ((μHE[1] : Measure Vec2).restrict e) := by
        rw [← hi₁]; exact memLp_edge_of_cont T₁ i₁ φ.continuous
      exact h2.integrable_mul h1
    have hint_tr2 :
        IntegrableOn (fun y ↦ (φ : Vec2 → ℝ) y * tr₂ y) e (μHE[1] : Measure Vec2) := by
      have h1 : MemLp tr₂ 2 ((μHE[1] : Measure Vec2).restrict e) := by
        rw [← hi₂]; exact Lp.memLp _
      have h2 : MemLp (φ : Vec2 → ℝ) 2 ((μHE[1] : Measure Vec2).restrict e) := by
        rw [← hi₂]; exact memLp_edge_of_cont T₂ i₂ φ.continuous
      exact h2.integrable_mul h1
    have hdisj : Disjoint (openTriangle T₁) (openTriangle T₂) := hconf.2.1 T₁ hT₁ T₂ hT₂ hne
    have he1 : ∫ y in triangleEdge T₁ i₁, (φ : Vec2 → ℝ) y *
          triangleEdgeTrace T₁ i₁ (TauCeti.W1p.restrictL hsub₁ w) y ∂(μHE[1] : Measure Vec2) =
        ∫ y in e, (φ : Vec2 → ℝ) y * tr₁ y ∂(μHE[1] : Measure Vec2) :=
      congrArg (fun s ↦ ∫ y in s, (φ : Vec2 → ℝ) y * tr₁ y ∂(μHE[1] : Measure Vec2)) hi₁
    have he2 : ∫ y in triangleEdge T₂ i₂, (φ : Vec2 → ℝ) y *
          triangleEdgeTrace T₂ i₂ (TauCeti.W1p.restrictL hsub₂ w) y ∂(μHE[1] : Measure Vec2) =
        ∫ y in e, (φ : Vec2 → ℝ) y * tr₂ y ∂(μHE[1] : Measure Vec2) :=
      congrArg (fun s ↦ ∫ y in s, (φ : Vec2 → ℝ) y * tr₂ y ∂(μHE[1] : Measure Vec2)) hi₂
    rw [setIntegral_union hdisj (isOpen_openTriangle T₂).measurableSet
      (hF_int.mono_set hsub₁) (hF_int.mono_set hsub₂),
      h_ibp_tri T₁ hsub₁ i₁ (fun j hji y hy ↦ hφ_other_edge T₁ j (Or.inl ⟨rfl, hji⟩) y hy),
      h_ibp_tri T₂ hsub₂ i₂ (fun j hji y hy ↦ hφ_other_edge T₂ j (Or.inr ⟨rfl, hji⟩) y hy),
      he1, he2]
    have hn1 : ⟪ν, triangleNormal T₁ i₁⟫_ℝ = 1 := by
      dsimp only [ν]; rw [real_inner_self_eq_norm_sq, norm_triangleNormal, one_pow]
    have hn2 : ⟪ν, triangleNormal T₂ i₂⟫_ℝ = -1 := by
      rw [hopp, inner_neg_right, hn1]
    rw [hn1, hn2, one_mul, neg_one_mul, ← sub_eq_add_neg, ← integral_sub hint_tr1 hint_tr2]
    refine setIntegral_congr_fun (by rw [← hi₁]; exact hed1_c.measurableSet) fun y hy ↦ ?_
    rw [hφ_e y hy]; dsimp only [tr₁, tr₂]; ring
  exact hsum12.symm.trans (h_om_12.symm.trans h_om_zero)

private lemma setIntegral_triangleEdgeTrace_interiorEdge_eq {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2))
    {e : Set Vec2} (he : e ∈ interiorEdges (Omega : Set Vec2) mesh)
    {T₁ T₂ : Affine.Triangle ℝ Vec2} (hT₁ : T₁ ∈ mesh) (hT₂ : T₂ ∈ mesh) (hne : T₁ ≠ T₂)
    {i₁ i₂ : Fin 3} (hi₁ : triangleEdge T₁ i₁ = e) (hi₂ : triangleEdge T₂ i₂ = e)
    (w : TauCeti.W1p volume Omega 2) {g : Vec2 → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∫ y in e,
        triangleEdgeTrace T₁ i₁
            (TauCeti.W1p.restrictL
              (openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT₁) w) y * g y
          ∂(μHE[1] : Measure Vec2) =
      ∫ y in e,
        triangleEdgeTrace T₂ i₂
            (TauCeti.W1p.restrictL
              (openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT₂) w) y * g y
          ∂(μHE[1] : Measure Vec2) := by
  classical
  have hsub₁ := openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT₁
  have hsub₂ := openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT₂
  let a := T₁.points (i₁ + 1); let b := T₁.points (i₁ + 2)
  have hab : a ≠ b := T₁.independent.injective.ne (by fin_cases i₁ <;> decide)
  have hnab_pos : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  let tr₁ : Vec2 → ℝ := triangleEdgeTrace T₁ i₁ (TauCeti.W1p.restrictL hsub₁ w)
  let tr₂ : Vec2 → ℝ := triangleEdgeTrace T₂ i₂ (TauCeti.W1p.restrictL hsub₂ w)
  let seq (n : ℕ) : Vec2 → ℝ := fun y ↦
    let r : ℝ := ‖b - a‖ / (4 * (n + 1 : ℝ))
    let ba : ContDiffBump a := ⟨r / 2, r, by positivity, by linarith [show 0 < r by positivity]⟩
    let bb : ContDiffBump b := ⟨r / 2, r, by positivity, by linarith [show 0 < r by positivity]⟩
    ((1 - ba y - bb y) * g y) * (tr₁ y - tr₂ y)
  have hstep (n : ℕ) :
      ∫ y in e, seq n y ∂(μHE[1] : Measure Vec2) = 0 :=
    setIntegral_cutoff_trace_diff_eq_zero hconf hreg he hT₁ hT₂ hne hi₁ hi₂ w hg n
  have hed1_c : IsCompact (triangleEdge T₁ i₁) := isCompact_triangleEdge T₁ i₁
  have hbound_int : IntegrableOn (fun y ↦ |g y| * |tr₁ y - tr₂ y|) e (μHE[1] : Measure Vec2) := by
    have hglp : MemLp (fun y ↦ |g y|) 2 ((μHE[1] : Measure Vec2).restrict e) := by
      rw [← hi₁]; exact memLp_edge_of_cont T₁ i₁ hg.continuous.abs
    have htr_lp : MemLp (fun y ↦ |tr₁ y - tr₂ y|) 2 ((μHE[1] : Measure Vec2).restrict e) := by
      have h1 : MemLp tr₁ 2 ((μHE[1] : Measure Vec2).restrict e) := by rw [← hi₁]; exact Lp.memLp _
      have h2 : MemLp tr₂ 2 ((μHE[1] : Measure Vec2).restrict e) := by rw [← hi₂]; exact Lp.memLp _
      exact (h1.sub h2).norm
    exact hglp.integrable_mul htr_lp
  have htend : Filter.Tendsto (fun n ↦ ∫ y in e, seq n y ∂(μHE[1] : Measure Vec2))
      Filter.atTop (nhds (∫ y in e, g y * (tr₁ y - tr₂ y) ∂(μHE[1] : Measure Vec2))) := by
    refine tendsto_integral_of_dominated_convergence (fun y ↦ |g y| * |tr₁ y - tr₂ y|)
      (fun n ↦ ?_) hbound_int (fun n ↦ ?_) ?_
    · dsimp only [seq]
      have hcd_n : Continuous (fun y ↦
          let r : ℝ := ‖b - a‖ / (4 * (n + 1 : ℝ))
          let ba : ContDiffBump a :=
            ⟨r / 2, r, by positivity, by linarith [show 0 < r by positivity]⟩
          let bb : ContDiffBump b :=
            ⟨r / 2, r, by positivity, by linarith [show 0 < r by positivity]⟩
          (1 - ba y - bb y) * g y) := by
        dsimp only
        exact ((continuous_const.sub (ContDiffBump.continuous _)).sub
          (ContDiffBump.continuous _)).mul hg.continuous
      have htr_aes : AEStronglyMeasurable (fun y ↦ tr₁ y - tr₂ y)
          ((μHE[1] : Measure Vec2).restrict e) := by
        have h1 : AEStronglyMeasurable tr₁ ((μHE[1] : Measure Vec2).restrict e) := by
          rw [← hi₁]; exact (Lp.memLp _).aestronglyMeasurable
        have h2 : AEStronglyMeasurable tr₂ ((μHE[1] : Measure Vec2).restrict e) := by
          rw [← hi₂]; exact (Lp.memLp _).aestronglyMeasurable
        exact h1.sub h2
      exact hcd_n.aestronglyMeasurable.mul htr_aes
    · refine Eventually.of_forall fun y ↦ ?_
      dsimp only [seq]
      set r : ℝ := ‖b - a‖ / (4 * (n + 1 : ℝ))
      let ba : ContDiffBump a := ⟨r / 2, r, by positivity, by linarith [show 0 < r by positivity]⟩
      let bb : ContDiffBump b := ⟨r / 2, r, by positivity, by linarith [show 0 < r by positivity]⟩
      have h1_le : |1 - ba y - bb y| ≤ 1 := by
        by_cases hya : y ∈ Metric.ball a r
        · have hr_le : r ≤ ‖b - a‖ / 4 :=
            div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
              (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
          have hbb0 : bb y = 0 := by
            by_contra hne0; have hm : y ∈ Function.support bb := hne0
            rw [bb.support_eq, Metric.mem_ball] at hm
            have hd := dist_triangle a y b; rw [dist_eq_norm, norm_sub_rev] at hd
            have hya' : dist a y < r := by simpa [dist_comm] using Metric.mem_ball.mp hya
            have hbb_r : bb.rOut = r := rfl
            linarith [hm, hya', hd, hr_le]
          rw [hbb0, sub_zero, abs_le]
          exact ⟨by linarith [ba.le_one (x := y)], by linarith [ba.nonneg (x := y)]⟩
        · have hba0 : ba y = 0 := by
            by_contra hne0; have hm : y ∈ Function.support ba := hne0
            rw [ba.support_eq, Metric.mem_ball] at hm; exact hya hm
          rw [hba0, sub_zero, abs_le]
          exact ⟨by linarith [bb.le_one (x := y)], by linarith [bb.nonneg (x := y)]⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |1 - ba y - bb y| * |g y| * |tr₁ y - tr₂ y|
          ≤ 1 * |g y| * |tr₁ y - tr₂ y| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1_le (abs_nonneg _))
              (abs_nonneg _)
        _ = |g y| * |tr₁ y - tr₂ y| := by ring
    · have h_end_null : (μHE[1] : Measure Vec2) ({a, b} : Set Vec2) = 0 :=
        measure_union_null (euclideanHausdorffMeasure_one_singleton a)
          (euclideanHausdorffMeasure_one_singleton b)
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr h_end_null)] with y hy_not_ab
      have hya : y ≠ a := fun h ↦ hy_not_ab (by simp [h])
      have hyb : y ≠ b := fun h ↦ hy_not_ab (by simp [h])
      have hda : 0 < dist y a := dist_pos.mpr hya
      have hdb : 0 < dist y b := dist_pos.mpr hyb
      obtain ⟨N, hN⟩ := exists_nat_gt (‖b - a‖ / (4 * min (dist y a) (dist y b)))
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      dsimp only [seq]
      set r : ℝ := ‖b - a‖ / (4 * (n + 1 : ℝ))
      let ba : ContDiffBump a := ⟨r / 2, r, by positivity, by linarith [show 0 < r by positivity]⟩
      let bb : ContDiffBump b := ⟨r / 2, r, by positivity, by linarith [show 0 < r by positivity]⟩
      have hr_lt : r < min (dist y a) (dist y b) := by
        have hpos_m : 0 < min (dist y a) (dist y b) := lt_min hda hdb
        have hpos_d : 0 < 4 * (n + 1 : ℝ) := by positivity
        rw [div_lt_iff₀ hpos_d]
        have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
        have hpos_4m : 0 < 4 * min (dist y a) (dist y b) := mul_pos (by norm_num) hpos_m
        have h1 : ‖b - a‖ < (N : ℝ) * (4 * min (dist y a) (dist y b)) :=
          (div_lt_iff₀ hpos_4m).mp hN
        nlinarith
      have hba0 : ba y = 0 := by
        by_contra hne0; have hm : y ∈ Function.support ba := hne0
        rw [ba.support_eq, Metric.mem_ball] at hm
        have hba_r : ba.rOut = r := rfl
        linarith [hm, lt_min_iff.mp hr_lt]
      have hbb0 : bb y = 0 := by
        by_contra hne0; have hm : y ∈ Function.support bb := hne0
        rw [bb.support_eq, Metric.mem_ball] at hm
        have hbb_r : bb.rOut = r := rfl
        linarith [hm, lt_min_iff.mp hr_lt]
      rw [hba0, hbb0]; ring
  have hzero_lim : ∫ y in e, g y * (tr₁ y - tr₂ y) ∂(μHE[1] : Measure Vec2) = 0 :=
    tendsto_nhds_unique htend (by simpa only [hstep] using tendsto_const_nhds)
  have hint_tr1 : IntegrableOn (fun y ↦ tr₁ y * g y) e (μHE[1] : Measure Vec2) := by
    have h1 : MemLp tr₁ 2 ((μHE[1] : Measure Vec2).restrict e) := by rw [← hi₁]; exact Lp.memLp _
    have h2 : MemLp g 2 ((μHE[1] : Measure Vec2).restrict e) := by
      rw [← hi₁]; exact memLp_edge_of_cont T₁ i₁ hg.continuous
    exact h1.integrable_mul h2
  have hint_tr2 : IntegrableOn (fun y ↦ tr₂ y * g y) e (μHE[1] : Measure Vec2) := by
    have h1 : MemLp tr₂ 2 ((μHE[1] : Measure Vec2).restrict e) := by rw [← hi₂]; exact Lp.memLp _
    have h2 : MemLp g 2 ((μHE[1] : Measure Vec2).restrict e) := by
      rw [← hi₂]; exact memLp_edge_of_cont T₂ i₂ hg.continuous
    exact h1.integrable_mul h2
  have hsub_eq : ∫ y in e, tr₁ y * g y ∂(μHE[1] : Measure Vec2) -
      ∫ y in e, tr₂ y * g y ∂(μHE[1] : Measure Vec2) = 0 := by
    rw [← integral_sub hint_tr1 hint_tr2]
    refine (integral_congr_ae (Eventually.of_forall fun y ↦ ?_)).trans hzero_lim
    ring
  exact sub_eq_zero.mp hsub_eq

private lemma setIntegral_edge_trianglePiolaRTInterpL_trace (k : ℕ) {Omega : Opens Vec2}
    {T : Affine.Triangle ℝ Vec2} (hsubT : openTriangleOpens T ≤ Omega)
    (u : Fin 2 → TauCeti.W1p volume Omega 2) (i : Fin 3) {e : Set Vec2} (he : triangleEdge T i = e)
    {q : Vec2 → ℝ} (hq : q ∈ Module.polyFunSubmodule Vec2 k) :
    ∫ z in e,
        ⟪(trianglePiolaRTInterpL k T (fun j ↦ TauCeti.W1p.restrictL hsubT (u j)) :
            Vec2 → Vec2) z, triangleNormal T i⟫_ℝ * q z ∂(μHE[1] : Measure Vec2) =
      ∫ z in e, triangleEdgeTrace T i (TauCeti.W1p.restrictL hsubT (u 0)) z *
          (triangleNormal T i 0 * q z) ∂(μHE[1] : Measure Vec2) +
        ∫ z in e, triangleEdgeTrace T i (TauCeti.W1p.restrictL hsubT (u 1)) z *
          (triangleNormal T i 1 * q z) ∂(μHE[1] : Measure Vec2) := by
  subst he
  rw [setIntegral_triangleEdge_trianglePiolaRTInterpL_mul k T _ i hq]
  have hq_cont := (contDiff_of_mem_polyFunSubmodule hq).continuous
  have hint (j : Fin 2) :
      IntegrableOn (fun z ↦
          triangleEdgeTrace T i (TauCeti.W1p.restrictL hsubT (u j)) z *
            (triangleNormal T i j * q z)) (triangleEdge T i) (μHE[1] : Measure Vec2) :=
    (Lp.memLp _).integrable_mul (memLp_edge_of_cont T i (continuous_const.mul hq_cont))
  rw [← integral_add (hint 0) (hint 1)]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have hin : ∀ a₀ a₁ : ℝ, ⟪vec2 a₀ a₁, triangleNormal T i⟫_ℝ =
      a₀ * triangleNormal T i 0 + a₁ * triangleNormal T i 1 := fun a₀ a₁ ↦ by
    conv_lhs => rw [← vec2_eta (triangleNormal T i), inner_vec2]
  rw [hin]; ring

private lemma trianglePiolaRTInterpL_normal_jump_eq_zero (k : ℕ) {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2))
    (u : Fin 2 → TauCeti.W1p volume Omega 2)
    {e : Set Vec2} (he : e ∈ interiorEdges (Omega : Set Vec2) mesh)
    {T₁ T₂ : Affine.Triangle ℝ Vec2} (hT₁ : T₁ ∈ mesh) (hT₂ : T₂ ∈ mesh) (hne : T₁ ≠ T₂)
    {i₁ i₂ : Fin 3} (hi₁ : triangleEdge T₁ i₁ = e) (hi₂ : triangleEdge T₂ i₂ = e)
    {y : Vec2} (hy : y ∈ e) :
    ⟪(trianglePiolaRTInterpL k T₁ (fun j ↦ TauCeti.W1p.restrictL
        (openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT₁) (u j)) :
        Vec2 → Vec2) y, triangleNormal T₁ i₁⟫_ℝ +
      ⟪(trianglePiolaRTInterpL k T₂ (fun j ↦ TauCeti.W1p.restrictL
          (openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT₂) (u j)) :
          Vec2 → Vec2) y, triangleNormal T₂ i₂⟫_ℝ = 0 := by
  have hsub₁ : openTriangleOpens T₁ ≤ Omega :=
    openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT₁
  have hsub₂ : openTriangleOpens T₂ ≤ Omega :=
    openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT₂
  let f₁ : Fin 2 → TauCeti.W1p volume (openTriangleOpens T₁) 2 :=
    fun j ↦ TauCeti.W1p.restrictL hsub₁ (u j)
  let f₂ : Fin 2 → TauCeti.W1p volume (openTriangleOpens T₂) 2 :=
    fun j ↦ TauCeti.W1p.restrictL hsub₂ (u j)
  let rt₁ := trianglePiolaRTInterpL k T₁ f₁
  let rt₂ := trianglePiolaRTInterpL k T₂ f₂
  let v₁ : Vec2 → Vec2 := (rt₁ : Vec2 → Vec2)
  let v₂ : Vec2 → Vec2 := (rt₂ : Vec2 → Vec2)
  have hopp := opposite_triangleNormal_of_shared_edge hconf hT₁ hT₂ hne (hi₁.trans hi₂.symm)
  obtain ⟨q₁, hq₁_mem, hq₁_eq⟩ :=
    exists_mem_polyFunSubmodule_inner_normal_of_mem_physicalRTSpace
      rt₁.2 (triangleNormal T₁ i₁) (triangleOffset T₁ i₁)
  obtain ⟨q₂, hq₂_mem, hq₂_eq⟩ :=
    exists_mem_polyFunSubmodule_inner_normal_of_mem_physicalRTSpace
      rt₂.2 (triangleNormal T₂ i₂) (triangleOffset T₂ i₂)
  have hq₁_on : EqOn (fun z ↦ ⟪v₁ z, triangleNormal T₁ i₁⟫_ℝ) q₁ e := fun z hz ↦
    hq₁_eq z ((mem_triangleEdge_iff_inner_eq T₁ i₁
      (triangleEdge_subset_closedInterior T₁ i₁ (hi₁.symm ▸ hz))).mp (hi₁.symm ▸ hz))
  have hq₂_on : EqOn (fun z ↦ ⟪v₂ z, triangleNormal T₂ i₂⟫_ℝ) q₂ e := fun z hz ↦
    hq₂_eq z ((mem_triangleEdge_iff_inner_eq T₂ i₂
      (triangleEdge_subset_closedInterior T₂ i₂ (hi₂.symm ▸ hz))).mp (hi₂.symm ▸ hz))
  let q_sum : Vec2 → ℝ := q₁ + q₂
  have hq_sum_mem : q_sum ∈ Module.polyFunSubmodule Vec2 k := Submodule.add_mem _ hq₁_mem hq₂_mem
  have hq_sum_cd := contDiff_of_mem_polyFunSubmodule hq_sum_mem
  have htr_sum (j : Fin 2) :
      ∫ z in e, triangleEdgeTrace T₁ i₁ (f₁ j) z *
          (triangleNormal T₁ i₁ j * q_sum z) ∂(μHE[1] : Measure Vec2) =
        ∫ z in e, triangleEdgeTrace T₂ i₂ (f₂ j) z *
          (triangleNormal T₁ i₁ j * q_sum z) ∂(μHE[1] : Measure Vec2) :=
    setIntegral_triangleEdgeTrace_interiorEdge_eq hconf hreg he hT₁ hT₂ hne hi₁ hi₂ (u j)
      (contDiff_const.mul hq_sum_cd)
  have hed1 := setIntegral_edge_trianglePiolaRTInterpL_trace k hsub₁ u i₁ hi₁ hq_sum_mem
  have hed2 := setIntegral_edge_trianglePiolaRTInterpL_trace k hsub₂ u i₂ hi₂ hq_sum_mem
  have he_meas : MeasurableSet e := hi₂ ▸ (isCompact_triangleEdge T₂ i₂).measurableSet
  have hnorm_neg (j : Fin 2) :
      ∫ z in e, triangleEdgeTrace T₂ i₂ (f₂ j) z *
          (triangleNormal T₂ i₂ j * q_sum z) ∂(μHE[1] : Measure Vec2) =
        -∫ z in e, triangleEdgeTrace T₂ i₂ (f₂ j) z *
            (triangleNormal T₁ i₁ j * q_sum z) ∂(μHE[1] : Measure Vec2) := by
    have hnj : triangleNormal T₂ i₂ j = -triangleNormal T₁ i₁ j := congrArg (· j) hopp
    refine Eq.trans (setIntegral_congr_fun he_meas fun z _ ↦ ?_) (integral_neg _)
    exact (congrArg (fun r ↦ triangleEdgeTrace T₂ i₂ (f₂ j) z * (r * q_sum z)) hnj).trans
      (by ring)
  have hj0 :
      ∫ z in e, triangleEdgeTrace T₂ i₂ (f₂ 0) z *
          (triangleNormal T₂ i₂ 0 * q_sum z) ∂(μHE[1] : Measure Vec2) =
        -∫ z in e, triangleEdgeTrace T₁ i₁ (f₁ 0) z *
          (triangleNormal T₁ i₁ 0 * q_sum z) ∂(μHE[1] : Measure Vec2) :=
    (hnorm_neg 0).trans (congrArg Neg.neg (htr_sum 0).symm)
  have hj1 :
      ∫ z in e, triangleEdgeTrace T₂ i₂ (f₂ 1) z *
          (triangleNormal T₂ i₂ 1 * q_sum z) ∂(μHE[1] : Measure Vec2) =
        -∫ z in e, triangleEdgeTrace T₁ i₁ (f₁ 1) z *
          (triangleNormal T₁ i₁ 1 * q_sum z) ∂(μHE[1] : Measure Vec2) :=
    (hnorm_neg 1).trans (congrArg Neg.neg (htr_sum 1).symm)
  have hed1_2 :
      ∫ z in e, ⟪v₁ z, triangleNormal T₁ i₁⟫_ℝ * q_sum z ∂(μHE[1] : Measure Vec2) +
        ∫ z in e, ⟪v₂ z, triangleNormal T₂ i₂⟫_ℝ * q_sum z ∂(μHE[1] : Measure Vec2) = 0 := by
    have hsum := congrArg₂ (· + ·) hed1 (hed2.trans (congrArg₂ (· + ·) hj0 hj1))
    linarith
  have hv₁_cont : Continuous v₁ := (contDiff_of_mem_physicalRTSpace rt₁.2).continuous
  have hv₂_cont : Continuous v₂ := (contDiff_of_mem_physicalRTSpace rt₂.2).continuous
  have hint₁ : IntegrableOn (fun z ↦ ⟪v₁ z, triangleNormal T₁ i₁⟫_ℝ * q_sum z) e
      (μHE[1] : Measure Vec2) :=
    hi₁ ▸ integrableOn_edge_cont ((hv₁_cont.inner continuous_const).mul hq_sum_cd.continuous)
  have hint₂ : IntegrableOn (fun z ↦ ⟪v₂ z, triangleNormal T₂ i₂⟫_ℝ * q_sum z) e
      (μHE[1] : Measure Vec2) :=
    hi₂ ▸ integrableOn_edge_cont ((hv₂_cont.inner continuous_const).mul hq_sum_cd.continuous)
  have hcongr_sum : ∫ z in e, q_sum z * q_sum z ∂(μHE[1] : Measure Vec2) =
      ∫ z in e, ⟪v₁ z, triangleNormal T₁ i₁⟫_ℝ * q_sum z ∂(μHE[1] : Measure Vec2) +
        ∫ z in e, ⟪v₂ z, triangleNormal T₂ i₂⟫_ℝ * q_sum z ∂(μHE[1] : Measure Vec2) := by
    refine Eq.trans (setIntegral_congr_fun he_meas fun z hz ↦ ?_) (integral_add hint₁ hint₂)
    have h1 := hq₁_on hz
    have h2 := hq₂_on hz
    change (q₁ z + q₂ z) * (q₁ z + q₂ z) =
      ⟪v₁ z, triangleNormal T₁ i₁⟫_ℝ * (q₁ z + q₂ z) +
        ⟪v₂ z, triangleNormal T₂ i₂⟫_ℝ * (q₁ z + q₂ z)
    rw [← h1, ← h2]; ring
  have hint_eq0 := hcongr_sum.trans hed1_2
  have hq_zero : q_sum y = 0 := by
    by_contra hnz
    have hpos := setIntegral_triangleEdge_bump_pos (g := fun z ↦ q_sum z * q_sum z)
      (hi₁.symm ▸ hy) (hq_sum_cd.continuous.mul hq_sum_cd.continuous)
      (fun z _ ↦ mul_self_nonneg _) (mul_self_pos.mpr hnz)
    rw [hi₁, hint_eq0] at hpos; exact lt_irrefl 0 hpos
  calc ⟪v₁ y, triangleNormal T₁ i₁⟫_ℝ + ⟪v₂ y, triangleNormal T₂ i₂⟫_ℝ
      = q₁ y + q₂ y := congrArg₂ (· + ·) (hq₁_on hy) (hq₂_on hy)
    _ = q_sum y := rfl
    _ = 0 := hq_zero

private lemma exists_mem_globalRTSpace_trianglePiolaRTInterpL (k : ℕ) {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2))
    (u : Fin 2 → TauCeti.W1p volume Omega 2) :
    ∃ τ ∈ globalRTSpace Omega mesh k,
      ∀ (T : Affine.Triangle ℝ Vec2) (hT : T ∈ mesh),
        (HDiv2D.val τ : Vec2 → Vec2) =ᵐ[volume.restrict (openTriangle T)]
          (trianglePiolaRTInterpL k T (fun j ↦ TauCeti.W1p.restrictL
            (openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT) (u j)) :
            Vec2 → Vec2) := by
  classical
  have hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2) :=
    fun _ hT ↦ openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT
  let v : Affine.Triangle ℝ Vec2 → Vec2 → Vec2 := fun T ↦
    if hT : T ∈ mesh then
      (trianglePiolaRTInterpL k T (fun j ↦ TauCeti.W1p.restrictL (hsub T hT) (u j)) : Vec2 → Vec2)
    else 0
  have hv_mem : ∀ T ∈ mesh, v T ∈ physicalRTSpace k := fun T hT ↦ by
    dsimp only [v]; split_ifs; exact (trianglePiolaRTInterpL k T _).2
  have hv_eq : ∀ (T : Affine.Triangle ℝ Vec2) (hT : T ∈ mesh), v T =
      (trianglePiolaRTInterpL k T (fun j ↦ TauCeti.W1p.restrictL (hsub T hT) (u j)) :
        Vec2 → Vec2) := fun T hT ↦ by
    dsimp only [v]; split_ifs; rfl
  have hjump : ∀ e ∈ interiorEdges (Omega : Set Vec2) mesh,
      ∀ T₁ ∈ mesh, ∀ T₂ ∈ mesh, ∀ i₁ i₂ : Fin 3,
        T₁ ≠ T₂ → incidentTriangles mesh e = ({T₁, T₂} : Finset (Affine.Triangle ℝ Vec2)) →
        triangleEdge T₁ i₁ = e → triangleEdge T₂ i₂ = e →
        ∀ y ∈ e, ⟪v T₁ y, triangleNormal T₁ i₁⟫_ℝ + ⟪v T₂ y, triangleNormal T₂ i₂⟫_ℝ = 0 := by
    intro e he T₁ hT₁ T₂ hT₂ i₁ i₂ hne _ hi₁ hi₂ y hy
    have he1 := congrArg (fun f : Vec2 → Vec2 ↦ ⟪f y, triangleNormal T₁ i₁⟫_ℝ) (hv_eq T₁ hT₁)
    have he2 := congrArg (fun f : Vec2 → Vec2 ↦ ⟪f y, triangleNormal T₂ i₂⟫_ℝ) (hv_eq T₂ hT₂)
    exact (congrArg₂ (· + ·) he1 he2).trans
      (trianglePiolaRTInterpL_normal_jump_eq_zero k hconf hreg u he hT₁ hT₂ hne hi₁ hi₂ hy)
  obtain ⟨τ, hτ_mem, hτ_ae⟩ :=
    (mem_globalRTSpace_iff_normal_jump_eq_zero hconf hreg hv_mem).mpr hjump
  refine ⟨τ, hτ_mem, fun T hT ↦ ?_⟩
  simpa only [hv_eq T hT] using (hτ_ae T hT).1

private def globalRTInterpFun (k : ℕ) {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2))
    (u : Fin 2 → TauCeti.W1p volume Omega 2) : globalRTSpace Omega mesh k :=
  ⟨(exists_mem_globalRTSpace_trianglePiolaRTInterpL k hconf hreg u).choose,
    (exists_mem_globalRTSpace_trianglePiolaRTInterpL k hconf hreg u).choose_spec.1⟩

private lemma globalRTAt_globalRTInterpFun (k : ℕ) {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2))
    (u : Fin 2 → TauCeti.W1p volume Omega 2) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    globalRTAt (globalRTInterpFun k hconf hreg u) hT =
      trianglePiolaRTInterpL k T (fun j ↦ TauCeti.W1p.restrictL
        (openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT) (u j)) :=
  globalRTAt_unique (fun _ hT' ↦ openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT')
    (globalRTInterpFun k hconf hreg u) hT (trianglePiolaRTInterpL k T _).2
    ((exists_mem_globalRTSpace_trianglePiolaRTInterpL k hconf hreg u).choose_spec.2 T hT)

private lemma globalRTInterpFun_add (k : ℕ) {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2))
    (u₁ u₂ : Fin 2 → TauCeti.W1p volume Omega 2) :
    globalRTInterpFun k hconf hreg (u₁ + u₂) =
      globalRTInterpFun k hconf hreg u₁ + globalRTInterpFun k hconf hreg u₂ := by
  have hsub : ∀ T ∈ mesh, openTriangleOpens T ≤ Omega :=
    fun _ hT ↦ openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT
  apply globalRTEvalLM_injective hconf hreg k
  funext ⟨T, hT⟩
  have hlhs :
      globalRTEvalLM Omega mesh hsub k (globalRTInterpFun k hconf hreg (u₁ + u₂)) ⟨T, hT⟩ =
        trianglePiolaRTInterpL k T (fun j ↦ TauCeti.W1p.restrictL (hsub T hT) ((u₁ + u₂) j)) :=
    (globalRTEvalLM_apply Omega mesh hsub k _ _).trans
      (globalRTAt_globalRTInterpFun k hconf hreg _ hT)
  have hrhs :
      globalRTEvalLM Omega mesh hsub k
          (globalRTInterpFun k hconf hreg u₁ + globalRTInterpFun k hconf hreg u₂) ⟨T, hT⟩ =
        trianglePiolaRTInterpL k T (fun j ↦ TauCeti.W1p.restrictL (hsub T hT) (u₁ j)) +
        trianglePiolaRTInterpL k T (fun j ↦ TauCeti.W1p.restrictL (hsub T hT) (u₂ j)) :=
    (globalRTEvalLM_apply Omega mesh hsub k _ _).trans <|
      (globalRTAt_add hsub _ _ hT).trans <|
      congrArg₂ (· + ·)
        (globalRTAt_globalRTInterpFun k hconf hreg u₁ hT)
        (globalRTAt_globalRTInterpFun k hconf hreg u₂ hT)
  have harg : (fun j : Fin 2 ↦ TauCeti.W1p.restrictL (hsub T hT) ((u₁ + u₂) j)) =
      (fun j : Fin 2 ↦ TauCeti.W1p.restrictL (hsub T hT) (u₁ j)) +
      (fun j : Fin 2 ↦ TauCeti.W1p.restrictL (hsub T hT) (u₂ j)) :=
    funext fun j ↦ (TauCeti.W1p.restrictL (hsub T hT)).map_add (u₁ j) (u₂ j)
  have hmid :
      trianglePiolaRTInterpL k T (fun j ↦ TauCeti.W1p.restrictL (hsub T hT) ((u₁ + u₂) j)) =
        trianglePiolaRTInterpL k T (fun j ↦ TauCeti.W1p.restrictL (hsub T hT) (u₁ j)) +
        trianglePiolaRTInterpL k T (fun j ↦ TauCeti.W1p.restrictL (hsub T hT) (u₂ j)) :=
    (congrArg (trianglePiolaRTInterpL k T) harg).trans ((trianglePiolaRTInterpL k T).map_add _ _)
  exact hlhs.trans (hmid.trans hrhs.symm)

private lemma globalRTInterpFun_smul (k : ℕ) {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (c : ℝ)
    (u : Fin 2 → TauCeti.W1p volume Omega 2) :
    globalRTInterpFun k hconf hreg (c • u) = c • globalRTInterpFun k hconf hreg u := by
  have hsub : ∀ T ∈ mesh, openTriangleOpens T ≤ Omega :=
    fun _ hT ↦ openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT
  apply globalRTEvalLM_injective hconf hreg k
  funext ⟨T, hT⟩
  have hlhs :
      globalRTEvalLM Omega mesh hsub k (globalRTInterpFun k hconf hreg (c • u)) ⟨T, hT⟩ =
        trianglePiolaRTInterpL k T (fun j ↦ TauCeti.W1p.restrictL (hsub T hT) ((c • u) j)) :=
    (globalRTEvalLM_apply Omega mesh hsub k _ _).trans
      (globalRTAt_globalRTInterpFun k hconf hreg _ hT)
  have hrhs :
      globalRTEvalLM Omega mesh hsub k (c • globalRTInterpFun k hconf hreg u) ⟨T, hT⟩ =
        c • trianglePiolaRTInterpL k T (fun j ↦ TauCeti.W1p.restrictL (hsub T hT) (u j)) :=
    (globalRTEvalLM_apply Omega mesh hsub k _ _).trans <|
      (globalRTAt_smul hsub c _ hT).trans <|
      congrArg (c • ·) (globalRTAt_globalRTInterpFun k hconf hreg u hT)
  let r : Fin 2 → TauCeti.W1p volume (openTriangleOpens T) 2 :=
    fun j ↦ TauCeti.W1p.restrictL (hsub T hT) (u j)
  have harg : (fun j : Fin 2 ↦ TauCeti.W1p.restrictL (hsub T hT) ((c • u) j)) = c • r :=
    funext fun j ↦ (TauCeti.W1p.restrictL (hsub T hT)).map_smul c (u j)
  have hmid :
      trianglePiolaRTInterpL k T (fun j ↦ TauCeti.W1p.restrictL (hsub T hT) ((c • u) j)) =
        c • trianglePiolaRTInterpL k T r :=
    (congrArg (trianglePiolaRTInterpL k T) harg).trans ((trianglePiolaRTInterpL k T).map_smul c r)
  exact hlhs.trans (hmid.trans hrhs.symm)

private def globalRTInterpLM (k : ℕ) {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) :
    (Fin 2 → TauCeti.W1p volume Omega 2) →ₗ[ℝ] globalRTSpace Omega mesh k where
  toFun := globalRTInterpFun k hconf hreg
  map_add' := globalRTInterpFun_add k hconf hreg
  map_smul' := globalRTInterpFun_smul k hconf hreg

private lemma memLp_rt (T : Affine.Triangle ℝ Vec2) {k : ℕ} (v : physicalRTSpace k) :
    MemLp (v : Vec2 → Vec2) 2 (volume.restrict (openTriangle T)) :=
  memLp_of_cont_isBounded (isOpen_openTriangle T).measurableSet (isBounded_openTriangle T)
    (contDiff_of_mem_physicalRTSpace v.2).continuous

private lemma memLp_div_rt (T : Affine.Triangle ℝ Vec2) {k : ℕ} (v : physicalRTSpace k) :
    MemLp (divVec2 (v : Vec2 → Vec2)) 2 (volume.restrict (openTriangle T)) :=
  memLp_of_cont_isBounded (isOpen_openTriangle T).measurableSet (isBounded_openTriangle T)
    (contDiff_of_mem_polyFunSubmodule
      (divVec2_mem_polyFunSubmodule_of_mem_physicalRTSpace v.2)).continuous

private def lpOfPhysicalRT (T : Affine.Triangle ℝ Vec2) {k : ℕ} (v : physicalRTSpace k) :
    Lp Vec2 2 (volume.restrict (openTriangle T)) :=
  (memLp_rt T v).toLp v.1

private def lpDivOfPhysicalRT (T : Affine.Triangle ℝ Vec2) {k : ℕ} (v : physicalRTSpace k) :
    Lp ℝ 2 (volume.restrict (openTriangle T)) :=
  (memLp_div_rt T v).toLp (divVec2 v.1)

private lemma lpOfPhysicalRT_add (T : Affine.Triangle ℝ Vec2) {k : ℕ}
    (v₁ v₂ : physicalRTSpace k) :
    lpOfPhysicalRT T (v₁ + v₂) = lpOfPhysicalRT T v₁ + lpOfPhysicalRT T v₂ :=
  MemLp.toLp_add (memLp_rt T v₁) (memLp_rt T v₂)

private lemma lpOfPhysicalRT_smul (T : Affine.Triangle ℝ Vec2) {k : ℕ} (c : ℝ)
    (v : physicalRTSpace k) :
    lpOfPhysicalRT T (c • v) = c • lpOfPhysicalRT T v :=
  MemLp.toLp_const_smul c (memLp_rt T v)

private lemma lpDivOfPhysicalRT_add (T : Affine.Triangle ℝ Vec2) {k : ℕ}
    (v₁ v₂ : physicalRTSpace k) :
    lpDivOfPhysicalRT T (v₁ + v₂) = lpDivOfPhysicalRT T v₁ + lpDivOfPhysicalRT T v₂ := by
  apply Lp.ext
  have hda : divVec2 (v₁ + v₂ : physicalRTSpace k).1 = divVec2 v₁.1 + divVec2 v₂.1 :=
    (coe_divVec2RTSpaceLM_apply (v₁ + v₂)).symm.trans <|
      (congrArg (fun d : Module.polyFunSubmodule Vec2 k ↦ (d : Vec2 → ℝ))
        ((divVec2RTSpaceLM k).map_add v₁ v₂)).trans <|
        (Submodule.coe_add _ _).trans <|
          congrArg₂ (· + ·) (coe_divVec2RTSpaceLM_apply v₁) (coe_divVec2RTSpaceLM_apply v₂)
  filter_upwards [(memLp_div_rt T (v₁ + v₂)).coeFn_toLp,
    (memLp_div_rt T v₁).coeFn_toLp, (memLp_div_rt T v₂).coeFn_toLp,
    Lp.coeFn_add (lpDivOfPhysicalRT T v₁) (lpDivOfPhysicalRT T v₂)] with x h0 h1 h2 ha
  exact h0.trans <| (congrFun hda x).trans <|
    (congrArg₂ (· + ·) h1.symm h2.symm).trans ha.symm

private lemma lpDivOfPhysicalRT_smul (T : Affine.Triangle ℝ Vec2) {k : ℕ} (c : ℝ)
    (v : physicalRTSpace k) :
    lpDivOfPhysicalRT T (c • v) = c • lpDivOfPhysicalRT T v := by
  apply Lp.ext
  have hds : divVec2 (c • v : physicalRTSpace k).1 = c • divVec2 v.1 :=
    (coe_divVec2RTSpaceLM_apply (c • v)).symm.trans <|
      (congrArg (fun d : Module.polyFunSubmodule Vec2 k ↦ (d : Vec2 → ℝ))
        ((divVec2RTSpaceLM k).map_smul c v)).trans <|
        (Submodule.coe_smul _ _).trans <|
          congrArg (c • ·) (coe_divVec2RTSpaceLM_apply v)
  filter_upwards [(memLp_div_rt T (c • v)).coeFn_toLp,
    (memLp_div_rt T v).coeFn_toLp,
    Lp.coeFn_smul c (lpDivOfPhysicalRT T v)] with x h0 h1 hs
  exact h0.trans <| (congrFun hds x).trans <|
    (congrArg (c * ·) h1.symm).trans hs.symm

private def lpJetOfRT (k : ℕ) (T : Affine.Triangle ℝ Vec2) :
    physicalRTSpace k →L[ℝ]
      WithLp 2 (Lp Vec2 2 (volume.restrict (openTriangle T)) ×
        Lp ℝ 2 (volume.restrict (openTriangle T))) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (lpOfPhysicalRT T v, lpDivOfPhysicalRT T v)
      map_add' := fun v₁ v₂ ↦ WithLp.ofLp_injective 2 <|
        Prod.ext (lpOfPhysicalRT_add T v₁ v₂) (lpDivOfPhysicalRT_add T v₁ v₂)
      map_smul' := fun c v ↦ WithLp.ofLp_injective 2 <|
        Prod.ext (lpOfPhysicalRT_smul T c v) (lpDivOfPhysicalRT_smul T c v) }

private lemma norm_lpJetOfRT_sq (k : ℕ) (T : Affine.Triangle ℝ Vec2) (v : physicalRTSpace k) :
    ‖lpJetOfRT k T v‖ ^ 2 =
      (∫ x in openTriangle T, ‖(v : Vec2 → Vec2) x‖ ^ 2) +
        ∫ x in openTriangle T, (divVec2 (v : Vec2 → Vec2) x) ^ 2 := by
  have hprod : ‖lpJetOfRT k T v‖ ^ 2 =
      ‖lpOfPhysicalRT T v‖ ^ 2 + ‖lpDivOfPhysicalRT T v‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  have h1 : ‖lpOfPhysicalRT T v‖ ^ 2 = ∫ x in openTriangle T, ‖(v : Vec2 → Vec2) x‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]; refine integral_congr_ae ?_
    filter_upwards [(memLp_rt T v).coeFn_toLp] with x hx
    exact congrArg (‖·‖ ^ 2) hx
  have h2 : ‖lpDivOfPhysicalRT T v‖ ^ 2 =
      ∫ x in openTriangle T, (divVec2 (v : Vec2 → Vec2) x) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]; refine integral_congr_ae ?_
    filter_upwards [(memLp_div_rt T v).coeFn_toLp] with x hx
    exact (congrArg (‖·‖ ^ 2) hx).trans (by rw [Real.norm_eq_abs, sq_abs])
  exact hprod.trans (congrArg₂ (· + ·) h1 h2)

private lemma norm_sq_globalRTSpace_eq_sum (k : ℕ) {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2))
    (hsub : ∀ T ∈ mesh, openTriangleOpens T ≤ Omega)
    (τ : globalRTSpace Omega mesh k) :
    ‖τ‖ ^ 2 = ∑ T ∈ mesh.attach, ‖lpJetOfRT k T.1 (globalRTAt τ T.2)‖ ^ 2 := by
  have hsq : ‖τ‖ ^ 2 = ‖HDiv2D.val τ.1‖ ^ 2 + ‖HDiv2D.div τ.1‖ ^ 2 :=
    HDiv2D.norm_sq_eq_norm_val_sq_add_norm_div_sq τ.1
  have hv : ‖HDiv2D.val τ.1‖ ^ 2 =
      ∑ T ∈ mesh.attach, ∫ x in openTriangle T.1, ‖(HDiv2D.val τ.1 : Vec2 → Vec2) x‖ ^ 2 :=
    (Lp.integral_norm_sq_eq_norm_sq (HDiv2D.val τ.1)).symm.trans <|
      (setIntegral_openTriangle_sum_eq hconf hreg (integrable_norm_sq (HDiv2D.val τ.1))).trans
      (Finset.sum_attach mesh _).symm
  have hd : ‖HDiv2D.div τ.1‖ ^ 2 =
      ∑ T ∈ mesh.attach, ∫ x in openTriangle T.1, ‖(HDiv2D.div τ.1 : Vec2 → ℝ) x‖ ^ 2 :=
    (Lp.integral_norm_sq_eq_norm_sq (HDiv2D.div τ.1)).symm.trans <|
      (setIntegral_openTriangle_sum_eq hconf hreg (integrable_norm_sq (HDiv2D.div τ.1))).trans
      (Finset.sum_attach mesh _).symm
  refine (hsq.trans (congrArg₂ (· + ·) hv hd)).trans ?_
  refine (Finset.sum_add_distrib.symm).trans (Finset.sum_congr rfl fun T _ ↦ ?_)
  have h1 : ∫ x in openTriangle T.1, ‖(HDiv2D.val τ.1 : Vec2 → Vec2) x‖ ^ 2 =
      ∫ x in openTriangle T.1, ‖(globalRTAt τ T.2 : Vec2 → Vec2) x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [globalRTAt_ae hsub τ T.2] with x hx
    exact congrArg (‖·‖ ^ 2) hx
  have h2 : ∫ x in openTriangle T.1, ‖(HDiv2D.div τ.1 : Vec2 → ℝ) x‖ ^ 2 =
      ∫ x in openTriangle T.1, (divVec2 (globalRTAt τ T.2 : Vec2 → Vec2) x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [div_globalRTSpace_ae hsub τ T.2] with x hx
    exact (congrArg (‖·‖ ^ 2) hx).trans (by rw [Real.norm_eq_abs, sq_abs])
  exact (congrArg₂ (· + ·) h1 h2).trans (norm_lpJetOfRT_sq k T.1 (globalRTAt τ T.2)).symm

private lemma globalRTInterpLM_norm_le (k : ℕ) {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : Fin 2 → TauCeti.W1p volume Omega 2,
        ‖globalRTInterpLM k hconf hreg u‖ ≤ C * ‖u‖ := by
  classical
  have hsub : ∀ T ∈ mesh, openTriangleOpens T ≤ Omega :=
    fun _ hT ↦ openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT
  let L_T : ∀ T ∈ mesh, (Fin 2 → TauCeti.W1p volume Omega 2) →L[ℝ]
      WithLp 2 (Lp Vec2 2 (volume.restrict (openTriangle T)) ×
        Lp ℝ 2 (volume.restrict (openTriangle T))) := fun T hT ↦
    (lpJetOfRT k T).comp <| (trianglePiolaRTInterpL k T).comp <|
      ContinuousLinearMap.pi fun j ↦
        (TauCeti.W1p.restrictL (hsub T hT)).comp (ContinuousLinearMap.proj j)
  let C : ℝ := ∑ T ∈ mesh.attach, ‖L_T T.1 T.2‖
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun T _ ↦ norm_nonneg _
  refine ⟨C, hC_nn, fun u ↦ ?_⟩
  refine le_of_sq_le_sq ?_ (mul_nonneg hC_nn (norm_nonneg u))
  have hsum_eq := norm_sq_globalRTSpace_eq_sum k hconf hreg hsub (globalRTInterpLM k hconf hreg u)
  have hterm (T : { x // x ∈ mesh }) :
      lpJetOfRT k T.1 (globalRTAt (globalRTInterpLM k hconf hreg u) T.2) = L_T T.1 T.2 u :=
    congrArg (lpJetOfRT k T.1) (globalRTAt_globalRTInterpFun k hconf hreg u T.2)
  calc ‖globalRTInterpLM k hconf hreg u‖ ^ 2
      = ∑ T ∈ mesh.attach, ‖L_T T.1 T.2 u‖ ^ 2 := by
        refine hsum_eq.trans (Finset.sum_congr rfl fun T _ ↦ ?_)
        exact congrArg (‖·‖ ^ 2) (hterm T)
    _ ≤ ∑ T ∈ mesh.attach, (‖L_T T.1 T.2‖ * ‖u‖) ^ 2 :=
        Finset.sum_le_sum fun T _ ↦
          pow_le_pow_left₀ (norm_nonneg _) ((L_T T.1 T.2).le_opNorm u) 2
    _ ≤ (∑ T ∈ mesh.attach, ‖L_T T.1 T.2‖ * ‖u‖) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun T _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg u)
    _ = (C * ‖u‖) ^ 2 := by rw [Finset.sum_mul]

/-- **Global $H(\mathrm{div}; \Omega)$ Raviart–Thomas interpolant**
(`\label{def:ss-global-rt-interp}`): bounded linear operator `globalRTInterpL k hconf hreg`
mapping `(Fin 2 → TauCeti.W1p volume Omega 2)` into `globalRTSpace Omega mesh k` whose restriction
on each element `T ∈ mesh` agrees almost everywhere with `trianglePiolaRTInterpL k T` applied to
the restricted coordinates. -/
def globalRTInterpL (k : ℕ) {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) :
    (Fin 2 → TauCeti.W1p volume Omega 2) →L[ℝ] globalRTSpace Omega mesh k :=
  (globalRTInterpLM k hconf hreg).mkContinuous
    (globalRTInterpLM_norm_le k hconf hreg).choose
    (globalRTInterpLM_norm_le k hconf hreg).choose_spec.2

/-- Local polynomial value of `globalRTInterpL k hconf hreg u` on any mesh triangle `T ∈ mesh`. -/
@[simp]
theorem globalRTAt_globalRTInterpL (k : ℕ) {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2))
    (u : Fin 2 → TauCeti.W1p volume Omega 2) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    globalRTAt (globalRTInterpL k hconf hreg u) hT =
      trianglePiolaRTInterpL k T (fun j ↦ TauCeti.W1p.restrictL
        (openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT) (u j)) := by
  rw [globalRTInterpL, LinearMap.mkContinuous_apply]
  exact globalRTAt_globalRTInterpFun k hconf hreg u hT

/-- **Elementwise $\mathcal{P}_k$-divergence preservation of `globalRTInterpL`**
(`\label{thm:ss-global-rt-interp-div}`): for every `u : Fin 2 → TauCeti.W1p volume Omega 2`,
every `T ∈ mesh`, and every `q ∈ Module.polyFunSubmodule Vec2 k`,
`∫ x in openTriangle T, HDiv2D.div (globalRTInterpL k hconf hreg u).1 x * q x =
∫ x in openTriangle T, HDiv2D.div (ofCoordW1p (u 0) (u 1)) x * q x`. -/
theorem setIntegral_div_globalRTInterpL_mul (k : ℕ) {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2))
    (u : Fin 2 → TauCeti.W1p volume Omega 2) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh)
    {q : Vec2 → ℝ} (hq : q ∈ Module.polyFunSubmodule Vec2 k) :
    ∫ x in openTriangle T, HDiv2D.div (globalRTInterpL k hconf hreg u).1 x * q x =
      ∫ x in openTriangle T, HDiv2D.div (ofCoordW1p (u 0) (u 1)) x * q x := by
  have hsub : ∀ T ∈ mesh, openTriangleOpens T ≤ Omega :=
    fun _ hT ↦ openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT
  have hdiv_ae := div_globalRTSpace_ae hsub (globalRTInterpL k hconf hreg u) hT
  rw [globalRTAt_globalRTInterpL k hconf hreg u hT] at hdiv_ae
  have hlhs : ∫ x in openTriangle T, HDiv2D.div (globalRTInterpL k hconf hreg u).1 x * q x =
      ∫ x in openTriangle T, divVec2 (trianglePiolaRTInterpL k T
        (fun j ↦ TauCeti.W1p.restrictL (hsub T hT) (u j)) : Vec2 → Vec2) x * q x := by
    refine integral_congr_ae ?_; filter_upwards [hdiv_ae] with x hx; rw [hx]
  rw [hlhs, setIntegral_divVec2_trianglePiolaRTInterpL_mul k T _ hq]
  refine integral_congr_ae ?_
  have hg0 : TauCeti.W1p.gradient (TauCeti.W1p.restrictL (hsub T hT) (u 0)) =ᵐ[
      volume.restrict (openTriangle T)] TauCeti.W1p.gradient (u 0) :=
    TauCeti.W1p.gradient_restrictL_ae (hsub T hT) (u 0)
  have hg1 : TauCeti.W1p.gradient (TauCeti.W1p.restrictL (hsub T hT) (u 1)) =ᵐ[
      volume.restrict (openTriangle T)] TauCeti.W1p.gradient (u 1) :=
    TauCeti.W1p.gradient_restrictL_ae (hsub T hT) (u 1)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub T hT) (div_ofCoordW1p_ae (u 0) (u 1)),
    div_ofCoordW1p_ae (TauCeti.W1p.restrictL (hsub T hT) (u 0))
      (TauCeti.W1p.restrictL (hsub T hT) (u 1)), hg0, hg1] with x h1 h2 h0g h1g
  rw [h1, h2, h0g, h1g]

private lemma sobolevSeminorm_sq_eq_sum_mesh {m : ℕ} (hm : 1 ≤ m) {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2))
    (hsub : ∀ T ∈ mesh, openTriangleOpens T ≤ Omega) (u : TauCeti.Wkp volume Omega 2 m) :
    sobolevSeminorm Omega m m le_rfl u ^ 2 =
      ∑ T ∈ mesh.attach, sobolevSeminorm (openTriangleOpens T.1) m m le_rfl
        (TauCeti.Wkp.restrictL (hsub T.1 T.2) m u) ^ 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rw [sobolevSeminorm_succ_order, lowerOrderN_self, ← Lp.integral_norm_sq_eq_norm_sq,
    setIntegral_openTriangle_sum_eq hconf hreg (integrable_norm_sq _), ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [sobolevSeminorm_succ_order, lowerOrderN_self, ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top
      (by rw [one_smul]; exact Measure.restrict_mono (hsub T.1 T.2) le_rfl)
      (TauCeti.Wkp.iteratedGradient j u)] with x hx
  rw [TauCeti.Wkp.iteratedGradient_restrictL, hx]

private lemma setIntegral_openTriangle_rtInterp_err_sq (k m : ℕ) (hm : 1 ≤ m)
    {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2))
    (hsub : ∀ T ∈ mesh, openTriangleOpens T ≤ Omega)
    (τ : Fin 2 → TauCeti.Wkp volume Omega 2 m) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh) :
    let τ1 : Fin 2 → TauCeti.W1p volume Omega 2 := fun j ↦ lowerOrderN Omega hm (τ j)
    let uT : Fin 2 → TauCeti.Wkp volume (openTriangleOpens T) 2 m :=
      fun j ↦ TauCeti.Wkp.restrictL (hsub T hT) m (τ j)
    ∫ x in openTriangle T,
        ‖(HDiv2D.val (ofCoordW1p (τ1 0) (τ1 1)) -
          HDiv2D.val (globalRTInterpL k hconf hreg τ1).1) x‖ ^ 2 =
      ∫ x in openTriangle T,
        ‖vec2 (TauCeti.Wkp.value m (uT 0) x) (TauCeti.Wkp.value m (uT 1) x) -
          (trianglePiolaRTInterpL k T
            (fun j ↦ lowerOrderN (openTriangleOpens T) hm (uT j)) : Vec2 → Vec2) x‖ ^ 2 := by
  intro τ1 uT
  refine integral_congr_ae ?_
  have hrest_eq (j : Fin 2) :
      lowerOrderN (openTriangleOpens T) hm (uT j) = TauCeti.W1p.restrictL (hsub T hT) (τ1 j) := by
    apply TauCeti.W1p.ext_value; apply Lp.ext
    have hl : TauCeti.W1p.value (lowerOrderN (openTriangleOpens T) hm (uT j)) =
        TauCeti.Wkp.value m (uT j) :=
      (TauCeti.Wkp.value_one _).symm.trans (value_lowerOrderN (openTriangleOpens T) hm (uT j))
    have hr : TauCeti.W1p.value (τ1 j) = TauCeti.Wkp.value m (τ j) :=
      (TauCeti.Wkp.value_one _).symm.trans (value_lowerOrderN Omega hm (τ j))
    filter_upwards [TauCeti.W1p.value_restrictL_ae (hsub T hT) (τ1 j),
      TauCeti.Wkp.value_restrictL_ae (hsub T hT) m (τ j)] with x hx1 hx2
    have hxl : TauCeti.W1p.value (lowerOrderN (openTriangleOpens T) hm (uT j)) x =
        TauCeti.Wkp.value m (uT j) x := congrArg (fun f : Lp ℝ 2 _ ↦ (f : Vec2 → ℝ) x) hl
    have hxr : TauCeti.W1p.value (τ1 j) x = TauCeti.Wkp.value m (τ j) x :=
      congrArg (fun f : Lp ℝ 2 _ ↦ (f : Vec2 → ℝ) x) hr
    exact hxl.trans (hx2.trans (hxr.symm.trans hx1.symm))
  have hloc_eq : trianglePiolaRTInterpL k T
        (fun j ↦ lowerOrderN (openTriangleOpens T) hm (uT j)) =
      trianglePiolaRTInterpL k T (fun j ↦ TauCeti.W1p.restrictL (hsub T hT) (τ1 j)) :=
    congrArg (trianglePiolaRTInterpL k T) (funext hrest_eq)
  have hrt_ae := globalRTAt_ae hsub (globalRTInterpL k hconf hreg τ1) hT
  rw [globalRTAt_globalRTInterpL k hconf hreg τ1 hT, ← hloc_eq] at hrt_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub T hT)
      (Lp.coeFn_sub (HDiv2D.val (ofCoordW1p (τ1 0) (τ1 1)))
        (HDiv2D.val (globalRTInterpL k hconf hreg τ1).1)),
    ae_restrict_of_ae_restrict_of_subset (hsub T hT) (val_ofCoordW1p_ae (τ1 0) (τ1 1)),
    hrt_ae, TauCeti.Wkp.value_restrictL_ae (hsub T hT) m (τ 0),
    TauCeti.Wkp.value_restrictL_ae (hsub T hT) m (τ 1)] with x hsub_x hval_x hrt_x h0 h1
  have hcoord (j : Fin 2) : TauCeti.W1p.value (τ1 j) x = TauCeti.Wkp.value m (uT j) x := by
    have hxr : TauCeti.W1p.value (τ1 j) x = TauCeti.Wkp.value m (τ j) x :=
      congrArg (fun f : Lp ℝ 2 _ ↦ (f : Vec2 → ℝ) x)
        ((TauCeti.Wkp.value_one _).symm.trans (value_lowerOrderN Omega hm (τ j)))
    fin_cases j
    · exact hxr.trans h0.symm
    · exact hxr.trans h1.symm
  have hpt1 : HDiv2D.val (ofCoordW1p (τ1 0) (τ1 1)) x =
      vec2 (TauCeti.Wkp.value m (uT 0) x) (TauCeti.Wkp.value m (uT 1) x) :=
    hval_x.trans (congrArg₂ vec2 (hcoord 0) (hcoord 1))
  exact congrArg (‖·‖ ^ 2) (hsub_x.trans (congrArg₂ (· - ·) hpt1 hrt_x))

/-- **Global $O(h^m)$ $L^2(\Omega)$ approximation bound for `globalRTInterpL`**
(`\label{thm:ss-global-rt-interp-approx}`): for `1 ≤ m ≤ k + 1` and `σ > 0`, there exists `C > 0`
depending only on `k`, `m`, and `σ` such that on every `σ`-shape-regular conforming triangulation
`mesh` (`hne : mesh.Nonempty`) of a bounded regular-open planar domain `Omega` and every
`τ : Fin 2 → TauCeti.Wkp volume Omega 2 m`,
`‖HDiv2D.val (ofCoordW1p (lowerOrderN Omega hm (τ 0)) (lowerOrderN Omega hm (τ 1))) -
  HDiv2D.val (globalRTInterpL k hconf hreg (fun j ↦ lowerOrderN Omega hm (τ j))).1‖ ≤
  C * meshSize mesh hne ^ m * √(|τ 0|_{W^{m,2}(Ω)}^2 + |τ 1|_{W^{m,2}(Ω)}^2)`. -/
theorem exists_global_rtInterp_approx_bound (k m : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k + 1)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ C > 0, ∀ {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
      (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
      (hreg : IsRegularOpen (Omega : Set Vec2)) (hne : mesh.Nonempty),
      IsShapeRegularMesh σ mesh →
      ∀ τ : Fin 2 → TauCeti.Wkp volume Omega 2 m,
        let τ1 : Fin 2 → TauCeti.W1p volume Omega 2 := fun j ↦ lowerOrderN Omega hm (τ j)
        ‖HDiv2D.val (ofCoordW1p (τ1 0) (τ1 1)) -
            HDiv2D.val (globalRTInterpL k hconf hreg τ1).1‖ ≤
          C * meshSize mesh hne ^ m *
            Real.sqrt (sobolevSeminorm Omega m m le_rfl (τ 0) ^ 2 +
              sobolevSeminorm Omega m m le_rfl (τ 1) ^ 2) := by
  obtain ⟨C, hC, hloc⟩ := exists_trianglePiola_rtInterp_approx_bound k m hm hmk hσ
  refine ⟨C, hC, fun {Omega mesh} hconf hreg hne hmesh τ ↦ ?_⟩
  dsimp only
  let τ1 : Fin 2 → TauCeti.W1p volume Omega 2 := fun j ↦ lowerOrderN Omega hm (τ j)
  let h := meshSize mesh hne
  let s0 := sobolevSeminorm Omega m m le_rfl (τ 0)
  let s1 := sobolevSeminorm Omega m m le_rfl (τ 1)
  have hsub : ∀ T ∈ mesh, openTriangleOpens T ≤ Omega :=
    fun _ hT ↦ openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT
  have hrest_sq : s0 ^ 2 + s1 ^ 2 = ∑ T ∈ mesh.attach,
      (sobolevSeminorm (openTriangleOpens T.1) m m le_rfl
          (TauCeti.Wkp.restrictL (hsub T.1 T.2) m (τ 0)) ^ 2 +
        sobolevSeminorm (openTriangleOpens T.1) m m le_rfl
          (TauCeti.Wkp.restrictL (hsub T.1 T.2) m (τ 1)) ^ 2) := by
    rw [Finset.sum_add_distrib, ← sobolevSeminorm_sq_eq_sum_mesh hm hconf hreg hsub (τ 0),
      ← sobolevSeminorm_sq_eq_sum_mesh hm hconf hreg hsub (τ 1)]
  change ‖HDiv2D.val (ofCoordW1p (τ1 0) (τ1 1)) -
      HDiv2D.val (globalRTInterpL k hconf hreg τ1).1‖ ≤ _
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg hC.le (pow_nonneg (meshSize_pos hne).le _))
      (Real.sqrt_nonneg _))).mp ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq,
    setIntegral_openTriangle_sum_eq hconf hreg (integrable_norm_sq _), ← Finset.sum_attach]
  have hsum_le : ∑ T ∈ mesh.attach, ∫ x in openTriangle T.1,
        ‖(HDiv2D.val (ofCoordW1p (τ1 0) (τ1 1)) -
          HDiv2D.val (globalRTInterpL k hconf hreg τ1).1) x‖ ^ 2 ≤
      ∑ T ∈ mesh.attach, (C * h ^ m *
        Real.sqrt (sobolevSeminorm (openTriangleOpens T.1) m m le_rfl
            (TauCeti.Wkp.restrictL (hsub T.1 T.2) m (τ 0)) ^ 2 +
          sobolevSeminorm (openTriangleOpens T.1) m m le_rfl
            (TauCeti.Wkp.restrictL (hsub T.1 T.2) m (τ 1)) ^ 2)) ^ 2 := by
    refine Finset.sum_le_sum fun T _ ↦ ?_
    rw [setIntegral_openTriangle_rtInterp_err_sq k m hm hconf hreg hsub τ T.2]
    let uT : Fin 2 → TauCeti.Wkp volume (openTriangleOpens T.1) 2 m :=
      fun j ↦ TauCeti.Wkp.restrictL (hsub T.1 T.2) m (τ j)
    have hloc_T := hloc ((isShapeRegularMesh_iff σ mesh).mp hmesh T.1 T.2) uT
    have hsq_T := pow_le_pow_left₀ (Real.sqrt_nonneg _) hloc_T 2
    rw [Real.sq_sqrt (setIntegral_nonneg (isOpen_openTriangle T.1).measurableSet
      fun _ _ ↦ sq_nonneg _)] at hsq_T
    exact hsq_T.trans (pow_le_pow_left₀
      (mul_nonneg (mul_nonneg hC.le (pow_nonneg (triangleDiam_pos T.1).le _)) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (triangleDiam_pos T.1).le
          (triangleDiam_le_meshSize hne T.2) _) hC.le) (Real.sqrt_nonneg _)) 2)
  refine hsum_le.trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (add_nonneg (sq_nonneg s0) (sq_nonneg s1)), hrest_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [mul_pow, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]

end GlobalRTInterp

end FiniteElement.SimplicialSobolev

end
