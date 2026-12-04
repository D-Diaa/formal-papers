/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.NumericalAnalysis.FiniteVolume.TPFA.CartesianGrid
public import PaperLib.NumericalAnalysis.FiniteVolume.TPFA.DiscretePoincareBase

import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Mesh-Uniform Discrete Poincaré Inequalities on Admissible TPFA Meshes

Establishes the mesh-uniform mixed-Dirichlet discrete Poincaré inequality (`[EGH00, Lemma 9.1 /
10.2]`) on any connected bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^d$ ($d > 0$) with
closed Dirichlet boundary $\Gamma^{\mathrm{D}} \subseteq \partial\Omega$ satisfying
$\mathcal{H}^{d-1}(\Gamma^{\mathrm{D}}) > 0$, together with a concrete 2D mixed-boundary witness
on `cartesianWitness2D`, building on the ray-to-Dirichlet and convex Poincaré--Wirtinger estimates
exported by `PaperLib.NumericalAnalysis.FiniteVolume.TPFA.DiscretePoincareBase`.

Every constant depends solely on the domain geometry $(\Omega, \Gamma^{\mathrm{D}}, d)$ and is
completely independent of the Neumann boundary $\Gamma^{\mathrm{N}}$, the admissible mesh
$\mathcal{T}$, its mesh size $\mathrm{size}_{\mathcal{T}}$, and its regularity
$\mathrm{reg}_{\mathcal{T}}$.

## Main declarations

* `PaperLib.NumericalAnalysis.TPFA.AdmissibleMesh.setIntegral_sq_cellInterp_le_of_rayExit`
  (re-exported)
* `PaperLib.NumericalAnalysis.TPFA.AdmissibleMesh.setIntegral_sq_cellInterp_le_of_neuFaces_empty`
  (re-exported)
* `PaperLib.NumericalAnalysis.TPFA.AdmissibleMesh.setIntegral_sq_cellInterp_sub_avg_le_of_convex`
  (re-exported)
* `PaperLib.NumericalAnalysis.TPFA.exists_uniform_discretePoincare_of_isBoundedLipschitzDomain`
* `PaperLib.NumericalAnalysis.TPFA.exists_uniform_discretePoincare_witness_2D`
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.NumericalAnalysis.TPFA

/-! ### 1. Boundary-Chart Geometry and Convex-Anchor Transfer -/

section UniformMixedPoincare

private lemma isBounded_domain_of_mesh {d : ℕ} {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (M : AdmissibleMesh d Ω ΓD ΓN) : Bornology.IsBounded Ω := by
  have hcl : Bornology.IsBounded (closure Ω) := by
    rw [← M.iUnion_closure_cell]
    exact isBounded_iUnion.2 fun K ↦ (M.cell_isBounded K).closure
  exact hcl.subset subset_closure

private lemma meshSize_le_diam_of_mesh {d : ℕ} {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (M : AdmissibleMesh d Ω ΓD ΓN) : M.meshSize ≤ Metric.diam Ω := by
  rw [M.meshSize_def]
  exact Finset.sup'_le _ _ fun K _ ↦ Metric.diam_mono (M.cell_subset K) (isBounded_domain_of_mesh M)

private lemma isometry_boundaryGraphChart_fromCoord {d : ℕ} (C : BoundaryGraphChart d) :
    Isometry C.fromCoord := by
  refine Isometry.of_dist_eq fun a b ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, BoundaryGraphChart.fromCoord_apply,
    BoundaryGraphChart.fromCoord_apply, add_sub_add_left_eq_sub, ← map_sub,
    C.rotation.symm.norm_map]

private lemma continuous_tangentialCoord (d : ℕ) : Continuous (@tangentialCoord d) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy ↦ ?_⟩
  rw [dist_eq_norm, show tangentialCoord y - tangentialCoord x = tangentialCoord (y - x) by
    ext i; simp]
  exact (norm_tangentialCoord_le (y - x)).trans_lt (by rwa [← dist_eq_norm])

private lemma volume_boundaryGraphChart_fromCoord_image {d : ℕ} (C : BoundaryGraphChart d)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) :
    volume (C.fromCoord '' S) = volume S := by
  have heq : C.fromCoord '' S = (fun w ↦ C.center + w) '' (C.rotation.symm '' S) := by
    ext x
    simp only [mem_image, BoundaryGraphChart.fromCoord_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨C.rotation.symm y, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
  have hS_im : MeasurableSet (C.rotation.symm '' S) :=
    C.rotation.symm.toHomeomorph.toMeasurableEquiv.measurableSet_image.2 hS
  rw [heq, image_add_left, measure_preimage_add]
  have hmp := C.rotation.symm.measurePreserving
  calc volume (C.rotation.symm '' S)
      = Measure.map C.rotation.symm volume (C.rotation.symm '' S) := by rw [hmp.map_eq]
    _ = volume (C.rotation.symm ⁻¹' (C.rotation.symm '' S)) :=
        Measure.map_apply hmp.measurable hS_im
    _ = volume S := by rw [preimage_image_eq _ C.rotation.symm.injective]

private lemma chartCylinder_open_convex_ball {d : ℕ} (hd : 0 < d) (C : BoundaryGraphChart d)
    {r hlo hhi : ℝ} (hr : 0 < r) :
    let Q := C.fromCoord ''
      {y | ‖tangentialCoord y‖ < r ∧ hlo < verticalCoord y ∧ verticalCoord y < hhi}
    IsOpen Q ∧ Convex ℝ Q ∧
      ball (C.fromCoord (@euclideanSplitJoin d 0 ((hlo + hhi) / 2)))
        (min (r / 2) ((hhi - hlo) / 4)) ⊆ Q := by
  intro Q
  let Q_coord : Set (EuclideanSpace ℝ (Fin d)) :=
    {y | ‖tangentialCoord y‖ < r ∧ hlo < verticalCoord y ∧ verticalCoord y < hhi}
  let e_iso : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d) :=
    C.rotation.symm.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ _ C.center)
  have he_iso_eq : ∀ y, e_iso y = C.fromCoord y := fun y ↦ by
    simp [e_iso, BoundaryGraphChart.fromCoord_apply, vadd_eq_add]
  have hQ_eq : Q = e_iso '' Q_coord := by ext x; simp [Q, Q_coord, he_iso_eq]
  have hQ_open : IsOpen Q := by
    have hQc : IsOpen Q_coord :=
      (isOpen_lt (continuous_norm.comp (continuous_tangentialCoord d)) continuous_const).inter
        ((isOpen_lt continuous_const (continuous_verticalCoord d)).inter
          (isOpen_lt (continuous_verticalCoord d) continuous_const))
    rw [hQ_eq]; exact e_iso.toHomeomorph.isOpenMap _ hQc
  have hQ_conv : Convex ℝ Q := by
    have hQc : Convex ℝ Q_coord := by
      intro x hx y hy a b ha hb hab
      have ht_add : tangentialCoord (a • x + b • y) =
          a • tangentialCoord x + b • tangentialCoord y := by ext i; simp [tangentialCoord_apply]
      have hv_add : verticalCoord (a • x + b • y) =
          a * verticalCoord x + b * verticalCoord y := by simp [verticalCoord_apply_of_pos hd]
      have hlt : ∀ {p q c : ℝ}, p < c → q < c → a * p + b * q < c := fun {p q c} hp hq ↦ by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hq
        · calc a * p + b * q < a * c + b * c :=
                add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp ha_pos)
                  (mul_le_mul_of_nonneg_left hq.le hb)
            _ = (a + b) * c := by ring
            _ = c := by rw [hab, one_mul]
      have hgt : ∀ {p q c : ℝ}, c < p → c < q → c < a * p + b * q := fun {p q c} hp hq ↦ by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hq
        · calc c = (a + b) * c := by rw [hab, one_mul]
            _ = a * c + b * c := by ring
            _ < a * p + b * q :=
                add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp ha_pos)
                  (mul_le_mul_of_nonneg_left hq.le hb)
      refine ⟨?_, hv_add ▸ hgt hx.2.1 hy.2.1, hv_add ▸ hlt hx.2.2 hy.2.2⟩
      rw [ht_add]
      calc ‖a • tangentialCoord x + b • tangentialCoord y‖
          ≤ ‖a • tangentialCoord x‖ + ‖b • tangentialCoord y‖ := norm_add_le _ _
        _ = a * ‖tangentialCoord x‖ + b * ‖tangentialCoord y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ < r := hlt hx.1 hy.1
    rw [hQ_eq]; exact hQc.affine_image e_iso.toAffineEquiv.toAffineMap
  have hball : ball (C.fromCoord (@euclideanSplitJoin d 0 ((hlo + hhi) / 2)))
      (min (r / 2) ((hhi - hlo) / 4)) ⊆ Q := by
    intro x hx
    refine ⟨C.toCoord x, ?_, C.fromCoord_toCoord x⟩
    set ρ := min (r / 2) ((hhi - hlo) / 4)
    have hd_lt : ‖C.toCoord x - @euclideanSplitJoin d 0 ((hlo + hhi) / 2)‖ < ρ := by
      rw [← dist_eq_norm, ← (isometry_boundaryGraphChart_fromCoord C).dist_eq, C.fromCoord_toCoord]
      exact hx
    have htan : ‖tangentialCoord (C.toCoord x)‖ < ρ := by
      have heq : tangentialCoord (C.toCoord x) =
          tangentialCoord (C.toCoord x - @euclideanSplitJoin d 0 ((hlo + hhi) / 2)) := by
        ext i; simp [tangentialCoord_apply, i.isLt]
      rw [heq]; exact (norm_tangentialCoord_le _).trans_lt hd_lt
    have hvert : |verticalCoord (C.toCoord x) - (hlo + hhi) / 2| < ρ := by
      have heq : verticalCoord (C.toCoord x) - (hlo + hhi) / 2 =
          verticalCoord (C.toCoord x - @euclideanSplitJoin d 0 ((hlo + hhi) / 2)) := by
        simp [verticalCoord_apply_of_pos hd]
      rw [heq, verticalCoord_apply_of_pos hd]
      exact (PiLp.norm_apply_le _ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩).trans_lt hd_lt
    have h1 : ρ ≤ r / 2 := min_le_left _ _
    have h2 : ρ ≤ (hhi - hlo) / 4 := min_le_right _ _
    rw [abs_lt] at hvert
    exact ⟨by linarith, by linarith, by linarith⟩
  exact ⟨hQ_open, hQ_conv, hball⟩

private lemma setIntegral_sq_le_of_subset_anchor {d : ℕ}
    {Ω ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))} (M : AdmissibleMesh d Ω ΓD ΓN)
    {U A : Set (EuclideanSpace ℝ (Fin d))} (hU_meas : MeasurableSet U) (hA_meas : MeasurableSet A)
    (hAU : A ⊆ U) (hU_conv : Convex ℝ U) (hU_sub : U ⊆ Ω)
    (hA_pos : 0 < volume.real A) {cA : ℝ} (u : M.Cell → ℝ)
    (hanchor : ∫ x in A, (M.cellInterp u x) ^ 2 ≤ cA * M.discreteH1SeminormSq u (fun _ ↦ 0)) :
    let cW := (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) (Metric.diam U)) /
      (2 * volume.real U)) * (Metric.diam U * (Metric.diam U + 2 * Metric.diam Ω))
    ∫ x in U, (M.cellInterp u x) ^ 2 ≤
      (2 * cW + 4 * (volume.real U / volume.real A) * (cW + cA)) *
        M.discreteH1SeminormSq u (fun _ ↦ 0) := by
  intro cW
  have hU_fin : volume U < ⊤ := ((isBounded_domain_of_mesh M).subset hU_sub).measure_lt_top
  have hA_fin : volume A < ⊤ := (measure_mono hAU).trans_lt hU_fin
  have hU_pos : 0 < volume.real U := hA_pos.trans_le (measureReal_mono hAU hU_fin.ne)
  let f : EuclideanSpace ℝ (Fin d) → ℝ := M.cellInterp u
  let avgU : ℝ := (volume.real U)⁻¹ * ∫ y in U, f y
  let E : ℝ := M.discreteH1SeminormSq u (fun _ ↦ 0)
  have hW : ∫ x in U, (f x - avgU) ^ 2 ≤ cW * E :=
    M.setIntegral_sq_cellInterp_sub_avg_le_of_convex hU_meas hU_conv hU_sub hU_pos u (fun _ ↦ 0)
  have hf2_int : Integrable (fun x ↦ (f x) ^ 2) volume := by
    have hm := (M.memLp_cellInterp u 2 le_rfl).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    simpa only [Real.norm_eq_abs, sq_abs] using hm
  have hdiff2_int_U : IntegrableOn (fun x ↦ (f x - avgU) ^ 2) U volume := by
    have h1 : IntegrableOn (fun x ↦ 2 * (f x) ^ 2 + 2 * avgU ^ 2) U volume :=
      (hf2_int.integrableOn.const_mul 2).add (integrableOn_const hU_fin.ne)
    refine h1.mono'
      (((M.measurable_cellInterp u).sub measurable_const).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (f x + avgU)]
  have hdiff2_int_A : IntegrableOn (fun x ↦ (f x - avgU) ^ 2) A volume := hdiff2_int_U.mono_set hAU
  have havg_bound : volume.real A * avgU ^ 2 ≤
      2 * (∫ x in A, (f x - avgU) ^ 2) + 2 * (∫ x in A, (f x) ^ 2) := by
    have hsum_int : IntegrableOn (fun x ↦ 2 * (f x - avgU) ^ 2 + 2 * (f x) ^ 2) A volume :=
      (hdiff2_int_A.const_mul 2).add (hf2_int.integrableOn.const_mul 2)
    have hmono := setIntegral_mono_on (integrableOn_const (C := avgU ^ 2) hA_fin.ne)
      hsum_int hA_meas fun x _ ↦ by nlinarith [sq_nonneg (2 * f x - avgU)]
    rw [setIntegral_const, smul_eq_mul,
      integral_add (μ := volume.restrict A) (hdiff2_int_A.const_mul 2)
        (hf2_int.integrableOn.const_mul 2),
      integral_const_mul, integral_const_mul] at hmono
    exact hmono
  have hA_le_U : ∫ x in A, (f x - avgU) ^ 2 ≤ ∫ x in U, (f x - avgU) ^ 2 :=
    setIntegral_mono_set hdiff2_int_U (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hAU.eventuallySubset
  have havg_sq : avgU ^ 2 ≤ (2 / volume.real A) * (cW * E + cA * E) := by
    rw [← le_div_iff₀' hA_pos] at havg_bound
    calc avgU ^ 2
        ≤ (2 * (∫ x in A, (f x - avgU) ^ 2) + 2 * (∫ x in A, (f x) ^ 2)) / volume.real A :=
          havg_bound
      _ ≤ (2 * (cW * E) + 2 * (cA * E)) / volume.real A :=
          div_le_div_of_nonneg_right (by linarith [hA_le_U, hW, hanchor]) hA_pos.le
      _ = (2 / volume.real A) * (cW * E + cA * E) := by ring
  have hU_bound : ∫ x in U, (f x) ^ 2 ≤
      2 * (∫ x in U, (f x - avgU) ^ 2) + 2 * volume.real U * avgU ^ 2 := by
    have hsum_int : IntegrableOn (fun x ↦ 2 * (f x - avgU) ^ 2 + 2 * avgU ^ 2) U volume :=
      (hdiff2_int_U.const_mul 2).add (integrableOn_const (C := 2 * avgU ^ 2) hU_fin.ne)
    have hmono := setIntegral_mono_on hf2_int.integrableOn hsum_int hU_meas
      fun x _ ↦ by nlinarith [sq_nonneg (f x - 2 * avgU)]
    rw [integral_add (μ := volume.restrict U) (hdiff2_int_U.const_mul 2)
        (integrableOn_const hU_fin.ne),
      integral_const_mul, setIntegral_const, smul_eq_mul] at hmono
    linarith
  have hmul := mul_le_mul_of_nonneg_left havg_sq (by positivity : 0 ≤ 2 * volume.real U)
  have h1 : 2 * volume.real U * ((2 / volume.real A) * (cW * E + cA * E)) =
      4 * (volume.real U / volume.real A) * (cW + cA) * E := by ring
  linarith [hU_bound, hW, hmul, h1]

private lemma exists_boundary_ray_anchor {d : ℕ} {Ω ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain Ω) (hΓD_closed : IsClosed ΓD) (hΓD_sub : ΓD ⊆ frontier Ω)
    (hΓD_pos : 0 < μHE[d - 1] ΓD) :
    ∃ (S : Set (EuclideanSpace ℝ (Fin d))) (e : EuclideanSpace ℝ (Fin d)) (R : ℝ)
      (z₀ : EuclideanSpace ℝ (Fin d)) (ρ : ℝ),
      MeasurableSet S ∧ S ⊆ Ω ∧ 0 < volume.real S ∧
      ‖e‖ = 1 ∧ 0 < R ∧
      (∀ x ∈ S, ∃ t ∈ Ioc (0 : ℝ) R, (∀ s ∈ Ico (0 : ℝ) t, x + s • e ∈ Ω) ∧ x + t • e ∈ ΓD) ∧
      0 < ρ ∧ ball z₀ ρ ⊆ Ω ∧
      ∃ (V : Set (EuclideanSpace ℝ (Fin d))),
        MeasurableSet V ∧ Convex ℝ V ∧ V ⊆ Ω ∧ S ⊆ V ∧ ball z₀ ρ ⊆ V := by
  classical
  rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨hΩ_bdd, r₀, M_lip, hL⟩
  rcases hasLipschitzBoundary_iff.mp hL with ⟨hd, hr₀, hM_lip, _, hcharts⟩
  have hΓD_cpt : IsCompact ΓD :=
    isCompact_of_isClosed_isBounded hΓD_closed
      (hΩ_bdd.closure.subset (hΓD_sub.trans frontier_subset_closure))
  choose C hC_cent hC_zero hC_lip hC_match using fun z : ΓD ↦ hcharts z.1 (hΓD_sub z.2)
  obtain ⟨tfin, htfin⟩ := hΓD_cpt.elim_finite_subcover
    (fun z : ΓD ↦ ball z.1 (r₀ / 4)) (fun _ ↦ isOpen_ball)
    (fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (by positivity)⟩)
  have hex_pos : ∃ z ∈ tfin, 0 < μHE[d - 1] (ΓD ∩ ball z.1 (r₀ / 4)) := by
    by_contra hall; push Not at hall
    have hzero : ∀ z ∈ tfin, μHE[d - 1] (ΓD ∩ ball z.1 (r₀ / 4)) = 0 :=
      fun z hz ↦ le_antisymm (hall z hz) zero_le
    have hcov : ΓD ⊆ ⋃ z ∈ tfin, ΓD ∩ ball z.1 (r₀ / 4) := fun w hw ↦ by
      obtain ⟨z, hzt, hwb⟩ := mem_iUnion₂.1 (htfin hw)
      exact mem_iUnion₂.2 ⟨z, hzt, hw, hwb⟩
    exact hΓD_pos.ne'
      (measure_mono_null hcov ((measure_biUnion_null_iff tfin.countable_toSet).2 hzero))
  obtain ⟨z, _, hz_pos⟩ := hex_pos
  set Cz := C z
  have hCz_cent : Cz.center = z.1 := hC_cent z
  let Γ₀ : Set (EuclideanSpace ℝ (Fin d)) := ΓD ∩ ball z.1 (r₀ / 4)
  let Φ : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d) :=
    fun y' ↦ Cz.fromCoord (@euclideanSplitJoin d y' (Cz.profile y'))
  let A' : Set (EuclideanSpace ℝ (Fin (d - 1))) := {y' | ‖y'‖ < r₀ / 4 ∧ Φ y' ∈ ΓD}
  have hΦ_lip : LipschitzWith (1 + M_lip.toNNReal) Φ := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [dist_eq_norm, dist_eq_norm]; dsimp only [Φ]
    rw [BoundaryGraphChart.fromCoord_apply, BoundaryGraphChart.fromCoord_apply,
      add_sub_add_left_eq_sub, ← map_sub, Cz.rotation.symm.norm_map]
    have hsplit : @euclideanSplitJoin d a (Cz.profile a) - @euclideanSplitJoin d b (Cz.profile b) =
        @euclideanSplitJoin d (a - b) (Cz.profile a - Cz.profile b) := by
      ext i; simp only [PiLp.sub_apply, euclideanSplitJoin_apply]; split_ifs <;> simp
    rw [hsplit]
    have hsq := norm_sq_euclideanSplitJoin hd (a - b) (Cz.profile a - Cz.profile b)
    have hp_sq : (Cz.profile a - Cz.profile b) ^ 2 ≤ (M_lip * ‖a - b‖) ^ 2 := by
      rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hC_lip z a b)
    have hle : ‖@euclideanSplitJoin d (a - b) (Cz.profile a - Cz.profile b)‖ ≤
        (1 + M_lip) * ‖a - b‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]; nlinarith [norm_nonneg (a - b)]
    simpa [NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal _ hM_lip.le] using hle
  have hA'_meas : MeasurableSet A' :=
    (isOpen_lt continuous_norm continuous_const).measurableSet.inter
      (hΓD_closed.preimage hΦ_lip.continuous).measurableSet
  have hΓ₀_sub : Γ₀ ⊆ Φ '' A' := by
    intro w ⟨hwΓ, hwb⟩
    have hwb_r₀ : w ∈ ball Cz.center r₀ := by
      rw [hCz_cent]; exact ball_subset_ball (by linarith) hwb
    have hfr : w ∈ {w | w ∈ ball Cz.center r₀ ∧
        verticalCoord (Cz.toCoord w) = Cz.profile (tangentialCoord (Cz.toCoord w))} := by
      rw [← Cz.inter_ball_frontier_eq (hC_match z) hr₀ hM_lip.le]
      exact ⟨hwb_r₀, hΓD_sub hwΓ⟩
    set y := Cz.toCoord w
    have hy_norm : ‖y‖ < r₀ / 4 := by
      change ‖Cz.toCoord w‖ < r₀ / 4
      rw [BoundaryGraphChart.toCoord_apply, Cz.rotation.norm_map, ← dist_eq_norm, hCz_cent]
      exact hwb
    have hΦ_eq : Φ (tangentialCoord y) = w := by
      dsimp only [Φ]
      rw [← hfr.2, euclideanSplitJoin_tangentialCoord_verticalCoord y, Cz.fromCoord_toCoord]
    exact ⟨tangentialCoord y, ⟨(norm_tangentialCoord_le y).trans_lt hy_norm, hΦ_eq.symm ▸ hwΓ⟩,
      hΦ_eq⟩
  have hA'_vol_pos : 0 < volume A' := by
    by_contra h0; push Not at h0
    have hH0 : μH[(d - 1 : ℕ)] A' = 0 := by
      rw [← Measure.euclideanHausdorffMeasure_eq_zero_iff,
        EuclideanSpace.euclideanHausdorffMeasure_eq_volume (d - 1)]
      exact le_antisymm h0 zero_le
    have hIm0 : μH[(d - 1 : ℕ)] (Φ '' A') = 0 :=
      le_antisymm ((hΦ_lip.hausdorffMeasure_image_le (Nat.cast_nonneg (d - 1)) A').trans
        (by rw [hH0, mul_zero])) zero_le
    exact hz_pos.ne'
      (measure_mono_null hΓ₀_sub (Measure.euclideanHausdorffMeasure_eq_zero_iff.2 hIm0))
  let hlo : ℝ := M_lip * (r₀ / 4)
  let hhi : ℝ := (M_lip + 1) * r₀
  have hhlo_lt_hhi : hlo < hhi := by dsimp [hlo, hhi]; nlinarith
  have hprof_le : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), ‖y'‖ < r₀ / 4 →
      |Cz.profile y'| ≤ hlo := fun y' hy' ↦ by
    have h1 := hC_lip z y' 0
    rw [hC_zero z, sub_zero, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hy'.le hM_lip.le)
  let V : Set (EuclideanSpace ℝ (Fin d)) := Cz.fromCoord ''
    {y | ‖tangentialCoord y‖ < r₀ / 4 ∧ hlo < verticalCoord y ∧ verticalCoord y < hhi}
  let S_coord : Set (EuclideanSpace ℝ (Fin d)) :=
    {y | tangentialCoord y ∈ A' ∧ hlo < verticalCoord y ∧ verticalCoord y < hhi}
  let S : Set (EuclideanSpace ℝ (Fin d)) := Cz.fromCoord '' S_coord
  have hS_sub_V : S ⊆ V := image_mono fun y ⟨hyA, hy1, hy2⟩ ↦ ⟨hyA.1, hy1, hy2⟩
  have hV_sub_Ω : V ⊆ Ω := by
    rintro _ ⟨y, ⟨hy', hy1, hy2⟩, rfl⟩
    have hy_cyl : y ∈ boundaryCylinder d r₀ M_lip := by
      rw [mem_boundaryCylinder]
      refine ⟨hy'.trans (by linarith), abs_lt.2 ⟨?_, ?_⟩⟩
      · dsimp [hlo] at hy1; nlinarith
      · dsimp [hhi] at hy2; nlinarith
    have hmem : y ∈ Cz.toCoord '' Ω ∩ boundaryCylinder d r₀ M_lip := by
      rw [(BoundaryGraphChart.matchesCylinder_iff.1 (hC_match z)).1]
      exact ⟨hy_cyl, ((abs_le.1 (hprof_le _ hy')).2).trans_lt hy1⟩
    exact Cz.mem_image_toCoord.1 hmem.1
  have hS_sub_Ω : S ⊆ Ω := hS_sub_V.trans hV_sub_Ω
  obtain ⟨hV_open, hV_conv, hball_sub_V⟩ :=
    chartCylinder_open_convex_ball hd Cz (hlo := hlo) (hhi := hhi) (by positivity : 0 < r₀ / 4)
  let e_vert : EuclideanSpace ℝ (Fin d) := @euclideanSplitJoin d 0 1
  have he_vert_norm : ‖e_vert‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_euclideanSplitJoin hd]; simp
  let e : EuclideanSpace ℝ (Fin d) := Cz.rotation.symm (-e_vert)
  have he_norm : ‖e‖ = 1 := by rw [Cz.rotation.symm.norm_map, norm_neg, he_vert_norm]
  let R : ℝ := hhi + hlo
  have hR_pos : 0 < R := by dsimp [R, hlo, hhi]; positivity
  have hray : ∀ x ∈ S, ∃ t ∈ Ioc (0 : ℝ) R,
      (∀ s ∈ Ico (0 : ℝ) t, x + s • e ∈ Ω) ∧ x + t • e ∈ ΓD := by
    rintro _ ⟨y, ⟨hyA, hy1, hy2⟩, rfl⟩
    let t : ℝ := verticalCoord y - Cz.profile (tangentialCoord y)
    have hp_abs := hprof_le (tangentialCoord y) hyA.1
    have ht_pos : 0 < t := by linarith [(abs_le.1 hp_abs).2]
    have ht_le : t ≤ R := by dsimp [t, R]; linarith [(abs_le.1 hp_abs).1]
    have hcoord_shift (s : ℝ) : Cz.fromCoord y + s • e =
        Cz.fromCoord (@euclideanSplitJoin d (tangentialCoord y) (verticalCoord y - s)) := by
      simp only [BoundaryGraphChart.fromCoord_apply, e, ← map_smul, ← map_add, add_assoc]
      congr 2
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
        euclideanSplitJoin_apply, e_vert, PiLp.zero_apply]
      split_ifs with hi
      · simp [tangentialCoord_apply]
      · have hik : i = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
          ext; change i.1 = d - 1; have := i.isLt; omega
        rw [hik, verticalCoord_apply_of_pos hd]; ring
    refine ⟨t, ⟨ht_pos, ht_le⟩, fun s ⟨hs0, hst⟩ ↦ ?_, ?_⟩
    · rw [hcoord_shift s]
      set ys := @euclideanSplitJoin d (tangentialCoord y) (verticalCoord y - s)
      have hys_cyl : ys ∈ boundaryCylinder d r₀ M_lip := by
        rw [mem_boundaryCylinder, tangentialCoord_euclideanSplitJoin,
          verticalCoord_euclideanSplitJoin hd]
        refine ⟨hyA.1.trans (by linarith), abs_lt.2 ⟨?_, ?_⟩⟩
        · dsimp [t, hlo] at hst hp_abs ⊢; linarith [(abs_le.1 hp_abs).1]
        · dsimp [hhi] at hy2 ⊢; nlinarith
      have hmem : ys ∈ Cz.toCoord '' Ω ∩ boundaryCylinder d r₀ M_lip := by
        rw [(BoundaryGraphChart.matchesCylinder_iff.1 (hC_match z)).1]
        exact ⟨hys_cyl, by
          rw [tangentialCoord_euclideanSplitJoin, verticalCoord_euclideanSplitJoin hd]
          dsimp [t] at hst; linarith⟩
      exact Cz.mem_image_toCoord.1 hmem.1
    · rw [hcoord_shift t,
        show verticalCoord y - t = Cz.profile (tangentialCoord y) by dsimp [t]; ring]
      exact hyA.2
  let e_iso : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d) :=
    Cz.rotation.symm.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ _ Cz.center)
  have he_iso_eq : ∀ y, e_iso y = Cz.fromCoord y := fun y ↦ by
    simp [e_iso, BoundaryGraphChart.fromCoord_apply, vadd_eq_add]
  have hSc_meas : MeasurableSet S_coord :=
    (hA'_meas.preimage (continuous_tangentialCoord d).measurable).inter
      ((isOpen_lt continuous_const (continuous_verticalCoord d)).measurableSet.inter
        (isOpen_lt (continuous_verticalCoord d) continuous_const).measurableSet)
  have hS_meas : MeasurableSet S := by
    rw [show S = e_iso '' S_coord by ext x; simp [S, he_iso_eq]]
    exact e_iso.toHomeomorph.toMeasurableEquiv.measurableSet_image.2 hSc_meas
  have hS_vol_pos : 0 < volume.real S := by
    refine ENNReal.toReal_pos ?_ (hΩ_bdd.subset hS_sub_Ω).measure_lt_top.ne
    rw [show volume S = volume S_coord from volume_boundaryGraphChart_fromCoord_image Cz hSc_meas,
      TauCeti.volume_eq_lintegral_volume_hyperplaneSection e_vert he_vert_norm
        hSc_meas.nullMeasurableSet]
    have hvert_orth : ∀ w : (ℝ ∙ e_vert)ᗮ, verticalCoord (w : EuclideanSpace ℝ (Fin d)) = 0 :=
      fun w ↦ by
        have h := Submodule.mem_orthogonal_singleton_iff_inner_left.1 w.2
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h
        have hsum : ∑ i : Fin d, e_vert i * (w : EuclideanSpace ℝ (Fin d)) i =
            verticalCoord (w : EuclideanSpace ℝ (Fin d)) := by
          rw [Finset.sum_eq_single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩]
          · simp [e_vert, verticalCoord_apply_of_pos hd]
          · intro i _ hi
            have hlt : i.1 < d - 1 := by
              have := i.isLt; have : i.1 ≠ d - 1 := fun he ↦ hi (Fin.ext he); omega
            simp [e_vert, hlt]
          · intro h; exact absurd (Finset.mem_univ _) h
        simpa [star_trivial, hsum] using h
    let A_orth : Set (ℝ ∙ e_vert)ᗮ := {w | tangentialCoord (w : EuclideanSpace ℝ (Fin d)) ∈ A'}
    have hA_orth_pos : 0 < volume A_orth := by
      let ι_orth : EuclideanSpace ℝ (Fin (d - 1)) ≃ₗᵢ[ℝ] (ℝ ∙ e_vert)ᗮ :=
        { toFun := fun y' ↦ ⟨@euclideanSplitJoin d y' 0, by
            rw [Submodule.mem_orthogonal_singleton_iff_inner_left,
              EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            simp only [star_trivial, e_vert, euclideanSplitJoin_apply]
            split_ifs <;> simp⟩
          invFun := fun w ↦ tangentialCoord (w : EuclideanSpace ℝ (Fin d))
          left_inv := fun y' ↦ tangentialCoord_euclideanSplitJoin y' 0
          right_inv := fun w ↦ Subtype.ext <| by
            change @euclideanSplitJoin d (tangentialCoord (w : EuclideanSpace ℝ (Fin d))) 0 = w
            rw [← hvert_orth w, euclideanSplitJoin_tangentialCoord_verticalCoord]
          map_add' := fun a b ↦ Subtype.ext <| by
            ext i; simp only [Submodule.coe_add, PiLp.add_apply, euclideanSplitJoin_apply]
            split_ifs <;> simp
          map_smul' := fun r a ↦ Subtype.ext <| by
            ext i; simp only [Submodule.coe_smul_of_tower, PiLp.smul_apply, smul_eq_mul,
              euclideanSplitJoin_apply, RingHom.id_apply]
            split_ifs <;> simp
          norm_map' := fun y' ↦ by
            change ‖@euclideanSplitJoin d y' 0‖ = ‖y'‖
            rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_euclideanSplitJoin hd]; ring }
      have him : ι_orth '' A' = A_orth := by
        ext w; constructor
        · rintro ⟨y', hy', rfl⟩; simpa [A_orth, ι_orth] using hy'
        · intro hw; exact ⟨tangentialCoord (w : EuclideanSpace ℝ (Fin d)), hw, ι_orth.right_inv w⟩
      have hmp := ι_orth.measurePreserving
      have hA_im : MeasurableSet A_orth :=
        him ▸ ι_orth.toHomeomorph.toMeasurableEquiv.measurableSet_image.2 hA'_meas
      rw [← hmp.map_eq, Measure.map_apply hmp.measurable hA_im, ← him,
        preimage_image_eq _ ι_orth.injective]
      exact hA'_vol_pos
    have hsec : ∀ t ∈ Ioo hlo hhi,
        volume {w : (ℝ ∙ e_vert)ᗮ | (w : EuclideanSpace ℝ (Fin d)) + t • e_vert ∈ S_coord} =
          volume A_orth := fun t ht ↦ by
      congr 1; ext w
      have ht_tan : tangentialCoord (t • e_vert) = 0 := by
        ext i; simp [tangentialCoord_apply, e_vert, i.isLt]
      have ht_vert : verticalCoord (t • e_vert) = t := by
        simp [verticalCoord_apply_of_pos hd, e_vert]
      simp [S_coord, A_orth, ht_tan, ht_vert, hvert_orth w, ht.1, ht.2]
    have hpos_int : (0 : ℝ≥0∞) < ∫⁻ t : ℝ,
        volume {w : (ℝ ∙ e_vert)ᗮ | (w : EuclideanSpace ℝ (Fin d)) + t • e_vert ∈ S_coord} := by
      calc (0 : ℝ≥0∞)
          < ENNReal.ofReal (hhi - hlo) * volume A_orth :=
            ENNReal.mul_pos (ENNReal.ofReal_pos.2 (sub_pos.2 hhlo_lt_hhi)).ne' hA_orth_pos.ne'
        _ = ∫⁻ _ in Ioo hlo hhi, volume A_orth := by
            rw [setLIntegral_const, Real.volume_Ioo, mul_comm]
        _ = ∫⁻ t : ℝ in Ioo hlo hhi,
              volume {w : (ℝ ∙ e_vert)ᗮ | (w : EuclideanSpace ℝ (Fin d)) + t • e_vert ∈ S_coord} :=
            setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ (hsec t ht).symm
        _ ≤ ∫⁻ t : ℝ,
              volume {w : (ℝ ∙ e_vert)ᗮ | (w : EuclideanSpace ℝ (Fin d)) + t • e_vert ∈ S_coord} :=
            setLIntegral_le_lintegral _ _
    exact hpos_int.ne'
  exact ⟨S, e, R, Cz.fromCoord (@euclideanSplitJoin d 0 ((hlo + hhi) / 2)),
    min ((r₀ / 4) / 2) ((hhi - hlo) / 4), hS_meas, hS_sub_Ω, hS_vol_pos, he_norm, hR_pos, hray,
    lt_min (by positivity) (by linarith), hball_sub_V.trans hV_sub_Ω,
    V, hV_open.measurableSet, hV_conv, hV_sub_Ω, hS_sub_V, hball_sub_V⟩

private lemma boundary_patch_shift_bound {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {r₀ M_lip : ℝ} (hd : 0 < d) (hr₀ : 0 < r₀) (hM_lip : 0 < M_lip) (hΩ_open : IsOpen Ω)
    {C : BoundaryGraphChart d} {p : EuclideanSpace ℝ (Fin d)} (hcent : C.center = p)
    (hzero : C.profile 0 = 0)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin (d - 1)), |C.profile a - C.profile b| ≤ M_lip * ‖a - b‖)
    (hmatch : C.MatchesCylinder r₀ M_lip Ω) :
    ∃ (Q : Set (EuclideanSpace ℝ (Fin d))) (q₀ : EuclideanSpace ℝ (Fin d)) (ρ₀ c_sh : ℝ),
      IsOpen Q ∧ Convex ℝ Q ∧ Q ⊆ Ω ∧ 0 < ρ₀ ∧ ball q₀ ρ₀ ⊆ Q ∧ 0 ≤ c_sh ∧
      ∀ {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))} (M : AdmissibleMesh d Ω ΓD ΓN) (u : M.Cell → ℝ),
        ∫ x in ball p (r₀ / 8) ∩ Ω, (M.cellInterp u x) ^ 2 ≤
          c_sh * M.discreteH1SeminormSq u (fun _ ↦ 0) + 2 * ∫ x in Q, (M.cellInterp u x) ^ 2 := by
  let r₁ : ℝ := r₀ / 8
  let hlo : ℝ := M_lip * r₁
  let s₀ : ℝ := (M_lip / 4 + 1 / 2) * r₀
  let hhi : ℝ := (M_lip / 4 + 1) * r₀
  have hhlo_lt_hhi : hlo < hhi := by dsimp [hlo, hhi, r₁]; nlinarith
  let e_vert : EuclideanSpace ℝ (Fin d) := @euclideanSplitJoin d 0 1
  have he_vert_norm : ‖e_vert‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_euclideanSplitJoin hd]; simp
  let ξ : EuclideanSpace ℝ (Fin d) := s₀ • C.rotation.symm e_vert
  have hξ_norm : ‖ξ‖ = s₀ := by
    rw [norm_smul, C.rotation.symm.norm_map, he_vert_norm, mul_one,
      Real.norm_of_nonneg (by dsimp [s₀]; positivity)]
  let Q : Set (EuclideanSpace ℝ (Fin d)) := C.fromCoord ''
    {y | ‖tangentialCoord y‖ < r₁ ∧ hlo < verticalCoord y ∧ verticalCoord y < hhi}
  have hprof_le : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), ‖y'‖ < r₁ →
      |C.profile y'| ≤ hlo := fun y' hy' ↦ by
    have h1 := hlip y' 0
    rw [hzero, sub_zero, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hy'.le hM_lip.le)
  obtain ⟨hQ_open, hQ_conv, hball_Q⟩ :=
    chartCylinder_open_convex_ball hd C (hlo := hlo) (hhi := hhi) (by positivity : 0 < r₁)
  have hQ_sub_Ω : Q ⊆ Ω := by
    rintro _ ⟨y, ⟨hy', hy1, hy2⟩, rfl⟩
    have hy_cyl : y ∈ boundaryCylinder d r₀ M_lip := by
      rw [mem_boundaryCylinder]
      refine ⟨hy'.trans (by dsimp [r₁]; linarith), abs_lt.2 ⟨?_, ?_⟩⟩
      · dsimp [hlo, r₁] at hy1; nlinarith
      · dsimp [hhi] at hy2; nlinarith
    have hmem : y ∈ C.toCoord '' Ω ∩ boundaryCylinder d r₀ M_lip := by
      rw [(BoundaryGraphChart.matchesCylinder_iff.1 hmatch).1]
      exact ⟨hy_cyl, ((abs_le.1 (hprof_le _ hy')).2).trans_lt hy1⟩
    exact C.mem_image_toCoord.1 hmem.1
  let c_sh : ℝ := 2 * (s₀ * (s₀ + 2 * Metric.diam Ω))
  have hc_sh_nn : 0 ≤ c_sh := by
    have : 0 ≤ Metric.diam Ω := Metric.diam_nonneg
    dsimp [c_sh, s₀]; positivity
  refine ⟨Q, C.fromCoord (@euclideanSplitJoin d 0 ((hlo + hhi) / 2)),
    min (r₁ / 2) ((hhi - hlo) / 4), c_sh, hQ_open, hQ_conv, hQ_sub_Ω,
    lt_min (by dsimp [r₁]; positivity) (by linarith), hball_Q, hc_sh_nn, ?_⟩
  intro ΓD ΓN M u
  let K : Set (EuclideanSpace ℝ (Fin d)) := ball p r₁ ∩ Ω
  have hK_meas : MeasurableSet K := isOpen_ball.measurableSet.inter hΩ_open.measurableSet
  have hshift_coord : ∀ (x : EuclideanSpace ℝ (Fin d)) (s : ℝ),
      x + s • ξ = C.fromCoord (@euclideanSplitJoin d
        (tangentialCoord (C.toCoord x)) (verticalCoord (C.toCoord x) + s * s₀)) := fun x s ↦ by
    conv_lhs => rw [← C.fromCoord_toCoord x]
    simp only [BoundaryGraphChart.fromCoord_apply, ξ, smul_smul, ← map_smul, ← map_add, add_assoc]
    congr 2
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclideanSplitJoin_apply,
      e_vert, PiLp.zero_apply]
    split_ifs with hi
    · simp [tangentialCoord_apply]
    · have hik : i = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
        ext; change i.1 = d - 1; have := i.isLt; omega
      rw [hik, verticalCoord_apply_of_pos hd]; ring
  have hK_coord : ∀ x ∈ K, ‖tangentialCoord (C.toCoord x)‖ < r₁ ∧
      |verticalCoord (C.toCoord x)| < r₁ ∧
      C.profile (tangentialCoord (C.toCoord x)) < verticalCoord (C.toCoord x) := by
    intro x ⟨hxb, hxΩ⟩
    set y := C.toCoord x
    have hy_norm : ‖y‖ < r₁ := by
      change ‖C.toCoord x‖ < r₁
      rw [BoundaryGraphChart.toCoord_apply, C.rotation.norm_map, ← dist_eq_norm, hcent]; exact hxb
    have hy'_lt : ‖tangentialCoord y‖ < r₁ := (norm_tangentialCoord_le y).trans_lt hy_norm
    have hyv_lt : |verticalCoord y| < r₁ := by
      rw [verticalCoord_apply_of_pos hd]
      exact (PiLp.norm_apply_le y ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩).trans_lt hy_norm
    have hy_cyl : y ∈ boundaryCylinder d r₀ M_lip := by
      rw [mem_boundaryCylinder]
      refine ⟨hy'_lt.trans (by dsimp [r₁]; linarith), hyv_lt.trans (by dsimp [r₁]; nlinarith)⟩
    have hmem : y ∈ C.toCoord '' Ω ∩ boundaryCylinder d r₀ M_lip := ⟨⟨x, hxΩ, rfl⟩, hy_cyl⟩
    exact ⟨hy'_lt, hyv_lt, ((BoundaryGraphChart.matchesCylinder_iff.1 hmatch).1 ▸ hmem).2⟩
  have hseg : ∀ x ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, x + s • ξ ∈ Ω := by
    intro x hxK s ⟨hs0, hs1⟩
    obtain ⟨hy'_lt, hyv_lt, hy_gt⟩ := hK_coord x hxK
    rw [hshift_coord x s]
    set ys := @euclideanSplitJoin d (tangentialCoord (C.toCoord x))
      (verticalCoord (C.toCoord x) + s * s₀)
    have hs_nn : 0 ≤ s * s₀ := mul_nonneg hs0 (by dsimp [s₀]; positivity)
    have hs_le : s * s₀ ≤ s₀ := mul_le_of_le_one_left (by dsimp [s₀]; positivity) hs1
    have hys_cyl : ys ∈ boundaryCylinder d r₀ M_lip := by
      rw [mem_boundaryCylinder, tangentialCoord_euclideanSplitJoin,
        verticalCoord_euclideanSplitJoin hd]
      rw [abs_lt] at hyv_lt
      refine ⟨hy'_lt.trans (by dsimp [r₁]; linarith), abs_lt.2 ⟨?_, ?_⟩⟩
      · dsimp [r₁] at hyv_lt; nlinarith
      · dsimp [r₁, s₀] at hyv_lt hs_le ⊢; nlinarith
    have hmem : ys ∈ C.toCoord '' Ω ∩ boundaryCylinder d r₀ M_lip := by
      rw [(BoundaryGraphChart.matchesCylinder_iff.1 hmatch).1]
      exact ⟨hys_cyl, by
        rw [tangentialCoord_euclideanSplitJoin, verticalCoord_euclideanSplitJoin hd]; linarith⟩
    exact C.mem_image_toCoord.1 hmem.1
  have hshift_in_Q : (fun x ↦ x + ξ) '' K ⊆ Q := by
    rintro _ ⟨x, hxK, rfl⟩
    obtain ⟨hy'_lt, hyv_lt, hy_gt⟩ := hK_coord x hxK
    have hp := hprof_le (tangentialCoord (C.toCoord x)) hy'_lt
    dsimp only
    rw [show x + ξ = x + (1 : ℝ) • ξ by simp, hshift_coord x 1, one_mul]
    refine ⟨_, ?_, rfl⟩
    rw [abs_lt] at hyv_lt; rw [abs_le] at hp
    simp only [mem_ofPred_eq, tangentialCoord_euclideanSplitJoin,
      verticalCoord_euclideanSplitJoin hd]
    exact ⟨hy'_lt, by dsimp [hlo, r₁, s₀] at hp ⊢; linarith,
      by dsimp [hhi, r₁, s₀] at hyv_lt ⊢; nlinarith⟩
  let f : EuclideanSpace ℝ (Fin d) → ℝ := M.cellInterp u
  have hf2_int : Integrable (fun x ↦ (f x) ^ 2) volume := by
    have hm := (M.memLp_cellInterp u 2 le_rfl).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    simpa only [Real.norm_eq_abs, sq_abs] using hm
  have hf2_shift_int : Integrable (fun x ↦ (f (x + ξ)) ^ 2) volume := hf2_int.comp_add_right ξ
  have hdiff_int : IntegrableOn (fun x ↦ |f (x + ξ) - f x| ^ 2) K volume := by
    have h1 : IntegrableOn (fun x ↦ 2 * (f (x + ξ)) ^ 2 + 2 * (f x) ^ 2) K volume :=
      (hf2_shift_int.integrableOn.const_mul 2).add (hf2_int.integrableOn.const_mul 2)
    refine h1.mono'
      ((continuous_abs.measurable.comp (((M.measurable_cellInterp u).comp
        (measurable_id.add_const ξ)).sub
          (M.measurable_cellInterp u))).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_abs]
    nlinarith [sq_nonneg (f (x + ξ) + f x)]
  have hK_le : ∫ x in K, (f x) ^ 2 ≤
      2 * (∫ x in K, |f (x + ξ) - f x| ^ 2) + 2 * (∫ x in K, (f (x + ξ)) ^ 2) := by
    have hsum_int :
        IntegrableOn (fun x ↦ 2 * |f (x + ξ) - f x| ^ 2 + 2 * (f (x + ξ)) ^ 2) K volume :=
      (hdiff_int.const_mul 2).add (hf2_shift_int.integrableOn.const_mul 2)
    have hmono := setIntegral_mono_on hf2_int.integrableOn hsum_int hK_meas fun x _ ↦ by
      rw [sq_abs]; nlinarith [sq_nonneg (f x - 2 * f (x + ξ))]
    rw [integral_add (μ := volume.restrict K) (hdiff_int.const_mul 2)
      (hf2_shift_int.integrableOn.const_mul 2), integral_const_mul, integral_const_mul] at hmono
    exact hmono
  have htr_unif : ∫ x in K, |f (x + ξ) - f x| ^ 2 ≤
      (s₀ * (s₀ + 2 * Metric.diam Ω)) * M.discreteH1SeminormSq u (fun _ ↦ 0) := by
    refine (M.setIntegral_sq_cellInterp_add_sub_le hK_meas hseg u (fun _ ↦ 0)).trans
      (mul_le_mul_of_nonneg_right ?_ (M.discreteH1SeminormSq_nonneg u (fun _ ↦ 0)))
    rw [hξ_norm]
    exact mul_le_mul_of_nonneg_left (by linarith [meshSize_le_diam_of_mesh M])
      (by dsimp [s₀]; positivity)
  have hshift_eq : ∫ x in K, (f (x + ξ)) ^ 2 = ∫ w in (fun x ↦ x + ξ) '' K, (f w) ^ 2 := by
    have hKim : MeasurableSet ((fun x ↦ x + ξ) '' K) :=
      (MeasurableEquiv.addRight ξ).measurableSet_image.2 hK_meas
    rw [← integral_indicator hK_meas, ← integral_indicator hKim,
      ← integral_add_right_eq_self (fun w ↦ ((fun x ↦ x + ξ) '' K).indicator (fun z ↦ (f z) ^ 2) w)
        ξ]
    congr 1; ext x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, indicator_of_mem (mem_image_of_mem _ hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem]
      rintro ⟨y, hy, hxy⟩; exact hx (add_right_cancel hxy ▸ hy)
  have hshift_le_Q : ∫ x in K, (f (x + ξ)) ^ 2 ≤ ∫ x in Q, (f x) ^ 2 := by
    rw [hshift_eq]
    exact setIntegral_mono_set hf2_int.integrableOn (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hshift_in_Q.eventuallySubset
  dsimp only [c_sh]
  linarith [hK_le, htr_unif, hshift_le_Q]

/-! ### 2. Mesh-Uniform Mixed-Dirichlet Discrete Poincaré Theorem (`[EGH00, Lemma 9.1 / 10.2]`) -/

/-- **Mesh-uniform mixed-Dirichlet discrete Poincaré inequality (`[EGH00, Lemma 9.1 / 10.2]`)**:
on any connected bounded Lipschitz domain `Ω ⊆ ℝ^d` (`d > 0`) and closed Dirichlet boundary
`ΓD ⊆ frontier Ω` with `0 < μHE[d - 1] ΓD`, there exists a constant `C > 0` depending only on
`(Ω, ΓD, d)` — independent of the Neumann boundary `ΓN`, the mesh `M`, `M.meshSize`, and
`M.regularity` — such that
$\int_\Omega (u_{\mathcal{T}}(x))^2\,dx \le C \, |u|_{1, \mathcal{T}}^2$
for every admissible TPFA mesh `M : AdmissibleMesh d Ω ΓD ΓN` and every cell field
`u : M.Cell → ℝ`. -/
theorem exists_uniform_discretePoincare_of_isBoundedLipschitzDomain.{u, v} {d : ℕ}
    {Ω ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain Ω) (hconn : IsConnected Ω)
    (hΓD_closed : IsClosed ΓD) (hΓD_sub : ΓD ⊆ frontier Ω)
    (hΓD_pos : 0 < μHE[d - 1] ΓD) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ΓN : Set (EuclideanSpace ℝ (Fin d)))
        (M : AdmissibleMesh.{u, v} d Ω ΓD ΓN) (u : M.Cell → ℝ),
        ∫ x in Ω, (M.cellInterp u x) ^ 2 ≤ C * M.discreteH1SeminormSq u (fun _ ↦ 0) := by
  classical
  rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨hΩ_bdd, r₀, M_lip, hL⟩
  rcases hasLipschitzBoundary_iff.mp hL with ⟨hd, hr₀, hM_lip, hΩ_open, hcharts⟩
  obtain ⟨S, e, R, z₀, ρ, hS_meas, _, hS_pos, he_norm, hR_pos, hray, hρ_pos, hball0_sub,
    V, hV_meas, hV_conv, hV_sub, hSV, hball0_V⟩ :=
    exists_boundary_ray_anchor hΩ hΓD_closed hΓD_sub hΓD_pos
  let cV : ℝ :=
    let cW := (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) (Metric.diam V)) /
      (2 * volume.real V)) * (Metric.diam V * (Metric.diam V + 2 * Metric.diam Ω))
    2 * cW + 4 * (volume.real V / volume.real S) * (cW + Metric.diam Ω * R)
  have hball0_bound : ∀ (ΓN : Set (EuclideanSpace ℝ (Fin d)))
      (M : AdmissibleMesh.{u, v} d Ω ΓD ΓN) (u : M.Cell → ℝ),
      ∫ x in ball z₀ ρ, (M.cellInterp u x) ^ 2 ≤ cV * M.discreteH1SeminormSq u (fun _ ↦ 0) := by
    intro ΓN M u
    have hV_bound :=
      setIntegral_sq_le_of_subset_anchor M hV_meas hS_meas hSV hV_conv hV_sub hS_pos u
        (M.setIntegral_sq_cellInterp_le_of_rayExit hS_meas he_norm hR_pos hray u)
    have hf2_int : Integrable (fun x ↦ (M.cellInterp u x) ^ 2) volume := by
      have hm := (M.memLp_cellInterp u 2 le_rfl).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
      simpa only [Real.norm_eq_abs, sq_abs] using hm
    exact (setIntegral_mono_set hf2_int.integrableOn (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hball0_V.eventuallySubset).trans hV_bound
  let Good : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | x ∈ Ω ∧ ∃ r > 0, ball x r ⊆ Ω ∧
      ∃ C : ℝ, ∀ (ΓN : Set (EuclideanSpace ℝ (Fin d)))
        (M : AdmissibleMesh.{u, v} d Ω ΓD ΓN) (u : M.Cell → ℝ),
        ∫ y in ball x r, (M.cellInterp u y) ^ 2 ≤ C * M.discreteH1SeminormSq u (fun _ ↦ 0)}
  have hGood_open : IsOpen Good := by
    rw [Metric.isOpen_iff]
    rintro x ⟨_, r, hr, hbx, C, hC⟩
    refine ⟨r, hr, fun y hy ↦ ?_⟩
    have hsub : ball y (r - dist y x) ⊆ ball x r := fun z hz ↦ by
      rw [mem_ball] at hy hz ⊢; linarith [dist_triangle z y x]
    refine ⟨hbx hy, r - dist y x, sub_pos.2 hy, hsub.trans hbx, C, fun ΓN M u ↦ ?_⟩
    have hf2_int : Integrable (fun z ↦ (M.cellInterp u z) ^ 2) volume := by
      have hm := (M.memLp_cellInterp u 2 le_rfl).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
      simpa only [Real.norm_eq_abs, sq_abs] using hm
    exact (setIntegral_mono_set hf2_int.integrableOn (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hsub.eventuallySubset).trans (hC ΓN M u)
  have hBad_open : IsOpen (Ω \ Good) := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hxΩ, hxnot⟩
    obtain ⟨r, hr, hbx⟩ := Metric.isOpen_iff.1 hΩ_open x hxΩ
    refine ⟨r / 2, by positivity,
      fun y hy ↦ ⟨hbx (ball_subset_ball (by linarith) hy), fun hyG ↦ hxnot ?_⟩⟩
    obtain ⟨_, r', hr', _, C_y, hCy⟩ := hyG
    let A : Set (EuclideanSpace ℝ (Fin d)) := ball x r ∩ ball y r'
    have hA_open : IsOpen A := isOpen_ball.inter isOpen_ball
    have hA_pos : 0 < volume.real A :=
      ENNReal.toReal_pos
        (hA_open.measure_pos volume ⟨y, ball_subset_ball (by linarith) hy, mem_ball_self hr'⟩).ne'
        ((hΩ_bdd.subset (inter_subset_left.trans hbx)).measure_lt_top).ne
    let cW := (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) (Metric.diam (ball x r))) /
      (2 * volume.real (ball x r))) *
      (Metric.diam (ball x r) * (Metric.diam (ball x r) + 2 * Metric.diam Ω))
    refine ⟨hxΩ, r, hr, hbx, 2 * cW + 4 * (volume.real (ball x r) / volume.real A) * (cW + C_y),
      fun ΓN M u ↦ ?_⟩
    have hf2_int : Integrable (fun z ↦ (M.cellInterp u z) ^ 2) volume := by
      have hm := (M.memLp_cellInterp u 2 le_rfl).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
      simpa only [Real.norm_eq_abs, sq_abs] using hm
    have hA_bound : ∫ z in A, (M.cellInterp u z) ^ 2 ≤ C_y * M.discreteH1SeminormSq u (fun _ ↦ 0) :=
      (setIntegral_mono_set hf2_int.integrableOn (Eventually.of_forall fun _ ↦ sq_nonneg _)
        inter_subset_right.eventuallySubset).trans (hCy ΓN M u)
    exact setIntegral_sq_le_of_subset_anchor M isOpen_ball.measurableSet hA_open.measurableSet
      inter_subset_left (convex_ball x r) hbx hA_pos u hA_bound
  have hΩ_sub_Good : Ω ⊆ Good := by
    have hdisj : Disjoint Good (Ω \ Good) := Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1
    have hcov : Ω ⊆ Good ∪ (Ω \ Good) := fun x hx ↦
      if h : x ∈ Good then Or.inl h else Or.inr ⟨hx, h⟩
    rcases hconn.isPreconnected.subset_or_subset hGood_open hBad_open hdisj hcov with h1 | h2
    · exact h1
    · exact absurd
        ⟨hball0_sub (mem_ball_self hρ_pos), ρ, hρ_pos, hball0_sub, cV, hball0_bound⟩
        (h2 (hball0_sub (mem_ball_self hρ_pos))).2
  have hfr_cpt : IsCompact (frontier Ω) :=
    isCompact_of_isClosed_isBounded isClosed_frontier
      (hΩ_bdd.closure.subset frontier_subset_closure)
  obtain ⟨tfr, htfr⟩ := hfr_cpt.elim_finite_subcover (fun p : frontier Ω ↦ ball p.1 (r₀ / 8))
    (fun _ ↦ isOpen_ball) (fun p hp ↦ mem_iUnion.2 ⟨⟨p, hp⟩, mem_ball_self (by positivity)⟩)
  have hfr_patch_bound : ∀ p : frontier Ω, ∃ Cp : ℝ,
      ∀ (ΓN : Set (EuclideanSpace ℝ (Fin d)))
        (M : AdmissibleMesh.{u, v} d Ω ΓD ΓN) (u : M.Cell → ℝ),
        ∫ x in ball p.1 (r₀ / 8) ∩ Ω, (M.cellInterp u x) ^ 2 ≤
          Cp * M.discreteH1SeminormSq u (fun _ ↦ 0) := fun p ↦ by
    obtain ⟨C, hcent, hzero, hlip, hmatch⟩ := hcharts p.1 p.2
    obtain ⟨Q, q₀, ρ₀, c_sh, hQ_open, hQ_conv, hQ_sub, hρ₀_pos, hball_Q, _, hshift⟩ :=
      boundary_patch_shift_bound hd hr₀ hM_lip hΩ_open hcent hzero hlip hmatch
    obtain ⟨_, rq, hrq, _, Cq, hCq⟩ := hΩ_sub_Good (hQ_sub (hball_Q (mem_ball_self hρ₀_pos)))
    let A : Set (EuclideanSpace ℝ (Fin d)) := Q ∩ ball q₀ rq
    have hA_open : IsOpen A := hQ_open.inter isOpen_ball
    have hA_pos : 0 < volume.real A :=
      ENNReal.toReal_pos
        (hA_open.measure_pos volume ⟨q₀, hball_Q (mem_ball_self hρ₀_pos), mem_ball_self hrq⟩).ne'
        ((hΩ_bdd.subset (inter_subset_left.trans hQ_sub)).measure_lt_top).ne
    let cW := (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) (Metric.diam Q)) /
      (2 * volume.real Q)) * (Metric.diam Q * (Metric.diam Q + 2 * Metric.diam Ω))
    let cQ := 2 * cW + 4 * (volume.real Q / volume.real A) * (cW + Cq)
    refine ⟨c_sh + 2 * cQ, fun ΓN M u ↦ ?_⟩
    have hf2_int : Integrable (fun z ↦ (M.cellInterp u z) ^ 2) volume := by
      have hm := (M.memLp_cellInterp u 2 le_rfl).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
      simpa only [Real.norm_eq_abs, sq_abs] using hm
    have hA_bound : ∫ z in A, (M.cellInterp u z) ^ 2 ≤ Cq * M.discreteH1SeminormSq u (fun _ ↦ 0) :=
      (setIntegral_mono_set hf2_int.integrableOn (Eventually.of_forall fun _ ↦ sq_nonneg _)
        inter_subset_right.eventuallySubset).trans (hCq ΓN M u)
    have hQ_bound :=
      setIntegral_sq_le_of_subset_anchor M hQ_open.measurableSet hA_open.measurableSet
        inter_subset_left hQ_conv hQ_sub hA_pos u hA_bound
    have hs := hshift M u
    linarith
  choose Cp hCp using hfr_patch_bound
  let K_int : Set (EuclideanSpace ℝ (Fin d)) := closure Ω \ ⋃ p ∈ tfr, ball p.1 (r₀ / 8)
  have hK_sub_Ω : K_int ⊆ Ω := fun x ⟨hxcl, hxnot⟩ ↦ by
    by_contra hxnotΩ
    exact hxnot (htfr ⟨hxcl, by rwa [hΩ_open.interior_eq]⟩)
  have hK_cpt : IsCompact K_int :=
    (isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure).diff
      (isOpen_biUnion fun _ _ ↦ isOpen_ball)
  choose rx hrx _ Cx hCx using fun x : K_int ↦ (hΩ_sub_Good (hK_sub_Ω x.2)).2
  obtain ⟨tint, htint⟩ := hK_cpt.elim_finite_subcover (fun x : K_int ↦ ball x.1 (rx x))
    (fun _ ↦ isOpen_ball) (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hrx ⟨x, hx⟩)⟩)
  let C_tot : ℝ := 1 + (∑ p ∈ tfr, max (Cp p) 0) + ∑ x ∈ tint, max (Cx x) 0
  have hC_pos : 0 < C_tot := by
    have h1 : 0 ≤ ∑ p ∈ tfr, max (Cp p) 0 := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    have h2 : 0 ≤ ∑ x ∈ tint, max (Cx x) 0 := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    dsimp [C_tot]; linarith
  refine ⟨C_tot, hC_pos, fun ΓN M u ↦ ?_⟩
  have hf2_int : Integrable (fun z ↦ (M.cellInterp u z) ^ 2) volume := by
    have hm := (M.memLp_cellInterp u 2 le_rfl).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    simpa only [Real.norm_eq_abs, sq_abs] using hm
  have hE_nn : 0 ≤ M.discreteH1SeminormSq u (fun _ ↦ 0) :=
    M.discreteH1SeminormSq_nonneg u (fun _ ↦ 0)
  have hcov_Ω : Ω ⊆ (⋃ p ∈ tfr, ball p.1 (r₀ / 8) ∩ Ω) ∪ ⋃ x ∈ tint, ball x.1 (rx x) := by
    intro x hxΩ
    by_cases h : x ∈ ⋃ p ∈ tfr, ball p.1 (r₀ / 8)
    · obtain ⟨p, hp, hxb⟩ := mem_iUnion₂.1 h
      exact Or.inl (mem_iUnion₂.2 ⟨p, hp, hxb, hxΩ⟩)
    · exact Or.inr (htint ⟨subset_closure hxΩ, h⟩)
  have hunion_le : ∀ {s t : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet t →
      ∫ z in s ∪ t, (M.cellInterp u z) ^ 2 ≤
        (∫ z in s, (M.cellInterp u z) ^ 2) + ∫ z in t, (M.cellInterp u z) ^ 2 := by
    intro s t ht
    rw [show s ∪ t = (s \ t) ∪ t from sdiff_union_self.symm,
      setIntegral_union disjoint_sdiff_self_left ht hf2_int.integrableOn hf2_int.integrableOn]
    exact add_le_add_left
      (setIntegral_mono_set hf2_int.integrableOn (Eventually.of_forall fun _ ↦ sq_nonneg _)
        sdiff_subset.eventuallySubset) _
  have hbiUnion_le : ∀ {ι : Type} (t : Finset ι) (F : ι → Set (EuclideanSpace ℝ (Fin d))),
      (∀ i ∈ t, MeasurableSet (F i)) →
      ∫ z in ⋃ i ∈ t, F i, (M.cellInterp u z) ^ 2 ≤
        ∑ i ∈ t, ∫ z in F i, (M.cellInterp u z) ^ 2 := by
    intro ι t F hF
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert has]
      exact (hunion_le (Finset.measurableSet_biUnion s fun i hi ↦
        hF i (Finset.mem_insert_of_mem hi))).trans
        (add_le_add_right (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)) _)
  have h1 := setIntegral_mono_set hf2_int.integrableOn (Eventually.of_forall fun _ ↦ sq_nonneg _)
    hcov_Ω.eventuallySubset
  have h2 := hunion_le (s := ⋃ p ∈ tfr, ball p.1 (r₀ / 8) ∩ Ω) (t := ⋃ x ∈ tint, ball x.1 (rx x))
    (Finset.measurableSet_biUnion tint fun _ _ ↦ isOpen_ball.measurableSet)
  have h3 := hbiUnion_le tfr (fun p ↦ ball p.1 (r₀ / 8) ∩ Ω)
    (fun _ _ ↦ isOpen_ball.measurableSet.inter hΩ_open.measurableSet)
  have h4 := hbiUnion_le tint (fun x ↦ ball x.1 (rx x)) (fun _ _ ↦ isOpen_ball.measurableSet)
  have h5 : ∑ p ∈ tfr, ∫ z in ball p.1 (r₀ / 8) ∩ Ω, (M.cellInterp u z) ^ 2 ≤
      (∑ p ∈ tfr, max (Cp p) 0) * M.discreteH1SeminormSq u (fun _ ↦ 0) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun p _ ↦ (hCp p ΓN M u).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hE_nn)
  have h6 : ∑ x ∈ tint, ∫ z in ball x.1 (rx x), (M.cellInterp u z) ^ 2 ≤
      (∑ x ∈ tint, max (Cx x) 0) * M.discreteH1SeminormSq u (fun _ ↦ 0) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun x _ ↦ (hCx x ΓN M u).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hE_nn)
  dsimp only [C_tot]
  nlinarith

end UniformMixedPoincare

/-! ### 3. Concrete 2D Mixed-Boundary Witness -/

section Witness2D

private lemma cartesianWitness2D_length (k : Fin 2) :
    cartesianWitness2D.length k = 11 / 10 := by
  have h0 : cartesianWitness2D.node k (0 : Fin (cartesianWitness2D.nCells k + 1)) = 0 :=
    cartesianWitness2D.node_zero k
  let i0 : Fin (cartesianWitness2D.nCells k) := ⟨0, by change 0 < 2; omega⟩
  let i1 : Fin (cartesianWitness2D.nCells k) := ⟨1, by change 1 < 2; omega⟩
  have h1 := cartesianWitness2D.node_succ k i0
  have h2 := cartesianWitness2D.node_succ k i1
  have hw0 : cartesianWitness2D.width k i0 = 1 := rfl
  have hw1 : cartesianWitness2D.width k i1 = 1 / 10 := rfl
  have hlen : cartesianWitness2D.length k = cartesianWitness2D.node k i1.succ := rfl
  have heq1 : i1.castSucc = i0.succ := rfl
  have heq0 : i0.castSucc = (0 : Fin (cartesianWitness2D.nCells k + 1)) := rfl
  rw [hlen, h2, heq1, h1, heq0, h0, hw0, hw1]; norm_num

private lemma mem_cartesianWitness2D_domain {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ cartesianWitness2D.domain ↔
      (0 < x 0 ∧ x 0 < 11 / 10) ∧ (0 < x 1 ∧ x 1 < 11 / 10) := by
  change (∀ k : Fin 2, x k ∈ Ioo (0 : ℝ) (cartesianWitness2D.length k)) ↔ _
  simp only [Fin.forall_fin_two, cartesianWitness2D_length, mem_Ioo]

private lemma isOpen_cartesianWitness2D_domain : IsOpen cartesianWitness2D.domain := by
  have heq : cartesianWitness2D.domain =
      ({x : EuclideanSpace ℝ (Fin 2) | 0 < x 0} ∩ {x | x 0 < 11 / 10}) ∩
      ({x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} ∩ {x | x 1 < 11 / 10}) := by
    ext x; exact mem_cartesianWitness2D_domain
  rw [heq]
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
  exact ((isOpen_lt continuous_const hc0).inter (isOpen_lt hc0 continuous_const)).inter
    ((isOpen_lt continuous_const hc1).inter (isOpen_lt hc1 continuous_const))

private lemma closure_cartesianWitness2D_domain :
    closure cartesianWitness2D.domain =
      {x : EuclideanSpace ℝ (Fin 2) | (0 ≤ x 0 ∧ x 0 ≤ 11 / 10) ∧ (0 ≤ x 1 ∧ x 1 ≤ 11 / 10)} := by
  have hcl_closed : IsClosed
      {x : EuclideanSpace ℝ (Fin 2) | (0 ≤ x 0 ∧ x 0 ≤ 11 / 10) ∧ (0 ≤ x 1 ∧ x 1 ≤ 11 / 10)} := by
    have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
    have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
    have hset :
        {x : EuclideanSpace ℝ (Fin 2) | (0 ≤ x 0 ∧ x 0 ≤ 11 / 10) ∧ (0 ≤ x 1 ∧ x 1 ≤ 11 / 10)} =
        ({x | 0 ≤ x 0} ∩ {x | x 0 ≤ 11 / 10}) ∩ ({x | 0 ≤ x 1} ∩ {x | x 1 ≤ 11 / 10}) := by
      ext x; rfl
    rw [hset]
    exact ((isClosed_le continuous_const hc0).inter (isClosed_le hc0 continuous_const)).inter
      ((isClosed_le continuous_const hc1).inter (isClosed_le hc1 continuous_const))
  refine Subset.antisymm (closure_minimal (fun x hx ↦ ?_) hcl_closed) (fun x hx ↦ ?_)
  · rcases mem_cartesianWitness2D_domain.1 hx with ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩
    exact ⟨⟨h0.le, h1.le⟩, ⟨h2.le, h3.le⟩⟩
  · rcases hx with ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min (1 / 2) (ε / 4)
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_le1 : t ≤ 1 / 2 := min_le_left _ _
    have ht_le2 : t ≤ ε / 4 := min_le_right _ _
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (11 / 20 : ℝ)
    let y : EuclideanSpace ℝ (Fin 2) := (1 - t) • x + t • c
    refine ⟨y, mem_cartesianWitness2D_domain.2 ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
    · change 0 < (1 - t) * x 0 + t * (11 / 20); nlinarith
    · change (1 - t) * x 0 + t * (11 / 20) < 11 / 10; nlinarith
    · change 0 < (1 - t) * x 1 + t * (11 / 20); nlinarith
    · change (1 - t) * x 1 + t * (11 / 20) < 11 / 10; nlinarith
    · rw [dist_eq_norm, show x - y = t • (x - c) by simp [y]; module, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      have hxc_sq : ‖x - c‖ ^ 2 ≤ 4 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        change (x 0 - 11 / 20) ^ 2 + (x 1 - 11 / 20) ^ 2 ≤ 4
        nlinarith
      have hxc : ‖x - c‖ ≤ 2 := by nlinarith [norm_nonneg (x - c)]
      nlinarith

private lemma mem_frontier_cartesianWitness2D_domain {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ frontier cartesianWitness2D.domain ↔
      ((0 ≤ x 0 ∧ x 0 ≤ 11 / 10) ∧ (0 ≤ x 1 ∧ x 1 ≤ 11 / 10)) ∧
      (x 0 = 0 ∨ x 0 = 11 / 10 ∨ x 1 = 0 ∨ x 1 = 11 / 10) := by
  change x ∈ closure cartesianWitness2D.domain \ interior cartesianWitness2D.domain ↔ _
  rw [isOpen_cartesianWitness2D_domain.interior_eq, closure_cartesianWitness2D_domain,
    Set.mem_sdiff, mem_ofPred_eq, mem_cartesianWitness2D_domain]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩, hnot⟩
    refine ⟨⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩, ?_⟩
    by_contra hnone; push Not at hnone
    rcases hnone with ⟨hn0, hn1, hn2, hn3⟩
    exact hnot ⟨⟨lt_of_le_of_ne h0 (Ne.symm hn0), lt_of_le_of_ne h1 hn1⟩,
      ⟨lt_of_le_of_ne h2 (Ne.symm hn2), lt_of_le_of_ne h3 hn3⟩⟩
  · rintro ⟨h, hbd⟩
    refine ⟨h, fun ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ ↦ ?_⟩
    rcases hbd with hb | hb | hb | hb <;> linarith [h0, h1, h2, h3]

private lemma diagRotEquiv (s₀ s₁ : ℝ) (hs₀ : s₀ ^ 2 = 1) (hs₁ : s₁ ^ 2 = 1) :
    ∃ Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ v, Q v 0 = (s₀ * v 0 - s₁ * v 1) / Real.sqrt 2 ∧
            Q v 1 = (s₀ * v 0 + s₁ * v 1) / Real.sqrt 2) ∧
      (∀ y, Q.symm y 0 = s₀ * (y 0 + y 1) / Real.sqrt 2 ∧
            Q.symm y 1 = s₁ * (y 1 - y 0) / Real.sqrt 2) := by
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v ↦ WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then (s₀ * v 0 - s₁ * v 1) / Real.sqrt 2
        else (s₀ * v 0 + s₁ * v 1) / Real.sqrt 2
      map_add' := fun u v ↦ by
        ext i; fin_cases i
        · change (s₀ * (u 0 + v 0) - s₁ * (u 1 + v 1)) / Real.sqrt 2 =
            (s₀ * u 0 - s₁ * u 1) / Real.sqrt 2 + (s₀ * v 0 - s₁ * v 1) / Real.sqrt 2; ring
        · change (s₀ * (u 0 + v 0) + s₁ * (u 1 + v 1)) / Real.sqrt 2 =
            (s₀ * u 0 + s₁ * u 1) / Real.sqrt 2 + (s₀ * v 0 + s₁ * v 1) / Real.sqrt 2; ring
      map_smul' := fun r v ↦ by
        ext i; fin_cases i
        · change (s₀ * (r * v 0) - s₁ * (r * v 1)) / Real.sqrt 2 =
            r * ((s₀ * v 0 - s₁ * v 1) / Real.sqrt 2); ring
        · change (s₀ * (r * v 0) + s₁ * (r * v 1)) / Real.sqrt 2 =
            r * ((s₀ * v 0 + s₁ * v 1) / Real.sqrt 2); ring }
  let g : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun y ↦ WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then s₀ * (y 0 + y 1) / Real.sqrt 2
        else s₁ * (y 1 - y 0) / Real.sqrt 2
      map_add' := fun u v ↦ by
        ext i; fin_cases i
        · change s₀ * ((u 0 + v 0) + (u 1 + v 1)) / Real.sqrt 2 =
            s₀ * (u 0 + u 1) / Real.sqrt 2 + s₀ * (v 0 + v 1) / Real.sqrt 2; ring
        · change s₁ * ((u 1 + v 1) - (u 0 + v 0)) / Real.sqrt 2 =
            s₁ * (u 1 - u 0) / Real.sqrt 2 + s₁ * (v 1 - v 0) / Real.sqrt 2; ring
      map_smul' := fun r v ↦ by
        ext i; fin_cases i
        · change s₀ * (r * v 0 + r * v 1) / Real.sqrt 2 =
            r * (s₀ * (v 0 + v 1) / Real.sqrt 2); ring
        · change s₁ * (r * v 1 - r * v 0) / Real.sqrt 2 =
            r * (s₁ * (v 1 - v 0) / Real.sqrt 2); ring }
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hfg : ∀ y, f (g y) = y := fun y ↦ by
    ext i; fin_cases i
    · change (s₀ * (s₀ * (y 0 + y 1) / Real.sqrt 2) -
        s₁ * (s₁ * (y 1 - y 0) / Real.sqrt 2)) / Real.sqrt 2 = y 0
      field_simp [hsqrt2_ne]
      have h1 : s₀ ^ 2 * (y 0 + y 1) - s₁ ^ 2 * (y 1 - y 0) = y 0 * Real.sqrt 2 ^ 2 := by
        rw [hs₀, hs₁, hsq2]; ring
      linarith
    · change (s₀ * (s₀ * (y 0 + y 1) / Real.sqrt 2) +
        s₁ * (s₁ * (y 1 - y 0) / Real.sqrt 2)) / Real.sqrt 2 = y 1
      field_simp [hsqrt2_ne]
      have h1 : s₀ ^ 2 * (y 0 + y 1) + s₁ ^ 2 * (y 1 - y 0) = y 1 * Real.sqrt 2 ^ 2 := by
        rw [hs₀, hs₁, hsq2]; ring
      linarith
  have hgf : ∀ v, g (f v) = v := fun v ↦ by
    ext i; fin_cases i
    · change s₀ * ((s₀ * v 0 - s₁ * v 1) / Real.sqrt 2 +
        (s₀ * v 0 + s₁ * v 1) / Real.sqrt 2) / Real.sqrt 2 = v 0
      field_simp [hsqrt2_ne]
      have h1 : s₀ * (s₀ * v 0 - s₁ * v 1 + (s₀ * v 0 + s₁ * v 1)) =
          2 * s₀ ^ 2 * v 0 := by ring
      rw [h1, hs₀, hsq2]; ring
    · change s₁ * ((s₀ * v 0 + s₁ * v 1) / Real.sqrt 2 -
        (s₀ * v 0 - s₁ * v 1) / Real.sqrt 2) / Real.sqrt 2 = v 1
      field_simp [hsqrt2_ne]
      have h1 : s₁ * (s₀ * v 0 + s₁ * v 1 - (s₀ * v 0 - s₁ * v 1)) =
          2 * s₁ ^ 2 * v 1 := by ring
      rw [h1, hs₁, hsq2]; ring
  let Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { LinearEquiv.ofLinearMap f g (LinearMap.ext hfg) (LinearMap.ext hgf) with
      norm_map' := fun v ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        change ((s₀ * v 0 - s₁ * v 1) / Real.sqrt 2) ^ 2 +
            ((s₀ * v 0 + s₁ * v 1) / Real.sqrt 2) ^ 2 = v 0 ^ 2 + v 1 ^ 2
        field_simp [hsqrt2_ne]
        have h1 : (s₀ * v 0 - s₁ * v 1) ^ 2 + (s₀ * v 0 + s₁ * v 1) ^ 2 =
            2 * (s₀ ^ 2 * v 0 ^ 2 + s₁ ^ 2 * v 1 ^ 2) := by ring
        rw [h1, hs₀, hs₁, hsq2]; ring }
  exact ⟨Q, fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl⟩⟩

private lemma boxCoordIff {z Δ : ℝ} (hΔ_hi : Δ < 55 / 200) :
    let s : ℝ := if z ≤ 11 / 20 then 1 else -1
    let d : ℝ := if z ≤ 11 / 20 then z else 11 / 10 - z
    ((0 < z + s * Δ ∧ z + s * Δ < 11 / 10) ↔ 0 < d + Δ) ∧
    ((0 ≤ z + s * Δ ∧ z + s * Δ ≤ 11 / 10) ↔ 0 ≤ d + Δ) ∧
    ((z + s * Δ = 0 ∨ z + s * Δ = 11 / 10) ↔ d + Δ = 0) := by
  dsimp only
  split_ifs with hle
  · refine ⟨⟨fun h ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩,
      ⟨fun h ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩,
      ⟨fun h ↦ h.elim (fun h' ↦ by linarith) (fun h' ↦ by linarith), fun h ↦ Or.inl (by linarith)⟩⟩
  · refine ⟨⟨fun h ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩,
      ⟨fun h ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩,
      ⟨fun h ↦ h.elim (fun h' ↦ by linarith) (fun h' ↦ by linarith), fun h ↦ Or.inr (by linarith)⟩⟩

private lemma isBoundedLipschitzDomain_cartesianWitness2D :
    IsBoundedLipschitzDomain cartesianWitness2D.domain := by
  rw [isBoundedLipschitzDomain_iff]
  refine ⟨isBounded_domain_of_mesh cartesianWitness2D.toAdmissibleMesh, 11 / 200, 1, ?_⟩
  rw [hasLipschitzBoundary_iff]
  refine ⟨by decide, by norm_num, by norm_num, isOpen_cartesianWitness2D_domain, fun z hz ↦ ?_⟩
  rcases mem_frontier_cartesianWitness2D_domain.1 hz with
    ⟨⟨⟨hz0_lo, hz0_hi⟩, ⟨hz1_lo, hz1_hi⟩⟩, hbd⟩
  let s₀ : ℝ := if z 0 ≤ 11 / 20 then 1 else -1
  let s₁ : ℝ := if z 1 ≤ 11 / 20 then 1 else -1
  have hs₀_sq : s₀ ^ 2 = 1 := by dsimp [s₀]; split_ifs <;> norm_num
  have hs₁_sq : s₁ ^ 2 = 1 := by dsimp [s₁]; split_ifs <;> norm_num
  let d₀ : ℝ := if z 0 ≤ 11 / 20 then z 0 else 11 / 10 - z 0
  let d₁ : ℝ := if z 1 ≤ 11 / 20 then z 1 else 11 / 10 - z 1
  have hd₀_range : 0 ≤ d₀ ∧ d₀ ≤ 11 / 20 := by
    dsimp [d₀]; split_ifs <;> constructor <;> linarith
  have hd₁_range : 0 ≤ d₁ ∧ d₁ ≤ 11 / 20 := by
    dsimp [d₁]; split_ifs <;> constructor <;> linarith
  have hd_zero : d₀ = 0 ∨ d₁ = 0 := by
    rcases hbd with h | h | h | h
    · left; dsimp [d₀]; rw [ite_eq_left (by linarith)]; exact h
    · left; dsimp [d₀]; rw [ite_eq_right (by linarith)]; linarith
    · right; dsimp [d₁]; rw [ite_eq_left (by linarith)]; exact h
    · right; dsimp [d₁]; rw [ite_eq_right (by linarith)]; linarith
  obtain ⟨Q, _, hQsymm⟩ := diagRotEquiv s₀ s₁ hs₀_sq hs₁_sq
  let ψ : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun u ↦ max (-u 0 - Real.sqrt 2 * d₀) (u 0 - Real.sqrt 2 * d₁)
  let C : BoundaryGraphChart 2 := { center := z, rotation := Q, profile := ψ }
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt2_lo : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨C, rfl, ?_, fun a b ↦ ?_, ?_⟩
  · dsimp [C, ψ]
    rcases hd_zero with hd0 | hd1
    · rw [hd0, mul_zero, neg_zero, sub_zero, zero_sub, max_eq_left (by nlinarith [hd₁_range.1])]
    · rw [hd1, mul_zero, neg_zero, sub_zero, zero_sub, max_eq_right (by nlinarith [hd₀_range.1])]
  · have hnorm_ab : |a 0 - b 0| = ‖a - b‖ := by
      rw [← sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_one]
      simp [Real.norm_eq_abs, sq_abs]
    rw [one_mul, ← hnorm_ab]
    dsimp [C, ψ]
    have hlab := le_abs_self (a 0 - b 0)
    have hnab := neg_le_abs (a 0 - b 0)
    exact abs_le.2 ⟨by
      have hm : max (-b 0 - Real.sqrt 2 * d₀) (b 0 - Real.sqrt 2 * d₁) ≤
          max (-a 0 - Real.sqrt 2 * d₀) (a 0 - Real.sqrt 2 * d₁) + |a 0 - b 0| :=
        max_le
          (by linarith [le_max_left (-a 0 - Real.sqrt 2 * d₀) (a 0 - Real.sqrt 2 * d₁)])
          (by linarith [le_max_right (-a 0 - Real.sqrt 2 * d₀) (a 0 - Real.sqrt 2 * d₁)])
      linarith,
      by
      have hm : max (-a 0 - Real.sqrt 2 * d₀) (a 0 - Real.sqrt 2 * d₁) ≤
          max (-b 0 - Real.sqrt 2 * d₀) (b 0 - Real.sqrt 2 * d₁) + |a 0 - b 0| :=
        max_le
          (by linarith [le_max_left (-b 0 - Real.sqrt 2 * d₀) (b 0 - Real.sqrt 2 * d₁)])
          (by linarith [le_max_right (-b 0 - Real.sqrt 2 * d₀) (b 0 - Real.sqrt 2 * d₁)])
      linarith⟩
  · have hcoord_rel : ∀ y : EuclideanSpace ℝ (Fin 2),
        y ∈ boundaryCylinder 2 (11 / 200) 1 →
        (C.fromCoord y ∈ cartesianWitness2D.domain ↔
          ψ (tangentialCoord y) < verticalCoord y) ∧
        (C.fromCoord y ∈ frontier cartesianWitness2D.domain ↔
          verticalCoord y = ψ (tangentialCoord y)) := by
      intro y hy
      rcases mem_boundaryCylinder.1 hy with ⟨ht, hv⟩
      have hy0_abs : |y 0| < 11 / 200 := by
        have h : ‖tangentialCoord y‖ = |y 0| := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_one]
          simp [tangentialCoord_apply, Real.norm_eq_abs, sq_abs]
        rwa [← h]
      have hy1_abs : |y 1| < 44 / 200 := by
        have hv' : verticalCoord y = y 1 := verticalCoord_apply_of_pos (by decide) y
        rw [hv'] at hv; linarith
      rcases abs_lt.1 hy0_abs with ⟨hy0_lo, hy0_hi⟩
      rcases abs_lt.1 hy1_abs with ⟨hy1_lo, hy1_hi⟩
      set Δ₀ : ℝ := (y 0 + y 1) / Real.sqrt 2
      set Δ₁ : ℝ := (y 1 - y 0) / Real.sqrt 2
      have hΔ0_abs : |Δ₀| < 55 / 200 := by
        dsimp only [Δ₀]; rw [abs_div, abs_of_pos hsqrt2_pos, div_lt_iff₀ hsqrt2_pos]
        have : |y 0 + y 1| < 55 / 200 := by rw [abs_lt]; constructor <;> linarith
        nlinarith
      have hΔ1_abs : |Δ₁| < 55 / 200 := by
        dsimp only [Δ₁]; rw [abs_div, abs_of_pos hsqrt2_pos, div_lt_iff₀ hsqrt2_pos]
        have : |y 1 - y 0| < 55 / 200 := by rw [abs_lt]; constructor <;> linarith
        nlinarith
      rcases abs_lt.1 hΔ0_abs with ⟨_, hΔ0_hi⟩
      rcases abs_lt.1 hΔ1_abs with ⟨_, hΔ1_hi⟩
      have hx0_eq : C.fromCoord y 0 = z 0 + s₀ * Δ₀ := by
        rw [BoundaryGraphChart.fromCoord_apply, PiLp.add_apply]
        change z 0 + Q.symm y 0 = z 0 + s₀ * ((y 0 + y 1) / Real.sqrt 2)
        rw [(hQsymm y).1, mul_div_assoc]
      have hx1_eq : C.fromCoord y 1 = z 1 + s₁ * Δ₁ := by
        rw [BoundaryGraphChart.fromCoord_apply, PiLp.add_apply]
        change z 1 + Q.symm y 1 = z 1 + s₁ * ((y 1 - y 0) / Real.sqrt 2)
        rw [(hQsymm y).2, mul_div_assoc]
      obtain ⟨h0_lt, h0_le, h0_eq⟩ := boxCoordIff (z := z 0) hΔ0_hi
      obtain ⟨h1_lt, h1_le, h1_eq⟩ := boxCoordIff (z := z 1) hΔ1_hi
      set a₀ : ℝ := -y 0 - Real.sqrt 2 * d₀
      set a₁ : ℝ := y 0 - Real.sqrt 2 * d₁
      have hmul0 : (d₀ + Δ₀) * Real.sqrt 2 = y 1 - a₀ := by
        dsimp only [Δ₀, a₀]; rw [add_mul, div_mul_cancel₀ _ hsqrt2_pos.ne']; ring
      have hmul1 : (d₁ + Δ₁) * Real.sqrt 2 = y 1 - a₁ := by
        dsimp only [Δ₁, a₁]; rw [add_mul, div_mul_cancel₀ _ hsqrt2_pos.ne']; ring
      have ha0_lt : 0 < d₀ + Δ₀ ↔ a₀ < y 1 := by
        rw [← mul_pos_iff_of_pos_right hsqrt2_pos, hmul0]; exact sub_pos
      have ha1_lt : 0 < d₁ + Δ₁ ↔ a₁ < y 1 := by
        rw [← mul_pos_iff_of_pos_right hsqrt2_pos, hmul1]; exact sub_pos
      have ha0_le : 0 ≤ d₀ + Δ₀ ↔ a₀ ≤ y 1 := by
        rw [← mul_nonneg_iff_of_pos_right hsqrt2_pos, hmul0]; exact sub_nonneg
      have ha1_le : 0 ≤ d₁ + Δ₁ ↔ a₁ ≤ y 1 := by
        rw [← mul_nonneg_iff_of_pos_right hsqrt2_pos, hmul1]; exact sub_nonneg
      have ha0_eq : d₀ + Δ₀ = 0 ↔ y 1 = a₀ := by
        rw [← mul_eq_zero_iff_right hsqrt2_pos.ne', hmul0]; exact sub_eq_zero
      have ha1_eq : d₁ + Δ₁ = 0 ↔ y 1 = a₁ := by
        rw [← mul_eq_zero_iff_right hsqrt2_pos.ne', hmul1]; exact sub_eq_zero
      have hψ_eval : ψ (tangentialCoord y) = max a₀ a₁ := by
        simp only [ψ, tangentialCoord_apply]; rfl
      have hv_eval : verticalCoord y = y 1 := verticalCoord_apply_of_pos (by decide) y
      refine ⟨?_, ?_⟩
      · rw [mem_cartesianWitness2D_domain, hx0_eq, hx1_eq, h0_lt, h1_lt, ha0_lt, ha1_lt,
          hψ_eval, hv_eval, max_lt_iff]
      · rw [mem_frontier_cartesianWitness2D_domain, hx0_eq, hx1_eq, hψ_eval, hv_eval,
          h0_le, h1_le, ha0_le, ha1_le]
        have hor : ((z 0 + s₀ * Δ₀ = 0 ∨ z 0 + s₀ * Δ₀ = 11 / 10) ∨
            (z 1 + s₁ * Δ₁ = 0 ∨ z 1 + s₁ * Δ₁ = 11 / 10)) ↔
            (z 0 + s₀ * Δ₀ = 0 ∨ z 0 + s₀ * Δ₀ = 11 / 10 ∨
              z 1 + s₁ * Δ₁ = 0 ∨ z 1 + s₁ * Δ₁ = 11 / 10) := or_assoc
        rw [← hor, h0_eq, h1_eq, ha0_eq, ha1_eq]
        constructor
        · rintro ⟨⟨h1, h2⟩, heq | heq⟩
          · rw [heq, max_eq_left (by linarith)]
          · rw [heq, max_eq_right (by linarith)]
        · intro heq
          refine ⟨⟨by linarith [le_max_left a₀ a₁], by linarith [le_max_right a₀ a₁]⟩, ?_⟩
          rcases max_choice a₀ a₁ with hm | hm
          · exact Or.inl (heq.trans hm)
          · exact Or.inr (heq.trans hm)
    rw [BoundaryGraphChart.matchesCylinder_iff]
    refine ⟨?_, ?_⟩
    · ext y; simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, (hcoord_rel y h2).1.1 h1⟩,
        fun ⟨h1, h2⟩ ↦ ⟨(hcoord_rel y h1).1.2 h2, h1⟩⟩
    · ext y; simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, (hcoord_rel y h2).2.1 h1⟩,
        fun ⟨h1, h2⟩ ↦ ⟨(hcoord_rel y h1).2.2 h2, h1⟩⟩

/-- Concrete 2D mixed-boundary non-vacuity witness for
`exists_uniform_discretePoincare_of_isBoundedLipschitzDomain`: on `cartesianWitness2D.domain`
with Dirichlet boundary `cartesianWitness2D.dirBoundary`, there exists a uniform constant `C > 0`
valid across every admissible mesh and Neumann boundary `ΓN`, witnessed on the nontrivial mixed
mesh `M := cartesianWitness2D.toAdmissibleMesh` with a strictly positive $L^2$-norm field `u`. -/
theorem exists_uniform_discretePoincare_witness_2D :
    ∃ C : ℝ, 0 < C ∧
      (∀ (ΓN : Set (EuclideanSpace ℝ (Fin 2)))
        (M : AdmissibleMesh.{0, 0} 2 cartesianWitness2D.domain cartesianWitness2D.dirBoundary ΓN)
        (u : M.Cell → ℝ),
        ∫ x in cartesianWitness2D.domain, (M.cellInterp u x) ^ 2 ≤
          C * M.discreteH1SeminormSq u (fun _ ↦ 0)) ∧
      ∃ (M : AdmissibleMesh.{0, 0} 2 cartesianWitness2D.domain
          cartesianWitness2D.dirBoundary cartesianWitness2D.neuBoundary)
        (u : M.Cell → ℝ),
        Nontrivial M.Cell ∧
          0 < ∫ x in cartesianWitness2D.domain, (M.cellInterp u x) ^ 2 ∧
          ∫ x in cartesianWitness2D.domain, (M.cellInterp u x) ^ 2 ≤
            C * M.discreteH1SeminormSq u (fun _ ↦ 0) := by
  let G := cartesianWitness2D
  let M := G.toAdmissibleMesh
  have hconn : IsConnected G.domain := by
    have hconv : Convex ℝ G.domain := by
      intro x hx y hy a b ha hb hab
      rw [mem_cartesianWitness2D_domain] at hx hy ⊢
      rcases hx with ⟨hx0, hx1⟩; rcases hy with ⟨hy0, hy1⟩
      have h0 : a * x 0 + b * y 0 ∈ Ioo (0 : ℝ) (11 / 10) :=
        convex_Ioo (0 : ℝ) (11 / 10) hx0 hy0 ha hb hab
      have h1 : a * x 1 + b * y 1 ∈ Ioo (0 : ℝ) (11 / 10) :=
        convex_Ioo (0 : ℝ) (11 / 10) hx1 hy1 ha hb hab
      exact ⟨h0, h1⟩
    exact hconv.isConnected ⟨WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ),
      mem_cartesianWitness2D_domain.2 ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
  have hΓD_closed : IsClosed G.dirBoundary := by
    rw [← M.iUnion_dirFaces]
    exact M.dirFaces.finite_toSet.isClosed_biUnion fun σ _ ↦ (M.isCompact_face σ).isClosed
  have hΓD_sub : G.dirBoundary ⊆ frontier G.domain := by
    rw [← M.iUnion_dirFaces]
    exact iUnion₂_subset fun σ hσ ↦ (M.dirFaces_spec σ hσ).2.1
  have hΓD_pos : 0 < μHE[2 - 1] G.dirBoundary := by
    let σ₀ : M.Face := (⟨0, ⟨0, by decide⟩, fun _ _ ↦ (0 : Fin 2)⟩ : G.FaceIdx)
    have hσ₀ : σ₀ ∈ M.dirFaces :=
      (@Finset.mem_filter _ _ G.instDecidablePredIsDirFace _ _).2
        ⟨Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
    have hsub : M.face σ₀ ⊆ G.dirBoundary :=
      (subset_biUnion_of_mem (u := fun σ ↦ M.face σ) hσ₀).trans M.iUnion_dirFaces.subset
    exact (M.face_hausdorff_pos σ₀).trans_le (measure_mono hsub)
  obtain ⟨C, hC_pos, hC_unif⟩ :=
    exists_uniform_discretePoincare_of_isBoundedLipschitzDomain.{0, 0}
      isBoundedLipschitzDomain_cartesianWitness2D hconn hΓD_closed hΓD_sub hΓD_pos
  refine ⟨C, hC_pos, hC_unif, M, fun _ ↦ 1, ?_, ?_, hC_unif G.neuBoundary M (fun _ ↦ 1)⟩
  · refine ⟨⟨fun _ ↦ (0 : Fin 2), fun _ ↦ (1 : Fin 2), fun h ↦ ?_⟩⟩
    exact absurd (congrFun h 0) (by decide)
  · rw [M.setIntegral_sq_cellInterp_eq_sum]
    simp only [one_pow, mul_one]
    exact Finset.sum_pos (fun K _ ↦ M.cellMeasure_pos K)
      ⟨fun _ ↦ (0 : Fin 2), Finset.mem_univ _⟩

end Witness2D

end PaperLib.NumericalAnalysis.TPFA
