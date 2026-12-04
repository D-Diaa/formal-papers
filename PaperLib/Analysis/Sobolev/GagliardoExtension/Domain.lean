/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.GagliardoExtension.Localization

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.PartitionOfUnity
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Fractional Sobolev Extension on Bounded Lipschitz Domains (`W^{s,p}(Ω) → W^{s,p}(E)`)

This module proves the fractional Sobolev extension theorem `W^{s,p}(Ω) → W^{s,p}(E)`
(`1 ≤ p < ∞`, `0 < s < 1`) of Di Nezza--Palatucci--Valdinoci (2012, §5) on bounded Lipschitz
domains `Ω ⊆ WithLp 2 (ℝ × E)` and on finite-dimensional Euclidean spaces `EuclideanSpace ℝ (Fin d)`
(`1 ≤ d`), together with concrete positive and sharpness witnesses:

1. **Bounded Lipschitz-domain extension
   (`FractionalSobolev.exists_wsp_extension_of_isLipschitzDomainWith`)**:
   using `Set.IsLipschitzDomainWith.exists_contDiff_partitionOfUnity`, a function `u ∈ W^{s,p}(Ω)`
   is decomposed into an interior cutoff piece (extended by zero via positive separation from `Ωᶜ`)
   and finitely many boundary chart pieces (localized in shortened cylinders and extended across
   chart epigraphs via `FractionalSobolev.epigraphExtend`).
2. **Affine-isometric and Euclidean transfer
   (`FractionalSobolev.exists_wsp_extension_of_affineIsometryEquiv`,
   `FractionalSobolev.exists_wsp_extension_euclidean`,
   `FractionalSobolev.exists_wsp_extension_euclidean_of_isLipschitzDomain`)**: extension operators
   for bounded Lipschitz domains in `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`).
3. **Witnesses (`FractionalSobolev.exists_wsp_extension_unitBall_euclidean`,
   `FractionalSobolev.not_memWsp_indicator_unitBall_half`)**: concrete extension of the constant `1`
   on the Euclidean unit ball, and failure of zero-extension on `(0, 1) ⊆ ℝ` at `s = 1 / 2, p = 2`
   without positive boundary separation.

## Main declarations

* `FractionalSobolev.exists_wsp_extension_with_lp_of_isLipschitzDomainWith`,
  `FractionalSobolev.exists_wsp_extension_of_isLipschitzDomainWith`
* `FractionalSobolev.exists_wsp_extension_with_lp_of_affineIsometryEquiv`,
  `FractionalSobolev.exists_wsp_extension_of_affineIsometryEquiv`
* `FractionalSobolev.exists_wsp_extension_euclidean`,
  `FractionalSobolev.exists_wsp_extension_with_lp_euclidean_of_isLipschitzDomain`,
  `FractionalSobolev.exists_wsp_extension_euclidean_of_isLipschitzDomain`
* `FractionalSobolev.exists_wsp_extension_unitBall_euclidean`,
  `FractionalSobolev.not_memWsp_indicator_unitBall_half`
-/

public section

noncomputable section

namespace FractionalSobolev

open Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

/-! ### Private partition-of-unity, finite-sum, and geometry helpers -/

section Helpers

private theorem enorm_finset_sum_rpow_le' {ι : Type*} (t : Finset ι) {p : ℝ} (hp : 0 < p)
    (a : ι → ℝ) :
    ‖∑ i ∈ t, a i‖ₑ ^ p ≤ (t.card : ℝ≥0∞) ^ p * ∑ i ∈ t, ‖a i‖ₑ ^ p := by
  classical
  rcases t.eq_empty_or_nonempty with rfl | ht
  · simp [ENNReal.zero_rpow_of_pos hp]
  · obtain ⟨i₀, hi₀, hmax⟩ := t.exists_mem_eq_sup' ht fun i ↦ ‖a i‖
    have hsum : ‖∑ i ∈ t, a i‖ ≤ t.card * ‖a i₀‖ := by
      calc ‖∑ i ∈ t, a i‖ ≤ ∑ i ∈ t, ‖a i‖ := norm_sum_le t a
        _ ≤ ∑ _i ∈ t, ‖a i₀‖ :=
            Finset.sum_le_sum fun i hi ↦ (Finset.le_sup' (fun j ↦ ‖a j‖) hi).trans_eq hmax
        _ = t.card * ‖a i₀‖ := by simp
    have hesum : ‖∑ i ∈ t, a i‖ₑ ≤ (t.card : ℝ≥0∞) * ‖a i₀‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hsum
    calc ‖∑ i ∈ t, a i‖ₑ ^ p
        ≤ ((t.card : ℝ≥0∞) * ‖a i₀‖ₑ) ^ p := ENNReal.rpow_le_rpow hesum hp.le
      _ = (t.card : ℝ≥0∞) ^ p * ‖a i₀‖ₑ ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp.le
      _ ≤ (t.card : ℝ≥0∞) ^ p * ∑ i ∈ t, ‖a i‖ₑ ^ p := by
          gcongr
          exact Finset.single_le_sum (f := fun i ↦ ‖a i‖ₑ ^ p) (fun _ _ ↦ by positivity) hi₀

private theorem lintegral_enorm_finset_sum_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (t : Finset ι) {p : ℝ} (hp : 0 < p) (f : ι → α → ℝ)
    (hf : ∀ i ∈ t, AEMeasurable (f i) μ) :
    ∫⁻ x, ‖∑ i ∈ t, f i x‖ₑ ^ p ∂μ ≤
      (t.card : ℝ≥0∞) ^ p * ∑ i ∈ t, ∫⁻ x, ‖f i x‖ₑ ^ p ∂μ := by
  have hc : (t.card : ℝ≥0∞) ^ p ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp.le (ENNReal.natCast_ne_top _)
  calc ∫⁻ x, ‖∑ i ∈ t, f i x‖ₑ ^ p ∂μ
      ≤ ∫⁻ x, (t.card : ℝ≥0∞) ^ p * ∑ i ∈ t, ‖f i x‖ₑ ^ p ∂μ :=
        lintegral_mono fun x ↦ enorm_finset_sum_rpow_le' t hp (fun i ↦ f i x)
    _ = (t.card : ℝ≥0∞) ^ p * ∫⁻ x, ∑ i ∈ t, ‖f i x‖ₑ ^ p ∂μ :=
        lintegral_const_mul' _ _ hc
    _ = (t.card : ℝ≥0∞) ^ p * ∑ i ∈ t, ∫⁻ x, ‖f i x‖ₑ ^ p ∂μ := by
        rw [lintegral_finsetSum' t fun i hi ↦ (hf i hi).eNorm.pow_const p]

private theorem gagliardoEnergy_finset_sum_le_measurable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} (t : Finset ι) {p s : ℝ} (hp : 0 < p) (Ω : Set E) (f : ι → E → ℝ)
    (hf : ∀ i ∈ t, Measurable (f i)) :
    gagliardoEnergy p s Ω (fun x ↦ ∑ i ∈ t, f i x) ≤
      (t.card : ℝ≥0∞) ^ p * ∑ i ∈ t, gagliardoEnergy p s Ω (f i) := by
  have hc : (t.card : ℝ≥0∞) ^ p ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp.le (ENNReal.natCast_ne_top _)
  have hgm : ∀ i ∈ t, Measurable fun z : E × E ↦
      ‖f i z.1 - f i z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) :=
    fun i hi ↦
      ((((hf i hi).comp measurable_fst).sub
        ((hf i hi).comp measurable_snd)).eNorm.pow_const p).div
        (((measurable_fst.sub measurable_snd).eNorm).pow_const _)
  have hm_y : ∀ (x : E), ∀ i ∈ t, Measurable fun y ↦
      ‖f i x - f i y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) :=
    fun x i hi ↦ (hgm i hi).comp measurable_prodMk_left
  have hm_x : ∀ i ∈ t, Measurable fun x ↦ ∫⁻ y in Ω,
      ‖f i x - f i y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume :=
    fun i hi ↦ (hgm i hi).lintegral_prod_right' (ν := volume.restrict Ω)
  rw [gagliardoEnergy_def]
  simp_rw [gagliardoEnergy_def]
  calc ∫⁻ x in Ω, ∫⁻ y in Ω,
        ‖(∑ i ∈ t, f i x) - (∑ i ∈ t, f i y)‖ₑ ^ p /
          ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume ∂volume
      ≤ ∫⁻ x in Ω, ∫⁻ y in Ω, (t.card : ℝ≥0∞) ^ p * ∑ i ∈ t,
          (‖f i x - f i y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s))
          ∂volume ∂volume := by
        refine lintegral_mono fun x ↦ lintegral_mono fun y ↦ ?_
        rw [← Finset.sum_sub_distrib]
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, ← mul_assoc]
        gcongr
        exact enorm_finset_sum_rpow_le' t hp (fun i ↦ f i x - f i y)
    _ = (t.card : ℝ≥0∞) ^ p * ∑ i ∈ t, ∫⁻ x in Ω, ∫⁻ y in Ω,
          (‖f i x - f i y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s))
          ∂volume ∂volume := by
        have hinner : ∀ x : E,
            ∫⁻ y in Ω, (t.card : ℝ≥0∞) ^ p * ∑ i ∈ t,
                (‖f i x - f i y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s))
                ∂volume =
              (t.card : ℝ≥0∞) ^ p * ∑ i ∈ t, ∫⁻ y in Ω,
                (‖f i x - f i y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s))
                ∂volume := fun x ↦ by
          rw [lintegral_const_mul' _ _ hc, lintegral_finsetSum t (hm_y x)]
        simp_rw [hinner]
        rw [lintegral_const_mul' _ _ hc, lintegral_finsetSum t hm_x]

private theorem gagliardoEnergy_finset_sum_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} (t : Finset ι) {p s : ℝ} (hp : 0 < p) (Ω : Set E) (f : ι → E → ℝ)
    (hf : ∀ i ∈ t, AEMeasurable (f i) (volume.restrict Ω)) :
    gagliardoEnergy p s Ω (fun x ↦ ∑ i ∈ t, f i x) ≤
      (t.card : ℝ≥0∞) ^ p * ∑ i ∈ t, gagliardoEnergy p s Ω (f i) := by
  classical
  let f' : ι → E → ℝ := fun i ↦ if hi : i ∈ t then (hf i hi).mk (f i) else 0
  have hf'_eq : ∀ i ∈ t, f i =ᵐ[volume.restrict Ω] f' i := fun i hi ↦ by
    simpa [f', hi] using (hf i hi).ae_eq_mk
  have hf'_m : ∀ i ∈ t, Measurable (f' i) := fun i hi ↦ by
    simpa [f', hi] using (hf i hi).measurable_mk
  have hsum_ae : (fun x ↦ ∑ i ∈ t, f i x) =ᵐ[volume.restrict Ω] fun x ↦ ∑ i ∈ t, f' i x := by
    have hall : ∀ᵐ x ∂volume.restrict Ω, ∀ i ∈ t, f i x = f' i x :=
      (ae_ball_iff (Finset.countable_toSet t)).mpr fun i hi ↦ hf'_eq i hi
    exact hall.mono fun x hx ↦ Finset.sum_congr rfl hx
  have hcongr_rhs : ∑ i ∈ t, gagliardoEnergy p s Ω (f i) = ∑ i ∈ t, gagliardoEnergy p s Ω (f' i) :=
    Finset.sum_congr rfl fun i hi ↦ gagliardoEnergy_congr_ae (hf'_eq i hi)
  rw [gagliardoEnergy_congr_ae hsum_ae, hcongr_rhs]
  exact gagliardoEnergy_finset_sum_le_measurable t hp Ω f' hf'_m

private theorem memWsp_finset_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type*} (t : Finset ι)
    {p s : ℝ} (hp : 1 ≤ p) (Ω : Set E) (f : ι → E → ℝ)
    (hf : ∀ i ∈ t, MemWsp p s Ω (f i)) :
    MemWsp p s Ω (fun x ↦ ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [show (fun x : E ↦ ∑ i ∈ (∅ : Finset ι), f i x) = 0 from funext fun _ ↦ Finset.sum_empty]
    exact memWsp_zero (zero_lt_one.trans_le hp) s Ω
  | @insert a t ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a t, f i x) = f a + fun x ↦ ∑ i ∈ t, f i x := by
      ext x; rw [Finset.sum_insert ha]; rfl
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add hp
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem exists_pos_forall_le_dist_of_isCompact_isClosed {X : Type*} [MetricSpace X]
    {K F : Set X} (hK : IsCompact K) (hF : IsClosed F) (hdisj : Disjoint K F) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y ∈ F, δ ≤ dist x y := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, fun _ hx ↦ hx.elim⟩
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · exact ⟨1, one_pos, fun _ _ _ hy ↦ hy.elim⟩
  obtain ⟨x₀, hx₀K, hx₀min⟩ :=
    hK.exists_isMinOn hKne (Metric.continuous_infDist_pt F).continuousOn
  have hx₀_notF : x₀ ∉ F := disjoint_left.mp hdisj hx₀K
  have hpos : 0 < Metric.infDist x₀ F :=
    (hF.notMem_iff_infDist_pos hFne).mp hx₀_notF
  refine ⟨Metric.infDist x₀ F, hpos, fun x hx y hy ↦ ?_⟩
  exact (hx₀min hx).trans (Metric.infDist_le_dist_of_mem hy)

private theorem exists_lipschitzWith_of_contDiff_hasCompactSupport {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {ψ : X → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_cpt : HasCompactSupport ψ) :
    ∃ Lψ : ℝ≥0, LipschitzWith Lψ ψ := by
  obtain ⟨M, hM⟩ :=
    (hψ.continuous_fderiv (by simp)).bounded_above_of_compact_support (hψ_cpt.fderiv (𝕜 := ℝ))
  refine ⟨Real.toNNReal (max M 0), LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hψ.differentiable (by simp) z)) (fun z _ ↦ (hM z).trans (le_max_left M 0))
    (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs, Real.dist_eq, dist_eq_norm,
    Real.coe_toNNReal _ (le_max_right M 0)] using hmv

private theorem normalCylinder_subset_of_two_mul_lt {E : Type*} [SeminormedAddCommGroup E]
    {L : ℝ≥0} {a b : ℝ} (hb : 0 < b) :
    normalCylinder (E := E) (a - 2 * L * b) b ⊆ normalCylinder a b :=
  normalCylinder_mono (by nlinarith [L.coe_nonneg]) le_rfl

private theorem graphReflection_mem_normalCylinder' {E : Type*} [SeminormedAddCommGroup E]
    {L : ℝ≥0} {φ : E → ℝ} {a b : ℝ}
    (h0 : φ 0 = 0) (hφ : LipschitzWith L φ) {z : WithLp 2 (ℝ × E)}
    (hz : z ∈ normalCylinder (a - 2 * L * b) b) :
    WithLp.toLp 2 (2 * φ z.snd - z.fst, z.snd) ∈ normalCylinder a b := by
  rw [mem_normalCylinder] at hz ⊢
  obtain ⟨h1, h2, h3⟩ := hz
  have hheight : |φ z.snd| ≤ L * b := by
    have h := hφ.dist_le_mul z.snd 0
    rw [h0, Real.dist_eq, sub_zero, dist_zero_right] at h
    exact h.trans (mul_le_mul_of_nonneg_left h3.le L.coe_nonneg)
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  refine ⟨?_, ?_, h3⟩ <;> linarith [abs_le.mp hheight]

private theorem lintegral_enorm_mul_le_of_abs_le_one {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {Ω : Set E} (hΩ : MeasurableSet Ω) {ψ : E → ℝ}
    (hψ : ∀ y ∈ Ω, |ψ y| ≤ 1) {p : ℝ} (hp : 0 < p) (u : E → ℝ) :
    ∫⁻ y in Ω, ‖ψ y * u y‖ₑ ^ p ∂μ ≤ ∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂μ := by
  refine setLIntegral_mono_ae' hΩ (.of_forall fun y hy ↦ ?_)
  rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  have hle : ‖ψ y‖ₑ ≤ 1 := by
    rw [Real.eNorm_eq_ofReal_abs]
    exact (ENNReal.ofReal_le_ofReal (hψ y hy)).trans_eq ENNReal.ofReal_one
  exact mul_le_of_le_one_left bot_le
    ((ENNReal.rpow_le_rpow hle hp.le).trans_eq (ENNReal.one_rpow p))

private theorem interior_cutoff_piece_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E]
    {Ω : Set E} (hΩ : IsOpen Ω) {ψ₀ : E → ℝ}
    (hψ₀_cd : ContDiff ℝ ∞ ψ₀) (hψ₀_rg : range ψ₀ ⊆ Icc 0 1)
    (hψ₀_cpt : HasCompactSupport ψ₀) (hψ₀_sub : tsupport ψ₀ ⊆ Ω)
    {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1) :
    let T₀ : (E → ℝ) →ₗ[ℝ] (E → ℝ) :=
      { toFun := fun u y ↦ Ω.indicator (fun z ↦ ψ₀ z * u z) y
        map_add' := fun u v ↦ by
          ext y; by_cases hy : y ∈ Ω <;> simp [indicator, hy, mul_add]
        map_smul' := fun c u ↦ by
          ext y; by_cases hy : y ∈ Ω <;> simp [indicator, hy]; ring }
    ∃ (Alp Aen : ℝ≥0∞), Alp ≠ ⊤ ∧ Aen ≠ ⊤ ∧
      ∀ u : E → ℝ, MemWsp p s Ω u →
        MemWsp p s Set.univ (T₀ u) ∧
        ∫⁻ y : E, ‖T₀ u y‖ₑ ^ p ∂volume ≤ Alp * ∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume ∧
        gagliardoEnergy p s Set.univ (T₀ u) ≤
          Aen * (∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω u) := by
  classical
  intro T₀
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hΩ_m : MeasurableSet Ω := hΩ.measurableSet
  have hψ₀_M : ∀ y ∈ Ω, |ψ₀ y| ≤ 1 := fun y _ ↦ by
    have hy := hψ₀_rg ⟨y, rfl⟩
    rw [abs_of_nonneg hy.1]
    exact hy.2
  obtain ⟨L₀, hL₀_lip⟩ := exists_lipschitzWith_of_contDiff_hasCompactSupport hψ₀_cd hψ₀_cpt
  obtain ⟨δ₀, hδ₀_pos, hδ₀_dist⟩ := exists_pos_forall_le_dist_of_isCompact_isClosed
    hψ₀_cpt.isCompact hΩ.isClosed_compl (disjoint_compl_right_iff_subset.mpr hψ₀_sub)
  let I₁ : ℝ≥0∞ := ∫⁻ h in closedBall (0 : E) 1,
    ‖h‖ₑ ^ (p - ((Module.finrank ℝ E : ℝ) + p * s)) ∂volume
  let I₂ : ℝ≥0∞ := ∫⁻ h in (closedBall (0 : E) 1)ᶜ,
    ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s)) ∂volume
  let Iδ : ℝ≥0∞ := ∫⁻ h in (closedBall (0 : E) (δ₀ / 2))ᶜ,
    ‖h‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s)) ∂volume
  have hI₁ : I₁ < ⊤ := setLIntegral_closedBall_enorm_rpow_lt_top hp0 hs1 zero_le_one
  have hI₂ : I₂ < ⊤ := setLIntegral_compl_closedBall_enorm_rpow_lt_top (mul_pos hp0 hs0) one_pos
  have hIδ : Iδ < ⊤ :=
    setLIntegral_compl_closedBall_enorm_rpow_lt_top (mul_pos hp0 hs0) (half_pos hδ₀_pos)
  have hc2 : (2 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le (by norm_num)
  have hcL : (L₀ : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.coe_ne_top
  have hc2_1 : ENNReal.ofReal (2 * 1) ^ p ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
  let Ccut : ℝ≥0∞ :=
    (2 : ℝ≥0∞) ^ p * (1 + ((L₀ : ℝ≥0∞) ^ p * I₁ + ENNReal.ofReal (2 * 1) ^ p * I₂))
  have hCcut : Ccut ≠ ⊤ := ENNReal.mul_ne_top hc2 (ENNReal.add_ne_top.mpr
    ⟨ENNReal.one_ne_top, ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top hcL hI₁.ne, ENNReal.mul_ne_top hc2_1 hI₂.ne⟩⟩)
  refine ⟨1, Ccut + 2 * Iδ, ENNReal.one_ne_top,
    ENNReal.add_ne_top.mpr ⟨hCcut, ENNReal.mul_ne_top ENNReal.ofNat_lt_top.ne hIδ.ne⟩,
    fun u hu ↦ ?_⟩
  have hmul_wsp : MemWsp p s Ω (fun y ↦ ψ₀ y * u y) :=
    memWsp_mul_lipschitz hp hs0 hs1 hΩ_m hψ₀_M hL₀_lip.lipschitzOnWith hu
  have hK_m : MeasurableSet (tsupport ψ₀) := (isClosed_tsupport ψ₀).measurableSet
  have hvan : ∀ y ∈ Ω, y ∉ tsupport ψ₀ → ψ₀ y * u y = 0 := fun y _ hy ↦ by
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hwsp_ind : MemWsp p s Set.univ (T₀ u) :=
    memWsp_indicator_of_dist_pos hp0 hs0 hδ₀_pos hΩ_m hK_m hδ₀_dist hmul_wsp hvan
  have hmul_lp : ∫⁻ y in Ω, ‖ψ₀ y * u y‖ₑ ^ p ∂volume ≤ ∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume :=
    lintegral_enorm_mul_le_of_abs_le_one hΩ_m hψ₀_M hp0 u
  have hlp_le : ∫⁻ y : E, ‖T₀ u y‖ₑ ^ p ∂volume ≤ 1 * ∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume := by
    rw [one_mul]
    have hind_eq : ∫⁻ y : E, ‖Ω.indicator (fun z ↦ ψ₀ z * u z) y‖ₑ ^ p ∂volume =
        ∫⁻ y in Ω, ‖ψ₀ y * u y‖ₑ ^ p ∂volume := by
      rw [← lintegral_indicator hΩ_m]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ Ω <;> simp [indicator, hy, ENNReal.zero_rpow_of_pos hp0]
    exact hind_eq.trans_le hmul_lp
  obtain ⟨_, _, hcut_en⟩ := gagliardoEnergy_mul_lipschitz_le hp hs0 hs1 zero_lt_one hΩ_m
    hψ₀_M hL₀_lip.lipschitzOnWith hu.memLp.aestronglyMeasurable.aemeasurable
  obtain ⟨_, hind_en⟩ := gagliardoEnergy_indicator_le_of_dist_pos hp0 hs0 hδ₀_pos hΩ_m hK_m
    hδ₀_dist hmul_wsp.memLp.aestronglyMeasurable.aemeasurable hvan
  have hen_le : gagliardoEnergy p s Set.univ (T₀ u) ≤
      (Ccut + 2 * Iδ) * (∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω u) := by
    have hcut' : gagliardoEnergy p s Ω (fun y ↦ ψ₀ y * u y) ≤
        Ccut * (∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω u) := by
      calc gagliardoEnergy p s Ω (fun y ↦ ψ₀ y * u y)
          ≤ (2 : ℝ≥0∞) ^ p * (ENNReal.ofReal 1 ^ p * gagliardoEnergy p s Ω u +
              ((L₀ : ℝ≥0∞) ^ p * I₁ + ENNReal.ofReal (2 * 1) ^ p * I₂) *
                ∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume) := hcut_en
        _ = (2 : ℝ≥0∞) ^ p * (1 * gagliardoEnergy p s Ω u +
              ((L₀ : ℝ≥0∞) ^ p * I₁ + ENNReal.ofReal (2 * 1) ^ p * I₂) *
                ∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume) := by simp
        _ ≤ (2 : ℝ≥0∞) ^ p *
              (1 * (∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω u) +
              ((L₀ : ℝ≥0∞) ^ p * I₁ + ENNReal.ofReal (2 * 1) ^ p * I₂) *
                (∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω u)) := by
            gcongr <;> [exact le_add_self; exact le_self_add]
        _ = Ccut * (∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω u) := by
            simp only [Ccut]; ring
    calc gagliardoEnergy p s Set.univ (T₀ u)
        ≤ gagliardoEnergy p s Ω (fun y ↦ ψ₀ y * u y) +
            2 * Iδ * ∫⁻ y in Ω, ‖ψ₀ y * u y‖ₑ ^ p ∂volume := hind_en
      _ ≤ Ccut * (∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω u) +
            2 * Iδ * (∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω u) := by
          refine add_le_add hcut' ?_
          gcongr
          exact hmul_lp.trans le_self_add
      _ = (Ccut + 2 * Iδ) * (∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω u) := by ring
  exact ⟨hwsp_ind, hlp_le, hen_le⟩

private theorem chart_cutoff_piece_eqOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    {ψ : WithLp 2 (ℝ × E) → ℝ}
    (hchart : Ω.IsLipschitzChartWith L e φ a b)
    (hψ_sub : tsupport ψ ⊆ e ⁻¹' normalCylinder (a - 2 * L * b) b)
    (u : WithLp 2 (ℝ × E) → ℝ) :
    EqOn (fun y ↦ epigraphExtend φ hchart.lipschitzWith.continuous
      ((normalCylinder (E := E) a b).indicator fun z ↦ ψ (e.symm z) * u (e.symm z)) (e y))
      (fun y ↦ ψ y * u y) Ω := by
  classical
  intro y hyΩ
  dsimp only
  have hb_pos : 0 < b := ((Set.isLipschitzChartWith_iff ..).1 hchart).2.1
  by_cases hyC : e y ∈ normalCylinder a b
  · have hyE : e y ∈ (normalEpigraph ⟨φ, hchart.lipschitzWith.continuous⟩ :
        Set (WithLp 2 (ℝ × E))) :=
      (mem_normalEpigraph _ _).mpr ((hchart.mem_iff hyC).mp hyΩ)
    rw [epigraphExtend_eqOn _ _ _ hyE]
    simp only [indicator_of_mem hyC, e.symm_apply_apply]
  · have hψy : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
      hyC (normalCylinder_subset_of_two_mul_lt hb_pos (hψ_sub hmem))
    rw [hψy, zero_mul, epigraphExtend_apply, halfSpaceReflect_apply]
    split_ifs with hgt
    · simp only [graphFlattening_symm_apply, graphFlattening_apply,
        WithLp.toLp_fst, WithLp.toLp_snd, sub_add_cancel]
      have hback : WithLp.toLp 2 ((e y).fst, (e y).snd) = e y := WithLp.toLp_ofLp 2 (e y)
      rw [hback, indicator_of_notMem hyC]
    · have hrefl_eq :
          (graphFlattening φ hchart.lipschitzWith.continuous).symm
            (normalReflection E 0 (graphFlattening φ hchart.lipschitzWith.continuous (e y))) =
            WithLp.toLp 2 (2 * φ (e y).snd - (e y).fst, (e y).snd) := by
        simp only [graphFlattening_symm_apply, graphFlattening_apply, normalReflection_apply,
          WithLp.toLp_fst, WithLp.toLp_snd, mul_zero, zero_sub]
        congr 2; ring
      rw [hrefl_eq]
      set z' : WithLp 2 (ℝ × E) := WithLp.toLp 2 (2 * φ (e y).snd - (e y).fst, (e y).snd)
      by_cases hz' : z' ∈ normalCylinder a b
      · rw [indicator_of_mem hz']
        have hnot : z' ∉ normalCylinder (a - 2 * L * b) b := by
          intro hmem
          have hback := graphReflection_mem_normalCylinder' hchart.apply_zero hchart.lipschitzWith
            hmem
          have heq : WithLp.toLp 2 (2 * φ z'.snd - z'.fst, z'.snd) = e y := by
            apply (WithLp.ext_iff 2).2
            refine Prod.ext ?_ rfl
            simp [z']
          rw [heq] at hback
          exact hyC hback
        have hnot_sup : e.symm z' ∉ tsupport ψ := fun hmem ↦
          hnot (by simpa only [mem_preimage, e.apply_symm_apply] using hψ_sub hmem)
        rw [image_eq_zero_of_notMem_tsupport hnot_sup, zero_mul]
      · rw [indicator_of_notMem hz']

private theorem chart_cutoff_piece_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set (WithLp 2 (ℝ × E))} (hΩ : IsOpen Ω) {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    {ψ : WithLp 2 (ℝ × E) → ℝ}
    (hchart : Ω.IsLipschitzChartWith L e φ a b)
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_rg : range ψ ⊆ Icc 0 1)
    (hψ_cpt : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ e ⁻¹' normalCylinder (a - 2 * L * b) b)
    {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1) :
    let Tx : (WithLp 2 (ℝ × E) → ℝ) →ₗ[ℝ] (WithLp 2 (ℝ × E) → ℝ) :=
      { toFun := fun u y ↦ epigraphExtend φ hchart.lipschitzWith.continuous
          ((normalCylinder (E := E) a b).indicator fun z ↦ ψ (e.symm z) * u (e.symm z)) (e y)
        map_add' := fun u v ↦ by
          ext y
          have heq :
              (normalCylinder (E := E) a b).indicator
                (fun z ↦ ψ (e.symm z) * (u + v) (e.symm z)) =
              (normalCylinder (E := E) a b).indicator (fun z ↦ ψ (e.symm z) * u (e.symm z)) +
              (normalCylinder (E := E) a b).indicator (fun z ↦ ψ (e.symm z) * v (e.symm z)) := by
            ext z; by_cases hz : z ∈ normalCylinder a b <;> simp [indicator, hz, mul_add]
          rw [heq, map_add]; rfl
        map_smul' := fun c u ↦ by
          ext y
          have heq :
              (normalCylinder (E := E) a b).indicator
                (fun z ↦ ψ (e.symm z) * (c • u) (e.symm z)) =
              c • (normalCylinder (E := E) a b).indicator
                (fun z ↦ ψ (e.symm z) * u (e.symm z)) := by
            ext z; by_cases hz : z ∈ normalCylinder a b <;> simp [indicator, hz]; ring
          rw [heq, map_smul]; rfl }
    ∃ (Alp Aen : ℝ≥0∞), Alp ≠ ⊤ ∧ Aen ≠ ⊤ ∧
      ∀ u : WithLp 2 (ℝ × E) → ℝ, MemWsp p s Ω u →
        MemWsp p s Set.univ (Tx u) ∧
        ∫⁻ y : WithLp 2 (ℝ × E), ‖Tx u y‖ₑ ^ p ∂volume ≤ Alp * ∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume ∧
        gagliardoEnergy p s Set.univ (Tx u) ≤
          Aen * (∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω u) := by
  classical
  intro Tx
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hexp : 0 ≤ (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + p * s := by positivity
  have hΩ_m : MeasurableSet Ω := hΩ.measurableSet
  have hNontriv : Nontrivial (WithLp 2 (ℝ × E)) :=
    ⟨⟨WithLp.toLp 2 (0, 0), WithLp.toLp 2 (1, 0), by
      intro h; have := congrArg WithLp.fst h; norm_num at this⟩⟩
  have hφ_lip : LipschitzWith L φ := hchart.lipschitzWith
  have hb_pos : 0 < b := ((Set.isLipschitzChartWith_iff ..).1 hchart).2.1
  have hψ_M : ∀ y ∈ Ω, |ψ y| ≤ 1 := fun y _ ↦ by
    have hy := hψ_rg ⟨y, rfl⟩
    rw [abs_of_nonneg hy.1]
    exact hy.2
  obtain ⟨Lψ, hLψ_lip⟩ := exists_lipschitzWith_of_contDiff_hasCompactSupport hψ_cd hψ_cpt
  have hcomp : IsCompact (e '' tsupport ψ) := hψ_cpt.isCompact.image e.continuous
  have hclosed : IsClosed (normalCylinder (E := E) a b)ᶜ :=
    (isOpen_normalCylinder _ _).isClosed_compl
  have hsub : e '' tsupport ψ ⊆ normalCylinder a b := by
    rintro z ⟨y, hy, rfl⟩
    exact normalCylinder_subset_of_two_mul_lt hb_pos (hψ_sub hy)
  obtain ⟨δ, hδ_pos, hδ_dist⟩ := exists_pos_forall_le_dist_of_isCompact_isClosed
    hcomp hclosed (disjoint_compl_right_iff_subset.mpr hsub)
  let C_x := normalCylinder (E := E) a b
  let Epi_x : Set (WithLp 2 (ℝ × E)) := normalEpigraph ⟨φ, hφ_lip.continuous⟩
  let U_x : Set (WithLp 2 (ℝ × E)) := Epi_x ∩ C_x
  let Ω_x : Set (WithLp 2 (ℝ × E)) := Ω ∩ e ⁻¹' C_x
  have hEpi_m : MeasurableSet Epi_x :=
    (normalEpigraph ⟨φ, hφ_lip.continuous⟩).isOpen.measurableSet
  have hU_m : MeasurableSet U_x :=
    ((normalEpigraph ⟨φ, hφ_lip.continuous⟩).isOpen.inter
      (isOpen_normalCylinder _ _)).measurableSet
  have hΩx_m : MeasurableSet Ω_x :=
    (hΩ.inter ((isOpen_normalCylinder _ _).preimage e.continuous)).measurableSet
  have hKx_m : MeasurableSet (U_x ∩ (e '' tsupport ψ)) :=
    hU_m.inter hcomp.isClosed.measurableSet
  have him_Ωx : e '' Ω_x = U_x := by
    ext z
    simp only [Ω_x, U_x, Epi_x, C_x, mem_image, mem_inter_iff, mem_preimage, SetLike.mem_coe,
      mem_normalEpigraph]
    constructor
    · rintro ⟨y, ⟨hyΩ, hyC⟩, rfl⟩
      exact ⟨(hchart.mem_iff hyC).mp hyΩ, hyC⟩
    · rintro ⟨hzE, hzC⟩
      exact ⟨e.symm z, ⟨(hchart.symm_mem_iff hzC).mpr hzE, by simpa using hzC⟩,
        e.apply_symm_apply z⟩
  let I₁ : ℝ≥0∞ := ∫⁻ h in closedBall (0 : WithLp 2 (ℝ × E)) 1,
    ‖h‖ₑ ^ (p - ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + p * s)) ∂volume
  let I₂ : ℝ≥0∞ := ∫⁻ h in (closedBall (0 : WithLp 2 (ℝ × E)) 1)ᶜ,
    ‖h‖ₑ ^ (-((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + p * s)) ∂volume
  let Iδ : ℝ≥0∞ := ∫⁻ h in (closedBall (0 : WithLp 2 (ℝ × E)) (δ / 2))ᶜ,
    ‖h‖ₑ ^ (-((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + p * s)) ∂volume
  have hI₁ : I₁ < ⊤ := setLIntegral_closedBall_enorm_rpow_lt_top hp0 hs1 zero_le_one
  have hI₂ : I₂ < ⊤ := setLIntegral_compl_closedBall_enorm_rpow_lt_top (mul_pos hp0 hs0) one_pos
  have hIδ : Iδ < ⊤ :=
    setLIntegral_compl_closedBall_enorm_rpow_lt_top (mul_pos hp0 hs0) (half_pos hδ_pos)
  have hc2 : (2 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le (by norm_num)
  have hcL : (Lψ : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.coe_ne_top
  have hc2_1 : ENNReal.ofReal (2 * 1) ^ p ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
  let Ccut : ℝ≥0∞ :=
    (2 : ℝ≥0∞) ^ p * (1 + ((Lψ : ℝ≥0∞) ^ p * I₁ + ENNReal.ofReal (2 * 1) ^ p * I₂))
  have hCcut : Ccut ≠ ⊤ := ENNReal.mul_ne_top hc2 (ENNReal.add_ne_top.mpr
    ⟨ENNReal.one_ne_top, ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top hcL hI₁.ne, ENNReal.mul_ne_top hc2_1 hI₂.ne⟩⟩)
  let Cext : ℝ≥0∞ := 4 * ((1 + (L : ℝ≥0∞)) ^
    ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + p * s)) ^ 2
  have hCext : Cext ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_lt_top.ne
    (ENNReal.pow_ne_top (ENNReal.rpow_ne_top_of_nonneg hexp
      (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.coe_ne_top⟩)))
  let Aen : ℝ≥0∞ := Cext * (Ccut + 2 * Iδ)
  have hAen : Aen ≠ ⊤ := ENNReal.mul_ne_top hCext
    (ENNReal.add_ne_top.mpr ⟨hCcut, ENNReal.mul_ne_top ENNReal.ofNat_lt_top.ne hIδ.ne⟩)
  refine ⟨2, Aen, ENNReal.ofNat_lt_top.ne, hAen, fun u hu ↦ ?_⟩
  let vx : WithLp 2 (ℝ × E) → ℝ := fun y ↦ ψ y * u y
  let locu : WithLp 2 (ℝ × E) → ℝ := C_x.indicator fun z ↦ ψ (e.symm z) * u (e.symm z)
  have hmul_wsp : MemWsp p s Ω vx :=
    memWsp_mul_lipschitz hp hs0 hs1 hΩ_m hψ_M hLψ_lip.lipschitzOnWith hu
  have hΩx_wsp : MemWsp p s Ω_x vx := hmul_wsp.mono inter_subset_left
  have hmp_e : MeasurePreserving e.toHomeomorph volume volume := by
    simpa only [AffineIsometryEquiv.coe_toHomeomorph] using e.measurePreserving
  have hmp_esymm : MeasurePreserving e.symm.toHomeomorph volume volume := by
    simpa only [AffineIsometryEquiv.coe_toHomeomorph] using e.symm.measurePreserving
  have hlip_e : LipschitzWith 1 e.toHomeomorph := by
    simpa only [AffineIsometryEquiv.coe_toHomeomorph] using e.lipschitzWith
  have hlip_esymm : LipschitzWith 1 e.toHomeomorph.symm := by
    simpa only [AffineIsometryEquiv.coe_symm_toHomeomorph] using e.symm.lipschitzWith
  have hlip_esymm2 : LipschitzWith 1 e.symm.toHomeomorph.symm := by
    simpa only [AffineIsometryEquiv.coe_symm_toHomeomorph, e.symm_symm] using e.lipschitzWith
  have him_e : e.toHomeomorph '' Ω_x = U_x := by
    simpa only [AffineIsometryEquiv.coe_toHomeomorph] using him_Ωx
  have hcomp_e : vx ∘ e.toHomeomorph.symm = vx ∘ e.symm := by
    ext z; simp only [Function.comp_apply, AffineIsometryEquiv.coe_symm_toHomeomorph]
  have hU_wsp : MemWsp p s U_x (vx ∘ e.symm) := by
    rw [← him_e, ← hcomp_e]
    exact memWsp_comp_measurePreserving hmp_e rfl hlip_esymm hp0 hexp hΩx_m hΩx_wsp
  have hdist_K : ∀ z ∈ (U_x ∩ (e '' tsupport ψ)), ∀ w ∈ Epi_x \ U_x, δ ≤ dist z w :=
    fun z hz w hw ↦ hδ_dist z hz.2 w (fun hC ↦ hw.2 ⟨hw.1, hC⟩)
  have hvan_K : ∀ z ∈ U_x, z ∉ (U_x ∩ (e '' tsupport ψ)) → (vx ∘ e.symm) z = 0 := by
    intro z hz hnot
    have hnot_im : e.symm z ∉ tsupport ψ := fun hmem ↦
      hnot ⟨hz, ⟨e.symm z, hmem, e.apply_symm_apply z⟩⟩
    simp [vx, image_eq_zero_of_notMem_tsupport hnot_im]
  have hEpi_ind_wsp : MemWsp p s Epi_x (U_x.indicator (vx ∘ e.symm)) :=
    memWsp_indicator_of_subset_of_dist_pos hp0 hs0 hδ_pos hU_m hEpi_m hKx_m inter_subset_left
      hdist_K hU_wsp hvan_K
  have hloc_eq : U_x.indicator (vx ∘ e.symm) =ᵐ[volume.restrict Epi_x] locu := by
    filter_upwards [ae_restrict_mem hEpi_m] with z hz
    by_cases hzC : z ∈ C_x
    · simp [U_x, hz, hzC, locu, vx]
    · simp [U_x, hzC, locu]
  have hEpi_wsp : MemWsp p s Epi_x locu := hEpi_ind_wsp.congr_ae hloc_eq
  have hext_wsp : MemWsp p s Set.univ (epigraphExtend φ hφ_lip.continuous locu) :=
    memWsp_epigraphExtend hφ_lip hp0 hs0 hEpi_wsp
  have hTx_eq : Tx u = fun y ↦ epigraphExtend φ hφ_lip.continuous locu (e y) := rfl
  have hTx_wsp : MemWsp p s Set.univ (Tx u) := by
    have h := memWsp_comp_measurePreserving hmp_esymm rfl hlip_esymm2 hp0 hexp
      MeasurableSet.univ hext_wsp
    rw [Set.image_univ, e.symm.toHomeomorph.surjective.range_eq] at h
    simp only [Function.comp_def, AffineIsometryEquiv.coe_symm_toHomeomorph, e.symm_symm] at h
    exact hTx_eq.symm ▸ h
  have hmul_lp : ∫⁻ y in Ω, ‖vx y‖ₑ ^ p ∂volume ≤ ∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume :=
    lintegral_enorm_mul_le_of_abs_le_one hΩ_m hψ_M hp0 u
  have hU_lp : ∫⁻ z in U_x, ‖vx (e.symm z)‖ₑ ^ p ∂volume ≤ ∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume := by
    rw [← him_e]
    have htr := lintegral_enorm_comp_measurePreserving hmp_e hΩx_m p vx
    simp only [AffineIsometryEquiv.coe_symm_toHomeomorph] at htr
    rw [htr]
    exact (lintegral_mono_set inter_subset_left).trans hmul_lp
  have hTx_lp : ∫⁻ y : WithLp 2 (ℝ × E), ‖Tx u y‖ₑ ^ p ∂volume ≤
      2 * ∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume := by
    have h1 : ∫⁻ y : WithLp 2 (ℝ × E), ‖Tx u y‖ₑ ^ p ∂volume =
        ∫⁻ z : WithLp 2 (ℝ × E), ‖epigraphExtend φ hφ_lip.continuous locu z‖ₑ ^ p ∂volume := by
      rw [hTx_eq, ← Measure.restrict_univ (μ := (volume : Measure (WithLp 2 (ℝ × E))))]
      have h := lintegral_enorm_comp_measurePreserving hmp_esymm
        MeasurableSet.univ p (epigraphExtend φ hφ_lip.continuous locu)
      rw [Set.image_univ, e.symm.toHomeomorph.surjective.range_eq] at h
      simpa only [AffineIsometryEquiv.coe_symm_toHomeomorph, e.symm_symm] using h
    rw [h1, lintegral_enorm_epigraphExtend_rpow,
      ← lintegral_congr_ae (hloc_eq.mono fun z hz ↦ congrArg (fun r : ℝ ↦ ‖r‖ₑ ^ p) hz)]
    have hEpi_lp : ∫⁻ z in Epi_x, ‖U_x.indicator (vx ∘ e.symm) z‖ₑ ^ p ∂volume =
        ∫⁻ z in U_x, ‖vx (e.symm z)‖ₑ ^ p ∂volume := by
      rw [← lintegral_indicator hEpi_m, ← lintegral_indicator hU_m]
      refine lintegral_congr fun z ↦ ?_
      by_cases hzU : z ∈ U_x
      · simp [indicator_of_mem hzU, indicator_of_mem hzU.1]
      · by_cases hzE : z ∈ Epi_x <;> simp [indicator_of_notMem hzU, hzE,
          ENNReal.zero_rpow_of_pos hp0]
    rw [hEpi_lp]
    gcongr
  obtain ⟨_, _, hcut_en⟩ := gagliardoEnergy_mul_lipschitz_le hp hs0 hs1 zero_lt_one hΩ_m
    hψ_M hLψ_lip.lipschitzOnWith hu.memLp.aestronglyMeasurable.aemeasurable
  have hcut' : gagliardoEnergy p s Ω vx ≤
      Ccut * (∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω u) := by
    calc gagliardoEnergy p s Ω vx
        ≤ (2 : ℝ≥0∞) ^ p * (ENNReal.ofReal 1 ^ p * gagliardoEnergy p s Ω u +
            ((Lψ : ℝ≥0∞) ^ p * I₁ + ENNReal.ofReal (2 * 1) ^ p * I₂) *
              ∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume) := hcut_en
      _ = (2 : ℝ≥0∞) ^ p * (1 * gagliardoEnergy p s Ω u +
            ((Lψ : ℝ≥0∞) ^ p * I₁ + ENNReal.ofReal (2 * 1) ^ p * I₂) *
              ∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume) := by simp
      _ ≤ (2 : ℝ≥0∞) ^ p *
            (1 * (∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω u) +
            ((Lψ : ℝ≥0∞) ^ p * I₁ + ENNReal.ofReal (2 * 1) ^ p * I₂) *
              (∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω u)) := by
          gcongr <;> [exact le_add_self; exact le_self_add]
      _ = Ccut * (∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω u) := by
          simp only [Ccut]; ring
  have hU_en : gagliardoEnergy p s U_x (vx ∘ e.symm) ≤
      Ccut * (∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω u) := by
    rw [← him_e, ← hcomp_e]
    have htr := gagliardoEnergy_comp_measurePreserving_le hmp_e rfl hlip_esymm
      hp0 hexp hΩx_m vx
    simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at htr
    exact htr.trans ((gagliardoEnergy_mono inter_subset_left vx).trans hcut')
  obtain ⟨_, hEpi_ind_en⟩ := gagliardoEnergy_indicator_le_of_subset_of_dist_pos hp0 hs0 hδ_pos
    hU_m hEpi_m hKx_m inter_subset_left hdist_K
    hU_wsp.memLp.aestronglyMeasurable.aemeasurable hvan_K
  have hEpi_en : gagliardoEnergy p s Epi_x locu ≤
      (Ccut + 2 * Iδ) * (∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω u) := by
    rw [← gagliardoEnergy_congr_ae hloc_eq]
    calc gagliardoEnergy p s Epi_x (U_x.indicator (vx ∘ e.symm))
        ≤ gagliardoEnergy p s U_x (vx ∘ e.symm) +
            2 * Iδ * ∫⁻ z in U_x, ‖vx (e.symm z)‖ₑ ^ p ∂volume := hEpi_ind_en
      _ ≤ Ccut * (∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω u) +
            2 * Iδ * (∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω u) := by
          refine add_le_add hU_en ?_
          gcongr
          exact hU_lp.trans le_self_add
      _ = (Ccut + 2 * Iδ) * (∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω u) := by ring
  have hTx_en : gagliardoEnergy p s Set.univ (Tx u) ≤
      Aen * (∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω u) := by
    have h1 := gagliardoEnergy_comp_measurePreserving_le hmp_esymm rfl
      hlip_esymm2 hp0 hexp MeasurableSet.univ (epigraphExtend φ hφ_lip.continuous locu)
    rw [Set.image_univ, e.symm.toHomeomorph.surjective.range_eq] at h1
    simp only [Function.comp_def, AffineIsometryEquiv.coe_symm_toHomeomorph, e.symm_symm,
      ENNReal.coe_one, ENNReal.one_rpow, one_mul] at h1
    rw [← hTx_eq] at h1
    have h2 := gagliardoEnergy_epigraphExtend_le hφ_lip hp0 hexp
      hEpi_wsp.memLp.aestronglyMeasurable.aemeasurable
    calc gagliardoEnergy p s Set.univ (Tx u)
        ≤ gagliardoEnergy p s Set.univ (epigraphExtend φ hφ_lip.continuous locu) := h1
      _ ≤ Cext * gagliardoEnergy p s Epi_x locu := h2
      _ ≤ Cext * ((Ccut + 2 * Iδ) *
            (∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω u)) := by gcongr
      _ = Aen * (∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω u) := by
          simp only [Aen]; ring
  exact ⟨hTx_wsp, hTx_lp, hTx_en⟩

end Helpers

/-! ### 1. Bounded Lipschitz-Domain Extension Theorems -/

section LipschitzDomainExtension

/-- **Fractional Sobolev extension theorem with decoupled `L^p` control**:
for any bounded Lipschitz domain `Ω ⊆ WithLp 2 (ℝ × E)`, `1 ≤ p < ∞`, and `0 < s < 1`, there
exist a linear extension operator `T` and constants `Clp, C > 0` such that every `u ∈ W^{s,p}(Ω)`
extends pointwise on `Ω` to `T u ∈ W^{s,p}(WithLp 2 (ℝ × E))` with
`∫⁻ y, ‖T u y‖ₑ ^ p ≤ ENNReal.ofReal Clp * ∫⁻ y in Ω, ‖u y‖ₑ ^ p` and
`‖T u‖_{W^{s,p}} ≤ C ‖u‖_{W^{s,p}(Ω)}`. -/
theorem exists_wsp_extension_with_lp_of_isLipschitzDomainWith {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : Ω.IsLipschitzDomainWith L) (hb : Bornology.IsBounded Ω)
    {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ (T : (WithLp 2 (ℝ × E) → ℝ) →ₗ[ℝ] (WithLp 2 (ℝ × E) → ℝ)) (Clp C : ℝ),
      0 < Clp ∧ 0 < C ∧ ∀ u : WithLp 2 (ℝ × E) → ℝ, MemWsp p s Ω u →
        MemWsp p s Set.univ (T u) ∧ EqOn (T u) u Ω ∧
          (∫⁻ y : WithLp 2 (ℝ × E), ‖T u y‖ₑ ^ p ∂volume ≤
            ENNReal.ofReal Clp * ∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume) ∧
          wspNorm p s Set.univ (T u) ≤ C * wspNorm p s Ω u := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hΩ_open : IsOpen Ω := ((Set.isLipschitzDomainWith_iff ..).1 hΩ).1
  have hNontriv : Nontrivial (WithLp 2 (ℝ × E)) :=
    ⟨⟨WithLp.toLp 2 (0, 0), WithLp.toLp 2 (1, 0), by
      intro h; have := congrArg WithLp.fst h; norm_num at this⟩⟩
  obtain ⟨t, e, φ, a, b, ψ₀, ψ, hchart, ⟨hψ₀_cd, hψ₀_rg, hψ₀_cpt, hψ₀_sub⟩,
    hψ_prop, hsum_one⟩ := hΩ.exists_contDiff_partitionOfUnity hb
  let T₀ : (WithLp 2 (ℝ × E) → ℝ) →ₗ[ℝ] (WithLp 2 (ℝ × E) → ℝ) :=
    { toFun := fun u y ↦ Ω.indicator (fun z ↦ ψ₀ z * u z) y
      map_add' := fun u v ↦ by
        ext y; by_cases hy : y ∈ Ω <;> simp [indicator, hy, mul_add]
      map_smul' := fun c u ↦ by
        ext y; by_cases hy : y ∈ Ω <;> simp [indicator, hy]; ring }
  let Tx : t → (WithLp 2 (ℝ × E) → ℝ) →ₗ[ℝ] (WithLp 2 (ℝ × E) → ℝ) := fun x ↦
    { toFun := fun u y ↦ epigraphExtend (φ x.1)
        (hchart x.1 x.2).2.2.1.lipschitzWith.continuous
        ((normalCylinder (E := E) (a x.1) (b x.1)).indicator
          fun z ↦ ψ x.1 ((e x.1).symm z) * u ((e x.1).symm z)) (e x.1 y)
      map_add' := fun u v ↦ by
        ext y
        have heq :
            (normalCylinder (E := E) (a x.1) (b x.1)).indicator
              (fun z ↦ ψ x.1 ((e x.1).symm z) * (u + v) ((e x.1).symm z)) =
            (normalCylinder (E := E) (a x.1) (b x.1)).indicator
              (fun z ↦ ψ x.1 ((e x.1).symm z) * u ((e x.1).symm z)) +
            (normalCylinder (E := E) (a x.1) (b x.1)).indicator
              (fun z ↦ ψ x.1 ((e x.1).symm z) * v ((e x.1).symm z)) := by
          ext z; by_cases hz : z ∈ normalCylinder (a x.1) (b x.1) <;> simp [indicator, hz, mul_add]
        rw [heq, map_add]; rfl
      map_smul' := fun c u ↦ by
        ext y
        have heq :
            (normalCylinder (E := E) (a x.1) (b x.1)).indicator
              (fun z ↦ ψ x.1 ((e x.1).symm z) * (c • u) ((e x.1).symm z)) =
            c • (normalCylinder (E := E) (a x.1) (b x.1)).indicator
              (fun z ↦ ψ x.1 ((e x.1).symm z) * u ((e x.1).symm z)) := by
          ext z; by_cases hz : z ∈ normalCylinder (a x.1) (b x.1) <;> simp [indicator, hz]; ring
        rw [heq, map_smul]; rfl }
  let piece : Option t → (WithLp 2 (ℝ × E) → ℝ) →ₗ[ℝ] (WithLp 2 (ℝ × E) → ℝ) :=
    Option.elim' T₀ Tx
  let T : (WithLp 2 (ℝ × E) → ℝ) →ₗ[ℝ] (WithLp 2 (ℝ × E) → ℝ) :=
    ∑ i : Option t, piece i
  have hpiece_bd : ∀ i : Option t, ∃ (Alp Aen : ℝ≥0∞), Alp ≠ ⊤ ∧ Aen ≠ ⊤ ∧
      ∀ u : WithLp 2 (ℝ × E) → ℝ, MemWsp p s Ω u →
        MemWsp p s Set.univ (piece i u) ∧
        ∫⁻ y : WithLp 2 (ℝ × E), ‖piece i u y‖ₑ ^ p ∂volume ≤
          Alp * ∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume ∧
        gagliardoEnergy p s Set.univ (piece i u) ≤
          Aen * (∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω u) := by
    rintro (_ | x)
    · exact interior_cutoff_piece_bound hΩ_open hψ₀_cd hψ₀_rg hψ₀_cpt hψ₀_sub hp hs0 hs1
    · exact chart_cutoff_piece_bound hΩ_open (hchart x.1 x.2).2.2.1 (hψ_prop x.1 x.2).1
        (hψ_prop x.1 x.2).2.1 (hψ_prop x.1 x.2).2.2.1 (hψ_prop x.1 x.2).2.2.2 hp hs0 hs1
  choose Alp Aen hAlp_top hAen_top hpiece_spec using hpiece_bd
  let Ksum : ℝ≥0∞ := (Fintype.card (Option t) : ℝ≥0∞) ^ p
  have hKsum_top : Ksum ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.natCast_ne_top _)
  let sumAlp : ℝ≥0∞ := ∑ i : Option t, Alp i
  let sumAen : ℝ≥0∞ := ∑ i : Option t, Aen i
  have hsumAlp : sumAlp ≠ ⊤ := ENNReal.sum_ne_top.mpr fun i _ ↦ hAlp_top i
  have hsumAen : sumAen ≠ ⊤ := ENNReal.sum_ne_top.mpr fun i _ ↦ hAen_top i
  have hClp_top : Ksum * sumAlp ≠ ⊤ := ENNReal.mul_ne_top hKsum_top hsumAlp
  let Clp : ℝ := (Ksum * sumAlp).toReal + 1
  have hClp_pos : 0 < Clp := by linarith [ENNReal.toReal_nonneg (a := Ksum * sumAlp)]
  let Ctot : ℝ≥0∞ := Ksum * (sumAlp + sumAen)
  have hCtot : Ctot ≠ ⊤ := ENNReal.mul_ne_top hKsum_top (ENNReal.add_ne_top.mpr ⟨hsumAlp, hsumAen⟩)
  let C : ℝ := (Ctot.toReal + 1) ^ (1 / p)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (by linarith [ENNReal.toReal_nonneg (a := Ctot)]) _
  refine ⟨T, Clp, C, hClp_pos, hC_pos, fun u hu ↦ ?_⟩
  have hT_eval : ∀ y : WithLp 2 (ℝ × E), T u y = ∑ i : Option t, piece i u y := fun y ↦ by
    simp only [T, LinearMap.coe_sum, Finset.sum_apply]
  have hwsp_pieces : ∀ i : Option t, MemWsp p s Set.univ (piece i u) :=
    fun i ↦ (hpiece_spec i u hu).1
  have hT_wsp : MemWsp p s Set.univ (T u) := by
    have hsum := memWsp_finset_sum (Finset.univ : Finset (Option t)) hp Set.univ
      (fun i ↦ piece i u) (fun i _ ↦ hwsp_pieces i)
    rwa [show (fun y ↦ ∑ i : Option t, piece i u y) = T u from (funext hT_eval).symm] at hsum
  have hT_eqOn : EqOn (T u) u Ω := by
    intro y hyΩ
    rw [hT_eval, Fintype.sum_option]
    have h0 : piece none u y = ψ₀ y * u y := by
      simp [piece, T₀, indicator_of_mem hyΩ]
    have hx : ∀ x : t, piece (some x) u y = ψ x.1 y * u y := fun x ↦
      chart_cutoff_piece_eqOn (hchart x.1 x.2).2.2.1 (hψ_prop x.1 x.2).2.2.2 u hyΩ
    rw [h0, Finset.sum_congr rfl fun x _ ↦ hx x, Finset.sum_coe_sort t (fun x ↦ ψ x y * u y),
      ← Finset.sum_mul, ← add_mul, hsum_one y (subset_closure hyΩ), one_mul]
  let E_u : ℝ≥0∞ := ∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume + gagliardoEnergy p s Ω u
  have hEu_top : E_u ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨lintegral_enorm_rpow_ne_top_of_memLp hp0 hu.memLp,
      hu.gagliardoEnergy_ne_top⟩
  have hT_lp_raw : ∫⁻ y : WithLp 2 (ℝ × E), ‖T u y‖ₑ ^ p ∂volume ≤
      Ksum * sumAlp * ∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume := by
    have h1 := lintegral_enorm_finset_sum_le (Finset.univ : Finset (Option t)) hp0
      (fun i ↦ piece i u) (fun i _ ↦ (hwsp_pieces i).memLp.aestronglyMeasurable.aemeasurable)
    have h2 : (Finset.univ : Finset (Option t)).card = Fintype.card (Option t) := Finset.card_univ
    rw [Measure.restrict_univ, h2] at h1
    have h3 : ∑ i : Option t, ∫⁻ y : WithLp 2 (ℝ × E), ‖piece i u y‖ₑ ^ p ∂volume ≤
        sumAlp * ∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ (hpiece_spec i u hu).2.1
    calc ∫⁻ y : WithLp 2 (ℝ × E), ‖T u y‖ₑ ^ p ∂volume
        = ∫⁻ y : WithLp 2 (ℝ × E), ‖∑ i : Option t, piece i u y‖ₑ ^ p ∂volume :=
          lintegral_congr fun y ↦ by rw [hT_eval]
      _ ≤ Ksum * ∑ i : Option t, ∫⁻ y : WithLp 2 (ℝ × E), ‖piece i u y‖ₑ ^ p ∂volume := h1
      _ ≤ Ksum * (sumAlp * ∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume) := by gcongr
      _ = Ksum * sumAlp * ∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume := by ring
  have hT_lp : ∫⁻ y : WithLp 2 (ℝ × E), ‖T u y‖ₑ ^ p ∂volume ≤
      ENNReal.ofReal Clp * ∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume := by
    have hClp_le : Ksum * sumAlp ≤ ENNReal.ofReal Clp := by
      nth_rw 1 [← ENNReal.ofReal_toReal hClp_top]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact hT_lp_raw.trans (by gcongr)
  have hT_en : gagliardoEnergy p s Set.univ (T u) ≤ Ksum * sumAen * E_u := by
    have h1 := gagliardoEnergy_finset_sum_le (Finset.univ : Finset (Option t)) hp0 (s := s)
      Set.univ (fun i ↦ piece i u)
      (fun i _ ↦ (hwsp_pieces i).memLp.aestronglyMeasurable.aemeasurable)
    have h2 : (Finset.univ : Finset (Option t)).card = Fintype.card (Option t) := Finset.card_univ
    rw [h2] at h1
    have h3 : ∑ i : Option t, gagliardoEnergy p s Set.univ (piece i u) ≤ sumAen * E_u := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ (hpiece_spec i u hu).2.2
    calc gagliardoEnergy p s Set.univ (T u)
        = gagliardoEnergy p s Set.univ (fun y ↦ ∑ i : Option t, piece i u y) := by
          refine gagliardoEnergy_congr_ae (Filter.Eventually.of_forall fun y ↦ hT_eval y)
      _ ≤ Ksum * ∑ i : Option t, gagliardoEnergy p s Set.univ (piece i u) := h1
      _ ≤ Ksum * (sumAen * E_u) := by gcongr
      _ = Ksum * sumAen * E_u := by ring
  have htot : (∫⁻ y in Set.univ, ‖T u y‖ₑ ^ p ∂volume + gagliardoEnergy p s Set.univ (T u)) ≤
      ENNReal.ofReal (Ctot.toReal + 1) * E_u := by
    have hCtot_le : Ctot ≤ ENNReal.ofReal (Ctot.toReal + 1) := by
      nth_rw 1 [← ENNReal.ofReal_toReal hCtot]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hT_lp_Eu : ∫⁻ y in Set.univ, ‖T u y‖ₑ ^ p ∂volume ≤ Ksum * sumAlp * E_u := by
      rw [Measure.restrict_univ]
      exact hT_lp_raw.trans (by gcongr; exact le_self_add)
    calc (∫⁻ y in Set.univ, ‖T u y‖ₑ ^ p ∂volume + gagliardoEnergy p s Set.univ (T u))
        ≤ Ksum * sumAlp * E_u + Ksum * sumAen * E_u := add_le_add hT_lp_Eu hT_en
      _ = Ctot * E_u := by simp only [Ctot]; ring
      _ ≤ ENNReal.ofReal (Ctot.toReal + 1) * E_u := by gcongr
  have hnorm_le : wspNorm p s Set.univ (T u) ≤ C * wspNorm p s Ω u := by
    have hfin : ENNReal.ofReal (Ctot.toReal + 1) * E_u ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEu_top
    rw [wspNorm_def, wspNorm_def]
    calc (∫⁻ y in Set.univ, ‖T u y‖ₑ ^ p ∂volume + gagliardoEnergy p s Set.univ (T u)).toReal ^
          (1 / p)
        ≤ (ENNReal.ofReal (Ctot.toReal + 1) * E_u).toReal ^ (1 / p) :=
          Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hfin htot)
            (one_div_pos.mpr hp0).le
      _ = C * E_u.toReal ^ (1 / p) := by
          rw [ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (by linarith [ENNReal.toReal_nonneg (a := Ctot)]),
            Real.mul_rpow (by linarith [ENNReal.toReal_nonneg (a := Ctot)]) ENNReal.toReal_nonneg]
  exact ⟨hT_wsp, hT_eqOn, hT_lp, hnorm_le⟩

/-- **Fractional Sobolev extension theorem on bounded Lipschitz domains (`W^{s,p}(Ω) → W^{s,p}`)**:
for any bounded Lipschitz domain `Ω ⊆ WithLp 2 (ℝ × E)`, `1 ≤ p < ∞`, and `0 < s < 1`, there
exists a linear extension operator `T` and `C > 0` such that every `u ∈ W^{s,p}(Ω)` extends
pointwise on `Ω` to `T u ∈ W^{s,p}(WithLp 2 (ℝ × E))` with
`‖T u‖_{W^{s,p}} ≤ C ‖u‖_{W^{s,p}(Ω)}`. -/
theorem exists_wsp_extension_of_isLipschitzDomainWith {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : Ω.IsLipschitzDomainWith L) (hb : Bornology.IsBounded Ω)
    {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ (T : (WithLp 2 (ℝ × E) → ℝ) →ₗ[ℝ] (WithLp 2 (ℝ × E) → ℝ)) (C : ℝ),
      0 < C ∧ ∀ u : WithLp 2 (ℝ × E) → ℝ, MemWsp p s Ω u →
        MemWsp p s Set.univ (T u) ∧ EqOn (T u) u Ω ∧
          wspNorm p s Set.univ (T u) ≤ C * wspNorm p s Ω u := by
  obtain ⟨T, _, C, _, hC_pos, hspec⟩ :=
    exists_wsp_extension_with_lp_of_isLipschitzDomainWith hΩ hb hp hs0 hs1
  exact ⟨T, C, hC_pos, fun u hu ↦
    let ⟨h1, h2, _, h4⟩ := hspec u hu
    ⟨h1, h2, h4⟩⟩

private theorem wspNorm_comp_measurePreserving_le_of_isometry {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    (g : E₁ ≃ᵃⁱ[ℝ] E₂) {p s : ℝ} (hp : 0 < p) (hexp : 0 ≤ (Module.finrank ℝ E₁ : ℝ) + p * s)
    {S : Set E₁} (hS : MeasurableSet S) {u : E₁ → ℝ} (hu : MemWsp p s S u) :
    wspNorm p s (g '' S) (u ∘ g.symm) ≤ wspNorm p s S u := by
  have hdim : Module.finrank ℝ E₁ = Module.finrank ℝ E₂ :=
    g.linearIsometryEquiv.toLinearEquiv.finrank_eq
  have hmp : MeasurePreserving g.toHomeomorph volume volume := by
    simpa only [AffineIsometryEquiv.coe_toHomeomorph] using g.measurePreserving
  have hlip : LipschitzWith 1 g.toHomeomorph.symm := by
    simpa only [AffineIsometryEquiv.coe_symm_toHomeomorph] using g.symm.lipschitzWith
  have hlp : ∫⁻ y in g '' S, ‖u (g.symm y)‖ₑ ^ p ∂volume = ∫⁻ x in S, ‖u x‖ₑ ^ p ∂volume := by
    have h := lintegral_enorm_comp_measurePreserving hmp hS p u
    simpa only [AffineIsometryEquiv.coe_toHomeomorph,
      AffineIsometryEquiv.coe_symm_toHomeomorph] using h
  have hen : gagliardoEnergy p s (g '' S) (u ∘ g.symm) ≤ gagliardoEnergy p s S u := by
    have h := gagliardoEnergy_comp_measurePreserving_le hmp hdim hlip hp hexp hS u
    simpa only [Function.comp_def, AffineIsometryEquiv.coe_toHomeomorph,
      AffineIsometryEquiv.coe_symm_toHomeomorph, ENNReal.coe_one,
      ENNReal.one_rpow, one_mul] using h
  have hfin : ∫⁻ x in S, ‖u x‖ₑ ^ p ∂volume + gagliardoEnergy p s S u ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨lintegral_enorm_rpow_ne_top_of_memLp hp hu.memLp,
      hu.gagliardoEnergy_ne_top⟩
  rw [wspNorm_def, wspNorm_def]
  refine Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hfin ?_)
    (one_div_pos.mpr hp).le
  change ∫⁻ y in g '' S, ‖u (g.symm y)‖ₑ ^ p ∂volume +
      gagliardoEnergy p s (g '' S) (u ∘ g.symm) ≤
    ∫⁻ x in S, ‖u x‖ₑ ^ p ∂volume + gagliardoEnergy p s S u
  rw [hlp]
  exact add_le_add le_rfl hen

/-- **Fractional Sobolev extension on affine-isometric spaces with decoupled `L^p` control**:
if `g : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)` carries a bounded open set `Ω ⊆ F` with `L`-Lipschitz boundary
charts into `WithLp 2 (ℝ × E)`, then `Ω` admits a linear extension operator
`T : W^{s,p}(Ω) → W^{s,p}(F)` bounded simultaneously in `L^p` and in `W^{s,p}`. -/
theorem exists_wsp_extension_with_lp_of_affineIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (g : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) {Ω : Set F} {L : ℝ≥0}
    (hΩ_open : IsOpen Ω)
    (hΩ_lip : ∀ x ∈ frontier Ω, Ω.IsLipschitzDomainAtWith (E := E) L x)
    (hb : Bornology.IsBounded Ω) {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ (T : (F → ℝ) →ₗ[ℝ] (F → ℝ)) (Clp C : ℝ),
      0 < Clp ∧ 0 < C ∧ ∀ u : F → ℝ, MemWsp p s Ω u →
        MemWsp p s Set.univ (T u) ∧ EqOn (T u) u Ω ∧
          (∫⁻ y : F, ‖T u y‖ₑ ^ p ∂volume ≤ ENNReal.ofReal Clp * ∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume) ∧
          wspNorm p s Set.univ (T u) ≤ C * wspNorm p s Ω u := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hdim : Module.finrank ℝ F = Module.finrank ℝ (WithLp 2 (ℝ × E)) :=
    g.linearIsometryEquiv.toLinearEquiv.finrank_eq
  have hexpF : 0 ≤ (Module.finrank ℝ F : ℝ) + p * s := by positivity
  have hexpE : 0 ≤ (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + p * s := by positivity
  have hgΩ : (g '' Ω).IsLipschitzDomainWith L :=
    (Set.isLipschitzDomainWith_image_iff g).mpr ⟨hΩ_open, hΩ_lip⟩
  have hgb : Bornology.IsBounded (g '' Ω) := g.lipschitzWith.isBounded_image hb
  obtain ⟨T₀, Clp, C, hClp_pos, hC_pos, hC⟩ :=
    exists_wsp_extension_with_lp_of_isLipschitzDomainWith hgΩ hgb hp hs0 hs1
  let T : (F → ℝ) →ₗ[ℝ] (F → ℝ) :=
    { toFun := fun u x ↦ T₀ (u ∘ g.symm) (g x)
      map_add' := fun u v ↦ by
        ext x
        rw [show (u + v) ∘ g.symm = (u ∘ g.symm) + (v ∘ g.symm) from rfl, map_add]
        rfl
      map_smul' := fun c u ↦ by
        ext x
        rw [show (c • u) ∘ g.symm = c • (u ∘ g.symm) from rfl, map_smul]
        rfl }
  refine ⟨T, Clp, C, hClp_pos, hC_pos, fun u hu ↦ ?_⟩
  have hmp : MeasurePreserving g.toHomeomorph volume volume := by
    simpa only [AffineIsometryEquiv.coe_toHomeomorph] using g.measurePreserving
  have hmp_symm : MeasurePreserving g.symm.toHomeomorph volume volume := by
    simpa only [AffineIsometryEquiv.coe_toHomeomorph] using g.symm.measurePreserving
  have hlip_symm : LipschitzWith 1 g.toHomeomorph.symm := by
    simpa only [AffineIsometryEquiv.coe_symm_toHomeomorph] using g.symm.lipschitzWith
  have hlip_symm2 : LipschitzWith 1 g.symm.toHomeomorph.symm := by
    simpa only [AffineIsometryEquiv.coe_symm_toHomeomorph, g.symm_symm] using g.lipschitzWith
  have hu_g : MemWsp p s (g '' Ω) (u ∘ g.symm) := by
    have h := memWsp_comp_measurePreserving hmp hdim hlip_symm hp0 hexpF hΩ_open.measurableSet hu
    simpa only [Function.comp_def, AffineIsometryEquiv.coe_toHomeomorph,
      AffineIsometryEquiv.coe_symm_toHomeomorph] using h
  obtain ⟨hT₀_wsp, hT₀_eq, hT₀_lp, hT₀_norm⟩ := hC (u ∘ g.symm) hu_g
  have hT_wsp : MemWsp p s Set.univ (T u) := by
    have h := memWsp_comp_measurePreserving hmp_symm hdim.symm hlip_symm2 hp0 hexpE
      MeasurableSet.univ hT₀_wsp
    rw [Set.image_univ, g.symm.toHomeomorph.surjective.range_eq] at h
    simp only [Function.comp_def, AffineIsometryEquiv.coe_symm_toHomeomorph, g.symm_symm] at h
    exact (show (fun x ↦ T₀ (u ∘ g.symm) (g x)) = T u from rfl) ▸ h
  have hT_eq : EqOn (T u) u Ω := fun x hx ↦ by
    simpa [T] using hT₀_eq ⟨x, hx, rfl⟩
  have hT_lp : ∫⁻ y : F, ‖T u y‖ₑ ^ p ∂volume ≤
      ENNReal.ofReal Clp * ∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume := by
    have h1 := lintegral_enorm_comp_measurePreserving hmp_symm MeasurableSet.univ p
      (T₀ (u ∘ g.symm))
    rw [Set.image_univ, g.symm.toHomeomorph.surjective.range_eq, Measure.restrict_univ,
      Measure.restrict_univ] at h1
    simp only [AffineIsometryEquiv.coe_symm_toHomeomorph, g.symm_symm] at h1
    have h2 := lintegral_enorm_comp_measurePreserving hmp hΩ_open.measurableSet p u
    simp only [AffineIsometryEquiv.coe_toHomeomorph,
      AffineIsometryEquiv.coe_symm_toHomeomorph] at h2
    calc ∫⁻ y : F, ‖T u y‖ₑ ^ p ∂volume
        = ∫⁻ x : WithLp 2 (ℝ × E), ‖T₀ (u ∘ g.symm) x‖ₑ ^ p ∂volume := h1
      _ ≤ ENNReal.ofReal Clp * ∫⁻ z in g '' Ω, ‖(u ∘ g.symm) z‖ₑ ^ p ∂volume := hT₀_lp
      _ = ENNReal.ofReal Clp * ∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume := by rw [← h2]; rfl
  have hT_norm : wspNorm p s Set.univ (T u) ≤ wspNorm p s Set.univ (T₀ (u ∘ g.symm)) := by
    have h := wspNorm_comp_measurePreserving_le_of_isometry g.symm hp0 hexpE MeasurableSet.univ
      hT₀_wsp
    rwa [Set.image_univ, g.symm.surjective.range_eq] at h
  have hu_norm : wspNorm p s (g '' Ω) (u ∘ g.symm) ≤ wspNorm p s Ω u :=
    wspNorm_comp_measurePreserving_le_of_isometry g hp0 hexpF hΩ_open.measurableSet hu
  refine ⟨hT_wsp, hT_eq, hT_lp, ?_⟩
  calc wspNorm p s Set.univ (T u)
      ≤ wspNorm p s Set.univ (T₀ (u ∘ g.symm)) := hT_norm
    _ ≤ C * wspNorm p s (g '' Ω) (u ∘ g.symm) := hT₀_norm
    _ ≤ C * wspNorm p s Ω u := mul_le_mul_of_nonneg_left hu_norm hC_pos.le

/-- **Fractional Sobolev extension theorem on affine-isometric ambient spaces**:
if `g : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)` carries a bounded open set `Ω ⊆ F` with `L`-Lipschitz boundary
charts into `WithLp 2 (ℝ × E)`, then `Ω` admits a bounded linear extension operator
`W^{s,p}(Ω) → W^{s,p}(F)` for `1 ≤ p < ∞` and `0 < s < 1`. -/
theorem exists_wsp_extension_of_affineIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (g : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) {Ω : Set F} {L : ℝ≥0}
    (hΩ_open : IsOpen Ω)
    (hΩ_lip : ∀ x ∈ frontier Ω, Ω.IsLipschitzDomainAtWith (E := E) L x)
    (hb : Bornology.IsBounded Ω) {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ (T : (F → ℝ) →ₗ[ℝ] (F → ℝ)) (C : ℝ),
      0 < C ∧ ∀ u : F → ℝ, MemWsp p s Ω u →
        MemWsp p s Set.univ (T u) ∧ EqOn (T u) u Ω ∧
          wspNorm p s Set.univ (T u) ≤ C * wspNorm p s Ω u := by
  obtain ⟨T, _, C, _, hC_pos, hspec⟩ :=
    exists_wsp_extension_with_lp_of_affineIsometryEquiv g hΩ_open hΩ_lip hb hp hs0 hs1
  exact ⟨T, C, hC_pos, fun u hu ↦
    let ⟨h1, h2, _, h4⟩ := hspec u hu
    ⟨h1, h2, h4⟩⟩

private def euclideanProdLIE (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) where
  toFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 (Fin.tail (WithLp.ofLp x)))
  invFun z := WithLp.toLp 2 (Fin.cons z.fst (WithLp.ofLp z.snd))
  map_add' x y := by
    apply (WithLp.ext_iff 2).2
    refine Prod.ext rfl ?_
    ext i
    simp [Fin.tail]
  map_smul' c x := by
    apply (WithLp.ext_iff 2).2
    refine Prod.ext rfl ?_
    ext i
    simp [Fin.tail]
  left_inv x := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Fin.tail]
  right_inv z := by
    apply (WithLp.ext_iff 2).2
    refine Prod.ext rfl ?_
    ext i
    simp [Fin.tail]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp [Fin.tail, Real.norm_eq_abs, sq_abs]

private def euclideanProdAIE {d : ℕ} (hd : 1 ≤ d) :
    EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finCongr (Nat.sub_add_cancel hd).symm)).trans
    (euclideanProdLIE (d - 1))).toAffineIsometryEquiv

/-- **Euclidean fractional Sobolev extension theorem on bounded Lipschitz domains**:
for `1 ≤ d`, every bounded open set `Ω ⊆ EuclideanSpace ℝ (Fin d)` with `L`-Lipschitz boundary
charts admits a bounded linear extension operator `W^{s,p}(Ω) → W^{s,p}(EuclideanSpace ℝ (Fin d))`
for `1 ≤ p < ∞` and `0 < s < 1`. -/
theorem exists_wsp_extension_euclidean {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {L : ℝ≥0}
    (hΩ_open : IsOpen Ω)
    (hΩ_lip : ∀ x ∈ frontier Ω,
      Ω.IsLipschitzDomainAtWith (E := EuclideanSpace ℝ (Fin (d - 1))) L x)
    (hb : Bornology.IsBounded Ω) {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ (T : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ)) (C : ℝ),
      0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, MemWsp p s Ω u →
        MemWsp p s Set.univ (T u) ∧ EqOn (T u) u Ω ∧
          wspNorm p s Set.univ (T u) ≤ C * wspNorm p s Ω u :=
  exists_wsp_extension_of_affineIsometryEquiv (euclideanProdAIE hd) hΩ_open hΩ_lip hb hp hs0 hs1

/-- **Euclidean fractional Sobolev extension theorem with decoupled `L^p` control**:
for `1 ≤ d`, every bounded Lipschitz domain `Ω ⊆ EuclideanSpace ℝ (Fin d)` admits a linear
extension operator `T : W^{s,p}(Ω) → W^{s,p}(EuclideanSpace ℝ (Fin d))` satisfying both an
`L^p(Ω) → L^p(ℝ^d)` bound and a `W^{s,p}(Ω) → W^{s,p}(ℝ^d)` bound. -/
theorem exists_wsp_extension_with_lp_euclidean_of_isLipschitzDomain {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin (d - 1))))
    (hb : Bornology.IsBounded Ω) {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ (T : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ)) (Clp C : ℝ),
      0 < Clp ∧ 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, MemWsp p s Ω u →
        MemWsp p s Set.univ (T u) ∧ EqOn (T u) u Ω ∧
          (∫⁻ y : EuclideanSpace ℝ (Fin d), ‖T u y‖ₑ ^ p ∂volume ≤
            ENNReal.ofReal Clp * ∫⁻ y in Ω, ‖u y‖ₑ ^ p ∂volume) ∧
          wspNorm p s Set.univ (T u) ≤ C * wspNorm p s Ω u := by
  let g := euclideanProdAIE hd
  have hgΩ : (g '' Ω).IsLipschitzDomain (EuclideanSpace ℝ (Fin (d - 1))) :=
    (Set.isLipschitzDomain_image_iff g).mpr hΩ
  have hcomp : IsCompact (frontier (g '' Ω)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      ((g.lipschitzWith.isBounded_image hb).closure.subset frontier_subset_closure)
  obtain ⟨L, hgΩ_with⟩ := hgΩ.exists_isLipschitzDomainWith hcomp
  obtain ⟨hΩ_open, hΩ_lip⟩ := (Set.isLipschitzDomainWith_image_iff g).mp hgΩ_with
  exact exists_wsp_extension_with_lp_of_affineIsometryEquiv g hΩ_open hΩ_lip hb hp hs0 hs1

/-- **Euclidean fractional Sobolev extension theorem without a uniform initial bound**:
for `1 ≤ d`, every bounded Lipschitz domain `Ω ⊆ EuclideanSpace ℝ (Fin d)` (with pointwise
Lipschitz boundary charts `Set.IsLipschitzDomain`) admits a bounded linear extension operator
`W^{s,p}(Ω) → W^{s,p}(EuclideanSpace ℝ (Fin d))` for `1 ≤ p < ∞` and `0 < s < 1`. -/
theorem exists_wsp_extension_euclidean_of_isLipschitzDomain {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin (d - 1))))
    (hb : Bornology.IsBounded Ω) {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ (T : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ)) (C : ℝ),
      0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, MemWsp p s Ω u →
        MemWsp p s Set.univ (T u) ∧ EqOn (T u) u Ω ∧
          wspNorm p s Set.univ (T u) ≤ C * wspNorm p s Ω u := by
  obtain ⟨T, _, C, _, hC_pos, hspec⟩ :=
    exists_wsp_extension_with_lp_euclidean_of_isLipschitzDomain hd hΩ hb hp hs0 hs1
  exact ⟨T, C, hC_pos, fun u hu ↦
    let ⟨h1, h2, _, h4⟩ := hspec u hu
    ⟨h1, h2, h4⟩⟩

end LipschitzDomainExtension

/-! ### 2. Positive and Sharpness Witnesses -/

section Witnesses

/-- **Concrete Lipschitz-domain extension witness**: on the open Euclidean unit ball
`ball (0 : EuclideanSpace ℝ (Fin d)) 1` (`1 ≤ d`), every `1 ≤ p < ∞` and `0 < s < 1` admits a
bounded linear extension operator `W^{s,p}(B_1(0)) → W^{s,p}(ℝ^d)` extending in particular the
nonzero constant function `1` to an element of `W^{s,p}(ℝ^d)`. -/
theorem exists_wsp_extension_unitBall_euclidean {d : ℕ} (hd : 1 ≤ d) {p s : ℝ}
    (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ (T : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ)) (C : ℝ),
      0 < C ∧
      (∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
        MemWsp p s (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) u →
          MemWsp p s Set.univ (T u) ∧
            EqOn (T u) u (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ∧
            wspNorm p s Set.univ (T u) ≤
              C * wspNorm p s (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) u) ∧
      (MemWsp p s Set.univ (T fun _ ↦ 1) ∧
        EqOn (T fun _ ↦ 1) (fun _ ↦ 1) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
  let g := euclideanProdAIE hd
  have him : g '' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 = Metric.ball (g 0) 1 := by
    ext z
    simp only [mem_image, mem_ball]
    constructor
    · rintro ⟨x, hx, rfl⟩; rwa [g.dist_map]
    · intro hz; refine ⟨g.symm z, ?_, g.apply_symm_apply z⟩
      rwa [← g.dist_map, g.apply_symm_apply]
  have hball : (g '' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).IsLipschitzDomainWith 1 := by
    rw [him]
    exact isLipschitzDomainWith_ball (g 0) one_pos one_pos
  obtain ⟨hopen, hlip⟩ := (Set.isLipschitzDomainWith_image_iff g).mp hball
  obtain ⟨T, C, hC_pos, hspec⟩ :=
    exists_wsp_extension_of_affineIsometryEquiv g hopen hlip isBounded_ball hp hs0 hs1
  have h1 : MemWsp p s (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) (fun _ ↦ 1) :=
    memWsp_const_of_measure_lt_top (zero_lt_one.trans_le hp) s isBounded_ball.measure_lt_top 1
  obtain ⟨hT1_wsp, hT1_eq, _⟩ := hspec (fun _ ↦ 1) h1
  exact ⟨T, C, hC_pos, hspec, hT1_wsp, hT1_eq⟩

/-- **Sharpness of positive support separation for zero extension**: on `ℝ`, the constant
function `1` belongs to `W^{1/2, 2}(ball 0 1 ∩ Ioi 0)` (the open unit interval `(0, 1)`),
yet its extension by zero fails `MemWsp 2 (1 / 2) Set.univ` because the support reaches the
boundary `0`. -/
theorem not_memWsp_indicator_unitBall_half :
    let Ω : Set ℝ := ball (0 : ℝ) 1 ∩ Ioi 0
    MemWsp 2 (1 / 2) Ω (fun _ ↦ 1) ∧
      ¬ MemWsp 2 (1 / 2) Set.univ (Ω.indicator fun _ ↦ 1) := by
  intro Ω
  have hmem : MemWsp 2 (1 / 2) Ω (fun _ ↦ 1) :=
    memWsp_const_of_measure_lt_top (by norm_num) (1 / 2)
      (isBounded_ball.subset inter_subset_left).measure_lt_top 1
  refine ⟨hmem, fun hfail ↦ ?_⟩
  have hne_top : gagliardoEnergy (2 : ℝ) (1 / 2) Set.univ (Ω.indicator fun _ ↦ 1) ≠ ⊤ :=
    hfail.gagliardoEnergy_ne_top
  let A : ℕ → Set ℝ := fun n ↦ Ioo ((1 / 2 : ℝ) ^ (n + 2)) ((1 / 2 : ℝ) ^ (n + 1))
  let B : ℕ → Set ℝ := fun n ↦ Ioo (-((1 / 2 : ℝ) ^ (n + 1))) 0
  have hA_sub : ∀ n, A n ⊆ Ω := fun n x hx ↦ by
    have hpow_le : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 :=
      pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
    have hpos : 0 < (1 / 2 : ℝ) ^ (n + 2) := by positivity
    refine ⟨?_, hpos.trans hx.1⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have hB_compl : ∀ n, B n ⊆ Ωᶜ := fun n y hy hmemΩ ↦ by
    have hy0 : y < 0 := hy.2
    have hy1 : 0 < y := hmemΩ.2
    linarith
  have hA_m : ∀ n, MeasurableSet (A n) := fun _ ↦ measurableSet_Ioo
  have hB_m : ∀ n, MeasurableSet (B n) := fun _ ↦ measurableSet_Ioo
  have hA_disj : Pairwise fun m n ↦ Disjoint (A m) (A n) := by
    intro m n hne
    rcases lt_or_gt_of_ne hne with hmn | hnm
    · refine Set.disjoint_left.2 fun x hxm hxn ↦ ?_
      have hle : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (m + 2) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith [hxm.1, hxn.2]
    · refine Set.disjoint_right.2 fun x hxn hxm ↦ ?_
      have hle : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ (n + 2) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith [hxn.1, hxm.2]
  let u : ℝ → ℝ := Ω.indicator fun _ ↦ 1
  let K : ℝ → ℝ → ℝ≥0∞ := fun x y ↦
    ‖u x - u y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * (1 / 2 : ℝ))
  have hexp_eq : (Module.finrank ℝ ℝ : ℝ) + 2 * (1 / 2 : ℝ) = 2 := by
    rw [finrank_self]; norm_num
  have hterm : ∀ n : ℕ, (1 / 8 : ℝ≥0∞) ≤ ∫⁻ x in A n, ∫⁻ y in B n, K x y ∂volume ∂volume := by
    intro n
    have hker : ∀ x ∈ A n, ∀ y ∈ B n, ENNReal.ofReal ((4 : ℝ) ^ n) ≤ K x y := by
      intro x hx y hy
      have hxΩ : x ∈ Ω := hA_sub n hx
      have hyΩ : y ∉ Ω := hB_compl n hy
      have hnum : ‖u x - u y‖ₑ ^ (2 : ℝ) = 1 := by
        simp [u, indicator_of_mem hxΩ, indicator_of_notMem hyΩ]
      have hdiff_pos : 0 < x - y := by
        linarith [hx.1, hy.2, show (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2) by positivity]
      have hdiff_lt : x - y ≤ (1 / 2 : ℝ) ^ n := by
        have h1 : x < (1 / 2 : ℝ) ^ (n + 1) := hx.2
        have h2 : -((1 / 2 : ℝ) ^ (n + 1)) < y := hy.1
        have h3 : (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n := by ring
        linarith
      have hden_le : ‖x - y‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ n) := by
        have hnorm : ‖x - y‖ₑ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_pos hdiff_pos]
          exact ENNReal.ofReal_le_ofReal hdiff_lt
        calc ‖x - y‖ₑ ^ (2 : ℝ)
            ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hnorm (by norm_num)
          _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
              rw [ENNReal.rpow_two, sq]
          _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) :=
              (ENNReal.ofReal_mul (by positivity)).symm
          _ = ENNReal.ofReal ((1 / 4 : ℝ) ^ n) := by
              congr 1; rw [← mul_pow]; norm_num
      have hinv_eq : (ENNReal.ofReal ((1 / 4 : ℝ) ^ n))⁻¹ = ENNReal.ofReal ((4 : ℝ) ^ n) := by
        rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
        congr 1
        rw [← inv_pow, one_div, inv_inv]
      dsimp only [K]
      rw [hexp_eq, hnum, one_div, ← hinv_eq]
      exact ENNReal.inv_le_inv.mpr hden_le
    have hvolA : volume (A n) = ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n) := by
      rw [Real.volume_Ioo]
      congr 1
      ring
    have hvolB : volume (B n) = ENNReal.ofReal ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) := by
      rw [Real.volume_Ioo]
      congr 1
      ring
    have hm1 : (1 / 8 : ℝ≥0∞) =
        volume (A n) * (volume (B n) * ENNReal.ofReal ((4 : ℝ) ^ n)) := by
      rw [hvolA, hvolB, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      have hcalc : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n *
          ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * (4 : ℝ) ^ n) = 1 / 8 := by
        calc (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n * (4 : ℝ) ^ n)
            = (1 / 8 : ℝ) * ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n * (4 : ℝ) ^ n) := by ring
          _ = (1 / 8 : ℝ) * (((1 / 2 : ℝ) * (1 / 2 : ℝ) * 4) ^ n) := by
              rw [← mul_pow, ← mul_pow]
          _ = 1 / 8 := by norm_num
      rw [hcalc, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [hm1]
    calc volume (A n) * (volume (B n) * ENNReal.ofReal ((4 : ℝ) ^ n))
        = ∫⁻ _x in A n, ∫⁻ _y in B n, ENNReal.ofReal ((4 : ℝ) ^ n) ∂volume ∂volume := by
          simp_rw [setLIntegral_const]
          rw [mul_comm (volume (B n)), mul_comm (volume (A n))]
      _ ≤ ∫⁻ x in A n, ∫⁻ y in B n, K x y ∂volume ∂volume :=
          setLIntegral_mono_ae' (hA_m n) (.of_forall fun x hx ↦
            setLIntegral_mono_ae' (hB_m n) (.of_forall fun y hy ↦ hker x hx y hy))
  have hge_top : (⊤ : ℝ≥0∞) ≤ gagliardoEnergy (2 : ℝ) (1 / 2) Set.univ u := by
    rw [gagliardoEnergy_def, Measure.restrict_univ]
    calc (⊤ : ℝ≥0∞)
        = ∑' _n : ℕ, (1 / 8 : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)).symm
      _ ≤ ∑' n : ℕ, ∫⁻ x in A n, ∫⁻ y in B n, K x y ∂volume ∂volume :=
          tsum_le_tsum hterm
      _ ≤ ∑' n : ℕ, ∫⁻ x in A n, ∫⁻ y : ℝ, K x y ∂volume ∂volume :=
          tsum_le_tsum fun n ↦
            lintegral_mono fun x ↦ lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ∫⁻ x in ⋃ n, A n, ∫⁻ y : ℝ, K x y ∂volume ∂volume :=
          (lintegral_iUnion hA_m hA_disj _).symm
      _ ≤ ∫⁻ x : ℝ, ∫⁻ y : ℝ, K x y ∂volume ∂volume :=
          lintegral_mono' Measure.restrict_le_self le_rfl
  exact hne_top (top_le_iff.mp hge_top)

end Witnesses

end FractionalSobolev
