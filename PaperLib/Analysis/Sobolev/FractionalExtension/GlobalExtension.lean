/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.FractionalSobolev.Embedding
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.Sobolev.FractionalExtension.EpigraphReflection
public import PaperLib.Analysis.Sobolev.FractionalExtension.Localization

import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainLipschitz
import TauCeti.Analysis.Sobolev.LipschitzDomain.PartitionOfUnity
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Global Extension, Critical Sobolev Inequality, and Compactness on Bounded Domains

For fractional orders `0 < s < 1` in the Hilbertian exponent `p = 2`, this module combines the
localization and zero-extension estimates (`FractionalExtension.Localization`) with Lipschitz
epigraph reflection (`FractionalExtension.EpigraphReflection`) and partitions of unity to construct
global `W^{s,2}(Ω) → RealFracSobolev E s` extensions on bounded Lipschitz and smooth bounded
domains, and derives the critical `L^{2^*_s}(Ω)` estimate, intermediate `L^q(Ω)` embeddings
(`1 ≤ q ≤ 2^*_s`), subcritical Rellich--Kondrachov compactness (`1 ≤ q < 2^*_s`), and concrete
unit-ball/whole-space witnesses.

## Main declarations

* `MeasureTheory.exists_memWsp_univ_extension_of_isLipschitzDomainWith`,
  `MeasureTheory.exists_realFracSobolev_extension_of_isLipschitzDomainWith`,
  `MeasureTheory.exists_realFracSobolev_extension_of_isBoundedLipschitzDomain`,
  `MeasureTheory.exists_realFracSobolev_extension_of_isSmoothBoundedDomain`.
* `MeasureTheory.exists_critExp_integral_le_of_isBoundedLipschitzDomain`,
  `MeasureTheory.exists_critExp_integral_le_of_isSmoothBoundedDomain`,
  `MeasureTheory.exists_memLp_and_integral_le_of_isBoundedLipschitzDomain`,
  `MeasureTheory.exists_memLp_and_integral_le_of_isSmoothBoundedDomain`,
  `MeasureTheory.exists_subseq_tendsto_lp_of_isBoundedLipschitzDomain`,
  `MeasureTheory.exists_subseq_tendsto_lp_of_isSmoothBoundedDomain`.
* `MeasureTheory.exists_realFracSobolev_extension_unitBall_fin3`,
  `MeasureTheory.not_exists_realFracSobolev_ae_eq_const`,
  `MeasureTheory.memWsp_ball_and_not_exists_realFracSobolev_const_univ`.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

section PrivateHelpers

private theorem integral_abs_sq_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ) : 0 ≤ ∫ x : α, |f x| ^ 2 ∂μ :=
  integral_nonneg fun _ ↦ sq_nonneg _

private theorem setIntegral_abs_sq_image_affineIsometryEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    (e : E₁ ≃ᵃⁱ[ℝ] E₂) (Ω : Set E₁) (u : E₁ → ℝ) :
    ∫ z in e '' Ω, |u (e.symm z)| ^ 2 ∂volume = ∫ x in Ω, |u x| ^ 2 ∂volume := by
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hmp_res : MeasurePreserving e (volume.restrict Ω) (volume.restrict (e '' Ω)) := by
    refine ⟨hemb.measurable, ?_⟩
    have hmap := hemb.restrict_map (volume : Measure E₁) (e '' Ω)
    rw [preimage_image_eq Ω e.injective, e.measurePreserving.map_eq] at hmap
    exact hmap.symm
  rw [← hmp_res.integral_comp hemb (fun z ↦ |u (e.symm z)| ^ 2)]
  simp only [AffineIsometryEquiv.symm_apply_apply]

end PrivateHelpers

/-! ### Global Partition-of-Unity Extension on Bounded Lipschitz & Smooth Domains -/

section GlobalExtension

private theorem exists_lipschitz_bound_of_contDiff_compactSupport {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cpt : HasCompactSupport ψ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : E, |ψ x - ψ y| ≤ K * ‖x - y‖ := by
  have h1le : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
    exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
  have hψ_c1 : ContDiff ℝ 1 ψ := hψ_cd.of_le h1le
  have hfd_cont : Continuous (fun x : E ↦ ‖fderiv ℝ ψ x‖) :=
    (hψ_c1.continuous_fderiv one_ne_zero).norm
  have hfd_cpt : HasCompactSupport (fun x : E ↦ ‖fderiv ℝ ψ x‖) :=
    (hψ_cpt.fderiv ℝ).norm
  obtain ⟨K, hK⟩ := hfd_cont.bounded_above_of_compact_support hfd_cpt
  refine ⟨max K 0, le_max_right _ _, fun x y ↦ ?_⟩
  have hdiff : Differentiable ℝ ψ := hψ_c1.differentiable one_ne_zero
  have hK_le : ∀ z : E, ‖fderiv ℝ ψ z‖ ≤ max K 0 := fun z ↦ by
    have hz := (hK z).trans (le_max_left K 0)
    rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hz
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := ψ)
    (fun z _ ↦ hdiff z) (fun z _ ↦ hK_le z) convex_univ (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs, norm_sub_rev] using hmv

private theorem memWsp_finset_sum_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} {Ω : Set E} {ι : Type*} (t : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ t, MemWsp 2 s Ω (f i)) :
    MemWsp 2 s Ω (∑ i ∈ t, f i) ∧
      ∫ x in Ω, |(∑ i ∈ t, f i) x| ^ 2 ∂volume +
        (gagliardoEnergy 2 s Ω (∑ i ∈ t, f i)).toReal ≤
      (4 : ℝ) ^ t.card *
        ∑ i ∈ t, (∫ x in Ω, |f i x| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω (f i)).toReal) := by
  classical
  induction t using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty, Finset.card_empty, pow_zero, mul_zero]
      refine ⟨memWsp_zero zero_lt_two s Ω, ?_⟩
      simp [gagliardoEnergy_zero zero_lt_two]
  | @insert a t ha ih =>
      have hf_t : ∀ i ∈ t, MemWsp 2 s Ω (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hfa : MemWsp 2 s Ω (f a) := hf a (Finset.mem_insert_self a t)
      obtain ⟨hsum_mem, hsum_le⟩ := ih hf_t
      have hmem : MemWsp 2 s Ω (∑ i ∈ insert a t, f i) := by
        rw [Finset.sum_insert ha]
        exact hfa.add one_le_two hsum_mem
      refine ⟨hmem, ?_⟩
      set S : E → ℝ := ∑ i ∈ t, f i
      have hfa_lp := hfa.memLp
      have hS_lp := hsum_mem.memLp
      have hint_fa : Integrable (fun x ↦ |f a x| ^ 2) (volume.restrict Ω) := by
        simpa only [ENNReal.toReal_ofReal zero_le_two, Real.rpow_two, Real.norm_eq_abs] using
          hfa_lp.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top
      have hint_S : Integrable (fun x ↦ |S x| ^ 2) (volume.restrict Ω) := by
        simpa only [ENNReal.toReal_ofReal zero_le_two, Real.rpow_two, Real.norm_eq_abs] using
          hS_lp.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top
      have hint_add : Integrable (fun x ↦ |(f a + S) x| ^ 2) (volume.restrict Ω) := by
        simpa only [ENNReal.toReal_ofReal zero_le_two, Real.rpow_two, Real.norm_eq_abs] using
          (hfa_lp.add hS_lp).integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top
      have hl2_add : ∫ x in Ω, |(f a + S) x| ^ 2 ∂volume ≤
          2 * ∫ x in Ω, |f a x| ^ 2 ∂volume + 2 * ∫ x in Ω, |S x| ^ 2 ∂volume := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add (hint_fa.const_mul 2) (hint_S.const_mul 2)]
        refine integral_mono hint_add ((hint_fa.const_mul 2).add (hint_S.const_mul 2)) fun x ↦ ?_
        change |f a x + S x| ^ 2 ≤ 2 * |f a x| ^ 2 + 2 * |S x| ^ 2
        have hsq : |f a x + S x| ^ 2 ≤ (|f a x| + |S x|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) 2
        nlinarith [sq_nonneg (|f a x| - |S x|)]
      have hgag_add_enn : gagliardoEnergy 2 s Ω (f a + S) ≤
          4 * (gagliardoEnergy 2 s Ω (f a) + gagliardoEnergy 2 s Ω S) := by
        have h := gagliardoEnergy_add_le (p := 2) (v := S) one_le_two s Ω
          hfa_lp.aestronglyMeasurable.aemeasurable
        have h22 : (2 : ℝ≥0∞) ^ (2 : ℝ) = 4 := by norm_num
        exact h.trans_eq (congrArg (· * _) h22)
      have hrhs_ne : 4 * (gagliardoEnergy 2 s Ω (f a) + gagliardoEnergy 2 s Ω S) ≠ ⊤ :=
        ENNReal.mul_ne_top (by norm_num)
          (ENNReal.add_ne_top.mpr ⟨hfa.gagliardoEnergy_ne_top, hsum_mem.gagliardoEnergy_ne_top⟩)
      have hgag_add : (gagliardoEnergy 2 s Ω (f a + S)).toReal ≤
          4 * (gagliardoEnergy 2 s Ω (f a)).toReal + 4 * (gagliardoEnergy 2 s Ω S).toReal := by
        have h := ENNReal.toReal_mono hrhs_ne hgag_add_enn
        rw [ENNReal.toReal_mul, ENNReal.toReal_add hfa.gagliardoEnergy_ne_top
          hsum_mem.gagliardoEnergy_ne_top, ENNReal.toReal_ofNat] at h
        linarith
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      change ∫ x in Ω, |(f a + S) x| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω (f a + S)).toReal ≤ _
      have ha_nn : 0 ≤ ∫ x in Ω, |f a x| ^ 2 ∂volume := integral_abs_sq_nonneg _ _
      have ha_gag : 0 ≤ (gagliardoEnergy 2 s Ω (f a)).toReal := ENNReal.toReal_nonneg
      have hc1 : (4 : ℝ) ≤ 4 ^ (t.card + 1) := by
        have : (1 : ℕ) ≤ t.card + 1 := by omega
        calc (4 : ℝ) = 4 ^ 1 := (pow_one 4).symm
          _ ≤ 4 ^ (t.card + 1) := pow_le_pow_right₀ (by norm_num) this
      have hterm1 : 4 * (∫ x in Ω, |f a x| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω (f a)).toReal) ≤
          (4 : ℝ) ^ (t.card + 1) *
            (∫ x in Ω, |f a x| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω (f a)).toReal) :=
        mul_le_mul_of_nonneg_right hc1 (add_nonneg ha_nn ha_gag)
      have hpow4 : (4 : ℝ) * 4 ^ t.card = 4 ^ (t.card + 1) := by rw [pow_succ']
      calc ∫ x in Ω, |(f a + S) x| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω (f a + S)).toReal
          ≤ 4 * (∫ x in Ω, |f a x| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω (f a)).toReal) +
              4 * (∫ x in Ω, |S x| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω S).toReal) := by
            linarith [integral_abs_sq_nonneg (volume.restrict Ω) S]
        _ ≤ (4 : ℝ) ^ (t.card + 1) *
              (∫ x in Ω, |f a x| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω (f a)).toReal) +
              4 * ((4 : ℝ) ^ t.card *
                ∑ i ∈ t, (∫ x in Ω, |f i x| ^ 2 ∂volume +
                  (gagliardoEnergy 2 s Ω (f i)).toReal)) := by
            gcongr
        _ = (4 : ℝ) ^ (t.card + 1) *
              (∫ x in Ω, |f a x| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω (f a)).toReal +
                ∑ i ∈ t, (∫ x in Ω, |f i x| ^ 2 ∂volume +
                  (gagliardoEnergy 2 s Ω (f i)).toReal)) := by
            rw [← mul_assoc, hpow4]; ring

private theorem normalGraphReflectExt_chart_eq_on_domain {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀]
    {Ω : Set (WithLp 2 (ℝ × E₀))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E₀) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E₀)} {φ : E₀ → ℝ} {a b : ℝ}
    (hc : Ω.IsLipschitzChartWith L e φ a b)
    {ψ u : WithLp 2 (ℝ × E₀) → ℝ}
    (hψ_supp : tsupport ψ ⊆ e ⁻¹' normalCylinder (a - 2 * (L : ℝ) * b) b)
    {y : WithLp 2 (ℝ × E₀)} (hyΩ : y ∈ Ω) :
    let G : Set (WithLp 2 (ℝ × E₀)) := {z | φ z.snd < z.fst}
    let w₀ : WithLp 2 (ℝ × E₀) → ℝ := fun z ↦ (ψ • u) (e.symm z)
    normalGraphReflectExt φ ((G ∩ normalCylinder a b).indicator w₀) (e y) = ψ y * u y := by
  dsimp only
  let M := WithLp 2 (ℝ × E₀)
  set G : Set M := {z | φ z.snd < z.fst}
  set w₀ : M → ℝ := fun z ↦ (ψ • u) (e.symm z)
  have hshort_sub : normalCylinder (E := E₀) (a - 2 * (L : ℝ) * b) b ⊆ normalCylinder a b :=
    normalCylinder_mono (by nlinarith [hc.toIsLipschitzChart.radius_pos, L.coe_nonneg]) le_rfl
  by_cases hyU : e y ∈ normalCylinder a b
  · have hey_G : e y ∈ G := (hc.mem_iff hyU).mp hyΩ
    rw [normalGraphReflectExt_of_gt φ _ hey_G, indicator_of_mem (⟨hey_G, hyU⟩ : e y ∈ G ∩ _)]
    simp [w₀]
  · have hy_not_tsupp : y ∉ tsupport ψ := fun hmem ↦ hyU (hshort_sub (hψ_supp hmem))
    have hψy : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy_not_tsupp
    rw [hψy, zero_mul]
    rcases lt_trichotomy (φ (e y).snd) (e y).fst with hgt | heq | hlt
    · rw [normalGraphReflectExt_of_gt φ _ hgt]
      exact indicator_of_notMem (fun (hmem : e y ∈ G ∩ normalCylinder a b) ↦ hyU hmem.2) w₀
    · exact normalGraphReflectExt_of_eq φ _ heq.symm
    · rw [normalGraphReflectExt_of_lt φ _ hlt]
      by_cases hR : normalGraphReflection φ (e y) ∈ G ∩ normalCylinder a b
      · rw [indicator_of_mem hR]
        by_cases hRS : normalGraphReflection φ (e y) ∈ e '' tsupport ψ
        · exfalso
          rcases hRS with ⟨y', hy', hRy'⟩
          have hy'_cyl : e y' ∈ normalCylinder _ _ := hψ_supp hy'
          have hcyl_back :=
            normalGraphReflection_mem_normalCylinder hc.apply_zero hc.lipschitzWith (hRy' ▸ hy'_cyl)
          rw [normalGraphReflection_involutive] at hcyl_back
          exact hyU hcyl_back
        · have hez_not : e.symm (normalGraphReflection φ (e y)) ∉ tsupport ψ :=
            fun hmem ↦ hRS ⟨_, hmem, e.apply_symm_apply _⟩
          have hψz : ψ (e.symm (normalGraphReflection φ (e y))) = 0 :=
            image_eq_zero_of_notMem_tsupport hez_not
          simp [w₀, hψz]
      · exact indicator_of_notMem hR w₀

private theorem exists_memWsp_univ_chart_piece {E₀ : Type*} [NormedAddCommGroup E₀]
    [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀]
    {Ω : Set (WithLp 2 (ℝ × E₀))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E₀) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E₀)} {φ : E₀ → ℝ} {a b : ℝ}
    (hc : Ω.IsLipschitzChartWith L e φ a b) (hΩ_open : IsOpen Ω)
    {ψ : WithLp 2 (ℝ × E₀) → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ)
    (hψ_range : range ψ ⊆ Icc 0 1) (hψ_cpt : HasCompactSupport ψ)
    (hψ_supp : tsupport ψ ⊆ e ⁻¹' normalCylinder (a - 2 * (L : ℝ) * b) b)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : WithLp 2 (ℝ × E₀) → ℝ, MemWsp 2 s Ω u →
      ∃ W : WithLp 2 (ℝ × E₀) → ℝ,
        MemWsp 2 s Set.univ W ∧
        (∀ y ∈ Ω, W y = ψ y * u y) ∧
        ∫ y, |W y| ^ 2 ∂volume + (gagliardoEnergy 2 s Set.univ W).toReal ≤
          C * (∫ y in Ω, |u y| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω u).toReal) := by
  let M := WithLp 2 (ℝ × E₀)
  set U : Set M := e ⁻¹' normalCylinder a b
  have hU_open : IsOpen U := (isOpen_normalCylinder a b).preimage e.continuous
  set G : Set M := {z | φ z.snd < z.fst}
  have hG_open : IsOpen G := isOpen_lt
    (hc.lipschitzWith.continuous.comp (WithLp.prod_continuous_ofLp 2 ℝ E₀).snd)
    (WithLp.prod_continuous_ofLp 2 ℝ E₀).fst
  set S_short : Set M := e '' tsupport ψ
  have hS_cpt : IsCompact S_short := hψ_cpt.image e.continuous
  have hS_sub_short : S_short ⊆ normalCylinder (a - 2 * (L : ℝ) * b) b := by
    rintro z ⟨y, hy, rfl⟩
    exact hψ_supp hy
  have hshort_sub : normalCylinder (E := E₀) (a - 2 * (L : ℝ) * b) b ⊆ normalCylinder a b :=
    normalCylinder_mono (by nlinarith [hc.toIsLipschitzChart.radius_pos, L.coe_nonneg]) le_rfl
  have hS_sub : S_short ⊆ normalCylinder a b := hS_sub_short.trans hshort_sub
  obtain ⟨K, hK_nonneg, hψ_lip⟩ := exists_lipschitz_bound_of_contDiff_compactSupport hψ_cd hψ_cpt
  have hψ_bdd : ∀ y : M, |ψ y| ≤ 1 := fun y ↦ by
    have hy := hψ_range ⟨y, rfl⟩
    exact abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
  obtain ⟨C₁, hC₁_pos, hsmul⟩ := exists_memWsp_smul_of_lipschitzOn (E := M) hs0 hs1
    zero_le_one hK_nonneg
  obtain ⟨C₂, hC₂_pos, hind⟩ := exists_memWsp_indicator_of_compact_subset (E := M) hs0
    (isOpen_normalCylinder a b) hS_cpt hS_sub
  obtain ⟨C₃, hC₃_pos, hrefl⟩ := exists_memWsp_univ_normalGraphReflectExt hc.lipschitzWith hs0
  set C : ℝ := 2 * (1 + C₂) * (1 + C₃) * C₁
  refine ⟨C, by positivity, fun u hu ↦ ?_⟩
  have hu_OU : MemWsp 2 s (Ω ∩ U) u := hu.mono inter_subset_left
  obtain ⟨hsu_mem, hsu_bd⟩ := hsmul (hΩ_open.inter hU_open).measurableSet
    (fun y _ ↦ hψ_bdd y) (fun y₁ _ y₂ _ ↦ hψ_lip y₁ y₂) hu_OU
  set w₀ : M → ℝ := fun z ↦ (ψ • u) (e.symm z)
  have heimg_OU : e '' (Ω ∩ U) = G ∩ normalCylinder a b := by
    rw [image_inter e.injective, show e '' U = normalCylinder a b from
      e.toContinuousAffineEquiv.image_preimage _, hc.toIsLipschitzChart.image_inter_normalCylinder]
  have hw₀_mem : MemWsp 2 s (G ∩ normalCylinder a b) w₀ := by
    rw [← heimg_OU]
    exact (memWsp_image_affineIsometryEquiv_iff e 2 s (Ω ∩ U) (ψ • u)).mpr hsu_mem
  have hw₀_zero : ∀ z ∈ G ∩ normalCylinder a b, z ∉ S_short → w₀ z = 0 := fun z _ hzS ↦ by
    have hez_not : e.symm z ∉ tsupport ψ := fun hmem ↦ hzS ⟨e.symm z, hmem, e.apply_symm_apply z⟩
    have hψz : ψ (e.symm z) = 0 := image_eq_zero_of_notMem_tsupport hez_not
    simp [w₀, hψz]
  have hGG_inter : G ∩ normalCylinder a b = (G ∩ normalCylinder a b) ∩ normalCylinder a b := by
    rw [inter_assoc, inter_self]
  obtain ⟨hv_mem, hv_l2, hv_gag⟩ := hind
    (hG_open.inter (isOpen_normalCylinder a b)).measurableSet hG_open.measurableSet
    hGG_inter (by simpa [inter_assoc] using hw₀_zero)
    (by simpa [inter_assoc] using hw₀_mem)
  set v : M → ℝ := ((G ∩ normalCylinder a b) ∩ normalCylinder a b).indicator w₀
  have hv_eq_ind : v = (G ∩ normalCylinder a b).indicator w₀ := by
    simp [v]
  obtain ⟨hW_mem, _, hW_l2, hW_gag⟩ := hrefl hv_mem
  set W : M → ℝ := fun y ↦ normalGraphReflectExt φ v (e y)
  have hW_mem' : MemWsp 2 s Set.univ W := by
    have h1 := (memWsp_image_affineIsometryEquiv_iff e.symm 2 s Set.univ
      (normalGraphReflectExt φ v)).mpr hW_mem
    have himg_univ : e.symm '' (Set.univ : Set M) = Set.univ :=
      Set.image_univ.trans e.symm.surjective.range_eq
    rw [himg_univ] at h1
    simpa [Function.comp_def] using h1
  refine ⟨W, hW_mem', fun y hyΩ ↦ ?_, ?_⟩
  · change normalGraphReflectExt φ v (e y) = ψ y * u y
    rw [hv_eq_ind]
    exact normalGraphReflectExt_chart_eq_on_domain hc hψ_supp hyΩ
  · have hW_l2_e : ∫ y : M, |W y| ^ 2 ∂volume =
        ∫ z : M, |normalGraphReflectExt φ v z| ^ 2 ∂volume := by
      have himg_univ : e '' (Set.univ : Set M) = Set.univ :=
        Set.image_univ.trans e.surjective.range_eq
      have heq := setIntegral_abs_sq_image_affineIsometryEquiv e Set.univ W
      simpa [himg_univ, Function.comp_def, W] using heq.symm
    have hW_gag_e : gagliardoEnergy 2 s Set.univ W =
        gagliardoEnergy 2 s Set.univ (normalGraphReflectExt φ v) := by
      have himg_univ : e '' (Set.univ : Set M) = Set.univ :=
        Set.image_univ.trans e.surjective.range_eq
      have heq := gagliardoEnergy_image_affineIsometryEquiv e 2 s Set.univ W
      simpa [himg_univ, Function.comp_def, W] using heq.symm
    have hw₀_l2 : ∫ z in G ∩ normalCylinder a b, |w₀ z| ^ 2 ∂volume =
        ∫ y in Ω ∩ U, |(ψ • u) y| ^ 2 ∂volume := by
      rw [← heimg_OU]
      exact setIntegral_abs_sq_image_affineIsometryEquiv e (Ω ∩ U) (ψ • u)
    have hw₀_gag : gagliardoEnergy 2 s (G ∩ normalCylinder a b) w₀ =
        gagliardoEnergy 2 s (Ω ∩ U) (ψ • u) := by
      rw [← heimg_OU]
      exact gagliardoEnergy_image_affineIsometryEquiv e 2 s (Ω ∩ U) (ψ • u)
    have hsu_l2_nn : 0 ≤ ∫ y in Ω ∩ U, |(ψ • u) y| ^ 2 ∂volume :=
      integral_abs_sq_nonneg _ _
    have hsu_gag_nn : 0 ≤ (gagliardoEnergy 2 s (Ω ∩ U) (ψ • u)).toReal :=
      ENNReal.toReal_nonneg
    have hΩ_l2_sub : ∫ y in Ω ∩ U, |u y| ^ 2 ∂volume ≤ ∫ y in Ω, |u y| ^ 2 ∂volume := by
      have hint_u : IntegrableOn (fun y ↦ |u y| ^ 2) Ω volume :=
        by simpa only [ENNReal.toReal_ofReal zero_le_two, Real.rpow_two, Real.norm_eq_abs,
          IntegrableOn] using hu.memLp.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top
      exact setIntegral_mono_set hint_u (.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun _ hy ↦ hy.1)
    have hΩ_gag_sub : (gagliardoEnergy 2 s (Ω ∩ U) u).toReal ≤
        (gagliardoEnergy 2 s Ω u).toReal :=
      ENNReal.toReal_mono hu.gagliardoEnergy_ne_top (gagliardoEnergy_mono inter_subset_left u)
    have hv_l2' : ∫ z in G, |v z| ^ 2 ∂volume =
        ∫ z in G ∩ normalCylinder a b, |w₀ z| ^ 2 ∂volume := by
      simpa only [inter_assoc, inter_self] using hv_l2
    have hv_gag' : (gagliardoEnergy 2 s G v).toReal ≤
        (gagliardoEnergy 2 s (G ∩ normalCylinder a b) w₀).toReal +
          C₂ * ∫ z in G ∩ normalCylinder a b, |w₀ z| ^ 2 ∂volume := by
      simpa only [inter_assoc, inter_self] using hv_gag
    calc ∫ y : M, |W y| ^ 2 ∂volume + (gagliardoEnergy 2 s Set.univ W).toReal
        = 2 * ∫ z in G, |v z| ^ 2 ∂volume +
            (gagliardoEnergy 2 s Set.univ (normalGraphReflectExt φ v)).toReal := by
          rw [hW_l2_e, hW_gag_e, hW_l2]
      _ ≤ 2 * ∫ z in G ∩ normalCylinder a b, |w₀ z| ^ 2 ∂volume +
            C₃ * (gagliardoEnergy 2 s G v).toReal := by
          rw [hv_l2']; linarith
      _ ≤ 2 * ∫ z in G ∩ normalCylinder a b, |w₀ z| ^ 2 ∂volume +
            C₃ * ((gagliardoEnergy 2 s (G ∩ normalCylinder a b) w₀).toReal +
              C₂ * ∫ z in G ∩ normalCylinder a b, |w₀ z| ^ 2 ∂volume) := by
          gcongr
      _ = (2 + C₃ * C₂) * ∫ y in Ω ∩ U, |(ψ • u) y| ^ 2 ∂volume +
            C₃ * (gagliardoEnergy 2 s (Ω ∩ U) (ψ • u)).toReal := by
          rw [hw₀_l2, hw₀_gag]; ring
      _ ≤ 2 * (1 + C₂) * (1 + C₃) *
            (∫ y in Ω ∩ U, |(ψ • u) y| ^ 2 ∂volume +
              (gagliardoEnergy 2 s (Ω ∩ U) (ψ • u)).toReal) := by
          have h1 : 2 + C₃ * C₂ ≤ 2 * (1 + C₂) * (1 + C₃) := by nlinarith
          have h2 : C₃ ≤ 2 * (1 + C₂) * (1 + C₃) := by nlinarith
          nlinarith
      _ ≤ 2 * (1 + C₂) * (1 + C₃) *
            (C₁ * (∫ y in Ω ∩ U, |u y| ^ 2 ∂volume + (gagliardoEnergy 2 s (Ω ∩ U) u).toReal)) :=
          mul_le_mul_of_nonneg_left hsu_bd (by positivity)
      _ ≤ 2 * (1 + C₂) * (1 + C₃) *
            (C₁ * (∫ y in Ω, |u y| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω u).toReal)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (add_le_add hΩ_l2_sub hΩ_gag_sub) hC₁_pos.le) (by positivity)
      _ = C * (∫ y in Ω, |u y| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω u).toReal) := by
          dsimp only [C]; ring

/-- **Whole-space `W^{s,2}` extension on a bounded Lipschitz domain `Ω ⊆ WithLp 2 (ℝ × E₀)`**.
For `0 < s < 1`, there exists `C > 0` depending only on `Ω`, `L`, and `s` such that every
`u ∈ W^{s,2}(Ω)` admits an extension `w ∈ W^{s,2}(WithLp 2 (ℝ × E₀))` equal to `u` everywhere on
`Ω` with `‖w‖_{L²}² + [w]_{W^{s,2}}² ≤ C (‖u‖_{L²(Ω)}² + [u]_{W^{s,2}(Ω)}²)`. -/
theorem exists_memWsp_univ_extension_of_isLipschitzDomainWith {E₀ : Type*}
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [MeasurableSpace E₀] [BorelSpace E₀]
    {Ω : Set (WithLp 2 (ℝ × E₀))} {L : ℝ≥0}
    (hΩ : Ω.IsLipschitzDomainWith L) (hb : Bornology.IsBounded Ω)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : WithLp 2 (ℝ × E₀) → ℝ, MemWsp 2 s Ω u →
      ∃ w : WithLp 2 (ℝ × E₀) → ℝ,
        MemWsp 2 s Set.univ w ∧
        (∀ y ∈ Ω, w y = u y) ∧
        ∫ y, |w y| ^ 2 ∂volume + (gagliardoEnergy 2 s Set.univ w).toReal ≤
          C * (∫ y in Ω, |u y| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω u).toReal) := by
  classical
  let M := WithLp 2 (ℝ × E₀)
  have hΩ_open : IsOpen Ω := ((Set.isLipschitzDomainWith_iff Ω L).1 hΩ).1
  obtain ⟨t, e, φ, a, b, ψ₀, ψ, hchart, hψ₀, hψ, hpart⟩ :=
    hΩ.exists_contDiff_partitionOfUnity hb
  obtain ⟨K₀, hK₀_nonneg, hψ₀_lip⟩ :=
    exists_lipschitz_bound_of_contDiff_compactSupport hψ₀.1 hψ₀.2.2.1
  have hψ₀_bdd : ∀ y : M, |ψ₀ y| ≤ 1 := fun y ↦ by
    have hy := hψ₀.2.1 ⟨y, rfl⟩
    exact abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
  obtain ⟨C₀_smul, hC₀_smul_pos, hsmul₀⟩ := exists_memWsp_smul_of_lipschitzOn (E := M) hs0 hs1
    zero_le_one hK₀_nonneg
  obtain ⟨C₀_ind, hC₀_ind_pos, hind₀⟩ := exists_memWsp_indicator_of_compact_subset (E := M) hs0
    hΩ_open hψ₀.2.2.1.isCompact hψ₀.2.2.2
  choose C_bdry hC_bdry_pos hC_bdry using fun x (hx : x ∈ t) ↦
    exists_memWsp_univ_chart_piece (hchart x hx).2.2.1 hΩ_open
      (hψ x hx).1 (hψ x hx).2.1 (hψ x hx).2.2.1 (hψ x hx).2.2.2 hs0 hs1
  set C₀ : ℝ := (1 + C₀_ind) * C₀_smul
  set C_sum : ℝ := C₀ + ∑ x : t, C_bdry x.1 x.2
  set N_tot : ℕ := t.card + 1
  set C : ℝ := (4 : ℝ) ^ N_tot * C_sum
  have hC_sum_pos : 0 < C_sum := by
    have hbd_nn : 0 ≤ ∑ x : t, C_bdry x.1 x.2 :=
      Finset.sum_nonneg fun x _ ↦ (hC_bdry_pos x.1 x.2).le
    have : 0 < C₀ := by positivity
    linarith
  refine ⟨C, by positivity, fun u hu ↦ ?_⟩
  have hΩ_inter : Ω ∩ Ω = Ω := inter_self Ω
  have huniv_inter : Set.univ ∩ Ω = Ω ∩ Ω := by rw [univ_inter, inter_self]
  obtain ⟨hsu₀_mem, hsu₀_bd⟩ := hsmul₀ hΩ_open.measurableSet
    (fun y _ ↦ hψ₀_bdd y) (fun y₁ _ y₂ _ ↦ hψ₀_lip y₁ y₂) hu
  have hw₀_zero : ∀ y ∈ Ω ∩ Ω, y ∉ tsupport ψ₀ → (ψ₀ • u) y = 0 := fun y _ hyS ↦ by
    have hψy : ψ₀ y = 0 := image_eq_zero_of_notMem_tsupport hyS
    simp [hψy]
  obtain ⟨hW₀_mem, hW₀_l2, hW₀_gag⟩ := hind₀ hΩ_open.measurableSet MeasurableSet.univ
    huniv_inter hw₀_zero (by simpa [hΩ_inter] using hsu₀_mem)
  set W₀ : M → ℝ := (Ω ∩ Ω).indicator (ψ₀ • u)
  have hW₀_bd : ∫ y : M, |W₀ y| ^ 2 ∂volume + (gagliardoEnergy 2 s Set.univ W₀).toReal ≤
      C₀ * (∫ y in Ω, |u y| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω u).toReal) := by
    have hW₀_l2' : ∫ y : M, |W₀ y| ^ 2 ∂volume = ∫ y in Ω, |(ψ₀ • u) y| ^ 2 ∂volume := by
      simpa [Measure.restrict_univ, hΩ_inter] using hW₀_l2
    have hW₀_gag' : (gagliardoEnergy 2 s Set.univ W₀).toReal ≤
        (gagliardoEnergy 2 s Ω (ψ₀ • u)).toReal + C₀_ind * ∫ y in Ω, |(ψ₀ • u) y| ^ 2 ∂volume := by
      simpa [hΩ_inter] using hW₀_gag
    have hsu_l2_nn : 0 ≤ ∫ y in Ω, |(ψ₀ • u) y| ^ 2 ∂volume := integral_abs_sq_nonneg _ _
    have hsu_gag_nn : 0 ≤ (gagliardoEnergy 2 s Ω (ψ₀ • u)).toReal := ENNReal.toReal_nonneg
    calc ∫ y : M, |W₀ y| ^ 2 ∂volume + (gagliardoEnergy 2 s Set.univ W₀).toReal
        ≤ (1 + C₀_ind) *
            (∫ y in Ω, |(ψ₀ • u) y| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω (ψ₀ • u)).toReal) := by
          rw [hW₀_l2']; nlinarith
      _ ≤ (1 + C₀_ind) * (C₀_smul * (∫ y in Ω, |u y| ^ 2 ∂volume +
            (gagliardoEnergy 2 s Ω u).toReal)) :=
          mul_le_mul_of_nonneg_left hsu₀_bd (by positivity)
      _ = C₀ * (∫ y in Ω, |u y| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω u).toReal) := by
          dsimp only [C₀]; ring
  choose W_bdry hW_mem hW_eq hW_bd using fun x : t ↦ hC_bdry x.1 x.2 u hu
  let pcs : Option t → M → ℝ := fun i ↦ i.elim W₀ W_bdry
  have hpcs_mem : ∀ i ∈ (Finset.univ : Finset (Option t)), MemWsp 2 s Set.univ (pcs i) := by
    rintro (_ | x) _
    · exact hW₀_mem
    · exact hW_mem x
  obtain ⟨hsum_mem, hsum_bd⟩ := memWsp_finset_sum_le (Finset.univ : Finset (Option t)) pcs hpcs_mem
  set w : M → ℝ := ∑ i : Option t, pcs i
  refine ⟨w, hsum_mem, fun y hyΩ ↦ ?_, ?_⟩
  · have hsum_apply : w y = W₀ y + ∑ x : t, W_bdry x y := by
      change (∑ i : Option t, pcs i) y = _
      rw [Finset.sum_apply, Fintype.sum_option]
      rfl
    have hW₀_val : W₀ y = ψ₀ y * u y := by
      change (Ω ∩ Ω).indicator (ψ₀ • u) y = ψ₀ y * u y
      rw [indicator_of_mem (⟨hyΩ, hyΩ⟩ : y ∈ Ω ∩ Ω)]
      rfl
    have hW_val : ∑ x : t, W_bdry x y = ∑ x : t, ψ x.1 y * u y :=
      Finset.sum_congr rfl fun x _ ↦ hW_eq x y hyΩ
    have hpart_coe : ψ₀ y + ∑ x : t, ψ x.1 y = 1 := by
      simpa only [Finset.sum_coe_sort t (fun x ↦ ψ x y)] using hpart y (subset_closure hyΩ)
    rw [hsum_apply, hW₀_val, hW_val, ← Finset.sum_mul, ← add_mul, hpart_coe, one_mul]
  · have hcard : (Finset.univ : Finset (Option t)).card = N_tot := by
      simp [N_tot]
    have hbd_sum : ∑ i : Option t,
          (∫ y in Set.univ, |pcs i y| ^ 2 ∂volume + (gagliardoEnergy 2 s Set.univ (pcs i)).toReal) ≤
        C_sum * (∫ y in Ω, |u y| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω u).toReal) := by
      rw [Fintype.sum_option]
      have h0' : ∫ y in Set.univ, |pcs none y| ^ 2 ∂volume +
            (gagliardoEnergy 2 s Set.univ (pcs none)).toReal ≤
          C₀ * (∫ y in Ω, |u y| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω u).toReal) := by
        simpa only [pcs, Option.elim_none, Measure.restrict_univ] using hW₀_bd
      have hb' : ∑ x : t, (∫ y in Set.univ, |pcs (some x) y| ^ 2 ∂volume +
            (gagliardoEnergy 2 s Set.univ (pcs (some x))).toReal) ≤
          (∑ x : t, C_bdry x.1 x.2) *
            (∫ y in Ω, |u y| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω u).toReal) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        simpa only [pcs, Option.elim_some, Measure.restrict_univ] using hW_bd x
      dsimp only [C_sum]
      linarith
    have hsum_bd' : ∫ y : M, |w y| ^ 2 ∂volume + (gagliardoEnergy 2 s Set.univ w).toReal ≤
        (4 : ℝ) ^ N_tot *
          ∑ i : Option t, (∫ y in Set.univ, |pcs i y| ^ 2 ∂volume +
            (gagliardoEnergy 2 s Set.univ (pcs i)).toReal) := by
      simpa only [Measure.restrict_univ, hcard] using hsum_bd
    calc ∫ y : M, |w y| ^ 2 ∂volume + (gagliardoEnergy 2 s Set.univ w).toReal
        ≤ (4 : ℝ) ^ N_tot *
            (C_sum * (∫ y in Ω, |u y| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω u).toReal)) :=
          hsum_bd'.trans (mul_le_mul_of_nonneg_left hbd_sum (by positivity))
      _ = C * (∫ y in Ω, |u y| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω u).toReal) := by
          dsimp only [C]; ring

/-- **Fractional Sobolev extension into `RealFracSobolev` on `WithLp 2 (ℝ × E₀)`**.
For any bounded Lipschitz domain `Ω ⊆ WithLp 2 (ℝ × E₀)` and `0 < s < 1`, there exists `C > 0`
such that every `u ∈ W^{s,2}(Ω)` admits `U : RealFracSobolev (WithLp 2 (ℝ × E₀)) s` with
`U.toLp =ᵐ[volume.restrict Ω] u` and
`‖U‖ ^ 2 ≤ C * (∫ x in Ω, |u x| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω u).toReal)`. -/
theorem exists_realFracSobolev_extension_of_isLipschitzDomainWith {E₀ : Type*}
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [MeasurableSpace E₀] [BorelSpace E₀]
    {Ω : Set (WithLp 2 (ℝ × E₀))} {L : ℝ≥0}
    (hΩ : Ω.IsLipschitzDomainWith L) (hb : Bornology.IsBounded Ω)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : WithLp 2 (ℝ × E₀) → ℝ, MemWsp 2 s Ω u →
      ∃ U : RealFracSobolev (WithLp 2 (ℝ × E₀)) s,
        (U.toLp : WithLp 2 (ℝ × E₀) → ℝ) =ᵐ[volume.restrict Ω] u ∧
        ‖U‖ ^ 2 ≤ C * (∫ x in Ω, |u x| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω u).toReal) := by
  let M := WithLp 2 (ℝ × E₀)
  obtain ⟨C_ext, hC_ext_pos, hext⟩ :=
    exists_memWsp_univ_extension_of_isLipschitzDomainWith hΩ hb hs0 hs1
  set C_univ : ℝ := max 1 ((RealFracSobolev.gagliardoConst M s).toReal)⁻¹
  have hC_univ_pos : 0 < C_univ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C_univ * C_ext, mul_pos hC_univ_pos hC_ext_pos, fun u hu ↦ ?_⟩
  obtain ⟨w, hw_mem, hw_eq, hw_bd⟩ := hext u hu
  let U : RealFracSobolev M s := RealFracSobolev.ofMemWspUniv hs0 hs1 hw_mem
  have hU_ae : (U.toLp : M → ℝ) =ᵐ[volume.restrict Ω] u := by
    have h1 : (U.toLp : M → ℝ) =ᵐ[volume.restrict Ω] w :=
      ae_restrict_of_ae (RealFracSobolev.ofMemWspUniv_toLp_ae hs0 hs1 hw_mem)
    refine h1.trans ?_
    filter_upwards [ae_restrict_mem ((Set.isLipschitzDomainWith_iff Ω L).1 hΩ).1.measurableSet]
      with y hy
    exact hw_eq y hy
  have hU_norm : ‖U‖ ^ 2 ≤ C_univ * (∫ y : M, |w y| ^ 2 ∂volume +
      (gagliardoEnergy 2 s Set.univ w).toReal) :=
    RealFracSobolev.norm_sq_ofMemWspUniv_le hs0 hs1 hw_mem
  refine ⟨U, hU_ae, ?_⟩
  calc ‖U‖ ^ 2 ≤ C_univ * (∫ y : M, |w y| ^ 2 ∂volume +
          (gagliardoEnergy 2 s Set.univ w).toReal) := hU_norm
    _ ≤ C_univ * (C_ext * (∫ y in Ω, |u y| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω u).toReal)) :=
        mul_le_mul_of_nonneg_left hw_bd hC_univ_pos.le
    _ = (C_univ * C_ext) * (∫ y in Ω, |u y| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω u).toReal) := by
        ring

private theorem exists_realFracSobolev_extension_of_linearIsometryEquiv {E₀ : Type*}
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [MeasurableSpace E₀] [BorelSpace E₀]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [Nontrivial F] [MeasurableSpace F] [BorelSpace F]
    (e : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E₀)) {Ω : Set F} (hΩ_meas : MeasurableSet Ω)
    {L : ℝ≥0} (himg_lip : (e '' Ω).IsLipschitzDomainWith L)
    (himg_bdd : Bornology.IsBounded (e '' Ω))
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : F → ℝ, MemWsp 2 s Ω u →
      ∃ U : RealFracSobolev F s,
        (U.toLp : F → ℝ) =ᵐ[volume.restrict Ω] u ∧
        ‖U‖ ^ 2 ≤ C * (∫ x in Ω, |u x| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω u).toReal) := by
  let M := WithLp 2 (ℝ × E₀)
  obtain ⟨C_ext, hC_ext_pos, hext⟩ :=
    exists_memWsp_univ_extension_of_isLipschitzDomainWith himg_lip himg_bdd hs0 hs1
  set C_univ : ℝ := max 1 ((RealFracSobolev.gagliardoConst F s).toReal)⁻¹
  have hC_univ_pos : 0 < C_univ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C_univ * C_ext, mul_pos hC_univ_pos hC_ext_pos, fun u hu ↦ ?_⟩
  let eA : F ≃ᵃⁱ[ℝ] M := e.toAffineIsometryEquiv
  have hu_img : MemWsp 2 s (eA '' Ω) (u ∘ eA.symm) :=
    (memWsp_image_affineIsometryEquiv_iff eA 2 s Ω u).mpr hu
  obtain ⟨w_M, hwM_mem, hwM_eq, hwM_bd⟩ := hext (u ∘ eA.symm) hu_img
  let w : F → ℝ := w_M ∘ eA
  have hw_mem : MemWsp 2 s Set.univ w := by
    have h1 := (memWsp_image_affineIsometryEquiv_iff eA.symm 2 s Set.univ w_M).mpr hwM_mem
    have himg_univ : eA.symm '' (Set.univ : Set M) = Set.univ :=
      Set.image_univ.trans eA.symm.surjective.range_eq
    rw [himg_univ] at h1
    simpa [w, Function.comp_def] using h1
  let U : RealFracSobolev F s := RealFracSobolev.ofMemWspUniv hs0 hs1 hw_mem
  have hU_ae : (U.toLp : F → ℝ) =ᵐ[volume.restrict Ω] u := by
    have h1 : (U.toLp : F → ℝ) =ᵐ[volume.restrict Ω] w :=
      ae_restrict_of_ae (RealFracSobolev.ofMemWspUniv_toLp_ae hs0 hs1 hw_mem)
    refine h1.trans ?_
    filter_upwards [ae_restrict_mem hΩ_meas] with x hx
    have he_inv : eA.symm (e x) = x := e.symm_apply_apply x
    simpa [w, eA, he_inv] using hwM_eq (e x) ⟨x, hx, rfl⟩
  have hw_l2 : ∫ x : F, |w x| ^ 2 ∂volume = ∫ z : M, |w_M z| ^ 2 ∂volume := by
    have heq := setIntegral_abs_sq_image_affineIsometryEquiv eA Set.univ w
    have himg_univ : eA '' (Set.univ : Set F) = Set.univ :=
      Set.image_univ.trans eA.surjective.range_eq
    simpa [himg_univ, w, Function.comp_def] using heq.symm
  have hw_gag : gagliardoEnergy 2 s Set.univ w = gagliardoEnergy 2 s Set.univ w_M := by
    have heq := gagliardoEnergy_image_affineIsometryEquiv eA 2 s Set.univ w
    have himg_univ : eA '' (Set.univ : Set F) = Set.univ :=
      Set.image_univ.trans eA.surjective.range_eq
    simpa [himg_univ, w, Function.comp_def] using heq.symm
  have hu_l2 : ∫ z in eA '' Ω, |(u ∘ eA.symm) z| ^ 2 ∂volume = ∫ x in Ω, |u x| ^ 2 ∂volume :=
    setIntegral_abs_sq_image_affineIsometryEquiv eA Ω u
  have hu_gag : gagliardoEnergy 2 s (eA '' Ω) (u ∘ eA.symm) = gagliardoEnergy 2 s Ω u :=
    gagliardoEnergy_image_affineIsometryEquiv eA 2 s Ω u
  have hU_norm : ‖U‖ ^ 2 ≤ C_univ * (∫ x : F, |w x| ^ 2 ∂volume +
      (gagliardoEnergy 2 s Set.univ w).toReal) :=
    RealFracSobolev.norm_sq_ofMemWspUniv_le hs0 hs1 hw_mem
  refine ⟨U, hU_ae, ?_⟩
  calc ‖U‖ ^ 2 ≤ C_univ * (∫ x : F, |w x| ^ 2 ∂volume +
          (gagliardoEnergy 2 s Set.univ w).toReal) := hU_norm
    _ = C_univ * (∫ z : M, |w_M z| ^ 2 ∂volume +
          (gagliardoEnergy 2 s Set.univ w_M).toReal) := by rw [hw_l2, hw_gag]
    _ ≤ C_univ * (C_ext * (∫ z in eA '' Ω, |(u ∘ eA.symm) z| ^ 2 ∂volume +
          (gagliardoEnergy 2 s (eA '' Ω) (u ∘ eA.symm)).toReal)) :=
        mul_le_mul_of_nonneg_left hwM_bd hC_univ_pos.le
    _ = (C_univ * C_ext) * (∫ x in Ω, |u x| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω u).toReal) := by
        rw [hu_l2, hu_gag]; ring

/-- **Fractional Sobolev extension on a bounded Lipschitz Euclidean domain `Ω ⊆ ℝ^N` (`N ≥ 1`)**.
For `0 < s < 1`, there exists `C > 0` depending only on `Ω`, `N`, and `s` such that every
`u ∈ W^{s,2}(Ω)` admits an extension `U : RealFracSobolev (EuclideanSpace ℝ (Fin N)) s` with
`U.toLp =ᵐ[volume.restrict Ω] u` and
`‖U‖ ^ 2 ≤ C * (∫ x in Ω, |u x| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω u).toReal)`. -/
theorem exists_realFracSobolev_extension_of_isBoundedLipschitzDomain {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsBoundedLipschitzDomain Ω)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin N) → ℝ, MemWsp 2 s Ω u →
      ∃ U : RealFracSobolev (EuclideanSpace ℝ (Fin N)) s,
        (U.toLp : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict Ω] u ∧
        ‖U‖ ^ 2 ≤ C * (∫ x in Ω, |u x| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω u).toReal) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, hN⟩ 1, 0, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x ⟨0, hN⟩) h
    simp at h0
  obtain ⟨L, himg_lip, himg_bdd⟩ :=
    TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hN
  exact exists_realFracSobolev_extension_of_linearIsometryEquiv
    (TauCeti.PDE.euclideanSplitEquiv hN) hΩ.isOpen.measurableSet himg_lip himg_bdd hs0 hs1

/-- **Fractional Sobolev extension on a smooth bounded Euclidean domain `Ω ⊆ ℝ^N` (`N ≥ 1`)**.
For `0 < s < 1`, there exists `C > 0` depending only on `Ω`, `N`, and `s` such that every
`u ∈ W^{s,2}(Ω)` admits an extension `U : RealFracSobolev (EuclideanSpace ℝ (Fin N)) s` with
`U.toLp =ᵐ[volume.restrict Ω] u` and
`‖U‖ ^ 2 ≤ C * (∫ x in Ω, |u x| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω u).toReal)`. -/
theorem exists_realFracSobolev_extension_of_isSmoothBoundedDomain {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin N) → ℝ, MemWsp 2 s Ω u →
      ∃ U : RealFracSobolev (EuclideanSpace ℝ (Fin N)) s,
        (U.toLp : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict Ω] u ∧
        ‖U‖ ^ 2 ≤ C * (∫ x in Ω, |u x| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω u).toReal) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, hN⟩ 1, 0, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x ⟨0, hN⟩) h
    simp at h0
  have himg_lip : (TauCeti.PDE.splitFirstCoordEquiv hN '' Ω).IsLipschitzDomainWith 1 :=
    TauCeti.PDE.isLipschitzDomainWith_image_of_isSmoothBoundedDomain hN hΩ
  have himg_bdd : Bornology.IsBounded (TauCeti.PDE.splitFirstCoordEquiv hN '' Ω) :=
    (TauCeti.PDE.splitFirstCoordEquiv hN).lipschitzWith.isBounded_image hΩ.isBounded
  exact exists_realFracSobolev_extension_of_linearIsometryEquiv
    (TauCeti.PDE.splitFirstCoordEquiv hN) hΩ.isOpen.measurableSet himg_lip himg_bdd hs0 hs1

end GlobalExtension

/-! ### Critical Sobolev inequality, `L^q` embeddings, and Rellich–Kondrachov compactness -/

section CriticalSobolevAndRellich

private theorem finrank_euclideanSpace_fin (N : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := by
  simp

private theorem one_le_of_two_mul_lt_fin {N : ℕ} {s : ℝ} (hs0 : 0 < s)
    (hN : 2 * s < (N : ℝ)) : 1 ≤ N := by
  by_contra hlt
  have hN0 : N = 0 := by omega
  subst hN0
  simp only [Nat.cast_zero] at hN
  linarith

private theorem setIntegral_abs_rpow_eq_eLpNorm_toReal_rpow {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {f : E → ℝ} {q : ℝ} (hq : 0 < q)
    (hf : MemLp f (ENNReal.ofReal q) μ) :
    (∫ x : E, |f x| ^ q ∂μ) = (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ q := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hq_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq.le
  have hint : Integrable (fun x ↦ |f x| ^ q) μ := by
    simpa only [hq_toReal, Real.norm_eq_abs] using
      hf.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
  have heq : (eLpNorm f (ENNReal.ofReal q) μ) ^ q =
      ∫⁻ x : E, ENNReal.ofReal (|f x| ^ q) ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      hq_toReal, one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
  rw [ENNReal.toReal_rpow, heq,
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity)]

private theorem exists_memLp_and_integral_le_of_extension {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_fin : volume Ω < ⊤)
    {s : ℝ} (hs0 : 0 < s) (hN : 2 * s < (N : ℝ))
    (hext : ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin N) → ℝ, MemWsp 2 s Ω u →
      ∃ U : RealFracSobolev (EuclideanSpace ℝ (Fin N)) s,
        (U.toLp : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict Ω] u ∧
        ‖U‖ ^ 2 ≤ C * (∫ x in Ω, |u x| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω u).toReal))
    {q : ℝ} (hq1 : 1 ≤ q)
    (hq_crit : q ≤ RealFracSobolev.critExp (EuclideanSpace ℝ (Fin N)) s) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin N) → ℝ, MemWsp 2 s Ω u →
      MemLp u (ENNReal.ofReal q) (volume.restrict Ω) ∧
      (∫ x in Ω, |u x| ^ q ∂volume) ^ (2 / q) ≤
        C * (∫ x in Ω, |u x| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω u).toReal) := by
  let E := EuclideanSpace ℝ (Fin N)
  have hN_fin : 2 * s < (Module.finrank ℝ E : ℝ) := by
    rw [finrank_euclideanSpace_fin]; exact hN
  have hq_pos : 0 < q := by linarith
  by_cases hq2 : 2 ≤ q
  · obtain ⟨C_ext, hC_ext_pos, hC_ext⟩ := hext
    obtain ⟨C_sob, hC_sob_pos, hC_sob⟩ :=
      RealFracSobolev.exists_eLpNorm_le_mul_norm (E := E) hs0 hN_fin hq2 hq_crit
    refine ⟨C_sob ^ 2 * C_ext, mul_pos (sq_pos_of_pos hC_sob_pos) hC_ext_pos, fun u hu ↦ ?_⟩
    obtain ⟨U, hU_ae, hU_norm⟩ := hC_ext u hu
    have hU_mem : MemLp (U.toLp : E → ℝ) (ENNReal.ofReal q) (volume.restrict Ω) :=
      (RealFracSobolev.memLp_of_le_critExp hs0 hN_fin hq2 hq_crit U).restrict Ω
    have hu_mem : MemLp u (ENNReal.ofReal q) (volume.restrict Ω) := hU_mem.ae_eq hU_ae
    refine ⟨hu_mem, ?_⟩
    have heLp_le : (eLpNorm u (ENNReal.ofReal q) (volume.restrict Ω)).toReal ≤ C_sob * ‖U‖ := by
      have h1 : eLpNorm u (ENNReal.ofReal q) (volume.restrict Ω) ≤
          ENNReal.ofReal C_sob * ENNReal.ofReal ‖U‖ := by
        rw [← eLpNorm_congr_ae hU_ae]
        exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hC_sob U)
      have h2 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_sob_pos.le,
        ENNReal.toReal_ofReal (norm_nonneg U)] at h2
    have hpow_eq : (∫ x in Ω, |u x| ^ q ∂volume) ^ (2 / q) =
        (eLpNorm u (ENNReal.ofReal q) (volume.restrict Ω)).toReal ^ 2 := by
      rw [setIntegral_abs_rpow_eq_eLpNorm_toReal_rpow hq_pos hu_mem,
        ← Real.rpow_mul ENNReal.toReal_nonneg, mul_div_cancel₀ _ hq_pos.ne', Real.rpow_two]
    have hsq : (eLpNorm u (ENNReal.ofReal q) (volume.restrict Ω)).toReal ^ 2 ≤
        (C_sob * ‖U‖) ^ 2 :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg heLp_le 2
    rw [hpow_eq]
    calc (eLpNorm u (ENNReal.ofReal q) (volume.restrict Ω)).toReal ^ 2
        ≤ C_sob ^ 2 * ‖U‖ ^ 2 := by simpa [mul_pow] using hsq
      _ ≤ C_sob ^ 2 * (C_ext * (∫ x in Ω, |u x| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω u).toReal)) :=
          mul_le_mul_of_nonneg_left hU_norm (sq_nonneg C_sob)
      _ = (C_sob ^ 2 * C_ext) *
            (∫ x in Ω, |u x| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω u).toReal) := by ring
  · have hq_lt2 : q < 2 := lt_of_not_ge hq2
    set μΩ : Measure E := volume.restrict Ω
    set C : ℝ := (volume Ω).toReal ^ (2 / q - 1) + 1
    have hμΩ_univ : μΩ Set.univ = volume Ω := Measure.restrict_apply_univ Ω
    have hC_pos : 0 < C := by positivity
    refine ⟨C, hC_pos, fun u hu ↦ ?_⟩
    have hq_le2 : ENNReal.ofReal q ≤ (2 : ℝ≥0∞) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      exact ENNReal.ofReal_le_ofReal hq_lt2.le
    have : IsFiniteMeasure μΩ := isFiniteMeasure_restrict.mpr hΩ_fin.ne
    have hu2 : MemLp u 2 μΩ := by simpa only [ENNReal.ofReal_ofNat] using hu.memLp
    have hu_mem : MemLp u (ENNReal.ofReal q) μΩ :=
      hu2.mono_exponent hq_le2
    refine ⟨hu_mem, ?_⟩
    have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μΩ) (f := u)
      hq_le2 hu_mem.aestronglyMeasurable
    simp only [hμΩ_univ, ENNReal.toReal_ofReal hq_pos.le, ENNReal.toReal_ofNat] at hholder
    have hexp_nn : 0 ≤ 1 / q - 1 / 2 := sub_nonneg.mpr (one_div_le_one_div_of_le hq_pos hq_lt2.le)
    have htop : eLpNorm u 2 μΩ * volume Ω ^ (1 / q - 1 / 2) ≠ ⊤ :=
      ENNReal.mul_ne_top hu2.eLpNorm_ne_top (ENNReal.rpow_ne_top_of_nonneg hexp_nn hΩ_fin.ne)
    have hreal : (eLpNorm u (ENNReal.ofReal q) μΩ).toReal ≤
        (eLpNorm u 2 μΩ).toReal * (volume Ω).toReal ^ (1 / q - 1 / 2) := by
      have h := ENNReal.toReal_mono htop hholder
      rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at h
    have hl2_eq : (eLpNorm u 2 μΩ).toReal ^ 2 = ∫ x in Ω, |u x| ^ 2 ∂volume := by
      have h := setIntegral_abs_rpow_eq_eLpNorm_toReal_rpow zero_lt_two
        (by simpa only [ENNReal.ofReal_ofNat] using hu2)
      simp only [ENNReal.ofReal_ofNat, Real.rpow_two] at h
      exact h.symm
    have hpow_eq : (∫ x in Ω, |u x| ^ q ∂volume) ^ (2 / q) =
        (eLpNorm u (ENNReal.ofReal q) μΩ).toReal ^ 2 := by
      rw [setIntegral_abs_rpow_eq_eLpNorm_toReal_rpow hq_pos hu_mem,
        ← Real.rpow_mul ENNReal.toReal_nonneg, mul_div_cancel₀ _ hq_pos.ne', Real.rpow_two]
    have hsq : (eLpNorm u (ENNReal.ofReal q) μΩ).toReal ^ 2 ≤
        (volume Ω).toReal ^ (2 / q - 1) * ∫ x in Ω, |u x| ^ 2 ∂volume := by
      have h1 := pow_le_pow_left₀ ENNReal.toReal_nonneg hreal 2
      rw [mul_pow, hl2_eq, ← Real.rpow_natCast ((volume Ω).toReal ^ (1 / q - 1 / 2)) 2,
        ← Real.rpow_mul ENNReal.toReal_nonneg] at h1
      have hexp_eq : (1 / q - 1 / 2) * (2 : ℕ) = 2 / q - 1 := by
        push_cast; field_simp [hq_pos.ne']
      rw [hexp_eq, mul_comm] at h1
      exact h1
    rw [hpow_eq]
    have hΩ_nn : 0 ≤ (volume Ω).toReal ^ (2 / q - 1) := Real.rpow_nonneg ENNReal.toReal_nonneg _
    have hint_nn : 0 ≤ ∫ x in Ω, |u x| ^ 2 ∂volume := integral_abs_sq_nonneg _ _
    have hgag_nn : 0 ≤ (gagliardoEnergy 2 s Ω u).toReal := ENNReal.toReal_nonneg
    nlinarith

private theorem exists_subseq_tendsto_lp_of_extension {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_meas : MeasurableSet Ω) (hΩ_fin : volume Ω < ⊤)
    {s : ℝ} (hs0 : 0 < s) (hN : 2 * s < (N : ℝ))
    (hext : ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin N) → ℝ, MemWsp 2 s Ω u →
      ∃ U : RealFracSobolev (EuclideanSpace ℝ (Fin N)) s,
        (U.toLp : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict Ω] u ∧
        ‖U‖ ^ 2 ≤ C * (∫ x in Ω, |u x| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω u).toReal))
    {q : ℝ} (hq1 : 1 ≤ q)
    (hqr : q < RealFracSobolev.critExp (EuclideanSpace ℝ (Fin N)) s)
    {u : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} {M : ℝ}
    (hu : ∀ n, MemWsp 2 s Ω (u n) ∧
      ∫ x in Ω, |u n x| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω (u n)).toReal ≤ M) :
    ∃ (v : Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω)) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ k, MemLp (u (φ k)) (ENNReal.ofReal q) (volume.restrict Ω)) ∧
      Tendsto (fun k ↦ ∫ x in Ω, |u (φ k) x - v x| ^ q ∂volume) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ eLpNorm (fun x ↦ u (φ k) x - v x) (ENNReal.ofReal q) (volume.restrict Ω))
        atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin N)
  have hN_fin : 2 * s < (Module.finrank ℝ E : ℝ) := by
    rw [finrank_euclideanSpace_fin]; exact hN
  have hq_pos : 0 < q := by linarith
  obtain ⟨C, hC_pos, hC⟩ := hext
  choose U hU_ae hU_norm using fun n ↦ hC (u n) (hu n).1
  have hU_bdd : ∃ B : ℝ, ∀ n, ‖U n‖ ≤ B := by
    refine ⟨Real.sqrt (C * max M 0), fun n ↦ ?_⟩
    have h1 : ‖U n‖ ^ 2 ≤ C * max M 0 :=
      (hU_norm n).trans (mul_le_mul_of_nonneg_left ((hu n).2.trans (le_max_left M 0)) hC_pos.le)
    exact le_of_sq_le_sq (h1.trans_eq (Real.sq_sqrt (by positivity)).symm)
      (Real.sqrt_nonneg _)
  obtain ⟨U₀, φ, hφ, hweak⟩ := RealFracSobolev.exists_weak_tendsto_subseq hU_bdd
  set r : ℝ := max q 2
  have hr2 : 2 ≤ r := le_max_right q 2
  have hqr_le : q ≤ r := le_max_left q 2
  have hr_lt : r < RealFracSobolev.critExp E s :=
    max_lt hqr (RealFracSobolev.two_lt_critExp hs0 hN_fin)
  have hr_pos : 0 < r := by linarith
  have hr_lim := RealFracSobolev.tendsto_setIntegral_abs_sub_rpow_zero_of_measure_lt_top
    hs0 hN_fin hr2 hr_lt hΩ_meas hΩ_fin hweak
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ_fin.ne
  have hU₀_mem : MemLp (U₀.toLp : E → ℝ) (ENNReal.ofReal q) (volume.restrict Ω) := by
    have hU₀_r : MemLp (U₀.toLp : E → ℝ) (ENNReal.ofReal r) (volume.restrict Ω) :=
      (RealFracSobolev.memLp_of_le_critExp hs0 hN_fin hr2 hr_lt.le U₀).restrict Ω
    exact hU₀_r.mono_exponent (ENNReal.ofReal_le_ofReal hqr_le)
  let v : Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω) := hU₀_mem.toLp _
  have hv_ae : (v : E → ℝ) =ᵐ[volume.restrict Ω] U₀.toLp := hU₀_mem.coeFn_toLp
  have hu_mem : ∀ n, MemLp (u n) (ENNReal.ofReal q) (volume.restrict Ω) := fun n ↦ by
    have hUn_r : MemLp ((U n).toLp : E → ℝ) (ENNReal.ofReal r) (volume.restrict Ω) :=
      (RealFracSobolev.memLp_of_le_critExp hs0 hN_fin hr2 hr_lt.le (U n)).restrict Ω
    exact (hUn_r.mono_exponent (ENNReal.ofReal_le_ofReal hqr_le)).ae_eq (hU_ae n)
  have heq_r : ∀ k : ℕ,
      ∫ x in Ω, |u (φ k) x - v x| ^ r ∂volume =
      ∫ x in Ω, |(U (φ k)).toLp x - U₀.toLp x| ^ r ∂volume := fun k ↦ by
    refine setIntegral_congr_ae hΩ_meas ?_
    filter_upwards [(ae_restrict_iff' hΩ_meas).mp (hU_ae (φ k)),
      (ae_restrict_iff' hΩ_meas).mp hv_ae] with x hx1 hx2 hxΩ
    rw [hx1 hxΩ, hx2 hxΩ]
  have hr_u_lim : Tendsto (fun k ↦ ∫ x in Ω, |u (φ k) x - v x| ^ r ∂volume) atTop (𝓝 0) := by
    simpa only [heq_r] using hr_lim
  have heLp_r_lim :
      Tendsto (fun k ↦ eLpNorm (fun x ↦ u (φ k) x - v x) (ENNReal.ofReal r) (volume.restrict Ω))
        atTop (𝓝 0) := by
    have hmem_diff_r : ∀ k, MemLp (fun x ↦ u (φ k) x - v x) (ENNReal.ofReal r)
        (volume.restrict Ω) := fun k ↦ by
      have h1 : MemLp ((U (φ k)).toLp : E → ℝ) (ENNReal.ofReal r) (volume.restrict Ω) :=
        (RealFracSobolev.memLp_of_le_critExp hs0 hN_fin hr2 hr_lt.le (U (φ k))).restrict Ω
      have h2 : MemLp (U₀.toLp : E → ℝ) (ENNReal.ofReal r) (volume.restrict Ω) :=
        (RealFracSobolev.memLp_of_le_critExp hs0 hN_fin hr2 hr_lt.le U₀).restrict Ω
      refine (h1.sub h2).ae_eq ?_
      filter_upwards [hU_ae (φ k), hv_ae] with x hx1 hx2
      change ((U (φ k)).toLp : E → ℝ) x - U₀.toLp x = u (φ k) x - v x
      rw [hx1, hx2]
    have heLp_eq : ∀ k, eLpNorm (fun x ↦ u (φ k) x - v x) (ENNReal.ofReal r) (volume.restrict Ω) =
        ENNReal.ofReal ((∫ x in Ω, |u (φ k) x - v x| ^ r ∂volume) ^ (1 / r)) := fun k ↦ by
      have h := setIntegral_abs_rpow_eq_eLpNorm_toReal_rpow hr_pos (hmem_diff_r k)
      have hr_pow : (∫ x in Ω, |u (φ k) x - v x| ^ r ∂volume) ^ (1 / r) =
          (eLpNorm (fun x ↦ u (φ k) x - v x) (ENNReal.ofReal r) (volume.restrict Ω)).toReal := by
        rw [h, ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hr_pos.ne', Real.rpow_one]
      rw [hr_pow, ENNReal.ofReal_toReal (hmem_diff_r k).eLpNorm_ne_top]
    simp_rw [heLp_eq]
    have hr1 : Tendsto (fun k ↦ (∫ x in Ω, |u (φ k) x - v x| ^ r ∂volume) ^ (1 / r))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow (one_div_pos.mpr hr_pos).ne'] using
        (Real.continuous_rpow_const (one_div_pos.mpr hr_pos).le).continuousAt.tendsto.comp
          hr_u_lim
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr1
  have heLp_q_lim :
      Tendsto (fun k ↦ eLpNorm (fun x ↦ u (φ k) x - v x) (ENNReal.ofReal q) (volume.restrict Ω))
        atTop (𝓝 0) := by
    have hle : ∀ k, eLpNorm (fun x ↦ u (φ k) x - v x) (ENNReal.ofReal q) (volume.restrict Ω) ≤
        eLpNorm (fun x ↦ u (φ k) x - v x) (ENNReal.ofReal r) (volume.restrict Ω) *
          volume Ω ^ (1 / q - 1 / r) := fun k ↦ by
      have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict Ω)
        (f := fun x ↦ u (φ k) x - v x) (ENNReal.ofReal_le_ofReal hqr_le)
        ((hu_mem (φ k)).sub (Lp.memLp v)).aestronglyMeasurable
      simpa only [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hq_pos.le,
        ENNReal.toReal_ofReal hr_pos.le] using hholder
    have htop : volume Ω ^ (1 / q - 1 / r) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hq_pos hqr_le))
        hΩ_fin.ne
    have hrhs : Tendsto (fun k ↦
        eLpNorm (fun x ↦ u (φ k) x - v x) (ENNReal.ofReal r) (volume.restrict Ω) *
          volume Ω ^ (1 / q - 1 / r)) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        ENNReal.Tendsto.mul_const heLp_r_lim (Or.inr htop)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ by positivity) hle
  have hint_q_lim : Tendsto (fun k ↦ ∫ x in Ω, |u (φ k) x - v x| ^ q ∂volume) atTop (𝓝 0) := by
    have heq : ∀ k, ∫ x in Ω, |u (φ k) x - v x| ^ q ∂volume =
        (eLpNorm (fun x ↦ u (φ k) x - v x) (ENNReal.ofReal q) (volume.restrict Ω)).toReal ^ q :=
      fun k ↦ setIntegral_abs_rpow_eq_eLpNorm_toReal_rpow hq_pos ((hu_mem (φ k)).sub (Lp.memLp v))
    simp_rw [heq]
    have htoReal : Tendsto (fun k ↦
        (eLpNorm (fun x ↦ u (φ k) x - v x) (ENNReal.ofReal q) (volume.restrict Ω)).toReal)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp heLp_q_lim
    simpa only [Function.comp_def, Real.zero_rpow hq_pos.ne'] using
      (Real.continuous_rpow_const hq_pos.le).continuousAt.tendsto.comp htoReal
  exact ⟨v, φ, hφ, fun k ↦ hu_mem (φ k), hint_q_lim, heLp_q_lim⟩

/-- **Critical fractional Sobolev inequality on a bounded Lipschitz domain `Ω ⊆ ℝ^N`**.
When `0 < s < 1` and `2 * s < N`, every `u ∈ W^{s,2}(Ω)` belongs to `L^{2^*_s}(Ω)` with
`(∫_Ω |u|^{2^*_s})^{2 / 2^*_s} ≤ C (∫_Ω |u|² + [u]_{W^{s,2}(Ω)}²)`. -/
theorem exists_critExp_integral_le_of_isBoundedLipschitzDomain {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsBoundedLipschitzDomain Ω)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ)) :
    let q_star := RealFracSobolev.critExp (EuclideanSpace ℝ (Fin N)) s
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin N) → ℝ, MemWsp 2 s Ω u →
      MemLp u (ENNReal.ofReal q_star) (volume.restrict Ω) ∧
      (∫ x in Ω, |u x| ^ q_star ∂volume) ^ (2 / q_star) ≤
        C * (∫ x in Ω, |u x| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω u).toReal) := by
  have hN1 : 1 ≤ N := one_le_of_two_mul_lt_fin hs0 hN
  have hN_fin : 2 * s < (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) := by
    rw [finrank_euclideanSpace_fin]; exact hN
  exact exists_memLp_and_integral_le_of_extension
    (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top hs0 hN
    (exists_realFracSobolev_extension_of_isBoundedLipschitzDomain hN1 hΩ hs0 hs1)
    (one_le_two.trans (RealFracSobolev.two_lt_critExp hs0 hN_fin).le) le_rfl

/-- **Critical fractional Sobolev inequality on a smooth bounded domain `Ω ⊆ ℝ^N`**.
When `0 < s < 1` and `2 * s < N`, every `u ∈ W^{s,2}(Ω)` belongs to `L^{2^*_s}(Ω)` with
`(∫_Ω |u|^{2^*_s})^{2 / 2^*_s} ≤ C (∫_Ω |u|² + [u]_{W^{s,2}(Ω)}²)`. -/
theorem exists_critExp_integral_le_of_isSmoothBoundedDomain {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ)) :
    let q_star := RealFracSobolev.critExp (EuclideanSpace ℝ (Fin N)) s
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin N) → ℝ, MemWsp 2 s Ω u →
      MemLp u (ENNReal.ofReal q_star) (volume.restrict Ω) ∧
      (∫ x in Ω, |u x| ^ q_star ∂volume) ^ (2 / q_star) ≤
        C * (∫ x in Ω, |u x| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω u).toReal) := by
  have hN1 : 1 ≤ N := one_le_of_two_mul_lt_fin hs0 hN
  have hN_fin : 2 * s < (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) := by
    rw [finrank_euclideanSpace_fin]; exact hN
  exact exists_memLp_and_integral_le_of_extension hΩ.isBounded.measure_lt_top hs0 hN
    (exists_realFracSobolev_extension_of_isSmoothBoundedDomain hN1 hΩ hs0 hs1)
    (one_le_two.trans (RealFracSobolev.two_lt_critExp hs0 hN_fin).le) le_rfl

/-- **Intermediate `L^q(Ω)` embedding on a bounded Lipschitz domain `Ω ⊆ ℝ^N`** for every
`1 ≤ q ≤ 2^*_s` (`0 < s < 1`, `2 * s < N`). -/
theorem exists_memLp_and_integral_le_of_isBoundedLipschitzDomain {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsBoundedLipschitzDomain Ω)
    {s q : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ))
    (hq1 : 1 ≤ q) (hq_crit : q ≤ RealFracSobolev.critExp (EuclideanSpace ℝ (Fin N)) s) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin N) → ℝ, MemWsp 2 s Ω u →
      MemLp u (ENNReal.ofReal q) (volume.restrict Ω) ∧
      (∫ x in Ω, |u x| ^ q ∂volume) ^ (2 / q) ≤
        C * (∫ x in Ω, |u x| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω u).toReal) :=
  exists_memLp_and_integral_le_of_extension
    (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top hs0 hN
    (exists_realFracSobolev_extension_of_isBoundedLipschitzDomain
      (one_le_of_two_mul_lt_fin hs0 hN) hΩ hs0 hs1)
    hq1 hq_crit

/-- **Intermediate `L^q(Ω)` embedding on a smooth bounded domain `Ω ⊆ ℝ^N`** for every
`1 ≤ q ≤ 2^*_s` (`0 < s < 1`, `2 * s < N`). -/
theorem exists_memLp_and_integral_le_of_isSmoothBoundedDomain {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {s q : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ))
    (hq1 : 1 ≤ q) (hq_crit : q ≤ RealFracSobolev.critExp (EuclideanSpace ℝ (Fin N)) s) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin N) → ℝ, MemWsp 2 s Ω u →
      MemLp u (ENNReal.ofReal q) (volume.restrict Ω) ∧
      (∫ x in Ω, |u x| ^ q ∂volume) ^ (2 / q) ≤
        C * (∫ x in Ω, |u x| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω u).toReal) :=
  exists_memLp_and_integral_le_of_extension hΩ.isBounded.measure_lt_top hs0 hN
    (exists_realFracSobolev_extension_of_isSmoothBoundedDomain
      (one_le_of_two_mul_lt_fin hs0 hN) hΩ hs0 hs1)
    hq1 hq_crit

/-- **Subcritical Rellich--Kondrachov compactness on a bounded Lipschitz domain `Ω ⊆ ℝ^N`**:
for `0 < s < 1`, `2 * s < N`, and `1 ≤ q < 2^*_s`, every sequence bounded in `W^{s,2}(Ω)` admits
a subsequence converging strongly in `L^q(Ω)`. -/
theorem exists_subseq_tendsto_lp_of_isBoundedLipschitzDomain {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsBoundedLipschitzDomain Ω)
    {s q : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ))
    (hq1 : 1 ≤ q) (hqr : q < RealFracSobolev.critExp (EuclideanSpace ℝ (Fin N)) s)
    {u : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} {M : ℝ}
    (hu : ∀ n, MemWsp 2 s Ω (u n) ∧
      ∫ x in Ω, |u n x| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω (u n)).toReal ≤ M) :
    ∃ (v : Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω)) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ k, MemLp (u (φ k)) (ENNReal.ofReal q) (volume.restrict Ω)) ∧
      Tendsto (fun k ↦ ∫ x in Ω, |u (φ k) x - v x| ^ q ∂volume) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ eLpNorm (fun x ↦ u (φ k) x - v x) (ENNReal.ofReal q) (volume.restrict Ω))
        atTop (𝓝 0) :=
  exists_subseq_tendsto_lp_of_extension hΩ.isOpen.measurableSet
    (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top hs0 hN
    (exists_realFracSobolev_extension_of_isBoundedLipschitzDomain
      (one_le_of_two_mul_lt_fin hs0 hN) hΩ hs0 hs1)
    hq1 hqr hu

/-- **Subcritical Rellich--Kondrachov compactness on a smooth bounded domain `Ω ⊆ ℝ^N`**:
for `0 < s < 1`, `2 * s < N`, and `1 ≤ q < 2^*_s`, every sequence bounded in `W^{s,2}(Ω)` admits
a subsequence converging strongly in `L^q(Ω)`. -/
theorem exists_subseq_tendsto_lp_of_isSmoothBoundedDomain {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {s q : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ))
    (hq1 : 1 ≤ q) (hqr : q < RealFracSobolev.critExp (EuclideanSpace ℝ (Fin N)) s)
    {u : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} {M : ℝ}
    (hu : ∀ n, MemWsp 2 s Ω (u n) ∧
      ∫ x in Ω, |u n x| ^ 2 ∂volume + (gagliardoEnergy 2 s Ω (u n)).toReal ≤ M) :
    ∃ (v : Lp ℝ (ENNReal.ofReal q) (volume.restrict Ω)) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ k, MemLp (u (φ k)) (ENNReal.ofReal q) (volume.restrict Ω)) ∧
      Tendsto (fun k ↦ ∫ x in Ω, |u (φ k) x - v x| ^ q ∂volume) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ eLpNorm (fun x ↦ u (φ k) x - v x) (ENNReal.ofReal q) (volume.restrict Ω))
        atTop (𝓝 0) :=
  exists_subseq_tendsto_lp_of_extension hΩ.isOpen.measurableSet hΩ.isBounded.measure_lt_top hs0 hN
    (exists_realFracSobolev_extension_of_isSmoothBoundedDomain
      (one_le_of_two_mul_lt_fin hs0 hN) hΩ hs0 hs1)
    hq1 hqr hu

end CriticalSobolevAndRellich

/-! ### Concrete positive and negative witnesses -/

section Witnesses

/-- Positive intended-domain witness: on the open unit ball `ball 0 1 ⊆ ℝ³`, the constant
function `1` belongs to `MemWsp 2 s (ball 0 1)` (`0 < s < 1`) and extends to a nonzero element
`U : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) s` agreeing almost everywhere with `1` on
`ball 0 1`. -/
theorem exists_realFracSobolev_extension_unitBall_fin3 {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 1
    MemWsp 2 s Ω (fun _ ↦ 1) ∧
    ∃ U : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) s,
      U ≠ 0 ∧ (U.toLp : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict Ω] (fun _ ↦ 1) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 1
  have hΩ_sm : TauCeti.PDE.IsSmoothBoundedDomain Ω :=
    TauCeti.PDE.isSmoothBoundedDomain_ball (0 : EuclideanSpace ℝ (Fin 3)) one_pos
  have hu : MemWsp 2 s Ω (fun _ ↦ 1) :=
    memWsp_const_of_measure_lt_top zero_lt_two s hΩ_sm.isBounded.measure_lt_top 1
  obtain ⟨_, _, hext⟩ :=
    exists_realFracSobolev_extension_of_isSmoothBoundedDomain (by norm_num : 1 ≤ 3) hΩ_sm hs0 hs1
  obtain ⟨U, hU_ae, _⟩ := hext (fun _ ↦ 1) hu
  refine ⟨hu, U, fun h0 ↦ ?_, hU_ae⟩
  have hvol_pos : (0 : ℝ≥0∞) < volume Ω :=
    isOpen_ball.measure_pos volume ⟨0, mem_ball_self one_pos⟩
  have hzero_ae : False := by
    have hae : ∀ᵐ x ∂volume.restrict Ω, (0 : ℝ) = 1 := by
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 (volume : Measure _)), hU_ae]
        with x hx0 hx1
      have hU0 : (U.toLp : EuclideanSpace ℝ (Fin 3) → ℝ) = (0 : Lp ℝ 2 (volume : Measure _)) := by
        rw [h0]; rfl
      rw [← hx1, hU0, hx0]; rfl
    have hset : {x : EuclideanSpace ℝ (Fin 3) | ¬ (0 : ℝ) = 1} = Set.univ := by
      ext x; simp
    rw [ae_iff, hset, Measure.restrict_apply_univ] at hae
    exact hvol_pos.ne' hae
  exact hzero_ae

/-- Negative counterexample: for any `N ≥ 1`, `s : ℝ`, and `c ≠ 0`, no element
`U : RealFracSobolev (EuclideanSpace ℝ (Fin N)) s` satisfies `U.toLp =ᵐ[volume] fun _ ↦ c`. -/
theorem not_exists_realFracSobolev_ae_eq_const {N : ℕ} (hN : 1 ≤ N) (s : ℝ) {c : ℝ}
    (hc : c ≠ 0) :
    ¬ ∃ U : RealFracSobolev (EuclideanSpace ℝ (Fin N)) s,
      (U.toLp : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume] (fun _ ↦ c) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, hN⟩ 1, 0, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x ⟨0, hN⟩) h
    simp at h0
  rintro ⟨U, hU⟩
  have hmem : MemLp (fun _ : EuclideanSpace ℝ (Fin N) ↦ c) 2 volume :=
    (Lp.memLp U.toLp).ae_eq hU
  have hlt := hmem.eLpNorm_lt_top
  have hμne : (volume : Measure (EuclideanSpace ℝ (Fin N))) ≠ 0 := NeZero.ne volume
  have huniv : (volume : Measure (EuclideanSpace ℝ (Fin N))) Set.univ = ⊤ := by
    by_contra hne
    set M : ℝ := ((volume : Measure (EuclideanSpace ℝ (Fin N))) Set.univ).toReal
    have hω_pos : (0 : ℝ≥0∞) < volume (ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
      isOpen_ball.measure_pos volume ⟨0, mem_ball_self one_pos⟩
    have hω : 0 < (volume : Measure (EuclideanSpace ℝ (Fin N))).real (ball 0 1) :=
      ENNReal.toReal_pos hω_pos.ne' measure_ball_lt_top.ne
    set R : ℝ := max 1 ((M + 1) / (volume : Measure (EuclideanSpace ℝ (Fin N))).real (ball 0 1))
    have hR : 1 ≤ R := le_max_left _ _
    have hball : (volume : Measure (EuclideanSpace ℝ (Fin N))).real (ball 0 R) ≤ M :=
      ENNReal.toReal_mono hne (measure_mono (Set.subset_univ _))
    have hpow : R ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) =
        R * R ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) - 1) := by
      have hn : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) :=
        Module.finrank_pos (R := ℝ) (M := EuclideanSpace ℝ (Fin N))
      conv_lhs => rw [← Nat.sub_add_cancel hn]
      rw [pow_add, pow_one, mul_comm]
    have hpow_ge : R ≤ R ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
      rw [hpow]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR)
    have hcalc : M + 1 ≤ (volume : Measure (EuclideanSpace ℝ (Fin N))).real (ball 0 R) := by
      rw [measureReal_def, Measure.addHaar_ball volume (0 : EuclideanSpace ℝ (Fin N))
        (by positivity), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ← measureReal_def]
      calc M + 1 = ((M + 1) / (volume : Measure (EuclideanSpace ℝ (Fin N))).real (ball 0 1)) *
            (volume : Measure (EuclideanSpace ℝ (Fin N))).real (ball 0 1) :=
          (div_mul_cancel₀ (M + 1) hω.ne').symm
        _ ≤ R * (volume : Measure (EuclideanSpace ℝ (Fin N))).real (ball 0 1) := by
            gcongr; exact le_max_right _ _
        _ ≤ R ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) *
              (volume : Measure (EuclideanSpace ℝ (Fin N))).real (ball 0 1) := by gcongr
    linarith
  rw [eLpNorm_const c two_ne_zero hμne, huniv] at hlt
  have hpos : (0 : ℝ) < 1 / (2 : ℝ≥0∞).toReal := by norm_num
  rw [ENNReal.top_rpow_of_pos hpos, ENNReal.mul_top (by simp [hc])] at hlt
  exact lt_irrefl ⊤ hlt

/-- Combined localization sharpness witness: for `N ≥ 1`, `0 < s < 1`, and `c ≠ 0`, the constant
function `c` lies in `MemWsp 2 s (ball 0 1)` on `EuclideanSpace ℝ (Fin N)` yet admits no
`RealFracSobolev` representative equal to `c` almost everywhere on the whole space, showing that
every `H^s` extension of `c` from `ball 0 1` must decay outside `ball 0 1`. -/
theorem memWsp_ball_and_not_exists_realFracSobolev_const_univ {N : ℕ} (hN : 1 ≤ N)
    {s c : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hc : c ≠ 0) :
    MemWsp 2 s (ball (0 : EuclideanSpace ℝ (Fin N)) 1) (fun _ ↦ c) ∧
    (∃ U : RealFracSobolev (EuclideanSpace ℝ (Fin N)) s,
      (U.toLp : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict (ball 0 1)] (fun _ ↦ c)) ∧
    ¬ ∃ U : RealFracSobolev (EuclideanSpace ℝ (Fin N)) s,
      (U.toLp : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume] (fun _ ↦ c) := by
  have hΩ_sm : TauCeti.PDE.IsSmoothBoundedDomain (ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    TauCeti.PDE.isSmoothBoundedDomain_ball (0 : EuclideanSpace ℝ (Fin N)) one_pos
  have hu : MemWsp 2 s (ball (0 : EuclideanSpace ℝ (Fin N)) 1) (fun _ ↦ c) :=
    memWsp_const_of_measure_lt_top zero_lt_two s hΩ_sm.isBounded.measure_lt_top c
  obtain ⟨_, _, hext⟩ :=
    exists_realFracSobolev_extension_of_isSmoothBoundedDomain hN hΩ_sm hs0 hs1
  obtain ⟨U, hU_ae, _⟩ := hext (fun _ ↦ c) hu
  exact ⟨hu, ⟨U, hU_ae⟩, not_exists_realFracSobolev_ae_eq_const hN s hc⟩

end Witnesses

end MeasureTheory
