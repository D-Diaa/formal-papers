module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.HalfSpaceKernel
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.Slobodeckij

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Quantitative $H^{1/2}(\mathbb{R}^2) \to H^1(\mathbb{R}^3_+)$ Extension Estimates

This module establishes the quantitative $L^2(\mathbb{R}^3_+)$ estimates, tangential translation
bounds, and exact Gauss--Green boundary trace integration-by-parts identity for the explicit
convolution extension `ifHlfSpceLift` constructed in `HalfSpaceKernel`.

## Main declarations

* `MeasureTheory.exists_halfSpaceLift_of_gagliardo`: existence of a universal constant $C > 0$
  such that every $g \in L^2(\mathbb{R}^2)$ with finite Gagliardo $H^{1/2}$ seminorm admits a
  $C^1$ lift $(G, DG) \in H^1(\mathbb{R}^3_+)$ with uniform $H^1$ control, tangential shift
  estimates, and exact trace identity against all $C_c^1(\mathbb{R}^3)$ test functions.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace MeasureTheory

private abbrev Euclid2 : Type := EuclideanSpace ℝ (Fin 2)

/-! ### Auxiliary measure-theoretic helpers -/

private lemma enorm_integral_mul_sq_le {K h : Euclid2 → ℝ}
    (hK_supp : ∀ y' : Euclid2, y' ∉ ball (0 : Euclid2) 1 → K y' = 0)
    (hK_meas : AEMeasurable K volume) (hh_meas : AEMeasurable h volume) :
    ‖∫ y' : Euclid2, K y' * h y'‖ₑ ^ (2 : ℝ) ≤
      (∫⁻ y' in ball (0 : Euclid2) 1, ‖K y'‖ₑ ^ (2 : ℝ)) *
        ∫⁻ y' in ball (0 : Euclid2) 1, ‖h y'‖ₑ ^ (2 : ℝ) := by
  have h1 : ‖∫ y' : Euclid2, K y' * h y'‖ₑ ≤
      ∫⁻ y' in ball (0 : Euclid2) 1, ‖K y'‖ₑ * ‖h y'‖ₑ := by
    calc ‖∫ y' : Euclid2, K y' * h y'‖ₑ
        = ‖∫ y' in ball (0 : Euclid2) 1, K y' * h y'‖ₑ := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y' hy' ↦ by
            simp [hK_supp y' hy']]
      _ ≤ ∫⁻ y' in ball (0 : Euclid2) 1, ‖K y' * h y'‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ y' in ball (0 : Euclid2) 1, ‖K y'‖ₑ * ‖h y'‖ₑ := by simp_rw [eNorm_mul]
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (ball (0 : Euclid2) 1))
    Real.HolderConjugate.two_two hK_meas.restrict.eNorm hh_meas.restrict.eNorm
  have h4 := ENNReal.rpow_le_rpow (h1.trans h2) (by norm_num : (0 : ℝ) ≤ 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h4
  simpa using h4

private lemma quasiMeasurePreserving_smul2 {t : ℝ} (ht : 0 < t) :
    QuasiMeasurePreserving (fun y' : Euclid2 ↦ t • y') volume volume := by
  refine ⟨(continuous_id'.const_smul t).measurable.aemeasurable, ?_⟩
  rw [Measure.map_addHaar_smul volume ht.ne']
  exact Measure.smul_absolutelyContinuous

private lemma ae_comp_sub_smul {g g₀ : Euclid2 → ℝ} (h : g =ᵐ[volume] g₀)
    (x' : Euclid2) {t : ℝ} (ht : 0 < t) :
    (fun y' : Euclid2 ↦ g (x' - t • y')) =ᵐ[volume] fun y' ↦ g₀ (x' - t • y') := by
  have h1 : (fun w' : Euclid2 ↦ g (x' - w')) =ᵐ[volume] fun w' ↦ g₀ (x' - w') :=
    (volume.measurePreserving_sub_left x').quasiMeasurePreserving.ae_eq_comp h
  exact (quasiMeasurePreserving_smul2 ht).ae_eq_comp h1

private lemma lintegral_comp_smul2 {t : ℝ} (ht : 0 < t) (f : Euclid2 → ℝ≥0∞) :
    ∫⁻ y' : Euclid2, f (t • y') = ENNReal.ofReal (t⁻¹ ^ 2) * ∫⁻ w' : Euclid2, f w' := by
  let e : Euclid2 ≃ᵐ Euclid2 :=
    (Homeomorph.smul (isUnit_iff_ne_zero.mpr ht.ne').unit).toMeasurableEquiv
  have hfun : (⇑e : Euclid2 → Euclid2) = fun y' ↦ t • y' := rfl
  have h1 : ∫⁻ y' : Euclid2, f (t • y') =
      ∫⁻ w' : Euclid2, f w' ∂(Measure.map (fun y' : Euclid2 ↦ t • y') volume) := by
    simpa only [hfun] using (lintegral_map_equiv f e).symm
  rw [h1, Measure.map_addHaar_smul volume ht.ne', lintegral_smul_measure]
  simp only [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos ht 2)),
    inv_pow, smul_eq_mul]

private lemma lintegral_inv_pow_four_Ioo_le {a : ℝ} (ha : 0 < a) :
    ∫⁻ t in Ioo (0 : ℝ) 1, (Ioi a).indicator (fun t : ℝ ↦ ENNReal.ofReal (t⁻¹ ^ 4)) t ≤
      ENNReal.ofReal (1 / 3) * (ENNReal.ofReal a)⁻¹ ^ (3 : ℝ) := by
  by_cases ha1 : a < 1
  · have hcut : (∫⁻ t in Ioo (0 : ℝ) 1,
          (Ioi a).indicator (fun t : ℝ ↦ ENNReal.ofReal (t⁻¹ ^ 4)) t) =
        ∫⁻ t in Ioc a 1, ENNReal.ofReal (t⁻¹ ^ 4) := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr_ae ?_
      have h1 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 1 := by rw [ae_iff]; simp
      filter_upwards [h1] with t ht1
      by_cases hta : a < t
      · by_cases ht_lt : t < 1
        · have ht_pos : 0 < t := ha.trans hta
          simp [ht_pos, ht_lt, hta, ht_lt.le]
        · have ht_gt : 1 < t := lt_of_le_of_ne (not_lt.mp ht_lt) ht1.symm
          have hni1 : t ∉ Ioo (0 : ℝ) 1 := fun h ↦ ht_lt h.2
          have hni2 : t ∉ Ioc a 1 := fun h ↦ not_le.mpr ht_gt h.2
          simp [hni1, hni2]
      · have hni : t ∉ Ioc a 1 := fun h ↦ hta h.1
        simp [hta, hni]
    rw [hcut]
    have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹ ^ 4) (uIcc a 1) := by
      rw [Set.uIcc_of_le ha1.le]
      exact (continuousOn_id.inv₀ fun t (ht : t ∈ Icc a 1) ↦ (ha.trans_le ht.1).ne').pow 4
    have hint : IntervalIntegrable (fun t : ℝ ↦ t⁻¹ ^ 4) volume a 1 := hcont.intervalIntegrable
    have hftc : ∫ t in a..1, t⁻¹ ^ 4 = (a⁻¹ ^ 3 - 1) / 3 := by
      have hd : ∀ t ∈ uIcc a 1, HasDerivAt (fun s : ℝ ↦ -(3 * s ^ 3)⁻¹) (t⁻¹ ^ 4) t := by
        intro t ht
        rw [Set.uIcc_of_le ha1.le] at ht
        have ht0 : t ≠ 0 := (ha.trans_le ht.1).ne'
        have h1 : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 3) (9 * t ^ 2) t := by
          have := (hasDerivAt_pow 3 t).const_mul (3 : ℝ)
          convert this using 1; ring
        have h2 := (h1.inv (by positivity)).neg
        convert h2 using 1
        field_simp [ht0]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      field_simp [ha.ne']; ring
    have hnonneg : ∀ t ∈ Ioc a 1, 0 ≤ t⁻¹ ^ 4 := fun _ _ ↦ by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.1)
        (ae_restrict_of_forall_mem measurableSet_Ioc hnonneg),
      ← intervalIntegral.integral_of_le ha1.le, hftc]
    have hle : (a⁻¹ ^ 3 - 1) / 3 ≤ (1 / 3) * a⁻¹ ^ 3 := by linarith
    calc ENNReal.ofReal ((a⁻¹ ^ 3 - 1) / 3)
        ≤ ENNReal.ofReal ((1 / 3) * a⁻¹ ^ 3) := ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal (1 / 3) * ENNReal.ofReal (a⁻¹ ^ 3) := ENNReal.ofReal_mul (by norm_num)
      _ = ENNReal.ofReal (1 / 3) * (ENNReal.ofReal a)⁻¹ ^ (3 : ℝ) := by
          congr 1
          rw [ENNReal.ofReal_pow (inv_nonneg.mpr ha.le), ← ENNReal.ofReal_inv_of_pos ha,
            ← ENNReal.rpow_natCast]
          norm_num
  · have hzero : ∀ t ∈ Ioo (0 : ℝ) 1,
        (Ioi a).indicator (fun t : ℝ ↦ ENNReal.ofReal (t⁻¹ ^ 4)) t = 0 := fun t ht ↦ by
      have : t ∉ Ioi a := fun h ↦ ha1 (h.trans ht.2)
      simp [this]
    rw [setLIntegral_congr_fun measurableSet_Ioo hzero, lintegral_zero]
    exact zero_le

/-! ### Zero-order and first-order $L^2(\mathbb{R}^3_+)$ convolution estimates -/

private lemma eLpNorm_zeroOrder_kernel_le {η : ℝ → ℝ} {K g : Euclid2 → ℝ}
    (hη_cont : Continuous η) (hη_supp : ∀ t : ℝ, 1 ≤ t → η t = 0)
    {Mη : ℝ} (_hη_nonneg : 0 ≤ Mη) (hη_le : ∀ t : ℝ, |η t| ≤ Mη)
    (hK_cont : Continuous K) (hK_supp : ∀ y' : Euclid2, y' ∉ ball (0 : Euclid2) 1 → K y' = 0)
    (hg : MemLp g 2 volume) :
    eLpNorm (fun x : Euclid3 ↦ η (x 2) * ∫ y' : Euclid2, K y' * g (tangentialCoord x - x 2 • y'))
      2 (volume.restrict (ifUpprHlf3 : Set Euclid3)) ≤
      ENNReal.ofReal Mη * (∫⁻ y' in ball (0 : Euclid2) 1, ‖K y'‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (volume (ball (0 : Euclid2) 1)) ^ (1 / 2 : ℝ) * eLpNorm g 2 volume := by
  set F : Euclid3 → ℝ := fun x ↦
    η (x 2) * ∫ y' : Euclid2, K y' * g (tangentialCoord x - x 2 • y')
  have hF_meas : AEStronglyMeasurable F (volume.restrict (ifUpprHlf3 : Set Euclid3)) :=
    (hη_cont.comp (EuclideanSpace.proj (2 : Fin 3) :
      Euclid3 →L[ℝ] ℝ).continuous).aestronglyMeasurable.mul
      (aestronglyMeasurable_kernel_conv hK_cont hg)
  set g₀ : Euclid2 → ℝ := hg.aestronglyMeasurable.mk g
  have hg₀_meas : Measurable g₀ := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_ae : g =ᵐ[volume] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  have hg₀_norm : ∫⁻ x' : Euclid2, ‖g₀ x'‖ₑ ^ (2 : ℝ) = ∫⁻ x' : Euclid2, ‖g x'‖ₑ ^ (2 : ℝ) :=
    lintegral_congr_ae (hg_ae.symm.mono fun x' hx' ↦ by simp [hx'])
  set CK : ℝ≥0∞ := ∫⁻ y' in ball (0 : Euclid2) 1, ‖K y'‖ₑ ^ (2 : ℝ)
  have hslice : ∀ t ∈ Ioo (0 : ℝ) 1,
      (∫⁻ x' : Euclid2, ‖F (@euclideanSplitJoin 3 x' t)‖ₑ ^ (2 : ℝ)) ≤
        ENNReal.ofReal Mη ^ (2 : ℝ) * CK * volume (ball (0 : Euclid2) 1) *
          ∫⁻ x' : Euclid2, ‖g x'‖ₑ ^ (2 : ℝ) := by
    intro t ht
    have ht_pos : 0 < t := ht.1
    have hpt : ∀ x' : Euclid2, ‖F (@euclideanSplitJoin 3 x' t)‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal Mη ^ (2 : ℝ) * CK *
          ∫⁻ y' in ball (0 : Euclid2) 1, ‖g₀ (x' - t • y')‖ₑ ^ (2 : ℝ) := by
      intro x'
      have h2 : (@euclideanSplitJoin 3 x' t) 2 = t := by simp [euclideanSplitJoin_apply]
      have hF_eq : F (@euclideanSplitJoin 3 x' t) =
          η t * ∫ y' : Euclid2, K y' * g₀ (x' - t • y') := by
        simp only [F, tangentialCoord_euclideanSplitJoin, h2]
        congr 1
        exact integral_congr_ae ((ae_comp_sub_smul hg_ae x' ht_pos).mono fun y' hy' ↦ by
          dsimp only at hy' ⊢; rw [hy'])
      rw [hF_eq, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      have hη_en : ‖η t‖ₑ ≤ ENNReal.ofReal Mη := by
        rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hη_le t)
      have hsub_meas : Measurable (fun y' : Euclid2 ↦ g₀ (x' - t • y')) :=
        hg₀_meas.comp (continuous_const.sub (continuous_id'.const_smul t)).measurable
      have hcs := enorm_integral_mul_sq_le hK_supp hK_cont.measurable.aemeasurable
        hsub_meas.aemeasurable
      calc ‖η t‖ₑ ^ (2 : ℝ) * ‖∫ y' : Euclid2, K y' * g₀ (x' - t • y')‖ₑ ^ (2 : ℝ)
          ≤ ENNReal.ofReal Mη ^ (2 : ℝ) *
              (CK * ∫⁻ y' in ball (0 : Euclid2) 1, ‖g₀ (x' - t • y')‖ₑ ^ (2 : ℝ)) :=
            mul_le_mul' (ENNReal.rpow_le_rpow hη_en (by norm_num)) hcs
        _ = ENNReal.ofReal Mη ^ (2 : ℝ) * CK *
              ∫⁻ y' in ball (0 : Euclid2) 1, ‖g₀ (x' - t • y')‖ₑ ^ (2 : ℝ) := by ring
    have hm : Measurable (fun p : Euclid2 × Euclid2 ↦ ‖g₀ (p.1 - t • p.2)‖ₑ ^ (2 : ℝ)) :=
      (hg₀_meas.comp (continuous_fst.sub (continuous_snd.const_smul t)).measurable).eNorm.pow_const
        (2 : ℝ)
    calc ∫⁻ x' : Euclid2, ‖F (@euclideanSplitJoin 3 x' t)‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ x' : Euclid2, ENNReal.ofReal Mη ^ (2 : ℝ) * CK *
            ∫⁻ y' in ball (0 : Euclid2) 1, ‖g₀ (x' - t • y')‖ₑ ^ (2 : ℝ) := lintegral_mono hpt
      _ = ENNReal.ofReal Mη ^ (2 : ℝ) * CK *
            ∫⁻ x' : Euclid2, ∫⁻ y' in ball (0 : Euclid2) 1, ‖g₀ (x' - t • y')‖ₑ ^ (2 : ℝ) :=
          lintegral_const_mul _ hm.lintegral_prod_right'
      _ = ENNReal.ofReal Mη ^ (2 : ℝ) * CK *
            ∫⁻ y' in ball (0 : Euclid2) 1, ∫⁻ x' : Euclid2, ‖g₀ (x' - t • y')‖ₑ ^ (2 : ℝ) := by
          rw [lintegral_lintegral_swap hm.aemeasurable]
      _ = ENNReal.ofReal Mη ^ (2 : ℝ) * CK *
            ∫⁻ _ in ball (0 : Euclid2) 1, ∫⁻ x' : Euclid2, ‖g x'‖ₑ ^ (2 : ℝ) := by
          congr 1
          refine setLIntegral_congr_fun measurableSet_ball fun y' _ ↦ ?_
          rw [lintegral_sub_right_eq_self (fun z' ↦ ‖g₀ z'‖ₑ ^ (2 : ℝ)) (t • y'), hg₀_norm]
      _ = ENNReal.ofReal Mη ^ (2 : ℝ) * CK * volume (ball (0 : Euclid2) 1) *
            ∫⁻ x' : Euclid2, ‖g x'‖ₑ ^ (2 : ℝ) := by
          rw [setLIntegral_const]; ring
  have hsq : ∫⁻ x in (ifUpprHlf3 : Set Euclid3), ‖F x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal Mη ^ (2 : ℝ) * CK * volume (ball (0 : Euclid2) 1) *
        ∫⁻ x' : Euclid2, ‖g x'‖ₑ ^ (2 : ℝ) := by
    rw [lintegral_upperHalf3_eq (hF_meas.aemeasurable.eNorm.pow_const (2 : ℝ))]
    have hcut : (∫⁻ t in Ioi (0 : ℝ),
          ∫⁻ x' : Euclid2, ‖F (@euclideanSplitJoin 3 x' t)‖ₑ ^ (2 : ℝ)) =
        ∫⁻ t in Ioo (0 : ℝ) 1,
          ∫⁻ x' : Euclid2, ‖F (@euclideanSplitJoin 3 x' t)‖ₑ ^ (2 : ℝ) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht1 : 0 < t
      · by_cases ht2 : t < 1
        · simp [ht1, ht2]
        · have hzero : η t = 0 := hη_supp t (not_lt.mp ht2)
          have hni : t ∉ Ioo (0 : ℝ) 1 := fun h ↦ ht2 h.2
          simp [ht1, hni, F, euclideanSplitJoin_apply, hzero]
      · have hni : t ∉ Ioo (0 : ℝ) 1 := fun h ↦ ht1 h.1
        simp [ht1, hni]
    rw [hcut]
    calc ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x' : Euclid2, ‖F (@euclideanSplitJoin 3 x' t)‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal Mη ^ (2 : ℝ) * CK * volume (ball (0 : Euclid2) 1) *
            ∫⁻ x' : Euclid2, ‖g x'‖ₑ ^ (2 : ℝ) :=
          setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hslice)
      _ = ENNReal.ofReal Mη ^ (2 : ℝ) * CK * volume (ball (0 : Euclid2) 1) *
            ∫⁻ x' : Euclid2, ‖g x'‖ₑ ^ (2 : ℝ) := by
          rw [setLIntegral_const, Real.volume_Ioo]; simp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hF_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  calc (∫⁻ x in (ifUpprHlf3 : Set Euclid3), ‖F x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal Mη ^ (2 : ℝ) * CK * volume (ball (0 : Euclid2) 1) *
          ∫⁻ x' : Euclid2, ‖g x'‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsq (by norm_num)
    _ = ENNReal.ofReal Mη * CK ^ (1 / 2 : ℝ) * (volume (ball (0 : Euclid2) 1)) ^ (1 / 2 : ℝ) *
          (∫⁻ x' : Euclid2, ‖g x'‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ← ENNReal.rpow_mul]
        norm_num

private lemma firstOrder_scale_step {g₀ : Euclid2 → ℝ} (x' : Euclid2) {t : ℝ} (ht_pos : 0 < t) :
    ∫⁻ y' in ball (0 : Euclid2) 1, ‖g₀ (x' - t • y') - g₀ x'‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (t⁻¹ ^ 2) *
        ∫⁻ w' : Euclid2, (ball (0 : Euclid2) t).indicator
          (fun w' ↦ ‖g₀ (x' - w') - g₀ x'‖ₑ ^ (2 : ℝ)) w' := by
  rw [← lintegral_indicator measurableSet_ball]
  have hind_eq : ∀ y' : Euclid2,
      (ball (0 : Euclid2) 1).indicator (fun y' ↦ ‖g₀ (x' - t • y') - g₀ x'‖ₑ ^ (2 : ℝ)) y' =
      (ball (0 : Euclid2) t).indicator
        (fun w' ↦ ‖g₀ (x' - w') - g₀ x'‖ₑ ^ (2 : ℝ)) (t • y') := by
    intro y'
    have hmem : y' ∈ ball (0 : Euclid2) 1 ↔ t • y' ∈ ball (0 : Euclid2) t := by
      simp only [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht_pos.le]
      constructor <;> intro h
      · calc t * ‖y'‖ < t * 1 := mul_lt_mul_of_pos_left h ht_pos
          _ = t := mul_one t
      · exact (mul_lt_mul_iff_right₀ ht_pos).mp (by simpa using h)
    by_cases hy : y' ∈ ball (0 : Euclid2) 1
    · rw [indicator_of_mem hy, indicator_of_mem (hmem.mp hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (mt hmem.mpr hy)]
  simp_rw [hind_eq]
  exact lintegral_comp_smul2 ht_pos _

private lemma firstOrder_tonelli_bound {g g₀ : Euclid2 → ℝ}
    (hg₀_meas : Measurable g₀) (hg_ae : g =ᵐ[volume] g₀) :
    (∫⁻ t in Ioo (0 : ℝ) 1,
      ∫⁻ x' : Euclid2, ∫⁻ w' : Euclid2,
        (Ioi ‖w'‖).indicator (fun s : ℝ ↦ ENNReal.ofReal (s⁻¹ ^ 4)) t *
          ‖g₀ (x' - w') - g₀ x'‖ₑ ^ (2 : ℝ)) ≤
      ENNReal.ofReal (1 / 3) *
        ∫⁻ p : Euclid2 × Euclid2, ‖gagliardoDiffQuotient 2 (1 / 2) 2 g p‖ₑ ^ (2 : ℝ) := by
  have hm_triple : Measurable (fun p : ℝ × (Euclid2 × Euclid2) ↦
      (Ioi ‖p.2.2‖).indicator (fun s : ℝ ↦ ENNReal.ofReal (s⁻¹ ^ 4)) p.1 *
        ‖g₀ (p.2.1 - p.2.2) - g₀ p.2.1‖ₑ ^ (2 : ℝ)) := by
    have hind : Measurable (fun p : ℝ × (Euclid2 × Euclid2) ↦
        ({q : ℝ × (Euclid2 × Euclid2) | ‖q.2.2‖ < q.1}).indicator
          (fun q : ℝ × (Euclid2 × Euclid2) ↦ ENNReal.ofReal (q.1⁻¹ ^ 4)) p) :=
      (ENNReal.measurable_ofReal.comp ((measurable_fst.inv).pow_const 4)).indicator
        (isOpen_lt continuous_snd.snd.norm continuous_fst).measurableSet
    have hm_eq : (fun p : ℝ × (Euclid2 × Euclid2) ↦
          (Ioi ‖p.2.2‖).indicator (fun s : ℝ ↦ ENNReal.ofReal (s⁻¹ ^ 4)) p.1 *
            ‖g₀ (p.2.1 - p.2.2) - g₀ p.2.1‖ₑ ^ (2 : ℝ)) =
        fun p ↦ ({q : ℝ × (Euclid2 × Euclid2) | ‖q.2.2‖ < q.1}).indicator
          (fun q : ℝ × (Euclid2 × Euclid2) ↦ ENNReal.ofReal (q.1⁻¹ ^ 4)) p *
            ‖g₀ (p.2.1 - p.2.2) - g₀ p.2.1‖ₑ ^ (2 : ℝ) := by
      ext ⟨t, x', w'⟩; by_cases h : ‖w'‖ < t <;> simp [h]
    rw [hm_eq]
    exact hind.mul (((hg₀_meas.comp (measurable_snd.fst.sub measurable_snd.snd)).sub
      (hg₀_meas.comp measurable_snd.fst)).eNorm.pow_const (2 : ℝ))
  have h1 : (∫⁻ t in Ioo (0 : ℝ) 1,
        ∫⁻ x' : Euclid2, ∫⁻ w' : Euclid2,
          (Ioi ‖w'‖).indicator (fun s : ℝ ↦ ENNReal.ofReal (s⁻¹ ^ 4)) t *
            ‖g₀ (x' - w') - g₀ x'‖ₑ ^ (2 : ℝ)) =
      ∫⁻ p : Euclid2 × Euclid2,
        (∫⁻ t in Ioo (0 : ℝ) 1,
          (Ioi ‖p.2‖).indicator (fun s : ℝ ↦ ENNReal.ofReal (s⁻¹ ^ 4)) t) *
          ‖g₀ (p.1 - p.2) - g₀ p.1‖ₑ ^ (2 : ℝ) := by
    have hprod_inner : ∀ t : ℝ,
        (∫⁻ x' : Euclid2, ∫⁻ w' : Euclid2,
          (Ioi ‖w'‖).indicator (fun s : ℝ ↦ ENNReal.ofReal (s⁻¹ ^ 4)) t *
            ‖g₀ (x' - w') - g₀ x'‖ₑ ^ (2 : ℝ)) =
        ∫⁻ p : Euclid2 × Euclid2,
          (Ioi ‖p.2‖).indicator (fun s : ℝ ↦ ENNReal.ofReal (s⁻¹ ^ 4)) t *
            ‖g₀ (p.1 - p.2) - g₀ p.1‖ₑ ^ (2 : ℝ) := fun t ↦
      (lintegral_prod _ (hm_triple.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
    simp_rw [hprod_inner]
    rw [lintegral_lintegral_swap hm_triple.aemeasurable]
    refine lintegral_congr fun p ↦ ?_
    exact lintegral_mul_const _
      ((ENNReal.measurable_ofReal.comp (measurable_id.inv.pow_const 4)).indicator measurableSet_Ioi)
  rw [h1]
  have hae_ne : ∀ᵐ p : Euclid2 × Euclid2 ∂(volume.prod volume), p.2 ≠ 0 := by
    have hprod0 : (volume.prod volume : Measure (Euclid2 × Euclid2))
        (univ ×ˢ ({0} : Set Euclid2)) = 0 := by
      rw [Measure.prod_prod, measure_singleton, mul_zero]
    rw [ae_iff, show {p : Euclid2 × Euclid2 | ¬ p.2 ≠ 0} = univ ×ˢ ({0} : Set Euclid2) by
      ext ⟨x', w'⟩; simp]
    exact hprod0
  have hm_rhs : Measurable (fun p : Euclid2 × Euclid2 ↦
      (ENNReal.ofReal ‖p.2‖)⁻¹ ^ (3 : ℝ) * ‖g₀ (p.1 - p.2) - g₀ p.1‖ₑ ^ (2 : ℝ)) :=
    ((ENNReal.measurable_ofReal.comp measurable_snd.norm).inv.pow_const (3 : ℝ)).mul
      (((hg₀_meas.comp (measurable_fst.sub measurable_snd)).sub
        (hg₀_meas.comp measurable_fst)).eNorm.pow_const (2 : ℝ))
  have h2 : (∫⁻ p : Euclid2 × Euclid2,
        (∫⁻ t in Ioo (0 : ℝ) 1,
          (Ioi ‖p.2‖).indicator (fun s : ℝ ↦ ENNReal.ofReal (s⁻¹ ^ 4)) t) *
          ‖g₀ (p.1 - p.2) - g₀ p.1‖ₑ ^ (2 : ℝ)) ≤
      ENNReal.ofReal (1 / 3) *
        ∫⁻ x' : Euclid2, ∫⁻ w' : Euclid2,
          (ENNReal.ofReal ‖w'‖)⁻¹ ^ (3 : ℝ) * ‖g₀ (x' - w') - g₀ x'‖ₑ ^ (2 : ℝ) := by
    rw [← lintegral_prod _ hm_rhs.aemeasurable, ← lintegral_const_mul _ hm_rhs]
    refine lintegral_mono_ae (hae_ne.mono fun p hp ↦ ?_)
    have hnorm_pos : 0 < ‖p.2‖ := norm_pos_iff.mpr hp
    calc (∫⁻ t in Ioo (0 : ℝ) 1,
            (Ioi ‖p.2‖).indicator (fun s : ℝ ↦ ENNReal.ofReal (s⁻¹ ^ 4)) t) *
          ‖g₀ (p.1 - p.2) - g₀ p.1‖ₑ ^ (2 : ℝ)
        ≤ (ENNReal.ofReal (1 / 3) * (ENNReal.ofReal ‖p.2‖)⁻¹ ^ (3 : ℝ)) *
            ‖g₀ (p.1 - p.2) - g₀ p.1‖ₑ ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_right (lintegral_inv_pow_four_Ioo_le hnorm_pos) zero_le
      _ = ENNReal.ofReal (1 / 3) *
            ((ENNReal.ofReal ‖p.2‖)⁻¹ ^ (3 : ℝ) * ‖g₀ (p.1 - p.2) - g₀ p.1‖ₑ ^ (2 : ℝ)) := by ring
  refine h2.trans_eq ?_
  congr 1
  have hsub_eq : ∀ x' : Euclid2,
      (∫⁻ w' : Euclid2, (ENNReal.ofReal ‖w'‖)⁻¹ ^ (3 : ℝ) * ‖g₀ (x' - w') - g₀ x'‖ₑ ^ (2 : ℝ)) =
      ∫⁻ z' : Euclid2, ‖gagliardoDiffQuotient 2 (1 / 2) 2 g₀ (z', x')‖ₑ ^ (2 : ℝ) := by
    intro x'
    rw [← lintegral_sub_left_eq_self
      (fun w' ↦ (ENNReal.ofReal ‖w'‖)⁻¹ ^ (3 : ℝ) * ‖g₀ (x' - w') - g₀ x'‖ₑ ^ (2 : ℝ)) x']
    refine lintegral_congr_ae ?_
    have hae_z : ∀ᵐ z' ∂(volume : Measure Euclid2), z' ≠ x' := by rw [ae_iff]; simp
    filter_upwards [hae_z] with z' hz'
    have hne : 0 < ‖z' - x'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz')
    have hnorm : ‖x' - z'‖ = ‖z' - x'‖ := norm_sub_rev x' z'
    have hexp : (((2 : ℕ) : ℝ) + (1 / 2 : ℝ) * 2) / 2 = 3 / 2 := by norm_num
    simp only [sub_sub_cancel, gagliardoDiffQuotient_apply, hnorm]
    rw [hexp, div_eq_mul_inv, eNorm_mul,
      Real.eNorm_eq_ofReal (inv_nonneg.mpr (Real.rpow_nonneg hne.le _)),
      ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hne _),
      ← ENNReal.ofReal_rpow_of_pos hne,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.inv_rpow, ENNReal.inv_rpow, ← ENNReal.rpow_mul, mul_comm]
    norm_num
  simp_rw [hsub_eq]
  have hm_g0 : Measurable (fun p : Euclid2 × Euclid2 ↦
      ‖gagliardoDiffQuotient 2 (1 / 2) 2 g₀ p‖ₑ ^ (2 : ℝ)) := by
    have hgd : Measurable (gagliardoDiffQuotient 2 (1 / 2) 2 g₀) := by
      rw [gagliardoDiffQuotient_def]
      exact ((hg₀_meas.comp measurable_fst).sub (hg₀_meas.comp measurable_snd)).div
        ((measurable_fst.sub measurable_snd).norm.pow_const _)
    exact hgd.eNorm.pow_const (2 : ℝ)
  rw [← lintegral_prod_symm _ hm_g0.aemeasurable]
  have h1ae : (fun p : Euclid2 × Euclid2 ↦ g₀ p.1) =ᵐ[volume.prod volume] fun p ↦ g p.1 :=
    Measure.quasiMeasurePreserving_fst.ae_eq_comp hg_ae.symm
  have h2ae : (fun p : Euclid2 × Euclid2 ↦ g₀ p.2) =ᵐ[volume.prod volume] fun p ↦ g p.2 :=
    Measure.quasiMeasurePreserving_snd.ae_eq_comp hg_ae.symm
  refine lintegral_congr_ae ?_
  filter_upwards [h1ae, h2ae] with p hp1 hp2
  simp [gagliardoDiffQuotient_apply, hp1, hp2]

private lemma eLpNorm_firstOrder_kernel_le {η : ℝ → ℝ} {K g : Euclid2 → ℝ}
    (hη_cont : Continuous η) (hη_supp : ∀ t : ℝ, 1 ≤ t → η t = 0)
    {Mη : ℝ} (_hη_nonneg : 0 ≤ Mη) (hη_le : ∀ t : ℝ, |η t| ≤ Mη)
    (hK_cont : Continuous K) (hK_supp : ∀ y' : Euclid2, y' ∉ ball (0 : Euclid2) 1 → K y' = 0)
    (hK_int : ∫ y' : Euclid2, K y' = 0)
    (hg : MemLp g 2 volume) :
    eLpNorm (fun x : Euclid3 ↦ η (x 2) * (x 2)⁻¹ *
        ∫ y' : Euclid2, K y' * (g (tangentialCoord x - x 2 • y') - g (tangentialCoord x)))
      2 (volume.restrict (ifUpprHlf3 : Set Euclid3)) ≤
      ENNReal.ofReal Mη * (∫⁻ y' in ball (0 : Euclid2) 1, ‖K y'‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (1 / 3)) ^ (1 / 2 : ℝ) *
        gagliardoSeminorm 2 (1 / 2) 2 univ volume g := by
  set F : Euclid3 → ℝ := fun x ↦ η (x 2) * (x 2)⁻¹ *
    ∫ y' : Euclid2, K y' * (g (tangentialCoord x - x 2 • y') - g (tangentialCoord x))
  have hK_cs : HasCompactSupport K :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Euclid2) 1)
      fun y' hy' ↦ ball_subset_closedBall (by by_contra h; exact hy' (hK_supp y' h))
  have hF_meas : AEStronglyMeasurable F (volume.restrict (ifUpprHlf3 : Set Euclid3)) := by
    have hcoeff : AEStronglyMeasurable (fun x : Euclid3 ↦ η (x 2) * (x 2)⁻¹)
        (volume.restrict (ifUpprHlf3 : Set Euclid3)) := by
      have hp2 : Continuous (fun x : Euclid3 ↦ x 2) :=
        (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).continuous
      exact ((hη_cont.comp hp2).continuousOn.mul
        (hp2.continuousOn.inv₀ fun x hx ↦ (mem_ifUpprHlf3.mp hx).ne')).aestronglyMeasurable
        ifUpprHlf3.isOpen.measurableSet
    refine (hcoeff.mul (aestronglyMeasurable_kernel_conv hK_cont hg)).congr ?_
    filter_upwards [ae_restrict_mem ifUpprHlf3.isOpen.measurableSet] with x hx
    simp only [F, Pi.mul_apply]
    congr 1
    rw [integral_zero_mean_sub hK_cont hK_cs hK_int hg (tangentialCoord x) (mem_ifUpprHlf3.mp hx),
      integral_kernel_comp_sub_smul (tangentialCoord x) (mem_ifUpprHlf3.mp hx)]
  set g₀ : Euclid2 → ℝ := hg.aestronglyMeasurable.mk g
  have hg₀_meas : Measurable g₀ := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_ae : g =ᵐ[volume] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  set CK : ℝ≥0∞ := ∫⁻ y' in ball (0 : Euclid2) 1, ‖K y'‖ₑ ^ (2 : ℝ)
  have hstep_t : ∀ t ∈ Ioo (0 : ℝ) 1,
      (∫⁻ x' : Euclid2, ‖F (@euclideanSplitJoin 3 x' t)‖ₑ ^ (2 : ℝ)) ≤
        ENNReal.ofReal Mη ^ (2 : ℝ) * CK *
          ∫⁻ x' : Euclid2, ∫⁻ w' : Euclid2,
            (Ioi ‖w'‖).indicator (fun s : ℝ ↦ ENNReal.ofReal (s⁻¹ ^ 4)) t *
              ‖g₀ (x' - w') - g₀ x'‖ₑ ^ (2 : ℝ) := by
    intro t ht
    have ht_pos : 0 < t := ht.1
    have hpt : ∀ᵐ x' ∂(volume : Measure Euclid2),
        ‖F (@euclideanSplitJoin 3 x' t)‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal Mη ^ (2 : ℝ) * CK *
            ∫⁻ w' : Euclid2,
              (Ioi ‖w'‖).indicator (fun s : ℝ ↦ ENNReal.ofReal (s⁻¹ ^ 4)) t *
                ‖g₀ (x' - w') - g₀ x'‖ₑ ^ (2 : ℝ) := by
      filter_upwards [hg_ae] with x' hx'
      have h2 : (@euclideanSplitJoin 3 x' t) 2 = t := by simp [euclideanSplitJoin_apply]
      have hF_eq : F (@euclideanSplitJoin 3 x' t) =
          (η t * t⁻¹) * ∫ y' : Euclid2, K y' * (g₀ (x' - t • y') - g₀ x') := by
        simp only [F, tangentialCoord_euclideanSplitJoin, h2]
        congr 1
        exact integral_congr_ae ((ae_comp_sub_smul hg_ae x' ht_pos).mono fun y' hy' ↦ by
          dsimp only at hy' ⊢; rw [hy', hx'])
      rw [hF_eq, eNorm_mul, eNorm_mul,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      have hη_en : ‖η t‖ₑ ≤ ENNReal.ofReal Mη := by
        rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hη_le t)
      have hsub_meas : Measurable (fun y' : Euclid2 ↦ g₀ (x' - t • y') - g₀ x') :=
        (hg₀_meas.comp (continuous_const.sub (continuous_id'.const_smul t)).measurable).sub
          measurable_const
      have hcs := enorm_integral_mul_sq_le hK_supp hK_cont.measurable.aemeasurable
        hsub_meas.aemeasurable
      have ht_inv_sq : ‖t⁻¹‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (t⁻¹ ^ 2) := by
        rw [Real.eNorm_eq_ofReal (inv_nonneg.mpr ht_pos.le),
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
          ← ENNReal.ofReal_pow (inv_nonneg.mpr ht_pos.le)]
      have ht_inv_four : ENNReal.ofReal (t⁻¹ ^ 2) * ENNReal.ofReal (t⁻¹ ^ 2) =
          ENNReal.ofReal (t⁻¹ ^ 4) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      have hfm : Measurable ((ball (0 : Euclid2) t).indicator
          (fun w' ↦ ‖g₀ (x' - w') - g₀ x'‖ₑ ^ (2 : ℝ))) :=
        ((hg₀_meas.comp (continuous_const.sub continuous_id :
          Continuous fun w' : Euclid2 ↦ x' - w').measurable).sub
          measurable_const).eNorm.pow_const (2 : ℝ) |>.indicator measurableSet_ball
      calc ‖η t‖ₑ ^ (2 : ℝ) * ‖t⁻¹‖ₑ ^ (2 : ℝ) *
            ‖∫ y' : Euclid2, K y' * (g₀ (x' - t • y') - g₀ x')‖ₑ ^ (2 : ℝ)
          ≤ ENNReal.ofReal Mη ^ (2 : ℝ) * ENNReal.ofReal (t⁻¹ ^ 2) *
              (CK * ∫⁻ y' in ball (0 : Euclid2) 1, ‖g₀ (x' - t • y') - g₀ x'‖ₑ ^ (2 : ℝ)) := by
            rw [ht_inv_sq]
            exact mul_le_mul' (mul_le_mul_of_nonneg_right
              (ENNReal.rpow_le_rpow hη_en (by norm_num)) zero_le) hcs
        _ = ENNReal.ofReal Mη ^ (2 : ℝ) * CK *
              (ENNReal.ofReal (t⁻¹ ^ 4) *
                ∫⁻ w' : Euclid2, (ball (0 : Euclid2) t).indicator
                  (fun w' ↦ ‖g₀ (x' - w') - g₀ x'‖ₑ ^ (2 : ℝ)) w') := by
            rw [firstOrder_scale_step x' ht_pos, ← ht_inv_four]; ring
        _ = ENNReal.ofReal Mη ^ (2 : ℝ) * CK *
              ∫⁻ w' : Euclid2,
                (Ioi ‖w'‖).indicator (fun s : ℝ ↦ ENNReal.ofReal (s⁻¹ ^ 4)) t *
                  ‖g₀ (x' - w') - g₀ x'‖ₑ ^ (2 : ℝ) := by
            congr 1
            rw [← lintegral_const_mul _ hfm]
            refine lintegral_congr fun w' ↦ ?_
            by_cases hw : ‖w'‖ < t
            · have hb : w' ∈ ball (0 : Euclid2) t := by rwa [mem_ball_zero_iff]
              have hi : t ∈ Ioi ‖w'‖ := hw
              simp [hb, hi]
            · have hb : w' ∉ ball (0 : Euclid2) t := by rwa [mem_ball_zero_iff]
              have hi : t ∉ Ioi ‖w'‖ := hw
              simp [hb, hi]
    have hm_x : Measurable (fun x' : Euclid2 ↦
        ∫⁻ w' : Euclid2,
          (Ioi ‖w'‖).indicator (fun s : ℝ ↦ ENNReal.ofReal (s⁻¹ ^ 4)) t *
            ‖g₀ (x' - w') - g₀ x'‖ₑ ^ (2 : ℝ)) := by
      have hm2 : Measurable (fun p : Euclid2 × Euclid2 ↦
          (Ioi ‖p.2‖).indicator (fun s : ℝ ↦ ENNReal.ofReal (s⁻¹ ^ 4)) t *
            ‖g₀ (p.1 - p.2) - g₀ p.1‖ₑ ^ (2 : ℝ)) := by
        have hm_eq : (fun p : Euclid2 × Euclid2 ↦
              (Ioi ‖p.2‖).indicator (fun s : ℝ ↦ ENNReal.ofReal (s⁻¹ ^ 4)) t *
                ‖g₀ (p.1 - p.2) - g₀ p.1‖ₑ ^ (2 : ℝ)) =
            fun p ↦ ({q : Euclid2 × Euclid2 | ‖q.2‖ < t}).indicator
              (fun _ ↦ ENNReal.ofReal (t⁻¹ ^ 4)) p *
                ‖g₀ (p.1 - p.2) - g₀ p.1‖ₑ ^ (2 : ℝ) := by
          ext ⟨x', w'⟩; by_cases h : ‖w'‖ < t <;> simp [h]
        rw [hm_eq]
        exact (measurable_const.indicator
          (isOpen_lt continuous_snd.norm continuous_const).measurableSet).mul
          (((hg₀_meas.comp (measurable_fst.sub measurable_snd)).sub
            (hg₀_meas.comp measurable_fst)).eNorm.pow_const (2 : ℝ))
      exact hm2.lintegral_prod_right'
    exact (lintegral_mono_ae hpt).trans_eq (lintegral_const_mul _ hm_x)
  have hsq : ∫⁻ x in (ifUpprHlf3 : Set Euclid3), ‖F x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal Mη ^ (2 : ℝ) * CK * ENNReal.ofReal (1 / 3) *
        ∫⁻ p : Euclid2 × Euclid2, ‖gagliardoDiffQuotient 2 (1 / 2) 2 g p‖ₑ ^ (2 : ℝ) := by
    rw [lintegral_upperHalf3_eq (hF_meas.aemeasurable.eNorm.pow_const (2 : ℝ))]
    have hcut : (∫⁻ t in Ioi (0 : ℝ),
          ∫⁻ x' : Euclid2, ‖F (@euclideanSplitJoin 3 x' t)‖ₑ ^ (2 : ℝ)) =
        ∫⁻ t in Ioo (0 : ℝ) 1,
          ∫⁻ x' : Euclid2, ‖F (@euclideanSplitJoin 3 x' t)‖ₑ ^ (2 : ℝ) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht1 : 0 < t
      · by_cases ht2 : t < 1
        · simp [ht1, ht2]
        · have hzero : η t = 0 := hη_supp t (not_lt.mp ht2)
          have hni : t ∉ Ioo (0 : ℝ) 1 := fun h ↦ ht2 h.2
          simp [ht1, hni, F, euclideanSplitJoin_apply, hzero]
      · have hni : t ∉ Ioo (0 : ℝ) 1 := fun h ↦ ht1 h.1
        simp [ht1, hni]
    rw [hcut]
    have hm_t : Measurable (fun t : ℝ ↦
        ∫⁻ x' : Euclid2, ∫⁻ w' : Euclid2,
          (Ioi ‖w'‖).indicator (fun s : ℝ ↦ ENNReal.ofReal (s⁻¹ ^ 4)) t *
            ‖g₀ (x' - w') - g₀ x'‖ₑ ^ (2 : ℝ)) := by
      have hm3 : Measurable (fun p : ℝ × (Euclid2 × Euclid2) ↦
          (Ioi ‖p.2.2‖).indicator (fun s : ℝ ↦ ENNReal.ofReal (s⁻¹ ^ 4)) p.1 *
            ‖g₀ (p.2.1 - p.2.2) - g₀ p.2.1‖ₑ ^ (2 : ℝ)) := by
        have hm_eq : (fun p : ℝ × (Euclid2 × Euclid2) ↦
              (Ioi ‖p.2.2‖).indicator (fun s : ℝ ↦ ENNReal.ofReal (s⁻¹ ^ 4)) p.1 *
                ‖g₀ (p.2.1 - p.2.2) - g₀ p.2.1‖ₑ ^ (2 : ℝ)) =
            fun p ↦ ({q : ℝ × (Euclid2 × Euclid2) | ‖q.2.2‖ < q.1}).indicator
              (fun q : ℝ × (Euclid2 × Euclid2) ↦ ENNReal.ofReal (q.1⁻¹ ^ 4)) p *
                ‖g₀ (p.2.1 - p.2.2) - g₀ p.2.1‖ₑ ^ (2 : ℝ) := by
          ext ⟨t, x', w'⟩; by_cases h : ‖w'‖ < t <;> simp [h]
        rw [hm_eq]
        exact ((ENNReal.measurable_ofReal.comp ((measurable_fst.inv).pow_const 4)).indicator
          (isOpen_lt continuous_snd.snd.norm continuous_fst).measurableSet).mul
          (((hg₀_meas.comp (measurable_snd.fst.sub measurable_snd.snd)).sub
            (hg₀_meas.comp measurable_snd.fst)).eNorm.pow_const (2 : ℝ))
      have heq : (fun t : ℝ ↦ ∫⁻ x' : Euclid2, ∫⁻ w' : Euclid2,
            (Ioi ‖w'‖).indicator (fun s : ℝ ↦ ENNReal.ofReal (s⁻¹ ^ 4)) t *
              ‖g₀ (x' - w') - g₀ x'‖ₑ ^ (2 : ℝ)) =
          fun t : ℝ ↦ ∫⁻ p : Euclid2 × Euclid2,
            (Ioi ‖p.2‖).indicator (fun s : ℝ ↦ ENNReal.ofReal (s⁻¹ ^ 4)) t *
              ‖g₀ (p.1 - p.2) - g₀ p.1‖ₑ ^ (2 : ℝ) := funext fun t ↦
        (lintegral_prod _ (hm3.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
      rw [heq]
      exact hm3.lintegral_prod_right'
    calc ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x' : Euclid2, ‖F (@euclideanSplitJoin 3 x' t)‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal Mη ^ (2 : ℝ) * CK *
            ∫⁻ x' : Euclid2, ∫⁻ w' : Euclid2,
              (Ioi ‖w'‖).indicator (fun s : ℝ ↦ ENNReal.ofReal (s⁻¹ ^ 4)) t *
                ‖g₀ (x' - w') - g₀ x'‖ₑ ^ (2 : ℝ) :=
          setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hstep_t)
      _ = ENNReal.ofReal Mη ^ (2 : ℝ) * CK *
            ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x' : Euclid2, ∫⁻ w' : Euclid2,
              (Ioi ‖w'‖).indicator (fun s : ℝ ↦ ENNReal.ofReal (s⁻¹ ^ 4)) t *
                ‖g₀ (x' - w') - g₀ x'‖ₑ ^ (2 : ℝ) := lintegral_const_mul _ hm_t
      _ ≤ ENNReal.ofReal Mη ^ (2 : ℝ) * CK *
            (ENNReal.ofReal (1 / 3) *
              ∫⁻ p : Euclid2 × Euclid2, ‖gagliardoDiffQuotient 2 (1 / 2) 2 g p‖ₑ ^ (2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (firstOrder_tonelli_bound hg₀_meas hg_ae) zero_le
      _ = ENNReal.ofReal Mη ^ (2 : ℝ) * CK * ENNReal.ofReal (1 / 3) *
            ∫⁻ p : Euclid2 × Euclid2, ‖gagliardoDiffQuotient 2 (1 / 2) 2 g p‖ₑ ^ (2 : ℝ) := by ring
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hF_meas,
    gagliardoSeminorm_apply, eLpNorm'_eq_lintegral_eNorm, Measure.restrict_univ]
  simp only [ENNReal.toReal_ofNat]
  calc (∫⁻ x in (ifUpprHlf3 : Set Euclid3), ‖F x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal Mη ^ (2 : ℝ) * CK * ENNReal.ofReal (1 / 3) *
          ∫⁻ p : Euclid2 × Euclid2,
            ‖gagliardoDiffQuotient 2 (1 / 2) 2 g p‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsq (by norm_num)
    _ = ENNReal.ofReal Mη * CK ^ (1 / 2 : ℝ) * (ENNReal.ofReal (1 / 3)) ^ (1 / 2 : ℝ) *
          (∫⁻ p : Euclid2 × Euclid2,
            ‖gagliardoDiffQuotient 2 (1 / 2) 2 g p‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ← ENNReal.rpow_mul]
        norm_num

/-! ### Tangential translation estimate on $\mathbb{R}^3_+$ -/

private lemma eLpNorm_tangential_shift_halfSpaceLift {g : Euclid2 → ℝ} (hg : MemLp g 2 volume)
    (k : Fin 2) (h : ℝ) :
    eLpNorm (fun x : Euclid3 ↦
        ifHlfSpceLift g (x + h • EuclideanSpace.single k.castSucc 1) - ifHlfSpceLift g x)
      2 (volume.restrict (ifUpprHlf3 : Set Euclid3)) ≤
      ENNReal.ofReal |h| *
        eLpNorm (halfSpaceLiftGrad g) 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)) := by
  set e : Euclid3 := EuclideanSpace.single k.castSucc (1 : ℝ)
  have he2 : e 2 = 0 := by
    simp only [e, PiLp.single_apply]
    have hne : (2 : Fin 3) ≠ k.castSucc := by fin_cases k <;> decide
    simp [hne]
  have hshift_mem : ∀ (x : Euclid3) (s : ℝ), x ∈ (ifUpprHlf3 : Set Euclid3) →
      x + s • e ∈ (ifUpprHlf3 : Set Euclid3) := fun x s hx ↦ by
    rw [mem_ifUpprHlf3]
    simp only [PiLp.add_apply, PiLp.smul_apply, he2, smul_zero, add_zero]
    exact mem_ifUpprHlf3.mp hx
  have hDG_cont := continuousOn_halfSpaceLiftGrad hg
  have hG_cont := (contDiffOn_ifHlfSpceLift hg).continuousOn
  have hshift_cont :
      ContinuousOn (fun x : Euclid3 ↦ ifHlfSpceLift g (x + h • e) - ifHlfSpceLift g x)
      (ifUpprHlf3 : Set Euclid3) :=
    (hG_cont.comp (continuous_id.add continuous_const).continuousOn
      fun x hx ↦ hshift_mem x h hx).sub hG_cont
  have hftc : ∀ x ∈ (ifUpprHlf3 : Set Euclid3),
      ifHlfSpceLift g (x + h • e) - ifHlfSpceLift g x =
        ∫ s in (0 : ℝ)..1, h * (halfSpaceLiftGrad g (x + (s * h) • e) k.castSucc) := by
    intro x hx
    have hpath : Continuous (fun s : ℝ ↦ x + (s * h) • e) :=
      continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
    have hder : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ ifHlfSpceLift g (x + (s * h) • e))
          (h * halfSpaceLiftGrad g (x + (s * h) • e) k.castSucc) s := by
      intro s _
      have hfd := hasFDerivAt_halfSpaceLift hg (hshift_mem x (s * h) hx)
      have hd_path : HasDerivAt (fun t : ℝ ↦ x + (t * h) • e) (h • e) s := by
        simpa using ((hasDerivAt_id s).mul_const h).smul_const e |>.const_add x
      have hcomp := hfd.comp_hasDerivAt s hd_path
      have heval : innerSL ℝ (halfSpaceLiftGrad g (x + (s * h) • e)) (h • e) =
          h * halfSpaceLiftGrad g (x + (s * h) • e) k.castSucc := by
        rw [innerSL_apply_apply, real_inner_smul_right,
          EuclideanSpace.inner_single_right]
        simp only [starRingEnd_apply, star_trivial]
        ring
      rwa [heval] at hcomp
    have hint : IntervalIntegrable
        (fun s : ℝ ↦ h * halfSpaceLiftGrad g (x + (s * h) • e) k.castSucc) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      exact continuousOn_const.mul
        ((EuclideanSpace.proj k.castSucc : Euclid3 →L[ℝ] ℝ).continuous.comp_continuousOn
          (hDG_cont.comp hpath.continuousOn fun s _ ↦ hshift_mem x (s * h) hx))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
    simp
  have hpt : ∀ x ∈ (ifUpprHlf3 : Set Euclid3),
      ‖ifHlfSpceLift g (x + h • e) - ifHlfSpceLift g x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal |h| ^ (2 : ℝ) *
          ∫⁻ s in Ioc (0 : ℝ) 1, ‖halfSpaceLiftGrad g (x + (s * h) • e)‖ₑ ^ (2 : ℝ) := by
    intro x hx
    rw [hftc x hx, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have h1 : ‖∫ s in Ioc (0 : ℝ) 1, h * halfSpaceLiftGrad g (x + (s * h) • e) k.castSucc‖ₑ ≤
        ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal |h| * ‖halfSpaceLiftGrad g (x + (s * h) • e)‖ₑ := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (setLIntegral_mono_ae' measurableSet_Ioc
        (Eventually.of_forall fun s _ ↦ ?_))
      rw [eNorm_mul, Real.eNorm_eq_ofReal_abs]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [Real.eNorm_eq_ofReal_abs, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (halfSpaceLiftGrad g (x + (s * h) • e)) k.castSucc)
    have hm_s : AEMeasurable (fun s : ℝ ↦ ‖halfSpaceLiftGrad g (x + (s * h) • e)‖ₑ)
        (volume.restrict (Ioc (0 : ℝ) 1)) := by
      have hc : Continuous (fun s : ℝ ↦ halfSpaceLiftGrad g (x + (s * h) • e)) :=
        hDG_cont.comp_continuous
          (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const))
          fun s ↦ hshift_mem x (s * h) hx
      exact hc.aemeasurable.eNorm
    have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc (0 : ℝ) 1))
      Real.HolderConjugate.two_two (f := fun _ ↦ ENNReal.ofReal |h|) aemeasurable_const hm_s
    have h3 := ENNReal.rpow_le_rpow (h1.trans h2) (by norm_num : (0 : ℝ) ≤ 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, setLIntegral_const, Real.volume_Ioc] at h3
    simpa using h3
  have hm_prod : AEMeasurable
      (fun p : Euclid3 × ℝ ↦ ‖halfSpaceLiftGrad g (p.1 + (p.2 * h) • e)‖ₑ ^ (2 : ℝ))
      ((volume.restrict (ifUpprHlf3 : Set Euclid3)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    have hmap : ContinuousOn (fun p : Euclid3 × ℝ ↦ p.1 + (p.2 * h) • e)
        ((ifUpprHlf3 : Set Euclid3) ×ˢ Ioc (0 : ℝ) 1) :=
      (continuous_fst.add
        ((continuous_snd.mul continuous_const).smul continuous_const)).continuousOn
    have hcomp : ContinuousOn
        (fun p : Euclid3 × ℝ ↦ halfSpaceLiftGrad g (p.1 + (p.2 * h) • e))
        ((ifUpprHlf3 : Set Euclid3) ×ˢ Ioc (0 : ℝ) 1) :=
      hDG_cont.comp hmap fun p hp ↦ hshift_mem p.1 (p.2 * h) hp.1
    exact (hcomp.aestronglyMeasurable
      (ifUpprHlf3.isOpen.measurableSet.prod measurableSet_Ioc)).aemeasurable.eNorm.pow_const (2 : ℝ)
  have hsq : ∫⁻ x in (ifUpprHlf3 : Set Euclid3),
        ‖ifHlfSpceLift g (x + h • e) - ifHlfSpceLift g x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal |h| ^ (2 : ℝ) *
        ∫⁻ x in (ifUpprHlf3 : Set Euclid3), ‖halfSpaceLiftGrad g x‖ₑ ^ (2 : ℝ) := by
    calc ∫⁻ x in (ifUpprHlf3 : Set Euclid3),
            ‖ifHlfSpceLift g (x + h • e) - ifHlfSpceLift g x‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ x in (ifUpprHlf3 : Set Euclid3), ENNReal.ofReal |h| ^ (2 : ℝ) *
            ∫⁻ s in Ioc (0 : ℝ) 1, ‖halfSpaceLiftGrad g (x + (s * h) • e)‖ₑ ^ (2 : ℝ) :=
          setLIntegral_mono_ae' ifUpprHlf3.isOpen.measurableSet (Eventually.of_forall hpt)
      _ = ENNReal.ofReal |h| ^ (2 : ℝ) *
            ∫⁻ x in (ifUpprHlf3 : Set Euclid3),
              ∫⁻ s in Ioc (0 : ℝ) 1, ‖halfSpaceLiftGrad g (x + (s * h) • e)‖ₑ ^ (2 : ℝ) :=
          lintegral_const_mul'' _ hm_prod.lintegral_prod_right'
      _ = ENNReal.ofReal |h| ^ (2 : ℝ) *
            ∫⁻ s in Ioc (0 : ℝ) 1,
              ∫⁻ x in (ifUpprHlf3 : Set Euclid3),
                ‖halfSpaceLiftGrad g (x + (s * h) • e)‖ₑ ^ (2 : ℝ) := by
          rw [lintegral_lintegral_swap hm_prod]
      _ = ENNReal.ofReal |h| ^ (2 : ℝ) *
            ∫⁻ _ in Ioc (0 : ℝ) 1,
              ∫⁻ x in (ifUpprHlf3 : Set Euclid3), ‖halfSpaceLiftGrad g x‖ₑ ^ (2 : ℝ) := by
          congr 1
          refine setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
          have hmp := measurePreserving_add_right (volume : Measure Euclid3) ((s * h) • e)
          have hpre : (fun x : Euclid3 ↦ x + (s * h) • e) ⁻¹' (ifUpprHlf3 : Set Euclid3) =
              (ifUpprHlf3 : Set Euclid3) := by
            ext x
            simp only [mem_preimage, mem_ifUpprHlf3, PiLp.add_apply,
              PiLp.smul_apply, he2, smul_zero, add_zero]
          have hset := hmp.setLIntegral_comp_preimage_emb
            (Homeomorph.addRight ((s * h) • e)).measurableEmbedding
            (fun y : Euclid3 ↦ ‖halfSpaceLiftGrad g y‖ₑ ^ (2 : ℝ)) (ifUpprHlf3 : Set Euclid3)
          simpa only [hpre] using hset
      _ = ENNReal.ofReal |h| ^ (2 : ℝ) *
            ∫⁻ x in (ifUpprHlf3 : Set Euclid3), ‖halfSpaceLiftGrad g x‖ₑ ^ (2 : ℝ) := by
          rw [setLIntegral_const, Real.volume_Ioc]; simp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (hshift_cont.aestronglyMeasurable ifUpprHlf3.isOpen.measurableSet),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (hDG_cont.aestronglyMeasurable ifUpprHlf3.isOpen.measurableSet)]
  simp only [ENNReal.toReal_ofNat]
  calc (∫⁻ x in (ifUpprHlf3 : Set Euclid3),
          ‖ifHlfSpceLift g (x + h • e) - ifHlfSpceLift g x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal |h| ^ (2 : ℝ) *
          ∫⁻ x in (ifUpprHlf3 : Set Euclid3), ‖halfSpaceLiftGrad g x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsq (by norm_num)
    _ = ENNReal.ofReal |h| *
          (∫⁻ x in (ifUpprHlf3 : Set Euclid3),
            ‖halfSpaceLiftGrad g x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.rpow_mul]
        norm_num

/-! ### Gauss--Green trace identity on $\mathbb{R}^3_+$ -/

private lemma measurePreserving_shear2 (ε : ℝ) :
    MeasurePreserving (fun p : Euclid2 × Euclid2 ↦ (p.1 + ε • p.2, p.2))
      (volume.prod volume) (volume.prod volume) := by
  let shear : Euclid2 × Euclid2 ≃ₜ Euclid2 × Euclid2 :=
    { toFun := fun p ↦ (p.1 + ε • p.2, p.2)
      invFun := fun p ↦ (p.1 - ε • p.2, p.2)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp
      continuous_toFun := (continuous_fst.add (continuous_snd.const_smul ε)).prodMk
        continuous_snd
      continuous_invFun := (continuous_fst.sub (continuous_snd.const_smul ε)).prodMk
        continuous_snd }
  refine ⟨shear.continuous.measurable, ?_⟩
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  change (Measure.map shear (volume.prod volume)) (s ×ˢ t) = volume s * volume t
  rw [Measure.map_apply shear.continuous.measurable (hs.prod ht)]
  rw [← lintegral_indicator_one (shear.continuous.measurable (hs.prod ht))]
  have hind : (shear ⁻¹' (s ×ˢ t)).indicator (1 : Euclid2 × Euclid2 → ℝ≥0∞) =
      fun p ↦ (s ×ˢ t).indicator (fun _ ↦ (1 : ℝ≥0∞)) (shear p) := by
    ext p; by_cases h : shear p ∈ s ×ˢ t <;> simp [h]
  rw [hind]
  rw [lintegral_prod_symm (μ := (volume : Measure Euclid2))
    (ν := (volume : Measure Euclid2))
    (f := fun p ↦ (s ×ˢ t).indicator (fun _ ↦ (1 : ℝ≥0∞)) (shear p))
    ((measurable_const.indicator (hs.prod ht)).comp shear.continuous.measurable).aemeasurable]
  have hinner : ∀ y' : Euclid2,
      ∫⁻ z' : Euclid2, (s ×ˢ t).indicator (fun _ ↦ (1 : ℝ≥0∞)) (z' + ε • y', y') =
        t.indicator (fun _ ↦ volume s) y' := by
    intro y'
    by_cases hy : y' ∈ t
    · simp only [hy, indicator_of_mem]
      have hsub : (fun z' : Euclid2 ↦ (s ×ˢ t).indicator (fun _ ↦ (1 : ℝ≥0∞)) (z' + ε • y', y')) =
          fun z' ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z' + ε • y') := by
        ext z'; by_cases hz : z' + ε • y' ∈ s <;> simp [hz, hy]
      rw [hsub, lintegral_add_right_eq_self (s.indicator fun _ ↦ (1 : ℝ≥0∞)) (ε • y'),
        lintegral_indicator_const hs, one_mul]
    · simp [hy]
  have hshear : ∀ p : Euclid2 × Euclid2, shear p = (p.1 + ε • p.2, p.2) := fun _ ↦ rfl
  simp_rw [hshear, hinner, lintegral_indicator_const ht]

private lemma integral_halfSpaceLift_slice_eq {g : Euclid2 → ℝ} (hg : MemLp g 2 volume)
    {φ : Euclid3 → ℝ} (hφ_cd : ContDiff ℝ 1 φ) (hφ_cs : HasCompactSupport φ)
    (hH_int : IntegrableOn (fun x : Euclid3 ↦ halfSpaceLiftGrad g x 2 * φ x +
      ifHlfSpceLift g x * fderiv ℝ φ x (EuclideanSpace.single 2 1))
      (ifUpprHlf3 : Set Euclid3) volume)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∫ x in {x : Euclid3 | ε < x 2},
        (halfSpaceLiftGrad g x 2 * φ x +
          ifHlfSpceLift g x * fderiv ℝ φ x (EuclideanSpace.single 2 1)) =
      - (liftChi ε * ∫ z' : Euclid2, g z' *
          ∫ y' : Euclid2, liftRho y' * φ (@euclideanSplitJoin 3 (z' + ε • y') ε)) := by
  set H : Euclid3 → ℝ := fun x ↦
    halfSpaceLiftGrad g x 2 * φ x + ifHlfSpceLift g x * fderiv ℝ φ x (EuclideanSpace.single 2 1)
  have hdφ_cont : Continuous (fun x : Euclid3 ↦ fderiv ℝ φ x (EuclideanSpace.single 2 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (2 : Fin 3) 1)).continuous.comp
      (hφ_cd.continuous_fderiv one_ne_zero)
  rw [integral_Ioi_slice_eq (hH_int.mono_set fun x hx ↦ mem_ifUpprHlf3.mpr (hε0.trans hx))]
  have h1d : ∀ x' : Euclid2,
      ∫ t in Ioi ε, H (@euclideanSplitJoin 3 x' t) =
        - (ifHlfSpceLift g (@euclideanSplitJoin 3 x' ε) * φ (@euclideanSplitJoin 3 x' ε)) := by
    intro x'
    have hzero_gt : ∀ t : ℝ, 1 < t → H (@euclideanSplitJoin 3 x' t) = 0 := fun t ht ↦ by
      have hgt : 1 / 2 < t := by linarith
      simp [H, ifHlfSpceLift_apply, halfSpaceLiftGrad_apply_two, euclideanSplitJoin_apply,
        liftChi_eq_zero_of_ge hgt.le, deriv_liftChi_eq_zero_of_ge hgt]
    have hcut : ∫ t in Ioi ε, H (@euclideanSplitJoin 3 x' t) =
        ∫ t in Ioc ε 1, H (@euclideanSplitJoin 3 x' t) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      by_cases ht1 : ε < t
      · by_cases ht2 : t ≤ 1
        · simp [ht1, ht2]
        · have hni : t ∉ Ioc ε 1 := fun h ↦ ht2 h.2
          simp [ht1, hni, hzero_gt t (not_le.mp ht2)]
      · have hni : t ∉ Ioc ε 1 := fun h ↦ ht1 h.1
        simp [ht1, hni]
    rw [hcut, ← intervalIntegral.integral_of_le hε1.le]
    have hpath : Continuous (fun t : ℝ ↦ @euclideanSplitJoin 3 x' t) :=
      continuous_euclideanSplitJoin3.comp (continuous_const.prodMk continuous_id)
    have hder : ∀ t ∈ uIcc ε 1,
        HasDerivAt (fun s : ℝ ↦ ifHlfSpceLift g (@euclideanSplitJoin 3 x' s) *
            φ (@euclideanSplitJoin 3 x' s))
          (H (@euclideanSplitJoin 3 x' t)) t := by
      intro t ht
      rw [Set.uIcc_of_le hε1.le] at ht
      have ht_pos : 0 < t := hε0.trans_le ht.1
      have hsplit_eq : (fun s : ℝ ↦ @euclideanSplitJoin 3 x' s) =
          fun s : ℝ ↦ @euclideanSplitJoin 3 x' 0 +
            s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
        ext s i
        fin_cases i <;> simp [euclideanSplitJoin_apply]
      have hp_der : HasDerivAt (fun s : ℝ ↦ @euclideanSplitJoin 3 x' s)
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) t := by
        rw [hsplit_eq]
        simpa using ((hasDerivAt_id t).smul_const
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add (@euclideanSplitJoin 3 x' 0)
      have hG_der : HasDerivAt (fun s : ℝ ↦ ifHlfSpceLift g (@euclideanSplitJoin 3 x' s))
          (halfSpaceLiftGrad g (@euclideanSplitJoin 3 x' t) 2) t := by
        have hfd := hasFDerivAt_halfSpaceLift hg (x := @euclideanSplitJoin 3 x' t)
          (mem_ifUpprHlf3.mpr (by simpa [euclideanSplitJoin_apply] using ht_pos))
        simpa only [Function.comp_def, innerSL_apply_apply,
          EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial] using
          hfd.comp_hasDerivAt t hp_der
      have hφ_der : HasDerivAt (fun s : ℝ ↦ φ (@euclideanSplitJoin 3 x' s))
          (fderiv ℝ φ (@euclideanSplitJoin 3 x' t) (EuclideanSpace.single 2 1)) t :=
        (hφ_cd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hp_der
      exact hG_der.mul hφ_der
    have hH_cont : ContinuousOn (fun t : ℝ ↦ H (@euclideanSplitJoin 3 x' t)) (uIcc ε 1) := by
      rw [Set.uIcc_of_le hε1.le]
      have hmem_u : ∀ t ∈ Icc ε 1, @euclideanSplitJoin 3 x' t ∈ (ifUpprHlf3 : Set Euclid3) :=
        fun t ht ↦ mem_ifUpprHlf3.mpr (by simpa [euclideanSplitJoin_apply] using hε0.trans_le ht.1)
      have hG_cont := (contDiffOn_ifHlfSpceLift hg).continuousOn.comp hpath.continuousOn hmem_u
      have hDG_cont :=
        ((EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).continuous.comp_continuousOn
          (continuousOn_halfSpaceLiftGrad hg)).comp hpath.continuousOn hmem_u
      exact (hDG_cont.mul (hφ_cd.continuous.comp hpath).continuousOn).add
        (hG_cont.mul (hdφ_cont.comp hpath).continuousOn)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hH_cont.intervalIntegrable]
    have h1_zero : ifHlfSpceLift g (@euclideanSplitJoin 3 x' 1) = 0 := by
      simp [ifHlfSpceLift_apply, euclideanSplitJoin_apply,
        liftChi_eq_zero_of_ge (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    rw [h1_zero, zero_mul, zero_sub]
  simp_rw [h1d]
  rw [integral_neg]
  congr 1
  have hprod_eq : ∀ x' : Euclid2,
      ifHlfSpceLift g (@euclideanSplitJoin 3 x' ε) * φ (@euclideanSplitJoin 3 x' ε) =
        liftChi ε * ∫ y' : Euclid2,
          liftRho y' * g (x' - ε • y') * φ (@euclideanSplitJoin 3 x' ε) := by
    intro x'
    have h2 : (@euclideanSplitJoin 3 x' ε) 2 = ε := by simp [euclideanSplitJoin_apply]
    simp only [ifHlfSpceLift_apply, tangentialCoord_euclideanSplitJoin, h2,
      mul_assoc, ← integral_mul_const]
  simp_rw [hprod_eq]
  rw [integral_const_mul]
  congr 1
  obtain ⟨R, hR⟩ := hφ_cs.isCompact.isBounded.subset_closedBall (0 : Euclid3)
  obtain ⟨Mφ, hMφ⟩ := hφ_cs.isCompact.exists_bound_of_continuousOn hφ_cd.continuous.continuousOn
  have hφ_le : ∀ x : Euclid3, ‖φ x‖ ≤ max Mφ 0 := fun x ↦ by
    by_cases hx : x ∈ tsupport φ
    · exact (hMφ x hx).trans (le_max_left Mφ 0)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right Mφ 0
  have hpull_int : Integrable
      (fun p : Euclid2 × Euclid2 ↦
        liftRho p.2 * g p.1 * φ (@euclideanSplitJoin 3 (p.1 + ε • p.2) ε))
      (volume.prod volume) := by
    have hφ_meas : Continuous (fun p : Euclid2 × Euclid2 ↦
        liftRho p.2 * φ (@euclideanSplitJoin 3 (p.1 + ε • p.2) ε)) :=
      (contDiff_liftRho.continuous.comp continuous_snd).mul
        (hφ_cd.continuous.comp (continuous_euclideanSplitJoin3.comp
          ((continuous_fst.add (continuous_snd.const_smul ε)).prodMk continuous_const)))
    have haesm : AEStronglyMeasurable
        (fun p : Euclid2 × Euclid2 ↦
          liftRho p.2 * g p.1 * φ (@euclideanSplitJoin 3 (p.1 + ε • p.2) ε))
        (volume.prod volume) :=
      (hφ_meas.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_fst).congr
        (Eventually.of_forall fun p ↦ by dsimp only [Pi.mul_apply]; ring)
    let B : Set Euclid2 := closedBall (0 : Euclid2) (max R 0 + 1)
    have hdom : ∀ p : Euclid2 × Euclid2,
        ‖liftRho p.2 * g p.1 * φ (@euclideanSplitJoin 3 (p.1 + ε • p.2) ε)‖ ≤
          (B.indicator (fun z' ↦ max Mφ 0 * ‖g z'‖) p.1) * ‖liftRho p.2‖ := by
      intro ⟨z', y'⟩
      by_cases hy : ‖y'‖ < 1 / 2
      · by_cases hz : z' ∈ B
        · rw [indicator_of_mem hz, norm_mul, norm_mul]
          calc ‖liftRho y'‖ * ‖g z'‖ * ‖φ (@euclideanSplitJoin 3 (z' + ε • y') ε)‖
              ≤ ‖liftRho y'‖ * ‖g z'‖ * max Mφ 0 :=
                mul_le_mul_of_nonneg_left (hφ_le _) (by positivity)
            _ = max Mφ 0 * ‖g z'‖ * ‖liftRho y'‖ := by ring
        · have hgt : R < ‖@euclideanSplitJoin 3 (z' + ε • y') ε‖ := by
            rw [mem_closedBall_zero_iff, not_le] at hz
            have h1 : ‖z'‖ - ε * ‖y'‖ ≤ ‖z' + ε • y'‖ := by
              have := norm_sub_norm_le z' (-(ε • y'))
              simpa [norm_smul, Real.norm_of_nonneg hε0.le] using this
            have h2 : ε * ‖y'‖ < 1 := by nlinarith
            have h3 : ‖z' + ε • y'‖ ≤ ‖@euclideanSplitJoin 3 (z' + ε • y') ε‖ := by
              simpa [tangentialCoord_euclideanSplitJoin] using
                norm_tangentialCoord_le (@euclideanSplitJoin 3 (z' + ε • y') ε)
            have hRle : R ≤ max R 0 := le_max_left R 0
            linarith
          have hnt : @euclideanSplitJoin 3 (z' + ε • y') ε ∉ tsupport φ := fun hmem ↦ by
            have := hR hmem; rw [mem_closedBall_zero_iff] at this; linarith
          rw [image_eq_zero_of_notMem_tsupport hnt, mul_zero, norm_zero]
          exact mul_nonneg (indicator_nonneg (fun _ _ ↦ by positivity) _) (norm_nonneg _)
      · rw [liftRho_eq_zero_of_norm_ge (not_lt.mp hy), zero_mul, zero_mul, norm_zero, mul_zero]
    have hint1 : Integrable (B.indicator (fun z' ↦ max Mφ 0 * ‖g z'‖)) volume := by
      have hBfin : volume B ≠ ⊤ :=
        (isCompact_closedBall (0 : Euclid2) (max R 0 + 1)).measure_lt_top.ne
      have hM_lp : MemLp (B.indicator (fun _ : Euclid2 ↦ max Mφ 0)) 2 volume :=
        memLp_indicator_const 2 isClosed_closedBall.measurableSet.nullMeasurableSet _ (Or.inr hBfin)
      refine (hM_lp.integrable_mul hg.norm).congr (Eventually.of_forall fun z' ↦ ?_)
      by_cases hz : z' ∈ B <;> simp [hz]
    have hint2 : Integrable (fun y' : Euclid2 ↦ ‖liftRho y'‖) volume :=
      (contDiff_liftRho.continuous.integrable_of_hasCompactSupport hasCompactSupport_liftRho).norm
    exact (hint1.mul_prod hint2).mono' haesm (Eventually.of_forall hdom)
  let shear : Euclid2 × Euclid2 ≃ₜ Euclid2 × Euclid2 :=
    { toFun := fun p ↦ (p.1 + ε • p.2, p.2)
      invFun := fun p ↦ (p.1 - ε • p.2, p.2)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp
      continuous_toFun := (continuous_fst.add (continuous_snd.const_smul ε)).prodMk
        continuous_snd
      continuous_invFun := (continuous_fst.sub (continuous_snd.const_smul ε)).prodMk
        continuous_snd }
  have hshear_mp : MeasurePreserving shear (volume.prod volume) (volume.prod volume) :=
    measurePreserving_shear2 ε
  have horig_int : Integrable
      (fun p : Euclid2 × Euclid2 ↦
        liftRho p.2 * g (p.1 - ε • p.2) * φ (@euclideanSplitJoin 3 p.1 ε))
      (volume.prod volume) :=
    (hshear_mp.integrable_comp_emb shear.measurableEmbedding).mp
      (by simpa [shear, Function.comp_def] using hpull_int)
  rw [← integral_prod _ horig_int,
    ← hshear_mp.integral_comp' (f := shear.toMeasurableEquiv)
      (fun p : Euclid2 × Euclid2 ↦
        liftRho p.2 * g (p.1 - ε • p.2) * φ (@euclideanSplitJoin 3 p.1 ε))]
  have hsimp : (fun p : Euclid2 × Euclid2 ↦
      liftRho (shear.toMeasurableEquiv p).2 *
        g ((shear.toMeasurableEquiv p).1 - ε • (shear.toMeasurableEquiv p).2) *
        φ (@euclideanSplitJoin 3 (shear.toMeasurableEquiv p).1 ε)) =
      fun p ↦ liftRho p.2 * g p.1 * φ (@euclideanSplitJoin 3 (p.1 + ε • p.2) ε) := by
    ext ⟨z', y'⟩; simp [shear]
  rw [hsimp, integral_prod _ hpull_int]
  refine integral_congr_ae (Eventually.of_forall fun z' ↦ ?_)
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y' ↦ by ring)

private lemma tendsto_halfSpaceLift_trace_rhs {g : Euclid2 → ℝ} (hg : MemLp g 2 volume)
    {φ : Euclid3 → ℝ} (hφ_cd : ContDiff ℝ 1 φ) (hφ_cs : HasCompactSupport φ) :
    Tendsto
      (fun ε : ℝ ↦ - (liftChi ε * ∫ z' : Euclid2, g z' *
        ∫ y' : Euclid2, liftRho y' * φ (@euclideanSplitJoin 3 (z' + ε • y') ε)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (- ∫ z' : Euclid2, g z' * φ (@euclideanSplitJoin 3 z' 0))) := by
  obtain ⟨R, hR⟩ := hφ_cs.isCompact.isBounded.subset_closedBall (0 : Euclid3)
  obtain ⟨Mφ, hMφ⟩ := hφ_cs.isCompact.exists_bound_of_continuousOn hφ_cd.continuous.continuousOn
  have hφ_le : ∀ x : Euclid3, ‖φ x‖ ≤ max Mφ 0 := fun x ↦ by
    by_cases hx : x ∈ tsupport φ
    · exact (hMφ x hx).trans (le_max_left Mφ 0)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right Mφ 0
  have hlim_inner : ∀ z' : Euclid2,
      Tendsto (fun ε : ℝ ↦ ∫ y' : Euclid2, liftRho y' * φ (@euclideanSplitJoin 3 (z' + ε • y') ε))
        (𝓝[>] (0 : ℝ)) (𝓝 (φ (@euclideanSplitJoin 3 z' 0))) := by
    intro z'
    have hlim_int : Tendsto
        (fun ε : ℝ ↦ ∫ y' : Euclid2, liftRho y' * φ (@euclideanSplitJoin 3 (z' + ε • y') ε))
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ y' : Euclid2, liftRho y' * φ (@euclideanSplitJoin 3 z' 0))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun y' : Euclid2 ↦ max Mφ 0 * ‖liftRho y'‖)
        (Eventually.of_forall fun ε ↦
          (contDiff_liftRho.continuous.mul (hφ_cd.continuous.comp
            (continuous_euclideanSplitJoin3.comp
              ((continuous_const.add (continuous_id'.const_smul ε)).prodMk
                continuous_const)))).aestronglyMeasurable)
        (Eventually.of_forall fun ε ↦ Eventually.of_forall fun y' ↦ by
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hφ_le _) (norm_nonneg _))
        ((contDiff_liftRho.continuous.integrable_of_hasCompactSupport
          hasCompactSupport_liftRho).norm.const_mul _)
        (Eventually.of_forall fun y' ↦ ?_)
      have hc : Continuous (fun ε : ℝ ↦
          liftRho y' * φ (@euclideanSplitJoin 3 (z' + ε • y') ε)) :=
        continuous_const.mul (hφ_cd.continuous.comp
          (continuous_euclideanSplitJoin3.comp
            ((continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_id)))
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa [integral_mul_const, integral_liftRho] using hlim_int
  have hchi_lim : Tendsto liftChi (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    rw [← liftChi_zero]
    exact contDiff_liftChi.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  let B : Set Euclid2 := closedBall (0 : Euclid2) (max R 0 + 1)
  let Cρ : ℝ := max Mφ 0 * ∫ y' : Euclid2, ‖liftRho y'‖
  have hbound_int : Integrable (B.indicator (fun z' ↦ Cρ * ‖g z'‖)) volume := by
    have hBfin : volume B ≠ ⊤ :=
      (isCompact_closedBall (0 : Euclid2) (max R 0 + 1)).measure_lt_top.ne
    have hC_lp : MemLp (B.indicator (fun _ : Euclid2 ↦ Cρ)) 2 volume :=
      memLp_indicator_const 2 isClosed_closedBall.measurableSet.nullMeasurableSet Cρ (Or.inr hBfin)
    refine (hC_lp.integrable_mul hg.norm).congr (Eventually.of_forall fun z' ↦ ?_)
    by_cases hz : z' ∈ B <;> simp [hz]
  have hint_lim : Tendsto
      (fun ε : ℝ ↦ ∫ z' : Euclid2, g z' *
        ∫ y' : Euclid2, liftRho y' * φ (@euclideanSplitJoin 3 (z' + ε • y') ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ z' : Euclid2, g z' * φ (@euclideanSplitJoin 3 z' 0))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (B.indicator (fun z' ↦ Cρ * ‖g z'‖))
      (Eventually.of_forall fun ε ↦ ?_)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) fun ε hε ↦
        Eventually.of_forall fun z' ↦ ?_)
      hbound_int
      (Eventually.of_forall fun z' ↦ tendsto_const_nhds.mul (hlim_inner z'))
    · have hc : Continuous (fun z' : Euclid2 ↦
          ∫ y' : Euclid2, liftRho y' * φ (@euclideanSplitJoin 3 (z' + ε • y') ε)) :=
        continuous_of_dominated
          (fun _ ↦ (contDiff_liftRho.continuous.mul (hφ_cd.continuous.comp
            (continuous_euclideanSplitJoin3.comp
              ((continuous_const.add (continuous_id'.const_smul ε)).prodMk
                continuous_const)))).aestronglyMeasurable)
          (fun _ ↦ Eventually.of_forall fun y' ↦ by
            rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hφ_le _) (norm_nonneg _))
          ((contDiff_liftRho.continuous.integrable_of_hasCompactSupport
            hasCompactSupport_liftRho).norm.const_mul _)
          (Eventually.of_forall fun _ ↦
            continuous_const.mul (hφ_cd.continuous.comp
              (continuous_euclideanSplitJoin3.comp
                ((continuous_id.add continuous_const).prodMk continuous_const))))
      exact hg.aestronglyMeasurable.mul hc.aestronglyMeasurable
    · by_cases hz : z' ∈ B
      · rw [indicator_of_mem hz, norm_mul]
        have hinner_le :
            ‖∫ y' : Euclid2, liftRho y' * φ (@euclideanSplitJoin 3 (z' + ε • y') ε)‖ ≤ Cρ := by
          calc ‖∫ y' : Euclid2, liftRho y' * φ (@euclideanSplitJoin 3 (z' + ε • y') ε)‖
              ≤ ∫ y' : Euclid2, ‖liftRho y' * φ (@euclideanSplitJoin 3 (z' + ε • y') ε)‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ y' : Euclid2, max Mφ 0 * ‖liftRho y'‖ :=
                integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
                  ((contDiff_liftRho.continuous.integrable_of_hasCompactSupport
                    hasCompactSupport_liftRho).norm.const_mul _)
                  (Eventually.of_forall fun y' ↦ by
                    dsimp only
                    rw [norm_mul, mul_comm]
                    exact mul_le_mul_of_nonneg_right (hφ_le _) (norm_nonneg _))
            _ = Cρ := integral_const_mul _ _
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hinner_le (norm_nonneg _)
      · rw [indicator_of_notMem hz]
        have hzero :
            ∫ y' : Euclid2, liftRho y' * φ (@euclideanSplitJoin 3 (z' + ε • y') ε) = 0 := by
          refine integral_eq_zero_of_ae (Eventually.of_forall fun y' ↦ ?_)
          dsimp only
          rw [Pi.zero_apply]
          by_cases hy : ‖y'‖ < 1 / 2
          · have hgt : R < ‖@euclideanSplitJoin 3 (z' + ε • y') ε‖ := by
              rw [mem_closedBall_zero_iff, not_le] at hz
              have h1 : ‖z'‖ - ε * ‖y'‖ ≤ ‖z' + ε • y'‖ := by
                have := norm_sub_norm_le z' (-(ε • y'))
                simpa [norm_smul, Real.norm_of_nonneg hε.1.le] using this
              have h2 : ε * ‖y'‖ < 1 := by nlinarith [hε.1, hε.2]
              have h3 : ‖z' + ε • y'‖ ≤ ‖@euclideanSplitJoin 3 (z' + ε • y') ε‖ := by
                simpa [tangentialCoord_euclideanSplitJoin] using
                  norm_tangentialCoord_le (@euclideanSplitJoin 3 (z' + ε • y') ε)
              have hRle : R ≤ max R 0 := le_max_left R 0
              linarith
            have hnt : @euclideanSplitJoin 3 (z' + ε • y') ε ∉ tsupport φ := fun hmem ↦ by
              have := hR hmem; rw [mem_closedBall_zero_iff] at this; linarith
            rw [image_eq_zero_of_notMem_tsupport hnt, mul_zero]
          · rw [liftRho_eq_zero_of_norm_ge (not_lt.mp hy), zero_mul]
        rw [hzero, mul_zero, norm_zero]
  simpa using (hchi_lim.mul hint_lim).neg

private lemma integral_halfSpaceLift_trace_ibp {g : Euclid2 → ℝ} (hg : MemLp g 2 volume)
    (hG_mem : MemLp (ifHlfSpceLift g) 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)))
    (hDG_mem : MemLp (halfSpaceLiftGrad g) 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)))
    {φ : Euclid3 → ℝ} (hφ_cd : ContDiff ℝ 1 φ) (hφ_cs : HasCompactSupport φ) :
    ∫ x in (ifUpprHlf3 : Set Euclid3),
        (halfSpaceLiftGrad g x 2 * φ x +
          ifHlfSpceLift g x * fderiv ℝ φ x (EuclideanSpace.single 2 1)) =
      - ∫ x' : Euclid2, g x' * φ (@euclideanSplitJoin 3 x' 0) := by
  set H : Euclid3 → ℝ := fun x ↦
    halfSpaceLiftGrad g x 2 * φ x + ifHlfSpceLift g x * fderiv ℝ φ x (EuclideanSpace.single 2 1)
  have hφ_mem : MemLp φ 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)) :=
    (hφ_cd.continuous.memLp_of_hasCompactSupport hφ_cs).restrict _
  have hdφ_cont : Continuous (fun x : Euclid3 ↦ fderiv ℝ φ x (EuclideanSpace.single 2 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (2 : Fin 3) 1)).continuous.comp
      (hφ_cd.continuous_fderiv one_ne_zero)
  have hdφ_mem : MemLp (fun x : Euclid3 ↦ fderiv ℝ φ x (EuclideanSpace.single 2 1)) 2
      (volume.restrict (ifUpprHlf3 : Set Euclid3)) :=
    (hdφ_cont.memLp_of_hasCompactSupport (hφ_cs.fderiv_apply ℝ _)).restrict _
  have hDG2_mem : MemLp (fun x : Euclid3 ↦ halfSpaceLiftGrad g x 2) 2
      (volume.restrict (ifUpprHlf3 : Set Euclid3)) :=
    (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).comp_memLp' hDG_mem
  have hH_int : IntegrableOn H (ifUpprHlf3 : Set Euclid3) volume :=
    (hDG2_mem.integrable_mul hφ_mem).add (hG_mem.integrable_mul hdφ_mem)
  have hlim_left : Tendsto (fun ε : ℝ ↦ ∫ x in {x : Euclid3 | ε < x 2}, H x)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in (ifUpprHlf3 : Set Euclid3), H x)) := by
    have hrew : ∀ ε > (0 : ℝ),
        ∫ x in {x : Euclid3 | ε < x 2}, H x =
          ∫ x in (ifUpprHlf3 : Set Euclid3), ({x : Euclid3 | ε < x 2}).indicator H x := by
      intro ε hε
      have hmeas : MeasurableSet {x : Euclid3 | ε < x 2} :=
        (isOpen_lt continuous_const
          (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).continuous).measurableSet
      rw [integral_indicator hmeas, Measure.restrict_restrict hmeas,
        inter_eq_self_of_subset_left fun x hx ↦ mem_ifUpprHlf3.mpr (hε.trans hx)]
    refine Filter.Tendsto.congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ (hrew ε hε).symm) ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖H x‖)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε _ ↦
        hH_int.aestronglyMeasurable.indicator
          (isOpen_lt continuous_const
            (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).continuous).measurableSet)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε _ ↦ Eventually.of_forall fun x ↦ by
        by_cases hx : ε < x 2 <;> simp [hx])
      hH_int.norm ?_
    filter_upwards [ae_restrict_mem ifUpprHlf3.isOpen.measurableSet] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (mem_ifUpprHlf3.mp hx)] with ε hε
    simp [hε.2]
  have hlim_left' := hlim_left.congr'
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) fun ε hε ↦
      integral_halfSpaceLift_slice_eq hg hφ_cd hφ_cs hH_int hε.1 hε.2)
  exact tendsto_nhds_unique hlim_left' (tendsto_halfSpaceLift_trace_rhs hg hφ_cd hφ_cs)

/-! ### Main $H^{1/2}(\mathbb{R}^2) \to H^1(\mathbb{R}^3_+)$ lift theorem -/

private lemma norm_euclid3_le_sum_abs (v : Euclid3) :
    ‖v‖ ≤ |v 0| + |v 1| + |v 2| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [Fin.sum_univ_three]
  have h0 : 0 ≤ |v 0| := abs_nonneg _
  have h1 : 0 ≤ |v 1| := abs_nonneg _
  have h2 : 0 ≤ |v 2| := abs_nonneg _
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_abs (v 0), sq_abs (v 1), sq_abs (v 2)]

private lemma eLpNorm_euclid3_le_sum_coords {μ : Measure Euclid3} {F : Euclid3 → Euclid3}
    (hF : AEStronglyMeasurable F μ) :
    eLpNorm F 2 μ ≤
      eLpNorm (fun x ↦ F x 0) 2 μ + eLpNorm (fun x ↦ F x 1) 2 μ +
        eLpNorm (fun x ↦ F x 2) 2 μ := by
  let f0 : Euclid3 → ℝ := fun x ↦ ‖F x 0‖
  let f1 : Euclid3 → ℝ := fun x ↦ ‖F x 1‖
  let f2 : Euclid3 → ℝ := fun x ↦ ‖F x 2‖
  have h1 : eLpNorm F 2 μ ≤ eLpNorm ((f0 + f1) + f2) 2 μ :=
    eLpNorm_mono_real hF fun x ↦ by
      simpa only [f0, f1, f2, Pi.add_apply, Real.norm_eq_abs] using norm_euclid3_le_sum_abs (F x)
  have h2 : eLpNorm ((f0 + f1) + f2) 2 μ ≤ eLpNorm (f0 + f1) 2 μ + eLpNorm f2 2 μ :=
    eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have h3 : eLpNorm (f0 + f1) 2 μ ≤ eLpNorm f0 2 μ + eLpNorm f1 2 μ :=
    eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hcoord : ∀ i : Fin 3, AEStronglyMeasurable (fun x ↦ F x i) μ := fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp_aestronglyMeasurable hF
  have h4 := h1.trans (h2.trans (add_le_add h3 le_rfl))
  dsimp only [f0, f1, f2] at h4
  rw [eLpNorm_norm (fun x ↦ F x 0) (hcoord 0), eLpNorm_norm (fun x ↦ F x 1) (hcoord 1),
    eLpNorm_norm (fun x ↦ F x 2) (hcoord 2)] at h4
  exact h4

/-- Universal $H^{1/2}(\mathbb{R}^2) \to H^1(\mathbb{R}^3_+)$ convolution extension theorem:
there exists an absolute constant $C > 0$ such that every $g \in L^2(\mathbb{R}^2)$ with finite
Gagliardo $H^{1/2}$ seminorm admits a $C^1$ lift $(G, DG)$ on `ifUpprHlf3` with
$\|G\|_{L^2(\mathbb{R}^3_+)} + \|DG\|_{L^2(\mathbb{R}^3_+)} \le C (\|g\|_{L^2} + [g]_{H^{1/2}})$,
tangential translation estimate on `ifUpprHlf3`, and exact Gauss--Green trace identity against all
compactly supported $C^1$ test functions on $\mathbb{R}^3$. -/
theorem exists_halfSpaceLift_of_gagliardo :
    ∃ C : ℝ, 0 < C ∧ ∀ g : EuclideanSpace ℝ (Fin 2) → ℝ,
      MemLp g 2 volume →
      gagliardoSeminorm 2 (1 / 2) 2 univ volume g ≠ ⊤ →
      ∃ (G : Euclid3 → ℝ) (DG : Euclid3 → Euclid3),
        ContDiffOn ℝ 1 G (ifUpprHlf3 : Set Euclid3) ∧
        (∀ x ∈ (ifUpprHlf3 : Set Euclid3), HasFDerivAt G (innerSL ℝ (DG x)) x) ∧
        MemLp G 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)) ∧
        MemLp DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)) ∧
        eLpNorm G 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)) +
            eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)) ≤
          ENNReal.ofReal C *
            (eLpNorm g 2 volume + gagliardoSeminorm 2 (1 / 2) 2 univ volume g) ∧
        (∀ (k : Fin 2) (h : ℝ),
          eLpNorm (fun x : Euclid3 ↦ G (x + h • EuclideanSpace.single k.castSucc 1) - G x)
            2 (volume.restrict (ifUpprHlf3 : Set Euclid3)) ≤
          ENNReal.ofReal |h| * eLpNorm DG 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))) ∧
        (∀ φ : Euclid3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          ∫ x in (ifUpprHlf3 : Set Euclid3),
              (DG x 2 * φ x + G x * fderiv ℝ φ x (EuclideanSpace.single 2 1)) =
            - ∫ x' : EuclideanSpace ℝ (Fin 2), g x' * φ (@euclideanSplitJoin 3 x' 0)) := by
  have hdchi_cs : HasCompactSupport (deriv liftChi) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      fun t ht ↦ by
        constructor <;> by_contra hlt <;> push Not at hlt
        · exact ht (deriv_liftChi_eq_zero_of_le (by linarith))
        · exact ht (deriv_liftChi_eq_zero_of_ge (by linarith))
  obtain ⟨M1, hM1⟩ := hdchi_cs.isCompact.exists_bound_of_continuousOn
    (contDiff_liftChi.continuous_deriv (by simp)).continuousOn
  let Mχ' : ℝ := max M1 0
  have hMχ'_nn : 0 ≤ Mχ' := le_max_right M1 0
  have hdchi_le : ∀ t : ℝ, |deriv liftChi t| ≤ Mχ' := fun t ↦ by
    by_cases ht : t ∈ tsupport (deriv liftChi)
    · simpa only [Real.norm_eq_abs] using (hM1 t ht).trans (le_max_left M1 0)
    · rw [image_eq_zero_of_notMem_tsupport ht, abs_zero]; exact hMχ'_nn
  have hkernel_fin : ∀ K : Euclid2 → ℝ, Continuous K →
      (∫⁻ y' in ball (0 : Euclid2) 1, ‖K y'‖ₑ ^ (2 : ℝ)) ≠ ⊤ := fun K hK ↦ by
    obtain ⟨MK, hMK⟩ :=
      (isCompact_closedBall (0 : Euclid2) 1).exists_bound_of_continuousOn hK.continuousOn
    have hle : ∫⁻ y' in ball (0 : Euclid2) 1, ‖K y'‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (max MK 0) ^ (2 : ℝ) * volume (ball (0 : Euclid2) 1) := by
      calc ∫⁻ y' in ball (0 : Euclid2) 1, ‖K y'‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ _ in ball (0 : Euclid2) 1, ENNReal.ofReal (max MK 0) ^ (2 : ℝ) :=
            setLIntegral_mono_ae' measurableSet_ball (Eventually.of_forall fun y' hy' ↦ by
              refine ENNReal.rpow_le_rpow ?_ (by norm_num)
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal
                ((hMK y' (ball_subset_closedBall hy')).trans (le_max_left MK 0)))
        _ = ENNReal.ofReal (max MK 0) ^ (2 : ℝ) * volume (ball (0 : Euclid2) 1) := by
            rw [setLIntegral_const]
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
        measure_ball_lt_top.ne) hle
  have hvol_fin : volume (ball (0 : Euclid2) 1) ≠ ⊤ := measure_ball_lt_top.ne
  let c0 : ℝ≥0∞ := ENNReal.ofReal 1 *
    (∫⁻ y' in ball (0 : Euclid2) 1, ‖liftRho y'‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
    (volume (ball (0 : Euclid2) 1)) ^ (1 / 2 : ℝ)
  let c20 : ℝ≥0∞ := ENNReal.ofReal Mχ' *
    (∫⁻ y' in ball (0 : Euclid2) 1, ‖liftRho y'‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
    (volume (ball (0 : Euclid2) 1)) ^ (1 / 2 : ℝ)
  let ck0 : ℝ≥0∞ := ENNReal.ofReal 1 *
    (∫⁻ y' in ball (0 : Euclid2) 1, ‖liftKTan 0 y'‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
    (ENNReal.ofReal (1 / 3)) ^ (1 / 2 : ℝ)
  let ck1 : ℝ≥0∞ := ENNReal.ofReal 1 *
    (∫⁻ y' in ball (0 : Euclid2) 1, ‖liftKTan 1 y'‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
    (ENNReal.ofReal (1 / 3)) ^ (1 / 2 : ℝ)
  let ckr : ℝ≥0∞ := ENNReal.ofReal 1 *
    (∫⁻ y' in ball (0 : Euclid2) 1, ‖liftKRad y'‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
    (ENNReal.ofReal (1 / 3)) ^ (1 / 2 : ℝ)
  have hc0_fin : c0 ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hkernel_fin _ contDiff_liftRho.continuous)))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hvol_fin)
  have hc20_fin : c20 ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hkernel_fin _ contDiff_liftRho.continuous)))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hvol_fin)
  have hck0_fin : ck0 ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hkernel_fin _ (contDiff_liftKTan 0).continuous)))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  have hck1_fin : ck1 ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hkernel_fin _ (contDiff_liftKTan 1).continuous)))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  have hckr_fin : ckr ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hkernel_fin _ contDiff_liftKRad.continuous)))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  let Cenn : ℝ≥0∞ := 1 + c0 + c20 + ck0 + ck1 + ckr
  have hCenn_fin : Cenn ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hc0_fin⟩, hc20_fin⟩,
        hck0_fin⟩, hck1_fin⟩, hckr_fin⟩
  refine ⟨Cenn.toReal, ?_, ?_⟩
  · have h1le : (1 : ℝ≥0∞) ≤ Cenn := by
      simp only [Cenn]
      exact le_add_right (le_add_right (le_add_right (le_add_right (le_add_right le_rfl))))
    have hpos : (1 : ℝ) ≤ Cenn.toReal := by simpa using ENNReal.toReal_mono hCenn_fin h1le
    linarith
  intro g hg hg_semi
  refine ⟨ifHlfSpceLift g, halfSpaceLiftGrad g, contDiffOn_ifHlfSpceLift hg,
    fun x hx ↦ hasFDerivAt_halfSpaceLift hg hx, ?_⟩
  have hG_bound : eLpNorm (ifHlfSpceLift g) 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)) ≤
      c0 * eLpNorm g 2 volume := by
    have heq : ifHlfSpceLift g = fun x : Euclid3 ↦ liftChi (x 2) *
        ∫ y' : Euclid2, liftRho y' * g (tangentialCoord x - x 2 • y') :=
      funext (ifHlfSpceLift_apply g)
    rw [heq]
    exact eLpNorm_zeroOrder_kernel_le contDiff_liftChi.continuous
      (fun t ht ↦ liftChi_eq_zero_of_ge (by linarith)) (by norm_num) abs_liftChi_le_one
      contDiff_liftRho.continuous
      (fun y' hy' ↦ liftRho_eq_zero_of_norm_ge (by rw [mem_ball_zero_iff, not_lt] at hy'; linarith))
      hg
  have hDG0_bound : eLpNorm (fun x : Euclid3 ↦ halfSpaceLiftGrad g x 0) 2
      (volume.restrict (ifUpprHlf3 : Set Euclid3)) ≤
      ck0 * gagliardoSeminorm 2 (1 / 2) 2 univ volume g := by
    have heq : (fun x : Euclid3 ↦ halfSpaceLiftGrad g x 0) = fun x : Euclid3 ↦
        liftChi (x 2) * (x 2)⁻¹ *
          ∫ y' : Euclid2,
            liftKTan 0 y' * (g (tangentialCoord x - x 2 • y') - g (tangentialCoord x)) :=
      funext (halfSpaceLiftGrad_apply_zero g)
    rw [heq]
    exact eLpNorm_firstOrder_kernel_le contDiff_liftChi.continuous
      (fun t ht ↦ liftChi_eq_zero_of_ge (by linarith)) (by norm_num) abs_liftChi_le_one
      (contDiff_liftKTan 0).continuous
      (fun y' hy' ↦ liftKTan_eq_zero_of_norm_gt 0
        (by rw [mem_ball_zero_iff, not_lt] at hy'; linarith)) (integral_liftKTan 0) hg
  have hDG1_bound : eLpNorm (fun x : Euclid3 ↦ halfSpaceLiftGrad g x 1) 2
      (volume.restrict (ifUpprHlf3 : Set Euclid3)) ≤
      ck1 * gagliardoSeminorm 2 (1 / 2) 2 univ volume g := by
    have heq : (fun x : Euclid3 ↦ halfSpaceLiftGrad g x 1) = fun x : Euclid3 ↦
        liftChi (x 2) * (x 2)⁻¹ *
          ∫ y' : Euclid2,
            liftKTan 1 y' * (g (tangentialCoord x - x 2 • y') - g (tangentialCoord x)) :=
      funext (halfSpaceLiftGrad_apply_one g)
    rw [heq]
    exact eLpNorm_firstOrder_kernel_le contDiff_liftChi.continuous
      (fun t ht ↦ liftChi_eq_zero_of_ge (by linarith)) (by norm_num) abs_liftChi_le_one
      (contDiff_liftKTan 1).continuous
      (fun y' hy' ↦ liftKTan_eq_zero_of_norm_gt 1
        (by rw [mem_ball_zero_iff, not_lt] at hy'; linarith)) (integral_liftKTan 1) hg
  have hDG2a_bound : eLpNorm (fun x : Euclid3 ↦ deriv liftChi (x 2) *
        ∫ y' : Euclid2, liftRho y' * g (tangentialCoord x - x 2 • y')) 2
      (volume.restrict (ifUpprHlf3 : Set Euclid3)) ≤
      c20 * eLpNorm g 2 volume :=
    eLpNorm_zeroOrder_kernel_le (contDiff_liftChi.continuous_deriv (by simp))
      (fun t ht ↦ deriv_liftChi_eq_zero_of_ge (by linarith)) hMχ'_nn hdchi_le
      contDiff_liftRho.continuous
      (fun y' hy' ↦ liftRho_eq_zero_of_norm_ge (by rw [mem_ball_zero_iff, not_lt] at hy'; linarith))
      hg
  have hDG2b_bound : eLpNorm (fun x : Euclid3 ↦ liftChi (x 2) * (x 2)⁻¹ *
        ∫ y' : Euclid2,
          liftKRad y' * (g (tangentialCoord x - x 2 • y') - g (tangentialCoord x))) 2
      (volume.restrict (ifUpprHlf3 : Set Euclid3)) ≤
      ckr * gagliardoSeminorm 2 (1 / 2) 2 univ volume g :=
    eLpNorm_firstOrder_kernel_le contDiff_liftChi.continuous
      (fun t ht ↦ liftChi_eq_zero_of_ge (by linarith)) (by norm_num) abs_liftChi_le_one
      contDiff_liftKRad.continuous
      (fun y' hy' ↦ liftKRad_eq_zero_of_norm_gt
        (by rw [mem_ball_zero_iff, not_lt] at hy'; linarith)) integral_liftKRad hg
  have hDG_aesm : AEStronglyMeasurable (halfSpaceLiftGrad g)
      (volume.restrict (ifUpprHlf3 : Set Euclid3)) :=
    (continuousOn_halfSpaceLiftGrad hg).aestronglyMeasurable ifUpprHlf3.isOpen.measurableSet
  have hDG2_bound : eLpNorm (fun x : Euclid3 ↦ halfSpaceLiftGrad g x 2) 2
      (volume.restrict (ifUpprHlf3 : Set Euclid3)) ≤
      c20 * eLpNorm g 2 volume + ckr * gagliardoSeminorm 2 (1 / 2) 2 univ volume g := by
    let fa : Euclid3 → ℝ := fun x ↦ deriv liftChi (x 2) *
      ∫ y' : Euclid2, liftRho y' * g (tangentialCoord x - x 2 • y')
    let fb : Euclid3 → ℝ := fun x ↦ liftChi (x 2) * (x 2)⁻¹ *
      ∫ y' : Euclid2, liftKRad y' * (g (tangentialCoord x - x 2 • y') - g (tangentialCoord x))
    have heq : (fun x : Euclid3 ↦ halfSpaceLiftGrad g x 2) = fa + fb :=
      funext (halfSpaceLiftGrad_apply_two g)
    rw [heq]
    exact (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
      (add_le_add hDG2a_bound hDG2b_bound)
  have hDG_bound : eLpNorm (halfSpaceLiftGrad g) 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)) ≤
      c20 * eLpNorm g 2 volume +
        (ck0 + ck1 + ckr) * gagliardoSeminorm 2 (1 / 2) 2 univ volume g := by
    calc eLpNorm (halfSpaceLiftGrad g) 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))
        ≤ eLpNorm (fun x ↦ halfSpaceLiftGrad g x 0) 2
              (volume.restrict (ifUpprHlf3 : Set Euclid3)) +
            eLpNorm (fun x ↦ halfSpaceLiftGrad g x 1) 2
              (volume.restrict (ifUpprHlf3 : Set Euclid3)) +
            eLpNorm (fun x ↦ halfSpaceLiftGrad g x 2) 2
              (volume.restrict (ifUpprHlf3 : Set Euclid3)) :=
          eLpNorm_euclid3_le_sum_coords hDG_aesm
      _ ≤ ck0 * gagliardoSeminorm 2 (1 / 2) 2 univ volume g +
            ck1 * gagliardoSeminorm 2 (1 / 2) 2 univ volume g +
            (c20 * eLpNorm g 2 volume + ckr * gagliardoSeminorm 2 (1 / 2) 2 univ volume g) :=
          add_le_add (add_le_add hDG0_bound hDG1_bound) hDG2_bound
      _ = c20 * eLpNorm g 2 volume +
            (ck0 + ck1 + ckr) * gagliardoSeminorm 2 (1 / 2) 2 univ volume g := by ring
  have hsum_bound : eLpNorm (ifHlfSpceLift g) 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)) +
        eLpNorm (halfSpaceLiftGrad g) 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)) ≤
      ENNReal.ofReal Cenn.toReal *
        (eLpNorm g 2 volume + gagliardoSeminorm 2 (1 / 2) 2 univ volume g) := by
    rw [ENNReal.ofReal_toReal hCenn_fin]
    have h1 : c0 + c20 ≤ Cenn := by
      simp only [Cenn]
      calc c0 + c20 ≤ 1 + c0 + c20 := by rw [add_assoc]; exact le_add_self
        _ ≤ 1 + c0 + c20 + ck0 + ck1 + ckr :=
            le_add_right (le_add_right (le_add_right le_rfl))
    have h2 : ck0 + ck1 + ckr ≤ Cenn := by
      simp only [Cenn]
      calc ck0 + ck1 + ckr ≤ (1 + c0 + c20) + (ck0 + ck1 + ckr) := le_add_self
        _ = 1 + c0 + c20 + ck0 + ck1 + ckr := by ring
    calc eLpNorm (ifHlfSpceLift g) 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)) +
            eLpNorm (halfSpaceLiftGrad g) 2 (volume.restrict (ifUpprHlf3 : Set Euclid3))
        ≤ c0 * eLpNorm g 2 volume +
            (c20 * eLpNorm g 2 volume +
              (ck0 + ck1 + ckr) * gagliardoSeminorm 2 (1 / 2) 2 univ volume g) :=
          add_le_add hG_bound hDG_bound
      _ = (c0 + c20) * eLpNorm g 2 volume +
            (ck0 + ck1 + ckr) * gagliardoSeminorm 2 (1 / 2) 2 univ volume g := by ring
      _ ≤ Cenn * eLpNorm g 2 volume + Cenn * gagliardoSeminorm 2 (1 / 2) 2 univ volume g :=
          add_le_add (mul_le_mul_of_nonneg_right h1 zero_le)
            (mul_le_mul_of_nonneg_right h2 zero_le)
      _ = Cenn * (eLpNorm g 2 volume + gagliardoSeminorm 2 (1 / 2) 2 univ volume g) := by ring
  have hG_mem : MemLp (ifHlfSpceLift g) 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)) :=
    hG_bound.trans_lt (ENNReal.mul_lt_top hc0_fin.lt_top hg.eLpNorm_lt_top)
  have hDG_mem : MemLp (halfSpaceLiftGrad g) 2 (volume.restrict (ifUpprHlf3 : Set Euclid3)) := by
    refine hDG_bound.trans_lt ?_
    refine ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hc20_fin.lt_top hg.eLpNorm_lt_top,
      ENNReal.mul_lt_top ?_ hg_semi.lt_top⟩
    exact (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hck0_fin, hck1_fin⟩, hckr_fin⟩).lt_top
  exact ⟨hG_mem, hDG_mem, hsum_bound, eLpNorm_tangential_shift_halfSpaceLift hg,
    fun φ hφ_cd hφ_cs ↦ integral_halfSpaceLift_trace_ibp hg hG_mem hDG_mem hφ_cd hφ_cs⟩

end MeasureTheory

end
