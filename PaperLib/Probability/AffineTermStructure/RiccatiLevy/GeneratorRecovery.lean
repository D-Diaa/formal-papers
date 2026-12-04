module

public import PaperLib.Probability.AffineTermStructure.RiccatiLevy.BondMartingale
public import PaperLib.Probability.AffineTermStructure.RiccatiLevy.DiffMonotone
public import PaperLib.Probability.AffineTermStructure.RiccatiLevy.DiscountShift
public import PaperLib.Probability.AffineTermStructure.RiccatiLevy.FeynmanKac

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.TimeAverage

/-!
# Lévy–Khintchine Parameter Recovery and Filipović's Bond Market Characterization

This module formalizes:
from the Bernstein immigration representation and complete monotonicity of negative second forward
differences in `DiffMonotone` together with the undiscounted exponential-test martingale problem of
`BondMartingale`, we recover a unique admissible tuple `params : CBIParams` via
Hausdorff–Bernstein–Widder measure extraction and dyadic step-halving uniqueness, establish the
endpoint normalizations `bondGenF R P 0 = 0` and `bondGenR R P 0 = 1` via Fatou's lemma, and prove
Filipović's affine bond market characterization equivalence.

## Main declarations

* `ProbabilityTheory.exists_cbiParams_of_bondGen`,
  `ProbabilityTheory.filipovic_affine_bond_market_iff_cbi_aux`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Elementary Exponential Kernel Bounds and Dyadic Linearity -/

private lemma min_one_sq_le_four_mul_one_sub_exp_sq {y : ℝ} (hy : 0 ≤ y) :
    min 1 (y ^ 2) ≤ 4 * (1 - Real.exp (-y)) ^ 2 := by
  rcases le_total y 1 with hy1 | hy1
  · rw [min_eq_right (by nlinarith : y ^ 2 ≤ 1)]
    have h1 : (1 + y) * Real.exp (-y) ≤ 1 := by
      have hexp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp y) (Real.exp_pos (-y)).le
      have hcan : Real.exp y * Real.exp (-y) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rwa [add_comm y 1, hcan] at hexp
    have h2 : y / 2 ≤ 1 - Real.exp (-y) := by
      nlinarith [sq_nonneg y]
    nlinarith
  · rw [min_eq_left (by nlinarith : 1 ≤ y ^ 2)]
    have hmono : Real.exp (-y) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have he1 : 2 * Real.exp (-1) ≤ 1 := by
      have hexp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1 : ℝ)) (Real.exp_pos (-1)).le
      have hcan : Real.exp 1 * Real.exp (-1) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      norm_num [hcan] at hexp
      exact hexp
    have hhalf : 1 / 2 ≤ 1 - Real.exp (-y) := by linarith
    nlinarith

private lemma one_sub_exp_sq_le_const_mul_min_sq {η y : ℝ} (hη : 0 < η) (hy : 0 ≤ y) :
    (1 - Real.exp (-η * y)) ^ 2 ≤ max 1 (η ^ 2) * min 1 (y ^ 2) := by
  have hnn : 0 ≤ 1 - Real.exp (-η * y) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  rcases le_total y 1 with hy1 | hy1
  · rw [min_eq_right (by nlinarith : y ^ 2 ≤ 1)]
    have hlin : 1 - Real.exp (-η * y) ≤ η * y := by
      linarith [Real.add_one_le_exp (-η * y)]
    have hsq : (1 - Real.exp (-η * y)) ^ 2 ≤ η ^ 2 * y ^ 2 := by
      have hm := mul_le_mul hlin hlin hnn (mul_nonneg hη.le hy)
      linear_combination hm
    exact hsq.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg y))
  · rw [min_eq_left (by nlinarith : 1 ≤ y ^ 2), mul_one]
    have hle1 : 1 - Real.exp (-η * y) ≤ 1 := by linarith [Real.exp_pos (-η * y)]
    have hsq1 : (1 - Real.exp (-η * y)) ^ 2 ≤ 1 := by nlinarith
    exact hsq1.trans (le_max_left _ _)

private lemma dyadic_linear_of_continuousOn_bondNegDiff2_zero {d : ℝ → ℝ}
    (hd_cont : ContinuousOn d (Ici 0)) (hd0 : d 0 = 0)
    (hdiff : ∀ (m : ℕ) ⦃lam : ℝ⦄, 0 ≤ lam → bondNegDiff2 d ((1 / 2 : ℝ) ^ m) lam = 0) :
    ∀ ⦃lam : ℝ⦄, 0 ≤ lam → d lam = d 1 * lam := by
  have hnat_mul : ∀ (m k : ℕ), d ((k : ℝ) * (1 / 2 : ℝ) ^ m) =
      (k : ℝ) * d ((1 / 2 : ℝ) ^ m) := fun m ↦ by
    let η : ℝ := (1 / 2 : ℝ) ^ m
    have hη_nn : 0 ≤ η := by positivity
    have hpair : ∀ k : ℕ, d ((k : ℝ) * η) = (k : ℝ) * d η ∧
        d (((k + 1 : ℕ) : ℝ) * η) = ((k + 1 : ℕ) : ℝ) * d η := by
      intro k
      induction k with
      | zero =>
        simp [hd0]
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        have hz := hdiff m (lam := (k : ℝ) * η) (mul_nonneg (Nat.cast_nonneg k) hη_nn)
        dsimp only [η] at ih hz ⊢
        rw [bondNegDiff2_def] at hz
        have ha2 : (k : ℝ) * (1 / 2 : ℝ) ^ m + 2 * (1 / 2 : ℝ) ^ m =
            ((k + 1 + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m := by
          push_cast
          ring
        have ha1 : (k : ℝ) * (1 / 2 : ℝ) ^ m + (1 / 2 : ℝ) ^ m =
            ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m := by
          push_cast
          ring
        rw [ha2, ha1, ih.1, ih.2] at hz
        push_cast at hz ⊢
        linarith
    exact fun k ↦ (hpair k).1
  have hdyad_unit : ∀ m : ℕ, d ((1 / 2 : ℝ) ^ m) = d 1 * (1 / 2 : ℝ) ^ m := fun m ↦ by
    have h2m := hnat_mul m (2 ^ m)
    have hcan : ((2 ^ m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m = 1 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
      norm_num
    rw [hcan] at h2m
    have hne : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
    calc d ((1 / 2 : ℝ) ^ m)
        = (d 1 / ((2 ^ m : ℕ) : ℝ)) := by
          rw [h2m, mul_div_cancel_left₀ _ hne]
      _ = d 1 * (1 / 2 : ℝ) ^ m := by
          rw [div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat, ← inv_pow, one_div]
  intro lam hlam
  let x_m (m : ℕ) : ℝ := (⌊lam * (2 : ℝ) ^ m⌋₊ : ℝ) * (1 / 2 : ℝ) ^ m
  have hxm_nn : ∀ m, 0 ≤ x_m m := fun m ↦ by
    dsimp only [x_m]
    positivity
  have hxm_lim : Tendsto x_m atTop (𝓝 lam) := by
    have hpow0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlo : Tendsto (fun m : ℕ ↦ lam - (1 / 2 : ℝ) ^ m) atTop (𝓝 (lam - 0)) :=
      tendsto_const_nhds.sub hpow0
    rw [sub_zero] at hlo
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun m ↦ ?_)
      (fun m ↦ ?_)
    · have hgt : lam * (2 : ℝ) ^ m - 1 < (⌊lam * (2 : ℝ) ^ m⌋₊ : ℝ) :=
        Nat.sub_one_lt_floor _
      have hm := mul_le_mul_of_nonneg_right hgt.le (by positivity : 0 ≤ (1 / 2 : ℝ) ^ m)
      have hcan : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by
        rw [← mul_pow]
        norm_num
      dsimp only [x_m]
      linear_combination hm - lam * hcan
    · have hle : (⌊lam * (2 : ℝ) ^ m⌋₊ : ℝ) ≤ lam * (2 : ℝ) ^ m :=
        Nat.floor_le (mul_nonneg hlam (by positivity))
      have hm := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ (1 / 2 : ℝ) ^ m)
      have hcan : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by
        rw [← mul_pow]
        norm_num
      dsimp only [x_m]
      linear_combination hm + lam * hcan
  have hxm_in : Tendsto x_m atTop (𝓝[Ici 0] lam) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxm_lim
      (Eventually.of_forall hxm_nn)
  have hd_lim1 : Tendsto (fun m ↦ d (x_m m)) atTop (𝓝 (d lam)) :=
    (hd_cont lam hlam).tendsto.comp hxm_in
  have hd_lim2 : Tendsto (fun m ↦ d 1 * x_m m) atTop (𝓝 (d 1 * lam)) :=
    hxm_lim.const_mul (d 1)
  refine tendsto_nhds_unique hd_lim1 (hd_lim2.congr fun m ↦ ?_)
  dsimp only [Function.comp_apply, x_m]
  rw [hnat_mul m ⌊lam * (2 : ℝ) ^ m⌋₊, hdyad_unit m]
  ring

/-! ### 2. Branching Triplet Recovery via Dyadic Step-Halving -/

private lemma exists_unnormalized_cbiParams_of_bondGen
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    (hstoch : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun t : ℝ≥0 ↦ (P x) {ω : Ω | ε < |R t ω - x|}) (𝓝[>] 0) (𝓝 0))
    (hfeller_decay : ∀ (t : ℝ≥0) ⦃lam : ℝ⦄, 0 < lam →
      Tendsto (fun x : ℝ ↦ ∫ ω, Real.exp (-lam * R t ω) ∂(P x)) atTop (𝓝 0))
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x)) :
    ∃ params : CBIParams,
      (∀ lam ≥ 0, bondGenF R P lam = bondGenF R P 0 + params.immigrationMechanism lam) ∧
      (∀ lam ≥ 0, bondGenR R P lam = bondGenR R P 0 + params.branchingMechanism lam) := by
  obtain ⟨b_F, immM, hb_F, hsub_imm, hF_eq⟩ :=
    exists_imm_levyKhintchine_of_bondGenF hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
  have hcm_R : ∀ {η : ℝ}, 0 < η →
      TauCeti.IsContinuousCompletelyMonotoneOnIoi (bondNegDiff2 (bondGenR R P) η) :=
    fun hη ↦ isContinuousCompletelyMonotoneOnIoi_bondNegDiff2_bondGenR
      hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart hη
  let σ₁ : Measure ℝ≥0 := TauCeti.bernsteinMeasure (bondNegDiff2 (bondGenR R P) 1)
  let c_rec : ℝ := (σ₁ {0}).toReal / 2
  have hc_rec_nn : 0 ≤ c_rec := div_nonneg ENNReal.toReal_nonneg zero_le_two
  let invSq (z : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (((1 - Real.exp (-(z : ℝ))) ^ 2)⁻¹)
  have hinvSq_m : Measurable invSq := by
    dsimp only [invSq]
    fun_prop
  let μ_nn : Measure ℝ≥0 := (σ₁.restrict {0}ᶜ).withDensity invSq
  let branchM : Measure ℝ := μ_nn.map ((↑) : ℝ≥0 → ℝ)
  have hbr_def : branchM = μ_nn.map ((↑) : ℝ≥0 → ℝ) := rfl
  have hμ_nn_zero : μ_nn {0} = 0 := by
    rw [withDensity_apply _ (measurableSet_singleton 0), Measure.restrict_restrict
      (measurableSet_singleton 0), inter_compl_self, Measure.restrict_empty,
      lintegral_zero_measure]
  have hbr_Iic : branchM (Iic 0) = 0 := by
    rw [hbr_def, Measure.map_apply NNReal.continuous_coe.measurable measurableSet_Iic]
    have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Iic 0 = {0} := by
      ext z
      simp only [mem_preimage, mem_Iic, mem_singleton_iff]
      exact ⟨fun h ↦ NNReal.eq (le_antisymm h z.coe_nonneg), fun h ↦ by simp [h]⟩
    rw [hpre, hμ_nn_zero]
  have hrest_br : branchM.restrict (Ioi 0) = branchM := by
    refine Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr ?_)
    have hcompl : {a : ℝ | a ∉ Ioi 0} = Iic 0 := by
      ext a
      simp
    rw [hcompl]
    exact hbr_Iic
  have hmin_μ_nn : ∫⁻ z : ℝ≥0, ENNReal.ofReal (min 1 ((z : ℝ) ^ 2)) ∂μ_nn < ⊤ := by
    dsimp only [μ_nn]
    rw [lintegral_withDensity_eq_lintegral_mul _ hinvSq_m (by fun_prop)]
    have hle4 : ∀ᵐ z : ℝ≥0 ∂(σ₁.restrict {0}ᶜ),
        (invSq * fun z : ℝ≥0 ↦ ENNReal.ofReal (min 1 ((z : ℝ) ^ 2))) z ≤ 4 := by
      filter_upwards [ae_restrict_mem (measurableSet_singleton (0 : ℝ≥0)).compl] with z hz
      have hz_pos : 0 < (z : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hz)
      have hsub_pos : 0 < (1 - Real.exp (-(z : ℝ))) ^ 2 :=
        sq_pos_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz_pos)))
      dsimp only [Pi.mul_apply, invSq]
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hsub_pos.le)]
      have hbd := min_one_sq_le_four_mul_one_sub_exp_sq z.coe_nonneg
      have hdiv : (((1 - Real.exp (-(z : ℝ))) ^ 2)⁻¹) * min 1 ((z : ℝ) ^ 2) ≤ 4 := by
        rw [inv_mul_eq_div, div_le_iff₀ hsub_pos]
        exact hbd
      exact (ENNReal.ofReal_le_ofReal hdiv).trans_eq (by norm_num)
    refine (lintegral_mono_ae hle4).trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (by norm_num) (measure_lt_top _ _)
  have hsp_br : IsSpectrallyPositiveLevyMeasure branchM := by
    refine isSpectrallyPositiveLevyMeasure_iff_Ioi.mpr ⟨hbr_Iic, ?_⟩
    rw [hrest_br, hbr_def, lintegral_map (by fun_prop) NNReal.continuous_coe.measurable]
    exact hmin_μ_nn
  let P_base : CBIParams := {
    diffCoeff := c_rec
    diffCoeff_nonneg := hc_rec_nn
    linDrift := 0
    immDrift := b_F
    immDrift_nonneg := hb_F
    immMeasure := immM
    branchMeasure := branchM
    isSubordinator_imm := hsub_imm
    isSpectrallyPositive_branch := hsp_br
  }
  let ν_η (η : ℝ) : Measure ℝ≥0 :=
    (ENNReal.ofReal (2 * c_rec * η ^ 2)) • Measure.dirac 0 +
      μ_nn.withDensity (fun z : ℝ≥0 ↦ ENNReal.ofReal ((1 - Real.exp (-η * (z : ℝ))) ^ 2))
  have hrep_base : ∀ {η : ℝ}, 0 < η →
      TauCeti.RepresentsLaplace (ν_η η) (bondNegDiff2 P_base.branchingMechanism η) :=
    fun {η} hη ↦ by
      let w_η (z : ℝ≥0) : ℝ := (1 - Real.exp (-η * (z : ℝ))) ^ 2
      have hw_m : Measurable (fun z : ℝ≥0 ↦ ENNReal.ofReal (w_η z)) := by
        dsimp only [w_η]
        fun_prop
      have hfin_w : IsFiniteMeasure (μ_nn.withDensity (fun z ↦ ENNReal.ofReal (w_η z))) := by
        refine ⟨?_⟩
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        have hle : ∀ z : ℝ≥0, ENNReal.ofReal (w_η z) ≤
            ENNReal.ofReal (max 1 (η ^ 2)) * ENNReal.ofReal (min 1 ((z : ℝ) ^ 2)) := fun z ↦ by
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (one_sub_exp_sq_le_const_mul_min_sq hη z.coe_nonneg)
        refine (lintegral_mono hle).trans_lt ?_
        rw [lintegral_const_mul _ (by fun_prop)]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmin_μ_nn
      have hfin_d :
          IsFiniteMeasure ((ENNReal.ofReal (2 * c_rec * η ^ 2)) • Measure.dirac (0 : ℝ≥0)) :=
        ⟨by
          rw [_root_.smul_apply, smul_eq_mul]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
      refine TauCeti.representsLaplace_iff.mpr ⟨inferInstance, fun lam hlam ↦ ?_⟩
      have hexp_d : Integrable (fun z : ℝ≥0 ↦ Real.exp (-(lam * (z : ℝ))))
          ((ENNReal.ofReal (2 * c_rec * η ^ 2)) • Measure.dirac 0) :=
        Integrable.of_bound
          (Real.continuous_exp.comp
            ((continuous_const.mul NNReal.continuous_coe).neg)).aestronglyMeasurable
          1 (Eventually.of_forall fun z ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam z.coe_nonneg)))
      have hexp_w : Integrable (fun z : ℝ≥0 ↦ Real.exp (-(lam * (z : ℝ))))
          (μ_nn.withDensity (fun z ↦ ENNReal.ofReal (w_η z))) :=
        Integrable.of_bound
          (Real.continuous_exp.comp
            ((continuous_const.mul NNReal.continuous_coe).neg)).aestronglyMeasurable
          1 (Eventually.of_forall fun z ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam z.coe_nonneg)))
      dsimp only [ν_η]
      change bondNegDiff2 P_base.branchingMechanism η lam =
        TauCeti.laplaceTransform
          ((ENNReal.ofReal (2 * c_rec * η ^ 2)) • Measure.dirac 0 +
            μ_nn.withDensity (fun z ↦ ENNReal.ofReal (w_η z))) lam
      rw [TauCeti.laplaceTransform_add_measure _ _ hexp_d hexp_w,
        TauCeti.laplaceTransform_smul_measure, TauCeti.laplaceTransform_dirac,
        NNReal.coe_zero, mul_zero, neg_zero, Real.exp_zero, mul_one,
        ENNReal.toReal_ofReal (by positivity), TauCeti.laplaceTransform_apply,
        integral_withDensity_eq_integral_toReal_smul hw_m
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have hi2 := P_base.integrableOn_branchingKernel (lam := lam + 2 * η) (by positivity)
      have hi1 := P_base.integrableOn_branchingKernel (lam := lam + η) (by positivity)
      have hi0 := P_base.integrableOn_branchingKernel (lam := lam) hlam
      dsimp only [P_base] at hi2 hi1 hi0
      have hisub : IntegrableOn (fun a : ℝ ↦
          1 - Real.exp (-(lam + 2 * η) * a) - (lam + 2 * η) * min 1 a -
            2 * (1 - Real.exp (-(lam + η) * a) - (lam + η) * min 1 a)) (Ioi 0) branchM :=
        hi2.sub (hi1.const_mul 2)
      rw [bondNegDiff2_def, CBIParams.branchingMechanism_def, CBIParams.branchingMechanism_def,
        CBIParams.branchingMechanism_def]
      dsimp only [P_base]
      have hint_comb : -((∫ y in Ioi 0, (1 - Real.exp (-(lam + 2 * η) * y) -
              (lam + 2 * η) * min 1 y) ∂branchM) -
            2 * (∫ y in Ioi 0, (1 - Real.exp (-(lam + η) * y) -
              (lam + η) * min 1 y) ∂branchM) +
            ∫ y in Ioi 0, (1 - Real.exp (-lam * y) - lam * min 1 y) ∂branchM) =
          ∫ z : ℝ≥0, (ENNReal.ofReal (w_η z)).toReal • Real.exp (-(lam * (z : ℝ))) ∂μ_nn := by
        rw [← integral_const_mul 2, ← integral_sub hi2 (hi1.const_mul 2),
          ← integral_add hisub hi0, ← integral_neg, hrest_br, hbr_def,
          integral_map NNReal.continuous_coe.measurable.aemeasurable (by fun_prop)]
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        dsimp only [w_η]
        rw [smul_eq_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
        have he0 : Real.exp (-(lam * (z : ℝ))) = Real.exp (-lam * (z : ℝ)) :=
          congrArg Real.exp (by ring)
        rw [he0]
        have he2 : Real.exp (-(lam + 2 * η) * (z : ℝ)) =
            Real.exp (-2 * η * (z : ℝ)) * Real.exp (-lam * (z : ℝ)) := by
          rw [← Real.exp_add]
          exact congrArg Real.exp (by ring)
        have he1 : Real.exp (-(lam + η) * (z : ℝ)) =
            Real.exp (-η * (z : ℝ)) * Real.exp (-lam * (z : ℝ)) := by
          rw [← Real.exp_add]
          exact congrArg Real.exp (by ring)
        have hsq : Real.exp (-η * (z : ℝ)) ^ 2 = Real.exp (-2 * η * (z : ℝ)) := by
          rw [sq, ← Real.exp_add]
          exact congrArg Real.exp (by ring)
        linear_combination he2 - 2 * he1 - Real.exp (-lam * (z : ℝ)) * hsq
      linear_combination hint_comb
  have hν1_eq : ν_η 1 = σ₁ := by
    have hd_eq : (ENNReal.ofReal (2 * c_rec * 1 ^ 2)) • Measure.dirac (0 : ℝ≥0) =
        σ₁.restrict {0} := by
      have hc0 : ENNReal.ofReal (2 * c_rec * 1 ^ 2) = σ₁ {0} := by
        dsimp only [c_rec]
        have h2 : 2 * ((σ₁ {0}).toReal / 2) * 1 ^ 2 = (σ₁ {0}).toReal := by ring
        rw [h2, ENNReal.ofReal_toReal (measure_ne_top σ₁ {0})]
      rw [hc0]
      ext s hs
      rw [_root_.smul_apply, smul_eq_mul, Measure.dirac_apply' 0 hs,
        Measure.restrict_apply hs]
      by_cases h0 : (0 : ℝ≥0) ∈ s
      · rw [indicator_of_mem h0, Pi.one_apply, mul_one,
          inter_eq_self_of_subset_right (singleton_subset_iff.mpr h0)]
      · rw [indicator_of_notMem h0, mul_zero,
          disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr h0), measure_empty]
    have hw_eq :
        μ_nn.withDensity (fun z : ℝ≥0 ↦ ENNReal.ofReal ((1 - Real.exp (-1 * (z : ℝ))) ^ 2)) =
          σ₁.restrict {0}ᶜ := by
      dsimp only [μ_nn]
      rw [← withDensity_mul _ hinvSq_m (by fun_prop)]
      refine (withDensity_congr_ae ?_).trans withDensity_one
      filter_upwards [ae_restrict_mem (measurableSet_singleton (0 : ℝ≥0)).compl] with z hz
      dsimp only [Pi.mul_apply, Pi.one_apply, invSq]
      rw [neg_one_mul]
      have hz_pos : 0 < (z : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hz)
      have hpos : 0 < (1 - Real.exp (-(z : ℝ))) ^ 2 :=
        sq_pos_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz_pos)))
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne',
        ENNReal.ofReal_one]
    dsimp only [ν_η]
    rw [hd_eq, hw_eq, Measure.restrict_add_restrict_compl (measurableSet_singleton 0)]
  have hdiff_dyad : ∀ (m : ℕ) ⦃lam : ℝ⦄, 0 ≤ lam →
      bondNegDiff2 (bondGenR R P) ((1 / 2 : ℝ) ^ m) lam =
        bondNegDiff2 P_base.branchingMechanism ((1 / 2 : ℝ) ^ m) lam := by
    intro m
    induction m with
    | zero =>
      intro lam hlam
      rw [pow_zero]
      have hr1 := hrep_base zero_lt_one
      rw [hν1_eq] at hr1
      rw [hr1.eq_laplaceTransform hlam,
        TauCeti.laplaceTransform_bernsteinMeasure (hcm_R zero_lt_one) hlam]
    | succ m ih =>
      let η : ℝ := (1 / 2 : ℝ) ^ (m + 1)
      have hη_pos : 0 < η := by positivity
      have h2η : 2 * η = (1 / 2 : ℝ) ^ m := by
        dsimp only [η]
        rw [pow_succ']
        ring
      let w_m (z : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal ((1 + Real.exp (-η * (z : ℝ))) ^ 2)
      let winv_m (z : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (((1 + Real.exp (-η * (z : ℝ))) ^ 2)⁻¹)
      have hwm_m : Measurable w_m := by
        dsimp only [w_m]
        fun_prop
      have hwinv_m : Measurable winv_m := by
        dsimp only [winv_m]
        fun_prop
      have hdouble_rep : ∀ {ρ : Measure ℝ≥0} {g : ℝ → ℝ},
          TauCeti.RepresentsLaplace ρ (bondNegDiff2 g η) →
          TauCeti.RepresentsLaplace (ρ.withDensity w_m) (bondNegDiff2 g (2 * η)) :=
        fun {ρ g} hρ ↦ by
          have _ := hρ.isFiniteMeasure
          have hfin_wd : IsFiniteMeasure (ρ.withDensity w_m) := by
            refine ⟨?_⟩
            rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
            have hle4 : ∀ z : ℝ≥0, w_m z ≤ 4 := fun z ↦ by
              dsimp only [w_m]
              have he1 : Real.exp (-η * (z : ℝ)) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith [z.coe_nonneg])
              have hsq4 : (1 + Real.exp (-η * (z : ℝ))) ^ 2 ≤ 4 := by
                nlinarith [Real.exp_pos (-η * (z : ℝ))]
              exact (ENNReal.ofReal_le_ofReal hsq4).trans_eq (by norm_num)
            refine (lintegral_mono hle4).trans_lt ?_
            rw [lintegral_const]
            exact ENNReal.mul_lt_top (by norm_num) (measure_lt_top _ _)
          refine TauCeti.representsLaplace_iff.mpr ⟨hfin_wd, fun lam hlam ↦ ?_⟩
          have hexp_v : ∀ v ≥ 0, Integrable (fun z : ℝ≥0 ↦ Real.exp (-(v * (z : ℝ)))) ρ :=
            fun v hv ↦ Integrable.of_bound
              (Real.continuous_exp.comp
                ((continuous_const.mul NNReal.continuous_coe).neg)).aestronglyMeasurable
              1 (Eventually.of_forall fun z ↦ by
                rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hv z.coe_nonneg)))
          have hi_add : Integrable (fun a : ℝ≥0 ↦
              Real.exp (-((lam + 2 * η) * (a : ℝ))) +
                2 * Real.exp (-((lam + η) * (a : ℝ)))) ρ :=
            (hexp_v (lam + 2 * η) (by positivity)).add
              ((hexp_v (lam + η) (by positivity)).const_mul 2)
          rw [bondNegDiff2_two_mul, hρ.eq_laplaceTransform (add_nonneg hlam (by positivity)),
            hρ.eq_laplaceTransform (add_nonneg hlam hη_pos.le), hρ.eq_laplaceTransform hlam,
            TauCeti.laplaceTransform_apply, TauCeti.laplaceTransform_apply,
            TauCeti.laplaceTransform_apply, TauCeti.laplaceTransform_apply,
            integral_withDensity_eq_integral_toReal_smul hwm_m
              (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
            ← integral_const_mul 2,
            ← integral_add (hexp_v (lam + 2 * η) (by positivity))
              ((hexp_v (lam + η) (by positivity)).const_mul 2),
            ← integral_add hi_add (hexp_v lam hlam)]
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          dsimp only [w_m]
          rw [smul_eq_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
          have he2 : Real.exp (-((lam + 2 * η) * (z : ℝ))) =
              Real.exp (-2 * η * (z : ℝ)) * Real.exp (-(lam * (z : ℝ))) := by
            rw [← Real.exp_add]
            exact congrArg Real.exp (by ring)
          have he1 : Real.exp (-((lam + η) * (z : ℝ))) =
              Real.exp (-η * (z : ℝ)) * Real.exp (-(lam * (z : ℝ))) := by
            rw [← Real.exp_add]
            exact congrArg Real.exp (by ring)
          have hsq : Real.exp (-η * (z : ℝ)) ^ 2 = Real.exp (-2 * η * (z : ℝ)) := by
            rw [sq, ← Real.exp_add]
            exact congrArg Real.exp (by ring)
          linear_combination he2 + 2 * he1 - Real.exp (-(lam * (z : ℝ))) * hsq
      let ρ₁ : Measure ℝ≥0 := TauCeti.bernsteinMeasure (bondNegDiff2 (bondGenR R P) η)
      have hρ₁ : TauCeti.RepresentsLaplace ρ₁ (bondNegDiff2 (bondGenR R P) η) :=
        TauCeti.representsLaplace_bernsteinMeasure (hcm_R hη_pos)
      have hρ₂ : TauCeti.RepresentsLaplace (ν_η η) (bondNegDiff2 P_base.branchingMechanism η) :=
        hrep_base hη_pos
      have hwd₁ := hdouble_rep hρ₁
      have hwd₂ : TauCeti.RepresentsLaplace ((ν_η η).withDensity w_m)
          (bondNegDiff2 (bondGenR R P) (2 * η)) :=
        (hdouble_rep hρ₂).congr fun lam hlam ↦ by
          rw [h2η]
          exact ih hlam
      have hwd_eq : ρ₁.withDensity w_m = (ν_η η).withDensity w_m := hwd₁.unique hwd₂
      have hcancel : ∀ ρ : Measure ℝ≥0, (ρ.withDensity w_m).withDensity winv_m = ρ := fun ρ ↦ by
        rw [← withDensity_mul _ hwm_m hwinv_m]
        refine (withDensity_congr_ae (Eventually.of_forall fun z ↦ ?_)).trans withDensity_one
        dsimp only [Pi.mul_apply, Pi.one_apply, w_m, winv_m]
        have hpos : 0 < (1 + Real.exp (-η * (z : ℝ))) ^ 2 := by positivity
        rw [← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one]
      have hρ_eq : ρ₁ = ν_η η :=
        (hcancel ρ₁).symm.trans (congrArg (fun m ↦ m.withDensity winv_m) hwd_eq |>.trans
          (hcancel (ν_η η)))
      intro lam hlam
      rw [hρ₁.eq_laplaceTransform hlam, hρ₂.eq_laplaceTransform hlam, hρ_eq]
  let d_fn (lam : ℝ) : ℝ := bondGenR R P lam - bondGenR R P 0 - P_base.branchingMechanism lam
  have hd_cont : ContinuousOn d_fn (Ici 0) :=
    ((continuousOn_bondGenR hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart).sub
      continuousOn_const).sub P_base.continuousOn_branchingMechanism
  have hd0 : d_fn 0 = 0 := by
    dsimp only [d_fn]
    rw [sub_self, zero_sub, P_base.branchingMechanism_zero, neg_zero]
  have hd_diff : ∀ (m : ℕ) ⦃lam : ℝ⦄, 0 ≤ lam → bondNegDiff2 d_fn ((1 / 2 : ℝ) ^ m) lam = 0 :=
    fun m lam hlam ↦ by
      have hm := hdiff_dyad m hlam
      rw [bondNegDiff2_def, bondNegDiff2_def] at hm
      rw [bondNegDiff2_def]
      dsimp only [d_fn] at hm ⊢
      linarith
  have hd_lin := dyadic_linear_of_continuousOn_bondNegDiff2_zero hd_cont hd0 hd_diff
  let params₀ : CBIParams := {
    diffCoeff := c_rec
    diffCoeff_nonneg := hc_rec_nn
    linDrift := d_fn 1
    immDrift := b_F
    immDrift_nonneg := hb_F
    immMeasure := immM
    branchMeasure := branchM
    isSubordinator_imm := hsub_imm
    isSpectrallyPositive_branch := hsp_br
  }
  refine ⟨params₀, ?_, ?_⟩
  · intro lam hlam
    rw [hF_eq lam hlam, CBIParams.immigrationMechanism_def]
  · intro lam hlam
    have hlin := hd_lin hlam
    have hrel : params₀.branchingMechanism lam = d_fn 1 * lam + P_base.branchingMechanism lam := by
      rw [CBIParams.branchingMechanism_def, CBIParams.branchingMechanism_def]
      dsimp only [params₀, P_base]
      ring
    dsimp only [d_fn] at hlin
    linarith

/-! ### 3. Endpoint Normalization `(A'(0) = 0, B'(0) = 1)` and Filipović's Theorem -/

/-- Recovery of the exact admissible tuple `params : CBIParams` matching `bondGenF R P` and
`bondGenR R P - 1` on `[0, ∞)` (including `bondGenF R P 0 = 0` and `bondGenR R P 0 = 1`). -/
theorem exists_cbiParams_of_bondGen
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    (hstoch : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun t : ℝ≥0 ↦ (P x) {ω : Ω | ε < |R t ω - x|}) (𝓝[>] 0) (𝓝 0))
    (hfeller_decay : ∀ (t : ℝ≥0) ⦃lam : ℝ⦄, 0 < lam →
      Tendsto (fun x : ℝ ↦ ∫ ω, Real.exp (-lam * R t ω) ∂(P x)) atTop (𝓝 0))
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x)) :
    ∃ params : CBIParams,
      (∀ lam ≥ 0, bondGenF R P lam = params.immigrationMechanism lam) ∧
      (∀ lam ≥ 0, bondGenR R P lam - 1 = params.branchingMechanism lam) := by
  obtain ⟨params₀, hF_eq, hR_eq⟩ :=
    exists_unnormalized_cbiParams_of_bondGen hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
  obtain ⟨_, _, hA'_nn, hB'_ge1, _⟩ :=
    bond_nonneg_and_local_cover hM hA_c1 hB_c1 hA0 hB0 hmart
  let a₀ : ℝ := bondGenF R P 0
  let b₀ : ℝ := bondGenR R P 0 - 1
  have ha₀_nn : 0 ≤ a₀ := by
    have h0 := bondGenF_eq_derivWithin_A_on_B hM hA_c1 hB_c1 hA0 hB0 hmart le_rfl
    rw [hB0] at h0
    dsimp only [a₀]
    linarith
  have hb₀_nn : 0 ≤ b₀ := by
    have h0 := bondGenR_eq_derivWithin_B_on_B hM hA_c1 hB_c1 hA0 hB0 hmart le_rfl
    rw [hB0] at h0
    dsimp only [b₀]
    linarith
  obtain ⟨K, hK_nn, hK_ge⟩ := params₀.branchingMechanism_ge_neg_linear_on_Icc (u := 1) zero_le_one
  let lam_n (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hlam_pos : ∀ n, 0 < lam_n n := fun n ↦ one_div_pos.mpr (Nat.cast_add_one_pos n)
  have hlam_le1 : ∀ n, lam_n n ≤ 1 := fun n ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hlam_in : Tendsto lam_n atTop (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun n ↦ (hlam_pos n).le)
  let q_fn (n : ℕ) (y : ℝ) : ℝ :=
    K + (bondGenF R P (lam_n n) + max 0 y * (bondGenR R P (lam_n n) - 1)) *
      expNegTest (lam_n n) (max 0 y)
  have hq_cont : ∀ n, Continuous (q_fn n) := fun n ↦ by
    dsimp only [q_fn, expNegTest_def]
    fun_prop
  have hq_nn : ∀ n y, 0 ≤ q_fn n y := fun n y ↦ by
    let z : ℝ := max 0 y
    have hz_nn : 0 ≤ z := le_max_left 0 y
    have hF_nn : 0 ≤ bondGenF R P (lam_n n) := by
      rw [hF_eq (lam_n n) (hlam_pos n).le]
      exact add_nonneg ha₀_nn (params₀.immigrationMechanism_nonneg (hlam_pos n).le)
    have hR_lb : -K * lam_n n ≤ bondGenR R P (lam_n n) - 1 := by
      have hr := hR_eq (lam_n n) (hlam_pos n).le
      have hk := hK_ge (lam_n n) ⟨(hlam_pos n).le, hlam_le1 n⟩
      linarith [hb₀_nn]
    have hmul_lb : -K * (lam_n n * z) * Real.exp (-(lam_n n * z)) ≤
        (bondGenF R P (lam_n n) + z * (bondGenR R P (lam_n n) - 1)) *
          expNegTest (lam_n n) z := by
      rw [expNegTest_apply, ← neg_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hz_mul := mul_le_mul_of_nonneg_left hR_lb hz_nn
      linarith
    have hr_exp : (lam_n n * z) * Real.exp (-1 * (lam_n n * z)) ≤ 1 / 1 :=
      mul_exp_neg_le_inv_pos zero_lt_one (mul_nonneg (hlam_pos n).le hz_nn)
    rw [neg_one_mul, div_one] at hr_exp
    dsimp only [q_fn, z]
    nlinarith [mul_le_mul_of_nonneg_left hr_exp hK_nn]
  have hq_lim : ∀ y ≥ 0, Tendsto (fun n ↦ q_fn n y) atTop (𝓝 (K + a₀ + y * b₀)) :=
    fun y hy ↦ by
      have hF_l : Tendsto (fun n ↦ bondGenF R P (lam_n n)) atTop (𝓝 a₀) := by
        have h1 := (params₀.continuousOn_immigrationMechanism 0 self_mem_Ici).tendsto.comp hlam_in
        rw [params₀.immigrationMechanism_zero] at h1
        have h2 := h1.const_add a₀
        rw [add_zero] at h2
        exact h2.congr fun n ↦ (hF_eq (lam_n n) (hlam_pos n).le).symm
      have hR_l : Tendsto (fun n ↦ bondGenR R P (lam_n n) - 1) atTop (𝓝 b₀) := by
        have h1 := (params₀.continuousOn_branchingMechanism 0 self_mem_Ici).tendsto.comp hlam_in
        rw [params₀.branchingMechanism_zero] at h1
        have h2 := h1.const_add b₀
        rw [add_zero] at h2
        refine h2.congr fun n ↦ ?_
        have hr := hR_eq (lam_n n) (hlam_pos n).le
        dsimp only [Function.comp_apply, b₀]
        linarith
      have he_l : Tendsto (fun n ↦ expNegTest (lam_n n) y) atTop (𝓝 1) := by
        have ht := Real.continuous_exp.continuousAt.tendsto.comp
          (tendsto_one_div_add_atTop_nhds_zero_nat.neg.mul_const y)
        simp only [neg_zero, zero_mul, Real.exp_zero] at ht
        exact ht.congr fun _ ↦ rfl
      have hall := ((hF_l.add (hR_l.const_mul y)).mul he_l).const_add K
      have hval : K + (a₀ + y * b₀) * 1 = K + a₀ + y * b₀ := by ring
      rw [hval] at hall
      refine hall.congr fun n ↦ ?_
      dsimp only [q_fn]
      rw [max_eq_right hy]
  have hfatou_bound : ∀ {x : ℝ} (hx : 0 ≤ x),
      ∫⁻ ω, (∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (K + a₀ + R u.toNNReal ω * b₀)) ∂(P x) ≤
        ENNReal.ofReal K := fun {x} hx ↦ by
    let _ := hM.isProbabilityMeasure hx
    let Q_ω (n : ℕ) (ω : Ω) : ℝ := ∫ u in (0 : ℝ)..1, q_fn n (R u.toNNReal ω)
    have hQ_nn : ∀ n ω, 0 ≤ Q_ω n ω := fun n ω ↦
      intervalIntegral.integral_nonneg (μ := volume) zero_le_one fun u _ ↦ hq_nn n _
    have hQ_sm : ∀ n, StronglyMeasurable (Q_ω n) := fun n ↦ by
      have hadp_q : StronglyAdapted ℱ (fun u ω ↦ q_fn n (R u ω)) :=
        fun u ↦ (hq_cont n).comp_stronglyMeasurable (hM.stronglyAdapted u)
      have hrc_q : ∀ ω, IsRightContinuous (fun u : ℝ≥0 ↦ q_fn n (R u ω)) := fun ω u ↦
        (hq_cont n).continuousAt.comp_continuousWithinAt ((hM.isCadlag ω).isRightContinuous u)
      have hadp_I := (MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous
        hadp_q hrc_q).stronglyAdapted_timeIntegral 1
      simpa only [NNReal.coe_one] using hadp_I.mono (ℱ.le 1)
    have hQ_int_eq : ∀ n, Integrable (Q_ω n) (P x) ∧
        ∫ ω, Q_ω n ω ∂(P x) = K + (∫ ω, expNegTest (lam_n n) (R 0 ω) ∂(P x) -
          ∫ ω, expNegTest (lam_n n) (R 1 ω) ∂(P x)) := fun n ↦ by
      let C_n : ℝ := K + |bondGenF R P (lam_n n)| + |bondGenR R P (lam_n n) - 1| / lam_n n
      have hqn_bd : ∀ y, |q_fn n y| ≤ C_n := fun y ↦ by
        rw [abs_of_nonneg (hq_nn n y)]
        dsimp only [q_fn, C_n]
        let z : ℝ := max 0 y
        have hz_nn : 0 ≤ z := le_max_left 0 y
        have he_pos : 0 < expNegTest (lam_n n) z := Real.exp_pos _
        have he_le1 : expNegTest (lam_n n) z ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hlam_pos n])
        have hze : z * expNegTest (lam_n n) z ≤ 1 / lam_n n :=
          mul_exp_neg_le_inv_pos (hlam_pos n) hz_nn
        have ht1 : bondGenF R P (lam_n n) * expNegTest (lam_n n) z ≤ |bondGenF R P (lam_n n)| :=
          (mul_le_mul_of_nonneg_right (le_abs_self _) he_pos.le).trans
            ((mul_le_mul_of_nonneg_left he_le1 (abs_nonneg _)).trans_eq (mul_one _))
        have ht2 : z * (bondGenR R P (lam_n n) - 1) * expNegTest (lam_n n) z ≤
            |bondGenR R P (lam_n n) - 1| / lam_n n := by
          have hm1 : z * (bondGenR R P (lam_n n) - 1) * expNegTest (lam_n n) z ≤
              |bondGenR R P (lam_n n) - 1| * (z * expNegTest (lam_n n) z) := by
            have hle := mul_le_mul_of_nonneg_left
              (le_abs_self (bondGenR R P (lam_n n) - 1)) (mul_nonneg hz_nn he_pos.le)
            linarith
          exact hm1.trans ((mul_le_mul_of_nonneg_left hze (abs_nonneg _)).trans_eq (by ring))
        change K + (bondGenF R P (lam_n n) + z * (bondGenR R P (lam_n n) - 1)) *
            expNegTest (lam_n n) z ≤ _
        linarith
      have hQ_int : Integrable (Q_ω n) (P x) :=
        Integrable.of_bound (hQ_sm n).aestronglyMeasurable C_n
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (hQ_nn n ω)]
            let yPath : SkorokhodSpace ℝ := ⟨fun u ↦ q_fn n (R u ω),
              ⟨fun u ↦ (hq_cont n).continuousAt.comp_continuousWithinAt
                ((hM.isCadlag ω).isRightContinuous u),
                fun u ↦ by
                  obtain ⟨l, hl⟩ := (hM.isCadlag ω).tendsto_nhdsLT u
                  exact ⟨_, (hq_cont n).continuousAt.tendsto.comp hl⟩⟩⟩
            refine (intervalIntegral.integral_mono_on zero_le_one (yPath.intervalIntegrable 0 1)
              (intervalIntegrable_const (c := C_n))
              fun u _ ↦ (le_abs_self _).trans (hqn_bd _)).trans_eq ?_
            rw [intervalIntegral.integral_const, sub_zero, one_smul])
      have hmart_n := martingale_expNegTest_bondGen hM hstoch hfeller_decay
        hA_c1 hB_c1 hA0 hB0 hmart hx (hlam_pos n)
      have hset := hmart_n.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ 1) MeasurableSet.univ
      simp only [Measure.restrict_univ, NNReal.coe_zero, intervalIntegral.integral_same,
        sub_self, add_zero, integral_zero, NNReal.coe_one] at hset
      have he_int : ∀ r : ℝ≥0, Integrable (fun ω ↦ expNegTest (lam_n n) (R r ω)) (P x) :=
        fun r ↦ Integrable.of_bound
          ((contDiff_expNegTest (lam_n n) (n := 1)).continuous.comp_stronglyMeasurable
            ((hM.stronglyAdapted r).mono (ℱ.le r))).aestronglyMeasurable
          1 ((hM.ae_nonneg hx).mono fun ω hω ↦ by
            rw [expNegTest_apply, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_one_iff.mpr (by nlinarith [hlam_pos n, hω r]))
      have hd_ae : (fun ω ↦ expNegTest (lam_n n) (R 1 ω) - expNegTest (lam_n n) (R 0 ω) +
          ∫ u in (0 : ℝ)..1,
            (bondGenF R P (lam_n n) + R u.toNNReal ω * (bondGenR R P (lam_n n) - 1)) *
              expNegTest (lam_n n) (R u.toNNReal ω)) =ᵐ[P x]
          fun ω ↦ (expNegTest (lam_n n) (R 1 ω) - expNegTest (lam_n n) (R 0 ω)) +
            (Q_ω n ω - K) :=
        (hM.ae_nonneg hx).mono fun ω hω ↦ by
          dsimp only [Q_ω, q_fn]
          have hci : (∫ u in (0 : ℝ)..1,
              (K + (bondGenF R P (lam_n n) +
                max 0 (R u.toNNReal ω) * (bondGenR R P (lam_n n) - 1)) *
                  expNegTest (lam_n n) (max 0 (R u.toNNReal ω)))) =
              K + ∫ u in (0 : ℝ)..1,
                (bondGenF R P (lam_n n) + R u.toNNReal ω * (bondGenR R P (lam_n n) - 1)) *
                  expNegTest (lam_n n) (R u.toNNReal ω) := by
            let d_n (y : ℝ) : ℝ :=
              (bondGenF R P (lam_n n) + y * (bondGenR R P (lam_n n) - 1)) * expNegTest (lam_n n) y
            have hd_c : Continuous d_n := by
              dsimp only [d_n, expNegTest_def]
              fun_prop
            let zPath : SkorokhodSpace ℝ := ⟨fun u ↦ d_n (R u ω),
              ⟨fun u ↦ hd_c.continuousAt.comp_continuousWithinAt
                ((hM.isCadlag ω).isRightContinuous u),
                fun u ↦ by
                  obtain ⟨l, hl⟩ := (hM.isCadlag ω).tendsto_nhdsLT u
                  exact ⟨_, hd_c.continuousAt.tendsto.comp hl⟩⟩⟩
            have hz_int : IntervalIntegrable (fun u : ℝ ↦ d_n (R u.toNNReal ω)) volume 0 1 :=
              zPath.intervalIntegrable 0 1
            have hc1 : (∫ u in (0 : ℝ)..1,
                (K + (bondGenF R P (lam_n n) +
                  max 0 (R u.toNNReal ω) * (bondGenR R P (lam_n n) - 1)) *
                    expNegTest (lam_n n) (max 0 (R u.toNNReal ω)))) =
                ∫ u in (0 : ℝ)..1, (K + d_n (R u.toNNReal ω)) :=
              intervalIntegral.integral_congr fun u _ ↦ by
                dsimp only [d_n]
                rw [max_eq_right (hω u.toNNReal)]
            rw [hc1, intervalIntegral.integral_add (intervalIntegrable_const (c := K))
              hz_int, intervalIntegral.integral_const, sub_zero, one_smul]
          linarith
      have he_sub_int :
          Integrable (fun a ↦ expNegTest (lam_n n) (R 1 a) - expNegTest (lam_n n) (R 0 a))
            (P x) := (he_int 1).sub (he_int 0)
      have hQ_sub_int : Integrable (fun a ↦ Q_ω n a - K) (P x) :=
        hQ_int.sub (integrable_const K)
      rw [integral_congr_ae hd_ae] at hset
      rw [integral_add he_sub_int hQ_sub_int,
        integral_sub (he_int 1) (he_int 0), integral_sub hQ_int (integrable_const K),
        integral_const, probReal_univ, one_smul] at hset
      exact ⟨hQ_int, by linarith⟩
    have he_tend1 : ∀ r : ℝ≥0,
        Tendsto (fun n ↦ ∫ ω, expNegTest (lam_n n) (R r ω) ∂(P x)) atTop (𝓝 1) := fun r ↦ by
      have hm_r : Measurable (R r) := ((hM.stronglyAdapted r).mono (ℱ.le r)).measurable
      have hdct := tendsto_integral_of_dominated_convergence
        (F := fun (n : ℕ) (ω : Ω) ↦ expNegTest (lam_n n) (R r ω))
        (f := fun _ ↦ (1 : ℝ)) (bound := fun _ ↦ (1 : ℝ))
        (fun n ↦ ((contDiff_expNegTest (lam_n n) (n := 1)).continuous.measurable.comp
          hm_r).aestronglyMeasurable)
        (integrable_const 1)
        (fun n ↦ (hM.ae_nonneg hx).mono fun ω hω ↦ by
          rw [expNegTest_apply, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_one_iff.mpr (by nlinarith [hlam_pos n, hω r]))
        (Eventually.of_forall fun ω ↦ by
          have ht := Real.continuous_exp.continuousAt.tendsto.comp
            (tendsto_one_div_add_atTop_nhds_zero_nat.neg.mul_const (R r ω))
          simp only [neg_zero, zero_mul, Real.exp_zero] at ht
          exact ht.congr fun _ ↦ rfl)
      rwa [integral_const, probReal_univ, one_smul] at hdct
    have hI_lim : Tendsto (fun n ↦ ENNReal.ofReal (∫ ω, Q_ω n ω ∂(P x))) atTop
        (𝓝 (ENNReal.ofReal K)) := by
      have hreal : Tendsto (fun n ↦ ∫ ω, Q_ω n ω ∂(P x)) atTop (𝓝 K) := by
        have h1 := ((he_tend1 0).sub (he_tend1 1)).const_add K
        rw [sub_self, add_zero] at h1
        exact h1.congr fun n ↦ ((hQ_int_eq n).2).symm
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    have hQ_lint : ∀ n ω, ENNReal.ofReal (Q_ω n ω) =
        ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (q_fn n (R u.toNNReal ω)) := fun n ω ↦ by
      let yPath : SkorokhodSpace ℝ := ⟨fun u ↦ q_fn n (R u ω),
        ⟨fun u ↦ (hq_cont n).continuousAt.comp_continuousWithinAt
          ((hM.isCadlag ω).isRightContinuous u),
          fun u ↦ by
            obtain ⟨l, hl⟩ := (hM.isCadlag ω).tendsto_nhdsLT u
            exact ⟨_, (hq_cont n).continuousAt.tendsto.comp hl⟩⟩⟩
      have hint_u : IntegrableOn (fun u : ℝ ↦ q_fn n (R u.toNNReal ω)) (Ioc 0 1) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          (yPath.intervalIntegrable 0 1)
      dsimp only [Q_ω]
      rw [intervalIntegral.integral_of_le zero_le_one,
        ofReal_integral_eq_lintegral_ofReal hint_u (Eventually.of_forall fun u ↦ hq_nn n _)]
    have houter_lint : ∀ n, ENNReal.ofReal (∫ ω, Q_ω n ω ∂(P x)) =
        ∫⁻ ω, (∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (q_fn n (R u.toNNReal ω))) ∂(P x) :=
      fun n ↦ by
        rw [ofReal_integral_eq_lintegral_ofReal (hQ_int_eq n).1
          (Eventually.of_forall (hQ_nn n))]
        exact lintegral_congr (hQ_lint n)
    have hinner_fatou : ∀ᵐ ω ∂(P x),
        (∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (K + a₀ + R u.toNNReal ω * b₀)) ≤
          liminf (fun n ↦ ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (q_fn n (R u.toNNReal ω)))
            atTop :=
      (hM.ae_nonneg hx).mono fun ω hω ↦ by
        have hlim_u : ∀ u : ℝ,
            liminf (fun n ↦ ENNReal.ofReal (q_fn n (R u.toNNReal ω))) atTop =
              ENNReal.ofReal (K + a₀ + R u.toNNReal ω * b₀) := fun u ↦
          (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            (hq_lim (R u.toNNReal ω) (hω u.toNNReal))).liminf_eq
        rw [lintegral_congr fun u ↦ (hlim_u u).symm]
        exact lintegral_liminf_le fun n ↦ ENNReal.measurable_ofReal.comp
          ((hq_cont n).measurable.comp
            ((stronglyMeasurable_of_isRightContinuous
              (hM.isCadlag ω).isRightContinuous).measurable.comp
                continuous_real_toNNReal.measurable))
    calc ∫⁻ ω, (∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (K + a₀ + R u.toNNReal ω * b₀)) ∂(P x)
        ≤ ∫⁻ ω, liminf (fun n ↦
            ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (q_fn n (R u.toNNReal ω))) atTop ∂(P x) :=
          lintegral_mono_ae hinner_fatou
      _ ≤ liminf (fun n ↦ ∫⁻ ω,
            (∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (q_fn n (R u.toNNReal ω))) ∂(P x)) atTop :=
          lintegral_liminf_le fun n ↦ by
            have hm := ENNReal.measurable_ofReal.comp (hQ_sm n).measurable
            have hfn_eq : (fun ω ↦ ∫⁻ u in Ioc (0 : ℝ) 1,
                ENNReal.ofReal (q_fn n (R u.toNNReal ω))) = ENNReal.ofReal ∘ Q_ω n :=
              funext fun ω ↦ (hQ_lint n ω).symm
            rwa [hfn_eq]
      _ = ENNReal.ofReal K := by
          simp_rw [← houter_lint]
          exact hI_lim.liminf_eq
  have ha₀_zero : a₀ = 0 := by
    let _ := hM.isProbabilityMeasure (le_rfl : (0 : ℝ) ≤ 0)
    have hfb := hfatou_bound (x := 0) le_rfl
    have hle_const : ENNReal.ofReal (K + a₀) ≤
        ∫⁻ ω, (∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (K + a₀ + R u.toNNReal ω * b₀)) ∂(P 0) := by
      have hae : ∀ᵐ ω ∂(P 0), ENNReal.ofReal (K + a₀) ≤
          ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (K + a₀ + R u.toNNReal ω * b₀) :=
        (hM.ae_nonneg le_rfl).mono fun ω hω ↦ by
          have hm : (∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal (K + a₀)) ≤
              ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (K + a₀ + R u.toNNReal ω * b₀) :=
            lintegral_mono fun u ↦ ENNReal.ofReal_le_ofReal
              (le_add_of_nonneg_right (mul_nonneg (hω u.toNNReal) hb₀_nn))
          rwa [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one] at hm
      have hm2 := lintegral_mono_ae hae
      rwa [lintegral_const, measure_univ, mul_one] at hm2
    have hKa_le : K + a₀ ≤ K := (ENNReal.ofReal_le_ofReal_iff hK_nn).mp (hle_const.trans hfb)
    linarith
  have hb₀_zero : b₀ = 0 := by
    by_contra hb_ne
    have hb_pos : 0 < b₀ := lt_of_le_of_ne hb₀_nn (Ne.symm hb_ne)
    let _ := hM.isProbabilityMeasure (zero_le_one : (0 : ℝ) ≤ 1)
    have hfb := hfatou_bound (x := 1) zero_le_one
    rw [ha₀_zero, add_zero] at hfb
    have hsplit_ae : (fun ω ↦ ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (K + R u.toNNReal ω * b₀))
        =ᵐ[P 1] fun ω ↦ ENNReal.ofReal K +
          ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (R u.toNNReal ω * b₀) :=
      (hM.ae_nonneg zero_le_one).mono fun ω hω ↦ by
        have hc : ∀ u : ℝ, ENNReal.ofReal (K + R u.toNNReal ω * b₀) =
            ENNReal.ofReal K + ENNReal.ofReal (R u.toNNReal ω * b₀) := fun u ↦
          ENNReal.ofReal_add hK_nn (mul_nonneg (hω u.toNNReal) hb_pos.le)
        simp_rw [hc]
        rw [lintegral_add_left' aemeasurable_const, setLIntegral_const, Real.volume_Ioc,
          sub_zero, ENNReal.ofReal_one, mul_one]
    rw [lintegral_congr_ae hsplit_ae, lintegral_add_left' aemeasurable_const,
      lintegral_const, measure_univ, mul_one] at hfb
    have hzero_int : ∫⁻ ω,
        (∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (R u.toNNReal ω * b₀)) ∂(P 1) = 0 := by
      have hle0 := ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top
        (hfb.trans_eq (add_zero _).symm)
      exact nonpos_iff_eq_zero.mp hle0
    have hmeas_int : Measurable
        (fun ω : Ω ↦ ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (R u.toNNReal ω * b₀)) := by
      have hprog_R := MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous
        hM.stronglyAdapted (fun ω ↦ (hM.isCadlag ω).isRightContinuous)
      have hm_prod : Measurable (Function.uncurry fun u : ℝ ↦ fun ω : Ω ↦
          ENNReal.ofReal (R (min u.toNNReal 1) ω * b₀)) := by
        have hm1 : StronglyMeasurable[MeasurableSpace.prod inferInstance (ℱ 1)]
            (fun p : ℝ × Ω ↦ R (min p.1.toNNReal 1) p.2) :=
          (hprog_R 1).comp_measurable
            (((measurable_real_toNNReal.comp measurable_fst).min measurable_const).subtype_mk
              (h := fun _ ↦ min_le_right _ _) |>.prodMk measurable_snd)
        exact ENNReal.measurable_ofReal.comp
          ((hm1.mono (MeasurableSpace.prod_mono le_rfl (ℱ.le 1))).measurable.mul measurable_const)
      have hfn_eq : (fun ω : Ω ↦ ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (R u.toNNReal ω * b₀)) =
          fun ω : Ω ↦ ∫⁻ u in Ioc (0 : ℝ) 1,
            Function.uncurry (fun u : ℝ ↦ fun ω : Ω ↦
              ENNReal.ofReal (R (min u.toNNReal 1) ω * b₀)) (u, ω) :=
        funext fun ω ↦ setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
          dsimp only [Function.uncurry]
          have hu1 : u.toNNReal ≤ 1 := by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal u hu.1.le, NNReal.coe_one]
            exact hu.2
          rw [min_eq_left hu1]
      rw [hfn_eq]
      exact hm_prod.lintegral_prod_left'
    have hae_zero : ∀ᵐ ω ∂(P 1),
        (∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (R u.toNNReal ω * b₀)) = 0 :=
      (lintegral_eq_zero_iff hmeas_int).mp hzero_int
    obtain ⟨ω₀, hinit₀, hzero₀⟩ :=
      ((hM.ae_init zero_le_one).and hae_zero).exists
    have hrc₀ := (hM.isCadlag ω₀).isRightContinuous 0
    rw [Metric.continuousWithinAt_iff] at hrc₀
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hrc₀ (1 / 2) (by norm_num)
    let δ : ℝ := min 1 (δ₁ / 2)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (half_pos hδ₁_pos)
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hge_half : ∀ u ∈ Ioc (0 : ℝ) δ, 1 / 2 ≤ R u.toNNReal ω₀ := fun u hu ↦ by
      have hu_pos : (0 : ℝ≥0) < u.toNNReal := Real.toNNReal_pos.mpr hu.1
      have hd := hδ₁ (mem_Ioi.mpr hu_pos) (by
        rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, Real.coe_toNNReal u hu.1.le,
          abs_of_pos hu.1]
        exact hu.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₁_pos)))
      rw [hinit₀, Real.dist_eq, abs_lt] at hd
      linarith [hd.1]
    have hpos_int : 0 < ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (R u.toNNReal ω₀ * b₀) := by
      have h1 : (∫⁻ _ in Ioc (0 : ℝ) δ, ENNReal.ofReal ((1 / 2) * b₀)) ≤
          ∫⁻ u in Ioc (0 : ℝ) δ, ENNReal.ofReal (R u.toNNReal ω₀ * b₀) :=
        setLIntegral_mono (ENNReal.measurable_ofReal.comp
          (((stronglyMeasurable_of_isRightContinuous
            (hM.isCadlag ω₀).isRightContinuous).measurable.comp
              continuous_real_toNNReal.measurable).mul measurable_const))
          fun u hu ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hge_half u hu) hb_pos.le)
      have h2 : (∫⁻ u in Ioc (0 : ℝ) δ, ENNReal.ofReal (R u.toNNReal ω₀ * b₀)) ≤
          ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (R u.toNNReal ω₀ * b₀) :=
        lintegral_mono_set (Ioc_subset_Ioc_right hδ_le1)
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero] at h1
      have hgt0 : 0 < ENNReal.ofReal ((1 / 2) * b₀) * ENNReal.ofReal δ :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          (ENNReal.ofReal_pos.mpr hδ_pos).ne'
      exact hgt0.trans_le (h1.trans h2)
    exact hpos_int.ne' hzero₀
  refine ⟨params₀, fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
  · have hf := hF_eq lam hlam
    dsimp only [a₀] at ha₀_zero
    linarith
  · have hr := hR_eq lam hlam
    dsimp only [b₀] at hb₀_zero
    linarith

/-- Auxiliary version of `filipovic_affine_bond_market_iff_cbi` with expanded regularity
predicates. -/
theorem filipovic_affine_bond_market_iff_cbi_aux
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hmarkov : IsNonnegCadlagMarkovFamily ℱ P R)
    (hstoch : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun t : ℝ≥0 ↦ (P x) {ω : Ω | ε < |R t ω - x|}) (𝓝[>] 0) (𝓝 0))
    (hfeller_decay : ∀ (t : ℝ≥0) ⦃lam : ℝ⦄, 0 < lam →
      Tendsto (fun x : ℝ ↦ ∫ ω, Real.exp (-lam * R t ω) ∂(P x)) atTop (𝓝 0)) :
    (∃ A B : ℝ → ℝ, ContDiffOn ℝ 1 A (Ici 0) ∧ ContDiffOn ℝ 1 B (Ici 0) ∧
      A 0 = 0 ∧ B 0 = 0 ∧
      ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0,
        Martingale (discountedBondProcess R A B T) ℱ (P x)) ↔
      ∃! params : CBIParams, IsConservativeCBIFamily params ℱ P R := by
  refine ⟨?_, ?_⟩
  · rintro ⟨A, B, hA_c1, hB_c1, hA0, hB0, hmart⟩
    obtain ⟨params₀, hF_eq, hR_eq⟩ :=
      exists_cbiParams_of_bondGen hmarkov hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
    have hCBI : IsConservativeCBIFamily params₀ ℱ P R := by
      refine isConservativeCBIFamily_of_expNegTest_martingale hmarkov fun x hx lam hlam ↦ ?_
      have hm := martingale_expNegTest_bondGen hmarkov hstoch hfeller_decay
        hA_c1 hB_c1 hA0 hB0 hmart hx hlam
      have heq_proc : (fun t ω ↦ expNegTest lam (R t ω) - expNegTest lam (R 0 ω) +
          ∫ u in (0 : ℝ)..(t : ℝ),
            (bondGenF R P lam + R u.toNNReal ω * (bondGenR R P lam - 1)) *
              expNegTest lam (R u.toNNReal ω)) =
          dynkinProcess (cbiGenerator params₀) R (expNegTest lam) := by
        ext t ω
        rw [dynkinProcess_apply, sub_eq_add_neg]
        congr 1
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        rw [cbiGenerator_expNegTest, hF_eq lam hlam.le, hR_eq lam hlam.le]
        ring
      rwa [heq_proc] at hm
    exact ⟨params₀, hCBI, fun _ h' ↦ h'.params_unique hCBI⟩
  · rintro ⟨params, hCBI, _⟩
    exact hCBI.exists_martingale_discountedBondProcess.1

end ProbabilityTheory

end
