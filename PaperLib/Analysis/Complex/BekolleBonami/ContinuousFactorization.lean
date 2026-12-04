module

public import PaperLib.Analysis.Complex.BekolleBonami.ContinuousRegularization
public import PaperLib.Analysis.Complex.BekolleBonami.GridAveraging
public import PaperLib.Analysis.Complex.BekolleBonami.RubioDeFrancia

import PaperLib.Analysis.Complex.BekolleBonami.ContinuousReverseHolder
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm

/-!
# Continuous Békollé–Bonami Factorization with Bounded Hyperbolic Oscillation

This module establishes the forward continuous Coifman–Jones–Rubio de Francia factorization with
bounded hyperbolic oscillation preservation, building on
`PaperLib.Analysis.Complex.BekolleBonami.ContinuousRegularization`:

1. **Forward factorization on `ball 0 1` with BHO preservation**: for `1 < p`, every
   `diskArea`-a.e. measurable weight `w ∈ IsBekolleBonamiBp (ball 0 1) p` with
   `HasAEBddHypOscOn (ball 0 1) w` factors `diskArea`-a.e. (and everywhere on `ball 0 1` when
   `w` has pointwise BHO) as `w₁ * w₂ ^ (1 - p)` with `w₁, w₂ ∈ IsBekolleBonamiB1 (ball 0 1)`
   both satisfying `HasBddHypOscOn (ball 0 1)`.
2. **Factorization equivalence and witnesses**:
   `PaperLib.Analysis.Complex.BekolleBonami.isBekolleBonamiBp_factorization_iff`, positive
   constant-`1` witness, and negative non-tautology witness.

## Main declarations

* `PaperLib.Analysis.Complex.BekolleBonami.IsBekolleBonamiBp.exists_b1_factorization`
* `PaperLib.Analysis.Complex.BekolleBonami.IsBekolleBonamiBp.exists_b1_factorization_eq_on_ball`
* `PaperLib.Analysis.Complex.BekolleBonami.isBekolleBonamiBp_factorization_iff`
* `PaperLib.Analysis.Complex.BekolleBonami.isBekolleBonamiBp_factorization_const_one`
* `PaperLib.Analysis.Complex.BekolleBonami.not_exists_b1_factorization_exp_inv_sq`
-/

public section

namespace PaperLib.Analysis.Complex.BekolleBonami

open _root_.Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### Forward factorization on `ball 0 1` with BHO preservation -/

private lemma hasBddHypOscOnWith_mul_rpow {Ω : Set ℂ} {L₁ L₂ : ℝ} (r : ℝ)
    {w₁ w₂ : ℂ → ℝ≥0∞} (hw₁ : HasBddHypOscOnWith Ω L₁ w₁)
    (hw₂ : HasBddHypOscOnWith Ω L₂ w₂) :
    HasBddHypOscOnWith Ω (L₁ + |r| * L₂) (fun z ↦ w₁ z * w₂ z ^ r) := by
  refine hasBddHypOscOnWith_iff.mpr ⟨add_nonneg hw₁.1 (mul_nonneg (abs_nonneg r) hw₂.1),
    fun z hz ↦ ?_, fun z hz ζ hζ ↦ ?_⟩
  · have h1 := hw₁.2.1 z hz; have h2 := hw₂.2.1 z hz
    exact ⟨ENNReal.mul_pos h1.1.ne' (ENNReal.rpow_pos h2.1 h2.2.ne).ne',
      ENNReal.mul_lt_top h1.2 (ENNReal.rpow_ne_top_of_ne_zero h2.1.ne' h2.2.ne).lt_top⟩
  · have hlog : ∀ u ∈ Ω ∩ ball (0 : ℂ) 1, Real.log (w₁ u * w₂ u ^ r).toReal =
        Real.log (w₁ u).toReal + r * Real.log (w₂ u).toReal := fun u hu ↦ by
      have h1p := ENNReal.toReal_pos (hw₁.2.1 u hu).1.ne' (hw₁.2.1 u hu).2.ne
      have h2p := ENNReal.toReal_pos (hw₂.2.1 u hu).1.ne' (hw₂.2.1 u hu).2.ne
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
        Real.log_mul h1p.ne' (Real.rpow_pos_of_pos h2p _).ne', Real.log_rpow h2p]
    rw [hlog z hz, hlog ζ hζ, show Real.log (w₁ z).toReal + r * Real.log (w₂ z).toReal -
        (Real.log (w₁ ζ).toReal + r * Real.log (w₂ ζ).toReal) =
      (Real.log (w₁ z).toReal - Real.log (w₁ ζ).toReal) +
        r * (Real.log (w₂ z).toReal - Real.log (w₂ ζ).toReal) by ring]
    have h1 := hw₁.2.2 z hz ζ hζ; have h2 := hw₂.2.2 z hz ζ hζ
    exact (abs_add_le _ _).trans
      (by rw [abs_mul]; nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg r)])

private lemma isUnionOfDyadicTopHalves_ball (α : ℝ) :
    IsUnionOfDyadicTopHalves α (ball (0 : ℂ) 1) := by
  refine ⟨{p : ℕ × ℕ | p.2 < 2 ^ p.1}, fun _ hp ↦ hp,
    Subset.antisymm (fun z hz ↦ ?_) ?_⟩
  · simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    exact ⟨⟨dyadicGen z, dyadicIdx α z⟩, dyadicIdx_lt_two_pow α z,
      mem_dyadicTopHalf_dyadicGen_dyadicIdx α hz⟩
  · exact iUnion₂_subset fun _ _ ↦ by
      rw [dyadicTopHalf_def]
      exact carlesonTopHalf_subset_carlesonSquare.trans carlesonSquare_subset_ball

private lemma measurable_geomAvgWeight {W : ℝ → ℂ → ℝ≥0∞}
    (hW_meas : Measurable (Function.uncurry W)) : Measurable (geomAvgWeight W) := by
  classical
  let F : ℂ × ℝ → ℝ := fun p ↦ Real.log (W p.2 p.1).toReal
  have hI_meas : Measurable (fun z : ℂ ↦ ∫ α : ℝ in Icc (0 : ℝ) 1, F (z, α)) :=
    (StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Icc (0 : ℝ) 1))
      (Real.measurable_log.comp (ENNReal.measurable_toReal.comp
        (hW_meas.comp measurable_swap))).stronglyMeasurable).measurable
  have hpiece : geomAvgWeight W = (ball (0 : ℂ) 1).piecewise
      (fun z ↦ ENNReal.ofReal (Real.exp (∫ α in Icc (0 : ℝ) 1, F (z, α))))
      (fun _ ↦ 1) := by
    ext z; by_cases hz : z ∈ ball (0 : ℂ) 1 <;>
      simp [Set.piecewise, hz, geomAvgWeight_of_mem_ball, geomAvgWeight_of_notMem_ball, F]
  rw [hpiece]
  exact Measurable.ite isOpen_ball.measurableSet
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hI_meas)) measurable_const

private lemma pointwise_sandwich_of_ae_eq_hasBddHypOscOnWith {L : ℝ} {w w₀ : ℂ → ℝ≥0∞}
    (hw : HasBddHypOscOnWith (ball (0 : ℂ) 1) L w)
    (hw₀ : HasBddHypOscOnWith (ball (0 : ℂ) 1) L w₀) (hae : w₀ =ᵐ[diskArea] w) :
    ∀ z ∈ ball (0 : ℂ) 1,
      ENNReal.ofReal (Real.exp (-4 * L)) * w₀ z ≤ w z ∧
        w z ≤ ENNReal.ofReal (Real.exp (4 * L)) * w₀ z := fun z hz ↦ by
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let r : ℝ := (1 - ‖z‖) / 2; have hr0 : 0 < r := by positivity
  have hsub : ball z r ⊆ ball (0 : ℂ) 1 := fun u hu ↦ by
    rw [mem_ball_zero_iff]
    have h1 : ‖u‖ ≤ ‖z‖ + ‖u - z‖ := by simpa using norm_add_le z (u - z)
    have h2 : ‖u - z‖ < r := by simpa [dist_eq_norm] using mem_ball.mp hu
    dsimp [r] at h2; linarith
  have hpos : 0 < diskArea (ball z r) := by
    rw [diskArea_def, smul_apply, smul_eq_mul, Measure.restrict_apply' isOpen_ball.measurableSet,
      Set.inter_eq_left.mpr hsub]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'
      (isOpen_ball.measure_pos volume ⟨z, mem_ball_self hr0⟩).ne'
  obtain ⟨ζ, hζr, hζeq⟩ : ∃ ζ ∈ ball z r, w₀ ζ = w ζ := by
    by_contra hno
    have hae_false : ∀ᵐ _ ∂diskArea.restrict (ball z r), False := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
        ae_mono Measure.restrict_le_self hae] with ζ hζ hζeq
      exact hno ⟨ζ, hζ, hζeq⟩
    exact hpos.ne'
      (by simpa [Measure.restrict_apply' isOpen_ball.measurableSet] using ae_iff.mp hae_false)
  have hζb : ζ ∈ ball (0 : ℂ) 1 := hsub hζr
  have hdist_r : ‖z - ζ‖ < r := by
    rw [norm_sub_rev]; simpa [dist_eq_norm] using mem_ball.mp hζr
  have hhyp : TauCeti.hyperbolicDist z ζ ≤ 1 := by
    have h1z : r ≤ 1 - ‖z‖ ^ 2 := by dsimp [r]; nlinarith [norm_nonneg z]
    have h1ζ_lo : r ≤ 1 - ‖ζ‖ := by
      have h1 : ‖ζ‖ ≤ ‖z‖ + ‖ζ - z‖ := by simpa using norm_add_le z (ζ - z)
      have h2 : ‖ζ - z‖ < r := by simpa [dist_eq_norm] using mem_ball.mp hζr
      dsimp [r] at h2 ⊢; linarith
    have h1ζ : r ≤ 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
    have hprod : r ^ 2 ≤ (1 - ‖z‖ ^ 2) * (1 - ‖ζ‖ ^ 2) := by
      rw [sq]
      exact mul_le_mul h1z h1ζ hr0.le (by nlinarith [norm_nonneg ζ, mem_ball_zero_iff.mp hζb])
    exact (TauCeti.hyperbolicDist_le_div_sqrt hzn (mem_ball_zero_iff.mp hζb)).trans
      ((div_le_one (Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos hr0) hprod))).mpr
        (hdist_r.le.trans ((Real.sqrt_sq hr0.le).symm.trans_le (Real.sqrt_le_sqrt hprod))))
  have hlog_diff : |Real.log (w z).toReal - Real.log (w₀ z).toReal| ≤ 4 * L := by
    have h1 := hw.2.2 z ⟨hz, hz⟩ ζ ⟨hζb, hζb⟩
    have h2 := hw₀.2.2 ζ ⟨hζb, hζb⟩ z ⟨hz, hz⟩
    rw [TauCeti.hyperbolicDist_comm ζ z] at h2
    calc |Real.log (w z).toReal - Real.log (w₀ z).toReal|
        ≤ |Real.log (w z).toReal - Real.log (w ζ).toReal| +
            |Real.log (w₀ ζ).toReal - Real.log (w₀ z).toReal| := by
          rw [hζeq]; exact abs_sub_le _ _ _
      _ ≤ 4 * L := by nlinarith [hw.1]
  have hwz := hw.2.1 z ⟨hz, hz⟩; have hw₀z := hw₀.2.1 z ⟨hz, hz⟩
  have hwz_pos := ENNReal.toReal_pos hwz.1.ne' hwz.2.ne
  have hw₀z_pos := ENNReal.toReal_pos hw₀z.1.ne' hw₀z.2.ne
  have h_abs := abs_sub_le_iff.mp hlog_diff
  constructor <;>
    · rw [← ENNReal.ofReal_toReal hwz.2.ne, ← ENNReal.ofReal_toReal hw₀z.2.ne,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal (by
        rw [← Real.exp_log hwz_pos, ← Real.exp_log hw₀z_pos, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith))

private lemma isBekolleBonamiB1_and_hasBddHypOscOn_of_sandwich {p c C L₀ : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) {w w₁₀ w₂ : ℂ → ℝ≥0∞}
    (hw₁₀_B1 : IsBekolleBonamiB1 (ball (0 : ℂ) 1) w₁₀)
    (hw₁₀_osc : HasBddHypOscOnWith (ball (0 : ℂ) 1) L₀ w₁₀)
    (hw₂_fin : ∀ z ∈ ball (0 : ℂ) 1, 0 < w₂ z ∧ w₂ z < ∞)
    (hw_fin : ∀ z ∈ ball (0 : ℂ) 1, 0 < w z ∧ w z < ∞)
    (hsand : ∀ z ∈ ball (0 : ℂ) 1,
      ENNReal.ofReal c * w z ≤ w₁₀ z * w₂ z ^ (1 - p) ∧
        w₁₀ z * w₂ z ^ (1 - p) ≤ ENNReal.ofReal C * w z) :
    let w₁ : ℂ → ℝ≥0∞ := by
      classical exact fun z ↦ if z ∈ ball (0 : ℂ) 1 then w z * w₂ z ^ (p - 1) else 1
    IsBekolleBonamiB1 (ball (0 : ℂ) 1) w₁ ∧ HasBddHypOscOn (ball (0 : ℂ) 1) w₁ ∧
      ∀ z ∈ ball (0 : ℂ) 1, w z = w₁ z * w₂ z ^ (1 - p) := by
  classical
  intro w₁; have hC : 0 < C := hc.trans_le hcC
  have hfac : ∀ z ∈ ball (0 : ℂ) 1, w z = w₁ z * w₂ z ^ (1 - p) := fun z hz ↦ by
    have h2 := hw₂_fin z hz
    simp only [w₁, hz, ↓reduceIte, mul_assoc, ← ENNReal.rpow_add _ _ h2.1.ne' h2.2.ne,
      show (p - 1) + (1 - p) = 0 by ring, ENNReal.rpow_zero, mul_one]
  have hw₁_sand : ∀ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal C⁻¹ * w₁₀ z ≤ w₁ z ∧
      w₁ z ≤ ENNReal.ofReal c⁻¹ * w₁₀ z := fun z hz ↦ by
    have h2 := hw₂_fin z hz
    have hid : w₁₀ z = (w₁₀ z * w₂ z ^ (1 - p)) * w₂ z ^ (p - 1) := by
      rw [mul_assoc, ← ENNReal.rpow_add _ _ h2.1.ne' h2.2.ne,
        show (1 - p) + (p - 1) = 0 by ring, ENNReal.rpow_zero, mul_one]
    have hlo' : (ENNReal.ofReal c * w z) * w₂ z ^ (p - 1) ≤ w₁₀ z :=
      hid ▸ mul_le_mul_left (hsand z hz).1 _
    have hhi' : w₁₀ z ≤ (ENNReal.ofReal C * w z) * w₂ z ^ (p - 1) :=
      hid ▸ mul_le_mul_left (hsand z hz).2 _
    simp only [w₁, hz, ↓reduceIte]
    refine ⟨(mul_le_mul_right (hhi'.trans_eq (mul_assoc _ _ _)) _).trans_eq ?_,
      (mul_le_mul_right ((mul_assoc _ _ _).symm.trans_le hlo') _).trans_eq' ?_⟩ <;>
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
        ENNReal.ofReal_one, one_mul]
  have hw₁_fin : ∀ z ∈ ball (0 : ℂ) 1 ∩ ball (0 : ℂ) 1,
      0 < w₁ z ∧ w₁ z < ∞ := fun z hz ↦ by
    have h1 := hw_fin z hz.1; have h2 := hw₂_fin z hz.1; simp only [w₁, hz.1, ↓reduceIte]
    exact ⟨ENNReal.mul_pos h1.1.ne' (ENNReal.rpow_pos h2.1 h2.2.ne).ne',
      ENNReal.mul_lt_top h1.2 (ENNReal.rpow_ne_top_of_ne_zero h2.1.ne' h2.2.ne).lt_top⟩
  have hw₁_B1 : IsBekolleBonamiB1 (ball (0 : ℂ) 1) w₁ := by
    obtain ⟨_, hw₁₀_int, K₁₀, hK₁₀⟩ := isBekolleBonamiB1_iff.mp hw₁₀_B1
    let K₁ : ℝ≥0 := Real.toNNReal (c⁻¹ * C) * K₁₀
    refine ⟨(ae_mem_ball_diskArea_restrict (ball (0 : ℂ) 1)).mono fun z hz ↦
      hw₁_fin z ⟨hz, hz⟩, ?_, K₁, ?_⟩
    · refine ((setLIntegral_mono_ae' isOpen_ball.measurableSet
        (ae_of_all _ fun z hz ↦ (hw₁_sand z hz).2)).trans_eq
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw₁₀_int)
    · filter_upwards [hK₁₀, ae_mem_ball_diskArea_restrict (ball (0 : ℂ) 1)] with z hz hzb
      have hmax_le : bekolleBonamiMaximal (ball (0 : ℂ) 1) w₁ z ≤
          ENNReal.ofReal c⁻¹ * bekolleBonamiMaximal (ball (0 : ℂ) 1) w₁₀ z := by
        rw [bekolleBonamiMaximal_def, bekolleBonamiMaximal_def]; simp_rw [ENNReal.mul_iSup]
        refine iSup₂_le fun a len ↦ iSup₂_le fun hlen0 hlen1 ↦ iSup_le fun hzs ↦
          le_iSup₂_of_le a len <| le_iSup₂_of_le hlen0 hlen1 <| le_iSup_of_le hzs ?_
        refine (mul_le_mul_right (setLIntegral_mono_ae'
          (measurableSet_carlesonSquare.inter isOpen_ball.measurableSet)
          (ae_of_all _ fun u hu ↦ (hw₁_sand u hu.2).2)) _).trans_eq ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]
      have hcoe : (K₁ : ℝ≥0∞) =
          ENNReal.ofReal c⁻¹ * (K₁₀ : ℝ≥0∞) * ENNReal.ofReal C := by
        change ((Real.toNNReal (c⁻¹ * C) * K₁₀ : ℝ≥0) : ℝ≥0∞) = _
        rw [ENNReal.coe_mul, show ((Real.toNNReal (c⁻¹ * C) : ℝ≥0) : ℝ≥0∞) =
            ENNReal.ofReal (c⁻¹ * C) from rfl, ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]; ring
      have h1 : w₁₀ z ≤ ENNReal.ofReal C * w₁ z := by
        have hm := mul_le_mul_right (hw₁_sand z hzb).1 (ENNReal.ofReal C)
        rwa [← mul_assoc, ← ENNReal.ofReal_mul hC.le, mul_inv_cancel₀ hC.ne',
          ENNReal.ofReal_one, one_mul] at hm
      calc bekolleBonamiMaximal (ball (0 : ℂ) 1) w₁ z
          ≤ ENNReal.ofReal c⁻¹ * ((K₁₀ : ℝ≥0∞) * w₁₀ z) :=
            hmax_le.trans (mul_le_mul_right hz _)
        _ ≤ ENNReal.ofReal c⁻¹ * (K₁₀ : ℝ≥0∞) * (ENNReal.ofReal C * w₁ z) := by
            rw [← mul_assoc]; exact mul_le_mul_right h1 _
        _ = (K₁ : ℝ≥0∞) * w₁ z := by rw [hcoe]; ring
  have hw₁_osc : HasBddHypOscOn (ball (0 : ℂ) 1) w₁ := by
    let M : ℝ := max |Real.log c| |Real.log C|
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
    refine ⟨L₀ + 2 * M, add_nonneg hw₁₀_osc.1 (by positivity),
      hw₁_fin, fun z hz ζ hζ ↦ ?_⟩
    have hpt_log : ∀ u ∈ ball (0 : ℂ) 1,
        |Real.log (w₁ u).toReal - Real.log (w₁₀ u).toReal| ≤ M := fun u hu ↦ by
      have hu1 := hw₁_fin u ⟨hu, hu⟩; have hu0 := hw₁₀_osc.2.1 u ⟨hu, hu⟩
      have hpos1 := ENNReal.toReal_pos hu1.1.ne' hu1.2.ne
      have hpos0 := ENNReal.toReal_pos hu0.1.ne' hu0.2.ne
      have h1 := Real.log_le_log (mul_pos (inv_pos.mpr hC) hpos0) (by
        simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hC.le)] using
          ENNReal.toReal_mono hu1.2.ne (hw₁_sand u hu).1)
      have h2 := Real.log_le_log hpos1 (by
        simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le)] using
          ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu0.2).ne
            (hw₁_sand u hu).2)
      rw [Real.log_mul (inv_ne_zero hC.ne') hpos0.ne', Real.log_inv] at h1
      rw [Real.log_mul (inv_ne_zero hc.ne') hpos0.ne', Real.log_inv] at h2
      exact abs_sub_le_iff.mpr
        ⟨by linarith [neg_le_abs (Real.log c), le_max_left |Real.log c| |Real.log C|],
         by linarith [le_abs_self (Real.log C), le_max_right |Real.log c| |Real.log C|]⟩
    have h1 := hpt_log z hz.1; have h2 := hpt_log ζ hζ.1; rw [abs_sub_comm] at h2
    exact ((abs_sub_le _ (Real.log (w₁₀ z).toReal) _).trans (add_le_add h1
      ((abs_sub_le _ (Real.log (w₁₀ ζ).toReal) _).trans
        (add_le_add (hw₁₀_osc.2.2 z hz ζ hζ) h2)))).trans
      (by nlinarith [hM0, TauCeti.hyperbolicDist_nonneg z ζ])
  exact ⟨hw₁_B1, hw₁_osc, hfac⟩

private lemma rf_maximal_sandwich {p q L B : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hq : 1 < q)
    {w : ℂ → ℝ≥0∞} (hw_meas : Measurable w)
    (hw_osc : HasBddHypOscOnWith (ball (0 : ℂ) 1) L w)
    (hwq_Bp : IsBekolleBonamiBp (ball (0 : ℂ) 1) p (fun z ↦ w z ^ q))
    (hB_dyad : ∀ α : ℝ,
      dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p (fun z ↦ w z ^ q) ≤ ENNReal.ofReal B) :
    let δ : ℝ := (3 * q + 1) / (4 * q); let L_w : ℝ := 7 * L
    let L_R : ℝ := (3 * q + 1) / (4 * p) * L_w
    let L₁ : ℝ := L_R + (δ * q / p) * L_w; let L₂ : ℝ := L_R / (p - 1) + (δ * q / p) * L_w
    let B_op : ℝ := rfConstReal p q B
    let R := fun α ↦ rfSeries α (ball (0 : ℂ) 1) p q w
    let f₁ := fun α u ↦ R α u * w u ^ (δ * q / p)
    let f₂ := fun α u ↦ R α u ^ (1 / (p - 1)) * w u ^ (-(δ * q / p))
    (∀ α : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
      (ENNReal.ofReal ((4 : ℝ)⁻¹ * Real.exp (-L₁)) * f₁ α z ≤
          dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (f₁ α) z ∧
        dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (f₁ α) z ≤
          ENNReal.ofReal (2 * B_op) * f₁ α z) ∧
      (ENNReal.ofReal ((4 : ℝ)⁻¹ * Real.exp (-L₂)) * f₂ α z ≤
          dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (f₂ α) z ∧
        dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (f₂ α) z ≤
          ENNReal.ofReal ((2 * B_op) ^ (1 / (p - 1))) * f₂ α z)) ∧
    (∀ α : ℝ, ∀ z ∈ ball (0 : ℂ) 1, 1 ≤ R α z ∧ R α z < ∞) ∧
    (∀ α : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
      ∀ u ∈ dyadicTopHalf α (1 / 2) (dyadicGen z) (dyadicIdx α z),
      R α z ≤ ENNReal.ofReal (Real.exp L_R) * R α u) ∧
    (∀ α : ℝ,
      (∫⁻ z in ball (0 : ℂ) 1, R α z ^ (p / (p - 1)) ∂diskArea) ^ ((p - 1) / p) ≤
        ENNReal.ofReal 2 * diskArea (ball (0 : ℂ) 1) ^ ((p - 1) / p)) := by
  intro δ L_w L_R L₁ L₂ B_op R f₁ f₂
  have hp1 : 0 < p - 1 := sub_pos.mpr hp; have hp0 : 0 < p := zero_lt_one.trans hp
  have hL0 : 0 ≤ L := hw_osc.1; have hq0 : 0 < q := zero_lt_one.trans hq
  have hwq_dyad :
      ∀ α : ℝ, IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) p (fun z ↦ w z ^ q) :=
    fun α ↦ (isDyadicBekolleBonami_of_one_lt_iff hp).mp
      (((isBekolleBonami_of_one_lt_iff hp).mpr hwq_Bp).isDyadicBekolleBonami α)
  have hR : ∀ α : ℝ, (∀ z ∈ ball (0 : ℂ) 1, 1 ≤ R α z ∧ R α z < ∞) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        ∀ u ∈ dyadicTopHalf α (1 / 2) (dyadicGen z) (dyadicIdx α z),
        R α z ≤ ENNReal.ofReal (Real.exp L_R) * R α u) ∧
      (∫⁻ z in ball (0 : ℂ) 1, R α z ^ (p / (p - 1)) ∂diskArea) ^ ((p - 1) / p) ≤
        ENNReal.ofReal 2 * diskArea (ball (0 : ℂ) 1) ^ ((p - 1) / p) ∧
      (∀ z : ℂ,
        rfOp α (ball (0 : ℂ) 1) p q w (R α) z ≤ ENNReal.ofReal (2 * B_op) * R α z) :=
    fun α ↦ rfSeries_props (isUnionOfDyadicTopHalves_ball α)
      (by rw [← carlesonSquare_len_one 0]; exact diskArea_carlesonSquare_pos zero_lt_one le_rfl)
      hp hp2 hq hw_meas (hw_osc.hasDyadicBddHypOscOnWith α) (hwq_dyad α) (hB_dyad α)
  refine ⟨fun α z hz ↦ ?_, fun α ↦ (hR α).1, fun α ↦ (hR α).2.1,
    fun α ↦ (hR α).2.2.1⟩
  have hw_dyad := hw_osc.hasDyadicBddHypOscOnWith α
  have hf₁_ratio : ∀ x ∈ ball (0 : ℂ) 1,
      ∀ u ∈ dyadicTopHalf α (1 / 2) (dyadicGen x) (dyadicIdx α x),
      f₁ α x ≤ ENNReal.ofReal (Real.exp L₁) * f₁ α u := fun x hx u hu ↦ by
    have hu_b := (isUnionOfDyadicTopHalves_ball α).dyadicTopHalf_subset_of_mem hx hu
    have hgu := eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf (dyadicIdx_lt_two_pow α x) hu
    have hwx := mem_dyadicTopHalf_ratio_le (hasDyadicBddHypOscOnWith_rpow hw_dyad (δ * q / p))
      hx hu_b hgu.1 hgu.2 hx hu_b
    rw [abs_of_nonneg (by dsimp [δ]; positivity)] at hwx
    refine (mul_le_mul' ((hR α).2.1 x hx u hu) hwx).trans_eq ?_
    rw [show L₁ = L_R + (δ * q / p) * L_w from rfl, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le]; dsimp [f₁]; ring
  have hf₂_ratio : ∀ x ∈ ball (0 : ℂ) 1,
      ∀ u ∈ dyadicTopHalf α (1 / 2) (dyadicGen x) (dyadicIdx α x),
      f₂ α x ≤ ENNReal.ofReal (Real.exp L₂) * f₂ α u := fun x hx u hu ↦ by
    have hu_b := (isUnionOfDyadicTopHalves_ball α).dyadicTopHalf_subset_of_mem hx hu
    have hgu := eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf (dyadicIdx_lt_two_pow α x) hu
    have hrx := ENNReal.rpow_le_rpow ((hR α).2.1 x hx u hu) (by positivity : 0 ≤ 1 / (p - 1))
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity),
      ← Real.exp_mul, mul_one_div] at hrx
    have hwx := mem_dyadicTopHalf_ratio_le (hasDyadicBddHypOscOnWith_rpow hw_dyad (-(δ * q / p)))
      hx hu_b hgu.1 hgu.2 hx hu_b
    rw [abs_neg, abs_of_nonneg (by dsimp [δ]; positivity)] at hwx
    refine (mul_le_mul' hrx hwx).trans_eq ?_
    rw [show L₂ = L_R / (p - 1) + (δ * q / p) * L_w from rfl, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le]; dsimp [f₂]; ring
  have hop := (hR α).2.2.2 z; rw [rfOp_apply] at hop
  have hwz := hw_osc.2.1 z ⟨hz, hz⟩
  have hm1_hi : dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (f₁ α) z ≤
      ENNReal.ofReal (2 * B_op) * f₁ α z := by
    have hmul := mul_le_mul_left (le_self_add.trans hop) (w z ^ (δ * q / p))
    dsimp only [δ] at hmul ⊢
    rw [mul_right_comm, ← ENNReal.rpow_add _ _ hwz.1.ne' hwz.2.ne, neg_add_cancel,
      ENNReal.rpow_zero, one_mul] at hmul
    exact hmul.trans_eq (by dsimp [f₁, δ]; ring)
  have hm2_hi : dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (f₂ α) z ≤
      ENNReal.ofReal ((2 * B_op) ^ (1 / (p - 1))) * f₂ α z := by
    have hmul := mul_le_mul_left (le_add_self.trans hop) (w z ^ (-(δ * q * (p - 1) / p)))
    dsimp only [δ] at hmul ⊢
    rw [mul_right_comm, ← ENNReal.rpow_add _ _ hwz.1.ne' hwz.2.ne, add_neg_cancel,
      ENNReal.rpow_zero, one_mul] at hmul
    have hB_op0 : 0 ≤ B_op := zero_le_one.trans (one_le_rfConstReal p q B)
    have hrpow := ENNReal.rpow_le_rpow hmul (by positivity : 0 ≤ 1 / (p - 1))
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp1.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg (by linarith) (by positivity),
      show -((3 * q + 1) / (4 * q) * q * (p - 1) / p) * (1 / (p - 1)) =
        -((3 * q + 1) / (4 * q) * q / p) by field_simp] at hrpow
    exact hrpow.trans_eq (by dsimp [f₂, δ]; ring)
  exact ⟨⟨dyadicTopHalf_avg_ge_of_topHalf_ratio (isUnionOfDyadicTopHalves_ball α)
        hf₁_ratio hz, hm1_hi⟩,
    ⟨dyadicTopHalf_avg_ge_of_topHalf_ratio (isUnionOfDyadicTopHalves_ball α)
        hf₂_ratio hz, hm2_hi⟩⟩

private lemma rf_at_zero_bound {p L_R : ℝ} (hp : 1 < p) {R : ℝ → ℂ → ℝ≥0∞}
    (hR_ratio : ∀ α : ℝ,
      ∀ u ∈ dyadicTopHalf α (1 / 2) (dyadicGen (0 : ℂ)) (dyadicIdx α 0),
        R α 0 ≤ ENNReal.ofReal (Real.exp L_R) * R α u)
    (hR_int : ∀ α : ℝ,
      (∫⁻ z in ball (0 : ℂ) 1, R α z ^ (p / (p - 1)) ∂diskArea) ^ ((p - 1) / p) ≤
        ENNReal.ofReal 2 * diskArea (ball (0 : ℂ) 1) ^ ((p - 1) / p)) :
    ∃ M_R : ℝ, 1 ≤ M_R ∧ ∀ α : ℝ, R α 0 ≤ ENNReal.ofReal M_R := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let n₀ : ℕ := dyadicGen (0 : ℂ); let len₀ : ℝ := (2 : ℝ)⁻¹ ^ n₀
  let a₀ : ℝ := len₀ * ((1 - (1 - 1 / 2 : ℝ) * len₀) ^ 2 - (1 - len₀) ^ 2)
  have hlen₀_pos : 0 < len₀ := by positivity
  have hlen₀_le : len₀ ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have ha₀_pos : 0 < a₀ := by
    have hT := diskArea_dyadicTopHalf_pos (α := 0) (ρ := 1 / 2) (by norm_num) (by norm_num) n₀ 0
    rw [dyadicTopHalf_def, diskArea_carlesonTopHalf (by norm_num) (by norm_num)
      hlen₀_pos.le hlen₀_le] at hT
    exact ENNReal.ofReal_pos.mp hT
  let p' : ℝ := p / (p - 1); have hp'0 : 0 < p' := by positivity
  refine ⟨max 1 (Real.exp L_R * 2 * a₀ ^ (-(1 / p'))), le_max_left _ _, fun α ↦ ?_⟩
  let T₀ := dyadicTopHalf α (1 / 2) n₀ (dyadicIdx α 0)
  have hpt : ∀ u ∈ T₀, ENNReal.ofReal (Real.exp (-L_R)) * R α 0 ≤ R α u := fun u hu ↦
    (mul_le_mul_right (hR_ratio α u hu) _).trans_eq (by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul])
  have hint_pow : (ENNReal.ofReal (Real.exp (-L_R)) * R α 0) ^ p' * ENNReal.ofReal a₀ ≤
      ENNReal.ofReal 2 ^ p' := by
    have hball1 : diskArea (ball (0 : ℂ) 1) = 1 := by
      rw [← carlesonSquare_len_one 0, diskArea_carlesonSquare zero_le_one le_rfl]; norm_num
    have hnorm := ENNReal.rpow_le_rpow (hR_int α) hp'0.le
    rw [hball1, ENNReal.one_rpow, mul_one, ← ENNReal.rpow_mul,
      show ((p - 1) / p) * p' = 1 by dsimp [p']; field_simp, ENNReal.rpow_one] at hnorm
    calc (ENNReal.ofReal (Real.exp (-L_R)) * R α 0) ^ p' * ENNReal.ofReal a₀
        = ∫⁻ _ in T₀, (ENNReal.ofReal (Real.exp (-L_R)) * R α 0) ^ p' ∂diskArea := by
          rw [setLIntegral_const, show diskArea T₀ = ENNReal.ofReal a₀ by
            dsimp [T₀]
            rw [dyadicTopHalf_def,
              diskArea_carlesonTopHalf (by norm_num) (by norm_num) hlen₀_pos.le hlen₀_le]]
      _ ≤ ∫⁻ u in ball (0 : ℂ) 1, R α u ^ p' ∂diskArea :=
          (setLIntegral_mono' (by dsimp [T₀]; rw [dyadicTopHalf_def]; exact
              measurableSet_carlesonTopHalf) fun u hu ↦
            ENNReal.rpow_le_rpow (hpt u hu) hp'0.le).trans (lintegral_mono_set
              (by dsimp [T₀]; rw [dyadicTopHalf_def]
                  exact carlesonTopHalf_subset_carlesonSquare.trans carlesonSquare_subset_ball))
      _ ≤ ENNReal.ofReal 2 ^ p' := hnorm
  have hdiv := mul_le_mul_left hint_pow (ENNReal.ofReal a₀⁻¹)
  rw [mul_assoc, ← ENNReal.ofReal_mul ha₀_pos.le, mul_inv_cancel₀ ha₀_pos.ne',
    ENNReal.ofReal_one, mul_one] at hdiv
  have hrpow := ENNReal.rpow_le_rpow hdiv (one_div_nonneg.mpr hp'0.le)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp'0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp'0.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp'0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr ha₀_pos.le) (one_div_nonneg.mpr hp'0.le),
    Real.inv_rpow ha₀_pos.le, ← Real.rpow_neg ha₀_pos.le,
    ← ENNReal.ofReal_mul (by positivity)] at hrpow
  have hmul := mul_le_mul_right hrpow (ENNReal.ofReal (Real.exp L_R))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hmul
  exact hmul.trans (ENNReal.ofReal_le_ofReal (by rw [← mul_assoc]; exact le_max_right _ _))

private lemma integrableOn_log_m_rpow_at_zero {α_exp c C M_R s e_R : ℝ}
    (hα0 : 0 < α_exp) (hc : 0 < c) (hC : c ≤ C) (hM_R : 1 ≤ M_R) (he_R : 0 ≤ e_R)
    {w0 : ℝ≥0∞} (hw0 : 0 < w0 ∧ w0 < ∞) {R0 m0 : ℝ → ℝ≥0∞}
    (hm0_meas : Measurable m0) (hR0_ge : ∀ α, 1 ≤ R0 α)
    (hR0_le : ∀ α, R0 α ≤ ENNReal.ofReal M_R)
    (hm0_sand : ∀ α, ENNReal.ofReal c * (R0 α ^ e_R * w0 ^ s) ≤ m0 α ∧
      m0 α ≤ ENNReal.ofReal C * (R0 α ^ e_R * w0 ^ s)) :
    IntegrableOn (fun α ↦ Real.log (m0 α ^ α_exp).toReal) (Icc (0 : ℝ) 1) volume := by
  have hw0_pos := ENNReal.toReal_pos hw0.1.ne' hw0.2.ne
  have hM_R0 : 0 < M_R := zero_lt_one.trans_le hM_R
  have hw0_eq : w0 ^ s = ENNReal.ofReal (w0.toReal ^ s) := by
    nth_rw 1 [← ENNReal.ofReal_toReal hw0.2.ne]; rw [← ENNReal.ofReal_rpow_of_pos hw0_pos]
  let a : ℝ := (c * w0.toReal ^ s) ^ α_exp
  let b : ℝ := (C * M_R ^ e_R * w0.toReal ^ s) ^ α_exp
  have ha0 : 0 < a := by positivity
  have hab : a ≤ b := Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right
    (by nlinarith [Real.one_le_rpow hM_R he_R]) (Real.rpow_nonneg hw0_pos.le _)) hα0.le
  have hm : Measurable (fun α ↦ Real.log (m0 α ^ α_exp).toReal) :=
    Real.measurable_log.comp (ENNReal.measurable_toReal.comp (hm0_meas.pow_const _))
  let M : ℝ := max |Real.log a| |Real.log b|
  have hbd : ∀ᵐ α ∂volume.restrict (Icc (0 : ℝ) 1),
      ‖Real.log (m0 α ^ α_exp).toReal‖ ≤ M := ae_of_all _ fun α ↦ by
    have hlo : ENNReal.ofReal a ≤ m0 α ^ α_exp := by
      have h1 : ENNReal.ofReal (c * w0.toReal ^ s) ≤ m0 α := by
        rw [ENNReal.ofReal_mul hc.le, ← hw0_eq]
        exact (mul_le_mul_right (le_mul_of_one_le_left bot_le
          (by simpa using ENNReal.rpow_le_rpow (hR0_ge α) he_R)) _).trans (hm0_sand α).1
      simpa [a, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hw0_pos.le _))
        hα0.le] using ENNReal.rpow_le_rpow h1 hα0.le
    have hhi : m0 α ^ α_exp ≤ ENNReal.ofReal b := by
      have hC0 : 0 ≤ C := (hc.trans_le hC).le
      have hCM : 0 ≤ C * M_R ^ e_R := mul_nonneg hC0 (Real.rpow_nonneg hM_R0.le _)
      have h2 : m0 α ≤ ENNReal.ofReal (C * M_R ^ e_R * w0.toReal ^ s) := by
        rw [ENNReal.ofReal_mul hCM, ENNReal.ofReal_mul hC0,
          ← ENNReal.ofReal_rpow_of_nonneg hM_R0.le he_R, ← hw0_eq, mul_assoc]
        exact (hm0_sand α).2.trans (mul_le_mul_right
          (mul_le_mul_left (ENNReal.rpow_le_rpow (hR0_le α) he_R) _) _)
      simpa [b, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hCM (Real.rpow_nonneg hw0_pos.le _))
        hα0.le] using ENNReal.rpow_le_rpow h2 hα0.le
    have htop := hhi.trans_lt ENNReal.ofReal_lt_top
    have hpos := ENNReal.toReal_pos ((ENNReal.ofReal_pos.mpr ha0).trans_le hlo).ne' htop.ne
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [Real.log_le_log ha0 (by
        simpa [ENNReal.toReal_ofReal ha0.le] using ENNReal.toReal_mono htop.ne hlo),
      neg_le_abs (Real.log a), le_max_left |Real.log a| |Real.log b|],
      by linarith [Real.log_le_log hpos (by
        simpa [ENNReal.toReal_ofReal (ha0.trans_le hab).le] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi),
      le_abs_self (Real.log b), le_max_right |Real.log a| |Real.log b|]⟩
  exact (integrableOn_const (hs := by simp) (C := M)).mono' hm.aestronglyMeasurable hbd

private lemma geomAvgWeight_mul_rpow_sandwich {p L_u c_prod C_prod : ℝ} (hc0 : 0 < c_prod)
    (hcC : c_prod ≤ C_prod) {w : ℂ → ℝ≥0∞} {W₁ W₂ : ℝ → ℂ → ℝ≥0∞}
    (hW₁_m : Measurable (Function.uncurry W₁)) (hW₂_m : Measurable (Function.uncurry W₂))
    (hosc1 : ∀ α ∈ Ico (0 : ℝ) 1,
      HasDyadicBddHypOscOnWith α (ball (0 : ℂ) 1) L_u (W₁ α))
    (hosc2 : ∀ α ∈ Ico (0 : ℝ) 1,
      HasDyadicBddHypOscOnWith α (ball (0 : ℂ) 1) L_u (W₂ α))
    (h0_1 : IntegrableOn (fun α ↦ Real.log (W₁ α 0).toReal) (Icc (0 : ℝ) 1) volume)
    (h0_2 : IntegrableOn (fun α ↦ Real.log (W₂ α 0).toReal) (Icc (0 : ℝ) 1) volume)
    (hw_fin : ∀ z ∈ ball (0 : ℂ) 1, 0 < w z ∧ w z < ∞)
    (hW_fin : ∀ α : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
      (0 < W₁ α z ∧ W₁ α z < ∞) ∧ (0 < W₂ α z ∧ W₂ α z < ∞))
    (hprod : ∀ α : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
      ENNReal.ofReal c_prod * w z ≤ W₁ α z * W₂ α z ^ (1 - p) ∧
        W₁ α z * W₂ α z ^ (1 - p) ≤ ENNReal.ofReal C_prod * w z) :
    ∀ z ∈ ball (0 : ℂ) 1,
      ENNReal.ofReal c_prod * w z ≤ geomAvgWeight W₁ z * geomAvgWeight W₂ z ^ (1 - p) ∧
        geomAvgWeight W₁ z * geomAvgWeight W₂ z ^ (1 - p) ≤ ENNReal.ofReal C_prod * w z := by
  have hint_all : ∀ (W : ℝ → ℂ → ℝ≥0∞), Measurable (Function.uncurry W) →
      (∀ α ∈ Ico (0 : ℝ) 1, HasDyadicBddHypOscOnWith α (ball (0 : ℂ) 1) L_u (W α)) →
      IntegrableOn (fun α ↦ Real.log (W α 0).toReal) (Icc (0 : ℝ) 1) volume →
      ∀ z ∈ ball (0 : ℂ) 1,
        IntegrableOn (fun α ↦ Real.log (W α z).toReal) (Icc (0 : ℝ) 1) volume :=
    fun W hWm hWo hW0 z hz ↦ by
      have hm : Measurable (fun α ↦ Real.log (W α z).toReal) := Real.measurable_log.comp
        (ENNReal.measurable_toReal.comp (hWm.comp (measurable_id.prodMk measurable_const)))
      have hae : ∀ᵐ α ∂volume.restrict (Icc (0 : ℝ) 1),
          ‖Real.log (W α z).toReal‖ ≤
            |Real.log (W α 0).toReal| + L_u * (1 + (dyadicGen z : ℝ)) := by
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [show ∀ᵐ α ∂volume, α ≠ (1 : ℝ) by rw [ae_iff]; simp] with
          α hα1 hαI
        have hbd := (hWo α ⟨hαI.1, lt_of_le_of_ne hαI.2 hα1⟩).2.2 z ⟨hz, hz⟩ 0
          ⟨mem_ball_self one_pos, mem_ball_self one_pos⟩
        rw [dyadicHyperbolicDist_zero_right] at hbd; rw [Real.norm_eq_abs]
        linarith [abs_sub_abs_le_abs_sub (Real.log (W α z).toReal) (Real.log (W α 0).toReal)]
      exact Integrable.mono' (hW0.abs.add (integrableOn_const (hs := by simp)))
        hm.aestronglyMeasurable hae
  intro z hz
  have hint1 := hint_all W₁ hW₁_m hosc1 h0_1 z hz
  have hint2 := hint_all W₂ hW₂_m hosc2 h0_2 z hz
  have hwz := hw_fin z hz; have hwz_pos := ENNReal.toReal_pos hwz.1.ne' hwz.2.ne
  have hlog_eq : Real.log (geomAvgWeight W₁ z).toReal +
        (1 - p) * Real.log (geomAvgWeight W₂ z).toReal =
      ∫ α in Icc (0 : ℝ) 1,
        (Real.log (W₁ α z).toReal + (1 - p) * Real.log (W₂ α z).toReal) := by
    rw [log_toReal_geomAvgWeight W₁ hz, log_toReal_geomAvgWeight W₂ hz,
      ← integral_const_mul, ← integral_add hint1 (hint2.const_mul _)]
  have hpt : ∀ α : ℝ, Real.log (c_prod * (w z).toReal) ≤
        Real.log (W₁ α z).toReal + (1 - p) * Real.log (W₂ α z).toReal ∧
      Real.log (W₁ α z).toReal + (1 - p) * Real.log (W₂ α z).toReal ≤
        Real.log (C_prod * (w z).toReal) := fun α ↦ by
    have h1f := (hW_fin α z hz).1; have h2f := (hW_fin α z hz).2
    have hW1_pos := ENNReal.toReal_pos h1f.1.ne' h1f.2.ne
    have hW2_pos := ENNReal.toReal_pos h2f.1.ne' h2f.2.ne
    have h_top : W₁ α z * W₂ α z ^ (1 - p) < ∞ :=
      ENNReal.mul_lt_top h1f.2 (ENNReal.rpow_ne_top_of_ne_zero h2f.1.ne' h2f.2.ne).lt_top
    have hto_eq : (W₁ α z * W₂ α z ^ (1 - p)).toReal =
        (W₁ α z).toReal * (W₂ α z).toReal ^ (1 - p) := by
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow]
    have hlo_r : c_prod * (w z).toReal ≤ (W₁ α z).toReal * (W₂ α z).toReal ^ (1 - p) := by
      rw [← hto_eq]; simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0.le] using
        ENNReal.toReal_mono h_top.ne (hprod α z hz).1
    have hhi_r : (W₁ α z).toReal * (W₂ α z).toReal ^ (1 - p) ≤ C_prod * (w z).toReal := by
      rw [← hto_eq]; simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hc0.trans_le hcC).le] using
        ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hwz.2).ne (hprod α z hz).2
    have hl1 := Real.log_le_log (mul_pos hc0 hwz_pos) hlo_r
    have hl2 := Real.log_le_log (mul_pos hW1_pos (Real.rpow_pos_of_pos hW2_pos _)) hhi_r
    rw [Real.log_mul hW1_pos.ne' (Real.rpow_pos_of_pos hW2_pos _).ne', Real.log_rpow hW2_pos]
      at hl1 hl2
    exact ⟨hl1, hl2⟩
  have hconst_int : ∀ x : ℝ, (∫ _ in Icc (0 : ℝ) 1, x) = x := fun x ↦ by
    rw [setIntegral_const, smul_eq_mul,
      show volume.real (Icc (0 : ℝ) 1) = 1 by simp [Measure.real_def], one_mul]
  have hlog_lo : Real.log (c_prod * (w z).toReal) ≤
      Real.log (geomAvgWeight W₁ z).toReal +
        (1 - p) * Real.log (geomAvgWeight W₂ z).toReal := by
    rw [hlog_eq, ← hconst_int (Real.log (c_prod * (w z).toReal))]
    exact setIntegral_mono_on (integrableOn_const (hs := by simp))
      (hint1.add (hint2.const_mul _)) measurableSet_Icc fun α _ ↦ (hpt α).1
  have hlog_hi : Real.log (geomAvgWeight W₁ z).toReal +
        (1 - p) * Real.log (geomAvgWeight W₂ z).toReal ≤ Real.log (C_prod * (w z).toReal) := by
    rw [hlog_eq, ← hconst_int (Real.log (C_prod * (w z).toReal))]
    exact setIntegral_mono_on (hint1.add (hint2.const_mul _))
      (integrableOn_const (hs := by simp)) measurableSet_Icc fun α _ ↦ (hpt α).2
  have hw10_f := geomAvgWeight_pos_and_lt_top W₁ z; have hw2_f := geomAvgWeight_pos_and_lt_top W₂ z
  have hw10_pos := ENNReal.toReal_pos hw10_f.1.ne' hw10_f.2.ne
  have hw2_pos := ENNReal.toReal_pos hw2_f.1.ne' hw2_f.2.ne
  have h_exp : Real.exp (Real.log (geomAvgWeight W₁ z).toReal +
        (1 - p) * Real.log (geomAvgWeight W₂ z).toReal) =
      (geomAvgWeight W₁ z).toReal * (geomAvgWeight W₂ z).toReal ^ (1 - p) := by
    rw [Real.exp_add, Real.exp_log hw10_pos, Real.rpow_def_of_pos hw2_pos, mul_comm (1 - p)]
  have h_lhs : geomAvgWeight W₁ z * geomAvgWeight W₂ z ^ (1 - p) =
      ENNReal.ofReal ((geomAvgWeight W₁ z).toReal * (geomAvgWeight W₂ z).toReal ^ (1 - p)) := by
    rw [ENNReal.ofReal_mul hw10_pos.le, ENNReal.ofReal_toReal hw10_f.2.ne, ENNReal.toReal_rpow,
      ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_ne_zero hw2_f.1.ne' hw2_f.2.ne)]
  have hC0 : 0 < C_prod := hc0.trans_le hcC
  refine ⟨?_, ?_⟩ <;>
    · rw [h_lhs, ← ENNReal.ofReal_toReal hwz.2.ne, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by
        rw [← h_exp, ← Real.exp_log (mul_pos (by positivity) hwz_pos)]
        exact Real.exp_le_exp.mpr (by first | exact hlog_lo | exact hlog_hi))

private lemma rf_prod_alpha_sandwich {p q δ α_exp c₁ c₂ C₁ C₂ : ℝ} (hp0 : 0 < p)
    (hp1 : 0 < p - 1) (hα0 : 0 < α_exp) (hδα : δ * q * α_exp = 1)
    (hc₁0 : 0 < c₁) (hc₂0 : 0 < c₂) (hC₁0 : 0 < C₁)
    (hC₂0 : 0 < C₂) {w R m₁ m₂ : ℂ → ℝ≥0∞} {z : ℂ}
    (hwz' : 0 < w z ∧ w z < ∞) (hRz : 1 ≤ R z ∧ R z < ∞)
    (hm1 : ENNReal.ofReal c₁ * (R z * w z ^ (δ * q / p)) ≤ m₁ z ∧
      m₁ z ≤ ENNReal.ofReal C₁ * (R z * w z ^ (δ * q / p)))
    (hm2 : ENNReal.ofReal c₂ * (R z ^ (1 / (p - 1)) * w z ^ (-(δ * q / p))) ≤ m₂ z ∧
      m₂ z ≤ ENNReal.ofReal C₂ * (R z ^ (1 / (p - 1)) * w z ^ (-(δ * q / p)))) :
    ENNReal.ofReal (c₁ ^ α_exp * C₂ ^ (α_exp * (1 - p))) * w z ≤
        (m₁ z ^ α_exp) * (m₂ z ^ α_exp) ^ (1 - p) ∧
      (m₁ z ^ α_exp) * (m₂ z ^ α_exp) ^ (1 - p) ≤
        ENNReal.ofReal (C₁ ^ α_exp * c₂ ^ (α_exp * (1 - p))) * w z := by
  let f₁ := R z * w z ^ (δ * q / p); let f₂ := R z ^ (1 / (p - 1)) * w z ^ (-(δ * q / p))
  have hf_prod : f₁ ^ α_exp * f₂ ^ (α_exp * (1 - p)) = w z := by
    dsimp [f₁, f₂]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hα0.le,
      ENNReal.mul_rpow_of_ne_zero (ENNReal.rpow_pos (zero_lt_one.trans_le hRz.1) hRz.2.ne).ne'
        (ENNReal.rpow_pos hwz'.1 hwz'.2.ne).ne',
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      mul_mul_mul_comm, ← ENNReal.rpow_add _ _ (zero_lt_one.trans_le hRz.1).ne' hRz.2.ne,
      ← ENNReal.rpow_add _ _ hwz'.1.ne' hwz'.2.ne,
      show α_exp + (1 / (p - 1)) * (α_exp * (1 - p)) = 0 by field_simp [hp1.ne']; ring,
      show (δ * q / p) * α_exp + -(δ * q / p) * (α_exp * (1 - p)) = 1 by
        have : (δ * q / p) * α_exp + -(δ * q / p) * (α_exp * (1 - p)) =
            (δ * q * α_exp) * (1 - (1 - p)) / p := by ring
        rw [this, hδα, one_mul]; field_simp [hp0.ne']; ring,
      ENNReal.rpow_zero, one_mul, ENNReal.rpow_one]
  have hf2_pos : 0 < f₂ :=
    ENNReal.mul_pos (ENNReal.rpow_pos (zero_lt_one.trans_le hRz.1) hRz.2.ne).ne'
      (ENNReal.rpow_pos hwz'.1 hwz'.2.ne).ne'
  have hf2_top : f₂ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hRz.2.ne).ne
      (ENNReal.rpow_ne_top_of_ne_zero hwz'.1.ne' hwz'.2.ne)
  have hpow_eq : ∀ {a : ℝ} (ha0 : 0 < a),
      ((ENNReal.ofReal a * f₂) ^ α_exp) ^ (1 - p) =
        ENNReal.ofReal (a ^ (α_exp * (1 - p))) * f₂ ^ (α_exp * (1 - p)) := fun {a} ha0 ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hα0.le, ENNReal.ofReal_rpow_of_nonneg ha0.le hα0.le,
      ENNReal.mul_rpow_of_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        (ENNReal.rpow_pos hf2_pos hf2_top).ne',
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ha0 _),
      ← Real.rpow_mul ha0.le, ← ENNReal.rpow_mul]
  have hrpow_anti : ∀ {x y : ℝ≥0∞}, x ≤ y → y ^ (1 - p) ≤ x ^ (1 - p) := by
    intro x y hxy; rw [show (1 - p : ℝ) = -(p - 1) by ring, ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hxy hp1.le)
  have hW1_lo : ENNReal.ofReal (c₁ ^ α_exp) * f₁ ^ α_exp ≤ m₁ z ^ α_exp := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hc₁0.le hα0.le, ← ENNReal.mul_rpow_of_nonneg _ _ hα0.le]
    exact ENNReal.rpow_le_rpow hm1.1 hα0.le
  have hW1_hi : m₁ z ^ α_exp ≤ ENNReal.ofReal (C₁ ^ α_exp) * f₁ ^ α_exp := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hC₁0.le hα0.le, ← ENNReal.mul_rpow_of_nonneg _ _ hα0.le]
    exact ENNReal.rpow_le_rpow hm1.2 hα0.le
  have hW2_lo : ENNReal.ofReal (C₂ ^ (α_exp * (1 - p))) * f₂ ^ (α_exp * (1 - p)) ≤
      (m₂ z ^ α_exp) ^ (1 - p) :=
    (hpow_eq hC₂0).symm.trans_le (hrpow_anti (ENNReal.rpow_le_rpow hm2.2 hα0.le))
  have hW2_hi : (m₂ z ^ α_exp) ^ (1 - p) ≤
      ENNReal.ofReal (c₂ ^ (α_exp * (1 - p))) * f₂ ^ (α_exp * (1 - p)) :=
    (hrpow_anti (ENNReal.rpow_le_rpow hm2.1 hα0.le)).trans_eq (hpow_eq hc₂0)
  refine ⟨(mul_le_mul' hW1_lo hW2_lo).trans_eq' ?_, (mul_le_mul' hW1_hi hW2_hi).trans_eq ?_⟩ <;>
    · rw [← hf_prod, ENNReal.ofReal_mul (by positivity)]; ring

private lemma dyadic_b1_osc_unif {α_exp : ℝ} (hα0 : 0 < α_exp) (hα1 : α_exp < 1)
    (f : ℝ → ℂ → ℝ≥0∞) (hf_m : Measurable (Function.uncurry f))
    (hm_f : ∀ α : ℝ, ∀ z ∈ ball (0 : ℂ) 1 ∩ ball (0 : ℂ) 1,
      0 < dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (f α) z ∧
        dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (f α) z < ∞) :
    (∀ α ∈ Ico (0 : ℝ) 1, IsDyadicBekolleBonamiB1 α (ball (0 : ℂ) 1)
        (fun z ↦ dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (f α) z ^ α_exp) ∧
      dyadicBekolleBonamiB1Char α (ball (0 : ℂ) 1)
        (fun z ↦ dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (f α) z ^ α_exp) ≤
        ENNReal.ofReal ((2 - α_exp) / (1 - α_exp))) ∧
    (∀ α ∈ Ico (0 : ℝ) 1,
      HasDyadicBddHypOscOnWith α (ball (0 : ℂ) 1) (2 * Real.log (4 : ℝ))
        (fun z ↦ dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (f α) z ^ α_exp)) :=
  ⟨fun α _ ↦
    let hfm := hf_m.comp (measurable_const.prodMk measurable_id)
    let hae := (ae_restrict_mem isOpen_ball.measurableSet).mono fun z hz ↦ hm_f α z ⟨hz, hz⟩
    ⟨isDyadicBekolleBonamiB1_dyadicBekolleBonamiMaximal_rpow
      isOpen_ball.measurableSet hfm hα0 hα1 hae,
    dyadicBekolleBonamiB1Char_dyadicBekolleBonamiMaximal_rpow_le
      isOpen_ball.measurableSet hfm hα0 hα1 hae⟩,
  fun α _ ↦ (isPointwiseAlmostConstOnTopHalvesWith_dyadicBekolleBonamiMaximal hα0 hα1.le
    (fun z hz ↦ hm_f α z hz)).hasDyadicBddHypOscOnWith⟩

private lemma measurable_eval_zero {f : ℝ → ℂ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) : Measurable (fun α ↦ f α 0) :=
  hf.comp (measurable_id.prodMk measurable_const)

private lemma exists_b1_factorization_from_rf_sandwich
    {p q L B_op : ℝ} (hp : 1 < p) (hq : 1 < q) (hL_nn : 0 ≤ L) (hB_op : 1 ≤ B_op)
    {w : ℂ → ℝ≥0∞} (hw_meas : Measurable w)
    (hw_fin : ∀ z ∈ ball (0 : ℂ) 1, 0 < w z ∧ w z < ∞)
    (R : ℝ → ℂ → ℝ≥0∞) (hR_meas : Measurable (Function.uncurry R))
    (hR_fin : ∀ α : ℝ, ∀ z ∈ ball (0 : ℂ) 1, 1 ≤ R α z ∧ R α z < ∞)
    (hR_ratio : ∀ α : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
      ∀ u ∈ dyadicTopHalf α (1 / 2) (dyadicGen z) (dyadicIdx α z),
        R α z ≤ ENNReal.ofReal (Real.exp ((3 * q + 1) / (4 * p) * (7 * L))) * R α u)
    (hR_int : ∀ α : ℝ,
      (∫⁻ z in ball (0 : ℂ) 1, R α z ^ (p / (p - 1)) ∂diskArea) ^ ((p - 1) / p) ≤
        ENNReal.ofReal 2 * diskArea (ball (0 : ℂ) 1) ^ ((p - 1) / p))
    (hm_sand : let δ := (3 * q + 1) / (4 * q); let L_w := 7 * L
      let L_R := (3 * q + 1) / (4 * p) * L_w
      let L₁ := L_R + (δ * q / p) * L_w; let L₂ := L_R / (p - 1) + (δ * q / p) * L_w
      let f₁ := fun α u ↦ R α u * w u ^ (δ * q / p)
      let f₂ := fun α u ↦ R α u ^ (1 / (p - 1)) * w u ^ (-(δ * q / p))
      ∀ α : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
        (ENNReal.ofReal ((4 : ℝ)⁻¹ * Real.exp (-L₁)) * f₁ α z ≤
            dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (f₁ α) z ∧
          dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (f₁ α) z ≤
            ENNReal.ofReal (2 * B_op) * f₁ α z) ∧
        (ENNReal.ofReal ((4 : ℝ)⁻¹ * Real.exp (-L₂)) * f₂ α z ≤
            dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (f₂ α) z ∧
          dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (f₂ α) z ≤
            ENNReal.ofReal ((2 * B_op) ^ (1 / (p - 1))) * f₂ α z)) :
    ∃ w₁ w₂ : ℂ → ℝ≥0∞, Measurable w₁ ∧ Measurable w₂ ∧
      IsBekolleBonamiB1 (ball (0 : ℂ) 1) w₁ ∧ IsBekolleBonamiB1 (ball (0 : ℂ) 1) w₂ ∧
      HasBddHypOscOn (ball (0 : ℂ) 1) w₁ ∧ HasBddHypOscOn (ball (0 : ℂ) 1) w₂ ∧
      ∀ z ∈ ball (0 : ℂ) 1, w z = w₁ z * w₂ z ^ (1 - p) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp; have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  let δ : ℝ := (3 * q + 1) / (4 * q); let α_exp : ℝ := 4 / (3 * q + 1)
  have hα0 : 0 < α_exp := by positivity
  have hα1 : α_exp < 1 := by dsimp [α_exp]; rw [div_lt_one (by positivity)]; linarith
  have hδα : δ * q * α_exp = 1 := by dsimp [δ, α_exp]; field_simp
  let L_w : ℝ := 7 * L; let L_R : ℝ := (3 * q + 1) / (4 * p) * L_w
  let L₁ : ℝ := L_R + (δ * q / p) * L_w; let L₂ : ℝ := L_R / (p - 1) + (δ * q / p) * L_w
  have hL₁_nn : 0 ≤ L₁ := by dsimp [L₁, L_R, L_w, δ]; positivity
  have hL₂_nn : 0 ≤ L₂ := by dsimp [L₂, L_R, L_w, δ]; positivity
  let f₁ := fun α u ↦ R α u * w u ^ (δ * q / p)
  let f₂ := fun α u ↦ R α u ^ (1 / (p - 1)) * w u ^ (-(δ * q / p))
  let m₁ := fun α z ↦ dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (f₁ α) z
  let m₂ := fun α z ↦ dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (f₂ α) z
  let W₁ := fun α z ↦ m₁ α z ^ α_exp; let W₂ := fun α z ↦ m₂ α z ^ α_exp
  have hball_prod :
      MeasurableSet {p : ℝ × ℂ | p.2 ∈ (fun _ : ℝ ↦ ball (0 : ℂ) 1) p.1} :=
    isOpen_ball.measurableSet.preimage measurable_snd
  have hf₁_meas : Measurable (Function.uncurry f₁) :=
    hR_meas.mul ((hw_meas.comp measurable_snd).pow_const _)
  have hf₂_meas : Measurable (Function.uncurry f₂) :=
    (hR_meas.pow_const _).mul ((hw_meas.comp measurable_snd).pow_const _)
  have hm₁_meas : Measurable (Function.uncurry m₁) :=
    measurable_dyadicBekolleBonamiMaximal_prod
      (Ω := fun _ ↦ ball (0 : ℂ) 1) hball_prod hf₁_meas
  have hm₂_meas : Measurable (Function.uncurry m₂) :=
    measurable_dyadicBekolleBonamiMaximal_prod
      (Ω := fun _ ↦ ball (0 : ℂ) 1) hball_prod hf₂_meas
  have hW₁_meas : Measurable (Function.uncurry W₁) := hm₁_meas.pow_const _
  have hW₂_meas : Measurable (Function.uncurry W₂) := hm₂_meas.pow_const _
  let c₁ : ℝ := (4 : ℝ)⁻¹ * Real.exp (-L₁)
  let c₂ : ℝ := (4 : ℝ)⁻¹ * Real.exp (-L₂)
  let C₁ : ℝ := 2 * B_op; let C₂ : ℝ := (2 * B_op) ^ (1 / (p - 1))
  have hc₁0 : 0 < c₁ := by positivity
  have hc₂0 : 0 < c₂ := by positivity
  have hC₁0 : 0 < C₁ := by dsimp [C₁]; linarith
  have hC₂0 : 0 < C₂ := by positivity
  have hc₁_le : c₁ ≤ C₁ := by
    have := Real.exp_le_one_iff.mpr (by linarith : -L₁ ≤ 0); dsimp [c₁, C₁]; linarith
  have hc₂_le : c₂ ≤ C₂ := by
    have := Real.exp_le_one_iff.mpr (by linarith : -L₂ ≤ 0)
    have : (1 : ℝ) ≤ C₂ := Real.one_le_rpow (by linarith) (by positivity)
    dsimp [c₂]; linarith
  have hm_fin : ∀ α : ℝ, ∀ z ∈ ball (0 : ℂ) 1 ∩ ball (0 : ℂ) 1,
      (0 < m₁ α z ∧ m₁ α z < ∞) ∧
        (0 < m₂ α z ∧ m₂ α z < ∞) := fun α z hz ↦ by
    have hRz := hR_fin α z hz.1; have hwz := hw_fin z hz.1
    have hf1_pos : 0 < f₁ α z := ENNReal.mul_pos (zero_lt_one.trans_le hRz.1).ne'
      (ENNReal.rpow_pos hwz.1 hwz.2.ne).ne'
    have hf1_top : f₁ α z < ∞ := ENNReal.mul_lt_top hRz.2
      (ENNReal.rpow_lt_top_of_nonneg (by dsimp [δ]; positivity) hwz.2.ne)
    have hf2_pos : 0 < f₂ α z := ENNReal.mul_pos
      (ENNReal.rpow_pos (zero_lt_one.trans_le hRz.1) hRz.2.ne).ne'
      (ENNReal.rpow_pos hwz.1 hwz.2.ne).ne'
    have hf2_top : f₂ α z < ∞ := ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hRz.2.ne)
      (ENNReal.rpow_ne_top_of_ne_zero hwz.1.ne' hwz.2.ne).lt_top
    exact ⟨⟨(ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc₁0).ne' hf1_pos.ne').trans_le
        (hm_sand α z hz.1).1.1,
        (hm_sand α z hz.1).1.2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf1_top)⟩,
      ⟨(ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc₂0).ne' hf2_pos.ne').trans_le
        (hm_sand α z hz.1).2.1,
        (hm_sand α z hz.1).2.2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf2_top)⟩⟩
  obtain ⟨hB1_unif, hosc1⟩ :=
    dyadic_b1_osc_unif hα0 hα1 f₁ hf₁_meas (fun α z hz ↦ (hm_fin α z hz).1)
  obtain ⟨hB2_unif, hosc2⟩ :=
    dyadic_b1_osc_unif hα0 hα1 f₂ hf₂_meas (fun α z hz ↦ (hm_fin α z hz).2)
  obtain ⟨M_R, hM_R1, hR0_le⟩ := rf_at_zero_bound hp
    (fun α ↦ hR_ratio α 0 (mem_ball_self one_pos)) hR_int
  have hW1_0_int :
      IntegrableOn (fun α ↦ Real.log (W₁ α 0).toReal) (Icc (0 : ℝ) 1) volume :=
    integrableOn_log_m_rpow_at_zero (s := δ * q / p) (e_R := 1) hα0 hc₁0 hc₁_le hM_R1
      zero_le_one (hw_fin 0 (mem_ball_self one_pos)) (R0 := fun α ↦ R α 0)
      (m0 := fun α ↦ m₁ α 0) (measurable_eval_zero hm₁_meas)
      (fun α ↦ (hR_fin α 0 (mem_ball_self one_pos)).1) hR0_le fun α ↦ by
        simpa only [ENNReal.rpow_one] using (hm_sand α 0 (mem_ball_self one_pos)).1
  have hW2_0_int :
      IntegrableOn (fun α ↦ Real.log (W₂ α 0).toReal) (Icc (0 : ℝ) 1) volume :=
    integrableOn_log_m_rpow_at_zero (s := -(δ * q / p)) (e_R := 1 / (p - 1)) hα0 hc₂0
      hc₂_le hM_R1 (by positivity) (hw_fin 0 (mem_ball_self one_pos)) (R0 := fun α ↦ R α 0)
      (m0 := fun α ↦ m₂ α 0) (measurable_eval_zero hm₂_meas)
      (fun α ↦ (hR_fin α 0 (mem_ball_self one_pos)).1) hR0_le
      fun α ↦ (hm_sand α 0 (mem_ball_self one_pos)).2
  have hB_g : 0 < (2 - α_exp) / (1 - α_exp) := div_pos (by linarith) (by linarith)
  have hL_g : 0 ≤ 2 * Real.log (4 : ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  obtain ⟨hw₁₀_B1, _, hw₁₀_osc⟩ := isBekolleBonamiB1_and_hasBddHypOscOn_geomAvgWeight
    hB_g hL_g hW₁_meas hB1_unif hosc1 hW1_0_int
  obtain ⟨hw₂_B1, _, hw₂_osc⟩ := isBekolleBonamiB1_and_hasBddHypOscOn_geomAvgWeight
    hB_g hL_g hW₂_meas hB2_unif hosc2 hW2_0_int
  let c_prod : ℝ := c₁ ^ α_exp * C₂ ^ (α_exp * (1 - p))
  let C_prod : ℝ := C₁ ^ α_exp * c₂ ^ (α_exp * (1 - p))
  have hc_prod0 : 0 < c_prod := by positivity
  have hc_le_C : c_prod ≤ C_prod := mul_le_mul (Real.rpow_le_rpow hc₁0.le hc₁_le hα0.le)
    (Real.rpow_le_rpow_of_nonpos hc₂0 hc₂_le
      (mul_nonpos_of_nonneg_of_nonpos hα0.le (by linarith)))
    (by positivity) (by positivity)
  have hsand_geom := geomAvgWeight_mul_rpow_sandwich hc_prod0 hc_le_C hW₁_meas hW₂_meas
    hosc1 hosc2 hW1_0_int hW2_0_int hw_fin
    (fun α z hz ↦
      ⟨⟨ENNReal.rpow_pos (hm_fin α z ⟨hz, hz⟩).1.1 (hm_fin α z ⟨hz, hz⟩).1.2.ne,
          ENNReal.rpow_lt_top_of_nonneg hα0.le (hm_fin α z ⟨hz, hz⟩).1.2.ne⟩,
        ⟨ENNReal.rpow_pos (hm_fin α z ⟨hz, hz⟩).2.1 (hm_fin α z ⟨hz, hz⟩).2.2.ne,
          ENNReal.rpow_lt_top_of_nonneg hα0.le (hm_fin α z ⟨hz, hz⟩).2.2.ne⟩⟩)
    (fun α z hz ↦ rf_prod_alpha_sandwich hp0 hp1 hα0 hδα hc₁0 hc₂0 hC₁0 hC₂0
      (hw_fin z hz) (hR_fin α z hz) (hm_sand α z hz).1 (hm_sand α z hz).2)
  obtain ⟨hw₁_B1, hw₁_osc, hw₁_fac⟩ := isBekolleBonamiB1_and_hasBddHypOscOn_of_sandwich
    hc_prod0 hc_le_C hw₁₀_B1 hw₁₀_osc (fun z _ ↦ geomAvgWeight_pos_and_lt_top W₂ z)
    hw_fin hsand_geom
  classical
  let w₁ : ℂ → ℝ≥0∞ :=
    fun z ↦ if z ∈ ball (0 : ℂ) 1 then w z * geomAvgWeight W₂ z ^ (p - 1) else 1
  exact ⟨w₁, geomAvgWeight W₂, Measurable.ite isOpen_ball.measurableSet
      (hw_meas.mul ((measurable_geomAvgWeight hW₂_meas).pow_const _)) measurable_const,
    measurable_geomAvgWeight hW₂_meas,
    hw₁_B1, hw₂_B1, hw₁_osc, ⟨_, hw₂_osc⟩, hw₁_fac⟩

private lemma exists_b1_factorization_eq_on_ball_of_measurable_le_two {p L : ℝ}
    (hp : 1 < p) (hp2 : p ≤ 2) {w : ℂ → ℝ≥0∞} (hw_meas : Measurable w)
    (hw : IsBekolleBonamiBp (ball (0 : ℂ) 1) p w)
    (hw_osc : HasBddHypOscOnWith (ball (0 : ℂ) 1) L w) :
    ∃ w₁ w₂ : ℂ → ℝ≥0∞, Measurable w₁ ∧ Measurable w₂ ∧
      IsBekolleBonamiB1 (ball (0 : ℂ) 1) w₁ ∧ IsBekolleBonamiB1 (ball (0 : ℂ) 1) w₂ ∧
      HasBddHypOscOn (ball (0 : ℂ) 1) w₁ ∧ HasBddHypOscOn (ball (0 : ℂ) 1) w₂ ∧
      ∀ z ∈ ball (0 : ℂ) 1, w z = w₁ z * w₂ z ^ (1 - p) := by
  have hw_fin : ∀ z ∈ ball (0 : ℂ) 1, 0 < w z ∧ w z < ∞ :=
    fun z hz ↦ hw_osc.2.1 z ⟨hz, hz⟩
  obtain ⟨q, hq1, hwq_uni⟩ := ((isBekolleBonami_of_one_lt_iff hp).mpr hw).self_improve_exponent
    hw_meas.aemeasurable ⟨L, hw_osc.hasAEBddHypOscOnWith isOpen_ball.measurableSet⟩
  have hwq : IsBekolleBonamiBp (ball (0 : ℂ) 1) p (fun z ↦ w z ^ q) :=
    (isBekolleBonami_of_one_lt_iff hp).mp hwq_uni
  let B : ℝ := max 1 (bekolleBonamiChar (ball (0 : ℂ) 1) p (fun z ↦ w z ^ q)).toReal
  have hB_dyad : ∀ α : ℝ,
      dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p (fun z ↦ w z ^ q) ≤ ENNReal.ofReal B :=
    fun α ↦ (dyadicBekolleBonamiChar_le_bekolleBonamiChar α (ball (0 : ℂ) 1) p _).trans
      ((ENNReal.ofReal_toReal hwq.2.2.2.ne).symm ▸ ENNReal.ofReal_le_ofReal (le_max_right _ _))
  obtain ⟨hm_sand, hR_fin, hR_ratio, hR_int⟩ :=
    rf_maximal_sandwich hp hp2 hq1 hw_meas hw_osc hwq hB_dyad
  have hball_prod :
      MeasurableSet {p : ℝ × ℂ | p.2 ∈ (fun _ : ℝ ↦ ball (0 : ℂ) 1) p.1} :=
    isOpen_ball.measurableSet.preimage measurable_snd
  have hR_meas : Measurable (Function.uncurry (fun α ↦ rfSeries α (ball (0 : ℂ) 1) p q w)) :=
    measurable_rfSeries_prod (Ω := fun _ ↦ ball (0 : ℂ) 1) (w := fun _ ↦ w)
      hball_prod p q (hw_meas.comp measurable_snd)
  exact exists_b1_factorization_from_rf_sandwich (B_op := rfConstReal p q B) hp hq1
    hw_osc.1 (one_le_rfConstReal p q B) hw_meas hw_fin
    (fun α ↦ rfSeries α (ball (0 : ℂ) 1) p q w) hR_meas hR_fin hR_ratio hR_int hm_sand

/-- **Continuous Coifman–Jones–Rubio de Francia factorization with BHO preservation**
(`\label{thm:continuous-bp-extension}`(ii)): for `1 < p`, every a.e. measurable weight
`w ∈ IsBekolleBonamiBp (ball 0 1) p` with `HasAEBddHypOscOn (ball 0 1) w` factors `diskArea`-a.e.
as `w = w₁ * w₂ ^ (1 - p)` with measurable `w₁, w₂ ∈ IsBekolleBonamiB1 (ball 0 1)` both
satisfying `HasBddHypOscOn (ball 0 1)`. -/
theorem IsBekolleBonamiBp.exists_b1_factorization {p : ℝ} {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hw : IsBekolleBonamiBp (ball (0 : ℂ) 1) p w)
    (hw_osc : HasAEBddHypOscOn (ball (0 : ℂ) 1) w) :
    ∃ w₁ w₂ : ℂ → ℝ≥0∞, Measurable w₁ ∧ Measurable w₂ ∧
      IsBekolleBonamiB1 (ball (0 : ℂ) 1) w₁ ∧ IsBekolleBonamiB1 (ball (0 : ℂ) 1) w₂ ∧
      HasBddHypOscOn (ball (0 : ℂ) 1) w₁ ∧ HasBddHypOscOn (ball (0 : ℂ) 1) w₂ ∧
      w =ᵐ[diskArea] fun z ↦ w₁ z * w₂ z ^ (1 - p) := by
  have hp : 1 < p := hw.1
  obtain ⟨L, hwL⟩ := hw_osc
  obtain ⟨w₀, hw₀_meas, hw₀_osc, hw₀_ae⟩ :=
    exists_measurable_hasBddHypOscOnWith_ae_eq hw_meas hwL
  have hw₀_Bp : IsBekolleBonamiBp (ball (0 : ℂ) 1) p w₀ :=
    hw.restrict_ball_of_ae_eq (by simpa [diskArea_restrict_ball] using hw₀_ae.symm)
  have hmem : ∀ᵐ z ∂diskArea, z ∈ ball (0 : ℂ) 1 :=
    diskArea_restrict_ball ▸ ae_mem_ball_diskArea_restrict (ball (0 : ℂ) 1)
  by_cases hp2 : p ≤ 2
  · obtain ⟨w₁, w₂, hm1, hm2, hb1, hb2, ho1, ho2, hfac⟩ :=
      exists_b1_factorization_eq_on_ball_of_measurable_le_two hp hp2 hw₀_meas hw₀_Bp hw₀_osc
    refine ⟨w₁, w₂, hm1, hm2, hb1, hb2, ho1, ho2, ?_⟩
    filter_upwards [hmem, hw₀_ae] with z hzb hzw; rw [← hzw, hfac z hzb]
  · have hp1 : 0 < p - 1 := sub_pos.mpr hp; let q : ℝ := p / (p - 1)
    have hq1 : 1 < q := (one_lt_div hp1).mpr (by linarith)
    have hq2 : q ≤ 2 := (div_le_iff₀ hp1).mpr (by linarith)
    let σ : ℂ → ℝ≥0∞ := fun z ↦ w₀ z ^ (-1 / (p - 1))
    have hσ_osc : HasBddHypOscOnWith (ball (0 : ℂ) 1) (0 + |(-1 / (p - 1))| * L) σ := by
      simpa using hasBddHypOscOnWith_mul_rpow (-1 / (p - 1))
        (hasBddHypOscOnWith_iff.mpr ⟨le_rfl, fun _ _ ↦ ⟨zero_lt_one, ENNReal.one_lt_top⟩,
          fun _ _ _ _ ↦ by simp⟩) hw₀_osc
    obtain ⟨u₁, u₂, hu1_m, hu2_m, hu1_B1, hu2_B1, hu1_o, hu2_o, hfac⟩ :=
      exists_b1_factorization_eq_on_ball_of_measurable_le_two hq1 hq2 (hw₀_meas.pow_const _)
        (hw₀_Bp.dual hw₀_meas.aemeasurable) hσ_osc
    refine ⟨u₂, u₁, hu2_m, hu1_m, hu2_B1, hu1_B1, hu2_o, hu1_o, ?_⟩
    filter_upwards [hmem, hw₀_ae] with z hzb hzw
    obtain ⟨_, h1_fin⟩ := hu1_o; obtain ⟨_, h2_fin⟩ := hu2_o
    have hu1z := h1_fin.2.1 z ⟨hzb, hzb⟩; have hu2z := h2_fin.2.1 z ⟨hzb, hzb⟩
    rw [← hzw]
    calc w₀ z = (σ z) ^ (-(p - 1)) := by
          dsimp [σ]; rw [← ENNReal.rpow_mul, show (-1 / (p - 1)) * -(p - 1) = 1 by field_simp,
            ENNReal.rpow_one]
      _ = u₁ z ^ (-(p - 1)) * (u₂ z ^ (1 - q)) ^ (-(p - 1)) := by
          rw [show σ z = w₀ z ^ (-1 / (p - 1)) from rfl, hfac z hzb,
            ENNReal.mul_rpow_of_ne_zero hu1z.1.ne' (ENNReal.rpow_pos hu2z.1 hu2z.2.ne).ne']
      _ = u₂ z * u₁ z ^ (1 - p) := by
          rw [← ENNReal.rpow_mul, show (1 - q) * -(p - 1) = 1 by dsimp [q]; field_simp; ring,
            ENNReal.rpow_one, show -(p - 1) = 1 - p by ring, mul_comm]

/-- **Pointwise continuous factorization** (`\label{cor:fact}`): if
`w ∈ IsBekolleBonamiBp (ball 0 1) p` has pointwise `HasBddHypOscOn (ball 0 1) w` and is
`diskArea`-a.e. measurable, then `w` factors everywhere on `ball (0 : ℂ) 1` as
`w z = w₁ z * w₂ z ^ (1 - p)` with `w₁, w₂ ∈ IsBekolleBonamiB1 (ball 0 1)` both satisfying
`HasBddHypOscOn (ball 0 1)`. -/
theorem IsBekolleBonamiBp.exists_b1_factorization_eq_on_ball {p : ℝ} {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hw : IsBekolleBonamiBp (ball (0 : ℂ) 1) p w)
    (hw_osc : HasBddHypOscOn (ball (0 : ℂ) 1) w) :
    ∃ w₁ w₂ : ℂ → ℝ≥0∞, AEMeasurable w₁ diskArea ∧ Measurable w₂ ∧
      IsBekolleBonamiB1 (ball (0 : ℂ) 1) w₁ ∧ IsBekolleBonamiB1 (ball (0 : ℂ) 1) w₂ ∧
      HasBddHypOscOn (ball (0 : ℂ) 1) w₁ ∧ HasBddHypOscOn (ball (0 : ℂ) 1) w₂ ∧
      ∀ z ∈ ball (0 : ℂ) 1, w z = w₁ z * w₂ z ^ (1 - p) := by
  obtain ⟨L, hwL⟩ := hw_osc
  obtain ⟨w₁₀, w₂, _, hw₂_m, hw₁₀_B1, hw₂_B1,
      ⟨L₁₀, hw₁₀_o⟩, ⟨L₂, hw₂_o⟩, hfac_ae⟩ :=
    IsBekolleBonamiBp.exists_b1_factorization hw_meas hw
      ⟨L, hwL.hasAEBddHypOscOnWith isOpen_ball.measurableSet⟩
  have hw_ae_osc := hasBddHypOscOnWith_mul_rpow (1 - p) hw₁₀_o hw₂_o
  let L_max : ℝ := max L (L₁₀ + |1 - p| * L₂)
  have hrelax : ∀ {L' : ℝ} {g : ℂ → ℝ≥0∞}, L' ≤ L_max →
      HasBddHypOscOnWith (ball (0 : ℂ) 1) L' g →
        HasBddHypOscOnWith (ball (0 : ℂ) 1) L_max g :=
    fun hL hg ↦ ⟨hg.1.trans hL, hg.2.1, fun z hz ζ hζ ↦ (hg.2.2 z hz ζ hζ).trans
      (mul_le_mul_of_nonneg_right hL (by linarith [TauCeti.hyperbolicDist_nonneg z ζ]))⟩
  have hsand := pointwise_sandwich_of_ae_eq_hasBddHypOscOnWith
    (hrelax (le_max_right _ _) hw_ae_osc) (hrelax (le_max_left _ _) hwL) hfac_ae
  obtain ⟨hw₁_B1, hw₁_o, hw₁_fac⟩ := isBekolleBonamiB1_and_hasBddHypOscOn_of_sandwich
    (Real.exp_pos (-4 * L_max))
    (Real.exp_le_exp.mpr (by linarith [hwL.1.trans (le_max_left _ (L₁₀ + |1 - p| * L₂))]))
    hw₁₀_B1 hw₁₀_o
    (fun z hz ↦ hw₂_o.2.1 z ⟨hz, hz⟩) (fun z hz ↦ hwL.2.1 z ⟨hz, hz⟩) hsand
  classical
  let w₁ : ℂ → ℝ≥0∞ :=
    fun z ↦ if z ∈ ball (0 : ℂ) 1 then w z * w₂ z ^ (p - 1) else 1
  exact ⟨w₁, w₂, (AEMeasurable.mul hw_meas (hw₂_m.pow_const (p - 1)).aemeasurable).congr
      ((diskArea_restrict_ball ▸ ae_mem_ball_diskArea_restrict (ball (0 : ℂ) 1)).mono
        fun z hz ↦ by simp only [w₁, hz, ↓reduceIte, Pi.mul_apply]),
    hw₂_m, hw₁_B1, hw₂_B1, hw₁_o, ⟨L₂, hw₂_o⟩, hw₁_fac⟩

/-! ### 4. Factorization equivalence and non-vacuity / negative witnesses -/

/-- **Continuous Coifman–Jones–Rubio de Francia factorization equivalence**
(`\label{thm:continuous-bp-extension}`(ii)): for `1 < p` and any `diskArea`-a.e. measurable weight
`w` with `HasAEBddHypOscOn (ball 0 1) w`, `w ∈ IsBekolleBonamiBp (ball 0 1) p` if and only if
there exist measurable `w₁, w₂ ∈ IsBekolleBonamiB1 (ball 0 1)` with
`HasBddHypOscOn (ball 0 1)` such that `w = w₁ * w₂ ^ (1 - p)` `diskArea`-almost everywhere. -/
theorem isBekolleBonamiBp_factorization_iff {p : ℝ} (hp : 1 < p) {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w diskArea) (hw_osc : HasAEBddHypOscOn (ball (0 : ℂ) 1) w) :
    IsBekolleBonamiBp (ball (0 : ℂ) 1) p w ↔
      ∃ w₁ w₂ : ℂ → ℝ≥0∞, Measurable w₁ ∧ Measurable w₂ ∧
        IsBekolleBonamiB1 (ball (0 : ℂ) 1) w₁ ∧ IsBekolleBonamiB1 (ball (0 : ℂ) 1) w₂ ∧
        HasBddHypOscOn (ball (0 : ℂ) 1) w₁ ∧ HasBddHypOscOn (ball (0 : ℂ) 1) w₂ ∧
        w =ᵐ[diskArea] fun z ↦ w₁ z * w₂ z ^ (1 - p) :=
  ⟨fun hw ↦ IsBekolleBonamiBp.exists_b1_factorization hw_meas hw hw_osc,
    fun ⟨_, _, hw1_m, hw2_m, hw1_B1, hw2_B1, _, _, hfac⟩ ↦
      isBekolleBonamiBp_of_factorization hp hw1_B1 hw2_B1
        (hw1_m.aemeasurable.mono_measure Measure.restrict_le_self)
        (hw2_m.aemeasurable.mono_measure Measure.restrict_le_self)
        (by simpa [diskArea_restrict_ball] using hfac)⟩

/-- Positive non-vacuity witness: the constant weight `1` satisfies the continuous factorization
theorem for every `1 < p` with factors `w₁ = 1` and `w₂ = 1`. -/
theorem isBekolleBonamiBp_factorization_const_one {p : ℝ} (hp : 1 < p) :
    IsBekolleBonamiBp (ball (0 : ℂ) 1) p (fun _ ↦ 1) ∧
      IsBekolleBonamiB1 (ball (0 : ℂ) 1) (fun _ ↦ 1) ∧
      HasBddHypOscOn (ball (0 : ℂ) 1) (fun _ ↦ 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        (1 : ℝ≥0∞) = (1 : ℝ≥0∞) * (1 : ℝ≥0∞) ^ (1 - p) :=
  ⟨(isBekolleBonami_of_one_lt_iff hp).mp (isBekolleBonami_const_one (ball (0 : ℂ) 1) hp.le),
    isBekolleBonami_one_iff.mp (isBekolleBonami_const_one (ball (0 : ℂ) 1) le_rfl),
    hasBddHypOscOn_const_one (ball (0 : ℂ) 1), fun _ _ ↦ by simp⟩

/-- Negative non-tautology witness: the radial super-exponential weight
`z ↦ ENNReal.ofReal (Real.exp ((1 - ‖z‖) ^ (-2 : ℤ)))` does not admit a pointwise
bounded-hyperbolic-oscillation factorization `w₁ * w₂ ^ (1 - p)` on `ball 0 1`. -/
theorem not_exists_b1_factorization_exp_inv_sq {p : ℝ} :
    ¬ ∃ w₁ w₂ : ℂ → ℝ≥0∞,
        HasBddHypOscOn (ball (0 : ℂ) 1) w₁ ∧ HasBddHypOscOn (ball (0 : ℂ) 1) w₂ ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          ENNReal.ofReal (Real.exp ((1 - ‖z‖) ^ (-2 : ℤ))) = w₁ z * w₂ z ^ (1 - p) := by
  rintro ⟨w₁, w₂, ⟨L₁, hL1⟩, ⟨L₂, hL2⟩, hfac⟩
  have hprod := hasBddHypOscOnWith_mul_rpow (1 - p) hL1 hL2
  refine not_hasBddHypOscOn_exp_inv_sq ⟨L₁ + |1 - p| * L₂, hprod.1,
    fun _ _ ↦ ⟨ENNReal.ofReal_pos.mpr (Real.exp_pos _), ENNReal.ofReal_lt_top⟩,
    fun z hz ζ hζ ↦ ?_⟩
  simpa only [hfac z hz.1, hfac ζ hζ.1] using hprod.2.2 z hz ζ hζ

end PaperLib.Analysis.Complex.BekolleBonami
