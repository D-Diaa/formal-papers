/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.AsymmetryBounds
public import PaperLib.Analysis.Sobolev.HalfSpaceCalibration
public import PaperLib.Analysis.Sobolev.NestedBallDrift

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.MutuallySingular
import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Single-Shell Half-Space Calibration Center-Drift Estimate

This module combines the half-space Sobolev coarea flux inequality, the shifted-ball half-space
volume imbalance bound, and the quartic radial calibration flux stability bounds to control
near-optimal ball center drift across a level-set shell `(t₁, t₂) ⊆ (0, ∞)`
(`\label{lem:sd-shell-drift}`).

## Main definitions

* `PaperLib.Analysis.Sobolev.halfSpaceShellConst`: dimensional constant in the single-shell
  center-drift estimate.

## Main results

* `PaperLib.Analysis.Sobolev.halfSpaceShellConst_pos`
* `PaperLib.Analysis.Sobolev.exists_ball_near_fraenkelAsymmetry`
* `PaperLib.Analysis.Sobolev.norm_sub_optimal_ball_shell_le`
-/

public section

noncomputable section

namespace PaperLib.Analysis.Sobolev

open Bornology Filter MeasureTheory Metric Module PaperLib.Geometry.MeasureTheory Set TauCeti
  TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Pointwise symmDiff

private lemma schwarzSymm_eq_canonical {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ₂ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))} {f₂ : Fact ((1 : ℝ≥0∞) ≤ 2)}
    {p₂ : (1 : ℝ≥0∞) < 2} {q₂ : (2 : ℝ≥0∞) ≠ ∞} (u : W1p0 volume Ω 2)
    (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) 2)
    (huStar : uStar = @W1p0.schwarzSymmetrization _ _ _ _ _ _ volume _ Ω 2 f₂ hΩ₂ p₂ q₂ u)
    (hΩ₁ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (f₁ : Fact ((1 : ℝ≥0∞) ≤ 2))
    (p₁ : (1 : ℝ≥0∞) < 2) (q₁ : (2 : ℝ≥0∞) ≠ ∞) :
    @W1p0.schwarzSymmetrization _ _ _ _ _ _ volume _ Ω 2 f₁ hΩ₁ p₁ q₁ u = uStar := by
  rw [Subsingleton.elim hΩ₁ hΩ₂, Subsingleton.elim f₁ f₂, Subsingleton.elim p₁ p₂,
    Subsingleton.elim q₁ q₂, huStar]

private lemma exists_measurable_ae_value_w1p0 {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p0 volume Ω 2) : ∃ v_mk : EuclideanSpace ℝ (Fin n) → ℝ, Measurable v_mk ∧
      W1p.value (u : W1p volume Ω 2)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] v_mk := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hm := (Lp.aestronglyMeasurable (W1p.value (u : W1p volume Ω 2))).aemeasurable
  exact ⟨hm.mk _, hm.measurable_mk, hm.ae_eq_mk⟩

private def shellHalfAuxConst (n : ℕ) : ℝ :=
  calHalfConst n * (3 + nestedBallDriftConst n * (4 : ℝ) ^ ((2 : ℝ) / ((n : ℝ) + 1))) +
    2 * calDivBound n

private lemma shellHalfAuxConst_pos (n : ℕ) : 0 < shellHalfAuxConst n := by
  unfold shellHalfAuxConst
  have := calHalfConst_pos n; have := nestedBallDriftConst_pos n; have := calDivBound_pos n
  positivity

private def shellFullAuxConst (n : ℕ) : ℝ :=
  2 * (calShiftConst n *
      (9 + 2 * (nestedBallDriftConst n * (4 : ℝ) ^ ((2 : ℝ) / ((n : ℝ) + 1))) ^ 2) +
    calDivBound n) + 8 * shellHalfAuxConst n ^ 2 + 2

private lemma shellFullAuxConst_pos (n : ℕ) : 0 < shellFullAuxConst n := by
  unfold shellFullAuxConst; have := calShiftConst_pos n; have := nestedBallDriftConst_pos n
  have := calDivBound_pos n; have := shellHalfAuxConst_pos n; positivity

/-- Dimensional constant `C_n^shell > 0` in `norm_sub_optimal_ball_shell_le`. -/
def halfSpaceShellConst (n : ℕ) : ℝ :=
  max (shellFullAuxConst n + 1)
    ((2 * halfSpaceSlabConst n)⁻¹ * max (2 * shellHalfAuxConst n) 4 + 1)

/-- `halfSpaceShellConst n` is strictly positive for `n ≥ 2`. -/
theorem halfSpaceShellConst_pos {n : ℕ} (_hn : 2 ≤ n) : 0 < halfSpaceShellConst n := by
  unfold halfSpaceShellConst
  exact (add_pos (shellFullAuxConst_pos n) one_pos).trans_le (le_max_left _ _)

/-- Existence of a ball achieving Fraenkel asymmetry up to any prescribed `ε_opt > 0`. -/
theorem exists_ball_near_fraenkelAsymmetry {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (h0 : volume U ≠ 0) (hfin : volume U ≠ ∞)
    {ε_opt : ℝ} (hε : 0 < ε_opt) :
    ∃ x : EuclideanSpace ℝ (Fin n),
      volume.real (U ∆ ball x (symmetrizedRadius volume U)) ≤
        (fraenkelAsymmetry volume U + ε_opt) * volume.real U := by
  by_contra! hgt
  have hpos : 0 < volume.real U := ENNReal.toReal_pos h0 hfin
  have hge : fraenkelAsymmetry volume U + ε_opt ≤ fraenkelAsymmetry volume U := by
    rw [le_fraenkelAsymmetry_iff h0 hfin]
    exact fun x ↦ (le_div_iff₀ hpos).2 (hgt x).le
  linarith

private lemma setIntegral_sqrt_mul_sqrt_le {I : Set ℝ} {f g : ℝ → ℝ}
    (hf_int : IntegrableOn f I volume) (hg_int : IntegrableOn g I volume)
    (hf_nn : ∀ᵐ t ∂volume.restrict I, 0 ≤ f t) (hg_nn : ∀ᵐ t ∂volume.restrict I, 0 ≤ g t) :
    IntegrableOn (fun t ↦ Real.sqrt (f t) * Real.sqrt (g t)) I volume ∧
      ∫ t in I, Real.sqrt (f t) * Real.sqrt (g t) ≤
        Real.sqrt (∫ t in I, f t) * Real.sqrt (∫ t in I, g t) := by
  have hfm := Real.continuous_sqrt.comp_aestronglyMeasurable hf_int.aestronglyMeasurable
  have hgm := Real.continuous_sqrt.comp_aestronglyMeasurable hg_int.aestronglyMeasurable
  let A := ∫ t in I, f t; let B := ∫ t in I, g t
  rcases eq_or_lt_of_le (integral_nonneg_of_ae hf_nn : 0 ≤ A) with hA0 | hA_pos
  · have hprod0 : (fun t ↦ Real.sqrt (f t) * Real.sqrt (g t)) =ᵐ[volume.restrict I] 0 :=
      ((integral_eq_zero_iff_of_nonneg_ae hf_nn hf_int).1 hA0.symm).mono fun t ht ↦ by
        dsimp only [Pi.zero_apply] at ht ⊢; rw [ht, Real.sqrt_zero, zero_mul]
    exact ⟨(integrable_zero _ _ _).congr hprod0.symm, (integral_eq_zero_of_ae hprod0).trans_le
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))⟩
  · rcases eq_or_lt_of_le (integral_nonneg_of_ae hg_nn : 0 ≤ B) with hB0 | hB_pos
    · have hprod0 : (fun t ↦ Real.sqrt (f t) * Real.sqrt (g t)) =ᵐ[volume.restrict I] 0 :=
        ((integral_eq_zero_iff_of_nonneg_ae hg_nn hg_int).1 hB0.symm).mono fun t ht ↦ by
          dsimp only [Pi.zero_apply] at ht ⊢; rw [ht, Real.sqrt_zero, mul_zero]
      exact ⟨(integrable_zero _ _ _).congr hprod0.symm, (integral_eq_zero_of_ae hprod0).trans_le
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))⟩
    · have hsA : 0 < Real.sqrt A := Real.sqrt_pos.2 hA_pos
      have hsB : 0 < Real.sqrt B := Real.sqrt_pos.2 hB_pos
      let dom : ℝ → ℝ := fun t ↦
        (Real.sqrt B / (2 * Real.sqrt A)) * f t + (Real.sqrt A / (2 * Real.sqrt B)) * g t
      have hdom_int : IntegrableOn dom I volume := (hf_int.const_mul _).add (hg_int.const_mul _)
      have hae_le : ∀ᵐ t ∂volume.restrict I, Real.sqrt (f t) * Real.sqrt (g t) ≤ dom t := by
        filter_upwards [hf_nn, hg_nn] with t hft hgt; dsimp only [dom]
        have hmul : 2 * (Real.sqrt (f t) * Real.sqrt (g t)) * (Real.sqrt A * Real.sqrt B) ≤
            f t * B + g t * A := by
          nlinarith [Real.mul_self_sqrt hft, Real.mul_self_sqrt hgt, Real.mul_self_sqrt hA_pos.le,
            Real.mul_self_sqrt hB_pos.le,
            sq_nonneg (Real.sqrt (f t) * Real.sqrt B - Real.sqrt (g t) * Real.sqrt A)]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
          div_add_div _ _ (mul_pos zero_lt_two hsA).ne' (mul_pos zero_lt_two hsB).ne',
          le_div_iff₀ (mul_pos (mul_pos zero_lt_two hsA) (mul_pos zero_lt_two hsB))]
        nlinarith [Real.mul_self_sqrt hA_pos.le, Real.mul_self_sqrt hB_pos.le, hmul]
      have hint_prod : IntegrableOn (fun t ↦ Real.sqrt (f t) * Real.sqrt (g t)) I volume :=
        hdom_int.mono' (hfm.mul hgm) (hae_le.mono fun t ht ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]; exact ht)
      refine ⟨hint_prod, (integral_mono_ae hint_prod hdom_int hae_le).trans_eq ?_⟩
      dsimp only [dom]; rw [integral_add (hf_int.const_mul _) (hg_int.const_mul _),
        integral_const_mul, integral_const_mul]
      have halg : (Real.sqrt B / (2 * Real.sqrt A)) * (Real.sqrt A ^ 2) +
          (Real.sqrt A / (2 * Real.sqrt B)) * (Real.sqrt B ^ 2) =
          Real.sqrt A * Real.sqrt B := by field_simp [hsA.ne', hsB.ne']; ring
      rwa [Real.sq_sqrt hA_pos.le, Real.sq_sqrt hB_pos.le] at halg

private lemma halfSpace_titu_gap {Ap An dp dn : ℝ}
    (_hAp : 0 ≤ Ap) (_hAn : 0 ≤ An) (hdp : 0 ≤ dp) (hdn : 0 ≤ dn)
    (hzp : dp = 0 → Ap = 0) (hzn : dn = 0 → An = 0) (hd_pos : 0 < dp + dn) :
    4 * (Ap * dn - An * dp) ^ 2 / (dp + dn) ^ 3 ≤
      (Ap ^ 2 / dp + An ^ 2 / dn) - (Ap + An) ^ 2 / (dp + dn) := by
  rcases eq_or_lt_of_le hdp with rfl | hdp_pos
  · rw [hzp rfl]; simp
  · rcases eq_or_lt_of_le hdn with rfl | hdn_pos
    · rw [hzn rfl]; simp
    · have hprod : 0 < dp * dn * (dp + dn) := mul_pos (mul_pos hdp_pos hdn_pos) hd_pos
      have hrhs : (Ap ^ 2 / dp + An ^ 2 / dn) - (Ap + An) ^ 2 / (dp + dn) =
          (Ap * dn - An * dp) ^ 2 / (dp * dn * (dp + dn)) := by
        field_simp [hdp_pos.ne', hdn_pos.ne', hd_pos.ne']; ring
      rw [hrhs, div_le_div_iff₀ (pow_pos hd_pos 3) hprod]
      have hamgm : 4 * (dp * dn * (dp + dn)) ≤ (dp + dn) ^ 3 := by
        have hsq : 0 ≤ (dp - dn) ^ 2 * (dp + dn) := mul_nonneg (sq_nonneg _) hd_pos.le
        linarith
      calc 4 * (Ap * dn - An * dp) ^ 2 * (dp * dn * (dp + dn))
          = (Ap * dn - An * dp) ^ 2 * (4 * (dp * dn * (dp + dn))) := by ring
        _ ≤ (Ap * dn - An * dp) ^ 2 * (dp + dn) ^ 3 :=
            mul_le_mul_of_nonneg_left hamgm (sq_nonneg _)

private lemma halfSpace_increment_le_integral_add_singularPart {μw μpos μneg : ℝ → ℝ}
    (hanti_w : Antitone μw) (hanti_p : Antitone μpos) (hanti_n : Antitone μneg)
    (hcont_w : ∀ t, ContinuousWithinAt μw (Ici t) t)
    (hcont_p : ∀ t, ContinuousWithinAt μpos (Ici t) t)
    (hcont_n : ∀ t, ContinuousWithinAt μneg (Ici t) t)
    (hsum : ∀ t, μw t = μpos t + μneg t) {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂) :
    let hmono_w : Monotone (fun t ↦ -μw t) := fun _ _ h ↦ neg_le_neg (hanti_w h)
    let M_st : Measure ℝ := hmono_w.stieltjesFunction.measure
    IntegrableOn (fun t ↦ -deriv μw t) (Ioo t₁ t₂) volume ∧
      (μpos t₁ - μneg t₁) - (μpos t₂ - μneg t₂) ≤
        (∫ t in Ioo t₁ t₂, |(-deriv μpos t) - (-deriv μneg t)|) +
          (M_st.singularPart volume (Ioc t₁ t₂)).toReal := by
  intro hmono_w M_st
  have hmono_p : Monotone (fun t ↦ -μpos t) := fun _ _ h ↦ neg_le_neg (hanti_p h)
  have hmono_n : Monotone (fun t ↦ -μneg t) := fun _ _ h ↦ neg_le_neg (hanti_n h)
  let M_p : Measure ℝ := hmono_p.stieltjesFunction.measure
  let M_n : Measure ℝ := hmono_n.stieltjesFunction.measure
  have hst_eq : ∀ {μ : ℝ → ℝ} (ha : Antitone μ) (hc : ∀ t, ContinuousWithinAt μ (Ici t) t),
      let hm : Monotone (fun t ↦ -μ t) := fun _ _ h ↦ neg_le_neg (ha h)
      ⇑hm.stieltjesFunction = (fun t ↦ -μ t) ∧ ((fun t ↦ -deriv μ t) =ᵐ[volume]
        fun t ↦ (hm.stieltjesFunction.measure.rnDeriv volume t).toReal) := by
    intro μ ha hc hm
    have hs : ⇑hm.stieltjesFunction = fun t ↦ -μ t := funext fun t ↦ (hc t).neg.rightLim_eq
    refine ⟨hs, ?_⟩; filter_upwards [hm.stieltjesFunction.ae_hasDerivAt] with t ht
    have h1 : HasDerivAt (fun s ↦ -μ s)
        ((hm.stieltjesFunction.measure.rnDeriv volume t).toReal) t := by simpa only [hs] using ht
    rw [(by simpa only [neg_neg] using h1.fun_neg : HasDerivAt μ _ t).deriv, neg_neg]
  obtain ⟨hst_w, hrn_w_ae⟩ := hst_eq hanti_w hcont_w
  obtain ⟨hst_p, hrn_p_ae⟩ := hst_eq hanti_p hcont_p
  obtain ⟨hst_n, hrn_n_ae⟩ := hst_eq hanti_n hcont_n
  have hM_eq_sum : M_st = M_p + M_n := by
    refine Measure.ext_of_Ioc _ _ fun a b hab ↦ ?_
    rw [add_apply, hmono_w.stieltjesFunction.measure_Ioc, hmono_p.stieltjesFunction.measure_Ioc,
      hmono_n.stieltjesFunction.measure_Ioc, hst_w, hst_p, hst_n]; dsimp only
    rw [← ENNReal.ofReal_add (by linarith [hanti_p hab.le]) (by linarith [hanti_n hab.le]),
      hsum a, hsum b]; congr 1; ring
  let J : Set ℝ := Ioc t₁ t₂
  have hJ_fin_st : M_st J ≠ ∞ := by
    rw [hmono_w.stieltjesFunction.measure_Ioc, hst_w]; exact ENNReal.ofReal_ne_top
  have hJ_fin_p : M_p J ≠ ∞ := by
    rw [hmono_p.stieltjesFunction.measure_Ioc, hst_p]; exact ENNReal.ofReal_ne_top
  have hJ_fin_n : M_n J ≠ ∞ := by
    rw [hmono_n.stieltjesFunction.measure_Ioc, hst_n]; exact ENNReal.ofReal_ne_top
  have hMp_real : (M_p J).toReal = μpos t₁ - μpos t₂ := by
    rw [hmono_p.stieltjesFunction.measure_Ioc, hst_p,
      ENNReal.toReal_ofReal (by linarith [hanti_p ht₁₂])]; ring
  have hMn_real : (M_n J).toReal = μneg t₁ - μneg t₂ := by
    rw [hmono_n.stieltjesFunction.measure_Ioc, hst_n,
      ENNReal.toReal_ofReal (by linarith [hanti_n ht₁₂])]; ring
  have hsing_le : M_p.singularPart volume J ≤ M_st.singularPart volume J := by
    have hs_p := Measure.mutuallySingular_singularPart M_p volume
    let K : Set ℝ := J ∩ hs_p.nullSetᶜ
    have hp_K : M_p.singularPart volume J = M_p.singularPart volume K := by
      rw [← measure_inter_add_sdiff (μ := M_p.singularPart volume) J hs_p.measurableSet_nullSet,
        measure_mono_null inter_subset_right hs_p.measure_nullSet, zero_add]; rfl
    have hst_K : M_st K = M_st.singularPart volume K := by
      conv_lhs => rw [Measure.haveLebesgueDecomposition_add M_st volume]
      rw [add_apply, withDensity_absolutelyContinuous volume (M_st.rnDeriv volume)
        (measure_mono_null inter_subset_right hs_p.measure_compl_nullSet), add_zero]
    exact (hp_K.trans_le ((Measure.singularPart_le M_p volume K).trans
      (by rw [hM_eq_sum, add_apply]; exact le_self_add))).trans
      (hst_K.trans_le (measure_mono inter_subset_left))
  have hint_dw_Ioo : IntegrableOn (fun t ↦ -deriv μw t) (Ioo t₁ t₂) volume :=
    ((Measure.integrableOn_toReal_rnDeriv hJ_fin_st).congr_fun_ae
      (ae_restrict_of_ae hrn_w_ae.symm)).mono_set Ioo_subset_Ioc_self
  have hwd_eq : ∀ (M : Measure ℝ) [SigmaFinite M] {μ : ℝ → ℝ} (hfin : M J ≠ ∞)
      (hrn : (fun t ↦ -deriv μ t) =ᵐ[volume] fun t ↦ (M.rnDeriv volume t).toReal),
      IntegrableOn (fun t ↦ -deriv μ t) J volume ∧
        ((volume.withDensity (M.rnDeriv volume)) J).toReal = ∫ t in J, (-deriv μ t) := by
    intro M _ μ hfin hrn
    have hirn := Measure.integrableOn_toReal_rnDeriv (ν := volume) hfin
    refine ⟨hirn.congr_fun_ae (ae_restrict_of_ae hrn.symm), ?_⟩
    rw [integral_congr_ae (ae_restrict_of_ae hrn),
      ← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg),
      ofReal_integral_eq_lintegral_ofReal hirn (.of_forall fun _ ↦ ENNReal.toReal_nonneg),
      withDensity_apply _ measurableSet_Ioc]; congr 1
    exact setLIntegral_congr_fun_ae measurableSet_Ioc
      ((Measure.rnDeriv_ne_top M volume).mono fun _ hnt _ ↦ (ENNReal.ofReal_toReal hnt).symm)
  obtain ⟨hint_dp, hwd_p⟩ := hwd_eq M_p hJ_fin_p hrn_p_ae
  obtain ⟨hint_dn, hwd_n⟩ := hwd_eq M_n hJ_fin_n hrn_n_ae
  have hMp_decomp : (M_p J).toReal =
      (M_p.singularPart volume J).toReal + ∫ t in J, (-deriv μpos t) := by
    conv_lhs => rw [Measure.haveLebesgueDecomposition_add M_p volume]
    rw [add_apply, ENNReal.toReal_add
      (ne_top_of_le_ne_top hJ_fin_p (Measure.singularPart_le M_p volume J))
      (ne_top_of_le_ne_top hJ_fin_p (Measure.withDensity_rnDeriv_le M_p volume J)), hwd_p]
  have hMn_ge : ∫ t in J, (-deriv μneg t) ≤ (M_n J).toReal :=
    hwd_n ▸ ENNReal.toReal_mono hJ_fin_n (Measure.withDensity_rnDeriv_le M_n volume J)
  have hdiff_int : (∫ t in J, (-deriv μpos t)) - (∫ t in J, (-deriv μneg t)) ≤
      ∫ t in Ioo t₁ t₂, |(-deriv μpos t) - (-deriv μneg t)| := by
    rw [← integral_sub hint_dp hint_dn, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact (le_abs_self _).trans abs_integral_le_integral_abs
  have hsing_real : (M_p.singularPart volume J).toReal ≤ (M_st.singularPart volume J).toReal :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top hJ_fin_st (Measure.singularPart_le M_st volume J))
      hsing_le
  exact ⟨hint_dw_Ioo, by linarith⟩

private lemma abs_halfSpace_diff_le_symmDiff {n : ℕ} {U B : Set (EuclideanSpace ℝ (Fin n))}
    (hUm : NullMeasurableSet U volume) (hBm : NullMeasurableSet B volume)
    (hU_fin : volume U ≠ ∞) (hB_fin : volume B ≠ ∞) (xStar e : EuclideanSpace ℝ (Fin n)) :
    let Hpos := {x : EuclideanSpace ℝ (Fin n) | 0 < ⟪x - xStar, e⟫_ℝ}
    let Hneg := {x : EuclideanSpace ℝ (Fin n) | ⟪x - xStar, e⟫_ℝ < 0}
    |(volume.real (U ∩ Hpos) - volume.real (U ∩ Hneg)) -
        (volume.real (B ∩ Hpos) - volume.real (B ∩ Hneg))| ≤ volume.real (U ∆ B) := by
  intro Hpos Hneg
  classical
  have hm_Hn : MeasurableSet Hneg := (isOpen_lt
    ((continuous_id.sub continuous_const).inner continuous_const) continuous_const).measurableSet
  have hdisj : Disjoint Hpos Hneg := Set.disjoint_left.2 fun x h1 h2 ↦ by
    have hp : 0 < ⟪x - xStar, e⟫_ℝ := h1; have hn : ⟪x - xStar, e⟫_ℝ < 0 := h2; linarith
  have hSD_fin : volume (U ∆ B) ≠ ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hU_fin, hB_fin⟩)
    ((measure_mono symmDiff_subset_union).trans (measure_union_le _ _))
  have hside : ∀ H : Set (EuclideanSpace ℝ (Fin n)),
      |volume.real (U ∩ H) - volume.real (B ∩ H)| ≤ volume.real ((U ∆ B) ∩ H) := fun H ↦ by
    have hle : ∀ {X Y : Set (EuclideanSpace ℝ (Fin n))}, volume Y ≠ ∞ → volume (X ∆ Y) ≠ ∞ →
        volume.real (X ∩ H) ≤ volume.real (Y ∩ H) + volume.real ((X ∆ Y) ∩ H) :=
      fun {X Y} hYf hSDf ↦ by
        have hsub : X ∩ H ⊆ (Y ∩ H) ∪ ((X ∆ Y) ∩ H) := fun x ⟨hxX, hxH⟩ ↦
          if hxY : x ∈ Y then Or.inl ⟨hxY, hxH⟩ else Or.inr ⟨Or.inl ⟨hxX, hxY⟩, hxH⟩
        exact (measureReal_mono hsub (ne_top_of_le_ne_top (ENNReal.add_ne_top.2
          ⟨measure_ne_top_of_subset inter_subset_left hYf,
            measure_ne_top_of_subset inter_subset_left hSDf⟩) (measure_union_le _ _))).trans
          (measureReal_union_le _ _)
    have h2 := hle hU_fin (symmDiff_comm U B ▸ hSD_fin)
    rw [symmDiff_comm B U] at h2
    rw [abs_le]; exact ⟨by linarith [hle hB_fin hSD_fin, h2], by linarith [hle hB_fin hSD_fin, h2]⟩
  have htri : |(volume.real (U ∩ Hpos) - volume.real (U ∩ Hneg)) -
        (volume.real (B ∩ Hpos) - volume.real (B ∩ Hneg))| ≤
      volume.real ((U ∆ B) ∩ Hpos) + volume.real ((U ∆ B) ∩ Hneg) := by
    rw [show (volume.real (U ∩ Hpos) - volume.real (U ∩ Hneg)) -
        (volume.real (B ∩ Hpos) - volume.real (B ∩ Hneg)) =
      (volume.real (U ∩ Hpos) - volume.real (B ∩ Hpos)) -
        (volume.real (U ∩ Hneg) - volume.real (B ∩ Hneg)) by ring]
    exact (abs_sub _ _).trans (add_le_add (hside Hpos) (hside Hneg))
  have hunion_eq : volume.real (((U ∆ B) ∩ Hpos) ∪ ((U ∆ B) ∩ Hneg)) =
      volume.real ((U ∆ B) ∩ Hpos) + volume.real ((U ∆ B) ∩ Hneg) := by
    rw [measureReal_def, measure_union₀ ((hUm.symmDiff hBm).inter hm_Hn.nullMeasurableSet)
        (hdisj.mono inter_subset_right inter_subset_right).aedisjoint,
      ENNReal.toReal_add (measure_ne_top_of_subset inter_subset_left hSD_fin)
        (measure_ne_top_of_subset inter_subset_left hSD_fin), ← measureReal_def, ← measureReal_def]
  exact htri.trans (hunion_eq.symm.trans_le
    (measureReal_mono (union_subset inter_subset_left inter_subset_left) hSD_fin))

private lemma abs_setIntegral_calDiv_inter_sub_le {n : ℕ}
    {U_mk H : Set (EuclideanSpace ℝ (Fin n))}
    (hm_U : MeasurableSet U_mk) (hm_H : MeasurableSet H) (hU_fin : volume U_mk ≠ ∞)
    (xStar x_t : EuclideanSpace ℝ (Fin n)) {ρStar ρ : ℝ} (hρStar : 0 < ρStar) :
    |(∫ x in U_mk ∩ H, calDiv xStar ρStar x) - (∫ x in ball x_t ρ ∩ H, calDiv xStar ρStar x)| ≤
      (calDivBound n / ρStar) * volume.real (U_mk ∆ ball x_t ρ) := by
  let A := U_mk ∩ H; let B := ball x_t ρ ∩ H
  have hmA : MeasurableSet A := hm_U.inter hm_H
  have hmB : MeasurableSet B := measurableSet_ball.inter hm_H
  have hint_f : Integrable (calDiv xStar ρStar) volume := integrable_calDiv xStar hρStar
  rw [← integral_indicator hmA, ← integral_indicator hmB,
    ← integral_sub (hint_f.indicator hmA) (hint_f.indicator hmB)]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      |A.indicator (calDiv xStar ρStar) x - B.indicator (calDiv xStar ρStar) x| ≤
        (A ∆ B).indicator (fun _ ↦ calDivBound n / ρStar) x := fun x ↦ by
    have hb := abs_calDiv_le xStar hρStar x
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
    · have hn : x ∉ A ∆ B := by simp [Set.mem_symmDiff, hxA, hxB]
      simp [indicator_of_mem hxA, indicator_of_mem hxB, indicator_of_notMem hn]
    · have hm : x ∈ A ∆ B := Or.inl ⟨hxA, hxB⟩
      simpa [indicator_of_mem hxA, indicator_of_notMem hxB, indicator_of_mem hm] using hb
    · have hm : x ∈ A ∆ B := Or.inr ⟨hxB, hxA⟩
      simpa [indicator_of_notMem hxA, indicator_of_mem hxB, indicator_of_mem hm] using hb
    · have hn : x ∉ A ∆ B := by simp [Set.mem_symmDiff, hxA, hxB]
      simp [indicator_of_notMem hxA, indicator_of_notMem hxB, indicator_of_notMem hn]
  have hsd_sub : A ∆ B ⊆ U_mk ∆ ball x_t ρ := fun x hx ↦ by
    rcases hx with ⟨⟨h1, hH⟩, h2⟩ | ⟨⟨h1, hH⟩, h2⟩
    · exact Or.inl ⟨h1, fun hb ↦ h2 ⟨hb, hH⟩⟩
    · exact Or.inr ⟨h1, fun hu ↦ h2 ⟨hu, hH⟩⟩
  have hUB_fin : volume (U_mk ∆ ball x_t ρ) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hU_fin, measure_ball_lt_top.ne⟩)
      ((measure_mono symmDiff_subset_union).trans (measure_union_le _ _))
  have hAB_fin : volume (A ∆ B) ≠ ∞ := measure_ne_top_of_subset hsd_sub hUB_fin
  have hmAB : MeasurableSet (A ∆ B) := hmA.symmDiff hmB
  have hint_rhs : Integrable ((A ∆ B).indicator
      fun _ : EuclideanSpace ℝ (Fin n) ↦ calDivBound n / ρStar) volume :=
    (integrableOn_const hAB_fin).integrable_indicator hmAB
  refine (abs_integral_le_integral_abs.trans
    (integral_mono ((hint_f.indicator hmA).sub (hint_f.indicator hmB)).abs hint_rhs hpt)).trans ?_
  rw [integral_indicator hmAB, setIntegral_const, smul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (measureReal_mono hsd_sub hUB_fin)
    (div_nonneg (calDivBound_pos n).le hρStar.le)

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev unitVol (n : ℕ) : ℝ := volume.real (ball (0 : Euc n) 1)

private lemma good_level_full_flux_gap {n : ℕ} (hn : 2 ≤ n) {U_mk : Set (Euc n)}
    (hm_U : MeasurableSet U_mk) (hU_fin : volume U_mk ≠ ∞) (xStar x_t e : Euc n) (he : ‖e‖ = 1)
    {ρStar ρ ε_step β η ε_opt : ℝ} (hρStar : 0 < ρStar) (hρ_pos : 0 < ρ) (hβ_pos : 0 < β)
    (hη_pos : 0 < η) (hε_eta : ε_opt ≤ η / 2)
    (hx_t_eq : xStar + ρStar • (ρStar⁻¹ • (x_t - xStar)) = x_t)
    (hR_sub_le : |ρ / ρStar - 1| ≤ ε_step) (hR_quarter : |ρ / ρStar - 1| ≤ 1 / 4)
    (hw_le : ‖ρStar⁻¹ • (x_t - xStar)‖ ≤
      2 * ε_step + nestedBallDriftConst n * (4 * β) ^ ((2 : ℝ) / ((n : ℝ) + 1)))
    (hw_quarter : ‖ρStar⁻¹ • (x_t - xStar)‖ ≤ 1 / 4)
    (hsd_err : (calDivBound n / ρStar) * volume.real (U_mk ∆ ball x_t ρ) ≤
      calDivBound n * (fraenkelAsymmetry volume U_mk + ε_opt) *
        ((n : ℝ) * unitVol n * ρ ^ (n - 1))) :
    let Hpos := {x : Euc n | 0 < ⟪x - xStar, e⟫_ℝ}; let Hneg := {x : Euc n | ⟪x - xStar, e⟫_ℝ < 0}
    let apos := ∫ x in U_mk ∩ Hpos, calDiv xStar ρStar x
    let aneg := ∫ x in U_mk ∩ Hneg, calDiv xStar ρStar x
    let Ap := max apos 0; let An := max aneg 0; let Ps_t := (n : ℝ) * unitVol n * ρ ^ (n - 1)
    let α_t := fraenkelAsymmetry volume U_mk
    Ps_t ^ 2 - (Ap + An) ^ 2 ≤
      shellFullAuxConst n * (ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + η) * Ps_t ^ 2 +
        shellFullAuxConst n * η⁻¹ * (Ps_t ^ 2 * α_t ^ 2) := by
  intro Hpos Hneg apos aneg Ap An Ps_t α_t
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hω_pos : 0 < unitVol n :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hPs_pos : 0 < Ps_t := by
    have : (0 : ℝ) < n := Nat.cast_pos.2 (by omega); dsimp only [Ps_t]; positivity
  let w_sh : Euc n := ρStar⁻¹ • (x_t - xStar)
  have hm_Hn : MeasurableSet Hneg := (isOpen_lt
    ((continuous_id.sub continuous_const).inner continuous_const) continuous_const).measurableSet
  have hHzero_null : volume {x : Euc n | ⟪x - xStar, e⟫_ℝ = 0} = 0 := by
    have hm0 : MeasurableSet {y : Euc n | ⟪y, e⟫_ℝ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const |>.measurableSet
    have hpre : {x : Euc n | ⟪x - xStar, e⟫_ℝ = 0} =
        (· - xStar) ⁻¹' {y : Euc n | ⟪y, e⟫_ℝ = 0} := rfl
    rw [hpre, (measurePreserving_sub_right volume xStar).measure_preimage hm0.nullMeasurableSet]
    exact volume_hyperplane_ortho_eq_zero he
  have hdisj_H : Disjoint Hpos Hneg := Set.disjoint_left.2 fun x h1 h2 ↦ by
    have hp : 0 < ⟪x - xStar, e⟫_ℝ := h1; have hn : ⟪x - xStar, e⟫_ℝ < 0 := h2; linarith
  have hsum_a : apos + aneg = ∫ x in U_mk, calDiv xStar ρStar x := by
    have hae_u : (U_mk ∩ Hpos) ∪ (U_mk ∩ Hneg) =ᵐ[volume] U_mk := by
      refine ae_eq_set.2 ⟨measure_mono_null (fun x ⟨hx, hnot⟩ ↦
          False.elim (hnot (hx.elim And.left And.left))) measure_empty,
        measure_mono_null (fun x ⟨hxU, hnot⟩ ↦ ?_) hHzero_null⟩
      change ⟪x - xStar, e⟫_ℝ = 0
      rcases lt_trichotomy ⟪x - xStar, e⟫_ℝ 0 with hlt | heq0 | hgt
      · exact False.elim (hnot (Or.inr ⟨hxU, hlt⟩))
      · exact heq0
      · exact False.elim (hnot (Or.inl ⟨hxU, hgt⟩))
    have hint_cd := integrable_calDiv xStar hρStar
    rw [← setIntegral_congr_set hae_u, setIntegral_union
      (hdisj_H.mono inter_subset_right inter_subset_right) (hm_U.inter hm_Hn)
      hint_cd.integrableOn hint_cd.integrableOn]
  have hb_full := abs_setIntegral_calDiv_ball_sub_le hn xStar w_sh hρStar hρ_pos
    hR_quarter hw_quarter
  rw [hx_t_eq] at hb_full
  have hu_full : |(∫ x in U_mk, calDiv xStar ρStar x) -
        (∫ x in ball x_t ρ, calDiv xStar ρStar x)| ≤
      calDivBound n * (α_t + ε_opt) * Ps_t := by
    simpa only [inter_univ] using
      (abs_setIntegral_calDiv_inter_sub_le hm_U MeasurableSet.univ hU_fin xStar x_t hρStar).trans
        hsd_err
  have htri : Ps_t - (apos + aneg) ≤ calDivBound n * (α_t + ε_opt) * Ps_t +
      calShiftConst n * ((ρ / ρStar - 1) ^ 2 + ‖w_sh‖ ^ 2) * Ps_t := by
    rw [hsum_a]
    linarith [neg_abs_le ((∫ x in U_mk, calDiv xStar ρStar x) -
      (∫ x in ball x_t ρ, calDiv xStar ρStar x)),
      neg_abs_le ((∫ x in ball x_t ρ, calDiv xStar ρStar x) - Ps_t)]
  have hyoung : α_t + ε_opt ≤ η + η⁻¹ * α_t ^ 2 := by
    have hsq : 0 ≤ (η - 2 * α_t) ^ 2 / (4 * η) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : η / 4 + η⁻¹ * α_t ^ 2 - α_t = (η - 2 * α_t) ^ 2 / (4 * η) := by
      field_simp [hη_pos.ne']; ring
    linarith
  have h4_split : (4 * β) ^ ((2 : ℝ) / ((n : ℝ) + 1)) =
      (4 : ℝ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) * β ^ ((2 : ℝ) / ((n : ℝ) + 1)) :=
    Real.mul_rpow (by norm_num) hβ_pos.le
  have hβ_sq : (β ^ ((2 : ℝ) / ((n : ℝ) + 1))) ^ 2 = β ^ ((4 : ℝ) / ((n : ℝ) + 1)) := by
    rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hβ_pos.le]; congr 1; ring
  have hw_sq : (ρ / ρStar - 1) ^ 2 + ‖w_sh‖ ^ 2 ≤
      (9 + 2 * (nestedBallDriftConst n * (4 : ℝ) ^ ((2 : ℝ) / ((n : ℝ) + 1))) ^ 2) *
        (ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + η) := by
    have hR_sq : (ρ / ρStar - 1) ^ 2 ≤ ε_step ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hR_sub_le 2
    have hw_le' : ‖w_sh‖ ≤
        2 * ε_step + nestedBallDriftConst n * ((4 : ℝ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) *
          β ^ ((2 : ℝ) / ((n : ℝ) + 1))) := by rwa [← h4_split]
    let K := nestedBallDriftConst n * (4 : ℝ) ^ ((2 : ℝ) / ((n : ℝ) + 1))
    let Bpow := β ^ ((2 : ℝ) / ((n : ℝ) + 1))
    have hw2 : ‖w_sh‖ ^ 2 ≤ 8 * ε_step ^ 2 + 2 * K ^ 2 * Bpow ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg w_sh) hw_le' 2).trans (by
        linarith only [sq_nonneg (2 * ε_step - K * Bpow), show (2 * ε_step + K * Bpow) ^ 2 +
          (2 * ε_step - K * Bpow) ^ 2 = 8 * ε_step ^ 2 + 2 * K ^ 2 * Bpow ^ 2 by ring])
    dsimp only [Bpow] at hw2; rw [hβ_sq] at hw2
    have hK0 : 0 ≤ K ^ 2 := sq_nonneg K
    have hB0 : 0 ≤ β ^ ((4 : ℝ) / ((n : ℝ) + 1)) := by positivity
    linarith only [hR_sq, hw2, mul_nonneg hK0 (sq_nonneg ε_step), mul_nonneg hK0 hη_pos.le,
      hB0, hη_pos, show (9 + 2 * K ^ 2) * (ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + η) =
        9 * ε_step ^ 2 + 9 * β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + 9 * η + 2 * K ^ 2 * ε_step ^ 2 +
          2 * K ^ 2 * β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + 2 * K ^ 2 * η by ring]
  let K₀ := calShiftConst n *
    (9 + 2 * (nestedBallDriftConst n * (4 : ℝ) ^ ((2 : ℝ) / ((n : ℝ) + 1))) ^ 2) + calDivBound n
  have hfull_err : Ps_t - (apos + aneg) ≤
      K₀ * (ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + η) * Ps_t +
        calDivBound n * η⁻¹ * α_t ^ 2 * Ps_t := by
    have hm1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw_sq (calShiftConst_pos n).le) hPs_pos.le
    have hm2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hyoung (calDivBound_pos n).le) hPs_pos.le
    have hm3 : 0 ≤ calDivBound n * (ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1))) * Ps_t :=
      mul_nonneg (mul_nonneg (calDivBound_pos n).le (by positivity)) hPs_pos.le
    dsimp only [K₀]
    linarith only [htri, hm1, hm2, hm3, show calShiftConst n *
          ((9 + 2 * (nestedBallDriftConst n * (4 : ℝ) ^ ((2 : ℝ) / ((n : ℝ) + 1))) ^ 2) *
            (ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + η)) * Ps_t +
        calDivBound n * (η + η⁻¹ * α_t ^ 2) * Ps_t +
        calDivBound n * (ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1))) * Ps_t =
      (calShiftConst n *
          (9 + 2 * (nestedBallDriftConst n * (4 : ℝ) ^ ((2 : ℝ) / ((n : ℝ) + 1))) ^ 2) +
        calDivBound n) * (ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + η) * Ps_t +
      calDivBound n * η⁻¹ * α_t ^ 2 * Ps_t by ring]
  have hsum_ge : apos + aneg ≤ Ap + An := add_le_add (le_max_left _ _) (le_max_left _ _)
  rcases le_or_gt Ps_t (Ap + An) with hge | hlt
  · have hnp : Ps_t ^ 2 - (Ap + An) ^ 2 ≤ 0 := sub_nonpos.2 (pow_le_pow_left₀ hPs_pos.le hge 2)
    have := shellFullAuxConst_pos n
    linarith only [hnp, show 0 ≤ shellFullAuxConst n *
        (ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + η) * Ps_t ^ 2 +
      shellFullAuxConst n * η⁻¹ * (Ps_t ^ 2 * α_t ^ 2) by positivity]
  · have hprod : Ps_t ^ 2 - (Ap + An) ^ 2 ≤ (Ps_t - (apos + aneg)) * (2 * Ps_t) := by
      rw [show Ps_t ^ 2 - (Ap + An) ^ 2 = (Ps_t - (Ap + An)) * (Ps_t + (Ap + An)) by ring]
      have : 0 ≤ Ap + An := add_nonneg (le_max_right _ _) (le_max_right _ _)
      exact mul_le_mul (by linarith only [hsum_ge]) (by linarith only [hlt])
        (by positivity) (by linarith only [hPs_pos, hsum_ge, hlt])
    refine (hprod.trans (mul_le_mul_of_nonneg_right hfull_err (by positivity))).trans ?_
    have hK1 : 2 * K₀ ≤ shellFullAuxConst n := by
      unfold shellFullAuxConst; dsimp only [K₀]; linarith only [sq_nonneg (shellHalfAuxConst n)]
    have hK2 : 2 * calDivBound n ≤ shellFullAuxConst n := by
      have := calShiftConst_pos n; have := nestedBallDriftConst_pos n
      have hk0 : calDivBound n ≤ K₀ := by
        dsimp only [K₀]; linarith only [show 0 ≤ calShiftConst n *
          (9 + 2 * (nestedBallDriftConst n * (4 : ℝ) ^ ((2 : ℝ) / ((n : ℝ) + 1))) ^ 2) by
          positivity]
      linarith only [hK1, hk0]
    have hp1 := mul_le_mul_of_nonneg_right hK1
      (by positivity : 0 ≤ (ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + η) * Ps_t ^ 2)
    have hp2 := mul_le_mul_of_nonneg_right hK2 (by positivity : 0 ≤ η⁻¹ * (Ps_t ^ 2 * α_t ^ 2))
    linarith only [hp1, hp2, show (K₀ * (ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + η) * Ps_t +
        calDivBound n * η⁻¹ * α_t ^ 2 * Ps_t) * (2 * Ps_t) =
      (2 * K₀) * ((ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + η) * Ps_t ^ 2) +
        (2 * calDivBound n) * (η⁻¹ * (Ps_t ^ 2 * α_t ^ 2)) by ring,
      mul_assoc (shellFullAuxConst n) (ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + η) (Ps_t ^ 2),
      mul_assoc (shellFullAuxConst n) η⁻¹ (Ps_t ^ 2 * α_t ^ 2)]

private lemma good_level_flux_and_deriv_bounds {n : ℕ} (hn : 2 ≤ n) {U_mk U₂_mk : Set (Euc n)}
    (hm_U : MeasurableSet U_mk) (hU_fin : volume U_mk ≠ ∞) (hsub₂ : U₂_mk ⊆ U_mk)
    (xStar e : Euc n) (he : ‖e‖ = 1) {ρStar ρ ε_step δ σ β η dp dn : ℝ}
    (hρStar : 0 < ρStar) (hρ_ge : ρStar ≤ ρ) (hρ_step : ρ - ρStar ≤ ε_step * ρStar)
    (hε_pos : 0 < ε_step) (hε_small : ε_step ≤ nestedBallDriftThresh n / 16)
    (hδ_pos : 0 < δ) (hσ_pos : 0 < σ) (hβ_pos : 0 < β) (hη_pos : 0 < η)
    (hβ_drift : 4 * β ≤ nestedBallDriftThresh n)
    (hβ_small : nestedBallDriftConst n * (4 * β) ^ ((2 : ℝ) / ((n : ℝ) + 1)) ≤ 1 / 16)
    (hvol_U : volume.real U_mk = ρ ^ n * unitVol n)
    (hx₂ : volume.real (U₂_mk ∆ ball xStar ρStar) ≤ 2 * β * (ρStar ^ n * unitVol n))
    (hα_le : fraenkelAsymmetry volume U_mk ≤ β) (hdp_nn : 0 ≤ dp) (hdn_nn : 0 ≤ dn)
    (hzp : dp = 0 → max (∫ x in U_mk ∩ {x | 0 < ⟪x - xStar, e⟫_ℝ}, calDiv xStar ρStar x) 0 = 0)
    (hzn : dn = 0 → max (∫ x in U_mk ∩ {x | ⟪x - xStar, e⟫_ℝ < 0}, calDiv xStar ρStar x) 0 = 0)
    (hPs_slope : δ * σ < ((n : ℝ) * unitVol n * ρ ^ (n - 1)) / (dp + dn)) :
    let Hpos := {x : Euc n | 0 < ⟪x - xStar, e⟫_ℝ}; let Hneg := {x : Euc n | ⟪x - xStar, e⟫_ℝ < 0}
    let apos := ∫ x in U_mk ∩ Hpos, calDiv xStar ρStar x
    let aneg := ∫ x in U_mk ∩ Hneg, calDiv xStar ρStar x
    let Ap := max apos 0; let An := max aneg 0; let d := dp + dn
    let Ps_t := (n : ℝ) * unitVol n * ρ ^ (n - 1); let α_t := fraenkelAsymmetry volume U_mk
    let T_t := 4 * (Ap * dn - An * dp) ^ 2 / d ^ 3
    0 ≤ T_t ∧
      |dp - dn| ≤ (1 / (δ * σ)) * Real.sqrt d * Real.sqrt T_t +
        2 * shellHalfAuxConst n * (ε_step + β ^ ((2 : ℝ) / ((n : ℝ) + 1))) * d ∧
      T_t ≤ (Ap ^ 2 / dp + An ^ 2 / dn - Ps_t ^ 2 / d) +
        shellFullAuxConst n * (ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + η) * (Ps_t ^ 2 / d) +
        shellFullAuxConst n * η⁻¹ * (Ps_t ^ 2 / d * α_t ^ 2) := by
  intro Hpos Hneg apos aneg Ap An d Ps_t α_t T_t
  have hn0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  let ωₙ := unitVol n
  have hω_pos : 0 < ωₙ :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hρ_pos : 0 < ρ := hρStar.trans_le hρ_ge
  have hPs_pos : 0 < Ps_t := by dsimp only [Ps_t]; positivity
  have hd_pos : 0 < d := by
    by_contra hnp
    have hd0 : dp + dn = 0 := le_antisymm (not_lt.1 hnp) (add_nonneg hdp_nn hdn_nn)
    rw [hd0, div_zero] at hPs_slope
    exact (mul_pos hδ_pos hσ_pos).not_gt hPs_slope
  have hT_nn : 0 ≤ T_t :=
    div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg hd_pos.le 3)
  have hU_pos : 0 < volume.real U_mk := by rw [hvol_U]; positivity
  have hU_ne0 : volume U_mk ≠ 0 := fun hz ↦
    hU_pos.ne' (by rw [measureReal_def, hz, ENNReal.toReal_zero])
  have hsym_ρ : symmetrizedRadius volume U_mk = ρ := by
    rw [symmetrizedRadius_def, finrank_euclideanSpace_fin, ite_eq_right (by omega), hvol_U,
      mul_div_cancel_right₀ _ hω_pos.ne', ← Real.rpow_natCast ρ n,
      ← Real.rpow_mul hρ_pos.le, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
  let ε_opt := min β (min ε_step (η / 2))
  have hε_opt_pos : 0 < ε_opt := lt_min hβ_pos (lt_min hε_pos (half_pos hη_pos))
  obtain ⟨x_t, hx_t0⟩ := exists_ball_near_fraenkelAsymmetry hU_ne0 hU_fin hε_opt_pos
  rw [hsym_ρ] at hx_t0
  have hα_nn : 0 ≤ α_t := fraenkelAsymmetry_nonneg volume U_mk
  have hth_le : nestedBallDriftThresh n ≤ 1 / 16 := nestedBallDriftThresh_pos.2
  have hε_le_16 : ε_step ≤ 1 / 256 := by linarith
  have hΔρ_th : ρ - ρStar ≤ nestedBallDriftThresh n * ρStar :=
    hρ_step.trans (mul_le_mul_of_nonneg_right (by linarith [nestedBallDriftThresh_pos (n := n).1])
      hρStar.le)
  have hα_sum_4β : (α_t + ε_opt) + 2 * β ≤ 4 * β := by
    have h1 : ε_opt ≤ β := min_le_left _ _; linarith
  have hdrift := norm_sub_le_of_subset_of_symmDiff_ball hn hsub₂ hU_fin hρStar hρ_ge hΔρ_th
    (add_nonneg hα_nn hε_opt_pos.le) (by positivity) (hα_sum_4β.trans hβ_drift)
    (by rwa [← hvol_U]) hx₂
  have hdrift_4β : ‖x_t - xStar‖ ≤
      (2 * ε_step + nestedBallDriftConst n * (4 * β) ^ ((2 : ℝ) / ((n : ℝ) + 1))) * ρStar := by
    have hrpow_mono : ((α_t + ε_opt) + 2 * β) ^ ((2 : ℝ) / ((n : ℝ) + 1)) ≤
        (4 * β) ^ ((2 : ℝ) / ((n : ℝ) + 1)) :=
      Real.rpow_le_rpow (by positivity) hα_sum_4β (by positivity)
    have h1 : nestedBallDriftConst n * ((α_t + ε_opt) + 2 * β) ^ ((2 : ℝ) / ((n : ℝ) + 1)) * ρStar ≤
        nestedBallDriftConst n * (4 * β) ^ ((2 : ℝ) / ((n : ℝ) + 1)) * ρStar :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrpow_mono (nestedBallDriftConst_pos n).le) hρStar.le
    linarith
  let w_sh : EuclideanSpace ℝ (Fin n) := ρStar⁻¹ • (x_t - xStar)
  have hx_t_eq : xStar + ρStar • w_sh = x_t := by
    dsimp only [w_sh]; rw [smul_smul, mul_inv_cancel₀ hρStar.ne', one_smul, add_sub_cancel]
  have hw_le : ‖w_sh‖ ≤
      2 * ε_step + nestedBallDriftConst n * (4 * β) ^ ((2 : ℝ) / ((n : ℝ) + 1)) := by
    dsimp only [w_sh]; rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hρStar).le]
    exact (inv_mul_le_iff₀ hρStar).2 (by linarith)
  have hw_quarter : ‖w_sh‖ ≤ 1 / 4 := by linarith
  have hR_sub_le : |ρ / ρStar - 1| ≤ ε_step := by
    have hnn : 0 ≤ ρ / ρStar - 1 := sub_nonneg.2 ((one_le_div hρStar).2 hρ_ge)
    rw [abs_of_nonneg hnn, sub_le_iff_le_add', div_le_iff₀ hρStar]; linarith
  have hR_quarter : |ρ / ρStar - 1| ≤ 1 / 4 := by linarith
  have hvol_div_ρS : volume.real U_mk / ρStar ≤ Ps_t := by
    rw [hvol_U]; dsimp only [Ps_t]
    have hp : ρ ^ n = ρ * ρ ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
    have hρ_le_2 : ρ ≤ 2 * ρStar := by
      have hm := mul_le_mul_of_nonneg_right hth_le hρStar.le
      linarith only [hΔρ_th, hm, hρStar]
    have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
    rw [hp, mul_assoc, div_le_iff₀ hρStar]
    change ρ * (ρ ^ (n - 1) * ωₙ) ≤ (n : ℝ) * ωₙ * ρ ^ (n - 1) * ρStar
    exact (mul_le_mul_of_nonneg_right hρ_le_2 (by positivity)).trans
      ((by ring : (2 * ρStar) * (ρ ^ (n - 1) * ωₙ) = 2 * (ωₙ * ρ ^ (n - 1) * ρStar)).trans_le
        ((mul_le_mul_of_nonneg_right hn2 (by positivity)).trans_eq (by ring)))
  have hsd_err : (calDivBound n / ρStar) * volume.real (U_mk ∆ ball x_t ρ) ≤
      calDivBound n * (α_t + ε_opt) * Ps_t :=
    (mul_le_mul_of_nonneg_left hx_t0 (div_nonneg (calDivBound_pos n).le hρStar.le)).trans
      ((by ring : (calDivBound n / ρStar) * ((α_t + ε_opt) * volume.real U_mk) =
        calDivBound n * (α_t + ε_opt) * (volume.real U_mk / ρStar)).trans_le
        (mul_le_mul_of_nonneg_left hvol_div_ρS
          (mul_nonneg (calDivBound_pos n).le (add_nonneg hα_nn hε_opt_pos.le))))
  have hβ_lt1 : β ≤ 1 := by linarith
  have hβ_pow_ge : β ≤ β ^ ((2 : ℝ) / ((n : ℝ) + 1)) := by
    have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
    conv_lhs => rw [← Real.rpow_one β]
    exact Real.rpow_le_rpow_of_exponent_ge hβ_pos hβ_lt1
      (div_le_one_of_le₀ (by linarith) (by positivity))
  have hαε_half : α_t + ε_opt ≤ ε_step + β ^ ((2 : ℝ) / ((n : ℝ) + 1)) := by
    have hε_le : ε_opt ≤ ε_step := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hm_Hp : MeasurableSet Hpos := (isOpen_lt continuous_const
    ((continuous_id.sub continuous_const).inner continuous_const)).measurableSet
  have hm_Hn : MeasurableSet Hneg := (isOpen_lt
    ((continuous_id.sub continuous_const).inner continuous_const) continuous_const).measurableSet
  have hhalf_side : ∀ (e' : EuclideanSpace ℝ (Fin n)) (_he' : ‖e'‖ = 1)
      {H' : Set (EuclideanSpace ℝ (Fin n))}
      (_hH' : H' = {x : EuclideanSpace ℝ (Fin n) | 0 < ⟪x - xStar, e'⟫_ℝ})
      (_hmH' : MeasurableSet H'),
      |(∫ x in U_mk ∩ H', calDiv xStar ρStar x) - (1 / 2 : ℝ) * Ps_t| ≤
        shellHalfAuxConst n * (ε_step + β ^ ((2 : ℝ) / ((n : ℝ) + 1))) * Ps_t := by
    intro e' he' H' hH' hmH'
    have hb_half := abs_setIntegral_calDiv_ball_halfSpace_sub_le hn xStar w_sh e' he'
      hρStar hρ_pos hR_quarter hw_quarter
    rw [hx_t_eq, ← hH'] at hb_half
    have hu_diff := (abs_setIntegral_calDiv_inter_sub_le hm_U hmH' hU_fin xStar x_t hρStar).trans
      hsd_err
    have htri : |(∫ x in U_mk ∩ H', calDiv xStar ρStar x) - (1 / 2 : ℝ) * Ps_t| ≤
        calDivBound n * (α_t + ε_opt) * Ps_t +
          calHalfConst n * (|ρ / ρStar - 1| + ‖w_sh‖) * Ps_t := by
      have hid : (∫ x in U_mk ∩ H', calDiv xStar ρStar x) - (1 / 2 : ℝ) * Ps_t =
          ((∫ x in U_mk ∩ H', calDiv xStar ρStar x) -
            (∫ x in ball x_t ρ ∩ H', calDiv xStar ρStar x)) +
          ((∫ x in ball x_t ρ ∩ H', calDiv xStar ρStar x) - (1 / 2 : ℝ) * Ps_t) := by ring
      rw [hid]; exact (abs_add_le _ _).trans (add_le_add hu_diff hb_half)
    refine htri.trans ?_
    unfold shellHalfAuxConst
    have h4_split : (4 * β) ^ ((2 : ℝ) / ((n : ℝ) + 1)) =
        (4 : ℝ) ^ ((2 : ℝ) / ((n : ℝ) + 1)) * β ^ ((2 : ℝ) / ((n : ℝ) + 1)) :=
      Real.mul_rpow (by norm_num) hβ_pos.le
    have hsum_w : |ρ / ρStar - 1| + ‖w_sh‖ ≤
        (3 + nestedBallDriftConst n * (4 : ℝ) ^ ((2 : ℝ) / ((n : ℝ) + 1))) *
          (ε_step + β ^ ((2 : ℝ) / ((n : ℝ) + 1))) := by
      rw [h4_split] at hw_le
      let K := nestedBallDriftConst n * (4 : ℝ) ^ ((2 : ℝ) / ((n : ℝ) + 1))
      let B := β ^ ((2 : ℝ) / ((n : ℝ) + 1))
      have hc_nn : 0 ≤ K := by dsimp only [K]; have := nestedBallDriftConst_pos n; positivity
      have hb_nn : 0 ≤ B := by dsimp only [B]; positivity
      linarith only [hR_sub_le, hw_le, mul_nonneg hc_nn hε_pos.le, hb_nn,
        show (3 + K) * (ε_step + B) = 3 * ε_step + 3 * B + K * ε_step + K * B by ring]
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum_w (calHalfConst_pos n).le) hPs_pos.le
    have h2 : calDivBound n * (α_t + ε_opt) * Ps_t ≤
        2 * calDivBound n * (ε_step + β ^ ((2 : ℝ) / ((n : ℝ) + 1))) * Ps_t := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hαε_half (calDivBound_pos n).le) hPs_pos.le
      have hnn : 0 ≤ calDivBound n * (ε_step + β ^ ((2 : ℝ) / ((n : ℝ) + 1))) * Ps_t :=
        mul_nonneg (mul_nonneg (calDivBound_pos n).le (by positivity)) hPs_pos.le
      linarith only [hm, hnn, show 2 * calDivBound n *
          (ε_step + β ^ ((2 : ℝ) / ((n : ℝ) + 1))) * Ps_t =
        2 * (calDivBound n * (ε_step + β ^ ((2 : ℝ) / ((n : ℝ) + 1))) * Ps_t) by ring]
    linarith only [h1, h2, show (calHalfConst n *
          (3 + nestedBallDriftConst n * (4 : ℝ) ^ ((2 : ℝ) / ((n : ℝ) + 1))) +
        2 * calDivBound n) * (ε_step + β ^ ((2 : ℝ) / ((n : ℝ) + 1))) * Ps_t =
      calHalfConst n * ((3 + nestedBallDriftConst n * (4 : ℝ) ^ ((2 : ℝ) / ((n : ℝ) + 1))) *
        (ε_step + β ^ ((2 : ℝ) / ((n : ℝ) + 1)))) * Ps_t +
        2 * calDivBound n * (ε_step + β ^ ((2 : ℝ) / ((n : ℝ) + 1))) * Ps_t by ring]
  have hapos_err := hhalf_side e he rfl hm_Hp
  have haneg_err : |aneg - (1 / 2 : ℝ) * Ps_t| ≤
      shellHalfAuxConst n * (ε_step + β ^ ((2 : ℝ) / ((n : ℝ) + 1))) * Ps_t :=
    hhalf_side (-e) (by rw [norm_neg]; exact he) (by ext x; simp [Hneg]) hm_Hn
  have hmax_err : ∀ a : ℝ, |max a 0 - (1 / 2 : ℝ) * Ps_t| ≤ |a - (1 / 2 : ℝ) * Ps_t| := fun a ↦ by
    rcases le_or_gt 0 a with ha | ha; · rw [max_eq_left ha]
    · rw [max_eq_right ha.le, abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
  have hAp_err := (hmax_err apos).trans hapos_err; have hAn_err := (hmax_err aneg).trans haneg_err
  have hderiv_bound : |dp - dn| ≤ (1 / (δ * σ)) * Real.sqrt d * Real.sqrt T_t +
      2 * shellHalfAuxConst n * (ε_step + β ^ ((2 : ℝ) / ((n : ℝ) + 1))) * d := by
    have habs_lhs : (1 / 2 : ℝ) * Ps_t * |dp - dn| ≤ |Ap * dn - An * dp| +
        shellHalfAuxConst n * (ε_step + β ^ ((2 : ℝ) / ((n : ℝ) + 1))) * Ps_t * d := by
      have h1 : |(1 / 2 : ℝ) * Ps_t * (dn - dp)| = (1 / 2 : ℝ) * Ps_t * |dp - dn| := by
        rw [abs_mul, abs_of_pos (by positivity), abs_sub_comm]
      rw [← h1, show (1 / 2 : ℝ) * Ps_t * (dn - dp) = (Ap * dn - An * dp) -
        (Ap - (1 / 2 : ℝ) * Ps_t) * dn + (An - (1 / 2 : ℝ) * Ps_t) * dp by ring]
      have htri1 := abs_add_le ((Ap * dn - An * dp) - (Ap - (1 / 2 : ℝ) * Ps_t) * dn)
        ((An - (1 / 2 : ℝ) * Ps_t) * dp)
      have htri2 := abs_sub (Ap * dn - An * dp) ((Ap - (1 / 2 : ℝ) * Ps_t) * dn)
      rw [abs_mul, abs_of_nonneg hdn_nn] at htri2; rw [abs_mul, abs_of_nonneg hdp_nn] at htri1
      have hm1 := mul_le_mul_of_nonneg_right hAp_err hdn_nn
      have hm2 := mul_le_mul_of_nonneg_right hAn_err hdp_nn
      dsimp only [d]; linarith
    have hdiv_Ps : |dp - dn| ≤ (2 / Ps_t) * |Ap * dn - An * dp| +
        2 * shellHalfAuxConst n * (ε_step + β ^ ((2 : ℝ) / ((n : ℝ) + 1))) * d := by
      rw [← le_div_iff₀' (by positivity : 0 < (1 / 2 : ℝ) * Ps_t)] at habs_lhs
      exact habs_lhs.trans_eq (by field_simp [hPs_pos.ne'])
    have hPs_ge : δ * σ * d ≤ Ps_t := ((lt_div_iff₀ hd_pos).1 hPs_slope).le
    have hnum_T : 2 * |Ap * dn - An * dp| = d * Real.sqrt d * Real.sqrt T_t := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
      rw [mul_pow, sq_abs, mul_pow, mul_pow, Real.sq_sqrt hd_pos.le, Real.sq_sqrt hT_nn]
      dsimp only [T_t]; field_simp [hd_pos.ne']; ring
    have hfirst : (2 / Ps_t) * |Ap * dn - An * dp| ≤
        (1 / (δ * σ)) * Real.sqrt d * Real.sqrt T_t := by
      calc (2 / Ps_t) * |Ap * dn - An * dp|
          = (2 * |Ap * dn - An * dp|) / Ps_t := by ring
        _ ≤ (2 * |Ap * dn - An * dp|) / (δ * σ * d) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos (mul_pos hδ_pos hσ_pos) hd_pos)
              hPs_ge
        _ = (1 / (δ * σ)) * Real.sqrt d * Real.sqrt T_t := by
            rw [hnum_T]; field_simp [hδ_pos.ne', hσ_pos.ne', hd_pos.ne']
    linarith
  have hsq_gap := good_level_full_flux_gap hn hm_U hU_fin xStar x_t e he hρStar hρ_pos
    hβ_pos hη_pos ((min_le_right _ _).trans (min_le_right _ _)) hx_t_eq
    hR_sub_le hR_quarter hw_le hw_quarter hsd_err
  have htitu := halfSpace_titu_gap (le_max_right apos 0) (le_max_right aneg 0)
    hdp_nn hdn_nn hzp hzn hd_pos
  refine ⟨hT_nn, hderiv_bound, ?_⟩
  have hdiv := div_le_div_of_nonneg_right hsq_gap hd_pos.le
  calc T_t ≤ (Ap ^ 2 / dp + An ^ 2 / dn) - (Ap + An) ^ 2 / d := htitu
    _ = (Ap ^ 2 / dp + An ^ 2 / dn - Ps_t ^ 2 / d) + (Ps_t ^ 2 - (Ap + An) ^ 2) / d := by ring
    _ ≤ (Ap ^ 2 / dp + An ^ 2 / dn - Ps_t ^ 2 / d) +
          (shellFullAuxConst n * (ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + η) * Ps_t ^ 2 +
            shellFullAuxConst n * η⁻¹ * (Ps_t ^ 2 * α_t ^ 2)) / d := add_le_add_right hdiv _
    _ = _ := by ring

private lemma perimeter_formula_eq_mul_pow {n : ℕ} (hn : 2 ≤ n) {ωₙ μ_val : ℝ}
    (hω : 0 < ωₙ) (hμ : 0 ≤ μ_val) :
    (n : ℝ) * ωₙ ^ (n : ℝ)⁻¹ * μ_val ^ (((n : ℝ) - 1) / (n : ℝ)) =
      (n : ℝ) * ωₙ * ((μ_val / ωₙ) ^ (n : ℝ)⁻¹) ^ (n - 1) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
    have hexp_pos : (0 : ℝ) < ((n : ℝ) - 1) / (n : ℝ) := div_pos (by linarith) hn_pos
    rw [Real.zero_rpow hexp_pos.ne', mul_zero, zero_div,
      Real.zero_rpow (inv_ne_zero hn_pos.ne'), zero_pow (by omega), mul_zero]
  · rw [← Real.rpow_natCast (_ ^ (n : ℝ)⁻¹) (n - 1),
      ← Real.rpow_mul (div_pos hμ_pos hω).le, Nat.cast_sub hn1, Nat.cast_one,
      show (n : ℝ)⁻¹ * ((n : ℝ) - 1) = ((n : ℝ) - 1) / (n : ℝ) by ring,
      Real.div_rpow hμ_pos.le hω.le]
    have hω_pow : ωₙ / ωₙ ^ (((n : ℝ) - 1) / (n : ℝ)) = ωₙ ^ (n : ℝ)⁻¹ := by
      conv_lhs => lhs; rw [← Real.rpow_one ωₙ]
      rw [← Real.rpow_sub hω, show (1 : ℝ) - ((n : ℝ) - 1) / (n : ℝ) = (n : ℝ)⁻¹ by
        field_simp [hn_pos.ne']; ring]
    rw [← hω_pow]; ring

private lemma measurable_setIntegral_calDiv_superlevel {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (w : W1p0 volume Ω 2)
    (H : Set (EuclideanSpace ℝ (Fin n))) (xStar : EuclideanSpace ℝ (Fin n))
    {ρStar : ℝ} (hρStar : 0 < ρStar) :
    Measurable (fun t : ℝ ↦ ∫ x in {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
      t < W1p.value (w : W1p volume Ω 2) x} ∩ H, calDiv xStar ρStar x) := by
  let cP : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max (calDiv xStar ρStar x) 0
  let cN : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max (-calDiv xStar ρStar x) 0
  let S : ℝ → Set (EuclideanSpace ℝ (Fin n)) := fun t ↦
    {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | t < W1p.value (w : W1p volume Ω 2) x} ∩ H
  have hcP : Integrable cP volume := (integrable_calDiv xStar hρStar).abs.mono'
    ((continuous_calDiv xStar ρStar).max continuous_const).aestronglyMeasurable
    (.of_forall fun _ ↦ (Real.norm_of_nonneg (le_max_right _ _)).trans_le
      (max_le (le_abs_self _) (abs_nonneg _)))
  have hcN : Integrable cN volume := (integrable_calDiv xStar hρStar).abs.mono'
    ((continuous_calDiv xStar ρStar).neg.max continuous_const).aestronglyMeasurable
    (.of_forall fun _ ↦ (Real.norm_of_nonneg (le_max_right _ _)).trans_le
      (max_le (neg_le_abs _) (abs_nonneg _)))
  have haP : Antitone (fun t ↦ ∫ x in S t, cP x) := fun _ _ hle ↦
    setIntegral_mono_set hcP.integrableOn (.of_forall fun _ ↦ le_max_right _ _)
      (Eventually.of_forall fun _ ⟨⟨hxΩ, hxt⟩, hxH⟩ ↦ ⟨⟨hxΩ, hle.trans_lt hxt⟩, hxH⟩)
  have haN : Antitone (fun t ↦ ∫ x in S t, cN x) := fun _ _ hle ↦
    setIntegral_mono_set hcN.integrableOn (.of_forall fun _ ↦ le_max_right _ _)
      (Eventually.of_forall fun _ ⟨⟨hxΩ, hxt⟩, hxH⟩ ↦ ⟨⟨hxΩ, hle.trans_lt hxt⟩, hxH⟩)
  have heq : (fun t : ℝ ↦ ∫ x in S t, calDiv xStar ρStar x) =
      fun t ↦ (∫ x in S t, cP x) - (∫ x in S t, cN x) := by
    ext t; rw [← integral_sub hcP.integrableOn hcN.integrableOn]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only [cP, cN]
    rcases le_or_gt 0 (calDiv xStar ρStar x) with hc | hc
    · rw [max_eq_left hc, max_eq_right (neg_nonpos.2 hc), sub_zero]
    · rw [max_eq_right hc.le, max_eq_left (neg_nonneg.2 hc.le)]; ring
  change Measurable (fun t : ℝ ↦ ∫ x in S t, calDiv xStar ρStar x)
  rw [heq]; exact haP.measurable.sub haN.measurable

private lemma setIntegral_abs_deriv_diff_le {n : ℕ} (hn : 2 ≤ n) (xStar e : Euc n) (he : ‖e‖ = 1)
    {t₁ t₂ ρStar ε_step δ σ β η E_grad : ℝ}
    (hρStar : 0 < ρStar) (hε_pos : 0 < ε_step) (hε_small : ε_step ≤ nestedBallDriftThresh n / 16)
    (hδ_pos : 0 < δ) (hσ_pos : 0 < σ) (hβ_pos : 0 < β) (hη_pos : 0 < η)
    (hβ_drift : 4 * β ≤ nestedBallDriftThresh n)
    (hβ_small : nestedBallDriftConst n * (4 * β) ^ ((2 : ℝ) / ((n : ℝ) + 1)) ≤ 1 / 16)
    {U_mk : ℝ → Set (Euc n)} (hm_Umk : ∀ t, MeasurableSet (U_mk t))
    (hU_fin : ∀ t, volume (U_mk t) ≠ ∞) (hsub2 : ∀ t ∈ Ioo t₁ t₂, U_mk t₂ ⊆ U_mk t)
    {μu μpos μneg apos aneg Ps α : ℝ → ℝ} (hanti_u : Antitone μu) (hd_nn : ∀ t, 0 ≤ -deriv μu t)
    (hderiv_np : ∀ t, deriv μpos t ≤ 0 ∧ deriv μneg t ≤ 0)
    (hderiv_sum0 : (fun t ↦ -deriv μu t) =ᵐ[volume] fun t ↦ (-deriv μpos t) + (-deriv μneg t))
    (hZero_pos : ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂), -deriv μpos t = 0 → max (apos t) 0 = 0)
    (hZero_neg : ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂), -deriv μneg t = 0 → max (aneg t) 0 = 0)
    (hm_apos : Measurable apos) (hm_aneg : Measurable aneg) (hm_α : Measurable α)
    (hapos_mk : ∀ t, apos t = ∫ x in U_mk t ∩ {x | 0 < ⟪x - xStar, e⟫_ℝ}, calDiv xStar ρStar x)
    (haneg_mk : ∀ t, aneg t = ∫ x in U_mk t ∩ {x | ⟪x - xStar, e⟫_ℝ < 0}, calDiv xStar ρStar x)
    (hα_mk : ∀ t, α t = fraenkelAsymmetry volume (U_mk t))
    (hPs_val : ∀ t ∈ Ioo t₁ t₂,
      Ps t = (n : ℝ) * unitVol n * ((μu t / unitVol n) ^ (n : ℝ)⁻¹) ^ (n - 1))
    (hvol_Umk : ∀ t ∈ Ioo t₁ t₂,
      volume.real (U_mk t) = ((μu t / unitVol n) ^ (n : ℝ)⁻¹) ^ n * unitVol n)
    (hρ_ge_t : ∀ t ∈ Ioo t₁ t₂, ρStar ≤ (μu t / unitVol n) ^ (n : ℝ)⁻¹)
    (hρ_step_t : ∀ t ∈ Ioo t₁ t₂, (μu t / unitVol n) ^ (n : ℝ)⁻¹ - ρStar ≤ ε_step * ρStar)
    (hx₂_mk : volume.real (U_mk t₂ ∆ ball xStar ρStar) ≤ 2 * β * (ρStar ^ n * unitVol n))
    (hint_du_I : IntegrableOn (fun t ↦ -deriv μu t) (Ioo t₁ t₂) volume)
    (hInt_flux : IntegrableOn
      (fun t ↦ max (apos t) 0 ^ 2 / (-deriv μpos t) + max (aneg t) 0 ^ 2 / (-deriv μneg t))
      (Ioo t₁ t₂) volume)
    (hLe_flux : ∫ t in Ioo t₁ t₂,
      (max (apos t) 0 ^ 2 / (-deriv μpos t) + max (aneg t) 0 ^ 2 / (-deriv μneg t)) ≤ E_grad)
    (hPs_int_I : IntegrableOn (fun t ↦ Ps t ^ 2 / (-deriv μu t)) (Ioo t₁ t₂) volume)
    (hPsα_int_I : IntegrableOn (fun t ↦ Ps t ^ 2 / (-deriv μu t) * α t ^ 2) (Ioo t₁ t₂) volume) :
    let I : Set ℝ := Ioo t₁ t₂
    let Fδ : Set ℝ := {t ∈ I | Ps t / (-deriv μu t) ≤ δ * σ}
    let E_shell := max 0 (E_grad - (∫ t in I, Ps t ^ 2 / (-deriv μu t)) +
      halfSpaceShellConst n *
        ((ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + η) *
            (∫ t in I, Ps t ^ 2 / (-deriv μu t)) +
          (η⁻¹ + β⁻¹ ^ 2) * (∫ t in I, Ps t ^ 2 / (-deriv μu t) * α t ^ 2) +
          (δ * σ) ^ 2 * (∫ t in Fδ, (-deriv μu t))))
    ∫ t in I, |(-deriv μpos t) - (-deriv μneg t)| ≤
      (1 / (δ * σ)) * Real.sqrt (∫ t in I, (-deriv μu t)) * Real.sqrt E_shell +
        2 * shellHalfAuxConst n * (ε_step + β ^ ((2 : ℝ) / ((n : ℝ) + 1))) *
          (∫ t in I, (-deriv μu t)) +
        (∫ t in Fδ, (-deriv μu t)) +
        (1 / ((δ * σ) ^ 2 * β ^ 2)) * (∫ t in I, Ps t ^ 2 / (-deriv μu t) * α t ^ 2) := by
  intro I Fδ E_shell
  set ωₙ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  let ρ : ℝ → ℝ := fun t ↦ (μu t / ωₙ) ^ (n : ℝ)⁻¹
  let Fδ_mk : Set ℝ := {t ∈ I | ((n : ℝ) * ωₙ * ρ t ^ (n - 1)) / (-deriv μu t) ≤ δ * σ}
  have hm_Fδ_mk : MeasurableSet Fδ_mk := measurableSet_Ioo.inter
    (measurableSet_le
      (((((hanti_u.measurable.div_const _).pow_const _).pow_const _).const_mul _).div
        (measurable_deriv μu).neg) measurable_const)
  have hFδ_eq : Fδ = Fδ_mk := by
    ext t; simp only [Fδ, Fδ_mk, mem_sep_iff]
    exact and_congr_right fun ht ↦ by rw [hPs_val t ht]
  have hm_Fδ : MeasurableSet Fδ := by rw [hFδ_eq]; exact hm_Fδ_mk
  let G : Set ℝ := {t ∈ I \ Fδ | α t ≤ β}
  have hm_G : MeasurableSet G := (measurableSet_Ioo.diff hm_Fδ).inter
    (measurableSet_le hm_α measurable_const)
  let T_fn : ℝ → ℝ := fun t ↦
    4 * (max (apos t) 0 * (-deriv μneg t) - max (aneg t) 0 * (-deriv μpos t)) ^ 2 /
      (-deriv μu t) ^ 3
  let Q : ℝ → ℝ := G.indicator T_fn
  have hm_Q : Measurable Q := Measurable.indicator
    (((measurable_const.mul
      (((hm_apos.max measurable_const).mul (measurable_deriv μneg).neg).sub
        ((hm_aneg.max measurable_const).mul (measurable_deriv μpos).neg) |>.pow_const 2)).div
      ((measurable_deriv μu).neg.pow_const 3))) hm_G
  let dom_Q : ℝ → ℝ := fun t ↦
    (max (apos t) 0 ^ 2 / (-deriv μpos t) + max (aneg t) 0 ^ 2 / (-deriv μneg t) -
        Ps t ^ 2 / (-deriv μu t)) +
      halfSpaceShellConst n *
        ((ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + η) * (Ps t ^ 2 / (-deriv μu t)) +
          (η⁻¹ + β⁻¹ ^ 2) * (Ps t ^ 2 / (-deriv μu t) * α t ^ 2) +
          (δ * σ) ^ 2 * Fδ.indicator (fun s ↦ -deriv μu s) t)
  have hiF : IntegrableOn (Fδ.indicator fun s ↦ -deriv μu s) I volume :=
    hint_du_I.indicator hm_Fδ
  have hdom_Q_int : IntegrableOn dom_Q I volume :=
    Integrable.add (Integrable.sub hInt_flux hPs_int_I) ((Integrable.add
      (Integrable.add (hPs_int_I.const_mul _) (hPsα_int_I.const_mul _))
      (hiF.const_mul _)).const_mul _)
  have hpt_all : ∀ᵐ t ∂volume.restrict I,
      0 ≤ Q t ∧ Q t ≤ dom_Q t ∧
        |(-deriv μpos t) - (-deriv μneg t)| ≤
          (1 / (δ * σ)) * Real.sqrt (-deriv μu t) * Real.sqrt (Q t) +
            2 * shellHalfAuxConst n * (ε_step + β ^ ((2 : ℝ) / ((n : ℝ) + 1))) * (-deriv μu t) +
            Fδ.indicator (fun s ↦ -deriv μu s) t +
            (1 / ((δ * σ) ^ 2 * β ^ 2)) * (Ps t ^ 2 / (-deriv μu t) * α t ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae hderiv_sum0, hZero_pos, hZero_neg] with t htI hd_sum hzp0 hzn0
    have hdp_nn : 0 ≤ -deriv μpos t := neg_nonneg.2 (hderiv_np t).1
    have hdn_nn : 0 ≤ -deriv μneg t := neg_nonneg.2 (hderiv_np t).2
    have hflux_nn : 0 ≤ max (apos t) 0 ^ 2 / (-deriv μpos t) +
        max (aneg t) 0 ^ 2 / (-deriv μneg t) :=
      add_nonneg (div_nonneg (sq_nonneg _) hdp_nn) (div_nonneg (sq_nonneg _) hdn_nn)
    have hC_ge_full1 : shellFullAuxConst n + 1 ≤ halfSpaceShellConst n := by
      unfold halfSpaceShellConst; exact le_max_left _ _
    have hC_ge_full : shellFullAuxConst n ≤ halfSpaceShellConst n := by linarith only [hC_ge_full1]
    have hC_ge_one : 1 ≤ halfSpaceShellConst n := by
      linarith only [hC_ge_full1, shellFullAuxConst_pos n]
    have hdiff_triv : |(-deriv μpos t) - (-deriv μneg t)| ≤ -deriv μu t := by
      rw [hd_sum, abs_le]; exact ⟨by linarith, by linarith⟩
    by_cases htF : t ∈ Fδ
    · have hnotG : t ∉ G := fun hg ↦ hg.1.2 htF
      dsimp only [Q]; rw [indicator_of_notMem hnotG, indicator_of_mem htF]
      have hPs_le : Ps t ^ 2 / (-deriv μu t) ≤ (δ * σ) ^ 2 * (-deriv μu t) := by
        rcases eq_or_lt_of_le (hd_nn t) with hd0 | hd_pos
        · rw [← hd0, div_zero, mul_zero]
        · have h1 : Ps t ≤ δ * σ * (-deriv μu t) := (div_le_iff₀ hd_pos).1 htF.2
          have hω_nn : 0 ≤ ωₙ := measureReal_nonneg
          have hρ_nn : 0 ≤ ρ t := (hρStar.trans_le (hρ_ge_t t htI)).le
          have hPs_nn : 0 ≤ Ps t := by rw [hPs_val t htI]; positivity
          have hsq := pow_le_pow_left₀ hPs_nn h1 2
          rw [div_le_iff₀ hd_pos]
          calc Ps t ^ 2 ≤ (δ * σ * (-deriv μu t)) ^ 2 := hsq
            _ = (δ * σ) ^ 2 * (-deriv μu t) * (-deriv μu t) := by ring
      refine ⟨le_rfl, ?_, ?_⟩
      · dsimp only [dom_Q]; rw [indicator_of_mem htF]
        have he1 : 0 ≤ (ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + η) *
            (Ps t ^ 2 / (-deriv μu t)) :=
          mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) (hd_nn t))
        have he2 : 0 ≤ (η⁻¹ + β⁻¹ ^ 2) * (Ps t ^ 2 / (-deriv μu t) * α t ^ 2) :=
          mul_nonneg (by positivity) (mul_nonneg (div_nonneg (sq_nonneg _) (hd_nn t)) (sq_nonneg _))
        have he3 := le_mul_of_one_le_left
          (by linarith only [he1, he2, mul_nonneg (sq_nonneg (δ * σ)) (hd_nn t)] :
            0 ≤ (ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + η) * (Ps t ^ 2 / (-deriv μu t)) +
              (η⁻¹ + β⁻¹ ^ 2) * (Ps t ^ 2 / (-deriv μu t) * α t ^ 2) +
              (δ * σ) ^ 2 * (-deriv μu t)) hC_ge_one
        linarith only [hflux_nn, hPs_le, he1, he2, he3]
      · rw [Real.sqrt_zero, mul_zero, zero_add]
        have hn1 : 0 ≤ 2 * shellHalfAuxConst n *
            (ε_step + β ^ ((2 : ℝ) / ((n : ℝ) + 1))) * (-deriv μu t) :=
          mul_nonneg (by have := shellHalfAuxConst_pos n; positivity) (hd_nn t)
        have hn2 : 0 ≤ (1 / ((δ * σ) ^ 2 * β ^ 2)) * (Ps t ^ 2 / (-deriv μu t) * α t ^ 2) :=
          mul_nonneg (by positivity) (mul_nonneg (div_nonneg (sq_nonneg _) (hd_nn t)) (sq_nonneg _))
        linarith only [hdiff_triv, hn1, hn2]
    · have hslope_gt : δ * σ < Ps t / (-deriv μu t) := not_le.1 fun hle ↦ htF ⟨htI, hle⟩
      by_cases hα_b : α t ≤ β
      · have htG : t ∈ G := ⟨⟨htI, htF⟩, hα_b⟩
        dsimp only [Q, T_fn]; rw [indicator_of_mem htG, indicator_of_notMem htF]
        have hzp_mk : -deriv μpos t = 0 →
            max (∫ x in U_mk t ∩ {x | 0 < ⟪x - xStar, e⟫_ℝ}, calDiv xStar ρStar x) 0 = 0 := by
          rw [← hapos_mk t]; exact hzp0
        have hzn_mk : -deriv μneg t = 0 →
            max (∫ x in U_mk t ∩ {x | ⟪x - xStar, e⟫_ℝ < 0}, calDiv xStar ρStar x) 0 = 0 := by
          rw [← haneg_mk t]; exact hzn0
        have hslope_mk : δ * σ < ((n : ℝ) * ωₙ * ρ t ^ (n - 1)) /
            ((-deriv μpos t) + (-deriv μneg t)) := by rwa [← hPs_val t htI, ← hd_sum]
        obtain ⟨hT0, hder_g, hT_g⟩ := good_level_flux_and_deriv_bounds hn (hm_Umk t) (hU_fin t)
          (hsub2 t htI) xStar e he hρStar (hρ_ge_t t htI) (hρ_step_t t htI)
          hε_pos hε_small hδ_pos hσ_pos hβ_pos hη_pos hβ_drift hβ_small
          (hvol_Umk t htI) hx₂_mk (by rwa [← hα_mk t]) hdp_nn hdn_nn hzp_mk hzn_mk hslope_mk
        rw [← hapos_mk t, ← haneg_mk t, ← hd_sum] at hT0 hder_g hT_g
        rw [← hPs_val t htI, ← hα_mk t] at hT_g
        refine ⟨hT0, ?_, ?_⟩
        · refine hT_g.trans ?_; dsimp only [dom_Q]
          rw [indicator_of_notMem htF, mul_zero, add_zero]
          have h1 : shellFullAuxConst n *
                (ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + η) * (Ps t ^ 2 / (-deriv μu t)) ≤
              halfSpaceShellConst n * ((ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + η) *
                (Ps t ^ 2 / (-deriv μu t))) :=
            (mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_right hC_ge_full
              (mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) (hd_nn t))))
          have hcoef : shellFullAuxConst n * η⁻¹ ≤ halfSpaceShellConst n * (η⁻¹ + β⁻¹ ^ 2) :=
            (mul_le_mul_of_nonneg_right hC_ge_full (inv_pos.2 hη_pos).le).trans
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg β⁻¹))
                (halfSpaceShellConst_pos hn).le)
          have h2 : shellFullAuxConst n * η⁻¹ * (Ps t ^ 2 / (-deriv μu t) * α t ^ 2) ≤
              halfSpaceShellConst n * ((η⁻¹ + β⁻¹ ^ 2) * (Ps t ^ 2 / (-deriv μu t) * α t ^ 2)) :=
            (mul_le_mul_of_nonneg_right hcoef
              (mul_nonneg (div_nonneg (sq_nonneg (Ps t)) (hd_nn t)) (sq_nonneg (α t)))).trans_eq
              (mul_assoc _ _ _)
          have hd_add := mul_add (halfSpaceShellConst n)
            ((ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + η) * (Ps t ^ 2 / (-deriv μu t)))
            ((η⁻¹ + β⁻¹ ^ 2) * (Ps t ^ 2 / (-deriv μu t) * α t ^ 2))
          linarith only [h1, h2, hd_add]
        · have hn_extra : 0 ≤ (1 / ((δ * σ) ^ 2 * β ^ 2)) *
              (Ps t ^ 2 / (-deriv μu t) * α t ^ 2) :=
            mul_nonneg (by positivity)
              (mul_nonneg (div_nonneg (sq_nonneg _) (hd_nn t)) (sq_nonneg _))
          linarith only [hder_g, hn_extra]
      · have hα_gt : β < α t := not_le.1 hα_b
        have hnotG : t ∉ G := fun hg ↦ hα_b hg.2
        dsimp only [Q]; rw [indicator_of_notMem hnotG, indicator_of_notMem htF]
        have hd_pos : 0 < -deriv μu t := by
          by_contra hnp
          have hd0 : -deriv μu t = 0 := le_antisymm (not_lt.1 hnp) (hd_nn t)
          rw [hd0, div_zero] at hslope_gt; exact (mul_pos hδ_pos hσ_pos).not_gt hslope_gt
        have hβ_rat : 1 ≤ β⁻¹ ^ 2 * α t ^ 2 := by
          rw [inv_pow, inv_mul_eq_div, one_le_div (sq_pos_of_pos hβ_pos)]
          exact pow_le_pow_left₀ hβ_pos.le hα_gt.le 2
        refine ⟨le_rfl, ?_, ?_⟩
        · dsimp only [dom_Q]; rw [indicator_of_notMem htF, mul_zero, add_zero]
          have h1 : Ps t ^ 2 / (-deriv μu t) ≤ β⁻¹ ^ 2 * (Ps t ^ 2 / (-deriv μu t) * α t ^ 2) :=
            (le_mul_of_one_le_left (div_nonneg (sq_nonneg _) hd_pos.le) hβ_rat).trans_eq (by ring)
          have he1 : 0 ≤ halfSpaceShellConst n *
              ((ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + η) * (Ps t ^ 2 / (-deriv μu t))) :=
            mul_nonneg (halfSpaceShellConst_pos hn).le
              (mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) hd_pos.le))
          have hcoef : β⁻¹ ^ 2 ≤ halfSpaceShellConst n * (η⁻¹ + β⁻¹ ^ 2) :=
            (le_add_of_nonneg_left (inv_pos.2 hη_pos).le).trans
              (le_mul_of_one_le_left (by positivity) hC_ge_one)
          have he2 : β⁻¹ ^ 2 * (Ps t ^ 2 / (-deriv μu t) * α t ^ 2) ≤
              halfSpaceShellConst n * ((η⁻¹ + β⁻¹ ^ 2) * (Ps t ^ 2 / (-deriv μu t) * α t ^ 2)) :=
            (mul_le_mul_of_nonneg_right hcoef
              (mul_nonneg (div_nonneg (sq_nonneg (Ps t)) hd_pos.le) (sq_nonneg (α t)))).trans_eq
              (mul_assoc _ _ _)
          have hd_add := mul_add (halfSpaceShellConst n)
            ((ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + η) * (Ps t ^ 2 / (-deriv μu t)))
            ((η⁻¹ + β⁻¹ ^ 2) * (Ps t ^ 2 / (-deriv μu t) * α t ^ 2))
          linarith only [hflux_nn, h1, he1, he2, hd_add]
        · rw [Real.sqrt_zero, mul_zero, zero_add, add_zero]
          have hd_le_Ps : -deriv μu t ≤
              (1 / ((δ * σ) ^ 2 * β ^ 2)) * (Ps t ^ 2 / (-deriv μu t) * α t ^ 2) := by
            have hPs_ge : δ * σ * (-deriv μu t) ≤ Ps t := ((lt_div_iff₀ hd_pos).1 hslope_gt).le
            have hsq := pow_le_pow_left₀ (by positivity) hPs_ge 2
            have hd_le1 : -deriv μu t ≤ (1 / (δ * σ) ^ 2) * (Ps t ^ 2 / (-deriv μu t)) := by
              rw [one_div, inv_mul_eq_div, div_div,
                le_div_iff₀ (mul_pos hd_pos (sq_pos_of_pos (mul_pos hδ_pos hσ_pos)))]
              exact (by ring : (-deriv μu t) * (-deriv μu t * (δ * σ) ^ 2) =
                (δ * σ * (-deriv μu t)) ^ 2).trans_le hsq
            refine hd_le1.trans ((le_mul_of_one_le_right (by positivity) hβ_rat).trans_eq ?_)
            rw [inv_pow]; ring
          have hn1 : 0 ≤ 2 * shellHalfAuxConst n *
              (ε_step + β ^ ((2 : ℝ) / ((n : ℝ) + 1))) * (-deriv μu t) :=
            mul_nonneg (by have := shellHalfAuxConst_pos n; positivity) hd_pos.le
          linarith only [hdiff_triv, hd_le_Ps, hn1]
  have hQ_int : IntegrableOn Q I volume :=
    hdom_Q_int.mono' hm_Q.aestronglyMeasurable
      (hpt_all.mono fun t ht ↦ by rw [Real.norm_of_nonneg ht.1]; exact ht.2.1)
  have hFδ_ind : ∫ t in I, Fδ.indicator (fun s ↦ -deriv μu s) t = ∫ t in Fδ, (-deriv μu t) := by
    rw [setIntegral_indicator hm_Fδ, inter_eq_right.2 (fun _ (ht : _ ∈ Fδ) ↦ ht.1)]
  have hQ_le_E : ∫ t in I, Q t ≤ E_shell := by
    have h1 := integral_mono_ae hQ_int hdom_Q_int (hpt_all.mono fun _ ht ↦ ht.2.1)
    have hg1 : Integrable (fun t ↦ max (apos t) 0 ^ 2 / (-deriv μpos t) +
        max (aneg t) 0 ^ 2 / (-deriv μneg t) - Ps t ^ 2 / (-deriv μu t)) (volume.restrict I) :=
      Integrable.sub hInt_flux hPs_int_I
    have hg2a : Integrable (fun t ↦ (ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + η) *
        (Ps t ^ 2 / (-deriv μu t))) (volume.restrict I) := hPs_int_I.const_mul _
    have hg2b : Integrable (fun t ↦ (η⁻¹ + β⁻¹ ^ 2) * (Ps t ^ 2 / (-deriv μu t) * α t ^ 2))
        (volume.restrict I) := hPsα_int_I.const_mul _
    have hg2c : Integrable (fun t ↦ (δ * σ) ^ 2 * Fδ.indicator (fun s ↦ -deriv μu s) t)
        (volume.restrict I) := hiF.const_mul _
    have hg2ab : Integrable (fun t ↦
        (ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + η) * (Ps t ^ 2 / (-deriv μu t)) +
        (η⁻¹ + β⁻¹ ^ 2) * (Ps t ^ 2 / (-deriv μu t) * α t ^ 2)) (volume.restrict I) :=
      hg2a.add hg2b
    have hg2abc : Integrable (fun t ↦
        (ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + η) * (Ps t ^ 2 / (-deriv μu t)) +
        (η⁻¹ + β⁻¹ ^ 2) * (Ps t ^ 2 / (-deriv μu t) * α t ^ 2) +
        (δ * σ) ^ 2 * Fδ.indicator (fun s ↦ -deriv μu s) t) (volume.restrict I) :=
      hg2ab.add hg2c
    have hdom_eval : ∫ t in I, dom_Q t =
        (∫ t in I, (max (apos t) 0 ^ 2 / (-deriv μpos t) +
          max (aneg t) 0 ^ 2 / (-deriv μneg t))) - (∫ t in I, Ps t ^ 2 / (-deriv μu t)) +
        halfSpaceShellConst n *
          ((ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + η) * (∫ t in I, Ps t ^ 2 / (-deriv μu t)) +
            (η⁻¹ + β⁻¹ ^ 2) * (∫ t in I, Ps t ^ 2 / (-deriv μu t) * α t ^ 2) +
            (δ * σ) ^ 2 * (∫ t in Fδ, (-deriv μu t))) := by
      dsimp only [dom_Q]
      rw [integral_add hg1 (hg2abc.const_mul _), integral_const_mul,
        integral_sub hInt_flux hPs_int_I, integral_add hg2ab hg2c, integral_add hg2a hg2b,
        integral_const_mul, integral_const_mul, integral_const_mul, hFδ_ind]
    exact (h1.trans_eq hdom_eval).trans ((by linarith only [hLe_flux] : _ ≤ _).trans
      (le_max_right 0 _))
  obtain ⟨hint_cs, hcs_Q⟩ := setIntegral_sqrt_mul_sqrt_le hint_du_I hQ_int
    (.of_forall hd_nn) (hpt_all.mono fun _ ht ↦ ht.1)
  have hdiff_int_on : IntegrableOn (fun t ↦ |(-deriv μpos t) - (-deriv μneg t)|) I volume := by
    refine hint_du_I.mono' (continuous_abs.measurable.comp
      ((measurable_deriv μpos).neg.sub (measurable_deriv μneg).neg)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae hderiv_sum0] with t hsum_t
    rw [Real.norm_of_nonneg (abs_nonneg _), hsum_t, abs_le]
    exact ⟨by linarith only [neg_nonneg.2 (hderiv_np t).1, neg_nonneg.2 (hderiv_np t).2],
      by linarith only [neg_nonneg.2 (hderiv_np t).1, neg_nonneg.2 (hderiv_np t).2]⟩
  have hf1 : Integrable (fun t ↦ (1 / (δ * σ)) * (Real.sqrt (-deriv μu t) * Real.sqrt (Q t)))
      (volume.restrict I) := hint_cs.const_mul _
  have hf2 : Integrable (fun t ↦
      (2 * shellHalfAuxConst n * (ε_step + β ^ ((2 : ℝ) / ((n : ℝ) + 1)))) * (-deriv μu t))
      (volume.restrict I) := hint_du_I.const_mul _
  have hf4 : Integrable (fun t ↦ (1 / ((δ * σ) ^ 2 * β ^ 2)) * (Ps t ^ 2 / (-deriv μu t) * α t ^ 2))
      (volume.restrict I) := hPsα_int_I.const_mul _
  have hf12 : Integrable (fun t ↦ (1 / (δ * σ)) * (Real.sqrt (-deriv μu t) * Real.sqrt (Q t)) +
      (2 * shellHalfAuxConst n * (ε_step + β ^ ((2 : ℝ) / ((n : ℝ) + 1)))) * (-deriv μu t))
      (volume.restrict I) := hf1.add hf2
  have hf123 : Integrable (fun t ↦ (1 / (δ * σ)) * (Real.sqrt (-deriv μu t) * Real.sqrt (Q t)) +
      (2 * shellHalfAuxConst n * (ε_step + β ^ ((2 : ℝ) / ((n : ℝ) + 1)))) * (-deriv μu t) +
      Fδ.indicator (fun s ↦ -deriv μu s) t) (volume.restrict I) := hf12.add hiF
  have hg_int : IntegrableOn (fun t ↦ (1 / (δ * σ)) * (Real.sqrt (-deriv μu t) * Real.sqrt (Q t)) +
      (2 * shellHalfAuxConst n * (ε_step + β ^ ((2 : ℝ) / ((n : ℝ) + 1)))) * (-deriv μu t) +
      Fδ.indicator (fun s ↦ -deriv μu s) t +
      (1 / ((δ * σ) ^ 2 * β ^ 2)) * (Ps t ^ 2 / (-deriv μu t) * α t ^ 2)) I volume :=
    hf123.add hf4
  have h1 := integral_mono_ae hdiff_int_on hg_int (hpt_all.mono fun t ht ↦ by
    have hm_a := mul_assoc (1 / (δ * σ)) (Real.sqrt (-deriv μu t)) (Real.sqrt (Q t))
    linarith only [ht.2.2, hm_a])
  rw [integral_add hf123 hf4, integral_add hf12 hiF, integral_add hf1 hf2,
    integral_const_mul, integral_const_mul, hFδ_ind, integral_const_mul] at h1
  have hcs_E : ∫ t in I, Real.sqrt (-deriv μu t) * Real.sqrt (Q t) ≤
      Real.sqrt (∫ t in I, (-deriv μu t)) * Real.sqrt E_shell :=
    hcs_Q.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQ_le_E) (Real.sqrt_nonneg _))
  have hm_cs := mul_le_mul_of_nonneg_left hcs_E (by positivity : 0 ≤ 1 / (δ * σ))
  have hm_b := mul_assoc (1 / (δ * σ)) (Real.sqrt (∫ t in I, (-deriv μu t))) (Real.sqrt E_shell)
  linarith only [h1, hm_cs, hm_b]

private lemma symm_perimeter_sq_div_integrableOn_Ioo {n : ℕ} (hn : 2 ≤ n) {Ω : Opens (Euc n)}
    (hΩ : IsBounded (Ω : Set (Euc n))) (u : W1p0 volume Ω 2)
    (hE_orig : 0 < ∫ x in (symmetrizedBallOpens volume Ω : Set (Euc n)),
      ‖W1p.gradient ((@W1p0.schwarzSymmetrization (Euc n) _ _ _ _ _
        volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2)
    (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) 2)
    (huStar_eq : ∀ (hΩ₁ : IsBounded (Ω : Set (Euc n))) (f₁ : Fact ((1 : ℝ≥0∞) ≤ 2))
      (p₁ : (1 : ℝ≥0∞) < 2) (q₁ : (2 : ℝ≥0∞) ≠ ∞),
      @W1p0.schwarzSymmetrization (Euc n) _ _ _ _ _ volume _ Ω 2 f₁ hΩ₁ p₁ q₁ u = uStar)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) :
    let Ωs := symmetrizedBallOpens volume Ω; let ωₙ := unitVol n
    let μu := distributionFun (volume.restrict (Ω : Set (Euc n))) (W1p.value (u : W1p volume Ω 2))
    let Ps : ℝ → ℝ := fun t ↦ (perimeter volume ⊤
      {x ∈ (Ωs : Set (Euc n)) | t < W1p.value (uStar : W1p volume Ωs 2) x}).toReal
    let α : ℝ → ℝ := fun t ↦
      fraenkelAsymmetry volume {x ∈ (Ω : Set (Euc n)) | t < |W1p.value (u : W1p volume Ω 2) x|}
    (∀ t ∈ Ioo t₁ t₂, Ps t = (n : ℝ) * ωₙ * ((μu t / ωₙ) ^ (n : ℝ)⁻¹) ^ (n - 1)) ∧
      IntegrableOn (fun t ↦ Ps t ^ 2 / (-deriv μu t)) (Ioo t₁ t₂) volume ∧
      IntegrableOn (fun t ↦ Ps t ^ 2 / (-deriv μu t) * α t ^ 2) (Ioo t₁ t₂) volume := by
  intro Ωs ωₙ μu Ps α; let E := Euc n
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hω_pos : 0 < ωₙ :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hI_sub : Ioo t₁ t₂ ⊆ Ioi 0 := fun _ ht ↦ ht₁.trans ht.1
  have hPs_val : ∀ t ∈ Ioo t₁ t₂, Ps t = (n : ℝ) * ωₙ * ((μu t / ωₙ) ^ (n : ℝ)⁻¹) ^ (n - 1) :=
    fun t ht ↦ by
      obtain ⟨_, hp⟩ := superlevel_schwarzSymmetrization_ae_eq_ball hn hΩ u (ht₁.trans ht.1).le
      rw [huStar_eq] at hp
      exact hp.trans (perimeter_formula_eq_mul_pow hn hω_pos (distributionFun_nonneg _ _ t))
  obtain ⟨hPsα_Ioi, -⟩ := setIntegral_perimeter_sq_div_mul_fraenkelAsymmetry_sq_le hn hΩ u hE_orig
  dsimp only at hPsα_Ioi; rw [huStar_eq] at hPsα_Ioi
  refine ⟨hPs_val, ?_, hPsα_Ioi.mono_set hI_sub⟩
  have h0 := (integrableOn_perimeter_rpow_div_neg_deriv_distributionFun hp1 hp_top
    (isBounded_symmetrizedBallOpens volume hΩ) uStar measurableSet_Ioo hI_sub).1
  have hnn_uS : 0 ≤ᵐ[volume.restrict (Ωs : Set E)] W1p.value (uStar : W1p volume Ωs 2) := by
    have h := W1p0.schwarzSymmetrization_nonneg_ae hΩ hp1 hp_top u
    rwa [← coe_symmetrizedBallOpens volume Ω, huStar_eq] at h
  refine h0.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  simp only [Ps, show (2 : ℝ≥0∞).toReal = 2 by norm_num,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_two, Real.rpow_one]
  rw [perimeter_congr_ae (ae_restrict_of_ae (ae_eq_set_lt_abs_of_nonneg hnn_uS t))]
  congr 2
  exact Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioi_mem_nhds (ht₁.trans ht.1))
    fun s hs ↦ by
      have h1 := distributionFun_schwarzSymmetrization_eq_of_nonneg hp1 hp_top hΩ u hs.le
      rwa [huStar_eq] at h1)

private lemma halfSpace_slab_of_nested_symmDiff {n : ℕ} (hn : 2 ≤ n)
    {U₁ U₂ : Set (Euc n)} (hU₂₁ : U₂ ⊆ U₁) (hm₁ : MeasurableSet U₁) (hm₂ : MeasurableSet U₂)
    (hfin₁ : volume U₁ ≠ ∞) (hfin₂ : volume U₂ ≠ ∞) {x₁ xStar e : Euc n}
    {ρ₁ ρStar D ε_step β m₀ μp₁ μn₁ μp₂ μn₂ : ℝ} (he : ‖e‖ = 1) (hD_pos : 0 < D)
    (hD_eq : D = ‖x₁ - xStar‖) (hx₁_eq : xStar + D • e = x₁) (hρ₂_pos : 0 < ρStar)
    (hρ₁₂ : ρStar ≤ ρ₁) (hρ_step : ρ₁ - ρStar ≤ ε_step * ρStar)
    (hε_small : ε_step ≤ nestedBallDriftThresh n / 16) (hβ_pos : 0 < β)
    (hβ_drift : 4 * β ≤ nestedBallDriftThresh n)
    (hβ_small : nestedBallDriftConst n * (4 * β) ^ ((2 : ℝ) / ((n : ℝ) + 1)) ≤ 1 / 16)
    (hx₁_mk : volume.real (U₁ ∆ ball x₁ ρ₁) ≤ 2 * β * (ρ₁ ^ n * unitVol n))
    (hx₂_mk : volume.real (U₂ ∆ ball xStar ρStar) ≤ 2 * β * (ρStar ^ n * unitVol n))
    (hm1 : volume.real (U₁ ∆ ball x₁ ρ₁) ≤ 2 * β * m₀)
    (hm2 : volume.real (U₂ ∆ ball xStar ρStar) ≤ 2 * β * m₀)
    (hp₁ : μp₁ = volume.real (U₁ ∩ {x | 0 < ⟪x - xStar, e⟫_ℝ}))
    (hn₁ : μn₁ = volume.real (U₁ ∩ {x | ⟪x - xStar, e⟫_ℝ < 0}))
    (hp₂ : μp₂ = volume.real (U₂ ∩ {x | 0 < ⟪x - xStar, e⟫_ℝ}))
    (hn₂ : μn₂ = volume.real (U₂ ∩ {x | ⟪x - xStar, e⟫_ℝ < 0})) :
    2 * halfSpaceSlabConst n * ρStar ^ (n - 1) * D ≤ ((μp₁ - μn₁) - (μp₂ - μn₂)) + 4 * β * m₀ := by
  have hth_pos := nestedBallDriftThresh_pos (n := n)
  have hD_quarter : D ≤ ρStar / 4 := by
    have hΔρ : ρ₁ - ρStar ≤ nestedBallDriftThresh n * ρStar :=
      hρ_step.trans (mul_le_mul_of_nonneg_right (by linarith only [hε_small, hth_pos.1]) hρ₂_pos.le)
    have hdr := norm_sub_le_of_subset_of_symmDiff_ball hn hU₂₁ hfin₁ hρ₂_pos hρ₁₂ hΔρ
      (by positivity) (by positivity) (by linarith only [hβ_drift]) hx₁_mk hx₂_mk
    have hε_256 : ε_step ≤ 1 / 256 := by linarith only [hε_small, hth_pos.2]
    have h1 : 2 * (ρ₁ - ρStar) ≤ 2 * ((1 / 256) * ρStar) := mul_le_mul_of_nonneg_left
      (hρ_step.trans (mul_le_mul_of_nonneg_right hε_256 hρ₂_pos.le)) zero_le_two
    have h2 : nestedBallDriftConst n * (2 * β + 2 * β) ^ ((2 : ℝ) / ((n : ℝ) + 1)) * ρStar ≤
        (1 / 16) * ρStar := by
      rw [show 2 * β + 2 * β = 4 * β by ring]; exact mul_le_mul_of_nonneg_right hβ_small hρ₂_pos.le
    rw [hD_eq]; linarith only [hdr, h1, h2, hρ₂_pos]
  have hsl1 := le_measureReal_ball_halfSpace_sub hn xStar e he (hρ₂_pos.trans_le hρ₁₂)
    hD_pos.le (by linarith only [hD_quarter, hρ₁₂, hρ₂_pos] : D ≤ ρ₁ / 2)
  rw [hx₁_eq] at hsl1
  have hsl1' := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hρ₂_pos.le hρ₁₂ _)
    (mul_nonneg zero_le_two (halfSpaceSlabConst_pos (by omega)).le)) hD_pos.le).trans hsl1
  have hd1 := abs_halfSpace_diff_le_symmDiff (B := ball x₁ ρ₁) hm₁.nullMeasurableSet
    measurableSet_ball.nullMeasurableSet hfin₁ measure_ball_lt_top.ne xStar e
  dsimp only at hd1; rw [← hp₁, ← hn₁] at hd1
  have hd2 := abs_halfSpace_diff_le_symmDiff (B := ball xStar ρStar) hm₂.nullMeasurableSet
    measurableSet_ball.nullMeasurableSet hfin₂ measure_ball_lt_top.ne xStar e
  dsimp only at hd2; rw [← hp₂, ← hn₂] at hd2
  have hb2_zero : volume.real (ball xStar ρStar ∩ {x | 0 < ⟪x - xStar, e⟫_ℝ}) -
      volume.real (ball xStar ρStar ∩ {x | ⟪x - xStar, e⟫_ℝ < 0}) = 0 := by
    have hge0 := le_measureReal_ball_halfSpace_sub hn xStar e he hρ₂_pos le_rfl (by positivity)
    have hle0 := le_measureReal_ball_halfSpace_sub hn xStar (-e)
      (by rw [norm_neg]; exact he) hρ₂_pos le_rfl (by positivity)
    simp only [zero_smul, add_zero, mul_zero, inner_neg_right, Left.neg_pos_iff,
      neg_lt_zero] at hge0 hle0
    linarith only [hge0, hle0]
  rw [hb2_zero, sub_zero] at hd2
  linarith only [(abs_le.1 hd1).1, (abs_le.1 hd2).2, hm1, hm2, hsl1']

private lemma shell_raw_combine {n : ℕ} (hn : 2 ≤ n)
    {ρpow D diff int_diff a1 c_eps i_du a3 a4 a5 β m₀ : ℝ}
    (ha1 : 0 ≤ a1) (hc_eps : 0 ≤ c_eps) (hi_du : 0 ≤ i_du)
    (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) (ha5 : 0 ≤ a5) (hβ : 0 ≤ β) (hm₀ : 0 ≤ m₀)
    (hslab : 2 * halfSpaceSlabConst n * ρpow * D ≤ diff + 4 * β * m₀)
    (hinc : diff ≤ int_diff + a5)
    (hrhs : int_diff ≤ a1 + 2 * shellHalfAuxConst n * c_eps * i_du + a3 + a4) :
    ρpow * D ≤ halfSpaceShellConst n * (a1 + c_eps * i_du + a3 + a4 + a5 + β * m₀) := by
  let M := max (2 * shellHalfAuxConst n) 4
  have hM_4 : 4 ≤ M := le_max_right _ _; have hM_1 : 1 ≤ M := by linarith only [hM_4]
  have hM_sh : 2 * shellHalfAuxConst n ≤ M := le_max_left _ _
  have hp1 := le_mul_of_one_le_left ha1 hM_1
  have hp2 := mul_le_mul_of_nonneg_right hM_sh (mul_nonneg hc_eps hi_du)
  have hp3 := le_mul_of_one_le_left ha3 hM_1; have hp4 := le_mul_of_one_le_left ha4 hM_1
  have hp5 := le_mul_of_one_le_left ha5 hM_1
  have hp6 := mul_le_mul_of_nonneg_right hM_4 (mul_nonneg hβ hm₀)
  have hraw : 2 * halfSpaceSlabConst n * (ρpow * D) ≤
      M * (a1 + c_eps * i_du + a3 + a4 + a5 + β * m₀) := by
    rw [mul_assoc (2 * shellHalfAuxConst n)] at hrhs; rw [mul_assoc 4] at hslab
    linarith only [hslab, hinc, hrhs, hp1, hp2, hp3, hp4, hp5, hp6,
      show 2 * halfSpaceSlabConst n * (ρpow * D) = 2 * halfSpaceSlabConst n * ρpow * D by ring,
      show M * (a1 + c_eps * i_du + a3 + a4 + a5 + β * m₀) =
        M * a1 + M * (c_eps * i_du) + M * a3 + M * a4 + M * a5 + M * (β * m₀) by ring]
  have hdiv := (le_div_iff₀' (mul_pos zero_lt_two (halfSpaceSlabConst_pos (by omega)))).2 hraw
  rw [div_eq_inv_mul, ← mul_assoc] at hdiv
  refine hdiv.trans (mul_le_mul_of_nonneg_right ?_
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ha1 (mul_nonneg hc_eps hi_du))
      ha3) ha4) ha5) (mul_nonneg hβ hm₀)))
  unfold halfSpaceShellConst
  linarith only [le_max_right (shellFullAuxConst n + 1) ((2 * halfSpaceSlabConst n)⁻¹ * M + 1)]

/-- **Single-shell half-space calibration center-drift bound** (`\label{lem:sd-shell-drift}`):
controls `ρ(t₂)^(n - 1) * ‖x₁ - x₂‖` across `I = (t₁, t₂)` for near-optimal centers `x₁, x₂`. -/
theorem norm_sub_optimal_ball_shell_le {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2)
    (hsupp : 0 < volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
      W1p.value (u : W1p volume Ω 2) x ≠ 0})
    (hE : 0 < ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2)
    {t₁ t₂ ε_step δ β η : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂)
    (hε_pos : 0 < ε_step) (hδ_pos : 0 < δ) (hβ_pos : 0 < β) (hη_pos : 0 < η) (_hη_le : η ≤ 1)
    (hρ₂_pos : 0 < (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (W1p.value (u : W1p volume Ω 2)) t₂ /
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (n : ℝ)⁻¹)
    (hρ_step : (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (W1p.value (u : W1p volume Ω 2)) t₁ /
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (n : ℝ)⁻¹ -
      (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (W1p.value (u : W1p volume Ω 2)) t₂ /
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (n : ℝ)⁻¹ ≤
      ε_step * (distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (W1p.value (u : W1p volume Ω 2)) t₂ /
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (n : ℝ)⁻¹)
    (hε_small : ε_step ≤ nestedBallDriftThresh n / 16) (hβ_drift : 4 * β ≤ nestedBallDriftThresh n)
    (hβ_small : nestedBallDriftConst n * (4 * β) ^ ((2 : ℝ) / ((n : ℝ) + 1)) ≤ 1 / 16)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (hx₁ : volume.real ({x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t₁ < |W1p.value (u : W1p volume Ω 2) x|} ∆
      ball x₁ ((distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (W1p.value (u : W1p volume Ω 2)) t₁ /
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (n : ℝ)⁻¹)) ≤
      2 * β * distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (W1p.value (u : W1p volume Ω 2)) t₁)
    (hx₂ : volume.real ({x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t₂ < |W1p.value (u : W1p volume Ω 2) x|} ∆
      ball x₂ ((distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (W1p.value (u : W1p volume Ω 2)) t₂ /
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (n : ℝ)⁻¹)) ≤
      2 * β * distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (W1p.value (u : W1p volume Ω 2)) t₂) :
    let m₀ := volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
      W1p.value (u : W1p volume Ω 2) x ≠ 0}
    let ωₙ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    let uStar := @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
      volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u
    let Gs := Real.sqrt (∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2)
    let σ := Gs / Real.sqrt m₀
    let μu := distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (W1p.value (u : W1p volume Ω 2))
    let ρ : ℝ → ℝ := fun t ↦ (μu t / ωₙ) ^ (n : ℝ)⁻¹
    let Ps : ℝ → ℝ := fun t ↦
      (perimeter volume ⊤ {x ∈ (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t < W1p.value (uStar : W1p volume (symmetrizedBallOpens volume Ω) 2) x}).toReal
    let α : ℝ → ℝ := fun t ↦
      fraenkelAsymmetry volume {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t < |W1p.value (u : W1p volume Ω 2) x|}
    let hmono : Monotone (fun t ↦ -μu t) :=
      have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
        isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
      fun _ _ h ↦ neg_le_neg (antitone_distributionFun _ _ h)
    let M_st : Measure ℝ := hmono.stieltjesFunction.measure
    let I : Set ℝ := Ioo t₁ t₂
    let Fδ : Set ℝ := {t ∈ I | Ps t / (-deriv μu t) ≤ δ * σ}
    let E_shell := max 0
      ((∫ x in {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
          |W1p.value (u : W1p volume Ω 2) x| ∈ I}, ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2) -
        (∫ t in I, Ps t ^ 2 / (-deriv μu t)) + halfSpaceShellConst n *
          ((ε_step ^ 2 + β ^ ((4 : ℝ) / ((n : ℝ) + 1)) + η) * (∫ t in I, Ps t ^ 2 / (-deriv μu t)) +
            (η⁻¹ + β⁻¹ ^ 2) * (∫ t in I, Ps t ^ 2 / (-deriv μu t) * α t ^ 2) +
            (δ * σ) ^ 2 * (∫ t in Fδ, (-deriv μu t))))
    ρ t₂ ^ (n - 1) * ‖x₁ - x₂‖ ≤ halfSpaceShellConst n *
      ((1 / (δ * σ)) * Real.sqrt (∫ t in I, (-deriv μu t)) * Real.sqrt E_shell +
        (ε_step + β ^ ((2 : ℝ) / ((n : ℝ) + 1))) * (∫ t in I, (-deriv μu t)) +
        (∫ t in Fδ, (-deriv μu t)) +
        (1 / ((δ * σ) ^ 2 * β ^ 2)) * (∫ t in I, Ps t ^ 2 / (-deriv μu t) * α t ^ 2) +
        (M_st.singularPart volume (Ioc t₁ t₂)).toReal + β * m₀) := by
  intro m₀ ωₙ uStar Gs σ μu ρ Ps α hmono M_st I Fδ E_shell
  let E := EuclideanSpace ℝ (Fin n); have huStar_eq := schwarzSymm_eq_canonical u uStar rfl
  have hE_orig := hE; rw [huStar_eq] at hE; clear_value uStar
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hω_pos : 0 < ωₙ :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hσ_pos : 0 < σ := div_pos (Real.sqrt_pos.2 hE) (Real.sqrt_pos.2 hsupp)
  have hd_nn : ∀ t, 0 ≤ -deriv μu t := fun t ↦ neg_nonneg.2 (deriv_distributionFun_nonpos hΩ u t)
  have ha1_nn : 0 ≤ (1 / (δ * σ)) * Real.sqrt (∫ t in I, (-deriv μu t)) * Real.sqrt E_shell :=
    mul_nonneg (mul_nonneg (one_div_nonneg.2 (mul_pos hδ_pos hσ_pos).le) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  have hc_nn : 0 ≤ ε_step + β ^ ((2 : ℝ) / ((n : ℝ) + 1)) :=
    add_nonneg hε_pos.le (Real.rpow_nonneg hβ_pos.le _)
  have hidu_nn : 0 ≤ ∫ t in I, (-deriv μu t) := integral_nonneg hd_nn
  have ha3_nn : 0 ≤ ∫ t in Fδ, (-deriv μu t) := integral_nonneg hd_nn
  have ha4_nn : 0 ≤ (1 / ((δ * σ) ^ 2 * β ^ 2)) * (∫ t in I, Ps t ^ 2 / (-deriv μu t) * α t ^ 2) :=
    mul_nonneg (one_div_nonneg.2 (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      (integral_nonneg fun t ↦ mul_nonneg (div_nonneg (sq_nonneg _) (hd_nn t)) (sq_nonneg _))
  let D := ‖x₁ - x₂‖
  rcases eq_or_lt_of_le (norm_nonneg (x₁ - x₂) : 0 ≤ D) with hD0 | hD_pos
  · rw [← hD0, mul_zero]
    exact mul_nonneg (halfSpaceShellConst_pos hn).le (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (add_nonneg ha1_nn (mul_nonneg hc_nn hidu_nn)) ha3_nn) ha4_nn)
      ENNReal.toReal_nonneg) (mul_nonneg hβ_pos.le hsupp.le))
  let xStar := x₂; let ρStar := ρ t₂; let e : E := D⁻¹ • (x₁ - x₂)
  have he : ‖e‖ = 1 := by
    dsimp only [e]; rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hD_pos).le]
    exact inv_mul_cancel₀ hD_pos.ne'
  have hx₁_eq : xStar + D • e = x₁ := by
    dsimp only [xStar, e]; rw [smul_smul, mul_inv_cancel₀ hD_pos.ne', one_smul, add_sub_cancel]
  let w : W1p0 volume Ω 2 :=
    ⟨W1p.abs hp_top (u : W1p volume Ω 2), W1p.abs_mem_w1p0Submodule hp_top u.2⟩
  have hw_val := W1p.value_abs_ae hp_top (u : W1p volume Ω 2)
  have hw_grad := W1p.norm_gradient_abs_ae hp_top (u : W1p volume Ω 2)
  change ⇑(W1p.value (w : W1p volume Ω 2)) =ᵐ[volume.restrict (Ω : Set E)] _ at hw_val
  change ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖W1p.gradient (w : W1p volume Ω 2) x‖ = _ at hw_grad
  clear_value w
  have hw_nn : 0 ≤ᵐ[volume.restrict (Ω : Set E)] W1p.value (w : W1p volume Ω 2) :=
    hw_val.mono fun _ hx ↦ by rw [hx]; exact abs_nonneg _
  have hI_sub : I ⊆ Ioi 0 := fun _ ht ↦ ht₁.trans ht.1
  obtain ⟨hanti_pos, hanti_neg, hderiv_np, hμ_sum0, hderiv_sum0, hZero_pos, hZero_neg,
    hInt_flux, hLe_flux0⟩ :=
    setIntegral_halfSpace_flux_sq_div_le hΩ w hw_nn xStar e he hρ₂_pos measurableSet_Ioo hI_sub
  let Hpos := {x : E | 0 < ⟪x - xStar, e⟫_ℝ}; let Hneg := {x : E | ⟪x - xStar, e⟫_ℝ < 0}
  let μpos :=
    distributionFun (volume.restrict ((Ω : Set E) ∩ Hpos)) (W1p.value (w : W1p volume Ω 2))
  let μneg :=
    distributionFun (volume.restrict ((Ω : Set E) ∩ Hneg)) (W1p.value (w : W1p volume Ω 2))
  let apos : ℝ → ℝ := fun t ↦ ∫ x in {x ∈ (Ω : Set E) |
    t < W1p.value (w : W1p volume Ω 2) x} ∩ Hpos, calDiv xStar ρStar x
  let aneg : ℝ → ℝ := fun t ↦ ∫ x in {x ∈ (Ω : Set E) |
    t < W1p.value (w : W1p volume Ω 2) x} ∩ Hneg, calDiv xStar ρStar x
  have hμw_eq : distributionFun (volume.restrict (Ω : Set E)) (W1p.value (w : W1p volume Ω 2)) =
      μu := by
    ext t; dsimp only [μu]; rw [distributionFun_congr_ae _ hw_val, distributionFun_def,
      distributionFun_def]; congr 2; ext x; simp only [abs_abs]
  rw [hμw_eq] at hμ_sum0 hderiv_sum0
  obtain ⟨v_mk, hv_m, hv_ae⟩ := exists_measurable_ae_value_w1p0 u
  have hw_mk := hw_val.trans (hv_ae.mono fun _ hx ↦ congrArg abs hx)
  let U_mk : ℝ → Set E := fun t ↦ {x ∈ (Ω : Set E) | t < |v_mk x|}
  have hm_Umk : ∀ t : ℝ, MeasurableSet (U_mk t) := fun _ ↦
    Ω.isOpen.measurableSet.inter (measurableSet_lt measurable_const hv_m.norm)
  have hU_fin : ∀ t : ℝ, volume (U_mk t) ≠ ∞ := fun _ ↦
    measure_ne_top_of_subset (sep_subset _ _) hΩ.measure_lt_top.ne
  have hU_ae_u : ∀ t : ℝ,
      {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|} =ᵐ[volume] U_mk t :=
    fun t ↦ ae_eq_set_sep_of_ae_eq (hv_ae.mono fun _ hx ↦ congrArg abs hx) (t < ·)
  have hU_ae_w : ∀ t : ℝ,
      {x ∈ (Ω : Set E) | t < W1p.value (w : W1p volume Ω 2) x} =ᵐ[volume] U_mk t :=
    fun t ↦ ae_eq_set_sep_of_ae_eq hw_mk (t < ·)
  have hvol_Umk : ∀ t : ℝ, 0 ≤ t → volume.real (U_mk t) = ρ t ^ n * ωₙ := fun t _ ↦ by
    have hμ_t : μu t = volume.real (U_mk t) := by
      dsimp only [μu]; rw [distributionFun_restrict_eq, measureReal_congr (hU_ae_u t)]
    rw [← hμ_t]; dsimp only [ρ]; rw [← Real.rpow_natCast (_ ^ (n : ℝ)⁻¹) n,
      ← Real.rpow_mul (div_nonneg (distributionFun_nonneg _ _ t) hω_pos.le),
      inv_mul_cancel₀ hn_pos.ne', Real.rpow_one, div_mul_cancel₀ _ hω_pos.ne']
  have hμH_eq : ∀ {H : Set E} (_hmH : MeasurableSet H) {t : ℝ}, 0 ≤ t →
      distributionFun (volume.restrict ((Ω : Set E) ∩ H))
        (W1p.value (w : W1p volume Ω 2)) t = volume.real (U_mk t ∩ H) := fun {H} hmH {t} _ ↦ by
    rw [distributionFun_congr_ae _ (ae_restrict_of_ae_restrict_of_subset inter_subset_left hw_mk),
      distributionFun_def, Measure.real_def, Measure.real_def,
      Measure.restrict_apply' (Ω.isOpen.measurableSet.inter hmH)]
    congr 2; ext x; simp only [U_mk, mem_inter_iff, abs_abs]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h2, h1⟩, h3⟩, fun ⟨⟨h2, h1⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  have hm_Hp : MeasurableSet Hpos := (isOpen_lt continuous_const
    ((continuous_id.sub continuous_const).inner continuous_const)).measurableSet
  have hm_Hn : MeasurableSet Hneg := (isOpen_lt
    ((continuous_id.sub continuous_const).inner continuous_const) continuous_const).measurableSet
  have hρ₁₂ : ρStar ≤ ρ t₁ := Real.rpow_le_rpow
    (div_nonneg (distributionFun_nonneg _ _ t₂) hω_pos.le)
    (div_le_div_of_nonneg_right (antitone_distributionFun _ _ ht₁₂.le) hω_pos.le)
    (inv_nonneg.2 hn_pos.le)
  have hμ_le_m0 : ∀ t : ℝ, 0 ≤ t → μu t ≤ m₀ := fun t ht ↦ by
    have h0 : μu 0 = m₀ := by
      dsimp only [μu, m₀]; rw [distributionFun_restrict_eq]; congr 1; ext x; simp [abs_pos]
    rw [← h0]; exact antitone_distributionFun _ _ ht
  have hx_mk : ∀ (t : ℝ) (ht : 0 ≤ t) (x : E),
      volume.real ({y ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) y|} ∆
        ball x (ρ t)) ≤ 2 * β * μu t →
      volume.real (U_mk t ∆ ball x (ρ t)) ≤ 2 * β * (ρ t ^ n * ωₙ) ∧
        volume.real (U_mk t ∆ ball x (ρ t)) ≤ 2 * β * m₀ := fun t ht x hx ↦ by
    have hc := measureReal_congr
      (EventuallyEqSet.symmDiff (hU_ae_u t) (EventuallyEqSet.rfl : _ =ᵐ[volume] ball x (ρ t)))
    have hv : μu t = ρ t ^ n * ωₙ := by
      dsimp only [μu]
      rw [distributionFun_restrict_eq, measureReal_congr (hU_ae_u t), hvol_Umk t ht]
    have h2β : 0 ≤ 2 * β := by positivity
    exact ⟨by rw [← hc, ← hv]; exact hx,
      by rw [← hc]; linarith only [hx, mul_le_mul_of_nonneg_left (hμ_le_m0 t ht) h2β]⟩
  obtain ⟨hx₁_mk, hm1⟩ := hx_mk t₁ ht₁.le x₁ hx₁
  obtain ⟨hx₂_mk, hm2⟩ := hx_mk t₂ (ht₁.trans ht₁₂).le xStar hx₂
  change 0 < ρStar at hρ₂_pos; change ρ t₁ - ρStar ≤ ε_step * ρStar at hρ_step
  have hslab := halfSpace_slab_of_nested_symmDiff hn
    (show U_mk t₂ ⊆ U_mk t₁ from fun _ ⟨h1, h2⟩ ↦ ⟨h1, ht₁₂.trans h2⟩)
    (hm_Umk t₁) (hm_Umk t₂) (hU_fin t₁) (hU_fin t₂)
    he hD_pos rfl hx₁_eq hρ₂_pos hρ₁₂ hρ_step hε_small hβ_pos hβ_drift hβ_small
    hx₁_mk hx₂_mk hm1 hm2 (hμH_eq hm_Hp ht₁.le) (hμH_eq hm_Hn ht₁.le)
    (hμH_eq hm_Hp (ht₁.trans ht₁₂).le) (hμH_eq hm_Hn (ht₁.trans ht₁₂).le)
  have : IsFiniteMeasure (volume.restrict ((Ω : Set E) ∩ Hpos)) :=
    isFiniteMeasure_restrict.2 (hΩ.subset inter_subset_left).measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict ((Ω : Set E) ∩ Hneg)) :=
    isFiniteMeasure_restrict.2 (hΩ.subset inter_subset_left).measure_lt_top.ne
  have hanti_u : Antitone μu := antitone_distributionFun _ _
  have hμ_nn : ∀ t, 0 ≤ μu t := distributionFun_nonneg _ _
  obtain ⟨hint_du_I, hinc_le⟩ := halfSpace_increment_le_integral_add_singularPart
    hanti_u hanti_pos hanti_neg (continuousWithinAt_distributionFun_Ici _ _)
    (continuousWithinAt_distributionFun_Ici _ _)
    (continuousWithinAt_distributionFun_Ici _ _) hμ_sum0 ht₁₂.le
  change (μpos t₁ - μneg t₁) - (μpos t₂ - μneg t₂) ≤
    (∫ t in I, |(-deriv μpos t) - (-deriv μneg t)|) +
      (M_st.singularPart volume (Ioc t₁ t₂)).toReal at hinc_le
  let E_grad : ℝ := ∫ x in {x ∈ (Ω : Set E) | |W1p.value (u : W1p volume Ω 2) x| ∈ I},
    ‖W1p.gradient (u : W1p volume Ω 2) x‖ ^ 2
  have hLe_flux : ∫ t in I, (max (apos t) 0 ^ 2 / (-deriv μpos t) +
        max (aneg t) 0 ^ 2 / (-deriv μneg t)) ≤ E_grad := by
    refine hLe_flux0.trans_eq ?_; rw [setIntegral_congr_set (ae_eq_set_sep_of_ae_eq hw_val (· ∈ I))]
    exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset (sep_subset _ _) hw_grad).mono
      fun _ hx ↦ congrArg (· ^ 2) hx)
  obtain ⟨hPs_val, hPs_int_I, hPsα_int_I⟩ :=
    symm_perimeter_sq_div_integrableOn_Ioo hn hΩ u hE_orig uStar huStar_eq ht₁ (t₂ := t₂)
  have hRHS_bound_int := setIntegral_abs_deriv_diff_le hn xStar e he hρ₂_pos hε_pos hε_small
    hδ_pos hσ_pos hβ_pos hη_pos hβ_drift hβ_small hm_Umk hU_fin
    (fun t ht _ ⟨h1, h2⟩ ↦ ⟨h1, ht.2.trans h2⟩)
    hanti_u hd_nn hderiv_np hderiv_sum0 hZero_pos hZero_neg
    (measurable_setIntegral_calDiv_superlevel w Hpos xStar hρ₂_pos)
    (measurable_setIntegral_calDiv_superlevel w Hneg xStar hρ₂_pos)
    (measurable_fraenkelAsymmetry_superlevel (by omega) hΩ u)
    (fun t ↦ setIntegral_congr_set
      (EventuallyEqSet.inter (hU_ae_w t) (EventuallyEqSet.rfl : _ =ᵐ[volume] Hpos)))
    (fun t ↦ setIntegral_congr_set
      (EventuallyEqSet.inter (hU_ae_w t) (EventuallyEqSet.rfl : _ =ᵐ[volume] Hneg)))
    (fun t ↦ fraenkelAsymmetry_congr_ae (hU_ae_u t))
    hPs_val (fun t ht ↦ hvol_Umk t (ht₁.trans ht.1).le)
    (fun t ht ↦ Real.rpow_le_rpow (div_nonneg (hμ_nn t₂) hω_pos.le)
      (div_le_div_of_nonneg_right (hanti_u ht.2.le) hω_pos.le) (inv_nonneg.2 hn_pos.le))
    (fun t ht ↦ by
      have hle : ρ t ≤ ρ t₁ := Real.rpow_le_rpow (div_nonneg (hμ_nn t) hω_pos.le)
        (div_le_div_of_nonneg_right (hanti_u ht.1.le) hω_pos.le) (inv_nonneg.2 hn_pos.le)
      linarith only [hle, hρ_step])
    hx₂_mk hint_du_I hInt_flux hLe_flux hPs_int_I hPsα_int_I
  exact shell_raw_combine hn ha1_nn hc_nn hidu_nn ha3_nn ha4_nn ENNReal.toReal_nonneg
    hβ_pos.le hsupp.le hslab hinc_le hRHS_bound_int

end PaperLib.Analysis.Sobolev

end
