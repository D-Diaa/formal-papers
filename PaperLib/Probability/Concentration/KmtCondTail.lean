/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.KmtCondDev

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Stage 2 Conditional Tail Bounds and Quantile Deviation

From the normalized conditional density sandwich `stage2CondDensity_sandwich` in `KmtCondDev`,
this module derives:

1. Center CDF error `O(1 / n)` on `0 ≤ d ≤ 2 * √vs`.
2. Two-sided relative moderate-deviation tail bounds comparing `1 - stage2CondCdf M n s d`
   with `gaussianQ (d / √vs)` on `2 * √vs < d ≤ c₁ * n`.
3. The uniform Sakhanenko–KMT conditional quantile deviation bound
   `|stage2CondGaussian M n s d - d| ≤ Cq * (1 + |s| * |d| / n + |d| ^ 3 / n ^ 2)`.

## Main declarations

* `ProbabilityTheory.stage2CondGaussian_dev_le`: Sakhanenko–KMT conditional quantile deviation
  bound on `|s| ≤ c₀ * n`, `|d| ≤ c₁ * n` for all `n ≥ n₁`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

open PaperLib.Probability (GaussianMixtureTruncation)

variable {ν : Measure ℝ} {t₀ : ℝ}

/-! ### Center CDF error and moderate-deviation relative tail bounds -/

section CondTailBounds

private lemma setIntegral_Ioc_shift {f : ℝ → ℝ} (d b : ℝ) :
    ∫ t in Ioc d b, f (t - d) = ∫ r in Ioc 0 (b - d), f r := by
  rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
    ← integral_add_right_eq_self (fun t : ℝ ↦ (Ioc d b).indicator (fun x ↦ f (x - d)) t) d]
  congr 1; ext r
  by_cases hr : r ∈ Ioc 0 (b - d)
  · have hrd : r + d ∈ Ioc d b := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    rw [Set.indicator_of_mem hr, Set.indicator_of_mem hrd, add_sub_cancel_right]
  · have hrd : r + d ∉ Ioc d b := fun h ↦ hr ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hrd]

private lemma gaussianQ_ge_two_thirds_vs_div_d_mul_phi {vs d : ℝ} (hvs : 0 < vs)
    (hd : 2 * Real.sqrt vs < d) :
    (2 / 3) * (vs / d) * ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(d ^ 2 / (2 * vs)))) ≤
      gaussianQ (d / Real.sqrt vs) := by
  have hsvs : 0 < Real.sqrt vs := Real.sqrt_pos.mpr hvs
  have hd_pos : 0 < d := by linarith
  have hpi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  set u : ℝ := d / Real.sqrt vs
  have hu_gt2 : 2 < u := (lt_div_iff₀ hsvs).mpr hd
  have hu_pos : 0 < u := by linarith
  have hQ : gaussianQ u = Real.exp (-(u ^ 2 / 2)) * (millsRatio u / Real.sqrt (2 * Real.pi)) := by
    have h1 := exp_mul_gaussianQ_eq_millsRatio_div u
    have h2 : Real.exp (-(u ^ 2 / 2)) * (Real.exp (u ^ 2 / 2) * gaussianQ u) = gaussianQ u := by
      rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    rw [← h1, h2]
  have hm : (2 / 3) * (1 / u) ≤ millsRatio u := by
    have h1 := inv_add_one_le_millsRatio hu_pos.le
    have h2 : (2 / 3) * (1 / u) ≤ 1 / (u + 1) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact h2.trans h1
  have hu2 : u ^ 2 / 2 = d ^ 2 / (2 * vs) := by
    dsimp only [u]; rw [div_pow, Real.sq_sqrt hvs.le]; ring
  have hpref : (2 / 3) * (vs / d) * (Real.sqrt (2 * Real.pi * vs))⁻¹ =
      (2 / 3) * (1 / u) / Real.sqrt (2 * Real.pi) := by
    have hsq : Real.sqrt (2 * Real.pi * vs) = Real.sqrt (2 * Real.pi) * Real.sqrt vs :=
      Real.sqrt_mul (by positivity) vs
    have hvs_eq : vs = Real.sqrt vs * Real.sqrt vs := (Real.mul_self_sqrt hvs.le).symm
    dsimp only [u]
    rw [hsq, mul_inv]
    nth_rw 1 [hvs_eq]
    field_simp [hd_pos.ne', hsvs.ne', hpi_pos.ne']
  rw [hQ, hu2]
  calc (2 / 3) * (vs / d) *
          ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(d ^ 2 / (2 * vs))))
      = ((2 / 3) * (1 / u) / Real.sqrt (2 * Real.pi)) * Real.exp (-(d ^ 2 / (2 * vs))) := by
        rw [← mul_assoc, hpref]
    _ = Real.exp (-(d ^ 2 / (2 * vs))) * ((2 / 3) * (1 / u) / Real.sqrt (2 * Real.pi)) := by ring
    _ ≤ Real.exp (-(d ^ 2 / (2 * vs))) * (millsRatio u / Real.sqrt (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm hpi_pos.le) (Real.exp_pos _).le

private lemma exp_neg_two_eta_sq_le_mul_gaussianQ {η vs d : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hη : 0 < η) (hvs_ge : (n : ℝ) ≤ vs)
    (hd_lo : 2 * Real.sqrt vs < d) (hd_hi : d ≤ η * (n : ℝ)) :
    Real.exp (-2 * η ^ 2 * (n : ℝ)) ≤
      (4 / (η ^ 3 * (n : ℝ))) * gaussianQ (d / Real.sqrt vs) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hvs_pos : 0 < vs := by linarith
  have hsvs_ge : Real.sqrt (n : ℝ) ≤ Real.sqrt vs := Real.sqrt_le_sqrt hvs_ge
  have hd_pos : 0 < d := by linarith [Real.sqrt_pos.mpr hvs_pos]
  have hpi_le : Real.sqrt (2 * Real.pi) ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have hsn_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨hn_pos.le, by nlinarith⟩
  have hQ_lo := gaussianQ_ge_two_thirds_vs_div_d_mul_phi hvs_pos hd_lo
  have hpref_ge : 2 / (9 * η * (n : ℝ)) ≤
      (2 / 3) * (vs / d) * (Real.sqrt (2 * Real.pi * vs))⁻¹ := by
    have hsq : Real.sqrt (2 * Real.pi * vs) = Real.sqrt (2 * Real.pi) * Real.sqrt vs :=
      Real.sqrt_mul (by positivity) vs
    have hvs_eq : vs = Real.sqrt vs * Real.sqrt vs := (Real.mul_self_sqrt hvs_pos.le).symm
    have hsimp : (2 / 3) * (vs / d) * (Real.sqrt (2 * Real.pi * vs))⁻¹ =
        2 * Real.sqrt vs / (3 * Real.sqrt (2 * Real.pi) * d) := by
      rw [hsq]
      nth_rw 1 [hvs_eq]
      have hne1 : Real.sqrt vs ≠ 0 := (Real.sqrt_pos.mpr hvs_pos).ne'
      have hne2 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hd_pos.ne', hne1, hne2]
    rw [hsimp, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 3 * Real.sqrt (2 * Real.pi) * d ≤ 9 * (η * (n : ℝ)) := by
      have ha : 3 * Real.sqrt (2 * Real.pi) ≤ 9 := by linarith
      exact mul_le_mul ha hd_hi hd_pos.le (by norm_num)
    have h2 : 1 ≤ Real.sqrt vs := by
      have : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
      linarith
    have h3 : 9 * η * (n : ℝ) * 1 ≤ 9 * η * (n : ℝ) * Real.sqrt vs :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith [h1, h3]
  have hexp_ge : Real.exp (-(η ^ 2 / 2 * (n : ℝ))) ≤ Real.exp (-(d ^ 2 / (2 * vs))) := by
    refine Real.exp_le_exp.mpr ?_
    have hd2 : d ^ 2 ≤ η ^ 2 * (n : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ hd_pos.le hd_hi 2; simpa [mul_pow] using h
    have hdiv : d ^ 2 / (2 * vs) ≤ η ^ 2 / 2 * (n : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : η ^ 2 / 2 * (n : ℝ) * (2 * (n : ℝ)) ≤ η ^ 2 / 2 * (n : ℝ) * (2 * vs) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith [show η ^ 2 / 2 * (n : ℝ) * (2 * (n : ℝ)) = η ^ 2 * (n : ℝ) ^ 2 by ring]
    linarith
  have hQ_exp : (2 / (9 * η * (n : ℝ))) * Real.exp (-(η ^ 2 / 2 * (n : ℝ))) ≤
      gaussianQ (d / Real.sqrt vs) := by
    refine (mul_le_mul hpref_ge hexp_ge (Real.exp_pos _).le (by positivity)).trans ?_
    simpa only [mul_assoc] using hQ_lo
  have hdecay : Real.exp (-(3 / 2 * η ^ 2 * (n : ℝ))) ≤ 8 / (9 * η ^ 4 * (n : ℝ) ^ 2) := by
    set z : ℝ := 3 / 2 * η ^ 2 * (n : ℝ)
    have hz : 0 < z := by dsimp only [z]; positivity
    have hsum := Real.sum_le_exp_of_nonneg hz.le 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    have hpow : z ^ 2 / 2 ≤ Real.exp z := by norm_num at hsum; linarith
    have hinv : Real.exp (-z) ≤ 2 / z ^ 2 := by
      rw [Real.exp_neg]
      calc (Real.exp z)⁻¹ ≤ (z ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hpow
        _ = 2 / z ^ 2 := by field_simp [hz.ne']
    have heq : 2 / z ^ 2 = 8 / (9 * η ^ 4 * (n : ℝ) ^ 2) := by
      dsimp only [z]; field_simp [hη.ne', hn_pos.ne']; ring
    rwa [heq] at hinv
  have hsplit : Real.exp (-2 * η ^ 2 * (n : ℝ)) =
      Real.exp (-(3 / 2 * η ^ 2 * (n : ℝ))) * Real.exp (-(η ^ 2 / 2 * (n : ℝ))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  calc Real.exp (-(3 / 2 * η ^ 2 * (n : ℝ))) * Real.exp (-(η ^ 2 / 2 * (n : ℝ)))
      ≤ (8 / (9 * η ^ 4 * (n : ℝ) ^ 2)) * Real.exp (-(η ^ 2 / 2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hdecay (Real.exp_pos _).le
    _ = (4 / (η ^ 3 * (n : ℝ))) *
          ((2 / (9 * η * (n : ℝ))) * Real.exp (-(η ^ 2 / 2 * (n : ℝ)))) := by
        field_simp [hη.ne', hn_pos.ne']; ring
    _ ≤ (4 / (η ^ 3 * (n : ℝ))) * gaussianQ (d / Real.sqrt vs) :=
        mul_le_mul_of_nonneg_left hQ_exp (by positivity)

private lemma stage2CondCdf_center_error
    (M : GaussianMixtureTruncation ν t₀) {n : ℕ} (hn : 1 ≤ n) {s a c₂ CE CF d : ℝ}
    (hCE : 0 < CE) (hCF : 0 < CF) (hCE_c2 : CE * c₂ ^ 2 ≤ 1 / 256)
    (hCF_n : CF / (n : ℝ) ≤ 1) (ha_ge : 1 / 2 ≤ a) (ha_le : a ≤ 2)
    (hd0 : 0 ≤ d) (hd_c2 : d ≤ c₂ * (n : ℝ))
    (hsand : ∀ t : ℝ, |t| ≤ c₂ * (n : ℝ) →
      let vs : ℝ := 2 * (n : ℝ) * a
      ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(t ^ 2 / (2 * vs)))) *
          Real.exp (-(CF / (n : ℝ) + CE * t ^ 4 / (n : ℝ) ^ 3)) ≤
        stage2CondDensity M n s t ∧
      stage2CondDensity M n s t ≤
        ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(t ^ 2 / (2 * vs)))) *
          Real.exp (CF / (n : ℝ) + CE * t ^ 4 / (n : ℝ) ^ 3)) :
    |stage2CondCdf M n s d - cdf (gaussianReal 0 (2 * (n : ℝ) * a).toNNReal) d| ≤
      (6 * CF + 3072 * CE) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set vs : ℝ := 2 * (n : ℝ) * a
  have hvs_pos : 0 < vs := by dsimp only [vs]; nlinarith
  have hvs_le : vs ≤ 4 * (n : ℝ) := by dsimp only [vs]; nlinarith
  set φ : ℝ → ℝ := fun t ↦
    (Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(t ^ 2 / (2 * vs)))
  have hφ_int : Integrable φ volume := integrable_gaussian_scaled hvs_pos
  have hf_int : Integrable (stage2CondDensity M n s) volume :=
    integrable_stage2CondDensity M n s
  have hvs_ne : vs.toNNReal ≠ 0 := by
    intro h
    exact hvs_pos.ne' (by simpa [Real.coe_toNNReal vs hvs_pos.le] using congrArg NNReal.toReal h)
  have hcdf_g0 : cdf (gaussianReal 0 vs.toNNReal) 0 = 1 / 2 := by
    have h := cdf_gaussianReal_zero_neg hvs_ne 0
    rw [neg_zero] at h; linarith
  have hsplit_f : stage2CondCdf M n s d - 1 / 2 =
      ∫ t in Ioc 0 d, stage2CondDensity M n s t := by
    have h0 : stage2CondCdf M n s 0 = 1 / 2 := stage2CondCdf_zero M hn s
    have h1 : (∫ t in Iic (0 : ℝ), stage2CondDensity M n s t) +
        ∫ t in Ioc 0 d, stage2CondDensity M n s t =
        ∫ t in Iic d, stage2CondDensity M n s t := by
      rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hf_int.integrableOn hf_int.integrableOn, Iic_union_Ioc_eq_Iic hd0]
    rw [← stage2CondCdf_def, ← stage2CondCdf_def, h0] at h1
    linarith
  have hsplit_φ : cdf (gaussianReal 0 vs.toNNReal) d - 1 / 2 = ∫ t in Ioc 0 d, φ t := by
    have h1 : (∫ t in Iic (0 : ℝ), φ t) + ∫ t in Ioc 0 d, φ t = ∫ t in Iic d, φ t := by
      rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hφ_int.integrableOn hφ_int.integrableOn, Iic_union_Ioc_eq_Iic hd0]
    rw [integral_gaussian_scaled_Iic hvs_pos 0, integral_gaussian_scaled_Iic hvs_pos d,
      hcdf_g0] at h1
    linarith
  have hdiff_eq : stage2CondCdf M n s d - cdf (gaussianReal 0 vs.toNNReal) d =
      ∫ t in Ioc 0 d, (stage2CondDensity M n s t - φ t) := by
    rw [integral_sub hf_int.integrableOn hφ_int.integrableOn]; linarith
  rw [hdiff_eq]
  have hpt : ∀ t ∈ Ioc 0 d,
      ‖stage2CondDensity M n s t - φ t‖ ≤
        (3 * CF / (n : ℝ)) *
          ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(3 * t ^ 2 / (8 * vs)))) +
        (3 * CE / (n : ℝ) ^ 3) *
          (t ^ 4 * ((Real.sqrt (2 * Real.pi * vs))⁻¹ *
            Real.exp (-(3 * t ^ 2 / (8 * vs))))) := fun t ht ↦ by
    have ht_abs : |t| ≤ c₂ * (n : ℝ) := by
      rw [abs_of_pos ht.1]; exact ht.2.trans hd_c2
    have hst := hsand t ht_abs
    dsimp only at hst
    set e : ℝ := CF / (n : ℝ) + CE * t ^ 4 / (n : ℝ) ^ 3
    have he_nn : 0 ≤ e := by dsimp only [e]; positivity
    have hsub := abs_sub_le_of_exp_sandwich (by positivity) he_nn hst.1 hst.2
    have he_up : e ≤ 1 + t ^ 2 / (8 * vs) := by
      have ht2 : t ^ 2 ≤ c₂ ^ 2 * (n : ℝ) ^ 2 := by
        rw [← sq_abs t, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg t) ht_abs 2
      have hqt : CE * t ^ 4 / (n : ℝ) ^ 3 ≤ t ^ 2 / (8 * vs) := by
        have h1 : CE * t ^ 4 / (n : ℝ) ^ 3 =
            (CE * (t ^ 2 / (n : ℝ) ^ 2)) * (t ^ 2 / (n : ℝ)) := by
          field_simp [hn_pos.ne']
        have h2 : CE * (t ^ 2 / (n : ℝ) ^ 2) ≤ 1 / 256 := by
          have ht2' : t ^ 2 / (n : ℝ) ^ 2 ≤ c₂ ^ 2 := (div_le_iff₀ (by positivity)).mpr ht2
          exact (mul_le_mul_of_nonneg_left ht2' hCE.le).trans hCE_c2
        have h3 : (1 / 256 : ℝ) * (t ^ 2 / (n : ℝ)) ≤ t ^ 2 / (8 * vs) := by
          have hlhs : (1 / 256 : ℝ) * (t ^ 2 / (n : ℝ)) = t ^ 2 / (256 * (n : ℝ)) := by ring
          rw [hlhs, div_le_div_iff₀ (by positivity) (by positivity)]
          have h4 : t ^ 2 * (8 * vs) ≤ t ^ 2 * (32 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
          have htn_nn : 0 ≤ t ^ 2 * (n : ℝ) := by positivity
          linarith
        rw [h1]
        exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans h3
      dsimp only [e]; linarith
    have hexp_φ : φ t * Real.exp e ≤
        3 * ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(3 * t ^ 2 / (8 * vs)))) := by
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hprod : Real.exp (-(t ^ 2 / (2 * vs))) * Real.exp (1 + t ^ 2 / (8 * vs)) =
          Real.exp 1 * Real.exp (-(3 * t ^ 2 / (8 * vs))) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hvs_pos.ne']; ring
      dsimp only [φ]
      calc (Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(t ^ 2 / (2 * vs))) * Real.exp e
          ≤ (Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(t ^ 2 / (2 * vs))) *
              Real.exp (1 + t ^ 2 / (8 * vs)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he_up) (by positivity)
        _ = (Real.sqrt (2 * Real.pi * vs))⁻¹ *
              (Real.exp (-(t ^ 2 / (2 * vs))) * Real.exp (1 + t ^ 2 / (8 * vs))) := by ring
        _ = Real.exp 1 * ((Real.sqrt (2 * Real.pi * vs))⁻¹ *
              Real.exp (-(3 * t ^ 2 / (8 * vs)))) := by rw [hprod]; ring
        _ ≤ 3 * ((Real.sqrt (2 * Real.pi * vs))⁻¹ *
              Real.exp (-(3 * t ^ 2 / (8 * vs)))) :=
            mul_le_mul_of_nonneg_right he1 (by positivity)
    rw [Real.norm_eq_abs]
    calc |stage2CondDensity M n s t - φ t|
        ≤ φ t * (e * Real.exp e) := hsub
      _ = e * (φ t * Real.exp e) := by ring
      _ ≤ e * (3 * ((Real.sqrt (2 * Real.pi * vs))⁻¹ *
            Real.exp (-(3 * t ^ 2 / (8 * vs))))) :=
          mul_le_mul_of_nonneg_left hexp_φ he_nn
      _ = (3 * CF / (n : ℝ)) *
            ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(3 * t ^ 2 / (8 * vs)))) +
          (3 * CE / (n : ℝ) ^ 3) *
            (t ^ 4 * ((Real.sqrt (2 * Real.pi * vs))⁻¹ *
              Real.exp (-(3 * t ^ 2 / (8 * vs))))) := by dsimp only [e]; ring
  have hg1_int : Integrable (fun t : ℝ ↦
      (Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(3 * t ^ 2 / (8 * vs)))) volume := by
    have h4v : 0 < 4 * vs := by positivity
    refine ((integrable_gaussian_scaled h4v).const_mul 2).mono' (by fun_prop)
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hsqrt : Real.sqrt (2 * Real.pi * (4 * vs)) = 2 * Real.sqrt (2 * Real.pi * vs) := by
      rw [show 2 * Real.pi * (4 * vs) = 2 ^ 2 * (2 * Real.pi * vs) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hexp : -(3 * t ^ 2 / (8 * vs)) ≤ -(t ^ 2 / (2 * (4 * vs))) := by
      have hnn : 0 ≤ t ^ 2 / (4 * vs) := by positivity
      have h2 : 3 * t ^ 2 / (8 * vs) - t ^ 2 / (2 * (4 * vs)) = t ^ 2 / (4 * vs) := by
        field_simp [hvs_pos.ne']; ring
      linarith
    have hinv : (Real.sqrt (2 * Real.pi * vs))⁻¹ =
        2 * (Real.sqrt (2 * Real.pi * (4 * vs)))⁻¹ := by rw [hsqrt, mul_inv]; ring
    rw [hinv, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
      (by positivity)) (by norm_num)
  have hdom_all : Integrable (fun t : ℝ ↦
      (3 * CF / (n : ℝ)) *
        ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(3 * t ^ 2 / (8 * vs)))) +
      (3 * CE / (n : ℝ) ^ 3) *
        (t ^ 4 * ((Real.sqrt (2 * Real.pi * vs))⁻¹ *
          Real.exp (-(3 * t ^ 2 / (8 * vs)))))) volume :=
    (hg1_int.const_mul _).add ((integrable_pow4_exp_neg_sq hvs_pos).const_mul _)
  have hnorm := norm_integral_le_integral_norm
    (f := fun t ↦ stage2CondDensity M n s t - φ t) (μ := volume.restrict (Ioc 0 d))
  rw [Real.norm_eq_abs] at hnorm
  have hmono := setIntegral_mono_on (hf_int.sub hφ_int).norm.integrableOn hdom_all.integrableOn
    measurableSet_Ioc hpt
  have hsub_all := setIntegral_le_integral (s := Ioc 0 d)
    hdom_all (ae_of_all _ fun t ↦ by positivity)
  have hval : ∫ t : ℝ, ((3 * CF / (n : ℝ)) *
        ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(3 * t ^ 2 / (8 * vs)))) +
      (3 * CE / (n : ℝ) ^ 3) *
        (t ^ 4 * ((Real.sqrt (2 * Real.pi * vs))⁻¹ *
          Real.exp (-(3 * t ^ 2 / (8 * vs)))))) ≤ (6 * CF + 3072 * CE) / (n : ℝ) := by
    rw [integral_add (hg1_int.const_mul _) ((integrable_pow4_exp_neg_sq hvs_pos).const_mul _),
      integral_const_mul (3 * CF / (n : ℝ)),
      integral_const_mul (3 * CE / (n : ℝ) ^ 3)]
    have h1 := integral_gaussian_three_eighths_le hvs_pos
    have h2 := integral_pow4_mul_gaussian_three_eighths_le hvs_pos
    have hvs2 : 64 * vs ^ 2 / (n : ℝ) ^ 3 ≤ 1024 / (n : ℝ) := by
      have hsq : vs ^ 2 ≤ 16 * (n : ℝ) ^ 2 := by nlinarith [hvs_le, hvs_pos]
      rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
    calc (3 * CF / (n : ℝ)) *
            (∫ t : ℝ, (Real.sqrt (2 * Real.pi * vs))⁻¹ *
              Real.exp (-(3 * t ^ 2 / (8 * vs)))) +
          (3 * CE / (n : ℝ) ^ 3) *
            (∫ t : ℝ, t ^ 4 * ((Real.sqrt (2 * Real.pi * vs))⁻¹ *
              Real.exp (-(3 * t ^ 2 / (8 * vs)))))
        ≤ (3 * CF / (n : ℝ)) * 2 + (3 * CE / (n : ℝ) ^ 3) * (64 * vs ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
            (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = 6 * CF / (n : ℝ) + (3 * CE) * (64 * vs ^ 2 / (n : ℝ) ^ 3) := by ring
      _ ≤ 6 * CF / (n : ℝ) + (3 * CE) * (1024 / (n : ℝ)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hvs2 (by positivity))
      _ = (6 * CF + 3072 * CE) / (n : ℝ) := by ring
  exact hnorm.trans (hmono.trans (hsub_all.trans hval))

private lemma stage2CondTail_rem_int_le {n : ℕ} {vs c₂ CE d : ℝ}
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hCE : 0 < CE) (hvs_pos : 0 < vs)
    (hvs_le : vs ≤ 4 * (n : ℝ)) (hd_lo : 2 * Real.sqrt vs < d) :
    ∫ t in Ioc d (c₂ * (n : ℝ)),
        (8 * CE * (t - d) ^ 4 / (n : ℝ) ^ 3) *
          (((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(d ^ 2 / (2 * vs)))) *
            Real.exp (-(d / vs) * (t - d))) ≤
      (9216 * CE / (n : ℝ)) * gaussianQ (d / Real.sqrt vs) := by
  have hd_pos : 0 < d := by linarith [Real.sqrt_pos.mpr hvs_pos]
  set φd : ℝ := (Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(d ^ 2 / (2 * vs)))
  set Q : ℝ := gaussianQ (d / Real.sqrt vs)
  have hQ_phi : (vs / d) * φd ≤ (3 / 2) * Q := by
    have h1 := gaussianQ_ge_two_thirds_vs_div_d_mul_phi hvs_pos hd_lo
    dsimp only [Q, φd] at h1 ⊢; linarith
  have hshift := setIntegral_Ioc_shift
    (f := fun r : ℝ ↦ (8 * CE * r ^ 4 / (n : ℝ) ^ 3) * (φd * Real.exp (-(d / vs) * r)))
    d (c₂ * (n : ℝ))
  rw [hshift]
  have hint_r : IntegrableOn (fun r : ℝ ↦ r ^ 4 * Real.exp (-(d / vs) * r)) (Ioi 0) := by
    have ha : 0 < d / vs := div_pos hd_pos hvs_pos
    have hdom : IntegrableOn
        (fun r : ℝ ↦ (384 / (d / vs) ^ 4) * Real.exp (-(d / vs / 2) * r)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(d / vs / 2) < 0) 0).const_mul _
    refine hdom.mono' (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ ?_)
    have hr0 : 0 < r := hr
    rw [Real.norm_of_nonneg (by positivity)]
    have hu : 0 ≤ (d / vs) * r / 2 := by positivity
    have hsum := Real.sum_le_exp_of_nonneg hu 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    have hpow : ((d / vs) * r / 2) ^ 4 / 24 ≤ Real.exp ((d / vs) * r / 2) := by
      have h1 : 0 ≤ (d / vs) * r / 2 := hu
      have h2 : 0 ≤ ((d / vs) * r / 2) ^ 2 / 2 := by positivity
      have h3 : 0 ≤ ((d / vs) * r / 2) ^ 3 / 6 := by positivity
      norm_num at hsum; linarith
    have hr4 : r ^ 4 ≤ (384 / (d / vs) ^ 4) * Real.exp ((d / vs) * r / 2) := by
      have h1 : ((d / vs) * r / 2) ^ 4 / 24 = r ^ 4 / (384 / (d / vs) ^ 4) := by
        field_simp [ha.ne']; ring
      rw [h1, div_le_iff₀ (by positivity)] at hpow; linarith
    have hexp : Real.exp ((d / vs) * r / 2) * Real.exp (-(d / vs) * r) =
        Real.exp (-(d / vs / 2) * r) := by rw [← Real.exp_add]; congr 1; ring
    calc r ^ 4 * Real.exp (-(d / vs) * r)
        ≤ (384 / (d / vs) ^ 4) * Real.exp ((d / vs) * r / 2) * Real.exp (-(d / vs) * r) :=
          mul_le_mul_of_nonneg_right hr4 (Real.exp_pos _).le
      _ = (384 / (d / vs) ^ 4) * (Real.exp ((d / vs) * r / 2) * Real.exp (-(d / vs) * r)) := by
          ring
      _ = (384 / (d / vs) ^ 4) * Real.exp (-(d / vs / 2) * r) := by rw [hexp]
  have hfactor : ∀ r : ℝ,
      (8 * CE * r ^ 4 / (n : ℝ) ^ 3) * (φd * Real.exp (-(d / vs) * r)) =
      (8 * CE / (n : ℝ) ^ 3 * φd) * (r ^ 4 * Real.exp (-(d / vs) * r)) := fun r ↦ by ring
  simp_rw [hfactor]
  rw [integral_const_mul]
  have hsub : ∫ r in Ioc 0 (c₂ * (n : ℝ) - d), r ^ 4 * Real.exp (-(d / vs) * r) ≤
      ∫ r in Ioi (0 : ℝ), r ^ 4 * Real.exp (-(d / vs) * r) :=
    setIntegral_mono_set hint_r (ae_of_all _ fun r ↦ by positivity)
      (Eventually.of_forall fun r hr ↦ hr.1)
  have hIoi := integral_pow4_exp_neg_Ioi_le (div_pos hd_pos hvs_pos)
  have hvsd4 : (vs / d) ^ 4 ≤ (n : ℝ) ^ 2 := by
    have h1 : 4 * vs ≤ d ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hd_lo.le 2
      rw [mul_pow, Real.sq_sqrt hvs_pos.le] at this; linarith
    have h2 : (vs / d) ^ 2 ≤ vs / 4 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [h1, hvs_pos]
    have h3 : (vs / d) ^ 4 ≤ (vs / 4) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h2 2
      rwa [← pow_mul] at this
    have h4 : (vs / 4) ^ 2 ≤ (n : ℝ) ^ 2 := by
      have : vs / 4 ≤ (n : ℝ) := by linarith
      exact pow_le_pow_left₀ (by positivity) this 2
    exact h3.trans h4
  have h5eq : 768 / (d / vs) ^ 5 = 768 * (vs / d) ^ 4 * (vs / d) := by
    field_simp [hd_pos.ne', hvs_pos.ne']
  calc (8 * CE / (n : ℝ) ^ 3 * φd) *
          ∫ r in Ioc 0 (c₂ * (n : ℝ) - d), r ^ 4 * Real.exp (-(d / vs) * r)
      ≤ (8 * CE / (n : ℝ) ^ 3 * φd) * (768 / (d / vs) ^ 5) :=
        mul_le_mul_of_nonneg_left (hsub.trans hIoi) (by dsimp only [φd]; positivity)
    _ = (6144 * CE / (n : ℝ) ^ 3) * (vs / d) ^ 4 * ((vs / d) * φd) := by rw [h5eq]; ring
    _ ≤ (6144 * CE / (n : ℝ) ^ 3) * (n : ℝ) ^ 2 * ((3 / 2) * Q) := by
        have h1 := mul_le_mul_of_nonneg_left hvsd4
          (by positivity : 0 ≤ 6144 * CE / (n : ℝ) ^ 3)
        exact mul_le_mul h1 hQ_phi (by dsimp only [φd]; positivity) (by positivity)
    _ = (9216 * CE / (n : ℝ)) * Q := by field_simp [hn_pos.ne']; ring

private lemma stage2CondTail_pointwise_helpers {n : ℕ} {vs c₂ CE d t : ℝ}
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hCE : 0 < CE) (hCE_c2 : CE * c₂ ^ 2 ≤ 1 / 256)
    (hvs_pos : 0 < vs) (hvs_le : vs ≤ 4 * (n : ℝ)) (hd0 : 0 ≤ d) :
    t ^ 4 ≤ 8 * d ^ 4 + 8 * (t - d) ^ 4 ∧
    (Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(t ^ 2 / (2 * vs))) =
      ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(d ^ 2 / (2 * vs)))) *
        Real.exp (-(d / vs) * (t - d)) * Real.exp (-((t - d) ^ 2 / (2 * vs))) ∧
    (t ∈ Ioc d (c₂ * (n : ℝ)) →
      8 * CE * (t - d) ^ 4 / (n : ℝ) ^ 3 ≤ (t - d) ^ 2 / (2 * vs)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : t ^ 2 ≤ 2 * d ^ 2 + 2 * (t - d) ^ 2 := by nlinarith [sq_nonneg (2 * d - t)]
    have h2 : t ^ 4 ≤ (2 * d ^ 2 + 2 * (t - d) ^ 2) ^ 2 := by
      have := pow_le_pow_left₀ (sq_nonneg t) h1 2; simpa [← pow_mul] using this
    nlinarith [sq_nonneg (d ^ 2 - (t - d) ^ 2), h2]
  · rw [mul_assoc _ (Real.exp _), mul_assoc _ (Real.exp _), ← Real.exp_add, ← Real.exp_add]
    congr 2; field_simp [hvs_pos.ne']; ring
  · intro ht
    have hr0 : 0 ≤ t - d := by linarith [ht.1]
    have hr_le : t - d ≤ c₂ * (n : ℝ) := by linarith [ht.2, hd0]
    have hr2 : (t - d) ^ 2 ≤ c₂ ^ 2 * (n : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ hr0 hr_le 2; simpa [mul_pow] using this
    have h1 : 8 * CE * (t - d) ^ 4 / (n : ℝ) ^ 3 =
        8 * (CE * ((t - d) ^ 2 / (n : ℝ) ^ 2)) * ((t - d) ^ 2 / (n : ℝ)) := by
      field_simp [hn_pos.ne']
    have h2 : CE * ((t - d) ^ 2 / (n : ℝ) ^ 2) ≤ 1 / 256 := by
      have hr2' : (t - d) ^ 2 / (n : ℝ) ^ 2 ≤ c₂ ^ 2 :=
        (div_le_iff₀ (by positivity)).mpr hr2
      exact (mul_le_mul_of_nonneg_left hr2' hCE.le).trans hCE_c2
    have h3 : (8 * (1 / 256 : ℝ)) * ((t - d) ^ 2 / (n : ℝ)) ≤ (t - d) ^ 2 / (2 * vs) := by
      have hlhs : (8 * (1 / 256 : ℝ)) * ((t - d) ^ 2 / (n : ℝ)) =
          (t - d) ^ 2 / (32 * (n : ℝ)) := by ring
      rw [hlhs, div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 : (t - d) ^ 2 * (2 * vs) ≤ (t - d) ^ 2 * (8 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      have hnn : 0 ≤ (t - d) ^ 2 * (n : ℝ) := by positivity
      linarith
    rw [h1]
    exact (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans h3

private lemma stage2CondTail_rel_bounds
    (M : GaussianMixtureTruncation ν t₀) {n : ℕ} (hn : 1 ≤ n) {s a c₂ η CE CF Cout d : ℝ}
    (hη : 0 < η) (hCE : 0 < CE) (hCF : 0 < CF) (hCout : 0 < Cout)
    (hc2_eq : c₂ = 4 * η) (hCE_c2 : CE * c₂ ^ 2 ≤ 1 / 256)
    (ha_ge : 1 / 2 ≤ a) (ha_le : a ≤ 2)
    (hd_lo : 2 * Real.sqrt (2 * (n : ℝ) * a) < d)
    (hd_hi : d ≤ min (c₂ / 2) η * (n : ℝ))
    (hn_tail : (8 / η ^ 3 + 9216 * CE) / (n : ℝ) ≤ 1 / 2)
    (hsand : ∀ t : ℝ, |t| ≤ c₂ * (n : ℝ) →
      let vs : ℝ := 2 * (n : ℝ) * a
      ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(t ^ 2 / (2 * vs)))) *
          Real.exp (-(CF / (n : ℝ) + CE * t ^ 4 / (n : ℝ) ^ 3)) ≤
        stage2CondDensity M n s t ∧
      stage2CondDensity M n s t ≤
        ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(t ^ 2 / (2 * vs)))) *
          Real.exp (CF / (n : ℝ) + CE * t ^ 4 / (n : ℝ) ^ 3))
    (hout : ∫ t in Ioi (c₂ * (n : ℝ)), stage2CondDensity M n s t ≤
      Cout * Real.exp (-2 * η ^ 2 * (n : ℝ))) :
    let vs : ℝ := 2 * (n : ℝ) * a
    let CT : ℝ := CF + 18432 * CE + 16 / η ^ 3 + 4 * Cout / η ^ 3
    Real.exp (-CT * (1 / (n : ℝ) + d ^ 4 / (n : ℝ) ^ 3)) * gaussianQ (d / Real.sqrt vs) ≤
      1 - stage2CondCdf M n s d ∧
    1 - stage2CondCdf M n s d ≤
      Real.exp (CT * (1 / (n : ℝ) + d ^ 4 / (n : ℝ) ^ 3)) * gaussianQ (d / Real.sqrt vs) := by
  intro vs CT
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hvs_ge : (n : ℝ) ≤ vs := by dsimp only [vs]; nlinarith
  have hvs_le : vs ≤ 4 * (n : ℝ) := by dsimp only [vs]; nlinarith
  have hvs_pos : 0 < vs := by linarith
  have hd_pos : 0 < d := by linarith [Real.sqrt_pos.mpr hvs_pos]
  have hd_c2_half : d ≤ (c₂ / 2) * (n : ℝ) :=
    hd_hi.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn_pos.le)
  have hd_η : d ≤ η * (n : ℝ) :=
    hd_hi.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn_pos.le)
  have hc2_pos : 0 < c₂ := by linarith
  have hd_le_c2 : d ≤ c₂ * (n : ℝ) := by nlinarith [hd_c2_half, hc2_pos, hn_pos]
  set φ : ℝ → ℝ := fun t ↦
    (Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(t ^ 2 / (2 * vs)))
  have hφ_int : Integrable φ volume := integrable_gaussian_scaled hvs_pos
  have hf_int : Integrable (stage2CondDensity M n s) volume :=
    integrable_stage2CondDensity M n s
  set Q : ℝ := gaussianQ (d / Real.sqrt vs)
  have hQ_eq : ∫ t in Ioi d, φ t = Q := integral_gaussian_scaled_Ioi hvs_pos d
  have hQ_pos : 0 < Q := by
    have h1 := gaussianQ_ge_two_thirds_vs_div_d_mul_phi hvs_pos hd_lo
    have h2 : 0 < (2 / 3) * (vs / d) * φ d := by dsimp only [φ]; positivity
    exact h2.trans_le h1
  have hQ_phi : (vs / d) * φ d ≤ (3 / 2) * Q := by
    have h1 := gaussianQ_ge_two_thirds_vs_div_d_mul_phi hvs_pos hd_lo
    dsimp only [Q, φ] at h1 ⊢; linarith
  have hexp_Q : Real.exp (-2 * η ^ 2 * (n : ℝ)) ≤ (4 / (η ^ 3 * (n : ℝ))) * Q :=
    exp_neg_two_eta_sq_le_mul_gaussianQ hn hη hvs_ge hd_lo hd_η
  have h1sub : 1 - stage2CondCdf M n s d = ∫ t in Ioi d, stage2CondDensity M n s t := by
    have hsum : (∫ t in Iic d, stage2CondDensity M n s t) +
        ∫ t in Ioi d, stage2CondDensity M n s t = 1 := by
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hf_int.integrableOn hf_int.integrableOn, Iic_union_Ioi, setIntegral_univ,
        integral_stage2CondDensity_eq_one M hn s]
    rw [stage2CondCdf_def]; linarith
  have hsplit_f : ∫ t in Ioi d, stage2CondDensity M n s t =
      (∫ t in Ioc d (c₂ * (n : ℝ)), stage2CondDensity M n s t) +
      ∫ t in Ioi (c₂ * (n : ℝ)), stage2CondDensity M n s t := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
      hf_int.integrableOn hf_int.integrableOn, Ioc_union_Ioi_eq_Ioi hd_le_c2]
  have hsplit_φ : Q =
      (∫ t in Ioc d (c₂ * (n : ℝ)), φ t) + ∫ t in Ioi (c₂ * (n : ℝ)), φ t := by
    rw [← hQ_eq, ← setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
      hφ_int.integrableOn hφ_int.integrableOn, Ioc_union_Ioi_eq_Ioi hd_le_c2]
  have hrem_int := stage2CondTail_rem_int_le hn_pos hCE hvs_pos hvs_le hd_lo (c₂ := c₂)
  have ht4_le : ∀ t : ℝ, t ^ 4 ≤ 8 * d ^ 4 + 8 * (t - d) ^ 4 := fun t ↦
    (stage2CondTail_pointwise_helpers hn_pos hCE hCE_c2 hvs_pos hvs_le hd_pos.le (t := t)).1
  have hφ_shift : ∀ t : ℝ,
      φ t = φ d * Real.exp (-(d / vs) * (t - d)) * Real.exp (-((t - d) ^ 2 / (2 * vs))) :=
    fun t ↦
      (stage2CondTail_pointwise_helpers hn_pos hCE hCE_c2 hvs_pos hvs_le hd_pos.le (t := t)).2.1
  have h8CE_r : ∀ t ∈ Ioc d (c₂ * (n : ℝ)),
      8 * CE * (t - d) ^ 4 / (n : ℝ) ^ 3 ≤ (t - d) ^ 2 / (2 * vs) := fun t ht ↦
    (stage2CondTail_pointwise_helpers hn_pos hCE hCE_c2 hvs_pos hvs_le hd_pos.le (t := t)).2.2 ht
  have hint_shift_rem : IntegrableOn
      (fun t : ℝ ↦ (8 * CE * (t - d) ^ 4 / (n : ℝ) ^ 3) *
        (φ d * Real.exp (-(d / vs) * (t - d)))) (Ioc d (c₂ * (n : ℝ))) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [h1sub]
  constructor
  · -- Lower bound on `∫ t in Ioi d, stage2CondDensity M n s t`
    have hout_φ : ∫ t in Ioi (c₂ * (n : ℝ)), φ t ≤ (8 / (η ^ 3 * (n : ℝ))) * Q := by
      rw [integral_gaussian_scaled_Ioi hvs_pos]
      have h1 := gaussianQ_le_two_mul_exp (by positivity : 0 ≤ c₂ * (n : ℝ) / Real.sqrt vs)
      have hsq : (c₂ * (n : ℝ) / Real.sqrt vs) ^ 2 / 2 =
          c₂ ^ 2 * (n : ℝ) ^ 2 / (2 * vs) := by
        rw [div_pow, Real.sq_sqrt hvs_pos.le]; ring
      rw [hsq] at h1
      have hge : 2 * η ^ 2 * (n : ℝ) ≤ c₂ ^ 2 * (n : ℝ) ^ 2 / (2 * vs) := by
        rw [le_div_iff₀ (by positivity), hc2_eq]
        have hm := mul_le_mul_of_nonneg_left (show 2 * vs ≤ 8 * (n : ℝ) by linarith)
          (by positivity : 0 ≤ 2 * η ^ 2 * (n : ℝ))
        have hid : 2 * η ^ 2 * (n : ℝ) * (8 * (n : ℝ)) =
            (4 * η) ^ 2 * (n : ℝ) ^ 2 := by ring
        linarith
      have h2 : 2 * Real.exp (-(c₂ ^ 2 * (n : ℝ) ^ 2 / (2 * vs))) ≤
          2 * Real.exp (-2 * η ^ 2 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      calc gaussianQ (c₂ * (n : ℝ) / Real.sqrt vs)
          ≤ 2 * Real.exp (-2 * η ^ 2 * (n : ℝ)) := h1.trans h2
        _ ≤ 2 * ((4 / (η ^ 3 * (n : ℝ))) * Q) := mul_le_mul_of_nonneg_left hexp_Q (by norm_num)
        _ = (8 / (η ^ 3 * (n : ℝ))) * Q := by ring
    have hpt_lo : ∀ t ∈ Ioc d (c₂ * (n : ℝ)),
        Real.exp (-(CF / (n : ℝ) + 8 * CE * d ^ 4 / (n : ℝ) ^ 3)) *
          (φ t - (8 * CE * (t - d) ^ 4 / (n : ℝ) ^ 3) *
            (φ d * Real.exp (-(d / vs) * (t - d)))) ≤
          stage2CondDensity M n s t := fun t ht ↦ by
      have ht_abs : |t| ≤ c₂ * (n : ℝ) := by
        rw [abs_of_pos (by linarith [ht.1])]; exact ht.2
      have hlo := (hsand t ht_abs).1
      have hexp_ge : Real.exp (-(CF / (n : ℝ) + 8 * CE * d ^ 4 / (n : ℝ) ^ 3)) *
          Real.exp (-(8 * CE * (t - d) ^ 4 / (n : ℝ) ^ 3)) ≤
          Real.exp (-(CF / (n : ℝ) + CE * t ^ 4 / (n : ℝ) ^ 3)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hmul := mul_le_mul_of_nonneg_left (ht4_le t)
          (by positivity : 0 ≤ CE / (n : ℝ) ^ 3)
        have h1 : CE / (n : ℝ) ^ 3 * t ^ 4 = CE * t ^ 4 / (n : ℝ) ^ 3 := by ring
        have h2 : CE / (n : ℝ) ^ 3 * (8 * d ^ 4 + 8 * (t - d) ^ 4) =
            8 * CE * d ^ 4 / (n : ℝ) ^ 3 + 8 * CE * (t - d) ^ 4 / (n : ℝ) ^ 3 := by ring
        linarith
      have h1m : 1 - 8 * CE * (t - d) ^ 4 / (n : ℝ) ^ 3 ≤
          Real.exp (-(8 * CE * (t - d) ^ 4 / (n : ℝ) ^ 3)) := by
        linarith [Real.add_one_le_exp (-(8 * CE * (t - d) ^ 4 / (n : ℝ) ^ 3))]
      have hφ_le : φ t ≤ φ d * Real.exp (-(d / vs) * (t - d)) := by
        rw [hφ_shift t]
        have hle1 : Real.exp (-((t - d) ^ 2 / (2 * vs))) ≤ 1 := by
          refine Real.exp_le_one_iff.mpr ?_
          have : 0 ≤ (t - d) ^ 2 / (2 * vs) := by positivity
          linarith
        exact (mul_le_mul_of_nonneg_left hle1 (by dsimp only [φ]; positivity)).trans
          (by rw [mul_one])
      have hinner : φ t - (8 * CE * (t - d) ^ 4 / (n : ℝ) ^ 3) *
            (φ d * Real.exp (-(d / vs) * (t - d))) ≤
          φ t * Real.exp (-(8 * CE * (t - d) ^ 4 / (n : ℝ) ^ 3)) := by
        have ha : φ t * (1 - 8 * CE * (t - d) ^ 4 / (n : ℝ) ^ 3) ≤
            φ t * Real.exp (-(8 * CE * (t - d) ^ 4 / (n : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left h1m (by dsimp only [φ]; positivity)
        have hb : (8 * CE * (t - d) ^ 4 / (n : ℝ) ^ 3) * φ t ≤
            (8 * CE * (t - d) ^ 4 / (n : ℝ) ^ 3) *
              (φ d * Real.exp (-(d / vs) * (t - d))) :=
          mul_le_mul_of_nonneg_left hφ_le (by positivity)
        linarith
      calc Real.exp (-(CF / (n : ℝ) + 8 * CE * d ^ 4 / (n : ℝ) ^ 3)) *
              (φ t - (8 * CE * (t - d) ^ 4 / (n : ℝ) ^ 3) *
                (φ d * Real.exp (-(d / vs) * (t - d))))
          ≤ Real.exp (-(CF / (n : ℝ) + 8 * CE * d ^ 4 / (n : ℝ) ^ 3)) *
              (φ t * Real.exp (-(8 * CE * (t - d) ^ 4 / (n : ℝ) ^ 3))) :=
            mul_le_mul_of_nonneg_left hinner (Real.exp_pos _).le
        _ = φ t * (Real.exp (-(CF / (n : ℝ) + 8 * CE * d ^ 4 / (n : ℝ) ^ 3)) *
              Real.exp (-(8 * CE * (t - d) ^ 4 / (n : ℝ) ^ 3))) := by ring
        _ ≤ φ t * Real.exp (-(CF / (n : ℝ) + CE * t ^ 4 / (n : ℝ) ^ 3)) :=
            mul_le_mul_of_nonneg_left hexp_ge (by dsimp only [φ]; positivity)
        _ ≤ stage2CondDensity M n s t := hlo
    have hsub_f : ∫ t in Ioc d (c₂ * (n : ℝ)), stage2CondDensity M n s t ≤
        ∫ t in Ioi d, stage2CondDensity M n s t :=
      setIntegral_mono_set hf_int.integrableOn
        (ae_of_all _ (stage2CondDensity_nonneg M n s))
        (Eventually.of_forall fun t ht ↦ ht.1)
    have hmono := setIntegral_mono_on
      ((hφ_int.integrableOn.sub hint_shift_rem).const_mul _) hf_int.integrableOn
      measurableSet_Ioc hpt_lo
    rw [integral_const_mul] at hmono
    simp only [Pi.sub_apply] at hmono
    rw [integral_sub hφ_int.integrableOn hint_shift_rem] at hmono
    have hφ_in :
        Q * (1 - 8 / (η ^ 3 * (n : ℝ))) ≤ ∫ t in Ioc d (c₂ * (n : ℝ)), φ t := by
      linarith [hsplit_φ, hout_φ]
    have hbrack : (1 - (8 / η ^ 3 + 9216 * CE) / (n : ℝ)) * Q ≤
        (∫ t in Ioc d (c₂ * (n : ℝ)), φ t) -
          ∫ t in Ioc d (c₂ * (n : ℝ)),
            (8 * CE * (t - d) ^ 4 / (n : ℝ) ^ 3) * (φ d * Real.exp (-(d / vs) * (t - d))) := by
      have hid : Q * (1 - 8 / (η ^ 3 * (n : ℝ))) - (9216 * CE / (n : ℝ)) * Q =
          (1 - (8 / η ^ 3 + 9216 * CE) / (n : ℝ)) * Q := by
        field_simp [hη.ne', hn_pos.ne']; ring
      linarith [hφ_in, hrem_int, hid]
    have hexp_1m : Real.exp (-2 * ((8 / η ^ 3 + 9216 * CE) / (n : ℝ))) ≤
        1 - (8 / η ^ 3 + 9216 * CE) / (n : ℝ) :=
      exp_neg_two_mul_le_one_sub (by positivity) hn_tail
    calc Real.exp (-CT * (1 / (n : ℝ) + d ^ 4 / (n : ℝ) ^ 3)) * Q
        ≤ Real.exp (-(CF / (n : ℝ) + 8 * CE * d ^ 4 / (n : ℝ) ^ 3)) *
            Real.exp (-2 * ((8 / η ^ 3 + 9216 * CE) / (n : ℝ))) * Q := by
          rw [← Real.exp_add]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hQ_pos.le
          dsimp only [CT]
          have hnn1 : 0 ≤ 4 * Cout / η ^ 3 / (n : ℝ) := by positivity
          have hnn2 : 0 ≤ (CF + 18424 * CE + 16 / η ^ 3 + 4 * Cout / η ^ 3) *
              (d ^ 4 / (n : ℝ) ^ 3) := by positivity
          have hid : -(CF + 18432 * CE + 16 / η ^ 3 + 4 * Cout / η ^ 3) *
              (1 / (n : ℝ) + d ^ 4 / (n : ℝ) ^ 3) =
              -(CF / (n : ℝ) + 8 * CE * d ^ 4 / (n : ℝ) ^ 3) +
                -2 * ((8 / η ^ 3 + 9216 * CE) / (n : ℝ)) -
                4 * Cout / η ^ 3 / (n : ℝ) -
                (CF + 18424 * CE + 16 / η ^ 3 + 4 * Cout / η ^ 3) *
                  (d ^ 4 / (n : ℝ) ^ 3) := by ring
          linarith
      _ ≤ Real.exp (-(CF / (n : ℝ) + 8 * CE * d ^ 4 / (n : ℝ) ^ 3)) *
            ((1 - (8 / η ^ 3 + 9216 * CE) / (n : ℝ)) * Q) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hexp_1m hQ_pos.le) (Real.exp_pos _).le
      _ ≤ Real.exp (-(CF / (n : ℝ) + 8 * CE * d ^ 4 / (n : ℝ) ^ 3)) *
            ((∫ t in Ioc d (c₂ * (n : ℝ)), φ t) -
              ∫ t in Ioc d (c₂ * (n : ℝ)),
                (8 * CE * (t - d) ^ 4 / (n : ℝ) ^ 3) *
                  (φ d * Real.exp (-(d / vs) * (t - d)))) :=
          mul_le_mul_of_nonneg_left hbrack (Real.exp_pos _).le
      _ ≤ ∫ t in Ioc d (c₂ * (n : ℝ)), stage2CondDensity M n s t := hmono
      _ ≤ ∫ t in Ioi d, stage2CondDensity M n s t := hsub_f
  · -- Upper bound on `∫ t in Ioi d, stage2CondDensity M n s t`
    have hpt_hi : ∀ t ∈ Ioc d (c₂ * (n : ℝ)),
        stage2CondDensity M n s t ≤
          Real.exp (CF / (n : ℝ) + 8 * CE * d ^ 4 / (n : ℝ) ^ 3) *
            (φ t + (8 * CE * (t - d) ^ 4 / (n : ℝ) ^ 3) *
              (φ d * Real.exp (-(d / vs) * (t - d)))) := fun t ht ↦ by
      have ht_abs : |t| ≤ c₂ * (n : ℝ) := by
        rw [abs_of_pos (by linarith [ht.1])]; exact ht.2
      have hhi := (hsand t ht_abs).2
      set r4 : ℝ := 8 * CE * (t - d) ^ 4 / (n : ℝ) ^ 3
      have hr4_nn : 0 ≤ r4 := by dsimp only [r4]; positivity
      have hexp_le : Real.exp (CF / (n : ℝ) + CE * t ^ 4 / (n : ℝ) ^ 3) ≤
          Real.exp (CF / (n : ℝ) + 8 * CE * d ^ 4 / (n : ℝ) ^ 3) * Real.exp r4 := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hmul := mul_le_mul_of_nonneg_left (ht4_le t)
          (by positivity : 0 ≤ CE / (n : ℝ) ^ 3)
        have h1 : CE / (n : ℝ) ^ 3 * t ^ 4 = CE * t ^ 4 / (n : ℝ) ^ 3 := by ring
        have h2 : CE / (n : ℝ) ^ 3 * (8 * d ^ 4 + 8 * (t - d) ^ 4) =
            8 * CE * d ^ 4 / (n : ℝ) ^ 3 + r4 := by dsimp only [r4]; ring
        linarith
      have hexp_r4 : Real.exp r4 ≤ 1 + r4 * Real.exp r4 := by
        have h1 : Real.exp r4 - 1 ≤ r4 * Real.exp r4 := by
          have := abs_sub_le_of_exp_sandwich (A := 1) (y := Real.exp r4) (e := r4)
            (by norm_num) hr4_nn
            (by rw [one_mul]; exact Real.exp_le_exp.mpr (by linarith)) (by rw [one_mul])
          rw [one_mul, abs_of_nonneg (by linarith [Real.one_le_exp hr4_nn])] at this
          exact this
        linarith
      have hφ_exp : φ t * Real.exp r4 ≤ φ d * Real.exp (-(d / vs) * (t - d)) := by
        rw [hφ_shift t, mul_assoc, ← Real.exp_add]
        have hle1 : Real.exp (-((t - d) ^ 2 / (2 * vs)) + r4) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [h8CE_r t ht])
        exact (mul_le_mul_of_nonneg_left hle1 (by dsimp only [φ]; positivity)).trans
          (by rw [mul_one])
      have hinner : φ t * Real.exp r4 ≤ φ t + r4 * (φ d * Real.exp (-(d / vs) * (t - d))) := by
        calc φ t * Real.exp r4
            ≤ φ t * (1 + r4 * Real.exp r4) :=
              mul_le_mul_of_nonneg_left hexp_r4 (by dsimp only [φ]; positivity)
          _ = φ t + r4 * (φ t * Real.exp r4) := by ring
          _ ≤ φ t + r4 * (φ d * Real.exp (-(d / vs) * (t - d))) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hφ_exp hr4_nn)
      calc stage2CondDensity M n s t
          ≤ φ t * Real.exp (CF / (n : ℝ) + CE * t ^ 4 / (n : ℝ) ^ 3) := hhi
        _ ≤ φ t * (Real.exp (CF / (n : ℝ) + 8 * CE * d ^ 4 / (n : ℝ) ^ 3) * Real.exp r4) :=
            mul_le_mul_of_nonneg_left hexp_le (by dsimp only [φ]; positivity)
        _ = Real.exp (CF / (n : ℝ) + 8 * CE * d ^ 4 / (n : ℝ) ^ 3) * (φ t * Real.exp r4) := by
            ring
        _ ≤ Real.exp (CF / (n : ℝ) + 8 * CE * d ^ 4 / (n : ℝ) ^ 3) *
              (φ t + r4 * (φ d * Real.exp (-(d / vs) * (t - d)))) :=
            mul_le_mul_of_nonneg_left hinner (Real.exp_pos _).le
    have hmono := setIntegral_mono_on hf_int.integrableOn
      ((hφ_int.integrableOn.add hint_shift_rem).const_mul _) measurableSet_Ioc hpt_hi
    rw [integral_const_mul] at hmono
    simp only [Pi.add_apply] at hmono
    rw [integral_add hφ_int.integrableOn hint_shift_rem] at hmono
    have hφ_sub : ∫ t in Ioc d (c₂ * (n : ℝ)), φ t ≤ Q := by
      rw [← hQ_eq]
      exact setIntegral_mono_set hφ_int.integrableOn
        (ae_of_all _ fun t ↦ by dsimp only [φ]; positivity)
        (Eventually.of_forall fun t ht ↦ ht.1)
    have hin_hi : ∫ t in Ioc d (c₂ * (n : ℝ)), stage2CondDensity M n s t ≤
        Real.exp (CF / (n : ℝ) + 8 * CE * d ^ 4 / (n : ℝ) ^ 3) *
          (1 + 9216 * CE / (n : ℝ)) * Q := by
      have hsum : (∫ t in Ioc d (c₂ * (n : ℝ)), φ t) +
          ∫ t in Ioc d (c₂ * (n : ℝ)),
            (8 * CE * (t - d) ^ 4 / (n : ℝ) ^ 3) * (φ d * Real.exp (-(d / vs) * (t - d))) ≤
          (1 + 9216 * CE / (n : ℝ)) * Q := by linarith [hφ_sub, hrem_int]
      calc ∫ t in Ioc d (c₂ * (n : ℝ)), stage2CondDensity M n s t
          ≤ Real.exp (CF / (n : ℝ) + 8 * CE * d ^ 4 / (n : ℝ) ^ 3) *
              ((1 + 9216 * CE / (n : ℝ)) * Q) :=
            hmono.trans (mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le)
        _ = Real.exp (CF / (n : ℝ) + 8 * CE * d ^ 4 / (n : ℝ) ^ 3) *
              (1 + 9216 * CE / (n : ℝ)) * Q := by ring
    have hout_hi : ∫ t in Ioi (c₂ * (n : ℝ)), stage2CondDensity M n s t ≤
        (4 * Cout / (η ^ 3 * (n : ℝ))) * Q := by
      calc ∫ t in Ioi (c₂ * (n : ℝ)), stage2CondDensity M n s t
          ≤ Cout * Real.exp (-2 * η ^ 2 * (n : ℝ)) := hout
        _ ≤ Cout * ((4 / (η ^ 3 * (n : ℝ))) * Q) := mul_le_mul_of_nonneg_left hexp_Q hCout.le
        _ = (4 * Cout / (η ^ 3 * (n : ℝ))) * Q := by ring
    set E1 : ℝ := Real.exp (CF / (n : ℝ) + 8 * CE * d ^ 4 / (n : ℝ) ^ 3) *
        Real.exp (9216 * CE / (n : ℝ))
    have hE1_ge1 : 1 ≤ E1 := by
      dsimp only [E1]; rw [← Real.exp_add]; exact Real.one_le_exp (by positivity)
    have hin_E1 : ∫ t in Ioc d (c₂ * (n : ℝ)), stage2CondDensity M n s t ≤ E1 * Q := by
      refine hin_hi.trans ?_
      have h1 : 1 + 9216 * CE / (n : ℝ) ≤ Real.exp (9216 * CE / (n : ℝ)) := by
        linarith [Real.add_one_le_exp (9216 * CE / (n : ℝ))]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) hQ_pos.le
    rw [hsplit_f]
    calc (∫ t in Ioc d (c₂ * (n : ℝ)), stage2CondDensity M n s t) +
            ∫ t in Ioi (c₂ * (n : ℝ)), stage2CondDensity M n s t
        ≤ E1 * Q + (4 * Cout / (η ^ 3 * (n : ℝ))) * Q := add_le_add hin_E1 hout_hi
      _ ≤ E1 * (1 + 4 * Cout / (η ^ 3 * (n : ℝ))) * Q := by
          have h1 : 4 * Cout / (η ^ 3 * (n : ℝ)) ≤ E1 * (4 * Cout / (η ^ 3 * (n : ℝ))) :=
            le_mul_of_one_le_left (by positivity) hE1_ge1
          nlinarith [hQ_pos]
      _ ≤ E1 * Real.exp (4 * Cout / (η ^ 3 * (n : ℝ))) * Q := by
          have h1 : 1 + 4 * Cout / (η ^ 3 * (n : ℝ)) ≤
              Real.exp (4 * Cout / (η ^ 3 * (n : ℝ))) := by
            linarith [Real.add_one_le_exp (4 * Cout / (η ^ 3 * (n : ℝ)))]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (by positivity)) hQ_pos.le
      _ ≤ Real.exp (CT * (1 / (n : ℝ) + d ^ 4 / (n : ℝ) ^ 3)) * Q := by
          dsimp only [E1]; rw [← Real.exp_add, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hQ_pos.le
          dsimp only [CT]
          have h1 : 4 * Cout / (η ^ 3 * (n : ℝ)) = (4 * Cout / η ^ 3) / (n : ℝ) := by ring
          have hnn1 : 0 ≤ (9216 * CE + 16 / η ^ 3) / (n : ℝ) := by positivity
          have hnn2 : 0 ≤ (CF + 18424 * CE + 16 / η ^ 3 + 4 * Cout / η ^ 3) *
              (d ^ 4 / (n : ℝ) ^ 3) := by positivity
          have hid : (CF + 18432 * CE + 16 / η ^ 3 + 4 * Cout / η ^ 3) *
              (1 / (n : ℝ) + d ^ 4 / (n : ℝ) ^ 3) =
              CF / (n : ℝ) + 8 * CE * d ^ 4 / (n : ℝ) ^ 3 + 9216 * CE / (n : ℝ) +
                (4 * Cout / η ^ 3) / (n : ℝ) + (9216 * CE + 16 / η ^ 3) / (n : ℝ) +
                (CF + 18424 * CE + 16 / η ^ 3 + 4 * Cout / η ^ 3) *
                  (d ^ 4 / (n : ℝ) ^ 3) := by ring
          linarith

end CondTailBounds

/-! ### Conditional Gaussian quantile deviation bound -/

section CondQuantileDev

private lemma cdf_gaussianReal_toNNReal_eq {v : ℝ} (hv : 0 < v) (d : ℝ) :
    cdf (gaussianReal 0 v.toNNReal) d = 1 - gaussianQ (d / Real.sqrt v) := by
  have hint := integrable_gaussian_scaled hv
  have hsplit : (∫ t in Iic d, (Real.sqrt (2 * Real.pi * v))⁻¹ *
      Real.exp (-(t ^ 2 / (2 * v)))) +
      (∫ t in Ioi d, (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(t ^ 2 / (2 * v)))) = 1 := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, Iic_union_Ioi, setIntegral_univ]
    exact integral_gaussian_scaled_eq_one hv
  rw [integral_gaussian_scaled_Iic hv d, integral_gaussian_scaled_Ioi hv d] at hsplit
  linarith

private lemma cdf_gaussianReal_two_mul_nat_sub_ge {n : ℕ} (hn : 1 ≤ n) {x₁ x₂ : ℝ}
    (hx : x₁ ≤ x₂) (h1 : |x₁ / Real.sqrt (2 * (n : ℝ))| ≤ 3)
    (h2 : |x₂ / Real.sqrt (2 * (n : ℝ))| ≤ 3) :
    (x₂ - x₁) / (1000 * Real.sqrt (2 * (n : ℝ))) ≤
      cdf (gaussianReal 0 (2 * (n : ℝ≥0))) x₂ -
        cdf (gaussianReal 0 (2 * (n : ℝ≥0))) x₁ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hsq_pos : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr h2n_pos
  have hnn_eq : (2 * (n : ℝ≥0) : ℝ≥0) = (2 * (n : ℝ)).toNNReal := by
    ext; simp [Real.coe_toNNReal _ h2n_pos.le]
  rw [hnn_eq, ← integral_gaussian_scaled_Iic h2n_pos x₂,
    ← integral_gaussian_scaled_Iic h2n_pos x₁]
  set φ : ℝ → ℝ := fun t ↦
    (Real.sqrt (2 * Real.pi * (2 * (n : ℝ))))⁻¹ * Real.exp (-(t ^ 2 / (2 * (2 * (n : ℝ)))))
  have hφ_int : Integrable φ volume := integrable_gaussian_scaled h2n_pos
  have hsplit :
      (∫ t in Iic x₁, φ t) + ∫ t in Ioc x₁ x₂, φ t = ∫ t in Iic x₂, φ t := by
    rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hφ_int.integrableOn hφ_int.integrableOn, Iic_union_Ioc_eq_Iic hx]
  have hsub_eq :
      (∫ t in Iic x₂, φ t) - ∫ t in Iic x₁, φ t = ∫ t in Ioc x₁ x₂, φ t := by
    linarith
  rw [hsub_eq]
  have hpt : ∀ t ∈ Ioc x₁ x₂,
      (1000 * Real.sqrt (2 * (n : ℝ)))⁻¹ ≤ φ t := fun t ht ↦ by
    have ht_abs : |t / Real.sqrt (2 * (n : ℝ))| ≤ 3 := by
      have hle1 : x₁ / Real.sqrt (2 * (n : ℝ)) ≤ t / Real.sqrt (2 * (n : ℝ)) :=
        div_le_div_of_nonneg_right ht.1.le hsq_pos.le
      have hle2 : t / Real.sqrt (2 * (n : ℝ)) ≤ x₂ / Real.sqrt (2 * (n : ℝ)) :=
        div_le_div_of_nonneg_right ht.2 hsq_pos.le
      exact abs_le.mpr ⟨(abs_le.mp h1).1.trans hle1, hle2.trans (abs_le.mp h2).2⟩
    have hpdf := inv_thousand_le_gaussianPDFReal_of_abs_le_three ht_abs
    rw [gaussianPDFReal_def] at hpdf
    simp only [NNReal.coe_one, mul_one, sub_zero] at hpdf
    have hφ_eq : φ t = (Real.sqrt (2 * (n : ℝ)))⁻¹ *
        ((Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-(t / Real.sqrt (2 * (n : ℝ))) ^ 2 / 2)) := by
      dsimp only [φ]
      have hsq : Real.sqrt (2 * Real.pi * (2 * (n : ℝ))) =
          Real.sqrt (2 * Real.pi) * Real.sqrt (2 * (n : ℝ)) :=
        Real.sqrt_mul (by positivity) _
      have hexp : -(t ^ 2 / (2 * (2 * (n : ℝ)))) = -(t / Real.sqrt (2 * (n : ℝ))) ^ 2 / 2 := by
        rw [div_pow, Real.sq_sqrt h2n_pos.le]; ring
      rw [hsq, mul_inv, hexp]; ring
    rw [hφ_eq]
    calc (1000 * Real.sqrt (2 * (n : ℝ)))⁻¹
        = (Real.sqrt (2 * (n : ℝ)))⁻¹ * (1 / 1000) := by ring
      _ ≤ (Real.sqrt (2 * (n : ℝ)))⁻¹ *
            ((Real.sqrt (2 * Real.pi))⁻¹ *
              Real.exp (-(t / Real.sqrt (2 * (n : ℝ))) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hpdf (by positivity)
  have hconst_int :
      IntegrableOn (fun _ : ℝ ↦ (1000 * Real.sqrt (2 * (n : ℝ)))⁻¹) (Ioc x₁ x₂) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hmono := setIntegral_mono_on hconst_int hφ_int.integrableOn measurableSet_Ioc hpt
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hx)] at hmono
  simpa only [div_eq_mul_inv] using hmono

private lemma stage2CondGaussian_dev_center (M : GaussianMixtureTruncation ν t₀) {n : ℕ}
    (hn2 : 2 ≤ n) {s d' y Cctr : ℝ} (hCctr_pos : 0 < Cctr)
    (hsq_le : (2000 * Cctr) ^ 2 ≤ (n : ℝ))
    (herr : |stage2CondCdf M n s d' - cdf (gaussianReal 0 (2 * (n : ℝ≥0))) y| ≤
      Cctr / (n : ℝ))
    (hy_nn : 0 ≤ y / Real.sqrt (2 * (n : ℝ)))
    (hy_le2 : y / Real.sqrt (2 * (n : ℝ)) ≤ 2) :
    |stage2CondGaussian M n s d' - y| ≤ 2000 * Cctr := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  set μG : Measure ℝ := gaussianReal 0 (2 * (n : ℝ≥0))
  set p : ℝ := stage2CondCdf M n s d'
  have hp0 : 0 < p := stage2CondCdf_pos M hn1 s d'
  have hp1 : p < 1 := stage2CondCdf_lt_one M hn1 s d'
  set δ : ℝ := 2000 * Cctr
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le_sqn : δ ≤ Real.sqrt (n : ℝ) :=
    (Real.le_sqrt hδ_pos.le hn_pos.le).mpr hsq_le
  have hδ_div : δ / Real.sqrt (2 * (n : ℝ)) ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr h2n_pos)]
    exact hδ_le_sqn.trans (Real.sqrt_le_sqrt (by linarith))
  have habs_y : |y / Real.sqrt (2 * (n : ℝ))| ≤ 3 := by
    rw [abs_of_nonneg hy_nn]; linarith
  have habs_lo : |(y - δ) / Real.sqrt (2 * (n : ℝ))| ≤ 3 := by
    rw [sub_div]
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg hy_nn,
        abs_of_nonneg (by positivity : 0 ≤ δ / Real.sqrt (2 * (n : ℝ)))]
      linarith)
  have habs_hi : |(y + δ) / Real.sqrt (2 * (n : ℝ))| ≤ 3 := by
    rw [add_div]
    exact (abs_add_le _ _).trans (by
      rw [abs_of_nonneg hy_nn,
        abs_of_nonneg (by positivity : 0 ≤ δ / Real.sqrt (2 * (n : ℝ)))]
      linarith)
  have hgap : Cctr / (n : ℝ) < δ / (1000 * Real.sqrt (2 * (n : ℝ))) := by
    have hsq_lt : Real.sqrt (2 * (n : ℝ)) < 2 * (n : ℝ) := by
      have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      rw [Real.sqrt_lt' h2n_pos]; nlinarith
    have h1 : δ / (1000 * Real.sqrt (2 * (n : ℝ))) =
        2 * Cctr / Real.sqrt (2 * (n : ℝ)) := by
      dsimp only [δ]; ring
    rw [h1, div_lt_div_iff₀ hn_pos (Real.sqrt_pos.mpr h2n_pos)]
    nlinarith [hCctr_pos, hsq_lt]
  have hlo_inc := cdf_gaussianReal_two_mul_nat_sub_ge hn1 (by linarith : y - δ ≤ y)
    habs_lo habs_y
  have hhi_inc := cdf_gaussianReal_two_mul_nat_sub_ge hn1 (by linarith : y ≤ y + δ)
    habs_y habs_hi
  rw [show y - (y - δ) = δ by ring] at hlo_inc
  rw [show y + δ - y = δ by ring] at hhi_inc
  have hlo_lt : cdf μG (y - δ) < p := by
    dsimp only [μG, p] at herr ⊢; linarith [(abs_le.mp herr).1, hlo_inc, hgap]
  have hhi_lt : p < cdf μG (y + δ) := by
    dsimp only [μG, p] at herr ⊢; linarith [(abs_le.mp herr).2, hhi_inc, hgap]
  have hsand_q := quantile_sandwich_of_cdf_lt hp0 hp1 hlo_lt hhi_lt
  have hq_le := Measure.quantile_le_upperQuantile μG hp0 hp1
  rw [stage2CondGaussian_def]
  exact abs_le.mpr ⟨by linarith [hsand_q.1], by linarith [hsand_q.2, hq_le]⟩

private lemma stage2CondGaussian_dev_tail (M : GaussianMixtureTruncation ν t₀) {n : ℕ}
    (hn1 : 1 ≤ n) {s d' a CT : ℝ} (ha_pos : 0 < a) (hsqrt_a_le : Real.sqrt a ≤ 2)
    (hvs_ge : (n : ℝ) ≤ 2 * (n : ℝ) * a) (hCT_pos : 0 < CT)
    (h2D_sq : (2 * (16 * CT)) ^ 2 ≤ (n : ℝ)) (hd0 : 0 ≤ d')
    (hd_hi : d' ≤ (1 / (2 * Real.sqrt (16 * CT))) * (n : ℝ))
    (hctr : 2 * Real.sqrt (2 * (n : ℝ) * a) < d')
    (hrel :
      Real.exp (-CT * (1 / (n : ℝ) + d' ^ 4 / (n : ℝ) ^ 3)) *
          gaussianQ (d' / Real.sqrt (2 * (n : ℝ) * a)) ≤
        1 - stage2CondCdf M n s d' ∧
      1 - stage2CondCdf M n s d' ≤
        Real.exp (CT * (1 / (n : ℝ) + d' ^ 4 / (n : ℝ) ^ 3)) *
          gaussianQ (d' / Real.sqrt (2 * (n : ℝ) * a))) :
    |stage2CondGaussian M n s d' - d' / Real.sqrt a| ≤
      (16 * CT) * (1 + d' ^ 3 / (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hnn_eq : (2 * (n : ℝ≥0) : ℝ≥0) = (2 * (n : ℝ)).toNNReal := by
    ext; simp [Real.coe_toNNReal _ h2n_pos.le]
  set vs : ℝ := 2 * (n : ℝ) * a
  have hvs_pos : 0 < vs := by dsimp only [vs]; positivity
  have hsqrt_a_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
  set y : ℝ := d' / Real.sqrt a
  have hy_div : y / Real.sqrt (2 * (n : ℝ)) = d' / Real.sqrt vs := by
    dsimp only [y, vs]
    rw [Real.sqrt_mul h2n_pos.le, div_div, mul_comm (Real.sqrt a)]
  set μG : Measure ℝ := gaussianReal 0 (2 * (n : ℝ≥0))
  set p : ℝ := stage2CondCdf M n s d'
  have hp0 : 0 < p := stage2CondCdf_pos M hn1 s d'
  have hp1 : p < 1 := stage2CondCdf_lt_one M hn1 s d'
  set Q : ℝ := gaussianQ (d' / Real.sqrt vs)
  have hQ_pos : 0 < Q := by
    have h1 := gaussianQ_ge_two_thirds_vs_div_d_mul_phi hvs_pos hctr
    have hd'_pos : 0 < d' := by linarith [Real.sqrt_pos.mpr hvs_pos]
    have h2 : 0 < (2 / 3) * (vs / d') *
        ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(d' ^ 2 / (2 * vs)))) := by
      positivity
    exact h2.trans_le h1
  set D : ℝ := 16 * CT
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  set δ : ℝ := D * (1 + d' ^ 3 / (n : ℝ) ^ 2)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hd_gt_2sqn : 2 * Real.sqrt (n : ℝ) < d' :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvs_ge) (by norm_num)).trans_lt hctr
  have hd_gt1 : 1 < d' := by
    have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hn_pos.le]; linarith
    linarith
  have hδ_le_half_d : δ ≤ d' / 2 := by
    have h2D_le : 2 * D ≤ Real.sqrt (n : ℝ) :=
      (Real.le_sqrt (by positivity) hn_pos.le).mpr h2D_sq
    have hD_le_q : D ≤ d' / 4 := by linarith
    have hdc : d' / (n : ℝ) ≤ 1 / (2 * Real.sqrt D) := (div_le_iff₀ hn_pos).mpr hd_hi
    have hd2_le : D * (d' / (n : ℝ)) ^ 2 ≤ 1 / 4 := by
      have hsq : (d' / (n : ℝ)) ^ 2 ≤ (1 / (2 * Real.sqrt D)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdc 2
      have hrhs : (1 / (2 * Real.sqrt D)) ^ 2 = 1 / (4 * D) := by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hD_pos.le]; ring
      rw [hrhs] at hsq
      have hmul := mul_le_mul_of_nonneg_left hsq hD_pos.le
      have hsimp : D * (1 / (4 * D)) = 1 / 4 := by field_simp [hD_pos.ne']
      linarith
    have hterm2 : D * (d' ^ 3 / (n : ℝ) ^ 2) ≤ d' / 4 := by
      have hid : D * (d' ^ 3 / (n : ℝ) ^ 2) = d' * (D * (d' / (n : ℝ)) ^ 2) := by ring
      rw [hid]; nlinarith [hd0]
    dsimp only [δ]; linarith
  have hy_ge_half_d : d' / 2 ≤ y := by
    dsimp only [y]
    rw [div_le_div_iff₀ (by norm_num) hsqrt_a_pos]
    nlinarith [hd0, hsqrt_a_le]
  have hrate_gt :
      CT * (1 / (n : ℝ) + d' ^ 4 / (n : ℝ) ^ 3) < δ * d' / (8 * (n : ℝ)) := by
    have hid : δ * d' / (8 * (n : ℝ)) =
        2 * CT * (d' / (n : ℝ) + d' ^ 4 / (n : ℝ) ^ 3) := by
      dsimp only [δ, D]; ring
    rw [hid]
    have h1 : 1 / (n : ℝ) < d' / (n : ℝ) := div_lt_div_of_pos_right hd_gt1 hn_pos
    have h1' : 0 < 1 / (n : ℝ) := by positivity
    have h2 : 0 ≤ d' ^ 4 / (n : ℝ) ^ 3 := by positivity
    nlinarith [hCT_pos, h1, h1', h2]
  have hexp_drop_hi :
      gaussianQ ((y + δ) / Real.sqrt (2 * (n : ℝ))) ≤
        Real.exp (-(δ * d' / (8 * (n : ℝ)))) * Q := by
    have hvw : y / Real.sqrt (2 * (n : ℝ)) ≤ (y + δ) / Real.sqrt (2 * (n : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) (Real.sqrt_pos.mpr h2n_pos).le
    have h1 := gaussianQ_le_exp_mul_gaussianQ hvw
    rw [hy_div] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hQ_pos.le)
    have hprod : -((y + δ) / Real.sqrt (2 * (n : ℝ)) - d' / Real.sqrt vs) *
        ((y + δ) / Real.sqrt (2 * (n : ℝ)) + d' / Real.sqrt vs) / 2 =
        -(δ * (2 * y + δ) / (4 * (n : ℝ))) := by
      rw [← hy_div]
      have hsq : Real.sqrt (2 * (n : ℝ)) ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt h2n_pos.le
      have hne : Real.sqrt (2 * (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr h2n_pos).ne'
      field_simp [hne]; rw [hsq]; ring
    rw [hprod]
    have hnum : d' / 2 ≤ 2 * y + δ := by linarith
    have hge : δ * d' / (8 * (n : ℝ)) ≤ δ * (2 * y + δ) / (4 * (n : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hδ_pos hn_pos, hnum]
    linarith
  have hexp_drop_lo :
      Q ≤ Real.exp (-(δ * d' / (8 * (n : ℝ)))) *
        gaussianQ ((y - δ) / Real.sqrt (2 * (n : ℝ))) := by
    have hvw : (y - δ) / Real.sqrt (2 * (n : ℝ)) ≤ y / Real.sqrt (2 * (n : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) (Real.sqrt_pos.mpr h2n_pos).le
    have h1 := gaussianQ_le_exp_mul_gaussianQ hvw
    rw [hy_div] at h1
    have hQlo_nn : 0 ≤ gaussianQ ((y - δ) / Real.sqrt (2 * (n : ℝ))) := by
      have hq := integral_gaussian_scaled_Ioi (by norm_num : (0 : ℝ) < 1)
        ((y - δ) / Real.sqrt (2 * (n : ℝ)))
      rw [Real.sqrt_one, div_one] at hq
      rw [← hq]
      exact setIntegral_nonneg measurableSet_Ioi fun t _ ↦ by positivity
    refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hQlo_nn)
    have hprod : -(d' / Real.sqrt vs - (y - δ) / Real.sqrt (2 * (n : ℝ))) *
        (d' / Real.sqrt vs + (y - δ) / Real.sqrt (2 * (n : ℝ))) / 2 =
        -(δ * (2 * y - δ) / (4 * (n : ℝ))) := by
      rw [← hy_div]
      have hsq : Real.sqrt (2 * (n : ℝ)) ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt h2n_pos.le
      have hne : Real.sqrt (2 * (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr h2n_pos).ne'
      field_simp [hne]; rw [hsq]; ring
    rw [hprod]
    have hnum : d' / 2 ≤ 2 * y - δ := by linarith
    have hge : δ * d' / (8 * (n : ℝ)) ≤ δ * (2 * y - δ) / (4 * (n : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hδ_pos hn_pos, hnum]
    linarith
  have hhi_lt : p < cdf μG (y + δ) := by
    have hlt : gaussianQ ((y + δ) / Real.sqrt (2 * (n : ℝ))) < 1 - p := by
      have hexp_lt : Real.exp (-(δ * d' / (8 * (n : ℝ)))) <
          Real.exp (-CT * (1 / (n : ℝ) + d' ^ 4 / (n : ℝ) ^ 3)) :=
        Real.exp_lt_exp.mpr (by linarith)
      exact hexp_drop_hi.trans_lt
        ((mul_lt_mul_of_pos_right hexp_lt hQ_pos).trans_le hrel.1)
    have hcdf_hi : cdf μG (y + δ) = 1 - gaussianQ ((y + δ) / Real.sqrt (2 * (n : ℝ))) := by
      dsimp only [μG]; rw [hnn_eq, cdf_gaussianReal_toNNReal_eq h2n_pos]
    linarith
  have hlo_lt : cdf μG (y - δ) < p := by
    have hlt : 1 - p < gaussianQ ((y - δ) / Real.sqrt (2 * (n : ℝ))) := by
      have h1 : Real.exp (CT * (1 / (n : ℝ) + d' ^ 4 / (n : ℝ) ^ 3)) * Q <
          Real.exp (δ * d' / (8 * (n : ℝ))) * Q :=
        mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr hrate_gt) hQ_pos
      have h2 : Real.exp (δ * d' / (8 * (n : ℝ))) * Q ≤
          gaussianQ ((y - δ) / Real.sqrt (2 * (n : ℝ))) := by
        have hm := mul_le_mul_of_nonneg_left hexp_drop_lo
          (Real.exp_pos (δ * d' / (8 * (n : ℝ)))).le
        rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hm
      exact hrel.2.trans_lt (h1.trans_le h2)
    have hcdf_lo : cdf μG (y - δ) = 1 - gaussianQ ((y - δ) / Real.sqrt (2 * (n : ℝ))) := by
      dsimp only [μG]; rw [hnn_eq, cdf_gaussianReal_toNNReal_eq h2n_pos]
    linarith
  have hsand_q := quantile_sandwich_of_cdf_lt hp0 hp1 hlo_lt hhi_lt
  have hq_le := Measure.quantile_le_upperQuantile μG hp0 hp1
  rw [stage2CondGaussian_def]
  exact abs_le.mpr ⟨by linarith [hsand_q.1], by linarith [hsand_q.2, hq_le]⟩

/-- Uniform Sakhanenko–KMT conditional quantile deviation bound for the Stage 2 conditional
Gaussian coupling `stage2CondGaussian M n s d` on the moderate-deviation region
`|s| ≤ c₀ * n`, `|d| ≤ c₁ * n`. -/
theorem stage2CondGaussian_dev_le
    (M : GaussianMixtureTruncation ν t₀) (hpS : 1 / 2 < M.pS) (ht₀ : 0 < t₀)
    (hmean : ∫ x, x ∂ν = 0) (hvar : ∫ x, x ^ 2 ∂ν = 1) :
    ∃ (c₀ c₁ Cq : ℝ) (n₁ : ℕ), 0 < c₀ ∧ 0 < c₁ ∧ 0 < Cq ∧ 2 ≤ n₁ ∧
      ∀ n : ℕ, n₁ ≤ n → ∀ s d : ℝ,
        |s| ≤ c₀ * (n : ℝ) → |d| ≤ c₁ * (n : ℝ) →
        |stage2CondGaussian M n s d - d| ≤
          Cq * (1 + |s| * |d| / (n : ℝ) + |d| ^ 3 / (n : ℝ) ^ 2) := by
  obtain ⟨P⟩ := exists_kmtTiltParams
    (M.ν'_mean hmean) (M.ν'_var hvar) ht₀ M.ν'_exp
  obtain ⟨c₀, c₂, η, CE, CF, Cout, M₃, n₀,
    hc₀, hc₂, hη, hCE, hCF, hCout, hM₃, hn₀,
    hc2_eq, _hc2_le1, hCE_c2, hmain⟩ := stage2CondDensity_sandwich M hpS ht₀ hmean hvar P
  obtain ⟨Cctr, hCctr_eq, hCctr_pos⟩ :
      ∃ Cctr : ℝ, Cctr = 6 * CF + 3072 * CE ∧ 0 < Cctr :=
    ⟨6 * CF + 3072 * CE, rfl, by positivity⟩
  obtain ⟨CT, hCT_eq, hCT_pos⟩ :
      ∃ CT : ℝ, CT = CF + 18432 * CE + 16 / η ^ 3 + 4 * Cout / η ^ 3 ∧ 0 < CT :=
    ⟨CF + 18432 * CE + 16 / η ^ 3 + 4 * Cout / η ^ 3, rfl, by positivity⟩
  obtain ⟨D, hD_eq, hD_pos⟩ : ∃ D : ℝ, D = 16 * CT ∧ 0 < D :=
    ⟨16 * CT, rfl, by positivity⟩
  obtain ⟨c₁, hc₁_pos, hc₁_min, hc₁_hi⟩ :
      ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ min (c₂ / 2) η ∧ c₁ ≤ 1 / (2 * Real.sqrt D) :=
    ⟨min (min (c₂ / 2) η) (1 / (2 * Real.sqrt D)),
      lt_min (lt_min (by positivity) hη) (by positivity),
      min_le_left _ _, min_le_right _ _⟩
  obtain ⟨Cq, hCq_pos, hCq_ctr, hCq_D, hCq_M3⟩ :
      ∃ Cq : ℝ, 0 < Cq ∧ 2000 * Cctr ≤ Cq ∧ D ≤ Cq ∧ M₃ ≤ Cq :=
    ⟨max (2000 * Cctr) (max D M₃),
      lt_of_lt_of_le (by positivity) (le_max_left _ _),
      le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨n₁, hn₁_n₀, hn₁_CF, hn₁_tail, hn₁_ctr, hn₁_D⟩ :
      ∃ n₁ : ℕ, n₀ ≤ n₁ ∧ CF ≤ (n₁ : ℝ) ∧
        2 * (8 / η ^ 3 + 9216 * CE) ≤ (n₁ : ℝ) ∧
        (2000 * Cctr) ^ 2 ≤ (n₁ : ℝ) ∧ (2 * D) ^ 2 ≤ (n₁ : ℝ) := by
    refine ⟨max n₀ (max ⌈CF⌉₊ (max ⌈2 * (8 / η ^ 3 + 9216 * CE)⌉₊
      (max ⌈(2000 * Cctr) ^ 2⌉₊ ⌈(2 * D) ^ 2⌉₊))),
      le_max_left _ _, ?_, ?_, ?_, ?_⟩
    · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr
        ((le_max_left _ _).trans (le_max_right _ _)))
    · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr
        ((le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))))
    · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr
        ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))))
  refine ⟨c₀, c₁, Cq, n₁, hc₀, hc₁_pos, hCq_pos, hn₀.trans hn₁_n₀, ?_⟩
  intro n hn s d hs hd
  have hn_n₀ : n₀ ≤ n := hn₁_n₀.trans hn
  have hn2 : 2 ≤ n := hn₀.trans hn_n₀
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge_n₁ : (n₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hnn_eq : (2 * (n : ℝ≥0) : ℝ≥0) = (2 * (n : ℝ)).toNNReal := by
    ext; simp [Real.coe_toNNReal _ h2n_pos.le]
  suffices hnonneg : ∀ d' : ℝ, 0 ≤ d' → d' ≤ c₁ * (n : ℝ) →
      |stage2CondGaussian M n s d' - d'| ≤
        Cq * (1 + |s| * d' / (n : ℝ) + d' ^ 3 / (n : ℝ) ^ 2) by
    rcases le_total 0 d with hd0 | hd0
    · rw [abs_of_nonneg hd0] at hd ⊢
      exact hnonneg d hd0 hd
    · have hd'0 : 0 ≤ -d := by linarith
      have hd'_le : -d ≤ c₁ * (n : ℝ) := by rwa [abs_of_nonpos hd0] at hd
      have hres := hnonneg (-d) hd'0 hd'_le
      rw [stage2CondGaussian_neg M hn1 s d,
        show -stage2CondGaussian M n s d - -d = -(stage2CondGaussian M n s d - d) by ring,
        abs_neg] at hres
      rwa [abs_of_nonpos hd0]
  intro d' hd0 hd_le
  obtain ⟨a, ha_ge, ha_le, ha_sub, hsand, hout⟩ := hmain n hn_n₀ s hs
  set vs : ℝ := 2 * (n : ℝ) * a
  have ha_pos : 0 < a := by linarith
  have hvs_ge : (n : ℝ) ≤ vs := by
    dsimp only [vs]
    have h1 : 1 ≤ 2 * a := by linarith
    calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) * (2 * a) := mul_le_mul_of_nonneg_left h1 hn_pos.le
      _ = 2 * (n : ℝ) * a := by ring
  have hvs_pos : 0 < vs := by positivity
  have hsqrt_a_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
  have hsqrt_a_ge : (1 / 2 : ℝ) ≤ Real.sqrt a := by
    rw [Real.le_sqrt (by norm_num) ha_pos.le]; norm_num; linarith
  have hsqrt_a_le : Real.sqrt a ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  set y : ℝ := d' / Real.sqrt a
  have hy_div : y / Real.sqrt (2 * (n : ℝ)) = d' / Real.sqrt vs := by
    dsimp only [y, vs]
    rw [Real.sqrt_mul h2n_pos.le, div_div, mul_comm (Real.sqrt a)]
  have hy_shift : |y - d'| ≤ M₃ * |s| * d' / (n : ℝ) := by
    have hid : y - d' = d' * (1 - a) / (Real.sqrt a * (1 + Real.sqrt a)) := by
      dsimp only [y]
      have hden1 : Real.sqrt a ≠ 0 := hsqrt_a_pos.ne'
      have hden2 : 1 + Real.sqrt a ≠ 0 := by positivity
      have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha_pos.le
      field_simp [hden1, hden2]; ring_nf; rw [hsq]
    have hden_ge1 : (1 : ℝ) ≤ Real.sqrt a * (1 + Real.sqrt a) := by
      have h1 : Real.sqrt a * (1 + Real.sqrt a) = Real.sqrt a + a := by
        rw [mul_add, mul_one, Real.mul_self_sqrt ha_pos.le]
      linarith
    rw [hid, abs_div, abs_mul, abs_of_nonneg hd0, abs_sub_comm,
      abs_of_pos (by positivity : 0 < Real.sqrt a * (1 + Real.sqrt a))]
    calc d' * |a - 1| / (Real.sqrt a * (1 + Real.sqrt a))
        ≤ d' * |a - 1| / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge1
      _ = d' * |a - 1| := div_one _
      _ ≤ d' * (M₃ * |s| / (n : ℝ)) := mul_le_mul_of_nonneg_left ha_sub hd0
      _ = M₃ * |s| * d' / (n : ℝ) := by ring
  have hd_min : d' ≤ min (c₂ / 2) η * (n : ℝ) :=
    hd_le.trans (mul_le_mul_of_nonneg_right hc₁_min hn_pos.le)
  have hd_c2 : d' ≤ c₂ * (n : ℝ) := by
    have h1 : d' ≤ (c₂ / 2) * (n : ℝ) :=
      hd_min.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn_pos.le)
    have h2 : (c₂ / 2) * (n : ℝ) ≤ c₂ * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
    exact h1.trans h2
  have hdev_y : |stage2CondGaussian M n s d' - y| ≤
      Cq * (1 + d' ^ 3 / (n : ℝ) ^ 2) := by
    by_cases hctr : d' ≤ 2 * Real.sqrt vs
    · have hCF_n : CF / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (hn₁_CF.trans hn_ge_n₁)
      have hcdf_eq :
          cdf (gaussianReal 0 (2 * (n : ℝ≥0))) y =
            cdf (gaussianReal 0 vs.toNNReal) d' := by
        rw [hnn_eq, cdf_gaussianReal_toNNReal_eq h2n_pos y,
          cdf_gaussianReal_toNNReal_eq hvs_pos d', hy_div]
      have herr :
          |stage2CondCdf M n s d' - cdf (gaussianReal 0 (2 * (n : ℝ≥0))) y| ≤
            Cctr / (n : ℝ) := by
        rw [hcdf_eq, hCctr_eq]
        exact stage2CondCdf_center_error M hn1 hCE hCF hCE_c2 hCF_n ha_ge ha_le hd0 hd_c2 hsand
      have hy_nn : 0 ≤ y / Real.sqrt (2 * (n : ℝ)) := by rw [hy_div]; positivity
      have hy_le2 : y / Real.sqrt (2 * (n : ℝ)) ≤ 2 := by
        rw [hy_div, div_le_iff₀ (Real.sqrt_pos.mpr hvs_pos)]; linarith
      have habs_q := stage2CondGaussian_dev_center M hn2 hCctr_pos
        (hn₁_ctr.trans hn_ge_n₁) herr hy_nn hy_le2
      have h2 : (1 : ℝ) ≤ 1 + d' ^ 3 / (n : ℝ) ^ 2 := by
        have : 0 ≤ d' ^ 3 / (n : ℝ) ^ 2 := by positivity
        linarith
      calc |stage2CondGaussian M n s d' - y|
          ≤ 2000 * Cctr := habs_q
        _ ≤ Cq * 1 := by linarith
        _ ≤ Cq * (1 + d' ^ 3 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h2 hCq_pos.le
    · replace hctr : 2 * Real.sqrt vs < d' := lt_of_not_ge hctr
      have hn_tail : (8 / η ^ 3 + 9216 * CE) / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hn_pos]; linarith [hn₁_tail.trans hn_ge_n₁]
      have hrel := stage2CondTail_rel_bounds M hn1 hη hCE hCF hCout hc2_eq hCE_c2 ha_ge ha_le
        hctr hd_min hn_tail hsand hout
      rw [← hCT_eq] at hrel
      have h2D_sq : (2 * (16 * CT)) ^ 2 ≤ (n : ℝ) := by
        rw [← hD_eq]; exact hn₁_D.trans hn_ge_n₁
      have hd_hi : d' ≤ (1 / (2 * Real.sqrt (16 * CT))) * (n : ℝ) := by
        rw [← hD_eq]; exact hd_le.trans (mul_le_mul_of_nonneg_right hc₁_hi hn_pos.le)
      have habs_q := stage2CondGaussian_dev_tail M hn1 ha_pos hsqrt_a_le hvs_ge hCT_pos
        h2D_sq hd0 hd_hi hctr hrel
      rw [← hD_eq] at habs_q
      exact habs_q.trans (mul_le_mul_of_nonneg_right hCq_D (by positivity))
  have htri : |stage2CondGaussian M n s d' - d'| ≤
      |stage2CondGaussian M n s d' - y| + |y - d'| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (stage2CondGaussian M n s d' - y) (y - d')
  calc |stage2CondGaussian M n s d' - d'|
      ≤ Cq * (1 + d' ^ 3 / (n : ℝ) ^ 2) + M₃ * |s| * d' / (n : ℝ) :=
        htri.trans (add_le_add hdev_y hy_shift)
    _ ≤ Cq * (1 + d' ^ 3 / (n : ℝ) ^ 2) + Cq * (|s| * d' / (n : ℝ)) := by
        refine add_le_add le_rfl ?_
        have hid : M₃ * |s| * d' / (n : ℝ) = M₃ * (|s| * d' / (n : ℝ)) := by ring
        rw [hid]
        exact mul_le_mul_of_nonneg_right hCq_M3 (by positivity)
    _ = Cq * (1 + |s| * d' / (n : ℝ) + d' ^ 3 / (n : ℝ) ^ 2) := by ring

end CondQuantileDev

end ProbabilityTheory
