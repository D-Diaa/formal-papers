/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.BhmComparison

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bistable Wave Estimates and Ancient Fife–McLeod Barriers

This module establishes the 1D bistable traveling-wave regularity and tail bounds together with
explicit ancient Fife–McLeod sub- and super-barriers for localized cylindrical drifts.

## Main declarations

* `TauCeti.PDE.exists_lipschitz_and_margins_of_isAdmissibleInvadingBistable`: uniform boundedness,
  Lipschitz bound on `[0, 1]`, and negative-slope margins near `0` and `1` for admissible bistable
  nonlinearities `f`.
* `TauCeti.PDE.wave_regularity_and_tail_bounds`: `C²` regularity, bounded `φ'` and `φ''`, global
  Lipschitz continuity of `φ''`, and exponential left-tail decay `φ'(z) ≤ C_φ e^{c z}`.
* `TauCeti.PDE.exists_ancient_fifeMcLeod_barriers`: uniform trapping
  `φ(x₁ + c t - B e^{α t}) - e^{α t} ≤ u t x ≤ φ(x₁ + c t + B e^{α t}) + e^{α t}` on `[m, T₀]`
  for `[0, 1]`-valued classical Neumann solutions starting from `φ(x₁ + c m)`.
-/

public section
noncomputable section

open Filter Set Topology InnerProductSpace
open scoped ContDiff NNReal Laplacian

namespace TauCeti.PDE

section WaveEstimatesAndBarriers

/-- Extracts uniform boundedness and a Lipschitz constant on `[0, 1]`, together with negative-slope
margins on `[0, 2 * δ₀]` and `[1 - 2 * δ₀, 1]` (with `0 < δ₀ < min (θ / 2) ((1 - θ) / 2)`), for
any admissible invading bistable nonlinearity `IsAdmissibleInvadingBistable f θ`. -/
theorem exists_lipschitz_and_margins_of_isAdmissibleInvadingBistable
    {f : ℝ → ℝ} {θ : ℝ} (hf : IsAdmissibleInvadingBistable f θ) :
    ∃ (M_f L_f δ₀ γ₀ : ℝ),
      0 ≤ M_f ∧ 0 ≤ L_f ∧ 0 < δ₀ ∧ δ₀ < θ / 2 ∧ δ₀ < (1 - θ) / 2 ∧ 0 < γ₀ ∧
      (∀ u ∈ Icc (0 : ℝ) 1, |f u| ≤ M_f) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |f u - f v| ≤ L_f * |u - v|) ∧
      (∀ u ∈ Icc (0 : ℝ) (2 * δ₀), ∀ v ∈ Icc (0 : ℝ) (2 * δ₀),
        u ≤ v → f v - f u ≤ -γ₀ * (v - u)) ∧
      (∀ u ∈ Icc (1 - 2 * δ₀) (1 : ℝ), ∀ v ∈ Icc (1 - 2 * δ₀) (1 : ℝ),
        u ≤ v → f v - f u ≤ -γ₀ * (v - u)) := by
  obtain ⟨hθ0, hθ1, hcd, hf0, hf1, hd0, hd1, -, -, -⟩ := isAdmissibleInvadingBistable_iff.mp hf
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hcont : ContinuousOn f (Icc 0 1) := hcd.continuousOn
  have hd_cont : ContinuousOn (derivWithin f (Icc 0 1)) (Icc 0 1) :=
    (hcd.of_le (by norm_num)).continuousOn_derivWithin hud le_rfl
  obtain ⟨u_max, -, hu_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    hcont.norm
  obtain ⟨v_max, -, hv_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    hd_cont.norm
  let M_f : ℝ := |f u_max|
  let L_f : ℝ := |derivWithin f (Icc 0 1) v_max|
  have hM_nn : 0 ≤ M_f := abs_nonneg _
  have hL_nn : 0 ≤ L_f := abs_nonneg _
  have hf_bdd : ∀ u ∈ Icc (0 : ℝ) 1, |f u| ≤ M_f := fun u hu ↦ by
    simpa [M_f, Real.norm_eq_abs] using hu_max hu
  have hf_diff : ∀ u ∈ Icc (0 : ℝ) 1, DifferentiableWithinAt ℝ f (Icc 0 1) u := fun u hu ↦
    (hcd.of_le (by norm_num)).differentiableOn one_ne_zero u hu
  have hf_lip : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |f u - f v| ≤ L_f * |u - v| :=
    fun u hu v hv ↦ by
      have h1 := Convex.norm_image_sub_le_of_norm_derivWithin_le (f := f) (s := Icc (0 : ℝ) 1)
        (C := L_f) hf_diff (fun z hz ↦ by simpa [L_f, Real.norm_eq_abs] using hv_max hz)
        (convex_Icc 0 1) hv hu
      simpa [Real.norm_eq_abs] using h1
  let γ₀ : ℝ := min (-derivWithin f (Icc 0 1) 0 / 2) (-derivWithin f (Icc 0 1) 1 / 2)
  have hγ₀_pos : 0 < γ₀ := lt_min (by linarith) (by linarith)
  have hcont0 : ContinuousWithinAt (derivWithin f (Icc 0 1)) (Icc 0 1) 0 :=
    hd_cont 0 ⟨le_rfl, zero_le_one⟩
  have hcont1 : ContinuousWithinAt (derivWithin f (Icc 0 1)) (Icc 0 1) 1 :=
    hd_cont 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp hcont0 γ₀ hγ₀_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousWithinAt_iff.mp hcont1 γ₀ hγ₀_pos
  let δ₀ : ℝ := min (min (θ / 4) ((1 - θ) / 4)) (min (δ₁ / 3) (δ₂ / 3))
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min (by linarith) (by linarith))
    (lt_min (by linarith) (by linarith))
  have hδ₀_θ : δ₀ < θ / 2 := (min_le_left _ _ |>.trans (min_le_left _ _)).trans_lt (by linarith)
  have hδ₀_1θ : δ₀ < (1 - θ) / 2 :=
    (min_le_left _ _ |>.trans (min_le_right _ _)).trans_lt (by linarith)
  have h2δ_lt1 : 2 * δ₀ < 1 := by linarith
  have hslope0 : ∀ z ∈ Icc (0 : ℝ) (2 * δ₀), derivWithin f (Icc 0 1) z ≤ -γ₀ := fun z hz ↦ by
    have hz01 : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1, hz.2.trans h2δ_lt1.le⟩
    have hdist : dist z 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hz.1]
      have hle : δ₀ ≤ δ₁ / 3 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [hz.2, hδ₁_pos]
    have h1 := hδ₁ hz01 hdist
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).2, min_le_left (-derivWithin f (Icc 0 1) 0 / 2)
      (-derivWithin f (Icc 0 1) 1 / 2)]
  have hslope1 : ∀ z ∈ Icc (1 - 2 * δ₀) (1 : ℝ), derivWithin f (Icc 0 1) z ≤ -γ₀ := fun z hz ↦ by
    have hz01 : z ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1], hz.2⟩
    have hdist : dist z 1 < δ₂ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hz.2])]
      have hle : δ₀ ≤ δ₂ / 3 := (min_le_right _ _).trans (min_le_right _ _)
      linarith [hz.1, hδ₂_pos]
    have h1 := hδ₂ hz01 hdist
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).2, min_le_right (-derivWithin f (Icc 0 1) 0 / 2)
      (-derivWithin f (Icc 0 1) 1 / 2)]
  have hmvt_neg : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 1 →
      (∀ z ∈ Icc a b, derivWithin f (Icc 0 1) z ≤ -γ₀) →
      ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → f v - f u ≤ -γ₀ * (v - u) := by
    intro a b ha hb hsl u hu v hv huv
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · have hsub : Icc u v ⊆ Icc 0 1 := fun z hz ↦
        ⟨by linarith [hu.1, hz.1], by linarith [hv.2, hz.2]⟩
      have hd_int : ∀ z ∈ Ioo u v, HasDerivAt (fun s ↦ f s + γ₀ * s)
          (derivWithin f (Icc 0 1) z + γ₀) z := fun z hz ↦ by
        have hz_ioo : z ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1, hz.1], by linarith [hv.2, hz.2]⟩
        have hda : HasDerivAt f (derivWithin f (Icc 0 1) z) z :=
          (hf_diff z (Ioo_subset_Icc_self hz_ioo)).hasDerivWithinAt.hasDerivAt
            (Icc_mem_nhds hz_ioo.1 hz_ioo.2)
        exact hda.fun_add (by simpa using (hasDerivAt_id z).const_mul γ₀)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ f s + γ₀ * s)
        (fun z ↦ derivWithin f (Icc 0 1) z + γ₀) hlt
        ((hcont.mono hsub).add (continuousOn_const.mul continuousOn_id)) hd_int
      have hc_ab : c ∈ Icc a b := ⟨by linarith [hu.1, hc.1], by linarith [hv.2, hc.2]⟩
      have hnp : derivWithin f (Icc 0 1) c + γ₀ ≤ 0 := by linarith [hsl c hc_ab]
      rw [hslope, div_le_iff₀ (sub_pos.mpr hlt), zero_mul] at hnp
      linarith
  refine ⟨M_f, L_f, δ₀, γ₀, hM_nn, hL_nn, hδ₀_pos, hδ₀_θ, hδ₀_1θ, hγ₀_pos, hf_bdd, hf_lip,
    hmvt_neg le_rfl h2δ_lt1.le hslope0, hmvt_neg (by linarith) le_rfl hslope1⟩

/-- `C²` regularity, uniform bounds on `deriv φ` and `deriv (deriv φ)`, global Lipschitz
continuity of `deriv (deriv φ)`, and exponential left-tail decay `deriv φ z ≤ C_φ * exp (c * z)`
for any positive invading bistable wave `(φ, c)` of `IsAdmissibleInvadingBistable f θ`. -/
theorem wave_regularity_and_tail_bounds {f φ : ℝ → ℝ} {θ c : ℝ}
    (hf : IsAdmissibleInvadingBistable f θ) (hφ : IsPosInvadingBistableWave f φ c) :
    ContDiff ℝ 2 φ ∧
    (∃ M₁ > 0, ∀ z, 0 < deriv φ z ∧ deriv φ z ≤ M₁) ∧
    (∃ M₂ > 0, ∀ z, |deriv (deriv φ) z| ≤ M₂) ∧
    (∃ L₂ : ℝ≥0, LipschitzWith L₂ (deriv (deriv φ))) ∧
    (∃ C_φ > 0, ∀ z, deriv φ z ≤ C_φ * Real.exp (c * z)) := by
  obtain ⟨hθ0, -, hcd_f, -, -, -, -, hf_neg, -, -⟩ := isAdmissibleInvadingBistable_iff.mp hf
  obtain ⟨hc_pos, hφ_d, hφ'_d, hode, hφ_Ioo, hφ'_pos, hlim_bot, -⟩ :=
    isPosInvadingBistableWave_iff.mp hφ
  obtain ⟨M_f, L_f, -, -, hMf_nn, hLf_nn, -, -, -, -, hf_bdd, hf_lip, -, -⟩ :=
    exists_lipschitz_and_margins_of_isAdmissibleInvadingBistable hf
  have hφ''_eq : ∀ z, deriv (deriv φ) z = c * deriv φ z - f (φ z) := fun z ↦ by linarith [hode z]
  have hf_cont_φ : Continuous (fun z ↦ f (φ z)) :=
    hcd_f.continuousOn.comp_continuous hφ_d.continuous fun z ↦ Ioo_subset_Icc_self (hφ_Ioo z)
  have hφ''_cont : Continuous (deriv (deriv φ)) := by
    rw [show deriv (deriv φ) = fun z ↦ c * deriv φ z - f (φ z) from funext hφ''_eq]
    exact (continuous_const.mul hφ'_d.continuous).sub hf_cont_φ
  have hφ_c2 : ContDiff ℝ 2 φ := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨hφ_d, by simp, ?_⟩
    rw [contDiff_one_iff_deriv]
    exact ⟨hφ'_d, hφ''_cont⟩
  have hint_deriv : ∀ s, HasDerivAt (fun u ↦ Real.exp (-c * u) * deriv φ u)
      (-Real.exp (-c * s) * f (φ s)) s := fun s ↦ by
    have he : HasDerivAt (fun u ↦ Real.exp (-c * u)) (-c * Real.exp (-c * s)) s :=
      ((hasDerivAt_id s).const_mul (-c)).exp.congr_deriv (by simp only [id_eq]; ring)
    exact (he.fun_mul (hφ'_d s).hasDerivAt).congr_deriv (by rw [hφ''_eq s]; ring)
  -- Global upper bound `φ'(z) ≤ M_f / c`.
  have hφ'_le : ∀ z, deriv φ z ≤ M_f / c := fun z ↦ by
    have hmul : Real.exp (-c * z) * deriv φ z ≤ (M_f / c) * Real.exp (-c * z) := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (max z (-Real.log ε / c))
      have hzN : z < (N : ℝ) := (le_max_left _ _).trans_lt hN
      have hεN : Real.exp (-c * (N : ℝ)) < ε := by
        have h1 : -Real.log ε / c < (N : ℝ) := (le_max_right _ _).trans_lt hN
        have h2 : -Real.log ε < c * (N : ℝ) := by
          have := (div_lt_iff₀ hc_pos).mp h1; linarith
        rw [← Real.exp_log hε]
        exact Real.exp_lt_exp.mpr (by linarith)
      obtain ⟨R, hR_mem, hR_eq⟩ := exists_deriv_eq_slope φ
        (show (N : ℝ) < (N : ℝ) + 1 by linarith)
        hφ_d.continuous.continuousOn fun s _ ↦ (hφ_d s).differentiableWithinAt
      have hφ'R : deriv φ R ≤ 1 := by
        rw [hR_eq, add_sub_cancel_left, div_one]
        linarith [(hφ_Ioo ((N : ℝ) + 1)).2, (hφ_Ioo (N : ℝ)).1]
      have hzR : z ≤ R := hzN.le.trans hR_mem.1.le
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := z) (b := R)
        (fun s _ ↦ hint_deriv s)
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg.mul
          hf_cont_φ).intervalIntegrable z R)
      have hint_le : ∫ s in z..R, Real.exp (-c * s) * f (φ s) ≤
          (M_f / c) * Real.exp (-c * z) := by
        have h1 : ∫ s in z..R, Real.exp (-c * s) * f (φ s) ≤
            ∫ s in z..R, M_f * Real.exp (-c * s) := by
          refine intervalIntegral.integral_mono_on hzR
            (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
              hf_cont_φ).intervalIntegrable z R)
            ((continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul continuous_id))).intervalIntegrable z R) fun s _ ↦ ?_
          have hb := (abs_le.mp (hf_bdd (φ s) (Ioo_subset_Icc_self (hφ_Ioo s)))).2
          nlinarith [Real.exp_pos (-c * s)]
        have h2 : ∫ s in z..R, M_f * Real.exp (-c * s) =
            (M_f / c) * (Real.exp (-c * z) - Real.exp (-c * R)) := by
          have hp : ∀ s ∈ uIcc z R, HasDerivAt (fun u ↦ -(M_f / c) * Real.exp (-c * u))
              (M_f * Real.exp (-c * s)) s := fun s _ ↦ by
            have he : HasDerivAt (fun u ↦ Real.exp (-c * u)) (-c * Real.exp (-c * s)) s :=
              ((hasDerivAt_id s).const_mul (-c)).exp.congr_deriv (by simp only [id_eq]; ring)
            exact (he.const_mul (-(M_f / c))).congr_deriv (by field_simp [hc_pos.ne'])
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hp
            ((continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul continuous_id))).intervalIntegrable z R)]
          ring
        linarith [mul_nonneg (div_nonneg hMf_nn hc_pos.le) (Real.exp_pos (-c * R)).le]
      have hneg_int : ∫ s in z..R, -Real.exp (-c * s) * f (φ s) =
          -(∫ s in z..R, Real.exp (-c * s) * f (φ s)) := by
        rw [show (fun s ↦ -Real.exp (-c * s) * f (φ s)) =
            fun s ↦ -(Real.exp (-c * s) * f (φ s)) from funext fun _ ↦ by ring,
          intervalIntegral.integral_neg]
      have heR : Real.exp (-c * R) * deriv φ R ≤ Real.exp (-c * (N : ℝ)) := by
        have hle1 : Real.exp (-c * R) ≤ Real.exp (-c * (N : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith [hR_mem.1])
        nlinarith [Real.exp_pos (-c * R), hφ'_pos R]
      linarith
    have := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (c * z)).le
    have hcancel : Real.exp (c * z) * (Real.exp (-c * z) * deriv φ z) = deriv φ z := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    have hcancel2 : Real.exp (c * z) * ((M_f / c) * Real.exp (-c * z)) = M_f / c := by
      rw [mul_comm (M_f / c), ← mul_assoc, ← Real.exp_add]; simp
    linarith
  let M₁ : ℝ := M_f / c + 1
  have hM₁_pos : 0 < M₁ := by positivity
  let M₂ : ℝ := c * M₁ + M_f + 1
  have hM₂_pos : 0 < M₂ := by positivity
  have hφ''_bdd : ∀ z, |deriv (deriv φ) z| ≤ M₂ := fun z ↦ by
    rw [hφ''_eq z]
    have h1 := hf_bdd (φ z) (Ioo_subset_Icc_self (hφ_Ioo z))
    have h2 := hφ'_le z
    have h3 := hφ'_pos z
    exact abs_le.mpr ⟨by nlinarith [(abs_le.mp h1).2], by nlinarith [(abs_le.mp h1).1]⟩
  let K₁ : ℝ≥0 := ⟨M₁, hM₁_pos.le⟩
  let K₂ : ℝ≥0 := ⟨M₂, hM₂_pos.le⟩
  have hφ_lip : LipschitzWith K₁ φ :=
    lipschitzWith_of_nnNorm_deriv_le hφ_d fun z ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_of_pos (hφ'_pos z)]
      change deriv φ z ≤ M₁
      linarith [hφ'_le z]
  have hφ'_lip : LipschitzWith K₂ (deriv φ) :=
    lipschitzWith_of_nnNorm_deriv_le hφ'_d fun z ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
      exact hφ''_bdd z
  let L₂ : ℝ≥0 := ⟨c * M₂ + L_f * M₁, by positivity⟩
  have hφ''_lip : LipschitzWith L₂ (deriv (deriv φ)) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.dist_eq, Real.dist_eq, hφ''_eq x, hφ''_eq y]
    have h1 : |deriv φ x - deriv φ y| ≤ M₂ * |x - y| := by
      have h := lipschitzWith_iff_dist_le_mul.mp hφ'_lip x y
      rwa [Real.dist_eq, Real.dist_eq] at h
    have h2 : |f (φ x) - f (φ y)| ≤ L_f * |φ x - φ y| :=
      hf_lip (φ x) (Ioo_subset_Icc_self (hφ_Ioo x)) (φ y) (Ioo_subset_Icc_self (hφ_Ioo y))
    have h3 : |φ x - φ y| ≤ M₁ * |x - y| := by
      have h := lipschitzWith_iff_dist_le_mul.mp hφ_lip x y
      rwa [Real.dist_eq, Real.dist_eq] at h
    calc |c * deriv φ x - f (φ x) - (c * deriv φ y - f (φ y))|
        = |c * (deriv φ x - deriv φ y) - (f (φ x) - f (φ y))| := by ring_nf
      _ ≤ |c * (deriv φ x - deriv φ y)| + |f (φ x) - f (φ y)| := abs_sub _ _
      _ = c * |deriv φ x - deriv φ y| + |f (φ x) - f (φ y)| := by
          rw [abs_mul, abs_of_pos hc_pos]
      _ ≤ c * (M₂ * |x - y|) + L_f * (M₁ * |x - y|) := by
          have h23 : |f (φ x) - f (φ y)| ≤ L_f * (M₁ * |x - y|) :=
            h2.trans (mul_le_mul_of_nonneg_left h3 hLf_nn)
          nlinarith
      _ = (L₂ : ℝ) * |x - y| := by change _ = (c * M₂ + L_f * M₁) * |x - y|; ring
  -- Exponential left-tail decay: on `(-∞, z_θ]`, `f(φ(s)) < 0`, so `e^{-c s} φ'(s)` increases.
  obtain ⟨z_θ, hz_θ⟩ := eventually_atBot.mp (hlim_bot.eventually (gt_mem_nhds hθ0))
  have hmono : MonotoneOn (fun u ↦ Real.exp (-c * u) * deriv φ u) (Iic z_θ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic z_θ)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        hφ'_d.continuous).continuousOn
      (fun s _ ↦ (hint_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [(hint_deriv s).deriv]
    have hs_le : s ≤ z_θ := interior_subset hs
    have hf_lt : f (φ s) < 0 := hf_neg (φ s) ⟨(hφ_Ioo s).1, hz_θ s hs_le⟩
    nlinarith [Real.exp_pos (-c * s)]
  let C_φ : ℝ := max (Real.exp (-c * z_θ) * deriv φ z_θ) (M₁ * Real.exp (-c * z_θ))
  have hC_φ_pos : 0 < C_φ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have htail : ∀ z, deriv φ z ≤ C_φ * Real.exp (c * z) := fun z ↦ by
    by_cases hz : z ≤ z_θ
    · have h1 := hmono hz (le_rfl : z_θ ≤ z_θ) hz
      have h2 : Real.exp (-c * z) * deriv φ z ≤ C_φ := h1.trans (le_max_left _ _)
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (c * z)).le
      have hcancel : Real.exp (c * z) * (Real.exp (-c * z) * deriv φ z) = deriv φ z := by
        rw [← mul_assoc, ← Real.exp_add]; simp
      linarith
    · push Not at hz
      have h1 : Real.exp (c * z_θ) ≤ Real.exp (c * z) := Real.exp_le_exp.mpr (by nlinarith)
      have h2 : M₁ ≤ C_φ * Real.exp (c * z_θ) := by
        have hm : M₁ * Real.exp (-c * z_θ) ≤ C_φ := le_max_right _ _
        have h3 := mul_le_mul_of_nonneg_right hm (Real.exp_pos (c * z_θ)).le
        have hc : M₁ * Real.exp (-c * z_θ) * Real.exp (c * z_θ) = M₁ := by
          rw [mul_assoc, ← Real.exp_add]; simp
        linarith
      have h3 : C_φ * Real.exp (c * z_θ) ≤ C_φ * Real.exp (c * z) :=
        mul_le_mul_of_nonneg_left h1 hC_φ_pos.le
      linarith [hφ'_le z]
  exact ⟨hφ_c2, ⟨M₁, hM₁_pos, fun z ↦ ⟨hφ'_pos z, by linarith [hφ'_le z]⟩⟩,
    ⟨M₂, hM₂_pos, hφ''_bdd⟩, ⟨L₂, hφ''_lip⟩, ⟨C_φ, hC_φ_pos, htail⟩⟩

private def barrierShift {n : ℕ} (φ ξ r : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  φ (axialCoord x + ξ t) + r t

private lemma hasDerivAt_time_barrierShift {n : ℕ} {φ ξ r : ℝ → ℝ} {t : ℝ}
    (hφ : Differentiable ℝ φ) (hξ : DifferentiableAt ℝ ξ t) (hr : DifferentiableAt ℝ r t)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s ↦ barrierShift φ ξ r s x)
      (deriv φ (axialCoord x + ξ t) * deriv ξ t + deriv r t) t :=
  ((hφ (axialCoord x + ξ t)).hasDerivAt.comp t
    (by simpa using hξ.hasDerivAt.const_add (axialCoord x))).add hr.hasDerivAt

private lemma fderiv_barrierShift {n : ℕ} (hn : 0 < n) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (ξ r : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (barrierShift φ ξ r t) x =
      deriv φ (axialCoord x + ξ t) • (EuclideanSpace.proj (𝕜 := ℝ) ⟨0, hn⟩) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hn⟩
  have hinner : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ L y + ξ t) L x := by
    simpa using (L.hasFDerivAt (x := x)).add_const (ξ t)
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ φ (L y + ξ t) + r t)
      (deriv φ (L x + ξ t) • L) x := by
    simpa using ((hφ (L x + ξ t)).hasDerivAt.comp_hasFDerivAt x hinner).add_const (r t)
  rw [show barrierShift (n := n) φ ξ r t = fun y ↦ φ (L y + ξ t) + r t from
    funext fun y ↦ by simp [barrierShift, L, hn], hcomp.fderiv]; simp [L, hn]

private lemma gradient_barrierShift {n : ℕ} (hn : 0 < n) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (ξ r : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (barrierShift φ ξ r t) x =
      deriv φ (axialCoord x + ξ t) • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) := by
  apply ext_inner_right ℝ; intro v
  rw [gradient, InnerProductSpace.toDual_symm_apply, fderiv_barrierShift hn hφ ξ r t x,
    inner_smul_left, EuclideanSpace.inner_single_left]; simp

private lemma inner_grad_cylLiftNormal_barrierShift {n : ℕ} (hn : 0 < n) {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (ξ r : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ν' : EuclideanSpace ℝ (Fin (n - 1))) :
    inner ℝ (gradient (barrierShift φ ξ r t) x) (cylLiftNormal ν') = 0 := by
  rw [gradient_barrierShift hn hφ ξ r t x, inner_smul_left, EuclideanSpace.inner_single_left]
  have h0 : (cylLiftNormal ν') ⟨0, hn⟩ = 0 := by
    rw [← axialCoord_of_pos hn, axialCoord_cylLiftNormal]
  simp [h0]

private lemma deriv_add_stationaryDriftOp_barrierShift {n : ℕ} (hn : 0 < n)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {φ ξ r : ℝ → ℝ} {t : ℝ}
    (hφ : Differentiable ℝ φ) (hdφ : Differentiable ℝ (deriv φ))
    (hξ : DifferentiableAt ℝ ξ t) (hr : DifferentiableAt ℝ r t) (x : EuclideanSpace ℝ (Fin n)) :
    deriv (fun s ↦ barrierShift φ ξ r s x) t + stationaryDriftOp k (barrierShift φ ξ r t) x =
      deriv φ (axialCoord x + ξ t) * deriv ξ t + deriv r t -
        deriv (deriv φ) (axialCoord x + ξ t) +
        axialCoord (k x) * deriv φ (axialCoord x + ξ t) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hn⟩
  have hinner : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ L y + ξ t) L x := by
    simpa using (L.hasFDerivAt (x := x)).add_const (ξ t)
  have h2 : HasFDerivAt (fderiv ℝ (barrierShift φ ξ r t))
      ((deriv (deriv φ) (L x + ξ t) • L).smulRight L) x := by
    rw [show fderiv ℝ (barrierShift φ ξ r t) = fun y ↦ deriv φ (L y + ξ t) • L from
      funext fun y ↦ by simpa [L, hn] using fderiv_barrierShift hn hφ ξ r t y]
    exact ((hdφ (L x + ξ t)).hasDerivAt.comp_hasFDerivAt x hinner).smul_const L
  have hlap : Δ (barrierShift φ ξ r t) x = deriv (deriv φ) (axialCoord x + ξ t) := by
    rw [← sum_diag_hessianMatrix_eq_laplacian]
    have hterm : ∀ i : Fin n, hessianMatrix (barrierShift φ ξ r t) x i i =
        if i = ⟨0, hn⟩ then deriv (deriv φ) (axialCoord x + ξ t) else 0 := fun i ↦ by
      rw [hessianMatrix_apply, h2.fderiv]
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
      by_cases hi : i = ⟨0, hn⟩
      · subst hi; simp [L, hn]
      · simp [L, hi, Ne.symm hi]
    simp_rw [hterm]; simp
  have hdrift : inner ℝ (k x) (gradient (barrierShift φ ξ r t) x) =
      axialCoord (k x) * deriv φ (axialCoord x + ξ t) := by
    rw [gradient_barrierShift hn hφ ξ r t x, inner_smul_right, EuclideanSpace.inner_single_right]
    simp [hn, mul_comm]
  rw [(hasDerivAt_time_barrierShift hφ hξ hr x).deriv, stationaryDriftOp_apply, hlap, hdrift]; ring

private lemma barrierShift_regularity {n : ℕ} (hn : 0 < n) {φ ξ r : ℝ → ℝ}
    (hφ_c2 : ContDiff ℝ 2 φ) (hξ : Differentiable ℝ ξ) (hr : Differentiable ℝ r) :
    Continuous (Function.uncurry (barrierShift (n := n) φ ξ r)) ∧
    (∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      DifferentiableAt ℝ (fun s ↦ barrierShift φ ξ r s x) t) ∧
    (∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), ContDiffAt ℝ 1 (barrierShift φ ξ r t) x) ∧
    (∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), ContDiffAt ℝ 2 (barrierShift φ ξ r t) x) := by
  have hc2 : ∀ t : ℝ, ContDiff ℝ 2 (barrierShift (n := n) φ ξ r t) := fun t ↦ by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hn⟩
    rw [show barrierShift (n := n) φ ξ r t = fun y ↦ φ (L y + ξ t) + r t from
      funext fun y ↦ by simp [barrierShift, L, hn]]
    exact (hφ_c2.comp (L.contDiff.add contDiff_const)).add contDiff_const
  exact ⟨(hφ_c2.continuous.comp ((continuous_axialCoord.comp continuous_snd).add
      (hξ.continuous.comp continuous_fst))).add (hr.continuous.comp continuous_fst),
    fun t x ↦ (hasDerivAt_time_barrierShift (hφ_c2.differentiable (by decide))
      (hξ t) (hr t) x).differentiableAt,
    fun t x ↦ ((hc2 t).of_le one_le_two).contDiffAt, fun t x ↦ (hc2 t).contDiffAt⟩

/-- **Explicit ancient Fife–McLeod barriers** on `(-∞, T₀]` for `n ≥ 2`, a smooth bounded
cross-section `Ω`, an admissible invading bistable nonlinearity `f`, a positive invading bistable
wave `(φ, c)`, and a localized `C¹` cylindrical drift `k`: yields `T₀ ≤ -1`, `α > 0`, and `B > 0`
such that every `[0, 1]`-valued classical Neumann solution `u` on `[m, T₀] × closure (cylDomain Ω)`
(`m < T₀`) starting from `u m x = φ (axialCoord x + c * m)` is trapped uniformly:
`φ (axialCoord x + c * t - B * exp (α * t)) - exp (α * t) ≤ u t x` and
`u t x ≤ φ (axialCoord x + c * t + B * exp (α * t)) + exp (α * t)`. -/
theorem exists_ancient_fifeMcLeod_barriers {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : IsSmoothBoundedDomain Ω)
    {f φ : ℝ → ℝ} {θ c : ℝ} (hf : IsAdmissibleInvadingBistable f θ)
    (hφ : IsPosInvadingBistableWave f φ c)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : ℝ}
    (hk : HasLocalizedCylDrift Ω k x₀) :
    ∃ (T₀ α B : ℝ), T₀ ≤ -1 ∧ 0 < α ∧ 0 < B ∧
      ∀ {m : ℝ}, m < T₀ → ∀ {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn (Function.uncurry u) (Icc m T₀ ×ˢ closure (cylDomain Ω)) →
        (∀ t ∈ Icc m T₀, ∀ x ∈ closure (cylDomain Ω), u t x ∈ Icc (0 : ℝ) 1) →
        (∀ t ∈ Ioc m T₀, ∀ x ∈ cylDomain Ω, DifferentiableAt ℝ (fun s ↦ u s x) t) →
        (∀ t ∈ Ioc m T₀, ∀ x ∈ cylLateralBoundary Ω, ContDiffAt ℝ 1 (u t) x) →
        (∀ t ∈ Ioc m T₀, ∀ x ∈ cylDomain Ω, ContDiffAt ℝ 2 (u t) x) →
        (∀ x ∈ closure (cylDomain Ω), u m x = φ (axialCoord x + c * m)) →
        (∀ t ∈ Ioc m T₀, ∀ x ∈ cylDomain Ω,
          deriv (fun s ↦ u s x) t + stationaryDriftOp k (u t) x = f (u t x)) →
        (∀ t ∈ Ioc m T₀, ∀ x ∈ cylLateralBoundary Ω,
          ∀ ν', HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
            inner ℝ (gradient (u t) x) (cylLiftNormal ν') = 0) →
        ∀ t ∈ Icc m T₀, ∀ x ∈ closure (cylDomain Ω),
          φ (axialCoord x + c * t - B * Real.exp (α * t)) - Real.exp (α * t) ≤ u t x ∧
          u t x ≤ φ (axialCoord x + c * t + B * Real.exp (α * t)) + Real.exp (α * t) := by
  have hn0 : 0 < n := by omega
  obtain ⟨hx₀_pos, hk_cd, hk_supp⟩ := hasLocalizedCylDrift_iff.mp hk
  obtain ⟨hc_pos, hφ_d, hφ'_d, hode, hφ_Ioo, hφ'_pos, hlim_bot, hlim_top⟩ :=
    isPosInvadingBistableWave_iff.mp hφ
  obtain ⟨M_f, L_f, δ₀, γ₀, -, hLf_nn, hδ₀_pos, hδ₀_θ, hδ₀_1θ, hγ₀_pos, -, hf_lip,
    hmargin0, hmargin1⟩ := exists_lipschitz_and_margins_of_isAdmissibleInvadingBistable hf
  obtain ⟨hφ_c2, -, -, -, ⟨C_φ, hC_φ_pos, htail⟩⟩ := wave_regularity_and_tail_bounds hf hφ
  -- Bound `‖k x‖` uniformly on `closure (cylDomain Ω)`.
  let K_k : Set (EuclideanSpace ℝ (Fin n)) :=
    (cylSplitEquiv hn0).symm '' (closure Ω ×ˢ Icc (-x₀) 0)
  have hKk_compact : IsCompact K_k :=
    (hΩ.isCompact_closure.prod isCompact_Icc).image (cylSplitEquiv hn0).symm.continuous
  obtain ⟨M_k, hMk_nn, hk_bdd⟩ : ∃ M_k ≥ 0, ∀ x ∈ closure (cylDomain Ω), ‖k x‖ ≤ M_k := by
    by_cases hne : K_k.Nonempty
    · obtain ⟨x_max, -, hx_max⟩ :=
        hKk_compact.exists_isMaxOn hne hk_cd.continuous.norm.continuousOn
      refine ⟨‖k x_max‖, norm_nonneg _, fun x hx ↦ ?_⟩
      by_cases hax : axialCoord x < -x₀ ∨ 0 < axialCoord x
      · rw [hk_supp x hx hax, norm_zero]; exact norm_nonneg _
      · push Not at hax
        have hxK : x ∈ K_k := ⟨(cylCrossProj x, axialCoord x),
          ⟨by rwa [closure_cylDomain hn0, mem_preimage] at hx, hax⟩,
          by simp [cylCoordInsert_cylCrossProj_axialCoord hn0]⟩
        exact hx_max hxK
    · refine ⟨0, le_rfl, fun x hx ↦ ?_⟩
      by_cases hax : axialCoord x < -x₀ ∨ 0 < axialCoord x
      · rw [hk_supp x hx hax, norm_zero]
      · push Not at hax
        exfalso
        exact hne ⟨x, (cylCrossProj x, axialCoord x),
          ⟨by rwa [closure_cylDomain hn0, mem_preimage] at hx, hax⟩,
          by simp [cylCoordInsert_cylCrossProj_axialCoord hn0]⟩
  -- Positive lower bound `m₀ > 0` for `φ'` on `{z | φ z ∈ [δ₀, 1 - δ₀]}`.
  obtain ⟨z₁, hz₁⟩ := eventually_atBot.mp (hlim_bot.eventually (gt_mem_nhds hδ₀_pos))
  obtain ⟨z₂, hz₂⟩ :=
    eventually_atTop.mp (hlim_top.eventually (lt_mem_nhds (by linarith : 1 - δ₀ < 1)))
  let a_z : ℝ := min z₁ z₂
  let b_z : ℝ := max z₁ z₂
  have hab_z : a_z ≤ b_z := (min_le_left _ _).trans (le_max_left _ _)
  obtain ⟨z_min, hz_min, hmin_φ'⟩ := (isCompact_Icc (a := a_z) (b := b_z)).exists_isMinOn
    ⟨a_z, left_mem_Icc.mpr hab_z⟩ hφ'_d.continuous.continuousOn
  let m₀ : ℝ := deriv φ z_min
  have hm₀_pos : 0 < m₀ := hφ'_pos z_min
  have hmid_φ' : ∀ z, φ z ∈ Icc δ₀ (1 - δ₀) → m₀ ≤ deriv φ z := fun z hz ↦ by
    have h1 : a_z ≤ z := by
      by_contra hlt; push Not at hlt
      have := hz₁ z (hlt.le.trans (min_le_left _ _))
      linarith [hz.1]
    have h2 : z ≤ b_z := by
      by_contra hlt; push Not at hlt
      have := hz₂ z ((le_max_right _ _).trans hlt.le)
      linarith [hz.2]
    exact hmin_φ' ⟨h1, h2⟩
  -- Choose Fife–McLeod parameters `α, B, T₀`.
  let α : ℝ := min (γ₀ / 2) (c ^ 2 / 2)
  have hα_pos : 0 < α := lt_min (half_pos hγ₀_pos) (half_pos (sq_pos_of_pos hc_pos))
  have hc2_sub : c ^ 2 / 2 ≤ c ^ 2 - α := by linarith [min_le_right (γ₀ / 2) (c ^ 2 / 2)]
  let B : ℝ := (L_f + γ₀) / (α * m₀)
  have hB_pos : 0 < B := by positivity
  let R_drift : ℝ := (4 * (M_k * C_φ * Real.exp (c * B * δ₀) + 1)) / γ₀
  have hR_pos : 0 < R_drift := by positivity
  let T₀ : ℝ := min (-1) (min (Real.log δ₀ / α) (-Real.log R_drift / (c ^ 2 - α)))
  have hT₀_le : T₀ ≤ -1 := min_le_left _ _
  have hq_le_δ₀ : ∀ t ≤ T₀, Real.exp (α * t) ≤ δ₀ := fun t ht ↦ by
    have h1 : t ≤ Real.log δ₀ / α := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : α * t ≤ Real.log δ₀ := by
      have := (le_div_iff₀ hα_pos).mp h1; linarith
    calc Real.exp (α * t) ≤ Real.exp (Real.log δ₀) := Real.exp_le_exp.mpr h2
      _ = δ₀ := Real.exp_log hδ₀_pos
  have hdrift_exp : ∀ t ≤ T₀,
      M_k * C_φ * Real.exp (c * B * δ₀) * Real.exp ((c ^ 2 - α) * t) ≤ γ₀ / 4 := fun t ht ↦ by
    have hca_pos : 0 < c ^ 2 - α := lt_of_lt_of_le (half_pos (sq_pos_of_pos hc_pos)) hc2_sub
    have h1 : t ≤ -Real.log R_drift / (c ^ 2 - α) :=
      ht.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : (c ^ 2 - α) * t ≤ -Real.log R_drift := by
      have := (le_div_iff₀ hca_pos).mp h1; linarith
    have h3 : Real.exp ((c ^ 2 - α) * t) ≤ R_drift⁻¹ := by
      calc Real.exp ((c ^ 2 - α) * t) ≤ Real.exp (-Real.log R_drift) := Real.exp_le_exp.mpr h2
        _ = R_drift⁻¹ := by rw [Real.exp_neg, Real.exp_log hR_pos]
    have h4 : M_k * C_φ * Real.exp (c * B * δ₀) * R_drift⁻¹ ≤ γ₀ / 4 := by
      dsimp only [R_drift]
      have hden : 0 < 4 * (M_k * C_φ * Real.exp (c * B * δ₀) + 1) := by positivity
      rw [inv_div, ← mul_div_assoc, div_le_iff₀ hden]
      nlinarith
    exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans h4
  refine ⟨T₀, α, B, hT₀_le, hα_pos, hB_pos, ?_⟩
  intro m hm u hu_cont hu_Icc hu_dt hu_c1 hu_c2 hu_init hu_pde hu_bc
  let ξ_sub : ℝ → ℝ := fun t ↦ c * t - B * Real.exp (α * t)
  let ξ_sup : ℝ → ℝ := fun t ↦ c * t + B * Real.exp (α * t)
  let q : ℝ → ℝ := fun t ↦ Real.exp (α * t)
  let w_sub : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := barrierShift φ ξ_sub (-q)
  let w_sup : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := barrierShift φ ξ_sup q
  have hw_sub_apply : ∀ s y, w_sub s y = φ (axialCoord y + ξ_sub s) - q s := fun s y ↦ by
    dsimp only [w_sub, barrierShift, Pi.neg_apply]; ring
  have hw_sup_apply : ∀ s y, w_sup s y = φ (axialCoord y + ξ_sup s) + q s := fun _ _ ↦ rfl
  have hq_d : ∀ t, HasDerivAt q (α * Real.exp (α * t)) t := fun t ↦
    ((hasDerivAt_id t).const_mul α).exp.congr_deriv (by simp only [id_eq]; ring)
  have hξ_sub_d : ∀ t, HasDerivAt ξ_sub (c - α * B * Real.exp (α * t)) t := fun t ↦
    (((hasDerivAt_id t).const_mul c).fun_sub ((hq_d t).const_mul B)).congr_deriv (by ring)
  have hξ_sup_d : ∀ t, HasDerivAt ξ_sup (c + α * B * Real.exp (α * t)) t := fun t ↦
    (((hasDerivAt_id t).const_mul c).fun_add ((hq_d t).const_mul B)).congr_deriv (by ring)
  have hsub_reg := barrierShift_regularity (n := n) hn0 hφ_c2
    (fun t ↦ (hξ_sub_d t).differentiableAt) (fun t ↦ (hq_d t).differentiableAt.neg)
  have hsup_reg := barrierShift_regularity (n := n) hn0 hφ_c2
    (fun t ↦ (hξ_sup_d t).differentiableAt) (fun t ↦ (hq_d t).differentiableAt)
  have hφ_strict : StrictMono φ := strictMono_of_deriv_pos hφ'_pos
  -- Bound `|axialCoord (k x) * φ'(z)|` for `t ≤ T₀`.
  have hdrift_term : ∀ (s : ℝ), s ≤ T₀ → ∀ x ∈ cylDomain Ω, ∀ z : ℝ,
      z ≤ axialCoord x + c * s + B * δ₀ →
      |axialCoord (k x) * deriv φ z| ≤ (γ₀ / 4) * q s := fun s hs x hx z hz ↦ by
    by_cases hax : axialCoord x < -x₀ ∨ 0 < axialCoord x
    · rw [hk_supp x (subset_closure hx) hax, axialCoord_zero, zero_mul, abs_zero]
      exact mul_nonneg (by positivity) (Real.exp_pos _).le
    · push Not at hax
      have hk_ax : |axialCoord (k x)| ≤ M_k := by
        have h1 : |axialCoord (k x)| ≤ ‖k x‖ := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg _)]
          apply Real.sqrt_le_sqrt
          conv_rhs => rw [← cylCoordInsert_cylCrossProj_axialCoord hn0 (k x)]
          rw [norm_cylCoordInsert_sq hn0]; nlinarith [sq_nonneg ‖cylCrossProj (k x)‖]
        exact h1.trans (hk_bdd x (subset_closure hx))
      have hz_le : z ≤ c * s + B * δ₀ := by linarith [hax.2]
      have hexp_z : Real.exp (c * z) ≤ Real.exp (c * B * δ₀) * Real.exp (c ^ 2 * s) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hsplit : Real.exp (c ^ 2 * s) = Real.exp ((c ^ 2 - α) * s) * Real.exp (α * s) := by
        rw [← Real.exp_add]; congr 1; ring
      calc |axialCoord (k x) * deriv φ z|
          = |axialCoord (k x)| * deriv φ z := by rw [abs_mul, abs_of_pos (hφ'_pos z)]
        _ ≤ M_k * (C_φ * Real.exp (c * z)) :=
            mul_le_mul hk_ax (htail z) (hφ'_pos z).le hMk_nn
        _ ≤ M_k * (C_φ * (Real.exp (c * B * δ₀) * Real.exp (c ^ 2 * s))) := by
            gcongr
        _ = (M_k * C_φ * Real.exp (c * B * δ₀) * Real.exp ((c ^ 2 - α) * s)) * q s := by
            rw [hsplit]; dsimp only [q]; ring
        _ ≤ (γ₀ / 4) * q s := by
            gcongr; exact hdrift_exp s hs
  -- Lower comparison: `w_sub ≤ u` on `[m, T₀] × closure (cylDomain Ω)`.
  have hlower : ∀ t ∈ Icc m T₀, ∀ x ∈ closure (cylDomain Ω), w_sub t x ≤ u t x := by
    intro t ht' x hx
    have hnn := cyl_weak_minimum_active hn hΩ hMk_nn
      (fun y hy ↦ hk_bdd y (subset_closure hy)) hm (-L_f) (w := fun s y ↦ u s y - w_sub s y)
      (hu_cont.sub hsub_reg.1.continuousOn)
      ⟨1, fun s hs y hy ↦ by
        have h1 := (hu_Icc s hs y hy).1
        have h2 := (hφ_Ioo (axialCoord y + ξ_sub s)).2
        rw [hw_sub_apply]
        linarith only [h1, h2, Real.exp_pos (α * s)]⟩
      (fun s hs y hy ↦ (hu_dt s hs y hy).sub (hsub_reg.2.1 s y))
      (fun s hs y hy ↦ (hu_c1 s hs y hy).sub (hsub_reg.2.2.1 s y))
      (fun s hs y hy ↦ (hu_c2 s hs y hy).sub (hsub_reg.2.2.2 s y))
      (fun y hy ↦ by
        rw [hu_init y hy, hw_sub_apply]
        have hlt : axialCoord y + ξ_sub m < axialCoord y + c * m := by
          dsimp only [ξ_sub]; linarith only [mul_pos hB_pos (Real.exp_pos (α * m))]
        linarith only [hφ_strict hlt, Real.exp_pos (α * m)])
      (fun s hs y hy hneg ↦ by
        have hw_pos : 0 < w_sub s y := by
          linarith only [hneg, (hu_Icc s ⟨hs.1.le, hs.2⟩ y (subset_closure hy)).1]
        have hw_le1 : w_sub s y ≤ 1 := by
          rw [hw_sub_apply]
          linarith only [(hφ_Ioo (axialCoord y + ξ_sub s)).2, Real.exp_pos (α * s)]
        have hdt_sub : deriv (fun r ↦ u r y - w_sub r y) s =
            deriv (fun r ↦ u r y) s - deriv (fun r ↦ w_sub r y) s :=
          ((hu_dt s hs y hy).hasDerivAt.fun_sub (hsub_reg.2.1 s y).hasDerivAt).deriv
        have hlap_sub : Δ (fun z ↦ u s z - w_sub s z) y = Δ (u s) y - Δ (w_sub s) y :=
          (hu_c2 s hs y hy).laplacian_sub (hsub_reg.2.2.2 s y)
        have hgr_sub : gradient (fun z ↦ u s z - w_sub s z) y =
            gradient (u s) y - gradient (w_sub s) y := by
          have hfd := ((hu_c2 s hs y hy).differentiableAt (by norm_num)).hasFDerivAt.fun_sub
            ((hsub_reg.2.2.2 s y).differentiableAt (by norm_num)).hasFDerivAt
          change (InnerProductSpace.toDual ℝ _).symm
            (fderiv ℝ (fun z ↦ u s z - w_sub s z) y) = _
          rw [hfd.fderiv, map_sub]; rfl
        rw [hdt_sub, stationaryDriftOp_apply, hlap_sub, hgr_sub, inner_sub_right]
        have hup := hu_pde s hs y hy
        rw [stationaryDriftOp_apply] at hup
        have hws_pde : deriv (fun r ↦ w_sub r y) s + stationaryDriftOp k (w_sub s) y ≤
            f (w_sub s y) := by
          rw [deriv_add_stationaryDriftOp_barrierShift hn0 hφ_d hφ'_d
            (hξ_sub_d s).differentiableAt (hq_d s).differentiableAt.neg y]
          rw [(hξ_sub_d s).deriv, (hq_d s).neg.deriv, hw_sub_apply]
          let z := axialCoord y + ξ_sub s
          have hode_z := hode z
          have hqs_le : q s ≤ δ₀ := hq_le_δ₀ s hs.2
          have hqs_pos : 0 < q s := Real.exp_pos _
          have hw_pos' : 0 < φ z - q s := by rwa [hw_sub_apply] at hw_pos
          have hw_le1' : φ z - q s ≤ 1 := by rwa [hw_sub_apply] at hw_le1
          have hdr := hdrift_term s hs.2 y hy z (by
            dsimp only [z, ξ_sub]
            have h1 : 0 ≤ B * Real.exp (α * s) := mul_nonneg hB_pos.le (Real.exp_pos _).le
            have h2 : 0 ≤ B * δ₀ := mul_nonneg hB_pos.le hδ₀_pos.le
            linarith only [h1, h2])
          have hdr_le : axialCoord (k y) * deriv φ z ≤ (γ₀ / 4) * q s := (abs_le.mp hdr).2
          have hf_diff_le : f (φ z) - f (φ z - q s) ≤
              if φ z ∈ Icc δ₀ (1 - δ₀) then L_f * q s else -γ₀ * q s := by
            by_cases hmid : φ z ∈ Icc δ₀ (1 - δ₀)
            · simp only [hmid, ↓reduceIte]
              have h1 := hf_lip (φ z) (Ioo_subset_Icc_self (hφ_Ioo z)) (φ z - q s)
                ⟨hw_pos'.le, hw_le1'⟩
              rw [show φ z - (φ z - q s) = q s by ring, abs_of_pos hqs_pos] at h1
              exact (abs_le.mp h1).2
            · simp only [hmid, ↓reduceIte]
              rw [mem_Icc, not_and_or, not_le, not_le] at hmid
              rcases hmid with hlt | hgt
              · have hm := hmargin0 (φ z - q s)
                  ⟨hw_pos'.le, by linarith only [hlt, hqs_pos, hδ₀_pos]⟩
                  (φ z) ⟨(hφ_Ioo z).1.le, by linarith only [hlt, hδ₀_pos]⟩
                  (by linarith only [hqs_pos])
                linarith only [hm]
              · have hm := hmargin1 (φ z - q s) ⟨by linarith only [hgt, hqs_le], hw_le1'⟩
                  (φ z) ⟨by linarith only [hgt, hδ₀_pos], (hφ_Ioo z).2.le⟩
                  (by linarith only [hqs_pos])
                linarith only [hm]
          have hmain : -α * B * q s * deriv φ z - α * q s +
              axialCoord (k y) * deriv φ z + (f (φ z) - f (φ z - q s)) ≤ 0 := by
            have hαq : 0 < α * q s := mul_pos hα_pos hqs_pos
            have hγq : 0 < γ₀ * q s := mul_pos hγ₀_pos hqs_pos
            by_cases hmid : φ z ∈ Icc δ₀ (1 - δ₀)
            · simp only [hmid, ↓reduceIte] at hf_diff_le
              have hφ'm : m₀ ≤ deriv φ z := hmid_φ' z hmid
              have hαB : α * B * m₀ = L_f + γ₀ := by
                dsimp only [B]; field_simp [hα_pos.ne', hm₀_pos.ne']
              have h1 : (L_f + γ₀) * q s ≤ α * B * q s * deriv φ z := by
                calc (L_f + γ₀) * q s = (α * B * m₀) * q s := by rw [hαB]
                  _ = α * B * q s * m₀ := by ring
                  _ ≤ α * B * q s * deriv φ z := by gcongr
              linarith only [h1, hdr_le, hf_diff_le, hαq, hγq]
            · simp only [hmid, ↓reduceIte] at hf_diff_le
              have h1 : 0 ≤ α * B * q s * deriv φ z :=
                mul_nonneg (by positivity) (hφ'_pos z).le
              linarith only [h1, hdr_le, hf_diff_le, hαq, hγq]
          have hring : deriv φ z * (c - α * B * q s) + -(α * q s) - deriv (deriv φ) z +
              axialCoord (k y) * deriv φ z - f (φ z - q s) =
              -(deriv (deriv φ) z - c * deriv φ z + f (φ z)) +
              (-α * B * q s * deriv φ z - α * q s +
                axialCoord (k y) * deriv φ z + (f (φ z) - f (φ z - q s))) := by ring
          change deriv φ z * (c - α * B * q s) + -(α * q s) - deriv (deriv φ) z +
            axialCoord (k y) * deriv φ z ≤ f (φ z - q s)
          linarith only [hring, hmain, hode_z]
        rw [stationaryDriftOp_apply] at hws_pde
        have hfl := hf_lip (u s y) (hu_Icc s ⟨hs.1.le, hs.2⟩ y (subset_closure hy)) (w_sub s y)
          ⟨hw_pos.le, hw_le1⟩
        rw [abs_of_neg hneg] at hfl
        have hfl' : L_f * (u s y - w_sub s y) ≤ f (u s y) - f (w_sub s y) := by
          have h1 := (abs_le.mp hfl).1
          rw [mul_neg, neg_neg] at h1; exact h1
        linarith only [hup, hws_pde, hfl'])
      (fun s hs y hy _ ν' hν' ↦ by
        have hfd := ((hu_c1 s hs y hy).differentiableAt one_ne_zero).hasFDerivAt.fun_sub
          ((hsub_reg.2.2.1 s y).differentiableAt one_ne_zero).hasFDerivAt
        have hgr : gradient (fun z ↦ u s z - w_sub s z) y =
            gradient (u s) y - gradient (w_sub s) y := by
          change (InnerProductSpace.toDual ℝ _).symm
            (fderiv ℝ (fun z ↦ u s z - w_sub s z) y) = _
          rw [hfd.fderiv, map_sub]; rfl
        rw [hgr, inner_sub_left, hu_bc s hs y hy ν' hν',
          inner_grad_cylLiftNormal_barrierShift hn0 hφ_d ξ_sub (-q) s y ν', sub_self])
      t ht' x hx
    linarith only [hnn]
  -- Upper comparison: `u ≤ w_sup` on `[m, T₀] × closure (cylDomain Ω)`.
  have hupper : ∀ t ∈ Icc m T₀, ∀ x ∈ closure (cylDomain Ω), u t x ≤ w_sup t x := by
    intro t ht' x hx
    have hnn := cyl_weak_minimum_active hn hΩ hMk_nn
      (fun y hy ↦ hk_bdd y (subset_closure hy)) hm (-L_f) (w := fun s y ↦ w_sup s y - u s y)
      (hsup_reg.1.continuousOn.sub hu_cont)
      ⟨1, fun s hs y hy ↦ by
        have h1 := (hu_Icc s hs y hy).2
        have h2 := (hφ_Ioo (axialCoord y + ξ_sup s)).1
        rw [hw_sup_apply]
        linarith only [h1, h2, Real.exp_pos (α * s)]⟩
      (fun s hs y hy ↦ (hsup_reg.2.1 s y).sub (hu_dt s hs y hy))
      (fun s hs y hy ↦ (hsup_reg.2.2.1 s y).sub (hu_c1 s hs y hy))
      (fun s hs y hy ↦ (hsup_reg.2.2.2 s y).sub (hu_c2 s hs y hy))
      (fun y hy ↦ by
        rw [hu_init y hy, hw_sup_apply]
        have hlt : axialCoord y + c * m < axialCoord y + ξ_sup m := by
          dsimp only [ξ_sup]; linarith only [mul_pos hB_pos (Real.exp_pos (α * m))]
        linarith only [hφ_strict hlt, Real.exp_pos (α * m)])
      (fun s hs y hy hneg ↦ by
        have hw_lt1 : w_sup s y < 1 := by
          linarith only [hneg, (hu_Icc s ⟨hs.1.le, hs.2⟩ y (subset_closure hy)).2]
        have hw_nn : 0 ≤ w_sup s y := by
          rw [hw_sup_apply]
          linarith only [(hφ_Ioo (axialCoord y + ξ_sup s)).1, Real.exp_pos (α * s)]
        have hdt_sub : deriv (fun r ↦ w_sup r y - u r y) s =
            deriv (fun r ↦ w_sup r y) s - deriv (fun r ↦ u r y) s :=
          ((hsup_reg.2.1 s y).hasDerivAt.fun_sub (hu_dt s hs y hy).hasDerivAt).deriv
        have hlap_sub : Δ (fun z ↦ w_sup s z - u s z) y = Δ (w_sup s) y - Δ (u s) y :=
          (hsup_reg.2.2.2 s y).laplacian_sub (hu_c2 s hs y hy)
        have hgr_sub : gradient (fun z ↦ w_sup s z - u s z) y =
            gradient (w_sup s) y - gradient (u s) y := by
          have hfd := ((hsup_reg.2.2.2 s y).differentiableAt (by norm_num)).hasFDerivAt.fun_sub
            ((hu_c2 s hs y hy).differentiableAt (by norm_num)).hasFDerivAt
          change (InnerProductSpace.toDual ℝ _).symm
            (fderiv ℝ (fun z ↦ w_sup s z - u s z) y) = _
          rw [hfd.fderiv, map_sub]; rfl
        rw [hdt_sub, stationaryDriftOp_apply, hlap_sub, hgr_sub, inner_sub_right]
        have hup := hu_pde s hs y hy
        rw [stationaryDriftOp_apply] at hup
        have hws_pde : f (w_sup s y) ≤
            deriv (fun r ↦ w_sup r y) s + stationaryDriftOp k (w_sup s) y := by
          rw [deriv_add_stationaryDriftOp_barrierShift hn0 hφ_d hφ'_d
            (hξ_sup_d s).differentiableAt (hq_d s).differentiableAt y]
          rw [(hξ_sup_d s).deriv, (hq_d s).deriv, hw_sup_apply]
          let z := axialCoord y + ξ_sup s
          have hode_z := hode z
          have hqs_le : q s ≤ δ₀ := hq_le_δ₀ s hs.2
          have hqs_pos : 0 < q s := Real.exp_pos _
          have hw_nn' : 0 ≤ φ z + q s := hw_nn
          have hw_lt1' : φ z + q s < 1 := hw_lt1
          have hdr := hdrift_term s hs.2 y hy z (by
            dsimp only [z, ξ_sup]
            have hBq : B * Real.exp (α * s) ≤ B * δ₀ := mul_le_mul_of_nonneg_left hqs_le hB_pos.le
            linarith only [hBq])
          have hdr_ge : -((γ₀ / 4) * q s) ≤ axialCoord (k y) * deriv φ z := (abs_le.mp hdr).1
          have hf_diff_ge : (if φ z ∈ Icc δ₀ (1 - δ₀) then -L_f * q s else γ₀ * q s) ≤
              f (φ z) - f (φ z + q s) := by
            by_cases hmid : φ z ∈ Icc δ₀ (1 - δ₀)
            · simp only [hmid, ↓reduceIte]
              have h1 := hf_lip (φ z) (Ioo_subset_Icc_self (hφ_Ioo z)) (φ z + q s)
                ⟨hw_nn', hw_lt1'.le⟩
              rw [show φ z - (φ z + q s) = -q s by ring, abs_neg, abs_of_pos hqs_pos] at h1
              linarith only [(abs_le.mp h1).1]
            · simp only [hmid, ↓reduceIte]
              rw [mem_Icc, not_and_or, not_le, not_le] at hmid
              rcases hmid with hlt | hgt
              · have hm := hmargin0 (φ z) ⟨(hφ_Ioo z).1.le, by linarith only [hlt, hδ₀_pos]⟩
                  (φ z + q s) ⟨hw_nn', by linarith only [hlt, hqs_le]⟩
                  (by linarith only [hqs_pos])
                linarith only [hm]
              · have hm := hmargin1 (φ z) ⟨by linarith only [hgt, hδ₀_pos], (hφ_Ioo z).2.le⟩
                  (φ z + q s) ⟨by linarith only [hgt, hqs_pos, hδ₀_pos], hw_lt1'.le⟩
                  (by linarith only [hqs_pos])
                linarith only [hm]
          have hmain : 0 ≤ α * B * q s * deriv φ z + α * q s +
              axialCoord (k y) * deriv φ z + (f (φ z) - f (φ z + q s)) := by
            have hαq : 0 < α * q s := mul_pos hα_pos hqs_pos
            have hγq : 0 < γ₀ * q s := mul_pos hγ₀_pos hqs_pos
            by_cases hmid : φ z ∈ Icc δ₀ (1 - δ₀)
            · simp only [hmid, ↓reduceIte] at hf_diff_ge
              have hφ'm : m₀ ≤ deriv φ z := hmid_φ' z hmid
              have hαB : α * B * m₀ = L_f + γ₀ := by
                dsimp only [B]; field_simp [hα_pos.ne', hm₀_pos.ne']
              have h1 : (L_f + γ₀) * q s ≤ α * B * q s * deriv φ z := by
                calc (L_f + γ₀) * q s = (α * B * m₀) * q s := by rw [hαB]
                  _ = α * B * q s * m₀ := by ring
                  _ ≤ α * B * q s * deriv φ z := by gcongr
              linarith only [h1, hdr_ge, hf_diff_ge, hαq, hγq]
            · simp only [hmid, ↓reduceIte] at hf_diff_ge
              have h1 : 0 ≤ α * B * q s * deriv φ z :=
                mul_nonneg (by positivity) (hφ'_pos z).le
              linarith only [h1, hdr_ge, hf_diff_ge, hαq, hγq]
          have hring : deriv φ z * (c + α * B * q s) + α * q s - deriv (deriv φ) z +
              axialCoord (k y) * deriv φ z - f (φ z + q s) =
              -(deriv (deriv φ) z - c * deriv φ z + f (φ z)) +
              (α * B * q s * deriv φ z + α * q s +
                axialCoord (k y) * deriv φ z + (f (φ z) - f (φ z + q s))) := by ring
          change f (φ z + q s) ≤ deriv φ z * (c + α * B * q s) + α * q s -
            deriv (deriv φ) z + axialCoord (k y) * deriv φ z
          linarith only [hring, hmain, hode_z]
        rw [stationaryDriftOp_apply] at hws_pde
        have hfl := hf_lip (w_sup s y) ⟨hw_nn, hw_lt1.le⟩ (u s y)
          (hu_Icc s ⟨hs.1.le, hs.2⟩ y (subset_closure hy))
        rw [abs_of_neg hneg] at hfl
        have hfl' : L_f * (w_sup s y - u s y) ≤ f (w_sup s y) - f (u s y) := by
          have h1 := (abs_le.mp hfl).1
          rw [mul_neg, neg_neg] at h1; exact h1
        linarith only [hup, hws_pde, hfl'])
      (fun s hs y hy _ ν' hν' ↦ by
        have hfd := ((hsup_reg.2.2.1 s y).differentiableAt one_ne_zero).hasFDerivAt.fun_sub
          ((hu_c1 s hs y hy).differentiableAt one_ne_zero).hasFDerivAt
        have hgr : gradient (fun z ↦ w_sup s z - u s z) y =
            gradient (w_sup s) y - gradient (u s) y := by
          change (InnerProductSpace.toDual ℝ _).symm
            (fderiv ℝ (fun z ↦ w_sup s z - u s z) y) = _
          rw [hfd.fderiv, map_sub]; rfl
        rw [hgr, inner_sub_left, hu_bc s hs y hy ν' hν',
          inner_grad_cylLiftNormal_barrierShift hn0 hφ_d ξ_sup q s y ν', sub_self])
      t ht' x hx
    linarith only [hnn]
  exact fun t ht' x hx ↦
    ⟨by simpa only [hw_sub_apply, ξ_sub, q, add_sub_assoc] using hlower t ht' x hx,
      by simpa only [hw_sup_apply, ξ_sup, q, add_assoc] using hupper t ht' x hx⟩

end WaveEstimatesAndBarriers

end TauCeti.PDE

end
