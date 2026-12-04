module

public import PaperLib.NumberTheory.LSeries.ZetaShortInterval.LowerBound
public import PaperLib.NumberTheory.LSeries.ZetaShortInterval.UpperBoundHelpers

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Matching Short-Interval $L^1$ Upper Bounds and Main Asymptotics

This module completes the proof of Andersson's unconditional short-interval $L^1$ asymptotics for
$\zeta(1 + i t)$ and $\zeta(1 + i t)^{-1}$,
combining the lower bounds from `LowerBound` and `LowerBoundRecip` with the matching upper bounds
obtained via Bohr–Fejér phase alignment (`BohrOrthogonality`, `AlignedEulerProduct`), rough Euler
tail $H^1$ mean-square bounds (`RoughEulerTail`), Sobolev/Lipschitz interpolation (`SobolevHatL2`),
and vertical-shift $L^2$ bounds (`ZetaDiffL2`).

## Main declarations

- `RiemannZeta.exists_short_interval_integral_upper_bound`
- `RiemannZeta.exists_abs_sInf_integral_norm_one_add_mul_I_sub_le`
- `RiemannZeta.exists_abs_iInf_subtype_integral_norm_one_add_mul_I_sub_le`
- `RiemannZeta.exists_abs_toReal_iInf_setLIntegral_norm_one_add_mul_I_sub_le`
- `RiemannZeta.exists_abs_iInf_integral_inv_norm_one_add_mul_I_sub_le`
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory
open scoped ENNReal Interval Topology

namespace RiemannZeta

/-! ### 1. Pointwise Lipschitz and Sobolev Comparison Helpers -/

private lemma lipschitz_zeta_shift_diff_on_Icc {σ U U₁ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    (hU₁5 : 5 ≤ U₁) (hU : U = max U₁ (1 / σ ^ 4)) :
    let K_lip : ℝ := 200 * (100 * (1 + Real.log (3 * U₁))) ^ 2 + 1
    let h_sig : ℝ → ℂ := fun t ↦
      riemannZeta (1 + (t : ℂ) * I) - riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I)
    ∀ t₁ ∈ Set.Icc (U - 1) (2 * U + 1), ∀ t₂ ∈ Set.Icc (U - 1) (2 * U + 1),
      ‖h_sig t₁ - h_sig t₂‖ ≤ (K_lip / σ) * |t₁ - t₂| := by
  intro K_lip h_sig
  have hU5 : 5 ≤ U := by rw [hU]; exact hU₁5.trans (le_max_left _ _)
  have hderiv_bd : ∀ t ∈ Set.Icc (U - 1) (2 * U + 1),
      HasDerivAt h_sig
        (I * (deriv riemannZeta (1 + (t : ℂ) * I) -
          deriv riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I))) t ∧
      ‖I * (deriv riemannZeta (1 + (t : ℂ) * I) -
        deriv riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤ K_lip / σ := by
    intro t ht
    have ht4 : 4 ≤ t := by linarith [ht.1]
    have ht_le : t ≤ 3 * U := by linarith [ht.2]
    have hne1 : (1 : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    have hne2 : (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    have hd_lin1 : HasDerivAt (fun x : ℝ ↦ (1 : ℂ) + (x : ℂ) * I) I t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (1 : ℂ)
    have hd_lin2 : HasDerivAt (fun x : ℝ ↦ ((1 + σ : ℝ) : ℂ) + (x : ℂ) * I) I t := by
      simpa using
        ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add ((1 + σ : ℝ) : ℂ)
    have hd1 : HasDerivAt (fun x : ℝ ↦ riemannZeta (1 + (x : ℂ) * I))
        (deriv riemannZeta (1 + (t : ℂ) * I) * I) t :=
      ((differentiableAt_riemannZeta hne1).hasDerivAt).comp t hd_lin1
    have hd2 : HasDerivAt (fun x : ℝ ↦ riemannZeta (((1 + σ : ℝ) : ℂ) + (x : ℂ) * I))
        (deriv riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) * I) t :=
      ((differentiableAt_riemannZeta hne2).hasDerivAt).comp t hd_lin2
    refine ⟨(hd1.fun_sub hd2).congr_deriv (by ring), ?_⟩
    rw [norm_mul, norm_I, one_mul]
    have hb1 : ‖deriv riemannZeta (1 + (t : ℂ) * I)‖ ≤ 100 * (Real.log t) ^ 2 := by
      simpa using norm_deriv_riemannZeta_le_of_re_ge_one (τ := 0) le_rfl zero_le_one ht4
    have hb2 : ‖deriv riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
        100 * (Real.log t) ^ 2 :=
      norm_deriv_riemannZeta_le_of_re_ge_one hσ0.le (by linarith) ht4
    have hlog_le : Real.log t ≤ 100 * (1 + Real.log (3 * U₁)) * σ ^ (-(1 / 2 : ℝ)) := by
      have h3U_le : 3 * U ≤ (3 * U₁) * (1 / σ ^ 4) := by
        have h1 : 1 ≤ 1 / σ ^ 4 := by
          rw [le_div_iff₀ (by positivity), one_mul]
          have : σ ^ 4 ≤ (1 / 2) ^ 4 := pow_le_pow_left₀ hσ0.le hσ1 4
          linarith
        have hU1_ge1 : 1 ≤ U₁ := by linarith
        rw [hU]
        rcases max_cases U₁ (1 / σ ^ 4) with ⟨heq, _⟩ | ⟨heq, _⟩
        · rw [heq]; nlinarith
        · rw [heq]; nlinarith
      have hlt1 : Real.log t ≤ Real.log (3 * U₁) + Real.log (1 / σ ^ 4) := by
        calc Real.log t ≤ Real.log (3 * U) := Real.log_le_log (by linarith) ht_le
          _ ≤ Real.log ((3 * U₁) * (1 / σ ^ 4)) := Real.log_le_log (by positivity) h3U_le
          _ = Real.log (3 * U₁) + Real.log (1 / σ ^ 4) :=
              Real.log_mul (by positivity) (by positivity)
      have hlog_sig : Real.log (1 / σ ^ 4) ≤ 8 * σ ^ (-(1 / 2 : ℝ)) := by
        rw [one_div, Real.log_inv, Real.log_pow]
        have hinv_pos : 0 < σ⁻¹ := inv_pos.mpr hσ0
        have hlog_inv : Real.log (σ⁻¹) ≤ 2 * (σ⁻¹) ^ (1 / 2 : ℝ) := by
          have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hinv_pos (1 / 2 : ℝ))
          rw [Real.log_rpow hinv_pos] at this; linarith
        rw [Real.log_inv] at hlog_inv
        rw [Real.inv_rpow hσ0.le, ← Real.rpow_neg hσ0.le] at hlog_inv
        push_cast; linarith
      have hsig_ge1 : 1 ≤ σ ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hσ0.le, one_le_inv₀ (Real.rpow_pos_of_pos hσ0 _)]
        exact Real.rpow_le_one hσ0.le (by linarith) (by norm_num)
      have hlogU1_nn : 0 ≤ Real.log (3 * U₁) := Real.log_nonneg (by linarith)
      nlinarith
    have hsq : 200 * (Real.log t) ^ 2 ≤ K_lip / σ := by
      have hsq1 : (Real.log t) ^ 2 ≤ (100 * (1 + Real.log (3 * U₁))) ^ 2 * σ⁻¹ := by
        have h1 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le 2
        have h2 : (σ ^ (-(1 / 2 : ℝ))) ^ 2 = σ⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hσ0.le]
          norm_num
          exact Real.rpow_neg_one σ
        calc (Real.log t) ^ 2
            ≤ (100 * (1 + Real.log (3 * U₁)) * σ ^ (-(1 / 2 : ℝ))) ^ 2 := h1
          _ = (100 * (1 + Real.log (3 * U₁))) ^ 2 * (σ ^ (-(1 / 2 : ℝ))) ^ 2 := by ring
          _ = (100 * (1 + Real.log (3 * U₁))) ^ 2 * σ⁻¹ := by rw [h2]
      calc 200 * (Real.log t) ^ 2
          ≤ 200 * ((100 * (1 + Real.log (3 * U₁))) ^ 2 * σ⁻¹) :=
            mul_le_mul_of_nonneg_left hsq1 (by norm_num)
        _ = (200 * (100 * (1 + Real.log (3 * U₁))) ^ 2) / σ := by rw [div_eq_mul_inv]; ring
        _ ≤ K_lip / σ := div_le_div_of_nonneg_right (by dsimp only [K_lip]; linarith) hσ0.le
    exact (norm_sub_le _ _).trans (by linarith)
  intro t₁ ht₁ t₂ ht₂
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := h_sig) (s := Set.Icc (U - 1) (2 * U + 1)) (C := K_lip / σ)
    (fun t ht ↦ (hderiv_bd t ht).1.hasDerivWithinAt)
    (fun t ht ↦ (hderiv_bd t ht).2)
    (convex_Icc _ _) ht₂ ht₁
  simpa [Real.norm_eq_abs] using hmvt

private lemma pointwise_recip_upper {z₁ z₂ P : ℂ} {A B_X ε₁ η_P η_h δ ε : ℝ}
    (hB_pos : 0 < B_X) (hδ : 0 < δ) (hε : 0 < ε) (hε₁0 : 0 < ε₁) (hε₁_half : ε₁ ≤ 1 / 2)
    (hP_le : ‖P‖ ≤ B_X) (h1g : ‖z₂ * P - 1‖ ≤ ε₁) (hh : ‖z₁ - z₂‖ ≤ η_h)
    (hη_h1 : η_h ≤ 1 / (4 * B_X))
    (hη_h2 : η_h ≤ (1 / (4 * B_X)) ^ 2 * (ε / (16 * δ)))
    (hP_stab : |‖P‖ - A| ≤ η_P) :
    ‖z₁‖⁻¹ ≤ (1 - ε₁)⁻¹ * (A + η_P) + ε / (16 * δ) := by
  have h1e_pos : 0 < 1 - ε₁ := by linarith
  have h1g_ge : 1 - ε₁ ≤ ‖z₂ * P‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (1 - z₂ * P)
    rw [norm_one, sub_sub_cancel, norm_sub_rev] at h1; linarith
  have hz₂_ge : 1 / (2 * B_X) ≤ ‖z₂‖ := by
    have h1 : 1 / 2 ≤ ‖z₂‖ * ‖P‖ := by rw [← norm_mul]; linarith
    have h2 : 1 / 2 ≤ ‖z₂‖ * B_X := h1.trans (mul_le_mul_of_nonneg_left hP_le (norm_nonneg _))
    rw [div_le_iff₀ (by positivity)]; linarith
  have hz₁_ge : 1 / (4 * B_X) ≤ ‖z₁‖ := by
    have h1 := norm_sub_norm_le z₂ (z₂ - z₁)
    rw [sub_sub_cancel, norm_sub_rev] at h1
    have : 1 / (2 * B_X) - 1 / (4 * B_X) = 1 / (4 * B_X) := by field_simp [hB_pos.ne']; ring
    linarith
  have hz₁_pos : 0 < ‖z₁‖ := lt_of_lt_of_le (by positivity) hz₁_ge
  have hz₂_pos : 0 < ‖z₂‖ := lt_of_lt_of_le (by positivity) hz₂_ge
  have hz₂_inv : ‖z₂‖⁻¹ ≤ (1 - ε₁)⁻¹ * ‖P‖ := by
    have h1 : 1 - ε₁ ≤ ‖z₂‖ * ‖P‖ := by rwa [← norm_mul]
    rw [inv_eq_one_div, inv_eq_one_div, one_div_mul_eq_div, div_le_div_iff₀ hz₂_pos h1e_pos]
    linarith
  have hdiff_inv : ‖z₁‖⁻¹ - ‖z₂‖⁻¹ ≤ ε / (16 * δ) := by
    have hsub : ‖z₁‖⁻¹ - ‖z₂‖⁻¹ = (‖z₂‖ - ‖z₁‖) / (‖z₁‖ * ‖z₂‖) := by
      field_simp [hz₁_pos.ne', hz₂_pos.ne']
    rw [hsub]
    have hnum : ‖z₂‖ - ‖z₁‖ ≤ η_h := by
      have := norm_sub_norm_le z₂ z₁; rw [norm_sub_rev] at this; linarith
    have hden : (1 / (4 * B_X)) ^ 2 ≤ ‖z₁‖ * ‖z₂‖ := by
      have hge : 1 / (4 * B_X) ≤ ‖z₂‖ := by
        have : 1 / (4 * B_X) ≤ 1 / (2 * B_X) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        exact this.trans hz₂_ge
      calc (1 / (4 * B_X)) ^ 2 = (1 / (4 * B_X)) * (1 / (4 * B_X)) := sq _
        _ ≤ ‖z₁‖ * ‖z₂‖ := mul_le_mul hz₁_ge hge (by positivity) hz₁_pos.le
    by_cases hsign : ‖z₂‖ - ‖z₁‖ ≤ 0
    · exact (div_nonpos_of_nonpos_of_nonneg hsign (mul_nonneg hz₁_pos.le hz₂_pos.le)).trans
        (by positivity)
    · push Not at hsign
      calc (‖z₂‖ - ‖z₁‖) / (‖z₁‖ * ‖z₂‖)
          ≤ η_h / (1 / (4 * B_X)) ^ 2 :=
            div_le_div₀ (by linarith) hnum (by positivity) hden
        _ ≤ ((1 / (4 * B_X)) ^ 2 * (ε / (16 * δ))) / (1 / (4 * B_X)) ^ 2 :=
            div_le_div_of_nonneg_right hη_h2 (by positivity)
        _ = ε / (16 * δ) := mul_div_cancel_left₀ _ (by positivity)
  have hP_le_A : ‖P‖ ≤ A + η_P := by linarith [(abs_le.mp hP_stab).2]
  have hmul_le : (1 - ε₁)⁻¹ * ‖P‖ ≤ (1 - ε₁)⁻¹ * (A + η_P) :=
    mul_le_mul_of_nonneg_left hP_le_A (inv_nonneg.mpr h1e_pos.le)
  linarith

private lemma pointwise_direct_upper {z₁ z₂ P : ℂ} {A c_X ε₁ η_P η_h δ ε : ℝ}
    (hc_pos : 0 < c_X) (hε₁0 : 0 < ε₁) (hP_ge : c_X ≤ ‖P‖) (h1g : ‖z₂ * P - 1‖ ≤ ε₁)
    (hh : ‖z₁ - z₂‖ ≤ η_h) (hη_h : η_h ≤ ε / (16 * δ)) (hP_stab : |‖P‖⁻¹ - A| ≤ η_P) :
    ‖z₁‖ ≤ (1 + ε₁) * (A + η_P) + ε / (16 * δ) := by
  have hP_pos : 0 < ‖P‖ := lt_of_lt_of_le hc_pos hP_ge
  have hz₂P : ‖z₂ * P‖ ≤ 1 + ε₁ := by
    have h1 := norm_add_le (1 : ℂ) (z₂ * P - 1)
    rw [norm_one, add_sub_cancel] at h1; linarith
  have hz₂_le : ‖z₂‖ ≤ (1 + ε₁) * ‖P‖⁻¹ := by
    rw [norm_mul] at hz₂P
    have h1 := mul_le_mul_of_nonneg_right hz₂P (inv_nonneg.mpr hP_pos.le)
    rwa [mul_assoc, mul_inv_cancel₀ hP_pos.ne', mul_one] at h1
  have hz₁_le : ‖z₁‖ ≤ ‖z₂‖ + η_h := by
    have h1 : ‖z₁‖ ≤ ‖z₂‖ + ‖z₁ - z₂‖ := by
      calc ‖z₁‖ = ‖z₂ + (z₁ - z₂)‖ := by abel_nf
        _ ≤ ‖z₂‖ + ‖z₁ - z₂‖ := norm_add_le _ _
    linarith
  have hP_le_A : ‖P‖⁻¹ ≤ A + η_P := by linarith [(abs_le.mp hP_stab).2]
  have hmul : (1 + ε₁) * ‖P‖⁻¹ ≤ (1 + ε₁) * (A + η_P) :=
    mul_le_mul_of_nonneg_left hP_le_A (by linarith)
  linarith

/-! ### 2. Matching Short-Interval $L^1$ Upper Bounds -/

/-- Integrate pointwise upper bounds on $g$, $h_\sigma$, and Euler-product phase stability across
$[T_0 - a, T_0 + a]$ to obtain the desired short-interval integral bound on
$[T_0 - a, T_0 - a + \delta]$. -/
private lemma integrate_pointwise_upper (isPlus : Bool) {δ ε X B_target σ T₀ ε₁ : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hB_pos : 0 < B_target) (hσ0 : 0 < σ)
    (ha_le1 : δ / 2 ≤ 1) (hT₀_ge : 3 ≤ T₀)
    (hAlign_ip : (δ / 2) * (∫ v in (-1 : ℝ)..1, alignedEulerProd isPlus (δ / 2) X v) ≤ B_target)
    (hε₁_pos : 0 < ε₁) (hε₁_half : ε₁ ≤ 1 / 2) (hε₁_B : 2 * ε₁ * B_target ≤ ε / 8)
    (hg_sup : ∀ u ∈ Set.Icc (-(δ / 2)) (δ / 2),
      ‖riemannZeta (((1 + σ : ℝ) : ℂ) + ((T₀ + u : ℝ) : ℂ) * I) *
        eulerProdFin (Nat.primesLE ⌊X⌋₊) (((1 + σ : ℝ) : ℂ) + ((T₀ + u : ℝ) : ℂ) * I) - 1‖ ≤ ε₁)
    (hh_sup : ∀ u ∈ Set.Icc (-(δ / 2)) (δ / 2),
      ‖riemannZeta (1 + ((T₀ + u : ℝ) : ℂ) * I) -
        riemannZeta (((1 + σ : ℝ) : ℂ) + ((T₀ + u : ℝ) : ℂ) * I)‖ ≤
        min (1 / (4 * ∏ p ∈ Nat.primesLE ⌊X⌋₊, (1 + (p : ℝ)⁻¹)))
          (min (ε / (16 * δ))
            ((1 / (4 * ∏ p ∈ Nat.primesLE ⌊X⌋₊, (1 + (p : ℝ)⁻¹))) ^ 2 * (ε / (16 * δ)))))
    (hP_stab : ∀ u ∈ Set.Icc (-(δ / 2)) (δ / 2),
      |(if isPlus then
          ‖eulerProdFin (Nat.primesLE ⌊X⌋₊) (((1 + σ : ℝ) : ℂ) + ((T₀ + u : ℝ) : ℂ) * I)‖⁻¹
        else
          ‖eulerProdFin (Nat.primesLE ⌊X⌋₊) (((1 + σ : ℝ) : ℂ) + ((T₀ + u : ℝ) : ℂ) * I)‖) -
        alignedEulerProd isPlus (δ / 2) X (u / (δ / 2))| ≤ ε / (64 * δ)) :
    ∃ T : ℝ, 2 ≤ T ∧
      (if isPlus then ∫ t in T..(T + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖
       else ∫ t in T..(T + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖⁻¹) ≤
        B_target + 3 * ε / 4 := by
  set a : ℝ := δ / 2
  have ha : 0 < a := by positivity
  set S : Finset ℕ := Nat.primesLE ⌊X⌋₊
  have hS : ∀ p ∈ S, p.Prime := fun p hp ↦ (Nat.mem_primesLE.mp hp).2
  set c_X : ℝ := ∏ p ∈ S, (1 - (p : ℝ)⁻¹)
  have hcX_pos : 0 < c_X := prod_one_sub_inv_pos hS
  set B_X : ℝ := ∏ p ∈ S, (1 + (p : ℝ)⁻¹)
  have hBX_pos : 0 < B_X := Finset.prod_pos fun p _ ↦ by positivity
  set η_P : ℝ := ε / (64 * δ)
  set T : ℝ := T₀ - a
  have hT_ge2 : 2 ≤ T := by dsimp only [T]; linarith
  refine ⟨T, hT_ge2, ?_⟩
  have hT_add : T + δ = T₀ + a := by dsimp only [T, a]; ring
  have hT_no0 : (0 : ℝ) ∉ Set.Icc T (T + δ) := fun h ↦ by linarith [h.1]
  have hchange_align : (∫ u in (-a)..a, alignedEulerProd isPlus a X (u / a)) =
      a * ∫ v in (-1 : ℝ)..1, alignedEulerProd isPlus a X v := by
    have hsub := intervalIntegral.integral_comp_div
      (f := fun v ↦ alignedEulerProd isPlus a X v) ha.ne' (a := -a) (b := a)
    rw [neg_div, div_self ha.ne', smul_eq_mul] at hsub
    exact hsub
  have hint_align : IntervalIntegrable (fun u : ℝ ↦ alignedEulerProd isPlus a X (u / a))
      volume (-a) a :=
    ((continuous_alignedEulerProd isPlus a X).comp
      (continuous_id.div_const a)).intervalIntegrable _ _
  have h2a_eq : a - -a = δ := by dsimp only [a]; ring
  have hδ_ηP : δ * η_P = ε / 64 := by dsimp only [η_P]; field_simp [hδ.ne']
  have hδ_ε16 : δ * (ε / (16 * δ)) = ε / 16 := by field_simp [hδ.ne']
  cases isPlus
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hshift_int : (∫ t in T..(T + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖⁻¹) =
        ∫ u in (-a)..a, ‖riemannZeta (1 + ((T₀ + u : ℝ) : ℂ) * I)‖⁻¹ := by
      have h := intervalIntegral.integral_comp_add_left
        (fun t : ℝ ↦ ‖riemannZeta (1 + (t : ℂ) * I)‖⁻¹) T₀ (a := -a) (b := a)
      rw [show T₀ + -a = T by dsimp only [T]; ring, ← hT_add] at h
      exact h.symm
    rw [hshift_int]
    have hint_lhs : IntervalIntegrable (fun u : ℝ ↦ ‖riemannZeta (1 + ((T₀ + u : ℝ) : ℂ) * I)‖⁻¹)
        volume (-a) a := by
      have hi := (intervalIntegrable_inv_norm_one_add_mul_I T (T + δ)).comp_add_left T₀
      rwa [show T - T₀ = -a by dsimp only [T]; ring,
        show T + δ - T₀ = a by dsimp only [T, a]; ring] at hi
    have hint_rhs : IntervalIntegrable
        (fun u : ℝ ↦ (1 - ε₁)⁻¹ * (alignedEulerProd false a X (u / a) + η_P) + ε / (16 * δ))
        volume (-a) a :=
      ((hint_align.add intervalIntegrable_const).const_mul _).add intervalIntegrable_const
    have hmono := intervalIntegral.integral_mono_on (by linarith : -a ≤ a) hint_lhs hint_rhs
      fun u hu ↦ by
        have hPs := hP_stab u hu
        simp only [Bool.false_eq_true, ↓reduceIte] at hPs
        exact pointwise_recip_upper hBX_pos hδ hε hε₁_pos hε₁_half
          (norm_eulerProdFin_le hS (by simp [hσ0.le])) (hg_sup u hu) (hh_sup u hu)
          (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _)) hPs
    rw [intervalIntegral.integral_add ((hint_align.add intervalIntegrable_const).const_mul _)
        intervalIntegrable_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hint_align intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const,
      smul_eq_mul, smul_eq_mul, h2a_eq, hδ_ηP, hδ_ε16, hchange_align] at hmono
    have hinv_le : (1 - ε₁)⁻¹ ≤ 1 + 2 * ε₁ := by
      rw [inv_le_iff_one_le_mul₀' (by linarith)]; nlinarith
    have hinv_le2 : (1 - ε₁)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀' (by linarith)]; linarith
    calc ∫ u in (-a)..a, ‖riemannZeta (1 + ((T₀ + u : ℝ) : ℂ) * I)‖⁻¹
        ≤ (1 - ε₁)⁻¹ * (a * (∫ v in (-1 : ℝ)..1, alignedEulerProd false a X v) + ε / 64) +
            ε / 16 := hmono
      _ ≤ (1 - ε₁)⁻¹ * (B_target + ε / 64) + ε / 16 :=
          add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left hAlign_ip (ε / 64))
            (inv_nonneg.mpr (by linarith : 0 ≤ 1 - ε₁))) (ε / 16)
      _ = (1 - ε₁)⁻¹ * B_target + (1 - ε₁)⁻¹ * (ε / 64) + ε / 16 := by ring
      _ ≤ (1 + 2 * ε₁) * B_target + 2 * (ε / 64) + ε / 16 := by
          have h1 := mul_le_mul_of_nonneg_right hinv_le hB_pos.le
          have h2 := mul_le_mul_of_nonneg_right hinv_le2 (by positivity : 0 ≤ ε / 64)
          linarith
      _ = B_target + 2 * ε₁ * B_target + ε / 32 + ε / 16 := by ring
      _ ≤ B_target + 3 * ε / 4 := by linarith
  · simp only [↓reduceIte]
    have hshift_int : (∫ t in T..(T + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖) =
        ∫ u in (-a)..a, ‖riemannZeta (1 + ((T₀ + u : ℝ) : ℂ) * I)‖ := by
      have h := intervalIntegral.integral_comp_add_left
        (fun t : ℝ ↦ ‖riemannZeta (1 + (t : ℂ) * I)‖) T₀ (a := -a) (b := a)
      rw [show T₀ + -a = T by dsimp only [T]; ring, ← hT_add] at h
      exact h.symm
    rw [hshift_int]
    have hint_lhs : IntervalIntegrable (fun u : ℝ ↦ ‖riemannZeta (1 + ((T₀ + u : ℝ) : ℂ) * I)‖)
        volume (-a) a := by
      have hi := (intervalIntegrable_norm_one_add_mul_I hδ hT_no0).comp_add_left T₀
      rwa [show T - T₀ = -a by dsimp only [T]; ring,
        show T + δ - T₀ = a by dsimp only [T, a]; ring] at hi
    have hint_rhs : IntervalIntegrable
        (fun u : ℝ ↦ (1 + ε₁) * (alignedEulerProd true a X (u / a) + η_P) + ε / (16 * δ))
        volume (-a) a :=
      ((hint_align.add intervalIntegrable_const).const_mul _).add intervalIntegrable_const
    have hmono := intervalIntegral.integral_mono_on (by linarith : -a ≤ a) hint_lhs hint_rhs
      fun u hu ↦ by
        have hPs := hP_stab u hu
        simp only [↓reduceIte] at hPs
        exact pointwise_direct_upper hcX_pos hε₁_pos
          (norm_eulerProdFin_ge hS (by simp [hσ0.le])) (hg_sup u hu) (hh_sup u hu)
          ((min_le_right _ _).trans (min_le_left _ _)) hPs
    rw [intervalIntegral.integral_add ((hint_align.add intervalIntegrable_const).const_mul _)
        intervalIntegrable_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hint_align intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const,
      smul_eq_mul, smul_eq_mul, h2a_eq, hδ_ηP, hδ_ε16, hchange_align] at hmono
    calc ∫ u in (-a)..a, ‖riemannZeta (1 + ((T₀ + u : ℝ) : ℂ) * I)‖
        ≤ (1 + ε₁) * (a * (∫ v in (-1 : ℝ)..1, alignedEulerProd true a X v) + ε / 64) +
            ε / 16 := hmono
      _ ≤ (1 + ε₁) * (B_target + ε / 64) + ε / 16 :=
          add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left hAlign_ip (ε / 64))
            (by linarith : 0 ≤ 1 + ε₁)) (ε / 16)
      _ = B_target + ε₁ * B_target + (1 + ε₁) * (ε / 64) + ε / 16 := by ring
      _ ≤ B_target + 3 * ε / 4 := by nlinarith

/-- Deduce pointwise sup bounds on $[-a, a]$ for $g$, $h_\sigma$, and Euler-product stability from
the four pigeonhole bounds at $T_0 \in [U, 2 U]$. -/
private lemma sup_bounds_of_pigeonhole (isPlus : Bool)
    {a X σ U U₁ T₀ ε₁ η_P η_h_sup C_h_fac : ℝ}
    (ha : 0 < a) (ha_half : a ≤ 1 / 2) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    (hU₁_ge5 : 5 ≤ U₁) (hU_eq : U = max U₁ (1 / σ ^ 4))
    (hT₀ : T₀ ∈ Set.Icc U (2 * U))
    (hε₁_pos : 0 < ε₁) (hηP_pos : 0 < η_P) (hηhsup_pos : 0 < η_h_sup) (hChf_pos : 0 < C_h_fac)
    (hσ_log : σ ≤ η_P / (2 * ((2 : ℝ) ^ (Nat.primesLE ⌊X⌋₊).card * 4) *
      ((∑ p ∈ Nat.primesLE ⌊X⌋₊, Real.log p) + 1)))
    (hσ_h1 : σ ≤ η_h_sup * Real.sqrt a / (2 * Real.sqrt C_h_fac))
    (hσ_h2 : σ ≤ (η_h_sup / 2) ^ 3 /
      ((200 * (100 * (1 + Real.log (3 * U₁))) ^ 2 + 1) * C_h_fac))
    (hg_deriv : ∀ t ∈ Set.Icc (U - 1) (2 * U + 1),
      HasDerivAt
        (fun x : ℝ ↦ riemannZeta (((1 + σ : ℝ) : ℂ) + (x : ℂ) * I) *
          eulerProdFin (Nat.primesLE ⌊X⌋₊) (((1 + σ : ℝ) : ℂ) + (x : ℂ) * I) - 1)
        (I * (deriv riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) *
            eulerProdFin (Nat.primesLE ⌊X⌋₊) (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) +
          riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) *
            deriv (eulerProdFin (Nat.primesLE ⌊X⌋₊)) (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I))) t)
    (hf₁_le : (∑ p ∈ Nat.primesLE ⌊X⌋₊,
      ‖Complex.exp (-(((T₀ * Real.log p : ℝ) : ℂ) * I)) - (alignedPhase isPlus a p : ℂ)‖ ^ 2) ≤
        (η_P / (2 * ((2 : ℝ) ^ (Nat.primesLE ⌊X⌋₊).card * 4))) ^ 2 /
          (((Nat.primesLE ⌊X⌋₊).card : ℝ) + 1))
    (hf₂_le : (∫ u in (-a)..a,
      ‖riemannZeta (((1 + σ : ℝ) : ℂ) + ((T₀ + u : ℝ) : ℂ) * I) *
        eulerProdFin (Nat.primesLE ⌊X⌋₊) (((1 + σ : ℝ) : ℂ) + ((T₀ + u : ℝ) : ℂ) * I) - 1‖ ^ 2) ≤
        (ε₁ / 4) ^ 2 * (2 * a) / 4)
    (hf₃_le : (∫ u in (-a)..a,
      ‖I * (deriv riemannZeta (((1 + σ : ℝ) : ℂ) + ((T₀ + u : ℝ) : ℂ) * I) *
          eulerProdFin (Nat.primesLE ⌊X⌋₊) (((1 + σ : ℝ) : ℂ) + ((T₀ + u : ℝ) : ℂ) * I) +
        riemannZeta (((1 + σ : ℝ) : ℂ) + ((T₀ + u : ℝ) : ℂ) * I) *
          deriv (eulerProdFin (Nat.primesLE ⌊X⌋₊))
            (((1 + σ : ℝ) : ℂ) + ((T₀ + u : ℝ) : ℂ) * I))‖ ^ 2) ≤
        (ε₁ / 4) ^ 2 / (8 * a))
    (hf₄_le : (∫ u in (-a)..a,
      ‖riemannZeta (1 + ((T₀ + u : ℝ) : ℂ) * I) -
        riemannZeta (((1 + σ : ℝ) : ℂ) + ((T₀ + u : ℝ) : ℂ) * I)‖ ^ 2) ≤ C_h_fac * σ ^ 2) :
    (∀ u ∈ Set.Icc (-a) a,
      ‖riemannZeta (((1 + σ : ℝ) : ℂ) + ((T₀ + u : ℝ) : ℂ) * I) *
        eulerProdFin (Nat.primesLE ⌊X⌋₊) (((1 + σ : ℝ) : ℂ) + ((T₀ + u : ℝ) : ℂ) * I) - 1‖ ≤ ε₁) ∧
    (∀ u ∈ Set.Icc (-a) a,
      ‖riemannZeta (1 + ((T₀ + u : ℝ) : ℂ) * I) -
        riemannZeta (((1 + σ : ℝ) : ℂ) + ((T₀ + u : ℝ) : ℂ) * I)‖ ≤ η_h_sup) ∧
    (∀ u ∈ Set.Icc (-a) a,
      |(if isPlus then
          ‖eulerProdFin (Nat.primesLE ⌊X⌋₊) (((1 + σ : ℝ) : ℂ) + ((T₀ + u : ℝ) : ℂ) * I)‖⁻¹
        else
          ‖eulerProdFin (Nat.primesLE ⌊X⌋₊) (((1 + σ : ℝ) : ℂ) + ((T₀ + u : ℝ) : ℂ) * I)‖) -
        alignedEulerProd isPlus a X (u / a)| ≤ η_P) := by
  set S : Finset ℕ := Nat.primesLE ⌊X⌋₊
  have hS : ∀ p ∈ S, p.Prime := fun p hp ↦ (Nat.mem_primesLE.mp hp).2
  have hU5 : 5 ≤ U := by rw [hU_eq]; exact hU₁_ge5.trans (le_max_left _ _)
  let g : ℝ → ℂ := fun t ↦
    riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) *
      eulerProdFin S (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) - 1
  let g' : ℝ → ℂ := fun t ↦
    I * (deriv riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) *
        eulerProdFin S (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) +
      riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) *
        deriv (eulerProdFin S) (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I))
  let h_sig : ℝ → ℂ := fun t ↦
    riemannZeta (1 + (t : ℂ) * I) - riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I)
  have hg_cont : ContinuousOn g (Set.Icc (U - 1) (2 * U + 1)) := fun t ht ↦
    (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg'_cont : ContinuousOn g' (Set.Icc (U - 1) (2 * U + 1)) :=
    continuousOn_zeta_eulerProd_deriv_Icc hS hU5
  have hh_cont : ContinuousOn h_sig (Set.Icc (U - 1) (2 * U + 1)) :=
    continuousOn_zeta_shift_diff_Icc hU5
  have hmap_shift : Set.MapsTo (fun v : ℝ ↦ T₀ + v) (Set.Icc (-a) a)
      (Set.Icc (U - 1) (2 * U + 1)) :=
    fun v hv ↦ ⟨by linarith [hT₀.1, hv.1], by linarith [hT₀.2, hv.2]⟩
  have hcont_shift : ContinuousOn (fun v : ℝ ↦ T₀ + v) (Set.Icc (-a) a) :=
    (continuous_const.add continuous_id).continuousOn
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: g sup bound via Sobolev
    intro u hu
    have hshift_deriv : ∀ v ∈ Set.Icc (-a) a,
        HasDerivAt (fun x ↦ g (T₀ + x)) (g' (T₀ + v)) v := by
      intro v hv
      have hd1 : HasDerivAt g (g' (T₀ + v)) (T₀ + v) := hg_deriv (T₀ + v) (hmap_shift hv)
      have hd2 : HasDerivAt (fun x : ℝ ↦ T₀ + x) 1 v := by
        simpa using (hasDerivAt_id v).const_add T₀
      have hd_comp : HasDerivAt (g ∘ fun x : ℝ ↦ T₀ + x) ((1 : ℝ) • g' (T₀ + v)) v :=
        hd1.scomp v hd2
      simpa [Function.comp_def, one_smul] using hd_comp
    have hsob := norm_le_sobolev_Icc ha hshift_deriv
      (hg_cont.comp hcont_shift hmap_shift) (hg'_cont.comp hcont_shift hmap_shift) hu
    have h2a_pos : 0 < 2 * a := by positivity
    have ht1 : (2 * a) ^ (-(1 / 2 : ℝ)) * Real.sqrt (∫ v in (-a)..a, ‖g (T₀ + v)‖ ^ 2) ≤
        ε₁ / 2 := by
      have hval : Real.sqrt ((ε₁ / 4) ^ 2 * (2 * a) / 4) = (ε₁ / 8) * Real.sqrt (2 * a) := by
        rw [show (ε₁ / 4) ^ 2 * (2 * a) / 4 = (ε₁ / 8) ^ 2 * (2 * a) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have hcan : (2 * a) ^ (-(1 / 2 : ℝ)) * Real.sqrt (2 * a) = 1 := by
        rw [Real.rpow_neg h2a_pos.le, Real.sqrt_eq_rpow,
          inv_mul_cancel₀ (Real.rpow_pos_of_pos h2a_pos _).ne']
      calc (2 * a) ^ (-(1 / 2 : ℝ)) * Real.sqrt (∫ v in (-a)..a, ‖g (T₀ + v)‖ ^ 2)
          ≤ (2 * a) ^ (-(1 / 2 : ℝ)) * ((ε₁ / 8) * Real.sqrt (2 * a)) := by
            rw [← hval]
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hf₂_le)
              (Real.rpow_nonneg h2a_pos.le _)
        _ = (ε₁ / 8) * ((2 * a) ^ (-(1 / 2 : ℝ)) * Real.sqrt (2 * a)) := by ring
        _ = ε₁ / 8 := by rw [hcan, mul_one]
        _ ≤ ε₁ / 2 := by linarith
    have ht2 : Real.sqrt (2 * a) * Real.sqrt (∫ v in (-a)..a, ‖g' (T₀ + v)‖ ^ 2) ≤ ε₁ / 2 := by
      have hval : Real.sqrt ((ε₁ / 4) ^ 2 / (8 * a)) = (ε₁ / 8) / Real.sqrt (2 * a) := by
        rw [show (ε₁ / 4) ^ 2 / (8 * a) = (ε₁ / 8) ^ 2 / (2 * a) by ring,
          Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
      calc Real.sqrt (2 * a) * Real.sqrt (∫ v in (-a)..a, ‖g' (T₀ + v)‖ ^ 2)
          ≤ Real.sqrt (2 * a) * ((ε₁ / 8) / Real.sqrt (2 * a)) := by
            rw [← hval]
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hf₃_le) (Real.sqrt_nonneg _)
        _ = ε₁ / 8 := mul_div_cancel₀ _ (Real.sqrt_pos.mpr h2a_pos).ne'
        _ ≤ ε₁ / 2 := by linarith
    exact hsob.trans (by linarith)
  · -- Part 2: h_sig sup bound via Lipschitz interpolation
    intro u hu
    set K_lip : ℝ := 200 * (100 * (1 + Real.log (3 * U₁))) ^ 2 + 1
    have hKlip_pos : 0 < K_lip := by positivity
    set L : ℝ := K_lip / σ
    have hL_pos : 0 < L := div_pos hKlip_pos hσ0
    have hlip_all := lipschitz_zeta_shift_diff_on_Icc hσ0 hσ1 hU₁_ge5 hU_eq
    have hlip_shift : ∀ v₁ ∈ Set.Icc (-a) a, ∀ v₂ ∈ Set.Icc (-a) a,
        ‖h_sig (T₀ + v₁) - h_sig (T₀ + v₂)‖ ≤ L * |v₁ - v₂| := fun v₁ hv₁ v₂ hv₂ ↦ by
      have h : ‖h_sig (T₀ + v₁) - h_sig (T₀ + v₂)‖ ≤ L * |(T₀ + v₁) - (T₀ + v₂)| :=
        hlip_all (T₀ + v₁) (hmap_shift hv₁) (T₀ + v₂) (hmap_shift hv₂)
      rwa [add_sub_add_left_eq_sub] at h
    have hinterp := norm_le_of_lipschitz_integral_sq ha hL_pos
      (hh_cont.comp hcont_shift hmap_shift) hlip_shift hu
    set I₄ : ℝ := ∫ v in (-a)..a, ‖h_sig (T₀ + v)‖ ^ 2
    have hb1 : 2 * I₄ ^ (1 / 2 : ℝ) / Real.sqrt a ≤ η_h_sup := by
      have h1 : I₄ ^ (1 / 2 : ℝ) ≤ Real.sqrt C_h_fac * σ := by
        rw [← Real.sqrt_eq_rpow]
        calc Real.sqrt I₄ ≤ Real.sqrt (C_h_fac * σ ^ 2) := Real.sqrt_le_sqrt hf₄_le
          _ = Real.sqrt C_h_fac * σ := by rw [Real.sqrt_mul hChf_pos.le, Real.sqrt_sq hσ0.le]
      have h2 : 2 * (Real.sqrt C_h_fac * σ) / Real.sqrt a ≤ η_h_sup := by
        have h3 := mul_le_mul_of_nonneg_left hσ_h1
          (div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg C_h_fac)) (Real.sqrt_nonneg a))
        have h4 : 2 * Real.sqrt C_h_fac / Real.sqrt a *
            (η_h_sup * Real.sqrt a / (2 * Real.sqrt C_h_fac)) = η_h_sup := by
          field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hChf_pos).ne']
        linarith [show 2 * (Real.sqrt C_h_fac * σ) / Real.sqrt a =
            2 * Real.sqrt C_h_fac / Real.sqrt a * σ by ring]
      calc 2 * I₄ ^ (1 / 2 : ℝ) / Real.sqrt a
          ≤ 2 * (Real.sqrt C_h_fac * σ) / Real.sqrt a :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two)
              (Real.sqrt_nonneg _)
        _ ≤ η_h_sup := h2
    have hb2 : 2 * L ^ (1 / 3 : ℝ) * I₄ ^ (1 / 3 : ℝ) ≤ η_h_sup := by
      have hprod : L * I₄ ≤ (η_h_sup / 2) ^ 3 := by
        calc L * I₄ ≤ (K_lip / σ) * (C_h_fac * σ ^ 2) :=
              mul_le_mul_of_nonneg_left hf₄_le hL_pos.le
          _ = K_lip * C_h_fac * σ := by field_simp [hσ0.ne']
          _ ≤ K_lip * C_h_fac * ((η_h_sup / 2) ^ 3 / (K_lip * C_h_fac)) :=
              mul_le_mul_of_nonneg_left hσ_h2 (mul_nonneg hKlip_pos.le hChf_pos.le)
          _ = (η_h_sup / 2) ^ 3 := mul_div_cancel₀ _ (mul_pos hKlip_pos hChf_pos).ne'
      have hnn : 0 ≤ I₄ :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
      have hr : L ^ (1 / 3 : ℝ) * I₄ ^ (1 / 3 : ℝ) ≤ η_h_sup / 2 := by
        rw [← Real.mul_rpow hL_pos.le hnn]
        calc (L * I₄) ^ (1 / 3 : ℝ)
            ≤ ((η_h_sup / 2) ^ 3) ^ (1 / 3 : ℝ) :=
              Real.rpow_le_rpow (mul_nonneg hL_pos.le hnn) hprod (by norm_num)
          _ = η_h_sup / 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (half_pos hηhsup_pos).le]; norm_num
      linarith
    exact hinterp.trans (max_le hb1 hb2)
  · -- Part 3: Euler product stability
    intro u _
    set L_S : ℝ := (2 : ℝ) ^ S.card * 4
    have hLS_pos : 0 < L_S := by positivity
    set S_card_pos : ℝ := (S.card : ℝ) + 1
    have hSc_pos : 0 < S_card_pos := by positivity
    set log_sum_S : ℝ := (∑ p ∈ S, Real.log p) + 1
    have hlogS_pos : 0 < log_sum_S :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun p hp ↦
        Real.log_nonneg (by exact_mod_cast (hS p hp).one_lt.le)) one_pos
    let α : ℕ → ℝ := alignedPhase isPlus a
    have h1 := abs_eulerProdFin_pow_sub_alignedEulerProd_le isPlus (X := X) (T₀ := T₀) (u := u)
      ha hσ0.le
    dsimp only at h1
    have hcs : (∑ p ∈ S, ‖Complex.exp (-(((T₀ * Real.log p : ℝ) : ℂ) * I)) - (α p : ℂ)‖) ≤
        η_P / (2 * L_S) := by
      have hcs_sq := sq_sum_le_card_mul_sum_sq (s := S)
        (f := fun p ↦ ‖Complex.exp (-(((T₀ * Real.log p : ℝ) : ℂ) * I)) - (α p : ℂ)‖)
      have hle_sq : (∑ p ∈ S,
          ‖Complex.exp (-(((T₀ * Real.log p : ℝ) : ℂ) * I)) - (α p : ℂ)‖) ^ 2 ≤
          (η_P / (2 * L_S)) ^ 2 := by
        calc (∑ p ∈ S,
              ‖Complex.exp (-(((T₀ * Real.log p : ℝ) : ℂ) * I)) - (α p : ℂ)‖) ^ 2
            ≤ (S.card : ℝ) * ∑ p ∈ S,
                ‖Complex.exp (-(((T₀ * Real.log p : ℝ) : ℂ) * I)) - (α p : ℂ)‖ ^ 2 := hcs_sq
          _ ≤ S_card_pos * ((η_P / (2 * L_S)) ^ 2 / S_card_pos) :=
              mul_le_mul (by dsimp only [S_card_pos]; linarith) hf₁_le
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hSc_pos.le
          _ = (η_P / (2 * L_S)) ^ 2 := mul_div_cancel₀ _ hSc_pos.ne'
      exact le_of_sq_le_sq hle_sq (div_nonneg hηP_pos.le (by positivity))
    have hsig_s : σ * ∑ p ∈ S, Real.log p ≤ η_P / (2 * L_S) := by
      have hsum_le : ∑ p ∈ S, Real.log p ≤ log_sum_S := by dsimp only [log_sum_S]; linarith
      calc σ * ∑ p ∈ S, Real.log p
          ≤ (η_P / (2 * L_S * log_sum_S)) * log_sum_S :=
            mul_le_mul hσ_log hsum_le (Finset.sum_nonneg fun p hp ↦
              Real.log_nonneg (by exact_mod_cast (hS p hp).one_lt.le))
              (div_nonneg hηP_pos.le (by positivity))
        _ = η_P / (2 * L_S) := by field_simp [hLS_pos.ne', hlogS_pos.ne']
    have hsplit : (∑ p ∈ S,
          (‖Complex.exp (-(((T₀ * Real.log p : ℝ) : ℂ) * I)) - (α p : ℂ)‖ + σ * Real.log p)) =
        (∑ p ∈ S, ‖Complex.exp (-(((T₀ * Real.log p : ℝ) : ℂ) * I)) - (α p : ℂ)‖) +
        σ * ∑ p ∈ S, Real.log p := by rw [Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsplit] at h1
    have h2 : (2 : ℝ) ^ S.card * (4 * ((∑ p ∈ S,
          ‖Complex.exp (-(((T₀ * Real.log p : ℝ) : ℂ) * I)) - (α p : ℂ)‖) +
        σ * ∑ p ∈ S, Real.log p)) =
        L_S * ((∑ p ∈ S, ‖Complex.exp (-(((T₀ * Real.log p : ℝ) : ℂ) * I)) - (α p : ℂ)‖) +
          σ * ∑ p ∈ S, Real.log p) := by dsimp only [L_S]; ring
    have h3 : L_S * (η_P / (2 * L_S) + η_P / (2 * L_S)) = η_P := by field_simp [hLS_pos.ne']; ring
    have h4 := mul_le_mul_of_nonneg_left (add_le_add hcs hsig_s) hLS_pos.le
    linarith

private lemma tendsto_finset_sum_atTop {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Given a finite prime set $S = \{p \le X\}$, phase alignment target $\alpha$, and target
integral bound `B_target` for $a \int_{-1}^1 F_X^{\pm}(v)\,dv$, there exists $T \ge 2$ where the
short-interval integral of $\|\zeta(1 + i t)\|^{\pm 1}$ is at most
`B_target` $+ 3\varepsilon / 4$. -/
private lemma exists_good_T_of_aligned_bound (isPlus : Bool) {δ ε X B_target : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hB_pos : 0 < B_target)
    (hAlign_ip : (δ / 2) * (∫ v in (-1 : ℝ)..1, alignedEulerProd isPlus (δ / 2) X v) ≤ B_target)
    {ε₁ : ℝ} (hε₁_pos : 0 < ε₁) (hε₁_half : ε₁ ≤ 1 / 2)
    (hε₁_B : 2 * ε₁ * B_target ≤ ε / 8)
    {η_g η_g' : ℝ} (hηg_def : η_g = (ε₁ / 4) ^ 2 * δ / 4)
    (hηg'_def : η_g' = (ε₁ / 4) ^ 2 / (4 * δ))
    (hrough_tail_g : ∀ Y : ℕ,
      δ * (∑ m ∈ roughFinset (Nat.primesLE ⌊X⌋₊) Y, (1 / (m : ℝ)) ^ 2) ≤ η_g / 100)
    (hrough_tail_g' : ∀ Y : ℕ,
      δ * (∑ m ∈ roughFinset (Nat.primesLE ⌊X⌋₊) Y, (Real.log m / (m : ℝ)) ^ 2) ≤ η_g' / 100) :
    ∃ T : ℝ, 2 ≤ T ∧
      (if isPlus then ∫ t in T..(T + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖
       else ∫ t in T..(T + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖⁻¹) ≤
        B_target + 3 * ε / 4 := by
  let a : ℝ := δ / 2
  have ha : 0 < a := by positivity
  have ha_half : a ≤ 1 / 2 := by change δ / 2 ≤ 1 / 2; linarith
  have h2a : 2 * a = δ := by change 2 * (δ / 2) = δ; ring
  have hηg_pos : 0 < η_g := by rw [hηg_def]; positivity
  have hηg'_pos : 0 < η_g' := by rw [hηg'_def]; positivity
  let S : Finset ℕ := Nat.primesLE ⌊X⌋₊
  have hS : ∀ p ∈ S, p.Prime := fun p hp ↦ (Nat.mem_primesLE.mp hp).2
  let α : ℕ → ℝ := alignedPhase isPlus a
  have hα : ∀ p, |α p| = 1 := fun p ↦ abs_alignedPhase isPlus a p
  let B_X : ℝ := ∏ p ∈ S, (1 + (p : ℝ)⁻¹)
  have hBX_pos : 0 < B_X := Finset.prod_pos fun p _ ↦ by positivity
  let η_P : ℝ := ε / (64 * δ)
  have hηP_pos : 0 < η_P := by positivity
  let L_S : ℝ := (2 : ℝ) ^ S.card * 4
  have hLS_pos : 0 < L_S := by positivity
  let S_card_pos : ℝ := (S.card : ℝ) + 1
  have hSc_pos : 0 < S_card_pos := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
  let η_ph : ℝ := (η_P / (2 * L_S)) ^ 2 / S_card_pos
  have hηph_pos : 0 < η_ph := div_pos (pow_pos (div_pos hηP_pos (by positivity)) 2) hSc_pos
  obtain ⟨M, hM_lt⟩ : ∃ M : ℕ, 2 * (S.card : ℝ) / ((M : ℝ) + 1) < η_ph / 10 := by
    let M₀ : ℕ := ⌈40 * ((S.card : ℝ) + 1) / η_ph⌉₊
    refine ⟨M₀, ?_⟩
    have h1 : 40 * ((S.card : ℝ) + 1) / η_ph ≤ (M₀ : ℝ) := Nat.le_ceil _
    have h2 : 40 * ((S.card : ℝ) + 1) ≤ (M₀ : ℝ) * η_ph := (div_le_iff₀ hηph_pos).mp h1
    have hM1_pos : (0 : ℝ) < (M₀ : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
    rw [div_lt_iff₀ hM1_pos]
    nlinarith
  let W_max : ℝ := ((M : ℝ) + 1) ^ S.card
  have hWmax_pos : 0 < W_max :=
    pow_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos) _
  obtain ⟨Y, hY2, hY_g, hY_g'⟩ : ∃ Y : ℕ, 2 ≤ Y ∧
      4 * W_max * (2 * a) * (16 / (Y : ℝ)) ≤ η_g / 100 ∧
      4 * W_max * (2 * a) * (512 / Real.sqrt Y) ≤ η_g' / 100 := by
    let Y₀ : ℕ := max 2 (max ⌈12800 * W_max * a / η_g⌉₊ ⌈(409600 * W_max * a / η_g') ^ 2⌉₊)
    have hY₀2 : 2 ≤ Y₀ := le_max_left _ _
    have hY₀_pos : (0 : ℝ) < Y₀ := Nat.cast_pos.mpr (by omega)
    refine ⟨Y₀, hY₀2, ?_, ?_⟩
    · have h1 : 12800 * W_max * a / η_g ≤ (Y₀ : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _))
      have h2 : 12800 * W_max * a ≤ (Y₀ : ℝ) * η_g := (div_le_iff₀ hηg_pos).mp h1
      rw [show 4 * W_max * (2 * a) * (16 / (Y₀ : ℝ)) = 128 * W_max * a / (Y₀ : ℝ) by ring,
        div_le_iff₀ hY₀_pos]
      linarith
    · have h1 : (409600 * W_max * a / η_g') ^ 2 ≤ (Y₀ : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))
      have hsqrt : 409600 * W_max * a / η_g' ≤ Real.sqrt Y₀ := by
        have := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq (by positivity)] at this
      have h2 : 409600 * W_max * a ≤ Real.sqrt Y₀ * η_g' := (div_le_iff₀ hηg'_pos).mp hsqrt
      rw [show 4 * W_max * (2 * a) * (512 / Real.sqrt Y₀) =
          4096 * W_max * a / Real.sqrt Y₀ by ring,
        div_le_iff₀ (Real.sqrt_pos.mpr hY₀_pos)]
      linarith
  obtain ⟨C₁, hC₁_pos, hTail⟩ := exists_roughEulerTail_L2_bound hS hY2
  have hlim_W := tendsto_avg_bohrWeight hS M α
  have hlim_ph : Tendsto (fun U : ℝ ↦ U⁻¹ * ∫ T₀ in U..(2 * U), bohrWeight S M α T₀ *
        ∑ p ∈ S, ‖Complex.exp (-(((T₀ * Real.log p : ℝ) : ℂ) * I)) - (α p : ℂ)‖ ^ 2)
      atTop (𝓝 (2 * (S.card : ℝ) / ((M : ℝ) + 1))) := by
    have hsum := tendsto_finset_sum_atTop S fun p hp ↦
      tendsto_avg_bohrWeight_mul_prime_err hS M (fun q _ ↦ hα q) hp
    have hval : (∑ _p ∈ S, (2 : ℝ) / ((M : ℝ) + 1)) = 2 * (S.card : ℝ) / ((M : ℝ) + 1) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hval] at hsum
    refine hsum.congr fun U ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    have hsum_int : ∀ (t : Finset ℕ),
        ∑ p ∈ t, ∫ T₀ in U..(2 * U), bohrWeight S M α T₀ *
          ‖Complex.exp (-(((T₀ * Real.log p : ℝ) : ℂ) * I)) - (α p : ℂ)‖ ^ 2 =
        ∫ T₀ in U..(2 * U), ∑ p ∈ t, bohrWeight S M α T₀ *
          ‖Complex.exp (-(((T₀ * Real.log p : ℝ) : ℂ) * I)) - (α p : ℂ)‖ ^ 2 := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        simp_rw [Finset.sum_insert hj]
        rw [ih]
        have hcont1 : Continuous fun x : ℝ ↦ bohrWeight S M α x *
            ‖Complex.exp (-(((x * Real.log j : ℝ) : ℂ) * I)) - (α j : ℂ)‖ ^ 2 :=
          (continuous_bohrWeight S M α).mul (by fun_prop)
        have hcont2 : Continuous fun x : ℝ ↦ ∑ p ∈ s, bohrWeight S M α x *
            ‖Complex.exp (-(((x * Real.log p : ℝ) : ℂ) * I)) - (α p : ℂ)‖ ^ 2 := by
          clear ih hj
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert k t hk iht =>
            simp_rw [Finset.sum_insert hk]
            exact ((continuous_bohrWeight S M α).mul (by fun_prop)).add iht
        exact (intervalIntegral.integral_add (hcont1.intervalIntegrable _ _)
          (hcont2.intervalIntegrable _ _)).symm
    rw [hsum_int S]
    refine intervalIntegral.integral_congr fun T₀ _ ↦ by rw [Finset.mul_sum]
  have hlim_G := tendsto_avg_bohrWeight_mul_integral_roughPrefix_sq hS M α ha Y
  have hlim_G' := tendsto_avg_bohrWeight_mul_integral_roughPrefixDeriv_sq hS M α ha Y
  have hev1 : ∀ᶠ U : ℝ in atTop, 1 / 2 ≤ U⁻¹ * ∫ T₀ in U..(2 * U), bohrWeight S M α T₀ := by
    filter_upwards [hlim_W.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with U hU
    exact hU.le
  have hev2 : ∀ᶠ U : ℝ in atTop,
      U⁻¹ * ∫ T₀ in U..(2 * U), bohrWeight S M α T₀ *
        (∑ p ∈ S, ‖Complex.exp (-(((T₀ * Real.log p : ℝ) : ℂ) * I)) - (α p : ℂ)‖ ^ 2) ≤
      η_ph / 10 := by
    filter_upwards [hlim_ph.eventually (Iio_mem_nhds hM_lt)] with U hU
    exact hU.le
  have hev3 : ∀ᶠ U : ℝ in atTop,
      U⁻¹ * ∫ T₀ in U..(2 * U), bohrWeight S M α T₀ *
        (∫ u in (-a)..a, ‖roughPrefix S Y (T₀ + u)‖ ^ 2) ≤ η_g / 50 := by
    have hlt : (2 * a) * (∑ m ∈ roughFinset S Y, (1 / (m : ℝ)) ^ 2) < η_g / 50 := by
      rw [h2a]; exact (hrough_tail_g Y).trans_lt (by linarith)
    filter_upwards [hlim_G.eventually (Iio_mem_nhds hlt)] with U hU
    exact hU.le
  have hev4 : ∀ᶠ U : ℝ in atTop,
      U⁻¹ * ∫ T₀ in U..(2 * U), bohrWeight S M α T₀ *
        (∫ u in (-a)..a, ‖roughPrefixDeriv S Y (T₀ + u)‖ ^ 2) ≤ η_g' / 50 := by
    have hlt : (2 * a) * (∑ m ∈ roughFinset S Y, (Real.log m / (m : ℝ)) ^ 2) < η_g' / 50 := by
      rw [h2a]; exact (hrough_tail_g' Y).trans_lt (by linarith)
    filter_upwards [hlim_G'.eventually (Iio_mem_nhds hlt)] with U hU
    exact hU.le
  have hev_all := (((hev1.and hev2).and hev3).and hev4).and
    (eventually_ge_atTop (max 5 (Y : ℝ)))
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨U₀, hU₀⟩ := hev_all
  obtain ⟨U₁, hU₁_ge_U₀, hU₁_ge_max⟩ : ∃ U₁ : ℝ, U₀ ≤ U₁ ∧ max 5 (Y : ℝ) ≤ U₁ :=
    ⟨max U₀ (max 5 (Y : ℝ)), le_max_left _ _, le_max_right _ _⟩
  have hU₁_ge5 : 5 ≤ U₁ := (le_max_left 5 (Y : ℝ)).trans hU₁_ge_max
  let log_sum_S : ℝ := (∑ p ∈ S, Real.log p) + 1
  have hlogS_pos : 0 < log_sum_S :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun p hp ↦
      Real.log_nonneg (by exact_mod_cast (hS p hp).one_lt.le)) one_pos
  let η_h_sup : ℝ := min (1 / (4 * B_X)) (min (ε / (16 * δ))
    ((1 / (4 * B_X)) ^ 2 * (ε / (16 * δ))))
  have hηhsup_pos : 0 < η_h_sup :=
    lt_min (div_pos one_pos (mul_pos (by norm_num) hBX_pos))
      (lt_min (div_pos hε (mul_pos (by norm_num) hδ))
        (mul_pos (pow_pos (div_pos one_pos (mul_pos (by norm_num) hBX_pos)) 2)
          (div_pos hε (mul_pos (by norm_num) hδ))))
  let C_tail_fac : ℝ := 4 * W_max * (2 * a) * C₁ * (1 + 10 ^ 8) + 1
  have hCtf_pos : 0 < C_tail_fac := by positivity
  let C_h_fac : ℝ := 20 * W_max * (2 * a) * (384 + 6000 * 10 ^ 8) + 1
  have hChf_pos : 0 < C_h_fac := by positivity
  let K_lip : ℝ := 200 * (100 * (1 + Real.log (3 * U₁))) ^ 2 + 1
  have hKlip_pos : 0 < K_lip := by positivity
  obtain ⟨σ, hσ0, hσ1, hσ_log, hσ_tail, hσ_h1, hσ_h2⟩ : ∃ σ : ℝ,
      0 < σ ∧ σ ≤ 1 / 2 ∧
      σ ≤ η_P / (2 * L_S * log_sum_S) ∧
      σ ≤ Real.sqrt (min (η_g / 100) (η_g' / 100) / C_tail_fac) ∧
      σ ≤ η_h_sup * Real.sqrt a / (2 * Real.sqrt C_h_fac) ∧
      σ ≤ (η_h_sup / 2) ^ 3 / (K_lip * C_h_fac) := by
    let σ₀ : ℝ := min (1 / 2) (min (η_P / (2 * L_S * log_sum_S))
      (min (Real.sqrt (min (η_g / 100) (η_g' / 100) / C_tail_fac))
        (min (η_h_sup * Real.sqrt a / (2 * Real.sqrt C_h_fac))
          ((η_h_sup / 2) ^ 3 / (K_lip * C_h_fac)))))
    have hσ₀0 : 0 < σ₀ :=
      lt_min (by norm_num) (lt_min (div_pos hηP_pos (by positivity))
        (lt_min (Real.sqrt_pos.mpr (div_pos (lt_min (by positivity) (by positivity)) hCtf_pos))
          (lt_min (div_pos (mul_pos hηhsup_pos (Real.sqrt_pos.mpr ha))
              (mul_pos zero_lt_two (Real.sqrt_pos.mpr hChf_pos)))
            (div_pos (pow_pos (half_pos hηhsup_pos) 3) (mul_pos hKlip_pos hChf_pos)))))
    have hr1 : σ₀ ≤ min (η_P / (2 * L_S * log_sum_S))
        (min (Real.sqrt (min (η_g / 100) (η_g' / 100) / C_tail_fac))
          (min (η_h_sup * Real.sqrt a / (2 * Real.sqrt C_h_fac))
            ((η_h_sup / 2) ^ 3 / (K_lip * C_h_fac)))) := min_le_right _ _
    have hr2 := hr1.trans (min_le_right _ _)
    have hr3 := hr2.trans (min_le_right _ _)
    exact ⟨σ₀, hσ₀0, min_le_left _ _, hr1.trans (min_le_left _ _), hr2.trans (min_le_left _ _),
      hr3.trans (min_le_left _ _), hr3.trans (min_le_right _ _)⟩
  obtain ⟨U, hU_eq⟩ : ∃ U : ℝ, U = max U₁ (1 / σ ^ 4) := ⟨max U₁ (1 / σ ^ 4), rfl⟩
  have hU_ge_U₁ : U₁ ≤ U := by rw [hU_eq]; exact le_max_left _ _
  have hU_ge_inv : 1 / σ ^ 4 ≤ U := by rw [hU_eq]; exact le_max_right _ _
  have hU_ge_U₀ : U₀ ≤ U := hU₁_ge_U₀.trans hU_ge_U₁
  have hU_ge_max : max 5 (Y : ℝ) ≤ U := hU₁_ge_max.trans hU_ge_U₁
  have hU5 : 5 ≤ U := (le_max_left 5 (Y : ℝ)).trans hU_ge_max
  have hU4 : 4 ≤ U := by linarith
  have hU_pos : 0 < U := by linarith
  have h1logU_pow_div : ∀ k : ℕ, k ≤ 6 → (1 + Real.log U) ^ k / U ≤ 10 ^ 8 * σ ^ 2 := by
    intro k hk
    have hU_inv_sqrt : U ^ (-(1 / 2 : ℝ)) ≤ σ ^ 2 := by
      have h1 : (1 / σ ^ 4) ^ (1 / 2 : ℝ) ≤ U ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hU_ge_inv (by norm_num)
      have h2 : (1 / σ ^ 4) ^ (1 / 2 : ℝ) = (σ ^ 2)⁻¹ := by
        rw [one_div, Real.inv_rpow (by positivity), show σ ^ 4 = (σ ^ 2) ^ 2 by ring,
          ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
      rw [h2] at h1
      rw [Real.rpow_neg hU_pos.le]
      have := inv_anti₀ (by positivity) h1
      rwa [inv_inv] at this
    have h1log_ge1 : 1 ≤ 1 + Real.log U := by
      linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ U)]
    calc (1 + Real.log U) ^ k / U
        ≤ (1 + Real.log U) ^ 6 / U :=
          div_le_div_of_nonneg_right (pow_le_pow_right₀ h1log_ge1 hk) hU_pos.le
      _ ≤ (10 ^ 8 * U ^ (1 / 2 : ℝ)) / U :=
          div_le_div_of_nonneg_right (one_add_log_pow_six_le (by linarith)) hU_pos.le
      _ = 10 ^ 8 * U ^ (-(1 / 2 : ℝ)) := by
          rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg_one U, ← Real.rpow_add hU_pos]
          norm_num
      _ ≤ 10 ^ 8 * σ ^ 2 := mul_le_mul_of_nonneg_left hU_inv_sqrt (by positivity)
  obtain ⟨⟨⟨⟨hW_U, hph_U⟩, hG_U⟩, hG'_U⟩, _⟩ := hU₀ U hU_ge_U₀
  obtain ⟨hg_deriv, hg_tail, hg'_tail⟩ := hTail σ hσ0 hσ1 U hU_ge_max
  have hh_l2 := avg_integral_zeta_shift_diff_sq_le hU4 hσ0 hσ1
  let g : ℝ → ℂ := fun t ↦
    riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) *
      eulerProdFin S (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) - 1
  let g' : ℝ → ℂ := fun t ↦
    I * (deriv riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) *
        eulerProdFin S (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) +
      riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) *
        deriv (eulerProdFin S) (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I))
  let h_sig : ℝ → ℂ := fun t ↦
    riemannZeta (1 + (t : ℂ) * I) - riemannZeta (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I)
  have hg_cont : ContinuousOn g (Set.Icc (U - 1) (2 * U + 1)) := fun t ht ↦
    (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg'_cont : ContinuousOn g' (Set.Icc (U - 1) (2 * U + 1)) :=
    continuousOn_zeta_eulerProd_deriv_Icc hS hU5
  have hh_cont : ContinuousOn h_sig (Set.Icc (U - 1) (2 * U + 1)) :=
    continuousOn_zeta_shift_diff_Icc hU5
  have hroughP_cont : Continuous (roughPrefix S Y) :=
    continuous_finset_sum_c _ _ fun _ _ ↦ by fun_prop
  have hroughP'_cont : Continuous (roughPrefixDeriv S Y) :=
    continuous_finset_sum_c _ _ fun _ _ ↦ by fun_prop
  let f₁ : ℝ → ℝ := fun T₀ ↦
    ∑ p ∈ S, ‖Complex.exp (-(((T₀ * Real.log p : ℝ) : ℂ) * I)) - (α p : ℂ)‖ ^ 2
  let f₂ : ℝ → ℝ := fun T₀ ↦ ∫ u in (-a)..a, ‖g (T₀ + u)‖ ^ 2
  let f₃ : ℝ → ℝ := fun T₀ ↦ ∫ u in (-a)..a, ‖g' (T₀ + u)‖ ^ 2
  let f₄ : ℝ → ℝ := fun T₀ ↦ ∫ u in (-a)..a, ‖h_sig (T₀ + u)‖ ^ 2
  have hσsq_tail : σ ^ 2 ≤ min (η_g / 100) (η_g' / 100) / C_tail_fac := by
    have := pow_le_pow_left₀ hσ0.le hσ_tail 2
    rwa [Real.sq_sqrt (div_nonneg (le_min (by positivity) (by positivity)) hCtf_pos.le)] at this
  have hσ_tail_g : 4 * W_max * (2 * a) * (C₁ * (σ ^ 2 + (1 + Real.log U) ^ 4 / U)) ≤
      η_g / 100 := by
    have h1 : σ ^ 2 + (1 + Real.log U) ^ 4 / U ≤ (1 + 10 ^ 8) * σ ^ 2 := by
      have := h1logU_pow_div 4 (by omega); linarith
    calc 4 * W_max * (2 * a) * (C₁ * (σ ^ 2 + (1 + Real.log U) ^ 4 / U))
        ≤ 4 * W_max * (2 * a) * (C₁ * ((1 + 10 ^ 8) * σ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hC₁_pos.le) (by positivity)
      _ = (4 * W_max * (2 * a) * C₁ * (1 + 10 ^ 8)) * σ ^ 2 := by ring
      _ ≤ C_tail_fac * σ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (by change _ ≤ 4 * W_max * (2 * a) * C₁ * (1 + 10 ^ 8) + 1; linarith) (sq_nonneg _)
      _ ≤ C_tail_fac * (min (η_g / 100) (η_g' / 100) / C_tail_fac) :=
          mul_le_mul_of_nonneg_left hσsq_tail hCtf_pos.le
      _ = min (η_g / 100) (η_g' / 100) := mul_div_cancel₀ _ hCtf_pos.ne'
      _ ≤ η_g / 100 := min_le_left _ _
  have hσ_tail_g' : 4 * W_max * (2 * a) * (C₁ * (σ ^ 2 + (1 + Real.log U) ^ 6 / U)) ≤
      η_g' / 100 := by
    have h1 : σ ^ 2 + (1 + Real.log U) ^ 6 / U ≤ (1 + 10 ^ 8) * σ ^ 2 := by
      have := h1logU_pow_div 6 (by omega); linarith
    calc 4 * W_max * (2 * a) * (C₁ * (σ ^ 2 + (1 + Real.log U) ^ 6 / U))
        ≤ 4 * W_max * (2 * a) * (C₁ * ((1 + 10 ^ 8) * σ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hC₁_pos.le) (by positivity)
      _ = (4 * W_max * (2 * a) * C₁ * (1 + 10 ^ 8)) * σ ^ 2 := by ring
      _ ≤ C_tail_fac * σ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (by change _ ≤ 4 * W_max * (2 * a) * C₁ * (1 + 10 ^ 8) + 1; linarith) (sq_nonneg _)
      _ ≤ C_tail_fac * (min (η_g / 100) (η_g' / 100) / C_tail_fac) :=
          mul_le_mul_of_nonneg_left hσsq_tail hCtf_pos.le
      _ = min (η_g / 100) (η_g' / 100) := mul_div_cancel₀ _ hCtf_pos.ne'
      _ ≤ η_g' / 100 := min_le_right _ _
  have hf₂_avg : U⁻¹ * ∫ T₀ in U..(2 * U), bohrWeight S M α T₀ * f₂ T₀ ≤ η_g / 10 := by
    have hsp := weighted_avg_sliding_sq_le_two_add S M α hU_pos ha ha_half hg_cont
      hroughP_cont.continuousOn
    have htail_mul : 2 * (W_max * (2 * a) *
          (U⁻¹ * ∫ t in (U - 1)..(2 * U + 1), ‖g t - roughPrefix S Y t‖ ^ 2)) ≤
        2 * (W_max * (2 * a) * (16 / (Y : ℝ) + C₁ * (σ ^ 2 + (1 + Real.log U) ^ 4 / U))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hg_tail (mul_nonneg hWmax_pos.le (by positivity))) zero_le_two
    have hexp : 2 * (W_max * (2 * a) *
          (16 / (Y : ℝ) + C₁ * (σ ^ 2 + (1 + Real.log U) ^ 4 / U))) ≤ η_g / 50 := by
      have : 2 * (W_max * (2 * a) *
          (16 / (Y : ℝ) + C₁ * (σ ^ 2 + (1 + Real.log U) ^ 4 / U))) ≤
        4 * W_max * (2 * a) * (16 / (Y : ℝ)) +
          4 * W_max * (2 * a) * (C₁ * (σ ^ 2 + (1 + Real.log U) ^ 4 / U)) := by
        have hnn1 : 0 ≤ W_max * (2 * a) * (16 / (Y : ℝ)) :=
          mul_nonneg (mul_nonneg hWmax_pos.le (by positivity)) (by positivity)
        have hnn2 : 0 ≤ W_max * (2 * a) * (C₁ * (σ ^ 2 + (1 + Real.log U) ^ 4 / U)) :=
          mul_nonneg (mul_nonneg hWmax_pos.le (by positivity))
            (mul_nonneg hC₁_pos.le (add_nonneg (sq_nonneg _)
              (div_nonneg (pow_nonneg (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ U)]) 4)
                hU_pos.le)))
        linarith
      linarith
    exact (hsp.trans (add_le_add (mul_le_mul_of_nonneg_left hG_U zero_le_two)
      (htail_mul.trans hexp))).trans (by linarith)
  have hf₃_avg : U⁻¹ * ∫ T₀ in U..(2 * U), bohrWeight S M α T₀ * f₃ T₀ ≤ η_g' / 10 := by
    have hsp := weighted_avg_sliding_sq_le_two_add S M α hU_pos ha ha_half hg'_cont
      hroughP'_cont.continuousOn
    have htail_mul : 2 * (W_max * (2 * a) *
          (U⁻¹ * ∫ t in (U - 1)..(2 * U + 1), ‖g' t - roughPrefixDeriv S Y t‖ ^ 2)) ≤
        2 * (W_max * (2 * a) * (512 / Real.sqrt Y + C₁ * (σ ^ 2 + (1 + Real.log U) ^ 6 / U))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hg'_tail (mul_nonneg hWmax_pos.le (by positivity))) zero_le_two
    have hexp : 2 * (W_max * (2 * a) *
          (512 / Real.sqrt Y + C₁ * (σ ^ 2 + (1 + Real.log U) ^ 6 / U))) ≤ η_g' / 50 := by
      have : 2 * (W_max * (2 * a) *
          (512 / Real.sqrt Y + C₁ * (σ ^ 2 + (1 + Real.log U) ^ 6 / U))) ≤
        4 * W_max * (2 * a) * (512 / Real.sqrt Y) +
          4 * W_max * (2 * a) * (C₁ * (σ ^ 2 + (1 + Real.log U) ^ 6 / U)) := by
        have hnn1 : 0 ≤ W_max * (2 * a) * (512 / Real.sqrt Y) :=
          mul_nonneg (mul_nonneg hWmax_pos.le (by positivity)) (by positivity)
        have hnn2 : 0 ≤ W_max * (2 * a) * (C₁ * (σ ^ 2 + (1 + Real.log U) ^ 6 / U)) :=
          mul_nonneg (mul_nonneg hWmax_pos.le (by positivity))
            (mul_nonneg hC₁_pos.le (add_nonneg (sq_nonneg _)
              (div_nonneg (pow_nonneg (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ U)]) 6)
                hU_pos.le)))
        linarith
      linarith
    exact (hsp.trans (add_le_add (mul_le_mul_of_nonneg_left hG'_U zero_le_two)
      (htail_mul.trans hexp))).trans (by linarith)
  let η_h : ℝ := C_h_fac * σ ^ 2
  have hηh_pos : 0 < η_h := mul_pos hChf_pos (pow_pos hσ0 2)
  have hf₄_avg : U⁻¹ * ∫ T₀ in U..(2 * U), bohrWeight S M α T₀ * f₄ T₀ ≤ η_h / 10 := by
    have hwin := sliding_window_bohr_avg_le S M α hU_pos ha ha_half
      (hh_cont.norm.pow 2) (fun _ _ ↦ sq_nonneg _)
    have h1 : 384 * σ ^ 2 + 6000 * (1 + Real.log U) ^ 2 / U ≤
        (384 + 6000 * 10 ^ 8) * σ ^ 2 := by
      have h2 := h1logU_pow_div 2 (by omega)
      have h3 : 6000 * (1 + Real.log U) ^ 2 / U = 6000 * ((1 + Real.log U) ^ 2 / U) := by ring
      linarith
    calc U⁻¹ * ∫ T₀ in U..(2 * U), bohrWeight S M α T₀ * f₄ T₀
        ≤ W_max * (2 * a) * (U⁻¹ * ∫ t in (U - 1)..(2 * U + 1), ‖h_sig t‖ ^ 2) := hwin
      _ ≤ W_max * (2 * a) * ((384 + 6000 * 10 ^ 8) * σ ^ 2) :=
          mul_le_mul_of_nonneg_left (hh_l2.trans h1) (mul_nonneg hWmax_pos.le (by positivity))
      _ = (W_max * (2 * a) * (384 + 6000 * 10 ^ 8)) * σ ^ 2 := by ring
      _ ≤ (C_h_fac / 10) * σ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (by change _ ≤ (20 * W_max * (2 * a) * (384 + 6000 * 10 ^ 8) + 1) / 10; linarith)
            (sq_nonneg _)
      _ = η_h / 10 := by change _ = (C_h_fac * σ ^ 2) / 10; ring
  obtain ⟨T₀, hT₀, hf₁_le, hf₂_le, hf₃_le, hf₄_le⟩ :=
    exists_point_of_weighted_averages_le hU_pos
      (continuous_bohrWeight S M α).continuousOn
      (by fun_prop : Continuous f₁).continuousOn
      (continuousOn_sliding_sq_integral hU_pos ha ha_half hg_cont)
      (continuousOn_sliding_sq_integral hU_pos ha ha_half hg'_cont)
      (continuousOn_sliding_sq_integral hU_pos ha ha_half hh_cont)
      (fun t _ ↦ bohrWeight_nonneg S M α t)
      (fun t _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (fun t _ ↦ intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _)
      (fun t _ ↦ intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _)
      (fun t _ ↦ intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _)
      hW_U hηph_pos hηg_pos hηg'_pos hηh_pos hph_U hf₂_avg hf₃_avg hf₄_avg
  have hf₂_le' : (∫ u in (-a)..a, ‖g (T₀ + u)‖ ^ 2) ≤ (ε₁ / 4) ^ 2 * (2 * a) / 4 := by
    calc ∫ u in (-a)..a, ‖g (T₀ + u)‖ ^ 2 ≤ η_g := hf₂_le
      _ = (ε₁ / 4) ^ 2 * (2 * a) / 4 := by rw [hηg_def, h2a]
  have hf₃_le' : (∫ u in (-a)..a, ‖g' (T₀ + u)‖ ^ 2) ≤ (ε₁ / 4) ^ 2 / (8 * a) := by
    calc ∫ u in (-a)..a, ‖g' (T₀ + u)‖ ^ 2 ≤ η_g' := hf₃_le
      _ = (ε₁ / 4) ^ 2 / (8 * a) := by rw [hηg'_def, ← h2a]; ring
  obtain ⟨hg_sup, hh_sup, hP_stab⟩ := sup_bounds_of_pigeonhole isPlus ha ha_half hσ0 hσ1
    hU₁_ge5 hU_eq hT₀ hε₁_pos hηP_pos hηhsup_pos hChf_pos hσ_log hσ_h1 hσ_h2
    hg_deriv hf₁_le hf₂_le' hf₃_le' hf₄_le
  exact integrate_pointwise_upper isPlus hδ hε hB_pos hσ0 (by linarith) (by linarith [hT₀.1])
    hAlign_ip hε₁_pos hε₁_half hε₁_B hg_sup hh_sup hP_stab

/-- **Matching short-interval $L^1$ upper bound** (both direct `isPlus = true` and reciprocal
`isPlus = false`): there exists an absolute constant $C_{\mathrm{up}} > 0$ such that for all
$\delta \in (0, 1]$ and every $\varepsilon > 0$, there exist $T_+, T_- \ge 2$ (hence
$0 \notin [T_\pm, T_\pm + \delta]$) with
$$\int_{T_+}^{T_+ + \delta} \|\zeta(1 + i t)\|\,dt
  \le \mathcal{M}_+ \delta^2 + C_{\mathrm{up}} \delta^4 + \varepsilon,$$
$$\int_{T_-}^{T_- + \delta} \|\zeta(1 + i t)\|^{-1}\,dt
  \le \mathcal{M}_- \delta^2 + C_{\mathrm{up}} \delta^4 + \varepsilon.$$ -/
theorem exists_short_interval_integral_upper_bound :
    ∃ C_up : ℝ, 0 < C_up ∧ ∀ (isPlus : Bool) (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ ε : ℝ, 0 < ε →
      ∃ T : ℝ, 2 ≤ T ∧
        (if isPlus then ∫ t in T..(T + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖
         else ∫ t in T..(T + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖⁻¹) ≤
          (if isPlus then shortIntervalDirectConst else shortIntervalRecipConst) * δ ^ 2 +
            C_up * δ ^ 4 + ε := by
  obtain ⟨C_up, hC_up, hAlign⟩ := exists_alignedEulerProd_upper_bound
  refine ⟨C_up, hC_up, fun isPlus δ hδ hδ1 ε hε ↦ ?_⟩
  let M_ip : ℝ := if isPlus then shortIntervalDirectConst else shortIntervalRecipConst
  have hM_pos : 0 < M_ip := by
    dsimp only [M_ip]; cases isPlus
    · exact shortIntervalRecipConst_pos
    · exact shortIntervalDirectConst_pos
  let B_target : ℝ := M_ip * δ ^ 2 + C_up * δ ^ 4 + ε / 4
  have hB_pos : 0 < B_target := by positivity
  let ε₁ : ℝ := min (1 / 2) (ε / (16 * B_target))
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (by positivity)
  have hε₁_half : ε₁ ≤ 1 / 2 := min_le_left _ _
  have hε₁_B : 2 * ε₁ * B_target ≤ ε / 8 := by
    have h1 : ε₁ ≤ ε / (16 * B_target) := min_le_right _ _
    calc 2 * ε₁ * B_target = ε₁ * (2 * B_target) := by ring
      _ ≤ ε / (16 * B_target) * (2 * B_target) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ε / 8 := by field_simp [hB_pos.ne']; ring
  let η_g : ℝ := (ε₁ / 4) ^ 2 * δ / 4
  let η_g' : ℝ := (ε₁ / 4) ^ 2 / (4 * δ)
  have hηg_pos : 0 < η_g := by positivity
  have hηg'_pos : 0 < η_g' := by positivity
  let X₀ : ℝ := max 4 (max (800 * δ / η_g + 1) ((80000 * δ / η_g') ^ 2 + 1))
  obtain ⟨X, hX_ge, hAlign_plus, hAlign_minus⟩ := hAlign δ hδ hδ1 (ε / 4) (by positivity) X₀
  have hX_ge_X₀ : X₀ ≤ X := (le_max_left _ _).trans hX_ge
  have hX_ge4 : 4 ≤ X := (le_max_left _ _).trans hX_ge_X₀
  have hX_ge2 : 2 ≤ X := by linarith
  have hAlign_ip : (δ / 2) * (∫ v in (-1 : ℝ)..1, alignedEulerProd isPlus (δ / 2) X v) ≤
      B_target := by
    dsimp only [B_target, M_ip]
    cases isPlus
    · simpa using hAlign_minus
    · simpa using hAlign_plus
  have hfloor_ge_X0 : X₀ - 1 ≤ (⌊X⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one X; linarith
  have hrough_tail_g : ∀ Y : ℕ,
      δ * (∑ m ∈ roughFinset (Nat.primesLE ⌊X⌋₊) Y, (1 / (m : ℝ)) ^ 2) ≤ η_g / 100 := by
    intro Y
    have h1 := (roughFinset_primesLE_sums_le hX_ge2 Y).1
    have hK_ge : 800 * δ / η_g ≤ (⌊X⌋₊ : ℝ) := by
      have : 800 * δ / η_g + 1 ≤ X₀ := (le_max_left _ _).trans (le_max_right _ _)
      linarith
    calc δ * (∑ m ∈ roughFinset (Nat.primesLE ⌊X⌋₊) Y, (1 / (m : ℝ)) ^ 2)
        ≤ δ * (1 / (⌊X⌋₊ : ℝ)) := mul_le_mul_of_nonneg_left h1 hδ.le
      _ ≤ δ * (1 / (800 * δ / η_g)) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hK_ge) hδ.le
      _ = η_g / 800 := by field_simp [hδ.ne', hηg_pos.ne']
      _ ≤ η_g / 100 := by linarith
  have hrough_tail_g' : ∀ Y : ℕ,
      δ * (∑ m ∈ roughFinset (Nat.primesLE ⌊X⌋₊) Y, (Real.log m / (m : ℝ)) ^ 2) ≤ η_g' / 100 := by
    intro Y
    have h1 := (roughFinset_primesLE_sums_le hX_ge2 Y).2
    have hK_ge : (80000 * δ / η_g') ^ 2 ≤ (⌊X⌋₊ : ℝ) := by
      have : (80000 * δ / η_g') ^ 2 + 1 ≤ X₀ := (le_max_right _ _).trans (le_max_right _ _)
      linarith
    have hsqrt_ge : 80000 * δ / η_g' ≤ Real.sqrt (⌊X⌋₊ : ℝ) := by
      have := Real.sqrt_le_sqrt hK_ge
      rwa [Real.sqrt_sq (by positivity)] at this
    calc δ * (∑ m ∈ roughFinset (Nat.primesLE ⌊X⌋₊) Y, (Real.log m / (m : ℝ)) ^ 2)
        ≤ δ * (32 / Real.sqrt (⌊X⌋₊ : ℝ)) := mul_le_mul_of_nonneg_left h1 hδ.le
      _ ≤ δ * (32 / (80000 * δ / η_g')) := by
          apply mul_le_mul_of_nonneg_left _ hδ.le
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt_ge
      _ = η_g' / 2500 := by field_simp [hδ.ne', hηg'_pos.ne']; ring
      _ ≤ η_g' / 100 := by linarith
  obtain ⟨T, hT2, hT_bd⟩ := exists_good_T_of_aligned_bound isPlus hδ hδ1 hε hB_pos
    hAlign_ip hε₁_pos hε₁_half hε₁_B rfl rfl hrough_tail_g hrough_tail_g'
  refine ⟨T, hT2, hT_bd.trans ?_⟩
  change M_ip * δ ^ 2 + C_up * δ ^ 4 + ε / 4 + 3 * ε / 4 ≤ _
  linarith

/-! ### 3. Main Short-Interval $L^1$ Asymptotic Theorems -/

/-- **Andersson's direct short-interval $L^1$ asymptotic (`sInf` over pole-free intervals)**:
there exists an absolute constant $C > 0$ such that for all $\delta \in (0, 1]$,
$$\Big|\inf_{\substack{T \in \mathbb{R} \\ 0 \notin [T, T + \delta]}}
    \int_T^{T + \delta} \|\zeta(1 + i t)\|\,dt
  - \frac{e^{-\gamma} \pi^2}{24} \delta^2\Big| \le C \delta^4.$$ -/
theorem exists_abs_sInf_integral_norm_one_add_mul_I_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      |sInf ((fun T : ℝ ↦ ∫ t in T..(T + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖) ''
          {T : ℝ | (0 : ℝ) ∉ Set.Icc T (T + δ)}) -
        shortIntervalDirectConst * δ ^ 2| ≤ C * δ ^ 4 := by
  obtain ⟨C_low, hC_low, hLow⟩ := exists_short_interval_integral_norm_ge
  obtain ⟨C_up, hC_up, hUp⟩ := exists_short_interval_integral_upper_bound
  refine ⟨max C_low C_up, lt_max_of_lt_left hC_low, fun δ hδ hδ1 ↦ ?_⟩
  set C : ℝ := max C_low C_up
  set S_dom : Set ℝ := {T : ℝ | (0 : ℝ) ∉ Set.Icc T (T + δ)}
  set f : ℝ → ℝ := fun T ↦ ∫ t in T..(T + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖
  have hS_ne : (f '' S_dom).Nonempty := ⟨f 2, 2, fun h ↦ by linarith [h.1], rfl⟩
  have hS_bdd : BddBelow (f '' S_dom) := ⟨0, by
    rintro _ ⟨T, _, rfl⟩
    exact intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _⟩
  have h_lower : shortIntervalDirectConst * δ ^ 2 - C * δ ^ 4 ≤ sInf (f '' S_dom) := by
    refine le_csInf hS_ne ?_
    rintro _ ⟨T, hT, rfl⟩
    have h1 := hLow δ hδ hδ1 T hT
    have hC : C_low * δ ^ 4 ≤ C * δ ^ 4 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith
  have h_upper : sInf (f '' S_dom) ≤ shortIntervalDirectConst * δ ^ 2 + C * δ ^ 4 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨T, hT2, hT_le⟩ := hUp true δ hδ hδ1 ε hε
    simp only [↓reduceIte] at hT_le
    have hT_mem : f T ∈ f '' S_dom := ⟨T, fun h ↦ by linarith [h.1], rfl⟩
    have hC : C_up * δ ^ 4 ≤ C * δ ^ 4 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    exact (csInf_le hS_bdd hT_mem).trans (by linarith)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Andersson's direct short-interval $L^1$ asymptotic (subtype `iInf` form)**:
there exists an absolute constant $C > 0$ such that for all $\delta \in (0, 1]$,
$$\Big|\inf_{T : \{T \in \mathbb{R} \mid 0 \notin [T, T + \delta]\}}
    \int_T^{T + \delta} \|\zeta(1 + i t)\|\,dt
  - \frac{e^{-\gamma} \pi^2}{24} \delta^2\Big| \le C \delta^4.$$ -/
theorem exists_abs_iInf_subtype_integral_norm_one_add_mul_I_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      |(⨅ T : {T : ℝ // (0 : ℝ) ∉ Set.Icc T (T + δ)},
          ∫ t in (T : ℝ)..((T : ℝ) + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖) -
        shortIntervalDirectConst * δ ^ 2| ≤ C * δ ^ 4 := by
  obtain ⟨C, hC, hMain⟩ := exists_abs_sInf_integral_norm_one_add_mul_I_sub_le
  refine ⟨C, hC, fun δ hδ hδ1 ↦ ?_⟩
  rw [← toReal_iInf_setLIntegral_norm_one_add_mul_I_eq_iInf_subtype hδ,
    toReal_iInf_setLIntegral_norm_one_add_mul_I hδ]
  exact hMain δ hδ hδ1

/-- **Andersson's direct short-interval $L^1$ asymptotic (extended Lebesgue `iInf` over all
$T \in \mathbb{R}$)**:
there exists an absolute constant $C > 0$ such that for all $\delta \in (0, 1]$,
$$\Big|\Bigl(\inf_{T \in \mathbb{R}} \int_{[T, T + \delta]}^{-} \|\zeta(1 + i t)\|\,dt\Bigr)
    _{\mathbb{R}} - \frac{e^{-\gamma} \pi^2}{24} \delta^2\Big| \le C \delta^4.$$ -/
theorem exists_abs_toReal_iInf_setLIntegral_norm_one_add_mul_I_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      |(⨅ T : ℝ, ∫⁻ t in Set.Icc T (T + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖ₑ).toReal -
        shortIntervalDirectConst * δ ^ 2| ≤ C * δ ^ 4 := by
  obtain ⟨C, hC, hMain⟩ := exists_abs_sInf_integral_norm_one_add_mul_I_sub_le
  refine ⟨C, hC, fun δ hδ hδ1 ↦ ?_⟩
  rw [toReal_iInf_setLIntegral_norm_one_add_mul_I hδ]
  exact hMain δ hδ hδ1

/-- **Andersson's reciprocal short-interval $L^1$ asymptotic (`iInf` over all $T \in \mathbb{R}$)**:
there exists an absolute constant $C > 0$ such that for all $\delta \in (0, 1]$,
$$\Big|\inf_{T \in \mathbb{R}} \int_T^{T + \delta} \|\zeta(1 + i t)\|^{-1}\,dt
  - \frac{e^{-\gamma}}{4} \delta^2\Big| \le C \delta^4.$$ -/
theorem exists_abs_iInf_integral_inv_norm_one_add_mul_I_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      |(⨅ T : ℝ, ∫ t in T..(T + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖⁻¹) -
        shortIntervalRecipConst * δ ^ 2| ≤ C * δ ^ 4 := by
  obtain ⟨C_low, hC_low, hLow⟩ := exists_short_interval_integral_inv_norm_ge
  obtain ⟨C_up, hC_up, hUp⟩ := exists_short_interval_integral_upper_bound
  refine ⟨max C_low C_up, lt_max_of_lt_left hC_low, fun δ hδ hδ1 ↦ ?_⟩
  set C : ℝ := max C_low C_up
  set f : ℝ → ℝ := fun T ↦ ∫ t in T..(T + δ), ‖riemannZeta (1 + (t : ℂ) * I)‖⁻¹
  have hf_bdd : BddBelow (Set.range f) := ⟨0, by
    rintro _ ⟨T, rfl⟩
    exact intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _)⟩
  have h_lower : shortIntervalRecipConst * δ ^ 2 - C * δ ^ 4 ≤ ⨅ T : ℝ, f T := by
    refine le_ciInf fun T ↦ ?_
    have h1 := hLow δ hδ hδ1 T
    have hC : C_low * δ ^ 4 ≤ C * δ ^ 4 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith
  have h_upper : (⨅ T : ℝ, f T) ≤ shortIntervalRecipConst * δ ^ 2 + C * δ ^ 4 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨T, _, hT_le⟩ := hUp false δ hδ hδ1 ε hε
    simp only [Bool.false_eq_true, ↓reduceIte] at hT_le
    have hC : C_up * δ ^ 4 ≤ C * δ ^ 4 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    exact (ciInf_le hf_bdd T).trans (by linarith)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end RiemannZeta
