/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv

import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.InghamZeroDensity
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroMoment
import PaperLib.NumberTheory.LSeries.MollifiedLogDeriv
import PaperLib.NumberTheory.LSeries.MollifiedMeanSquare
import PaperLib.NumberTheory.LSeries.RectLogDeriv

/-!
# Selberg's Unconditional Dyadic Zero-Density Estimate Near the Critical Line

This module combines Littlewood's integrated rectangle formula (`RectLogDeriv`), right-edge Cauchy
and horizontal ordinate selection bounds (`MollifiedLogDeriv`), Selberg's mollified mean-square
upper bound (`MollifiedMeanSquare`), and Ingham's zero-density theorem (`InghamZeroDensity`) to
establish Selberg's unconditional dyadic zero-density theorem uniformly across `1 / 2 ≤ σ ≤ 1`.

## Main declarations

- `PaperLib.LSeries.exists_selberg_zero_density`: there exist absolute constants `C > 0` and
  `c > 0` (`c = 1 / 32`) such that for all `T ≥ 10` and `σ ∈ Set.Icc (1 / 2) 1`,
  `((RiemannZeta.zetaZeroCount σ (2 * T) - RiemannZeta.zetaZeroCount σ T : ℕ) : ℝ) ≤
  C * T ^ (1 - c * (σ - 1 / 2)) * Real.log T`.

## References

- A. Selberg, *Contributions to the theory of the Riemann zeta-function*, Arch. Math. Naturv. B
  **48** (1946), no. 5, 89–155, Theorem 1 / §§4–5.
- E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed. (rev. D. R. Heath-Brown),
  Oxford University Press, 1986, ISBN 978-0-19-853369-6, §9.24.
-/

public section

open Complex Filter Finset MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate Interval

namespace PaperLib.LSeries

private lemma riemannZeta₁_conj (z : ℂ) :
    riemannZeta₁ (conj z) = conj (riemannZeta₁ z) := by
  by_cases hz1 : z = 1
  · subst hz1; simp
  · have hcz1 : conj z ≠ 1 := fun h ↦ hz1 (by simpa using congrArg conj h)
    have h1 : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz1, ← mul_assoc,
        mul_inv_cancel₀ (sub_ne_zero.mpr hz1), one_mul]
    have h2 : riemannZeta₁ (conj z) = (conj z - 1) * riemannZeta (conj z) := by
      rw [riemannZeta_eq_inv_sub_mul hcz1, ← mul_assoc,
        mul_inv_cancel₀ (sub_ne_zero.mpr hcz1), one_mul]
    rw [h1, h2, riemannZeta_conj, map_mul, map_sub, map_one]

private lemma zetaZeroOrder_conj (ρ : ℂ) :
    RiemannZeta.zetaZeroOrder (conj ρ) = RiemannZeta.zetaZeroOrder ρ := by
  suffices hle : ∀ z : ℂ, RiemannZeta.zetaZeroOrder (conj z) ≤ RiemannZeta.zetaZeroOrder z from
    le_antisymm (hle ρ) (by simpa only [conj_conj] using hle (conj ρ))
  intro z
  set m : ℕ := RiemannZeta.zetaZeroOrder z
  set k : ℕ := RiemannZeta.zetaZeroOrder (conj z)
  have hm_ord : analyticOrderAt riemannZeta₁ z = (m : ENat) := by
    have hm_def : m = analyticOrderNatAt riemannZeta₁ z := rfl
    rw [hm_def, analyticOrderNatAt]
    exact (ENat.natCast_toNat (RiemannZeta.analyticOrderAt_riemannZeta₁_ne_top z)).symm
  have hk_ord : analyticOrderAt riemannZeta₁ (conj z) = (k : ENat) := by
    have hk_def : k = analyticOrderNatAt riemannZeta₁ (conj z) := rfl
    rw [hk_def, analyticOrderNatAt]
    exact (ENat.natCast_toNat (RiemannZeta.analyticOrderAt_riemannZeta₁_ne_top (conj z))).symm
  obtain ⟨gz, hgz_an, hgz_ne, hgz_eq⟩ :=
    (RiemannZeta.analyticAt_riemannZeta₁ z).analyticOrderAt_eq_natCast.mp hm_ord
  obtain ⟨gc, hgc_an, _, hgc_eq⟩ :=
    (RiemannZeta.analyticAt_riemannZeta₁ (conj z)).analyticOrderAt_eq_natCast.mp hk_ord
  by_contra hlt
  push Not at hlt
  have hsub_pos : 0 < k - m := by omega
  have hlim_zero : Tendsto
      (fun u : ℂ ↦ riemannZeta₁ u / (u - conj z) ^ m)
      (𝓝[≠] (conj z)) (𝓝 0) := by
    have hcont : ContinuousAt
        (fun u : ℂ ↦ (u - conj z) ^ (k - m) * gc u) (conj z) :=
      ((continuousAt_id.sub continuousAt_const).pow (k - m)).mul hgc_an.continuousAt
    have hval0 : ((conj z - conj z) ^ (k - m)) * gc (conj z) = 0 := by
      rw [sub_self, zero_pow hsub_pos.ne', zero_mul]
    have htend := (hval0 ▸ hcont.tendsto).mono_left (nhdsWithin_le_nhds (s := {conj z}ᶜ))
    refine htend.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hgc_eq, self_mem_nhdsWithin] with u hu hune
    have hsub_ne : u - conj z ≠ 0 := sub_ne_zero.mpr hune
    have hk_eq : k = m + (k - m) := by omega
    conv_rhs =>
      rw [hu, smul_eq_mul, hk_eq, pow_add, mul_assoc,
        mul_div_cancel_left₀ _ (pow_ne_zero m hsub_ne)]
  have hlim_nz : Tendsto
      (fun u : ℂ ↦ riemannZeta₁ u / (u - conj z) ^ m)
      (𝓝[≠] (conj z)) (𝓝 (conj (gz z))) := by
    have hgz_cc : ContinuousAt gz (conj (conj z)) := by
      rw [conj_conj]; exact hgz_an.continuousAt
    have hcont_c : ContinuousAt (fun u : ℂ ↦ conj (gz (conj u))) (conj z) :=
      Complex.continuous_conj.continuousAt.comp
        (ContinuousAt.comp hgz_cc Complex.continuous_conj.continuousAt)
    have htend := hcont_c.tendsto.mono_left (nhdsWithin_le_nhds (s := {conj z}ᶜ))
    rw [conj_conj] at htend
    refine htend.congr' ?_
    have hev_c : ∀ᶠ u : ℂ in 𝓝 (conj z),
        riemannZeta₁ (conj u) = (conj u - z) ^ m • gz (conj u) := by
      have h1 : Tendsto (conj : ℂ → ℂ) (𝓝 (conj z)) (𝓝 z) := by
        have hc := (Complex.continuous_conj.continuousAt (x := conj z)).tendsto
        rwa [conj_conj] at hc
      exact h1.eventually hgz_eq
    filter_upwards [nhdsWithin_le_nhds hev_c, self_mem_nhdsWithin] with u hu hune
    have hsub_ne : u - conj z ≠ 0 := sub_ne_zero.mpr hune
    have h1 := congrArg conj hu
    rw [riemannZeta₁_conj, conj_conj, smul_eq_mul, map_mul, map_pow, map_sub, conj_conj] at h1
    rw [h1, mul_div_cancel_left₀ _ (pow_ne_zero m hsub_ne)]
  exact (map_ne_zero_iff _ (RingHom.injective _) |>.mpr hgz_ne)
    (tendsto_nhds_unique hlim_nz hlim_zero)

/-! ### 3. Selberg Near-Critical Collar Bound and Master Three-Regime Zero-Density Theorem -/

private lemma collar_littlewood_sum_le {C_ms C_ld X δ σ₁ T T₁ T₂ : ℝ}
    (hC_ld : 0 < C_ld) (hT_100 : 100 ≤ T) (hX1 : 1 ≤ X) (hδ_pos : 0 < δ)
    (hσ₁_ge_half : 1 / 2 ≤ σ₁) (hσ₁_lt1 : σ₁ < 1)
    (hT₁_icc : T₁ ∈ Set.Icc (T - 1) T) (hT₂_icc : T₂ ∈ Set.Icc (2 * T) (2 * T + 1))
    (hms_bd : (∫ t in T₁..T₂,
        ‖riemannZeta ((σ₁ : ℂ) + (t : ℂ) * I) *
          selbergMollifierPoly X δ ((σ₁ : ℂ) + (t : ℂ) * I)‖ ^ 2) ≤
        (T₂ - T₁) + C_ms * T * X ^ (-2 * δ))
    (hbot_nz : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 5,
      riemannZeta ((x : ℂ) + (T₁ : ℂ) * I) * selbergMollifierPoly X δ ((x : ℂ) + (T₁ : ℂ) * I) ≠ 0)
    (hbot_ld : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 5,
      ‖logDeriv (fun z ↦ riemannZeta z * selbergMollifierPoly X δ z) ((x : ℂ) + (T₁ : ℂ) * I)‖ ≤
        C_ld * (Real.log (T - 1 / 2)) ^ 2)
    (htop_nz : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 5,
      riemannZeta ((x : ℂ) + (T₂ : ℂ) * I) * selbergMollifierPoly X δ ((x : ℂ) + (T₂ : ℂ) * I) ≠ 0)
    (htop_ld : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 5,
      ‖logDeriv (fun z ↦ riemannZeta z * selbergMollifierPoly X δ z) ((x : ℂ) + (T₂ : ℂ) * I)‖ ≤
        C_ld * (Real.log (2 * T + 1 / 2)) ^ 2) :
    ∃ Z_Φ : Finset ℂ,
      (∀ s ∈ Set.Ioo (1 / 4 : ℝ) (11 / 2) ×ℂ Set.Ioo (T₁ - 1 / 2) (T₂ + 1 / 2),
        riemannZeta s * selbergMollifierPoly X δ s = 0 → s ∈ Z_Φ) ∧
      2 * Real.pi *
        (∑ z ∈ Z_Φ with z.re ∈ Set.Ioo σ₁ 5 ∧ z.im ∈ Set.Ioo T₁ T₂,
          (analyticOrderNatAt (fun w ↦ riemannZeta w * selbergMollifierPoly X δ w) z : ℝ) *
            (z.re - σ₁)) ≤
        (1 / 2 : ℝ) * C_ms * T * X ^ (-2 * δ) + 200 * C_ld * (Real.log T) ^ 2 + 52 := by
  classical
  have hσ₁5 : σ₁ < 5 := by linarith
  have hT₁₂ : T₁ < T₂ := by linarith [hT₁_icc.2, hT₂_icc.1]
  set Φ : ℂ → ℂ := fun z ↦ riemannZeta z * selbergMollifierPoly X δ z
  set U_up : Set ℂ := {z : ℂ | 2 < z.im}
  have hU_open : IsOpen U_up := isOpen_lt continuous_const Complex.continuous_im
  have hΦ_an : AnalyticOnNhd ℂ Φ U_up := fun z hz ↦ by
    have hz1 : z ≠ 1 := fun h ↦ by have : (2 : ℝ) < z.im := hz; rw [h, one_im] at this; linarith
    exact ((differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) z hz1).mul
      ((differentiable_selbergMollifierPoly X δ).analyticAt z)
  have hR_big_sub : Complex.Rectangle (((1 / 4 : ℝ) : ℂ) + ((T₁ - 1 / 2 : ℝ) : ℂ) * I)
      (((11 / 2 : ℝ) : ℂ) + ((T₂ + 1 / 2 : ℝ) : ℂ) * I) ⊆ U_up := fun z hz ↦ by
    rw [Complex.Rectangle, Complex.mem_reProdIm] at hz
    have hre1 : (((1 / 4 : ℝ) : ℂ) + ((T₁ - 1 / 2 : ℝ) : ℂ) * I).re = 1 / 4 := by simp
    have hre2 : (((11 / 2 : ℝ) : ℂ) + ((T₂ + 1 / 2 : ℝ) : ℂ) * I).re = 11 / 2 := by simp
    have him1 : (((1 / 4 : ℝ) : ℂ) + ((T₁ - 1 / 2 : ℝ) : ℂ) * I).im = T₁ - 1 / 2 := by simp
    have him2 : (((11 / 2 : ℝ) : ℂ) + ((T₂ + 1 / 2 : ℝ) : ℂ) * I).im = T₂ + 1 / 2 := by simp
    rw [hre1, hre2, him1, him2, Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by linarith)] at hz
    change 2 < z.im; linarith [hz.2.1, hT₁_icc.1]
  set U_mid : Set ℂ := Set.Ioo (1 / 4 : ℝ) (11 / 2) ×ℂ Set.Ioo (T₁ - 1 / 2) (T₂ + 1 / 2)
  have hU_mid_open : IsOpen U_mid := isOpen_Ioo.reProdIm isOpen_Ioo
  have hU_sub_big : U_mid ⊆
      Complex.Rectangle (((1 / 4 : ℝ) : ℂ) + ((T₁ - 1 / 2 : ℝ) : ℂ) * I)
        (((11 / 2 : ℝ) : ℂ) + ((T₂ + 1 / 2 : ℝ) : ℂ) * I) := fun z hz ↦ by
    rw [Complex.Rectangle, Complex.mem_reProdIm]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add, Set.uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 11 / 2),
      Set.uIcc_of_le (by linarith : T₁ - 1 / 2 ≤ T₂ + 1 / 2)]
    exact ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩
  have hR_in_mid : Complex.Rectangle ((σ₁ : ℂ) + (T₁ : ℂ) * I) ((5 : ℂ) + (T₂ : ℂ) * I) ⊆
      U_mid := fun z hz ↦ by
    rw [Complex.Rectangle, Complex.mem_reProdIm] at hz
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, re_ofNat, Complex.add_im,
      Complex.mul_im, zero_add, im_ofNat, Set.uIcc_of_le hσ₁5.le, Set.uIcc_of_le hT₁₂.le] at hz
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  have hnz_big : ∃ z₀ ∈ Complex.Rectangle (((1 / 4 : ℝ) : ℂ) + ((T₁ - 1 / 2 : ℝ) : ℂ) * I)
      (((11 / 2 : ℝ) : ℂ) + ((T₂ + 1 / 2 : ℝ) : ℂ) * I), Φ z₀ ≠ 0 := by
    refine ⟨(5 : ℂ) + (T₂ : ℂ) * I, hU_sub_big (hR_in_mid ?_),
      Complex.slitPlane_ne_zero
        (mollifiedZeta_slitPlane_of_four_le_re hX1 hδ_pos.le (by simp; norm_num))⟩
    rw [Complex.Rectangle, Complex.mem_reProdIm]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, re_ofNat, Complex.add_im,
      Complex.mul_im, zero_add, im_ofNat, Set.uIcc_of_le hσ₁5.le, Set.uIcc_of_le hT₁₂.le]
    exact ⟨⟨hσ₁5.le, le_rfl⟩, ⟨hT₁₂.le, le_rfl⟩⟩
  obtain ⟨Z_Φ, _, _, hZ_Φ_all, _, _⟩ :=
    exists_logDeriv_decomp_rect hU_open hR_big_sub hΦ_an hnz_big
  obtain ⟨hint_log_left, hlittlewood⟩ := littlewood_rectangle_zero_sum
    (f := Φ) (U := U_mid) (S := Z_Φ) hσ₁5 hT₁₂ hU_mid_open hR_in_mid
    (hΦ_an.mono (hU_sub_big.trans hR_big_sub))
    (fun z hz h0 ↦ hZ_Φ_all z (hU_sub_big hz) h0)
    (fun x hx ↦ hbot_nz x ⟨hσ₁_ge_half.trans hx.1, hx.2⟩)
    (fun x hx ↦ htop_nz x ⟨hσ₁_ge_half.trans hx.1, hx.2⟩)
    (fun _ _ ↦ Complex.slitPlane_ne_zero
      (mollifiedZeta_slitPlane_of_four_le_re hX1 hδ_pos.le (by simp; norm_num)))
  have hleft_int_le :
      (∫ t in T₁..T₂, Real.log ‖Φ ((σ₁ : ℂ) + (t : ℂ) * I)‖) ≤
        (1 / 2 : ℝ) * C_ms * T * X ^ (-2 * δ) := by
    have hZim_null : volume ((Z_Φ.image Complex.im : Finset ℝ) : Set ℝ) = 0 :=
      (Z_Φ.image Complex.im).finite_toSet.countable.measure_zero volume
    have havoid_t : ∀ᵐ t : ℝ ∂volume, t ∉ (Z_Φ.image Complex.im : Finset ℝ) := by
      filter_upwards [compl_mem_ae_iff.mpr hZim_null] with t ht hm using ht hm
    have hΦ_line_cont : Continuous (fun t : ℝ ↦ Φ ((σ₁ : ℂ) + (t : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun t ↦ by
        have ht1 : (σ₁ : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith
        have hpath : Continuous (fun s : ℝ ↦ (σ₁ : ℂ) + (s : ℂ) * I) := by fun_prop
        exact ContinuousAt.comp (g := Φ) (f := fun s : ℝ ↦ (σ₁ : ℂ) + (s : ℂ) * I)
          ((differentiableAt_riemannZeta ht1).mul
            (differentiable_selbergMollifierPoly X δ _)).continuousAt hpath.continuousAt
    have hΦ_sq_cont : Continuous (fun t : ℝ ↦ ‖Φ ((σ₁ : ℂ) + (t : ℂ) * I)‖ ^ 2) :=
      hΦ_line_cont.norm.pow 2
    have hcont_sq : Continuous
        (fun t : ℝ ↦ (1 / 2 : ℝ) * (‖Φ ((σ₁ : ℂ) + (t : ℂ) * I)‖ ^ 2 - 1)) :=
      continuous_const.mul (hΦ_sq_cont.sub (continuous_const (y := (1 : ℝ))))
    have hae_le : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioc T₁ T₂)),
        Real.log ‖Φ ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤
          (1 / 2 : ℝ) * (‖Φ ((σ₁ : ℂ) + (t : ℂ) * I)‖ ^ 2 - 1) := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [havoid_t] with t htZ ht
      have hnz : Φ ((σ₁ : ℂ) + (t : ℂ) * I) ≠ 0 := fun h0 ↦
        htZ (Finset.mem_image.mpr ⟨_, hZ_Φ_all _ (hU_sub_big (hR_in_mid (by
          rw [Complex.Rectangle, Complex.mem_reProdIm]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, re_ofNat, Complex.add_im,
            Complex.mul_im, zero_add, im_ofNat, Set.uIcc_of_le hσ₁5.le, Set.uIcc_of_le hT₁₂.le]
          exact ⟨⟨le_rfl, hσ₁5.le⟩, ⟨ht.1.le, ht.2⟩⟩))) h0,
          by simp⟩)
      have hn_pos : 0 < ‖Φ ((σ₁ : ℂ) + (t : ℂ) * I)‖ := norm_pos_iff.mpr hnz
      rw [show Real.log ‖Φ ((σ₁ : ℂ) + (t : ℂ) * I)‖ =
        (1 / 2 : ℝ) * Real.log (‖Φ ((σ₁ : ℂ) + (t : ℂ) * I)‖ ^ 2) by
        rw [Real.log_pow, Nat.cast_ofNat]; ring]
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (sq_pos_of_pos hn_pos)) (by norm_num)
    have hmono : (∫ t in T₁..T₂, Real.log ‖Φ ((σ₁ : ℂ) + (t : ℂ) * I)‖) ≤
        ∫ t in T₁..T₂, (1 / 2 : ℝ) * (‖Φ ((σ₁ : ℂ) + (t : ℂ) * I)‖ ^ 2 - 1) := by
      rw [intervalIntegral.integral_of_le hT₁₂.le, intervalIntegral.integral_of_le hT₁₂.le]
      exact MeasureTheory.integral_mono_ae hint_log_left.1
        (hcont_sq.intervalIntegrable (μ := volume) T₁ T₂).1 hae_le
    rw [show (fun t : ℝ ↦ (1 / 2 : ℝ) * (‖Φ ((σ₁ : ℂ) + (t : ℂ) * I)‖ ^ 2 - 1)) =
        fun t : ℝ ↦ (1 / 2 : ℝ) * (fun s : ℝ ↦ ‖Φ ((σ₁ : ℂ) + (s : ℂ) * I)‖ ^ 2 - 1) t from rfl,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hΦ_sq_cont.intervalIntegrable (μ := volume) T₁ T₂)
        intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, mul_one] at hmono
    dsimp only [Φ] at hmono
    linarith [hms_bd]
  have hright_log :
      |∫ t in T₁..T₂, Real.log ‖Φ ((5 : ℂ) + (t : ℂ) * I)‖| ≤ 12 :=
    abs_integral_log_norm_mollifiedZeta_five_le hX1 hδ_pos.le hT₁₂
  have hright_ld := abs_integral_re_logDeriv_mollifiedZeta_five_le
    (T₁ := T₁) (T₂ := T₂) hX1 hδ_pos.le
  have hright_term : (5 - σ₁) * (∫ t in T₁..T₂, (logDeriv Φ ((5 : ℂ) + (t : ℂ) * I)).re) ≤
      5 * (2 * Real.pi) := by
    calc (5 - σ₁) * (∫ t in T₁..T₂, (logDeriv Φ ((5 : ℂ) + (t : ℂ) * I)).re)
        ≤ (5 - σ₁) * |∫ t in T₁..T₂, (logDeriv Φ ((5 : ℂ) + (t : ℂ) * I)).re| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
      _ ≤ 5 * (2 * Real.pi) :=
          mul_le_mul (by linarith) hright_ld (abs_nonneg _) (by norm_num)
  have hhor_double : ∀ (T' τ : ℝ), τ ≤ 3 * T → 8 ≤ τ →
      (∀ x ∈ Set.Icc (1 / 2 : ℝ) 5,
        ‖logDeriv Φ ((x : ℂ) + (T' : ℂ) * I)‖ ≤ C_ld * (Real.log τ) ^ 2) →
      |∫ σ' in σ₁..5, ∫ x in σ'..5, (logDeriv Φ ((x : ℂ) + (T' : ℂ) * I)).im| ≤
        100 * C_ld * (Real.log T) ^ 2 := fun T' τ hτ_3T _ hbd_line ↦ by
    have hlog_τ : Real.log τ ≤ 2 * Real.log T := by
      have h3T : τ ≤ T ^ 2 := by nlinarith
      exact (Real.log_le_log (by linarith) h3T).trans_eq (by rw [Real.log_pow]; push_cast; rfl)
    have hlog_sq : (Real.log τ) ^ 2 ≤ 4 * (Real.log T) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_τ 2
      linarith
    have hinner : ∀ σ' ∈ Set.Ioc σ₁ 5,
        |∫ x in σ'..5, (logDeriv Φ ((x : ℂ) + (T' : ℂ) * I)).im| ≤
          5 * (C_ld * (Real.log τ) ^ 2) := fun σ' hσ' ↦ by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le hσ'.2
        (g := fun _ ↦ C_ld * (Real.log τ) ^ 2) (Eventually.of_forall fun x hx ↦ ?_)
        intervalIntegrable_const).trans ?_
      · rw [Real.norm_eq_abs]
        exact (Complex.abs_im_le_norm _).trans
          (hbd_line x ⟨hσ₁_ge_half.trans (hσ'.1.le.trans hx.1.le), hx.2⟩)
      · rw [intervalIntegral.integral_const, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by linarith [hσ'.1]) (by positivity)
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le hσ₁5.le
      (g := fun _ ↦ 5 * (C_ld * (Real.log τ) ^ 2))
      (Eventually.of_forall fun σ' hσ' ↦ by rw [Real.norm_eq_abs]; exact hinner σ' hσ')
      intervalIntegrable_const).trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    calc (5 - σ₁) * (5 * (C_ld * (Real.log τ) ^ 2))
        ≤ 5 * (5 * (C_ld * (4 * (Real.log T) ^ 2))) :=
          mul_le_mul (by linarith)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_sq hC_ld.le) (by norm_num))
            (by positivity) (by norm_num)
      _ = 100 * C_ld * (Real.log T) ^ 2 := by ring
  have hbot_dbl := hhor_double T₁ (T - 1 / 2) (by linarith) (by linarith) hbot_ld
  have htop_dbl := hhor_double T₂ (2 * T + 1 / 2) (by linarith) (by linarith) htop_ld
  have h5c : ((5 : ℝ) : ℂ) = 5 := by norm_num
  simp only [h5c] at hlittlewood
  refine ⟨Z_Φ, fun s hs h0 ↦ hZ_Φ_all s (hU_sub_big hs) h0, ?_⟩
  dsimp only [Φ] at hlittlewood ⊢
  rw [hlittlewood]
  have h10pi : 5 * (2 * Real.pi) ≤ 40 := by linarith [Real.pi_lt_four]
  linarith [neg_abs_le (∫ t in T₁..T₂, Real.log ‖Φ ((5 : ℂ) + (t : ℂ) * I)‖),
    le_abs_self (∫ σ' in σ₁..5, ∫ x in σ'..5, (logDeriv Φ ((x : ℂ) + (T₁ : ℂ) * I)).im),
    neg_abs_le (∫ σ' in σ₁..5, ∫ x in σ'..5, (logDeriv Φ ((x : ℂ) + (T₂ : ℂ) * I)).im)]

private lemma zetaZeroCount_dyadic_le_two_mul_littlewood {X δ σ T T₁ T₂ : ℝ} {Z_Φ : Finset ℂ}
    (hX1 : 1 ≤ X) (hδ_pos : 0 < δ) (hσ_hi : σ ≤ 1)
    (hδ_eq : δ = (σ - 1 / 2) / 2) (hT₁_lt : T₁ < T) (h2T_lt : 2 * T < T₂)
    (hZ_Φ : ∀ s ∈ Set.Ioo (1 / 4 : ℝ) (11 / 2) ×ℂ Set.Ioo (T₁ - 1 / 2) (T₂ + 1 / 2),
      riemannZeta s * selbergMollifierPoly X δ s = 0 → s ∈ Z_Φ) :
    ((RiemannZeta.zetaZeroCount σ (2 * T) - RiemannZeta.zetaZeroCount σ T : ℕ) : ℝ) * δ ≤
      2 * ∑ z ∈ Z_Φ with z.re ∈ Set.Ioo (1 / 2 + δ) 5 ∧ z.im ∈ Set.Ioo T₁ T₂,
        (analyticOrderNatAt (fun w ↦ riemannZeta w * selbergMollifierPoly X δ w) z : ℝ) *
          (z.re - (1 / 2 + δ)) := by
  classical
  let Φ : ℂ → ℂ := fun z ↦ riemannZeta z * selbergMollifierPoly X δ z
  let F : ℂ → ℂ := fun z ↦ riemannZeta₁ z * selbergMollifierPoly X δ z
  have hF_an_univ : AnalyticOnNhd ℂ F univ := fun z _ ↦
    (differentiable_riemannZeta₁.analyticAt z).mul
      ((differentiable_selbergMollifierPoly X δ).analyticAt z)
  have hF5_ne : F 5 ≠ 0 := by
    have hζ1 : riemannZeta₁ 5 = (5 - 1 : ℂ) * riemannZeta 5 := by
      rw [riemannZeta_eq_inv_sub_mul (by norm_num), ← mul_assoc,
        mul_inv_cancel₀ (by norm_num), one_mul]
    dsimp only [F]; rw [hζ1, mul_assoc]
    exact mul_ne_zero (by norm_num) (Complex.slitPlane_ne_zero
      (mollifiedZeta_slitPlane_of_four_le_re hX1 hδ_pos.le (by simp; norm_num)))
  have hF_ne_top : ∀ z : ℂ, analyticOrderAt F z ≠ ⊤ := fun z ↦
    hF_an_univ.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ (5 : ℂ))
      (mem_univ z) (by rw [(hF_an_univ 5 (mem_univ 5)).analyticOrderAt_eq_zero.mpr hF5_ne]; simp)
  obtain ⟨B2, hB2⟩ : ∃ B2 : Finset ℂ, B2 = RiemannZeta.zetaZerosInBox σ (2 * T) := ⟨_, rfl⟩
  obtain ⟨B1, hB1⟩ : ∃ B1 : Finset ℂ, B1 = RiemannZeta.zetaZerosInBox σ T := ⟨_, rfl⟩
  let S_dyad := B2 \ B1
  let S_up := S_dyad.filter fun ρ ↦ 0 ≤ ρ.im
  let S_dn := S_dyad.filter fun ρ ↦ ρ.im < 0
  have hSup_sub : S_up ⊆
      Z_Φ.filter (fun z ↦ z.re ∈ Set.Ioo (1 / 2 + δ) 5 ∧ z.im ∈ Set.Ioo T₁ T₂) := by
    intro ρ hρ
    obtain ⟨hρ_d, him_nn⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hρ_2T, hρ_notT⟩ := Finset.mem_sdiff.mp hρ_d
    rw [hB2, RiemannZeta.mem_zetaZerosInBox] at hρ_2T
    obtain ⟨hζ0, hre_lo, _, him_2T⟩ := hρ_2T
    have him_gtT : T < ρ.im := by
      by_contra hle; push Not at hle
      exact hρ_notT (hB1 ▸ RiemannZeta.mem_zetaZerosInBox.mpr
        ⟨hζ0, hre_lo, by linarith, by rwa [abs_of_nonneg him_nn]⟩)
    rw [abs_of_nonneg him_nn] at him_2T
    have hre_ioo : ρ.re ∈ Set.Ioo (1 / 2 + δ) 5 := ⟨by linarith, by linarith⟩
    have him_ioo : ρ.im ∈ Set.Ioo T₁ T₂ := ⟨by linarith, by linarith⟩
    have hΦ0 : riemannZeta ρ * selbergMollifierPoly X δ ρ = 0 := by rw [hζ0, zero_mul]
    exact Finset.mem_filter.mpr ⟨hZ_Φ ρ ⟨⟨by linarith [hre_ioo.1], by linarith [hre_ioo.2]⟩,
      ⟨by linarith [him_ioo.1], by linarith [him_ioo.2]⟩⟩ hΦ0, hre_ioo, him_ioo⟩
  have hord_le : ∀ ρ ∈ S_up,
      (RiemannZeta.zetaZeroOrder ρ : ℝ) * δ ≤
        (analyticOrderNatAt Φ ρ : ℝ) * (ρ.re - (1 / 2 + δ)) := by
    intro ρ hρ
    obtain ⟨hρ_d, _⟩ := Finset.mem_filter.mp hρ
    have hρ_2T := (Finset.mem_sdiff.mp hρ_d).1
    rw [hB2, RiemannZeta.mem_zetaZerosInBox] at hρ_2T
    obtain ⟨hζ0, hre_lo, _, _⟩ := hρ_2T
    have hρ1 : ρ ≠ 1 := fun h ↦ riemannZeta_ne_zero_of_one_le_re (by rw [h, one_re]) hζ0
    have hFeq_nhd : F =ᶠ[𝓝 ρ] (fun z ↦ z - 1) * Φ := by
      filter_upwards [eventually_ne_nhds hρ1] with z hz
      have hζ1 : riemannZeta₁ z = (z - 1) * riemannZeta z := by
        rw [riemannZeta_eq_inv_sub_mul hz, ← mul_assoc,
          mul_inv_cancel₀ (sub_ne_zero.mpr hz), one_mul]
      dsimp only [F, Φ, Pi.mul_apply]; rw [hζ1, mul_assoc]
    have hΦ_an_ρ : AnalyticAt ℂ Φ ρ :=
      ((differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) ρ hρ1).mul
        ((differentiable_selbergMollifierPoly X δ).analyticAt ρ)
    have hsub_an : AnalyticAt ℂ (fun z : ℂ ↦ z - 1) ρ := analyticAt_id.sub analyticAt_const
    have hord_F_eq_Φ : analyticOrderAt F ρ = analyticOrderAt Φ ρ := by
      rw [analyticOrderAt_congr hFeq_nhd, analyticOrderAt_mul hsub_an hΦ_an_ρ,
        hsub_an.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hρ1), zero_add]
    have hord_F_mul : analyticOrderAt F ρ =
        analyticOrderAt riemannZeta₁ ρ +
          analyticOrderAt (selbergMollifierPoly X δ) ρ :=
      analyticOrderAt_mul (RiemannZeta.analyticAt_riemannZeta₁ ρ)
        ((differentiable_selbergMollifierPoly X δ).analyticAt ρ)
    have hle_enat : analyticOrderAt riemannZeta₁ ρ ≤ analyticOrderAt Φ ρ := by
      rw [← hord_F_eq_Φ, hord_F_mul]; exact le_self_add
    have hΦ_ne_top : analyticOrderAt Φ ρ ≠ ⊤ := hord_F_eq_Φ ▸ hF_ne_top ρ
    have hnat_le : RiemannZeta.zetaZeroOrder ρ ≤ analyticOrderNatAt Φ ρ := by
      rw [show RiemannZeta.zetaZeroOrder ρ = analyticOrderNatAt riemannZeta₁ ρ from rfl,
        analyticOrderNatAt, analyticOrderNatAt]
      exact ENat.toNat_le_toNat hle_enat hΦ_ne_top
    exact mul_le_mul (Nat.cast_le.mpr hnat_le) (by linarith) hδ_pos.le (Nat.cast_nonneg _)
  have hup_sum_le : ((∑ ρ ∈ S_up, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) * δ ≤
      ∑ z ∈ Z_Φ with z.re ∈ Set.Ioo (1 / 2 + δ) 5 ∧ z.im ∈ Set.Ioo T₁ T₂,
        (analyticOrderNatAt Φ z : ℝ) * (z.re - (1 / 2 + δ)) := by
    rw [Nat.cast_sum, Finset.sum_mul]
    exact (Finset.sum_le_sum hord_le).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hSup_sub fun z hz _ ↦
        mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Finset.mem_filter.mp hz).2.1.1.le))
  have hSdn_le : ∑ ρ ∈ S_dn, RiemannZeta.zetaZeroOrder ρ ≤
      ∑ ρ ∈ S_up, RiemannZeta.zetaZeroOrder ρ := by
    have hmaps : ∀ ρ ∈ S_dn, conj ρ ∈ S_up := fun ρ hρ ↦ by
      obtain ⟨hρ_d, him_neg⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hρ_2T, hρ_notT⟩ := Finset.mem_sdiff.mp hρ_d
      rw [hB2, RiemannZeta.mem_zetaZerosInBox] at hρ_2T
      obtain ⟨hζ0, hre_lo, hre_hi, him_2T⟩ := hρ_2T
      have hζc : riemannZeta (conj ρ) = 0 := by rw [riemannZeta_conj, hζ0, map_zero]
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, by simp; linarith⟩
      · rw [hB2, RiemannZeta.mem_zetaZerosInBox]
        exact ⟨hζc, by simpa using hre_lo, by simpa using hre_hi, by simpa using him_2T⟩
      · intro hcT
        rw [hB1, RiemannZeta.mem_zetaZerosInBox] at hcT
        exact hρ_notT (hB1 ▸ RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ0, hre_lo, hre_hi,
          by simpa using hcT.2.2.2⟩)
    have hinj : Set.InjOn (conj : ℂ → ℂ) (S_dn : Set ℂ) :=
      fun _ _ _ _ h ↦ RingHom.injective _ h
    calc ∑ ρ ∈ S_dn, RiemannZeta.zetaZeroOrder ρ
        = ∑ ρ ∈ S_dn, RiemannZeta.zetaZeroOrder (conj ρ) :=
          Finset.sum_congr rfl fun ρ _ ↦ (zetaZeroOrder_conj ρ).symm
      _ = ∑ z ∈ S_dn.image conj, RiemannZeta.zetaZeroOrder z := (Finset.sum_image hinj).symm
      _ ≤ ∑ z ∈ S_up, RiemannZeta.zetaZeroOrder z :=
          Finset.sum_le_sum_of_subset fun z hz ↦ by
            rcases Finset.mem_image.mp hz with ⟨ρ, hρ, rfl⟩; exact hmaps ρ hρ
  have hdyad_le : RiemannZeta.zetaZeroCount σ (2 * T) - RiemannZeta.zetaZeroCount σ T ≤
      2 * ∑ ρ ∈ S_up, RiemannZeta.zetaZeroOrder ρ := by
    have hsub_box : B1 ⊆ B2 := fun ρ hρ ↦ by
      rw [hB1, RiemannZeta.mem_zetaZerosInBox] at hρ
      rw [hB2, RiemannZeta.mem_zetaZerosInBox]
      exact ⟨hρ.1, hρ.2.1, hρ.2.2.1, by linarith [hρ.2.2.2, abs_nonneg ρ.im]⟩
    have hsdiff : RiemannZeta.zetaZeroCount σ (2 * T) - RiemannZeta.zetaZeroCount σ T =
        ∑ ρ ∈ S_dyad, RiemannZeta.zetaZeroOrder ρ := by
      rw [show RiemannZeta.zetaZeroCount σ (2 * T) =
          ∑ ρ ∈ B2, RiemannZeta.zetaZeroOrder ρ by rw [hB2]; rfl,
        show RiemannZeta.zetaZeroCount σ T =
          ∑ ρ ∈ B1, RiemannZeta.zetaZeroOrder ρ by rw [hB1]; rfl]
      dsimp only [S_dyad]
      have := Finset.sum_sdiff (f := RiemannZeta.zetaZeroOrder) hsub_box
      omega
    have hunion : S_dyad = S_up ∪ S_dn := by
      ext ρ; simp only [S_up, S_dn, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h; exact (le_or_gt 0 ρ.im).imp (fun h1 ↦ ⟨h, h1⟩) (fun h2 ↦ ⟨h, h2⟩)
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint S_up S_dn :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h1 h2
    rw [hsdiff, hunion, Finset.sum_union hdisj]
    omega
  calc ((RiemannZeta.zetaZeroCount σ (2 * T) - RiemannZeta.zetaZeroCount σ T : ℕ) : ℝ) * δ
      ≤ ((2 * ∑ ρ ∈ S_up, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) * δ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdyad_le) hδ_pos.le
    _ = 2 * (((∑ ρ ∈ S_up, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) * δ) := by push_cast; ring
    _ ≤ 2 * ∑ z ∈ Z_Φ with z.re ∈ Set.Ioo (1 / 2 + δ) 5 ∧ z.im ∈ Set.Ioo T₁ T₂,
          (analyticOrderNatAt Φ z : ℝ) * (z.re - (1 / 2 + δ)) :=
        mul_le_mul_of_nonneg_left hup_sum_le zero_le_two

private lemma collar_selberg_zero_density_le {C_ms C_ld : ℝ} (hC_ms : 0 < C_ms) (hC_ld : 0 < C_ld)
    (hms : ∀ T : ℝ, Real.exp 200 ≤ T →
      ∀ δ ∈ Set.Ioo (16 / Real.log T) ((9 / 2) * Real.log (Real.log T) / Real.log T),
        ∀ T₁ ∈ Set.Icc (T - 1) T, ∀ T₂ ∈ Set.Icc (2 * T) (2 * T + 1),
          (∫ t in T₁..T₂,
            ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
              selbergMollifierPoly (T ^ (1 / 32 : ℝ)) δ
                (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2) ≤
            (T₂ - T₁) + C_ms * T * (T ^ (1 / 32 : ℝ)) ^ (-2 * δ))
    (hord : ∀ (X δ τ : ℝ), 1 ≤ X → X ≤ τ → 0 ≤ δ → 8 ≤ τ →
      ∃ T' ∈ Set.Icc (τ - 1 / 4) (τ + 1 / 4),
        (∀ x ∈ Set.Icc (1 / 2 : ℝ) 5,
          riemannZeta ((x : ℂ) + (T' : ℂ) * I) *
            selbergMollifierPoly X δ ((x : ℂ) + (T' : ℂ) * I) ≠ 0) ∧
        (∀ x ∈ Set.Icc (1 / 2 : ℝ) 5,
          ‖logDeriv (fun z ↦ riemannZeta z * selbergMollifierPoly X δ z)
            ((x : ℂ) + (T' : ℂ) * I)‖ ≤ C_ld * (Real.log τ) ^ 2))
    {T σ : ℝ} (hT : Real.exp 200 ≤ T) (hσ_hi : σ ≤ 1)
    (hcol_lo : 32 / Real.log T < σ - 1 / 2)
    (hcol_hi : σ - 1 / 2 < 9 * Real.log (Real.log T) / Real.log T) :
    ((RiemannZeta.zetaZeroCount σ (2 * T) - RiemannZeta.zetaZeroCount σ T : ℕ) : ℝ) ≤
      (C_ms / 16 + 16 * C_ld + 16) * T ^ (1 - (1 / 32 : ℝ) * (σ - 1 / 2)) * Real.log T := by
  have hT_100 : 100 ≤ T := by
    have he1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : (7.38 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
    have he4 : (54 : ℝ) < Real.exp 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have hsq : Real.exp 1 ^ 4 = (Real.exp 1 ^ 2) ^ 2 := by ring
      nlinarith
    have h8_200 : Real.exp 4 * Real.exp 4 ≤ Real.exp 200 := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by norm_num)
    nlinarith
  have hT_pos : 0 < T := by linarith
  have hT_ge1 : 1 ≤ T := by linarith
  have hlogT_ge : 200 ≤ Real.log T :=
    (Real.log_exp 200).symm.le.trans (Real.log_le_log (Real.exp_pos 200) hT)
  have hlogT_pos : 0 < Real.log T := by linarith
  set δ : ℝ := (σ - 1 / 2) / 2
  have hδ_mem : δ ∈ Set.Ioo (16 / Real.log T) ((9 / 2) * Real.log (Real.log T) / Real.log T) := by
    refine ⟨?_, ?_⟩
    · dsimp only [δ]
      have : 32 / Real.log T = 2 * (16 / Real.log T) := by ring
      linarith
    · dsimp only [δ]
      have : 9 * Real.log (Real.log T) / Real.log T =
          2 * ((9 / 2) * Real.log (Real.log T) / Real.log T) := by ring
      linarith
  have hδ_pos : 0 < δ := (by positivity : 0 < 16 / Real.log T).trans hδ_mem.1
  set X : ℝ := T ^ (1 / 32 : ℝ)
  have hX1 : 1 ≤ X := Real.one_le_rpow hT_ge1 (by norm_num)
  have hX_le_half : X ≤ T / 2 := by
    have h1 : T ^ (1 / 32 : ℝ) ≤ T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
    have h2 : T ^ (1 / 2 : ℝ) ≤ T / 2 := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    exact h1.trans h2
  obtain ⟨T₁, hT₁_sub, hbot_nz, hbot_ld⟩ :=
    hord X δ (T - 1 / 2) hX1 (by linarith) hδ_pos.le (by linarith)
  obtain ⟨T₂, hT₂_sub, htop_nz, htop_ld⟩ :=
    hord X δ (2 * T + 1 / 2) hX1 (by linarith) hδ_pos.le (by linarith)
  have hT₁_icc : T₁ ∈ Set.Icc (T - 1) T := ⟨by linarith [hT₁_sub.1], by linarith [hT₁_sub.2]⟩
  have hT₂_icc : T₂ ∈ Set.Icc (2 * T) (2 * T + 1) :=
    ⟨by linarith [hT₂_sub.1], by linarith [hT₂_sub.2]⟩
  obtain ⟨Z_Φ, hZ_Φ, hsum_lw⟩ := collar_littlewood_sum_le hC_ld hT_100 hX1 hδ_pos
    (by linarith : 1 / 2 ≤ 1 / 2 + δ) (by dsimp only [δ]; linarith : 1 / 2 + δ < 1)
    hT₁_icc hT₂_icc (hms T hT δ hδ_mem T₁ hT₁_icc T₂ hT₂_icc)
    hbot_nz hbot_ld htop_nz htop_ld
  have hcnt_lw := zetaZeroCount_dyadic_le_two_mul_littlewood (T := T) hX1 hδ_pos hσ_hi rfl
    (by linarith [hT₁_sub.2]) (by linarith [hT₂_sub.1]) hZ_Φ
  obtain ⟨K_dyad, hK_def⟩ : ∃ K_dyad : ℝ,
      K_dyad = ((RiemannZeta.zetaZeroCount σ (2 * T) -
        RiemannZeta.zetaZeroCount σ T : ℕ) : ℝ) := ⟨_, rfl⟩
  have hK_nn : 0 ≤ K_dyad := by rw [hK_def]; exact Nat.cast_nonneg _
  rw [← hK_def] at hcnt_lw ⊢
  clear hK_def hZ_Φ hbot_nz hbot_ld htop_nz htop_ld hms hord
  set S_lw : ℝ := ∑ z ∈ Z_Φ with z.re ∈ Set.Ioo (1 / 2 + δ) 5 ∧ z.im ∈ Set.Ioo T₁ T₂,
    (analyticOrderNatAt (fun w ↦ riemannZeta w * selbergMollifierPoly X δ w) z : ℝ) *
      (z.re - (1 / 2 + δ))
  have h64_K : 32 * K_dyad / Real.log T ≤
      (1 / 2 : ℝ) * C_ms * T * X ^ (-2 * δ) + 200 * C_ld * (Real.log T) ^ 2 + 52 := by
    have h1 : 32 * K_dyad / Real.log T = 2 * K_dyad * (16 / Real.log T) := by ring
    have h2 : 2 * K_dyad * (16 / Real.log T) ≤ Real.pi * (K_dyad * δ) := by
      calc 2 * K_dyad * (16 / Real.log T) = 2 * (16 / Real.log T) * K_dyad := by ring
        _ ≤ (Real.pi * δ) * K_dyad :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul Real.two_le_pi hδ_mem.1.le (by positivity) Real.pi_pos.le) hK_nn
        _ = Real.pi * (K_dyad * δ) := by ring
    have h3 : Real.pi * (K_dyad * δ) ≤ 2 * Real.pi * S_lw := by
      calc Real.pi * (K_dyad * δ) ≤ Real.pi * (2 * S_lw) :=
            mul_le_mul_of_nonneg_left hcnt_lw Real.pi_pos.le
        _ = 2 * Real.pi * S_lw := by ring
    linarith
  set E : ℝ := T ^ (1 - (1 / 32 : ℝ) * (σ - 1 / 2))
  have hTX_eq : T * X ^ (-2 * δ) = E := by
    dsimp only [X, δ, E]
    rw [← Real.rpow_mul hT_pos.le]
    symm
    rw [show 1 - (1 / 32 : ℝ) * (σ - 1 / 2) = 1 + (1 / 32 : ℝ) * (-2 * ((σ - 1 / 2) / 2)) by ring,
      Real.rpow_add hT_pos, Real.rpow_one]
  have hlog_sq_le_E : (Real.log T) ^ 2 ≤ E := by
    have hquarter : Real.log T ≤ T ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_def_of_pos hT_pos]
      have hquad := Real.quadratic_le_exp_of_nonneg
        (by positivity : 0 ≤ Real.log T * (1 / 4 : ℝ))
      nlinarith
    have hhalf : (Real.log T) ^ 2 ≤ T ^ (1 / 2 : ℝ) := by
      calc (Real.log T) ^ 2 ≤ (T ^ (1 / 4 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hlogT_pos.le hquarter 2
        _ = T ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hT_pos.le]; norm_num
    exact hhalf.trans (Real.rpow_le_rpow_of_exponent_le hT_ge1 (by dsimp only [δ] at *; linarith))
  have h1_le_E : (1 : ℝ) ≤ E := Real.one_le_rpow hT_ge1 (by dsimp only [δ] at *; linarith)
  have hmul := (div_le_iff₀ hlogT_pos).mp h64_K
  rw [mul_assoc ((1 / 2 : ℝ) * C_ms) T, hTX_eq] at hmul
  have hsum_E : (1 / 2 : ℝ) * C_ms * E + 200 * C_ld * (Real.log T) ^ 2 + 52 ≤
      ((1 / 2 : ℝ) * C_ms + 200 * C_ld + 52) * E := by
    have := mul_le_mul_of_nonneg_left hlog_sq_le_E (by positivity : 0 ≤ 200 * C_ld)
    linarith
  have hcomb : 32 * K_dyad ≤ ((1 / 2 : ℝ) * C_ms + 200 * C_ld + 52) * (E * Real.log T) := by
    calc 32 * K_dyad
        ≤ ((1 / 2 : ℝ) * C_ms * E + 200 * C_ld * (Real.log T) ^ 2 + 52) * Real.log T := hmul
      _ ≤ (((1 / 2 : ℝ) * C_ms + 200 * C_ld + 52) * E) * Real.log T :=
          mul_le_mul_of_nonneg_right hsum_E hlogT_pos.le
      _ = ((1 / 2 : ℝ) * C_ms + 200 * C_ld + 52) * (E * Real.log T) := by ring
  have hEL : 0 ≤ E * Real.log T := by positivity
  have hcoef : (1 / 2 : ℝ) * C_ms + 200 * C_ld + 52 ≤
      32 * (C_ms / 16 + 16 * C_ld + 16) := by linarith
  have h32_rhs := mul_le_mul_of_nonneg_right hcoef hEL
  linarith

/-- **Selberg's unconditional dyadic zero-density theorem** (`c = 1 / 32`):
there exist absolute constants `C > 0` and `c > 0` such that for all `T ≥ 10` and all
`σ ∈ Set.Icc (1 / 2) 1`,
`((RiemannZeta.zetaZeroCount σ (2 * T) - RiemannZeta.zetaZeroCount σ T : ℕ) : ℝ) ≤
C * T ^ (1 - c * (σ - 1 / 2)) * Real.log T`. -/
theorem exists_selberg_zero_density :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ T : ℝ, 10 ≤ T → ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 1,
        ((RiemannZeta.zetaZeroCount σ (2 * T) - RiemannZeta.zetaZeroCount σ T : ℕ) : ℝ) ≤
          C * T ^ (1 - c * (σ - 1 / 2)) * Real.log T := by
  obtain ⟨C₀, hC₀, hzero⟩ := RiemannZeta.exists_zetaZeroCount_zero_le
  obtain ⟨C_ing, hC_ing, hingham⟩ := RiemannZeta.exists_ingham_zero_density
  obtain ⟨C_ms, hC_ms, hms⟩ := exists_mollified_zeta_mean_square_le
  obtain ⟨C_ld, hC_ld, hord⟩ := exists_good_ordinate_mollifiedZeta
  let C_reg1 : ℝ := 4 * C₀ * Real.exp 4
  let C_reg2 : ℝ := 256 * C_ing
  let C_reg3 : ℝ := C_ms / 16 + 16 * C_ld + 16
  let C_zd : ℝ := C_reg1 + C_reg2 + C_reg3 + 1
  have h1_le_zd : C_reg1 ≤ C_zd := by
    dsimp only [C_zd]; linarith [show 0 ≤ C_reg2 by positivity, show 0 ≤ C_reg3 by positivity]
  have h2_le_zd : C_reg2 ≤ C_zd := by
    dsimp only [C_zd]; linarith [show 0 ≤ C_reg1 by positivity, show 0 ≤ C_reg3 by positivity]
  have h3_le_zd : C_reg3 ≤ C_zd := by
    dsimp only [C_zd]; linarith [show 0 ≤ C_reg1 by positivity, show 0 ≤ C_reg2 by positivity]
  refine ⟨C_zd, 1 / 32, by positivity, by norm_num, fun T hT σ ⟨hσ_lo, hσ_hi⟩ ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hT_ge1 : 1 ≤ T := by linarith
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have hexp1 : Real.exp 1 ≤ 10 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    exact (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) (hexp1.trans hT))
  have hlogT_pos : 0 < Real.log T := by linarith
  have hlog2T_le : Real.log (2 * T) ≤ 2 * Real.log T := by
    have h2T : 2 * T ≤ T ^ 2 := by nlinarith
    exact (Real.log_le_log (by positivity) h2T).trans_eq (by rw [Real.log_pow]; push_cast; rfl)
  set E : ℝ := T ^ (1 - (1 / 32 : ℝ) * (σ - 1 / 2))
  have hE_pos : 0 < E := Real.rpow_pos_of_pos hT_pos _
  -- Regime i: `T < Real.exp 200` or `σ - 1 / 2 ≤ 32 / Real.log T`.
  by_cases hreg1 : T < Real.exp 200 ∨ σ - 1 / 2 ≤ 32 / Real.log T
  · have hexp_lb : Real.exp (-4) ≤ T ^ (-(1 / 32 : ℝ) * (σ - 1 / 2)) := by
      rw [Real.rpow_def_of_pos hT_pos]
      refine Real.exp_le_exp.mpr ?_
      rcases hreg1 with hT_lt | hσ_sm
      · have hlog_le : Real.log T ≤ 200 :=
          (Real.log_le_log hT_pos hT_lt.le).trans_eq (Real.log_exp 200)
        have hmul : (σ - 1 / 2) * Real.log T ≤ (1 / 2) * 200 :=
          mul_le_mul (by linarith) hlog_le hlogT_pos.le (by norm_num)
        linarith
      · have hmul : (σ - 1 / 2) * Real.log T ≤ 32 := (le_div_iff₀ hlogT_pos).mp hσ_sm
        linarith
    have hT_le_E : T ≤ Real.exp 4 * E := by
      have hE_split : E = T * T ^ (-(1 / 32 : ℝ) * (σ - 1 / 2)) := by
        dsimp only [E]
        rw [show 1 - (1 / 32 : ℝ) * (σ - 1 / 2) = 1 + (-(1 / 32 : ℝ) * (σ - 1 / 2)) by ring,
          Real.rpow_add hT_pos, Real.rpow_one]
      rw [hE_split]
      calc T = T * (Real.exp 4 * Real.exp (-4)) := by
            rw [← Real.exp_add]; norm_num
        _ = Real.exp 4 * (T * Real.exp (-4)) := by ring
        _ ≤ Real.exp 4 * (T * T ^ (-(1 / 32 : ℝ) * (σ - 1 / 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_lb hT_pos.le) (by positivity)
    have hcnt_le : ((RiemannZeta.zetaZeroCount σ (2 * T) - RiemannZeta.zetaZeroCount σ T : ℕ) : ℝ) ≤
        (RiemannZeta.zetaZeroCount 0 (2 * T) : ℝ) := by
      exact_mod_cast (Nat.sub_le _ _).trans
        (RiemannZeta.zetaZeroCount_anti_left (by linarith : (0 : ℝ) ≤ σ))
    have hzero_bd := hzero (2 * T) (by linarith)
    calc ((RiemannZeta.zetaZeroCount σ (2 * T) - RiemannZeta.zetaZeroCount σ T : ℕ) : ℝ)
        ≤ C₀ * (2 * T) * Real.log (2 * T) := hcnt_le.trans hzero_bd
      _ ≤ C₀ * (2 * T) * (2 * Real.log T) :=
          mul_le_mul_of_nonneg_left hlog2T_le (by positivity)
      _ = 4 * C₀ * T * Real.log T := by ring
      _ ≤ 4 * C₀ * (Real.exp 4 * E) * Real.log T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT_le_E (by positivity))
            hlogT_pos.le
      _ = C_reg1 * E * Real.log T := by dsimp [C_reg1]; ring
      _ ≤ C_zd * E * Real.log T :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1_le_zd hE_pos.le) hlogT_pos.le
  push Not at hreg1
  obtain ⟨hT_exp, hcol_lo⟩ := hreg1
  -- Regime ii: `σ - 1 / 2 ≥ 9 * Real.log (Real.log T) / Real.log T` (Ingham's theorem).
  by_cases hreg2 : 9 * Real.log (Real.log T) / Real.log T ≤ σ - 1 / 2
  · have hing := hingham (2 * T) (by linarith) σ hσ_lo hσ_hi
    set e_ing : ℝ := 3 * (1 - σ) / (2 - σ)
    have he_nn : 0 ≤ e_ing := div_nonneg (by linarith) (by linarith)
    have he_le1 : e_ing ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have h2T_pow : (2 * T) ^ e_ing ≤ 2 * T ^ e_ing := by
      rw [Real.mul_rpow zero_le_two hT_pos.le]
      exact mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le one_le_two he_le1).trans_eq (Real.rpow_one 2))
        (by positivity)
    have he_le_sub : e_ing ≤ (1 - (1 / 32 : ℝ) * (σ - 1 / 2)) - (σ - 1 / 2) := by
      have h1 : e_ing = 1 - 2 * (σ - 1 / 2) / (2 - σ) := by
        dsimp [e_ing]; field_simp [show 2 - σ ≠ 0 by linarith]; ring
      have h2 : (4 / 3 : ℝ) * (σ - 1 / 2) ≤ 2 * (σ - 1 / 2) / (2 - σ) := by
        rw [le_div_iff₀ (by linarith : 0 < 2 - σ)]
        nlinarith
      rw [h1]; linarith
    have hTe_le : T ^ e_ing ≤ E * T ^ (-(σ - 1 / 2)) := by
      refine (Real.rpow_le_rpow_of_exponent_le hT_ge1 he_le_sub).trans_eq ?_
      dsimp only [E]
      rw [sub_eq_add_neg, Real.rpow_add hT_pos]
    have hT_neg_le : T ^ (-(σ - 1 / 2)) ≤ ((Real.log T) ^ 9)⁻¹ := by
      rw [Real.rpow_def_of_pos hT_pos]
      have hmul : 9 * Real.log (Real.log T) ≤ (σ - 1 / 2) * Real.log T :=
        (div_le_iff₀ hlogT_pos).mp hreg2
      calc Real.exp (Real.log T * -(σ - 1 / 2))
          ≤ Real.exp (-(9 * Real.log (Real.log T))) := Real.exp_le_exp.mpr (by linarith)
        _ = ((Real.log T) ^ 9)⁻¹ := by
            rw [Real.exp_neg, show (9 : ℝ) * Real.log (Real.log T) =
              ((9 : ℕ) : ℝ) * Real.log (Real.log T) by norm_num,
              Real.exp_nat_mul, Real.exp_log hlogT_pos]
    have hlog2T_7 : (Real.log (2 * T)) ^ 7 ≤ 128 * (Real.log T) ^ 7 := by
      calc (Real.log (2 * T)) ^ 7 ≤ (2 * Real.log T) ^ 7 :=
            pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog2T_le 7
        _ = 128 * (Real.log T) ^ 7 := by ring
    have hlog_crush : ((Real.log T) ^ 9)⁻¹ * (Real.log T) ^ 7 ≤ Real.log T := by
      rw [inv_mul_le_iff₀ (by positivity)]
      calc (Real.log T) ^ 7 = (Real.log T) ^ 7 * 1 := (mul_one _).symm
        _ ≤ (Real.log T) ^ 7 * (Real.log T) ^ 3 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hlogT_ge1) (by positivity)
        _ = (Real.log T) ^ 9 * Real.log T := by ring
    have hcnt_le : ((RiemannZeta.zetaZeroCount σ (2 * T) - RiemannZeta.zetaZeroCount σ T : ℕ) : ℝ) ≤
        (RiemannZeta.zetaZeroCount σ (2 * T) : ℝ) := by exact_mod_cast Nat.sub_le _ _
    calc ((RiemannZeta.zetaZeroCount σ (2 * T) - RiemannZeta.zetaZeroCount σ T : ℕ) : ℝ)
        ≤ C_ing * (2 * T) ^ e_ing * (Real.log (2 * T)) ^ 7 := hcnt_le.trans hing
      _ ≤ C_ing * (2 * (E * ((Real.log T) ^ 9)⁻¹)) * (128 * (Real.log T) ^ 7) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left
              (h2T_pow.trans (mul_le_mul_of_nonneg_left
                (hTe_le.trans (mul_le_mul_of_nonneg_left hT_neg_le hE_pos.le)) zero_le_two))
              hC_ing.le)
            hlog2T_7 (pow_nonneg (Real.log_nonneg (by linarith)) 7) (by positivity)
      _ = 256 * C_ing * E * (((Real.log T) ^ 9)⁻¹ * (Real.log T) ^ 7) := by ring
      _ ≤ C_reg2 * E * Real.log T :=
          mul_le_mul_of_nonneg_left hlog_crush (by positivity)
      _ ≤ C_zd * E * Real.log T :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2_le_zd hE_pos.le) hlogT_pos.le
  -- Regime iii: Selberg near-critical collar.
  push Not at hreg2
  exact (collar_selberg_zero_density_le hC_ms hC_ld hms hord hT_exp hσ_hi hcol_lo hreg2).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h3_le_zd hE_pos.le) hlogT_pos.le)

end PaperLib.LSeries
