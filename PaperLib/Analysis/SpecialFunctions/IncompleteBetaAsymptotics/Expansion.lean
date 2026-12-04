module

public import PaperLib.Analysis.SpecialFunctions.IncompleteBetaAsymptotics.Coefficients
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Temme Uniform Asymptotic Expansion of the Regularized Incomplete Beta Function

This module combines Binet's Stirling expansion for the Beta prefactor, the monotone change of
variables `t = temmeBetaT x₀ s`, and three real integration-by-parts steps to prove Temme's uniform
two-term and one-term asymptotic expansions of
`TauCeti.regularizedIncompleteBeta (x₀ * N) ((1 - x₀) * N) x`, together with explicit sign lemmas
for the subleading coefficient `temmeBetaC1`.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff

namespace TauCeti

/-! ### Stirling beta factor, real integration by parts, and uniform asymptotic theorems -/

private noncomputable def temmeWStar (x₀ N : ℝ) : ℝ :=
  Real.exp (Real.binetMu (x₀ * N) + Real.binetMu ((1 - x₀) * N) - Real.binetMu N)

private lemma temmeWStar_pos (x₀ N : ℝ) : 0 < temmeWStar x₀ N := Real.exp_pos _

private lemma beta_eq_temmeWStar {x₀ N : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hN : 0 < N) :
    ProbabilityTheory.beta (x₀ * N) ((1 - x₀) * N) =
      Real.sqrt (2 * Real.pi / (N * x₀ * (1 - x₀))) *
        x₀ ^ (x₀ * N) * (1 - x₀) ^ ((1 - x₀) * N) * temmeWStar x₀ N := by
  have h1x₀ : 0 < 1 - x₀ := sub_pos.mpr hx₀.2
  have ha : 0 < x₀ * N := mul_pos hx₀.1 hN
  have hb : 0 < (1 - x₀) * N := mul_pos h1x₀ hN
  have hs₂ : 0 < N * x₀ * (1 - x₀) := mul_pos (mul_pos hN hx₀.1) h1x₀
  have hsq : 0 < Real.sqrt (2 * Real.pi / (N * x₀ * (1 - x₀))) :=
    Real.sqrt_pos.mpr (div_pos (mul_pos two_pos Real.pi_pos) hs₂)
  have hr1 : 0 < x₀ ^ (x₀ * N) := Real.rpow_pos_of_pos hx₀.1 _
  have hr2 : 0 < (1 - x₀) ^ ((1 - x₀) * N) := Real.rpow_pos_of_pos h1x₀ _
  have hlog : Real.log (ProbabilityTheory.beta (x₀ * N) ((1 - x₀) * N)) =
      Real.log (Real.sqrt (2 * Real.pi / (N * x₀ * (1 - x₀))) *
        x₀ ^ (x₀ * N) * (1 - x₀) ^ ((1 - x₀) * N) * temmeWStar x₀ N) := by
    rw [ProbabilityTheory.beta, show x₀ * N + (1 - x₀) * N = N by ring,
      Real.log_div (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb)).ne'
        (Real.Gamma_pos_of_pos hN).ne',
      Real.log_mul (Real.Gamma_pos_of_pos ha).ne' (Real.Gamma_pos_of_pos hb).ne',
      Real.log_Gamma_eq_binetMu ha, Real.log_Gamma_eq_binetMu hb, Real.log_Gamma_eq_binetMu hN,
      Real.log_mul hx₀.1.ne' hN.ne', Real.log_mul h1x₀.ne' hN.ne',
      Real.log_mul (mul_pos (mul_pos hsq hr1) hr2).ne' (temmeWStar_pos x₀ N).ne',
      Real.log_mul (mul_pos hsq hr1).ne' hr2.ne', Real.log_mul hsq.ne' hr1.ne',
      Real.sqrt_eq_rpow, Real.log_rpow (div_pos (mul_pos two_pos Real.pi_pos) hs₂),
      Real.log_div (mul_pos two_pos Real.pi_pos).ne' hs₂.ne',
      Real.log_mul (mul_pos hN hx₀.1).ne' h1x₀.ne', Real.log_mul hN.ne' hx₀.1.ne',
      Real.log_rpow hx₀.1, Real.log_rpow h1x₀, temmeWStar, Real.log_exp]
    ring
  exact Real.log_injOn_pos (beta_pos ha hb)
    (mul_pos (mul_pos (mul_pos hsq hr1) hr2) (temmeWStar_pos x₀ N)) hlog

private lemma abs_exp_sub_one_add_le {y : ℝ} (hy : |y| ≤ 1 / 2) :
    |Real.exp y - (1 + y)| ≤ 2 * y ^ 2 := by
  have hy_le := abs_le.mp hy
  have hlow : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hup : Real.exp y ≤ 1 / (1 - y) := by
    rw [le_div_iff₀ (by linarith)]
    calc Real.exp y * (1 - y) ≤ Real.exp y * Real.exp (-y) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-y)]) (Real.exp_pos y).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
  calc Real.exp y - (1 + y) ≤ 1 / (1 - y) - (1 + y) := sub_le_sub_right hup _
    _ = y ^ 2 / (1 - y) := by field_simp [(by linarith : 1 - y ≠ 0)]; ring
    _ ≤ y ^ 2 / (1 / 2) := by gcongr; linarith [hy_le.2]
    _ = 2 * y ^ 2 := by ring

private lemma abs_one_div_temmeWStar_sub_le {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) :
    ∃ K > 0, ∃ N₀ > 0, ∀ x₀ ∈ Icc δ (1 - δ), ∀ N ≥ N₀,
      |1 / temmeWStar x₀ N - (1 - temmeGamma1 x₀ / N)| ≤ K / N ^ 2 := by
  have hμ (w : ℝ) (hw : 0 < w) : |Real.binetMu w - 1 / (12 * w)| ≤ 1 / (360 * w ^ 3) := by
    have hb := Real.abs_binetMu_sub_sum_le hw 1
    have hb4 : bernoulli 4 = -1 / 30 := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hb4] at hb
    norm_num at hb
    calc |Real.binetMu w - 1 / (12 * w)|
        = |Real.binetMu w - 1 / 6 / (2 * w)| := by congr 2; ring
      _ ≤ 1 / 30 / (12 * w ^ 3) := hb
      _ = 1 / (360 * w ^ 3) := by ring
  let K₁ := (2 / δ ^ 3 + 1) / 360
  let C₀ := (2 / δ + 1) / 12 + K₁
  let N₀ := max 1 (2 * C₀)
  refine ⟨2 * C₀ ^ 2 + K₁ + 1, by positivity, N₀, lt_of_lt_of_le one_pos (le_max_left _ _),
    fun x₀ hx₀ N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left 1 (2 * C₀)).trans hN
  have hN_pos : 0 < N := lt_of_lt_of_le one_pos hN1
  have hx₀' := Icc_sub_one_subset_Ioo hδ hx₀
  have h1x₀ : δ ≤ 1 - x₀ := by linarith [hx₀.2]
  have hx0_pos : 0 < x₀ := hx₀'.1
  have h1x0_pos : 0 < 1 - x₀ := sub_pos.mpr hx₀'.2
  let E := Real.binetMu (x₀ * N) + Real.binetMu ((1 - x₀) * N) - Real.binetMu N
  have hγ_eq : 1 / (12 * (x₀ * N)) + 1 / (12 * ((1 - x₀) * N)) - 1 / (12 * N) =
      temmeGamma1 x₀ / N := by
    rw [temmeGamma1_def]; field_simp [hN_pos.ne', hx0_pos.ne', h1x0_pos.ne']; ring
  have hE_diff : |E - temmeGamma1 x₀ / N| ≤ K₁ / N ^ 3 := by
    have hsplit : E - temmeGamma1 x₀ / N = (Real.binetMu (x₀ * N) - 1 / (12 * (x₀ * N))) +
        (Real.binetMu ((1 - x₀) * N) - 1 / (12 * ((1 - x₀) * N))) -
        (Real.binetMu N - 1 / (12 * N)) := by dsimp only [E]; linarith
    have h1 := hμ (x₀ * N) (mul_pos hx0_pos hN_pos)
    have h2 := hμ ((1 - x₀) * N) (mul_pos h1x0_pos hN_pos)
    have h3 := hμ N hN_pos
    have h1' : 1 / (360 * (x₀ * N) ^ 3) ≤ 1 / (360 * (δ * N) ^ 3) := by gcongr; exact hx₀.1
    have h2' : 1 / (360 * ((1 - x₀) * N) ^ 3) ≤ 1 / (360 * (δ * N) ^ 3) := by gcongr
    rw [hsplit]
    calc _ ≤ |Real.binetMu (x₀ * N) - 1 / (12 * (x₀ * N))| +
            |Real.binetMu ((1 - x₀) * N) - 1 / (12 * ((1 - x₀) * N))| +
            |Real.binetMu N - 1 / (12 * N)| :=
          (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ 1 / (360 * (δ * N) ^ 3) + 1 / (360 * (δ * N) ^ 3) + 1 / (360 * N ^ 3) := by linarith
      _ = K₁ / N ^ 3 := by dsimp only [K₁]; field_simp [hδ.ne', hN_pos.ne']; ring
  have hγ_bd : |temmeGamma1 x₀ / N| ≤ (2 / δ + 1) / (12 * N) := by
    rw [← hγ_eq]
    have ha_ge : δ * N ≤ x₀ * N := mul_le_mul_of_nonneg_right hx₀.1 hN_pos.le
    have hb_ge : δ * N ≤ (1 - x₀) * N := mul_le_mul_of_nonneg_right h1x₀ hN_pos.le
    calc _ ≤ |1 / (12 * (x₀ * N))| + |1 / (12 * ((1 - x₀) * N))| + |1 / (12 * N)| :=
          (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = 1 / (12 * (x₀ * N)) + 1 / (12 * ((1 - x₀) * N)) + 1 / (12 * N) := by
          rw [abs_of_pos (by positivity), abs_of_pos (by positivity), abs_of_pos (by positivity)]
      _ ≤ 1 / (12 * (δ * N)) + 1 / (12 * (δ * N)) + 1 / (12 * N) := by gcongr
      _ = (2 / δ + 1) / (12 * N) := by field_simp [hδ.ne', hN_pos.ne']; ring
  have hE_bd : |E| ≤ C₀ / N := by
    have hN3 : K₁ / N ^ 3 ≤ K₁ / N := by
      have : N ≤ N ^ 3 := by nlinarith [sq_nonneg N]
      gcongr
    calc |E| ≤ |E - temmeGamma1 x₀ / N| + |temmeGamma1 x₀ / N| := by
          simpa using abs_add_le (E - temmeGamma1 x₀ / N) (temmeGamma1 x₀ / N)
      _ ≤ K₁ / N + (2 / δ + 1) / (12 * N) := by linarith
      _ = C₀ / N := by dsimp only [C₀]; ring
  have hE_half : |-E| ≤ 1 / 2 := by
    rw [abs_neg]; exact hE_bd.trans ((div_le_iff₀ hN_pos).mpr (by
      linarith [(le_max_right 1 (2 * C₀)).trans hN]))
  have hK₁_le : K₁ / N ^ 3 ≤ K₁ / N ^ 2 := by
    have : N ^ 2 ≤ N ^ 3 := by nlinarith [sq_nonneg N]
    gcongr
  rw [show 1 / temmeWStar x₀ N = Real.exp (-E) by rw [temmeWStar, one_div, ← Real.exp_neg]]
  calc |Real.exp (-E) - (1 - temmeGamma1 x₀ / N)|
      = |(Real.exp (-E) - (1 + -E)) + (-(E - temmeGamma1 x₀ / N))| := by ring_nf
    _ ≤ |Real.exp (-E) - (1 + -E)| + |E - temmeGamma1 x₀ / N| :=
        (abs_add_le _ _).trans_eq (by rw [abs_neg])
    _ ≤ 2 * (-E) ^ 2 + K₁ / N ^ 3 := add_le_add (abs_exp_sub_one_add_le hE_half) hE_diff
    _ ≤ 2 * (C₀ / N) ^ 2 + K₁ / N ^ 2 := by
        rw [neg_sq]
        have hsq : E ^ 2 ≤ (C₀ / N) ^ 2 := by nlinarith [sq_abs E, abs_nonneg E, hE_bd]
        gcongr
    _ ≤ (2 * C₀ ^ 2 + K₁ + 1) / N ^ 2 := by
        rw [show 2 * (C₀ / N) ^ 2 + K₁ / N ^ 2 = (2 * C₀ ^ 2 + K₁) / N ^ 2 by ring]
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg N)

private noncomputable def temmePhi (η N : ℝ) : ℝ :=
  Real.sqrt (N / (2 * Real.pi)) * ∫ s in Iic η, Real.exp (-(1 / 2) * N * s ^ 2)

private lemma temmePhi_eq_half_erfc {N : ℝ} (hN : 0 < N) (η : ℝ) :
    temmePhi η N = (1 / 2 : ℝ) * TauCeti.Real.erfc (-η * Real.sqrt (N / 2)) := by
  have hb : 0 < N / 2 := by linarith
  have hInt : Integrable (fun s : ℝ ↦ Real.exp (-(1 / 2) * N * s ^ 2)) :=
    (integrable_exp_neg_mul_sq hb).congr (ae_of_all _ fun s ↦ by ring_nf)
  have hsplit : ∫ s in Iic η, Real.exp (-(1 / 2) * N * s ^ 2) =
      (∫ s in Iic (0 : ℝ), Real.exp (-(1 / 2) * N * s ^ 2)) +
        ∫ s in (0 : ℝ)..η, Real.exp (-(1 / 2) * N * s ^ 2) := by
    rcases le_or_gt 0 η with hη | hη
    · rw [← Iic_union_Ioc_eq_Iic hη, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hInt.integrableOn hInt.integrableOn, intervalIntegral.integral_of_le hη]
    · have h0 := setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hInt.integrableOn hInt.integrableOn (s := Iic η) (t := Ioc η 0)
      rw [Iic_union_Ioc_eq_Iic hη.le, ← intervalIntegral.integral_of_le hη.le,
        intervalIntegral.integral_symm] at h0
      linarith
  have hIic0 : ∫ s in Iic (0 : ℝ), Real.exp (-(1 / 2) * N * s ^ 2) =
      Real.sqrt (2 * Real.pi / N) / 2 := by
    have h1 := (integral_comp_neg_Ioi (0 : ℝ) fun s : ℝ ↦ Real.exp (-(N / 2) * s ^ 2)).symm
    simp_rw [neg_zero, neg_sq] at h1
    rw [show (∫ s in Iic (0 : ℝ), Real.exp (-(1 / 2) * N * s ^ 2)) =
        ∫ s in Ioi (0 : ℝ), Real.exp (-(N / 2) * s ^ 2) from
        (setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by ring_nf).trans h1,
      integral_gaussian_Ioi (N / 2), div_div_eq_mul_div, mul_comm Real.pi 2]
  have h0η : ∫ s in (0 : ℝ)..η, Real.exp (-(1 / 2) * N * s ^ 2) =
      (1 / Real.sqrt (N / 2)) * ∫ u in (0 : ℝ)..(η * Real.sqrt (N / 2)), Real.exp (-u ^ 2) := by
    have hmul := intervalIntegral.integral_comp_mul_right
      (fun u : ℝ ↦ Real.exp (-u ^ 2)) (Real.sqrt_pos.mpr hb).ne' (a := (0 : ℝ)) (b := η)
    rw [zero_mul, smul_eq_mul] at hmul
    have hcongr : ∫ s in (0 : ℝ)..η, Real.exp (-(s * Real.sqrt (N / 2)) ^ 2) =
        ∫ s in (0 : ℝ)..η, Real.exp (-(1 / 2) * N * s ^ 2) :=
      intervalIntegral.integral_congr fun s _ ↦ by rw [mul_pow, Real.sq_sqrt hb.le]; ring_nf
    rw [hcongr] at hmul; field_simp [(Real.sqrt_pos.mpr hb).ne'] at hmul ⊢; linarith
  have h1 : Real.sqrt (N / (2 * Real.pi)) * (Real.sqrt (2 * Real.pi / N) / 2) = 1 / 2 := by
    rw [← mul_div_assoc, ← Real.sqrt_mul (by positivity),
      show N / (2 * Real.pi) * (2 * Real.pi / N) = 1 by field_simp [hN.ne', Real.pi_ne_zero],
      Real.sqrt_one]
  have h2 : Real.sqrt (N / (2 * Real.pi)) * (1 / Real.sqrt (N / 2)) = 1 / Real.sqrt Real.pi := by
    rw [← div_eq_mul_one_div, ← Real.sqrt_div (by positivity),
      show N / (2 * Real.pi) / (N / 2) = Real.pi⁻¹ by field_simp [hN.ne', Real.pi_ne_zero],
      Real.sqrt_inv, one_div]
  rw [temmePhi, hsplit, hIic0, h0η, TauCeti.Real.erfc_def,
    show -η * Real.sqrt (N / 2) = -(η * Real.sqrt (N / 2)) by ring,
    TauCeti.Real.erf_neg, TauCeti.Real.erf_def, mul_add, h1, ← mul_assoc, h2]
  ring

private lemma integrable_bounded_mul_exp_sq {f : ℝ → ℝ} (hf : Continuous f) {M₀ N : ℝ}
    (hN : 0 < N) (hbd : ∀ s : ℝ, |f s| ≤ M₀ * (1 + |s|)) :
    Integrable (fun s : ℝ ↦ Real.exp (-(1 / 2) * N * s ^ 2) * f s) := by
  have hb : 0 < N / 2 := by linarith
  have hmaj := ((integrable_exp_neg_mul_sq hb).add
    (integrable_mul_exp_neg_mul_sq hb).abs).const_mul |M₀|
  refine hmaj.mono' ((by fun_prop : Continuous fun s : ℝ ↦
      Real.exp (-(1 / 2) * N * s ^ 2) * f s).aestronglyMeasurable) (ae_of_all _ fun s ↦ ?_)
  have hle : M₀ * (1 + |s|) ≤ |M₀| * (1 + |s|) :=
    mul_le_mul_of_nonneg_right (le_abs_self M₀) (by positivity)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
    abs_of_pos (Real.exp_pos _), show -(1 / 2 : ℝ) * N * s ^ 2 = -(N / 2) * s ^ 2 by ring]
  calc Real.exp (-(N / 2) * s ^ 2) * |f s|
      ≤ Real.exp (-(N / 2) * s ^ 2) * (|M₀| * (1 + |s|)) :=
        mul_le_mul_of_nonneg_left ((hbd s).trans hle) (Real.exp_pos _).le
    _ = |M₀| * (Real.exp (-(N / 2) * s ^ 2) + |s| * Real.exp (-(N / 2) * s ^ 2)) := by ring

private noncomputable def temmeFk (f : ℝ × ℝ → ℝ) (x₀ η N : ℝ) : ℝ :=
  Real.sqrt (N / (2 * Real.pi)) * ∫ s in Iic η, Real.exp (-(1 / 2) * N * s ^ 2) * f (x₀, s)

private noncomputable def temmeWk (f : ℝ × ℝ → ℝ) (x₀ N : ℝ) : ℝ :=
  Real.sqrt (N / (2 * Real.pi)) * ∫ s : ℝ, Real.exp (-(1 / 2) * N * s ^ 2) * f (x₀, s)

private lemma temme_gaussian_norm {N : ℝ} (hN : 0 < N) :
    Real.sqrt (N / (2 * Real.pi)) * ∫ s : ℝ, Real.exp (-(1 / 2) * N * s ^ 2) = 1 := by
  have hg : ∫ s : ℝ, Real.exp (-(1 / 2) * N * s ^ 2) = Real.sqrt (2 * Real.pi / N) := by
    have := integral_gaussian (N / 2)
    rw [show (∫ x : ℝ, Real.exp (-(N / 2) * x ^ 2)) =
        ∫ s : ℝ, Real.exp (-(1 / 2) * N * s ^ 2) from
        integral_congr_ae (ae_of_all _ fun s ↦ by ring_nf)] at this
    simpa [div_div_eq_mul_div, mul_comm Real.pi 2] using this
  rw [hg, ← Real.sqrt_mul (by positivity),
    show N / (2 * Real.pi) * (2 * Real.pi / N) = 1 by field_simp [hN.ne', Real.pi_ne_zero],
    Real.sqrt_one]

private lemma temme_ibp_step {f g f' : ℝ × ℝ → ℝ} {x₀ η N M : ℝ} (hN : 0 < N)
    (hdiv : ∀ s : ℝ, s * g (x₀, s) = f (x₀, s) - f (x₀, 0))
    (hder : ∀ s : ℝ, HasDerivAt (fun y : ℝ ↦ g (x₀, y)) (f' (x₀, s)) s)
    (hf'c : Continuous (fun s : ℝ ↦ f' (x₀, s)))
    (hgb : ∀ s : ℝ, |g (x₀, s)| ≤ M) (hf'b : ∀ s : ℝ, |f' (x₀, s)| ≤ M) :
    temmeFk f x₀ η N - temmeWk f x₀ N * temmePhi η N =
      -(1 / Real.sqrt (2 * Real.pi * N)) * Real.exp (-(1 / 2) * η ^ 2 * N) * g (x₀, η) +
        (1 / N) * (temmeFk f' x₀ η N - temmeWk f' x₀ N * temmePhi η N) := by
  have hb : 0 < N / 2 := by linarith
  have hM : 0 ≤ M := (abs_nonneg _).trans (hgb 0)
  let u : ℝ → ℝ := fun s ↦ -Real.exp (-(1 / 2) * N * s ^ 2) / N
  let u' : ℝ → ℝ := fun s ↦ s * Real.exp (-(1 / 2) * N * s ^ 2)
  let v : ℝ → ℝ := fun s ↦ g (x₀, s)
  let v' : ℝ → ℝ := fun s ↦ f' (x₀, s)
  have hu : ∀ s : ℝ, HasDerivAt u (u' s) s := fun s ↦
    (((hasDerivAt_pow 2 s).const_mul (-(1 / 2 : ℝ) * N)).exp.neg.div_const N).congr_deriv
      (by dsimp only [u']; field_simp [hN.ne']; ring)
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun s ↦ (hder s).continuousAt
  have huv'_int : Integrable (u * v') :=
    ((integrable_bounded_mul_exp_sq hf'c hN (M₀ := M) fun s ↦
      (hf'b s).trans (le_mul_of_one_le_right hM (by linarith [abs_nonneg s]))).const_mul
      (-1 / N)).congr (ae_of_all _ fun s ↦ by dsimp only [Pi.mul_apply, u, v']; ring)
  have hu'v_int : Integrable (u' * v) := by
    refine ((integrable_mul_exp_neg_mul_sq hb).abs.const_mul M).mono'
      ((by fun_prop : Continuous (u' * v)).aestronglyMeasurable) (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_mul, abs_of_pos (Real.exp_pos _),
      show -(1 / 2 : ℝ) * N * s ^ 2 = -(N / 2) * s ^ 2 by ring, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hgb s) (by positivity)
  have huv_int : Integrable (u * v) :=
    ((integrable_bounded_mul_exp_sq hvc hN (M₀ := M) fun s ↦
      (hgb s).trans (le_mul_of_one_le_right hM (by linarith [abs_nonneg s]))).const_mul
      (-1 / N)).congr (ae_of_all _ fun s ↦ by dsimp only [Pi.mul_apply, u, v]; ring)
  have huv_bot : Tendsto (u * v) atBot (𝓝 0) := by
    have hsq : Tendsto (fun s : ℝ ↦ s ^ 2) atBot atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop).congr fun s ↦ by simp
    have hlim : Tendsto (fun s : ℝ ↦ (M / N) * Real.exp (-(N / 2) * s ^ 2)) atBot (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (hsq.const_mul_atTop_of_neg (neg_lt_zero.mpr hb))).const_mul (M / N)
    refine squeeze_zero_norm (fun s ↦ ?_) hlim
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]; dsimp only [u, v]
    rw [abs_div, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos hN,
      show -(1 / 2 : ℝ) * N * s ^ 2 = -(N / 2) * s ^ 2 by ring]
    calc Real.exp (-(N / 2) * s ^ 2) / N * |g (x₀, s)|
        ≤ Real.exp (-(N / 2) * s ^ 2) / N * M := by gcongr; exact hgb s
      _ = M / N * Real.exp (-(N / 2) * s ^ 2) := by ring
  have huv_lim : Tendsto (u * v) (𝓝[<] η) (𝓝 (u η * v η)) :=
    (((by fun_prop : Continuous u).mul hvc).continuousAt (x := η)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hIBP_Iic := MeasureTheory.integral_Iic_mul_deriv_eq_deriv_mul (a := η)
    (fun s _ ↦ hu s) (fun s _ ↦ hder s) huv'_int.integrableOn hu'v_int.integrableOn
    huv_lim huv_bot
  have hIBP_full := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun s _ ↦ hu s) (fun s _ ↦ hder s) huv'_int hu'v_int huv_int
  have hG_int : Integrable (fun s : ℝ ↦ Real.exp (-(1 / 2) * N * s ^ 2)) :=
    (integrable_exp_neg_mul_sq hb).congr (ae_of_all _ fun s ↦ by ring_nf)
  have hu'v_int' : Integrable (fun s : ℝ ↦ u' s * v s) := hu'v_int
  have hpt : ∀ s : ℝ, Real.exp (-(1 / 2) * N * s ^ 2) * f (x₀, s) =
      f (x₀, 0) * Real.exp (-(1 / 2) * N * s ^ 2) + u' s * v s := fun s ↦ by
    have hs := hdiv s; dsimp only [u', v]
    linear_combination -Real.exp (-(1 / 2) * N * s ^ 2) * hs
  have hF_Iic : ∫ s in Iic η, Real.exp (-(1 / 2) * N * s ^ 2) * f (x₀, s) =
      f (x₀, 0) * (∫ s in Iic η, Real.exp (-(1 / 2) * N * s ^ 2)) + ∫ s in Iic η, u' s * v s := by
    rw [setIntegral_congr_fun measurableSet_Iic fun s _ ↦ hpt s,
      integral_add (hG_int.integrableOn.const_mul _) hu'v_int'.integrableOn, integral_const_mul]
  have hF_full : ∫ s : ℝ, Real.exp (-(1 / 2) * N * s ^ 2) * f (x₀, s) =
      f (x₀, 0) * (∫ s : ℝ, Real.exp (-(1 / 2) * N * s ^ 2)) + ∫ s : ℝ, u' s * v s := by
    rw [integral_congr_ae (ae_of_all _ hpt),
      integral_add (hG_int.const_mul _) hu'v_int', integral_const_mul]
  have hIic_u : ∫ s in Iic η, u s * v' s =
      -(1 / N) * ∫ s in Iic η, Real.exp (-(1 / 2) * N * s ^ 2) * f' (x₀, s) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by dsimp only [u, v']; ring
  have hfull_u : ∫ s : ℝ, u s * v' s =
      -(1 / N) * ∫ s : ℝ, Real.exp (-(1 / 2) * N * s ^ 2) * f' (x₀, s) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun s ↦ by dsimp only [u, v']; ring)
  have hsqrt_div : Real.sqrt (N / (2 * Real.pi)) / N = 1 / Real.sqrt (2 * Real.pi * N) := by
    nth_rw 2 [← Real.sqrt_sq hN.le]
    rw [← Real.sqrt_div (by positivity), div_div,
      show N / (2 * Real.pi * N ^ 2) = 1 / (2 * Real.pi * N) by
        field_simp [hN.ne', Real.pi_ne_zero],
      Real.sqrt_div zero_le_one, Real.sqrt_one]
  dsimp only [temmeFk, temmeWk, temmePhi]
  rw [hF_Iic, hF_full, mul_add, mul_add,
    show Real.sqrt (N / (2 * Real.pi)) * (f (x₀, 0) * ∫ s : ℝ, Real.exp (-(1 / 2) * N * s ^ 2)) =
      f (x₀, 0) by rw [mul_left_comm, temme_gaussian_norm hN, mul_one]]
  change ∫ s in Iic η, u s * v' s = u η * v η - 0 - ∫ s in Iic η, u' s * v s at hIBP_Iic
  change ∫ s : ℝ, u s * v' s = -∫ s : ℝ, u' s * v s at hIBP_full
  have h1 : Real.sqrt (N / (2 * Real.pi)) * ∫ s in Iic η, u' s * v s =
      Real.sqrt (N / (2 * Real.pi)) * (u η * v η) -
        Real.sqrt (N / (2 * Real.pi)) * ∫ s in Iic η, u s * v' s := by
    linear_combination Real.sqrt (N / (2 * Real.pi)) * hIBP_Iic
  have h2 : Real.sqrt (N / (2 * Real.pi)) * ∫ s : ℝ, u' s * v s =
      -Real.sqrt (N / (2 * Real.pi)) * ∫ s : ℝ, u s * v' s := by
    linear_combination Real.sqrt (N / (2 * Real.pi)) * hIBP_full
  rw [h1, h2, hIic_u, hfull_u]
  dsimp only [u, v]
  rw [show -(1 / 2 : ℝ) * N * η ^ 2 = -(1 / 2) * η ^ 2 * N by ring,
    show Real.sqrt (N / (2 * Real.pi)) * (-Real.exp (-(1 / 2) * η ^ 2 * N) / N * g (x₀, η)) =
      -(Real.sqrt (N / (2 * Real.pi)) / N) * Real.exp (-(1 / 2) * η ^ 2 * N) * g (x₀, η) by ring,
    hsqrt_div]
  ring

private lemma temme_change_of_vars {x x₀ N : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hN : 0 < N) :
    temmeWStar x₀ N * regularizedIncompleteBeta (x₀ * N) ((1 - x₀) * N) x =
      temmeFk temmeF0 x₀ (temmeBetaEta x x₀) N ∧ temmeWStar x₀ N = temmeWk temmeF0 x₀ N := by
  have hx0 : 0 < x₀ := hx₀.1
  have h1x0 : 0 < 1 - x₀ := sub_pos.mpr hx₀.2
  have ha : 0 < x₀ * N := mul_pos hx0 hN
  have hb : 0 < (1 - x₀) * N := mul_pos h1x0 hN
  have hβ_pos : 0 < ProbabilityTheory.beta (x₀ * N) ((1 - x₀) * N) := beta_pos ha hb
  have hs₂_pos : 0 < x₀ * (1 - x₀) := mul_pos hx0 h1x0
  have hσ_pos : 0 < Real.sqrt (x₀ * (1 - x₀)) := Real.sqrt_pos.mpr hs₂_pos
  have hid (s : ℝ) :
      |temmeBetaT x₀ s * (1 - temmeBetaT x₀ s) * Real.sqrt (temmeJ (temmeBetaT x₀ s) x₀)| •
        (temmeBetaT x₀ s ^ (x₀ * N - 1) * (1 - temmeBetaT x₀ s) ^ ((1 - x₀) * N - 1)) =
      (ProbabilityTheory.beta (x₀ * N) ((1 - x₀) * N) / temmeWStar x₀ N) *
        (Real.sqrt (N / (2 * Real.pi)) * (Real.exp (-(1 / 2) * N * s ^ 2) * temmeF0 (x₀, s))) := by
    set t := temmeBetaT x₀ s
    have ht := temmeBetaT_mem_Ioo hx₀ s
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hder_pos := mul_pos (mul_pos ht.1 h1t) (Real.sqrt_pos.mpr (temmeJ_pos ht hx₀))
    have hexp : t ^ (x₀ * N) * (1 - t) ^ ((1 - x₀) * N) =
        x₀ ^ (x₀ * N) * (1 - x₀) ^ ((1 - x₀) * N) * Real.exp (-(1 / 2) * N * s ^ 2) := by
      have hη := neg_half_mul_temmeBetaEta_sq ht hx₀
      rw [temmeBetaEta_temmeBetaT hx₀ s, Real.log_div ht.1.ne' hx0.ne',
        Real.log_div h1t.ne' h1x0.ne'] at hη
      have hlog : Real.log (t ^ (x₀ * N) * (1 - t) ^ ((1 - x₀) * N)) =
          Real.log (x₀ ^ (x₀ * N) * (1 - x₀) ^ ((1 - x₀) * N) *
            Real.exp (-(1 / 2) * N * s ^ 2)) := by
        rw [Real.log_mul (Real.rpow_pos_of_pos ht.1 _).ne' (Real.rpow_pos_of_pos h1t _).ne',
          Real.log_mul (mul_pos (Real.rpow_pos_of_pos hx0 _)
            (Real.rpow_pos_of_pos h1x0 _)).ne' (Real.exp_pos _).ne',
          Real.log_mul (Real.rpow_pos_of_pos hx0 _).ne'
            (Real.rpow_pos_of_pos h1x0 _).ne',
          Real.log_rpow ht.1, Real.log_rpow h1t, Real.log_rpow hx0,
          Real.log_rpow h1x0, Real.log_exp]
        have hηN := congrArg (· * N) hη; linarith
      exact Real.log_injOn_pos
        (mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.rpow_pos_of_pos h1t _))
        (mul_pos (mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.rpow_pos_of_pos h1x0 _))
          (Real.exp_pos _)) hlog
    have hrpow : (t * (1 - t)) * (t ^ (x₀ * N - 1) * (1 - t) ^ ((1 - x₀) * N - 1)) =
        t ^ (x₀ * N) * (1 - t) ^ ((1 - x₀) * N) := by
      have ht1 : t * t ^ (x₀ * N - 1) = t ^ (x₀ * N) := by
        nth_rw 1 [← Real.rpow_one t]
        rw [← Real.rpow_add ht.1, add_sub_cancel]
      have ht2 : (1 - t) * (1 - t) ^ ((1 - x₀) * N - 1) = (1 - t) ^ ((1 - x₀) * N) := by
        nth_rw 1 [← Real.rpow_one (1 - t)]
        rw [← Real.rpow_add h1t, add_sub_cancel]
      calc _ = (t * t ^ (x₀ * N - 1)) * ((1 - t) * (1 - t) ^ ((1 - x₀) * N - 1)) := by ring
        _ = _ := by rw [ht1, ht2]
    have hF0_eq : Real.sqrt (temmeJ t x₀) = temmeF0 (x₀, s) / Real.sqrt (x₀ * (1 - x₀)) := by
      rw [temmeF0_def, Real.sqrt_mul hs₂_pos.le]; change _ = _ * Real.sqrt (temmeJ t x₀) / _
      field_simp [hσ_pos.ne']
    have hsqrt_const : Real.sqrt (2 * Real.pi / (N * x₀ * (1 - x₀))) / Real.sqrt (x₀ * (1 - x₀)) *
        Real.sqrt (N / (2 * Real.pi)) = 1 / (x₀ * (1 - x₀)) := by
      rw [← Real.sqrt_div (by positivity), ← Real.sqrt_mul (by positivity),
        show 2 * Real.pi / (N * x₀ * (1 - x₀)) / (x₀ * (1 - x₀)) * (N / (2 * Real.pi)) =
          1 / (x₀ * (1 - x₀)) ^ 2 by field_simp [hN.ne', Real.pi_ne_zero, hs₂_pos.ne'],
        Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hs₂_pos.le]
    rw [smul_eq_mul, abs_of_pos hder_pos,
      show t * (1 - t) * Real.sqrt (temmeJ t x₀) *
          (t ^ (x₀ * N - 1) * (1 - t) ^ ((1 - x₀) * N - 1)) =
        ((t * (1 - t)) * (t ^ (x₀ * N - 1) * (1 - t) ^ ((1 - x₀) * N - 1))) *
          Real.sqrt (temmeJ t x₀) by ring,
      hrpow, hexp, beta_eq_temmeWStar hx₀ hN, hF0_eq]
    have h1 : (Real.sqrt (2 * Real.pi / (N * x₀ * (1 - x₀))) * x₀ ^ (x₀ * N) *
        (1 - x₀) ^ ((1 - x₀) * N) * temmeWStar x₀ N / temmeWStar x₀ N) *
        (Real.sqrt (N / (2 * Real.pi)) * (Real.exp (-(1 / 2) * N * s ^ 2) * temmeF0 (x₀, s))) =
        (Real.sqrt (2 * Real.pi / (N * x₀ * (1 - x₀))) / Real.sqrt (x₀ * (1 - x₀)) *
          Real.sqrt (N / (2 * Real.pi))) * Real.sqrt (x₀ * (1 - x₀)) *
          (x₀ ^ (x₀ * N) * (1 - x₀) ^ ((1 - x₀) * N) * Real.exp (-(1 / 2) * N * s ^ 2) *
            temmeF0 (x₀, s)) := by
      rw [mul_div_cancel_right₀ _ (temmeWStar_pos x₀ N).ne']; field_simp [hσ_pos.ne']
    rw [h1, hsqrt_const, show 1 / (x₀ * (1 - x₀)) * Real.sqrt (x₀ * (1 - x₀)) =
        1 / Real.sqrt (x₀ * (1 - x₀)) by
        nth_rw 1 [← Real.sq_sqrt hs₂_pos.le]; field_simp [hσ_pos.ne']]
    ring
  have hcov_x : ∫ t in Ioc (0 : ℝ) x, t ^ (x₀ * N - 1) * (1 - t) ^ ((1 - x₀) * N - 1) =
      (ProbabilityTheory.beta (x₀ * N) ((1 - x₀) * N) / temmeWStar x₀ N) *
        temmeFk temmeF0 x₀ (temmeBetaEta x x₀) N := by
    rw [← image_temmeBetaT_Iic hx hx₀, integral_image_eq_integral_abs_deriv_smul measurableSet_Iic
      (fun s _ ↦ (hasDerivAt_temmeBetaT hx₀ s).hasDerivWithinAt)
      (strictMono_temmeBetaT hx₀).injective.injOn]
    simp_rw [hid, integral_const_mul, temmeFk]
  have hcov_all : ∫ t in Ioo (0 : ℝ) 1, t ^ (x₀ * N - 1) * (1 - t) ^ ((1 - x₀) * N - 1) =
      (ProbabilityTheory.beta (x₀ * N) ((1 - x₀) * N) / temmeWStar x₀ N) *
        temmeWk temmeF0 x₀ N := by
    rw [← image_temmeBetaT_univ hx₀, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun s _ ↦ (hasDerivAt_temmeBetaT hx₀ s).hasDerivWithinAt)
      (strictMono_temmeBetaT hx₀).injective.injOn]
    simp_rw [hid, MeasureTheory.Measure.restrict_univ, integral_const_mul, temmeWk]
  have hreg : regularizedIncompleteBeta (x₀ * N) ((1 - x₀) * N) x =
      (∫ t in Ioc (0 : ℝ) x, t ^ (x₀ * N - 1) * (1 - t) ^ ((1 - x₀) * N - 1)) /
        ProbabilityTheory.beta (x₀ * N) ((1 - x₀) * N) := by
    rw [TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha hb ⟨hx.1.le, hx.2.le⟩,
      intervalIntegral.integral_of_le hx.1.le]
  have hbeta : ProbabilityTheory.beta (x₀ * N) ((1 - x₀) * N) =
      ∫ t in Ioo (0 : ℝ) 1, t ^ (x₀ * N - 1) * (1 - t) ^ ((1 - x₀) * N - 1) := by
    rw [← TauCeti.integral_rpow_mul_one_sub_rpow ha hb,
      intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  constructor
  · rw [hreg, hcov_x]
    set B := ProbabilityTheory.beta (x₀ * N) ((1 - x₀) * N)
    set W := temmeWStar x₀ N
    have hB : B ≠ 0 := hβ_pos.ne'
    have hW : W ≠ 0 := (temmeWStar_pos x₀ N).ne'
    field_simp
  · rw [hcov_all] at hbeta
    have hmul : ProbabilityTheory.beta (x₀ * N) ((1 - x₀) * N) * temmeWStar x₀ N =
        ProbabilityTheory.beta (x₀ * N) ((1 - x₀) * N) * temmeWk temmeF0 x₀ N := by
      calc ProbabilityTheory.beta (x₀ * N) ((1 - x₀) * N) * temmeWStar x₀ N
          = (ProbabilityTheory.beta (x₀ * N) ((1 - x₀) * N) / temmeWStar x₀ N *
              temmeWk temmeF0 x₀ N) * temmeWStar x₀ N := by rw [← hbeta]
        _ = ProbabilityTheory.beta (x₀ * N) ((1 - x₀) * N) * temmeWk temmeF0 x₀ N := by
              rw [mul_right_comm, div_mul_cancel₀ _ (temmeWStar_pos x₀ N).ne']
    exact mul_left_cancel₀ hβ_pos.ne' hmul

private lemma temme_tail_bound {f : ℝ × ℝ → ℝ} {x₀ η N M : ℝ} (hN : 0 < N)
    (hfc : Continuous (fun s : ℝ ↦ f (x₀, s))) (hfb : ∀ s : ℝ, |f (x₀, s)| ≤ M) :
    |temmeFk f x₀ η N - temmeWk f x₀ N * temmePhi η N| ≤ M * Real.exp (-(1 / 2) * η ^ 2 * N) := by
  have hb : 0 < N / 2 := by linarith
  have hM : 0 ≤ M := (abs_nonneg _).trans (hfb 0)
  have hG_int : Integrable (fun s : ℝ ↦ Real.exp (-(1 / 2) * N * s ^ 2)) :=
    (integrable_exp_neg_mul_sq hb).congr (ae_of_all _ fun s ↦ by ring_nf)
  have hF_int : Integrable (fun s : ℝ ↦ Real.exp (-(1 / 2) * N * s ^ 2) * f (x₀, s)) :=
    integrable_bounded_mul_exp_sq hfc hN (M₀ := M)
      fun s ↦ (hfb s).trans (le_mul_of_one_le_right hM (by linarith [abs_nonneg s]))
  have hG_full := temme_gaussian_norm hN
  have hPhi_nn : 0 ≤ temmePhi η N := mul_nonneg (Real.sqrt_nonneg _)
    (setIntegral_nonneg measurableSet_Iic fun _ _ ↦ (Real.exp_pos _).le)
  have hset_bd (S : Set ℝ) (hS : MeasurableSet S) :
      |Real.sqrt (N / (2 * Real.pi)) * ∫ s in S, Real.exp (-(1 / 2) * N * s ^ 2) * f (x₀, s)| ≤
        M * (Real.sqrt (N / (2 * Real.pi)) * ∫ s in S, Real.exp (-(1 / 2) * N * s ^ 2)) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.norm_eq_abs]
    calc _ ≤ Real.sqrt (N / (2 * Real.pi)) *
            ∫ s in S, ‖Real.exp (-(1 / 2) * N * s ^ 2) * f (x₀, s)‖ := by
          gcongr; exact norm_integral_le_integral_norm _
      _ ≤ Real.sqrt (N / (2 * Real.pi)) * ∫ s in S, M * Real.exp (-(1 / 2) * N * s ^ 2) := by
          refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hF_int.norm.integrableOn
            (hG_int.const_mul M).integrableOn hS fun s _ ↦ ?_) (Real.sqrt_nonneg _)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm M]
          exact mul_le_mul_of_nonneg_left (hfb s) (Real.exp_pos _).le
      _ = _ := by rw [integral_const_mul]; ring
  have hW_bd : |temmeWk f x₀ N| ≤ M := by
    have h := hset_bd univ MeasurableSet.univ
    rw [MeasureTheory.Measure.restrict_univ, hG_full, mul_one] at h
    exact h
  have hshift_Iic {η' : ℝ} (hη' : η' ≤ 0) :
      Real.sqrt (N / (2 * Real.pi)) * ∫ s in Iic η', Real.exp (-(1 / 2) * N * s ^ 2) ≤
        Real.exp (-(1 / 2) * η' ^ 2 * N) / 2 := by
    have hle : ∀ s ∈ Iic η', Real.exp (-(1 / 2) * N * s ^ 2) ≤
        Real.exp (-(1 / 2) * η' ^ 2 * N) * Real.exp (-(1 / 2) * N * (s - η') ^ 2) := fun s hs ↦ by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have : s ^ 2 ≥ η' ^ 2 + (s - η') ^ 2 := by nlinarith [hs.out]
      nlinarith
    have hmono := setIntegral_mono_on hG_int.integrableOn
      (((hG_int.comp_sub_right η').const_mul _).integrableOn) measurableSet_Iic hle
    have h1 : ∫ s in Iic η', Real.exp (-(1 / 2) * N * (s - η') ^ 2) =
        ∫ u in Iic (0 : ℝ), Real.exp (-(1 / 2) * N * u ^ 2) := by
      have hA : MeasurableEmbedding (fun s : ℝ ↦ s + -η') :=
        (Homeomorph.addRight (-η')).measurableEmbedding
      have hm := hA.setIntegral_map (μ := volume)
        (fun u : ℝ ↦ Real.exp (-(1 / 2) * N * u ^ 2)) (Iic 0)
      rw [map_add_right_eq_self] at hm
      have hpre : (fun s : ℝ ↦ s + -η') ⁻¹' Iic 0 = Iic η' := by
        ext s; simp [← sub_eq_add_neg]
      rw [hpre] at hm
      simpa only [← sub_eq_add_neg] using hm.symm
    have h2 := (integral_comp_neg_Ioi (0 : ℝ) fun u : ℝ ↦ Real.exp (-(N / 2) * u ^ 2)).symm
    simp_rw [neg_zero, neg_sq] at h2
    have hval : ∫ s in Iic η', Real.exp (-(1 / 2) * N * (s - η') ^ 2) =
        Real.sqrt (2 * Real.pi / N) / 2 := by
      rw [h1, show (∫ u in Iic (0 : ℝ), Real.exp (-(1 / 2) * N * u ^ 2)) =
          ∫ u in Ioi (0 : ℝ), Real.exp (-(N / 2) * u ^ 2) from
          (setIntegral_congr_fun measurableSet_Iic fun _ _ ↦ by ring_nf).trans h2,
        integral_gaussian_Ioi (N / 2), div_div_eq_mul_div, mul_comm Real.pi 2]
    rw [integral_const_mul, hval] at hmono
    calc _ ≤ Real.sqrt (N / (2 * Real.pi)) *
            (Real.exp (-(1 / 2) * η' ^ 2 * N) * (Real.sqrt (2 * Real.pi / N) / 2)) := by gcongr
      _ = Real.exp (-(1 / 2) * η' ^ 2 * N) *
            (Real.sqrt (N / (2 * Real.pi)) * Real.sqrt (2 * Real.pi / N) / 2) := by ring
      _ = Real.exp (-(1 / 2) * η' ^ 2 * N) / 2 := by
          rw [← Real.sqrt_mul (by positivity),
            show N / (2 * Real.pi) * (2 * Real.pi / N) = 1 by field_simp [hN.ne', Real.pi_ne_zero],
            Real.sqrt_one]; ring
  rcases le_or_gt η 0 with hη | hη
  · have hPhi_tail : temmePhi η N ≤ Real.exp (-(1 / 2) * η ^ 2 * N) / 2 := hshift_Iic hη
    have hF_bd := (hset_bd (Iic η) measurableSet_Iic).trans
      (mul_le_mul_of_nonneg_left hPhi_tail hM)
    calc |temmeFk f x₀ η N - temmeWk f x₀ N * temmePhi η N|
        ≤ |temmeFk f x₀ η N| + |temmeWk f x₀ N| * temmePhi η N :=
          (abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hPhi_nn])
      _ ≤ M * (Real.exp (-(1 / 2) * η ^ 2 * N) / 2) +
            M * (Real.exp (-(1 / 2) * η ^ 2 * N) / 2) :=
          add_le_add hF_bd (mul_le_mul hW_bd hPhi_tail hPhi_nn hM)
      _ = M * Real.exp (-(1 / 2) * η ^ 2 * N) := by ring
  · have hF_split : temmeFk f x₀ η N - temmeWk f x₀ N =
        -(Real.sqrt (N / (2 * Real.pi)) *
          ∫ s in Ioi η, Real.exp (-(1 / 2) * N * s ^ 2) * f (x₀, s)) := by
      have hun := setIntegral_union (s := Iic η) (t := Ioi η) (Iic_disjoint_Ioi le_rfl)
        measurableSet_Ioi hF_int.integrableOn hF_int.integrableOn
      rw [Iic_union_Ioi, MeasureTheory.Measure.restrict_univ] at hun
      dsimp only [temmeFk, temmeWk]; rw [hun]; ring
    have hPhi_split : 1 - temmePhi η N =
        Real.sqrt (N / (2 * Real.pi)) * ∫ s in Ioi η, Real.exp (-(1 / 2) * N * s ^ 2) := by
      have hun := setIntegral_union (s := Iic η) (t := Ioi η) (Iic_disjoint_Ioi le_rfl)
        measurableSet_Ioi hG_int.integrableOn hG_int.integrableOn
      rw [Iic_union_Ioi, MeasureTheory.Measure.restrict_univ] at hun
      dsimp only [temmePhi]; nth_rw 1 [← hG_full]; rw [hun]; ring
    have hneg_tail : Real.sqrt (N / (2 * Real.pi)) * ∫ s in Ioi η, Real.exp (-(1 / 2) * N * s ^ 2) ≤
        Real.exp (-(1 / 2) * η ^ 2 * N) / 2 := by
      have hcomp := integral_comp_neg_Ioi η fun u : ℝ ↦ Real.exp (-(1 / 2) * N * u ^ 2)
      simp_rw [neg_sq] at hcomp; rw [hcomp]; simpa [neg_sq] using hshift_Iic (by linarith : -η ≤ 0)
    have hIoi_bd :=
      (hset_bd (Ioi η) measurableSet_Ioi).trans (mul_le_mul_of_nonneg_left hneg_tail hM)
    rw [show temmeFk f x₀ η N - temmeWk f x₀ N * temmePhi η N =
        temmeWk f x₀ N * (1 - temmePhi η N) + (temmeFk f x₀ η N - temmeWk f x₀ N) by ring,
      hPhi_split, hF_split]
    calc _ ≤ |temmeWk f x₀ N| * |Real.sqrt (N / (2 * Real.pi)) *
              ∫ s in Ioi η, Real.exp (-(1 / 2) * N * s ^ 2)| +
            |Real.sqrt (N / (2 * Real.pi)) *
              ∫ s in Ioi η, Real.exp (-(1 / 2) * N * s ^ 2) * f (x₀, s)| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_neg])
      _ ≤ M * (Real.exp (-(1 / 2) * η ^ 2 * N) / 2) +
            M * (Real.exp (-(1 / 2) * η ^ 2 * N) / 2) := by
          gcongr; rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
            (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le))]
          exact hneg_tail
      _ = M * Real.exp (-(1 / 2) * η ^ 2 * N) := by ring

/-- **Temme's uniform two-term asymptotic expansion** of
`TauCeti.regularizedIncompleteBeta (x₀ * N) ((1 - x₀) * N) x` for `x ∈ (0, 1)` and
`x₀ ∈ [δ, 1 - δ]` (`0 < δ < 1 / 2`), with explicit uniform `O_δ(1 / N ^ 2)` remainder and sign
`+1` on `temmeBetaC1 x x₀ / N`. -/
public theorem exists_abs_regularizedIncompleteBeta_sub_temme_two_term_le {δ : ℝ} (hδ : 0 < δ)
    (hδ2 : δ < 1 / 2) :
    ∃ C > 0, ∃ N₀ > 0, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ x₀ ∈ Icc δ (1 - δ), ∀ N ≥ N₀,
      |regularizedIncompleteBeta (x₀ * N) ((1 - x₀) * N) x -
        ((1 / 2 : ℝ) * TauCeti.Real.erfc (-temmeBetaEta x x₀ * Real.sqrt (N / 2)) +
          (1 / Real.sqrt (2 * Real.pi * N)) * Real.exp (-(1 / 2) * temmeBetaEta x x₀ ^ 2 * N) *
            (temmeBetaC0 x x₀ + temmeBetaC1 x x₀ / N))| ≤
        (1 / Real.sqrt (2 * Real.pi * N)) * Real.exp (-(1 / 2) * temmeBetaEta x x₀ ^ 2 * N) *
          (C / N ^ 2) := by
  obtain ⟨M, hM, hbd⟩ := exists_temmeHierarchy_bound hδ hδ2
  obtain ⟨Kw, hKw, N₀, _, hW_bd⟩ := abs_one_div_temmeWStar_sub_le hδ hδ2
  let Γ := 1 / (12 * δ ^ 2)
  let N₁ := max N₀ 1
  let C := Kw * M + Kw * (M / N₁) + Kw * (M / N₁ ^ 2) + Γ * M + (Γ / N₁ + 1) * M +
    (1 + Γ / N₁ + Kw / N₁ ^ 2) * M * Real.sqrt (2 * Real.pi) / Real.sqrt N₁
  refine ⟨C + 1, by positivity, N₁, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun x hx x₀ hx₀ N hN ↦ ?_⟩
  have hx₀' := Icc_sub_one_subset_Ioo hδ hx₀
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hN_pos : 0 < N := lt_of_lt_of_le one_pos hN1
  let η := temmeBetaEta x x₀
  obtain ⟨hcov_x, hcov_w⟩ := temme_change_of_vars hx hx₀' hN_pos
  have hslice_cont (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (Ioo 0 1 ×ˢ univ)) :
      Continuous (fun s : ℝ ↦ f (x₀, s)) :=
    hf.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨hx₀', mem_univ _⟩
  have hibp0 : temmeFk temmeF0 x₀ η N - temmeWk temmeF0 x₀ N * temmePhi η N =
      -(1 / Real.sqrt (2 * Real.pi * N)) * Real.exp (-(1 / 2) * η ^ 2 * N) * temmeG1 (x₀, η) +
        (1 / N) * (temmeFk temmeF1 x₀ η N - temmeWk temmeF1 x₀ N * temmePhi η N) :=
    temme_ibp_step (η := η) hN_pos
      (fun s ↦ mul_temmeG1_eq hx₀' s) (fun s ↦ hasDerivAt_temmeG1_slice hx₀' s)
      (hslice_cont temmeF1 contDiffOn_temmeF1)
      (fun s ↦ (hbd x₀ hx₀ s).1) (fun s ↦ (hbd x₀ hx₀ s).2.1)
  have hibp1 : temmeFk temmeF1 x₀ η N - temmeWk temmeF1 x₀ N * temmePhi η N =
      -(1 / Real.sqrt (2 * Real.pi * N)) * Real.exp (-(1 / 2) * η ^ 2 * N) * temmeG2 (x₀, η) +
        (1 / N) * (temmeFk temmeF2 x₀ η N - temmeWk temmeF2 x₀ N * temmePhi η N) :=
    temme_ibp_step (η := η) hN_pos
      (fun s ↦ mul_temmeG2_eq hx₀' s) (fun s ↦ hasDerivAt_temmeG2_slice hx₀' s)
      (hslice_cont temmeF2 contDiffOn_temmeF2)
      (fun s ↦ (hbd x₀ hx₀ s).2.2.1) (fun s ↦ (hbd x₀ hx₀ s).2.2.2.1)
  have hibp2 : temmeFk temmeF2 x₀ η N - temmeWk temmeF2 x₀ N * temmePhi η N =
      -(1 / Real.sqrt (2 * Real.pi * N)) * Real.exp (-(1 / 2) * η ^ 2 * N) * temmeG3 (x₀, η) +
        (1 / N) * (temmeFk temmeF3 x₀ η N - temmeWk temmeF3 x₀ N * temmePhi η N) :=
    temme_ibp_step (η := η) hN_pos
      (fun s ↦ mul_temmeG3_eq hx₀' s) (fun s ↦ hasDerivAt_temmeG3_slice hx₀' s)
      (hslice_cont temmeF3 contDiffOn_temmeF3)
      (fun s ↦ (hbd x₀ hx₀ s).2.2.2.2.1) (fun s ↦ (hbd x₀ hx₀ s).2.2.2.2.2)
  have htail := temme_tail_bound (f := temmeF3) (x₀ := x₀) (η := η) hN_pos
    (hslice_cont temmeF3 contDiffOn_temmeF3) (fun s ↦ (hbd x₀ hx₀ s).2.2.2.2.2)
  let G := (1 / Real.sqrt (2 * Real.pi * N)) * Real.exp (-(1 / 2) * η ^ 2 * N)
  let R₃ := temmeFk temmeF3 x₀ η N - temmeWk temmeF3 x₀ N * temmePhi η N
  have hiter : temmeFk temmeF0 x₀ η N - temmeWk temmeF0 x₀ N * temmePhi η N =
      G * (-(temmeG1 (x₀, η) + temmeG2 (x₀, η) / N + temmeG3 (x₀, η) / N ^ 2)) + R₃ / N ^ 3 := by
    dsimp only [G, R₃]; rw [hibp0, hibp1, hibp2]; ring
  let ΔW := 1 / temmeWStar x₀ N - (1 - temmeGamma1 x₀ / N)
  have hΔW : |ΔW| ≤ Kw / N ^ 2 := hW_bd x₀ hx₀ N hN0
  have hγ : |temmeGamma1 x₀| ≤ Γ := abs_temmeGamma1_le hδ hx₀
  have hI_eq : regularizedIncompleteBeta (x₀ * N) ((1 - x₀) * N) x - temmePhi η N =
      (1 / temmeWStar x₀ N) * (temmeFk temmeF0 x₀ η N - temmeWk temmeF0 x₀ N * temmePhi η N) := by
    rw [← hcov_w, ← hcov_x]; field_simp [(temmeWStar_pos x₀ N).ne']
  have h1_abs : |1 / temmeWStar x₀ N| ≤ 1 + Γ / N + Kw / N ^ 2 := by
    calc |1 / temmeWStar x₀ N| = |(1 - temmeGamma1 x₀ / N) + ΔW| := by dsimp only [ΔW]; ring_nf
      _ ≤ |1 - temmeGamma1 x₀ / N| + |ΔW| := abs_add_le _ _
      _ ≤ (1 + |temmeGamma1 x₀| / N) + Kw / N ^ 2 := by
          gcongr; exact (abs_sub _ _).trans_eq (by rw [abs_one, abs_div, abs_of_pos hN_pos])
      _ ≤ 1 + Γ / N + Kw / N ^ 2 := by gcongr
  have halg : regularizedIncompleteBeta (x₀ * N) ((1 - x₀) * N) x -
      ((1 / 2 : ℝ) * TauCeti.Real.erfc (-η * Real.sqrt (N / 2)) +
        G * (temmeBetaC0 x x₀ + temmeBetaC1 x x₀ / N)) =
      G * (ΔW * (-(temmeG1 (x₀, η) + temmeG2 (x₀, η) / N + temmeG3 (x₀, η) / N ^ 2)) +
        (temmeGamma1 x₀ * temmeG2 (x₀, η) + (temmeGamma1 x₀ / N - 1) * temmeG3 (x₀, η)) / N ^ 2) +
      (1 / temmeWStar x₀ N) * (R₃ / N ^ 3) := by
    rw [← temmePhi_eq_half_erfc hN_pos η, sub_add_eq_sub_sub, hI_eq, hiter,
      temmeBetaC0_eq_neg_temmeG1 hx hx₀', temmeBetaC1_eq_temmeG2_G1 hx hx₀']
    dsimp only [ΔW]; ring
  have hg1 := (hbd x₀ hx₀ η).1
  have hg2 := (hbd x₀ hx₀ η).2.2.1
  have hg3 := (hbd x₀ hx₀ η).2.2.2.2.1
  have hrem1 : |ΔW * (-(temmeG1 (x₀, η) + temmeG2 (x₀, η) / N + temmeG3 (x₀, η) / N ^ 2))| ≤
      (Kw * M + Kw * (M / N₁) + Kw * (M / N₁ ^ 2)) / N ^ 2 := by
    rw [abs_mul, abs_neg]
    have hsum : |temmeG1 (x₀, η) + temmeG2 (x₀, η) / N + temmeG3 (x₀, η) / N ^ 2| ≤
        M + M / N₁ + M / N₁ ^ 2 := by
      calc _ ≤ |temmeG1 (x₀, η)| + |temmeG2 (x₀, η) / N| + |temmeG3 (x₀, η) / N ^ 2| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ M + M / N + M / N ^ 2 := by
            rw [abs_div, abs_div, abs_of_pos hN_pos, abs_pow, abs_of_pos hN_pos]; gcongr
        _ ≤ M + M / N₁ + M / N₁ ^ 2 := by gcongr
    calc |ΔW| * |temmeG1 (x₀, η) + temmeG2 (x₀, η) / N + temmeG3 (x₀, η) / N ^ 2|
        ≤ (Kw / N ^ 2) * (M + M / N₁ + M / N₁ ^ 2) :=
          mul_le_mul hΔW hsum (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hrem2 : |(temmeGamma1 x₀ * temmeG2 (x₀, η) +
      (temmeGamma1 x₀ / N - 1) * temmeG3 (x₀, η)) / N ^ 2| ≤
      (Γ * M + (Γ / N₁ + 1) * M) / N ^ 2 := by
    rw [abs_div, abs_pow, abs_of_pos hN_pos]; gcongr
    calc _ ≤ |temmeGamma1 x₀| * |temmeG2 (x₀, η)| +
          (|temmeGamma1 x₀| / N + 1) * |temmeG3 (x₀, η)| := by
          refine (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) ?_)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right
            ((abs_sub _ _).trans_eq (by rw [abs_div, abs_of_pos hN_pos, abs_one])) (abs_nonneg _)
      _ ≤ Γ * M + (Γ / N₁ + 1) * M := by gcongr
  have hrem3 : |(1 / temmeWStar x₀ N) * (R₃ / N ^ 3)| ≤
      G * (((1 + Γ / N₁ + Kw / N₁ ^ 2) * M * Real.sqrt (2 * Real.pi) / Real.sqrt N₁) / N ^ 2) := by
    have hsqrt_bd : Real.sqrt (2 * Real.pi * N) / N = Real.sqrt (2 * Real.pi) / Real.sqrt N := by
      rw [Real.sqrt_mul (by positivity)]
      field_simp [hN_pos.ne', (Real.sqrt_pos.mpr hN_pos).ne']; rw [Real.sq_sqrt hN_pos.le]
    have h1w_bd : |1 / temmeWStar x₀ N| ≤ 1 + Γ / N₁ + Kw / N₁ ^ 2 := h1_abs.trans (by gcongr)
    rw [abs_mul, abs_div R₃, abs_pow, abs_of_pos hN_pos]
    let A := (1 + Γ / N₁ + Kw / N₁ ^ 2) * M
    calc _ ≤ (1 + Γ / N₁ + Kw / N₁ ^ 2) * (M * Real.exp (-(1 / 2) * η ^ 2 * N) / N ^ 3) := by
          gcongr
      _ = G * ((A * (Real.sqrt (2 * Real.pi * N) / N)) / N ^ 2) := by
          dsimp only [G, A]
          field_simp [hN_pos.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * N)).ne']
      _ = G * ((A * Real.sqrt (2 * Real.pi) / Real.sqrt N) / N ^ 2) := by
          rw [hsqrt_bd]; ring
      _ ≤ G * ((A * Real.sqrt (2 * Real.pi) / Real.sqrt N₁) / N ^ 2) := by
          gcongr
  rw [halg]
  calc _ ≤ |G * (ΔW * (-(temmeG1 (x₀, η) + temmeG2 (x₀, η) / N + temmeG3 (x₀, η) / N ^ 2)) +
            (temmeGamma1 x₀ * temmeG2 (x₀, η) +
              (temmeGamma1 x₀ / N - 1) * temmeG3 (x₀, η)) / N ^ 2)| +
          |(1 / temmeWStar x₀ N) * (R₃ / N ^ 3)| := abs_add_le _ _
    _ ≤ G * (C / N ^ 2) := by
        have hG_pos : 0 < G := by positivity
        have hsum12 := add_le_add hrem1 hrem2
        have hm := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans hsum12) hG_pos.le
        nth_rw 1 [← abs_of_pos hG_pos] at hm
        rw [← abs_mul] at hm
        calc _ ≤ G * ((Kw * M + Kw * (M / N₁) + Kw * (M / N₁ ^ 2)) / N ^ 2 +
                (Γ * M + (Γ / N₁ + 1) * M) / N ^ 2) +
              G * (((1 + Γ / N₁ + Kw / N₁ ^ 2) * M * Real.sqrt (2 * Real.pi) /
                Real.sqrt N₁) / N ^ 2) := add_le_add hm hrem3
          _ = G * (C / N ^ 2) := by dsimp only [C]; ring
    _ ≤ G * ((C + 1) / N ^ 2) := by
        have hG_pos : 0 < G := by positivity
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (sq_nonneg N))
          hG_pos.le

/-- **Temme's uniform two-term asymptotic expansion** in remainder-factor form, returning the
existence of a uniform `O_δ(1 / N ^ 2)` remainder function `rem x x₀ N`. -/
public theorem exists_regularizedIncompleteBeta_temme_two_term {δ : ℝ} (hδ : 0 < δ)
    (hδ2 : δ < 1 / 2) :
    ∃ C > 0, ∃ N₀ > 0, ∃ rem : ℝ → ℝ → ℝ → ℝ,
      (∀ x ∈ Ioo (0 : ℝ) 1, ∀ x₀ ∈ Icc δ (1 - δ), ∀ N ≥ N₀, |rem x x₀ N| ≤ C / N ^ 2) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, ∀ x₀ ∈ Icc δ (1 - δ), ∀ N ≥ N₀,
        regularizedIncompleteBeta (x₀ * N) ((1 - x₀) * N) x =
          (1 / 2 : ℝ) * TauCeti.Real.erfc (-temmeBetaEta x x₀ * Real.sqrt (N / 2)) +
            (1 / Real.sqrt (2 * Real.pi * N)) * Real.exp (-(1 / 2) * temmeBetaEta x x₀ ^ 2 * N) *
              (temmeBetaC0 x x₀ + temmeBetaC1 x x₀ / N + rem x x₀ N) := by
  obtain ⟨C, hC, N₀, hN₀, hbd⟩ := exists_abs_regularizedIncompleteBeta_sub_temme_two_term_le hδ hδ2
  let rem (x x₀ N : ℝ) : ℝ := (regularizedIncompleteBeta (x₀ * N) ((1 - x₀) * N) x -
    ((1 / 2 : ℝ) * TauCeti.Real.erfc (-temmeBetaEta x x₀ * Real.sqrt (N / 2)) +
      (1 / Real.sqrt (2 * Real.pi * N)) * Real.exp (-(1 / 2) * temmeBetaEta x x₀ ^ 2 * N) *
        (temmeBetaC0 x x₀ + temmeBetaC1 x x₀ / N))) /
    ((1 / Real.sqrt (2 * Real.pi * N)) * Real.exp (-(1 / 2) * temmeBetaEta x x₀ ^ 2 * N))
  refine ⟨C, hC, N₀, hN₀, rem, fun x hx x₀ hx₀ N hN ↦ ?_, fun x hx x₀ hx₀ N hN ↦ ?_⟩
  · have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN
    have hG_pos : 0 < (1 / Real.sqrt (2 * Real.pi * N)) *
        Real.exp (-(1 / 2) * temmeBetaEta x x₀ ^ 2 * N) := by positivity
    dsimp only [rem]; rw [abs_div, abs_of_pos hG_pos, div_le_iff₀ hG_pos]
    simpa [mul_comm] using hbd x hx x₀ hx₀ N hN
  · have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN
    have hG_pos : 0 < (1 / Real.sqrt (2 * Real.pi * N)) *
        Real.exp (-(1 / 2) * temmeBetaEta x x₀ ^ 2 * N) := by positivity
    dsimp only [rem]; field_simp [hG_pos.ne']; ring

/-- **Temme's uniform one-term asymptotic expansion** of
`TauCeti.regularizedIncompleteBeta (x₀ * N) ((1 - x₀) * N) x` for `x ∈ (0, 1)` and
`x₀ ∈ [δ, 1 - δ]` (`0 < δ < 1 / 2`), with explicit uniform `O_δ(1 / N)` remainder. -/
public theorem exists_abs_regularizedIncompleteBeta_sub_temme_one_term_le {δ : ℝ} (hδ : 0 < δ)
    (hδ2 : δ < 1 / 2) :
    ∃ C > 0, ∃ N₀ > 0, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ x₀ ∈ Icc δ (1 - δ), ∀ N ≥ N₀,
      |regularizedIncompleteBeta (x₀ * N) ((1 - x₀) * N) x -
        ((1 / 2 : ℝ) * TauCeti.Real.erfc (-temmeBetaEta x x₀ * Real.sqrt (N / 2)) +
          (1 / Real.sqrt (2 * Real.pi * N)) * Real.exp (-(1 / 2) * temmeBetaEta x x₀ ^ 2 * N) *
            temmeBetaC0 x x₀)| ≤
        (1 / Real.sqrt (2 * Real.pi * N)) * Real.exp (-(1 / 2) * temmeBetaEta x x₀ ^ 2 * N) *
          (C / N) := by
  obtain ⟨M₁, hM₁, hC1⟩ := exists_abs_temmeBetaC1_le hδ hδ2
  obtain ⟨C₂, hC₂, N₀, _, hbd2⟩ := exists_abs_regularizedIncompleteBeta_sub_temme_two_term_le hδ hδ2
  let N₁ := max N₀ 1
  refine ⟨M₁ + C₂ / N₁, by positivity, N₁, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun x hx x₀ hx₀ N hN ↦ ?_⟩
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hN_pos : 0 < N := lt_of_lt_of_le one_pos hN1
  let G := (1 / Real.sqrt (2 * Real.pi * N)) * Real.exp (-(1 / 2) * temmeBetaEta x x₀ ^ 2 * N)
  have hG_pos : 0 < G := by positivity
  have h1 : |G * (temmeBetaC1 x x₀ / N)| ≤ G * (M₁ / N) := by
    rw [abs_mul, abs_of_pos hG_pos, abs_div, abs_of_pos hN_pos]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hC1 x hx x₀ hx₀) hN_pos.le)
      hG_pos.le
  have h2' : G * (C₂ / N ^ 2) ≤ G * ((C₂ / N₁) / N) := by
    have : C₂ / N ^ 2 ≤ (C₂ / N₁) / N := by
      rw [show (C₂ / N₁) / N = C₂ / (N₁ * N) by ring]; gcongr; nlinarith [sq N]
    exact mul_le_mul_of_nonneg_left this hG_pos.le
  rw [show regularizedIncompleteBeta (x₀ * N) ((1 - x₀) * N) x -
      ((1 / 2 : ℝ) * TauCeti.Real.erfc (-temmeBetaEta x x₀ * Real.sqrt (N / 2)) +
        G * temmeBetaC0 x x₀) =
      (regularizedIncompleteBeta (x₀ * N) ((1 - x₀) * N) x -
        ((1 / 2 : ℝ) * TauCeti.Real.erfc (-temmeBetaEta x x₀ * Real.sqrt (N / 2)) +
          G * (temmeBetaC0 x x₀ + temmeBetaC1 x x₀ / N))) + G * (temmeBetaC1 x x₀ / N) by ring]
  calc _ ≤ _ + |G * (temmeBetaC1 x x₀ / N)| := abs_add_le _ _
    _ ≤ G * (C₂ / N ^ 2) + G * (M₁ / N) := add_le_add (hbd2 x hx x₀ hx₀ N hN0) h1
    _ ≤ G * ((C₂ / N₁) / N) + G * (M₁ / N) := add_le_add h2' le_rfl
    _ = G * ((M₁ + C₂ / N₁) / N) := by ring

/-- **Temme's uniform one-term asymptotic expansion** in remainder-factor form. -/
public theorem exists_regularizedIncompleteBeta_temme_one_term {δ : ℝ} (hδ : 0 < δ)
    (hδ2 : δ < 1 / 2) :
    ∃ C > 0, ∃ N₀ > 0, ∃ rem : ℝ → ℝ → ℝ → ℝ,
      (∀ x ∈ Ioo (0 : ℝ) 1, ∀ x₀ ∈ Icc δ (1 - δ), ∀ N ≥ N₀, |rem x x₀ N| ≤ C / N) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, ∀ x₀ ∈ Icc δ (1 - δ), ∀ N ≥ N₀,
        regularizedIncompleteBeta (x₀ * N) ((1 - x₀) * N) x =
          (1 / 2 : ℝ) * TauCeti.Real.erfc (-temmeBetaEta x x₀ * Real.sqrt (N / 2)) +
            (1 / Real.sqrt (2 * Real.pi * N)) * Real.exp (-(1 / 2) * temmeBetaEta x x₀ ^ 2 * N) *
              (temmeBetaC0 x x₀ + rem x x₀ N) := by
  obtain ⟨C, hC, N₀, hN₀, hbd⟩ := exists_abs_regularizedIncompleteBeta_sub_temme_one_term_le hδ hδ2
  let rem (x x₀ N : ℝ) : ℝ := (regularizedIncompleteBeta (x₀ * N) ((1 - x₀) * N) x -
    ((1 / 2 : ℝ) * TauCeti.Real.erfc (-temmeBetaEta x x₀ * Real.sqrt (N / 2)) +
      (1 / Real.sqrt (2 * Real.pi * N)) * Real.exp (-(1 / 2) * temmeBetaEta x x₀ ^ 2 * N) *
        temmeBetaC0 x x₀)) /
    ((1 / Real.sqrt (2 * Real.pi * N)) * Real.exp (-(1 / 2) * temmeBetaEta x x₀ ^ 2 * N))
  refine ⟨C, hC, N₀, hN₀, rem, fun x hx x₀ hx₀ N hN ↦ ?_, fun x hx x₀ hx₀ N hN ↦ ?_⟩
  · have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN
    have hG_pos : 0 < (1 / Real.sqrt (2 * Real.pi * N)) *
        Real.exp (-(1 / 2) * temmeBetaEta x x₀ ^ 2 * N) := by positivity
    dsimp only [rem]; rw [abs_div, abs_of_pos hG_pos, div_le_iff₀ hG_pos]
    simpa [mul_comm] using hbd x hx x₀ hx₀ N hN
  · have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN
    have hG_pos : 0 < (1 / Real.sqrt (2 * Real.pi * N)) *
        Real.exp (-(1 / 2) * temmeBetaEta x x₀ ^ 2 * N) := by positivity
    dsimp only [rem]; field_simp [hG_pos.ne']; ring

/-! ### Explicit sign evaluations for the subleading coefficient -/

/-- Positivity of the subleading Temme coefficient at the diagonal point `(1 / 4, 1 / 4)`. -/
public theorem temmeBetaC1_quarter_quarter_pos : 0 < temmeBetaC1 (1 / 4) (1 / 4) := by
  rw [temmeBetaC1_self (by norm_num)]; norm_num

/-- Negativity of the subleading Temme coefficient at the off-diagonal point `(1 / 4, 1 / 2)`. -/
public theorem temmeBetaC1_quarter_half_neg : temmeBetaC1 (1 / 4) (1 / 2) < 0 := by
  have hx : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hx₀ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hη_sq : temmeBetaEta (1 / 4) (1 / 2) ^ 2 = 2 * Real.log 2 - Real.log 3 := by
    have h := neg_half_mul_temmeBetaEta_sq hx hx₀
    have hl : Real.log (1 / 2 : ℝ) + Real.log (3 / 2 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num),
        show (1 / 2 : ℝ) * (3 / 2) = 3 / 4 by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]
    norm_num at hl h ⊢; linarith
  have hη_neg : temmeBetaEta (1 / 4) (1 / 2) < 0 := (temmeBetaEta_neg_iff hx hx₀).mpr (by norm_num)
  have hη_sq_gt : (0.28768 : ℝ) < temmeBetaEta (1 / 4) (1 / 2) ^ 2 := by
    linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
  have hη_cube : (4 : ℝ) / 169 < (-temmeBetaEta (1 / 4) (1 / 2)) ^ 6 := by
    rw [show (-temmeBetaEta (1 / 4) (1 / 2)) ^ 6 = (temmeBetaEta (1 / 4) (1 / 2) ^ 2) ^ 3 by ring]
    exact (by norm_num : (4 : ℝ) / 169 < (0.28768 : ℝ) ^ 3).trans_le (by gcongr)
  have hinv_lt : -(1 / temmeBetaEta (1 / 4) (1 / 2) ^ 3) < 13 / 2 := by
    have h3_neg : temmeBetaEta (1 / 4) (1 / 2) ^ 3 < 0 := by
      nlinarith [sq_nonneg (temmeBetaEta (1 / 4) (1 / 2))]
    have hpos : 0 < -(1 / temmeBetaEta (1 / 4) (1 / 2) ^ 3) := by
      rw [neg_pos, one_div_neg]; exact h3_neg
    have hsq_lt : (-(1 / temmeBetaEta (1 / 4) (1 / 2) ^ 3)) ^ 2 < (13 / 2 : ℝ) ^ 2 := by
      rw [neg_sq, div_pow, one_pow, ← pow_mul, show (3 : ℕ) * 2 = 6 by rfl,
        show temmeBetaEta (1 / 4) (1 / 2) ^ 6 = (-temmeBetaEta (1 / 4) (1 / 2)) ^ 6 by ring,
        one_div_lt (pow_pos (neg_pos.mpr hη_neg) 6) (by norm_num)]
      linarith
    nlinarith [sq_nonneg (-(1 / temmeBetaEta (1 / 4) (1 / 2) ^ 3) - 13 / 2)]
  rw [temmeBetaC1_of_ne hx hx₀ (by norm_num)]
  have hsq : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrpow : ((1 / 2 : ℝ) * (1 - 1 / 2)) ^ (3 / 2 : ℝ) = 1 / 8 := by
    rw [rpow_three_halves (by norm_num), hsq]; norm_num
  rw [hsq, hrpow] at *; norm_num at *; linarith

/-- At `(1 / 4, 1 / 2)`, negating the subleading coefficient `temmeBetaC1` changes its value,
distinguishing the `+temmeBetaC1 / N` term from `-temmeBetaC1 / N`. -/
public theorem temmeBetaC1_erratum_sign_ne :
    (-1 : ℝ) ^ 1 * temmeBetaC1 (1 / 4) (1 / 2) ≠ temmeBetaC1 (1 / 4) (1 / 2) := by
  have h := temmeBetaC1_quarter_half_neg; linarith

end TauCeti
