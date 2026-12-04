module

public import PaperLib.Probability.RandomMatrixUniversality.JohanssonSteepest
public import PaperLib.Probability.RandomMatrixUniversality.AiryIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Airy Kernel Convergence and Fredholm Universality for Perturbed GUE

This file completes the steepest-descent analysis of the finite-`N` Johansson / Brézin--Hikami
correlation kernel `ProbabilityTheory.johanssonKernel` around the soft spectral edge `2`, proving
uniform exponential right-tail bounds, pointwise convergence of the gauged edge-rescaled kernel to
the real Airy kernel `(airyKernel u v).re`, convergence of the finite-`N` Fredholm determinant
series to the Tracy--Widom Airy Fredholm series `airyFredholmSeries s`, and uniform quantitative
deterministic closeness theorems (including a finite `ε`-net reduction ready for probabilistic
union bounds).

## Main Results

* `ProbabilityTheory.abs_gaugedJohanssonKernel_le_exp`: uniform exponential right-tail bound
  `|gaugedJohanssonKernel t a u v| ≤ B(t, s) exp(-(1 / 2) (u + v))` for all `u, v ≥ s`.
* `ProbabilityTheory.tendsto_gaugedJohanssonKernel`: pointwise convergence of
  `gaugedJohanssonKernel t (a n) u v` to `(airyKernel u v).re`.
* `ProbabilityTheory.tendsto_fredholm_johanssonKernel`: Fredholm determinant convergence of the
  edge-rescaled Johansson kernel to `airyFredholmSeries s`.
* `ProbabilityTheory.exists_uniform_johansson_fredholm_close`,
  `ProbabilityTheory.exists_uniform_johansson_fredholm_close_of_pointwise`: uniform deterministic
  Fredholm closeness on compact exterior Cauchy-transform events and their finite `ε`-net
  reductions.
-/

open MeasureTheory Filter Topology Complex
open scoped BigOperators Real

namespace ProbabilityTheory

public section

/-! ### Section 1: Rescaled Double-Contour Representation and Uniform Gaussian Domination -/

/-- Edge-rescaled Johansson double-contour integrand on `(s₁, s₂) ∈ ℝ × ℝ` (supported on
`|s₂| ≤ π N^{1/3}`), matching the Airy double-contour representation as `N → ∞`. -/
private noncomputable def rescaledJohanssonIntegrand (t : ℝ) {N : ℕ} (a : Fin N → ℝ)
    (u v s₁ s₂ : ℝ) : ℂ :=
  if |s₂| ≤ Real.pi * (N : ℝ) ^ ((1 : ℝ) / 3) then
    let α := 1 - (N : ℝ) ^ (-(1 : ℝ) / 3)
    let c_w := (2 - t) + t * (N : ℝ) ^ (-(1 : ℝ) / 3)
    let y := t * (N : ℝ) ^ (-(1 : ℝ) / 3) * s₁
    let θ := (N : ℝ) ^ (-(1 : ℝ) / 3) * s₂
    let w : ℂ := (c_w : ℂ) + (y : ℂ) * Complex.I
    let z : ℂ := joukowskyEllipse t α θ
    let jac : ℂ := (((joukowskyB t α / t * Real.cos θ : ℝ) : ℂ) +
      ((joukowskyA t α / t * Real.sin θ : ℝ) : ℂ) * Complex.I)
    let W : ℂ := (((N : ℝ) ^ ((1 : ℝ) / 3) / t : ℝ) : ℂ) * (w - ((2 - t : ℝ) : ℂ))
    let Z : ℂ := (((N : ℝ) ^ ((1 : ℝ) / 3) / t : ℝ) : ℂ) * (z - ((2 - t : ℝ) : ℂ))
    Complex.exp (((N : ℂ) / (2 * (t : ℂ))) * ((w - 2) ^ 2 - (z - 2) ^ 2) -
        (v : ℂ) * W + (u : ℂ) * Z) *
      (∏ m : Fin N, ((w - (a m : ℂ)) / (z - (a m : ℂ)))) * jac / (W - Z)
  else 0

private lemma one_sub_cos_ge_sq_div_five {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    θ ^ 2 / 5 ≤ 1 - Real.cos θ := by
  have hhalf : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h1
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [hhalf]
  have habs_le : |θ / 2| ≤ Real.pi / 2 := by
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    exact div_le_div_of_nonneg_right (abs_le.mpr hθ) zero_le_two
  have hsq_sin : (2 / Real.pi * |θ / 2|) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) (Real.mul_le_sin (abs_nonneg (θ / 2)) habs_le) 2
    have h2 : Real.sin |θ / 2| ^ 2 = Real.sin (θ / 2) ^ 2 := by
      rcases le_total 0 (θ / 2) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, Real.sin_neg, neg_sq]
    rwa [h2] at h1
  have hpi2 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hcoef : (1 : ℝ) / 5 ≤ 2 / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos Real.pi_pos)]; linarith
  have hsimp : 2 * (2 / Real.pi * |θ / 2|) ^ 2 = (2 / Real.pi ^ 2) * θ ^ 2 := by
    rw [mul_pow, div_pow, abs_div, div_pow, sq_abs, abs_of_pos two_pos]; ring
  calc θ ^ 2 / 5 = (1 / 5) * θ ^ 2 := by ring
    _ ≤ (2 / Real.pi ^ 2) * θ ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg θ)
    _ = 2 * (2 / Real.pi * |θ / 2|) ^ 2 := hsimp.symm
    _ ≤ 2 * Real.sin (θ / 2) ^ 2 := mul_le_mul_of_nonneg_left hsq_sin zero_le_two

private lemma edge_contour_geometry {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8)
    {N : ℕ} (hN : 0 < N) (hN_lo : (32 / t ^ 2) ^ 4 ≤ (N : ℝ)) :
    let α := 1 - (N : ℝ) ^ (-(1 : ℝ) / 3)
    let c_w := (2 - t) + t * (N : ℝ) ^ (-(1 : ℝ) / 3)
    1 - t / 4 ≤ α ∧ α ≤ 1 ∧ Real.sqrt (1 - t) < α ∧
      2 * Real.sqrt (1 - t) + t ^ 2 / 64 < joukowskyA t α ∧
      joukowskyA t α ≤ 2 - t ∧ joukowskyA t α < c_w ∧
      (1 / 2) * (t * (N : ℝ) ^ (-(1 : ℝ) / 3)) ≤ (2 - t) - joukowskyA t α ∧
      (2 - t) - joukowskyA t α ≤ 2 * (t * (N : ℝ) ^ (-(1 : ℝ) / 3)) ∧
      0 < joukowskyA t α ∧ joukowskyA t α ≤ 2 ∧
      0 ≤ joukowskyB t α ∧ joukowskyB t α ≤ 2 := by
  intro α c_w
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨_, hNr3⟩ := rpow_edge_bounds ht0 hN hN_lo
  have hα_lo : 1 - t / 4 ≤ α := by dsimp only [α]; nlinarith
  have hα_hi : α ≤ 1 := by dsimp only [α]; linarith [Real.rpow_pos_of_pos hNpos (-(1 : ℝ) / 3)]
  have hα_pos : 0 < α := by linarith
  have hα_gt : Real.sqrt (1 - t) < α := by
    have : Real.sqrt (1 - t) < 1 - t / 2 := by rw [Real.sqrt_lt' (by linarith)]; nlinarith
    linarith
  have hA_lo : 2 * Real.sqrt (1 - t) + t ^ 2 / 64 < joukowskyA t α := by
    linarith [joukowskyA_sub_two_sqrt_ge ht0 ht1 hα_lo hα_hi, sq_pos_of_pos ht0]
  have hA_gap : (2 - t) - joukowskyA t α = (1 - α) * (α - (1 - t)) / α := by
    rw [joukowskyA_def]; field_simp [hα_pos.ne']; ring
  have hA_le : joukowskyA t α ≤ 2 - t := by
    linarith [div_nonneg (mul_nonneg (by linarith : 0 ≤ 1 - α) (by linarith : 0 ≤ α - (1 - t)))
      hα_pos.le]
  have hAcw : joukowskyA t α < c_w := by
    dsimp only [c_w]; linarith [mul_pos ht0 (Real.rpow_pos_of_pos hNpos (-(1 : ℝ) / 3))]
  have h1sub : 1 - α = (N : ℝ) ^ (-(1 : ℝ) / 3) := by dsimp only [α]; ring
  have hgap_lo : (1 / 2) * (t * (N : ℝ) ^ (-(1 : ℝ) / 3)) ≤ (2 - t) - joukowskyA t α := by
    rw [hA_gap, h1sub, le_div_iff₀ hα_pos]
    have h2 := mul_le_mul_of_nonneg_left (by nlinarith : (1 / 2) * t * α ≤ α - (1 - t))
      (Real.rpow_pos_of_pos hNpos (-(1 : ℝ) / 3)).le
    linarith only [h2, show (N : ℝ) ^ (-(1 : ℝ) / 3) * ((1 / 2) * t * α) =
      (1 / 2) * (t * (N : ℝ) ^ (-(1 : ℝ) / 3)) * α by ring]
  have hgap_hi : (2 - t) - joukowskyA t α ≤ 2 * (t * (N : ℝ) ^ (-(1 : ℝ) / 3)) := by
    rw [hA_gap, h1sub, div_le_iff₀ hα_pos]
    have h2 := mul_le_mul_of_nonneg_left (by nlinarith : α - (1 - t) ≤ 2 * t * α)
      (Real.rpow_pos_of_pos hNpos (-(1 : ℝ) / 3)).le
    linarith only [h2, show (N : ℝ) ^ (-(1 : ℝ) / 3) * (2 * t * α) =
      2 * (t * (N : ℝ) ^ (-(1 : ℝ) / 3)) * α by ring]
  have hA_pos : 0 < joukowskyA t α := by
    rw [joukowskyA_def]; exact add_pos hα_pos (div_pos (by linarith) hα_pos)
  have hB_nn : 0 ≤ joukowskyB t α := by
    rw [joukowskyB_def, sub_nonneg, div_le_iff₀ hα_pos]
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 - t), Real.sqrt_nonneg (1 - t)]
  have hB_le2 : joukowskyB t α ≤ 2 := by
    rw [joukowskyB_def]; linarith [div_nonneg (by linarith : 0 ≤ 1 - t) hα_pos.le]
  exact ⟨hα_lo, hα_hi, hα_gt, hA_lo, hA_le, hAcw, hgap_lo, hgap_hi,
    hA_pos, by linarith, hB_nn, hB_le2⟩

/-- Exact rescaled double-contour identity equating `gaugedJohanssonKernel t a u v` to
`((2 π)²)⁻¹ Re ∫∫ rescaledJohanssonIntegrand t a u v s₁ s₂ ds₂ ds₁`. -/
private lemma gaugedJohanssonKernel_eq_rescaled_integral {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8)
    {N : ℕ} (hN : 0 < N) (hN_lo : (32 / t ^ 2) ^ 4 ≤ (N : ℝ))
    {a : Fin N → ℝ} (ha : Function.Injective a)
    (ha_supp : ∀ m, |a m| ≤ 2 * Real.sqrt (1 - t) + t ^ 2 / 64) (u v : ℝ) :
    gaugedJohanssonKernel t a u v =
      ((2 * Real.pi) ^ 2)⁻¹ *
        (∫ s₁ : ℝ, ∫ s₂ : ℝ, rescaledJohanssonIntegrand t a u v s₁ s₂).re := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set α := 1 - (N : ℝ) ^ (-(1 : ℝ) / 3)
  set c_w := (2 - t) + t * (N : ℝ) ^ (-(1 : ℝ) / 3)
  obtain ⟨_, _, hα_gt, hA_lo, _, hAcw, _, _, hA_pos, _, _, _⟩ :=
    edge_contour_geometry ht0 ht1 hN hN_lo
  have haL : ∀ j, -joukowskyA t α < a j := fun j ↦ by
    dsimp only [α]; linarith [(abs_le.mp (ha_supp j)).1]
  have haR : ∀ j, a j < joukowskyA t α := fun j ↦ by
    dsimp only [α]; linarith [(abs_le.mp (ha_supp j)).2]
  rw [gaugedJohanssonKernel_eq_ellipse_contour hN ht0 (by linarith) hα_gt ha haL haR hAcw u v]
  set r : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 3)
  set R1 : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hNpos _
  have hR1_pos : 0 < R1 := Real.rpow_pos_of_pos hNpos _
  have hrR1 : r * R1 = 1 := by
    dsimp only [r, R1]; rw [← Real.rpow_add hNpos]; norm_num
  have htr_pos : 0 < t * r := mul_pos ht0 hr_pos
  have hsub_y (f : ℝ → ℂ) : (∫ y : ℝ, f y) = (t * r) • ∫ s₁ : ℝ, f (t * r * s₁) := by
    rw [Measure.integral_comp_mul_left f (t * r), abs_inv, abs_of_pos htr_pos,
      smul_smul, mul_inv_cancel₀ htr_pos.ne', one_smul]
  rw [hsub_y]
  have hpre_eq : (R1 / (2 * Real.pi * t)) * (((t * r) • ∫ s₁ : ℝ,
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∫ θ in (-Real.pi)..Real.pi,
            Complex.exp (((N : ℂ) / (2 * (t : ℂ))) *
                (((c_w : ℂ) + ((t * r * s₁ : ℝ) : ℂ) * Complex.I - 2) ^ 2 -
                  (joukowskyEllipse t α θ - 2) ^ 2) -
                ((R1 / t : ℝ) : ℂ) * (v : ℂ) *
                  ((c_w : ℂ) + ((t * r * s₁ : ℝ) : ℂ) * Complex.I - ((2 - t : ℝ) : ℂ)) +
                ((R1 / t : ℝ) : ℂ) * (u : ℂ) *
                  (joukowskyEllipse t α θ - ((2 - t : ℝ) : ℂ))) /
                ((c_w : ℂ) + ((t * r * s₁ : ℝ) : ℂ) * Complex.I - joukowskyEllipse t α θ) *
              (∏ m : Fin N, (((c_w : ℂ) + ((t * r * s₁ : ℝ) : ℂ) * Complex.I - (a m : ℂ)) /
                (joukowskyEllipse t α θ - (a m : ℂ)))) *
              ((-(joukowskyA t α * Real.sin θ) : ℝ) +
                ((joukowskyB t α * Real.cos θ : ℝ) : ℂ) * Complex.I)).re) =
      ((2 * Real.pi) ^ 2)⁻¹ *
        (∫ s₁ : ℝ, ∫ s₂ : ℝ, rescaledJohanssonIntegrand t a u v s₁ s₂).re := by
    rw [Complex.real_smul, Complex.re_ofReal_mul, ← mul_assoc]
    have hc_real : R1 / (2 * Real.pi * t) * (t * r) = (2 * Real.pi)⁻¹ := by
      have : R1 * r = 1 := mul_comm R1 r ▸ hrR1
      field_simp [ht0.ne', Real.pi_ne_zero]; linear_combination this
    rw [hc_real]
    conv_rhs => rw [show ((2 * Real.pi) ^ 2)⁻¹ = (2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ by ring,
      mul_assoc]
    congr 1
    rw [show (2 * Real.pi)⁻¹ * (∫ s₁ : ℝ, ∫ s₂ : ℝ, rescaledJohanssonIntegrand t a u v s₁ s₂).re =
        ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
          ∫ s₁ : ℝ, ∫ s₂ : ℝ, rescaledJohanssonIntegrand t a u v s₁ s₂).re from
      (Complex.re_ofReal_mul _ _).symm, ← integral_const_mul]
    congr 1; refine integral_congr_ae (ae_of_all _ fun s₁ ↦ ?_)
    set y := t * r * s₁
    set w : ℂ := (c_w : ℂ) + (y : ℂ) * Complex.I
    set g : ℝ → ℂ := fun θ ↦
      Complex.exp (((N : ℂ) / (2 * (t : ℂ))) * ((w - 2) ^ 2 - (joukowskyEllipse t α θ - 2) ^ 2) -
          ((R1 / t : ℝ) : ℂ) * (v : ℂ) * (w - ((2 - t : ℝ) : ℂ)) +
          ((R1 / t : ℝ) : ℂ) * (u : ℂ) * (joukowskyEllipse t α θ - ((2 - t : ℝ) : ℂ))) /
          (w - joukowskyEllipse t α θ) *
        (∏ m : Fin N, ((w - (a m : ℂ)) / (joukowskyEllipse t α θ - (a m : ℂ)))) *
        ((-(joukowskyA t α * Real.sin θ) : ℝ) +
          ((joukowskyB t α * Real.cos θ : ℝ) : ℂ) * Complex.I)
    have hθ_sub : (∫ θ in (-Real.pi)..Real.pi, g θ) =
        r • ∫ s₂ in (-(Real.pi * R1))..(Real.pi * R1), g (r * s₂) := by
      have h1 := intervalIntegral.smul_integral_comp_mul_left (f := g)
        (a := -(Real.pi * R1)) (b := Real.pi * R1) r
      have hlo : r * -(Real.pi * R1) = -Real.pi := by linear_combination -Real.pi * hrR1
      have hhi : r * (Real.pi * R1) = Real.pi := by linear_combination Real.pi * hrR1
      rw [hlo, hhi] at h1; exact h1.symm
    have hIcc_eq : (∫ s₂ in (-(Real.pi * R1))..(Real.pi * R1), g (r * s₂)) =
        ∫ s₂ : ℝ, (Set.Icc (-(Real.pi * R1)) (Real.pi * R1)).indicator (fun s ↦ g (r * s)) s₂ := by
      rw [intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos, hR1_pos]),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc,
        MeasureTheory.integral_indicator measurableSet_Icc]
    change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∫ θ in (-Real.pi)..Real.pi, g θ) = _
    dsimp only
    rw [hθ_sub, hIcc_eq, Complex.real_smul, ← mul_assoc, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s₂ ↦ ?_)
    dsimp only
    rw [rescaledJohanssonIntegrand]
    by_cases hs2 : |s₂| ≤ Real.pi * (N : ℝ) ^ ((1 : ℝ) / 3)
    · have hmem : s₂ ∈ Set.Icc (-(Real.pi * R1)) (Real.pi * R1) := abs_le.mp hs2
      rw [Set.indicator_of_mem hmem]; simp only [hs2, ↓reduceIte]
      dsimp only [g]
      set θ := r * s₂
      set z : ℂ := joukowskyEllipse t α θ
      set W : ℂ := ((R1 / t : ℝ) : ℂ) * (w - ((2 - t : ℝ) : ℂ))
      set Z : ℂ := ((R1 / t : ℝ) : ℂ) * (z - ((2 - t : ℝ) : ℂ))
      set jac : ℂ := (((joukowskyB t α / t * Real.cos θ : ℝ) : ℂ) +
        ((joukowskyA t α / t * Real.sin θ : ℝ) : ℂ) * Complex.I)
      have hWZ : W - Z = ((R1 / t : ℝ) : ℂ) * (w - z) := by dsimp only [W, Z]; ring
      have hjac : (-(joukowskyA t α * Real.sin θ) : ℝ) +
          ((joukowskyB t α * Real.cos θ : ℝ) : ℂ) * Complex.I =
          Complex.I * (t : ℂ) * jac := by
        dsimp only [jac]
        apply Complex.ext <;> simp <;> field_simp [ht0.ne']
      have hwz_ne : w - z ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp only [w, z, joukowskyEllipse_def, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, mul_one,
          sub_zero, add_zero, Complex.zero_re] at hre
        have hA_pos' : 0 < joukowskyA t α := by dsimp only [α, r] at hA_pos ⊢; exact hA_pos
        have hAcw' : joukowskyA t α < c_w := by dsimp only [α, c_w, r] at hAcw ⊢; exact hAcw
        nlinarith [Real.cos_le_one θ]
      have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have hrc : (r : ℂ) * (R1 : ℂ) = 1 := by exact_mod_cast hrR1
      rw [hjac, hWZ]
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      have hexp_eq :
          ((R1 / t : ℝ) : ℂ) * (v : ℂ) * (w - ((2 - t : ℝ) : ℂ)) = (v : ℂ) * W ∧
          ((R1 / t : ℝ) : ℂ) * (u : ℂ) * (z - ((2 - t : ℝ) : ℂ)) = (u : ℂ) * Z :=
        ⟨by dsimp only [W]; ring, by dsimp only [Z]; ring⟩
      rw [hexp_eq.1, hexp_eq.2]
      have hw_id : (((2 - t) + t * (N : ℝ) ^ (-(1 : ℝ) / 3) : ℝ) : ℂ) +
          ((t * (N : ℝ) ^ (-(1 : ℝ) / 3) * s₁ : ℝ) : ℂ) * Complex.I = w := rfl
      have hr_inv : (r : ℂ) = (R1 : ℂ)⁻¹ := eq_inv_of_mul_eq_one_left hrc
      rw [hw_id, hr_inv, Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      field_simp [hpi_ne, Complex.I_ne_zero, hwz_ne, htc,
        (Complex.ofReal_ne_zero.mpr hR1_pos.ne')]
    · have hnmem : s₂ ∉ Set.Icc (-(Real.pi * R1)) (Real.pi * R1) := fun hm ↦ hs2 (abs_le.mpr hm)
      rw [Set.indicator_of_notMem hnmem]; simp only [hs2, ↓reduceIte, mul_zero]
  exact hpre_eq

/-- Uniform Gaussian-in-`(s₁, s₂)` and exponential-in-`(u, v)` dominating bound for
`rescaledJohanssonIntegrand t a u v s₁ s₂`. -/
private lemma norm_rescaledJohanssonIntegrand_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8)
    {N : ℕ} (hN : 0 < N) {a : Fin N → ℝ}
    (ha_supp : ∀ m, |a m| ≤ 2 * Real.sqrt (1 - t) + t ^ 2 / 64)
    {δ₀ η : ℝ} (hδ₀_nn : 0 ≤ δ₀) (hη_nn : 0 ≤ η)
    (hδ₀ : δ₀ ≤ t ^ 9 / 10 ^ 10) (hη : η ≤ t ^ 3 / 10 ^ 5)
    (hN_lo : (32 / t ^ 2) ^ 4 ≤ (N : ℝ))
    (hglob : ∀ ζ ∈ exteriorCompact t, ‖empiricalCauchy a ζ - scaledSemicircleCauchy t ζ‖ ≤ δ₀)
    (h3pt : ∀ j : Fin 3, (N : ℝ) ^ ((2 : ℝ) / 3) *
      ‖empiricalCauchy a (((2 - t : ℝ) : ℂ) + (((j : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ)) -
        scaledSemicircleCauchy t (((2 - t : ℝ) : ℂ) +
          (((j : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ))‖ ≤ η)
    {s u v : ℝ} (hu : s ≤ u) (hv : s ≤ v) (s₁ s₂ : ℝ) :
    ‖rescaledJohanssonIntegrand t a u v s₁ s₂‖ ≤
      (4 / t) * Real.exp (4 + (5 / 2) * |s| + (8 / (3 * t)) * s ^ 2) *
        Real.exp (-(1 / 2) * (u + v)) *
        Real.exp (-(t ^ 5 / 2176) * s₁ ^ 2) * Real.exp (-(1 / 20) * s₂ ^ 2) := by
  rw [rescaledJohanssonIntegrand]
  by_cases hs2 : |s₂| ≤ Real.pi * (N : ℝ) ^ ((1 : ℝ) / 3)
  · simp only [hs2, ↓reduceIte]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    set α := 1 - (N : ℝ) ^ (-(1 : ℝ) / 3); set c_w := (2 - t) + t * (N : ℝ) ^ (-(1 : ℝ) / 3)
    set r := (N : ℝ) ^ (-(1 : ℝ) / 3); set R1 := (N : ℝ) ^ ((1 : ℝ) / 3)
    set y := t * r * s₁; set θ := r * s₂
    set w : ℂ := (c_w : ℂ) + (y : ℂ) * Complex.I; set z : ℂ := joukowskyEllipse t α θ
    set jac : ℂ := (((joukowskyB t α / t * Real.cos θ : ℝ) : ℂ) +
      ((joukowskyA t α / t * Real.sin θ : ℝ) : ℂ) * Complex.I)
    set W : ℂ := ((R1 / t : ℝ) : ℂ) * (w - ((2 - t : ℝ) : ℂ))
    set Z : ℂ := ((R1 / t : ℝ) : ℂ) * (z - ((2 - t : ℝ) : ℂ))
    obtain ⟨hα_lo, hα_hi, _, _, hA_le, _, hgap_lo, hgap_hi, hA_pos, hA_le2, hB_nn, hB_le2⟩ :=
      edge_contour_geometry ht0 ht1 hN hN_lo
    change 1 - t / 4 ≤ α at hα_lo; change α ≤ 1 at hα_hi; change joukowskyA t α ≤ 2 - t at hA_le
    change (1 / 2) * (t * r) ≤ (2 - t) - joukowskyA t α at hgap_lo
    change (2 - t) - joukowskyA t α ≤ 2 * (t * r) at hgap_hi
    change 0 < joukowskyA t α at hA_pos; change joukowskyA t α ≤ 2 at hA_le2
    change 0 ≤ joukowskyB t α at hB_nn; change joukowskyB t α ≤ 2 at hB_le2
    have hrR1 : r * R1 = 1 := by dsimp only [r, R1]; rw [← Real.rpow_add hNpos]; norm_num
    have hR1_ge1 : 1 ≤ R1 := Real.one_le_rpow hN1 (by norm_num)
    have hθ_mem : θ ∈ Set.Icc (-Real.pi) Real.pi := by
      rw [Set.mem_Icc, ← abs_le,
        show |θ| = r * |s₂| by rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hNpos _)]]
      calc r * |s₂| ≤ r * (Real.pi * R1) :=
            mul_le_mul_of_nonneg_left hs2 (Real.rpow_pos_of_pos hNpos _).le
        _ = Real.pi := by linear_combination Real.pi * hrR1
    have hW_re : W.re = 1 := by
      dsimp only [W, w, c_w]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.add_re, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      have : R1 / t * (2 - t + t * r - (2 - t)) = r * R1 := by field_simp [ht0.ne']; ring
      rw [this, hrR1]
    set lam := 1 - Real.cos θ
    have hlam_nn : 0 ≤ lam := by dsimp only [lam]; linarith [Real.cos_le_one θ]
    set rr := (R1 / t) * (((2 - t) - joukowskyA t α) + joukowskyA t α * lam)
    have hZ_re : Z.re = -rr := by
      dsimp only [Z, z, rr, lam]
      simp only [joukowskyEllipse_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re, Complex.add_re, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
        add_zero]
      ring
    have hrr_lo : 1 / 2 ≤ rr := by
      dsimp only [rr]
      have h1 : (R1 / t) * ((1 / 2) * (t * r)) = 1 / 2 := by
        have h' : (R1 / t) * ((1 / 2) * (t * r)) = (1 / 2) * (r * R1) := by
          field_simp [ht0.ne']
        rw [h', hrR1, mul_one]
      have h2 := mul_le_mul_of_nonneg_left
        (show (1 / 2) * (t * r) ≤ ((2 - t) - joukowskyA t α) + joukowskyA t α * lam by
          nlinarith [hgap_lo, mul_nonneg hA_pos.le hlam_nn])
        (div_nonneg (Real.rpow_pos_of_pos hNpos ((1 : ℝ) / 3)).le ht0.le)
      linarith only [h1, h2]
    have hrr_hi : rr ≤ 2 + (2 / t) * (R1 * lam) := by
      dsimp only [rr]
      have h1 : (R1 / t) * (2 * (t * r)) = 2 := by
        have h' : (R1 / t) * (2 * (t * r)) = 2 * (r * R1) := by field_simp [ht0.ne']
        rw [h', hrR1, mul_one]
      have h2 : (R1 / t) * (joukowskyA t α * lam) ≤ (2 / t) * (R1 * lam) := by
        have : (R1 / t) * (joukowskyA t α * lam) = joukowskyA t α * (R1 * lam / t) := by ring
        rw [this]
        exact (mul_le_mul_of_nonneg_right hA_le2 (by positivity)).trans_eq (by ring)
      have h3 := mul_le_mul_of_nonneg_left hgap_hi
        (div_nonneg (Real.rpow_pos_of_pos hNpos ((1 : ℝ) / 3)).le ht0.le)
      linarith only [h1, h2, h3,
        show (R1 / t) * (((2 - t) - joukowskyA t α) + joukowskyA t α * lam) =
          (R1 / t) * ((2 - t) - joukowskyA t α) + (R1 / t) * (joukowskyA t α * lam) by ring]
    have hWZ_norm : 1 ≤ ‖W - Z‖ := by
      have hre : 1 ≤ (W - Z).re := by rw [Complex.sub_re, hW_re, hZ_re]; linarith
      exact hre.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
    have hjac_norm : ‖jac‖ ≤ 4 / t := by
      dsimp only [jac]
      calc ‖((joukowskyB t α / t * Real.cos θ : ℝ) : ℂ) +
              ((joukowskyA t α / t * Real.sin θ : ℝ) : ℂ) * Complex.I‖
          ≤ ‖((joukowskyB t α / t * Real.cos θ : ℝ) : ℂ)‖ +
              ‖((joukowskyA t α / t * Real.sin θ : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |joukowskyB t α / t * Real.cos θ| + |joukowskyA t α / t * Real.sin θ| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 2 / t + 2 / t := by
            rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hB_nn ht0.le),
              abs_of_nonneg (div_nonneg hA_pos.le ht0.le)]
            have h1 := mul_le_mul (div_le_div_of_nonneg_right hB_le2 ht0.le)
              (Real.abs_cos_le_one θ) (abs_nonneg _) (by positivity)
            have h2 := mul_le_mul (div_le_div_of_nonneg_right hA_le2 ht0.le)
              (Real.abs_sin_le_one θ) (abs_nonneg _) (by positivity)
            linarith
        _ = 4 / t := by ring
    have hphase_norm :
        ‖Complex.exp (((N : ℂ) / (2 * (t : ℂ))) * ((w - 2) ^ 2 - (z - 2) ^ 2)) *
          (∏ m : Fin N, ((w - (a m : ℂ)) / (z - (a m : ℂ))))‖ =
        Real.exp ((N : ℝ) * (empiricalRePhase t a w - empiricalRePhase t a ((2 - t : ℝ) : ℂ)) -
          (N : ℝ) * (empiricalRePhase t a z - empiricalRePhase t a ((2 - t : ℝ) : ℂ))) := by
      have hw_av : ∀ m : Fin N, w ≠ (a m : ℂ) := fun m h0 ↦ by
        have hre := congrArg Complex.re h0
        simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, mul_zero] at hre
        have : a m ≤ 2 * Real.sqrt (1 - t) + t ^ 2 / 64 := (abs_le.mp (ha_supp m)).2
        have h2s := two_sub_t_sub_two_sqrt_ge ht0 (by linarith)
        have : 0 < t * r := by positivity
        nlinarith [sq_nonneg t]
      have hz_av : ∀ m : Fin N, z ≠ (a m : ℂ) := fun m h0 ↦ by
        have hge := norm_sub_a_ge_of_mem_exteriorCompact ha_supp
          (joukowskyEllipse_mem_exteriorCompact ht0 ht1 hα_lo hα_hi θ) m
        change t ^ 2 / 64 ≤ ‖z - (a m : ℂ)‖ at hge
        rw [h0, sub_self, norm_zero] at hge
        have : (0 : ℝ) < t ^ 2 / 64 := by positivity
        linarith
      have hsplit : Complex.exp (((N : ℂ) / (2 * (t : ℂ))) * ((w - 2) ^ 2 - (z - 2) ^ 2)) *
            (∏ m : Fin N, ((w - (a m : ℂ)) / (z - (a m : ℂ)))) =
          (Complex.exp (((N : ℂ) / (2 * (t : ℂ))) * (w - 2) ^ 2) *
              ∏ m : Fin N, (w - (a m : ℂ))) /
            (Complex.exp (((N : ℂ) / (2 * (t : ℂ))) * (z - 2) ^ 2) *
              ∏ m : Fin N, (z - (a m : ℂ))) := by
        rw [Finset.prod_div_distrib, mul_div_mul_comm, ← Complex.exp_sub]; congr 2; ring
      rw [hsplit, norm_div, norm_exp_mul_prod_eq_exp_empiricalRePhase hN a hw_av,
        norm_exp_mul_prod_eq_exp_empiricalRePhase hN a hz_av, ← Real.exp_sub]
      congr 1; ring
    have hv_up := empiricalRePhase_vertical_upper ht0 ht1 hN ha_supp hδ₀_nn hη_nn hδ₀ hη
      hN_lo hglob h3pt y
    change (N : ℝ) * (empiricalRePhase t a w - empiricalRePhase t a ((2 - t : ℝ) : ℂ)) ≤
      2 - (t ^ 3 / 2176) * (N : ℝ) ^ ((2 : ℝ) / 3) * y ^ 2 at hv_up
    have he_lo := empiricalRePhase_ellipse_lower ht0 ht1 hN ha_supp hδ₀_nn hη_nn hδ₀ hη
      hN_lo hglob h3pt hθ_mem
    change -2 + (1 / 4) * (N : ℝ) ^ ((2 : ℝ) / 3) * lam +
        (3 / (8 * t)) * (N : ℝ) * lam ^ 2 ≤
      (N : ℝ) * (empiricalRePhase t a z - empiricalRePhase t a ((2 - t : ℝ) : ℂ)) at he_lo
    have hN23_y2 : (t ^ 3 / 2176) * (N : ℝ) ^ ((2 : ℝ) / 3) * y ^ 2 = (t ^ 5 / 2176) * s₁ ^ 2 := by
      have hp : (N : ℝ) ^ ((2 : ℝ) / 3) * r ^ 2 = 1 := by
        dsimp only [r]; rw [sq, ← mul_assoc, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
      dsimp only [y]; linear_combination (t ^ 5 / 2176 * s₁ ^ 2) * hp
    have hN23_lam : (1 / 20) * s₂ ^ 2 ≤ (1 / 4) * (N : ℝ) ^ ((2 : ℝ) / 3) * lam := by
      have hp : (N : ℝ) ^ ((2 : ℝ) / 3) * r ^ 2 = 1 := by
        dsimp only [r]; rw [sq, ← mul_assoc, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
      have h1 := mul_le_mul_of_nonneg_left (one_sub_cos_ge_sq_div_five hθ_mem)
        (by positivity : 0 ≤ (1 / 4) * (N : ℝ) ^ ((2 : ℝ) / 3))
      have h2 : (1 / 4) * (N : ℝ) ^ ((2 : ℝ) / 3) * (θ ^ 2 / 5) = (1 / 20) * s₂ ^ 2 := by
        dsimp only [θ]; linear_combination ((1 / 20) * s₂ ^ 2) * hp
      linarith only [h1, h2]
    have huv_bd : -v - u * rr - (3 / (8 * t)) * (N : ℝ) * lam ^ 2 ≤
        (5 / 2) * |s| + (8 / (3 * t)) * s ^ 2 - (1 / 2) * (u + v) := by
      have hv_bd : -v ≤ (1 / 2) * |s| - (1 / 2) * v := by
        rcases le_total 0 v with h | h
        · linarith [abs_nonneg s]
        · linarith [neg_abs_le s]
      have hu_bd : -u * rr - (3 / (8 * t)) * (N : ℝ) * lam ^ 2 ≤
          2 * |s| + (8 / (3 * t)) * s ^ 2 - (1 / 2) * u := by
        rcases le_total 0 u with h | h
        · have h1 : (1 / 2) * u ≤ u * rr :=
            (mul_le_mul_of_nonneg_right hrr_lo h).trans_eq (mul_comm rr u)
          have h2 : 0 ≤ (3 / (8 * t)) * (N : ℝ) * lam ^ 2 := by positivity
          have h3 : 0 ≤ 2 * |s| + (8 / (3 * t)) * s ^ 2 := by positivity
          linarith only [h1, h2, h3]
        · have hnegu : -u ≤ |s| := by linarith [neg_abs_le s]
          have h1 : -u * rr ≤ |s| * (2 + (2 / t) * (R1 * lam)) :=
            mul_le_mul hnegu hrr_hi (by linarith only [hrr_lo]) (abs_nonneg s)
          have hN_eq : (N : ℝ) * lam ^ 2 = R1 * (R1 * lam) ^ 2 := by
            have h3 : R1 ^ 3 = (N : ℝ) := by
              dsimp only [R1]; rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
            linear_combination -lam ^ 2 * h3
          have hN_ge : (R1 * lam) ^ 2 ≤ (N : ℝ) * lam ^ 2 := by
            rw [hN_eq]; exact le_mul_of_one_le_left (sq_nonneg _) hR1_ge1
          have hsq_cs : 0 ≤ (3 * (R1 * lam) - 8 * |s|) ^ 2 / (24 * t) := by positivity
          have hexp_cs : (3 * (R1 * lam) - 8 * |s|) ^ 2 / (24 * t) =
              (3 / (8 * t)) * (R1 * lam) ^ 2 - (2 / t) * |s| * (R1 * lam) +
                (8 / (3 * t)) * s ^ 2 := by
            rw [← sq_abs s]; field_simp [ht0.ne']; ring
          have h38 := mul_le_mul_of_nonneg_left hN_ge (by positivity : 0 ≤ 3 / (8 * t))
          linarith only [h, h1, hsq_cs, hexp_cs, h38]
      linarith only [hv_bd, hu_bd]
    have hnum_norm :
        ‖Complex.exp (((N : ℂ) / (2 * (t : ℂ))) * ((w - 2) ^ 2 - (z - 2) ^ 2) -
            (v : ℂ) * W + (u : ℂ) * Z) *
          (∏ m : Fin N, ((w - (a m : ℂ)) / (z - (a m : ℂ))))‖ ≤
        Real.exp (4 + (5 / 2) * |s| + (8 / (3 * t)) * s ^ 2) *
          Real.exp (-(1 / 2) * (u + v)) *
          Real.exp (-(t ^ 5 / 2176) * s₁ ^ 2) * Real.exp (-(1 / 20) * s₂ ^ 2) := by
      have hfac : Complex.exp (((N : ℂ) / (2 * (t : ℂ))) * ((w - 2) ^ 2 - (z - 2) ^ 2) -
            (v : ℂ) * W + (u : ℂ) * Z) *
          (∏ m : Fin N, ((w - (a m : ℂ)) / (z - (a m : ℂ)))) =
          (Complex.exp (((N : ℂ) / (2 * (t : ℂ))) * ((w - 2) ^ 2 - (z - 2) ^ 2)) *
            (∏ m : Fin N, ((w - (a m : ℂ)) / (z - (a m : ℂ))))) *
          Complex.exp (-((v : ℂ) * W) + (u : ℂ) * Z) := by
        rw [mul_right_comm, ← Complex.exp_add]; congr 2; ring
      rw [hfac, norm_mul, hphase_norm, Complex.norm_exp, ← Real.exp_add]
      have hre_uv : (-((v : ℂ) * W) + (u : ℂ) * Z).re = -v - u * rr := by
        simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, hW_re, hZ_re]; ring
      rw [hre_uv, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      linarith only [hv_up, he_lo, hN23_y2, hN23_lam, huv_bd]
    rw [norm_div, norm_mul]
    calc ‖Complex.exp (((N : ℂ) / (2 * (t : ℂ))) * ((w - 2) ^ 2 - (z - 2) ^ 2) -
              (v : ℂ) * W + (u : ℂ) * Z) *
            (∏ m : Fin N, ((w - (a m : ℂ)) / (z - (a m : ℂ))))‖ * ‖jac‖ / ‖W - Z‖
        ≤ ‖Complex.exp (((N : ℂ) / (2 * (t : ℂ))) * ((w - 2) ^ 2 - (z - 2) ^ 2) -
              (v : ℂ) * W + (u : ℂ) * Z) *
            (∏ m : Fin N, ((w - (a m : ℂ)) / (z - (a m : ℂ))))‖ * ‖jac‖ / 1 :=
          div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            zero_lt_one hWZ_norm
      _ = ‖jac‖ * ‖Complex.exp (((N : ℂ) / (2 * (t : ℂ))) * ((w - 2) ^ 2 - (z - 2) ^ 2) -
              (v : ℂ) * W + (u : ℂ) * Z) *
            (∏ m : Fin N, ((w - (a m : ℂ)) / (z - (a m : ℂ))))‖ := by rw [div_one, mul_comm]
      _ ≤ (4 / t) * (Real.exp (4 + (5 / 2) * |s| + (8 / (3 * t)) * s ^ 2) *
            Real.exp (-(1 / 2) * (u + v)) *
            Real.exp (-(t ^ 5 / 2176) * s₁ ^ 2) * Real.exp (-(1 / 20) * s₂ ^ 2)) :=
          mul_le_mul hjac_norm hnum_norm (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · simp only [hs2, ↓reduceIte, norm_zero]; positivity

private lemma measurable_rescaledJohanssonIntegrand (t : ℝ) {N : ℕ} (a : Fin N → ℝ) :
    Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      rescaledJohanssonIntegrand t a p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hfn : (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      rescaledJohanssonIntegrand t a p.1.1 p.1.2 p.2.1 p.2.2) =
      fun p ↦ if |p.2.2| ≤ Real.pi * (N : ℝ) ^ ((1 : ℝ) / 3) then
        let α := 1 - (N : ℝ) ^ (-(1 : ℝ) / 3)
        let c_w := (2 - t) + t * (N : ℝ) ^ (-(1 : ℝ) / 3)
        let y := t * (N : ℝ) ^ (-(1 : ℝ) / 3) * p.2.1
        let θ := (N : ℝ) ^ (-(1 : ℝ) / 3) * p.2.2
        let w : ℂ := (c_w : ℂ) + (y : ℂ) * Complex.I
        let z : ℂ := ((joukowskyA t α * Real.cos θ : ℝ) : ℂ) +
          ((joukowskyB t α * Real.sin θ : ℝ) : ℂ) * Complex.I
        let jac : ℂ := (((joukowskyB t α / t * Real.cos θ : ℝ) : ℂ) +
          ((joukowskyA t α / t * Real.sin θ : ℝ) : ℂ) * Complex.I)
        let W : ℂ := (((N : ℝ) ^ ((1 : ℝ) / 3) / t : ℝ) : ℂ) * (w - ((2 - t : ℝ) : ℂ))
        let Z : ℂ := (((N : ℝ) ^ ((1 : ℝ) / 3) / t : ℝ) : ℂ) * (z - ((2 - t : ℝ) : ℂ))
        Complex.exp (((N : ℂ) / (2 * (t : ℂ))) * ((w - 2) ^ 2 - (z - 2) ^ 2) -
            (p.1.2 : ℂ) * W + (p.1.1 : ℂ) * Z) *
          (∏ m : Fin N, ((w - (a m : ℂ)) / (z - (a m : ℂ)))) * jac / (W - Z)
      else 0 := funext fun p ↦ by simp only [rescaledJohanssonIntegrand, joukowskyEllipse_def]
  rw [hfn]
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_le
      (continuous_abs.measurable.comp (measurable_snd.comp measurable_snd)) measurable_const
  · fun_prop

private lemma integrable_rescaledJohanssonIntegrand {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8)
    {N : ℕ} (hN : 0 < N) {a : Fin N → ℝ}
    (ha_supp : ∀ m, |a m| ≤ 2 * Real.sqrt (1 - t) + t ^ 2 / 64)
    {δ₀ η : ℝ} (hδ₀_nn : 0 ≤ δ₀) (hη_nn : 0 ≤ η)
    (hδ₀ : δ₀ ≤ t ^ 9 / 10 ^ 10) (hη : η ≤ t ^ 3 / 10 ^ 5)
    (hN_lo : (32 / t ^ 2) ^ 4 ≤ (N : ℝ))
    (hglob : ∀ ζ ∈ exteriorCompact t, ‖empiricalCauchy a ζ - scaledSemicircleCauchy t ζ‖ ≤ δ₀)
    (h3pt : ∀ j : Fin 3, (N : ℝ) ^ ((2 : ℝ) / 3) *
      ‖empiricalCauchy a (((2 - t : ℝ) : ℂ) + (((j : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ)) -
        scaledSemicircleCauchy t (((2 - t : ℝ) : ℂ) +
          (((j : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ))‖ ≤ η)
    (u v : ℝ) :
    Integrable (fun q : ℝ × ℝ ↦ rescaledJohanssonIntegrand t a u v q.1 q.2)
      (volume.prod volume) := by
  set s := min u v
  set C := (4 / t) * Real.exp (4 + (5 / 2) * |s| + (8 / (3 * t)) * s ^ 2) *
    Real.exp (-(1 / 2) * (u + v))
  have hdom : Integrable (fun q : ℝ × ℝ ↦
      C * (Real.exp (-(t ^ 5 / 2176) * q.1 ^ 2) * Real.exp (-(1 / 20) * q.2 ^ 2)))
      (volume.prod volume) :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < t ^ 5 / 2176)).mul_prod
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 20))).const_mul C
  refine hdom.mono' ?_ (ae_of_all _ fun q ↦ ?_)
  · have hpair : Measurable (fun q : ℝ × ℝ ↦ ((u, v), q)) :=
      measurable_const.prodMk measurable_id
    exact ((measurable_rescaledJohanssonIntegrand t a).comp hpair).aestronglyMeasurable
  · exact (norm_rescaledJohanssonIntegrand_le ht0 ht1 hN ha_supp hδ₀_nn hη_nn hδ₀ hη
      hN_lo hglob h3pt (min_le_left u v) (min_le_right u v) q.1 q.2).trans_eq (mul_assoc _ _ _)

private lemma measurable_uncurry_gaugedJohanssonKernel {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8)
    {N : ℕ} (hN : 0 < N) {a : Fin N → ℝ} (ha : Function.Injective a)
    (ha_supp : ∀ m, |a m| ≤ 2 * Real.sqrt (1 - t) + t ^ 2 / 64)
    {δ₀ η : ℝ} (hδ₀_nn : 0 ≤ δ₀) (hη_nn : 0 ≤ η)
    (hδ₀ : δ₀ ≤ t ^ 9 / 10 ^ 10) (hη : η ≤ t ^ 3 / 10 ^ 5)
    (hN_lo : (32 / t ^ 2) ^ 4 ≤ (N : ℝ))
    (hglob : ∀ ζ ∈ exteriorCompact t, ‖empiricalCauchy a ζ - scaledSemicircleCauchy t ζ‖ ≤ δ₀)
    (h3pt : ∀ j : Fin 3, (N : ℝ) ^ ((2 : ℝ) / 3) *
      ‖empiricalCauchy a (((2 - t : ℝ) : ℂ) + (((j : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ)) -
        scaledSemicircleCauchy t (((2 - t : ℝ) : ℂ) +
          (((j : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ))‖ ≤ η) :
    Measurable (Function.uncurry (gaugedJohanssonKernel t a)) := by
  have heq : Function.uncurry (gaugedJohanssonKernel t a) =
      fun p : ℝ × ℝ ↦ ((2 * Real.pi) ^ 2)⁻¹ *
        (∫ q : ℝ × ℝ, rescaledJohanssonIntegrand t a p.1 p.2 q.1 q.2 ∂(volume.prod volume)).re := by
    ext ⟨u, v⟩
    rw [Function.uncurry, gaugedJohanssonKernel_eq_rescaled_integral ht0 ht1 hN hN_lo ha ha_supp,
      MeasureTheory.integral_prod _ (integrable_rescaledJohanssonIntegrand ht0 ht1 hN ha_supp
        hδ₀_nn hη_nn hδ₀ hη hN_lo hglob h3pt u v)]
  rw [heq]
  have hsm : StronglyMeasurable (fun p : ℝ × ℝ ↦
      ∫ q : ℝ × ℝ, rescaledJohanssonIntegrand t a p.1 p.2 q.1 q.2 ∂(volume.prod volume)) :=
    (measurable_rescaledJohanssonIntegrand t a).stronglyMeasurable.integral_prod_right'
  exact measurable_const.mul (Complex.continuous_re.measurable.comp hsm.measurable)

/-- **Uniform exponential right-tail bound for the gauged Johansson kernel**: for all `u, v ≥ s`,
`|gaugedJohanssonKernel t a u v| ≤ B(t, s) * exp(-(1 / 2) * (u + v))` with an explicit constant
`B(t, s)` independent of `N`, `a`, `u`, `v`. -/
theorem abs_gaugedJohanssonKernel_le_exp {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8)
    {N : ℕ} (hN : 0 < N) {a : Fin N → ℝ} (ha : Function.Injective a)
    (ha_supp : ∀ m, |a m| ≤ 2 * Real.sqrt (1 - t) + t ^ 2 / 64)
    {δ₀ η : ℝ} (hδ₀_nn : 0 ≤ δ₀) (hη_nn : 0 ≤ η)
    (hδ₀ : δ₀ ≤ t ^ 9 / 10 ^ 10) (hη : η ≤ t ^ 3 / 10 ^ 5)
    (hN_lo : (32 / t ^ 2) ^ 4 ≤ (N : ℝ))
    (hglob : ∀ ζ ∈ exteriorCompact t, ‖empiricalCauchy a ζ - scaledSemicircleCauchy t ζ‖ ≤ δ₀)
    (h3pt : ∀ j : Fin 3, (N : ℝ) ^ ((2 : ℝ) / 3) *
      ‖empiricalCauchy a (((2 - t : ℝ) : ℂ) + (((j : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ)) -
        scaledSemicircleCauchy t (((2 - t : ℝ) : ℂ) +
          (((j : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ))‖ ≤ η)
    {s u v : ℝ} (hu : s ≤ u) (hv : s ≤ v) :
    |gaugedJohanssonKernel t a u v| ≤
      (((2 * Real.pi) ^ 2)⁻¹ * (4 / t) * Real.exp (4 + (5 / 2) * |s| + (8 / (3 * t)) * s ^ 2) *
        Real.sqrt (Real.pi / (t ^ 5 / 2176)) * Real.sqrt (Real.pi / (1 / 20))) *
        Real.exp (-(1 / 2) * (u + v)) := by
  have hint := integrable_rescaledJohanssonIntegrand ht0 ht1 hN ha_supp hδ₀_nn hη_nn hδ₀ hη
    hN_lo hglob h3pt u v
  rw [gaugedJohanssonKernel_eq_rescaled_integral ht0 ht1 hN hN_lo ha ha_supp,
    ← MeasureTheory.integral_prod _ hint, abs_mul, abs_of_nonneg (by positivity)]
  set C := (4 / t) * Real.exp (4 + (5 / 2) * |s| + (8 / (3 * t)) * s ^ 2) *
    Real.exp (-(1 / 2) * (u + v))
  have hdom : Integrable (fun q : ℝ × ℝ ↦
      C * (Real.exp (-(t ^ 5 / 2176) * q.1 ^ 2) * Real.exp (-(1 / 20) * q.2 ^ 2)))
      (volume.prod volume) :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < t ^ 5 / 2176)).mul_prod
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 20))).const_mul C
  have hbound : |(∫ q : ℝ × ℝ,
        rescaledJohanssonIntegrand t a u v q.1 q.2 ∂(volume.prod volume)).re| ≤
      C * (Real.sqrt (Real.pi / (t ^ 5 / 2176)) * Real.sqrt (Real.pi / (1 / 20))) := by
    calc |(∫ q : ℝ × ℝ, rescaledJohanssonIntegrand t a u v q.1 q.2 ∂(volume.prod volume)).re|
        ≤ ‖∫ q : ℝ × ℝ, rescaledJohanssonIntegrand t a u v q.1 q.2 ∂(volume.prod volume)‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ∫ q : ℝ × ℝ, ‖rescaledJohanssonIntegrand t a u v q.1 q.2‖ ∂(volume.prod volume) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ q : ℝ × ℝ, C * (Real.exp (-(t ^ 5 / 2176) * q.1 ^ 2) * Real.exp (-(1 / 20) * q.2 ^ 2))
            ∂(volume.prod volume) :=
          integral_mono hint.norm hdom fun q ↦
            (norm_rescaledJohanssonIntegrand_le ht0 ht1 hN ha_supp hδ₀_nn hη_nn hδ₀ hη
              hN_lo hglob h3pt hu hv q.1 q.2).trans_eq (by ring)
      _ = C * (Real.sqrt (Real.pi / (t ^ 5 / 2176)) * Real.sqrt (Real.pi / (1 / 20))) := by
          rw [integral_const_mul,
            show (∫ q : ℝ × ℝ, Real.exp (-(t ^ 5 / 2176) * q.1 ^ 2) *
                Real.exp (-(1 / 20) * q.2 ^ 2) ∂(volume.prod volume)) =
              (∫ x : ℝ, Real.exp (-(t ^ 5 / 2176) * x ^ 2)) *
                (∫ y : ℝ, Real.exp (-(1 / 20) * y ^ 2)) from
              integral_prod_mul (fun x : ℝ ↦ Real.exp (-(t ^ 5 / 2176) * x ^ 2))
                (fun y : ℝ ↦ Real.exp (-(1 / 20) * y ^ 2)),
            integral_gaussian, integral_gaussian]
  exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq (by dsimp only [C]; ring)

/-! ### Section 2: Cubic Phase Convergence and Pointwise Convergence to the Airy Kernel -/

private lemma tendsto_rpow_neg_of_tendsto_nat {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n ↦ (N n : ℝ) ^ (-p)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hp).comp (tendsto_natCast_atTop_atTop.comp hN)

/-- Complex cubic phase convergence at the soft edge `2 - t`: if `(N n)^{1/3} / t * ξ n → L`,
then the complex phase along the segment `2 - t → 2 - t + ξ n` converges to `L³ / 3`. -/
private lemma complex_phase_tendsto_cubic {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {a : ∀ n, Fin (N n) → ℝ}
    (ha_supp : ∀ n m, |a n m| ≤ 2 * Real.sqrt (1 - t) + t ^ 2 / 64)
    {δ₀ η : ℕ → ℝ} (hδ₀_nn : ∀ n, 0 ≤ δ₀ n)
    (hδ₀_lim : Tendsto δ₀ atTop (𝓝 0)) (hη_lim : Tendsto η atTop (𝓝 0))
    (hglob : ∀ n, ∀ ζ ∈ exteriorCompact t,
      ‖empiricalCauchy (a n) ζ - scaledSemicircleCauchy t ζ‖ ≤ δ₀ n)
    (h3pt : ∀ n (j : Fin 3), (N n : ℝ) ^ ((2 : ℝ) / 3) *
      ‖empiricalCauchy (a n)
          (((2 - t : ℝ) : ℂ) + (((j : ℝ) * (N n : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ)) -
        scaledSemicircleCauchy t
          (((2 - t : ℝ) : ℂ) + (((j : ℝ) * (N n : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ))‖ ≤ η n)
    {ξ : ℕ → ℂ} {L : ℂ}
    (hξ_lim : Tendsto (fun n ↦ (((N n : ℝ) ^ ((1 : ℝ) / 3) / t : ℝ) : ℂ) * ξ n) atTop (𝓝 L)) :
    Tendsto (fun n ↦
        ((N n : ℂ) / (2 * (t : ℂ))) * ((((2 - t : ℝ) : ℂ) + ξ n - 2) ^ 2 -
            (((2 - t : ℝ) : ℂ) - 2) ^ 2) +
          (N n : ℂ) * ∫ u in (0 : ℝ)..1,
            empiricalCauchy (a n) (((2 - t : ℝ) : ℂ) + (u : ℂ) * ξ n) * ξ n)
      atTop (𝓝 (L ^ 3 / 3)) := by
  set z₀ : ℂ := ((2 - t : ℝ) : ℂ)
  set R : ℝ := t ^ 2 / 8
  have hR : 0 < R := by dsimp only [R]; positivity
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have hN_ev : ∀ᶠ n in atTop, 0 < N n ∧ (32 / t ^ 2) ^ 4 ≤ (N n : ℝ) := by
    have h1 := (tendsto_natCast_atTop_atTop.comp hN).eventually_ge_atTop (max 1 ((32 / t ^ 2) ^ 4))
    filter_upwards [h1] with n hn
    exact ⟨Nat.cast_pos.mp (lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hn)),
      (le_max_right _ _).trans hn⟩
  have hξ_norm_lim : Tendsto (fun n ↦ ((N n : ℝ) ^ ((1 : ℝ) / 3) / t) * ‖ξ n‖) atTop (𝓝 ‖L‖) := by
    have h1 := hξ_lim.norm
    refine h1.congr' ?_
    filter_upwards [hN_ev] with n ⟨hn, _⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (div_nonneg (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).le ht0.le)]
  have hξ_zero : Tendsto (fun n ↦ ‖ξ n‖) atTop (𝓝 0) := by
    have ht0_lim : Tendsto (fun n ↦ t * (N n : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_of_tendsto_nat hN (by norm_num : (0 : ℝ) < 1 / 3)).const_mul t
      simpa only [neg_div, mul_zero] using h
    have h1 := ht0_lim.mul hξ_norm_lim
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [hN_ev] with n ⟨hn, _⟩
    have hNpos : (0 : ℝ) < N n := Nat.cast_pos.mpr hn
    have hp : (N n : ℝ) ^ (-(1 : ℝ) / 3) * (N n : ℝ) ^ ((1 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add hNpos]; norm_num
    calc t * (N n : ℝ) ^ (-(1 : ℝ) / 3) * ((N n : ℝ) ^ ((1 : ℝ) / 3) / t * ‖ξ n‖)
        = ((N n : ℝ) ^ (-(1 : ℝ) / 3) * (N n : ℝ) ^ ((1 : ℝ) / 3)) * ‖ξ n‖ := by
          field_simp [ht0.ne']
      _ = ‖ξ n‖ := by rw [hp, one_mul]
  have hξ_small : ∀ᶠ n in atTop, ‖ξ n‖ ≤ R / 2 :=
    (hξ_zero.eventually (gt_mem_nhds (half_pos hR))).mono fun _ h ↦ h.le
  have hsc_diff : DifferentiableOn ℂ (scaledSemicircleCauchy t) (Metric.closedBall z₀ R) :=
    (differentiableOn_scaledSemicircleCauchy (by linarith)).mono fun ζ hζ ↦
      ne_ofReal_of_mem_exteriorCompact ht0 (closedBall_saddle_subset_exteriorCompact ht0 ht1 hζ)
  have hsc_bd : ∀ ζ ∈ Metric.closedBall z₀ R, ‖scaledSemicircleCauchy t ζ‖ ≤ 32 / t ^ 2 :=
    fun ζ hζ ↦ norm_scaledSemicircleCauchy_le ht0 (by linarith)
      (closedBall_saddle_subset_exteriorCompact ht0 ht1 hζ)
  have hcub_lim : Tendsto (fun n ↦
      (((N n : ℝ) ^ ((1 : ℝ) / 3) / t : ℝ) : ℂ) ^ 3 * ξ n ^ 3 / 3) atTop (𝓝 (L ^ 3 / 3)) := by
    have h1 := (hξ_lim.pow 3).div_const (3 : ℂ)
    exact h1.congr fun n ↦ by rw [mul_pow]
  have hrem_zero : Tendsto (fun n ↦
      (((N n : ℂ) / (2 * (t : ℂ))) * ((z₀ + ξ n - 2) ^ 2 - (z₀ - 2) ^ 2) +
        (N n : ℂ) * ∫ u in (0 : ℝ)..1, empiricalCauchy (a n) (z₀ + (u : ℂ) * ξ n) * ξ n) -
      (((N n : ℝ) ^ ((1 : ℝ) / 3) / t : ℝ) : ℂ) ^ 3 * ξ n ^ 3 / 3) atTop (𝓝 0) := by
    let B : ℕ → ℝ := fun n ↦
      2 * (32 / t ^ 2) * (N n : ℝ) * ‖ξ n‖ ^ 4 / R ^ 3 +
      η n * (N n : ℝ) ^ ((1 : ℝ) / 3) * ‖ξ n‖ +
      ((4 * η n * (N n : ℝ) ^ (-(1 : ℝ) / 12) +
          48 * δ₀ n / R ^ 3 * (N n : ℝ) ^ (-(1 : ℝ) / 6)) / 2) *
        (N n : ℝ) ^ ((2 : ℝ) / 3) * ‖ξ n‖ ^ 2 +
      ((4 * η n * (N n : ℝ) ^ (-(1 : ℝ) / 6) +
          80 * δ₀ n / R ^ 3 * (N n : ℝ) ^ (-(1 : ℝ) / 4)) / 6) *
        (N n : ℝ) * ‖ξ n‖ ^ 3 +
      2 * δ₀ n * (N n : ℝ) * ‖ξ n‖ ^ 4 / R ^ 3
    have hB_lim : Tendsto B atTop (𝓝 0) := by
      have hN13_ξ : Tendsto (fun n ↦ (N n : ℝ) ^ ((1 : ℝ) / 3) * ‖ξ n‖) atTop (𝓝 (t * ‖L‖)) := by
        refine (hξ_norm_lim.const_mul t).congr fun n ↦ ?_; field_simp [ht0.ne']
      have hN23_ξ2 : Tendsto (fun n ↦ (N n : ℝ) ^ ((2 : ℝ) / 3) * ‖ξ n‖ ^ 2)
          atTop (𝓝 ((t * ‖L‖) ^ 2)) := by
        refine (hN13_ξ.pow 2).congr' ?_
        filter_upwards [hN_ev] with n ⟨hn, _⟩
        rw [mul_pow, ← Real.rpow_natCast ((N n : ℝ) ^ _),
          ← Real.rpow_mul (Nat.cast_pos.mpr hn).le]; norm_num
      have hN_ξ3 : Tendsto (fun n ↦ (N n : ℝ) * ‖ξ n‖ ^ 3) atTop (𝓝 ((t * ‖L‖) ^ 3)) := by
        refine (hN13_ξ.pow 3).congr' ?_
        filter_upwards [hN_ev] with n ⟨hn, _⟩
        rw [mul_pow, ← Real.rpow_natCast ((N n : ℝ) ^ _),
          ← Real.rpow_mul (Nat.cast_pos.mpr hn).le]; norm_num
      have hN_ξ4 : Tendsto (fun n ↦ (N n : ℝ) * ‖ξ n‖ ^ 4) atTop (𝓝 0) := by
        have h1 := hN_ξ3.mul hξ_zero; rw [mul_zero] at h1
        exact h1.congr fun n ↦ by ring
      have h12 : Tendsto (fun n ↦ (N n : ℝ) ^ (-(1 : ℝ) / 12)) atTop (𝓝 0) := by
        simpa only [neg_div] using
          tendsto_rpow_neg_of_tendsto_nat hN (by norm_num : (0 : ℝ) < 1 / 12)
      have h6 : Tendsto (fun n ↦ (N n : ℝ) ^ (-(1 : ℝ) / 6)) atTop (𝓝 0) := by
        simpa only [neg_div] using
          tendsto_rpow_neg_of_tendsto_nat hN (by norm_num : (0 : ℝ) < 1 / 6)
      have h4 : Tendsto (fun n ↦ (N n : ℝ) ^ (-(1 : ℝ) / 4)) atTop (𝓝 0) := by
        simpa only [neg_div] using
          tendsto_rpow_neg_of_tendsto_nat hN (by norm_num : (0 : ℝ) < 1 / 4)
      have hT1 : Tendsto (fun n ↦ 2 * (32 / t ^ 2) * (N n : ℝ) * ‖ξ n‖ ^ 4 / R ^ 3)
          atTop (𝓝 0) := by
        have h := (hN_ξ4.const_mul (2 * (32 / t ^ 2))).div_const (R ^ 3)
        rw [mul_zero, zero_div] at h
        exact h.congr fun n ↦ by ring
      have hT2 : Tendsto (fun n ↦ η n * (N n : ℝ) ^ ((1 : ℝ) / 3) * ‖ξ n‖) atTop (𝓝 0) := by
        simpa [mul_assoc] using (hη_lim.mul hN13_ξ)
      have hT3 : Tendsto (fun n ↦ ((4 * η n * (N n : ℝ) ^ (-(1 : ℝ) / 12) +
            48 * δ₀ n / R ^ 3 * (N n : ℝ) ^ (-(1 : ℝ) / 6)) / 2) *
          (N n : ℝ) ^ ((2 : ℝ) / 3) * ‖ξ n‖ ^ 2) atTop (𝓝 0) := by
        have hc : Tendsto (fun n ↦ (4 * η n * (N n : ℝ) ^ (-(1 : ℝ) / 12) +
            48 * δ₀ n / R ^ 3 * (N n : ℝ) ^ (-(1 : ℝ) / 6)) / 2) atTop (𝓝 0) := by
          have ha := ((hη_lim.const_mul 4).mul h12)
          have hb := (((hδ₀_lim.const_mul 48).div_const (R ^ 3)).mul h6)
          simpa using (ha.add hb).div_const 2
        simpa [mul_assoc] using hc.mul hN23_ξ2
      have hT4 : Tendsto (fun n ↦ ((4 * η n * (N n : ℝ) ^ (-(1 : ℝ) / 6) +
            80 * δ₀ n / R ^ 3 * (N n : ℝ) ^ (-(1 : ℝ) / 4)) / 6) *
          (N n : ℝ) * ‖ξ n‖ ^ 3) atTop (𝓝 0) := by
        have hc : Tendsto (fun n ↦ (4 * η n * (N n : ℝ) ^ (-(1 : ℝ) / 6) +
            80 * δ₀ n / R ^ 3 * (N n : ℝ) ^ (-(1 : ℝ) / 4)) / 6) atTop (𝓝 0) := by
          have ha := ((hη_lim.const_mul 4).mul h6)
          have hb := (((hδ₀_lim.const_mul 80).div_const (R ^ 3)).mul h4)
          simpa using (ha.add hb).div_const 6
        simpa [mul_assoc] using hc.mul hN_ξ3
      have hT5 : Tendsto (fun n ↦ 2 * δ₀ n * (N n : ℝ) * ‖ξ n‖ ^ 4 / R ^ 3) atTop (𝓝 0) := by
        have h := ((hδ₀_lim.const_mul 2).mul hN_ξ4).div_const (R ^ 3)
        simpa [mul_assoc] using h
      simpa [B] using (((hT1.add hT2).add hT3).add hT4).add hT5
    refine squeeze_zero_norm' ?_ hB_lim
    filter_upwards [hN_ev, hξ_small] with n ⟨hn, hn_lo⟩ hξn
    have hNpos : (0 : ℝ) < N n := Nat.cast_pos.mpr hn
    set Δ : ℂ → ℂ := fun ζ ↦ empiricalCauchy (a n) ζ - scaledSemicircleCauchy t ζ
    have hball_sub := closedBall_saddle_subset_exteriorCompact ht0 ht1
    have hΔ_diff : DifferentiableOn ℂ Δ (Metric.closedBall z₀ R) := by
      refine DifferentiableOn.sub ?_ hsc_diff
      intro ζ hζ
      rw [show empiricalCauchy (a n) = fun ξ ↦ ((N n : ℂ)⁻¹ * ∑ m : Fin (N n), (ξ - (a n m : ℂ))⁻¹)
        from funext (empiricalCauchy_def (a n))]
      refine DifferentiableWithinAt.const_mul (DifferentiableWithinAt.fun_sum fun m _ ↦ ?_) _
      refine (differentiableWithinAt_id.sub_const _).inv ?_
      have hge := norm_sub_a_ge_of_mem_exteriorCompact (ha_supp n) (hball_sub hζ) m
      intro h0; rw [h0, norm_zero] at hge
      have : (0 : ℝ) < t ^ 2 / 64 := by positivity
      linarith
    have hΔ_bd : ∀ ζ ∈ Metric.closedBall z₀ R, ‖Δ ζ‖ ≤ δ₀ n := fun ζ hζ ↦ hglob n ζ (hball_sub hζ)
    obtain ⟨hNr4, _⟩ := rpow_edge_bounds ht0 hn hn_lo
    set h : ℝ := (N n : ℝ) ^ (-(1 : ℝ) / 4)
    have hh : 0 < h := Real.rpow_pos_of_pos hNpos _
    set ε : ℝ := η n * (N n : ℝ) ^ (-(2 : ℝ) / 3)
    have hε_j (j : Fin 3) : ‖Δ (z₀ + (((j : ℝ) * h : ℝ) : ℂ))‖ ≤ ε := by
      have hmul : (N n : ℝ) ^ (-(2 : ℝ) / 3) * (N n : ℝ) ^ ((2 : ℝ) / 3) = 1 := by
        rw [← Real.rpow_add hNpos]; norm_num
      have h2 := mul_le_mul_of_nonneg_left (h3pt n j) (Real.rpow_pos_of_pos hNpos (-(2 : ℝ) / 3)).le
      rw [← mul_assoc, hmul, one_mul] at h2
      exact h2.trans_eq (mul_comm _ _)
    have h0 : ‖Δ z₀‖ ≤ ε := by have := hε_j 0; simpa using this
    obtain ⟨hd1_raw, hd2_raw⟩ := norm_deriv_and_iteratedDeriv_two_of_three_points
      hR (hδ₀_nn n) hh (by dsimp only [R, h] at hNr4 ⊢; linarith only [hNr4]) hΔ_diff hΔ_bd hε_j
    have htay_sc := norm_integral_taylor3_remainder_le hR (by positivity) hsc_diff hsc_bd hξn
    have htay_Δ := norm_integral_taylor3_remainder_le hR (hδ₀_nn n) hΔ_diff hΔ_bd hξn
    have hmem_seg (u : ℝ) (hu : u ∈ Set.uIcc (0 : ℝ) 1) :
        z₀ + (u : ℂ) * ξ n ∈ Metric.closedBall z₀ R := by
      rw [Set.uIcc_of_le zero_le_one] at hu
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hu.1]
      nlinarith [hu.2, norm_nonneg (ξ n)]
    have hint_sc : IntervalIntegrable (fun u : ℝ ↦
        scaledSemicircleCauchy t (z₀ + (u : ℂ) * ξ n) * ξ n) volume 0 1 :=
      (ContinuousOn.mul (hsc_diff.continuousOn.comp (by fun_prop) hmem_seg)
        continuousOn_const).intervalIntegrable
    have hint_Δ : IntervalIntegrable (fun u : ℝ ↦ Δ (z₀ + (u : ℂ) * ξ n) * ξ n) volume 0 1 :=
      (ContinuousOn.mul (hΔ_diff.continuousOn.comp (by fun_prop) hmem_seg)
        continuousOn_const).intervalIntegrable
    have hsplit_int : (∫ u in (0 : ℝ)..1, empiricalCauchy (a n) (z₀ + (u : ℂ) * ξ n) * ξ n) =
        (∫ u in (0 : ℝ)..1, scaledSemicircleCauchy t (z₀ + (u : ℂ) * ξ n) * ξ n) +
          (∫ u in (0 : ℝ)..1, Δ (z₀ + (u : ℂ) * ξ n) * ξ n) := by
      rw [← intervalIntegral.integral_add hint_sc hint_Δ]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_; dsimp only [Δ]; ring
    have hsc_poly : ((N n : ℂ) / (2 * (t : ℂ))) * ((z₀ + ξ n - 2) ^ 2 - (z₀ - 2) ^ 2) +
        (N n : ℂ) * (scaledSemicircleCauchy t z₀ * ξ n +
          (2 : ℂ)⁻¹ * deriv (scaledSemicircleCauchy t) z₀ * ξ n ^ 2 +
          (6 : ℂ)⁻¹ * iteratedDeriv 2 (scaledSemicircleCauchy t) z₀ * ξ n ^ 3) =
        (((N n : ℝ) ^ ((1 : ℝ) / 3) / t : ℝ) : ℂ) ^ 3 * ξ n ^ 3 / 3 := by
      rw [scaledSemicircleCauchy_saddle ht0 (by linarith),
        deriv_scaledSemicircleCauchy_saddle ht0 (by linarith),
        iteratedDeriv_two_scaledSemicircleCauchy_saddle ht0 (by linarith)]
      have hN3 : (((N n : ℝ) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) ^ 3 = (N n : ℂ) := by
        exact_mod_cast (by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num :
            ((N n : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (N n : ℝ))
      dsimp only [z₀]; push_cast; rw [div_pow, hN3]; field_simp [htc]; ring
    set Rsc := (∫ u in (0 : ℝ)..1, scaledSemicircleCauchy t (z₀ + (u : ℂ) * ξ n) * ξ n) -
      (scaledSemicircleCauchy t z₀ * ξ n +
        (2 : ℂ)⁻¹ * deriv (scaledSemicircleCauchy t) z₀ * ξ n ^ 2 +
        (6 : ℂ)⁻¹ * iteratedDeriv 2 (scaledSemicircleCauchy t) z₀ * ξ n ^ 3)
    set RΔ := (∫ u in (0 : ℝ)..1, Δ (z₀ + (u : ℂ) * ξ n) * ξ n) -
      (Δ z₀ * ξ n + (2 : ℂ)⁻¹ * deriv Δ z₀ * ξ n ^ 2 +
        (6 : ℂ)⁻¹ * iteratedDeriv 2 Δ z₀ * ξ n ^ 3)
    have hdiff_eq :
        (((N n : ℂ) / (2 * (t : ℂ))) * ((z₀ + ξ n - 2) ^ 2 - (z₀ - 2) ^ 2) +
          (N n : ℂ) * ∫ u in (0 : ℝ)..1, empiricalCauchy (a n) (z₀ + (u : ℂ) * ξ n) * ξ n) -
        (((N n : ℝ) ^ ((1 : ℝ) / 3) / t : ℝ) : ℂ) ^ 3 * ξ n ^ 3 / 3 =
        (N n : ℂ) * Rsc + (N n : ℂ) * (Δ z₀ * ξ n) +
          (N n : ℂ) * ((2 : ℂ)⁻¹ * deriv Δ z₀ * ξ n ^ 2) +
          (N n : ℂ) * ((6 : ℂ)⁻¹ * iteratedDeriv 2 Δ z₀ * ξ n ^ 3) + (N n : ℂ) * RΔ := by
      rw [hsplit_int, ← hsc_poly]; dsimp only [Rsc, RΔ]; ring
    rw [hdiff_eq]
    have hnorm_N : ‖(N n : ℂ)‖ = (N n : ℝ) := by simp
    have hb1 : ‖(N n : ℂ) * Rsc‖ ≤ 2 * (32 / t ^ 2) * (N n : ℝ) * ‖ξ n‖ ^ 4 / R ^ 3 := by
      rw [norm_mul, hnorm_N]; dsimp only [Rsc]
      refine (mul_le_mul_of_nonneg_left htay_sc hNpos.le).trans_eq ?_; ring
    have hb2 : ‖(N n : ℂ) * (Δ z₀ * ξ n)‖ ≤ η n * (N n : ℝ) ^ ((1 : ℝ) / 3) * ‖ξ n‖ := by
      rw [norm_mul, norm_mul, hnorm_N]
      have hp : (N n : ℝ) * (N n : ℝ) ^ (-(2 : ℝ) / 3) = (N n : ℝ) ^ ((1 : ℝ) / 3) := by
        conv_lhs => lhs; rw [← Real.rpow_one (N n : ℝ)]
        rw [← Real.rpow_add hNpos]; norm_num
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h0 (norm_nonneg (ξ n))) hNpos.le
      refine h1.trans_eq ?_; dsimp only [ε]; linear_combination η n * ‖ξ n‖ * hp
    have hb3 : ‖(N n : ℂ) * ((2 : ℂ)⁻¹ * deriv Δ z₀ * ξ n ^ 2)‖ ≤
        ((4 * η n * (N n : ℝ) ^ (-(1 : ℝ) / 12) +
          48 * δ₀ n / R ^ 3 * (N n : ℝ) ^ (-(1 : ℝ) / 6)) / 2) *
        (N n : ℝ) ^ ((2 : ℝ) / 3) * ‖ξ n‖ ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul, hnorm_N, norm_inv, Complex.norm_ofNat, norm_pow]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd1_raw (by norm_num : (0 : ℝ) ≤ 2⁻¹))
        (sq_nonneg ‖ξ n‖)) hNpos.le
      have hp1 : (N n : ℝ) * ((N n : ℝ) ^ (-(2 : ℝ) / 3) / h) =
          (N n : ℝ) ^ (-(1 : ℝ) / 12) * (N n : ℝ) ^ ((2 : ℝ) / 3) := by
        dsimp only [h]; rw [div_eq_mul_inv, ← Real.rpow_neg hNpos.le]
        conv_lhs => lhs; rw [← Real.rpow_one (N n : ℝ)]
        rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
        congr 1; norm_num
      have hp2 : (N n : ℝ) * h ^ 2 = (N n : ℝ) ^ (-(1 : ℝ) / 6) * (N n : ℝ) ^ ((2 : ℝ) / 3) := by
        dsimp only [h]; rw [sq, ← Real.rpow_add hNpos]
        conv_lhs => lhs; rw [← Real.rpow_one (N n : ℝ)]
        rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; norm_num
      refine h1.trans_eq ?_; dsimp only [ε]
      calc (N n : ℝ) * (2⁻¹ * (4 * (η n * (N n : ℝ) ^ (-(2 : ℝ) / 3)) / h +
              48 * δ₀ n * h ^ 2 / R ^ 3) * ‖ξ n‖ ^ 2)
          = (2 * η n * ((N n : ℝ) * ((N n : ℝ) ^ (-(2 : ℝ) / 3) / h)) +
              24 * δ₀ n / R ^ 3 * ((N n : ℝ) * h ^ 2)) * ‖ξ n‖ ^ 2 := by ring
        _ = _ := by rw [hp1, hp2]; ring
    have hb4 : ‖(N n : ℂ) * ((6 : ℂ)⁻¹ * iteratedDeriv 2 Δ z₀ * ξ n ^ 3)‖ ≤
        ((4 * η n * (N n : ℝ) ^ (-(1 : ℝ) / 6) +
          80 * δ₀ n / R ^ 3 * (N n : ℝ) ^ (-(1 : ℝ) / 4)) / 6) *
        (N n : ℝ) * ‖ξ n‖ ^ 3 := by
      rw [norm_mul, norm_mul, norm_mul, hnorm_N, norm_inv, Complex.norm_ofNat, norm_pow]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd2_raw (by norm_num : (0 : ℝ) ≤ 6⁻¹))
        (pow_nonneg (norm_nonneg (ξ n)) 3)) hNpos.le
      have hp1 : (N n : ℝ) ^ (-(2 : ℝ) / 3) / h ^ 2 = (N n : ℝ) ^ (-(1 : ℝ) / 6) := by
        dsimp only [h]; rw [sq, ← Real.rpow_add hNpos, div_eq_mul_inv, ← Real.rpow_neg hNpos.le,
          ← Real.rpow_add hNpos]; congr 1; norm_num
      refine h1.trans_eq ?_; dsimp only [ε]
      calc (N n : ℝ) * (6⁻¹ * (4 * (η n * (N n : ℝ) ^ (-(2 : ℝ) / 3)) / h ^ 2 +
              80 * δ₀ n * h / R ^ 3) * ‖ξ n‖ ^ 3)
          = ((4 * η n * ((N n : ℝ) ^ (-(2 : ℝ) / 3) / h ^ 2) + 80 * δ₀ n / R ^ 3 * h) / 6) *
              (N n : ℝ) * ‖ξ n‖ ^ 3 := by ring
        _ = _ := by rw [hp1]
    have hb5 : ‖(N n : ℂ) * RΔ‖ ≤ 2 * δ₀ n * (N n : ℝ) * ‖ξ n‖ ^ 4 / R ^ 3 := by
      rw [norm_mul, hnorm_N]; dsimp only [RΔ]
      refine (mul_le_mul_of_nonneg_left htay_Δ hNpos.le).trans_eq ?_; ring
    have htri : ‖(N n : ℂ) * Rsc + (N n : ℂ) * (Δ z₀ * ξ n) +
        (N n : ℂ) * ((2 : ℂ)⁻¹ * deriv Δ z₀ * ξ n ^ 2) +
        (N n : ℂ) * ((6 : ℂ)⁻¹ * iteratedDeriv 2 Δ z₀ * ξ n ^ 3) + (N n : ℂ) * RΔ‖ ≤
        ‖(N n : ℂ) * Rsc‖ + ‖(N n : ℂ) * (Δ z₀ * ξ n)‖ +
          ‖(N n : ℂ) * ((2 : ℂ)⁻¹ * deriv Δ z₀ * ξ n ^ 2)‖ +
          ‖(N n : ℂ) * ((6 : ℂ)⁻¹ * iteratedDeriv 2 Δ z₀ * ξ n ^ 3)‖ + ‖(N n : ℂ) * RΔ‖ :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)
    dsimp only [B]; linarith only [htri, hb1, hb2, hb3, hb4, hb5]
  have hsum := hcub_lim.add hrem_zero
  rw [add_zero] at hsum
  exact hsum.congr fun n ↦ by ring

/-- Pointwise convergence of the rescaled Johansson contour integrand on `ℝ × ℝ` to the Airy
double-contour integrand with `c₁ = c₂ = 1`. -/
private lemma tendsto_rescaledJohanssonIntegrand {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {a : ∀ n, Fin (N n) → ℝ}
    (ha_supp : ∀ n m, |a n m| ≤ 2 * Real.sqrt (1 - t) + t ^ 2 / 64)
    {δ₀ η : ℕ → ℝ} (hδ₀_nn : ∀ n, 0 ≤ δ₀ n)
    (hδ₀_lim : Tendsto δ₀ atTop (𝓝 0)) (hη_lim : Tendsto η atTop (𝓝 0))
    (hglob : ∀ n, ∀ ζ ∈ exteriorCompact t,
      ‖empiricalCauchy (a n) ζ - scaledSemicircleCauchy t ζ‖ ≤ δ₀ n)
    (h3pt : ∀ n (j : Fin 3), (N n : ℝ) ^ ((2 : ℝ) / 3) *
      ‖empiricalCauchy (a n)
          (((2 - t : ℝ) : ℂ) + (((j : ℝ) * (N n : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ)) -
        scaledSemicircleCauchy t
          (((2 - t : ℝ) : ℂ) + (((j : ℝ) * (N n : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ))‖ ≤ η n)
    (u v s₁ s₂ : ℝ) :
    Tendsto (fun n ↦ rescaledJohanssonIntegrand t (a n) u v s₁ s₂) atTop
      (𝓝 (Complex.exp (((1 : ℂ) + (s₁ : ℂ) * Complex.I) ^ 3 / 3 -
            (v : ℂ) * ((1 : ℂ) + (s₁ : ℂ) * Complex.I)) *
          Complex.exp (-((-(1 : ℂ) + (s₂ : ℂ) * Complex.I) ^ 3 / 3) +
            (u : ℂ) * (-(1 : ℂ) + (s₂ : ℂ) * Complex.I)) /
          (((1 : ℂ) + (s₁ : ℂ) * Complex.I) - (-(1 : ℂ) + (s₂ : ℂ) * Complex.I)))) := by
  set z₀ : ℂ := ((2 - t : ℝ) : ℂ)
  set W₀ : ℂ := (1 : ℂ) + (s₁ : ℂ) * Complex.I
  set Z₀ : ℂ := -(1 : ℂ) + (s₂ : ℂ) * Complex.I
  have hr_lim : Tendsto (fun n ↦ (N n : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
    simpa only [neg_div] using tendsto_rpow_neg_of_tendsto_nat hN (by norm_num : (0 : ℝ) < 1 / 3)
  have hR1_lim : Tendsto (fun n ↦ (N n : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp (tendsto_natCast_atTop_atTop.comp hN)
  have hN_ev : ∀ᶠ n in atTop, 0 < N n ∧ (32 / t ^ 2) ^ 4 ≤ (N n : ℝ) ∧
      |s₂| ≤ Real.pi * (N n : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 := (tendsto_natCast_atTop_atTop.comp hN).eventually_ge_atTop (max 1 ((32 / t ^ 2) ^ 4))
    have h2 := (hR1_lim.const_mul_atTop Real.pi_pos).eventually_ge_atTop |s₂|
    filter_upwards [h1, h2] with n h1n h2n
    exact ⟨Nat.cast_pos.mp (lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans h1n)),
      (le_max_right _ _).trans h1n, h2n⟩
  let α : ℕ → ℝ := fun n ↦ 1 - (N n : ℝ) ^ (-(1 : ℝ) / 3)
  let θ : ℕ → ℝ := fun n ↦ (N n : ℝ) ^ (-(1 : ℝ) / 3) * s₂
  let ξw : ℕ → ℂ := fun n ↦
    ((t * (N n : ℝ) ^ (-(1 : ℝ) / 3) : ℝ) : ℂ) +
      ((t * (N n : ℝ) ^ (-(1 : ℝ) / 3) * s₁ : ℝ) : ℂ) * Complex.I
  let ξz : ℕ → ℂ := fun n ↦ joukowskyEllipse t (α n) (θ n) - z₀
  have hα_lim : Tendsto α atTop (𝓝 1) := by
    simpa [α] using (tendsto_const_nhds (x := (1 : ℝ))).sub hr_lim
  have hθ_lim : Tendsto θ atTop (𝓝 0) := by
    simpa [θ] using hr_lim.mul_const s₂
  have hA_lim : Tendsto (fun n ↦ joukowskyA t (α n)) atTop (𝓝 (2 - t)) := by
    have h1 : Tendsto (fun n ↦ α n + (1 - t) / α n) atTop (𝓝 (1 + (1 - t) / 1)) :=
      hα_lim.add (tendsto_const_nhds.div hα_lim one_ne_zero)
    rw [show (1 : ℝ) + (1 - t) / 1 = 2 - t by ring] at h1
    exact h1.congr fun n ↦ (joukowskyA_def t (α n)).symm
  have hB_lim : Tendsto (fun n ↦ joukowskyB t (α n)) atTop (𝓝 t) := by
    have h1 : Tendsto (fun n ↦ α n - (1 - t) / α n) atTop (𝓝 (1 - (1 - t) / 1)) :=
      hα_lim.sub (tendsto_const_nhds.div hα_lim one_ne_zero)
    rw [show (1 : ℝ) - (1 - t) / 1 = t by ring] at h1
    exact h1.congr fun n ↦ (joukowskyB_def t (α n)).symm
  have hW_lim : Tendsto (fun n ↦ (((N n : ℝ) ^ ((1 : ℝ) / 3) / t : ℝ) : ℂ) * ξw n)
      atTop (𝓝 W₀) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hN_ev] with n ⟨hn, _, _⟩
    have hNpos : (0 : ℝ) < N n := Nat.cast_pos.mpr hn
    have hp : (N n : ℝ) ^ ((1 : ℝ) / 3) * (N n : ℝ) ^ (-(1 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add hNpos]; norm_num
    dsimp only [W₀, ξw]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      calc (1 : ℝ) = (N n : ℝ) ^ ((1 : ℝ) / 3) * (N n : ℝ) ^ (-(1 : ℝ) / 3) := hp.symm
        _ = (N n : ℝ) ^ ((1 : ℝ) / 3) / t * (t * (N n : ℝ) ^ (-(1 : ℝ) / 3)) := by
            field_simp [ht0.ne']
    · simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, zero_add,
        add_zero]
      calc s₁ = (N n : ℝ) ^ ((1 : ℝ) / 3) * (N n : ℝ) ^ (-(1 : ℝ) / 3) * s₁ := by
            rw [hp, one_mul]
        _ = (N n : ℝ) ^ ((1 : ℝ) / 3) / t * (t * (N n : ℝ) ^ (-(1 : ℝ) / 3) * s₁) := by
            field_simp [ht0.ne']
  have hZ_lim : Tendsto (fun n ↦ (((N n : ℝ) ^ ((1 : ℝ) / 3) / t : ℝ) : ℂ) * ξz n)
      atTop (𝓝 Z₀) := by
    have hre_lim : Tendsto (fun n ↦
        ((N n : ℝ) ^ ((1 : ℝ) / 3) / t) * (ξz n).re) atTop (𝓝 (-1 : ℝ)) := by
      have hterm1 : Tendsto (fun n ↦ -((α n - (1 - t)) / (t * α n))) atTop (𝓝 (-1 : ℝ)) := by
        have h1 : Tendsto (fun n ↦ (α n - (1 - t)) / (t * α n))
            atTop (𝓝 ((1 - (1 - t)) / (t * 1))) :=
          (hα_lim.sub tendsto_const_nhds).div (hα_lim.const_mul t) (by simp [ht0.ne'])
        rw [show (1 - (1 - t)) / (t * 1) = 1 by field_simp [ht0.ne']; ring] at h1
        exact h1.neg
      have hterm2 : Tendsto (fun n ↦
          -((N n : ℝ) ^ ((1 : ℝ) / 3) / t) * joukowskyA t (α n) * (1 - Real.cos (θ n)))
          atTop (𝓝 0) := by
        have hzero : Tendsto (fun n ↦ s₂ ^ 2 / t * (N n : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) := by
          simpa only [mul_zero] using hr_lim.const_mul (s₂ ^ 2 / t)
        refine squeeze_zero_norm' ?_ hzero
        filter_upwards [hN_ev] with n ⟨hn, hn_lo, _⟩
        have hNpos : (0 : ℝ) < N n := Nat.cast_pos.mpr hn
        obtain ⟨_, _, _, _, _, _, _, _, hA_pos, hA_le2, _, _⟩ :=
          edge_contour_geometry ht0 ht1 hn hn_lo
        have hcos : 1 - Real.cos (θ n) ≤ (θ n) ^ 2 / 2 := by
          have h1 : 1 - Real.cos (θ n) = 2 * Real.sin (θ n / 2) ^ 2 := by
            have := Real.cos_two_mul (θ n / 2)
            rw [show 2 * (θ n / 2) = θ n by ring] at this
            linarith [Real.sin_sq_add_cos_sq (θ n / 2)]
          have h2 : |Real.sin (θ n / 2)| ≤ |θ n / 2| := Real.abs_sin_le_abs
          have h3 : Real.sin (θ n / 2) ^ 2 ≤ (θ n / 2) ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) h2 2; rwa [sq_abs, sq_abs] at this
          linarith only [h1, h3, show 2 * (θ n / 2) ^ 2 = (θ n) ^ 2 / 2 by ring]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
          abs_of_nonneg (div_nonneg (Real.rpow_pos_of_pos hNpos _).le ht0.le),
          abs_of_pos hA_pos, abs_of_nonneg (by linarith [Real.cos_le_one (θ n)])]
        have hp : (N n : ℝ) ^ ((1 : ℝ) / 3) * ((N n : ℝ) ^ (-(1 : ℝ) / 3)) ^ 2 =
            (N n : ℝ) ^ (-(1 : ℝ) / 3) := by
          rw [sq, ← mul_assoc, ← Real.rpow_add hNpos]; norm_num
        calc (N n : ℝ) ^ ((1 : ℝ) / 3) / t * joukowskyA t (α n) * (1 - Real.cos (θ n))
            ≤ (N n : ℝ) ^ ((1 : ℝ) / 3) / t * 2 * ((θ n) ^ 2 / 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hA_le2 (by positivity)) hcos
                (by linarith [Real.cos_le_one (θ n)]) (by positivity)
          _ = s₂ ^ 2 / t * ((N n : ℝ) ^ ((1 : ℝ) / 3) * ((N n : ℝ) ^ (-(1 : ℝ) / 3)) ^ 2) := by
              dsimp only [θ]; rw [mul_pow]; field_simp [ht0.ne']
          _ = s₂ ^ 2 / t * (N n : ℝ) ^ (-(1 : ℝ) / 3) := by rw [hp]
      have hsum := hterm1.add hterm2; rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [hN_ev] with n ⟨hn, hn_lo, _⟩
      have hNpos : (0 : ℝ) < N n := Nat.cast_pos.mpr hn
      obtain ⟨hα_lo, _, _, _, _, _, _, _, _, _, _, _⟩ := edge_contour_geometry ht0 ht1 hn hn_lo
      have hα_pos : 0 < α n := by change 1 - t / 4 ≤ α n at hα_lo; linarith
      have hp : (N n : ℝ) ^ ((1 : ℝ) / 3) * (N n : ℝ) ^ (-(1 : ℝ) / 3) = 1 := by
        rw [← Real.rpow_add hNpos]; norm_num
      have hA_gap : (2 - t) - joukowskyA t (α n) =
          (N n : ℝ) ^ (-(1 : ℝ) / 3) * (α n - (1 - t)) / α n := by
        rw [joukowskyA_def, show (N n : ℝ) ^ (-(1 : ℝ) / 3) = 1 - α n by dsimp only [α]; ring]
        field_simp [hα_pos.ne']; ring
      have hξre : (ξz n).re = -((2 - t) - joukowskyA t (α n)) -
          joukowskyA t (α n) * (1 - Real.cos (θ n)) := by
        dsimp only [ξz, z₀]
        simp only [joukowskyEllipse_def, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, mul_one,
          sub_zero, add_zero]; ring
      rw [hξre, hA_gap]
      calc -((α n - (1 - t)) / (t * α n)) +
              -((N n : ℝ) ^ ((1 : ℝ) / 3) / t) * joukowskyA t (α n) * (1 - Real.cos (θ n))
          = -(((N n : ℝ) ^ ((1 : ℝ) / 3) * (N n : ℝ) ^ (-(1 : ℝ) / 3)) * (α n - (1 - t)) /
              (t * α n)) -
              (N n : ℝ) ^ ((1 : ℝ) / 3) / t * joukowskyA t (α n) * (1 - Real.cos (θ n)) := by
            rw [hp, one_mul]; ring
        _ = (N n : ℝ) ^ ((1 : ℝ) / 3) / t *
              (-((N n : ℝ) ^ (-(1 : ℝ) / 3) * (α n - (1 - t)) / α n) -
                joukowskyA t (α n) * (1 - Real.cos (θ n))) := by
            field_simp [ht0.ne', hα_pos.ne']
    have him_lim : Tendsto (fun n ↦
        ((N n : ℝ) ^ ((1 : ℝ) / 3) / t) * (ξz n).im) atTop (𝓝 s₂) := by
      have hsin_div : Tendsto (fun n ↦ (N n : ℝ) ^ ((1 : ℝ) / 3) * Real.sin (θ n))
          atTop (𝓝 s₂) := by
        have hd : HasDerivAt (fun x : ℝ ↦ Real.sin (x * s₂)) s₂ 0 := by
          have h1 : HasDerivAt (fun x : ℝ ↦ x * s₂) (1 * s₂) 0 :=
            (hasDerivAt_id' (0 : ℝ)).mul_const s₂
          simpa only [zero_mul, Real.cos_zero, one_mul] using h1.sin
        have hslope := hd.tendsto_slope_zero
        have hne : ∀ᶠ n in atTop, (N n : ℝ) ^ (-(1 : ℝ) / 3) ≠ 0 := by
          filter_upwards [hN_ev] with n ⟨hn, _, _⟩
          exact (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne'
        have hcomp := hslope.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_lim hne)
        refine hcomp.congr' ?_
        filter_upwards [hN_ev] with n ⟨hn, _, _⟩
        have hNpos : (0 : ℝ) < N n := Nat.cast_pos.mpr hn
        have hp : ((N n : ℝ) ^ (-(1 : ℝ) / 3))⁻¹ = (N n : ℝ) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_neg hNpos.le]; congr 1; ring
        simp only [Function.comp_def, zero_add, zero_mul, Real.sin_zero,
          sub_zero, smul_eq_mul, hp, θ]
      have hprod := (hB_lim.div_const t).mul hsin_div
      have hlim_eq : t / t * s₂ = s₂ := by field_simp [ht0.ne']
      rw [hlim_eq] at hprod
      refine hprod.congr fun n ↦ ?_
      have hξim : (ξz n).im = joukowskyB t (α n) * Real.sin (θ n) := by
        dsimp only [ξz, z₀]
        simp only [joukowskyEllipse_def, Complex.sub_im, Complex.add_im, Complex.ofReal_im,
          Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, mul_one,
          zero_add, add_zero, sub_zero]
      rw [hξim]; ring
    have hre_c := Complex.continuous_ofReal.continuousAt.tendsto.comp hre_lim
    have him_c := (Complex.continuous_ofReal.continuousAt.tendsto.comp him_lim).mul_const Complex.I
    have hsum := hre_c.add him_c
    have heq0 : ((-1 : ℝ) : ℂ) + (s₂ : ℂ) * Complex.I = Z₀ := by dsimp only [Z₀]; push_cast; ring
    rw [heq0] at hsum
    refine hsum.congr fun n ↦ ?_
    dsimp only [Function.comp_def]; apply Complex.ext <;> simp
  have hjac_lim : Tendsto (fun n ↦
      (((joukowskyB t (α n) / t * Real.cos (θ n) : ℝ) : ℂ) +
        ((joukowskyA t (α n) / t * Real.sin (θ n) : ℝ) : ℂ) * Complex.I)) atTop (𝓝 1) := by
    have hre : Tendsto (fun n ↦ joukowskyB t (α n) / t * Real.cos (θ n)) atTop (𝓝 1) := by
      simpa [div_self ht0.ne'] using
        (hB_lim.div_const t).mul (Real.continuous_cos.continuousAt.tendsto.comp hθ_lim)
    have him : Tendsto (fun n ↦ joukowskyA t (α n) / t * Real.sin (θ n)) atTop (𝓝 0) := by
      simpa using (hA_lim.div_const t).mul (Real.continuous_sin.continuousAt.tendsto.comp hθ_lim)
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hre).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp him).mul_const Complex.I)
  have hΦw := complex_phase_tendsto_cubic ht0 ht1 hN ha_supp hδ₀_nn hδ₀_lim hη_lim hglob h3pt hW_lim
  have hΦz := complex_phase_tendsto_cubic ht0 ht1 hN ha_supp hδ₀_nn hδ₀_lim hη_lim hglob h3pt hZ_lim
  have hWZ_ne : W₀ - Z₀ ≠ 0 := fun h0 ↦ by have hre := congrArg Complex.re h0; simp [W₀, Z₀] at hre
  have hmain := (((Complex.continuous_exp.continuousAt.tendsto.comp
      (hΦw.sub (hW_lim.const_mul (v : ℂ)))).mul
    (Complex.continuous_exp.continuousAt.tendsto.comp
      (hΦz.neg.add (hZ_lim.const_mul (u : ℂ))))).mul hjac_lim).div (hW_lim.sub hZ_lim) hWZ_ne
  rw [mul_one] at hmain
  have hsmall {ξ : ℕ → ℂ} {L : ℂ}
      (hL : Tendsto (fun n ↦ (((N n : ℝ) ^ ((1 : ℝ) / 3) / t : ℝ) : ℂ) * ξ n) atTop (𝓝 L)) :
      ∀ᶠ n in atTop, ‖ξ n‖ ≤ t ^ 2 / 8 / 2 := by
    have h1 : Tendsto (fun n ↦ ‖ξ n‖) atTop (𝓝 0) := by
      have h := (hL.norm).mul (hr_lim.const_mul t); rw [mul_zero, mul_zero] at h
      refine h.congr' ?_
      filter_upwards [hN_ev] with n ⟨hn, _, _⟩
      have hNpos : (0 : ℝ) < N n := Nat.cast_pos.mpr hn
      have hp : (N n : ℝ) ^ ((1 : ℝ) / 3) * (N n : ℝ) ^ (-(1 : ℝ) / 3) = 1 := by
        rw [← Real.rpow_add hNpos]; norm_num
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (Real.rpow_pos_of_pos hNpos _).le ht0.le)]
      calc (N n : ℝ) ^ ((1 : ℝ) / 3) / t * ‖ξ n‖ * (t * (N n : ℝ) ^ (-(1 : ℝ) / 3))
          = ((N n : ℝ) ^ ((1 : ℝ) / 3) * (N n : ℝ) ^ (-(1 : ℝ) / 3)) * ‖ξ n‖ := by
            field_simp [ht0.ne']
        _ = ‖ξ n‖ := by rw [hp, one_mul]
    exact (h1.eventually (gt_mem_nhds (by positivity))).mono fun _ h ↦ h.le
  refine hmain.congr' ?_
  filter_upwards [hN_ev, hsmall hW_lim, hsmall hZ_lim] with n ⟨hn, _, hs2n⟩ hwn hzn
  dsimp only [Function.comp_def]
  rw [rescaledJohanssonIntegrand]; simp only [hs2n, ↓reduceIte]
  have hball_sub := closedBall_saddle_subset_exteriorCompact ht0 ht1
  have hseg_av (ξ : ℂ) (hξ : ‖ξ‖ ≤ t ^ 2 / 8 / 2) :
      ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ m : Fin (N n), z₀ + (u : ℂ) * ξ ≠ (a n m : ℂ) := by
    intro u hu m h0
    have hmem : z₀ + (u : ℂ) * ξ ∈ Metric.closedBall z₀ (t ^ 2 / 8) := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hu.1]
      nlinarith [hu.2, norm_nonneg ξ]
    have hge := norm_sub_a_ge_of_mem_exteriorCompact (ha_supp n) (hball_sub hmem) m
    rw [h0, sub_self, norm_zero] at hge
    have : (0 : ℝ) < t ^ 2 / 64 := by positivity
    linarith
  have hprod_w := prod_div_eq_exp_integral_empiricalCauchy hn (a n) zero_le_one
    (γ := fun u : ℝ ↦ z₀ + (u : ℂ) * ξw n) (γ' := fun _ ↦ ξw n)
    (fun u _ ↦ by
      simpa using (hasDerivAt_const u z₀).fun_add
        ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (ξw n)))
    continuousOn_const (hseg_av (ξw n) hwn)
  have hprod_z := prod_div_eq_exp_integral_empiricalCauchy hn (a n) zero_le_one
    (γ := fun u : ℝ ↦ z₀ + (u : ℂ) * ξz n) (γ' := fun _ ↦ ξz n)
    (fun u _ ↦ by
      simpa using (hasDerivAt_const u z₀).fun_add
        ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (ξz n)))
    continuousOn_const (hseg_av (ξz n) hzn)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
    add_zero] at hprod_w hprod_z
  have hw_eq : (((2 - t) + t * (N n : ℝ) ^ (-(1 : ℝ) / 3) : ℝ) : ℂ) +
      ((t * (N n : ℝ) ^ (-(1 : ℝ) / 3) * s₁ : ℝ) : ℂ) * Complex.I = z₀ + ξw n := by
    dsimp only [z₀, ξw]; push_cast; ring
  have hz_eq : joukowskyEllipse t (1 - (N n : ℝ) ^ (-(1 : ℝ) / 3))
      ((N n : ℝ) ^ (-(1 : ℝ) / 3) * s₂) = z₀ + ξz n := by
    dsimp only [ξz, α, θ]; ring
  have hprod_ratio :
      (∏ m : Fin (N n), ((z₀ + ξw n - (a n m : ℂ)) / (z₀ + ξz n - (a n m : ℂ)))) =
      Complex.exp ((N n : ℂ) * (∫ u in (0 : ℝ)..1,
          empiricalCauchy (a n) (z₀ + (u : ℂ) * ξw n) * ξw n)) *
        Complex.exp (-((N n : ℂ) * (∫ u in (0 : ℝ)..1,
          empiricalCauchy (a n) (z₀ + (u : ℂ) * ξz n) * ξz n))) := by
    rw [Complex.exp_neg, ← div_eq_mul_inv, ← hprod_w, ← hprod_z, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    have hz0_ne : z₀ - (a n m : ℂ) ≠ 0 := by
      have := hseg_av (ξw n) hwn 0 ⟨le_rfl, zero_le_one⟩ m
      simpa [sub_ne_zero] using this
    field_simp [hz0_ne]
  have hw_sub : (((2 - t) + t * (N n : ℝ) ^ (-(1 : ℝ) / 3) : ℝ) : ℂ) +
      ((t * (N n : ℝ) ^ (-(1 : ℝ) / 3) * s₁ : ℝ) : ℂ) * Complex.I - z₀ = ξw n := by
    rw [hw_eq, add_sub_cancel_left]
  rw [hw_sub, hw_eq, hz_eq, add_sub_cancel_left, hprod_ratio]
  simp only [Pi.div_apply]
  congr 1; congr 1
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; dsimp only [z₀]; ring

/-- **Pointwise convergence of the edge-rescaled gauged Johansson kernel to the Airy kernel**:
under global Cauchy-transform convergence on `exteriorCompact t` and `N^{2/3}`-scale convergence
at the three real points `(2 - t) + j N^{-1/4}` (`j = 0, 1, 2`), `gaugedJohanssonKernel t (a n) u v`
converges to `(airyKernel u v).re`. -/
theorem tendsto_gaugedJohanssonKernel {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {a : ∀ n, Fin (N n) → ℝ} (ha : ∀ n, Function.Injective (a n))
    (ha_supp : ∀ n m, |a n m| ≤ 2 * Real.sqrt (1 - t) + t ^ 2 / 64)
    {δ₀ η : ℕ → ℝ} (hδ₀_nn : ∀ n, 0 ≤ δ₀ n) (hη_nn : ∀ n, 0 ≤ η n)
    (hδ₀_lim : Tendsto δ₀ atTop (𝓝 0)) (hη_lim : Tendsto η atTop (𝓝 0))
    (hglob : ∀ n, ∀ ζ ∈ exteriorCompact t,
      ‖empiricalCauchy (a n) ζ - scaledSemicircleCauchy t ζ‖ ≤ δ₀ n)
    (h3pt : ∀ n (j : Fin 3), (N n : ℝ) ^ ((2 : ℝ) / 3) *
      ‖empiricalCauchy (a n)
          (((2 - t : ℝ) : ℂ) + (((j : ℝ) * (N n : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ)) -
        scaledSemicircleCauchy t
          (((2 - t : ℝ) : ℂ) + (((j : ℝ) * (N n : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ))‖ ≤ η n)
    (u v : ℝ) :
    Tendsto (fun n ↦ gaugedJohanssonKernel t (a n) u v) atTop
      (𝓝 (airyKernel (u : ℂ) (v : ℂ)).re) := by
  let P : ℕ → Prop := fun n ↦ 0 < N n ∧ (32 / t ^ 2) ^ 4 ≤ (N n : ℝ) ∧
    δ₀ n ≤ t ^ 9 / 10 ^ 10 ∧ η n ≤ t ^ 3 / 10 ^ 5
  have hev : ∀ᶠ n in atTop, P n := by
    have h1 := (tendsto_natCast_atTop_atTop.comp hN).eventually_ge_atTop (max 1 ((32 / t ^ 2) ^ 4))
    have h2 := hδ₀_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < t ^ 9 / 10 ^ 10))
    have h3 := hη_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < t ^ 3 / 10 ^ 5))
    filter_upwards [h1, h2, h3] with n h1n h2n h3n
    exact ⟨Nat.cast_pos.mp (lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans h1n)),
      (le_max_right _ _).trans h1n, h2n.le, h3n.le⟩
  set s := min u v
  set C := (4 / t) * Real.exp (4 + (5 / 2) * |s| + (8 / (3 * t)) * s ^ 2) *
    Real.exp (-(1 / 2) * (u + v))
  let bound : ℝ × ℝ → ℝ := fun q ↦
    C * (Real.exp (-(t ^ 5 / 2176) * q.1 ^ 2) * Real.exp (-(1 / 20) * q.2 ^ 2))
  have hbound_int : Integrable bound (volume.prod volume) :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < t ^ 5 / 2176)).mul_prod
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 20))).const_mul C
  let F_lim : ℝ × ℝ → ℂ := fun q ↦
    Complex.exp (((1 : ℂ) + (q.1 : ℂ) * Complex.I) ^ 3 / 3 -
        (v : ℂ) * ((1 : ℂ) + (q.1 : ℂ) * Complex.I)) *
      Complex.exp (-((-(1 : ℂ) + (q.2 : ℂ) * Complex.I) ^ 3 / 3) +
        (u : ℂ) * (-(1 : ℂ) + (q.2 : ℂ) * Complex.I)) /
      (((1 : ℂ) + (q.1 : ℂ) * Complex.I) - (-(1 : ℂ) + (q.2 : ℂ) * Complex.I))
  let F_n : ℕ → ℝ × ℝ → ℂ := fun n q ↦
    if P n then rescaledJohanssonIntegrand t (a n) u v q.1 q.2 else 0
  have hdct : Tendsto (fun n ↦ ∫ q : ℝ × ℝ, F_n n q ∂(volume.prod volume)) atTop
      (𝓝 (∫ q : ℝ × ℝ, F_lim q ∂(volume.prod volume))) := by
    refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro n; by_cases h : P n
      · simp only [F_n, h, ↓reduceIte]
        have hpair : Measurable (fun q : ℝ × ℝ ↦ ((u, v), q)) :=
          measurable_const.prodMk measurable_id
        exact ((measurable_rescaledJohanssonIntegrand t (a n)).comp hpair).aestronglyMeasurable
      · simp only [F_n, h, ↓reduceIte]; exact aestronglyMeasurable_const
    · intro n; refine ae_of_all _ fun q ↦ ?_
      by_cases h : P n
      · simp only [F_n, h, ↓reduceIte]
        exact (norm_rescaledJohanssonIntegrand_le ht0 ht1 h.1 (ha_supp n) (hδ₀_nn n) (hη_nn n)
          h.2.2.1 h.2.2.2 h.2.1 (hglob n) (h3pt n) (min_le_left u v) (min_le_right u v)
          q.1 q.2).trans_eq (mul_assoc _ _ _)
      · simp only [F_n, h, ↓reduceIte, norm_zero]
        dsimp only [bound, C]; positivity
    · refine ae_of_all _ fun q ↦ ?_
      refine (tendsto_rescaledJohanssonIntegrand ht0 ht1 hN ha_supp hδ₀_nn hδ₀_lim hη_lim
        hglob h3pt u v q.1 q.2).congr' ?_
      filter_upwards [hev] with n hn; simp only [F_n, hn, ↓reduceIte]
  have hF_lim_int : Integrable F_lim (volume.prod volume) := by
    have hdom : Integrable (fun q : ℝ × ℝ ↦
        Real.exp (2 / 3 - u - v) * (Real.exp (-1 * q.1 ^ 2) * Real.exp (-1 * q.2 ^ 2)))
        (volume.prod volume) :=
      ((integrable_exp_neg_mul_sq one_pos).mul_prod
        (integrable_exp_neg_mul_sq one_pos)).const_mul _
    refine hdom.mono' ?_ (ae_of_all _ fun q ↦ ?_)
    · exact (Continuous.aestronglyMeasurable (by
        dsimp only [F_lim]
        refine Continuous.div (by fun_prop) (by fun_prop) fun p h0 ↦ ?_
        have hre := congrArg Complex.re h0; simp at hre))
    · dsimp only [F_lim]
      rw [norm_div, norm_mul, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
      have hre1 : (((1 : ℂ) + (q.1 : ℂ) * Complex.I) ^ 3 / 3 -
          (v : ℂ) * ((1 : ℂ) + (q.1 : ℂ) * Complex.I)).re = 1 / 3 - q.1 ^ 2 - v := by
        simp [pow_three, Complex.mul_re, Complex.mul_im]; ring
      have hre2 : (-((-(1 : ℂ) + (q.2 : ℂ) * Complex.I) ^ 3 / 3) +
          (u : ℂ) * (-(1 : ℂ) + (q.2 : ℂ) * Complex.I)).re = 1 / 3 - q.2 ^ 2 - u := by
        simp [pow_three, Complex.mul_re, Complex.mul_im]; ring
      have hden : 1 ≤ ‖((1 : ℂ) + (q.1 : ℂ) * Complex.I) -
          (-(1 : ℂ) + (q.2 : ℂ) * Complex.I)‖ := by
        have hre : (1 : ℝ) ≤ (((1 : ℂ) + (q.1 : ℂ) * Complex.I) -
            (-(1 : ℂ) + (q.2 : ℂ) * Complex.I)).re := by simp
        exact hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      rw [hre1, hre2]
      calc Real.exp (1 / 3 - q.1 ^ 2 - v + (1 / 3 - q.2 ^ 2 - u)) /
              ‖((1 : ℂ) + (q.1 : ℂ) * Complex.I) - (-(1 : ℂ) + (q.2 : ℂ) * Complex.I)‖
          ≤ Real.exp (1 / 3 - q.1 ^ 2 - v + (1 / 3 - q.2 ^ 2 - u)) / 1 :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le zero_lt_one hden
        _ = Real.exp (2 / 3 - u - v) * (Real.exp (-1 * q.1 ^ 2) * Real.exp (-1 * q.2 ^ 2)) := by
            rw [div_one, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hlim_val : ((2 * Real.pi) ^ 2)⁻¹ * (∫ q : ℝ × ℝ, F_lim q ∂(volume.prod volume)).re =
      (airyKernel (u : ℂ) (v : ℂ)).re := by
    rw [re_airyKernel_eq_doubleContourIntegral one_pos one_pos u v,
      MeasureTheory.integral_prod _ hF_lim_int]; rfl
  have hre_lim := (Complex.continuous_re.continuousAt.tendsto.comp hdct).const_mul
    ((2 * Real.pi) ^ 2)⁻¹
  rw [hlim_val] at hre_lim
  refine hre_lim.congr' ?_
  filter_upwards [hev] with n hn
  dsimp only [Function.comp_def, F_n]
  simp only [hn, ↓reduceIte]
  rw [MeasureTheory.integral_prod _ (integrable_rescaledJohanssonIntegrand ht0 ht1 hn.1
      (ha_supp n) (hδ₀_nn n) (hη_nn n) hn.2.2.1 hn.2.2.2 hn.2.1 (hglob n) (h3pt n) u v),
    ← gaugedJohanssonKernel_eq_rescaled_integral ht0 ht1 hn.1 hn.2.1 (ha n) (ha_supp n) u v]

/-! ### Section 3: Fredholm Determinant Convergence and Uniform Finite-Net Reductions -/

/-- **Fredholm determinant convergence for the edge-rescaled Johansson kernel**: under global
Cauchy-transform convergence on `exteriorCompact t` and `N^{2/3}`-scale convergence at the three
real points `(2 - t) + j N^{-1/4}` (`j = 0, 1, 2`), the finite-`N` Johansson Fredholm series at
`2 + N^{-2/3} s` converges to `airyFredholmSeries s`. -/
theorem tendsto_fredholm_johanssonKernel {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {a : ∀ n, Fin (N n) → ℝ} (ha : ∀ n, Function.Injective (a n))
    (ha_supp : ∀ n m, |a n m| ≤ 2 * Real.sqrt (1 - t) + t ^ 2 / 64)
    {δ₀ η : ℕ → ℝ} (hδ₀_nn : ∀ n, 0 ≤ δ₀ n) (hη_nn : ∀ n, 0 ≤ η n)
    (hδ₀_lim : Tendsto δ₀ atTop (𝓝 0)) (hη_lim : Tendsto η atTop (𝓝 0))
    (hglob : ∀ n, ∀ ζ ∈ exteriorCompact t,
      ‖empiricalCauchy (a n) ζ - scaledSemicircleCauchy t ζ‖ ≤ δ₀ n)
    (h3pt : ∀ n (j : Fin 3), (N n : ℝ) ^ ((2 : ℝ) / 3) *
      ‖empiricalCauchy (a n)
          (((2 - t : ℝ) : ℂ) + (((j : ℝ) * (N n : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ)) -
        scaledSemicircleCauchy t
          (((2 - t : ℝ) : ℂ) + (((j : ℝ) * (N n : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ))‖ ≤ η n)
    (s : ℝ) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range (N n + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ) *
        ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi (2 + (N n : ℝ) ^ (-(2 : ℝ) / 3) * s)),
          (Matrix.of fun i j : Fin k ↦ johanssonKernel t (a n) (x i) (x j)).det)
      atTop (𝓝 (airyFredholmSeries s)) := by
  let P : ℕ → Prop := fun n ↦ 0 < N n ∧ (32 / t ^ 2) ^ 4 ≤ (N n : ℝ) ∧
    δ₀ n ≤ t ^ 9 / 10 ^ 10 ∧ η n ≤ t ^ 3 / 10 ^ 5
  have hev : ∀ᶠ n in atTop, P n := by
    have h1 := (tendsto_natCast_atTop_atTop.comp hN).eventually_ge_atTop (max 1 ((32 / t ^ 2) ^ 4))
    have h2 := hδ₀_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < t ^ 9 / 10 ^ 10))
    have h3 := hη_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < t ^ 3 / 10 ^ 5))
    filter_upwards [h1, h2, h3] with n h1n h2n h3n
    exact ⟨Nat.cast_pos.mp (lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans h1n)),
      (le_max_right _ _).trans h1n, h2n.le, h3n.le⟩
  set B : ℝ := ((2 * Real.pi) ^ 2)⁻¹ * (4 / t) *
    Real.exp (4 + (5 / 2) * |s| + (8 / (3 * t)) * s ^ 2) *
    Real.sqrt (Real.pi / (t ^ 5 / 2176)) * Real.sqrt (Real.pi / (1 / 20))
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  let K : ℕ → ℝ → ℝ → ℝ := fun n u v ↦
    if P n then gaugedJohanssonKernel t (a n) u v else 0
  have hfred := tendsto_fredholm_of_tendsto_kernel (K := K) (N := N) (s := s) (B := B)
    (c := 1 / 2) hB_pos (by norm_num) hN
    (fun n ↦ by
      by_cases h : P n
      · have heq : Function.uncurry (K n) = Function.uncurry (gaugedJohanssonKernel t (a n)) := by
          ext ⟨u, v⟩; simp [K, h]
        rw [heq]
        exact measurable_uncurry_gaugedJohanssonKernel ht0 ht1 h.1 (ha n) (ha_supp n) (hδ₀_nn n)
          (hη_nn n) h.2.2.1 h.2.2.2 h.2.1 (hglob n) (h3pt n)
      · have heq : Function.uncurry (K n) = fun _ ↦ (0 : ℝ) := by ext ⟨u, v⟩; simp [K, h]
        rw [heq]; exact measurable_const)
    (fun n u v hu hv ↦ by
      by_cases h : P n
      · simp only [K, h, ↓reduceIte]
        exact abs_gaugedJohanssonKernel_le_exp ht0 ht1 h.1 (ha n) (ha_supp n) (hδ₀_nn n)
          (hη_nn n) h.2.2.1 h.2.2.2 h.2.1 (hglob n) (h3pt n) hu hv
      · simp only [K, h, ↓reduceIte, abs_zero]; positivity)
    (fun u v _ _ ↦ by
      refine (tendsto_gaugedJohanssonKernel ht0 ht1 hN ha ha_supp hδ₀_nn hη_nn hδ₀_lim hη_lim
        hglob h3pt u v).congr' ?_
      filter_upwards [hev] with n hn; simp only [K, hn, ↓reduceIte])
  refine hfred.congr' ?_
  filter_upwards [hev] with n hn
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1; simp only [K, hn, ↓reduceIte]
  exact (integral_det_johanssonKernel_eq_gauged hn.1 t (a n) k s).symm

/-- **Uniform deterministic Fredholm closeness theorem**: for every `t ∈ (0, 1/8]`, `s ∈ ℝ`, and
`ε > 0`, there exist `N₀ : ℕ` and `δ > 0` such that every `N ≥ N₀` and every injective spectral
configuration `a : Fin N → ℝ` supported inside `[-(2 √(1 - t) + t² / 64), 2 √(1 - t) + t² / 64]`
whose empirical Cauchy transform is `δ`-close to `scaledSemicircleCauchy t` uniformly on
`exteriorCompact t` and `δ N^{-2/3}`-close at the three points `(2 - t) + j N^{-1/4}` (`j = 0,1,2`)
has its edge-rescaled Johansson Fredholm determinant within `ε` of `airyFredholmSeries s`. -/
theorem exists_uniform_johansson_fredholm_close {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8)
    (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ (N : ℕ), N₀ ≤ N →
      ∀ (a : Fin N → ℝ), Function.Injective a →
        (∀ m, |a m| ≤ 2 * Real.sqrt (1 - t) + t ^ 2 / 64) →
        (∀ ζ ∈ exteriorCompact t, ‖empiricalCauchy a ζ - scaledSemicircleCauchy t ζ‖ ≤ δ) →
        (∀ j : Fin 3, (N : ℝ) ^ ((2 : ℝ) / 3) *
          ‖empiricalCauchy a (((2 - t : ℝ) : ℂ) + (((j : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ)) -
            scaledSemicircleCauchy t (((2 - t : ℝ) : ℂ) +
              (((j : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ))‖ ≤ δ) →
        |(∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ) *
            ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi (2 + (N : ℝ) ^ (-(2 : ℝ) / 3) * s)),
              (Matrix.of fun i j : Fin k ↦ johanssonKernel t a (x i) (x j)).det) -
          airyFredholmSeries s| < ε := by
  by_contra hnot
  push Not at hnot
  have hbad (n : ℕ) : ∃ N : ℕ, (n + 1 ≤ N) ∧ ∃ a : Fin N → ℝ, Function.Injective a ∧
      (∀ m, |a m| ≤ 2 * Real.sqrt (1 - t) + t ^ 2 / 64) ∧
      (∀ ζ ∈ exteriorCompact t,
        ‖empiricalCauchy a ζ - scaledSemicircleCauchy t ζ‖ ≤ ((n : ℝ) + 1)⁻¹) ∧
      (∀ j : Fin 3, (N : ℝ) ^ ((2 : ℝ) / 3) *
        ‖empiricalCauchy a (((2 - t : ℝ) : ℂ) + (((j : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ)) -
          scaledSemicircleCauchy t (((2 - t : ℝ) : ℂ) +
            (((j : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ))‖ ≤ ((n : ℝ) + 1)⁻¹) ∧
      ε ≤ |(∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ) *
          ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi (2 + (N : ℝ) ^ (-(2 : ℝ) / 3) * s)),
            (Matrix.of fun i j : Fin k ↦ johanssonKernel t a (x i) (x j)).det) -
        airyFredholmSeries s| := by
    obtain ⟨N, hN, a, ha, hsupp, hglob, h3pt, hge⟩ :=
      hnot (n + 1) ((n : ℝ) + 1)⁻¹ (by positivity)
    exact ⟨N, hN, a, ha, hsupp, hglob, h3pt, hge⟩
  let N : ℕ → ℕ := fun n ↦ Classical.choose (hbad n)
  have hN_spec (n : ℕ) := Classical.choose_spec (hbad n)
  let a : ∀ n, Fin (N n) → ℝ := fun n ↦ Classical.choose (hN_spec n).2
  have ha_spec (n : ℕ) := Classical.choose_spec (hN_spec n).2
  have hN_top : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hN_spec n).1) (tendsto_add_atTop_nat 1)
  have hδ_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hfred := tendsto_fredholm_johanssonKernel ht0 ht1 hN_top
    (fun n ↦ (ha_spec n).1) (fun n ↦ (ha_spec n).2.1)
    (fun n ↦ by positivity) (fun n ↦ by positivity) hδ_lim hδ_lim
    (fun n ↦ (ha_spec n).2.2.1) (fun n ↦ (ha_spec n).2.2.2.1) s
  rw [Metric.tendsto_atTop] at hfred
  obtain ⟨M, hM⟩ := hfred ε hε
  have hlt := hM M le_rfl
  rw [Real.dist_eq] at hlt
  have hge := (ha_spec M).2.2.2.2
  exact not_lt_of_ge hge hlt

/-- **Finite `ε`-net uniform Fredholm closeness theorem**: there exist `N₀ : ℕ`, `δ > 0`, and a
finite net `S : Finset ℂ` contained in `exteriorCompact t` such that checking the Cauchy-transform
error ONLY on `S` (plus the three real edge points `(2 - t) + j N^{-1/4}`) guarantees that the
edge-rescaled Johansson Fredholm determinant is within `ε` of `airyFredholmSeries s`. -/
theorem exists_uniform_johansson_fredholm_close_of_pointwise {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 1 / 8) (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N₀ : ℕ) (δ : ℝ) (S : Finset ℂ), 0 < δ ∧ (∀ ζ ∈ S, ζ ∈ exteriorCompact t) ∧
      ∀ (N : ℕ), N₀ ≤ N →
      ∀ (a : Fin N → ℝ), Function.Injective a →
        (∀ m, |a m| ≤ 2 * Real.sqrt (1 - t) + t ^ 2 / 64) →
        (∀ ζ ∈ S, ‖empiricalCauchy a ζ - scaledSemicircleCauchy t ζ‖ ≤ δ) →
        (∀ j : Fin 3, (N : ℝ) ^ ((2 : ℝ) / 3) *
          ‖empiricalCauchy a (((2 - t : ℝ) : ℂ) + (((j : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ)) -
            scaledSemicircleCauchy t (((2 - t : ℝ) : ℂ) +
              (((j : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ))‖ ≤ δ) →
        |(∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ) *
            ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi (2 + (N : ℝ) ^ (-(2 : ℝ) / 3) * s)),
              (Matrix.of fun i j : Fin k ↦ johanssonKernel t a (x i) (x j)).det) -
          airyFredholmSeries s| < ε := by
  obtain ⟨N₀, δ, hδ, hclose⟩ := exists_uniform_johansson_fredholm_close ht0 ht1 s hε
  set L : ℝ := 5120 / t ^ 4; have hL : 0 < L := by dsimp only [L]; positivity
  set r : ℝ := δ / (2 * L); have hr : 0 < r := div_pos hδ (by positivity)
  have hcov : exteriorCompact t ⊆ ⋃ ζ ∈ exteriorCompact t, Metric.ball ζ r :=
    fun ζ hζ ↦ Set.mem_biUnion hζ (Metric.mem_ball_self hr)
  obtain ⟨S_set, hS_sub, hS_fin, hS_cov⟩ :=
    (isCompact_exteriorCompact t).elim_finite_subcover_image (fun _ _ ↦ Metric.isOpen_ball) hcov
  refine ⟨max N₀ 1, δ / 2, hS_fin.toFinset, half_pos hδ,
    fun ζ hζ ↦ hS_sub (hS_fin.mem_toFinset.mp hζ),
    fun N hN a ha ha_supp hS_bd h3pt ↦ ?_⟩
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one ((le_max_right N₀ 1).trans hN)
  refine hclose N ((le_max_left N₀ 1).trans hN) a ha ha_supp ?_ fun j ↦
    (h3pt j).trans (by linarith)
  intro ζ hζ
  obtain ⟨ζ', hζ'S, hdist⟩ := Set.mem_iUnion₂.mp (hS_cov hζ)
  rw [Metric.mem_ball, dist_eq_norm] at hdist
  have hlip := norm_sub_empirical_semicircle_lipschitz ht0 (by linarith) hNpos ha_supp hζ
    (hS_sub hζ'S)
  have htri : ‖empiricalCauchy a ζ - scaledSemicircleCauchy t ζ‖ ≤
      ‖(empiricalCauchy a ζ - scaledSemicircleCauchy t ζ) -
        (empiricalCauchy a ζ' - scaledSemicircleCauchy t ζ')‖ +
      ‖empiricalCauchy a ζ' - scaledSemicircleCauchy t ζ'‖ := by
    simpa only [sub_add_cancel] using norm_add_le
      ((empiricalCauchy a ζ - scaledSemicircleCauchy t ζ) -
        (empiricalCauchy a ζ' - scaledSemicircleCauchy t ζ'))
      (empiricalCauchy a ζ' - scaledSemicircleCauchy t ζ')
  have hLr : L * ‖ζ - ζ'‖ ≤ δ / 2 := by
    calc L * ‖ζ - ζ'‖ ≤ L * r := mul_le_mul_of_nonneg_left hdist.le hL.le
      _ = δ / 2 := by dsimp only [r]; field_simp [hL.ne']
  linarith [htri, hlip, hLr, hS_bd ζ' (hS_fin.mem_toFinset.mpr hζ'S)]

end

end ProbabilityTheory
