module

public import PaperLib.NumberTheory.Analytic.SelbergDelange.Coefficients

import PaperLib.NumberTheory.Analytic.SelbergDelange.CesaroPerron
import PaperLib.NumberTheory.Analytic.SelbergDelange.HankelGamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Uniform-Radius and Majorant-Series Selberg–Delange Asymptotic

Extends the uniform Selberg–Delange growth estimates, holomorphic factor and coefficient bounds,
and Cesàro-1 asymptotic expansion from `‖w‖ ≤ 1` and pointwise coefficient bounds `‖a n‖ ≤ M_a`
to arbitrary complex exponent radius `‖w‖ ≤ B` (`0 ≤ B`) and `L`-series majorant bounds
`∑' n, ‖LSeries.term a c n‖ ≤ M_L * (1 / (c - 1) + 2) ^ K_L` (`1 < c`). All results hold under
standard Lean axioms.

## Main results

- `PaperLib.AnalyticNumberTheory.exists_norm_zetaPow_le_of_bound`: uniform Borel–Carathéodory
  growth bounds for `zetaPow w s` on `‖w‖ ≤ B`.
- `PaperLib.AnalyticNumberTheory.exists_norm_selbergDelangeMu_le_of_bound` and
  `PaperLib.AnalyticNumberTheory.exists_norm_selbergDelangeCesaroMu_le_of_bound`: uniform
  coefficient bounds on `‖w‖ ≤ B`.
- `PaperLib.AnalyticNumberTheory.selberg_delange_cesaro_of_majorant`: uniform-radius Cesàro-1
  Selberg–Delange asymptotic under an `L`-series polynomial majorant.

## References

- G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed., Grad. Stud.
  Math. 163, Amer. Math. Soc., 2015, Ch. II.5, Theorem 5.2, ISBN 978-0-8218-9854-3.
-/

public section

open AnalyticNumberTheory

namespace PaperLib.AnalyticNumberTheory

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

/-! ### Part 1: Uniform Complex-Power Growth Bounds for Arbitrary Radius `‖w‖ ≤ B` -/

private lemma norm_inv_nat_mul_le_one {m : ℕ} (hm : 0 < m) {B : ℝ} (hBm : B ≤ (m : ℝ))
    {w : ℂ} (hw : ‖w‖ ≤ B) : ‖(((m : ℝ)⁻¹ : ℂ) * w)‖ ≤ 1 := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hmR.le]
  exact (mul_le_mul_of_nonneg_left (hw.trans hBm) (inv_nonneg.mpr hmR.le)).trans_eq
    (inv_mul_cancel₀ hmR.ne')

private lemma zetaOnePow_eq_pow_inv_nat {m : ℕ} (hm : 0 < m) (w s : ℂ) :
    zetaOnePow w s = (zetaOnePow (((m : ℝ)⁻¹ : ℂ) * w) s) ^ m := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [zetaOnePow_def, zetaOnePow_def, ← Complex.exp_nat_mul]; congr 1; push_cast; field_simp [hmC]

private lemma zetaPow_eq_pow_inv_nat {m : ℕ} (hm : 0 < m) (w : ℂ) {s : ℂ} (hs : s ≠ 1) :
    zetaPow w s = (zetaPow (((m : ℝ)⁻¹ : ℂ) * w) s) ^ m := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [zetaPow_eq_exp_mul_sub_log w hs, zetaPow_eq_exp_mul_sub_log _ hs, ← Complex.exp_nat_mul]
  congr 1; push_cast; field_simp [hmC]

/-- **Uniform Borel–Carathéodory growth bounds for complex zeta powers on `‖w‖ ≤ B`.** -/
theorem exists_norm_zetaPow_le_of_bound {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ zetaZeroFreeConst / 2 ∧ 0 < C ∧
      (∀ (w : ℂ), ‖w‖ ≤ B → ∀ (s : ℂ),
        1 - c / (Real.log (|s.im| + 3) + 2) ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| →
        ‖zetaPow w s‖ ≤ C * (|s.im| + 4) ^ (δ / 4)) ∧
      (∀ (w : ℂ), ‖w‖ ≤ B → ∀ (s : ℂ),
        1 - c / (Real.log (|s.im| + 3) + 2) ≤ s.re → s.re ≤ 2 → |s.im| ≤ 2 →
        ‖zetaOnePow w s‖ ≤ C) := by
  let m : ℕ := ⌈1 + B⌉₊
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (by linarith)
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hBm : B ≤ (m : ℝ) := (by linarith : B ≤ 1 + B).trans (Nat.le_ceil _)
  obtain ⟨c, C₀, hc_pos, hc_le, hC₀_pos, hζ_hi, hζ_lo⟩ :=
    exists_norm_zetaPow_le_of_pos (div_pos hδ hmR_pos)
  refine ⟨c, C₀ ^ m, hc_pos, hc_le, pow_pos hC₀_pos m, fun w hw s hre_lo hre_hi him ↦ ?_,
    fun w hw s hre_lo hre_hi him ↦ ?_⟩
  · have hs1 : s ≠ 1 := fun h ↦ by simp [h] at him; linarith
    have hpow := pow_le_pow_left₀ (norm_nonneg _) (hζ_hi (((m : ℝ)⁻¹ : ℂ) * w)
      (norm_inv_nat_mul_le_one hm_pos hBm hw) s hre_lo hre_hi him) m
    rw [← norm_pow, ← zetaPow_eq_pow_inv_nat hm_pos w hs1, mul_pow,
      ← Real.rpow_natCast ((|s.im| + 4) ^ (δ / (m : ℝ) / 4)) m,
      ← Real.rpow_mul (by positivity : 0 ≤ |s.im| + 4)] at hpow
    refine hpow.trans_eq ?_; congr 2; field_simp [hmR_pos.ne']
  · have hpow := pow_le_pow_left₀ (norm_nonneg _) (hζ_lo (((m : ℝ)⁻¹ : ℂ) * w)
      (norm_inv_nat_mul_le_one hm_pos hBm hw) s hre_lo hre_hi him) m
    rwa [← norm_pow, ← zetaOnePow_eq_pow_inv_nat hm_pos w s] at hpow

/-- **Uniform bound for `zetaOnePow w` on a closed disk around `s = 1` for `‖w‖ ≤ B`.** -/
theorem exists_norm_zetaOnePow_le_on_closedBall_of_bound {B : ℝ} (hB : 0 ≤ B) :
    ∃ r₀ M₀ : ℝ, 0 < r₀ ∧ r₀ ≤ zetaZeroFreeConst / 4 ∧ 0 < M₀ ∧
      (closedBall (1 : ℂ) r₀ ⊆ zetaZeroFreeDomain zetaZeroFreeConst) ∧
      ∀ (w : ℂ), ‖w‖ ≤ B → ∀ s ∈ closedBall (1 : ℂ) r₀, ‖zetaOnePow w s‖ ≤ M₀ := by
  let m : ℕ := ⌈1 + B⌉₊
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (by linarith)
  have hBm : B ≤ (m : ℝ) := (by linarith : B ≤ 1 + B).trans (Nat.le_ceil _)
  obtain ⟨r₀, M₀', hr₀_pos, hr₀_le, hM₀'_pos, hsub, hbd⟩ := exists_norm_zetaOnePow_le_on_closedBall
  refine ⟨r₀, M₀' ^ m, hr₀_pos, hr₀_le, pow_pos hM₀'_pos m, hsub, fun w hw s hs ↦ ?_⟩
  have hpow := pow_le_pow_left₀ (norm_nonneg _)
    (hbd (((m : ℝ)⁻¹ : ℂ) * w) (norm_inv_nat_mul_le_one hm_pos hBm hw) s hs) m
  rwa [← norm_pow, ← zetaOnePow_eq_pow_inv_nat hm_pos w s] at hpow

/-! ### Part 2: Uniform Holomorphic-Factor and Coefficient Bounds for `‖w‖ ≤ B` -/

/-- Uniform disk differentiability and norm bound for both `selbergDelangeHolFactor` and
`selbergDelangeCesaroHolFactor` around `s = 1` under `HasPropertyP` with `‖w‖ ≤ B`. -/
theorem exists_selbergDelangeHolFactor_closedBall_bound_of_bound {B c₀ δ : ℝ} (hB : 0 ≤ B)
    (hc₀ : 0 < c₀) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ r₁ B₁ : ℝ, 0 < r₁ ∧ r₁ ≤ min c₀ (1 / 2) ∧ 0 < B₁ ∧
      (closedBall (1 : ℂ) r₁ ⊆ zetaZeroFreeDomain zetaZeroFreeConst) ∧
      ∀ (a : ℕ → ℂ) (G : ℂ → ℂ) (w : ℂ) (M : ℝ), ‖w‖ ≤ B → HasPropertyP a G w c₀ δ M →
        DifferentiableOn ℂ (selbergDelangeHolFactor G w) (closedBall (1 : ℂ) r₁) ∧
        DifferentiableOn ℂ (selbergDelangeCesaroHolFactor G w) (closedBall (1 : ℂ) r₁) ∧
        (∀ s ∈ closedBall (1 : ℂ) r₁, ‖selbergDelangeHolFactor G w s‖ ≤ B₁ * M) ∧
        (∀ s ∈ closedBall (1 : ℂ) r₁, ‖selbergDelangeCesaroHolFactor G w s‖ ≤ B₁ * M) := by
  obtain ⟨r₀, M₀, hr₀_pos, _, hM₀_pos, hr₀_sub, hM₀_bd⟩ :=
    exists_norm_zetaOnePow_le_on_closedBall_of_bound hB
  let r₁ : ℝ := min r₀ (min c₀ (1 / 2))
  have hr₁_pos : 0 < r₁ := lt_min hr₀_pos (lt_min hc₀ (by norm_num))
  have hr₁_le_r₀ : r₁ ≤ r₀ := min_le_left _ _
  have hr₁_le_half : r₁ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsub_zf : closedBall (1 : ℂ) r₁ ⊆ zetaZeroFreeDomain zetaZeroFreeConst :=
    (closedBall_subset_closedBall hr₁_le_r₀).trans hr₀_sub
  have hsub_reg : closedBall (1 : ℂ) r₁ ⊆ selbergDelangeRegion c₀ :=
    closedBall_subset_selbergDelangeRegion
      (le_min ((min_le_right _ _).trans (min_le_left _ _)) (by linarith))
  refine ⟨r₁, 4 * M₀, hr₁_pos, min_le_right _ _, by positivity, hsub_zf, fun a G w M hw hP ↦ ?_⟩
  have hM := hP.hM
  have hs_re : ∀ s ∈ closedBall (1 : ℂ) r₁, (1 / 2 : ℝ) ≤ s.re ∧ |s.im| ≤ 1 := fun s hs ↦ by
    rw [mem_closedBall, dist_eq_norm] at hs
    have h1 := abs_le.mp ((abs_re_le_norm (s - 1)).trans hs)
    have h2 := (abs_im_le_norm (s - 1)).trans hs
    simp only [sub_re, one_re, sub_im, one_im, sub_zero] at h1 h2; exact ⟨by linarith, by linarith⟩
  have hne0 : ∀ s ∈ closedBall (1 : ℂ) r₁, s ≠ 0 ∧ s + 1 ≠ 0 := fun s hs ↦
    ⟨fun h ↦ by have := (hs_re s hs).1; simp [h] at this; linarith,
     fun h ↦ by have := congrArg re h; simp at this; linarith [(hs_re s hs).1]⟩
  have hns : ∀ s ∈ closedBall (1 : ℂ) r₁, (1 / 2 : ℝ) ≤ ‖s‖ :=
    fun s hs ↦ (hs_re s hs).1.trans (re_le_norm s)
  have hG_bd : ∀ s ∈ closedBall (1 : ℂ) r₁, ‖G s‖ ≤ 2 * M := fun s hs ↦
    (hP.hbound s (hsub_reg hs)).trans ((mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow (by positivity) (by linarith [(hs_re s hs).2]) (by linarith)).trans <|
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 1 - δ ≤ 1)).trans_eq
          (Real.rpow_one 2)) hM).trans_eq (mul_comm M 2))
  have hGZ : DifferentiableOn ℂ (fun s ↦ G s * zetaOnePow w s) (closedBall (1 : ℂ) r₁) :=
    (hP.hdiff.mono hsub_reg).mul ((analyticOnNhd_zetaOnePow w).differentiableOn.mono hsub_zf)
  have hH_eq : selbergDelangeHolFactor G w = fun s ↦ G s * zetaOnePow w s / s :=
    funext (selbergDelangeHolFactor_def G w)
  have hHI_eq : selbergDelangeCesaroHolFactor G w =
      fun s ↦ G s * zetaOnePow w s / (s * (s + 1)) := funext (selbergDelangeCesaroHolFactor_def G w)
  refine ⟨hH_eq ▸ hGZ.div differentiableOn_id fun s hs ↦ (hne0 s hs).1,
    hHI_eq ▸ hGZ.div (differentiableOn_id.mul (differentiableOn_id.add (differentiableOn_const 1)))
      (fun s hs ↦ mul_ne_zero (hne0 s hs).1 (hne0 s hs).2), fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [selbergDelangeHolFactor_def, norm_div, norm_mul]
    exact (div_le_div₀ (by positivity) (mul_le_mul (hG_bd s hs) (hM₀_bd w hw s
      (closedBall_subset_closedBall hr₁_le_r₀ hs)) (norm_nonneg _) (by positivity))
      (by norm_num) (hns s hs)).trans_eq (by ring)
  · have hns1 : (1 : ℝ) ≤ ‖s + 1‖ :=
      (show (1 : ℝ) ≤ (s + 1).re by simp; linarith [(hs_re s hs).1]).trans (re_le_norm _)
    rw [selbergDelangeCesaroHolFactor_def, norm_div, norm_mul, norm_mul]
    exact (div_le_div₀ (by positivity) (mul_le_mul (hG_bd s hs) (hM₀_bd w hw s
      (closedBall_subset_closedBall hr₁_le_r₀ hs)) (norm_nonneg _) (by positivity))
      (by norm_num) (mul_le_mul (hns s hs) hns1 zero_le_one (norm_nonneg _))).trans_eq (by ring)

/-- Uniform Cauchy bound on `selbergDelangeKappa G w j` for `‖w‖ ≤ B` under `HasPropertyP`. -/
theorem exists_norm_selbergDelangeKappa_le_of_bound {B c₀ δ : ℝ} (hB : 0 ≤ B)
    (hc₀ : 0 < c₀) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) (G : ℂ → ℂ) (w : ℂ) (M : ℝ),
      ‖w‖ ≤ B → HasPropertyP a G w c₀ δ M → ‖selbergDelangeKappa G w j‖ ≤ C * M := by
  obtain ⟨r₁, B₁, hr₁, _, hB₁, _, hhol⟩ :=
    exists_selbergDelangeHolFactor_closedBall_bound_of_bound hB hc₀ hδ₀ hδ₁
  refine ⟨B₁ / r₁ ^ j, by positivity, fun a G w M hw hP ↦ ?_⟩
  obtain ⟨hd, _, hbd, _⟩ := hhol a G w M hw hP
  have h1 := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr₁
    (hd.mono closure_ball_subset_closedBall).diffContOnCl fun z hz ↦
      hbd z (sphere_subset_closedBall hz)
  rw [selbergDelangeKappa_def, norm_div, Complex.norm_natCast,
    div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos j))]
  exact h1.trans_eq (by ring)

/-- Uniform Cauchy bound on `selbergDelangeCesaroKappa G w j` for `‖w‖ ≤ B` under
`HasPropertyP`. -/
theorem exists_norm_selbergDelangeCesaroKappa_le_of_bound {B c₀ δ : ℝ} (hB : 0 ≤ B)
    (hc₀ : 0 < c₀) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) (G : ℂ → ℂ) (w : ℂ) (M : ℝ),
      ‖w‖ ≤ B → HasPropertyP a G w c₀ δ M → ‖selbergDelangeCesaroKappa G w j‖ ≤ C * M := by
  obtain ⟨r₁, B₁, hr₁, _, hB₁, _, hhol⟩ :=
    exists_selbergDelangeHolFactor_closedBall_bound_of_bound hB hc₀ hδ₀ hδ₁
  refine ⟨B₁ / r₁ ^ j, by positivity, fun a G w M hw hP ↦ ?_⟩
  obtain ⟨_, hd, _, hbd⟩ := hhol a G w M hw hP
  exact (norm_selbergDelangeCesaroKappa_le_of_closedBall hr₁ hd hbd j).trans_eq (by ring)

private lemma exists_norm_inv_Gamma_sub_le_of_bound (B : ℝ) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, ‖w‖ ≤ B → ‖(Gamma (w - (j : ℂ)))⁻¹‖ ≤ C := by
  have hcont : Continuous fun w : ℂ ↦ (Gamma (w - (j : ℂ)))⁻¹ :=
    differentiable_one_div_Gamma.continuous.comp (continuous_id.sub continuous_const)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) B).exists_bound_of_continuousOn hcont.continuousOn
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun w hw ↦
    (hC w (by simpa [mem_closedBall, dist_zero_right] using hw)).trans (le_max_left _ _)⟩

/-- Uniform bound on `selbergDelangeMu G w j` for `‖w‖ ≤ B` under `HasPropertyP`. -/
theorem exists_norm_selbergDelangeMu_le_of_bound {B c₀ δ : ℝ} (hB : 0 ≤ B)
    (hc₀ : 0 < c₀) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) (G : ℂ → ℂ) (w : ℂ) (M : ℝ),
      ‖w‖ ≤ B → HasPropertyP a G w c₀ δ M → ‖selbergDelangeMu G w j‖ ≤ C * M := by
  obtain ⟨C₁, hC₁, hκ⟩ := exists_norm_selbergDelangeKappa_le_of_bound hB hc₀ hδ₀ hδ₁ j
  obtain ⟨C₂, hC₂, hΓ⟩ := exists_norm_inv_Gamma_sub_le_of_bound B j
  refine ⟨C₁ * C₂, by positivity, fun a G w M hw hP ↦ ?_⟩; have hM := hP.hM
  rw [selbergDelangeMu_def, div_eq_mul_inv, norm_mul]
  exact (mul_le_mul (hκ a G w M hw hP) (hΓ w hw) (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Uniform bound on `selbergDelangeCesaroMu G w j` for `‖w‖ ≤ B` under `HasPropertyP`. -/
theorem exists_norm_selbergDelangeCesaroMu_le_of_bound {B c₀ δ : ℝ} (hB : 0 ≤ B)
    (hc₀ : 0 < c₀) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) (G : ℂ → ℂ) (w : ℂ) (M : ℝ),
      ‖w‖ ≤ B → HasPropertyP a G w c₀ δ M → ‖selbergDelangeCesaroMu G w j‖ ≤ C * M := by
  obtain ⟨C₁, hC₁, hκ⟩ := exists_norm_selbergDelangeCesaroKappa_le_of_bound hB hc₀ hδ₀ hδ₁ j
  obtain ⟨C₂, hC₂, hΓ⟩ := exists_norm_inv_Gamma_sub_le_of_bound B j
  refine ⟨C₁ * C₂, by positivity, fun a G w M hw hP ↦ ?_⟩; have hM := hP.hM
  rw [selbergDelangeCesaroMu_def, div_eq_mul_inv, norm_mul]
  exact (mul_le_mul (hκ a G w M hw hP) (hΓ w hw) (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-! ### Part 3: Auxiliary Analytic Estimates and Keyhole Remainder Bound for `‖w‖ ≤ B` -/

private lemma one_lt_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x :=
  lt_of_lt_of_le (by linarith [Real.log_three_gt_d9]) (Real.log_le_log (by norm_num) hx)

private lemma exp_neg_mul_sqrt_le_w_rpow_of_bound {B α k : ℝ} (hα : 0 < α) (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ w : ℂ, ‖w‖ ≤ B →
      L ^ k * Real.exp (-α * Real.sqrt L) ≤ C * L ^ (w.re - 1 - (J : ℝ)) := by
  let p : ℝ := k + B + (J : ℝ) + 1; let m : ℕ := ⌈2 * p⌉₊
  have hm : 2 * p ≤ (m : ℝ) := Nat.le_ceil (2 * p)
  refine ⟨(m.factorial : ℝ) / α ^ m, by positivity, fun L hL w hw ↦ ?_⟩
  have hL_pos : 0 < L := zero_lt_one.trans_le hL; have hS_pos := Real.sqrt_pos.mpr hL_pos
  have hw_lo : -B ≤ w.re := by linarith [neg_abs_le w.re, abs_re_le_norm w]
  have hinv : Real.exp (-α * Real.sqrt L) ≤ ((m.factorial : ℝ) / α ^ m) * L ^ (-(m : ℝ) / 2) := by
    rw [show -α * Real.sqrt L = -(α * Real.sqrt L) by ring, Real.exp_neg,
      show -(m : ℝ) / 2 = (1 / 2 : ℝ) * -(m : ℝ) by ring, Real.rpow_mul hL_pos.le,
      ← Real.sqrt_eq_rpow, Real.rpow_neg hS_pos.le, Real.rpow_natCast]
    exact (inv_anti₀ (by positivity) (Real.pow_div_factorial_le_exp (α * Real.sqrt L)
      (by positivity) m)).trans_eq <| by rw [inv_div, mul_pow]; ring
  calc L ^ k * Real.exp (-α * Real.sqrt L)
      ≤ L ^ k * (((m.factorial : ℝ) / α ^ m) * L ^ (-(m : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hL_pos.le _)
    _ = ((m.factorial : ℝ) / α ^ m) * L ^ (k + -(m : ℝ) / 2) := by rw [Real.rpow_add hL_pos]; ring
    _ ≤ ((m.factorial : ℝ) / α ^ m) * L ^ (w.re - 1 - (J : ℝ)) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (by dsimp only [p] at hm; linarith)) (by positivity)

private lemma integral_one_add_rpow_le {q T : ℝ} (hq : 0 < q) (hT : 2 ≤ T) :
    ∫ t in (2 : ℝ)..T, (1 + t) ^ (-(1 + q)) ≤ 1 / q := by
  have hderiv : ∀ t ∈ uIcc (2 : ℝ) T,
      HasDerivAt (fun u : ℝ ↦ -(1 / q) * (1 + u) ^ (-q)) ((1 + t) ^ (-(1 + q))) t := fun t ht ↦ by
    rw [uIcc_of_le hT] at ht; have hpos : 0 < 1 + t := by linarith [ht.1]
    refine (((Real.hasDerivAt_rpow_const (p := -q) (Or.inl hpos.ne')).comp t
      ((hasDerivAt_id t).const_add (1 : ℝ))).const_mul (-(1 / q))).congr_deriv ?_
    rw [mul_one, show -q - 1 = -(1 + q) by ring]; field_simp [hq.ne']
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 + t) ^ (-(1 + q))) (uIcc 2 T) :=
    ContinuousOn.rpow_const (by fun_prop) fun t ht ↦
      Or.inl (by rw [uIcc_of_le hT] at ht; linarith [ht.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    show -(1 / q) * (1 + T) ^ (-q) - -(1 / q) * (1 + 2) ^ (-q) =
      (1 / q) * ((3 : ℝ) ^ (-q) - (1 + T) ^ (-q)) by norm_num; ring]
  have h3 := (Real.rpow_le_rpow_of_exponent_le (x := (3 : ℝ)) (by norm_num)
    (by linarith : -q ≤ 0)).trans_eq (Real.rpow_zero 3)
  nlinarith [div_pos one_pos hq, Real.rpow_nonneg (show 0 ≤ 1 + T by linarith) (-q)]

private lemma norm_cpow_neg_le_pi_of_bound {B : ℝ} {u w : ℂ} (hB : 0 ≤ B) (hu : u ≠ 0)
    (hw : ‖w‖ ≤ B) : ‖u ^ (-w)‖ ≤ ‖u‖ ^ (-w.re) * Real.exp (π * B) := by
  rw [cpow_def_of_ne_zero hu, Complex.norm_exp,
    show (log u * -w).re = -w.re * Real.log ‖u‖ + w.im * arg u by simp [log_re, log_im]; ring,
    Real.exp_add, Real.rpow_def_of_pos (norm_pos_iff.mpr hu), mul_comm (-w.re)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
  exact ((by simpa [abs_mul] using le_abs_self (w.im * arg u) :
    w.im * arg u ≤ |w.im| * |arg u|)).trans ((mul_le_mul ((abs_im_le_norm w).trans hw)
      (abs_arg_le_pi u) (abs_nonneg _) hB).trans_eq (mul_comm _ _))

private lemma norm_ofReal_cpow_add_one {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ‖(x : ℂ) ^ (s + 1)‖ = x ^ 2 * Real.exp ((s.re - 1) * Real.log x) := by
  rw [norm_cpow_eq_rpow_re_of_pos hx, add_re, one_re, ← Real.rpow_two x,
    Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx, ← Real.exp_add]; congr 1; ring

private lemma rect_mem_regions {c₀ c_ζ r T : ℝ} (hc₀ : 0 < c₀) (hc_ζ : 0 < c_ζ)
    (hc_ζ_le : c_ζ ≤ zetaZeroFreeConst / 2) (hT : 0 ≤ T)
    (hr_min : r ≤ min c₀ c_ζ / (Real.log (T + 3) + 2)) {s : ℂ}
    (hre : 1 - r ≤ s.re) (him : |s.im| ≤ T) :
    s ∈ selbergDelangeRegion c₀ ∧ 1 - c_ζ / (Real.log (|s.im| + 3) + 2) ≤ s.re ∧
      s ∈ zetaZeroFreeDomain zetaZeroFreeConst := by
  have hlog_T : Real.log (|s.im| + 3) + 2 ≤ Real.log (T + 3) + 2 := by gcongr
  have hlog_pos : 0 < Real.log (|s.im| + 3) + 2 := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ |s.im| + 3 by linarith [abs_nonneg s.im])]
  have h1 : r ≤ c_ζ / (Real.log (|s.im| + 3) + 2) := hr_min.trans
    ((div_le_div_of_nonneg_right (min_le_right _ _) (by linarith)).trans
      (div_le_div_of_nonneg_left hc_ζ.le hlog_pos hlog_T))
  have h0 : max 0 (Real.log |s.im|) ≤ Real.log (T + 3) :=
    max_le (Real.log_nonneg (by linarith)) <| (eq_or_lt_of_le (abs_nonneg s.im)).elim
      (fun h0' ↦ by rw [← h0', Real.log_zero]; exact Real.log_nonneg (by linarith))
      (fun hpos ↦ Real.log_le_log hpos (by linarith))
  have h2 : r ≤ c₀ / (1 + max 0 (Real.log |s.im|)) := hr_min.trans
    ((div_le_div_of_nonneg_right (min_le_left _ _) (by linarith)).trans
      (div_le_div_of_nonneg_left hc₀.le (by linarith [le_max_left 0 (Real.log |s.im|)])
        (by linarith)))
  have h3 := div_lt_div_of_pos_right (show c_ζ < zetaZeroFreeConst by
    linarith [zetaZeroFreeConst_pos]) hlog_pos
  exact ⟨by rw [mem_selbergDelangeRegion]; linarith, by linarith,
    by rw [mem_zetaZeroFreeDomain]; linarith⟩

private lemma norm_cesaro_integrand_hi_le {a : ℕ → ℂ} {G : ℂ → ℂ} {w s : ℂ}
    {c₀ δ M C_ζ x : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hC_ζ : 0 < C_ζ)
    (hP : HasPropertyP a G w c₀ δ M) (hx : 0 < x)
    (hs_reg : s ∈ selbergDelangeRegion c₀) (him2 : 2 ≤ |s.im|)
    (hζ : ‖zetaPow w s‖ ≤ C_ζ * (|s.im| + 4) ^ (δ / 4)) :
    ‖(s - 1) ^ (-w) * selbergDelangeCesaroHolFactor G w s * (x : ℂ) ^ (s + 1)‖ ≤
      16 * C_ζ * M * x ^ 2 * Real.exp ((s.re - 1) * Real.log x) *
        (1 + |s.im|) ^ (-(1 + 3 * δ / 4)) := by
  have hM := hP.hM; have h1im : 0 < 1 + |s.im| := by positivity
  have hf_rew : (s - 1) ^ (-w) * selbergDelangeCesaroHolFactor G w s * (x : ℂ) ^ (s + 1) =
      zetaPow w s * G s / (s * (s + 1)) * (x : ℂ) ^ (s + 1) := by
    simp only [selbergDelangeCesaroHolFactor_def, zetaPow_def]; ring
  have hζ' : ‖zetaPow w s‖ ≤ 4 * C_ζ * (1 + |s.im|) ^ (δ / 4) := by
    have ha := Real.rpow_le_rpow (by positivity) (show |s.im| + 4 ≤ 4 * (1 + |s.im|) by
      linarith [abs_nonneg s.im]) (by positivity : 0 ≤ δ / 4)
    have hb := (Real.rpow_le_rpow_of_exponent_le (x := (4 : ℝ)) (by norm_num)
      (by linarith : δ / 4 ≤ 1)).trans_eq (Real.rpow_one 4)
    exact (hζ.trans ((mul_le_mul_of_nonneg_left ha hC_ζ.le).trans_eq
      (by rw [Real.mul_rpow (by norm_num) (by positivity)]))).trans
      ((by gcongr : _ ≤ C_ζ * (4 * _)).trans_eq (by ring))
  have hden : (1 + |s.im|) ^ 2 / 4 ≤ ‖s * (s + 1)‖ := by
    have hs1 := (by linarith : (1 + |s.im|) / 2 ≤ |s.im|).trans (abs_im_le_norm s)
    have hs2 := (by linarith : (1 + |s.im|) / 2 ≤ |s.im|).trans
      ((show |(s + 1).im| = |s.im| by simp) ▸ abs_im_le_norm (s + 1))
    rw [norm_mul]; nlinarith [abs_nonneg s.im]
  rw [hf_rew, norm_mul, norm_div, norm_mul, norm_ofReal_cpow_add_one hx s]
  have hfrac : ‖zetaPow w s‖ * ‖G s‖ / ‖s * (s + 1)‖ ≤
      16 * C_ζ * M * (1 + |s.im|) ^ (-(1 + 3 * δ / 4)) := by
    calc ‖zetaPow w s‖ * ‖G s‖ / ‖s * (s + 1)‖
        ≤ (4 * C_ζ * (1 + |s.im|) ^ (δ / 4)) * (M * (1 + |s.im|) ^ (1 - δ)) /
            ((1 + |s.im|) ^ 2 / 4) :=
          div_le_div₀ (by positivity) (mul_le_mul hζ' (hP.hbound s hs_reg) (norm_nonneg _)
            (by positivity)) (by positivity) hden
      _ = 16 * C_ζ * M *
            ((1 + |s.im|) ^ (δ / 4) * (1 + |s.im|) ^ (1 - δ) / (1 + |s.im|) ^ (2 : ℝ)) := by
          rw [Real.rpow_two]; field_simp; ring
      _ = 16 * C_ζ * M * (1 + |s.im|) ^ (-(1 + 3 * δ / 4)) := by
          rw [← Real.rpow_add h1im, ← Real.rpow_sub h1im]
          congr 2; ring
  exact (mul_le_mul_of_nonneg_right hfrac (by positivity)).trans_eq (by ring)

private lemma exp_mul_pow_le_exp_half_unit {σ : ℝ} (hσ : σ ≤ 1) (m : ℕ) :
    Real.exp σ * (|σ| + 1) ^ m ≤
      Real.exp (3 / 2) * (2 ^ m * (m.factorial : ℝ)) * Real.exp ((1 / 2 : ℝ) * σ) := by
  set v : ℝ := 3 - σ
  have hv_ge : |σ| + 1 ≤ v := by
    rcases le_or_gt σ 0 with h | h <;> [rw [abs_of_nonpos h]; rw [abs_of_pos h]] <;> linarith
  have hfac := Real.pow_div_factorial_le_exp (v / 2) (by linarith [abs_nonneg σ]) m
  rw [div_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m)),
    div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ m)] at hfac
  have he : Real.exp σ * Real.exp (v / 2) = Real.exp (3 / 2) * Real.exp ((1 / 2) * σ) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; simp only [v]; ring
  exact (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) hv_ge m).trans
    (show v ^ m ≤ 2 ^ m * (m.factorial : ℝ) * Real.exp (v / 2) by linarith))
    (Real.exp_pos σ).le).trans_eq <| by linear_combination (2 ^ m * (m.factorial : ℝ)) * he

private lemma norm_slitKeyholeIntegral_le_of_bound {r B_w B x : ℝ} {w : ℂ} {J : ℕ} {h : ℂ → ℂ}
    (hr : 0 ≤ r) (hx : 1 < x) (hB_w : 0 ≤ B_w) (hw : ‖w‖ ≤ B_w) (hB : 0 ≤ B)
    (hcont : ContinuousOn h
      (Icc (1 - r) (1 + (Real.log x)⁻¹) ×ℂ Icc (-(Real.log x)⁻¹) (Real.log x)⁻¹))
    (hbound : ∀ s ∈ Icc (1 - r) (1 + (Real.log x)⁻¹) ×ℂ Icc (-(Real.log x)⁻¹) (Real.log x)⁻¹,
      ‖h s‖ ≤ B * ‖s - 1‖ ^ J) :
    ‖slitKeyholeIntegral r (Real.log x)⁻¹ w x h‖ ≤
      (3 * Real.exp (π * B_w + 2) / π) *
        ((2 : ℝ) ^ (J + ⌈B_w⌉₊ + 1) * ((J + ⌈B_w⌉₊ + 1).factorial : ℝ)) *
        B * x ^ 2 * (Real.log x) ^ (w.re - 1 - (J : ℝ)) := by
  set L := Real.log x; set ρ := L⁻¹; set N : ℕ := J + ⌈B_w⌉₊ + 1
  have hL : 0 < L := Real.log_pos hx; have hρ : 0 < ρ := inv_pos.mpr hL
  have hx0 : 0 < x := by linarith
  have hle_x : 1 - r ≤ 1 + ρ := by linarith
  have hw_re : -B_w ≤ w.re := by linarith [neg_abs_le w.re, abs_re_le_norm w]
  set f : ℂ → ℂ := fun s ↦ (s - 1) ^ (-w) * h s * (x : ℂ) ^ (s + 1)
  set K := B * Real.exp (π * B_w) * x ^ 2 * L ^ (w.re - (J : ℝ))
  set F : ℝ := (2 : ℝ) ^ N * (N.factorial : ℝ)
  set M0 := B * Real.exp (π * B_w + 2) * x ^ 2 * L ^ (w.re - 1 - (J : ℝ))
  have hL_pow : L ^ (w.re - (J : ℝ)) * L⁻¹ = L ^ (w.re - 1 - (J : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hL]; congr 1; ring
  have hpt : ∀ {s : ℂ}, s ∈ Icc (1 - r) (1 + ρ) ×ℂ Icc (-ρ) ρ → ρ ≤ ‖s - 1‖ →
      ‖f s‖ ≤ K * ((‖s - 1‖ * L) ^ N * Real.exp ((s.re - 1) * L)) := fun {s} hs hdist ↦ by
    have hs_ne : s - 1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hρ hdist)
    have h1L : 1 ≤ ‖s - 1‖ * L := by
      simpa [ρ, inv_mul_cancel₀ hL.ne'] using mul_le_mul_of_nonneg_right hdist hL.le
    have hrpow : ‖s - 1‖ ^ (-w.re) * ‖s - 1‖ ^ J ≤ L ^ (w.re - (J : ℝ)) * (‖s - 1‖ * L) ^ N := by
      rw [show ‖s - 1‖ ^ (-w.re) * ‖s - 1‖ ^ J = L ^ (w.re - (J : ℝ)) * (‖s - 1‖ * L) ^
          ((J : ℝ) - w.re) by
        rw [← Real.rpow_natCast ‖s - 1‖ J, ← Real.rpow_add (norm_pos_iff.mpr hs_ne),
          Real.mul_rpow (norm_nonneg _) hL.le, ← mul_assoc, mul_comm (L ^ _), mul_assoc,
          ← Real.rpow_add hL, show w.re - (J : ℝ) + ((J : ℝ) - w.re) = 0 by ring, Real.rpow_zero,
          mul_one, show -w.re + (J : ℝ) = (J : ℝ) - w.re by ring]]
      have hNJ : (J : ℝ) - w.re ≤ (N : ℝ) := by have := Nat.le_ceil B_w; push_cast [N]; linarith
      exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le h1L hNJ).trans_eq
        (Real.rpow_natCast _ _)) (Real.rpow_nonneg hL.le _)
    simp only [f, norm_mul, norm_ofReal_cpow_add_one hx0 s]
    calc ‖(s - 1) ^ (-w)‖ * ‖h s‖ * (x ^ 2 * Real.exp ((s.re - 1) * L))
        ≤ (‖s - 1‖ ^ (-w.re) * Real.exp (π * B_w)) * (B * ‖s - 1‖ ^ J) *
            (x ^ 2 * Real.exp ((s.re - 1) * L)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (norm_cpow_neg_le_pi_of_bound hB_w hs_ne hw)
            (hbound s hs) (norm_nonneg _) (by positivity)) (by positivity)
      _ = (B * Real.exp (π * B_w) * x ^ 2) * (‖s - 1‖ ^ (-w.re) * ‖s - 1‖ ^ J) *
            Real.exp ((s.re - 1) * L) := by ring
      _ ≤ (B * Real.exp (π * B_w) * x ^ 2) * (L ^ (w.re - (J : ℝ)) * (‖s - 1‖ * L) ^ N) *
            Real.exp ((s.re - 1) * L) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (by positivity))
            (Real.exp_pos _).le
      _ = K * ((‖s - 1‖ * L) ^ N * Real.exp ((s.re - 1) * L)) := by
          simp only [K, L]; ring
  have hhoriz_bd : ∀ {y : ℝ}, |y| = ρ →
      ‖∫ σ in (1 - r)..(1 + ρ), f ((σ : ℂ) + y * I)‖ ≤ 2 * M0 * F := fun {y} hy ↦ by
    have hy_ne : y ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hy; linarith
    let γ : ℝ → ℂ := fun u ↦ (u : ℂ) + y * I; have hγ : Continuous γ := by fun_prop
    have hmem : ∀ u ∈ uIcc (1 - r) (1 + ρ), γ u ∈ Icc (1 - r) (1 + ρ) ×ℂ Icc (-ρ) ρ :=
      fun u hu ↦ ⟨by simpa [γ, uIcc_of_le hle_x] using hu, by simpa [γ] using abs_le.mp hy.le⟩
    have hint_f : IntervalIntegrable (fun σ : ℝ ↦ f (γ σ)) volume (1 - r) (1 + ρ) :=
      ContinuousOn.intervalIntegrable fun σ hσ ↦ (((continuousAt_cpow_const (b := -w)
        (Or.inr (by simp [γ, hy_ne]))).comp (f := fun u : ℝ ↦ γ u - 1)
        (by fun_prop)).continuousWithinAt.mul ((hcont _ (hmem σ hσ)).comp (f := γ)
        hγ.continuousWithinAt hmem)).mul ((continuousAt_const_cpow (ofReal_ne_zero.mpr
        hx0.ne')).comp (f := fun u : ℝ ↦ γ u + 1) (by fun_prop)).continuousWithinAt
    refine ((intervalIntegral.norm_integral_le_integral_norm hle_x).trans <|
      intervalIntegral.integral_mono_on hle_x hint_f.norm ((by fun_prop : Continuous
        fun σ : ℝ ↦ K * (Real.exp (3 / 2) * F * Real.exp ((1 / 2 : ℝ) * (L * (σ - 1))))
        ).intervalIntegrable _ _) fun σ hσ ↦ ?_).trans ?_
    · set s := γ σ
      have hs_add : ‖s - 1‖ ≤ |σ - 1| + ρ := by
        rw [show s - 1 = ((σ - 1 : ℝ) : ℂ) + y * I by simp [s, γ]; ring]
        exact (norm_add_le _ _).trans_eq
          (by simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
            hy])
      have hs_le : ‖s - 1‖ * L ≤ |L * (σ - 1)| + 1 := (mul_le_mul_of_nonneg_right hs_add
        hL.le).trans_eq <| by rw [add_mul, ← abs_of_pos hL, ← abs_mul, abs_of_pos hL,
          inv_mul_cancel₀ hL.ne']; congr 2; ring
      have hexp := exp_mul_pow_le_exp_half_unit (show L * (σ - 1) ≤ 1 by
        have := mul_le_mul_of_nonneg_left hσ.2 hL.le
        rw [mul_add, mul_one, mul_inv_cancel₀ hL.ne'] at this; linarith) N
      rw [mul_comm (Real.exp _)] at hexp
      refine (hpt ⟨by simpa [s, γ] using hσ, by simpa [s, γ] using abs_le.mp hy.le⟩
        (by simpa [s, γ, hy] using abs_im_le_norm (s - 1))).trans ?_
      rw [show (s.re - 1) * L = L * (σ - 1) by simp [s, γ]; ring]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hs_le _) (Real.exp_pos _).le).trans hexp) (by positivity)
    · simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
      have hint_e : ∫ σ in (1 - r)..(1 + ρ), Real.exp ((1 / 2 : ℝ) * (L * (σ - 1))) ≤
          2 * L⁻¹ * Real.exp (1 / 2) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ ↦ ((((((hasDerivAt_id'
          σ).sub_const 1).const_mul L).const_mul (1 / 2 : ℝ)).exp).const_mul (2 * L⁻¹)).congr_deriv
          (by field_simp [hL.ne'])) ((by fun_prop : Continuous _).intervalIntegrable _ _),
          show (1 / 2 : ℝ) * (L * (1 + ρ - 1)) = 1 / 2 by
            rw [add_sub_cancel_left, mul_inv_cancel₀ hL.ne', mul_one]]
        nlinarith [Real.exp_pos ((1 / 2 : ℝ) * (L * (1 - r - 1))), inv_pos.mpr hL]
      have hexp2 : Real.exp (π * B_w) * (Real.exp (3 / 2) * Real.exp (1 / 2)) =
          Real.exp (π * B_w + 2) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      exact (by gcongr : K * (Real.exp (3 / 2) * (F *
        ∫ σ in (1 - r)..(1 + ρ), Real.exp ((1 / 2 : ℝ) * (L * (σ - 1))))) ≤
        K * (Real.exp (3 / 2) * (F * (2 * L⁻¹ * Real.exp (1 / 2))))).trans_eq <| by
        simp only [K, M0]; rw [← hexp2, ← hL_pow]; ring
  have hcap_bd : ‖∫ t in (-ρ)..ρ, f (((1 + ρ : ℝ) : ℂ) + t * I)‖ ≤ 2 * M0 * F :=
    (intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t ↦ f (((1 + ρ : ℝ) : ℂ) +
      t * I)) (C := K * Real.exp 2 * F) fun t ht ↦ by
        rw [uIoc_of_le (by linarith : -ρ ≤ ρ)] at ht; set s : ℂ := ((1 + ρ : ℝ) : ℂ) + t * I
        have hs_le : ‖s - 1‖ * L ≤ 2 := (mul_le_mul_of_nonneg_right (show ‖s - 1‖ ≤ ρ + ρ by
          rw [show s - 1 = (ρ : ℂ) + t * I by simp [s]; ring]
          have h2 : ‖(ρ : ℂ) + t * I‖ ≤ ρ + |t| :=
            (norm_add_le _ _).trans_eq (by simp [abs_of_pos hρ])
          linarith [abs_le.mpr ⟨ht.1.le, ht.2⟩]) hL.le).trans_eq <| by
            rw [add_mul, inv_mul_cancel₀ hL.ne']; norm_num
        refine (hpt ⟨by simp [s, hle_x], by simpa [s] using ⟨ht.1.le, ht.2⟩⟩
          ((by simp [s, abs_of_pos hρ] : ρ ≤ |(s - 1).re|).trans (abs_re_le_norm (s - 1)))).trans ?_
        rw [show (s.re - 1) * L = 1 by simp [s, ρ, inv_mul_cancel₀ hL.ne']]
        have hF : (‖s - 1‖ * L) ^ N ≤ F := (pow_le_pow_left₀ (by positivity) hs_le _).trans
          (le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.factorial_pos N))
        exact (mul_le_mul_of_nonneg_left (mul_le_mul hF (Real.exp_le_exp.mpr
          (by norm_num : (1 : ℝ) ≤ 2)) (Real.exp_pos _).le (by positivity))
          (by simp only [K]; positivity)).trans_eq (by ring)).trans_eq <| by
      rw [sub_neg_eq_add, abs_of_pos (by linarith : 0 < ρ + ρ)]; simp only [K, M0, ρ]
      rw [Real.exp_add, ← hL_pow]; ring
  have hbot : ‖∫ σ in (1 - r)..(1 + ρ), f ((σ : ℂ) - ρ * I)‖ ≤ 2 * M0 * F := by
    simpa [sub_eq_add_neg] using hhoriz_bd (y := -ρ) (by rw [abs_neg, abs_of_pos hρ])
  have htop := hhoriz_bd (y := ρ) (abs_of_pos hρ)
  have h1 := norm_add_le (∫ σ in (1 - r)..(1 + ρ), f ((σ : ℂ) - ρ * I))
    (I * ∫ t in (-ρ)..ρ, f (((1 + ρ : ℝ) : ℂ) + t * I))
  rw [norm_mul, norm_I, one_mul] at h1
  rw [slitKeyholeIntegral_def, stadiumKeyholeIntegral_def, norm_mul, norm_inv,
    show ‖(2 * (π : ℂ) * I)‖ = 2 * π by simp [abs_of_pos Real.pi_pos]]
  have htot :
      ‖(∫ σ in (1 - r)..(1 + ρ), f ((σ : ℂ) - ρ * I)) +
        I * (∫ t in (-ρ)..ρ, f (((1 + ρ : ℝ) : ℂ) + t * I)) -
        (∫ σ in (1 - r)..(1 + ρ), f ((σ : ℂ) + ρ * I))‖ ≤ 6 * M0 * F :=
    (norm_sub_le _ _).trans (by linarith)
  exact (mul_le_mul_of_nonneg_left htot (by positivity)).trans_eq <| by
    simp only [M0, F, N]; field_simp [Real.pi_ne_zero]; ring

/-! ### Part 4: Keyhole, Outer-Edge, and Small-`x` Majorant Estimates -/

private lemma cesaro_keyhole_bound_of_bound {B c₀ δ r₁ B₁ κ : ℝ} {J : ℕ}
    (hB : 0 ≤ B) (hr₁ : 0 < r₁) (hB₁ : 0 < B₁) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) (G : ℂ → ℂ) (w : ℂ) (M r x : ℝ),
      ‖w‖ ≤ B → HasPropertyP a G w c₀ δ M →
      DifferentiableOn ℂ (selbergDelangeCesaroHolFactor G w) (closedBall (1 : ℂ) r₁) →
      (∀ s ∈ closedBall (1 : ℂ) r₁, ‖selbergDelangeCesaroHolFactor G w s‖ ≤ B₁ * M) →
      3 ≤ x → 0 ≤ r → r ≤ r₁ / 4 → (Real.log x)⁻¹ ≤ r₁ / 8 →
      κ * Real.sqrt (Real.log x) ≤ r * Real.log x →
      ‖slitKeyholeIntegral r (Real.log x)⁻¹ w x (selbergDelangeCesaroHolFactor G w) -
        (x : ℂ) ^ 2 * ∑ k ∈ Finset.range J,
          selbergDelangeCesaroMu G w k * ((Real.log x : ℂ) ^ (w - 1 - (k : ℂ)))‖ ≤
        C * M * x ^ 2 * (Real.log x) ^ (w.re - 1 - (J : ℝ)) := by
  obtain ⟨Ce, hCe, hCe_bd⟩ :=
    exp_neg_mul_sqrt_le_w_rpow_of_bound (B := B) (α := κ / 2) (k := B) (by positivity) J
  let M_w : ℕ := J + ⌈B⌉₊; let Ck : ℝ := ∑ k ∈ Finset.range J, B₁ / r₁ ^ k
  let CH := (2 * Real.exp (1 / 2) / π) * ((2 : ℝ) ^ M_w * (M_w.factorial : ℝ)) * Real.exp (π * B)
  let Crem := (3 * Real.exp (π * B + 2) / π) *
    ((2 : ℝ) ^ (J + ⌈B⌉₊ + 1) * ((J + ⌈B⌉₊ + 1).factorial : ℝ)) * (2 * B₁ / r₁ ^ J)
  refine ⟨Ck * CH * Ce + Crem, by positivity,
    fun a G w M r x hw hP hdiff hbd hx hr0 hrr₁ hρr₁ hrL ↦ ?_⟩
  have hM := hP.hM; set L := Real.log x; set ρ := L⁻¹
  have hL1 : 1 < L := one_lt_log_of_three_le hx; have hL_pos : 0 < L := zero_lt_one.trans hL1
  have hρ_pos : 0 < ρ := inv_pos.mpr hL_pos
  have hx0 : 0 < x := by linarith
  have hw_re_hi : w.re ≤ B := (re_le_norm w).trans hw
  let H_I := selbergDelangeCesaroHolFactor G w
  let P_I : ℂ → ℂ := fun s ↦ ∑ k ∈ Finset.range J, selbergDelangeCesaroKappa G w k * (s - 1) ^ k
  let R_I : ℂ → ℂ := fun s ↦ H_I s - P_I s
  have hbox : Icc (1 - r) (1 + ρ) ×ℂ Icc (-ρ) ρ ⊆ closedBall (1 : ℂ) (r₁ / 2) :=
    stadiumBox_subset_closedBall ((add_le_add (max_le hrr₁ (by linarith)) hρr₁).trans (by linarith))
  have hP_cont : ContinuousOn P_I (Icc (1 - r) (1 + ρ) ×ℂ Icc (-ρ) ρ) := by fun_prop
  have hR_cont : ContinuousOn R_I (Icc (1 - r) (1 + ρ) ×ℂ Icc (-ρ) ρ) :=
    (hdiff.continuousOn.mono (hbox.trans (closedBall_subset_closedBall (by linarith)))).sub hP_cont
  have hdiff_eq : slitKeyholeIntegral r ρ w x H_I -
      (x : ℂ) ^ 2 * ∑ k ∈ Finset.range J,
        selbergDelangeCesaroMu G w k * ((L : ℂ) ^ (w - 1 - (k : ℂ))) =
      ((x : ℂ) ^ 2 * ∑ k ∈ Finset.range J, selbergDelangeCesaroKappa G w k *
        ((L : ℂ) ^ (w - 1 - (k : ℂ))) *
        (hankelPowerKeyhole (r * L) 1 (w - (k : ℂ)) - (Gamma (w - (k : ℂ)))⁻¹)) +
      slitKeyholeIntegral r ρ w x R_I := by
    have hH_split : slitKeyholeIntegral r ρ w x H_I =
        slitKeyholeIntegral r ρ w x P_I + slitKeyholeIntegral r ρ w x R_I := by
      rw [← slitKeyholeIntegral_add hr0 hρ_pos hx0 w hP_cont hR_cont]; congr 1; funext s; simp [R_I]
    have hP_eval : slitKeyholeIntegral r ρ w x P_I =
        (x : ℂ) ^ 2 * ∑ k ∈ Finset.range J, selbergDelangeCesaroKappa G w k *
          ((L : ℂ) ^ (w - 1 - (k : ℂ))) * hankelPowerKeyhole (r * L) 1 (w - (k : ℂ)) := by
      rw [show P_I = fun s ↦ ∑ k ∈ Finset.range J,
          (fun k s ↦ selbergDelangeCesaroKappa G w k * (s - 1) ^ k) k s from rfl,
        slitKeyholeIntegral_finset_sum (Finset.range J) hr0 hρ_pos hx0 w
          (H := fun k s ↦ selbergDelangeCesaroKappa G w k * (s - 1) ^ k) (fun _ _ ↦ by fun_prop),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [slitKeyholeIntegral_const_mul, slitKeyholeIntegral_sub_one_pow hρ_pos (by linarith) w k,
        show ρ * L = 1 from inv_mul_cancel₀ hL_pos.ne']; ring
    rw [hH_split, hP_eval, add_sub_right_comm, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [selbergDelangeCesaroMu_def, div_eq_mul_inv]; ring
  have hrem_bd :
      ‖slitKeyholeIntegral r ρ w x R_I‖ ≤ Crem * M * x ^ 2 * L ^ (w.re - 1 - (J : ℝ)) :=
    (norm_slitKeyholeIntegral_le_of_bound (B := 2 * B₁ / r₁ ^ J * M) hr0 (by linarith) hB hw
      (by positivity) hR_cont fun s hs ↦
        (norm_selbergDelangeCesaroHolFactor_sub_taylor_le hr₁ (by positivity)
          hdiff hbd J (hbox hs)).trans_eq (by ring)).trans_eq (by dsimp only [Crem]; ring)
  have htail_bd : ‖(x : ℂ) ^ 2 * ∑ k ∈ Finset.range J, selbergDelangeCesaroKappa G w k *
        ((L : ℂ) ^ (w - 1 - (k : ℂ))) *
        (hankelPowerKeyhole (r * L) 1 (w - (k : ℂ)) - (Gamma (w - (k : ℂ)))⁻¹)‖ ≤
      (Ck * CH * Ce) * M * x ^ 2 * L ^ (w.re - 1 - (J : ℝ)) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    have hCk_nn : 0 ≤ Ck := Finset.sum_nonneg fun k _ ↦ by positivity
    have hsum_item : ∀ k ∈ Finset.range J,
        ‖selbergDelangeCesaroKappa G w k * ((L : ℂ) ^ (w - 1 - (k : ℂ))) *
          (hankelPowerKeyhole (r * L) 1 (w - (k : ℂ)) - (Gamma (w - (k : ℂ)))⁻¹)‖ ≤
          (B₁ / r₁ ^ k) * (M * CH * (L ^ B * Real.exp (-(κ / 2) * Real.sqrt L))) := by
      intro k hk
      have hkJ : (k : ℝ) ≤ (J : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk).le
      have hκk : ‖selbergDelangeCesaroKappa G w k‖ ≤ (B₁ / r₁ ^ k) * M :=
        (norm_selbergDelangeCesaroKappa_le_of_closedBall hr₁ hdiff hbd k).trans_eq (by ring)
      have hLpow : ‖(L : ℂ) ^ (w - 1 - (k : ℂ))‖ ≤ L ^ B := by
        rw [norm_cpow_eq_rpow_re_of_pos hL_pos]
        exact Real.rpow_le_rpow_of_exponent_le hL1.le (by simp; linarith)
      have hm_le : ⌈max (-(w - (k : ℂ)).re) 0⌉₊ ≤ M_w := Nat.ceil_le.mpr (max_le (by
        have := Nat.le_ceil B; simp only [sub_re, natCast_re, neg_sub]
        push_cast [M_w]; linarith [neg_abs_le w.re, abs_re_le_norm w]) (by positivity))
      have hH : ‖hankelPowerKeyhole (r * L) 1 (w - (k : ℂ)) -
          (Gamma (w - (k : ℂ)))⁻¹‖ ≤ CH * Real.exp (-(κ / 2) * Real.sqrt L) :=
        (norm_hankelPowerKeyhole_sub_inv_Gamma_le (mul_nonneg hr0 hL_pos.le)
          (w - (k : ℂ))).trans (by
          have hpow2 : (2 : ℝ) ^ ⌈max (-(w - (k : ℂ)).re) 0⌉₊ ≤ (2 : ℝ) ^ M_w :=
            pow_le_pow_right₀ (by norm_num) hm_le
          have hfacm : (⌈max (-(w - (k : ℂ)).re) 0⌉₊.factorial : ℝ) ≤ (M_w.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le hm_le
          have hexp_im : Real.exp (π * |(w - (k : ℂ)).im|) ≤ Real.exp (π * B) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              (by simpa using (abs_im_le_norm w).trans hw) Real.pi_pos.le)
          have hexp_r := Real.exp_le_exp.mpr (by linarith : -(r * L) / 2 ≤ -(κ / 2) * Real.sqrt L)
          dsimp only [CH]; gcongr)
      rw [norm_mul, norm_mul]
      exact (mul_le_mul (mul_le_mul hκk hLpow (norm_nonneg _) (by positivity)) hH
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hsum_le : ‖∑ k ∈ Finset.range J, selbergDelangeCesaroKappa G w k *
          ((L : ℂ) ^ (w - 1 - (k : ℂ))) *
          (hankelPowerKeyhole (r * L) 1 (w - (k : ℂ)) - (Gamma (w - (k : ℂ)))⁻¹)‖ ≤
        Ck * M * CH * (L ^ B * Real.exp (-(κ / 2) * Real.sqrt L)) :=
      ((norm_sum_le _ _).trans (Finset.sum_le_sum hsum_item)).trans_eq <| by
        rw [← Finset.sum_mul]; dsimp only [Ck]; ring
    exact (mul_le_mul_of_nonneg_left (hsum_le.trans (mul_le_mul_of_nonneg_left
      (hCe_bd L hL1.le w hw) (by positivity))) (by positivity)).trans_eq (by ring)
  rw [hdiff_eq]; exact (norm_add_le _ _).trans (by linarith)

private lemma left_edge_intervalIntegrable {G : ℂ → ℂ} {w : ℂ} {r c T ρ x sgn a₁ b₁ : ℝ}
    (hx0 : 0 < x) (hρ : 0 < ρ) (hre_u : 1 - r ≤ c) (habs : |sgn| = 1)
    (ha₁ : ρ ≤ a₁) (hab₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ T)
    (hH_rect : DifferentiableOn ℂ (selbergDelangeCesaroHolFactor G w)
      (Icc (1 - r) c ×ℂ Icc (-T) T)) :
    IntervalIntegrable (fun t : ℝ ↦ (((1 - r : ℝ) : ℂ) + (sgn * t : ℝ) * I - 1) ^ (-w) *
      selbergDelangeCesaroHolFactor G w (((1 - r : ℝ) : ℂ) + (sgn * t : ℝ) * I) *
      (x : ℂ) ^ ((((1 - r : ℝ) : ℂ) + (sgn * t : ℝ) * I) + 1)) volume a₁ b₁ := by
  let γ : ℝ → ℂ := fun t ↦ ((1 - r : ℝ) : ℂ) + (sgn * t : ℝ) * I; have hγ : Continuous γ := by
    fun_prop
  have hmaps : ∀ t ∈ uIcc a₁ b₁, γ t ∈ Icc (1 - r) c ×ℂ Icc (-T) T := fun t ht ↦ by
    rw [uIcc_of_le hab₁] at ht
    have hiu : |sgn * t| = t := by rw [abs_mul, habs, one_mul, abs_of_pos (by linarith [ht.1])]
    exact ⟨⟨by simp [γ], by simp [γ, hre_u]⟩,
      by simpa [γ] using abs_le.mp (by rw [hiu]; exact ht.2.trans hb₁)⟩
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
  have ht' := (uIcc_of_le hab₁) ▸ ht
  have hslit : γ t - 1 ∈ slitPlane := Or.inr fun h0 ↦ by
    have h0' : |sgn * t| = 0 := by simpa [γ] using congrArg abs h0
    rw [abs_mul, habs, one_mul, abs_of_pos (by linarith [ht'.1])] at h0'; linarith [ht'.1]
  exact (((continuousAt_cpow_const (b := -w) hslit).comp (f := fun u ↦ γ u - 1)
      (by fun_prop)).continuousWithinAt.mul
    ((hH_rect.continuousOn _ (hmaps t ht)).comp (f := γ) hγ.continuousWithinAt hmaps)).mul
    ((continuousAt_const_cpow (ofReal_ne_zero.mpr hx0.ne')).comp (f := fun u ↦ γ u + 1)
      (by fun_prop)).continuousWithinAt

private lemma norm_cesaro_integrand_lo_le_of_bound {a : ℕ → ℂ} {G : ℂ → ℂ} {w s : ℂ}
    {B c₀ δ M C_ζ r x : ℝ} (hB : 0 ≤ B) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hC_ζ : 0 < C_ζ)
    (hw : ‖w‖ ≤ B) (hP : HasPropertyP a G w c₀ δ M) (hx : 3 ≤ x) (hr0 : 0 < r) (hr4 : r ≤ 1 / 4)
    (hs_re : s.re = 1 - r) (hs_reg : s ∈ selbergDelangeRegion c₀)
    (him_lo : (Real.log x)⁻¹ ≤ |s.im|) (him_hi : |s.im| ≤ 2) (hZ : ‖zetaOnePow w s‖ ≤ C_ζ) :
    ‖(s - 1) ^ (-w) * selbergDelangeCesaroHolFactor G w s * (x : ℂ) ^ (s + 1)‖ ≤
      6 * 3 ^ B * Real.exp (π * B) * C_ζ * M * x ^ 2 * (Real.log x) ^ B *
        Real.exp (-r * Real.log x) := by
  have hM := hP.hM; set L := Real.log x
  have hL1 : 1 < L := one_lt_log_of_three_le hx; have hL_pos : 0 < L := zero_lt_one.trans hL1
  have hρ_pos : 0 < L⁻¹ := inv_pos.mpr hL_pos
  have hw_lo : -B ≤ w.re := by linarith [neg_abs_le w.re, abs_re_le_norm w]
  have hw_hi : w.re ≤ B := (re_le_norm w).trans hw
  have hs1_lo : L⁻¹ ≤ ‖s - 1‖ := him_lo.trans (by simpa using abs_im_le_norm (s - 1))
  have hs1_hi : ‖s - 1‖ ≤ 3 := (norm_le_abs_re_add_abs_im (s - 1)).trans <| by
    have hre1 : |(s - 1).re| = r := by simp [hs_re, abs_of_pos hr0]
    simp only [sub_im, one_im, sub_zero]; linarith
  have hs1_ne : s - 1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hρ_pos hs1_lo)
  have hpow : ‖s - 1‖ ^ (-w.re) ≤ 3 ^ B * L ^ B := by
    rw [← Real.mul_rpow (by norm_num) hL_pos.le]
    rcases le_or_gt ‖s - 1‖ 1 with hle1 | hgt1
    · calc ‖s - 1‖ ^ (-w.re) ≤ ‖s - 1‖ ^ (-B) :=
            Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hs1_ne) hle1 (by linarith)
        _ = (‖s - 1‖⁻¹) ^ B := by rw [Real.rpow_neg (norm_nonneg _), Real.inv_rpow (norm_nonneg _)]
        _ ≤ (3 * L) ^ B := Real.rpow_le_rpow (by positivity)
            (((inv_anti₀ hρ_pos hs1_lo).trans_eq (inv_inv L)).trans (by linarith)) hB
    · exact (Real.rpow_le_rpow_of_exponent_le hgt1.le (by linarith)).trans
        (Real.rpow_le_rpow (norm_nonneg _) (by nlinarith) hB)
  have hcpow := (norm_cpow_neg_le_pi_of_bound hB hs1_ne hw).trans
    (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le)
  have hG : ‖G s‖ ≤ 3 * M := (hP.hbound s hs_reg).trans ((mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow (by positivity) (by linarith : 1 + |s.im| ≤ 3) (by linarith)).trans <|
      (Real.rpow_le_rpow_of_exponent_le (x := (3 : ℝ)) (by norm_num)
        (by linarith : 1 - δ ≤ 1)).trans_eq (Real.rpow_one 3)) hM).trans_eq (mul_comm M 3))
  have hden : (1 / 2 : ℝ) ≤ ‖s * (s + 1)‖ := by
    have h1 : (1 / 2 : ℝ) ≤ ‖s‖ := (by linarith : (1 / 2 : ℝ) ≤ s.re).trans (re_le_norm s)
    have h2 : (1 : ℝ) ≤ ‖s + 1‖ :=
      (show (1 : ℝ) ≤ (s + 1).re by simp [hs_re]; linarith).trans (re_le_norm _)
    rw [norm_mul]; nlinarith
  have hH : ‖selbergDelangeCesaroHolFactor G w s‖ ≤ 6 * C_ζ * M := by
    rw [selbergDelangeCesaroHolFactor_def, norm_div, norm_mul]
    exact (div_le_div₀ (by positivity) (mul_le_mul hG hZ (norm_nonneg _) (by positivity))
      (by norm_num) hden).trans_eq (by ring)
  rw [norm_mul, norm_mul, norm_ofReal_cpow_add_one (by linarith) s,
    show (s.re - 1) * L = -r * L by rw [hs_re]; ring]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hcpow hH (norm_nonneg _) (by positivity))
    (by positivity)).trans_eq (by ring)

private lemma cesaro_outer_edges_bound_of_bound {B c₀ δ c_ζ C_ζ κ : ℝ} {J : ℕ}
    (hB : 0 ≤ B) (hc₀ : 0 < c₀) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hc_ζ : 0 < c_ζ)
    (hc_ζ_le : c_ζ ≤ zetaZeroFreeConst / 2) (hC_ζ : 0 < C_ζ) (hκ : 0 < κ)
    (hζ_hi : ∀ (w : ℂ), ‖w‖ ≤ B → ∀ (s : ℂ),
      1 - c_ζ / (Real.log (|s.im| + 3) + 2) ≤ s.re → s.re ≤ 2 → 2 ≤ |s.im| →
      ‖zetaPow w s‖ ≤ C_ζ * (|s.im| + 4) ^ (δ / 4))
    (hζ_lo : ∀ (w : ℂ), ‖w‖ ≤ B → ∀ (s : ℂ),
      1 - c_ζ / (Real.log (|s.im| + 3) + 2) ≤ s.re → s.re ≤ 2 → |s.im| ≤ 2 →
      ‖zetaOnePow w s‖ ≤ C_ζ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) (G : ℂ → ℂ) (w : ℂ) (M r x : ℝ),
      ‖w‖ ≤ B → HasPropertyP a G w c₀ δ M → 3 ≤ x → 0 < r → r ≤ 1 / 4 →
      r ≤ min c₀ c_ζ / (Real.log (Real.exp (Real.sqrt (Real.log x)) + 3) + 2) →
      (Real.log x)⁻¹ ≤ 1 / 2 → 2 ≤ Real.exp (Real.sqrt (Real.log x)) →
      κ * Real.sqrt (Real.log x) ≤ r * Real.log x →
      let c := 1 + (Real.log x)⁻¹; let T := Real.exp (Real.sqrt (Real.log x))
      let ρ := (Real.log x)⁻¹
      DifferentiableOn ℂ (selbergDelangeCesaroHolFactor G w) (Icc (1 - r) c ×ℂ Icc (-T) T) →
      let f := fun s : ℂ ↦ (s - 1) ^ (-w) * selbergDelangeCesaroHolFactor G w s * (x : ℂ) ^ (s + 1)
      ‖(2 * π * I)⁻¹ * ((∫ σ in (1 - r)..c, f ((σ : ℂ) + T * I)) -
          (∫ σ in (1 - r)..c, f ((σ : ℂ) - T * I))) +
        ((2 * π : ℝ) : ℂ)⁻¹ * ((∫ t in (-T)..(-ρ), f (((1 - r : ℝ) : ℂ) + t * I)) +
          (∫ t in ρ..T, f (((1 - r : ℝ) : ℂ) + t * I)))‖ ≤
        C * M * x ^ 2 * (Real.log x) ^ (w.re - 1 - (J : ℝ)) := by
  obtain ⟨Ce_hor, hCe_hor, hCe_hor_bd⟩ :=
    exp_neg_mul_sqrt_le_w_rpow_of_bound (B := B) (α := 1) (k := 0) one_pos J
  obtain ⟨Ce_lft, hCe_lft, hCe_lft_bd⟩ :=
    exp_neg_mul_sqrt_le_w_rpow_of_bound (B := B) (α := κ) (k := B) hκ J
  let C_hor := (16 * C_ζ * Real.exp 1 / π) * Ce_hor
  let K_lft := 16 * C_ζ * (4 / (3 * δ)) + 12 * 3 ^ B * Real.exp (π * B) * C_ζ
  let C_lft := (K_lft / π) * Ce_lft
  refine ⟨C_hor + C_lft, by positivity, ?_⟩
  intro a G w M r x hw hP hx hr_pos hr4 hr_min hρ_half hT2 hrL c T ρ hH_rect f
  have hM := hP.hM; set L := Real.log x; set S := Real.sqrt L
  have hL1 : 1 < L := one_lt_log_of_three_le hx; have hL_pos : 0 < L := zero_lt_one.trans hL1
  have hρ_pos : 0 < ρ := inv_pos.mpr hL_pos
  have hx0 : 0 < x := by linarith
  have hT_pos : 0 < T := Real.exp_pos S; have hrc : 1 - r ≤ c := by dsimp only [c]; linarith
  have hedge : ∀ y : ℝ, |y| = T →
      ‖∫ σ in (1 - r)..c, f ((σ : ℂ) + y * I)‖ ≤
        16 * C_ζ * Real.exp 1 * M * x ^ 2 * Real.exp (-S) := fun y hy ↦
    (intervalIntegral.norm_integral_le_of_norm_le_const (f := fun σ : ℝ ↦ f ((σ : ℂ) + y * I))
      (C := 16 * C_ζ * Real.exp 1 * M * x ^ 2 * Real.exp (-S)) fun σ hσ ↦ by
        rw [uIoc_of_le hrc] at hσ; set s : ℂ := (σ : ℂ) + y * I
        have hs_re : s.re = σ := by simp [s]
        have him : |s.im| = T := by simpa [s] using hy
        obtain ⟨hs_reg, hs_zbd, _⟩ := rect_mem_regions hc₀ hc_ζ hc_ζ_le hT_pos.le hr_min
          (s := s) (by rw [hs_re]; linarith [hσ.1]) (by rw [him])
        have h1 := norm_cesaro_integrand_hi_le hδ₀ hδ₁ hC_ζ hP hx0 hs_reg (by rw [him]; exact hT2)
          (hζ_hi w hw s hs_zbd (by rw [hs_re]; dsimp only [c] at hσ; linarith [hσ.2])
            (by rw [him]; exact hT2))
        have hexp1 : Real.exp ((s.re - 1) * L) ≤ Real.exp 1 := Real.exp_le_exp.mpr <| by
          have hσ1 : s.re - 1 ≤ L⁻¹ := by rw [hs_re]; dsimp only [c] at hσ; linarith [hσ.2]
          exact (mul_le_mul_of_nonneg_right hσ1 hL_pos.le).trans_eq (inv_mul_cancel₀ hL_pos.ne')
        have hTpow : (1 + |s.im|) ^ (-(1 + 3 * δ / 4)) ≤ Real.exp (-S) := by
          rw [him]; exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith :
            -(1 + 3 * δ / 4) ≤ -1)).trans ((Real.rpow_neg_one _).symm ▸ (inv_anti₀ hT_pos
            (by linarith)).trans_eq (Real.exp_neg S).symm)
        exact h1.trans ((by gcongr : _ ≤ 16 * C_ζ * M * x ^ 2 * Real.exp 1 * Real.exp (-S)).trans_eq
          (by ring))).trans (mul_le_of_le_one_right (by positivity)
      (by rw [abs_of_nonneg (by linarith)]; dsimp only [c]; linarith))
  have hhor : ‖(2 * π * I)⁻¹ * ((∫ σ in (1 - r)..c, f ((σ : ℂ) + T * I)) -
      (∫ σ in (1 - r)..c, f ((σ : ℂ) - T * I)))‖ ≤
        C_hor * M * x ^ 2 * L ^ (w.re - 1 - (J : ℝ)) := by
    have htop := hedge T (abs_of_pos hT_pos)
    have hbot : ‖∫ σ in (1 - r)..c, f ((σ : ℂ) - T * I)‖ ≤
        16 * C_ζ * Real.exp 1 * M * x ^ 2 * Real.exp (-S) := by
      simpa [sub_eq_add_neg] using hedge (-T) (by rw [abs_neg, abs_of_pos hT_pos])
    have hexp_L : Real.exp (-S) ≤ Ce_hor * L ^ (w.re - 1 - (J : ℝ)) := by
      simpa [Real.rpow_zero, neg_one_mul] using hCe_hor_bd L hL1.le w hw
    have hdiff_tb : ‖(∫ σ in (1 - r)..c, f ((σ : ℂ) + T * I)) -
        (∫ σ in (1 - r)..c, f ((σ : ℂ) - T * I))‖ ≤
        2 * (16 * C_ζ * Real.exp 1 * M * x ^ 2 * Real.exp (-S)) :=
      (norm_sub_le _ _).trans (by linarith)
    rw [norm_mul, norm_inv, show ‖(2 * (π : ℂ) * I)‖ = 2 * π by simp [abs_of_pos Real.pi_pos]]
    calc (2 * π)⁻¹ * ‖(∫ σ in (1 - r)..c, f ((σ : ℂ) + T * I)) -
          (∫ σ in (1 - r)..c, f ((σ : ℂ) - T * I))‖
        ≤ (2 * π)⁻¹ * (2 * (16 * C_ζ * Real.exp 1 * M * x ^ 2 * Real.exp (-S))) :=
          mul_le_mul_of_nonneg_left hdiff_tb (by positivity)
      _ = (16 * C_ζ * Real.exp 1 / π) * M * x ^ 2 * Real.exp (-S) := by
          field_simp [Real.pi_ne_zero]
      _ ≤ (16 * C_ζ * Real.exp 1 / π) * M * x ^ 2 * (Ce_hor * L ^ (w.re - 1 - (J : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_L (by positivity)
      _ = C_hor * M * x ^ 2 * L ^ (w.re - 1 - (J : ℝ)) := by dsimp only [C_hor]; ring
  have hexp_r : Real.exp (-r * L) ≤ Real.exp (-κ * S) := Real.exp_le_exp.mpr (by linarith)
  have hLB : 1 ≤ L ^ B := Real.one_le_rpow hL1.le hB
  have hbranch : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ‖∫ t in ρ..T, f (((1 - r : ℝ) : ℂ) + (sgn * t : ℝ) * I)‖ ≤
        K_lft * M * x ^ 2 * (L ^ B * Real.exp (-κ * S)) := fun sgn hsgn ↦ by
    have habs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (left_edge_intervalIntegrable hx0 hρ_pos hrc habs le_rfl (by linarith) hT2 hH_rect)
      (left_edge_intervalIntegrable hx0 hρ_pos hrc habs (by linarith) hT2 le_rfl hH_rect)).symm
    have hsm1 : ‖∫ t in ρ..2, f (((1 - r : ℝ) : ℂ) + (sgn * t : ℝ) * I)‖ ≤
        6 * 3 ^ B * Real.exp (π * B) * C_ζ * M * x ^ 2 * L ^ B * Real.exp (-κ * S) * |2 - ρ| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t : ℝ ↦
        f (((1 - r : ℝ) : ℂ) + (sgn * t : ℝ) * I))
        (C := 6 * 3 ^ B * Real.exp (π * B) * C_ζ * M * x ^ 2 * L ^ B * Real.exp (-κ * S))
        fun t ht ↦ by
          rw [uIoc_of_le (by linarith : ρ ≤ 2)] at ht
          set s : ℂ := ((1 - r : ℝ) : ℂ) + (sgn * t : ℝ) * I
          have him : |s.im| = t := by
            simp [s, abs_mul, habs, abs_of_pos (show 0 < t by linarith [ht.1])]
          have hs_re : s.re = 1 - r := by simp [s]
          obtain ⟨hs_reg, hs_zbd, _⟩ := rect_mem_regions hc₀ hc_ζ hc_ζ_le hT_pos.le hr_min
            (s := s) (by rw [hs_re]) (by rw [him]; exact ht.2.trans hT2)
          exact (norm_cesaro_integrand_lo_le_of_bound hB hδ₀ hδ₁ hC_ζ hw hP hx hr_pos hr4 hs_re
            hs_reg (by rw [him]; exact ht.1.le) (by rw [him]; exact ht.2)
            (hζ_lo w hw s hs_zbd (by rw [hs_re]; linarith) (by rw [him]; exact ht.2))).trans
            (mul_le_mul_of_nonneg_left hexp_r (by positivity))
    have hsm : ‖∫ t in ρ..2, f (((1 - r : ℝ) : ℂ) + (sgn * t : ℝ) * I)‖ ≤
        12 * 3 ^ B * Real.exp (π * B) * C_ζ * M * x ^ 2 * (L ^ B * Real.exp (-κ * S)) := by
      have h2ρ : |2 - ρ| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
      calc ‖∫ t in ρ..2, f (((1 - r : ℝ) : ℂ) + (sgn * t : ℝ) * I)‖
          ≤ 6 * 3 ^ B * Real.exp (π * B) * C_ζ * M * x ^ 2 * L ^ B * Real.exp (-κ * S) * |2 - ρ| :=
            hsm1
        _ ≤ 6 * 3 ^ B * Real.exp (π * B) * C_ζ * M * x ^ 2 * L ^ B * Real.exp (-κ * S) * 2 :=
            mul_le_mul_of_nonneg_left h2ρ (by positivity)
        _ = 12 * 3 ^ B * Real.exp (π * B) * C_ζ * M * x ^ 2 * (L ^ B * Real.exp (-κ * S)) := by
            ring
    have hlg : ‖∫ t in (2 : ℝ)..T, f (((1 - r : ℝ) : ℂ) + (sgn * t : ℝ) * I)‖ ≤
        16 * C_ζ * (4 / (3 * δ)) * M * x ^ 2 * (L ^ B * Real.exp (-κ * S)) := by
      have hint_g : IntervalIntegrable (fun t : ℝ ↦ (16 * C_ζ * M * x ^ 2 * Real.exp (-κ * S)) *
          (1 + t) ^ (-(1 + 3 * δ / 4))) volume 2 T :=
        (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl (by
          rw [uIcc_of_le hT2] at ht; linarith [ht.1])).intervalIntegrable.const_mul _
      calc _ ≤ ∫ t in (2 : ℝ)..T, ‖f (((1 - r : ℝ) : ℂ) + (sgn * t : ℝ) * I)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hT2
        _ ≤ ∫ t in (2 : ℝ)..T, (16 * C_ζ * M * x ^ 2 * Real.exp (-κ * S)) *
              (1 + t) ^ (-(1 + 3 * δ / 4)) :=
            intervalIntegral.integral_mono_on hT2 (left_edge_intervalIntegrable hx0 hρ_pos hrc habs
              (by linarith) hT2 le_rfl hH_rect).norm hint_g fun t ht ↦ by
                set s : ℂ := ((1 - r : ℝ) : ℂ) + (sgn * t : ℝ) * I
                have him : |s.im| = t := by
                  simp [s, abs_mul, habs, abs_of_pos (show 0 < t by linarith [ht.1])]
                have hs_re : s.re = 1 - r := by simp [s]
                obtain ⟨hs_reg, hs_zbd, _⟩ := rect_mem_regions hc₀ hc_ζ hc_ζ_le hT_pos.le hr_min
                  (s := s) (by rw [hs_re]) (by rw [him]; exact ht.2)
                have h1 := norm_cesaro_integrand_hi_le hδ₀ hδ₁ hC_ζ hP hx0 hs_reg
                  (by rw [him]; exact ht.1)
                  (hζ_hi w hw s hs_zbd (by rw [hs_re]; linarith) (by rw [him]; exact ht.1))
                rw [him, show (s.re - 1) * L = -r * L by rw [hs_re]; ring] at h1
                exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_r
                  (by positivity)) (Real.rpow_nonneg (by linarith [ht.1]) _))
        _ = (16 * C_ζ * M * x ^ 2 * Real.exp (-κ * S)) *
              ∫ t in (2 : ℝ)..T, (1 + t) ^ (-(1 + 3 * δ / 4)) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (16 * C_ζ * M * x ^ 2 * Real.exp (-κ * S)) * (1 / (3 * δ / 4)) :=
            mul_le_mul_of_nonneg_left (integral_one_add_rpow_le (by positivity) hT2) (by positivity)
        _ ≤ 16 * C_ζ * (4 / (3 * δ)) * M * x ^ 2 * (L ^ B * Real.exp (-κ * S)) :=
            (le_of_eq (by field_simp [hδ₀.ne'])).trans
              (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.exp_pos _).le hLB)
                (by positivity))
    rw [hsplit]; exact (norm_add_le _ _).trans (by dsimp only [K_lft]; linarith)
  have hlft : ‖((2 * π : ℝ) : ℂ)⁻¹ * ((∫ t in (-T)..(-ρ), f (((1 - r : ℝ) : ℂ) + t * I)) +
      (∫ t in ρ..T, f (((1 - r : ℝ) : ℂ) + t * I)))‖ ≤
      C_lft * M * x ^ 2 * L ^ (w.re - 1 - (J : ℝ)) := by
    have hpos : ‖∫ t in ρ..T, f (((1 - r : ℝ) : ℂ) + t * I)‖ ≤
        K_lft * M * x ^ 2 * (L ^ B * Real.exp (-κ * S)) := by
      simpa only [one_mul] using hbranch 1 (Or.inl rfl)
    have hneg : ‖∫ t in (-T)..(-ρ), f (((1 - r : ℝ) : ℂ) + t * I)‖ ≤
        K_lft * M * x ^ 2 * (L ^ B * Real.exp (-κ * S)) := by
      rw [← intervalIntegral.integral_comp_neg (a := ρ) (b := T)
        (f := fun t : ℝ ↦ f (((1 - r : ℝ) : ℂ) + t * I))]
      simpa only [neg_one_mul] using hbranch (-1) (Or.inr rfl)
    have hsum_br : ‖(∫ t in (-T)..(-ρ), f (((1 - r : ℝ) : ℂ) + t * I)) +
        (∫ t in ρ..T, f (((1 - r : ℝ) : ℂ) + t * I))‖ ≤
        2 * (K_lft * M * x ^ 2 * (L ^ B * Real.exp (-κ * S))) :=
      (norm_add_le _ _).trans (by linarith)
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc (2 * π)⁻¹ * ‖(∫ t in (-T)..(-ρ), f (((1 - r : ℝ) : ℂ) + t * I)) +
          (∫ t in ρ..T, f (((1 - r : ℝ) : ℂ) + t * I))‖
        ≤ (2 * π)⁻¹ * (2 * (K_lft * M * x ^ 2 * (L ^ B * Real.exp (-κ * S)))) :=
          mul_le_mul_of_nonneg_left hsum_br (by positivity)
      _ = (K_lft / π) * M * x ^ 2 * (L ^ B * Real.exp (-κ * S)) := by
          field_simp [Real.pi_ne_zero]
      _ ≤ (K_lft / π) * M * x ^ 2 * (Ce_lft * L ^ (w.re - 1 - (J : ℝ))) :=
          mul_le_mul_of_nonneg_left (hCe_lft_bd L hL1.le w hw) (by positivity)
      _ = C_lft * M * x ^ 2 * L ^ (w.re - 1 - (J : ℝ)) := by dsimp only [C_lft]; ring
  exact (norm_add_le _ _).trans ((add_le_add hhor hlft).trans_eq (by ring))

private lemma cesaro_small_x_bound_of_majorant {B c₀ δ L₀ : ℝ} {K_L J : ℕ}
    (hB : 0 ≤ B) (hc₀ : 0 < c₀) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hL₀ : 0 < L₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) (G : ℂ → ℂ) (w : ℂ) (M M_L x : ℝ),
      ‖w‖ ≤ B → HasPropertyP a G w c₀ δ M → 0 ≤ M_L →
      (∀ c : ℝ, 1 < c → LSeriesSummable a (c : ℂ) ∧
        ∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖ ≤ M_L * (1 / (c - 1) + 2) ^ K_L) →
      3 ≤ x → Real.log x < L₀ →
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((x - (n : ℝ) : ℝ) : ℂ)) -
        (x : ℂ) ^ 2 * ∑ k ∈ Finset.range J,
          selbergDelangeCesaroMu G w k * ((Real.log x : ℂ) ^ (w - 1 - (k : ℂ)))‖ ≤
        C * (M + M_L) * x ^ 2 * (Real.log x) ^ (w.re - 1 - (J : ℝ)) := by
  choose Ck hCk_pos hCk_bd using
    fun k : ℕ ↦ exists_norm_selbergDelangeCesaroMu_le_of_bound hB hc₀ hδ₀ hδ₁ k
  let C_μ := ((∑ k ∈ Finset.range J, Ck k) + 1) * L₀ ^ B
  have hC_μ : 0 < C_μ := mul_pos (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ ↦
    (hCk_pos k).le) one_pos) (Real.rpow_pos_of_pos hL₀ B)
  let C_sm := max C_μ (Real.exp L₀ * 3 ^ K_L)
  refine ⟨C_sm * L₀ ^ (B + (J : ℝ) + 1), by positivity,
    fun a G w M M_L x hw hP hM_L hL_bd hx hL_lt ↦ ?_⟩
  have hM := hP.hM; set L := Real.log x
  have hx0 : 0 < x := by linarith
  have hL1 : 1 < L := one_lt_log_of_three_le hx; have hL_pos : 0 < L := zero_lt_one.trans hL1
  have hw_lo : -B ≤ w.re := by linarith [neg_abs_le w.re, abs_re_le_norm w]
  have hw_hi : w.re ≤ B := (re_le_norm w).trans hw
  have hsum_bd : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((x - (n : ℝ) : ℝ) : ℂ)‖ ≤
      (Real.exp L₀ * 3 ^ K_L) * M_L * x ^ 2 := by
    obtain ⟨hsum2, htsum2⟩ := hL_bd 2 (by norm_num : (1 : ℝ) < 2)
    have htsum3 : ∑' n : ℕ, ‖LSeries.term a (2 : ℂ) n‖ ≤ M_L * 3 ^ K_L :=
      htsum2.trans_eq (by norm_num)
    have hx_exp : x ≤ Real.exp L₀ := (Real.exp_log hx0).symm ▸ Real.exp_le_exp.mpr hL_lt.le
    calc _ ≤ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖LSeries.term a (2 : ℂ) n‖) * x ^ 3 :=
          ((norm_sum_le _ _).trans <| Finset.sum_le_sum fun n hn ↦ by
            rw [Finset.mem_Icc] at hn; have hn0 : n ≠ 0 := by omega
            have hnx := (Nat.le_floor_iff hx0.le).mp hn.2
            have ha_n : ‖a n‖ = ‖LSeries.term a (2 : ℂ) n‖ * (n : ℝ) ^ 2 := by
              rw [LSeries.term_of_ne_zero hn0, norm_div, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
                cpow_natCast, norm_pow, Complex.norm_natCast,
                div_mul_cancel₀ _ (sq_pos_of_pos (Nat.cast_pos.mpr hn.1)).ne']
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), ha_n, mul_assoc]
            exact mul_le_mul_of_nonneg_left (by
              have hsq : (n : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
              nlinarith [sq_nonneg x]) (norm_nonneg _)).trans_eq
            (Finset.sum_mul _ _ _).symm
      _ ≤ (M_L * 3 ^ K_L) * (Real.exp L₀ * x ^ 2) := mul_le_mul ((hsum2.norm.sum_le_tsum
            (Finset.Icc 1 ⌊x⌋₊) fun _ _ ↦ norm_nonneg _).trans htsum3)
            (by nlinarith [sq_nonneg x]) (by positivity) (by positivity)
      _ = (Real.exp L₀ * 3 ^ K_L) * M_L * x ^ 2 := by ring
  have hmain_bd : ‖(x : ℂ) ^ 2 * ∑ k ∈ Finset.range J, selbergDelangeCesaroMu G w k *
        ((L : ℂ) ^ (w - 1 - (k : ℂ)))‖ ≤ C_μ * M * x ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    have hitem : ∀ k ∈ Finset.range J,
        ‖selbergDelangeCesaroMu G w k * ((L : ℂ) ^ (w - 1 - (k : ℂ)))‖ ≤ Ck k * M * L₀ ^ B := by
      intro k _
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hL_pos]
      exact (mul_le_mul (hCk_bd k a G w M hw hP) ((Real.rpow_le_rpow_of_exponent_le hL1.le
        (by simp; linarith)).trans (Real.rpow_le_rpow hL_pos.le hL_lt.le hB))
        (Real.rpow_nonneg hL_pos.le _) (mul_nonneg (hCk_pos k).le hM)).trans_eq (by ring)
    have hs : ‖∑ k ∈ Finset.range J, selbergDelangeCesaroMu G w k * ((L : ℂ) ^ (w - 1 - (k : ℂ)))‖ ≤
        C_μ * M := by
      calc ‖∑ k ∈ Finset.range J, selbergDelangeCesaroMu G w k * ((L : ℂ) ^ (w - 1 - (k : ℂ)))‖
          ≤ ∑ k ∈ Finset.range J, (Ck k * (M * L₀ ^ B)) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ (hitem k hk).trans_eq (by ring))
        _ = (∑ k ∈ Finset.range J, Ck k) * (M * L₀ ^ B) := (Finset.sum_mul _ _ _).symm
        _ ≤ C_μ * M := by
            dsimp only [C_μ]
            nlinarith [Real.rpow_pos_of_pos hL₀ B]
    exact (mul_le_mul_of_nonneg_left hs (sq_nonneg x)).trans_eq (by ring)
  have hL_inv : 1 ≤ L₀ ^ (B + (J : ℝ) + 1) * L ^ (w.re - 1 - (J : ℝ)) :=
    (le_of_eq (by rw [← Real.rpow_add hL₀, show (B + (J : ℝ) + 1) + -(B + (J : ℝ) + 1) = 0 by ring,
      Real.rpow_zero])).trans (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_nonpos hL_pos
      hL_lt.le (by linarith)).trans (Real.rpow_le_rpow_of_exponent_le hL1.le
      (by linarith : -(B + (J : ℝ) + 1) ≤ w.re - 1 - (J : ℝ)))) (by positivity))
  have hm1 := le_max_left C_μ (Real.exp L₀ * 3 ^ K_L)
  have hm2 := le_max_right C_μ (Real.exp L₀ * 3 ^ K_L)
  have hsum_coef : Real.exp L₀ * 3 ^ K_L * M_L + C_μ * M ≤ C_sm * (M + M_L) := by
    dsimp only [C_sm] at hm1 hm2 ⊢; nlinarith
  have hadd : ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((x - (n : ℝ) : ℝ) : ℂ)) -
      (x : ℂ) ^ 2 * ∑ k ∈ Finset.range J,
        selbergDelangeCesaroMu G w k * ((L : ℂ) ^ (w - 1 - (k : ℂ)))‖ ≤
      C_sm * (M + M_L) * x ^ 2 := by
    calc _ ≤ Real.exp L₀ * 3 ^ K_L * M_L * x ^ 2 + C_μ * M * x ^ 2 :=
          (norm_sub_le _ _).trans (add_le_add hsum_bd hmain_bd)
      _ = (Real.exp L₀ * 3 ^ K_L * M_L + C_μ * M) * x ^ 2 := by ring
      _ ≤ C_sm * (M + M_L) * x ^ 2 := mul_le_mul_of_nonneg_right hsum_coef (sq_nonneg x)
  calc _ ≤ C_sm * (M + M_L) * x ^ 2 * 1 := hadd.trans_eq (mul_one _).symm
    _ ≤ C_sm * (M + M_L) * x ^ 2 * (L₀ ^ (B + (J : ℝ) + 1) * L ^ (w.re - 1 - (J : ℝ))) :=
        mul_le_mul_of_nonneg_left hL_inv (by positivity)
    _ = C_sm * L₀ ^ (B + (J : ℝ) + 1) * (M + M_L) * x ^ 2 * L ^ (w.re - 1 - (J : ℝ)) := by ring

/-! ### Part 5: The Main Uniform-Radius Majorant Cesàro-1 Theorem -/

/-- **Uniform-radius Cesàro-1 Selberg–Delange asymptotic under an `L`-series majorant bound.** -/
theorem selberg_delange_cesaro_of_majorant {B c₀ δ : ℝ} (hB : 0 ≤ B) (hc₀ : 0 < c₀)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (K_L J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) (G : ℂ → ℂ) (w : ℂ) (M M_L : ℝ),
      ‖w‖ ≤ B → HasPropertyP a G w c₀ δ M → 0 ≤ M_L →
      (∀ c : ℝ, 1 < c → LSeriesSummable a (c : ℂ) ∧
        ∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖ ≤ M_L * (1 / (c - 1) + 2) ^ K_L) →
      ∀ x : ℝ, 3 ≤ x →
        ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((x - (n : ℝ) : ℝ) : ℂ)) -
          (x : ℂ) ^ 2 * ∑ k ∈ Finset.range J,
            selbergDelangeCesaroMu G w k * ((Real.log x : ℂ) ^ (w - 1 - (k : ℂ)))‖ ≤
          C * (M + M_L) * x ^ 2 * (Real.log x) ^ (w.re - 1 - (J : ℝ)) := by
  obtain ⟨r₁, B₁, hr₁, hr₁_le, hB₁, _, hhol⟩ :=
    exists_selbergDelangeHolFactor_closedBall_bound_of_bound hB hc₀ hδ₀ hδ₁
  obtain ⟨c_ζ, C_ζ, hc_ζ, hc_ζ_le, hC_ζ, hζ_hi, hζ_lo⟩ := exists_norm_zetaPow_le_of_bound hB hδ₀
  let κ : ℝ := min (min c₀ c_ζ / 3) (r₁ / 4); have hκ : 0 < κ :=
    lt_min (by positivity) (by positivity)
  obtain ⟨C_key, hC_key, hkey_bd⟩ :=
    cesaro_keyhole_bound_of_bound (c₀ := c₀) (δ := δ) (J := J) hB hr₁ hB₁ hκ
  obtain ⟨C_out, hC_out, hout_bd⟩ :=
    cesaro_outer_edges_bound_of_bound (J := J) hB hc₀ hδ₀ hδ₁ hc_ζ hc_ζ_le hC_ζ hκ hζ_hi hζ_lo
  obtain ⟨Ce_tail, hCe_tail, hCe_tail_bd⟩ :=
    exp_neg_mul_sqrt_le_w_rpow_of_bound (B := B) (α := 1) (k := (K_L : ℝ)) one_pos J
  let C_tail := (3 ^ K_L * Real.exp 1 / π) * Ce_tail; let L₀ := max 4 (8 / r₁)
  obtain ⟨C_small, hC_small, hsmall_bd⟩ := cesaro_small_x_bound_of_majorant (K_L := K_L) (J := J)
    hB hc₀ hδ₀ hδ₁ (lt_of_lt_of_le (by norm_num) (le_max_left 4 (8 / r₁)))
  let C_large := C_tail + C_key + C_out
  refine ⟨max C_large C_small, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun a G w M M_L hw hP hM_L hL_bd x hx ↦ ?_⟩
  have hM := hP.hM; set L := Real.log x
  have hL1 : 1 < L := one_lt_log_of_three_le hx; have hL_pos : 0 < L := zero_lt_one.trans hL1
  by_cases hL_ge : L₀ ≤ L
  · set S := Real.sqrt L; set ρ := L⁻¹; set c := 1 + ρ; set T := Real.exp S
    set r := min (min c₀ c_ζ / (Real.log (T + 3) + 2)) (r₁ / 4)
    have hx0 : 0 < x := by linarith
    have hS2 : 2 ≤ S := by
      have h4 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]; exact Real.sqrt_le_sqrt ((le_max_left 4 (8 / r₁)).trans hL_ge)
    have hT3 : 3 ≤ T := by linarith [Real.add_one_le_exp S]
    have hT_pos : 0 < T := by linarith
    have hρ_r₁ : ρ ≤ r₁ / 8 := by
      rw [show ρ = L⁻¹ from rfl, inv_le_comm₀ hL_pos (by positivity)]
      simpa [div_eq_mul_inv] using (le_max_right 4 (8 / r₁)).trans hL_ge
    have hr₁_half : r₁ ≤ 1 / 2 := hr₁_le.trans (min_le_right _ _)
    have hρ_half : ρ ≤ 1 / 2 := hρ_r₁.trans (by linarith)
    have hr_pos : 0 < r := lt_min (div_pos (lt_min hc₀ hc_ζ)
      (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ T + 3 by linarith)])) (by positivity)
    have hr_le_quarter : r ≤ 1 / 4 := (min_le_right _ _).trans (by linarith)
    have hlogT3 : Real.log (T + 3) + 2 ≤ 3 * S := by
      have h1 := Real.log_le_log (by linarith) (show T + 3 ≤ 2 * T by linarith)
      rw [Real.log_mul (by norm_num) hT_pos.ne', Real.log_exp] at h1
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hr_lo : κ / S ≤ r := le_min
      ((div_le_div_of_nonneg_right (min_le_left _ _) (by linarith)).trans <| by
        rw [div_div]; exact div_le_div_of_nonneg_left (lt_min hc₀ hc_ζ).le
          (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ T + 3 by linarith)]) hlogT3)
      ((div_le_self (by positivity) (by linarith)).trans'
        (div_le_div_of_nonneg_right (min_le_right _ _) (by linarith)))
    have hrL : κ * S ≤ r * L := by
      have hSL : κ / S * L = κ * S := by
        rw [show L = S ^ 2 from (Real.sq_sqrt hL_pos.le).symm]; field_simp [(by linarith : S ≠ 0)]
      linarith [mul_le_mul_of_nonneg_right hr_lo hL_pos.le]
    have hc1 : 1 < c := by simp only [c, ρ]; linarith [inv_pos.mpr hL_pos]
    obtain ⟨hsum, htsum⟩ := hL_bd c hc1; let H_I := selbergDelangeCesaroHolFactor G w
    have hH_eq : H_I = fun s ↦ G s * zetaOnePow w s / (s * (s + 1)) :=
      funext (selbergDelangeCesaroHolFactor_def G w)
    have hsub_reg : Icc (1 - r) c ×ℂ Icc (-T) T ⊆ selbergDelangeRegion c₀ := fun s hs ↦
      (rect_mem_regions hc₀ hc_ζ hc_ζ_le hT_pos.le (min_le_left _ _) hs.1.1 (abs_le.mpr hs.2)).1
    have hsub_zf : Icc (1 - r) c ×ℂ Icc (-T) T ⊆ zetaZeroFreeDomain zetaZeroFreeConst := fun s hs ↦
      (rect_mem_regions hc₀ hc_ζ hc_ζ_le hT_pos.le (min_le_left _ _) hs.1.1 (abs_le.mpr hs.2)).2.2
    have hH_rect : DifferentiableOn ℂ H_I (Icc (1 - r) c ×ℂ Icc (-T) T) := by
      rw [hH_eq]
      exact ((hP.hdiff.mono hsub_reg).mul
        ((analyticOnNhd_zetaOnePow w).differentiableOn.mono hsub_zf)).div
        (differentiableOn_id.mul (differentiableOn_id.add (differentiableOn_const 1))) fun s hs ↦
          mul_ne_zero (fun h0 ↦ by have h1 := hs.1.1; rw [h0, zero_re] at h1; linarith)
            (fun h0 ↦ by have h1 := congrArg re h0; simp at h1; linarith [hs.1.1])
    have hline_eq : ∫ t in (-T)..T, LSeries a ((c : ℂ) + t * I) * cesaroPerronIntegrand x c t =
        ∫ t in (-T)..T, ((c : ℂ) + t * I - 1) ^ (-w) * H_I ((c : ℂ) + t * I) *
          (x : ℂ) ^ ((c : ℂ) + t * I + 1) :=
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [hP.hmul ((c : ℂ) + t * I) (by simpa using hc1), zetaPow_def, cesaroPerronIntegrand_def,
          hH_eq]; ring
    have htail_bd : ‖((2 * π : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, LSeries a ((c : ℂ) + t * I) *
          cesaroPerronIntegrand x c t) - ((2 * π : ℝ) : ℂ)⁻¹ *
          (∫ t in (-T)..T, LSeries a ((c : ℂ) + t * I) * cesaroPerronIntegrand x c t)‖ ≤
        C_tail * M_L * x ^ 2 * L ^ (w.re - 1 - (J : ℝ)) := by
      have hxpow : x ^ (c + 1) = x ^ 2 * Real.exp 1 := by
        rw [show c + 1 = 2 + L⁻¹ by dsimp only [c, ρ]; ring, Real.rpow_add hx0, Real.rpow_two,
          Real.rpow_def_of_pos hx0, mul_inv_cancel₀ hL_pos.ne']
      have htsum3 : ∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖ ≤ M_L * (3 ^ K_L * L ^ K_L) :=
        htsum.trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) (by
          rw [show c - 1 = L⁻¹ by dsimp only [c, ρ]; ring, one_div, inv_inv]; linarith)
          K_L).trans_eq (mul_pow 3 L K_L)) hM_L)
      have hLexp : L ^ (K_L : ℝ) * Real.exp (-S) ≤ Ce_tail * L ^ (w.re - 1 - (J : ℝ)) := by
        simpa [neg_one_mul] using hCe_tail_bd L hL1.le w hw
      calc _ ≤ (x ^ (c + 1) / (π * T)) * ∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖ :=
            norm_cesaroPerron_tail_le (by linarith) hx0 hT_pos hsum
        _ ≤ (x ^ 2 * Real.exp 1 / (π * T)) * (M_L * (3 ^ K_L * L ^ K_L)) := by rw [hxpow]; gcongr
        _ = (3 ^ K_L * Real.exp 1 / π) * M_L * x ^ 2 * (L ^ (K_L : ℝ) * Real.exp (-S)) := by
            rw [Real.exp_neg, Real.rpow_natCast]; field_simp [Real.pi_ne_zero, hT_pos.ne']
            dsimp only [T]; ring
        _ ≤ C_tail * M_L * x ^ 2 * L ^ (w.re - 1 - (J : ℝ)) :=
            (mul_le_mul_of_nonneg_left hLexp (by positivity)).trans_eq
              (by dsimp only [C_tail]; ring)
    obtain ⟨_, hH_ball, _, hH_bd⟩ := hhol a G w M hw hP
    have hkey := hkey_bd a G w M r x hw hP hH_ball hH_bd hx hr_pos.le (min_le_right _ _) hρ_r₁ hrL
    have hout := hout_bd a G w M r x hw hP hx hr_pos hr_le_quarter (min_le_left _ _)
      hρ_half (by linarith) hrL hH_rect
    let f := fun s : ℂ ↦ (s - 1) ^ (-w) * H_I s * (x : ℂ) ^ (s + 1)
    rw [show (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((x - (n : ℝ) : ℝ) : ℂ)) -
        (x : ℂ) ^ 2 * ∑ k ∈ Finset.range J,
          selbergDelangeCesaroMu G w k * ((L : ℂ) ^ (w - 1 - (k : ℂ))) =
        (((2 * π : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, LSeries a ((c : ℂ) + t * I) *
            cesaroPerronIntegrand x c t) - ((2 * π : ℝ) : ℂ)⁻¹ *
            (∫ t in (-T)..T, LSeries a ((c : ℂ) + t * I) * cesaroPerronIntegrand x c t)) +
        ((slitKeyholeIntegral r ρ w x H_I - (x : ℂ) ^ 2 * ∑ k ∈ Finset.range J,
            selbergDelangeCesaroMu G w k * ((L : ℂ) ^ (w - 1 - (k : ℂ)))) +
        ((2 * π * I)⁻¹ * ((∫ σ in (1 - r)..c, f ((σ : ℂ) + T * I)) -
            (∫ σ in (1 - r)..c, f ((σ : ℂ) - T * I))) +
          ((2 * π : ℝ) : ℂ)⁻¹ * ((∫ t in (-T)..(-ρ), f (((1 - r : ℝ) : ℂ) + t * I)) +
            (∫ t in ρ..T, f (((1 - r : ℝ) : ℂ) + t * I))))) from by
      rw [cesaroPerron_LSeries (by linarith) hx0 hsum, hline_eq,
        slitKeyhole_vertical_integral_eq hr_pos (inv_pos.mpr hL_pos) le_rfl (by linarith) hx0
          hH_rect]; ring]
    have hC_tail : 0 ≤ C_tail := by positivity
    have h1 := mul_le_mul_of_nonneg_right (show C_tail * M_L + (C_key * M + C_out * M) ≤
      C_large * (M + M_L) by dsimp only [C_large]; nlinarith)
      (by positivity : 0 ≤ x ^ 2 * L ^ (w.re - 1 - (J : ℝ)))
    exact ((norm_add_le _ _).trans <| add_le_add htail_bd <| (norm_add_le _ _).trans <|
      add_le_add hkey hout).trans ((by linarith :
      _ ≤ C_large * (M + M_L) * x ^ 2 * L ^ (w.re - 1 - (J : ℝ))).trans
      (by gcongr; exact le_max_left _ _))
  · exact (hsmall_bd a G w M M_L x hw hP hM_L hL_bd hx (lt_of_not_ge hL_ge)).trans
      (by gcongr; exact le_max_right _ _)

end PaperLib.AnalyticNumberTheory

end
