module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSquareApprox

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Fourth Moment of the Riemann Zeta Function on the Critical Line

This module proves Ingham's fourth-moment upper bound in `namespace RiemannZeta`:
- `exists_integral_norm_riemannZeta_pow_four_le`:
  there exists an absolute constant `C > 0` such that for all `T ≥ 2`,
  `∫ t in (-T)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4 ≤ C * T * (Real.log T) ^ 4`.

On each dyadic shell `T₁ ≤ |t| ≤ 2 T₁`, `exists_zeta_sq_decomposition` splits
`ζ(1/2 + it) ^ 2` at `M = ⌈2 T₁⌉₊` into two Dirichlet polynomials, an exponentially small
residue, and four rapidly decaying vertical integrals. Each term's `L²` norm is bounded via
Cauchy–Schwarz, Fubini's theorem, and the mean-square bounds from `DivisorMeanValue`, and
summing over dyadic shells yields the `O(T (log T) ^ 4)` fourth-moment bound on `[-T, T]`.
-/

@[expose] public section

open Complex Real MeasureTheory Filter Topology Set
open PaperLib.RiemannZeta

namespace RiemannZeta

private lemma norm_nat_cpow_eq {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    ‖(n : ℂ) ^ z‖ = (n : ℝ) ^ z.re := by
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn)]

/-! ### Section 1: Elementary norm and interval-integral helpers -/

private lemma norm_sum_seven_sq_le (z₁ z₂ z₃ z₄ z₅ z₆ z₇ : ℂ) :
    ‖z₁ + z₂ + z₃ + z₄ + z₅ + z₆ + z₇‖ ^ 2 ≤
      7 * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2 + ‖z₄‖ ^ 2 + ‖z₅‖ ^ 2 + ‖z₆‖ ^ 2 + ‖z₇‖ ^ 2) := by
  have h1 : ‖z₁ + z₂ + z₃ + z₄ + z₅ + z₆ + z₇‖ ≤
      ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ + ‖z₅‖ + ‖z₆‖ + ‖z₇‖ := by
    have := norm_add_le (z₁ + z₂ + z₃ + z₄ + z₅ + z₆) z₇
    have := norm_add_le (z₁ + z₂ + z₃ + z₄ + z₅) z₆
    have := norm_add_le (z₁ + z₂ + z₃ + z₄) z₅
    have := norm_add_le (z₁ + z₂ + z₃) z₄
    have := norm_add_le (z₁ + z₂) z₃
    have := norm_add_le z₁ z₂
    linarith
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  refine h2.trans ?_
  nlinarith [sq_nonneg (‖z₁‖ - ‖z₂‖), sq_nonneg (‖z₁‖ - ‖z₃‖), sq_nonneg (‖z₁‖ - ‖z₄‖),
    sq_nonneg (‖z₁‖ - ‖z₅‖), sq_nonneg (‖z₁‖ - ‖z₆‖), sq_nonneg (‖z₁‖ - ‖z₇‖),
    sq_nonneg (‖z₂‖ - ‖z₃‖), sq_nonneg (‖z₂‖ - ‖z₄‖), sq_nonneg (‖z₂‖ - ‖z₅‖),
    sq_nonneg (‖z₂‖ - ‖z₆‖), sq_nonneg (‖z₂‖ - ‖z₇‖), sq_nonneg (‖z₃‖ - ‖z₄‖),
    sq_nonneg (‖z₃‖ - ‖z₅‖), sq_nonneg (‖z₃‖ - ‖z₆‖), sq_nonneg (‖z₃‖ - ‖z₇‖),
    sq_nonneg (‖z₄‖ - ‖z₅‖), sq_nonneg (‖z₄‖ - ‖z₆‖), sq_nonneg (‖z₄‖ - ‖z₇‖),
    sq_nonneg (‖z₅‖ - ‖z₆‖), sq_nonneg (‖z₅‖ - ‖z₇‖), sq_nonneg (‖z₆‖ - ‖z₇‖)]

private lemma norm_one_div_two_pi_le : ‖(1 : ℂ) / (2 * (π : ℂ))‖ ≤ 1 := by
  rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  exact div_le_one_of_le₀ (by linarith [Real.two_le_pi]) (by positivity)

private lemma inv_norm_quarter_add_I_le (y : ℝ) :
    (‖((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I‖)⁻¹ ≤ 4 := by
  have h1 : (1 / 4 : ℝ) ≤ ‖((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I‖ := by
    have := Complex.abs_re_le_norm (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at this
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at this; exact this
  rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

private lemma inv_norm_neg_quarter_add_I_le (y : ℝ) :
    (‖(-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I‖)⁻¹ ≤ 4 := by
  have h1 : (1 / 4 : ℝ) ≤ ‖(-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I‖ := by
    have := Complex.abs_re_le_norm ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at this
    rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at this; exact this
  rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

private lemma setIntegral_Ioc_le_interval_symm {a b T₂ : ℝ} (hT₂ : 0 ≤ T₂)
    (hsub : Set.Ioc a b ⊆ Set.Icc (-T₂) T₂) {f : ℝ → ℝ}
    (hfc : Continuous f) (hfnn : ∀ t, 0 ≤ f t) :
    ∫ t in Set.Ioc a b, f t ≤ ∫ t in (-T₂)..T₂, f t := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  have h1 : ∫ t in Set.Ioc a b, f t ≤ ∫ t in Set.Icc (-T₂) T₂, f t :=
    setIntegral_mono_set (hfc.continuousOn.integrableOn_Icc)
      (Eventually.of_forall hfnn) (Eventually.of_forall fun t ht ↦ hsub ht)
  rwa [MeasureTheory.integral_Icc_eq_integral_Ioc] at h1

private lemma integral_norm_headDiv_shift_sq_le (M : ℕ) (σ ε v T : ℝ)
    (hε : |ε| = 1) (hT : 1 ≤ T) :
    ∫ t in (-T)..T, ‖headDiv M ((σ : ℂ) + ((ε * (t + v) : ℝ) : ℂ) * I)‖ ^ 2 ≤
      10 * (T + (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) ^ 2 / (n : ℝ) ^ (2 * σ) := by
  rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl
  · simp only [one_mul]
    have h := intervalIntegral.integral_comp_add_right
      (f := fun u : ℝ ↦ ‖headDiv M ((σ : ℂ) + (u : ℂ) * I)‖ ^ 2) v (a := -T) (b := T)
    rw [h]
    have hbd := PaperLib.RiemannZeta.integral_norm_headDiv_sq_le M σ (a := -T + v) (b := T + v)
      (by linarith)
    simpa only [show (T + v - (-T + v)) / 2 = T by ring] using hbd
  · have heq : (fun t : ℝ ↦ ‖headDiv M ((σ : ℂ) + ((-1 * (t + v) : ℝ) : ℂ) * I)‖ ^ 2) =
        fun t : ℝ ↦ ‖headDiv M ((σ : ℂ) + ((-v - t : ℝ) : ℂ) * I)‖ ^ 2 := by
      funext t; congr 2; push_cast; ring_nf
    rw [heq, intervalIntegral.integral_comp_sub_left
      (f := fun u : ℝ ↦ ‖headDiv M ((σ : ℂ) + (u : ℂ) * I)‖ ^ 2) (-v) (a := -T) (b := T)]
    have hbd := PaperLib.RiemannZeta.integral_norm_headDiv_sq_le M σ (a := -v - T) (b := -v - -T)
      (by linarith)
    simpa only [show (-v - -T - (-v - T)) / 2 = T by ring] using hbd

private lemma exists_integral_norm_tailDiv_shift_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (ε v T : ℝ), 1 ≤ M → |ε| = 1 → 1 ≤ T → T ≤ M →
      ∫ t in (-T)..T, ‖tailDiv M ((3 / 2 : ℂ) + ((ε * (t + v) : ℝ) : ℂ) * I)‖ ^ 2 ≤
        C * (1 + Real.log M) ^ 3 / (M : ℝ) := by
  set C₀ : ℝ := 2 * (2240 / (1 - (2 : ℝ) ^ (-((3 / 2 : ℝ) - 1))) ^ 5)
  have hθ_lt : (2 : ℝ) ^ (-((3 / 2 : ℝ) - 1)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hC₀ : 0 < C₀ := by
    dsimp only [C₀]
    exact mul_pos two_pos (div_pos (by norm_num) (pow_pos (sub_pos.mpr hθ_lt) 5))
  refine ⟨C₀, hC₀, fun M ε v T hM hε _hT hTM ↦ ?_⟩
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hint_le :
      ∫ t in (-T)..T, ‖tailDiv M ((3 / 2 : ℂ) + ((ε * (t + v) : ℝ) : ℂ) * I)‖ ^ 2 ≤
        (2240 / (1 - (2 : ℝ) ^ (-((3 / 2 : ℝ) - 1))) ^ 5) * (T + (M : ℝ)) *
          (1 + Real.log M) ^ 3 / (M : ℝ) ^ (2 * (3 / 2 : ℝ) - 1) := by
    rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl
    · simp only [one_mul]
      have h := intervalIntegral.integral_comp_add_right
        (f := fun u : ℝ ↦ ‖tailDiv M ((3 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 2) v (a := -T) (b := T)
      rw [h]
      have hbd := PaperLib.RiemannZeta.integral_norm_tailDiv_sq_le hM (σ := 3 / 2) (by norm_num)
        (a := -T + v) (b := T + v) (by linarith)
      simpa only [Complex.ofReal_div, Complex.ofReal_ofNat,
        show (T + v - (-T + v)) / 2 = T by ring] using hbd
    · have heq : (fun t : ℝ ↦ ‖tailDiv M ((3 / 2 : ℂ) + ((-1 * (t + v) : ℝ) : ℂ) * I)‖ ^ 2) =
          fun t : ℝ ↦ ‖tailDiv M ((3 / 2 : ℂ) + ((-v - t : ℝ) : ℂ) * I)‖ ^ 2 := by
        funext t; congr 2; push_cast; ring_nf
      rw [heq, intervalIntegral.integral_comp_sub_left
        (f := fun u : ℝ ↦ ‖tailDiv M ((3 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 2) (-v) (a := -T) (b := T)]
      have hbd := PaperLib.RiemannZeta.integral_norm_tailDiv_sq_le hM (σ := 3 / 2) (by norm_num)
        (a := -v - T) (b := -v - -T) (by linarith)
      simpa only [Complex.ofReal_div, Complex.ofReal_ofNat,
        show (-v - -T - (-v - T)) / 2 = T by ring] using hbd
  refine hint_le.trans ?_
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg (Nat.one_le_cast.mpr hM)
  have hpow : (M : ℝ) ^ (2 * (3 / 2 : ℝ) - 1) = (M : ℝ) * (M : ℝ) := by
    rw [show 2 * (3 / 2 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, sq]
  rw [hpow]
  have hK_nn : 0 ≤ 2240 / (1 - (2 : ℝ) ^ (-((3 / 2 : ℝ) - 1))) ^ 5 := by positivity
  calc (2240 / (1 - (2 : ℝ) ^ (-((3 / 2 : ℝ) - 1))) ^ 5) * (T + (M : ℝ)) *
        (1 + Real.log M) ^ 3 / ((M : ℝ) * (M : ℝ))
      ≤ (2240 / (1 - (2 : ℝ) ^ (-((3 / 2 : ℝ) - 1))) ^ 5) * (2 * (M : ℝ)) *
          (1 + Real.log M) ^ 3 / ((M : ℝ) * (M : ℝ)) := by
        gcongr; linarith
    _ = C₀ * (1 + Real.log M) ^ 3 / (M : ℝ) := by
        dsimp only [C₀]; field_simp [hMpos.ne']

/-! ### Section 2: Named vertical contour integrals and their `L²` bounds -/

private noncomputable def dyadicJ1 (M : ℕ) (t : ℝ) : ℂ :=
  ∫ y : ℝ,
    ((1 / (2 * (π : ℂ))) * ((M : ℂ) ^ ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
      Complex.exp (((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
      ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))) *
    headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I + (-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)

private noncomputable def dyadicJ2 (M : ℕ) (t : ℝ) : ℂ :=
  ∫ y : ℝ,
    ((1 / (2 * (π : ℂ))) * ((M : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) *
      Complex.exp (((1 : ℂ) + (y : ℂ) * I) ^ 2) / ((1 : ℂ) + (y : ℂ) * I))) *
    tailDiv M ((1 / 2 : ℂ) + (t : ℂ) * I + (1 : ℂ) + (y : ℂ) * I)

private noncomputable def dyadicJ3a (M : ℕ) (T₁ t : ℝ) : ℂ :=
  ∫ y : ℝ,
    (if |y| ≤ T₁ / 2 then
      (1 / (2 * (π : ℂ))) * ((chiFactor ((1 / 2 : ℂ) + (t : ℂ) * I +
        ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
        (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
        Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
        (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
    else 0) *
    headDiv M (1 - ((1 / 2 : ℂ) + (t : ℂ) * I) - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))

private noncomputable def dyadicJ3b (M : ℕ) (T₁ t : ℝ) : ℂ :=
  ∫ y : ℝ,
    (if T₁ / 2 < |y| then
      (1 / (2 * (π : ℂ))) * ((chiFactor ((1 / 2 : ℂ) + (t : ℂ) * I +
        ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
        (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
        Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
        (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
    else 0) *
    headDiv M (1 - ((1 / 2 : ℂ) + (t : ℂ) * I) - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))

private noncomputable def dyadicJ4 (M : ℕ) (t : ℝ) : ℂ :=
  ∫ y : ℝ,
    ((1 / (2 * (π : ℂ))) * ((chiFactor ((1 / 2 : ℂ) + (t : ℂ) * I +
      (-1 : ℂ) + (y : ℂ) * I)) ^ 2 *
      (M : ℂ) ^ ((-1 : ℂ) + (y : ℂ) * I) *
      Complex.exp (((-1 : ℂ) + (y : ℂ) * I) ^ 2) / ((-1 : ℂ) + (y : ℂ) * I))) *
    tailDiv M (1 - ((1 / 2 : ℂ) + (t : ℂ) * I) - ((-1 : ℂ) + (y : ℂ) * I))

private lemma dyadic_J1_L2_le {T₁ a b : ℝ} {M : ℕ} (hT₁ : 2 ≤ T₁)
    (hM1 : 1 ≤ M) (hM_le_T₁ : (M : ℝ) ≤ 4 * T₁)
    (hsub : Set.Ioc a b ⊆ Set.Icc (-(2 * T₁)) (2 * T₁))
    (hlog3 : (1 + Real.log M) ^ 3 ≤ 432 * (Real.log T₁) ^ 4) :
    IntegrableOn (fun t : ℝ ↦ ‖dyadicJ1 M t‖ ^ 2) (Set.Ioc a b) ∧
    ∫ t in Set.Ioc a b, ‖dyadicJ1 M t‖ ^ 2 ≤
      (Real.sqrt π * (16 * Real.exp (1 / 16) ^ 2) *
        (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2))) * (120 * 432)) *
        T₁ * (Real.log T₁) ^ 4 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogM_nn : 0 ≤ 1 + Real.log M := by
    linarith [Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hM1)]
  set K₁ : ℝ → ℝ → ℂ := fun _ y ↦
    (1 / (2 * (π : ℂ))) * ((M : ℂ) ^ ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
      Complex.exp (((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
      ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
  set G₁ : ℝ → ℝ → ℂ := fun t y ↦
    headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I + (-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)
  have hK1_cont : Continuous (Function.uncurry K₁) :=
    continuous_iff_continuousAt.mpr fun p ↦ by
      have hne : (-(1 / 4 : ℝ) : ℂ) + (p.2 : ℂ) * I ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this
      have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ (M : ℂ) ^ ((-(1 / 4 : ℝ) : ℂ) + (q.2 : ℂ) * I)) p :=
        (Continuous.const_cpow (by fun_prop) (Or.inl hM_ne)).continuousAt
      have h2 : ContinuousAt
          (fun q : ℝ × ℝ ↦ Complex.exp (((-(1 / 4 : ℝ) : ℂ) + (q.2 : ℂ) * I) ^ 2)) p := by
        fun_prop
      exact continuousAt_const.mul ((h1.mul h2).div (by fun_prop) hne)
  have hG1_cont : Continuous (Function.uncurry G₁) :=
    (differentiable_headDiv M).continuous.comp (by fun_prop)
  have hpair := integral_norm_integral_sq_le (a := a) (b := b)
    (A := 4 * Real.exp (1 / 16) * (M : ℝ) ^ (-(1 / 4 : ℝ)))
    (B := 120 * T₁ * Real.sqrt M * (1 + Real.log M) ^ 3) (m := 0)
    (C_G := (M : ℝ) * (1 + Real.log M)) (K := K₁) (G := G₁) (by positivity)
    hK1_cont.aestronglyMeasurable hG1_cont.aestronglyMeasurable
    (fun t _ ↦ (hK1_cont.comp ((continuous_const (y := t)).prodMk continuous_id)
      ).aestronglyMeasurable)
    (fun _ _ ↦ (hG1_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun _ _ y ↦ by
      dsimp only [K₁]; rw [Real.rpow_zero, mul_one, norm_mul]
      refine (mul_le_mul norm_one_div_two_pi_le ?_ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      rw [norm_div, norm_mul, div_eq_mul_inv]
      have hMw : ‖(M : ℂ) ^ ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖ = (M : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [norm_nat_cpow_eq hM1]; simp
      have hexp : ‖Complex.exp (((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2)‖ =
          Real.exp (1 / 16) * Real.exp (-(y ^ 2)) := by
        have hre : (((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2).re = 1 / 16 + -(y ^ 2) := by
          simp [sq, Complex.mul_re]; ring
        rw [Complex.norm_exp, hre, Real.exp_add]
      have hinv := inv_norm_neg_quarter_add_I_le y
      rw [hMw, hexp]
      calc (M : ℝ) ^ (-(1 / 4 : ℝ)) * (Real.exp (1 / 16) * Real.exp (-(y ^ 2))) *
            (‖(-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I‖)⁻¹
          ≤ (M : ℝ) ^ (-(1 / 4 : ℝ)) * (Real.exp (1 / 16) * Real.exp (-(y ^ 2))) * 4 := by gcongr
        _ = 4 * Real.exp (1 / 16) * (M : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (-(y ^ 2)) := by ring)
    (fun _ _ _ ↦ by dsimp only [G₁]; exact norm_headDiv_le_of_re_nonneg hM1 (by simp; norm_num))
    (fun y ↦ by
      have h1 := setIntegral_Ioc_le_interval_symm (f := fun t : ℝ ↦ ‖G₁ t y‖ ^ 2) (by linarith)
        hsub ((hG1_cont.comp (continuous_id.prodMk continuous_const)).norm.pow 2)
        (fun _ ↦ sq_nonneg _)
      have h2 := integral_norm_headDiv_shift_sq_le M (1 / 4) 1 y (2 * T₁) (by norm_num)
        (by linarith)
      have heq : ∀ t : ℝ, G₁ t y =
          headDiv M (((1 / 4 : ℝ) : ℂ) + (((1 : ℝ) * (t + y) : ℝ) : ℂ) * I) := fun t ↦ by
        dsimp only [G₁]; congr 1; push_cast; ring
      simp_rw [← heq] at h2
      have hsum_eq : ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) ^ 2 / (n : ℝ) ^ (2 * (1 / 4 : ℝ)) =
          ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) ^ 2 / Real.sqrt n :=
        Finset.sum_congr rfl fun n _ ↦ by
          rw [show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
      rw [hsum_eq] at h2
      refine h1.trans (h2.trans ?_)
      calc 10 * (2 * T₁ + (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) ^ 2 / Real.sqrt n
          ≤ 10 * (6 * T₁) * (2 * Real.sqrt M * (1 + Real.log M) ^ 3) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
              (sum_divCount_sq_div_sqrt_le M hM1) (Finset.sum_nonneg fun _ _ ↦ by positivity)
              (by positivity)
        _ = 120 * T₁ * Real.sqrt M * (1 + Real.log M) ^ 3 := by ring)
  refine ⟨hpair.1, hpair.2.trans ?_⟩
  have hpowM : ((M : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 * Real.sqrt M = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul hM_pos.le,
      ← Real.rpow_add hM_pos]
    norm_num
  have hI0_nn : 0 ≤ ∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2)) :=
    integral_nonneg fun _ ↦ by positivity
  rw [show (2 : ℝ) * 0 = 0 by norm_num]
  calc Real.sqrt π * (4 * Real.exp (1 / 16) * (M : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 *
        (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2))) *
        (120 * T₁ * Real.sqrt M * (1 + Real.log M) ^ 3)
      = Real.sqrt π * (16 * Real.exp (1 / 16) ^ 2) *
          (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2))) *
          (((M : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 * Real.sqrt M) *
          (120 * T₁ * (1 + Real.log M) ^ 3) := by ring
    _ = Real.sqrt π * (16 * Real.exp (1 / 16) ^ 2) *
          (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2))) *
          (120 * T₁ * (1 + Real.log M) ^ 3) := by rw [hpowM, mul_one]
    _ ≤ Real.sqrt π * (16 * Real.exp (1 / 16) ^ 2) *
          (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2))) *
          (120 * T₁ * (432 * (Real.log T₁) ^ 4)) := by gcongr
    _ = _ := by ring

private lemma dyadic_J2_L2_le {C_tail T₁ a b : ℝ} {M : ℕ} (hC_tail : 0 < C_tail)
    (htail_L2 : ∀ (M : ℕ) (ε v T : ℝ), 1 ≤ M → |ε| = 1 → 1 ≤ T → T ≤ (M : ℝ) →
      ∫ t in (-T)..T, ‖tailDiv M ((3 / 2 : ℂ) + ((ε * (t + v) : ℝ) : ℂ) * I)‖ ^ 2 ≤
        C_tail * (1 + Real.log M) ^ 3 / (M : ℝ))
    (hT₁ : 2 ≤ T₁) (hM1 : 1 ≤ M) (hT₁_le_M : 2 * T₁ ≤ (M : ℝ)) (hM_le_T₁ : (M : ℝ) ≤ 4 * T₁)
    (hsub : Set.Ioc a b ⊆ Set.Icc (-(2 * T₁)) (2 * T₁))
    (hlog3 : (1 + Real.log M) ^ 3 ≤ 432 * (Real.log T₁) ^ 4) :
    IntegrableOn (fun t : ℝ ↦ ‖dyadicJ2 M t‖ ^ 2) (Set.Ioc a b) ∧
    ∫ t in Set.Ioc a b, ‖dyadicJ2 M t‖ ^ 2 ≤
      (Real.sqrt π * (Real.exp 1) ^ 2 *
        (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2))) * (4 * 432 * C_tail)) *
        T₁ * (Real.log T₁) ^ 4 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogM_nn : 0 ≤ 1 + Real.log M := by
    linarith [Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hM1)]
  set K₂ : ℝ → ℝ → ℂ := fun _ y ↦
    (1 / (2 * (π : ℂ))) * ((M : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) *
      Complex.exp (((1 : ℂ) + (y : ℂ) * I) ^ 2) / ((1 : ℂ) + (y : ℂ) * I))
  set G₂ : ℝ → ℝ → ℂ := fun t y ↦
    tailDiv M ((1 / 2 : ℂ) + (t : ℂ) * I + (1 : ℂ) + (y : ℂ) * I)
  set C_t32 : ℝ := ∑' n : ℕ, (divCount n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)
  have hK2_cont : Continuous (Function.uncurry K₂) :=
    continuous_iff_continuousAt.mpr fun p ↦ by
      have hne : (1 : ℂ) + (p.2 : ℂ) * I ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this
      have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ (M : ℂ) ^ ((1 : ℂ) + (q.2 : ℂ) * I)) p :=
        (Continuous.const_cpow (by fun_prop) (Or.inl hM_ne)).continuousAt
      have h2 : ContinuousAt
          (fun q : ℝ × ℝ ↦ Complex.exp (((1 : ℂ) + (q.2 : ℂ) * I) ^ 2)) p := by fun_prop
      exact continuousAt_const.mul ((h1.mul h2).div (by fun_prop) hne)
  have hG2_cont : Continuous (Function.uncurry G₂) := by
    have heq : Function.uncurry G₂ = fun p : ℝ × ℝ ↦
        (riemannZeta ((1 / 2 : ℂ) + (p.1 : ℂ) * I + (1 : ℂ) + (p.2 : ℂ) * I)) ^ 2 -
          headDiv M ((1 / 2 : ℂ) + (p.1 : ℂ) * I + (1 : ℂ) + (p.2 : ℂ) * I) := funext fun p ↦ by
      dsimp only [Function.uncurry, G₂]
      have hre : 1 < ((1 / 2 : ℂ) + (p.1 : ℂ) * I + (1 : ℂ) + (p.2 : ℂ) * I).re := by simp
      linear_combination -(riemannZeta_sq_eq_headDiv_add_tailDiv M hre)
    rw [heq]
    have hζ : Continuous (fun p : ℝ × ℝ ↦
        riemannZeta ((1 / 2 : ℂ) + (p.1 : ℂ) * I + (1 : ℂ) + (p.2 : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun p ↦ by
        have hne : (1 / 2 : ℂ) + (p.1 : ℂ) * I + (1 : ℂ) + (p.2 : ℂ) * I ≠ 1 := fun h0 ↦ by
          have := congrArg Complex.re h0; simp at this
        exact ContinuousAt.comp (g := riemannZeta)
          (f := fun q : ℝ × ℝ ↦ (1 / 2 : ℂ) + (q.1 : ℂ) * I + (1 : ℂ) + (q.2 : ℂ) * I)
          (differentiableAt_riemannZeta hne).continuousAt (by fun_prop)
    exact (hζ.pow 2).sub ((differentiable_headDiv M).continuous.comp (by fun_prop))
  have hpair := integral_norm_integral_sq_le (a := a) (b := b)
    (A := (M : ℝ) * Real.exp 1) (B := C_tail * (1 + Real.log M) ^ 3 / (M : ℝ)) (m := 0)
    (C_G := C_t32) (K := K₂) (G := G₂) (by positivity)
    hK2_cont.aestronglyMeasurable hG2_cont.aestronglyMeasurable
    (fun t _ ↦ (hK2_cont.comp ((continuous_const (y := t)).prodMk continuous_id)
      ).aestronglyMeasurable)
    (fun _ _ ↦ (hG2_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun _ _ y ↦ by
      dsimp only [K₂]; rw [Real.rpow_zero, mul_one, norm_mul]
      refine (mul_le_mul norm_one_div_two_pi_le ?_ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      rw [norm_div, norm_mul]
      have hMw : ‖(M : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I)‖ = (M : ℝ) := by
        rw [norm_nat_cpow_eq hM1, show ((1 : ℂ) + (y : ℂ) * I).re = 1 by simp, Real.rpow_one]
      have hexp : ‖Complex.exp (((1 : ℂ) + (y : ℂ) * I) ^ 2)‖ =
          Real.exp 1 * Real.exp (-(y ^ 2)) := by
        have hre : (((1 : ℂ) + (y : ℂ) * I) ^ 2).re = 1 + -(y ^ 2) := by
          simp [sq, Complex.mul_re]; ring
        rw [Complex.norm_exp, hre, Real.exp_add]
      have hden : 1 ≤ ‖(1 : ℂ) + (y : ℂ) * I‖ := by
        simpa using Complex.abs_re_le_norm ((1 : ℂ) + (y : ℂ) * I)
      rw [hMw, hexp]
      exact (div_le_self (by positivity) hden).trans_eq (by ring))
    (fun _ _ _ ↦ by dsimp only [G₂]; exact norm_tailDiv_le M (by norm_num) (by simp; norm_num))
    (fun y ↦ by
      have h1 := setIntegral_Ioc_le_interval_symm (f := fun t : ℝ ↦ ‖G₂ t y‖ ^ 2) (by linarith)
        hsub ((hG2_cont.comp (continuous_id.prodMk continuous_const)).norm.pow 2)
        (fun _ ↦ sq_nonneg _)
      have h2 := htail_L2 M 1 y (2 * T₁) hM1 (by norm_num) (by linarith) hT₁_le_M
      have heq : ∀ t : ℝ, G₂ t y =
          tailDiv M ((3 / 2 : ℂ) + (((1 : ℝ) * (t + y) : ℝ) : ℂ) * I) := fun t ↦ by
        dsimp only [G₂]; congr 1; push_cast; ring
      simp_rw [← heq] at h2
      exact h1.trans h2)
  refine ⟨hpair.1, hpair.2.trans ?_⟩
  have hI0_nn : 0 ≤ ∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2)) :=
    integral_nonneg fun _ ↦ by positivity
  rw [show (2 : ℝ) * 0 = 0 by norm_num]
  calc Real.sqrt π * ((M : ℝ) * Real.exp 1) ^ 2 *
        (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2))) *
        (C_tail * (1 + Real.log M) ^ 3 / (M : ℝ))
      = Real.sqrt π * (Real.exp 1) ^ 2 *
          (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2))) *
          C_tail * (M : ℝ) * (1 + Real.log M) ^ 3 := by
        field_simp [hM_pos.ne']
    _ ≤ Real.sqrt π * (Real.exp 1) ^ 2 *
          (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2))) *
          C_tail * (4 * T₁) * (432 * (Real.log T₁) ^ 4) := by gcongr
    _ = _ := by ring

private lemma continuous_K3_base {M : ℕ} (hM1 : 1 ≤ M) :
    Continuous (fun p : ℝ × ℝ ↦
      (1 / (2 * (π : ℂ))) * ((chiFactor ((1 / 2 : ℂ) + (p.1 : ℂ) * I +
        ((1 / 4 : ℝ) : ℂ) + (p.2 : ℂ) * I)) ^ 2 *
        (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (p.2 : ℂ) * I) *
        Complex.exp ((((1 / 4 : ℝ) : ℂ) + (p.2 : ℂ) * I) ^ 2) /
        (((1 / 4 : ℝ) : ℂ) + (p.2 : ℂ) * I))) := by
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  have hopen : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
  have hmem : (1 / 2 : ℂ) + (p.1 : ℂ) * I + ((1 / 4 : ℝ) : ℂ) + (p.2 : ℂ) * I ∈
      {z : ℂ | z.re < 1} := by simp; norm_num
  have hne : ((1 / 4 : ℝ) : ℂ) + (p.2 : ℂ) * I ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this
  have h1 := (ContinuousAt.comp (g := chiFactor)
    (f := fun q : ℝ × ℝ ↦ (1 / 2 : ℂ) + (q.1 : ℂ) * I + ((1 / 4 : ℝ) : ℂ) + (q.2 : ℂ) * I)
    ((differentiableOn_chiFactor _ hmem).differentiableAt (hopen.mem_nhds hmem)).continuousAt
    (by fun_prop)).pow 2
  have h2 : ContinuousAt (fun q : ℝ × ℝ ↦ (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (q.2 : ℂ) * I)) p :=
    (Continuous.const_cpow (by fun_prop) (Or.inl hM_ne)).continuousAt
  have h3 : ContinuousAt
      (fun q : ℝ × ℝ ↦ Complex.exp ((((1 / 4 : ℝ) : ℂ) + (q.2 : ℂ) * I) ^ 2)) p := by fun_prop
  exact continuousAt_const.mul (((h1.mul h2).mul h3).div (by fun_prop) hne)

private lemma dyadic_J3a_L2_le {Cχ T₁ a b : ℝ} {M : ℕ} (hCχ : 0 < Cχ)
    (hχ_bd : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖chiFactor z‖ ≤ Cχ * (1 + |z.im|) ^ (1 / 2 - z.re))
    (hT₁ : 2 ≤ T₁) (hM1 : 1 ≤ M) (hM_le_T₁ : (M : ℝ) ≤ 4 * T₁)
    (hshell : ∀ t ∈ Set.Ioc a b, T₁ ≤ |t| ∧ |t| ≤ 2 * T₁)
    (hlog3 : (1 + Real.log M) ^ 3 ≤ 432 * (Real.log T₁) ^ 4) :
    IntegrableOn (fun t : ℝ ↦ ‖dyadicJ3a M T₁ t‖ ^ 2) (Set.Ioc a b) ∧
    ∫ t in Set.Ioc a b, ‖dyadicJ3a M T₁ t‖ ^ 2 ≤
      (Real.sqrt π * (256 * Cχ ^ 4 * Real.exp (1 / 16) ^ 2) *
        (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2))) * (120 * 432)) *
        T₁ * (Real.log T₁) ^ 4 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hlogM_nn : 0 ≤ 1 + Real.log M := by
    linarith [Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hM1)]
  have hsub : Set.Ioc a b ⊆ Set.Icc (-(2 * T₁)) (2 * T₁) := fun t ht ↦ abs_le.mp (hshell t ht).2
  set K₃a : ℝ → ℝ → ℂ := fun t y ↦
    if |y| ≤ T₁ / 2 then
      (1 / (2 * (π : ℂ))) * ((chiFactor ((1 / 2 : ℂ) + (t : ℂ) * I +
        ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
        (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
        Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
        (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
    else 0
  set G₃ : ℝ → ℝ → ℂ := fun t y ↦
    headDiv M (1 - ((1 / 2 : ℂ) + (t : ℂ) * I) - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
  have hK3_base := continuous_K3_base hM1
  have hG3_cont : Continuous (Function.uncurry G₃) :=
    (differentiable_headDiv M).continuous.comp (by fun_prop)
  have hm_prod : MeasurableSet {p : ℝ × ℝ | |p.2| ≤ T₁ / 2} :=
    measurableSet_le (continuous_abs.comp continuous_snd).measurable measurable_const
  have hK3a_meas : AEStronglyMeasurable (Function.uncurry K₃a)
      ((volume.restrict (Set.Ioc a b)).prod volume) :=
    (hK3_base.aestronglyMeasurable.indicator hm_prod).congr (Eventually.of_forall fun p ↦ by
      simp only [Set.indicator, Set.mem_ofPred_eq, Function.uncurry, K₃a])
  have hK3a_meas_t : ∀ t ∈ Set.Ioc a b, AEStronglyMeasurable (K₃a t) volume := fun t _ ↦ by
    have hm : MeasurableSet {y : ℝ | |y| ≤ T₁ / 2} :=
      measurableSet_le continuous_abs.measurable measurable_const
    exact ((hK3_base.comp (continuous_const.prodMk continuous_id)
      ).aestronglyMeasurable.indicator hm).congr (Eventually.of_forall fun y ↦ by
      simp only [Set.indicator, Set.mem_ofPred_eq, Function.comp_apply, K₃a]; split_ifs <;> rfl)
  have hpair := integral_norm_integral_sq_le (a := a) (b := b)
    (A := 16 * Cχ ^ 2 * Real.exp (1 / 16) * (M : ℝ) ^ (-(1 / 4 : ℝ)))
    (B := 120 * T₁ * Real.sqrt M * (1 + Real.log M) ^ 3) (m := 0)
    (C_G := (M : ℝ) * (1 + Real.log M)) (K := K₃a) (G := G₃) (by positivity)
    hK3a_meas hG3_cont.aestronglyMeasurable hK3a_meas_t
    (fun _ _ ↦ (hG3_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun t ht y ↦ by
      dsimp only [K₃a]; rw [Real.rpow_zero, mul_one]; split_ifs with hy
      · set z : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I
        have hzim : T₁ / 2 ≤ |z.im| := by
          rw [show z.im = t + y by simp [z]]
          have := abs_add_le (t + y) (-y); rw [show t + y + -y = t by ring, abs_neg] at this
          linarith [(hshell t ht).1]
        have h1z : (M : ℝ) / 8 ≤ 1 + |z.im| := by linarith
        have hchi_le : ‖(chiFactor z) ^ 2‖ ≤ 4 * Cχ ^ 2 / Real.sqrt M := by
          rw [norm_pow]
          have h := hχ_bd z (by simp [z]; norm_num) (by simp [z]; norm_num)
          rw [show (1 / 2 : ℝ) - z.re = -(1 / 4 : ℝ) by simp [z]] at h
          have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
          rw [mul_pow, ← Real.rpow_natCast ((1 + |z.im|) ^ _), ← Real.rpow_mul (by positivity),
            show -(1 / 4 : ℝ) * (2 : ℕ) = -(1 / 2 : ℝ) by norm_num,
            Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow] at hsq
          have hinv_z : (Real.sqrt (1 + |z.im|))⁻¹ ≤ (Real.sqrt ((M : ℝ) / 8))⁻¹ :=
            inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt h1z)
          have hsq8 : (Real.sqrt ((M : ℝ) / 8))⁻¹ ≤ 4 / Real.sqrt M := by
            rw [Real.sqrt_div hM_pos.le, inv_div]
            have h8 : Real.sqrt 8 ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
            exact div_le_div_of_nonneg_right h8 (Real.sqrt_nonneg _)
          calc ‖chiFactor z‖ ^ 2 ≤ Cχ ^ 2 * (Real.sqrt (1 + |z.im|))⁻¹ := hsq
            _ ≤ Cχ ^ 2 * (4 / Real.sqrt M) :=
                mul_le_mul_of_nonneg_left (hinv_z.trans hsq8) (sq_nonneg Cχ)
            _ = 4 * Cχ ^ 2 / Real.sqrt M := by ring
        have hMw : ‖(M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖ = (M : ℝ) ^ (1 / 4 : ℝ) := by
          rw [norm_nat_cpow_eq hM1]; simp
        have hexp : ‖Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2)‖ =
            Real.exp (1 / 16) * Real.exp (-(y ^ 2)) := by
          have hre : ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2).re = 1 / 16 + -(y ^ 2) := by
            simp [sq, Complex.mul_re]; ring
          rw [Complex.norm_exp, hre, Real.exp_add]
        have hinv := inv_norm_quarter_add_I_le y
        have hM_comb : (M : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt M = (M : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hM_pos]; norm_num
        rw [norm_mul]
        refine (mul_le_mul norm_one_div_two_pi_le ?_ (norm_nonneg _) zero_le_one).trans_eq
          (one_mul _)
        rw [norm_div, norm_mul, norm_mul, hMw, hexp, div_eq_mul_inv]
        calc ‖(chiFactor z) ^ 2‖ * (M : ℝ) ^ (1 / 4 : ℝ) *
              (Real.exp (1 / 16) * Real.exp (-(y ^ 2))) *
              (‖((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I‖)⁻¹
            ≤ (4 * Cχ ^ 2 / Real.sqrt M) * (M : ℝ) ^ (1 / 4 : ℝ) *
                (Real.exp (1 / 16) * Real.exp (-(y ^ 2))) * 4 := by gcongr
          _ = 16 * Cχ ^ 2 * Real.exp (1 / 16) * ((M : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt M) *
                Real.exp (-(y ^ 2)) := by ring
          _ = 16 * Cχ ^ 2 * Real.exp (1 / 16) * (M : ℝ) ^ (-(1 / 4 : ℝ)) *
                Real.exp (-(y ^ 2)) := by rw [hM_comb]
      · rw [norm_zero]; positivity)
    (fun _ _ _ ↦ by dsimp only [G₃]; exact norm_headDiv_le_of_re_nonneg hM1 (by simp; norm_num))
    (fun y ↦ by
      have h1 := setIntegral_Ioc_le_interval_symm (f := fun t : ℝ ↦ ‖G₃ t y‖ ^ 2) (by linarith)
        hsub ((hG3_cont.comp (continuous_id.prodMk continuous_const)).norm.pow 2)
        (fun _ ↦ sq_nonneg _)
      have h2 := integral_norm_headDiv_shift_sq_le M (1 / 4) (-1) y (2 * T₁) (by norm_num)
        (by linarith)
      have heq : ∀ t : ℝ, G₃ t y =
          headDiv M (((1 / 4 : ℝ) : ℂ) + (((-1 : ℝ) * (t + y) : ℝ) : ℂ) * I) := fun t ↦ by
        dsimp only [G₃]; congr 1; push_cast; ring
      simp_rw [← heq] at h2
      have hsum_eq : ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) ^ 2 / (n : ℝ) ^ (2 * (1 / 4 : ℝ)) =
          ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) ^ 2 / Real.sqrt n :=
        Finset.sum_congr rfl fun n _ ↦ by
          rw [show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
      rw [hsum_eq] at h2
      refine h1.trans (h2.trans ?_)
      calc 10 * (2 * T₁ + (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) ^ 2 / Real.sqrt n
          ≤ 10 * (6 * T₁) * (2 * Real.sqrt M * (1 + Real.log M) ^ 3) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
              (sum_divCount_sq_div_sqrt_le M hM1) (Finset.sum_nonneg fun _ _ ↦ by positivity)
              (by positivity)
        _ = 120 * T₁ * Real.sqrt M * (1 + Real.log M) ^ 3 := by ring)
  refine ⟨hpair.1, hpair.2.trans ?_⟩
  have hpowM : ((M : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 * Real.sqrt M = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul hM_pos.le,
      ← Real.rpow_add hM_pos]
    norm_num
  have hI0_nn : 0 ≤ ∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2)) :=
    integral_nonneg fun _ ↦ by positivity
  rw [show (2 : ℝ) * 0 = 0 by norm_num]
  calc Real.sqrt π * (16 * Cχ ^ 2 * Real.exp (1 / 16) * (M : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 *
        (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2))) *
        (120 * T₁ * Real.sqrt M * (1 + Real.log M) ^ 3)
      = Real.sqrt π * (256 * Cχ ^ 4 * Real.exp (1 / 16) ^ 2) *
          (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2))) *
          (((M : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 * Real.sqrt M) *
          (120 * T₁ * (1 + Real.log M) ^ 3) := by ring
    _ = Real.sqrt π * (256 * Cχ ^ 4 * Real.exp (1 / 16) ^ 2) *
          (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2))) *
          (120 * T₁ * (1 + Real.log M) ^ 3) := by rw [hpowM, mul_one]
    _ ≤ Real.sqrt π * (256 * Cχ ^ 4 * Real.exp (1 / 16) ^ 2) *
          (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2))) *
          (120 * T₁ * (432 * (Real.log T₁) ^ 4)) := by gcongr
    _ = _ := by ring

private lemma dyadic_J3b_L2_le {Cχ T₁ a b : ℝ} {M : ℕ} (hCχ : 0 < Cχ)
    (hχ_bd : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖chiFactor z‖ ≤ Cχ * (1 + |z.im|) ^ (1 / 2 - z.re))
    (hT₁ : 2 ≤ T₁) (hab : a ≤ b) (hlen : b - a ≤ 4 * T₁)
    (hM1 : 1 ≤ M) (hM_le_T₁ : (M : ℝ) ≤ 4 * T₁)
    (hlogM_le : 1 + Real.log M ≤ 6 * Real.log T₁)
    (h1_le_log4 : 1 ≤ 16 * (Real.log T₁) ^ 4) :
    IntegrableOn (fun t : ℝ ↦ ‖dyadicJ3b M T₁ t‖ ^ 2) (Set.Ioc a b) ∧
    ∫ t in Set.Ioc a b, ‖dyadicJ3b M T₁ t‖ ^ 2 ≤
      (64 * (4 * Cχ ^ 2 * Real.exp (1 / 16) * 192 * 128 * Real.sqrt (2 * π)) ^ 2) *
        T₁ * (Real.log T₁) ^ 4 := by
  set K₃b : ℝ → ℝ → ℂ := fun t y ↦
    if T₁ / 2 < |y| then
      (1 / (2 * (π : ℂ))) * ((chiFactor ((1 / 2 : ℂ) + (t : ℂ) * I +
        ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
        (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
        Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
        (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
    else 0
  set G₃ : ℝ → ℝ → ℂ := fun t y ↦
    headDiv M (1 - ((1 / 2 : ℂ) + (t : ℂ) * I) - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
  have hK3_base := continuous_K3_base hM1
  have hG3_cont : Continuous (Function.uncurry G₃) :=
    (differentiable_headDiv M).continuous.comp (by fun_prop)
  set C3b_pt : ℝ := 4 * Cχ ^ 2 * Real.exp (1 / 16) * 192 * 128 * Real.sqrt (2 * π)
  have hpt3b : ∀ t ∈ Set.Ioc a b, ‖dyadicJ3b M T₁ t‖ ≤ C3b_pt := fun t _ ↦ by
    have hg_int : Integrable (fun y : ℝ ↦ Real.exp (-(1 / 2) * y ^ 2)) :=
      integrable_exp_neg_mul_sq (by norm_num)
    have hg_val : ∫ y : ℝ, Real.exp (-(1 / 2) * y ^ 2) = Real.sqrt (2 * π) := by
      rw [integral_gaussian (1 / 2 : ℝ)]; congr 1; ring
    have hterm : ∀ y : ℝ, ‖K₃b t y * G₃ t y‖ ≤
        (4 * Cχ ^ 2 * Real.exp (1 / 16) * 192 * 128) * Real.exp (-(1 / 2) * y ^ 2) := fun y ↦ by
      dsimp only [K₃b]; split_ifs with hy
      · set z : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I
        have hchi_le : ‖(chiFactor z) ^ 2‖ ≤ Cχ ^ 2 := by
          rw [norm_pow]
          have h := hχ_bd z (by simp [z]; norm_num) (by simp [z]; norm_num)
          rw [show (1 / 2 : ℝ) - z.re = -(1 / 4 : ℝ) by simp [z]] at h
          exact pow_le_pow_left₀ (norm_nonneg _) (h.trans (mul_le_of_le_one_right hCχ.le
            (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg z.im])
              (by norm_num)))) 2
        have hMw : ‖(M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ 4 * T₁ := by
          rw [norm_nat_cpow_eq hM1, show (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I).re = 1 / 4 by simp]
          exact ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hM1)
            (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)).trans hM_le_T₁
        have hhead : ‖G₃ t y‖ ≤ 48 * T₁ ^ 2 := by
          have hlogT : Real.log T₁ ≤ T₁ := by
            have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < T₁); linarith
          have h1 : 1 + Real.log M ≤ 12 * T₁ := by linarith
          dsimp only [G₃]
          exact (norm_headDiv_le_of_re_nonneg hM1 (by simp; norm_num)).trans (by nlinarith)
        have hexp_y : ‖Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2)‖ ≤
            Real.exp (1 / 16) * Real.exp (-(T₁ ^ 2 / 8)) * Real.exp (-(1 / 2) * y ^ 2) := by
          have hre : ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2).re = 1 / 16 - y ^ 2 := by
            simp [sq, Complex.mul_re]; ring
          rw [Complex.norm_exp, hre, ← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hy2 : (T₁ / 2) ^ 2 ≤ |y| ^ 2 := pow_le_pow_left₀ (by linarith) hy.le 2
          rw [sq_abs] at hy2; nlinarith
        have hinv := inv_norm_quarter_add_I_le y
        have hT3exp : T₁ ^ 3 * Real.exp (-(T₁ ^ 2 / 8)) ≤ 128 := by
          have h1 := Real.pow_div_factorial_le_exp (T₁ ^ 2 / 8) (by positivity) 2
          norm_num [Nat.factorial] at h1
          have h2 : T₁ ^ 4 / 128 ≤ Real.exp (T₁ ^ 2 / 8) := by nlinarith
          have h3 : T₁ ^ 3 ≤ T₁ ^ 4 := by nlinarith
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
          linarith
        rw [norm_mul, norm_mul]
        have hfac : ‖(1 : ℂ) / (2 * (π : ℂ))‖ *
            ‖(chiFactor z) ^ 2 * (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
              Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
              (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
            1 * (Cχ ^ 2 * (4 * T₁) *
              (Real.exp (1 / 16) * Real.exp (-(T₁ ^ 2 / 8)) *
                Real.exp (-(1 / 2) * y ^ 2)) * 4) := by
          refine mul_le_mul norm_one_div_two_pi_le ?_ (norm_nonneg _) zero_le_one
          rw [norm_div, norm_mul, norm_mul, div_eq_mul_inv]
          gcongr
        calc ‖(1 : ℂ) / (2 * (π : ℂ))‖ *
              ‖(chiFactor z) ^ 2 * (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
                Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
                (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖ * ‖G₃ t y‖
            ≤ (1 * (Cχ ^ 2 * (4 * T₁) *
                (Real.exp (1 / 16) * Real.exp (-(T₁ ^ 2 / 8)) * Real.exp (-(1 / 2) * y ^ 2)) *
                4)) * (48 * T₁ ^ 2) :=
              mul_le_mul hfac hhead (norm_nonneg _) (by positivity)
          _ = 4 * Cχ ^ 2 * Real.exp (1 / 16) * 192 *
                (T₁ ^ 3 * Real.exp (-(T₁ ^ 2 / 8))) * Real.exp (-(1 / 2) * y ^ 2) := by ring
          _ ≤ 4 * Cχ ^ 2 * Real.exp (1 / 16) * 192 * 128 * Real.exp (-(1 / 2) * y ^ 2) := by
              gcongr
      · rw [zero_mul, norm_zero]; positivity
    have hK3b_meas_t : AEStronglyMeasurable (fun y : ℝ ↦ K₃b t y * G₃ t y) volume := by
      have hm : MeasurableSet {y : ℝ | T₁ / 2 < |y|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      have hK : AEStronglyMeasurable (K₃b t) volume :=
        ((hK3_base.comp (continuous_const.prodMk continuous_id)
          ).aestronglyMeasurable.indicator hm).congr (Eventually.of_forall fun y ↦ by
          simp only [Set.indicator, Set.mem_ofPred_eq, Function.comp_apply, K₃b]; split_ifs <;> rfl)
      exact hK.mul (hG3_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hint_t : Integrable (fun y : ℝ ↦ K₃b t y * G₃ t y) :=
      (hg_int.const_mul _).mono' hK3b_meas_t (Eventually.of_forall hterm)
    calc ‖dyadicJ3b M T₁ t‖ ≤ ∫ y : ℝ, ‖K₃b t y * G₃ t y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, (4 * Cχ ^ 2 * Real.exp (1 / 16) * 192 * 128) *
            Real.exp (-(1 / 2) * y ^ 2) :=
          integral_mono hint_t.norm (hg_int.const_mul _) hterm
      _ = C3b_pt := by rw [integral_const_mul, hg_val]
  have hm_prod : MeasurableSet {p : ℝ × ℝ | T₁ / 2 < |p.2|} :=
    measurableSet_lt measurable_const (continuous_abs.comp continuous_snd).measurable
  have hK3b_meas : AEStronglyMeasurable (Function.uncurry K₃b)
      ((volume.restrict (Set.Ioc a b)).prod volume) :=
    (hK3_base.aestronglyMeasurable.indicator hm_prod).congr (Eventually.of_forall fun p ↦ by
      simp only [Set.indicator, Set.mem_ofPred_eq, Function.uncurry, K₃b])
  have hI6b : IntegrableOn (fun t : ℝ ↦ ‖dyadicJ3b M T₁ t‖ ^ 2) (Set.Ioc a b) := by
    refine (integrableOn_const (C := C3b_pt ^ 2) (by simp)).mono' ?_ ?_
    · exact ((hK3b_meas.mul hG3_cont.aestronglyMeasurable).integral_prod_right').norm.pow 2
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hpt3b t ht) 2
  refine ⟨hI6b, ?_⟩
  have hle_c : ∫ t in Set.Ioc a b, ‖dyadicJ3b M T₁ t‖ ^ 2 ≤ ∫ _t in Set.Ioc a b, C3b_pt ^ 2 :=
    integral_mono_ae hI6b (integrableOn_const (by simp))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        pow_le_pow_left₀ (norm_nonneg _) (hpt3b t ht) 2)
  have hconst : ∫ _t in Set.Ioc a b, C3b_pt ^ 2 = (b - a) * C3b_pt ^ 2 := by
    rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const, smul_eq_mul]
  rw [hconst] at hle_c
  refine hle_c.trans ?_
  calc (b - a) * C3b_pt ^ 2 ≤ (4 * T₁) * C3b_pt ^ 2 :=
        mul_le_mul_of_nonneg_right hlen (sq_nonneg _)
    _ = 4 * C3b_pt ^ 2 * T₁ * 1 := by ring
    _ ≤ 4 * C3b_pt ^ 2 * T₁ * (16 * (Real.log T₁) ^ 4) :=
        mul_le_mul_of_nonneg_left h1_le_log4 (by positivity)
    _ = _ := by dsimp only [C3b_pt]; ring

private lemma dyadic_J4_L2_le {C_tail Cχ T₁ a b : ℝ} {M : ℕ}
    (hC_tail : 0 < C_tail) (hCχ : 0 < Cχ)
    (htail_L2 : ∀ (M : ℕ) (ε v T : ℝ), 1 ≤ M → |ε| = 1 → 1 ≤ T → T ≤ (M : ℝ) →
      ∫ t in (-T)..T, ‖tailDiv M ((3 / 2 : ℂ) + ((ε * (t + v) : ℝ) : ℂ) * I)‖ ^ 2 ≤
        C_tail * (1 + Real.log M) ^ 3 / (M : ℝ))
    (hχ_bd : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖chiFactor z‖ ≤ Cχ * (1 + |z.im|) ^ (1 / 2 - z.re))
    (hT₁ : 2 ≤ T₁) (hM1 : 1 ≤ M) (hT₁_le_M : 2 * T₁ ≤ (M : ℝ))
    (hshell : ∀ t ∈ Set.Ioc a b, T₁ ≤ |t| ∧ |t| ≤ 2 * T₁)
    (hlog3 : (1 + Real.log M) ^ 3 ≤ 432 * (Real.log T₁) ^ 4) :
    IntegrableOn (fun t : ℝ ↦ ‖dyadicJ4 M t‖ ^ 2) (Set.Ioc a b) ∧
    ∫ t in Set.Ioc a b, ‖dyadicJ4 M t‖ ^ 2 ≤
      (Real.sqrt π * (25 * Cχ ^ 4 * Real.exp 1 ^ 2) *
        (∫ y : ℝ, (1 + |y|) ^ (4 : ℝ) * Real.exp (-(y ^ 2))) * (432 * C_tail)) *
        T₁ * (Real.log T₁) ^ 4 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogM_nn : 0 ≤ 1 + Real.log M := by
    linarith [Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hM1)]
  have hsub : Set.Ioc a b ⊆ Set.Icc (-(2 * T₁)) (2 * T₁) := fun t ht ↦ abs_le.mp (hshell t ht).2
  set K₄ : ℝ → ℝ → ℂ := fun t y ↦
    (1 / (2 * (π : ℂ))) * ((chiFactor ((1 / 2 : ℂ) + (t : ℂ) * I +
      (-1 : ℂ) + (y : ℂ) * I)) ^ 2 *
      (M : ℂ) ^ ((-1 : ℂ) + (y : ℂ) * I) *
      Complex.exp (((-1 : ℂ) + (y : ℂ) * I) ^ 2) / ((-1 : ℂ) + (y : ℂ) * I))
  set G₄ : ℝ → ℝ → ℂ := fun t y ↦
    tailDiv M (1 - ((1 / 2 : ℂ) + (t : ℂ) * I) - ((-1 : ℂ) + (y : ℂ) * I))
  set C_t32 : ℝ := ∑' n : ℕ, (divCount n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)
  have hK4_cont : Continuous (Function.uncurry K₄) :=
    continuous_iff_continuousAt.mpr fun p ↦ by
      have hopen : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
      have hmem : (1 / 2 : ℂ) + (p.1 : ℂ) * I + (-1 : ℂ) + (p.2 : ℂ) * I ∈
          {z : ℂ | z.re < 1} := by simp; norm_num
      have hne : (-1 : ℂ) + (p.2 : ℂ) * I ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this
      have h1 := (ContinuousAt.comp (g := chiFactor)
        (f := fun q : ℝ × ℝ ↦ (1 / 2 : ℂ) + (q.1 : ℂ) * I + (-1 : ℂ) + (q.2 : ℂ) * I)
        ((differentiableOn_chiFactor _ hmem).differentiableAt (hopen.mem_nhds hmem)).continuousAt
        (by fun_prop)).pow 2
      have h2 : ContinuousAt (fun q : ℝ × ℝ ↦ (M : ℂ) ^ ((-1 : ℂ) + (q.2 : ℂ) * I)) p :=
        (Continuous.const_cpow (by fun_prop) (Or.inl hM_ne)).continuousAt
      have h3 : ContinuousAt
          (fun q : ℝ × ℝ ↦ Complex.exp (((-1 : ℂ) + (q.2 : ℂ) * I) ^ 2)) p := by fun_prop
      exact continuousAt_const.mul (((h1.mul h2).mul h3).div (by fun_prop) hne)
  have hG4_cont : Continuous (Function.uncurry G₄) := by
    have heq : Function.uncurry G₄ = fun p : ℝ × ℝ ↦
        (riemannZeta (1 - ((1 / 2 : ℂ) + (p.1 : ℂ) * I) - ((-1 : ℂ) + (p.2 : ℂ) * I))) ^ 2 -
          headDiv M (1 - ((1 / 2 : ℂ) + (p.1 : ℂ) * I) - ((-1 : ℂ) + (p.2 : ℂ) * I)) :=
      funext fun p ↦ by
        dsimp only [Function.uncurry, G₄]
        have hre : 1 < (1 - ((1 / 2 : ℂ) + (p.1 : ℂ) * I) - ((-1 : ℂ) + (p.2 : ℂ) * I)).re := by
          simp; norm_num
        linear_combination -(riemannZeta_sq_eq_headDiv_add_tailDiv M hre)
    rw [heq]
    have hζ : Continuous (fun p : ℝ × ℝ ↦
        riemannZeta (1 - ((1 / 2 : ℂ) + (p.1 : ℂ) * I) - ((-1 : ℂ) + (p.2 : ℂ) * I))) :=
      continuous_iff_continuousAt.mpr fun p ↦ by
        have hne : 1 - ((1 / 2 : ℂ) + (p.1 : ℂ) * I) - ((-1 : ℂ) + (p.2 : ℂ) * I) ≠ 1 :=
          fun h0 ↦ by
            have := congrArg Complex.re h0
            simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.div_ofNat_re,
              Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
              Complex.I_im, mul_one, sub_zero, add_zero, Complex.neg_re] at this
            norm_num at this
        exact ContinuousAt.comp (g := riemannZeta)
          (f := fun q : ℝ × ℝ ↦ 1 - ((1 / 2 : ℂ) + (q.1 : ℂ) * I) - ((-1 : ℂ) + (q.2 : ℂ) * I))
          (differentiableAt_riemannZeta hne).continuousAt (by fun_prop)
    exact (hζ.pow 2).sub ((differentiable_headDiv M).continuous.comp (by fun_prop))
  have hpair := integral_norm_integral_sq_le (a := a) (b := b)
    (A := 5 * Cχ ^ 2 * Real.exp 1 * T₁) (B := C_tail * (1 + Real.log M) ^ 3 / (M : ℝ)) (m := 2)
    (C_G := C_t32) (K := K₄) (G := G₄) (by positivity)
    hK4_cont.aestronglyMeasurable hG4_cont.aestronglyMeasurable
    (fun _ _ ↦ (hK4_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun _ _ ↦ (hG4_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun t ht y ↦ by
      dsimp only [K₄]
      set z : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I + (-1 : ℂ) + (y : ℂ) * I
      have hchi_le : ‖(chiFactor z) ^ 2‖ ≤ 9 * Cχ ^ 2 * T₁ ^ 2 * (1 + |y|) ^ (2 : ℝ) := by
        rw [norm_pow]
        have h := hχ_bd z (by simp [z]; norm_num) (by simp [z]; norm_num)
        rw [show (1 / 2 : ℝ) - z.re = 1 by simp [z], Real.rpow_one] at h
        have h1z : 1 + |z.im| ≤ (3 * T₁) * (1 + |y|) := by
          rw [show z.im = t + y by simp [z]]
          have h1 := abs_add_le t y
          have h2 := (hshell t ht).2
          nlinarith [abs_nonneg y]
        have hsq := pow_le_pow_left₀ (norm_nonneg _)
          (h.trans (mul_le_mul_of_nonneg_left h1z hCχ.le)) 2
        rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_two (1 + |y|)] at hsq
        nlinarith
      have hMw : ‖(M : ℂ) ^ ((-1 : ℂ) + (y : ℂ) * I)‖ ≤ (2 * T₁)⁻¹ := by
        rw [norm_nat_cpow_eq hM1, show ((-1 : ℂ) + (y : ℂ) * I).re = -1 by simp,
          Real.rpow_neg_one]
        exact inv_anti₀ (by linarith) hT₁_le_M
      have hexp : ‖Complex.exp (((-1 : ℂ) + (y : ℂ) * I) ^ 2)‖ =
          Real.exp 1 * Real.exp (-(y ^ 2)) := by
        have hre : (((-1 : ℂ) + (y : ℂ) * I) ^ 2).re = 1 + -(y ^ 2) := by
          simp [sq, Complex.mul_re]; ring
        rw [Complex.norm_exp, hre, Real.exp_add]
      have hden : 1 ≤ ‖(-1 : ℂ) + (y : ℂ) * I‖ := by
        simpa using Complex.abs_re_le_norm ((-1 : ℂ) + (y : ℂ) * I)
      have hprod : (9 * Cχ ^ 2 * T₁ ^ 2 * (1 + |y|) ^ (2 : ℝ)) * (2 * T₁)⁻¹ ≤
          5 * Cχ ^ 2 * T₁ * (1 + |y|) ^ (2 : ℝ) := by
        have heq : (9 * Cχ ^ 2 * T₁ ^ 2 * (1 + |y|) ^ (2 : ℝ)) * (2 * T₁)⁻¹ =
            (9 / 2) * Cχ ^ 2 * T₁ * (1 + |y|) ^ (2 : ℝ) := by
          field_simp [(by linarith : T₁ ≠ 0)]
        rw [heq]; have hnn : 0 ≤ Cχ ^ 2 * T₁ * (1 + |y|) ^ (2 : ℝ) := by positivity
        linarith
      rw [norm_mul]
      refine (mul_le_mul norm_one_div_two_pi_le ?_ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      rw [norm_div, norm_mul, norm_mul, hexp]
      calc ‖(chiFactor z) ^ 2‖ * ‖(M : ℂ) ^ ((-1 : ℂ) + (y : ℂ) * I)‖ *
            (Real.exp 1 * Real.exp (-(y ^ 2))) / ‖(-1 : ℂ) + (y : ℂ) * I‖
          ≤ ‖(chiFactor z) ^ 2‖ * ‖(M : ℂ) ^ ((-1 : ℂ) + (y : ℂ) * I)‖ *
              (Real.exp 1 * Real.exp (-(y ^ 2))) := div_le_self (by positivity) hden
        _ ≤ (9 * Cχ ^ 2 * T₁ ^ 2 * (1 + |y|) ^ (2 : ℝ)) * (2 * T₁)⁻¹ *
              (Real.exp 1 * Real.exp (-(y ^ 2))) := by gcongr
        _ ≤ (5 * Cχ ^ 2 * T₁ * (1 + |y|) ^ (2 : ℝ)) *
              (Real.exp 1 * Real.exp (-(y ^ 2))) :=
            mul_le_mul_of_nonneg_right hprod (by positivity)
        _ = 5 * Cχ ^ 2 * Real.exp 1 * T₁ * (1 + |y|) ^ (2 : ℝ) * Real.exp (-(y ^ 2)) := by ring)
    (fun _ _ _ ↦ by dsimp only [G₄]; exact norm_tailDiv_le M (by norm_num) (by simp; norm_num))
    (fun y ↦ by
      have h1 := setIntegral_Ioc_le_interval_symm (f := fun t : ℝ ↦ ‖G₄ t y‖ ^ 2) (by linarith)
        hsub ((hG4_cont.comp (continuous_id.prodMk continuous_const)).norm.pow 2)
        (fun _ ↦ sq_nonneg _)
      have h2 := htail_L2 M (-1) y (2 * T₁) hM1 (by norm_num) (by linarith) hT₁_le_M
      have heq : ∀ t : ℝ, G₄ t y =
          tailDiv M ((3 / 2 : ℂ) + (((-1 : ℝ) * (t + y) : ℝ) : ℂ) * I) := fun t ↦ by
        dsimp only [G₄]; congr 1; push_cast; ring
      simp_rw [← heq] at h2
      exact h1.trans h2)
  refine ⟨hpair.1, hpair.2.trans ?_⟩
  have hI4_nn : 0 ≤ ∫ y : ℝ, (1 + |y|) ^ (4 : ℝ) * Real.exp (-(y ^ 2)) :=
    integral_nonneg fun _ ↦ by positivity
  rw [show (2 : ℝ) * 2 = 4 by norm_num]
  have hT_div : T₁ ^ 2 / (M : ℝ) ≤ T₁ := by rw [div_le_iff₀ hM_pos]; nlinarith
  calc Real.sqrt π * (5 * Cχ ^ 2 * Real.exp 1 * T₁) ^ 2 *
        (∫ y : ℝ, (1 + |y|) ^ (4 : ℝ) * Real.exp (-(y ^ 2))) *
        (C_tail * (1 + Real.log M) ^ 3 / (M : ℝ))
      = Real.sqrt π * (25 * Cχ ^ 4 * Real.exp 1 ^ 2) *
          (∫ y : ℝ, (1 + |y|) ^ (4 : ℝ) * Real.exp (-(y ^ 2))) * C_tail *
          (T₁ ^ 2 / (M : ℝ)) * (1 + Real.log M) ^ 3 := by ring
    _ ≤ Real.sqrt π * (25 * Cχ ^ 4 * Real.exp 1 ^ 2) *
          (∫ y : ℝ, (1 + |y|) ^ (4 : ℝ) * Real.exp (-(y ^ 2))) * C_tail *
          T₁ * (432 * (Real.log T₁) ^ 4) := by gcongr
    _ = _ := by ring

private lemma dyadic_pointwise_bound {C_res Cχ T₁ t : ℝ} {M : ℕ}
    (hC_res : 0 < C_res) (hCχ : 0 < Cχ)
    (hχ_bd : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖chiFactor z‖ ≤ Cχ * (1 + |z.im|) ^ (1 / 2 - z.re))
    (hT₁ : 2 ≤ T₁) (hM1 : 1 ≤ M) (ht_lo : T₁ ≤ |t|) (ht_hi : |t| ≤ 2 * T₁)
    (hdecomp : ∀ (M : ℕ), 1 ≤ M → ∀ t : ℝ, 2 ≤ |t| →
      let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
      ∃ R : ℂ, ‖R‖ ≤ C_res * Real.sqrt M * (1 + Real.log M + |t|) * Real.exp (-(t ^ 2)) ∧
        (riemannZeta s) ^ 2 =
          headDiv M s + (chiFactor s) ^ 2 * headDiv M (1 - s) - R +
          (1 / (2 * (π : ℂ))) *
            (∫ y : ℝ, headDiv M (s + (-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
              (M : ℂ) ^ ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
              Complex.exp (((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
              ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) +
          (1 / (2 * (π : ℂ))) *
            (∫ y : ℝ, tailDiv M (s + (1 : ℂ) + (y : ℂ) * I) *
              (M : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) *
              Complex.exp (((1 : ℂ) + (y : ℂ) * I) ^ 2) /
              ((1 : ℂ) + (y : ℂ) * I)) -
          (1 / (2 * (π : ℂ))) *
            (∫ y : ℝ, (chiFactor (s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
              headDiv M (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) *
              (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
              Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
              (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) -
          (1 / (2 * (π : ℂ))) *
            (∫ y : ℝ, (chiFactor (s + (-1 : ℂ) + (y : ℂ) * I)) ^ 2 *
              tailDiv M (1 - s - ((-1 : ℂ) + (y : ℂ) * I)) *
              (M : ℂ) ^ ((-1 : ℂ) + (y : ℂ) * I) *
              Complex.exp (((-1 : ℂ) + (y : ℂ) * I) ^ 2) /
              ((-1 : ℂ) + (y : ℂ) * I))) :
    ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4 ≤
      7 * (‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 +
        Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 +
        (C_res * Real.sqrt M * (1 + Real.log M + 2 * T₁) * Real.exp (-(T₁ ^ 2))) ^ 2 +
        ‖dyadicJ1 M t‖ ^ 2 + ‖dyadicJ2 M t‖ ^ 2 +
        (2 * ‖dyadicJ3a M T₁ t‖ ^ 2 + 2 * ‖dyadicJ3b M T₁ t‖ ^ 2) +
        ‖dyadicJ4 M t‖ ^ 2) := by
  have hlogM_nn : 0 ≤ 1 + Real.log M := by
    linarith [Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hM1)]
  obtain ⟨R, hR_bd, hEq⟩ := hdecomp M hM1 t (hT₁.trans ht_lo)
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have h1ms : 1 - s = (1 / 2 : ℂ) - (t : ℂ) * I := by dsimp only [s]; ring
  have hchi_s : ‖(chiFactor s) ^ 2‖ ≤ Cχ ^ 2 := by
    rw [norm_pow]
    have h := hχ_bd s (by simp [s]) (by simp [s]; norm_num)
    rw [show (1 / 2 : ℝ) - s.re = 0 by simp [s], Real.rpow_zero, mul_one] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hJ1_eq : dyadicJ1 M t = (1 / (2 * (π : ℂ))) *
      ∫ y : ℝ, headDiv M (s + (-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
        (M : ℂ) ^ ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
        Complex.exp (((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
        ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) := by
    dsimp only [dyadicJ1, s]; rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hJ2_eq : dyadicJ2 M t = (1 / (2 * (π : ℂ))) *
      ∫ y : ℝ, tailDiv M (s + (1 : ℂ) + (y : ℂ) * I) *
        (M : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) *
        Complex.exp (((1 : ℂ) + (y : ℂ) * I) ^ 2) / ((1 : ℂ) + (y : ℂ) * I) := by
    dsimp only [dyadicJ2, s]; rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hJ4_eq : dyadicJ4 M t = (1 / (2 * (π : ℂ))) *
      ∫ y : ℝ, (chiFactor (s + (-1 : ℂ) + (y : ℂ) * I)) ^ 2 *
        tailDiv M (1 - s - ((-1 : ℂ) + (y : ℂ) * I)) *
        (M : ℂ) ^ ((-1 : ℂ) + (y : ℂ) * I) *
        Complex.exp (((-1 : ℂ) + (y : ℂ) * I) ^ 2) / ((-1 : ℂ) + (y : ℂ) * I) := by
    dsimp only [dyadicJ4, s]; rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hJ3_eq : (1 / (2 * (π : ℂ))) *
      ∫ y : ℝ, (chiFactor (s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
        headDiv M (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) *
        (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
        Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
        (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) = dyadicJ3a M T₁ t + dyadicJ3b M T₁ t := by
    set B3 : ℝ → ℂ := fun y ↦
      ((1 / (2 * (π : ℂ))) * ((chiFactor (s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
        (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
        Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
        (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))) *
      headDiv M (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
    have hB3_int : Integrable B3 := by
      have hc : Continuous B3 :=
        ((continuous_K3_base hM1).comp (continuous_const.prodMk continuous_id)).mul
          ((differentiable_headDiv M).continuous.comp (by fun_prop))
      refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul
        (4 * Cχ ^ 2 * (M : ℝ) * Real.exp (1 / 16) * ((M : ℝ) * (1 + Real.log M)))).mono'
        hc.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
      set z : ℂ := s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I
      have hchi_le : ‖(chiFactor z) ^ 2‖ ≤ Cχ ^ 2 := by
        rw [norm_pow]
        have h := hχ_bd z (by simp [z, s]; norm_num) (by simp [z, s]; norm_num)
        rw [show (1 / 2 : ℝ) - z.re = -(1 / 4 : ℝ) by simp [z, s]] at h
        exact pow_le_pow_left₀ (norm_nonneg _) (h.trans (mul_le_of_le_one_right hCχ.le
          (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg z.im])
            (by norm_num)))) 2
      have hMw : ‖(M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ (M : ℝ) := by
        rw [norm_nat_cpow_eq hM1, show (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I).re = 1 / 4 by simp]
        exact (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hM1)
          (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
      have hexp : ‖Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2)‖ =
          Real.exp (1 / 16) * Real.exp (-1 * y ^ 2) := by
        have hre : ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2).re = 1 / 16 + -1 * y ^ 2 := by
          simp [sq, Complex.mul_re]; ring
        rw [Complex.norm_exp, hre, Real.exp_add]
      have hinv := inv_norm_quarter_add_I_le y
      have hhd : ‖headDiv M (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤
          (M : ℝ) * (1 + Real.log M) :=
        norm_headDiv_le_of_re_nonneg hM1 (by simp [s]; norm_num)
      dsimp only [B3]; rw [norm_mul, norm_mul]
      have hfac : ‖(1 : ℂ) / (2 * (π : ℂ))‖ *
          ‖(chiFactor z) ^ 2 * (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
            Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
            (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
          1 * (Cχ ^ 2 * (M : ℝ) * (Real.exp (1 / 16) * Real.exp (-1 * y ^ 2)) * 4) := by
        refine mul_le_mul norm_one_div_two_pi_le ?_ (norm_nonneg _) zero_le_one
        rw [norm_div, norm_mul, norm_mul, hexp, div_eq_mul_inv]
        gcongr
      calc ‖(1 : ℂ) / (2 * (π : ℂ))‖ *
            ‖(chiFactor z) ^ 2 * (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
              Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
              (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖ *
            ‖headDiv M (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))‖
          ≤ (1 * (Cχ ^ 2 * (M : ℝ) * (Real.exp (1 / 16) * Real.exp (-1 * y ^ 2)) * 4)) *
              ((M : ℝ) * (1 + Real.log M)) :=
            mul_le_mul hfac hhd (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hF3a : Integrable (fun y : ℝ ↦
        (if |y| ≤ T₁ / 2 then
          (1 / (2 * (π : ℂ))) * ((chiFactor (s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
            (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
            Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
            (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
        else 0) * headDiv M (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))) := by
      have hm : MeasurableSet {y : ℝ | |y| ≤ T₁ / 2} :=
        measurableSet_le continuous_abs.measurable measurable_const
      exact (hB3_int.indicator hm).congr (Eventually.of_forall fun y ↦ by
        simp only [Set.indicator, Set.mem_ofPred_eq, B3]; split_ifs <;> simp)
    have hF3b : Integrable (fun y : ℝ ↦
        (if T₁ / 2 < |y| then
          (1 / (2 * (π : ℂ))) * ((chiFactor (s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
            (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
            Complex.exp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
            (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
        else 0) * headDiv M (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))) := by
      have hm : MeasurableSet {y : ℝ | T₁ / 2 < |y|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      exact (hB3_int.indicator hm).congr (Eventually.of_forall fun y ↦ by
        simp only [Set.indicator, Set.mem_ofPred_eq, B3]; split_ifs <;> simp)
    dsimp only [dyadicJ3a, dyadicJ3b]; rw [← integral_add hF3a hF3b, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : |y| ≤ T₁ / 2
    · have hy' : ¬(T₁ / 2 < |y|) := not_lt.mpr hy
      simp only [hy, hy', ↓reduceIte, zero_mul, add_zero, s]; ring
    · have hy' : T₁ / 2 < |y| := not_le.mp hy
      simp only [hy, hy', ↓reduceIte, zero_mul, zero_add, s]; ring
  have h7 := norm_sum_seven_sq_le (headDiv M s) ((chiFactor s) ^ 2 * headDiv M (1 - s))
    (-R) (dyadicJ1 M t) (dyadicJ2 M t) (-(dyadicJ3a M T₁ t + dyadicJ3b M T₁ t)) (-dyadicJ4 M t)
  have heq_sum : (riemannZeta s) ^ 2 =
      headDiv M s + (chiFactor s) ^ 2 * headDiv M (1 - s) + (-R) +
      dyadicJ1 M t + dyadicJ2 M t + (-(dyadicJ3a M T₁ t + dyadicJ3b M T₁ t)) + (-dyadicJ4 M t) := by
    rw [hEq, ← hJ1_eq, ← hJ2_eq, hJ3_eq, ← hJ4_eq]; ring
  rw [show ‖riemannZeta s‖ ^ 4 = ‖(riemannZeta s) ^ 2‖ ^ 2 by rw [norm_pow]; ring, heq_sum]
  refine h7.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [norm_neg, norm_neg, norm_neg, h1ms, norm_mul, mul_pow]
  have hchi4 : ‖(chiFactor s) ^ 2‖ ^ 2 ≤ Cχ ^ 4 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hchi_s 2; nlinarith
  have hR2 : ‖R‖ ^ 2 ≤
      (C_res * Real.sqrt M * (1 + Real.log M + 2 * T₁) * Real.exp (-(T₁ ^ 2))) ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) (hR_bd.trans ?_) 2
    have hexp_le : Real.exp (-(t ^ 2)) ≤ Real.exp (-(T₁ ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : T₁ ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ (by linarith) ht_lo 2
      rw [sq_abs] at h1; linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      hexp_le (Real.exp_pos _).le (by positivity)
  have hJ3_sq : ‖dyadicJ3a M T₁ t + dyadicJ3b M T₁ t‖ ^ 2 ≤
      2 * ‖dyadicJ3a M T₁ t‖ ^ 2 + 2 * ‖dyadicJ3b M T₁ t‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (dyadicJ3a M T₁ t) (dyadicJ3b M T₁ t)) 2
    nlinarith [sq_nonneg (‖dyadicJ3a M T₁ t‖ - ‖dyadicJ3b M T₁ t‖)]
  have hterm2 : ‖chiFactor s ^ 2‖ ^ 2 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 ≤
      Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hchi4 (sq_nonneg _)
  linarith

/-! ### Section 3: Dyadic fourth-moment bound -/

private lemma exists_dyadic_fourth_moment_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (T₁ a b : ℝ), 2 ≤ T₁ → a ≤ b →
      (∀ t ∈ Set.Ioc a b, T₁ ≤ |t| ∧ |t| ≤ 2 * T₁) →
      ∫ t in a..b, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4 ≤
        C * T₁ * (Real.log T₁) ^ 4 := by
  obtain ⟨C_res, hC_res, hdecomp⟩ := exists_zeta_sq_decomposition
  obtain ⟨C_tail, hC_tail, htail_L2⟩ := exists_integral_norm_tailDiv_shift_sq_le
  obtain ⟨Cχ, hCχ, hχ_bd⟩ := exists_norm_chiFactor_le
  set I₀ : ℝ := ∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * Real.exp (-(y ^ 2))
  set I₄ : ℝ := ∫ y : ℝ, (1 + |y|) ^ (4 : ℝ) * Real.exp (-(y ^ 2))
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ ↦ by positivity
  have hI₄_nn : 0 ≤ I₄ := integral_nonneg fun _ ↦ by positivity
  set C₁ : ℝ := 77760
  set C₂ : ℝ := Cχ ^ 4 * 77760
  set C₃ : ℝ := 16384 * C_res ^ 2
  set C₄ : ℝ := Real.sqrt π * (16 * Real.exp (1 / 16) ^ 2) * I₀ * (120 * 432)
  set C₅ : ℝ := Real.sqrt π * (Real.exp 1) ^ 2 * I₀ * (4 * 432 * C_tail)
  set C₆a : ℝ := Real.sqrt π * (256 * Cχ ^ 4 * Real.exp (1 / 16) ^ 2) * I₀ * (120 * 432)
  set C₆b : ℝ := 64 * (4 * Cχ ^ 2 * Real.exp (1 / 16) * 192 * 128 * Real.sqrt (2 * π)) ^ 2
  set C₇ : ℝ := Real.sqrt π * (25 * Cχ ^ 4 * Real.exp 1 ^ 2) * I₄ * (432 * C_tail)
  set C_all : ℝ := 7 * (C₁ + C₂ + C₃ + C₄ + C₅ + 2 * C₆a + 2 * C₆b + C₇)
  refine ⟨C_all, by positivity, fun T₁ a b hT₁ hab hshell ↦ ?_⟩
  set M : ℕ := ⌈2 * T₁⌉₊
  have hT₁_le_M : 2 * T₁ ≤ (M : ℝ) := Nat.le_ceil _
  have hM_le_T₁ : (M : ℝ) ≤ 4 * T₁ := by
    have h1 := (Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 2 * T₁)).le; linarith
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ M := by linarith
    exact_mod_cast this
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hlogT₁_ge : 1 / 2 ≤ Real.log T₁ := by
    have h1 : Real.log 2 ≤ Real.log T₁ := Real.log_le_log (by norm_num) hT₁
    linarith [Real.log_two_gt_d9]
  have h1_le_log4 : 1 ≤ 16 * (Real.log T₁) ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num) hlogT₁_ge 4; norm_num at h; linarith
  have hlogM_le : 1 + Real.log M ≤ 6 * Real.log T₁ := by
    have h1 : Real.log M ≤ Real.log (4 * T₁) := Real.log_le_log hM_pos hM_le_T₁
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have h4 : Real.log 4 ≤ 2 * Real.log T₁ := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [this]; linarith [Real.log_le_log (by norm_num) hT₁]
    linarith
  have hlogM_nn : 0 ≤ 1 + Real.log M := by
    linarith [Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hM1)]
  have hlogM_le_pow4 : (1 + Real.log M) ^ 4 ≤ 1296 * (Real.log T₁) ^ 4 := by
    have h := pow_le_pow_left₀ hlogM_nn hlogM_le 4; nlinarith
  have hlogM_le_pow3 : (1 + Real.log M) ^ 3 ≤ 432 * (Real.log T₁) ^ 4 := by
    have h1 : (1 + Real.log M) ^ 3 ≤ (6 * Real.log T₁) ^ 3 :=
      pow_le_pow_left₀ hlogM_nn hlogM_le 3
    have h2 : (6 * Real.log T₁) ^ 3 = 216 * (Real.log T₁) ^ 3 := by ring
    nlinarith [sq_nonneg (Real.log T₁)]
  set T₂ : ℝ := 2 * T₁
  have hsub_T₂ : Set.Ioc a b ⊆ Set.Icc (-T₂) T₂ := fun t ht ↦ abs_le.mp (hshell t ht).2
  have hlen_ab : b - a ≤ 4 * T₁ := by
    by_cases hlt : a < b
    · have hb_mem : b ∈ Set.Ioc a b := ⟨hlt, le_rfl⟩
      have ha_le : -T₂ ≤ a := by
        by_contra h; push Not at h
        have hmem : (a + min b (-T₂)) / 2 ∈ Set.Ioc a b := by
          constructor
          · have : a < min b (-T₂) := lt_min hlt h; linarith
          · linarith [min_le_left b (-T₂)]
        have hbad := (abs_le.mp (hshell _ hmem).2).1
        have : (a + min b (-T₂)) / 2 < -T₂ := by linarith [min_le_right b (-T₂)]
        linarith
      have hb_le : b ≤ T₂ := (abs_le.mp (hshell b hb_mem).2).2
      dsimp only [T₂] at ha_le hb_le; linarith
    · linarith
  have hI1 : IntegrableOn (fun t : ℝ ↦ ‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2)
      (Set.Ioc a b) :=
    ((((differentiable_headDiv M).continuous.comp (by fun_prop)).norm.pow 2).continuousOn
      ).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hB1 : ∫ t in Set.Ioc a b, ‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      C₁ * T₁ * (Real.log T₁) ^ 4 := by
    have hc1 : Continuous (fun t : ℝ ↦ ‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) :=
      ((differentiable_headDiv M).continuous.comp (by fun_prop)).norm.pow 2
    have h1 := setIntegral_Ioc_le_interval_symm (by dsimp only [T₂]; linarith) hsub_T₂ hc1
      (fun _ ↦ sq_nonneg _)
    have h2 := integral_norm_headDiv_shift_sq_le M (1 / 2) 1 0 T₂ (by norm_num)
      (by dsimp only [T₂]; linarith)
    simp only [one_mul, add_zero, show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; rfl,
      show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    have hTM : T₂ + (M : ℝ) ≤ 6 * T₁ := by dsimp only [T₂]; linarith
    refine h1.trans (h2.trans ?_)
    calc 10 * (T₂ + (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) ^ 2 / (n : ℝ)
        ≤ 10 * (6 * T₁) * (1 + Real.log M) ^ 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hTM (by norm_num)) (sum_divCount_sq_div_le M hM1)
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ ≤ 60 * T₁ * (1296 * (Real.log T₁) ^ 4) := by
          have : 10 * (6 * T₁) = 60 * T₁ := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left hlogM_le_pow4 (by positivity)
      _ = C₁ * T₁ * (Real.log T₁) ^ 4 := by dsimp only [C₁]; ring
  have hI2 : IntegrableOn (fun t : ℝ ↦ Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2)
      (Set.Ioc a b) :=
    ((continuous_const.mul
      (((differentiable_headDiv M).continuous.comp (by fun_prop)).norm.pow 2)).continuousOn
      ).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hB2 : ∫ t in Set.Ioc a b, Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 ≤
      C₂ * T₁ * (Real.log T₁) ^ 4 := by
    rw [integral_const_mul]
    have hc2 : Continuous (fun t : ℝ ↦ ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2) :=
      ((differentiable_headDiv M).continuous.comp (by fun_prop)).norm.pow 2
    have h1 := setIntegral_Ioc_le_interval_symm (by dsimp only [T₂]; linarith) hsub_T₂ hc2
      (fun _ ↦ sq_nonneg _)
    have h2 := integral_norm_headDiv_shift_sq_le M (1 / 2) (-1) 0 T₂ (by norm_num)
      (by dsimp only [T₂]; linarith)
    have heq2 : ∀ t : ℝ, ((1 / 2 : ℝ) : ℂ) + (((-1 : ℝ) * (t + 0) : ℝ) : ℂ) * I =
        (1 / 2 : ℂ) - (t : ℂ) * I := fun t ↦ by push_cast; ring
    simp_rw [heq2, show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    have hTM : T₂ + (M : ℝ) ≤ 6 * T₁ := by dsimp only [T₂]; linarith
    have h2' : ∫ t in Set.Ioc a b, ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 ≤
        77760 * T₁ * (Real.log T₁) ^ 4 := by
      refine h1.trans (h2.trans ?_)
      calc 10 * (T₂ + (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) ^ 2 / (n : ℝ)
          ≤ 10 * (6 * T₁) * (1 + Real.log M) ^ 4 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hTM (by norm_num))
              (sum_divCount_sq_div_le M hM1) (Finset.sum_nonneg fun _ _ ↦ by positivity)
              (by positivity)
        _ ≤ 60 * T₁ * (1296 * (Real.log T₁) ^ 4) := by
            have : 10 * (6 * T₁) = 60 * T₁ := by ring
            rw [this]; exact mul_le_mul_of_nonneg_left hlogM_le_pow4 (by positivity)
        _ = 77760 * T₁ * (Real.log T₁) ^ 4 := by ring
    calc Cχ ^ 4 * ∫ t in Set.Ioc a b, ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2
        ≤ Cχ ^ 4 * (77760 * T₁ * (Real.log T₁) ^ 4) :=
          mul_le_mul_of_nonneg_left h2' (by positivity)
      _ = C₂ * T₁ * (Real.log T₁) ^ 4 := by dsimp only [C₂]; ring
  set R_val : ℝ := C_res * Real.sqrt M * (1 + Real.log M + 2 * T₁) * Real.exp (-(T₁ ^ 2))
  have hI3 : IntegrableOn (fun _ : ℝ ↦ R_val ^ 2) (Set.Ioc a b) := integrableOn_const (by simp)
  have hB3 : ∫ _t in Set.Ioc a b, R_val ^ 2 ≤ C₃ * T₁ * (Real.log T₁) ^ 4 := by
    have hR_le : R_val ≤ 16 * C_res := by
      have hsqM : Real.sqrt M ≤ 2 * T₁ := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
      have hlogT : Real.log T₁ ≤ T₁ := by
        have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < T₁); linarith
      have hsum : 1 + Real.log M + 2 * T₁ ≤ 8 * T₁ := by linarith
      have hexp : T₁ ^ 2 * Real.exp (-(T₁ ^ 2)) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        linarith [Real.add_one_le_exp (T₁ ^ 2)]
      dsimp only [R_val]
      calc C_res * Real.sqrt M * (1 + Real.log M + 2 * T₁) * Real.exp (-(T₁ ^ 2))
          ≤ C_res * (2 * T₁) * (8 * T₁) * Real.exp (-(T₁ ^ 2)) := by
            have h1 : Real.sqrt M * (1 + Real.log M + 2 * T₁) ≤ (2 * T₁) * (8 * T₁) :=
              mul_le_mul hsqM hsum (by linarith) (by positivity)
            calc C_res * Real.sqrt M * (1 + Real.log M + 2 * T₁) * Real.exp (-(T₁ ^ 2))
                = C_res * (Real.sqrt M * (1 + Real.log M + 2 * T₁)) * Real.exp (-(T₁ ^ 2)) := by
                  ring
              _ ≤ C_res * ((2 * T₁) * (8 * T₁)) * Real.exp (-(T₁ ^ 2)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC_res.le)
                    (Real.exp_pos _).le
              _ = _ := by ring
        _ = 16 * C_res * (T₁ ^ 2 * Real.exp (-(T₁ ^ 2))) := by ring
        _ ≤ 16 * C_res * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = 16 * C_res := mul_one _
    have hR2_le : R_val ^ 2 ≤ (16 * C_res) ^ 2 :=
      pow_le_pow_left₀ (by dsimp only [R_val]; positivity) hR_le 2
    rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const, smul_eq_mul]
    calc (b - a) * R_val ^ 2 ≤ (4 * T₁) * (16 * C_res) ^ 2 :=
          mul_le_mul hlen_ab hR2_le (sq_nonneg _) (by positivity)
      _ = 1024 * C_res ^ 2 * T₁ * 1 := by ring
      _ ≤ 1024 * C_res ^ 2 * T₁ * (16 * (Real.log T₁) ^ 4) :=
          mul_le_mul_of_nonneg_left h1_le_log4 (by positivity)
      _ = C₃ * T₁ * (Real.log T₁) ^ 4 := by dsimp only [C₃]; ring
  have hB4 := dyadic_J1_L2_le hT₁ hM1 hM_le_T₁ hsub_T₂ hlogM_le_pow3
  have hB5 := dyadic_J2_L2_le hC_tail htail_L2 hT₁ hM1 hT₁_le_M hM_le_T₁ hsub_T₂ hlogM_le_pow3
  have hB6a := dyadic_J3a_L2_le hCχ hχ_bd hT₁ hM1 hM_le_T₁ hshell hlogM_le_pow3
  have hB6b := dyadic_J3b_L2_le hCχ hχ_bd hT₁ hab hlen_ab hM1 hM_le_T₁ hlogM_le h1_le_log4
  have hB7 := dyadic_J4_L2_le hC_tail hCχ htail_L2 hχ_bd hT₁ hM1 hT₁_le_M hshell hlogM_le_pow3
  have hζ_intOn : IntegrableOn (fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4)
      (Set.Ioc a b) := by
    have hcont : Continuous (fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4) :=
      ((continuous_iff_continuousAt.mpr fun t ↦ by
        have hne : (1 / 2 : ℂ) + (t : ℂ) * I ≠ 1 := fun h0 ↦ by
          have := congrArg Complex.re h0; simp at this
        exact ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * I)
          (differentiableAt_riemannZeta hne).continuousAt (by fun_prop)).norm).pow 4
    exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hI6 : IntegrableOn (fun t : ℝ ↦ 2 * ‖dyadicJ3a M T₁ t‖ ^ 2 + 2 * ‖dyadicJ3b M T₁ t‖ ^ 2)
      (Set.Ioc a b) :=
    (hB6a.1.const_mul 2).add (hB6b.1.const_mul 2)
  have hS12 : IntegrableOn (fun t : ℝ ↦
      ‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 +
        Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2) (Set.Ioc a b) := hI1.add hI2
  have hS13 : IntegrableOn (fun t : ℝ ↦
      ‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 +
        Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 + R_val ^ 2) (Set.Ioc a b) :=
    hS12.add hI3
  have hS14 : IntegrableOn (fun t : ℝ ↦
      ‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 +
        Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 + R_val ^ 2 +
        ‖dyadicJ1 M t‖ ^ 2) (Set.Ioc a b) := hS13.add hB4.1
  have hS15 : IntegrableOn (fun t : ℝ ↦
      ‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 +
        Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 + R_val ^ 2 +
        ‖dyadicJ1 M t‖ ^ 2 + ‖dyadicJ2 M t‖ ^ 2) (Set.Ioc a b) := hS14.add hB5.1
  have hS16 : IntegrableOn (fun t : ℝ ↦
      ‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 +
        Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 + R_val ^ 2 +
        ‖dyadicJ1 M t‖ ^ 2 + ‖dyadicJ2 M t‖ ^ 2 +
        (2 * ‖dyadicJ3a M T₁ t‖ ^ 2 + 2 * ‖dyadicJ3b M T₁ t‖ ^ 2)) (Set.Ioc a b) := hS15.add hI6
  have hsum_intOn : IntegrableOn (fun t : ℝ ↦
      7 * (‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 +
        Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 +
        R_val ^ 2 + ‖dyadicJ1 M t‖ ^ 2 + ‖dyadicJ2 M t‖ ^ 2 +
        (2 * ‖dyadicJ3a M T₁ t‖ ^ 2 + 2 * ‖dyadicJ3b M T₁ t‖ ^ 2) +
        ‖dyadicJ4 M t‖ ^ 2)) (Set.Ioc a b) := (hS16.add hB7.1).const_mul 7
  rw [intervalIntegral.integral_of_le hab]
  calc ∫ t in Set.Ioc a b, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4
      ≤ ∫ t in Set.Ioc a b,
          7 * (‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 +
            Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 +
            R_val ^ 2 + ‖dyadicJ1 M t‖ ^ 2 + ‖dyadicJ2 M t‖ ^ 2 +
            (2 * ‖dyadicJ3a M T₁ t‖ ^ 2 + 2 * ‖dyadicJ3b M T₁ t‖ ^ 2) +
            ‖dyadicJ4 M t‖ ^ 2) :=
        integral_mono_ae hζ_intOn hsum_intOn
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
            dyadic_pointwise_bound hC_res hCχ hχ_bd hT₁ hM1 (hshell t ht).1 (hshell t ht).2 hdecomp)
    _ = 7 * ((∫ t in Set.Ioc a b, ‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) +
          (∫ t in Set.Ioc a b, Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2) +
          (∫ _t in Set.Ioc a b, R_val ^ 2) +
          (∫ t in Set.Ioc a b, ‖dyadicJ1 M t‖ ^ 2) +
          (∫ t in Set.Ioc a b, ‖dyadicJ2 M t‖ ^ 2) +
          (2 * (∫ t in Set.Ioc a b, ‖dyadicJ3a M T₁ t‖ ^ 2) +
            2 * (∫ t in Set.Ioc a b, ‖dyadicJ3b M T₁ t‖ ^ 2)) +
          (∫ t in Set.Ioc a b, ‖dyadicJ4 M t‖ ^ 2)) := by
        rw [integral_const_mul, integral_add hS16 hB7.1, integral_add hS15 hI6,
          integral_add hS14 hB5.1, integral_add hS13 hB4.1, integral_add hS12 hI3,
          integral_add hI1 hI2, integral_add (hB6a.1.const_mul 2) (hB6b.1.const_mul 2),
          integral_const_mul, integral_const_mul, integral_const_mul]
    _ ≤ 7 * (C₁ * T₁ * (Real.log T₁) ^ 4 + C₂ * T₁ * (Real.log T₁) ^ 4 +
          C₃ * T₁ * (Real.log T₁) ^ 4 + C₄ * T₁ * (Real.log T₁) ^ 4 +
          C₅ * T₁ * (Real.log T₁) ^ 4 +
          (2 * (C₆a * T₁ * (Real.log T₁) ^ 4) + 2 * (C₆b * T₁ * (Real.log T₁) ^ 4)) +
          C₇ * T₁ * (Real.log T₁) ^ 4) := by
        have h4 : ∫ t in Set.Ioc a b, ‖dyadicJ1 M t‖ ^ 2 ≤ C₄ * T₁ * (Real.log T₁) ^ 4 := hB4.2
        have h5 : ∫ t in Set.Ioc a b, ‖dyadicJ2 M t‖ ^ 2 ≤ C₅ * T₁ * (Real.log T₁) ^ 4 := hB5.2
        have h6a : ∫ t in Set.Ioc a b, ‖dyadicJ3a M T₁ t‖ ^ 2 ≤
            C₆a * T₁ * (Real.log T₁) ^ 4 := hB6a.2
        have h6b : ∫ t in Set.Ioc a b, ‖dyadicJ3b M T₁ t‖ ^ 2 ≤
            C₆b * T₁ * (Real.log T₁) ^ 4 := hB6b.2
        have h7 : ∫ t in Set.Ioc a b, ‖dyadicJ4 M t‖ ^ 2 ≤ C₇ * T₁ * (Real.log T₁) ^ 4 := hB7.2
        linarith
    _ = C_all * T₁ * (Real.log T₁) ^ 4 := by dsimp only [C_all]; ring

/-! ### Section 4: Assembly of Ingham's fourth-moment bound on `[-T, T]` -/

/-- **Ingham's fourth-moment upper bound** on the critical line: there exists an absolute
constant `C > 0` such that for every `T ≥ 2`,
`∫ t in (-T)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4 ≤ C * T * (Real.log T) ^ 4`. -/
theorem exists_integral_norm_riemannZeta_pow_four_le :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      ∫ t in (-T)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4 ≤
        C * T * (Real.log T) ^ 4 := by
  obtain ⟨Cd, hCd, hdy⟩ := exists_dyadic_fourth_moment_le
  set f : ℝ → ℝ := fun t ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4
  have hf_cont : Continuous f :=
    ((continuous_iff_continuousAt.mpr fun t ↦ by
      have hne : (1 / 2 : ℂ) + (t : ℂ) * I ≠ 1 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this
      exact ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * I)
        (differentiableAt_riemannZeta hne).continuousAt (by fun_prop)).norm).pow 4
  have hf_nn : ∀ t : ℝ, 0 ≤ f t := fun _ ↦ by dsimp only [f]; positivity
  set M₀ : ℝ := ∫ t in (-2 : ℝ)..2, f t
  have hM₀_nn : 0 ≤ M₀ := intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ hf_nn t
  refine ⟨8 * (M₀ + 1) + 8 * Cd, by positivity, fun T hT ↦ ?_⟩
  have hlogT_ge : 1 / 2 ≤ Real.log T := by
    have h1 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    linarith [Real.log_two_gt_d9]
  have h1_le_log4 : 1 ≤ 16 * (Real.log T) ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num) hlogT_ge 4; norm_num at h; linarith
  set K : ℕ := Nat.log 2 ⌊T⌋₊
  have hfloor : 2 ≤ ⌊T⌋₊ := Nat.le_floor (by exact_mod_cast hT)
  have hK1 : 1 ≤ K := by
    have : 1 = Nat.log 2 2 := by decide
    rw [this]; exact Nat.log_mono_right hfloor
  have h2K_le : (2 : ℝ) ^ K ≤ T := by
    have h1 : 2 ^ K ≤ ⌊T⌋₊ := Nat.pow_log_le_self 2 (by omega)
    have h2 : ((2 ^ K : ℕ) : ℝ) ≤ T := (Nat.cast_le.mpr h1).trans (Nat.floor_le (by linarith))
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2
  have hT_lt : T < (2 : ℝ) ^ (K + 1) := by
    have h1 : ⌊T⌋₊ < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) ⌊T⌋₊
    have h2 : (⌊T⌋₊ : ℝ) + 1 ≤ ((2 ^ (K + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 := Nat.lt_floor_add_one T
    push_cast at h2; linarith
  have hsplit : ∫ t in (-T)..T, f t ≤
      M₀ + (∫ t in (2 : ℝ)..((2 : ℝ) ^ (K + 1)), f t) +
        (∫ t in (-((2 : ℝ) ^ (K + 1)))..(-2 : ℝ), f t) := by
    have hle1 : ∫ t in (-T)..T, f t ≤ ∫ t in (-((2 : ℝ) ^ (K + 1)))..((2 : ℝ) ^ (K + 1)), f t := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (K + 1) := by positivity
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_set
        (hf_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (Eventually.of_forall hf_nn)
        (Eventually.of_forall fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (-((2 : ℝ) ^ (K + 1))) (-2) (μ := volume))
      (hf_cont.intervalIntegrable (-2) 2 (μ := volume))
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (-((2 : ℝ) ^ (K + 1))) 2 (μ := volume))
      (hf_cont.intervalIntegrable 2 ((2 : ℝ) ^ (K + 1)) (μ := volume))
    linarith
  have hpos_sum : ∀ n : ℕ, 1 ≤ n →
      ∫ t in (2 : ℝ)..((2 : ℝ) ^ n), f t =
        ∑ j ∈ Finset.Ico 1 n, ∫ t in ((2 : ℝ) ^ j)..((2 : ℝ) ^ (j + 1)), f t := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, ← ih]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
  have hneg_sum : ∀ n : ℕ, 1 ≤ n →
      ∫ t in (-((2 : ℝ) ^ n))..(-2 : ℝ), f t =
        ∑ j ∈ Finset.Ico 1 n, ∫ t in (-((2 : ℝ) ^ (j + 1)))..(-((2 : ℝ) ^ j)), f t := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, ← ih]
      rw [add_comm (∫ t in (-((2 : ℝ) ^ k))..(-2 : ℝ), f t)]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
  have hgeom_sum : ∑ j ∈ Finset.Ico 1 (K + 1), (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ K := by
    have hsub : ∑ j ∈ Finset.Ico 1 (K + 1), (2 : ℝ) ^ j ≤
        ∑ j ∈ Finset.range (K + 1), (2 : ℝ) ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) fun _ _ _ ↦ by positivity
    have hval : ∑ j ∈ Finset.range (K + 1), (2 : ℝ) ^ j = (2 : ℝ) ^ (K + 1) - 1 := by
      have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (K + 1); norm_num at this; exact this
    rw [hval, pow_succ] at hsub; linarith
  have hpos_bd : ∫ t in (2 : ℝ)..((2 : ℝ) ^ (K + 1)), f t ≤ 2 * Cd * T * (Real.log T) ^ 4 := by
    rw [hpos_sum (K + 1) (by omega)]
    calc ∑ j ∈ Finset.Ico 1 (K + 1), ∫ t in ((2 : ℝ) ^ j)..((2 : ℝ) ^ (j + 1)), f t
        ≤ ∑ j ∈ Finset.Ico 1 (K + 1), Cd * (2 : ℝ) ^ j * (Real.log T) ^ 4 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
          have hjK : j ≤ K := by have := (Finset.mem_Ico.mp hj).2; omega
          have h2j_ge : (2 : ℝ) ≤ (2 : ℝ) ^ j := by
            have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj1; simpa using h
          have h2j_le : (2 : ℝ) ^ j ≤ T :=
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjK).trans h2K_le
          have hdy_j := hdy ((2 : ℝ) ^ j) ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)) h2j_ge
            (by rw [pow_succ]; linarith) (fun t ht ↦ by
              have ht1 : (2 : ℝ) ^ j ≤ t := ht.1.le
              have ht2 : t ≤ 2 * (2 : ℝ) ^ j := by rw [pow_succ] at ht; linarith [ht.2]
              rw [abs_of_nonneg (by linarith)]; exact ⟨ht1, ht2⟩)
          have hlog_j : Real.log ((2 : ℝ) ^ j) ≤ Real.log T :=
            Real.log_le_log (by positivity) h2j_le
          have hlog_nn : 0 ≤ Real.log ((2 : ℝ) ^ j) := Real.log_nonneg (by linarith)
          exact hdy_j.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hlog_nn hlog_j 4) (by positivity))
      _ = Cd * (Real.log T) ^ 4 * ∑ j ∈ Finset.Ico 1 (K + 1), (2 : ℝ) ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ Cd * (Real.log T) ^ 4 * (2 * (2 : ℝ) ^ K) :=
          mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
      _ ≤ Cd * (Real.log T) ^ 4 * (2 * T) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * Cd * T * (Real.log T) ^ 4 := by ring
  have hneg_bd : ∫ t in (-((2 : ℝ) ^ (K + 1)))..(-2 : ℝ), f t ≤ 2 * Cd * T * (Real.log T) ^ 4 := by
    rw [hneg_sum (K + 1) (by omega)]
    calc ∑ j ∈ Finset.Ico 1 (K + 1), ∫ t in (-((2 : ℝ) ^ (j + 1)))..(-((2 : ℝ) ^ j)), f t
        ≤ ∑ j ∈ Finset.Ico 1 (K + 1), Cd * (2 : ℝ) ^ j * (Real.log T) ^ 4 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
          have hjK : j ≤ K := by have := (Finset.mem_Ico.mp hj).2; omega
          have h2j_ge : (2 : ℝ) ≤ (2 : ℝ) ^ j := by
            have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj1; simpa using h
          have h2j_le : (2 : ℝ) ^ j ≤ T :=
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjK).trans h2K_le
          have hdy_j := hdy ((2 : ℝ) ^ j) (-((2 : ℝ) ^ (j + 1))) (-((2 : ℝ) ^ j)) h2j_ge
            (by rw [pow_succ]; linarith) (fun t ht ↦ by
              have ht1 : -(2 * (2 : ℝ) ^ j) ≤ t := by rw [pow_succ] at ht; linarith [ht.1]
              have ht2 : t ≤ -((2 : ℝ) ^ j) := ht.2
              rw [abs_of_nonpos (by linarith)]; exact ⟨by linarith, by linarith⟩)
          have hlog_j : Real.log ((2 : ℝ) ^ j) ≤ Real.log T :=
            Real.log_le_log (by positivity) h2j_le
          have hlog_nn : 0 ≤ Real.log ((2 : ℝ) ^ j) := Real.log_nonneg (by linarith)
          exact hdy_j.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hlog_nn hlog_j 4) (by positivity))
      _ = Cd * (Real.log T) ^ 4 * ∑ j ∈ Finset.Ico 1 (K + 1), (2 : ℝ) ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ Cd * (Real.log T) ^ 4 * (2 * (2 : ℝ) ^ K) :=
          mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
      _ ≤ Cd * (Real.log T) ^ 4 * (2 * T) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * Cd * T * (Real.log T) ^ 4 := by ring
  have hM0_bd : M₀ ≤ 8 * (M₀ + 1) * T * (Real.log T) ^ 4 := by
    calc M₀ = M₀ * 1 := (mul_one M₀).symm
      _ ≤ (M₀ + 1) * (16 * (Real.log T) ^ 4) :=
          mul_le_mul (by linarith) h1_le_log4 zero_le_one (by linarith)
      _ = 8 * (M₀ + 1) * 2 * (Real.log T) ^ 4 := by ring
      _ ≤ 8 * (M₀ + 1) * T * (Real.log T) ^ 4 := by gcongr
  calc ∫ t in (-T)..T, f t
      ≤ M₀ + (∫ t in (2 : ℝ)..((2 : ℝ) ^ (K + 1)), f t) +
          (∫ t in (-((2 : ℝ) ^ (K + 1)))..(-2 : ℝ), f t) := hsplit
    _ ≤ 8 * (M₀ + 1) * T * (Real.log T) ^ 4 + 2 * Cd * T * (Real.log T) ^ 4 +
          2 * Cd * T * (Real.log T) ^ 4 := by linarith
    _ ≤ (8 * (M₀ + 1) + 8 * Cd) * T * (Real.log T) ^ 4 := by
        have hnn : 0 ≤ Cd * T * (Real.log T) ^ 4 := by positivity
        linarith

end RiemannZeta
