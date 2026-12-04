module

public import PaperLib.Analysis.Polynomial.ShiftedCircle

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Shifted-Circle Subarc Bounds for Littlewood-Type Polynomials via Mahler Measure

This module proves an unconditional lower bound of Borwein--Erdélyi (1997),
De--O'Donnell--Servedio (2017), and Nazarov--Peres (2017) on the supremum norm
`Polynomial.shiftedCircleSupNorm` over an internally tangent shifted circle
$\partial B(p; 1 - p) \subset \mathbb{C}$ ($0 < p < 1$):
1. The hyperbolic disk automorphism `Complex.mobiusDisk`, its unit-circle preservation, chord
   distortion estimates near $1$, and the shifted-circle chord identity
   `Complex.norm_real_add_mul_sq`.
2. The homogenized Möbius pullback `Polynomial.homogenizedMobiusPoly`, its Mahler-measure lower
   bound from the constant term, and the unit-circle modulus-ratio formula after multiplying by
   $(X - 1)^2$.
3. The explicit exponent constant `Polynomial.shiftedCircleArcConst`
   ($C_p = \frac{32(1 + \log(8 / p))}{(1 - p)^2} > 0$) and the $\exp(- C_p n^{1/3})$ lower bound on
   `F.shiftedCircleSupNorm p (1 - p)` both for general bounded-coefficient complex polynomials with
   `1 ≤ ‖F.trailingCoeff‖` and for nonzero integer polynomials `F : ℤ[X]` with `|F.coeff j| ≤ 1`.
4. Positive benchmarks on $1$ and $X^n - 1$, together with sharpness witnesses on $X^{m + 1} - X^m$
   (ruling out sparsity-only bounds without a degree bound) and $(1 - X / p)^n$ (ruling out
   omission of the coefficient bound $|a_j| \le 1$).

## Main declarations

- `Complex.mobiusDisk`, `Complex.mobiusDisk_def`, `Complex.mobiusDisk_zero`,
  `Complex.mobiusDisk_apply_zero`, `Complex.norm_one_sub_real_mul_ge`,
  `Complex.norm_one_sub_real_mul_le`, `Complex.norm_mobiusDisk`,
  `Complex.norm_sub_one_le_norm_mobiusDisk_sub_one`, `Complex.norm_mobiusDisk_sub_one_le`,
  `Complex.norm_real_add_mul_sq`.
- `Polynomial.shiftedCircleArcConst`, `Polynomial.shiftedCircleArcConst_def`,
  `Polynomial.shiftedCircleArcConst_pos`.
- `Polynomial.homogenizedMobiusPoly`, `Polynomial.homogenizedMobiusPoly_def`,
  `Polynomial.eval_zero_homogenizedMobiusPoly`,
  `Polynomial.norm_coeff_zero_le_mahlerMeasure_homogenizedMobiusPoly`,
  `Polynomial.mahlerMeasure_one_sub_C_mul_X_pow`,
  `Polynomial.norm_eval_X_sub_one_sq_mul_homogenizedMobiusPoly_div`.
- `Polynomial.exp_neg_mul_rpow_le_shiftedCircleSupNorm`,
  `Polynomial.exp_neg_mul_rpow_le_shiftedCircleSupNorm_of_natDegree_le`,
  `Polynomial.exp_neg_mul_rpow_le_shiftedCircleSupNorm_map_intCast`,
  `Polynomial.exists_pos_exp_neg_mul_rpow_le_shiftedCircleSupNorm`.
- `Polynomial.exp_neg_mul_rpow_lt_shiftedCircleSupNorm_one`,
  `Polynomial.two_mul_min_le_shiftedCircleSupNorm_X_pow_sub_one`,
  `Polynomial.shiftedCircleSupNorm_X_pow_succ_sub_X_pow_le`,
  `Polynomial.shiftedCircleSupNorm_one_sub_div_mul_X_pow_eq`,
  `Polynomial.shiftedCircleSupNorm_one_sub_three_halves_X_pow_eq`.
-/

@[expose] public section

noncomputable section

open scoped Polynomial Real

/-! ### Disk Automorphism Distortion and Shifted-Circle Chord Identity -/

namespace Complex

/-- Real-axis hyperbolic automorphism $u_\gamma(\zeta) = \frac{\zeta - \gamma}{1 - \gamma \zeta}$
of the complex unit disk for $\gamma \in \mathbb{R}$. -/
def mobiusDisk (γ : ℝ) (ζ : ℂ) : ℂ :=
  (ζ - (γ : ℂ)) / (1 - (γ : ℂ) * ζ)

/-- Unfolding equation for `Complex.mobiusDisk`. -/
theorem mobiusDisk_def (γ : ℝ) (ζ : ℂ) :
    mobiusDisk γ ζ = (ζ - (γ : ℂ)) / (1 - (γ : ℂ) * ζ) := rfl

@[simp, grind =]
theorem mobiusDisk_zero (ζ : ℂ) : mobiusDisk 0 ζ = ζ := by
  simp [mobiusDisk_def]

@[simp, grind =]
theorem mobiusDisk_apply_zero (γ : ℝ) : mobiusDisk γ 0 = -(γ : ℂ) := by
  simp [mobiusDisk_def]

/-- Lower bound $1 - |\gamma| \le |1 - \gamma \zeta|$ on the unit circle $|\zeta| = 1$. -/
theorem norm_one_sub_real_mul_ge (γ : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    1 - |γ| ≤ ‖1 - (γ : ℂ) * ζ‖ := by
  have h := norm_sub_norm_le (1 : ℂ) ((γ : ℂ) * ζ)
  simpa [norm_mul, Complex.norm_real, hζ] using h

/-- Upper bound $|1 - \gamma \zeta| \le 1 + |\gamma|$ on the unit circle $|\zeta| = 1$. -/
theorem norm_one_sub_real_mul_le (γ : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖1 - (γ : ℂ) * ζ‖ ≤ 1 + |γ| := by
  have h := norm_sub_le (1 : ℂ) ((γ : ℂ) * ζ)
  simpa [norm_mul, Complex.norm_real, hζ] using h

/-- When $|\gamma| < 1$, `Complex.mobiusDisk γ` maps the unit circle `‖ζ‖ = 1` into itself. -/
@[simp, grind =]
theorem norm_mobiusDisk {γ : ℝ} {ζ : ℂ} (hγ : |γ| < 1) (hζ : ‖ζ‖ = 1) :
    ‖mobiusDisk γ ζ‖ = 1 := by
  have hpos : 0 < ‖1 - (γ : ℂ) * ζ‖ :=
    lt_of_lt_of_le (sub_pos.mpr hγ) (norm_one_sub_real_mul_ge γ hζ)
  have hζ_sq : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
    have h := congrArg (· ^ 2) hζ
    simpa [Complex.sq_norm, Complex.normSq_apply] using h
  have hsq_eq : ‖ζ - (γ : ℂ)‖ ^ 2 = ‖1 - (γ : ℂ) * ζ‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im,
      one_re, one_im, mul_re, mul_im]
    linear_combination (1 - γ ^ 2) * hζ_sq
  have hnorm_eq : ‖ζ - (γ : ℂ)‖ = ‖1 - (γ : ℂ) * ζ‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_eq
  rw [mobiusDisk_def, norm_div, hnorm_eq, div_self hpos.ne']

private lemma mobiusDisk_sub_one {γ : ℝ} {ζ : ℂ} (hne : 1 - (γ : ℂ) * ζ ≠ 0) :
    mobiusDisk γ ζ - 1 = (1 + (γ : ℂ)) * (ζ - 1) / (1 - (γ : ℂ) * ζ) := by
  rw [mobiusDisk_def, div_sub_one hne]
  congr 1
  ring

/-- For $0 \le \gamma < 1$ and $|\zeta| = 1$, the automorphism `mobiusDisk γ` expands chords to
$1$: $|\zeta - 1| \le |u_\gamma(\zeta) - 1|$. -/
theorem norm_sub_one_le_norm_mobiusDisk_sub_one {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) :
    ‖ζ - 1‖ ≤ ‖mobiusDisk γ ζ - 1‖ := by
  have hγ_abs : |γ| = γ := abs_of_nonneg hγ0
  have hden_pos : 0 < ‖1 - (γ : ℂ) * ζ‖ :=
    lt_of_lt_of_le (by linarith : 0 < 1 - |γ|) (norm_one_sub_real_mul_ge γ hζ)
  have hden_le : ‖1 - (γ : ℂ) * ζ‖ ≤ 1 + γ := by
    simpa [hγ_abs] using norm_one_sub_real_mul_le γ hζ
  have hnum : ‖(1 + (γ : ℂ)) * (ζ - 1)‖ = (1 + γ) * ‖ζ - 1‖ := by
    rw [norm_mul, show (1 : ℂ) + (γ : ℂ) = ((1 + γ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by linarith)]
  rw [mobiusDisk_sub_one (norm_ne_zero_iff.mp hden_pos.ne'), norm_div, hnum, le_div_iff₀ hden_pos]
  exact (mul_le_mul_of_nonneg_left hden_le (norm_nonneg (ζ - 1))).trans_eq (mul_comm _ _)

/-- For $0 \le \gamma < 1$ and $|\zeta| = 1$, chord expansion near $1$ is bounded above by
$|u_\gamma(\zeta) - 1| \le \frac{2}{1 - \gamma} |\zeta - 1|$. -/
theorem norm_mobiusDisk_sub_one_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖mobiusDisk γ ζ - 1‖ ≤ 2 / (1 - γ) * ‖ζ - 1‖ := by
  have hγ_abs : |γ| = γ := abs_of_nonneg hγ0
  have hsub_pos : 0 < 1 - γ := sub_pos.mpr hγ1
  have hden_ge : 1 - γ ≤ ‖1 - (γ : ℂ) * ζ‖ := by
    simpa [hγ_abs] using norm_one_sub_real_mul_ge γ hζ
  have hden_pos : 0 < ‖1 - (γ : ℂ) * ζ‖ := lt_of_lt_of_le hsub_pos hden_ge
  have hnum : ‖(1 + (γ : ℂ)) * (ζ - 1)‖ = (1 + γ) * ‖ζ - 1‖ := by
    rw [norm_mul, show (1 : ℂ) + (γ : ℂ) = ((1 + γ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by linarith)]
  rw [mobiusDisk_sub_one (norm_ne_zero_iff.mp hden_pos.ne'), norm_div, hnum, div_le_iff₀ hden_pos]
  calc
    (1 + γ) * ‖ζ - 1‖ ≤ 2 * ‖ζ - 1‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg (ζ - 1))
    _ = 2 / (1 - γ) * ‖ζ - 1‖ * (1 - γ) := by field_simp [hsub_pos.ne']
    _ ≤ 2 / (1 - γ) * ‖ζ - 1‖ * ‖1 - (γ : ℂ) * ζ‖ :=
      mul_le_mul_of_nonneg_left hden_ge (by positivity)

/-- **Shifted-circle chord identity**: for $c, b \in \mathbb{R}$ and $u \in \mathbb{C}$ with
$|u| = 1$, one has $|c + b u|^2 = (c + b)^2 - c b |u - 1|^2$. -/
theorem norm_real_add_mul_sq (c b : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖(c : ℂ) + (b : ℂ) * u‖ ^ 2 = (c + b) ^ 2 - c * b * ‖u - 1‖ ^ 2 := by
  have hu_sq : u.re * u.re + u.im * u.im = 1 := by
    have h := congrArg (· ^ 2) hu
    simpa [Complex.sq_norm, Complex.normSq_apply] using h
  simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, ofReal_re, ofReal_im,
    mul_re, mul_im, sub_re, sub_im, one_re, one_im]
  linear_combination (b ^ 2 + c * b) * hu_sq

private lemma norm_exp_ofReal_mul_I_sub_one_le_abs (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
  have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |t| ^ 2 := by
    have hre : (Complex.exp ((t : ℂ) * Complex.I) - 1).re = Real.cos t - 1 := by
      simp [Complex.exp_ofReal_mul_I_re]
    have him : (Complex.exp ((t : ℂ) * Complex.I) - 1).im = Real.sin t := by
      simp [Complex.exp_ofReal_mul_I_im]
    have htrig : (Real.cos t - 1) ^ 2 + Real.sin t ^ 2 = 4 * Real.sin (t / 2) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq t
      have hsc2 := Real.sin_sq_add_cos_sq (t / 2)
      have hc2 : Real.cos t = Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 := by
        simpa [show 2 * (t / 2) = t by ring] using Real.cos_two_mul' (t / 2)
      linear_combination hsc - 2 * hsc2 - 2 * hc2
    have hsin : |Real.sin (t / 2)| ≤ |t| / 2 := by
      simpa [abs_div] using Real.abs_sin_le_abs (x := t / 2)
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, hre, him, htrig]
    have hsin_sq : Real.sin (t / 2) ^ 2 ≤ (|t| / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (t / 2))]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (abs_nonneg t)).mp hsq

end Complex

/-! ### Homogenized Möbius Pullback and Subarc Lower Bound -/

namespace Polynomial

/-- Explicit exponent constant $C_p = \frac{32(1 + \log(8 / p))}{(1 - p)^2}$ governing the
$\exp(- C_p n^{1/3})$ shifted-circle subarc lower bound on $\partial B(p; 1 - p)$ for
$0 < p < 1$. -/
def shiftedCircleArcConst (p : ℝ) : ℝ :=
  32 * (1 + Real.log (8 / p)) / (1 - p) ^ 2

/-- Unfolding equation for `Polynomial.shiftedCircleArcConst`. -/
theorem shiftedCircleArcConst_def (p : ℝ) :
    shiftedCircleArcConst p = 32 * (1 + Real.log (8 / p)) / (1 - p) ^ 2 := rfl

/-- For $0 < p < 1$, the exponent constant `Polynomial.shiftedCircleArcConst p` is strictly
positive. -/
theorem shiftedCircleArcConst_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < shiftedCircleArcConst p := by
  rw [shiftedCircleArcConst_def]
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have h8 : 1 < 8 / p := by rw [lt_div_iff₀ hp0]; linarith
  have hlog : 0 < Real.log (8 / p) := Real.log_pos h8
  positivity

/-- Homogenized Möbius pullback
$H(X) = \sum_{j = 0}^m f_j P_1(X)^j P_2(X)^{m - j} \in \mathbb{C}[X]$, where
$P_1(X) = a(1 - \gamma X) + b(X - \gamma)$, $P_2(X) = 1 - \gamma X$, and $\gamma = a / b$. -/
def homogenizedMobiusPoly (f : ℂ[X]) (m : ℕ) (a b : ℝ) : ℂ[X] :=
  let γ : ℝ := a / b
  let P₁ : ℂ[X] := C (a : ℂ) * (1 - C (γ : ℂ) * X) + C (b : ℂ) * (X - C (γ : ℂ))
  let P₂ : ℂ[X] := 1 - C (γ : ℂ) * X
  ∑ j ∈ Finset.range (m + 1), C (f.coeff j) * P₁ ^ j * P₂ ^ (m - j)

/-- Unfolding equation for `Polynomial.homogenizedMobiusPoly`. -/
theorem homogenizedMobiusPoly_def (f : ℂ[X]) (m : ℕ) (a b : ℝ) :
    homogenizedMobiusPoly f m a b =
      ∑ j ∈ Finset.range (m + 1),
        C (f.coeff j) *
          (C (a : ℂ) * (1 - C ((a / b : ℝ) : ℂ) * X) +
            C (b : ℂ) * (X - C ((a / b : ℝ) : ℂ))) ^ j *
          (1 - C ((a / b : ℝ) : ℂ) * X) ^ (m - j) := rfl

/-- When $b \neq 0$, evaluating `homogenizedMobiusPoly f m a b` at $0$ recovers $f_0$. -/
@[simp, grind =]
theorem eval_zero_homogenizedMobiusPoly (f : ℂ[X]) (m : ℕ) (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    (homogenizedMobiusPoly f m a b).eval 0 = f.coeff 0 := by
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hP1 : ((C (a : ℂ) * (1 - C ((a / b : ℝ) : ℂ) * X) +
      C (b : ℂ) * (X - C ((a / b : ℝ) : ℂ)))).eval 0 = 0 := by
    simp only [eval_add, eval_mul, eval_C, eval_sub, eval_one, eval_X, mul_zero, sub_zero, zero_sub]
    push_cast
    field_simp [hbC]
    ring
  rw [homogenizedMobiusPoly_def, eval_finsetSum, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0
    simp only [eval_mul, eval_pow, eval_C]
    rw [hP1, zero_pow hj0, mul_zero, zero_mul]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h0

/-- When $b \neq 0$, the Mahler measure of $(X - 1)^2 H$ equals $M(H)$ and is bounded below by
$\|f_0\|$. -/
theorem norm_coeff_zero_le_mahlerMeasure_homogenizedMobiusPoly (f : ℂ[X]) (m : ℕ) (a : ℝ) {b : ℝ}
    (hb : b ≠ 0) :
    ‖f.coeff 0‖ ≤ ((X - 1) ^ 2 * homogenizedMobiusPoly f m a b).mahlerMeasure := by
  let H := homogenizedMobiusPoly f m a b
  have hX1 : ((X - 1 : ℂ[X]) ^ 2).mahlerMeasure = 1 := by
    rw [sq, mahlerMeasure_mul, show (X - 1 : ℂ[X]) = X - C 1 by simp, mahlerMeasure_X_sub_C]
    simp
  have hH0 : ‖f.coeff 0‖ ≤ H.mahlerMeasure := by
    have hc0 : H.coeff 0 = f.coeff 0 := by
      rw [coeff_zero_eq_eval_zero, eval_zero_homogenizedMobiusPoly f m a hb]
    have h := norm_coeff_le_choose_mul_mahlerMeasure 0 H
    simpa [hc0] using h
  rwa [mahlerMeasure_mul, hX1, one_mul]

/-- For $0 < \gamma < 1$, the polynomial $(1 - \gamma X)^m$ has Mahler measure $1$. -/
theorem mahlerMeasure_one_sub_C_mul_X_pow {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (m : ℕ) :
    ((1 - C (γ : ℂ) * X) ^ m).mahlerMeasure = 1 := by
  have hlin : (1 - C (γ : ℂ) * X).mahlerMeasure = 1 := by
    have hrw : (1 - C (γ : ℂ) * X : ℂ[X]) = C (-(γ : ℂ)) * X + C 1 := by simp [sub_eq_neg_add]
    rw [hrw, mahlerMeasure_C_mul_X_add_C, norm_neg, Complex.norm_of_nonneg hγ0.le, norm_one,
      max_eq_right hγ1.le]
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ, mahlerMeasure_mul, ih, hlin, one_mul]

/-- Pointwise unit-circle modulus-ratio identity for the $(X - 1)^2$-weighted homogenized Möbius
pullback when $f_j = 0$ for all $j > m$. -/
theorem norm_eval_X_sub_one_sq_mul_homogenizedMobiusPoly_div {f : ℂ[X]} {m : ℕ}
    (hdeg : ∀ j > m, f.coeff j = 0) {a b : ℝ} (ha : 0 < a) (hab : a < b) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) :
    ‖((X - 1) ^ 2 * homogenizedMobiusPoly f m a b).eval ζ‖ /
        ‖((1 - C ((a / b : ℝ) : ℂ) * X) ^ m).eval ζ‖ =
      ‖ζ - 1‖ ^ 2 * ‖f.eval ((a : ℂ) + (b : ℂ) * Complex.mobiusDisk (a / b) ζ)‖ := by
  have hb : 0 < b := ha.trans hab
  let γ : ℝ := a / b
  have hγ0 : 0 < γ := div_pos ha hb
  have hγ1 : γ < 1 := (div_lt_one hb).mpr hab
  let d : ℂ := 1 - (γ : ℂ) * ζ
  have hd_pos : 0 < ‖d‖ :=
    lt_of_lt_of_le (sub_pos.mpr (by rw [abs_of_pos hγ0]; exact hγ1))
      (Complex.norm_one_sub_real_mul_ge γ hζ)
  have hd_ne : d ≠ 0 := norm_ne_zero_iff.mp hd_pos.ne'
  let w : ℂ := (a : ℂ) + (b : ℂ) * Complex.mobiusDisk γ ζ
  have hP1_eval :
      ((C (a : ℂ) * (1 - C (γ : ℂ) * X) + C (b : ℂ) * (X - C (γ : ℂ)))).eval ζ = d * w := by
    calc
      ((C (a : ℂ) * (1 - C (γ : ℂ) * X) + C (b : ℂ) * (X - C (γ : ℂ)))).eval ζ
          = (a : ℂ) * d + (b : ℂ) * (ζ - (γ : ℂ)) := by simp [d]
      _ = d * ((a : ℂ) + (b : ℂ) * ((ζ - (γ : ℂ)) / d)) := by
          rw [mul_add, mul_comm d (a : ℂ), ← mul_assoc, mul_comm d (b : ℂ), mul_assoc,
            mul_div_cancel₀ _ hd_ne]
      _ = d * w := by rfl
  have hP2_eval : (1 - C (γ : ℂ) * X).eval ζ = d := by simp [d]
  have hsub : f.support ⊆ Finset.range (m + 1) := fun j hj ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    by_contra! hgt
    exact mem_support_iff.mp hj (hdeg j hgt)
  have hf_eval : f.eval w = ∑ j ∈ Finset.range (m + 1), f.coeff j * w ^ j := by
    rw [eval_eq_sum, sum_eq_of_subset _ (fun _ ↦ by simp) hsub]
  have hH_eval : (homogenizedMobiusPoly f m a b).eval ζ = d ^ m * f.eval w := by
    rw [homogenizedMobiusPoly_def, eval_finsetSum, hf_eval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [eval_mul, eval_pow, eval_C]
    change f.coeff j * (((C (a : ℂ) * (1 - C (γ : ℂ) * X) +
        C (b : ℂ) * (X - C (γ : ℂ)))).eval ζ) ^ j * ((1 - C (γ : ℂ) * X).eval ζ) ^ (m - j) =
      d ^ m * (f.coeff j * w ^ j)
    rw [hP1_eval, hP2_eval, mul_pow]
    calc
      f.coeff j * (d ^ j * w ^ j) * d ^ (m - j)
          = (d ^ j * d ^ (m - j)) * (f.coeff j * w ^ j) := by ring
      _ = d ^ m * (f.coeff j * w ^ j) := by rw [← pow_add, Nat.add_sub_of_le hjm]
  have hL_pos : 0 < ‖d ^ m‖ := by rw [norm_pow]; exact pow_pos hd_pos m
  rw [eval_mul, eval_pow, eval_sub, eval_X, eval_one, eval_pow, hP2_eval, hH_eval, norm_mul,
    norm_mul, norm_pow, mul_left_comm (‖ζ - 1‖ ^ 2), mul_div_cancel_left₀ _ hL_pos.ne']

private lemma factor_trailing_monomial {F : ℂ[X]} {n : ℕ} (hdeg : ∀ j > n, F.coeff j = 0) :
    ∃ f : ℂ[X],
      F = X ^ F.natTrailingDegree * f ∧
        f.coeff 0 = F.trailingCoeff ∧
        (∀ j > n - F.natTrailingDegree, f.coeff j = 0) ∧
        (∀ j, ‖f.coeff j‖ ≤ ‖F.coeff (F.natTrailingDegree + j)‖) := by
  let k₀ := F.natTrailingDegree
  let m := n - k₀
  let f : ℂ[X] := ∑ j ∈ Finset.range (m + 1), monomial j (F.coeff (k₀ + j))
  have hf_coeff : ∀ j : ℕ, f.coeff j = if j ≤ m then F.coeff (k₀ + j) else 0 := fun j ↦ by
    dsimp only [f]
    rw [finsetSum_coeff]
    simp only [coeff_monomial, Finsupp.single_apply]
    split_ifs with hjm
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hne
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
      · intro hmem
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjm)) hmem
    · refine Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ ?_
      have := Finset.mem_range.mp hi
      omega
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · ext i
    rw [coeff_X_pow_mul']
    split_ifs with hk
    · rw [hf_coeff (i - k₀)]
      split_ifs with hm
      · rw [Nat.add_sub_of_le hk]
      · exact hdeg i (by omega)
    · exact coeff_eq_zero_of_lt_natTrailingDegree (Nat.lt_of_not_ge hk)
  · have h0 := hf_coeff 0
    simp only [Nat.zero_le, ↓reduceIte, add_zero] at h0
    rw [h0, trailingCoeff]
  · intro j hj
    have hj0 := hf_coeff j
    rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt hj)] at hj0
    exact hj0
  · intro j
    rw [hf_coeff j]
    split_ifs
    · exact le_rfl
    · simp

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-(2 * x)) ≤ 1 - x := by
  have h1 : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  have h2 : (1 - x) * (1 + 2 * x) ≤ (1 - x) * Real.exp (2 * x) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * x)]) (by linarith)
  have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_nonneg (-(2 * x)))
  simpa [mul_assoc, ← Real.exp_add] using h3

private lemma norm_circleMap_zero_one (t : ℝ) : ‖circleMap 0 1 t‖ = 1 := by
  simp [circleMap]

private lemma ae_eval_circleMap_ne_zero_Icc {K : ℂ[X]} (hK : K ≠ 0) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ 2 * Real.pi) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc a b), K.eval (circleMap 0 1 t) ≠ 0 := by
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
  refine Set.Finite.measure_zero ?_ _
  let S₀ : Set ℝ := {t : ℝ | t ∈ Set.Ioc 0 (2 * Real.pi) ∧ K.eval (circleMap 0 1 t) = 0}
  have hsub : {t : ℝ | ¬(t ∈ Set.Icc a b → K.eval (circleMap 0 1 t) ≠ 0)} ⊆ S₀ ∪ {0} := by
    rintro t ht
    simp only [Set.mem_ofPred_eq, Classical.not_imp, not_not] at ht
    have ht0 : 0 ≤ t := ha.trans ht.1.1
    rcases eq_or_lt_of_le ht0 with rfl | hpos
    · exact Or.inr rfl
    · exact Or.inl ⟨⟨hpos, ht.1.2.trans hb⟩, ht.2⟩
  have hinj : Set.InjOn (circleMap 0 1) (Set.Ioc 0 (2 * Real.pi)) := by
    rw [← Set.uIoc_of_le Real.two_pi_pos.le]
    exact injOn_circleMap_of_abs_sub_le one_ne_zero (by simp)
  have hfin₀ : S₀.Finite := by
    refine Set.Finite.of_finite_image (f := circleMap 0 1) (K.roots.finite_toSet.subset ?_) ?_
    · rintro z ⟨t, ⟨_, hz⟩, rfl⟩
      exact (mem_roots hK).mpr hz
    · exact hinj.mono fun t ht ↦ ht.1
  exact (hfin₀.union (Set.finite_singleton 0)).subset hsub

private lemma global_mobius_ratio_le {f : ℂ[X]} {m : ℕ} (hf_deg : ∀ j > m, f.coeff j = 0)
    (hf_le_one : ∀ j, ‖f.coeff j‖ ≤ 1) {p a b δ : ℝ} (hp0 : 0 < p) (ha_pos : 0 < a)
    (hab : a < b) (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1) (hab_sum : a + b = 1 - δ)
    (hab_gt : p / 4 < a * b) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖((X - 1) ^ 2 * homogenizedMobiusPoly f m a b).eval ζ‖ /
        ‖((1 - C ((a / b : ℝ) : ℂ) * X) ^ m).eval ζ‖ ≤ 8 / p := by
  rw [norm_eval_X_sub_one_sq_mul_homogenizedMobiusPoly_div hf_deg ha_pos hab hζ]
  have hb_pos : 0 < b := ha_pos.trans hab
  let γ : ℝ := a / b
  have hγ0 : 0 < γ := div_pos ha_pos hb_pos
  have hγ1 : γ < 1 := (div_lt_one hb_pos).mpr hab
  let u := Complex.mobiusDisk γ ζ
  let w : ℂ := (a : ℂ) + (b : ℂ) * u
  have hu : ‖u‖ = 1 := Complex.norm_mobiusDisk (by rw [abs_of_pos hγ0]; exact hγ1) hζ
  have hw_sq : ‖w‖ ^ 2 = (1 - δ) ^ 2 - a * b * ‖u - 1‖ ^ 2 := by
    rw [Complex.norm_real_add_mul_sq a b hu, hab_sum]
  have hw_le : ‖w‖ ≤ 1 - δ := by
    refine (sq_le_sq₀ (norm_nonneg w) (by linarith)).mp ?_
    rw [hw_sq]
    have hnonneg : 0 ≤ a * b * ‖u - 1‖ ^ 2 := by positivity
    linarith
  have hgeom : (1 - ‖w‖) * ‖f.eval w‖ ≤ 1 := by
    have hsub : f.support ⊆ Finset.range (m + 1) := fun j hj ↦ by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      by_contra! hgt
      exact mem_support_iff.mp hj (hf_deg j hgt)
    have hfev : ‖f.eval w‖ ≤ ∑ j ∈ Finset.range (m + 1), ‖w‖ ^ j := by
      rw [eval_eq_sum, sum_eq_of_subset _ (fun _ ↦ by simp) hsub]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg w) j) (hf_le_one j)
    calc
      (1 - ‖w‖) * ‖f.eval w‖ ≤ (1 - ‖w‖) * ∑ j ∈ Finset.range (m + 1), ‖w‖ ^ j :=
        mul_le_mul_of_nonneg_left hfev (by linarith)
      _ = 1 - ‖w‖ ^ (m + 1) := mul_neg_geom_sum ‖w‖ (m + 1)
      _ ≤ 1 := by linarith [pow_nonneg (norm_nonneg w) (m + 1)]
  have hchord : ‖ζ - 1‖ ^ 2 ≤ ‖u - 1‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (Complex.norm_sub_one_le_norm_mobiusDisk_sub_one hγ0.le hγ1 hζ) 2
  have hab_denom : a * b * ‖ζ - 1‖ ^ 2 ≤ 2 * (1 - ‖w‖) := by
    have h1 : 1 - ‖w‖ ^ 2 ≤ 2 * (1 - ‖w‖) := by nlinarith [norm_nonneg w, hw_le]
    have h2 : (1 - δ) ^ 2 ≤ 1 := by nlinarith
    have h3 : a * b * ‖ζ - 1‖ ^ 2 ≤ a * b * ‖u - 1‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hchord (by positivity)
    linarith [hw_sq, h1, h2, h3]
  have hprod_le : a * b * (‖ζ - 1‖ ^ 2 * ‖f.eval w‖) ≤ 2 := by
    calc
      a * b * (‖ζ - 1‖ ^ 2 * ‖f.eval w‖)
          = (a * b * ‖ζ - 1‖ ^ 2) * ‖f.eval w‖ := by ring
      _ ≤ (2 * (1 - ‖w‖)) * ‖f.eval w‖ :=
          mul_le_mul_of_nonneg_right hab_denom (norm_nonneg _)
      _ = 2 * ((1 - ‖w‖) * ‖f.eval w‖) := by ring
      _ ≤ 2 * 1 := by linarith
      _ = 2 := mul_one 2
  have hp_prod : p / 4 * (‖ζ - 1‖ ^ 2 * ‖f.eval w‖) ≤ 2 :=
    (mul_le_mul_of_nonneg_right hab_gt.le (by positivity)).trans hprod_le
  rw [le_div_iff₀ hp0]
  linarith

private lemma small_arc_mobius_ratio_le {F f : ℂ[X]} {n k₀ m : ℕ} (hk₀_le : k₀ ≤ n)
    (hF_eq : F = X ^ k₀ * f) (hf_deg : ∀ j > m, f.coeff j = 0) {p q s δ : ℝ} (hp0 : 0 < p)
    (hq0 : 0 < q) (hq1 : q < 1) (hpq : p + q = 1) (hs_pos : 0 < s) (hδ_pos : 0 < δ)
    (hδ_le_q9 : δ ≤ q / 9) (hδ_def : δ = q / (9 * s ^ 2)) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (q ^ 2 / (4 * s))) :
    let a := p / 2
    let b := 1 - p / 2 - δ
    ‖((X - 1) ^ 2 * homogenizedMobiusPoly f m a b).eval (circleMap 0 1 t)‖ /
        ‖((1 - C ((a / b : ℝ) : ℂ) * X) ^ m).eval (circleMap 0 1 t)‖ ≤
      4 * F.shiftedCircleSupNorm p q * Real.exp (3 * δ * (n : ℝ)) := by
  intro a b
  let γ : ℝ := a / b
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  have hba_ge : 8 / 9 * q ≤ b - a := by dsimp only [a, b]; linarith
  have hab : a < b := by linarith
  have hb_pos : 0 < b := ha_pos.trans hab
  have hb_lt1 : b < 1 := by dsimp only [b]; linarith
  have hγ0 : 0 < γ := div_pos ha_pos hb_pos
  have hγ1 : γ < 1 := (div_lt_one hb_pos).mpr hab
  have hab_sum : a + b = 1 - δ := by dsimp only [a, b]; ring
  have hab_le_quarter : a * b ≤ 1 / 4 := by
    have hsq : 0 ≤ (b - a) ^ 2 := sq_nonneg _
    have hsum1 : a + b ≤ 1 := by linarith
    nlinarith
  have hone_sub_γ : 8 / 9 * q ≤ 1 - γ := by
    have h1 : 1 - γ = (b - a) / b := by dsimp only [γ]; field_simp [hb_pos.ne']
    have h2 : b - a ≤ (b - a) / b := (le_div_iff₀ hb_pos).mpr (by nlinarith)
    linarith
  let ζ : ℂ := circleMap 0 1 t
  have hζ_eq : ζ = Complex.exp ((t : ℂ) * Complex.I) := by simp [ζ, circleMap]
  have hζ : ‖ζ‖ = 1 := norm_circleMap_zero_one t
  rw [norm_eval_X_sub_one_sq_mul_homogenizedMobiusPoly_div hf_deg ha_pos hab hζ]
  let u := Complex.mobiusDisk γ ζ
  let w : ℂ := (a : ℂ) + (b : ℂ) * u
  have hu : ‖u‖ = 1 := Complex.norm_mobiusDisk (by rw [abs_of_pos hγ0]; exact hγ1) hζ
  have hζ_sub : ‖ζ - 1‖ ≤ t := by
    rw [hζ_eq]
    exact (Complex.norm_exp_ofReal_mul_I_sub_one_le_abs t).trans_eq (abs_of_nonneg ht.1)
  have hu_sub : ‖u - 1‖ ≤ 9 * q / (16 * s) := by
    have h1 := Complex.norm_mobiusDisk_sub_one_le hγ0.le hγ1 hζ
    have h2 : 2 / (1 - γ) ≤ 2 / (8 / 9 * q) :=
      div_le_div_of_nonneg_left zero_le_two (by positivity) hone_sub_γ
    calc
      ‖u - 1‖ ≤ 2 / (1 - γ) * ‖ζ - 1‖ := h1
      _ ≤ 2 / (8 / 9 * q) * t := mul_le_mul h2 hζ_sub (norm_nonneg _) (by positivity)
      _ ≤ 2 / (8 / 9 * q) * (q ^ 2 / (4 * s)) :=
          mul_le_mul_of_nonneg_left ht.2 (by positivity)
      _ = 9 * q / (16 * s) := by field_simp [hq0.ne', hs_pos.ne']; ring
  have hab_u_sq : a * b * ‖u - 1‖ ^ 2 ≤ q * δ := by
    have hu_sq : ‖u - 1‖ ^ 2 ≤ (9 * q / (16 * s)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hu_sub 2
    calc
      a * b * ‖u - 1‖ ^ 2 ≤ 1 / 4 * (9 * q / (16 * s)) ^ 2 :=
        mul_le_mul hab_le_quarter hu_sq (sq_nonneg _) (by positivity)
      _ = 81 / 1024 * (q ^ 2 / s ^ 2) := by ring
      _ ≤ 1 / 9 * (q ^ 2 / s ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = q * δ := by rw [hδ_def]; ring
  have hw_ball : w ∈ Metric.closedBall (p : ℂ) q := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hw_sub : w - (p : ℂ) = ((-a : ℝ) : ℂ) + (b : ℂ) * u := by
      dsimp only [w, a]; push_cast; ring
    have hw_dist_sq : ‖w - (p : ℂ)‖ ^ 2 ≤ q ^ 2 := by
      rw [hw_sub, Complex.norm_real_add_mul_sq (-a) b hu]
      have hba_eq : -a + b = q - δ := by dsimp only [a, b]; linarith
      have hrw : (-a + b) ^ 2 - -a * b * ‖u - 1‖ ^ 2 = (q - δ) ^ 2 + a * b * ‖u - 1‖ ^ 2 := by
        rw [hba_eq]; ring
      rw [hrw]
      have hδ_le_q : δ ≤ q := by linarith
      nlinarith [hab_u_sq]
    exact (sq_le_sq₀ (norm_nonneg _) hq0.le).mp hw_dist_sq
  let M := F.shiftedCircleSupNorm p q
  have hFw_le : ‖F.eval w‖ ≤ M := norm_eval_le_shiftedCircleSupNorm_of_mem_closedBall hw_ball
  have hw_norm_ge : Real.exp (-(3 * δ)) ≤ ‖w‖ := by
    have hw_sq : ‖w‖ ^ 2 = (1 - δ) ^ 2 - a * b * ‖u - 1‖ ^ 2 := by
      rw [Complex.norm_real_add_mul_sq a b hu, hab_sum]
    have hqδ_le : q * δ ≤ δ := mul_le_of_le_one_left hδ_pos.le hq1.le
    have h1 : 1 - 3 * δ ≤ ‖w‖ ^ 2 := by
      have : (1 - δ) ^ 2 - q * δ = 1 - 2 * δ + δ ^ 2 - q * δ := by ring
      linarith [hw_sq, hab_u_sq, hqδ_le, sq_nonneg δ]
    have hexp_sq : Real.exp (-(3 * δ)) ^ 2 ≤ 1 - 3 * δ := by
      rw [← Real.exp_nat_mul]
      simpa [show (2 : ℕ) * -(3 * δ) = -(2 * (3 * δ)) by push_cast; ring] using
        exp_neg_two_mul_le_one_sub (x := 3 * δ) (by linarith) (by linarith)
    exact (sq_le_sq₀ (Real.exp_nonneg _) (norm_nonneg w)).mp (hexp_sq.trans h1)
  have hw_pow_ge : Real.exp (-(3 * δ * (n : ℝ))) ≤ ‖w‖ ^ k₀ := by
    have hexp_le1 : Real.exp (-(3 * δ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc
      Real.exp (-(3 * δ * (n : ℝ))) = Real.exp (-(3 * δ)) ^ n := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-(3 * δ)) ^ k₀ :=
        pow_le_pow_of_le_one (Real.exp_nonneg _) hexp_le1 hk₀_le
      _ ≤ ‖w‖ ^ k₀ := pow_le_pow_left₀ (Real.exp_nonneg _) hw_norm_ge k₀
  have hfw_le : ‖f.eval w‖ ≤ M * Real.exp (3 * δ * (n : ℝ)) := by
    have hprod : Real.exp (-(3 * δ * (n : ℝ))) * ‖f.eval w‖ ≤ M := by
      calc
        Real.exp (-(3 * δ * (n : ℝ))) * ‖f.eval w‖ ≤ ‖w‖ ^ k₀ * ‖f.eval w‖ :=
          mul_le_mul_of_nonneg_right hw_pow_ge (norm_nonneg _)
        _ = ‖F.eval w‖ := by rw [hF_eq, eval_mul, eval_pow, eval_X, norm_mul, norm_pow]
        _ ≤ M := hFw_le
    have hmul := mul_le_mul_of_nonneg_left hprod (Real.exp_nonneg (3 * δ * (n : ℝ)))
    simpa [← mul_assoc, ← Real.exp_add, mul_comm M] using hmul
  have hζ_four : ‖ζ - 1‖ ^ 2 ≤ 4 := by
    have h2 : ‖ζ - 1‖ ≤ 2 := (norm_sub_le ζ 1).trans_eq (by rw [hζ, norm_one]; norm_num)
    exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq (by norm_num)
  calc
    ‖ζ - 1‖ ^ 2 * ‖f.eval w‖ ≤ 4 * (M * Real.exp (3 * δ * (n : ℝ))) :=
      mul_le_mul hζ_four hfw_le (norm_nonneg _) (by positivity)
    _ = 4 * M * Real.exp (3 * δ * (n : ℝ)) := by ring

private lemma mahler_split_integral_nonneg {K L : ℂ[X]} (hK_ne : K ≠ 0)
    (hlogK : 0 ≤ K.logMahlerMeasure) (hlogL : L.logMahlerMeasure = 0)
    (hL_ne : ∀ t : ℝ, ‖L.eval (circleMap 0 1 t)‖ ≠ 0) {t₀ B₁ B₂ : ℝ} (ht₀_pos : 0 < t₀)
    (ht₀_lt : t₀ < 2 * Real.pi)
    (harc : ∀ t ∈ Set.Icc 0 t₀, ‖K.eval (circleMap 0 1 t)‖ / ‖L.eval (circleMap 0 1 t)‖ ≤ B₁)
    (hglob : ∀ t : ℝ, ‖K.eval (circleMap 0 1 t)‖ / ‖L.eval (circleMap 0 1 t)‖ ≤ B₂) :
    0 ≤ t₀ * Real.log B₁ + (2 * Real.pi - t₀) * Real.log B₂ := by
  let φ : ℝ → ℝ := fun t ↦
    Real.log ‖K.eval (circleMap 0 1 t)‖ - Real.log ‖L.eval (circleMap 0 1 t)‖
  have hintK := K.intervalIntegrable_mahlerMeasure
  have hintL := L.intervalIntegrable_mahlerMeasure
  have hintφ : IntervalIntegrable φ MeasureTheory.volume 0 (2 * Real.pi) := hintK.sub hintL
  have hsub1 : Set.uIcc 0 t₀ ⊆ Set.uIcc 0 (2 * Real.pi) := by
    rw [Set.uIcc_of_le ht₀_pos.le, Set.uIcc_of_le Real.two_pi_pos.le]
    exact Set.Icc_subset_Icc_right ht₀_lt.le
  have hsub2 : Set.uIcc t₀ (2 * Real.pi) ⊆ Set.uIcc 0 (2 * Real.pi) := by
    rw [Set.uIcc_of_le ht₀_lt.le, Set.uIcc_of_le Real.two_pi_pos.le]
    exact Set.Icc_subset_Icc_left ht₀_pos.le
  have hintφ1 : IntervalIntegrable φ MeasureTheory.volume 0 t₀ := hintφ.mono_set hsub1
  have hintφ2 : IntervalIntegrable φ MeasureTheory.volume t₀ (2 * Real.pi) := hintφ.mono_set hsub2
  have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), φ t := by
    have hdiff : (∫ t in (0 : ℝ)..(2 * Real.pi), φ t) =
        2 * Real.pi * (K.logMahlerMeasure - L.logMahlerMeasure) := by
      dsimp only [φ]
      rw [intervalIntegral.integral_sub hintK hintL, K.logMahlerMeasure_def,
        L.logMahlerMeasure_def, Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul,
        smul_eq_mul]
      field_simp [Real.pi_ne_zero]
    rw [hdiff, hlogL, sub_zero]
    exact mul_nonneg Real.two_pi_pos.le hlogK
  have hint1_le : (∫ t in (0 : ℝ)..t₀, φ t) ≤ t₀ * Real.log B₁ := by
    have hae : φ ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc 0 t₀)] fun _ ↦ Real.log B₁ := by
      filter_upwards [ae_eval_circleMap_ne_zero_Icc hK_ne le_rfl ht₀_lt.le,
        MeasureTheory.ae_restrict_mem measurableSet_Icc] with t hKt ht
      have hposK : 0 < ‖K.eval (circleMap 0 1 t)‖ := norm_pos_iff.mpr hKt
      have hposL : 0 < ‖L.eval (circleMap 0 1 t)‖ :=
        lt_of_le_of_ne (norm_nonneg _) (hL_ne t).symm
      dsimp only [φ]
      rw [← Real.log_div hposK.ne' hposL.ne']
      exact Real.log_le_log (div_pos hposK hposL) (harc t ht)
    exact (intervalIntegral.integral_mono_ae_restrict ht₀_pos.le hintφ1
      (intervalIntegrable_const (c := Real.log B₁)) hae).trans_eq (by simp)
  have hint2_le : (∫ t in t₀..(2 * Real.pi), φ t) ≤ (2 * Real.pi - t₀) * Real.log B₂ := by
    have hae : φ ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc t₀ (2 * Real.pi))]
        fun _ ↦ Real.log B₂ := by
      filter_upwards [ae_eval_circleMap_ne_zero_Icc hK_ne ht₀_pos.le le_rfl] with t hKt
      have hposK : 0 < ‖K.eval (circleMap 0 1 t)‖ := norm_pos_iff.mpr hKt
      have hposL : 0 < ‖L.eval (circleMap 0 1 t)‖ :=
        lt_of_le_of_ne (norm_nonneg _) (hL_ne t).symm
      dsimp only [φ]
      rw [← Real.log_div hposK.ne' hposL.ne']
      exact Real.log_le_log (div_pos hposK hposL) (hglob t)
    exact (intervalIntegral.integral_mono_ae_restrict ht₀_lt.le hintφ2
      (intervalIntegrable_const (c := Real.log B₂)) hae).trans_eq (by simp)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hintφ1 hintφ2).symm
  linarith [hint_nonneg, hsplit, hint1_le, hint2_le]

/-- **Nazarov--Peres / Borwein--Erdélyi shifted-circle subarc lower bound** on $\mathbb{C}[X]$:
if $0 < p < 1$, $1 \le n$, all coefficients of $F \in \mathbb{C}[X]$ above index $n$ vanish,
$\|F_j\| \le 1$ for all $j$, and $\|F_{k_0}\| \ge 1$ at $k_0 = F.\mathrm{natTrailingDegree}$, then
$\exp(- C_p n^{1/3}) \le F.\mathrm{shiftedCircleSupNorm}\, p\, (1 - p)$ with
$C_p = \mathrm{shiftedCircleArcConst}\, p$. -/
theorem exp_neg_mul_rpow_le_shiftedCircleSupNorm {F : ℂ[X]} {n : ℕ} {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hn : 1 ≤ n) (hdeg : ∀ j > n, F.coeff j = 0) (hcoeff : ∀ j, ‖F.coeff j‖ ≤ 1)
    (htrail : 1 ≤ ‖F.trailingCoeff‖) :
    Real.exp (-shiftedCircleArcConst p * (n : ℝ) ^ (1 / 3 : ℝ)) ≤
      F.shiftedCircleSupNorm p (1 - p) := by
  have hF_ne : F ≠ 0 := by
    rintro rfl
    simp only [trailingCoeff_zero, norm_zero] at htrail
    linarith
  let q : ℝ := 1 - p
  have hq0 : 0 < q := sub_pos.mpr hp1
  have hq1 : q < 1 := by dsimp only [q]; linarith
  let M : ℝ := F.shiftedCircleSupNorm p q
  have hM_pos : 0 < M :=
    lt_of_le_of_ne (F.shiftedCircleSupNorm_nonneg p q)
      (Ne.symm ((shiftedCircleSupNorm_eq_zero_iff hq0).not.mpr hF_ne))
  let s : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  have hs1 : 1 ≤ s := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hs_sq_ge1 : 1 ≤ s ^ 2 := one_le_pow₀ hs1
  have hs_cube : s ^ 3 = (n : ℝ) := by
    dsimp only [s]
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  obtain ⟨f, hF_eq, hf0, hf_deg, hf_norm⟩ := factor_trailing_monomial hdeg
  have hk₀_le : F.natTrailingDegree ≤ n :=
    F.natTrailingDegree_le_natDegree.trans (natDegree_le_iff_coeff_eq_zero.mpr hdeg)
  let m : ℕ := n - F.natTrailingDegree
  have hf_le_one : ∀ j, ‖f.coeff j‖ ≤ 1 := fun j ↦ (hf_norm j).trans (hcoeff _)
  let δ : ℝ := q / (9 * s ^ 2)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le_q9 : δ ≤ q / 9 := by
    dsimp only [δ]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) hq0.le
  let a : ℝ := p / 2
  let b : ℝ := 1 - p / 2 - δ
  let γ : ℝ := a / b
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  have hab : a < b := by dsimp only [a, b, q] at *; linarith
  have hb_pos : 0 < b := ha_pos.trans hab
  have hb_gt_half : 1 / 2 < b := by dsimp only [a, b, q] at *; linarith
  have hγ0 : 0 < γ := div_pos ha_pos hb_pos
  have hγ1 : γ < 1 := (div_lt_one hb_pos).mpr hab
  have hab_gt : p / 4 < a * b := by dsimp only [a]; nlinarith
  let K : ℂ[X] := (X - 1) ^ 2 * homogenizedMobiusPoly f m a b
  let L : ℂ[X] := (1 - C (γ : ℂ) * X) ^ m
  have hMK : 1 ≤ K.mahlerMeasure :=
    (hf0 ▸ htrail).trans (norm_coeff_zero_le_mahlerMeasure_homogenizedMobiusPoly f m a hb_pos.ne')
  have hK_ne : K ≠ 0 := fun h0 ↦ by
    have : K.mahlerMeasure = 0 := by simp [h0]
    linarith
  have hlogK : 0 ≤ K.logMahlerMeasure :=
    K.logMahlerMeasure_eq_log_MahlerMeasure ▸ Real.log_nonneg hMK
  have hlogL : L.logMahlerMeasure = 0 := by
    rw [L.logMahlerMeasure_eq_log_MahlerMeasure, mahlerMeasure_one_sub_C_mul_X_pow hγ0 hγ1 m,
      Real.log_one]
  have hL_ne : ∀ t : ℝ, ‖L.eval (circleMap 0 1 t)‖ ≠ 0 := fun t ↦ by
    have hd : 0 < ‖1 - (γ : ℂ) * circleMap 0 1 t‖ :=
      lt_of_lt_of_le (sub_pos.mpr (by rw [abs_of_pos hγ0]; exact hγ1))
        (Complex.norm_one_sub_real_mul_ge γ (norm_circleMap_zero_one t))
    have hpow : 0 < ‖L.eval (circleMap 0 1 t)‖ := by
      dsimp only [L]
      rw [eval_pow, norm_pow]
      exact pow_pos (by simpa using hd) m
    exact hpow.ne'
  let t₀ : ℝ := q ^ 2 / (4 * s)
  have ht₀_pos : 0 < t₀ := by dsimp only [t₀]; positivity
  have ht₀_lt_quarter : t₀ < 1 / 4 := by
    dsimp only [t₀]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hq_sq : q ^ 2 < 1 := by nlinarith
    linarith
  have ht₀_lt_two_pi : t₀ < 2 * Real.pi := by linarith [ht₀_lt_quarter, Real.pi_gt_three]
  let B_arc : ℝ := 4 * M * Real.exp (3 * δ * (n : ℝ))
  have hsum_int : 0 ≤ t₀ * Real.log B_arc + (2 * Real.pi - t₀) * Real.log (8 / p) :=
    mahler_split_integral_nonneg hK_ne hlogK hlogL hL_ne ht₀_pos ht₀_lt_two_pi
      (fun t ht ↦ small_arc_mobius_ratio_le hk₀_le hF_eq hf_deg hp0 hq0 hq1
        (by dsimp only [q]; ring) hs_pos hδ_pos hδ_le_q9 rfl ht)
      (fun t ↦ global_mobius_ratio_le hf_deg hf_le_one hp0 ha_pos hab hδ_pos (by linarith)
        (by dsimp only [a, b]; ring) hab_gt (norm_circleMap_zero_one t))
  have hlog_Barc : Real.log B_arc = Real.log 4 + Real.log M + 3 * δ * (n : ℝ) := by
    dsimp only [B_arc]
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_mul (by norm_num) hM_pos.ne',
      Real.log_exp]
  have hlog8p_pos : 0 < Real.log (8 / p) :=
    Real.log_pos (by rw [lt_div_iff₀ hp0]; linarith)
  have hlog4_le : Real.log 4 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith
  have h3δn : 3 * δ * (n : ℝ) = q / 3 * s := by
    dsimp only [δ]
    rw [← hs_cube]
    field_simp [hs_pos.ne']
    ring
  have hdiv_t₀ : 2 * Real.pi * Real.log (8 / p) / t₀ =
      8 * Real.pi * Real.log (8 / p) / q ^ 2 * s := by
    dsimp only [t₀]
    field_simp [hq0.ne', hs_pos.ne']
    ring
  have hmain_log : -shiftedCircleArcConst p * s ≤ Real.log M := by
    have hsub_t₀ : (2 * Real.pi - t₀) * Real.log (8 / p) ≤ 2 * Real.pi * Real.log (8 / p) :=
      mul_le_mul_of_nonneg_right (by linarith) hlog8p_pos.le
    have h1 : 0 ≤ t₀ * (Real.log 4 + Real.log M + q / 3 * s) + 2 * Real.pi * Real.log (8 / p) := by
      have hrw : t₀ * Real.log B_arc = t₀ * (Real.log 4 + Real.log M + q / 3 * s) := by
        rw [hlog_Barc, h3δn]
      linarith [hsum_int, hrw, hsub_t₀]
    have h2 : -(Real.log 4 + q / 3 * s + 8 * Real.pi * Real.log (8 / p) / q ^ 2 * s) ≤
        Real.log M := by
      have hdiv := div_nonneg h1 ht₀_pos.le
      rw [add_div, mul_div_cancel_left₀ _ ht₀_pos.ne', hdiv_t₀] at hdiv
      linarith
    have h32_le : 32 ≤ 32 / q ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have hq_sq : q ^ 2 ≤ 1 := by nlinarith
      linarith
    have hterm1 : Real.log 4 + q / 3 * s ≤ 32 / q ^ 2 * s :=
      (by linarith [mul_le_mul_of_nonneg_left hs1 (by norm_num : (0 : ℝ) ≤ 2),
        mul_le_mul_of_nonneg_right hq1.le hs_pos.le] :
        Real.log 4 + q / 3 * s ≤ 32 * s).trans
        (mul_le_mul_of_nonneg_right h32_le hs_pos.le)
    have hterm2 : 8 * Real.pi * Real.log (8 / p) / q ^ 2 * s ≤
        32 * Real.log (8 / p) / q ^ 2 * s := by
      have hnum : 8 * Real.pi * Real.log (8 / p) ≤ 32 * Real.log (8 / p) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) hlog8p_pos.le
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hnum (by positivity)) hs_pos.le
    have hcombine : 32 / q ^ 2 * s + 32 * Real.log (8 / p) / q ^ 2 * s =
        shiftedCircleArcConst p * s := by
      rw [shiftedCircleArcConst_def]
      dsimp only [q]
      ring
    linarith [h2, hterm1, hterm2, hcombine]
  change Real.exp (-shiftedCircleArcConst p * s) ≤ M
  rw [← Real.exp_log hM_pos]
  exact Real.exp_le_exp.mpr hmain_log

/-- `natDegree`-bounded form of `Polynomial.exp_neg_mul_rpow_le_shiftedCircleSupNorm`. -/
theorem exp_neg_mul_rpow_le_shiftedCircleSupNorm_of_natDegree_le {F : ℂ[X]} {n : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hn : 1 ≤ n) (hdeg : F.natDegree ≤ n)
    (hcoeff : ∀ j, ‖F.coeff j‖ ≤ 1) (htrail : 1 ≤ ‖F.trailingCoeff‖) :
    Real.exp (-shiftedCircleArcConst p * (n : ℝ) ^ (1 / 3 : ℝ)) ≤
      F.shiftedCircleSupNorm p (1 - p) :=
  exp_neg_mul_rpow_le_shiftedCircleSupNorm hp0 hp1 hn
    (natDegree_le_iff_coeff_eq_zero.mp hdeg) hcoeff htrail

/-- **Nazarov--Peres / Borwein--Erdélyi shifted-circle subarc lower bound** for nonzero integer
polynomials $F \in \mathbb{Z}[X]$ of degree at most $n$ ($n \ge 1$) with $|F_j| \le 1$. -/
theorem exp_neg_mul_rpow_le_shiftedCircleSupNorm_map_intCast {F : ℤ[X]} {n : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hn : 1 ≤ n) (hF : F ≠ 0) (hdeg : F.natDegree ≤ n)
    (hcoeff : ∀ j, |F.coeff j| ≤ 1) :
    Real.exp (-shiftedCircleArcConst p * (n : ℝ) ^ (1 / 3 : ℝ)) ≤
      (F.map (Int.castRingHom ℂ)).shiftedCircleSupNorm p (1 - p) := by
  let FC : ℂ[X] := F.map (Int.castRingHom ℂ)
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hFC_ne : FC ≠ 0 := Polynomial.map_ne_zero_iff hinj |>.mpr hF
  have hFC_deg : FC.natDegree ≤ n := natDegree_map_le.trans hdeg
  have hFC_coeff : ∀ j, ‖FC.coeff j‖ ≤ 1 := fun j ↦ by
    rw [coeff_map, eq_intCast, Complex.norm_intCast]
    exact_mod_cast hcoeff j
  have hFC_trail : 1 ≤ ‖FC.trailingCoeff‖ := by
    rw [trailingCoeff]
    have hne : FC.coeff FC.natTrailingDegree ≠ 0 := coeff_natTrailingDegree_ne_zero.mpr hFC_ne
    rw [coeff_map, eq_intCast] at hne ⊢
    have hneZ : F.coeff FC.natTrailingDegree ≠ 0 := fun h0 ↦ hne (by simp [h0])
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hneZ
  exact exp_neg_mul_rpow_le_shiftedCircleSupNorm_of_natDegree_le hp0 hp1 hn hFC_deg hFC_coeff
    hFC_trail

/-- Existential $p$-dependent constant formulation of the shifted-circle subarc lower bound for
nonzero unit-bounded integer polynomials. -/
theorem exists_pos_exp_neg_mul_rpow_le_shiftedCircleSupNorm {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {F : ℤ[X]}, F ≠ 0 → F.natDegree ≤ n →
      (∀ j, |F.coeff j| ≤ 1) →
      Real.exp (-C * (n : ℝ) ^ (1 / 3 : ℝ)) ≤
        (F.map (Int.castRingHom ℂ)).shiftedCircleSupNorm p (1 - p) :=
  ⟨shiftedCircleArcConst p, shiftedCircleArcConst_pos hp0 hp1,
    fun {_} hn {_} hF hdeg hcoeff ↦
      exp_neg_mul_rpow_le_shiftedCircleSupNorm_map_intCast hp0 hp1 hn hF hdeg hcoeff⟩

/-! ### Positive Benchmarks and Hypothesis-Sharpness Witnesses -/

/-- Positive benchmark on the constant polynomial $1 \in \mathbb{C}[X]$: for $0 < p < 1$ and
$n \ge 1$, $\exp(- C_p n^{1/3}) < 1 = \|1\|_{\partial B(p; 1 - p)}$. -/
theorem exp_neg_mul_rpow_lt_shiftedCircleSupNorm_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ}
    (hn : 1 ≤ n) :
    Real.exp (-shiftedCircleArcConst p * (n : ℝ) ^ (1 / 3 : ℝ)) <
      (1 : ℂ[X]).shiftedCircleSupNorm p (1 - p) := by
  rw [shiftedCircleSupNorm_one (p : ℂ) (sub_nonneg.mpr hp1.le), Real.exp_lt_one_iff]
  have hC : 0 < shiftedCircleArcConst p := shiftedCircleArcConst_pos hp0 hp1
  have hs : 0 < (n : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  nlinarith

/-- Positive benchmark on $X^n - 1$: for $0 < p < 1$ and $n \ge 1$, evaluating at the antipodal
point $2p - 1 \in \partial B(p; 1 - p)$ gives
$2 \min(p, 1 - p) \le \|X^n - 1\|_{\partial B(p; 1 - p)}$. -/
theorem two_mul_min_le_shiftedCircleSupNorm_X_pow_sub_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    2 * min p (1 - p) ≤ (X ^ n - 1 : ℂ[X]).shiftedCircleSupNorm p (1 - p) := by
  let w₀ : ℂ := ((2 * p - 1 : ℝ) : ℂ)
  have hw₀_mem : w₀ ∈ Metric.sphere (p : ℂ) (1 - p) := by
    rw [Metric.mem_sphere, dist_eq_norm,
      show w₀ - (p : ℂ) = (-(1 - p) : ℝ) by dsimp only [w₀]; push_cast; ring,
      Complex.norm_real, norm_neg, Real.norm_of_nonneg (sub_nonneg.mpr hp1.le)]
  have habs_lt1 : |2 * p - 1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hpow_le : |2 * p - 1| ^ n ≤ |2 * p - 1| := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    calc
      |2 * p - 1| ^ (k + 1) = |2 * p - 1| ^ k * |2 * p - 1| := pow_succ _ k
      _ ≤ 1 * |2 * p - 1| := mul_le_mul_of_nonneg_right
          (pow_le_one₀ (abs_nonneg _) habs_lt1.le) (abs_nonneg _)
      _ = |2 * p - 1| := one_mul _
  have hmin : 2 * min p (1 - p) = 1 - |2 * p - 1| := by
    rcases le_total p (1 - p) with hle | hge
    · rw [min_eq_left hle, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right hge, abs_of_nonneg (by linarith)]; ring
  have hev : 1 - |2 * p - 1| ≤ ‖(X ^ n - 1 : ℂ[X]).eval w₀‖ := by
    rw [eval_sub, eval_pow, eval_X, eval_one]
    have htri : ‖(1 : ℂ)‖ - ‖w₀ ^ n‖ ≤ ‖w₀ ^ n - 1‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le 1 (w₀ ^ n)
    have hw₀_norm : ‖w₀ ^ n‖ = |2 * p - 1| ^ n := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [norm_one, hw₀_norm] at htri
    linarith
  rw [hmin]
  exact hev.trans (norm_eval_le_shiftedCircleSupNorm hw₀_mem)

/-- **Sparsity-versus-degree sharpness witness**: for $0 < p < 1$ and $m \ge 1$, the $2$-sparse
integer polynomial $X^{m + 1} - X^m$ has coefficients in $\{-1, 0, 1\}$ and trailing coefficient
$-1$, yet $\|X^{m + 1} - X^m\|_{\partial B(p; 1 - p)} \le \frac{1}{\sqrt{p m}} \to 0$ as
$m \to \infty$, proving that the degree bound $n$ in
`Polynomial.exp_neg_mul_rpow_le_shiftedCircleSupNorm` cannot be replaced by sparsity. -/
theorem shiftedCircleSupNorm_X_pow_succ_sub_X_pow_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {m : ℕ}
    (hm : 1 ≤ m) :
    (X ^ (m + 1) - X ^ m : ℂ[X]).shiftedCircleSupNorm p (1 - p) ≤ 1 / √(p * (m : ℝ)) := by
  let q : ℝ := 1 - p
  have hq0 : 0 < q := sub_pos.mpr hp1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  refine shiftedCircleSupNorm_le_of_forall_le hq0.le fun w hw ↦ ?_
  rw [Metric.mem_sphere, dist_eq_norm] at hw
  let u : ℂ := (w - (p : ℂ)) / (q : ℂ)
  have hu : ‖u‖ = 1 := by
    rw [norm_div, hw, Complex.norm_of_nonneg hq0.le, div_self hq0.ne']
  have hw_eq : w = (p : ℂ) + (q : ℂ) * u := by
    dsimp only [u]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hq0.ne'), add_sub_cancel]
  have hw_sq : ‖w‖ ^ 2 = 1 - p * q * ‖u - 1‖ ^ 2 := by
    rw [hw_eq, Complex.norm_real_add_mul_sq p q hu, show p + q = 1 by dsimp only [q]; ring,
      one_pow]
  have hw_sub1 : ‖w - 1‖ = q * ‖u - 1‖ := by
    have hpq1 : (1 : ℂ) = (p : ℂ) + (q : ℂ) := by dsimp only [q]; push_cast; ring
    have h1 : w - 1 = (q : ℂ) * (u - 1) := by
      calc
        w - 1 = (p : ℂ) + (q : ℂ) * u - ((p : ℂ) + (q : ℂ)) := by rw [hw_eq, ← hpq1]
        _ = (q : ℂ) * (u - 1) := by ring
    rw [h1, norm_mul, Complex.norm_of_nonneg hq0.le]
  let x : ℝ := p * q * ‖u - 1‖ ^ 2
  have hx0 : 0 ≤ x := by dsimp only [x]; positivity
  have hx1 : x ≤ 1 := by linarith [sq_nonneg ‖w‖, hw_sq]
  have hdecay : (1 - x) ^ m * x ≤ 1 / (m : ℝ) := by
    have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have hpow : (1 - x) ^ m ≤ Real.exp (-(m : ℝ) * x) := by
      calc
        (1 - x) ^ m ≤ Real.exp (-x) ^ m := pow_le_pow_left₀ (by linarith) h1 m
        _ = Real.exp (-(m : ℝ) * x) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : (m : ℝ) * x * Real.exp (-(m : ℝ) * x) ≤ 1 := by
      have hmx : (m : ℝ) * x ≤ Real.exp ((m : ℝ) * x) := by
        linarith [Real.add_one_le_exp ((m : ℝ) * x)]
      have hmul := mul_le_mul_of_nonneg_right hmx (Real.exp_nonneg (-(m : ℝ) * x))
      simpa [← Real.exp_add] using hmul
    rw [le_div_iff₀ hm_pos]
    calc
      (1 - x) ^ m * x * (m : ℝ) ≤ Real.exp (-(m : ℝ) * x) * x * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hx0) hm_pos.le
      _ = (m : ℝ) * x * Real.exp (-(m : ℝ) * x) := by ring
      _ ≤ 1 := h2
  have hev_sq : ‖(X ^ (m + 1) - X ^ m : ℂ[X]).eval w‖ ^ 2 ≤ (1 / √(p * (m : ℝ))) ^ 2 := by
    have hfact : w ^ (m + 1) - w ^ m = w ^ m * (w - 1) := by ring
    have hpow_swap : (‖w‖ ^ m) ^ 2 = (‖w‖ ^ 2) ^ m := by rw [← pow_mul, mul_comm m 2, pow_mul]
    rw [eval_sub, eval_pow, eval_pow, eval_X, hfact, norm_mul, norm_pow, mul_pow, hpow_swap,
      hw_sq, hw_sub1]
    have hrw : (1 - x) ^ m * (q * ‖u - 1‖) ^ 2 = q / p * ((1 - x) ^ m * x) := by
      dsimp only [x]
      field_simp [hp0.ne']
    rw [hrw, one_div_pow, Real.sq_sqrt (by positivity)]
    calc
      q / p * ((1 - x) ^ m * x) ≤ q / p * (1 / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hdecay (by positivity)
      _ = q / (p * (m : ℝ)) := by ring
      _ ≤ 1 / (p * (m : ℝ)) := div_le_div_of_nonneg_right (by dsimp only [q]; linarith)
        (by positivity)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hev_sq

/-- **Unbounded-coefficient sharpness witness**: for $0 < p < 1$ and $n \in \mathbb{N}$, the
degree-$n$ polynomial $(1 - X / p)^n \in \mathbb{C}[X]$ has constant (trailing) term $1$, yet
$\|(1 - X / p)^n\|_{\partial B(p; 1 - p)} = \bigl(\frac{1 - p}{p}\bigr)^n$. -/
theorem shiftedCircleSupNorm_one_sub_div_mul_X_pow_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (n : ℕ) :
    ((1 - C ((1 / p : ℝ) : ℂ) * X) ^ n).shiftedCircleSupNorm p (1 - p) = ((1 - p) / p) ^ n := by
  let q : ℝ := 1 - p
  have hq0 : 0 < q := sub_pos.mpr hp1
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
  have hconst : ∀ w ∈ Metric.sphere (p : ℂ) q,
      ‖((1 - C ((1 / p : ℝ) : ℂ) * X) ^ n).eval w‖ = (q / p) ^ n := fun w hw ↦ by
    rw [Metric.mem_sphere, dist_eq_norm] at hw
    rw [eval_pow, eval_sub, eval_one, eval_mul, eval_C, eval_X, norm_pow]
    have hrw : (1 : ℂ) - ((1 / p : ℝ) : ℂ) * w = -(w - (p : ℂ)) / (p : ℂ) := by
      push_cast
      field_simp [hpC]
      ring
    rw [hrw, norm_div, norm_neg, hw, Complex.norm_of_nonneg hp0.le]
  apply le_antisymm
  · refine shiftedCircleSupNorm_le_of_forall_le hq0.le fun w hw ↦ (hconst w hw).le
  · obtain ⟨w, hw, heq⟩ :=
      ((1 - C ((1 / p : ℝ) : ℂ) * X) ^ n).exists_mem_sphere_norm_eval_eq_shiftedCircleSupNorm
        (p : ℂ) hq0.le
    rw [← heq, hconst w hw]

/-- At $p = 2 / 3$, the degree-$n$ polynomial $(1 - \frac{3}{2} X)^n$ has constant term $1$ and
shifted-circle norm $2^{-n}$ on $\partial B(2/3; 1/3)$, decaying exponentially in $n$ rather than
as $\exp(- O(n^{1/3}))$. -/
theorem shiftedCircleSupNorm_one_sub_three_halves_X_pow_eq (n : ℕ) :
    ((1 - C (3 / 2 : ℂ) * X) ^ n).shiftedCircleSupNorm ((2 / 3 : ℝ) : ℂ) (1 / 3) =
      (1 / 2 : ℝ) ^ n := by
  have h := shiftedCircleSupNorm_one_sub_div_mul_X_pow_eq (p := 2 / 3) (by norm_num) (by norm_num) n
  have h1 : ((1 / (2 / 3) : ℝ) : ℂ) = (3 / 2 : ℂ) := by push_cast; norm_num
  have h2 : (1 : ℝ) - 2 / 3 = 1 / 3 := by norm_num
  have h3 : (1 / 3 : ℝ) / (2 / 3) = 1 / 2 := by norm_num
  rwa [h1, h2, h3] at h

end Polynomial
