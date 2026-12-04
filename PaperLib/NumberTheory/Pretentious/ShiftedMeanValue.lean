module

public import PaperLib.NumberTheory.Pretentious.Basic

import PaperLib.NumberTheory.Pretentious.Halasz
import PaperLib.NumberTheory.Pretentious.HalaszMeanValue
import PaperLib.NumberTheory.Pretentious.PrimePhaseAveraging
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.SumCoeff
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Shifted Mellin–Plancherel Dyadic Mean-Value Bound

Proves the shifted Mellin–Plancherel $L^2$ identity and cosine-repulsion dyadic $L^1$ mean-value
bound for the shifted difference
$$\Delta(u) := \sum_{1 \le n \le u} f(n) - (x/y)^{1 + i t_1} \sum_{1 \le n \le u y / x} f(n)$$
of a $1$-bounded completely multiplicative function $f : \mathrm{ArithmeticFunction}\,\mathbb{C}$,
used in `PaperLib.NumberTheory.Pretentious.MultiplicativeLipschitz` (`[GSDecay, Thm. 1]`).

## Main declarations

* `Pretentious.dyadic_integral_norm_shifted_diff_le`
-/

@[expose] public section

open Complex Real Filter Finset MeasureTheory
open scoped BigOperators Topology ComplexConjugate FourierTransform

namespace Pretentious

/-! ### Section 1: Elementary estimates and cosine-repulsion $L$-series bounds -/

section HelpersAndRepulsion

private noncomputable def lipAlpha : ℝ := 1 - 2 / Real.pi

private lemma lipAlpha_gt_third : (1 / 3 : ℝ) < lipAlpha := by
  dsimp only [lipAlpha]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have h : 2 / Real.pi < 2 / 3 := by gcongr
  linarith

private lemma lipAlpha_pos : 0 < lipAlpha := by linarith [lipAlpha_gt_third]

private lemma two_mul_lipAlpha_lt_one : 2 * lipAlpha < 1 := by
  dsimp only [lipAlpha]
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have h : 1 / 2 < 2 / Real.pi := by
    rw [div_lt_div_iff₀ (by norm_num) Real.pi_pos]; linarith
  linarith

private lemma lipAlpha_lt_half : lipAlpha < 1 / 2 := by linarith [two_mul_lipAlpha_lt_one]

private lemma one_add_mul_exp_neg_le {M₀ M : ℝ} (hM₀ : 0 ≤ M₀) (hMM : M₀ ≤ M) :
    (1 + M) * Real.exp (-M) ≤ (1 + M₀) * Real.exp (-M₀) := by
  have hexp : 1 + (M - M₀) ≤ Real.exp (M - M₀) := by linarith [Real.add_one_le_exp (M - M₀)]
  have h1 : 1 + M ≤ (1 + M₀) * Real.exp (M - M₀) := by
    calc 1 + M = (1 + M₀) + (M - M₀) := by ring
      _ ≤ (1 + M₀) * (1 + (M - M₀)) := by nlinarith
      _ ≤ (1 + M₀) * Real.exp (M - M₀) := by gcongr
  calc (1 + M) * Real.exp (-M) ≤ (1 + M₀) * Real.exp (M - M₀) * Real.exp (-M) := by gcongr
    _ = (1 + M₀) * Real.exp (-M₀) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma norm_one_sub_exp_I_mul_le (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ≤ min 2 |θ| := by
  refine le_min ?_ ?_
  · calc ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (Complex.I * (θ : ℂ))‖ := norm_sub_le _ _
      _ = 2 := by
          rw [norm_one, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]; norm_num
  · rw [norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul]
    have h2 : |(2 : ℝ)| = 2 := by norm_num
    have hsin : |Real.sin (θ / 2)| ≤ |θ| / 2 :=
      Real.abs_sin_le_abs.trans_eq (by rw [abs_div, h2])
    rw [h2]; linarith

private lemma norm_one_sub_rpow_shift_le {r V Δt lam L : ℝ} (hr : 1 ≤ r) (hV : 0 < V)
    (hlog : Real.log r ≤ lam * L) :
    ‖(1 : ℂ) - (r : ℂ) ^ ((-(1 / V) : ℝ) + Complex.I * (Δt : ℂ))‖ ≤
      lam * L / V + min 2 (|Δt| * lam * L) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hlog_nn : 0 ≤ Real.log r := Real.log_nonneg hr
  have hcpow : (r : ℂ) ^ ((-(1 / V) : ℝ) + Complex.I * (Δt : ℂ)) =
      ((r ^ (-(1 / V) : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * ((Δt * Real.log r : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
      ← Complex.ofReal_log hr_pos.le, Real.rpow_def_of_pos hr_pos, Complex.ofReal_exp,
      ← Complex.exp_add]
    congr 1; push_cast; ring
  have h1 : 1 - r ^ (-(1 / V) : ℝ) ≤ lam * L / V := by
    have he : 1 - Real.log r / V ≤ r ^ (-(1 / V) : ℝ) := by
      rw [Real.rpow_def_of_pos hr_pos,
        show Real.log r * (-(1 / V)) = -(Real.log r / V) by ring]
      linarith [Real.add_one_le_exp (-(Real.log r / V))]
    calc 1 - r ^ (-(1 / V) : ℝ) ≤ Real.log r / V := by linarith
      _ ≤ lam * L / V := by gcongr
  have hr_pow_le1 : r ^ (-(1 / V) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hr (by rw [neg_nonpos]; exact div_nonneg zero_le_one hV.le)
  have h2 : ‖(1 : ℂ) - Complex.exp (Complex.I * ((Δt * Real.log r : ℝ) : ℂ))‖ ≤
      min 2 (|Δt| * lam * L) := by
    refine (norm_one_sub_exp_I_mul_le _).trans (min_le_min le_rfl ?_)
    rw [abs_mul, abs_of_nonneg hlog_nn, mul_assoc]
    exact mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
  have hsplit : (1 : ℂ) - (r : ℂ) ^ ((-(1 / V) : ℝ) + Complex.I * (Δt : ℂ)) =
      (((1 - r ^ (-(1 / V) : ℝ) : ℝ) : ℂ)) +
        ((r ^ (-(1 / V) : ℝ) : ℝ) : ℂ) *
          ((1 : ℂ) - Complex.exp (Complex.I * ((Δt * Real.log r : ℝ) : ℂ))) := by
    rw [hcpow, Complex.ofReal_sub, Complex.ofReal_one]; ring
  rw [hsplit]
  calc ‖(((1 - r ^ (-(1 / V) : ℝ) : ℝ) : ℂ)) +
          ((r ^ (-(1 / V) : ℝ) : ℝ) : ℂ) *
            ((1 : ℂ) - Complex.exp (Complex.I * ((Δt * Real.log r : ℝ) : ℂ)))‖
      ≤ ‖((1 - r ^ (-(1 / V) : ℝ) : ℝ) : ℂ)‖ +
          ‖((r ^ (-(1 / V) : ℝ) : ℝ) : ℂ)‖ *
            ‖(1 : ℂ) - Complex.exp (Complex.I * ((Δt * Real.log r : ℝ) : ℂ))‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_mul])
    _ = (1 - r ^ (-(1 / V) : ℝ)) + r ^ (-(1 / V) : ℝ) *
          ‖(1 : ℂ) - Complex.exp (Complex.I * ((Δt * Real.log r : ℝ) : ℂ))‖ := by
        rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _)]
    _ ≤ lam * L / V + 1 * min 2 (|Δt| * lam * L) := by gcongr
    _ = lam * L / V + min 2 (|Δt| * lam * L) := by ring

private lemma distanceSq_mono_x {f g : ℕ → ℂ} (hf : ∀ p, Nat.Prime p → ‖f p‖ ≤ 1)
    (hg : ∀ p, Nat.Prime p → ‖g p‖ ≤ 1) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) :
    distanceSq f g x₁ ≤ distanceSq f g x₂ := by
  rw [distanceSq_def, distanceSq_def]
  exact distanceSqOn_mono le_rfl hx (fun p hp ↦ hf p (mem_primesInRange.mp hp).1)
    (fun p hp ↦ hg p (mem_primesInRange.mp hp).1)

private lemma distanceSqOn_le_distanceSq {f g : ℕ → ℂ} (hf : ∀ p, Nat.Prime p → ‖f p‖ ≤ 1)
    (hg : ∀ p, Nat.Prime p → ‖g p‖ ≤ 1) {z x : ℝ} (hz : 0 ≤ z) :
    distanceSqOn f g z x ≤ distanceSq f g x := by
  rw [distanceSq_def]
  exact distanceSqOn_mono hz le_rfl (fun p hp ↦ hf p (mem_primesInRange.mp hp).1)
    (fun p hp ↦ hg p (mem_primesInRange.mp hp).1)


private lemma repulsion_core_lam {V L dt lam : ℝ} (hV_pos : 0 < V) (hV_hi : V ≤ L)
    (hdt_pos : 0 < dt) (hlam0 : 0 < lam) :
    min 2 (dt * lam * L) * (V * (2 * Real.pi / dt / V) ^ (2 * lipAlpha)) ≤
      13 * lam ^ (2 * lipAlpha) * L := by
  have hL_pos : 0 < L := hV_pos.trans_le hV_hi
  have h2a_nn : 0 ≤ 2 * lipAlpha := mul_nonneg zero_le_two lipAlpha_pos.le
  have h1m2a_nn : 0 ≤ 1 - 2 * lipAlpha := by linarith [two_mul_lipAlpha_lt_one]
  have hpi2 : (2 * Real.pi) ^ (2 * lipAlpha) ≤ 2 * Real.pi := by
    have h1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    conv_rhs => rw [← Real.rpow_one (2 * Real.pi)]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith [two_mul_lipAlpha_lt_one])
  have hmain : V * (2 * Real.pi / dt / V) ^ (2 * lipAlpha) ≤
      (2 * Real.pi) ^ (2 * lipAlpha) * L ^ (1 - 2 * lipAlpha) / dt ^ (2 * lipAlpha) := by
    have hdiv : 2 * Real.pi / dt / V = (2 * Real.pi) / dt / V := rfl
    rw [hdiv, Real.div_rpow (div_nonneg (by positivity) hdt_pos.le) hV_pos.le,
      Real.div_rpow (by positivity) hdt_pos.le]
    calc V * ((2 * Real.pi) ^ (2 * lipAlpha) / dt ^ (2 * lipAlpha) / V ^ (2 * lipAlpha))
        = (2 * Real.pi) ^ (2 * lipAlpha) * (V / V ^ (2 * lipAlpha)) / dt ^ (2 * lipAlpha) := by
          ring
      _ = (2 * Real.pi) ^ (2 * lipAlpha) * V ^ (1 - 2 * lipAlpha) / dt ^ (2 * lipAlpha) := by
          rw [Real.rpow_sub hV_pos, Real.rpow_one]
      _ ≤ (2 * Real.pi) ^ (2 * lipAlpha) * L ^ (1 - 2 * lipAlpha) / dt ^ (2 * lipAlpha) := by
          gcongr
  refine (mul_le_mul_of_nonneg_left hmain (le_min zero_le_two (by positivity))).trans ?_
  by_cases hcase : dt * lam * L ≤ 2
  · have hpow_le : dt ^ (1 - 2 * lipAlpha) ≤ (2 / (lam * L)) ^ (1 - 2 * lipAlpha) := by
      apply Real.rpow_le_rpow hdt_pos.le _ h1m2a_nn
      rw [le_div_iff₀ (mul_pos hlam0 hL_pos)]; linarith
    have hdt_eq : dt / dt ^ (2 * lipAlpha) = dt ^ (1 - 2 * lipAlpha) := by
      rw [Real.rpow_sub hdt_pos, Real.rpow_one]
    have hpow2 : (2 : ℝ) ^ (1 - 2 * lipAlpha) ≤ 2 := by
      conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [lipAlpha_pos])
    have hnum : 2 * Real.pi * 2 ≤ 13 := by linarith [Real.pi_lt_d2]
    have hlam_eq : lam / lam ^ (1 - 2 * lipAlpha) = lam ^ (2 * lipAlpha) := by
      calc lam / lam ^ (1 - 2 * lipAlpha)
          = lam ^ (1 : ℝ) / lam ^ (1 - 2 * lipAlpha) := by rw [Real.rpow_one]
        _ = lam ^ (1 - (1 - 2 * lipAlpha)) := (Real.rpow_sub hlam0 _ _).symm
        _ = lam ^ (2 * lipAlpha) := by ring_nf
    have hL_eq : L * L ^ (1 - 2 * lipAlpha) / L ^ (1 - 2 * lipAlpha) = L := by
      have := (Real.rpow_pos_of_pos hL_pos (1 - 2 * lipAlpha)).ne'; field_simp
    calc min 2 (dt * lam * L) *
          ((2 * Real.pi) ^ (2 * lipAlpha) * L ^ (1 - 2 * lipAlpha) / dt ^ (2 * lipAlpha))
        ≤ (dt * lam * L) *
            ((2 * Real.pi) ^ (2 * lipAlpha) * L ^ (1 - 2 * lipAlpha) / dt ^ (2 * lipAlpha)) := by
          gcongr; exact min_le_right _ _
      _ = (2 * Real.pi) ^ (2 * lipAlpha) * lam * L * L ^ (1 - 2 * lipAlpha) *
            (dt / dt ^ (2 * lipAlpha)) := by ring
      _ ≤ (2 * Real.pi) ^ (2 * lipAlpha) * lam * L * L ^ (1 - 2 * lipAlpha) *
            (2 / (lam * L)) ^ (1 - 2 * lipAlpha) := by rw [hdt_eq]; gcongr
      _ = (2 * Real.pi) ^ (2 * lipAlpha) * (2 : ℝ) ^ (1 - 2 * lipAlpha) *
            (lam / lam ^ (1 - 2 * lipAlpha)) *
            (L * L ^ (1 - 2 * lipAlpha) / L ^ (1 - 2 * lipAlpha)) := by
          rw [Real.div_rpow (by norm_num) (mul_pos hlam0 hL_pos).le,
            Real.mul_rpow hlam0.le hL_pos.le]; ring
      _ ≤ (2 * Real.pi * 2) * lam ^ (2 * lipAlpha) * L := by
          rw [hlam_eq, hL_eq]; gcongr
      _ ≤ 13 * lam ^ (2 * lipAlpha) * L := by gcongr
  · push Not at hcase
    have hlamL_pos : 0 < lam * L := mul_pos hlam0 hL_pos
    have hdt_lb : 2 / (lam * L) ≤ dt := (div_le_iff₀ hlamL_pos).mpr (by linarith)
    have hdt_pow : (2 / (lam * L)) ^ (2 * lipAlpha) ≤ dt ^ (2 * lipAlpha) :=
      Real.rpow_le_rpow (div_nonneg zero_le_two hlamL_pos.le) hdt_lb h2a_nn
    have h2a_ge1 : 1 ≤ (2 : ℝ) ^ (2 * lipAlpha) := Real.one_le_rpow (by norm_num) h2a_nn
    have hnum : 2 * ((2 * Real.pi) ^ (2 * lipAlpha) / 2 ^ (2 * lipAlpha)) ≤ 13 := by
      have : (2 * Real.pi) ^ (2 * lipAlpha) / (2 : ℝ) ^ (2 * lipAlpha) ≤ 2 * Real.pi :=
        (div_le_self (by positivity) h2a_ge1).trans hpi2
      linarith [Real.pi_lt_d2]
    have hL_comb : L ^ (2 * lipAlpha) * L ^ (1 - 2 * lipAlpha) = L := by
      rw [← Real.rpow_add hL_pos, show 2 * lipAlpha + (1 - 2 * lipAlpha) = 1 by ring, Real.rpow_one]
    calc min 2 (dt * lam * L) *
          ((2 * Real.pi) ^ (2 * lipAlpha) * L ^ (1 - 2 * lipAlpha) / dt ^ (2 * lipAlpha))
        ≤ 2 * ((2 * Real.pi) ^ (2 * lipAlpha) * L ^ (1 - 2 * lipAlpha) /
            (2 / (lam * L)) ^ (2 * lipAlpha)) := by
          gcongr; exact min_le_left _ _
      _ = 2 * ((2 * Real.pi) ^ (2 * lipAlpha) / 2 ^ (2 * lipAlpha)) *
            lam ^ (2 * lipAlpha) * (L ^ (2 * lipAlpha) * L ^ (1 - 2 * lipAlpha)) := by
          rw [Real.div_rpow (by norm_num) hlamL_pos.le, Real.mul_rpow hlam0.le hL_pos.le]
          field_simp
      _ = (2 * ((2 * Real.pi) ^ (2 * lipAlpha) / 2 ^ (2 * lipAlpha))) *
            (lam ^ (2 * lipAlpha) * L) := by rw [hL_comb]; ring
      _ ≤ 13 * lam ^ (2 * lipAlpha) * L := by
          exact (mul_le_mul_of_nonneg_right hnum (by positivity)).trans_eq (by ring)

private lemma repulsion_core_z0 {V L log_z0 : ℝ} (hV : 0 < V) (hVL : V ≤ L) (hz0 : 0 < log_z0) :
    V * (log_z0 / V) ^ (2 * lipAlpha) * (L / log_z0) ^ lipAlpha ≤
      L * (log_z0 / L) ^ lipAlpha := by
  have hL_pos : 0 < L := hV.trans_le hVL
  have h1m2a_nn : 0 ≤ 1 - 2 * lipAlpha := by linarith [two_mul_lipAlpha_lt_one]
  have h1 : V * (log_z0 / V) ^ (2 * lipAlpha) ≤
      log_z0 ^ (2 * lipAlpha) * L ^ (1 - 2 * lipAlpha) := by
    rw [Real.div_rpow hz0.le hV.le]
    calc V * (log_z0 ^ (2 * lipAlpha) / V ^ (2 * lipAlpha))
        = log_z0 ^ (2 * lipAlpha) * (V / V ^ (2 * lipAlpha)) := by ring
      _ = log_z0 ^ (2 * lipAlpha) * V ^ (1 - 2 * lipAlpha) := by
          rw [Real.rpow_sub hV, Real.rpow_one]
      _ ≤ log_z0 ^ (2 * lipAlpha) * L ^ (1 - 2 * lipAlpha) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hV.le hVL h1m2a_nn) (by positivity)
  have hL_eq : L ^ (1 - 2 * lipAlpha) * L ^ lipAlpha * L ^ lipAlpha = L := by
    rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos,
      show 1 - 2 * lipAlpha + lipAlpha + lipAlpha = 1 by ring, Real.rpow_one]
  have hz_eq : log_z0 ^ (2 * lipAlpha) / log_z0 ^ lipAlpha = log_z0 ^ lipAlpha := by
    rw [← Real.rpow_sub hz0, show 2 * lipAlpha - lipAlpha = lipAlpha by ring]
  calc V * (log_z0 / V) ^ (2 * lipAlpha) * (L / log_z0) ^ lipAlpha
      ≤ (log_z0 ^ (2 * lipAlpha) * L ^ (1 - 2 * lipAlpha)) * (L / log_z0) ^ lipAlpha :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (L ^ (1 - 2 * lipAlpha) * L ^ lipAlpha * L ^ lipAlpha) *
          (log_z0 ^ (2 * lipAlpha) / log_z0 ^ lipAlpha) / L ^ lipAlpha := by
        rw [Real.div_rpow hL_pos.le hz0.le]
        have := (Real.rpow_pos_of_pos hL_pos lipAlpha).ne'; field_simp
    _ = L * (log_z0 / L) ^ lipAlpha := by
        rw [hL_eq, hz_eq, Real.div_rpow hz0.le hL_pos.le]; ring

private lemma exp_norm_LSeries_shift_bound
    {C0 c_cos C_cos : ℝ} (hC0 : 0 < C0) (hc_cos : 0 < c_cos) (hC_cos : 0 < C_cos)
    (hL0 : ∀ {f : ArithmeticFunction ℂ}, f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
      ∀ {v : ℝ}, 2 ≤ v → ∀ t : ℝ,
        ‖LSeries (fun n ↦ f n) (1 + 1 / Real.log v + Complex.I * t)‖ ≤
          C0 * Real.log v * Real.exp (-distanceSq f (archTwist t) v))
    (hcos : ∀ {f : ℕ → ℂ} {t₁ t₂ z x : ℝ},
      (∀ p ∈ primesInRange z x, ‖f p‖ ≤ 1) →
      Real.exp 2 ≤ z → z ≤ x →
      2 * Real.pi ≤ |t₂ - t₁| * Real.log z →
      c_cos * (Real.log (2 + |t₂ - t₁|) + Real.log (Real.log x + 2)) ^ 2 ≤ Real.log z →
      2 * lipAlpha * Real.log (Real.log x / Real.log z) - C_cos ≤
        distanceSqOn f (archTwist t₁) z x + distanceSqOn f (archTwist t₂) z x)
    {f : ArithmeticFunction ℂ} (hf_cm : f.IsCompletelyMultiplicative) (hf : ∀ n, ‖f n‖ ≤ 1)
    {x y lam V t₁ t : ℝ} (hx : 3 ≤ x) (hy : 1 ≤ y) (hyx : y ≤ x)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hxy_lam : Real.log (x / y) ≤ lam * Real.log x)
    (hV_lo : max 2 (16 * c_cos * (Real.log (Real.log x + 2)) ^ 2) ≤ V)
    (hV_hi : V ≤ Real.log x)
    (ht1 : |t₁| ≤ 2 * (Real.log x) ^ 2) (ht : |t| ≤ (Real.log x) ^ 2 / 2)
    (hMx : distanceSq f (archTwist t₁) x ≤
      lipAlpha * Real.log (1 / max lam
        (max 2 (16 * c_cos * (Real.log (Real.log x + 2)) ^ 2) / Real.log x))) :
    let L := Real.log x
    let log_z0 := max 2 (16 * c_cos * (Real.log (L + 2)) ^ 2)
    let r := x / y
    ‖((1 : ℂ) - (r : ℂ) ^ ((-(1 / V) : ℝ) + Complex.I * ((t₁ - t : ℝ) : ℂ))) *
        LSeries (fun n ↦ f n) ((1 + 1 / V : ℝ) + Complex.I * (t : ℂ))‖ ≤
      (14 * C0 * Real.exp C_cos) * L * (lam ^ lipAlpha + (log_z0 / L) ^ lipAlpha) := by
  intro L log_z0 r
  have hV2 : 2 ≤ V := (le_max_left _ _).trans hV_lo
  have hV_pos : 0 < V := by linarith
  have hL_pos : 0 < L := hV_pos.trans_le hV_hi
  have hlogz0_le_V : log_z0 ≤ V := hV_lo
  have hlogz0_ge2 : 2 ≤ log_z0 := le_max_left _ _
  have hlogz0_pos : 0 < log_z0 := by linarith
  have hr1 : 1 ≤ r := (one_le_div (zero_lt_one.trans_le hy)).mpr hyx
  have heV_ge2 : 2 ≤ Real.exp V :=
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
      (Real.exp_le_exp.mpr (by linarith))
  have heV_le_x : Real.exp V ≤ x :=
    (Real.exp_le_exp.mpr hV_hi).trans_eq (Real.exp_log (by linarith))
  have hL_bound : ‖LSeries (fun n ↦ f n) ((1 + 1 / V : ℝ) + Complex.I * (t : ℂ))‖ ≤
      C0 * V * Real.exp (-distanceSq f (archTwist t) (Real.exp V)) := by
    have h := hL0 hf_cm.isMultiplicative hf heV_ge2 t
    rw [Real.log_exp] at h; simpa using h
  have hshift_rew : ‖(1 : ℂ) - (r : ℂ) ^ ((-(1 / V) : ℝ) + Complex.I * ((t₁ - t : ℝ) : ℂ))‖ ≤
      lam * L / V + min 2 (|t - t₁| * lam * L) := by
    simpa [abs_sub_comm] using norm_one_sub_rpow_shift_le hr1 hV_pos (Δt := t₁ - t) hxy_lam
  set δ₁ : ℝ := max lam (log_z0 / L)
  have hδ1_pos : 0 < δ₁ := lt_max_of_lt_left hlam0
  have hexp_Mx_lam : Real.exp (distanceSq f (archTwist t₁) x) ≤ lam ^ (-lipAlpha) := by
    have h1 : distanceSq f (archTwist t₁) x ≤ lipAlpha * Real.log (1 / lam) :=
      hMx.trans (mul_le_mul_of_nonneg_left
        (Real.log_le_log (one_div_pos.mpr hδ1_pos)
          (one_div_le_one_div_of_le hlam0 (le_max_left _ _))) lipAlpha_pos.le)
    rw [Real.rpow_def_of_pos hlam0]
    exact Real.exp_le_exp.mpr (by rw [one_div, Real.log_inv] at h1; linarith)
  have hexp_Mx_z0 : Real.exp (distanceSq f (archTwist t₁) x) ≤ (L / log_z0) ^ lipAlpha := by
    have h1 : distanceSq f (archTwist t₁) x ≤ lipAlpha * Real.log (L / log_z0) := by
      refine hMx.trans (mul_le_mul_of_nonneg_left ?_ lipAlpha_pos.le)
      rw [show L / log_z0 = 1 / (log_z0 / L) by field_simp]
      exact Real.log_le_log (one_div_pos.mpr hδ1_pos)
        (one_div_le_one_div_of_le (div_pos hlogz0_pos hL_pos) (le_max_right _ _))
    rw [Real.rpow_def_of_pos (div_pos hL_pos hlogz0_pos)]
    exact Real.exp_le_exp.mpr (by linarith)
  have hlam_pow : lam ≤ lam ^ lipAlpha := by
    conv_lhs => rw [← Real.rpow_one lam]
    exact Real.rpow_le_rpow_of_exponent_ge hlam0 hlam1 (by linarith [lipAlpha_lt_half])
  have hexp_le1 : Real.exp (-distanceSq f (archTwist t) (Real.exp V)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos, distanceSq_def]
    exact distanceSqOn_nonneg (fun p _ ↦ hf p) (fun p _ ↦ norm_archTwist_le_one t p)
  have hpart1 : (lam * L / V) * (C0 * V * Real.exp (-distanceSq f (archTwist t) (Real.exp V))) ≤
      C0 * L * lam ^ lipAlpha := by
    calc (lam * L / V) * (C0 * V * Real.exp (-distanceSq f (archTwist t) (Real.exp V)))
        ≤ (lam * L / V) * (C0 * V * 1) := by gcongr
      _ = C0 * L * lam := by field_simp
      _ ≤ C0 * L * lam ^ lipAlpha := by gcongr
  have hpart2 : min 2 (|t - t₁| * lam * L) *
        (C0 * V * Real.exp (-distanceSq f (archTwist t) (Real.exp V))) ≤
      13 * C0 * Real.exp C_cos * L * (lam ^ lipAlpha + (log_z0 / L) ^ lipAlpha) := by
    by_cases hsmall_dt : |t - t₁| < 2 * Real.pi / V
    · have hmin : min 2 (|t - t₁| * lam * L) ≤ 2 * Real.pi * lam * L / V :=
        (min_le_right _ _).trans (by
          calc |t - t₁| * lam * L ≤ (2 * Real.pi / V) * lam * L := by gcongr
            _ = 2 * Real.pi * lam * L / V := by ring)
      have h2pi : 2 * Real.pi ≤ 13 := by linarith [Real.pi_lt_four]
      have hec : 1 ≤ Real.exp C_cos := Real.one_le_exp hC_cos.le
      have hadd : lam ^ lipAlpha ≤ lam ^ lipAlpha + (log_z0 / L) ^ lipAlpha :=
        le_add_of_nonneg_right (Real.rpow_nonneg (div_nonneg hlogz0_pos.le hL_pos.le) _)
      calc min 2 (|t - t₁| * lam * L) *
            (C0 * V * Real.exp (-distanceSq f (archTwist t) (Real.exp V)))
          ≤ (2 * Real.pi * lam * L / V) * (C0 * V * 1) := by gcongr
        _ = (2 * Real.pi) * (C0 * L * lam) := by field_simp
        _ ≤ 13 * (C0 * L * lam ^ lipAlpha) := by gcongr
        _ = 13 * C0 * 1 * L * lam ^ lipAlpha := by ring
        _ ≤ 13 * C0 * Real.exp C_cos * L * (lam ^ lipAlpha + (log_z0 / L) ^ lipAlpha) := by
            gcongr
    · push Not at hsmall_dt
      have hdt_pos : 0 < |t - t₁| := lt_of_lt_of_le (by positivity) hsmall_dt
      set log_z : ℝ := max log_z0 (2 * Real.pi / |t - t₁|)
      set z : ℝ := Real.exp log_z
      have hlogz_ge2 : 2 ≤ log_z := hlogz0_ge2.trans (le_max_left _ _)
      have hlogz_le_V : log_z ≤ V := max_le hlogz0_le_V ((div_le_iff₀ hdt_pos).mpr (by
        have := (div_le_iff₀ hV_pos).mp hsmall_dt; linarith))
      have hpi_dtz : 2 * Real.pi ≤ |t - t₁| * log_z := by
        rw [mul_comm |t - t₁| log_z, ← div_le_iff₀ hdt_pos]; exact le_max_right _ _
      have hcut_cos :
          c_cos * (Real.log (2 + |t - t₁|) + Real.log (Real.log (Real.exp V) + 2)) ^ 2 ≤
            Real.log z := by
        rw [Real.log_exp, Real.log_exp]
        refine le_trans ?_ (le_max_left _ _)
        refine le_trans ?_ (le_max_right (2 : ℝ) _)
        have hdt_le : |t - t₁| ≤ 3 * L ^ 2 := by
          have h1 : |t - t₁| ≤ |t| + |t₁| := abs_sub t t₁
          have hL2 : (L ^ 2 / 2 : ℝ) + 2 * L ^ 2 ≤ 3 * L ^ 2 := by nlinarith [sq_nonneg L]
          linarith
        have hpoly : 2 + |t - t₁| ≤ (L + 2) ^ 3 := by
          nlinarith [sq_nonneg L, pow_nonneg hL_pos.le 3]
        have hlog_dt : Real.log (2 + |t - t₁|) ≤ 3 * Real.log (L + 2) := by
          calc Real.log (2 + |t - t₁|) ≤ Real.log ((L + 2) ^ 3) :=
                Real.log_le_log (by positivity) hpoly
            _ = 3 * Real.log (L + 2) := by rw [Real.log_pow]; norm_num
        have hlog_V : Real.log (V + 2) ≤ Real.log (L + 2) :=
          Real.log_le_log (by positivity) (by linarith)
        have hsum_nn : 0 ≤ Real.log (2 + |t - t₁|) + Real.log (V + 2) :=
          add_nonneg (Real.log_nonneg (by linarith [abs_nonneg (t - t₁)]))
            (Real.log_nonneg (by linarith))
        calc c_cos * (Real.log (2 + |t - t₁|) + Real.log (V + 2)) ^ 2
            ≤ c_cos * (4 * Real.log (L + 2)) ^ 2 := by gcongr; linarith
          _ = 16 * c_cos * (Real.log (L + 2)) ^ 2 := by ring
      have hcos_app := hcos (f := fun n ↦ f n) (t₁ := t) (t₂ := t₁) (z := z) (x := Real.exp V)
        (fun p _ ↦ hf p) (Real.exp_le_exp.mpr hlogz_ge2) (Real.exp_le_exp.mpr hlogz_le_V)
        (by rw [Real.log_exp, abs_sub_comm]; exact hpi_dtz)
        (by rw [abs_sub_comm]; exact hcut_cos)
      rw [Real.log_exp, Real.log_exp] at hcos_app
      have hd_t1_le : distanceSqOn f (archTwist t₁) z (Real.exp V) ≤
          distanceSq f (archTwist t₁) x :=
        (distanceSqOn_le_distanceSq (fun p _ ↦ hf p) (fun p _ ↦ norm_archTwist_le_one t₁ p)
          (Real.exp_pos _).le).trans (distanceSq_mono_x (fun p _ ↦ hf p)
            (fun p _ ↦ norm_archTwist_le_one t₁ p) heV_le_x)
      have hd_t_le : distanceSqOn f (archTwist t) z (Real.exp V) ≤
          distanceSq f (archTwist t) (Real.exp V) :=
        distanceSqOn_le_distanceSq (fun p _ ↦ hf p) (fun p _ ↦ norm_archTwist_le_one t p)
          (Real.exp_pos _).le
      have hexp_dt : Real.exp (-distanceSq f (archTwist t) (Real.exp V)) ≤
          Real.exp C_cos * Real.exp (distanceSq f (archTwist t₁) x) *
            (log_z / V) ^ (2 * lipAlpha) := by
        have hneg : -distanceSq f (archTwist t) (Real.exp V) ≤
            C_cos + distanceSq f (archTwist t₁) x + (2 * lipAlpha) * Real.log (log_z / V) := by
          have hlog_inv : -Real.log (V / log_z) = Real.log (log_z / V) := by
            rw [← Real.log_inv (V / log_z), inv_div]
          have hmul_log : 2 * lipAlpha * Real.log (log_z / V) =
              -(2 * lipAlpha * Real.log (V / log_z)) := by rw [← hlog_inv]; ring
          linarith
        calc Real.exp (-distanceSq f (archTwist t) (Real.exp V))
            ≤ Real.exp (C_cos + distanceSq f (archTwist t₁) x +
                (2 * lipAlpha) * Real.log (log_z / V)) := Real.exp_le_exp.mpr hneg
          _ = Real.exp C_cos * Real.exp (distanceSq f (archTwist t₁) x) *
                Real.exp ((2 * lipAlpha) * Real.log (log_z / V)) := by
              rw [Real.exp_add, Real.exp_add]
          _ = Real.exp C_cos * Real.exp (distanceSq f (archTwist t₁) x) *
                (log_z / V) ^ (2 * lipAlpha) := by
              rw [mul_comm (2 * lipAlpha), ← Real.rpow_def_of_pos (div_pos (by linarith) hV_pos)]
      have hfactor_bd : min 2 (|t - t₁| * lam * L) * (V * (log_z / V) ^ (2 * lipAlpha)) *
            Real.exp (distanceSq f (archTwist t₁) x) ≤
          13 * L * (lam ^ lipAlpha + (log_z0 / L) ^ lipAlpha) := by
        rcases le_max_iff.mp (le_rfl : log_z ≤ max log_z0 (2 * Real.pi / |t - t₁|)) with hlz | hlz
        · rw [le_antisymm hlz (le_max_left _ _)]
          have hcore_z0 := mul_le_mul_of_nonneg_left
            (repulsion_core_z0 hV_pos hV_hi hlogz0_pos) zero_le_two
          have hadd : (log_z0 / L) ^ lipAlpha ≤ lam ^ lipAlpha + (log_z0 / L) ^ lipAlpha :=
            le_add_of_nonneg_left (Real.rpow_nonneg hlam0.le _)
          calc min 2 (|t - t₁| * lam * L) * (V * (log_z0 / V) ^ (2 * lipAlpha)) *
                Real.exp (distanceSq f (archTwist t₁) x)
              ≤ 2 * (V * (log_z0 / V) ^ (2 * lipAlpha)) * (L / log_z0) ^ lipAlpha := by
                gcongr; exact min_le_left _ _
            _ = 2 * (V * (log_z0 / V) ^ (2 * lipAlpha) * (L / log_z0) ^ lipAlpha) := by ring
            _ ≤ 2 * (L * (log_z0 / L) ^ lipAlpha) := hcore_z0
            _ ≤ 13 * (L * (lam ^ lipAlpha + (log_z0 / L) ^ lipAlpha)) := by
                refine mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left hadd hL_pos.le)
                  (by positivity) (by norm_num)
            _ = 13 * L * (lam ^ lipAlpha + (log_z0 / L) ^ lipAlpha) := by ring
        · rw [le_antisymm hlz (le_max_right _ _)]
          have hcore := repulsion_core_lam hV_pos hV_hi hdt_pos hlam0
          calc min 2 (|t - t₁| * lam * L) *
                (V * (2 * Real.pi / |t - t₁| / V) ^ (2 * lipAlpha)) *
                Real.exp (distanceSq f (archTwist t₁) x)
              ≤ (13 * lam ^ (2 * lipAlpha) * L) * lam ^ (-lipAlpha) :=
                mul_le_mul hcore hexp_Mx_lam (Real.exp_pos _).le (by positivity)
            _ = 13 * L * (lam ^ (2 * lipAlpha) * lam ^ (-lipAlpha)) := by ring
            _ = 13 * L * lam ^ lipAlpha := by
                rw [← Real.rpow_add hlam0, show 2 * lipAlpha + -lipAlpha = lipAlpha by ring]
            _ ≤ 13 * L * (lam ^ lipAlpha + (log_z0 / L) ^ lipAlpha) := by
                gcongr; exact le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _)
      calc min 2 (|t - t₁| * lam * L) *
            (C0 * V * Real.exp (-distanceSq f (archTwist t) (Real.exp V)))
          ≤ min 2 (|t - t₁| * lam * L) *
              (C0 * V * (Real.exp C_cos * Real.exp (distanceSq f (archTwist t₁) x) *
                (log_z / V) ^ (2 * lipAlpha))) := by gcongr
        _ = C0 * Real.exp C_cos *
              (min 2 (|t - t₁| * lam * L) * (V * (log_z / V) ^ (2 * lipAlpha)) *
                Real.exp (distanceSq f (archTwist t₁) x)) := by ring
        _ ≤ C0 * Real.exp C_cos * (13 * L * (lam ^ lipAlpha + (log_z0 / L) ^ lipAlpha)) := by
            gcongr
        _ = 13 * C0 * Real.exp C_cos * L * (lam ^ lipAlpha + (log_z0 / L) ^ lipAlpha) := by ring
  calc ‖((1 : ℂ) - (r : ℂ) ^ ((-(1 / V) : ℝ) + Complex.I * ((t₁ - t : ℝ) : ℂ))) *
          LSeries (fun n ↦ f n) ((1 + 1 / V : ℝ) + Complex.I * (t : ℂ))‖
      = ‖(1 : ℂ) - (r : ℂ) ^ ((-(1 / V) : ℝ) + Complex.I * ((t₁ - t : ℝ) : ℂ))‖ *
          ‖LSeries (fun n ↦ f n) ((1 + 1 / V : ℝ) + Complex.I * (t : ℂ))‖ := norm_mul _ _
    _ ≤ (lam * L / V + min 2 (|t - t₁| * lam * L)) *
          (C0 * V * Real.exp (-distanceSq f (archTwist t) (Real.exp V))) :=
        mul_le_mul hshift_rew hL_bound (norm_nonneg _) (by positivity)
    _ = (lam * L / V) * (C0 * V * Real.exp (-distanceSq f (archTwist t) (Real.exp V))) +
          min 2 (|t - t₁| * lam * L) *
            (C0 * V * Real.exp (-distanceSq f (archTwist t) (Real.exp V))) := by ring
    _ ≤ C0 * L * lam ^ lipAlpha +
          13 * C0 * Real.exp C_cos * L * (lam ^ lipAlpha + (log_z0 / L) ^ lipAlpha) :=
        add_le_add hpart1 hpart2
    _ ≤ (14 * C0 * Real.exp C_cos) * L * (lam ^ lipAlpha + (log_z0 / L) ^ lipAlpha) := by
        have hec : 1 ≤ Real.exp C_cos := Real.one_le_exp hC_cos.le
        have hadd : lam ^ lipAlpha ≤ lam ^ lipAlpha + (log_z0 / L) ^ lipAlpha :=
          le_add_of_nonneg_right (Real.rpow_nonneg (div_nonneg hlogz0_pos.le hL_pos.le) _)
        have hC0_lam : C0 * L * lam ^ lipAlpha ≤
            C0 * Real.exp C_cos * L * (lam ^ lipAlpha + (log_z0 / L) ^ lipAlpha) := by
          calc C0 * L * lam ^ lipAlpha = C0 * 1 * L * lam ^ lipAlpha := by ring
            _ ≤ C0 * Real.exp C_cos * L * (lam ^ lipAlpha + (log_z0 / L) ^ lipAlpha) := by gcongr
        linarith

end HelpersAndRepulsion

/-! ### Section 2: Dyadic Mellin–Plancherel bound and shifted comparison (`[GSDecay, Thm. 1]`) -/

section DyadicMellinAndThm1

private lemma integral_norm_LSeries_vonMangoldt_div_sq_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {σ : ℝ} (hσ : 1 < σ) :
    Integrable (fun t : ℝ ↦ ‖LSeries (fun n ↦ f n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
        ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2) volume ∧
      ∫ t : ℝ, ‖LSeries (fun n ↦ f n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
          ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 ≤
        36 * Real.pi / (σ - 1) := by
  let a : ℕ → ℂ := fun n ↦ f n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
  have hlog4 : Real.log 4 + 4 ≤ 6 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num; linarith [Real.log_two_lt_d9]
  have hsum_psi : ∀ x : ℝ, 0 ≤ x → ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖a n‖ ≤ 6 * x := fun x hx ↦ by
    have hIcc : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖a n‖
        ≤ ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n := by
          rw [hIcc]; refine Finset.sum_le_sum fun n _ ↦ ?_
          dsimp only [a]; rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (hf n)
      _ = Chebyshev.psi x := rfl
      _ ≤ 6 * x := (Chebyshev.psi_le_const_mul_self hx).trans
          (mul_le_mul_of_nonneg_right hlog4 hx)
  have ha_sum : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ‖a k‖ ≤
      6 * (1 + Real.log (max 1 (n : ℝ))) * n := fun n ↦ by
    have h1 := hsum_psi (n : ℝ) (Nat.cast_nonneg n); rw [Nat.floor_natCast] at h1
    nlinarith [Real.log_nonneg (le_max_left (1 : ℝ) (n : ℝ)), Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨hInt, hEq⟩ := mellin_plancherel_of_sum_le (by norm_num) ha_sum hσ
  refine ⟨hInt, ?_⟩
  rw [hEq]
  have hint2 : IntegrableOn (fun u : ℝ ↦ 36 * Real.exp (-(2 * (σ - 1)) * u))
      (Set.Ioi 0) volume := (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul 36
  have hmeas1 : AEStronglyMeasurable
      (fun u : ℝ ↦ ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a n‖ ^ 2 * Real.exp (-2 * σ * u))
      (volume.restrict (Set.Ioi 0)) :=
    ((((measurable_of_countable (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, a n)).comp
      (Monotone.measurable fun _ _ h ↦ Nat.floor_mono (Real.exp_le_exp.mpr h))).norm.pow_const 2)
      |>.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
  have hpt : ∀ u : ℝ, ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a n‖ ^ 2 * Real.exp (-2 * σ * u) ≤
      36 * Real.exp (-(2 * (σ - 1)) * u) := fun u ↦ by
    have hS : ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a n‖ ≤ 6 * Real.exp u :=
      (norm_sum_le _ _).trans (hsum_psi (Real.exp u) (Real.exp_pos u).le)
    have hS2 : ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a n‖ ^ 2 ≤ (6 * Real.exp u) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a n),
        Real.exp_pos u]) hS
    exact (mul_le_mul_of_nonneg_right hS2 (Real.exp_pos _).le).trans_eq (by
      rw [mul_pow, sq (Real.exp u), mul_assoc, ← Real.exp_add, ← Real.exp_add]
      norm_num; ring)
  have hle := MeasureTheory.setIntegral_mono_on (hint2.mono' hmeas1 (.of_forall fun u ↦ by
    rw [Real.norm_of_nonneg (by positivity)]; exact hpt u)) hint2 measurableSet_Ioi fun u _ ↦ hpt u
  have heval : ∫ u in Set.Ioi (0 : ℝ), 36 * Real.exp (-(2 * (σ - 1)) * u) = 18 / (σ - 1) := by
    rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]; simp; ring
  calc 2 * Real.pi * ∫ u in Set.Ioi (0 : ℝ),
        ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, a n‖ ^ 2 * Real.exp (-2 * σ * u)
      ≤ 2 * Real.pi * (18 / (σ - 1)) := by
        rw [← heval]; exact mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 36 * Real.pi / (σ - 1) := by ring

private lemma integrable_ite_exp_neg {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : ℝ ↦ if 0 ≤ u then Real.exp (-c * u) else 0) volume := by
  have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-c * u)) (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have heq : (fun u : ℝ ↦ if 0 ≤ u then Real.exp (-c * u) else 0) =ᵐ[volume]
      (Set.Ioi (0 : ℝ)).indicator (fun u : ℝ ↦ Real.exp (-c * u)) := by
    filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({0} : Set ℝ) = 0)] with u hu
    change u ≠ 0 at hu
    by_cases hpos : 0 < u
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hpos), ite_eq_left hpos.le]
    · rw [Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from hpos),
        ite_eq_right (not_le.mpr (lt_of_le_of_ne (not_lt.mp hpos) hu))]
  exact ((MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mpr h1).congr heq.symm

private lemma shifted_mellin_plancherel_logMul {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {r t₁ σ : ℝ} (hr : 1 ≤ r) (hσ : 1 < σ) :
    let a : ℕ → ℂ := fun n ↦ f n * ((Real.log (n : ℝ) : ℝ) : ℂ)
    let S_log : ℝ → ℂ := fun u ↦ ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n
    let 𝒟 : ℝ → ℂ := fun u ↦ S_log u - (r : ℂ) ^ (1 + Complex.I * (t₁ : ℂ)) * S_log (u / r)
    IntegrableOn (fun v : ℝ ↦ ‖𝒟 (Real.exp v)‖ ^ 2 * Real.exp (-2 * σ * v)) (Set.Ioi 0) volume ∧
      Integrable (fun t : ℝ ↦
        ‖((1 : ℂ) - (r : ℂ) ^ ((1 : ℂ) + Complex.I * (t₁ : ℂ) -
          ((σ : ℂ) + Complex.I * (t : ℂ)))) * LSeries a ((σ : ℂ) + Complex.I * (t : ℂ)) /
          ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2) volume ∧
      ∫ t : ℝ,
        ‖((1 : ℂ) - (r : ℂ) ^ ((1 : ℂ) + Complex.I * (t₁ : ℂ) -
          ((σ : ℂ) + Complex.I * (t : ℂ)))) * LSeries a ((σ : ℂ) + Complex.I * (t : ℂ)) /
          ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 =
        2 * Real.pi * ∫ v in Set.Ioi (0 : ℝ), ‖𝒟 (Real.exp v)‖ ^ 2 * Real.exp (-2 * σ * v) := by
  intro a S_log 𝒟
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hε : 0 < (σ - 1) / 2 := by linarith
  let g₁ : ℝ → ℂ := fun v ↦
    if 0 ≤ v then S_log (Real.exp v) * ((Real.exp (-σ * v) : ℝ) : ℂ) else 0
  let rc : ℂ := (r : ℂ) ^ ((1 : ℂ) + Complex.I * (t₁ : ℂ) - (σ : ℂ))
  let g : ℝ → ℂ := fun v ↦ g₁ v - rc * g₁ (v - Real.log r)
  have hS_meas : Measurable S_log :=
    (measurable_of_countable (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, a n)).comp
      (Monotone.measurable fun _ _ h ↦ Nat.floor_mono h)
  have hg₁_meas : AEStronglyMeasurable g₁ volume :=
    (Measurable.ite measurableSet_Ici ((hS_meas.comp Real.measurable_exp).mul
      (Complex.continuous_ofReal.measurable.comp
        (Real.measurable_exp.comp (measurable_const.mul measurable_id))))
      measurable_const).aestronglyMeasurable
  set Cg : ℝ := 1 / ((σ - 1) / 2)
  have hg₁_norm : ∀ v : ℝ, ‖g₁ v‖ ≤ if 0 ≤ v then Cg * Real.exp (-((σ - 1) / 2) * v) else 0 :=
    fun v ↦ by
      dsimp only [g₁]; split_ifs with hv
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hS : ‖S_log (Real.exp v)‖ ≤ v * Real.exp v := by
          calc ‖S_log (Real.exp v)‖ ≤ ∑ n ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, ‖a n‖ := norm_sum_le _ _
            _ ≤ ∑ _ ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, v := Finset.sum_le_sum fun n hn ↦ by
                have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
                have hnv : (n : ℝ) ≤ Real.exp v :=
                  (Nat.le_floor_iff (Real.exp_pos v).le).mp (Finset.mem_Icc.mp hn).2
                dsimp only [a]; rw [norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (Real.log_nonneg hn1)]
                exact (mul_le_of_le_one_left (Real.log_nonneg hn1) (hf n)).trans
                  ((Real.log_le_log (by positivity) hnv).trans_eq (Real.log_exp v))
            _ = (⌊Real.exp v⌋₊ : ℝ) * v := by simp
            _ ≤ Real.exp v * v := mul_le_mul_of_nonneg_right (Nat.floor_le (Real.exp_pos v).le) hv
            _ = v * Real.exp v := mul_comm _ _
        have hv_exp : v ≤ Cg * Real.exp (((σ - 1) / 2) * v) := by
          have h1 := Real.add_one_le_exp (((σ - 1) / 2) * v)
          dsimp only [Cg]; rw [one_div_mul_eq_div, le_div_iff₀ hε]; linarith
        calc ‖S_log (Real.exp v)‖ * Real.exp (-σ * v)
            ≤ (Cg * Real.exp (((σ - 1) / 2) * v) * Real.exp v) * Real.exp (-σ * v) := by
              gcongr; exact hS.trans (mul_le_mul_of_nonneg_right hv_exp (Real.exp_pos v).le)
          _ = Cg * Real.exp (-((σ - 1) / 2) * v) := by
              rw [mul_assoc (Cg * _), mul_assoc Cg, ← Real.exp_add, ← Real.exp_add]
              congr 2; ring
      · simp
  have hg₁_int : Integrable g₁ volume :=
    Integrable.mono' ((integrable_ite_exp_neg hε).const_mul Cg) hg₁_meas (.of_forall fun v ↦ by
      have h1 := hg₁_norm v; split_ifs with hv
      · simpa [ite_eq_left hv] using h1
      · simpa [ite_eq_right hv] using h1)
  have hg₁_L2 : MemLp g₁ 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hg₁_meas).mpr ?_
    refine Integrable.mono' ((integrable_ite_exp_neg (c := σ - 1) (by linarith)).const_mul (Cg ^ 2))
      (hg₁_meas.norm.pow 2) (.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := hg₁_norm v; split_ifs with hv
    · rw [ite_eq_left hv] at h1
      exact (sq_le_sq' (by linarith [norm_nonneg (g₁ v),
        show 0 ≤ Cg * Real.exp (-((σ - 1) / 2) * v) by positivity]) h1).trans_eq
        (by rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring)
    · rw [ite_eq_right hv] at h1; simp [le_antisymm h1 (norm_nonneg _)]
  have hg_int : Integrable g volume :=
    hg₁_int.sub ((hg₁_int.comp_sub_right (Real.log r)).const_mul rc)
  have hg_L2 : MemLp g 2 volume :=
    hg₁_L2.sub ((hg₁_L2.comp_measurePreserving
      (MeasureTheory.measurePreserving_sub_right volume (Real.log r))).const_mul rc)
  have hg₁_fourier : ∀ t : ℝ,
      ∫ y : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) * g₁ y =
        LSeries a ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ : ℂ) + Complex.I * (t : ℂ)) := fun t ↦ by
    set s : ℂ := (σ : ℂ) + Complex.I * (t : ℂ)
    have hs_re : 1 + (σ - 1) / 2 < s.re := by
      have hs_eq : s.re = σ := by simp [s]
      linarith
    have hs_ne : s ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [s] at this; linarith
    have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ‖a k‖) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (1 + (σ - 1) / 2) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1 / ((σ - 1) / 2), Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
        Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
      have hlog_le : Real.log (n : ℝ) ≤ (1 / ((σ - 1) / 2)) * (n : ℝ) ^ ((σ - 1) / 2) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos ((σ - 1) / 2))
        rw [Real.log_rpow hn_pos] at h1; rw [one_div_mul_eq_div, le_div_iff₀ hε]; linarith
      calc ∑ k ∈ Finset.Icc 1 n, ‖a k‖ ≤ ∑ _ ∈ Finset.Icc 1 n, Real.log (n : ℝ) :=
            Finset.sum_le_sum fun k hk ↦ by
              have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
              have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
              dsimp only [a]; rw [norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (Real.log_nonneg hk1)]
              exact (mul_le_of_le_one_left (Real.log_nonneg hk1) (hf k)).trans
                (Real.log_le_log (by positivity) hkn)
        _ = Real.log (n : ℝ) * (n : ℝ) := by simp [mul_comm]
        _ ≤ (1 / ((σ - 1) / 2)) * (n : ℝ) ^ ((σ - 1) / 2) * (n : ℝ) := by gcongr
        _ = (1 / ((σ - 1) / 2)) * (n : ℝ) ^ (1 + (σ - 1) / 2) := by
            rw [mul_assoc, ← Real.rpow_add_one hn_pos.ne', add_comm ((σ - 1) / 2) 1]
    have hL := LSeries_eq_mul_integral' a (by linarith : (0 : ℝ) ≤ 1 + (σ - 1) / 2) hs_re hO
    have hLs : LSeries a s / s =
        ∫ u in Set.Ioi (1 : ℝ), S_log u * (u : ℂ) ^ (-(s + 1)) := by
      rw [hL, mul_div_cancel_left₀ _ hs_ne]
    rw [hLs]
    have himg : Real.exp '' Set.Ioi (0 : ℝ) = Set.Ioi (1 : ℝ) := by
      ext y; simp only [Set.mem_image, Set.mem_Ioi]
      exact ⟨fun ⟨_, hu, h⟩ ↦ h ▸ Real.one_lt_exp_iff.mpr hu,
        fun hy ↦ ⟨Real.log y, Real.log_pos hy, Real.exp_log (zero_lt_one.trans hy)⟩⟩
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
    have hlhs : ∫ y : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) * g₁ y =
        ∫ y in Set.Ioi (0 : ℝ), Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) * g₁ y := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({0} : Set ℝ) = 0)] with u hu
      change u ≠ 0 at hu
      by_cases hpos : 0 < u
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hpos)]
      · rw [Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from hpos)]
        simp [g₁, not_le.mpr (lt_of_le_of_ne (not_lt.mp hpos) hu)]
    rw [hlhs]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [abs_of_pos (Real.exp_pos u), Complex.real_smul]
    simp only [g₁, ite_eq_left hu0]
    have hpow : ((Real.exp u : ℝ) : ℂ) * ((Real.exp u : ℝ) : ℂ) ^ (-(s + 1)) =
        Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) * ((Real.exp (-σ * u) : ℝ) : ℂ) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
        ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, Complex.ofReal_exp,
        Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; dsimp only [s]; push_cast; ring
    rw [mul_left_comm ((Real.exp u : ℝ) : ℂ), hpow, mul_left_comm]
  have hg_fourier : ∀ t : ℝ,
      ∫ y : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) * g y =
        ((1 : ℂ) - (r : ℂ) ^ ((1 : ℂ) + Complex.I * (t₁ : ℂ) -
          ((σ : ℂ) + Complex.I * (t : ℂ)))) *
          LSeries a ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ : ℂ) + Complex.I * (t : ℂ)) := fun t ↦ by
    have hint1 : Integrable (fun y : ℝ ↦
        Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) * g₁ y) volume := by
      refine hg₁_int.norm.mono' (AEStronglyMeasurable.mul (by fun_prop) hg₁_meas)
        (.of_forall fun y ↦ ?_)
      have hnorm : ‖Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))‖ = 1 := by
        rw [show -(Complex.I * (t : ℂ) * (y : ℂ)) = ((-(t * y) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hnorm, one_mul]
    have hint2 : Integrable (fun y : ℝ ↦
        Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) * (rc * g₁ (y - Real.log r))) volume := by
      refine ((hg₁_int.comp_sub_right (Real.log r)).const_mul rc).norm.mono'
        (AEStronglyMeasurable.mul (by fun_prop) (AEStronglyMeasurable.const_mul
          ((hg₁_int.comp_sub_right (Real.log r)).aestronglyMeasurable) _))
        (.of_forall fun y ↦ ?_)
      have hnorm : ‖Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))‖ = 1 := by
        rw [show -(Complex.I * (t : ℂ) * (y : ℂ)) = ((-(t * y) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hnorm, one_mul]
    have hsplit : (fun y : ℝ ↦ Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) * g y) =
        fun y : ℝ ↦ Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) * g₁ y -
          Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) * (rc * g₁ (y - Real.log r)) := by
      ext y; dsimp only [g]; ring
    have htrans : ∫ y : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) *
          (rc * g₁ (y - Real.log r)) =
        (r : ℂ) ^ ((1 : ℂ) + Complex.I * (t₁ : ℂ) - ((σ : ℂ) + Complex.I * (t : ℂ))) *
          ∫ w : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (w : ℂ))) * g₁ w := by
      have hrew : (fun y : ℝ ↦ Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) *
            (rc * g₁ (y - Real.log r))) =
          fun y : ℝ ↦ (rc * Complex.exp (-(Complex.I * (t : ℂ) * (Real.log r : ℂ)))) *
            (Complex.exp (-(Complex.I * (t : ℂ) * ((y - Real.log r : ℝ) : ℂ))) *
              g₁ (y - Real.log r)) := by
        ext y
        have hexp : Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) =
            Complex.exp (-(Complex.I * (t : ℂ) * (Real.log r : ℂ))) *
              Complex.exp (-(Complex.I * (t : ℂ) * ((y - Real.log r : ℝ) : ℂ))) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      rw [hrew, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_sub_right_eq_self
          (fun w : ℝ ↦ Complex.exp (-(Complex.I * (t : ℂ) * (w : ℂ))) * g₁ w) (Real.log r)]
      congr 1; dsimp only [rc]
      have hexp_r : Complex.exp (-(Complex.I * (t : ℂ) * (Real.log r : ℂ))) =
          (r : ℂ) ^ (-(Complex.I * (t : ℂ))) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
          ← Complex.ofReal_log hr_pos.le]; congr 1; ring
      rw [hexp_r, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
      congr 1; ring
    rw [hsplit, MeasureTheory.integral_sub hint1 hint2, htrans, hg₁_fourier t]; ring
  have hae_g : ∀ᵐ v ∂volume, v ≠ 0 →
      (Set.Ioi (0 : ℝ)).indicator (fun v ↦ ‖𝒟 (Real.exp v)‖ ^ 2 * Real.exp (-2 * σ * v)) v =
        ‖g v‖ ^ 2 := by
    filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({0} : Set ℝ) = 0)] with v hv _
    have hlogr_nn : 0 ≤ Real.log r := Real.log_nonneg hr
    by_cases hpos : 0 < v
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hpos)]
      have hg_eq : g v = 𝒟 (Real.exp v) * ((Real.exp (-σ * v) : ℝ) : ℂ) := by
        dsimp only [g, g₁, 𝒟, rc]; rw [ite_eq_left hpos.le]
        by_cases hvr : 0 ≤ v - Real.log r
        · rw [ite_eq_left hvr, Real.exp_sub, Real.exp_log hr_pos]
          have hpow1 : (r : ℂ) ^ ((1 : ℂ) + Complex.I * (t₁ : ℂ) - (σ : ℂ)) *
              ((Real.exp (-σ * (v - Real.log r)) : ℝ) : ℂ) =
              (r : ℂ) ^ (1 + Complex.I * (t₁ : ℂ)) * ((Real.exp (-σ * v) : ℝ) : ℂ) := by
            have hr_neg : (r : ℂ) ^ (-(σ : ℂ)) = ((Real.exp (-σ * Real.log r) : ℝ) : ℂ) := by
              rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
                ← Complex.ofReal_log hr_pos.le, Complex.ofReal_exp]
              congr 1; push_cast; ring
            rw [show (1 : ℂ) + Complex.I * (t₁ : ℂ) - (σ : ℂ) =
                  (1 + Complex.I * (t₁ : ℂ)) + (-(σ : ℂ)) by ring,
              Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), hr_neg, mul_assoc,
              ← Complex.ofReal_mul, ← Real.exp_add]
            congr 3; ring
          calc S_log (Real.exp v) * ((Real.exp (-σ * v) : ℝ) : ℂ) -
                (r : ℂ) ^ ((1 : ℂ) + Complex.I * (t₁ : ℂ) - (σ : ℂ)) *
                  (S_log (Real.exp v / r) * ((Real.exp (-σ * (v - Real.log r)) : ℝ) : ℂ))
              = S_log (Real.exp v) * ((Real.exp (-σ * v) : ℝ) : ℂ) -
                  S_log (Real.exp v / r) * ((r : ℂ) ^ ((1 : ℂ) + Complex.I * (t₁ : ℂ) - (σ : ℂ)) *
                    ((Real.exp (-σ * (v - Real.log r)) : ℝ) : ℂ)) := by ring
            _ = (S_log (Real.exp v) - (r : ℂ) ^ (1 + Complex.I * (t₁ : ℂ)) *
                  S_log (Real.exp v / r)) * ((Real.exp (-σ * v) : ℝ) : ℂ) := by
                rw [hpow1]; ring
        · push Not at hvr
          rw [ite_eq_right (not_le.mpr hvr), mul_zero, sub_zero]
          have hfl : ⌊Real.exp v / r⌋₊ = 0 := Nat.floor_eq_zero.mpr (by
            rw [div_lt_one hr_pos]
            calc Real.exp v < Real.exp (Real.log r) := Real.exp_lt_exp.mpr (by linarith)
              _ = r := Real.exp_log hr_pos)
          have hS0 : S_log (Real.exp v / r) = 0 := by dsimp only [S_log]; simp [hfl]
          rw [hS0, mul_zero, sub_zero]
      rw [hg_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
      congr 1; rw [sq, ← Real.exp_add]; congr 1; ring
    · rw [Set.indicator_of_notMem (show v ∉ Set.Ioi (0 : ℝ) from hpos)]
      have hv_lt : v < 0 := lt_of_le_of_ne (not_lt.mp hpos) hv
      have hvr_lt : ¬ Real.log r ≤ v := by linarith
      simp [g, g₁, ite_eq_right (not_le.mpr hv_lt), ite_eq_right hvr_lt]
  have hae_eq : (Set.Ioi (0 : ℝ)).indicator
        (fun v ↦ ‖𝒟 (Real.exp v)‖ ^ 2 * Real.exp (-2 * σ * v)) =ᵐ[volume]
      fun v ↦ ‖g v‖ ^ 2 := by
    filter_upwards [hae_g, compl_mem_ae_iff.mpr (by simp : volume ({0} : Set ℝ) = 0)] with v hv h0
    exact hv h0
  have hg_sq_int : Integrable (fun v : ℝ ↦ ‖g v‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hg_L2.aestronglyMeasurable).mp hg_L2
  have h𝒟_int : IntegrableOn (fun v : ℝ ↦ ‖𝒟 (Real.exp v)‖ ^ 2 * Real.exp (-2 * σ * v))
      (Set.Ioi 0) volume :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mp (hg_sq_int.congr hae_eq.symm)
  have hg_rhs : ∫ v : ℝ, ‖g v‖ ^ 2 =
      ∫ v in Set.Ioi (0 : ℝ), ‖𝒟 (Real.exp v)‖ ^ 2 * Real.exp (-2 * σ * v) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
    exact MeasureTheory.integral_congr_ae hae_eq.symm
  have hF_int : Integrable (fun t : ℝ ↦
      ‖((1 : ℂ) - (r : ℂ) ^ ((1 : ℂ) + Complex.I * (t₁ : ℂ) -
        ((σ : ℂ) + Complex.I * (t : ℂ)))) * LSeries a ((σ : ℂ) + Complex.I * (t : ℂ)) /
        ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2) volume := by
    have hF2 : MemLp (𝓕 g) 2 volume := hg_int.memLp_fourier_two hg_L2
    have hF_sq : Integrable (fun ξ : ℝ ↦ ‖𝓕 g ξ‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hF2.aestronglyMeasurable).mp hF2
    have hrew : (fun t : ℝ ↦ ‖((1 : ℂ) - (r : ℂ) ^ ((1 : ℂ) + Complex.I * (t₁ : ℂ) -
          ((σ : ℂ) + Complex.I * (t : ℂ)))) * LSeries a ((σ : ℂ) + Complex.I * (t : ℂ)) /
          ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2) =
        fun t : ℝ ↦ ‖𝓕 g ((2 * Real.pi)⁻¹ * t)‖ ^ 2 := by
      ext t; rw [← hg_fourier t, Real.fourier_real_eq_integral_exp_smul]
      congr 2; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only; rw [smul_eq_mul]; congr 2
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have harg : -2 * Real.pi * y * ((2 * Real.pi)⁻¹ * t) = -(t * y) := by field_simp
      rw [harg]; push_cast; ring
    exact hrew ▸ hF_sq.comp_mul_left' (inv_ne_zero (by positivity))
  refine ⟨h𝒟_int, hF_int, ?_⟩
  have hpl := integral_norm_fourier_div_two_pi_sq hg_int hg_L2
  simp_rw [hg_fourier] at hpl
  rwa [hg_rhs] at hpl

private lemma norm_sum_mul_log_sub_logMul_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {w : ℝ} (hw : 1 ≤ w) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊w⌋₊, f n) * ((Real.log w : ℝ) : ℂ) -
        ∑ n ∈ Finset.Icc 1 ⌊w⌋₊, f n * ((Real.log (n : ℝ) : ℝ) : ℂ)‖ ≤ w := by
  have heq : (∑ n ∈ Finset.Icc 1 ⌊w⌋₊, f n) * ((Real.log w : ℝ) : ℂ) -
      ∑ n ∈ Finset.Icc 1 ⌊w⌋₊, f n * ((Real.log (n : ℝ) : ℝ) : ℂ) =
      ∑ n ∈ Finset.Icc 1 ⌊w⌋₊, f n * (((Real.log w - Real.log (n : ℝ) : ℝ) : ℂ)) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [Complex.ofReal_sub]; ring
  rw [heq]; refine (norm_sum_le _ _).trans ?_
  have hlog_sum : ∑ n ∈ Finset.Icc 1 ⌊w⌋₊, (Real.log w - Real.log (n : ℝ)) ≤ w := by
    set N : ℕ := ⌊w⌋₊
    have hN1 : 1 ≤ N := Nat.floor_pos.mpr hw
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hsum_ge : ∫ t in (1 : ℝ)..(N : ℝ), Real.log t ≤
        ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) := by
      have hmono : MonotoneOn Real.log (Set.Icc (1 : ℝ) (N : ℝ)) :=
        fun _ ha _ hb hab ↦ Real.log_le_log (zero_lt_one.trans_le ha.1) hab
      have hcont : ContinuousOn Real.log (Set.Icc (1 : ℝ) (N : ℝ)) :=
        Real.continuousOn_log.mono fun t ht ↦
          Set.mem_compl_singleton_iff.mpr (zero_lt_one.trans_le ht.1).ne'
      have hpart : ∀ k ∈ Finset.Ico 1 N,
          ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log t ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        fun k hk ↦ by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
          have hkN : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).2
          have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
          have hint_le : ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log t ≤
              ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log ((k + 1 : ℕ) : ℝ) :=
            intervalIntegral.integral_mono_on hk_le
              ((hcont.mono (Set.Icc_subset_Icc hk1 hkN)).intervalIntegrable_of_Icc hk_le)
              intervalIntegrable_const fun t ht ↦ hmono ⟨hk1.trans ht.1, ht.2.trans hkN⟩
              ⟨hk1.trans hk_le, hkN⟩ ht.2
          simpa [show ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 by push_cast; ring] using hint_le
      have hsum_int : ∫ t in (1 : ℝ)..(N : ℝ), Real.log t =
          ∑ k ∈ Finset.Ico 1 N, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log t := by
        have hsub : ∀ k ∈ Set.Ico 1 N,
            IntervalIntegrable Real.log volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := fun k hk ↦ by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Set.mem_Ico.mp hk).1
          have hkN : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Set.mem_Ico.mp hk).2
          exact (hcont.mono (Set.Icc_subset_Icc hk1 hkN)).intervalIntegrable_of_Icc
            (by exact_mod_cast Nat.le_succ k)
        simpa using (intervalIntegral.sum_integral_adjacent_intervals_Ico hN1 hsub).symm
      have hsum_rhs : ∑ k ∈ Finset.Ico 1 N, Real.log ((k + 1 : ℕ) : ℝ) =
          ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) := by
        have h1 : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h1, Finset.sum_insert (by simp), Nat.cast_one, Real.log_one, zero_add]
        refine Finset.sum_bij (fun k _ ↦ k + 1)
          (fun k hk ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ico.mp hk).1; omega,
            (Finset.mem_Ico.mp hk).2⟩) (fun _ _ _ _ h ↦ by omega)
          (fun n hn ↦ ⟨n - 1, Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Icc.mp hn).1; omega,
            by have := (Finset.mem_Icc.mp hn).2; omega⟩,
            by have := (Finset.mem_Icc.mp hn).1; omega⟩) (fun _ _ ↦ rfl)
      rw [hsum_int, ← hsum_rhs]; exact Finset.sum_le_sum hpart
    have hint_log : ∫ t in (1 : ℝ)..(N : ℝ), Real.log t =
        (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) + 1 := by
      have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) (N : ℝ),
          HasDerivAt (fun s : ℝ ↦ s * Real.log s - s) (Real.log t) t := fun t ht ↦ by
        rw [Set.uIcc_of_le (by exact_mod_cast hN1)] at ht
        have ht_ne : t ≠ 0 := (zero_lt_one.trans_le ht.1).ne'
        exact (((hasDerivAt_id t).mul (Real.hasDerivAt_log ht_ne)).sub
          (hasDerivAt_id t)).congr_deriv (by dsimp; field_simp; ring)
      have hcont : ContinuousOn Real.log (Set.uIcc (1 : ℝ) (N : ℝ)) :=
        Real.continuousOn_log.mono fun t ht ↦ by
          rw [Set.uIcc_of_le (by exact_mod_cast hN1)] at ht
          exact Set.mem_compl_singleton_iff.mpr (zero_lt_one.trans_le ht.1).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      simp only [Real.log_one, mul_zero, zero_sub]; ring
    have hlog_div : Real.log (w / (N : ℝ)) ≤ w / (N : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by linarith) hN_pos)
    calc ∑ n ∈ Finset.Icc 1 N, (Real.log w - Real.log (n : ℝ))
        = (N : ℝ) * Real.log w - ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul]
      _ ≤ (N : ℝ) * Real.log w - ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ) + 1) := by
          linarith [hint_log ▸ hsum_ge]
      _ = (N : ℝ) * Real.log (w / (N : ℝ)) + (N : ℝ) - 1 := by
          rw [Real.log_div (by linarith) hN_pos.ne']; ring
      _ ≤ (N : ℝ) * (w / (N : ℝ) - 1) + (N : ℝ) - 1 := by gcongr
      _ = w - 1 := by field_simp; ring
      _ ≤ w := by linarith
  refine (Finset.sum_le_sum fun n hn ↦ ?_).trans hlog_sum
  have hnv : (n : ℝ) ≤ w := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hn).2
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have hnn : 0 ≤ Real.log w - Real.log (n : ℝ) :=
    sub_nonneg.mpr (Real.log_le_log (by positivity) hnv)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
  exact mul_le_of_le_one_left hnn (hf n)

private lemma norm_delta_div_sq_le_of_logDiff {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {r V t₁ u : ℝ} (hr1 : 1 ≤ r) (hV : 0 < V) (hu : Real.exp (V / 2) < u) :
    let S : ℝ → ℂ := fun w ↦ ∑ n ∈ Finset.Icc 1 ⌊w⌋₊, f n
    let S_log : ℝ → ℂ := fun w ↦ ∑ n ∈ Finset.Icc 1 ⌊w⌋₊, f n * ((Real.log (n : ℝ) : ℝ) : ℂ)
    let Δ : ℝ → ℂ := fun w ↦ S w - (r : ℂ) ^ (1 + Complex.I * (t₁ : ℂ)) * S (w / r)
    let 𝒟 : ℝ → ℂ := fun w ↦ S_log w - (r : ℂ) ^ (1 + Complex.I * (t₁ : ℂ)) * S_log (w / r)
    ‖Δ u‖ / u ^ 2 ≤ (2 / V) * (‖𝒟 u‖ / u ^ 2) + (2 / V) * (2 + Real.log r) / u := by
  intro S S_log Δ 𝒟
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hlogr_nn : 0 ≤ Real.log r := Real.log_nonneg hr1
  have heV2_gt1 : 1 < Real.exp (V / 2) := Real.one_lt_exp_iff.mpr (by linarith)
  have hu_gt1 : 1 < u := heV2_gt1.trans hu
  have hu_pos : 0 < u := zero_lt_one.trans hu_gt1
  have hlog_ge : V / 2 ≤ Real.log u :=
    (Real.log_exp (V / 2)).symm ▸ Real.log_le_log (Real.exp_pos _) hu.le
  have hlog_pos : 0 < Real.log u := by linarith
  have hnorm_rc : ‖(r : ℂ) ^ (1 + Complex.I * (t₁ : ℂ))‖ = r := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hr_pos]; simp
  have hDur : ‖Δ u‖ * Real.log u ≤ ‖𝒟 u‖ + u * (2 + Real.log r) := by
    by_cases hur : 1 ≤ u / r
    · have hlog_ur : Real.log (u / r) = Real.log u - Real.log r :=
        Real.log_div hu_pos.ne' hr_pos.ne'
      let rc : ℂ := (r : ℂ) ^ (1 + Complex.I * (t₁ : ℂ))
      have heq : Δ u * ((Real.log u : ℝ) : ℂ) = 𝒟 u + (S u * ((Real.log u : ℝ) : ℂ) - S_log u) -
          rc * (S (u / r) * ((Real.log (u / r) : ℝ) : ℂ) - S_log (u / r)) -
          rc * S (u / r) * ((Real.log r : ℝ) : ℂ) := by
        dsimp only [Δ, 𝒟, rc]; rw [hlog_ur, Complex.ofReal_sub]; ring
      have hSur : ‖S (u / r)‖ ≤ u / r :=
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ hf n)).trans
          (by simpa using Nat.floor_le (div_nonneg hu_pos.le hr_pos.le))
      have h1 := norm_sum_mul_log_sub_logMul_le hf hu_gt1.le
      have h2 := norm_sum_mul_log_sub_logMul_le hf hur
      calc ‖Δ u‖ * Real.log u = ‖Δ u * ((Real.log u : ℝ) : ℂ)‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_pos.le]
        _ ≤ ‖𝒟 u‖ + ‖S u * ((Real.log u : ℝ) : ℂ) - S_log u‖ +
              ‖rc‖ * ‖S (u / r) * ((Real.log (u / r) : ℝ) : ℂ) - S_log (u / r)‖ +
              ‖rc‖ * ‖S (u / r)‖ * Real.log r := by
            rw [heq]
            have ht1 := norm_sub_le (𝒟 u + (S u * ((Real.log u : ℝ) : ℂ) - S_log u) -
              rc * (S (u / r) * ((Real.log (u / r) : ℝ) : ℂ) - S_log (u / r)))
              (rc * S (u / r) * ((Real.log r : ℝ) : ℂ))
            have ht2 := norm_sub_le (𝒟 u + (S u * ((Real.log u : ℝ) : ℂ) - S_log u))
              (rc * (S (u / r) * ((Real.log (u / r) : ℝ) : ℂ) - S_log (u / r)))
            have ht3 := norm_add_le (𝒟 u) (S u * ((Real.log u : ℝ) : ℂ) - S_log u)
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogr_nn] at ht1
            rw [norm_mul] at ht2; linarith
        _ ≤ ‖𝒟 u‖ + u + r * (u / r) + r * (u / r) * Real.log r := by rw [hnorm_rc]; gcongr
        _ = ‖𝒟 u‖ + u * (2 + Real.log r) := by field_simp; ring
    · push Not at hur
      have hfl0 : ⌊u / r⌋₊ = 0 := Nat.floor_eq_zero.mpr hur
      have hS0 : S (u / r) = 0 := by dsimp only [S]; simp [hfl0]
      have hSl0 : S_log (u / r) = 0 := by dsimp only [S_log]; simp [hfl0]
      have h1 := norm_sum_mul_log_sub_logMul_le hf hu_gt1.le
      have heq : Δ u * ((Real.log u : ℝ) : ℂ) =
          𝒟 u + (S u * ((Real.log u : ℝ) : ℂ) - S_log u) := by
        dsimp only [Δ, 𝒟]; rw [hS0, hSl0]; ring
      calc ‖Δ u‖ * Real.log u = ‖Δ u * ((Real.log u : ℝ) : ℂ)‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_pos.le]
        _ ≤ ‖𝒟 u‖ + ‖S u * ((Real.log u : ℝ) : ℂ) - S_log u‖ := by
            rw [heq]; exact norm_add_le _ _
        _ ≤ ‖𝒟 u‖ + u := by gcongr
        _ ≤ ‖𝒟 u‖ + u * (2 + Real.log r) := by
            gcongr; exact le_mul_of_one_le_right hu_pos.le (by linarith)
  have hdiv_log : ‖Δ u‖ ≤ (2 / V) * (‖𝒟 u‖ + u * (2 + Real.log r)) := by
    have h1 : ‖Δ u‖ ≤ (‖𝒟 u‖ + u * (2 + Real.log r)) / Real.log u :=
      (le_div_iff₀ hlog_pos).mpr hDur
    refine h1.trans ?_
    rw [div_eq_inv_mul]; gcongr
    rw [inv_le_iff_one_le_mul₀ hlog_pos, div_mul_eq_mul_div, one_le_div hV]
    linarith
  calc ‖Δ u‖ / u ^ 2 ≤ ((2 / V) * (‖𝒟 u‖ + u * (2 + Real.log r))) / u ^ 2 := by gcongr
    _ = (2 / V) * (‖𝒟 u‖ / u ^ 2) + (2 / V) * (2 + Real.log r) / u := by field_simp

private lemma dyadic_integral_norm_delta_le {f : ArithmeticFunction ℂ}
    (hf_cm : f.IsCompletelyMultiplicative) (hf : ∀ n, ‖f n‖ ≤ 1)
    {C0 c_cos C_cos : ℝ} (hC0 : 0 < C0) (hc_cos : 0 < c_cos) (hC_cos : 0 < C_cos)
    (hL0 : ∀ {f : ArithmeticFunction ℂ}, f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
      ∀ {v : ℝ}, 2 ≤ v → ∀ t : ℝ,
        ‖LSeries (fun n ↦ f n) (1 + 1 / Real.log v + Complex.I * t)‖ ≤
          C0 * Real.log v * Real.exp (-distanceSq f (archTwist t) v))
    (hcos : ∀ {f : ℕ → ℂ} {t₁ t₂ z x : ℝ},
      (∀ p ∈ primesInRange z x, ‖f p‖ ≤ 1) →
      Real.exp 2 ≤ z → z ≤ x →
      2 * Real.pi ≤ |t₂ - t₁| * Real.log z →
      c_cos * (Real.log (2 + |t₂ - t₁|) + Real.log (Real.log x + 2)) ^ 2 ≤ Real.log z →
      2 * lipAlpha * Real.log (Real.log x / Real.log z) - C_cos ≤
        distanceSqOn f (archTwist t₁) z x + distanceSqOn f (archTwist t₂) z x)
    {x y lam V t₁ : ℝ} (hx : 3 ≤ x) (hL : 500 < Real.log x)
    (hy : 1 ≤ y) (hyx : y ≤ x) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hxy_lam : Real.log (x / y) ≤ lam * Real.log x)
    (hV_lo : max 2 (16 * c_cos * (Real.log (Real.log x + 2)) ^ 2) ≤ V)
    (hV_hi : V ≤ Real.log x) (ht1 : |t₁| ≤ 2 * (Real.log x) ^ 2)
    (hMx : distanceSq f (archTwist t₁) x ≤
      lipAlpha * Real.log (1 / max lam
        (max 2 (16 * c_cos * (Real.log (Real.log x + 2)) ^ 2) / Real.log x))) :
    let L := Real.log x
    let log_z0 := max 2 (16 * c_cos * (Real.log (L + 2)) ^ 2)
    let r := x / y
    let S : ℝ → ℂ := fun u ↦ ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n
    let Δ : ℝ → ℂ := fun u ↦ S u - (r : ℂ) ^ (1 + Complex.I * (t₁ : ℂ)) * S (u / r)
    ∫ u in Set.Ioc (Real.exp (V / 2)) (Real.exp V), ‖Δ u‖ / u ^ 2 ≤
      (84 * Real.exp 2 * C0 * Real.exp C_cos) * L * (lam ^ lipAlpha + (log_z0 / L) ^ lipAlpha) +
        (250 * Real.exp 2) / Real.sqrt (V * L) + 2 + lam * L := by
  intro L log_z0 r S Δ
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  have hr1 : 1 ≤ r := (one_le_div hy_pos).mpr hyx
  have hr_pos : 0 < r := by linarith
  have hlogr_nn : 0 ≤ Real.log r := Real.log_nonneg hr1
  have hV2 : 2 ≤ V := (le_max_left _ _).trans hV_lo
  have hV_pos : 0 < V := by linarith
  have hL_pos : 0 < L := hV_pos.trans_le hV_hi
  set σ : ℝ := 1 + 1 / V
  have hσ_gt1 : 1 < σ := by dsimp only [σ]; linarith [show (0 : ℝ) < 1 / V by positivity]
  set U : ℝ := L ^ 2 / 2
  have hU_ge : 1 / 2 ≤ U := by dsimp only [U]; nlinarith
  have hU_pos : 0 < U := by positivity
  let a : ℕ → ℂ := fun n ↦ f n * ((Real.log (n : ℝ) : ℝ) : ℂ)
  let S_log : ℝ → ℂ := fun u ↦ ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n
  let 𝒟 : ℝ → ℂ := fun u ↦ S_log u - (r : ℂ) ^ (1 + Complex.I * (t₁ : ℂ)) * S_log (u / r)
  obtain ⟨hI_int, hF_int, hplanch⟩ := shifted_mellin_plancherel_logMul hf hr1 hσ_gt1
  let F : ℝ → ℝ := fun t ↦
    ‖((1 : ℂ) - (r : ℂ) ^ ((1 : ℂ) + Complex.I * (t₁ : ℂ) -
      ((σ : ℂ) + Complex.I * (t : ℂ)))) * LSeries a ((σ : ℂ) + Complex.I * (t : ℂ)) /
      ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2
  have hF_split : ∫ t : ℝ, F t =
      (∫ t in {t : ℝ | |t| ≤ U}, F t) + ∫ t in {t : ℝ | U < |t|}, F t := by
    have hcompl : ({t : ℝ | U < |t|} : Set ℝ) = {t : ℝ | |t| ≤ U}ᶜ := by
      ext t; simp [Set.mem_ofPred_eq, not_le]
    rw [hcompl, MeasureTheory.integral_add_compl
      (measurableSet_le continuous_abs.measurable measurable_const) hF_int]
  set C_rep : ℝ := 14 * C0 * Real.exp C_cos
  set δ_pow : ℝ := lam ^ lipAlpha + (log_z0 / L) ^ lipAlpha
  have hF_inner : ∫ t in {t : ℝ | |t| ≤ U}, F t ≤
      36 * Real.pi * (C_rep * L * δ_pow) ^ 2 * V := by
    obtain ⟨hG_int, hG_bd⟩ := integral_norm_LSeries_vonMangoldt_div_sq_le hf hσ_gt1
    let G : ℝ → ℝ := fun t ↦
      ‖LSeries (fun n ↦ f n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
        ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2
    have hpt : ∀ t ∈ {t : ℝ | |t| ≤ U}, F t ≤ (C_rep * L * δ_pow) ^ 2 * G t := fun t ht ↦ by
      have hre : 1 < ((σ : ℂ) + Complex.I * (t : ℂ)).re := by simpa using hσ_gt1
      have hfac := LSeries_logMul_eq_mul_vonMangoldt hf_cm hf hre
      have hexp_s : (1 : ℂ) + Complex.I * (t₁ : ℂ) - ((σ : ℂ) + Complex.I * (t : ℂ)) =
          ((-(1 / V) : ℝ) : ℂ) + Complex.I * ((t₁ - t : ℝ) : ℂ) := by
        dsimp only [σ]; push_cast; ring
      have hshift_L := exp_norm_LSeries_shift_bound hC0 hc_cos hC_cos hL0 hcos hf_cm hf
        hx hy hyx hlam0 hlam1 hxy_lam hV_lo hV_hi ht1 ht hMx
      dsimp only [F, G, a]
      rw [hfac, show ((1 : ℂ) - (r : ℂ) ^ ((1 : ℂ) + Complex.I * (t₁ : ℂ) -
            ((σ : ℂ) + Complex.I * (t : ℂ)))) *
          (LSeries (fun n ↦ f n) ((σ : ℂ) + Complex.I * (t : ℂ)) *
            LSeries (fun n ↦ f n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
              ((σ : ℂ) + Complex.I * (t : ℂ))) / ((σ : ℂ) + Complex.I * (t : ℂ)) =
        (((1 : ℂ) - (r : ℂ) ^ ((-(1 / V) : ℝ) + Complex.I * ((t₁ - t : ℝ) : ℂ))) *
          LSeries (fun n ↦ f n) ((1 + 1 / V : ℝ) + Complex.I * (t : ℂ))) *
          (LSeries (fun n ↦ f n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))
            ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ : ℂ) + Complex.I * (t : ℂ))) by
        rw [hexp_s]; dsimp only [σ]; ring]
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hshift_L 2) (sq_nonneg _)
    calc ∫ t in {t : ℝ | |t| ≤ U}, F t
        ≤ ∫ t in {t : ℝ | |t| ≤ U}, (C_rep * L * δ_pow) ^ 2 * G t :=
          MeasureTheory.setIntegral_mono_on hF_int.integrableOn
            (hG_int.const_mul _).integrableOn
            (measurableSet_le continuous_abs.measurable measurable_const) hpt
      _ = (C_rep * L * δ_pow) ^ 2 * ∫ t in {t : ℝ | |t| ≤ U}, G t :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ (C_rep * L * δ_pow) ^ 2 * ∫ t : ℝ, G t :=
          mul_le_mul_of_nonneg_left
            (MeasureTheory.setIntegral_le_integral hG_int (.of_forall fun _ ↦ sq_nonneg _))
            (sq_nonneg _)
      _ ≤ (C_rep * L * δ_pow) ^ 2 * (36 * Real.pi / (σ - 1)) :=
          mul_le_mul_of_nonneg_left hG_bd (sq_nonneg _)
      _ = 36 * Real.pi * (C_rep * L * δ_pow) ^ 2 * V := by
          have hσ1 : σ - 1 = 1 / V := by dsimp only [σ]; ring
          rw [hσ1]; field_simp
  have hF_outer : ∫ t in {t : ℝ | U < |t|}, F t ≤ 4 * (2048 / U + 8000 * V ^ 3 / U ^ 2) := by
    let G_out : ℝ → ℝ := fun t ↦
      ‖LSeries a ((σ : ℂ) + Complex.I * (t : ℂ)) / ((σ : ℂ) + Complex.I * (t : ℂ))‖ ^ 2
    have hha : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ‖a k‖ ≤
        1 * (1 + Real.log (max 1 (n : ℝ))) * n := fun n ↦ by
      calc ∑ k ∈ Finset.Icc 1 n, ‖a k‖
          ≤ ∑ _ ∈ Finset.Icc 1 n, Real.log (max 1 (n : ℝ)) := Finset.sum_le_sum fun k hk ↦ by
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
            have hkn : (k : ℝ) ≤ max 1 (n : ℝ) :=
              (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans (le_max_right 1 _)
            dsimp only [a]; rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (Real.log_nonneg hk1)]
            exact (mul_le_of_le_one_left (Real.log_nonneg hk1) (hf k)).trans
              (Real.log_le_log (by positivity) hkn)
        _ = (n : ℝ) * Real.log (max 1 (n : ℝ)) := by simp
        _ ≤ 1 * (1 + Real.log (max 1 (n : ℝ))) * (n : ℝ) := by
            nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hG_int : Integrable G_out volume := (mellin_plancherel_of_sum_le zero_le_one hha hσ_gt1).1
    have hpt : ∀ t ∈ {t : ℝ | U < |t|}, F t ≤ 4 * G_out t := fun t _ ↦ by
      have hnorm_fac : ‖(1 : ℂ) - (r : ℂ) ^ ((1 : ℂ) + Complex.I * (t₁ : ℂ) -
            ((σ : ℂ) + Complex.I * (t : ℂ)))‖ ≤ 2 := by
        have hre : ((1 : ℂ) + Complex.I * (t₁ : ℂ) - ((σ : ℂ) + Complex.I * (t : ℂ))).re =
            -(1 / V) := by dsimp only [σ]; simp
        have hr_pow : ‖(r : ℂ) ^ ((1 : ℂ) + Complex.I * (t₁ : ℂ) -
            ((σ : ℂ) + Complex.I * (t : ℂ)))‖ ≤ 1 := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hr_pos, hre]
          exact Real.rpow_le_one_of_one_le_of_nonpos hr1
            (by rw [neg_nonpos]; exact div_nonneg zero_le_one hV_pos.le)
        calc ‖(1 : ℂ) - _‖ ≤ ‖(1 : ℂ)‖ + ‖_‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by rw [norm_one]; gcongr
          _ = 2 := by norm_num
      dsimp only [F, G_out]
      rw [mul_div_assoc, norm_mul, mul_pow]
      calc _ ≤ 2 ^ 2 * _ := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) hnorm_fac 2) (sq_nonneg _)
        _ = 4 * _ := by norm_num
    have htail := setIntegral_abs_gt_norm_LSeries_logMul_div_sq_le hf hV2 hU_ge
    calc ∫ t in {t : ℝ | U < |t|}, F t
        ≤ ∫ t in {t : ℝ | U < |t|}, 4 * G_out t :=
          MeasureTheory.setIntegral_mono_on hF_int.integrableOn
            (hG_int.const_mul 4).integrableOn
            (measurableSet_lt measurable_const continuous_abs.measurable) hpt
      _ = 4 * ∫ t in {t : ℝ | U < |t|}, G_out t := MeasureTheory.integral_const_mul _ _
      _ ≤ 4 * (2048 / U + 8000 * V ^ 3 / U ^ 2) := by gcongr
  have hI_bound : ∫ v in Set.Ioi (0 : ℝ), ‖𝒟 (Real.exp v)‖ ^ 2 * Real.exp (-2 * σ * v) ≤
      18 * (C_rep * L * δ_pow) ^ 2 * V + 4 * (2048 / U + 8000 * V ^ 3 / U ^ 2) / (2 * Real.pi) := by
    have hpi_pos : 0 < 2 * Real.pi := by positivity
    have hdiv_eq : (36 * Real.pi * (C_rep * L * δ_pow) ^ 2 * V +
          4 * (2048 / U + 8000 * V ^ 3 / U ^ 2)) / (2 * Real.pi) =
        18 * (C_rep * L * δ_pow) ^ 2 * V +
          4 * (2048 / U + 8000 * V ^ 3 / U ^ 2) / (2 * Real.pi) := by
      field_simp; ring
    rw [← hdiv_eq, le_div_iff₀' hpi_pos, ← hplanch]
    change ∫ t : ℝ, F t ≤ _
    rw [hF_split]; exact add_le_add hF_inner hF_outer
  have hS_meas : Measurable S :=
    (measurable_of_countable (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, f n)).comp
      (Monotone.measurable fun _ _ h ↦ Nat.floor_mono h)
  have hSlog_meas : Measurable S_log :=
    (measurable_of_countable (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, a n)).comp
      (Monotone.measurable fun _ _ h ↦ Nat.floor_mono h)
  have h𝒟_meas : Measurable 𝒟 :=
    hSlog_meas.sub (measurable_const.mul (hSlog_meas.comp (measurable_id.div_const r)))
  have hsub_Ioc : Set.Ioc (V / 2) V ⊆ Set.Ioi (0 : ℝ) :=
    fun v hv ↦ Set.mem_Ioi.mpr (by linarith [hv.1])
  have hpt_exp4 : ∀ v ∈ Set.Ioc (V / 2) V,
      (‖𝒟 (Real.exp v)‖ * Real.exp (-v)) ^ 2 ≤
        Real.exp 4 * (‖𝒟 (Real.exp v)‖ ^ 2 * Real.exp (-2 * σ * v)) := fun v hv ↦ by
    have hexp_le : Real.exp (2 * v / V) ≤ Real.exp 4 :=
      Real.exp_le_exp.mpr (by rw [div_le_iff₀ hV_pos]; linarith [hv.2])
    have heq : (‖𝒟 (Real.exp v)‖ * Real.exp (-v)) ^ 2 =
        Real.exp (2 * v / V) * (‖𝒟 (Real.exp v)‖ ^ 2 * Real.exp (-2 * σ * v)) := by
      rw [mul_pow, sq (Real.exp (-v)), ← Real.exp_add, mul_left_comm, ← Real.exp_add]
      congr 2; dsimp only [σ]; field_simp; ring
    rw [heq]; exact mul_le_mul_of_nonneg_right hexp_le (by positivity)
  have hIoc_sq : ∫ v in Set.Ioc (V / 2) V, (‖𝒟 (Real.exp v)‖ * Real.exp (-v)) ^ 2 ≤
      Real.exp 4 * (18 * (C_rep * L * δ_pow) ^ 2 * V + 30000 / L) := by
    have htail_simp : 4 * (2048 / U + 8000 * V ^ 3 / U ^ 2) / (2 * Real.pi) ≤ 30000 / L := by
      have hU1 : 2048 / U ≤ 4096 / L := by
        dsimp only [U]; rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) hL_pos]
        nlinarith [sq_nonneg L]
      have hU2 : 8000 * V ^ 3 / U ^ 2 ≤ 32000 / L := by
        dsimp only [U]
        have hV3 : V ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hV_pos.le hV_hi 3
        rw [div_pow, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) hL_pos]
        calc 8000 * V ^ 3 * 2 ^ 2 * L ≤ 8000 * L ^ 3 * 4 * L := by gcongr; norm_num
          _ = 32000 * (L ^ 2) ^ 2 := by ring
      have hpi6 : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      calc 4 * (2048 / U + 8000 * V ^ 3 / U ^ 2) / (2 * Real.pi)
          ≤ 4 * (4096 / L + 32000 / L) / 6 := by gcongr
        _ = 24064 / L := by ring
        _ ≤ 30000 / L := by gcongr; norm_num
    have hint_lhs : IntegrableOn (fun v : ℝ ↦ (‖𝒟 (Real.exp v)‖ * Real.exp (-v)) ^ 2)
        (Set.Ioc (V / 2) V) volume :=
      ((hI_int.mono_set hsub_Ioc).const_mul (Real.exp 4)).mono'
        (((h𝒟_meas.comp Real.measurable_exp).norm.mul
          (Real.measurable_exp.comp measurable_neg)).pow_const 2).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_exp4 v hv)
    calc ∫ v in Set.Ioc (V / 2) V, (‖𝒟 (Real.exp v)‖ * Real.exp (-v)) ^ 2
        ≤ ∫ v in Set.Ioc (V / 2) V,
            Real.exp 4 * (‖𝒟 (Real.exp v)‖ ^ 2 * Real.exp (-2 * σ * v)) :=
          MeasureTheory.setIntegral_mono_on hint_lhs
            ((hI_int.mono_set hsub_Ioc).const_mul (Real.exp 4)) measurableSet_Ioc hpt_exp4
      _ = Real.exp 4 * ∫ v in Set.Ioc (V / 2) V,
            ‖𝒟 (Real.exp v)‖ ^ 2 * Real.exp (-2 * σ * v) :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ Real.exp 4 * ∫ v in Set.Ioi (0 : ℝ),
            ‖𝒟 (Real.exp v)‖ ^ 2 * Real.exp (-2 * σ * v) :=
          mul_le_mul_of_nonneg_left (MeasureTheory.setIntegral_mono_set hI_int
            (.of_forall fun _ ↦ by positivity) hsub_Ioc.eventuallySubset) (Real.exp_pos 4).le
      _ ≤ Real.exp 4 * (18 * (C_rep * L * δ_pow) ^ 2 * V + 30000 / L) := by
          gcongr; exact hI_bound.trans (add_le_add le_rfl htail_simp)
  have hchange : ∫ u in Set.Ioc (Real.exp (V / 2)) (Real.exp V), ‖𝒟 u‖ / u ^ 2 =
      ∫ v in Set.Ioc (V / 2) V, ‖𝒟 (Real.exp v)‖ * Real.exp (-v) := by
    have himg : Real.exp '' Set.Ioc (V / 2) V = Set.Ioc (Real.exp (V / 2)) (Real.exp V) := by
      ext u; simp only [Set.mem_image, Set.mem_Ioc]
      constructor
      · rintro ⟨v, ⟨h1, h2⟩, rfl⟩; exact ⟨Real.exp_lt_exp.mpr h1, Real.exp_le_exp.mpr h2⟩
      · rintro ⟨h1, h2⟩
        have hu_pos : 0 < u := (Real.exp_pos _).trans h1
        exact ⟨Real.log u, ⟨(Real.log_exp (V / 2)).symm ▸ Real.log_lt_log (Real.exp_pos _) h1,
          (Real.log_exp V).symm ▸ Real.log_le_log hu_pos h2⟩, Real.exp_log hu_pos⟩
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
      (fun v _ ↦ (Real.hasDerivAt_exp v).hasDerivWithinAt) Real.exp_injective.injOn]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
    rw [abs_of_pos (Real.exp_pos v), smul_eq_mul, Real.exp_neg, sq (Real.exp v)]
    have := (Real.exp_pos v).ne'; field_simp
  have hf_meas : AEStronglyMeasurable (fun v : ℝ ↦ ‖𝒟 (Real.exp v)‖ * Real.exp (-v))
      (volume.restrict (Set.Ioc (V / 2) V)) :=
    ((h𝒟_meas.comp Real.measurable_exp).norm.mul
      (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable
  have hf_sq_int : Integrable (fun v : ℝ ↦ (‖𝒟 (Real.exp v)‖ * Real.exp (-v)) ^ 2)
      (volume.restrict (Set.Ioc (V / 2) V)) :=
    ((hI_int.mono_set hsub_Ioc).const_mul (Real.exp 4)).mono' (hf_meas.pow 2)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_exp4 v hv)
  have hf_L2 : MemLp (fun v : ℝ ↦ ‖𝒟 (Real.exp v)‖ * Real.exp (-v)) (ENNReal.ofReal 2)
      (volume.restrict (Set.Ioc (V / 2) V)) := by
    rw [show ENNReal.ofReal (2 : ℝ) = (2 : ENNReal) by norm_num,
      memLp_two_iff_integrable_sq_norm hf_meas]
    exact hf_sq_int.congr (.of_forall fun v ↦ by
      dsimp only; rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)])
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    (p := (2 : ℝ)) (q := (2 : ℝ)) (μ := volume.restrict (Set.Ioc (V / 2) V))
    Real.HolderConjugate.two_two (.of_forall fun _ ↦ zero_le_one)
    (.of_forall fun _ ↦ by positivity) (memLp_const 1) hf_L2
  have h1_int : ∫ _ in Set.Ioc (V / 2) V, (1 : ℝ) ^ 2 = V / 2 := by
    simp only [one_pow, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioc_of_le (by linarith : V / 2 ≤ V)]; ring
  simp only [one_mul, Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  rw [h1_int] at hcs
  have h𝒟_int_u : ∫ u in Set.Ioc (Real.exp (V / 2)) (Real.exp V), ‖𝒟 u‖ / u ^ 2 ≤
      3 * Real.exp 2 * C_rep * L * δ_pow * V +
        (125 * Real.exp 2) * Real.sqrt (V / L) := by
    rw [hchange]
    have hsq_add : Real.sqrt (18 * (C_rep * L * δ_pow) ^ 2 * V + 30000 / L) ≤
        3 * Real.sqrt 2 * (C_rep * L * δ_pow) * Real.sqrt V + 125 * Real.sqrt (2 / L) := by
      have ha_nn : 0 ≤ 18 * (C_rep * L * δ_pow) ^ 2 * V := by positivity
      have hb_nn : 0 ≤ 30000 / L := by positivity
      have h1 : Real.sqrt (18 * (C_rep * L * δ_pow) ^ 2 * V + 30000 / L) ≤
          Real.sqrt (18 * (C_rep * L * δ_pow) ^ 2 * V) + Real.sqrt (30000 / L) := by
        rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
        apply Real.sqrt_le_sqrt
        rw [add_sq, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
        have hcross : 0 ≤ 2 * Real.sqrt (18 * (C_rep * L * δ_pow) ^ 2 * V) *
            Real.sqrt (30000 / L) := by positivity
        linarith [hcross]
      have h2 : Real.sqrt (18 * (C_rep * L * δ_pow) ^ 2 * V) =
          3 * Real.sqrt 2 * (C_rep * L * δ_pow) * Real.sqrt V := by
        rw [show 18 * (C_rep * L * δ_pow) ^ 2 * V = (3 * (C_rep * L * δ_pow)) ^ 2 * (2 * V) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_mul zero_le_two]
        ring
      have h3 : Real.sqrt (30000 / L) ≤ 125 * Real.sqrt (2 / L) := by
        rw [show (125 : ℝ) = Real.sqrt (125 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
          ← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt ?_
        rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by norm_num) hL_pos.le
      exact h1.trans (add_le_add h2.le h3)
    have hV_sq : Real.sqrt (V / 2) * (3 * Real.sqrt 2 * (C_rep * L * δ_pow) * Real.sqrt V) =
        3 * C_rep * L * δ_pow * V := by
      rw [Real.sqrt_div hV_pos.le]
      have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      calc Real.sqrt V / Real.sqrt 2 * (3 * Real.sqrt 2 * (C_rep * L * δ_pow) * Real.sqrt V)
          = 3 * (C_rep * L * δ_pow) * (Real.sqrt V * Real.sqrt V) := by field_simp
        _ = 3 * C_rep * L * δ_pow * V := by rw [Real.mul_self_sqrt hV_pos.le]; ring
    have hVL_sq : Real.sqrt (V / 2) * (125 * Real.sqrt (2 / L)) = 125 * Real.sqrt (V / L) := by
      rw [Real.sqrt_div hV_pos.le, Real.sqrt_div zero_le_two]
      have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      calc Real.sqrt V / Real.sqrt 2 * (125 * (Real.sqrt 2 / Real.sqrt L))
          = 125 * (Real.sqrt V / Real.sqrt L) := by field_simp
        _ = 125 * Real.sqrt (V / L) := by rw [Real.sqrt_div hV_pos.le]
    calc ∫ v in Set.Ioc (V / 2) V, ‖𝒟 (Real.exp v)‖ * Real.exp (-v)
        ≤ Real.sqrt (V / 2) *
            Real.sqrt (Real.exp 4 * (18 * (C_rep * L * δ_pow) ^ 2 * V + 30000 / L)) :=
          hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hIoc_sq) (Real.sqrt_nonneg _))
      _ = Real.exp 2 * (Real.sqrt (V / 2) *
            Real.sqrt (18 * (C_rep * L * δ_pow) ^ 2 * V + 30000 / L)) := by
          rw [Real.sqrt_mul (Real.exp_pos 4).le,
            show Real.exp 4 = (Real.exp 2) ^ 2 by rw [sq, ← Real.exp_add]; norm_num,
            Real.sqrt_sq (Real.exp_pos 2).le]; ring
      _ ≤ Real.exp 2 * (Real.sqrt (V / 2) *
            (3 * Real.sqrt 2 * (C_rep * L * δ_pow) * Real.sqrt V + 125 * Real.sqrt (2 / L))) := by
          gcongr
      _ = Real.exp 2 * (3 * C_rep * L * δ_pow * V + 125 * Real.sqrt (V / L)) := by
          rw [mul_add, hV_sq, hVL_sq]
      _ = 3 * Real.exp 2 * C_rep * L * δ_pow * V + (125 * Real.exp 2) * Real.sqrt (V / L) := by
          ring
  have heV2_gt1 : 1 < Real.exp (V / 2) := Real.one_lt_exp_iff.mpr (by linarith)
  have hΔ_int : IntegrableOn (fun u : ℝ ↦ ‖Δ u‖ / u ^ 2)
      (Set.Ioc (Real.exp (V / 2)) (Real.exp V)) volume := by
    refine ((continuousOn_const.div (continuousOn_id.pow 2) fun u (hu : u ∈ Set.Icc _ _) ↦
      pow_ne_zero 2 ((Real.exp_pos _).trans_le hu.1).ne').integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self : IntegrableOn (fun u : ℝ ↦ 2 * Real.exp V / u ^ 2) _ volume).mono'
      ((hS_meas.sub (measurable_const.mul (hS_meas.comp (measurable_id.div_const r)))).norm.div
        (measurable_id.pow_const 2)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hSu : ∀ {w : ℝ}, 0 ≤ w → ‖S w‖ ≤ w := fun {w} hw ↦
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ hf n)).trans
        (by simpa using Nat.floor_le hw)
    have hnorm_rc : ‖(r : ℂ) ^ (1 + Complex.I * (t₁ : ℂ))‖ = r := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hr_pos]; simp
    have hΔu : ‖Δ u‖ ≤ 2 * u := by
      calc ‖Δ u‖ ≤ ‖S u‖ + ‖(r : ℂ) ^ (1 + Complex.I * (t₁ : ℂ))‖ * ‖S (u / r)‖ := by
            dsimp only [Δ]; exact (norm_sub_le _ _).trans_eq (by rw [norm_mul])
        _ ≤ u + r * (u / r) := by
            rw [hnorm_rc]; gcongr
            · exact hSu ((Real.exp_pos _).trans hu.1).le
            · exact hSu (div_nonneg ((Real.exp_pos _).trans hu.1).le hr_pos.le)
        _ = 2 * u := by field_simp; ring
    exact div_le_div_of_nonneg_right (hΔu.trans (by linarith [hu.2])) (sq_nonneg u)
  have h𝒟_int_set : IntegrableOn (fun u : ℝ ↦ ‖𝒟 u‖ / u ^ 2)
      (Set.Ioc (Real.exp (V / 2)) (Real.exp V)) volume := by
    refine ((continuousOn_const.div (continuousOn_id.pow 2) fun u (hu : u ∈ Set.Icc _ _) ↦
      pow_ne_zero 2 ((Real.exp_pos _).trans_le hu.1).ne').integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self :
        IntegrableOn (fun u : ℝ ↦ 2 * Real.exp V * V / u ^ 2) _ volume).mono'
      (h𝒟_meas.norm.div (measurable_id.pow_const 2)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hSlu : ∀ {w : ℝ}, 0 ≤ w → w ≤ Real.exp V → ‖S_log w‖ ≤ w * V := fun {w} hw hwV ↦ by
      calc ‖S_log w‖ ≤ ∑ n ∈ Finset.Icc 1 ⌊w⌋₊, ‖a n‖ := norm_sum_le _ _
        _ ≤ ∑ _ ∈ Finset.Icc 1 ⌊w⌋₊, V := Finset.sum_le_sum fun n hn ↦ by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
            have hnw : (n : ℝ) ≤ w := (Nat.le_floor_iff hw).mp (Finset.mem_Icc.mp hn).2
            dsimp only [a]; rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (Real.log_nonneg hn1)]
            exact (mul_le_of_le_one_left (Real.log_nonneg hn1) (hf n)).trans
              ((Real.log_le_log (by positivity) (hnw.trans hwV)).trans_eq (Real.log_exp V))
        _ = (⌊w⌋₊ : ℝ) * V := by simp
        _ ≤ w * V := mul_le_mul_of_nonneg_right (Nat.floor_le hw) hV_pos.le
    have hnorm_rc : ‖(r : ℂ) ^ (1 + Complex.I * (t₁ : ℂ))‖ = r := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hr_pos]; simp
    have h𝒟u : ‖𝒟 u‖ ≤ 2 * u * V := by
      have hu0 : 0 ≤ u := ((Real.exp_pos _).trans hu.1).le
      calc ‖𝒟 u‖ ≤ ‖S_log u‖ + ‖(r : ℂ) ^ (1 + Complex.I * (t₁ : ℂ))‖ * ‖S_log (u / r)‖ := by
            dsimp only [𝒟]; exact (norm_sub_le _ _).trans_eq (by rw [norm_mul])
        _ ≤ u * V + r * ((u / r) * V) := by
            rw [hnorm_rc]; gcongr
            · exact hSlu hu0 hu.2
            · exact hSlu (div_nonneg hu0 hr_pos.le) ((div_le_self hu0 hr1).trans hu.2)
        _ = 2 * u * V := by field_simp; ring
    have h𝒟u_bd : ‖𝒟 u‖ ≤ 2 * Real.exp V * V :=
      h𝒟u.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu.2 zero_le_two) hV_pos.le)
    exact div_le_div_of_nonneg_right h𝒟u_bd (sq_nonneg u)
  have hinv_u : IntegrableOn (fun u : ℝ ↦ (2 / V) * (2 + Real.log r) / u)
      (Set.Ioc (Real.exp (V / 2)) (Real.exp V)) volume :=
    ((continuousOn_const.div continuousOn_id fun u (hu : u ∈ Set.Icc _ _) ↦
      ((Real.exp_pos _).trans_le hu.1).ne').integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hsum_int : IntegrableOn
      (fun u : ℝ ↦ (2 / V) * (‖𝒟 u‖ / u ^ 2) + (2 / V) * (2 + Real.log r) / u)
      (Set.Ioc (Real.exp (V / 2)) (Real.exp V)) volume :=
    (h𝒟_int_set.const_mul (2 / V)).add hinv_u
  have hpt_Δ : ∀ u ∈ Set.Ioc (Real.exp (V / 2)) (Real.exp V),
      ‖Δ u‖ / u ^ 2 ≤ (2 / V) * (‖𝒟 u‖ / u ^ 2) + (2 / V) * (2 + Real.log r) / u :=
    fun u hu ↦ norm_delta_div_sq_le_of_logDiff hf hr1 hV_pos hu.1
  have hint_1u : ∫ u in Set.Ioc (Real.exp (V / 2)) (Real.exp V), (1 : ℝ) / u = V / 2 := by
    rw [← intervalIntegral.integral_of_le (Real.exp_le_exp.mpr (by linarith))]
    have hderiv : ∀ u ∈ Set.uIcc (Real.exp (V / 2)) (Real.exp V),
        HasDerivAt Real.log (1 / u) u := fun u hu ↦ by
      rw [Set.uIcc_of_le (Real.exp_le_exp.mpr (by linarith))] at hu
      exact (Real.hasDerivAt_log ((Real.exp_pos _).trans_le hu.1).ne').congr_deriv (by rw [one_div])
    have hcont : ContinuousOn (fun u : ℝ ↦ 1 / u) (Set.uIcc (Real.exp (V / 2)) (Real.exp V)) :=
      continuousOn_const.div continuousOn_id fun u hu ↦ by
        rw [Set.uIcc_of_le (Real.exp_le_exp.mpr (by linarith))] at hu
        exact ((Real.exp_pos _).trans_le hu.1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
      Real.log_exp, Real.log_exp]; ring
  calc ∫ u in Set.Ioc (Real.exp (V / 2)) (Real.exp V), ‖Δ u‖ / u ^ 2
      ≤ ∫ u in Set.Ioc (Real.exp (V / 2)) (Real.exp V),
          ((2 / V) * (‖𝒟 u‖ / u ^ 2) + (2 / V) * (2 + Real.log r) / u) :=
        MeasureTheory.setIntegral_mono_on hΔ_int hsum_int measurableSet_Ioc hpt_Δ
    _ = (2 / V) * (∫ u in Set.Ioc (Real.exp (V / 2)) (Real.exp V), ‖𝒟 u‖ / u ^ 2) +
          (2 / V) * (2 + Real.log r) *
            ∫ u in Set.Ioc (Real.exp (V / 2)) (Real.exp V), (1 : ℝ) / u := by
        rw [MeasureTheory.integral_add (h𝒟_int_set.const_mul _) hinv_u,
          MeasureTheory.integral_const_mul]
        congr 1
        rw [show (fun u : ℝ ↦ (2 / V) * (2 + Real.log r) / u) =
            fun u : ℝ ↦ ((2 / V) * (2 + Real.log r)) * ((1 : ℝ) / u) by ext u; ring,
          MeasureTheory.integral_const_mul]
    _ ≤ (2 / V) * (3 * Real.exp 2 * C_rep * L * δ_pow * V +
          (125 * Real.exp 2) * Real.sqrt (V / L)) + (2 / V) * (2 + Real.log r) * (V / 2) := by
        rw [hint_1u]; gcongr
    _ = (6 * Real.exp 2 * C_rep) * L * δ_pow + (250 * Real.exp 2) / Real.sqrt (V * L) +
          2 + Real.log r := by
        have hVL_eq : (2 / V) * (125 * Real.exp 2 * Real.sqrt (V / L)) =
            (250 * Real.exp 2) / Real.sqrt (V * L) := by
          rw [Real.sqrt_div hV_pos.le, Real.sqrt_mul hV_pos.le]
          have hVsq : Real.sqrt V * Real.sqrt V = V := Real.mul_self_sqrt hV_pos.le
          have hVs_ne : Real.sqrt V ≠ 0 := (Real.sqrt_pos.mpr hV_pos).ne'
          calc (2 / V) * (125 * Real.exp 2 * (Real.sqrt V / Real.sqrt L))
              = (250 * Real.exp 2) * (Real.sqrt V / (V * Real.sqrt L)) := by ring
            _ = (250 * Real.exp 2) * (Real.sqrt V / (Real.sqrt V * Real.sqrt V * Real.sqrt L)) := by
                rw [hVsq]
            _ = (250 * Real.exp 2) / (Real.sqrt V * Real.sqrt L) := by field_simp
        rw [mul_add, hVL_eq]; field_simp; ring
    _ ≤ (84 * Real.exp 2 * C0 * Real.exp C_cos) * L * (lam ^ lipAlpha + (log_z0 / L) ^ lipAlpha) +
          (250 * Real.exp 2) / Real.sqrt (V * L) + 2 + lam * L := by
        have hC_eq : 6 * Real.exp 2 * C_rep = 84 * Real.exp 2 * C0 * Real.exp C_cos := by
          dsimp only [C_rep]; ring
        rw [hC_eq]; linarith


/-- **Shifted dyadic $L^1$ mean-value bound**: there exist absolute constants
$C_{\mathrm{dy}}, c > 0$ such that for every $1$-bounded completely multiplicative
$f : \mathrm{ArithmeticFunction}\,\mathbb{C}$, $x \ge 3$ with $\log x > 500$, $1 \le y \le x$,
$\lambda \in (0, 1]$ with $\log(x/y) \le \lambda \log x$,
$\max(2, 16 c (\log(\log x + 2))^2) \le V \le \log x$, $|t_1| \le 2 (\log x)^2$, and
$\mathbb{D}^2(f, n^{it_1}; x) \le (1 - 2/\pi) \log(1 / \max(\lambda, \log z_0 / \log x))$,
$$\int_{e^{V/2}}^{e^V} \frac{\|\Delta(u)\|}{u^2}\,du
  \le C_{\mathrm{dy}} \log x \left(\lambda^{1 - 2/\pi}
    + \left(\frac{\log z_0}{\log x}\right)^{1 - 2/\pi}\right)
    + \frac{250 e^2}{\sqrt{V \log x}} + 2 + \lambda \log x.$$ -/
theorem dyadic_integral_norm_shifted_diff_le :
    ∃ C_dy c_cos : ℝ, 0 < C_dy ∧ 0 < c_cos ∧
      ∀ {f : ArithmeticFunction ℂ}, f.IsCompletelyMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
        ∀ {x y lam V t₁ : ℝ}, 3 ≤ x → 500 < Real.log x → 1 ≤ y → y ≤ x →
          0 < lam → lam ≤ 1 → Real.log (x / y) ≤ lam * Real.log x →
          max 2 (16 * c_cos * (Real.log (Real.log x + 2)) ^ 2) ≤ V → V ≤ Real.log x →
          |t₁| ≤ 2 * (Real.log x) ^ 2 →
          distanceSq f (archTwist t₁) x ≤
            (1 - 2 / Real.pi) * Real.log (1 / max lam
              (max 2 (16 * c_cos * (Real.log (Real.log x + 2)) ^ 2) / Real.log x)) →
          let L := Real.log x
          let log_z0 := max 2 (16 * c_cos * (Real.log (L + 2)) ^ 2)
          let r := x / y
          let S : ℝ → ℂ := fun u ↦ ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n
          let Δ : ℝ → ℂ := fun u ↦ S u - (r : ℂ) ^ (1 + Complex.I * (t₁ : ℂ)) * S (u / r)
          ∫ u in Set.Ioc (Real.exp (V / 2)) (Real.exp V), ‖Δ u‖ / u ^ 2 ≤
            C_dy * L * (lam ^ (1 - 2 / Real.pi) + (log_z0 / L) ^ (1 - 2 / Real.pi)) +
              (250 * Real.exp 2) / Real.sqrt (V * L) + 2 + lam * L := by
  obtain ⟨C0, hC0, hL0⟩ := exists_norm_LSeries_le_log_mul_exp_neg_distanceSq
  obtain ⟨c_cos, C_cos, hc_cos, hC_cos, hcos⟩ := exists_cos_repulsion_distanceSqOn_ge
  refine ⟨84 * Real.exp 2 * C0 * Real.exp C_cos, c_cos, by positivity, hc_cos,
    fun {f} hf_cm hf {x y lam V t₁} hx hL hy hyx hlam0 hlam1 hxy_lam hV_lo hV_hi ht1 hMx ↦ ?_⟩
  exact dyadic_integral_norm_delta_le hf_cm hf hC0 hc_cos hC_cos
    (fun {g} hfm hfn {v} hv t ↦ by simpa using hL0 hfm hfn hv t)
    (fun {g} {t₁ t₂ z x} hfp hz2 hzx hpi hcut ↦ by
      simpa [lipAlpha] using hcos hfp hz2 hzx hpi hcut)
    hx hL hy hyx hlam0 hlam1 hxy_lam hV_lo hV_hi ht1 hMx

end DyadicMellinAndThm1

end Pretentious
