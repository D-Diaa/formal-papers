module

public import PaperLib.Analysis.NormedSpace.UniformSmoothness
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Naor's 2-Smooth Banach Space Chernoff Inequality and Gaussian Sum Bounds

This module establishes Naor's exponential concentration inequality for sums of independent
zero-mean bounded random vectors in a `2`-uniformly smooth real Banach space, together with the
associated Rademacher, expectation, and Gaussian sum bounds, reusing
`NormedSpace.modulusOfSmoothness` from `PaperLib.Analysis.NormedSpace.UniformSmoothness`.

1. **Modulus lower bound and `2`-smooth potential averaging**: any nontrivial real normed space
   with quadratic modulus bound $\rho_X(\tau) \le s \tau^2$ for all $\tau > 0$ satisfies
   $s \ge 1 / 4$, obeys the parallelogram-type inequality
   $(\|x + y\|^2 + \|x - y\|^2) / 2 \le \|x\|^2 + 12 s \|y\|^2$, and satisfies the single-step
   averaging inequality for the smooth exponential potential
   $\Phi_{s, t}(x) = \exp(\sqrt{s^2 + t^2 \|x\|^2})$.
2. **Rademacher and independent sum MGF bounds**: induction over Rademacher signs yields
   $2^{-n} \sum_{\varepsilon \in \{\pm 1\}^n} \Phi_{s, t}(\sum_i \varepsilon_i x_i) \le
   \exp(s + 20 t^2 \sum_i \|x_i\|^2)$; symmetrization via Jensen's inequality and coordinatewise
   swap invariance on product spaces upgrades this to the MGF bound
   $\mathbb{E}[\exp(t \|\sum_i Z_i\|)] \le \exp(s + 80 t^2 n)$ for independent centered unit-ball
   random vectors $Z_i$.
3. **Naor's tail and expectation inequalities**: optimizing the MGF bound yields
   $\mu\{\|\sum_i Z_i\| \ge u \sqrt{n}\} \le \exp(s + 2 - u^2 / 320)$ for $n > 0$ (and the strict
   version for all $n \ge 0$), as well as $\mathbb{E}[\|\sum_i Z_i\|] \le 18 \sqrt{n s}$, with no
   auxiliary lower bound on $s$ (handling both nontrivial and subsingleton spaces).
4. **Gaussian sum MGF and expectation bounds**: combining Gaussian symmetry, the `2`-smooth
   potential averaging inequality, and infinite divisibility (`gaussianReal_conv_gaussianReal`)
   establishes the unrestricted Gaussian MGF bound
   $\mathbb{E}[\Phi_{s, t}(\sum_j g_j y_j)] \le \exp(s + 40 t^2 \sum_j v_j \|y_j\|^2)$ and the
   repaired expectation bound $\mathbb{E}[\|\sum_{i, v} g_{i, v} f_i(v)\|] \le 13 \sqrt{n s}$.
5. **Sharpness and counterexample**: on $X = \mathbb{R}$, $\rho_{\mathbb{R}}(\tau) \le \tau^2 / 4$
   holds for all $\tau$, and for $n = 1$ with unit weight and unit vector the Gaussian sum
   expectation equals $\sqrt{2 / \pi} > 1 / 2 = \sqrt{1 \cdot (1 / 4)}$, refuting the unscaled
   Gaussian expectation inequality without a universal multiplicative constant.

## Main declarations

- `ProbabilityTheory.one_fourth_le_of_modulusOfSmoothness_le_sq`: lower bound $1 / 4 \le s$ on
  nontrivial `2`-smooth real normed spaces.
- `ProbabilityTheory.two_smooth_norm_sq_avg_le`: quadratic norm averaging inequality
  $(\|x + y\|^2 + \|x - y\|^2) / 2 \le \|x\|^2 + 12 s \|y\|^2$.
- `ProbabilityTheory.smoothExpPot`, `ProbabilityTheory.smoothExpPot_def`,
  `ProbabilityTheory.convexOn_smoothExpPot`, `ProbabilityTheory.smoothExpPot_avg_le`: the smooth
  exponential potential $\exp(\sqrt{s^2 + t^2 \|x\|^2})$, its convexity, and its averaging bound.
- `ProbabilityTheory.rademacher_avg_smoothExpPot_le`,
  `ProbabilityTheory.rademacher_avg_smoothExpPot_le_of_norm_le_one`,
  `ProbabilityTheory.iIndepFun.integral_smoothExpPot_sum_le`,
  `ProbabilityTheory.iIndepFun.integral_exp_mul_norm_sum_le`: Rademacher and independent-sum
  exponential moment bounds.
- `ProbabilityTheory.iIndepFun.measureReal_norm_sum_ge_le_of_modulusOfSmoothness_le_sq`,
  `ProbabilityTheory.iIndepFun.measureReal_norm_sum_gt_le_of_modulusOfSmoothness_le_sq`,
  `ProbabilityTheory.iIndepFun.integral_norm_sum_le_of_modulusOfSmoothness_le_sq`: Naor's tail and
  expectation bounds.
- `ProbabilityTheory.integral_smoothExpPot_add_gaussianReal_le`,
  `ProbabilityTheory.integral_smoothExpPot_gaussian_sum_le`,
  `ProbabilityTheory.integral_norm_gaussian_sum_le`,
  `ProbabilityTheory.integral_norm_gaussian_weighted_sum_le`: Gaussian MGF and expectation bounds.
- `ProbabilityTheory.modulusOfSmoothness_real_le_quarter_sq`,
  `ProbabilityTheory.sqrt_quarter_lt_integral_norm_gaussian_sum_real`: sharpness on $\mathbb{R}$ and
  counterexample to the unscaled Gaussian sum expectation bound.
-/

public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Modulus of smoothness lower bound and 2-smooth potential averaging -/

section SmoothPotentialBasic

variable {X : Type*} [NormedAddCommGroup X]

/-- The smooth exponential potential $\Phi_{s, t}(x) = \exp(\sqrt{s^2 + t^2 \|x\|^2})$ on a
normed additive group. -/
noncomputable def smoothExpPot (s t : ℝ) (x : X) : ℝ :=
  Real.exp (Real.sqrt (s ^ 2 + t ^ 2 * ‖x‖ ^ 2))

/-- Defining formula for `ProbabilityTheory.smoothExpPot`. -/
theorem smoothExpPot_def (s t : ℝ) (x : X) :
    smoothExpPot s t x = Real.exp (Real.sqrt (s ^ 2 + t ^ 2 * ‖x‖ ^ 2)) :=
  (rfl)

/-- `smoothExpPot` takes strictly positive values everywhere. -/
theorem smoothExpPot_pos (s t : ℝ) (x : X) : 0 < smoothExpPot s t x :=
  Real.exp_pos _

/-- `smoothExpPot` takes nonnegative values everywhere. -/
theorem smoothExpPot_nonneg (s t : ℝ) (x : X) : 0 ≤ smoothExpPot s t x :=
  (smoothExpPot_pos s t x).le

/-- `smoothExpPot` is even in the vector argument. -/
@[simp, grind =]
theorem smoothExpPot_neg (s t : ℝ) (x : X) : smoothExpPot s t (-x) = smoothExpPot s t x := by
  simp [smoothExpPot]

/-- At the origin, `smoothExpPot s t 0 = Real.exp s` whenever `0 ≤ s`. -/
@[simp, grind =]
theorem smoothExpPot_zero {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    smoothExpPot s t (0 : X) = Real.exp s := by
  simp [smoothExpPot, Real.sqrt_sq hs]

/-- For `0 ≤ t`, `smoothExpPot s t x` dominates `Real.exp (t * ‖x‖)`. -/
theorem exp_mul_norm_le_smoothExpPot (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    Real.exp (t * ‖x‖) ≤ smoothExpPot s t x := by
  rw [smoothExpPot_def, Real.exp_le_exp, ← Real.sqrt_sq (mul_nonneg ht (norm_nonneg x)), mul_pow]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg s])

/-- `smoothExpPot s t` is continuous on `X`. -/
theorem continuous_smoothExpPot (s t : ℝ) : Continuous (smoothExpPot s t : X → ℝ) := by
  unfold smoothExpPot
  fun_prop

end SmoothPotentialBasic

section SmoothPotential

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma zero_le_of_modulusOfSmoothness_le_sq {s : ℝ}
    (hρ : ∀ τ > 0, NormedSpace.modulusOfSmoothness X τ ≤ s * τ ^ 2) :
    0 ≤ s := by
  have h1 := NormedSpace.modulusOfSmoothness_nonneg X 1
  have h2 := hρ 1 one_pos
  linarith

/-- In any nontrivial real normed space whose modulus of smoothness satisfies
$\rho_X(\tau) \le s \tau^2$ for all $\tau > 0$, one necessarily has $1 / 4 \le s$. -/
theorem one_fourth_le_of_modulusOfSmoothness_le_sq [Nontrivial X] {s : ℝ}
    (hρ : ∀ τ > 0, NormedSpace.modulusOfSmoothness X τ ≤ s * τ ^ 2) :
    1 / 4 ≤ s := by
  obtain ⟨u, hu⟩ := exists_norm_eq X zero_le_one
  have hlow := NormedSpace.le_modulusOfSmoothness X (τ := 2) hu.le hu.le
  have h1 : ‖u + (2 : ℝ) • u‖ = 3 := by
    have : u + (2 : ℝ) • u = (3 : ℝ) • u := by
      rw [show (3 : ℝ) = 1 + 2 by norm_num, add_smul, one_smul]
    rw [this, norm_smul, Real.norm_of_nonneg (by norm_num), hu, mul_one]
  have h2 : ‖u - (2 : ℝ) • u‖ = 1 := by
    have : u - (2 : ℝ) • u = (-1 : ℝ) • u := by
      rw [show (-1 : ℝ) = 1 - 2 by norm_num, sub_smul, one_smul]
    rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_one, hu, mul_one]
  rw [h1, h2] at hlow
  have hup := hρ 2 two_pos
  linarith

private lemma two_smooth_unit_sq_avg_le {s : ℝ} (hs : 1 / 4 ≤ s)
    (hρ : ∀ τ > 0, NormedSpace.modulusOfSmoothness X τ ≤ s * τ ^ 2)
    {u v : X} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {τ : ℝ} (hτ : 0 < τ) :
    (‖u + τ • v‖ ^ 2 + ‖u - τ • v‖ ^ 2) / 2 ≤ 1 + 12 * s * τ ^ 2 := by
  set p := ‖u + τ • v‖
  set q := ‖u - τ • v‖
  have hp_le : p ≤ 1 + τ := (norm_add_le _ _).trans
    (by rw [hu, norm_smul, Real.norm_of_nonneg hτ.le, hv, mul_one])
  have hq_le : q ≤ 1 + τ := (norm_sub_le _ _).trans
    (by rw [hu, norm_smul, Real.norm_of_nonneg hτ.le, hv, mul_one])
  rcases le_or_gt τ 1 with hτ1 | hτ1
  · have hM_ge : 1 ≤ (p + q) / 2 := by
      have h2u : ‖(2 : ℝ) • u‖ ≤ p + q := by
        rw [show (2 : ℝ) • u = (u + τ • v) + (u - τ • v) by rw [two_smul]; abel]
        exact norm_add_le _ _
      rw [norm_smul, Real.norm_of_nonneg zero_le_two, hu, mul_one] at h2u
      linarith
    have hM_le : (p + q) / 2 - 1 ≤ s * τ ^ 2 :=
      (NormedSpace.le_modulusOfSmoothness X (τ := τ) hu.le hv.le).trans (hρ τ hτ)
    have hD_le : |p - q| ≤ 2 * τ := by
      calc |p - q| ≤ ‖(u + τ • v) - (u - τ • v)‖ := abs_norm_sub_norm_le _ _
        _ = ‖(2 * τ) • v‖ := by congr 1; rw [mul_smul, two_smul]; abel
        _ = 2 * τ := by rw [norm_smul, Real.norm_of_nonneg (by positivity), hv, mul_one]
    have hD_sq : ((p - q) / 2) ^ 2 ≤ τ ^ 2 := by
      have h1 : |(p - q) / 2| ≤ τ := by
        rw [abs_div, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
        linarith
      nlinarith [sq_abs ((p - q) / 2), abs_nonneg ((p - q) / 2)]
    have hM_sq : ((p + q) / 2) ^ 2 ≤ 1 + 3 * s * τ ^ 2 := by nlinarith
    have halg : (p ^ 2 + q ^ 2) / 2 = ((p + q) / 2) ^ 2 + ((p - q) / 2) ^ 2 := by ring
    nlinarith [sq_nonneg τ]
  · have hp0 : 0 ≤ p := norm_nonneg _
    have hq0 : 0 ≤ q := norm_nonneg _
    nlinarith [sq_nonneg τ]

/-- Quadratic norm-averaging inequality in a `2`-smooth real normed space: if $1 / 4 \le s$ and
$\rho_X(\tau) \le s \tau^2$ for all $\tau > 0$, then for all $x, y \in X$,
$(\|x + y\|^2 + \|x - y\|^2) / 2 \le \|x\|^2 + 12 s \|y\|^2$. -/
theorem two_smooth_norm_sq_avg_le {s : ℝ} (hs : 1 / 4 ≤ s)
    (hρ : ∀ τ > 0, NormedSpace.modulusOfSmoothness X τ ≤ s * τ ^ 2) (x y : X) :
    (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / 2 ≤ ‖x‖ ^ 2 + 12 * s * ‖y‖ ^ 2 := by
  by_cases hx : x = 0
  · subst hx
    simp only [zero_add, zero_sub, norm_neg, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    nlinarith [sq_nonneg ‖y‖]
  by_cases hy : y = 0
  · subst hy
    simp
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set a := ‖x‖
  set b := ‖y‖
  set τ := b / a
  set u := a⁻¹ • x
  set v := b⁻¹ • y
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
  have hτ : 0 < τ := div_pos hy_pos hx_pos
  have hab_one : a * (τ * b⁻¹) = 1 := by dsimp [τ]; field_simp [hx_pos.ne', hy_pos.ne']
  have hadd : x + y = a • (u + τ • v) := by
    simp only [u, v, smul_add, smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul, hab_one]
  have hsub : x - y = a • (u - τ • v) := by
    simp only [u, v, smul_sub, smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul, hab_one]
  have hn1 : ‖x + y‖ = a * ‖u + τ • v‖ := by rw [hadd, norm_smul, Real.norm_of_nonneg hx_pos.le]
  have hn2 : ‖x - y‖ = a * ‖u - τ • v‖ := by rw [hsub, norm_smul, Real.norm_of_nonneg hx_pos.le]
  have hmul := mul_le_mul_of_nonneg_left (two_smooth_unit_sq_avg_le hs hρ hu hv hτ) (sq_nonneg a)
  have hscale : a ^ 2 * (1 + 12 * s * τ ^ 2) = a ^ 2 + 12 * s * b ^ 2 := by
    have : a ^ 2 * τ ^ 2 = b ^ 2 := by dsimp [τ]; field_simp [hx_pos.ne']
    nlinarith
  rw [hn1, hn2]
  nlinarith [hmul, hscale]

/-- `smoothExpPot s t` is convex on the whole normed space `X` for all real parameters `s, t`. -/
theorem convexOn_smoothExpPot (s t : ℝ) : ConvexOn ℝ Set.univ (smoothExpPot s t : X → ℝ) := by
  have hsqrt : ConvexOn ℝ Set.univ (fun x : X ↦ Real.sqrt (s ^ 2 + t ^ 2 * ‖x‖ ^ 2)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    set u := |t| * ‖x‖
    set v := |t| * ‖y‖
    have hnorm : |t| * ‖a • x + b • y‖ ≤ a * u + b * v := by
      have h1 : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
        (norm_add_le _ _).trans (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])
      linarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg t)]
    have hsq1 : t ^ 2 * ‖a • x + b • y‖ ^ 2 ≤ (a * u + b * v) ^ 2 := by
      rw [show t ^ 2 * ‖a • x + b • y‖ ^ 2 = (|t| * ‖a • x + b • y‖) ^ 2 by rw [mul_pow, sq_abs]]
      exact pow_le_pow_left₀ (by positivity) hnorm 2
    have hcs : s ^ 2 + u * v ≤ Real.sqrt ((s ^ 2 + u ^ 2) * (s ^ 2 + v ^ 2)) :=
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (s * (u - v))])
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hux : t ^ 2 * ‖x‖ ^ 2 = u ^ 2 := by dsimp [u]; rw [mul_pow, sq_abs]
    have hvy : t ^ 2 * ‖y‖ ^ 2 = v ^ 2 := by dsimp [v]; rw [mul_pow, sq_abs]
    rw [hux, hvy]
    have hexp : (a * Real.sqrt (s ^ 2 + u ^ 2) + b * Real.sqrt (s ^ 2 + v ^ 2)) ^ 2 =
        a ^ 2 * (s ^ 2 + u ^ 2) + b ^ 2 * (s ^ 2 + v ^ 2) +
        2 * (a * b) * Real.sqrt ((s ^ 2 + u ^ 2) * (s ^ 2 + v ^ 2)) := by
      calc _ = a ^ 2 * Real.sqrt (s ^ 2 + u ^ 2) ^ 2 + b ^ 2 * Real.sqrt (s ^ 2 + v ^ 2) ^ 2 +
              2 * (a * b) * (Real.sqrt (s ^ 2 + u ^ 2) * Real.sqrt (s ^ 2 + v ^ 2)) := by ring
        _ = _ := by
            rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
              ← Real.sqrt_mul (by positivity)]
    rw [hexp]
    have h2ab : 2 * (a * b) * (s ^ 2 + u * v) ≤
        2 * (a * b) * Real.sqrt ((s ^ 2 + u ^ 2) * (s ^ 2 + v ^ 2)) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    have h1 : s ^ 2 + (a * u + b * v) ^ 2 =
        a ^ 2 * (s ^ 2 + u ^ 2) + b ^ 2 * (s ^ 2 + v ^ 2) + 2 * (a * b) * (s ^ 2 + u * v) := by
      have hab_sq : (a + b) ^ 2 = 1 := by rw [hab, one_pow]
      nlinarith
    linarith
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smoothExpPot, smul_eq_mul]
  calc Real.exp (Real.sqrt (s ^ 2 + t ^ 2 * ‖a • x + b • y‖ ^ 2))
      ≤ Real.exp (a * Real.sqrt (s ^ 2 + t ^ 2 * ‖x‖ ^ 2) +
          b * Real.sqrt (s ^ 2 + t ^ 2 * ‖y‖ ^ 2)) :=
        Real.exp_le_exp.mpr (by
          simpa [smul_eq_mul] using hsqrt.2 (mem_univ x) (mem_univ y) ha hb hab)
    _ ≤ a * Real.exp (Real.sqrt (s ^ 2 + t ^ 2 * ‖x‖ ^ 2)) +
          b * Real.exp (Real.sqrt (s ^ 2 + t ^ 2 * ‖y‖ ^ 2)) := by
        simpa [smul_eq_mul] using convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab

private lemma abs_sqrt_add_sq_sub_le (s : ℝ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    |Real.sqrt (s ^ 2 + p ^ 2) - Real.sqrt (s ^ 2 + q ^ 2)| ≤ |p - q| := by
  have hle (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      Real.sqrt (s ^ 2 + a ^ 2) ≤ Real.sqrt (s ^ 2 + b ^ 2) + |a - b| := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hb_le : b ≤ Real.sqrt (s ^ 2 + b ^ 2) :=
      (Real.sqrt_sq hb).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg s]))
    have hab : a ≤ b + |a - b| := by linarith [le_abs_self (a - b)]
    have hsq : Real.sqrt (s ^ 2 + b ^ 2) ^ 2 = s ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith [abs_nonneg (a - b), sq_abs (a - b)]
  rw [abs_le]
  exact ⟨by have h := hle q p hq hp; rw [abs_sub_comm] at h; linarith, by linarith [hle p q hp hq]⟩

/-- Single-step `2`-smooth potential averaging inequality: if $1 / 4 \le s$ and
$\rho_X(\tau) \le s \tau^2$ for all $\tau > 0$, then for every $t \in \mathbb{R}$ and all
$x, y \in X$,
$(\Phi_{s, t}(x + y) + \Phi_{s, t}(x - y)) / 2 \le \Phi_{s, t}(x) \exp(20 t^2 \|y\|^2)$. -/
theorem smoothExpPot_avg_le {s : ℝ} (hs : 1 / 4 ≤ s)
    (hρ : ∀ τ > 0, NormedSpace.modulusOfSmoothness X τ ≤ s * τ ^ 2) (t : ℝ) (x y : X) :
    (smoothExpPot s t (x + y) + smoothExpPot s t (x - y)) / 2 ≤
      smoothExpPot s t x * Real.exp (20 * t ^ 2 * ‖y‖ ^ 2) := by
  set a := Real.sqrt (s ^ 2 + t ^ 2 * ‖x‖ ^ 2)
  set ap := Real.sqrt (s ^ 2 + t ^ 2 * ‖x + y‖ ^ 2)
  set am := Real.sqrt (s ^ 2 + t ^ 2 * ‖x - y‖ ^ 2)
  set r := |t| * ‖y‖
  have hs0 : 0 ≤ s := by linarith
  have ha_ge : s ≤ a :=
    (Real.sqrt_sq hs0).symm.trans_le
      (Real.sqrt_le_sqrt (by linarith [mul_nonneg (sq_nonneg t) (sq_nonneg ‖x‖)]))
  have hr2 : r ^ 2 = t ^ 2 * ‖y‖ ^ 2 := by dsimp [r]; rw [mul_pow, sq_abs]
  have havg_sq : (ap ^ 2 + am ^ 2) / 2 ≤ a ^ 2 + 12 * s * r ^ 2 := by
    have h1 := two_smooth_norm_sq_avg_le hs hρ x y
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      hr2]
    nlinarith [sq_nonneg t]
  have hm_le : (ap + am) / 2 - a ≤ 6 * r ^ 2 := by
    have hcs : ((ap + am) / 2) ^ 2 ≤ (ap ^ 2 + am ^ 2) / 2 := by nlinarith [sq_nonneg (ap - am)]
    have hle_rhs : ((ap + am) / 2) ^ 2 ≤ (a + 6 * r ^ 2) ^ 2 := by
      nlinarith [ha_ge, sq_nonneg (r ^ 2)]
    have hnn : 0 ≤ a + 6 * r ^ 2 := by positivity
    nlinarith [Real.sqrt_nonneg (s ^ 2 + t ^ 2 * ‖x + y‖ ^ 2),
      Real.sqrt_nonneg (s ^ 2 + t ^ 2 * ‖x - y‖ ^ 2)]
  have hd_le : |(ap - am) / 2| ≤ r := by
    have hp : t ^ 2 * ‖x + y‖ ^ 2 = (|t| * ‖x + y‖) ^ 2 := by rw [mul_pow, sq_abs]
    have hm : t ^ 2 * ‖x - y‖ ^ 2 = (|t| * ‖x - y‖) ^ 2 := by rw [mul_pow, sq_abs]
    have hlip : |ap - am| ≤ |(|t| * ‖x + y‖) - |t| * ‖x - y‖| := by
      simpa only [ap, am, hp, hm] using
        abs_sqrt_add_sq_sub_le s (p := |t| * ‖x + y‖) (q := |t| * ‖x - y‖)
          (by positivity) (by positivity)
    have htri : |(|t| * ‖x + y‖) - |t| * ‖x - y‖| ≤ 2 * r := by
      rw [← mul_sub, abs_mul, abs_abs]
      have hsub : |‖x + y‖ - ‖x - y‖| ≤ 2 * ‖y‖ := by
        calc |‖x + y‖ - ‖x - y‖| ≤ ‖(x + y) - (x - y)‖ := abs_norm_sub_norm_le _ _
          _ = ‖(2 : ℝ) • y‖ := by congr 1; rw [two_smul]; abel
          _ = 2 * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      linarith [mul_le_mul_of_nonneg_left hsub (abs_nonneg t)]
    rw [abs_div, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
    linarith
  have hd_sq : ((ap - am) / 2) ^ 2 ≤ r ^ 2 := by
    nlinarith [sq_abs ((ap - am) / 2), abs_nonneg ((ap - am) / 2)]
  have hcosh_id :
      (Real.exp ap + Real.exp am) / 2 =
        Real.exp a * (Real.exp ((ap + am) / 2 - a) * Real.cosh ((ap - am) / 2)) := by
    rw [Real.cosh_eq]
    have h1 : Real.exp a * (Real.exp ((ap + am) / 2 - a) * Real.exp ((ap - am) / 2)) =
        Real.exp ap := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp a * (Real.exp ((ap + am) / 2 - a) * Real.exp (-((ap - am) / 2))) =
        Real.exp am := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linarith
  have hstep :
      Real.exp ((ap + am) / 2 - a) * Real.cosh ((ap - am) / 2) ≤
        Real.exp (20 * t ^ 2 * ‖y‖ ^ 2) := by
    calc Real.exp ((ap + am) / 2 - a) * Real.cosh ((ap - am) / 2)
        ≤ Real.exp (6 * r ^ 2) * Real.exp (((ap - am) / 2) ^ 2 / 2) :=
          mul_le_mul (Real.exp_le_exp.mpr hm_le) (Real.cosh_le_exp_half_sq _)
            (Real.cosh_pos _).le (Real.exp_pos _).le
      _ ≤ Real.exp (6 * r ^ 2) * Real.exp (r ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
      _ = Real.exp (13 / 2 * r ^ 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (20 * t ^ 2 * ‖y‖ ^ 2) := by
          rw [Real.exp_le_exp, hr2]
          nlinarith [sq_nonneg t, sq_nonneg ‖y‖]
  simpa only [smoothExpPot, a, ap, am, hcosh_id] using
    mul_le_mul_of_nonneg_left hstep (Real.exp_pos a).le

private lemma linear_mgf_to_expectation_le {E s V c : ℝ} (hs : 0 < s) (hV : 0 ≤ V) (hc : 0 < c)
    (hlin : ∀ t > 0, t * E ≤ s + c * t ^ 2 * V) :
    E ≤ 2 * Real.sqrt (c * (V * s)) := by
  rcases eq_or_lt_of_le hV with rfl | hV_pos
  · rw [zero_mul, mul_zero, Real.sqrt_zero, mul_zero]
    by_contra! hgt
    have h := hlin (2 * s / E) (by positivity)
    rw [mul_zero, add_zero, div_mul_cancel₀ _ hgt.ne'] at h
    linarith
  · set t := Real.sqrt (s / (c * V))
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have ht_sq : t ^ 2 = s / (c * V) := Real.sq_sqrt (by positivity)
    have h := hlin t ht_pos
    have hrhs : s + c * t ^ 2 * V = 2 * s := by
      rw [ht_sq]; field_simp [hc.ne', hV_pos.ne']; ring
    rw [hrhs] at h
    have hdiv : E ≤ 2 * s / t := (le_div_iff₀' ht_pos).mpr h
    refine hdiv.trans_eq ?_
    have hsq_eq : (2 * s / t) ^ 2 = (2 * Real.sqrt (c * (V * s))) ^ 2 := by
      rw [div_pow, mul_pow, ht_sq, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hc.ne', hV_pos.ne', hs.ne']
    have h1 : 0 ≤ 2 * s / t := by positivity
    have h2 : 0 ≤ 2 * Real.sqrt (c * (V * s)) := by positivity
    nlinarith

end SmoothPotential

/-! ### 2. Rademacher and independent-sum MGF bounds -/

section RademacherMGF

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma rademacher_avg_smoothExpPot_shift_le {n : ℕ} {s : ℝ} (hs : 1 / 4 ≤ s)
    (hρ : ∀ τ > 0, NormedSpace.modulusOfSmoothness X τ ≤ s * τ ^ 2)
    (t : ℝ) (x₀ : X) (x : Fin n → X) :
    ((2 : ℝ) ^ n)⁻¹ *
        ∑ ε : Fin n → Bool,
          smoothExpPot s t (x₀ + ∑ i : Fin n, (if ε i then (1 : ℝ) else -1) • x i) ≤
      smoothExpPot s t x₀ * Real.exp (20 * t ^ 2 * ∑ i : Fin n, ‖x i‖ ^ 2) := by
  induction n generalizing x₀ with
  | zero => simp
  | succ n ih =>
    let e : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool :=
      { toFun := fun ε ↦ (fun i ↦ ε i.castSucc, ε (Fin.last n))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun ε ↦ by ext i; refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc]
        right_inv := fun ⟨ε₀, b⟩ ↦ by ext i <;> simp [Fin.snoc] }
    have hsum :
        ∑ ε : Fin (n + 1) → Bool,
            smoothExpPot s t (x₀ + ∑ i : Fin (n + 1), (if ε i then (1 : ℝ) else -1) • x i) =
          ∑ ε₀ : Fin n → Bool,
            (smoothExpPot s t
                ((x₀ + ∑ i : Fin n, (if ε₀ i then (1 : ℝ) else -1) • x i.castSucc) +
                  x (Fin.last n)) +
              smoothExpPot s t
                ((x₀ + ∑ i : Fin n, (if ε₀ i then (1 : ℝ) else -1) • x i.castSucc) -
                  x (Fin.last n))) := by
      rw [Fintype.sum_equiv e _ (fun p ↦
        smoothExpPot s t (x₀ + ∑ i : Fin (n + 1), (if e.symm p i then (1 : ℝ) else -1) • x i))
        (fun ε ↦ by simp), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ε₀ _ ↦ ?_
      rw [Fintype.sum_bool]
      congr 1
      · congr 1; rw [Fin.sum_univ_castSucc, ← add_assoc]; simp [e, Fin.snoc]
      · congr 1; rw [Fin.sum_univ_castSucc, ← add_assoc, sub_eq_add_neg]; simp [e, Fin.snoc]
    have hstep :
        ∑ ε₀ : Fin n → Bool,
            (smoothExpPot s t
                ((x₀ + ∑ i : Fin n, (if ε₀ i then (1 : ℝ) else -1) • x i.castSucc) +
                  x (Fin.last n)) +
              smoothExpPot s t
                ((x₀ + ∑ i : Fin n, (if ε₀ i then (1 : ℝ) else -1) • x i.castSucc) -
                  x (Fin.last n))) ≤
          ∑ ε₀ : Fin n → Bool,
            2 * (smoothExpPot s t
                  (x₀ + ∑ i : Fin n, (if ε₀ i then (1 : ℝ) else -1) • x i.castSucc) *
                Real.exp (20 * t ^ 2 * ‖x (Fin.last n)‖ ^ 2)) :=
      Finset.sum_le_sum fun ε₀ _ ↦ by
        linarith [smoothExpPot_avg_le hs hρ t
          (x₀ + ∑ i : Fin n, (if ε₀ i then (1 : ℝ) else -1) • x i.castSucc) (x (Fin.last n))]
    have hmul :
        ((2 : ℝ) ^ (n + 1))⁻¹ *
            ∑ ε : Fin (n + 1) → Bool,
              smoothExpPot s t (x₀ + ∑ i : Fin (n + 1), (if ε i then (1 : ℝ) else -1) • x i) ≤
          (((2 : ℝ) ^ n)⁻¹ *
              ∑ ε₀ : Fin n → Bool,
                smoothExpPot s t
                  (x₀ + ∑ i : Fin n, (if ε₀ i then (1 : ℝ) else -1) • x i.castSucc)) *
            Real.exp (20 * t ^ 2 * ‖x (Fin.last n)‖ ^ 2) := by
      rw [hsum]
      calc _ ≤ ((2 : ℝ) ^ (n + 1))⁻¹ * _ := mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = _ := by rw [← Finset.mul_sum, ← Finset.sum_mul, pow_succ, mul_inv]; ring
    calc _ ≤ (smoothExpPot s t x₀ *
            Real.exp (20 * t ^ 2 * ∑ i : Fin n, ‖x i.castSucc‖ ^ 2)) *
          Real.exp (20 * t ^ 2 * ‖x (Fin.last n)‖ ^ 2) :=
          hmul.trans (mul_le_mul_of_nonneg_right (ih x₀ (fun i ↦ x i.castSucc)) (Real.exp_pos _).le)
      _ = smoothExpPot s t x₀ * Real.exp (20 * t ^ 2 * ∑ i : Fin (n + 1), ‖x i‖ ^ 2) := by
          rw [mul_assoc, ← Real.exp_add, Fin.sum_univ_castSucc]; congr 2; ring

/-- Rademacher average bound for `smoothExpPot` in a `2`-smooth real normed space:
$2^{-n} \sum_{\varepsilon \in \{\pm 1\}^n} \Phi_{s, t}(\sum_{i=1}^n \varepsilon_i x_i) \le
\exp(s + 20 t^2 \sum_{i=1}^n \|x_i\|^2)$. -/
theorem rademacher_avg_smoothExpPot_le {n : ℕ} {s : ℝ} (hs : 1 / 4 ≤ s)
    (hρ : ∀ τ > 0, NormedSpace.modulusOfSmoothness X τ ≤ s * τ ^ 2)
    (t : ℝ) (x : Fin n → X) :
    ((2 : ℝ) ^ n)⁻¹ *
        ∑ ε : Fin n → Bool,
          smoothExpPot s t (∑ i : Fin n, (if ε i then (1 : ℝ) else -1) • x i) ≤
      Real.exp (s + 20 * t ^ 2 * ∑ i : Fin n, ‖x i‖ ^ 2) := by
  have h := rademacher_avg_smoothExpPot_shift_le hs hρ t 0 x
  simp only [zero_add, smoothExpPot_zero (by linarith : 0 ≤ s), ← Real.exp_add] at h
  exact h

/-- Unit-ball specialization of the Rademacher average bound for `smoothExpPot`: when
$\|x_i\| \le 1$ for all $i$, the average is at most $\exp(s + 20 t^2 n)$. -/
theorem rademacher_avg_smoothExpPot_le_of_norm_le_one {n : ℕ} {s : ℝ} (hs : 1 / 4 ≤ s)
    (hρ : ∀ τ > 0, NormedSpace.modulusOfSmoothness X τ ≤ s * τ ^ 2)
    (t : ℝ) {x : Fin n → X} (hx : ∀ i, ‖x i‖ ≤ 1) :
    ((2 : ℝ) ^ n)⁻¹ *
        ∑ ε : Fin n → Bool,
          smoothExpPot s t (∑ i : Fin n, (if ε i then (1 : ℝ) else -1) • x i) ≤
      Real.exp (s + 20 * t ^ 2 * n) := by
  refine (rademacher_avg_smoothExpPot_le hs hρ t x).trans (Real.exp_le_exp.mpr ?_)
  have hsum : ∑ i : Fin n, ‖x i‖ ^ 2 ≤ n := by
    calc ∑ i : Fin n, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ by nlinarith [hx i, norm_nonneg (x i)]
      _ = n := by simp
  nlinarith [sq_nonneg t]

end RademacherMGF

section IndependentMGF

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [BorelSpace X]
  [SecondCountableTopology X] in
private lemma measurePreserving_swap_prod_pi {n : ℕ} (ν : Fin n → Measure X)
    [∀ i, SigmaFinite (ν i)] (ε : Fin n → Bool) :
    MeasurePreserving
      (fun p : (Fin n → X) × (Fin n → X) ↦
        (fun i ↦ if ε i then p.1 i else p.2 i, fun i ↦ if ε i then p.2 i else p.1 i))
      ((Measure.pi ν).prod (Measure.pi ν)) ((Measure.pi ν).prod (Measure.pi ν)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow X X (Fin n)
  have he := measurePreserving_arrowProdEquivProdArrow X X (Fin n) ν ν
  let sw : (i : Fin n) → X × X → X × X := fun i ↦ if ε i then id else Prod.swap
  have hsw : ∀ i, MeasurePreserving (sw i) ((ν i).prod (ν i)) ((ν i).prod (ν i)) := by
    intro i
    cases hε : ε i
    · simpa [sw, hε] using Measure.measurePreserving_swap (μ := ν i) (ν := ν i)
    · simpa [sw, hε] using MeasurePreserving.id ((ν i).prod (ν i))
  have hcomp := he.comp ((measurePreserving_pi _ _ hsw).comp he.symm)
  convert hcomp using 1
  ext p i <;> cases hε : ε i <;> simp [sw, hε, MeasurableEquiv.arrowProdEquivProdArrow]

omit [NormedSpace ℝ X] [CompleteSpace X] in
private lemma integrable_smoothExpPot_of_ae_norm_le {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsFiniteMeasure P] {f : α → X} (hf : AEMeasurable f P)
    {M : ℝ} (hM : ∀ᵐ a ∂P, ‖f a‖ ≤ M) (s t : ℝ) :
    Integrable (fun a ↦ smoothExpPot s t (f a)) P := by
  refine Integrable.of_bound
    ((continuous_smoothExpPot s t).comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Real.exp (Real.sqrt (s ^ 2 + t ^ 2 * max M 0 ^ 2))) ?_
  filter_upwards [hM] with a ha
  rw [Real.norm_of_nonneg (smoothExpPot_nonneg s t (f a)), smoothExpPot_def, Real.exp_le_exp]
  refine Real.sqrt_le_sqrt ?_
  have hnorm : ‖f a‖ ^ 2 ≤ max M 0 ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (ha.trans (le_max_left M 0)) 2
  nlinarith [sq_nonneg t]

omit [NormedSpace ℝ X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] in
private lemma ae_norm_sum_le_card {n : ℕ} {Z : Fin n → Ω → X}
    (hbound : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1) :
    ∀ᵐ ω ∂μ, ‖∑ i : Fin n, Z i ω‖ ≤ (n : ℝ) := by
  filter_upwards [ae_all_iff.mpr hbound] with ω hω
  calc ‖∑ i : Fin n, Z i ω‖ ≤ ∑ i : Fin n, ‖Z i ω‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hω i
    _ = n := by simp

omit [NormedSpace ℝ X] [CompleteSpace X] in
private lemma integrable_exp_mul_norm_sum_of_ae_bound [IsFiniteMeasure μ] {n : ℕ}
    {Z : Fin n → Ω → X} (hmeas : ∀ i, AEMeasurable (Z i) μ)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ Real.exp (t * ‖∑ i : Fin n, Z i ω‖)) μ := by
  have hsum_meas : AEMeasurable (fun ω ↦ ∑ i : Fin n, Z i ω) μ :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ hmeas i
  refine Integrable.of_bound
    ((Real.continuous_exp.comp (continuous_const.mul continuous_norm)).comp_aestronglyMeasurable
      hsum_meas.aestronglyMeasurable)
    (Real.exp (t * n)) ?_
  filter_upwards [ae_norm_sum_le_card hbound] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left hω ht

private lemma desymmetrize_smoothExpPot_pi {n : ℕ} (ν : Fin n → Measure X)
    [∀ i, IsProbabilityMeasure (ν i)]
    (hν_bound : ∀ i, ∀ᵐ z ∂(ν i), ‖z‖ ≤ 1)
    (hν_mean : ∀ i, ∫ z, z ∂(ν i) = 0) (s t : ℝ) :
    ∫ x : Fin n → X, smoothExpPot s t (∑ i : Fin n, x i) ∂Measure.pi ν ≤
      ∫ p : (Fin n → X) × (Fin n → X),
        smoothExpPot s t (∑ i : Fin n, (p.1 i - p.2 i))
          ∂((Measure.pi ν).prod (Measure.pi ν)) := by
  set P := Measure.pi ν
  have hP_bound_coord : ∀ i, ∀ᵐ x ∂P, ‖x i‖ ≤ 1 := fun i ↦
    (measurePreserving_eval ν i).quasiMeasurePreserving.ae (hν_bound i)
  have hP_bound : ∀ᵐ x ∂P, ∀ i : Fin n, ‖x i‖ ≤ 1 := ae_all_iff.mpr hP_bound_coord
  have hP_sum_bound : ∀ᵐ x ∂P, ‖∑ i : Fin n, x i‖ ≤ (n : ℝ) :=
    ae_norm_sum_le_card hP_bound_coord
  have hP_sum_int : Integrable (fun x : Fin n → X ↦ ∑ i : Fin n, x i) P :=
    Integrable.of_bound (continuous_finsetSum _ fun i _ ↦ continuous_apply i).aestronglyMeasurable
      n hP_sum_bound
  have hP_mean : ∫ y : Fin n → X, (∑ i : Fin n, y i) ∂P = 0 := by
    rw [integral_finsetSum _ fun i _ ↦
      Integrable.of_bound (continuous_apply i).aestronglyMeasurable 1 (hP_bound_coord i)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hm := integral_map (measurable_pi_apply i).aemeasurable
      (aestronglyMeasurable_id (μ := P.map (Function.eval i))) (μ := P)
    rw [(measurePreserving_eval ν i).map_eq] at hm
    exact hm.symm.trans (hν_mean i)
  have hPP_bound : ∀ᵐ p ∂(P.prod P), (∀ i, ‖p.1 i‖ ≤ 1) ∧ (∀ i, ‖p.2 i‖ ≤ 1) :=
    ((measurePreserving_fst (μ := P) (ν := P)).quasiMeasurePreserving.ae hP_bound).and
      ((measurePreserving_snd (μ := P) (ν := P)).quasiMeasurePreserving.ae hP_bound)
  have hPP_diff_bound : ∀ᵐ p ∂(P.prod P), ‖∑ i : Fin n, (p.1 i - p.2 i)‖ ≤ 2 * (n : ℝ) := by
    filter_upwards [hPP_bound] with p ⟨h1, h2⟩
    calc ‖∑ i : Fin n, (p.1 i - p.2 i)‖
        ≤ ∑ i : Fin n, ‖p.1 i - p.2 i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, (2 : ℝ) := Finset.sum_le_sum fun i _ ↦
          (norm_sub_le _ _).trans (by linarith [h1 i, h2 i])
      _ = 2 * n := by simp [mul_comm]
  have hcont_diff : Continuous (fun p : (Fin n → X) × (Fin n → X) ↦
      ∑ i : Fin n, (p.1 i - p.2 i)) :=
    continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp continuous_fst).sub ((continuous_apply i).comp continuous_snd)
  have hF_int := integrable_smoothExpPot_of_ae_norm_le hcont_diff.aemeasurable hPP_diff_bound s t
  have hG_int := integrable_smoothExpPot_of_ae_norm_le
    (continuous_finsetSum _ fun i _ ↦ continuous_apply i).aemeasurable hP_sum_bound s t
  rw [integral_prod _ hF_int]
  refine integral_mono_ae hG_int hF_int.integral_prod_left ?_
  filter_upwards [hP_bound] with x hx
  have hsub_eq : (fun y : Fin n → X ↦ ∑ i : Fin n, (x i - y i)) =
      fun y : Fin n → X ↦ (∑ i : Fin n, x i) - ∑ i : Fin n, y i := by
    ext y; exact Finset.sum_sub_distrib x y
  have hsub_int : Integrable (fun y : Fin n → X ↦ ∑ i : Fin n, (x i - y i)) P := by
    rw [hsub_eq]; exact (integrable_const _).sub hP_sum_int
  have hsub_mean : ∫ y : Fin n → X, (∑ i : Fin n, (x i - y i)) ∂P = ∑ i : Fin n, x i := by
    rw [hsub_eq, integral_sub (integrable_const _) hP_sum_int, integral_const, probReal_univ,
      one_smul, hP_mean, sub_zero]
  have hsub_pot_int :
      Integrable (fun y : Fin n → X ↦ smoothExpPot s t (∑ i : Fin n, (x i - y i))) P := by
    simp_rw [Finset.sum_sub_distrib]
    refine integrable_smoothExpPot_of_ae_norm_le
      (aemeasurable_const.sub (Finset.aemeasurable_fun_sum _ fun i _ ↦
        (measurable_pi_apply i).aemeasurable)) (M := 2 * (n : ℝ)) ?_ s t
    filter_upwards [hP_bound] with y hy
    dsimp only [Pi.sub_apply]
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ i : Fin n, (x i - y i)‖
        ≤ ∑ i : Fin n, ‖x i - y i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, (2 : ℝ) := Finset.sum_le_sum fun i _ ↦
          (norm_sub_le _ _).trans (by linarith [hx i, hy i])
      _ = 2 * n := by simp [mul_comm]
  have h := (convexOn_smoothExpPot s t).map_integral_le
    (continuous_smoothExpPot s t).continuousOn isClosed_univ
    (Eventually.of_forall fun _ ↦ mem_univ _) hsub_int hsub_pot_int
  simpa only [Function.comp_def, hsub_mean] using h

omit [CompleteSpace X] in
private lemma integrable_smoothExpPot_sign_prod_pi {n : ℕ} (ν : Fin n → Measure X)
    [∀ i, IsProbabilityMeasure (ν i)]
    (hν_bound : ∀ i, ∀ᵐ z ∂(ν i), ‖z‖ ≤ 1) (s t : ℝ) (ε : Fin n → Bool) :
    Integrable (fun p : (Fin n → X) × (Fin n → X) ↦
      smoothExpPot s t (∑ i : Fin n, (if ε i then (1 : ℝ) else -1) • (p.1 i - p.2 i)))
      ((Measure.pi ν).prod (Measure.pi ν)) := by
  let P := Measure.pi ν
  have hP_bound : ∀ᵐ x ∂P, ∀ i : Fin n, ‖x i‖ ≤ 1 :=
    ae_all_iff.mpr fun i ↦ (measurePreserving_eval ν i).quasiMeasurePreserving.ae (hν_bound i)
  have hPP_bound : ∀ᵐ p ∂(P.prod P), (∀ i, ‖p.1 i‖ ≤ 1) ∧ (∀ i, ‖p.2 i‖ ≤ 1) :=
    ((measurePreserving_fst (μ := P) (ν := P)).quasiMeasurePreserving.ae hP_bound).and
      ((measurePreserving_snd (μ := P) (ν := P)).quasiMeasurePreserving.ae hP_bound)
  have hcont_sign : Continuous (fun p : (Fin n → X) × (Fin n → X) ↦
      ∑ i : Fin n, (if ε i then (1 : ℝ) else -1) • (p.1 i - p.2 i)) :=
    continuous_finsetSum _ fun i _ ↦
      continuous_const.smul
        (((continuous_apply i).comp continuous_fst).sub
          ((continuous_apply i).comp continuous_snd))
  refine integrable_smoothExpPot_of_ae_norm_le hcont_sign.aemeasurable (M := 2 * (n : ℝ)) ?_ s t
  filter_upwards [hPP_bound] with p ⟨h1, h2⟩
  calc ‖∑ i : Fin n, (if ε i then (1 : ℝ) else -1) • (p.1 i - p.2 i)‖
      ≤ ∑ i : Fin n, ‖(if ε i then (1 : ℝ) else -1) • (p.1 i - p.2 i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, (2 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        rw [norm_smul, show ‖(if ε i then (1 : ℝ) else -1)‖ = 1 by cases ε i <;> simp, one_mul]
        exact (norm_sub_le _ _).trans (by linarith [h1 i, h2 i])
    _ = 2 * n := by simp [mul_comm]

omit [CompleteSpace X] in
private lemma symmetrize_rademacher_smoothExpPot_prod_pi {n : ℕ} (ν : Fin n → Measure X)
    [∀ i, IsProbabilityMeasure (ν i)]
    (hν_bound : ∀ i, ∀ᵐ z ∂(ν i), ‖z‖ ≤ 1) (s t : ℝ) :
    ∫ p : (Fin n → X) × (Fin n → X),
        smoothExpPot s t (∑ i : Fin n, (p.1 i - p.2 i))
          ∂((Measure.pi ν).prod (Measure.pi ν)) =
      ∫ p : (Fin n → X) × (Fin n → X),
        ((2 : ℝ) ^ n)⁻¹ *
          ∑ ε : Fin n → Bool,
            smoothExpPot s t
              (∑ i : Fin n, (if ε i then (1 : ℝ) else -1) • (p.1 i - p.2 i))
        ∂((Measure.pi ν).prod (Measure.pi ν)) := by
  let P := Measure.pi ν
  have hcont : Continuous (fun p : (Fin n → X) × (Fin n → X) ↦
      smoothExpPot s t (∑ i : Fin n, (p.1 i - p.2 i))) :=
    (continuous_smoothExpPot s t).comp (continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp continuous_fst).sub ((continuous_apply i).comp continuous_snd))
  have hsign_eq : ∀ ε : Fin n → Bool,
      ∫ p : (Fin n → X) × (Fin n → X),
        smoothExpPot s t (∑ i : Fin n, (p.1 i - p.2 i)) ∂(P.prod P) =
      ∫ p : (Fin n → X) × (Fin n → X),
        smoothExpPot s t (∑ i : Fin n, (if ε i then (1 : ℝ) else -1) • (p.1 i - p.2 i))
          ∂(P.prod P) := by
    intro ε
    have hmp := measurePreserving_swap_prod_pi ν ε
    have h1 := integral_map hmp.measurable.aemeasurable hcont.aestronglyMeasurable (μ := P.prod P)
    rw [hmp.map_eq] at h1
    refine h1.trans (integral_congr_ae (Eventually.of_forall fun p ↦ ?_))
    exact congrArg (smoothExpPot s t) (Finset.sum_congr rfl fun i _ ↦ by
      cases hε : ε i <;> simp [hε])
  rw [integral_const_mul, integral_finsetSum Finset.univ fun (ε : Fin n → Bool) _ ↦
    integrable_smoothExpPot_sign_prod_pi ν hν_bound s t ε]
  have hsum :
      ∑ ε : Fin n → Bool,
          ∫ p : (Fin n → X) × (Fin n → X),
            smoothExpPot s t
              (∑ i : Fin n, (if ε i then (1 : ℝ) else -1) • (p.1 i - p.2 i)) ∂(P.prod P) =
        (2 : ℝ) ^ n *
          ∫ p : (Fin n → X) × (Fin n → X),
            smoothExpPot s t (∑ i : Fin n, (p.1 i - p.2 i)) ∂(P.prod P) := by
    simp_rw [← hsign_eq]
    simp [Fintype.card_pi, Fintype.card_bool]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Exponential potential MGF bound for sums of independent centered unit-ball random vectors in a
`2`-smooth real separable Banach space:
$\int \Phi_{s, t}(\sum_{i=1}^n Z_i)\,d\mu \le \exp(s + 80 t^2 n)$. -/
theorem iIndepFun.integral_smoothExpPot_sum_le {n : ℕ} {s : ℝ} (hs : 1 / 4 ≤ s)
    (hρ : ∀ τ > 0, NormedSpace.modulusOfSmoothness X τ ≤ s * τ ^ 2)
    {Z : Fin n → Ω → X} (hind : iIndepFun Z μ)
    (hmeas : ∀ i, AEMeasurable (Z i) μ)
    (hmean : ∀ i, ∫ ω, Z i ω ∂μ = 0)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1)
    (t : ℝ) :
    ∫ ω, smoothExpPot s t (∑ i : Fin n, Z i ω) ∂μ ≤ Real.exp (s + 80 * t ^ 2 * n) := by
  have hprob : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let ν : Fin n → Measure X := fun i ↦ μ.map (Z i)
  have hν_prob : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hmeas i)).mpr hprob
  let P : Measure (Fin n → X) := Measure.pi ν
  have hmap : μ.map (fun ω i ↦ Z i ω) = P := hind.map_fun_eq_pi_map hmeas
  have hν_bound : ∀ i, ∀ᵐ z ∂(ν i), ‖z‖ ≤ 1 := fun i ↦ by
    rw [ae_map_iff (hmeas i) (isClosed_le continuous_norm continuous_const).measurableSet]
    exact hbound i
  have hν_mean : ∀ i, ∫ z, z ∂(ν i) = 0 := fun i ↦
    (integral_map (hmeas i) aestronglyMeasurable_id).trans (hmean i)
  have hP_bound : ∀ᵐ x ∂P, ∀ i : Fin n, ‖x i‖ ≤ 1 :=
    ae_all_iff.mpr fun i ↦ (measurePreserving_eval ν i).quasiMeasurePreserving.ae (hν_bound i)
  have hPP_bound : ∀ᵐ p ∂(P.prod P), (∀ i, ‖p.1 i‖ ≤ 1) ∧ (∀ i, ‖p.2 i‖ ≤ 1) :=
    ((measurePreserving_fst (μ := P) (ν := P)).quasiMeasurePreserving.ae hP_bound).and
      ((measurePreserving_snd (μ := P) (ν := P)).quasiMeasurePreserving.ae hP_bound)
  have hpush :
      ∫ ω, smoothExpPot s t (∑ i : Fin n, Z i ω) ∂μ =
        ∫ x : Fin n → X, smoothExpPot s t (∑ i : Fin n, x i) ∂P := by
    rw [← hmap, integral_map (aemeasurable_pi_iff.mpr hmeas)]
    exact ((continuous_smoothExpPot s t).comp
      (continuous_finsetSum _ fun i _ ↦ continuous_apply i)).aestronglyMeasurable
  rw [hpush]
  refine (desymmetrize_smoothExpPot_pi ν hν_bound hν_mean s t).trans ?_
  rw [symmetrize_rademacher_smoothExpPot_prod_pi ν hν_bound s t]
  have hrad_int :=
    (integrable_finsetSum (Finset.univ : Finset (Fin n → Bool)) fun ε _ ↦
      integrable_smoothExpPot_sign_prod_pi ν hν_bound s t ε).const_mul ((2 : ℝ) ^ n)⁻¹
  have hbound_ae :
      ∀ᵐ p ∂(P.prod P),
        ((2 : ℝ) ^ n)⁻¹ *
            ∑ ε : Fin n → Bool,
              smoothExpPot s t
                (∑ i : Fin n, (if ε i then (1 : ℝ) else -1) • (p.1 i - p.2 i)) ≤
          Real.exp (s + 80 * t ^ 2 * n) := by
    filter_upwards [hPP_bound] with p ⟨h1, h2⟩
    refine (rademacher_avg_smoothExpPot_le hs hρ t (fun i ↦ p.1 i - p.2 i)).trans
      (Real.exp_le_exp.mpr ?_)
    have hsq : ∑ i : Fin n, ‖p.1 i - p.2 i‖ ^ 2 ≤ 4 * (n : ℝ) := by
      calc ∑ i : Fin n, ‖p.1 i - p.2 i‖ ^ 2
          ≤ ∑ _i : Fin n, (4 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              have hle : ‖p.1 i - p.2 i‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [h1 i, h2 i])
              nlinarith [norm_nonneg (p.1 i - p.2 i)]
        _ = 4 * n := by simp [mul_comm]
    nlinarith [sq_nonneg t]
  calc ∫ p : (Fin n → X) × (Fin n → X),
        ((2 : ℝ) ^ n)⁻¹ *
          ∑ ε : Fin n → Bool,
            smoothExpPot s t
              (∑ i : Fin n, (if ε i then (1 : ℝ) else -1) • (p.1 i - p.2 i)) ∂(P.prod P)
      ≤ ∫ _p : (Fin n → X) × (Fin n → X), Real.exp (s + 80 * t ^ 2 * n) ∂(P.prod P) :=
        integral_mono_ae hrad_int (integrable_const _) hbound_ae
    _ = Real.exp (s + 80 * t ^ 2 * n) := by simp

/-- Exponential moment bound for the norm of a sum of independent centered unit-ball random
vectors in a `2`-smooth real separable Banach space:
$\int \exp(t \|\sum_{i=1}^n Z_i\|)\,d\mu \le \exp(s + 80 t^2 n)$ for $t \ge 0$. -/
theorem iIndepFun.integral_exp_mul_norm_sum_le {n : ℕ} {s : ℝ} (hs : 1 / 4 ≤ s)
    (hρ : ∀ τ > 0, NormedSpace.modulusOfSmoothness X τ ≤ s * τ ^ 2)
    {Z : Fin n → Ω → X} (hind : iIndepFun Z μ)
    (hmeas : ∀ i, AEMeasurable (Z i) μ)
    (hmean : ∀ i, ∫ ω, Z i ω ∂μ = 0)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, Real.exp (t * ‖∑ i : Fin n, Z i ω‖) ∂μ ≤ Real.exp (s + 80 * t ^ 2 * n) := by
  have hprob : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hsum_meas : AEMeasurable (fun ω ↦ ∑ i : Fin n, Z i ω) μ :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ hmeas i
  have hexp_int := integrable_exp_mul_norm_sum_of_ae_bound hmeas hbound ht
  have hpot_int := integrable_smoothExpPot_of_ae_norm_le hsum_meas (ae_norm_sum_le_card hbound) s t
  exact (integral_mono_ae hexp_int hpot_int
      (Eventually.of_forall fun ω ↦ exp_mul_norm_le_smoothExpPot s ht _)).trans
    (hind.integral_smoothExpPot_sum_le hs hρ hmeas hmean hbound t)

end IndependentMGF

/-! ### 3. Naor's 2-smooth Banach space Chernoff tail and expectation inequalities -/

section NaorChernoff

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- **Naor's `2`-smooth Banach space Chernoff tail bound (non-strict threshold).**
If $X$ is a real separable Banach space with $\rho_X(\tau) \le s \tau^2$ for all $\tau > 0$ and
$Z_1, \ldots, Z_n$ ($n > 0$) are independent centered random vectors with $\|Z_i\| \le 1$ a.e.,
then for every $u \ge 0$,
$\mu\{\|\sum_{i=1}^n Z_i\| \ge u \sqrt{n}\} \le \exp(s + 2 - u^2 / 320)$. -/
theorem iIndepFun.measureReal_norm_sum_ge_le_of_modulusOfSmoothness_le_sq {n : ℕ} (hn : 0 < n)
    {s : ℝ} (hρ : ∀ τ > 0, NormedSpace.modulusOfSmoothness X τ ≤ s * τ ^ 2)
    {Z : Fin n → Ω → X} (hind : iIndepFun Z μ)
    (hmeas : ∀ i, AEMeasurable (Z i) μ)
    (hmean : ∀ i, ∫ ω, Z i ω ∂μ = 0)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1)
    {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | u * Real.sqrt n ≤ ‖∑ i : Fin n, Z i ω‖} ≤
      Real.exp (s + 2 - (1 / 320) * u ^ 2) := by
  have hprob : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hs0 : 0 ≤ s := zero_le_of_modulusOfSmoothness_le_sq hρ
  rcases subsingleton_or_nontrivial X with hsub | hnontriv
  · rcases eq_or_lt_of_le hu with rfl | hu_pos
    · exact measureReal_le_one.trans (Real.one_le_exp_iff.mpr (by linarith))
    · have hempty : {ω | u * Real.sqrt n ≤ ‖∑ i : Fin n, Z i ω‖} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        rw [Subsingleton.elim (∑ i : Fin n, Z i ω) 0, norm_zero]
        exact mul_pos hu_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
      rw [hempty, measureReal_empty]
      exact (Real.exp_pos _).le
  · have hs : 1 / 4 ≤ s := one_fourth_le_of_modulusOfSmoothness_le_sq hρ
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    set t := u / (160 * Real.sqrt n)
    have ht : 0 ≤ t := by positivity
    have hexp_int := integrable_exp_mul_norm_sum_of_ae_bound hmeas hbound ht
    have hsub : {ω | u * Real.sqrt n ≤ ‖∑ i : Fin n, Z i ω‖} ⊆
        {ω | Real.exp (t * (u * Real.sqrt n)) ≤ Real.exp (t * ‖∑ i : Fin n, Z i ω‖)} :=
      fun _ hω ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω ht)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω ↦ (Real.exp_pos (t * ‖∑ i : Fin n, Z i ω‖)).le)
      hexp_int (Real.exp (t * (u * Real.sqrt n)))
    have hmeas_le :
        Real.exp (t * (u * Real.sqrt n)) *
            μ.real {ω | u * Real.sqrt n ≤ ‖∑ i : Fin n, Z i ω‖} ≤
          Real.exp (s + 80 * t ^ 2 * n) :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
        (hmarkov.trans (hind.integral_exp_mul_norm_sum_le hs hρ hmeas hmean hbound ht))
    have hdiv :
        μ.real {ω | u * Real.sqrt n ≤ ‖∑ i : Fin n, Z i ω‖} ≤
          Real.exp (s + 80 * t ^ 2 * n - t * (u * Real.sqrt n)) := by
      have := mul_le_mul_of_nonneg_left hmeas_le
        (Real.exp_pos (-(t * (u * Real.sqrt n)))).le
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add]
        at this
      simpa only [sub_eq_add_neg, add_comm] using this
    refine hdiv.trans (Real.exp_le_exp.mpr ?_)
    have hcalc : s + 80 * t ^ 2 * n - t * (u * Real.sqrt n) = s - (1 / 320) * u ^ 2 := by
      dsimp [t]; field_simp [hsqn_pos.ne']; rw [Real.sq_sqrt hn_pos.le]; ring
    linarith

/-- **Naor's `2`-smooth Banach space Chernoff tail bound (strict threshold, all `n : ℕ`).**
For any real separable Banach space $X$ with $\rho_X(\tau) \le s \tau^2$ for all $\tau > 0$, any
$n \in \mathbb{N}$, independent centered unit-ball random vectors $Z_1, \ldots, Z_n$, and $u \ge 0$,
$\mu\{\|\sum_{i=1}^n Z_i\| > u \sqrt{n}\} \le \exp(s + 2 - u^2 / 320)$. -/
theorem iIndepFun.measureReal_norm_sum_gt_le_of_modulusOfSmoothness_le_sq {n : ℕ} {s : ℝ}
    (hρ : ∀ τ > 0, NormedSpace.modulusOfSmoothness X τ ≤ s * τ ^ 2)
    {Z : Fin n → Ω → X} (hind : iIndepFun Z μ)
    (hmeas : ∀ i, AEMeasurable (Z i) μ)
    (hmean : ∀ i, ∫ ω, Z i ω ∂μ = 0)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1)
    {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | u * Real.sqrt n < ‖∑ i : Fin n, Z i ω‖} ≤
      Real.exp (s + 2 - (1 / 320) * u ^ 2) := by
  have hprob : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : {ω | u * Real.sqrt (0 : ℕ) < ‖∑ i : Fin 0, Z i ω‖} = ∅ := by
      ext ω; simp
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  · refine (measureReal_mono (show {ω | u * Real.sqrt n < ‖∑ i : Fin n, Z i ω‖} ⊆
        {ω | u * Real.sqrt n ≤ ‖∑ i : Fin n, Z i ω‖} from fun ω hω ↦
          show u * Real.sqrt n ≤ ‖∑ i : Fin n, Z i ω‖ from le_of_lt hω)).trans ?_
    exact hind.measureReal_norm_sum_ge_le_of_modulusOfSmoothness_le_sq hn hρ hmeas hmean hbound hu

/-- Expectation bound for sums of independent centered unit-ball random vectors in a `2`-smooth
real separable Banach space:
$\int \|\sum_{i=1}^n Z_i\|\,d\mu \le 18 \sqrt{n s}$ for all $n \in \mathbb{N}$. -/
theorem iIndepFun.integral_norm_sum_le_of_modulusOfSmoothness_le_sq {n : ℕ} {s : ℝ}
    (hρ : ∀ τ > 0, NormedSpace.modulusOfSmoothness X τ ≤ s * τ ^ 2)
    {Z : Fin n → Ω → X} (hind : iIndepFun Z μ)
    (hmeas : ∀ i, AEMeasurable (Z i) μ)
    (hmean : ∀ i, ∫ ω, Z i ω ∂μ = 0)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ 1) :
    ∫ ω, ‖∑ i : Fin n, Z i ω‖ ∂μ ≤ 18 * Real.sqrt ((n : ℝ) * s) := by
  have hprob : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  rcases subsingleton_or_nontrivial X with hsub | hnontriv
  · have hzero : (fun ω ↦ ‖∑ i : Fin n, Z i ω‖) = fun _ ↦ 0 := by
      ext ω; rw [Subsingleton.elim (∑ i : Fin n, Z i ω) 0, norm_zero]
    rw [hzero, integral_zero]
    positivity
  · have hs : 1 / 4 ≤ s := one_fourth_le_of_modulusOfSmoothness_le_sq hρ
    have hsum_meas : AEMeasurable (fun ω ↦ ∑ i : Fin n, Z i ω) μ :=
      Finset.aemeasurable_fun_sum _ fun i _ ↦ hmeas i
    have hnorm_int : Integrable (fun ω ↦ ‖∑ i : Fin n, Z i ω‖) μ :=
      Integrable.of_bound hsum_meas.norm.aestronglyMeasurable n
        (by filter_upwards [ae_norm_sum_le_card hbound] with ω hω
            rwa [Real.norm_of_nonneg (norm_nonneg _)])
    have hlin : ∀ t > 0, t * ∫ ω, ‖∑ i : Fin n, Z i ω‖ ∂μ ≤ s + 80 * t ^ 2 * (n : ℝ) := by
      intro t ht
      have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (Eventually.of_forall fun _ ↦ mem_univ _) (hnorm_int.const_mul t)
        (integrable_exp_mul_norm_sum_of_ae_bound hmeas hbound ht.le)
      have hmgf := hind.integral_exp_mul_norm_sum_le hs hρ hmeas hmean hbound ht.le
      rw [integral_const_mul] at hjensen
      exact Real.exp_le_exp.mp (hjensen.trans hmgf)
    have hopt := linear_mgf_to_expectation_le (by linarith : 0 < s) (Nat.cast_nonneg n)
      (by norm_num : (0 : ℝ) < 80) hlin
    refine hopt.trans ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 80)]
    have h80 : Real.sqrt 80 ≤ 9 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    nlinarith [Real.sqrt_nonneg ((n : ℝ) * s)]

end NaorChernoff

/-! ### 4. Gaussian sum MGF and expectation bounds in 2-smooth normed spaces -/

section GaussianSums

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma integrable_exp_mul_abs_gaussianReal (c : ℝ) (v : ℝ≥0) :
    Integrable (fun g : ℝ ↦ Real.exp (c * |g|)) (gaussianReal 0 v) := by
  refine ((integrable_exp_mul_gaussianReal (μ := 0) (v := v) c).add
      (integrable_exp_mul_gaussianReal (μ := 0) (v := v) (-c))).mono'
    (by fun_prop) (Eventually.of_forall fun g ↦ ?_)
  simp only [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply]
  rcases le_or_gt 0 g with hg | hg
  · rw [abs_of_nonneg hg]; linarith [Real.exp_pos (-c * g)]
  · rw [abs_of_neg hg, show c * -g = -c * g by ring]; linarith [Real.exp_pos (c * g)]

private lemma integrable_smoothExpPot_add_gaussianReal (s t : ℝ) (v : ℝ≥0) (x y : X) :
    Integrable (fun g : ℝ ↦ smoothExpPot s t (x + g • y)) (gaussianReal 0 v) := by
  have hdom := (integrable_exp_mul_abs_gaussianReal (|t| * ‖y‖) v).const_mul
    (Real.exp (|s| + |t| * ‖x‖))
  refine hdom.mono' ((continuous_smoothExpPot s t).comp (by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_of_nonneg (smoothExpPot_nonneg _ _ _), smoothExpPot_def, ← Real.exp_add,
    Real.exp_le_exp]
  have hsqrt : Real.sqrt (s ^ 2 + t ^ 2 * ‖x + g • y‖ ^ 2) ≤ |s| + |t| * ‖x + g • y‖ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [show t ^ 2 * ‖x + g • y‖ ^ 2 = (|t| * ‖x + g • y‖) ^ 2 by rw [mul_pow, sq_abs], ← sq_abs s]
    nlinarith [mul_nonneg (abs_nonneg s) (mul_nonneg (abs_nonneg t) (norm_nonneg (x + g • y)))]
  have htri : ‖x + g • y‖ ≤ ‖x‖ + ‖y‖ * |g| :=
    (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs, mul_comm])
  linarith [mul_le_mul_of_nonneg_left htri (abs_nonneg t)]

private lemma integrable_exp_mul_sq_gaussianReal {a : ℝ} {v : ℝ≥0}
    (hav : 2 * a * (v : ℝ) < 1) :
    Integrable (fun g : ℝ ↦ Real.exp (a * g ^ 2)) (gaussianReal 0 v) := by
  by_cases hv : v = 0
  · subst hv; rw [gaussianReal_zero_var]; exact integrable_dirac (by simp)
  · have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    set b := (2 * (v : ℝ))⁻¹ - a
    have hb_pos : 0 < b := by
      have : (2 * (v : ℝ)) * b = 1 - 2 * a * (v : ℝ) := by dsimp [b]; field_simp [hv_pos.ne']
      nlinarith
    rw [gaussianReal_of_var_ne_zero 0 hv, integrable_withDensity_iff_integrable_smul₀'
      (measurable_gaussianPDF 0 v).aemeasurable
      (Eventually.of_forall fun _ ↦ by simp [gaussianPDF])]
    have hfun :
        (fun g : ℝ ↦ (gaussianPDF 0 v g).toReal • Real.exp (a * g ^ 2)) =
          fun g : ℝ ↦ (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-b * g ^ 2) := by
      ext g
      rw [smul_eq_mul, toReal_gaussianPDF, gaussianPDFReal, sub_zero, mul_assoc, ← Real.exp_add]
      congr 2; dsimp [b]; field_simp [hv_pos.ne']; ring
    rw [hfun]
    exact (integrable_exp_neg_mul_sq hb_pos).const_mul _

private lemma integral_exp_mul_sq_gaussianReal_le {a : ℝ} (ha : 0 ≤ a) {v : ℝ≥0}
    (hav : 4 * a * (v : ℝ) ≤ 1) :
    ∫ g : ℝ, Real.exp (a * g ^ 2) ∂gaussianReal 0 v ≤ Real.exp (2 * a * (v : ℝ)) := by
  by_cases hv : v = 0
  · subst hv; simp [gaussianReal_zero_var]
  · have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    set u := 2 * a * (v : ℝ)
    have hu0 : 0 ≤ u := by positivity
    have hu_half : u ≤ 1 / 2 := by dsimp [u]; linarith
    have h1mu : 0 < 1 - u := by linarith
    set b := (2 * (v : ℝ))⁻¹ - a
    have hb_eq : b = (1 - u) / (2 * (v : ℝ)) := by dsimp [b, u]; field_simp [hv_pos.ne']
    have hint : ∫ g : ℝ, Real.exp (a * g ^ 2) ∂gaussianReal 0 v = (Real.sqrt (1 - u))⁻¹ := by
      rw [integral_gaussianReal_eq_integral_smul hv]
      have hfun :
          (fun g : ℝ ↦ gaussianPDFReal 0 v g • Real.exp (a * g ^ 2)) =
            fun g : ℝ ↦ (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-b * g ^ 2) := by
        ext g
        rw [smul_eq_mul, gaussianPDFReal, sub_zero, mul_assoc, ← Real.exp_add]
        congr 2; dsimp [b]; field_simp [hv_pos.ne']; ring
      rw [hfun, integral_const_mul, integral_gaussian b, hb_eq]
      have hquot : Real.pi / ((1 - u) / (2 * (v : ℝ))) = (2 * Real.pi * (v : ℝ)) / (1 - u) := by
        field_simp [hv_pos.ne', h1mu.ne']
      rw [hquot, Real.sqrt_div (by positivity), div_eq_mul_inv, ← mul_assoc,
        inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]
    rw [hint]
    have hexp2 : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
    have hprod : 1 ≤ (1 - u) * Real.exp (2 * u) :=
      (by nlinarith : 1 ≤ (1 - u) * (1 + 2 * u)).trans (mul_le_mul_of_nonneg_left hexp2 h1mu.le)
    have hsq : 1 ≤ Real.sqrt (1 - u) * Real.exp u := by
      have hsq2 : (Real.sqrt (1 - u) * Real.exp u) ^ 2 = (1 - u) * Real.exp (2 * u) := by
        rw [mul_pow, Real.sq_sqrt h1mu.le, ← Real.exp_nat_mul]
        norm_cast
      have hnn : 0 ≤ Real.sqrt (1 - u) * Real.exp u := by positivity
      nlinarith
    exact (inv_le_iff_one_le_mul₀' (Real.sqrt_pos.mpr h1mu)).mpr hsq

private lemma integral_smoothExpPot_add_gaussianReal_le_of_small {s : ℝ} (hs : 1 / 4 ≤ s)
    (hρ : ∀ τ > 0, NormedSpace.modulusOfSmoothness X τ ≤ s * τ ^ 2)
    (t : ℝ) (v : ℝ≥0) (x y : X) (hsmall : 80 * t ^ 2 * (v : ℝ) * ‖y‖ ^ 2 ≤ 1) :
    ∫ g, smoothExpPot s t (x + g • y) ∂gaussianReal 0 v ≤
      smoothExpPot s t x * Real.exp (40 * t ^ 2 * (v : ℝ) * ‖y‖ ^ 2) := by
  have hint_pos := integrable_smoothExpPot_add_gaussianReal s t v x y
  have hint_neg : Integrable (fun g : ℝ ↦ smoothExpPot s t (x - g • y)) (gaussianReal 0 v) := by
    simpa [sub_eq_add_neg, smul_neg] using integrable_smoothExpPot_add_gaussianReal s t v x (-y)
  have hsymm :
      ∫ g, smoothExpPot s t (x - g • y) ∂gaussianReal 0 v =
        ∫ g, smoothExpPot s t (x + g • y) ∂gaussianReal 0 v := by
    have hmap : (gaussianReal 0 v).map (fun g : ℝ ↦ -g) = gaussianReal 0 v := by
      simpa using gaussianReal_map_neg (μ := 0) (v := v)
    have hcont : Continuous (fun g : ℝ ↦ smoothExpPot s t (x + g • y)) :=
      (continuous_smoothExpPot s t).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    calc ∫ g, smoothExpPot s t (x - g • y) ∂gaussianReal 0 v
        = ∫ g, smoothExpPot s t (x + (-g) • y) ∂gaussianReal 0 v := by
            congr 1; ext g; rw [neg_smul, sub_eq_add_neg]
      _ = ∫ g, smoothExpPot s t (x + g • y) ∂((gaussianReal 0 v).map (fun g : ℝ ↦ -g)) :=
            (integral_map measurable_neg.aemeasurable hcont.aestronglyMeasurable).symm
      _ = ∫ g, smoothExpPot s t (x + g • y) ∂gaussianReal 0 v := by rw [hmap]
  have havg_eq :
      ∫ g, smoothExpPot s t (x + g • y) ∂gaussianReal 0 v =
        ∫ g, (smoothExpPot s t (x + g • y) + smoothExpPot s t (x - g • y)) / 2
          ∂gaussianReal 0 v := by
    rw [integral_div, integral_add hint_pos hint_neg, hsymm]; ring
  set a := 20 * t ^ 2 * ‖y‖ ^ 2
  have ha0 : 0 ≤ a := by positivity
  have hav4 : 4 * a * (v : ℝ) ≤ 1 := by dsimp [a]; linarith
  have hexp_int := integrable_exp_mul_sq_gaussianReal
    (by linarith [mul_nonneg ha0 (NNReal.coe_nonneg v)] : 2 * a * (v : ℝ) < 1)
  rw [havg_eq]
  calc ∫ g, (smoothExpPot s t (x + g • y) + smoothExpPot s t (x - g • y)) / 2 ∂gaussianReal 0 v
      ≤ ∫ g, smoothExpPot s t x * Real.exp (a * g ^ 2) ∂gaussianReal 0 v := by
        refine integral_mono_ae ((hint_pos.add hint_neg).div_const 2) (hexp_int.const_mul _)
          (Eventually.of_forall fun g ↦ ?_)
        have hpt := smoothExpPot_avg_le hs hρ t x (g • y)
        rwa [show 20 * t ^ 2 * ‖g • y‖ ^ 2 = a * g ^ 2 by
          dsimp [a]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring] at hpt
    _ = smoothExpPot s t x * ∫ g, Real.exp (a * g ^ 2) ∂gaussianReal 0 v :=
        integral_const_mul _ _
    _ ≤ smoothExpPot s t x * Real.exp (2 * a * (v : ℝ)) :=
        mul_le_mul_of_nonneg_left (integral_exp_mul_sq_gaussianReal_le ha0 hav4)
          (smoothExpPot_nonneg _ _ _)
    _ = smoothExpPot s t x * Real.exp (40 * t ^ 2 * (v : ℝ) * ‖y‖ ^ 2) := by
        congr 2; dsimp [a]; ring

/-- Unrestricted single-coordinate Gaussian averaging bound for `smoothExpPot` in a `2`-smooth
real normed space: for all $t \in \mathbb{R}$, $v \in \mathbb{R}_{\ge 0}$, and $x, y \in X$,
$\int \Phi_{s, t}(x + g y)\,d\mathcal{N}(0, v)(g) \le
\Phi_{s, t}(x) \exp(40 t^2 v \|y\|^2)$. -/
theorem integral_smoothExpPot_add_gaussianReal_le {s : ℝ} (hs : 1 / 4 ≤ s)
    (hρ : ∀ τ > 0, NormedSpace.modulusOfSmoothness X τ ≤ s * τ ^ 2)
    (t : ℝ) (v : ℝ≥0) (x y : X) :
    ∫ g, smoothExpPot s t (x + g • y) ∂gaussianReal 0 v ≤
      smoothExpPot s t x * Real.exp (40 * t ^ 2 * (v : ℝ) * ‖y‖ ^ 2) := by
  set K : ℕ := Nat.ceil (80 * t ^ 2 * (v : ℝ) * ‖y‖ ^ 2) + 1
  have hK_pos : (0 : ℝ) < K := by positivity
  set w : ℝ≥0 := v / (K : ℝ≥0)
  have hw_small : 80 * t ^ 2 * (w : ℝ) * ‖y‖ ^ 2 ≤ 1 := by
    have hK_ge : 80 * t ^ 2 * (v : ℝ) * ‖y‖ ^ 2 ≤ K :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have hrew : 80 * t ^ 2 * (w : ℝ) * ‖y‖ ^ 2 = (80 * t ^ 2 * (v : ℝ) * ‖y‖ ^ 2) / (K : ℝ) := by
      simp [w]; ring
    rw [hrew, div_le_one hK_pos]
    exact hK_ge
  have hind : ∀ k : ℕ, ∀ z : X,
      ∫ g, smoothExpPot s t (z + g • y) ∂gaussianReal 0 (k * w) ≤
        smoothExpPot s t z * Real.exp (40 * t ^ 2 * ((k * w : ℝ≥0) : ℝ) * ‖y‖ ^ 2) := by
    intro k
    induction k with
    | zero => intro z; simp [gaussianReal_zero_var]
    | succ k ih =>
      intro z
      have hconv : gaussianReal 0 (((k + 1 : ℕ) : ℝ≥0) * w) =
          gaussianReal 0 ((k : ℝ≥0) * w) ∗ gaussianReal 0 w := by
        rw [gaussianReal_conv_gaussianReal, zero_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      have hint : Integrable (fun g : ℝ ↦ smoothExpPot s t (z + g • y))
          (gaussianReal 0 ((k : ℝ≥0) * w) ∗ gaussianReal 0 w) :=
        hconv ▸ integrable_smoothExpPot_add_gaussianReal s t _ z y
      have hprod_int :
          Integrable (fun p : ℝ × ℝ ↦ smoothExpPot s t (z + (p.1 + p.2) • y))
            ((gaussianReal 0 ((k : ℝ≥0) * w)).prod (gaussianReal 0 w)) :=
        (integrable_map_measure hint.1 (measurable_add.aemeasurable)).mp hint
      rw [hconv, integral_conv hint]
      have hinner : ∀ g₁ : ℝ,
          ∫ g₂, smoothExpPot s t (z + (g₁ + g₂) • y) ∂gaussianReal 0 w ≤
            smoothExpPot s t (z + g₁ • y) * Real.exp (40 * t ^ 2 * (w : ℝ) * ‖y‖ ^ 2) := fun g₁ ↦ by
        simpa only [add_smul, add_assoc] using
          integral_smoothExpPot_add_gaussianReal_le_of_small hs hρ t w (z + g₁ • y) y hw_small
      calc ∫ g₁, ∫ g₂, smoothExpPot s t (z + (g₁ + g₂) • y) ∂gaussianReal 0 w
              ∂gaussianReal 0 ((k : ℝ≥0) * w)
          ≤ ∫ g₁, smoothExpPot s t (z + g₁ • y) * Real.exp (40 * t ^ 2 * (w : ℝ) * ‖y‖ ^ 2)
              ∂gaussianReal 0 ((k : ℝ≥0) * w) :=
            integral_mono hprod_int.integral_prod_left
              ((integrable_smoothExpPot_add_gaussianReal s t _ z y).mul_const _) hinner
        _ = (∫ g₁, smoothExpPot s t (z + g₁ • y) ∂gaussianReal 0 ((k : ℝ≥0) * w)) *
              Real.exp (40 * t ^ 2 * (w : ℝ) * ‖y‖ ^ 2) :=
            integral_mul_const _ _
        _ ≤ (smoothExpPot s t z * Real.exp (40 * t ^ 2 * (((k : ℝ≥0) * w : ℝ≥0) : ℝ) * ‖y‖ ^ 2)) *
              Real.exp (40 * t ^ 2 * (w : ℝ) * ‖y‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (ih z) (Real.exp_pos _).le
        _ = smoothExpPot s t z *
              Real.exp (40 * t ^ 2 * ((((k + 1 : ℕ) : ℝ≥0) * w : ℝ≥0) : ℝ) * ‖y‖ ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  have hKw : (K : ℝ≥0) * w = v := mul_div_cancel₀ v (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  simpa only [hKw] using hind K x

private lemma integrable_prod_exp_mul_abs_pi {m : ℕ} (v : Fin m → ℝ≥0) (c : Fin m → ℝ) :
    Integrable (fun g : Fin m → ℝ ↦ ∏ i : Fin m, Real.exp (c i * |g i|))
      (Measure.pi fun i ↦ gaussianReal 0 (v i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmp := (measurePreserving_piFinSuccAbove
      (fun i : Fin (m + 1) ↦ gaussianReal 0 (v i)) 0).symm
    rw [← hmp.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurableEmbedding]
    simp_rw [Fin.succAbove_zero]
    have hfun :
        ((fun g : Fin (m + 1) → ℝ ↦ ∏ i : Fin (m + 1), Real.exp (c i * |g i|)) ∘
            (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm) =
          fun p : ℝ × (Fin m → ℝ) ↦
            Real.exp (c 0 * |p.1|) * ∏ i : Fin m, Real.exp (c i.succ * |p.2 i|) := by
      ext ⟨g0, g'⟩
      dsimp only [Function.comp_def]
      rw [Fin.prod_univ_succ]
      simp [MeasurableEquiv.piFinSuccAbove]
    rw [hfun]
    exact (integrable_exp_mul_abs_gaussianReal (c 0) (v 0)).mul_prod
      (ih (fun i ↦ v i.succ) (fun i ↦ c i.succ))

private lemma integrable_smoothExpPot_shift_gaussian_pi {m : ℕ} (s t : ℝ)
    (v : Fin m → ℝ≥0) (x₀ : X) (y : Fin m → X) :
    Integrable (fun g : Fin m → ℝ ↦ smoothExpPot s t (x₀ + ∑ i : Fin m, g i • y i))
      (Measure.pi fun i ↦ gaussianReal 0 (v i)) := by
  have hdom := (integrable_prod_exp_mul_abs_pi v (fun i ↦ |t| * ‖y i‖)).const_mul
    (Real.exp (|s| + |t| * ‖x₀‖))
  refine hdom.mono'
    ((continuous_smoothExpPot s t).comp
      (continuous_const.add (continuous_finsetSum _ fun i _ ↦
        (continuous_apply i).smul continuous_const))).aestronglyMeasurable
    (Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_of_nonneg (smoothExpPot_nonneg _ _ _), smoothExpPot_def, ← Real.exp_sum,
    ← Real.exp_add, Real.exp_le_exp]
  have hsqrt : Real.sqrt (s ^ 2 + t ^ 2 * ‖x₀ + ∑ i : Fin m, g i • y i‖ ^ 2) ≤
      |s| + |t| * ‖x₀ + ∑ i : Fin m, g i • y i‖ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [show t ^ 2 * ‖x₀ + ∑ i : Fin m, g i • y i‖ ^ 2 =
        (|t| * ‖x₀ + ∑ i : Fin m, g i • y i‖) ^ 2 by rw [mul_pow, sq_abs], ← sq_abs s]
    nlinarith [mul_nonneg (abs_nonneg s)
      (mul_nonneg (abs_nonneg t) (norm_nonneg (x₀ + ∑ i : Fin m, g i • y i)))]
  have htri : ‖x₀ + ∑ i : Fin m, g i • y i‖ ≤ ‖x₀‖ + ∑ i : Fin m, ‖y i‖ * |g i| := by
    calc ‖x₀ + ∑ i : Fin m, g i • y i‖
        ≤ ‖x₀‖ + ‖∑ i : Fin m, g i • y i‖ := norm_add_le _ _
      _ ≤ ‖x₀‖ + ∑ i : Fin m, ‖g i • y i‖ := by gcongr; exact norm_sum_le _ _
      _ = ‖x₀‖ + ∑ i : Fin m, ‖y i‖ * |g i| := by
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs, mul_comm]
  have hmul : |t| * ‖x₀ + ∑ i : Fin m, g i • y i‖ ≤
      |t| * ‖x₀‖ + ∑ i : Fin m, (|t| * ‖y i‖) * |g i| := by
    calc |t| * ‖x₀ + ∑ i : Fin m, g i • y i‖
        ≤ |t| * (‖x₀‖ + ∑ i : Fin m, ‖y i‖ * |g i|) :=
          mul_le_mul_of_nonneg_left htri (abs_nonneg t)
      _ = |t| * ‖x₀‖ + ∑ i : Fin m, (|t| * ‖y i‖) * |g i| := by
          rw [mul_add, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

private lemma integrable_smoothExpPot_gaussian_sum {ι : Type*} [Fintype ι] (s t : ℝ)
    (v : ι → ℝ≥0) (y : ι → X) :
    Integrable (fun g : ι → ℝ ↦ smoothExpPot s t (∑ j : ι, g j • y j))
      (Measure.pi fun j ↦ gaussianReal 0 (v j)) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmp := measurePreserving_piCongrLeft (fun j : ι ↦ gaussianReal 0 (v j)) e
  rw [← hmp.integrable_comp_emb (MeasurableEquiv.piCongrLeft _ e).measurableEmbedding]
  have hfun :
      ((fun g : ι → ℝ ↦ smoothExpPot s t (∑ j : ι, g j • y j)) ∘
          MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e) =
        fun g : Fin (Fintype.card ι) → ℝ ↦
          smoothExpPot s t (0 + ∑ i : Fin (Fintype.card ι), g i • y (e i)) := by
    ext g
    dsimp only [Function.comp_def]
    rw [zero_add, ← e.sum_comp (fun j ↦ MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e g j • y j)]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by simp [MeasurableEquiv.piCongrLeft]
  rw [hfun]
  exact integrable_smoothExpPot_shift_gaussian_pi s t (v ∘ e) 0 (y ∘ e)

private lemma integral_smoothExpPot_shift_gaussian_fin_le {m : ℕ} {s : ℝ} (hs : 1 / 4 ≤ s)
    (hρ : ∀ τ > 0, NormedSpace.modulusOfSmoothness X τ ≤ s * τ ^ 2)
    (t : ℝ) (v : Fin m → ℝ≥0) (x₀ : X) (y : Fin m → X) :
    ∫ g, smoothExpPot s t (x₀ + ∑ i : Fin m, g i • y i)
        ∂Measure.pi (fun i ↦ gaussianReal 0 (v i)) ≤
      smoothExpPot s t x₀ * Real.exp (40 * t ^ 2 * ∑ i : Fin m, (v i : ℝ) * ‖y i‖ ^ 2) := by
  induction m generalizing x₀ with
  | zero => simp
  | succ m ih =>
    have hmp := (measurePreserving_piFinSuccAbove
      (fun i : Fin (m + 1) ↦ gaussianReal 0 (v i)) 0).symm
    rw [← hmp.integral_comp']
    simp_rw [Fin.succAbove_zero]
    have hfun :
        (fun p : ℝ × (Fin m → ℝ) ↦
            smoothExpPot s t
              (x₀ + ∑ i : Fin (m + 1),
                (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm p i • y i)) =
          fun p : ℝ × (Fin m → ℝ) ↦
            smoothExpPot s t ((x₀ + p.1 • y 0) + ∑ i : Fin m, p.2 i • y i.succ) := by
      ext ⟨g0, g'⟩
      congr 1; rw [Fin.sum_univ_succ, ← add_assoc]; simp [MeasurableEquiv.piFinSuccAbove]
    have hint_prod :
        Integrable (fun p : ℝ × (Fin m → ℝ) ↦
            smoothExpPot s t ((x₀ + p.1 • y 0) + ∑ i : Fin m, p.2 i • y i.succ))
          ((gaussianReal 0 (v 0)).prod (Measure.pi fun i : Fin m ↦ gaussianReal 0 (v i.succ))) := by
      have hcomp := (hmp.integrable_comp_emb
        (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurableEmbedding).mpr
        (integrable_smoothExpPot_shift_gaussian_pi s t v x₀ y)
      simp_rw [Fin.succAbove_zero] at hcomp
      simpa only [Function.comp_def, hfun] using hcomp
    rw [hfun, integral_prod _ hint_prod]
    calc ∫ g0 : ℝ,
            ∫ g' : Fin m → ℝ,
              smoothExpPot s t ((x₀ + g0 • y 0) + ∑ i : Fin m, g' i • y i.succ)
              ∂Measure.pi (fun i : Fin m ↦ gaussianReal 0 (v i.succ))
            ∂gaussianReal 0 (v 0)
        ≤ ∫ g0 : ℝ,
            smoothExpPot s t (x₀ + g0 • y 0) *
              Real.exp (40 * t ^ 2 * ∑ i : Fin m, (v i.succ : ℝ) * ‖y i.succ‖ ^ 2)
            ∂gaussianReal 0 (v 0) :=
          integral_mono hint_prod.integral_prod_left
            ((integrable_smoothExpPot_add_gaussianReal s t (v 0) x₀ (y 0)).mul_const _)
            (fun g0 ↦ ih (fun i ↦ v i.succ) (x₀ + g0 • y 0) (fun i ↦ y i.succ))
      _ = (∫ g0 : ℝ, smoothExpPot s t (x₀ + g0 • y 0) ∂gaussianReal 0 (v 0)) *
            Real.exp (40 * t ^ 2 * ∑ i : Fin m, (v i.succ : ℝ) * ‖y i.succ‖ ^ 2) :=
          integral_mul_const _ _
      _ ≤ (smoothExpPot s t x₀ * Real.exp (40 * t ^ 2 * (v 0 : ℝ) * ‖y 0‖ ^ 2)) *
            Real.exp (40 * t ^ 2 * ∑ i : Fin m, (v i.succ : ℝ) * ‖y i.succ‖ ^ 2) :=
          mul_le_mul_of_nonneg_right
            (integral_smoothExpPot_add_gaussianReal_le hs hρ t (v 0) x₀ (y 0))
            (Real.exp_pos _).le
      _ = smoothExpPot s t x₀ *
            Real.exp (40 * t ^ 2 * ∑ i : Fin (m + 1), (v i : ℝ) * ‖y i‖ ^ 2) := by
          rw [mul_assoc, ← Real.exp_add, Fin.sum_univ_succ]; congr 2; ring

/-- Gaussian MGF bound for `smoothExpPot` on any finite sum of independent centered real Gaussians
in a `2`-smooth real normed space:
$\int \Phi_{s, t}(\sum_j g_j y_j)\,d\gamma \le \exp(s + 40 t^2 \sum_j v_j \|y_j\|^2)$. -/
theorem integral_smoothExpPot_gaussian_sum_le {ι : Type*} [Fintype ι] {s : ℝ} (hs : 1 / 4 ≤ s)
    (hρ : ∀ τ > 0, NormedSpace.modulusOfSmoothness X τ ≤ s * τ ^ 2)
    (t : ℝ) (v : ι → ℝ≥0) (y : ι → X) :
    ∫ g, smoothExpPot s t (∑ j : ι, g j • y j) ∂Measure.pi (fun j ↦ gaussianReal 0 (v j)) ≤
      Real.exp (s + 40 * t ^ 2 * ∑ j : ι, (v j : ℝ) * ‖y j‖ ^ 2) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmp := measurePreserving_piCongrLeft (fun j : ι ↦ gaussianReal 0 (v j)) e
  rw [← hmp.integral_comp']
  have hfun :
      (fun g : Fin (Fintype.card ι) → ℝ ↦
          smoothExpPot s t (∑ j : ι, MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e g j • y j)) =
        fun g : Fin (Fintype.card ι) → ℝ ↦
          smoothExpPot s t (0 + ∑ i : Fin (Fintype.card ι), g i • y (e i)) := by
    ext g
    rw [zero_add, ← e.sum_comp (fun j ↦ MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e g j • y j)]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by simp [MeasurableEquiv.piCongrLeft]
  rw [hfun]
  have hfin := integral_smoothExpPot_shift_gaussian_fin_le hs hρ t (v ∘ e) 0 (y ∘ e)
  simp only [smoothExpPot_zero (by linarith : 0 ≤ s), Function.comp_apply, ← Real.exp_add] at hfin
  simpa only [e.sum_comp (fun j ↦ (v j : ℝ) * ‖y j‖ ^ 2)] using hfin

private lemma integrable_norm_gaussian_sum {ι : Type*} [Fintype ι] (v : ι → ℝ≥0) (y : ι → X) :
    Integrable (fun g : ι → ℝ ↦ ‖∑ j : ι, g j • y j‖)
      (Measure.pi fun j ↦ gaussianReal 0 (v j)) := by
  have hsum : Integrable (fun g : ι → ℝ ↦ ∑ j : ι, ‖y j‖ * |g j|)
      (Measure.pi fun j ↦ gaussianReal 0 (v j)) :=
    integrable_finsetSum _ fun j _ ↦
      ((measurePreserving_eval (fun i ↦ gaussianReal 0 (v i)) j).integrable_comp_of_integrable
        (TauCeti.Probability.integrable_abs_gaussianReal 0 (v j))).const_mul ‖y j‖
  refine hsum.mono'
    ((continuous_norm.comp (continuous_finsetSum _ fun j _ ↦
      (continuous_apply j).smul continuous_const))).aestronglyMeasurable
    (Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  calc ‖∑ j : ι, g j • y j‖ ≤ ∑ j : ι, ‖g j • y j‖ := norm_sum_le _ _
    _ = ∑ j : ι, ‖y j‖ * |g j| :=
        Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs, mul_comm]

private lemma integrable_exp_mul_norm_gaussian_sum {ι : Type*} [Fintype ι]
    (v : ι → ℝ≥0) (y : ι → X) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun g : ι → ℝ ↦ Real.exp (t * ‖∑ j : ι, g j • y j‖))
      (Measure.pi fun j ↦ gaussianReal 0 (v j)) := by
  refine (integrable_smoothExpPot_gaussian_sum 1 t v y).mono'
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_norm.comp
      (continuous_finsetSum _ fun j _ ↦
        (continuous_apply j).smul continuous_const))))).aestronglyMeasurable
    (Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_mul_norm_le_smoothExpPot 1 ht _

/-- General expectation bound for finite Gaussian sums in a `2`-smooth real normed space:
$\int \|\sum_j g_j y_j\|\,d\gamma \le 13 \sqrt{(\sum_j v_j \|y_j\|^2) \cdot s}$. -/
theorem integral_norm_gaussian_sum_le {ι : Type*} [Fintype ι] {s : ℝ}
    (hρ : ∀ τ > 0, NormedSpace.modulusOfSmoothness X τ ≤ s * τ ^ 2)
    (v : ι → ℝ≥0) (y : ι → X) :
    ∫ g, ‖∑ j : ι, g j • y j‖ ∂Measure.pi (fun j ↦ gaussianReal 0 (v j)) ≤
      13 * Real.sqrt ((∑ j : ι, (v j : ℝ) * ‖y j‖ ^ 2) * s) := by
  set γ := Measure.pi (fun j : ι ↦ gaussianReal 0 (v j))
  rcases subsingleton_or_nontrivial X with hsub | hnontriv
  · have hzero : (fun g : ι → ℝ ↦ ‖∑ j : ι, g j • y j‖) = fun _ ↦ 0 := by
      ext g; rw [Subsingleton.elim (∑ j : ι, g j • y j) 0, norm_zero]
    rw [hzero, integral_zero]
    positivity
  · have hs : 1 / 4 ≤ s := one_fourth_le_of_modulusOfSmoothness_le_sq hρ
    set V2 := ∑ j : ι, (v j : ℝ) * ‖y j‖ ^ 2
    have hV2_nn : 0 ≤ V2 := Finset.sum_nonneg fun j _ ↦ by positivity
    have hlin : ∀ t > 0, t * ∫ g, ‖∑ j : ι, g j • y j‖ ∂γ ≤ s + 40 * t ^ 2 * V2 := by
      intro t ht
      have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (Eventually.of_forall fun _ ↦ mem_univ _) ((integrable_norm_gaussian_sum v y).const_mul t)
        (integrable_exp_mul_norm_gaussian_sum v y ht.le)
      have hmgf : ∫ g, Real.exp (t * ‖∑ j : ι, g j • y j‖) ∂γ ≤ Real.exp (s + 40 * t ^ 2 * V2) :=
        (integral_mono (integrable_exp_mul_norm_gaussian_sum v y ht.le)
          (integrable_smoothExpPot_gaussian_sum s t v y)
          fun g ↦ exp_mul_norm_le_smoothExpPot s ht.le _).trans
          (integral_smoothExpPot_gaussian_sum_le hs hρ t v y)
      rw [integral_const_mul] at hjensen
      exact Real.exp_le_exp.mp (hjensen.trans hmgf)
    have hopt := linear_mgf_to_expectation_le (by linarith : 0 < s) hV2_nn
      (by norm_num : (0 : ℝ) < 40) hlin
    refine hopt.trans ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 40)]
    have h40 : Real.sqrt 40 ≤ 13 / 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    nlinarith [Real.sqrt_nonneg (V2 * s)]

/-- Weighted Gaussian sum expectation bound in a `2`-smooth real normed space: for a finite state
space `V`, probability weights `w : V → ℝ`, and `f : Fin n → V → X` with `‖f i v‖ ≤ 1`,
$\mathbb{E}[\|\sum_{i=1}^n \sum_{v \in V} g_{i, v} f_i(v)\|] \le 13 \sqrt{n s}$
where $g_{i, v} \sim \mathcal{N}(0, w_v)$ are independent. -/
theorem integral_norm_gaussian_weighted_sum_le {V : Type*} [Fintype V] {n : ℕ} {s : ℝ}
    (hρ : ∀ τ > 0, NormedSpace.modulusOfSmoothness X τ ≤ s * τ ^ 2)
    {w : V → ℝ} (hw_nonneg : ∀ v, 0 ≤ w v) (hw_sum : ∑ v : V, w v = 1)
    {f : Fin n → V → X} (hf : ∀ i v, ‖f i v‖ ≤ 1) :
    ∫ g, ‖∑ i : Fin n, ∑ v : V, g (i, v) • f i v‖
        ∂Measure.pi (fun p : Fin n × V ↦ gaussianReal 0 (Real.toNNReal (w p.2))) ≤
      13 * Real.sqrt ((n : ℝ) * s) := by
  have hsum_eq :
      (fun g : Fin n × V → ℝ ↦ ‖∑ i : Fin n, ∑ v : V, g (i, v) • f i v‖) =
        fun g : Fin n × V → ℝ ↦ ‖∑ p : Fin n × V, g p • f p.1 p.2‖ := by
    ext g; rw [Fintype.sum_prod_type]
  rw [hsum_eq]
  refine (integral_norm_gaussian_sum_le hρ
    (fun p : Fin n × V ↦ Real.toNNReal (w p.2)) (fun p : Fin n × V ↦ f p.1 p.2)).trans ?_
  have hs0 : 0 ≤ s := zero_le_of_modulusOfSmoothness_le_sq hρ
  have hV2 : ∑ p : Fin n × V, ((Real.toNNReal (w p.2) : ℝ≥0) : ℝ) * ‖f p.1 p.2‖ ^ 2 ≤ n := by
    rw [Fintype.sum_prod_type]
    calc ∑ i : Fin n, ∑ v : V, ((Real.toNNReal (w v) : ℝ≥0) : ℝ) * ‖f i v‖ ^ 2
        ≤ ∑ _i : Fin n, ∑ v : V, w v := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
          rw [Real.coe_toNNReal (w v) (hw_nonneg v)]
          have hf2 : ‖f i v‖ ^ 2 ≤ 1 := by nlinarith [hf i v, norm_nonneg (f i v)]
          nlinarith [hw_nonneg v]
      _ = n := by simp [hw_sum]
  gcongr

end GaussianSums

/-! ### 5. Sharpness on `ℝ` and counterexample to the unscaled Gaussian sum bound -/

section SharpnessAndCounterexample

/-- On the real line $\mathbb{R}$, the modulus of smoothness satisfies
$\rho_{\mathbb{R}}(\tau) \le \tau^2 / 4$ for every $\tau \in \mathbb{R}$, attaining the universal
lower bound $s = 1 / 4$ of `one_fourth_le_of_modulusOfSmoothness_le_sq`. -/
theorem modulusOfSmoothness_real_le_quarter_sq (τ : ℝ) :
    NormedSpace.modulusOfSmoothness ℝ τ ≤ (1 / 4) * τ ^ 2 := by
  rw [NormedSpace.modulusOfSmoothness_le_iff]
  refine ⟨by positivity, fun x y hx hy ↦ ?_⟩
  simp only [smul_eq_mul, Real.norm_eq_abs] at hx hy ⊢
  have h1 : |x + τ * y| + |x - τ * y| ≤ 2 * max 1 |τ| := by
    have hxy : |τ * y| ≤ |τ| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg τ) hy
    rcases le_or_gt 0 (x + τ * y) with hpos | hneg <;>
      rcases le_or_gt 0 (x - τ * y) with hpos' | hneg'
    · rw [abs_of_nonneg hpos, abs_of_nonneg hpos']
      linarith [(le_abs_self x).trans hx, le_max_left 1 |τ|]
    · rw [abs_of_nonneg hpos, abs_of_neg hneg']
      linarith [(le_abs_self (τ * y)).trans hxy, le_max_right 1 |τ|]
    · rw [abs_of_neg hneg, abs_of_nonneg hpos']
      linarith [(neg_le_abs (τ * y)).trans hxy, le_max_right 1 |τ|]
    · rw [abs_of_neg hneg, abs_of_neg hneg']
      linarith [(neg_le_abs x).trans hx, le_max_left 1 |τ|]
  have hmax : max 1 |τ| - 1 ≤ (1 / 4) * τ ^ 2 := by
    rw [sub_le_iff_le_add, max_le_iff]
    exact ⟨by nlinarith [sq_nonneg τ], by nlinarith [sq_abs τ, sq_nonneg (|τ| - 2)]⟩
  linarith

/-- Compiling counterexample to the unscaled Gaussian sum expectation inequality
$\mathbb{E}[\|\sum_{i, v} g_{i, v} f_i(v)\|] \le \sqrt{n s}$ without a universal multiplicative
constant: for $X = \mathbb{R}$, $s = 1 / 4$, $n = 1$, $V = \mathrm{Fin}\,1$, $w \equiv 1$, and
$f \equiv 1$, the Gaussian expectation equals $\sqrt{2 / \pi} > 1 / 2 = \sqrt{1 \cdot (1 / 4)}$. -/
theorem sqrt_quarter_lt_integral_norm_gaussian_sum_real :
    Real.sqrt ((1 : ℝ) * (1 / 4)) <
      ∫ g : Fin 1 × Fin 1 → ℝ, ‖∑ i : Fin 1, ∑ v : Fin 1, g (i, v) • (1 : ℝ)‖
        ∂Measure.pi (fun _ : Fin 1 × Fin 1 ↦ gaussianReal 0 (Real.toNNReal 1)) := by
  have heval :
      ∫ g : Fin 1 × Fin 1 → ℝ, ‖∑ i : Fin 1, ∑ v : Fin 1, g (i, v) • (1 : ℝ)‖
          ∂Measure.pi (fun _ : Fin 1 × Fin 1 ↦ gaussianReal 0 (Real.toNNReal 1)) =
        ∫ x : ℝ, |x| ∂gaussianReal 0 1 := by
    have hfun :
        (fun g : Fin 1 × Fin 1 → ℝ ↦ ‖∑ i : Fin 1, ∑ v : Fin 1, g (i, v) • (1 : ℝ)‖) =
          fun g : Fin 1 × Fin 1 → ℝ ↦ |g (0, 0)| := by
      ext g; simp [Real.norm_eq_abs]
    rw [hfun]
    have hmp := measurePreserving_eval
      (fun _ : Fin 1 × Fin 1 ↦ gaussianReal 0 (Real.toNNReal 1)) (0, 0)
    have h1 := integral_map (measurable_pi_apply (0, 0)).aemeasurable
      continuous_abs.aestronglyMeasurable (μ := Measure.pi (fun _ : Fin 1 × Fin 1 ↦
        gaussianReal 0 (Real.toNNReal 1)))
    rw [hmp.map_eq] at h1
    simpa using h1.symm
  rw [heval, TauCeti.Probability.integral_abs_gaussianReal 1]
  simp only [NNReal.coe_one, mul_one, one_mul]
  refine Real.sqrt_lt_sqrt (by norm_num) ?_
  rw [lt_div_iff₀ Real.pi_pos]
  linarith [Real.pi_lt_four]

end SharpnessAndCounterexample

end ProbabilityTheory
