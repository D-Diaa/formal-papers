module

public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
public import PaperLib.Analysis.SpecialFunctions.HankelLargeArg

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Liouville–Watson–Nicholson Envelope Bounds and Reduced Bessel Series Estimates

Liouville normal-form energy monotonicity, Watson–Nicholson uniform envelope bounds, Liouville
oscillation identity, and alternating series remainder brackets for reduced Bessel functions:

1. **Liouville amplitude and Watson–Nicholson energy**:
   `Real.liouvilleAmp ν x = √x * besselJ ν x`,
   `Real.liouvilleAmpDeriv ν x = 1 / (2 * √x) * besselJ ν x + √x * deriv (besselJ ν) x`,
   and `Real.liouvilleEnergy ν x = (1 - (4 * ν ^ 2 - 1) / (4 * x ^ 2)) * (liouvilleAmp ν x) ^ 2 +
   (liouvilleAmpDeriv ν x) ^ 2`.
   We prove the derivative formula `E_ν'(x) = (4 ν ^ 2 - 1) / (2 x ^ 3) * u_ν(x) ^ 2`, monotonicity
   on `(0, ∞)` for `1 / 2 ≤ |ν|` (and antitonicity for `|ν| ≤ 1 / 2`), and the unconditional Hankel
   limit `lim_{x → ∞} E_ν(x) = 2 / π` for every real order `ν`.
2. **Watson–Nicholson envelope theorem and oscillation identity**:
   For `1 / 2 ≤ |ν|` and `0 < x`, `E_ν(x) ≤ 2 / π`, yielding sharp pointwise envelopes on
   `besselJ ν x`, `liouvilleAmpDeriv ν x`, and `liouvilleAmp ν x * liouvilleAmpDeriv ν x` in the
   oscillatory regime `√(4 * ν ^ 2 - 1) / 2 < x`, together with the half-integer equality witnesses
   at `ν = ±1 / 2`, strict inequalities for `|ν| ≠ 1 / 2` (including `2 / π < E_0(x)` at `ν = 0`),
   and the Liouville oscillation identity for `2 * (liouvilleAmp ν x) ^ 2`.
3. **Alternating series remainder bounds and order-`1` monotonicity for `Real.besselJReduced`**:
   For `0 ≤ w` and `w / 4 ≤ (N + 1) * (N + n + 1)`, the partial sums
   `Real.besselJReducedPartialSum n N w` bracket `Real.besselJReduced n w` with error at most
   `(w / 4) ^ N / (N ! * (N + n)!)`. We also prove the derivative formulas for
   `x ↦ besselJReduced n (x ^ 2)` (specializing to `n = 1`) and strict antitonicity of
   `x ↦ besselJReduced n (x ^ 2)` on `[0, j_{n, 1}]`.

## Main declarations

* `Real.liouvilleAmp`, `Real.liouvilleAmpDeriv`, `Real.liouvilleEnergy`,
  `Real.hasDerivAt_liouvilleAmp`, `Real.hasDerivAt_liouvilleAmpDeriv`,
  `Real.hasDerivAt_liouvilleEnergy`, `Real.monotoneOn_liouvilleEnergy`,
  `Real.antitoneOn_liouvilleEnergy`, `Real.tendsto_liouvilleAmp_sub_hankel_atTop`,
  `Real.tendsto_liouvilleAmpDeriv_add_hankel_atTop`, `Real.tendsto_liouvilleEnergy_atTop`.
* `Real.liouvilleEnergy_le_two_div_pi`, `Real.liouvilleEnergy_lt_two_div_pi`,
  `Real.two_div_pi_le_liouvilleEnergy`, `Real.two_div_pi_lt_liouvilleEnergy`,
  `Real.two_div_pi_lt_liouvilleEnergy_zero`, `Real.liouvilleEnergy_one_half`,
  `Real.liouvilleEnergy_neg_one_half`, `Real.one_sub_sq_div_mul_liouvilleAmp_sq_le`,
  `Real.one_sub_sq_div_mul_x_mul_besselJ_sq_le`, `Real.besselJ_sq_le_two_div_pi_mul`,
  `Real.abs_besselJ_le_watson_envelope`, `Real.abs_liouvilleAmpDeriv_le`,
  `Real.abs_liouvilleAmp_mul_deriv_le_div_sqrt`, `Real.abs_liouvilleAmp_mul_deriv_le`.
* `Real.hasDerivAt_liouvilleAmp_mul_deriv`, `Real.liouville_oscillation_identity`.
* `Real.besselJReducedPartialSum`, `Real.hasSum_besselJReduced`, `Real.besselJReduced_eq_tsum`,
  `Real.besselJReducedPartialSum_le_besselJReduced_of_even`,
  `Real.besselJReduced_le_besselJReducedPartialSum_succ_of_even`,
  `Real.besselJReducedPartialSum_succ_le_besselJReduced_of_odd`,
  `Real.besselJReduced_le_besselJReducedPartialSum_of_odd`,
  `Real.abs_besselJReduced_sub_partialSum_le`.
* `Real.hasDerivAt_besselJReduced`, `Real.hasDerivAt_besselJReduced_sq`,
  `Real.besselJReduced_one_sq`, `Real.hasDerivAt_besselJReduced_one`,
  `Real.hasDerivAt_besselJReduced_one_zero`, `Real.strictAntiOn_besselJReduced_sq`,
  `Real.strictAntiOn_besselJReduced_one`.
-/

public section

noncomputable section

open Filter Set
open scoped Nat Topology Real

namespace Real

/-! ### Liouville amplitude and Watson–Nicholson energy functional -/

/-- Liouville normal-form amplitude `u_ν(x) = √x * J_ν(x)`. -/
def liouvilleAmp (ν x : ℝ) : ℝ := √x * besselJ ν x

/-- Unfolding formula for `Real.liouvilleAmp`. -/
theorem liouvilleAmp_def (ν x : ℝ) : liouvilleAmp ν x = √x * besselJ ν x := by rfl

/-- Evaluation of `Real.liouvilleAmp` at `0`. -/
@[simp, grind =]
theorem liouvilleAmp_zero (ν : ℝ) : liouvilleAmp ν 0 = 0 := by
  simp [liouvilleAmp_def]

/-- Squared identity `(liouvilleAmp ν x) ^ 2 = x * (besselJ ν x) ^ 2` for `0 ≤ x`. -/
theorem liouvilleAmp_sq_of_nonneg (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (liouvilleAmp ν x) ^ 2 = x * besselJ ν x ^ 2 := by
  rw [liouvilleAmp_def, mul_pow, sq_sqrt hx]

/-- Derivative expression `u_ν'(x) = (2 √x)⁻¹ J_ν(x) + √x J_ν'(x)` of `Real.liouvilleAmp`. -/
def liouvilleAmpDeriv (ν x : ℝ) : ℝ :=
  1 / (2 * √x) * besselJ ν x + √x * deriv (besselJ ν) x

/-- Unfolding formula for `Real.liouvilleAmpDeriv`. -/
theorem liouvilleAmpDeriv_def (ν x : ℝ) :
    liouvilleAmpDeriv ν x = 1 / (2 * √x) * besselJ ν x + √x * deriv (besselJ ν) x := by rfl

/-- Liouville / Watson–Nicholson energy functional
`E_ν(x) = (1 - (4 ν^2 - 1) / (4 x^2)) * u_ν(x)^2 + (u_ν'(x))^2`. -/
def liouvilleEnergy (ν x : ℝ) : ℝ :=
  (1 - (4 * ν ^ 2 - 1) / (4 * x ^ 2)) * (liouvilleAmp ν x) ^ 2 + (liouvilleAmpDeriv ν x) ^ 2

/-- Unfolding formula for `Real.liouvilleEnergy`. -/
theorem liouvilleEnergy_def (ν x : ℝ) :
    liouvilleEnergy ν x =
      (1 - (4 * ν ^ 2 - 1) / (4 * x ^ 2)) * (liouvilleAmp ν x) ^ 2 +
        (liouvilleAmpDeriv ν x) ^ 2 := by rfl

private lemma hasDerivAt_deriv_besselJ_of_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (besselJ ν)) (deriv (deriv (besselJ ν)) x) x := by
  have hev : deriv (besselJ ν) =ᶠ[𝓝 x] fun y ↦ (besselJ (ν - 1) y - besselJ (ν + 1) y) / 2 := by
    filter_upwards [eventually_gt_nhds hx] with y hy using deriv_besselJ_eq_sub_div ν hy
  have hd : HasDerivAt (fun y ↦ (besselJ (ν - 1) y - besselJ (ν + 1) y) / 2)
      (((besselJ ((ν - 1) - 1) x - besselJ ((ν - 1) + 1) x) / 2 -
        (besselJ ((ν + 1) - 1) x - besselJ ((ν + 1) + 1) x) / 2) / 2) x :=
    ((hasDerivAt_besselJ_div (ν - 1) hx).sub (hasDerivAt_besselJ_div (ν + 1) hx)).div_const 2
  exact (hd.congr_of_eventuallyEq hev).differentiableAt.hasDerivAt

/-- Derivative of `Real.liouvilleAmp ν` on `(0, ∞)`:
`HasDerivAt` to `Real.liouvilleAmpDeriv ν x`. -/
theorem hasDerivAt_liouvilleAmp (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (liouvilleAmp ν) (liouvilleAmpDeriv ν x) x := by
  refine ((hasDerivAt_sqrt hx.ne').mul
    (hasDerivAt_besselJ ν hx).differentiableAt.hasDerivAt).congr_deriv ?_
  rw [liouvilleAmpDeriv_def, one_div]

/-- Value of `deriv (Real.liouvilleAmp ν) x` for `0 < x`. -/
theorem deriv_liouvilleAmp (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (liouvilleAmp ν) x = liouvilleAmpDeriv ν x :=
  (hasDerivAt_liouvilleAmp ν hx).deriv

/-- Second-order Liouville ODE in `HasDerivAt` form for `Real.liouvilleAmpDeriv ν` on `(0, ∞)`. -/
theorem hasDerivAt_liouvilleAmpDeriv (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (liouvilleAmpDeriv ν)
      (-(1 - (4 * ν ^ 2 - 1) / (4 * x ^ 2)) * liouvilleAmp ν x) x := by
  have hs : √x ≠ 0 := (sqrt_pos.mpr hx).ne'
  have hd_inv : HasDerivAt (fun y : ℝ ↦ 1 / (2 * √y)) (-(1 / (4 * x * √x))) x := by
    refine ((((hasDerivAt_sqrt hx.ne').const_mul 2).inv (mul_ne_zero two_ne_zero hs)
      ).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ one_div (2 * √y))).congr_deriv ?_
    field_simp [hx.ne', hs]; rw [sq_sqrt hx.le]; ring
  refine ((hd_inv.mul (hasDerivAt_besselJ ν hx).differentiableAt.hasDerivAt).add
    ((hasDerivAt_sqrt hx.ne').mul (hasDerivAt_deriv_besselJ_of_pos ν hx))).congr_deriv ?_
  have ho := sq_mul_deriv_deriv_besselJ_add ν hx
  rw [liouvilleAmp_def]
  field_simp [hx.ne', hs]; rw [sq_sqrt hx.le]; linear_combination 8 * x * ho

/-- Continuity of `Real.liouvilleAmp ν` on `(0, ∞)`. -/
theorem continuousOn_liouvilleAmp (ν : ℝ) : ContinuousOn (liouvilleAmp ν) (Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_liouvilleAmp ν hx).continuousAt.continuousWithinAt

/-- Continuity of `Real.liouvilleAmpDeriv ν` on `(0, ∞)`. -/
theorem continuousOn_liouvilleAmpDeriv (ν : ℝ) : ContinuousOn (liouvilleAmpDeriv ν) (Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_liouvilleAmpDeriv ν hx).continuousAt.continuousWithinAt

/-- Derivative of the Liouville / Watson–Nicholson energy functional on `(0, ∞)`. -/
theorem hasDerivAt_liouvilleEnergy (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (liouvilleEnergy ν)
      ((4 * ν ^ 2 - 1) / (2 * x ^ 3) * (liouvilleAmp ν x) ^ 2) x := by
  have hq : HasDerivAt (fun y : ℝ ↦ 1 - (4 * ν ^ 2 - 1) / (4 * y ^ 2))
      ((4 * ν ^ 2 - 1) / (2 * x ^ 3)) x := by
    have hp : HasDerivAt (fun y : ℝ ↦ 4 * y ^ 2) (4 * ((2 : ℕ) * x ^ (2 - 1))) x :=
      (hasDerivAt_pow 2 x).const_mul 4
    have hdiv := (hasDerivAt_const x (4 * ν ^ 2 - 1)).div hp (by positivity)
    refine (hdiv.const_sub 1).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_mul]
    field_simp [hx.ne']; ring
  have hu2 : HasDerivAt (fun y : ℝ ↦ (liouvilleAmp ν y) ^ 2)
      (2 * liouvilleAmp ν x * liouvilleAmpDeriv ν x) x :=
    ((hasDerivAt_liouvilleAmp ν hx).pow 2).congr_deriv (by ring)
  have hv2 : HasDerivAt (fun y : ℝ ↦ (liouvilleAmpDeriv ν y) ^ 2)
      (2 * liouvilleAmpDeriv ν x * (-(1 - (4 * ν ^ 2 - 1) / (4 * x ^ 2)) * liouvilleAmp ν x))
      x :=
    ((hasDerivAt_liouvilleAmpDeriv ν hx).pow 2).congr_deriv (by ring)
  exact ((hq.mul hu2).add hv2).congr_deriv (by ring)

/-- Continuity of `Real.liouvilleEnergy ν` on `(0, ∞)`. -/
theorem continuousOn_liouvilleEnergy (ν : ℝ) : ContinuousOn (liouvilleEnergy ν) (Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_liouvilleEnergy ν hx).continuousAt.continuousWithinAt

/-- Monotonicity of `Real.liouvilleEnergy ν` on `(0, ∞)` when `1 / 2 ≤ |ν|`. -/
theorem monotoneOn_liouvilleEnergy {ν : ℝ} (hν : 1 / 2 ≤ |ν|) :
    MonotoneOn (liouvilleEnergy ν) (Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) (continuousOn_liouvilleEnergy ν)
    (fun _ hx ↦ (hasDerivAt_liouvilleEnergy ν (interior_subset hx)).differentiableAt
      |>.differentiableWithinAt) fun x hx ↦ ?_
  have hx0 : 0 < x := interior_subset hx
  rw [(hasDerivAt_liouvilleEnergy ν hx0).deriv]
  have hsq : (1 / 2 : ℝ) ^ 2 ≤ ν ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (by positivity) hν 2
  have hcoef : 0 ≤ 4 * ν ^ 2 - 1 := by linarith
  positivity

/-- Antitonicity of `Real.liouvilleEnergy ν` on `(0, ∞)` when `|ν| ≤ 1 / 2`. -/
theorem antitoneOn_liouvilleEnergy {ν : ℝ} (hν : |ν| ≤ 1 / 2) :
    AntitoneOn (liouvilleEnergy ν) (Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) (continuousOn_liouvilleEnergy ν)
    (fun _ hx ↦ (hasDerivAt_liouvilleEnergy ν (interior_subset hx)).differentiableAt
      |>.differentiableWithinAt) fun x hx ↦ ?_
  have hx0 : 0 < x := interior_subset hx
  rw [(hasDerivAt_liouvilleEnergy ν hx0).deriv]
  have hsq : ν ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg ν) hν 2
  have hcoef : 4 * ν ^ 2 - 1 ≤ 0 := by linarith
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hcoef (by positivity))
    (sq_nonneg _)

/-! ### Large-argument Hankel asymptotic limits for Liouville amplitude and energy -/

private lemma tendsto_liouvilleAmp_sub_hankel_of_neg_half_lt {ν : ℝ} (hν : -1 / 2 < ν) :
    Tendsto (fun x : ℝ ↦ liouvilleAmp ν x - √(2 / π) * cos (hankelPhase ν x)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_besselJ_sub_hankelCosApprox_le hν 1
  set M : ℝ := C + √(2 / π) * |hankelCoeff ν 1|
  refine squeeze_zero_norm' (a := fun x : ℝ ↦ M * x⁻¹) ?_
    (by simpa using tendsto_inv_atTop_zero.const_mul M)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x (hx1 : 1 ≤ x)
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hsqrt : √x * √(2 / (π * x)) = √(2 / π) := by
    rw [← sqrt_mul hx0.le]; congr 1; field_simp [hx0.ne']
  have hP : hankelEvenPoly ν 1 x = 1 := by simp [hankelEvenPoly_def]
  have hQ : hankelOddPoly ν 1 x = hankelCoeff ν 1 * x⁻¹ := by simp [hankelOddPoly_def]
  have hdiff : liouvilleAmp ν x - √(2 / π) * cos (hankelPhase ν x) =
      √x * (besselJ ν x - hankelCosApprox ν 1 x) -
        √(2 / π) * sin (hankelPhase ν x) * hankelCoeff ν 1 * x⁻¹ := by
    rw [liouvilleAmp_def, hankelCosApprox_def, hP, hQ, mul_one]
    linear_combination
      (cos (hankelPhase ν x) - sin (hankelPhase ν x) * (hankelCoeff ν 1 * x⁻¹)) * hsqrt
  have h1 : |√x * (besselJ ν x - hankelCosApprox ν 1 x)| ≤ C * x⁻¹ := by
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg x), sqrt_eq_rpow]
    have hpow : x ^ (1 / 2 : ℝ) * (C * x ^ (-(2 * ((1 : ℕ) : ℝ) + 1 / 2))) = C * x ^ (-2 : ℝ) := by
      rw [Nat.cast_one, show x ^ (1 / 2 : ℝ) * (C * x ^ (-(2 * 1 + 1 / 2 : ℝ))) =
          C * (x ^ (1 / 2 : ℝ) * x ^ (-(2 * 1 + 1 / 2 : ℝ))) by ring, ← rpow_add hx0]
      congr 2; ring
    have hinv : x ^ (-2 : ℝ) ≤ x⁻¹ := by
      rw [← rpow_neg_one x]
      exact rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    calc x ^ (1 / 2 : ℝ) * |besselJ ν x - hankelCosApprox ν 1 x|
        ≤ x ^ (1 / 2 : ℝ) * (C * x ^ (-(2 * ((1 : ℕ) : ℝ) + 1 / 2))) :=
          mul_le_mul_of_nonneg_left (hbd x hx1) (rpow_nonneg hx0.le _)
      _ = C * x ^ (-2 : ℝ) := hpow
      _ ≤ C * x⁻¹ := mul_le_mul_of_nonneg_left hinv hC
  have h2 : |√(2 / π) * sin (hankelPhase ν x) * hankelCoeff ν 1 * x⁻¹| ≤
      √(2 / π) * |hankelCoeff ν 1| * x⁻¹ := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _),
      abs_of_nonneg (inv_nonneg.mpr hx0.le)]
    calc √(2 / π) * |sin (hankelPhase ν x)| * |hankelCoeff ν 1| * x⁻¹
        ≤ √(2 / π) * 1 * |hankelCoeff ν 1| * x⁻¹ := by
          gcongr; exact abs_sin_le_one _
      _ = √(2 / π) * |hankelCoeff ν 1| * x⁻¹ := by ring
  rw [Real.norm_eq_abs, hdiff]
  calc |√x * (besselJ ν x - hankelCosApprox ν 1 x) -
          √(2 / π) * sin (hankelPhase ν x) * hankelCoeff ν 1 * x⁻¹|
      ≤ |√x * (besselJ ν x - hankelCosApprox ν 1 x)| +
          |√(2 / π) * sin (hankelPhase ν x) * hankelCoeff ν 1 * x⁻¹| := abs_sub _ _
    _ ≤ C * x⁻¹ + √(2 / π) * |hankelCoeff ν 1| * x⁻¹ := add_le_add h1 h2
    _ = M * x⁻¹ := by dsimp only [M]; ring

private lemma tendsto_const_div_mul_of_sub_cos_tendsto {f g : ℝ → ℝ} (a B : ℝ)
    (hf : Tendsto (fun x : ℝ ↦ f x - B * cos (g x)) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ a / x * f x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ (a / x) * (f x - B * cos (g x))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul a).mul hf
  have h2 : Tendsto (fun x : ℝ ↦ (a * B * cos (g x)) * x⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x : ℝ ↦ |a * B| * x⁻¹) ?_
      (by simpa using tendsto_inv_atTop_zero.const_mul (|a * B|))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hx)]
    calc |a * B| * |cos (g x)| * x⁻¹
        ≤ |a * B| * 1 * x⁻¹ := by gcongr; exact abs_cos_le_one _
      _ = |a * B| * x⁻¹ := by ring
  have heq : (fun x : ℝ ↦ a / x * f x) =
      fun x : ℝ ↦ (a / x) * (f x - B * cos (g x)) + (a * B * cos (g x)) * x⁻¹ := by
    ext x; ring
  rw [heq]
  simpa using h1.add h2

/-- Hankel large-argument asymptotic for `Real.liouvilleAmp ν`: for every real order `ν`,
`liouvilleAmp ν x - √(2 / π) * cos (hankelPhase ν x) → 0` as `x → ∞`. -/
theorem tendsto_liouvilleAmp_sub_hankel_atTop (ν : ℝ) :
    Tendsto (fun x : ℝ ↦ liouvilleAmp ν x - √(2 / π) * cos (hankelPhase ν x)) atTop (𝓝 0) := by
  suffices h : ∀ k : ℕ, ∀ μ : ℝ, -1 / 2 < μ + (k : ℝ) →
      Tendsto (fun x : ℝ ↦ liouvilleAmp μ x - √(2 / π) * cos (hankelPhase μ x)) atTop (𝓝 0) by
    obtain ⟨k, hk⟩ := exists_nat_gt (-1 / 2 - ν)
    exact h k ν (by linarith)
  intro k
  induction k with
  | zero =>
    intro μ hμ
    rw [Nat.cast_zero, add_zero] at hμ
    exact tendsto_liouvilleAmp_sub_hankel_of_neg_half_lt hμ
  | succ k ih =>
    intro μ hμ
    have ih1 := ih (μ + 1) (by push_cast at hμ ⊢; linarith)
    have ih2 := ih (μ + 2) (by push_cast at hμ ⊢; linarith)
    have hrec : Tendsto (fun x : ℝ ↦ 2 * (μ + 1) / x * liouvilleAmp (μ + 1) x) atTop (𝓝 0) :=
      tendsto_const_div_mul_of_sub_cos_tendsto (2 * (μ + 1)) (√(2 / π)) ih1
    have hlim := hrec.sub ih2
    simp only [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
    have hb := two_mul_self_mul_besselJ (μ + 1) x
    rw [show μ + 1 - 1 = μ by ring, show μ + 1 + 1 = μ + 2 by ring] at hb
    have hJ' : besselJ μ x =
        2 * (μ + 1) / x * besselJ (μ + 1) x - besselJ (μ + 2) x := by
      field_simp [hx.ne']; linarith
    have hJ : liouvilleAmp μ x =
        2 * (μ + 1) / x * liouvilleAmp (μ + 1) x - liouvilleAmp (μ + 2) x := by
      rw [liouvilleAmp_def, liouvilleAmp_def, liouvilleAmp_def, hJ']; ring
    have hcos : cos (hankelPhase (μ + 2) x) = -cos (hankelPhase μ x) := by
      rw [hankelPhase_def, hankelPhase_def,
        show x - (μ + 2) * π / 2 - π / 4 = (x - μ * π / 2 - π / 4) - π by ring, cos_sub_pi]
    rw [hJ, hcos]
    ring

/-- Hankel large-argument asymptotic for `Real.liouvilleAmpDeriv ν`: for every real order `ν`,
`liouvilleAmpDeriv ν x + √(2 / π) * sin (hankelPhase ν x) → 0` as `x → ∞`. -/
theorem tendsto_liouvilleAmpDeriv_add_hankel_atTop (ν : ℝ) :
    Tendsto (fun x : ℝ ↦ liouvilleAmpDeriv ν x + √(2 / π) * sin (hankelPhase ν x)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ (1 / 2 + ν) / x * liouvilleAmp ν x) atTop (𝓝 0) :=
    tendsto_const_div_mul_of_sub_cos_tendsto (1 / 2 + ν) (√(2 / π))
      (tendsto_liouvilleAmp_sub_hankel_atTop ν)
  have h2 := tendsto_liouvilleAmp_sub_hankel_atTop (ν + 1)
  have hlim := h1.sub h2
  simp only [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
  have hs : √x ≠ 0 := (sqrt_pos.mpr hx).ne'
  have hderiv : liouvilleAmpDeriv ν x =
      (1 / 2 + ν) / x * liouvilleAmp ν x - liouvilleAmp (ν + 1) x := by
    rw [liouvilleAmpDeriv_def, liouvilleAmp_def, liouvilleAmp_def, deriv_besselJ ν hx]
    field_simp [hx.ne', hs]; rw [sq_sqrt hx.le]; ring
  have hcos : cos (hankelPhase (ν + 1) x) = sin (hankelPhase ν x) := by
    rw [hankelPhase_def, hankelPhase_def,
      show x - (ν + 1) * π / 2 - π / 4 = (x - ν * π / 2 - π / 4) - π / 2 by ring,
      cos_sub_pi_div_two]
  rw [hderiv, hcos]
  ring

private lemma tendsto_sq_sub_sq_of_tendsto_sub {f c : ℝ → ℝ} {B : ℝ}
    (hfc : Tendsto (fun x : ℝ ↦ f x - c x) atTop (𝓝 0)) (hc : ∀ x, |c x| ≤ B) :
    Tendsto (fun x : ℝ ↦ f x ^ 2 - c x ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ (f x - c x) ^ 2) atTop (𝓝 0) := by
    simpa using hfc.pow 2
  have h2 : Tendsto (fun x : ℝ ↦ 2 * c x * (f x - c x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun x ↦ ?_)
      (by simpa using hfc.norm.const_mul (2 * max B 0))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((hc x).trans (le_max_left B 0)) two_pos.le) (abs_nonneg _)
  have heq : (fun x : ℝ ↦ f x ^ 2 - c x ^ 2) =
      fun x : ℝ ↦ (f x - c x) ^ 2 + 2 * c x * (f x - c x) := by
    ext x; ring
  rw [heq]
  simpa using h1.add h2

/-- Hankel limit of `Real.liouvilleEnergy ν`: for every real order `ν`,
`Tendsto (liouvilleEnergy ν) atTop (𝓝 (2 / π))`. -/
theorem tendsto_liouvilleEnergy_atTop (ν : ℝ) :
    Tendsto (liouvilleEnergy ν) atTop (𝓝 (2 / π)) := by
  let c : ℝ → ℝ := fun x ↦ √(2 / π) * cos (hankelPhase ν x)
  let s : ℝ → ℝ := fun x ↦ -√(2 / π) * sin (hankelPhase ν x)
  have hc_bd (x : ℝ) : |c x| ≤ √(2 / π) := by
    dsimp only [c]; rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_cos_le_one _)
  have hs_bd (x : ℝ) : |s x| ≤ √(2 / π) := by
    dsimp only [s]; rw [abs_mul, abs_neg, abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_sin_le_one _)
  have hu2 : Tendsto (fun x : ℝ ↦ (liouvilleAmp ν x) ^ 2 - c x ^ 2) atTop (𝓝 0) :=
    tendsto_sq_sub_sq_of_tendsto_sub (tendsto_liouvilleAmp_sub_hankel_atTop ν) hc_bd
  have hv2 : Tendsto (fun x : ℝ ↦ (liouvilleAmpDeriv ν x) ^ 2 - s x ^ 2) atTop (𝓝 0) :=
    tendsto_sq_sub_sq_of_tendsto_sub
      (by simpa [s, sub_eq_add_neg] using tendsto_liouvilleAmpDeriv_add_hankel_atTop ν) hs_bd
  have hinv2 : Tendsto (fun x : ℝ ↦ (4 * ν ^ 2 - 1) / (4 * x ^ 2)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ ↦ (4 * x ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num : (0 : ℝ) < 4))
    simpa [div_eq_mul_inv] using hpow.const_mul (4 * ν ^ 2 - 1)
  have hq1 : Tendsto (fun x : ℝ ↦ (4 * ν ^ 2 - 1) / (4 * x ^ 2) *
      ((liouvilleAmp ν x) ^ 2 - c x ^ 2)) atTop (𝓝 0) := by
    simpa using hinv2.mul hu2
  have hq2 : Tendsto (fun x : ℝ ↦ (4 * ν ^ 2 - 1) / (4 * x ^ 2) * c x ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun x : ℝ ↦ (2 / π) * (|4 * ν ^ 2 - 1| / (4 * x ^ 2))) ?_
      (by simpa using hinv2.norm.const_mul (2 / π))
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, mul_comm (2 / π), abs_div,
      abs_of_nonneg (by positivity : 0 ≤ 4 * x ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsq : |c x ^ 2| ≤ √(2 / π) ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hc_bd x) 2
    rwa [sq_sqrt (by positivity)] at hsq
  have hcs (x : ℝ) : c x ^ 2 + s x ^ 2 = 2 / π := by
    dsimp only [c, s]
    calc (√(2 / π) * cos (hankelPhase ν x)) ^ 2 + (-√(2 / π) * sin (hankelPhase ν x)) ^ 2
        = (√(2 / π)) ^ 2 * (cos (hankelPhase ν x) ^ 2 + sin (hankelPhase ν x) ^ 2) := by ring
      _ = 2 / π := by rw [sq_sqrt (by positivity), cos_sq_add_sin_sq, mul_one]
  have heq : liouvilleEnergy ν = fun x : ℝ ↦
      (2 / π + ((liouvilleAmp ν x) ^ 2 - c x ^ 2) + ((liouvilleAmpDeriv ν x) ^ 2 - s x ^ 2)) -
        ((4 * ν ^ 2 - 1) / (4 * x ^ 2) * ((liouvilleAmp ν x) ^ 2 - c x ^ 2) +
          (4 * ν ^ 2 - 1) / (4 * x ^ 2) * c x ^ 2) := by
    ext x; rw [liouvilleEnergy_def, ← hcs x]; dsimp only [c, s]; ring
  rw [heq]
  simpa using ((tendsto_const_nhds.add hu2).add hv2).sub (hq1.add hq2)

/-! ### Watson–Nicholson envelope theorem and half-integer witnesses -/

/-- **Watson–Nicholson energy upper bound**: for `1 / 2 ≤ |ν|` and `0 < x`,
`liouvilleEnergy ν x ≤ 2 / π`. -/
theorem liouvilleEnergy_le_two_div_pi {ν x : ℝ} (hν : 1 / 2 ≤ |ν|) (hx : 0 < x) :
    liouvilleEnergy ν x ≤ 2 / π := by
  refine ge_of_tendsto (tendsto_liouvilleEnergy_atTop ν) ?_
  filter_upwards [eventually_ge_atTop x] with y hy
  exact monotoneOn_liouvilleEnergy hν hx (hx.trans_le hy) hy

/-- Complementary lower bound for `|ν| ≤ 1 / 2` and `0 < x`: `2 / π ≤ liouvilleEnergy ν x`. -/
theorem two_div_pi_le_liouvilleEnergy {ν x : ℝ} (hν : |ν| ≤ 1 / 2) (hx : 0 < x) :
    2 / π ≤ liouvilleEnergy ν x := by
  refine le_of_tendsto (tendsto_liouvilleEnergy_atTop ν) ?_
  filter_upwards [eventually_ge_atTop x] with y hy
  exact antitoneOn_liouvilleEnergy hν hx (hx.trans_le hy) hy

/-- Strict sharpness witness at `ν = 0`: for every `0 < x`, `2 / π < liouvilleEnergy 0 x`, showing
that the condition `1 / 2 ≤ |ν|` in `Real.liouvilleEnergy_le_two_div_pi` is sharp. -/
theorem two_div_pi_lt_liouvilleEnergy_zero {x : ℝ} (hx : 0 < x) :
    2 / π < liouvilleEnergy 0 x := by
  refine lt_of_le_of_ne (two_div_pi_le_liouvilleEnergy (by norm_num) hx) fun heq ↦ ?_
  have hconst : ∀ y ≥ x, liouvilleEnergy 0 y = 2 / π := fun y hy ↦
    le_antisymm (heq ▸ antitoneOn_liouvilleEnergy (by norm_num) hx (hx.trans_le hy) hy)
      (two_div_pi_le_liouvilleEnergy (by norm_num) (hx.trans_le hy))
  have hzero : ∀ y : ℝ, x < y → besselJ 0 y = 0 := fun y hy ↦ by
    have hev : (fun _ : ℝ ↦ 2 / π) =ᶠ[𝓝 y] liouvilleEnergy 0 :=
      eventually_of_mem (Ioi_mem_nhds hy) fun _ hz ↦ (hconst _ hz.le).symm
    have hd := (hasDerivAt_liouvilleEnergy 0 (hx.trans hy)).congr_of_eventuallyEq hev
    have hd0 := hd.unique (hasDerivAt_const y (2 / π))
    rw [show (4 * (0 : ℝ) ^ 2 - 1) / (2 * y ^ 3) * (liouvilleAmp 0 y) ^ 2 =
        -((liouvilleAmp 0 y) ^ 2) / (2 * y ^ 3) by ring, neg_div, neg_eq_zero,
      div_eq_zero_iff] at hd0
    have hamp : liouvilleAmp 0 y = 0 :=
      sq_eq_zero_iff.mp (hd0.resolve_right
        (mul_ne_zero two_ne_zero (pow_ne_zero 3 (hx.trans hy).ne')))
    rw [liouvilleAmp_def, mul_eq_zero] at hamp
    exact hamp.resolve_left (sqrt_pos.mpr (hx.trans hy)).ne'
  obtain ⟨y, hy⟩ := ((eventually_besselJ_natCast_zero_ne_zero 0 (x + 1)).and
    (nhdsWithin_le_nhds (eventually_of_mem (Ioi_mem_nhds (lt_add_one x)) hzero))).exists
  rw [Nat.cast_zero] at hy
  exact hy.1 hy.2

/-- Exact Liouville amplitude at `ν = 1 / 2` for `0 < x`:
`liouvilleAmp (1 / 2) x = √(2 / π) sin x`. -/
theorem liouvilleAmp_one_half {x : ℝ} (hx : 0 < x) :
    liouvilleAmp (1 / 2) x = √(2 / π) * sin x := by
  rw [liouvilleAmp_def, besselJ_one_half hx, ← mul_assoc, ← sqrt_mul hx.le]
  congr 2; field_simp [hx.ne']

/-- Exact Liouville amplitude at `ν = -1 / 2` for `0 < x`:
`liouvilleAmp (-1 / 2) x = √(2 / π) cos x`. -/
theorem liouvilleAmp_neg_one_half {x : ℝ} (hx : 0 < x) :
    liouvilleAmp (-1 / 2) x = √(2 / π) * cos x := by
  rw [liouvilleAmp_def, besselJ_neg_one_half hx, ← mul_assoc, ← sqrt_mul hx.le]
  congr 2; field_simp [hx.ne']

/-- Exact Liouville derivative at `ν = 1 / 2` for `0 < x`:
`liouvilleAmpDeriv (1 / 2) x = √(2 / π) cos x`. -/
theorem liouvilleAmpDeriv_one_half {x : ℝ} (hx : 0 < x) :
    liouvilleAmpDeriv (1 / 2) x = √(2 / π) * cos x := by
  have hev : (fun y ↦ √(2 / π) * sin y) =ᶠ[𝓝 x] liouvilleAmp (1 / 2) :=
    eventually_of_mem (Ioi_mem_nhds hx) fun _ hy ↦ (liouvilleAmp_one_half hy).symm
  exact ((hasDerivAt_liouvilleAmp (1 / 2) hx).congr_of_eventuallyEq hev).unique
    ((hasDerivAt_sin x).const_mul (√(2 / π)))

/-- Exact Liouville derivative at `ν = -1 / 2` for `0 < x`:
`liouvilleAmpDeriv (-1 / 2) x = -√(2 / π) sin x`. -/
theorem liouvilleAmpDeriv_neg_one_half {x : ℝ} (hx : 0 < x) :
    liouvilleAmpDeriv (-1 / 2) x = -√(2 / π) * sin x := by
  have hev : (fun y ↦ √(2 / π) * cos y) =ᶠ[𝓝 x] liouvilleAmp (-1 / 2) :=
    eventually_of_mem (Ioi_mem_nhds hx) fun _ hy ↦ (liouvilleAmp_neg_one_half hy).symm
  have h := ((hasDerivAt_liouvilleAmp (-1 / 2) hx).congr_of_eventuallyEq hev).unique
    ((hasDerivAt_cos x).const_mul (√(2 / π)))
  linarith

/-- Exact constant energy at `ν = 1 / 2`: `liouvilleEnergy (1 / 2) x = 2 / π` for `0 < x`. -/
theorem liouvilleEnergy_one_half {x : ℝ} (hx : 0 < x) :
    liouvilleEnergy (1 / 2) x = 2 / π := by
  rw [liouvilleEnergy_def, liouvilleAmp_one_half hx, liouvilleAmpDeriv_one_half hx,
    show 4 * (1 / 2 : ℝ) ^ 2 - 1 = 0 by norm_num, zero_div, sub_zero, one_mul]
  calc (√(2 / π) * sin x) ^ 2 + (√(2 / π) * cos x) ^ 2
      = (√(2 / π)) ^ 2 * (sin x ^ 2 + cos x ^ 2) := by ring
    _ = 2 / π := by rw [sq_sqrt (by positivity), sin_sq_add_cos_sq, mul_one]

/-- Exact constant energy at `ν = -1 / 2`: `liouvilleEnergy (-1 / 2) x = 2 / π` for `0 < x`. -/
theorem liouvilleEnergy_neg_one_half {x : ℝ} (hx : 0 < x) :
    liouvilleEnergy (-1 / 2) x = 2 / π := by
  rw [liouvilleEnergy_def, liouvilleAmp_neg_one_half hx, liouvilleAmpDeriv_neg_one_half hx,
    show 4 * (-1 / 2 : ℝ) ^ 2 - 1 = 0 by norm_num, zero_div, sub_zero, one_mul]
  calc (√(2 / π) * cos x) ^ 2 + (-√(2 / π) * sin x) ^ 2
      = (√(2 / π)) ^ 2 * (cos x ^ 2 + sin x ^ 2) := by ring
    _ = 2 / π := by rw [sq_sqrt (by positivity), cos_sq_add_sin_sq, mul_one]

/-- Watson–Nicholson amplitude bound: for `1 / 2 ≤ |ν|` and `0 < x`,
`(1 - (4 * ν ^ 2 - 1) / (4 * x ^ 2)) * (liouvilleAmp ν x) ^ 2 ≤ 2 / π`. -/
theorem one_sub_sq_div_mul_liouvilleAmp_sq_le {ν x : ℝ} (hν : 1 / 2 ≤ |ν|) (hx : 0 < x) :
    (1 - (4 * ν ^ 2 - 1) / (4 * x ^ 2)) * (liouvilleAmp ν x) ^ 2 ≤ 2 / π :=
  (le_add_of_nonneg_right (sq_nonneg (liouvilleAmpDeriv ν x))).trans
    (liouvilleEnergy_le_two_div_pi hν hx)

/-- **Watson–Nicholson weighted Bessel bound**: for `1 / 2 ≤ |ν|` and `0 < x`,
`(1 - (4 * ν ^ 2 - 1) / (4 * x ^ 2)) * x * (besselJ ν x) ^ 2 ≤ 2 / π`. -/
theorem one_sub_sq_div_mul_x_mul_besselJ_sq_le {ν x : ℝ} (hν : 1 / 2 ≤ |ν|) (hx : 0 < x) :
    (1 - (4 * ν ^ 2 - 1) / (4 * x ^ 2)) * x * besselJ ν x ^ 2 ≤ 2 / π := by
  have h := one_sub_sq_div_mul_liouvilleAmp_sq_le hν hx
  rwa [liouvilleAmp_sq_of_nonneg ν hx.le, ← mul_assoc] at h

private lemma one_sub_sq_div_pos_and_le_one {ν x : ℝ} (hν : 1 / 2 ≤ |ν|)
    (hx : √(4 * ν ^ 2 - 1) / 2 < x) :
    0 < x ∧ 0 < 1 - (4 * ν ^ 2 - 1) / (4 * x ^ 2) ∧ 1 - (4 * ν ^ 2 - 1) / (4 * x ^ 2) ≤ 1 := by
  have hsq_nu : (1 / 2 : ℝ) ^ 2 ≤ ν ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (by positivity) hν 2
  have h4nu : 0 ≤ 4 * ν ^ 2 - 1 := by linarith
  have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hx
  have hlt2x : √(4 * ν ^ 2 - 1) < 2 * x := by linarith
  have hlt4x2 : 4 * ν ^ 2 - 1 < 4 * x ^ 2 := by
    have hpow := pow_lt_pow_left₀ hlt2x (sqrt_nonneg _) two_ne_zero
    rw [sq_sqrt h4nu] at hpow
    linarith
  have hq_pos : 0 < 1 - (4 * ν ^ 2 - 1) / (4 * x ^ 2) := by
    rw [sub_pos, div_lt_one (by positivity)]
    exact hlt4x2
  have hq_le : 1 - (4 * ν ^ 2 - 1) / (4 * x ^ 2) ≤ 1 :=
    sub_le_self 1 (div_nonneg h4nu (by positivity))
  exact ⟨hx0, hq_pos, hq_le⟩

/-- **Watson–Nicholson squared Bessel envelope**: for `1 / 2 ≤ |ν|` and
`√(4 * ν ^ 2 - 1) / 2 < x`,
`(besselJ ν x) ^ 2 ≤ 2 / (π * x * (1 - (4 * ν ^ 2 - 1) / (4 * x ^ 2)))`. -/
theorem besselJ_sq_le_two_div_pi_mul {ν x : ℝ} (hν : 1 / 2 ≤ |ν|)
    (hx : √(4 * ν ^ 2 - 1) / 2 < x) :
    besselJ ν x ^ 2 ≤ 2 / (π * x * (1 - (4 * ν ^ 2 - 1) / (4 * x ^ 2))) := by
  obtain ⟨hx0, hq_pos, _⟩ := one_sub_sq_div_pos_and_le_one hν hx
  have h := one_sub_sq_div_mul_x_mul_besselJ_sq_le hν hx0
  rw [le_div_iff₀ (by positivity),
    show besselJ ν x ^ 2 * (π * x * (1 - (4 * ν ^ 2 - 1) / (4 * x ^ 2))) =
      π * ((1 - (4 * ν ^ 2 - 1) / (4 * x ^ 2)) * x * besselJ ν x ^ 2) by ring]
  exact (mul_le_mul_of_nonneg_left h pi_pos.le).trans_eq (by field_simp [pi_ne_zero])

/-- **Watson–Nicholson envelope theorem**: for `1 / 2 ≤ |ν|` and `√(4 * ν ^ 2 - 1) / 2 < x`,
`|besselJ ν x| ≤ √(2 / (π * x * (1 - (4 * ν ^ 2 - 1) / (4 * x ^ 2))))`. -/
theorem abs_besselJ_le_watson_envelope {ν x : ℝ} (hν : 1 / 2 ≤ |ν|)
    (hx : √(4 * ν ^ 2 - 1) / 2 < x) :
    |besselJ ν x| ≤ √(2 / (π * x * (1 - (4 * ν ^ 2 - 1) / (4 * x ^ 2)))) := by
  rw [← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (besselJ_sq_le_two_div_pi_mul hν hx)

/-- **Watson–Nicholson Liouville derivative bound**: for `1 / 2 ≤ |ν|` and
`√(4 * ν ^ 2 - 1) / 2 < x`, `|liouvilleAmpDeriv ν x| ≤ √(2 / π)`. -/
theorem abs_liouvilleAmpDeriv_le {ν x : ℝ} (hν : 1 / 2 ≤ |ν|)
    (hx : √(4 * ν ^ 2 - 1) / 2 < x) :
    |liouvilleAmpDeriv ν x| ≤ √(2 / π) := by
  obtain ⟨hx0, hq_pos, _⟩ := one_sub_sq_div_pos_and_le_one hν hx
  have hsq : (liouvilleAmpDeriv ν x) ^ 2 ≤ 2 / π :=
    (le_add_of_nonneg_left (mul_nonneg hq_pos.le (sq_nonneg _))).trans
      (liouvilleEnergy_le_two_div_pi hν hx0)
  rw [← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt hsq

/-- Sharp AM-GM product bound on `liouvilleAmp ν x * liouvilleAmpDeriv ν x`: for `1 / 2 ≤ |ν|` and
`√(4 * ν ^ 2 - 1) / 2 < x`,
`|liouvilleAmp ν x * liouvilleAmpDeriv ν x| ≤ (1 / π) / √(1 - (4 * ν ^ 2 - 1) / (4 * x ^ 2))`. -/
theorem abs_liouvilleAmp_mul_deriv_le_div_sqrt {ν x : ℝ} (hν : 1 / 2 ≤ |ν|)
    (hx : √(4 * ν ^ 2 - 1) / 2 < x) :
    |liouvilleAmp ν x * liouvilleAmpDeriv ν x| ≤
      (1 / π) / √(1 - (4 * ν ^ 2 - 1) / (4 * x ^ 2)) := by
  obtain ⟨hx0, hq_pos, _⟩ := one_sub_sq_div_pos_and_le_one hν hx
  set q : ℝ := 1 - (4 * ν ^ 2 - 1) / (4 * x ^ 2)
  set u : ℝ := liouvilleAmp ν x
  set v : ℝ := liouvilleAmpDeriv ν x
  have hsq_nonneg : 0 ≤ (√q * |u| - |v|) ^ 2 := sq_nonneg _
  have ham : 2 * √q * |u * v| ≤ q * u ^ 2 + v ^ 2 := by
    have hrew : (√q * |u| - |v|) ^ 2 = q * u ^ 2 + v ^ 2 - 2 * √q * |u * v| := by
      rw [sub_sq, mul_pow, sq_sqrt hq_pos.le, sq_abs, sq_abs, abs_mul]; ring
    linarith
  have hE := ham.trans (liouvilleEnergy_le_two_div_pi hν hx0)
  have hsqrt_q : 0 < √q := sqrt_pos.mpr hq_pos
  rw [le_div_iff₀ hsqrt_q, mul_comm]
  rw [mul_assoc 2 (√q) |u * v|] at hE
  linarith [show (2 / π : ℝ) = 2 * (1 / π) by ring]

/-- Product bound on `liouvilleAmp ν x * liouvilleAmpDeriv ν x`: for `1 / 2 ≤ |ν|` and
`√(4 * ν ^ 2 - 1) / 2 < x`,
`|liouvilleAmp ν x * liouvilleAmpDeriv ν x| ≤ (1 / π) / (1 - (4 * ν ^ 2 - 1) / (4 * x ^ 2))`. -/
theorem abs_liouvilleAmp_mul_deriv_le {ν x : ℝ} (hν : 1 / 2 ≤ |ν|)
    (hx : √(4 * ν ^ 2 - 1) / 2 < x) :
    |liouvilleAmp ν x * liouvilleAmpDeriv ν x| ≤
      (1 / π) / (1 - (4 * ν ^ 2 - 1) / (4 * x ^ 2)) := by
  obtain ⟨_, hq_pos, hq_le⟩ := one_sub_sq_div_pos_and_le_one hν hx
  set q : ℝ := 1 - (4 * ν ^ 2 - 1) / (4 * x ^ 2)
  have hq_sqrt : q ≤ √q := le_sqrt_of_sq_le (by nlinarith)
  exact (abs_liouvilleAmp_mul_deriv_le_div_sqrt hν hx).trans
    (div_le_div_of_nonneg_left (by positivity) hq_pos hq_sqrt)

/-! ### Liouville oscillation identity -/

/-- Derivative of `y ↦ liouvilleAmp ν y * liouvilleAmpDeriv ν y` on `(0, ∞)`. -/
theorem hasDerivAt_liouvilleAmp_mul_deriv (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ liouvilleAmp ν y * liouvilleAmpDeriv ν y)
      ((liouvilleAmpDeriv ν x) ^ 2 -
        (1 - (4 * ν ^ 2 - 1) / (4 * x ^ 2)) * (liouvilleAmp ν x) ^ 2) x :=
  ((hasDerivAt_liouvilleAmp ν hx).mul (hasDerivAt_liouvilleAmpDeriv ν hx)).congr_deriv (by ring)

/-- **Liouville oscillation identity** on `(0, ∞)`:
`2 * (liouvilleAmp ν x) ^ 2 = liouvilleEnergy ν x + (4 * ν ^ 2 - 1) / (2 * x ^ 2) *
(liouvilleAmp ν x) ^ 2 - deriv (fun y ↦ liouvilleAmp ν y * liouvilleAmpDeriv ν y) x`. -/
theorem liouville_oscillation_identity (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    2 * (liouvilleAmp ν x) ^ 2 =
      liouvilleEnergy ν x + (4 * ν ^ 2 - 1) / (2 * x ^ 2) * (liouvilleAmp ν x) ^ 2 -
        deriv (fun y : ℝ ↦ liouvilleAmp ν y * liouvilleAmpDeriv ν y) x := by
  rw [(hasDerivAt_liouvilleAmp_mul_deriv ν hx).deriv, liouvilleEnergy_def]
  field_simp [hx.ne']
  ring

/-! ### Alternating series remainder bounds and order-`1` monotonicity of `Real.besselJReduced` -/

/-- Partial sum of the power series of `Real.besselJReduced n w` up to `N` terms. -/
def besselJReducedPartialSum (n N : ℕ) (w : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * (w / 4) ^ j / (j.factorial * (j + n).factorial)

/-- Unfolding formula for `Real.besselJReducedPartialSum`. -/
theorem besselJReducedPartialSum_def (n N : ℕ) (w : ℝ) :
    besselJReducedPartialSum n N w =
      ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * (w / 4) ^ j / (j.factorial * (j + n).factorial) := by
  rfl

/-- Evaluation of `Real.besselJReducedPartialSum` at `N = 0`. -/
@[simp, grind =]
theorem besselJReducedPartialSum_zero (n : ℕ) (w : ℝ) : besselJReducedPartialSum n 0 w = 0 := by
  simp [besselJReducedPartialSum_def]

/-- Step recurrence for `Real.besselJReducedPartialSum`. -/
theorem besselJReducedPartialSum_succ (n N : ℕ) (w : ℝ) :
    besselJReducedPartialSum n (N + 1) w =
      besselJReducedPartialSum n N w +
        (-1 : ℝ) ^ N * (w / 4) ^ N / (N.factorial * (N + n).factorial) := by
  simp [besselJReducedPartialSum_def, Finset.sum_range_succ]

/-- Infinite alternating series representation of `Real.besselJReduced n w`. -/
theorem hasSum_besselJReduced (n : ℕ) (w : ℝ) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * (w / 4) ^ j / (j.factorial * (j + n).factorial))
      (besselJReduced n w) := by
  have h := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re ((n : ℝ) + 1) (-(w / 4))
  have hre : (Complex.regularizedHGFun 0 {(((n : ℝ) + 1 : ℝ) : ℂ)}
      ((-(w / 4) : ℝ) : ℂ)).re = besselJReduced n w := by
    rw [besselJReduced_def]
    congr 2
    · push_cast; ring_nf
    · push_cast; ring
  rw [hre] at h
  refine h.congr_fun fun j ↦ ?_
  have hgam : Gamma ((n : ℝ) + 1 + j) = ((j + n).factorial : ℝ) := by
    rw [show (n : ℝ) + 1 + (j : ℝ) = ((j + n : ℕ) : ℝ) + 1 by push_cast; ring,
      Gamma_nat_eq_factorial]
  rw [neg_eq_neg_one_mul (w / 4), mul_pow, hgam]

/-- Series identity `besselJReduced n w = ∑' j, (-1)^j (w / 4)^j / (j! (j + n)!)`. -/
theorem besselJReduced_eq_tsum (n : ℕ) (w : ℝ) :
    besselJReduced n w =
      ∑' j : ℕ, (-1 : ℝ) ^ j * (w / 4) ^ j / (j.factorial * (j + n).factorial) :=
  (hasSum_besselJReduced n w).tsum_eq.symm

private lemma summable_besselJReduced_abs (n : ℕ) (w : ℝ) :
    Summable fun j : ℕ ↦ (w / 4) ^ j / (j.factorial * (j + n).factorial : ℝ) := by
  have h := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re ((n : ℝ) + 1) (w / 4)
  refine h.summable.congr fun j ↦ ?_
  have hgam : Gamma ((n : ℝ) + 1 + j) = ((j + n).factorial : ℝ) := by
    rw [show (n : ℝ) + 1 + (j : ℝ) = ((j + n : ℕ) : ℝ) + 1 by push_cast; ring,
      Gamma_nat_eq_factorial]
  rw [hgam]

private lemma besselJReduced_tail_bounds {n N : ℕ} {w : ℝ} (hw : 0 ≤ w)
    (hbd : w / 4 ≤ ((N : ℝ) + 1) * ((N : ℝ) + n + 1)) :
    let T := besselJReduced n w - besselJReducedPartialSum n N w
    0 ≤ (-1 : ℝ) ^ N * T ∧
      (-1 : ℝ) ^ N * T ≤ (w / 4) ^ N / (N.factorial * (N + n).factorial) := by
  let a : ℕ → ℝ := fun j ↦ (w / 4) ^ j / (j.factorial * (j + n).factorial)
  let b : ℕ → ℝ := fun k ↦ a (N + k)
  have hb_sum : Summable b := by
    simpa [b, a, add_comm N] using (summable_nat_add_iff N).mpr (summable_besselJReduced_abs n w)
  have hb_anti : Antitone b := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    dsimp only [b, a]
    have hN1 : (0 : ℝ) < (N : ℝ) + k + 1 := by positivity
    have hN2 : (0 : ℝ) < (N : ℝ) + k + n + 1 := by positivity
    have hden_le : ((N : ℝ) + 1) * ((N : ℝ) + n + 1) ≤
        ((N : ℝ) + k + 1) * ((N : ℝ) + k + n + 1) := by
      gcongr <;> linarith [k.cast_nonneg (α := ℝ)]
    have hratio : (w / 4) / (((N : ℝ) + k + 1) * ((N : ℝ) + k + n + 1)) ≤ 1 :=
      (div_le_one (mul_pos hN1 hN2)).mpr (hbd.trans hden_le)
    have hstep : (w / 4) ^ (N + (k + 1)) /
          (((N + (k + 1)).factorial : ℝ) * ((N + (k + 1) + n).factorial : ℝ)) =
        ((w / 4) / (((N : ℝ) + k + 1) * ((N : ℝ) + k + n + 1))) *
          ((w / 4) ^ (N + k) / (((N + k).factorial : ℝ) * ((N + k + n).factorial : ℝ))) := by
      have hfac1 : ((N + k).factorial : ℝ) ≠ 0 := by positivity
      have hfac2 : ((N + k + n).factorial : ℝ) ≠ 0 := by positivity
      rw [show N + (k + 1) = (N + k) + 1 by omega,
        show (N + k) + 1 + n = (N + k + n) + 1 by omega,
        pow_succ, Nat.factorial_succ (N + k), Nat.factorial_succ (N + k + n)]
      push_cast; field_simp [hfac1, hfac2, hN1.ne', hN2.ne']
    have hb_nn : 0 ≤ (w / 4) ^ (N + k) /
        (((N + k).factorial : ℝ) * ((N + k + n).factorial : ℝ)) := by positivity
    calc (w / 4) ^ (N + (k + 1)) /
            (((N + (k + 1)).factorial : ℝ) * ((N + (k + 1) + n).factorial : ℝ))
        = ((w / 4) / (((N : ℝ) + k + 1) * ((N : ℝ) + k + n + 1))) *
            ((w / 4) ^ (N + k) / (((N + k).factorial : ℝ) * ((N + k + n).factorial : ℝ))) :=
          hstep
      _ ≤ 1 * ((w / 4) ^ (N + k) / (((N + k).factorial : ℝ) * ((N + k + n).factorial : ℝ))) :=
          mul_le_mul_of_nonneg_right hratio hb_nn
      _ = (w / 4) ^ (N + k) / (((N + k).factorial : ℝ) * ((N + k + n).factorial : ℝ)) :=
          one_mul _
  have hshift := (hasSum_nat_add_iff' N).mpr (hasSum_besselJReduced n w)
  have htend := hb_sum.tendsto_alternating_series_tsum
  have hsum_tail : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ N * ((-1 : ℝ) ^ k * b k))
      ((-1 : ℝ) ^ N * (∑' k : ℕ, (-1 : ℝ) ^ k * b k)) :=
    (hb_sum.alternating.hasSum).mul_left ((-1 : ℝ) ^ N)
  have htail_eq : besselJReduced n w - besselJReducedPartialSum n N w =
      (-1 : ℝ) ^ N * (∑' k : ℕ, (-1 : ℝ) ^ k * b k) := by
    refine hshift.unique (hsum_tail.congr_fun fun k ↦ ?_)
    dsimp only [b, a]
    rw [add_comm k N, pow_add]
    ring
  have hT_eq : (-1 : ℝ) ^ N * (besselJReduced n w - besselJReducedPartialSum n N w) =
      ∑' k : ℕ, (-1 : ℝ) ^ k * b k := by
    rw [htail_eq, ← mul_assoc, ← mul_pow, mul_neg_one, neg_neg, one_pow, one_mul]
  change 0 ≤ (-1 : ℝ) ^ N * (besselJReduced n w - besselJReducedPartialSum n N w) ∧
    (-1 : ℝ) ^ N * (besselJReduced n w - besselJReducedPartialSum n N w) ≤
      (w / 4) ^ N / (N.factorial * (N + n).factorial)
  rw [hT_eq]
  refine ⟨?_, ?_⟩
  · simpa using hb_anti.alternating_series_le_tendsto htend 0
  · simpa [b, a] using hb_anti.tendsto_le_alternating_series htend 0

/-- Alternating series lower bracket for even `N`: if `0 ≤ w` and `w / 4 ≤ (N + 1) * (N + n + 1)`,
then `besselJReducedPartialSum n N w ≤ besselJReduced n w`. -/
theorem besselJReducedPartialSum_le_besselJReduced_of_even {n N : ℕ} (hN : Even N) {w : ℝ}
    (hw : 0 ≤ w) (hbd : w / 4 ≤ ((N : ℝ) + 1) * ((N : ℝ) + n + 1)) :
    besselJReducedPartialSum n N w ≤ besselJReduced n w := by
  have h := (besselJReduced_tail_bounds hw hbd).1
  rw [hN.neg_one_pow, one_mul] at h
  linarith

/-- Alternating series upper bracket for even `N`: if `0 ≤ w` and `w / 4 ≤ (N + 1) * (N + n + 1)`,
then `besselJReduced n w ≤ besselJReducedPartialSum n (N + 1) w`. -/
theorem besselJReduced_le_besselJReducedPartialSum_succ_of_even {n N : ℕ} (hN : Even N) {w : ℝ}
    (hw : 0 ≤ w) (hbd : w / 4 ≤ ((N : ℝ) + 1) * ((N : ℝ) + n + 1)) :
    besselJReduced n w ≤ besselJReducedPartialSum n (N + 1) w := by
  have h := (besselJReduced_tail_bounds hw hbd).2
  rw [hN.neg_one_pow, one_mul] at h
  rw [besselJReducedPartialSum_succ, hN.neg_one_pow, one_mul]
  linarith

/-- Alternating series lower bracket for odd `N`: if `0 ≤ w` and `w / 4 ≤ (N + 1) * (N + n + 1)`,
then `besselJReducedPartialSum n (N + 1) w ≤ besselJReduced n w`. -/
theorem besselJReducedPartialSum_succ_le_besselJReduced_of_odd {n N : ℕ} (hN : Odd N) {w : ℝ}
    (hw : 0 ≤ w) (hbd : w / 4 ≤ ((N : ℝ) + 1) * ((N : ℝ) + n + 1)) :
    besselJReducedPartialSum n (N + 1) w ≤ besselJReduced n w := by
  have h := (besselJReduced_tail_bounds hw hbd).2
  rw [hN.neg_one_pow, neg_one_mul] at h
  rw [besselJReducedPartialSum_succ, hN.neg_one_pow, neg_one_mul, neg_div]
  linarith

/-- Alternating series upper bracket for odd `N`: if `0 ≤ w` and `w / 4 ≤ (N + 1) * (N + n + 1)`,
then `besselJReduced n w ≤ besselJReducedPartialSum n N w`. -/
theorem besselJReduced_le_besselJReducedPartialSum_of_odd {n N : ℕ} (hN : Odd N) {w : ℝ}
    (hw : 0 ≤ w) (hbd : w / 4 ≤ ((N : ℝ) + 1) * ((N : ℝ) + n + 1)) :
    besselJReduced n w ≤ besselJReducedPartialSum n N w := by
  have h := (besselJReduced_tail_bounds hw hbd).1
  rw [hN.neg_one_pow, neg_one_mul] at h
  linarith

/-- Alternating series remainder bound for `Real.besselJReduced`: for `0 ≤ w` and
`w / 4 ≤ (N + 1) * (N + n + 1)`,
`|besselJReduced n w - besselJReducedPartialSum n N w| ≤ (w / 4) ^ N / (N ! * (N + n)!)`. -/
theorem abs_besselJReduced_sub_partialSum_le {n N : ℕ} {w : ℝ} (hw : 0 ≤ w)
    (hbd : w / 4 ≤ ((N : ℝ) + 1) * ((N : ℝ) + n + 1)) :
    |besselJReduced n w - besselJReducedPartialSum n N w| ≤
      (w / 4) ^ N / (N.factorial * (N + n).factorial) := by
  obtain ⟨h1, h2⟩ := besselJReduced_tail_bounds hw hbd
  have habs : |besselJReduced n w - besselJReducedPartialSum n N w| =
      (-1 : ℝ) ^ N * (besselJReduced n w - besselJReducedPartialSum n N w) := by
    rw [← abs_of_nonneg h1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rwa [habs]

/-! ### Derivatives and first-interval monotonicity of `x ↦ besselJReduced n (x ^ 2)` -/

/-- Derivative of `Real.besselJReduced n`:
`d/dw (besselJReduced n w) = -besselJReduced (n + 1) w / 4`. -/
theorem hasDerivAt_besselJReduced (n : ℕ) (w : ℝ) :
    HasDerivAt (besselJReduced n) (-besselJReduced (n + 1) w / 4) w := by
  have hq : HasDerivAt (fun y : ℝ ↦ -y / 4) (-1 / 4) w := by
    simpa [neg_div] using ((hasDerivAt_id' w).neg.div_const 4)
  have hd := (Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re ((n : ℝ) + 1)
    (-w / 4)).comp w hq
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · dsimp only [Function.comp_apply]
    rw [besselJReduced_def]
    congr 2 <;> push_cast <;> ring_nf
  · rw [show -besselJReduced (n + 1) w / 4 = besselJReduced (n + 1) w * (-1 / 4) by ring]
    congr 1
    rw [besselJReduced_def]
    congr 2 <;> push_cast <;> ring_nf

/-- Derivative of `x ↦ besselJReduced n (x ^ 2)` on `ℝ`:
`-x / 2 * besselJReduced (n + 1) (x ^ 2)`. -/
theorem hasDerivAt_besselJReduced_sq (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ besselJReduced n (y ^ 2))
      (-x / 2 * besselJReduced (n + 1) (x ^ 2)) x := by
  have hd := (hasDerivAt_besselJReduced n (x ^ 2)).comp x (hasDerivAt_pow 2 x)
  refine hd.congr_deriv ?_
  ring

/-- Expression `besselJReduced 1 (x ^ 2) = 2 * besselJ 1 x / x` for `x ≠ 0`. -/
theorem besselJReduced_one_sq {x : ℝ} (hx : x ≠ 0) :
    besselJReduced 1 (x ^ 2) = 2 * besselJ 1 x / x := by
  have hb := besselJ_natCast_eq_pow_mul_besselJReduced 1 x
  rw [Nat.cast_one, pow_one] at hb
  field_simp [hx]; linarith

/-- Derivative of `x ↦ besselJReduced 1 (x ^ 2)` for `x ≠ 0`: `-2 * besselJ 2 x / x`. -/
theorem hasDerivAt_besselJReduced_one {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ besselJReduced 1 (y ^ 2)) (-2 * besselJ 2 x / x) x := by
  refine (hasDerivAt_besselJReduced_sq 1 x).congr_deriv ?_
  have hb := besselJ_natCast_eq_pow_mul_besselJReduced 2 x
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num] at hb
  field_simp [hx]; linarith

/-- Derivative of `x ↦ besselJReduced 1 (x ^ 2)` at `x = 0`: `0`. -/
theorem hasDerivAt_besselJReduced_one_zero :
    HasDerivAt (fun y : ℝ ↦ besselJReduced 1 (y ^ 2)) 0 0 := by
  simpa using hasDerivAt_besselJReduced_sq 1 0

private lemma besselJReduced_sq_pos_of_lt_besselJNatZero (n : ℕ) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < besselJNatZero n 1) : 0 < besselJReduced n (x ^ 2) := by
  by_contra! hle
  have h0 : 0 < besselJReduced n (0 ^ 2) := by
    rw [zero_pow two_ne_zero, besselJReduced_zero]
    positivity
  have hcont : ContinuousOn (fun y : ℝ ↦ besselJReduced n (y ^ 2)) (Icc 0 x) :=
    ((contDiff_besselJReduced n).continuous.comp (continuous_pow 2)).continuousOn
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hx0 hcont ⟨hle, h0.le⟩
  dsimp only at hfc
  rcases eq_or_lt_of_le hc.1 with rfl | hc0
  · exact h0.ne' hfc
  · have hzc : besselJ (n : ℝ) c = 0 := by
      rw [besselJ_natCast_eq_pow_mul_besselJReduced, hfc, mul_zero]
    obtain ⟨m, hm, rfl⟩ := (besselJ_natCast_eq_zero_iff_exists_besselJNatZero n hc0).mp hzc
    have hle1 : besselJNatZero n 1 ≤ besselJNatZero n m := (strictMono_besselJNatZero n).monotone hm
    linarith [hc.2]

/-- Strict antitonicity of `x ↦ besselJReduced n (x ^ 2)` on `[0, besselJNatZero n 1]` for all
`n : ℕ`. -/
theorem strictAntiOn_besselJReduced_sq (n : ℕ) :
    StrictAntiOn (fun x : ℝ ↦ besselJReduced n (x ^ 2)) (Icc 0 (besselJNatZero n 1)) := by
  have hb0 : 0 ≤ besselJNatZero n 1 := (besselJNatZero_pos n le_rfl).le
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (besselJNatZero n 1))
    ((contDiff_besselJReduced n).continuous.comp (continuous_pow 2)).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_besselJReduced_sq n x).deriv]
  have hinter : besselJNatZero n 1 < besselJNatZero (n + 1) 1 :=
    (besselJNatZero_lt_succ_order_lt_succ n le_rfl).1
  have hpos := besselJReduced_sq_pos_of_lt_besselJNatZero (n + 1) hx.1.le (hx.2.trans hinter)
  exact mul_neg_of_neg_of_pos (by linarith [hx.1]) hpos

/-- Strict antitonicity of `x ↦ besselJReduced 1 (x ^ 2)` on `[0, besselJNatZero 1 1]`. -/
theorem strictAntiOn_besselJReduced_one :
    StrictAntiOn (fun x : ℝ ↦ besselJReduced 1 (x ^ 2)) (Icc 0 (besselJNatZero 1 1)) :=
  strictAntiOn_besselJReduced_sq 1

end Real

end
