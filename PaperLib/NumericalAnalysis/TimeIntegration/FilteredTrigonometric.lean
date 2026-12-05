module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Filtered Trigonometric Integrators and Harmonic-Oscillator Energy Analysis

Reusable scalar and two-dimensional matrix theory for filtered trigonometric integrators
(Gautschi, Hairer–Lubich–Wanner, and Grimm–Hochbruck) applied to second-order oscillatory systems
$u'' + \omega^2 u = g(u)$, together with sharp fractional trigonometric approximation bounds,
one-step $L^2$-in-time integral defect estimates, and exact quadratic-energy and stability
comparison for classical harmonic-oscillator time-stepping schemes (exact trigonometric, Forward
Euler, Backward Euler, Crank–Nicolson, and Störmer–Verlet).

## Main declarations

- `NumericalAnalysis.abs_sin_le_rpow`, `NumericalAnalysis.abs_one_sub_cos_le_rpow`,
  `NumericalAnalysis.abs_sin_sub_le_rpow_one_add`, `NumericalAnalysis.abs_sin_sub_le_rpow`,
  `NumericalAnalysis.abs_sinc_sub_one_le_sq_div_six`, `NumericalAnalysis.abs_sinc_sub_one_le_rpow`,
  `NumericalAnalysis.abs_cos_sub_cos_le_rpow`, `NumericalAnalysis.abs_sin_sub_sin_le_rpow`:
  global fractional trigonometric and $\mathrm{sinc}$ bounds.
- `NumericalAnalysis.intervalIntegral_cos_sub_cos_sq_le`,
  `NumericalAnalysis.intervalIntegral_sin_sub_sin_sq_le`,
  `NumericalAnalysis.mul_sq_intervalIntegral_sinc_sub_sinc_sq_le`,
  `NumericalAnalysis.intervalIntegral_sinc_sub_sinc_sq_le`,
  `NumericalAnalysis.intervalIntegral_sinc_sub_sinc_sq_le_cube`: sharp one-step $L^2$-in-time
  integral defect bounds on $[0, k]$.
- `NumericalAnalysis.gautschiPsi`, `NumericalAnalysis.trigFilterPhi`,
  `NumericalAnalysis.grimmHochbruckPsi1`, `NumericalAnalysis.grimmHochbruckPsi0`,
  `NumericalAnalysis.grimmHochbruckPsi`, `NumericalAnalysis.one_sub_cos_eq_mul_trigFilterPhi`,
  `NumericalAnalysis.filteredTrigStep`: canonical trigonometric filters, order-2 consistency, and
  the filtered trigonometric integrator for $u'' + \omega^2 u = g(u)$.
- `NumericalAnalysis.harmonicEnergy`, `NumericalAnalysis.trigOscillatorMatrix`,
  `NumericalAnalysis.trigOscillatorStep`, `NumericalAnalysis.forwardEulerOscillatorMatrix`,
  `NumericalAnalysis.forwardEulerOscillatorStep`,
  `NumericalAnalysis.backwardEulerOscillatorMatrix`,
  `NumericalAnalysis.backwardEulerOscillatorStep`,
  `NumericalAnalysis.crankNicolsonOscillatorMatrix`,
  `NumericalAnalysis.crankNicolsonOscillatorStep`: exact energy conservation, amplification, and
  dissipation identities for classical harmonic-oscillator integrators.
- `NumericalAnalysis.stormerVerletOscillatorMatrix`,
  `NumericalAnalysis.stormerVerletOscillatorStep`, `NumericalAnalysis.stormerVerletModifiedEnergy`,
  `NumericalAnalysis.stormerVerletModifiedEnergy_pos_iff`,
  `NumericalAnalysis.stormerVerletOscillatorStep_iterate_bounded`,
  `NumericalAnalysis.stormerVerletUnstableEigenvalue`,
  `NumericalAnalysis.stormerVerletUnstableEigenvector`,
  `NumericalAnalysis.stormerVerletOscillatorStep_unbounded_of_two_lt_abs`,
  `NumericalAnalysis.exists_harmonicOscillator_scheme_separation`: Störmer–Verlet symplecticity,
  modified-energy conservation, sharp CFL barrier $|k\omega| < 2$, exponential blowup for
  $|k\omega| > 2$, and concrete separation witnesses.
-/

@[expose] public section

open scoped Matrix

namespace NumericalAnalysis

/-! ### Sharp Fractional Trigonometric Approximation Bounds -/

section FractionalTrigBounds

private lemma abs_half_rpow_le (x : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) : |x / 2| ^ γ ≤ |x| ^ γ := by
  refine Real.rpow_le_rpow (abs_nonneg _) ?_ hγ₀
  rw [abs_div, abs_two]; exact half_le_self (abs_nonneg x)

/-- Global fractional bound $|\sin x| \le |x|^\gamma$ for every real $x$ and $\gamma \in [0, 1]$. -/
theorem abs_sin_le_rpow (x : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    |Real.sin x| ≤ |x| ^ γ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.rpow_nonneg]
  · have hpos : 0 < |x| := abs_pos.mpr hx
    rcases le_or_gt |x| 1 with hle | hgt
    · calc |Real.sin x| ≤ |x| := Real.abs_sin_le_abs
        _ = |x| ^ (1 : ℝ) := (Real.rpow_one |x|).symm
        _ ≤ |x| ^ γ := Real.rpow_le_rpow_of_exponent_ge hpos hle hγ₁
    · calc |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
        _ ≤ |x| ^ γ := Real.one_le_rpow hgt.le hγ₀

/-- Global fractional bound $|1 - \cos x| \le 2 |x|^\gamma$ for every real $x$ and
$\gamma \in [0, 2]$. -/
theorem abs_one_sub_cos_le_rpow (x : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₂ : γ ≤ 2) :
    |1 - Real.cos x| ≤ 2 * |x| ^ γ := by
  have hid : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have hsq := Real.sin_sq_eq_half_sub (x / 2)
    have hmul : 2 * (x / 2) = x := by ring
    rw [hmul] at hsq; linarith
  have hhalf := abs_sin_le_rpow (x / 2) (by linarith : 0 ≤ γ / 2) (by linarith)
  have hsq : |Real.sin (x / 2)| ^ 2 ≤ |x / 2| ^ γ := by
    calc |Real.sin (x / 2)| ^ 2 ≤ (|x / 2| ^ (γ / 2)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hhalf 2
      _ = (|x / 2| ^ (γ / 2)) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      _ = |x / 2| ^ (γ / 2 * 2) := (Real.rpow_mul (abs_nonneg _) _ _).symm
      _ = |x / 2| ^ γ := by ring_nf
  rw [hid, abs_mul, abs_two, abs_pow]
  nlinarith [abs_half_rpow_le x hγ₀]

/-- Global fractional Taylor bound $|\sin x - x| \le 2 |x|^{1 + \gamma}$ for every real $x$ and
$\gamma \in [0, 2]$. -/
theorem abs_sin_sub_le_rpow_one_add (x : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₂ : γ ≤ 2) :
    |Real.sin x - x| ≤ 2 * |x| ^ (1 + γ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.rpow_nonneg]
  · have hpos : 0 < |x| := abs_pos.mpr hx
    rcases le_or_gt |x| 1 with hle | hgt
    · have h3 : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
        simpa [abs_sub_comm] using Real.abs_sub_sin_le x
      have hpow : |x| ^ 3 ≤ |x| ^ (1 + γ) := by
        calc |x| ^ 3 = |x| ^ (3 : ℝ) := (Real.rpow_natCast |x| 3).symm
          _ ≤ |x| ^ (1 + γ) := Real.rpow_le_rpow_of_exponent_ge hpos hle (by linarith)
      linarith [pow_nonneg (abs_nonneg x) 3]
    · have htri : |Real.sin x - x| ≤ 2 * |x| := by
        calc |Real.sin x - x| ≤ |Real.sin x| + |x| := abs_sub _ _
          _ ≤ 1 + |x| := by linarith [Real.abs_sin_le_one x]
          _ ≤ 2 * |x| := by linarith
      have hpow : |x| ≤ |x| ^ (1 + γ) := by
        calc |x| = |x| ^ (1 : ℝ) := (Real.rpow_one |x|).symm
          _ ≤ |x| ^ (1 + γ) := Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith)
      linarith

/-- Global fractional Taylor bound $|\sin x - x| \le 2 |x|^{2\alpha + 1}$ for every real $x$ and
$\alpha \in [0, 1]$. -/
theorem abs_sin_sub_le_rpow (x : ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    |Real.sin x - x| ≤ 2 * |x| ^ (2 * α + 1) := by
  have h := abs_sin_sub_le_rpow_one_add x (γ := 2 * α) (by linarith) (by linarith)
  rwa [add_comm 1 (2 * α)] at h

/-- Global quadratic error bound $|\mathrm{sinc}(x) - 1| \le x^2 / 6$ for every real $x$. -/
theorem abs_sinc_sub_one_le_sq_div_six (x : ℝ) : |Real.sinc x - 1| ≤ x ^ 2 / 6 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hpos : 0 < |x| := abs_pos.mpr hx
    have heq : Real.sinc x - 1 = (Real.sin x - x) / x := by rw [Real.sinc_of_ne_zero hx]; field_simp
    rw [heq, abs_div]
    have h3 : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
      simpa [abs_sub_comm] using Real.abs_sub_sin_le x
    calc |Real.sin x - x| / |x| ≤ (|x| ^ 3 / 6) / |x| := div_le_div_of_nonneg_right h3 hpos.le
      _ = |x| ^ 2 / 6 := by field_simp
      _ = x ^ 2 / 6 := by rw [sq_abs]

/-- Global fractional approximation bound $|\mathrm{sinc}(x) - 1| \le 2 |x|^\gamma$ for every real
$x$ and $\gamma \in [0, 2]$. -/
theorem abs_sinc_sub_one_le_rpow (x : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₂ : γ ≤ 2) :
    |Real.sinc x - 1| ≤ 2 * |x| ^ γ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.rpow_nonneg]
  · have hpos : 0 < |x| := abs_pos.mpr hx
    have heq : Real.sinc x - 1 = (Real.sin x - x) / x := by rw [Real.sinc_of_ne_zero hx]; field_simp
    rw [heq, abs_div]
    calc |Real.sin x - x| / |x|
        ≤ (2 * |x| ^ (1 + γ)) / |x| :=
          div_le_div_of_nonneg_right (abs_sin_sub_le_rpow_one_add x hγ₀ hγ₂) hpos.le
      _ = 2 * (|x| * |x| ^ γ) / |x| := by rw [Real.rpow_add hpos, Real.rpow_one]
      _ = 2 * |x| ^ γ := by field_simp

/-- Global Hölder bound $|\cos a - \cos b| \le 2 |a - b|^\gamma$ for all real $a, b$ and
$\gamma \in [0, 1]$. -/
theorem abs_cos_sub_cos_le_rpow (a b : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    |Real.cos a - Real.cos b| ≤ 2 * |a - b| ^ γ := by
  rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_two]
  have hsin2 := abs_sin_le_rpow ((a - b) / 2) hγ₀ hγ₁
  have hhalf := abs_half_rpow_le (a - b) hγ₀
  calc 2 * |Real.sin ((a + b) / 2)| * |Real.sin ((a - b) / 2)|
      ≤ 2 * 1 * |Real.sin ((a - b) / 2)| := by
        have := Real.abs_sin_le_one ((a + b) / 2); gcongr
    _ = 2 * |Real.sin ((a - b) / 2)| := by ring
    _ ≤ 2 * |a - b| ^ γ := by linarith

/-- Global Hölder bound $|\sin a - \sin b| \le 2 |a - b|^\gamma$ for all real $a, b$ and
$\gamma \in [0, 1]$. -/
theorem abs_sin_sub_sin_le_rpow (a b : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    |Real.sin a - Real.sin b| ≤ 2 * |a - b| ^ γ := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_two]
  have hsin2 := abs_sin_le_rpow ((a - b) / 2) hγ₀ hγ₁
  have hhalf := abs_half_rpow_le (a - b) hγ₀
  calc 2 * |Real.sin ((a - b) / 2)| * |Real.cos ((a + b) / 2)|
      ≤ 2 * |Real.sin ((a - b) / 2)| * 1 := by
        have := Real.abs_cos_le_one ((a + b) / 2); gcongr
    _ = 2 * |Real.sin ((a - b) / 2)| := by ring
    _ ≤ 2 * |a - b| ^ γ := by linarith

end FractionalTrigBounds

/-! ### One-Step $L^2$-in-Time Integral Defect Bounds -/

section OneStepIntegralBounds

private lemma intervalIntegral_sq_le_of_holder {f : ℝ → ℝ} {k ω γ : ℝ} (hk : 0 ≤ k) (hω : 0 ≤ ω)
    (hγ₀ : 0 ≤ γ) (hcont : Continuous f)
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) k, |f s| ≤ 2 * |s * ω| ^ γ) :
    ∫ s in (0 : ℝ)..k, f s ^ 2 ≤ 4 / (2 * γ + 1) * k ^ (2 * γ + 1) * ω ^ (2 * γ) := by
  have hintL : IntervalIntegrable (fun s ↦ f s ^ 2) MeasureTheory.volume 0 k :=
    (hcont.pow 2).intervalIntegrable 0 k
  have hintR : IntervalIntegrable (fun s : ℝ ↦ 4 * ω ^ (2 * γ) * s ^ (2 * γ))
      MeasureTheory.volume 0 k :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul (4 * ω ^ (2 * γ))
  have hmono : ∫ s in (0 : ℝ)..k, f s ^ 2 ≤
      ∫ s in (0 : ℝ)..k, 4 * ω ^ (2 * γ) * s ^ (2 * γ) := by
    refine intervalIntegral.integral_mono_on hk hintL hintR fun s hs ↦ ?_
    have h := hbound s hs
    rw [abs_of_nonneg (mul_nonneg hs.1 hω)] at h
    have hsq : f s ^ 2 ≤ (2 * (s * ω) ^ γ) ^ 2 := by
      rw [← sq_abs (f s)]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have hpow : ((s * ω) ^ γ) ^ 2 = ω ^ (2 * γ) * s ^ (2 * γ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (mul_nonneg hs.1 hω),
        Real.mul_rpow hs.1 hω, Nat.cast_ofNat, mul_comm γ 2, mul_comm (s ^ (2 * γ))]
    calc f s ^ 2 ≤ (2 * (s * ω) ^ γ) ^ 2 := hsq
      _ = 4 * ((s * ω) ^ γ) ^ 2 := by ring
      _ = 4 * ω ^ (2 * γ) * s ^ (2 * γ) := by rw [hpow]; ring
  calc ∫ s in (0 : ℝ)..k, f s ^ 2
      ≤ ∫ s in (0 : ℝ)..k, 4 * ω ^ (2 * γ) * s ^ (2 * γ) := hmono
    _ = 4 * ω ^ (2 * γ) * ∫ s in (0 : ℝ)..k, s ^ (2 * γ) :=
        intervalIntegral.integral_const_mul _ _
    _ = 4 * ω ^ (2 * γ) * ((k ^ (2 * γ + 1) - (0 : ℝ) ^ (2 * γ + 1)) / (2 * γ + 1)) := by
        rw [integral_rpow (Or.inl (by linarith))]
    _ = 4 / (2 * γ + 1) * k ^ (2 * γ + 1) * ω ^ (2 * γ) := by
        rw [Real.zero_rpow (by linarith), sub_zero]; ring

/-- One-step $L^2$-in-time integral defect bound for the cosine propagator on $[0, k]$:
$\int_0^k (\cos((k - s)\omega) - \cos(k\omega))^2\,ds \le \frac{4}{2\gamma + 1} k^{2\gamma + 1}
\omega^{2\gamma}$ for all $k, \omega \ge 0$ and $\gamma \in [0, 1]$. -/
theorem intervalIntegral_cos_sub_cos_sq_le {k ω γ : ℝ} (hk : 0 ≤ k) (hω : 0 ≤ ω)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    ∫ s in (0 : ℝ)..k, (Real.cos ((k - s) * ω) - Real.cos (k * ω)) ^ 2 ≤
      4 / (2 * γ + 1) * k ^ (2 * γ + 1) * ω ^ (2 * γ) := by
  refine intervalIntegral_sq_le_of_holder hk hω hγ₀ (by fun_prop) fun s _ ↦ ?_
  have h := abs_cos_sub_cos_le_rpow ((k - s) * ω) (k * ω) hγ₀ hγ₁
  have hdiff : (k - s) * ω - k * ω = -(s * ω) := by ring
  rwa [hdiff, abs_neg] at h

/-- One-step $L^2$-in-time integral defect bound for the sine propagator on $[0, k]$:
$\int_0^k (\sin((k - s)\omega) - \sin(k\omega))^2\,ds \le \frac{4}{2\gamma + 1} k^{2\gamma + 1}
\omega^{2\gamma}$ for all $k, \omega \ge 0$ and $\gamma \in [0, 1]$. -/
theorem intervalIntegral_sin_sub_sin_sq_le {k ω γ : ℝ} (hk : 0 ≤ k) (hω : 0 ≤ ω)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    ∫ s in (0 : ℝ)..k, (Real.sin ((k - s) * ω) - Real.sin (k * ω)) ^ 2 ≤
      4 / (2 * γ + 1) * k ^ (2 * γ + 1) * ω ^ (2 * γ) := by
  refine intervalIntegral_sq_le_of_holder hk hω hγ₀ (by fun_prop) fun s _ ↦ ?_
  have h := abs_sin_sub_sin_le_rpow ((k - s) * ω) (k * ω) hγ₀ hγ₁
  have hdiff : (k - s) * ω - k * ω = -(s * ω) := by ring
  rwa [hdiff, abs_neg] at h

/-- Division-free one-step $L^2$-in-time integral defect bound for the scaled-$\mathrm{sinc}$
velocity-to-position kernel on $[0, k]$, valid for all $k, \omega \ge 0$ (including $\omega = 0$)
and $\gamma \in [0, 1]$. -/
theorem mul_sq_intervalIntegral_sinc_sub_sinc_sq_le {k ω γ : ℝ} (hk : 0 ≤ k) (hω : 0 ≤ ω)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    ω ^ 2 * ∫ s in (0 : ℝ)..k,
        ((k - s) * Real.sinc ((k - s) * ω) - k * Real.sinc (k * ω)) ^ 2 ≤
      4 / (2 * γ + 1) * k ^ (2 * γ + 1) * ω ^ (2 * γ) := by
  have heq : ∀ s : ℝ,
      ω ^ 2 * ((k - s) * Real.sinc ((k - s) * ω) - k * Real.sinc (k * ω)) ^ 2 =
        (Real.sin ((k - s) * ω) - Real.sin (k * ω)) ^ 2 := fun s ↦ by
    have h1 : ω * ((k - s) * Real.sinc ((k - s) * ω)) = Real.sin ((k - s) * ω) := by
      calc ω * ((k - s) * Real.sinc ((k - s) * ω))
          = ((k - s) * ω) * Real.sinc ((k - s) * ω) := by ring
        _ = Real.sin ((k - s) * ω) := Real.mul_sinc _
    have h2 : ω * (k * Real.sinc (k * ω)) = Real.sin (k * ω) := by
      calc ω * (k * Real.sinc (k * ω)) = (k * ω) * Real.sinc (k * ω) := by ring
        _ = Real.sin (k * ω) := Real.mul_sinc _
    calc ω ^ 2 * ((k - s) * Real.sinc ((k - s) * ω) - k * Real.sinc (k * ω)) ^ 2
        = (ω * ((k - s) * Real.sinc ((k - s) * ω)) - ω * (k * Real.sinc (k * ω))) ^ 2 := by ring
      _ = (Real.sin ((k - s) * ω) - Real.sin (k * ω)) ^ 2 := by rw [h1, h2]
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [heq]
  exact intervalIntegral_sin_sub_sin_sq_le hk hω hγ₀ hγ₁

/-- One-step $L^2$-in-time integral defect bound for the scaled-$\mathrm{sinc}$ kernel on $[0, k]$
at strictly positive frequency $\omega > 0$ and $\gamma \in [0, 1]$:
$\int_0^k ((k - s)\,\mathrm{sinc}((k - s)\omega) - k\,\mathrm{sinc}(k\omega))^2\,ds \le
\frac{4}{2\gamma + 1} k^{2\gamma + 1} \omega^{2\gamma - 2}$. -/
theorem intervalIntegral_sinc_sub_sinc_sq_le {k ω γ : ℝ} (hk : 0 ≤ k) (hω : 0 < ω)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    ∫ s in (0 : ℝ)..k, ((k - s) * Real.sinc ((k - s) * ω) - k * Real.sinc (k * ω)) ^ 2 ≤
      4 / (2 * γ + 1) * k ^ (2 * γ + 1) * ω ^ (2 * γ - 2) := by
  have hdiv : (4 / (2 * γ + 1) * k ^ (2 * γ + 1) * ω ^ (2 * γ)) / ω ^ 2 =
      4 / (2 * γ + 1) * k ^ (2 * γ + 1) * ω ^ (2 * γ - 2) := by
    rw [mul_div_assoc, Real.rpow_sub hω, Real.rpow_two]
  rw [← hdiv, le_div_iff₀' (sq_pos_of_pos hω)]
  exact mul_sq_intervalIntegral_sinc_sub_sinc_sq_le hk hω.le hγ₀ hγ₁

/-- Frequency-uniform cubic one-step $L^2$-in-time integral defect bound for the
scaled-$\mathrm{sinc}$ kernel on $[0, k]$:
$\int_0^k ((k - s)\,\mathrm{sinc}((k - s)\omega) - k\,\mathrm{sinc}(k\omega))^2\,ds \le k^3 / 3$
for every $k \ge 0$ and every real frequency $\omega$ (including $\omega = 0$). -/
theorem intervalIntegral_sinc_sub_sinc_sq_le_cube {k : ℝ} (hk : 0 ≤ k) (ω : ℝ) :
    ∫ s in (0 : ℝ)..k, ((k - s) * Real.sinc ((k - s) * ω) - k * Real.sinc (k * ω)) ^ 2 ≤
      k ^ 3 / 3 := by
  have hsinc : Continuous Real.sinc := Real.continuous_sinc
  have hcontL : Continuous (fun s : ℝ ↦
      ((k - s) * Real.sinc ((k - s) * ω) - k * Real.sinc (k * ω)) ^ 2) := by fun_prop
  have hmono : ∫ s in (0 : ℝ)..k,
        ((k - s) * Real.sinc ((k - s) * ω) - k * Real.sinc (k * ω)) ^ 2 ≤
      ∫ s in (0 : ℝ)..k, s ^ 2 := by
    refine intervalIntegral.integral_mono_on hk (hcontL.intervalIntegrable 0 k)
      ((continuous_pow 2).intervalIntegrable 0 k) fun s _ ↦ ?_
    rcases eq_or_ne ω 0 with rfl | hω
    · simp only [mul_zero, Real.sinc_zero, mul_one]; nlinarith
    · have h1 : (k - s) * Real.sinc ((k - s) * ω) = Real.sin ((k - s) * ω) / ω := by
        simpa [mul_comm (k - s) ω] using Real.mul_sinc_mul_of_ne_zero hω (k - s)
      have h2 : k * Real.sinc (k * ω) = Real.sin (k * ω) / ω := by
        simpa [mul_comm k ω] using Real.mul_sinc_mul_of_ne_zero hω k
      rw [h1, h2, ← sub_div, div_pow, div_le_iff₀ (sq_pos_of_ne_zero hω)]
      have hsin : |Real.sin ((k - s) * ω) - Real.sin (k * ω)| ≤ |s * ω| := by
        have h := Real.abs_sin_sub_sin_le ((k - s) * ω) (k * ω)
        have hdiff : (k - s) * ω - k * ω = -(s * ω) := by ring
        rwa [hdiff, abs_neg] at h
      rw [← sq_abs (Real.sin ((k - s) * ω) - Real.sin (k * ω))]
      calc |Real.sin ((k - s) * ω) - Real.sin (k * ω)| ^ 2
          ≤ |s * ω| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsin 2
        _ = (s * ω) ^ 2 := sq_abs _
        _ = s ^ 2 * ω ^ 2 := mul_pow s ω 2
  calc ∫ s in (0 : ℝ)..k, ((k - s) * Real.sinc ((k - s) * ω) - k * Real.sinc (k * ω)) ^ 2
      ≤ ∫ s in (0 : ℝ)..k, s ^ 2 := hmono
    _ = (k ^ (2 + 1) - (0 : ℝ) ^ (2 + 1)) / ((2 : ℕ) + 1) := integral_pow 2
    _ = k ^ 3 / 3 := by norm_num

end OneStepIntegralBounds

/-! ### Trigonometric Filter Functions and Filtered Trigonometric Step -/

section TrigFilters

private lemma abs_sq_sub_one_le {a : ℝ} (ha : |a| ≤ 1) : |a ^ 2 - 1| ≤ 2 * |a - 1| := by
  have hfac : a ^ 2 - 1 = (a - 1) * (a + 1) := by ring
  have hsum : |a + 1| ≤ 2 := by rw [abs_le] at ha ⊢; constructor <;> linarith
  rw [hfac, abs_mul, mul_comm 2]; exact mul_le_mul_of_nonneg_left hsum (abs_nonneg _)

private lemma abs_mul_sub_one_le {a b : ℝ} (hb : |b| ≤ 1) :
    |a * b - 1| ≤ |a - 1| + |b - 1| := by
  have hsplit : a * b - 1 = (a - 1) * b + (b - 1) := by ring
  rw [hsplit]
  calc |(a - 1) * b + (b - 1)| ≤ |(a - 1) * b| + |b - 1| := abs_add_le _ _
    _ = |a - 1| * |b| + |b - 1| := by rw [abs_mul]
    _ ≤ |a - 1| * 1 + |b - 1| := by gcongr
    _ = |a - 1| + |b - 1| := by ring

/-- Gautschi filter function $\psi(x) = \mathrm{sinc}(x)$. -/
noncomputable def gautschiPsi (x : ℝ) : ℝ := Real.sinc x

lemma gautschiPsi_def : gautschiPsi = Real.sinc := rfl

lemma gautschiPsi_apply (x : ℝ) : gautschiPsi x = Real.sinc x := rfl

@[simp, grind =] lemma gautschiPsi_zero : gautschiPsi 0 = 1 := Real.sinc_zero

@[simp, grind =] lemma gautschiPsi_neg (x : ℝ) :
    gautschiPsi (-x) = gautschiPsi x := Real.sinc_neg x

@[fun_prop] lemma continuous_gautschiPsi : Continuous gautschiPsi := Real.continuous_sinc

/-- Uniform unit bound $|\psi(x)| \le 1$ for `gautschiPsi`. -/
theorem abs_gautschiPsi_le_one (x : ℝ) : |gautschiPsi x| ≤ 1 := Real.abs_sinc_le_one x

/-- Uniform scaled bound $|x \psi(x)| \le 1$ for `gautschiPsi`. -/
theorem abs_mul_gautschiPsi_le_one (x : ℝ) : |x * gautschiPsi x| ≤ 1 := by
  rw [gautschiPsi_apply, Real.mul_sinc]; exact Real.abs_sin_le_one x

/-- Second-order consistency bound $|\psi(x) - 1| \le 2 |x|^2$ for `gautschiPsi`. -/
theorem abs_gautschiPsi_sub_one_le (x : ℝ) : |gautschiPsi x - 1| ≤ 2 * |x| ^ 2 := by
  have h := abs_sinc_sub_one_le_sq_div_six x
  rw [gautschiPsi_apply, sq_abs]; nlinarith [sq_nonneg x]

/-- Hairer–Lubich–Wanner / Deuflhard filter function $\varphi(x) = \mathrm{sinc}(x / 2)^2$. -/
noncomputable def trigFilterPhi (x : ℝ) : ℝ := Real.sinc (x / 2) ^ 2

lemma trigFilterPhi_def : trigFilterPhi = fun x ↦ Real.sinc (x / 2) ^ 2 := rfl

lemma trigFilterPhi_apply (x : ℝ) : trigFilterPhi x = Real.sinc (x / 2) ^ 2 := rfl

@[simp, grind =] lemma trigFilterPhi_zero : trigFilterPhi 0 = 1 := by simp [trigFilterPhi]

@[simp, grind =] lemma trigFilterPhi_neg (x : ℝ) : trigFilterPhi (-x) = trigFilterPhi x := by
  simp [trigFilterPhi, neg_div]

@[fun_prop] lemma continuous_trigFilterPhi : Continuous trigFilterPhi := by
  unfold trigFilterPhi; have hsinc := Real.continuous_sinc; fun_prop

/-- Non-negativity of `trigFilterPhi`. -/
theorem trigFilterPhi_nonneg (x : ℝ) : 0 ≤ trigFilterPhi x := sq_nonneg _

/-- Upper unit bound $\varphi(x) \le 1$ for `trigFilterPhi`. -/
theorem trigFilterPhi_le_one (x : ℝ) : trigFilterPhi x ≤ 1 := by
  rw [trigFilterPhi_apply, ← sq_abs]
  nlinarith [Real.abs_sinc_le_one (x / 2), abs_nonneg (Real.sinc (x / 2))]

/-- Uniform unit bound $|\varphi(x)| \le 1$ for `trigFilterPhi`. -/
theorem abs_trigFilterPhi_le_one (x : ℝ) : |trigFilterPhi x| ≤ 1 := by
  rw [abs_of_nonneg (trigFilterPhi_nonneg x)]; exact trigFilterPhi_le_one x

/-- Exact trigonometric half-angle identity $1 - \cos x = \frac{x^2}{2} \varphi(x)$ valid for
every real $x$. -/
theorem one_sub_cos_eq_mul_trigFilterPhi (x : ℝ) :
    1 - Real.cos x = (x ^ 2 / 2) * trigFilterPhi x := by
  have hsq := Real.sin_sq_eq_half_sub (x / 2)
  have hmul : 2 * (x / 2) = x := by ring
  rw [hmul] at hsq
  have hpow : (x ^ 2 / 2) * Real.sinc (x / 2) ^ 2 = 2 * ((x / 2) * Real.sinc (x / 2)) ^ 2 := by
    ring
  rw [trigFilterPhi_apply, hpow, Real.mul_sinc (x / 2)]; linarith

/-- Second-order consistency bound $|\varphi(x) - 1| \le 2 |x|^2$ for `trigFilterPhi`. -/
theorem abs_trigFilterPhi_sub_one_le (x : ℝ) : |trigFilterPhi x - 1| ≤ 2 * |x| ^ 2 := by
  rw [trigFilterPhi_apply, sq_abs]
  have h1 := abs_sq_sub_one_le (Real.abs_sinc_le_one (x / 2))
  have h2 := abs_sinc_sub_one_le_sq_div_six (x / 2)
  nlinarith [sq_nonneg x]

/-- Combined Grimm–Hochbruck filter $\psi_1(x) = \mathrm{sinc}(x)\,\mathrm{sinc}(x / 2)^2$. -/
noncomputable def grimmHochbruckPsi1 (x : ℝ) : ℝ := Real.sinc x * Real.sinc (x / 2) ^ 2

lemma grimmHochbruckPsi1_def :
    grimmHochbruckPsi1 = fun x ↦ Real.sinc x * Real.sinc (x / 2) ^ 2 := rfl

lemma grimmHochbruckPsi1_apply (x : ℝ) :
    grimmHochbruckPsi1 x = Real.sinc x * Real.sinc (x / 2) ^ 2 := rfl

@[simp, grind =] lemma grimmHochbruckPsi1_zero : grimmHochbruckPsi1 0 = 1 := by
  simp [grimmHochbruckPsi1]

@[simp, grind =] lemma grimmHochbruckPsi1_neg (x : ℝ) :
    grimmHochbruckPsi1 (-x) = grimmHochbruckPsi1 x := by simp [grimmHochbruckPsi1, neg_div]

@[fun_prop] lemma continuous_grimmHochbruckPsi1 : Continuous grimmHochbruckPsi1 := by
  unfold grimmHochbruckPsi1; have hsinc := Real.continuous_sinc; fun_prop

/-- Uniform unit bound $|\psi_1(x)| \le 1$ for `grimmHochbruckPsi1`. -/
theorem abs_grimmHochbruckPsi1_le_one (x : ℝ) : |grimmHochbruckPsi1 x| ≤ 1 := by
  rw [grimmHochbruckPsi1_apply, abs_mul]
  calc |Real.sinc x| * |trigFilterPhi x| ≤ 1 * 1 :=
        mul_le_mul (Real.abs_sinc_le_one x) (abs_trigFilterPhi_le_one x) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Second-order consistency bound $|\psi_1(x) - 1| \le 2 |x|^2$ for `grimmHochbruckPsi1`. -/
theorem abs_grimmHochbruckPsi1_sub_one_le (x : ℝ) : |grimmHochbruckPsi1 x - 1| ≤ 2 * |x| ^ 2 := by
  rw [grimmHochbruckPsi1_apply, sq_abs]
  have hmul := abs_mul_sub_one_le (a := Real.sinc x) (b := trigFilterPhi x)
    (abs_trigFilterPhi_le_one x)
  have h1 := abs_sinc_sub_one_le_sq_div_six x
  have h2 := abs_sq_sub_one_le (Real.abs_sinc_le_one (x / 2))
  have h3 := abs_sinc_sub_one_le_sq_div_six (x / 2)
  rw [trigFilterPhi_apply] at hmul; nlinarith [sq_nonneg x]

/-- Grimm–Hochbruck velocity filter $\psi_0(x) = \cos(x)\,\mathrm{sinc}(x)^2$. -/
noncomputable def grimmHochbruckPsi0 (x : ℝ) : ℝ := Real.cos x * Real.sinc x ^ 2

lemma grimmHochbruckPsi0_def :
    grimmHochbruckPsi0 = fun x ↦ Real.cos x * Real.sinc x ^ 2 := rfl

lemma grimmHochbruckPsi0_apply (x : ℝ) :
    grimmHochbruckPsi0 x = Real.cos x * Real.sinc x ^ 2 := rfl

@[simp, grind =] lemma grimmHochbruckPsi0_zero : grimmHochbruckPsi0 0 = 1 := by
  simp [grimmHochbruckPsi0]

@[simp, grind =] lemma grimmHochbruckPsi0_neg (x : ℝ) :
    grimmHochbruckPsi0 (-x) = grimmHochbruckPsi0 x := by simp [grimmHochbruckPsi0]

@[fun_prop] lemma continuous_grimmHochbruckPsi0 : Continuous grimmHochbruckPsi0 := by
  unfold grimmHochbruckPsi0; have hsinc := Real.continuous_sinc; fun_prop

/-- Uniform unit bound $|\psi_0(x)| \le 1$ for `grimmHochbruckPsi0`. -/
theorem abs_grimmHochbruckPsi0_le_one (x : ℝ) : |grimmHochbruckPsi0 x| ≤ 1 := by
  rw [grimmHochbruckPsi0_apply, abs_mul, abs_pow]
  have hs : |Real.sinc x| ^ 2 ≤ 1 := by nlinarith [Real.abs_sinc_le_one x, abs_nonneg (Real.sinc x)]
  calc |Real.cos x| * |Real.sinc x| ^ 2 ≤ 1 * 1 :=
        mul_le_mul (Real.abs_cos_le_one x) hs (sq_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Second-order consistency bound $|\psi_0(x) - 1| \le 2 |x|^2$ for `grimmHochbruckPsi0`. -/
theorem abs_grimmHochbruckPsi0_sub_one_le (x : ℝ) : |grimmHochbruckPsi0 x - 1| ≤ 2 * |x| ^ 2 := by
  rw [grimmHochbruckPsi0_apply, sq_abs]
  have hs2 : |Real.sinc x ^ 2| ≤ 1 := by
    rw [abs_pow]; nlinarith [Real.abs_sinc_le_one x, abs_nonneg (Real.sinc x)]
  have hmul := abs_mul_sub_one_le (a := Real.cos x) (b := Real.sinc x ^ 2) hs2
  have hcos : |Real.cos x - 1| ≤ x ^ 2 / 2 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one x))]
    linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  have hs := abs_sq_sub_one_le (Real.abs_sinc_le_one x)
  have hs1 := abs_sinc_sub_one_le_sq_div_six x
  nlinarith [sq_nonneg x]

/-- Grimm–Hochbruck position filter $\psi(x) = \mathrm{sinc}(x)^3$. -/
noncomputable def grimmHochbruckPsi (x : ℝ) : ℝ := Real.sinc x ^ 3

lemma grimmHochbruckPsi_def : grimmHochbruckPsi = fun x ↦ Real.sinc x ^ 3 := rfl

lemma grimmHochbruckPsi_apply (x : ℝ) : grimmHochbruckPsi x = Real.sinc x ^ 3 := rfl

@[simp, grind =] lemma grimmHochbruckPsi_zero : grimmHochbruckPsi 0 = 1 := by
  simp [grimmHochbruckPsi]

@[simp, grind =] lemma grimmHochbruckPsi_neg (x : ℝ) :
    grimmHochbruckPsi (-x) = grimmHochbruckPsi x := by simp [grimmHochbruckPsi]

@[fun_prop] lemma continuous_grimmHochbruckPsi : Continuous grimmHochbruckPsi := by
  unfold grimmHochbruckPsi; have hsinc := Real.continuous_sinc; fun_prop

/-- Uniform unit bound $|\psi(x)| \le 1$ for `grimmHochbruckPsi`. -/
theorem abs_grimmHochbruckPsi_le_one (x : ℝ) : |grimmHochbruckPsi x| ≤ 1 := by
  rw [grimmHochbruckPsi_apply, abs_pow]
  calc |Real.sinc x| ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one x) 3
    _ = 1 := one_pow 3

/-- Second-order consistency bound $|\psi(x) - 1| \le 2 |x|^2$ for `grimmHochbruckPsi`. -/
theorem abs_grimmHochbruckPsi_sub_one_le (x : ℝ) : |grimmHochbruckPsi x - 1| ≤ 2 * |x| ^ 2 := by
  rw [grimmHochbruckPsi_apply, sq_abs]
  have hs2 : |Real.sinc x ^ 2| ≤ 1 := by
    rw [abs_pow]; nlinarith [Real.abs_sinc_le_one x, abs_nonneg (Real.sinc x)]
  have hmul := abs_mul_sub_one_le (a := Real.sinc x) (b := Real.sinc x ^ 2) hs2
  have hcube : Real.sinc x ^ 3 = Real.sinc x * Real.sinc x ^ 2 := by ring
  rw [hcube]
  have hs := abs_sq_sub_one_le (Real.abs_sinc_le_one x)
  have hs1 := abs_sinc_sub_one_le_sq_div_six x
  nlinarith [sq_nonneg x]

/-- Filtered trigonometric one-step map for the scalar second-order oscillatory ODE
$u'' + \omega^2 u = g(u)$ with filter functions $(\psi, \varphi, \psi_0, \psi_1)$, step size $k$,
and frequency $\omega$. -/
noncomputable def filteredTrigStep (ψ φ ψ₀ ψ₁ g : ℝ → ℝ) (k ω : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let u₁ := Real.cos (k * ω) * z.1 + k * Real.sinc (k * ω) * z.2 +
      (k ^ 2 / 2) * ψ (k * ω) * g (φ (k * ω) * z.1)
  let v₁ := -ω * Real.sin (k * ω) * z.1 + Real.cos (k * ω) * z.2 +
      (k / 2) * (ψ₀ (k * ω) * g (φ (k * ω) * z.1) + ψ₁ (k * ω) * g (φ (k * ω) * u₁))
  (u₁, v₁)

lemma filteredTrigStep_def (ψ φ ψ₀ ψ₁ g : ℝ → ℝ) (k ω : ℝ) (z : ℝ × ℝ) :
    filteredTrigStep ψ φ ψ₀ ψ₁ g k ω z =
      (Real.cos (k * ω) * z.1 + k * Real.sinc (k * ω) * z.2 +
          (k ^ 2 / 2) * ψ (k * ω) * g (φ (k * ω) * z.1),
        -ω * Real.sin (k * ω) * z.1 + Real.cos (k * ω) * z.2 +
          (k / 2) * (ψ₀ (k * ω) * g (φ (k * ω) * z.1) +
            ψ₁ (k * ω) * g (φ (k * ω) *
              (Real.cos (k * ω) * z.1 + k * Real.sinc (k * ω) * z.2 +
                (k ^ 2 / 2) * ψ (k * ω) * g (φ (k * ω) * z.1))))) := rfl

/-- At zero frequency $\omega = 0$, any normalized filtered trigonometric integrator
($\psi(0) = \varphi(0) = \psi_0(0) = \psi_1(0) = 1$) reduces identically to the classical
velocity Störmer–Verlet step for $u'' = g(u)$. -/
theorem filteredTrigStep_zero_freq {ψ φ ψ₀ ψ₁ : ℝ → ℝ} (hψ : ψ 0 = 1) (hφ : φ 0 = 1)
    (hψ₀ : ψ₀ 0 = 1) (hψ₁ : ψ₁ 0 = 1) (g : ℝ → ℝ) (k : ℝ) (z : ℝ × ℝ) :
    filteredTrigStep ψ φ ψ₀ ψ₁ g k 0 z =
      (z.1 + k * z.2 + (k ^ 2 / 2) * g z.1,
        z.2 + (k / 2) * (g z.1 + g (z.1 + k * z.2 + (k ^ 2 / 2) * g z.1))) := by
  simp [filteredTrigStep, hψ, hφ, hψ₀, hψ₁]

/-- For constant forcing $g \equiv c$, choosing $\psi = \varphi_{\mathrm{HLW}}$ (`trigFilterPhi`)
and $\psi_0 = \psi_1 = \psi_{\mathrm{Gautschi}}$ (`gautschiPsi`) reproduces the exact
variation-of-constants step of $u'' + \omega^2 u = c$ at every frequency $\omega \ne 0$. -/
theorem filteredTrigStep_const_forcing_exact (φ : ℝ → ℝ) (c k : ℝ) {ω : ℝ} (hω : ω ≠ 0)
    (z : ℝ × ℝ) :
    filteredTrigStep trigFilterPhi φ gautschiPsi gautschiPsi (fun _ ↦ c) k ω z =
      (Real.cos (k * ω) * z.1 + k * Real.sinc (k * ω) * z.2 +
          (1 - Real.cos (k * ω)) / ω ^ 2 * c,
        -ω * Real.sin (k * ω) * z.1 + Real.cos (k * ω) * z.2 +
          k * Real.sinc (k * ω) * c) := by
  rw [filteredTrigStep_def]
  ext
  · dsimp only
    have hid := one_sub_cos_eq_mul_trigFilterPhi (k * ω)
    have hcoeff : (k ^ 2 / 2) * trigFilterPhi (k * ω) = (1 - Real.cos (k * ω)) / ω ^ 2 := by
      rw [hid]; field_simp
    rw [hcoeff]
  · dsimp only; rw [gautschiPsi_apply]; ring

end TrigFilters

/-! ### Harmonic-Oscillator Energy and One-Step Comparison Schemes -/

section HarmonicOscillator

/-- Quadratic mechanical energy $H_\omega(u, v) = \frac{1}{2}(\omega^2 u^2 + v^2)$ of the scalar
harmonic oscillator $u'' + \omega^2 u = 0$. -/
noncomputable def harmonicEnergy (ω : ℝ) (z : ℝ × ℝ) : ℝ := (ω ^ 2 * z.1 ^ 2 + z.2 ^ 2) / 2

lemma harmonicEnergy_def (ω : ℝ) (z : ℝ × ℝ) :
    harmonicEnergy ω z = (ω ^ 2 * z.1 ^ 2 + z.2 ^ 2) / 2 := rfl

@[simp, grind =] lemma harmonicEnergy_mk (ω u v : ℝ) :
    harmonicEnergy ω (u, v) = (ω ^ 2 * u ^ 2 + v ^ 2) / 2 := rfl

/-- Non-negativity of `harmonicEnergy`. -/
theorem harmonicEnergy_nonneg (ω : ℝ) (z : ℝ × ℝ) : 0 ≤ harmonicEnergy ω z := by
  rw [harmonicEnergy_def]; positivity

/-- At nonzero frequency $\omega \ne 0$, `harmonicEnergy` vanishes if and only if $z = (0, 0)$. -/
theorem harmonicEnergy_eq_zero_iff {ω : ℝ} (hω : ω ≠ 0) (z : ℝ × ℝ) :
    harmonicEnergy ω z = 0 ↔ z = (0, 0) := by
  rw [harmonicEnergy_def]
  constructor
  · intro h
    have h1 : ω ^ 2 * z.1 ^ 2 = 0 := by nlinarith [sq_nonneg z.2, sq_nonneg (ω * z.1)]
    have h2 : z.2 ^ 2 = 0 := by linarith
    have hu : z.1 = 0 := by
      rcases mul_eq_zero.mp h1 with hω0 | hz1
      · exact absurd (sq_eq_zero_iff.mp hω0) hω
      · exact sq_eq_zero_iff.mp hz1
    exact Prod.ext hu (sq_eq_zero_iff.mp h2)
  · rintro rfl; simp

private lemma mulVec_of_fin_two (a b c d : ℝ) (z : ℝ × ℝ) :
    (Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d).mulVec ![z.1, z.2] =
      ![a * z.1 + b * z.2, c * z.1 + d * z.2] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! #### Exact Trigonometric Propagator -/

/-- Exact $2 \times 2$ trigonometric propagation matrix for $u'' + \omega^2 u = 0$ over step size
$k$, uniformly valid at $\omega = 0$. -/
noncomputable def trigOscillatorMatrix (k ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => Real.cos (k * ω) | 0, 1 => k * Real.sinc (k * ω)
    | 1, 0 => -ω * Real.sin (k * ω) | 1, 1 => Real.cos (k * ω)

lemma trigOscillatorMatrix_def (k ω : ℝ) :
    trigOscillatorMatrix k ω = Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => Real.cos (k * ω) | 0, 1 => k * Real.sinc (k * ω)
      | 1, 0 => -ω * Real.sin (k * ω) | 1, 1 => Real.cos (k * ω) := rfl

@[simp, grind =] lemma trigOscillatorMatrix_00 (k ω : ℝ) :
    trigOscillatorMatrix k ω 0 0 = Real.cos (k * ω) := rfl

@[simp, grind =] lemma trigOscillatorMatrix_01 (k ω : ℝ) :
    trigOscillatorMatrix k ω 0 1 = k * Real.sinc (k * ω) := rfl

@[simp, grind =] lemma trigOscillatorMatrix_10 (k ω : ℝ) :
    trigOscillatorMatrix k ω 1 0 = -ω * Real.sin (k * ω) := rfl

@[simp, grind =] lemma trigOscillatorMatrix_11 (k ω : ℝ) :
    trigOscillatorMatrix k ω 1 1 = Real.cos (k * ω) := rfl

/-- Exact trigonometric step map on phase space $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def trigOscillatorStep (k ω : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos (k * ω) * z.1 + k * Real.sinc (k * ω) * z.2,
    -ω * Real.sin (k * ω) * z.1 + Real.cos (k * ω) * z.2)

lemma trigOscillatorStep_def (k ω : ℝ) (z : ℝ × ℝ) :
    trigOscillatorStep k ω z =
      (Real.cos (k * ω) * z.1 + k * Real.sinc (k * ω) * z.2,
        -ω * Real.sin (k * ω) * z.1 + Real.cos (k * ω) * z.2) := rfl

@[simp, grind =] lemma trigOscillatorStep_fst (k ω : ℝ) (z : ℝ × ℝ) :
    (trigOscillatorStep k ω z).1 = Real.cos (k * ω) * z.1 + k * Real.sinc (k * ω) * z.2 := rfl

@[simp, grind =] lemma trigOscillatorStep_snd (k ω : ℝ) (z : ℝ × ℝ) :
    (trigOscillatorStep k ω z).2 = -ω * Real.sin (k * ω) * z.1 + Real.cos (k * ω) * z.2 := rfl

/-- Matrix-vector representation of `trigOscillatorStep`. -/
theorem trigOscillatorMatrix_mulVec (k ω : ℝ) (z : ℝ × ℝ) :
    (trigOscillatorMatrix k ω).mulVec ![z.1, z.2] =
      ![(trigOscillatorStep k ω z).1, (trigOscillatorStep k ω z).2] :=
  mulVec_of_fin_two _ _ _ _ z

/-- With zero forcing $g \equiv 0$, every filtered trigonometric integrator coincides with
`trigOscillatorStep`. -/
theorem filteredTrigStep_zero_forcing (ψ φ ψ₀ ψ₁ : ℝ → ℝ) (k ω : ℝ) (z : ℝ × ℝ) :
    filteredTrigStep ψ φ ψ₀ ψ₁ (fun _ ↦ 0) k ω z = trigOscillatorStep k ω z := by
  simp [filteredTrigStep, trigOscillatorStep]

/-- At step size $k = 0$, the exact trigonometric propagation matrix is the identity. -/
@[simp, grind =] theorem trigOscillatorMatrix_zero (ω : ℝ) : trigOscillatorMatrix 0 ω = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [trigOscillatorMatrix]

/-- Exact symplecticity $\det E(k, \omega) = 1$ of the trigonometric propagator for all real
$k, \omega$. -/
@[simp, grind =] theorem det_trigOscillatorMatrix (k ω : ℝ) :
    (trigOscillatorMatrix k ω).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [trigOscillatorMatrix_00, trigOscillatorMatrix_01, trigOscillatorMatrix_10,
    trigOscillatorMatrix_11]
  have hs := Real.mul_sinc (k * ω)
  have h : k * Real.sinc (k * ω) * (-ω * Real.sin (k * ω)) = -(Real.sin (k * ω) ^ 2) := by
    calc k * Real.sinc (k * ω) * (-ω * Real.sin (k * ω))
        = -((k * ω) * Real.sinc (k * ω) * Real.sin (k * ω)) := by ring
      _ = -(Real.sin (k * ω) ^ 2) := by rw [hs]; ring
  rw [h, sub_neg_eq_add, ← sq]; exact Real.cos_sq_add_sin_sq (k * ω)

/-- Exact semigroup law $E(k_1, \omega) E(k_2, \omega) = E(k_1 + k_2, \omega)$ for all real
$k_1, k_2, \omega$. -/
theorem trigOscillatorMatrix_mul (k₁ k₂ ω : ℝ) :
    trigOscillatorMatrix k₁ ω * trigOscillatorMatrix k₂ ω =
      trigOscillatorMatrix (k₁ + k₂) ω := by
  have hs1 := Real.mul_sinc (k₁ * ω)
  have hs2 := Real.mul_sinc (k₂ * ω)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, trigOscillatorMatrix, Matrix.of_apply]
  · rw [add_mul, Real.cos_add]
    have h : k₁ * Real.sinc (k₁ * ω) * (-ω * Real.sin (k₂ * ω)) =
        -(Real.sin (k₁ * ω) * Real.sin (k₂ * ω)) := by
      calc k₁ * Real.sinc (k₁ * ω) * (-ω * Real.sin (k₂ * ω))
          = -((k₁ * ω) * Real.sinc (k₁ * ω) * Real.sin (k₂ * ω)) := by ring
        _ = -(Real.sin (k₁ * ω) * Real.sin (k₂ * ω)) := by rw [hs1]
    linarith
  · rcases eq_or_ne ω 0 with rfl | hω
    · simp only [mul_zero, Real.cos_zero, Real.sinc_zero, mul_one, one_mul]; ring
    · have h1 : k₁ * Real.sinc (k₁ * ω) = Real.sin (k₁ * ω) / ω := by
        simpa [mul_comm k₁ ω] using Real.mul_sinc_mul_of_ne_zero hω k₁
      have h2 : k₂ * Real.sinc (k₂ * ω) = Real.sin (k₂ * ω) / ω := by
        simpa [mul_comm k₂ ω] using Real.mul_sinc_mul_of_ne_zero hω k₂
      have h12 : (k₁ + k₂) * Real.sinc ((k₁ + k₂) * ω) = Real.sin ((k₁ + k₂) * ω) / ω := by
        simpa [mul_comm (k₁ + k₂) ω] using Real.mul_sinc_mul_of_ne_zero hω (k₁ + k₂)
      rw [h1, h2, h12, add_mul, Real.sin_add]; ring
  · rw [add_mul, Real.sin_add]; ring
  · rw [add_mul, Real.cos_add]
    have h : -ω * Real.sin (k₁ * ω) * (k₂ * Real.sinc (k₂ * ω)) =
        -(Real.sin (k₁ * ω) * Real.sin (k₂ * ω)) := by
      calc -ω * Real.sin (k₁ * ω) * (k₂ * Real.sinc (k₂ * ω))
          = -(Real.sin (k₁ * ω) * ((k₂ * ω) * Real.sinc (k₂ * ω))) := by ring
        _ = -(Real.sin (k₁ * ω) * Real.sin (k₂ * ω)) := by rw [hs2]
    linarith

/-- Matrix power identity $E(k, \omega)^n = E(n k, \omega)$ for every $n \in \mathbb{N}$. -/
theorem trigOscillatorMatrix_pow (k ω : ℝ) (n : ℕ) :
    trigOscillatorMatrix k ω ^ n = trigOscillatorMatrix (n * k) ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, trigOscillatorMatrix_mul, Nat.cast_succ, add_mul, one_mul]

/-- Exact semigroup composition for `trigOscillatorStep`. -/
theorem trigOscillatorStep_comp (k₁ k₂ ω : ℝ) (z : ℝ × ℝ) :
    trigOscillatorStep k₁ ω (trigOscillatorStep k₂ ω z) = trigOscillatorStep (k₁ + k₂) ω z := by
  have hmul : (trigOscillatorMatrix k₁ ω * trigOscillatorMatrix k₂ ω).mulVec ![z.1, z.2] =
      (trigOscillatorMatrix (k₁ + k₂) ω).mulVec ![z.1, z.2] := by rw [trigOscillatorMatrix_mul]
  rw [← Matrix.mulVec_mulVec, trigOscillatorMatrix_mulVec, trigOscillatorMatrix_mulVec,
    trigOscillatorMatrix_mulVec] at hmul
  exact Prod.ext (congrFun hmul 0) (congrFun hmul 1)

/-- Exact $n$-step iterate identity for `trigOscillatorStep`. -/
theorem trigOscillatorStep_iterate (k ω : ℝ) (n : ℕ) (z : ℝ × ℝ) :
    (trigOscillatorStep k ω)^[n] z = trigOscillatorStep (n * k) ω z := by
  induction n with
  | zero => simp [trigOscillatorStep]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, trigOscillatorStep_comp]
    congr 1; push_cast; ring

/-- Exact one-step energy conservation of the trigonometric propagator for all real $k, \omega$ and
all $z \in \mathbb{R}^2$. -/
@[simp, grind =] theorem harmonicEnergy_trigOscillatorStep (k ω : ℝ) (z : ℝ × ℝ) :
    harmonicEnergy ω (trigOscillatorStep k ω z) = harmonicEnergy ω z := by
  rw [harmonicEnergy_def, harmonicEnergy_def, trigOscillatorStep_fst, trigOscillatorStep_snd]
  have hωu : ω * (Real.cos (k * ω) * z.1 + k * Real.sinc (k * ω) * z.2) =
      ω * Real.cos (k * ω) * z.1 + Real.sin (k * ω) * z.2 := by
    calc ω * (Real.cos (k * ω) * z.1 + k * Real.sinc (k * ω) * z.2)
        = ω * Real.cos (k * ω) * z.1 + ((k * ω) * Real.sinc (k * ω)) * z.2 := by ring
      _ = ω * Real.cos (k * ω) * z.1 + Real.sin (k * ω) * z.2 := by rw [Real.mul_sinc]
  have hsq : ω ^ 2 * (Real.cos (k * ω) * z.1 + k * Real.sinc (k * ω) * z.2) ^ 2 =
      (ω * Real.cos (k * ω) * z.1 + Real.sin (k * ω) * z.2) ^ 2 := by rw [← hωu]; ring
  rw [hsq]; nlinarith [Real.cos_sq_add_sin_sq (k * ω)]

/-- Exact $n$-step energy conservation of the trigonometric propagator. -/
theorem harmonicEnergy_trigOscillatorStep_iterate (k ω : ℝ) (n : ℕ) (z : ℝ × ℝ) :
    harmonicEnergy ω ((trigOscillatorStep k ω)^[n] z) = harmonicEnergy ω z := by
  rw [trigOscillatorStep_iterate, harmonicEnergy_trigOscillatorStep]

/-! #### Forward Euler Oscillator Scheme -/

/-- Forward Euler propagation matrix $I + k A_\omega$ for $u'' + \omega^2 u = 0$. -/
def forwardEulerOscillatorMatrix (k ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => 1 | 0, 1 => k | 1, 0 => -k * ω ^ 2 | 1, 1 => 1

lemma forwardEulerOscillatorMatrix_def (k ω : ℝ) :
    forwardEulerOscillatorMatrix k ω = Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => 1 | 0, 1 => k | 1, 0 => -k * ω ^ 2 | 1, 1 => 1 := rfl

@[simp, grind =] lemma forwardEulerOscillatorMatrix_00 (k ω : ℝ) :
    forwardEulerOscillatorMatrix k ω 0 0 = 1 := rfl

@[simp, grind =] lemma forwardEulerOscillatorMatrix_01 (k ω : ℝ) :
    forwardEulerOscillatorMatrix k ω 0 1 = k := rfl

@[simp, grind =] lemma forwardEulerOscillatorMatrix_10 (k ω : ℝ) :
    forwardEulerOscillatorMatrix k ω 1 0 = -k * ω ^ 2 := rfl

@[simp, grind =] lemma forwardEulerOscillatorMatrix_11 (k ω : ℝ) :
    forwardEulerOscillatorMatrix k ω 1 1 = 1 := rfl

/-- Forward Euler one-step map on phase space $\mathbb{R} \times \mathbb{R}$. -/
def forwardEulerOscillatorStep (k ω : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 + k * z.2, -k * ω ^ 2 * z.1 + z.2)

lemma forwardEulerOscillatorStep_def (k ω : ℝ) (z : ℝ × ℝ) :
    forwardEulerOscillatorStep k ω z = (z.1 + k * z.2, -k * ω ^ 2 * z.1 + z.2) := rfl

@[simp, grind =] lemma forwardEulerOscillatorStep_fst (k ω : ℝ) (z : ℝ × ℝ) :
    (forwardEulerOscillatorStep k ω z).1 = z.1 + k * z.2 := rfl

@[simp, grind =] lemma forwardEulerOscillatorStep_snd (k ω : ℝ) (z : ℝ × ℝ) :
    (forwardEulerOscillatorStep k ω z).2 = -k * ω ^ 2 * z.1 + z.2 := rfl

/-- Matrix-vector representation of `forwardEulerOscillatorStep`. -/
theorem forwardEulerOscillatorMatrix_mulVec (k ω : ℝ) (z : ℝ × ℝ) :
    (forwardEulerOscillatorMatrix k ω).mulVec ![z.1, z.2] =
      ![(forwardEulerOscillatorStep k ω z).1, (forwardEulerOscillatorStep k ω z).2] := by
  ext i
  fin_cases i <;>
    simp [forwardEulerOscillatorMatrix, forwardEulerOscillatorStep, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]

/-- Determinant $\det(I + k A_\omega) = 1 + (k\omega)^2$ of the Forward Euler matrix. -/
@[simp, grind =] theorem det_forwardEulerOscillatorMatrix (k ω : ℝ) :
    (forwardEulerOscillatorMatrix k ω).det = 1 + (k * ω) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [forwardEulerOscillatorMatrix_00, forwardEulerOscillatorMatrix_01,
    forwardEulerOscillatorMatrix_10, forwardEulerOscillatorMatrix_11]
  ring

/-- Exact one-step energy amplification of Forward Euler:
$H_\omega(\Phi^{\mathrm{FE}}_{k,\omega}(z)) = (1 + (k\omega)^2) H_\omega(z)$. -/
theorem harmonicEnergy_forwardEulerOscillatorStep (k ω : ℝ) (z : ℝ × ℝ) :
    harmonicEnergy ω (forwardEulerOscillatorStep k ω z) =
      (1 + (k * ω) ^ 2) * harmonicEnergy ω z := by
  rw [harmonicEnergy_def, harmonicEnergy_def, forwardEulerOscillatorStep_fst,
    forwardEulerOscillatorStep_snd]
  ring

/-- Exact $n$-step exponential energy growth of Forward Euler:
$H_\omega((\Phi^{\mathrm{FE}}_{k,\omega})^n(z)) = (1 + (k\omega)^2)^n H_\omega(z)$. -/
theorem harmonicEnergy_forwardEulerOscillatorStep_iterate (k ω : ℝ) (n : ℕ) (z : ℝ × ℝ) :
    harmonicEnergy ω ((forwardEulerOscillatorStep k ω)^[n] z) =
      (1 + (k * ω) ^ 2) ^ n * harmonicEnergy ω z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', harmonicEnergy_forwardEulerOscillatorStep, ih, pow_succ']
    ring

/-! #### Backward Euler Oscillator Scheme -/

/-- Backward Euler propagation matrix $(I - k A_\omega)^{-1}$ for $u'' + \omega^2 u = 0$,
unconditionally well-defined since $1 + (k\omega)^2 > 0$. -/
noncomputable def backwardEulerOscillatorMatrix (k ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => (1 + (k * ω) ^ 2)⁻¹ | 0, 1 => k * (1 + (k * ω) ^ 2)⁻¹
    | 1, 0 => -k * ω ^ 2 * (1 + (k * ω) ^ 2)⁻¹ | 1, 1 => (1 + (k * ω) ^ 2)⁻¹

lemma backwardEulerOscillatorMatrix_def (k ω : ℝ) :
    backwardEulerOscillatorMatrix k ω = Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => (1 + (k * ω) ^ 2)⁻¹ | 0, 1 => k * (1 + (k * ω) ^ 2)⁻¹
      | 1, 0 => -k * ω ^ 2 * (1 + (k * ω) ^ 2)⁻¹ | 1, 1 => (1 + (k * ω) ^ 2)⁻¹ := rfl

@[simp, grind =] lemma backwardEulerOscillatorMatrix_00 (k ω : ℝ) :
    backwardEulerOscillatorMatrix k ω 0 0 = (1 + (k * ω) ^ 2)⁻¹ := rfl

@[simp, grind =] lemma backwardEulerOscillatorMatrix_01 (k ω : ℝ) :
    backwardEulerOscillatorMatrix k ω 0 1 = k * (1 + (k * ω) ^ 2)⁻¹ := rfl

@[simp, grind =] lemma backwardEulerOscillatorMatrix_10 (k ω : ℝ) :
    backwardEulerOscillatorMatrix k ω 1 0 = -k * ω ^ 2 * (1 + (k * ω) ^ 2)⁻¹ := rfl

@[simp, grind =] lemma backwardEulerOscillatorMatrix_11 (k ω : ℝ) :
    backwardEulerOscillatorMatrix k ω 1 1 = (1 + (k * ω) ^ 2)⁻¹ := rfl

/-- Backward Euler one-step map on phase space $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def backwardEulerOscillatorStep (k ω : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((z.1 + k * z.2) / (1 + (k * ω) ^ 2), (-k * ω ^ 2 * z.1 + z.2) / (1 + (k * ω) ^ 2))

lemma backwardEulerOscillatorStep_def (k ω : ℝ) (z : ℝ × ℝ) :
    backwardEulerOscillatorStep k ω z =
      ((z.1 + k * z.2) / (1 + (k * ω) ^ 2), (-k * ω ^ 2 * z.1 + z.2) / (1 + (k * ω) ^ 2)) := rfl

@[simp, grind =] lemma backwardEulerOscillatorStep_fst (k ω : ℝ) (z : ℝ × ℝ) :
    (backwardEulerOscillatorStep k ω z).1 = (z.1 + k * z.2) / (1 + (k * ω) ^ 2) := rfl

@[simp, grind =] lemma backwardEulerOscillatorStep_snd (k ω : ℝ) (z : ℝ × ℝ) :
    (backwardEulerOscillatorStep k ω z).2 = (-k * ω ^ 2 * z.1 + z.2) / (1 + (k * ω) ^ 2) := rfl

/-- Matrix-vector representation of `backwardEulerOscillatorStep`. -/
theorem backwardEulerOscillatorMatrix_mulVec (k ω : ℝ) (z : ℝ × ℝ) :
    (backwardEulerOscillatorMatrix k ω).mulVec ![z.1, z.2] =
      ![(backwardEulerOscillatorStep k ω z).1, (backwardEulerOscillatorStep k ω z).2] := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, backwardEulerOscillatorMatrix, backwardEulerOscillatorStep,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, div_eq_mul_inv] <;>
    ring

/-- The Backward Euler step solves the implicit equation $z_1 - k A_\omega z_1 = z_0$. -/
theorem backwardEulerOscillatorStep_implicit (k ω : ℝ) (z : ℝ × ℝ) :
    let z₁ := backwardEulerOscillatorStep k ω z
    z₁.1 - k * z₁.2 = z.1 ∧ z₁.2 + k * ω ^ 2 * z₁.1 = z.2 := by
  dsimp only [backwardEulerOscillatorStep_fst, backwardEulerOscillatorStep_snd]
  have hd : 1 + (k * ω) ^ 2 ≠ 0 := by positivity
  constructor <;> field_simp <;> ring

/-- Determinant $\det((I - k A_\omega)^{-1}) = (1 + (k\omega)^2)^{-1}$ of Backward Euler. -/
@[simp, grind =] theorem det_backwardEulerOscillatorMatrix (k ω : ℝ) :
    (backwardEulerOscillatorMatrix k ω).det = (1 + (k * ω) ^ 2)⁻¹ := by
  rw [Matrix.det_fin_two]
  simp only [backwardEulerOscillatorMatrix_00, backwardEulerOscillatorMatrix_01,
    backwardEulerOscillatorMatrix_10, backwardEulerOscillatorMatrix_11]
  have hd : 1 + (k * ω) ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- Exact one-step energy dissipation of Backward Euler:
$H_\omega(\Phi^{\mathrm{BE}}_{k,\omega}(z)) = (1 + (k\omega)^2)^{-1} H_\omega(z)$. -/
theorem harmonicEnergy_backwardEulerOscillatorStep (k ω : ℝ) (z : ℝ × ℝ) :
    harmonicEnergy ω (backwardEulerOscillatorStep k ω z) =
      (1 + (k * ω) ^ 2)⁻¹ * harmonicEnergy ω z := by
  rw [harmonicEnergy_def, harmonicEnergy_def, backwardEulerOscillatorStep_fst,
    backwardEulerOscillatorStep_snd]
  have hd : 1 + (k * ω) ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- Exact $n$-step exponential energy decay of Backward Euler:
$H_\omega((\Phi^{\mathrm{BE}}_{k,\omega})^n(z)) = ((1 + (k\omega)^2)^{-1})^n H_\omega(z)$. -/
theorem harmonicEnergy_backwardEulerOscillatorStep_iterate (k ω : ℝ) (n : ℕ) (z : ℝ × ℝ) :
    harmonicEnergy ω ((backwardEulerOscillatorStep k ω)^[n] z) =
      ((1 + (k * ω) ^ 2)⁻¹) ^ n * harmonicEnergy ω z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', harmonicEnergy_backwardEulerOscillatorStep, ih, pow_succ']
    ring

/-! #### Crank–Nicolson (Implicit Midpoint) Oscillator Scheme -/

/-- Crank–Nicolson (implicit midpoint / trapezoidal) propagation matrix
$(I - \frac{k}{2} A_\omega)^{-1}(I + \frac{k}{2} A_\omega)$ for $u'' + \omega^2 u = 0$. -/
noncomputable def crankNicolsonOscillatorMatrix (k ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => (1 - (k * ω / 2) ^ 2) / (1 + (k * ω / 2) ^ 2) | 0, 1 => k / (1 + (k * ω / 2) ^ 2)
    | 1, 0 => (-k * ω ^ 2) / (1 + (k * ω / 2) ^ 2)
    | 1, 1 => (1 - (k * ω / 2) ^ 2) / (1 + (k * ω / 2) ^ 2)

lemma crankNicolsonOscillatorMatrix_def (k ω : ℝ) :
    crankNicolsonOscillatorMatrix k ω = Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => (1 - (k * ω / 2) ^ 2) / (1 + (k * ω / 2) ^ 2) | 0, 1 => k / (1 + (k * ω / 2) ^ 2)
      | 1, 0 => (-k * ω ^ 2) / (1 + (k * ω / 2) ^ 2)
      | 1, 1 => (1 - (k * ω / 2) ^ 2) / (1 + (k * ω / 2) ^ 2) := rfl

@[simp, grind =] lemma crankNicolsonOscillatorMatrix_00 (k ω : ℝ) :
    crankNicolsonOscillatorMatrix k ω 0 0 = (1 - (k * ω / 2) ^ 2) / (1 + (k * ω / 2) ^ 2) := rfl

@[simp, grind =] lemma crankNicolsonOscillatorMatrix_01 (k ω : ℝ) :
    crankNicolsonOscillatorMatrix k ω 0 1 = k / (1 + (k * ω / 2) ^ 2) := rfl

@[simp, grind =] lemma crankNicolsonOscillatorMatrix_10 (k ω : ℝ) :
    crankNicolsonOscillatorMatrix k ω 1 0 = (-k * ω ^ 2) / (1 + (k * ω / 2) ^ 2) := rfl

@[simp, grind =] lemma crankNicolsonOscillatorMatrix_11 (k ω : ℝ) :
    crankNicolsonOscillatorMatrix k ω 1 1 = (1 - (k * ω / 2) ^ 2) / (1 + (k * ω / 2) ^ 2) := rfl

/-- Crank–Nicolson one-step map on phase space $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def crankNicolsonOscillatorStep (k ω : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (((1 - (k * ω / 2) ^ 2) * z.1 + k * z.2) / (1 + (k * ω / 2) ^ 2),
    (-k * ω ^ 2 * z.1 + (1 - (k * ω / 2) ^ 2) * z.2) / (1 + (k * ω / 2) ^ 2))

lemma crankNicolsonOscillatorStep_def (k ω : ℝ) (z : ℝ × ℝ) :
    crankNicolsonOscillatorStep k ω z =
      (((1 - (k * ω / 2) ^ 2) * z.1 + k * z.2) / (1 + (k * ω / 2) ^ 2),
        (-k * ω ^ 2 * z.1 + (1 - (k * ω / 2) ^ 2) * z.2) / (1 + (k * ω / 2) ^ 2)) := rfl

@[simp, grind =] lemma crankNicolsonOscillatorStep_fst (k ω : ℝ) (z : ℝ × ℝ) :
    (crankNicolsonOscillatorStep k ω z).1 =
      ((1 - (k * ω / 2) ^ 2) * z.1 + k * z.2) / (1 + (k * ω / 2) ^ 2) := rfl

@[simp, grind =] lemma crankNicolsonOscillatorStep_snd (k ω : ℝ) (z : ℝ × ℝ) :
    (crankNicolsonOscillatorStep k ω z).2 =
      (-k * ω ^ 2 * z.1 + (1 - (k * ω / 2) ^ 2) * z.2) / (1 + (k * ω / 2) ^ 2) := rfl

/-- Matrix-vector representation of `crankNicolsonOscillatorStep`. -/
theorem crankNicolsonOscillatorMatrix_mulVec (k ω : ℝ) (z : ℝ × ℝ) :
    (crankNicolsonOscillatorMatrix k ω).mulVec ![z.1, z.2] =
      ![(crankNicolsonOscillatorStep k ω z).1, (crankNicolsonOscillatorStep k ω z).2] := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, crankNicolsonOscillatorMatrix, crankNicolsonOscillatorStep,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    ring

/-- The Crank–Nicolson step solves the implicit trapezoidal equation
$z_1 - z_0 = \frac{k}{2} A_\omega (z_1 + z_0)$. -/
theorem crankNicolsonOscillatorStep_implicit (k ω : ℝ) (z : ℝ × ℝ) :
    let z₁ := crankNicolsonOscillatorStep k ω z
    z₁.1 - z.1 = (k / 2) * (z₁.2 + z.2) ∧ z₁.2 - z.2 = -(k * ω ^ 2 / 2) * (z₁.1 + z.1) := by
  dsimp only [crankNicolsonOscillatorStep_fst, crankNicolsonOscillatorStep_snd]
  have hd : 1 + (k * ω / 2) ^ 2 ≠ 0 := by positivity
  constructor <;> field_simp <;> ring

/-- Exact symplecticity $\det M_{\mathrm{CN}}(k, \omega) = 1$ of Crank–Nicolson. -/
@[simp, grind =] theorem det_crankNicolsonOscillatorMatrix (k ω : ℝ) :
    (crankNicolsonOscillatorMatrix k ω).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [crankNicolsonOscillatorMatrix_00, crankNicolsonOscillatorMatrix_01,
    crankNicolsonOscillatorMatrix_10, crankNicolsonOscillatorMatrix_11]
  have hd : 1 + (k * ω / 2) ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- Exact unconditional one-step energy conservation of Crank–Nicolson for all real $k, \omega$
and all $z \in \mathbb{R}^2$. -/
@[simp, grind =] theorem harmonicEnergy_crankNicolsonOscillatorStep (k ω : ℝ) (z : ℝ × ℝ) :
    harmonicEnergy ω (crankNicolsonOscillatorStep k ω z) = harmonicEnergy ω z := by
  rw [harmonicEnergy_def, harmonicEnergy_def, crankNicolsonOscillatorStep_fst,
    crankNicolsonOscillatorStep_snd]
  have hd : 1 + (k * ω / 2) ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- Exact unconditional $n$-step energy conservation of Crank–Nicolson. -/
theorem harmonicEnergy_crankNicolsonOscillatorStep_iterate (k ω : ℝ) (n : ℕ) (z : ℝ × ℝ) :
    harmonicEnergy ω ((crankNicolsonOscillatorStep k ω)^[n] z) = harmonicEnergy ω z := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', harmonicEnergy_crankNicolsonOscillatorStep, ih]

/-! #### Störmer–Verlet (Leapfrog) Oscillator Scheme and Sharp CFL Barrier -/

/-- Störmer–Verlet (velocity Verlet / leapfrog) propagation matrix for $u'' + \omega^2 u = 0$. -/
noncomputable def stormerVerletOscillatorMatrix (k ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 1 - (k * ω) ^ 2 / 2 | 0, 1 => k
    | 1, 0 => -k * ω ^ 2 * (1 - (k * ω / 2) ^ 2) | 1, 1 => 1 - (k * ω) ^ 2 / 2

lemma stormerVerletOscillatorMatrix_def (k ω : ℝ) :
    stormerVerletOscillatorMatrix k ω = Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => 1 - (k * ω) ^ 2 / 2 | 0, 1 => k
      | 1, 0 => -k * ω ^ 2 * (1 - (k * ω / 2) ^ 2) | 1, 1 => 1 - (k * ω) ^ 2 / 2 := rfl

@[simp, grind =] lemma stormerVerletOscillatorMatrix_00 (k ω : ℝ) :
    stormerVerletOscillatorMatrix k ω 0 0 = 1 - (k * ω) ^ 2 / 2 := rfl

@[simp, grind =] lemma stormerVerletOscillatorMatrix_01 (k ω : ℝ) :
    stormerVerletOscillatorMatrix k ω 0 1 = k := rfl

@[simp, grind =] lemma stormerVerletOscillatorMatrix_10 (k ω : ℝ) :
    stormerVerletOscillatorMatrix k ω 1 0 = -k * ω ^ 2 * (1 - (k * ω / 2) ^ 2) := rfl

@[simp, grind =] lemma stormerVerletOscillatorMatrix_11 (k ω : ℝ) :
    stormerVerletOscillatorMatrix k ω 1 1 = 1 - (k * ω) ^ 2 / 2 := rfl

/-- Störmer–Verlet one-step map on phase space $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def stormerVerletOscillatorStep (k ω : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - (k * ω) ^ 2 / 2) * z.1 + k * z.2,
    -k * ω ^ 2 * (1 - (k * ω / 2) ^ 2) * z.1 + (1 - (k * ω) ^ 2 / 2) * z.2)

lemma stormerVerletOscillatorStep_def (k ω : ℝ) (z : ℝ × ℝ) :
    stormerVerletOscillatorStep k ω z =
      ((1 - (k * ω) ^ 2 / 2) * z.1 + k * z.2,
        -k * ω ^ 2 * (1 - (k * ω / 2) ^ 2) * z.1 + (1 - (k * ω) ^ 2 / 2) * z.2) := rfl

@[simp, grind =] lemma stormerVerletOscillatorStep_fst (k ω : ℝ) (z : ℝ × ℝ) :
    (stormerVerletOscillatorStep k ω z).1 = (1 - (k * ω) ^ 2 / 2) * z.1 + k * z.2 := rfl

@[simp, grind =] lemma stormerVerletOscillatorStep_snd (k ω : ℝ) (z : ℝ × ℝ) :
    (stormerVerletOscillatorStep k ω z).2 =
      -k * ω ^ 2 * (1 - (k * ω / 2) ^ 2) * z.1 + (1 - (k * ω) ^ 2 / 2) * z.2 := rfl

/-- Matrix-vector representation of `stormerVerletOscillatorStep`. -/
theorem stormerVerletOscillatorMatrix_mulVec (k ω : ℝ) (z : ℝ × ℝ) :
    (stormerVerletOscillatorMatrix k ω).mulVec ![z.1, z.2] =
      ![(stormerVerletOscillatorStep k ω z).1, (stormerVerletOscillatorStep k ω z).2] :=
  mulVec_of_fin_two _ _ _ _ z

/-- Equivalence with the three-stage kick-drift-kick velocity-Verlet update. -/
theorem stormerVerletOscillatorStep_eq_kickDriftKick (k ω : ℝ) (z : ℝ × ℝ) :
    let vHalf := z.2 - (k / 2) * ω ^ 2 * z.1
    let u₁ := z.1 + k * vHalf
    let v₁ := vHalf - (k / 2) * ω ^ 2 * u₁
    stormerVerletOscillatorStep k ω z = (u₁, v₁) := by
  ext <;> dsimp only [stormerVerletOscillatorStep_fst, stormerVerletOscillatorStep_snd] <;> ring

/-- Exact symplecticity $\det M_{\mathrm{SV}}(k, \omega) = 1$ of Störmer–Verlet for all real
$k, \omega$. -/
@[simp, grind =] theorem det_stormerVerletOscillatorMatrix (k ω : ℝ) :
    (stormerVerletOscillatorMatrix k ω).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [stormerVerletOscillatorMatrix_00, stormerVerletOscillatorMatrix_01,
    stormerVerletOscillatorMatrix_10, stormerVerletOscillatorMatrix_11]
  ring

/-- Exact modified quadratic Hamiltonian conserved by Störmer–Verlet:
$\widetilde{H}_{k,\omega}(u, v) = \frac{1}{2}(\omega^2(1 - (k\omega / 2)^2) u^2 + v^2)$. -/
noncomputable def stormerVerletModifiedEnergy (k ω : ℝ) (z : ℝ × ℝ) : ℝ :=
  (ω ^ 2 * (1 - (k * ω / 2) ^ 2) * z.1 ^ 2 + z.2 ^ 2) / 2

lemma stormerVerletModifiedEnergy_def (k ω : ℝ) (z : ℝ × ℝ) :
    stormerVerletModifiedEnergy k ω z =
      (ω ^ 2 * (1 - (k * ω / 2) ^ 2) * z.1 ^ 2 + z.2 ^ 2) / 2 := rfl

@[simp, grind =] lemma stormerVerletModifiedEnergy_mk (k ω u v : ℝ) :
    stormerVerletModifiedEnergy k ω (u, v) =
      (ω ^ 2 * (1 - (k * ω / 2) ^ 2) * u ^ 2 + v ^ 2) / 2 := rfl

/-- Exact one-step conservation of `stormerVerletModifiedEnergy` for all real $k, \omega$ and
all $z \in \mathbb{R}^2$. -/
@[simp, grind =] theorem stormerVerletModifiedEnergy_step (k ω : ℝ) (z : ℝ × ℝ) :
    stormerVerletModifiedEnergy k ω (stormerVerletOscillatorStep k ω z) =
      stormerVerletModifiedEnergy k ω z := by
  rw [stormerVerletModifiedEnergy_def, stormerVerletModifiedEnergy_def,
    stormerVerletOscillatorStep_fst, stormerVerletOscillatorStep_snd]
  ring

/-- Exact $n$-step conservation of `stormerVerletModifiedEnergy`. -/
theorem stormerVerletModifiedEnergy_iterate (k ω : ℝ) (n : ℕ) (z : ℝ × ℝ) :
    stormerVerletModifiedEnergy k ω ((stormerVerletOscillatorStep k ω)^[n] z) =
      stormerVerletModifiedEnergy k ω z := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', stormerVerletModifiedEnergy_step, ih]

/-- Sharp CFL characterization: `stormerVerletModifiedEnergy k ω` is strictly positive definite
on $\mathbb{R}^2 \setminus \{(0, 0)\}$ if and only if $\omega \ne 0$ and $|k\omega| < 2$. -/
theorem stormerVerletModifiedEnergy_pos_iff (k ω : ℝ) :
    (∀ z : ℝ × ℝ, z ≠ (0, 0) → 0 < stormerVerletModifiedEnergy k ω z) ↔
      ω ≠ 0 ∧ |k * ω| < 2 := by
  constructor
  · intro hpos
    have h1 := hpos (1, 0) (by simp)
    rw [stormerVerletModifiedEnergy_mk] at h1
    have hprod : 0 < ω ^ 2 * (1 - (k * ω / 2) ^ 2) := by linarith
    have hω : ω ≠ 0 := fun h0 ↦ by rw [h0] at hprod; norm_num at hprod
    have hfac : 0 < 1 - (k * ω / 2) ^ 2 := by nlinarith [sq_pos_of_ne_zero hω]
    have hsq : (k * ω) ^ 2 < 2 ^ 2 := by nlinarith
    have habs : |k * ω| < 2 := by have := sq_lt_sq.mp hsq; rwa [abs_two] at this
    exact ⟨hω, habs⟩
  · rintro ⟨hω, hcfl⟩ z hz
    rw [stormerVerletModifiedEnergy_def]
    have hsq : (k * ω) ^ 2 < 2 ^ 2 := by
      rw [← sq_abs (k * ω)]; exact pow_lt_pow_left₀ hcfl (abs_nonneg _) two_ne_zero
    have hc : 0 < ω ^ 2 * (1 - (k * ω / 2) ^ 2) := mul_pos (sq_pos_of_ne_zero hω) (by nlinarith)
    by_cases hu : z.1 = 0
    · have hv : z.2 ≠ 0 := fun hv0 ↦ hz (Prod.ext hu hv0)
      rw [hu]; linarith [sq_pos_of_ne_zero hv]
    · nlinarith [sq_pos_of_ne_zero hu, sq_nonneg z.2]

/-- Uniform orbit boundedness of Störmer–Verlet inside the sharp CFL stability region
$|k\omega| < 2$ ($\omega \ne 0$). -/
theorem stormerVerletOscillatorStep_iterate_bounded {k ω : ℝ} (hω : ω ≠ 0) (hcfl : |k * ω| < 2)
    (z : ℝ × ℝ) (n : ℕ) :
    ((stormerVerletOscillatorStep k ω)^[n] z).1 ^ 2 ≤
        2 * stormerVerletModifiedEnergy k ω z / (ω ^ 2 * (1 - (k * ω / 2) ^ 2)) ∧
      ((stormerVerletOscillatorStep k ω)^[n] z).2 ^ 2 ≤
        2 * stormerVerletModifiedEnergy k ω z := by
  have hcons := stormerVerletModifiedEnergy_iterate k ω n z
  rw [stormerVerletModifiedEnergy_def] at hcons
  have hsq : (k * ω) ^ 2 < 2 ^ 2 := by
    rw [← sq_abs (k * ω)]; exact pow_lt_pow_left₀ hcfl (abs_nonneg _) two_ne_zero
  have hc : 0 < ω ^ 2 * (1 - (k * ω / 2) ^ 2) := mul_pos (sq_pos_of_ne_zero hω) (by nlinarith)
  set zn := (stormerVerletOscillatorStep k ω)^[n] z
  constructor
  · rw [le_div_iff₀' hc]; nlinarith [sq_nonneg zn.2]
  · nlinarith [sq_nonneg zn.1]

/-- Dominant real eigenvalue of $M_{\mathrm{SV}}(k, \omega)$ in the CFL-violating regime
$|k\omega| > 2$. -/
noncomputable def stormerVerletUnstableEigenvalue (k ω : ℝ) : ℝ :=
  1 - (k * ω) ^ 2 / 2 - |k * ω| * Real.sqrt ((k * ω) ^ 2 / 4 - 1)

lemma stormerVerletUnstableEigenvalue_def (k ω : ℝ) :
    stormerVerletUnstableEigenvalue k ω =
      1 - (k * ω) ^ 2 / 2 - |k * ω| * Real.sqrt ((k * ω) ^ 2 / 4 - 1) := rfl

/-- Explicit real eigenvector associated with `stormerVerletUnstableEigenvalue`. -/
noncomputable def stormerVerletUnstableEigenvector (k ω : ℝ) : ℝ × ℝ :=
  (k, -(|k * ω| * Real.sqrt ((k * ω) ^ 2 / 4 - 1)))

lemma stormerVerletUnstableEigenvector_def (k ω : ℝ) :
    stormerVerletUnstableEigenvector k ω =
      (k, -(|k * ω| * Real.sqrt ((k * ω) ^ 2 / 4 - 1))) := rfl

/-- For $|k\omega| > 2$, `stormerVerletUnstableEigenvalue` satisfies $\mu < -1$
(hence $|\mu| > 1$). -/
theorem stormerVerletUnstableEigenvalue_lt_neg_one {k ω : ℝ} (h : 2 < |k * ω|) :
    stormerVerletUnstableEigenvalue k ω < -1 := by
  rw [stormerVerletUnstableEigenvalue_def]
  have hsq : 4 < (k * ω) ^ 2 := by rw [← sq_abs (k * ω)]; nlinarith
  have hsqrt : 0 ≤ |k * ω| * Real.sqrt ((k * ω) ^ 2 / 4 - 1) := by positivity
  linarith

/-- For $|k\omega| > 2$, `stormerVerletUnstableEigenvector` is an exact eigenvector of
`stormerVerletOscillatorStep k ω` with eigenvalue `stormerVerletUnstableEigenvalue k ω`. -/
theorem stormerVerletOscillatorStep_unstableEigenvector {k ω : ℝ} (h : 2 < |k * ω|) :
    stormerVerletOscillatorStep k ω (stormerVerletUnstableEigenvector k ω) =
      (stormerVerletUnstableEigenvalue k ω * (stormerVerletUnstableEigenvector k ω).1,
        stormerVerletUnstableEigenvalue k ω * (stormerVerletUnstableEigenvector k ω).2) := by
  have hrad : 0 ≤ (k * ω) ^ 2 / 4 - 1 := by
    have hsq : 4 < (k * ω) ^ 2 := by rw [← sq_abs (k * ω)]; nlinarith
    linarith
  ext
  · simp only [stormerVerletOscillatorStep_fst, stormerVerletUnstableEigenvector,
      stormerVerletUnstableEigenvalue]; ring
  · simp only [stormerVerletOscillatorStep_snd, stormerVerletUnstableEigenvector,
      stormerVerletUnstableEigenvalue]
    nlinarith [Real.sq_sqrt hrad, sq_abs (k * ω)]

/-- Exact $n$-step geometric scaling along the unstable Störmer–Verlet eigenvector when
$|k\omega| > 2$. -/
theorem stormerVerletOscillatorStep_iterate_unstableEigenvector {k ω : ℝ} (h : 2 < |k * ω|)
    (n : ℕ) :
    (stormerVerletOscillatorStep k ω)^[n] (stormerVerletUnstableEigenvector k ω) =
      (stormerVerletUnstableEigenvalue k ω ^ n * (stormerVerletUnstableEigenvector k ω).1,
        stormerVerletUnstableEigenvalue k ω ^ n * (stormerVerletUnstableEigenvector k ω).2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hlin : ∀ (c : ℝ) (z : ℝ × ℝ),
        stormerVerletOscillatorStep k ω (c * z.1, c * z.2) =
          (c * (stormerVerletOscillatorStep k ω z).1,
            c * (stormerVerletOscillatorStep k ω z).2) := fun c z ↦ by
      ext <;> simp only [stormerVerletOscillatorStep_fst, stormerVerletOscillatorStep_snd] <;> ring
    rw [hlin, stormerVerletOscillatorStep_unstableEigenvector h]
    ext <;> dsimp only <;> rw [pow_succ'] <;> ring

/-- Strict instability (unbounded exponential blowup) of Störmer–Verlet whenever the CFL condition
is violated ($|k\omega| > 2$). -/
theorem stormerVerletOscillatorStep_unbounded_of_two_lt_abs {k ω : ℝ} (h : 2 < |k * ω|) :
    ∀ B : ℝ, ∃ n : ℕ,
      B < |((stormerVerletOscillatorStep k ω)^[n] (stormerVerletUnstableEigenvector k ω)).1| := by
  have hk0 : k ≠ 0 := fun hk ↦ by rw [hk, zero_mul, abs_zero] at h; linarith
  have hkpos : 0 < |k| := abs_pos.mpr hk0
  have hμlt := stormerVerletUnstableEigenvalue_lt_neg_one h
  have hμgt : 1 < |stormerVerletUnstableEigenvalue k ω| := by
    rw [abs_of_neg (by linarith)]; linarith
  intro B
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (B / |k|) hμgt
  refine ⟨n, ?_⟩
  rw [stormerVerletOscillatorStep_iterate_unstableEigenvector h n]
  dsimp only [stormerVerletUnstableEigenvector]
  rw [abs_mul, abs_pow]
  exact (div_lt_iff₀ hkpos).mp hn

/-! #### Concrete Non-Vacuity and Separation Witnesses -/

/-- Concrete separation theorem witnessing all five qualitative harmonic-oscillator regimes:
at $(k, \omega) = (1, 1)$ from $z_0 = (1, 0)$, Forward Euler strictly amplifies energy, Backward
Euler strictly dissipates energy, exact trigonometric and Crank–Nicolson preserve energy exactly,
and Störmer–Verlet remains uniformly bounded, whereas at $(k, \omega) = (3, 1)$ Störmer–Verlet
exhibits unbounded exponential blowup. -/
theorem exists_harmonicOscillator_scheme_separation :
    let z₀ : ℝ × ℝ := (1, 0)
    harmonicEnergy 1 z₀ < harmonicEnergy 1 (forwardEulerOscillatorStep 1 1 z₀) ∧
      harmonicEnergy 1 (backwardEulerOscillatorStep 1 1 z₀) < harmonicEnergy 1 z₀ ∧
      (∀ n : ℕ, harmonicEnergy 1 ((trigOscillatorStep 1 1)^[n] z₀) = harmonicEnergy 1 z₀) ∧
      (∀ n : ℕ, harmonicEnergy 1 ((crankNicolsonOscillatorStep 1 1)^[n] z₀) =
        harmonicEnergy 1 z₀) ∧
      (∀ n : ℕ, ((stormerVerletOscillatorStep 1 1)^[n] z₀).1 ^ 2 ≤ 1 ∧
        ((stormerVerletOscillatorStep 1 1)^[n] z₀).2 ^ 2 ≤ 3 / 4) ∧
      (∃ z : ℝ × ℝ, ∀ B : ℝ, ∃ n : ℕ, B < |((stormerVerletOscillatorStep 3 1)^[n] z).1|) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [harmonicEnergy_forwardEulerOscillatorStep]; norm_num [harmonicEnergy]
  · rw [harmonicEnergy_backwardEulerOscillatorStep]; norm_num [harmonicEnergy]
  · intro n; exact harmonicEnergy_trigOscillatorStep_iterate 1 1 n (1, 0)
  · intro n; exact harmonicEnergy_crankNicolsonOscillatorStep_iterate 1 1 n (1, 0)
  · intro n
    have hb := stormerVerletOscillatorStep_iterate_bounded (k := 1) (ω := 1) one_ne_zero
      (by norm_num) (1, 0) n
    have hE : stormerVerletModifiedEnergy 1 1 (1, 0) = 3 / 8 := by
      norm_num [stormerVerletModifiedEnergy]
    rw [hE] at hb
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · exact ⟨stormerVerletUnstableEigenvector 3 1,
      stormerVerletOscillatorStep_unbounded_of_two_lt_abs (k := 3) (ω := 1) (by norm_num)⟩

end HarmonicOscillator

end NumericalAnalysis
