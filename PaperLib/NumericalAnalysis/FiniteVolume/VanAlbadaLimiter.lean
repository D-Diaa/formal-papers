module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# van Albada Slope Limiter

Algebraic identities, symmetry, sign preservation, Sweby TVD bounds, and sharp magnitude
estimates for the ratio-form and regularized two-argument symmetric van Albada (1982) finite-volume
slope limiters:
$$\phi_{\mathrm{VA}}(r) = \frac{r^2 + r}{r^2 + 1}, \qquad
  \mathrm{VA}_\varepsilon(a, b)
  = \frac{(a^2 + \varepsilon^2) b + (b^2 + \varepsilon^2) a}{a^2 + b^2 + 2\varepsilon^2}.$$

## Main declarations

- Ratio-form limiter `NumericalAnalysis.FiniteVolume.vanAlbadaLimiter`:
  `vanAlbadaLimiter_apply`, `vanAlbadaLimiter_zero`, `vanAlbadaLimiter_one`,
  `vanAlbadaLimiter_neg_one`, `vanAlbadaLimiter_symm`, `vanAlbadaLimiter_nonneg_of_nonneg`,
  `vanAlbadaLimiter_le_two`, `vanAlbadaLimiter_le_two_mul_of_nonneg`,
  `vanAlbadaLimiter_sweby_bounds`, `vanAlbadaLimiter_le_one_add_sqrt_two_div_two`,
  `vanAlbadaLimiter_one_add_sqrt_two`, `abs_vanAlbadaLimiter_le_one_add_sqrt_two_div_two`.
- Regularized symmetric slope form `NumericalAnalysis.FiniteVolume.vanAlbadaSlope`:
  `vanAlbadaSlope_apply`, `vanAlbadaSlope_comm`, `vanAlbadaSlope_neg`, `vanAlbadaSlope_self`,
  `vanAlbadaSlope_zero_left`, `vanAlbadaSlope_zero_right`, `vanAlbadaSlope_zero_eq_mul_limiter`,
  `vanAlbadaSlope_nonneg_of_nonneg`, `vanAlbadaSlope_nonpos_of_nonpos`,
  `abs_vanAlbadaSlope_le_max`, `abs_vanAlbadaSlope_zero_le_min`.
-/

public section

namespace NumericalAnalysis.FiniteVolume

/-- Ratio-form van Albada slope limiter `φ(r) = (r^2 + r) / (r^2 + 1)`. -/
noncomputable def vanAlbadaLimiter (r : ℝ) : ℝ :=
  (r ^ 2 + r) / (r ^ 2 + 1)

theorem vanAlbadaLimiter_apply (r : ℝ) :
    vanAlbadaLimiter r = (r ^ 2 + r) / (r ^ 2 + 1) := by
  unfold vanAlbadaLimiter
  rfl

@[simp]
theorem vanAlbadaLimiter_zero : vanAlbadaLimiter 0 = 0 := by
  rw [vanAlbadaLimiter_apply]
  norm_num

@[simp]
theorem vanAlbadaLimiter_one : vanAlbadaLimiter 1 = 1 := by
  rw [vanAlbadaLimiter_apply]
  norm_num

@[simp]
theorem vanAlbadaLimiter_neg_one : vanAlbadaLimiter (-1) = 0 := by
  rw [vanAlbadaLimiter_apply]
  norm_num

/-- Limiter symmetry `r * φ(1 / r) = φ(r)` for nonzero slope ratio `r`. -/
theorem vanAlbadaLimiter_symm {r : ℝ} (hr : r ≠ 0) :
    r * vanAlbadaLimiter (1 / r) = vanAlbadaLimiter r := by
  rw [vanAlbadaLimiter_apply, vanAlbadaLimiter_apply, one_div]
  have h1 : 0 < (r⁻¹) ^ 2 + 1 := by positivity
  have h2 : 0 < r ^ 2 + 1 := by positivity
  rw [mul_div_assoc', div_eq_div_iff h1.ne' h2.ne']
  have hinv : r * r⁻¹ = 1 := mul_inv_cancel₀ hr
  calc
    r * ((r⁻¹) ^ 2 + r⁻¹) * (r ^ 2 + 1)
        = (r * r⁻¹) * r⁻¹ * (r ^ 2 + 1) + (r * r⁻¹) * (r ^ 2 + 1) := by ring
    _ = r⁻¹ * (r ^ 2 + 1) + (r ^ 2 + 1) := by rw [hinv]; ring
    _ = r * (r * r⁻¹) + r⁻¹ + r ^ 2 + 1 := by ring
    _ = 1 + r⁻¹ + r ^ 2 + r := by rw [hinv]; ring
    _ = (r * r⁻¹) ^ 2 + (r * r⁻¹) * r⁻¹ + r ^ 2 + r := by rw [hinv]; ring
    _ = (r ^ 2 + r) * ((r⁻¹) ^ 2 + 1) := by ring

/-- Nonnegativity of `vanAlbadaLimiter` for `r ≥ 0`. -/
theorem vanAlbadaLimiter_nonneg_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ vanAlbadaLimiter r := by
  rw [vanAlbadaLimiter_apply]
  positivity

/-- Global upper bound `vanAlbadaLimiter r ≤ 2` for all `r : ℝ`. -/
theorem vanAlbadaLimiter_le_two (r : ℝ) :
    vanAlbadaLimiter r ≤ 2 := by
  rw [vanAlbadaLimiter_apply]
  have hdenom : 0 < r ^ 2 + 1 := by positivity
  rw [div_le_iff₀ hdenom]
  nlinarith [sq_nonneg (r - 1)]

/-- Upper bound `vanAlbadaLimiter r ≤ 2 * r` for `r ≥ 0`. -/
theorem vanAlbadaLimiter_le_two_mul_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    vanAlbadaLimiter r ≤ 2 * r := by
  rw [vanAlbadaLimiter_apply]
  have hdenom : 0 < r ^ 2 + 1 := by positivity
  rw [div_le_iff₀ hdenom]
  have hquad : 0 ≤ 2 * r ^ 2 - r + 1 := by nlinarith [sq_nonneg (2 * r - 1)]
  have hmul : 0 ≤ r * (2 * r ^ 2 - r + 1) := mul_nonneg hr hquad
  linarith

/-- Sweby TVD diagram membership: for `r ≥ 0`, `0 ≤ φ(r) ≤ min 2 (2 * r)`. -/
theorem vanAlbadaLimiter_sweby_bounds {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ vanAlbadaLimiter r ∧ vanAlbadaLimiter r ≤ min 2 (2 * r) :=
  ⟨vanAlbadaLimiter_nonneg_of_nonneg hr,
    le_min (vanAlbadaLimiter_le_two r) (vanAlbadaLimiter_le_two_mul_of_nonneg hr)⟩

/-- Sharp global upper bound `vanAlbadaLimiter r ≤ (1 + √2) / 2` for all `r : ℝ`. -/
theorem vanAlbadaLimiter_le_one_add_sqrt_two_div_two (r : ℝ) :
    vanAlbadaLimiter r ≤ (1 + Real.sqrt 2) / 2 := by
  rw [vanAlbadaLimiter_apply]
  have hdenom : 0 < r ^ 2 + 1 := by positivity
  rw [div_le_iff₀ hdenom]
  set s : ℝ := Real.sqrt 2
  have hs_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdiff : ((1 + s) / 2) * (r ^ 2 + 1) - (r ^ 2 + r) =
      ((s - 1) / 2) * (r - (s + 1)) ^ 2 := by
    calc
      ((1 + s) / 2) * (r ^ 2 + 1) - (r ^ 2 + r)
          = ((s - 1) * r ^ 2 - 2 * r + (s + 1)) / 2 := by ring
      _ = ((s - 1) * r ^ 2 - 2 * (s ^ 2 - 1) * r + (s ^ 2 - 1) * (s + 1)) / 2 := by
        rw [hs_sq]; ring
      _ = ((s - 1) / 2) * (r - (s + 1)) ^ 2 := by ring
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_gt : 1 < s := by nlinarith
  have hnonneg : 0 ≤ ((s - 1) / 2) * (r - (s + 1)) ^ 2 := by positivity
  linarith

/-- Sharpness of the global upper bound: `vanAlbadaLimiter (1 + √2) = (1 + √2) / 2`. -/
theorem vanAlbadaLimiter_one_add_sqrt_two :
    vanAlbadaLimiter (1 + Real.sqrt 2) = (1 + Real.sqrt 2) / 2 := by
  rw [vanAlbadaLimiter_apply]
  set s : ℝ := Real.sqrt 2
  have hs_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdenom : 0 < (1 + s) ^ 2 + 1 := by positivity
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  rw [div_eq_div_iff hdenom.ne' h2ne]
  have h1 : ((1 + s) ^ 2 + (1 + s)) * 2 = 6 * s + 8 := by
    calc
      ((1 + s) ^ 2 + (1 + s)) * 2 = 2 * s ^ 2 + 6 * s + 4 := by ring
      _ = 2 * 2 + 6 * s + 4 := by rw [hs_sq]
      _ = 6 * s + 8 := by ring
  have h2 : (1 + s) * ((1 + s) ^ 2 + 1) = 6 * s + 8 := by
    calc
      (1 + s) * ((1 + s) ^ 2 + 1) = (s + 3) * s ^ 2 + 4 * s + 2 := by ring
      _ = (s + 3) * 2 + 4 * s + 2 := by rw [hs_sq]
      _ = 6 * s + 8 := by ring
  exact h1.trans h2.symm

/-- Global magnitude bound `|vanAlbadaLimiter r| ≤ (1 + √2) / 2` for all `r : ℝ`. -/
theorem abs_vanAlbadaLimiter_le_one_add_sqrt_two_div_two (r : ℝ) :
    |vanAlbadaLimiter r| ≤ (1 + Real.sqrt 2) / 2 := by
  refine abs_le.mpr ⟨?_, vanAlbadaLimiter_le_one_add_sqrt_two_div_two r⟩
  rw [vanAlbadaLimiter_apply]
  have hdenom : 0 < r ^ 2 + 1 := by positivity
  rw [le_div_iff₀ hdenom]
  set s : ℝ := Real.sqrt 2
  have hs_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hpoly : 0 ≤ (s + 3) * r ^ 2 + 2 * r + (s + 1) := by
    have hmul : (s + 3) * ((s + 3) * r ^ 2 + 2 * r + (s + 1)) =
        ((s + 3) * r + 1) ^ 2 + (s ^ 2 + 4 * s + 2) := by ring
    have hpos : 0 ≤ (s + 3) * ((s + 3) * r ^ 2 + 2 * r + (s + 1)) := by
      rw [hmul]
      positivity
    nlinarith
  have hsum : ((1 + s) / 2) * (r ^ 2 + 1) + (r ^ 2 + r) =
      ((s + 3) * r ^ 2 + 2 * r + (s + 1)) / 2 := by ring
  linarith

/-- Regularized two-argument symmetric van Albada slope limiter with regularization `ε`.
At `(ε, a, b) = (0, 0, 0)`, this evaluates to `0` by Lean's `0 / 0 = 0` convention. -/
noncomputable def vanAlbadaSlope (ε a b : ℝ) : ℝ :=
  ((a ^ 2 + ε ^ 2) * b + (b ^ 2 + ε ^ 2) * a) / (a ^ 2 + b ^ 2 + 2 * ε ^ 2)

theorem vanAlbadaSlope_apply (ε a b : ℝ) :
    vanAlbadaSlope ε a b =
      ((a ^ 2 + ε ^ 2) * b + (b ^ 2 + ε ^ 2) * a) / (a ^ 2 + b ^ 2 + 2 * ε ^ 2) := by
  unfold vanAlbadaSlope
  rfl

/-- Symmetry of `vanAlbadaSlope` in its two slope arguments. -/
theorem vanAlbadaSlope_comm (ε a b : ℝ) :
    vanAlbadaSlope ε a b = vanAlbadaSlope ε b a := by
  rw [vanAlbadaSlope_apply, vanAlbadaSlope_apply]
  ring

/-- Oddness of `vanAlbadaSlope` under simultaneous sign flip of both slope arguments. -/
theorem vanAlbadaSlope_neg (ε a b : ℝ) :
    vanAlbadaSlope ε (-a) (-b) = -vanAlbadaSlope ε a b := by
  rw [vanAlbadaSlope_apply, vanAlbadaSlope_apply]
  ring

/-- Diagonal consistency `vanAlbadaSlope ε a a = a` for all `ε, a : ℝ`. -/
@[simp]
theorem vanAlbadaSlope_self (ε a : ℝ) : vanAlbadaSlope ε a a = a := by
  rw [vanAlbadaSlope_apply]
  rcases eq_or_ne (a ^ 2 + ε ^ 2) 0 with h | h
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg ε]
    have hε : ε = 0 := by nlinarith [sq_nonneg a, sq_nonneg ε]
    simp [ha, hε]
  · have hdenom : a ^ 2 + a ^ 2 + 2 * ε ^ 2 ≠ 0 := by
      rw [show a ^ 2 + a ^ 2 + 2 * ε ^ 2 = 2 * (a ^ 2 + ε ^ 2) by ring]
      exact mul_ne_zero (by norm_num) h
    rw [div_eq_iff hdenom]
    ring

/-- Left boundary zero for the unregularized two-argument van Albada limiter. -/
@[simp]
theorem vanAlbadaSlope_zero_left (a : ℝ) : vanAlbadaSlope 0 0 a = 0 := by
  rw [vanAlbadaSlope_apply]
  ring

/-- Right boundary zero for the unregularized two-argument van Albada limiter. -/
@[simp]
theorem vanAlbadaSlope_zero_right (a : ℝ) : vanAlbadaSlope 0 a 0 = 0 := by
  rw [vanAlbadaSlope_apply]
  ring

/-- Compatibility between the unregularized two-argument form and the ratio form when `b ≠ 0`. -/
theorem vanAlbadaSlope_zero_eq_mul_limiter {a b : ℝ} (hb : b ≠ 0) :
    vanAlbadaSlope 0 a b = b * vanAlbadaLimiter (a / b) := by
  rw [vanAlbadaSlope_apply, vanAlbadaLimiter_apply]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero]
  have h1 : 0 < a ^ 2 + b ^ 2 := by positivity
  have h2 : 0 < (a / b) ^ 2 + 1 := by positivity
  rw [mul_div_assoc', div_eq_div_iff h1.ne' h2.ne']
  have hb1 : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
  have hb2 : b ^ 2 * (b⁻¹) ^ 2 = 1 := by rw [← mul_pow, hb1, one_pow]
  calc
    (a ^ 2 * b + b ^ 2 * a) * ((a / b) ^ 2 + 1)
        = a ^ 4 * (b * b⁻¹) * b⁻¹ + a ^ 2 * b + a ^ 3 * (b ^ 2 * (b⁻¹) ^ 2) + b ^ 2 * a := by
          rw [div_eq_mul_inv]; ring
    _ = a ^ 4 * b⁻¹ + a ^ 2 * b + a ^ 3 + b ^ 2 * a := by rw [hb1, hb2]; ring
    _ = a ^ 4 * (b * b⁻¹) * b⁻¹ + a ^ 2 * (b ^ 2 * (b⁻¹) ^ 2) * b +
          a ^ 3 * (b * b⁻¹) + a * (b * b⁻¹) * b ^ 2 := by rw [hb1, hb2]; ring
    _ = b * ((a / b) ^ 2 + a / b) * (a ^ 2 + b ^ 2) := by
          rw [div_eq_mul_inv]; ring

/-- Nonnegativity of `vanAlbadaSlope` when both slope arguments are nonnegative. -/
theorem vanAlbadaSlope_nonneg_of_nonneg {ε a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ vanAlbadaSlope ε a b := by
  rw [vanAlbadaSlope_apply]
  positivity

/-- Nonpositivity of `vanAlbadaSlope` when both slope arguments are nonpositive. -/
theorem vanAlbadaSlope_nonpos_of_nonpos {ε a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    vanAlbadaSlope ε a b ≤ 0 := by
  have h : 0 ≤ vanAlbadaSlope ε (-a) (-b) :=
    vanAlbadaSlope_nonneg_of_nonneg (neg_nonneg.mpr ha) (neg_nonneg.mpr hb)
  rw [vanAlbadaSlope_neg] at h
  linarith

/-- Convex-averaging bound `|vanAlbadaSlope ε a b| ≤ max |a| |b|`. -/
theorem abs_vanAlbadaSlope_le_max (ε a b : ℝ) :
    |vanAlbadaSlope ε a b| ≤ max |a| |b| := by
  rw [vanAlbadaSlope_apply]
  set D : ℝ := a ^ 2 + b ^ 2 + 2 * ε ^ 2
  rcases eq_or_lt_of_le (by positivity : 0 ≤ D) with hD | hD
  · simp [← hD]
  · rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
    set M : ℝ := max |a| |b|
    have haM : |a| ≤ M := le_max_left _ _
    have hbM : |b| ≤ M := le_max_right _ _
    have ha2 : 0 ≤ a ^ 2 + ε ^ 2 := by positivity
    have hb2 : 0 ≤ b ^ 2 + ε ^ 2 := by positivity
    calc
      |(a ^ 2 + ε ^ 2) * b + (b ^ 2 + ε ^ 2) * a|
          ≤ |(a ^ 2 + ε ^ 2) * b| + |(b ^ 2 + ε ^ 2) * a| := abs_add_le _ _
      _ = (a ^ 2 + ε ^ 2) * |b| + (b ^ 2 + ε ^ 2) * |a| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha2, abs_of_nonneg hb2]
      _ ≤ (a ^ 2 + ε ^ 2) * M + (b ^ 2 + ε ^ 2) * M := by
          gcongr
      _ = M * D := by ring

/-- Sharp TVD contraction bound `|vanAlbadaSlope 0 a b| ≤ ((1 + √2) / 2) * min |a| |b|`. -/
theorem abs_vanAlbadaSlope_zero_le_min (a b : ℝ) :
    |vanAlbadaSlope 0 a b| ≤ ((1 + Real.sqrt 2) / 2) * min |a| |b| := by
  have h1 : |vanAlbadaSlope 0 a b| ≤ ((1 + Real.sqrt 2) / 2) * |b| := by
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · rw [vanAlbadaSlope_zero_eq_mul_limiter hb, abs_mul, mul_comm |b|]
      exact mul_le_mul_of_nonneg_right
        (abs_vanAlbadaLimiter_le_one_add_sqrt_two_div_two (a / b)) (abs_nonneg b)
  have h2 : |vanAlbadaSlope 0 a b| ≤ ((1 + Real.sqrt 2) / 2) * |a| := by
    rw [vanAlbadaSlope_comm]
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · rw [vanAlbadaSlope_zero_eq_mul_limiter ha, abs_mul, mul_comm |a|]
      exact mul_le_mul_of_nonneg_right
        (abs_vanAlbadaLimiter_le_one_add_sqrt_two_div_two (b / a)) (abs_nonneg a)
  rcases le_total |a| |b| with hle | hle
  · rwa [min_eq_left hle]
  · rwa [min_eq_right hle]

end NumericalAnalysis.FiniteVolume
