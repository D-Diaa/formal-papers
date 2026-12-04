module

public import PaperLib.NumberTheory.DiophantineApproximation.BakerWustholz

import PaperLib.Meta.Megatheorem
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Kiss's Unit-Circle Distance Bound from Linear Forms in Logarithms

This module deduces Kiss's quantitative lower bound on the distance $\|1 - \omega^d\|$ between $1$
and positive integer powers $\omega^d$ ($d \ge 1$) of a non-torsion complex algebraic number
$\omega$ on the unit circle ($\|\omega\| = 1$) directly from the Baker–Wüstholz lower bound for
linear forms in principal complex logarithms (`NumberField.bakerWustholz_linearForm_log`) on the
number field $K = \mathbb{Q}(\omega)$ with embedding $\sigma : K \hookrightarrow \mathbb{C}$, pairs
it with the unconditional (under standard Lean axioms) constant bound inside the open unit disk
$\|z\| < 1$ and
Jordan's chord inequality with nearest-period argument reduction, and establishes the unified
logarithmic dichotomy for algebraic quotients $\eta / \zeta$ satisfying $\|\eta\| \le \|\zeta\|$.

## Main declarations

- `Complex.subunitLogConst`, `Complex.subunitLogConst_pos`, `Complex.subunitLogConst_mono`,
  `Complex.abs_log_norm_one_sub_pow_le_subunitLogConst`: proved under standard Lean axioms,
  explicit constant
  $C_{\mathrm{sub}}(z) = \max\bigl(|\log(1 - \|z\|)|, \log 2\bigr) > 0$, its invariance and
  monotonicity API, and the unconditional bound $|\log \|1 - z^d\|| \le C_{\mathrm{sub}}(z)$ for
  $\|z\| < 1$ and $d \ge 1$.
- `Real.two_div_pi_mul_abs_le_norm_one_sub_exp`, `Real.norm_one_sub_exp_le_two`,
  `Complex.reducedPowerPeriod`, `Complex.reducedPowerAngle`,
  `Complex.abs_reducedPowerAngle_le_pi_div_two_mul_norm`: proved under standard Lean axioms,
  Jordan chord inequality
  $\frac{2}{\pi} |\varphi| \le \|1 - e^{i \varphi}\| \le 2$ for $|\varphi| \le \pi$ and
  nearest-period reduction $\varphi_d = d \arg(\omega) - 2 \pi k_d \in [-\pi, \pi]$ satisfying
  $e^{i \varphi_d} = \omega^d$, $|-2 k_d| \le d + 1$, and
  $|\varphi_d| \le \frac{\pi}{2} \|1 - \omega^d\|$.
- `Complex.unitCircleLogConst`, `Complex.one_lt_unitCircleLogConst`,
  `Complex.unitCircleLogConst_le_of_embedding`,
  `Complex.exists_unitCircle_isAlgebraic_not_rootOfUnity`: proved under standard Lean axioms,
  explicit Baker–Wüstholz
  unit-circle exponent $C_{\mathrm{unit}}(\omega) > 1$ over $K = \mathbb{Q}(\omega)$, its
  field-extension monotonicity, and the non-vacuity witness $\omega = (3 + 4 i) / 5$.
- `Complex.rpow_neg_le_norm_one_sub_pow`, `Complex.abs_log_norm_one_sub_pow_le`,
  `Complex.exists_rpow_neg_le_norm_one_sub_pow`,
  `Complex.exists_abs_log_norm_one_sub_pow_le`: `@[megatheorem_corollary]` Kiss unit-circle bounds
  $(d + 1)^{-C_{\mathrm{unit}}(\omega)} \le \|1 - \omega^d\|$ and
  $|\log \|1 - \omega^d\|| \le C_{\mathrm{unit}}(\omega) \log(d + 1)$ deduced from
  `NumberField.bakerWustholz_linearForm_log`.
- `Complex.exists_abs_log_norm_one_sub_div_pow_le_of_lt`,
  `Complex.exists_abs_log_norm_one_sub_div_pow_le_mul_log_of_lt`,
  `Complex.exists_abs_log_norm_one_sub_div_pow_le`,
  `Complex.exists_rpow_neg_le_norm_one_sub_div_pow`: unconditional (under standard Lean axioms)
  constant and
  $\log(d + 1)$ bounds for strictly dominant quotients $\|\eta\| < \|\zeta\|$, together with the
  unified `@[megatheorem_corollary]` logarithmic and power-law dichotomy for
  $\|\eta\| \le \|\zeta\|$.
-/

public section

/-! ### Subunit-Modulus Distance and Logarithmic Bounds (under standard Lean axioms) -/

namespace Complex

/-- For every $z \in \mathbb{C}$ with $\|z\| < 1$ and every integer $d \ge 1$, one has
$1 - \|z\| \le \|1 - z^d\|$. -/
theorem one_sub_norm_le_norm_one_sub_pow {z : ℂ} (hz : ‖z‖ < 1) {d : ℕ} (hd : 1 ≤ d) :
    1 - ‖z‖ ≤ ‖1 - z ^ d‖ := by
  have hpow : ‖z‖ ^ d ≤ ‖z‖ := pow_le_of_le_one (norm_nonneg z) hz.le (by omega)
  have htri : (1 : ℝ) - ‖z ^ d‖ ≤ ‖(1 : ℂ) - z ^ d‖ := by
    simpa using norm_sub_norm_le (1 : ℂ) (z ^ d)
  rw [norm_pow] at htri
  linarith

/-- For every $z \in \mathbb{C}$ with $\|z\| < 1$ and every integer $d \ge 1$, one has
$\|1 - z^d\| < 2$. -/
theorem norm_one_sub_pow_lt_two {z : ℂ} (hz : ‖z‖ < 1) {d : ℕ} (hd : 1 ≤ d) :
    ‖1 - z ^ d‖ < 2 := by
  have hpow : ‖z‖ ^ d < 1 := pow_lt_one₀ (norm_nonneg z) hz (by omega)
  have htri : ‖(1 : ℂ) - z ^ d‖ ≤ 1 + ‖z ^ d‖ := by
    simpa using norm_sub_le (1 : ℂ) (z ^ d)
  rw [norm_pow] at htri
  linarith

/-- For every $z \in \mathbb{C}$ with $\|z\| < 1$ and every integer $d \ge 1$, one has
$1 - z^d \ne 0$. -/
theorem one_sub_pow_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) {d : ℕ} (hd : 1 ≤ d) :
    1 - z ^ d ≠ 0 :=
  norm_pos_iff.mp ((sub_pos.mpr hz).trans_le (one_sub_norm_le_norm_one_sub_pow hz hd))

/-- Explicit uniform logarithmic bound
$C_{\mathrm{sub}}(z) = \max\bigl(|\log(1 - \|z\|)|, \log 2\bigr)$ for powers inside the open unit
disk $\|z\| < 1$. -/
noncomputable def subunitLogConst (z : ℂ) : ℝ :=
  max |Real.log (1 - ‖z‖)| (Real.log 2)

/-- Explicit defining formula for `Complex.subunitLogConst`. -/
theorem subunitLogConst_def (z : ℂ) :
    subunitLogConst z = max |Real.log (1 - ‖z‖)| (Real.log 2) :=
  (rfl)

/-- At the origin, `Complex.subunitLogConst 0` equals $\log 2$. -/
@[simp, grind =]
theorem subunitLogConst_zero :
    subunitLogConst 0 = Real.log 2 := by
  rw [subunitLogConst_def, norm_zero, sub_zero, Real.log_one, abs_zero,
    max_eq_right (Real.log_pos one_lt_two).le]

/-- Negation invariance $C_{\mathrm{sub}}(-z) = C_{\mathrm{sub}}(z)$. -/
@[simp, grind =]
theorem subunitLogConst_neg (z : ℂ) :
    subunitLogConst (-z) = subunitLogConst z := by
  rw [subunitLogConst_def, subunitLogConst_def, norm_neg]

/-- Complex-conjugation invariance $C_{\mathrm{sub}}(\overline{z}) = C_{\mathrm{sub}}(z)$. -/
@[simp, grind =]
theorem subunitLogConst_conj (z : ℂ) :
    subunitLogConst (starRingEnd ℂ z) = subunitLogConst z := by
  rw [subunitLogConst_def, subunitLogConst_def, norm_conj]

/-- Rotation invariance $C_{\mathrm{sub}}(u z) = C_{\mathrm{sub}}(z)$ for any unit-modulus
$u \in \mathbb{C}$. -/
theorem subunitLogConst_mul_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    subunitLogConst (u * z) = subunitLogConst z := by
  rw [subunitLogConst_def, subunitLogConst_def, norm_mul, hu, one_mul]

/-- Lower bound $\log 2 \le C_{\mathrm{sub}}(z)$ for every $z \in \mathbb{C}$. -/
theorem log_two_le_subunitLogConst (z : ℂ) :
    Real.log 2 ≤ subunitLogConst z :=
  le_max_right _ _

/-- Lower bound $|\log(1 - \|z\|)| \le C_{\mathrm{sub}}(z)$ for every $z \in \mathbb{C}$. -/
theorem abs_log_one_sub_norm_le_subunitLogConst (z : ℂ) :
    |Real.log (1 - ‖z‖)| ≤ subunitLogConst z :=
  le_max_left _ _

/-- Strict positivity $0 < C_{\mathrm{sub}}(z)$ for every $z \in \mathbb{C}$. -/
theorem subunitLogConst_pos (z : ℂ) :
    0 < subunitLogConst z :=
  (Real.log_pos one_lt_two).trans_le (log_two_le_subunitLogConst z)

/-- Nonnegativity $0 \le C_{\mathrm{sub}}(z)$ for every $z \in \mathbb{C}$. -/
theorem subunitLogConst_nonneg (z : ℂ) :
    0 ≤ subunitLogConst z :=
  (subunitLogConst_pos z).le

/-- Radial monotonicity of `Complex.subunitLogConst` on the open unit disk: if
$\|z_1\| \le \|z_2\| < 1$, then $C_{\mathrm{sub}}(z_1) \le C_{\mathrm{sub}}(z_2)$. -/
theorem subunitLogConst_mono {z₁ z₂ : ℂ} (h12 : ‖z₁‖ ≤ ‖z₂‖) (h2 : ‖z₂‖ < 1) :
    subunitLogConst z₁ ≤ subunitLogConst z₂ := by
  rw [subunitLogConst_def, subunitLogConst_def]
  refine max_le_max ?_ le_rfl
  have hpos₂ : 0 < 1 - ‖z₂‖ := sub_pos.mpr h2
  have hle : 1 - ‖z₂‖ ≤ 1 - ‖z₁‖ := by linarith
  have hlog_le : Real.log (1 - ‖z₂‖) ≤ Real.log (1 - ‖z₁‖) := Real.log_le_log hpos₂ hle
  have hlog₁_nonpos : Real.log (1 - ‖z₁‖) ≤ 0 :=
    Real.log_nonpos (hpos₂.le.trans hle) (by linarith [norm_nonneg z₁])
  have hlog₂_nonpos : Real.log (1 - ‖z₂‖) ≤ 0 := hlog_le.trans hlog₁_nonpos
  rw [abs_of_nonpos hlog₁_nonpos, abs_of_nonpos hlog₂_nonpos]
  linarith

/-- For every $z \in \mathbb{C}$ with $\|z\| < 1$ and every integer $d \ge 1$,
$|\log \|1 - z^d\|| \le C_{\mathrm{sub}}(z)$. -/
theorem abs_log_norm_one_sub_pow_le_subunitLogConst {z : ℂ} (hz : ‖z‖ < 1) {d : ℕ}
    (hd : 1 ≤ d) :
    |Real.log ‖1 - z ^ d‖| ≤ subunitLogConst z := by
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz
  have hlb := one_sub_norm_le_norm_one_sub_pow hz hd
  have hub := (norm_one_sub_pow_lt_two hz hd).le
  have hnorm_pos : 0 < ‖1 - z ^ d‖ := h1z_pos.trans_le hlb
  have hlog_lb : -subunitLogConst z ≤ Real.log ‖1 - z ^ d‖ := by
    calc -subunitLogConst z
        ≤ -|Real.log (1 - ‖z‖)| := neg_le_neg (abs_log_one_sub_norm_le_subunitLogConst z)
      _ ≤ Real.log (1 - ‖z‖) := neg_abs_le _
      _ ≤ Real.log ‖1 - z ^ d‖ := Real.log_le_log h1z_pos hlb
  have hlog_ub : Real.log ‖1 - z ^ d‖ ≤ subunitLogConst z :=
    (Real.log_le_log hnorm_pos hub).trans (log_two_le_subunitLogConst z)
  exact abs_le.mpr ⟨hlog_lb, hlog_ub⟩

/-- Unconditional uniform logarithmic bound inside the open unit disk: for every $z \in \mathbb{C}$
with $\|z\| < 1$, there exists $C > 0$ such that $|\log \|1 - z^d\|| \le C$ for every integer
$d \ge 1$. -/
theorem exists_abs_log_norm_one_sub_pow_le_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → |Real.log ‖1 - z ^ d‖| ≤ C :=
  ⟨subunitLogConst z, subunitLogConst_pos z,
    fun _ hd ↦ abs_log_norm_one_sub_pow_le_subunitLogConst hz hd⟩

/-- Unconditional $\log(d + 1)$-scaled bound inside the open unit disk: for every
$z \in \mathbb{C}$ with $\|z\| < 1$, there exists $C > 0$ such that
$|\log \|1 - z^d\|| \le C \log(d + 1)$ for every integer $d \ge 1$. -/
theorem exists_abs_log_norm_one_sub_pow_le_mul_log_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
      |Real.log ‖1 - z ^ d‖| ≤ C * Real.log ((d : ℝ) + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨subunitLogConst z / Real.log 2, div_pos (subunitLogConst_pos z) hlog2, fun d hd ↦ ?_⟩
  have hlog_ge : Real.log 2 ≤ Real.log ((d : ℝ) + 1) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast Nat.succ_le_succ hd)
  calc |Real.log ‖1 - z ^ d‖|
      ≤ subunitLogConst z := abs_log_norm_one_sub_pow_le_subunitLogConst hz hd
    _ = (subunitLogConst z / Real.log 2) * Real.log 2 := (div_mul_cancel₀ _ hlog2.ne').symm
    _ ≤ (subunitLogConst z / Real.log 2) * Real.log ((d : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hlog_ge (div_pos (subunitLogConst_pos z) hlog2).le

end Complex

/-! ### Jordan's Chord Inequality and Nearest-Period Argument Reduction (in Lean with standard
axioms) -/

namespace Real

/-- Jordan's chord inequality on $[-\pi, \pi]$: for every real angle $\varphi \in \mathbb{R}$ with
$|\varphi| \le \pi$, one has
$\frac{2}{\pi} |\varphi| \le \|1 - \exp(i \varphi)\|$. -/
theorem two_div_pi_mul_abs_le_norm_one_sub_exp {φ : ℝ} (hφ : |φ| ≤ Real.pi) :
    2 / Real.pi * |φ| ≤ ‖1 - Complex.exp ((φ : ℂ) * Complex.I)‖ := by
  have hnorm : ‖1 - Complex.exp ((φ : ℂ) * Complex.I)‖ = 2 * |Real.sin (φ / 2)| := by
    rw [norm_sub_rev, mul_comm (φ : ℂ) Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
      Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
  have hjord : 2 / Real.pi * (|φ| / 2) ≤ Real.sin (|φ| / 2) :=
    Real.mul_le_sin (div_nonneg (abs_nonneg φ) zero_le_two) (by linarith)
  have hsin : Real.sin (|φ| / 2) ≤ |Real.sin (φ / 2)| := by
    rcases le_total 0 φ with h0 | h0
    · rw [abs_of_nonneg h0]
      exact le_abs_self _
    · rw [abs_of_nonpos h0, neg_div, Real.sin_neg, ← abs_neg]
      exact le_abs_self _
  rw [hnorm]
  linarith

/-- Upper bound $\|1 - \exp(i \varphi)\| \le 2$ for every real angle $\varphi \in \mathbb{R}$. -/
theorem norm_one_sub_exp_le_two (φ : ℝ) :
    ‖1 - Complex.exp ((φ : ℂ) * Complex.I)‖ ≤ 2 := by
  have htri : ‖(1 : ℂ) - Complex.exp ((φ : ℂ) * Complex.I)‖ ≤
      ‖(1 : ℂ)‖ + ‖Complex.exp ((φ : ℂ) * Complex.I)‖ := norm_sub_le _ _
  rw [norm_one, Complex.norm_exp_ofReal_mul_I] at htri
  linarith

end Real

namespace Complex

/-- Nearest-integer $2\pi$-period count
$k_d = \mathrm{round}\bigl(\frac{d \arg(\omega)}{2 \pi}\bigr) \in \mathbb{Z}$ reducing
$d \arg(\omega)$ into $[-\pi, \pi]$. -/
noncomputable def reducedPowerPeriod (ω : ℂ) (d : ℕ) : ℤ :=
  round ((d : ℝ) * ω.arg / (2 * Real.pi))

/-- Explicit defining formula for `Complex.reducedPowerPeriod`. -/
theorem reducedPowerPeriod_def (ω : ℂ) (d : ℕ) :
    reducedPowerPeriod ω d = round ((d : ℝ) * ω.arg / (2 * Real.pi)) :=
  (rfl)

/-- At exponent $d = 0$, the reduced period count vanishes. -/
@[simp, grind =]
theorem reducedPowerPeriod_zero (ω : ℂ) :
    reducedPowerPeriod ω 0 = 0 := by
  simp [reducedPowerPeriod_def]

/-- At $\omega = 0$, the reduced period count vanishes for every $d \in \mathbb{N}$. -/
@[simp, grind =]
theorem reducedPowerPeriod_zero_left (d : ℕ) :
    reducedPowerPeriod 0 d = 0 := by
  simp [reducedPowerPeriod_def]

/-- At $\omega = 1$, the reduced period count vanishes for every $d \in \mathbb{N}$. -/
@[simp, grind =]
theorem reducedPowerPeriod_one_left (d : ℕ) :
    reducedPowerPeriod 1 d = 0 := by
  simp [reducedPowerPeriod_def]

/-- Reduced principal angle $\varphi_d = d \arg(\omega) - 2 \pi k_d \in [-\pi, \pi]$ associated
to $\omega^d$. -/
noncomputable def reducedPowerAngle (ω : ℂ) (d : ℕ) : ℝ :=
  (d : ℝ) * ω.arg - 2 * Real.pi * (reducedPowerPeriod ω d : ℝ)

/-- Explicit defining formula for `Complex.reducedPowerAngle`. -/
theorem reducedPowerAngle_def (ω : ℂ) (d : ℕ) :
    reducedPowerAngle ω d = (d : ℝ) * ω.arg - 2 * Real.pi * (reducedPowerPeriod ω d : ℝ) :=
  (rfl)

/-- At exponent $d = 0$, the reduced principal angle vanishes. -/
@[simp, grind =]
theorem reducedPowerAngle_zero (ω : ℂ) :
    reducedPowerAngle ω 0 = 0 := by
  simp [reducedPowerAngle_def]

/-- At $\omega = 0$, the reduced principal angle vanishes for every $d \in \mathbb{N}$. -/
@[simp, grind =]
theorem reducedPowerAngle_zero_left (d : ℕ) :
    reducedPowerAngle 0 d = 0 := by
  simp [reducedPowerAngle_def]

/-- At $\omega = 1$, the reduced principal angle vanishes for every $d \in \mathbb{N}$. -/
@[simp, grind =]
theorem reducedPowerAngle_one_left (d : ℕ) :
    reducedPowerAngle 1 d = 0 := by
  simp [reducedPowerAngle_def]

/-- For every $\omega \in \mathbb{C}$ and $d \in \mathbb{N}$, the reduced angle $\varphi_d$ lies
in $[-\pi, \pi]$. -/
theorem abs_reducedPowerAngle_le_pi (ω : ℂ) (d : ℕ) :
    |reducedPowerAngle ω d| ≤ Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by linarith
  have hround : |(d : ℝ) * ω.arg / (2 * Real.pi) - (reducedPowerPeriod ω d : ℝ)| ≤ 1 / 2 := by
    rw [reducedPowerPeriod_def]
    exact abs_sub_round _
  have heq : reducedPowerAngle ω d =
      2 * Real.pi * ((d : ℝ) * ω.arg / (2 * Real.pi) - (reducedPowerPeriod ω d : ℝ)) := by
    rw [reducedPowerAngle_def]
    field_simp [hpi.ne']
  rw [heq, abs_mul, abs_of_pos h2pi]
  nlinarith

/-- For every $\omega \in \mathbb{C}$ on the unit circle ($\|\omega\| = 1$) and every
$d \in \mathbb{N}$, $\exp(i \varphi_d) = \omega^d$. -/
theorem exp_reducedPowerAngle_mul_I {ω : ℂ} (hnorm : ‖ω‖ = 1) (d : ℕ) :
    Complex.exp ((reducedPowerAngle ω d : ℂ) * Complex.I) = ω ^ d := by
  have hω : Complex.exp ((ω.arg : ℂ) * Complex.I) = ω := by
    simpa [hnorm] using Complex.norm_mul_exp_arg_mul_I ω
  have hsplit : (reducedPowerAngle ω d : ℂ) * Complex.I =
      (d : ℕ) * ((ω.arg : ℂ) * Complex.I) -
        (reducedPowerPeriod ω d : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [reducedPowerAngle_def]
    push_cast
    ring
  rw [hsplit, Complex.exp_sub, Complex.exp_nat_mul, hω, Complex.exp_int_mul_two_pi_mul_I, div_one]

/-- Coefficient bound $|-2 k_d| \le d + 1$ on the period multiplier $-2 k_d$ for every
$\omega \in \mathbb{C}$ and $d \in \mathbb{N}$. -/
theorem natAbs_neg_two_mul_reducedPowerPeriod_le (ω : ℂ) (d : ℕ) :
    (-2 * reducedPowerPeriod ω d).natAbs ≤ d + 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by linarith
  have hθ_le : |ω.arg| ≤ Real.pi := Complex.abs_arg_le_pi ω
  have hφ_le : |reducedPowerAngle ω d| ≤ Real.pi := abs_reducedPowerAngle_le_pi ω d
  have htri : |2 * Real.pi * (reducedPowerPeriod ω d : ℝ)| ≤
      |(d : ℝ) * ω.arg| + |reducedPowerAngle ω d| := by
    have hsub : 2 * Real.pi * (reducedPowerPeriod ω d : ℝ) =
        (d : ℝ) * ω.arg - reducedPowerAngle ω d := by
      rw [reducedPowerAngle_def]
      ring
    rw [hsub]
    exact abs_sub _ _
  have hlhs : |2 * Real.pi * (reducedPowerPeriod ω d : ℝ)| =
      2 * Real.pi * |(reducedPowerPeriod ω d : ℝ)| := by
    rw [abs_mul, abs_of_pos h2pi]
  have hrhs : |(d : ℝ) * ω.arg| = (d : ℝ) * |ω.arg| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
  rw [hlhs, hrhs] at htri
  have hdθ : (d : ℝ) * |ω.arg| ≤ (d : ℝ) * Real.pi :=
    mul_le_mul_of_nonneg_left hθ_le (Nat.cast_nonneg d)
  have hmul : (2 * |(reducedPowerPeriod ω d : ℝ)|) * Real.pi ≤ ((d : ℝ) + 1) * Real.pi := by
    nlinarith
  have hreal : |((-2 * reducedPowerPeriod ω d : ℤ) : ℝ)| ≤ (d : ℝ) + 1 := by
    have hle := le_of_mul_le_mul_right hmul hpi
    push_cast
    rw [abs_mul, abs_neg, abs_of_pos zero_lt_two]
    exact hle
  have hcast : (((-2 * reducedPowerPeriod ω d).natAbs : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by
    simpa using hreal
  exact Nat.cast_le.mp hcast

/-- Whenever $\|\omega\| = 1$ and $\omega^d \ne 1$, the reduced angle $\varphi_d$ is nonzero. -/
theorem reducedPowerAngle_ne_zero {ω : ℂ} (hnorm : ‖ω‖ = 1) {d : ℕ} (hpow : ω ^ d ≠ 1) :
    reducedPowerAngle ω d ≠ 0 := by
  intro hzero
  apply hpow
  rw [← exp_reducedPowerAngle_mul_I hnorm d, hzero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero]

/-- Whenever $\|\omega\| = 1$, the reduced angle satisfies
$|\varphi_d| \le \frac{\pi}{2} \|1 - \omega^d\|$. -/
theorem abs_reducedPowerAngle_le_pi_div_two_mul_norm {ω : ℂ} (hnorm : ‖ω‖ = 1) (d : ℕ) :
    |reducedPowerAngle ω d| ≤ Real.pi / 2 * ‖1 - ω ^ d‖ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hjord := Real.two_div_pi_mul_abs_le_norm_one_sub_exp (abs_reducedPowerAngle_le_pi ω d)
  rw [exp_reducedPowerAngle_mul_I hnorm d] at hjord
  have hmul := mul_le_mul_of_nonneg_left hjord (div_nonneg hpi.le zero_le_two)
  have hcancel : Real.pi / 2 * (2 / Real.pi * |reducedPowerAngle ω d|) =
      |reducedPowerAngle ω d| := by
    field_simp [hpi.ne']
  rwa [hcancel] at hmul

/-- On the unit circle ($\|\omega\| = 1$), the principal complex logarithm is purely imaginary:
$\log \omega = i \arg(\omega)$. -/
theorem log_eq_arg_mul_I_of_norm_eq_one {ω : ℂ} (hnorm : ‖ω‖ = 1) :
    Complex.log ω = (ω.arg : ℂ) * Complex.I := by
  rw [Complex.log, hnorm, Real.log_one, Complex.ofReal_zero, zero_add]

/-! ### Explicit Unit-Circle Exponent Constant and Non-Vacuity Witness (in Lean with standard
axioms) -/

/-- Explicit Baker–Wüstholz unit-circle exponent $C_{\mathrm{unit}}(\omega) > 1$ for a complex
algebraic number $\omega$, defined over the number field $K = \mathbb{Q}(\omega)$ with its
canonical complex embedding $\sigma : K \hookrightarrow \mathbb{C}$ by
\[
  C_{\mathrm{unit}}(\omega)
  = 2 C_{\mathrm{BW}}(2, [K : \mathbb{Q}])\, h'_\sigma(\omega)\, h'_\sigma(-1)
    + \frac{\log(\pi / 2)}{\log 2} + 1.
\] -/
noncomputable def unitCircleLogConst (ω : ℂ) (hω : IsAlgebraic ℚ ω) : ℝ :=
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ω}
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hω.isIntegral
  have : NumberField K := {}
  2 * NumberField.bakerWustholzConst 2 (Module.finrank ℚ K) *
      NumberField.bakerModifiedHeight K.val.toRingHom
        ⟨ω, IntermediateField.mem_adjoin_simple_self ℚ ω⟩ *
      NumberField.bakerModifiedHeight K.val.toRingHom (-1) +
    Real.log (Real.pi / 2) / Real.log 2 + 1

/-- Explicit defining formula for `Complex.unitCircleLogConst`. -/
theorem unitCircleLogConst_def (ω : ℂ) (hω : IsAlgebraic ℚ ω) :
    let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ω}
    have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hω.isIntegral
    have : NumberField K := {}
    unitCircleLogConst ω hω =
      2 * NumberField.bakerWustholzConst 2 (Module.finrank ℚ K) *
          NumberField.bakerModifiedHeight K.val.toRingHom
            ⟨ω, IntermediateField.mem_adjoin_simple_self ℚ ω⟩ *
          NumberField.bakerModifiedHeight K.val.toRingHom (-1) +
        Real.log (Real.pi / 2) / Real.log 2 + 1 :=
  (rfl)

/-- Strict lower bound $1 < C_{\mathrm{unit}}(\omega)$ for every complex algebraic number
$\omega$. -/
theorem one_lt_unitCircleLogConst (ω : ℂ) (hω : IsAlgebraic ℚ ω) :
    1 < unitCircleLogConst ω hω := by
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ω}
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hω.isIntegral
  have : NumberField K := {}
  rw [unitCircleLogConst_def ω hω]
  have hD : 1 ≤ Module.finrank ℚ K := Module.finrank_pos (R := ℚ) (M := K)
  have hbw_pos : 0 < NumberField.bakerWustholzConst 2 (Module.finrank ℚ K) :=
    NumberField.bakerWustholzConst_pos (by decide) hD
  have hH1 : 0 < NumberField.bakerModifiedHeight K.val.toRingHom
      ⟨ω, IntermediateField.mem_adjoin_simple_self ℚ ω⟩ :=
    NumberField.bakerModifiedHeight_pos _ _
  have hH2 : 0 < NumberField.bakerModifiedHeight K.val.toRingHom (-1) :=
    NumberField.bakerModifiedHeight_pos _ _
  have hpi2 : 1 < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hlog_pi2 : 0 < Real.log (Real.pi / 2) := Real.log_pos hpi2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hterm : 0 < 2 * NumberField.bakerWustholzConst 2 (Module.finrank ℚ K) *
      NumberField.bakerModifiedHeight K.val.toRingHom
        ⟨ω, IntermediateField.mem_adjoin_simple_self ℚ ω⟩ *
      NumberField.bakerModifiedHeight K.val.toRingHom (-1) +
      Real.log (Real.pi / 2) / Real.log 2 := by
    positivity
  linarith

/-- Strict positivity $0 < C_{\mathrm{unit}}(\omega)$ for every complex algebraic number
$\omega$. -/
theorem unitCircleLogConst_pos (ω : ℂ) (hω : IsAlgebraic ℚ ω) :
    0 < unitCircleLogConst ω hω :=
  zero_lt_one.trans (one_lt_unitCircleLogConst ω hω)

/-- Nonnegativity $0 \le C_{\mathrm{unit}}(\omega)$ for every complex algebraic number $\omega$. -/
theorem unitCircleLogConst_nonneg (ω : ℂ) (hω : IsAlgebraic ℚ ω) :
    0 ≤ unitCircleLogConst ω hω :=
  (unitCircleLogConst_pos ω hω).le

/-- Field-extension monotonicity of `Complex.unitCircleLogConst`: if $\omega = \sigma(\alpha)$ for
an element $\alpha$ of a number field $K$ under a complex embedding $\sigma : K \to \mathbb{C}$,
then $C_{\mathrm{unit}}(\sigma(\alpha))$ is bounded above by the corresponding Baker–Wüstholz
constant evaluated in $K$. -/
theorem unitCircleLogConst_le_of_embedding {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) (α : K) (hα : IsAlgebraic ℚ (σ α)) :
    unitCircleLogConst (σ α) hα ≤
      2 * NumberField.bakerWustholzConst 2 (Module.finrank ℚ K) *
          NumberField.bakerModifiedHeight σ α *
          NumberField.bakerModifiedHeight σ (-1) +
        Real.log (Real.pi / 2) / Real.log 2 + 1 := by
  let E : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {σ α}
  have : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional hα.isIntegral
  have : NumberField E := {}
  let f : K →ₐ[ℚ] ℂ := RingHom.toRatAlgHom σ
  have hle : E ≤ f.fieldRange :=
    IntermediateField.adjoin_simple_le_iff.mpr ⟨α, rfl⟩
  let ι : E →ₐ[ℚ] K := (AlgEquiv.ofInjectiveField f).symm.toAlgHom.comp
    (IntermediateField.inclusion hle)
  let : Algebra E K := ι.toRingHom.toAlgebra
  have hcomp : σ.comp (algebraMap E K) = E.val.toRingHom := by
    ext x
    change f ((AlgEquiv.ofInjectiveField f).symm ⟨x.1, hle x.2⟩) = x.1
    exact congrArg Subtype.val ((AlgEquiv.ofInjectiveField f).apply_symm_apply ⟨x.1, hle x.2⟩)
  have hmap_gen :
      algebraMap E K ⟨σ α, IntermediateField.mem_adjoin_simple_self ℚ (σ α)⟩ = α := by
    apply σ.injective
    exact RingHom.congr_fun hcomp ⟨σ α, IntermediateField.mem_adjoin_simple_self ℚ (σ α)⟩
  have hmono := NumberField.bakerWustholzConst_mul_prod_le_of_algebra (K := E) (L := K)
    σ (by decide : 1 ≤ 2)
    ![⟨σ α, IntermediateField.mem_adjoin_simple_self ℚ (σ α)⟩, (-1 : E)]
  rw [hcomp, Fin.prod_univ_two, Fin.prod_univ_two] at hmono
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    hmap_gen, map_neg, map_one] at hmono
  rw [unitCircleLogConst_def (σ α) hα]
  linarith

private lemma three_add_four_I_pow_mod_five :
    ∀ m : ℕ, 1 ≤ m →
      ∃ a b : ℤ,
        ((3 : ℂ) + 4 * Complex.I) ^ m = (a : ℂ) + (b : ℂ) * Complex.I ∧
        a % 5 = 3 ∧ b % 5 = 4 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    exact ⟨3, 4, by simp, by omega, by omega⟩
  | succ k hk ih =>
    obtain ⟨a, b, hpow, ha, hb⟩ := ih
    refine ⟨3 * a - 4 * b, 4 * a + 3 * b, ?_, by omega, by omega⟩
    rw [pow_succ, hpow]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring

/-- **Under standard Lean axioms, non-vacuity witness**: there exists a complex algebraic number
$\omega$ on the unit
circle ($\|\omega\| = 1$) that is not a root of unity ($\omega^m \ne 1$ for all $m \ge 1$),
witnessed explicitly by $\omega = (3 + 4 i) / 5$. -/
theorem exists_unitCircle_isAlgebraic_not_rootOfUnity :
    ∃ ω : ℂ, IsAlgebraic ℚ ω ∧ ‖ω‖ = 1 ∧ ∀ m : ℕ, 1 ≤ m → ω ^ m ≠ 1 := by
  let ω : ℂ := ((3 : ℂ) + 4 * Complex.I) / 5
  refine ⟨ω, ?_, ?_, ?_⟩
  · refine ⟨Polynomial.C 5 * Polynomial.X ^ 2 - Polynomial.C 6 * Polynomial.X + Polynomial.C 5,
      ?_, ?_⟩
    · intro h0
      have := congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) h0
      norm_num at this
    · simp only [ω, Polynomial.aeval_add, Polynomial.aeval_sub, Polynomial.aeval_mul,
        Polynomial.aeval_C, Polynomial.aeval_X_pow, Polynomial.aeval_X]
      norm_num
      ring_nf
      simp [Complex.I_sq]
  · have hre : ω.re = 3 / 5 := by simp [ω]
    have him : ω.im = 4 / 5 := by simp [ω]
    rw [Complex.norm_def, Complex.normSq_apply, hre, him]
    norm_num
  · intro m hm hpow
    obtain ⟨a, b, hab, -, hb⟩ := three_add_four_I_pow_mod_five m hm
    have hmul : ((3 : ℂ) + 4 * Complex.I) ^ m = (5 : ℂ) ^ m := by
      have h5 : ((5 : ℂ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
      have hdiv : ((3 : ℂ) + 4 * Complex.I) ^ m / (5 : ℂ) ^ m = 1 := by
        simpa [ω, div_pow] using hpow
      exact (div_eq_one_iff_eq h5).mp hdiv
    rw [hab] at hmul
    have him := congrArg Complex.im hmul
    have h5im : ((5 : ℂ) ^ m).im = 0 := by
      rw [← Complex.ofReal_ofNat 5, ← Complex.ofReal_pow, Complex.ofReal_im]
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero, h5im] at him
    have hb0 : b = 0 := Int.cast_eq_zero.mp him
    omega

/-! ### Kiss's Unit-Circle Distance Lower Bounds (`@[megatheorem_corollary]`) -/

private lemma log_bakerCoeffBound_unitCircle_le (ω : ℂ) {d : ℕ} (hd : 1 ≤ d) :
    Real.log (NumberField.bakerCoeffBound ![(d : ℤ), -2 * reducedPowerPeriod ω d]) ≤
      2 * Real.log ((d : ℝ) + 1) := by
  let b : Fin 2 → ℤ := ![(d : ℤ), -2 * reducedPowerPeriod ω d]
  have hd1 : (2 : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hd
  have hsq_ge4 : (4 : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith
  have hsup_nat : (Finset.univ.sup fun i : Fin 2 ↦ (b i).natAbs) ≤ d + 1 := by
    refine Finset.sup_le fun i _ ↦ ?_
    fin_cases i
    · simp [b]
    · simpa [b] using natAbs_neg_two_mul_reducedPowerPeriod_le ω d
  have hB_le : NumberField.bakerCoeffBound b ≤ ((d : ℝ) + 1) ^ 2 := by
    rw [NumberField.bakerCoeffBound_def]
    refine max_le ?_ ?_
    · linarith [Real.exp_one_lt_d9]
    · have hsup_real : ((Finset.univ.sup fun i : Fin 2 ↦ (b i).natAbs : ℕ) : ℝ) ≤
          (d : ℝ) + 1 := by
        exact_mod_cast hsup_nat
      nlinarith
  calc Real.log (NumberField.bakerCoeffBound b)
      ≤ Real.log (((d : ℝ) + 1) ^ 2) :=
        Real.log_le_log (NumberField.bakerCoeffBound_pos b) hB_le
    _ = 2 * Real.log ((d : ℝ) + 1) := by
        rw [Real.log_pow]
        norm_num

@[megatheorem_corollary]
private lemma neg_unitCircleLogConst_mul_log_le {ω : ℂ} (hω : IsAlgebraic ℚ ω)
    (hnorm : ‖ω‖ = 1) (hnot_root : ∀ m : ℕ, 1 ≤ m → ω ^ m ≠ 1) {d : ℕ} (hd : 1 ≤ d) :
    -unitCircleLogConst ω hω * Real.log ((d : ℝ) + 1) ≤ Real.log ‖1 - ω ^ d‖ := by
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ω}
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hω.isIntegral
  have : NumberField K := {}
  let σ : K →+* ℂ := K.val.toRingHom
  let ωK : K := ⟨ω, IntermediateField.mem_adjoin_simple_self ℚ ω⟩
  let α : Fin 2 → K := ![ωK, (-1 : K)]
  let b : Fin 2 → ℤ := ![(d : ℤ), -2 * reducedPowerPeriod ω d]
  have hω_ne : ω ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
  have hα : ∀ i : Fin 2, α i ≠ 0 := by
    intro i
    fin_cases i
    · intro h0
      exact hω_ne (congrArg Subtype.val h0)
    · exact neg_ne_zero.mpr one_ne_zero
  have hΛ_eq : NumberField.linearFormLog σ α b = (reducedPowerAngle ω d : ℂ) * Complex.I := by
    rw [NumberField.linearFormLog_def, Fin.sum_univ_two]
    simp only [α, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_neg, map_one, Complex.log_neg_one]
    change (d : ℂ) * Complex.log ω + ((-2 * reducedPowerPeriod ω d : ℤ) : ℂ) *
        ((Real.pi : ℂ) * Complex.I) = _
    rw [log_eq_arg_mul_I_of_norm_eq_one hnorm, reducedPowerAngle_def]
    push_cast
    ring
  have hφ_ne : reducedPowerAngle ω d ≠ 0 := reducedPowerAngle_ne_zero hnorm (hnot_root d hd)
  have hΛ_ne : NumberField.linearFormLog σ α b ≠ 0 := by
    rw [hΛ_eq]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hφ_ne) Complex.I_ne_zero
  have hBW := NumberField.bakerWustholz_linearForm_log σ (by decide : 1 ≤ 2) α hα b hΛ_ne
  rw [hΛ_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
    Fin.prod_univ_two] at hBW
  simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hBW
  have hB_le := log_bakerCoeffBound_unitCircle_le ω hd
  have hCH_nn :
      0 ≤ NumberField.bakerWustholzConst 2 (Module.finrank ℚ K) *
        (NumberField.bakerModifiedHeight σ ωK * NumberField.bakerModifiedHeight σ (-1)) :=
    mul_nonneg (NumberField.bakerWustholzConst_nonneg _ _)
      (mul_nonneg (NumberField.bakerModifiedHeight_nonneg _ _)
        (NumberField.bakerModifiedHeight_nonneg _ _))
  have hstep1 :
      -(2 * NumberField.bakerWustholzConst 2 (Module.finrank ℚ K) *
          NumberField.bakerModifiedHeight σ ωK * NumberField.bakerModifiedHeight σ (-1) *
          Real.log ((d : ℝ) + 1)) ≤
        Real.log |reducedPowerAngle ω d| := by
    have hmul := mul_le_mul_of_nonneg_left hB_le hCH_nn
    linarith
  have h1_sub_ne : 1 - ω ^ d ≠ 0 := sub_ne_zero.mpr (hnot_root d hd).symm
  have hpi2_pos : 0 < Real.pi / 2 := by positivity
  have hlog_jord :
      Real.log |reducedPowerAngle ω d| ≤ Real.log (Real.pi / 2) + Real.log ‖1 - ω ^ d‖ := by
    rw [← Real.log_mul hpi2_pos.ne' (norm_pos_iff.mpr h1_sub_ne).ne']
    exact Real.log_le_log (abs_pos.mpr hφ_ne) (abs_reducedPowerAngle_le_pi_div_two_mul_norm hnorm d)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge : Real.log 2 ≤ Real.log ((d : ℝ) + 1) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast Nat.succ_le_succ hd)
  have hlog_pi2_nn : 0 ≤ Real.log (Real.pi / 2) :=
    Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hpi_scale : Real.log (Real.pi / 2) ≤
      (Real.log (Real.pi / 2) / Real.log 2) * Real.log ((d : ℝ) + 1) := by
    calc Real.log (Real.pi / 2)
        = (Real.log (Real.pi / 2) / Real.log 2) * Real.log 2 := (div_mul_cancel₀ _ hlog2.ne').symm
      _ ≤ (Real.log (Real.pi / 2) / Real.log 2) * Real.log ((d : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hlog_ge (div_nonneg hlog_pi2_nn hlog2.le)
  have hlog_pos : 0 ≤ Real.log ((d : ℝ) + 1) := hlog2.le.trans hlog_ge
  rw [unitCircleLogConst_def ω hω]
  linarith

private lemma rpow_neg_le_of_neg_mul_log_le {x y C : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : -(C * Real.log x) ≤ Real.log y) :
    x ^ (-C) ≤ y := by
  rw [Real.rpow_def_of_pos hx, mul_neg, mul_comm (Real.log x) C, ← Real.exp_log hy]
  exact Real.exp_le_exp.mpr h

/-- **Kiss's polynomial distance lower bound on the unit circle**: for every complex algebraic
number $\omega$ with $\|\omega\| = 1$ that is not a root of unity ($\omega^m \ne 1$ for all
$m \ge 1$), and every integer $d \ge 1$,
\[
  (d + 1)^{-C_{\mathrm{unit}}(\omega)} \le \|1 - \omega^d\|.
\] -/
@[megatheorem_corollary]
theorem rpow_neg_le_norm_one_sub_pow {ω : ℂ} (hω : IsAlgebraic ℚ ω)
    (hnorm : ‖ω‖ = 1) (hnot_root : ∀ m : ℕ, 1 ≤ m → ω ^ m ≠ 1) {d : ℕ} (hd : 1 ≤ d) :
    ((d : ℝ) + 1) ^ (-unitCircleLogConst ω hω) ≤ ‖1 - ω ^ d‖ := by
  refine rpow_neg_le_of_neg_mul_log_le (by positivity)
    (norm_pos_iff.mpr (sub_ne_zero.mpr (hnot_root d hd).symm)) ?_
  linarith [neg_unitCircleLogConst_mul_log_le hω hnorm hnot_root hd]

/-- **Kiss's two-sided logarithmic distance bound on the unit circle**: for every complex algebraic
number $\omega$ with $\|\omega\| = 1$ that is not a root of unity, and every integer $d \ge 1$,
\[
  |\log \|1 - \omega^d\|| \le C_{\mathrm{unit}}(\omega) \log(d + 1).
\] -/
@[megatheorem_corollary]
theorem abs_log_norm_one_sub_pow_le {ω : ℂ} (hω : IsAlgebraic ℚ ω)
    (hnorm : ‖ω‖ = 1) (hnot_root : ∀ m : ℕ, 1 ≤ m → ω ^ m ≠ 1) {d : ℕ} (hd : 1 ≤ d) :
    |Real.log ‖1 - ω ^ d‖| ≤ unitCircleLogConst ω hω * Real.log ((d : ℝ) + 1) := by
  have hlb := neg_unitCircleLogConst_mul_log_le hω hnorm hnot_root hd
  have h1_sub_pos : 0 < ‖1 - ω ^ d‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (hnot_root d hd).symm)
  have hnorm_le_two : ‖1 - ω ^ d‖ ≤ 2 := by
    rw [← exp_reducedPowerAngle_mul_I hnorm d]
    exact Real.norm_one_sub_exp_le_two _
  have hd_ge_two : (2 : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hd
  have hlog_ub : Real.log ‖1 - ω ^ d‖ ≤ unitCircleLogConst ω hω * Real.log ((d : ℝ) + 1) := by
    calc Real.log ‖1 - ω ^ d‖
        ≤ Real.log 2 := Real.log_le_log h1_sub_pos hnorm_le_two
      _ ≤ Real.log ((d : ℝ) + 1) := Real.log_le_log zero_lt_two hd_ge_two
      _ ≤ unitCircleLogConst ω hω * Real.log ((d : ℝ) + 1) :=
          le_mul_of_one_le_left
            ((Real.log_pos one_lt_two).le.trans (Real.log_le_log zero_lt_two hd_ge_two))
            (one_lt_unitCircleLogConst ω hω).le
  exact abs_le.mpr ⟨by linarith, hlog_ub⟩

/-- Existential form of Kiss's polynomial distance lower bound on the unit circle. -/
@[megatheorem_corollary]
theorem exists_rpow_neg_le_norm_one_sub_pow {ω : ℂ} (hω : IsAlgebraic ℚ ω)
    (hnorm : ‖ω‖ = 1) (hnot_root : ∀ m : ℕ, 1 ≤ m → ω ^ m ≠ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ((d : ℝ) + 1) ^ (-C) ≤ ‖1 - ω ^ d‖ :=
  ⟨unitCircleLogConst ω hω, unitCircleLogConst_pos ω hω,
    fun _ hd ↦ rpow_neg_le_norm_one_sub_pow hω hnorm hnot_root hd⟩

/-- Existential form of Kiss's two-sided logarithmic distance bound on the unit circle. -/
@[megatheorem_corollary]
theorem exists_abs_log_norm_one_sub_pow_le {ω : ℂ} (hω : IsAlgebraic ℚ ω)
    (hnorm : ‖ω‖ = 1) (hnot_root : ∀ m : ℕ, 1 ≤ m → ω ^ m ≠ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
      |Real.log ‖1 - ω ^ d‖| ≤ C * Real.log ((d : ℝ) + 1) :=
  ⟨unitCircleLogConst ω hω, unitCircleLogConst_pos ω hω,
    fun _ hd ↦ abs_log_norm_one_sub_pow_le hω hnorm hnot_root hd⟩

/-! ### Unified Algebraic Quotient Dichotomy -/

private lemma norm_div_lt_one_of_lt {η ζ : ℂ} (h : ‖η‖ < ‖ζ‖) : ‖η / ζ‖ < 1 := by
  rw [norm_div]
  exact (div_lt_one ((norm_nonneg η).trans_lt h)).mpr h

/-- Unconditional (under standard Lean axioms) uniform logarithmic bound for quotients $\eta /
  \zeta$
of strictly
smaller modulus $\|\eta\| < \|\zeta\|$. -/
theorem exists_abs_log_norm_one_sub_div_pow_le_of_lt {η ζ : ℂ} (h : ‖η‖ < ‖ζ‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → |Real.log ‖1 - (η / ζ) ^ d‖| ≤ C :=
  exists_abs_log_norm_one_sub_pow_le_of_norm_lt_one (norm_div_lt_one_of_lt h)

/-- Unconditional (under standard Lean axioms) $\log(d + 1)$-scaled bound for quotients $\eta /
\zeta$ of strictly
smaller modulus $\|\eta\| < \|\zeta\|$. -/
theorem exists_abs_log_norm_one_sub_div_pow_le_mul_log_of_lt {η ζ : ℂ} (h : ‖η‖ < ‖ζ‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
      |Real.log ‖1 - (η / ζ) ^ d‖| ≤ C * Real.log ((d : ℝ) + 1) :=
  exists_abs_log_norm_one_sub_pow_le_mul_log_of_norm_lt_one (norm_div_lt_one_of_lt h)

/-- Unified logarithmic bound for algebraic quotients $\eta / \zeta$ with $\zeta \ne 0$ and
$\|\eta\| \le \|\zeta\|$: covers both the strictly dominant case $\|\eta\| < \|\zeta\|$ and the
equimodular non-torsion algebraic case $\|\eta\| = \|\zeta\|$. -/
@[megatheorem_corollary]
theorem exists_abs_log_norm_one_sub_div_pow_le {η ζ : ℂ} (hζ : ζ ≠ 0) (hle : ‖η‖ ≤ ‖ζ‖)
    (halg : IsAlgebraic ℚ (η / ζ)) (hnot_root : ∀ m : ℕ, 1 ≤ m → (η / ζ) ^ m ≠ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
      |Real.log ‖1 - (η / ζ) ^ d‖| ≤ C * Real.log ((d : ℝ) + 1) := by
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact exists_abs_log_norm_one_sub_div_pow_le_mul_log_of_lt hlt
  · have hnorm : ‖η / ζ‖ = 1 := by
      rw [norm_div, heq, div_self (norm_pos_iff.mpr hζ).ne']
    exact exists_abs_log_norm_one_sub_pow_le halg hnorm hnot_root

/-- Unified polynomial lower bound $(d + 1)^{-C} \le \|1 - (\eta / \zeta)^d\|$ for algebraic
quotients $\eta / \zeta$ with $\zeta \ne 0$ and $\|\eta\| \le \|\zeta\|$. -/
@[megatheorem_corollary]
theorem exists_rpow_neg_le_norm_one_sub_div_pow {η ζ : ℂ} (hζ : ζ ≠ 0) (hle : ‖η‖ ≤ ‖ζ‖)
    (halg : IsAlgebraic ℚ (η / ζ)) (hnot_root : ∀ m : ℕ, 1 ≤ m → (η / ζ) ^ m ≠ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ((d : ℝ) + 1) ^ (-C) ≤ ‖1 - (η / ζ) ^ d‖ := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_abs_log_norm_one_sub_div_pow_le hζ hle halg hnot_root
  exact ⟨C, hC_pos, fun d hd ↦ rpow_neg_le_of_neg_mul_log_le (by positivity)
    (norm_pos_iff.mpr (sub_ne_zero.mpr (hnot_root d hd).symm))
    (abs_le.mp (hC d hd)).1⟩

end Complex
