module

public import Mathlib.Basic.Real.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regularized van Leer Slope Limiter

Algebraic, symmetry, sign-preservation, and total-variation-diminishing (TVD) contraction bounds
for the regularized two-argument van Leer (1974) slope limiter
$$\mathrm{VL}_\varepsilon(a, b)
  = \frac{\mathrm{sign}(a) + \mathrm{sign}(b)}{2}\,\frac{2|a||b|}{|a| + |b| + \varepsilon}$$
with regularization parameter $\varepsilon \ge 0$.

## Main declarations

- `NumericalAnalysis.FiniteVolume`: `vanLeerLimiter`, `vanLeerLimiter_def`,
  `vanLeerLimiter_comm`, `vanLeerLimiter_zero_left`, `vanLeerLimiter_zero_right`,
  `vanLeerLimiter_eq_zero_of_mul_nonpos`, `vanLeerLimiter_of_pos`, `vanLeerLimiter_of_neg`,
  `vanLeerLimiter_nonneg_of_nonneg`, `vanLeerLimiter_nonpos_of_nonpos`,
  `abs_vanLeerLimiter_le_two_min`, `abs_vanLeerLimiter_le_two_left`,
  `abs_vanLeerLimiter_le_two_right`, `vanLeerLimiter_self`.
-/

public section

namespace NumericalAnalysis.FiniteVolume

/-- Regularized two-argument van Leer slope limiter with denominator offset `ε ≥ 0`. -/
noncomputable def vanLeerLimiter (ε a b : ℝ) : ℝ :=
  ((Real.sign a + Real.sign b) / 2) * (2 * |a| * |b| / (|a| + |b| + ε))

theorem vanLeerLimiter_def (ε a b : ℝ) :
    vanLeerLimiter ε a b =
      ((Real.sign a + Real.sign b) / 2) * (2 * |a| * |b| / (|a| + |b| + ε)) := by
  unfold vanLeerLimiter; rfl

/-- Symmetry of `vanLeerLimiter` in its two slope arguments. -/
theorem vanLeerLimiter_comm (ε a b : ℝ) : vanLeerLimiter ε a b = vanLeerLimiter ε b a := by
  simp only [vanLeerLimiter_def]
  rw [add_comm (Real.sign a) (Real.sign b), add_comm |a| |b|]
  ring

/-- Vanishing of `vanLeerLimiter` when the left argument is zero. -/
@[simp, grind =]
theorem vanLeerLimiter_zero_left (ε b : ℝ) : vanLeerLimiter ε 0 b = 0 := by
  simp [vanLeerLimiter_def]

/-- Vanishing of `vanLeerLimiter` when the right argument is zero. -/
@[simp, grind =]
theorem vanLeerLimiter_zero_right (ε a : ℝ) : vanLeerLimiter ε a 0 = 0 := by
  simp [vanLeerLimiter_def]

/-- Extremum clipping: `vanLeerLimiter` vanishes whenever `a * b ≤ 0`. -/
theorem vanLeerLimiter_eq_zero_of_mul_nonpos (ε : ℝ) {a b : ℝ} (hab : a * b ≤ 0) :
    vanLeerLimiter ε a b = 0 := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · have : 0 < a * b := mul_pos_of_neg_of_neg ha hb
      linarith
    · simp
    · simp [vanLeerLimiter_def, Real.sign_of_neg ha, Real.sign_of_pos hb]
  · simp
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · simp [vanLeerLimiter_def, Real.sign_of_pos ha, Real.sign_of_neg hb]
    · simp
    · have : 0 < a * b := mul_pos ha hb
      linarith

/-- Explicit formula for `vanLeerLimiter` when both slope arguments are strictly positive. -/
theorem vanLeerLimiter_of_pos (ε : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    vanLeerLimiter ε a b = 2 * a * b / (a + b + ε) := by
  simp only [vanLeerLimiter_def, Real.sign_of_pos ha, Real.sign_of_pos hb,
    abs_of_pos ha, abs_of_pos hb]
  ring

/-- Explicit formula for `vanLeerLimiter` when both slope arguments are strictly negative. -/
theorem vanLeerLimiter_of_neg (ε : ℝ) {a b : ℝ} (ha : a < 0) (hb : b < 0) :
    vanLeerLimiter ε a b = -(2 * (-a) * (-b) / (-a + -b + ε)) := by
  simp only [vanLeerLimiter_def, Real.sign_of_neg ha, Real.sign_of_neg hb,
    abs_of_neg ha, abs_of_neg hb]
  ring

/-- Nonnegativity of `vanLeerLimiter` when `ε ≥ 0` and both slope arguments are nonnegative. -/
theorem vanLeerLimiter_nonneg_of_nonneg {ε a b : ℝ} (hε : 0 ≤ ε) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ vanLeerLimiter ε a b := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · simp
    · rw [vanLeerLimiter_of_pos ε ha' hb']
      positivity

/-- Nonpositivity of `vanLeerLimiter` when `ε ≥ 0` and both slope arguments are nonpositive. -/
theorem vanLeerLimiter_nonpos_of_nonpos {ε a b : ℝ} (hε : 0 ≤ ε) (ha : a ≤ 0) (hb : b ≤ 0) :
    vanLeerLimiter ε a b ≤ 0 := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · simp
    · rw [vanLeerLimiter_of_neg ε ha' hb']
      have ha1 : 0 < -a := neg_pos.mpr ha'
      have hb1 : 0 < -b := neg_pos.mpr hb'
      have hpos : 0 < 2 * (-a) * (-b) / (-a + -b + ε) := by positivity
      linarith

/-- Total-variation-diminishing (TVD) bound: for `ε ≥ 0`,
`|vanLeerLimiter ε a b| ≤ 2 * min |a| |b|`. -/
theorem abs_vanLeerLimiter_le_two_min {ε : ℝ} (hε : 0 ≤ ε) (a b : ℝ) :
    |vanLeerLimiter ε a b| ≤ 2 * min |a| |b| := by
  rcases le_or_gt (a * b) 0 with hab | hab
  · rw [vanLeerLimiter_eq_zero_of_mul_nonpos ε hab, abs_zero]
    exact mul_nonneg (by norm_num) (le_min (abs_nonneg a) (abs_nonneg b))
  · have hcases : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0) := mul_pos_iff.mp hab
    have ha_pos : 0 < |a| := abs_pos.mpr (by rcases hcases with ⟨ha, _⟩ | ⟨ha, _⟩ <;> linarith)
    have hb_pos : 0 < |b| := abs_pos.mpr (by rcases hcases with ⟨_, hb⟩ | ⟨_, hb⟩ <;> linarith)
    have hdenom : 0 < |a| + |b| + ε := by linarith
    have habs : |vanLeerLimiter ε a b| = 2 * |a| * |b| / (|a| + |b| + ε) := by
      rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hpos : 0 < 2 * a * b / (a + b + ε) := by positivity
        rw [vanLeerLimiter_of_pos ε ha hb, abs_of_pos hpos, abs_of_pos ha, abs_of_pos hb]
      · have ha1 : 0 < -a := neg_pos.mpr ha
        have hb1 : 0 < -b := neg_pos.mpr hb
        have hpos : 0 < 2 * (-a) * (-b) / (-a + -b + ε) := by positivity
        rw [vanLeerLimiter_of_neg ε ha hb, abs_neg, abs_of_pos hpos, abs_of_neg ha, abs_of_neg hb]
    rw [habs, div_le_iff₀ hdenom]
    rcases le_total |a| |b| with hle | hle
    · rw [min_eq_left hle]
      nlinarith
    · rw [min_eq_right hle]
      nlinarith

/-- Magnitude of `vanLeerLimiter` is bounded by `2 * |a|` when `ε ≥ 0`. -/
theorem abs_vanLeerLimiter_le_two_left {ε : ℝ} (hε : 0 ≤ ε) (a b : ℝ) :
    |vanLeerLimiter ε a b| ≤ 2 * |a| :=
  (abs_vanLeerLimiter_le_two_min hε a b).trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))

/-- Magnitude of `vanLeerLimiter` is bounded by `2 * |b|` when `ε ≥ 0`. -/
theorem abs_vanLeerLimiter_le_two_right {ε : ℝ} (hε : 0 ≤ ε) (a b : ℝ) :
    |vanLeerLimiter ε a b| ≤ 2 * |b| :=
  (abs_vanLeerLimiter_le_two_min hε a b).trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))

/-- Diagonal evaluation of `vanLeerLimiter` on equal slope arguments. -/
theorem vanLeerLimiter_self (ε a : ℝ) :
    vanLeerLimiter ε a a = Real.sign a * (2 * a ^ 2 / (2 * |a| + ε)) := by
  simp only [vanLeerLimiter_def]
  have h1 : (Real.sign a + Real.sign a) / 2 = Real.sign a := by ring
  have h2 : 2 * |a| * |a| / (|a| + |a| + ε) = 2 * a ^ 2 / (2 * |a| + ε) := by
    rw [show |a| + |a| = 2 * |a| by ring]
    congr 1
    calc
      2 * |a| * |a| = 2 * (|a| ^ 2) := by ring
      _ = 2 * a ^ 2 := by rw [sq_abs]
  rw [h1, h2]

end NumericalAnalysis.FiniteVolume
