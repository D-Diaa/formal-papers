module

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference

import PaperLib.Probability.Martingale.VonBahrEsseen
import PaperLib.Statistics.Sequential.Ville
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Khan $L^p$ Dubins–Savage Maximal Inequality ($1 < p \le 2$)

This module formalizes Khan's (2009) $L^p$ extension ($1 < p \le 2$) of the Dubins–Savage
time-uniform maximal inequality for discrete-time real supermartingales, martingales, and
martingale-difference sequences, together with the scalar potential calculus and non-vacuity and
sharpness witnesses over `Bool`:

1. **Dubins–Savage constant and scalar potential** (`MeasureTheory.dubinsSavageConst`,
   `Real.dubinsSavagePotential`): the constant
   $c_p = \bigl((p - 1) / 2^{2 - p}\bigr)^{1/(p - 1)}$, the potential
   $\Phi_p(y) = (\max(1, y))^{-(p - 1)}$, and the two scalar drift-compensation inequalities
   `Real.dubinsSavagePotential_sub_le` and `Real.rpow_neg_sub_one_add_le`.
2. **Time-uniform and fixed-time $L^p$ Dubins–Savage maximal inequalities**
   (`MeasureTheory.Supermartingale.measureReal_exists_sub_ge_add_sum_le_dubinsSavage`,
   `MeasureTheory.Martingale.measureReal_exists_sub_ge_add_sum_le_dubinsSavage`,
   `MeasureTheory.Martingale.measureReal_exists_abs_sub_ge_add_sum_le_dubinsSavage`): for any
   `ℱ`-predictable nonnegative dominator sequence `V` bounding the conditional $p$-th moments of
   one-step increments, as well as exact conditional $p$-th moment specializations, zero-initial
   value forms, fixed-time bounds, and `IsMartingaleDifference` / `weightedNoiseSum` corollaries.
3. **Non-vacuity and sharpness witnesses** (`MeasureTheory.exists_nontrivial_dubinsSavage_bool`,
   `MeasureTheory.exists_not_supermartingale_dubinsSavage_fails_bool`,
   `Real.exists_dubinsSavagePotential_sub_gt_of_two_lt`,
   `Real.exists_dubinsSavagePotential_sub_gt_of_lt_const_at_two`): fair-coin Rademacher witness,
   deterministic drift counterexample, and scalar sharpness for `p > 2` and sub-optimal constants.

## Main declarations

* `MeasureTheory.dubinsSavageConst`, `MeasureTheory.dubinsSavageConst_def`,
  `MeasureTheory.dubinsSavageConst_pos`, `MeasureTheory.dubinsSavageConst_nonneg`,
  `MeasureTheory.dubinsSavageConst_two`, `MeasureTheory.dubinsSavageConst_mul_rpow_eq`.
* `Real.dubinsSavagePotential`, `Real.dubinsSavagePotential_def`,
  `Real.dubinsSavagePotential_of_le_one`, `Real.dubinsSavagePotential_of_one_le`,
  `Real.dubinsSavagePotential_pos`, `Real.dubinsSavagePotential_le_one`,
  `Real.antitone_dubinsSavagePotential`, `Real.continuous_dubinsSavagePotential`.
* `Real.dubinsSavagePotential_sub_le`, `Real.rpow_neg_sub_one_add_le`.
* `MeasureTheory.Supermartingale.measureReal_exists_sub_ge_add_sum_le_dubinsSavage`,
  `MeasureTheory.Supermartingale.measureReal_exists_pos_sub_ge_add_sum_le_dubinsSavage`,
  `MeasureTheory.Supermartingale.measureReal_sub_ge_add_sum_le_dubinsSavage`,
  `MeasureTheory.Martingale.measureReal_exists_sub_ge_add_sum_le_dubinsSavage`,
  `MeasureTheory.Martingale.measureReal_exists_abs_sub_ge_add_sum_le_dubinsSavage`,
  `MeasureTheory.Supermartingale.measureReal_exists_sub_ge_add_condExp_le_dubinsSavage`,
  `MeasureTheory.Supermartingale.measureReal_exists_ge_add_condExp_le_dubinsSavage`,
  `MeasureTheory.Supermartingale.measureReal_ge_add_condExp_le_dubinsSavage`,
  `MeasureTheory.Martingale.measureReal_exists_abs_ge_add_condExp_le_dubinsSavage`,
  `IsMartingaleDifference.measureReal_exists_martingaleSum_ge_add_sum_le_dubinsSavage`,
  `IsMartingaleDifference.measureReal_exists_abs_martingaleSum_ge_add_sum_le_dubinsSavage`,
  `IsMartingaleDifference.measureReal_exists_weightedNoiseSum_ge_add_sum_le_dubinsSavage`.
* `MeasureTheory.exists_nontrivial_dubinsSavage_bool`,
  `MeasureTheory.exists_not_supermartingale_dubinsSavage_fails_bool`,
  `Real.exists_dubinsSavagePotential_sub_gt_of_two_lt`,
  `Real.exists_dubinsSavagePotential_sub_gt_of_lt_const_at_two`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory

/-! ### Dubins–Savage scaling constant -/

namespace MeasureTheory

/-- Scaling constant `((p - 1) / 2 ^ (2 - p)) ^ (1 / (p - 1))` appearing in Khan's $L^p$
Dubins–Savage maximal inequality (`1 < p ≤ 2`). -/
def dubinsSavageConst (p : ℝ) : ℝ :=
  ((p - 1) / (2 : ℝ) ^ (2 - p)) ^ (1 / (p - 1))

/-- Definitional expansion of `MeasureTheory.dubinsSavageConst`. -/
theorem dubinsSavageConst_def (p : ℝ) :
    dubinsSavageConst p = ((p - 1) / (2 : ℝ) ^ (2 - p)) ^ (1 / (p - 1)) := by rfl

/-- For `1 < p`, `MeasureTheory.dubinsSavageConst p` is strictly positive. -/
theorem dubinsSavageConst_pos {p : ℝ} (hp₁ : 1 < p) : 0 < dubinsSavageConst p := by
  rw [dubinsSavageConst_def]
  exact Real.rpow_pos_of_pos (div_pos (by linarith) (Real.rpow_pos_of_pos two_pos _)) _

/-- For `1 < p`, `MeasureTheory.dubinsSavageConst p` is nonnegative. -/
theorem dubinsSavageConst_nonneg {p : ℝ} (hp₁ : 1 < p) : 0 ≤ dubinsSavageConst p :=
  (dubinsSavageConst_pos hp₁).le

/-- At `p = 2`, `MeasureTheory.dubinsSavageConst 2` equals `1`. -/
@[simp, grind =]
theorem dubinsSavageConst_two : dubinsSavageConst 2 = 1 := by
  norm_num [dubinsSavageConst_def]

/-- Key algebraic identity linking `γ = dubinsSavageConst p * b ^ (1 / (p - 1))` to the
predictable compensator step: for `1 < p` and `0 ≤ b`,
`γ * b = ((2 : ℝ) ^ (2 - p) / (p - 1)) * γ ^ p`. -/
theorem dubinsSavageConst_mul_rpow_eq {p b : ℝ} (hp₁ : 1 < p) (hb : 0 ≤ b) :
    let γ := dubinsSavageConst p * b ^ (1 / (p - 1))
    γ * b = ((2 : ℝ) ^ (2 - p) / (p - 1)) * γ ^ p := by
  intro γ
  have hp1_pos : 0 < p - 1 := by linarith
  have hc_pos : 0 < dubinsSavageConst p := dubinsSavageConst_pos hp₁
  have hγ_nn : 0 ≤ γ := mul_nonneg hc_pos.le (Real.rpow_nonneg hb _)
  have hc_pow : (dubinsSavageConst p) ^ (p - 1) = (p - 1) / (2 : ℝ) ^ (2 - p) := by
    rw [dubinsSavageConst_def,
      ← Real.rpow_mul (div_nonneg hp1_pos.le (Real.rpow_nonneg zero_le_two _)),
      one_div_mul_cancel hp1_pos.ne', Real.rpow_one]
  have hb_pow : (b ^ (1 / (p - 1))) ^ (p - 1) = b := by
    rw [← Real.rpow_mul hb, one_div_mul_cancel hp1_pos.ne', Real.rpow_one]
  have hγ_sub : γ ^ (p - 1) = ((p - 1) / (2 : ℝ) ^ (2 - p)) * b := by
    dsimp only [γ]; rw [Real.mul_rpow hc_pos.le (Real.rpow_nonneg hb _), hc_pow, hb_pow]
  have hγ_p : γ ^ p = γ * γ ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring]
    rw [Real.rpow_add' hγ_nn (by linarith : (1 : ℝ) + (p - 1) ≠ 0), Real.rpow_one]
  rw [hγ_p, hγ_sub]
  have h2p : (2 : ℝ) ^ (2 - p) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  field_simp [hp1_pos.ne', h2p]

end MeasureTheory

/-! ### Scalar Dubins–Savage potential and drift inequalities -/

namespace Real

/-- Scalar potential `Φ_p(y) = (max 1 y) ^ (-(p - 1))` used in the proof of Khan's $L^p$
Dubins–Savage maximal inequality. -/
def dubinsSavagePotential (p y : ℝ) : ℝ :=
  (max 1 y) ^ (-(p - 1))

/-- Definitional expansion of `Real.dubinsSavagePotential`. -/
theorem dubinsSavagePotential_def (p y : ℝ) :
    dubinsSavagePotential p y = (max 1 y) ^ (-(p - 1)) := by rfl

/-- On `(-∞, 1]`, `Real.dubinsSavagePotential p y` is constant equal to `1`. -/
@[simp, grind =]
theorem dubinsSavagePotential_of_le_one (p : ℝ) {y : ℝ} (hy : y ≤ 1) :
    dubinsSavagePotential p y = 1 := by
  rw [dubinsSavagePotential_def, max_eq_left hy, Real.one_rpow]

/-- On `[1, ∞)`, `Real.dubinsSavagePotential p y` equals `y ^ (-(p - 1))`. -/
theorem dubinsSavagePotential_of_one_le (p : ℝ) {y : ℝ} (hy : 1 ≤ y) :
    dubinsSavagePotential p y = y ^ (-(p - 1)) := by
  rw [dubinsSavagePotential_def, max_eq_right hy]

/-- Pointwise strict positivity of `Real.dubinsSavagePotential`. -/
theorem dubinsSavagePotential_pos (p y : ℝ) : 0 < dubinsSavagePotential p y := by
  rw [dubinsSavagePotential_def]
  exact Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 y)) _

/-- Pointwise nonnegativity of `Real.dubinsSavagePotential`. -/
theorem dubinsSavagePotential_nonneg (p y : ℝ) : 0 ≤ dubinsSavagePotential p y :=
  (dubinsSavagePotential_pos p y).le

/-- For `1 ≤ p`, `Real.dubinsSavagePotential p y` is bounded above by `1`. -/
theorem dubinsSavagePotential_le_one {p : ℝ} (hp : 1 ≤ p) (y : ℝ) :
    dubinsSavagePotential p y ≤ 1 := by
  rw [dubinsSavagePotential_def]
  exact Real.rpow_le_one_of_one_le_of_nonpos (le_max_left 1 y) (by linarith)

/-- For `1 ≤ p`, `Real.dubinsSavagePotential p` is antitone in its second argument. -/
theorem antitone_dubinsSavagePotential {p : ℝ} (hp : 1 ≤ p) :
    Antitone (dubinsSavagePotential p) := by
  intro y₁ y₂ hy
  simp only [dubinsSavagePotential_def]
  exact Real.rpow_le_rpow_of_nonpos
    (lt_of_lt_of_le zero_lt_one (le_max_left 1 y₁)) (max_le_max le_rfl hy) (by linarith)

/-- Continuity of `y ↦ Real.dubinsSavagePotential p y`. -/
theorem continuous_dubinsSavagePotential (p : ℝ) : Continuous (dubinsSavagePotential p) := by
  rw [show dubinsSavagePotential p = fun y ↦ (max 1 y) ^ (-(p - 1)) from rfl]
  exact (continuous_const.max continuous_id).rpow_const fun y ↦
    Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 y)))

private lemma dubinsSavagePotential_sub_le_of_le_one {p A u : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (hA : 1 ≤ A) (hle1 : A - u ≤ 1) :
    dubinsSavagePotential p (A - u) ≤
      A ^ (-(p - 1)) + (p - 1) * A ^ (-p) * u + (2 : ℝ) ^ (2 - p) * A ^ (-p) * |u| ^ p := by
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hAp_pos : 0 < A ^ p := Real.rpow_pos_of_pos hA_pos p
  rw [dubinsSavagePotential_of_le_one p hle1]
  have hu_ge : A - 1 ≤ u := by linarith
  have hAm1_nn : 0 ≤ A - 1 := by linarith
  have hstep0 := Real.abs_add_rpow_le_of_one_lt_le_two 1 (A - 1) hp₁ hp₂
  rw [show (1 : ℝ) + (A - 1) = A by ring, abs_of_pos hA_pos, abs_one, Real.one_rpow,
    Real.one_rpow, Real.sign_one, mul_one, abs_of_nonneg hAm1_nn] at hstep0
  have hmono1 : (p - 1) * (A - 1) ≤ (p - 1) * u := mul_le_mul_of_nonneg_left hu_ge (by linarith)
  have hmono2 : (2 : ℝ) ^ (2 - p) * (A - 1) ^ p ≤ (2 : ℝ) ^ (2 - p) * u ^ p :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hAm1_nn hu_ge (by linarith))
      (Real.rpow_nonneg zero_le_two _)
  have hAp_le : A ^ p ≤ A + (p - 1) * u + (2 : ℝ) ^ (2 - p) * |u| ^ p := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have hmul := mul_le_mul_of_nonneg_left hAp_le (inv_nonneg.mpr hAp_pos.le)
  rw [inv_mul_cancel₀ hAp_pos.ne', ← Real.rpow_neg hA_pos.le] at hmul
  have hA_eq : A ^ (-p) * A = A ^ (-(p - 1)) := by
    conv_lhs => arg 2; rw [← Real.rpow_one A]
    rw [← Real.rpow_add hA_pos, show -p + 1 = -(p - 1) by ring]
  linarith [hmul, show A ^ (-p) * (A + (p - 1) * u + (2 : ℝ) ^ (2 - p) * |u| ^ p) =
    A ^ (-(p - 1)) + (p - 1) * A ^ (-p) * u + (2 : ℝ) ^ (2 - p) * A ^ (-p) * |u| ^ p by
    rw [mul_add, mul_add, hA_eq]; ring]

private lemma dubinsSavagePotential_sub_le_mid {p A u : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (hA : 1 ≤ A) (hgt1 : 1 < A - u) (hleA : A - u ≤ A) :
    dubinsSavagePotential p (A - u) ≤
      A ^ (-(p - 1)) + (p - 1) * A ^ (-p) * u + (2 : ℝ) ^ (2 - p) * A ^ (-p) * |u| ^ p := by
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  set y := A - u
  have hy_pos : 0 < y := lt_trans zero_lt_one hgt1
  have hu_eq : u = A - y := by dsimp only [y]; ring
  have hu_nn : 0 ≤ u := by linarith
  rw [dubinsSavagePotential_of_one_le p hgt1.le]
  set x := (A - y) / y
  have hx_nn : 0 ≤ x := div_nonneg (by linarith) hy_pos.le
  have h1x : 1 + x = A / y := by dsimp only [x]; field_simp [hy_pos.ne']; ring
  have hstep := Real.abs_add_rpow_le_of_one_lt_le_two 1 x hp₁ hp₂
  rw [abs_of_nonneg (by linarith : 0 ≤ 1 + x), abs_one, Real.one_rpow, Real.one_rpow,
    Real.sign_one, mul_one, abs_of_nonneg hx_nn, h1x] at hstep
  have hy_p1 : 1 ≤ y ^ (p - 1) := Real.one_le_rpow hgt1.le (by linarith)
  have hmul_y : (2 : ℝ) ^ (2 - p) * x ^ p ≤ (2 : ℝ) ^ (2 - p) * y ^ (p - 1) * x ^ p := by
    have hx_p : 0 ≤ (2 : ℝ) ^ (2 - p) * x ^ p :=
      mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hx_nn _)
    calc (2 : ℝ) ^ (2 - p) * x ^ p = ((2 : ℝ) ^ (2 - p) * x ^ p) * 1 := (mul_one _).symm
      _ ≤ ((2 : ℝ) ^ (2 - p) * x ^ p) * y ^ (p - 1) := mul_le_mul_of_nonneg_left hy_p1 hx_p
      _ = (2 : ℝ) ^ (2 - p) * y ^ (p - 1) * x ^ p := by ring
  have hstep' : (A / y) ^ p ≤ 1 + p * x + (2 : ℝ) ^ (2 - p) * y ^ (p - 1) * x ^ p := by linarith
  have hyp_split : y ^ p = y * y ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring]
    rw [Real.rpow_add hy_pos, Real.rpow_one]
  have hmul := mul_le_mul_of_nonneg_left hstep' (Real.rpow_pos_of_pos hy_pos p).le
  have hy_lhs : y ^ p * (A / y) ^ p = A ^ p := by
    rw [← Real.mul_rpow hy_pos.le (div_nonneg hA_pos.le hy_pos.le), mul_div_cancel₀ A hy_pos.ne']
  have hy_x : y ^ p * (p * x) = p * y ^ (p - 1) * (A - y) := by
    dsimp only [x]; rw [hyp_split]; field_simp [hy_pos.ne']
  have hy_xp : y ^ p * ((2 : ℝ) ^ (2 - p) * y ^ (p - 1) * x ^ p) =
      (2 : ℝ) ^ (2 - p) * y ^ (p - 1) * (A - y) ^ p := by
    have hxp_mul : y ^ p * x ^ p = (A - y) ^ p := by
      rw [← Real.mul_rpow hy_pos.le hx_nn]; dsimp only [x]; rw [mul_div_cancel₀ _ hy_pos.ne']
    calc y ^ p * ((2 : ℝ) ^ (2 - p) * y ^ (p - 1) * x ^ p)
        = (2 : ℝ) ^ (2 - p) * y ^ (p - 1) * (y ^ p * x ^ p) := by ring
      _ = (2 : ℝ) ^ (2 - p) * y ^ (p - 1) * (A - y) ^ p := by rw [hxp_mul]
  rw [hy_lhs, mul_add, mul_add, mul_one, hy_x, hy_xp,
    show y ^ p + p * y ^ (p - 1) * (A - y) =
      A * y ^ (p - 1) + (p - 1) * y ^ (p - 1) * (A - y) by rw [hyp_split]; ring] at hmul
  have hmul2 := mul_le_mul_of_nonneg_left hmul
    (mul_pos (Real.rpow_pos_of_pos hA_pos (-p)) (Real.rpow_pos_of_pos hy_pos (-(p - 1)))).le
  have hA_cancel : A ^ (-p) * A ^ p = 1 := by
    rw [← Real.rpow_add hA_pos, neg_add_cancel, Real.rpow_zero]
  have hy_cancel : y ^ (-(p - 1)) * y ^ (p - 1) = 1 := by
    rw [← Real.rpow_add hy_pos, neg_add_cancel, Real.rpow_zero]
  have hA_step : A ^ (-p) * A = A ^ (-(p - 1)) := by
    conv_lhs => arg 2; rw [← Real.rpow_one A]
    rw [← Real.rpow_add hA_pos, show -p + 1 = -(p - 1) by ring]
  have hlhs2 : (A ^ (-p) * y ^ (-(p - 1))) * A ^ p = y ^ (-(p - 1)) := by
    rw [show (A ^ (-p) * y ^ (-(p - 1))) * A ^ p = (A ^ (-p) * A ^ p) * y ^ (-(p - 1)) by ring,
      hA_cancel, one_mul]
  have hrhs2 : (A ^ (-p) * y ^ (-(p - 1))) *
      (A * y ^ (p - 1) + (p - 1) * y ^ (p - 1) * (A - y) +
        (2 : ℝ) ^ (2 - p) * y ^ (p - 1) * (A - y) ^ p) =
      A ^ (-(p - 1)) + (p - 1) * A ^ (-p) * u + (2 : ℝ) ^ (2 - p) * A ^ (-p) * |u| ^ p := by
    rw [← hu_eq, abs_of_nonneg hu_nn]
    calc (A ^ (-p) * y ^ (-(p - 1))) *
          (A * y ^ (p - 1) + (p - 1) * y ^ (p - 1) * u +
            (2 : ℝ) ^ (2 - p) * y ^ (p - 1) * u ^ p)
        = (A ^ (-p) * A) * (y ^ (-(p - 1)) * y ^ (p - 1)) +
          (p - 1) * A ^ (-p) * (y ^ (-(p - 1)) * y ^ (p - 1)) * u +
          (2 : ℝ) ^ (2 - p) * A ^ (-p) * (y ^ (-(p - 1)) * y ^ (p - 1)) * u ^ p := by ring
      _ = A ^ (-(p - 1)) + (p - 1) * A ^ (-p) * u +
          (2 : ℝ) ^ (2 - p) * A ^ (-p) * u ^ p := by rw [hA_step, hy_cancel]; ring
  rw [hlhs2, hrhs2] at hmul2
  exact hmul2

private lemma dubinsSavagePotential_sub_le_of_gt {p A u : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (hA : 1 ≤ A) (hgt1 : 1 < A - u) (hgtA : A < A - u) :
    dubinsSavagePotential p (A - u) ≤
      A ^ (-(p - 1)) + (p - 1) * A ^ (-p) * u + (2 : ℝ) ^ (2 - p) * A ^ (-p) * |u| ^ p := by
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  set s := -u
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  have hu_eq : u = -s := by dsimp only [s]; ring
  rw [dubinsSavagePotential_of_one_le p hgt1.le]
  set t := s / A
  have ht_pos : 0 < t := div_pos hs_pos hA_pos
  have hlhs_eq : (A - u) ^ (-(p - 1)) = A ^ (-(p - 1)) * (1 + t) ^ (-(p - 1)) := by
    rw [show A - u = A * (1 + t) by dsimp only [t, s]; field_simp [hA_pos.ne']; ring,
      Real.mul_rpow hA_pos.le (by linarith : 0 ≤ 1 + t)]
  let g : ℝ → ℝ := fun r ↦ 1 - (p - 1) * r + r ^ p - (1 + r) ^ (-(p - 1))
  let g' : ℝ → ℝ := fun r ↦ -(p - 1) + p * r ^ (p - 1) + (p - 1) * (1 + r) ^ (-p)
  let g'' : ℝ → ℝ := fun r ↦ p * (p - 1) * (r ^ (p - 2) - (1 + r) ^ (-(p + 1)))
  have hg_cont : ContinuousOn g (Ici 0) :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).add
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))).continuousOn.sub
      (((continuous_const.add continuous_id).continuousOn).rpow_const fun r hr ↦
        Or.inl (by dsimp; linarith [mem_Ici.mp hr]))
  have hg'_cont : ContinuousOn g' (Ici 0) :=
    (continuous_const.add (continuous_const.mul
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)))).continuousOn.add
      (continuous_const.continuousOn.mul
        (((continuous_const.add continuous_id).continuousOn).rpow_const fun r hr ↦
          Or.inl (by dsimp; linarith [mem_Ici.mp hr])))
  have hg'_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt g (g' r) r := fun r hr ↦ by
    have hr0 : r ≠ 0 := ne_of_gt hr
    have h1r0 : 1 + r ≠ 0 := by linarith [mem_Ioi.mp hr]
    have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - (p - 1) * x) (-(p - 1)) r := by
      simpa only [zero_sub, mul_one] using
        (hasDerivAt_const r (1 : ℝ)).fun_sub ((hasDerivAt_id' r).const_mul (p - 1))
    have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * r ^ (p - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr0)
    have hd3 : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (-(p - 1)))
        (-(p - 1) * (1 + r) ^ (-p)) r := by
      rw [show -p = -(p - 1) - 1 by ring]
      simpa only [Function.comp_def, mul_one] using
        (Real.hasDerivAt_rpow_const (Or.inl h1r0)).comp r ((hasDerivAt_id' r).const_add 1)
    convert (hd1.fun_add hd2).fun_sub hd3 using 1; dsimp only [g']; ring
  have hg''_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt g' (g'' r) r := fun r hr ↦ by
    have hr0 : r ≠ 0 := ne_of_gt hr
    have h1r0 : 1 + r ≠ 0 := by linarith [mem_Ioi.mp hr]
    have hd2 : HasDerivAt (fun x : ℝ ↦ -(p - 1) + p * x ^ (p - 1))
        (p * ((p - 1) * r ^ (p - 2))) r := by
      rw [show p - 2 = p - 1 - 1 by ring]
      exact ((Real.hasDerivAt_rpow_const (Or.inl hr0)).const_mul p).const_add (-(p - 1))
    have hd3 : HasDerivAt (fun x : ℝ ↦ (p - 1) * (1 + x) ^ (-p))
        ((p - 1) * (-p * (1 + r) ^ (-(p + 1)))) r := by
      rw [show -(p + 1) = -p - 1 by ring]
      simpa only [Function.comp_def, mul_one] using
        ((Real.hasDerivAt_rpow_const (Or.inl h1r0)).comp r
          ((hasDerivAt_id' r).const_add 1)).const_mul (p - 1)
    convert hd2.fun_add hd3 using 1; dsimp only [g'']; ring
  have hg'_mono : MonotoneOn g' (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hg'_cont (by
      rw [interior_Ici]
      exact fun r hr ↦ (hg''_deriv r hr).differentiableAt.differentiableWithinAt)
    rw [interior_Ici]; intro r hr; rw [(hg''_deriv r hr).deriv]
    have hr_pos : 0 < r := mem_Ioi.mp hr
    have h1r_pos : 0 < 1 + r := by linarith
    have hr_pow : r ^ (2 - p) < (1 + r) ^ (p + 1) := by
      rcases le_or_gt r 1 with hr1 | hr1
      · exact (Real.rpow_le_one hr_pos.le hr1 (by linarith)).trans_lt
          (Real.one_lt_rpow (by linarith) (by linarith))
      · exact (Real.rpow_le_rpow_of_exponent_le hr1.le (by linarith)).trans_lt
          (Real.rpow_lt_rpow hr_pos.le (by linarith) (by linarith))
    have hinv : (1 + r) ^ (-(p + 1)) < r ^ (p - 2) := by
      rw [Real.rpow_neg h1r_pos.le, show p - 2 = -(2 - p) by ring, Real.rpow_neg hr_pos.le]
      exact (inv_strictAnti₀ (Real.rpow_pos_of_pos hr_pos _)) hr_pow
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sub_nonneg.mpr hinv.le)
  have hg'_nn : ∀ r ∈ Ici (0 : ℝ), 0 ≤ g' r := fun r hr ↦ by
    have hg'0 : g' 0 = 0 := by simp [g', Real.zero_rpow (by linarith : p - 1 ≠ 0)]
    rw [← hg'0]; exact hg'_mono (mem_Ici.mpr le_rfl) hr hr
  have hg_mono : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_cont (by
      rw [interior_Ici]
      exact fun r hr ↦ (hg'_deriv r hr).differentiableAt.differentiableWithinAt)
    rw [interior_Ici]; intro r hr; rw [(hg'_deriv r hr).deriv]
    exact hg'_nn r (Ioi_subset_Ici_self hr)
  have hg0 : g 0 = 0 := by simp [g, Real.zero_rpow (by linarith : p ≠ 0)]
  have hgt_nn : 0 ≤ g t := by
    rw [← hg0]; exact hg_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht_pos.le) ht_pos.le
  have h2A : 1 ≤ (2 : ℝ) ^ (2 - p) * A ^ (p - 1) :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow one_le_two (by linarith)) (Real.one_le_rpow hA (by linarith))
  have hunit : (1 + t) ^ (-(p - 1)) ≤
      1 - (p - 1) * t + (2 : ℝ) ^ (2 - p) * A ^ (p - 1) * t ^ p := by
    have htp : t ^ p ≤ (2 : ℝ) ^ (2 - p) * A ^ (p - 1) * t ^ p :=
      le_mul_of_one_le_left (Real.rpow_nonneg ht_pos.le p) h2A
    dsimp only [g] at hgt_nn; linarith
  have hmul := mul_le_mul_of_nonneg_left hunit (Real.rpow_pos_of_pos hA_pos (-(p - 1))).le
  have hrhs1 : A ^ (-(p - 1)) * ((p - 1) * t) = -(p - 1) * A ^ (-p) * u := by
    dsimp only [t]; rw [hu_eq]
    have hA_negp : A ^ (-(p - 1)) * A⁻¹ = A ^ (-p) := by
      rw [← Real.rpow_neg_one A, ← Real.rpow_add hA_pos, show -(p - 1) + -1 = -p by ring]
    rw [div_eq_mul_inv]; calc A ^ (-(p - 1)) * ((p - 1) * (s * A⁻¹))
        = (p - 1) * (A ^ (-(p - 1)) * A⁻¹) * s := by ring
      _ = -(p - 1) * A ^ (-p) * (-s) := by rw [hA_negp]; ring
  have hrhs2 : A ^ (-(p - 1)) * ((2 : ℝ) ^ (2 - p) * A ^ (p - 1) * t ^ p) =
      (2 : ℝ) ^ (2 - p) * A ^ (-p) * |u| ^ p := by
    have hA_cancel : A ^ (-(p - 1)) * A ^ (p - 1) = 1 := by
      rw [← Real.rpow_add hA_pos, neg_add_cancel, Real.rpow_zero]
    have htp_eq : A ^ (-p) * |u| ^ p = t ^ p := by
      dsimp only [t]; rw [hu_eq, abs_neg, abs_of_pos hs_pos, Real.div_rpow hs_pos.le hA_pos.le,
        Real.rpow_neg hA_pos.le, div_eq_mul_inv]; ring
    calc A ^ (-(p - 1)) * ((2 : ℝ) ^ (2 - p) * A ^ (p - 1) * t ^ p)
        = (2 : ℝ) ^ (2 - p) * (A ^ (-(p - 1)) * A ^ (p - 1)) * t ^ p := by ring
      _ = (2 : ℝ) ^ (2 - p) * (A ^ (-p) * |u| ^ p) := by rw [hA_cancel, mul_one, ← htp_eq]
      _ = (2 : ℝ) ^ (2 - p) * A ^ (-p) * |u| ^ p := by ring
  rw [← hlhs_eq, mul_add, mul_sub, mul_one, hrhs1, hrhs2] at hmul
  linarith

/-- Key scalar inequality 1 for Khan's $L^p$ Dubins–Savage proof: for `1 < p ≤ 2`, `1 ≤ A`, and
`u : ℝ`,
`dubinsSavagePotential p (A - u) ≤
  A ^ (-(p - 1)) + (p - 1) * A ^ (-p) * u + (2 : ℝ) ^ (2 - p) * A ^ (-p) * |u| ^ p`. -/
theorem dubinsSavagePotential_sub_le {p A : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hA : 1 ≤ A)
    (u : ℝ) :
    dubinsSavagePotential p (A - u) ≤
      A ^ (-(p - 1)) + (p - 1) * A ^ (-p) * u + (2 : ℝ) ^ (2 - p) * A ^ (-p) * |u| ^ p := by
  rcases le_or_gt (A - u) 1 with hle1 | hgt1
  · exact dubinsSavagePotential_sub_le_of_le_one hp₁ hp₂ hA hle1
  · rcases le_or_gt (A - u) A with hleA | hgtA
    · exact dubinsSavagePotential_sub_le_mid hp₁ hp₂ hA hgt1 hleA
    · exact dubinsSavagePotential_sub_le_of_gt hp₁ hp₂ hA hgt1 hgtA

/-- Key scalar inequality 2 for Khan's $L^p$ Dubins–Savage proof: for `1 < p`, `1 ≤ B`, and
`0 ≤ s`, setting `A := B + ((2 : ℝ) ^ (2 - p) / (p - 1)) * s`, one has
`A ^ (-(p - 1)) + (2 : ℝ) ^ (2 - p) * A ^ (-p) * s ≤ B ^ (-(p - 1))`. -/
theorem rpow_neg_sub_one_add_le {p B s : ℝ} (hp₁ : 1 < p) (hB : 1 ≤ B) (hs : 0 ≤ s) :
    let A := B + ((2 : ℝ) ^ (2 - p) / (p - 1)) * s
    A ^ (-(p - 1)) + (2 : ℝ) ^ (2 - p) * A ^ (-p) * s ≤ B ^ (-(p - 1)) := by
  intro A
  have hp1_pos : 0 < p - 1 := by linarith
  let x₀ : ℝ := ((2 : ℝ) ^ (2 - p) / (p - 1)) * s
  have hx₀_nn : 0 ≤ x₀ := mul_nonneg (div_nonneg (Real.rpow_nonneg zero_le_two _) hp1_pos.le) hs
  have hA_eq : A = B + x₀ := rfl
  let φ : ℝ → ℝ := fun x ↦ (B + x) ^ (-(p - 1)) + (p - 1) * A ^ (-p) * x
  have hφ_cont : ContinuousOn φ (Icc 0 x₀) :=
    (((continuous_const.add continuous_id).continuousOn).rpow_const fun x hx ↦
      Or.inl (by dsimp; linarith [(mem_Icc.mp hx).1])).add
      (continuous_const.mul continuous_id).continuousOn
  have hφ_deriv : ∀ x ∈ Ioo 0 x₀,
      HasDerivAt φ (-(p - 1) * (B + x) ^ (-p) + (p - 1) * A ^ (-p)) x := fun x hx ↦ by
    have hBx_pos : 0 < B + x := by linarith [(mem_Ioo.mp hx).1]
    have hd1 : HasDerivAt (fun y : ℝ ↦ (B + y) ^ (-(p - 1))) (-(p - 1) * (B + x) ^ (-p)) x := by
      rw [show -p = -(p - 1) - 1 by ring]
      simpa only [Function.comp_def, mul_one] using
        (Real.hasDerivAt_rpow_const (Or.inl hBx_pos.ne')).comp x ((hasDerivAt_id' x).const_add B)
    have hd2 : HasDerivAt (fun y : ℝ ↦ (p - 1) * A ^ (-p) * y) ((p - 1) * A ^ (-p)) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul ((p - 1) * A ^ (-p))
    exact hd1.fun_add hd2
  have hφ_anti : AntitoneOn φ (Icc 0 x₀) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 x₀) hφ_cont (by
      rw [interior_Icc]
      exact fun x hx ↦ (hφ_deriv x hx).differentiableAt.differentiableWithinAt)
    rw [interior_Icc]; intro x hx; rw [(hφ_deriv x hx).deriv]
    have hpow_ge : A ^ (-p) ≤ (B + x) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) (by linarith [hx.2, hA_eq]) (by linarith)
    nlinarith
  have hle := hφ_anti (mem_Icc.mpr ⟨le_rfl, hx₀_nn⟩) (mem_Icc.mpr ⟨hx₀_nn, le_rfl⟩) hx₀_nn
  have hφ0 : φ 0 = B ^ (-(p - 1)) := by simp [φ]
  have hφx₀ : φ x₀ = A ^ (-(p - 1)) + (2 : ℝ) ^ (2 - p) * A ^ (-p) * s := by
    dsimp only [φ, x₀]; rw [← hA_eq]
    rw [show (p - 1) * A ^ (-p) * (((2 : ℝ) ^ (2 - p) / (p - 1)) * s) =
      (2 : ℝ) ^ (2 - p) * A ^ (-p) * s by field_simp [hp1_pos.ne']]
  linarith

end Real

/-! ### Khan (2009) $L^p$ Dubins–Savage maximal inequalities -/

namespace MeasureTheory

section DubinsSavageInequality

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

private lemma dubinsSavage_rhs_at_zero {p a b : ℝ} (ha : a = 0) :
    1 / (1 + dubinsSavageConst p * a * b ^ (1 / (p - 1))) ^ (p - 1) = 1 := by
  simp [ha]

private lemma supermartingale_dubinsSavage_stopped [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hS : Supermartingale S ℱ μ) {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (hint : ∀ i, Integrable (fun ω ↦ |S (i + 1) ω - S i ω| ^ p) μ)
    {V : ℕ → Ω → ℝ} (hV_meas : ∀ i, StronglyMeasurable[ℱ i] (V i))
    (hV_nn : ∀ i, 0 ≤ᵐ[μ] V i)
    (hV_bound : ∀ i, μ[fun ω ↦ |S (i + 1) ω - S i ω| ^ p | ℱ i] ≤ᵐ[μ] V i)
    {b γ : ℝ} (hb : 0 < b) (hγ_pos : 0 < γ)
    (hγ_id : γ * b = ((2 : ℝ) ^ (2 - p) / (p - 1)) * γ ^ p)
    (W : ℕ → Ω → ℝ) (hW_adp : StronglyAdapted ℱ W)
    (hW_step : ∀ t ω, W (t + 1) ω = W t ω + γ * b * V t ω - γ * (S (t + 1) ω - S t ω)) :
    let τ := hittingAfter W (Set.Iic 0) 0
    Supermartingale (fun t ω ↦ Real.dubinsSavagePotential p (1 + stoppedProcess W τ t ω)) ℱ μ := by
  intro τ
  have hτ : IsStoppingTime ℱ τ := hW_adp.adapted.isStoppingTime_hittingAfter measurableSet_Iic
  let Z : ℕ → Ω → ℝ := fun t ω ↦ Real.dubinsSavagePotential p (1 + stoppedProcess W τ t ω)
  have hZ_adp : StronglyAdapted ℱ Z := fun t ↦
    (Real.continuous_dubinsSavagePotential p).comp_stronglyMeasurable
      (stronglyMeasurable_const.add ((hW_adp.stoppedProcess_of_discrete hτ) t))
  have hZ_int : ∀ t, Integrable (Z t) μ := fun t ↦
    Integrable.of_bound ((hZ_adp t).mono (ℱ.le t)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.dubinsSavagePotential_nonneg p _)]
        exact Real.dubinsSavagePotential_le_one hp₁.le _)
  refine supermartingale_nat hZ_adp hZ_int fun t ↦ ?_
  let E : Set Ω := {ω | τ ω ≤ t}
  have hE_meas : MeasurableSet[ℱ t] E := hτ t
  let B : Ω → ℝ := fun ω ↦ 1 + W t ω
  let A : Ω → ℝ := fun ω ↦ B ω + γ * b * V t ω
  let Abar : Ω → ℝ := fun ω ↦ max 1 (A ω)
  have hA_meas : StronglyMeasurable[ℱ t] A :=
    (stronglyMeasurable_const.add (hW_adp t)).add ((hV_meas t).const_mul (γ * b))
  have hAbar_rpow_meas : ∀ q : ℝ, StronglyMeasurable[ℱ t] (fun ω ↦ (Abar ω) ^ q) := fun q ↦
    ((continuous_const.max continuous_id).rpow_const fun x ↦
      Or.inl (by dsimp; linarith [le_max_left 1 x])).comp_stronglyMeasurable hA_meas
  let c₀ : Ω → ℝ := fun ω ↦
    E.indicator (fun ω' ↦ Z t ω') ω + Eᶜ.indicator (fun ω' ↦ (Abar ω') ^ (-(p - 1))) ω
  let c₁ : Ω → ℝ := fun ω ↦ Eᶜ.indicator (fun ω' ↦ (p - 1) * γ * (Abar ω') ^ (-p)) ω
  let c₂ : Ω → ℝ := fun ω ↦
    Eᶜ.indicator (fun ω' ↦ (2 : ℝ) ^ (2 - p) * γ ^ p * (Abar ω') ^ (-p)) ω
  have hc₀_meas : StronglyMeasurable[ℱ t] c₀ :=
    ((hZ_adp t).indicator hE_meas).add ((hAbar_rpow_meas (-(p - 1))).indicator hE_meas.compl)
  have hc₁_meas : StronglyMeasurable[ℱ t] c₁ :=
    ((hAbar_rpow_meas (-p)).const_mul ((p - 1) * γ)).indicator hE_meas.compl
  have hc₂_meas : StronglyMeasurable[ℱ t] c₂ :=
    ((hAbar_rpow_meas (-p)).const_mul ((2 : ℝ) ^ (2 - p) * γ ^ p)).indicator hE_meas.compl
  have hAbar_p_bdd : ∀ ω, 0 ≤ (Abar ω) ^ (-p) ∧ (Abar ω) ^ (-p) ≤ 1 := fun ω ↦
    ⟨Real.rpow_nonneg (lt_of_lt_of_le zero_lt_one (le_max_left 1 (A ω))).le _,
      Real.rpow_le_one_of_one_le_of_nonpos (le_max_left 1 (A ω)) (by linarith)⟩
  have hAbar_p1_bdd : ∀ ω, 0 ≤ (Abar ω) ^ (-(p - 1)) ∧ (Abar ω) ^ (-(p - 1)) ≤ 1 := fun ω ↦
    ⟨Real.rpow_nonneg (lt_of_lt_of_le zero_lt_one (le_max_left 1 (A ω))).le _,
      Real.rpow_le_one_of_one_le_of_nonpos (le_max_left 1 (A ω)) (by linarith)⟩
  have hc₀_int : Integrable c₀ μ := by
    refine Integrable.of_bound (hc₀_meas.mono (ℱ.le t)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hω : ω ∈ E
    · simp only [c₀, Set.indicator_of_mem hω,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω), add_zero]
      rw [abs_of_nonneg (Real.dubinsSavagePotential_nonneg p _)]
      exact Real.dubinsSavagePotential_le_one hp₁.le _
    · simp only [c₀, Set.indicator_of_notMem hω, Set.indicator_of_mem (Set.mem_compl hω),
        zero_add, abs_of_nonneg (hAbar_p1_bdd ω).1]
      exact (hAbar_p1_bdd ω).2
  let ΔS : Ω → ℝ := fun ω ↦ S (t + 1) ω - S t ω
  have hΔS_int : Integrable ΔS μ := (hS.integrable (t + 1)).sub (hS.integrable t)
  have hc₁Δ_int : Integrable (c₁ * ΔS) μ := by
    refine hΔS_int.bdd_mul (c := (p - 1) * γ)
      (hc₁_meas.mono (ℱ.le t)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hω : ω ∈ E
    · simp only [c₁, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω), abs_zero]
      exact mul_nonneg (by linarith) hγ_pos.le
    · simp only [c₁, Set.indicator_of_mem (Set.mem_compl hω)]
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) hγ_pos.le) (hAbar_p_bdd ω).1)]
      exact mul_le_of_le_one_right (mul_nonneg (by linarith) hγ_pos.le) (hAbar_p_bdd ω).2
  have hc₂Δ_int : Integrable (fun ω ↦ c₂ ω * |ΔS ω| ^ p) μ := by
    refine (hint t).bdd_mul (c := (2 : ℝ) ^ (2 - p) * γ ^ p)
      (hc₂_meas.mono (ℱ.le t)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hω : ω ∈ E
    · simp only [c₂, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω), abs_zero]
      exact mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hγ_pos.le _)
    · simp only [c₂, Set.indicator_of_mem (Set.mem_compl hω)]
      rw [abs_of_nonneg (mul_nonneg
        (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hγ_pos.le _))
        (hAbar_p_bdd ω).1)]
      exact mul_le_of_le_one_right
        (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hγ_pos.le _))
        (hAbar_p_bdd ω).2
  have hpt : ∀ᵐ ω ∂μ, Z (t + 1) ω ≤ c₀ ω + c₁ ω * ΔS ω + c₂ ω * |ΔS ω| ^ p := by
    filter_upwards [hV_nn t] with ω hVt
    by_cases hω : ω ∈ E
    · have hst : stoppedProcess W τ (t + 1) ω = stoppedProcess W τ t ω := by
        rw [stoppedProcess_eq_of_ge (i := t + 1)
            (hω.trans (WithTop.coe_le_coe.mpr (Nat.le_succ t))),
          stoppedProcess_eq_of_ge (i := t) hω]
      simp only [c₀, c₁, c₂, Set.indicator_of_mem hω,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω), add_zero, zero_mul, Z, hst, le_rfl]
    · have ht_lt_τ : (t : WithTop ℕ) < τ ω := lt_of_not_ge hω
      have ht1_le_τ : ((t + 1 : ℕ) : WithTop ℕ) ≤ τ ω := by
        rcases eq_or_ne (τ ω) ⊤ with htop | hne
        · rw [htop]; exact le_top
        · lift τ ω to ℕ using hne with k hk
          exact WithTop.coe_le_coe.mpr (WithTop.coe_lt_coe.mp ht_lt_τ)
      have hW_pos : 0 < W t ω :=
        lt_of_not_ge (notMem_of_lt_hittingAfter ht_lt_τ (Nat.zero_le t))
      have hVt_nn : 0 ≤ V t ω := hVt
      have hA_ge1 : 1 ≤ A ω := by
        have hγb_nn : 0 ≤ γ * b := mul_nonneg hγ_pos.le hb.le
        dsimp only [A, B]; nlinarith
      have hAbar_eq : Abar ω = A ω := max_eq_right hA_ge1
      have hW_step' : 1 + W (t + 1) ω = A ω - γ * ΔS ω := by
        dsimp only [A, B, ΔS]; rw [hW_step t ω]; ring
      have hZ_eq : Z (t + 1) ω = Real.dubinsSavagePotential p (A ω - γ * ΔS ω) := by
        simp only [Z, stoppedProcess_eq_of_le (i := t + 1) ht1_le_τ, hW_step']
      have habs_γ : |γ * ΔS ω| ^ p = γ ^ p * |ΔS ω| ^ p := by
        rw [abs_mul, abs_of_pos hγ_pos, Real.mul_rpow hγ_pos.le (abs_nonneg _)]
      rw [hZ_eq]
      simp only [c₀, c₁, c₂, Set.indicator_of_notMem hω,
        Set.indicator_of_mem (Set.mem_compl hω), zero_add]
      rw [hAbar_eq]
      calc Real.dubinsSavagePotential p (A ω - γ * ΔS ω)
          ≤ A ω ^ (-(p - 1)) + (p - 1) * A ω ^ (-p) * (γ * ΔS ω) +
              (2 : ℝ) ^ (2 - p) * A ω ^ (-p) * |γ * ΔS ω| ^ p :=
            Real.dubinsSavagePotential_sub_le hp₁ hp₂ hA_ge1 (γ * ΔS ω)
        _ = A ω ^ (-(p - 1)) + (p - 1) * γ * A ω ^ (-p) * ΔS ω +
              (2 : ℝ) ^ (2 - p) * γ ^ p * A ω ^ (-p) * |ΔS ω| ^ p := by rw [habs_γ]; ring
  let RHS : Ω → ℝ := fun ω ↦ c₀ ω + c₁ ω * ΔS ω + c₂ ω * |ΔS ω| ^ p
  have hce_mono : μ[Z (t + 1) | ℱ t] ≤ᵐ[μ] μ[RHS | ℱ t] :=
    condExp_mono (hZ_int (t + 1)) ((hc₀_int.add hc₁Δ_int).add hc₂Δ_int) hpt
  have hce_add1 := condExp_add (hc₀_int.add hc₁Δ_int) hc₂Δ_int (ℱ t)
  have hce_add2 := condExp_add hc₀_int hc₁Δ_int (ℱ t)
  have hce_c₀ : μ[c₀ | ℱ t] = c₀ := condExp_of_stronglyMeasurable (ℱ.le t) hc₀_meas hc₀_int
  have hce_c₁ := condExp_mul_of_stronglyMeasurable_left hc₁_meas hc₁Δ_int hΔS_int
  have hce_c₂ := condExp_mul_of_stronglyMeasurable_left hc₂_meas hc₂Δ_int (hint t)
  have hΔS_le : μ[ΔS | ℱ t] ≤ᵐ[μ] 0 := by
    have hsub := condExp_sub (hS.integrable (t + 1)) (hS.integrable t) (ℱ t)
    have hSt := condExp_of_stronglyMeasurable (ℱ.le t) (hS.stronglyMeasurable t) (hS.integrable t)
    filter_upwards [hsub, hS.condExp_ae_le (Nat.le_succ t)] with ω hs hle
    change μ[S (t + 1) - S t | ℱ t] ω ≤ 0
    rw [hs, Pi.sub_apply, hSt]
    have hle' : μ[S (t + 1) | ℱ t] ω ≤ S t ω := hle
    linarith
  filter_upwards [hce_mono, hce_add1, hce_add2, hce_c₁, hce_c₂, hΔS_le, hV_bound t,
    hV_nn t] with ω hm ha1 ha2 hc1 hc2 hΔ hVb hVn
  change μ[ΔS | ℱ t] ω ≤ 0 at hΔ
  change 0 ≤ V t ω at hVn
  have hRHS_val : μ[RHS | ℱ t] ω =
      c₀ ω + c₁ ω * μ[ΔS | ℱ t] ω + c₂ ω * μ[fun ω' ↦ |ΔS ω'| ^ p | ℱ t] ω := by
    have hrhs_eq : RHS = c₀ + c₁ * ΔS + c₂ * fun ω' ↦ |ΔS ω'| ^ p := rfl
    rw [hrhs_eq]
    have ha1' : μ[c₀ + c₁ * ΔS + c₂ * fun ω' ↦ |ΔS ω'| ^ p | ℱ t] ω =
        μ[c₀ + c₁ * ΔS | ℱ t] ω + μ[c₂ * fun ω' ↦ |ΔS ω'| ^ p | ℱ t] ω := ha1
    have ha2' : μ[c₀ + c₁ * ΔS | ℱ t] ω = μ[c₀ | ℱ t] ω + μ[c₁ * ΔS | ℱ t] ω := ha2
    rw [ha1', ha2', hce_c₀, hc1, hc2, Pi.mul_apply, Pi.mul_apply]
  have hc₁_nn : 0 ≤ c₁ ω := by
    by_cases hω : ω ∈ E
    · simp [c₁, hω]
    · simp only [c₁, Set.indicator_of_mem (Set.mem_compl hω)]
      exact mul_nonneg (mul_nonneg (by linarith) hγ_pos.le) (hAbar_p_bdd ω).1
  have hc₂_nn : 0 ≤ c₂ ω := by
    by_cases hω : ω ∈ E
    · simp [c₂, hω]
    · simp only [c₂, Set.indicator_of_mem (Set.mem_compl hω)]
      exact mul_nonneg
        (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hγ_pos.le _))
        (hAbar_p_bdd ω).1
  have hterm1 : c₁ ω * μ[ΔS | ℱ t] ω ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc₁_nn hΔ
  have hterm2 : c₂ ω * μ[fun ω' ↦ |ΔS ω'| ^ p | ℱ t] ω ≤ c₂ ω * V t ω :=
    mul_le_mul_of_nonneg_left hVb hc₂_nn
  have hcomb : μ[Z (t + 1) | ℱ t] ω ≤ c₀ ω + c₂ ω * V t ω := by rw [hRHS_val] at hm; linarith
  by_cases hω : ω ∈ E
  · have h0 : c₀ ω = Z t ω := by simp [c₀, hω]
    have h2 : c₂ ω = 0 := by simp [c₂, hω]
    rw [h0, h2, zero_mul, add_zero] at hcomb; exact hcomb
  · have ht_lt_τ : (t : WithTop ℕ) < τ ω := lt_of_not_ge hω
    have hW_pos : 0 < W t ω := lt_of_not_ge (notMem_of_lt_hittingAfter ht_lt_τ (Nat.zero_le t))
    have hB_ge1 : 1 ≤ B ω := by dsimp only [B]; linarith
    have hVt_nn : 0 ≤ V t ω := hVn
    have hA_ge1 : 1 ≤ A ω := by
      have hγb_nn : 0 ≤ γ * b := mul_nonneg hγ_pos.le hb.le
      dsimp only [A]; nlinarith
    have hAbar_eq : Abar ω = A ω := max_eq_right hA_ge1
    have hZ_eq : Z t ω = (B ω) ^ (-(p - 1)) := by
      change Real.dubinsSavagePotential p (1 + stoppedProcess W τ t ω) = (B ω) ^ (-(p - 1))
      rw [stoppedProcess_eq_of_le (i := t) ht_lt_τ.le]
      exact Real.dubinsSavagePotential_of_one_le p hB_ge1
    have hc₀_eq : c₀ ω = A ω ^ (-(p - 1)) := by simp [c₀, hω, hAbar_eq]
    have hc₂_eq : c₂ ω * V t ω = (2 : ℝ) ^ (2 - p) * A ω ^ (-p) * (γ ^ p * V t ω) := by
      simp only [c₂, Set.indicator_of_mem (Set.mem_compl hω), hAbar_eq]; ring
    have hA_rew : A ω = B ω + ((2 : ℝ) ^ (2 - p) / (p - 1)) * (γ ^ p * V t ω) := by
      dsimp only [A]; rw [hγ_id]; ring
    have hscal2 := Real.rpow_neg_sub_one_add_le hp₁ hB_ge1
      (mul_nonneg (Real.rpow_nonneg hγ_pos.le p) hVt_nn)
    rw [← hA_rew] at hscal2; rw [hc₀_eq, hc₂_eq] at hcomb
    exact (hcomb.trans hscal2).trans hZ_eq.symm.le

private lemma dubinsSavage_core_stopping [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hS : Supermartingale S ℱ μ) {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (hint : ∀ i, Integrable (fun ω ↦ |S (i + 1) ω - S i ω| ^ p) μ)
    {V : ℕ → Ω → ℝ} (hV_meas : ∀ i, StronglyMeasurable[ℱ i] (V i))
    (hV_nn : ∀ i, 0 ≤ᵐ[μ] V i)
    (hV_bound : ∀ i, μ[fun ω ↦ |S (i + 1) ω - S i ω| ^ p | ℱ i] ≤ᵐ[μ] V i)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    μ.real {ω | ∃ t : ℕ, a + b * ∑ i ∈ Finset.range t, V i ω ≤ S t ω - S 0 ω} ≤
      1 / (1 + dubinsSavageConst p * a * b ^ (1 / (p - 1))) ^ (p - 1) := by
  let γ : ℝ := dubinsSavageConst p * b ^ (1 / (p - 1))
  have hγ_pos : 0 < γ := mul_pos (dubinsSavageConst_pos hp₁) (Real.rpow_pos_of_pos hb _)
  have hγ_id : γ * b = ((2 : ℝ) ^ (2 - p) / (p - 1)) * γ ^ p :=
    dubinsSavageConst_mul_rpow_eq hp₁ hb.le
  let W : ℕ → Ω → ℝ := fun t ω ↦
    γ * (a + b * ∑ i ∈ Finset.range t, V i ω - (S t ω - S 0 ω))
  have hW_adp : StronglyAdapted ℱ W := fun t ↦ by
    have hVsum : StronglyMeasurable[ℱ t] (fun ω ↦ ∑ i ∈ Finset.range t, V i ω) := by
      rw [show (fun ω ↦ ∑ i ∈ Finset.range t, V i ω) = ∑ i ∈ Finset.range t, V i by ext ω; simp]
      exact Finset.stronglyMeasurable_sum _ fun i hi ↦
        (hV_meas i).mono (ℱ.mono (Nat.le_of_lt (Finset.mem_range.mp hi)))
    exact (((stronglyMeasurable_const.add (hVsum.const_mul b)).sub
      ((hS.stronglyMeasurable t).sub
        ((hS.stronglyMeasurable 0).mono (ℱ.mono (Nat.zero_le t))))).const_mul γ)
  have hW_step : ∀ t ω, W (t + 1) ω = W t ω + γ * b * V t ω - γ * (S (t + 1) ω - S t ω) :=
    fun t ω ↦ by dsimp only [W]; rw [Finset.sum_range_succ]; ring
  let τ : Ω → WithTop ℕ := hittingAfter W (Set.Iic 0) 0
  let Z : ℕ → Ω → ℝ := fun t ω ↦ Real.dubinsSavagePotential p (1 + stoppedProcess W τ t ω)
  have hZ_sup : Supermartingale Z ℱ μ :=
    supermartingale_dubinsSavage_stopped hS hp₁ hp₂ hint hV_meas hV_nn hV_bound hb hγ_pos hγ_id
      W hW_adp hW_step
  have hville := hZ_sup.measureReal_exists_ge_le_div
    (fun t ↦ ae_of_all _ fun ω ↦ Real.dubinsSavagePotential_nonneg p _) zero_lt_one
  rw [div_one] at hville
  have hZ0_eq : ∀ ω, Z 0 ω = 1 / (1 + γ * a) ^ (p - 1) := fun ω ↦ by
    have hW0 : W 0 ω = γ * a := by simp [W]
    have h1W0 : 1 ≤ 1 + W 0 ω := by rw [hW0]; linarith [mul_pos hγ_pos ha]
    change Real.dubinsSavagePotential p (1 + stoppedProcess W τ 0 ω) = 1 / (1 + γ * a) ^ (p - 1)
    rw [stoppedProcess_eq_of_le (i := 0) (le_hittingAfter ω),
      Real.dubinsSavagePotential_of_one_le p h1W0, hW0,
      Real.rpow_neg (by linarith [mul_pos hγ_pos ha] : 0 ≤ 1 + γ * a), one_div]
  have hint0 : ∫ ω, Z 0 ω ∂μ = 1 / (1 + γ * a) ^ (p - 1) := by
    simp_rw [hZ0_eq]; rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [hint0] at hville
  have hsub : {ω | ∃ t : ℕ, a + b * ∑ i ∈ Finset.range t, V i ω ≤ S t ω - S 0 ω} ⊆
      {ω | ∃ t : ℕ, (1 : ℝ) ≤ Z t ω} := by
    rintro ω ⟨t, ht⟩
    have hWt_le : W t ω ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hγ_pos.le (sub_nonpos.mpr ht)
    have hτ_le : τ ω ≤ t := hittingAfter_le_of_mem (Nat.zero_le t) hWt_le
    have hW_stopped_le : stoppedProcess W τ t ω ≤ 0 := by
      rw [stoppedProcess_eq_of_ge (i := t) hτ_le]
      exact hittingAfter_mem_set_of_ne_top (ne_top_of_le_ne_top WithTop.coe_ne_top hτ_le)
    exact ⟨t, (Real.dubinsSavagePotential_of_le_one p (by linarith)).ge⟩
  rw [show γ * a = dubinsSavageConst p * a * b ^ (1 / (p - 1)) by dsimp only [γ]; ring] at hville
  exact (measureReal_mono hsub).trans hville

/-- **Khan's (2009) $L^p$ Dubins–Savage time-uniform maximal inequality for supermartingales**
(`1 < p ≤ 2`, general `ℱ`-predictable dominator): on a probability space, for any `0 ≤ a`, `0 < b`,
and nonnegative `ℱ i`-strongly measurable sequence `V i` satisfying
`μ[fun ω ↦ |S (i + 1) ω - S i ω| ^ p | ℱ i] ≤ᵐ[μ] V i`,
`μ.real {ω | ∃ t : ℕ, a + b * ∑ i ∈ Finset.range t, V i ω ≤ S t ω - S 0 ω} ≤
  1 / (1 + dubinsSavageConst p * a * b ^ (1 / (p - 1))) ^ (p - 1)`. -/
theorem Supermartingale.measureReal_exists_sub_ge_add_sum_le_dubinsSavage [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hS : Supermartingale S ℱ μ) {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (hint : ∀ i, Integrable (fun ω ↦ |S (i + 1) ω - S i ω| ^ p) μ)
    {V : ℕ → Ω → ℝ} (hV_meas : ∀ i, StronglyMeasurable[ℱ i] (V i))
    (hV_nn : ∀ i, 0 ≤ᵐ[μ] V i)
    (hV_bound : ∀ i, μ[fun ω ↦ |S (i + 1) ω - S i ω| ^ p | ℱ i] ≤ᵐ[μ] V i)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    μ.real {ω | ∃ t : ℕ, a + b * ∑ i ∈ Finset.range t, V i ω ≤ S t ω - S 0 ω} ≤
      1 / (1 + dubinsSavageConst p * a * b ^ (1 / (p - 1))) ^ (p - 1) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [dubinsSavage_rhs_at_zero rfl]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  · exact dubinsSavage_core_stopping hS hp₁ hp₂ hint hV_meas hV_nn hV_bound ha_pos hb

/-- Positive-time (`∃ t ≥ 1`) form of Khan's $L^p$ Dubins–Savage maximal inequality for
supermartingales (`1 < p ≤ 2`). -/
theorem Supermartingale.measureReal_exists_pos_sub_ge_add_sum_le_dubinsSavage
    [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hS : Supermartingale S ℱ μ) {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (hint : ∀ i, Integrable (fun ω ↦ |S (i + 1) ω - S i ω| ^ p) μ)
    {V : ℕ → Ω → ℝ} (hV_meas : ∀ i, StronglyMeasurable[ℱ i] (V i))
    (hV_nn : ∀ i, 0 ≤ᵐ[μ] V i)
    (hV_bound : ∀ i, μ[fun ω ↦ |S (i + 1) ω - S i ω| ^ p | ℱ i] ≤ᵐ[μ] V i)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    μ.real {ω | ∃ t ≥ 1, a + b * ∑ i ∈ Finset.range t, V i ω ≤ S t ω - S 0 ω} ≤
      1 / (1 + dubinsSavageConst p * a * b ^ (1 / (p - 1))) ^ (p - 1) := by
  have hsub : {ω | ∃ t ≥ 1, a + b * ∑ i ∈ Finset.range t, V i ω ≤ S t ω - S 0 ω} ⊆
      {ω | ∃ t : ℕ, a + b * ∑ i ∈ Finset.range t, V i ω ≤ S t ω - S 0 ω} :=
    fun _ ⟨t, _, ht⟩ ↦ ⟨t, ht⟩
  exact (measureReal_mono hsub).trans
    (hS.measureReal_exists_sub_ge_add_sum_le_dubinsSavage hp₁ hp₂ hint hV_meas hV_nn hV_bound ha hb)

/-- Fixed-time (`t : ℕ`) form of Khan's $L^p$ Dubins–Savage maximal inequality for
supermartingales (`1 < p ≤ 2`). -/
theorem Supermartingale.measureReal_sub_ge_add_sum_le_dubinsSavage [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hS : Supermartingale S ℱ μ) {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (hint : ∀ i, Integrable (fun ω ↦ |S (i + 1) ω - S i ω| ^ p) μ)
    {V : ℕ → Ω → ℝ} (hV_meas : ∀ i, StronglyMeasurable[ℱ i] (V i))
    (hV_nn : ∀ i, 0 ≤ᵐ[μ] V i)
    (hV_bound : ∀ i, μ[fun ω ↦ |S (i + 1) ω - S i ω| ^ p | ℱ i] ≤ᵐ[μ] V i)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (t : ℕ) :
    μ.real {ω | a + b * ∑ i ∈ Finset.range t, V i ω ≤ S t ω - S 0 ω} ≤
      1 / (1 + dubinsSavageConst p * a * b ^ (1 / (p - 1))) ^ (p - 1) := by
  have hsub : {ω | a + b * ∑ i ∈ Finset.range t, V i ω ≤ S t ω - S 0 ω} ⊆
      {ω | ∃ s : ℕ, a + b * ∑ i ∈ Finset.range s, V i ω ≤ S s ω - S 0 ω} :=
    fun _ ht ↦ ⟨t, ht⟩
  exact (measureReal_mono hsub).trans
    (hS.measureReal_exists_sub_ge_add_sum_le_dubinsSavage hp₁ hp₂ hint hV_meas hV_nn hV_bound ha hb)

/-! ### Martingale, two-sided, conditional-moment, and martingale-difference corollaries -/

/-- One-sided time-uniform $L^p$ Dubins–Savage maximal inequality for martingales (`1 < p ≤ 2`). -/
theorem Martingale.measureReal_exists_sub_ge_add_sum_le_dubinsSavage [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hS : Martingale S ℱ μ) {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (hint : ∀ i, Integrable (fun ω ↦ |S (i + 1) ω - S i ω| ^ p) μ)
    {V : ℕ → Ω → ℝ} (hV_meas : ∀ i, StronglyMeasurable[ℱ i] (V i))
    (hV_nn : ∀ i, 0 ≤ᵐ[μ] V i)
    (hV_bound : ∀ i, μ[fun ω ↦ |S (i + 1) ω - S i ω| ^ p | ℱ i] ≤ᵐ[μ] V i)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    μ.real {ω | ∃ t : ℕ, a + b * ∑ i ∈ Finset.range t, V i ω ≤ S t ω - S 0 ω} ≤
      1 / (1 + dubinsSavageConst p * a * b ^ (1 / (p - 1))) ^ (p - 1) :=
  hS.supermartingale.measureReal_exists_sub_ge_add_sum_le_dubinsSavage
    hp₁ hp₂ hint hV_meas hV_nn hV_bound ha hb

/-- Two-sided time-uniform $L^p$ Dubins–Savage maximal inequality for martingales (`1 < p ≤ 2`):
`μ.real {ω | ∃ t : ℕ, a + b * ∑ i ∈ Finset.range t, V i ω ≤ |S t ω - S 0 ω|} ≤
  2 / (1 + dubinsSavageConst p * a * b ^ (1 / (p - 1))) ^ (p - 1)`. -/
theorem Martingale.measureReal_exists_abs_sub_ge_add_sum_le_dubinsSavage [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hS : Martingale S ℱ μ) {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (hint : ∀ i, Integrable (fun ω ↦ |S (i + 1) ω - S i ω| ^ p) μ)
    {V : ℕ → Ω → ℝ} (hV_meas : ∀ i, StronglyMeasurable[ℱ i] (V i))
    (hV_nn : ∀ i, 0 ≤ᵐ[μ] V i)
    (hV_bound : ∀ i, μ[fun ω ↦ |S (i + 1) ω - S i ω| ^ p | ℱ i] ≤ᵐ[μ] V i)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    μ.real {ω | ∃ t : ℕ, a + b * ∑ i ∈ Finset.range t, V i ω ≤ |S t ω - S 0 ω|} ≤
      2 / (1 + dubinsSavageConst p * a * b ^ (1 / (p - 1))) ^ (p - 1) := by
  have hint_neg : ∀ i, Integrable (fun ω ↦ |(-S) (i + 1) ω - (-S) i ω| ^ p) μ := fun i ↦ by
    simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hint i
  have hV_bound_neg : ∀ i, μ[fun ω ↦ |(-S) (i + 1) ω - (-S) i ω| ^ p | ℱ i] ≤ᵐ[μ] V i :=
    fun i ↦ by simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hV_bound i
  have hupper := hS.supermartingale.measureReal_exists_sub_ge_add_sum_le_dubinsSavage
    hp₁ hp₂ hint hV_meas hV_nn hV_bound ha hb
  have hlower := hS.neg.supermartingale.measureReal_exists_sub_ge_add_sum_le_dubinsSavage
    hp₁ hp₂ hint_neg hV_meas hV_nn hV_bound_neg ha hb
  have hsub : {ω | ∃ t : ℕ, a + b * ∑ i ∈ Finset.range t, V i ω ≤ |S t ω - S 0 ω|} ⊆
      {ω | ∃ t : ℕ, a + b * ∑ i ∈ Finset.range t, V i ω ≤ S t ω - S 0 ω} ∪
        {ω | ∃ t : ℕ, a + b * ∑ i ∈ Finset.range t, V i ω ≤ (-S) t ω - (-S) 0 ω} := by
    rintro ω ⟨t, ht⟩
    rcases le_abs.mp ht with hpos | hneg
    · exact Or.inl ⟨t, hpos⟩
    · refine Or.inr ⟨t, ?_⟩; simp only [Pi.neg_apply, neg_sub_neg]; linarith
  calc μ.real {ω | ∃ t : ℕ, a + b * ∑ i ∈ Finset.range t, V i ω ≤ |S t ω - S 0 ω|}
      ≤ μ.real {ω | ∃ t : ℕ, a + b * ∑ i ∈ Finset.range t, V i ω ≤ S t ω - S 0 ω} +
          μ.real {ω | ∃ t : ℕ, a + b * ∑ i ∈ Finset.range t, V i ω ≤ (-S) t ω - (-S) 0 ω} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ 2 / (1 + dubinsSavageConst p * a * b ^ (1 / (p - 1))) ^ (p - 1) := by
        have h2 : (1 : ℝ) / (1 + dubinsSavageConst p * a * b ^ (1 / (p - 1))) ^ (p - 1) +
            1 / (1 + dubinsSavageConst p * a * b ^ (1 / (p - 1))) ^ (p - 1) =
            2 / (1 + dubinsSavageConst p * a * b ^ (1 / (p - 1))) ^ (p - 1) := by ring
        linarith

/-- Exact conditional $p$-th moment specialization of Khan's $L^p$ Dubins–Savage inequality for a
supermartingale `S` (`1 < p ≤ 2`). -/
theorem Supermartingale.measureReal_exists_sub_ge_add_condExp_le_dubinsSavage
    [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hS : Supermartingale S ℱ μ) {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (hint : ∀ i, Integrable (fun ω ↦ |S (i + 1) ω - S i ω| ^ p) μ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    μ.real {ω | ∃ t : ℕ, a + b * ∑ i ∈ Finset.range t,
        μ[fun ω' ↦ |S (i + 1) ω' - S i ω'| ^ p | ℱ i] ω ≤ S t ω - S 0 ω} ≤
      1 / (1 + dubinsSavageConst p * a * b ^ (1 / (p - 1))) ^ (p - 1) :=
  hS.measureReal_exists_sub_ge_add_sum_le_dubinsSavage hp₁ hp₂ hint
    (fun _ ↦ stronglyMeasurable_condExp)
    (fun _ ↦ condExp_nonneg (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p))
    (fun _ ↦ EventuallyLE.rfl) ha hb

/-- Zero-initial-value (`S 0 =ᵐ[μ] 0`) time-uniform conditional $p$-th moment Dubins–Savage
inequality for supermartingales (`1 < p ≤ 2`). -/
theorem Supermartingale.measureReal_exists_ge_add_condExp_le_dubinsSavage
    [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hS : Supermartingale S ℱ μ) (hS0 : S 0 =ᵐ[μ] 0)
    {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (hint : ∀ i, Integrable (fun ω ↦ |S (i + 1) ω - S i ω| ^ p) μ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    μ.real {ω | ∃ t : ℕ, a + b * ∑ i ∈ Finset.range t,
        μ[fun ω' ↦ |S (i + 1) ω' - S i ω'| ^ p | ℱ i] ω ≤ S t ω} ≤
      1 / (1 + dubinsSavageConst p * a * b ^ (1 / (p - 1))) ^ (p - 1) := by
  have hcongr : {ω | ∃ t : ℕ, a + b * ∑ i ∈ Finset.range t,
        μ[fun ω' ↦ |S (i + 1) ω' - S i ω'| ^ p | ℱ i] ω ≤ S t ω} =ᵐ[μ]
      {ω | ∃ t : ℕ, a + b * ∑ i ∈ Finset.range t,
        μ[fun ω' ↦ |S (i + 1) ω' - S i ω'| ^ p | ℱ i] ω ≤ S t ω - S 0 ω} := by
    filter_upwards [hS0] with ω hω
    have h0 : S 0 ω = 0 := hω
    simp only [h0, sub_zero]
  rw [measureReal_congr hcongr]
  exact hS.measureReal_exists_sub_ge_add_condExp_le_dubinsSavage hp₁ hp₂ hint ha hb

/-- Zero-initial-value (`S 0 =ᵐ[μ] 0`) fixed-time (`t : ℕ`) conditional $p$-th moment
Dubins–Savage inequality for supermartingales (`1 < p ≤ 2`). -/
theorem Supermartingale.measureReal_ge_add_condExp_le_dubinsSavage [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hS : Supermartingale S ℱ μ) (hS0 : S 0 =ᵐ[μ] 0)
    {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (hint : ∀ i, Integrable (fun ω ↦ |S (i + 1) ω - S i ω| ^ p) μ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (t : ℕ) :
    μ.real {ω | a + b * ∑ i ∈ Finset.range t,
        μ[fun ω' ↦ |S (i + 1) ω' - S i ω'| ^ p | ℱ i] ω ≤ S t ω} ≤
      1 / (1 + dubinsSavageConst p * a * b ^ (1 / (p - 1))) ^ (p - 1) := by
  have hsub : {ω | a + b * ∑ i ∈ Finset.range t,
        μ[fun ω' ↦ |S (i + 1) ω' - S i ω'| ^ p | ℱ i] ω ≤ S t ω} ⊆
      {ω | ∃ s : ℕ, a + b * ∑ i ∈ Finset.range s,
        μ[fun ω' ↦ |S (i + 1) ω' - S i ω'| ^ p | ℱ i] ω ≤ S s ω} :=
    fun _ ht ↦ ⟨t, ht⟩
  exact (measureReal_mono hsub).trans
    (hS.measureReal_exists_ge_add_condExp_le_dubinsSavage hS0 hp₁ hp₂ hint ha hb)

/-- Zero-initial-value (`S 0 =ᵐ[μ] 0`) two-sided time-uniform conditional $p$-th moment
Dubins–Savage inequality for martingales (`1 < p ≤ 2`). -/
theorem Martingale.measureReal_exists_abs_ge_add_condExp_le_dubinsSavage [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hS : Martingale S ℱ μ) (hS0 : S 0 =ᵐ[μ] 0)
    {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (hint : ∀ i, Integrable (fun ω ↦ |S (i + 1) ω - S i ω| ^ p) μ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    μ.real {ω | ∃ t : ℕ, a + b * ∑ i ∈ Finset.range t,
        μ[fun ω' ↦ |S (i + 1) ω' - S i ω'| ^ p | ℱ i] ω ≤ |S t ω|} ≤
      2 / (1 + dubinsSavageConst p * a * b ^ (1 / (p - 1))) ^ (p - 1) := by
  have hcongr : {ω | ∃ t : ℕ, a + b * ∑ i ∈ Finset.range t,
        μ[fun ω' ↦ |S (i + 1) ω' - S i ω'| ^ p | ℱ i] ω ≤ |S t ω|} =ᵐ[μ]
      {ω | ∃ t : ℕ, a + b * ∑ i ∈ Finset.range t,
        μ[fun ω' ↦ |S (i + 1) ω' - S i ω'| ^ p | ℱ i] ω ≤ |S t ω - S 0 ω|} := by
    filter_upwards [hS0] with ω hω
    have h0 : S 0 ω = 0 := hω
    simp only [h0, sub_zero]
  rw [measureReal_congr hcongr]
  exact hS.measureReal_exists_abs_sub_ge_add_sum_le_dubinsSavage hp₁ hp₂ hint
    (fun _ ↦ stronglyMeasurable_condExp)
    (fun _ ↦ condExp_nonneg (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p))
    (fun _ ↦ EventuallyLE.rfl) ha hb

/-- Time-uniform one-sided $L^p$ Dubins–Savage inequality for `MeasureTheory.martingaleSum`
(`1 < p ≤ 2`). -/
theorem IsMartingaleDifference.measureReal_exists_martingaleSum_ge_add_sum_le_dubinsSavage
    [IsProbabilityMeasure μ] {d : ℕ → Ω → ℝ} (hd : IsMartingaleDifference d ℱ μ)
    {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (hint : ∀ i, Integrable (fun ω ↦ |d i ω| ^ p) μ)
    {V : ℕ → Ω → ℝ} (hV_meas : ∀ i, StronglyMeasurable[ℱ i] (V i))
    (hV_nn : ∀ i, 0 ≤ᵐ[μ] V i)
    (hV_bound : ∀ i, μ[fun ω ↦ |d i ω| ^ p | ℱ i] ≤ᵐ[μ] V i)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    μ.real {ω | ∃ t : ℕ, a + b * ∑ i ∈ Finset.range t, V i ω ≤ martingaleSum d t ω} ≤
      1 / (1 + dubinsSavageConst p * a * b ^ (1 / (p - 1))) ^ (p - 1) := by
  have hdiff : ∀ i ω, martingaleSum d (i + 1) ω - martingaleSum d i ω = d i ω := fun i ω ↦ by
    rw [martingaleSum_succ, add_sub_cancel_left]
  simpa only [hdiff, martingaleSum_zero, sub_zero] using
    hd.martingale_martingaleSum.measureReal_exists_sub_ge_add_sum_le_dubinsSavage hp₁ hp₂
      (fun i ↦ by simpa only [hdiff] using hint i) hV_meas hV_nn
      (fun i ↦ by simpa only [hdiff] using hV_bound i) ha hb

/-- Time-uniform two-sided $L^p$ Dubins–Savage inequality for `MeasureTheory.martingaleSum`
(`1 < p ≤ 2`). -/
theorem IsMartingaleDifference.measureReal_exists_abs_martingaleSum_ge_add_sum_le_dubinsSavage
    [IsProbabilityMeasure μ] {d : ℕ → Ω → ℝ} (hd : IsMartingaleDifference d ℱ μ)
    {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (hint : ∀ i, Integrable (fun ω ↦ |d i ω| ^ p) μ)
    {V : ℕ → Ω → ℝ} (hV_meas : ∀ i, StronglyMeasurable[ℱ i] (V i))
    (hV_nn : ∀ i, 0 ≤ᵐ[μ] V i)
    (hV_bound : ∀ i, μ[fun ω ↦ |d i ω| ^ p | ℱ i] ≤ᵐ[μ] V i)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    μ.real {ω | ∃ t : ℕ, a + b * ∑ i ∈ Finset.range t, V i ω ≤ |martingaleSum d t ω|} ≤
      2 / (1 + dubinsSavageConst p * a * b ^ (1 / (p - 1))) ^ (p - 1) := by
  have hdiff : ∀ i ω, martingaleSum d (i + 1) ω - martingaleSum d i ω = d i ω := fun i ω ↦ by
    rw [martingaleSum_succ, add_sub_cancel_left]
  simpa only [hdiff, martingaleSum_zero, sub_zero] using
    hd.martingale_martingaleSum.measureReal_exists_abs_sub_ge_add_sum_le_dubinsSavage hp₁ hp₂
      (fun i ↦ by simpa only [hdiff] using hint i) hV_meas hV_nn
      (fun i ↦ by simpa only [hdiff] using hV_bound i) ha hb

/-- Time-uniform one-sided $L^p$ Dubins–Savage inequality for weighted martingale-difference
partial sums `MeasureTheory.weightedNoiseSum` (`1 < p ≤ 2`). -/
theorem IsMartingaleDifference.measureReal_exists_weightedNoiseSum_ge_add_sum_le_dubinsSavage
    [IsProbabilityMeasure μ] {d : ℕ → Ω → ℝ} (hd : IsMartingaleDifference d ℱ μ)
    {w : ℕ → Ω → ℝ} (hw : StronglyAdapted ℱ w)
    (hw_int : ∀ i, Integrable (fun ω ↦ w i ω * d i ω) μ)
    {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (hint_p : ∀ i, Integrable (fun ω ↦ |w i ω * d i ω| ^ p) μ)
    {V : ℕ → Ω → ℝ} (hV_meas : ∀ i, StronglyMeasurable[ℱ i] (V i))
    (hV_nn : ∀ i, 0 ≤ᵐ[μ] V i)
    (hV_bound : ∀ i, μ[fun ω ↦ |w i ω * d i ω| ^ p | ℱ i] ≤ᵐ[μ] V i)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    μ.real {ω | ∃ t : ℕ, a + b * ∑ i ∈ Finset.range t, V i ω ≤ weightedNoiseSum w d t ω} ≤
      1 / (1 + dubinsSavageConst p * a * b ^ (1 / (p - 1))) ^ (p - 1) := by
  have hM := hd.martingale_weightedNoiseSum hw fun i ↦ by simpa only [smul_eq_mul] using hw_int i
  have hdiff : ∀ i ω, weightedNoiseSum w d (i + 1) ω - weightedNoiseSum w d i ω =
      w i ω * d i ω := fun i ω ↦ by rw [weightedNoiseSum_succ, smul_eq_mul, add_sub_cancel_left]
  simpa only [hdiff, weightedNoiseSum_zero, sub_zero] using
    hM.measureReal_exists_sub_ge_add_sum_le_dubinsSavage hp₁ hp₂
      (fun i ↦ by simpa only [hdiff] using hint_p i) hV_meas hV_nn
      (fun i ↦ by simpa only [hdiff] using hV_bound i) ha hb

end DubinsSavageInequality

end MeasureTheory

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def dsFairCoinFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' _ _ _ := trivial

private noncomputable def dsFairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_dsFairCoinMeasure :
    IsProbabilityMeasure dsFairCoinMeasure where
  measure_univ := by
    simp only [dsFairCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_dsFairCoinMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂dsFairCoinMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [dsFairCoinMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv, smul_eq_mul]

private def dsRademacher : ℕ → Bool → ℝ
  | 0, _ => 0
  | _ + 1, b => if b then 1 else -1

private lemma martingale_dsRademacher :
    MeasureTheory.Martingale dsRademacher dsFairCoinFiltration dsFairCoinMeasure := by
  let : IsProbabilityMeasure dsFairCoinMeasure := isProbabilityMeasure_dsFairCoinMeasure
  refine MeasureTheory.martingale_nat (fun n ↦ ?_) (fun _ ↦ Integrable.of_finite) fun n ↦ ?_
  · cases n with
    | zero => exact stronglyMeasurable_const
    | succ _ => exact (@Measurable.of_discrete Bool ℝ ⊤ _ _ _).stronglyMeasurable
  cases n with
  | zero =>
    change dsRademacher 0 =ᵐ[dsFairCoinMeasure] dsFairCoinMeasure[dsRademacher 1 | ⊥]
    rw [condExp_bot]
    exact ae_of_all _ fun _ ↦ by rw [integral_dsFairCoinMeasure]; simp [dsRademacher]
  | succ k =>
    have hsm : StronglyMeasurable[dsFairCoinFiltration (k + 1)] (dsRademacher (k + 2)) :=
      (@Measurable.of_discrete Bool ℝ ⊤ _ _ _).stronglyMeasurable
    rw [condExp_of_stronglyMeasurable (dsFairCoinFiltration.le (k + 1)) hsm Integrable.of_finite]
    exact ae_of_all _ fun b ↦ by simp [dsRademacher]

namespace MeasureTheory

/-- Non-vacuity witness on the nontrivial fair-coin probability space over `Bool`: the Rademacher
martingale `S_0 = 0`, `S_{n+1}(true) = 1`, `S_{n+1}(false) = -1` satisfies all hypotheses of Khan's
$L^p$ Dubins–Savage inequality with `V 0 = 1`, `V_{i+1} = 0`, `a = 1 / 2`, `b = 1 / 2`, positive
crossing probability `1 / 2`, and strict `< 1` Dubins–Savage upper bound for every `1 < p ≤ 2`. -/
theorem exists_nontrivial_dubinsSavage_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (S V : ℕ → Bool → ℝ),
      Nontrivial Bool ∧ IsProbabilityMeasure μ ∧ Supermartingale S ℱ μ ∧
      (∀ i, StronglyMeasurable[ℱ i] (V i)) ∧ (∀ i, 0 ≤ᵐ[μ] V i) ∧
      (∀ i, Integrable (fun ω ↦ |S (i + 1) ω - S i ω| ^ (2 : ℝ)) μ) ∧
      (∀ i, μ[fun ω ↦ |S (i + 1) ω - S i ω| ^ (2 : ℝ) | ℱ i] ≤ᵐ[μ] V i) ∧
      (∀ ω, V 0 ω = 1) ∧
      (μ.real {ω | ∃ t : ℕ, (1 / 2 : ℝ) + (1 / 2 : ℝ) * ∑ i ∈ Finset.range t, V i ω ≤
          S t ω - S 0 ω} = 1 / 2) ∧
      ∀ p : ℝ, 1 < p → p ≤ 2 →
        μ.real {ω | ∃ t : ℕ, (1 / 2 : ℝ) + (1 / 2 : ℝ) * ∑ i ∈ Finset.range t, V i ω ≤
            S t ω - S 0 ω} ≤
          1 / (1 + dubinsSavageConst p * (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / (p - 1))) ^ (p - 1) ∧
        1 / (1 + dubinsSavageConst p * (1 / 2 : ℝ) *
          (1 / 2 : ℝ) ^ (1 / (p - 1))) ^ (p - 1) < 1 := by
  let : IsProbabilityMeasure dsFairCoinMeasure := isProbabilityMeasure_dsFairCoinMeasure
  let V : ℕ → Bool → ℝ := fun i _ ↦ if i = 0 then 1 else 0
  have hV_meas : ∀ i, StronglyMeasurable[dsFairCoinFiltration i] (V i) :=
    fun _ ↦ stronglyMeasurable_const
  have hV_nn : ∀ i, 0 ≤ᵐ[dsFairCoinMeasure] V i := fun i ↦
    ae_of_all _ fun _ ↦ by dsimp [V]; split_ifs <;> norm_num
  have hV_bound : ∀ (p : ℝ) (hp₁ : 1 < p) (i : ℕ),
      dsFairCoinMeasure[fun ω ↦ |dsRademacher (i + 1) ω - dsRademacher i ω| ^ p |
        dsFairCoinFiltration i] ≤ᵐ[dsFairCoinMeasure] V i := fun p hp₁ i ↦ by
    cases i with
    | zero =>
      have h1 : (fun ω : Bool ↦ |dsRademacher 1 ω - dsRademacher 0 ω| ^ p) = fun _ ↦ (1 : ℝ) := by
        ext ω; cases ω <;> simp [dsRademacher]
      rw [h1, condExp_const (dsFairCoinFiltration.le 0) (1 : ℝ)]
      exact ae_of_all _ fun _ ↦ by simp [V]
    | succ k =>
      have h0 : (fun ω : Bool ↦ |dsRademacher (k + 2) ω - dsRademacher (k + 1) ω| ^ p) =
          fun _ ↦ (0 : ℝ) := by
        ext ω; simp [dsRademacher, Real.zero_rpow (by linarith : p ≠ 0)]
      rw [h0]
      change dsFairCoinMeasure[(0 : Bool → ℝ) | dsFairCoinFiltration (k + 1)] ≤ᵐ[dsFairCoinMeasure]
        V (k + 1)
      rw [condExp_zero]
      exact ae_of_all _ fun _ ↦ by simp [V]
  have hevent : {ω : Bool | ∃ t : ℕ, (1 / 2 : ℝ) + (1 / 2 : ℝ) * ∑ i ∈ Finset.range t, V i ω ≤
      dsRademacher t ω - dsRademacher 0 ω} = {true} := by
    ext b
    cases b with
    | false =>
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Bool.false_eq_true, iff_false,
        not_exists, not_le]
      intro t
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range t, V i false :=
        Finset.sum_nonneg fun i _ ↦ by dsimp [V]; split_ifs <;> norm_num
      cases t with
      | zero => simp [dsRademacher]
      | succ k => simp only [dsRademacher, Bool.false_eq_true, ↓reduceIte, sub_zero]; linarith
    | true =>
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
      refine ⟨1, ?_⟩
      simp [dsRademacher, V]; norm_num
  have hμ_true : dsFairCoinMeasure.real {true} = 1 / 2 := by
    rw [Measure.real_def, dsFairCoinMeasure, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton true),
      Measure.dirac_apply' _ (measurableSet_singleton true)]
    simp only [Set.indicator_of_mem (Set.mem_singleton true),
      Set.indicator_of_notMem (by simp : (false : Bool) ∉ ({true} : Set Bool)),
      Pi.one_apply, smul_eq_mul, mul_one, mul_zero, add_zero]
    norm_num [ENNReal.toReal_inv]
  refine ⟨dsFairCoinMeasure, dsFairCoinFiltration, dsRademacher, V, inferInstance,
    isProbabilityMeasure_dsFairCoinMeasure, martingale_dsRademacher.supermartingale,
    hV_meas, hV_nn, fun _ ↦ Integrable.of_finite, hV_bound 2 one_lt_two,
    fun _ ↦ rfl, by rw [hevent, hμ_true], fun p hp₁ hp₂ ↦ ⟨?_, ?_⟩⟩
  · exact martingale_dsRademacher.supermartingale.measureReal_exists_sub_ge_add_sum_le_dubinsSavage
      hp₁ hp₂ (fun _ ↦ Integrable.of_finite) hV_meas hV_nn (hV_bound p hp₁)
      (by norm_num) (by norm_num)
  · have hpos : 0 < dubinsSavageConst p * (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / (p - 1)) :=
      mul_pos (mul_pos (dubinsSavageConst_pos hp₁) (by norm_num))
        (Real.rpow_pos_of_pos (by norm_num) _)
    have hgt1 : 1 < (1 + dubinsSavageConst p * (1 / 2 : ℝ) *
        (1 / 2 : ℝ) ^ (1 / (p - 1))) ^ (p - 1) :=
      Real.one_lt_rpow (by linarith) (by linarith)
    exact div_lt_one (lt_trans zero_lt_one hgt1) |>.mpr hgt1

/-- Sharpness witness on `Bool` for the supermartingale hypothesis: the deterministic unit-drift
process `S_t ≡ t` (`S_{i+1} - S_i = 1`, `V_i ≡ 1`, `a = 1`, `b = 1/2`) satisfies all measurability,
integrability, and conditional $p$-th moment hypotheses yet fails `Supermartingale`, and violates
Khan's Dubins–Savage maximal bound for every `1 < p ≤ 2`. -/
theorem exists_not_supermartingale_dubinsSavage_fails_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (S V : ℕ → Bool → ℝ),
      Nontrivial Bool ∧ IsProbabilityMeasure μ ∧ StronglyAdapted ℱ S ∧
      (∀ i, Integrable (S i) μ) ∧ ¬ Supermartingale S ℱ μ ∧
      (∀ i, StronglyMeasurable[ℱ i] (V i)) ∧ (∀ i, 0 ≤ᵐ[μ] V i) ∧
      (∀ (p : ℝ) (i : ℕ), Integrable (fun ω ↦ |S (i + 1) ω - S i ω| ^ p) μ) ∧
      (∀ (p : ℝ) (i : ℕ), μ[fun ω ↦ |S (i + 1) ω - S i ω| ^ p | ℱ i] ≤ᵐ[μ] V i) ∧
      ∀ p : ℝ, 1 < p → p ≤ 2 →
        1 / (1 + dubinsSavageConst p * (1 : ℝ) * (1 / 2 : ℝ) ^ (1 / (p - 1))) ^ (p - 1) <
          μ.real {ω | ∃ t : ℕ, (1 : ℝ) + (1 / 2 : ℝ) * ∑ i ∈ Finset.range t, V i ω ≤
            S t ω - S 0 ω} := by
  let : IsProbabilityMeasure dsFairCoinMeasure := isProbabilityMeasure_dsFairCoinMeasure
  let S : ℕ → Bool → ℝ := fun t _ ↦ (t : ℝ)
  let V : ℕ → Bool → ℝ := fun _ _ ↦ 1
  have hnot : ¬ Supermartingale S dsFairCoinFiltration dsFairCoinMeasure := by
    intro hsup
    have h01 := hsup.condExp_ae_le (Nat.zero_le 1)
    rw [show S 1 = fun _ ↦ (1 : ℝ) by ext; simp [S],
      show S 0 = fun _ ↦ (0 : ℝ) by ext; simp [S],
      condExp_const (dsFairCoinFiltration.le 0) (1 : ℝ)] at h01
    have hint : ∫ _b, (1 : ℝ) ∂dsFairCoinMeasure ≤ ∫ _b, (0 : ℝ) ∂dsFairCoinMeasure :=
      integral_mono_ae Integrable.of_finite Integrable.of_finite h01
    rw [integral_dsFairCoinMeasure, integral_zero] at hint
    norm_num at hint
  have hevent : {ω : Bool | ∃ t : ℕ, (1 : ℝ) + (1 / 2 : ℝ) * ∑ i ∈ Finset.range t, V i ω ≤
      S t ω - S 0 ω} = Set.univ := by
    ext b; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨2, ?_⟩; simp [S, V]; norm_num
  refine ⟨dsFairCoinMeasure, dsFairCoinFiltration, S, V, inferInstance,
    isProbabilityMeasure_dsFairCoinMeasure, fun _ ↦ stronglyMeasurable_const,
    fun _ ↦ Integrable.of_finite, hnot, fun _ ↦ stronglyMeasurable_const,
    fun _ ↦ ae_of_all _ fun _ ↦ zero_le_one, fun _ _ ↦ Integrable.of_finite,
    fun p i ↦ ?_, fun p hp₁ _ ↦ ?_⟩
  · have h1 : (fun ω : Bool ↦ |S (i + 1) ω - S i ω| ^ p) = fun _ ↦ (1 : ℝ) := by
      ext ω; simp [S]
    rw [h1, condExp_const (dsFairCoinFiltration.le i) (1 : ℝ)]
  · rw [hevent, probReal_univ]
    have hpos : 0 < dubinsSavageConst p * (1 : ℝ) * (1 / 2 : ℝ) ^ (1 / (p - 1)) :=
      mul_pos (mul_pos (dubinsSavageConst_pos hp₁) one_pos)
        (Real.rpow_pos_of_pos (by norm_num) _)
    have hgt1 : 1 < (1 + dubinsSavageConst p * (1 : ℝ) *
        (1 / 2 : ℝ) ^ (1 / (p - 1))) ^ (p - 1) :=
      Real.one_lt_rpow (by linarith) (by linarith)
    exact div_lt_one (lt_trans zero_lt_one hgt1) |>.mpr hgt1

end MeasureTheory

namespace Real

/-- Sharpness witness for the exponent bound `p ≤ 2` in `Real.dubinsSavagePotential_sub_le`: for
every `p > 2`, the scalar potential inequality fails at `A = 2`, `u = 1`. -/
theorem exists_dubinsSavagePotential_sub_gt_of_two_lt {p : ℝ} (hp : 2 < p) :
    ∃ A u : ℝ, 1 ≤ A ∧
      A ^ (-(p - 1)) + (p - 1) * A ^ (-p) * u + (2 : ℝ) ^ (2 - p) * A ^ (-p) * |u| ^ p <
        dubinsSavagePotential p (A - u) := by
  refine ⟨2, 1, by norm_num, ?_⟩
  rw [show (2 : ℝ) - 1 = 1 by norm_num, dubinsSavagePotential_of_le_one p le_rfl]
  have h1 : (2 : ℝ) ^ (2 - p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hexp : Real.exp 1 < 4 := by
    have hle : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
    have hinv : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
      rw [Real.exp_neg] at hle
      rw [inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)] at hle; linarith
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hinv 3
    rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    rw [div_lt_iff₀ zero_lt_two, mul_comm, ← Real.log_rpow zero_lt_two,
      Real.lt_log_iff_exp_lt (by norm_num)]
    norm_num [hexp]
  have h2p : 4 * (1 + (p - 2) * Real.log 2) ≤ (2 : ℝ) ^ p := by
    have hsplit : (2 : ℝ) ^ p = 4 * (2 : ℝ) ^ (p - 2) := by
      calc (2 : ℝ) ^ p = (2 : ℝ) ^ ((2 : ℝ) + (p - 2)) := by ring_nf
        _ = (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (p - 2) := Real.rpow_add two_pos _ _
        _ = 4 * (2 : ℝ) ^ (p - 2) := by norm_num
    rw [hsplit, Real.rpow_def_of_pos two_pos]
    have hexp_le : 1 + (p - 2) * Real.log 2 ≤ Real.exp (Real.log 2 * (p - 2)) := by
      rw [mul_comm (Real.log 2), add_comm]; exact Real.add_one_le_exp _
    exact mul_le_mul_of_nonneg_left hexp_le (by norm_num)
  have hnum : 1 + p + (2 : ℝ) ^ (2 - p) < (2 : ℝ) ^ p :=
    (by nlinarith : 1 + p + (2 : ℝ) ^ (2 - p) < 4 * (1 + (p - 2) * Real.log 2)).trans_le h2p
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := Real.rpow_pos_of_pos two_pos p
  have hmul := mul_lt_mul_of_pos_left hnum (inv_pos.mpr h2p_pos)
  rw [inv_mul_cancel₀ h2p_pos.ne', ← Real.rpow_neg zero_le_two] at hmul
  have h2_eq : (2 : ℝ) ^ (-p) * 2 = (2 : ℝ) ^ (-(p - 1)) := by
    conv_lhs => arg 2; rw [← Real.rpow_one 2]
    rw [← Real.rpow_add two_pos, show -p + 1 = -(p - 1) by ring]
  calc (2 : ℝ) ^ (-(p - 1)) + (p - 1) * (2 : ℝ) ^ (-p) * 1 +
        (2 : ℝ) ^ (2 - p) * (2 : ℝ) ^ (-p) * |(1 : ℝ)| ^ p
      = (2 : ℝ) ^ (-p) * (1 + p + (2 : ℝ) ^ (2 - p)) := by rw [← h2_eq]; simp; ring
    _ < 1 := hmul

/-- Sharpness of the leading coefficient `2 ^ (2 - p)` in `Real.dubinsSavagePotential_sub_le` at
`p = 2`: replacing `2 ^ (2 - 2) = 1` by any `c < 1` violates the inequality at `A = 2`, `u = 1`. -/
theorem exists_dubinsSavagePotential_sub_gt_of_lt_const_at_two {c : ℝ} (hc : c < 1) :
    ∃ A u : ℝ, 1 ≤ A ∧
      A ^ (-((2 : ℝ) - 1)) + ((2 : ℝ) - 1) * A ^ (-(2 : ℝ)) * u +
          c * A ^ (-(2 : ℝ)) * |u| ^ (2 : ℝ) <
        dubinsSavagePotential 2 (A - u) := by
  refine ⟨2, 1, by norm_num, ?_⟩
  rw [show (2 : ℝ) - 1 = 1 by norm_num, dubinsSavagePotential_of_le_one 2 le_rfl]
  norm_num; linarith

end Real

end Witnesses

end

end
