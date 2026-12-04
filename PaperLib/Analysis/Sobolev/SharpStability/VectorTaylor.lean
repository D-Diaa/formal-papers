module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharp Vector `p`-th Power Taylor Bounds and Quadratic Coercivity

This module develops pointwise second-order Taylor expansions and sharp upper and lower coercivity
inequalities for `a ↦ ‖a‖ ^ p` (`1 < p`) on an arbitrary real inner product space `E`, built on top
of the vector `p`-Laplace nonlinearity `TauCeti.PDE.pLaplaceVec`. All constants depend exclusively
on `p` (and the localization tolerance `δ`), independently of the ambient space `E`.

## Main declarations

* Second variation quadratic form: `TauCeti.PDE.pLaplaceSecondVar`,
  `TauCeti.PDE.pLaplaceSecondVar_def`, `TauCeti.PDE.pLaplaceSecondVar_of_ne`,
  `TauCeti.PDE.pLaplaceSecondVar_zero_left`, `TauCeti.PDE.pLaplaceSecondVar_zero_right`,
  `TauCeti.PDE.pLaplaceSecondVar_two`, `TauCeti.PDE.pLaplaceSecondVar_two_of_ne`,
  `TauCeti.PDE.pLaplaceSecondVar_neg_left`, `TauCeti.PDE.pLaplaceSecondVar_neg_right`,
  `TauCeti.PDE.pLaplaceSecondVar_smul_right`, `TauCeti.PDE.pLaplaceSecondVar_smul_left`,
  `TauCeti.PDE.pLaplaceSecondVar_smul`, `TauCeti.PDE.pLaplaceSecondVar_real_of_ne`,
  `TauCeti.PDE.pLaplaceSecondVar_real_of_two_lt`,
  `TauCeti.PDE.mul_norm_rpow_mul_norm_sq_le_pLaplaceSecondVar`,
  `TauCeti.PDE.pLaplaceSecondVar_le_mul_norm_rpow_mul_norm_sq`,
  `TauCeti.PDE.pLaplaceSecondVar_nonneg`.
* Global upper Taylor bounds: `TauCeti.PDE.norm_add_rpow_le_taylor_subquadratic`,
  `TauCeti.PDE.exists_norm_add_rpow_le_taylor_subquadratic`,
  `TauCeti.PDE.norm_add_rpow_le_taylor_superquadratic`,
  `TauCeti.PDE.exists_norm_add_rpow_le_taylor_superquadratic`.
* Global and localized lower coercivity Taylor bounds:
  `TauCeti.PDE.taylor_superquadratic_le_norm_add_rpow`,
  `TauCeti.PDE.exists_taylor_superquadratic_le_norm_add_rpow`,
  `TauCeti.PDE.taylor_subquadratic_le_norm_add_rpow`,
  `TauCeti.PDE.exists_taylor_subquadratic_le_norm_add_rpow`,
  `TauCeti.PDE.exists_abs_norm_add_rpow_sub_taylor_le`,
  `TauCeti.PDE.exists_taylor_secondVar_le_norm_add_rpow`,
  `TauCeti.PDE.exists_figalliZhang_superquadratic_taylor_lower`.
* Scalar power inequalities: `TauCeti.PDE.norm_add_rpow_le`, `TauCeti.PDE.abs_add_rpow_le`,
  `TauCeti.PDE.exists_abs_add_rpow_le_taylor_of_two_lt`,
  `TauCeti.PDE.rpow_le_two_rpow_mul_sq_mul_rpow_add_abs_sub`,
  `TauCeti.PDE.rpow_le_two_rpow_mul_rpow_add_abs_sub`.
* Non-vacuity and sharpness witnesses: `TauCeti.PDE.norm_add_rpow_two_eq_taylor`,
  `TauCeti.PDE.pLaplaceSecondVar_three_strict_witness`,
  `TauCeti.PDE.pLaplaceSecondVar_sharp_bounds_witness`.
-/

public section

noncomputable section

open Filter Set
open scoped InnerProductSpace Topology

namespace TauCeti.PDE

/-! ### Elementary power inequalities -/

section ElementaryPowers

/-- Quasi-triangle power inequality `‖a + b‖ ^ r ≤ max 1 (2 ^ (r - 1)) * (‖a‖ ^ r + ‖b‖ ^ r)`
valid for all `0 ≤ r` on any seminormed additive commutative group `E`. -/
theorem norm_add_rpow_le {E : Type*} [SeminormedAddCommGroup E] {r : ℝ} (hr : 0 ≤ r) (a b : E) :
    ‖a + b‖ ^ r ≤ max 1 ((2 : ℝ) ^ (r - 1)) * (‖a‖ ^ r + ‖b‖ ^ r) := by
  refine (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le a b) hr).trans ?_
  rcases le_total r 1 with hr1 | hr1
  · refine (Real.rpow_add_le_add_rpow (norm_nonneg a) (norm_nonneg b) hr hr1).trans ?_
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (le_max_left 1 ((2 : ℝ) ^ (r - 1))) (by positivity)
  · have hnn : (‖a‖ + ‖b‖) ^ r ≤ (2 : ℝ) ^ (r - 1) * (‖a‖ ^ r + ‖b‖ ^ r) := by
      have ha : 0 ≤ ‖a‖ := norm_nonneg a; have hb : 0 ≤ ‖b‖ := norm_nonneg b
      lift ‖a‖ to NNReal using ha with na; lift ‖b‖ to NNReal using hb with nb
      exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow na nb hr1
    exact hnn.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity))

/-- Scalar quasi-triangle power inequality `|a + b| ^ r ≤ max 1 (2 ^ (r - 1)) * (|a| ^ r + |b| ^ r)`
for all `0 ≤ r` and `a, b : ℝ`. -/
theorem abs_add_rpow_le {r : ℝ} (hr : 0 ≤ r) (a b : ℝ) :
    |a + b| ^ r ≤ max 1 ((2 : ℝ) ^ (r - 1)) * (|a| ^ r + |b| ^ r) := by
  simpa only [Real.norm_eq_abs] using norm_add_rpow_le hr a b

/-- Elementary comparison `a ^ q ≤ 2 ^ q * (a ^ 2 * b ^ (q - 2) + |a - b| ^ q)` for `2 ≤ q`
and nonnegative reals `0 ≤ a, b`. -/
theorem rpow_le_two_rpow_mul_sq_mul_rpow_add_abs_sub {q a b : ℝ} (hq : 2 ≤ q) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : a ^ q ≤ (2 : ℝ) ^ q * (a ^ 2 * b ^ (q - 2) + |a - b| ^ q) := by
  have hq0 : 0 < q := by linarith
  have hq2 : 0 ≤ q - 2 := sub_nonneg.mpr hq
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [Real.zero_rpow hq0.ne']; positivity
  rcases le_or_gt a (2 * b) with hle | hgt
  · have hsplit : a ^ q = a ^ 2 * a ^ (q - 2) := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha_pos]; congr 1; push_cast; ring
    have hpow : a ^ (q - 2) ≤ (2 : ℝ) ^ (q - 2) * b ^ (q - 2) :=
      (Real.rpow_le_rpow ha hle hq2).trans_eq (Real.mul_rpow zero_le_two hb)
    have h2le : (2 : ℝ) ^ (q - 2) ≤ (2 : ℝ) ^ q :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    calc a ^ q = a ^ 2 * a ^ (q - 2) := hsplit
      _ ≤ a ^ 2 * ((2 : ℝ) ^ (q - 2) * b ^ (q - 2)) := mul_le_mul_of_nonneg_left hpow (sq_nonneg a)
      _ = (2 : ℝ) ^ (q - 2) * (a ^ 2 * b ^ (q - 2)) := by ring
      _ ≤ (2 : ℝ) ^ q * (a ^ 2 * b ^ (q - 2)) := mul_le_mul_of_nonneg_right h2le (by positivity)
      _ ≤ (2 : ℝ) ^ q * (a ^ 2 * b ^ (q - 2) + |a - b| ^ q) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have ha_le : a ≤ 2 * |a - b| := by linarith [le_abs_self (a - b)]
    calc a ^ q ≤ (2 * |a - b|) ^ q := Real.rpow_le_rpow ha ha_le hq0.le
      _ = (2 : ℝ) ^ q * |a - b| ^ q := Real.mul_rpow zero_le_two (abs_nonneg _)
      _ ≤ (2 : ℝ) ^ q * (a ^ 2 * b ^ (q - 2) + |a - b| ^ q) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

/-- Elementary comparison `a ^ q ≤ 2 ^ q * (b ^ q + |a - b| ^ q)` for `2 ≤ q` and nonnegative
reals `0 ≤ a, b`. -/
theorem rpow_le_two_rpow_mul_rpow_add_abs_sub {q a b : ℝ} (hq : 2 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ q ≤ (2 : ℝ) ^ q * (b ^ q + |a - b| ^ q) := by
  have h1 : a ^ q ≤ |b + (a - b)| ^ q := by
    rw [add_sub_cancel, abs_of_nonneg ha]
  have h2 := abs_add_rpow_le (r := q) (by linarith) b (a - b)
  rw [abs_of_nonneg hb, max_eq_right (Real.one_le_rpow one_le_two (by linarith))] at h2
  have h2le : (2 : ℝ) ^ (q - 1) ≤ (2 : ℝ) ^ q :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h2le (by positivity)))

private lemma add_rpow_le_two_rpow_mul_add {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r) :
    (x + y) ^ r ≤ (2 : ℝ) ^ r * (x ^ r + y ^ r) := by
  have htri : x + y ≤ 2 * max x y := by linarith [le_max_left x y, le_max_right x y]
  have hmax : (max x y) ^ r ≤ x ^ r + y ^ r := by
    rcases max_cases x y with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact le_add_of_nonneg_right (Real.rpow_nonneg hy r)
    · exact le_add_of_nonneg_left (Real.rpow_nonneg hx r)
  calc (x + y) ^ r ≤ (2 * max x y) ^ r := Real.rpow_le_rpow (add_nonneg hx hy) htri hr
    _ = (2 : ℝ) ^ r * (max x y) ^ r := Real.mul_rpow zero_le_two (hx.trans (le_max_left x y))
    _ ≤ (2 : ℝ) ^ r * (x ^ r + y ^ r) := mul_le_mul_of_nonneg_left hmax (by positivity)

private lemma norm_sq_rpow_half_eq {E : Type*} [SeminormedAddCommGroup E] (x : E) (r : ℝ) :
    (‖x‖ ^ 2) ^ (r / 2) = ‖x‖ ^ r := by
  rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
  congr 1; push_cast; ring

private lemma norm_add_smul_ge {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) {t : ℝ} (ht : 0 ≤ t) : ‖a‖ - t * ‖b‖ ≤ ‖a + t • b‖ := by
  have h := norm_add_le (a + t • b) (-(t • b))
  rw [add_neg_cancel_right, norm_neg, norm_smul, Real.norm_of_nonneg ht] at h
  linarith

end ElementaryPowers

/-! ### Second variation form of `‖·‖ ^ p` -/

section SecondVariation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The second variation quadratic form of `a ↦ ‖a‖ ^ p` at `a` in direction `b`, given by
`(p / 2) * ‖a‖ ^ (p - 2) * (‖b‖ ^ 2 + (p - 2) * (⟪a, b⟫_ℝ ^ 2 / ‖a‖ ^ 2))` for `a ≠ 0` and `0`
for `a = 0`. -/
def pLaplaceSecondVar (p : ℝ) (a b : E) : ℝ := by
  classical
  exact if a = 0 then 0
    else (p / 2) * ‖a‖ ^ (p - 2) * (‖b‖ ^ 2 + (p - 2) * (⟪a, b⟫_ℝ ^ 2 / ‖a‖ ^ 2))

/-- Definitional unfolding of `pLaplaceSecondVar p a b`. -/
theorem pLaplaceSecondVar_def (p : ℝ) (a b : E) :
    pLaplaceSecondVar p a b = by
      classical
      exact if a = 0 then 0
        else (p / 2) * ‖a‖ ^ (p - 2) * (‖b‖ ^ 2 + (p - 2) * (⟪a, b⟫_ℝ ^ 2 / ‖a‖ ^ 2)) := by rfl

/-- Evaluation of `pLaplaceSecondVar p a b` when `a ≠ 0`. -/
theorem pLaplaceSecondVar_of_ne (p : ℝ) {a : E} (ha : a ≠ 0) (b : E) :
    pLaplaceSecondVar p a b =
      (p / 2) * ‖a‖ ^ (p - 2) * (‖b‖ ^ 2 + (p - 2) * (⟪a, b⟫_ℝ ^ 2 / ‖a‖ ^ 2)) := by
  classical simp [pLaplaceSecondVar, ha]

@[simp, grind =] theorem pLaplaceSecondVar_zero_left (p : ℝ) (b : E) :
    pLaplaceSecondVar p (0 : E) b = 0 := by
  classical simp [pLaplaceSecondVar]

@[simp, grind =] theorem pLaplaceSecondVar_zero_right (p : ℝ) (a : E) :
    pLaplaceSecondVar p a (0 : E) = 0 := by
  classical simp [pLaplaceSecondVar]

@[simp, grind =] theorem pLaplaceSecondVar_two (a b : E) :
    pLaplaceSecondVar 2 a b = by classical exact if a = 0 then 0 else ‖b‖ ^ 2 := by
  classical simp [pLaplaceSecondVar]

/-- For `p = 2` and `a ≠ 0`, the second variation equals `‖b‖ ^ 2`. -/
theorem pLaplaceSecondVar_two_of_ne {a : E} (ha : a ≠ 0) (b : E) :
    pLaplaceSecondVar 2 a b = ‖b‖ ^ 2 := by
  rw [pLaplaceSecondVar_of_ne 2 ha]; simp

@[simp] theorem pLaplaceSecondVar_neg_left (p : ℝ) (a b : E) :
    pLaplaceSecondVar p (-a) b = pLaplaceSecondVar p a b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [pLaplaceSecondVar_of_ne p (neg_ne_zero.mpr ha), pLaplaceSecondVar_of_ne p ha]
    simp

@[simp] theorem pLaplaceSecondVar_neg_right (p : ℝ) (a b : E) :
    pLaplaceSecondVar p a (-b) = pLaplaceSecondVar p a b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [pLaplaceSecondVar_of_ne p ha, pLaplaceSecondVar_of_ne p ha]; simp

/-- Quadratic homogeneity of `pLaplaceSecondVar` in the variation direction `b`. -/
theorem pLaplaceSecondVar_smul_right (p t : ℝ) (a b : E) :
    pLaplaceSecondVar p a (t • b) = t ^ 2 * pLaplaceSecondVar p a b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [pLaplaceSecondVar_of_ne p ha, pLaplaceSecondVar_of_ne p ha]
    simp only [norm_smul, Real.norm_eq_abs, inner_smul_right, mul_pow, sq_abs]
    ring

/-- Positive homogeneity of degree `p - 2` of `pLaplaceSecondVar` in the base vector `a`. -/
theorem pLaplaceSecondVar_smul_left {p t : ℝ} (ht : 0 < t) (a b : E) :
    pLaplaceSecondVar p (t • a) b = t ^ (p - 2) * pLaplaceSecondVar p a b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [pLaplaceSecondVar_of_ne p (smul_ne_zero ht.ne' ha), pLaplaceSecondVar_of_ne p ha]
    simp only [norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg a),
      real_inner_smul_left, mul_pow]
    rw [mul_div_mul_left _ _ (pow_ne_zero 2 ht.ne')]; ring

/-- Joint positive homogeneity of degree `p` of `pLaplaceSecondVar`. -/
theorem pLaplaceSecondVar_smul {p t : ℝ} (ht : 0 < t) (a b : E) :
    pLaplaceSecondVar p (t • a) (t • b) = t ^ p * pLaplaceSecondVar p a b := by
  rw [pLaplaceSecondVar_smul_right, pLaplaceSecondVar_smul_left ht, ← mul_assoc]
  congr 1; rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]; congr 1; push_cast; ring

/-- On `ℝ`, for `a ≠ 0`, `pLaplaceSecondVar p a b = (p * (p - 1) / 2) * |a| ^ (p - 2) * b ^ 2`. -/
theorem pLaplaceSecondVar_real_of_ne {p a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    pLaplaceSecondVar p a b = (p * (p - 1) / 2) * |a| ^ (p - 2) * b ^ 2 := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  rw [pLaplaceSecondVar_of_ne p ha]
  simp only [Real.norm_eq_abs, RCLike.inner_apply, conj_trivial, sq_abs, mul_pow,
    mul_div_cancel_right₀ _ ha2]
  ring

/-- On `ℝ`, for `2 < q`, `pLaplaceSecondVar q a b = (q * (q - 1) / 2) * |a| ^ (q - 2) * b ^ 2`
holds for all `a, b : ℝ`, including `a = 0`. -/
theorem pLaplaceSecondVar_real_of_two_lt {q : ℝ} (hq : 2 < q) (a b : ℝ) :
    pLaplaceSecondVar q a b = (q * (q - 1) / 2) * |a| ^ (q - 2) * b ^ 2 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [Real.zero_rpow (sub_pos.mpr hq).ne']
  · exact pLaplaceSecondVar_real_of_ne ha b

/-- Lower spectral comparability of `pLaplaceSecondVar` for `1 < p` and `a ≠ 0`. -/
theorem mul_norm_rpow_mul_norm_sq_le_pLaplaceSecondVar {p : ℝ} (hp : 1 < p) {a : E} (ha : a ≠ 0)
    (b : E) : min 1 (p - 1) * (p / 2) * ‖a‖ ^ (p - 2) * ‖b‖ ^ 2 ≤ pLaplaceSecondVar p a b := by
  have hcs : ⟪a, b⟫_ℝ ^ 2 / ‖a‖ ^ 2 ≤ ‖b‖ ^ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr ha))]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm a b) 2
    rw [sq_abs, mul_pow] at h1; linarith
  have hcoeff : min 1 (p - 1) * ‖b‖ ^ 2 ≤ ‖b‖ ^ 2 + (p - 2) * (⟪a, b⟫_ℝ ^ 2 / ‖a‖ ^ 2) := by
    rcases le_total p 2 with hp2 | hp2
    · rw [min_eq_right (by linarith)]
      linarith [mul_le_mul_of_nonpos_left hcs (sub_nonpos.mpr hp2)]
    · rw [min_eq_left (by linarith)]
      linarith [mul_nonneg (sub_nonneg.mpr hp2) (by positivity : 0 ≤ ⟪a, b⟫_ℝ ^ 2 / ‖a‖ ^ 2)]
  rw [pLaplaceSecondVar_of_ne p ha]
  have := mul_le_mul_of_nonneg_left hcoeff (by positivity : 0 ≤ (p / 2) * ‖a‖ ^ (p - 2))
  linarith

/-- Upper spectral comparability of `pLaplaceSecondVar` for `1 < p` and arbitrary `a, b : E`. -/
theorem pLaplaceSecondVar_le_mul_norm_rpow_mul_norm_sq {p : ℝ} (hp : 1 < p) (a b : E) :
    pLaplaceSecondVar p a b ≤ max 1 (p - 1) * (p / 2) * ‖a‖ ^ (p - 2) * ‖b‖ ^ 2 := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [pLaplaceSecondVar_zero_left]
    have : 0 ≤ max 1 (p - 1) := le_trans zero_le_one (le_max_left _ _)
    have : 0 ≤ p / 2 := by linarith
    have : 0 ≤ ‖(0 : E)‖ ^ (p - 2) := Real.rpow_nonneg (norm_nonneg _) _
    positivity
  · have hcs : ⟪a, b⟫_ℝ ^ 2 / ‖a‖ ^ 2 ≤ ‖b‖ ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr ha))]
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm a b) 2
      rw [sq_abs, mul_pow] at h1; linarith
    have hcoeff : ‖b‖ ^ 2 + (p - 2) * (⟪a, b⟫_ℝ ^ 2 / ‖a‖ ^ 2) ≤ max 1 (p - 1) * ‖b‖ ^ 2 := by
      rcases le_total p 2 with hp2 | hp2
      · rw [max_eq_left (by linarith)]
        linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp2)
          (by positivity : 0 ≤ ⟪a, b⟫_ℝ ^ 2 / ‖a‖ ^ 2)]
      · rw [max_eq_right (by linarith)]
        linarith [mul_le_mul_of_nonneg_left hcs (sub_nonneg.mpr hp2)]
    rw [pLaplaceSecondVar_of_ne p ha]
    have := mul_le_mul_of_nonneg_left hcoeff (by positivity : 0 ≤ (p / 2) * ‖a‖ ^ (p - 2))
    linarith

/-- Nonnegativity of the second variation `pLaplaceSecondVar p a b` for `1 < p`. -/
theorem pLaplaceSecondVar_nonneg {p : ℝ} (hp : 1 < p) (a b : E) :
    0 ≤ pLaplaceSecondVar p a b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have : 0 ≤ min 1 (p - 1) := le_min zero_le_one (by linarith)
    have : 0 ≤ p / 2 := by linarith
    have : 0 ≤ ‖a‖ ^ (p - 2) := Real.rpow_nonneg (norm_nonneg _) _
    exact (by positivity : 0 ≤ min 1 (p - 1) * (p / 2) * ‖a‖ ^ (p - 2) * ‖b‖ ^ 2).trans
      (mul_norm_rpow_mul_norm_sq_le_pLaplaceSecondVar hp ha b)

end SecondVariation

/-! ### Regularized second-order Taylor integral identity -/

section RegularizedTaylorEngine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma continuous_reg_integrand (p : ℝ) {ε : ℝ} (hε : 0 < ε) (a b : E) :
    Continuous (fun t : ℝ ↦
      (1 - t) * (p * (‖a + t • b‖ ^ 2 + ε) ^ ((p - 2) / 2) * ‖b‖ ^ 2 +
        p * (p - 2) * (‖a + t • b‖ ^ 2 + ε) ^ ((p - 2) / 2 - 1) * ⟪a + t • b, b⟫_ℝ ^ 2)) := by
  have hγ : Continuous (fun t : ℝ ↦ a + t • b) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hf : Continuous (fun t : ℝ ↦ ‖a + t • b‖ ^ 2 + ε) := (hγ.norm.pow 2).add continuous_const
  have hne : ∀ t : ℝ, ‖a + t • b‖ ^ 2 + ε ≠ 0 := fun t ↦
    (by positivity : 0 < ‖a + t • b‖ ^ 2 + ε).ne'
  refine (continuous_const.sub continuous_id).mul ?_
  exact ((continuous_const.mul (hf.rpow_const fun t ↦ Or.inl (hne t))).mul continuous_const).add
    ((continuous_const.mul (hf.rpow_const fun t ↦ Or.inl (hne t))).mul
      ((hγ.inner continuous_const).pow 2))

private lemma hasDerivAt_reg_taylor (p : ℝ) {ε : ℝ} (hε : 0 < ε) (a b : E) (t : ℝ) :
    HasDerivAt
      (fun s ↦ (‖a + s • b‖ ^ 2 + ε) ^ (p / 2) +
        (1 - s) * (p * (‖a + s • b‖ ^ 2 + ε) ^ ((p - 2) / 2) * ⟪a + s • b, b⟫_ℝ))
      ((1 - t) * (p * (‖a + t • b‖ ^ 2 + ε) ^ ((p - 2) / 2) * ‖b‖ ^ 2 +
        p * (p - 2) * (‖a + t • b‖ ^ 2 + ε) ^ ((p - 2) / 2 - 1) * ⟪a + t • b, b⟫_ℝ ^ 2)) t := by
  let γ : ℝ → E := fun s ↦ a + s • b
  have hγ : HasDerivAt γ b t := by simpa [γ] using ((hasDerivAt_id t).smul_const b).const_add a
  have hsq : HasDerivAt (fun s ↦ ‖γ s‖ ^ 2 + ε) (2 * ⟪γ t, b⟫_ℝ) t := by
    simpa [Function.comp_def, smul_eq_mul] using
      ((hasStrictFDerivAt_norm_sq (γ t)).hasFDerivAt.comp_hasDerivAt t hγ).add_const ε
  have hpos : 0 < ‖γ t‖ ^ 2 + ε := by positivity
  have hg : HasDerivAt (fun s ↦ (‖γ s‖ ^ 2 + ε) ^ (p / 2))
      (p * (‖γ t‖ ^ 2 + ε) ^ ((p - 2) / 2) * ⟪γ t, b⟫_ℝ) t := by
    refine (hsq.rpow_const (p := p / 2) (Or.inl hpos.ne')).congr_deriv ?_
    rw [show p / 2 - 1 = (p - 2) / 2 by ring]; ring
  have hrpow : HasDerivAt (fun s ↦ (‖γ s‖ ^ 2 + ε) ^ ((p - 2) / 2))
      ((p - 2) * (‖γ t‖ ^ 2 + ε) ^ ((p - 2) / 2 - 1) * ⟪γ t, b⟫_ℝ) t :=
    (hsq.rpow_const (p := (p - 2) / 2) (Or.inl hpos.ne')).congr_deriv (by ring)
  have hlin : HasDerivAt (fun s ↦ ⟪γ s, b⟫_ℝ) (‖b‖ ^ 2) t := by
    simpa [real_inner_self_eq_norm_sq] using hγ.inner ℝ (hasDerivAt_const t b)
  have hg' := (hrpow.const_mul p).mul hlin
  have h1t : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
    ((hasDerivAt_id t).const_sub (1 : ℝ)).congr_deriv (by ring)
  exact (hg.add (h1t.mul hg')).congr_deriv (by dsimp only [Pi.mul_apply, γ]; ring)

private lemma reg_taylor_integral_eq {p ε : ℝ} (hε : 0 < ε) (a b : E) :
    (‖a + b‖ ^ 2 + ε) ^ (p / 2) - (‖a‖ ^ 2 + ε) ^ (p / 2) -
      p * (‖a‖ ^ 2 + ε) ^ ((p - 2) / 2) * ⟪a, b⟫_ℝ =
    ∫ t in (0 : ℝ)..1,
      (1 - t) * (p * (‖a + t • b‖ ^ 2 + ε) ^ ((p - 2) / 2) * ‖b‖ ^ 2 +
        p * (p - 2) * (‖a + t • b‖ ^ 2 + ε) ^ ((p - 2) / 2 - 1) * ⟪a + t • b, b⟫_ℝ ^ 2) := by
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_reg_taylor p hε a b t)
    ((continuous_reg_integrand p hε a b).intervalIntegrable 0 1)
  simpa only [one_smul, zero_smul, add_zero, sub_self, zero_mul, sub_zero, one_mul,
    sub_add_eq_sub_sub] using hint.symm

private lemma reg_second_deriv_bounds {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) (v b : E) :
    p * min 1 (p - 1) * (‖v‖ ^ 2 + ε) ^ ((p - 2) / 2) * ‖b‖ ^ 2 ≤
      p * (‖v‖ ^ 2 + ε) ^ ((p - 2) / 2) * ‖b‖ ^ 2 +
        p * (p - 2) * (‖v‖ ^ 2 + ε) ^ ((p - 2) / 2 - 1) * ⟪v, b⟫_ℝ ^ 2 ∧
    p * (‖v‖ ^ 2 + ε) ^ ((p - 2) / 2) * ‖b‖ ^ 2 +
      p * (p - 2) * (‖v‖ ^ 2 + ε) ^ ((p - 2) / 2 - 1) * ⟪v, b⟫_ℝ ^ 2 ≤
      p * max 1 (p - 1) * (‖v‖ ^ 2 + ε) ^ ((p - 2) / 2) * ‖b‖ ^ 2 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpos : 0 < ‖v‖ ^ 2 + ε := by positivity
  have hcs : ⟪v, b⟫_ℝ ^ 2 ≤ (‖v‖ ^ 2 + ε) * ‖b‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v b) 2
    rw [sq_abs, mul_pow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hcombine : (‖v‖ ^ 2 + ε) ^ ((p - 2) / 2 - 1) * (‖v‖ ^ 2 + ε) =
      (‖v‖ ^ 2 + ε) ^ ((p - 2) / 2) := by
    rw [← Real.rpow_add_one hpos.ne' ((p - 2) / 2 - 1)]; congr 1; ring
  have hup : (‖v‖ ^ 2 + ε) ^ ((p - 2) / 2 - 1) * ⟪v, b⟫_ℝ ^ 2 ≤
      (‖v‖ ^ 2 + ε) ^ ((p - 2) / 2) * ‖b‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq
      (by linear_combination ‖b‖ ^ 2 * hcombine)
  have hlo : 0 ≤ (‖v‖ ^ 2 + ε) ^ ((p - 2) / 2 - 1) * ⟪v, b⟫_ℝ ^ 2 := by positivity
  constructor
  · rcases le_total p 2 with hp2 | hp2
    · rw [min_eq_right (by linarith)]
      have hnp : p * (p - 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0.le (sub_nonpos.mpr hp2)
      linarith [mul_le_mul_of_nonpos_left hup hnp]
    · rw [min_eq_left (by linarith)]
      linarith [mul_nonneg (mul_nonneg hp0.le (sub_nonneg.mpr hp2)) hlo]
  · rcases le_total p 2 with hp2 | hp2
    · rw [max_eq_left (by linarith)]
      have hnp : p * (p - 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0.le (sub_nonpos.mpr hp2)
      linarith [mul_nonpos_of_nonpos_of_nonneg hnp hlo]
    · rw [max_eq_right (by linarith)]
      linarith [mul_le_mul_of_nonneg_left hup (mul_nonneg hp0.le (sub_nonneg.mpr hp2))]

private lemma tendsto_reg_taylor_lhs {p : ℝ} (hp : 1 < p) (a b : E) :
    Tendsto
      (fun n : ℕ ↦
        (‖a + b‖ ^ 2 + 1 / ((n : ℝ) + 1)) ^ (p / 2) -
        (‖a‖ ^ 2 + 1 / ((n : ℝ) + 1)) ^ (p / 2) -
        p * (‖a‖ ^ 2 + 1 / ((n : ℝ) + 1)) ^ ((p - 2) / 2) * ⟪a, b⟫_ℝ)
      atTop (𝓝 (‖a + b‖ ^ p - ‖a‖ ^ p - p * ⟪pLaplaceVec p a, b⟫_ℝ)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hε : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hnorm_lim : ∀ x : E, Tendsto (fun n : ℕ ↦ (‖x‖ ^ 2 + 1 / ((n : ℝ) + 1)) ^ (p / 2))
      atTop (𝓝 (‖x‖ ^ p)) := fun x ↦ by
    have hbase : Tendsto (fun n : ℕ ↦ ‖x‖ ^ 2 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (‖x‖ ^ 2)) := by
      simpa using tendsto_const_nhds.add hε
    simpa [Function.comp_def, norm_sq_rpow_half_eq] using
      (Real.continuousAt_rpow_const (‖x‖ ^ 2) (p / 2) (Or.inr (half_pos hp0).le)).tendsto.comp hbase
  have hgrad_lim : Tendsto
      (fun n : ℕ ↦ p * (‖a‖ ^ 2 + 1 / ((n : ℝ) + 1)) ^ ((p - 2) / 2) * ⟪a, b⟫_ℝ)
      atTop (𝓝 (p * ⟪pLaplaceVec p a, b⟫_ℝ)) := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · have hbase : Tendsto (fun n : ℕ ↦ ‖a‖ ^ 2 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (‖a‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add hε
      have hval : p * (‖a‖ ^ 2) ^ ((p - 2) / 2) * ⟪a, b⟫_ℝ = p * ⟪pLaplaceVec p a, b⟫_ℝ := by
        rw [norm_sq_rpow_half_eq, pLaplaceVec_def, real_inner_smul_left]; ring
      have hcont := (Real.continuousAt_rpow_const (‖a‖ ^ 2) ((p - 2) / 2)
        (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)))).tendsto.comp hbase
      simpa [Function.comp_def, hval] using (hcont.const_mul p).mul_const ⟪a, b⟫_ℝ
  exact ((hnorm_lim (a + b)).sub (hnorm_lim a)).sub hgrad_lim

private lemma integral_one_sub_zero_one : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
  have h : ∫ t in (0 : ℝ)..1, (1 - t) = (1 - (1 : ℝ) ^ 2 / 2) - (0 - (0 : ℝ) ^ 2 / 2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t - t ^ 2 / 2)
      (fun t _ ↦ ?_) ((continuous_const.sub continuous_id).intervalIntegrable 0 1)
    exact ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring)
  linarith

private lemma integral_one_sub_mul_const (c : ℝ) :
    ∫ t in (0 : ℝ)..1, (1 - t) * c = c / 2 := by
  rw [intervalIntegral.integral_mul_const, integral_one_sub_zero_one]; ring

private lemma reg_taylor_le_of_upper {p ε M : ℝ} (hp : 1 < p) (hε : 0 < ε) (a b : E)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, (‖a + t • b‖ ^ 2 + ε) ^ ((p - 2) / 2) ≤ M) :
    (‖a + b‖ ^ 2 + ε) ^ (p / 2) - (‖a‖ ^ 2 + ε) ^ (p / 2) -
      p * (‖a‖ ^ 2 + ε) ^ ((p - 2) / 2) * ⟪a, b⟫_ℝ ≤
    (p * max 1 (p - 1) / 2) * M * ‖b‖ ^ 2 := by
  rw [reg_taylor_integral_eq hε a b]
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hmax0 : 0 ≤ max 1 (p - 1) := le_trans zero_le_one (le_max_left _ _)
  have hmono : ∫ t in (0 : ℝ)..1,
      (1 - t) * (p * (‖a + t • b‖ ^ 2 + ε) ^ ((p - 2) / 2) * ‖b‖ ^ 2 +
        p * (p - 2) * (‖a + t • b‖ ^ 2 + ε) ^ ((p - 2) / 2 - 1) * ⟪a + t • b, b⟫_ℝ ^ 2) ≤
      ∫ t in (0 : ℝ)..1, (1 - t) * (p * max 1 (p - 1) * M * ‖b‖ ^ 2) :=
    intervalIntegral.integral_mono_on zero_le_one
      ((continuous_reg_integrand p hε a b).intervalIntegrable 0 1)
      (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)
      fun t ht ↦ by
        refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ht.2)
        refine (reg_second_deriv_bounds hp hε (a + t • b) b).2.trans ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hM t ht) (mul_nonneg hp0.le hmax0)) (sq_nonneg _)
  rw [integral_one_sub_mul_const] at hmono
  linarith

end RegularizedTaylorEngine

/-! ### Global upper Taylor bounds -/

section UpperTaylorBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Subquadratic global upper Taylor bound (`1 < p ≤ 2`).** For all `a, b : E`,
`‖a + b‖ ^ p ≤ ‖a‖ ^ p + p * ⟪J_p(a), b⟫ + (3 ^ p + p * 2 ^ (p - 1)) * ‖b‖ ^ p`. -/
theorem norm_add_rpow_le_taylor_subquadratic {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (a b : E) :
    ‖a + b‖ ^ p ≤ ‖a‖ ^ p + p * ⟪pLaplaceVec p a, b⟫_ℝ +
      (3 ^ p + p * 2 ^ (p - 1)) * ‖b‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  rcases le_or_gt ‖a‖ (2 * ‖b‖) with hsmall | hlarge
  · have hnorm_ab : ‖a + b‖ ^ p ≤ 3 ^ p * ‖b‖ ^ p :=
      (Real.rpow_le_rpow (norm_nonneg _) (by linarith [norm_add_le a b]) hp0.le).trans_eq
        (Real.mul_rpow (by norm_num) (norm_nonneg b))
    have hgrad : -p * ⟪pLaplaceVec p a, b⟫_ℝ ≤ p * 2 ^ (p - 1) * ‖b‖ ^ p := by
      have h1 : -⟪pLaplaceVec p a, b⟫_ℝ ≤ ‖a‖ ^ (p - 1) * ‖b‖ :=
        (neg_le_abs _).trans (abs_inner_pLaplaceVec_le hp1 a b)
      have h2 : ‖a‖ ^ (p - 1) ≤ (2 * ‖b‖) ^ (p - 1) :=
        Real.rpow_le_rpow (norm_nonneg a) hsmall (sub_pos.mpr hp1).le
      have h3 : (2 * ‖b‖) ^ (p - 1) * ‖b‖ = 2 ^ (p - 1) * ‖b‖ ^ p := by
        rw [Real.mul_rpow zero_le_two (norm_nonneg b), mul_assoc]
        rcases eq_or_ne b 0 with rfl | hb
        · simp [Real.zero_rpow hp0.ne']
        · rw [← Real.rpow_add_one (norm_ne_zero_iff.mpr hb) (p - 1)]; congr 2; ring
      have h4 := h1.trans ((mul_le_mul_of_nonneg_right h2 (norm_nonneg b)).trans_eq h3)
      linarith [mul_le_mul_of_nonneg_left h4 hp0.le]
    linarith [Real.rpow_nonneg (norm_nonneg a) p]
  · rcases eq_or_ne b 0 with rfl | hb
    · simp [Real.zero_rpow hp0.ne']
    have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
    have ha_pos : 0 < ‖a‖ := by linarith
    have hbound : ‖a + b‖ ^ p - ‖a‖ ^ p - p * ⟪pLaplaceVec p a, b⟫_ℝ ≤
        (p / 2) * (2 ^ (2 - p) * ‖a‖ ^ (p - 2)) * ‖b‖ ^ 2 := by
      refine le_of_tendsto (tendsto_reg_taylor_lhs hp1 a b) (Eventually.of_forall fun n ↦ ?_)
      have hε : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      have hstep := reg_taylor_le_of_upper hp1 hε a b (M := 2 ^ (2 - p) * ‖a‖ ^ (p - 2))
        fun t ht ↦ by
          have hnorm_t : ‖a‖ / 2 ≤ ‖a + t • b‖ := by
            have := norm_add_smul_ge a b ht.1; nlinarith [ht.2]
          have hsq_t : (‖a‖ / 2) ^ 2 ≤ ‖a + t • b‖ ^ 2 + 1 / ((n : ℝ) + 1) := by
            linarith [pow_le_pow_left₀ (by positivity) hnorm_t 2]
          have hrpow_t := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (‖a‖ / 2) ^ 2) hsq_t
            (by linarith : (p - 2) / 2 ≤ 0)
          have heq : ((‖a‖ / 2) ^ 2) ^ ((p - 2) / 2) = 2 ^ (2 - p) * ‖a‖ ^ (p - 2) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
              show (2 : ℕ) * ((p - 2) / 2) = p - 2 by push_cast; ring,
              Real.div_rpow ha_pos.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
              show -(p - 2) = 2 - p by ring, mul_comm]
          exact hrpow_t.trans_eq heq
      rwa [max_eq_left (by linarith : p - 1 ≤ 1), mul_one] at hstep
    have hpow_le : ‖a‖ ^ (p - 2) ≤ (2 * ‖b‖) ^ (p - 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlarge.le (sub_nonpos.mpr hp2)
    have hsimp : (p / 2) * (2 ^ (2 - p) * (2 * ‖b‖) ^ (p - 2)) * ‖b‖ ^ 2 = (p / 2) * ‖b‖ ^ p := by
      rw [Real.mul_rpow zero_le_two hb_pos.le]
      have h2c : (2 : ℝ) ^ (2 - p) * (2 : ℝ) ^ (p - 2) = 1 := by
        rw [← Real.rpow_add zero_lt_two, show (2 - p) + (p - 2) = 0 by ring, Real.rpow_zero]
      have hbc : ‖b‖ ^ (p - 2) * ‖b‖ ^ 2 = ‖b‖ ^ p := by
        rw [← Real.rpow_natCast ‖b‖ 2, ← Real.rpow_add hb_pos]; congr 1; push_cast; ring
      calc (p / 2) * (2 ^ (2 - p) * (2 ^ (p - 2) * ‖b‖ ^ (p - 2))) * ‖b‖ ^ 2
          = (p / 2) * ((2 ^ (2 - p) * 2 ^ (p - 2)) * (‖b‖ ^ (p - 2) * ‖b‖ ^ 2)) := by ring
        _ = (p / 2) * ‖b‖ ^ p := by rw [h2c, hbc, one_mul]
    have hcoeff : p / 2 ≤ 3 ^ p + p * 2 ^ (p - 1) := by
      have h2p : (1 : ℝ) ≤ 2 ^ (p - 1) := Real.one_le_rpow one_le_two (sub_pos.mpr hp1).le
      have h3p : (0 : ℝ) ≤ 3 ^ p := by positivity
      nlinarith
    have hmain : ‖a + b‖ ^ p - ‖a‖ ^ p - p * ⟪pLaplaceVec p a, b⟫_ℝ ≤ (p / 2) * ‖b‖ ^ p :=
      hbound.trans <|
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (by positivity))
            (half_pos hp0).le) (sq_nonneg _)).trans_eq hsimp
    nlinarith [Real.rpow_nonneg hb_pos.le p]

/-- Existential form of the subquadratic global upper Taylor bound with constant independent of
the ambient inner product space `E`. -/
theorem exists_norm_add_rpow_le_taylor_subquadratic.{u} {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ C > 0, ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E),
      ‖a + b‖ ^ p ≤ ‖a‖ ^ p + p * ⟪pLaplaceVec p a, b⟫_ℝ + C * ‖b‖ ^ p :=
  ⟨3 ^ p + p * 2 ^ (p - 1), (by have : 0 < p := zero_lt_one.trans hp1; positivity),
    fun a b ↦ norm_add_rpow_le_taylor_subquadratic hp1 hp2 a b⟩

/-- **Superquadratic global upper Taylor bound (`2 ≤ p`).** For all `a, b : E`,
`‖a + b‖ ^ p ≤ ‖a‖ ^ p + p * ⟪J_p(a), b⟫ + p * (p - 1) * 2 ^ (p - 3) * (‖a‖ ^ (p - 2) * ‖b‖ ^ 2`
`+ ‖b‖ ^ p)`. -/
theorem norm_add_rpow_le_taylor_superquadratic {p : ℝ} (hp : 2 ≤ p) (a b : E) :
    ‖a + b‖ ^ p ≤ ‖a‖ ^ p + p * ⟪pLaplaceVec p a, b⟫_ℝ +
      p * (p - 1) * 2 ^ (p - 3) * (‖a‖ ^ (p - 2) * ‖b‖ ^ 2 + ‖b‖ ^ p) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hp2 : 0 ≤ p - 2 := sub_nonneg.mpr hp
  have hlim : ‖a + b‖ ^ p - ‖a‖ ^ p - p * ⟪pLaplaceVec p a, b⟫_ℝ ≤
      (p * (p - 1) / 2) * (‖a‖ + ‖b‖) ^ (p - 2) * ‖b‖ ^ 2 := by
    have hrhs_lim : Tendsto
        (fun n : ℕ ↦ (p * (p - 1) / 2) *
          ((‖a‖ + ‖b‖) ^ 2 + 1 / ((n : ℝ) + 1)) ^ ((p - 2) / 2) * ‖b‖ ^ 2)
        atTop (𝓝 ((p * (p - 1) / 2) * (‖a‖ + ‖b‖) ^ (p - 2) * ‖b‖ ^ 2)) := by
      have hε : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hbase : Tendsto (fun n : ℕ ↦ (‖a‖ + ‖b‖) ^ 2 + 1 / ((n : ℝ) + 1)) atTop
          (𝓝 ((‖a‖ + ‖b‖) ^ 2)) := by
        simpa using tendsto_const_nhds.add hε
      have hval : ((‖a‖ + ‖b‖) ^ 2) ^ ((p - 2) / 2) = (‖a‖ + ‖b‖) ^ (p - 2) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
      simpa [Function.comp_def, hval] using
        (((Real.continuousAt_rpow_const ((‖a‖ + ‖b‖) ^ 2) ((p - 2) / 2)
          (Or.inr (by linarith))).tendsto.comp hbase).const_mul (p * (p - 1) / 2)).mul_const
          (‖b‖ ^ 2)
    refine le_of_tendsto_of_tendsto' (tendsto_reg_taylor_lhs hp1 a b) hrhs_lim fun n ↦ ?_
    have hstep := reg_taylor_le_of_upper hp1 (by positivity : 0 < (1 : ℝ) / ((n : ℝ) + 1)) a b
      (M := ((‖a‖ + ‖b‖) ^ 2 + 1 / ((n : ℝ) + 1)) ^ ((p - 2) / 2)) fun t ht ↦ by
        have hnorm_t : ‖a + t • b‖ ≤ ‖a‖ + ‖b‖ := by
          have h1 := norm_add_le a (t • b)
          rw [norm_smul, Real.norm_of_nonneg ht.1] at h1
          nlinarith [ht.2, norm_nonneg b]
        exact Real.rpow_le_rpow (by positivity)
          (by nlinarith [pow_le_pow_left₀ (norm_nonneg _) hnorm_t 2]) (by linarith)
    rwa [max_eq_right (by linarith : 1 ≤ p - 1)] at hstep
  have hsplit : (‖a‖ + ‖b‖) ^ (p - 2) * ‖b‖ ^ 2 ≤
      2 ^ (p - 2) * (‖a‖ ^ (p - 2) * ‖b‖ ^ 2 + ‖b‖ ^ p) := by
    have h1 := mul_le_mul_of_nonneg_right
      (add_rpow_le_two_rpow_mul_add (norm_nonneg a) (norm_nonneg b) hp2) (sq_nonneg ‖b‖)
    have hbp : ‖b‖ ^ (p - 2) * ‖b‖ ^ 2 = ‖b‖ ^ p := by
      rcases eq_or_ne b 0 with rfl | hb
      · simp [Real.zero_rpow hp0.ne']
      · rw [← Real.rpow_natCast ‖b‖ 2, ← Real.rpow_add (norm_pos_iff.mpr hb)]
        congr 1; push_cast; ring
    calc (‖a‖ + ‖b‖) ^ (p - 2) * ‖b‖ ^ 2
        ≤ 2 ^ (p - 2) * (‖a‖ ^ (p - 2) + ‖b‖ ^ (p - 2)) * ‖b‖ ^ 2 := h1
      _ = 2 ^ (p - 2) * (‖a‖ ^ (p - 2) * ‖b‖ ^ 2 + ‖b‖ ^ (p - 2) * ‖b‖ ^ 2) := by ring
      _ = 2 ^ (p - 2) * (‖a‖ ^ (p - 2) * ‖b‖ ^ 2 + ‖b‖ ^ p) := by rw [hbp]
  have h2pow : (2 : ℝ) ^ (p - 2) / 2 = 2 ^ (p - 3) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add zero_lt_two]; congr 1; ring
  have hfin : (p * (p - 1) / 2) * (‖a‖ + ‖b‖) ^ (p - 2) * ‖b‖ ^ 2 ≤
      p * (p - 1) * 2 ^ (p - 3) * (‖a‖ ^ (p - 2) * ‖b‖ ^ 2 + ‖b‖ ^ p) := by
    have := mul_le_mul_of_nonneg_left hsplit (by positivity : 0 ≤ p * (p - 1) / 2)
    calc (p * (p - 1) / 2) * (‖a‖ + ‖b‖) ^ (p - 2) * ‖b‖ ^ 2
        = (p * (p - 1) / 2) * ((‖a‖ + ‖b‖) ^ (p - 2) * ‖b‖ ^ 2) := by ring
      _ ≤ (p * (p - 1) / 2) * (2 ^ (p - 2) * (‖a‖ ^ (p - 2) * ‖b‖ ^ 2 + ‖b‖ ^ p)) := this
      _ = p * (p - 1) * (2 ^ (p - 2) / 2) * (‖a‖ ^ (p - 2) * ‖b‖ ^ 2 + ‖b‖ ^ p) := by ring
      _ = p * (p - 1) * 2 ^ (p - 3) * (‖a‖ ^ (p - 2) * ‖b‖ ^ 2 + ‖b‖ ^ p) := by rw [h2pow]
  linarith

/-- Existential form of the superquadratic global upper Taylor bound with constant independent of
the ambient inner product space `E`. -/
theorem exists_norm_add_rpow_le_taylor_superquadratic.{u} {p : ℝ} (hp : 2 ≤ p) :
    ∃ C > 0, ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E),
      ‖a + b‖ ^ p ≤ ‖a‖ ^ p + p * ⟪pLaplaceVec p a, b⟫_ℝ +
        C * (‖a‖ ^ (p - 2) * ‖b‖ ^ 2 + ‖b‖ ^ p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  exact ⟨p * (p - 1) * 2 ^ (p - 3), by positivity,
    fun a b ↦ norm_add_rpow_le_taylor_superquadratic hp a b⟩

end UpperTaylorBounds

/-! ### Global lower coercivity Taylor bounds -/

section LowerTaylorBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma integral_subinterval_le {f : ℝ → ℝ} (hf : Continuous f)
    (hf_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t) {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    ∫ t in u..v, f t ≤ ∫ t in (0 : ℝ)..1, f t := by
  have h1 : (∫ t in (0 : ℝ)..u, f t) + (∫ t in u..v, f t) = ∫ t in (0 : ℝ)..v, f t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 u) (hf.intervalIntegrable u v)
  have h2 : (∫ t in (0 : ℝ)..v, f t) + (∫ t in v..1, f t) = ∫ t in (0 : ℝ)..1, f t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 v) (hf.intervalIntegrable v 1)
  have hnn1 : 0 ≤ ∫ t in (0 : ℝ)..u, f t :=
    intervalIntegral.integral_nonneg hu0 fun t ht ↦ hf_nn t ⟨ht.1, ht.2.trans (huv.trans hv1)⟩
  have hnn2 : 0 ≤ ∫ t in v..1, f t :=
    intervalIntegral.integral_nonneg hv1 fun t ht ↦ hf_nn t ⟨(hu0.trans huv).trans ht.1, ht.2⟩
  linarith

private lemma integral_one_sub_mul_norm_rpow_ge {p : ℝ} (hp : 2 ≤ p) (a : E) {b : E} (hb : b ≠ 0) :
    (1 / (32 * (8 : ℝ) ^ (p - 2))) * (‖a‖ ^ (p - 2) + ‖b‖ ^ (p - 2)) ≤
      ∫ t in (0 : ℝ)..1, (1 - t) * ‖a + t • b‖ ^ (p - 2) := by
  have hp2 : 0 ≤ p - 2 := sub_nonneg.mpr hp
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  let h : ℝ → ℝ := fun t ↦ (1 - t) * ‖a + t • b‖ ^ (p - 2)
  have hcont_h : Continuous h :=
    (continuous_const.sub continuous_id).mul
      (((continuous_const.add (continuous_id.smul continuous_const)).norm).rpow_const fun _ ↦
        Or.inr hp2)
  have hh_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ h t := fun t ht ↦
    mul_nonneg (sub_nonneg.mpr ht.2) (Real.rpow_nonneg (norm_nonneg _) _)
  have hsub_const : ∀ u v c : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      (∀ t ∈ Icc u v, c ≤ h t) → c * (v - u) ≤ ∫ t in (0 : ℝ)..1, h t :=
    fun u v c hu0 huv hv1 hc ↦ by
      have h1 : c * (v - u) = ∫ _ in u..v, c := by simp [mul_comm]
      rw [h1]
      exact (intervalIntegral.integral_mono_on huv intervalIntegrable_const
        (hcont_h.intervalIntegrable u v) hc).trans
        (integral_subinterval_le hcont_h hh_nn hu0 huv hv1)
  have hpos8 : 0 ≤ 1 / (8 : ℝ) ^ (p - 2) := by positivity
  rcases le_or_gt ‖b‖ ‖a‖ with hba | hab
  · have hc : (1 / 2) * (‖a‖ / 2) ^ (p - 2) * (1 / 2 - 0) ≤ ∫ t in (0 : ℝ)..1, h t := by
      refine hsub_const 0 (1 / 2) ((1 / 2) * (‖a‖ / 2) ^ (p - 2)) le_rfl (by norm_num)
        (by norm_num) fun t ht ↦ ?_
      have hnorm : ‖a‖ / 2 ≤ ‖a + t • b‖ := by
        have := norm_add_smul_ge a b ht.1; nlinarith [ht.2]
      exact mul_le_mul (by linarith [ht.2]) (Real.rpow_le_rpow (by positivity) hnorm hp2)
        (by positivity) (by linarith [ht.2])
    have h8 : (1 / 8 : ℝ) ^ (p - 2) ≤ (1 / 2 : ℝ) ^ (p - 2) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) hp2
    have hba_pow : ‖b‖ ^ (p - 2) ≤ ‖a‖ ^ (p - 2) :=
      Real.rpow_le_rpow (norm_nonneg b) hba hp2
    have hrew1 : (‖a‖ / 2) ^ (p - 2) = (1 / 2 : ℝ) ^ (p - 2) * ‖a‖ ^ (p - 2) := by
      rw [div_eq_inv_mul, one_div, Real.mul_rpow (by positivity) (norm_nonneg a)]
    have hrew2 : (1 / 8 : ℝ) ^ (p - 2) = 1 / (8 : ℝ) ^ (p - 2) := by
      rw [Real.div_rpow zero_le_one (by norm_num), Real.one_rpow]
    have ha_nn : 0 ≤ ‖a‖ ^ (p - 2) := Real.rpow_nonneg (norm_nonneg a) _
    have hmul1 : (1 / (8 : ℝ) ^ (p - 2)) * ‖a‖ ^ (p - 2) ≤
        (1 / 2 : ℝ) ^ (p - 2) * ‖a‖ ^ (p - 2) := by
      rw [← hrew2]; exact mul_le_mul_of_nonneg_right h8 ha_nn
    rw [hrew1] at hc
    have hsimp1 : (1 / 2) * ((1 / 2 : ℝ) ^ (p - 2) * ‖a‖ ^ (p - 2)) * (1 / 2 - 0) =
        (1 / 4) * ((1 / 2 : ℝ) ^ (p - 2) * ‖a‖ ^ (p - 2)) := by ring
    have hsimp2 : (1 / (32 * (8 : ℝ) ^ (p - 2))) * (‖a‖ ^ (p - 2) + ‖b‖ ^ (p - 2)) =
        (1 / 32) * ((1 / (8 : ℝ) ^ (p - 2)) * (‖a‖ ^ (p - 2) + ‖b‖ ^ (p - 2))) := by ring
    nlinarith
  · let t₀ : ℝ := -⟪a, b⟫_ℝ / ‖b‖ ^ 2
    have hquad : ∀ t : ℝ, |t - t₀| * ‖b‖ ≤ ‖a + t • b‖ := fun t ↦ by
      have hsq : (|t - t₀| * ‖b‖) ^ 2 ≤ ‖a + t • b‖ ^ 2 := by
        have h1 : ‖a + t • b‖ ^ 2 = ‖a + t₀ • b‖ ^ 2 + (t - t₀) ^ 2 * ‖b‖ ^ 2 := by
          have hb2 : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 hb_pos.ne'
          rw [norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
            Real.norm_eq_abs, inner_smul_right, inner_smul_right, mul_pow, mul_pow, sq_abs, sq_abs]
          dsimp only [t₀]; field_simp; ring
        rw [mul_pow, sq_abs, h1]; linarith [sq_nonneg ‖a + t₀ • b‖]
      nlinarith [norm_nonneg (a + t • b), mul_nonneg (abs_nonneg (t - t₀)) (norm_nonneg b)]
    have hc : (1 / 4) * ((1 / 8) * ‖b‖) ^ (p - 2) * (1 / 4) ≤ ∫ t in (0 : ℝ)..1, h t := by
      rcases le_or_gt t₀ (3 / 8) with ht0 | ht0
      · have := hsub_const (1 / 2) (3 / 4) ((1 / 4) * ((1 / 8) * ‖b‖) ^ (p - 2))
          (by norm_num) (by norm_num) (by norm_num) fun t ht ↦ by
            have habs : (1 / 8 : ℝ) ≤ |t - t₀| := by
              rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]
            exact mul_le_mul (by linarith [ht.2])
              (Real.rpow_le_rpow (by positivity)
                ((mul_le_mul_of_nonneg_right habs hb_pos.le).trans (hquad t)) hp2)
              (by positivity) (by linarith [ht.2])
        linarith
      · have := hsub_const 0 (1 / 4) ((1 / 4) * ((1 / 8) * ‖b‖) ^ (p - 2))
          le_rfl (by norm_num) (by norm_num) fun t ht ↦ by
            have habs : (1 / 8 : ℝ) ≤ |t - t₀| := by
              rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]
            exact mul_le_mul (by linarith [ht.2])
              (Real.rpow_le_rpow (by positivity)
                ((mul_le_mul_of_nonneg_right habs hb_pos.le).trans (hquad t)) hp2)
              (by positivity) (by linarith [ht.2])
        linarith
    have hrew : ((1 / 8) * ‖b‖) ^ (p - 2) = (1 / (8 : ℝ) ^ (p - 2)) * ‖b‖ ^ (p - 2) := by
      rw [Real.mul_rpow (by norm_num) hb_pos.le, Real.div_rpow zero_le_one (by norm_num),
        Real.one_rpow]
    have hab_pow : ‖a‖ ^ (p - 2) ≤ ‖b‖ ^ (p - 2) :=
      Real.rpow_le_rpow (norm_nonneg a) hab.le hp2
    rw [hrew] at hc
    have hsimp : (1 / (32 * (8 : ℝ) ^ (p - 2))) * (‖a‖ ^ (p - 2) + ‖b‖ ^ (p - 2)) =
        (1 / 32) * ((1 / (8 : ℝ) ^ (p - 2)) * (‖a‖ ^ (p - 2) + ‖b‖ ^ (p - 2))) := by ring
    nlinarith

/-- **Superquadratic global lower coercivity Taylor bound (`2 ≤ p`).** For all `a, b : E`,
`‖a‖ ^ p + p * ⟪J_p(a), b⟫ + (p / (32 * 8 ^ (p - 2))) * (‖a‖ ^ (p - 2) * ‖b‖ ^ 2 + ‖b‖ ^ p)`
`≤ ‖a + b‖ ^ p`. -/
theorem taylor_superquadratic_le_norm_add_rpow {p : ℝ} (hp : 2 ≤ p) (a b : E) :
    ‖a‖ ^ p + p * ⟪pLaplaceVec p a, b⟫_ℝ +
      (p / (32 * (8 : ℝ) ^ (p - 2))) * (‖a‖ ^ (p - 2) * ‖b‖ ^ 2 + ‖b‖ ^ p) ≤ ‖a + b‖ ^ p := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hp2 : 0 ≤ p - 2 := sub_nonneg.mpr hp
  rcases eq_or_ne b 0 with rfl | hb
  · simp [Real.zero_rpow hp0.ne']
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  let h : ℝ → ℝ := fun t ↦ (1 - t) * ‖a + t • b‖ ^ (p - 2)
  have hcont_h : Continuous h :=
    (continuous_const.sub continuous_id).mul
      (((continuous_const.add (continuous_id.smul continuous_const)).norm).rpow_const fun _ ↦
        Or.inr hp2)
  have hreg_int : p * ‖b‖ ^ 2 * ∫ t in (0 : ℝ)..1, h t ≤
      ‖a + b‖ ^ p - ‖a‖ ^ p - p * ⟪pLaplaceVec p a, b⟫_ℝ := by
    refine ge_of_tendsto (tendsto_reg_taylor_lhs hp1 a b) (Eventually.of_forall fun n ↦ ?_)
    have hε : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    rw [reg_taylor_integral_eq hε a b, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const.mul hcont_h).intervalIntegrable 0 1)
      ((continuous_reg_integrand p hε a b).intervalIntegrable 0 1) fun t ht ↦ ?_
    have hpow_le : ‖a + t • b‖ ^ (p - 2) ≤
        (‖a + t • b‖ ^ 2 + 1 / ((n : ℝ) + 1)) ^ ((p - 2) / 2) := by
      rw [← norm_sq_rpow_half_eq]
      exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by linarith)
    have hsec := (reg_second_deriv_bounds hp1 hε (a + t • b) b).1
    rw [min_eq_left (by linarith : 1 ≤ p - 1), mul_one] at hsec
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hmul : p * ‖b‖ ^ 2 * h t ≤
        (1 - t) * (p * (‖a + t • b‖ ^ 2 + 1 / ((n : ℝ) + 1)) ^ ((p - 2) / 2) * ‖b‖ ^ 2) := by
      dsimp only [h]
      linarith [mul_le_mul_of_nonneg_left hpow_le
        (mul_nonneg (mul_nonneg h1t hp0.le) (sq_nonneg ‖b‖))]
    exact hmul.trans (mul_le_mul_of_nonneg_left hsec h1t)
  have hint_lower := integral_one_sub_mul_norm_rpow_ge hp a hb
  have hbp : ‖b‖ ^ (p - 2) * ‖b‖ ^ 2 = ‖b‖ ^ p := by
    rw [← Real.rpow_natCast ‖b‖ 2, ← Real.rpow_add hb_pos]; congr 1; push_cast; ring
  have hmul := mul_le_mul_of_nonneg_left hint_lower (by positivity : 0 ≤ p * ‖b‖ ^ 2)
  have hlin : (p / (32 * (8 : ℝ) ^ (p - 2))) * (‖a‖ ^ (p - 2) * ‖b‖ ^ 2 + ‖b‖ ^ p) =
      p * ‖b‖ ^ 2 * ((1 / (32 * (8 : ℝ) ^ (p - 2))) * (‖a‖ ^ (p - 2) + ‖b‖ ^ (p - 2))) := by
    rw [← hbp]; ring
  linarith

/-- Existential form of the superquadratic global lower coercivity Taylor bound with constant
independent of the ambient inner product space `E`. -/
theorem exists_taylor_superquadratic_le_norm_add_rpow.{u} {p : ℝ} (hp : 2 ≤ p) :
    ∃ c > 0, ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E),
      ‖a‖ ^ p + p * ⟪pLaplaceVec p a, b⟫_ℝ +
        c * (‖a‖ ^ (p - 2) * ‖b‖ ^ 2 + ‖b‖ ^ p) ≤ ‖a + b‖ ^ p := by
  have hp0 : 0 < p := by linarith
  exact ⟨p / (32 * (8 : ℝ) ^ (p - 2)), by positivity,
    fun a b ↦ taylor_superquadratic_le_norm_add_rpow hp a b⟩

/-- **Subquadratic global lower coercivity Taylor bound (`1 < p ≤ 2`).** For all `a, b : E`,
`‖a‖ ^ p + p * ⟪J_p(a), b⟫ + (p * (p - 1) / 2) * ((‖a‖ + ‖b‖) ^ (p - 2) * ‖b‖ ^ 2)`
`≤ ‖a + b‖ ^ p`. -/
theorem taylor_subquadratic_le_norm_add_rpow {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (a b : E) :
    ‖a‖ ^ p + p * ⟪pLaplaceVec p a, b⟫_ℝ +
      (p * (p - 1) / 2) * ((‖a‖ + ‖b‖) ^ (p - 2) * ‖b‖ ^ 2) ≤ ‖a + b‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have hS_pos : 0 < ‖a‖ + ‖b‖ := add_pos_of_nonneg_of_pos (norm_nonneg a) (norm_pos_iff.mpr hb)
  have hlhs_lim : Tendsto
      (fun n : ℕ ↦ (p * (p - 1) / 2) *
        ((‖a‖ + ‖b‖) ^ 2 + 1 / ((n : ℝ) + 1)) ^ ((p - 2) / 2) * ‖b‖ ^ 2)
      atTop (𝓝 ((p * (p - 1) / 2) * ((‖a‖ + ‖b‖) ^ (p - 2) * ‖b‖ ^ 2))) := by
    have hε : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hbase : Tendsto (fun n : ℕ ↦ (‖a‖ + ‖b‖) ^ 2 + 1 / ((n : ℝ) + 1)) atTop
        (𝓝 ((‖a‖ + ‖b‖) ^ 2)) := by
      simpa using tendsto_const_nhds.add hε
    have hval : (p * (p - 1) / 2) * ((‖a‖ + ‖b‖) ^ 2) ^ ((p - 2) / 2) * ‖b‖ ^ 2 =
        (p * (p - 1) / 2) * ((‖a‖ + ‖b‖) ^ (p - 2) * ‖b‖ ^ 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hS_pos.le,
        show (2 : ℕ) * ((p - 2) / 2) = p - 2 by push_cast; ring]; ring
    have hcont := (((Real.continuousAt_rpow_const ((‖a‖ + ‖b‖) ^ 2) ((p - 2) / 2)
      (Or.inl (pow_ne_zero 2 hS_pos.ne'))).tendsto.comp hbase).const_mul
      (p * (p - 1) / 2)).mul_const (‖b‖ ^ 2)
    rwa [hval] at hcont
  have hmain : (p * (p - 1) / 2) * ((‖a‖ + ‖b‖) ^ (p - 2) * ‖b‖ ^ 2) ≤
      ‖a + b‖ ^ p - ‖a‖ ^ p - p * ⟪pLaplaceVec p a, b⟫_ℝ := by
    refine le_of_tendsto_of_tendsto' hlhs_lim (tendsto_reg_taylor_lhs hp1 a b) fun n ↦ ?_
    have hε : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    rw [reg_taylor_integral_eq hε a b]
    set M := p * (p - 1) * ((‖a‖ + ‖b‖) ^ 2 + 1 / ((n : ℝ) + 1)) ^ ((p - 2) / 2) * ‖b‖ ^ 2
    have hlhs_eq : (p * (p - 1) / 2) *
        ((‖a‖ + ‖b‖) ^ 2 + 1 / ((n : ℝ) + 1)) ^ ((p - 2) / 2) * ‖b‖ ^ 2 =
        ∫ t in (0 : ℝ)..1, (1 - t) * M := by
      rw [integral_one_sub_mul_const]; dsimp only [M]; ring
    rw [hlhs_eq]
    refine intervalIntegral.integral_mono_on zero_le_one
      (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)
      ((continuous_reg_integrand p hε a b).intervalIntegrable 0 1) fun t ht ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ht.2)
    have hnorm_t : ‖a + t • b‖ ≤ ‖a‖ + ‖b‖ := by
      have h1 := norm_add_le a (t • b)
      rw [norm_smul, Real.norm_of_nonneg ht.1] at h1
      nlinarith [ht.2, norm_nonneg b]
    have hpow_le : ((‖a‖ + ‖b‖) ^ 2 + 1 / ((n : ℝ) + 1)) ^ ((p - 2) / 2) ≤
        (‖a + t • b‖ ^ 2 + 1 / ((n : ℝ) + 1)) ^ ((p - 2) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (by nlinarith [pow_le_pow_left₀ (norm_nonneg _) hnorm_t 2]) (by linarith)
    have hsec := (reg_second_deriv_bounds hp1 hε (a + t • b) b).1
    rw [min_eq_right (by linarith : p - 1 ≤ 1)] at hsec
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow_le (by nlinarith)) (sq_nonneg _)).trans hsec
  linarith

/-- Existential form of the subquadratic global lower coercivity Taylor bound with constant
independent of the ambient inner product space `E`. -/
theorem exists_taylor_subquadratic_le_norm_add_rpow.{u} {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ c > 0, ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E),
      ‖a‖ ^ p + p * ⟪pLaplaceVec p a, b⟫_ℝ +
        c * ((‖a‖ + ‖b‖) ^ (p - 2) * ‖b‖ ^ 2) ≤ ‖a + b‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1' : 0 < p - 1 := sub_pos.mpr hp1
  exact ⟨p * (p - 1) / 2, by positivity,
    fun a b ↦ taylor_subquadratic_le_norm_add_rpow hp1 hp2 a b⟩

end LowerTaylorBounds

/-! ### Localized exact second-order Taylor expansion and Figalli–Zhang lower bound -/

section LocalizedTaylor

private lemma abs_rpow_sub_one_le {α r : ℝ} (hr1 : 1 / 2 ≤ r) (hr2 : r ≤ 3 / 2) :
    |r ^ α - 1| ≤ |α| * max ((1 / 2 : ℝ) ^ (α - 1)) ((3 / 2 : ℝ) ^ (α - 1)) * |r - 1| := by
  rcases eq_or_ne r 1 with rfl | hne; · simp
  have hbound : ∀ c ∈ Icc (1 / 2 : ℝ) (3 / 2),
      c ^ (α - 1) ≤ max ((1 / 2 : ℝ) ^ (α - 1)) ((3 / 2 : ℝ) ^ (α - 1)) := fun c hc ↦ by
    rcases le_total (α - 1) 0 with hle | hge
    · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hc.1 hle).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow (by linarith [hc.1]) hc.2 hge).trans (le_max_right _ _)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, ⟨hrc, hc1⟩, hc⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ α)
      (fun x ↦ α * x ^ (α - 1)) hlt
      (fun x hx ↦ (Real.continuousAt_rpow_const x α
        (Or.inl (by linarith [hx.1]))).continuousWithinAt)
      (fun x hx ↦ by
        simpa using Real.hasDerivAt_rpow_const (x := x) (p := α) (Or.inl (by linarith [hx.1])))
    rw [Real.one_rpow, eq_div_iff (sub_pos.mpr hlt).ne'] at hc
    rw [show r ^ α - 1 = -(α * c ^ (α - 1) * (1 - r)) by linarith, abs_neg, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _), abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hbound c ⟨by linarith, by linarith⟩) (abs_nonneg α)) (abs_nonneg _)
  · obtain ⟨c, ⟨h1c, hcr⟩, hc⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ α)
      (fun x ↦ α * x ^ (α - 1)) hgt
      (fun x hx ↦ (Real.continuousAt_rpow_const x α
        (Or.inl (by linarith [hx.1]))).continuousWithinAt)
      (fun x hx ↦ by
        simpa using Real.hasDerivAt_rpow_const (x := x) (p := α) (Or.inl (by linarith [hx.1])))
    rw [Real.one_rpow, eq_div_iff (sub_pos.mpr hgt).ne'] at hc
    rw [show r ^ α - 1 = α * c ^ (α - 1) * (r - 1) by linarith, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hbound c ⟨by linarith, by linarith⟩) (abs_nonneg α)) (abs_nonneg _)

private lemma taylor_exact_integral_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} {a b : E} (hpos : ∀ t ∈ Icc (0 : ℝ) 1, a + t • b ≠ 0) :
    ‖a + b‖ ^ p - (‖a‖ ^ p + p * ⟪pLaplaceVec p a, b⟫_ℝ + pLaplaceSecondVar p a b) =
    ∫ t in (0 : ℝ)..1,
      (1 - t) * ((p * ‖a + t • b‖ ^ (p - 2) * ‖b‖ ^ 2 +
        p * (p - 2) * ‖a + t • b‖ ^ (p - 4) * ⟪a + t • b, b⟫_ℝ ^ 2) -
        2 * pLaplaceSecondVar p a b) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt
        (fun s ↦ (‖a + s • b‖ ^ 2) ^ (p / 2) +
          (1 - s) * (p * (‖a + s • b‖ ^ 2) ^ ((p - 2) / 2) * ⟪a + s • b, b⟫_ℝ))
        ((1 - t) * (p * ‖a + t • b‖ ^ (p - 2) * ‖b‖ ^ 2 +
          p * (p - 2) * ‖a + t • b‖ ^ (p - 4) * ⟪a + t • b, b⟫_ℝ ^ 2)) t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    let γ : ℝ → E := fun s ↦ a + s • b
    have hγ_pos : 0 < ‖γ t‖ ^ 2 := pow_pos (norm_pos_iff.mpr (hpos t ht)) 2
    have hγ : HasDerivAt γ b t := by simpa [γ] using ((hasDerivAt_id t).smul_const b).const_add a
    have hsq : HasDerivAt (fun s ↦ ‖γ s‖ ^ 2) (2 * ⟪γ t, b⟫_ℝ) t := by
      simpa [Function.comp_def, smul_eq_mul] using
        (hasStrictFDerivAt_norm_sq (γ t)).hasFDerivAt.comp_hasDerivAt t hγ
    have hg : HasDerivAt (fun s ↦ (‖γ s‖ ^ 2) ^ (p / 2))
        (p * (‖γ t‖ ^ 2) ^ ((p - 2) / 2) * ⟪γ t, b⟫_ℝ) t := by
      refine (hsq.rpow_const (p := p / 2) (Or.inl hγ_pos.ne')).congr_deriv ?_
      rw [show p / 2 - 1 = (p - 2) / 2 by ring]; ring
    have hrpow : HasDerivAt (fun s ↦ (‖γ s‖ ^ 2) ^ ((p - 2) / 2))
        ((p - 2) * (‖γ t‖ ^ 2) ^ ((p - 2) / 2 - 1) * ⟪γ t, b⟫_ℝ) t :=
      (hsq.rpow_const (p := (p - 2) / 2) (Or.inl hγ_pos.ne')).congr_deriv (by ring)
    have hlin : HasDerivAt (fun s ↦ ⟪γ s, b⟫_ℝ) (‖b‖ ^ 2) t := by
      simpa [real_inner_self_eq_norm_sq] using hγ.inner ℝ (hasDerivAt_const t b)
    have hg' : HasDerivAt (fun s ↦ p * (‖γ s‖ ^ 2) ^ ((p - 2) / 2) * ⟪γ s, b⟫_ℝ)
        (p * ‖γ t‖ ^ (p - 2) * ‖b‖ ^ 2 + p * (p - 2) * ‖γ t‖ ^ (p - 4) * ⟪γ t, b⟫_ℝ ^ 2) t := by
      refine ((hrpow.const_mul p).mul hlin).congr_deriv ?_
      have h1 := norm_sq_rpow_half_eq (γ t) (p - 2)
      have h2 : (‖γ t‖ ^ 2) ^ ((p - 2) / 2 - 1) = ‖γ t‖ ^ (p - 4) := by
        rw [show (p - 2) / 2 - 1 = (p - 4) / 2 by ring, norm_sq_rpow_half_eq]
      rw [h1, h2]; ring
    have h1t : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      ((hasDerivAt_id t).const_sub (1 : ℝ)).congr_deriv (by ring)
    exact (hg.add (h1t.mul hg')).congr_deriv (by ring)
  have hcont_γ : ContinuousOn (fun t : ℝ ↦ a + t • b) (Icc 0 1) :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  have hcont_g'' : ContinuousOn (fun t : ℝ ↦
      (1 - t) * (p * ‖a + t • b‖ ^ (p - 2) * ‖b‖ ^ 2 +
        p * (p - 2) * ‖a + t • b‖ ^ (p - 4) * ⟪a + t • b, b⟫_ℝ ^ 2)) (Icc 0 1) := by
    refine (continuous_const.sub continuous_id).continuousOn.mul ?_
    exact ((continuousOn_const.mul (hcont_γ.norm.rpow_const fun t ht ↦
      Or.inl (norm_ne_zero_iff.mpr (hpos t ht)))).mul continuousOn_const).add
      ((continuousOn_const.mul (hcont_γ.norm.rpow_const fun t ht ↦
        Or.inl (norm_ne_zero_iff.mpr (hpos t ht)))).mul ((hcont_γ.inner continuousOn_const).pow 2))
  have hint_g'' : IntervalIntegrable (fun t : ℝ ↦
      (1 - t) * (p * ‖a + t • b‖ ^ (p - 2) * ‖b‖ ^ 2 +
        p * (p - 2) * ‖a + t • b‖ ^ (p - 4) * ⟪a + t • b, b⟫_ℝ ^ 2)) MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact hcont_g''.integrableOn_Icc
  have hftc : ‖a + b‖ ^ p - ‖a‖ ^ p - p * ⟪pLaplaceVec p a, b⟫_ℝ =
      ∫ t in (0 : ℝ)..1,
        (1 - t) * (p * ‖a + t • b‖ ^ (p - 2) * ‖b‖ ^ 2 +
          p * (p - 2) * ‖a + t • b‖ ^ (p - 4) * ⟪a + t • b, b⟫_ℝ ^ 2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g'']
    simp only [one_smul, zero_smul, add_zero, sub_self, zero_mul, sub_zero, one_mul,
      norm_sq_rpow_half_eq, pLaplaceVec_def, real_inner_smul_left]
    ring
  have hconst_int : ∫ t in (0 : ℝ)..1, (1 - t) * (2 * pLaplaceSecondVar p a b) =
      pLaplaceSecondVar p a b := by
    rw [integral_one_sub_mul_const]; ring
  have heq : (fun t : ℝ ↦
      (1 - t) * ((p * ‖a + t • b‖ ^ (p - 2) * ‖b‖ ^ 2 +
        p * (p - 2) * ‖a + t • b‖ ^ (p - 4) * ⟪a + t • b, b⟫_ℝ ^ 2) -
        2 * pLaplaceSecondVar p a b)) =
      (fun t : ℝ ↦
        (1 - t) * (p * ‖a + t • b‖ ^ (p - 2) * ‖b‖ ^ 2 +
          p * (p - 2) * ‖a + t • b‖ ^ (p - 4) * ⟪a + t • b, b⟫_ℝ ^ 2) -
        (1 - t) * (2 * pLaplaceSecondVar p a b)) := by ext t; ring
  have hint_c : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * (2 * pLaplaceSecondVar p a b))
      MeasureTheory.volume 0 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
  rw [heq, intervalIntegral.integral_sub hint_g'' hint_c, ← hftc, hconst_int]
  ring

private lemma abs_second_deriv_sub_secondVar_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p η : ℝ} (hp : 1 < p) (hη_half : η ≤ 1 / 2) {a b : E}
    (ha : a ≠ 0) (hb : b ≠ 0) (hba : ‖b‖ ≤ η * ‖a‖) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |(p * ‖a + t • b‖ ^ (p - 2) * ‖b‖ ^ 2 +
      p * (p - 2) * ‖a + t • b‖ ^ (p - 4) * ⟪a + t • b, b⟫_ℝ ^ 2) -
      2 * pLaplaceSecondVar p a b| ≤
    (p * (|p - 2| * max ((1 / 2 : ℝ) ^ (p - 3)) ((3 / 2 : ℝ) ^ (p - 3))) +
      p * |p - 2| * ((9 / 4) * (|p - 4| * max ((1 / 2 : ℝ) ^ (p - 5)) ((3 / 2 : ℝ) ^ (p - 5))) +
        5 / 2)) * η * ‖a‖ ^ (p - 2) * ‖b‖ ^ 2 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  let M1 : ℝ := |p - 2| * max ((1 / 2 : ℝ) ^ (p - 3)) ((3 / 2 : ℝ) ^ (p - 3))
  let M2 : ℝ := |p - 4| * max ((1 / 2 : ℝ) ^ (p - 5)) ((3 / 2 : ℝ) ^ (p - 5))
  have hM1_nn : 0 ≤ M1 := mul_nonneg (abs_nonneg _)
    (le_trans (Real.rpow_nonneg (by norm_num) _) (le_max_left _ _))
  have hM2_nn : 0 ≤ M2 := mul_nonneg (abs_nonneg _)
    (le_trans (Real.rpow_nonneg (by norm_num) _) (le_max_left _ _))
  set r : ℝ := ‖a + t • b‖ / ‖a‖
  set c : ℝ := ⟪a + t • b, b⟫_ℝ / (‖a‖ * ‖b‖)
  set c₀ : ℝ := ⟪a, b⟫_ℝ / (‖a‖ * ‖b‖)
  have hr_diff : |r - 1| ≤ η := by
    rw [show r - 1 = (‖a + t • b‖ - ‖a‖) / ‖a‖ by dsimp only [r]; field_simp,
      abs_div, abs_of_pos ha_pos, div_le_iff₀ ha_pos]
    have h2 : |‖a + t • b‖ - ‖a‖| ≤ ‖t • b‖ := by
      simpa [add_sub_cancel_left] using abs_norm_sub_norm_le (a + t • b) a
    rw [norm_smul, Real.norm_of_nonneg ht.1] at h2; nlinarith [ht.2, hba]
  have hr1 : 1 / 2 ≤ r := by linarith [(abs_le.mp hr_diff).1, hη_half]
  have hr2 : r ≤ 3 / 2 := by linarith [(abs_le.mp hr_diff).2, hη_half]
  have hc_diff : |c - c₀| ≤ η := by
    have h1 : c - c₀ = t * (‖b‖ / ‖a‖) := by
      dsimp only [c, c₀]
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp; ring
    have hdiv_nn : 0 ≤ ‖b‖ / ‖a‖ := div_nonneg hb_pos.le ha_pos.le
    rw [h1, abs_of_nonneg (mul_nonneg ht.1 hdiv_nn)]
    nlinarith [ht.1, ht.2, (div_le_iff₀ ha_pos).mpr hba]
  have hc0_le : |c₀| ≤ 1 := by
    dsimp only [c₀]
    rw [abs_div, abs_of_pos (mul_pos ha_pos hb_pos), div_le_one (mul_pos ha_pos hb_pos)]
    exact abs_real_inner_le_norm a b
  have hc_le : |c| ≤ 3 / 2 := by linarith [abs_sub_abs_le_abs_sub c c₀, hc0_le, hc_diff, hη_half]
  have hc_sq : |c ^ 2 - c₀ ^ 2| ≤ (5 / 2) * η := by
    rw [show c ^ 2 - c₀ ^ 2 = (c - c₀) * (c + c₀) by ring, abs_mul]
    nlinarith [(abs_add_le c c₀).trans (by linarith : |c| + |c₀| ≤ 5 / 2), abs_nonneg (c - c₀)]
  have hr_p2 : |r ^ (p - 2) - 1| ≤ M1 * η := by
    have h1 := abs_rpow_sub_one_le (α := p - 2) hr1 hr2
    rw [show p - 2 - 1 = p - 3 by ring] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hr_diff hM1_nn)
  have hr_p4 : |r ^ (p - 4) - 1| ≤ M2 * η := by
    have h1 := abs_rpow_sub_one_le (α := p - 4) hr1 hr2
    rw [show p - 4 - 1 = p - 5 by ring] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hr_diff hM2_nn)
  have hfactor : (p * ‖a + t • b‖ ^ (p - 2) * ‖b‖ ^ 2 +
      p * (p - 2) * ‖a + t • b‖ ^ (p - 4) * ⟪a + t • b, b⟫_ℝ ^ 2) -
      2 * pLaplaceSecondVar p a b =
      (p * (r ^ (p - 2) - 1) + p * (p - 2) * (r ^ (p - 4) * c ^ 2 - c₀ ^ 2)) *
        (‖a‖ ^ (p - 2) * ‖b‖ ^ 2) := by
    have hnorm_t : ‖a + t • b‖ = r * ‖a‖ := by dsimp only [r]; field_simp
    have h1 : ‖a + t • b‖ ^ (p - 2) = r ^ (p - 2) * ‖a‖ ^ (p - 2) := by
      rw [hnorm_t, Real.mul_rpow (by linarith) ha_pos.le]
    have h2 : ‖a + t • b‖ ^ (p - 4) = r ^ (p - 4) * ‖a‖ ^ (p - 4) := by
      rw [hnorm_t, Real.mul_rpow (by linarith) ha_pos.le]
    have h3 : ‖a‖ ^ (p - 4) * ‖a‖ ^ 2 = ‖a‖ ^ (p - 2) := by
      rw [← Real.rpow_natCast ‖a‖ 2, ← Real.rpow_add ha_pos]; congr 1; push_cast; ring
    have hc_eq : ⟪a + t • b, b⟫_ℝ = c * (‖a‖ * ‖b‖) := by dsimp only [c]; field_simp
    have hc0_eq : ⟪a, b⟫_ℝ = c₀ * (‖a‖ * ‖b‖) := by dsimp only [c₀]; field_simp
    rw [pLaplaceSecondVar_of_ne p ha, h1, h2, hc_eq, hc0_eq]
    have hdiv : (c₀ * (‖a‖ * ‖b‖)) ^ 2 / ‖a‖ ^ 2 = c₀ ^ 2 * ‖b‖ ^ 2 := by
      have ha2 : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 ha_pos.ne'; field_simp
    rw [hdiv]; linear_combination p * (p - 2) * r ^ (p - 4) * c ^ 2 * ‖b‖ ^ 2 * h3
  rw [hfactor, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖a‖ ^ (p - 2) * ‖b‖ ^ 2)]
  have hη_nn : 0 ≤ η := le_trans (abs_nonneg _) hr_diff
  have hterm2 : |r ^ (p - 4) * c ^ 2 - c₀ ^ 2| ≤ ((9 / 4) * M2 + 5 / 2) * η := by
    rw [show r ^ (p - 4) * c ^ 2 - c₀ ^ 2 = (r ^ (p - 4) - 1) * c ^ 2 + (c ^ 2 - c₀ ^ 2) by ring]
    have hc2_le : |c ^ 2| ≤ 9 / 4 := by rw [abs_pow]; nlinarith [hc_le, abs_nonneg c]
    calc |(r ^ (p - 4) - 1) * c ^ 2 + (c ^ 2 - c₀ ^ 2)|
        ≤ |r ^ (p - 4) - 1| * |c ^ 2| + |c ^ 2 - c₀ ^ 2| := by
            rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ (M2 * η) * (9 / 4) + (5 / 2) * η :=
            add_le_add (mul_le_mul hr_p4 hc2_le (abs_nonneg _) (mul_nonneg hM2_nn hη_nn)) hc_sq
      _ = ((9 / 4) * M2 + 5 / 2) * η := by ring
  have hcoeff : |p * (r ^ (p - 2) - 1) + p * (p - 2) * (r ^ (p - 4) * c ^ 2 - c₀ ^ 2)| ≤
      (p * M1 + p * |p - 2| * ((9 / 4) * M2 + 5 / 2)) * η := by
    calc |p * (r ^ (p - 2) - 1) + p * (p - 2) * (r ^ (p - 4) * c ^ 2 - c₀ ^ 2)|
        ≤ p * |r ^ (p - 2) - 1| + p * |p - 2| * |r ^ (p - 4) * c ^ 2 - c₀ ^ 2| := by
            refine (abs_add_le _ _).trans_eq ?_
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos hp0]
      _ ≤ p * (M1 * η) + p * |p - 2| * (((9 / 4) * M2 + 5 / 2) * η) :=
            add_le_add (mul_le_mul_of_nonneg_left hr_p2 hp0.le)
              (mul_le_mul_of_nonneg_left hterm2 (mul_nonneg hp0.le (abs_nonneg _)))
      _ = (p * M1 + p * |p - 2| * ((9 / 4) * M2 + 5 / 2)) * η := by ring
  have := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ ‖a‖ ^ (p - 2) * ‖b‖ ^ 2)
  linarith

/-- **Localized exact second-order Taylor expansion (`1 < p`).** For every `δ > 0`, there exists
`η > 0` depending only on `p` and `δ` such that on every real inner product space `E`, whenever
`a ≠ 0` and `‖b‖ ≤ η * ‖a‖`,
`|‖a + b‖ ^ p - (‖a‖ ^ p + p * ⟪J_p(a), b⟫ + pLaplaceSecondVar p a b)|`
`≤ δ * ‖a‖ ^ (p - 2) * ‖b‖ ^ 2`. -/
theorem exists_abs_norm_add_rpow_sub_taylor_le.{u} {p δ : ℝ} (hp : 1 < p) (hδ : 0 < δ) :
    ∃ η > 0, ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E),
      a ≠ 0 → ‖b‖ ≤ η * ‖a‖ →
      |‖a + b‖ ^ p - (‖a‖ ^ p + p * ⟪pLaplaceVec p a, b⟫_ℝ + pLaplaceSecondVar p a b)| ≤
        δ * ‖a‖ ^ (p - 2) * ‖b‖ ^ 2 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let M1 : ℝ := |p - 2| * max ((1 / 2 : ℝ) ^ (p - 3)) ((3 / 2 : ℝ) ^ (p - 3))
  let M2 : ℝ := |p - 4| * max ((1 / 2 : ℝ) ^ (p - 5)) ((3 / 2 : ℝ) ^ (p - 5))
  let K : ℝ := p * M1 + p * |p - 2| * ((9 / 4) * M2 + 5 / 2)
  have hM1_nn : 0 ≤ M1 := mul_nonneg (abs_nonneg _)
    (le_trans (Real.rpow_nonneg (by norm_num) _) (le_max_left _ _))
  have hM2_nn : 0 ≤ M2 := mul_nonneg (abs_nonneg _)
    (le_trans (Real.rpow_nonneg (by norm_num) _) (le_max_left _ _))
  have hK_nn : 0 ≤ K := by positivity
  let η : ℝ := min (1 / 2) (δ / (K + 1))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hδ (by linarith))
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hKη : (K / 2) * η ≤ δ := by
    have h2 : K * η ≤ K * (δ / (K + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK_nn
    have h3 : K * (δ / (K + 1)) ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < K + 1)]; nlinarith
    linarith
  refine ⟨η, hη_pos, fun {E} _ _ a b ha hba ↦ ?_⟩
  rcases eq_or_ne b 0 with rfl | hb; · simp
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, a + t • b ≠ 0 := fun t ht ↦ by
    have hnorm : (1 / 2) * ‖a‖ ≤ ‖a + t • b‖ := by
      have := norm_add_smul_ge a b ht.1
      nlinarith [ht.1, ht.2, hba, hη_half, norm_nonneg b, ha_pos]
    exact norm_ne_zero_iff.mp (by linarith)
  rw [taylor_exact_integral_eq hpos]
  let g : ℝ → ℝ := fun t ↦
    (1 - t) * ((p * ‖a + t • b‖ ^ (p - 2) * ‖b‖ ^ 2 +
      p * (p - 2) * ‖a + t • b‖ ^ (p - 4) * ⟪a + t • b, b⟫_ℝ ^ 2) -
      2 * pLaplaceSecondVar p a b)
  have hcont_γ : ContinuousOn (fun t : ℝ ↦ a + t • b) (Icc 0 1) :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  have hcont_g : ContinuousOn g (Icc 0 1) := by
    refine (continuous_const.sub continuous_id).continuousOn.mul
      (ContinuousOn.sub ?_ continuousOn_const)
    exact ((continuousOn_const.mul (hcont_γ.norm.rpow_const fun t ht ↦
      Or.inl (norm_ne_zero_iff.mpr (hpos t ht)))).mul continuousOn_const).add
      ((continuousOn_const.mul (hcont_γ.norm.rpow_const fun t ht ↦
        Or.inl (norm_ne_zero_iff.mpr (hpos t ht)))).mul ((hcont_γ.inner continuousOn_const).pow 2))
  have hint_abs : IntervalIntegrable (fun t ↦ |g t|) MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact (continuous_abs.comp_continuousOn hcont_g).integrableOn_Icc
  have hbound_int : |∫ t in (0 : ℝ)..1, g t| ≤
      ∫ t in (0 : ℝ)..1, (1 - t) * (K * η * ‖a‖ ^ (p - 2) * ‖b‖ ^ 2) :=
    (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans <|
      intervalIntegral.integral_mono_on zero_le_one hint_abs
        (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)
        fun t ht ↦ by
          dsimp only [g]
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
          exact mul_le_mul_of_nonneg_left
            (abs_second_deriv_sub_secondVar_le hp hη_half ha hb hba ht) (sub_nonneg.mpr ht.2)
  rw [integral_one_sub_mul_const] at hbound_int
  have hfin : (K * η * ‖a‖ ^ (p - 2) * ‖b‖ ^ 2) / 2 ≤ δ * ‖a‖ ^ (p - 2) * ‖b‖ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hKη (by positivity : 0 ≤ ‖a‖ ^ (p - 2) * ‖b‖ ^ 2)]
  exact hbound_int.trans hfin

/-- **Localized second-variation lower bound (`1 < p`).** For every `δ > 0`, there exists `η > 0`
depending only on `p` and `δ` such that whenever `a ≠ 0` and `‖b‖ ≤ η * ‖a‖`,
`‖a‖ ^ p + p * ⟪J_p(a), b⟫ + (1 - δ) * pLaplaceSecondVar p a b ≤ ‖a + b‖ ^ p`. -/
theorem exists_taylor_secondVar_le_norm_add_rpow.{u} {p δ : ℝ} (hp : 1 < p) (hδ : 0 < δ) :
    ∃ η > 0, ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E),
      a ≠ 0 → ‖b‖ ≤ η * ‖a‖ →
      ‖a‖ ^ p + p * ⟪pLaplaceVec p a, b⟫_ℝ + (1 - δ) * pLaplaceSecondVar p a b ≤ ‖a + b‖ ^ p := by
  have hfac_pos : 0 < min 1 (p - 1) * (p / 2) :=
    mul_pos (lt_min zero_lt_one (sub_pos.mpr hp)) (half_pos (zero_lt_one.trans hp))
  obtain ⟨η, hη, hexp⟩ := exists_abs_norm_add_rpow_sub_taylor_le.{u} hp (mul_pos hδ hfac_pos)
  refine ⟨η, hη, fun a b ha hba ↦ ?_⟩
  have h1 := (abs_le.mp (hexp a b ha hba)).1
  have h2 := mul_le_mul_of_nonneg_left
    (mul_norm_rpow_mul_norm_sq_le_pLaplaceSecondVar hp ha b) hδ.le
  linarith

/-- **Combined Figalli–Zhang lower Taylor bound for `2 ≤ p`.** For every `δ > 0`, there exist
`η > 0` and `c > 0` depending only on `p` and `δ` such that on every real inner product space `E`,
for all `a, b : E`:
* in the localized regime `a ≠ 0` and `‖b‖ ≤ η * ‖a‖`,
  `‖a‖ ^ p + p * ⟪J_p(a), b⟫ + (1 - δ) * pLaplaceSecondVar p a b + c * ‖b‖ ^ p ≤ ‖a + b‖ ^ p`;
* globally (and in particular outside the localized regime),
  `‖a‖ ^ p + p * ⟪J_p(a), b⟫ + c * (‖a‖ ^ (p - 2) * ‖b‖ ^ 2 + ‖b‖ ^ p) ≤ ‖a + b‖ ^ p`. -/
theorem exists_figalliZhang_superquadratic_taylor_lower.{u} {p δ : ℝ} (hp : 2 ≤ p) (hδ : 0 < δ) :
    ∃ η > 0, ∃ c > 0, ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E),
      (a ≠ 0 → ‖b‖ ≤ η * ‖a‖ →
        ‖a‖ ^ p + p * ⟪pLaplaceVec p a, b⟫_ℝ +
          (1 - δ) * pLaplaceSecondVar p a b + c * ‖b‖ ^ p ≤ ‖a + b‖ ^ p) ∧
      (‖a‖ ^ p + p * ⟪pLaplaceVec p a, b⟫_ℝ +
        c * (‖a‖ ^ (p - 2) * ‖b‖ ^ 2 + ‖b‖ ^ p) ≤ ‖a + b‖ ^ p) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hp2 : 0 ≤ p - 2 := sub_nonneg.mpr hp
  obtain ⟨η₁, hη₁, hloc⟩ := exists_taylor_secondVar_le_norm_add_rpow.{u} hp1 (half_pos hδ)
  let η : ℝ := min η₁ 1
  let c₀ : ℝ := p / (32 * (8 : ℝ) ^ (p - 2))
  let c : ℝ := min c₀ (δ * p / 4)
  refine ⟨η, lt_min hη₁ zero_lt_one, c, lt_min (by positivity) (by positivity),
    fun a b ↦ ⟨fun ha hba ↦ ?_, ?_⟩⟩
  · have hba1 : ‖b‖ ≤ η₁ * ‖a‖ :=
      hba.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg a))
    have hba_le : ‖b‖ ≤ ‖a‖ :=
      hba.trans (by simpa using mul_le_mul_of_nonneg_right (min_le_right η₁ 1) (norm_nonneg a))
    have h1 := hloc a b ha hba1
    have hq_lb : (p / 2) * ‖a‖ ^ (p - 2) * ‖b‖ ^ 2 ≤ pLaplaceSecondVar p a b := by
      have := mul_norm_rpow_mul_norm_sq_le_pLaplaceSecondVar hp1 ha b
      rwa [min_eq_left (by linarith : 1 ≤ p - 1), one_mul] at this
    have hbp_le : ‖b‖ ^ p ≤ ‖a‖ ^ (p - 2) * ‖b‖ ^ 2 := by
      rcases eq_or_ne b 0 with rfl | hb
      · simp [Real.zero_rpow hp0.ne']
      · have hsplit : ‖b‖ ^ p = ‖b‖ ^ (p - 2) * ‖b‖ ^ 2 := by
          rw [← Real.rpow_natCast ‖b‖ 2, ← Real.rpow_add (norm_pos_iff.mpr hb)]
          congr 1; push_cast; ring
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg b) hba_le hp2)
          (sq_nonneg _)
    have hrem : c * ‖b‖ ^ p ≤ (δ / 2) * pLaplaceSecondVar p a b := by
      calc c * ‖b‖ ^ p
          ≤ (δ * p / 4) * ‖b‖ ^ p :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (norm_nonneg b) p)
        _ ≤ (δ * p / 4) * (‖a‖ ^ (p - 2) * ‖b‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hbp_le (by positivity)
        _ = (δ / 2) * ((p / 2) * ‖a‖ ^ (p - 2) * ‖b‖ ^ 2) := by ring
        _ ≤ (δ / 2) * pLaplaceSecondVar p a b := mul_le_mul_of_nonneg_left hq_lb (by linarith)
    linarith
  · have hglob := taylor_superquadratic_le_norm_add_rpow hp a b
    have hcm := mul_le_mul_of_nonneg_right (min_le_left c₀ (δ * p / 4))
      (by positivity : 0 ≤ ‖a‖ ^ (p - 2) * ‖b‖ ^ 2 + ‖b‖ ^ p)
    linarith

end LocalizedTaylor

/-! ### Scalar superquadratic upper Taylor inequality (`2 < q`) -/

section ScalarTaylor

/-- **Scalar superquadratic upper Taylor inequality (`2 < q`).** For every `δ > 0`, there exists
`C > 0` depending only on `q` and `δ` such that for all `a, b : ℝ`,
`|a + b| ^ q ≤ |a| ^ q + q * |a| ^ (q - 2) * a * b`
`+ (1 + δ) * (q * (q - 1) / 2) * |a| ^ (q - 2) * b ^ 2 + C * |b| ^ q`. -/
theorem exists_abs_add_rpow_le_taylor_of_two_lt {q δ : ℝ} (hq : 2 < q) (hδ : 0 < δ) :
    ∃ C > 0, ∀ a b : ℝ,
      |a + b| ^ q ≤ |a| ^ q + q * |a| ^ (q - 2) * a * b +
        (1 + δ) * (q * (q - 1) / 2) * |a| ^ (q - 2) * b ^ 2 + C * |b| ^ q := by
  have hq1 : 1 < q := by linarith
  have hq2 : 0 < q - 2 := sub_pos.mpr hq
  have hfac_pos : 0 < q * (q - 1) / 2 := by nlinarith
  obtain ⟨η, hη, hloc⟩ :=
    exists_abs_norm_add_rpow_sub_taylor_le.{0} hq1 (mul_pos hδ hfac_pos)
  let C₀ : ℝ := q * (q - 1) * 2 ^ (q - 3)
  let C : ℝ := C₀ * (η ^ (2 - q) + 1)
  have hC0_pos : 0 < C₀ := by
    have hq0 : 0 < q := by linarith
    have hq1' : 0 < q - 1 := by linarith
    positivity
  refine ⟨C, by positivity, fun a b ↦ ?_⟩
  have hgrad_eq : q * ⟪pLaplaceVec q a, b⟫_ℝ = q * |a| ^ (q - 2) * a * b := by
    simp only [pLaplaceVec_def, Real.norm_eq_abs, RCLike.inner_apply, conj_trivial, smul_eq_mul]
    ring
  by_cases hsmall : a ≠ 0 ∧ |b| ≤ η * |a|
  · have h1 := (abs_le.mp (hloc a b hsmall.1 (by simpa [Real.norm_eq_abs] using hsmall.2))).2
    simp only [Real.norm_eq_abs, hgrad_eq, pLaplaceSecondVar_real_of_two_lt hq, sq_abs] at h1
    linarith [show 0 ≤ C * |b| ^ q by positivity]
  · have hglob := norm_add_rpow_le_taylor_superquadratic hq.le a b
    simp only [Real.norm_eq_abs, hgrad_eq, sq_abs] at hglob
    have hba_le : |a| ≤ η⁻¹ * |b| := by
      rcases eq_or_ne a 0 with rfl | ha
      · simp only [abs_zero]; positivity
      · have hgt : η * |a| < |b| := lt_of_not_ge fun hle ↦ hsmall ⟨ha, hle⟩
        have := mul_le_mul_of_nonneg_left hgt.le (inv_nonneg.mpr hη.le)
        rwa [inv_mul_cancel_left₀ hη.ne'] at this
    have hcross : |a| ^ (q - 2) * b ^ 2 ≤ η ^ (2 - q) * |b| ^ q := by
      rcases eq_or_ne b 0 with rfl | hb
      · simp [Real.zero_rpow (by linarith : q ≠ 0)]
      · have hb_pos : 0 < |b| := abs_pos.mpr hb
        have h1 : |a| ^ (q - 2) ≤ (η⁻¹ * |b|) ^ (q - 2) :=
          Real.rpow_le_rpow (abs_nonneg a) hba_le hq2.le
        have h2 : (η⁻¹ * |b|) ^ (q - 2) * b ^ 2 = η ^ (2 - q) * |b| ^ q := by
          rw [Real.mul_rpow (inv_nonneg.mpr hη.le) hb_pos.le, Real.inv_rpow hη.le,
            ← Real.rpow_neg hη.le, show -(q - 2) = 2 - q by ring, ← sq_abs b, mul_assoc,
            ← Real.rpow_natCast |b| 2, ← Real.rpow_add hb_pos]
          congr 2; push_cast; ring
        exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg b)).trans_eq h2
    have hrem : C₀ * (|a| ^ (q - 2) * b ^ 2 + |b| ^ q) ≤ C * |b| ^ q := by
      calc C₀ * (|a| ^ (q - 2) * b ^ 2 + |b| ^ q)
          ≤ C₀ * (η ^ (2 - q) * |b| ^ q + |b| ^ q) :=
            mul_le_mul_of_nonneg_left (add_le_add hcross le_rfl) hC0_pos.le
        _ = C * |b| ^ q := by dsimp only [C]; ring
    linarith [show 0 ≤ (1 + δ) * (q * (q - 1) / 2) * |a| ^ (q - 2) * b ^ 2 by positivity]

end ScalarTaylor

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Exact second-order Taylor identity at `p = 2` for `a ≠ 0` on any real inner product
space `E`. -/
theorem norm_add_rpow_two_eq_taylor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : E} (ha : a ≠ 0) (b : E) :
    ‖a + b‖ ^ (2 : ℝ) =
      ‖a‖ ^ (2 : ℝ) + 2 * ⟪pLaplaceVec 2 a, b⟫_ℝ + pLaplaceSecondVar 2 a b := by
  rw [Real.rpow_two, Real.rpow_two, norm_add_sq_real, pLaplaceVec_two,
    pLaplaceSecondVar_two_of_ne ha]

/-- Strict cubic remainder witness on `ℝ` at `p = 3`, `a = 1`, `b = 1`: the second variation equals
`3` and the exact `p = 3` expansion has strictly positive remainder `8 > 7`. -/
theorem pLaplaceSecondVar_three_strict_witness :
    pLaplaceSecondVar 3 (1 : ℝ) 1 = 3 ∧
      |(1 : ℝ)| ^ (3 : ℝ) + 3 * ⟪pLaplaceVec 3 (1 : ℝ), 1⟫_ℝ + pLaplaceSecondVar 3 (1 : ℝ) 1 <
        |(1 : ℝ) + 1| ^ (3 : ℝ) := by
  have hq : pLaplaceSecondVar 3 (1 : ℝ) 1 = 3 := by
    rw [pLaplaceSecondVar_real_of_ne one_ne_zero]; norm_num
  refine ⟨hq, ?_⟩
  have hJ : ⟪pLaplaceVec 3 (1 : ℝ), 1⟫_ℝ = 1 := by simp [pLaplaceVec_def]
  have hpow : |(1 : ℝ) + 1| ^ (3 : ℝ) = 8 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have h1 : |(1 : ℝ)| ^ (3 : ℝ) = 1 := by norm_num
  rw [hq, hJ, hpow, h1]; norm_num

/-- Sharpness witness for the two-sided spectral comparability of `pLaplaceSecondVar` on
`EuclideanSpace ℝ (Fin 2)` at `p = 3`: the orthogonal direction attains the lower constant
`min 1 (p - 1) * (p / 2) = 3 / 2`, while the parallel direction attains the upper constant
`max 1 (p - 1) * (p / 2) = 3`. -/
theorem pLaplaceSecondVar_sharp_bounds_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    e₀ ≠ 0 ∧ pLaplaceSecondVar 3 e₀ e₁ = 3 / 2 ∧ pLaplaceSecondVar 3 e₀ e₀ = 3 := by
  intro e₀ e₁
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he₀_ne : e₀ ≠ 0 := by intro h; simp [h] at he₀_norm
  have hinner01 : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hinner00 : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm]; norm_num
  refine ⟨he₀_ne, ?_, ?_⟩
  · rw [pLaplaceSecondVar_of_ne 3 he₀_ne, he₀_norm, he₁_norm, hinner01]; norm_num
  · rw [pLaplaceSecondVar_of_ne 3 he₀_ne, he₀_norm, hinner00]; norm_num

end Witnesses

end TauCeti.PDE
