module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.StirlingRightHalf
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Pure-`Nat` Fixed-Point Trigonometric Evaluator

This module defines kernel-reducible pure-`Nat` fixed-point evaluators at scale $S = 10^9$ for
signed fixed-point values and $(\cos, \sin)$, together with sound real-analytic error bounds.

## Main Definitions
- `Nat.ExplicitPrimeAbundancy.fxVal`: signed real value of a `(Bool × ℕ)` pair at scale $10^9$.
- `Nat.ExplicitPrimeAbundancy.fxSignedSub`: subtract a non-negative magnitude from a signed pair.
- `Nat.ExplicitPrimeAbundancy.cosSinSigned`: fixed-point $(\cos, \sin)$ evaluator.
-/

@[expose] public section

open Real Complex

namespace Nat.ExplicitPrimeAbundancy

/-! ### Signed Fixed-Point Representation at Scale `10^9` -/

/-- Real value of a signed fixed-point pair `(isPos, mag)` at scale `10^9`. -/
noncomputable def fxVal (p : Bool × ℕ) : ℝ :=
  if p.1 then (p.2 : ℝ) / 1000000000 else -((p.2 : ℝ) / 1000000000)

/-- Evaluation of `fxVal` on a non-negative pair. -/
@[simp] theorem fxVal_true (n : ℕ) : fxVal (true, n) = (n : ℝ) / 1000000000 := rfl

/-- Evaluation of `fxVal` on a non-positive pair. -/
@[simp] theorem fxVal_false (n : ℕ) : fxVal (false, n) = -((n : ℝ) / 1000000000) := rfl

/-- Subtract a non-negative fixed-point magnitude `b` from a signed fixed-point value `a`. -/
def fxSignedSub (a : Bool × ℕ) (b : ℕ) : Bool × ℕ :=
  match a.1 with
  | true =>
    match Nat.ble b a.2 with
    | true => (true, a.2 - b)
    | false => (false, b - a.2)
  | false => (false, a.2 + b)

/-- Subtracting zero from a signed fixed-point pair is the identity. -/
@[simp] theorem fxSignedSub_zero (a : Bool × ℕ) : fxSignedSub a 0 = a := by
  rcases a with ⟨b, n⟩
  cases b <;> rfl

private lemma ble_true_iff {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := by
  rwa [Nat.ble_eq] at h

private lemma ble_false_iff {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  have h1 : ¬ (Nat.ble a b = true) := by simp [h]
  rw [Nat.ble_eq] at h1
  omega

/-- Exact real semantics of `fxSignedSub`. -/
theorem fxVal_fxSignedSub (a : Bool × ℕ) (b : ℕ) :
    fxVal (fxSignedSub a b) = fxVal a - (b : ℝ) / 1000000000 := by
  rcases a with ⟨s, n⟩
  cases s
  · simp only [fxSignedSub, fxVal_false, Nat.cast_add]; ring
  · simp only [fxSignedSub]
    rcases Bool.eq_false_or_eq_true (Nat.ble b n) with h | h
    · have hle : b ≤ n := ble_true_iff h
      rw [h]
      simp only [fxVal_true, Nat.cast_sub hle]; ring
    · have hlt : n < b := ble_false_iff h
      rw [h]
      simp only [fxVal_false, fxVal_true, Nat.cast_sub hlt.le]; ring

/-! ### Pure-`Nat` Trigonometric Evaluators -/

/-- Horner polynomial approximation to `10^9 * cos(x / 10^9)` on `[0, π/4]`. -/
def cosSmall (x : ℕ) : ℕ :=
  let S := 1000000000
  let y := (x * x) / S
  let t4 := S - y / 56
  let t3 := S - ((y * t4) / S) / 30
  let t2 := S - ((y * t3) / S) / 12
  S - ((y * t2) / S) / 2

/-- Horner polynomial approximation to `10^9 * sin(x / 10^9)` on `[0, π/4]`. -/
def sinSmall (x : ℕ) : ℕ :=
  let S := 1000000000
  let y := (x * x) / S
  let u4 := S - y / 72
  let u3 := S - ((y * u4) / S) / 42
  let u2 := S - ((y * u3) / S) / 20
  let u1 := S - ((y * u2) / S) / 6
  (x * u1) / S

/-- Fixed-point `(cos, sin)` pair for a non-negative angle `a / 10^9`. -/
def cosSinNonneg (a : ℕ) : (Bool × ℕ) × (Bool × ℕ) :=
  let r := ((a * 1000) % 6283185307180) / 1000
  let piFix := 3141592654
  let piHalf := 1570796327
  let piQuarter := 785398163
  let cpos1 := Nat.ble r piFix
  let spos1 := cpos1
  let r1 := cond cpos1 r (r - piFix)
  let inFirst := Nat.ble r1 piHalf
  let cpos2 := cond inFirst cpos1 (Bool.not cpos1)
  let r2 := cond inFirst r1 (piFix - r1)
  match Nat.ble r2 piQuarter with
  | true => ((cpos2, cosSmall r2), (spos1, sinSmall r2))
  | false =>
    let r3 := piHalf - r2
    ((cpos2, sinSmall r3), (spos1, cosSmall r3))

/-- Fixed-point `(cos, sin)` pair for a signed angle `ang`. -/
def cosSinSigned (ang : Bool × ℕ) : (Bool × ℕ) × (Bool × ℕ) :=
  let cs := cosSinNonneg ang.2
  match ang.1 with
  | true => cs
  | false => (cs.1, (Bool.not cs.2.1, cs.2.2))

/-! ### Elementary `Nat` Division and Constant Enclosures -/

/-- Natural division is at most real division. -/
theorem natDiv_le_real_div (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hb_pos]
  exact_mod_cast Nat.div_mul_le_self a b

/-- Truncation error of natural division is strictly less than `1`. -/
theorem real_div_sub_natDiv_lt_one (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) - ((a / b : ℕ) : ℝ) < 1 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hmod : a < (a / b + 1) * b := by
    have h1 := Nat.div_add_mod a b
    have h2 := Nat.mod_lt a hb
    nlinarith
  have hmod' : (a : ℝ) < (((a / b : ℕ) : ℝ) + 1) * (b : ℝ) := by exact_mod_cast hmod
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hb_pos]
  linarith

/-- Absolute truncation error of natural division is at most `1`. -/
theorem abs_natDiv_sub_real_div_le_one (a b : ℕ) (hb : 0 < b) :
    |((a / b : ℕ) : ℝ) - (a : ℝ) / (b : ℝ)| ≤ 1 := by
  rw [abs_le]
  have h1 := natDiv_le_real_div a b hb
  have h2 := real_div_sub_natDiv_lt_one a b hb
  constructor <;> linarith

/-- Scaled truncation error of natural division is at most `1 / S`. -/
theorem abs_natDiv_scale_le {a b : ℕ} (hb : 0 < b) {S : ℝ} (hS : 0 < S) :
    |((a / b : ℕ) : ℝ) / S - ((a : ℝ) / (b : ℝ)) / S| ≤ 1 / S := by
  rw [← sub_div, abs_div, abs_of_pos hS]
  exact div_le_div_of_nonneg_right (abs_natDiv_sub_real_div_le_one a b hb) hS.le

private lemma abs_two_pi_sub_ms_le :
    |2 * Real.pi - (6283185307180 : ℝ) / 1000000000000| ≤ 1 / 1000000000000 := by
  rw [abs_le]; constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

private lemma abs_pi_sub_fix_le :
    |Real.pi - (3141592654 : ℝ) / 1000000000| ≤ 1 / 1000000000 := by
  rw [abs_le]; constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

private lemma abs_pi_div_two_sub_fix_le :
    |Real.pi / 2 - (1570796327 : ℝ) / 1000000000| ≤ 1 / 1000000000 := by
  rw [abs_le]; constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

/-! ### Soundness of `cosSmall`, `sinSmall`, and `cosSinSigned` -/

private lemma exp_I_mul_taylor_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 785398164 / 1000000000) :
    ‖Complex.exp ((r : ℂ) * I) -
        ∑ m ∈ Finset.range 10, ((r : ℂ) * I) ^ m / (Nat.factorial m : ℂ)‖ ≤
      28 / 1000000000 := by
  have hnr : ‖(r : ℂ) * I‖ = r := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_nonneg hr0]
  have hnorm : ‖(r : ℂ) * I‖ ≤ 1 := by rw [hnr]; linarith
  have hbd := Complex.exp_bound (x := (r : ℂ) * I) hnorm (n := 10) (by omega)
  rw [hnr] at hbd
  have hpow : r ^ 10 ≤ (785398164 / 1000000000 : ℝ) ^ 10 := pow_le_pow_left₀ hr0 hr1 10
  have hnum : (785398164 / 1000000000 : ℝ) ^ 10 *
      ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) ≤ 28 / 1000000000 := by
    norm_num [Nat.factorial]
  refine hbd.trans ?_
  calc r ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * 10))
      ≤ (785398164 / 1000000000 : ℝ) ^ 10 *
          ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ ≤ 28 / 1000000000 := hnum

private lemma sum_exp_I_range10 (r : ℝ) :
    ∑ m ∈ Finset.range 10, ((r : ℂ) * I) ^ m / (Nat.factorial m : ℂ) =
      (((1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720 + r ^ 8 / 40320 : ℝ) : ℂ) +
       ((r - r ^ 3 / 6 + r ^ 5 / 120 - r ^ 7 / 5040 + r ^ 9 / 362880 : ℝ) : ℂ) * I) := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    pow_zero, pow_one, Nat.cast_one, div_one, zero_add]
  have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, hI2]; ring
  have hI4 : (I : ℂ) ^ 4 = 1 := by rw [pow_succ, hI3]; ring_nf; rw [hI2]; ring
  have hI5 : (I : ℂ) ^ 5 = I := by rw [pow_succ, hI4, one_mul]
  have hI6 : (I : ℂ) ^ 6 = -1 := by rw [pow_succ, hI5, ← sq, hI2]
  have hI7 : (I : ℂ) ^ 7 = -I := by rw [pow_succ, hI6]; ring
  have hI8 : (I : ℂ) ^ 8 = 1 := by rw [pow_succ, hI7]; ring_nf; rw [hI2]; ring
  have hI9 : (I : ℂ) ^ 9 = I := by rw [pow_succ, hI8, one_mul]
  simp only [mul_pow, hI2, hI3, hI4, hI5, hI6, hI7, hI8, hI9]
  push_cast
  ring

private lemma cos_taylor_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 785398164 / 1000000000) :
    |Real.cos r - (1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720 + r ^ 8 / 40320)| ≤
      28 / 1000000000 := by
  have hre := (Complex.abs_re_le_norm _).trans (exp_I_mul_taylor_bound hr0 hr1)
  rw [sum_exp_I_range10, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.add_re,
    Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero] at hre
  exact hre

private lemma sin_taylor_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 785398164 / 1000000000) :
    |Real.sin r - (r - r ^ 3 / 6 + r ^ 5 / 120 - r ^ 7 / 5040 + r ^ 9 / 362880)| ≤
      28 / 1000000000 := by
  have him := (Complex.abs_im_le_norm _).trans (exp_I_mul_taylor_bound hr0 hr1)
  rw [sum_exp_I_range10, Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.add_im,
    Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add] at him
  exact him

private lemma horner_step_err {S : ℕ} (hS : S = 1000000000) {y t d : ℕ}
    {Y T E : ℝ} (hd : 0 < d) (hy : y ≤ S) (ht : t ≤ S)
    (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1)
    (heY : |(y : ℝ) / (S : ℝ) - Y| ≤ 1 / (S : ℝ))
    (heT : |(t : ℝ) / (S : ℝ) - T| ≤ E) :
    S - ((y * t) / S) / d ≤ S ∧
    |((S - ((y * t) / S) / d : ℕ) : ℝ) / (S : ℝ) - (1 - Y * T / (d : ℝ))| ≤
      (E + 3 / (S : ℝ)) / (d : ℝ) + 1 / (S : ℝ) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by rw [hS]; norm_num
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hyt_le : (y * t) / S ≤ S := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; nlinarith
  have hdiv_le : ((y * t) / S) / d ≤ S := (Nat.div_le_self _ _).trans hyt_le
  refine ⟨Nat.sub_le _ _, ?_⟩
  have hu_eq : ((S - ((y * t) / S) / d : ℕ) : ℝ) / (S : ℝ) =
      1 - ((((y * t) / S) / d : ℕ) : ℝ) / (S : ℝ) := by
    rw [Nat.cast_sub hdiv_le, sub_div, div_self hSpos.ne']
  rw [hu_eq]
  have h1 : |((((y * t) / S) / d : ℕ) : ℝ) / (S : ℝ) -
      ((((y * t) / S : ℕ) : ℝ) / (S : ℝ)) / (d : ℝ)| ≤ 1 / (S : ℝ) := by
    have := abs_natDiv_scale_le (a := (y * t) / S) hd hSpos
    have hrew : ((((y * t) / S : ℕ) : ℝ) / (d : ℝ)) / (S : ℝ) =
        ((((y * t) / S : ℕ) : ℝ) / (S : ℝ)) / (d : ℝ) := by ring
    rwa [hrew] at this
  have h2 : |(((y * t) / S : ℕ) : ℝ) / (S : ℝ) -
      ((y : ℝ) / (S : ℝ)) * ((t : ℝ) / (S : ℝ))| ≤ 1 / (S : ℝ) := by
    have := abs_natDiv_scale_le (a := y * t) (b := S) (by omega) hSpos
    have hrew : ((y * t : ℕ) : ℝ) / (S : ℝ) / (S : ℝ) =
        ((y : ℝ) / (S : ℝ)) * ((t : ℝ) / (S : ℝ)) := by push_cast; ring
    rwa [hrew] at this
  have h3 : |((y : ℝ) / (S : ℝ)) * ((t : ℝ) / (S : ℝ)) - Y * T| ≤ E + 1 / (S : ℝ) := by
    have hsp : ((y : ℝ) / (S : ℝ)) * ((t : ℝ) / (S : ℝ)) - Y * T =
        ((y : ℝ) / (S : ℝ) - Y) * ((t : ℝ) / (S : ℝ)) + Y * ((t : ℝ) / (S : ℝ) - T) := by ring
    rw [hsp]
    have ht_le1 : |(t : ℝ) / (S : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one hSpos]; exact_mod_cast ht
    have hA : |((y : ℝ) / (S : ℝ) - Y) * ((t : ℝ) / (S : ℝ))| ≤ 1 / (S : ℝ) := by
      rw [abs_mul]
      calc |(y : ℝ) / (S : ℝ) - Y| * |(t : ℝ) / (S : ℝ)| ≤ (1 / (S : ℝ)) * 1 :=
            _root_.mul_le_mul heY ht_le1 (abs_nonneg _) (by positivity)
        _ = 1 / (S : ℝ) := mul_one _
    have hB : |Y * ((t : ℝ) / (S : ℝ) - T)| ≤ E := by
      rw [abs_mul, abs_of_nonneg hY0]
      calc Y * |(t : ℝ) / (S : ℝ) - T| ≤ 1 * E :=
            _root_.mul_le_mul hY1 heT (abs_nonneg _) (by norm_num)
        _ = E := one_mul _
    exact (abs_add_le _ _).trans (by linarith)
  have h23 : |(((y * t) / S : ℕ) : ℝ) / (S : ℝ) - Y * T| ≤ E + 2 / (S : ℝ) := by
    have hsp : (((y * t) / S : ℕ) : ℝ) / (S : ℝ) - Y * T =
        ((((y * t) / S : ℕ) : ℝ) / (S : ℝ) - ((y : ℝ) / (S : ℝ)) * ((t : ℝ) / (S : ℝ))) +
        (((y : ℝ) / (S : ℝ)) * ((t : ℝ) / (S : ℝ)) - Y * T) := by ring
    have h2s : (1 : ℝ) / (S : ℝ) + (E + 1 / (S : ℝ)) = E + 2 / (S : ℝ) := by ring
    rw [hsp]; exact (abs_add_le _ _).trans (by linarith)
  have h23d : |((((y * t) / S : ℕ) : ℝ) / (S : ℝ)) / (d : ℝ) - Y * T / (d : ℝ)| ≤
      (E + 2 / (S : ℝ)) / (d : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hd_pos]
    exact div_le_div_of_nonneg_right h23 hd_pos.le
  have htot : |((((y * t) / S) / d : ℕ) : ℝ) / (S : ℝ) - Y * T / (d : ℝ)| ≤
      (E + 3 / (S : ℝ)) / (d : ℝ) + 1 / (S : ℝ) := by
    have hsp : ((((y * t) / S) / d : ℕ) : ℝ) / (S : ℝ) - Y * T / (d : ℝ) =
        (((((y * t) / S) / d : ℕ) : ℝ) / (S : ℝ) -
          ((((y * t) / S : ℕ) : ℝ) / (S : ℝ)) / (d : ℝ)) +
        (((((y * t) / S : ℕ) : ℝ) / (S : ℝ)) / (d : ℝ) - Y * T / (d : ℝ)) := by ring
    rw [hsp]
    refine (abs_add_le _ _).trans ?_
    have h3s : (E + 2 / (S : ℝ)) / (d : ℝ) ≤ (E + 3 / (S : ℝ)) / (d : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hd_pos.le
      rw [show (3 : ℝ) / (S : ℝ) = 2 / (S : ℝ) + 1 / (S : ℝ) by ring]
      linarith [show (0 : ℝ) ≤ 1 / (S : ℝ) by positivity]
    linarith
  have hrew : (1 - ((((y * t) / S) / d : ℕ) : ℝ) / (S : ℝ)) - (1 - Y * T / (d : ℝ)) =
      -(((((y * t) / S) / d : ℕ) : ℝ) / (S : ℝ) - Y * T / (d : ℝ)) := by ring
  rw [hrew, abs_neg]
  exact htot

private lemma cosSmall_le_scale (x : ℕ) : cosSmall x ≤ 1000000000 := Nat.sub_le _ _

private lemma sinSmall_le_scale {x : ℕ} (hx : x ≤ 1000000000) : sinSmall x ≤ 1000000000 := by
  dsimp [sinSmall]
  have hu1 : 1000000000 - ((x * x / 1000000000 * (1000000000 - ((x * x / 1000000000 *
      (1000000000 - ((x * x / 1000000000 * (1000000000 - x * x / 1000000000 / 72)) /
        1000000000) / 42)) / 1000000000) / 20)) / 1000000000) / 6 ≤ 1000000000 := Nat.sub_le _ _
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  nlinarith

private lemma abs_cosSmall_sub_cos_le {x : ℕ} (hx : x ≤ 785398164) :
    |((cosSmall x : ℕ) : ℝ) / 1000000000 - Real.cos ((x : ℝ) / 1000000000)| ≤
      35 / 1000000000 := by
  set S : ℕ := 1000000000
  set r : ℝ := (x : ℝ) / (S : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 785398164 / 1000000000 := by
    dsimp [r, S]; exact div_le_div_of_nonneg_right (by exact_mod_cast hx) (by norm_num)
  set y : ℕ := (x * x) / S
  have hy_le : y ≤ S := by
    dsimp [y, S]; rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; nlinarith
  have hY0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hY1 : r ^ 2 ≤ 1 := by nlinarith
  have heY : |(y : ℝ) / (S : ℝ) - r ^ 2| ≤ 1 / (S : ℝ) := by
    have := abs_natDiv_scale_le (a := x * x) (b := S) (by omega) (by positivity : (0 : ℝ) < S)
    have hrew : ((x * x : ℕ) : ℝ) / (S : ℝ) / (S : ℝ) = r ^ 2 := by
      dsimp [r]; push_cast; ring
    rwa [hrew] at this
  set t4 : ℕ := S - y / 56
  have ht4_le : t4 ≤ S := Nat.sub_le _ _
  have heT4 : |(t4 : ℝ) / (S : ℝ) - (1 - r ^ 2 / 56)| ≤ 2 / (S : ℝ) := by
    have hdiv_le : y / 56 ≤ S := (Nat.div_le_self _ _).trans hy_le
    have ht4_eq : (t4 : ℝ) / (S : ℝ) = 1 - ((y / 56 : ℕ) : ℝ) / (S : ℝ) := by
      dsimp [t4]; rw [Nat.cast_sub hdiv_le, sub_div, div_self (by positivity)]
    rw [ht4_eq]
    have h1 : |((y / 56 : ℕ) : ℝ) / (S : ℝ) - ((y : ℝ) / (S : ℝ)) / 56| ≤ 1 / (S : ℝ) := by
      have := abs_natDiv_scale_le (a := y) (b := 56) (by omega) (by positivity : (0 : ℝ) < S)
      have hrew : ((y : ℝ) / (56 : ℕ)) / (S : ℝ) = ((y : ℝ) / (S : ℝ)) / 56 := by push_cast; ring
      rwa [hrew] at this
    have h2 : |((y : ℝ) / (S : ℝ)) / 56 - r ^ 2 / 56| ≤ (1 / (S : ℝ)) / 56 := by
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 56)]
      exact div_le_div_of_nonneg_right heY (by norm_num)
    have hrew : (1 - ((y / 56 : ℕ) : ℝ) / (S : ℝ)) - (1 - r ^ 2 / 56) =
        -((((y / 56 : ℕ) : ℝ) / (S : ℝ) - ((y : ℝ) / (S : ℝ)) / 56) +
          (((y : ℝ) / (S : ℝ)) / 56 - r ^ 2 / 56)) := by ring
    rw [hrew, abs_neg]
    refine (abs_add_le _ _).trans ?_
    have : (1 / (S : ℝ)) / 56 ≤ 1 / (S : ℝ) := by dsimp [S]; norm_num
    have h2s : (1 : ℝ) / (S : ℝ) + 1 / (S : ℝ) = 2 / (S : ℝ) := by ring
    linarith
  have h3 := horner_step_err (S := S) rfl (y := y) (t := t4) (d := 30) (by omega)
    hy_le ht4_le hY0 hY1 heY heT4
  have h2 := horner_step_err (S := S) rfl (y := y) (d := 12) (by omega)
    hy_le h3.1 hY0 hY1 heY h3.2
  have h1 := horner_step_err (S := S) rfl (y := y) (d := 2) (by omega)
    hy_le h2.1 hY0 hY1 heY h2.2
  have hpoly : 1 - r ^ 2 * (1 - r ^ 2 * (1 - r ^ 2 * (1 - r ^ 2 / 56) / 30) / 12) / 2 =
      1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720 + r ^ 8 / 40320 := by ring
  have h1_err : |((cosSmall x : ℕ) : ℝ) / 1000000000 -
      (1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720 + r ^ 8 / 40320)| ≤ 7 / 1000000000 := by
    have hb := h1.2
    push_cast at hb
    rw [hpoly] at hb
    have hcos_eq : cosSmall x = S - y * (S - y * (S - y * t4 / S / 30) / S / 12) / S / 2 := rfl
    rw [hcos_eq]
    dsimp only [S] at hb ⊢
    refine le_trans hb ?_
    norm_num
  have htay := cos_taylor_bound hr0 hr1
  have hsp : ((cosSmall x : ℕ) : ℝ) / 1000000000 - Real.cos r =
      (((cosSmall x : ℕ) : ℝ) / 1000000000 -
        (1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720 + r ^ 8 / 40320)) -
      (Real.cos r - (1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720 + r ^ 8 / 40320)) := by ring
  rw [show (x : ℝ) / 1000000000 = r from rfl, hsp]
  exact (abs_sub _ _).trans (by linarith)

private lemma abs_sinSmall_sub_sin_le {x : ℕ} (hx : x ≤ 785398164) :
    |((sinSmall x : ℕ) : ℝ) / 1000000000 - Real.sin ((x : ℝ) / 1000000000)| ≤
      35 / 1000000000 := by
  set S : ℕ := 1000000000
  set r : ℝ := (x : ℝ) / (S : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 785398164 / 1000000000 := by
    dsimp [r, S]; exact div_le_div_of_nonneg_right (by exact_mod_cast hx) (by norm_num)
  set y : ℕ := (x * x) / S
  have hy_le : y ≤ S := by
    dsimp [y, S]; rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; nlinarith
  have hY0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hY1 : r ^ 2 ≤ 1 := by nlinarith
  have heY : |(y : ℝ) / (S : ℝ) - r ^ 2| ≤ 1 / (S : ℝ) := by
    have := abs_natDiv_scale_le (a := x * x) (b := S) (by omega) (by positivity : (0 : ℝ) < S)
    have hrew : ((x * x : ℕ) : ℝ) / (S : ℝ) / (S : ℝ) = r ^ 2 := by
      dsimp [r]; push_cast; ring
    rwa [hrew] at this
  set u4 : ℕ := S - y / 72
  have hu4_le : u4 ≤ S := Nat.sub_le _ _
  have heU4 : |(u4 : ℝ) / (S : ℝ) - (1 - r ^ 2 / 72)| ≤ 2 / (S : ℝ) := by
    have hdiv_le : y / 72 ≤ S := (Nat.div_le_self _ _).trans hy_le
    have hu4_eq : (u4 : ℝ) / (S : ℝ) = 1 - ((y / 72 : ℕ) : ℝ) / (S : ℝ) := by
      dsimp [u4]; rw [Nat.cast_sub hdiv_le, sub_div, div_self (by positivity)]
    rw [hu4_eq]
    have h1 : |((y / 72 : ℕ) : ℝ) / (S : ℝ) - ((y : ℝ) / (S : ℝ)) / 72| ≤ 1 / (S : ℝ) := by
      have := abs_natDiv_scale_le (a := y) (b := 72) (by omega) (by positivity : (0 : ℝ) < S)
      have hrew : ((y : ℝ) / (72 : ℕ)) / (S : ℝ) = ((y : ℝ) / (S : ℝ)) / 72 := by push_cast; ring
      rwa [hrew] at this
    have h2 : |((y : ℝ) / (S : ℝ)) / 72 - r ^ 2 / 72| ≤ (1 / (S : ℝ)) / 72 := by
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 72)]
      exact div_le_div_of_nonneg_right heY (by norm_num)
    have hrew : (1 - ((y / 72 : ℕ) : ℝ) / (S : ℝ)) - (1 - r ^ 2 / 72) =
        -((((y / 72 : ℕ) : ℝ) / (S : ℝ) - ((y : ℝ) / (S : ℝ)) / 72) +
          (((y : ℝ) / (S : ℝ)) / 72 - r ^ 2 / 72)) := by ring
    rw [hrew, abs_neg]
    refine (abs_add_le _ _).trans ?_
    have : (1 / (S : ℝ)) / 72 ≤ 1 / (S : ℝ) := by dsimp [S]; norm_num
    have h2s : (1 : ℝ) / (S : ℝ) + 1 / (S : ℝ) = 2 / (S : ℝ) := by ring
    linarith
  have h3 := horner_step_err (S := S) rfl (y := y) (t := u4) (d := 42) (by omega)
    hy_le hu4_le hY0 hY1 heY heU4
  have h2 := horner_step_err (S := S) rfl (y := y) (d := 20) (by omega)
    hy_le h3.1 hY0 hY1 heY h3.2
  have h1 := horner_step_err (S := S) rfl (y := y) (d := 6) (by omega)
    hy_le h2.1 hY0 hY1 heY h2.2
  set u1 : ℕ := S - ((y * (S - ((y * (S - ((y * u4) / S) / 42)) / S) / 20)) / S) / 6
  set U1 : ℝ := 1 - r ^ 2 * (1 - r ^ 2 * (1 - r ^ 2 * (1 - r ^ 2 / 72) / 42) / 20) / 6
  have hu1_err : |(u1 : ℝ) / (S : ℝ) - U1| ≤ 5 / (S : ℝ) := by
    have hb := h1.2
    push_cast at hb
    refine le_trans hb ?_
    dsimp [S]; norm_num
  have hmul_err : |(((x * u1) / S : ℕ) : ℝ) / (S : ℝ) - r * U1| ≤ 7 / (S : ℝ) := by
    have hdiv := abs_natDiv_scale_le (a := x * u1) (b := S) (by omega)
      (by positivity : (0 : ℝ) < S)
    have hdiv' : |(((x * u1) / S : ℕ) : ℝ) / (S : ℝ) - r * ((u1 : ℝ) / (S : ℝ))| ≤
        1 / (S : ℝ) := by
      have hrew : ((x * u1 : ℕ) : ℝ) / (S : ℝ) / (S : ℝ) = r * ((u1 : ℝ) / (S : ℝ)) := by
        dsimp [r]; push_cast; ring
      rwa [hrew] at hdiv
    have hprod : |r * ((u1 : ℝ) / (S : ℝ)) - r * U1| ≤ 5 / (S : ℝ) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hr0]
      calc r * |(u1 : ℝ) / (S : ℝ) - U1| ≤ 1 * (5 / (S : ℝ)) :=
            _root_.mul_le_mul (by linarith) hu1_err (abs_nonneg _) (by norm_num)
        _ = 5 / (S : ℝ) := one_mul _
    have hsp : (((x * u1) / S : ℕ) : ℝ) / (S : ℝ) - r * U1 =
        ((((x * u1) / S : ℕ) : ℝ) / (S : ℝ) - r * ((u1 : ℝ) / (S : ℝ))) +
        (r * ((u1 : ℝ) / (S : ℝ)) - r * U1) := by ring
    rw [hsp]
    refine (abs_add_le _ _).trans ?_
    have h7s : (1 : ℝ) / (S : ℝ) + 5 / (S : ℝ) ≤ 7 / (S : ℝ) := by dsimp [S]; norm_num
    linarith
  have hpoly : r * U1 = r - r ^ 3 / 6 + r ^ 5 / 120 - r ^ 7 / 5040 + r ^ 9 / 362880 := by
    dsimp [U1]; ring
  rw [hpoly] at hmul_err
  have htay := sin_taylor_bound hr0 hr1
  have hsin_eq : sinSmall x = (x * u1) / S := rfl
  have hsp : ((sinSmall x : ℕ) : ℝ) / 1000000000 - Real.sin r =
      ((((x * u1) / S : ℕ) : ℝ) / (S : ℝ) -
        (r - r ^ 3 / 6 + r ^ 5 / 120 - r ^ 7 / 5040 + r ^ 9 / 362880)) -
      (Real.sin r - (r - r ^ 3 / 6 + r ^ 5 / 120 - r ^ 7 / 5040 + r ^ 9 / 362880)) := by
    rw [hsin_eq]; dsimp [S]; ring
  rw [show (x : ℝ) / 1000000000 = r from rfl, hsp]
  exact (abs_sub _ _).trans (by dsimp [S] at hmul_err; linarith)

/-- Magnitude of both outputs of `cosSinSigned` is bounded by `10^9`. -/
theorem cosSinSigned_mag_le (ang : Bool × ℕ) :
    (cosSinSigned ang).1.2 ≤ 1000000000 ∧ (cosSinSigned ang).2.2 ≤ 1000000000 := by
  have hnn : ∀ a : ℕ, (cosSinNonneg a).1.2 ≤ 1000000000 ∧ (cosSinNonneg a).2.2 ≤ 1000000000 := by
    intro a
    dsimp only [cosSinNonneg]
    set r := ((a * 1000) % 6283185307180) / 1000
    set cpos1 := Nat.ble r 3141592654
    set r1 := cond cpos1 r (r - 3141592654)
    set inFirst := Nat.ble r1 1570796327
    set r2 := cond inFirst r1 (3141592654 - r1)
    have hr2_le : r2 ≤ 1570796327 := by
      rcases Bool.eq_false_or_eq_true inFirst with h1 | h1
      · dsimp [r2]; rw [h1, Bool.cond_true]; exact ble_true_iff h1
      · dsimp [r2]; rw [h1, Bool.cond_false]
        have hgt : 1570796327 < r1 := ble_false_iff h1
        omega
    rcases Bool.eq_false_or_eq_true (Nat.ble r2 785398163) with hq | hq
    · rw [hq]
      have hle : r2 ≤ 785398163 := ble_true_iff hq
      exact ⟨cosSmall_le_scale _, sinSmall_le_scale (by omega)⟩
    · rw [hq]
      have hgt : 785398163 < r2 := ble_false_iff hq
      have hr3_le : 1570796327 - r2 ≤ 1000000000 := by omega
      exact ⟨sinSmall_le_scale hr3_le, cosSmall_le_scale _⟩
  rcases ang with ⟨b, a⟩
  cases b <;> simpa [cosSinSigned] using hnn a

private lemma abs_cos_sub_cos_le_abs (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  have h := Real.cos_sub_cos x y
  rw [h, abs_mul, abs_mul, abs_neg, abs_two]
  have h1 : |Real.sin ((x + y) / 2)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : |Real.sin ((x - y) / 2)| ≤ |(x - y) / 2| := Real.abs_sin_le_abs
  calc 2 * |Real.sin ((x + y) / 2)| * |Real.sin ((x - y) / 2)|
      ≤ 2 * 1 * |(x - y) / 2| :=
        _root_.mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
          (abs_nonneg _) (by norm_num)
    _ = |x - y| := by rw [abs_div, abs_two]; ring

private lemma abs_sin_sub_sin_le_abs (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  have h := Real.sin_sub_sin x y
  rw [h, abs_mul, abs_mul, abs_two]
  have h1 : |Real.sin ((x - y) / 2)| ≤ |(x - y) / 2| := Real.abs_sin_le_abs
  have h2 : |Real.cos ((x + y) / 2)| ≤ 1 := Real.abs_cos_le_one _
  calc 2 * |Real.sin ((x - y) / 2)| * |Real.cos ((x + y) / 2)|
      ≤ 2 * |(x - y) / 2| * 1 :=
        _root_.mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
          (abs_nonneg _) (by positivity)
    _ = |x - y| := by rw [abs_div, abs_two]; ring

private lemma cosSinNonneg_sound {a : ℕ} (ha : a ≤ 20000000000000) :
    |fxVal (cosSinNonneg a).1 - Real.cos ((a : ℝ) / 1000000000)| ≤ 45 / 1000000000 ∧
    |fxVal (cosSinNonneg a).2 - Real.sin ((a : ℝ) / 1000000000)| ≤ 45 / 1000000000 := by
  set S : ℝ := 1000000000
  have hSpos : (0 : ℝ) < S := by dsimp [S]; norm_num
  set k : ℕ := (a * 1000) / 6283185307180
  set rem : ℕ := (a * 1000) % 6283185307180
  set r : ℕ := rem / 1000
  have hk_le : k ≤ 3200 := by
    dsimp [k]; rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
  have hrem_lt : rem < 6283185307180 := Nat.mod_lt _ (by omega)
  have hr_lt : r < 6283185308 := by
    dsimp [r]; rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
  have hdiv_mod : a * 1000 = k * 6283185307180 + rem := by
    dsimp [k, rem]; exact (Nat.div_add_mod' (a * 1000) 6283185307180).symm
  have hshift_err : |((a : ℝ) / S - (k : ℝ) * (2 * Real.pi)) - (r : ℝ) / S| ≤ 5 / S := by
    have hrem_r : |(rem : ℝ) / 1000000000000 - (r : ℝ) / S| ≤ 1 / S := by
      have h1 := abs_natDiv_sub_real_div_le_one rem 1000 (by omega)
      have heq : (rem : ℝ) / 1000000000000 - (r : ℝ) / S =
          -((r : ℝ) - (rem : ℝ) / 1000) / S := by dsimp [S]; ring
      rw [heq, abs_div, abs_neg, abs_of_pos hSpos]
      exact div_le_div_of_nonneg_right h1 hSpos.le
    have hdm_real : (a : ℝ) / S = (k : ℝ) * ((6283185307180 : ℝ) / 1000000000000) +
        (rem : ℝ) / 1000000000000 := by
      have hdm : ((a * 1000 : ℕ) : ℝ) = ((k * 6283185307180 + rem : ℕ) : ℝ) := by
        exact_mod_cast hdiv_mod
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hdm
      dsimp [S]; linarith
    have hsp : ((a : ℝ) / S - (k : ℝ) * (2 * Real.pi)) - (r : ℝ) / S =
        (k : ℝ) * ((6283185307180 : ℝ) / 1000000000000 - 2 * Real.pi) +
        ((rem : ℝ) / 1000000000000 - (r : ℝ) / S) := by linarith [hdm_real]
    rw [hsp]
    have hk_term : |(k : ℝ) * ((6283185307180 : ℝ) / 1000000000000 - 2 * Real.pi)| ≤ 4 / S := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_sub_comm]
      have hk_r : (k : ℝ) ≤ 3200 := by exact_mod_cast hk_le
      calc (k : ℝ) * |2 * Real.pi - 6283185307180 / 1000000000000|
          ≤ 3200 * (1 / 1000000000000) :=
            _root_.mul_le_mul hk_r abs_two_pi_sub_ms_le (abs_nonneg _) (by norm_num)
        _ ≤ 4 / S := by dsimp [S]; norm_num
    have h5s : (4 : ℝ) / S + 1 / S = 5 / S := by ring
    exact (abs_add_le _ _).trans (by linarith)
  have hcos_shift : |Real.cos ((r : ℝ) / S) - Real.cos ((a : ℝ) / S)| ≤ 5 / S := by
    have hper : Real.cos ((a : ℝ) / S - (k : ℝ) * (2 * Real.pi)) = Real.cos ((a : ℝ) / S) := by
      rw [sub_eq_add_neg, show -((k : ℝ) * (2 * Real.pi)) = ((-(k : ℤ) : ℤ) : ℝ) * (2 * Real.pi)
        by push_cast; ring]
      exact Real.cos_add_int_mul_two_pi _ _
    rw [← hper, abs_sub_comm]
    exact (abs_cos_sub_cos_le_abs _ _).trans hshift_err
  have hsin_shift : |Real.sin ((r : ℝ) / S) - Real.sin ((a : ℝ) / S)| ≤ 5 / S := by
    have hper : Real.sin ((a : ℝ) / S - (k : ℝ) * (2 * Real.pi)) = Real.sin ((a : ℝ) / S) := by
      rw [sub_eq_add_neg, show -((k : ℝ) * (2 * Real.pi)) = ((-(k : ℤ) : ℤ) : ℝ) * (2 * Real.pi)
        by push_cast; ring]
      exact Real.sin_add_int_mul_two_pi _ _
    rw [← hper, abs_sub_comm]
    exact (abs_sin_sub_sin_le_abs _ _).trans hshift_err
  set cpos1 := Nat.ble r 3141592654
  set r1 := cond cpos1 r (r - 3141592654)
  have hr1_le : r1 ≤ 3141592654 := by
    rcases Bool.eq_false_or_eq_true cpos1 with h | h
    · dsimp [r1]; rw [h, Bool.cond_true]; exact ble_true_iff h
    · dsimp [r1]; rw [h, Bool.cond_false]; omega
  have hstep1 :
      |((if cpos1 then (1 : ℝ) else -1) * Real.cos ((r1 : ℝ) / S)) - Real.cos ((r : ℝ) / S)| ≤
        1 / S ∧
      |((if cpos1 then (1 : ℝ) else -1) * Real.sin ((r1 : ℝ) / S)) - Real.sin ((r : ℝ) / S)| ≤
        1 / S := by
    rcases Bool.eq_false_or_eq_true cpos1 with h | h
    · have hr1_eq : r1 = r := by dsimp [r1]; rw [h, Bool.cond_true]
      rw [h, hr1_eq]
      simp only [↓reduceIte, one_mul, sub_self, abs_zero]
      exact ⟨by positivity, by positivity⟩
    · have hgt : 3141592654 < r := ble_false_iff h
      have hr1_eq : (r1 : ℝ) / S = (r : ℝ) / S - (3141592654 : ℝ) / S := by
        dsimp [r1]; rw [h, Bool.cond_false, Nat.cast_sub hgt.le, sub_div]; push_cast; rfl
      rw [h, hr1_eq]
      simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul]
      have hc : Real.cos ((r : ℝ) / S) = -Real.cos ((r : ℝ) / S - Real.pi) := by
        rw [Real.cos_sub_pi, neg_neg]
      have hs : Real.sin ((r : ℝ) / S) = -Real.sin ((r : ℝ) / S - Real.pi) := by
        rw [Real.sin_sub_pi, neg_neg]
      rw [hc, hs, show -Real.cos ((r : ℝ) / S - 3141592654 / S) -
            -Real.cos ((r : ℝ) / S - Real.pi) =
          -(Real.cos ((r : ℝ) / S - 3141592654 / S) - Real.cos ((r : ℝ) / S - Real.pi)) by ring,
        show -Real.sin ((r : ℝ) / S - 3141592654 / S) -
            -Real.sin ((r : ℝ) / S - Real.pi) =
          -(Real.sin ((r : ℝ) / S - 3141592654 / S) - Real.sin ((r : ℝ) / S - Real.pi)) by ring,
        abs_neg, abs_neg]
      have harg : |((r : ℝ) / S - 3141592654 / S) - ((r : ℝ) / S - Real.pi)| ≤ 1 / S := by
        have : ((r : ℝ) / S - 3141592654 / S) - ((r : ℝ) / S - Real.pi) =
            Real.pi - 3141592654 / S := by ring
        rw [this]; exact abs_pi_sub_fix_le
      exact ⟨(abs_cos_sub_cos_le_abs _ _).trans harg, (abs_sin_sub_sin_le_abs _ _).trans harg⟩
  set inFirst := Nat.ble r1 1570796327
  set cpos2 := cond inFirst cpos1 (Bool.not cpos1)
  set r2 := cond inFirst r1 (3141592654 - r1)
  have hr2_le : r2 ≤ 1570796327 := by
    rcases Bool.eq_false_or_eq_true inFirst with h | h
    · dsimp [r2]; rw [h, Bool.cond_true]; exact ble_true_iff h
    · dsimp [r2]; rw [h, Bool.cond_false]
      have hgt : 1570796327 < r1 := ble_false_iff h
      omega
  have hstep2 :
      |((if cpos2 then (1 : ℝ) else -1) * Real.cos ((r2 : ℝ) / S)) -
        ((if cpos1 then (1 : ℝ) else -1) * Real.cos ((r1 : ℝ) / S))| ≤ 1 / S ∧
      |((if cpos1 then (1 : ℝ) else -1) * Real.sin ((r2 : ℝ) / S)) -
        ((if cpos1 then (1 : ℝ) else -1) * Real.sin ((r1 : ℝ) / S))| ≤ 1 / S := by
    rcases Bool.eq_false_or_eq_true inFirst with h | h
    · have hr2_eq : r2 = r1 := by dsimp [r2]; rw [h, Bool.cond_true]
      have hc2 : cpos2 = cpos1 := by dsimp [cpos2]; rw [h, Bool.cond_true]
      rw [hr2_eq, hc2, sub_self, sub_self, abs_zero]
      exact ⟨by positivity, by positivity⟩
    · have hr2_eq : (r2 : ℝ) / S = (3141592654 : ℝ) / S - (r1 : ℝ) / S := by
        dsimp [r2]; rw [h, Bool.cond_false, Nat.cast_sub hr1_le, sub_div]; push_cast; rfl
      have hc2_bool : cpos2 = !cpos1 := by dsimp [cpos2]; rw [h, Bool.cond_false]
      have hc2 : (if cpos2 then (1 : ℝ) else -1) = -(if cpos1 then (1 : ℝ) else -1) := by
        rw [hc2_bool]; cases cpos1 <;> simp
      rw [hc2, hr2_eq]
      have harg : |(3141592654 / S - (r1 : ℝ) / S) - (Real.pi - (r1 : ℝ) / S)| ≤ 1 / S := by
        have : (3141592654 / S - (r1 : ℝ) / S) - (Real.pi - (r1 : ℝ) / S) =
            -(Real.pi - 3141592654 / S) := by ring
        rw [this, abs_neg]; exact abs_pi_sub_fix_le
      constructor
      · rw [show -(if cpos1 then (1 : ℝ) else -1) * Real.cos (3141592654 / S - (r1 : ℝ) / S) -
              (if cpos1 then (1 : ℝ) else -1) * Real.cos ((r1 : ℝ) / S) =
            -(if cpos1 then (1 : ℝ) else -1) *
              (Real.cos (3141592654 / S - (r1 : ℝ) / S) - Real.cos (Real.pi - (r1 : ℝ) / S)) by
            rw [Real.cos_pi_sub]; ring]
        rw [abs_mul, abs_neg, show |(if cpos1 then (1 : ℝ) else -1)| = 1 by cases cpos1 <;> simp,
          one_mul]
        exact (abs_cos_sub_cos_le_abs _ _).trans harg
      · rw [← mul_sub, abs_mul, show |(if cpos1 then (1 : ℝ) else -1)| = 1 by cases cpos1 <;> simp,
          one_mul, ← Real.sin_pi_sub ((r1 : ℝ) / S)]
        exact (abs_sin_sub_sin_le_abs _ _).trans harg
  have hcs_eq : cosSinNonneg a =
      match Nat.ble r2 785398163 with
      | true => ((cpos2, cosSmall r2), (cpos1, sinSmall r2))
      | false => ((cpos2, sinSmall (1570796327 - r2)),
                  (cpos1, cosSmall (1570796327 - r2))) := rfl
  have hstep3 :
      |fxVal (cosSinNonneg a).1 -
        ((if cpos2 then (1 : ℝ) else -1) * Real.cos ((r2 : ℝ) / S))| ≤ 36 / S ∧
      |fxVal (cosSinNonneg a).2 -
        ((if cpos1 then (1 : ℝ) else -1) * Real.sin ((r2 : ℝ) / S))| ≤ 36 / S := by
    rw [hcs_eq]
    have hfx : ∀ (b : Bool) (n : ℕ), fxVal (b, n) = (if b then (1 : ℝ) else -1) * ((n : ℝ) / S) :=
      fun b n ↦ by cases b <;> simp [S]
    rcases Bool.eq_false_or_eq_true (Nat.ble r2 785398163) with hq | hq
    · rw [hq]
      have hle : r2 ≤ 785398164 := by have := ble_true_iff hq; omega
      have hc2 := abs_cosSmall_sub_cos_le hle
      have hs2 := abs_sinSmall_sub_sin_le hle
      simp only [hfx]
      constructor
      · rw [← mul_sub, abs_mul, show |(if cpos2 then (1 : ℝ) else -1)| = 1 by cases cpos2 <;> simp,
          one_mul]
        dsimp [S] at hc2 ⊢; linarith
      · rw [← mul_sub, abs_mul, show |(if cpos1 then (1 : ℝ) else -1)| = 1 by cases cpos1 <;> simp,
          one_mul]
        dsimp [S] at hs2 ⊢; linarith
    · rw [hq]
      have hgt : 785398163 < r2 := ble_false_iff hq
      set r3 := 1570796327 - r2
      have hr3_le : r3 ≤ 785398164 := by omega
      have hr3_eq : (r3 : ℝ) / S = (1570796327 : ℝ) / S - (r2 : ℝ) / S := by
        dsimp [r3]; rw [Nat.cast_sub hr2_le, sub_div]; push_cast; rfl
      have harg : |(r3 : ℝ) / S - (Real.pi / 2 - (r2 : ℝ) / S)| ≤ 1 / S := by
        rw [hr3_eq, show (1570796327 / S - (r2 : ℝ) / S) - (Real.pi / 2 - (r2 : ℝ) / S) =
            -(Real.pi / 2 - 1570796327 / S) by ring, abs_neg]
        exact abs_pi_div_two_sub_fix_le
      have hs3 := abs_sinSmall_sub_sin_le hr3_le
      have hc3 := abs_cosSmall_sub_cos_le hr3_le
      simp only [hfx]
      constructor
      · rw [← mul_sub, abs_mul, show |(if cpos2 then (1 : ℝ) else -1)| = 1 by cases cpos2 <;> simp,
          one_mul, ← Real.sin_pi_div_two_sub ((r2 : ℝ) / S)]
        have hsp : (sinSmall r3 : ℝ) / S - Real.sin (Real.pi / 2 - (r2 : ℝ) / S) =
            ((sinSmall r3 : ℝ) / S - Real.sin ((r3 : ℝ) / S)) +
            (Real.sin ((r3 : ℝ) / S) - Real.sin (Real.pi / 2 - (r2 : ℝ) / S)) := by ring
        rw [hsp]
        exact (abs_add_le _ _).trans (by
          have := (abs_sin_sub_sin_le_abs _ _).trans harg
          dsimp [S] at hs3 this ⊢; linarith)
      · rw [← mul_sub, abs_mul, show |(if cpos1 then (1 : ℝ) else -1)| = 1 by cases cpos1 <;> simp,
          one_mul, ← Real.cos_pi_div_two_sub ((r2 : ℝ) / S)]
        have hsp : (cosSmall r3 : ℝ) / S - Real.cos (Real.pi / 2 - (r2 : ℝ) / S) =
            ((cosSmall r3 : ℝ) / S - Real.cos ((r3 : ℝ) / S)) +
            (Real.cos ((r3 : ℝ) / S) - Real.cos (Real.pi / 2 - (r2 : ℝ) / S)) := by ring
        rw [hsp]
        exact (abs_add_le _ _).trans (by
          have := (abs_cos_sub_cos_le_abs _ _).trans harg
          dsimp [S] at hc3 this ⊢; linarith)
  have htri4 : ∀ x1 x2 x3 x4 x5 : ℝ,
      |x1 - x5| ≤ |x1 - x2| + |x2 - x3| + |x3 - x4| + |x4 - x5| := by
    intro x1 x2 x3 x4 x5
    have h1 := abs_add_le (x1 - x2) (x2 - x5)
    have h2 := abs_add_le (x2 - x3) (x3 - x5)
    have h3 := abs_add_le (x3 - x4) (x4 - x5)
    have e1 : x1 - x2 + (x2 - x5) = x1 - x5 := by ring
    have e2 : x2 - x3 + (x3 - x5) = x2 - x5 := by ring
    have e3 : x3 - x4 + (x4 - x5) = x3 - x5 := by ring
    rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
    linarith
  have h45 : (36 : ℝ) / S + 1 / S + 1 / S + 5 / S ≤ 45 / S := by dsimp [S]; norm_num
  constructor
  · exact (htri4 _ ((if cpos2 then (1 : ℝ) else -1) * Real.cos ((r2 : ℝ) / S))
      ((if cpos1 then (1 : ℝ) else -1) * Real.cos ((r1 : ℝ) / S))
      (Real.cos ((r : ℝ) / S)) _).trans
      (by linarith [hstep3.1, hstep2.1, hstep1.1, hcos_shift, h45])
  · exact (htri4 _ ((if cpos1 then (1 : ℝ) else -1) * Real.sin ((r2 : ℝ) / S))
      ((if cpos1 then (1 : ℝ) else -1) * Real.sin ((r1 : ℝ) / S))
      (Real.sin ((r : ℝ) / S)) _).trans
      (by linarith [hstep3.2, hstep2.2, hstep1.2, hsin_shift, h45])

/-- Soundness of `cosSinSigned` for all angles with magnitude `≤ 20000`. -/
theorem cosSinSigned_sound {ang : Bool × ℕ} (ha : ang.2 ≤ 20000000000000) :
    |fxVal (cosSinSigned ang).1 - Real.cos (fxVal ang)| ≤ 45 / 1000000000 ∧
    |fxVal (cosSinSigned ang).2 - Real.sin (fxVal ang)| ≤ 45 / 1000000000 := by
  rcases ang with ⟨b, a⟩
  have hnn := cosSinNonneg_sound ha
  cases b
  · simp only [cosSinSigned, fxVal_false, Real.cos_neg, Real.sin_neg]
    refine ⟨hnn.1, ?_⟩
    have hflip :
        fxVal (!(cosSinNonneg a).2.1, (cosSinNonneg a).2.2) = -fxVal (cosSinNonneg a).2 := by
      rcases (cosSinNonneg a).2 with ⟨sb, sm⟩
      cases sb <;> simp
    rw [hflip, show -fxVal (cosSinNonneg a).2 - -Real.sin ((a : ℝ) / 1000000000) =
        -(fxVal (cosSinNonneg a).2 - Real.sin ((a : ℝ) / 1000000000)) by ring, abs_neg]
    exact hnn.2
  · simpa [cosSinSigned] using hnn

end Nat.ExplicitPrimeAbundancy
