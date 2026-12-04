module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.FixedPointTrig
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Pure-`Nat` Fixed-Point Logarithm, Exponential, and Riemann–Siegel Phase Evaluators

This module defines kernel-reducible pure-`Nat` fixed-point evaluators at scale $S = 10^9$ for
$\log$, $\exp(-x)$, and the Riemann–Siegel phase $\vartheta(t)$, together with sound real-analytic
error bounds.

## Main Definitions
- `Nat.ExplicitPrimeAbundancy.logFix`: fixed-point $\log$ evaluator for $x \ge 1$.
- `Nat.ExplicitPrimeAbundancy.expNegFix`: fixed-point $\exp(-x)$ evaluator for $x \ge 0$.
- `Nat.ExplicitPrimeAbundancy.thetaFix`: fixed-point $\vartheta(m / 1000)$ evaluator.
-/

@[expose] public section

open Real Complex

namespace Nat.ExplicitPrimeAbundancy

/-! ### Pure-`Nat` `log`, `exp`, and `ϑ` Evaluators -/

/-- Dyadic range reduction helper for `logFix`: finds `(k, 2^k * S)` with `2p ≤ 3a ≤ 4p`. -/
def logFixReduce : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, k, p, _ => (k, p)
  | fuel + 1, k, p, a =>
    match Nat.blt (4 * p) (3 * a) with
    | true => logFixReduce fuel (k + 1) (2 * p) a
    | false => (k, p)

/-- Zero fuel terminates `logFixReduce` immediately. -/
@[simp] theorem logFixReduce_zero (k p a : ℕ) : logFixReduce 0 k p a = (k, p) := rfl

/-- Fixed-point approximation to `2 * 10^12 * atanh(u / 10^12)` for `u ≤ 2 * 10^11`. -/
def atanh2Ms (u : ℕ) : ℕ :=
  let S2 := 1000000000000
  let u2 := (u * u) / S2
  let p3 := (u * u2) / S2
  let p5 := (p3 * u2) / S2
  let p7 := (p5 * u2) / S2
  let p9 := (p7 * u2) / S2
  let p11 := (p9 * u2) / S2
  let p13 := (p11 * u2) / S2
  2 * (u + p3 / 3 + p5 / 5 + p7 / 7 + p9 / 9 + p11 / 11 + p13 / 13)

/-- `atanh2Ms` vanishes at `0`. -/
@[simp] theorem atanh2Ms_zero : atanh2Ms 0 = 0 := rfl

/-- Fixed-point approximation to `10^9 * log(a / 10^9)` for `a ≥ 10^9`. -/
def logFix (a : ℕ) : ℕ :=
  let S := 1000000000
  let S2 := 1000000000000
  let kp := logFixReduce 20 0 S a
  let k := kp.1
  let p := kp.2
  let isGe := Nat.ble p a
  let d := cond isGe (a - p) (p - a)
  let u := (d * S2) / (a + p)
  let atanh2 := atanh2Ms u
  let base := k * 693147180560
  let resMs := cond isGe (base + atanh2) (base - atanh2)
  resMs / 1000

/-- Fixed-point approximation to `10^9 * exp(-(x / 10^9))` for `x ≥ 0`. -/
def expNegFix (x : ℕ) : ℕ :=
  let S := 1000000000
  let k := x / 693147181
  let r := x % 693147181
  let e9 := S - r / 9
  let e8 := S - ((r * e9) / S) / 8
  let e7 := S - ((r * e8) / S) / 7
  let e6 := S - ((r * e7) / S) / 6
  let e5 := S - ((r * e6) / S) / 5
  let e4 := S - ((r * e5) / S) / 4
  let e3 := S - ((r * e4) / S) / 3
  let e2 := S - ((r * e3) / S) / 2
  let e1 := S - (r * e2) / S
  e1 / (2 ^ k)

/-- `expNegFix` evaluates to `10^9` at `0`. -/
@[simp] theorem expNegFix_zero : expNegFix 0 = 1000000000 := rfl

/-- Fixed-point approximation to the Riemann–Siegel phase `ϑ(m / 1000)` at scale `10^9`. -/
def thetaFix (m : ℕ) : Bool × ℕ :=
  let S := 1000000000
  let lt := logFix (m * 1000000)
  let log2PiE := 2837877066
  let pi8 := 392699082
  let corr := (1000 * S) / (48 * m)
  let isGe := Nat.ble log2PiE lt
  let diff := cond isGe (lt - log2PiE) (log2PiE - lt)
  let main := (m * diff) / 2000
  let posPart := cond isGe (main + corr) corr
  let negPart := cond isGe pi8 (main + pi8)
  match Nat.ble negPart posPart with
  | true => (true, posPart - negPart)
  | false => (false, negPart - posPart)

private lemma ble_true_iff' {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := by
  rwa [Nat.ble_eq] at h

private lemma ble_false_iff' {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  have h1 : ¬ (Nat.ble a b = true) := by simp [h]
  rw [Nat.ble_eq] at h1
  omega

private lemma blt_true_iff' {a b : ℕ} (h : Nat.blt a b = true) : a < b := by
  rwa [Nat.blt_eq] at h

private lemma blt_false_iff' {a b : ℕ} (h : Nat.blt a b = false) : b ≤ a := by
  have h1 : ¬ (Nat.blt a b = true) := by simp [h]
  rw [Nat.blt_eq] at h1
  omega

private lemma abs_pi_div_eight_sub_fix_le :
    |Real.pi / 8 - (392699082 : ℝ) / 1000000000| ≤ 1 / 1000000000 := by
  rw [abs_le]; constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

private lemma sum_log_odd_diff (u : ℝ) : ∀ m : ℕ,
    (∑ i ∈ Finset.range (2 * m), u ^ (i + 1) / (i + 1 : ℝ)) -
      (∑ i ∈ Finset.range (2 * m), (-u) ^ (i + 1) / (i + 1 : ℝ)) =
    2 * ∑ k ∈ Finset.range m, u ^ (2 * k + 1) / (2 * k + 1 : ℝ) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ]
    have hev : (-u) ^ (2 * m + 2) = u ^ (2 * m + 2) := by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul, pow_mul, neg_sq]
    have hodd : (-u) ^ (2 * m + 1) = -(u ^ (2 * m + 1)) := by
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
    have hev' : (-u) ^ (2 * m + 1 + 1) = u ^ (2 * m + 1 + 1) := by
      simpa [add_assoc] using hev
    rw [hev', hodd, neg_div]
    push_cast
    linarith [ih]

private lemma abs_log_one_add_div_one_sub_sub_sum_le {u : ℝ} (hu : |u| < 1) (m : ℕ) :
    |Real.log ((1 + u) / (1 - u)) -
        2 * ∑ k ∈ Finset.range m, u ^ (2 * k + 1) / (2 * k + 1 : ℝ)| ≤
      2 * |u| ^ (2 * m + 1) / (1 - |u|) := by
  have h1p : 0 < 1 + u := by linarith [(abs_lt.mp hu).1]
  have h1m : 0 < 1 - u := by linarith [(abs_lt.mp hu).2]
  have hpos := Real.abs_log_sub_add_sum_range_le hu (2 * m)
  have hneg := Real.abs_log_sub_add_sum_range_le (x := -u) (by simpa using hu) (2 * m)
  rw [sub_neg_eq_add, abs_neg] at hneg
  have hsum_diff := sum_log_odd_diff u m
  have hlog_eq : Real.log ((1 + u) / (1 - u)) = Real.log (1 + u) - Real.log (1 - u) :=
    Real.log_div h1p.ne' h1m.ne'
  rw [hlog_eq]
  have hident : (Real.log (1 + u) - Real.log (1 - u)) -
        2 * ∑ k ∈ Finset.range m, u ^ (2 * k + 1) / (2 * k + 1 : ℝ) =
      ((∑ i ∈ Finset.range (2 * m), (-u) ^ (i + 1) / (i + 1 : ℝ)) + Real.log (1 + u)) -
      ((∑ i ∈ Finset.range (2 * m), u ^ (i + 1) / (i + 1 : ℝ)) + Real.log (1 - u)) := by
    linarith [hsum_diff]
  rw [hident]
  calc _ ≤ |(∑ i ∈ Finset.range (2 * m), (-u) ^ (i + 1) / (i + 1 : ℝ)) + Real.log (1 + u)| +
           |(∑ i ∈ Finset.range (2 * m), u ^ (i + 1) / (i + 1 : ℝ)) + Real.log (1 - u)| :=
        abs_sub _ _
    _ ≤ |u| ^ (2 * m + 1) / (1 - |u|) + |u| ^ (2 * m + 1) / (1 - |u|) :=
        _root_.add_le_add hneg hpos
    _ = 2 * |u| ^ (2 * m + 1) / (1 - |u|) := by ring

private lemma abs_log_two_sub_ms_le :
    |Real.log 2 - (693147180560 : ℝ) / 1000000000000| ≤ 1 / 1000000000000 := by
  have h2 : (2 : ℝ) = ((1 + (1 / 7 : ℝ)) / (1 - (1 / 7 : ℝ))) *
      ((1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ))) := by norm_num
  have hlog2 : Real.log 2 = Real.log ((1 + (1 / 7 : ℝ)) / (1 - (1 / 7 : ℝ))) +
      Real.log ((1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ))) := by
    conv_lhs => rw [h2]
    exact Real.log_mul (by norm_num) (by norm_num)
  have h7 := abs_log_one_add_div_one_sub_sub_sum_le (u := (1 / 7 : ℝ)) (by norm_num) 9
  have h5 := abs_log_one_add_div_one_sub_sub_sum_le (u := (1 / 5 : ℝ)) (by norm_num) 9
  rw [hlog2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h7 h5
  rw [abs_le] at h7 h5 ⊢
  constructor <;> norm_num at h7 h5 ⊢ <;> linarith

/-! ### Soundness of `logFix` -/

private lemma logFixReduce_spec : ∀ (fuel k p a : ℕ),
    p = 2 ^ k * 1000000000 → 2 * p ≤ 3 * a → 3 * a ≤ 4 * (2 ^ fuel * p) →
    let res := logFixReduce fuel k p a
    res.2 = 2 ^ res.1 * 1000000000 ∧ res.1 ≤ k + fuel ∧
      2 * res.2 ≤ 3 * a ∧ 3 * a ≤ 4 * res.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro k p a hp hlo hhi
    simp only [logFixReduce, pow_zero, one_mul, add_zero] at hhi ⊢
    exact ⟨hp, le_refl _, hlo, hhi⟩
  | succ fuel ih =>
    intro k p a hp hlo hhi
    simp only [logFixReduce]
    rcases Bool.eq_false_or_eq_true (Nat.blt (4 * p) (3 * a)) with h | h
    · rw [h]; dsimp only
      have hlt : 4 * p < 3 * a := blt_true_iff' h
      have hp' : 2 * p = 2 ^ (k + 1) * 1000000000 := by rw [hp, pow_succ']; ring
      have hlo' : 2 * (2 * p) ≤ 3 * a := by omega
      have hhi' : 3 * a ≤ 4 * (2 ^ fuel * (2 * p)) := by
        have : 2 ^ (fuel + 1) * p = 2 ^ fuel * (2 * p) := by rw [pow_succ]; ring
        linarith
      have hrec := ih (k + 1) (2 * p) a hp' hlo' hhi'
      exact ⟨hrec.1, by have := hrec.2.1; omega, hrec.2.2.1, hrec.2.2.2⟩
    · rw [h]; dsimp only
      have hge : 3 * a ≤ 4 * p := blt_false_iff' h
      exact ⟨hp, by omega, hlo, hge⟩

private lemma ms_mul_step {w u2 : ℕ} {W U2 E F : ℝ}
    (hw : w ≤ 1000000000000) (hu2 : u2 ≤ 1000000000000)
    (hU2_0 : 0 ≤ U2) (hU2_1 : U2 ≤ 1)
    (heW : |(w : ℝ) / 1000000000000 - W| ≤ E)
    (heU2 : |(u2 : ℝ) / 1000000000000 - U2| ≤ F) :
    (w * u2) / 1000000000000 ≤ 1000000000000 ∧
    |(((w * u2) / 1000000000000 : ℕ) : ℝ) / 1000000000000 - W * U2| ≤
      E + F + 1 / 1000000000000 := by
  have hle : (w * u2) / 1000000000000 ≤ 1000000000000 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; nlinarith
  refine ⟨hle, ?_⟩
  have hdiv := abs_natDiv_scale_le (a := w * u2) (b := 1000000000000) (by omega)
    (by norm_num : (0 : ℝ) < 1000000000000)
  have hdiv' : |(((w * u2) / 1000000000000 : ℕ) : ℝ) / 1000000000000 -
      ((w : ℝ) / 1000000000000) * ((u2 : ℝ) / 1000000000000)| ≤ 1 / 1000000000000 := by
    have hrew : ((w * u2 : ℕ) : ℝ) / (1000000000000 : ℕ) / 1000000000000 =
        ((w : ℝ) / 1000000000000) * ((u2 : ℝ) / 1000000000000) := by push_cast; ring
    rwa [hrew] at hdiv
  have hw1 : |(w : ℝ) / 1000000000000| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by norm_num)]; exact_mod_cast hw
  have hA : |((w : ℝ) / 1000000000000 - W) * U2| ≤ E := by
    rw [abs_mul, abs_of_nonneg hU2_0]
    calc _ ≤ E * 1 := _root_.mul_le_mul heW hU2_1 hU2_0 (le_trans (abs_nonneg _) heW)
      _ = E := mul_one _
  have hB : |((w : ℝ) / 1000000000000) * ((u2 : ℝ) / 1000000000000 - U2)| ≤ F := by
    rw [abs_mul]
    calc _ ≤ 1 * F := _root_.mul_le_mul hw1 heU2 (abs_nonneg _) (by norm_num)
      _ = F := one_mul _
  have hsp : (((w * u2) / 1000000000000 : ℕ) : ℝ) / 1000000000000 - W * U2 =
      ((((w * u2) / 1000000000000 : ℕ) : ℝ) / 1000000000000 -
        ((w : ℝ) / 1000000000000) * ((u2 : ℝ) / 1000000000000)) +
      (((w : ℝ) / 1000000000000 - W) * U2 +
        ((w : ℝ) / 1000000000000) * ((u2 : ℝ) / 1000000000000 - U2)) := by ring
  rw [hsp]
  have h1 := abs_add_le (((w * u2) / 1000000000000 : ℕ) / 1000000000000 -
    (w : ℝ) / 1000000000000 * ((u2 : ℝ) / 1000000000000))
    (((w : ℝ) / 1000000000000 - W) * U2 +
      (w : ℝ) / 1000000000000 * ((u2 : ℝ) / 1000000000000 - U2))
  have h2 := abs_add_le (((w : ℝ) / 1000000000000 - W) * U2)
    ((w : ℝ) / 1000000000000 * ((u2 : ℝ) / 1000000000000 - U2))
  linarith

private lemma ms_div_odd {w d : ℕ} {W E : ℝ} (hd : 0 < d)
    (heW : |(w : ℝ) / 1000000000000 - W| ≤ E) :
    |((w / d : ℕ) : ℝ) / 1000000000000 - W / (d : ℝ)| ≤ E / (d : ℝ) + 1 / 1000000000000 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h1 := abs_natDiv_scale_le (a := w) hd (by norm_num : (0 : ℝ) < 1000000000000)
  have h1' : |((w / d : ℕ) : ℝ) / 1000000000000 - ((w : ℝ) / 1000000000000) / (d : ℝ)| ≤
      1 / 1000000000000 := by
    have hrew : ((w : ℝ) / (d : ℝ)) / 1000000000000 = ((w : ℝ) / 1000000000000) / (d : ℝ) := by ring
    rwa [hrew] at h1
  have h2 : |((w : ℝ) / 1000000000000) / (d : ℝ) - W / (d : ℝ)| ≤ E / (d : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hd_pos]
    exact div_le_div_of_nonneg_right heW hd_pos.le
  have hsp : ((w / d : ℕ) : ℝ) / 1000000000000 - W / (d : ℝ) =
      (((w / d : ℕ) : ℝ) / 1000000000000 - ((w : ℝ) / 1000000000000) / (d : ℝ)) +
      (((w : ℝ) / 1000000000000) / (d : ℝ) - W / (d : ℝ)) := by ring
  rw [hsp]; exact (abs_add_le _ _).trans (by linarith)

private lemma atanh2Ms_sound {u : ℕ} {U : ℝ} (hu : u ≤ 1000000000000)
    (hU0 : 0 ≤ U) (hU_le : U ≤ 1 / 5) (heU : |(u : ℝ) / 1000000000000 - U| ≤ 1 / 1000000000000) :
    |((atanh2Ms u : ℕ) : ℝ) / 1000000000000 - Real.log ((1 + U) / (1 - U))| ≤
      140 / 1000000000000 := by
  have hU1 : U ≤ 1 := by linarith
  have hU2_0 : 0 ≤ U ^ 2 := sq_nonneg U
  have hU2_1 : U ^ 2 ≤ 1 := by nlinarith
  set u2 := (u * u) / 1000000000000
  have h2 := ms_mul_step hu hu hU0 hU1 heU heU
  have hu2_le : u2 ≤ 1000000000000 := h2.1
  have heU2 : |(u2 : ℝ) / 1000000000000 - U ^ 2| ≤ 3 / 1000000000000 := by
    rw [sq]; exact h2.2.trans (by norm_num)
  set p3 := (u * u2) / 1000000000000
  have h3 := ms_mul_step hu hu2_le hU2_0 hU2_1 heU heU2
  set p5 := (p3 * u2) / 1000000000000
  have h5 := ms_mul_step h3.1 hu2_le hU2_0 hU2_1 h3.2 heU2
  set p7 := (p5 * u2) / 1000000000000
  have h7 := ms_mul_step h5.1 hu2_le hU2_0 hU2_1 h5.2 heU2
  set p9 := (p7 * u2) / 1000000000000
  have h9 := ms_mul_step h7.1 hu2_le hU2_0 hU2_1 h7.2 heU2
  set p11 := (p9 * u2) / 1000000000000
  have h11 := ms_mul_step h9.1 hu2_le hU2_0 hU2_1 h9.2 heU2
  set p13 := (p11 * u2) / 1000000000000
  have h13 := ms_mul_step h11.1 hu2_le hU2_0 hU2_1 h11.2 heU2
  have hd3 := ms_div_odd (d := 3) (by omega) h3.2
  have hd5 := ms_div_odd (d := 5) (by omega) h5.2
  have hd7 := ms_div_odd (d := 7) (by omega) h7.2
  have hd9 := ms_div_odd (d := 9) (by omega) h9.2
  have hd11 := ms_div_odd (d := 11) (by omega) h11.2
  have hd13 := ms_div_odd (d := 13) (by omega) h13.2
  set poly7 : ℝ := 2 * ∑ j ∈ Finset.range 7, U ^ (2 * j + 1) / (2 * j + 1 : ℝ)
  have hpoly7 : poly7 = 2 * (U + U * U ^ 2 / 3 + U * U ^ 2 * U ^ 2 / 5 +
      U * U ^ 2 * U ^ 2 * U ^ 2 / 7 + U * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 / 9 +
      U * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 / 11 +
      U * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 / 13) := by
    dsimp [poly7]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num; ring
  have hpoly_err : |((atanh2Ms u : ℕ) : ℝ) / 1000000000000 - poly7| ≤ 40 / 1000000000000 := by
    have hat_eq : atanh2Ms u = 2 * (u + p3 / 3 + p5 / 5 + p7 / 7 + p9 / 9 + p11 / 11 + p13 / 13) :=
      rfl
    rw [hat_eq, hpoly7]
    push_cast
    have hsp : (2 * ((u : ℝ) + ((p3 / 3 : ℕ) : ℝ) + ((p5 / 5 : ℕ) : ℝ) + ((p7 / 7 : ℕ) : ℝ) +
          ((p9 / 9 : ℕ) : ℝ) + ((p11 / 11 : ℕ) : ℝ) + ((p13 / 13 : ℕ) : ℝ))) / 1000000000000 -
        2 * (U + U * U ^ 2 / 3 + U * U ^ 2 * U ^ 2 / 5 + U * U ^ 2 * U ^ 2 * U ^ 2 / 7 +
          U * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 / 9 + U * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 / 11 +
          U * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 / 13) =
      2 * (((u : ℝ) / 1000000000000 - U) +
        (((p3 / 3 : ℕ) : ℝ) / 1000000000000 - U * U ^ 2 / 3) +
        (((p5 / 5 : ℕ) : ℝ) / 1000000000000 - U * U ^ 2 * U ^ 2 / 5) +
        (((p7 / 7 : ℕ) : ℝ) / 1000000000000 - U * U ^ 2 * U ^ 2 * U ^ 2 / 7) +
        (((p9 / 9 : ℕ) : ℝ) / 1000000000000 - U * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 / 9) +
        (((p11 / 11 : ℕ) : ℝ) / 1000000000000 - U * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 / 11) +
        (((p13 / 13 : ℕ) : ℝ) / 1000000000000 -
          U * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 * U ^ 2 / 13)) := by ring
    rw [hsp, abs_mul, abs_two]
    have hsum7 : ∀ x1 x2 x3 x4 x5 x6 x7 : ℝ,
        |x1 + x2 + x3 + x4 + x5 + x6 + x7| ≤
          |x1| + |x2| + |x3| + |x4| + |x5| + |x6| + |x7| := fun x1 x2 x3 x4 x5 x6 x7 ↦ by
      linarith [abs_add_le (x1 + x2 + x3 + x4 + x5 + x6) x7,
        abs_add_le (x1 + x2 + x3 + x4 + x5) x6, abs_add_le (x1 + x2 + x3 + x4) x5,
        abs_add_le (x1 + x2 + x3) x4, abs_add_le (x1 + x2) x3, abs_add_le x1 x2]
    refine (mul_le_mul_of_nonneg_left (hsum7 _ _ _ _ _ _ _) (by norm_num)).trans ?_
    norm_num at hd3 hd5 hd7 hd9 hd11 hd13
    linarith
  have htay := abs_log_one_add_div_one_sub_sub_sum_le (u := U)
    (by rw [abs_of_nonneg hU0]; linarith) 7
  have htay_num : 2 * |U| ^ (2 * 7 + 1) / (1 - |U|) ≤ 100 / 1000000000000 := by
    rw [abs_of_nonneg hU0]
    have hpow : U ^ 15 ≤ (1 / 5 : ℝ) ^ 15 := pow_le_pow_left₀ hU0 hU_le 15
    calc 2 * U ^ 15 / (1 - U) ≤ 2 * (1 / 5 : ℝ) ^ 15 / (4 / 5) :=
          div_le_div₀ (by positivity) (by linarith) (by norm_num) (by linarith)
      _ ≤ 100 / 1000000000000 := by norm_num
  have hsp : ((atanh2Ms u : ℕ) : ℝ) / 1000000000000 - Real.log ((1 + U) / (1 - U)) =
      (((atanh2Ms u : ℕ) : ℝ) / 1000000000000 - poly7) -
      (Real.log ((1 + U) / (1 - U)) - poly7) := by ring
  rw [hsp]; exact (abs_sub _ _).trans (by linarith)

/-- Soundness of `logFix` for `1 ≤ a / 10^9 ≤ 500000`. -/
theorem logFix_sound {a : ℕ} (ha_lo : 1000000000 ≤ a) (ha_hi : a ≤ 500000000000000) :
    |((logFix a : ℕ) : ℝ) / 1000000000 - Real.log ((a : ℝ) / 1000000000)| ≤
      2 / 1000000000 := by
  have hred := logFixReduce_spec 20 0 1000000000 a (by simp) (by omega) (by omega)
  set kp := logFixReduce 20 0 1000000000 a
  set k := kp.1
  set p := kp.2
  have hp_eq : p = 2 ^ k * 1000000000 := hred.1
  have hk_le : k ≤ 20 := by simpa using hred.2.1
  have hlo : 2 * p ≤ 3 * a := hred.2.2.1
  have hhi : 3 * a ≤ 4 * p := hred.2.2.2
  have hp_pos : 0 < p := by rw [hp_eq]; positivity
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  set isGe := Nat.ble p a
  set d := cond isGe (a - p) (p - a)
  set U : ℝ := |(a : ℝ) - (p : ℝ)| / ((a : ℝ) + (p : ℝ))
  have hd_real : (d : ℝ) = |(a : ℝ) - (p : ℝ)| := by
    rcases Bool.eq_false_or_eq_true isGe with h | h
    · have hle : p ≤ a := ble_true_iff' h
      dsimp [d]; rw [h, Bool.cond_true, Nat.cast_sub hle]
      rw [abs_of_nonneg (by linarith [show (p : ℝ) ≤ (a : ℝ) by exact_mod_cast hle])]
    · have hlt : a < p := ble_false_iff' h
      dsimp [d]; rw [h, Bool.cond_false, Nat.cast_sub hlt.le]
      rw [abs_of_neg (by linarith [show (a : ℝ) < (p : ℝ) by exact_mod_cast hlt])]; ring
  have hU0 : 0 ≤ U := by positivity
  have hU_le : U ≤ 1 / 5 := by
    dsimp [U]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (a : ℝ) + (p : ℝ)), abs_le]
    have hlo' : 2 * (p : ℝ) ≤ 3 * (a : ℝ) := by exact_mod_cast hlo
    have hhi' : 3 * (a : ℝ) ≤ 4 * (p : ℝ) := by exact_mod_cast hhi
    constructor <;> linarith
  set u := (d * 1000000000000) / (a + p)
  have hu_le : u ≤ 1000000000000 := by
    dsimp [u]
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    have hd_le : d ≤ a + p := by
      rcases Bool.eq_false_or_eq_true isGe with h | h
      · dsimp [d]; rw [h, Bool.cond_true]; omega
      · dsimp [d]; rw [h, Bool.cond_false]; omega
    nlinarith
  have heU : |(u : ℝ) / 1000000000000 - U| ≤ 1 / 1000000000000 := by
    have h1 := abs_natDiv_scale_le (a := d * 1000000000000) (b := a + p) (by omega)
      (by norm_num : (0 : ℝ) < 1000000000000)
    have hrew : ((d * 1000000000000 : ℕ) : ℝ) / ((a + p : ℕ) : ℝ) / 1000000000000 = U := by
      dsimp [U]; rw [← hd_real, Nat.cast_mul, Nat.cast_add]; push_cast
      field_simp [show (a : ℝ) + (p : ℝ) ≠ 0 by linarith]
    rwa [hrew] at h1
  have hatanh_log := atanh2Ms_sound hu_le hU0 hU_le heU
  have hlog_split : Real.log ((a : ℝ) / 1000000000) =
      (k : ℝ) * Real.log 2 +
        (if isGe then Real.log ((1 + U) / (1 - U)) else -Real.log ((1 + U) / (1 - U))) := by
    have ha_p : (a : ℝ) / 1000000000 = (2 : ℝ) ^ k * ((a : ℝ) / (p : ℝ)) := by
      have hp_r : (p : ℝ) = (2 : ℝ) ^ k * 1000000000 := by exact_mod_cast hp_eq
      rw [hp_r]; field_simp
    rw [ha_p, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    congr 1
    rcases Bool.eq_false_or_eq_true isGe with h | h
    · have hle : p ≤ a := ble_true_iff' h
      have hratio : (1 + U) / (1 - U) = (a : ℝ) / (p : ℝ) := by
        dsimp [U]
        rw [abs_of_nonneg (by linarith [show (p : ℝ) ≤ (a : ℝ) by exact_mod_cast hle])]
        have hap : (a : ℝ) + (p : ℝ) ≠ 0 := by linarith
        have h1m : 1 - ((a : ℝ) - (p : ℝ)) / ((a : ℝ) + (p : ℝ)) =
            2 * (p : ℝ) / ((a : ℝ) + (p : ℝ)) := by field_simp [hap]; ring
        have h1p : 1 + ((a : ℝ) - (p : ℝ)) / ((a : ℝ) + (p : ℝ)) =
            2 * (a : ℝ) / ((a : ℝ) + (p : ℝ)) := by field_simp [hap]; ring
        rw [h1p, h1m]; field_simp [hap, hp_rpos.ne']
      rw [h]; simp only [↓reduceIte, hratio]
    · have hlt : a < p := ble_false_iff' h
      have hratio : (1 + U) / (1 - U) = (p : ℝ) / (a : ℝ) := by
        dsimp [U]
        rw [abs_of_neg (by linarith [show (a : ℝ) < (p : ℝ) by exact_mod_cast hlt])]
        have hap : (a : ℝ) + (p : ℝ) ≠ 0 := by linarith
        have h1m : 1 - -((a : ℝ) - (p : ℝ)) / ((a : ℝ) + (p : ℝ)) =
            2 * (a : ℝ) / ((a : ℝ) + (p : ℝ)) := by field_simp [hap]; ring
        have h1p : 1 + -((a : ℝ) - (p : ℝ)) / ((a : ℝ) + (p : ℝ)) =
            2 * (p : ℝ) / ((a : ℝ) + (p : ℝ)) := by field_simp [hap]; ring
        rw [h1p, h1m]; field_simp [hap, ha_pos.ne']
      rw [h]; simp only [Bool.false_eq_true, ↓reduceIte, hratio]
      rw [Real.log_div hp_rpos.ne' ha_pos.ne', Real.log_div ha_pos.ne' hp_rpos.ne']
      ring
  set atanh2 := atanh2Ms u
  set base := k * 693147180560
  set resMs := cond isGe (base + atanh2) (base - atanh2)
  have hresMs_real : (resMs : ℝ) / 1000000000000 =
      (k : ℝ) * (693147180560 / 1000000000000) +
        (if isGe then (atanh2 : ℝ) / 1000000000000 else -((atanh2 : ℝ) / 1000000000000)) := by
    rcases Bool.eq_false_or_eq_true isGe with h | h
    · dsimp [resMs]; rw [h, Bool.cond_true]
      simp only [↓reduceIte, Nat.cast_add, add_div, base, Nat.cast_mul, Nat.cast_ofNat]
      ring
    · have hlt : a < p := ble_false_iff' h
      have hk1 : 1 ≤ k := by
        by_contra h0; push Not at h0
        have hk0 : k = 0 := by omega
        rw [hk0, pow_zero, one_mul] at hp_eq
        omega
      have hat_le : (atanh2 : ℝ) / 1000000000000 ≤ (base : ℝ) / 1000000000000 := by
        have hlog_le : Real.log ((1 + U) / (1 - U)) ≤ 1 / 2 := by
          have hrat_pos : 0 < (1 + U) / (1 - U) := _root_.div_pos (by linarith) (by linarith)
          have hrat_le : (1 + U) / (1 - U) ≤ 3 / 2 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          calc Real.log ((1 + U) / (1 - U)) ≤ Real.log (3 / 2) :=
                Real.log_le_log hrat_pos hrat_le
            _ ≤ 3 / 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
            _ = 1 / 2 := by norm_num
        have hat_bd : (atanh2 : ℝ) / 1000000000000 ≤ 1 / 2 + 140 / 1000000000000 := by
          linarith [(abs_le.mp hatanh_log).2]
        have hbase_ge : 693147180560 / 1000000000000 ≤ (base : ℝ) / 1000000000000 := by
          dsimp [base]; rw [Nat.cast_mul]
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          nlinarith
        linarith
      have hat_nat : atanh2 ≤ base := by
        have := (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 1000000000000)).mp hat_le
        exact_mod_cast this
      dsimp [resMs]; rw [h, Bool.cond_false]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_sub hat_nat,
        sub_div, base, Nat.cast_mul, Nat.cast_ofNat]
      ring
  have hresMs_err : |(resMs : ℝ) / 1000000000000 - Real.log ((a : ℝ) / 1000000000)| ≤
      200 / 1000000000000 := by
    rw [hresMs_real, hlog_split]
    have hk_err : |(k : ℝ) * (693147180560 / 1000000000000) - (k : ℝ) * Real.log 2| ≤
        20 / 1000000000000 := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_sub_comm]
      have hk_r : (k : ℝ) ≤ 20 := by exact_mod_cast hk_le
      calc (k : ℝ) * |Real.log 2 - 693147180560 / 1000000000000|
          ≤ 20 * (1 / 1000000000000) :=
            _root_.mul_le_mul hk_r abs_log_two_sub_ms_le (abs_nonneg _) (by norm_num)
        _ = 20 / 1000000000000 := by ring
    have hpm_err : |(if isGe then (atanh2 : ℝ) / 1000000000000
          else -((atanh2 : ℝ) / 1000000000000)) -
        (if isGe then Real.log ((1 + U) / (1 - U)) else -Real.log ((1 + U) / (1 - U)))| ≤
        140 / 1000000000000 := by
      rcases Bool.eq_false_or_eq_true isGe with h | h
      · rw [h]; simp only [↓reduceIte]; exact hatanh_log
      · rw [h]
        simp only [Bool.false_eq_true, ↓reduceIte,
          show -((atanh2 : ℝ) / 1000000000000) - -Real.log ((1 + U) / (1 - U)) =
            -((atanh2 : ℝ) / 1000000000000 - Real.log ((1 + U) / (1 - U))) by ring, abs_neg]
        exact hatanh_log
    have hsp : ((k : ℝ) * (693147180560 / 1000000000000) +
          (if isGe then (atanh2 : ℝ) / 1000000000000 else -((atanh2 : ℝ) / 1000000000000))) -
        ((k : ℝ) * Real.log 2 +
          (if isGe then Real.log ((1 + U) / (1 - U)) else -Real.log ((1 + U) / (1 - U)))) =
        ((k : ℝ) * (693147180560 / 1000000000000) - (k : ℝ) * Real.log 2) +
        ((if isGe then (atanh2 : ℝ) / 1000000000000 else -((atanh2 : ℝ) / 1000000000000)) -
          (if isGe then Real.log ((1 + U) / (1 - U)) else -Real.log ((1 + U) / (1 - U)))) := by
      ring
    rw [hsp]
    exact (abs_add_le _ _).trans (by linarith)
  have hlog_eq : logFix a = resMs / 1000 := rfl
  rw [hlog_eq]
  have hdiv1000 := abs_natDiv_scale_le (a := resMs) (b := 1000) (by omega)
    (by norm_num : (0 : ℝ) < 1000000000)
  have hdiv' : |((resMs / 1000 : ℕ) : ℝ) / 1000000000 - (resMs : ℝ) / 1000000000000| ≤
      1 / 1000000000 := by
    have : ((resMs : ℝ) / (1000 : ℕ)) / 1000000000 = (resMs : ℝ) / 1000000000000 := by
      push_cast; ring
    rwa [this] at hdiv1000
  have hsp : ((resMs / 1000 : ℕ) : ℝ) / 1000000000 - Real.log ((a : ℝ) / 1000000000) =
      (((resMs / 1000 : ℕ) : ℝ) / 1000000000 - (resMs : ℝ) / 1000000000000) +
      ((resMs : ℝ) / 1000000000000 - Real.log ((a : ℝ) / 1000000000)) := by ring
  rw [hsp]
  exact (abs_add_le _ _).trans (by linarith)

private lemma abs_log_two_pi_e_sub_fix_le :
    |Real.log (2 * Real.pi * Real.exp 1) - (2837877066 : ℝ) / 1000000000| ≤ 3 / 1000000000 := by
  have hlo := logFix_sound (a := 3141592653) (by omega) (by omega)
  have hhi := logFix_sound (a := 3141592654) (by omega) (by omega)
  have hv_lo : logFix 3141592653 = 1144729885 := rfl
  have hv_hi : logFix 3141592654 = 1144729885 := rfl
  rw [hv_lo] at hlo
  rw [hv_hi] at hhi
  have hpi_lo : (3141592653 : ℝ) / 1000000000 < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (3141592654 : ℝ) / 1000000000 := by linarith [Real.pi_lt_d20]
  have hlog_pi_lo : Real.log ((3141592653 : ℝ) / 1000000000) ≤ Real.log Real.pi :=
    Real.log_le_log (by norm_num) hpi_lo.le
  have hlog_pi_hi : Real.log Real.pi ≤ Real.log ((3141592654 : ℝ) / 1000000000) :=
    Real.log_le_log Real.pi_pos hpi_hi.le
  have hlog_pi : |Real.log Real.pi - (1144729885 : ℝ) / 1000000000| ≤ 2 / 1000000000 := by
    rw [abs_le] at hlo hhi ⊢
    constructor <;> norm_num at hlo hhi ⊢ <;> linarith
  have hlog2 : |Real.log 2 - (693147181 : ℝ) / 1000000000| ≤ 1 / 1000000000 := by
    rw [abs_le]
    have h2 := abs_le.mp abs_log_two_sub_ms_le
    constructor <;> linarith
  have hsplit : Real.log (2 * Real.pi * Real.exp 1) = Real.log 2 + Real.log Real.pi + 1 := by
    rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne',
      Real.log_mul two_ne_zero Real.pi_pos.ne', Real.log_exp]
  rw [hsplit]
  rw [abs_le] at hlog_pi hlog2 ⊢
  constructor <;> linarith

/-! ### Soundness of `expNegFix` -/

/-- Output of `expNegFix` is at most `10^9`. -/
theorem expNegFix_le_scale (x : ℕ) : expNegFix x ≤ 1000000000 := by
  dsimp [expNegFix]
  exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _)

private lemma exp_neg_lip {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have hone : ∀ u v : ℝ, 0 ≤ u → u ≤ v → Real.exp (-u) - Real.exp (-v) ≤ v - u := by
    intro u v hu huv
    have h1 : 1 - (v - u) ≤ Real.exp (-(v - u)) := by
      have := Real.add_one_le_exp (-(v - u)); linarith
    have h2 : Real.exp (-v) = Real.exp (-u) * Real.exp (-(v - u)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    have heu : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.exp_pos (-u)]
  rcases le_total a b with hab | hba
  · have hpos : 0 ≤ Real.exp (-a) - Real.exp (-b) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
    rw [abs_of_nonneg hpos, abs_of_nonpos (by linarith)]
    linarith [hone a b ha hab]
  · have hneg : Real.exp (-a) - Real.exp (-b) ≤ 0 :=
      sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))
    rw [abs_of_nonpos hneg, abs_of_nonneg (by linarith)]
    linarith [hone b a hb hba]

private lemma exp_neg_horner_step {r e d : ℕ} {E err : ℝ}
    (hd : 0 < d) (hr : r ≤ 693147181) (he : e ≤ 1000000000)
    (herr : |(e : ℝ) / 1000000000 - E| ≤ err) :
    1000000000 - ((r * e) / 1000000000) / d ≤ 1000000000 ∧
    |((1000000000 - ((r * e) / 1000000000) / d : ℕ) : ℝ) / 1000000000 -
        (1 - ((r : ℝ) / 1000000000) * E / (d : ℝ))| ≤
      (err + 1 / 1000000000) / (d : ℝ) + 1 / 1000000000 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hre_le : (r * e) / 1000000000 ≤ 1000000000 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; nlinarith
  have hdiv_le : ((r * e) / 1000000000) / d ≤ 1000000000 := (Nat.div_le_self _ _).trans hre_le
  refine ⟨Nat.sub_le _ _, ?_⟩
  have hu_eq : ((1000000000 - ((r * e) / 1000000000) / d : ℕ) : ℝ) / 1000000000 =
      1 - ((((r * e) / 1000000000) / d : ℕ) : ℝ) / 1000000000 := by
    rw [Nat.cast_sub hdiv_le, sub_div]; norm_num
  rw [hu_eq]
  have h1 : |((((r * e) / 1000000000) / d : ℕ) : ℝ) / 1000000000 -
      ((((r * e) / 1000000000 : ℕ) : ℝ) / 1000000000) / (d : ℝ)| ≤ 1 / 1000000000 := by
    have := abs_natDiv_scale_le (a := (r * e) / 1000000000) hd (by norm_num : (0 : ℝ) < 1000000000)
    have hrew : ((((r * e) / 1000000000 : ℕ) : ℝ) / (d : ℝ)) / 1000000000 =
        ((((r * e) / 1000000000 : ℕ) : ℝ) / 1000000000) / (d : ℝ) := by ring
    rwa [hrew] at this
  have h2 : |(((r * e) / 1000000000 : ℕ) : ℝ) / 1000000000 -
      ((r : ℝ) / 1000000000) * ((e : ℝ) / 1000000000)| ≤ 1 / 1000000000 := by
    have := abs_natDiv_scale_le (a := r * e) (b := 1000000000) (by omega)
      (by norm_num : (0 : ℝ) < 1000000000)
    have hrew : ((r * e : ℕ) : ℝ) / (1000000000 : ℕ) / 1000000000 =
        ((r : ℝ) / 1000000000) * ((e : ℝ) / 1000000000) := by push_cast; ring
    rwa [hrew] at this
  have hR1 : (r : ℝ) / 1000000000 ≤ 1 := by
    rw [div_le_one (by norm_num)]; exact_mod_cast (by omega : r ≤ 1000000000)
  have h3 : |((r : ℝ) / 1000000000) * ((e : ℝ) / 1000000000) -
      ((r : ℝ) / 1000000000) * E| ≤ err := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    calc ((r : ℝ) / 1000000000) * |(e : ℝ) / 1000000000 - E| ≤ 1 * err :=
          _root_.mul_le_mul hR1 herr (abs_nonneg _) (by norm_num)
      _ = err := one_mul _
  have h23 : |(((r * e) / 1000000000 : ℕ) : ℝ) / 1000000000 - ((r : ℝ) / 1000000000) * E| ≤
      err + 1 / 1000000000 := by
    have hsp : (((r * e) / 1000000000 : ℕ) : ℝ) / 1000000000 - ((r : ℝ) / 1000000000) * E =
        ((((r * e) / 1000000000 : ℕ) : ℝ) / 1000000000 -
          ((r : ℝ) / 1000000000) * ((e : ℝ) / 1000000000)) +
        (((r : ℝ) / 1000000000) * ((e : ℝ) / 1000000000) - ((r : ℝ) / 1000000000) * E) := by ring
    rw [hsp]; exact (abs_add_le _ _).trans (by linarith)
  have h23d : |((((r * e) / 1000000000 : ℕ) : ℝ) / 1000000000) / (d : ℝ) -
      ((r : ℝ) / 1000000000) * E / (d : ℝ)| ≤ (err + 1 / 1000000000) / (d : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hd_pos]
    exact div_le_div_of_nonneg_right h23 hd_pos.le
  have hrew : (1 - ((((r * e) / 1000000000) / d : ℕ) : ℝ) / 1000000000) -
      (1 - ((r : ℝ) / 1000000000) * E / (d : ℝ)) =
      -(((((r * e) / 1000000000) / d : ℕ) : ℝ) / 1000000000 -
          ((((r * e) / 1000000000 : ℕ) : ℝ) / 1000000000) / (d : ℝ) +
        (((((r * e) / 1000000000 : ℕ) : ℝ) / 1000000000) / (d : ℝ) -
          ((r : ℝ) / 1000000000) * E / (d : ℝ))) := by ring
  rw [hrew, abs_neg]
  exact (abs_add_le _ _).trans (by linarith)

/-- Soundness of `expNegFix` for `0 ≤ x / 10^9 ≤ 20`. -/
theorem expNegFix_sound {x : ℕ} (hx : x ≤ 20000000000) :
    |((expNegFix x : ℕ) : ℝ) / 1000000000 - Real.exp (-((x : ℝ) / 1000000000))| ≤
      50 / 1000000000 := by
  set k : ℕ := x / 693147181
  set r : ℕ := x % 693147181
  have hk_le : k ≤ 29 := by dsimp [k]; rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
  have hr_lt : r < 693147181 := Nat.mod_lt x (by omega)
  have hx_eq : x = k * 693147181 + r := (Nat.div_add_mod' x 693147181).symm
  set R : ℝ := (r : ℝ) / 1000000000
  have hR0 : 0 ≤ R := by positivity
  have hR_le : R ≤ 7 / 10 := by
    dsimp [R]; rw [div_le_iff₀ (by norm_num)]
    have : (r : ℝ) ≤ 693147181 := by exact_mod_cast hr_lt.le
    linarith
  set e9 := 1000000000 - r / 9
  set E9 : ℝ := 1 - R / 9
  have he9_le : e9 ≤ 1000000000 := Nat.sub_le _ _
  have he9_err : |(e9 : ℝ) / 1000000000 - E9| ≤ 1 / 1000000000 := by
    have hdiv_le : r / 9 ≤ 1000000000 := by omega
    have heq : (e9 : ℝ) / 1000000000 = 1 - ((r / 9 : ℕ) : ℝ) / 1000000000 := by
      dsimp [e9]; rw [Nat.cast_sub hdiv_le, sub_div]; norm_num
    rw [heq, show (1 - ((r / 9 : ℕ) : ℝ) / 1000000000) - E9 =
        -(((r / 9 : ℕ) : ℝ) / 1000000000 - R / 9) by dsimp [E9]; ring, abs_neg]
    have := abs_natDiv_scale_le (a := r) (b := 9) (by omega) (by norm_num : (0 : ℝ) < 1000000000)
    have hrew : ((r : ℝ) / (9 : ℕ)) / 1000000000 = R / 9 := by dsimp [R]; ring
    rwa [hrew] at this
  set e8 := 1000000000 - ((r * e9) / 1000000000) / 8
  set E8 : ℝ := 1 - R * E9 / 8
  have h8 := exp_neg_horner_step (d := 8) (by omega) hr_lt.le he9_le he9_err
  have he8_err : |(e8 : ℝ) / 1000000000 - E8| ≤ 2 / 1000000000 :=
    le_trans (by simpa [e8, E8, R] using h8.2) (by norm_num)
  set e7 := 1000000000 - ((r * e8) / 1000000000) / 7
  set E7 : ℝ := 1 - R * E8 / 7
  have h7 := exp_neg_horner_step (d := 7) (by omega) hr_lt.le h8.1 he8_err
  have he7_err : |(e7 : ℝ) / 1000000000 - E7| ≤ 2 / 1000000000 :=
    le_trans (by simpa [e7, E7, R] using h7.2) (by norm_num)
  set e6 := 1000000000 - ((r * e7) / 1000000000) / 6
  set E6 : ℝ := 1 - R * E7 / 6
  have h6 := exp_neg_horner_step (d := 6) (by omega) hr_lt.le h7.1 he7_err
  have he6_err : |(e6 : ℝ) / 1000000000 - E6| ≤ 2 / 1000000000 :=
    le_trans (by simpa [e6, E6, R] using h6.2) (by norm_num)
  set e5 := 1000000000 - ((r * e6) / 1000000000) / 5
  set E5 : ℝ := 1 - R * E6 / 5
  have h5 := exp_neg_horner_step (d := 5) (by omega) hr_lt.le h6.1 he6_err
  have he5_err : |(e5 : ℝ) / 1000000000 - E5| ≤ 2 / 1000000000 :=
    le_trans (by simpa [e5, E5, R] using h5.2) (by norm_num)
  set e4 := 1000000000 - ((r * e5) / 1000000000) / 4
  set E4 : ℝ := 1 - R * E5 / 4
  have h4 := exp_neg_horner_step (d := 4) (by omega) hr_lt.le h5.1 he5_err
  have he4_err : |(e4 : ℝ) / 1000000000 - E4| ≤ 2 / 1000000000 :=
    le_trans (by simpa [e4, E4, R] using h4.2) (by norm_num)
  set e3 := 1000000000 - ((r * e4) / 1000000000) / 3
  set E3 : ℝ := 1 - R * E4 / 3
  have h3 := exp_neg_horner_step (d := 3) (by omega) hr_lt.le h4.1 he4_err
  have he3_err : |(e3 : ℝ) / 1000000000 - E3| ≤ 2 / 1000000000 :=
    le_trans (by simpa [e3, E3, R] using h3.2) (by norm_num)
  set e2 := 1000000000 - ((r * e3) / 1000000000) / 2
  set E2 : ℝ := 1 - R * E3 / 2
  have h2 := exp_neg_horner_step (d := 2) (by omega) hr_lt.le h3.1 he3_err
  have he2_err : |(e2 : ℝ) / 1000000000 - E2| ≤ 3 / 1000000000 :=
    le_trans (by simpa [e2, E2, R] using h2.2) (by norm_num)
  set e1 := 1000000000 - (r * e2) / 1000000000
  set E1 : ℝ := 1 - R * E2
  have h1 := exp_neg_horner_step (d := 1) (by omega) hr_lt.le h2.1 he2_err
  have he1_err : |(e1 : ℝ) / 1000000000 - E1| ≤ 5 / 1000000000 := by
    have hb := h1.2
    rw [Nat.div_one, Nat.cast_one, div_one, div_one] at hb
    exact le_trans (by simpa [e1, E1, R] using hb) (by norm_num)
  have hsum10 : ∑ j ∈ Finset.range 10, (-R) ^ j / (Nat.factorial j : ℝ) = E1 := by
    dsimp [E1, E2, E3, E4, E5, E6, E7, E8, E9]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num; ring
  have he1_poly :
      |(e1 : ℝ) / 1000000000 - ∑ j ∈ Finset.range 10, (-R) ^ j / (Nat.factorial j : ℝ)| ≤
      5 / 1000000000 := by rwa [hsum10]
  have htay := Real.exp_bound (x := -R) (by rw [abs_neg, abs_of_nonneg hR0]; linarith) (n := 10)
    (by omega)
  have htay_num : |-R| ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) ≤
      9 / 1000000000 := by
    rw [abs_neg, abs_of_nonneg hR0]
    have hpow : R ^ 10 ≤ (7 / 10 : ℝ) ^ 10 := pow_le_pow_left₀ hR0 hR_le 10
    calc R ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * 10))
        ≤ (7 / 10 : ℝ) ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ ≤ 9 / 1000000000 := by norm_num [Nat.factorial]
  have he1_exp : |(e1 : ℝ) / 1000000000 - Real.exp (-R)| ≤ 14 / 1000000000 := by
    have hsp : (e1 : ℝ) / 1000000000 - Real.exp (-R) =
        ((e1 : ℝ) / 1000000000 - ∑ j ∈ Finset.range 10, (-R) ^ j / (Nat.factorial j : ℝ)) -
        (Real.exp (-R) - ∑ j ∈ Finset.range 10, (-R) ^ j / (Nat.factorial j : ℝ)) := by ring
    rw [hsp]; exact (abs_sub _ _).trans (by linarith)
  have hexp_eq : expNegFix x = e1 / (2 ^ k) := rfl
  rw [hexp_eq]
  have h2k_pos : 0 < 2 ^ k := by positivity
  have hdiv2k := abs_natDiv_scale_le (a := e1) h2k_pos (by norm_num : (0 : ℝ) < 1000000000)
  have hdiv2k' : |((e1 / (2 ^ k) : ℕ) : ℝ) / 1000000000 -
      ((e1 : ℝ) / 1000000000) / (2 : ℝ) ^ k| ≤ 1 / 1000000000 := by
    have : ((e1 : ℝ) / ((2 ^ k : ℕ) : ℝ)) / 1000000000 =
        ((e1 : ℝ) / 1000000000) / (2 : ℝ) ^ k := by
      rw [Nat.cast_pow, Nat.cast_ofNat]; ring
    rwa [this] at hdiv2k
  have hdiv_exp : |((e1 : ℝ) / 1000000000) / (2 : ℝ) ^ k - Real.exp (-R) / (2 : ℝ) ^ k| ≤
      14 / 1000000000 := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
    have h2k_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    calc |(e1 : ℝ) / 1000000000 - Real.exp (-R)| / (2 : ℝ) ^ k
        ≤ |(e1 : ℝ) / 1000000000 - Real.exp (-R)| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) h2k_ge
      _ ≤ 14 / 1000000000 := by rw [div_one]; exact he1_exp
  have hpow_exp : Real.exp (-R) / (2 : ℝ) ^ k = Real.exp (-((k : ℝ) * Real.log 2 + R)) := by
    have hk2 : Real.exp (-((k : ℝ) * Real.log 2)) = ((2 : ℝ) ^ k)⁻¹ := by
      rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
    rw [neg_add, Real.exp_add, hk2, div_eq_mul_inv, mul_comm]
  have hshift : |Real.exp (-((k : ℝ) * Real.log 2 + R)) - Real.exp (-((x : ℝ) / 1000000000))| ≤
      30 / 1000000000 := by
    refine (exp_neg_lip (by positivity) (by positivity)).trans ?_
    have hx_r : (x : ℝ) / 1000000000 = (k : ℝ) * (693147181 / 1000000000) + R := by
      have hxr : (x : ℝ) = (k : ℝ) * 693147181 + (r : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) hx_eq
        simpa using this
      dsimp [R]; rw [hxr, add_div, mul_div_assoc]
    rw [hx_r, show (k : ℝ) * Real.log 2 + R - ((k : ℝ) * (693147181 / 1000000000) + R) =
        (k : ℝ) * (Real.log 2 - 693147181 / 1000000000) by ring,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    have hlog2 : |Real.log 2 - 693147181 / 1000000000| ≤ 1 / 1000000000 := by
      have h2 := abs_le.mp abs_log_two_sub_ms_le
      rw [abs_le]; constructor <;> linarith
    have hk_r : (k : ℝ) ≤ 29 := by exact_mod_cast hk_le
    calc (k : ℝ) * |Real.log 2 - 693147181 / 1000000000|
        ≤ 29 * (1 / 1000000000) := _root_.mul_le_mul hk_r hlog2 (abs_nonneg _) (by norm_num)
      _ ≤ 30 / 1000000000 := by norm_num
  have hsp : ((e1 / (2 ^ k) : ℕ) : ℝ) / 1000000000 - Real.exp (-((x : ℝ) / 1000000000)) =
      (((e1 / (2 ^ k) : ℕ) : ℝ) / 1000000000 - ((e1 : ℝ) / 1000000000) / (2 : ℝ) ^ k) +
      (((e1 : ℝ) / 1000000000) / (2 : ℝ) ^ k - Real.exp (-R) / (2 : ℝ) ^ k) +
      (Real.exp (-((k : ℝ) * Real.log 2 + R)) - Real.exp (-((x : ℝ) / 1000000000))) := by
    rw [hpow_exp]; ring
  rw [hsp]
  have htri3 : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c ↦ by
    linarith [abs_add_le (a + b) c, abs_add_le a b]
  exact (htri3 _ _ _).trans (by linarith)

/-! ### Soundness of `thetaFix` -/

/-- Soundness of `thetaFix m` as an approximation to `riemannSiegelTheta (m / 1000)`. -/
theorem thetaFix_sound {m : ℕ} (hm_lo : 13500 ≤ m) (hm_hi : m ≤ 2003000) :
    |fxVal (thetaFix m) - riemannSiegelTheta ((m : ℝ) / 1000)| ≤
      (((200000 * 1000000000) / (m * m) + (3 * m) / 1000 + 10 : ℕ) : ℝ) / 1000000000 := by
  set t : ℝ := (m : ℝ) / 1000
  have ht_ge : 10 ≤ t := by
    dsimp [t]; rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : 10000 ≤ m)
  have ht_pos : 0 < t := by linarith
  have hasymp := abs_riemannSiegelTheta_sub_asymp_le ht_ge
  set lt := logFix (m * 1000000)
  have hlt := logFix_sound (a := m * 1000000) (by omega) (by omega)
  have hlt_eq : ((m * 1000000 : ℕ) : ℝ) / 1000000000 = t := by
    dsimp [t]; push_cast; ring
  rw [hlt_eq] at hlt
  set log2PiE : ℕ := 2837877066
  set pi8 : ℕ := 392699082
  set corr := (1000 * 1000000000) / (48 * m)
  have hcorr : |((corr : ℕ) : ℝ) / 1000000000 - 1 / (48 * t)| ≤ 1 / 1000000000 := by
    have h1 := abs_natDiv_scale_le (a := 1000 * 1000000000) (b := 48 * m) (by omega)
      (by norm_num : (0 : ℝ) < 1000000000)
    have hrew : ((1000 * 1000000000 : ℕ) : ℝ) / ((48 * m : ℕ) : ℝ) / 1000000000 =
        1 / (48 * t) := by
      dsimp [t]; push_cast; field_simp [show (m : ℝ) ≠ 0 by positivity]; ring
    rwa [hrew] at h1
  set isGe := Nat.ble log2PiE lt
  set diff := cond isGe (lt - log2PiE) (log2PiE - lt)
  set main := (m * diff) / 2000
  have hfx_eq : fxVal (thetaFix m) =
      (if isGe then (main : ℝ) / 1000000000 else -((main : ℝ) / 1000000000)) +
        (corr : ℝ) / 1000000000 - (pi8 : ℝ) / 1000000000 := by
    set P := cond isGe (main + corr) corr
    set Q := cond isGe pi8 (main + pi8)
    have hth : thetaFix m = match Nat.ble Q P with
        | true => (true, P - Q)
        | false => (false, Q - P) := rfl
    have hPQ : fxVal (match Nat.ble Q P with
        | true => (true, P - Q)
        | false => (false, Q - P)) = ((P : ℝ) - (Q : ℝ)) / 1000000000 := by
      rcases Bool.eq_false_or_eq_true (Nat.ble Q P) with h | h
      · rw [h]
        have hle' : Q ≤ P := ble_true_iff' h
        simp only [fxVal_true, Nat.cast_sub hle']
      · rw [h]
        have hlt' : P < Q := ble_false_iff' h
        simp only [fxVal_false, Nat.cast_sub hlt'.le]; ring
    rw [hth, hPQ]
    rcases Bool.eq_false_or_eq_true isGe with h | h
    · dsimp [P, Q]; rw [h]
      simp only [Bool.cond_true, ↓reduceIte, Nat.cast_add]; ring
    · dsimp [P, Q]; rw [h]
      simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte, Nat.cast_add]; ring
  have hmain_err : |(if isGe then (main : ℝ) / 1000000000 else -((main : ℝ) / 1000000000)) -
      (t / 2) * (((lt : ℝ) - (log2PiE : ℝ)) / 1000000000)| ≤ 1 / 1000000000 := by
    have hdiv := abs_natDiv_scale_le (a := m * diff) (b := 2000) (by omega)
      (by norm_num : (0 : ℝ) < 1000000000)
    have hdiv' : |(main : ℝ) / 1000000000 - (t / 2) * ((diff : ℝ) / 1000000000)| ≤
        1 / 1000000000 := by
      have : ((m * diff : ℕ) : ℝ) / (2000 : ℕ) / 1000000000 =
          (t / 2) * ((diff : ℝ) / 1000000000) := by dsimp [t]; push_cast; ring
      rwa [this] at hdiv
    rcases Bool.eq_false_or_eq_true isGe with h | h
    · have hle' : log2PiE ≤ lt := ble_true_iff' h
      have hdiff_r : (diff : ℝ) = (lt : ℝ) - (log2PiE : ℝ) := by
        dsimp [diff]; rw [h, Bool.cond_true, Nat.cast_sub hle']
      rw [h]; simp only [↓reduceIte]
      rwa [hdiff_r] at hdiv'
    · have hlt' : lt < log2PiE := ble_false_iff' h
      have hdiff_r : (diff : ℝ) = (log2PiE : ℝ) - (lt : ℝ) := by
        dsimp [diff]; rw [h, Bool.cond_false, Nat.cast_sub hlt'.le]
      rw [h]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show -((main : ℝ) / 1000000000) - (t / 2) * (((lt : ℝ) - (log2PiE : ℝ)) / 1000000000) =
          -((main : ℝ) / 1000000000 - (t / 2) * ((diff : ℝ) / 1000000000)) by rw [hdiff_r]; ring,
        abs_neg]
      exact hdiv'
  have hlog_rat : Real.log (t / (2 * Real.pi * Real.exp 1)) =
      Real.log t - Real.log (2 * Real.pi * Real.exp 1) :=
    Real.log_div ht_pos.ne' (by positivity)
  have hlog_diff : |((lt : ℝ) - (log2PiE : ℝ)) / 1000000000 -
      Real.log (t / (2 * Real.pi * Real.exp 1))| ≤ 5 / 1000000000 := by
    rw [hlog_rat, show ((lt : ℝ) - (log2PiE : ℝ)) / 1000000000 -
        (Real.log t - Real.log (2 * Real.pi * Real.exp 1)) =
        ((lt : ℝ) / 1000000000 - Real.log t) +
        (Real.log (2 * Real.pi * Real.exp 1) - (log2PiE : ℝ) / 1000000000) by ring]
    exact (abs_add_le _ _).trans (by
      have := abs_log_two_pi_e_sub_fix_le
      dsimp [log2PiE] at hlt this ⊢; linarith)
  have ht_mul_log : |(t / 2) * (((lt : ℝ) - (log2PiE : ℝ)) / 1000000000) -
      (t / 2) * Real.log (t / (2 * Real.pi * Real.exp 1))| ≤
      (((3 * m) / 1000 + 1 : ℕ) : ℝ) / 1000000000 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    calc (t / 2) * |((lt : ℝ) - (log2PiE : ℝ)) / 1000000000 -
            Real.log (t / (2 * Real.pi * Real.exp 1))|
        ≤ (t / 2) * (5 / 1000000000) := mul_le_mul_of_nonneg_left hlog_diff (by positivity)
      _ ≤ (((3 * m) / 1000 + 1 : ℕ) : ℝ) / 1000000000 := by
          have h1 := real_div_sub_natDiv_lt_one (3 * m) 1000 (by omega)
          push_cast at h1
          have h2 : (t / 2) * 5 ≤ (((3 * m) / 1000 : ℕ) : ℝ) + 1 := by dsimp [t]; linarith
          rw [show (t / 2) * (5 / (1000000000 : ℝ)) = (t / 2 * 5) / 1000000000 by ring]
          exact div_le_div_of_nonneg_right (by push_cast; linarith) (by norm_num)
  have hinv_t2 : 1 / (5 * t ^ 2) ≤
      (((200000 * 1000000000) / (m * m) + 1 : ℕ) : ℝ) / 1000000000 := by
    have h1 := real_div_sub_natDiv_lt_one (200000 * 1000000000) (m * m) (by positivity)
    have hrew : 1 / (5 * t ^ 2) =
        (((200000 * 1000000000 : ℕ) : ℝ) / ((m * m : ℕ) : ℝ)) / 1000000000 := by
      dsimp [t]; push_cast; field_simp [show (m : ℝ) ≠ 0 by positivity]; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by push_cast at h1 ⊢; linarith) (by norm_num)
  have hpi8 : |(pi8 : ℝ) / 1000000000 - Real.pi / 8| ≤ 1 / 1000000000 := by
    rw [abs_sub_comm]; exact abs_pi_div_eight_sub_fix_le
  have hsp : fxVal (thetaFix m) - riemannSiegelTheta t =
      ((if isGe then (main : ℝ) / 1000000000 else -((main : ℝ) / 1000000000)) -
        (t / 2) * (((lt : ℝ) - (log2PiE : ℝ)) / 1000000000)) +
      ((t / 2) * (((lt : ℝ) - (log2PiE : ℝ)) / 1000000000) -
        (t / 2) * Real.log (t / (2 * Real.pi * Real.exp 1))) +
      ((corr : ℝ) / 1000000000 - 1 / (48 * t)) -
      ((pi8 : ℝ) / 1000000000 - Real.pi / 8) -
      (riemannSiegelTheta t -
        ((t / 2) * Real.log (t / (2 * Real.pi * Real.exp 1)) - Real.pi / 8 + 1 / (48 * t))) := by
    rw [hfx_eq]; ring
  rw [hsp]
  have htri5 : ∀ a b c d e : ℝ, |a + b + c - d - e| ≤ |a| + |b| + |c| + |d| + |e| := by
    intro a b c d e
    linarith [abs_sub (a + b + c - d) e, abs_sub (a + b + c) d,
      abs_add_le (a + b) c, abs_add_le a b]
  refine (htri5 _ _ _ _ _).trans ?_
  have hrhs : (((200000 * 1000000000) / (m * m) + (3 * m) / 1000 + 10 : ℕ) : ℝ) / 1000000000 =
      (((200000 * 1000000000) / (m * m) + 1 : ℕ) : ℝ) / 1000000000 +
      (((3 * m) / 1000 + 1 : ℕ) : ℝ) / 1000000000 + 8 / 1000000000 := by
    push_cast; ring
  rw [hrhs]
  linarith [hmain_err, ht_mul_log, hcorr, hpi8, hasymp, hinv_t2]

/-- Coarse upper bound on `(thetaFix m).2` for `13.5 ≤ m / 1000 ≤ 2003`. -/
theorem thetaFix_mag_le {m : ℕ} (hm_lo : 13500 ≤ m) (hm_hi : m ≤ 2003000) :
    (thetaFix m).2 ≤ 6000000000000 := by
  have hsd := thetaFix_sound hm_lo hm_hi
  set t : ℝ := (m : ℝ) / 1000
  have ht_ge : 10 ≤ t := by
    dsimp [t]; rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : 10000 ≤ m)
  have ht_le : t ≤ 2003 := by
    dsimp [t]; rw [div_le_iff₀ (by norm_num)]; exact_mod_cast hm_hi
  have hasymp := abs_riemannSiegelTheta_sub_asymp_le ht_ge
  have hlog_ub : |Real.log (t / (2 * Real.pi * Real.exp 1))| ≤ 5 := by
    have h2pe_lo : (16 : ℝ) ≤ 2 * Real.pi * Real.exp 1 := by
      have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by
        have := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 5
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Nat.factorial] at this
        norm_num at this; linarith
      nlinarith [Real.pi_gt_d4]
    have h2pe_hi : 2 * Real.pi * Real.exp 1 ≤ 19 := by
      have he : Real.exp 1 ≤ 3 := by
        have := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 5) (by omega)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Nat.factorial] at this
        rw [abs_le] at this; norm_num at this; linarith
      nlinarith [Real.pi_lt_d4, Real.pi_pos, Real.exp_pos 1]
    have hexp5_ge : (128 : ℝ) ≤ Real.exp 5 := by
      have := Real.sum_le_exp_of_nonneg (x := (5 : ℝ)) (by norm_num) 8
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.factorial] at this
      norm_num at this; linarith
    rw [abs_le]; constructor
    · have h1 : Real.exp (-5) ≤ t / (2 * Real.pi * Real.exp 1) := by
        have he5 : (1 / 100 : ℝ) ≤ t / (2 * Real.pi * Real.exp 1) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
        have hexp5 : Real.exp (-5) ≤ 1 / 100 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 5) (by norm_num)]
          linarith
        linarith
      rw [← Real.log_exp (-5)]
      exact Real.log_le_log (Real.exp_pos _) h1
    · have h2 : t / (2 * Real.pi * Real.exp 1) ≤ Real.exp 5 := by
        have h1 : t / (2 * Real.pi * Real.exp 1) ≤ 128 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        linarith
      rw [← Real.log_exp 5]
      exact Real.log_le_log (by positivity) h2
  have htheta_ub : |riemannSiegelTheta t| ≤ 5100 := by
    have hmain : |(t / 2) * Real.log (t / (2 * Real.pi * Real.exp 1))| ≤ 5010 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      nlinarith
    have hpi8 : |Real.pi / 8| ≤ 1 := by
      rw [abs_of_pos (by positivity)]; linarith [Real.pi_lt_d4]
    have h48 : |1 / (48 * t)| ≤ 1 := by
      rw [abs_of_pos (by positivity), div_le_one (by positivity)]; linarith
    have ht2 : 1 / (5 * t ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have hsp : riemannSiegelTheta t =
        (riemannSiegelTheta t -
          ((t / 2) * Real.log (t / (2 * Real.pi * Real.exp 1)) - Real.pi / 8 + 1 / (48 * t))) +
        (t / 2) * Real.log (t / (2 * Real.pi * Real.exp 1)) - Real.pi / 8 + 1 / (48 * t) := by ring
    rw [hsp]
    have htri4 : ∀ a b c d : ℝ, |a + b - c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦ by
      linarith [abs_add_le (a + b - c) d, abs_sub (a + b) c, abs_add_le a b]
    exact (htri4 _ _ _ _).trans (by linarith)
  have herr_ub : (((200000 * 1000000000) / (m * m) + (3 * m) / 1000 + 10 : ℕ) : ℝ) /
      1000000000 ≤ 1 := by
    have h1 : (200000 * 1000000000) / (m * m) ≤ 2000000 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]
      have hm2 : 13500 * 13500 ≤ m * m := by nlinarith
      nlinarith
    have h2 : (3 * m) / 1000 ≤ 10000 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
    rw [div_le_one (by norm_num)]
    exact_mod_cast (by omega :
      (200000 * 1000000000) / (m * m) + (3 * m) / 1000 + 10 ≤ 1000000000)
  have hfx_abs : |fxVal (thetaFix m)| ≤ 6000 := by
    have hsp : fxVal (thetaFix m) =
        (fxVal (thetaFix m) - riemannSiegelTheta t) + riemannSiegelTheta t := by ring
    rw [hsp]; exact (abs_add_le _ _).trans (by linarith)
  have hmag_eq : |fxVal (thetaFix m)| = ((thetaFix m).2 : ℝ) / 1000000000 := by
    rcases thetaFix m with ⟨b, n⟩
    cases b <;> simp [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) / 1000000000)]
  rw [hmag_eq, div_le_iff₀ (by norm_num)] at hfx_abs
  exact_mod_cast (by linarith : ((thetaFix m).2 : ℝ) ≤ 6000000000000)

end Nat.ExplicitPrimeAbundancy
