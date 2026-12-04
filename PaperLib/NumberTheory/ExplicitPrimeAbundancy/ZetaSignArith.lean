module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeZetaEm

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Pure-`Nat` Verified Logarithm, Exponential, Square-Root, and Phase Arithmetic

This module implements pure-`Nat` fixed-point arithmetic for logarithms (`logRatNat`),
exponentials (`expNegNat`), the leading Riemann–Siegel phase (`thetaShiftNat`), and structural
integer square roots (`isqrtBits`, `isqrtUp12`), together with (under standard Lean axioms) real
error bounds.
-/

@[expose] public section

open Real Set

namespace ExplicitPrimeAbundancy

/-! ### 1. Fixed-point scales and pure-`Nat` arithmetic primitives -/

/-- High-precision fixed-point scale `10 ^ 13` for angles and logarithms. -/
def signSL : ℕ := 10000000000000

/-- Standard fixed-point scale `10 ^ 8` for amplitudes and trig values. -/
def signS : ℕ := 100000000

/-- Conversion ratio `signSL / signS = 10 ^ 5`. -/
def signSPerL : ℕ := 100000

/-- Fixed-point approximation of `π` scaled by `signSL`. -/
def signPiL : ℕ := 31415926535898

/-- Fixed-point approximation of `2 * π` scaled by `signSL`. -/
def signTwoPiL : ℕ := 62831853071796

/-- Fixed-point approximation of `π / 8` scaled by `signSL`. -/
def signEigPiL : ℕ := 3926990816987

/-- Fixed-point approximation of `π / 2` scaled by `signS`. -/
def signHalfPiS : ℕ := 157079633

/-- Fixed-point approximation of `π / 4` scaled by `signS`. -/
def signQtrPiS : ℕ := 78539816

/-- Defining value of `signSL`. -/
theorem signSL_def : signSL = 10000000000000 := rfl

/-- Defining value of `signS`. -/
theorem signS_def : signS = 100000000 := rfl

/-- Defining value of `signSPerL`. -/
theorem signSPerL_def : signSPerL = 100000 := rfl

/-- Defining value of `signTwoPiL`. -/
theorem signTwoPiL_def : signTwoPiL = 62831853071796 := rfl

/-- Defining value of `signHalfPiS`. -/
theorem signHalfPiS_def : signHalfPiS = 157079633 := rfl

/-- Defining value of `signQtrPiS`. -/
theorem signQtrPiS_def : signQtrPiS = 78539816 := rfl

/-- Seven-term series approximation to `2 * signSL * atanh (num / den)` for `7 * num ≤ den`. -/
def atanh2Nat (num den : ℕ) : ℕ :=
  let n2 := num * num
  let d2 := den * den
  let p0 := num; let q0 := den
  let p1 := p0 * n2; let q1 := q0 * d2
  let p2 := p1 * n2; let q2 := q1 * d2
  let p3 := p2 * n2; let q3 := q2 * d2
  let p4 := p3 * n2; let q4 := q3 * d2
  let p5 := p4 * n2; let q5 := q4 * d2
  let p6 := p5 * n2; let q6 := q5 * d2
  (2 * signSL * p0) / q0 + (2 * signSL * p1) / (3 * q1) + (2 * signSL * p2) / (5 * q2) +
    (2 * signSL * p3) / (7 * q3) + (2 * signSL * p4) / (9 * q4) +
    (2 * signSL * p5) / (11 * q5) + (2 * signSL * p6) / (13 * q6)

/-- Fixed-point approximation to `log (4 / 3)` scaled by `signSL`. -/
def signLog43L : ℕ := atanh2Nat 1 7

/-- Fixed-point approximation to `log (9 / 8)` scaled by `signSL`. -/
def signLog98L : ℕ := atanh2Nat 1 17

/-- Fixed-point approximation to `log 2` scaled by `signSL`. -/
def signLog2L : ℕ := 2 * signLog43L + signLog98L

/-- Fixed-point approximation to `log (2 * π)` scaled by `signSL`. -/
def signLog2PiL : ℕ :=
  2 * signLog2L + signLog43L + atanh2Nat (3 * signPiL - 8 * signSL) (3 * signPiL + 8 * signSL)

/-- Branchless 4-step binary search finding `(e, q * 2 ^ e)` with `q * 2 ^ e ≤ p < q * 2 ^ (e + 1)`
for `q ≤ p < 65536 * q`. -/
def findExp (p q : ℕ) : ℕ × ℕ :=
  let (e, q2) := if q * 256 ≤ p then (8, q * 256) else (0, q)
  let (e, q2) := if q2 * 16 ≤ p then (e + 4, q2 * 16) else (e, q2)
  let (e, q2) := if q2 * 4 ≤ p then (e + 2, q2 * 4) else (e, q2)
  let (e, q2) := if q2 * 2 ≤ p then (e + 1, q2 * 2) else (e, q2)
  (e, q2)

/-- Fixed-point approximation to `log (p / q)` scaled by `signSL` for `0 < q ≤ p < 65536 * q`. -/
def logRatNat (p q : ℕ) : ℕ :=
  let (e, q2) := findExp p q
  if 3 * p ≤ 4 * q2 then
    e * signLog2L + atanh2Nat (p - q2) (p + q2)
  else if 9 * p ≤ 16 * q2 then
    e * signLog2L + signLog43L + atanh2Nat (3 * p - 4 * q2) (3 * p + 4 * q2)
  else
    (e + 1) * signLog2L - atanh2Nat (2 * q2 - p) (2 * q2 + p)

/-- Fixed-point approximation to `exp (-yL / signSL)` scaled by `signS`. -/
def expNegNat (yL : ℕ) : ℕ :=
  let q := yL / signLog2L
  if 30 ≤ q then 0
  else
    let r := (yL % signLog2L) / signSPerL
    let r2 := (r * r) / signS
    let r3 := (r2 * r) / signS
    let r4 := (r2 * r2) / signS
    let r5 := (r4 * r) / signS
    let r6 := (r4 * r2) / signS
    let r7 := (r6 * r) / signS
    let r8 := (r4 * r4) / signS
    let r9 := (r8 * r) / signS
    let r10 := (r8 * r2) / signS
    let pos := signS + r2 / 2 + r4 / 24 + r6 / 720 + r8 / 40320 + r10 / 3628800
    let neg := r + r3 / 6 + r5 / 120 + r7 / 5040 + r9 / 362880
    (pos - neg) / (2 ^ q)

/-- Fixed-point approximation to `thetaMain (tNum / 1024) + 8 * π` scaled by `signSL`. -/
def thetaShiftNat (tNum : ℕ) : ℕ :=
  let lt := logRatNat tNum 1024
  let pos := 4 * signTwoPiL + (tNum * (lt - signLog2PiL)) / 2048
  let neg := (tNum * signSL) / 2048 + signEigPiL
  pos - neg

/-- Structural-recursive exact floor square root for `n < 4 ^ d`. -/
def isqrtBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, n =>
    let r := isqrtBits d (n / 4)
    let c := 2 * r + 1
    if c * c ≤ n then c else 2 * r

/-- Exact ceiling square root for `n < 4 ^ 12`. -/
def isqrtUp12 (n : ℕ) : ℕ :=
  let r := isqrtBits 12 n
  if r * r == n then r else r + 1

/-- Signed real value represented by a `(isPos, mag)` pair. -/
def signedVal (isPos : Bool) (mag : ℕ) : ℝ :=
  if isPos then (mag : ℝ) else -(mag : ℝ)

@[simp]
theorem signedVal_true (mag : ℕ) : signedVal true mag = (mag : ℝ) := rfl

@[simp]
theorem signedVal_false (mag : ℕ) : signedVal false mag = -(mag : ℝ) := rfl

@[simp]
theorem signedVal_not (isPos : Bool) (mag : ℕ) :
    signedVal (!isPos) mag = -signedVal isPos mag := by
  cases isPos <;> simp

/-! ### 2. Elementary integer division, square-root, and `π` bounds -/

/-- Real upper bound on natural-number floor division. -/
theorem natDiv_real_le (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
    exact_mod_cast Nat.div_mul_le_self a b

/-- Real lower bound on natural-number floor division. -/
theorem natDiv_real_gt (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) - 1 < ((a / b : ℕ) : ℝ) := by
  have hlt : a < (a / b + 1) * b := by
    have h1 := Nat.div_add_mod a b
    have h2 := Nat.mod_lt a hb
    nlinarith
  have hltR : (a : ℝ) < (((a / b : ℕ) : ℝ) + 1) * (b : ℝ) := by exact_mod_cast hlt
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hbR]
  exact hltR

/-- Exact specification of `isqrtBits`: floor square root for all `n < 4 ^ d`. -/
theorem isqrtBits_spec : ∀ (d n : ℕ), n < 4 ^ d →
    (isqrtBits d n) ^ 2 ≤ n ∧ n < (isqrtBits d n + 1) ^ 2
  | 0, n, hn => by
    have : n = 0 := by omega
    subst this
    simp [isqrtBits]
  | d + 1, n, hn => by
    have hdiv : n / 4 < 4 ^ d := by
      rw [pow_succ'] at hn
      omega
    have ih := isqrtBits_spec d (n / 4) hdiv
    simp only [isqrtBits, sq] at ih ⊢
    have hdm := Nat.div_add_mod n 4
    have hmod := Nat.mod_lt n (by norm_num : 0 < 4)
    split_ifs with h
    · constructor <;> nlinarith
    · refine ⟨?_, by omega⟩
      have h4 : (2 * isqrtBits d (n / 4)) * (2 * isqrtBits d (n / 4)) =
          4 * (isqrtBits d (n / 4) * isqrtBits d (n / 4)) := by ring
      omega

/-- Ceiling square root bound for `isqrtUp12` on `n < 4 ^ 12`. -/
theorem isqrtUp12_spec {n : ℕ} (hn : n < 4 ^ 12) :
    n ≤ (isqrtUp12 n) ^ 2 := by
  have hspec := isqrtBits_spec 12 n hn
  simp only [isqrtUp12]
  split_ifs with h
  · have heq : isqrtBits 12 n * isqrtBits 12 n = n := beq_iff_eq.mp h
    nlinarith
  · exact hspec.2.le

/-- Real square-root upper bound `Real.sqrt n ≤ isqrtUp12 n` for `n < 4 ^ 12`. -/
theorem sqrt_le_isqrtUp12 {n : ℕ} (hn : n < 4 ^ 12) :
    Real.sqrt (n : ℝ) ≤ (isqrtUp12 n : ℝ) := by
  rw [Real.sqrt_le_left (Nat.cast_nonneg _)]
  exact_mod_cast isqrtUp12_spec hn

/-- Real square-root lower bound `isqrtBits d n ≤ Real.sqrt n` for `n < 4 ^ d`. -/
theorem isqrtBits_le_sqrt {d n : ℕ} (hn : n < 4 ^ d) :
    (isqrtBits d n : ℝ) ≤ Real.sqrt (n : ℝ) := by
  rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  exact_mod_cast (isqrtBits_spec d n hn).1

/-- Error bound for `isqrtBits 27 (signS ^ 2 / k)` approximating `k ^ (-1/2)`. -/
theorem isqrt_inv_sqrt_bounds {k : ℕ} (hk1 : 1 ≤ k) :
    0 ≤ (k : ℝ) ^ (-(1 / 2 : ℝ)) -
        (isqrtBits 27 (signS * signS / k) : ℝ) / (signS : ℝ) ∧
      (k : ℝ) ^ (-(1 / 2 : ℝ)) -
        (isqrtBits 27 (signS * signS / k) : ℝ) / (signS : ℝ) ≤ 1 / (signS : ℝ) := by
  set isk := isqrtBits 27 (signS * signS / k)
  have hlt : signS * signS / k < 4 ^ 27 := by
    have hle : signS * signS / k ≤ signS * signS := Nat.div_le_self _ _
    have h1 : signS * signS < 4 ^ 27 := by norm_num [signS]
    omega
  have hspec := isqrtBits_spec 27 (signS * signS / k) hlt
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hSpos : (0 : ℝ) < (signS : ℝ) := by norm_num [signS]
  have hlo_sq : ((isk : ℝ) / (signS : ℝ)) ^ 2 ≤ 1 / (k : ℝ) := by
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hSpos) hkpos, one_mul]
    have h1 : (isk ^ 2 : ℕ) * k ≤ signS * signS :=
      (Nat.mul_le_mul_right k hspec.1).trans (Nat.div_mul_le_self _ _)
    have h1R : ((isk ^ 2 * k : ℕ) : ℝ) ≤ ((signS * signS : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h1R
    nlinarith
  have hhi_sq : 1 / (k : ℝ) ≤ (((isk : ℝ) + 1) / (signS : ℝ)) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ hkpos (sq_pos_of_pos hSpos), one_mul]
    have h1 : signS * signS < (isk + 1) ^ 2 * k := by
      have hdiv := Nat.lt_div_mul_add (a := signS * signS) (b := k) (by omega)
      have hmul := Nat.mul_le_mul_right k hspec.2
      nlinarith
    have h1R : ((signS * signS : ℕ) : ℝ) ≤ (((isk + 1) ^ 2 * k : ℕ) : ℝ) := by
      exact_mod_cast h1.le
    push_cast at h1R
    nlinarith
  have hrpow_eq : (k : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt (1 / (k : ℝ)) := by
    rw [Real.rpow_neg hkpos.le, ← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv]
  rw [hrpow_eq]
  have hlo : (isk : ℝ) / (signS : ℝ) ≤ Real.sqrt (1 / (k : ℝ)) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr hlo_sq
  have hhi : Real.sqrt (1 / (k : ℝ)) ≤ ((isk : ℝ) + 1) / (signS : ℝ) :=
    (Real.sqrt_le_left (by positivity)).mpr hhi_sq
  constructor
  · linarith
  · have : ((isk : ℝ) + 1) / (signS : ℝ) = (isk : ℝ) / (signS : ℝ) + 1 / (signS : ℝ) := by ring
    linarith

/-- Derivative-monotonicity helper on `[0, b]`. -/
theorem nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf0 : 0 ≤ f 0)
    (hderiv : ∀ x ∈ Icc 0 b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc 0 b, 0 ≤ f' x) :
    ∀ x ∈ Icc 0 b, 0 ≤ f x := by
  have hcont : ContinuousOn f (Icc 0 b) := fun x hx ↦
    (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Icc 0 b)) := fun x hx ↦
    (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn f (Icc 0 b) := monotoneOn_of_deriv_nonneg (convex_Icc 0 b) hcont hdiff
    fun x hx ↦ by rw [(hderiv x (interior_subset hx)).deriv]; exact hf' x (interior_subset hx)
  intro x hx
  exact hf0.trans (hmono ⟨le_rfl, hb⟩ hx hx.1)

/-- Fixed-point multiplication error bound for `(a * b) / signS`. -/
theorem mulDivS_err {a b : ℕ} {x y ea eb : ℝ}
    (ha : |(a : ℝ) / (signS : ℝ) - x| ≤ ea / (signS : ℝ))
    (hb : |(b : ℝ) / (signS : ℝ) - y| ≤ eb / (signS : ℝ))
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hb1 : (b : ℝ) / (signS : ℝ) ≤ 1) :
    |(((a * b) / signS : ℕ) : ℝ) / (signS : ℝ) - x * y| ≤ (ea + eb + 1) / (signS : ℝ) := by
  have hS : (0 : ℝ) < (signS : ℝ) := by norm_num [signS]
  have hle := natDiv_real_le (a * b) signS
  have hgt := natDiv_real_gt (a * b) (b := signS) (by norm_num [signS])
  have hdiv_lo : (a : ℝ) / (signS : ℝ) * ((b : ℝ) / (signS : ℝ)) - 1 / (signS : ℝ) ≤
      (((a * b) / signS : ℕ) : ℝ) / (signS : ℝ) := by
    rw [le_div_iff₀ hS]
    have h1 : (a : ℝ) * (b : ℝ) / (signS : ℝ) - 1 < (((a * b) / signS : ℕ) : ℝ) := by
      simpa [Nat.cast_mul] using hgt
    have h2 : ((a : ℝ) / (signS : ℝ) * ((b : ℝ) / (signS : ℝ)) - 1 / (signS : ℝ)) * (signS : ℝ) =
        (a : ℝ) * (b : ℝ) / (signS : ℝ) - 1 := by field_simp [hS.ne']
    linarith
  have hdiv_hi : (((a * b) / signS : ℕ) : ℝ) / (signS : ℝ) ≤
      (a : ℝ) / (signS : ℝ) * ((b : ℝ) / (signS : ℝ)) := by
    rw [div_le_iff₀ hS]
    have h1 : (((a * b) / signS : ℕ) : ℝ) ≤ (a : ℝ) * (b : ℝ) / (signS : ℝ) := by
      simpa [Nat.cast_mul] using hle
    have h2 : (a : ℝ) / (signS : ℝ) * ((b : ℝ) / (signS : ℝ)) * (signS : ℝ) =
        (a : ℝ) * (b : ℝ) / (signS : ℝ) := by field_simp [hS.ne']
    linarith
  have hprod : |(a : ℝ) / (signS : ℝ) * ((b : ℝ) / (signS : ℝ)) - x * y| ≤
      (ea + eb) / (signS : ℝ) := by
    have hsplit : (a : ℝ) / (signS : ℝ) * ((b : ℝ) / (signS : ℝ)) - x * y =
        ((a : ℝ) / (signS : ℝ) - x) * ((b : ℝ) / (signS : ℝ)) +
          x * ((b : ℝ) / (signS : ℝ) - y) := by ring
    rw [hsplit]
    have htri := abs_add_le (((a : ℝ) / (signS : ℝ) - x) * ((b : ℝ) / (signS : ℝ)))
      (x * ((b : ℝ) / (signS : ℝ) - y))
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (b : ℝ) / (signS : ℝ)),
      abs_of_nonneg hx0] at htri
    have h1 : |(a : ℝ) / (signS : ℝ) - x| * ((b : ℝ) / (signS : ℝ)) ≤ ea / (signS : ℝ) := by
      have ha0 : 0 ≤ ea / (signS : ℝ) := (abs_nonneg _).trans ha
      calc |(a : ℝ) / (signS : ℝ) - x| * ((b : ℝ) / (signS : ℝ))
          ≤ (ea / (signS : ℝ)) * 1 := mul_le_mul ha hb1 (by positivity) ha0
        _ = ea / (signS : ℝ) := mul_one _
    have h2 : x * |(b : ℝ) / (signS : ℝ) - y| ≤ eb / (signS : ℝ) := by
      calc x * |(b : ℝ) / (signS : ℝ) - y|
          ≤ 1 * (eb / (signS : ℝ)) := mul_le_mul hx1 hb (abs_nonneg _) zero_le_one
        _ = eb / (signS : ℝ) := one_mul _
    linarith [show ea / (signS : ℝ) + eb / (signS : ℝ) = (ea + eb) / (signS : ℝ) by ring]
  have hp := abs_le.mp hprod
  rw [abs_le]
  constructor <;> linarith [show (ea + eb + 1) / (signS : ℝ) =
    (ea + eb) / (signS : ℝ) + 1 / (signS : ℝ) by ring]

/-- Closure of `[0, signS]` under `(a * b) / signS`. -/
theorem mulDivS_le_S {a b : ℕ} (ha : a ≤ signS) (hb : b ≤ signS) :
    (a * b) / signS ≤ signS :=
  Nat.div_le_of_le_mul (Nat.mul_le_mul ha hb)

/-- Fixed-point division by a positive constant `k`. -/
theorem divConst_err {a k : ℕ} {v ev : ℝ} (hk : 0 < k)
    (ha : |(a : ℝ) / (signS : ℝ) - v| ≤ ev / (signS : ℝ)) :
    |((a / k : ℕ) : ℝ) / (signS : ℝ) - v / (k : ℝ)| ≤ (ev / (k : ℝ) + 1) / (signS : ℝ) := by
  have hS : (0 : ℝ) < (signS : ℝ) := by norm_num [signS]
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1 := natDiv_real_le a k
  have h2 := natDiv_real_gt a hk
  have h3 := abs_le.mp ha
  rw [abs_le]
  have hlo : (a : ℝ) / (k : ℝ) / (signS : ℝ) - 1 / (signS : ℝ) ≤
      ((a / k : ℕ) : ℝ) / (signS : ℝ) := by
    rw [← sub_div, div_le_div_iff_of_pos_right hS]; linarith
  have hhi : ((a / k : ℕ) : ℝ) / (signS : ℝ) ≤ (a : ℝ) / (k : ℝ) / (signS : ℝ) :=
    div_le_div_of_nonneg_right h1 hS.le
  have h3a : -(ev / (k : ℝ) / (signS : ℝ)) ≤ (a : ℝ) / (k : ℝ) / (signS : ℝ) - v / (k : ℝ) := by
    have hd := div_le_div_of_nonneg_right h3.1 hkR.le
    have e1 : ((a : ℝ) / (signS : ℝ) - v) / (k : ℝ) =
        (a : ℝ) / (k : ℝ) / (signS : ℝ) - v / (k : ℝ) := by ring
    have e2 : -(ev / (signS : ℝ)) / (k : ℝ) = -(ev / (k : ℝ) / (signS : ℝ)) := by ring
    linarith
  have h3b : (a : ℝ) / (k : ℝ) / (signS : ℝ) - v / (k : ℝ) ≤ ev / (k : ℝ) / (signS : ℝ) := by
    have hd := div_le_div_of_nonneg_right h3.2 hkR.le
    have e1 : ((a : ℝ) / (signS : ℝ) - v) / (k : ℝ) =
        (a : ℝ) / (k : ℝ) / (signS : ℝ) - v / (k : ℝ) := by ring
    have e2 : ev / (signS : ℝ) / (k : ℝ) = ev / (k : ℝ) / (signS : ℝ) := by ring
    linarith
  have hs : (ev / (k : ℝ) + 1) / (signS : ℝ) =
      ev / (k : ℝ) / (signS : ℝ) + 1 / (signS : ℝ) := by ring
  constructor <;> linarith

/-- Tight bound on `signPiL / signSL - π`. -/
theorem abs_signPiL_sub_pi :
    |(signPiL : ℝ) / (signSL : ℝ) - π| ≤ 1 / (10 * (signSL : ℝ)) := by
  have hlo := Real.pi_gt_d20
  have hhi := Real.pi_lt_d20
  rw [abs_le]
  constructor <;> norm_num [signPiL, signSL] at * <;> linarith

/-- Tight bound on `signTwoPiL / signSL - 2 * π`. -/
theorem abs_signTwoPiL_sub_two_pi :
    |(signTwoPiL : ℝ) / (signSL : ℝ) - 2 * π| ≤ 1 / (5 * (signSL : ℝ)) := by
  have hlo := Real.pi_gt_d20
  have hhi := Real.pi_lt_d20
  rw [abs_le]
  constructor <;> norm_num [signTwoPiL, signSL] at * <;> linarith

/-- Tight bound on `signEigPiL / signSL - π / 8`. -/
theorem abs_signEigPiL_sub_pi_div_eight :
    |(signEigPiL : ℝ) / (signSL : ℝ) - π / 8| ≤ 1 / (signSL : ℝ) := by
  have hlo := Real.pi_gt_d20
  have hhi := Real.pi_lt_d20
  rw [abs_le]
  constructor <;> norm_num [signEigPiL, signSL] at * <;> linarith

/-- Tight bound on `signHalfPiS / signS - π / 2`. -/
theorem abs_signHalfPiS_sub_pi_div_two :
    |(signHalfPiS : ℝ) / (signS : ℝ) - π / 2| ≤ 1 / (2 * (signS : ℝ)) := by
  have hlo := Real.pi_gt_d20
  have hhi := Real.pi_lt_d20
  rw [abs_le]
  constructor <;> norm_num [signHalfPiS, signS] at * <;> linarith

/-! ### 3. Verified bounds for `atanh2Nat`, logarithm constants, and `logRatNat` -/

private lemma atanh_series_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu7 : u ≤ 1 / 7) :
    0 ≤ Real.log ((1 + u) / (1 - u)) -
        2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 +
          u ^ 9 / 9 + u ^ 11 / 11 + u ^ 13 / 13) ∧
      Real.log ((1 + u) / (1 - u)) -
        2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 +
          u ^ 9 / 9 + u ^ 11 / 11 + u ^ 13 / 13) ≤ (49 / 360) * u ^ 15 := by
  set g : ℝ → ℝ := fun x ↦
    Real.log (1 + x) - Real.log (1 - x) -
      2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9 + x ^ 11 / 11 + x ^ 13 / 13)
  have hg_eq : ∀ x ∈ Icc (0 : ℝ) (1 / 7),
      g x = Real.log ((1 + x) / (1 - x)) -
        2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9 + x ^ 11 / 11 + x ^ 13 / 13) := by
    intro x hx
    simp only [g]
    rw [Real.log_div (by linarith [hx.1]) (by linarith [hx.2])]
  have hg_deriv : ∀ x ∈ Icc (0 : ℝ) (1 / 7),
      HasDerivAt g (2 * x ^ 14 / (1 - x ^ 2)) x := by
    intro x hx
    have h1p : (1 + x : ℝ) ≠ 0 := by linarith [hx.1]
    have h1m : (1 - x : ℝ) ≠ 0 := by linarith [hx.2]
    have hlog1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log h1p
    have hlog2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1 / (1 - x)) x := by
      simpa using ((hasDerivAt_id x).const_sub 1).log h1m
    have d1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
    have d3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x := by
      convert (hasDerivAt_pow 3 x).div_const 3 using 1; norm_num
    have d5 : HasDerivAt (fun t : ℝ ↦ t ^ 5 / 5) (x ^ 4) x := by
      convert (hasDerivAt_pow 5 x).div_const 5 using 1; norm_num
    have d7 : HasDerivAt (fun t : ℝ ↦ t ^ 7 / 7) (x ^ 6) x := by
      convert (hasDerivAt_pow 7 x).div_const 7 using 1; norm_num
    have d9 : HasDerivAt (fun t : ℝ ↦ t ^ 9 / 9) (x ^ 8) x := by
      convert (hasDerivAt_pow 9 x).div_const 9 using 1; norm_num
    have d11 : HasDerivAt (fun t : ℝ ↦ t ^ 11 / 11) (x ^ 10) x := by
      convert (hasDerivAt_pow 11 x).div_const 11 using 1; norm_num
    have d13 : HasDerivAt (fun t : ℝ ↦ t ^ 13 / 13) (x ^ 12) x := by
      convert (hasDerivAt_pow 13 x).div_const 13 using 1; norm_num
    have hpoly := ((((((d1.fun_add d3).fun_add d5).fun_add d7).fun_add d9).fun_add d11).fun_add
      d13).const_mul 2
    have hsub := (hlog1.fun_sub hlog2).fun_sub hpoly
    convert hsub using 1
    have h1m2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    field_simp [h1p, h1m, h1m2]
    ring
  have hlo : 0 ≤ g u := nonneg_of_hasDerivAt_nonneg (by norm_num) (by norm_num [g]) hg_deriv
    (fun x hx ↦ div_nonneg (by positivity) (by nlinarith [hx.1, hx.2])) u ⟨hu0, hu7⟩
  have hhi_fn : 0 ≤ (49 / 360) * u ^ 15 - g u := by
    refine nonneg_of_hasDerivAt_nonneg (f := fun t ↦ (49 / 360 : ℝ) * t ^ 15 - g t)
      (f' := fun t ↦ (49 / 24 : ℝ) * t ^ 14 - 2 * t ^ 14 / (1 - t ^ 2))
      (by norm_num) (by norm_num [g]) (fun x hx ↦ ?_) (fun x hx ↦ ?_) u ⟨hu0, hu7⟩
    · have hp15 : HasDerivAt (fun t : ℝ ↦ (49 / 360 : ℝ) * t ^ 15) ((49 / 24 : ℝ) * x ^ 14) x := by
        convert (hasDerivAt_pow 15 x).const_mul (49 / 360 : ℝ) using 1; ring
      exact hp15.fun_sub (hg_deriv x hx)
    · have h1m2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hnum : 0 ≤ 1 - 49 * x ^ 2 := by nlinarith [hx.1, hx.2]
      have heq : (49 / 24 : ℝ) * x ^ 14 - 2 * x ^ 14 / (1 - x ^ 2) =
          x ^ 14 * (1 - 49 * x ^ 2) / (24 * (1 - x ^ 2)) := by
        field_simp [h1m2.ne']; ring
      rw [heq]; positivity
  have hgu := hg_eq u ⟨hu0, hu7⟩
  constructor <;> linarith

/-- Verified two-sided bound for `atanh2Nat num den` when `0 < den` and `7 * num ≤ den`. -/
theorem atanh2Nat_bounds {num den : ℕ} (hden : 0 < den) (h7 : 7 * num ≤ den) :
    Real.log ((1 + (num : ℝ) / (den : ℝ)) / (1 - (num : ℝ) / (den : ℝ))) -
        8 / (signSL : ℝ) ≤ (atanh2Nat num den : ℝ) / (signSL : ℝ) ∧
      (atanh2Nat num den : ℝ) / (signSL : ℝ) ≤
        Real.log ((1 + (num : ℝ) / (den : ℝ)) / (1 - (num : ℝ) / (den : ℝ))) := by
  set u : ℝ := (num : ℝ) / (den : ℝ)
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hSL : (0 : ℝ) < (signSL : ℝ) := by norm_num [signSL]
  have hu0 : 0 ≤ u := by positivity
  have hu7 : u ≤ 1 / 7 := by
    simp only [u]
    rw [div_le_div_iff₀ hdenR (by norm_num : (0 : ℝ) < 7)]
    have h7R : 7 * (num : ℝ) ≤ (den : ℝ) := by exact_mod_cast h7
    linarith
  have hser := atanh_series_bounds hu0 hu7
  have htail : (49 / 360 : ℝ) * u ^ 15 ≤ 1 / (signSL : ℝ) := by
    have hpow : u ^ 15 ≤ (1 / 7 : ℝ) ^ 15 := pow_le_pow_left₀ hu0 hu7 15
    have hnum : (49 / 360 : ℝ) * (1 / 7 : ℝ) ^ 15 ≤ 1 / (signSL : ℝ) := by norm_num [signSL]
    nlinarith
  have hterm : ∀ j : ℕ,
      2 * u ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) - 1 / (signSL : ℝ) ≤
        (((2 * signSL * num ^ (2 * j + 1)) /
          ((2 * j + 1) * den ^ (2 * j + 1)) : ℕ) : ℝ) / (signSL : ℝ) ∧
      (((2 * signSL * num ^ (2 * j + 1)) /
        ((2 * j + 1) * den ^ (2 * j + 1)) : ℕ) : ℝ) / (signSL : ℝ) ≤
        2 * u ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) := by
    intro j
    set qj := (2 * j + 1) * den ^ (2 * j + 1)
    set pj := num ^ (2 * j + 1)
    have hqj_pos : 0 < qj := by positivity
    have hle := natDiv_real_le (2 * signSL * pj) qj
    have hgt := natDiv_real_gt (2 * signSL * pj) hqj_pos
    have hrat : ((2 * signSL * pj : ℕ) : ℝ) / (qj : ℝ) =
        (signSL : ℝ) * (2 * u ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) := by
      simp only [pj, qj, u, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_pow]
      have h1 : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : (den : ℝ) ^ (2 * j + 1) ≠ 0 := by positivity
      field_simp [h1, h2]
    rw [hrat] at hle hgt
    constructor
    · rw [le_div_iff₀ hSL, sub_mul, div_mul_cancel₀ _ hSL.ne']; linarith
    · rw [div_le_iff₀ hSL]; linarith
  have h0 := hterm 0; have h1 := hterm 1; have h2 := hterm 2; have h3 := hterm 3
  have h4 := hterm 4; have h5 := hterm 5; have h6 := hterm 6
  simp only [Nat.mul_zero, zero_add, pow_one, one_mul, Nat.cast_one, div_one] at h0
  simp only [show 2 * 1 + 1 = 3 by rfl, Nat.cast_ofNat] at h1
  simp only [show 2 * 2 + 1 = 5 by rfl, Nat.cast_ofNat] at h2
  simp only [show 2 * 3 + 1 = 7 by rfl, Nat.cast_ofNat] at h3
  simp only [show 2 * 4 + 1 = 9 by rfl, Nat.cast_ofNat] at h4
  simp only [show 2 * 5 + 1 = 11 by rfl, Nat.cast_ofNat] at h5
  simp only [show 2 * 6 + 1 = 13 by rfl, Nat.cast_ofNat] at h6
  have hatanh_eq : atanh2Nat num den =
      (2 * signSL * num) / den +
      (2 * signSL * num ^ 3) / (3 * den ^ 3) +
      (2 * signSL * num ^ 5) / (5 * den ^ 5) +
      (2 * signSL * num ^ 7) / (7 * den ^ 7) +
      (2 * signSL * num ^ 9) / (9 * den ^ 9) +
      (2 * signSL * num ^ 11) / (11 * den ^ 11) +
      (2 * signSL * num ^ 13) / (13 * den ^ 13) := by
    simp only [atanh2Nat]
    have e3 : num * (num * num) = num ^ 3 := by ring
    have e4 : den * (den * den) = den ^ 3 := by ring
    have e5 : num * (num * num) * (num * num) = num ^ 5 := by ring
    have e6 : den * (den * den) * (den * den) = den ^ 5 := by ring
    have e7 : num * (num * num) * (num * num) * (num * num) = num ^ 7 := by ring
    have e8 : den * (den * den) * (den * den) * (den * den) = den ^ 7 := by ring
    have e9 : num * (num * num) * (num * num) * (num * num) * (num * num) = num ^ 9 := by ring
    have e10 : den * (den * den) * (den * den) * (den * den) * (den * den) = den ^ 9 := by ring
    have e11 : num * (num * num) * (num * num) * (num * num) * (num * num) * (num * num) =
        num ^ 11 := by ring
    have e12 : den * (den * den) * (den * den) * (den * den) * (den * den) * (den * den) =
        den ^ 11 := by ring
    have e13 : num * (num * num) * (num * num) * (num * num) * (num * num) * (num * num) *
        (num * num) = num ^ 13 := by ring
    have e14 : den * (den * den) * (den * den) * (den * den) * (den * den) * (den * den) *
        (den * den) = den ^ 13 := by ring
    rw [e13, e14, e11, e12, e9, e10, e7, e8, e5, e6, e3, e4]
  have hcast : (atanh2Nat num den : ℝ) / (signSL : ℝ) =
      ((2 * signSL * num / den : ℕ) : ℝ) / (signSL : ℝ) +
      ((2 * signSL * num ^ 3 / (3 * den ^ 3) : ℕ) : ℝ) / (signSL : ℝ) +
      ((2 * signSL * num ^ 5 / (5 * den ^ 5) : ℕ) : ℝ) / (signSL : ℝ) +
      ((2 * signSL * num ^ 7 / (7 * den ^ 7) : ℕ) : ℝ) / (signSL : ℝ) +
      ((2 * signSL * num ^ 9 / (9 * den ^ 9) : ℕ) : ℝ) / (signSL : ℝ) +
      ((2 * signSL * num ^ 11 / (11 * den ^ 11) : ℕ) : ℝ) / (signSL : ℝ) +
      ((2 * signSL * num ^ 13 / (13 * den ^ 13) : ℕ) : ℝ) / (signSL : ℝ) := by
    rw [hatanh_eq]; push_cast; ring
  have h8 : (8 : ℝ) / (signSL : ℝ) = 8 * (1 / (signSL : ℝ)) := by ring
  rw [hcast]
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2,
    h4.1, h4.2, h5.1, h5.2, h6.1, h6.2, hser.1, hser.2, htail, h8]

/-- Verified error bound for `signLog43L`. -/
theorem signLog43L_bounds :
    Real.log (4 / 3) - 8 / (signSL : ℝ) ≤ (signLog43L : ℝ) / (signSL : ℝ) ∧
      (signLog43L : ℝ) / (signSL : ℝ) ≤ Real.log (4 / 3) := by
  have h := atanh2Nat_bounds (num := 1) (den := 7) (by norm_num) (by norm_num)
  have hrat : (1 + ((1 : ℕ) : ℝ) / ((7 : ℕ) : ℝ)) / (1 - ((1 : ℕ) : ℝ) / ((7 : ℕ) : ℝ)) = 4 / 3 :=
    by norm_num
  rw [hrat] at h
  exact h

/-- Verified error bound for `signLog98L`. -/
theorem signLog98L_bounds :
    Real.log (9 / 8) - 8 / (signSL : ℝ) ≤ (signLog98L : ℝ) / (signSL : ℝ) ∧
      (signLog98L : ℝ) / (signSL : ℝ) ≤ Real.log (9 / 8) := by
  have h := atanh2Nat_bounds (num := 1) (den := 17) (by norm_num) (by norm_num)
  have hrat : (1 + ((1 : ℕ) : ℝ) / ((17 : ℕ) : ℝ)) / (1 - ((1 : ℕ) : ℝ) / ((17 : ℕ) : ℝ)) =
      9 / 8 := by norm_num
  rw [hrat] at h
  exact h

/-- Verified error bound for `signLog2L`. -/
theorem signLog2L_bounds :
    Real.log 2 - 24 / (signSL : ℝ) ≤ (signLog2L : ℝ) / (signSL : ℝ) ∧
      (signLog2L : ℝ) / (signSL : ℝ) ≤ Real.log 2 := by
  have h43 := signLog43L_bounds
  have h98 := signLog98L_bounds
  have hlog2 : 2 * Real.log (4 / 3) + Real.log (9 / 8) = Real.log 2 := by
    have h1 : (2 : ℝ) * Real.log (4 / 3) = Real.log ((4 / 3 : ℝ) ^ 2) := by
      rw [Real.log_pow]; norm_num
    rw [h1, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hcast : (signLog2L : ℝ) / (signSL : ℝ) =
      2 * ((signLog43L : ℝ) / (signSL : ℝ)) + (signLog98L : ℝ) / (signSL : ℝ) := by
    simp only [signLog2L, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
  have h24 : 2 * (8 / (signSL : ℝ)) + 8 / (signSL : ℝ) = 24 / (signSL : ℝ) := by ring
  rw [hcast]
  constructor <;> linarith [h43.1, h43.2, h98.1, h98.2, hlog2, h24]

/-- Verified error bound for `signLog2PiL`. -/
theorem abs_signLog2PiL_sub_log_two_pi :
    |(signLog2PiL : ℝ) / (signSL : ℝ) - Real.log (2 * π)| ≤ 65 / (signSL : ℝ) := by
  have h2 := signLog2L_bounds
  have h43 := signLog43L_bounds
  have hat := atanh2Nat_bounds (num := 3 * signPiL - 8 * signSL) (den := 3 * signPiL + 8 * signSL)
    (by norm_num [signPiL, signSL]) (by norm_num [signPiL, signSL])
  have hsub_nat : ((3 * signPiL - 8 * signSL : ℕ) : ℝ) =
      3 * (signPiL : ℝ) - 8 * (signSL : ℝ) := by
    have hle : 8 * signSL ≤ 3 * signPiL := by norm_num [signPiL, signSL]
    rw [Nat.cast_sub hle]; push_cast; ring
  have hrat : (1 + ((3 * signPiL - 8 * signSL : ℕ) : ℝ) / ((3 * signPiL + 8 * signSL : ℕ) : ℝ)) /
      (1 - ((3 * signPiL - 8 * signSL : ℕ) : ℝ) / ((3 * signPiL + 8 * signSL : ℕ) : ℝ)) =
      3 * ((signPiL : ℝ) / (signSL : ℝ)) / 8 := by
    rw [hsub_nat]
    push_cast
    have h1 : (3 * (signPiL : ℝ) + 8 * (signSL : ℝ)) ≠ 0 := by norm_num [signPiL, signSL]
    have h2' : (signSL : ℝ) ≠ 0 := by norm_num [signSL]
    field_simp [h1, h2']; ring
  rw [hrat] at hat
  have hsum_log : 2 * Real.log 2 + Real.log (4 / 3) +
      Real.log (3 * ((signPiL : ℝ) / (signSL : ℝ)) / 8) =
      Real.log (2 * ((signPiL : ℝ) / (signSL : ℝ))) := by
    have hpos : (0 : ℝ) < (signPiL : ℝ) / (signSL : ℝ) := by norm_num [signPiL, signSL]
    have h1 : 2 * Real.log 2 = Real.log (2 ^ 2) := by rw [Real.log_pow]; norm_num
    rw [h1, ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by positivity)]
    congr 1; ring
  have hpi_err : |Real.log (2 * ((signPiL : ℝ) / (signSL : ℝ))) - Real.log (2 * π)| ≤
      1 / (signSL : ℝ) := by
    have hpi_pos : (0 : ℝ) < π := Real.pi_pos
    have hpL_pos : (0 : ℝ) < (signPiL : ℝ) / (signSL : ℝ) := by norm_num [signPiL, signSL]
    rw [← Real.log_div (by positivity) (by positivity)]
    have hsimp : 2 * ((signPiL : ℝ) / (signSL : ℝ)) / (2 * π) =
        ((signPiL : ℝ) / (signSL : ℝ)) / π := by field_simp [hpi_pos.ne']
    rw [hsimp]
    have hpi_bd := abs_signPiL_sub_pi
    have hlo_pi : (3 : ℝ) < π := Real.pi_gt_three
    have h10 : 1 / (10 * (signSL : ℝ)) ≤ 3 * (1 / (signSL : ℝ)) := by norm_num [signSL]
    have hr_hi : ((signPiL : ℝ) / (signSL : ℝ)) / π ≤ 1 + 1 / (signSL : ℝ) := by
      rw [div_le_iff₀ hpi_pos]
      have h1 := (abs_le.mp hpi_bd).2
      have hSL0 : (0 : ℝ) ≤ 1 / (signSL : ℝ) := by positivity
      nlinarith
    have hlog_hi : Real.log (((signPiL : ℝ) / (signSL : ℝ)) / π) ≤ 1 / (signSL : ℝ) := by
      calc Real.log (((signPiL : ℝ) / (signSL : ℝ)) / π)
          ≤ ((signPiL : ℝ) / (signSL : ℝ)) / π - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ ≤ 1 / (signSL : ℝ) := by linarith
    have hlog_lo : -(1 / (signSL : ℝ)) ≤ Real.log (((signPiL : ℝ) / (signSL : ℝ)) / π) := by
      have hinv := Real.log_le_sub_one_of_pos
        (x := π / ((signPiL : ℝ) / (signSL : ℝ))) (by positivity)
      rw [Real.log_div hpi_pos.ne' hpL_pos.ne'] at hinv
      rw [Real.log_div hpL_pos.ne' hpi_pos.ne']
      have hinv_bd : π / ((signPiL : ℝ) / (signSL : ℝ)) - 1 ≤ 1 / (signSL : ℝ) := by
        rw [sub_le_iff_le_add, div_le_iff₀ hpL_pos]
        have h1 := (abs_le.mp hpi_bd).1
        have hpL_gt3 : (3 : ℝ) < (signPiL : ℝ) / (signSL : ℝ) := by norm_num [signPiL, signSL]
        have hSL0 : (0 : ℝ) ≤ 1 / (signSL : ℝ) := by positivity
        nlinarith
      linarith
    exact abs_le.mpr ⟨hlog_lo, hlog_hi⟩
  have hcast : (signLog2PiL : ℝ) / (signSL : ℝ) =
      2 * ((signLog2L : ℝ) / (signSL : ℝ)) + (signLog43L : ℝ) / (signSL : ℝ) +
      (atanh2Nat (3 * signPiL - 8 * signSL) (3 * signPiL + 8 * signSL) : ℝ) / (signSL : ℝ) := by
    simp only [signLog2PiL, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
  have h65 : 2 * (24 / (signSL : ℝ)) + 8 / (signSL : ℝ) + 8 / (signSL : ℝ) + 1 / (signSL : ℝ) =
      65 / (signSL : ℝ) := by ring
  have h1le65 : (1 : ℝ) / (signSL : ℝ) ≤ 65 / (signSL : ℝ) := by norm_num [signSL]
  rw [hcast, abs_le]
  have hpe := abs_le.mp hpi_err
  constructor <;> linarith [h2.1, h2.2, h43.1, h43.2, hat.1, hat.2, hsum_log, hpe.1, hpe.2,
    h65, h1le65]

/-- Specification of `findExp p q`: returns `(e, q * 2 ^ e)` with `e ≤ 15` and
`q * 2 ^ e ≤ p < q * 2 ^ (e + 1)` whenever `q ≤ p < 65536 * q`. -/
theorem findExp_spec {p q : ℕ} (hle : q ≤ p) (hlt : p < 65536 * q) :
    let res := findExp p q
    res.1 ≤ 15 ∧ res.2 = q * 2 ^ res.1 ∧ res.2 ≤ p ∧ p < 2 * res.2 := by
  simp only [findExp]
  split_ifs <;> refine ⟨by omega, by ring, by omega, by omega⟩

/-- Verified error bound for `logRatNat p q` on `0 < q ≤ p < 65536 * q`. -/
theorem abs_logRatNat_sub_log {p q : ℕ} (hq : 0 < q) (hle : q ≤ p) (hlt : p < 65536 * q) :
    |(logRatNat p q : ℝ) / (signSL : ℝ) - Real.log ((p : ℝ) / (q : ℝ))| ≤ 400 / (signSL : ℝ) := by
  have hfe := findExp_spec hle hlt
  set e := (findExp p q).1
  set q2 := (findExp p q).2
  have he15 : e ≤ 15 := hfe.1
  have hq2_eq : q2 = q * 2 ^ e := hfe.2.1
  have hq2_le : q2 ≤ p := hfe.2.2.1
  have hp_lt : p < 2 * q2 := hfe.2.2.2
  have hq2_pos : 0 < q2 := by rw [hq2_eq]; positivity
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq2_R : (q2 : ℝ) = (q : ℝ) * (2 : ℝ) ^ e := by exact_mod_cast hq2_eq
  have hq2_posR : (0 : ℝ) < (q2 : ℝ) := Nat.cast_pos.mpr hq2_pos
  have hSL : (0 : ℝ) < (signSL : ℝ) := by norm_num [signSL]
  have h2 := signLog2L_bounds
  have h43 := signLog43L_bounds
  have heR : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
  have he15R : (e : ℝ) ≤ 15 := by exact_mod_cast he15
  have he_mul_lo : (0 : ℝ) ≤ (e : ℝ) * (Real.log 2 - (signLog2L : ℝ) / (signSL : ℝ)) :=
    mul_nonneg heR (by linarith [h2.2])
  have he_mul_hi : (e : ℝ) * (Real.log 2 - (signLog2L : ℝ) / (signSL : ℝ)) ≤
      360 / (signSL : ℝ) := by
    calc (e : ℝ) * (Real.log 2 - (signLog2L : ℝ) / (signSL : ℝ))
        ≤ 15 * (24 / (signSL : ℝ)) :=
          mul_le_mul he15R (by linarith [h2.1]) (by linarith [h2.2]) (by norm_num)
      _ = 360 / (signSL : ℝ) := by ring
  have h360_8 : (360 : ℝ) / (signSL : ℝ) + 8 / (signSL : ℝ) ≤ 400 / (signSL : ℝ) := by
    norm_num [signSL]
  have h360_16 : (360 : ℝ) / (signSL : ℝ) + 8 / (signSL : ℝ) + 8 / (signSL : ℝ) ≤
      400 / (signSL : ℝ) := by norm_num [signSL]
  have h360_24 : (360 : ℝ) / (signSL : ℝ) + 24 / (signSL : ℝ) ≤ 400 / (signSL : ℝ) := by
    norm_num [signSL]
  have h8_400 : (8 : ℝ) / (signSL : ℝ) ≤ 400 / (signSL : ℝ) := by norm_num [signSL]
  have hlog_split : Real.log ((p : ℝ) / (q : ℝ)) =
      (e : ℝ) * Real.log 2 + Real.log ((p : ℝ) / (q2 : ℝ)) := by
    rw [hq2_R, ← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp [hq_pos.ne']
  have hbody : logRatNat p q =
      if 3 * p ≤ 4 * q2 then e * signLog2L + atanh2Nat (p - q2) (p + q2)
      else if 9 * p ≤ 16 * q2 then
        e * signLog2L + signLog43L + atanh2Nat (3 * p - 4 * q2) (3 * p + 4 * q2)
      else (e + 1) * signLog2L - atanh2Nat (2 * q2 - p) (2 * q2 + p) := rfl
  rw [hbody]
  clear hbody hfe
  clear_value e q2
  split_ifs with hc1 hc2
  · have hat := atanh2Nat_bounds (num := p - q2) (den := p + q2) (by omega) (by omega)
    have hrat : (1 + ((p - q2 : ℕ) : ℝ) / ((p + q2 : ℕ) : ℝ)) /
        (1 - ((p - q2 : ℕ) : ℝ) / ((p + q2 : ℕ) : ℝ)) = (p : ℝ) / (q2 : ℝ) := by
      rw [Nat.cast_sub hq2_le, Nat.cast_add]
      field_simp [(by positivity : (p : ℝ) + (q2 : ℝ) ≠ 0), hq2_posR.ne']; ring
    rw [hrat] at hat
    have hcast : ((e * signLog2L + atanh2Nat (p - q2) (p + q2) : ℕ) : ℝ) / (signSL : ℝ) =
        (e : ℝ) * ((signLog2L : ℝ) / (signSL : ℝ)) +
          (atanh2Nat (p - q2) (p + q2) : ℝ) / (signSL : ℝ) := by push_cast; ring
    have he_diff : (e : ℝ) * ((signLog2L : ℝ) / (signSL : ℝ)) - (e : ℝ) * Real.log 2 =
        -((e : ℝ) * (Real.log 2 - (signLog2L : ℝ) / (signSL : ℝ))) := by ring
    rw [hcast, hlog_split, abs_le]
    constructor <;> linarith [he_mul_lo, he_mul_hi, he_diff, hat.1, hat.2, h360_8, h8_400]
  · have hat := atanh2Nat_bounds (num := 3 * p - 4 * q2) (den := 3 * p + 4 * q2)
      (by omega) (by omega)
    have hrat : (1 + ((3 * p - 4 * q2 : ℕ) : ℝ) / ((3 * p + 4 * q2 : ℕ) : ℝ)) /
        (1 - ((3 * p - 4 * q2 : ℕ) : ℝ) / ((3 * p + 4 * q2 : ℕ) : ℝ)) =
        3 * (p : ℝ) / (4 * (q2 : ℝ)) := by
      rw [Nat.cast_sub (by omega : 4 * q2 ≤ 3 * p), Nat.cast_add]
      push_cast
      field_simp [(by positivity : 3 * (p : ℝ) + 4 * (q2 : ℝ) ≠ 0), hq2_posR.ne']; ring
    rw [hrat] at hat
    have hlog43 : Real.log (4 / 3) + Real.log (3 * (p : ℝ) / (4 * (q2 : ℝ))) =
        Real.log ((p : ℝ) / (q2 : ℝ)) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
    have hcast : ((e * signLog2L + signLog43L +
        atanh2Nat (3 * p - 4 * q2) (3 * p + 4 * q2) : ℕ) : ℝ) / (signSL : ℝ) =
        (e : ℝ) * ((signLog2L : ℝ) / (signSL : ℝ)) + (signLog43L : ℝ) / (signSL : ℝ) +
          (atanh2Nat (3 * p - 4 * q2) (3 * p + 4 * q2) : ℝ) / (signSL : ℝ) := by push_cast; ring
    have he_diff : (e : ℝ) * ((signLog2L : ℝ) / (signSL : ℝ)) - (e : ℝ) * Real.log 2 =
        -((e : ℝ) * (Real.log 2 - (signLog2L : ℝ) / (signSL : ℝ))) := by ring
    rw [hcast, hlog_split, ← hlog43, abs_le]
    constructor <;> linarith [he_mul_lo, he_mul_hi, he_diff, h43.1, h43.2, hat.1, hat.2,
      h360_16, h8_400]
  · have hat := atanh2Nat_bounds (num := 2 * q2 - p) (den := 2 * q2 + p)
      (by omega) (by omega)
    have hrat : (1 + ((2 * q2 - p : ℕ) : ℝ) / ((2 * q2 + p : ℕ) : ℝ)) /
        (1 - ((2 * q2 - p : ℕ) : ℝ) / ((2 * q2 + p : ℕ) : ℝ)) =
        2 * (q2 : ℝ) / (p : ℝ) := by
      rw [Nat.cast_sub (by omega : p ≤ 2 * q2), Nat.cast_add]
      push_cast
      field_simp [(by positivity : 2 * (q2 : ℝ) + (p : ℝ) ≠ 0), hp_pos.ne']; ring
    rw [hrat] at hat
    have hlog_inv : Real.log 2 - Real.log (2 * (q2 : ℝ) / (p : ℝ)) =
        Real.log ((p : ℝ) / (q2 : ℝ)) := by
      rw [← Real.log_div (by norm_num) (by positivity)]
      congr 1; field_simp [hp_pos.ne', hq2_posR.ne']
    have hge_nat : atanh2Nat (2 * q2 - p) (2 * q2 + p) ≤ (e + 1) * signLog2L := by
      have hlog_lt : Real.log (2 * (q2 : ℝ) / (p : ℝ)) < Real.log (4 / 3) := by
        apply Real.log_lt_log (by positivity)
        have h9 : (16 : ℝ) * (q2 : ℝ) < 9 * (p : ℝ) := by
          exact_mod_cast (by omega : 16 * q2 < 9 * p)
        rw [div_lt_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 3)]; linarith
      have hlog43_lt : Real.log (4 / 3) < Real.log 2 - 24 / (signSL : ℝ) := by
        have h1 : Real.log (4 / 3) ≤ 1 / 3 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
        have h2' := Real.log_two_gt_d9
        have h3 : (24 : ℝ) / (signSL : ℝ) < 1 / 100 := by norm_num [signSL]
        linarith
      have hsub_lt : (atanh2Nat (2 * q2 - p) (2 * q2 + p) : ℝ) / (signSL : ℝ) ≤
          (signLog2L : ℝ) / (signSL : ℝ) := by linarith [hat.2, h2.1, hlog_lt, hlog43_lt]
      have h1 : atanh2Nat (2 * q2 - p) (2 * q2 + p) ≤ signLog2L := by
        exact_mod_cast (div_le_div_iff_of_pos_right hSL).mp hsub_lt
      exact h1.trans (Nat.le_mul_of_pos_left _ (by omega))
    have hcast : (((e + 1) * signLog2L - atanh2Nat (2 * q2 - p) (2 * q2 + p) : ℕ) : ℝ) /
        (signSL : ℝ) =
        ((e : ℝ) + 1) * ((signLog2L : ℝ) / (signSL : ℝ)) -
          (atanh2Nat (2 * q2 - p) (2 * q2 + p) : ℝ) / (signSL : ℝ) := by
      rw [Nat.cast_sub hge_nat]; push_cast; ring
    have he_diff : ((e : ℝ) + 1) * ((signLog2L : ℝ) / (signSL : ℝ)) -
        ((e : ℝ) + 1) * Real.log 2 =
        -((e : ℝ) * (Real.log 2 - (signLog2L : ℝ) / (signSL : ℝ))) -
          (Real.log 2 - (signLog2L : ℝ) / (signSL : ℝ)) := by ring
    rw [hcast, hlog_split, ← hlog_inv, abs_le]
    constructor <;> linarith [he_mul_lo, he_mul_hi, he_diff, h2.1, h2.2, hat.1, hat.2,
      h360_24, h8_400]

/-! ### 4. Verified bounds for `expNegNat` and `thetaShiftNat` -/

private lemma exp_neg_taylor_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 +
        x ^ 6 / 720 - x ^ 7 / 5040 + x ^ 8 / 40320 - x ^ 9 / 362880 + x ^ 10 / 3628800) -
        Real.exp (-x) ∧
      (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 +
        x ^ 6 / 720 - x ^ 7 / 5040 + x ^ 8 / 40320 - x ^ 9 / 362880 + x ^ 10 / 3628800) -
        Real.exp (-x) ≤ x ^ 11 / 39916800 := by
  set P10 : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 +
    t ^ 6 / 720 - t ^ 7 / 5040 + t ^ 8 / 40320 - t ^ 9 / 362880 + t ^ 10 / 3628800
  have hP10_d : ∀ t : ℝ, HasDerivAt P10
      (-1 + t - t ^ 2 / 2 + t ^ 3 / 6 - t ^ 4 / 24 + t ^ 5 / 120 -
        t ^ 6 / 720 + t ^ 7 / 5040 - t ^ 8 / 40320 + t ^ 9 / 362880) t := by
    intro t
    have d0 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 t := hasDerivAt_const t 1
    have d1 : HasDerivAt (fun u : ℝ ↦ u) 1 t := hasDerivAt_id t
    have d2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; norm_num
    have d3 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 6) (t ^ 2 / 2) t := by
      convert (hasDerivAt_pow 3 t).div_const 6 using 1; norm_num; ring
    have d4 : HasDerivAt (fun u : ℝ ↦ u ^ 4 / 24) (t ^ 3 / 6) t := by
      convert (hasDerivAt_pow 4 t).div_const 24 using 1; norm_num; ring
    have d5 : HasDerivAt (fun u : ℝ ↦ u ^ 5 / 120) (t ^ 4 / 24) t := by
      convert (hasDerivAt_pow 5 t).div_const 120 using 1; norm_num; ring
    have d6 : HasDerivAt (fun u : ℝ ↦ u ^ 6 / 720) (t ^ 5 / 120) t := by
      convert (hasDerivAt_pow 6 t).div_const 720 using 1; norm_num; ring
    have d7 : HasDerivAt (fun u : ℝ ↦ u ^ 7 / 5040) (t ^ 6 / 720) t := by
      convert (hasDerivAt_pow 7 t).div_const 5040 using 1; norm_num; ring
    have d8 : HasDerivAt (fun u : ℝ ↦ u ^ 8 / 40320) (t ^ 7 / 5040) t := by
      convert (hasDerivAt_pow 8 t).div_const 40320 using 1; norm_num; ring
    have d9 : HasDerivAt (fun u : ℝ ↦ u ^ 9 / 362880) (t ^ 8 / 40320) t := by
      convert (hasDerivAt_pow 9 t).div_const 362880 using 1; norm_num; ring
    have d10 : HasDerivAt (fun u : ℝ ↦ u ^ 10 / 3628800) (t ^ 9 / 362880) t := by
      convert (hasDerivAt_pow 10 t).div_const 3628800 using 1; norm_num; ring
    have h := (((((((((d0.fun_sub d1).fun_add d2).fun_sub d3).fun_add d4).fun_sub d5).fun_add
      d6).fun_sub d7).fun_add d8).fun_sub d9).fun_add d10
    convert h using 1; ring
  have hlo_e : 0 ≤ Real.exp x * P10 x - 1 := by
    refine nonneg_of_hasDerivAt_nonneg (f := fun t ↦ Real.exp t * P10 t - 1)
      (f' := fun t ↦ Real.exp t * (t ^ 10 / 3628800))
      zero_le_one (by norm_num [P10]) (fun t _ ↦ ?_) (fun t ht ↦ ?_) x ⟨hx0, hx1⟩
    · have h := ((Real.hasDerivAt_exp t).fun_mul (hP10_d t)).fun_sub (hasDerivAt_const t 1)
      convert h using 1; simp only [P10]; ring
    · have ht0 : 0 ≤ t := ht.1; positivity
  have hhi_e : 0 ≤ 1 - Real.exp x * (P10 x - x ^ 11 / 39916800) := by
    refine nonneg_of_hasDerivAt_nonneg
      (f := fun t ↦ 1 - Real.exp t * (P10 t - t ^ 11 / 39916800))
      (f' := fun t ↦ Real.exp t * (t ^ 11 / 39916800))
      zero_le_one (by norm_num [P10]) (fun t _ ↦ ?_) (fun t ht ↦ ?_) x ⟨hx0, hx1⟩
    · have d11 : HasDerivAt (fun u : ℝ ↦ u ^ 11 / 39916800) (t ^ 10 / 3628800) t := by
        convert (hasDerivAt_pow 11 t).div_const 39916800 using 1; norm_num; ring
      have h := (hasDerivAt_const t (1 : ℝ)).fun_sub
        ((Real.hasDerivAt_exp t).fun_mul ((hP10_d t).fun_sub d11))
      convert h using 1; simp only [P10]; ring
    · have ht0 : 0 ≤ t := ht.1; positivity
  have hmul_lo : Real.exp (-x) ≤ P10 x := by
    have h1 := mul_le_mul_of_nonneg_left hlo_e (Real.exp_pos (-x)).le
    rw [mul_zero, mul_sub, mul_one, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul] at h1
    linarith
  have hmul_hi : P10 x - x ^ 11 / 39916800 ≤ Real.exp (-x) := by
    have h1 := mul_le_mul_of_nonneg_left hhi_e (Real.exp_pos (-x)).le
    rw [mul_zero, mul_sub, mul_one, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul] at h1
    linarith
  dsimp only [P10] at hmul_lo hmul_hi
  exact ⟨by linarith, by linarith⟩

private lemma expNegNat_poly_err {r : ℕ} (hr7 : (r : ℝ) / (signS : ℝ) ≤ 7 / 10) :
    let r2 := (r * r) / signS; let r3 := (r2 * r) / signS; let r4 := (r2 * r2) / signS
    let r5 := (r4 * r) / signS; let r6 := (r4 * r2) / signS; let r7 := (r6 * r) / signS
    let r8 := (r4 * r4) / signS; let r9 := (r8 * r) / signS; let r10 := (r8 * r2) / signS
    let pos := signS + r2 / 2 + r4 / 24 + r6 / 720 + r8 / 40320 + r10 / 3628800
    let neg := r + r3 / 6 + r5 / 120 + r7 / 5040 + r9 / 362880
    neg ≤ pos ∧
      |((pos - neg : ℕ) : ℝ) / (signS : ℝ) - Real.exp (-((r : ℝ) / (signS : ℝ)))| ≤
        13 / (signS : ℝ) := by
  intro r2 r3 r4 r5 r6 r7 r8 r9 r10 pos neg
  have hS : (0 : ℝ) < (signS : ℝ) := by norm_num [signS]
  set x : ℝ := (r : ℝ) / (signS : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by linarith
  have hr_le : r ≤ signS := by
    have : (r : ℝ) ≤ (signS : ℝ) := (div_le_one hS).mp hx1
    exact_mod_cast this
  have hr2_le : r2 ≤ signS := mulDivS_le_S hr_le hr_le
  have hr4_le : r4 ≤ signS := mulDivS_le_S hr2_le hr2_le
  have hr2_R : (r2 : ℝ) / (signS : ℝ) ≤ 1 := (div_le_one hS).mpr (by exact_mod_cast hr2_le)
  have hr4_R : (r4 : ℝ) / (signS : ℝ) ≤ 1 := (div_le_one hS).mpr (by exact_mod_cast hr4_le)
  have hx_err : |(r : ℝ) / (signS : ℝ) - x| ≤ 0 / (signS : ℝ) := by simp [x]
  have e2 : |(r2 : ℝ) / (signS : ℝ) - x ^ 2| ≤ 1 / (signS : ℝ) := by
    convert mulDivS_err hx_err hx_err hx0 hx1 hx1 using 2 <;> ring
  have e3 : |(r3 : ℝ) / (signS : ℝ) - x ^ 3| ≤ 2 / (signS : ℝ) := by
    convert mulDivS_err e2 hx_err (sq_nonneg x) (by nlinarith) hx1 using 2 <;> ring
  have e4 : |(r4 : ℝ) / (signS : ℝ) - x ^ 4| ≤ 3 / (signS : ℝ) := by
    convert mulDivS_err e2 e2 (sq_nonneg x) (by nlinarith) hr2_R using 2 <;> ring
  have e5 : |(r5 : ℝ) / (signS : ℝ) - x ^ 5| ≤ 4 / (signS : ℝ) := by
    convert mulDivS_err e4 hx_err (by positivity) (pow_le_one₀ hx0 hx1) hx1 using 2 <;> ring
  have e6 : |(r6 : ℝ) / (signS : ℝ) - x ^ 6| ≤ 5 / (signS : ℝ) := by
    convert mulDivS_err e4 e2 (by positivity) (pow_le_one₀ hx0 hx1) hr2_R using 2 <;> ring
  have e7 : |(r7 : ℝ) / (signS : ℝ) - x ^ 7| ≤ 6 / (signS : ℝ) := by
    convert mulDivS_err e6 hx_err (by positivity) (pow_le_one₀ hx0 hx1) hx1 using 2 <;> ring
  have e8 : |(r8 : ℝ) / (signS : ℝ) - x ^ 8| ≤ 7 / (signS : ℝ) := by
    convert mulDivS_err e4 e4 (by positivity) (pow_le_one₀ hx0 hx1) hr4_R using 2 <;> ring
  have e9 : |(r9 : ℝ) / (signS : ℝ) - x ^ 9| ≤ 8 / (signS : ℝ) := by
    convert mulDivS_err e8 hx_err (by positivity) (pow_le_one₀ hx0 hx1) hx1 using 2 <;> ring
  have e10 : |(r10 : ℝ) / (signS : ℝ) - x ^ 10| ≤ 9 / (signS : ℝ) := by
    convert mulDivS_err e8 e2 (by positivity) (pow_le_one₀ hx0 hx1) hr2_R using 2 <;> ring
  have d2 := abs_le.mp (divConst_err (k := 2) (by norm_num) e2)
  have d3 := abs_le.mp (divConst_err (k := 6) (by norm_num) e3)
  have d4 := abs_le.mp (divConst_err (k := 24) (by norm_num) e4)
  have d5 := abs_le.mp (divConst_err (k := 120) (by norm_num) e5)
  have d6 := abs_le.mp (divConst_err (k := 720) (by norm_num) e6)
  have d7 := abs_le.mp (divConst_err (k := 5040) (by norm_num) e7)
  have d8 := abs_le.mp (divConst_err (k := 40320) (by norm_num) e8)
  have d9 := abs_le.mp (divConst_err (k := 362880) (by norm_num) e9)
  have d10 := abs_le.mp (divConst_err (k := 3628800) (by norm_num) e10)
  norm_num at d2 d3 d4 d5 d6 d7 d8 d9 d10
  have hsum12 : (3 / 2 : ℝ) / (signS : ℝ) + 4 / 3 / (signS : ℝ) + 9 / 8 / (signS : ℝ) +
      31 / 30 / (signS : ℝ) + 145 / 144 / (signS : ℝ) + 841 / 840 / (signS : ℝ) +
      5761 / 5760 / (signS : ℝ) + 45361 / 45360 / (signS : ℝ) +
      403201 / 403200 / (signS : ℝ) ≤ 12 / (signS : ℝ) := by norm_num [signS]
  have hdiff_bd : |((pos : ℝ) - (neg : ℝ)) / (signS : ℝ) -
      (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 +
        x ^ 6 / 720 - x ^ 7 / 5040 + x ^ 8 / 40320 - x ^ 9 / 362880 + x ^ 10 / 3628800)| ≤
      12 / (signS : ℝ) := by
    have hexp : ((pos : ℝ) - (neg : ℝ)) / (signS : ℝ) =
        1 - x + ((r2 / 2 : ℕ) : ℝ) / (signS : ℝ) - ((r3 / 6 : ℕ) : ℝ) / (signS : ℝ) +
        ((r4 / 24 : ℕ) : ℝ) / (signS : ℝ) - ((r5 / 120 : ℕ) : ℝ) / (signS : ℝ) +
        ((r6 / 720 : ℕ) : ℝ) / (signS : ℝ) - ((r7 / 5040 : ℕ) : ℝ) / (signS : ℝ) +
        ((r8 / 40320 : ℕ) : ℝ) / (signS : ℝ) - ((r9 / 362880 : ℕ) : ℝ) / (signS : ℝ) +
        ((r10 / 3628800 : ℕ) : ℝ) / (signS : ℝ) := by
      simp only [pos, neg, x, Nat.cast_add]; field_simp [hS.ne']; ring
    rw [hexp, abs_le]
    constructor <;> linarith [hsum12]
  have htay := exp_neg_taylor_bounds hx0 hx1
  have hrem : x ^ 11 / 39916800 ≤ 1 / (signS : ℝ) := by
    have hp : x ^ 11 ≤ (7 / 10 : ℝ) ^ 11 := pow_le_pow_left₀ hx0 hr7 11
    have hn : (7 / 10 : ℝ) ^ 11 / 39916800 ≤ 1 / (signS : ℝ) := by norm_num [signS]
    linarith
  have hdiff_exp : |((pos : ℝ) - (neg : ℝ)) / (signS : ℝ) - Real.exp (-x)| ≤ 13 / (signS : ℝ) := by
    have h1 := abs_le.mp hdiff_bd
    have h13 : (12 : ℝ) / (signS : ℝ) + 1 / (signS : ℝ) = 13 / (signS : ℝ) := by ring
    have h12 : (12 : ℝ) / (signS : ℝ) ≤ 13 / (signS : ℝ) := by norm_num [signS]
    rw [abs_le]; constructor <;> linarith [htay.1, htay.2, h13, h12]
  have hpos_ge_neg : neg ≤ pos := by
    have hexp_lo : (1 / 3 : ℝ) ≤ Real.exp (-x) := by
      have h1 : Real.exp (-1) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
      have h2 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 1)]
        linarith [Real.exp_one_lt_d9]
      linarith
    have h1 := (abs_le.mp hdiff_exp).1
    have h13 : (13 : ℝ) / (signS : ℝ) < 1 / 3 := by norm_num [signS]
    have hsub : (0 : ℝ) ≤ ((pos : ℝ) - (neg : ℝ)) / (signS : ℝ) := by linarith
    have hR : (neg : ℝ) ≤ (pos : ℝ) := by
      have := mul_nonneg hsub hS.le
      rw [div_mul_cancel₀ _ hS.ne'] at this; linarith
    exact_mod_cast hR
  refine ⟨hpos_ge_neg, ?_⟩
  rwa [Nat.cast_sub hpos_ge_neg]

private lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have hone : ∀ u : ℝ, 0 ≤ u → 1 - u ≤ Real.exp (-u) := fun u _ ↦ by
    linarith [Real.add_one_le_exp (-u)]
  rcases le_total a b with hab | hba
  · have hpos : 0 ≤ Real.exp (-a) - Real.exp (-b) := by
      linarith [Real.exp_le_exp.mpr (neg_le_neg hab)]
    rw [abs_of_nonneg hpos, abs_of_nonpos (by linarith)]
    have hfac : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    rw [hfac]
    have h1 : 1 - Real.exp (-(b - a)) ≤ b - a := by linarith [hone (b - a) (by linarith)]
    have h2 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.exp_pos (-a)]
  · have hneg : Real.exp (-a) - Real.exp (-b) ≤ 0 := by
      linarith [Real.exp_le_exp.mpr (neg_le_neg hba)]
    rw [abs_of_nonpos hneg, abs_of_nonneg (by linarith)]
    have hfac : Real.exp (-b) - Real.exp (-a) = Real.exp (-b) * (1 - Real.exp (-(a - b))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    rw [neg_sub, hfac]
    have h1 : 1 - Real.exp (-(a - b)) ≤ a - b := by linarith [hone (a - b) (by linarith)]
    have h2 : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.exp_pos (-b)]

/-- Verified error bound for `expNegNat yL` approximating `exp (-yL / signSL)`. -/
theorem abs_expNegNat_sub_exp (yL : ℕ) :
    |(expNegNat yL : ℝ) / (signS : ℝ) - Real.exp (-(yL : ℝ) / (signSL : ℝ))| ≤
      25 / (signS : ℝ) := by
  have hS : (0 : ℝ) < (signS : ℝ) := by norm_num [signS]
  have hSL : (0 : ℝ) < (signSL : ℝ) := by norm_num [signSL]
  have hlog2 := signLog2L_bounds
  have hlog2_pos : 0 < signLog2L := by
    have h := Real.log_two_gt_d9
    have h1 : (0 : ℝ) < (signLog2L : ℝ) / (signSL : ℝ) := by
      have : (24 : ℝ) / (signSL : ℝ) < 1 / 100 := by norm_num [signSL]
      linarith [hlog2.1]
    have hpos : (0 : ℝ) < (signLog2L : ℝ) := by
      have := mul_pos h1 hSL
      rwa [div_mul_cancel₀ _ hSL.ne'] at this
    exact Nat.cast_pos.mp hpos
  simp only [expNegNat]
  set q := yL / signLog2L
  split_ifs with hq30
  · simp only [Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_pos (Real.exp_pos _)]
    have hge : 30 * (signLog2L : ℝ) ≤ (yL : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_right signLog2L hq30).trans (Nat.div_mul_le_self yL signLog2L)
    have h20 : (20 : ℝ) ≤ (yL : ℝ) / (signSL : ℝ) := by
      have hl2 := Real.log_two_gt_d9
      have h24 : (24 : ℝ) / (signSL : ℝ) < 1 / 1000 := by norm_num [signSL]
      have hqR : 30 * ((signLog2L : ℝ) / (signSL : ℝ)) ≤ (yL : ℝ) / (signSL : ℝ) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hge hSL.le
      linarith [hlog2.1]
    calc Real.exp (-(yL : ℝ) / (signSL : ℝ))
        ≤ Real.exp (-20) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
      _ = 1 / Real.exp 20 := by rw [Real.exp_neg, one_div]
      _ ≤ 1 / ((5 / 2 : ℝ) ^ 20) := by
          gcongr
          have h2e : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          calc (5 / 2 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) h2e 20
            _ = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 25 / (signS : ℝ) := by norm_num [signS]
  · push Not at hq30
    set rem := yL % signLog2L
    set r := rem / signSPerL
    set x : ℝ := (r : ℝ) / (signS : ℝ)
    have hrem_lt : rem < signLog2L := Nat.mod_lt yL hlog2_pos
    have hSL_eq : (signSL : ℝ) = (signSPerL : ℝ) * (signS : ℝ) := by
      norm_num [signSL, signS, signSPerL]
    have hx_le07 : x ≤ 7 / 10 := by
      have h1 : x ≤ (rem : ℝ) / (signSL : ℝ) := by
        rw [hSL_eq, ← div_div]
        exact div_le_div_of_nonneg_right (natDiv_real_le rem signSPerL) hS.le
      have h2 : (rem : ℝ) / (signSL : ℝ) < (signLog2L : ℝ) / (signSL : ℝ) :=
        div_lt_div_of_pos_right (by exact_mod_cast hrem_lt) hSL
      linarith [hlog2.2, Real.log_two_lt_d9]
    have hpoly := expNegNat_poly_err hx_le07
    set r2 := (r * r) / signS; set r3 := (r2 * r) / signS; set r4 := (r2 * r2) / signS
    set r5 := (r4 * r) / signS; set r6 := (r4 * r2) / signS; set r7 := (r6 * r) / signS
    set r8 := (r4 * r4) / signS; set r9 := (r8 * r) / signS; set r10 := (r8 * r2) / signS
    set pos := signS + r2 / 2 + r4 / 24 + r6 / 720 + r8 / 40320 + r10 / 3628800
    set neg := r + r3 / 6 + r5 / 120 + r7 / 5040 + r9 / 362880
    have hpn_err : |((pos - neg : ℕ) : ℝ) / (signS : ℝ) - Real.exp (-x)| ≤ 13 / (signS : ℝ) :=
      hpoly.2
    have h2q_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
    have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
    have hdivq_le := natDiv_real_le (pos - neg) (2 ^ q)
    have hdivq_gt := natDiv_real_gt (pos - neg) (by positivity : 0 < 2 ^ q)
    have hdiv_step : |(((pos - neg) / 2 ^ q : ℕ) : ℝ) / (signS : ℝ) -
        Real.exp (-x) / (2 : ℝ) ^ q| ≤ 14 / (signS : ℝ) := by
      have hpn_div : |(((pos - neg : ℕ) : ℝ) / (signS : ℝ) - Real.exp (-x)) / (2 : ℝ) ^ q| ≤
          13 / (signS : ℝ) := by
        rw [abs_div, abs_of_pos h2q_pos]
        exact (div_le_self (abs_nonneg _) h2q_ge1).trans hpn_err
      have hfl_hi : (((pos - neg) / 2 ^ q : ℕ) : ℝ) / (signS : ℝ) ≤
          ((pos - neg : ℕ) : ℝ) / (signS : ℝ) / (2 : ℝ) ^ q := by
        have h1 : (((pos - neg) / 2 ^ q : ℕ) : ℝ) ≤ ((pos - neg : ℕ) : ℝ) / (2 : ℝ) ^ q := by
          simpa [Nat.cast_pow, Nat.cast_ofNat] using hdivq_le
        rw [div_right_comm]; exact div_le_div_of_nonneg_right h1 hS.le
      have hfl_lo : ((pos - neg : ℕ) : ℝ) / (signS : ℝ) / (2 : ℝ) ^ q - 1 / (signS : ℝ) ≤
          (((pos - neg) / 2 ^ q : ℕ) : ℝ) / (signS : ℝ) := by
        have h1 : ((pos - neg : ℕ) : ℝ) / (2 : ℝ) ^ q - 1 < (((pos - neg) / 2 ^ q : ℕ) : ℝ) := by
          simpa [Nat.cast_pow, Nat.cast_ofNat] using hdivq_gt
        rw [div_right_comm, ← sub_div]; exact div_le_div_of_nonneg_right h1.le hS.le
      have hpd := abs_le.mp hpn_div
      rw [sub_div] at hpd
      have h14 : (13 : ℝ) / (signS : ℝ) + 1 / (signS : ℝ) = 14 / (signS : ℝ) := by ring
      have h13le14 : (13 : ℝ) / (signS : ℝ) ≤ 14 / (signS : ℝ) := by norm_num [signS]
      rw [abs_le]; constructor <;> linarith [h14, h13le14]
    have hq_exp : Real.exp (-((q : ℝ) * Real.log 2 + x)) = Real.exp (-x) / (2 : ℝ) ^ q := by
      rw [neg_add, Real.exp_add, mul_comm (Real.exp (-((q : ℝ) * Real.log 2))),
        Real.exp_neg ((q : ℝ) * Real.log 2), ← div_eq_mul_inv,
        Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have harg_err : |(yL : ℝ) / (signSL : ℝ) - ((q : ℝ) * Real.log 2 + x)| ≤ 2 / (signS : ℝ) := by
      have hy_eq : (yL : ℝ) / (signSL : ℝ) =
          (q : ℝ) * ((signLog2L : ℝ) / (signSL : ℝ)) + (rem : ℝ) / (signSL : ℝ) := by
        have hdm : yL = signLog2L * q + rem := (Nat.div_add_mod yL signLog2L).symm
        have hdmR : (yL : ℝ) = (q : ℝ) * (signLog2L : ℝ) + (rem : ℝ) := by
          have : (yL : ℝ) = ((signLog2L * q + rem : ℕ) : ℝ) := congrArg Nat.cast hdm
          push_cast at this; linarith
        rw [hdmR]; ring
      have hrem_x_lo : x ≤ (rem : ℝ) / (signSL : ℝ) := by
        rw [hSL_eq, ← div_div]
        exact div_le_div_of_nonneg_right (natDiv_real_le rem signSPerL) hS.le
      have hrem_x_hi : (rem : ℝ) / (signSL : ℝ) - 1 / (signS : ℝ) ≤ x := by
        rw [hSL_eq, ← div_div, ← sub_div]
        exact div_le_div_of_nonneg_right (natDiv_real_gt rem (by norm_num [signSPerL])).le hS.le
      have hqR : (q : ℝ) ≤ 30 := by exact_mod_cast hq30.le
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have hq_lo : (0 : ℝ) ≤ (q : ℝ) * (Real.log 2 - (signLog2L : ℝ) / (signSL : ℝ)) :=
        mul_nonneg hq0 (by linarith [hlog2.2])
      have hq_hi : (q : ℝ) * (Real.log 2 - (signLog2L : ℝ) / (signSL : ℝ)) ≤ 1 / (signS : ℝ) := by
        calc (q : ℝ) * (Real.log 2 - (signLog2L : ℝ) / (signSL : ℝ))
            ≤ 30 * (24 / (signSL : ℝ)) :=
              mul_le_mul hqR (by linarith [hlog2.1]) (by linarith [hlog2.2]) (by norm_num)
          _ ≤ 1 / (signS : ℝ) := by norm_num [signSL, signS]
      have hq_diff : (q : ℝ) * ((signLog2L : ℝ) / (signSL : ℝ)) - (q : ℝ) * Real.log 2 =
          -((q : ℝ) * (Real.log 2 - (signLog2L : ℝ) / (signSL : ℝ))) := by ring
      have h2S : (1 : ℝ) / (signS : ℝ) + 1 / (signS : ℝ) = 2 / (signS : ℝ) := by ring
      have h1S : (1 : ℝ) / (signS : ℝ) ≤ 2 / (signS : ℝ) := by norm_num [signS]
      rw [hy_eq, abs_le]; constructor <;> linarith [hq_lo, hq_hi, hq_diff, hrem_x_lo, hrem_x_hi,
        h2S, h1S]
    have hexp_lip := abs_exp_neg_sub_exp_neg_le (a := (yL : ℝ) / (signSL : ℝ))
      (b := (q : ℝ) * Real.log 2 + x) (by positivity) (by positivity)
    have htri := abs_le.mp hdiv_step
    have hlip := abs_le.mp (hexp_lip.trans harg_err)
    have h25 : (14 : ℝ) / (signS : ℝ) + 2 / (signS : ℝ) ≤ 25 / (signS : ℝ) := by norm_num [signS]
    rw [hq_exp, show -((yL : ℝ) / (signSL : ℝ)) = -(yL : ℝ) / (signSL : ℝ) by ring] at hlip
    rw [abs_le]; constructor <;> linarith [h25]

/-- Verified error bound for `thetaShiftNat tNum` approximating
`thetaMain (tNum / 1024) + 8 * π`. -/
theorem abs_thetaShiftNat_sub_thetaMain {tNum : ℕ}
    (hlo : 13 * 1024 ≤ tNum) (hhi : tNum ≤ 9019 * 1024) :
    |(thetaShiftNat tNum : ℝ) / (signSL : ℝ) -
        (thetaMain ((tNum : ℝ) / 1024) + 8 * π)| ≤ 22 / (signS : ℝ) ∧
      thetaShiftNat tNum ≤ 40000 * signSL := by
  have hSL : (0 : ℝ) < (signSL : ℝ) := by norm_num [signSL]
  set t : ℝ := (tNum : ℝ) / 1024
  have ht_lo : (13 : ℝ) ≤ t := by
    have : (13 * 1024 : ℝ) ≤ (tNum : ℝ) := by exact_mod_cast hlo
    simp only [t]; linarith
  have ht_hi : t ≤ 9019 := by
    have : (tNum : ℝ) ≤ 9019 * 1024 := by exact_mod_cast hhi
    simp only [t]; linarith
  have hlt := abs_logRatNat_sub_log (p := tNum) (q := 1024) (by norm_num) (by omega) (by omega)
  simp only [Nat.cast_ofNat] at hlt
  have h2pi := abs_signLog2PiL_sub_log_two_pi
  have h465_eq : (400 : ℝ) / (signSL : ℝ) + 65 / (signSL : ℝ) = 465 / (signSL : ℝ) := by ring
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log t - Real.log (2 * π) := by
    rw [← Real.log_div (by linarith) (by positivity)]
    have h1 : (2 : ℝ) ≤ t / (2 * π) := by
      rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d20]
    have h2 : Real.log 2 ≤ Real.log (t / (2 * π)) := Real.log_le_log (by norm_num) h1
    linarith [Real.log_two_gt_d9]
  have hlt_ge_2pi : signLog2PiL ≤ logRatNat tNum 1024 := by
    have h1 := (abs_le.mp hlt).1
    have h2 := (abs_le.mp h2pi).2
    have h465 : (465 : ℝ) / (signSL : ℝ) < 1 / 2 := by norm_num [signSL]
    have hdiff : (0 : ℝ) ≤ (logRatNat tNum 1024 : ℝ) / (signSL : ℝ) -
        (signLog2PiL : ℝ) / (signSL : ℝ) := by
      simp only [t] at hlog_ge; linarith [h465_eq]
    have hR : (signLog2PiL : ℝ) ≤ (logRatNat tNum 1024 : ℝ) := by
      have := mul_nonneg hdiff hSL.le
      rw [sub_mul, div_mul_cancel₀ _ hSL.ne', div_mul_cancel₀ _ hSL.ne'] at this; linarith
    exact_mod_cast hR
  set lt := logRatNat tNum 1024
  set pos := 4 * signTwoPiL + (tNum * (lt - signLog2PiL)) / 2048
  set neg := (tNum * signSL) / 2048 + signEigPiL
  have hmul_err : |(((tNum * (lt - signLog2PiL)) / 2048 : ℕ) : ℝ) / (signSL : ℝ) -
      (t / 2) * Real.log (t / (2 * π))| ≤ 21 / (signS : ℝ) := by
    have hdiv_le := natDiv_real_le (tNum * (lt - signLog2PiL)) 2048
    have hdiv_gt := natDiv_real_gt (tNum * (lt - signLog2PiL)) (b := 2048) (by norm_num)
    have hcast_prod : ((tNum * (lt - signLog2PiL) : ℕ) : ℝ) / 2048 / (signSL : ℝ) =
        (t / 2) * ((lt : ℝ) / (signSL : ℝ) - (signLog2PiL : ℝ) / (signSL : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_sub hlt_ge_2pi]; simp only [t]; ring
    have hlog_eq : Real.log (t / (2 * π)) = Real.log t - Real.log (2 * π) :=
      Real.log_div (by linarith) (by positivity)
    have hlt' := abs_le.mp hlt
    have h2pi' := abs_le.mp h2pi
    have hdiff_abs : |((lt : ℝ) / (signSL : ℝ) - (signLog2PiL : ℝ) / (signSL : ℝ)) -
        Real.log (t / (2 * π))| ≤ 465 / (signSL : ℝ) := by
      rw [hlog_eq, abs_le]; simp only [t]; constructor <;> linarith [h465_eq]
    have hmul_abs : |(t / 2) * (((lt : ℝ) / (signSL : ℝ) - (signLog2PiL : ℝ) / (signSL : ℝ)) -
        Real.log (t / (2 * π)))| ≤ 2097000 / (signSL : ℝ) := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < t / 2)]
      calc (t / 2) * |((lt : ℝ) / (signSL : ℝ) - (signLog2PiL : ℝ) / (signSL : ℝ)) -
            Real.log (t / (2 * π))|
          ≤ (9019 / 2) * (465 / (signSL : ℝ)) :=
            mul_le_mul (by linarith) hdiff_abs (abs_nonneg _) (by norm_num)
        _ ≤ 2097000 / (signSL : ℝ) := by norm_num [signSL]
    have hlo_div : ((tNum * (lt - signLog2PiL) : ℕ) : ℝ) / 2048 / (signSL : ℝ) -
        1 / (signSL : ℝ) ≤ (((tNum * (lt - signLog2PiL)) / 2048 : ℕ) : ℝ) / (signSL : ℝ) := by
      rw [← sub_div]; exact div_le_div_of_nonneg_right hdiv_gt.le hSL.le
    have hhi_div : (((tNum * (lt - signLog2PiL)) / 2048 : ℕ) : ℝ) / (signSL : ℝ) ≤
        ((tNum * (lt - signLog2PiL) : ℕ) : ℝ) / 2048 / (signSL : ℝ) :=
      div_le_div_of_nonneg_right hdiv_le hSL.le
    rw [hcast_prod] at hlo_div hhi_div
    have h21 : (2097000 : ℝ) / (signSL : ℝ) + 1 / (signSL : ℝ) ≤ 21 / (signS : ℝ) := by
      norm_num [signSL, signS]
    have h21' : (2097000 : ℝ) / (signSL : ℝ) ≤ 21 / (signS : ℝ) := by norm_num [signSL, signS]
    have hm := abs_le.mp hmul_abs
    rw [mul_sub] at hm
    rw [abs_le]; constructor <;> linarith [h21, h21']
  have hneg_err : |(neg : ℝ) / (signSL : ℝ) - (t / 2 + π / 8)| ≤ 2 / (signSL : ℝ) := by
    have h1 := natDiv_real_le (tNum * signSL) 2048
    have h2 := natDiv_real_gt (tNum * signSL) (b := 2048) (by norm_num)
    have heig := abs_le.mp abs_signEigPiL_sub_pi_div_eight
    have hcast : (neg : ℝ) / (signSL : ℝ) =
        (((tNum * signSL) / 2048 : ℕ) : ℝ) / (signSL : ℝ) + (signEigPiL : ℝ) / (signSL : ℝ) := by
      simp only [neg, Nat.cast_add, add_div]
    have hprod : ((tNum * signSL : ℕ) : ℝ) / 2048 / (signSL : ℝ) = t / 2 := by
      simp only [t, Nat.cast_mul]; field_simp [hSL.ne']; ring
    rw [hcast, abs_le]
    have hlo' : t / 2 - 1 / (signSL : ℝ) ≤ (((tNum * signSL) / 2048 : ℕ) : ℝ) / (signSL : ℝ) := by
      rw [← hprod, ← sub_div]; exact div_le_div_of_nonneg_right h2.le hSL.le
    have hhi' : (((tNum * signSL) / 2048 : ℕ) : ℝ) / (signSL : ℝ) ≤ t / 2 := by
      rw [← hprod]; exact div_le_div_of_nonneg_right h1 hSL.le
    have h2SL : (1 : ℝ) / (signSL : ℝ) + 1 / (signSL : ℝ) = 2 / (signSL : ℝ) := by ring
    have h1SL : (1 : ℝ) / (signSL : ℝ) ≤ 2 / (signSL : ℝ) := by norm_num [signSL]
    constructor <;> linarith [h2SL, h1SL]
  have h4two := abs_le.mp abs_signTwoPiL_sub_two_pi
  have hdiff_real : |((pos : ℝ) - (neg : ℝ)) / (signSL : ℝ) - (thetaMain t + 8 * π)| ≤
      22 / (signS : ℝ) := by
    have hpos_cast : (pos : ℝ) / (signSL : ℝ) =
        4 * ((signTwoPiL : ℝ) / (signSL : ℝ)) +
        (((tNum * (lt - signLog2PiL)) / 2048 : ℕ) : ℝ) / (signSL : ℝ) := by
      simp only [pos, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
    rw [sub_div, hpos_cast, thetaMain_eq]
    have hm := abs_le.mp hmul_err
    have hn := abs_le.mp hneg_err
    have hsmall : (4 : ℝ) * (1 / (5 * (signSL : ℝ))) + 2 / (signSL : ℝ) + 21 / (signS : ℝ) ≤
        22 / (signS : ℝ) := by norm_num [signSL, signS]
    rw [abs_le]; constructor <;> linarith [hsmall]
  have htheta_lo : (15 : ℝ) ≤ thetaMain t + 8 * π := by
    rw [thetaMain_eq]
    have h1 : (1 / 2 : ℝ) ≤ Real.log (t / (2 * π)) := by
      rw [Real.log_div (by linarith) (by positivity)]; exact hlog_ge
    by_cases ht18 : t ≤ 18
    · nlinarith [ht_lo, ht18, h1, Real.pi_gt_d20]
    · push Not at ht18
      have hlog1 : (1 : ℝ) ≤ Real.log (t / (2 * π)) := by
        have hgt : Real.exp 1 ≤ t / (2 * π) := by
          rw [le_div_iff₀ (by positivity)]
          have hpi := Real.pi_lt_d20
          have he := Real.exp_one_lt_d9
          have hmul : Real.exp 1 * (2 * π) ≤ 2.72 * (2 * 3.15) :=
            mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
          linarith
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (t / (2 * π)) := Real.log_le_log (Real.exp_pos 1) hgt
      nlinarith [Real.pi_gt_d20]
  have hpos_ge_neg : neg ≤ pos := by
    have h1 := (abs_le.mp hdiff_real).1
    have h22 : (22 : ℝ) / (signS : ℝ) < 15 := by norm_num [signS]
    have hsub : (0 : ℝ) ≤ ((pos : ℝ) - (neg : ℝ)) / (signSL : ℝ) := by linarith
    have hR : (neg : ℝ) ≤ (pos : ℝ) := by
      have := mul_nonneg hsub hSL.le
      rw [div_mul_cancel₀ _ hSL.ne'] at this; linarith
    exact_mod_cast hR
  have hsub_eq : (thetaShiftNat tNum : ℝ) / (signSL : ℝ) =
      ((pos : ℝ) - (neg : ℝ)) / (signSL : ℝ) := by
    simp only [thetaShiftNat]; rw [Nat.cast_sub hpos_ge_neg]
  refine ⟨by rw [hsub_eq]; exact hdiff_real, ?_⟩
  have hhi_th : thetaMain t + 8 * π ≤ 35000 := by
    rw [thetaMain_eq]
    have hlog_ub : Real.log (t / (2 * π)) ≤ 8 := by
      have hlt_e8 : t / (2 * π) ≤ Real.exp 8 := by
        have h1 : t / (2 * π) ≤ 2000 := by
          rw [div_le_iff₀ (by positivity)]; linarith [Real.pi_gt_d20]
        have h4 : (2000 : ℝ) ≤ Real.exp 8 := by
          have h27 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          calc (2000 : ℝ) ≤ (27 / 10 : ℝ) ^ 8 := by norm_num
            _ ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) h27 8
            _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
        linarith
      calc Real.log (t / (2 * π)) ≤ Real.log (Real.exp 8) := Real.log_le_log (by positivity) hlt_e8
        _ = 8 := Real.log_exp 8
    nlinarith [Real.pi_lt_d20]
  have hub_R : (thetaShiftNat tNum : ℝ) / (signSL : ℝ) ≤ 40000 := by
    have h1 := (abs_le.mp hdiff_real).2
    have h22 : (22 : ℝ) / (signS : ℝ) < 1 := by norm_num [signS]
    linarith [hsub_eq]
  have hub_R' : (thetaShiftNat tNum : ℝ) ≤ (40000 * signSL : ℕ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact (div_le_iff₀ hSL).mp hub_R
  exact_mod_cast hub_R'

end ExplicitPrimeAbundancy
