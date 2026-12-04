module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Certified Fixed-Point Elementary Functions

This module defines (under standard Lean axioms), kernel-reducible fixed-point arithmetic (`fpS =
10^9`) and
evaluators for `exp`, `cos`, and `sin`, together with rigorous real and complex error bounds.
-/

namespace Complex

@[expose] public section

/-- Fixed-point scaling factor `10^9`. -/
def fpS : ℕ := 1000000000

/-- Fixed-point approximation to `e` scaled by `fpS`. -/
def fpE : ℕ := 2718281828

/-- Fixed-point approximation to `e⁻¹` scaled by `fpS`. -/
def fpEInv : ℕ := 367879441

/-- Fixed-point approximation to `π` scaled by `fpS`. -/
def fpPi : ℕ := 3141592654

/-- Fixed-point approximation to `2 π` scaled by `fpS`. -/
def fpTwoPi : ℕ := 6283185307

/-- Fixed-point approximation to `π / 2` scaled by `fpS`. -/
def fpHalfPi : ℕ := 1570796327

/-- Strict continuation on `ℕ` forcing kernel WHNF evaluation before reuse. -/
def strictNat {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

/-- Strict continuation on `ℤ` forcing kernel WHNF evaluation before reuse. -/
def strictInt {α : Type} (x : ℤ) (k : ℤ → α) : α :=
  match x with
  | Int.ofNat 0 => k 0
  | Int.ofNat (m + 1) => k (Int.ofNat (m + 1))
  | Int.negSucc 0 => k (-1)
  | Int.negSucc (m + 1) => k (Int.negSucc (m + 1))

/-- Fixed-point multiplication `⌊(a * b) / fpS⌋`. -/
def fpMul (a b : ℤ) : ℤ := (a * b) / (fpS : ℤ)

/-- Fixed-point complex multiplication on pairs `(re, im)` scaled by `fpS`. -/
def fpCMul (a b : ℤ × ℤ) : ℤ × ℤ :=
  match a, b with
  | (a1, a2), (b1, b2) =>
    strictInt a1 fun x1 => strictInt a2 fun x2 =>
    strictInt b1 fun y1 => strictInt b2 fun y2 =>
    (fpMul x1 y1 - fpMul x2 y2, fpMul x1 y2 + fpMul x2 y1)

/-- Horner accumulator for the exponential Maclaurin polynomial at fixed-point input `u`. -/
def expHorner (u : ℤ) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | k + 1, acc => expHorner u k ((fpS : ℤ) + fpMul u acc / ((k + 1 : ℕ) : ℤ))

/-- Fixed-point approximation to `exp (u / fpS)` for `|u| ≤ fpS`. -/
def expSmall (u : ℤ) : ℤ :=
  strictInt u fun u' => expHorner u' 12 (fpS : ℤ)

/-- Iterated fixed-point multiplication by `c`, repeated `k` times. -/
def fpMulPow (c : ℤ) : ℕ → ℤ → ℤ
  | 0, y => y
  | k + 1, y => fpMulPow c k (fpMul y c)

/-- Fixed-point approximation to `exp (x / fpS)` for `x ≥ 0` via integer-fractional splitting. -/
def expPosSplit (x : ℕ) : ℤ :=
  strictNat x fun x' => fpMulPow (fpE : ℤ) (x' / fpS) (expSmall ((x' % fpS : ℕ) : ℤ))

/-- Fixed-point approximation to `exp (-x / fpS)` for `x ≥ 0` via integer-fractional splitting. -/
def expNegSplit (x : ℕ) : ℤ :=
  strictNat x fun x' => fpMulPow (fpEInv : ℤ) (x' / fpS) (expSmall (-((x' % fpS : ℕ) : ℤ)))

/-- Fixed-point approximation to `exp (x / fpS)` for signed `x : ℤ`. -/
def expSplit (x : ℤ) : ℤ :=
  strictInt x fun x' => if 0 ≤ x' then expPosSplit x'.toNat else expNegSplit (-x').toNat

/-- Fixed-point `(cos (v / fpS), sin (v / fpS))` for small `v ≤ fpHalfPi / 2`. -/
def cosSinSmall (v : ℕ) : ℤ × ℤ :=
  strictNat v fun v' =>
  strictNat ((v' * v') / fpS) fun v2 =>
    let v2z : ℤ := (v2 : ℤ)
    let c4 : ℤ := (fpS : ℤ) - ((v2 / 56 : ℕ) : ℤ)
    let c3 : ℤ := (fpS : ℤ) - fpMul v2z c4 / 30
    let c2 : ℤ := (fpS : ℤ) - fpMul v2z c3 / 12
    let c : ℤ := (fpS : ℤ) - fpMul v2z c2 / 2
    let s4 : ℤ := (fpS : ℤ) - ((v2 / 72 : ℕ) : ℤ)
    let s3 : ℤ := (fpS : ℤ) - fpMul v2z s4 / 42
    let s2 : ℤ := (fpS : ℤ) - fpMul v2z s3 / 20
    let s1 : ℤ := (fpS : ℤ) - fpMul v2z s2 / 6
    (c, fpMul (v' : ℤ) s1)

/-- Fixed-point `(cos (u / fpS), sin (u / fpS))` on `[0, π / 2]` via one angle doubling. -/
def cosSinQuad (u : ℕ) : ℤ × ℤ :=
  match cosSinSmall (u / 2) with
  | (c, s) =>
    strictInt c fun c' =>
      (2 * fpMul c' c' - (fpS : ℤ), 2 * fpMul s c')

/-- Fixed-point `(cos (a / fpS), sin (a / fpS))` for any signed `a : ℤ` via range reduction. -/
def cosSinS (a : ℤ) : ℤ × ℤ :=
  strictNat (a % (fpTwoPi : ℤ)).toNat fun r =>
  let q := r / fpHalfPi
  match cosSinQuad (r % fpHalfPi) with
  | (c, s) =>
    if q == 0 then (c, s)
    else if q == 1 then (-s, c)
    else if q == 2 then (-c, -s)
    else (s, -c)


end

public section

/-! ### 1. Fixed-Point Interpretations and Basic Rounding Bounds -/

/-- Real value represented by a fixed-point integer `x` scaled by `fpS`. -/
@[expose] noncomputable def fpVal (x : ℤ) : ℝ := (x : ℝ) / (fpS : ℝ)

/-- Complex value represented by a fixed-point pair `(a, b)` scaled by `fpS`. -/
@[expose] noncomputable def fpCVal (p : ℤ × ℤ) : ℂ := (fpVal p.1 : ℂ) + (fpVal p.2 : ℂ) * I

/-- `strictNat` is extensionally function application. -/
@[simp] theorem strictNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : strictNat n k = k n := by
  cases n <;> rfl

/-- `strictInt` is extensionally function application. -/
@[simp] theorem strictInt_eq {α : Type} (x : ℤ) (k : ℤ → α) : strictInt x k = k x := by
  cases x with
  | ofNat n => cases n <;> rfl
  | negSucc n => cases n <;> rfl

/-- Unfolding lemma for `fpS`. -/
theorem fpS_def : fpS = 1000000000 := rfl

/-- Unfolding lemma for `fpVal`. -/
theorem fpVal_def (a : ℤ) : fpVal a = (a : ℝ) / (fpS : ℝ) := rfl

/-- Unfolding lemma for `fpCVal`. -/
theorem fpCVal_def (p : ℤ × ℤ) : fpCVal p = (fpVal p.1 : ℂ) + (fpVal p.2 : ℂ) * I := rfl

/-- Unfolding lemma for `fpMul`. -/
theorem fpMul_def (a b : ℤ) : fpMul a b = (a * b) / (fpS : ℤ) := rfl

/-- Unfolding lemma for `fpCMul`. -/
theorem fpCMul_def (a1 a2 b1 b2 : ℤ) :
    fpCMul (a1, a2) (b1, b2) =
      (fpMul a1 b1 - fpMul a2 b2, fpMul a1 b2 + fpMul a2 b1) := by
  simp [fpCMul]

/-- Base case of `expHorner`. -/
theorem expHorner_zero (u acc : ℤ) : expHorner u 0 acc = acc := rfl

/-- Step equation of `expHorner`. -/
theorem expHorner_succ (u : ℤ) (k : ℕ) (acc : ℤ) :
    expHorner u (k + 1) acc =
      expHorner u k ((fpS : ℤ) + fpMul u acc / ((k + 1 : ℕ) : ℤ)) := rfl

/-- Unfolding lemma for `expSmall`. -/
theorem expSmall_def (u : ℤ) : expSmall u = expHorner u 12 (fpS : ℤ) := by
  simp [expSmall]

/-- Base case of `fpMulPow`. -/
theorem fpMulPow_zero (c y : ℤ) : fpMulPow c 0 y = y := rfl

/-- Step equation of `fpMulPow`. -/
theorem fpMulPow_succ (c : ℤ) (k : ℕ) (y : ℤ) :
    fpMulPow c (k + 1) y = fpMulPow c k (fpMul y c) := rfl

/-- Unfolding lemma for `expPosSplit`. -/
theorem expPosSplit_def (x : ℕ) :
    expPosSplit x = fpMulPow (fpE : ℤ) (x / fpS) (expSmall ((x % fpS : ℕ) : ℤ)) := by
  simp [expPosSplit]

/-- Unfolding lemma for `expNegSplit`. -/
theorem expNegSplit_def (x : ℕ) :
    expNegSplit x = fpMulPow (fpEInv : ℤ) (x / fpS) (expSmall (-((x % fpS : ℕ) : ℤ))) := by
  simp [expNegSplit]

/-- Unfolding lemma for `expSplit`. -/
theorem expSplit_def (x : ℤ) :
    expSplit x = if 0 ≤ x then expPosSplit x.toNat else expNegSplit (-x).toNat := by
  simp [expSplit]

/-- Unfolding lemma for `cosSinSmall`. -/
theorem cosSinSmall_def (v : ℕ) :
    cosSinSmall v =
      (let v2 : ℕ := (v * v) / fpS
       let v2z : ℤ := (v2 : ℤ)
       let c4 : ℤ := (fpS : ℤ) - ((v2 / 56 : ℕ) : ℤ)
       let c3 : ℤ := (fpS : ℤ) - fpMul v2z c4 / 30
       let c2 : ℤ := (fpS : ℤ) - fpMul v2z c3 / 12
       let c : ℤ := (fpS : ℤ) - fpMul v2z c2 / 2
       let s4 : ℤ := (fpS : ℤ) - ((v2 / 72 : ℕ) : ℤ)
       let s3 : ℤ := (fpS : ℤ) - fpMul v2z s4 / 42
       let s2 : ℤ := (fpS : ℤ) - fpMul v2z s3 / 20
       let s1 : ℤ := (fpS : ℤ) - fpMul v2z s2 / 6
       (c, fpMul (v : ℤ) s1)) := by
  simp [cosSinSmall]

/-- Unfolding lemma for `cosSinQuad`. -/
theorem cosSinQuad_def (u : ℕ) :
    cosSinQuad u =
      match cosSinSmall (u / 2) with
      | (c, s) => (2 * fpMul c c - (fpS : ℤ), 2 * fpMul s c) := by
  simp [cosSinQuad]

/-- Unfolding lemma for `cosSinS`. -/
theorem cosSinS_def (a : ℤ) :
    cosSinS a =
      let r := (a % (fpTwoPi : ℤ)).toNat
      let q := r / fpHalfPi
      match cosSinQuad (r % fpHalfPi) with
      | (c, s) =>
        if q == 0 then (c, s)
        else if q == 1 then (-s, c)
        else if q == 2 then (-c, -s)
        else (s, -c) := by
  simp [cosSinS]

/-- Real value of `fpS` is positive. -/
theorem fpS_pos_real : (0 : ℝ) < (fpS : ℝ) := by norm_num [fpS]

/-- `fpVal 0 = 0`. -/
@[simp] theorem fpVal_zero : fpVal 0 = 0 := by simp [fpVal]

/-- `fpVal fpS = 1`. -/
@[simp] theorem fpVal_fpS : fpVal (fpS : ℤ) = 1 := by
  simp [fpVal, fpS]

/-- `fpVal` is additive. -/
@[simp] theorem fpVal_add (a b : ℤ) : fpVal (a + b) = fpVal a + fpVal b := by
  simp [fpVal, add_div]

/-- `fpVal` preserves subtraction. -/
@[simp] theorem fpVal_sub (a b : ℤ) : fpVal (a - b) = fpVal a - fpVal b := by
  simp [fpVal, sub_div]

/-- `fpVal` preserves negation. -/
@[simp] theorem fpVal_neg (a : ℤ) : fpVal (-a) = -fpVal a := by
  simp [fpVal, neg_div]

/-- `fpCVal` on `(0, 0)` is `0`. -/
@[simp] theorem fpCVal_zero : fpCVal (0, 0) = 0 := by simp [fpCVal]

/-- `fpCVal` is additive on pairs. -/
@[simp] theorem fpCVal_add (a b : ℤ × ℤ) :
    fpCVal (a.1 + b.1, a.2 + b.2) = fpCVal a + fpCVal b := by
  apply Complex.ext <;> simp [fpCVal]

/-- Euclidean integer division differs from real quotient by at most `1`. -/
theorem abs_intDiv_sub_le (a : ℤ) {d : ℤ} (hd : 0 < d) :
    |((a / d : ℤ) : ℝ) - (a : ℝ) / (d : ℝ)| ≤ 1 := by
  have hdm : a = d * (a / d) + a % d := (Int.mul_ediv_add_emod a d).symm
  have h0 : (0 : ℤ) ≤ a % d := Int.emod_nonneg a (ne_of_gt hd)
  have hlt : a % d < d := Int.emod_lt_of_pos a hd
  have hdmR : (a : ℝ) = (d : ℝ) * ((a / d : ℤ) : ℝ) + ((a % d : ℤ) : ℝ) := by exact_mod_cast hdm
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h0R : (0 : ℝ) ≤ ((a % d : ℤ) : ℝ) := by exact_mod_cast h0
  have hltR : ((a % d : ℤ) : ℝ) < (d : ℝ) := by exact_mod_cast hlt
  have hdiff : ((a / d : ℤ) : ℝ) - (a : ℝ) / (d : ℝ) = -(((a % d : ℤ) : ℝ) / (d : ℝ)) := by
    field_simp [hdR.ne']
    linarith
  rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg h0R hdR.le)]
  exact (div_le_one hdR).mpr hltR.le

/-- Natural division differs from real quotient by at most `1`. -/
theorem abs_natDiv_sub_le (a : ℕ) {d : ℕ} (hd : 0 < d) :
    |((a / d : ℕ) : ℝ) - (a : ℝ) / (d : ℝ)| ≤ 1 := by
  have h := abs_intDiv_sub_le (a : ℤ) (d := (d : ℤ)) (by exact_mod_cast hd)
  rw [← Int.natCast_ediv] at h
  simpa only [Int.cast_natCast] using h

/-- Fixed-point division by a positive integer incurs rounding error at most `1 / fpS`. -/
theorem abs_fpVal_intDiv_sub_le (a : ℤ) {d : ℤ} (hd : 0 < d) :
    |fpVal (a / d) - fpVal a / (d : ℝ)| ≤ 1 / (fpS : ℝ) := by
  have hS := fpS_pos_real
  have h1 := abs_intDiv_sub_le a hd
  have heq : fpVal (a / d) - fpVal a / (d : ℝ) =
      (((a / d : ℤ) : ℝ) - (a : ℝ) / (d : ℝ)) / (fpS : ℝ) := by
    simp only [fpVal]; ring
  rw [heq, abs_div, abs_of_pos hS]
  exact div_le_div_of_nonneg_right h1 hS.le

/-- Fixed-point multiplication incurs rounding error at most `1 / fpS`. -/
theorem abs_fpVal_fpMul_sub_le (a b : ℤ) :
    |fpVal (fpMul a b) - fpVal a * fpVal b| ≤ 1 / (fpS : ℝ) := by
  have hS := fpS_pos_real
  have h1 := abs_intDiv_sub_le (a * b) (d := (fpS : ℤ)) (by norm_num [fpS])
  have heq : fpVal (fpMul a b) - fpVal a * fpVal b =
      (((a * b / (fpS : ℤ) : ℤ) : ℝ) - ((a * b : ℤ) : ℝ) / (fpS : ℝ)) / (fpS : ℝ) := by
    simp only [fpVal, fpMul, Int.cast_mul]; ring
  rw [heq, abs_div, abs_of_pos hS]
  exact div_le_div_of_nonneg_right h1 hS.le

/-- Complex norm bound in terms of coordinate-wise fixed-point errors. -/
theorem norm_fpCVal_sub_le (p : ℤ × ℤ) (z : ℂ) :
    ‖fpCVal p - z‖ ≤ |fpVal p.1 - z.re| + |fpVal p.2 - z.im| := by
  calc ‖fpCVal p - z‖
      ≤ |(fpCVal p - z).re| + |(fpCVal p - z).im| := Complex.norm_le_abs_re_add_abs_im _
    _ = |fpVal p.1 - z.re| + |fpVal p.2 - z.im| := by simp [fpCVal]

/-- Fixed-point complex multiplication incurs rounding error at most `4 / fpS`. -/
theorem norm_fpCVal_fpCMul_sub_le (a b : ℤ × ℤ) :
    ‖fpCVal (fpCMul a b) - fpCVal a * fpCVal b‖ ≤ 4 / (fpS : ℝ) := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  simp only [fpCMul, strictInt_eq]
  have hre : (fpCVal (a1, a2) * fpCVal (b1, b2)).re =
      fpVal a1 * fpVal b1 - fpVal a2 * fpVal b2 := by
    simp [fpCVal]
  have him : (fpCVal (a1, a2) * fpCVal (b1, b2)).im =
      fpVal a1 * fpVal b2 + fpVal a2 * fpVal b1 := by
    simp [fpCVal]
  have h1 := abs_fpVal_fpMul_sub_le a1 b1
  have h2 := abs_fpVal_fpMul_sub_le a2 b2
  have h3 := abs_fpVal_fpMul_sub_le a1 b2
  have h4 := abs_fpVal_fpMul_sub_le a2 b1
  have h2S : 1 / (fpS : ℝ) + 1 / (fpS : ℝ) = 2 / (fpS : ℝ) := by ring
  have h4S : 2 / (fpS : ℝ) + 2 / (fpS : ℝ) = 4 / (fpS : ℝ) := by ring
  have hre_bd : |fpVal (fpMul a1 b1 - fpMul a2 b2) -
      (fpCVal (a1, a2) * fpCVal (b1, b2)).re| ≤ 2 / (fpS : ℝ) := by
    rw [hre, fpVal_sub]
    calc |fpVal (fpMul a1 b1) - fpVal (fpMul a2 b2) -
            (fpVal a1 * fpVal b1 - fpVal a2 * fpVal b2)|
        = |(fpVal (fpMul a1 b1) - fpVal a1 * fpVal b1) -
            (fpVal (fpMul a2 b2) - fpVal a2 * fpVal b2)| := by ring_nf
      _ ≤ |fpVal (fpMul a1 b1) - fpVal a1 * fpVal b1| +
            |fpVal (fpMul a2 b2) - fpVal a2 * fpVal b2| := abs_sub _ _
      _ ≤ 2 / (fpS : ℝ) := by linarith
  have him_bd : |fpVal (fpMul a1 b2 + fpMul a2 b1) -
      (fpCVal (a1, a2) * fpCVal (b1, b2)).im| ≤ 2 / (fpS : ℝ) := by
    rw [him, fpVal_add]
    calc |fpVal (fpMul a1 b2) + fpVal (fpMul a2 b1) -
            (fpVal a1 * fpVal b2 + fpVal a2 * fpVal b1)|
        = |(fpVal (fpMul a1 b2) - fpVal a1 * fpVal b2) +
            (fpVal (fpMul a2 b1) - fpVal a2 * fpVal b1)| := by ring_nf
      _ ≤ |fpVal (fpMul a1 b2) - fpVal a1 * fpVal b2| +
            |fpVal (fpMul a2 b1) - fpVal a2 * fpVal b1| := abs_add_le _ _
      _ ≤ 2 / (fpS : ℝ) := by linarith
  calc ‖fpCVal (fpMul a1 b1 - fpMul a2 b2, fpMul a1 b2 + fpMul a2 b1) -
          fpCVal (a1, a2) * fpCVal (b1, b2)‖
      ≤ |fpVal (fpMul a1 b1 - fpMul a2 b2) - (fpCVal (a1, a2) * fpCVal (b1, b2)).re| +
          |fpVal (fpMul a1 b2 + fpMul a2 b1) - (fpCVal (a1, a2) * fpCVal (b1, b2)).im| :=
        norm_fpCVal_sub_le _ _
    _ ≤ 4 / (fpS : ℝ) := by linarith

/-- Combined approximation error for fixed-point complex multiplication. -/
theorem norm_fpCMul_approx_le (a b : ℤ × ℤ) (A B : ℂ) {ea eb Ma Mb : ℝ}
    (hea : ‖fpCVal a - A‖ ≤ ea) (heb : ‖fpCVal b - B‖ ≤ eb)
    (hMa : ‖A‖ ≤ Ma) (hMb : ‖B‖ ≤ Mb) :
    ‖fpCVal (fpCMul a b) - A * B‖ ≤ 4 / (fpS : ℝ) + ea * (Mb + eb) + Ma * eb := by
  have h1 := norm_fpCVal_fpCMul_sub_le a b
  have hfb : ‖fpCVal b‖ ≤ Mb + eb := by
    calc ‖fpCVal b‖ = ‖(fpCVal b - B) + B‖ := by ring_nf
      _ ≤ ‖fpCVal b - B‖ + ‖B‖ := norm_add_le _ _
      _ ≤ Mb + eb := by linarith
  have h2 : ‖fpCVal a * fpCVal b - A * B‖ ≤ ea * (Mb + eb) + Ma * eb := by
    have hsplit : fpCVal a * fpCVal b - A * B =
        (fpCVal a - A) * fpCVal b + A * (fpCVal b - B) := by ring
    rw [hsplit]
    calc ‖(fpCVal a - A) * fpCVal b + A * (fpCVal b - B)‖
        ≤ ‖(fpCVal a - A) * fpCVal b‖ + ‖A * (fpCVal b - B)‖ := norm_add_le _ _
      _ = ‖fpCVal a - A‖ * ‖fpCVal b‖ + ‖A‖ * ‖fpCVal b - B‖ := by rw [norm_mul, norm_mul]
      _ ≤ ea * (Mb + eb) + Ma * eb := add_le_add
          (mul_le_mul hea hfb (norm_nonneg _) (by linarith [norm_nonneg (fpCVal a - A)]))
          (mul_le_mul hMa heb (norm_nonneg _) (by linarith [norm_nonneg A]))
  calc ‖fpCVal (fpCMul a b) - A * B‖
      = ‖(fpCVal (fpCMul a b) - fpCVal a * fpCVal b) + (fpCVal a * fpCVal b - A * B)‖ := by
        ring_nf
    _ ≤ ‖fpCVal (fpCMul a b) - fpCVal a * fpCVal b‖ + ‖fpCVal a * fpCVal b - A * B‖ :=
        norm_add_le _ _
    _ ≤ 4 / (fpS : ℝ) + ea * (Mb + eb) + Ma * eb := by linarith

/-! ### 2. Exponential Function Soundness -/

private lemma fpE_bounds :
    fpVal (fpE : ℤ) ≤ Real.exp 1 ∧ |fpVal (fpE : ℤ) - Real.exp 1| ≤ 1 / (fpS : ℝ) := by
  have hlo := Real.exp_one_gt_d9
  have hhi := Real.exp_one_lt_d9
  have hv : fpVal (fpE : ℤ) = 2718281828 / 1000000000 := by norm_num [fpVal, fpE, fpS]
  have hS : (1 : ℝ) / (fpS : ℝ) = 1 / 1000000000 := by norm_num [fpS]
  rw [hv, hS]
  refine ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma fpEInv_bounds :
    0 < fpVal (fpEInv : ℤ) ∧ fpVal (fpEInv : ℤ) ≤ 1 / 2 ∧
      |fpVal (fpEInv : ℤ) - Real.exp (-1)| ≤ 1 / (fpS : ℝ) := by
  have hlo := Real.exp_one_gt_d9
  have hhi := Real.exp_one_lt_d9
  have hv : fpVal (fpEInv : ℤ) = 367879441 / 1000000000 := by norm_num [fpVal, fpEInv, fpS]
  have hS : (1 : ℝ) / (fpS : ℝ) = 1 / 1000000000 := by norm_num [fpS]
  have he1 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have hinv_lo : (2.7182818286 : ℝ)⁻¹ < Real.exp (-1) := by
    rw [he1]; exact inv_strictAnti₀ (by positivity) hhi
  have hinv_hi : Real.exp (-1) < (2.7182818283 : ℝ)⁻¹ := by
    rw [he1]; exact inv_strictAnti₀ (by positivity) hlo
  rw [hv, hS]
  refine ⟨by norm_num, by norm_num, abs_le.mpr ⟨?_, ?_⟩⟩
  · have : (2.7182818283 : ℝ)⁻¹ < 367879441 / 1000000000 + 1 / 1000000000 := by norm_num
    linarith
  · have : 367879441 / 1000000000 < (2.7182818286 : ℝ)⁻¹ := by norm_num
    linarith

private noncomputable def expHornerReal (x : ℝ) : ℕ → ℝ → ℝ
  | 0, acc => acc
  | k + 1, acc => expHornerReal x k (1 + x * acc / ((k + 1 : ℕ) : ℝ))

private lemma expHornerReal_12_eq (x : ℝ) :
    expHornerReal x 12 1 = ∑ j ∈ Finset.range 13, x ^ j / (j.factorial : ℝ) := by
  simp only [expHornerReal, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.factorial]
  ring

private lemma abs_expHorner_sub_le (u : ℤ) (hu : |fpVal u| ≤ 1) (k : ℕ) :
    ∀ (acc : ℤ) (y : ℝ),
      |fpVal (expHorner u k acc) - expHornerReal (fpVal u) k y| ≤
        |fpVal acc - y| + (2 * (k : ℝ)) / (fpS : ℝ) := by
  induction k with
  | zero =>
    intro acc y
    simp [expHorner, expHornerReal]
  | succ k ih =>
    intro acc y
    simp only [expHorner, expHornerReal]
    have hstep := ih ((fpS : ℤ) + fpMul u acc / ((k + 1 : ℕ) : ℤ))
      (1 + fpVal u * y / ((k + 1 : ℕ) : ℝ))
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have h1 := abs_fpVal_intDiv_sub_le (fpMul u acc) (d := ((k + 1 : ℕ) : ℤ)) (by positivity)
    have h2 := abs_fpVal_fpMul_sub_le u acc
    have hacc_diff :
        |fpVal ((fpS : ℤ) + fpMul u acc / ((k + 1 : ℕ) : ℤ)) -
          (1 + fpVal u * y / ((k + 1 : ℕ) : ℝ))| ≤
          |fpVal acc - y| + 2 / (fpS : ℝ) := by
      rw [fpVal_add, fpVal_fpS]
      have hsplit : (1 + fpVal (fpMul u acc / ((k + 1 : ℕ) : ℤ))) -
          (1 + fpVal u * y / ((k + 1 : ℕ) : ℝ)) =
          (fpVal (fpMul u acc / ((k + 1 : ℕ) : ℤ)) - fpVal (fpMul u acc) / ((k + 1 : ℕ) : ℝ)) +
          ((fpVal (fpMul u acc) - fpVal u * fpVal acc) / ((k + 1 : ℕ) : ℝ) +
            fpVal u * (fpVal acc - y) / ((k + 1 : ℕ) : ℝ)) := by ring
      rw [hsplit]
      have hd1 : |(fpVal (fpMul u acc) - fpVal u * fpVal acc) / ((k + 1 : ℕ) : ℝ)| ≤
          1 / (fpS : ℝ) := by
        rw [abs_div, abs_of_pos hk_pos]
        exact (div_le_self (abs_nonneg _) hk_ge1).trans h2
      have hd2 : |fpVal u * (fpVal acc - y) / ((k + 1 : ℕ) : ℝ)| ≤ |fpVal acc - y| := by
        rw [abs_div, abs_mul, abs_of_pos hk_pos]
        calc |fpVal u| * |fpVal acc - y| / ((k + 1 : ℕ) : ℝ)
            ≤ |fpVal u| * |fpVal acc - y| := div_le_self (by positivity) hk_ge1
          _ ≤ 1 * |fpVal acc - y| := mul_le_mul_of_nonneg_right hu (abs_nonneg _)
          _ = |fpVal acc - y| := one_mul _
      have htri1 := abs_add_le
        (fpVal (fpMul u acc / ((k + 1 : ℕ) : ℤ)) - fpVal (fpMul u acc) / ((k + 1 : ℕ) : ℝ))
        ((fpVal (fpMul u acc) - fpVal u * fpVal acc) / ((k + 1 : ℕ) : ℝ) +
          fpVal u * (fpVal acc - y) / ((k + 1 : ℕ) : ℝ))
      have htri2 := abs_add_le
        ((fpVal (fpMul u acc) - fpVal u * fpVal acc) / ((k + 1 : ℕ) : ℝ))
        (fpVal u * (fpVal acc - y) / ((k + 1 : ℕ) : ℝ))
      simp only [Int.cast_natCast] at h1
      have h2S : 1 / (fpS : ℝ) + 1 / (fpS : ℝ) = 2 / (fpS : ℝ) := by ring
      linarith
    have h2k : (2 * ((k + 1 : ℕ) : ℝ)) / (fpS : ℝ) =
        2 / (fpS : ℝ) + (2 * (k : ℝ)) / (fpS : ℝ) := by push_cast; ring
    linarith

/-- Soundness of `expSmall`: `|fpVal (expSmall u) - exp (fpVal u)| ≤ 25 / fpS` for `|u| ≤ fpS`. -/
theorem abs_fpVal_expSmall_sub_le {u : ℤ} (hu : |fpVal u| ≤ 1) :
    |fpVal (expSmall u) - Real.exp (fpVal u)| ≤ 25 / (fpS : ℝ) := by
  simp only [expSmall, strictInt_eq]
  have h1 := abs_expHorner_sub_le u hu 12 (fpS : ℤ) 1
  rw [fpVal_fpS, sub_self, abs_zero, zero_add, expHornerReal_12_eq] at h1
  have h1' : |fpVal (expHorner u 12 (fpS : ℤ)) -
      ∑ j ∈ Finset.range 13, fpVal u ^ j / (j.factorial : ℝ)| ≤ 24 / (fpS : ℝ) := by
    convert h1 using 1; norm_num
  have h2 := Real.exp_bound hu (n := 13) (by omega)
  have h2' : |Real.exp (fpVal u) -
      ∑ j ∈ Finset.range 13, fpVal u ^ j / (j.factorial : ℝ)| ≤ 1 / (fpS : ℝ) := by
    have hpow : |fpVal u| ^ 13 ≤ 1 := pow_le_one₀ (abs_nonneg _) hu
    calc |Real.exp (fpVal u) - ∑ j ∈ Finset.range 13, fpVal u ^ j / (j.factorial : ℝ)|
        ≤ |fpVal u| ^ 13 * (((13 : ℕ).succ : ℝ) / ((Nat.factorial 13 : ℝ) * (13 : ℕ))) := h2
      _ ≤ 1 * (((13 : ℕ).succ : ℝ) / ((Nat.factorial 13 : ℝ) * (13 : ℕ))) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ ≤ 1 / (fpS : ℝ) := by norm_num [Nat.factorial, fpS]
  have htri : |fpVal (expHorner u 12 (fpS : ℤ)) - Real.exp (fpVal u)| ≤
      |fpVal (expHorner u 12 (fpS : ℤ)) - ∑ j ∈ Finset.range 13, fpVal u ^ j / (j.factorial : ℝ)| +
        |Real.exp (fpVal u) - ∑ j ∈ Finset.range 13, fpVal u ^ j / (j.factorial : ℝ)| := by
    have h := abs_sub_le (fpVal (expHorner u 12 (fpS : ℤ)))
      (∑ j ∈ Finset.range 13, fpVal u ^ j / (j.factorial : ℝ)) (Real.exp (fpVal u))
    rwa [abs_sub_comm (∑ j ∈ Finset.range 13, fpVal u ^ j / (j.factorial : ℝ))
      (Real.exp (fpVal u))] at h
  have h25 : 24 / (fpS : ℝ) + 1 / (fpS : ℝ) = 25 / (fpS : ℝ) := by ring
  linarith

private lemma abs_fpMulPow_pos_sub_le (k : ℕ) :
    ∀ (y : ℤ) (E ρ : ℝ), 1 ≤ E → 0 ≤ ρ →
      |fpVal y - E| ≤ ρ * E →
      |fpVal (fpMulPow (fpE : ℤ) k y) - Real.exp (k : ℝ) * E| ≤
        (ρ + (k : ℝ) / (fpS : ℝ)) * (Real.exp (k : ℝ) * E) := by
  induction k with
  | zero =>
    intro y E ρ _ _ hy
    simpa [fpMulPow] using hy
  | succ k ih =>
    intro y E ρ hE hρ hy
    simp only [fpMulPow]
    obtain ⟨he_le, he_err⟩ := fpE_bounds
    have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have he1_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hE' : 1 ≤ Real.exp 1 * E := by nlinarith
    have hstep : |fpVal (fpMul y (fpE : ℤ)) - Real.exp 1 * E| ≤
        (ρ + 1 / (fpS : ℝ)) * (Real.exp 1 * E) := by
      have hm := abs_fpVal_fpMul_sub_le y (fpE : ℤ)
      have hfe_nn : 0 ≤ fpVal (fpE : ℤ) := by norm_num [fpVal, fpE, fpS]
      have hsplit : fpVal (fpMul y (fpE : ℤ)) - Real.exp 1 * E =
          (fpVal (fpMul y (fpE : ℤ)) - fpVal y * fpVal (fpE : ℤ)) +
            ((fpVal y - E) * fpVal (fpE : ℤ) + E * (fpVal (fpE : ℤ) - Real.exp 1)) := by ring
      rw [hsplit]
      have ht1 := abs_add_le (fpVal (fpMul y (fpE : ℤ)) - fpVal y * fpVal (fpE : ℤ))
        ((fpVal y - E) * fpVal (fpE : ℤ) + E * (fpVal (fpE : ℤ) - Real.exp 1))
      have ht2 := abs_add_le ((fpVal y - E) * fpVal (fpE : ℤ))
        (E * (fpVal (fpE : ℤ) - Real.exp 1))
      rw [abs_mul, abs_mul, abs_of_nonneg hfe_nn, abs_of_nonneg (by linarith : 0 ≤ E)] at ht2
      have hmid : |fpVal y - E| * fpVal (fpE : ℤ) ≤ ρ * (Real.exp 1 * E) := by
        calc |fpVal y - E| * fpVal (fpE : ℤ)
            ≤ (ρ * E) * Real.exp 1 :=
              mul_le_mul hy he_le hfe_nn (by positivity)
          _ = ρ * (Real.exp 1 * E) := by ring
      have hlast : E * |fpVal (fpE : ℤ) - Real.exp 1| ≤ E / (fpS : ℝ) := by
        calc E * |fpVal (fpE : ℤ) - Real.exp 1|
            ≤ E * (1 / (fpS : ℝ)) := mul_le_mul_of_nonneg_left he_err (by linarith)
          _ = E / (fpS : ℝ) := by ring
      have h12 : 1 / (fpS : ℝ) + E / (fpS : ℝ) ≤ (1 / (fpS : ℝ)) * (Real.exp 1 * E) := by
        have hS := fpS_pos_real
        have hnum : 1 + E ≤ Real.exp 1 * E := by nlinarith
        calc 1 / (fpS : ℝ) + E / (fpS : ℝ) = (1 + E) / (fpS : ℝ) := by ring
          _ ≤ (Real.exp 1 * E) / (fpS : ℝ) := div_le_div_of_nonneg_right hnum hS.le
          _ = (1 / (fpS : ℝ)) * (Real.exp 1 * E) := by ring
      linarith
    have hrec := ih (fpMul y (fpE : ℤ)) (Real.exp 1 * E) (ρ + 1 / (fpS : ℝ)) hE'
      (by positivity) hstep
    have hexp_eq : Real.exp ((k + 1 : ℕ) : ℝ) * E = Real.exp (k : ℝ) * (Real.exp 1 * E) := by
      push_cast; rw [Real.exp_add]; ring
    rw [hexp_eq]
    convert hrec using 1
    push_cast; ring

/-- Relative error bound for `expPosSplit x` on `0 ≤ x ≤ 6 * fpS`. -/
theorem abs_fpVal_expPosSplit_sub_le {x : ℕ} (hx : x ≤ 6 * fpS) :
    |fpVal (expPosSplit x) - Real.exp ((x : ℝ) / (fpS : ℝ))| ≤
      (37 / (fpS : ℝ)) * Real.exp ((x : ℝ) / (fpS : ℝ)) := by
  simp only [expPosSplit, strictNat_eq]
  set q : ℕ := x / fpS
  set r : ℕ := x % fpS
  have hS : 0 < fpS := by norm_num [fpS]
  have hq : q ≤ 6 := by
    have : x / fpS ≤ (6 * fpS) / fpS := Nat.div_le_div_right hx
    simpa [q, Nat.mul_div_cancel _ hS] using this
  have hr_lt : r < fpS := Nat.mod_lt x hS
  have hr_bd : |fpVal (r : ℤ)| ≤ 1 := by
    rw [fpVal, Int.cast_natCast, abs_of_nonneg (by positivity)]
    exact (div_le_one fpS_pos_real).mpr (by exact_mod_cast hr_lt.le)
  have hE1 : (1 : ℝ) ≤ Real.exp (fpVal (r : ℤ)) :=
    Real.one_le_exp (by simp only [fpVal]; positivity)
  have hsmall : |fpVal (expSmall (r : ℤ)) - Real.exp (fpVal (r : ℤ))| ≤
      (25 / (fpS : ℝ)) * Real.exp (fpVal (r : ℤ)) := by
    calc |fpVal (expSmall (r : ℤ)) - Real.exp (fpVal (r : ℤ))|
        ≤ 25 / (fpS : ℝ) := abs_fpVal_expSmall_sub_le hr_bd
      _ = (25 / (fpS : ℝ)) * 1 := (mul_one _).symm
      _ ≤ (25 / (fpS : ℝ)) * Real.exp (fpVal (r : ℤ)) :=
          mul_le_mul_of_nonneg_left hE1 (by positivity)
  have hpow := abs_fpMulPow_pos_sub_le q (expSmall (r : ℤ)) (Real.exp (fpVal (r : ℤ)))
    (25 / (fpS : ℝ)) hE1 (by positivity) hsmall
  have hxeq : ((x : ℝ) / (fpS : ℝ)) = (q : ℝ) + fpVal (r : ℤ) := by
    have hdiv : x = fpS * q + r := (Nat.div_add_mod x fpS).symm
    have hdivR : (x : ℝ) = (fpS : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hdiv
    simp only [fpVal, Int.cast_natCast]
    have hSne : (fpS : ℝ) ≠ 0 := fpS_pos_real.ne'
    field_simp [hSne]
    linarith
  rw [hxeq, Real.exp_add]
  have hqR : (q : ℝ) ≤ 6 := by exact_mod_cast hq
  have hcoef : 25 / (fpS : ℝ) + (q : ℝ) / (fpS : ℝ) ≤ 37 / (fpS : ℝ) := by
    have hSpos := fpS_pos_real
    have hnum : (25 : ℝ) + (q : ℝ) ≤ 37 := by linarith
    calc 25 / (fpS : ℝ) + (q : ℝ) / (fpS : ℝ) = (25 + (q : ℝ)) / (fpS : ℝ) := by ring
      _ ≤ 37 / (fpS : ℝ) := div_le_div_of_nonneg_right hnum hSpos.le
  exact hpow.trans (mul_le_mul_of_nonneg_right hcoef (by positivity))

private lemma abs_fpMulPow_neg_sub_le (k : ℕ) :
    ∀ (y : ℤ) (E : ℝ), 0 ≤ E → E ≤ 1 →
      |fpVal y - E| ≤ 25 / (fpS : ℝ) →
      |fpVal (fpMulPow (fpEInv : ℤ) k y) - Real.exp (-(k : ℝ)) * E| ≤ 25 / (fpS : ℝ) := by
  induction k with
  | zero =>
    intro y E _ _ hy
    simpa [fpMulPow] using hy
  | succ k ih =>
    intro y E hE0 hE1 hy
    simp only [fpMulPow]
    obtain ⟨hinv_pos, hinv_half, hinv_err⟩ := fpEInv_bounds
    have he1_le1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hE'0 : 0 ≤ Real.exp (-1) * E := mul_nonneg (Real.exp_pos _).le hE0
    have hE'1 : Real.exp (-1) * E ≤ 1 := by nlinarith
    have hstep : |fpVal (fpMul y (fpEInv : ℤ)) - Real.exp (-1) * E| ≤ 25 / (fpS : ℝ) := by
      have hm := abs_fpVal_fpMul_sub_le y (fpEInv : ℤ)
      have hsplit : fpVal (fpMul y (fpEInv : ℤ)) - Real.exp (-1) * E =
          (fpVal (fpMul y (fpEInv : ℤ)) - fpVal y * fpVal (fpEInv : ℤ)) +
            ((fpVal y - E) * fpVal (fpEInv : ℤ) + E * (fpVal (fpEInv : ℤ) - Real.exp (-1))) := by
        ring
      rw [hsplit]
      have ht1 := abs_add_le (fpVal (fpMul y (fpEInv : ℤ)) - fpVal y * fpVal (fpEInv : ℤ))
        ((fpVal y - E) * fpVal (fpEInv : ℤ) + E * (fpVal (fpEInv : ℤ) - Real.exp (-1)))
      have ht2 := abs_add_le ((fpVal y - E) * fpVal (fpEInv : ℤ))
        (E * (fpVal (fpEInv : ℤ) - Real.exp (-1)))
      rw [abs_mul, abs_mul, abs_of_pos hinv_pos, abs_of_nonneg hE0] at ht2
      have hmid : |fpVal y - E| * fpVal (fpEInv : ℤ) ≤ (25 / (fpS : ℝ)) * (1 / 2) :=
        mul_le_mul hy hinv_half hinv_pos.le (by positivity)
      have hlast : E * |fpVal (fpEInv : ℤ) - Real.exp (-1)| ≤ 1 / (fpS : ℝ) := by
        calc E * |fpVal (fpEInv : ℤ) - Real.exp (-1)|
            ≤ 1 * (1 / (fpS : ℝ)) := mul_le_mul hE1 hinv_err (abs_nonneg _) zero_le_one
          _ = 1 / (fpS : ℝ) := one_mul _
      have hcomb : 1 / (fpS : ℝ) + 25 / (fpS : ℝ) * (1 / 2) + 1 / (fpS : ℝ) ≤ 25 / (fpS : ℝ) := by
        have hSpos := fpS_pos_real
        rw [show 1 / (fpS : ℝ) + 25 / (fpS : ℝ) * (1 / 2) + 1 / (fpS : ℝ) =
            (29 / 2) / (fpS : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by norm_num) hSpos.le
      linarith
    have hrec := ih (fpMul y (fpEInv : ℤ)) (Real.exp (-1) * E) hE'0 hE'1 hstep
    have hexp_eq : Real.exp (-((k + 1 : ℕ) : ℝ)) * E =
        Real.exp (-(k : ℝ)) * (Real.exp (-1) * E) := by
      push_cast; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rwa [hexp_eq]

/-- Uniform absolute error bound for `expNegSplit x` for every `x : ℕ`. -/
theorem abs_fpVal_expNegSplit_sub_le (x : ℕ) :
    |fpVal (expNegSplit x) - Real.exp (-((x : ℝ) / (fpS : ℝ)))| ≤ 25 / (fpS : ℝ) := by
  simp only [expNegSplit, strictNat_eq]
  set q : ℕ := x / fpS
  set r : ℕ := x % fpS
  have hS : 0 < fpS := by norm_num [fpS]
  have hr_lt : r < fpS := Nat.mod_lt x hS
  have hr_bd : |fpVal (-(r : ℤ))| ≤ 1 := by
    rw [fpVal_neg, abs_neg, fpVal, Int.cast_natCast, abs_of_nonneg (by positivity)]
    exact (div_le_one fpS_pos_real).mpr (by exact_mod_cast hr_lt.le)
  have hE1 : Real.exp (fpVal (-(r : ℤ))) ≤ 1 := by
    rw [fpVal_neg]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by simp only [fpVal]; positivity))
  have hpow := abs_fpMulPow_neg_sub_le q (expSmall (-(r : ℤ))) (Real.exp (fpVal (-(r : ℤ))))
    (Real.exp_pos _).le hE1 (abs_fpVal_expSmall_sub_le hr_bd)
  have hxeq : -((x : ℝ) / (fpS : ℝ)) = -(q : ℝ) + fpVal (-(r : ℤ)) := by
    have hdiv : x = fpS * q + r := (Nat.div_add_mod x fpS).symm
    have hdivR : (x : ℝ) = (fpS : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hdiv
    simp only [fpVal, Int.cast_neg, Int.cast_natCast]
    have hSne : (fpS : ℝ) ≠ 0 := fpS_pos_real.ne'
    field_simp [hSne]
    linarith
  rw [hxeq, Real.exp_add]
  exact hpow

/-- Relative error bound for `expSplit x` on `-fpS ≤ x ≤ 6 * fpS`. -/
theorem abs_fpVal_expSplit_sub_le {x : ℤ} (hlo : -(fpS : ℤ) ≤ x) (hhi : x ≤ 6 * (fpS : ℤ)) :
    |fpVal (expSplit x) - Real.exp (fpVal x)| ≤ (100 / (fpS : ℝ)) * Real.exp (fpVal x) := by
  simp only [expSplit, strictInt_eq]
  by_cases hx : 0 ≤ x
  · simp only [hx, ↓reduceIte]
    have htoNat : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx
    have hx_le : x.toNat ≤ 6 * fpS := by omega
    have h := abs_fpVal_expPosSplit_sub_le hx_le
    have hxeq : ((x.toNat : ℝ) / (fpS : ℝ)) = fpVal x := by
      simp only [fpVal]; rw [← htoNat]; push_cast; rfl
    rw [hxeq] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num) fpS_pos_real.le) (Real.exp_pos _).le)
  · simp only [hx, ↓reduceIte]
    have hneg : 0 ≤ -x := by omega
    have htoNat : ((-x).toNat : ℤ) = -x := Int.toNat_of_nonneg hneg
    have h := abs_fpVal_expNegSplit_sub_le (-x).toNat
    have hxeq : -(((-x).toNat : ℝ) / (fpS : ℝ)) = fpVal x := by
      simp only [fpVal]
      have hR : ((-x).toNat : ℝ) = -(x : ℝ) := by exact_mod_cast htoNat
      rw [hR]; ring
    rw [hxeq] at h
    have hx_ge : (-1 : ℝ) ≤ fpVal x := by
      simp only [fpVal]
      have hloR : -((fpS : ℝ)) ≤ (x : ℝ) := by exact_mod_cast hlo
      rw [le_div_iff₀ fpS_pos_real]; linarith
    have hexp_lo : (1 / 4 : ℝ) ≤ Real.exp (fpVal x) := by
      calc (1 / 4 : ℝ) ≤ Real.exp (-1) := by
            rw [Real.exp_neg]
            have h1 := Real.exp_one_lt_d9
            have h2 : (2.7182818286 : ℝ)⁻¹ < (Real.exp 1)⁻¹ :=
              inv_strictAnti₀ (by positivity) h1
            have h3 : (1 / 4 : ℝ) < (2.7182818286 : ℝ)⁻¹ := by norm_num
            linarith
        _ ≤ Real.exp (fpVal x) := Real.exp_le_exp.mpr hx_ge
    calc |fpVal (expNegSplit (-x).toNat) - Real.exp (fpVal x)|
        ≤ 25 / (fpS : ℝ) := h
      _ = (100 / (fpS : ℝ)) * (1 / 4) := by ring
      _ ≤ (100 / (fpS : ℝ)) * Real.exp (fpVal x) :=
          mul_le_mul_of_nonneg_left hexp_lo (by positivity)

/-! ### 3. Trigonometric Function Soundness -/

/-- The map `θ ↦ exp (θ * I)` is `1`-Lipschitz on `ℝ`. -/
theorem norm_exp_ofReal_mul_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I)‖ ≤ |a - b| := by
  set m : ℝ := (a + b) / 2
  set d : ℝ := (a - b) / 2
  have h1 : Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I) =
      Complex.exp ((m : ℂ) * I) * (2 * (Real.sin d : ℂ) * I) := by
    have ha : (a : ℂ) * I = (m : ℂ) * I + (d : ℂ) * I := by simp [m, d]; ring
    have hb : (b : ℂ) * I = (m : ℂ) * I + (-(d : ℂ)) * I := by simp [m, d]; ring
    rw [ha, hb, Complex.exp_add, Complex.exp_add, ← mul_sub]
    congr 1
    rw [Complex.exp_mul_I, show (-(d : ℂ)) * I = ((-d : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  have hsin : |Real.sin d| ≤ |d| := Real.abs_sin_le_abs
  have hd : 2 * |d| = |a - b| := by
    simp only [d, abs_div, show |(2 : ℝ)| = 2 by norm_num]; ring
  linarith

/-- Fixed-point `π`, `2 π`, `π / 2`, and `π / 8` constants are accurate to `1 / fpS`. -/
theorem pi_fp_bounds :
    |fpVal (fpPi : ℤ) - Real.pi| ≤ 1 / (fpS : ℝ) ∧
    |fpVal (fpTwoPi : ℤ) - 2 * Real.pi| ≤ 1 / (fpS : ℝ) ∧
    |fpVal (fpHalfPi : ℤ) - Real.pi / 2| ≤ 1 / (fpS : ℝ) ∧
    |fpVal ((fpPi / 8 : ℕ) : ℤ) - Real.pi / 8| ≤ 1 / (fpS : ℝ) := by
  have hlo := Real.pi_gt_d20
  have hhi := Real.pi_lt_d20
  have h1 : fpVal (fpPi : ℤ) = 3141592654 / 1000000000 := by norm_num [fpVal, fpPi, fpS]
  have h2 : fpVal (fpTwoPi : ℤ) = 6283185307 / 1000000000 := by norm_num [fpVal, fpTwoPi, fpS]
  have h3 : fpVal (fpHalfPi : ℤ) = 1570796327 / 1000000000 := by norm_num [fpVal, fpHalfPi, fpS]
  have h4 : fpVal ((fpPi / 8 : ℕ) : ℤ) = 392699081 / 1000000000 := by norm_num [fpVal, fpPi, fpS]
  have hS : (1 : ℝ) / (fpS : ℝ) = 1 / 1000000000 := by norm_num [fpS]
  rw [h1, h2, h3, h4, hS]
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma horner_trig_step (v2 : ℕ) (acc : ℤ) (d : ℕ) (x2 y e : ℝ)
    (hd : 1 ≤ d) (hx2_0 : 0 ≤ x2) (hx2_1 : x2 ≤ 1)
    (hv2 : |fpVal (v2 : ℤ) - x2| ≤ 1 / (fpS : ℝ))
    (hy : |y| ≤ 1) (he : |fpVal acc - y| ≤ e) (he1 : e ≤ 1) :
    |fpVal ((fpS : ℤ) - fpMul (v2 : ℤ) acc / (d : ℤ)) - (1 - x2 * y / (d : ℝ))| ≤
      1 / (fpS : ℝ) + (3 / (fpS : ℝ) + e) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hacc_le2 : |fpVal acc| ≤ 2 := by
    have h := abs_sub_abs_le_abs_sub (fpVal acc) y
    linarith
  have hm := abs_fpVal_fpMul_sub_le (v2 : ℤ) acc
  have hprod : |fpVal (fpMul (v2 : ℤ) acc) - x2 * y| ≤ 3 / (fpS : ℝ) + e := by
    have hsplit : fpVal (fpMul (v2 : ℤ) acc) - x2 * y =
        (fpVal (fpMul (v2 : ℤ) acc) - fpVal (v2 : ℤ) * fpVal acc) +
          ((fpVal (v2 : ℤ) - x2) * fpVal acc + x2 * (fpVal acc - y)) := by ring
    rw [hsplit]
    have ht1 := abs_add_le (fpVal (fpMul (v2 : ℤ) acc) - fpVal (v2 : ℤ) * fpVal acc)
      ((fpVal (v2 : ℤ) - x2) * fpVal acc + x2 * (fpVal acc - y))
    have ht2 := abs_add_le ((fpVal (v2 : ℤ) - x2) * fpVal acc) (x2 * (fpVal acc - y))
    rw [abs_mul, abs_mul, abs_of_nonneg hx2_0] at ht2
    have h1 : |fpVal (v2 : ℤ) - x2| * |fpVal acc| ≤ (1 / (fpS : ℝ)) * 2 :=
      mul_le_mul hv2 hacc_le2 (abs_nonneg _) (by positivity)
    have h2 : x2 * |fpVal acc - y| ≤ 1 * e :=
      mul_le_mul hx2_1 he (abs_nonneg _) zero_le_one
    have h3 : 1 / (fpS : ℝ) + 1 / (fpS : ℝ) * 2 = 3 / (fpS : ℝ) := by ring
    linarith
  have hdiv := abs_fpVal_intDiv_sub_le (fpMul (v2 : ℤ) acc) (d := (d : ℤ))
    (by exact_mod_cast (show 0 < d by omega))
  simp only [Int.cast_natCast] at hdiv
  rw [fpVal_sub, fpVal_fpS]
  have hneg : 1 - fpVal (fpMul (v2 : ℤ) acc / (d : ℤ)) - (1 - x2 * y / (d : ℝ)) =
      -(fpVal (fpMul (v2 : ℤ) acc / (d : ℤ)) - fpVal (fpMul (v2 : ℤ) acc) / (d : ℝ) +
        (fpVal (fpMul (v2 : ℤ) acc) - x2 * y) / (d : ℝ)) := by ring
  rw [hneg, abs_neg]
  have ht := abs_add_le
    (fpVal (fpMul (v2 : ℤ) acc / (d : ℤ)) - fpVal (fpMul (v2 : ℤ) acc) / (d : ℝ))
    ((fpVal (fpMul (v2 : ℤ) acc) - x2 * y) / (d : ℝ))
  rw [abs_div, abs_of_pos hd_pos] at ht
  have hdiv2 : |fpVal (fpMul (v2 : ℤ) acc) - x2 * y| / (d : ℝ) ≤
      (3 / (fpS : ℝ) + e) / (d : ℝ) := div_le_div_of_nonneg_right hprod hd_pos.le
  linarith

/-- Soundness of `cosSinSmall`: coordinate errors at most `35 / fpS` for `v ≤ fpHalfPi / 2`. -/
theorem cosSinSmall_sound {v : ℕ} (hv : v ≤ fpHalfPi / 2) :
    |fpVal (cosSinSmall v).1 - Real.cos ((v : ℝ) / (fpS : ℝ))| ≤ 35 / (fpS : ℝ) ∧
    |fpVal (cosSinSmall v).2 - Real.sin ((v : ℝ) / (fpS : ℝ))| ≤ 35 / (fpS : ℝ) := by
  simp only [cosSinSmall, strictNat_eq]
  set x : ℝ := (v : ℝ) / (fpS : ℝ)
  set x2 : ℝ := x ^ 2
  set v2 : ℕ := (v * v) / fpS
  have hx0 : 0 ≤ x := by positivity
  have hx_le : x ≤ 79 / 100 := by
    have hv_le : (v : ℝ) ≤ (785398163 : ℝ) := by
      have : v ≤ 785398163 := by dsimp only [fpHalfPi] at hv; omega
      exact_mod_cast this
    have hS : (fpS : ℝ) = 1000000000 := by norm_num [fpS]
    simp only [x, hS]; linarith
  have hx1 : x ≤ 1 := by linarith
  have hx2_0 : 0 ≤ x2 := sq_nonneg x
  have hx2_1 : x2 ≤ 1 := by nlinarith
  have hv2_err : |fpVal (v2 : ℤ) - x2| ≤ 1 / (fpS : ℝ) := by
    have hnd := abs_natDiv_sub_le (v * v) (d := fpS) (by norm_num [fpS])
    have heq : fpVal (v2 : ℤ) - x2 =
        (((v2 : ℕ) : ℝ) - ((v * v : ℕ) : ℝ) / (fpS : ℝ)) / (fpS : ℝ) := by
      simp only [fpVal, x2, x, Int.cast_natCast, Nat.cast_mul]
      ring
    rw [heq, abs_div, abs_of_pos fpS_pos_real]
    exact div_le_div_of_nonneg_right hnd fpS_pos_real.le
  have h2S_le1 : 2 / (fpS : ℝ) ≤ 1 := by norm_num [fpS]
  set C4 : ℝ := 1 - x2 / 56
  set C3 : ℝ := 1 - x2 * C4 / 30
  set C2 : ℝ := 1 - x2 * C3 / 12
  set C1 : ℝ := 1 - x2 * C2 / 2
  set S4 : ℝ := 1 - x2 / 72
  set S3 : ℝ := 1 - x2 * S4 / 42
  set S2 : ℝ := 1 - x2 * S3 / 20
  set S1 : ℝ := 1 - x2 * S2 / 6
  have hC4_01 : 0 ≤ C4 ∧ C4 ≤ 1 := ⟨by simp only [C4]; linarith, by simp only [C4]; linarith⟩
  have hC3_01 : 0 ≤ C3 ∧ C3 ≤ 1 := ⟨by simp only [C3]; nlinarith, by simp only [C3]; nlinarith⟩
  have hC2_01 : 0 ≤ C2 ∧ C2 ≤ 1 := ⟨by simp only [C2]; nlinarith, by simp only [C2]; nlinarith⟩
  have hS4_01 : 0 ≤ S4 ∧ S4 ≤ 1 := ⟨by simp only [S4]; linarith, by simp only [S4]; linarith⟩
  have hS3_01 : 0 ≤ S3 ∧ S3 ≤ 1 := ⟨by simp only [S3]; nlinarith, by simp only [S3]; nlinarith⟩
  have hS2_01 : 0 ≤ S2 ∧ S2 ≤ 1 := ⟨by simp only [S2]; nlinarith, by simp only [S2]; nlinarith⟩
  have hC4_bd : |C4| ≤ 1 := abs_le.mpr ⟨by linarith, hC4_01.2⟩
  have hC3_bd : |C3| ≤ 1 := abs_le.mpr ⟨by linarith, hC3_01.2⟩
  have hC2_bd : |C2| ≤ 1 := abs_le.mpr ⟨by linarith, hC2_01.2⟩
  have hS4_bd : |S4| ≤ 1 := abs_le.mpr ⟨by linarith, hS4_01.2⟩
  have hS3_bd : |S3| ≤ 1 := abs_le.mpr ⟨by linarith, hS3_01.2⟩
  have hS2_bd : |S2| ≤ 1 := abs_le.mpr ⟨by linarith, hS2_01.2⟩
  set c4 : ℤ := (fpS : ℤ) - ((v2 / 56 : ℕ) : ℤ)
  set c3 : ℤ := (fpS : ℤ) - fpMul (v2 : ℤ) c4 / 30
  set c2 : ℤ := (fpS : ℤ) - fpMul (v2 : ℤ) c3 / 12
  set c1 : ℤ := (fpS : ℤ) - fpMul (v2 : ℤ) c2 / 2
  set s4 : ℤ := (fpS : ℤ) - ((v2 / 72 : ℕ) : ℤ)
  set s3 : ℤ := (fpS : ℤ) - fpMul (v2 : ℤ) s4 / 42
  set s2 : ℤ := (fpS : ℤ) - fpMul (v2 : ℤ) s3 / 20
  set s1 : ℤ := (fpS : ℤ) - fpMul (v2 : ℤ) s2 / 6
  have hbase_err : ∀ (d : ℕ), 1 ≤ d →
      |fpVal ((fpS : ℤ) - ((v2 / d : ℕ) : ℤ)) - (1 - x2 / (d : ℝ))| ≤ 2 / (fpS : ℝ) := by
    intro d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hnd := abs_natDiv_sub_le v2 (d := d) (by omega)
    rw [fpVal_sub, fpVal_fpS]
    have hsplit : 1 - fpVal ((v2 / d : ℕ) : ℤ) - (1 - x2 / (d : ℝ)) =
        -((((v2 / d : ℕ) : ℝ) - (v2 : ℝ) / (d : ℝ)) / (fpS : ℝ) +
          (fpVal (v2 : ℤ) - x2) / (d : ℝ)) := by
      simp only [fpVal, Int.cast_natCast]; ring
    rw [hsplit, abs_neg]
    have ht := abs_add_le
      ((((v2 / d : ℕ) : ℝ) - (v2 : ℝ) / (d : ℝ)) / (fpS : ℝ))
      ((fpVal (v2 : ℤ) - x2) / (d : ℝ))
    rw [abs_div, abs_of_pos fpS_pos_real, abs_div, abs_of_pos hd_pos] at ht
    have h1 : |((v2 / d : ℕ) : ℝ) - (v2 : ℝ) / (d : ℝ)| / (fpS : ℝ) ≤ 1 / (fpS : ℝ) :=
      div_le_div_of_nonneg_right hnd fpS_pos_real.le
    have h2 : |fpVal (v2 : ℤ) - x2| / (d : ℝ) ≤ 1 / (fpS : ℝ) :=
      (div_le_self (abs_nonneg _) hd_ge1).trans hv2_err
    have h11 : 1 / (fpS : ℝ) + 1 / (fpS : ℝ) = 2 / (fpS : ℝ) := by ring
    linarith
  have hc4 : |fpVal c4 - C4| ≤ 2 / (fpS : ℝ) := by
    simpa [c4, C4] using hbase_err 56 (by omega)
  have hc3 : |fpVal c3 - C3| ≤ 2 / (fpS : ℝ) := by
    have h := horner_trig_step v2 c4 30 x2 C4 (2 / (fpS : ℝ)) (by omega) hx2_0 hx2_1
      hv2_err hC4_bd hc4 h2S_le1
    have hnum : 1 / (fpS : ℝ) + (3 / (fpS : ℝ) + 2 / (fpS : ℝ)) / 30 ≤ 2 / (fpS : ℝ) := by
      rw [show 1 / (fpS : ℝ) + (3 / (fpS : ℝ) + 2 / (fpS : ℝ)) / 30 = (7 / 6) / (fpS : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) fpS_pos_real.le
    simpa [c3, C3] using h.trans hnum
  have hc2 : |fpVal c2 - C2| ≤ 2 / (fpS : ℝ) := by
    have h := horner_trig_step v2 c3 12 x2 C3 (2 / (fpS : ℝ)) (by omega) hx2_0 hx2_1
      hv2_err hC3_bd hc3 h2S_le1
    have hnum : 1 / (fpS : ℝ) + (3 / (fpS : ℝ) + 2 / (fpS : ℝ)) / 12 ≤ 2 / (fpS : ℝ) := by
      rw [show 1 / (fpS : ℝ) + (3 / (fpS : ℝ) + 2 / (fpS : ℝ)) / 12 = (17 / 12) / (fpS : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) fpS_pos_real.le
    simpa [c2, C2] using h.trans hnum
  have hc1 : |fpVal c1 - C1| ≤ 4 / (fpS : ℝ) := by
    have h := horner_trig_step v2 c2 2 x2 C2 (2 / (fpS : ℝ)) (by omega) hx2_0 hx2_1
      hv2_err hC2_bd hc2 h2S_le1
    have hnum : 1 / (fpS : ℝ) + (3 / (fpS : ℝ) + 2 / (fpS : ℝ)) / 2 ≤ 4 / (fpS : ℝ) := by
      rw [show 1 / (fpS : ℝ) + (3 / (fpS : ℝ) + 2 / (fpS : ℝ)) / 2 = (7 / 2) / (fpS : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) fpS_pos_real.le
    simpa [c1, C1] using h.trans hnum
  have hs4 : |fpVal s4 - S4| ≤ 2 / (fpS : ℝ) := by
    simpa [s4, S4] using hbase_err 72 (by omega)
  have hs3 : |fpVal s3 - S3| ≤ 2 / (fpS : ℝ) := by
    have h := horner_trig_step v2 s4 42 x2 S4 (2 / (fpS : ℝ)) (by omega) hx2_0 hx2_1
      hv2_err hS4_bd hs4 h2S_le1
    have hnum : 1 / (fpS : ℝ) + (3 / (fpS : ℝ) + 2 / (fpS : ℝ)) / 42 ≤ 2 / (fpS : ℝ) := by
      rw [show 1 / (fpS : ℝ) + (3 / (fpS : ℝ) + 2 / (fpS : ℝ)) / 42 = (47 / 42) / (fpS : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) fpS_pos_real.le
    simpa [s3, S3] using h.trans hnum
  have hs2 : |fpVal s2 - S2| ≤ 2 / (fpS : ℝ) := by
    have h := horner_trig_step v2 s3 20 x2 S3 (2 / (fpS : ℝ)) (by omega) hx2_0 hx2_1
      hv2_err hS3_bd hs3 h2S_le1
    have hnum : 1 / (fpS : ℝ) + (3 / (fpS : ℝ) + 2 / (fpS : ℝ)) / 20 ≤ 2 / (fpS : ℝ) := by
      rw [show 1 / (fpS : ℝ) + (3 / (fpS : ℝ) + 2 / (fpS : ℝ)) / 20 = (5 / 4) / (fpS : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) fpS_pos_real.le
    simpa [s2, S2] using h.trans hnum
  have hs1 : |fpVal s1 - S1| ≤ 2 / (fpS : ℝ) := by
    have h := horner_trig_step v2 s2 6 x2 S2 (2 / (fpS : ℝ)) (by omega) hx2_0 hx2_1
      hv2_err hS2_bd hs2 h2S_le1
    have hnum : 1 / (fpS : ℝ) + (3 / (fpS : ℝ) + 2 / (fpS : ℝ)) / 6 ≤ 2 / (fpS : ℝ) := by
      rw [show 1 / (fpS : ℝ) + (3 / (fpS : ℝ) + 2 / (fpS : ℝ)) / 6 = (11 / 6) / (fpS : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) fpS_pos_real.le
    simpa [s1, S1] using h.trans hnum
  have hsin_horner : |fpVal (fpMul (v : ℤ) s1) - x * S1| ≤ 4 / (fpS : ℝ) := by
    have hm := abs_fpVal_fpMul_sub_le (v : ℤ) s1
    have hv_eq : fpVal (v : ℤ) = x := by simp [fpVal, x]
    rw [hv_eq] at hm
    have hsplit : fpVal (fpMul (v : ℤ) s1) - x * S1 =
        (fpVal (fpMul (v : ℤ) s1) - x * fpVal s1) + x * (fpVal s1 - S1) := by ring
    rw [hsplit]
    have ht := abs_add_le (fpVal (fpMul (v : ℤ) s1) - x * fpVal s1) (x * (fpVal s1 - S1))
    rw [abs_mul, abs_of_nonneg hx0] at ht
    have hmul : x * |fpVal s1 - S1| ≤ 1 * (2 / (fpS : ℝ)) :=
      mul_le_mul hx1 hs1 (abs_nonneg _) zero_le_one
    have hnum : 1 / (fpS : ℝ) + 1 * (2 / (fpS : ℝ)) ≤ 4 / (fpS : ℝ) := by
      rw [show 1 / (fpS : ℝ) + 1 * (2 / (fpS : ℝ)) = 3 / (fpS : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) fpS_pos_real.le
    linarith
  have hnorm_xI : ‖(x : ℂ) * I‖ = x := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
  have hcb := Complex.exp_bound (x := (x : ℂ) * I) (by rw [hnorm_xI]; exact hx1)
    (n := 10) (by omega)
  have htay_le : ‖Complex.exp ((x : ℂ) * I) -
      ∑ m ∈ Finset.range 10, ((x : ℂ) * I) ^ m / (m.factorial : ℂ)‖ ≤ 31 / (fpS : ℝ) := by
    calc ‖Complex.exp ((x : ℂ) * I) -
            ∑ m ∈ Finset.range 10, ((x : ℂ) * I) ^ m / (m.factorial : ℂ)‖
        ≤ ‖(x : ℂ) * I‖ ^ 10 * (((10 : ℕ).succ : ℝ) * ((Nat.factorial 10 : ℝ) * (10 : ℕ))⁻¹) := hcb
      _ = x ^ 10 * (((10 : ℕ).succ : ℝ) * ((Nat.factorial 10 : ℝ) * (10 : ℕ))⁻¹) := by
          rw [hnorm_xI]
      _ ≤ (79 / 100 : ℝ) ^ 10 * (((10 : ℕ).succ : ℝ) * ((Nat.factorial 10 : ℝ) * (10 : ℕ))⁻¹) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hx_le 10) (by positivity)
      _ ≤ 31 / (fpS : ℝ) := by norm_num [Nat.factorial, fpS]
  have hsum_re : (∑ m ∈ Finset.range 10, ((x : ℂ) * I) ^ m / (m.factorial : ℂ)).re = C1 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      add_re, zero_re, mul_pow, pow_succ, pow_zero, C1, C2, C3, C4, x2]
    simp; ring
  have hsum_im : (∑ m ∈ Finset.range 10, ((x : ℂ) * I) ^ m / (m.factorial : ℂ)).im = x * S1 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      add_im, zero_im, mul_pow, pow_succ, pow_zero, S1, S2, S3, S4, x2]
    simp; ring
  have hexp_re : (Complex.exp ((x : ℂ) * I)).re = Real.cos x := exp_ofReal_mul_I_re x
  have hexp_im : (Complex.exp ((x : ℂ) * I)).im = Real.sin x := exp_ofReal_mul_I_im x
  have hre_tay : |Real.cos x - C1| ≤ 31 / (fpS : ℝ) := by
    have h := (Complex.abs_re_le_norm _).trans htay_le
    rwa [sub_re, hexp_re, hsum_re] at h
  have him_tay : |Real.sin x - x * S1| ≤ 31 / (fpS : ℝ) := by
    have h := (Complex.abs_im_le_norm _).trans htay_le
    rwa [sub_im, hexp_im, hsum_im] at h
  have h35 : 4 / (fpS : ℝ) + 31 / (fpS : ℝ) = 35 / (fpS : ℝ) := by ring
  constructor
  · have htri := abs_sub_le (fpVal c1) C1 (Real.cos x)
    rw [abs_sub_comm C1 (Real.cos x)] at htri
    linarith
  · have htri := abs_sub_le (fpVal (fpMul (v : ℤ) s1)) (x * S1) (Real.sin x)
    rw [abs_sub_comm (x * S1) (Real.sin x)] at htri
    linarith

/-- Soundness of `cosSinQuad`: complex error at most `450 / fpS` for `u ≤ fpHalfPi`. -/
theorem cosSinQuad_sound {u : ℕ} (hu : u ≤ fpHalfPi) :
    ‖fpCVal (cosSinQuad u) - Complex.exp (((u : ℝ) / (fpS : ℝ) : ℂ) * I)‖ ≤ 450 / (fpS : ℝ) := by
  have hu2 : u / 2 ≤ fpHalfPi / 2 := Nat.div_le_div_right hu
  have hsm := cosSinSmall_sound hu2
  simp only [cosSinQuad]
  rcases hp : cosSinSmall (u / 2) with ⟨c, s⟩
  simp only [strictInt_eq]
  rw [hp] at hsm
  set x : ℝ := (u : ℝ) / (fpS : ℝ)
  set y : ℝ := ((u / 2 : ℕ) : ℝ) / (fpS : ℝ)
  have hc_err : |fpVal c - Real.cos y| ≤ 35 / (fpS : ℝ) := hsm.1
  have hs_err : |fpVal s - Real.sin y| ≤ 35 / (fpS : ℝ) := hsm.2
  have h35_le1 : 35 / (fpS : ℝ) ≤ 1 := by norm_num [fpS]
  have hc_le2 : |fpVal c| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (fpVal c) (Real.cos y)
    linarith [Real.abs_cos_le_one y]
  have hs_le2 : |fpVal s| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (fpVal s) (Real.sin y)
    linarith [Real.abs_sin_le_one y]
  have h2y_diff : |2 * y - x| ≤ 1 / (fpS : ℝ) := by
    have hdm : u = 2 * (u / 2) + u % 2 := (Nat.div_add_mod u 2).symm
    have hmod : u % 2 ≤ 1 := by omega
    have hdmR : (u : ℝ) = 2 * ((u / 2 : ℕ) : ℝ) + ((u % 2 : ℕ) : ℝ) := by exact_mod_cast hdm
    have hmodR : ((u % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hmod
    have heq : 2 * y - x = -(((u % 2 : ℕ) : ℝ) / (fpS : ℝ)) := by
      simp only [x, y]; rw [hdmR]; ring
    rw [heq, abs_neg, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right hmodR fpS_pos_real.le
  have hcc := abs_fpVal_fpMul_sub_le c c
  have hsc := abs_fpVal_fpMul_sub_le s c
  have hre_2y : |fpVal (2 * fpMul c c - (fpS : ℤ)) - Real.cos (2 * y)| ≤ 212 / (fpS : ℝ) := by
    rw [Real.cos_two_mul, fpVal_sub, fpVal_fpS,
      show fpVal (2 * fpMul c c) = 2 * fpVal (fpMul c c) by simp [fpVal]; ring]
    have hsplit : 2 * fpVal (fpMul c c) - 1 - (2 * Real.cos y ^ 2 - 1) =
        2 * ((fpVal (fpMul c c) - fpVal c * fpVal c) +
          (fpVal c - Real.cos y) * (fpVal c + Real.cos y)) := by ring
    rw [hsplit, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    have ht := abs_add_le (fpVal (fpMul c c) - fpVal c * fpVal c)
      ((fpVal c - Real.cos y) * (fpVal c + Real.cos y))
    rw [abs_mul] at ht
    have hsum : |fpVal c + Real.cos y| ≤ 3 :=
      (abs_add_le _ _).trans (by linarith [Real.abs_cos_le_one y])
    have hmul : |fpVal c - Real.cos y| * |fpVal c + Real.cos y| ≤ (35 / (fpS : ℝ)) * 3 :=
      mul_le_mul hc_err hsum (abs_nonneg _) (by positivity)
    have hnum : 2 * (1 / (fpS : ℝ) + 35 / (fpS : ℝ) * 3) = 212 / (fpS : ℝ) := by ring
    linarith
  have him_2y : |fpVal (2 * fpMul s c) - Real.sin (2 * y)| ≤ 212 / (fpS : ℝ) := by
    rw [Real.sin_two_mul, show fpVal (2 * fpMul s c) = 2 * fpVal (fpMul s c) by simp [fpVal]; ring]
    have hsplit : 2 * fpVal (fpMul s c) - 2 * Real.sin y * Real.cos y =
        2 * ((fpVal (fpMul s c) - fpVal s * fpVal c) +
          ((fpVal s - Real.sin y) * fpVal c + Real.sin y * (fpVal c - Real.cos y))) := by ring
    rw [hsplit, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    have ht1 := abs_add_le (fpVal (fpMul s c) - fpVal s * fpVal c)
      ((fpVal s - Real.sin y) * fpVal c + Real.sin y * (fpVal c - Real.cos y))
    have ht2 := abs_add_le ((fpVal s - Real.sin y) * fpVal c) (Real.sin y * (fpVal c - Real.cos y))
    rw [abs_mul, abs_mul] at ht2
    have hm1 : |fpVal s - Real.sin y| * |fpVal c| ≤ (35 / (fpS : ℝ)) * 2 :=
      mul_le_mul hs_err hc_le2 (abs_nonneg _) (by positivity)
    have hm2 : |Real.sin y| * |fpVal c - Real.cos y| ≤ 1 * (35 / (fpS : ℝ)) :=
      mul_le_mul (Real.abs_sin_le_one y) hc_err (abs_nonneg _) zero_le_one
    have hnum : 2 * (1 / (fpS : ℝ) + (35 / (fpS : ℝ) * 2 + 1 * (35 / (fpS : ℝ)))) =
        212 / (fpS : ℝ) := by ring
    linarith
  have h2y_norm : ‖fpCVal (2 * fpMul c c - (fpS : ℤ), 2 * fpMul s c) -
      Complex.exp (((2 * y : ℝ) : ℂ) * I)‖ ≤ 424 / (fpS : ℝ) := by
    have h1 := norm_fpCVal_sub_le (2 * fpMul c c - (fpS : ℤ), 2 * fpMul s c)
      (Complex.exp (((2 * y : ℝ) : ℂ) * I))
    rw [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im] at h1
    have h424 : 212 / (fpS : ℝ) + 212 / (fpS : ℝ) = 424 / (fpS : ℝ) := by ring
    linarith
  have hlip := (norm_exp_ofReal_mul_I_sub_le (2 * y) x).trans h2y_diff
  have htri : ‖fpCVal (2 * fpMul c c - (fpS : ℤ), 2 * fpMul s c) - Complex.exp ((x : ℂ) * I)‖ ≤
      ‖fpCVal (2 * fpMul c c - (fpS : ℤ), 2 * fpMul s c) - Complex.exp (((2 * y : ℝ) : ℂ) * I)‖ +
        ‖Complex.exp (((2 * y : ℝ) : ℂ) * I) - Complex.exp ((x : ℂ) * I)‖ := by
    have := norm_add_le
      (fpCVal (2 * fpMul c c - (fpS : ℤ), 2 * fpMul s c) - Complex.exp (((2 * y : ℝ) : ℂ) * I))
      (Complex.exp (((2 * y : ℝ) : ℂ) * I) - Complex.exp ((x : ℂ) * I))
    simpa [sub_add_sub_cancel] using this
  have h450 : 424 / (fpS : ℝ) + 1 / (fpS : ℝ) ≤ 450 / (fpS : ℝ) := by
    rw [show 424 / (fpS : ℝ) + 1 / (fpS : ℝ) = 425 / (fpS : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by norm_num) fpS_pos_real.le
  have hres : ‖fpCVal (2 * fpMul c c - (fpS : ℤ), 2 * fpMul s c) - Complex.exp ((x : ℂ) * I)‖ ≤
      450 / (fpS : ℝ) := htri.trans (by linarith)
  simpa only [x, Complex.ofReal_div, Complex.ofReal_natCast] using hres

/-- Soundness of `cosSinS`: complex error at most `2500 / fpS` for `|a| ≤ 10^13`. -/
theorem cosSinS_sound {a : ℤ} (hlo : -(10 ^ 13 : ℤ) ≤ a) (hhi : a ≤ (10 ^ 13 : ℤ)) :
    ‖fpCVal (cosSinS a) - Complex.exp ((fpVal a : ℂ) * I)‖ ≤ 2500 / (fpS : ℝ) := by
  simp only [cosSinS, strictNat_eq]
  set k : ℤ := a / (fpTwoPi : ℤ)
  set r : ℕ := (a % (fpTwoPi : ℤ)).toNat
  set q : ℕ := r / fpHalfPi
  set rem : ℕ := r % fpHalfPi
  have htp_pos : (0 : ℤ) < (fpTwoPi : ℤ) := by norm_num [fpTwoPi]
  have hrem_nn : 0 ≤ a % (fpTwoPi : ℤ) := Int.emod_nonneg a htp_pos.ne'
  have hr_eq : (r : ℤ) = a % (fpTwoPi : ℤ) := Int.toNat_of_nonneg hrem_nn
  have hr_lt : r < fpTwoPi := by
    have hlt := Int.emod_lt_of_pos a htp_pos
    omega
  have hq_le3 : q ≤ 3 := by
    have h4 : fpTwoPi < 4 * fpHalfPi := by norm_num [fpTwoPi, fpHalfPi]
    have : r < 4 * fpHalfPi := lt_trans hr_lt h4
    have hhp : 0 < fpHalfPi := by norm_num [fpHalfPi]
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hhp).mpr this)
  have hrem_le : rem ≤ fpHalfPi := (Nat.mod_lt r (by norm_num [fpHalfPi])).le
  have hk_abs : |(k : ℝ)| ≤ 1600 := by
    have hk_lo : -(1600 : ℤ) ≤ k := by simp only [k, fpTwoPi]; omega
    have hk_hi : k ≤ 1600 := by simp only [k, fpTwoPi]; omega
    exact abs_le.mpr ⟨by exact_mod_cast hk_lo, by exact_mod_cast hk_hi⟩
  have hquad := cosSinQuad_sound hrem_le
  rcases hp : cosSinQuad rem with ⟨c, s⟩
  rw [hp] at hquad
  set θq : ℝ := (q : ℝ) * (Real.pi / 2) + (rem : ℝ) / (fpS : ℝ)
  have hrot_norm :
      ‖fpCVal (if (q == 0) = true then (c, s)
        else if (q == 1) = true then (-s, c)
        else if (q == 2) = true then (-c, -s)
        else (s, -c)) - Complex.exp ((θq : ℂ) * I)‖ ≤ 450 / (fpS : ℝ) := by
    have hexp_split : Complex.exp ((θq : ℂ) * I) =
        Complex.exp ((((q : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * I) *
          Complex.exp ((((rem : ℝ) / (fpS : ℝ) : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; simp only [θq]; push_cast; ring
    rw [hexp_split]
    have hquad' : ‖fpCVal (c, s) - Complex.exp ((((rem : ℝ) / (fpS : ℝ) : ℝ) : ℂ) * I)‖ ≤
        450 / (fpS : ℝ) := by
      simpa only [Complex.ofReal_div, Complex.ofReal_natCast] using hquad
    have hcases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by
      have : ∀ n : ℕ, n ≤ 3 → n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := fun n hn => by omega
      exact this q hq_le3
    rcases hcases with hq | hq | hq | hq
    · rw [hq]
      simp only [beq_self_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul, Complex.ofReal_zero,
        Complex.exp_zero, one_mul]
      exact hquad'
    · rw [hq]
      simp only [beq_iff_eq, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Nat.cast_one, one_mul]
      have hexp1 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) = I := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp
      have hrot1 : fpCVal (-s, c) = I * fpCVal (c, s) := by
        apply Complex.ext <;> simp [fpCVal]
      rw [hexp1, hrot1, ← mul_sub, norm_mul, Complex.norm_I, one_mul]
      exact hquad'
    · rw [hq]
      simp only [beq_iff_eq, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        ↓reduceIte, Nat.cast_ofNat]
      have hexp2 : Complex.exp (((2 * (Real.pi / 2) : ℝ) : ℂ) * I) = -1 := by
        rw [show (2 * (Real.pi / 2) : ℝ) = Real.pi by ring, Complex.exp_pi_mul_I]
      have hrot2 : fpCVal (-c, -s) = (-1) * fpCVal (c, s) := by
        apply Complex.ext <;> simp [fpCVal]
      rw [hexp2, hrot2, ← mul_sub, norm_mul, norm_neg, norm_one, one_mul]
      exact hquad'
    · rw [hq]
      simp only [beq_iff_eq, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, Nat.cast_ofNat]
      have hexp3 : Complex.exp (((3 * (Real.pi / 2) : ℝ) : ℂ) * I) = -I := by
        rw [show ((3 * (Real.pi / 2) : ℝ) : ℂ) * I =
            (Real.pi : ℂ) * I + ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring,
          Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp
      have hrot3 : fpCVal (s, -c) = (-I) * fpCVal (c, s) := by
        apply Complex.ext <;> simp [fpCVal]
      rw [hexp3, hrot3, ← mul_sub, norm_mul, norm_neg, Complex.norm_I, one_mul]
      exact hquad'
  have hper : Complex.exp ((fpVal a : ℂ) * I) =
      Complex.exp (((fpVal a - (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I) := by
    have h1 := Complex.exp_periodic.int_mul k (((fpVal a - (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I)
    rw [← h1]
    congr 1; push_cast; ring
  have hangle_diff : |θq - (fpVal a - (k : ℝ) * (2 * Real.pi))| ≤ 1603 / (fpS : ℝ) := by
    have ha_eq : a = (fpTwoPi : ℤ) * k + (r : ℤ) := by
      rw [hr_eq]; exact (Int.mul_ediv_add_emod a (fpTwoPi : ℤ)).symm
    have hr_div : r = fpHalfPi * q + rem := (Nat.div_add_mod r fpHalfPi).symm
    have ha_val : fpVal a = (k : ℝ) * fpVal (fpTwoPi : ℤ) +
        (q : ℝ) * fpVal (fpHalfPi : ℤ) + (rem : ℝ) / (fpS : ℝ) := by
      have haR : (a : ℝ) = (fpTwoPi : ℝ) * (k : ℝ) + ((fpHalfPi : ℝ) * (q : ℝ) + (rem : ℝ)) := by
        have h1 : (a : ℝ) = (fpTwoPi : ℝ) * (k : ℝ) + (r : ℝ) := by exact_mod_cast ha_eq
        have h2 : (r : ℝ) = (fpHalfPi : ℝ) * (q : ℝ) + (rem : ℝ) := by exact_mod_cast hr_div
        linarith
      simp only [fpVal, Int.cast_natCast]
      rw [haR]; ring
    have hdiff_eq : θq - (fpVal a - (k : ℝ) * (2 * Real.pi)) =
        (k : ℝ) * (2 * Real.pi - fpVal (fpTwoPi : ℤ)) +
          (q : ℝ) * (Real.pi / 2 - fpVal (fpHalfPi : ℤ)) := by
      simp only [θq]; rw [ha_val]; ring
    rw [hdiff_eq]
    obtain ⟨_, h2pi, hpi2, _⟩ := pi_fp_bounds
    rw [abs_sub_comm] at h2pi hpi2
    have hqR : |(q : ℝ)| ≤ 3 := by
      rw [abs_of_nonneg (Nat.cast_nonneg q)]; exact_mod_cast hq_le3
    have ht := abs_add_le ((k : ℝ) * (2 * Real.pi - fpVal (fpTwoPi : ℤ)))
      ((q : ℝ) * (Real.pi / 2 - fpVal (fpHalfPi : ℤ)))
    rw [abs_mul, abs_mul] at ht
    have hm1 : |(k : ℝ)| * |2 * Real.pi - fpVal (fpTwoPi : ℤ)| ≤ 1600 * (1 / (fpS : ℝ)) :=
      mul_le_mul hk_abs h2pi (abs_nonneg _) (by norm_num)
    have hm2 : |(q : ℝ)| * |Real.pi / 2 - fpVal (fpHalfPi : ℤ)| ≤ 3 * (1 / (fpS : ℝ)) :=
      mul_le_mul hqR hpi2 (abs_nonneg _) (by norm_num)
    have h1603 : 1600 * (1 / (fpS : ℝ)) + 3 * (1 / (fpS : ℝ)) = 1603 / (fpS : ℝ) := by ring
    linarith
  have hlip :=
    (norm_exp_ofReal_mul_I_sub_le θq (fpVal a - (k : ℝ) * (2 * Real.pi))).trans hangle_diff
  rw [hper]
  have htri : ‖fpCVal (if (q == 0) = true then (c, s)
        else if (q == 1) = true then (-s, c)
        else if (q == 2) = true then (-c, -s)
        else (s, -c)) - Complex.exp (((fpVal a - (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I)‖ ≤
      ‖fpCVal (if (q == 0) = true then (c, s)
        else if (q == 1) = true then (-s, c)
        else if (q == 2) = true then (-c, -s)
        else (s, -c)) - Complex.exp ((θq : ℂ) * I)‖ +
        ‖Complex.exp ((θq : ℂ) * I) -
          Complex.exp (((fpVal a - (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I)‖ := by
    have := norm_add_le
      (fpCVal (if (q == 0) = true then (c, s)
        else if (q == 1) = true then (-s, c)
        else if (q == 2) = true then (-c, -s)
        else (s, -c)) - Complex.exp ((θq : ℂ) * I))
      (Complex.exp ((θq : ℂ) * I) -
        Complex.exp (((fpVal a - (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I))
    simpa [sub_add_sub_cancel] using this
  have h2500 : 450 / (fpS : ℝ) + 1603 / (fpS : ℝ) ≤ 2500 / (fpS : ℝ) := by
    rw [show 450 / (fpS : ℝ) + 1603 / (fpS : ℝ) = 2053 / (fpS : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by norm_num) fpS_pos_real.le
  exact htri.trans (by linarith)

end

end Complex
