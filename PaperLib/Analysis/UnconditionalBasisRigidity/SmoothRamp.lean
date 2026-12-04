module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Beta Ramps, Torus Distance, and N-Fold Summation by Parts

This module provides elementary analytical primitives for smooth Coifman–Meyer local cosine
wavelets on the unit circle:

1. `torusDist x y := |x - y - round (x - y)|` with metric properties and the sine lower bound
   `4 * torusDist ω 0 ≤ ‖cexp (2 * π * I * ω) - 1‖`.
2. `HasDerivChain` / `HasDerivChainOn`: lightweight `HasDerivAt`-based `C^N` derivative chains
   closed under linear combinations, Leibniz products, affine rescaling, and sine/cosine
   composition, together with the forward-difference bound `|realFwdDiff N f x| ≤ M N`.
3. `N`-fold summation by parts on `ℤ` yielding `(1 + L * torusDist ω 0)^N` decay bounds.
4. `betaRamp N`: a smooth `C^N` Meyer ramp satisfying `betaRamp N t = 0` (`t ≤ 0`),
   `betaRamp N t = 1` (`1 ≤ t`), and `(betaRamp N t)^2 + (betaRamp N (1 - t))^2 = 1`.
-/

@[expose] public section

namespace SmoothRamp

open Complex Real Finset MeasureTheory Set Filter Topology

/-! ### Section 1: Torus distance and exponential lower bound -/

/-- Shortest distance between `x` and `y` modulo `1`. -/
noncomputable def torusDist (x y : ℝ) : ℝ := |x - y - (round (x - y) : ℝ)|

@[simp] theorem torusDist_self (x : ℝ) : torusDist x x = 0 := by
  simp [torusDist]

theorem torusDist_nonneg (x y : ℝ) : 0 ≤ torusDist x y :=
  abs_nonneg _

theorem torusDist_le_half (x y : ℝ) : torusDist x y ≤ 1 / 2 :=
  abs_sub_round (x - y)

theorem torusDist_le_abs_sub_int (x y : ℝ) (k : ℤ) : torusDist x y ≤ |x - y - (k : ℝ)| := by
  have h1 : torusDist x y = |x - y - (k : ℝ) - (round (x - y - (k : ℝ)) : ℝ)| := by
    simp only [torusDist]
    have hr : round (x - y - (k : ℝ)) = round (x - y) - k := by
      have := round_add_intCast (x - y) (-k)
      simpa [sub_eq_add_neg] using this
    rw [hr, Int.cast_sub]
    ring_nf
  rw [h1]
  set t : ℝ := x - y - (k : ℝ)
  by_cases ht : |t| ≤ 1 / 2
  · have hrt : round t = 0 ∨ |t| = 1 / 2 := by
      by_cases hlt : |t| < 1 / 2
      · left
        rw [abs_lt] at hlt
        exact round_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
      · right; linarith
    rcases hrt with h0 | heq
    · simp [h0]
    · exact (abs_sub_round t).trans heq.ge
  · push Not at ht
    exact (abs_sub_round t).trans ht.le

theorem torusDist_symm (x y : ℝ) : torusDist x y = torusDist y x := by
  apply le_antisymm
  · have h := torusDist_le_abs_sub_int x y (-round (y - x))
    rw [Int.cast_neg, ← abs_neg] at h
    exact h.trans_eq (by simp only [torusDist]; congr 1; ring)
  · have h := torusDist_le_abs_sub_int y x (-round (x - y))
    rw [Int.cast_neg, ← abs_neg] at h
    exact h.trans_eq (by simp only [torusDist]; congr 1; ring)

theorem torusDist_triangle (x y z : ℝ) : torusDist x z ≤ torusDist x y + torusDist y z := by
  calc torusDist x z
      ≤ |x - z - ((round (x - y) + round (y - z) : ℤ) : ℝ)| :=
        torusDist_le_abs_sub_int x z _
    _ = |(x - y - (round (x - y) : ℝ)) + (y - z - (round (y - z) : ℝ))| := by
        rw [Int.cast_add]; ring_nf
    _ ≤ |x - y - (round (x - y) : ℝ)| + |y - z - (round (y - z) : ℝ)| := abs_add_le _ _
    _ = torusDist x y + torusDist y z := rfl

@[simp] theorem torusDist_add_int_left (x y : ℝ) (k : ℤ) :
    torusDist (x + (k : ℝ)) y = torusDist x y := by
  simp only [torusDist]
  have hr : round (x + (k : ℝ) - y) = round (x - y) + k := by
    rw [show x + (k : ℝ) - y = (x - y) + (k : ℝ) by ring, round_add_intCast]
  rw [hr, Int.cast_add]; ring_nf

@[simp] theorem torusDist_add_int_right (x y : ℝ) (k : ℤ) :
    torusDist x (y + (k : ℝ)) = torusDist x y := by
  rw [torusDist_symm, torusDist_add_int_left, torusDist_symm]

@[simp] theorem torusDist_sub_int_left (x y : ℝ) (k : ℤ) :
    torusDist (x - (k : ℝ)) y = torusDist x y := by
  have := torusDist_add_int_left x y (-k)
  simpa [sub_eq_add_neg] using this

@[simp] theorem torusDist_neg_neg (x y : ℝ) : torusDist (-x) (-y) = torusDist x y := by
  rw [torusDist_symm]
  have : -y - -x = x - y := by ring
  simp [torusDist, this]

theorem torusDist_sub_zero (x y : ℝ) : torusDist (x - y) 0 = torusDist x y := by
  simp [torusDist]

theorem torusDist_add_zero_eq_sub_neg (x y : ℝ) : torusDist (x + y) 0 = torusDist x (1 - y) := by
  have h : x + y = (x - (1 - y)) + ((1 : ℤ) : ℝ) := by norm_num; ring
  rw [h, torusDist_add_int_left, torusDist_sub_zero]

/-- Elementary lower bound `4 * torusDist ω 0 ≤ ‖cexp (2πi ω) - 1‖`. -/
theorem four_mul_torusDist_le_norm_exp_sub_one (ω : ℝ) :
    4 * torusDist ω 0 ≤ ‖Complex.exp (2 * π * I * (ω : ℂ)) - 1‖ := by
  set t : ℝ := ω - (round ω : ℝ)
  have ht_abs : |t| = torusDist ω 0 := by simp [torusDist, t]
  have ht_le : |t| ≤ 1 / 2 := abs_sub_round ω
  have hexp_eq : Complex.exp (2 * π * I * (ω : ℂ)) = Complex.exp (2 * π * I * (t : ℂ)) := by
    have hsplit : (2 * π * I * (ω : ℂ)) =
        2 * π * I * (t : ℂ) + ((round ω : ℤ) : ℂ) * (2 * π * I) := by
      simp only [t, Complex.ofReal_sub, Complex.ofReal_intCast]; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp_eq]
  have hfac : Complex.exp (2 * π * I * (t : ℂ)) - 1 =
      Complex.exp (π * I * (t : ℂ)) * (2 * I * (Real.sin (π * t) : ℂ)) := by
    have hsin : (Real.sin (π * t) : ℂ) =
        (Complex.exp (π * I * (t : ℂ)) - Complex.exp (-(π * I * (t : ℂ)))) / (2 * I) := by
      rw [Complex.ofReal_sin, Complex.sin, Complex.ofReal_mul]
      have h1 : -((π : ℂ) * (t : ℂ)) * I = -(π * I * (t : ℂ)) := by ring
      have h2 : (π : ℂ) * (t : ℂ) * I = π * I * (t : ℂ) := by ring
      rw [h1, h2]
      field_simp [I_ne_zero]
      linear_combination (Complex.exp (-(π * I * (t : ℂ))) - Complex.exp (π * I * (t : ℂ))) * I_sq
    rw [hsin, mul_div_cancel₀ _ (by simp [I_ne_zero]), mul_sub, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    · congr 1; ring
    · simp
  rw [hfac, norm_mul,
    show π * I * (t : ℂ) = ((π * t : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsin_abs : |Real.sin (π * t)| = Real.sin (π * |t|) := by
    have hpi : 0 ≤ π * |t| := by positivity
    have hpi2 : π * |t| ≤ π / 2 := by nlinarith [Real.pi_pos]
    have hsin_nn : 0 ≤ Real.sin (π * |t|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hpi (by linarith [Real.pi_pos])
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0] at hsin_nn ⊢
      exact abs_of_nonneg hsin_nn
    · rw [abs_of_neg ht0] at hsin_nn ⊢
      have hneg : Real.sin (π * (-t)) = -Real.sin (π * t) := by rw [mul_neg, Real.sin_neg]
      rw [hneg] at hsin_nn ⊢
      exact abs_of_nonpos (by linarith)
  rw [hsin_abs, ht_abs]
  have hmul := Real.mul_le_sin (x := π * |t|) (by positivity) (by nlinarith [Real.pi_pos])
  have hsimp : 2 / π * (π * |t|) = 2 * |t| := by field_simp [Real.pi_ne_zero]
  rw [hsimp, ht_abs] at hmul
  linarith

theorem norm_exp_neg_sub_one_eq (ω : ℝ) :
    ‖Complex.exp (-(2 * π * I * (ω : ℂ))) - 1‖ = ‖Complex.exp (2 * π * I * (ω : ℂ)) - 1‖ := by
  have h : Complex.exp (-(2 * π * I * (ω : ℂ))) - 1 =
      -Complex.exp (-(2 * π * I * (ω : ℂ))) * (Complex.exp (2 * π * I * (ω : ℂ)) - 1) := by
    rw [mul_sub, neg_mul, neg_mul, ← Complex.exp_add]
    simp [sub_eq_add_neg, add_comm]
  rw [h, norm_mul, norm_neg,
    show -(2 * π * I * (ω : ℂ)) = ((-(2 * π * ω) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-! ### Section 2: Forward differences and N-fold summation by parts -/

/-- `k`-th forward difference of a sequence `f : ℤ → ℝ`. -/
def fwdDiff : ℕ → (ℤ → ℝ) → ℤ → ℝ
  | 0, f, n => f n
  | k + 1, f, n => fwdDiff k f (n + 1) - fwdDiff k f n

@[simp] theorem fwdDiff_zero (f : ℤ → ℝ) (n : ℤ) : fwdDiff 0 f n = f n := rfl

@[simp] theorem fwdDiff_succ (k : ℕ) (f : ℤ → ℝ) (n : ℤ) :
    fwdDiff (k + 1) f n = fwdDiff k f (n + 1) - fwdDiff k f n := rfl

theorem fwdDiff_support {A B : ℤ} {f : ℤ → ℝ} (hf : ∀ n : ℤ, n < A ∨ B ≤ n → f n = 0) :
    ∀ k : ℕ, ∀ n : ℤ, n < A - k ∨ B ≤ n → fwdDiff k f n = 0
  | 0, n, hn => hf n (by simpa using hn)
  | k + 1, n, hn => by
    rw [fwdDiff_succ]
    have h1 : fwdDiff k f (n + 1) = 0 := fwdDiff_support hf k (n + 1) (by omega)
    have h2 : fwdDiff k f n = 0 := fwdDiff_support hf k n (by omega)
    rw [h1, h2, sub_self]

/-- Single step of summation by parts on `ℤ`. -/
theorem sum_by_parts_one {A B : ℤ} {f : ℤ → ℝ} (hf : ∀ n : ℤ, n < A ∨ B ≤ n → f n = 0)
    (ω : ℝ) :
    (Complex.exp (-(2 * π * I * (ω : ℂ))) - 1) *
        ∑ n ∈ Finset.Ico A B, (f n : ℂ) * Complex.exp (2 * π * I * (n : ℂ) * (ω : ℂ)) =
      ∑ n ∈ Finset.Ico (A - 1) B,
        ((f (n + 1) - f n : ℝ) : ℂ) * Complex.exp (2 * π * I * (n : ℂ) * (ω : ℂ)) := by
  by_cases hAB : B ≤ A
  · have h1 : Finset.Ico A B = ∅ := Finset.Ico_eq_empty (not_lt.mpr hAB)
    rw [h1, sum_empty, mul_zero]
    symm; refine sum_eq_zero fun n hn ↦ ?_
    rw [Finset.mem_Ico] at hn
    have hf1 : f (n + 1) = 0 := hf (n + 1) (by omega)
    have hf0 : f n = 0 := hf n (by omega)
    simp [hf1, hf0]
  · push Not at hAB
    rw [sub_mul, one_mul, mul_sum]
    have hshift :
        ∑ n ∈ Finset.Ico A B,
          Complex.exp (-(2 * π * I * (ω : ℂ))) *
            ((f n : ℂ) * Complex.exp (2 * π * I * (n : ℂ) * (ω : ℂ))) =
        ∑ m ∈ Finset.Ico (A - 1) (B - 1),
          (f (m + 1) : ℂ) * Complex.exp (2 * π * I * (m : ℂ) * (ω : ℂ)) := by
      refine sum_bij (fun n _ ↦ n - 1) (fun n hn ↦ ?_) (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ ⟨m + 1, ?_, by omega⟩) (fun n _ ↦ ?_)
      · rw [Finset.mem_Ico] at hn ⊢; omega
      · rw [Finset.mem_Ico] at hm ⊢; omega
      · rw [Int.sub_add_cancel]
        have hexp : Complex.exp (-(2 * π * I * (ω : ℂ))) *
            Complex.exp (2 * π * I * (n : ℂ) * (ω : ℂ)) =
            Complex.exp (2 * π * I * ((n - 1 : ℤ) : ℂ) * (ω : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [← mul_assoc, mul_comm (Complex.exp _) (f n : ℂ), mul_assoc, hexp]
    rw [hshift]
    have hsub1 : Finset.Ico (A - 1) (B - 1) ⊆ Finset.Ico (A - 1) B :=
      Finset.Ico_subset_Ico_right (by omega)
    have hsub2 : Finset.Ico A B ⊆ Finset.Ico (A - 1) B :=
      Finset.Ico_subset_Ico_left (by omega)
    rw [sum_subset hsub1 (fun m hm hnot ↦ by
          rw [Finset.mem_Ico] at hm hnot
          have : B ≤ m + 1 := by omega
          simp [hf (m + 1) (Or.inr this)]),
      sum_subset hsub2 (fun m hm hnot ↦ by
          rw [Finset.mem_Ico] at hm hnot
          have : m < A := by omega
          simp [hf m (Or.inl this)]),
      ← sum_sub_distrib]
    refine sum_congr rfl fun m _ ↦ ?_
    push_cast; ring

/-- `N`-fold summation by parts on `ℤ`. -/
theorem sum_by_parts_iter (N : ℕ) {A B : ℤ} {f : ℤ → ℝ}
    (hf : ∀ n : ℤ, n < A ∨ B ≤ n → f n = 0) (ω : ℝ) :
    (Complex.exp (-(2 * π * I * (ω : ℂ))) - 1) ^ N *
        ∑ n ∈ Finset.Ico A B, (f n : ℂ) * Complex.exp (2 * π * I * (n : ℂ) * (ω : ℂ)) =
      ∑ n ∈ Finset.Ico (A - N) B,
        (fwdDiff N f n : ℂ) * Complex.exp (2 * π * I * (n : ℂ) * (ω : ℂ)) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih]
    have hsupp := fwdDiff_support hf k
    have hstep := sum_by_parts_one (A := A - k) (B := B) (f := fwdDiff k f) hsupp ω
    rw [hstep, show A - (k : ℤ) - 1 = A - ((k + 1 : ℕ) : ℤ) by push_cast; omega]
    rfl

/-- Decay bound for a compactly supported Fourier sum via `N`-fold summation by parts. -/
theorem norm_fourierSum_mul_decay (N : ℕ) {A B : ℤ} {f : ℤ → ℝ}
    (hf : ∀ n : ℤ, n < A ∨ B ≤ n → f n = 0) {L : ℝ} (hL : 0 < L) (ω : ℝ) :
    (1 + L * torusDist ω 0) ^ N *
        ‖∑ n ∈ Finset.Ico A B, (f n : ℂ) * Complex.exp (2 * π * I * (n : ℂ) * (ω : ℂ))‖ ≤
      2 ^ N * (∑ n ∈ Finset.Ico A B, |f n| +
        (L / 4) ^ N * ∑ n ∈ Finset.Ico (A - N) B, |fwdDiff N f n|) := by
  set S : ℂ := ∑ n ∈ Finset.Ico A B, (f n : ℂ) * Complex.exp (2 * π * I * (n : ℂ) * (ω : ℂ))
  have hS0 : ‖S‖ ≤ ∑ n ∈ Finset.Ico A B, |f n| := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show 2 * π * I * (n : ℂ) * (ω : ℂ) = ((2 * π * (n : ℝ) * ω : ℝ) : ℂ) * I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hSN :
      (4 * torusDist ω 0) ^ N * ‖S‖ ≤ ∑ n ∈ Finset.Ico (A - N) B, |fwdDiff N f n| := by
    have h1 :
        (4 * torusDist ω 0) ^ N ≤ ‖Complex.exp (-(2 * π * I * (ω : ℂ))) - 1‖ ^ N := by
      rw [norm_exp_neg_sub_one_eq]
      exact pow_le_pow_left₀ (by positivity [torusDist_nonneg ω 0])
        (four_mul_torusDist_le_norm_exp_sub_one ω) N
    calc (4 * torusDist ω 0) ^ N * ‖S‖
        ≤ ‖Complex.exp (-(2 * π * I * (ω : ℂ))) - 1‖ ^ N * ‖S‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg S)
      _ = ‖(Complex.exp (-(2 * π * I * (ω : ℂ))) - 1) ^ N * S‖ := by
          rw [norm_mul, norm_pow]
      _ = ‖∑ n ∈ Finset.Ico (A - N) B,
            (fwdDiff N f n : ℂ) * Complex.exp (2 * π * I * (n : ℂ) * (ω : ℂ))‖ := by
          rw [sum_by_parts_iter N hf ω]
      _ ≤ ∑ n ∈ Finset.Ico (A - N) B, |fwdDiff N f n| := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            show 2 * π * I * (n : ℂ) * (ω : ℂ) =
                ((2 * π * (n : ℝ) * ω : ℝ) : ℂ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
  have hpow : (1 + L * torusDist ω 0) ^ N ≤ 2 ^ N * (1 + (L * torusDist ω 0) ^ N) := by
    have hnn : 0 ≤ L * torusDist ω 0 := mul_nonneg hL.le (torusDist_nonneg ω 0)
    have h2N : (0 : ℝ) ≤ (2 : ℝ) ^ N := by positivity
    rcases le_total 1 (L * torusDist ω 0) with h | h
    · calc (1 + L * torusDist ω 0) ^ N ≤ (2 * (L * torusDist ω 0)) ^ N :=
            pow_le_pow_left₀ (by linarith) (by linarith) N
        _ = 2 ^ N * (L * torusDist ω 0) ^ N := mul_pow _ _ _
        _ ≤ 2 ^ N * (1 + (L * torusDist ω 0) ^ N) := by nlinarith
    · calc (1 + L * torusDist ω 0) ^ N ≤ (2 : ℝ) ^ N :=
            pow_le_pow_left₀ (by linarith) (by linarith) N
        _ ≤ 2 ^ N * (1 + (L * torusDist ω 0) ^ N) := by
            have : (0 : ℝ) ≤ (L * torusDist ω 0) ^ N := pow_nonneg hnn N
            nlinarith
  have hLterm : (L * torusDist ω 0) ^ N * ‖S‖ ≤
      (L / 4) ^ N * ∑ n ∈ Finset.Ico (A - N) B, |fwdDiff N f n| := by
    rw [show L * torusDist ω 0 = (L / 4) * (4 * torusDist ω 0) by ring, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hSN (by positivity)
  calc (1 + L * torusDist ω 0) ^ N * ‖S‖
      ≤ 2 ^ N * (1 + (L * torusDist ω 0) ^ N) * ‖S‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg S)
    _ = 2 ^ N * (‖S‖ + (L * torusDist ω 0) ^ N * ‖S‖) := by ring
    _ ≤ 2 ^ N * (∑ n ∈ Finset.Ico A B, |f n| +
          (L / 4) ^ N * ∑ n ∈ Finset.Ico (A - N) B, |fwdDiff N f n|) :=
        mul_le_mul_of_nonneg_left (add_le_add hS0 hLterm) (by positivity)

/-! ### Section 3: Lightweight derivative chains `HasDerivChain` and `HasDerivChainOn` -/

/-- `HasDerivChain N f M` asserts that `f : ℝ → ℝ` has `N` global derivatives on `ℝ` with
`|f^{(k)}(x)| ≤ M k` for all `0 ≤ k ≤ N` and `x : ℝ`. -/
def HasDerivChain : ℕ → (ℝ → ℝ) → (ℕ → ℝ) → Prop
  | 0, f, M => ∀ x, |f x| ≤ M 0
  | k + 1, f, M =>
      (∀ x, |f x| ≤ M 0) ∧
      ∃ f' : ℝ → ℝ, (∀ x, HasDerivAt f (f' x) x) ∧
        HasDerivChain k f' (fun m ↦ M (m + 1))

/-- Open-interval version of `HasDerivChain` on `Ioo a b`. -/
def HasDerivChainOn (a b : ℝ) : ℕ → (ℝ → ℝ) → (ℕ → ℝ) → Prop
  | 0, f, M => ∀ x ∈ Ioo a b, |f x| ≤ M 0
  | k + 1, f, M =>
      (∀ x ∈ Ioo a b, |f x| ≤ M 0) ∧
      ∃ f' : ℝ → ℝ, (∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) ∧
        HasDerivChainOn a b k f' (fun m ↦ M (m + 1))

theorem HasDerivChain.bound_zero {N : ℕ} {f : ℝ → ℝ} {M : ℕ → ℝ}
    (h : HasDerivChain N f M) : ∀ x, |f x| ≤ M 0 := by
  cases N with
  | zero => exact h
  | succ k => exact h.1

theorem HasDerivChain.mono {N : ℕ} {f : ℝ → ℝ} {M M' : ℕ → ℝ}
    (h : HasDerivChain N f M) (hM : ∀ k ≤ N, M k ≤ M' k) :
    HasDerivChain N f M' := by
  induction N generalizing f M M' with
  | zero => exact fun x ↦ (h x).trans (hM 0 le_rfl)
  | succ k ih =>
    rcases h with ⟨h0, f', hf', hc⟩
    refine ⟨fun x ↦ (h0 x).trans (hM 0 (Nat.zero_le _)), f', hf',
      ih hc fun m hm ↦ hM (m + 1) (Nat.succ_le_succ hm)⟩

theorem HasDerivChain.of_le {N N' : ℕ} (hNN' : N' ≤ N) {f : ℝ → ℝ} {M : ℕ → ℝ}
    (h : HasDerivChain N f M) : HasDerivChain N' f M := by
  induction N' generalizing N f M with
  | zero => exact h.bound_zero
  | succ k ih =>
    cases N with
    | zero => omega
    | succ n =>
      rcases h with ⟨h0, f', hf', hc⟩
      exact ⟨h0, f', hf', ih (Nat.le_of_succ_le_succ hNN') hc⟩

theorem HasDerivChain.const (N : ℕ) (c : ℝ) :
    HasDerivChain N (fun _ ↦ c) (fun k ↦ if k = 0 then |c| else 0) := by
  induction N generalizing c with
  | zero => intro _; simp
  | succ k ih =>
    refine ⟨fun _ ↦ by simp, fun _ ↦ 0, fun x ↦ hasDerivAt_const x c, ?_⟩
    exact (ih 0).mono fun m _ ↦ by simp

theorem HasDerivChain.add {N : ℕ} {f g : ℝ → ℝ} {Mf Mg : ℕ → ℝ}
    (hf : HasDerivChain N f Mf) (hg : HasDerivChain N g Mg) :
    HasDerivChain N (fun x ↦ f x + g x) (fun k ↦ Mf k + Mg k) := by
  induction N generalizing f g Mf Mg with
  | zero => exact fun x ↦ (abs_add_le _ _).trans (add_le_add (hf x) (hg x))
  | succ k ih =>
    rcases hf with ⟨hf0, f', hf', hfc⟩
    rcases hg with ⟨hg0, g', hg', hgc⟩
    exact ⟨fun x ↦ (abs_add_le _ _).trans (add_le_add (hf0 x) (hg0 x)),
      fun x ↦ f' x + g' x, fun x ↦ (hf' x).add (hg' x), ih hfc hgc⟩

theorem HasDerivChain.neg {N : ℕ} {f : ℝ → ℝ} {M : ℕ → ℝ} (hf : HasDerivChain N f M) :
    HasDerivChain N (fun x ↦ -f x) M := by
  induction N generalizing f M with
  | zero => exact fun x ↦ by simpa [abs_neg] using hf x
  | succ k ih =>
    rcases hf with ⟨h0, f', hf', hc⟩
    exact ⟨fun x ↦ by simpa [abs_neg] using h0 x,
      fun x ↦ -f' x, fun x ↦ (hf' x).neg, ih hc⟩

theorem HasDerivChain.sub {N : ℕ} {f g : ℝ → ℝ} {Mf Mg : ℕ → ℝ}
    (hf : HasDerivChain N f Mf) (hg : HasDerivChain N g Mg) :
    HasDerivChain N (fun x ↦ f x - g x) (fun k ↦ Mf k + Mg k) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem HasDerivChain.const_mul {N : ℕ} (c : ℝ) {f : ℝ → ℝ} {M : ℕ → ℝ}
    (hf : HasDerivChain N f M) :
    HasDerivChain N (fun x ↦ c * f x) (fun k ↦ |c| * M k) := by
  induction N generalizing f M with
  | zero =>
    exact fun x ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf x) (abs_nonneg c)
  | succ k ih =>
    rcases hf with ⟨h0, f', hf', hc⟩
    exact ⟨fun x ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h0 x) (abs_nonneg c),
      fun x ↦ c * f' x, fun x ↦ (hf' x).const_mul c, ih hc⟩

theorem HasDerivChain.nonneg {N : ℕ} {f : ℝ → ℝ} {M : ℕ → ℝ}
    (hf : HasDerivChain N f M) : ∀ k ≤ N, 0 ≤ M k := by
  induction N generalizing f M with
  | zero =>
    intro k hk; rw [Nat.le_zero.mp hk]; exact (abs_nonneg (f 0)).trans (hf 0)
  | succ n ih =>
    intro k hk
    rcases hf with ⟨h0, f', _, hc⟩
    cases k with
    | zero => exact (abs_nonneg (f 0)).trans (h0 0)
    | succ m => exact ih hc m (Nat.le_of_succ_le_succ hk)

/-- Leibniz product bound for `HasDerivChain`. -/
def leibnizBound (Mf Mg : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (k + 1), (k.choose j : ℝ) * Mf j * Mg (k - j)

@[simp] theorem leibnizBound_zero (Mf Mg : ℕ → ℝ) :
    leibnizBound Mf Mg 0 = Mf 0 * Mg 0 := by
  simp [leibnizBound]

theorem leibnizBound_succ (Mf Mg : ℕ → ℝ) (k : ℕ) :
    leibnizBound Mf Mg (k + 1) =
      leibnizBound (fun m ↦ Mf (m + 1)) Mg k + leibnizBound Mf (fun m ↦ Mg (m + 1)) k := by
  simp only [leibnizBound]
  rw [sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  have h1 :
      ∑ j ∈ range (k + 1), ((k + 1).choose (j + 1) : ℝ) * Mf (j + 1) * Mg (k + 1 - (j + 1)) =
      ∑ j ∈ range (k + 1), ((k.choose j : ℝ) + (k.choose (j + 1) : ℝ)) *
        Mf (j + 1) * Mg (k - j) := by
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ]
  rw [h1]
  simp_rw [add_mul]
  rw [sum_add_distrib]
  have h2 : ∑ j ∈ range (k + 1), (k.choose (j + 1) : ℝ) * Mf (j + 1) * Mg (k - j) +
      Mf 0 * Mg (k + 1) =
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * Mf j * Mg (k - j + 1) := by
    rw [sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul, add_zero]
    rw [sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    congr 1
    refine sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [show k - j = k - (j + 1) + 1 by omega]
  linarith

theorem HasDerivChain.mul {N : ℕ} {f g : ℝ → ℝ} {Mf Mg : ℕ → ℝ}
    (hf : HasDerivChain N f Mf) (hg : HasDerivChain N g Mg) :
    HasDerivChain N (fun x ↦ f x * g x) (leibnizBound Mf Mg) := by
  induction N generalizing f g Mf Mg with
  | zero =>
    intro x
    rw [leibnizBound_zero, abs_mul]
    exact mul_le_mul (hf x) (hg x) (abs_nonneg _) ((abs_nonneg (f x)).trans (hf x))
  | succ k ih =>
    rcases hf with ⟨hf0, f', hf', hfc⟩
    rcases hg with ⟨hg0, g', hg', hgc⟩
    have hf_k : HasDerivChain k f Mf :=
      (HasDerivChain.of_le (Nat.le_succ k) ⟨hf0, f', hf', hfc⟩)
    have hg_k : HasDerivChain k g Mg :=
      (HasDerivChain.of_le (Nat.le_succ k) ⟨hg0, g', hg', hgc⟩)
    refine ⟨fun x ↦ ?_, fun x ↦ f' x * g x + f x * g' x, fun x ↦ (hf' x).mul (hg' x), ?_⟩
    · rw [leibnizBound_zero, abs_mul]
      exact mul_le_mul (hf0 x) (hg0 x) (abs_nonneg _) ((abs_nonneg (f x)).trans (hf0 x))
    · have hsum := (ih hfc hg_k).add (ih hf_k hgc)
      exact hsum.mono fun m _ ↦ le_of_eq (leibnizBound_succ Mf Mg m).symm

theorem HasDerivChain.comp_affine {N : ℕ} {f : ℝ → ℝ} {M : ℕ → ℝ}
    (hf : HasDerivChain N f M) (a b : ℝ) :
    HasDerivChain N (fun x ↦ f (a * x + b)) (fun k ↦ |a| ^ k * M k) := by
  induction N generalizing f M with
  | zero => exact fun x ↦ by simpa using hf (a * x + b)
  | succ k ih =>
    rcases hf with ⟨h0, f', hf', hc⟩
    refine ⟨fun x ↦ by simpa using h0 (a * x + b),
      fun x ↦ a * f' (a * x + b), fun x ↦ ?_, ?_⟩
    · have hlin : HasDerivAt (fun x : ℝ ↦ a * x + b) a x := by
        simpa using ((hasDerivAt_id x).const_mul a).add_const b
      have hcomp := (hf' (a * x + b)).comp x hlin
      simpa [Function.comp_def, mul_comm] using hcomp
    · have h1 := (ih hc).const_mul a
      exact h1.mono fun m _ ↦ by
        dsimp only; rw [pow_succ', mul_assoc]

theorem HasDerivChain.comp_sin_cos {N : ℕ} {g : ℝ → ℝ} {M : ℕ → ℝ}
    (hg : HasDerivChain N g M) :
    ∃ M' : ℕ → ℝ,
      HasDerivChain N (fun x ↦ Real.sin (g x)) M' ∧
      HasDerivChain N (fun x ↦ Real.cos (g x)) M' := by
  induction N generalizing g M with
  | zero =>
    exact ⟨fun _ ↦ 1, fun x ↦ Real.abs_sin_le_one (g x),
      fun x ↦ Real.abs_cos_le_one (g x)⟩
  | succ k ih =>
    rcases hg with ⟨hg0, g', hg', hgc⟩
    have hg_k : HasDerivChain k g M := HasDerivChain.of_le (Nat.le_succ k) ⟨hg0, g', hg', hgc⟩
    obtain ⟨M', hsin, hcos⟩ := ih hg_k
    let M'' : ℕ → ℝ := fun m ↦
      if m = 0 then 1 else leibnizBound M' (fun r ↦ M (r + 1)) (m - 1)
    refine ⟨M'', ?_, ?_⟩
    · refine ⟨fun x ↦ by simpa [M''] using Real.abs_sin_le_one (g x),
        fun x ↦ Real.cos (g x) * g' x, fun x ↦ (Real.hasDerivAt_sin (g x)).comp x (hg' x), ?_⟩
      exact (hcos.mul hgc).mono fun m _ ↦ by simp [M'']
    · refine ⟨fun x ↦ by simpa [M''] using Real.abs_cos_le_one (g x),
        fun x ↦ -(Real.sin (g x) * g' x), fun x ↦ ?_, ?_⟩
      · have h := (Real.hasDerivAt_cos (g x)).comp x (hg' x)
        simpa [Function.comp_def, neg_mul] using h
      · exact (hsin.mul hgc).neg.mono fun m _ ↦ by simp [M'']

/-- Multiply a globally smooth compactly supported function `f` (vanishing outside `(a, b)`) by a
function `g` smooth on a strictly larger open interval `(a', b')`. -/
theorem HasDerivChain.mul_of_support_subset {a' a b b' : ℝ} (ha : a' < a) (hab : a ≤ b)
    (hb : b < b') {N : ℕ} {f g : ℝ → ℝ} {Mf Mg : ℕ → ℝ}
    (hf : HasDerivChain N f Mf) (hsupp : ∀ x, x ≤ a ∨ b ≤ x → f x = 0)
    (hg : HasDerivChainOn a' b' N g Mg) :
    HasDerivChain N (fun x ↦ if x ∈ Ioo a' b' then f x * g x else 0) (leibnizBound Mf Mg) := by
  have hm_mem : (a' + b') / 2 ∈ Ioo a' b' := ⟨by linarith, by linarith⟩
  have hzero_deriv : ∀ {h h' : ℝ → ℝ}, (∀ x, HasDerivAt h (h' x) x) →
      (∀ x, x ≤ a ∨ b ≤ x → h x = 0) → ∀ x, x ≤ a ∨ b ≤ x → h' x = 0 := by
    intro h h' hh' h0 x hx
    have hslope : Tendsto (slope h x) (𝓝[≠] x) (𝓝 (h' x)) :=
      hasDerivAt_iff_tendsto_slope.mp (hh' x)
    rcases hx with hxa | hbx
    · have hle : 𝓝[<] x ≤ 𝓝[≠] x := nhdsWithin_mono x fun _ hy ↦ ne_of_lt hy
      have h1 : Tendsto (slope h x) (𝓝[<] x) (𝓝 (h' x)) := hslope.mono_left hle
      have h2 : Tendsto (slope h x) (𝓝[<] x) (𝓝 (0 : ℝ)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        simp [slope_def_field, h0 x (Or.inl hxa), h0 y (Or.inl (le_trans (le_of_lt hy) hxa))]
      exact tendsto_nhds_unique h1 h2
    · have hle : 𝓝[>] x ≤ 𝓝[≠] x := nhdsWithin_mono x fun _ hy ↦ ne_of_gt hy
      have h1 : Tendsto (slope h x) (𝓝[>] x) (𝓝 (h' x)) := hslope.mono_left hle
      have h2 : Tendsto (slope h x) (𝓝[>] x) (𝓝 (0 : ℝ)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        simp [slope_def_field, h0 x (Or.inr hbx), h0 y (Or.inr (le_trans hbx (le_of_lt hy)))]
      exact tendsto_nhds_unique h1 h2
  have hof_le : ∀ {k : ℕ} {h : ℝ → ℝ} {M : ℕ → ℝ},
      HasDerivChainOn a' b' (k + 1) h M → HasDerivChainOn a' b' k h M := by
    intro k
    induction k with
    | zero => intro h M hh; exact hh.1
    | succ m ihm =>
      intro h M ⟨h0, h', hh', hc⟩
      exact ⟨h0, h', hh', ihm hc⟩
  induction N generalizing f g Mf Mg with
  | zero =>
    intro x
    dsimp only
    rw [leibnizBound_zero]
    split_ifs with hx
    · rw [abs_mul]
      exact mul_le_mul (hf x) (hg x hx) (abs_nonneg _) ((abs_nonneg (f x)).trans (hf x))
    · rw [abs_zero]
      exact mul_nonneg ((abs_nonneg _).trans (hf 0)) ((abs_nonneg _).trans (hg _ hm_mem))
  | succ k ih =>
    rcases hf with ⟨hf0, f', hf', hfc⟩
    rcases hg with ⟨hg0, g', hg', hgc⟩
    have hf'_supp : ∀ x, x ≤ a ∨ b ≤ x → f' x = 0 := hzero_deriv hf' hsupp
    have hf_k : HasDerivChain k f Mf := HasDerivChain.of_le (Nat.le_succ k) ⟨hf0, f', hf', hfc⟩
    have hg_k : HasDerivChainOn a' b' k g Mg := hof_le ⟨hg0, g', hg', hgc⟩
    refine ⟨fun x ↦ ?_,
      fun x ↦ (if x ∈ Ioo a' b' then f' x * g x else 0) +
        (if x ∈ Ioo a' b' then f x * g' x else 0),
      fun x ↦ ?_, ?_⟩
    · dsimp only
      rw [leibnizBound_zero]
      split_ifs with hx
      · rw [abs_mul]
        exact mul_le_mul (hf0 x) (hg0 x hx) (abs_nonneg _) ((abs_nonneg (f x)).trans (hf0 x))
      · rw [abs_zero]
        exact mul_nonneg ((abs_nonneg _).trans (hf0 0)) ((abs_nonneg _).trans (hg0 _ hm_mem))
    · by_cases hx : x ∈ Ioo a' b'
      · have hopen : Ioo a' b' ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
        have hev :
            (fun y ↦ if y ∈ Ioo a' b' then f y * g y else 0) =ᶠ[𝓝 x] (fun y ↦ f y * g y) := by
          filter_upwards [hopen] with y hy; simp [hy]
        simpa [hx] using ((hf' x).mul (hg' x hx)).congr_of_eventuallyEq hev
      · have hxout : x < a ∨ b < x := by
          rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx
          rcases hx with hxa' | hb'x
          · exact Or.inl (lt_of_le_of_lt hxa' ha)
          · exact Or.inr (lt_of_lt_of_le hb hb'x)
        have hev :
            (fun y ↦ if y ∈ Ioo a' b' then f y * g y else 0) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          rcases hxout with hlt | hgt
          · filter_upwards [gt_mem_nhds hlt] with y hy
            split_ifs <;> simp [hsupp y (Or.inl hy.le)]
          · filter_upwards [lt_mem_nhds hgt] with y hy
            split_ifs <;> simp [hsupp y (Or.inr hy.le)]
        simpa [hx] using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
    · exact ((ih hfc hf'_supp hg_k).add (ih hf_k hsupp hgc)).mono fun m _ ↦
        le_of_eq (leibnizBound_succ Mf Mg m).symm

/-! ### Section 4: Forward-difference bound from `HasDerivChain` -/

/-- `k`-th forward difference of a real-valued function `f : ℝ → ℝ` with step `1`. -/
def realFwdDiff : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, x => f x
  | k + 1, f, x => realFwdDiff k f (x + 1) - realFwdDiff k f x

theorem realFwdDiff_int (k : ℕ) (f : ℝ → ℝ) (n : ℤ) :
    realFwdDiff k f (n : ℝ) = fwdDiff k (fun m : ℤ ↦ f (m : ℝ)) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [realFwdDiff, fwdDiff_succ]
    rw [← ih n, ← ih (n + 1), Int.cast_add, Int.cast_one]

theorem realFwdDiff_succ_inner (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    realFwdDiff (k + 1) f x = realFwdDiff k (fun y ↦ f (y + 1) - f y) x := by
  induction k generalizing f x with
  | zero => rfl
  | succ k ih =>
    change realFwdDiff (k + 1) f (x + 1) - realFwdDiff (k + 1) f x =
      realFwdDiff k (fun y ↦ f (y + 1) - f y) (x + 1) -
        realFwdDiff k (fun y ↦ f (y + 1) - f y) x
    rw [ih f (x + 1), ih f x]

theorem HasDerivChain.diff_one {N : ℕ} {f : ℝ → ℝ} {M : ℕ → ℝ}
    (hf : HasDerivChain (N + 1) f M) :
    HasDerivChain N (fun x ↦ f (x + 1) - f x) (fun m ↦ M (m + 1)) := by
  induction N generalizing f M with
  | zero =>
    rcases hf with ⟨_, f', hf', hc⟩
    intro x
    dsimp only
    have hcont : ContinuousOn f (Icc x (x + 1)) :=
      fun y _ ↦ (hf' y).continuousAt.continuousWithinAt
    obtain ⟨c, _, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : x < x + 1) hcont
      (fun y _ ↦ hf' y)
    have hsub : f (x + 1) - f x = f' c := by
      rw [show x + 1 - x = (1 : ℝ) by ring, div_one] at hc_eq; exact hc_eq.symm
    rw [hsub]; exact hc c
  | succ k ih =>
    rcases hf with ⟨_, f', hf', hc⟩
    refine ⟨fun x ↦ ?_, fun x ↦ f' (x + 1) - f' x, fun x ↦ ?_, ih hc⟩
    · dsimp only
      have hcont : ContinuousOn f (Icc x (x + 1)) :=
        fun y _ ↦ (hf' y).continuousAt.continuousWithinAt
      obtain ⟨c, _, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : x < x + 1) hcont
        (fun y _ ↦ hf' y)
      have hsub : f (x + 1) - f x = f' c := by
        rw [show x + 1 - x = (1 : ℝ) by ring, div_one] at hc_eq; exact hc_eq.symm
      rw [hsub]; exact hc.1 c
    · have h1 : HasDerivAt (fun y : ℝ ↦ f (y + 1)) (f' (x + 1)) x := by
        simpa [Function.comp_def] using (hf' (x + 1)).comp x ((hasDerivAt_id x).add_const (1 : ℝ))
      exact h1.sub (hf' x)

/-- Mean Value Theorem bound on `N`-th forward differences. -/
theorem HasDerivChain.abs_realFwdDiff_le {N : ℕ} {f : ℝ → ℝ} {M : ℕ → ℝ}
    (hf : HasDerivChain N f M) (x : ℝ) : |realFwdDiff N f x| ≤ M N := by
  induction N generalizing f M with
  | zero => exact hf x
  | succ k ih =>
    rw [realFwdDiff_succ_inner]
    exact ih hf.diff_one

theorem HasDerivChain.abs_fwdDiff_le {N : ℕ} {f : ℝ → ℝ} {M : ℕ → ℝ}
    (hf : HasDerivChain N f M) (n : ℤ) : |fwdDiff N (fun m : ℤ ↦ f (m : ℝ)) n| ≤ M N := by
  rw [← realFwdDiff_int]
  exact hf.abs_realFwdDiff_le (n : ℝ)

/-! ### Section 5: Smooth Beta ramp `betaRamp` -/

/-- Truncated polynomial `t^a (1 - t)^b` on `(0, 1)`, extended by `0` outside. -/
noncomputable def truncPoly (a b : ℕ) (t : ℝ) : ℝ :=
  if 0 < t ∧ t < 1 then t ^ a * (1 - t) ^ b else 0

theorem truncPoly_nonneg (a b : ℕ) (t : ℝ) : 0 ≤ truncPoly a b t := by
  unfold truncPoly; split_ifs with h
  · exact mul_nonneg (pow_nonneg h.1.le _) (pow_nonneg (by linarith [h.2]) _)
  · exact le_rfl

theorem truncPoly_le_one (a b : ℕ) (t : ℝ) : truncPoly a b t ≤ 1 := by
  unfold truncPoly; split_ifs with h
  · have h1 : t ^ a ≤ 1 := pow_le_one₀ h.1.le h.2.le
    have h2 : (1 - t) ^ b ≤ 1 := pow_le_one₀ (by linarith [h.2]) (by linarith [h.1])
    nlinarith [pow_nonneg h.1.le a, pow_nonneg (by linarith [h.2] : 0 ≤ 1 - t) b]
  · exact zero_le_one

theorem truncPoly_symm (a : ℕ) (t : ℝ) : truncPoly a a (1 - t) = truncPoly a a t := by
  unfold truncPoly
  have hiff : (0 < 1 - t ∧ 1 - t < 1) ↔ (0 < t ∧ t < 1) := by
    constructor <;> intro h <;> constructor <;> linarith
  simp only [hiff, sub_sub_cancel]
  split_ifs
  · exact mul_comm _ _
  · rfl

theorem continuous_truncPoly {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Continuous (truncPoly a b) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : 0 < t ∧ t < 1
  · have hev : truncPoly a b =ᶠ[𝓝 t] fun u ↦ u ^ a * (1 - u) ^ b := by
      filter_upwards [isOpen_Ioo.mem_nhds (Set.mem_Ioo.mpr ht)] with u hu
      have hu' : 0 < u ∧ u < 1 := Set.mem_Ioo.mp hu
      simp [truncPoly, hu']
    exact (((continuousAt_id.pow a).mul ((continuousAt_const.sub continuousAt_id).pow b)).congr
      hev.symm)
  · by_cases ht0 : t < 0
    · have hev : truncPoly a b =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [gt_mem_nhds ht0] with u hu; simp [truncPoly, not_lt.mpr hu.le]
      exact continuousAt_const.congr hev.symm
    · by_cases ht1 : 1 < t
      · have hev : truncPoly a b =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
          filter_upwards [lt_mem_nhds ht1] with u hu; simp [truncPoly, not_lt.mpr hu.le]
        exact continuousAt_const.congr hev.symm
      · have hval : truncPoly a b t = 0 := by simp [truncPoly, ht]
        rw [Metric.continuousAt_iff, hval]
        intro ε hε
        have h01 : t = 0 ∨ t = 1 := by
          rcases eq_or_lt_of_le (not_lt.mp ht0) with h | h
          · exact Or.inl h.symm
          · exact Or.inr (le_antisymm (not_lt.mp ht1) (not_lt.mp (fun hlt ↦ ht ⟨h, hlt⟩)))
        refine ⟨min ε 1, lt_min hε one_pos, fun u hu ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (truncPoly_nonneg a b u)]
        unfold truncPoly; split_ifs with hu01
        · rcases h01 with rfl | rfl
          · have hu_lt : u < ε := by
              have := lt_of_lt_of_le hu (min_le_left _ _)
              rw [Real.dist_eq, sub_zero, abs_of_pos hu01.1] at this; exact this
            have h1 : u ^ a ≤ u := by
              calc u ^ a = u * u ^ (a - 1) := by
                    conv_lhs => rw [← Nat.add_sub_of_le ha, pow_add, pow_one]
                _ ≤ u * 1 :=
                    mul_le_mul_of_nonneg_left (pow_le_one₀ hu01.1.le hu01.2.le) hu01.1.le
                _ = u := mul_one u
            have h2 : (1 - u) ^ b ≤ 1 :=
              pow_le_one₀ (by linarith [hu01.2]) (by linarith [hu01.1])
            nlinarith [pow_nonneg hu01.1.le a, pow_nonneg (by linarith [hu01.2] : 0 ≤ 1 - u) b]
          · have h1u_lt : 1 - u < ε := by
              have := lt_of_lt_of_le hu (min_le_left _ _)
              rw [Real.dist_eq, abs_of_neg (by linarith [hu01.2])] at this; linarith
            have h1 : u ^ a ≤ 1 := pow_le_one₀ hu01.1.le hu01.2.le
            have h2 : (1 - u) ^ b ≤ 1 - u := by
              calc (1 - u) ^ b = (1 - u) * (1 - u) ^ (b - 1) := by
                    conv_lhs => rw [← Nat.add_sub_of_le hb, pow_add, pow_one]
                _ ≤ (1 - u) * 1 := mul_le_mul_of_nonneg_left
                    (pow_le_one₀ (by linarith [hu01.2]) (by linarith [hu01.1]))
                    (by linarith [hu01.2])
                _ = 1 - u := mul_one _
            nlinarith [pow_nonneg hu01.1.le a, pow_nonneg (by linarith [hu01.2] : 0 ≤ 1 - u) b]
        · exact hε

theorem hasDerivAt_truncPoly {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (t : ℝ) :
    HasDerivAt (truncPoly a b)
      ((a : ℝ) * truncPoly (a - 1) b t - (b : ℝ) * truncPoly a (b - 1) t) t := by
  by_cases ht : 0 < t ∧ t < 1
  · have hev : truncPoly a b =ᶠ[𝓝 t] fun u ↦ u ^ a * (1 - u) ^ b := by
      filter_upwards [isOpen_Ioo.mem_nhds (Set.mem_Ioo.mpr ht)] with u hu
      have hu' : 0 < u ∧ u < 1 := Set.mem_Ioo.mp hu
      simp [truncPoly, hu']
    have hd1 : HasDerivAt (fun u : ℝ ↦ u ^ a) ((a : ℝ) * t ^ (a - 1)) t := by
      simpa [Pi.pow_def] using (hasDerivAt_id t).pow a
    have hd2 : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ b) (-((b : ℝ) * (1 - t) ^ (b - 1))) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).pow b
      simpa [Pi.pow_def, Pi.sub_def, mul_comm, mul_neg] using h
    have hmul := (hd1.mul hd2).congr_of_eventuallyEq hev
    convert hmul using 1
    simp only [truncPoly, ht, and_self, ↓reduceIte]; ring
  · have hval0 : (a : ℝ) * truncPoly (a - 1) b t - (b : ℝ) * truncPoly a (b - 1) t = 0 := by
      simp [truncPoly, ht]
    rw [hval0]
    by_cases ht0 : t < 0
    · have hev : truncPoly a b =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [gt_mem_nhds ht0] with u hu; simp [truncPoly, not_lt.mpr hu.le]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · by_cases ht1 : 1 < t
      · have hev : truncPoly a b =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
          filter_upwards [lt_mem_nhds ht1] with u hu; simp [truncPoly, not_lt.mpr hu.le]
        exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
      · have h01 : t = 0 ∨ t = 1 := by
          rcases eq_or_lt_of_le (not_lt.mp ht0) with h | h
          · exact Or.inl h.symm
          · exact Or.inr (le_antisymm (not_lt.mp ht1) (not_lt.mp (fun hlt ↦ ht ⟨h, hlt⟩)))
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have htval : truncPoly a b t = 0 := by simp [truncPoly, ht]
        simp_rw [htval, sub_zero, smul_eq_mul]
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        refine ⟨min ε 1, lt_min hε one_pos, fun h hne hlt ↦ ?_⟩
        rw [Real.dist_eq, sub_zero] at hlt ⊢
        rcases h01 with rfl | rfl
        · simp only [zero_add, abs_mul, abs_inv]
          unfold truncPoly; split_ifs with hh
          · have hh_lt : h < ε := by
              have := lt_of_lt_of_le hlt (min_le_left _ _)
              rwa [abs_of_pos hh.1] at this
            have ha2 : 2 ≤ a := ha
            have hpow : h ^ a ≤ h ^ 2 := by
              calc h ^ a = h ^ 2 * h ^ (a - 2) := by
                    conv_lhs => rw [← Nat.add_sub_of_le ha2, pow_add]
                _ ≤ h ^ 2 * 1 :=
                    mul_le_mul_of_nonneg_left (pow_le_one₀ hh.1.le hh.2.le) (sq_nonneg h)
                _ = h ^ 2 := mul_one _
            have h1h : (1 - h) ^ b ≤ 1 := pow_le_one₀ (by linarith [hh.2]) (by linarith [hh.1])
            have hprod : h ^ a * (1 - h) ^ b ≤ h ^ 2 := by
              nlinarith [pow_nonneg hh.1.le a, pow_nonneg (by linarith [hh.2] : 0 ≤ 1 - h) b]
            rw [abs_of_pos hh.1, abs_of_nonneg (mul_nonneg (pow_nonneg hh.1.le _)
              (pow_nonneg (by linarith [hh.2]) _))]
            calc h⁻¹ * (h ^ a * (1 - h) ^ b) ≤ h⁻¹ * h ^ 2 :=
                  mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hh.1.le)
              _ = h := by field_simp [hh.1.ne']
              _ < ε := hh_lt
          · simpa using hε
        · simp only [abs_mul, abs_inv]
          unfold truncPoly; split_ifs with hh
          · have hneg : h < 0 := by linarith [hh.2]
            have hmh_lt : -h < ε := by
              have := lt_of_lt_of_le hlt (min_le_left _ _)
              rwa [abs_of_neg hneg] at this
            have hb2 : 2 ≤ b := hb
            have h1h_eq : 1 - (1 + h) = -h := by ring
            rw [h1h_eq]
            have hpow : (-h) ^ b ≤ (-h) ^ 2 := by
              calc (-h) ^ b = (-h) ^ 2 * (-h) ^ (b - 2) := by
                    conv_lhs => rw [← Nat.add_sub_of_le hb2, pow_add]
                _ ≤ (-h) ^ 2 * 1 := mul_le_mul_of_nonneg_left
                    (pow_le_one₀ (by linarith) (by linarith [hh.1])) (sq_nonneg _)
                _ = (-h) ^ 2 := mul_one _
            have h1a : (1 + h) ^ a ≤ 1 := pow_le_one₀ hh.1.le hh.2.le
            have hprod : (1 + h) ^ a * (-h) ^ b ≤ (-h) ^ 2 := by
              nlinarith [pow_nonneg hh.1.le a, pow_nonneg (by linarith : 0 ≤ -h) b]
            rw [abs_of_neg hneg, abs_of_nonneg (mul_nonneg (pow_nonneg hh.1.le _)
              (pow_nonneg (by linarith) _))]
            calc (-h)⁻¹ * ((1 + h) ^ a * (-h) ^ b) ≤ (-h)⁻¹ * (-h) ^ 2 :=
                  mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr (by linarith))
              _ = -h := by field_simp [show -h ≠ 0 by linarith]
              _ < ε := hmh_lt
          · simpa using hε

theorem exists_hasDerivChain_truncPoly (k : ℕ) :
    ∀ {a b : ℕ}, k + 1 ≤ a → k + 1 ≤ b → ∃ M, HasDerivChain k (truncPoly a b) M := by
  induction k with
  | zero =>
    intro a b _ _
    refine ⟨fun _ ↦ 1, fun t ↦ ?_⟩
    rw [abs_of_nonneg (truncPoly_nonneg a b t)]
    exact truncPoly_le_one a b t
  | succ k ih =>
    intro a b ha hb
    obtain ⟨M1, hM1⟩ := ih (a := a - 1) (b := b) (by omega) (by omega)
    obtain ⟨M2, hM2⟩ := ih (a := a) (b := b - 1) (by omega) (by omega)
    let M : ℕ → ℝ := fun m ↦
      if m = 0 then 1 else |(a : ℝ)| * M1 (m - 1) + |(b : ℝ)| * M2 (m - 1)
    refine ⟨M, fun t ↦ ?_,
      fun t ↦ (a : ℝ) * truncPoly (a - 1) b t - (b : ℝ) * truncPoly a (b - 1) t,
      fun t ↦ hasDerivAt_truncPoly (by omega) (by omega) t, ?_⟩
    · simp only [M, ↓reduceIte, abs_of_nonneg (truncPoly_nonneg a b t)]
      exact truncPoly_le_one a b t
    · exact ((hM1.const_mul (a : ℝ)).sub (hM2.const_mul (b : ℝ))).mono fun m _ ↦ by
        simp [M]

theorem truncPoly_integral_pos (N : ℕ) :
    0 < ∫ u in (0 : ℝ)..1, truncPoly (N + 1) (N + 1) u := by
  have hcont : Continuous (truncPoly (N + 1) (N + 1)) :=
    continuous_truncPoly (Nat.succ_le_succ (Nat.zero_le N)) (Nat.succ_le_succ (Nat.zero_le N))
  have hpos : 0 < truncPoly (N + 1) (N + 1) (1 / 2) := by
    have h12 : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
    simp only [truncPoly, h12, and_self, ↓reduceIte]
    positivity
  exact intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
    (fun u _ ↦ truncPoly_nonneg _ _ u) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hpos⟩

/-- Smooth polynomial transition ramp from `0` (on `(-∞, 0]`) to `1` (on `[1, ∞)`). -/
noncomputable def polyRamp (N : ℕ) (t : ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..t, truncPoly (N + 1) (N + 1) u) /
    (∫ u in (0 : ℝ)..1, truncPoly (N + 1) (N + 1) u)

theorem polyRamp_eq_zero {N : ℕ} {t : ℝ} (ht : t ≤ 0) : polyRamp N t = 0 := by
  unfold polyRamp
  have h0 : ∫ u in (0 : ℝ)..t, truncPoly (N + 1) (N + 1) u = 0 := by
    rw [intervalIntegral.integral_symm]
    have hEq : ∫ u in t..0, truncPoly (N + 1) (N + 1) u = ∫ _ in t..0, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le ht] at hu
      simp [truncPoly, not_lt.mpr hu.2]
    rw [hEq]; simp
  rw [h0, zero_div]

theorem polyRamp_add_one_sub (N : ℕ) (t : ℝ) : polyRamp N t + polyRamp N (1 - t) = 1 := by
  unfold polyRamp
  have hpos := truncPoly_integral_pos N
  have hcont : Continuous (truncPoly (N + 1) (N + 1)) :=
    continuous_truncPoly (Nat.succ_le_succ (Nat.zero_le N)) (Nat.succ_le_succ (Nat.zero_le N))
  have hsub : ∫ u in (0 : ℝ)..(1 - t), truncPoly (N + 1) (N + 1) u =
      ∫ u in t..1, truncPoly (N + 1) (N + 1) u := by
    have h1 := intervalIntegral.integral_comp_sub_left
      (f := truncPoly (N + 1) (N + 1)) (a := (0 : ℝ)) (b := 1 - t) (1 : ℝ)
    simp only [sub_sub_cancel, sub_zero] at h1
    rw [← h1]
    exact intervalIntegral.integral_congr fun u _ ↦ (truncPoly_symm (N + 1) u).symm
  rw [← add_div, hsub,
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 t) (hcont.intervalIntegrable t 1),
    div_self hpos.ne']

theorem polyRamp_eq_one {N : ℕ} {t : ℝ} (ht : 1 ≤ t) : polyRamp N t = 1 := by
  have h := polyRamp_add_one_sub N t
  have h0 : polyRamp N (1 - t) = 0 := polyRamp_eq_zero (by linarith)
  linarith

theorem polyRamp_nonneg (N : ℕ) (t : ℝ) : 0 ≤ polyRamp N t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [polyRamp_eq_zero ht]
  · unfold polyRamp
    exact div_nonneg (intervalIntegral.integral_nonneg ht.le fun u _ ↦ truncPoly_nonneg _ _ u)
      (truncPoly_integral_pos N).le

theorem polyRamp_le_one (N : ℕ) (t : ℝ) : polyRamp N t ≤ 1 := by
  have h := polyRamp_add_one_sub N t
  linarith [polyRamp_nonneg N (1 - t)]

theorem exists_hasDerivChain_polyRamp (N : ℕ) : ∃ M, HasDerivChain N (polyRamp N) M := by
  cases N with
  | zero =>
    refine ⟨fun _ ↦ 1, fun t ↦ ?_⟩
    rw [abs_of_nonneg (polyRamp_nonneg 0 t)]
    exact polyRamp_le_one 0 t
  | succ k =>
    obtain ⟨M0, hM0⟩ := exists_hasDerivChain_truncPoly k (a := k + 2) (b := k + 2)
      (by omega) (by omega)
    set C : ℝ := ∫ u in (0 : ℝ)..1, truncPoly (k + 2) (k + 2) u
    have hcont : Continuous (truncPoly (k + 2) (k + 2)) :=
      continuous_truncPoly (by omega) (by omega)
    let M : ℕ → ℝ := fun m ↦ if m = 0 then 1 else |C⁻¹| * M0 (m - 1)
    refine ⟨M, fun t ↦ ?_, fun t ↦ C⁻¹ * truncPoly (k + 2) (k + 2) t, fun t ↦ ?_, ?_⟩
    · simp only [M, ↓reduceIte, abs_of_nonneg (polyRamp_nonneg (k + 1) t)]
      exact polyRamp_le_one (k + 1) t
    · have hd : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, truncPoly (k + 2) (k + 2) s)
          (truncPoly (k + 2) (k + 2) t) t :=
        intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
          (hcont.stronglyMeasurable.stronglyMeasurableAtFilter) hcont.continuousAt
      have hdiv : HasDerivAt (fun u ↦ (∫ s in (0 : ℝ)..u, truncPoly (k + 2) (k + 2) s) / C)
          (C⁻¹ * truncPoly (k + 2) (k + 2) t) t := by
        simpa [div_eq_inv_mul] using hd.div_const C
      exact hdiv
    · exact (hM0.const_mul C⁻¹).mono fun m _ ↦ by simp [M]

/-- Smooth Meyer ramp `betaRamp N t := sin (π / 2 * polyRamp N t)`. -/
noncomputable def betaRamp (N : ℕ) (t : ℝ) : ℝ :=
  Real.sin (π / 2 * polyRamp N t)

@[simp] theorem betaRamp_eq_zero {N : ℕ} {t : ℝ} (ht : t ≤ 0) : betaRamp N t = 0 := by
  simp [betaRamp, polyRamp_eq_zero ht]

@[simp] theorem betaRamp_eq_one {N : ℕ} {t : ℝ} (ht : 1 ≤ t) : betaRamp N t = 1 := by
  simp [betaRamp, polyRamp_eq_one ht, Real.sin_pi_div_two]

theorem betaRamp_nonneg (N : ℕ) (t : ℝ) : 0 ≤ betaRamp N t := by
  unfold betaRamp
  refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_
  · exact mul_nonneg (by positivity) (polyRamp_nonneg N t)
  · nlinarith [polyRamp_le_one N t, Real.pi_pos]

theorem betaRamp_le_one (N : ℕ) (t : ℝ) : betaRamp N t ≤ 1 :=
  Real.sin_le_one _

theorem betaRamp_sq_add_sq (N : ℕ) (t : ℝ) :
    betaRamp N t ^ 2 + betaRamp N (1 - t) ^ 2 = 1 := by
  unfold betaRamp
  have h : π / 2 * polyRamp N (1 - t) = π / 2 - π / 2 * polyRamp N t := by
    have hsum := polyRamp_add_one_sub N t
    rw [show polyRamp N (1 - t) = 1 - polyRamp N t by linarith]
    ring
  rw [h, Real.sin_pi_div_two_sub]
  exact Real.sin_sq_add_cos_sq _

theorem exists_hasDerivChain_betaRamp (N : ℕ) : ∃ M, HasDerivChain N (betaRamp N) M := by
  obtain ⟨Mp, hMp⟩ := exists_hasDerivChain_polyRamp N
  obtain ⟨M, hsin, _⟩ := (hMp.const_mul (π / 2)).comp_sin_cos
  exact ⟨M, hsin⟩

/-! ### Section 6: Elementary `HasDerivChainOn` bounds for `u⁻¹` and `exp (c * u)` -/

/-- `HasDerivChainOn` for `u ↦ u⁻¹` on `(1 / 4, 3)`. -/
theorem hasDerivChainOn_inv (N : ℕ) :
    HasDerivChainOn (1 / 4) 3 N (fun u : ℝ ↦ u⁻¹)
      (fun k ↦ (k.factorial : ℝ) * 4 ^ (k + 1)) := by
  have hgen : ∀ k : ℕ, ∀ m : ℕ,
      HasDerivChainOn (1 / 4) 3 k
        (fun u : ℝ ↦ ((-1 : ℝ) ^ m * (m.factorial : ℝ)) * u ^ (-((m + 1 : ℕ) : ℤ)))
        (fun r ↦ ((m + r).factorial : ℝ) * 4 ^ (m + r + 1)) := by
    intro k
    induction k with
    | zero =>
      intro m u hu
      dsimp only
      have hu0 : 0 < u := by linarith [hu.1]
      have huinv : u⁻¹ ≤ 4 := by
        rw [inv_le_iff_one_le_mul₀ hu0]; linarith [hu.1]
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg _), zpow_neg, zpow_natCast, abs_inv,
        abs_of_nonneg (pow_nonneg hu0.le _), ← inv_pow, Nat.add_zero]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hu0.le) huinv _)
        (Nat.cast_nonneg _)
    | succ k ih =>
      intro m
      refine ⟨fun x hx ↦ ?_,
        fun x ↦ ((-1 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ)) * x ^ (-((m + 1 + 1 : ℕ) : ℤ)),
        fun x hx ↦ ?_, ?_⟩
      · dsimp only
        have hx0 : 0 < x := by linarith [hx.1]
        have hxinv : x⁻¹ ≤ 4 := by rw [inv_le_iff_one_le_mul₀ hx0]; linarith [hx.1]
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg _), zpow_neg, zpow_natCast, abs_inv,
          abs_of_nonneg (pow_nonneg hx0.le _), ← inv_pow, Nat.add_zero]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hx0.le) hxinv _)
          (Nat.cast_nonneg _)
      · have hxne : x ≠ 0 := by linarith [hx.1]
        have hd := (hasDerivAt_zpow (-((m + 1 : ℕ) : ℤ)) x (Or.inl hxne)).const_mul
          ((-1 : ℝ) ^ m * (m.factorial : ℝ))
        convert hd using 1
        rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
        push_cast
        have hexp : -(((m : ℤ) + 1 + 1)) = -((m : ℤ) + 1) - 1 := by omega
        rw [hexp]; ring
      · have h := ih (m + 1)
        have hfun : (fun r ↦ ((m + 1 + r).factorial : ℝ) * 4 ^ (m + 1 + r + 1)) =
            (fun r ↦ ((m + (r + 1)).factorial : ℝ) * 4 ^ (m + (r + 1) + 1)) := by
          ext r; ring_nf
        rwa [hfun] at h
  have h0 := hgen N 0
  simpa [zpow_neg_one] using h0

/-- `HasDerivChainOn` for `u ↦ exp (c * u)` on `(1 / 4, 3)` when `0 ≤ c ≤ 2`. -/
theorem hasDerivChainOn_exp_mul (N : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc2 : c ≤ 2) :
    HasDerivChainOn (1 / 4) 3 N (fun u : ℝ ↦ Real.exp (c * u))
      (fun k ↦ 2 ^ k * Real.exp 6) := by
  have hgen : ∀ k : ℕ, ∀ m : ℕ,
      HasDerivChainOn (1 / 4) 3 k
        (fun u : ℝ ↦ c ^ m * Real.exp (c * u))
        (fun r ↦ 2 ^ (m + r) * Real.exp 6) := by
    intro k
    induction k with
    | zero =>
      intro m u hu
      dsimp only
      rw [abs_of_nonneg (mul_nonneg (pow_nonneg hc0 m) (Real.exp_pos _).le), Nat.add_zero]
      exact mul_le_mul (pow_le_pow_left₀ hc0 hc2 m)
        (Real.exp_le_exp.mpr (by nlinarith [hu.2])) (Real.exp_pos _).le (by positivity)
    | succ k ih =>
      intro m
      refine ⟨fun u hu ↦ ?_, fun u ↦ c ^ (m + 1) * Real.exp (c * u), fun u _ ↦ ?_, ?_⟩
      · dsimp only
        rw [abs_of_nonneg (mul_nonneg (pow_nonneg hc0 m) (Real.exp_pos _).le), Nat.add_zero]
        exact mul_le_mul (pow_le_pow_left₀ hc0 hc2 m)
          (Real.exp_le_exp.mpr (by nlinarith [hu.2])) (Real.exp_pos _).le (by positivity)
      · have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (c * u)) (Real.exp (c * u) * c) u :=
          (Real.hasDerivAt_exp (c * u)).comp u (by simpa using (hasDerivAt_id u).const_mul c)
        convert h1.const_mul (c ^ m) using 1
        rw [pow_succ]; ring
      · have h := ih (m + 1)
        have hfun : (fun r ↦ (2 : ℝ) ^ (m + 1 + r) * Real.exp 6) =
            (fun r ↦ (2 : ℝ) ^ (m + (r + 1)) * Real.exp 6) := by ext r; ring_nf
        rwa [hfun] at h
  simpa using hgen N 0

/-- `HasDerivChainOn` is closed under multiplication (Leibniz product rule). -/
theorem HasDerivChainOn.mul {a b : ℝ} {N : ℕ} {f g : ℝ → ℝ} {Mf Mg : ℕ → ℝ}
    (hf : HasDerivChainOn a b N f Mf) (hg : HasDerivChainOn a b N g Mg) :
    HasDerivChainOn a b N (fun x ↦ f x * g x) (leibnizBound Mf Mg) := by
  have hof_le : ∀ {k : ℕ} {h : ℝ → ℝ} {M : ℕ → ℝ},
      HasDerivChainOn a b (k + 1) h M → HasDerivChainOn a b k h M := by
    intro k
    induction k with
    | zero => intro h M hh; exact hh.1
    | succ m ihm =>
      intro h M ⟨h0, h', hh', hc⟩
      exact ⟨h0, h', hh', ihm hc⟩
  have hadd : ∀ {k : ℕ} {h1 h2 : ℝ → ℝ} {M1 M2 : ℕ → ℝ},
      HasDerivChainOn a b k h1 M1 → HasDerivChainOn a b k h2 M2 →
      HasDerivChainOn a b k (fun x ↦ h1 x + h2 x) (fun r ↦ M1 r + M2 r) := by
    intro k
    induction k with
    | zero =>
      intro h1 h2 M1 M2 hh1 hh2 x hx
      exact (abs_add_le _ _).trans (add_le_add (hh1 x hx) (hh2 x hx))
    | succ m ihm =>
      intro h1 h2 M1 M2 ⟨h10, h1', hh1', hc1⟩ ⟨h20, h2', hh2', hc2⟩
      exact ⟨fun x hx ↦ (abs_add_le _ _).trans (add_le_add (h10 x hx) (h20 x hx)),
        fun x ↦ h1' x + h2' x, fun x hx ↦ (hh1' x hx).add (hh2' x hx), ihm hc1 hc2⟩
  have hmono : ∀ {k : ℕ} {h : ℝ → ℝ} {M M' : ℕ → ℝ},
      HasDerivChainOn a b k h M → (∀ r ≤ k, M r ≤ M' r) → HasDerivChainOn a b k h M' := by
    intro k
    induction k with
    | zero => intro h M M' hh hM x hx; exact (hh x hx).trans (hM 0 le_rfl)
    | succ m ihm =>
      intro h M M' ⟨h0, h', hh', hc⟩ hM
      exact ⟨fun x hx ↦ (h0 x hx).trans (hM 0 (Nat.zero_le _)), h', hh',
        ihm hc fun r hr ↦ hM (r + 1) (Nat.succ_le_succ hr)⟩
  induction N generalizing f g Mf Mg with
  | zero =>
    intro x hx
    rw [leibnizBound_zero, abs_mul]
    exact mul_le_mul (hf x hx) (hg x hx) (abs_nonneg _) ((abs_nonneg (f x)).trans (hf x hx))
  | succ k ih =>
    rcases hf with ⟨hf0, f', hf', hfc⟩
    rcases hg with ⟨hg0, g', hg', hgc⟩
    have hf_k := hof_le ⟨hf0, f', hf', hfc⟩
    have hg_k := hof_le ⟨hg0, g', hg', hgc⟩
    refine ⟨fun x hx ↦ ?_, fun x ↦ f' x * g x + f x * g' x,
      fun x hx ↦ (hf' x hx).mul (hg' x hx), ?_⟩
    · rw [leibnizBound_zero, abs_mul]
      exact mul_le_mul (hf0 x hx) (hg0 x hx) (abs_nonneg _) ((abs_nonneg (f x)).trans (hf0 x hx))
    · exact hmono (hadd (ih hfc hg_k) (ih hf_k hgc)) fun m _ ↦
        le_of_eq (leibnizBound_succ Mf Mg m).symm

end SmoothRamp
