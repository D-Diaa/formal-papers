module

public import PaperLib.NumberTheory.FibonacciPolynomial.ChebyshevRoots

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Chebyshev Bridges and Hoggatt–Bicknell Complex Root Loci for Fibonacci and Lucas Polynomials

This module develops zero-evaluation, Cassini, and mutual linear relations for the Fibonacci and
Lucas polynomials `Polynomial.fibonacciPoly R n` and `Polynomial.lucasPoly R n`, establishes their
polynomial and pointwise bridges over `ℂ` to the Vieta–Lucas and Vieta–Fibonacci Chebyshev
polynomials `Polynomial.Chebyshev.C ℂ n` and `Polynomial.Chebyshev.S ℂ n`, and proves the
Hoggatt–Bicknell trigonometric complex root formulas and root-multiset classification.

## Main declarations

* `Polynomial.lucasPoly_four`, `Polynomial.eval_zero_lucasPoly`,
  `Polynomial.lucasPoly_add_one_eq_add`, `Polynomial.lucasPoly_add_one_eq`: explicit fourth
  Lucas polynomial, zero-evaluation, and mutual Fibonacci–Lucas linear relations over a semiring
  `R`.
* `Polynomial.fibonacciPoly_add_two_mul_sub_sq`: Cassini's identity
  `F_{n+2}(X) F_n(X) - F_{n+1}(X)^2 = (-1)^{n+1}` over a commutative ring `R`.
* `Polynomial.neg_I_pow_mul_lucasPoly_comp_I_mul_X`,
  `Polynomial.neg_I_pow_mul_fibonacciPoly_succ_comp_I_mul_X`,
  `Polynomial.neg_I_pow_mul_eval_lucasPoly_I_mul`,
  `Polynomial.neg_I_pow_mul_eval_fibonacciPoly_succ_I_mul`: polynomial and evaluation bridges to
  `Polynomial.Chebyshev.C` and `Polynomial.Chebyshev.S` over `ℂ`.
* `Polynomial.eval_fibonacciPoly_two_mul_I_mul_cos_eq_zero`,
  `Polynomial.eval_fibonacciPoly_two_mul_I_mul_sin_even_eq_zero`,
  `Polynomial.eval_fibonacciPoly_two_mul_I_mul_sin_odd_eq_zero`,
  `Polynomial.roots_fibonacciPoly_complex`,
  `Polynomial.eval_lucasPoly_two_mul_I_mul_cos_eq_zero`,
  `Polynomial.eval_fibonacciPoly_two_mul_I_ne_zero`: Hoggatt–Bicknell complex root formulas, root
  multiset of `F_n(X)`, and boundary nonvanishing at `2i`.
-/

public section

namespace Polynomial

/-! ### Zero evaluation and Fibonacci–Lucas linear relations over a semiring -/

section Semiring

variable (R : Type*) [Semiring R]

/-- The fourth Lucas polynomial is `X ^ 4 + 4 * X ^ 2 + 2`. -/
theorem lucasPoly_four : lucasPoly R 4 = X ^ 4 + 4 * X ^ 2 + 2 := by
  have h3 : (X : R[X]) * (3 * X) = 3 * X ^ 2 := by
    rw [← mul_assoc, (commute_X (3 : R[X])).eq, mul_assoc, ← sq]
  have h4 : (3 : R[X]) * X ^ 2 + X ^ 2 = 4 * X ^ 2 := by
    nth_rw 2 [← one_mul (X ^ 2)]
    rw [← add_mul]
    norm_num
  rw [show (4 : ℕ) = 2 + 2 from rfl, lucasPoly_add_two, lucasPoly_three, lucasPoly_two, mul_add,
    ← pow_succ', h3, add_assoc (X ^ 4), ← add_assoc (3 * X ^ 2), h4, ← add_assoc]

/-- Evaluating the `n`-th Lucas polynomial over a semiring `R` at `0` yields `2` if `n` is even and
`0` otherwise. -/
@[simp]
theorem eval_zero_lucasPoly (n : ℕ) :
    (lucasPoly R n).eval 0 = if Even n then 2 else 0 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 _ =>
    rw [lucasPoly_add_two, eval_add, (commute_X _).eq, eval_mul_X, mul_zero, zero_add, ih0]
    have hev : Even (n + 2) ↔ Even n := by simp [Nat.even_add]
    simp only [hev]

/-- Mutual linear relation `L_{n+1}(X) = F_{n+2}(X) + F_n(X)` over any semiring `R`. -/
theorem lucasPoly_add_one_eq_add (n : ℕ) :
    lucasPoly R (n + 1) = fibonacciPoly R (n + 2) + fibonacciPoly R n := by
  rw [lucasPoly_succ, add_comm]

/-- Mutual linear relation `L_{n+1}(X) = X * F_{n+1}(X) + 2 * F_n(X)` over any semiring `R`. -/
theorem lucasPoly_add_one_eq (n : ℕ) :
    lucasPoly R (n + 1) = X * fibonacciPoly R (n + 1) + 2 * fibonacciPoly R n := by
  rw [lucasPoly_add_one_eq_add, fibonacciPoly_add_two, add_assoc, ← two_mul]

end Semiring

/-! ### Cassini and discriminant identities over a commutative ring -/

section CommRing

variable (R : Type*) [CommRing R]

/-- **Cassini's identity** for Fibonacci polynomials over a commutative ring `R`:
`F_{n+2}(X) * F_n(X) - F_{n+1}(X) ^ 2 = (-1) ^ (n + 1)`. -/
theorem fibonacciPoly_add_two_mul_sub_sq (n : ℕ) :
    fibonacciPoly R (n + 2) * fibonacciPoly R n - fibonacciPoly R (n + 1) ^ 2 =
      (-1) ^ (n + 1) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    calc
      fibonacciPoly R (n + 3) * fibonacciPoly R (n + 1) - fibonacciPoly R (n + 2) ^ 2
          = (X * fibonacciPoly R (n + 2) + fibonacciPoly R (n + 1)) * fibonacciPoly R (n + 1) -
              fibonacciPoly R (n + 2) * (X * fibonacciPoly R (n + 1) + fibonacciPoly R n) := by
            rw [fibonacciPoly_add_two R (n + 1), sq, fibonacciPoly_add_two R n]
      _ = -(fibonacciPoly R (n + 2) * fibonacciPoly R n - fibonacciPoly R (n + 1) ^ 2) := by ring
      _ = (-1) ^ (n + 2) := by
            rw [ih, pow_succ]
            ring

end CommRing

/-! ### Vieta–Lucas and Vieta–Fibonacci Chebyshev bridges over `ℂ` -/

section Complex

private lemma neg_I_mul_I : (-Complex.I) * Complex.I = 1 := by
  rw [neg_mul, Complex.I_mul_I, neg_neg]

private lemma neg_I_sq : (-Complex.I) ^ 2 = -1 := by
  rw [sq, neg_mul_neg, Complex.I_mul_I]

/-- Over `ℂ`, imaginary rescaling identifies `(-i) ^ n * L_n(i * X)` with the `n`-th Vieta–Lucas
Chebyshev polynomial `Polynomial.Chebyshev.C ℂ n`. -/
theorem neg_I_pow_mul_lucasPoly_comp_I_mul_X (n : ℕ) :
    C ((-Complex.I) ^ n) * (lucasPoly ℂ n).comp (C Complex.I * X) =
      Polynomial.Chebyshev.C ℂ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [pow_one, lucasPoly_one, X_comp, Nat.cast_one, Chebyshev.C_one, ← mul_assoc, ← C_mul,
      neg_I_mul_I, map_one, one_mul]
  | more n ih0 ih1 =>
    have hpow1 : (-Complex.I) ^ (n + 2) * Complex.I = (-Complex.I) ^ (n + 1) := by
      rw [pow_succ (-Complex.I) (n + 1), mul_assoc, neg_I_mul_I, mul_one]
    have hpow0 : (-Complex.I) ^ (n + 2) = -((-Complex.I) ^ n) := by
      rw [pow_add, neg_I_sq, mul_neg_one]
    rw [lucasPoly_add_two, add_comp, mul_comp, X_comp, mul_add]
    have hterm1 :
        C ((-Complex.I) ^ (n + 2)) *
            (C Complex.I * X * (lucasPoly ℂ (n + 1)).comp (C Complex.I * X)) =
          X * Polynomial.Chebyshev.C ℂ (n + 1 : ℕ) := by
      calc
        C ((-Complex.I) ^ (n + 2)) *
              (C Complex.I * X * (lucasPoly ℂ (n + 1)).comp (C Complex.I * X))
            = X * (C ((-Complex.I) ^ (n + 2) * Complex.I) *
                (lucasPoly ℂ (n + 1)).comp (C Complex.I * X)) := by
              rw [C_mul]
              ring
        _ = X * Polynomial.Chebyshev.C ℂ (n + 1 : ℕ) := by rw [hpow1, ih1]
    have hterm0 :
        C ((-Complex.I) ^ (n + 2)) * (lucasPoly ℂ n).comp (C Complex.I * X) =
          -Polynomial.Chebyshev.C ℂ n := by
      rw [hpow0, map_neg, neg_mul, ih0]
    rw [hterm1, hterm0, show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; rfl,
      show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; rfl, Chebyshev.C_add_two, sub_eq_add_neg]

/-- Over `ℂ`, imaginary rescaling identifies `(-i) ^ n * F_{n+1}(i * X)` with the `n`-th
Vieta–Fibonacci Chebyshev polynomial `Polynomial.Chebyshev.S ℂ n`. -/
theorem neg_I_pow_mul_fibonacciPoly_succ_comp_I_mul_X (n : ℕ) :
    C ((-Complex.I) ^ n) * (fibonacciPoly ℂ (n + 1)).comp (C Complex.I * X) =
      Polynomial.Chebyshev.S ℂ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [show (1 + 1 : ℕ) = 2 from rfl, fibonacciPoly_two]
    simp only [pow_one, X_comp, Nat.cast_one, Chebyshev.S_one, ← mul_assoc, ← C_mul, neg_I_mul_I,
      map_one, one_mul]
  | more n ih0 ih1 =>
    have hpow1 : (-Complex.I) ^ (n + 2) * Complex.I = (-Complex.I) ^ (n + 1) := by
      rw [pow_succ (-Complex.I) (n + 1), mul_assoc, neg_I_mul_I, mul_one]
    have hpow0 : (-Complex.I) ^ (n + 2) = -((-Complex.I) ^ n) := by
      rw [pow_add, neg_I_sq, mul_neg_one]
    rw [show n + 2 + 1 = (n + 1) + 2 from rfl, fibonacciPoly_add_two, add_comp, mul_comp, X_comp,
      mul_add]
    have hterm1 :
        C ((-Complex.I) ^ (n + 2)) *
            (C Complex.I * X * (fibonacciPoly ℂ (n + 2)).comp (C Complex.I * X)) =
          X * Polynomial.Chebyshev.S ℂ (n + 1 : ℕ) := by
      calc
        C ((-Complex.I) ^ (n + 2)) *
              (C Complex.I * X * (fibonacciPoly ℂ (n + 2)).comp (C Complex.I * X))
            = X * (C ((-Complex.I) ^ (n + 2) * Complex.I) *
                (fibonacciPoly ℂ (n + 1 + 1)).comp (C Complex.I * X)) := by
              rw [C_mul]
              ring
        _ = X * Polynomial.Chebyshev.S ℂ (n + 1 : ℕ) := by rw [hpow1, ih1]
    have hterm0 :
        C ((-Complex.I) ^ (n + 2)) * (fibonacciPoly ℂ (n + 1)).comp (C Complex.I * X) =
          -Polynomial.Chebyshev.S ℂ n := by
      rw [hpow0, map_neg, neg_mul, ih0]
    rw [hterm1, hterm0, show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; rfl,
      show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; rfl, Chebyshev.S_add_two, sub_eq_add_neg]

/-- Pointwise evaluation form of the Vieta–Lucas bridge:
`(-i) ^ n * L_n(i * z) = (Chebyshev.C ℂ n).eval z` for every `z : ℂ`. -/
theorem neg_I_pow_mul_eval_lucasPoly_I_mul (n : ℕ) (z : ℂ) :
    (-Complex.I) ^ n * (lucasPoly ℂ n).eval (Complex.I * z) =
      (Polynomial.Chebyshev.C ℂ n).eval z := by
  have h := congr_arg (fun p : ℂ[X] ↦ p.eval z) (neg_I_pow_mul_lucasPoly_comp_I_mul_X n)
  simpa only [eval_mul, eval_C, eval_comp, eval_X] using h

/-- Pointwise evaluation form of the Vieta–Fibonacci bridge:
`(-i) ^ n * F_{n+1}(i * z) = (Chebyshev.S ℂ n).eval z` for every `z : ℂ`. -/
theorem neg_I_pow_mul_eval_fibonacciPoly_succ_I_mul (n : ℕ) (z : ℂ) :
    (-Complex.I) ^ n * (fibonacciPoly ℂ (n + 1)).eval (Complex.I * z) =
      (Polynomial.Chebyshev.S ℂ n).eval z := by
  have h := congr_arg (fun p : ℂ[X] ↦ p.eval z) (neg_I_pow_mul_fibonacciPoly_succ_comp_I_mul_X n)
  simpa only [eval_mul, eval_C, eval_comp, eval_X] using h

/-! ### Hoggatt–Bicknell complex root theorems -/

/-- **Hoggatt–Bicknell Fibonacci cosine root formula**: for `1 ≤ k < n`, `2 * i * cos(k * π / n)`
is a complex root of `fibonacciPoly ℂ n`. -/
theorem eval_fibonacciPoly_two_mul_I_mul_cos_eq_zero {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (fibonacciPoly ℂ n).eval (2 * Complex.I * Real.cos (k * Real.pi / n)) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set θ : ℝ := k * Real.pi / ↑(m + 1)
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < Real.pi := by
    have hk_lt : (k : ℝ) < (m + 1 : ℕ) := by exact_mod_cast hkn
    calc
      (k : ℝ) * Real.pi / ↑(m + 1) < ↑(m + 1) * Real.pi / ↑(m + 1) := by gcongr
      _ = Real.pi := mul_div_cancel_left₀ Real.pi (by positivity)
  have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).ne'
  have hS_real : (Polynomial.Chebyshev.S ℝ m).eval (2 * Real.cos θ) = 0 := by
    have hmul := Polynomial.Chebyshev.S_two_mul_real_cos θ m
    have harg : ((m : ℤ) + 1 : ℝ) * θ = k * Real.pi := by
      have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
      dsimp [θ]
      push_cast
      field_simp
    rw [harg, Real.sin_nat_mul_pi] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right hsin_ne
  have hS_complex : (Polynomial.Chebyshev.S ℂ m).eval (2 * (Real.cos θ : ℂ)) = 0 := by
    have hc := Polynomial.Chebyshev.complex_ofReal_eval_S (2 * Real.cos θ) m
    rw [hS_real, Complex.ofReal_zero] at hc
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using hc.symm
  have hbridge := neg_I_pow_mul_eval_fibonacciPoly_succ_I_mul m (2 * (Real.cos θ : ℂ))
  rw [hS_complex, show Complex.I * (2 * (Real.cos θ : ℂ)) = 2 * Complex.I * Real.cos θ by ring]
    at hbridge
  have hpow_ne : (-Complex.I) ^ m ≠ 0 := pow_ne_zero m (neg_ne_zero.mpr Complex.I_ne_zero)
  exact (mul_eq_zero.mp hbridge).resolve_left hpow_ne

/-- **Hoggatt–Bicknell Fibonacci sine root formula (even index)**: if `n` is even and
`2 * j + 2 ≤ n`, then `2 * i * sin(j * π / n)` is a complex root of `fibonacciPoly ℂ n`. -/
theorem eval_fibonacciPoly_two_mul_I_mul_sin_even_eq_zero {n j : ℕ} (hn : Even n)
    (hj : 2 * j + 2 ≤ n) :
    (fibonacciPoly ℂ n).eval (2 * Complex.I * Real.sin (j * Real.pi / n)) = 0 := by
  rcases hn with ⟨m, rfl⟩
  have hjm : j + 1 ≤ m := by omega
  set k : ℕ := m - j
  have hk1 : 1 ≤ k := by omega
  have hkn : k < m + m := by omega
  have htrig : Real.sin (j * Real.pi / ↑(m + m)) = Real.cos (k * Real.pi / ↑(m + m)) := by
    rw [← Real.cos_pi_div_two_sub]
    congr 1
    have hm0 : (m : ℝ) ≠ 0 := by
      have : 1 ≤ m := by omega
      positivity
    have hkj : (k : ℝ) = (m : ℝ) - (j : ℝ) := by
      dsimp [k]
      exact Nat.cast_sub (by omega)
    rw [hkj]
    push_cast
    field_simp
    ring
  rw [htrig]
  exact eval_fibonacciPoly_two_mul_I_mul_cos_eq_zero hk1 hkn

/-- **Hoggatt–Bicknell Fibonacci sine root formula (odd index)**: if `n` is odd and
`2 * j + 3 ≤ n`, then `2 * i * sin((2 * j + 1) * π / (2 * n))` is a complex root of
`fibonacciPoly ℂ n`. -/
theorem eval_fibonacciPoly_two_mul_I_mul_sin_odd_eq_zero {n j : ℕ} (hn : Odd n)
    (hj : 2 * j + 3 ≤ n) :
    (fibonacciPoly ℂ n).eval
      (2 * Complex.I * Real.sin ((2 * j + 1) * Real.pi / (2 * n))) = 0 := by
  rcases hn with ⟨m, rfl⟩
  have hjm : j + 1 ≤ m := by omega
  set k : ℕ := m - j
  have hk1 : 1 ≤ k := by omega
  have hkn : k < 2 * m + 1 := by omega
  have htrig :
      Real.sin ((2 * j + 1) * Real.pi / (2 * ↑(2 * m + 1))) =
        Real.cos (k * Real.pi / ↑(2 * m + 1)) := by
    rw [← Real.cos_pi_div_two_sub]
    congr 1
    have hn0 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have hkj : (k : ℝ) = (m : ℝ) - (j : ℝ) := by
      dsimp [k]
      exact Nat.cast_sub (by omega)
    rw [hkj]
    push_cast
    field_simp
    ring
  rw [htrig]
  exact eval_fibonacciPoly_two_mul_I_mul_cos_eq_zero hk1 hkn

/-- For `n ≥ 1`, the complex root multiset of `fibonacciPoly ℂ n` consists of the `n - 1` distinct
purely imaginary values `2 * i * cos(k * π / n)` for `1 ≤ k < n`. -/
theorem roots_fibonacciPoly_complex {n : ℕ} (hn : 1 ≤ n) :
    (fibonacciPoly ℂ n).roots =
      (Finset.Ico 1 n).val.map (fun k : ℕ ↦ 2 * Complex.I * Real.cos (k * Real.pi / n)) := by
  set f : ℕ → ℂ := fun k ↦ 2 * Complex.I * Real.cos (k * Real.pi / n)
  have hinj : Set.InjOn f (Finset.Ico 1 n) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hcos_c : (Real.cos (a * Real.pi / n) : ℂ) = (Real.cos (b * Real.pi / n) : ℂ) :=
      mul_left_cancel₀ h2I hab
    have hcos_r : Real.cos (a * Real.pi / n) = Real.cos (b * Real.pi / n) :=
      Complex.ofReal_inj.mp hcos_c
    have hmem {k : ℕ} (hk : k ≤ n) : (k : ℝ) * Real.pi / n ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, ?_⟩
      calc
        (k : ℝ) * Real.pi / n ≤ (n : ℝ) * Real.pi / n := by gcongr
        _ = Real.pi := mul_div_cancel_left₀ Real.pi (by positivity)
    have hdiv := Real.injOn_cos (hmem ha.2.le) (hmem hb.2.le) hcos_r
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hmul : (a : ℝ) * Real.pi = (b : ℝ) * Real.pi :=
      (div_eq_div_iff hn_ne hn_ne).mp hdiv |> fun h ↦ mul_right_cancel₀ hn_ne h
    exact Nat.cast_inj.mp (mul_right_cancel₀ Real.pi_ne_zero hmul)
  rw [← Finset.image_val_of_injOn hinj]
  refine roots_eq_of_natDegree_le_card_of_ne_zero (fun z hz ↦ ?_) ?_
    (fibonacciPoly_ne_zero ℂ hn)
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_Ico] at hk
    exact eval_fibonacciPoly_two_mul_I_mul_cos_eq_zero hk.1 hk.2
  · rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
    cases n with
    | zero => omega
    | succ m =>
      rw [natDegree_fibonacciPoly]
      omega

/-- **Hoggatt–Bicknell Lucas cosine root formula**: for `k < n`,
`2 * i * cos((2 * k + 1) * π / (2 * n))` is a complex root of `lucasPoly ℂ n`. -/
theorem eval_lucasPoly_two_mul_I_mul_cos_eq_zero {n k : ℕ} (hkn : k < n) :
    (lucasPoly ℂ n).eval (2 * Complex.I * Real.cos ((2 * k + 1) * Real.pi / (2 * n))) = 0 := by
  have hn_pos : 0 < n := by omega
  set θ : ℝ := (2 * k + 1) * Real.pi / (2 * n)
  have hC_real : (Polynomial.Chebyshev.C ℝ n).eval (2 * Real.cos θ) = 0 := by
    rw [Polynomial.Chebyshev.C_two_mul_real_cos]
    have harg : (n : ℤ) * θ = k * Real.pi + Real.pi / 2 := by
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      dsimp [θ]
      push_cast
      field_simp
    rw [harg, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero, mul_zero]
  have hC_complex : (Polynomial.Chebyshev.C ℂ n).eval (2 * (Real.cos θ : ℂ)) = 0 := by
    have hc := Polynomial.Chebyshev.complex_ofReal_eval_C (2 * Real.cos θ) n
    rw [hC_real, Complex.ofReal_zero] at hc
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using hc.symm
  have hbridge := neg_I_pow_mul_eval_lucasPoly_I_mul n (2 * (Real.cos θ : ℂ))
  rw [hC_complex, show Complex.I * (2 * (Real.cos θ : ℂ)) = 2 * Complex.I * Real.cos θ by ring]
    at hbridge
  have hpow_ne : (-Complex.I) ^ n ≠ 0 := pow_ne_zero n (neg_ne_zero.mpr Complex.I_ne_zero)
  exact (mul_eq_zero.mp hbridge).resolve_left hpow_ne

/-- Boundary sharpness for `eval_fibonacciPoly_two_mul_I_mul_cos_eq_zero`: at `k = 0`
(`2 * i * cos 0 = 2 * i`), `fibonacciPoly ℂ n` never vanishes for `n ≥ 1`. -/
theorem eval_fibonacciPoly_two_mul_I_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    (fibonacciPoly ℂ n).eval (2 * Complex.I) ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hbridge := neg_I_pow_mul_eval_fibonacciPoly_succ_I_mul m 2
  rw [Chebyshev.S_eval_two, show Complex.I * 2 = 2 * Complex.I by ring] at hbridge
  intro h0
  rw [h0, mul_zero] at hbridge
  have hm1 : ((m : ℤ) : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (by omega : (m : ℤ) + 1 ≠ 0)
  exact hm1 hbridge.symm

end Complex

end Polynomial
