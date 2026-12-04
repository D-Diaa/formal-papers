module

public import PaperLib.Analysis.OrthogonalPolynomials.MeixnerPollaczekZeros

/-!
# Parameter-Shift Identities for Meixner–Pollaczek Polynomials

This module establishes the classical parameter-shift (`λ ↦ λ + 1`) identities for
Meixner–Pollaczek polynomials `Polynomial.meixnerPollaczek` over `ℂ[X]`, their real
counterparts `Polynomial.meixnerPollaczekReal` over `ℝ[X]`, and the mixed monic shift identity
for `Polynomial.meixnerPollaczekMonic`, all under standard Lean axioms:

1. **Complex parameter-shift identities**: `Polynomial.meixnerPollaczek_param_shift_one` and
   `Polynomial.meixnerPollaczek_param_shift` express `P_n^{(λ)}(X; φ)` in terms of
   `P_n^{(λ+1)}(X; φ)`, `P_{n-1}^{(λ+1)}(X; φ)`, and `P_{n-2}^{(λ+1)}(X; φ)`.
2. **Real parameter-shift identities**: `Polynomial.meixnerPollaczekReal_param_shift_one` and
   `Polynomial.meixnerPollaczekReal_param_shift` transfer the complex shift formulas to `ℝ[X]` via
   complexification injectivity.
3. **Mixed monic shift identity**: `Polynomial.meixnerPollaczekMonic_mixed_shift` eliminates the
   `n - 1` term using the `(λ + 1)` three-term recurrence to express
   `meixnerPollaczekMonic lam phi n` as a polynomial linear combination of
   `meixnerPollaczekMonic (lam + 1) phi (n + 1)` and `meixnerPollaczekMonic (lam + 1) phi n`.
4. **Concrete witnesses**: explicit degree-`1` and degree-`2` evaluations at `lam = 1`,
   `phi = π / 2` (`Polynomial.meixnerPollaczekShift_witness_one`,
   `Polynomial.meixnerPollaczekShift_witness_two`).

## Main declarations

* `Polynomial.meixnerPollaczek_param_shift_one`, `Polynomial.meixnerPollaczek_param_shift`:
  parameter-shift identities for `Polynomial.meixnerPollaczek`.
* `Polynomial.meixnerPollaczekReal_param_shift_one`, `Polynomial.meixnerPollaczekReal_param_shift`:
  parameter-shift identities for `Polynomial.meixnerPollaczekReal`.
* `Polynomial.meixnerPollaczekMonic_mixed_shift`: mixed monic parameter-shift identity relating
  `meixnerPollaczekMonic lam phi n` to `meixnerPollaczekMonic (lam + 1) phi (n + 1)` and
  `meixnerPollaczekMonic (lam + 1) phi n`.
* `Polynomial.meixnerPollaczekShift_witness_one`,
  `Polynomial.meixnerPollaczekShift_witness_two`: concrete evaluations at `lam = 1, phi = π / 2`.
-/

public section

noncomputable section

open scoped Nat

namespace Polynomial

/-! ### Section 1: Complex and Real Parameter-Shift Identities -/

private def mpShiftEvalSeq (lam phi z : ℂ) : ℕ → ℂ
  | 0 => (meixnerPollaczek (lam + 1) phi 0).eval z
  | 1 => (meixnerPollaczek (lam + 1) phi 1).eval z -
      2 * Complex.cos phi * (meixnerPollaczek (lam + 1) phi 0).eval z
  | n + 2 => (meixnerPollaczek (lam + 1) phi (n + 2)).eval z -
      2 * Complex.cos phi * (meixnerPollaczek (lam + 1) phi (n + 1)).eval z +
      (meixnerPollaczek (lam + 1) phi n).eval z

private lemma mpShiftEvalSeq_rec (lam phi z : ℂ) (n : ℕ) :
    ((n : ℂ) + 1) * mpShiftEvalSeq lam phi z (n + 1) -
      2 * (z * Complex.sin phi + ((n : ℂ) + lam) * Complex.cos phi) *
        mpShiftEvalSeq lam phi z n +
      (if n = 0 then 0 else ((n : ℂ) + 2 * lam - 1) * mpShiftEvalSeq lam phi z (n - 1)) = 0 := by
  cases n with
  | zero =>
    have h0 := eval_meixnerPollaczek_recurrence (lam + 1) phi z 0
    simp only [Nat.cast_zero, zero_add, one_mul, ↓reduceIte, add_zero, mpShiftEvalSeq] at h0 ⊢
    linear_combination h0
  | succ m =>
    cases m with
    | zero =>
      have h0 := eval_meixnerPollaczek_recurrence (lam + 1) phi z 0
      have h1 := eval_meixnerPollaczek_recurrence (lam + 1) phi z 1
      simp only [Nat.cast_zero, zero_add, one_mul, ↓reduceIte, add_zero, Nat.cast_one,
        Nat.succ_ne_zero, mpShiftEvalSeq] at h0 h1 ⊢
      linear_combination h1 - 2 * Complex.cos phi * h0
    | succ k =>
      cases k with
      | zero =>
        have h0 := eval_meixnerPollaczek_recurrence (lam + 1) phi z 0
        have h1 := eval_meixnerPollaczek_recurrence (lam + 1) phi z 1
        have h2 := eval_meixnerPollaczek_recurrence (lam + 1) phi z 2
        simp only [Nat.cast_zero, zero_add, one_mul, ↓reduceIte, add_zero, Nat.cast_one,
          Nat.succ_ne_zero, Nat.add_sub_cancel, Nat.cast_ofNat, mpShiftEvalSeq] at h0 h1 h2 ⊢
        linear_combination h2 - 2 * Complex.cos phi * h1 + h0
      | succ r =>
        have hr0 := eval_meixnerPollaczek_recurrence (lam + 1) phi z (r + 1)
        have hr1 := eval_meixnerPollaczek_recurrence (lam + 1) phi z (r + 2)
        have hr2 := eval_meixnerPollaczek_recurrence (lam + 1) phi z (r + 3)
        rw [show r + 2 - 1 = r + 1 from rfl] at hr1
        rw [show r + 3 - 1 = r + 2 from rfl] at hr2
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add,
          Nat.cast_one, Nat.cast_ofNat, mpShiftEvalSeq] at hr0 hr1 hr2 ⊢
        linear_combination hr2 - 2 * Complex.cos phi * hr1 + hr0

/-- Degree-`1` parameter-shift identity for complex Meixner–Pollaczek polynomials:
`P_1^{(λ)}(X; φ) = P_1^{(λ+1)}(X; φ) - 2 cos φ · P_0^{(λ+1)}(X; φ)`. -/
theorem meixnerPollaczek_param_shift_one (lam phi : ℂ) :
    meixnerPollaczek lam phi 1 =
      meixnerPollaczek (lam + 1) phi 1 -
        C (2 * Complex.cos phi) * meixnerPollaczek (lam + 1) phi 0 := by
  rw [meixnerPollaczek_one, meixnerPollaczek_one, meixnerPollaczek_zero, mul_one]
  refine Polynomial.funext fun z ↦ ?_
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X]
  ring

/-- General parameter-shift identity for complex Meixner–Pollaczek polynomials:
`P_{n+2}^{(λ)}(X; φ) = P_{n+2}^{(λ+1)}(X; φ) - 2 cos φ · P_{n+1}^{(λ+1)}(X; φ)
  + P_n^{(λ+1)}(X; φ)`. -/
theorem meixnerPollaczek_param_shift (lam phi : ℂ) (n : ℕ) :
    meixnerPollaczek lam phi (n + 2) =
      meixnerPollaczek (lam + 1) phi (n + 2) -
        C (2 * Complex.cos phi) * meixnerPollaczek (lam + 1) phi (n + 1) +
        meixnerPollaczek (lam + 1) phi n := by
  refine Polynomial.funext fun z ↦ ?_
  have huniq := eq_mul_eval_meixnerPollaczek_of_recurrence lam phi z
    (mpShiftEvalSeq lam phi z) (mpShiftEvalSeq_rec lam phi z) (n + 2)
  have hc0 : mpShiftEvalSeq lam phi z 0 = 1 := by
    simp [mpShiftEvalSeq, meixnerPollaczek_zero]
  rw [hc0, one_mul] at huniq
  simp only [mpShiftEvalSeq] at huniq
  simp only [eval_add, eval_sub, eval_mul, eval_C]
  exact huniq.symm

/-- Degree-`1` parameter-shift identity for real Meixner–Pollaczek polynomials:
`P_1^{(λ)}(X; φ) = P_1^{(λ+1)}(X; φ) - 2 cos φ · P_0^{(λ+1)}(X; φ)`. -/
theorem meixnerPollaczekReal_param_shift_one (lam phi : ℝ) :
    meixnerPollaczekReal lam phi 1 =
      meixnerPollaczekReal (lam + 1) phi 1 -
        C (2 * Real.cos phi) * meixnerPollaczekReal (lam + 1) phi 0 := by
  refine Polynomial.funext fun x ↦ Complex.ofReal_injective ?_
  have h := congrArg (eval (x : ℂ)) (meixnerPollaczek_param_shift_one (lam : ℂ) (phi : ℂ))
  simp only [eval_sub, eval_mul, eval_C, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_cos, eval_meixnerPollaczekReal, Complex.ofReal_add,
    Complex.ofReal_one] at h ⊢
  exact h

/-- General parameter-shift identity for real Meixner–Pollaczek polynomials:
`P_{n+2}^{(λ)}(X; φ) = P_{n+2}^{(λ+1)}(X; φ) - 2 cos φ · P_{n+1}^{(λ+1)}(X; φ)
  + P_n^{(λ+1)}(X; φ)`. -/
theorem meixnerPollaczekReal_param_shift (lam phi : ℝ) (n : ℕ) :
    meixnerPollaczekReal lam phi (n + 2) =
      meixnerPollaczekReal (lam + 1) phi (n + 2) -
        C (2 * Real.cos phi) * meixnerPollaczekReal (lam + 1) phi (n + 1) +
        meixnerPollaczekReal (lam + 1) phi n := by
  refine Polynomial.funext fun x ↦ Complex.ofReal_injective ?_
  have h := congrArg (eval (x : ℂ)) (meixnerPollaczek_param_shift (lam : ℂ) (phi : ℂ) n)
  simp only [eval_add, eval_sub, eval_mul, eval_C, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, eval_meixnerPollaczekReal,
    Complex.ofReal_one] at h ⊢
  exact h

/-! ### Section 2: Mixed Monic Parameter-Shift Identity -/

private lemma meixnerPollaczekReal_shift_elim_prev (lam phi : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    C (2 * lam + (n : ℝ)) * meixnerPollaczekReal lam phi n =
      C (2 * lam) * meixnerPollaczekReal (lam + 1) phi n +
        C 2 * (C (Real.sin phi) * X - C (lam * Real.cos phi)) *
          meixnerPollaczekReal (lam + 1) phi (n - 1) := by
  cases n with
  | zero => exact absurd hn (by omega)
  | succ m =>
    cases m with
    | zero =>
      simp only [Nat.add_sub_cancel, meixnerPollaczekReal_zero, mul_one]
      rw [meixnerPollaczekReal_one, meixnerPollaczekReal_one]
      refine Polynomial.funext fun x ↦ ?_
      simp only [zero_add, eval_add, eval_sub, eval_mul, eval_C, eval_X]
      ring
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have hshift := congrArg (fun p : ℝ[X] ↦ C (2 * lam + ((k + 2 : ℕ) : ℝ)) * p)
        (meixnerPollaczekReal_param_shift lam phi k)
      have hrec := meixnerPollaczekReal_add_two (lam + 1) phi k
      have hk2_ne : (k : ℝ) + 2 ≠ 0 := by positivity
      have hrec_mul := congrArg (fun p : ℝ[X] ↦ C ((k : ℝ) + 2) * p) hrec
      have hC_inv : C ((k : ℝ) + 2) * C (((k : ℝ) + 2)⁻¹) = 1 := by
        rw [← C_mul, mul_inv_cancel₀ hk2_ne, C_1]
      rw [← mul_assoc, hC_inv, one_mul] at hrec_mul
      refine Polynomial.funext fun x ↦ ?_
      have hs := congrArg (eval x) hshift
      have hr := congrArg (eval x) hrec_mul
      simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X] at hs hr ⊢
      push_cast at hs hr ⊢
      linear_combination hs + hr

private lemma meixnerPollaczekReal_mixed_shift (lam phi : ℝ) (n : ℕ) :
    C ((2 * lam + (n : ℝ)) * (2 * lam + (n : ℝ) + 1)) * meixnerPollaczekReal lam phi n =
      C (-2 * ((n : ℝ) + 1)) * (C (Real.sin phi) * X - C (lam * Real.cos phi)) *
          meixnerPollaczekReal (lam + 1) phi (n + 1) +
        C 2 * (C (1 - Real.cos (2 * phi)) * X ^ 2 +
            C (((n : ℝ) + 1) * Real.sin (2 * phi)) * X +
            C (lam ^ 2 - (lam ^ 2 + (n : ℝ) * lam + lam) * Real.cos (2 * phi))) *
          meixnerPollaczekReal (lam + 1) phi n := by
  have hsc : Real.sin phi ^ 2 + Real.cos phi ^ 2 = 1 := Real.sin_sq_add_cos_sq phi
  have hcos_sq : Real.cos phi ^ 2 = 1 - Real.sin phi ^ 2 := by linarith
  have hcos2 : Real.cos (2 * phi) = 1 - 2 * Real.sin phi ^ 2 := by
    rw [Real.cos_two_mul, hcos_sq]
    ring
  have hsin2 : Real.sin (2 * phi) = 2 * Real.sin phi * Real.cos phi := Real.sin_two_mul phi
  cases n with
  | zero =>
    refine Polynomial.funext fun x ↦ ?_
    simp only [Nat.cast_zero, add_zero, zero_add, meixnerPollaczekReal_zero,
      meixnerPollaczekReal_one, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, mul_one]
    rw [hcos2, hsin2]
    linear_combination -(4 * lam + 4 * lam ^ 2) * hsc
  | succ m =>
    have hprev := meixnerPollaczekReal_shift_elim_prev lam phi (n := m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hprev
    have hrec := meixnerPollaczekReal_add_two (lam + 1) phi m
    have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
    have hrec_mul := congrArg (fun p : ℝ[X] ↦ C ((m : ℝ) + 2) * p) hrec
    have hC_inv : C ((m : ℝ) + 2) * C (((m : ℝ) + 2)⁻¹) = 1 := by
      rw [← C_mul, mul_inv_cancel₀ hm2_ne, C_1]
    rw [← mul_assoc, hC_inv, one_mul] at hrec_mul
    refine Polynomial.funext fun x ↦ ?_
    have hp := congrArg (eval x) hprev
    have hr := congrArg (eval x) hrec_mul
    simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow] at hp hr ⊢
    push_cast at hp hr ⊢
    rw [hcos2, hsin2]
    linear_combination (2 * lam + (m : ℝ) + 2) * hp +
      2 * (Real.sin phi * x - lam * Real.cos phi) * hr -
      (4 * lam * (m : ℝ) + 8 * lam + 4 * lam ^ 2) *
        (meixnerPollaczekReal (lam + 1) phi (m + 1)).eval x * hsc

/-- Mixed parameter-shift recurrence for monic Meixner–Pollaczek polynomials:
eliminating the `(n - 1)` term via the `(λ + 1)` three-term recurrence expresses
`meixnerPollaczekMonic lam phi n` in terms of `meixnerPollaczekMonic (lam + 1) phi (n + 1)` and
`meixnerPollaczekMonic (lam + 1) phi n` for all `n : ℕ` whenever `Real.sin phi ≠ 0` and
`(2 * λ + n) * (2 * λ + n + 1) ≠ 0`. -/
theorem meixnerPollaczekMonic_mixed_shift (lam : ℝ) {phi : ℝ} (hphi : Real.sin phi ≠ 0)
    (n : ℕ) (h1 : 2 * lam + (n : ℝ) ≠ 0) (h2 : 2 * lam + (n : ℝ) + 1 ≠ 0) :
    meixnerPollaczekMonic lam phi n =
      C (-4 * Real.sin phi ^ 2 / ((2 * lam + (n : ℝ)) * (2 * lam + (n : ℝ) + 1))) *
          (X - C (lam * Real.cos phi / Real.sin phi)) *
          meixnerPollaczekMonic (lam + 1) phi (n + 1) +
        C (2 / ((2 * lam + (n : ℝ)) * (2 * lam + (n : ℝ) + 1))) *
          (C (1 - Real.cos (2 * phi)) * X ^ 2 +
            C (((n : ℝ) + 1) * Real.sin (2 * phi)) * X +
            C (lam ^ 2 - (lam ^ 2 + (n : ℝ) * lam + lam) * Real.cos (2 * phi))) *
          meixnerPollaczekMonic (lam + 1) phi n := by
  have hden : (2 * lam + (n : ℝ)) * (2 * lam + (n : ℝ) + 1) ≠ 0 := mul_ne_zero h1 h2
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hfac_n : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hfac_succ : (((n + 1)! : ℕ) : ℝ) = ((n : ℝ) + 1) * (n ! : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hpow_n : (2 * Real.sin phi) ^ n ≠ 0 := pow_ne_zero n (mul_ne_zero two_ne_zero hphi)
  have hpow_succ : (2 * Real.sin phi) ^ (n + 1) = (2 * Real.sin phi) ^ n * (2 * Real.sin phi) :=
    pow_succ _ n
  have hrel := meixnerPollaczekReal_mixed_shift lam phi n
  refine Polynomial.funext fun x ↦ ?_
  have hr := congrArg (eval x) hrel
  simp only [meixnerPollaczekMonic_apply, eval_add, eval_sub, eval_mul, eval_C, eval_X,
    eval_pow] at hr ⊢
  rw [hfac_succ, hpow_succ]
  field_simp [hphi, hden, hn1, hfac_n, hpow_n]
  linear_combination 2 * hr

/-! ### Section 3: Concrete Witnesses -/

/-- Concrete degree-`1` shift witness at `lam = 1`, `phi = π / 2`: verifies both the
complex/real shift identities (`meixnerPollaczek_param_shift_one`,
`meixnerPollaczekReal_param_shift_one`) and the monic mixed shift identity
(`meixnerPollaczekMonic_mixed_shift` at `n = 1`). -/
theorem meixnerPollaczekShift_witness_one :
    meixnerPollaczek 1 ((Real.pi : ℂ) / 2) 1 = C 2 * X ∧
      meixnerPollaczek 2 ((Real.pi : ℂ) / 2) 1 = C 2 * X ∧
      meixnerPollaczekReal 1 (Real.pi / 2) 1 = C 2 * X ∧
      meixnerPollaczekMonic 1 (Real.pi / 2) 1 = X ∧
      meixnerPollaczekMonic 2 (Real.pi / 2) 2 = X ^ 2 - 1 ∧
      meixnerPollaczekMonic 1 (Real.pi / 2) 1 =
        C (-4 * Real.sin (Real.pi / 2) ^ 2 / 12) *
            (X - C (1 * Real.cos (Real.pi / 2) / Real.sin (Real.pi / 2))) *
            meixnerPollaczekMonic 2 (Real.pi / 2) 2 +
          C (2 / 12) *
            (C (1 - Real.cos (2 * (Real.pi / 2))) * X ^ 2 +
              C (2 * Real.sin (2 * (Real.pi / 2))) * X +
              C (1 ^ 2 - (1 ^ 2 + 1 * 1 + 1) * Real.cos (2 * (Real.pi / 2)))) *
            meixnerPollaczekMonic 2 (Real.pi / 2) 1 := by
  have hc1 : meixnerPollaczek 1 ((Real.pi : ℂ) / 2) 1 = C 2 * X := by
    rw [meixnerPollaczek_one, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    simp
  have hc2 : meixnerPollaczek 2 ((Real.pi : ℂ) / 2) 1 = C 2 * X := by
    have h := meixnerPollaczek_param_shift_one 1 ((Real.pi : ℂ) / 2)
    rw [hc1, Complex.cos_pi_div_two, show (1 + 1 : ℂ) = 2 by norm_num] at h
    simpa using h.symm
  have hr1 : meixnerPollaczekReal 1 (Real.pi / 2) 1 = C 2 * X := by
    rw [meixnerPollaczekReal_one, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hm1 : meixnerPollaczekMonic 1 (Real.pi / 2) 1 = X := by
    rw [meixnerPollaczekMonic_apply, hr1, Real.sin_pi_div_two]
    rw [← mul_assoc, ← C_mul]
    norm_num
  have hm2 : meixnerPollaczekMonic 2 (Real.pi / 2) 2 = X ^ 2 - 1 := by
    rw [meixnerPollaczekMonic_apply, show (2 : ℕ) = 0 + 2 from rfl,
      meixnerPollaczekReal_add_two, show (0 + 1 : ℕ) = 1 from rfl,
      meixnerPollaczekReal_one, meixnerPollaczekReal_zero, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    refine Polynomial.funext fun x ↦ ?_
    simp only [eval_mul, eval_C, eval_sub, eval_add, eval_X, eval_pow, eval_one]
    norm_num
    ring
  have hphi : Real.sin (Real.pi / 2) ≠ 0 := by
    rw [Real.sin_pi_div_two]
    exact one_ne_zero
  have hmix := meixnerPollaczekMonic_mixed_shift 1 hphi 1 (by norm_num) (by norm_num)
  have hmix' :
      meixnerPollaczekMonic 1 (Real.pi / 2) 1 =
        C (-4 * Real.sin (Real.pi / 2) ^ 2 / 12) *
            (X - C (1 * Real.cos (Real.pi / 2) / Real.sin (Real.pi / 2))) *
            meixnerPollaczekMonic 2 (Real.pi / 2) 2 +
          C (2 / 12) *
            (C (1 - Real.cos (2 * (Real.pi / 2))) * X ^ 2 +
              C (2 * Real.sin (2 * (Real.pi / 2))) * X +
              C (1 ^ 2 - (1 ^ 2 + 1 * 1 + 1) * Real.cos (2 * (Real.pi / 2)))) *
            meixnerPollaczekMonic 2 (Real.pi / 2) 1 := by
    convert hmix using 4 <;> norm_num
  exact ⟨hc1, hc2, hr1, hm1, hm2, hmix'⟩

/-- Concrete degree-`2` shift witness at `lam = 1`, `phi = π / 2`: verifies the `n = 0` case of
`meixnerPollaczek_param_shift` / `meixnerPollaczekReal_param_shift` (`P_2^{(1)} = P_2^{(2)} + 1`)
and the monic mixed shift identity (`meixnerPollaczekMonic_mixed_shift` at `n = 2`). -/
theorem meixnerPollaczekShift_witness_two :
    meixnerPollaczek 1 ((Real.pi : ℂ) / 2) 2 = C 2 * X ^ 2 - 1 ∧
      meixnerPollaczek 2 ((Real.pi : ℂ) / 2) 2 = C 2 * X ^ 2 - C 2 ∧
      meixnerPollaczekReal 1 (Real.pi / 2) 2 = C 2 * X ^ 2 - 1 ∧
      meixnerPollaczekMonic 1 (Real.pi / 2) 2 = X ^ 2 - C (1 / 2) ∧
      meixnerPollaczekMonic 2 (Real.pi / 2) 3 = X ^ 3 - C (7 / 2) * X ∧
      meixnerPollaczekMonic 1 (Real.pi / 2) 2 =
        C (-4 * Real.sin (Real.pi / 2) ^ 2 / 20) *
            (X - C (1 * Real.cos (Real.pi / 2) / Real.sin (Real.pi / 2))) *
            meixnerPollaczekMonic 2 (Real.pi / 2) 3 +
          C (2 / 20) *
            (C (1 - Real.cos (2 * (Real.pi / 2))) * X ^ 2 +
              C (3 * Real.sin (2 * (Real.pi / 2))) * X +
              C (1 ^ 2 - (1 ^ 2 + 2 * 1 + 1) * Real.cos (2 * (Real.pi / 2)))) *
            meixnerPollaczekMonic 2 (Real.pi / 2) 2 := by
  have hc1 : meixnerPollaczek 1 ((Real.pi : ℂ) / 2) 2 = C 2 * X ^ 2 - 1 := by
    rw [meixnerPollaczek_two, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    norm_num
    ring
  have hc2 : meixnerPollaczek 2 ((Real.pi : ℂ) / 2) 2 = C 2 * X ^ 2 - C 2 := by
    have h := meixnerPollaczek_param_shift 1 ((Real.pi : ℂ) / 2) 0
    rw [hc1, Complex.cos_pi_div_two, meixnerPollaczek_zero,
      show (1 + 1 : ℂ) = 2 by norm_num] at h
    refine Polynomial.funext fun z ↦ ?_
    have hz := congrArg (eval z) h
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_one] at hz ⊢
    norm_num at hz ⊢
    linear_combination -hz
  have hr1 : meixnerPollaczekReal 1 (Real.pi / 2) 2 = C 2 * X ^ 2 - 1 := by
    rw [show (2 : ℕ) = 0 + 2 from rfl, meixnerPollaczekReal_add_two,
      show (0 + 1 : ℕ) = 1 from rfl, meixnerPollaczekReal_one, meixnerPollaczekReal_zero,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    refine Polynomial.funext fun x ↦ ?_
    simp only [eval_mul, eval_C, eval_sub, eval_add, eval_X, eval_pow, eval_one]
    norm_num
    ring
  have hm1 : meixnerPollaczekMonic 1 (Real.pi / 2) 2 = X ^ 2 - C (1 / 2) := by
    rw [meixnerPollaczekMonic_apply, hr1, Real.sin_pi_div_two]
    refine Polynomial.funext fun x ↦ ?_
    simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_one]
    norm_num
    ring
  have hm3 : meixnerPollaczekMonic 2 (Real.pi / 2) 3 = X ^ 3 - C (7 / 2) * X := by
    rw [meixnerPollaczekMonic_apply, show (3 : ℕ) = 1 + 2 from rfl,
      meixnerPollaczekReal_add_two, show (1 + 1 : ℕ) = 0 + 2 from rfl,
      meixnerPollaczekReal_add_two, show (0 + 1 : ℕ) = 1 from rfl,
      meixnerPollaczekReal_one, meixnerPollaczekReal_zero, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    refine Polynomial.funext fun x ↦ ?_
    simp only [eval_mul, eval_C, eval_sub, eval_add, eval_X, eval_pow, eval_one]
    norm_num
    ring
  have hphi : Real.sin (Real.pi / 2) ≠ 0 := by
    rw [Real.sin_pi_div_two]
    exact one_ne_zero
  have hmix := meixnerPollaczekMonic_mixed_shift 1 hphi 2 (by norm_num) (by norm_num)
  have hmix' :
      meixnerPollaczekMonic 1 (Real.pi / 2) 2 =
        C (-4 * Real.sin (Real.pi / 2) ^ 2 / 20) *
            (X - C (1 * Real.cos (Real.pi / 2) / Real.sin (Real.pi / 2))) *
            meixnerPollaczekMonic 2 (Real.pi / 2) 3 +
          C (2 / 20) *
            (C (1 - Real.cos (2 * (Real.pi / 2))) * X ^ 2 +
              C (3 * Real.sin (2 * (Real.pi / 2))) * X +
              C (1 ^ 2 - (1 ^ 2 + 2 * 1 + 1) * Real.cos (2 * (Real.pi / 2)))) *
            meixnerPollaczekMonic 2 (Real.pi / 2) 2 := by
    convert hmix using 4 <;> norm_num
  exact ⟨hc1, hc2, hr1, hm1, hm3, hmix'⟩

end Polynomial

end
