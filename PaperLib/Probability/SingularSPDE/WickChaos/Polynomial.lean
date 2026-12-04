module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.RingTheory.Polynomial.Hermite.Real

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Variance-Scaled Wick–Hermite Polynomials, Appell–Heat Calculus, and Generating Series

This module develops variance-scaled Wick–Hermite polynomials `W_n(v, x)` and their lifts in
`ℝ[X]`, establishes their zero- and unit-variance specializations, parity, parabolic Hermite
rescaling, joint smoothness, Appell spatial derivative, variance derivative, and backward
variance-heat partial differential equation, and proves their exponential generating series,
variance-state addition identity, and binomial state-shift identity.

## Main declarations

* `ProbabilityTheory.wickPoly`, `ProbabilityTheory.wickPolynomial`: variance-scaled Wick–Hermite
  polynomial `W_n(v, x)` and its monic degree-`n` lift in `ℝ[X]`.
* `ProbabilityTheory.wickPoly_zero_var`, `ProbabilityTheory.wickPoly_one_var`,
  `ProbabilityTheory.wickPoly_sq_var`, `ProbabilityTheory.wickPoly_eq_sqrt_pow_mul_hermite`:
  monomial and Hermite specializations and variance rescaling identities.
* `ProbabilityTheory.contDiff_wickPoly_uncurry`, `ProbabilityTheory.contDiff_wickPoly_right`,
  `ProbabilityTheory.contDiff_wickPoly_left`, `ProbabilityTheory.measurable_wickPoly_right`:
  smoothness, continuity, and Borel measurability of `wickPoly`.
* `ProbabilityTheory.hasDerivAt_wickPoly_right`, `ProbabilityTheory.deriv_wickPoly_right`,
  `ProbabilityTheory.derivative_wickPolynomial_succ`,
  `ProbabilityTheory.deriv_deriv_wickPoly_right`, `ProbabilityTheory.hasDerivAt_wickPoly_left`,
  `ProbabilityTheory.deriv_wickPoly_left`,
  `ProbabilityTheory.deriv_wickPoly_left_add_half_deriv_deriv_right`: Appell spatial derivative,
  variance derivative, and backward variance-heat partial differential equation.
* `ProbabilityTheory.hasSum_wickPoly_generating`, `ProbabilityTheory.summable_wickPoly_generating`,
  `ProbabilityTheory.summable_abs_wickPoly_generating`,
  `ProbabilityTheory.tsum_wickPoly_generating`, `ProbabilityTheory.wickPoly_add_add`,
  `ProbabilityTheory.wickPoly_add_right`: exponential generating series, variance-state addition,
  and binomial shift formulas.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace ProbabilityTheory

/-! ### Variance-scaled Wick–Hermite polynomials and polynomial lift -/

section WickPoly

/-- The `n`-th variance-scaled Wick–Hermite polynomial `W_n(v, x)`, defined recursively by
`W_0(v, x) = 1`, `W_1(v, x) = x`, and
`W_{n + 2}(v, x) = x * W_{n + 1}(v, x) - (n + 1) * v * W_n(v, x)`. -/
def wickPoly : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | 1, _, x => x
  | n + 2, v, x => x * wickPoly (n + 1) v x - ((n + 1 : ℕ) : ℝ) * v * wickPoly n v x

/-- Defining case equation for `ProbabilityTheory.wickPoly`. -/
theorem wickPoly_def (n : ℕ) (v x : ℝ) :
    wickPoly n v x = match n with
      | 0 => 1
      | 1 => x
      | m + 2 => x * wickPoly (m + 1) v x - ((m + 1 : ℕ) : ℝ) * v * wickPoly m v x := by
  cases n with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- Zeroth variance-scaled Wick–Hermite polynomial: `W_0(v, x) = 1`. -/
@[simp, grind =] theorem wickPoly_zero (v x : ℝ) : wickPoly 0 v x = 1 := rfl

/-- First variance-scaled Wick–Hermite polynomial: `W_1(v, x) = x`. -/
@[simp, grind =] theorem wickPoly_one (v x : ℝ) : wickPoly 1 v x = x := rfl

/-- Three-term recurrence for variance-scaled Wick–Hermite polynomials. -/
@[simp, grind =]
theorem wickPoly_succ_succ (n : ℕ) (v x : ℝ) :
    wickPoly (n + 2) v x = x * wickPoly (n + 1) v x - ((n + 1 : ℕ) : ℝ) * v * wickPoly n v x := rfl

/-- Closed form of the quadratic Wick polynomial `W_2(v, x) = x^2 - v`. -/
theorem wickPoly_two (v x : ℝ) : wickPoly 2 v x = x ^ 2 - v := by
  simp only [wickPoly_succ_succ, wickPoly_one, wickPoly_zero, Nat.zero_add, Nat.cast_one]; ring

/-- Closed form of the cubic Wick polynomial `W_3(v, x) = x^3 - 3 * v * x`. -/
theorem wickPoly_three (v x : ℝ) : wickPoly 3 v x = x ^ 3 - 3 * v * x := by
  change wickPoly (1 + 2) v x = _
  rw [wickPoly_succ_succ, wickPoly_two, wickPoly_one]; push_cast; ring

/-- Decomposition of the raw square `x^2` into second and zeroth Wick chaos components. -/
theorem sq_eq_wickPoly_two_add (v x : ℝ) : x ^ 2 = wickPoly 2 v x + v := by
  rw [wickPoly_two]; ring

/-- Decomposition of the raw cube `x^3` into third and first Wick chaos components. -/
theorem cube_eq_wickPoly_three_add (v x : ℝ) :
    x ^ 3 = wickPoly 3 v x + 3 * v * wickPoly 1 v x := by
  rw [wickPoly_three, wickPoly_one]; ring

/-- Polynomial lift of the `n`-th variance-scaled Wick–Hermite polynomial in `ℝ[X]` at fixed
variance parameter `v : ℝ`. -/
def wickPolynomial : ℕ → ℝ → Polynomial ℝ
  | 0, _ => 1
  | 1, _ => Polynomial.X
  | n + 2, v =>
    Polynomial.X * wickPolynomial (n + 1) v -
      Polynomial.C (((n + 1 : ℕ) : ℝ) * v) * wickPolynomial n v

/-- Defining case equation for `ProbabilityTheory.wickPolynomial`. -/
theorem wickPolynomial_def (n : ℕ) (v : ℝ) :
    wickPolynomial n v = match n with
      | 0 => 1
      | 1 => Polynomial.X
      | m + 2 =>
        Polynomial.X * wickPolynomial (m + 1) v -
          Polynomial.C (((m + 1 : ℕ) : ℝ) * v) * wickPolynomial m v := by
  cases n with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- Zeroth Wick–Hermite polynomial lift in `ℝ[X]`. -/
@[simp, grind =] theorem wickPolynomial_zero (v : ℝ) : wickPolynomial 0 v = 1 := rfl

/-- First Wick–Hermite polynomial lift in `ℝ[X]`. -/
@[simp, grind =] theorem wickPolynomial_one (v : ℝ) : wickPolynomial 1 v = Polynomial.X := rfl

/-- Three-term recurrence for the Wick–Hermite polynomial lift in `ℝ[X]`. -/
@[simp, grind =]
theorem wickPolynomial_succ_succ (n : ℕ) (v : ℝ) :
    wickPolynomial (n + 2) v =
      Polynomial.X * wickPolynomial (n + 1) v -
        Polynomial.C (((n + 1 : ℕ) : ℝ) * v) * wickPolynomial n v := rfl

private lemma eval_wickPolynomial_pair (n : ℕ) (v x : ℝ) :
    (wickPolynomial n v).eval x = wickPoly n v x ∧
      (wickPolynomial (n + 1) v).eval x = wickPoly (n + 1) v x := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    change (wickPolynomial (n + 2) v).eval x = wickPoly (n + 2) v x
    rw [wickPolynomial_succ_succ, wickPoly_succ_succ]; simp [ih.1, ih.2]

/-- Evaluating `wickPolynomial n v` at `x : ℝ` yields `wickPoly n v x`. -/
@[simp, grind =]
theorem eval_wickPolynomial (n : ℕ) (v x : ℝ) :
    (wickPolynomial n v).eval x = wickPoly n v x :=
  (eval_wickPolynomial_pair n v x).1

private lemma degree_and_monic_wickPolynomial_pair (n : ℕ) (v : ℝ) :
    ((wickPolynomial n v).degree = (n : WithBot ℕ) ∧ (wickPolynomial n v).Monic) ∧
      ((wickPolynomial (n + 1) v).degree = ((n + 1 : ℕ) : WithBot ℕ) ∧
        (wickPolynomial (n + 1) v).Monic) := by
  induction n with
  | zero => exact ⟨⟨degree_one, monic_one⟩, by simp [degree_X, monic_X]⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have hdegX : (Polynomial.X * wickPolynomial (n + 1) v).degree = ((n + 2 : ℕ) : WithBot ℕ) := by
      rw [degree_mul, degree_X, ih.2.1]; exact_mod_cast add_comm 1 (n + 1)
    have hle : (Polynomial.C (((n + 1 : ℕ) : ℝ) * v) * wickPolynomial n v).degree ≤
        (n : WithBot ℕ) := by
      have h1 := degree_mul_le (Polynomial.C (((n + 1 : ℕ) : ℝ) * v)) (wickPolynomial n v)
      have h2 : (Polynomial.C (((n + 1 : ℕ) : ℝ) * v)).degree + (wickPolynomial n v).degree ≤
          0 + (n : WithBot ℕ) := by rw [ih.1.1]; exact add_le_add_left degree_C_le _
      simpa only [zero_add] using h1.trans h2
    have hlt : (Polynomial.C (((n + 1 : ℕ) : ℝ) * v) * wickPolynomial n v).degree <
        (Polynomial.X * wickPolynomial (n + 1) v).degree := by
      rw [hdegX]; exact lt_of_le_of_lt hle (by norm_cast; omega)
    refine ⟨?_, ?_⟩
    · change (wickPolynomial (n + 2) v).degree = ((n + 2 : ℕ) : WithBot ℕ)
      rw [wickPolynomial_succ_succ, degree_sub_eq_left_of_degree_lt hlt, hdegX]
    · change (wickPolynomial (n + 2) v).Monic
      rw [wickPolynomial_succ_succ]; exact (monic_X.mul ih.2.2).sub_of_left hlt

/-- For every variance parameter `v : ℝ`, `wickPolynomial n v` has degree `n`. -/
@[simp]
theorem degree_wickPolynomial (n : ℕ) (v : ℝ) :
    (wickPolynomial n v).degree = (n : WithBot ℕ) :=
  (degree_and_monic_wickPolynomial_pair n v).1.1

/-- For every variance parameter `v : ℝ`, `wickPolynomial n v` is monic. -/
theorem monic_wickPolynomial (n : ℕ) (v : ℝ) : (wickPolynomial n v).Monic :=
  (degree_and_monic_wickPolynomial_pair n v).1.2

end WickPoly

/-! ### Specializations, parity, Hermite scaling, and Appell–heat calculus -/

section Calculus

private lemma wickPoly_zero_var_pair (n : ℕ) (x : ℝ) :
    wickPoly n 0 x = x ^ n ∧ wickPoly (n + 1) 0 x = x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    change wickPoly (n + 2) 0 x = x ^ (n + 2)
    rw [wickPoly_succ_succ, ih.2]; ring

/-- At zero variance, `W_n(0, x)` reduces to the ordinary monomial `x^n`. -/
theorem wickPoly_zero_var (n : ℕ) (x : ℝ) : wickPoly n 0 x = x ^ n :=
  (wickPoly_zero_var_pair n x).1

/-- At zero variance, `wickPolynomial n 0` equals `X^n` in `ℝ[X]`. -/
theorem wickPolynomial_zero_var (n : ℕ) : wickPolynomial n 0 = Polynomial.X ^ n := by
  apply Polynomial.funext; intro x; simp [wickPoly_zero_var]

private lemma wickPoly_one_var_pair (n : ℕ) (x : ℝ) :
    wickPoly n 1 x = aeval x (hermite n) ∧
      wickPoly (n + 1) 1 x = aeval x (hermite (n + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    change wickPoly (n + 2) 1 x = aeval x (hermite (n + 2))
    rw [wickPoly_succ_succ, Polynomial.hermite_add_two, ih.2, ih.1]
    simp only [mul_one, map_sub, map_mul, aeval_X, nsmul_eq_mul, map_add, map_natCast, map_one,
      Nat.cast_add, Nat.cast_one]

/-- At unit variance, `W_n(1, x)` coincides with the probabilists' Hermite polynomial `H_n(x)`. -/
theorem wickPoly_one_var (n : ℕ) (x : ℝ) : wickPoly n 1 x = aeval x (hermite n) :=
  (wickPoly_one_var_pair n x).1

/-- At unit variance, `wickPolynomial n 1` equals `TauCeti.hermiteℝ n` in `ℝ[X]`. -/
theorem wickPolynomial_one_var (n : ℕ) : wickPolynomial n 1 = TauCeti.hermiteℝ n := by
  apply Polynomial.funext; intro x
  rw [eval_wickPolynomial, TauCeti.eval_hermiteℝ, wickPoly_one_var]

private lemma wickPoly_neg_pair (n : ℕ) (v x : ℝ) :
    wickPoly n v (-x) = (-1) ^ n * wickPoly n v x ∧
      wickPoly (n + 1) v (-x) = (-1) ^ (n + 1) * wickPoly (n + 1) v x := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    change wickPoly (n + 2) v (-x) = (-1) ^ (n + 2) * wickPoly (n + 2) v x
    rw [wickPoly_succ_succ, wickPoly_succ_succ, ih.2, ih.1]; ring

/-- Reflection parity of variance-scaled Wick polynomials: `W_n(v, -x) = (-1)^n * W_n(v, x)`. -/
theorem wickPoly_neg (n : ℕ) (v x : ℝ) : wickPoly n v (-x) = (-1) ^ n * wickPoly n v x :=
  (wickPoly_neg_pair n v x).1

private lemma wickPoly_mul_sq_pair (n : ℕ) (a v x : ℝ) :
    wickPoly n (a ^ 2 * v) (a * x) = a ^ n * wickPoly n v x ∧
      wickPoly (n + 1) (a ^ 2 * v) (a * x) = a ^ (n + 1) * wickPoly (n + 1) v x := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    change wickPoly (n + 2) (a ^ 2 * v) (a * x) = a ^ (n + 2) * wickPoly (n + 2) v x
    rw [wickPoly_succ_succ, wickPoly_succ_succ, ih.2, ih.1]; ring

/-- Parabolic variance-state homogeneity: `W_n(a^2 * v, a * x) = a^n * W_n(v, x)` for all
`a, v, x : ℝ`. -/
theorem wickPoly_mul_sq (n : ℕ) (a v x : ℝ) :
    wickPoly n (a ^ 2 * v) (a * x) = a ^ n * wickPoly n v x :=
  (wickPoly_mul_sq_pair n a v x).1

/-- Quadratic-variance Hermite scaling valid for all `a, z : ℝ` (including `a ≤ 0`):
`W_n(a^2, a * z) = a^n * H_n(z)`. -/
theorem wickPoly_sq_var (n : ℕ) (a z : ℝ) :
    wickPoly n (a ^ 2) (a * z) = a ^ n * aeval z (hermite n) := by
  simpa only [mul_one, wickPoly_one_var] using wickPoly_mul_sq n a 1 z

/-- Rescaling identity expressing `W_n(v, x)` in terms of `Polynomial.hermite n` for `v > 0`:
`W_n(v, x) = (√v)^n * H_n(x / √v)`. -/
theorem wickPoly_eq_sqrt_pow_mul_hermite (n : ℕ) {v : ℝ} (hv : 0 < v) (x : ℝ) :
    wickPoly n v x = (Real.sqrt v) ^ n * aeval (x / Real.sqrt v) (hermite n) := by
  have hv_eq : v = Real.sqrt v ^ 2 := (Real.sq_sqrt hv.le).symm
  have hx_eq : x = Real.sqrt v * (x / Real.sqrt v) :=
    (mul_div_cancel₀ x (Real.sqrt_pos.mpr hv).ne').symm
  conv_lhs => rw [hv_eq, hx_eq]
  exact wickPoly_sq_var n (Real.sqrt v) (x / Real.sqrt v)

private lemma contDiff_wickPoly_uncurry_pair (n : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun p : ℝ × ℝ ↦ wickPoly n p.1 p.2) ∧
      ContDiff ℝ k (fun p : ℝ × ℝ ↦ wickPoly (n + 1) p.1 p.2) := by
  induction n with
  | zero => exact ⟨contDiff_const, contDiff_snd⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    change ContDiff ℝ k (fun p : ℝ × ℝ ↦
      p.2 * wickPoly (n + 1) p.1 p.2 - ((n + 1 : ℕ) : ℝ) * p.1 * wickPoly n p.1 p.2)
    exact (contDiff_snd.mul ih.2).sub ((contDiff_const.mul contDiff_fst).mul ih.1)

/-- Joint smoothness of `(v, x) ↦ W_n(v, x)` on `ℝ × ℝ`. -/
theorem contDiff_wickPoly_uncurry (n : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun p : ℝ × ℝ ↦ wickPoly n p.1 p.2) :=
  (contDiff_wickPoly_uncurry_pair n).1

/-- Smoothness of the spatial map `x ↦ W_n(v, x)` at fixed variance parameter `v : ℝ`. -/
theorem contDiff_wickPoly_right (n : ℕ) (v : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (wickPoly n v) :=
  (contDiff_wickPoly_uncurry n).comp (contDiff_const.prodMk contDiff_id)

/-- Smoothness of the variance map `w ↦ W_n(w, x)` at fixed state `x : ℝ`. -/
theorem contDiff_wickPoly_left (n : ℕ) (x : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun w ↦ wickPoly n w x) :=
  (contDiff_wickPoly_uncurry n).comp (contDiff_id.prodMk contDiff_const)

/-- Continuity of `x ↦ W_n(v, x)`. -/
@[fun_prop]
theorem continuous_wickPoly_right (n : ℕ) (v : ℝ) : Continuous (wickPoly n v) :=
  (contDiff_wickPoly_right n v (k := 0)).continuous

/-- Continuity of `(v, x) ↦ W_n(v, x)` on `ℝ × ℝ`. -/
@[fun_prop]
theorem continuous_wickPoly_uncurry (n : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ wickPoly n p.1 p.2) :=
  (contDiff_wickPoly_uncurry n (k := 0)).continuous

/-- Borel measurability of `x ↦ W_n(v, x)`. -/
@[fun_prop]
theorem measurable_wickPoly_right (n : ℕ) (v : ℝ) : Measurable (wickPoly n v) :=
  (continuous_wickPoly_right n v).measurable

private lemma hasDerivAt_wickPoly_right_pair (n : ℕ) (v : ℝ) :
    (∀ x : ℝ, HasDerivAt (wickPoly (n + 1) v) (((n + 1 : ℕ) : ℝ) * wickPoly n v x) x) ∧
      (∀ x : ℝ, HasDerivAt (wickPoly (n + 2) v) (((n + 2 : ℕ) : ℝ) * wickPoly (n + 1) v x) x) := by
  induction n with
  | zero =>
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [funext (wickPoly_one v)]; simpa using hasDerivAt_id' x
    · rw [funext (wickPoly_two v)]; simpa [wickPoly_one] using (hasDerivAt_pow 2 x).sub_const v
  | succ n ih =>
    refine ⟨ih.2, fun x ↦ ?_⟩
    have hfn : wickPoly (n + 1 + 2) v = fun y ↦
        y * wickPoly (n + 2) v y - ((n + 2 : ℕ) : ℝ) * v * wickPoly (n + 1) v y :=
      funext fun _ ↦ rfl
    rw [hfn]
    refine (((hasDerivAt_id' x).mul (ih.2 x)).sub
      ((ih.1 x).const_mul (((n + 2 : ℕ) : ℝ) * v))).congr_deriv ?_
    rw [wickPoly_succ_succ]; push_cast; ring

/-- Appell spatial derivative property (`HasDerivAt` form):
`∂_x W_{n + 1}(v, x) = (n + 1) * W_n(v, x)`. -/
theorem hasDerivAt_wickPoly_right (n : ℕ) (v x : ℝ) :
    HasDerivAt (wickPoly (n + 1) v) (((n + 1 : ℕ) : ℝ) * wickPoly n v x) x :=
  (hasDerivAt_wickPoly_right_pair n v).1 x

/-- Appell spatial derivative identity (`deriv` form):
`deriv (wickPoly (n + 1) v) x = (n + 1) * wickPoly n v x`. -/
theorem deriv_wickPoly_right (n : ℕ) (v x : ℝ) :
    deriv (wickPoly (n + 1) v) x = ((n + 1 : ℕ) : ℝ) * wickPoly n v x :=
  (hasDerivAt_wickPoly_right n v x).deriv

/-- Formal polynomial derivative of `wickPolynomial (n + 1) v` in `ℝ[X]`. -/
theorem derivative_wickPolynomial_succ (n : ℕ) (v : ℝ) :
    Polynomial.derivative (wickPolynomial (n + 1) v) = (n + 1) • wickPolynomial n v := by
  apply Polynomial.funext; intro x
  have hd' : HasDerivAt (wickPoly (n + 1) v)
      ((Polynomial.derivative (wickPolynomial (n + 1) v)).eval x) x := by
    simpa [funext (eval_wickPolynomial (n + 1) v)] using (wickPolynomial (n + 1) v).hasDerivAt x
  rw [hd'.unique (hasDerivAt_wickPoly_right n v x)]; simp [nsmul_eq_mul]

/-- Second spatial derivative of `W_{n + 2}(v, ·)`:
`∂_x^2 W_{n + 2}(v, x) = (n + 2) * (n + 1) * W_n(v, x)`. -/
theorem deriv_deriv_wickPoly_right (n : ℕ) (v x : ℝ) :
    deriv (deriv (wickPoly (n + 2) v)) x =
      ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * wickPoly n v x := by
  rw [funext (deriv_wickPoly_right (n + 1) v)]
  exact (((hasDerivAt_wickPoly_right n v x).const_mul ((n + 2 : ℕ) : ℝ)).deriv).trans (by ring)

private lemma hasDerivAt_wickPoly_left_pair (n : ℕ) (x : ℝ) :
    (∀ v : ℝ, HasDerivAt (fun w ↦ wickPoly (n + 2) w x)
        (-((((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) / 2) * wickPoly n v x) v) ∧
      (∀ v : ℝ, HasDerivAt (fun w ↦ wickPoly (n + 3) w x)
        (-((((n + 3 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) / 2) * wickPoly (n + 1) v x) v) := by
  induction n with
  | zero =>
    refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
    · rw [show (fun w ↦ wickPoly 2 w x) = fun w ↦ x ^ 2 - w from funext fun w ↦ wickPoly_two w x]
      exact ((hasDerivAt_id' v).const_sub (x ^ 2)).congr_deriv (by simp)
    · rw [show (fun w ↦ wickPoly 3 w x) = fun w ↦ x ^ 3 - (3 * x) * w from
        funext fun w ↦ by rw [wickPoly_three]; ring]
      refine (((hasDerivAt_id' v).const_mul (3 * x)).const_sub (x ^ 3)).congr_deriv ?_
      simp only [wickPoly_one, Nat.zero_add, Nat.cast_ofNat]; ring
  | succ n ih =>
    refine ⟨ih.2, fun v ↦ ?_⟩
    have hfn : (fun w ↦ wickPoly (n + 1 + 3) w x) = fun w ↦
        x * wickPoly (n + 3) w x - ((n + 3 : ℕ) : ℝ) * (w * wickPoly (n + 2) w x) := by
      ext w; change wickPoly ((n + 2) + 2) w x = _; rw [wickPoly_succ_succ]; push_cast; ring
    rw [hfn]
    refine (((ih.2 v).const_mul x).sub
      (((hasDerivAt_id' v).mul (ih.1 v)).const_mul ((n + 3 : ℕ) : ℝ))).congr_deriv ?_
    rw [wickPoly_succ_succ]; push_cast; ring

/-- Variance derivative identity (`HasDerivAt` form):
`∂_v W_{n + 2}(v, x) = -((n + 2) * (n + 1) / 2) * W_n(v, x)`. -/
theorem hasDerivAt_wickPoly_left (n : ℕ) (v x : ℝ) :
    HasDerivAt (fun w ↦ wickPoly (n + 2) w x)
      (-(((n + 2) * (n + 1) : ℝ) / 2) * wickPoly n v x) v :=
  ((hasDerivAt_wickPoly_left_pair n x).1 v).congr_deriv (by push_cast; ring)

/-- Variance derivative identity (`deriv` form):
`deriv (fun w ↦ wickPoly (n + 2) w x) v = -((n + 2) * (n + 1) / 2) * wickPoly n v x`. -/
theorem deriv_wickPoly_left (n : ℕ) (v x : ℝ) :
    deriv (fun w ↦ wickPoly (n + 2) w x) v =
      -(((n + 2) * (n + 1) : ℝ) / 2) * wickPoly n v x :=
  (hasDerivAt_wickPoly_left n v x).deriv

/-- **Backward variance-heat partial differential equation** for Wick–Hermite polynomials:
for all `n : ℕ` and `v, x : ℝ`, `(∂_v + (1 / 2) ∂_x^2) W_n(v, x) = 0`. -/
theorem deriv_wickPoly_left_add_half_deriv_deriv_right (n : ℕ) (v x : ℝ) :
    deriv (fun w ↦ wickPoly n w x) v + (1 / 2) * deriv (deriv (wickPoly n v)) x = 0 := by
  rcases n with _ | _ | n
  · have h1 : deriv (fun w ↦ wickPoly 0 w x) v = 0 := (hasDerivAt_const v (1 : ℝ)).deriv
    have h2 : deriv (wickPoly 0 v) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ (hasDerivAt_const y (1 : ℝ)).deriv
    rw [h1, h2, deriv_const]; ring
  · have h1 : deriv (fun w ↦ wickPoly 1 w x) v = 0 := (hasDerivAt_const v x).deriv
    have h2 : deriv (wickPoly 1 v) = fun _ ↦ (1 : ℝ) :=
      funext fun y ↦ by simpa using deriv_wickPoly_right 0 v y
    rw [h1, h2, deriv_const]; ring
  · rw [deriv_wickPoly_left, deriv_deriv_wickPoly_right]; push_cast; ring

end Calculus

/-! ### Exponential generating series, variance addition, and binomial shift -/

section GeneratingSeries

private def wickGenProfile (v x t : ℝ) : ℝ := Real.exp (t * x - t ^ 2 * v / 2)

private lemma contDiff_wickGenProfile (v x : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (wickGenProfile v x) := by
  change ContDiff ℝ k (fun t ↦ Real.exp (t * x - t ^ 2 * v / 2)); fun_prop

private lemma hasDerivAt_wickGenProfile (v x t : ℝ) :
    HasDerivAt (wickGenProfile v x) ((x - v * t) * wickGenProfile v x t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s * x) x t := by simpa using (hasDerivAt_id' t).mul_const x
  have hquad : HasDerivAt (fun s : ℝ ↦ s ^ 2 * v / 2) (v * t) t :=
    (((hasDerivAt_pow 2 t).mul_const v).div_const 2).congr_deriv (by ring)
  exact (hlin.sub hquad).exp.congr_deriv (mul_comm _ _)

private lemma iteratedDeriv_wickGenProfile (n : ℕ) (v x t : ℝ) :
    iteratedDeriv n (wickGenProfile v x) t =
      wickPoly n v (x - v * t) * wickGenProfile v x t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext (fun s ↦ ih s)]
    rcases n with _ | n
    · simp only [wickPoly_zero, one_mul]; exact (hasDerivAt_wickGenProfile v x t).deriv
    · have hshift : HasDerivAt (fun s : ℝ ↦ x - v * s) (-v) t := by
        simpa using ((hasDerivAt_id' t).const_mul v).const_sub x
      have hpoly : HasDerivAt (fun s : ℝ ↦ wickPoly (n + 1) v (x - v * s))
          (((n + 1 : ℕ) : ℝ) * wickPoly n v (x - v * t) * (-v)) t :=
        (hasDerivAt_wickPoly_right n v (x - v * t)).comp t hshift
      refine (hpoly.mul (hasDerivAt_wickGenProfile v x t)).deriv.trans ?_
      rw [wickPoly_succ_succ]; ring

private lemma iteratedDeriv_wickGenProfile_zero (n : ℕ) (v x : ℝ) :
    iteratedDeriv n (wickGenProfile v x) 0 = wickPoly n v x := by
  rw [iteratedDeriv_wickGenProfile]; simp [wickGenProfile]

private def wickGenComplex (v x : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((x : ℂ) * z - z ^ 2 * (v : ℂ) / 2)

private lemma hasDerivAt_wickGenComplex (v x : ℝ) (z : ℂ) :
    HasDerivAt (wickGenComplex v x) (((x : ℂ) - (v : ℂ) * z) * wickGenComplex v x z) z := by
  have hlin : HasDerivAt (fun w : ℂ ↦ (x : ℂ) * w) (x : ℂ) z := by
    simpa using (hasDerivAt_id' z).const_mul (x : ℂ)
  have hquad : HasDerivAt (fun w : ℂ ↦ w ^ 2 * (v : ℂ) / 2) ((v : ℂ) * z) z :=
    (((hasDerivAt_pow 2 z).mul_const (v : ℂ)).div_const 2).congr_deriv (by ring)
  exact (hlin.sub hquad).cexp.congr_deriv (mul_comm _ _)

private lemma iteratedDeriv_wickGenComplex (n : ℕ) (v x : ℝ) (z : ℂ) :
    iteratedDeriv n (wickGenComplex v x) z =
      aeval ((x : ℂ) - (v : ℂ) * z) (wickPolynomial n v) * wickGenComplex v x z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext (fun w ↦ ih w)]
    rcases n with _ | n
    · simp only [wickPolynomial_zero, map_one, one_mul, zero_add, wickPolynomial_one, aeval_X]
      exact (hasDerivAt_wickGenComplex v x z).deriv
    · have hshift : HasDerivAt (fun w : ℂ ↦ (x : ℂ) - (v : ℂ) * w) (-(v : ℂ)) z := by
        simpa using ((hasDerivAt_id' z).const_mul (v : ℂ)).const_sub (x : ℂ)
      have hpoly := ((wickPolynomial (n + 1) v).hasDerivAt_aeval
        ((x : ℂ) - (v : ℂ) * z)).comp z hshift
      refine (hpoly.mul (hasDerivAt_wickGenComplex v x z)).deriv.trans ?_
      change aeval ((x : ℂ) - (v : ℂ) * z) (derivative (wickPolynomial (n + 1) v)) * -(v : ℂ) *
          wickGenComplex v x z +
          aeval ((x : ℂ) - (v : ℂ) * z) (wickPolynomial (n + 1) v) *
            (((x : ℂ) - (v : ℂ) * z) * wickGenComplex v x z) =
        aeval ((x : ℂ) - (v : ℂ) * z) (wickPolynomial (n + 2) v) * wickGenComplex v x z
      rw [derivative_wickPolynomial_succ, wickPolynomial_succ_succ]
      simp only [map_sub, map_mul, aeval_X, aeval_C, RCLike.algebraMap_eq_ofReal,
        nsmul_eq_mul, map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one,
        RCLike.ofReal_eq_complex_ofReal]; ring

/-- **Exponential generating series of variance-scaled Wick–Hermite polynomials** (`HasSum` form):
for all `v, t, x : ℝ`, `∑_{n ≥ 0} (t^n / n!) * W_n(v, x) = exp (t * x - t^2 * v / 2)`. -/
theorem hasSum_wickPoly_generating (v t x : ℝ) :
    HasSum (fun n : ℕ ↦ t ^ n / (n.factorial : ℝ) * wickPoly n v x)
      (Real.exp (t * x - t ^ 2 * v / 2)) := by
  have hf : Differentiable ℂ (wickGenComplex v x) := by
    change Differentiable ℂ (fun z ↦ Complex.exp ((x : ℂ) * z - z ^ 2 * (v : ℂ) / 2)); fun_prop
  refine Complex.hasSum_ofReal.mp ?_
  have hsum := Complex.hasSum_taylorSeries_of_entire hf 0 (t : ℂ)
  have hval : wickGenComplex v x (t : ℂ) = ((Real.exp (t * x - t ^ 2 * v / 2) : ℝ) : ℂ) := by
    simp only [wickGenComplex, Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hval] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have haeval : aeval (x : ℂ) (wickPolynomial n v) = ((wickPoly n v x : ℝ) : ℂ) := by
    simpa [eval_wickPolynomial] using aeval_algHom_apply Complex.ofRealAm x (wickPolynomial n v)
  have h0 : wickGenComplex v x 0 = 1 := by simp [wickGenComplex]
  simp only [sub_zero, iteratedDeriv_wickGenComplex, mul_zero, h0, mul_one, haeval, smul_eq_mul]
  push_cast; ring

/-- The exponential generating series `n ↦ (t^n / n!) * W_n(v, x)` is summable for all
`v, t, x : ℝ`. -/
theorem summable_wickPoly_generating (v t x : ℝ) :
    Summable (fun n : ℕ ↦ t ^ n / (n.factorial : ℝ) * wickPoly n v x) :=
  (hasSum_wickPoly_generating v t x).summable

/-- The exponential generating series `n ↦ (t^n / n!) * W_n(v, x)` is absolutely summable for all
`v, t, x : ℝ`. -/
theorem summable_abs_wickPoly_generating (v t x : ℝ) :
    Summable (fun n : ℕ ↦ |t ^ n / (n.factorial : ℝ) * wickPoly n v x|) :=
  summable_abs_iff.mpr (summable_wickPoly_generating v t x)

/-- **Exponential generating function of variance-scaled Wick–Hermite polynomials** (`tsum` form):
`∑' n, (t^n / n!) * W_n(v, x) = exp (t * x - t^2 * v / 2)`. -/
theorem tsum_wickPoly_generating (v t x : ℝ) :
    (∑' n : ℕ, t ^ n / (n.factorial : ℝ) * wickPoly n v x) =
      Real.exp (t * x - t ^ 2 * v / 2) :=
  (hasSum_wickPoly_generating v t x).tsum_eq

/-- **Variance-state addition identity** for Wick–Hermite polynomials:
`W_n(v₁ + v₂, x₁ + x₂) = ∑_{k = 0}^n C(n, k) * W_k(v₁, x₁) * W_{n - k}(v₂, x₂)`. -/
theorem wickPoly_add_add (n : ℕ) (v₁ v₂ x₁ x₂ : ℝ) :
    wickPoly n (v₁ + v₂) (x₁ + x₂) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * wickPoly k v₁ x₁ * wickPoly (n - k) v₂ x₂ := by
  have hprod : wickGenProfile (v₁ + v₂) (x₁ + x₂) =
      wickGenProfile v₁ x₁ * wickGenProfile v₂ x₂ := by
    ext t; simp only [wickGenProfile, Pi.mul_apply, ← Real.exp_add]; congr 1; ring
  rw [← iteratedDeriv_wickGenProfile_zero n (v₁ + v₂) (x₁ + x₂), hprod,
    iteratedDeriv_mul (contDiff_wickGenProfile v₁ x₁).contDiffAt
      (contDiff_wickGenProfile v₂ x₂).contDiffAt]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [iteratedDeriv_wickGenProfile_zero, iteratedDeriv_wickGenProfile_zero]

/-- **Binomial state-shift identity** for Wick–Hermite polynomials:
`W_n(v, x + y) = ∑_{k = 0}^n C(n, k) * y^{n - k} * W_k(v, x)`. -/
theorem wickPoly_add_right (n : ℕ) (v x y : ℝ) :
    wickPoly n v (x + y) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * y ^ (n - k) * wickPoly k v x := by
  have h := wickPoly_add_add n v 0 x y
  rw [add_zero] at h; rw [h]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [wickPoly_zero_var]; ring

end GeneratingSeries

end ProbabilityTheory
