module

public import PaperLib.Analysis.RadonTransform.FunkMultiplier
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Classical Legendre Polynomials and Associated Legendre Functions

Defines classical Legendre polynomials $P_n \in \mathbb{R}[X]$ via `Polynomial.shiftedLegendre`,
proves the Sturm–Liouville ODE for `Polynomial.shiftedLegendre` and `Polynomial.legendre` and its
$k$-fold differentiated form, records `Real.chebyshevU_eval_cos_mul_sin`, defines Condon–Shortley
(`Real.assocLegendre`) and Ferrers unsigned (`Real.assocLegendreUnsigned`) associated Legendre
functions, and establishes polar evaluations on $[0, \pi]$, raising `HasDerivAt`/`deriv` ladder
identities on $(0, \pi)$, low-degree closed forms, and non-vacuity/sharpness witnesses.

## Main declarations

* `Polynomial.legendre`, `Polynomial.legendre_eval`, `Polynomial.legendre_eval_neg`,
  `Polynomial.natDegree_legendre`, `Polynomial.shiftedLegendre_ode`, `Polynomial.legendre_ode`,
  `Polynomial.iterate_derivative_legendre_ode`.
* `Real.chebyshevU_eval_cos_mul_sin`, `Real.assocLegendre`, `Real.assocLegendreUnsigned`,
  `Real.assocLegendre_neg_order`, `Real.assocLegendre_neg`, `Real.assocLegendre_cos`,
  `Real.hasDerivAt_assocLegendre_cos`, `Real.hasDerivAt_assocLegendreUnsigned_cos`, and witnesses.
-/

@[expose] public section

noncomputable section

open scoped Nat Real Topology

namespace Polynomial

-- ## Classical Legendre polynomials

/-- Classical degree-$n$ Legendre polynomial $P_n \in \mathbb{R}[X]$. -/
def legendre (n : ℕ) : ℝ[X] :=
  ((shiftedLegendre n).map (algebraMap ℤ ℝ)).comp (C (1 / 2 : ℝ) * (1 - X))

/-- Definitional unfolding of `Polynomial.legendre`. -/
lemma legendre_def (n : ℕ) :
    legendre n = ((shiftedLegendre n).map (algebraMap ℤ ℝ)).comp (C (1 / 2 : ℝ) * (1 - X)) :=
  rfl

/-- Evaluation of `Polynomial.legendre n` as a shifted Legendre evaluation at $(1 - t) / 2$. -/
@[simp, grind =]
theorem legendre_eval (n : ℕ) (t : ℝ) :
    (legendre n).eval t = aeval ((1 - t) / 2) (shiftedLegendre n) := by
  rw [legendre_def, eval_comp, aeval_def, eval₂_eq_eval_map]
  congr 1; simp only [eval_mul, eval_C, eval_sub, eval_one, eval_X]; ring

/-- Evaluation of `Polynomial.legendre n` in terms of `shiftedLegendre` at $(t + 1) / 2$. -/
theorem legendre_eval_eq_neg_one_pow_mul_aeval_add_one_div_two (n : ℕ) (t : ℝ) :
    (legendre n).eval t = (-1 : ℝ) ^ n * aeval ((t + 1) / 2) (shiftedLegendre n) := by
  rw [legendre_eval, neg_one_pow_mul_aeval_add_one_div_two_shiftedLegendre]

/-- The degree-$0$ Legendre polynomial is `1`. -/
@[simp, grind =] theorem legendre_zero : legendre 0 = 1 := by apply Polynomial.funext; intro t; simp

/-- The degree-$1$ Legendre polynomial is `X`. -/
@[simp, grind =] theorem legendre_one : legendre 1 = X := by apply Polynomial.funext; intro t; simp

/-- The degree-$2$ Legendre polynomial is `C (3 / 2 : ℝ) * X ^ 2 - C (1 / 2 : ℝ)`. -/
theorem legendre_two : legendre 2 = C (3 / 2 : ℝ) * X ^ 2 - C (1 / 2 : ℝ) := by
  apply Polynomial.funext; intro t
  simp only [legendre_eval, aeval_one_sub_div_two_shiftedLegendre_two, eval_sub, eval_mul, eval_C,
    eval_pow, eval_X]; ring

/-- Boundary evaluation `(legendre n).eval 1 = 1`. -/
@[grind =] theorem legendre_eval_one (n : ℕ) : (legendre n).eval 1 = 1 := by
  rw [legendre_eval, sub_self, zero_div, aeval_def, eval₂_eq_eval_map, eval_zero_map,
    ← coeff_zero_eq_eval_zero, coeff_shiftedLegendre]; simp

/-- Reflection parity of `Polynomial.legendre`: $P_n(-t) = (-1)^n P_n(t)$. -/
theorem legendre_eval_neg (n : ℕ) (t : ℝ) :
    (legendre n).eval (-t) = (-1 : ℝ) ^ n * (legendre n).eval t := by
  rw [legendre_eval, legendre_eval, aeval_one_sub_neg_div_two_shiftedLegendre]

/-- Boundary evaluation `(legendre n).eval (-1) = (-1) ^ n`. -/
@[grind =] theorem legendre_eval_neg_one (n : ℕ) : (legendre n).eval (-1) = (-1 : ℝ) ^ n := by
  rw [legendre_eval_neg, legendre_eval_one, mul_one]

/-- Composing `Polynomial.legendre n` with `-X` multiplies it by `(-1) ^ n`. -/
theorem legendre_comp_neg (n : ℕ) : (legendre n).comp (-X) = C ((-1 : ℝ) ^ n) * legendre n := by
  apply Polynomial.funext; intro t
  rw [eval_comp, eval_neg, eval_X, legendre_eval_neg, eval_mul, eval_C]

/-- Every classical Legendre polynomial `Polynomial.legendre n` is nonzero. -/
@[simp] theorem legendre_ne_zero (n : ℕ) : legendre n ≠ 0 := fun h ↦ by
  have h1 := legendre_eval_one n; rw [h, eval_zero] at h1; norm_num at h1

/-- The natural degree of `Polynomial.legendre n` equals `n`. -/
@[simp] theorem natDegree_legendre (n : ℕ) : (legendre n).natDegree = n := by
  have hdeg : (C (1 / 2 : ℝ) * (1 - X)).natDegree = 1 := by
    have hlin : C (1 / 2 : ℝ) * (1 - X) = C (-1 / 2 : ℝ) * X + C (1 / 2 : ℝ) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, C_neg]; ring
    rw [hlin, natDegree_add_C, natDegree_C_mul_X _ (by norm_num)]
  rw [legendre_def, natDegree_comp, hdeg, mul_one,
    natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℝ)),
    natDegree_shiftedLegendre]

/-- The degree of `Polynomial.legendre n` equals `(n : WithBot ℕ)`. -/
@[simp] theorem degree_legendre (n : ℕ) : (legendre n).degree = n := by
  rw [degree_eq_natDegree (legendre_ne_zero n), natDegree_legendre]

/-- Composing `derivative^[k] (legendre n)` with `-X` multiplies by `(-1) ^ (n + k)`. -/
theorem iterate_derivative_legendre_comp_neg (n k : ℕ) :
    (derivative^[k] (legendre n)).comp (-X) =
      C ((-1 : ℝ) ^ (n + k)) * derivative^[k] (legendre n) := by
  induction k with
  | zero => simpa using legendre_comp_neg n
  | succ k ih =>
    have hd := congr_arg derivative ih
    rw [derivative_comp, derivative_neg, derivative_X, derivative_C_mul] at hd
    rw [Function.iterate_succ_apply' derivative k,
      show C ((-1 : ℝ) ^ (n + (k + 1))) = -C ((-1 : ℝ) ^ (n + k)) by
        rw [← add_assoc, pow_succ, mul_neg_one, C_neg]]
    linear_combination -hd

-- ## Legendre Sturm–Liouville ODE and iterated derivatives

private lemma coeff_iterate_derivative_two {R : Type*} [CommSemiring R] (p : R[X]) (k : ℕ) :
    (derivative^[2] p).coeff k = p.coeff (k + 2) * (k + 2) * (k + 1) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, coeff_derivative, coeff_derivative]
  simp only [add_assoc, Nat.cast_add, Nat.cast_one]; ring

private lemma coeff_shiftedLegendre_ode_step (n k : ℕ) :
    ((k + 1 : ℤ) ^ 2) * (shiftedLegendre n).coeff (k + 1) +
      ((n : ℤ) - k) * (n + k + 1) * (shiftedLegendre n).coeff k = 0 := by
  rcases le_or_gt n k with hnk | hkn
  · rcases eq_or_lt_of_le hnk with rfl | hlt
    · rw [coeff_shiftedLegendre, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]; simp
    · rw [coeff_shiftedLegendre, coeff_shiftedLegendre,
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hlt), Nat.choose_eq_zero_of_lt hlt]; simp
  · rw [coeff_shiftedLegendre, coeff_shiftedLegendre]
    have h1 := Nat.choose_succ_right_eq n k
    have h2 : (n + k + 1).choose n * (k + 1) = (n + k).choose n * (n + k + 1) := by
      simpa [add_assoc] using (Nat.choose_mul_succ_eq (n + k) n).symm
    have hmul : (k + 1) ^ 2 * (n.choose (k + 1) * (n + k + 1).choose n) =
        (n - k) * (n + k + 1) * (n.choose k * (n + k).choose n) := by
      rw [show (k + 1) ^ 2 * (n.choose (k + 1) * (n + k + 1).choose n) =
          (n.choose (k + 1) * (k + 1)) * ((n + k + 1).choose n * (k + 1)) by ring, h1, h2]; ring
    have hmulZ := congr_arg (Nat.cast : ℕ → ℤ) hmul
    push_cast [hkn.le] at hmulZ; linear_combination -((-1 : ℤ) ^ k * hmulZ)

/-- Shifted Legendre ODE in $\mathbb{Z}[X]$:
$(X - X^2)\widetilde{P}_n'' + (1 - 2X)\widetilde{P}_n' + n(n+1)\widetilde{P}_n = 0$. -/
theorem shiftedLegendre_ode (n : ℕ) :
    (X - X ^ 2) * derivative^[2] (shiftedLegendre n) +
      (1 - 2 * X) * derivative (shiftedLegendre n) +
      C ((n * (n + 1) : ℕ) : ℤ) * shiftedLegendre n = 0 := by
  ext k
  have hX (q : ℤ[X]) : (X * q).coeff k = if 1 ≤ k then q.coeff (k - 1) else 0 := by
    rw [← pow_one (X : ℤ[X]), coeff_X_pow_mul']
  simp only [sub_mul, one_mul, mul_assoc, coeff_add, coeff_sub, coeff_zero, coeff_C_mul,
    coeff_ofNat_mul, hX, coeff_X_pow_mul']
  have hstep := coeff_shiftedLegendre_ode_step n k
  rcases k with _ | _ | k
  · simp only [zero_add, coeff_iterate_derivative_two, coeff_derivative]
    push_cast at hstep ⊢; linear_combination hstep
  · simp only [le_refl, ↓reduceIte, Nat.sub_self, coeff_iterate_derivative_two, coeff_derivative]
    push_cast at hstep ⊢; linear_combination hstep
  · simp only [show 1 ≤ k + 2 by omega, show 2 ≤ k + 2 by omega, ↓reduceIte,
      show k + 2 - 1 = k + 1 by omega, coeff_iterate_derivative_two, coeff_derivative]
    push_cast at hstep ⊢; linear_combination hstep

/-- Classical Legendre Sturm–Liouville ODE $(1 - X^2) P_n'' - 2 X P_n' + n(n+1) P_n = 0$. -/
theorem legendre_ode (n : ℕ) :
    (1 - X ^ 2) * derivative^[2] (legendre n) - C (2 : ℝ) * X * derivative (legendre n) +
      C ((n : ℝ) * (n + 1)) * legendre n = 0 := by
  set q : ℝ[X] := C (1 / 2 : ℝ) * (1 - X)
  have hq : derivative q = C (-1 / 2 : ℝ) := by
    rw [derivative_C_mul, derivative_sub, derivative_one, derivative_X, zero_sub, mul_neg_one,
      ← C_neg, neg_div]
  have hd1 : derivative (legendre n) =
      C (-1 / 2 : ℝ) * (derivative ((shiftedLegendre n).map (algebraMap ℤ ℝ))).comp q := by
    rw [legendre_def, derivative_comp, hq]
  have hd2 : derivative^[2] (legendre n) =
      C (1 / 4 : ℝ) * (derivative^[2] ((shiftedLegendre n).map (algebraMap ℤ ℝ))).comp q := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hd1, derivative_C_mul, derivative_comp,
      hq, Function.iterate_succ_apply', Function.iterate_one, ← mul_assoc, ← C_mul]
    congr 2; norm_num
  apply Polynomial.funext; intro t
  have hqt : q.eval t = (1 - t) / 2 := by
    simp only [q, eval_mul, eval_C, eval_sub, eval_one, eval_X]; ring
  have heval1 : aeval ((1 - t) / 2) (derivative (shiftedLegendre n)) =
      -2 * (derivative (legendre n)).eval t := by
    have h := congr_arg (eval t) hd1
    rw [eval_mul, eval_C, eval_comp, hqt, derivative_map, ← eval₂_eq_eval_map,
      ← aeval_def] at h; linarith [h]
  have heval2 : aeval ((1 - t) / 2) (derivative^[2] (shiftedLegendre n)) =
      4 * (derivative^[2] (legendre n)).eval t := by
    have h := congr_arg (eval t) hd2
    rw [eval_mul, eval_C, eval_comp, hqt, iterate_derivative_map, ← eval₂_eq_eval_map,
      ← aeval_def] at h; linarith [h]
  have hode := congr_arg (aeval ((1 - t) / 2)) (shiftedLegendre_ode n)
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_natCast, aeval_X,
    map_zero, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hode
  rw [(legendre_eval n t).symm, heval1, heval2] at hode
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_C, eval_X, eval_zero]
  linear_combination hode

private lemma iterate_derivative_sturm_ode {P : ℝ[X]} {c : ℝ}
    (hode : (1 - X ^ 2) * derivative^[2] P - C (2 : ℝ) * X * derivative P + C c * P = 0)
    (k : ℕ) :
    (1 - X ^ 2) * derivative^[k + 2] P - C (2 * ((k : ℝ) + 1)) * X * derivative^[k + 1] P +
      C (c - (k : ℝ) * (k + 1)) * derivative^[k] P = 0 := by
  induction k with
  | zero => simpa using hode
  | succ k ih =>
    have hd := congr_arg derivative ih
    have d1 : derivative ((1 - X ^ 2) * derivative^[k + 2] P) =
        -(C (2 : ℝ) * X) * derivative^[k + 2] P + (1 - X ^ 2) * derivative^[k + 3] P := by
      rw [derivative_mul, derivative_sub, derivative_one, derivative_X_sq, zero_sub,
        Function.iterate_succ_apply' derivative (k + 2)]
    have d2 : derivative (C (2 * ((k : ℝ) + 1)) * X * derivative^[k + 1] P) =
        C (2 * ((k : ℝ) + 1)) * derivative^[k + 1] P +
          C (2 * ((k : ℝ) + 1)) * X * derivative^[k + 2] P := by
      rw [derivative_mul, mul_assoc (C _), derivative_C_mul, derivative_X, mul_one, ← mul_assoc,
        Function.iterate_succ_apply' derivative (k + 1)]
    rw [derivative_add, derivative_sub, d1, d2, derivative_C_mul,
      ← Function.iterate_succ_apply' derivative k, derivative_zero] at hd
    rw [show C (2 * (((k + 1 : ℕ) : ℝ) + 1)) = C (2 * ((k : ℝ) + 1)) + C (2 : ℝ) by
        rw [← C_add]; congr 1; push_cast; ring,
      show C (c - ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) =
          C (c - (k : ℝ) * (k + 1)) - C (2 * ((k : ℝ) + 1)) by
        rw [← C_sub]; congr 1; push_cast; ring]
    linear_combination hd

/-- The $k$-th derivative Legendre ODE
$(1 - X^2) P_n^{(k+2)} - 2(k+1) X P_n^{(k+1)} + (n - k)(n + k + 1) P_n^{(k)} = 0$. -/
theorem iterate_derivative_legendre_ode (n k : ℕ) :
    (1 - X ^ 2) * derivative^[k + 2] (legendre n) -
      C (2 * ((k : ℝ) + 1)) * X * derivative^[k + 1] (legendre n) +
      C (((n : ℝ) - k) * (n + k + 1)) * derivative^[k] (legendre n) = 0 := by
  have h := iterate_derivative_sturm_ode (legendre_ode n) k
  rwa [show (n : ℝ) * (n + 1) - (k : ℝ) * (k + 1) = ((n : ℝ) - k) * (n + k + 1) by ring] at h

/-- Pointwise evaluation of the $k$-th derivative Legendre ODE at any `x : ℝ`. -/
theorem iterate_derivative_legendre_eval_ode (n k : ℕ) (x : ℝ) :
    (1 - x ^ 2) * (derivative^[k + 2] (legendre n)).eval x -
      2 * ((k : ℝ) + 1) * x * (derivative^[k + 1] (legendre n)).eval x +
      ((n : ℝ) - k) * (n + k + 1) * (derivative^[k] (legendre n)).eval x = 0 := by
  have h := congr_arg (eval x) (iterate_derivative_legendre_ode n k)
  simpa only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C, eval_zero] using h

end Polynomial

namespace Real

/-- Trigonometric identity $U_n(\cos \theta) \sin \theta = \sin((n + 1)\theta)$. -/
theorem chebyshevU_eval_cos_mul_sin (n : ℕ) (θ : ℝ) :
    (Polynomial.Chebyshev.U ℝ n).eval (Real.cos θ) * Real.sin θ =
      Real.sin ((n + 1 : ℕ) * θ) := by
  simpa only [Int.cast_natCast, Nat.cast_add, Nat.cast_one] using
    Polynomial.Chebyshev.U_real_cos θ (n : ℤ)

-- ## Associated Legendre functions

/-- Ferrers (unsigned) associated Legendre function $P_{n, \mathrm{uns}}^m(x)$, zero for
`|m| > n`. -/
def assocLegendreUnsigned (n : ℕ) (m : ℤ) (x : ℝ) : ℝ :=
  if m.natAbs ≤ n then
    (if 0 ≤ m then 1
      else ((n - m.natAbs).factorial : ℝ) / ((n + m.natAbs).factorial : ℝ)) *
      ((1 - x ^ 2) ^ ((m.natAbs : ℝ) / 2) *
        ((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre n)).eval x)
  else 0

/-- Condon–Shortley associated Legendre function $P_n^m(x)$ with phase $(-1)^m$ for
$0 \le m \le n$, extended by $P_n^{-k}(x) = (-1)^k \frac{(n - k)!}{(n + k)!} P_n^k(x)$ for
$-n \le m < 0$ and $0$ for $|m| > n$. -/
def assocLegendre (n : ℕ) (m : ℤ) (x : ℝ) : ℝ :=
  if m.natAbs ≤ n then
    (if 0 ≤ m then (-1 : ℝ) ^ m.natAbs
      else (-1 : ℝ) ^ m.natAbs *
        (((n - m.natAbs).factorial : ℝ) / ((n + m.natAbs).factorial : ℝ)) *
        (-1 : ℝ) ^ m.natAbs) *
      ((1 - x ^ 2) ^ ((m.natAbs : ℝ) / 2) *
        ((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre n)).eval x)
  else 0

/-- Definitional unfolding of `Real.assocLegendreUnsigned`. -/
lemma assocLegendreUnsigned_def (n : ℕ) (m : ℤ) (x : ℝ) :
    assocLegendreUnsigned n m x = if m.natAbs ≤ n then
      (if 0 ≤ m then 1
        else ((n - m.natAbs).factorial : ℝ) / ((n + m.natAbs).factorial : ℝ)) *
        ((1 - x ^ 2) ^ ((m.natAbs : ℝ) / 2) *
          ((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre n)).eval x)
    else 0 := rfl

/-- Definitional unfolding of `Real.assocLegendre`. -/
lemma assocLegendre_def (n : ℕ) (m : ℤ) (x : ℝ) :
    assocLegendre n m x = if m.natAbs ≤ n then
      (if 0 ≤ m then (-1 : ℝ) ^ m.natAbs
        else (-1 : ℝ) ^ m.natAbs *
          (((n - m.natAbs).factorial : ℝ) / ((n + m.natAbs).factorial : ℝ)) *
          (-1 : ℝ) ^ m.natAbs) *
        ((1 - x ^ 2) ^ ((m.natAbs : ℝ) / 2) *
          ((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre n)).eval x)
    else 0 := rfl

/-- For `0 ≤ m`, `Real.assocLegendre` differs from `Real.assocLegendreUnsigned` by
`(-1) ^ m.toNat`. -/
theorem assocLegendre_eq_neg_one_pow_mul_unsigned (n : ℕ) {m : ℤ} (hm : 0 ≤ m) (x : ℝ) :
    assocLegendre n m x = (-1 : ℝ) ^ m.toNat * assocLegendreUnsigned n m x := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  rw [assocLegendre_def, assocLegendreUnsigned_def]
  split_ifs with hk <;> simp [Int.toNat_natCast, Int.natAbs_natCast]

/-- For `m ≤ 0`, `Real.assocLegendre` and `Real.assocLegendreUnsigned` coincide. -/
theorem assocLegendre_eq_unsigned_of_nonpos (n : ℕ) {m : ℤ} (hm : m ≤ 0) (x : ℝ) :
    assocLegendre n m x = assocLegendreUnsigned n m x := by
  rw [assocLegendre_def, assocLegendreUnsigned_def]
  split_ifs with hk hm0
  · obtain rfl : m = 0 := le_antisymm hm hm0; simp
  · have h1 : (-1 : ℝ) ^ m.natAbs * (-1 : ℝ) ^ m.natAbs = 1 := by rw [← mul_pow]; norm_num
    linear_combination (((n - m.natAbs).factorial : ℝ) / ((n + m.natAbs).factorial : ℝ)) *
      ((1 - x ^ 2) ^ ((m.natAbs : ℝ) / 2) *
        ((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre n)).eval x) * h1
  · rfl

/-- Vanishing of `Real.assocLegendreUnsigned` for `m < -(n : ℤ)`. -/
@[simp, grind =] theorem assocLegendreUnsigned_eq_zero_of_lt {n : ℕ} {m : ℤ}
    (hm : m < -(n : ℤ)) (x : ℝ) : assocLegendreUnsigned n m x = 0 := by
  simp only [assocLegendreUnsigned_def, show ¬m.natAbs ≤ n by omega, ↓reduceIte]

/-- Vanishing of `Real.assocLegendreUnsigned` for `(n : ℤ) < m`. -/
@[simp, grind =] theorem assocLegendreUnsigned_eq_zero_of_gt {n : ℕ} {m : ℤ}
    (hm : (n : ℤ) < m) (x : ℝ) : assocLegendreUnsigned n m x = 0 := by
  simp only [assocLegendreUnsigned_def, show ¬m.natAbs ≤ n by omega, ↓reduceIte]

/-- Vanishing of `Real.assocLegendre` for `m < -(n : ℤ)`. -/
@[simp, grind =] theorem assocLegendre_eq_zero_of_lt {n : ℕ} {m : ℤ}
    (hm : m < -(n : ℤ)) (x : ℝ) : assocLegendre n m x = 0 := by
  simp only [assocLegendre_def, show ¬m.natAbs ≤ n by omega, ↓reduceIte]

/-- Vanishing of `Real.assocLegendre` for `(n : ℤ) < m`. -/
@[simp, grind =] theorem assocLegendre_eq_zero_of_gt {n : ℕ} {m : ℤ}
    (hm : (n : ℤ) < m) (x : ℝ) : assocLegendre n m x = 0 := by
  simp only [assocLegendre_def, show ¬m.natAbs ≤ n by omega, ↓reduceIte]

private lemma eval_iterDeriv_legendre_eq_zero {n k : ℕ} (hk : n < k) (x : ℝ) :
    ((Polynomial.derivative^[k]) (Polynomial.legendre n)).eval x = 0 := by
  rw [Polynomial.iterate_derivative_eq_zero (by rwa [Polynomial.natDegree_legendre]),
    Polynomial.eval_zero]

/-- Unconditional formula for `Real.assocLegendreUnsigned` at nonnegative order `k : ℕ`. -/
theorem assocLegendreUnsigned_natCast (n k : ℕ) (x : ℝ) :
    assocLegendreUnsigned n (k : ℤ) x = (1 - x ^ 2) ^ ((k : ℝ) / 2) *
      ((Polynomial.derivative^[k]) (Polynomial.legendre n)).eval x := by
  rw [assocLegendreUnsigned_def]; split_ifs with hk h0
  · simp [Int.natAbs_natCast]
  · exfalso; exact h0 (Int.natCast_nonneg k)
  · rw [eval_iterDeriv_legendre_eq_zero (lt_of_not_ge (by simpa [Int.natAbs_natCast] using hk)),
      mul_zero]

/-- Unconditional formula for `Real.assocLegendre` at nonnegative order `k : ℕ`. -/
theorem assocLegendre_natCast (n k : ℕ) (x : ℝ) :
    assocLegendre n (k : ℤ) x = (-1 : ℝ) ^ k * (1 - x ^ 2) ^ ((k : ℝ) / 2) *
      ((Polynomial.derivative^[k]) (Polynomial.legendre n)).eval x := by
  rw [assocLegendre_eq_neg_one_pow_mul_unsigned n (Int.natCast_nonneg k),
    Int.toNat_natCast, assocLegendreUnsigned_natCast]; ring

/-- Unconditional formula for `Real.assocLegendreUnsigned` at nonpositive order `-(k : ℤ)`. -/
theorem assocLegendreUnsigned_neg_natCast (n k : ℕ) (x : ℝ) :
    assocLegendreUnsigned n (-(k : ℤ)) x =
      (((n - k).factorial : ℝ) / ((n + k).factorial : ℝ)) * (1 - x ^ 2) ^ ((k : ℝ) / 2) *
        ((Polynomial.derivative^[k]) (Polynomial.legendre n)).eval x := by
  rw [assocLegendreUnsigned_def]; split_ifs with hk h0
  · obtain rfl : k = 0 := by omega
    simp [Nat.factorial_ne_zero]
  · simp only [Int.natAbs_neg, Int.natAbs_natCast]; ring
  · rw [eval_iterDeriv_legendre_eq_zero
      (lt_of_not_ge (by simpa [Int.natAbs_neg, Int.natAbs_natCast] using hk)), mul_zero]

/-- Unconditional formula for `Real.assocLegendre` at nonpositive order `-(k : ℤ)`. -/
theorem assocLegendre_neg_natCast (n k : ℕ) (x : ℝ) :
    assocLegendre n (-(k : ℤ)) x =
      (((n - k).factorial : ℝ) / ((n + k).factorial : ℝ)) * (1 - x ^ 2) ^ ((k : ℝ) / 2) *
        ((Polynomial.derivative^[k]) (Polynomial.legendre n)).eval x := by
  rw [assocLegendre_eq_unsigned_of_nonpos n (by omega), assocLegendreUnsigned_neg_natCast]

/-- Order-$0$ associated Legendre function equals the Legendre polynomial. -/
@[simp, grind =] theorem assocLegendre_zero_right (n : ℕ) (x : ℝ) :
    assocLegendre n 0 x = (Polynomial.legendre n).eval x := by
  simpa using assocLegendre_natCast n 0 x

/-- Order-$0$ unsigned associated Legendre function equals the Legendre polynomial. -/
@[simp, grind =] theorem assocLegendreUnsigned_zero_right (n : ℕ) (x : ℝ) :
    assocLegendreUnsigned n 0 x = (Polynomial.legendre n).eval x := by
  simpa using assocLegendreUnsigned_natCast n 0 x

/-- Negative-order symmetry $P_n^{-k}(x) = (-1)^k \frac{(n - k)!}{(n + k)!} P_n^k(x)$. -/
theorem assocLegendre_neg_order (n k : ℕ) (x : ℝ) :
    assocLegendre n (-(k : ℤ)) x =
      (-1 : ℝ) ^ k * (((n - k).factorial : ℝ) / ((n + k).factorial : ℝ)) *
        assocLegendre n (k : ℤ) x := by
  rw [assocLegendre_neg_natCast, assocLegendre_natCast]
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  linear_combination (((n - k).factorial : ℝ) / ((n + k).factorial : ℝ)) *
    (1 - x ^ 2) ^ ((k : ℝ) / 2) *
    ((Polynomial.derivative^[k]) (Polynomial.legendre n)).eval x * hsq.symm

/-- Negative-order symmetry of `Real.assocLegendreUnsigned`. -/
theorem assocLegendreUnsigned_neg_order (n k : ℕ) (x : ℝ) :
    assocLegendreUnsigned n (-(k : ℤ)) x =
      (((n - k).factorial : ℝ) / ((n + k).factorial : ℝ)) *
        assocLegendreUnsigned n (k : ℤ) x := by
  rw [assocLegendreUnsigned_neg_natCast, assocLegendreUnsigned_natCast]; ring

private lemma iterate_derivative_legendre_eval_neg (n k : ℕ) (x : ℝ) :
    ((Polynomial.derivative^[k]) (Polynomial.legendre n)).eval (-x) =
      (-1 : ℝ) ^ (n + k) * ((Polynomial.derivative^[k]) (Polynomial.legendre n)).eval x := by
  simpa [Polynomial.eval_comp] using
    congr_arg (Polynomial.eval x) (Polynomial.iterate_derivative_legendre_comp_neg n k)

/-- Reflection parity $P_{n,\mathrm{uns}}^m(-x) = (-1)^{n + |m|} P_{n,\mathrm{uns}}^m(x)$. -/
theorem assocLegendreUnsigned_neg (n : ℕ) (m : ℤ) (x : ℝ) :
    assocLegendreUnsigned n m (-x) =
      (-1 : ℝ) ^ (n + m.natAbs) * assocLegendreUnsigned n m x := by
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    simp only [Int.natAbs_natCast, assocLegendreUnsigned_natCast, neg_sq,
      iterate_derivative_legendre_eval_neg]; ring
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
    simp only [Int.natAbs_neg, Int.natAbs_natCast, assocLegendreUnsigned_neg_natCast,
      neg_sq, iterate_derivative_legendre_eval_neg]; ring

/-- Reflection parity of `Real.assocLegendre`: $P_n^m(-x) = (-1)^{n + |m|} P_n^m(x)$. -/
theorem assocLegendre_neg (n : ℕ) (m : ℤ) (x : ℝ) :
    assocLegendre n m (-x) = (-1 : ℝ) ^ (n + m.natAbs) * assocLegendre n m x := by
  rcases le_or_gt 0 m with hm | hm
  · simp only [assocLegendre_eq_neg_one_pow_mul_unsigned n hm, assocLegendreUnsigned_neg]; ring
  · simp only [assocLegendre_eq_unsigned_of_nonpos n hm.le, assocLegendreUnsigned_neg]

-- ## Low-degree closed forms

/-- Closed form $P_0^0(x) = 1$. -/
@[grind =] theorem assocLegendre_zero_zero (x : ℝ) : assocLegendre 0 0 x = 1 := by simp

/-- Closed form $P_1^0(x) = x$. -/
@[grind =] theorem assocLegendre_one_zero (x : ℝ) : assocLegendre 1 0 x = x := by simp

/-- Closed form $P_1^1(x) = -(1 - x^2)^{1/2}$. -/
theorem assocLegendre_one_one (x : ℝ) : assocLegendre 1 1 x = -(1 - x ^ 2) ^ (1 / 2 : ℝ) := by
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, assocLegendre_natCast]
  simp only [pow_one, Nat.cast_one, Function.iterate_one, Polynomial.legendre_one,
    Polynomial.derivative_X, Polynomial.eval_one, mul_one, neg_one_mul]

/-- Closed form $P_1^{-1}(x) = \frac{1}{2}(1 - x^2)^{1/2}$. -/
theorem assocLegendre_one_neg_one (x : ℝ) :
    assocLegendre 1 (-1) x = (1 / 2 : ℝ) * (1 - x ^ 2) ^ (1 / 2 : ℝ) := by
  rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) by rfl, assocLegendre_neg_order, Nat.cast_one,
    assocLegendre_one_one]; norm_num

/-- Closed form $P_2^0(x) = (3x^2 - 1) / 2$. -/
theorem assocLegendre_two_zero (x : ℝ) : assocLegendre 2 0 x = (3 * x ^ 2 - 1) / 2 := by
  rw [assocLegendre_zero_right, Polynomial.legendre_two]; simp; ring

/-- Closed form $P_2^1(x) = -3x (1 - x^2)^{1/2}$. -/
theorem assocLegendre_two_one (x : ℝ) :
    assocLegendre 2 1 x = -3 * x * (1 - x ^ 2) ^ (1 / 2 : ℝ) := by
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, assocLegendre_natCast]
  simp only [pow_one, Nat.cast_one, Function.iterate_one, Polynomial.legendre_two,
    Polynomial.derivative_sub, Polynomial.derivative_C_mul, Polynomial.derivative_X_sq,
    Polynomial.derivative_C, sub_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- Closed form $P_2^2(x) = 3(1 - x^2)$. -/
theorem assocLegendre_two_two (x : ℝ) : assocLegendre 2 2 x = 3 * (1 - x ^ 2) := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, assocLegendre_natCast,
    show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, rpow_one, Function.iterate_succ_apply',
    Function.iterate_one, Polynomial.legendre_two]
  simp only [even_two, Even.neg_pow, one_pow, one_mul, Polynomial.derivative_sub,
    Polynomial.derivative_C_mul, Polynomial.derivative_X_sq, Polynomial.derivative_C, sub_zero,
    Polynomial.derivative_X, Polynomial.eval_mul, Polynomial.eval_C, mul_one]; ring

/-- Closed form $P_{1,\mathrm{uns}}^1(x) = (1 - x^2)^{1/2}$. -/
theorem assocLegendreUnsigned_one_one (x : ℝ) :
    assocLegendreUnsigned 1 1 x = (1 - x ^ 2) ^ (1 / 2 : ℝ) := by
  have h := assocLegendre_eq_neg_one_pow_mul_unsigned 1 (show (0 : ℤ) ≤ 1 by norm_num) x
  rw [assocLegendre_one_one] at h; norm_num at h; linarith

-- ## Polar evaluation and raising derivative ladder identities

private lemma one_sub_cos_sq_rpow_half_eq_sin_pow (k : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 π) :
    (1 - Real.cos θ ^ 2) ^ ((k : ℝ) / 2) = Real.sin θ ^ k := by
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
  rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
    ← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul hsin,
    show ((2 : ℕ) : ℝ) * ((k : ℝ) / 2) = (k : ℝ) by ring, Real.rpow_natCast]

private lemma assocLegendreUnsigned_natCast_cos (n k : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 π) :
    assocLegendreUnsigned n (k : ℤ) (Real.cos θ) = Real.sin θ ^ k *
      ((Polynomial.derivative^[k]) (Polynomial.legendre n)).eval (Real.cos θ) := by
  rw [assocLegendreUnsigned_natCast, one_sub_cos_sq_rpow_half_eq_sin_pow k hθ]

private lemma assocLegendre_natCast_cos (n k : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 π) :
    assocLegendre n (k : ℤ) (Real.cos θ) = (-1 : ℝ) ^ k * Real.sin θ ^ k *
      ((Polynomial.derivative^[k]) (Polynomial.legendre n)).eval (Real.cos θ) := by
  rw [assocLegendre_natCast, one_sub_cos_sq_rpow_half_eq_sin_pow k hθ]

private lemma assocLegendre_neg_natCast_cos (n k : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 π) :
    assocLegendre n (-(k : ℤ)) (Real.cos θ) =
      (((n - k).factorial : ℝ) / ((n + k).factorial : ℝ)) * Real.sin θ ^ k *
        ((Polynomial.derivative^[k]) (Polynomial.legendre n)).eval (Real.cos θ) := by
  rw [assocLegendre_neg_natCast, one_sub_cos_sq_rpow_half_eq_sin_pow k hθ]

/-- Polar-angle evaluation of `Real.assocLegendreUnsigned` on `θ ∈ Set.Icc 0 π`. -/
theorem assocLegendreUnsigned_cos (n : ℕ) (m : ℤ) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 π) :
    assocLegendreUnsigned n m (Real.cos θ) =
      (if 0 ≤ m then (1 : ℝ)
        else ((n - m.natAbs).factorial : ℝ) / ((n + m.natAbs).factorial : ℝ)) *
        Real.sin θ ^ m.natAbs *
        ((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre n)).eval (Real.cos θ) := by
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    simpa [Int.natAbs_natCast] using assocLegendreUnsigned_natCast_cos n k hθ
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
    simp only [not_le_of_gt hm, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
    rw [← assocLegendre_eq_unsigned_of_nonpos n (by omega), assocLegendre_neg_natCast_cos n k hθ]

/-- Polar-angle evaluation of `Real.assocLegendre` on `θ ∈ Set.Icc 0 π`. -/
theorem assocLegendre_cos (n : ℕ) (m : ℤ) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 π) :
    assocLegendre n m (Real.cos θ) =
      (if 0 ≤ m then (-1 : ℝ) ^ m.natAbs
        else ((n - m.natAbs).factorial : ℝ) / ((n + m.natAbs).factorial : ℝ)) *
        Real.sin θ ^ m.natAbs *
        ((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre n)).eval (Real.cos θ) := by
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    simpa [Int.natAbs_natCast] using assocLegendre_natCast_cos n k hθ
  · rw [assocLegendre_eq_unsigned_of_nonpos n hm.le, assocLegendreUnsigned_cos n m hθ]
    simp only [not_le_of_gt hm, ↓reduceIte]

private lemma hasDerivAt_sin_pow_mul_iterDeriv_legendre_cos (n k : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 π) :
    HasDerivAt (fun t ↦ Real.sin t ^ k *
        ((Polynomial.derivative^[k]) (Polynomial.legendre n)).eval (Real.cos t))
      ((k : ℝ) * (Real.cos θ / Real.sin θ) * (Real.sin θ ^ k *
          ((Polynomial.derivative^[k]) (Polynomial.legendre n)).eval (Real.cos θ)) -
        Real.sin θ ^ (k + 1) *
          ((Polynomial.derivative^[k + 1]) (Polynomial.legendre n)).eval (Real.cos θ)) θ := by
  have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_mem_Ioo hθ).ne'
  have h1 : HasDerivAt (fun t ↦ Real.sin t ^ k)
      ((k : ℝ) * Real.sin θ ^ (k - 1) * Real.cos θ) θ :=
    (hasDerivAt_pow k (Real.sin θ)).comp θ (Real.hasDerivAt_sin θ)
  have h2 : HasDerivAt
      (fun t ↦ ((Polynomial.derivative^[k]) (Polynomial.legendre n)).eval (Real.cos t))
      (((Polynomial.derivative^[k + 1]) (Polynomial.legendre n)).eval (Real.cos θ) *
        (-Real.sin θ)) θ := by
    have hp := ((Polynomial.derivative^[k]) (Polynomial.legendre n)).hasDerivAt (Real.cos θ)
    rw [← Function.iterate_succ_apply' Polynomial.derivative k] at hp
    exact hp.comp θ (Real.hasDerivAt_cos θ)
  refine (h1.mul h2).congr_deriv ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [pow_succ]; ring
  · have hpow : Real.sin θ * Real.sin θ ^ (k - 1) = Real.sin θ ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    rw [pow_succ (Real.sin θ) k]; field_simp [hsin_ne]
    linear_combination (k : ℝ) * Real.cos θ *
      ((Polynomial.derivative^[k]) (Polynomial.legendre n)).eval (Real.cos θ) * hpow

private lemma hasDerivAt_assocLegendre_natCast_cos (n k : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 π) :
    HasDerivAt (fun t ↦ assocLegendre n (k : ℤ) (Real.cos t))
      ((k : ℝ) * (Real.cos θ / Real.sin θ) * assocLegendre n (k : ℤ) (Real.cos θ) +
        assocLegendre n ((k : ℤ) + 1) (Real.cos θ)) θ := by
  have hnhds : (fun t ↦ assocLegendre n (k : ℤ) (Real.cos t)) =ᶠ[𝓝 θ]
      fun t ↦ (-1 : ℝ) ^ k * (Real.sin t ^ k *
        ((Polynomial.derivative^[k]) (Polynomial.legendre n)).eval (Real.cos t)) := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
    rw [assocLegendre_natCast_cos n k (Set.Ioo_subset_Icc_self ht), mul_assoc]
  refine (((hasDerivAt_sin_pow_mul_iterDeriv_legendre_cos n k hθ).const_mul
    ((-1 : ℝ) ^ k)).congr_of_eventuallyEq hnhds).congr_deriv ?_
  rw [assocLegendre_natCast_cos n k (Set.Ioo_subset_Icc_self hθ),
    show ((k : ℤ) + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
    assocLegendre_natCast_cos n (k + 1) (Set.Ioo_subset_Icc_self hθ), pow_succ (-1 : ℝ) k]; ring

private lemma hasDerivAt_assocLegendre_neg_succ_cos {n r : ℕ} (hr : r < n) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 π) :
    HasDerivAt (fun t ↦ assocLegendre n (-((r + 1 : ℕ) : ℤ)) (Real.cos t))
      ((-((r + 1 : ℕ) : ℤ) : ℤ) * (Real.cos θ / Real.sin θ) *
          assocLegendre n (-((r + 1 : ℕ) : ℤ)) (Real.cos θ) +
        assocLegendre n (-((r + 1 : ℕ) : ℤ) + 1) (Real.cos θ)) θ := by
  have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_mem_Ioo hθ).ne'
  set c : ℝ := ((n - (r + 1)).factorial : ℝ) / ((n + (r + 1)).factorial : ℝ) with hc_def
  have hnhds : (fun t ↦ assocLegendre n (-((r + 1 : ℕ) : ℤ)) (Real.cos t)) =ᶠ[𝓝 θ]
      fun t ↦ c * (Real.sin t ^ (r + 1) *
        ((Polynomial.derivative^[r + 1]) (Polynomial.legendre n)).eval (Real.cos t)) := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
    rw [assocLegendre_neg_natCast_cos n (r + 1) (Set.Ioo_subset_Icc_self ht), mul_assoc, ← hc_def]
  refine (((hasDerivAt_sin_pow_mul_iterDeriv_legendre_cos n (r + 1) hθ).const_mul
    c).congr_of_eventuallyEq hnhds).congr_deriv ?_
  rw [show (-((r + 1 : ℕ) : ℤ) + 1 : ℤ) = -(r : ℤ) by omega,
    assocLegendre_neg_natCast_cos n (r + 1) (Set.Ioo_subset_Icc_self hθ),
    assocLegendre_neg_natCast_cos n r (Set.Ioo_subset_Icc_self hθ), ← hc_def]
  have hfac : ((n - r).factorial : ℝ) / ((n + r).factorial : ℝ) =
      ((n : ℝ) - r) * ((n : ℝ) + r + 1) * c := by
    rw [hc_def, show n - r = (n - (r + 1)) + 1 by omega,
      show n + (r + 1) = (n + r) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast [Nat.succ_le_of_lt hr]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + r))]; ring
  have hode := Polynomial.iterate_derivative_legendre_eval_ode n r (Real.cos θ)
  rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]] at hode
  set d0 := ((Polynomial.derivative^[r]) (Polynomial.legendre n)).eval (Real.cos θ)
  set d1 := ((Polynomial.derivative^[r + 1]) (Polynomial.legendre n)).eval (Real.cos θ)
  set d2 := ((Polynomial.derivative^[r + 2]) (Polynomial.legendre n)).eval (Real.cos θ)
  have halg : ((r + 1 : ℕ) : ℝ) * (Real.cos θ / Real.sin θ) * (Real.sin θ ^ (r + 1) * d1) -
        Real.sin θ ^ (r + 1 + 1) * d2 =
      (-((r + 1 : ℕ) : ℝ)) * (Real.cos θ / Real.sin θ) * (Real.sin θ ^ (r + 1) * d1) +
        ((n : ℝ) - r) * ((n : ℝ) + r + 1) * (Real.sin θ ^ r * d0) := by
    rw [show r + 1 + 1 = r + 2 by ring, pow_succ (Real.sin θ) r, pow_add (Real.sin θ) r 2]
    field_simp [hsin_ne]; push_cast; linear_combination -hode
  rw [hfac, show ((-((r + 1 : ℕ) : ℤ) : ℤ) : ℝ) = -((r + 1 : ℕ) : ℝ) by push_cast; rfl]
  linear_combination c * halg

/-- Polar-angle raising derivative identity for `Real.assocLegendre` on `θ ∈ Set.Ioo 0 π` when
`-(n : ℤ) ≤ m`. -/
theorem hasDerivAt_assocLegendre_cos {n : ℕ} {m : ℤ} (hm : -(n : ℤ) ≤ m) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 π) :
    HasDerivAt (fun t ↦ assocLegendre n m (Real.cos t))
      (m * (Real.cos θ / Real.sin θ) * assocLegendre n m (Real.cos θ) +
        assocLegendre n (m + 1) (Real.cos θ)) θ := by
  rcases le_or_gt 0 m with hm0 | hm0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
    simpa using hasDerivAt_assocLegendre_natCast_cos n k hθ
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = -((r + 1 : ℕ) : ℤ) := ⟨(-m).toNat - 1, by omega⟩
    exact hasDerivAt_assocLegendre_neg_succ_cos (by omega) hθ

/-- Polar-angle `deriv` raising ladder for `Real.assocLegendre` on `θ ∈ Set.Ioo 0 π`. -/
theorem deriv_assocLegendre_cos {n : ℕ} {m : ℤ} (hm : -(n : ℤ) ≤ m) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 π) :
    deriv (fun t ↦ assocLegendre n m (Real.cos t)) θ =
      m * (Real.cos θ / Real.sin θ) * assocLegendre n m (Real.cos θ) +
        assocLegendre n (m + 1) (Real.cos θ) := (hasDerivAt_assocLegendre_cos hm hθ).deriv

/-- Top-order (`m = n`) polar-angle derivative identity for `Real.assocLegendre` on `(0, π)`. -/
theorem hasDerivAt_assocLegendre_cos_self (n : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    HasDerivAt (fun t ↦ assocLegendre n (n : ℤ) (Real.cos t))
      ((n : ℝ) * (Real.cos θ / Real.sin θ) * assocLegendre n (n : ℤ) (Real.cos θ)) θ := by
  simpa [assocLegendre_eq_zero_of_gt (n := n) (m := (n : ℤ) + 1) (by omega)] using
    hasDerivAt_assocLegendre_cos (n := n) (m := (n : ℤ)) (by omega) hθ

/-- Top-order (`m = n`) polar-angle `deriv` identity for `Real.assocLegendre` on `(0, π)`. -/
theorem deriv_assocLegendre_cos_self (n : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    deriv (fun t ↦ assocLegendre n (n : ℤ) (Real.cos t)) θ =
      (n : ℝ) * (Real.cos θ / Real.sin θ) * assocLegendre n (n : ℤ) (Real.cos θ) :=
  (hasDerivAt_assocLegendre_cos_self n hθ).deriv

/-- Polar-angle raising derivative identity for `Real.assocLegendreUnsigned` on `(0, π)`. -/
theorem hasDerivAt_assocLegendreUnsigned_cos {n : ℕ} {m : ℤ} (hm : 0 ≤ m) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 π) :
    HasDerivAt (fun t ↦ assocLegendreUnsigned n m (Real.cos t))
      (m * (Real.cos θ / Real.sin θ) * assocLegendreUnsigned n m (Real.cos θ) -
        assocLegendreUnsigned n (m + 1) (Real.cos θ)) θ := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  have hnhds : (fun t ↦ assocLegendreUnsigned n (k : ℤ) (Real.cos t)) =ᶠ[𝓝 θ]
      fun t ↦ Real.sin t ^ k *
        ((Polynomial.derivative^[k]) (Polynomial.legendre n)).eval (Real.cos t) := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
    exact assocLegendreUnsigned_natCast_cos n k (Set.Ioo_subset_Icc_self ht)
  refine ((hasDerivAt_sin_pow_mul_iterDeriv_legendre_cos n k hθ).congr_of_eventuallyEq
    hnhds).congr_deriv ?_
  rw [assocLegendreUnsigned_natCast_cos n k (Set.Ioo_subset_Icc_self hθ),
    show ((k : ℤ) + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
    assocLegendreUnsigned_natCast_cos n (k + 1) (Set.Ioo_subset_Icc_self hθ)]; simp

/-- Polar-angle `deriv` raising ladder for `Real.assocLegendreUnsigned` (`0 ≤ m`). -/
theorem deriv_assocLegendreUnsigned_cos {n : ℕ} {m : ℤ} (hm : 0 ≤ m) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 π) :
    deriv (fun t ↦ assocLegendreUnsigned n m (Real.cos t)) θ =
      m * (Real.cos θ / Real.sin θ) * assocLegendreUnsigned n m (Real.cos θ) -
        assocLegendreUnsigned n (m + 1) (Real.cos θ) :=
  (hasDerivAt_assocLegendreUnsigned_cos hm hθ).deriv

-- ## Witnesses

/-- Equator evaluation witness: $P_1^1(\cos(\pi/2)) = -1$. -/
theorem assocLegendre_one_one_cos_pi_div_two : assocLegendre 1 1 (Real.cos (π / 2)) = -1 := by
  rw [assocLegendre_one_one, Real.cos_pi_div_two]; norm_num

/-- Nonvanishing witness: $P_1^1(\cos(\pi/2)) \neq 0$. -/
theorem assocLegendre_one_one_cos_pi_div_two_ne_zero :
    assocLegendre 1 1 (Real.cos (π / 2)) ≠ 0 := by
  rw [assocLegendre_one_one_cos_pi_div_two]; norm_num

/-- Phase-separation witness: $P_1^1(\cos(\pi/2)) \neq P_{1,\mathrm{uns}}^1(\cos(\pi/2))$. -/
theorem assocLegendre_one_one_ne_assocLegendreUnsigned_one_one :
    assocLegendre 1 1 (Real.cos (π / 2)) ≠ assocLegendreUnsigned 1 1 (Real.cos (π / 2)) := by
  rw [assocLegendre_one_one_cos_pi_div_two, assocLegendreUnsigned_one_one, Real.cos_pi_div_two]
  norm_num

/-- Negative-order nonvanishing witness: $P_1^{-1}(\cos(\pi/2)) = 1 / 2$. -/
theorem assocLegendre_one_neg_one_cos_pi_div_two :
    assocLegendre 1 (-1) (Real.cos (π / 2)) = 1 / 2 := by
  rw [assocLegendre_one_neg_one, Real.cos_pi_div_two]; norm_num

/-- Sharpness witness for `-(n : ℤ) ≤ m` in `Real.hasDerivAt_assocLegendre_cos` at $(1, -2)$. -/
theorem deriv_assocLegendre_one_neg_two_cos_ne_ladder :
    deriv (fun t ↦ assocLegendre 1 (-2) (Real.cos t)) (π / 2) ≠
      ((-2 : ℤ) : ℝ) * (Real.cos (π / 2) / Real.sin (π / 2)) *
          assocLegendre 1 (-2) (Real.cos (π / 2)) +
        assocLegendre 1 (-1) (Real.cos (π / 2)) := by
  have hfun : (fun t ↦ assocLegendre 1 (-2) (Real.cos t)) = fun _ ↦ 0 := by
    ext t; exact assocLegendre_eq_zero_of_lt (by norm_num) (Real.cos t)
  rw [hfun, deriv_const', assocLegendre_eq_zero_of_lt (by norm_num),
    assocLegendre_one_neg_one_cos_pi_div_two]; norm_num

end Real
