module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Reversed Degree-2 Frobenius Characteristic Polynomials and Adams Power-Sum Traces

In the study of two-dimensional $\ell$-adic and residual Galois representations attached to
elliptic curves and modular forms, the local Euler factor at an unramified place is governed by
the reversed degree-$2$ characteristic polynomial $P_{a,d}(T) = 1 - a T + d T^2$ in the trace
parameter $a$ and determinant parameter $d$. Symmetric power $L$-functions and tensor-product
motives further depend on the Adams power-sum traces $\psi^2(a, d) = a^2 - 2 d$ and
$\psi^3(a, d) = a^3 - 3 a d$.

This module defines `FrobeniusCharPoly.frobCharPolyEval`, `FrobeniusCharPoly.adamsTraceTwo`, and
`FrobeniusCharPoly.adamsTraceThree` over arbitrary rings, establishes their evaluation,
sign-symmetry, ring-homomorphism functoriality, Newton recurrence, and bridge to
`Matrix.charpolyRev` for $2 \times 2$ matrices, proves the Vieta eigenvalue factorizations and
degree-$2$ Brauer–Nesbitt determination from $\psi^1$ and $\psi^2$ when $2$ is left-regular, and
derives character-twisting and contragredient dual identities together with explicit witnesses on
$\mathbb{Z}$.

## Main declarations

- `FrobeniusCharPoly.frobCharPolyEval`: evaluation $P_{a,d}(T) = 1 - a T + d T^2$ of the reversed
  degree-$2$ Frobenius characteristic polynomial over a ring, with
  `FrobeniusCharPoly.frobCharPolyEval_def` and `FrobeniusCharPoly.frobCharPolyEval_apply`.
- `FrobeniusCharPoly.adamsTraceTwo`: second Adams power-sum trace $\psi^2(a, d) = a^2 - 2 d$, with
  `FrobeniusCharPoly.adamsTraceTwo_def` and `FrobeniusCharPoly.adamsTraceTwo_apply`.
- `FrobeniusCharPoly.adamsTraceThree`: third Adams power-sum trace $\psi^3(a, d) = a^3 - 3 a d$,
  with `FrobeniusCharPoly.adamsTraceThree_def` and `FrobeniusCharPoly.adamsTraceThree_apply`.
- `FrobeniusCharPoly.adamsTraceThree_eq_mul_adamsTraceTwo_sub`: Newton recurrence
  $\psi^3(a, d) = a \cdot \psi^2(a, d) - a d$ over a commutative ring.
- `FrobeniusCharPoly.eval_charpolyRev_fin_two`: identification of `(A.charpolyRev).eval T` with
  `FrobeniusCharPoly.frobCharPolyEval A.trace A.det T` for any $2 \times 2$ matrix $A$ over a
  commutative ring, together with triangular and vanishing-off-diagonal-product factorizations
  `FrobeniusCharPoly.eval_charpolyRev_fin_two_of_mul_eq_zero`,
  `FrobeniusCharPoly.eval_charpolyRev_fin_two_of_upperTriangular`,
  `FrobeniusCharPoly.eval_charpolyRev_fin_two_of_lowerTriangular`,
  `FrobeniusCharPoly.eval_charpolyRev_fin_two_of_isUpperTriangular`, and
  `FrobeniusCharPoly.eval_charpolyRev_fin_two_of_isLowerTriangular`.
- `FrobeniusCharPoly.frobCharPolyEval_add_mul`, `FrobeniusCharPoly.adamsTraceTwo_add_mul`,
  `FrobeniusCharPoly.adamsTraceThree_add_mul`,
  `FrobeniusCharPoly.frobCharPolyEval_adamsTraceTwo_sq`:
  Vieta eigenvalue factorizations and Newton–Vieta power-sum identities.
- `FrobeniusCharPoly.two_mul_eq_sq_sub_adamsTraceTwo`,
  `FrobeniusCharPoly.two_mul_sub_eq_sq_sub_sub_adamsTraceTwo_sub`,
  `FrobeniusCharPoly.two_mul_frobCharPolyEval_sub`,
  `FrobeniusCharPoly.eq_of_isLeftRegular_two_of_adamsTraceTwo_eq`,
  `FrobeniusCharPoly.frobCharPolyEval_eq_of_isLeftRegular_two_of_adamsTraceTwo_eq`: degree-$2$
  Brauer–Nesbitt recovery of the determinant and reversed characteristic polynomial when $2$ is
  left-regular.
- `FrobeniusCharPoly.frobCharPolyEval_twist`, `FrobeniusCharPoly.adamsTraceTwo_twist`,
  `FrobeniusCharPoly.adamsTraceThree_twist`,
  `FrobeniusCharPoly.mul_sq_frobCharPolyEval_of_mul_eq_one`,
  `FrobeniusCharPoly.mul_sq_frobCharPolyEval_units_inv`,
  `FrobeniusCharPoly.mul_sq_adamsTraceTwo_units_inv`: character-twisting and contragredient dual
  relations.
-/

@[expose] public section

namespace FrobeniusCharPoly

section Ring

variable {R S : Type*} [Ring R] [Ring S]

/-- Evaluation of the reversed degree-$2$ Frobenius characteristic polynomial
$P_{a,d}(T) = 1 - a T + d T^2$ with trace parameter $a \in R$ and determinant parameter $d \in R$
at a variable $T \in R$. -/
def frobCharPolyEval (a d T : R) : R :=
  1 - a * T + d * T ^ 2

/-- Definitional expansion of `FrobeniusCharPoly.frobCharPolyEval` as a three-argument function. -/
lemma frobCharPolyEval_def :
    (frobCharPolyEval : R → R → R → R) = fun a d T ↦ 1 - a * T + d * T ^ 2 :=
  rfl

/-- Evaluating `FrobeniusCharPoly.frobCharPolyEval` at $(a, d, T)$ yields $1 - a T + d T^2$. -/
@[simp, grind =]
lemma frobCharPolyEval_apply (a d T : R) :
    frobCharPolyEval a d T = 1 - a * T + d * T ^ 2 :=
  rfl

/-- At $T = 0$, the reversed degree-$2$ Frobenius characteristic polynomial $1 - a T + d T^2$
evaluates to $1$. -/
lemma frobCharPolyEval_zero (a d : R) :
    frobCharPolyEval a d 0 = 1 := by
  simp

/-- At $T = 1$, the reversed degree-$2$ Frobenius characteristic polynomial evaluates to
$1 - a + d$. -/
lemma frobCharPolyEval_one (a d : R) :
    frobCharPolyEval a d 1 = 1 - a + d := by
  simp

/-- Replacing $T$ by $-T$ in `FrobeniusCharPoly.frobCharPolyEval` negates the trace parameter
$a$. -/
lemma frobCharPolyEval_neg (a d T : R) :
    frobCharPolyEval a d (-T) = frobCharPolyEval (-a) d T := by
  simp

/-- Compatibility of `FrobeniusCharPoly.frobCharPolyEval` with any ring homomorphism
$f : R \to+* S$. -/
lemma map_frobCharPolyEval (f : R →+* S) (a d T : R) :
    f (frobCharPolyEval a d T) = frobCharPolyEval (f a) (f d) (f T) := by
  simp only [frobCharPolyEval_apply, map_add, map_sub, map_one, map_mul, map_pow]

/-- The second Adams power-sum trace $\psi^2(a, d) = a^2 - 2 d$ over a ring $R$. -/
def adamsTraceTwo (a d : R) : R :=
  a ^ 2 - 2 * d

/-- Definitional expansion of `FrobeniusCharPoly.adamsTraceTwo` as a two-argument function. -/
lemma adamsTraceTwo_def :
    (adamsTraceTwo : R → R → R) = fun a d ↦ a ^ 2 - 2 * d :=
  rfl

/-- Evaluating `FrobeniusCharPoly.adamsTraceTwo` at $(a, d)$ yields $a^2 - 2 d$. -/
@[simp, grind =]
lemma adamsTraceTwo_apply (a d : R) :
    adamsTraceTwo a d = a ^ 2 - 2 * d :=
  rfl

/-- When the first trace parameter vanishes ($a = 0$), the second Adams trace equals $-2 d$. -/
lemma adamsTraceTwo_zero_left (d : R) :
    adamsTraceTwo 0 d = -2 * d := by
  simp

/-- When the determinant parameter vanishes ($d = 0$), the second Adams trace equals $a^2$. -/
lemma adamsTraceTwo_zero_right (a : R) :
    adamsTraceTwo a 0 = a ^ 2 := by
  simp

/-- The second Adams trace is invariant under negating the first trace parameter $a \mapsto -a$. -/
lemma adamsTraceTwo_neg_left (a d : R) :
    adamsTraceTwo (-a) d = adamsTraceTwo a d := by
  simp

/-- Compatibility of `FrobeniusCharPoly.adamsTraceTwo` with any ring homomorphism
$f : R \to+* S$. -/
lemma map_adamsTraceTwo (f : R →+* S) (a d : R) :
    f (adamsTraceTwo a d) = adamsTraceTwo (f a) (f d) := by
  simp only [adamsTraceTwo_apply, map_sub, map_pow, map_mul, map_ofNat]

/-- The third Adams power-sum trace $\psi^3(a, d) = a^3 - 3 a d$ over a ring $R$. -/
def adamsTraceThree (a d : R) : R :=
  a ^ 3 - 3 * a * d

/-- Definitional expansion of `FrobeniusCharPoly.adamsTraceThree` as a two-argument function. -/
lemma adamsTraceThree_def :
    (adamsTraceThree : R → R → R) = fun a d ↦ a ^ 3 - 3 * a * d :=
  rfl

/-- Evaluating `FrobeniusCharPoly.adamsTraceThree` at $(a, d)$ yields $a^3 - 3 a d$. -/
@[simp, grind =]
lemma adamsTraceThree_apply (a d : R) :
    adamsTraceThree a d = a ^ 3 - 3 * a * d :=
  rfl

/-- When the first trace parameter vanishes ($a = 0$), the third Adams trace vanishes. -/
lemma adamsTraceThree_zero_left (d : R) :
    adamsTraceThree (0 : R) d = 0 := by
  simp

/-- When the determinant parameter vanishes ($d = 0$), the third Adams trace equals $a^3$. -/
lemma adamsTraceThree_zero_right (a : R) :
    adamsTraceThree a 0 = a ^ 3 := by
  simp

/-- Negating the first trace parameter $a \mapsto -a$ negates the third Adams trace. -/
lemma adamsTraceThree_neg_left (a d : R) :
    adamsTraceThree (-a) d = -adamsTraceThree a d := by
  simp [pow_succ, sub_eq_add_neg, add_comm]

/-- Compatibility of `FrobeniusCharPoly.adamsTraceThree` with any ring homomorphism
$f : R \to+* S$. -/
lemma map_adamsTraceThree (f : R →+* S) (a d : R) :
    f (adamsTraceThree a d) = adamsTraceThree (f a) (f d) := by
  simp only [adamsTraceThree_apply, map_sub, map_pow, map_mul, map_ofNat]

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- Newton's recurrence relating the third and second Adams traces over a commutative ring $R$:
$\psi^3(a, d) = a \cdot \psi^2(a, d) - a d$. -/
lemma adamsTraceThree_eq_mul_adamsTraceTwo_sub (a d : R) :
    adamsTraceThree a d = a * adamsTraceTwo a d - a * d := by
  simp only [adamsTraceThree_apply, adamsTraceTwo_apply]
  ring

/-- For any $2 \times 2$ matrix $A$ over a commutative ring $R$ and $T \in R$, evaluating the
reversed characteristic polynomial `Matrix.charpolyRev` at $T$ coincides with
`FrobeniusCharPoly.frobCharPolyEval` applied to the trace and determinant of $A$. -/
theorem eval_charpolyRev_fin_two (A : Matrix (Fin 2) (Fin 2) R) (T : R) :
    (A.charpolyRev).eval T = frobCharPolyEval A.trace A.det T := by
  rw [frobCharPolyEval_apply, Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det,
    Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
    Polynomial.eval_zero, ite_true, Fin.isValue, one_ne_zero, zero_ne_one, ite_false]
  ring

/-- In any commutative ring $R$, for all $\alpha, \beta, T \in R$, the reversed degree-$2$
Frobenius characteristic polynomial with trace $\alpha + \beta$ and determinant $\alpha \beta$
factors as $P_{\alpha + \beta, \alpha \beta}(T) = (1 - \alpha T)(1 - \beta T)$. -/
theorem frobCharPolyEval_add_mul (α β T : R) :
    frobCharPolyEval (α + β) (α * β) T = (1 - α * T) * (1 - β * T) := by
  simp only [frobCharPolyEval_apply]
  ring

/-- For any $2 \times 2$ matrix $A$ over a commutative ring $R$ whose off-diagonal entries satisfy
$A_{0, 1} A_{1, 0} = 0$, and any $T \in R$, the reversed characteristic polynomial evaluates to
$(1 - A_{0, 0} T)(1 - A_{1, 1} T)$. -/
theorem eval_charpolyRev_fin_two_of_mul_eq_zero {A : Matrix (Fin 2) (Fin 2) R}
    (h : A 0 1 * A 1 0 = 0) (T : R) :
    (A.charpolyRev).eval T = (1 - A 0 0 * T) * (1 - A 1 1 * T) := by
  rw [eval_charpolyRev_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, h, sub_zero,
    frobCharPolyEval_add_mul]

/-- For any $2 \times 2$ matrix $A$ over a commutative ring $R$ with $A_{1, 0} = 0$ and any
$T \in R$, the reversed characteristic polynomial evaluates to
$(1 - A_{0, 0} T)(1 - A_{1, 1} T)$. -/
theorem eval_charpolyRev_fin_two_of_upperTriangular {A : Matrix (Fin 2) (Fin 2) R}
    (h : A 1 0 = 0) (T : R) :
    (A.charpolyRev).eval T = (1 - A 0 0 * T) * (1 - A 1 1 * T) :=
  eval_charpolyRev_fin_two_of_mul_eq_zero (by rw [h, mul_zero]) T

/-- For any $2 \times 2$ matrix $A$ over a commutative ring $R$ with $A_{0, 1} = 0$ and any
$T \in R$, the reversed characteristic polynomial evaluates to
$(1 - A_{0, 0} T)(1 - A_{1, 1} T)$. -/
theorem eval_charpolyRev_fin_two_of_lowerTriangular {A : Matrix (Fin 2) (Fin 2) R}
    (h : A 0 1 = 0) (T : R) :
    (A.charpolyRev).eval T = (1 - A 0 0 * T) * (1 - A 1 1 * T) :=
  eval_charpolyRev_fin_two_of_mul_eq_zero (by rw [h, zero_mul]) T

/-- For any upper-triangular $2 \times 2$ matrix $A$ over a commutative ring $R$ and any
$T \in R$, the reversed characteristic polynomial evaluates to
$(1 - A_{0, 0} T)(1 - A_{1, 1} T)$. -/
theorem eval_charpolyRev_fin_two_of_isUpperTriangular {A : Matrix (Fin 2) (Fin 2) R}
    (h : A.IsUpperTriangular) (T : R) :
    (A.charpolyRev).eval T = (1 - A 0 0 * T) * (1 - A 1 1 * T) :=
  eval_charpolyRev_fin_two_of_upperTriangular (h Fin.zero_lt_one) T

/-- For any lower-triangular $2 \times 2$ matrix $A$ over a commutative ring $R$ and any
$T \in R$, the reversed characteristic polynomial evaluates to
$(1 - A_{0, 0} T)(1 - A_{1, 1} T)$. -/
theorem eval_charpolyRev_fin_two_of_isLowerTriangular {A : Matrix (Fin 2) (Fin 2) R}
    (h : A.IsLowerTriangular) (T : R) :
    (A.charpolyRev).eval T = (1 - A 0 0 * T) * (1 - A 1 1 * T) :=
  eval_charpolyRev_fin_two_of_lowerTriangular
    (h (OrderDual.toDual_lt_toDual.mpr Fin.zero_lt_one)) T

/-- In any commutative ring $R$, if $\alpha T = 1$, then
$P_{\alpha + \beta, \alpha \beta}(T) = 0$. -/
theorem frobCharPolyEval_add_mul_eq_zero_left {α β T : R} (hα : α * T = 1) :
    frobCharPolyEval (α + β) (α * β) T = 0 := by
  rw [frobCharPolyEval_add_mul, hα, sub_self, zero_mul]

/-- In any commutative ring $R$, if $\beta T = 1$, then
$P_{\alpha + \beta, \alpha \beta}(T) = 0$. -/
theorem frobCharPolyEval_add_mul_eq_zero_right {α β T : R} (hβ : β * T = 1) :
    frobCharPolyEval (α + β) (α * β) T = 0 := by
  rw [frobCharPolyEval_add_mul, hβ, sub_self, mul_zero]

/-- In any commutative ring $R$, for any unit $\alpha \in R^\times$ and $\beta \in R$, the inverse
$\alpha^{-1}$ is a root of $P_{\alpha + \beta, \alpha \beta}$. -/
theorem frobCharPolyEval_add_mul_self_left (α : Rˣ) (β : R) :
    frobCharPolyEval ((α : R) + β) ((α : R) * β) (↑α⁻¹ : R) = 0 :=
  frobCharPolyEval_add_mul_eq_zero_left α.mul_inv

/-- In any commutative ring $R$, for any $\alpha \in R$ and unit $\beta \in R^\times$, the inverse
$\beta^{-1}$ is a root of $P_{\alpha + \beta, \alpha \beta}$. -/
theorem frobCharPolyEval_add_mul_self_right (α : R) (β : Rˣ) :
    frobCharPolyEval (α + (β : R)) (α * (β : R)) (↑β⁻¹ : R) = 0 :=
  frobCharPolyEval_add_mul_eq_zero_right β.mul_inv

/-- In any commutative ring $R$, for all $\alpha, \beta \in R$, the second Adams trace of
$(\alpha + \beta, \alpha \beta)$ equals the sum of squares $\alpha^2 + \beta^2$. -/
theorem adamsTraceTwo_add_mul (α β : R) :
    adamsTraceTwo (α + β) (α * β) = α ^ 2 + β ^ 2 := by
  simp only [adamsTraceTwo_apply]
  ring

/-- In any commutative ring $R$, for all $\alpha, \beta \in R$, the third Adams trace of
$(\alpha + \beta, \alpha \beta)$ equals the sum of cubes $\alpha^3 + \beta^3$. -/
theorem adamsTraceThree_add_mul (α β : R) :
    adamsTraceThree (α + β) (α * β) = α ^ 3 + β ^ 3 := by
  simp only [adamsTraceThree_apply]
  ring

/-- Over a commutative ring $R$, the reversed Frobenius characteristic polynomial built from the
second Adams trace $\psi^2(\alpha + \beta, \alpha \beta)$ and squared determinant
$(\alpha \beta)^2$ factors over the squared eigenvalues $\alpha^2$ and $\beta^2$. -/
theorem frobCharPolyEval_adamsTraceTwo_sq (α β T : R) :
    frobCharPolyEval (adamsTraceTwo (α + β) (α * β)) ((α * β) ^ 2) T =
      (1 - α ^ 2 * T) * (1 - β ^ 2 * T) := by
  rw [adamsTraceTwo_add_mul, mul_pow, frobCharPolyEval_add_mul]

/-- In any commutative ring $R$, twice the determinant $d$ is recovered from the trace $t$ and
the second Adams trace $\psi^2(t, d)$ via $2 d = t^2 - \psi^2(t, d)$. -/
theorem two_mul_eq_sq_sub_adamsTraceTwo (t d : R) :
    2 * d = t ^ 2 - adamsTraceTwo t d := by
  simp only [adamsTraceTwo_apply]
  ring

/-- For any two trace-determinant pairs $(t, d)$ and $(t', d')$ in a commutative ring $R$,
$2(d - d') = (t^2 - t'^2) - (\psi^2(t, d) - \psi^2(t', d'))$. -/
theorem two_mul_sub_eq_sq_sub_sub_adamsTraceTwo_sub (t d t' d' : R) :
    2 * (d - d') = (t ^ 2 - t' ^ 2) - (adamsTraceTwo t d - adamsTraceTwo t' d') := by
  calc
    2 * (d - d') = 2 * d - 2 * d' := mul_sub 2 d d'
    _ = (t ^ 2 - adamsTraceTwo t d) - (t' ^ 2 - adamsTraceTwo t' d') := by
      rw [two_mul_eq_sq_sub_adamsTraceTwo t d, two_mul_eq_sq_sub_adamsTraceTwo t' d']
    _ = (t ^ 2 - t' ^ 2) - (adamsTraceTwo t d - adamsTraceTwo t' d') := by ring

/-- Brauer–Nesbitt degree-$2$ characteristic polynomial difference identity: for any commutative
ring $R$ and $t, d, t', d', T \in R$,
$2(P_{t, d}(T) - P_{t', d'}(T)) = -2(t - t')T +
((t^2 - t'^2) - (\psi^2(t, d) - \psi^2(t', d')))T^2$. -/
theorem two_mul_frobCharPolyEval_sub (t d t' d' T : R) :
    2 * (frobCharPolyEval t d T - frobCharPolyEval t' d' T) =
      -2 * (t - t') * T +
        ((t ^ 2 - t' ^ 2) - (adamsTraceTwo t d - adamsTraceTwo t' d')) * T ^ 2 := by
  calc
    2 * (frobCharPolyEval t d T - frobCharPolyEval t' d' T) =
        -2 * (t - t') * T + (2 * (d - d')) * T ^ 2 := by
      simp only [frobCharPolyEval_apply]
      ring
    _ = -2 * (t - t') * T +
        ((t ^ 2 - t' ^ 2) - (adamsTraceTwo t d - adamsTraceTwo t' d')) * T ^ 2 := by
      rw [two_mul_sub_eq_sq_sub_sub_adamsTraceTwo_sub t d t' d']

/-- For a shared trace $t \in R$ in a commutative ring $R$, if $\psi^2(t, d) = \psi^2(t, d')$, then
$2(d - d') = 0$. -/
theorem two_mul_sub_eq_zero_of_adamsTraceTwo_eq {t d d' : R}
    (ht₂ : adamsTraceTwo t d = adamsTraceTwo t d') :
    2 * (d - d') = 0 := by
  rw [two_mul_sub_eq_sq_sub_sub_adamsTraceTwo_sub t d t d', ht₂, sub_self, sub_self, sub_zero]

/-- In a commutative ring $R$ in which $2$ is left-regular, if $\psi^2(t, d) = \psi^2(t, d')$ for
a common trace $t \in R$, then $d = d'$. -/
theorem eq_of_isLeftRegular_two_of_adamsTraceTwo_eq {t d d' : R} (hreg : IsLeftRegular (2 : R))
    (ht₂ : adamsTraceTwo t d = adamsTraceTwo t d') : d = d' :=
  sub_eq_zero.mp (hreg ((two_mul_sub_eq_zero_of_adamsTraceTwo_eq ht₂).trans (mul_zero 2).symm))

/-- In a commutative ring $R$ in which $2$ is left-regular, if $\psi^2(t, d) = \psi^2(t, d')$ for
a common trace $t \in R$, then $P_{t, d}(T) = P_{t, d'}(T)$ for all $T \in R$. -/
theorem frobCharPolyEval_eq_of_isLeftRegular_two_of_adamsTraceTwo_eq {t d d' : R}
    (hreg : IsLeftRegular (2 : R)) (ht₂ : adamsTraceTwo t d = adamsTraceTwo t d') (T : R) :
    frobCharPolyEval t d T = frobCharPolyEval t d' T := by
  rw [eq_of_isLeftRegular_two_of_adamsTraceTwo_eq hreg ht₂]

/-- Over a commutative ring $R$, twisting the Frobenius trace $t$ and determinant $d$ by a
character value $\chi \in R$ shifts the variable of the reversed Frobenius characteristic
polynomial by $\chi$: $P_{\chi t, \chi^2 d}(T) = P_{t, d}(\chi T)$. -/
theorem frobCharPolyEval_twist (t d χ T : R) :
    frobCharPolyEval (χ * t) (χ ^ 2 * d) T = frobCharPolyEval t d (χ * T) := by
  simp only [frobCharPolyEval_apply]
  ring

/-- Over a commutative ring $R$, twisting the Frobenius trace $t$ and determinant $d$ by a
character value $\chi \in R$ scales the second Adams trace by $\chi^2$:
$\psi^2(\chi t, \chi^2 d) = \chi^2 \psi^2(t, d)$. -/
theorem adamsTraceTwo_twist (t d χ : R) :
    adamsTraceTwo (χ * t) (χ ^ 2 * d) = χ ^ 2 * adamsTraceTwo t d := by
  simp only [adamsTraceTwo_apply]
  ring

/-- Over a commutative ring $R$, twisting the Frobenius trace $t$ and determinant $d$ by a
character value $\chi \in R$ scales the third Adams trace by $\chi^3$:
$\psi^3(\chi t, \chi^2 d) = \chi^3 \psi^3(t, d)$. -/
theorem adamsTraceThree_twist (t d χ : R) :
    adamsTraceThree (χ * t) (χ ^ 2 * d) = χ ^ 3 * adamsTraceThree t d := by
  simp only [adamsTraceThree_apply]
  ring

/-- Contragredient dual Frobenius polynomial relation over a commutative ring $R$ for elements with
explicit multiplicative inverses: if $d \cdot d_{\mathrm{inv}} = 1$ and
$T \cdot T_{\mathrm{inv}} = 1$, then
$d \cdot T^2 \cdot P_{d_{\mathrm{inv}} t, d_{\mathrm{inv}}}(T_{\mathrm{inv}}) = P_{t, d}(T)$. -/
theorem mul_sq_frobCharPolyEval_of_mul_eq_one {t d dInv T tInv : R}
    (hd : d * dInv = 1) (hT : T * tInv = 1) :
    d * T ^ 2 * frobCharPolyEval (dInv * t) dInv tInv = frobCharPolyEval t d T := by
  calc
    d * T ^ 2 * frobCharPolyEval (dInv * t) dInv tInv =
        (d * dInv) * (T * tInv) ^ 2 - (d * dInv) * (T * tInv) * t * T + d * T ^ 2 := by
      rw [frobCharPolyEval_apply]
      ring
    _ = frobCharPolyEval t d T := by
      rw [hd, hT, frobCharPolyEval_apply]
      ring

/-- Contragredient dual Frobenius polynomial identity over a commutative ring $R$: for any trace
$t \in R$ and units $d, T \in R^\times$, the contragredient parameters $(d^{-1} t, d^{-1})$ satisfy
$d \cdot T^2 \cdot P_{d^{-1} t, d^{-1}}(T^{-1}) = P_{t, d}(T)$. -/
theorem mul_sq_frobCharPolyEval_units_inv (t : R) (d T : Rˣ) :
    (d : R) * (T : R) ^ 2 * frobCharPolyEval ((↑d⁻¹ : R) * t) (↑d⁻¹ : R) (↑T⁻¹ : R) =
      frobCharPolyEval t (d : R) (T : R) :=
  mul_sq_frobCharPolyEval_of_mul_eq_one d.mul_inv T.mul_inv

/-- Contragredient dual relation for the second Adams trace over a commutative ring $R$: for any
trace $t \in R$ and unit determinant $d \in R^\times$,
$d^2 \cdot \psi^2(d^{-1} t, d^{-1}) = \psi^2(t, d)$. -/
theorem mul_sq_adamsTraceTwo_units_inv (t : R) (d : Rˣ) :
    (d : R) ^ 2 * adamsTraceTwo ((↑d⁻¹ : R) * t) (↑d⁻¹ : R) = adamsTraceTwo t (d : R) := by
  calc
    (d : R) ^ 2 * adamsTraceTwo ((↑d⁻¹ : R) * t) (↑d⁻¹ : R) =
        ((d : R) * ↑d⁻¹) ^ 2 * t ^ 2 - 2 * ((d : R) * ↑d⁻¹) * (d : R) := by
      rw [adamsTraceTwo_apply]
      ring
    _ = adamsTraceTwo t (d : R) := by
      rw [d.mul_inv, adamsTraceTwo_apply]
      ring

end CommRing

section IntWitnesses

/-- Concrete evaluation witness over $\mathbb{Z}$: $P_{2, 3}(1) = 2$. -/
lemma frobCharPolyEval_int_two_three_one :
    frobCharPolyEval (2 : ℤ) 3 1 = 2 := by
  decide

/-- Concrete evaluation witness over $\mathbb{Z}$: $\psi^2(3, 2) = 5$. -/
lemma adamsTraceTwo_int_three_two :
    adamsTraceTwo (3 : ℤ) 2 = 5 := by
  decide

/-- Concrete evaluation witness over $\mathbb{Z}$: $\psi^3(3, 2) = 9$. -/
lemma adamsTraceThree_int_three_two :
    adamsTraceThree (3 : ℤ) 2 = 9 := by
  decide

/-- Non-vacuity witness confirming that $2 \in \mathbb{Z}$ satisfies `IsLeftRegular`, activating
the degree-$2$ Brauer–Nesbitt determination hypotheses on $\mathbb{Z}$. -/
lemma isLeftRegular_two_int :
    IsLeftRegular (2 : ℤ) :=
  mul_right_injective₀ (by decide : (2 : ℤ) ≠ 0)

end IntWitnesses

end FrobeniusCharPoly
