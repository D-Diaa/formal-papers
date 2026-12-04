/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Uniqueness of Coprime Normalized Euler-Factor Decompositions

This module develops the algebraic uniqueness theory for coprime normalized rational Euler
decompositions $\gamma(X) = \varepsilon X^f Q(X) / P(X)$ over a field $K$, where
$\varepsilon \in K^\times$, $f \in \mathbb{Z}$, and $P, Q \in K[X]$ satisfy $P(0) = Q(0) = 1$
and `IsCoprime P Q`.

## Main definitions

* `PaperLib.Algebra.Polynomial.IsNormalizedEulerPoly`: predicate $P(0) = 1$ on `Polynomial K`.
* `PaperLib.Algebra.Polynomial.rationalEulerGamma`: rational monomial-Euler evaluation
  $\varepsilon X^f Q(X) / P(X)$.
* `PaperLib.Algebra.Polynomial.IsRationalEulerForm`: predicate asserting a coprime normalized
  rational Euler representation of a function $K \to K$ away from $0$ and the zeros of $P$.

## Main results

* `PaperLib.Algebra.Polynomial.coprimeEuler_full_uniqueness`: algebraic uniqueness of the
  exponent $m \in \mathbb{N}$, unit $\varepsilon \in K^\times$, and coprime normalized
  polynomials $P, Q \in K[X]$ in $\varepsilon_1 X^{m_1} Q_1 P_2 = \varepsilon_2 X^{m_2} Q_2 P_1$.
* `PaperLib.Algebra.Polynomial.rationalEulerGamma_uniqueness`: over an infinite field $K$,
  pointwise equality away from $0$ and poles uniquely determines $(\varepsilon, f, P, Q)$ with
  arbitrary signed integer conductor $f \in \mathbb{Z}$.

All results are proved strictly under standard Lean axioms.

## References

* E. M. Lapid and S. Rallis (2005), *On the local factors of representations of classical
  groups*, Ohio State Univ. Math. Res. Inst. Publ. **11**, 309–359, Theorem 4.
* S. Yamana (2014), *L-functions and theta correspondence for classical groups*,
  Invent. Math. **196**, 651–732.
-/

public section

namespace PaperLib.Algebra.Polynomial

/-- A polynomial $P \in K[X]$ is a normalized Euler polynomial if $P(0) = 1$. -/
@[expose] def IsNormalizedEulerPoly {K : Type*} [CommSemiring K] (P : Polynomial K) : Prop :=
  P.eval 0 = 1

/-- Constant-term evaluation of a normalized Euler polynomial equals $1$. -/
@[simp]
theorem isNormalizedEulerPoly_eval_zero {K : Type*} [CommSemiring K] {P : Polynomial K}
    (hP : IsNormalizedEulerPoly P) : P.eval 0 = 1 :=
  hP

/-- The constant polynomial $1 \in K[X]$ is a normalized Euler polynomial. -/
@[simp]
theorem isNormalizedEulerPoly_one {K : Type*} [CommSemiring K] :
    IsNormalizedEulerPoly (1 : Polynomial K) :=
  Polynomial.eval_one

/-- Every normalized Euler polynomial over a nontrivial semiring is nonzero. -/
theorem isNormalizedEulerPoly_ne_zero {K : Type*} [CommSemiring K] [Nontrivial K]
    {P : Polynomial K} (hP : IsNormalizedEulerPoly P) : P ≠ 0 := by
  intro hzero
  unfold IsNormalizedEulerPoly at hP
  rw [hzero, Polynomial.eval_zero] at hP
  exact zero_ne_one hP

/-- Normalized Euler polynomials are closed under multiplication in `Polynomial K`. -/
theorem isNormalizedEulerPoly_mul {K : Type*} [CommSemiring K] {P Q : Polynomial K}
    (hP : IsNormalizedEulerPoly P) (hQ : IsNormalizedEulerPoly Q) :
    IsNormalizedEulerPoly (P * Q) := by
  unfold IsNormalizedEulerPoly at hP hQ ⊢
  rw [Polynomial.eval_mul, hP, hQ, mul_one]

/-- Every elementary Euler linear factor $1 - c X \in K[X]$ is normalized. -/
theorem isNormalizedEulerPoly_linearFactor {K : Type*} [CommRing K] (c : K) :
    IsNormalizedEulerPoly (1 - Polynomial.C c * Polynomial.X) := by
  unfold IsNormalizedEulerPoly
  simp

/-- Finite products of normalized Euler polynomials are normalized Euler polynomials. -/
theorem isNormalizedEulerPoly_finsetProd {K ι : Type*} [CommSemiring K] (S : Finset ι)
    (f : ι → Polynomial K) (hf : ∀ i ∈ S, IsNormalizedEulerPoly (f i)) :
    IsNormalizedEulerPoly (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact isNormalizedEulerPoly_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isNormalizedEulerPoly_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- List products of normalized Euler polynomials are normalized Euler polynomials. -/
theorem isNormalizedEulerPoly_listProd {K : Type*} [CommSemiring K] (Ps : List (Polynomial K))
    (hPs : ∀ P ∈ Ps, IsNormalizedEulerPoly P) : IsNormalizedEulerPoly Ps.prod := by
  induction Ps with
  | nil => exact isNormalizedEulerPoly_one
  | cons P rest ih =>
    rw [List.prod_cons]
    exact isNormalizedEulerPoly_mul (hPs P (List.mem_cons_self))
      (ih (fun Q hQ => hPs Q (List.mem_cons_of_mem P hQ)))

/-- Rational monomial-Euler evaluation $\gamma(X) = \varepsilon X^f Q(X) / P(X)$ over a field $K$.
Division by $P(X) = 0$ uses Lean's totalized division; callers guard `P.eval X ≠ 0` via
`IsRationalEulerForm`. -/
@[expose] noncomputable def rationalEulerGamma {K : Type*} [Field K] (ε : Kˣ) (f : ℤ)
    (P Q : Polynomial K) (X : K) : K :=
  (ε : K) * X ^ f * (Q.eval X / P.eval X)

/-- On trivial Euler polynomials $P = Q = 1$, `rationalEulerGamma` equals $\varepsilon X^f$. -/
@[simp]
theorem rationalEulerGamma_one_polys {K : Type*} [Field K] (ε : Kˣ) (f : ℤ) (X : K) :
    rationalEulerGamma ε f 1 1 X = (ε : K) * X ^ f := by
  unfold rationalEulerGamma
  simp

/-- Multiplicativity of `rationalEulerGamma` across root units, conductors, and polynomials
for $X \neq 0$. -/
theorem rationalEulerGamma_mul_factors {K : Type*} [Field K] (ε₁ ε₂ : Kˣ) (f₁ f₂ : ℤ)
    (P₁ Q₁ P₂ Q₂ : Polynomial K) {X : K} (hX : X ≠ 0) :
    rationalEulerGamma (ε₁ * ε₂) (f₁ + f₂) (P₁ * P₂) (Q₁ * Q₂) X =
      rationalEulerGamma ε₁ f₁ P₁ Q₁ X * rationalEulerGamma ε₂ f₂ P₂ Q₂ X := by
  unfold rationalEulerGamma
  rw [Units.val_mul, zpow_add₀ hX, Polynomial.eval_mul, Polynomial.eval_mul]
  ring

/-- Predicate asserting that `γEval : K → K` admits a coprime normalized rational Euler
decomposition `rationalEulerGamma ε f P Q` away from $0$ and the zeros of $P$. -/
@[expose] def IsRationalEulerForm {K : Type*} [Field K] (ε : Kˣ) (f : ℤ)
    (P Q : Polynomial K) (γEval : K → K) : Prop :=
  IsNormalizedEulerPoly P ∧ IsNormalizedEulerPoly Q ∧ IsCoprime P Q ∧
    ∀ (X : K), X ≠ 0 → P.eval X ≠ 0 → γEval X = rationalEulerGamma ε f P Q X

/-- Private helper peeling common powers of $X$ when constant terms are nonzero. -/
private theorem peel_pow_exp {K : Type*} [Field K] :
    ∀ (m₁ m₂ : ℕ) {R₁ R₂ : Polynomial K},
      R₁.eval 0 ≠ 0 → R₂.eval 0 ≠ 0 →
      Polynomial.X ^ m₁ * R₁ = Polynomial.X ^ m₂ * R₂ → m₁ = m₂
  | 0, 0, _, _, _, _, _ => rfl
  | 0, m₂ + 1, R₁, R₂, hR₁, _, hEq => by
    have heval := congrArg (Polynomial.eval 0) hEq
    simp only [pow_zero, one_mul, pow_succ, Polynomial.eval_mul,
      Polynomial.eval_X, mul_zero, zero_mul] at heval
    exact False.elim (hR₁ heval)
  | m₁ + 1, 0, R₁, R₂, _, hR₂, hEq => by
    have heval := congrArg (Polynomial.eval 0) hEq
    simp only [pow_zero, one_mul, pow_succ, Polynomial.eval_mul,
      Polynomial.eval_X, mul_zero, zero_mul] at heval
    exact False.elim (hR₂ heval.symm)
  | m₁ + 1, m₂ + 1, R₁, R₂, hR₁, hR₂, hEq => by
    have hX : Polynomial.X * (Polynomial.X ^ m₁ * R₁) =
        Polynomial.X * (Polynomial.X ^ m₂ * R₂) := by
      calc
        Polynomial.X * (Polynomial.X ^ m₁ * R₁) = Polynomial.X ^ (m₁ + 1) * R₁ := by
          rw [pow_succ', mul_assoc]
        _ = Polynomial.X ^ (m₂ + 1) * R₂ := hEq
        _ = Polynomial.X * (Polynomial.X ^ m₂ * R₂) := by rw [pow_succ', mul_assoc]
    have hCancel :=
      mul_left_cancel₀ (Polynomial.X_ne_zero : (Polynomial.X : Polynomial K) ≠ 0) hX
    exact congrArg Nat.succ (peel_pow_exp m₁ m₂ hR₁ hR₂ hCancel)

/-- Step 1 of coprime monomial-ratio uniqueness in `Polynomial K`: normalized Euler
polynomials $P_i(0) = Q_i(0) = 1$ in $\varepsilon_1 X^{m_1} Q_1 P_2 = \varepsilon_2 X^{m_2} Q_2 P_1$
force $m_1 = m_2$. -/
theorem coprimeEuler_exp_eq {K : Type*} [Field K] {P₁ Q₁ P₂ Q₂ : Polynomial K}
    (hP₁ : IsNormalizedEulerPoly P₁) (hQ₁ : IsNormalizedEulerPoly Q₁)
    (hP₂ : IsNormalizedEulerPoly P₂) (hQ₂ : IsNormalizedEulerPoly Q₂) {ε₁ ε₂ : Kˣ} {m₁ m₂ : ℕ}
    (hEq : Polynomial.C (ε₁ : K) * Polynomial.X ^ m₁ * (Q₁ * P₂) =
      Polynomial.C (ε₂ : K) * Polynomial.X ^ m₂ * (Q₂ * P₁)) : m₁ = m₂ := by
  have hR₁ : (Polynomial.C (ε₁ : K) * (Q₁ * P₂)).eval 0 ≠ 0 := by
    rw [Polynomial.eval_mul, Polynomial.eval_C, isNormalizedEulerPoly_mul hQ₁ hP₂, mul_one]
    exact ε₁.ne_zero
  have hR₂ : (Polynomial.C (ε₂ : K) * (Q₂ * P₁)).eval 0 ≠ 0 := by
    rw [Polynomial.eval_mul, Polynomial.eval_C, isNormalizedEulerPoly_mul hQ₂ hP₁, mul_one]
    exact ε₂.ne_zero
  have hRewrite : Polynomial.X ^ m₁ * (Polynomial.C (ε₁ : K) * (Q₁ * P₂)) =
      Polynomial.X ^ m₂ * (Polynomial.C (ε₂ : K) * (Q₂ * P₁)) := by
    calc
      Polynomial.X ^ m₁ * (Polynomial.C (ε₁ : K) * (Q₁ * P₂))
          = Polynomial.C (ε₁ : K) * Polynomial.X ^ m₁ * (Q₁ * P₂) := by ring
      _ = Polynomial.C (ε₂ : K) * Polynomial.X ^ m₂ * (Q₂ * P₁) := hEq
      _ = Polynomial.X ^ m₂ * (Polynomial.C (ε₂ : K) * (Q₂ * P₁)) := by ring
  exact peel_pow_exp m₁ m₂ hR₁ hR₂ hRewrite

/-- Step 2 of coprime monomial-ratio uniqueness in `Polynomial K`: cancelling $X^{m_1}$ and
evaluating at $X = 0$ forces $\varepsilon_1 = \varepsilon_2$. -/
theorem coprimeEuler_eps_eq {K : Type*} [Field K] {P₁ Q₁ P₂ Q₂ : Polynomial K}
    (hP₁ : IsNormalizedEulerPoly P₁) (hQ₁ : IsNormalizedEulerPoly Q₁)
    (hP₂ : IsNormalizedEulerPoly P₂) (hQ₂ : IsNormalizedEulerPoly Q₂) {ε₁ ε₂ : Kˣ} {m₁ m₂ : ℕ}
    (hEq : Polynomial.C (ε₁ : K) * Polynomial.X ^ m₁ * (Q₁ * P₂) =
      Polynomial.C (ε₂ : K) * Polynomial.X ^ m₂ * (Q₂ * P₁)) : ε₁ = ε₂ := by
  have hm : m₁ = m₂ := coprimeEuler_exp_eq hP₁ hQ₁ hP₂ hQ₂ hEq
  subst hm
  have hXpow : (Polynomial.X : Polynomial K) ^ m₁ ≠ 0 := pow_ne_zero m₁ Polynomial.X_ne_zero
  have hRearr : Polynomial.X ^ m₁ * (Polynomial.C (ε₁ : K) * (Q₁ * P₂)) =
      Polynomial.X ^ m₁ * (Polynomial.C (ε₂ : K) * (Q₂ * P₁)) := by
    calc
      Polynomial.X ^ m₁ * (Polynomial.C (ε₁ : K) * (Q₁ * P₂))
          = Polynomial.C (ε₁ : K) * Polynomial.X ^ m₁ * (Q₁ * P₂) := by ring
      _ = Polynomial.C (ε₂ : K) * Polynomial.X ^ m₁ * (Q₂ * P₁) := hEq
      _ = Polynomial.X ^ m₁ * (Polynomial.C (ε₂ : K) * (Q₂ * P₁)) := by ring
  have hEval := congrArg (Polynomial.eval 0) (mul_left_cancel₀ hXpow hRearr)
  unfold IsNormalizedEulerPoly at hP₁ hQ₁ hP₂ hQ₂
  simp only [Polynomial.eval_mul, Polynomial.eval_C, hP₁, hQ₁, hP₂, hQ₂, mul_one] at hEval
  exact Units.ext hEval

/-- Private helper: mutual divisibility between normalized Euler polynomials forces equality. -/
private theorem unit_poly_eq {K : Type*} [Field K] {P₁ P₂ : Polynomial K}
    (hP₁ : IsNormalizedEulerPoly P₁) (hP₂ : IsNormalizedEulerPoly P₂)
    (hdvd₁ : P₁ ∣ P₂) (hdvd₂ : P₂ ∣ P₁) : P₁ = P₂ := by
  rcases hdvd₁ with ⟨U, hU⟩
  rcases hdvd₂ with ⟨V, hV⟩
  have hProd : P₁ * (U * V) = P₁ * 1 := by
    calc
      P₁ * (U * V) = (P₁ * U) * V := by ring
      _ = P₂ * V := by rw [← hU]
      _ = P₁ * 1 := by rw [← hV, mul_one]
  have hUV : U * V = 1 := mul_left_cancel₀ (isNormalizedEulerPoly_ne_zero hP₁) hProd
  rcases Polynomial.isUnit_iff.mp (IsUnit.of_mul_eq_one V hUV) with ⟨c, _, hcEq⟩
  rw [← hcEq] at hU
  have hEval := congrArg (Polynomial.eval 0) hU
  unfold IsNormalizedEulerPoly at hP₁ hP₂
  rw [hP₂, Polynomial.eval_mul, hP₁, one_mul, Polynomial.eval_C] at hEval
  rw [← hEval, Polynomial.C_1, mul_one] at hU
  exact hU.symm

/-- Step 3 of coprime monomial-ratio uniqueness in `Polynomial K`: under `IsCoprime P₁ Q₁` and
`IsCoprime P₂ Q₂`, equality $\varepsilon_1 X^{m_1} Q_1 P_2 = \varepsilon_2 X^{m_2} Q_2 P_1$
forces $P_1 = P_2$ and $Q_1 = Q_2$. -/
theorem coprimeEuler_poly_eq {K : Type*} [Field K] {P₁ Q₁ P₂ Q₂ : Polynomial K}
    (hP₁ : IsNormalizedEulerPoly P₁) (hQ₁ : IsNormalizedEulerPoly Q₁)
    (hP₂ : IsNormalizedEulerPoly P₂) (hQ₂ : IsNormalizedEulerPoly Q₂)
    (hCop₁ : IsCoprime P₁ Q₁) (hCop₂ : IsCoprime P₂ Q₂) {ε₁ ε₂ : Kˣ} {m₁ m₂ : ℕ}
    (hEq : Polynomial.C (ε₁ : K) * Polynomial.X ^ m₁ * (Q₁ * P₂) =
      Polynomial.C (ε₂ : K) * Polynomial.X ^ m₂ * (Q₂ * P₁)) : P₁ = P₂ ∧ Q₁ = Q₂ := by
  have hm : m₁ = m₂ := coprimeEuler_exp_eq hP₁ hQ₁ hP₂ hQ₂ hEq
  have hε : ε₁ = ε₂ := coprimeEuler_eps_eq hP₁ hQ₁ hP₂ hQ₂ hEq
  subst hm
  subst hε
  have hCoeffNe : Polynomial.C (ε₁ : K) * (Polynomial.X : Polynomial K) ^ m₁ ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr ε₁.ne_zero) (pow_ne_zero m₁ Polynomial.X_ne_zero)
  have hQP : Q₁ * P₂ = Q₂ * P₁ := mul_left_cancel₀ hCoeffNe hEq
  have hdvd₁₂ : P₁ ∣ P₂ := hCop₁.dvd_of_dvd_mul_left (hQP ▸ dvd_mul_left P₁ Q₂)
  have hdvd₂₁ : P₂ ∣ P₁ := hCop₂.dvd_of_dvd_mul_left (hQP.symm ▸ dvd_mul_left P₂ Q₁)
  have hPeq : P₁ = P₂ := unit_poly_eq hP₁ hP₂ hdvd₁₂ hdvd₂₁
  refine ⟨hPeq, ?_⟩
  rw [← hPeq] at hQP
  exact mul_right_cancel₀ (isNormalizedEulerPoly_ne_zero hP₁) hQP

/-- Complete coprime monomial-ratio uniqueness in `Polynomial K` for $\mathbb{N}$-exponents. -/
theorem coprimeEuler_full_uniqueness {K : Type*} [Field K] {P₁ Q₁ P₂ Q₂ : Polynomial K}
    (hP₁ : IsNormalizedEulerPoly P₁) (hQ₁ : IsNormalizedEulerPoly Q₁)
    (hP₂ : IsNormalizedEulerPoly P₂) (hQ₂ : IsNormalizedEulerPoly Q₂)
    (hCop₁ : IsCoprime P₁ Q₁) (hCop₂ : IsCoprime P₂ Q₂) {ε₁ ε₂ : Kˣ} {m₁ m₂ : ℕ}
    (hEq : Polynomial.C (ε₁ : K) * Polynomial.X ^ m₁ * (Q₁ * P₂) =
      Polynomial.C (ε₂ : K) * Polynomial.X ^ m₂ * (Q₂ * P₁)) :
    m₁ = m₂ ∧ ε₁ = ε₂ ∧ P₁ = P₂ ∧ Q₁ = Q₂ := by
  obtain ⟨hP, hQ⟩ := coprimeEuler_poly_eq hP₁ hQ₁ hP₂ hQ₂ hCop₁ hCop₂ hEq
  exact ⟨coprimeEuler_exp_eq hP₁ hQ₁ hP₂ hQ₂ hEq,
    coprimeEuler_eps_eq hP₁ hQ₁ hP₂ hQ₂ hEq, hP, hQ⟩

/-- Private helper lifting guarded pointwise evaluation equality outside poles and $0$ to an
exact polynomial identity in `Polynomial K` via `Polynomial.funext` when `K` is infinite. -/
private theorem poly_eq_of_eval_ne_zero {K : Type*} [Field K] [Infinite K]
    {A B P₁ P₂ : Polynomial K} (hP₁ : P₁ ≠ 0) (hP₂ : P₂ ≠ 0)
    (hPt : ∀ x : K, x ≠ 0 → P₁.eval x ≠ 0 → P₂.eval x ≠ 0 → A.eval x = B.eval x) :
    A = B := by
  have hProdZero : (A - B) * P₁ * P₂ * Polynomial.X = 0 := by
    refine Polynomial.funext (fun x => ?_)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_zero]
    by_cases hx : x = 0
    · rw [hx, mul_zero]
    · by_cases h1 : P₁.eval x = 0
      · rw [h1, mul_zero, zero_mul, zero_mul]
      · by_cases h2 : P₂.eval x = 0
        · rw [h2, mul_zero, zero_mul]
        · rw [hPt x hx h1 h2, sub_self, zero_mul, zero_mul, zero_mul]
  have hStep₁ : (A - B) * P₁ * P₂ = 0 :=
    (mul_eq_zero.mp hProdZero).resolve_right Polynomial.X_ne_zero
  have hStep₂ : (A - B) * P₁ = 0 := (mul_eq_zero.mp hStep₁).resolve_right hP₂
  exact sub_eq_zero.mp ((mul_eq_zero.mp hStep₂).resolve_right hP₁)

/-- Cross-multiplied polynomial equality from pointwise agreement of `rationalEulerGamma`
over an infinite field $K$ with ordered integer conductors $f_1 + d = f_2$. -/
theorem rationalEulerGamma_poly_cross {K : Type*} [Field K] [Infinite K]
    {P₁ Q₁ P₂ Q₂ : Polynomial K} (hP₁ : IsNormalizedEulerPoly P₁) (hP₂ : IsNormalizedEulerPoly P₂)
    {ε₁ ε₂ : Kˣ} {f₁ f₂ : ℤ} {d : ℕ} (hd : f₁ + (d : ℤ) = f₂)
    (hAgree : ∀ x : K, x ≠ 0 → P₁.eval x ≠ 0 → P₂.eval x ≠ 0 →
      rationalEulerGamma ε₁ f₁ P₁ Q₁ x = rationalEulerGamma ε₂ f₂ P₂ Q₂ x) :
    Polynomial.C (ε₁ : K) * Polynomial.X ^ 0 * (Q₁ * P₂) =
      Polynomial.C (ε₂ : K) * Polynomial.X ^ d * (Q₂ * P₁) := by
  refine poly_eq_of_eval_ne_zero (isNormalizedEulerPoly_ne_zero hP₁)
    (isNormalizedEulerPoly_ne_zero hP₂) (fun x hx h1 h2 => ?_)
  have hVal := hAgree x hx h1 h2
  unfold rationalEulerGamma at hVal
  rw [← hd, zpow_add₀ hx, zpow_natCast] at hVal
  have hXf : x ^ f₁ ≠ 0 := zpow_ne_zero f₁ hx
  have hCleared : (ε₁ : K) * (Q₁.eval x * P₂.eval x) =
      (ε₂ : K) * x ^ d * (Q₂.eval x * P₁.eval x) := by
    have hDiv := congrArg (fun z => z * (P₁.eval x * P₂.eval x)) hVal
    have hL : (ε₁ : K) * x ^ f₁ * (Q₁.eval x / P₁.eval x) * (P₁.eval x * P₂.eval x) =
        x ^ f₁ * ((ε₁ : K) * (Q₁.eval x * P₂.eval x)) := by field_simp [h1]
    have hR : (ε₂ : K) * (x ^ f₁ * x ^ d) * (Q₂.eval x / P₂.eval x) *
        (P₁.eval x * P₂.eval x) =
        x ^ f₁ * ((ε₂ : K) * x ^ d * (Q₂.eval x * P₁.eval x)) := by field_simp [h2]
    change (ε₁ : K) * x ^ f₁ * (Q₁.eval x / P₁.eval x) * (P₁.eval x * P₂.eval x) =
      (ε₂ : K) * (x ^ f₁ * x ^ d) * (Q₂.eval x / P₂.eval x) *
        (P₁.eval x * P₂.eval x) at hDiv
    rw [hL, hR] at hDiv
    exact mul_left_cancel₀ hXf hDiv
  simp only [pow_zero, mul_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  exact hCleared

/-- **Unique Extraction of Coprime Rational Euler Decompositions**: over an infinite field $K$,
two `IsRationalEulerForm` decompositions of the same function have identical exponents
$f_1 = f_2$, root units $\varepsilon_1 = \varepsilon_2$, and coprime normalized Euler
polynomials $P_1 = P_2$, $Q_1 = Q_2$. -/
theorem rationalEulerGamma_uniqueness {K : Type*} [Field K] [Infinite K]
    {P₁ Q₁ P₂ Q₂ : Polynomial K} {ε₁ ε₂ : Kˣ} {f₁ f₂ : ℤ} {γEval : K → K}
    (hForm₁ : IsRationalEulerForm ε₁ f₁ P₁ Q₁ γEval)
    (hForm₂ : IsRationalEulerForm ε₂ f₂ P₂ Q₂ γEval) :
    f₁ = f₂ ∧ ε₁ = ε₂ ∧ P₁ = P₂ ∧ Q₁ = Q₂ := by
  rcases hForm₁ with ⟨hP₁, hQ₁, hCop₁, hEv₁⟩
  rcases hForm₂ with ⟨hP₂, hQ₂, hCop₂, hEv₂⟩
  have hAgree : ∀ x : K, x ≠ 0 → P₁.eval x ≠ 0 → P₂.eval x ≠ 0 →
      rationalEulerGamma ε₁ f₁ P₁ Q₁ x = rationalEulerGamma ε₂ f₂ P₂ Q₂ x :=
    fun x hx h1 h2 => (hEv₁ x hx h1).symm.trans (hEv₂ x hx h2)
  rcases le_total f₁ f₂ with hle | hle
  · rcases Int.le.dest hle with ⟨d, hd⟩
    obtain ⟨hdZero, hε, hP, hQ⟩ := coprimeEuler_full_uniqueness hP₁ hQ₁ hP₂ hQ₂ hCop₁ hCop₂
      (rationalEulerGamma_poly_cross hP₁ hP₂ hd hAgree)
    exact ⟨by omega, hε, hP, hQ⟩
  · rcases Int.le.dest hle with ⟨d, hd⟩
    have hSymm : ∀ x : K, x ≠ 0 → P₂.eval x ≠ 0 → P₁.eval x ≠ 0 →
        rationalEulerGamma ε₂ f₂ P₂ Q₂ x = rationalEulerGamma ε₁ f₁ P₁ Q₁ x :=
      fun x hx h2 h1 => (hAgree x hx h1 h2).symm
    obtain ⟨hdZero, hε, hP, hQ⟩ := coprimeEuler_full_uniqueness hP₂ hQ₂ hP₁ hQ₁ hCop₂ hCop₁
      (rationalEulerGamma_poly_cross hP₂ hP₁ hd hSymm)
    exact ⟨by omega, hε.symm, hP.symm, hQ.symm⟩

-- Non-vacuity and coprimality-sharpness sanity checks over `ℚ`.
example :
    let P : Polynomial ℚ := 1 - Polynomial.C (1 / 3 : ℚ) * Polynomial.X
    let Q : Polynomial ℚ := 1 - Polynomial.C (3 : ℚ) * Polynomial.X
    IsRationalEulerForm (-1 : ℚˣ) (-2 : ℤ) P Q (rationalEulerGamma (-1 : ℚˣ) (-2 : ℤ) P Q) := by
  refine ⟨isNormalizedEulerPoly_linearFactor _, isNormalizedEulerPoly_linearFactor _,
    ⟨Polynomial.C (9 / 8 : ℚ), Polynomial.C (-1 / 8 : ℚ), ?_⟩, fun _ _ _ => rfl⟩
  have h1 : (9 / 8 : ℚ) + (-1 / 8 : ℚ) = 1 := by norm_num
  have h2 : (9 / 8 : ℚ) * (1 / 3 : ℚ) + (-1 / 8 : ℚ) * (3 : ℚ) = 0 := by norm_num
  calc
    Polynomial.C (9 / 8 : ℚ) * (1 - Polynomial.C (1 / 3 : ℚ) * Polynomial.X) +
        Polynomial.C (-1 / 8 : ℚ) * (1 - Polynomial.C (3 : ℚ) * Polynomial.X)
      = (Polynomial.C (9 / 8 : ℚ) + Polynomial.C (-1 / 8 : ℚ)) -
          (Polynomial.C (9 / 8 : ℚ) * Polynomial.C (1 / 3 : ℚ) +
            Polynomial.C (-1 / 8 : ℚ) * Polynomial.C (3 : ℚ)) * Polynomial.X := by ring
    _ = 1 := by
        rw [← Polynomial.C_add, ← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_add,
          h1, h2, Polynomial.C_1, Polynomial.C_0, zero_mul, sub_zero]

example :
    let R : Polynomial ℚ := 1 - Polynomial.C (3 : ℚ) * Polynomial.X
    IsNormalizedEulerPoly (1 : Polynomial ℚ) ∧ IsNormalizedEulerPoly R ∧
      (1 : Polynomial ℚ) * R = R * (1 : Polynomial ℚ) ∧ (1 : Polynomial ℚ) ≠ R := by
  refine ⟨isNormalizedEulerPoly_one, isNormalizedEulerPoly_linearFactor 3, by ring, ?_⟩
  intro hEq
  have hev := congrArg (Polynomial.eval (1 : ℚ)) hEq
  simp at hev
  norm_num at hev

end PaperLib.Algebra.Polynomial

end
