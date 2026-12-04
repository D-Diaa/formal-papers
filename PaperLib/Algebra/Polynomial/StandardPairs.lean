/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Dickson

import PaperLib.NumberTheory.AlgebraicIntegers.PowerSum
import TauCeti.RingTheory.Polynomial.Dickson

/-!
# Dickson Composition Law and Bilu--Tichy Standard Polynomial Pairs

This module establishes the general multiplicative composition identity
$D_{mn}(X, a) = D_m(D_n(X, a), a^n)$ and commuting power-parameter law
$D_m(D_n(X, a), a^n) = D_n(D_m(X, a), a^m)$ for first-kind Dickson polynomials over arbitrary
commutative rings, and formalizes the five kinds of **Bilu--Tichy standard pairs** over a field $K$
together with symmetry, parametric rational solution identities, low-degree parity and degree
obstructions at degrees $2$ and $3$, and concrete $\mathbb{Q}$-witnesses for all five kinds. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `Polynomial.IsStandardPairFirstKind`, `Polynomial.IsStandardPairSecondKind`,
  `Polynomial.IsStandardPairThirdKind`, `Polynomial.IsStandardPairFourthKind`,
  `Polynomial.IsStandardPairFifthKind`: the five Bilu--Tichy standard-pair predicates over a
  field $K$.
- `Polynomial.IsBiluTichyStandardPair`: disjunction of the five Bilu--Tichy standard-pair
  families.
- `Polynomial.standardPairDegree`: maximum degree `max f.natDegree g.natDegree` of a polynomial
  pair $(f, g) \in K[X]^2$.

## Main results

- `Polynomial.dickson_one_four`, `Polynomial.dickson_one_mul`,
  `Polynomial.dickson_one_comp_comm_pow`: explicit quartic expansion, multiplicative composition
  identity `dickson 1 a (m * n) = (dickson 1 (a ^ n) m).comp (dickson 1 a n)`, and power-parameter
  commutation for first-kind Dickson polynomials over any commutative ring.
- `Polynomial.eval_thirdKind_parametric`: universal parametric solution identity
  `D_m(D_n(t, a), a^n) = D_n(D_m(t, a), a^m)` for third-kind pairs.
- `Polynomial.IsStandardPairFirstKind.symm`, `Polynomial.IsStandardPairSecondKind.symm`,
  `Polynomial.IsStandardPairThirdKind.symm`, `Polynomial.IsStandardPairFourthKind.symm`,
  `Polynomial.IsStandardPairFifthKind.symm`, `Polynomial.IsBiluTichyStandardPair.symm`,
  `Polynomial.standardPairDegree_comm`: symmetry of every standard-pair class and degree under
  swapping `(f, g)`.
- `Polynomial.even_standardPairDegree_of_secondKind`,
  `Polynomial.even_natDegree_of_fourthKind`,
  `Polynomial.standardPairDegree_eq_six_of_fifthKind`,
  `Polynomial.not_standardPair_degree_three_second_fourth_fifth`: degree and parity obstructions
  ruling out fifth-kind pairs in degrees $2, 3$ and second- and fourth-kind pairs in degree $3$.
- `Polynomial.exists_standardPair_all_five_kinds_rat`: concrete $\mathbb{Q}[X]$ witnesses for all
  five Bilu--Tichy standard-pair families.

## References

* Y. Bilu and R. Tichy, *The Diophantine equation $f(x) = g(y)$*, Acta Arithmetica **95**
  (2000), 261--288, §2 and Table 1.
* [R. Lidl, G. L. Mullen, and G. Turnwald, *Dickson polynomials*][MR1237403] (1993), Pitman
  Monographs and Surveys in Pure and Applied Mathematics 65, Ch. 2, ISBN 0-582-09119-5,
  MR1237403.

## Tags

Dickson polynomial, Bilu-Tichy standard pair, polynomial composition, polynomial degree
-/

public section

namespace Polynomial

section DicksonComposition

/-- Explicit quartic expansion $D_4(X, a) = X^4 - 4 a X^2 + 2 a^2$ over any commutative ring $R$. -/
theorem dickson_one_four {R : Type*} [CommRing R] (a : R) :
    dickson 1 a 4 = X ^ 4 - C (4 * a) * X ^ 2 + C (2 * a ^ 2) := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, dickson_add_two, dickson_one_three, dickson_one_two]
  simp only [map_mul, map_pow, map_ofNat]
  ring

private lemma dickson_one_mul_mvRat (m n : ℕ) :
    let U : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let V : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
    dickson 1 (U * V) (m * n) = (dickson 1 ((U * V) ^ n) m).comp (dickson 1 (U * V) n) := by
  intro U V
  let tSeq : ℕ → MvPolynomial (Fin 2) ℚ :=
    fun k ↦ MvPolynomial.C ((k + 1 : ℕ) : ℚ) * U + MvPolynomial.C (((k + 1 : ℕ) : ℚ)⁻¹) * V
  have hinj : Function.Injective tSeq := by
    intro k₁ k₂ hk
    have hev := congrArg (MvPolynomial.eval ![1, 0]) hk
    simp only [tSeq, U, V, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero,
      add_zero, Nat.cast_inj] at hev
    omega
  refine eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective hinj).mono ?_)
  rintro _ ⟨k, rfl⟩
  set c : ℚ := ((k + 1 : ℕ) : ℚ)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hprod : (MvPolynomial.C c * U) * (MvPolynomial.C c⁻¹ * V) = U * V := by
    rw [mul_mul_mul_comm, ← MvPolynomial.C_mul, mul_inv_cancel₀ hc, MvPolynomial.C_1, one_mul]
  have hprod_pow : (MvPolynomial.C c * U) ^ n * (MvPolynomial.C c⁻¹ * V) ^ n = (U * V) ^ n := by
    rw [← mul_pow, hprod]
  rw [Set.mem_ofPred_eq]
  dsimp only [tSeq]
  rw [eval_comp, dickson_one_eval_add hprod (m * n),
    dickson_one_eval_add hprod n, dickson_one_eval_add hprod_pow m, pow_mul', pow_mul']

/-- **Multiplicative composition identity for first-kind Dickson polynomials**: over any commutative
ring $R$, $D_{mn}(X, a) = D_m(D_n(X, a), a^n)$ for all $a \in R$ and $m, n \in \mathbb{N}$. -/
theorem dickson_one_mul {R : Type*} [CommRing R] (a : R) (m n : ℕ) :
    dickson 1 a (m * n) = (dickson 1 (a ^ n) m).comp (dickson 1 a n) := by
  suffices huniv : dickson 1 (X : ℤ[X]) (m * n) =
      (dickson 1 ((X : ℤ[X]) ^ n) m).comp (dickson 1 (X : ℤ[X]) n) by
    have hmap : Polynomial.map (aeval a).toRingHom (dickson 1 (X : ℤ[X]) (m * n)) =
        Polynomial.map (aeval a).toRingHom
          ((dickson 1 ((X : ℤ[X]) ^ n) m).comp (dickson 1 (X : ℤ[X]) n)) := by
      rw [huniv]
    have ha : (aeval a).toRingHom (X : ℤ[X]) = a := aeval_X a
    simpa only [map_dickson, map_comp, map_pow, ha] using hmap
  let φ : ℤ[X] →+* MvPolynomial (Fin 2) ℚ :=
    (aeval (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)).toRingHom
  have hφ_inj : Function.Injective φ := by
    intro p q hpq
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    apply Polynomial.funext
    intro q₀
    have hev := congrArg (MvPolynomial.eval ![q₀, 1]) hpq
    have hval (r : ℤ[X]) :
        MvPolynomial.eval ![q₀, 1] (φ r) = (r.map (Int.castRingHom ℚ)).eval q₀ := by
      induction r using Polynomial.induction_on' with
      | add r₁ r₂ ih₁ ih₂ => rw [map_add, Polynomial.map_add, eval_add, map_add, ih₁, ih₂]
      | monomial d c =>
        simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_monomial, map_monomial,
          eval_monomial, eq_intCast, map_intCast, MvPolynomial.eval_mul, MvPolynomial.eval_pow,
          MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          mul_one, mul_comm]
    simpa only [hval] using hev
  apply Polynomial.map_injective φ hφ_inj
  have hφX : φ X = MvPolynomial.X 0 * MvPolynomial.X 1 := aeval_X _
  simpa only [map_dickson, map_comp, map_pow, hφX] using dickson_one_mul_mvRat m n

/-- **Power-parameter commutation for first-kind Dickson polynomials**: over any commutative ring
$R$, $D_m(D_n(X, a), a^n) = D_n(D_m(X, a), a^m)$. -/
theorem dickson_one_comp_comm_pow {R : Type*} [CommRing R] (a : R) (m n : ℕ) :
    (dickson 1 (a ^ n) m).comp (dickson 1 a n) =
      (dickson 1 (a ^ m) n).comp (dickson 1 a m) := by
  rw [← dickson_one_mul a m n, mul_comm m n, dickson_one_mul a n m]

/-- Parametric evaluation identity for Bilu--Tichy standard pairs of the third kind: for every
$a, t \in R$ and $m, n \in \mathbb{N}$, setting $x = D_n(t, a)$ and $y = D_m(t, a)$ gives
$D_m(x, a^n) = D_n(y, a^m)$. -/
theorem eval_thirdKind_parametric {R : Type*} [CommRing R] (a t : R) (m n : ℕ) :
    (dickson 1 (a ^ n) m).eval ((dickson 1 a n).eval t) =
      (dickson 1 (a ^ m) n).eval ((dickson 1 a m).eval t) := by
  simpa only [eval_comp] using congrArg (fun P ↦ P.eval t) (dickson_one_comp_comm_pow a m n)

end DicksonComposition

section StandardPairs

variable {K : Type*} [Field K]

/-- A pair $(f, g) \in K[X]^2$ is a **Bilu--Tichy standard pair of the first kind** over $K$ if, up
to swapping $f$ and $g$, $(f, g) = (X^m, a X^r p(X)^m)$ with $a \in K^\times$, $0 \le r < m$,
$\gcd(r, m) = 1$, $p \in K[X] \setminus \{0\}$, and $r + \deg p > 0$. -/
@[expose] def IsStandardPairFirstKind (f g : K[X]) : Prop :=
  ∃ (a : K) (m r : ℕ) (p : K[X]),
    a ≠ 0 ∧ 0 < m ∧ r < m ∧ Nat.Coprime r m ∧ p ≠ 0 ∧ 0 < r + p.natDegree ∧
    ((f = X ^ m ∧ g = C a * X ^ r * p ^ m) ∨ (g = X ^ m ∧ f = C a * X ^ r * p ^ m))

/-- Definitional unfolding of `Polynomial.IsStandardPairFirstKind`. -/
lemma isStandardPairFirstKind_def (f g : K[X]) :
    IsStandardPairFirstKind f g =
      (∃ (a : K) (m r : ℕ) (p : K[X]),
        a ≠ 0 ∧ 0 < m ∧ r < m ∧ Nat.Coprime r m ∧ p ≠ 0 ∧ 0 < r + p.natDegree ∧
        ((f = X ^ m ∧ g = C a * X ^ r * p ^ m) ∨ (g = X ^ m ∧ f = C a * X ^ r * p ^ m))) :=
  rfl

/-- Characterization of `Polynomial.IsStandardPairFirstKind` by explicit witnesses. -/
@[simp, grind =]
theorem isStandardPairFirstKind_iff (f g : K[X]) :
    IsStandardPairFirstKind f g ↔
      ∃ (a : K) (m r : ℕ) (p : K[X]),
        a ≠ 0 ∧ 0 < m ∧ r < m ∧ Nat.Coprime r m ∧ p ≠ 0 ∧ 0 < r + p.natDegree ∧
        ((f = X ^ m ∧ g = C a * X ^ r * p ^ m) ∨ (g = X ^ m ∧ f = C a * X ^ r * p ^ m)) :=
  Iff.rfl

/-- A pair $(f, g) \in K[X]^2$ is a **Bilu--Tichy standard pair of the second kind** over $K$ if, up
to swapping $f$ and $g$, $(f, g) = (X^2, (X^2 + b) p(X)^2)$ with $b \in K^\times$ and
$p \in K[X] \setminus \{0\}$. -/
@[expose] def IsStandardPairSecondKind (f g : K[X]) : Prop :=
  ∃ (b : K) (p : K[X]),
    b ≠ 0 ∧ p ≠ 0 ∧
    ((f = X ^ 2 ∧ g = (X ^ 2 + C b) * p ^ 2) ∨ (g = X ^ 2 ∧ f = (X ^ 2 + C b) * p ^ 2))

/-- Definitional unfolding of `Polynomial.IsStandardPairSecondKind`. -/
lemma isStandardPairSecondKind_def (f g : K[X]) :
    IsStandardPairSecondKind f g =
      (∃ (b : K) (p : K[X]),
        b ≠ 0 ∧ p ≠ 0 ∧
        ((f = X ^ 2 ∧ g = (X ^ 2 + C b) * p ^ 2) ∨ (g = X ^ 2 ∧ f = (X ^ 2 + C b) * p ^ 2))) :=
  rfl

/-- Characterization of `Polynomial.IsStandardPairSecondKind` by explicit witnesses. -/
@[simp, grind =]
theorem isStandardPairSecondKind_iff (f g : K[X]) :
    IsStandardPairSecondKind f g ↔
      ∃ (b : K) (p : K[X]),
        b ≠ 0 ∧ p ≠ 0 ∧
        ((f = X ^ 2 ∧ g = (X ^ 2 + C b) * p ^ 2) ∨ (g = X ^ 2 ∧ f = (X ^ 2 + C b) * p ^ 2)) :=
  Iff.rfl

/-- A pair $(f, g) \in K[X]^2$ is a **Bilu--Tichy standard pair of the third kind** over $K$ if
$(f, g) = (D_m(X, a^n), D_n(X, a^m))$ for some $a \in K^\times$ and coprime positive integers
$m, n \ge 1$. -/
@[expose] def IsStandardPairThirdKind (f g : K[X]) : Prop :=
  ∃ (a : K) (m n : ℕ),
    a ≠ 0 ∧ 0 < m ∧ 0 < n ∧ Nat.Coprime m n ∧
    f = dickson 1 (a ^ n) m ∧ g = dickson 1 (a ^ m) n

/-- Definitional unfolding of `Polynomial.IsStandardPairThirdKind`. -/
lemma isStandardPairThirdKind_def (f g : K[X]) :
    IsStandardPairThirdKind f g =
      (∃ (a : K) (m n : ℕ),
        a ≠ 0 ∧ 0 < m ∧ 0 < n ∧ Nat.Coprime m n ∧
        f = dickson 1 (a ^ n) m ∧ g = dickson 1 (a ^ m) n) :=
  rfl

/-- Characterization of `Polynomial.IsStandardPairThirdKind` by explicit witnesses. -/
@[simp, grind =]
theorem isStandardPairThirdKind_iff (f g : K[X]) :
    IsStandardPairThirdKind f g ↔
      ∃ (a : K) (m n : ℕ),
        a ≠ 0 ∧ 0 < m ∧ 0 < n ∧ Nat.Coprime m n ∧
        f = dickson 1 (a ^ n) m ∧ g = dickson 1 (a ^ m) n :=
  Iff.rfl

/-- A pair $(f, g) \in K[X]^2$ is a **Bilu--Tichy standard pair of the fourth kind** over $K$ if, up
to swapping $f$ and $g$, $(f, g) = (a^{-m/2} D_m(X, a), -b^{-n/2} D_n(X, b))$ with
$a, b \in K^\times$ and positive integers $m, n \ge 1$ satisfying $\gcd(m, n) = 2$. -/
@[expose] def IsStandardPairFourthKind (f g : K[X]) : Prop :=
  ∃ (a b : K) (m n : ℕ),
    a ≠ 0 ∧ b ≠ 0 ∧ 0 < m ∧ 0 < n ∧ Nat.gcd m n = 2 ∧
    ((f = C (a⁻¹ ^ (m / 2)) * dickson 1 a m ∧ g = -(C (b⁻¹ ^ (n / 2)) * dickson 1 b n)) ∨
     (g = C (a⁻¹ ^ (m / 2)) * dickson 1 a m ∧ f = -(C (b⁻¹ ^ (n / 2)) * dickson 1 b n)))

/-- Definitional unfolding of `Polynomial.IsStandardPairFourthKind`. -/
lemma isStandardPairFourthKind_def (f g : K[X]) :
    IsStandardPairFourthKind f g =
      (∃ (a b : K) (m n : ℕ),
        a ≠ 0 ∧ b ≠ 0 ∧ 0 < m ∧ 0 < n ∧ Nat.gcd m n = 2 ∧
        ((f = C (a⁻¹ ^ (m / 2)) * dickson 1 a m ∧ g = -(C (b⁻¹ ^ (n / 2)) * dickson 1 b n)) ∨
         (g = C (a⁻¹ ^ (m / 2)) * dickson 1 a m ∧ f = -(C (b⁻¹ ^ (n / 2)) * dickson 1 b n)))) :=
  rfl

/-- Characterization of `Polynomial.IsStandardPairFourthKind` by explicit witnesses. -/
@[simp, grind =]
theorem isStandardPairFourthKind_iff (f g : K[X]) :
    IsStandardPairFourthKind f g ↔
      ∃ (a b : K) (m n : ℕ),
        a ≠ 0 ∧ b ≠ 0 ∧ 0 < m ∧ 0 < n ∧ Nat.gcd m n = 2 ∧
        ((f = C (a⁻¹ ^ (m / 2)) * dickson 1 a m ∧ g = -(C (b⁻¹ ^ (n / 2)) * dickson 1 b n)) ∨
         (g = C (a⁻¹ ^ (m / 2)) * dickson 1 a m ∧ f = -(C (b⁻¹ ^ (n / 2)) * dickson 1 b n))) :=
  Iff.rfl

/-- A pair $(f, g) \in K[X]^2$ is a **Bilu--Tichy standard pair of the fifth kind** over $K$ if, up
to swapping $f$ and $g$, $(f, g) = ((a X^2 - 1)^3, 3 X^4 - 4 X^3)$ with $a \in K^\times$. -/
@[expose] def IsStandardPairFifthKind (f g : K[X]) : Prop :=
  ∃ a : K, a ≠ 0 ∧
    ((f = (C a * X ^ 2 - 1) ^ 3 ∧ g = C 3 * X ^ 4 - C 4 * X ^ 3) ∨
     (g = (C a * X ^ 2 - 1) ^ 3 ∧ f = C 3 * X ^ 4 - C 4 * X ^ 3))

/-- Definitional unfolding of `Polynomial.IsStandardPairFifthKind`. -/
lemma isStandardPairFifthKind_def (f g : K[X]) :
    IsStandardPairFifthKind f g =
      (∃ a : K, a ≠ 0 ∧
        ((f = (C a * X ^ 2 - 1) ^ 3 ∧ g = C 3 * X ^ 4 - C 4 * X ^ 3) ∨
         (g = (C a * X ^ 2 - 1) ^ 3 ∧ f = C 3 * X ^ 4 - C 4 * X ^ 3))) :=
  rfl

/-- Characterization of `Polynomial.IsStandardPairFifthKind` by explicit witnesses. -/
@[simp, grind =]
theorem isStandardPairFifthKind_iff (f g : K[X]) :
    IsStandardPairFifthKind f g ↔
      ∃ a : K, a ≠ 0 ∧
        ((f = (C a * X ^ 2 - 1) ^ 3 ∧ g = C 3 * X ^ 4 - C 4 * X ^ 3) ∨
         (g = (C a * X ^ 2 - 1) ^ 3 ∧ f = C 3 * X ^ 4 - C 4 * X ^ 3)) :=
  Iff.rfl

/-- A pair $(f, g) \in K[X]^2$ is a **Bilu--Tichy standard pair** over $K$ if it belongs to one of
the five Bilu--Tichy standard-pair families. -/
@[expose] def IsBiluTichyStandardPair (f g : K[X]) : Prop :=
  IsStandardPairFirstKind f g ∨ IsStandardPairSecondKind f g ∨ IsStandardPairThirdKind f g ∨
    IsStandardPairFourthKind f g ∨ IsStandardPairFifthKind f g

/-- Definitional unfolding of `Polynomial.IsBiluTichyStandardPair`. -/
lemma isBiluTichyStandardPair_def (f g : K[X]) :
    IsBiluTichyStandardPair f g =
      (IsStandardPairFirstKind f g ∨ IsStandardPairSecondKind f g ∨ IsStandardPairThirdKind f g ∨
        IsStandardPairFourthKind f g ∨ IsStandardPairFifthKind f g) :=
  rfl

/-- Disjunctive characterization of `Polynomial.IsBiluTichyStandardPair` into the five kinds. -/
@[simp, grind =]
theorem isBiluTichyStandardPair_iff (f g : K[X]) :
    IsBiluTichyStandardPair f g ↔
      IsStandardPairFirstKind f g ∨ IsStandardPairSecondKind f g ∨ IsStandardPairThirdKind f g ∨
        IsStandardPairFourthKind f g ∨ IsStandardPairFifthKind f g :=
  Iff.rfl

/-- The **degree** $\max(\deg f, \deg g)$ of a polynomial pair $(f, g) \in K[X]^2$. -/
@[expose] def standardPairDegree (f g : K[X]) : ℕ :=
  max f.natDegree g.natDegree

/-- Definitional equation for `Polynomial.standardPairDegree`. -/
lemma standardPairDegree_def (f g : K[X]) :
    standardPairDegree f g = max f.natDegree g.natDegree :=
  rfl

/-- Commutativity of `Polynomial.standardPairDegree`. -/
theorem standardPairDegree_comm (f g : K[X]) :
    standardPairDegree f g = standardPairDegree g f :=
  Nat.max_comm _ _

/-- Symmetry of `Polynomial.IsStandardPairFirstKind`. -/
theorem IsStandardPairFirstKind.symm {f g : K[X]} (h : IsStandardPairFirstKind f g) :
    IsStandardPairFirstKind g f := by
  rcases h with ⟨a, m, r, p, ha, hm, hr, hcop, hp, hpos, hfg⟩
  exact ⟨a, m, r, p, ha, hm, hr, hcop, hp, hpos, Or.symm hfg⟩

/-- Symmetry of `Polynomial.IsStandardPairSecondKind`. -/
theorem IsStandardPairSecondKind.symm {f g : K[X]} (h : IsStandardPairSecondKind f g) :
    IsStandardPairSecondKind g f := by
  rcases h with ⟨b, p, hb, hp, hfg⟩
  exact ⟨b, p, hb, hp, Or.symm hfg⟩

/-- Symmetry of `Polynomial.IsStandardPairThirdKind`. -/
theorem IsStandardPairThirdKind.symm {f g : K[X]} (h : IsStandardPairThirdKind f g) :
    IsStandardPairThirdKind g f := by
  rcases h with ⟨a, m, n, ha, hm, hn, hcop, rfl, rfl⟩
  exact ⟨a, n, m, ha, hn, hm, hcop.symm, rfl, rfl⟩

/-- Symmetry of `Polynomial.IsStandardPairFourthKind`. -/
theorem IsStandardPairFourthKind.symm {f g : K[X]} (h : IsStandardPairFourthKind f g) :
    IsStandardPairFourthKind g f := by
  rcases h with ⟨a, b, m, n, ha, hb, hm, hn, hgcd, hfg⟩
  exact ⟨a, b, m, n, ha, hb, hm, hn, hgcd, Or.symm hfg⟩

/-- Symmetry of `Polynomial.IsStandardPairFifthKind`. -/
theorem IsStandardPairFifthKind.symm {f g : K[X]} (h : IsStandardPairFifthKind f g) :
    IsStandardPairFifthKind g f := by
  rcases h with ⟨a, ha, hfg⟩
  exact ⟨a, ha, Or.symm hfg⟩

/-- Symmetry of `Polynomial.IsBiluTichyStandardPair`. -/
theorem IsBiluTichyStandardPair.symm {f g : K[X]} (h : IsBiluTichyStandardPair f g) :
    IsBiluTichyStandardPair g f := by
  rcases h with h1 | h2 | h3 | h4 | h5
  · exact Or.inl h1.symm
  · exact Or.inr (Or.inl h2.symm)
  · exact Or.inr (Or.inr (Or.inl h3.symm))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4.symm)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5.symm)))

private lemma natDegree_X_sq_add_C {b : K} : (X ^ 2 + C b : K[X]).natDegree = 2 := by
  rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp

/-- Every Bilu--Tichy standard pair of the second kind has even `standardPairDegree` at least
$2$. -/
theorem even_standardPairDegree_of_secondKind {f g : K[X]} (h : IsStandardPairSecondKind f g) :
    Even (standardPairDegree f g) ∧ 2 ≤ standardPairDegree f g := by
  rcases h with ⟨b, p, _, hp, hfg⟩
  have hxb : (X ^ 2 + C b : K[X]) ≠ 0 := by
    intro h0
    have hdeg := congrArg (fun q : K[X] ↦ q.natDegree) h0
    rw [natDegree_X_sq_add_C, natDegree_zero] at hdeg
    omega
  have hv_deg : ((X ^ 2 + C b) * p ^ 2).natDegree = 2 + 2 * p.natDegree := by
    rw [natDegree_mul hxb (pow_ne_zero 2 hp), natDegree_X_sq_add_C, natDegree_pow]
  have hmain : Even (standardPairDegree (X ^ 2) ((X ^ 2 + C b) * p ^ 2)) ∧
      2 ≤ standardPairDegree (X ^ 2) ((X ^ 2 + C b) * p ^ 2) := by
    rw [standardPairDegree_def, natDegree_X_pow, hv_deg, max_eq_right (by omega)]
    exact ⟨⟨1 + p.natDegree, by ring⟩, by omega⟩
  rcases hfg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hmain
  · rwa [standardPairDegree_comm]

/-- Every Bilu--Tichy standard pair of the fourth kind has both degrees even and
`2 ≤ standardPairDegree f g`. -/
theorem even_natDegree_of_fourthKind {f g : K[X]} (h : IsStandardPairFourthKind f g) :
    Even f.natDegree ∧ Even g.natDegree ∧ 2 ≤ standardPairDegree f g := by
  rcases h with ⟨a, b, m, n, ha, hb, hm, hn, hgcd, hfg⟩
  have h2m : 2 ∣ m := hgcd ▸ Nat.gcd_dvd_left m n
  have h2n : 2 ∣ n := hgcd ▸ Nat.gcd_dvd_right m n
  have hdeg_u : (C (a⁻¹ ^ (m / 2)) * dickson 1 a m).natDegree = m := by
    rw [natDegree_C_mul (pow_ne_zero _ (inv_ne_zero ha)), natDegree_dickson_one a hm]
  have hdeg_v : (-(C (b⁻¹ ^ (n / 2)) * dickson 1 b n)).natDegree = n := by
    rw [natDegree_neg, natDegree_C_mul (pow_ne_zero _ (inv_ne_zero hb)),
      natDegree_dickson_one b hn]
  obtain ⟨km, rfl⟩ := h2m
  obtain ⟨kn, rfl⟩ := h2n
  rcases hfg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [standardPairDegree_def, hdeg_u, hdeg_v]
    exact ⟨⟨km, by ring⟩, ⟨kn, by ring⟩, by omega⟩
  · rw [standardPairDegree_def, hdeg_v, hdeg_u]
    exact ⟨⟨kn, by ring⟩, ⟨km, by ring⟩, by omega⟩

/-- Over a field of characteristic zero, every Bilu--Tichy standard pair of the fifth kind has
`standardPairDegree f g = 6`. -/
theorem standardPairDegree_eq_six_of_fifthKind [CharZero K] {f g : K[X]}
    (h : IsStandardPairFifthKind f g) :
    standardPairDegree f g = 6 := by
  rcases h with ⟨a, ha, hfg⟩
  have hquad_deg : (C a * X ^ 2 - 1 : K[X]).natDegree = 2 := by
    rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_C_mul ha, natDegree_X_pow]
    · rw [natDegree_neg, natDegree_one, natDegree_C_mul ha, natDegree_X_pow]
      omega
  have hdeg_u : ((C a * X ^ 2 - 1 : K[X]) ^ 3).natDegree = 6 := by
    rw [natDegree_pow, hquad_deg]
  have h3 : (3 : K) ≠ 0 := by norm_num
  have hdeg_v : (C 3 * X ^ 4 - C 4 * X ^ 3 : K[X]).natDegree ≤ 4 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [natDegree_C_mul h3, natDegree_X_pow]
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  rcases hfg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [standardPairDegree_def, hdeg_u, max_eq_left (by omega)]
  · rw [standardPairDegree_def, hdeg_u, max_eq_right (by omega)]

/-- Over a field of characteristic zero, no standard pair of the second, fourth, or fifth kind has
degree $3$, and no standard pair of the fifth kind has degree $2$. -/
theorem not_standardPair_degree_three_second_fourth_fifth [CharZero K] {f g : K[X]} :
    (standardPairDegree f g = 3 →
      ¬ IsStandardPairSecondKind f g ∧ ¬ IsStandardPairFourthKind f g ∧
        ¬ IsStandardPairFifthKind f g) ∧
    (standardPairDegree f g = 2 → ¬ IsStandardPairFifthKind f g) := by
  refine ⟨fun h3 ↦ ⟨fun h2k ↦ ?_, fun h4k ↦ ?_, fun h5k ↦ ?_⟩, fun h2 h5k ↦ ?_⟩
  · obtain ⟨⟨k, hk⟩, -⟩ := even_standardPairDegree_of_secondKind h2k
    omega
  · obtain ⟨⟨kf, hkf⟩, ⟨kg, hkg⟩, -⟩ := even_natDegree_of_fourthKind h4k
    rw [standardPairDegree_def, hkf, hkg] at h3
    omega
  · have h6 := standardPairDegree_eq_six_of_fifthKind h5k
    omega
  · have h6 := standardPairDegree_eq_six_of_fifthKind h5k
    omega

/-- Concrete $\mathbb{Q}[X]$ witnesses inhabiting all five Bilu--Tichy standard-pair kinds. -/
theorem exists_standardPair_all_five_kinds_rat :
    (∃ f g : ℚ[X], IsStandardPairFirstKind f g ∧ standardPairDegree f g = 3) ∧
    (∃ f g : ℚ[X], IsStandardPairSecondKind f g ∧ standardPairDegree f g = 2) ∧
    (∃ f g : ℚ[X], IsStandardPairThirdKind f g ∧ standardPairDegree f g = 3) ∧
    (∃ f g : ℚ[X], IsStandardPairFourthKind f g ∧ standardPairDegree f g = 2) ∧
    (∃ f g : ℚ[X], IsStandardPairFifthKind f g ∧ standardPairDegree f g = 6) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hx1 : (X + C 1 : ℚ[X]) ≠ 0 := X_add_C_ne_zero 1
    refine ⟨X ^ 2, X * (X + C 1) ^ 2,
      ⟨1, 2, 1, X + C 1, one_ne_zero, by omega, by omega, by decide, hx1,
        by rw [natDegree_X_add_C]; omega, Or.inl ⟨rfl, by simp⟩⟩, ?_⟩
    have hdeg2 : (X * (X + C 1 : ℚ[X]) ^ 2).natDegree = 3 := by
      rw [natDegree_mul X_ne_zero (pow_ne_zero 2 hx1), natDegree_X, natDegree_pow,
        natDegree_X_add_C]
    rw [standardPairDegree_def, natDegree_X_pow, hdeg2]
    rfl
  · refine ⟨X ^ 2, (X ^ 2 + C 1) * (1 : ℚ[X]) ^ 2,
      ⟨1, 1, one_ne_zero, one_ne_zero, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    have hdeg : ((X ^ 2 + C 1 : ℚ[X]) * 1 ^ 2).natDegree = 2 := by
      simpa only [one_pow, mul_one] using natDegree_X_sq_add_C (b := (1 : ℚ))
    rw [standardPairDegree_def, natDegree_X_pow, hdeg, max_self]
  · refine ⟨dickson 1 (1 : ℚ) 3, dickson 1 (1 : ℚ) 2,
      ⟨1, 3, 2, one_ne_zero, by omega, by omega, by decide, by simp, by simp⟩, ?_⟩
    rw [standardPairDegree_def, natDegree_dickson_one (1 : ℚ) (r := 3) (by omega),
      natDegree_dickson_one (1 : ℚ) (r := 2) (by omega)]
    rfl
  · refine ⟨dickson 1 (1 : ℚ) 2, -(dickson 1 (1 : ℚ) 2),
      ⟨1, 1, 2, 2, one_ne_zero, one_ne_zero, by omega, by omega, by decide,
        Or.inl ⟨by simp, by simp⟩⟩, ?_⟩
    rw [standardPairDegree_def, natDegree_neg,
      natDegree_dickson_one (1 : ℚ) (r := 2) (by omega), max_self]
  · have h5 : IsStandardPairFifthKind ((C (1 : ℚ) * X ^ 2 - 1) ^ 3) (C 3 * X ^ 4 - C 4 * X ^ 3) :=
      ⟨1, one_ne_zero, Or.inl ⟨rfl, rfl⟩⟩
    exact ⟨_, _, h5, standardPairDegree_eq_six_of_fifthKind h5⟩

end StandardPairs

end Polynomial
