module

public import TauCeti.Algebra.OreExtension.Basic
public import TauCeti.Algebra.OreExtension.Degree
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import TauCeti.Algebra.OreExtension.SkewPolynomial
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Linearized Polynomials, Right Euclidean Division, and Endomorphism Algebras

This module develops the noncommutative ring theory of $q$-linearized polynomials
$\mathcal{L}_q(K/F) = K[X; \sigma_q]$ over an $F$-algebra $K$ equipped with a $q$-power
Frobenius endomorphism $\sigma_q(a) = a^q$. Realizing $\mathcal{L}_q(K/F)$ directly as the
zero-derivation Ore extension `TauCeti.OreExtension (frobeniusAlgHom F K q) 0`, we establish:

1. The typeclass `PaperLib.LinearizedPolynomial.IsFrobeniusPower F K q` and $F$-algebra
   endomorphism `PaperLib.LinearizedPolynomial.frobeniusAlgHom F K q`, with canonical instances
   for finite base fields (`q = Fintype.card F`) and prime-power exponents over `ZMod p`.
2. The ordinary polynomial embedding `PaperLib.LinearizedPolynomial.toPolynomial` sending
   $\sum_i a_i X^i \mapsto \sum_i a_i x^{q^i}$ (turning Ore multiplication into polynomial
   composition) and the $F$-algebra homomorphism `PaperLib.LinearizedPolynomial.evalLinearMap`
   into `Module.End F K`.
3. Well-founded right Euclidean division (`PaperLib.LinearizedPolynomial.rdiv`,
   `PaperLib.LinearizedPolynomial.rmod`) over a field $K$, uniqueness of quotient and remainder,
   $K$-linearity of the remainder map, and right divisibility
   `PaperLib.LinearizedPolynomial.IsRightDvd`.
4. The evaluation remainder theorem `PaperLib.LinearizedPolynomial.rmod_X_sub_C_pow_pred` and
   root criterion `PaperLib.LinearizedPolynomial.isRightDvd_X_sub_C_pow_pred_iff` for nonzero
   $\zeta \in K$.
5. Degree-bounded $K$-subspaces `PaperLib.LinearizedPolynomial.degreeLt` of dimension $d$, left
   ideals `PaperLib.LinearizedPolynomial.leftIdeal` with quotient remainder isomorphism
   `PaperLib.LinearizedPolynomial.rmodEquivQuotient`, centrality of $X^m - 1$ over a finite field
   extension $K/F$ of degree $m = [K : F]$, exact kernel
   $\ker(\mathrm{ev}) = \mathcal{L}_q(K/F)(X^m - 1)$, and the canonical isomorphisms
   `PaperLib.LinearizedPolynomial.degreeLtEquivEnd` and
   `PaperLib.LinearizedPolynomial.quotientAnnihilatorEquivEnd` with $\mathrm{End}_F(K)$.
6. Concrete non-degenerate benchmarks over $\mathbb{F}_2$ and noncommutative extensions.

All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.LinearizedPolynomial.IsFrobeniusPower`,
  `PaperLib.LinearizedPolynomial.frobeniusAlgHom`,
  `PaperLib.LinearizedPolynomial.frobeniusAlgHom_iterate_apply`,
  `PaperLib.LinearizedPolynomial.frobeniusAlgHom_injective`.
* `PaperLib.LinearizedPolynomial.QPoly`, `PaperLib.LinearizedPolynomial.toPolynomial`,
  `PaperLib.LinearizedPolynomial.eval_toPolynomial_mul`,
  `PaperLib.LinearizedPolynomial.evalLinearMap`,
  `PaperLib.LinearizedPolynomial.evalLinearMap_apply`,
  `PaperLib.LinearizedPolynomial.evalLinearMap_mul`.
* `PaperLib.LinearizedPolynomial.rdiv`, `PaperLib.LinearizedPolynomial.rmod`,
  `PaperLib.LinearizedPolynomial.rdiv_mul_add_rmod`,
  `PaperLib.LinearizedPolynomial.rmod_eq_zero_or_natDegree_lt`,
  `PaperLib.LinearizedPolynomial.rdiv_rmod_unique`,
  `PaperLib.LinearizedPolynomial.IsRightDvd`,
  `PaperLib.LinearizedPolynomial.isRightDvd_iff_rmod_eq_zero`.
* `PaperLib.LinearizedPolynomial.rmod_X_sub_C_pow_pred`,
  `PaperLib.LinearizedPolynomial.isRightDvd_X_sub_C_pow_pred_iff`.
* `PaperLib.LinearizedPolynomial.degreeLt`, `PaperLib.LinearizedPolynomial.finrank_degreeLt`,
  `PaperLib.LinearizedPolynomial.leftIdeal`, `PaperLib.LinearizedPolynomial.rmodEquivQuotient`,
  `PaperLib.LinearizedPolynomial.X_pow_finrank_sub_one_comm`,
  `PaperLib.LinearizedPolynomial.ker_evalLinearMap`,
  `PaperLib.LinearizedPolynomial.degreeLtEquivEnd`,
  `PaperLib.LinearizedPolynomial.quotientAnnihilatorEquivEnd`.
* `PaperLib.LinearizedPolynomial.mul_self_add_one_zmod_two`,
  `PaperLib.LinearizedPolynomial.X_mul_C_ne_C_mul_X_of_pow_ne`,
  `PaperLib.LinearizedPolynomial.evalLinearMap_X_sub_one_zmod_two`,
  `PaperLib.LinearizedPolynomial.evalLinearMap_X_ne_zero_zmod_two`.
-/

public section

namespace PaperLib.LinearizedPolynomial

open TauCeti.OreExtension

/-! ### 1. Frobenius $q$-power endomorphism -/

/-- Typeclass asserting that raising to the $q$-th power on a commutative $F$-algebra $K$ is
additive and fixes the image of $F$, so $a \mapsto a^q$ defines an $F$-algebra endomorphism of
$K$. -/
class IsFrobeniusPower (F K : Type*) [CommSemiring F] [CommSemiring K] [Algebra F K]
    (q : ℕ) : Prop where
  /-- Raising to the $q$-th power distributes over addition in $K$. -/
  add_pow_q : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q
  /-- Every scalar from $F$ is fixed under raising to the $q$-th power in $K$. -/
  algebraMap_pow_q : ∀ c : F, (algebraMap F K c) ^ q = algebraMap F K c

/-- Any commutative algebra over a finite field $F$ satisfies `IsFrobeniusPower F K #F`. -/
instance IsFrobeniusPower.instFiniteField (F K : Type*) [Field F] [Fintype F]
    [CommRing K] [Algebra F K] : IsFrobeniusPower F K (Fintype.card F) where
  add_pow_q := (FiniteField.frobeniusAlgHom F K).map_add
  algebraMap_pow_q := (FiniteField.frobeniusAlgHom F K).commutes

/-- Any characteristic-$p$ commutative semiring over $\mathbb{Z}/p\mathbb{Z}$ satisfies
`IsFrobeniusPower (ZMod p) K (p ^ e)`. -/
instance IsFrobeniusPower.instZModPrimePow (p e : ℕ) [Fact p.Prime] (K : Type*)
    [CommSemiring K] [CharP K p] [Algebra (ZMod p) K] : IsFrobeniusPower (ZMod p) K (p ^ e) where
  add_pow_q a b := by
    have : ExpChar K p := .prime Fact.out
    exact add_pow_expChar_pow a b p e
  algebraMap_pow_q c := by
    rw [← map_pow]
    congr 1
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]

/-- Any characteristic-$p$ commutative semiring over $\mathbb{Z}/p\mathbb{Z}$ satisfies
`IsFrobeniusPower (ZMod p) K p`. -/
instance IsFrobeniusPower.instZModPrime (p : ℕ) [Fact p.Prime] (K : Type*)
    [CommSemiring K] [CharP K p] [Algebra (ZMod p) K] : IsFrobeniusPower (ZMod p) K p where
  add_pow_q a b := by
    have : ExpChar K p := .prime Fact.out
    exact add_pow_expChar a b p
  algebraMap_pow_q c := by
    rw [← map_pow, ZMod.pow_card]

section Frobenius
variable (F K : Type*) [CommSemiring F] [CommSemiring K] [Algebra F K]
  (q : ℕ) [NeZero q] [IsFrobeniusPower F K q]

/-- The $q$-power Frobenius $F$-algebra endomorphism $\sigma_q(a) = a^q$ of $K$. -/
@[expose] def frobeniusAlgHom : K →ₐ[F] K where
  toFun a := a ^ q
  map_one' := one_pow q
  map_mul' a b := mul_pow a b q
  map_zero' := zero_pow (NeZero.ne q)
  map_add' := IsFrobeniusPower.add_pow_q (F := F)
  commutes' := IsFrobeniusPower.algebraMap_pow_q

@[simp, grind =] theorem frobeniusAlgHom_apply (a : K) : frobeniusAlgHom F K q a = a ^ q := rfl

/-- Iterating the $q$-power Frobenius endomorphism $n$ times raises elements to the $q^n$-th
power. -/
@[simp, grind =] theorem frobeniusAlgHom_iterate_apply (n : ℕ) (a : K) :
    (frobeniusAlgHom F K q)^[n] a = a ^ (q ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, frobeniusAlgHom_apply, ← pow_mul, ← pow_succ]

end Frobenius

/-- Over a field $K$, the $q$-power Frobenius endomorphism is injective. -/
theorem frobeniusAlgHom_injective {F K : Type*} [CommSemiring F] [Field K] [Algebra F K]
    {q : ℕ} [NeZero q] [IsFrobeniusPower F K q] : Function.Injective (frobeniusAlgHom F K q) :=
  RingHom.injective (frobeniusAlgHom F K q).toRingHom

/-! ### 2. Linearized polynomial ring, ordinary polynomial map, and evaluation -/

/-- The noncommutative ring $\mathcal{L}_q(K/F) = K[X; \sigma_q]$ of $q$-linearized polynomials
over an $F$-algebra $K$, realized as the zero-derivation Ore extension of $K$ twisted by the
$q$-power Frobenius endomorphism $\sigma_q(a) = a^q$. -/
abbrev QPoly (F K : Type*) [CommSemiring F] [CommSemiring K] [Algebra F K]
    (q : ℕ) [NeZero q] [IsFrobeniusPower F K q] :=
  TauCeti.OreExtension (frobeniusAlgHom F K q) 0

/-- Over a field $K$, `QPoly F K q` has no zero divisors. -/
instance instNoZeroDivisors {F K : Type*} [CommSemiring F] [Field K] [Algebra F K]
    {q : ℕ} [NeZero q] [IsFrobeniusPower F K q] : NoZeroDivisors (QPoly F K q) :=
  TauCeti.OreExtension.noZeroDivisors frobeniusAlgHom_injective

/-- Over a field $K$, `QPoly F K q` is a noncommutative domain. -/
instance instIsDomain {F K : Type*} [CommSemiring F] [Field K] [Algebra F K]
    {q : ℕ} [NeZero q] [IsFrobeniusPower F K q] : IsDomain (QPoly F K q) :=
  TauCeti.OreExtension.isDomain frobeniusAlgHom_injective

section BasicRing
variable {F K : Type*} [CommSemiring F] [CommSemiring K] [Algebra F K]
  {q : ℕ} [NeZero q] [IsFrobeniusPower F K q]

private lemma C_injective {a b : K}
    (h : (C (σ := frobeniusAlgHom F K q) (δ := 0) a) = C b) : a = b :=
  TauCeti.OreExtension.CRingHom_injective (by simpa [CRingHom_eq_C] using h)

private lemma coeff_X_pow (n k : ℕ) :
    coeff ((X : QPoly F K q) ^ n) k = if n = k then 1 else 0 := by
  rw [X_pow_eq_monomial, coeff_monomial]

private lemma X_pow_mul_C (m : ℕ) (a : K) :
    (X : QPoly F K q) ^ m * C a =
      monomial m ((frobeniusAlgHom F K q)^[m] a) := by
  induction m with
  | zero => simp [monomial_zero_left]
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih]
    simp [X_mul_monomial, Function.iterate_succ_apply']

/-- The $K$-linear embedding $\mathcal{L}_q(K/F) \to_K K[x]$ sending
$\sum_i a_i X^i \mapsto \sum_i a_i x^{q^i}$. -/
@[expose] noncomputable def toPolynomial : QPoly F K q →ₗ[K] Polynomial K :=
  (Finsupp.linearCombination K fun i : ℕ ↦ (Polynomial.X : Polynomial K) ^ (q ^ i)).comp
    TauCeti.OreExtension.leftCoeffLinearEquiv.toLinearMap

theorem toPolynomial_def :
    (toPolynomial : QPoly F K q →ₗ[K] Polynomial K) =
      (Finsupp.linearCombination K fun i : ℕ ↦ (Polynomial.X : Polynomial K) ^ (q ^ i)).comp
        TauCeti.OreExtension.leftCoeffLinearEquiv.toLinearMap := rfl

@[simp, grind =] theorem toPolynomial_monomial (i : ℕ) (a : K) :
    toPolynomial (monomial i a : QPoly F K q) =
      Polynomial.C a * Polynomial.X ^ (q ^ i) := by
  simp [toPolynomial_def, Polynomial.smul_eq_C_mul]

@[simp, grind =] theorem toPolynomial_C (a : K) :
    toPolynomial (C a : QPoly F K q) = Polynomial.C a * Polynomial.X := by
  rw [← monomial_zero_left, toPolynomial_monomial, pow_zero, pow_one]

@[simp, grind =] theorem toPolynomial_X :
    toPolynomial (X : QPoly F K q) = Polynomial.X ^ q := by
  rw [X_eq_monomial, toPolynomial_monomial, pow_one, Polynomial.C_1, one_mul]

theorem toPolynomial_X_pow (n : ℕ) :
    toPolynomial (X ^ n : QPoly F K q) = Polynomial.X ^ (q ^ n) := by
  rw [X_pow_eq_monomial, toPolynomial_monomial, Polynomial.C_1, one_mul]

/-- Multiplication in $\mathcal{L}_q(K/F)$ corresponds under `toPolynomial` to polynomial
composition upon evaluation at any $\zeta \in K$. -/
theorem eval_toPolynomial_mul (P Q : QPoly F K q) (ζ : K) :
    (toPolynomial (P * Q)).eval ζ = (toPolynomial P).eval ((toPolynomial Q).eval ζ) := by
  induction P using TauCeti.OreExtension.induction_on_mul generalizing Q ζ with
  | C a =>
    rw [← smul_eq_C_mul, map_smul, Polynomial.smul_eq_C_mul, Polynomial.eval_mul,
      Polynomial.eval_C, toPolynomial_C, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
  | X =>
    have hX : ∀ R : QPoly F K q,
        (toPolynomial (X * R)).eval ζ = ((toPolynomial R).eval ζ) ^ q := by
      intro R
      induction R using TauCeti.OreExtension.induction_on with
      | zero =>
        simp only [mul_zero, map_zero, Polynomial.eval_zero]
        exact ((frobeniusAlgHom F K q).map_zero).symm
      | add i b R _ _ ih =>
        rw [mul_add]
        simp only [X_mul_monomial, TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, map_zero,
          add_zero, map_add, toPolynomial_monomial, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ih]
        rw [frobeniusAlgHom_apply, IsFrobeniusPower.add_pow_q (F := F), mul_pow, ← pow_mul,
          ← pow_succ]
    rw [hX Q, toPolynomial_X, Polynomial.eval_pow, Polynomial.eval_X]
  | add P₁ P₂ ih₁ ih₂ =>
    rw [add_mul, map_add, map_add, Polynomial.eval_add, Polynomial.eval_add, ih₁, ih₂]
  | mul P₁ P₂ ih₁ ih₂ =>
    rw [mul_assoc, ih₁, ih₁]
    exact congrArg (fun x ↦ (toPolynomial P₁).eval x) (ih₂ Q ζ)

/-- The $F$-algebra homomorphism $\mathrm{ev} : \mathcal{L}_q(K/F) \to_F \mathrm{End}_F(K)$
sending $P = \sum_i a_i X^i$ to the $F$-linear operator $\zeta \mapsto \sum_i a_i \zeta^{q^i}$. -/
@[expose] noncomputable def evalLinearMap : QPoly F K q →ₐ[F] Module.End F K :=
  TauCeti.OreExtension.liftAlgHom (Algebra.lmul F K) (frobeniusAlgHom F K q).toLinearMap
    fun a ↦ by
      ext ζ
      simp [mul_pow]

theorem evalLinearMap_def :
    (evalLinearMap : QPoly F K q →ₐ[F] Module.End F K) =
      TauCeti.OreExtension.liftAlgHom (Algebra.lmul F K) (frobeniusAlgHom F K q).toLinearMap
        fun a ↦ by
          ext ζ
          simp [mul_pow] := rfl

@[simp, grind =] theorem evalLinearMap_C (a : K) :
    evalLinearMap (F := F) (K := K) (q := q) (C a) = Algebra.lmul F K a :=
  TauCeti.OreExtension.liftAlgHom_C _ _ _ a

@[simp, grind =] theorem evalLinearMap_X :
    evalLinearMap (F := F) (K := K) (q := q) X = (frobeniusAlgHom F K q).toLinearMap :=
  TauCeti.OreExtension.liftAlgHom_X _ _ _

@[simp, grind =] theorem evalLinearMap_monomial (n : ℕ) (a ζ : K) :
    evalLinearMap (F := F) (K := K) (q := q) (monomial n a) ζ = a * ζ ^ (q ^ n) := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, mul_apply_eq_comp, evalLinearMap_C,
    evalLinearMap_X]
  change a * ((frobeniusAlgHom F K q).toLinearMap ^ n) ζ = a * ζ ^ (q ^ n)
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, AlgHom.toLinearMap_apply, frobeniusAlgHom_apply, ih,
      ← pow_mul, ← pow_succ]

theorem evalLinearMap_X_pow (n : ℕ) (ζ : K) :
    evalLinearMap (F := F) (K := K) (q := q) (X ^ n) ζ = ζ ^ (q ^ n) := by
  rw [X_pow_eq_monomial, evalLinearMap_monomial, one_mul]

/-- Explicit finite-sum evaluation formula for `evalLinearMap P ζ`. -/
theorem evalLinearMap_apply (P : QPoly F K q) (ζ : K) :
    evalLinearMap P ζ = ∑ i ∈ P.toFinsupp.support, P.coeff i * ζ ^ (q ^ i) := by
  conv_lhs => rw [← P.sum_monomial_eq]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ evalLinearMap_monomial i (P.coeff i) ζ

/-- `evalLinearMap P ζ` agrees with evaluating the ordinary polynomial `toPolynomial P` at
$\zeta$. -/
theorem evalLinearMap_apply_eq_eval_toPolynomial (P : QPoly F K q) (ζ : K) :
    evalLinearMap P ζ = (toPolynomial P).eval ζ := by
  induction P using TauCeti.OreExtension.induction_on with
  | zero => simp
  | add i b P _ _ ih =>
    rw [map_add, map_add, LinearMap.add_apply, Polynomial.eval_add, ih,
      evalLinearMap_monomial, toPolynomial_monomial, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]

/-- Operator composition of `evalLinearMap` corresponds to multiplication in $\mathcal{L}_q(K/F)$.
-/
theorem evalLinearMap_mul (P Q : QPoly F K q) (ζ : K) :
    evalLinearMap (P * Q) ζ = evalLinearMap P (evalLinearMap Q ζ) := by
  rw [map_mul, mul_apply_eq_comp]

/-- Left $K$-scalar multiplication acts post-multiplicatively under `evalLinearMap`. -/
theorem evalLinearMap_smul (a : K) (P : QPoly F K q) (ζ : K) :
    evalLinearMap (a • P) ζ = a * evalLinearMap P ζ := by
  rw [smul_eq_C_mul, evalLinearMap_mul, evalLinearMap_C]
  rfl

end BasicRing

/-! ### 3. Right Euclidean division over a field $K$ -/

section RightDivision
variable {F K : Type*} [CommSemiring F] [Field K] [Algebra F K]
  {q : ℕ} [NeZero q] [IsFrobeniusPower F K q]

private lemma natDegree_neg_eq (P : QPoly F K q) : (-P).natDegree = P.natDegree := by
  apply le_antisymm <;> refine natDegree_le_iff.mpr fun i hi ↦ ?_
  · simp [coeff_eq_zero_of_natDegree_lt hi]
  · have h0 := coeff_eq_zero_of_natDegree_lt hi
    simp only [coeff_neg, neg_eq_zero] at h0
    exact h0

private lemma rdivMod_step_natDegree_lt {A B : QPoly F K q}
    (hB : B ≠ 0) (hdeg : ¬A.natDegree < B.natDegree)
    (hA' : A - monomial (A.natDegree - B.natDegree)
      (A.leadingCoeff * (B.leadingCoeff ^ (q ^ (A.natDegree - B.natDegree)))⁻¹) * B ≠ 0) :
    (A - monomial (A.natDegree - B.natDegree)
      (A.leadingCoeff * (B.leadingCoeff ^ (q ^ (A.natDegree - B.natDegree)))⁻¹) * B).natDegree <
      A.natDegree := by
  set k := A.natDegree - B.natDegree
  set c := A.leadingCoeff * (B.leadingCoeff ^ (q ^ k))⁻¹
  set A' := A - monomial k c * B
  have hle : B.natDegree ≤ A.natDegree := Nat.not_lt.mp hdeg
  have hkB : k + B.natDegree = A.natDegree := Nat.sub_add_cancel hle
  have hdeg_term : (monomial k c * B).natDegree ≤ A.natDegree :=
    (natDegree_mul_le _ _).trans (by
      have := natDegree_monomial_le (σ := frobeniusAlgHom F K q) (δ := 0) k c
      omega)
  have hcoeff_ge : ∀ i, A.natDegree ≤ i → coeff A' i = 0 := by
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | hgt
    · rw [coeff_sub, ← hkB,
        coeff_mul_add_eq_of_natDegree_le (natDegree_monomial_le k c) le_rfl,
        coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, frobeniusAlgHom_iterate_apply]
      have hb : B.leadingCoeff ≠ 0 := leadingCoeff_eq_zero.not.mpr hB
      have hbq : B.leadingCoeff ^ (q ^ k) ≠ 0 := pow_ne_zero _ hb
      rw [hkB, ← leadingCoeff_def, ← leadingCoeff_def]
      dsimp only [c]
      rw [mul_assoc, inv_mul_cancel₀ hbq, mul_one, sub_self]
    · rw [coeff_sub, coeff_eq_zero_of_natDegree_lt hgt,
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_term hgt), sub_zero]
  by_contra hnotlt
  have hlc : A'.leadingCoeff ≠ 0 := leadingCoeff_eq_zero.not.mpr hA'
  rw [leadingCoeff_def] at hlc
  exact hlc (hcoeff_ge _ (Nat.not_lt.mp hnotlt))

private noncomputable def rdivModAux (B : QPoly F K q) (A : QPoly F K q) :
    QPoly F K q × QPoly F K q :=
  let _ := Classical.decEq (QPoly F K q)
  if hB : B = 0 then (0, A)
  else if _hA : A = 0 then (0, 0)
  else if hdeg : A.natDegree < B.natDegree then (0, A)
  else
    let k := A.natDegree - B.natDegree
    let c := A.leadingCoeff * (B.leadingCoeff ^ (q ^ k))⁻¹
    let term : QPoly F K q := monomial k c
    let A' : QPoly F K q := A - term * B
    if hA' : A' = 0 then (term, 0)
    else
      have : A'.natDegree < A.natDegree := rdivMod_step_natDegree_lt hB hdeg hA'
      let qr := rdivModAux B A'
      (term + qr.1, qr.2)
termination_by A.natDegree

/-- Right Euclidean quotient of $A$ by $B$ in $\mathcal{L}_q(K/F)$, satisfying
`rdiv A B * B + rmod A B = A`. -/
noncomputable def rdiv (A B : QPoly F K q) : QPoly F K q :=
  (rdivModAux B A).1

/-- Right Euclidean remainder of $A$ upon right division by $B$ in $\mathcal{L}_q(K/F)$,
satisfying `rdiv A B * B + rmod A B = A` and `rmod A B = 0 ∨ (rmod A B).natDegree < B.natDegree`
when $B \neq 0$. -/
noncomputable def rmod (A B : QPoly F K q) : QPoly F K q :=
  (rdivModAux B A).2

private theorem rdivModAux_spec (B A : QPoly F K q) :
    (rdivModAux B A).1 * B + (rdivModAux B A).2 = A ∧
      (B ≠ 0 → (rdivModAux B A).2 = 0 ∨ (rdivModAux B A).2.natDegree < B.natDegree) := by
  rw [rdivModAux]
  split_ifs with hB hA hdeg
  · subst hB; exact ⟨by simp, fun h ↦ absurd rfl h⟩
  · subst hA; exact ⟨by simp, fun _ ↦ Or.inl rfl⟩
  · exact ⟨by simp, fun _ ↦ Or.inr hdeg⟩
  · dsimp only
    split_ifs with hA'
    · refine ⟨?_, fun _ ↦ Or.inl rfl⟩
      dsimp only
      rw [add_zero]
      exact (sub_eq_zero.mp hA').symm
    · dsimp only
      have hlt : _ < A.natDegree := rdivMod_step_natDegree_lt hB hdeg hA'
      obtain ⟨h1, h2⟩ := rdivModAux_spec B _
      refine ⟨?_, h2⟩
      rw [add_mul, add_assoc, h1, add_sub_cancel]
termination_by A.natDegree

/-- Fundamental identity of right Euclidean division: `rdiv A B * B + rmod A B = A`. -/
theorem rdiv_mul_add_rmod (A B : QPoly F K q) : rdiv A B * B + rmod A B = A :=
  (rdivModAux_spec B A).1

/-- For $B \neq 0$, the right remainder `rmod A B` is either zero or of degree strictly less than
`B.natDegree`. -/
theorem rmod_eq_zero_or_natDegree_lt {B : QPoly F K q} (hB : B ≠ 0)
    (A : QPoly F K q) : rmod A B = 0 ∨ (rmod A B).natDegree < B.natDegree :=
  (rdivModAux_spec B A).2 hB

/-- Uniqueness of right Euclidean quotient and remainder for $B \neq 0$. -/
theorem rdiv_rmod_unique {B : QPoly F K q} (hB : B ≠ 0)
    {A : QPoly F K q} (Q R : QPoly F K q) (h1 : Q * B + R = A)
    (h2 : R = 0 ∨ R.natDegree < B.natDegree) : Q = rdiv A B ∧ R = rmod A B := by
  have heq : (Q - rdiv A B) * B = rmod A B - R := by
    rw [sub_mul, sub_eq_sub_iff_add_eq_add, add_comm (rmod A B), h1, rdiv_mul_add_rmod]
  have hQ : Q = rdiv A B := by
    by_contra hne
    have hsub_ne : Q - rdiv A B ≠ 0 := sub_ne_zero.mpr hne
    have hprod_ne : (Q - rdiv A B) * B ≠ 0 := mul_ne_zero hsub_ne hB
    have hdeg_lhs : B.natDegree ≤ ((Q - rdiv A B) * B).natDegree := by
      rw [natDegree_mul frobeniusAlgHom_injective hsub_ne hB]
      exact Nat.le_add_left _ _
    have hdeg_rhs : (rmod A B - R).natDegree < B.natDegree := by
      rcases rmod_eq_zero_or_natDegree_lt hB A with hm | hm <;> rcases h2 with hr | hr
      · rw [hm, hr, sub_self] at heq; exact absurd heq hprod_ne
      · simpa [hm, natDegree_neg_eq] using hr
      · simpa [hr] using hm
      · rw [sub_eq_add_neg]
        exact (natDegree_add_le (rmod A B) (-R)).trans_lt (by
          rw [natDegree_neg_eq]
          exact max_lt hm hr)
    rw [heq] at hdeg_lhs
    exact not_lt_of_ge hdeg_lhs hdeg_rhs
  refine ⟨hQ, ?_⟩
  rw [hQ, sub_self, zero_mul, eq_comm, sub_eq_zero] at heq
  exact heq.symm

/-- If `A.natDegree < B.natDegree`, then `rdiv A B = 0`. -/
theorem rdiv_of_natDegree_lt {A B : QPoly F K q} (h : A.natDegree < B.natDegree) :
    rdiv A B = 0 := by
  have hB : B ≠ 0 := fun h0 ↦ by simp [h0] at h
  exact (rdiv_rmod_unique hB 0 A (by simp) (Or.inr h)).1.symm

/-- If `A.natDegree < B.natDegree`, then `rmod A B = A`. -/
theorem rmod_of_natDegree_lt {A B : QPoly F K q} (h : A.natDegree < B.natDegree) :
    rmod A B = A := by
  have hB : B ≠ 0 := fun h0 ↦ by simp [h0] at h
  exact (rdiv_rmod_unique hB 0 A (by simp) (Or.inr h)).2.symm

@[simp, grind =] theorem rdiv_zero (B : QPoly F K q) : rdiv 0 B = 0 := by
  by_cases hB : B = 0
  · subst hB
    rw [rdiv, rdivModAux]
    split_ifs <;> simp
  · exact (rdiv_rmod_unique hB 0 0 (by simp) (Or.inl rfl)).1.symm

@[simp, grind =] theorem rmod_zero (B : QPoly F K q) : rmod 0 B = 0 := by
  by_cases hB : B = 0
  · subst hB
    rw [rmod, rdivModAux]
    split_ifs <;> simp
  · exact (rdiv_rmod_unique hB 0 0 (by simp) (Or.inl rfl)).2.symm

@[simp, grind =] theorem rmod_self (B : QPoly F K q) : rmod B B = 0 := by
  by_cases hB : B = 0
  · subst hB; exact rmod_zero 0
  · exact (rdiv_rmod_unique hB 1 0 (by rw [one_mul, add_zero]) (Or.inl rfl)).2.symm

@[simp, grind =] theorem rdiv_mul_right (Q : QPoly F K q)
    {B : QPoly F K q} (hB : B ≠ 0) : rdiv (Q * B) B = Q :=
  (rdiv_rmod_unique hB Q 0 (by rw [add_zero]) (Or.inl rfl)).1.symm

@[simp, grind =] theorem rmod_mul_right (Q B : QPoly F K q) :
    rmod (Q * B) B = 0 := by
  by_cases hB : B = 0
  · subst hB; simp
  · exact (rdiv_rmod_unique hB Q 0 (by rw [add_zero]) (Or.inl rfl)).2.symm

/-- Right remainder by $B \neq 0$ is additive. -/
theorem rmod_add {B : QPoly F K q} (hB : B ≠ 0)
    (A₁ A₂ : QPoly F K q) : rmod (A₁ + A₂) B = rmod A₁ B + rmod A₂ B := by
  refine (rdiv_rmod_unique hB (rdiv A₁ B + rdiv A₂ B) (rmod A₁ B + rmod A₂ B) ?_ ?_).2.symm
  · calc
      (rdiv A₁ B + rdiv A₂ B) * B + (rmod A₁ B + rmod A₂ B) =
          (rdiv A₁ B * B + rmod A₁ B) + (rdiv A₂ B * B + rmod A₂ B) := by rw [add_mul]; abel
      _ = A₁ + A₂ := by rw [rdiv_mul_add_rmod, rdiv_mul_add_rmod]
  · rcases rmod_eq_zero_or_natDegree_lt hB A₁ with h1 | h1 <;>
      rcases rmod_eq_zero_or_natDegree_lt hB A₂ with h2 | h2
    · exact Or.inl (by simp [h1, h2])
    · exact Or.inr (by simpa [h1] using h2)
    · exact Or.inr (by simpa [h2] using h1)
    · exact Or.inr ((natDegree_add_le _ _).trans_lt (max_lt h1 h2))

/-- Right remainder by $B \neq 0$ commutes with left $K$-scalar multiplication. -/
theorem rmod_smul {B : QPoly F K q} (hB : B ≠ 0) (c : K)
    (A : QPoly F K q) : rmod (c • A) B = c • rmod A B := by
  refine (rdiv_rmod_unique hB (c • rdiv A B) (c • rmod A B) ?_ ?_).2.symm
  · rw [smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, mul_assoc, ← mul_add, rdiv_mul_add_rmod]
  · rcases rmod_eq_zero_or_natDegree_lt hB A with h1 | h1
    · exact Or.inl (by simp [h1])
    · rw [smul_eq_C_mul]
      exact Or.inr ((natDegree_mul_le (C c) (rmod A B)).trans_lt (by simpa using h1))

/-- Right divisibility in $\mathcal{L}_q(K/F)$: $B$ divides $A$ on the right
($B \mid_{\mathrm{r}} A$) if $A = Q \cdot B$ for some $Q \in \mathcal{L}_q(K/F)$. -/
def IsRightDvd (B A : QPoly F K q) : Prop :=
  ∃ Q : QPoly F K q, A = Q * B

theorem isRightDvd_iff (B A : QPoly F K q) :
    IsRightDvd B A ↔ ∃ Q : QPoly F K q, A = Q * B := Iff.rfl

theorem isRightDvd_refl (B : QPoly F K q) : IsRightDvd B B := ⟨1, (one_mul B).symm⟩

theorem isRightDvd_zero (B : QPoly F K q) : IsRightDvd B 0 := ⟨0, (zero_mul B).symm⟩

theorem isRightDvd_mul_left (Q B : QPoly F K q) : IsRightDvd B (Q * B) := ⟨Q, rfl⟩

/-- $B$ divides $A$ on the right if and only if `rmod A B = 0`. -/
theorem isRightDvd_iff_rmod_eq_zero (B A : QPoly F K q) :
    IsRightDvd B A ↔ rmod A B = 0 := by
  constructor
  · rintro ⟨Q, rfl⟩; exact rmod_mul_right Q B
  · intro hrm
    have h := rdiv_mul_add_rmod A B
    rw [hrm, add_zero] at h
    exact ⟨rdiv A B, h.symm⟩

end RightDivision

/-! ### 4. Evaluation remainder and root criterion -/

section RootCriterion
variable {F K : Type*} [CommSemiring F] [Field K] [Algebra F K]
  {q : ℕ} [NeZero q] [IsFrobeniusPower F K q]

private lemma X_sub_C_ne_zero (a : K) : (X - C a : QPoly F K q) ≠ 0 := fun h0 ↦ by
  have h1 := congrArg (fun P : QPoly F K q ↦ coeff P 1) h0; simp at h1

private lemma natDegree_X_sub_C (a : K) : (X - C a : QPoly F K q).natDegree = 1 := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero (n := 1) (by simp))
  rw [sub_eq_add_neg]; exact (natDegree_add_le _ _).trans (by simp [natDegree_neg_eq])

/-- **Evaluation remainder theorem**: for any nonzero $\zeta \in K$ and $q \ge 1$, the right
remainder of $P \in \mathcal{L}_q(K/F)$ upon division by $X - \zeta^{q-1}$ is the constant
linearized polynomial $C(\zeta^{-1} P(\zeta))$. -/
theorem rmod_X_sub_C_pow_pred {ζ : K} (hζ : ζ ≠ 0) (hq : 1 ≤ q)
    (P : QPoly F K q) :
    rmod P (X - C (ζ ^ (q - 1))) = C (ζ⁻¹ * evalLinearMap P ζ) := by
  set B : QPoly F K q := X - C (ζ ^ (q - 1))
  have hB : B ≠ 0 := X_sub_C_ne_zero _
  have hdegB : B.natDegree = 1 := natDegree_X_sub_C _
  have hevalB : evalLinearMap B ζ = 0 := by
    dsimp only [B]
    rw [map_sub, LinearMap.sub_apply, evalLinearMap_X, AlgHom.toLinearMap_apply,
      frobeniusAlgHom_apply, evalLinearMap_C]
    change ζ ^ q - ζ ^ (q - 1) * ζ = 0
    rw [← pow_succ, Nat.sub_add_cancel hq, sub_self]
  have hR_eq : rmod P B = C ((rmod P B).coeff 0) := by
    have hdegR : (rmod P B).natDegree = 0 := by
      rcases rmod_eq_zero_or_natDegree_lt hB P with h0 | hlt
      · simp [h0]
      · omega
    ext i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · simp [hi.ne', coeff_eq_zero_of_natDegree_lt (hdegR.trans_lt hi)]
  have hevalP : evalLinearMap P ζ = (rmod P B).coeff 0 * ζ := by
    calc
      evalLinearMap P ζ = evalLinearMap (rdiv P B * B + rmod P B) ζ := by rw [rdiv_mul_add_rmod]
      _ = evalLinearMap (rdiv P B) (evalLinearMap B ζ) + evalLinearMap (rmod P B) ζ := by
        rw [map_add, LinearMap.add_apply, evalLinearMap_mul]
      _ = (rmod P B).coeff 0 * ζ := by
        rw [hevalB, map_zero, zero_add]; conv_lhs => rw [hR_eq]
        rw [evalLinearMap_C]; rfl
  have hcoeff0 : (rmod P B).coeff 0 = ζ⁻¹ * evalLinearMap P ζ := by
    rw [hevalP, mul_comm ((rmod P B).coeff 0) ζ, ← mul_assoc, inv_mul_cancel₀ hζ, one_mul]
  rw [hR_eq, hcoeff0]

/-- **Root criterion**: for nonzero $\zeta \in K$ and $q \ge 1$, $X - \zeta^{q-1}$ divides $P$ on
the right if and only if $\zeta \in \ker(\mathrm{ev}(P))$. -/
theorem isRightDvd_X_sub_C_pow_pred_iff {ζ : K} (hζ : ζ ≠ 0) (hq : 1 ≤ q)
    (P : QPoly F K q) :
    IsRightDvd (X - C (ζ ^ (q - 1))) P ↔ evalLinearMap P ζ = 0 := by
  rw [isRightDvd_iff_rmod_eq_zero, rmod_X_sub_C_pow_pred hζ hq]
  constructor
  · intro hC
    exact (mul_eq_zero.mp (C_injective (hC.trans (map_zero _).symm))).resolve_left
      (inv_ne_zero hζ)
  · intro hev; rw [hev, mul_zero, map_zero]

end RootCriterion

/-! ### 5. Degree-bounded subspaces, left ideals, and endomorphism algebra isomorphism -/

section SubmodulesAndEnd

/-- The $K$-submodule $\mathcal{L}_q^{<d}(K/F)$ of $q$-linearized polynomials of degree strictly
less than $d$ (together with $0$). -/
def degreeLt (F K : Type*) [CommSemiring F] [CommSemiring K] [Algebra F K]
    (q : ℕ) [NeZero q] [IsFrobeniusPower F K q] (d : ℕ) : Submodule K (QPoly F K q) where
  carrier := {P | P = 0 ∨ P.natDegree < d}
  zero_mem' := Or.inl rfl
  add_mem' {P Q} hP hQ := by
    rcases hP with rfl | hP; · simpa using hQ
    rcases hQ with rfl | hQ; · simpa using Or.inr hP
    exact Or.inr ((natDegree_add_le P Q).trans_lt (max_lt hP hQ))
  smul_mem' c {P} hP := by
    rcases hP with rfl | hP; · simp
    rw [smul_eq_C_mul]
    exact Or.inr ((natDegree_mul_le (C c) P).trans_lt (by simpa using hP))

@[simp, grind =] theorem mem_degreeLt_iff {F K : Type*} [CommSemiring F] [CommSemiring K]
    [Algebra F K] {q : ℕ} [NeZero q] [IsFrobeniusPower F K q] {d : ℕ} {P : QPoly F K q} :
    P ∈ degreeLt F K q d ↔ P = 0 ∨ P.natDegree < d := Iff.rfl

private lemma coeff_finset_sum {F K : Type*} [CommSemiring F] [CommSemiring K] [Algebra F K]
    {q : ℕ} [NeZero q] [IsFrobeniusPower F K q] {ι : Type*} (s : Finset ι)
    (p : ι → QPoly F K q) (n : ℕ) : coeff (∑ i ∈ s, p i) n = ∑ i ∈ s, coeff (p i) n :=
  finsetSum_coeff s p n

/-- Coordinate $K$-linear equivalence $\mathcal{L}_q^{<d}(K/F) \simeq_K K^d$. -/
noncomputable def degreeLtEquivFin (F K : Type*) [CommSemiring F] [CommSemiring K] [Algebra F K]
    (q : ℕ) [NeZero q] [IsFrobeniusPower F K q] (d : ℕ) : degreeLt F K q d ≃ₗ[K] (Fin d → K) where
  toFun P i := P.1.coeff i
  invFun v :=
    let p : QPoly F K q :=
      ∑ i : Fin d, monomial (k := F) (R := K) (σ := frobeniusAlgHom F K q) (δ := 0) i.1 (v i)
    ⟨p, by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact Or.inl (Finset.sum_eq_zero fun i _ ↦ Fin.elim0 i)
      · refine Or.inr (Nat.lt_of_le_of_lt ((natDegree_le_iff (k := F) (R := K) (n := d - 1)).mpr
          fun j hj ↦ ?_) (Nat.sub_lt hd zero_lt_one))
        dsimp only [p]; rw [coeff_finset_sum (F := F) (K := K) (q := q)]
        apply Finset.sum_eq_zero; intro i _
        rw [coeff_monomial, ite_eq_right_iff.mpr (by omega)]⟩
  left_inv P := by
    ext j; dsimp only; rw [coeff_finset_sum (F := F) (K := K) (q := q)]
    by_cases hj : j < d
    · rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro i _ hne
        rw [coeff_monomial, ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · have h0 : P.1.coeff j = 0 := by
        rcases P.2 with hP0 | hPdeg; · simp [hP0]
        exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hPdeg (Nat.not_lt.mp hj))
      rw [h0]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [coeff_monomial, ite_eq_right_iff.mpr (by omega)]
  right_inv v := by
    ext j; dsimp only
    rw [coeff_finset_sum (F := F) (K := K) (q := q), Finset.sum_eq_single j]
    · simp
    · intro i _ hne
      rw [coeff_monomial, ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  map_add' P Q := by ext i; simp
  map_smul' c P := by ext i; simp

/-- Over a field $K$, $\dim_K \mathcal{L}_q^{<d}(K/F) = d$. -/
@[simp] theorem finrank_degreeLt {F K : Type*} [CommSemiring F] [Field K] [Algebra F K]
    (q : ℕ) [NeZero q] [IsFrobeniusPower F K q] (d : ℕ) :
    Module.finrank K (degreeLt F K q d) = d := by
  rw [(degreeLtEquivFin F K q d).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- The principal left ideal $\mathcal{L}_q(K/F) B$ generated by $B$. -/
noncomputable def leftIdeal {F K : Type*} [CommSemiring F] [CommSemiring K] [Algebra F K]
    {q : ℕ} [NeZero q] [IsFrobeniusPower F K q] (B : QPoly F K q) :
    Submodule (QPoly F K q) (QPoly F K q) :=
  Submodule.span (QPoly F K q) {B}

@[simp, grind =] theorem mem_leftIdeal_iff {F K : Type*} [CommSemiring F] [Field K] [Algebra F K]
    {q : ℕ} [NeZero q] [IsFrobeniusPower F K q] {B A : QPoly F K q} :
    A ∈ leftIdeal B ↔ IsRightDvd B A := by
  rw [leftIdeal, Submodule.mem_span_singleton, IsRightDvd]
  exact ⟨fun ⟨Q, hQ⟩ ↦ ⟨Q, hQ.symm⟩, fun ⟨Q, hQ⟩ ↦ ⟨Q, hQ.symm⟩⟩

local instance instIsScalarTowerLeft {F K : Type*} [CommSemiring F] [CommSemiring K] [Algebra F K]
    {q : ℕ} [NeZero q] [IsFrobeniusPower F K q] :
    IsScalarTower K (QPoly F K q) (QPoly F K q) :=
  ⟨fun c P Q ↦ by rw [smul_eq_mul, smul_eq_mul, smul_eq_C_mul, smul_eq_C_mul, mul_assoc]⟩

/-- For $B \neq 0$ over a field $K$, the right remainder map induces a $K$-linear isomorphism
$\mathcal{L}_q^{<\deg B}(K/F) \simeq_K \mathcal{L}_q(K/F) / \mathcal{L}_q(K/F) B$. -/
noncomputable def rmodEquivQuotient {F K : Type*} [CommSemiring F] [Field K] [Algebra F K]
    {q : ℕ} [NeZero q] [IsFrobeniusPower F K q] {B : QPoly F K q} (hB : B ≠ 0) :
    degreeLt F K q B.natDegree ≃ₗ[K]
      (QPoly F K q ⧸ (leftIdeal B).restrictScalars K) := by
  let I : Submodule K (QPoly F K q) := (leftIdeal B).restrictScalars K
  let rmodLin : QPoly F K q →ₗ[K] degreeLt F K q B.natDegree :=
    { toFun := fun A ↦ ⟨rmod A B, rmod_eq_zero_or_natDegree_lt hB A⟩
      map_add' := fun A₁ A₂ ↦ Subtype.ext (rmod_add hB A₁ A₂)
      map_smul' := fun c A ↦ Subtype.ext (rmod_smul hB c A) }
  have hker : I ≤ LinearMap.ker rmodLin := fun A hA ↦ by
    rw [LinearMap.mem_ker]; apply Subtype.ext; change rmod A B = 0
    exact (isRightDvd_iff_rmod_eq_zero B A).mp (mem_leftIdeal_iff.mp hA)
  refine LinearEquiv.ofLinearMap (I.mkQ.comp (degreeLt F K q B.natDegree).subtype)
    (I.liftQ rmodLin hker) ?_ (LinearMap.ext fun ⟨R, hR⟩ ↦ Subtype.ext ?_)
  · refine I.linearMap_qext (LinearMap.ext fun A ↦ ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
      Submodule.coe_subtype, LinearMap.id_apply]
    rw [Submodule.Quotient.eq]; change rmod A B - A ∈ leftIdeal B; rw [mem_leftIdeal_iff]
    refine ⟨-rdiv A B, ?_⟩
    have h := rdiv_mul_add_rmod A B; rw [neg_mul]
    calc
      rmod A B - A = rmod A B - (rdiv A B * B + rmod A B) := by rw [h]
      _ = -(rdiv A B * B) := by abel
  · change rmod R B = R
    rcases hR with rfl | hdeg; · exact rmod_zero B
    exact rmod_of_natDegree_lt hdeg

section FiniteFieldEndomorphism

private lemma pow_card_pow_finrank {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    [Finite K] (a : K) : a ^ ((Fintype.card F) ^ (Module.finrank F K)) = a := by
  have : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = (Fintype.card F) ^ (Module.finrank F K) :=
    Module.card_eq_pow_finrank (K := F) (V := K)
  rw [← hcard]; exact FiniteField.pow_card a

/-- Over a finite field extension $K/F$ of degree $m = [K : F]$ and $q = |F|$, the polynomial
$X^m - 1$ lies in the center of $\mathcal{L}_q(K/F)$. -/
theorem X_pow_finrank_sub_one_comm {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    [Finite K] (P : QPoly F K (Fintype.card F)) :
    Commute (X ^ (Module.finrank F K) - 1) P := by
  have hXm : Commute (X ^ (Module.finrank F K) : QPoly F K (Fintype.card F)) P := by
    induction P using TauCeti.OreExtension.induction_on_mul with
    | C a =>
      dsimp only [Commute, SemiconjBy]
      rw [X_pow_mul_C, frobeniusAlgHom_iterate_apply, pow_card_pow_finrank,
        C_mul_X_pow_eq_monomial]
    | X => exact (Commute.self_pow (X : QPoly F K (Fintype.card F)) _).symm
    | add P₁ P₂ ih₁ ih₂ => exact ih₁.add_right ih₂
    | mul P₁ P₂ ih₁ ih₂ => exact ih₁.mul_right ih₂
  exact hXm.sub_left (Commute.one_left P)

/-- Over a finite field extension $K/F$ of degree $m = [K : F]$, the evaluation operator of
$X^m - 1$ vanishes identically on $K$. -/
@[simp, grind =] theorem evalLinearMap_X_pow_finrank_sub_one {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] [Finite K] :
    evalLinearMap (F := F) (K := K) (q := Fintype.card F) (X ^ (Module.finrank F K) - 1) = 0 := by
  ext ζ
  rw [map_sub, LinearMap.sub_apply, evalLinearMap_X_pow, map_one, one_apply_eq_self,
    pow_card_pow_finrank, sub_self, LinearMap.zero_apply]

private noncomputable def evalOnDegreeLt (F K : Type*) [Field F] [Fintype F] [Field K]
    [Algebra F K] : degreeLt F K (Fintype.card F) (Module.finrank F K) →ₗ[K] Module.End F K where
  toFun P := evalLinearMap P.1
  map_add' P Q := map_add evalLinearMap P.1 Q.1
  map_smul' c P := by ext ζ; exact evalLinearMap_smul c P.1 ζ

private lemma evalOnDegreeLt_injective {F K : Type*} [Field F] [Fintype F] [Field K]
    [Algebra F K] [Finite K] : Function.Injective (evalOnDegreeLt F K) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro ⟨P, hP⟩ hzero; by_contra hPne
  have hP0 : P ≠ 0 := fun h ↦ hPne (Subtype.ext h)
  have hdegP : P.natDegree < Module.finrank F K := hP.resolve_left hP0
  have hq_gt_one : 1 < Fintype.card F := Fintype.one_lt_card
  set f : Polynomial K := toPolynomial P
  have hf_sum : f = ∑ i ∈ P.toFinsupp.support,
      toPolynomial (monomial (k := F) (R := K) (σ := frobeniusAlgHom F K (Fintype.card F))
        (δ := 0) i (P.coeff i)) := by
    dsimp only [f]; conv_lhs => rw [← P.sum_monomial_eq]
    exact map_sum toPolynomial _ _
  have hf_ne : f ≠ 0 := by
    intro hf0
    have hcoeff : f.coeff ((Fintype.card F) ^ P.natDegree) = 0 := by simp [hf0]
    have hcoeff_eq : f.coeff ((Fintype.card F) ^ P.natDegree) = P.leadingCoeff := by
      rw [hf_sum]
      change Polynomial.lcoeff K ((Fintype.card F) ^ P.natDegree) _ = P.leadingCoeff
      rw [map_sum, Finset.sum_eq_single P.natDegree]
      · simp [leadingCoeff_def]
      · intro i _ hne
        change (toPolynomial (monomial (k := F) (R := K) (σ := frobeniusAlgHom F K (Fintype.card F))
          (δ := 0) i (P.coeff i))).coeff ((Fintype.card F) ^ P.natDegree) = 0
        rw [toPolynomial_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr fun heq ↦
            absurd heq ((Nat.pow_right_injective hq_gt_one).ne hne.symm), mul_zero]
      · intro hnotmem
        have hlc0 : P.leadingCoeff = 0 := by
          simpa [leadingCoeff_def, coeff_def] using Finsupp.notMem_support_iff.mp hnotmem
        rw [← leadingCoeff_def]; simp [hlc0]
    exact leadingCoeff_eq_zero.not.mpr hP0 (hcoeff_eq.symm.trans hcoeff)
  have hf_deg : f.natDegree ≤ (Fintype.card F) ^ P.natDegree := by
    rw [hf_sum]; refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]; refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
    have hile : i ≤ P.natDegree :=
      le_natDegree_of_ne_zero (by simpa [coeff_def] using Finsupp.mem_support_iff.mp hi)
    dsimp only [Function.comp_apply]; rw [toPolynomial_monomial]
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_X_pow_le _).trans (Nat.pow_le_pow_right (by omega) hile))
  have : Fintype K := Fintype.ofFinite K
  have hroots : Finset.univ ⊆ f.roots.toFinset := fun ζ _ ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def,
      ← evalLinearMap_apply_eq_eval_toPolynomial]
    exact DFunLike.congr_fun hzero ζ
  have hcard_le : Fintype.card K ≤ f.natDegree :=
    (Finset.card_le_card hroots).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' f))
  have hcard_K : Fintype.card K = (Fintype.card F) ^ (Module.finrank F K) :=
    Module.card_eq_pow_finrank (K := F) (V := K)
  have hpow_lt : (Fintype.card F) ^ P.natDegree < (Fintype.card F) ^ (Module.finrank F K) :=
    Nat.pow_lt_pow_right hq_gt_one hdegP
  omega

/-- Over a finite field extension $K/F$ of degree $m = [K : F]$, evaluation restricts to a
$K$-linear isomorphism $\mathcal{L}_q^{<m}(K/F) \simeq_K \mathrm{End}_F(K)$. -/
noncomputable def degreeLtEquivEnd (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K]
    [Finite K] : degreeLt F K (Fintype.card F) (Module.finrank F K) ≃ₗ[K] Module.End F K := by
  have : Fintype K := Fintype.ofFinite K
  let b := Module.finBasis F K
  let endEquivFin : Module.End F K ≃ₗ[K] (Fin (Module.finrank F K) → K) :=
    { toFun := fun f i ↦ f (b i)
      invFun := fun v ↦ b.constr F v
      left_inv := fun f ↦ b.ext fun i ↦ b.constr_basis F (fun j ↦ f (b j)) i
      right_inv := fun v ↦ funext fun i ↦ b.constr_basis F v i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have : Module.Finite K (Module.End F K) := Module.Finite.equiv endEquivFin.symm
  have : Module.Finite K (degreeLt F K (Fintype.card F) (Module.finrank F K)) :=
    Module.Finite.equiv (degreeLtEquivFin F K (Fintype.card F) (Module.finrank F K)).symm
  have hfinrank_eq :
      Module.finrank K (degreeLt F K (Fintype.card F) (Module.finrank F K)) =
        Module.finrank K (Module.End F K) := by
    rw [finrank_degreeLt, endEquivFin.finrank_eq, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  have hsurj : Function.Surjective (evalOnDegreeLt F K) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank_eq).mp
      evalOnDegreeLt_injective
  exact LinearEquiv.ofBijective (evalOnDegreeLt F K) ⟨evalOnDegreeLt_injective, hsurj⟩

/-- Over a finite field extension $K/F$ of degree $m = [K : F]$, the kernel of the evaluation
homomorphism $\mathrm{ev} : \mathcal{L}_q(K/F) \to_F \mathrm{End}_F(K)$ is the principal left
ideal generated by $X^m - 1$. -/
theorem ker_evalLinearMap (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K]
    [Finite K] :
    RingHom.ker (evalLinearMap (F := F) (K := K) (q := Fintype.card F)).toRingHom =
      leftIdeal (X ^ (Module.finrank F K) - 1) := by
  ext P
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mem_leftIdeal_iff]
  set B : QPoly F K (Fintype.card F) := X ^ (Module.finrank F K) - 1
  have hm_pos : 0 < Module.finrank F K := Module.finrank_pos
  have hB : B ≠ 0 := fun h0 ↦ by
    have hcoeff := congrArg (fun R : QPoly F K (Fintype.card F) ↦
      coeff R (Module.finrank F K)) h0
    dsimp only [B] at hcoeff
    rw [coeff_sub, coeff_X_pow, ← C_one, coeff_C, coeff_zero] at hcoeff
    simp [hm_pos.ne'] at hcoeff
  have hdegB : B.natDegree = Module.finrank F K := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero (n := Module.finrank F K) ?_)
    · dsimp only [B]; rw [sub_eq_add_neg]
      exact (natDegree_add_le _ _).trans (by simp [natDegree_neg_eq])
    · dsimp only [B]; rw [coeff_sub, coeff_X_pow, ← C_one, coeff_C]; simp [hm_pos.ne']
  rw [isRightDvd_iff_rmod_eq_zero]
  constructor
  · intro hev
    have hevR : evalLinearMap (rmod P B) = 0 := by
      have hdiv := congrArg (evalLinearMap (F := F) (K := K) (q := Fintype.card F))
        (rdiv_mul_add_rmod P B)
      rw [map_add, map_mul, evalLinearMap_X_pow_finrank_sub_one, mul_zero, zero_add, hev] at hdiv
      exact hdiv
    have hRmem : rmod P B ∈ degreeLt F K (Fintype.card F) (Module.finrank F K) := by
      rcases rmod_eq_zero_or_natDegree_lt hB P with h0 | hlt
      · exact Or.inl h0
      · exact Or.inr (hdegB ▸ hlt)
    have hR0 : (⟨rmod P B, hRmem⟩ : degreeLt F K (Fintype.card F) (Module.finrank F K)) = 0 :=
      (degreeLtEquivEnd F K).injective (by rw [map_zero]; exact hevR)
    exact congrArg Subtype.val hR0
  · intro hrm
    have hdiv := congrArg (evalLinearMap (F := F) (K := K) (q := Fintype.card F))
      (rdiv_mul_add_rmod P B)
    rw [hrm, add_zero, map_mul, evalLinearMap_X_pow_finrank_sub_one, mul_zero] at hdiv
    exact hdiv.symm

/-- **Finite-field linearized polynomial representation theorem**: over a finite field extension
$K/F$ of degree $m = [K : F]$ and $q = |F|$, evaluation induces a canonical $F$-algebra
isomorphism $\mathcal{L}_q(K/F) / \ker(\mathrm{ev}) \simeq_F \mathrm{End}_F(K)$. -/
noncomputable def quotientAnnihilatorEquivEnd (F K : Type*) [Field F] [Fintype F] [Field K]
    [Algebra F K] [Finite K] :
    (QPoly F K (Fintype.card F) ⧸
      RingHom.ker (evalLinearMap (F := F) (K := K) (q := Fintype.card F)).toRingHom) ≃ₐ[F]
      Module.End F K :=
  have hsurj :
      Function.Surjective (evalLinearMap (F := F) (K := K) (q := Fintype.card F)).toRingHom :=
    fun f ↦ ⟨((degreeLtEquivEnd F K).symm f).1,
      (degreeLtEquivEnd F K).apply_symm_apply f⟩
  AlgEquiv.ofRingEquiv (f := RingHom.quotientKerEquivOfSurjective hsurj) fun c ↦ by
    change RingHom.quotientKerEquivOfSurjective hsurj
      (Ideal.Quotient.mk _ (algebraMap F _ c)) = algebraMap F (Module.End F K) c
    rw [RingHom.quotientKerEquivOfSurjective_apply_mk, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, AlgHom.commutes]

end FiniteFieldEndomorphism
end SubmodulesAndEnd

/-! ### 6. Concrete benchmarks over $\mathbb{F}_2$ and noncommutative extensions -/

section Benchmarks

/-- In $\mathcal{L}_2(\mathbb{F}_2/\mathbb{F}_2)$, $(X + 1)^2 = X^2 + 1$. -/
theorem mul_self_add_one_zmod_two :
    ((X + 1 : QPoly (ZMod 2) (ZMod 2) 2) * (X + 1)) = X ^ 2 + 1 := by
  have h2X : (X : QPoly (ZMod 2) (ZMod 2) 2) + X = 0 := by
    ext n; simp only [coeff_add, coeff_X, coeff_zero]; split_ifs <;> decide
  calc
    (X + 1 : QPoly (ZMod 2) (ZMod 2) 2) * (X + 1) = X * X + (X + X) + 1 := by
      simp only [add_mul, mul_add, one_mul, mul_one, ← add_assoc]
    _ = X ^ 2 + 1 := by rw [← sq, h2X, add_zero]

/-- Whenever $a^q \neq a$, $X \cdot C(a) \neq C(a) \cdot X$ in $\mathcal{L}_q(K/F)$, exhibiting
genuine noncommutativity. -/
theorem X_mul_C_ne_C_mul_X_of_pow_ne {F K : Type*} [CommSemiring F] [Field K] [Algebra F K]
    {q : ℕ} [NeZero q] [IsFrobeniusPower F K q] {a : K} (ha : a ^ q ≠ a) :
    (X : QPoly F K q) * C a ≠ C a * X := by
  intro hcomm
  rw [X_mul_C, TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero,
    frobeniusAlgHom_apply] at hcomm
  have hX : (X : QPoly F K q) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun P : QPoly F K q ↦ coeff P 1) h0; simp at hc
  exact ha (C_injective (mul_right_cancel₀ hX hcomm))

/-- Over $\mathbb{F}_2$, the nonzero linearized polynomial $X - 1$ lies in the kernel of
`evalLinearMap`. -/
theorem evalLinearMap_X_sub_one_zmod_two :
    evalLinearMap (F := ZMod 2) (K := ZMod 2) (q := 2) (X - 1) = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  rw [map_sub, LinearMap.sub_apply, evalLinearMap_X, map_one, one_apply_eq_self,
    AlgHom.toLinearMap_apply, frobeniusAlgHom_apply]
  fin_cases x <;> decide

/-- Over $\mathbb{F}_2$, $X - 1 \neq 0$ in $\mathcal{L}_2(\mathbb{F}_2/\mathbb{F}_2)$. -/
theorem X_sub_one_ne_zero_zmod_two :
    (X - 1 : QPoly (ZMod 2) (ZMod 2) 2) ≠ 0 := fun h0 ↦ by
  have hc := congrArg (fun P : QPoly (ZMod 2) (ZMod 2) 2 ↦ coeff P 1) h0
  rw [coeff_sub, coeff_X, ← C_one, coeff_C, coeff_zero] at hc; simp at hc

/-- Over $\mathbb{F}_2$, `evalLinearMap X` is nonzero (acting as the identity on $\mathbb{F}_2$). -/
theorem evalLinearMap_X_ne_zero_zmod_two :
    evalLinearMap (F := ZMod 2) (K := ZMod 2) (q := 2) X ≠ 0 := fun h0 ↦ by
  have h1 := DFunLike.congr_fun h0 (1 : ZMod 2); simp [evalLinearMap_X] at h1

end Benchmarks

end PaperLib.LinearizedPolynomial
