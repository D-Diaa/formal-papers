/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Polynomial.IterateTaylorCongruence
public import PaperLib.FieldTheory.Finite.LinearizedPolynomial

import PaperLib.Dynamics.Polynomial.CompositionRigidity
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Additive Polynomials, Linearized Characterization, and Dorey–Whaples Theorem 4

This module develops additive polynomials $f \in R[X]$ defined algebraically by the universal
identity $f(X_0 + X_1) = f(X_0) + f(X_1)$ in `MvPolynomial (Fin 2) R`:
1. `Polynomial.IsAdditive`, closure under `0`, `X`, `+`, `-`, scalar multiplication, `C a * ·`,
   composition, `Polynomial.polyIterate`, and pushforward/reflection along ring homomorphisms,
   together with evaluation and composition additivity (`IsAdditive.aeval_add`,
   `IsAdditive.eval_add`, `IsAdditive.comp_add`, `IsAdditive.comp_sum`, etc.).
2. Prime-characteristic equivalence `Polynomial.isAdditive_iff_isQLinearized` identifying
   additive polynomials over a domain of prime characteristic $p$ with $p$-linearized
   polynomials (`Polynomial.IsQLinearized`), derivative characterization
   `Polynomial.IsAdditive.derivative_eq_C`, and the binomial expansion and Freshman's dream for
   iterates of commuting additive polynomials (`IsAdditive.add_polyIterate_eq_sum_choose`,
   `IsAdditive.add_polyIterate_prime_pow`).
3. Dorey–Whaples Theorem 4 (`Polynomial.isAdditive_sub_coeff_zero_of_isAdditive_comp`,
   `Polynomial.isAdditive_sub_coeff_zero_of_isAdditive_polyIterate`,
   `Polynomial.polyIterate_sub_coeff_zero_eq_of_isAdditive_polyIterate`) and translation conjugation
   to $f + \gamma$ (`Polynomial.exists_translation_conj_eq_add_C` and its `[IsAlgClosed K]`
   counterparts).
4. Concrete `[Nontrivial]` witnesses over $\mathbb{Z}/2\mathbb{Z}$, including the sharpness witness
   $(X^2 + 1)^{[2]} = X^4$.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Polynomial.IsAdditive`: universal bivariate additivity predicate $f(X_0 + X_1) = f(X_0) + f(X_1)$
  in `MvPolynomial (Fin 2) R`.

## Main results

* `Polynomial.isAdditive_def`, `Polynomial.isAdditive_iff`: definitional and simp
  characterizations of `Polynomial.IsAdditive`.
* `Polynomial.IsAdditive.aeval_add`, `Polynomial.IsAdditive.eval_add`,
  `Polynomial.IsAdditive.comp_add`, `Polynomial.IsAdditive.comp`,
  `Polynomial.IsAdditive.polyIterate`, `Polynomial.IsAdditive.map`,
  `Polynomial.IsAdditive.of_map`: evaluation, composition, iteration, and functoriality properties.
* `Polynomial.isAdditive_of_isQLinearized`, `Polynomial.isAdditive_iff_isQLinearized`,
  `Polynomial.IsAdditive.derivative_eq_C`: prime-characteristic equivalence with $p$-linearized
  polynomials and constant formal derivative.
* `Polynomial.IsAdditive.add_polyIterate_eq_sum_choose`,
  `Polynomial.IsAdditive.add_polyIterate_prime_pow`: binomial expansion and Freshman's dream for
  iterates of commuting additive polynomials.
* `Polynomial.isAdditive_sub_coeff_zero_of_isAdditive_comp`,
  `Polynomial.isAdditive_sub_coeff_zero_of_isAdditive_polyIterate`,
  `Polynomial.polyIterate_sub_coeff_zero_eq_of_isAdditive_polyIterate`,
  `Polynomial.exists_translation_conj_eq_add_C`: Dorey–Whaples Theorem 4 and translation conjugacy
  over `AlgebraicClosure K`.
* `Polynomial.isAdditive_X_sq_add_X_zmod_two`, `Polynomial.not_isAdditive_X_sq_add_one_zmod_two`,
  `Polynomial.isAdditive_polyIterate_two_X_sq_add_one_zmod_two`: concrete $\mathbb{Z}/2\mathbb{Z}$
  witnesses and iterate sharpness witness.

## References

* F. Dorey and G. Whaples, *Prime and composite polynomials*, J. Algebra **28** (1974), 88--101,
  Theorem 4.
* O. Ore, *On a special class of polynomials*, Trans. Amer. Math. Soc. **35** (1933), 559--584.
* D. Goss, *Basic Structures of Function Field Arithmetic*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) **35**, Springer, Berlin, 1996, Ch. 1.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics,
  Springer New York, NY, Ch. IV, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

additive polynomial, linearized polynomial, Dorey--Whaples theorem, Frobenius, polynomial iteration
-/

public section

namespace Polynomial

section AdditiveDefinition

variable {R : Type*} [CommSemiring R]

/-- A polynomial $f \in R[X]$ over a commutative semiring $R$ is *additive* if the universal
bivariate identity $f(X_0 + X_1) = f(X_0) + f(X_1)$ holds in `MvPolynomial (Fin 2) R`. -/
@[expose] def IsAdditive (f : R[X]) : Prop :=
  Polynomial.aeval (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 : MvPolynomial (Fin 2) R) f =
    Polynomial.aeval (MvPolynomial.X 0) f + Polynomial.aeval (MvPolynomial.X 1) f

/-- Explicit definitional unfolding of `Polynomial.IsAdditive`. -/
lemma isAdditive_def (f : R[X]) :
    f.IsAdditive =
      (Polynomial.aeval
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 : MvPolynomial (Fin 2) R) f =
        Polynomial.aeval (MvPolynomial.X 0) f + Polynomial.aeval (MvPolynomial.X 1) f) :=
  rfl

/-- Simp characterization of `Polynomial.IsAdditive`. -/
@[simp, grind =]
theorem isAdditive_iff (f : R[X]) :
    f.IsAdditive ↔
      Polynomial.aeval
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 : MvPolynomial (Fin 2) R) f =
        Polynomial.aeval (MvPolynomial.X 0) f + Polynomial.aeval (MvPolynomial.X 1) f :=
  Iff.rfl

/-- Evaluating an additive polynomial $f \in R[X]$ in any commutative $R$-algebra $A$ is additive:
$\mathrm{aeval}\,(x + y)\,f = \mathrm{aeval}\,x\,f + \mathrm{aeval}\,y\,f$. -/
theorem IsAdditive.aeval_add {A : Type*} [CommSemiring A] [Algebra R A]
    {f : R[X]} (hf : f.IsAdditive) (x y : A) :
    aeval (x + y) f = aeval x f + aeval y f := by
  let v : Fin 2 → A := fun i ↦ if i = 0 then x else y
  let φ : MvPolynomial (Fin 2) R →ₐ[R] A := MvPolynomial.aeval v
  have h := congrArg φ hf
  simp only [map_add, ← aeval_algHom_apply] at h
  have hv0 : φ (MvPolynomial.X 0) = x := by simp [φ, v]
  have hv1 : φ (MvPolynomial.X 1) = y := by simp [φ, v]
  rwa [hv0, hv1] at h

/-- Evaluating an additive polynomial $f \in R[X]$ on $R$ is additive:
$f(x + y) = f(x) + f(y)$. -/
theorem IsAdditive.eval_add {f : R[X]} (hf : f.IsAdditive) (x y : R) :
    f.eval (x + y) = f.eval x + f.eval y := by
  simpa only [coe_aeval_eq_eval] using hf.aeval_add x y

/-- Left composition of an additive polynomial $f \in R[X]$ distributes over addition:
$f \circ (g + h) = f \circ g + f \circ h$. -/
theorem IsAdditive.comp_add {f : R[X]} (hf : f.IsAdditive) (g h : R[X]) :
    f.comp (g + h) = f.comp g + f.comp h := by
  simpa only [comp_eq_aeval] using hf.aeval_add g h

/-- The zero polynomial is additive over any commutative semiring. -/
theorem IsAdditive.zero : (0 : R[X]).IsAdditive := by
  rw [isAdditive_iff, map_zero, map_zero, map_zero, add_zero]

/-- The indeterminate $X \in R[X]$ is additive over any commutative semiring. -/
theorem IsAdditive.X : (X : R[X]).IsAdditive := by
  rw [isAdditive_iff, aeval_X, aeval_X, aeval_X]

/-- Sums of two additive polynomials are additive. -/
theorem IsAdditive.add {f g : R[X]} (hf : f.IsAdditive) (hg : g.IsAdditive) :
    (f + g).IsAdditive := by
  rw [isAdditive_iff, map_add, map_add, map_add, hf, hg]
  abel

/-- Finite sums of additive polynomials are additive. -/
theorem IsAdditive.sum {ι : Type*} (s : Finset ι) {g : ι → R[X]}
    (hg : ∀ i ∈ s, (g i).IsAdditive) : (∑ i ∈ s, g i).IsAdditive := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Left multiplication by a constant polynomial `C a` preserves additivity. -/
theorem IsAdditive.C_mul {f : R[X]} (hf : f.IsAdditive) (a : R) : (C a * f).IsAdditive := by
  rw [isAdditive_iff, map_mul, map_mul, map_mul, aeval_C, aeval_C, aeval_C, hf, mul_add]

private lemma aeval_smul_of_natCast_coeff {M : Type*} [DistribSMul M R] (a : M)
    {x : MvPolynomial (Fin 2) R}
    (hx : ∀ n : ℕ, ∀ d : Fin 2 →₀ ℕ, ∃ k : ℕ, ((x ^ n).coeff d) = (k : R)) (f : R[X]) :
    aeval x (a • f) = a • aeval x f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [smul_add, map_add, hp, hq]
  | monomial n r =>
    rw [smul_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, aeval_C, aeval_X, MvPolynomial.algebraMap_eq]
    ext d
    obtain ⟨k, hk⟩ := hx n d
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_smul, MvPolynomial.coeff_C_mul, hk,
      mul_comm (a • r) (k : R), mul_comm r (k : R), ← nsmul_eq_mul, ← nsmul_eq_mul, smul_comm]

private lemma coeff_pow_natCast_fin_two (x : MvPolynomial (Fin 2) R)
    (hx : ∀ d : Fin 2 →₀ ℕ, ∃ k : ℕ, x.coeff d = (k : R)) (n : ℕ) (d : Fin 2 →₀ ℕ) :
    ∃ k : ℕ, ((x ^ n).coeff d) = (k : R) := by
  induction n generalizing d with
  | zero =>
    rw [pow_zero]
    classical
    rw [MvPolynomial.coeff_one]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  | succ n ih =>
    classical
    rw [pow_succ, MvPolynomial.coeff_mul]
    have hterm : ∀ p ∈ Finset.antidiagonal d,
        ∃ k : ℕ, (x ^ n).coeff p.1 * x.coeff p.2 = (k : R) := by
      rintro ⟨d₁, d₂⟩ _
      obtain ⟨k₁, hk₁⟩ := ih d₁
      obtain ⟨k₂, hk₂⟩ := hx d₂
      exact ⟨k₁ * k₂, by rw [hk₁, hk₂, Nat.cast_mul]⟩
    let k : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) → ℕ :=
      fun p ↦ if hp : p ∈ Finset.antidiagonal d then (hterm p hp).choose else 0
    refine ⟨∑ p ∈ Finset.antidiagonal d, k p, ?_⟩
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [k, hp, ↓reduceDIte]
    exact (hterm p hp).choose_spec

/-- Distributive scalar multiples of an additive polynomial are additive. -/
theorem IsAdditive.smul {M : Type*} [DistribSMul M R] {f : R[X]} (hf : f.IsAdditive) (a : M) :
    (a • f).IsAdditive := by
  have hX : ∀ i : Fin 2, ∀ d : Fin 2 →₀ ℕ,
      ∃ k : ℕ, (MvPolynomial.X i : MvPolynomial (Fin 2) R).coeff d = (k : R) := by
    intro i d
    classical
    rw [MvPolynomial.X, MvPolynomial.coeff_monomial]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  have hadd : ∀ d : Fin 2 →₀ ℕ,
      ∃ k : ℕ, (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 : MvPolynomial (Fin 2) R).coeff d =
        (k : R) := by
    intro d
    obtain ⟨k₀, hk₀⟩ := hX 0 d
    obtain ⟨k₁, hk₁⟩ := hX 1 d
    exact ⟨k₀ + k₁, by simp [hk₀, hk₁]⟩
  rw [isAdditive_iff,
    aeval_smul_of_natCast_coeff a (coeff_pow_natCast_fin_two _ hadd) f,
    aeval_smul_of_natCast_coeff a (coeff_pow_natCast_fin_two _ (hX 0)) f,
    aeval_smul_of_natCast_coeff a (coeff_pow_natCast_fin_two _ (hX 1)) f,
    ← smul_add, hf]

/-- Composition of two additive polynomials is additive. -/
theorem IsAdditive.comp {f g : R[X]} (hf : f.IsAdditive) (hg : g.IsAdditive) :
    (f.comp g).IsAdditive := by
  rw [isAdditive_iff, aeval_comp, aeval_comp, aeval_comp, hg, hf.aeval_add]

/-- Every polynomial composition iterate $f^{[n]}$ of an additive polynomial $f$ is additive. -/
theorem IsAdditive.polyIterate {f : R[X]} (hf : f.IsAdditive) (n : ℕ) :
    (f.polyIterate n).IsAdditive := by
  induction n with
  | zero => simpa only [polyIterate_zero] using IsAdditive.X
  | succ n ih => simpa only [polyIterate_succ] using hf.comp ih

private lemma mvMap_aeval_eq_aeval_map {S : Type*} [CommSemiring S] (φ : R →+* S)
    (x : MvPolynomial (Fin 2) R) (f : R[X]) :
    MvPolynomial.map φ (aeval x f) = aeval (MvPolynomial.map φ x) (f.map φ) := by
  refine map_aeval_eq_aeval_map ?_ f x
  ext r
  simp [MvPolynomial.algebraMap_eq]

/-- Pushing an additive polynomial forward along any commutative-semiring homomorphism preserves
additivity. -/
theorem IsAdditive.map {S : Type*} [CommSemiring S] (φ : R →+* S) {f : R[X]}
    (hf : f.IsAdditive) : (f.map φ).IsAdditive := by
  rw [isAdditive_iff]
  have h := congrArg (MvPolynomial.map φ) hf
  rw [map_add, mvMap_aeval_eq_aeval_map, mvMap_aeval_eq_aeval_map, mvMap_aeval_eq_aeval_map,
    map_add, MvPolynomial.map_X, MvPolynomial.map_X] at h
  exact h

/-- Additivity reflects along any injective commutative-semiring homomorphism. -/
theorem IsAdditive.of_map {S : Type*} [CommSemiring S] (φ : R →+* S)
    (hφ : Function.Injective φ) {f : R[X]} (hf : (f.map φ).IsAdditive) : f.IsAdditive := by
  rw [isAdditive_iff]
  apply MvPolynomial.map_injective φ hφ
  rw [map_add, mvMap_aeval_eq_aeval_map, mvMap_aeval_eq_aeval_map, mvMap_aeval_eq_aeval_map,
    map_add, MvPolynomial.map_X, MvPolynomial.map_X]
  exact hf

/-- In prime characteristic $p$, every $p$-power monomial $X^{p^k}$ is additive. -/
theorem IsAdditive.X_pow_prime_pow {p : ℕ} [CharP R p] (hp : p.Prime) (k : ℕ) :
    (Polynomial.X ^ p ^ k : R[X]).IsAdditive := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (MvPolynomial (Fin 2) R) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective (Fin 2) R) p
  rw [isAdditive_iff, map_pow, map_pow, map_pow, aeval_X, aeval_X, aeval_X, add_pow_char_pow]

/-- Every $p$-linearized polynomial over a commutative semiring of prime characteristic $p$ is
additive. -/
theorem isAdditive_of_isQLinearized {p : ℕ} [CharP R p] (hp : p.Prime) {f : R[X]}
    (hf : f.IsQLinearized p) : f.IsAdditive := by
  rw [as_sum_support_C_mul_X_pow f]
  refine IsAdditive.sum f.support fun m hm ↦ ?_
  obtain ⟨k, rfl⟩ := hf m (mem_support_iff.mp hm)
  exact (IsAdditive.X_pow_prime_pow hp k).C_mul (f.coeff (p ^ k))

section AlgebraRing

variable {A : Type*} [CommRing A] [Algebra R A]

/-- Evaluating an additive polynomial $f \in R[X]$ at $0$ in any commutative ring $R$-algebra $A$
gives $0$. -/
theorem IsAdditive.aeval_zero {f : R[X]} (hf : f.IsAdditive) : aeval (0 : A) f = 0 := by
  have h := hf.aeval_add (0 : A) 0
  rw [zero_add] at h
  exact left_eq_add.mp h

/-- Evaluating an additive polynomial $f \in R[X]$ commutes with negation in any commutative ring
$R$-algebra $A$. -/
theorem IsAdditive.aeval_neg {f : R[X]} (hf : f.IsAdditive) (x : A) :
    aeval (-x) f = -aeval x f := by
  apply eq_neg_of_add_eq_zero_left
  rw [← hf.aeval_add, neg_add_cancel, hf.aeval_zero]

/-- Evaluating an additive polynomial $f \in R[X]$ preserves subtraction in any commutative ring
$R$-algebra $A$. -/
theorem IsAdditive.aeval_sub {f : R[X]} (hf : f.IsAdditive) (x y : A) :
    aeval (x - y) f = aeval x f - aeval y f := by
  rw [sub_eq_add_neg, hf.aeval_add, hf.aeval_neg, ← sub_eq_add_neg]

/-- Evaluating an additive polynomial $f \in R[X]$ commutes with finite sums in any commutative
ring $R$-algebra $A$. -/
theorem IsAdditive.aeval_sum {ι : Type*} {f : R[X]} (hf : f.IsAdditive) (s : Finset ι)
    (x : ι → A) : aeval (∑ i ∈ s, x i) f = ∑ i ∈ s, aeval (x i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hf.aeval_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hf.aeval_add, ih]

end AlgebraRing

end AdditiveDefinition

section AdditiveCommRing

variable {R : Type*} [CommRing R]

/-- Negation preserves additive polynomials over any commutative ring. -/
theorem IsAdditive.neg {f : R[X]} (hf : f.IsAdditive) : (-f).IsAdditive := by
  rw [isAdditive_iff, map_neg, map_neg, map_neg, hf, neg_add]

/-- Differences of additive polynomials are additive over any commutative ring. -/
theorem IsAdditive.sub {f g : R[X]} (hf : f.IsAdditive) (hg : g.IsAdditive) :
    (f - g).IsAdditive := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Every additive polynomial over a commutative ring evaluates to $0$ at $0$. -/
theorem IsAdditive.eval_zero {f : R[X]} (hf : f.IsAdditive) : f.eval 0 = 0 := by
  simpa only [coe_aeval_eq_eval] using hf.aeval_zero (A := R)

/-- Every additive polynomial over a commutative ring has constant coefficient $0$. -/
theorem IsAdditive.coeff_zero {f : R[X]} (hf : f.IsAdditive) : f.coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero, hf.eval_zero]

/-- Evaluating an additive polynomial over a commutative ring commutes with negation. -/
theorem IsAdditive.eval_neg {f : R[X]} (hf : f.IsAdditive) (x : R) : f.eval (-x) = -f.eval x := by
  simpa only [coe_aeval_eq_eval] using hf.aeval_neg x

/-- Evaluating an additive polynomial over a commutative ring preserves subtraction. -/
theorem IsAdditive.eval_sub {f : R[X]} (hf : f.IsAdditive) (x y : R) :
    f.eval (x - y) = f.eval x - f.eval y := by
  simpa only [coe_aeval_eq_eval] using hf.aeval_sub x y

/-- Right-composing an additive polynomial over a commutative ring with $0$ gives $0$. -/
theorem IsAdditive.comp_zero {f : R[X]} (hf : f.IsAdditive) : f.comp 0 = 0 := by
  rw [Polynomial.comp_zero, hf.eval_zero, C_0]

/-- Left composition of an additive polynomial over a commutative ring commutes with negation:
$f \circ (-g) = -(f \circ g)$. -/
theorem IsAdditive.comp_neg {f : R[X]} (hf : f.IsAdditive) (g : R[X]) :
    f.comp (-g) = -f.comp g := by
  simpa only [comp_eq_aeval] using hf.aeval_neg g

/-- Left composition of an additive polynomial over a commutative ring preserves subtraction:
$f \circ (g - h) = f \circ g - f \circ h$. -/
theorem IsAdditive.comp_sub {f : R[X]} (hf : f.IsAdditive) (g h : R[X]) :
    f.comp (g - h) = f.comp g - f.comp h := by
  simpa only [comp_eq_aeval] using hf.aeval_sub g h

/-- Left composition of an additive polynomial over a commutative ring distributes over finite
sums: $f \circ \sum_{i \in s} g_i = \sum_{i \in s} f \circ g_i$. -/
theorem IsAdditive.comp_sum {ι : Type*} {f : R[X]} (hf : f.IsAdditive) (s : Finset ι)
    (g : ι → R[X]) : f.comp (∑ i ∈ s, g i) = ∑ i ∈ s, f.comp (g i) := by
  simpa only [comp_eq_aeval] using hf.aeval_sum s g

/-- Left composition of an additive polynomial over a commutative ring commutes with multiplication
by natural-number constants `C (n : R)`. -/
theorem IsAdditive.comp_natCast_mul {f : R[X]} (hf : f.IsAdditive) (n : ℕ) (g : R[X]) :
    f.comp (C (n : R) * g) = C (n : R) * f.comp g := by
  induction n with
  | zero => simp [hf.comp_zero]
  | succ n ih =>
    rw [Nat.cast_succ, C_add, C_1, add_mul, one_mul, hf.comp_add, ih, add_mul, one_mul]

private lemma coeff_aeval_add_X (f : R[X]) (d : Fin 2 →₀ ℕ) :
    (aeval (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 : MvPolynomial (Fin 2) R) f).coeff d =
      f.coeff (d 0 + d 1) * ((d 0 + d 1).choose (d 0) : R) := by
  rw [aeval_eq_sum_range]
  simp_rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ i ∈ Finset.range (f.natDegree + 1),
      (MvPolynomial.C (f.coeff i) *
        (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ i).coeff d =
      if i = d 0 + d 1 then f.coeff i * (i.choose (d 0) : R) else 0 := by
    intro i _
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_add_pow]
    simp only [Finset.mem_antidiagonal]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hlt : d 0 + d 1 < f.natDegree + 1
  · rw [Finset.sum_eq_single (d 0 + d 1)]
    · simp
    · intro i _ hi
      simp [hi]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr hlt))
  · have hge : f.natDegree < d 0 + d 1 := by omega
    rw [coeff_eq_zero_of_natDegree_lt hge, zero_mul]
    exact Finset.sum_eq_zero fun i hi ↦ by
      have hi_lt := Finset.mem_range.mp hi
      simp [show i ≠ d 0 + d 1 by omega]

private lemma coeff_aeval_X_fin_two (f : R[X]) (d : Fin 2 →₀ ℕ) {i j : Fin 2} (hij : i ≠ j) :
    (aeval (MvPolynomial.X i : MvPolynomial (Fin 2) R) f).coeff d =
      if d j = 0 then f.coeff (d i) else 0 := by
  rw [aeval_eq_sum_range]
  simp_rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial, MvPolynomial.coeff_sum]
  classical
  simp only [MvPolynomial.coeff_monomial]
  by_cases hdj : d j = 0
  · have hd_eq : ∀ k : ℕ, Finsupp.single i k = d ↔ k = d i := by
      intro k
      refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
      · have hki := congrArg (fun g : Fin 2 →₀ ℕ ↦ g i) hk
        simpa using hki
      · ext m
        rcases eq_or_ne m i with rfl | hmi
        · simp [hk]
        · have hmj : m = j := by fin_cases i <;> fin_cases j <;> fin_cases m <;> simp_all
          rw [hmj, hdj, Finsupp.single_eq_of_ne hij.symm]
    simp only [hd_eq, hdj, ↓reduceIte]
    by_cases hlt : d i < f.natDegree + 1
    · rw [Finset.sum_eq_single (d i)]
      · simp
      · intro k _ hk
        simp [hk]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr hlt))
    · have hge : f.natDegree < d i := by omega
      rw [coeff_eq_zero_of_natDegree_lt hge]
      exact Finset.sum_eq_zero fun k hk ↦ by
        have hk_lt := Finset.mem_range.mp hk
        simp [show k ≠ d i by omega]
  · simp only [hdj, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : Finsupp.single i k ≠ d := fun h ↦ by
      have hj := congrArg (fun g : Fin 2 →₀ ℕ ↦ g j) h
      rw [Finsupp.single_eq_of_ne hij.symm] at hj
      exact hdj hj.symm
    simp [hne]

end AdditiveCommRing

section CharPCharacterization

variable {R : Type*} [CommRing R] [NoZeroDivisors R]

/-- **Characterization of additive polynomials in prime characteristic**: over a commutative ring
$R$ without zero divisors of prime characteristic $p$, a polynomial $f \in R[X]$ is additive if and
only if it is $p$-linearized. -/
theorem isAdditive_iff_isQLinearized {p : ℕ} [CharP R p] (hp : p.Prime) {f : R[X]} :
    f.IsAdditive ↔ f.IsQLinearized p := by
  refine ⟨fun hf ↦ ?_, isAdditive_of_isQLinearized hp⟩
  intro m hm
  by_contra! hnot
  have hm0 : m ≠ 0 := fun h0 ↦ hm (h0 ▸ hf.coeff_zero)
  let k : ℕ := m.factorization p
  let r : ℕ := m / p ^ k
  have hpk_dvd : p ^ k ∣ m := Nat.ordProj_dvd m p
  have hm_eq : p ^ k * r = m := Nat.mul_div_cancel' hpk_dvd
  have hndvd_r : ¬ p ∣ r := fun ⟨s, hs⟩ ↦
    Nat.pow_succ_factorization_not_dvd hm0 hp ⟨s, calc
      m = p ^ k * r := hm_eq.symm
      _ = p ^ k * (p * s) := by rw [hs]
      _ = p ^ (k + 1) * s := by rw [pow_succ']; ring⟩
  have hr_ne_one : r ≠ 1 := fun h1 ↦ hnot k (by rw [← hm_eq, h1, mul_one])
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ hm0 (by rw [← hm_eq, h0, mul_zero])
  have hr_ge_two : 2 ≤ r := by omega
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hpk_lt : p ^ k < m := by
    calc p ^ k = p ^ k * 1 := (mul_one _).symm
      _ < p ^ k * r := Nat.mul_lt_mul_of_pos_left hr_ge_two hpk_pos
      _ = m := hm_eq
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 (p ^ k) + Finsupp.single 1 (m - p ^ k)
  have hd0 : d 0 = p ^ k := by simp [d]
  have hd1 : d 1 = m - p ^ k := by simp [d]
  have hcoeff := congrArg (fun q : MvPolynomial (Fin 2) R ↦ q.coeff d) hf
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_aeval_add_X,
    coeff_aeval_X_fin_two f d (by decide : (0 : Fin 2) ≠ 1),
    coeff_aeval_X_fin_two f d (by decide : (1 : Fin 2) ≠ 0),
    hd0, hd1, Nat.add_sub_cancel' hpk_lt.le, show m - p ^ k ≠ 0 by omega, ↓reduceIte,
    hpk_pos.ne', add_zero] at hcoeff
  have hchoose_zero : ((m.choose (p ^ k) : ℕ) : R) = 0 :=
    (mul_eq_zero.mp hcoeff).resolve_left hm
  have hdvd_choose : p ∣ m.choose (p ^ k) := (CharP.cast_eq_zero_iff R p _).mp hchoose_zero
  have : Fact p.Prime := ⟨hp⟩
  have hmod : (p ^ k * r).choose (p ^ k * 1) ≡ r.choose 1 [MOD p] :=
    _root_.Choose.choose_pow_mul_pow_mul_modEq_choose_nat
  rw [hm_eq, mul_one, Nat.choose_one_right] at hmod
  exact hndvd_r
    (Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdvd_choose)))

/-- Over a commutative ring without zero divisors of prime characteristic $p$, every additive
polynomial has constant formal derivative $f' = C(f_1)$. -/
theorem IsAdditive.derivative_eq_C {p : ℕ} [CharP R p] (hp : p.Prime) {f : R[X]}
    (hf : f.IsAdditive) : f.derivative = C (f.coeff 1) := by
  have hlin := (isAdditive_iff_isQLinearized hp).mp hf
  ext n
  rw [coeff_derivative, coeff_C]
  rcases n with _ | n
  · simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    by_cases hcoeff : f.coeff (n + 2) = 0
    · rw [hcoeff, zero_mul]
    · obtain ⟨i, hi⟩ := hlin (n + 2) hcoeff
      have hi0 : i ≠ 0 := by
        intro h0
        rw [h0, pow_zero] at hi
        omega
      have hdvd : p ∣ n + 2 := by
        rw [hi, ← Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0), pow_succ']
        exact dvd_mul_right p _
      have hcast : ((n + 2 : ℕ) : R) = 0 := (CharP.cast_eq_zero_iff R p _).mpr hdvd
      rw [show ((n + 1 : ℕ) : R) + 1 = ((n + 2 : ℕ) : R) by push_cast; ring, hcast, mul_zero]

end CharPCharacterization

section IterateBinomial

private lemma isAdditive_polyIterate_comm {R : Type*} [CommSemiring R] {f h : R[X]}
    (hcomm : f.comp h = h.comp f) (i j : ℕ) :
    (f.polyIterate i).comp (h.polyIterate j) = (h.polyIterate j).comp (f.polyIterate i) := by
  have hfj : ∀ n : ℕ, f.comp (h.polyIterate n) = (h.polyIterate n).comp f := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [polyIterate_succ, ← comp_assoc, hcomm, comp_assoc, ih, ← comp_assoc]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [polyIterate_succ, comp_assoc, ih, ← comp_assoc, hfj, comp_assoc, ← polyIterate_succ]

/-- **Binomial expansion for iterates of commuting additive polynomials**: over a commutative ring
$K$, if $f, h \in K[X]$ are additive and commute under composition ($f \circ h = h \circ f$), then
$(f + h)^{[n]} = \sum_{i=0}^{n} \binom{n}{i} (f^{[i]} \circ h^{[n - i]})$. -/
theorem IsAdditive.add_polyIterate_eq_sum_choose {K : Type*} [CommRing K] {f h : K[X]}
    (hf : f.IsAdditive) (hh : h.IsAdditive) (hcomm : f.comp h = h.comp f) (n : ℕ) :
    (f + h).polyIterate n =
      ∑ i ∈ Finset.range (n + 1),
        C ((n.choose i : ℕ) : K) * ((f.polyIterate i).comp (h.polyIterate (n - i))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [polyIterate_succ, add_comp, ih, hf.comp_sum, hh.comp_sum]
    have hleft :
        ∑ i ∈ Finset.range (n + 1),
          f.comp (C ((n.choose i : ℕ) : K) * (f.polyIterate i).comp (h.polyIterate (n - i))) =
        ∑ i ∈ Finset.range n,
          C ((n.choose i : ℕ) : K) * ((f.polyIterate (i + 1)).comp (h.polyIterate (n - i))) +
        f.polyIterate (n + 1) := by
      have h1 :
          ∑ i ∈ Finset.range (n + 1),
            f.comp (C ((n.choose i : ℕ) : K) * (f.polyIterate i).comp (h.polyIterate (n - i))) =
          ∑ i ∈ Finset.range (n + 1),
            C ((n.choose i : ℕ) : K) *
              ((f.polyIterate (i + 1)).comp (h.polyIterate (n - i))) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hf.comp_natCast_mul, ← comp_assoc, ← polyIterate_succ]
      rw [h1, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, C_1, one_mul, Nat.sub_self,
        polyIterate_zero, comp_X]
    have hhi : ∀ i : ℕ, h.comp (f.polyIterate i) = (f.polyIterate i).comp h := fun i ↦ by
      simpa only [polyIterate_one] using (isAdditive_polyIterate_comm hcomm i 1).symm
    have hright :
        ∑ i ∈ Finset.range (n + 1),
          h.comp (C ((n.choose i : ℕ) : K) * (f.polyIterate i).comp (h.polyIterate (n - i))) =
        ∑ i ∈ Finset.range n,
          C ((n.choose (i + 1) : ℕ) : K) *
            ((f.polyIterate (i + 1)).comp (h.polyIterate (n - i))) +
        h.polyIterate (n + 1) := by
      have h1 :
          ∑ i ∈ Finset.range (n + 1),
            h.comp (C ((n.choose i : ℕ) : K) * (f.polyIterate i).comp (h.polyIterate (n - i))) =
          ∑ i ∈ Finset.range (n + 1),
            C ((n.choose i : ℕ) : K) *
              ((f.polyIterate i).comp (h.polyIterate (n + 1 - i))) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [hh.comp_natCast_mul, ← comp_assoc, hhi i, comp_assoc, ← polyIterate_succ,
          Nat.sub_add_comm hi_le]
      rw [h1, Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, C_1, one_mul,
        Nat.sub_zero, polyIterate_zero, X_comp]
      simp_rw [Nat.succ_sub_succ_eq_sub]
    have hrhs :
        ∑ i ∈ Finset.range (n + 1 + 1),
          C (((n + 1).choose i : ℕ) : K) * ((f.polyIterate i).comp (h.polyIterate (n + 1 - i))) =
        ∑ i ∈ Finset.range n,
          C (((n + 1).choose (i + 1) : ℕ) : K) *
            ((f.polyIterate (i + 1)).comp (h.polyIterate (n - i))) +
        f.polyIterate (n + 1) + h.polyIterate (n + 1) := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, C_1, one_mul, Nat.sub_self,
        polyIterate_zero, comp_X]
      conv_lhs =>
        arg 1
        rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, C_1, one_mul,
          Nat.sub_zero, polyIterate_zero, X_comp]
      simp_rw [Nat.succ_sub_succ_eq_sub]
      abel
    rw [hleft, hright, hrhs]
    have hshift :
        ∑ i ∈ Finset.range n,
          C ((n.choose i : ℕ) : K) * ((f.polyIterate (i + 1)).comp (h.polyIterate (n - i))) +
        ∑ i ∈ Finset.range n,
          C ((n.choose (i + 1) : ℕ) : K) *
            ((f.polyIterate (i + 1)).comp (h.polyIterate (n - i))) =
        ∑ i ∈ Finset.range n,
          C (((n + 1).choose (i + 1) : ℕ) : K) *
            ((f.polyIterate (i + 1)).comp (h.polyIterate (n - i))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Nat.choose_succ_succ, Nat.succ_eq_add_one, Nat.cast_add, C_add, add_mul]
    calc (∑ i ∈ Finset.range n,
            C ((n.choose i : ℕ) : K) * ((f.polyIterate (i + 1)).comp (h.polyIterate (n - i))) +
          f.polyIterate (n + 1)) +
        (∑ i ∈ Finset.range n,
            C ((n.choose (i + 1) : ℕ) : K) *
              ((f.polyIterate (i + 1)).comp (h.polyIterate (n - i))) +
          h.polyIterate (n + 1))
        = (∑ i ∈ Finset.range n,
              C ((n.choose i : ℕ) : K) * ((f.polyIterate (i + 1)).comp (h.polyIterate (n - i))) +
            ∑ i ∈ Finset.range n,
              C ((n.choose (i + 1) : ℕ) : K) *
                ((f.polyIterate (i + 1)).comp (h.polyIterate (n - i)))) +
          f.polyIterate (n + 1) + h.polyIterate (n + 1) := by abel
      _ = _ := by rw [hshift]

/-- **Freshman's dream for iterates of commuting additive polynomials**: in prime characteristic
$p$, if $f, h \in K[X]$ are additive and commute under composition, then
$(f + h)^{[p^k]} = f^{[p^k]} + h^{[p^k]}$ for every $k \in \mathbb{N}$. -/
theorem IsAdditive.add_polyIterate_prime_pow {K : Type*} [CommRing K] {p : ℕ} [CharP K p]
    {f h : K[X]} (hf : f.IsAdditive) (hh : h.IsAdditive) (hcomm : f.comp h = h.comp f)
    (hp : p.Prime) (k : ℕ) :
    (f + h).polyIterate (p ^ k) = f.polyIterate (p ^ k) + h.polyIterate (p ^ k) := by
  rw [hf.add_polyIterate_eq_sum_choose hh hcomm]
  set m := p ^ k
  have hpos : 0 < m := pow_pos hp.pos k
  have h1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hpos).symm
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, C_1, one_mul, Nat.sub_self,
    polyIterate_zero, comp_X]
  conv_lhs =>
    arg 1
    rw [h1, Finset.sum_range_succ']
  rw [← h1, Nat.choose_zero_right, Nat.cast_one, C_1, one_mul, Nat.sub_zero, polyIterate_zero,
    X_comp]
  have hmid : ∑ i ∈ Finset.range (m - 1),
      C ((m.choose (i + 1) : ℕ) : K) *
        ((f.polyIterate (i + 1)).comp (h.polyIterate (m - (i + 1)))) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_lt : i + 1 < m := by
      have := Finset.mem_range.mp hi
      omega
    have hdvd : p ∣ m.choose (i + 1) :=
      hp.dvd_choose_pow (Nat.succ_pos i).ne' hi_lt.ne
    rw [(CharP.cast_eq_zero_iff K p _).mpr hdvd, C_0, zero_mul]
  rw [hmid, zero_add, add_comm]

end IterateBinomial

section DoreyWhaples

/-- The additive polynomial $a_V(X) = \prod_{v \in V} (X - v)$ of a finite additive subgroup $V$
of a field $K$ is additive in the sense of `Polynomial.IsAdditive`. -/
theorem isAdditive_additivePolynomial {K : Type*} [Field K] (V : AddSubgroup K) [Fintype V] :
    V.additivePolynomial.IsAdditive := by
  rw [isAdditive_iff]
  exact V.aeval_additivePolynomial_add (MvPolynomial.X 0) (MvPolynomial.X 1)

/-- In a commutative ring $R$ without zero divisors of prime characteristic $p$, if $f^p$ is
additive then $f$ is additive. -/
theorem IsAdditive.of_pow_prime {R : Type*} [CommRing R] [NoZeroDivisors R] {p : ℕ} [CharP R p]
    (hp : p.Prime) {f : R[X]} (hf : (f ^ p).IsAdditive) : f.IsAdditive := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (MvPolynomial (Fin 2) R) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective (Fin 2) R) p
  rw [isAdditive_iff] at hf ⊢
  rw [map_pow, map_pow, map_pow, ← add_pow_char] at hf
  set a := aeval (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 : MvPolynomial (Fin 2) R) f
  set b := aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) f +
    aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) f
  have hsub : (a - b) ^ p = 0 := by
    have hpow : a ^ p = b ^ p + (a - b) ^ p := by
      rw [← add_pow_char, add_sub_cancel]
    rw [hf] at hpow
    exact add_eq_left.mp hpow.symm
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)

private lemma isAdditive_comp_contract_left {L : Type*} [Field L] {p : ℕ} [CharP L p]
    (hp : p.Prime) {G H : L[X]} (hGH : (G.comp (contract p H)).comp (X ^ p) = G.comp H)
    (hadd : (G.comp H).IsAdditive) : (G.comp (contract p H)).IsAdditive := by
  rw [← hGH] at hadd
  have hlin := (isAdditive_iff_isQLinearized hp).mp hadd
  refine isAdditive_of_isQLinearized hp fun m hm ↦ ?_
  have hexp : expand L p (G.comp (contract p H)) = (G.comp (contract p H)).comp (X ^ p) := rfl
  have hcm : (expand L p (G.comp (contract p H))).coeff (p * m) ≠ 0 := by
    rw [mul_comm, coeff_expand_mul hp.pos]
    exact hm
  rw [hexp] at hcm
  obtain ⟨i, hi⟩ := hlin (p * m) hcm
  rcases i with _ | i
  · exfalso
    rw [pow_zero] at hi
    have h1 : p = 1 := Nat.eq_one_of_mul_eq_one_right hi
    exact hp.ne_one h1
  · rw [pow_succ'] at hi
    exact ⟨i, mul_left_cancel₀ hp.ne_zero hi⟩

private lemma isAdditive_sub_coeff_zero_case_separable {L : Type*} [Field L] [IsAlgClosed L]
    {p : ℕ} [CharP L p] (hp : p.Prime) {G H : L[X]} (hG : 1 ≤ G.natDegree)
    (hH : 1 ≤ H.natDegree) (hG_deriv : G.derivative ≠ 0) (hH_deriv : H.derivative ≠ 0)
    (hGH : (G.comp H).IsAdditive) : (H - C (H.coeff 0)).IsAdditive := by
  classical
  -- Step 1: Recenter `H₀ := H - H(0)` and `G₀ := G(X + H(0))` so `A = G₀ ∘ H₀` is separable.
  let H₀ : L[X] := H - C (H.coeff 0)
  let G₀ : L[X] := G.comp (X + C (H.coeff 0))
  let A : L[X] := G.comp H
  have hH₀_coeff : H₀.coeff 0 = 0 := by simp [H₀]
  have hH₀_eval : H₀.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero, hH₀_coeff]
  have hH₀_deg : H₀.natDegree = H.natDegree := natDegree_sub_C
  have hH₀_pos : 1 ≤ H₀.natDegree := hH₀_deg ▸ hH
  have hH₀_ne : H₀ ≠ 0 := ne_zero_of_natDegree_gt (n := 0) hH₀_pos
  have hG₀_deg : G₀.natDegree = G.natDegree := by simp [G₀, natDegree_comp]
  have hG₀_pos : 1 ≤ G₀.natDegree := hG₀_deg ▸ hG
  have hA_eq : G₀.comp H₀ = A := by
    rw [show G₀ = G.comp (X + C (H.coeff 0)) from rfl, comp_assoc, add_comp, X_comp, C_comp]
    simp [H₀, A]
  have hA_deg : A.natDegree = G₀.natDegree * H₀.natDegree := by
    rw [← hA_eq, natDegree_comp]
  have hA_pos : 1 ≤ A.natDegree := by
    rw [hA_deg]
    exact Nat.mul_pos hG₀_pos hH₀_pos
  have hA_ne : A ≠ 0 := ne_zero_of_natDegree_gt (n := 0) hA_pos
  have hA_deriv_ne : A.derivative ≠ 0 := by
    change (G.comp H).derivative ≠ 0
    rw [derivative_comp]
    exact mul_ne_zero hH_deriv ((comp_eq_zero_iff_of_natDegree_pos hH).not.mpr hG_deriv)
  have hA_deriv : A.derivative = C (A.coeff 1) := hGH.derivative_eq_C hp
  have hA1_ne : A.coeff 1 ≠ 0 := by
    intro h0
    rw [h0, C_0] at hA_deriv
    exact hA_deriv_ne hA_deriv
  have hA_sep : A.Separable := by
    rw [separable_def, hA_deriv]
    exact ⟨0, C (A.coeff 1)⁻¹, by simp [← C_mul, hA1_ne]⟩
  -- Step 2: Form the finite root subgroup `V = ker(A)` and translation-stabilizer `W ≤ V` of `H₀`.
  let V : AddSubgroup L :=
    { carrier := {x : L | A.eval x = 0}
      zero_mem' := hGH.eval_zero
      add_mem' := fun {x y} hx hy ↦ by
        change A.eval x = 0 at hx
        change A.eval y = 0 at hy
        change A.eval (x + y) = 0
        rw [hGH.eval_add, hx, hy, add_zero]
      neg_mem' := fun {x} hx ↦ by
        change A.eval x = 0 at hx
        change A.eval (-x) = 0
        rw [hGH.eval_neg, hx, neg_zero] }
  have hmemV : ∀ x : L, x ∈ V ↔ x ∈ A.roots.toFinset := fun x ↦ by
    simp [V, mem_roots hA_ne]
  let eV : V ≃ A.roots.toFinset := Equiv.subtypeEquivRight hmemV
  let instV : Fintype V := Fintype.ofEquiv A.roots.toFinset eV.symm
  have hcardV : Fintype.card V = A.natDegree := by
    rw [Fintype.card_congr eV, Fintype.card_coe,
      Multiset.toFinset_card_of_nodup (nodup_roots hA_sep), IsAlgClosed.card_roots_eq_natDegree]
  let W : AddSubgroup L :=
    { carrier := {v : L | v ∈ V ∧ H₀.comp (X + C v) = H₀}
      zero_mem' := ⟨V.zero_mem, by simp⟩
      add_mem' := fun {u v} hu hv ↦ by
        refine ⟨V.add_mem hu.1 hv.1, ?_⟩
        have hXuv : X + C (u + v) = (X + C u).comp (X + C v) := by
          simp [C_add, add_assoc, add_comm u v]
        rw [hXuv, ← comp_assoc, hu.2, hv.2]
      neg_mem' := fun {v} hv ↦ by
        refine ⟨V.neg_mem hv.1, ?_⟩
        have hXvv : (X + C v).comp (X + C (-v)) = X := by simp [C_neg]
        calc H₀.comp (X + C (-v)) = (H₀.comp (X + C v)).comp (X + C (-v)) := by rw [hv.2]
          _ = H₀.comp ((X + C v).comp (X + C (-v))) := comp_assoc _ _ _
          _ = H₀ := by rw [hXvv, comp_X] }
  let Wfin : Finset L := A.roots.toFinset.filter (fun v ↦ H₀.comp (X + C v) = H₀)
  have hmemW : ∀ v : L, v ∈ W ↔ v ∈ Wfin := fun v ↦ by
    simp [W, Wfin, hmemV]
  let eW : W ≃ Wfin := Equiv.subtypeEquivRight hmemW
  let instW : Fintype W := Fintype.ofEquiv Wfin eW.symm
  -- Step 3: Bound `|W| ≤ deg H₀` since every `w ∈ W` is a root of `H₀`.
  have hW_le_H₀ : Fintype.card W ≤ H₀.natDegree := by
    have hsub : Wfin ⊆ H₀.roots.toFinset := by
      intro w hw
      have hw' := (hmemW w).mpr hw
      have hroot : H₀.eval w = 0 := by
        have hev := congrArg (fun p : L[X] ↦ p.eval 0) hw'.2
        simpa [eval_comp, hH₀_eval] using hev
      exact Multiset.mem_toFinset.mpr ((mem_roots hH₀_ne).mpr hroot)
    rw [Fintype.card_congr eW, Fintype.card_coe]
    exact (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le H₀.roots).trans (Polynomial.card_roots' H₀))
  -- Step 4: Bound `|V| ≤ deg G₀ · |W|` via `v ↦ H₀(X + v)` into roots of `G₀(Y) - A(X)`.
  let Q : (L[X])[X] := G₀.map C - C A
  have hQ_deg : Q.natDegree = G₀.natDegree := by
    have hCinj : Function.Injective (C : L →+* L[X]) := C_injective
    have hmap_deg : (G₀.map C).natDegree = G₀.natDegree :=
      natDegree_map_eq_of_injective hCinj G₀
    rw [show Q = G₀.map C - C A from rfl, natDegree_sub_C, hmap_deg]
  have hQ_ne : Q ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (hQ_deg ▸ hG₀_pos)
  let φ : V → L[X] := fun v ↦ H₀.comp (X + C (v : L))
  have hφ_mem : ∀ v : V, φ v ∈ Q.roots.toFinset := by
    intro v
    rw [Multiset.mem_toFinset, mem_roots hQ_ne, IsRoot.def]
    simp only [Q, eval_sub, eval_C, eval_map, φ]
    have hG₀H₀ : eval₂ C (H₀.comp (X + C (v : L))) G₀ =
        (G₀.comp H₀).comp (X + C (v : L)) := by
      change G₀.comp (H₀.comp (X + C (v : L))) = (G₀.comp H₀).comp (X + C (v : L))
      exact (comp_assoc _ _ _).symm
    rw [hG₀H₀, hA_eq]
    have hv0 : A.eval (v : L) = 0 := v.2
    rw [hGH.comp_add, comp_X, comp_C, hv0, C_0, add_zero, sub_self]
  have hfib : ∀ r : L[X],
      (Finset.univ.filter fun v : V ↦ φ v = r).card ≤ Fintype.card W := by
    intro r
    by_cases hne : (Finset.univ.filter fun v : V ↦ φ v = r).Nonempty
    · obtain ⟨v₀, hv₀⟩ := hne
      have hv₀_eq : φ v₀ = r := (Finset.mem_filter.mp hv₀).2
      let f_inj : {v : V // v ∈ Finset.univ.filter fun v : V ↦ φ v = r} → W := fun v ↦
        ⟨(v.1 : L) - (v₀ : L), by
          refine ⟨V.sub_mem v.1.2 v₀.2, ?_⟩
          have hv_eq : φ v.1 = φ v₀ := ((Finset.mem_filter.mp v.2).2).trans hv₀_eq.symm
          have hsubX : X + C ((v.1 : L) - (v₀ : L)) =
              (X + C (v.1 : L)).comp (X + C (-(v₀ : L))) := by
            rw [add_comp, X_comp, C_comp, C_sub, C_neg]
            ring
          have hX0 : (X + C (v₀ : L)).comp (X + C (-(v₀ : L))) = X := by simp [C_neg]
          calc H₀.comp (X + C ((v.1 : L) - (v₀ : L)))
              = (φ v.1).comp (X + C (-(v₀ : L))) := by rw [hsubX, ← comp_assoc]
            _ = (φ v₀).comp (X + C (-(v₀ : L))) := by rw [hv_eq]
            _ = H₀.comp ((X + C (v₀ : L)).comp (X + C (-(v₀ : L)))) := comp_assoc _ _ _
            _ = H₀ := by rw [hX0, comp_X]⟩
      have hf_inj : Function.Injective f_inj := by
        intro v₁ v₂ h12
        have heq := congrArg Subtype.val h12
        dsimp [f_inj] at heq
        exact Subtype.ext (Subtype.ext (sub_left_inj.mp heq))
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f_inj hf_inj
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hH₀_le_W : H₀.natDegree ≤ Fintype.card W := by
    have hsum : Fintype.card V =
        ∑ r ∈ Q.roots.toFinset, (Finset.univ.filter fun v : V ↦ φ v = r).card :=
      Finset.card_eq_sum_card_fiberwise (fun v _ ↦ hφ_mem v)
    have hle_mul : Fintype.card V ≤ Q.roots.toFinset.card * Fintype.card W := by
      rw [hsum]
      calc ∑ r ∈ Q.roots.toFinset, (Finset.univ.filter fun v : V ↦ φ v = r).card
          ≤ ∑ _r ∈ Q.roots.toFinset, Fintype.card W := Finset.sum_le_sum fun r _ ↦ hfib r
        _ = Q.roots.toFinset.card * Fintype.card W := by
          rw [Finset.sum_const, smul_eq_mul]
    have hQ_card : Q.roots.toFinset.card ≤ G₀.natDegree := by
      rw [← hQ_deg]
      exact (Multiset.toFinset_card_le Q.roots).trans (Polynomial.card_roots' Q)
    have hmul_le : G₀.natDegree * H₀.natDegree ≤ G₀.natDegree * Fintype.card W := by
      calc G₀.natDegree * H₀.natDegree = Fintype.card V := by rw [hcardV, hA_deg]
        _ ≤ Q.roots.toFinset.card * Fintype.card W := hle_mul
        _ ≤ G₀.natDegree * Fintype.card W := Nat.mul_le_mul_right _ hQ_card
    exact Nat.le_of_mul_le_mul_left hmul_le (Nat.zero_lt_of_lt hG₀_pos)
  -- Step 5: Deduce `|W| = deg H₀`, so `H₀ = c · a_W` is additive.
  have hcardW : Fintype.card W = H₀.natDegree := le_antisymm hW_le_H₀ hH₀_le_W
  have hdvd : W.additivePolynomial ∣ H₀ := by
    let emb : W ↪ L := ⟨Subtype.val, Subtype.val_injective⟩
    have hW_prod : W.additivePolynomial =
        ((Finset.univ.map emb).val.map fun x : L ↦ X - C x).prod := by
      rw [AddSubgroup.additivePolynomial_eq_prod, ← Finset.prod_eq_multiset_prod, Finset.prod_map]
      rfl
    rw [hW_prod, Multiset.prod_X_sub_C_dvd_iff_le_roots hH₀_ne,
      Multiset.le_iff_subset (Finset.nodup _)]
    intro x hx
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.mp hx
    rw [mem_roots hH₀_ne, IsRoot.def]
    have hev := congrArg (fun p : L[X] ↦ p.eval 0) w.2.2
    simpa [emb, eval_comp, hH₀_eval] using hev
  obtain ⟨R₀, hR₀⟩ := hdvd
  have hR₀_ne : R₀ ≠ 0 := right_ne_zero_of_mul (hR₀ ▸ hH₀_ne)
  have hR₀_deg : R₀.natDegree = 0 := by
    have hdeg := congrArg natDegree hR₀
    rw [W.monic_additivePolynomial.natDegree_mul' hR₀_ne, W.natDegree_additivePolynomial,
      hcardW] at hdeg
    omega
  rw [eq_C_of_natDegree_eq_zero hR₀_deg, mul_comm] at hR₀
  change H₀.IsAdditive
  rw [hR₀]
  exact (isAdditive_additivePolynomial W).C_mul (R₀.coeff 0)

private lemma isAdditive_sub_coeff_zero_of_isAlgClosed {L : Type*} [Field L] [IsAlgClosed L]
    {p : ℕ} [CharP L p] (hp : p.Prime) :
    ∀ d : ℕ, ∀ G H : L[X], (G.comp H).natDegree ≤ d →
      1 ≤ G.natDegree → 1 ≤ H.natDegree → (G.comp H).IsAdditive →
      (H - C (H.coeff 0)).IsAdditive := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro G H hdeg hG hH hGH
    by_cases hH_deriv : H.derivative = 0
    -- Step 1: When `H' = 0`, contract `H = H₁(X^p)` and apply IH to `(G, H₁)`.
    · let H₁ : L[X] := contract p H
      have hexp : H₁.comp (X ^ p) = H := by
        rw [← expand_eq_comp_X_pow]
        exact expand_contract p hH_deriv hp.ne_zero
      have hH_deg : H.natDegree = H₁.natDegree * p := by
        rw [← hexp, ← expand_eq_comp_X_pow, natDegree_expand]
      have hH₁_pos : 1 ≤ H₁.natDegree := by
        by_contra! h0
        have h0' : H₁.natDegree = 0 := by omega
        rw [h0', zero_mul] at hH_deg
        omega
      have hGH₁_eq : (G.comp H₁).comp (X ^ p) = G.comp H := by
        rw [comp_assoc, hexp]
      have hGH₁_add : (G.comp H₁).IsAdditive :=
        isAdditive_comp_contract_left hp hGH₁_eq hGH
      have hGH₁_lt : (G.comp H₁).natDegree < (G.comp H).natDegree := by
        rw [natDegree_comp, natDegree_comp, hH_deg]
        have hmul_pos : 0 < G.natDegree * H₁.natDegree :=
          Nat.mul_pos (Nat.zero_lt_of_lt hG) (Nat.zero_lt_of_lt hH₁_pos)
        calc G.natDegree * H₁.natDegree = (G.natDegree * H₁.natDegree) * 1 := (mul_one _).symm
          _ < (G.natDegree * H₁.natDegree) * p := Nat.mul_lt_mul_of_pos_left hp.one_lt hmul_pos
          _ = G.natDegree * (H₁.natDegree * p) := by ring
      have hH₁_sub := ih (G.comp H₁).natDegree (lt_of_lt_of_le hGH₁_lt hdeg) G H₁ le_rfl hG
        hH₁_pos hGH₁_add
      have hH_coeff : H.coeff 0 = H₁.coeff 0 := by
        rw [← hexp, ← expand_eq_comp_X_pow]
        simpa using coeff_expand_mul (R := L) hp.pos H₁ 0
      have hH_sub_eq : H - C (H.coeff 0) = (H₁ - C (H₁.coeff 0)).comp (X ^ p) := by
        rw [sub_comp, C_comp, hH_coeff, hexp]
      rw [hH_sub_eq]
      exact hH₁_sub.comp (by simpa only [pow_one] using IsAdditive.X_pow_prime_pow hp 1)
    -- Step 2: When `G' = 0`, extract a `p`-th root `G = G₁^p` over `L` and apply IH to `(G₁, H)`.
    · by_cases hG_deriv : G.derivative = 0
      · let G₀ : L[X] := contract p G
        have hexp : expand L p G₀ = G := expand_contract p hG_deriv hp.ne_zero
        let r : ℕ → L := fun i ↦ (IsAlgClosed.exists_pow_nat_eq (G₀.coeff i) hp.pos).choose
        have hr_pow : ∀ i : ℕ, (r i) ^ p = G₀.coeff i := fun i ↦
          (IsAlgClosed.exists_pow_nat_eq (G₀.coeff i) hp.pos).choose_spec
        let G₁ : L[X] := ∑ i ∈ G₀.support, monomial i (r i)
        have hG₁_pow : G₁ ^ p = G := by
          have : Fact p.Prime := ⟨hp⟩
          rw [← hexp, expand_eq_sum]
          change (∑ i ∈ G₀.support, monomial i (r i)) ^ p =
            ∑ i ∈ G₀.support, C (G₀.coeff i) * (X ^ p) ^ i
          rw [sum_pow_char]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← C_mul_X_pow_eq_monomial, mul_pow, ← C_pow, hr_pow i, ← pow_mul, mul_comm i p,
            pow_mul]
        have hG_deg : G.natDegree = p * G₁.natDegree := by
          rw [← hG₁_pow, natDegree_pow]
        have hG₁_pos : 1 ≤ G₁.natDegree := by
          by_contra! h0
          have h0' : G₁.natDegree = 0 := by omega
          rw [h0', mul_zero] at hG_deg
          omega
        have hG₁H_pow : (G₁.comp H) ^ p = G.comp H := by
          rw [← pow_comp, hG₁_pow]
        have hG₁H_add : (G₁.comp H).IsAdditive :=
          IsAdditive.of_pow_prime hp (hG₁H_pow.symm ▸ hGH)
        have hG₁H_lt : (G₁.comp H).natDegree < (G.comp H).natDegree := by
          rw [natDegree_comp, natDegree_comp, hG_deg]
          have hmul_pos : 0 < G₁.natDegree * H.natDegree :=
            Nat.mul_pos (Nat.zero_lt_of_lt hG₁_pos) (Nat.zero_lt_of_lt hH)
          calc G₁.natDegree * H.natDegree = 1 * (G₁.natDegree * H.natDegree) := (one_mul _).symm
            _ < p * (G₁.natDegree * H.natDegree) := Nat.mul_lt_mul_of_pos_right hp.one_lt hmul_pos
            _ = p * G₁.natDegree * H.natDegree := by ring
        exact ih (G₁.comp H).natDegree (lt_of_lt_of_le hG₁H_lt hdeg) G₁ H le_rfl hG₁_pos hH
          hG₁H_add
      · exact isAdditive_sub_coeff_zero_case_separable hp hG hH hG_deriv hH_deriv hGH

/-- **Dorey–Whaples Theorem 4 (composition form)**: over a field $K$ of prime characteristic $p$,
if $G, H \in K[X]$ both have positive degree ($\mathrm{natDegree} \ge 1$) and $G \circ H$ is
additive, then $H - H(0)$ is additive. -/
theorem isAdditive_sub_coeff_zero_of_isAdditive_comp {K : Type*} [Field K] {p : ℕ} [CharP K p]
    (hp : p.Prime) {G H : K[X]} (hG : 1 ≤ G.natDegree) (hH : 1 ≤ H.natDegree)
    (hGH : (G.comp H).IsAdditive) : (H - C (H.coeff 0)).IsAdditive := by
  let ι := algebraMap K (AlgebraicClosure K)
  have hinj : Function.Injective ι := RingHom.injective ι
  have haddL := isAdditive_sub_coeff_zero_of_isAlgClosed hp ((G.map ι).comp (H.map ι)).natDegree
    (G.map ι) (H.map ι) le_rfl
    (by simpa only [natDegree_map_eq_of_injective hinj] using hG)
    (by simpa only [natDegree_map_eq_of_injective hinj] using hH)
    (by rw [← map_comp]; exact hGH.map ι)
  apply IsAdditive.of_map ι hinj
  simpa only [Polynomial.map_sub, map_C, coeff_map] using haddL

/-- **Dorey–Whaples Theorem 4 (iterate form)**: over a field $K$ of prime characteristic $p$, if
$f \in K[X]$ has positive degree ($\mathrm{natDegree}(f) \ge 1$) and its $r$-th iterate $f^{[r]}$
($r \ge 1$) is additive, then $f - f(0)$ is additive. -/
theorem isAdditive_sub_coeff_zero_of_isAdditive_polyIterate {K : Type*} [Field K] {p : ℕ}
    [CharP K p] (hp : p.Prime) {f : K[X]} {r : ℕ} (hf : 1 ≤ f.natDegree) (hr : 1 ≤ r)
    (hfr : (f.polyIterate r).IsAdditive) : (f - C (f.coeff 0)).IsAdditive := by
  have hr1 : (r - 1) + 1 = r := Nat.sub_add_cancel hr
  rw [← hr1, polyIterate_succ_right] at hfr
  have hG : 1 ≤ (f.polyIterate (r - 1)).natDegree := by
    rw [natDegree_polyIterate]
    exact Nat.one_le_pow (r - 1) f.natDegree (Nat.zero_lt_of_lt hf)
  exact isAdditive_sub_coeff_zero_of_isAdditive_comp hp hG hf hfr

private lemma polyIterate_add_C_eq_polyIterate_add_C_coeff_zero {R : Type*} [CommRing R]
    {f₀ : R[X]} (hf₀ : f₀.IsAdditive) (c : R) (n : ℕ) :
    (f₀ + C c).polyIterate n = f₀.polyIterate n + C (((f₀ + C c).polyIterate n).coeff 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : (f₀ + C c).polyIterate (n + 1) =
        f₀.polyIterate (n + 1) + C (f₀.eval (((f₀ + C c).polyIterate n).coeff 0) + c) := by
      conv_lhs => rw [polyIterate_succ, ih]
      rw [add_comp, C_comp, hf₀.comp_add, comp_C, ← polyIterate_succ, C_add, add_assoc]
    have h0 : ((f₀ + C c).polyIterate (n + 1)).coeff 0 =
        f₀.eval (((f₀ + C c).polyIterate n).coeff 0) + c := by
      have hc := congrArg (fun p : R[X] ↦ p.coeff 0) hstep
      simpa only [coeff_add, (hf₀.polyIterate (n + 1)).coeff_zero, zero_add, coeff_C_zero] using hc
    rw [← h0] at hstep
    exact hstep

/-- Over a field $K$ of prime characteristic $p$, if $f \in K[X]$ has $\mathrm{natDegree}(f) \ge 1$
and $f^{[r]}$ ($r \ge 1$) is additive, then $(f - f(0))^{[r]} = f^{[r]}$. -/
theorem polyIterate_sub_coeff_zero_eq_of_isAdditive_polyIterate {K : Type*} [Field K] {p : ℕ}
    [CharP K p] (hp : p.Prime) {f : K[X]} {r : ℕ} (hf : 1 ≤ f.natDegree) (hr : 1 ≤ r)
    (hfr : (f.polyIterate r).IsAdditive) :
    (f - C (f.coeff 0)).polyIterate r = f.polyIterate r := by
  have hf₀ : (f - C (f.coeff 0)).IsAdditive :=
    isAdditive_sub_coeff_zero_of_isAdditive_polyIterate hp hf hr hfr
  have heq : f = (f - C (f.coeff 0)) + C (f.coeff 0) := (sub_add_cancel f (C (f.coeff 0))).symm
  have hid := polyIterate_add_C_eq_polyIterate_add_C_coeff_zero hf₀ (f.coeff 0) r
  rw [← heq, hfr.coeff_zero, C_0, add_zero] at hid
  exact hid.symm

/-- Conjugation by translation $X \mapsto X + \delta$ swaps forward and reverse directions:
$(X - \delta) \circ P \circ (X + \delta) = Q \iff (X + \delta) \circ Q \circ (X - \delta) = P$. -/
theorem translation_conj_eq_iff {R : Type*} [CommRing R] (P Q : R[X]) (δ : R) :
    (X - C δ).comp (P.comp (X + C δ)) = Q ↔ (X + C δ).comp (Q.comp (X - C δ)) = P := by
  have h1 : (X + C δ).comp (X - C δ) = X := by simp
  have h2 : (X - C δ).comp (X + C δ) = X := by simp
  constructor
  · rintro rfl
    rw [← comp_assoc, ← comp_assoc, h1, X_comp, comp_assoc, h1, comp_X]
  · rintro rfl
    rw [← comp_assoc, ← comp_assoc, h2, X_comp, comp_assoc, h2, comp_X]

/-- Over an algebraically closed field $K$, any additive polynomial $f \in K[X]$ of degree
$\ge 2$ is translation-conjugate to $f + \gamma$ for every $\gamma \in K$: there exists
$\delta \in K$ with $(X - \delta) \circ f \circ (X + \delta) = f + \gamma$. -/
theorem exists_translation_conj_eq_add_C_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    {f : K[X]} (hf : f.IsAdditive) (hdeg : 2 ≤ f.natDegree) (γ : K) :
    ∃ δ : K, (X - C δ).comp (f.comp (X + C δ)) = f + C γ := by
  have hlt : (X + C γ : K[X]).natDegree < f.natDegree := by
    rw [natDegree_X_add_C γ]
    omega
  have hdeg_sub : (f - (X + C γ)).natDegree = f.natDegree :=
    natDegree_sub_eq_left_of_natDegree_lt hlt
  have hne0 : (f - (X + C γ)).degree ≠ 0 := by
    intro h0
    have := natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
    omega
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_root (f - (X + C γ)) hne0
  refine ⟨δ, ?_⟩
  have hev : f.eval δ - δ = γ := by
    simp only [IsRoot.def, eval_sub, eval_add, eval_X, eval_C] at hδ
    linear_combination hδ
  rw [hf.comp_add, comp_X, comp_C, sub_comp, X_comp, C_comp, add_sub_assoc, ← C_sub, hev]

/-- Symmetric translation-conjugacy over an algebraically closed field $K$: for any additive
polynomial $f \in K[X]$ of degree $\ge 2$ and $\gamma \in K$, there exists $\delta \in K$ with
$(X + \delta) \circ (f + \gamma) \circ (X - \delta) = f$. -/
theorem exists_translation_conj_add_C_eq_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    {f : K[X]} (hf : f.IsAdditive) (hdeg : 2 ≤ f.natDegree) (γ : K) :
    ∃ δ : K, (X + C δ).comp ((f + C γ).comp (X - C δ)) = f := by
  obtain ⟨δ, hδ⟩ := exists_translation_conj_eq_add_C_of_isAlgClosed hf hdeg γ
  exact ⟨δ, (translation_conj_eq_iff f (f + C γ) δ).mp hδ⟩

/-- Over any field $K$, any additive polynomial $f \in K[X]$ of degree $\ge 2$ becomes
translation-conjugate to $f + \gamma$ over `AlgebraicClosure K`: there exists
$\delta \in \overline{K}$ with $(X - \delta) \circ f \circ (X + \delta) = f + \gamma$. -/
theorem exists_translation_conj_eq_add_C {K : Type*} [Field K] {f : K[X]} (hf : f.IsAdditive)
    (hdeg : 2 ≤ f.natDegree) (γ : K) :
    ∃ δ : AlgebraicClosure K,
      (X - C δ).comp ((f.map (algebraMap K (AlgebraicClosure K))).comp (X + C δ)) =
        (f + C γ).map (algebraMap K (AlgebraicClosure K)) := by
  let ι := algebraMap K (AlgebraicClosure K)
  have hdeg' : 2 ≤ (f.map ι).natDegree := by
    rwa [natDegree_map_eq_of_injective (RingHom.injective ι)]
  obtain ⟨δ, hδ⟩ := exists_translation_conj_eq_add_C_of_isAlgClosed (hf.map ι) hdeg' (ι γ)
  refine ⟨δ, ?_⟩
  simpa only [Polynomial.map_add, map_C] using hδ

/-- Symmetric translation-conjugacy over `AlgebraicClosure K`: there exists
$\delta \in \overline{K}$ with $(X + \delta) \circ (f + \gamma) \circ (X - \delta) = f$. -/
theorem exists_translation_conj_add_C_eq {K : Type*} [Field K] {f : K[X]} (hf : f.IsAdditive)
    (hdeg : 2 ≤ f.natDegree) (γ : K) :
    ∃ δ : AlgebraicClosure K,
      (X + C δ).comp (((f + C γ).map (algebraMap K (AlgebraicClosure K))).comp (X - C δ)) =
        f.map (algebraMap K (AlgebraicClosure K)) := by
  obtain ⟨δ, hδ⟩ := exists_translation_conj_eq_add_C hf hdeg γ
  exact ⟨δ, (translation_conj_eq_iff _ _ δ).mp hδ⟩

end DoreyWhaples

section Witnesses

/-- Concrete positive witness over $\mathbb{F}_2$: $X^2 + X \in (\mathbb{Z}/2\mathbb{Z})[X]$ is
additive. -/
theorem isAdditive_X_sq_add_X_zmod_two : (X ^ 2 + X : (ZMod 2)[X]).IsAdditive := by
  have h2 : (X ^ 2 : (ZMod 2)[X]) = X ^ 2 ^ 1 := by simp
  rw [h2]
  exact (IsAdditive.X_pow_prime_pow Nat.prime_two 1).add IsAdditive.X

/-- Concrete negative witness over $\mathbb{F}_2$: $X^2 + 1 \in (\mathbb{Z}/2\mathbb{Z})[X]$ is
not additive. -/
theorem not_isAdditive_X_sq_add_one_zmod_two : ¬ (X ^ 2 + 1 : (ZMod 2)[X]).IsAdditive := by
  intro h
  have h0 := h.coeff_zero
  simp at h0

/-- The second polynomial iterate of $X^2 + 1$ over $\mathbb{F}_2$ equals $X^4$. -/
theorem polyIterate_two_X_sq_add_one_zmod_two :
    ((X ^ 2 + 1 : (ZMod 2)[X]).polyIterate 2) = X ^ 4 := by
  rw [polyIterate_two, add_comp, pow_comp, X_comp, one_comp]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsq : ((X ^ 2 + 1 : (ZMod 2)[X]) ^ 2) = X ^ 4 + 1 := by
    rw [add_pow_char, one_pow, ← pow_mul]
  rw [hsq, add_assoc]
  have h11 : (1 + 1 : (ZMod 2)[X]) = 0 := by
    rw [← Nat.cast_one, ← Nat.cast_add, show (1 + 1 : ℕ) = 2 by rfl, CharP.cast_eq_zero]
  rw [h11, add_zero]

/-- Sharpness witness over $\mathbb{F}_2$: $(X^2 + 1)^{[2]} = X^4$ is additive even though
$X^2 + 1$ is not additive (showing that $f^{[r]}$ additive does not imply $f$ additive without
subtracting $f(0)$). -/
theorem isAdditive_polyIterate_two_X_sq_add_one_zmod_two :
    ((X ^ 2 + 1 : (ZMod 2)[X]).polyIterate 2).IsAdditive := by
  rw [polyIterate_two_X_sq_add_one_zmod_two, show (X ^ 4 : (ZMod 2)[X]) = X ^ 2 ^ 2 by norm_num]
  exact IsAdditive.X_pow_prime_pow Nat.prime_two 2

/-- Non-vacuity witness over $\mathbb{F}_2$: there exists a nonlinear additive polynomial of
degree $\ge 2$ over $\mathbb{Z}/2\mathbb{Z}$. -/
theorem exists_isAdditive_zmod_two :
    ∃ f : (ZMod 2)[X], 2 ≤ f.natDegree ∧ f.IsAdditive := by
  refine ⟨X ^ 2 + X, ?_, isAdditive_X_sq_add_X_zmod_two⟩
  have hlt : (X : (ZMod 2)[X]).natDegree < (X ^ 2 : (ZMod 2)[X]).natDegree := by simp
  rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

/-- Existential sharpness witness over $\mathbb{F}_2$: there exists
$f \in (\mathbb{Z}/2\mathbb{Z})[X]$ of degree $\ge 1$ such that $f$ is not additive while $f^{[2]}$
is additive. -/
theorem exists_polyIterate_isAdditive_not_isAdditive_zmod_two :
    ∃ f : (ZMod 2)[X], 1 ≤ f.natDegree ∧ ¬ f.IsAdditive ∧ (f.polyIterate 2).IsAdditive := by
  refine ⟨X ^ 2 + 1, ?_, not_isAdditive_X_sq_add_one_zmod_two,
    isAdditive_polyIterate_two_X_sq_add_one_zmod_two⟩
  rw [← C_1, natDegree_X_pow_add_C]
  decide

end Witnesses

end Polynomial
