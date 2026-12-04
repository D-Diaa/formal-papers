module

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Finsupp.SMul

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Conformal Algebras, Lie Conformal Algebras, Conformal Derivations, and Rota--Baxter Operators

This module formalizes the general theory of conformal algebras and Lie conformal algebras over an
arbitrary commutative ring `K` using the `λ`-bracket formalism (`R[λ] = ℕ →₀ R` over a
`K[∂]`-module `R`). It provides polynomial operator actions (`mulLambda`, `bivarAct`, `trivarAct`),
the coordinate substitutions `λ ↦ -∂ - λ` and `λ ↦ λ + μ`, the equivalence with `n`-products
`a_{(n)} b = n! [a_λ b]_n`, ideals, derived and lower central series, conformal modules, conformal
derivations (`ConformalDerivation`), inner conformal derivations, complete Lie conformal algebras,
and Rota--Baxter operators of weight `h` on Lie conformal algebras.

## Main declarations

- `Conformal.mulLambda`, `Conformal.bivarAct`, `Conformal.trivarAct`: polynomial actions of `λ`,
  `K[∂][λ]`, and `MvPolynomial (Fin 3) K` on `ℕ →₀ R` and `ℕ →₀ (ℕ →₀ R)`.
- `Conformal.substNegPartialSubLambda`, `Conformal.substAddLambdaMu`: the substitutions
  `λ ↦ -∂ - λ` and `λ ↦ λ + μ`.
- `Conformal.trivarAct_mul`, `Conformal.applyRightShifted_eq_zero_coeff`: operator composition
  and vanishing-coefficient extraction for `R[λ][μ]`.
- `Conformal.ConformalAlgebra`, `Conformal.LieConformalAlgebra`: conformal algebras and Lie
  conformal algebras via `λ`-brackets, with `n`-product extraction
  `Conformal.ConformalAlgebra.nProduct` and axioms.
- `Conformal.LieConformalIdeal`, `Conformal.LieConformalIdeal.bracket`,
  `Conformal.LieConformalAlgebra.lowerCentralSeries`,
  `Conformal.LieConformalAlgebra.derivedSeries`, `Conformal.LieConformalAlgebra.IsNilpotent`,
  `Conformal.LieConformalAlgebra.IsSolvable`, `Conformal.LieConformalAlgebra.center`: structural
  invariants.
- `Conformal.LieConformalHom`, `Conformal.LieConformalEquiv`: morphisms and isomorphisms of Lie
  conformal algebras.
- `Conformal.ConformalModule`, `Conformal.ConformalLinearMap`, `Conformal.ConformalDerivation`,
  `Conformal.innerConformalDerivation`, `Conformal.LieConformalAlgebra.IsComplete`: representations,
  derivations, and completeness.
- `Conformal.IsLieConformalRotaBaxterOp`, `Conformal.IsLieConformalRotaBaxterOp.neg_sub_id`:
  Rota--Baxter operators of weight `h` on Lie conformal algebras and the involution `T ↦ -T - id`
  at weight `1`.
-/

universe u v w

public section

open scoped Polynomial

namespace Conformal

private lemma smul_poly_comm {K : Type u} {V : Type v} [CommRing K] [AddCommGroup V]
    [Module K V] [Module (Polynomial K) V] [IsScalarTower K (Polynomial K) V]
    (c : K) (f : Polynomial K) (v : V) :
    c • (f • v) = f • (c • v) := by
  have hc : ∀ w : V, (Polynomial.C c : Polynomial K) • w = c • w := fun w ↦ by
    change algebraMap K (Polynomial K) c • w = c • w
    exact algebraMap_smul (Polynomial K) c w
  rw [← hc (f • v), ← hc v, ← mul_smul, mul_comm, mul_smul]

section MulLambdaSection

variable (K : Type u) {R : Type v} [CommRing K] [AddCommGroup R] [Module (Polynomial K) R]

/-- Multiplication by the formal variable `λ` on `R[λ] = ℕ →₀ R`, shifting degrees up by one as a
`K[∂]`-linear endomorphism. -/
noncomputable def mulLambda : (ℕ →₀ R) →ₗ[Polynomial K] (ℕ →₀ R) :=
  Finsupp.lmapDomain R (Polynomial K) (· + 1)

/-- Constant coefficient of `mulLambda p` is zero. -/
@[simp, grind =] theorem mulLambda_apply_zero (p : ℕ →₀ R) :
    mulLambda (K := K) p 0 = 0 := by
  simp [mulLambda, Finsupp.lmapDomain_apply, Finsupp.mapDomain_of_notMem_range]

/-- `(n + 1)`-st coefficient of `mulLambda p` is `p n`. -/
@[simp, grind =] theorem mulLambda_apply_succ (p : ℕ →₀ R) (n : ℕ) :
    mulLambda (K := K) p (n + 1) = p n := by
  simp only [mulLambda, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_apply_of_injective (add_left_injective 1) p n

/-- `mulLambda` applied to `Finsupp.single n r` is `Finsupp.single (n + 1) r`. -/
@[simp] theorem mulLambda_single (n : ℕ) (r : R) :
    mulLambda (K := K) (Finsupp.single n r) = Finsupp.single (n + 1) r := by
  simp [mulLambda, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

end MulLambdaSection

section PolynomialActions

variable (K : Type u) {R : Type v} [CommRing K] [AddCommGroup R]
  [Module K R] [Module (Polynomial K) R] [IsScalarTower K (Polynomial K) R]

/-- Action of a bivariate polynomial `Q ∈ K[∂][λ]` on `p ∈ R[λ] = ℕ →₀ R`, where `Polynomial.C f`
acts by `f • ·` and `Polynomial.X` acts by `mulLambda`. -/
noncomputable def bivarAct (Q : Polynomial (Polynomial K)) : (ℕ →₀ R) →ₗ[K] (ℕ →₀ R) where
  toFun p :=
    ∑ i ∈ Q.support, Q.coeff i • (((mulLambda (K := K)).restrictScalars K ^ i) p)
  map_add' p q := by
    simp only [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [RingHom.id_apply, map_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_poly_comm]

/-- `bivarAct K 0` is zero. -/
@[simp] theorem bivarAct_zero (p : ℕ →₀ R) :
    bivarAct K (0 : Polynomial (Polynomial K)) p = 0 := by
  simp [bivarAct]

/-- `bivarAct K (Polynomial.C f)` acts by scalar multiplication by `f : K[∂]`. -/
@[simp] theorem bivarAct_C (f : Polynomial K) (p : ℕ →₀ R) :
    bivarAct K (Polynomial.C f) p = f • p := by
  by_cases hf : f = 0
  · subst hf; simp
  · simp [bivarAct, Polynomial.support_C, hf]

/-- `bivarAct K 1` is the identity map. -/
@[simp] theorem bivarAct_one (p : ℕ →₀ R) :
    bivarAct K (1 : Polynomial (Polynomial K)) p = p := by
  rw [← Polynomial.C_1, bivarAct_C, one_smul]

/-- `bivarAct K Polynomial.X` acts by `mulLambda`. -/
@[simp] theorem bivarAct_X (p : ℕ →₀ R) :
    bivarAct K (Polynomial.X : Polynomial (Polynomial K)) p = mulLambda (K := K) p := by
  simp only [bivarAct, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Polynomial.monomial_one_one_eq_X,
    Finset.sum_subset (Polynomial.support_monomial_subset 1 1) (fun x _ hx ↦ by
      rw [Polynomial.notMem_support_iff.mp hx, zero_smul]),
    Finset.sum_singleton]
  simp

/-- Substitution `λ ↦ -∂ - λ` on `R[λ] = ℕ →₀ R`, mapping `∑_n c_n λ^n` to
`∑_n (-∂ - λ)^n (single 0 c_n)`. -/
noncomputable def substNegPartialSubLambda : (ℕ →₀ R) →ₗ[K] (ℕ →₀ R) where
  toFun p :=
    p.sum fun n c ↦
      bivarAct K ((-Polynomial.C (Polynomial.X : Polynomial K) - Polynomial.X) ^ n)
        (Finsupp.single 0 c)
  map_add' p q := by
    rw [Finsupp.sum_add_index]
    · intro n _; simp
    · intro n _ a b; simp [Finsupp.single_add]
  map_smul' r p := by
    simp only [RingHom.id_apply]
    rw [Finsupp.sum_of_support_subset (r • p) Finsupp.support_smul _ (fun _ _ ↦ by simp)]
    rw [Finsupp.sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [Finsupp.coe_smul, Pi.smul_apply, ← Finsupp.smul_single, LinearMap.map_smul]

/-- Evaluation of `substNegPartialSubLambda` on `Finsupp.single 0 c`. -/
@[simp] theorem substNegPartialSubLambda_single_zero (c : R) :
    substNegPartialSubLambda K (Finsupp.single 0 c) = Finsupp.single 0 c := by
  by_cases hc : c = 0
  · subst hc; simp
  · simp [substNegPartialSubLambda, Finsupp.sum_single_index]

/-- Inner multiplication by `λ` on `R[λ][μ] = ℕ →₀ (ℕ →₀ R)`. -/
noncomputable def mulLambdaInner :
    (ℕ →₀ (ℕ →₀ R)) →ₗ[K] (ℕ →₀ (ℕ →₀ R)) :=
  Finsupp.mapRange.linearMap ((mulLambda (K := K)).restrictScalars K)

/-- Action of `MvPolynomial (Fin 3) K` (`X 0 = ∂`, `X 1 = λ`, `X 2 = μ`) on `R[λ][μ]`. -/
noncomputable def trivarAct (P : MvPolynomial (Fin 3) K) :
    (ℕ →₀ (ℕ →₀ R)) →ₗ[K] (ℕ →₀ (ℕ →₀ R)) where
  toFun Q :=
    ∑ d ∈ P.support,
      P.coeff d • ((Polynomial.X : Polynomial K) ^ d 0) •
        ((mulLambdaInner K ^ d 1) (((mulLambda (K := K)).restrictScalars K ^ d 2) Q))
  map_add' Q₁ Q₂ := by
    simp only [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' r Q := by
    simp only [RingHom.id_apply, map_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← smul_poly_comm r ((Polynomial.X : Polynomial K) ^ d 0), smul_comm (P.coeff d) r]

/-- Evaluation formula for `trivarAct`. -/
theorem trivarAct_apply (P : MvPolynomial (Fin 3) K) (Q : ℕ →₀ (ℕ →₀ R)) :
    trivarAct K P Q =
      ∑ d ∈ P.support,
        P.coeff d • ((Polynomial.X : Polynomial K) ^ d 0) •
          ((mulLambdaInner K ^ d 1) (((mulLambda (K := K)).restrictScalars K ^ d 2) Q)) := by rfl

/-- `trivarAct K 1` is the identity map. -/
@[simp] theorem trivarAct_one (Q : ℕ →₀ (ℕ →₀ R)) :
    trivarAct K (1 : MvPolynomial (Fin 3) K) Q = Q := by
  by_cases hK : Nontrivial K
  · simp only [trivarAct, LinearMap.coe_mk, AddHom.coe_mk]
    rw [MvPolynomial.support_one, Finset.sum_singleton]
    simp
  · have : Subsingleton K := not_nontrivial_iff_subsingleton.mp hK
    have : Subsingleton R := Module.subsingleton K R
    exact Subsingleton.elim _ _

/-- `trivarAct K 0` is zero. -/
@[simp] theorem trivarAct_zero (Q : ℕ →₀ (ℕ →₀ R)) :
    trivarAct K (0 : MvPolynomial (Fin 3) K) Q = 0 := by
  simp [trivarAct]

/-- Substitution `λ ↦ λ + μ` sending `p(λ) ∈ R[λ]` to `p(λ + μ) ∈ R[λ][μ]`. -/
noncomputable def substAddLambdaMu : (ℕ →₀ R) →ₗ[K] (ℕ →₀ (ℕ →₀ R)) where
  toFun p :=
    p.sum fun n c ↦
      trivarAct K ((MvPolynomial.X 1 + MvPolynomial.X 2) ^ n)
        (Finsupp.single 0 (Finsupp.single 0 c))
  map_add' p q := by
    rw [Finsupp.sum_add_index]
    · intro n _; simp
    · intro n _ a b; simp [Finsupp.single_add]
  map_smul' r p := by
    simp only [RingHom.id_apply]
    rw [Finsupp.sum_of_support_subset (r • p) Finsupp.support_smul _ (fun _ _ ↦ by simp)]
    rw [Finsupp.sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [Finsupp.coe_smul, Pi.smul_apply, ← Finsupp.smul_single, LinearMap.map_smul]

/-- Evaluation formula for `substAddLambdaMu`. -/
theorem substAddLambdaMu_apply (p : ℕ →₀ R) :
    substAddLambdaMu K p =
      p.sum fun n c ↦
        trivarAct K ((MvPolynomial.X 1 + MvPolynomial.X 2) ^ n)
          (Finsupp.single 0 (Finsupp.single 0 c)) := by rfl

/-- `bivarAct K (Q₁ + Q₂) = bivarAct K Q₁ + bivarAct K Q₂`. -/
theorem bivarAct_add (Q₁ Q₂ : Polynomial (Polynomial K)) (p : ℕ →₀ R) :
    bivarAct K (Q₁ + Q₂) p = bivarAct K Q₁ p + bivarAct K Q₂ p := by
  simp only [bivarAct, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.coeff_add]
  have hs : (Q₁ + Q₂).support ⊆ Q₁.support ∪ Q₂.support := Polynomial.support_add
  rw [Finset.sum_subset hs (fun i _ hi ↦ by
    have h12 : (Q₁ + Q₂).coeff i = 0 := Polynomial.notMem_support_iff.mp hi
    rw [Polynomial.coeff_add] at h12
    simp [h12])]
  simp only [add_smul, Finset.sum_add_distrib]
  congr 1
  · symm
    refine Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ ?_
    simp [Polynomial.notMem_support_iff.mp hi]
  · symm
    refine Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ ?_
    simp [Polynomial.notMem_support_iff.mp hi]

omit [Module K R] [IsScalarTower K (Polynomial K) R] in
private lemma mulLambda_smul_poly (f : Polynomial K) (p : ℕ →₀ R) :
    mulLambda (K := K) (f • p) = f • mulLambda (K := K) p :=
  (mulLambda (K := K)).map_smul f p

/-- `bivarAct K` respects `Polynomial.C f * Q`. -/
theorem bivarAct_C_mul (f : Polynomial K) (Q : Polynomial (Polynomial K)) (p : ℕ →₀ R) :
    bivarAct K (Polynomial.C f * Q) p = f • bivarAct K Q p := by
  simp only [bivarAct, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum]
  have hs : (Polynomial.C f * Q).support ⊆ Q.support := fun i hi ↦ by
    rw [Polynomial.mem_support_iff, Polynomial.coeff_C_mul] at hi
    exact Polynomial.mem_support_iff.mpr fun h0 ↦ hi (by simp [h0])
  rw [Finset.sum_subset hs (fun i _ hi ↦ by simp [Polynomial.notMem_support_iff.mp hi])]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.coeff_C_mul, mul_smul]

/-- `bivarAct K` respects `Polynomial.X * Q`. -/
theorem bivarAct_X_mul (Q : Polynomial (Polynomial K)) (p : ℕ →₀ R) :
    bivarAct K (Polynomial.X * Q) p = mulLambda (K := K) (bivarAct K Q p) := by
  simp only [bivarAct, LinearMap.coe_mk, AddHom.coe_mk, map_sum, mulLambda_smul_poly]
  have hs : (Polynomial.X * Q).support ⊆ Q.support.image (· + 1) := fun i hi ↦ by
    rcases i with _ | i
    · rw [Polynomial.mem_support_iff, Polynomial.coeff_X_mul_zero] at hi
      exact (hi rfl).elim
    · rw [Polynomial.mem_support_iff, Polynomial.coeff_X_mul] at hi
      exact Finset.mem_image.mpr ⟨i, Polynomial.mem_support_iff.mpr hi, rfl⟩
  rw [Finset.sum_subset hs (fun i _ hi ↦ by simp [Polynomial.notMem_support_iff.mp hi])]
  rw [Finset.sum_image (by intro a _ b _ hab; exact Nat.add_right_cancel hab)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.coeff_X_mul, pow_succ', mul_apply_eq_comp, LinearMap.restrictScalars_apply]

/-- `bivarAct K` turns multiplication into composition of operators. -/
theorem bivarAct_mul (Q₁ Q₂ : Polynomial (Polynomial K)) (p : ℕ →₀ R) :
    bivarAct K (Q₁ * Q₂) p = bivarAct K Q₁ (bivarAct K Q₂ p) := by
  induction Q₁ using Polynomial.induction_on' with
  | add A B ihA ihB =>
    rw [add_mul, bivarAct_add, ihA, ihB, bivarAct_add]
  | monomial n f =>
    induction n generalizing Q₂ with
    | zero =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, mul_one, bivarAct_C_mul, bivarAct_C]
    | succ n ih =>
      have hsucc : Polynomial.monomial (n + 1) f =
          Polynomial.X * Polynomial.monomial n f := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
          pow_succ', mul_left_comm]
      rw [hsucc, mul_assoc, bivarAct_X_mul, ih, bivarAct_X_mul]

/-- `bivarAct K` commutes with `f • ·` for `f : Polynomial K`. -/
theorem bivarAct_smul_poly (f : Polynomial K) (Q : Polynomial (Polynomial K)) (p : ℕ →₀ R) :
    bivarAct K Q (f • p) = f • bivarAct K Q p := by
  have h1 : bivarAct K (Q * Polynomial.C f) p = bivarAct K Q (bivarAct K (Polynomial.C f) p) :=
    bivarAct_mul K Q (Polynomial.C f) p
  have h2 : bivarAct K (Polynomial.C f * Q) p = bivarAct K (Polynomial.C f) (bivarAct K Q p) :=
    bivarAct_mul K (Polynomial.C f) Q p
  rw [mul_comm Q (Polynomial.C f)] at h1
  simpa [bivarAct_C] using h1.symm.trans h2

/-- `bivarAct K` commutes with `mulLambda`. -/
theorem bivarAct_mulLambda (Q : Polynomial (Polynomial K)) (p : ℕ →₀ R) :
    bivarAct K Q (mulLambda (K := K) p) = mulLambda (K := K) (bivarAct K Q p) := by
  have h1 : bivarAct K (Q * Polynomial.X) p = bivarAct K Q (bivarAct K Polynomial.X p) :=
    bivarAct_mul K Q Polynomial.X p
  have h2 : bivarAct K (Polynomial.X * Q) p = bivarAct K Polynomial.X (bivarAct K Q p) :=
    bivarAct_mul K Polynomial.X Q p
  rw [mul_comm Q Polynomial.X] at h1
  simpa [bivarAct_X] using h1.symm.trans h2

/-- `substNegPartialSubLambda K` commutes with `K[∂]`-scalar multiplication. -/
theorem substNegPartialSubLambda_smul_poly (f : Polynomial K) (p : ℕ →₀ R) :
    substNegPartialSubLambda K (f • p) = f • substNegPartialSubLambda K p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ ih₁ ih₂ => simp [smul_add, map_add, ih₁, ih₂]
  | single n r =>
    simp only [substNegPartialSubLambda, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finsupp.smul_single, Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp), ← Finsupp.smul_single, bivarAct_smul_poly]

/-- `substNegPartialSubLambda K (mulLambda p) = (-∂ - λ) (substNegPartialSubLambda K p)`. -/
theorem substNegPartialSubLambda_mulLambda (p : ℕ →₀ R) :
    substNegPartialSubLambda K (mulLambda (K := K) p) =
      bivarAct K (-Polynomial.C (Polynomial.X : Polynomial K) - Polynomial.X)
        (substNegPartialSubLambda K p) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single n r =>
    simp only [substNegPartialSubLambda, LinearMap.coe_mk, AddHom.coe_mk, mulLambda_single]
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), pow_succ',
      bivarAct_mul]

/-- `bivarAct K (-Q) p = -bivarAct K Q p`. -/
theorem bivarAct_neg (Q : Polynomial (Polynomial K)) (p : ℕ →₀ R) :
    bivarAct K (-Q) p = -bivarAct K Q p := by
  apply eq_neg_of_add_eq_zero_left
  rw [← bivarAct_add, neg_add_cancel, bivarAct_zero]

/-- `bivarAct K (Q₁ - Q₂) p = bivarAct K Q₁ p - bivarAct K Q₂ p`. -/
theorem bivarAct_sub (Q₁ Q₂ : Polynomial (Polynomial K)) (p : ℕ →₀ R) :
    bivarAct K (Q₁ - Q₂) p = bivarAct K Q₁ p - bivarAct K Q₂ p := by
  rw [sub_eq_add_neg, bivarAct_add, bivarAct_neg, ← sub_eq_add_neg]

/-- Involution property: `substNegPartialSubLambda K (substNegPartialSubLambda K p) = p`. -/
@[simp] theorem substNegPartialSubLambda_involutive (p : ℕ →₀ R) :
    substNegPartialSubLambda K (substNegPartialSubLambda K p) = p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single n r =>
    induction n with
    | zero => simp
    | succ n ih =>
      have hmul := substNegPartialSubLambda_mulLambda K (Finsupp.single n r)
      rw [mulLambda_single] at hmul
      rw [hmul, bivarAct_sub, bivarAct_X, ← Polynomial.C_neg, bivarAct_C (K := K), neg_smul,
        map_sub, map_neg, substNegPartialSubLambda_smul_poly (K := K),
        substNegPartialSubLambda_mulLambda (K := K), ih, bivarAct_sub, bivarAct_X,
        ← Polynomial.C_neg, bivarAct_C (K := K), neg_smul, mulLambda_single]
      abel

/-- `substNegPartialSubLambda K` on `single 1 r`. -/
@[simp] theorem substNegPartialSubLambda_single_one (r : R) :
    substNegPartialSubLambda K (Finsupp.single 1 r) =
      Finsupp.single 0 (-(Polynomial.X : Polynomial K) • r) + Finsupp.single 1 (-r) := by
  have h0 : substNegPartialSubLambda K (mulLambda (K := K) (Finsupp.single 0 r)) =
      bivarAct K (-Polynomial.C (Polynomial.X : Polynomial K) - Polynomial.X)
        (substNegPartialSubLambda K (Finsupp.single 0 r)) :=
    substNegPartialSubLambda_mulLambda K (Finsupp.single 0 r)
  rw [mulLambda_single, zero_add] at h0
  rw [h0, substNegPartialSubLambda_single_zero, bivarAct_sub, bivarAct_X,
    ← Polynomial.C_neg, bivarAct_C, Finsupp.smul_single, neg_smul, mulLambda_single, zero_add,
    sub_eq_add_neg, ← Finsupp.single_neg]

/-- Evaluation of `substAddLambdaMu` on `Finsupp.single 0 c`. -/
@[simp] theorem substAddLambdaMu_single_zero (c : R) :
    substAddLambdaMu K (Finsupp.single 0 c) = Finsupp.single 0 (Finsupp.single 0 c) := by
  by_cases hc : c = 0
  · subst hc; simp
  · simp [substAddLambdaMu, Finsupp.sum_single_index]

end PolynomialActions

section ApplyParams

variable (K : Type u) {R : Type v} [CommRing K] [AddCommGroup R] [Module K R]

/-- Swap the parameters `λ` and `μ` on `S[λ][μ] = ℕ →₀ (ℕ →₀ S)`, mapping
`∑_{j, i} c_{j, i} λ^i μ^j` to `∑_{i, j} c_{j, i} λ^j μ^i`. -/
noncomputable def swapLambdaMu {S : Type w} [AddCommGroup S] [Module K S] :
    (ℕ →₀ (ℕ →₀ S)) →ₗ[K] (ℕ →₀ (ℕ →₀ S)) where
  toFun Q :=
    Q.sum fun j p ↦ p.sum fun i s ↦ Finsupp.single i (Finsupp.single j s)
  map_add' Q₁ Q₂ := by
    rw [Finsupp.sum_add_index]
    · intro _ _; simp
    · intro j _ p₁ p₂
      rw [Finsupp.sum_add_index]
      · intro _ _; simp
      · intro i _ a b; simp [Finsupp.single_add]
  map_smul' r Q := by
    simp only [RingHom.id_apply]
    rw [Finsupp.sum_of_support_subset (r • Q) Finsupp.support_smul _ (fun _ _ ↦ by simp)]
    rw [Finsupp.sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Finsupp.coe_smul, Pi.smul_apply]
    rw [Finsupp.sum_of_support_subset (r • Q j) Finsupp.support_smul _ (fun _ _ ↦ by simp)]
    rw [Finsupp.sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Finsupp.smul_single]

/-- Coefficient evaluation for `swapLambdaMu`: `(swapLambdaMu K Q) i j = Q j i`. -/
@[simp, grind =] theorem swapLambdaMu_apply {S : Type w} [AddCommGroup S] [Module K S]
    (Q : ℕ →₀ (ℕ →₀ S)) (i j : ℕ) :
    swapLambdaMu K Q i j = Q j i := by
  induction Q using Finsupp.induction_linear with
  | zero => simp
  | add Q₁ Q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | single b p =>
    induction p using Finsupp.induction_linear with
    | zero => simp
    | add p₁ p₂ ih₁ ih₂ => simp [Finsupp.single_add, map_add, ih₁, ih₂]
    | single a s =>
      by_cases hs : s = 0
      · subst hs; simp
      · simp only [swapLambdaMu, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
        by_cases ha : a = i <;> by_cases hb : b = j <;> simp [ha, hb]

/-- `swapLambdaMu` is an involution. -/
@[simp] theorem swapLambdaMu_involutive {S : Type w} [AddCommGroup S] [Module K S]
    (Q : ℕ →₀ (ℕ →₀ S)) :
    swapLambdaMu K (swapLambdaMu K Q) = Q := by
  ext i j; simp

/-- `swapLambdaMu` preserves subtraction. -/
theorem swapLambdaMu_sub {S : Type w} [AddCommGroup S] [Module K S]
    (Q₁ Q₂ : ℕ →₀ (ℕ →₀ S)) :
    swapLambdaMu K (Q₁ - Q₂) = swapLambdaMu K Q₁ - swapLambdaMu K Q₂ :=
  map_sub _ Q₁ Q₂

/-- `swapLambdaMu` preserves negation. -/
theorem swapLambdaMu_neg {S : Type w} [AddCommGroup S] [Module K S]
    (Q : ℕ →₀ (ℕ →₀ S)) :
    swapLambdaMu K (-Q) = -swapLambdaMu K Q :=
  map_neg _ Q

/-- Apply a `K`-linear map `f : R →ₗ[K] (ℕ →₀ S)` in the first parameter `λ` to `q(μ) ∈ R[μ]`,
producing `f_λ(q(μ)) ∈ S[λ][μ]`. -/
noncomputable def applyLeftParam {S : Type w} [AddCommGroup S] [Module K S]
    (f : R →ₗ[K] (ℕ →₀ S)) (q : ℕ →₀ R) :
    ℕ →₀ (ℕ →₀ S) :=
  q.sum fun j c ↦ Finsupp.single j (f c)

/-- Definition of `applyLeftParam`. -/
theorem applyLeftParam_def {S : Type w} [AddCommGroup S] [Module K S] :
    applyLeftParam K (R := R) (S := S) = fun f q ↦ q.sum fun j c ↦ Finsupp.single j (f c) := by
  rfl

/-- `applyLeftParam` at `0` vanishes. -/
@[simp] theorem applyLeftParam_zero {S : Type w} [AddCommGroup S] [Module K S]
    (f : R →ₗ[K] (ℕ →₀ S)) : applyLeftParam K f 0 = 0 := by simp [applyLeftParam]

/-- `applyLeftParam` on a zero map vanishes. -/
@[simp] theorem applyLeftParam_zero_left {S : Type w} [AddCommGroup S] [Module K S]
    (q : ℕ →₀ R) : applyLeftParam K (0 : R →ₗ[K] (ℕ →₀ S)) q = 0 := by simp [applyLeftParam]

/-- `applyLeftParam` preserves addition in the first argument. -/
theorem applyLeftParam_add_left {S : Type w} [AddCommGroup S] [Module K S]
    (f g : R →ₗ[K] (ℕ →₀ S)) (q : ℕ →₀ R) :
    applyLeftParam K (f + g) q = applyLeftParam K f q + applyLeftParam K g q := by
  simp only [applyLeftParam, LinearMap.add_apply, Finsupp.single_add]; rw [Finsupp.sum_add]

/-- `applyLeftParam` preserves negation in the first argument. -/
theorem applyLeftParam_neg_left {S : Type w} [AddCommGroup S] [Module K S]
    (f : R →ₗ[K] (ℕ →₀ S)) (q : ℕ →₀ R) :
    applyLeftParam K (-f) q = -applyLeftParam K f q :=
  eq_neg_of_add_eq_zero_left
    (by rw [← applyLeftParam_add_left, neg_add_cancel, applyLeftParam_zero_left])

/-- `applyLeftParam` preserves subtraction in the first argument. -/
theorem applyLeftParam_sub_left {S : Type w} [AddCommGroup S] [Module K S]
    (f g : R →ₗ[K] (ℕ →₀ S)) (q : ℕ →₀ R) :
    applyLeftParam K (f - g) q = applyLeftParam K f q - applyLeftParam K g q := by
  rw [sub_eq_add_neg, applyLeftParam_add_left, applyLeftParam_neg_left, ← sub_eq_add_neg]

/-- `applyLeftParam` preserves addition in the second argument. -/
theorem applyLeftParam_add_right {S : Type w} [AddCommGroup S] [Module K S]
    (f : R →ₗ[K] (ℕ →₀ S)) (q₁ q₂ : ℕ →₀ R) :
    applyLeftParam K f (q₁ + q₂) = applyLeftParam K f q₁ + applyLeftParam K f q₂ := by
  simp only [applyLeftParam]
  rw [Finsupp.sum_add_index (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp [Finsupp.single_add])]

/-- `applyLeftParam` preserves negation in the second argument. -/
theorem applyLeftParam_neg_right {S : Type w} [AddCommGroup S] [Module K S]
    (f : R →ₗ[K] (ℕ →₀ S)) (q : ℕ →₀ R) :
    applyLeftParam K f (-q) = -applyLeftParam K f q :=
  eq_neg_of_add_eq_zero_left
    (by rw [← applyLeftParam_add_right, neg_add_cancel, applyLeftParam_zero])

/-- `applyLeftParam` preserves subtraction in the second argument. -/
theorem applyLeftParam_sub_right {S : Type w} [AddCommGroup S] [Module K S]
    (f : R →ₗ[K] (ℕ →₀ S)) (q₁ q₂ : ℕ →₀ R) :
    applyLeftParam K f (q₁ - q₂) = applyLeftParam K f q₁ - applyLeftParam K f q₂ := by
  rw [sub_eq_add_neg, applyLeftParam_add_right, applyLeftParam_neg_right, ← sub_eq_add_neg]

/-- `applyLeftParam` commutes with `mulLambda` in the outer degree. -/
theorem applyLeftParam_mulLambda {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) R] [Module (Polynomial K) S]
    (f : R →ₗ[K] (ℕ →₀ S)) (q : ℕ →₀ R) :
    applyLeftParam K f (mulLambda (K := K) q) = mulLambda (K := K) (applyLeftParam K f q) := by
  simp only [applyLeftParam, mulLambda, Finsupp.lmapDomain_apply]
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ a b ↦ by simp [Finsupp.single_add])]
  simp only [Finsupp.sum]
  symm
  change (Finsupp.lmapDomain (ℕ →₀ S) (Polynomial K) (· + 1))
    (∑ x ∈ q.support, Finsupp.single x (f (q x))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Apply a `K`-linear map `g : R →ₗ[K] (ℕ →₀ S)` in the shifted parameter `λ + μ` to `p(λ)`,
producing `(p(λ))_{λ+μ}(·) ∈ S[λ][μ]`. -/
noncomputable def applyRightShifted {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    (g : R →ₗ[K] (ℕ →₀ S)) (p : ℕ →₀ R) :
    ℕ →₀ (ℕ →₀ S) :=
  p.sum fun i u ↦
    trivarAct K ((MvPolynomial.X 1) ^ i) (substAddLambdaMu K (g u))

/-- Definition of `applyRightShifted`. -/
theorem applyRightShifted_def {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S] :
    applyRightShifted K (R := R) (S := S) = fun g p ↦
      p.sum fun i u ↦ trivarAct K ((MvPolynomial.X 1) ^ i) (substAddLambdaMu K (g u)) := by rfl

/-- `applyRightShifted` at `0` vanishes. -/
@[simp] theorem applyRightShifted_zero {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    (g : R →ₗ[K] (ℕ →₀ S)) : applyRightShifted K g 0 = 0 := by simp [applyRightShifted]

/-- `applyRightShifted` on a zero map vanishes. -/
@[simp] theorem applyRightShifted_zero_left {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    (p : ℕ →₀ R) : applyRightShifted K (0 : R →ₗ[K] (ℕ →₀ S)) p = 0 := by simp [applyRightShifted]

/-- `applyRightShifted` preserves addition in the first argument. -/
theorem applyRightShifted_add_left {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    (g₁ g₂ : R →ₗ[K] (ℕ →₀ S)) (p : ℕ →₀ R) :
    applyRightShifted K (g₁ + g₂) p =
      applyRightShifted K g₁ p + applyRightShifted K g₂ p := by
  simp only [applyRightShifted, LinearMap.add_apply, map_add]; rw [Finsupp.sum_add]

/-- `applyRightShifted` preserves negation in the first argument. -/
theorem applyRightShifted_neg_left {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    (g : R →ₗ[K] (ℕ →₀ S)) (p : ℕ →₀ R) :
    applyRightShifted K (-g) p = -applyRightShifted K g p :=
  eq_neg_of_add_eq_zero_left
    (by rw [← applyRightShifted_add_left, neg_add_cancel, applyRightShifted_zero_left])

/-- `applyRightShifted` preserves subtraction in the first argument. -/
theorem applyRightShifted_sub_left {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    (g₁ g₂ : R →ₗ[K] (ℕ →₀ S)) (p : ℕ →₀ R) :
    applyRightShifted K (g₁ - g₂) p =
      applyRightShifted K g₁ p - applyRightShifted K g₂ p := by
  rw [sub_eq_add_neg, applyRightShifted_add_left, applyRightShifted_neg_left, ← sub_eq_add_neg]

/-- `applyRightShifted` preserves addition in the second argument. -/
theorem applyRightShifted_add_right {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    (g : R →ₗ[K] (ℕ →₀ S)) (p₁ p₂ : ℕ →₀ R) :
    applyRightShifted K g (p₁ + p₂) =
      applyRightShifted K g p₁ + applyRightShifted K g p₂ := by
  simp only [applyRightShifted]
  rw [Finsupp.sum_add_index (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp [map_add])]

/-- `applyRightShifted` preserves negation in the second argument. -/
theorem applyRightShifted_neg_right {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    (g : R →ₗ[K] (ℕ →₀ S)) (p : ℕ →₀ R) :
    applyRightShifted K g (-p) = -applyRightShifted K g p :=
  eq_neg_of_add_eq_zero_left
    (by rw [← applyRightShifted_add_right, neg_add_cancel, applyRightShifted_zero])

/-- `applyRightShifted` preserves subtraction in the second argument. -/
theorem applyRightShifted_sub_right {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    (g : R →ₗ[K] (ℕ →₀ S)) (p₁ p₂ : ℕ →₀ R) :
    applyRightShifted K g (p₁ - p₂) =
      applyRightShifted K g p₁ - applyRightShifted K g p₂ := by
  rw [sub_eq_add_neg, applyRightShifted_add_right, applyRightShifted_neg_right, ← sub_eq_add_neg]

/-- Coefficient evaluation of `mulLambdaInner`. -/
theorem mulLambdaInner_apply {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    (p : ℕ →₀ (ℕ →₀ S)) (m : ℕ) :
    mulLambdaInner (K := K) p m = mulLambda (K := K) (p m) := by rfl

private lemma trivarAct_add {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    (P₁ P₂ : MvPolynomial (Fin 3) K) (Q : ℕ →₀ (ℕ →₀ S)) :
    trivarAct K (P₁ + P₂) Q = trivarAct K P₁ Q + trivarAct K P₂ Q := by
  classical
  simp only [trivarAct, LinearMap.coe_mk, AddHom.coe_mk, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply]
  have hs : (P₁ + P₂).support ⊆ P₁.support ∪ P₂.support := MvPolynomial.support_add
  rw [Finset.sum_subset hs (fun d _ hd ↦ by
    have h12 : (P₁ + P₂).coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
    change (P₁.coeff d + P₂.coeff d) • _ = 0
    have hz : P₁.coeff d + P₂.coeff d = 0 := h12
    simp [hz])]
  simp only [add_smul, Finset.sum_add_distrib]
  congr 1
  · symm
    refine Finset.sum_subset Finset.subset_union_left fun d _ hd ↦ ?_
    simp [MvPolynomial.notMem_support_iff.mp hd]
  · symm
    refine Finset.sum_subset Finset.subset_union_right fun d _ hd ↦ ?_
    simp [MvPolynomial.notMem_support_iff.mp hd]

private lemma trivarAct_C_mul {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    (c : K) (P : MvPolynomial (Fin 3) K) (Q : ℕ →₀ (ℕ →₀ S)) :
    trivarAct K (MvPolynomial.C c * P) Q = c • trivarAct K P Q := by
  classical
  simp only [trivarAct, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum]
  have hs : (MvPolynomial.C c * P).support ⊆ P.support := fun d hd ↦ by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.C_mul', MvPolynomial.coeff_smul,
      smul_eq_mul] at hd
    exact MvPolynomial.mem_support_iff.mpr fun h0 ↦ hd (by simp [h0])
  rw [Finset.sum_subset hs (fun d _ hd ↦ by simp [MvPolynomial.notMem_support_iff.mp hd])]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [MvPolynomial.C_mul', MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

private lemma mulLambda_pow_mulLambdaInner_pow_comm {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    (a b : ℕ) (Q : ℕ →₀ (ℕ →₀ S)) :
    (mulLambdaInner (K := K) (R := S) ^ a)
        (((mulLambda (K := K) (R := ℕ →₀ S)).restrictScalars K ^ b) Q) =
      ((mulLambda (K := K) (R := ℕ →₀ S)).restrictScalars K ^ b)
        ((mulLambdaInner (K := K) (R := S) ^ a) Q) := by
  have h1 : ∀ P : ℕ →₀ (ℕ →₀ S),
      mulLambdaInner (K := K) (R := S) (mulLambda (K := K) P) =
        mulLambda (K := K) (mulLambdaInner (K := K) (R := S) P) := by
    intro P
    ext j m
    rcases j with _ | j <;> simp [mulLambdaInner_apply]
  have ha1 : ∀ k : ℕ, ∀ P : ℕ →₀ (ℕ →₀ S),
      mulLambdaInner (K := K) (R := S)
          (((mulLambda (K := K) (R := ℕ →₀ S)).restrictScalars K ^ k) P) =
        ((mulLambda (K := K) (R := ℕ →₀ S)).restrictScalars K ^ k)
          (mulLambdaInner (K := K) (R := S) P) := by
    intro k
    induction k with
    | zero => intro P; simp
    | succ k ih =>
      intro P
      rw [pow_succ', mul_apply_eq_comp, LinearMap.restrictScalars_apply, h1, ih]
      rfl
  induction a generalizing Q with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    rw [ih]
    exact ha1 b ((mulLambdaInner (K := K) (R := S) ^ a) Q)

private lemma trivarAct_X_single {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    (j : Fin 3) (Q : ℕ →₀ (ℕ →₀ S)) :
    trivarAct K (MvPolynomial.X j) Q =
      match j with
      | 0 => (Polynomial.X : Polynomial K) • Q
      | 1 => mulLambdaInner K Q
      | 2 => mulLambda (K := K) Q := by
  by_cases hK : Nontrivial K
  · simp only [trivarAct, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.support_X,
      Finset.sum_singleton, MvPolynomial.coeff_X]
    fin_cases j <;> simp [pow_zero, pow_one, one_smul]
  · have : Subsingleton K := not_nontrivial_iff_subsingleton.mp hK
    have : Subsingleton S := Module.subsingleton K S
    exact Subsingleton.elim _ _

private lemma trivarAct_X_mul {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    (j : Fin 3) (P : MvPolynomial (Fin 3) K) (Q : ℕ →₀ (ℕ →₀ S)) :
    trivarAct K (MvPolynomial.X j * P) Q =
      trivarAct K (MvPolynomial.X j) (trivarAct K P Q) := by
  classical
  rw [trivarAct_X_single]
  simp only [trivarAct, LinearMap.coe_mk, AddHom.coe_mk]
  have hs : (MvPolynomial.X j * P).support ⊆ P.support.image (· + Finsupp.single j 1) := by
    intro d hd
    have hcoeff : (MvPolynomial.X j * P).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hdj : j ∈ d.support := by
      by_contra hnot
      have : (MvPolynomial.X j * P).coeff d = 0 := by
        rw [MvPolynomial.coeff_X_mul', ite_eq_right (fun h ↦ (hnot h).elim)]
      exact hcoeff this
    refine Finset.mem_image.mpr ⟨d - Finsupp.single j 1, ?_, ?_⟩
    · rw [MvPolynomial.mem_support_iff]
      intro hz
      apply hcoeff
      rw [MvPolynomial.coeff_X_mul']
      simp [hdj, hz]
    · ext i
      by_cases hi : i = j
      · subst hi
        have hpos : 1 ≤ d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hdj)
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_same]
        omega
      · simp [hi]
  rw [Finset.sum_subset hs (fun d _ hd ↦ by simp [MvPolynomial.notMem_support_iff.mp hd])]
  rw [Finset.sum_image (by intro a _ b _ hab; exact add_right_cancel hab)]
  have hc : ∀ (k : Fin 3) (d : Fin 3 →₀ ℕ),
      (MvPolynomial.X k * P).coeff (d + Finsupp.single k 1) = P.coeff d := by
    intro k d
    rw [MvPolynomial.coeff_X_mul']
    have hmem : k ∈ (d + Finsupp.single k 1).support := by
      rw [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
      omega
    have hsub : d + Finsupp.single k 1 - Finsupp.single k 1 = d := by
      ext i; by_cases hi : i = k <;> simp [hi]
    simp [hmem, hsub]
  fin_cases j
  · simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [hc _ d]
    simp [smul_poly_comm, pow_succ', mul_smul]
  · simp only [map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [hc _ d]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, LinearMap.map_smul]
    norm_num
    have hpm : mulLambdaInner K (((Polynomial.X : Polynomial K) ^ d 0) •
        ((mulLambdaInner K ^ d 1) (((mulLambda (K := K)).restrictScalars K ^ d 2) Q))) =
        ((Polynomial.X : Polynomial K) ^ d 0) •
          mulLambdaInner K ((mulLambdaInner K ^ d 1)
            (((mulLambda (K := K)).restrictScalars K ^ d 2) Q)) := by
      ext m n
      simp [mulLambdaInner_apply]
    rw [hpm, pow_succ', mul_apply_eq_comp]
  · simp only [map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [hc _ d]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, LinearMap.map_smul_of_tower]
    norm_num
    have ha := mulLambda_pow_mulLambdaInner_pow_comm K (d 1) 1
      (((mulLambda (K := K)).restrictScalars K ^ d 2) Q)
    rw [pow_one] at ha
    rw [pow_succ', mul_apply_eq_comp, ha, LinearMap.restrictScalars_apply,
      ← LinearMap.map_smul_of_tower]

private lemma trivarAct_C {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    (c : K) (Q : ℕ →₀ (ℕ →₀ S)) :
    trivarAct K (MvPolynomial.C c) Q = c • Q := by
  have h : trivarAct K (MvPolynomial.C c * 1) Q = c • trivarAct K 1 Q :=
    trivarAct_C_mul K c 1 Q
  simpa using h

private lemma trivarAct_X_comm_X {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    (i j : Fin 3) (Q : ℕ →₀ (ℕ →₀ S)) :
    trivarAct K (MvPolynomial.X i) (trivarAct K (MvPolynomial.X j) Q) =
      trivarAct K (MvPolynomial.X j) (trivarAct K (MvPolynomial.X i) Q) := by
  rw [← trivarAct_X_mul, mul_comm, trivarAct_X_mul]

private lemma trivarAct_X_comm {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    (i : Fin 3) (P : MvPolynomial (Fin 3) K) (Q : ℕ →₀ (ℕ →₀ S)) :
    trivarAct K (MvPolynomial.X i) (trivarAct K P Q) =
      trivarAct K P (trivarAct K (MvPolynomial.X i) Q) := by
  induction P using MvPolynomial.induction_on generalizing Q with
  | C c =>
    rw [trivarAct_C, trivarAct_C, LinearMap.map_smul]
  | add A B ihA ihB =>
    rw [trivarAct_add, map_add, ihA, ihB, trivarAct_add]
  | mul_X A j ih =>
    rw [mul_comm A (MvPolynomial.X j), trivarAct_X_mul, trivarAct_X_mul,
      trivarAct_X_comm_X K i j, ih]

/-- `trivarAct K` turns polynomial multiplication into operator composition. -/
theorem trivarAct_mul {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    (P₁ P₂ : MvPolynomial (Fin 3) K) (Q : ℕ →₀ (ℕ →₀ S)) :
    trivarAct K (P₁ * P₂) Q = trivarAct K P₁ (trivarAct K P₂ Q) := by
  induction P₁ using MvPolynomial.induction_on generalizing P₂ Q with
  | C c =>
    rw [trivarAct_C_mul, trivarAct_C]
  | add A B ihA ihB =>
    rw [add_mul, trivarAct_add, ihA, ihB, trivarAct_add]
  | mul_X A i ih =>
    rw [mul_assoc, ih, trivarAct_X_mul, ← trivarAct_X_comm K i A,
      mul_comm A (MvPolynomial.X i), ← trivarAct_X_mul K i A]

private lemma trivarAct_X_add_X_pow_eval_lambda_zero {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    (n j : ℕ) (Q : ℕ →₀ (ℕ →₀ S)) :
    trivarAct K ((MvPolynomial.X 1 + MvPolynomial.X 2) ^ n) Q j 0 =
      (((mulLambda (K := K)).restrictScalars K) ^ n) Q j 0 := by
  induction n generalizing j Q with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', trivarAct_mul, trivarAct_add, Finsupp.add_apply, Finsupp.add_apply,
      trivarAct_X_single, trivarAct_X_single]
    have hmul0 :
        (mulLambdaInner (K := K) (trivarAct K ((MvPolynomial.X 1 + MvPolynomial.X 2) ^ n) Q) j) 0 =
          0 := by
      rw [mulLambdaInner_apply, mulLambda_apply_zero]
    rw [hmul0, zero_add]
    rcases j with _ | j
    · simp [pow_succ', mul_apply_eq_comp]
    · simp only [mulLambda_apply_succ, ih]
      simp [pow_succ', mul_apply_eq_comp]

private lemma trivarAct_X1_pow_apply {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    (i : ℕ) (Q : ℕ →₀ (ℕ →₀ S)) (k m : ℕ) :
    trivarAct K ((MvPolynomial.X 1) ^ i) Q m k =
      if i ≤ k then Q m (k - i) else 0 := by
  induction i generalizing Q k with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', trivarAct_mul, trivarAct_X_single, mulLambdaInner_apply]
    rcases k with _ | k
    · simp
    · simp only [mulLambda_apply_succ, Nat.succ_le_succ_iff, Nat.succ_sub_succ]
      exact ih Q k

/-- Evaluating `applyRightShifted K g p` at `λ = 0` recovers `g (p 0)`: specifically,
`(applyRightShifted K g p) j 0 = g (p 0) j`. -/
theorem applyRightShifted_apply_zero_zero {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    (g : R →ₗ[K] (ℕ →₀ S)) (p : ℕ →₀ R) (j : ℕ) :
    applyRightShifted K g p j 0 = g (p 0) j := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ ih₁ ih₂ =>
    rw [applyRightShifted_add_right, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      map_add, Finsupp.add_apply, ih₁, ih₂]
  | single n r =>
    by_cases hr : r = 0
    · subst hr; simp
    · simp only [applyRightShifted]
      rw [Finsupp.sum, Finset.sum_eq_single n (fun b _ hb ↦ by simp [hb]) (fun hmem ↦ by
        simp [Finsupp.notMem_support_iff.mp hmem]), Finsupp.single_eq_same,
        trivarAct_X1_pow_apply]
      rcases n with _ | n
      · simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Finsupp.single_eq_same]
        induction g r using Finsupp.induction_linear with
        | zero => simp
        | add q₁ q₂ ihq₁ ihq₂ =>
          rw [map_add, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, ihq₁, ihq₂]
        | single d s =>
          by_cases hs : s = 0
          · subst hs; simp
          · simp only [substAddLambdaMu, LinearMap.coe_mk, AddHom.coe_mk]
            have hzs : trivarAct K ((MvPolynomial.X 1 + MvPolynomial.X 2) ^ d)
                (Finsupp.single 0 (Finsupp.single 0 (0 : S))) = 0 := by
              simp
            rw [Finsupp.sum_single_index hzs, trivarAct_X_add_X_pow_eval_lambda_zero]
            clear hr hs hzs
            induction d generalizing j with
            | zero =>
              by_cases hj : j = 0 <;> simp [hj]
            | succ d ihd =>
              rw [pow_succ', mul_apply_eq_comp, LinearMap.restrictScalars_apply]
              rcases j with _ | j
              · simp
              · rw [mulLambda_apply_succ, ihd]
                simp [Finsupp.single_apply]
      · by_cases hj : j = 0 <;> simp [hj]

private lemma mulLambda_injective {S : Type w} [AddCommGroup S] [Module (Polynomial K) S] :
    Function.Injective (mulLambda (K := K) (R := S)) := by
  intro p q h
  ext n
  have hn := congr_arg (fun f : ℕ →₀ S ↦ f (n + 1)) h
  simpa using hn

private lemma mulLambdaInner_injective {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S] :
    Function.Injective (mulLambdaInner (K := K) (R := S)) := by
  intro P Q h
  ext m n
  have hm := congr_arg (fun F : ℕ →₀ (ℕ →₀ S) ↦ F m) h
  rw [mulLambdaInner_apply, mulLambdaInner_apply] at hm
  exact congr_arg (fun f : ℕ →₀ S ↦ f n) (mulLambda_injective K hm)

/-- `applyRightShifted` commutes with `mulLambda` in `p` via `mulLambdaInner`. -/
theorem applyRightShifted_mulLambda {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    [Module (Polynomial K) R]
    (g : R →ₗ[K] (ℕ →₀ S)) (p : ℕ →₀ R) :
    applyRightShifted K g (mulLambda (K := K) p) =
      mulLambdaInner K (applyRightShifted K g p) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, applyRightShifted_add_right, ih₁, applyRightShifted_add_right, ih₂, map_add]
  | single n r =>
    by_cases hr : r = 0
    · subst hr; simp
    · simp only [applyRightShifted]
      have hz1 : trivarAct K ((MvPolynomial.X 1) ^ (n + 1)) (substAddLambdaMu K (g 0)) = 0 := by
        simp
      have hz2 : trivarAct K ((MvPolynomial.X 1) ^ n) (substAddLambdaMu K (g 0)) = 0 := by
        simp
      rw [mulLambda_single, Finsupp.sum_single_index hz1, Finsupp.sum_single_index hz2,
        pow_succ', trivarAct_mul, trivarAct_X_single]

/-- If `applyRightShifted K g p = 0`, then `g (p n) = 0` for every `n : ℕ`. -/
theorem applyRightShifted_eq_zero_coeff {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    [Module (Polynomial K) R]
    {g : R →ₗ[K] (ℕ →₀ S)} {p : ℕ →₀ R} (h : applyRightShifted K g p = 0) :
    ∀ n : ℕ, g (p n) = 0 := by
  intro n
  induction n generalizing p with
  | zero =>
    ext j
    have h0 := congr_arg (fun F : ℕ →₀ (ℕ →₀ S) ↦ F j 0) h
    simpa [applyRightShifted_apply_zero_zero] using h0
  | succ n ih =>
    let q : ℕ →₀ R := Finsupp.comapDomain (· + 1) p (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
    have hq_apply : ∀ k : ℕ, q k = p (k + 1) := fun _ ↦ rfl
    have hp : p = Finsupp.single 0 (p 0) + mulLambda (K := K) q := by
      ext k
      rcases k with _ | k
      · simp
      · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, mulLambda_apply_succ]
        rw [ite_eq_right (fun h0 ↦ absurd h0 (Nat.succ_ne_zero k).symm), zero_add, hq_apply]
    have hg0 : g (p 0) = 0 := by
      ext j
      have h0 := congr_arg (fun F : ℕ →₀ (ℕ →₀ S) ↦ F j 0) h
      simpa [applyRightShifted_apply_zero_zero] using h0
    have hq0 : applyRightShifted K g q = 0 := by
      apply mulLambdaInner_injective K
      rw [map_zero, ← applyRightShifted_mulLambda]
      have hsingle : applyRightShifted K g (Finsupp.single 0 (p 0)) = 0 := by
        by_cases hp0 : p 0 = 0
        · simp [hp0]
        · simp only [applyRightShifted]
          have hz : trivarAct K ((MvPolynomial.X 1) ^ 0)
              (substAddLambdaMu K (g (0 : R))) = 0 := by
            simp
          rw [Finsupp.sum_single_index hz, hg0, map_zero, map_zero]
      rw [hp, applyRightShifted_add_right, hsingle, zero_add] at h
      exact h
    exact ih hq0

/-- `swapLambdaMu` intertwines `mulLambdaInner` and `mulLambda`. -/
theorem swapLambdaMu_mulLambdaInner {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    (Q : ℕ →₀ (ℕ →₀ S)) :
    swapLambdaMu K (mulLambdaInner (K := K) Q) = mulLambda (K := K) (swapLambdaMu K Q) := by
  ext i j
  rcases i with _ | i <;> simp [mulLambdaInner_apply]

/-- `swapLambdaMu` intertwines `mulLambda` and `mulLambdaInner`. -/
theorem swapLambdaMu_mulLambda {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    (Q : ℕ →₀ (ℕ →₀ S)) :
    swapLambdaMu K (mulLambda (K := K) Q) = mulLambdaInner (K := K) (swapLambdaMu K Q) := by
  ext i j
  rcases j with _ | j <;> simp [mulLambdaInner_apply]

private lemma trivarAct_neg {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    (P : MvPolynomial (Fin 3) K) (Q : ℕ →₀ (ℕ →₀ S)) :
    trivarAct K (-P) Q = -trivarAct K P Q := by
  apply eq_neg_of_add_eq_zero_left
  rw [← trivarAct_add, neg_add_cancel, trivarAct_zero]

private lemma trivarAct_sub {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    (P₁ P₂ : MvPolynomial (Fin 3) K) (Q : ℕ →₀ (ℕ →₀ S)) :
    trivarAct K (P₁ - P₂) Q = trivarAct K P₁ Q - trivarAct K P₂ Q := by
  rw [sub_eq_add_neg, trivarAct_add, trivarAct_neg, ← sub_eq_add_neg]

private lemma swapLambdaMu_substAddLambdaMu {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    (q : ℕ →₀ S) :
    swapLambdaMu K (substAddLambdaMu K q) = substAddLambdaMu K q := by
  induction q using Finsupp.induction_linear with
  | zero => simp
  | add q₁ q₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single d s =>
    by_cases hs : s = 0
    · subst hs; simp
    · simp only [substAddLambdaMu, LinearMap.coe_mk, AddHom.coe_mk]
      have hz : trivarAct K ((MvPolynomial.X 1 + MvPolynomial.X 2) ^ d)
          (Finsupp.single 0 (Finsupp.single 0 (0 : S))) = 0 := by simp
      rw [Finsupp.sum_single_index hz]
      clear hs hz
      induction d with
      | zero =>
        ext i j
        by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
      | succ d ih =>
        rw [pow_succ', trivarAct_mul, trivarAct_add, map_add, trivarAct_X_single,
          trivarAct_X_single, swapLambdaMu_mulLambdaInner, swapLambdaMu_mulLambda, ih]
        abel

private lemma substAddLambdaMu_mulLambda {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    (q : ℕ →₀ S) :
    substAddLambdaMu K (mulLambda (K := K) q) =
      trivarAct K (MvPolynomial.X 1 + MvPolynomial.X 2) (substAddLambdaMu K q) := by
  induction q using Finsupp.induction_linear with
  | zero => simp
  | add q₁ q₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single d s =>
    by_cases hs : s = 0
    · subst hs; simp
    · simp only [substAddLambdaMu, LinearMap.coe_mk, AddHom.coe_mk, mulLambda_single]
      have hz1 : trivarAct K ((MvPolynomial.X 1 + MvPolynomial.X 2) ^ (d + 1))
          (Finsupp.single 0 (Finsupp.single 0 (0 : S))) = 0 := by simp
      have hz2 : trivarAct K ((MvPolynomial.X 1 + MvPolynomial.X 2) ^ d)
          (Finsupp.single 0 (Finsupp.single 0 (0 : S))) = 0 := by simp
      rw [Finsupp.sum_single_index hz1, Finsupp.sum_single_index hz2, pow_succ', trivarAct_mul]

private lemma applyRightShifted_smul_poly_X {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    [Module (Polynomial K) R]
    {g : R →ₗ[K] (ℕ →₀ S)}
    (hg : ∀ u : R, g ((Polynomial.X : Polynomial K) • u) = -mulLambda (K := K) (g u))
    (p : ℕ →₀ R) :
    applyRightShifted K g ((Polynomial.X : Polynomial K) • p) =
      trivarAct K (-MvPolynomial.X 1 - MvPolynomial.X 2) (applyRightShifted K g p) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ ih₁ ih₂ => simp only [smul_add, applyRightShifted_add_right, ih₁, ih₂, map_add]
  | single n u =>
    by_cases hu : u = 0
    · subst hu; simp
    · simp only [applyRightShifted, Finsupp.smul_single]
      have hz1 : trivarAct K ((MvPolynomial.X 1) ^ n) (substAddLambdaMu K (g 0)) = 0 := by simp
      rw [Finsupp.sum_single_index hz1, Finsupp.sum_single_index hz1, hg u, map_neg,
        substAddLambdaMu_mulLambda, map_neg]
      have hcomm : trivarAct K ((MvPolynomial.X 1) ^ n)
          (trivarAct K (MvPolynomial.X 1 + MvPolynomial.X 2) (substAddLambdaMu K (g u))) =
          trivarAct K (MvPolynomial.X 1 + MvPolynomial.X 2)
            (trivarAct K ((MvPolynomial.X 1) ^ n) (substAddLambdaMu K (g u))) := by
        rw [← trivarAct_mul, mul_comm, trivarAct_mul]
      rw [hcomm, trivarAct_sub, trivarAct_neg, trivarAct_add]
      abel

/-- For any left conformal sesquilinear map `g`, substituting `λ ↦ -∂ - λ` in the left
argument of `applyRightShifted K g` swaps the parameters `λ` and `μ`. -/
theorem applyRightShifted_substNegPartialSubLambda {S : Type w} [AddCommGroup S] [Module K S]
    [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]
    [Module (Polynomial K) R] [IsScalarTower K (Polynomial K) R]
    {g : R →ₗ[K] (ℕ →₀ S)}
    (hg : ∀ u : R, g ((Polynomial.X : Polynomial K) • u) = -mulLambda (K := K) (g u))
    (p : ℕ →₀ R) :
    applyRightShifted K g (substNegPartialSubLambda K p) =
      swapLambdaMu K (applyRightShifted K g p) := by
  have hstep : ∀ q : ℕ →₀ R,
      applyRightShifted K g
        (bivarAct K (-Polynomial.C (Polynomial.X : Polynomial K) - Polynomial.X) q) =
      mulLambda (K := K) (applyRightShifted K g q) := by
    intro q
    rw [bivarAct_sub, bivarAct_X, ← Polynomial.C_neg, bivarAct_C, neg_smul,
      applyRightShifted_sub_right, applyRightShifted_neg_right,
      applyRightShifted_smul_poly_X K hg, applyRightShifted_mulLambda, trivarAct_sub,
      trivarAct_neg, trivarAct_X_single, trivarAct_X_single]
    abel
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ ih₁ ih₂ => simp only [map_add, applyRightShifted_add_right, ih₁, ih₂]
  | single n u =>
    induction n with
    | zero =>
      by_cases hu : u = 0
      · subst hu; simp
      · simp only [substNegPartialSubLambda_single_zero, applyRightShifted]
        have hz : trivarAct K ((MvPolynomial.X 1) ^ 0) (substAddLambdaMu K (g 0)) = 0 := by simp
        rw [Finsupp.sum_single_index hz, pow_zero, trivarAct_one, swapLambdaMu_substAddLambdaMu]
    | succ n ih =>
      have hmul := substNegPartialSubLambda_mulLambda K (Finsupp.single n u)
      have hs := (mulLambda_single K n u).symm
      rw [mulLambda_single] at hmul
      rw [hmul, hstep, ih, hs, applyRightShifted_mulLambda, swapLambdaMu_mulLambdaInner]

end ApplyParams

section ConformalDefs

variable (K : Type u) (R : Type v) [CommRing K] [AddCommGroup R]
  [Module K R] [Module (Polynomial K) R] [IsScalarTower K (Polynomial K) R]

/-- A conformal algebra over `K` is a `K[∂]`-module `R` equipped with a `K`-bilinear
`λ`-multiplication `lambdaMul : R →ₗ[K] R →ₗ[K] (ℕ →₀ R)` satisfying conformal
sesquilinearity: `(∂ • a)_λ b = -λ (a_λ b)` and `a_λ (∂ • b) = (∂ + λ) (a_λ b)`. -/
class ConformalAlgebra where
  /-- The `λ`-multiplication `a_λ b ∈ R[λ]`. -/
  lambdaMul : R →ₗ[K] R →ₗ[K] (ℕ →₀ R)
  /-- Left conformal sesquilinearity: `(∂ • a)_λ b = -λ (a_λ b)`. -/
  partial_lambdaMul (a b : R) :
    lambdaMul ((Polynomial.X : Polynomial K) • a) b = -mulLambda (K := K) (lambdaMul a b)
  /-- Right conformal sesquilinearity: `a_λ (∂ • b) = (∂ + λ) (a_λ b)`. -/
  lambdaMul_partial (a b : R) :
    lambdaMul a ((Polynomial.X : Polynomial K) • b) =
      (Polynomial.X : Polynomial K) • lambdaMul a b + mulLambda (K := K) (lambdaMul a b)

/-- A Lie conformal algebra over `K` is a conformal algebra `(R, [·_λ ·])` satisfying
conformal skew-symmetry `[a_λ b] = -[b_{-∂-λ} a]` and the conformal Jacobi identity
`[a_λ [b_μ c]] - [b_μ [a_λ c]] = [[a_λ b]_{λ+μ} c]`. -/
class LieConformalAlgebra extends ConformalAlgebra K R where
  /-- Conformal skew-symmetry: `[a_λ b] = -[b_{-∂-λ} a]`. -/
  lambdaMul_skew (a b : R) :
    lambdaMul a b = -substNegPartialSubLambda K (lambdaMul b a)
  /-- Conformal Jacobi identity: `[a_λ [b_μ c]] - [b_μ [a_λ c]] = [[a_λ b]_{λ+μ} c]`. -/
  lambdaMul_jacobi (a b c : R) :
    applyLeftParam K (lambdaMul a) (lambdaMul b c) -
      swapLambdaMu K (applyLeftParam K (lambdaMul b) (lambdaMul a c)) =
      applyRightShifted K (lambdaMul.flip c) (lambdaMul a b)

end ConformalDefs

namespace ConformalAlgebra

variable (K : Type u) {R : Type v} [CommRing K] [AddCommGroup R]
  [Module K R] [Module (Polynomial K) R] [IsScalarTower K (Polynomial K) R]
  [ConformalAlgebra K R]

/-- The `n`-th product `a_{(n)} b = n! • [a_λ b]_n` extracted from the `λ`-multiplication. -/
def nProduct (a : R) (n : ℕ) (b : R) : R :=
  (Nat.factorial n : K) • (lambdaMul (K := K) a b n)

omit [IsScalarTower K (Polynomial K) R] in
/-- Definition of `nProduct`. -/
theorem nProduct_def :
    nProduct K (R := R) = fun a n b ↦ (Nat.factorial n : K) • (lambdaMul (K := K) a b n) := by
  rfl

omit [IsScalarTower K (Polynomial K) R] in
/-- Evaluation of `nProduct`. -/
@[simp, grind =] theorem nProduct_apply (a : R) (n : ℕ) (b : R) :
    nProduct K a n b = (Nat.factorial n : K) • (lambdaMul (K := K) a b n) := by rfl

omit [IsScalarTower K (Polynomial K) R] in
/-- Locality (L0): for every `a, b ∈ R`, there exists `N` such that `a_{(n)} b = 0` for all
`n ≥ N`. -/
theorem nProduct_locality (a b : R) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → nProduct K a n b = 0 := by
  classical
  refine ⟨(lambdaMul (K := K) a b).support.sup id + 1, fun n hn ↦ ?_⟩
  have hnotin : n ∉ (lambdaMul (K := K) a b).support := by
    intro hmem
    have hle : n ≤ (lambdaMul (K := K) a b).support.sup id := Finset.le_sup (f := id) hmem
    omega
  rw [nProduct_apply, Finsupp.notMem_support_iff.mp hnotin, smul_zero]

omit [IsScalarTower K (Polynomial K) R] in
/-- Left `n`-product derivation property (L1a) at `n = 0`: `(∂ a)_{(0)} b = 0`. -/
theorem partial_nProduct_zero (a b : R) :
    nProduct K ((Polynomial.X : Polynomial K) • a) 0 b = 0 := by
  simp [nProduct_apply, partial_lambdaMul]

omit [IsScalarTower K (Polynomial K) R] in
/-- Left `n`-product derivation property (L1a) at `n + 1`:
`(∂ a)_{(n+1)} b = -(n+1) a_{(n)} b`. -/
theorem partial_nProduct_succ (a b : R) (n : ℕ) :
    nProduct K ((Polynomial.X : Polynomial K) • a) (n + 1) b =
      -((n + 1 : ℕ) : K) • nProduct K a n b := by
  simp only [nProduct_apply, partial_lambdaMul, Finsupp.coe_neg, Pi.neg_apply,
    mulLambda_apply_succ, Nat.factorial_succ, Nat.cast_mul, smul_neg, mul_smul]
  rw [neg_smul]

omit [IsScalarTower K (Polynomial K) R] in
/-- Right `n`-product derivation property (L1b) at `n = 0`:
`a_{(0)} (∂ b) = ∂(a_{(0)} b)`. -/
theorem nProduct_partial_zero (a b : R) :
    nProduct K a 0 ((Polynomial.X : Polynomial K) • b) =
      (Polynomial.X : Polynomial K) • nProduct K a 0 b := by
  simp [nProduct_apply, lambdaMul_partial]

/-- Right `n`-product derivation property (L1b) at `n + 1`:
`a_{(n+1)} (∂ b) = ∂(a_{(n+1)} b) + (n+1) a_{(n)} b`. -/
theorem nProduct_partial_succ (a b : R) (n : ℕ) :
    nProduct K a (n + 1) ((Polynomial.X : Polynomial K) • b) =
      (Polynomial.X : Polynomial K) • nProduct K a (n + 1) b +
        ((n + 1 : ℕ) : K) • nProduct K a n b := by
  simp only [nProduct_apply, lambdaMul_partial, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
    Pi.smul_apply, mulLambda_apply_succ, smul_add, Nat.factorial_succ, Nat.cast_mul, mul_smul]
  congr 1
  rw [smul_poly_comm (Nat.factorial n : K) (Polynomial.X : Polynomial K),
    smul_poly_comm ((n + 1 : ℕ) : K) (Polynomial.X : Polynomial K)]

end ConformalAlgebra

section LieConformalStructures

variable (K : Type u) (R : Type v) [CommRing K] [AddCommGroup R]
  [Module K R] [Module (Polynomial K) R] [IsScalarTower K (Polynomial K) R]
  [LieConformalAlgebra K R]

/-- The center `Z(R) = {x ∈ R | ∀ y ∈ R, [x_λ y] = 0}` of a Lie conformal algebra `R`. -/
def LieConformalAlgebra.center : Submodule (Polynomial K) R where
  carrier := {x : R | ∀ y : R, ConformalAlgebra.lambdaMul (K := K) x y = 0}
  add_mem' hx hy y := by simp [hx y, hy y]
  zero_mem' y := by simp
  smul_mem' f x hx y := by
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ ih₁ ih₂ => simp [add_smul, ih₁, ih₂]
    | monomial n c =>
      induction n with
      | zero =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, mul_one]
        have hc : (Polynomial.C c : Polynomial K) • x = c • x := by
          change algebraMap K (Polynomial K) c • x = c • x
          exact algebraMap_smul (Polynomial K) c x
        rw [hc, LinearMap.map_smul, LinearMap.smul_apply, hx y, smul_zero]
      | succ n ih =>
        have hsucc : Polynomial.monomial (n + 1) c =
            (Polynomial.X : Polynomial K) * Polynomial.monomial n c := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
            pow_succ', mul_left_comm]
        rw [hsucc, mul_smul, ConformalAlgebra.partial_lambdaMul, ih, map_zero, neg_zero]

/-- Membership characterization for `LieConformalAlgebra.center`. -/
@[simp, grind =] theorem LieConformalAlgebra.mem_center_iff {x : R} :
    x ∈ LieConformalAlgebra.center K R ↔ ∀ y : R, ConformalAlgebra.lambdaMul (K := K) x y = 0 :=
  Iff.rfl

/-- An ideal of a Lie conformal algebra `R` is a `K[∂]`-submodule `I` closed under left
`λ`-brackets: for all `a ∈ I` and `b ∈ R`, every coefficient of `[a_λ b]` lies in `I`. -/
@[ext] structure LieConformalIdeal extends Submodule (Polynomial K) R where
  /-- Closure under all coefficients of `[a_λ b]` for `a ∈ carrier` and `b ∈ R`. -/
  lambdaMul_mem' {a : R} (ha : a ∈ carrier) (b : R) (n : ℕ) :
    ConformalAlgebra.lambdaMul (K := K) a b n ∈ carrier

/-- The ideal bracket `[I · J]` spanned over `K[∂]` by all coefficients of `[a_λ b]` for
`a ∈ I` and `b ∈ J`. -/
noncomputable def LieConformalIdeal.bracket (I J : LieConformalIdeal K R) :
    Submodule (Polynomial K) R :=
  Submodule.span (Polynomial K)
    {z : R | ∃ a ∈ I.toSubmodule, ∃ b ∈ J.toSubmodule, ∃ n : ℕ,
      z = ConformalAlgebra.lambdaMul (K := K) a b n}

/-- The lower central series `R^1 = R`, `R^{k+1} = [R^k · R]` (0-indexed: `0 ↦ ⊤`,
`k + 1 ↦ [R^k · ⊤]`). -/
@[expose] noncomputable def LieConformalAlgebra.lowerCentralSeries :
    ℕ → Submodule (Polynomial K) R
  | 0 => ⊤
  | k + 1 =>
    Submodule.span (Polynomial K)
      {z : R | ∃ a ∈ lowerCentralSeries k, ∃ b : R, ∃ n : ℕ,
        z = ConformalAlgebra.lambdaMul (K := K) a b n}

/-- The derived series `R^{[1]} = R`, `R^{[k+1]} = [R^{[k]} · R^{[k]}]` (0-indexed). -/
@[expose] noncomputable def LieConformalAlgebra.derivedSeries :
    ℕ → Submodule (Polynomial K) R
  | 0 => ⊤
  | k + 1 =>
    Submodule.span (Polynomial K)
      {z : R | ∃ a ∈ derivedSeries k, ∃ b ∈ derivedSeries k, ∃ n : ℕ,
        z = ConformalAlgebra.lambdaMul (K := K) a b n}

/-- A Lie conformal algebra `R` is nilpotent if some term of its lower central series vanishes. -/
@[expose] def LieConformalAlgebra.IsNilpotent : Prop :=
  ∃ n : ℕ, LieConformalAlgebra.lowerCentralSeries K R n = ⊥

/-- A Lie conformal algebra `R` is solvable if some term of its derived series vanishes. -/
@[expose] def LieConformalAlgebra.IsSolvable : Prop :=
  ∃ n : ℕ, LieConformalAlgebra.derivedSeries K R n = ⊥

end LieConformalStructures

section MorphismsAndDerivations

variable (K : Type u) (R : Type v) (S : Type w) [CommRing K]
  [AddCommGroup R] [Module K R] [Module (Polynomial K) R] [IsScalarTower K (Polynomial K) R]
  [AddCommGroup S] [Module K S] [Module (Polynomial K) S] [IsScalarTower K (Polynomial K) S]

/-- A homomorphism of Lie conformal algebras over `K` is a `K[∂]`-linear map preserving the
`λ`-bracket coefficientwise. -/
@[ext] structure LieConformalHom [LieConformalAlgebra K R] [LieConformalAlgebra K S]
    extends R →ₗ[Polynomial K] S where
  /-- Compatibility with the `λ`-bracket: `φ([a_λ b]) = [φ(a)_λ φ(b)]`. -/
  map_lambdaMul' (a b : R) :
    (ConformalAlgebra.lambdaMul (K := K) a b).mapRange toLinearMap (map_zero toLinearMap) =
      ConformalAlgebra.lambdaMul (K := K) (toLinearMap a) (toLinearMap b)

/-- An isomorphism of Lie conformal algebras over `K`. -/
@[ext] structure LieConformalEquiv [LieConformalAlgebra K R] [LieConformalAlgebra K S]
    extends R ≃ₗ[Polynomial K] S where
  /-- Compatibility with the `λ`-bracket: `φ([a_λ b]) = [φ(a)_λ φ(b)]`. -/
  map_lambdaMul' (a b : R) :
    (ConformalAlgebra.lambdaMul (K := K) a b).mapRange toLinearEquiv (map_zero toLinearEquiv) =
      ConformalAlgebra.lambdaMul (K := K) (toLinearEquiv a) (toLinearEquiv b)

/-- A conformal linear map `φ_λ : M → N` between `K[∂]`-modules is a `K`-linear map
`M →ₗ[K] (ℕ →₀ N)` satisfying `∂_N (φ_λ m) - φ_λ (∂_M m) = -λ (φ_λ m)`. -/
@[ext] structure ConformalLinearMap (M : Type v) (N : Type w)
    [AddCommGroup M] [Module K M] [Module (Polynomial K) M] [IsScalarTower K (Polynomial K) M]
    [AddCommGroup N] [Module K N] [Module (Polynomial K) N] [IsScalarTower K (Polynomial K) N]
    extends M →ₗ[K] (ℕ →₀ N) where
  /-- Conformal equivariance `[∂, φ_λ] = -λ φ_λ`. -/
  partial_comm' (m : M) :
    (Polynomial.X : Polynomial K) • toLinearMap m -
      toLinearMap ((Polynomial.X : Polynomial K) • m) =
      -mulLambda (K := K) (toLinearMap m)

/-- A conformal module `M` over a Lie conformal algebra `R`. -/
class ConformalModule [LieConformalAlgebra K R] where
  /-- The conformal action `a_λ v ∈ M[λ]`. -/
  action : R →ₗ[K] S →ₗ[K] (ℕ →₀ S)
  /-- Left sesquilinearity `(∂ a)_λ v = -λ a_λ v`. -/
  partial_action (a : R) (v : S) :
    action ((Polynomial.X : Polynomial K) • a) v = -mulLambda (K := K) (action a v)
  /-- Right sesquilinearity `a_λ (∂ v) = (∂ + λ) a_λ v`. -/
  action_partial (a : R) (v : S) :
    action a ((Polynomial.X : Polynomial K) • v) =
      (Polynomial.X : Polynomial K) • action a v + mulLambda (K := K) (action a v)
  /-- Conformal module Jacobi identity `[a_λ b]_{λ+μ} v = a_λ (b_μ v) - b_μ (a_λ v)`. -/
  action_jacobi (a b : R) (v : S) :
    applyRightShifted K (action.flip v) (ConformalAlgebra.lambdaMul (K := K) a b) =
      applyLeftParam K (action a) (action b v) -
        swapLambdaMu K (applyLeftParam K (action b) (action a v))

/-- A conformal derivation `d_λ` of a Lie conformal algebra `R` is a conformal linear endomorphism
of `R` satisfying `d_λ([x_μ y]) = [(d_λ x)_{λ+μ} y] + [x_μ (d_λ y)]`. -/
@[ext] structure ConformalDerivation [LieConformalAlgebra K R] extends
    ConformalLinearMap K R R where
  /-- Conformal Leibniz rule `d_λ([x_μ y]) = [(d_λ x)_{λ+μ} y] + [x_μ (d_λ y)]`. -/
  leibniz' (x y : R) :
    applyLeftParam K toLinearMap (ConformalAlgebra.lambdaMul (K := K) x y) =
      applyRightShifted K ((ConformalAlgebra.lambdaMul (K := K)).flip y) (toLinearMap x) +
        swapLambdaMu K (applyLeftParam K (ConformalAlgebra.lambdaMul (K := K) x) (toLinearMap y))

/-- Extensionality for `ConformalDerivation` in terms of underlying `K`-linear maps. -/
theorem ConformalDerivation.ext_toLinearMap [LieConformalAlgebra K R]
    {d₁ d₂ : ConformalDerivation K R} (h : d₁.toLinearMap = d₂.toLinearMap) : d₁ = d₂ := by
  cases d₁ with | mk f₁ _ => cases d₂ with | mk f₂ _ =>
  cases f₁ with | mk g₁ _ => cases f₂ with | mk g₂ _ =>
  simp only at h
  subst h
  rfl

/-- The inner conformal derivation `(ad a)_λ b = [a_λ b]` induced by `a ∈ R`. -/
def innerConformalDerivation [LieConformalAlgebra K R] (a : R) : ConformalDerivation K R where
  toLinearMap := ConformalAlgebra.lambdaMul (K := K) a
  partial_comm' m := by
    rw [ConformalAlgebra.lambdaMul_partial]
    abel
  leibniz' x y := by
    rw [← LieConformalAlgebra.lambdaMul_jacobi]
    abel

/-- Evaluation of `innerConformalDerivation`. -/
@[simp, grind =] theorem innerConformalDerivation_apply [LieConformalAlgebra K R] (a b : R) :
    (innerConformalDerivation K R a).toLinearMap b = ConformalAlgebra.lambdaMul (K := K) a b := by
  rfl

/-- A Lie conformal algebra `R` is complete if its center is trivial and every conformal
derivation of `R` is inner. -/
@[expose] def LieConformalAlgebra.IsComplete [LieConformalAlgebra K R] : Prop :=
  LieConformalAlgebra.center K R = ⊥ ∧
    ∀ d : ConformalDerivation K R, ∃ a : R, d = innerConformalDerivation K R a

/-- Characterization of `LieConformalAlgebra.IsComplete`. -/
theorem LieConformalAlgebra.isComplete_iff [LieConformalAlgebra K R] :
    LieConformalAlgebra.IsComplete K R ↔
      LieConformalAlgebra.center K R = ⊥ ∧
        ∀ d : ConformalDerivation K R, ∃ a : R, d = innerConformalDerivation K R a :=
  Iff.rfl

/-- A Rota--Baxter operator of weight `h : K` on a Lie conformal algebra `R` is a `K[∂]`-linear
endomorphism `T : R →ₗ[Polynomial K] R` satisfying
`[T(a)_λ T(b)] = T([T(a)_λ b] + [a_λ T(b)] + h [a_λ b])`. -/
@[expose] def IsLieConformalRotaBaxterOp [LieConformalAlgebra K R]
    (h : K) (T : R →ₗ[Polynomial K] R) : Prop :=
  ∀ a b : R,
    ConformalAlgebra.lambdaMul (K := K) (T a) (T b) =
      (ConformalAlgebra.lambdaMul (K := K) (T a) b +
        ConformalAlgebra.lambdaMul (K := K) a (T b) +
        h • ConformalAlgebra.lambdaMul (K := K) a b).mapRange T (map_zero T)

/-- Unfolding lemma for `IsLieConformalRotaBaxterOp`. -/
theorem isLieConformalRotaBaxterOp_def [LieConformalAlgebra K R] (h : K)
    (T : R →ₗ[Polynomial K] R) :
    IsLieConformalRotaBaxterOp K R h T ↔
      ∀ a b : R, ConformalAlgebra.lambdaMul (K := K) (T a) (T b) =
        (ConformalAlgebra.lambdaMul (K := K) (T a) b +
          ConformalAlgebra.lambdaMul (K := K) a (T b) +
          h • ConformalAlgebra.lambdaMul (K := K) a b).mapRange T (map_zero T) :=
  Iff.rfl

/-- Simplification characterization of `IsLieConformalRotaBaxterOp`. -/
@[simp, grind =] theorem isLieConformalRotaBaxterOp_iff [LieConformalAlgebra K R] {h : K}
    {T : R →ₗ[Polynomial K] R} :
    IsLieConformalRotaBaxterOp K R h T ↔
      ∀ a b : R, ConformalAlgebra.lambdaMul (K := K) (T a) (T b) =
        (ConformalAlgebra.lambdaMul (K := K) (T a) b +
          ConformalAlgebra.lambdaMul (K := K) a (T b) +
          h • ConformalAlgebra.lambdaMul (K := K) a b).mapRange T (map_zero T) :=
  Iff.rfl

/-- Weight scaling for Lie conformal Rota--Baxter operators: if `T` has weight `h`, then
`Polynomial.C c • T` has weight `c * h`. -/
theorem IsLieConformalRotaBaxterOp.smul [LieConformalAlgebra K R] {h : K} (c : K)
    {T : R →ₗ[Polynomial K] R} (hT : IsLieConformalRotaBaxterOp K R h T) :
    IsLieConformalRotaBaxterOp K R (c * h) ((Polynomial.C c : Polynomial K) • T) := by
  intro a b
  have h0 := hT a b
  have hc : ∀ u : R, (Polynomial.C c : Polynomial K) • u = c • u := fun u ↦ by
    change algebraMap K (Polynomial K) c • u = c • u
    exact algebraMap_smul (Polynomial K) c u
  ext n
  have hn := congr_arg (fun p : ℕ →₀ R ↦ p n) h0
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    Finsupp.mapRange_apply] at hn
  simp only [LinearMap.smul_apply, hc, LinearMap.map_smul_of_tower,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.mapRange_apply,
    map_add, hn, smul_add, mul_smul]

/-- The zero endomorphism is a Rota--Baxter operator of weight `h`. -/
theorem isLieConformalRotaBaxterOp_zero [LieConformalAlgebra K R] (h : K) :
    IsLieConformalRotaBaxterOp K R h 0 := fun _ _ ↦ by ext n; simp

/-- `-LinearMap.id` is a Rota--Baxter operator of weight `1`. -/
theorem isLieConformalRotaBaxterOp_neg_id [LieConformalAlgebra K R] :
    IsLieConformalRotaBaxterOp K R (1 : K) (-LinearMap.id) := fun _ _ ↦ by ext n; simp

/-- If `T` is a Rota--Baxter operator of weight `1` on a Lie conformal algebra `R`, then
`T' = -T - LinearMap.id` is also a Rota--Baxter operator of weight `1`. -/
theorem IsLieConformalRotaBaxterOp.neg_sub_id [LieConformalAlgebra K R]
    {T : R →ₗ[Polynomial K] R} (hT : IsLieConformalRotaBaxterOp K R (1 : K) T) :
    IsLieConformalRotaBaxterOp K R (1 : K) (-T - LinearMap.id) := by
  intro a b
  have h0 := hT a b
  ext n
  have hn := congr_arg (fun p : ℕ →₀ R ↦ p n) h0
  simp only [Finsupp.coe_add, Pi.add_apply, one_smul, Finsupp.mapRange_apply] at hn
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.id_coe, id_eq, map_neg, map_sub,
    map_add, Finsupp.coe_neg, Finsupp.coe_sub, Finsupp.coe_add, Pi.neg_apply,
    Pi.sub_apply, Pi.add_apply, one_smul, Finsupp.mapRange_apply, hn]
  abel

end MorphismsAndDerivations

end Conformal
