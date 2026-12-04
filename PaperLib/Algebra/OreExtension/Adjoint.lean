/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.OreExtension.Factorization
public import TauCeti.Algebra.OreExtension.Derivation

import Mathlib.Algebra.Field.Opposite
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FieldSimp

/-!
# Formal Adjoints, Differential Operator Actions, and Minimal Annihilating Operators

This module develops the formal adjoint anti-automorphism on differential operator rings,
differential operator module actions on differential algebra extensions, D-finiteness, minimal
monic annihilating operators, and the Abramov–van Hoeij integration identities. All results are
proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.OreExtension.adjointAlgHom`, `PaperLib.OreExtension.adjoint`,
  `PaperLib.OreExtension.adjointAlgEquiv`: formal adjoint anti-automorphism on differential
  operator rings `OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)`.
* `PaperLib.OreExtension.diffOpActionAlgHom`, `PaperLib.OreExtension.diffOpAction`: left module
  action of differential operators on differential algebra extensions.
* `PaperLib.OreExtension.annIdeal`, `PaperLib.OreExtension.IsDFinite`,
  `PaperLib.OreExtension.minAnnOp`: annihilating left ideals, D-finiteness, and minimal monic
  annihilating operators over differential field extensions.
* `PaperLib.OreExtension.ratFuncDeriv`: standard `ℚ`-linear differentiation `d/dt` on
  `FractionRing (Polynomial ℚ)`.

## Main results

* `PaperLib.OreExtension.adjoint_adjoint`, `PaperLib.OreExtension.natDegree_adjoint`,
  `PaperLib.OreExtension.leadingCoeff_adjoint`, `PaperLib.OreExtension.adjoint_eq_zero_iff`:
  involutivity, degree preservation, and leading-coefficient transformation of the formal adjoint.
* `PaperLib.OreExtension.diffOpAction_eq_sum`: finite-sum expansion of the differential operator
  action in terms of iterated derivations.
* `PaperLib.OreExtension.diffOpAction_adjoint_one_sub_C_mul`,
  `PaperLib.OreExtension.existsUnique_one_sub_C_mul_eq_X_mul`,
  `PaperLib.OreExtension.natDegree_and_leadingCoeff_of_C_mul_add_X_mul_eq_one`,
  `PaperLib.OreExtension.Monic.natDegree_and_leadingCoeff_of_C_mul_add_X_mul_eq_one`,
  `PaperLib.OreExtension.mul_X_eq_of_C_mul_add_X_mul`,
  `PaperLib.OreExtension.exists_sol_adjoint_of_one_sub_X_mul`: Abramov–van Hoeij one-step operator
  identities over differential fields.
* `PaperLib.OreExtension.isDFinite_iff_exists_ne_zero`, `PaperLib.OreExtension.minAnnOp_monic`,
  `PaperLib.OreExtension.span_minAnnOp`, `PaperLib.OreExtension.mem_annIdeal_iff_rightDvd`,
  `PaperLib.OreExtension.eq_minAnnOp_of_monic_of_natDegree_le`: characterization and minimality
  of `minAnnOp`.
* `PaperLib.OreExtension.isDFinite_zero`, `PaperLib.OreExtension.minAnnOp_zero`,
  `PaperLib.OreExtension.isDFinite_of_deriv`, `PaperLib.OreExtension.isDFinite_deriv`,
  `PaperLib.OreExtension.isDFinite_add`, `PaperLib.OreExtension.isDFinite_neg`,
  `PaperLib.OreExtension.isDFinite_sub`, `PaperLib.OreExtension.isDFinite_smul`: closure
  properties of D-finiteness.
* `PaperLib.OreExtension.minAnnOp_integral_of_no_sol`,
  `PaperLib.OreExtension.minAnnOp_integral_of_sol`: Abramov–van Hoeij minimal-operator integration
  formulas with and without adjoint solutions.
* `PaperLib.OreExtension.abramov_van_hoeij_witnesses_ratFunc`: concrete rational-function examples
  realizing both branches of the Abramov–van Hoeij integration theorem on
  `FractionRing (Polynomial ℚ)`.

## References

* S. A. Abramov and M. van Hoeij, *Integration of solutions of linear functional equations*,
  Integral Transforms Spec. Funct. **8** (1999), 3–12, `doi:10.1080/10652469908819212`.
* M. Bronstein, *Symbolic Integration I*, Springer-Verlag, Berlin, 1997,
  `doi:10.1007/978-3-662-03386-9`.
* S. C. Coutinho, *A Primer of Algebraic D-Modules*, Cambridge University Press, 1995,
  `doi:10.1017/cbo9780511623653`.
* K. R. Goodearl and R. B. Warfield, *An Introduction to Noncommutative Noetherian Rings*,
  2nd ed., London Mathematical Society Student Texts **61**, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511841699`, ISBN 0-521-54537-4.
* M. van der Put and M. F. Singer, *Galois Theory of Linear Differential Equations*,
  Springer-Verlag, Berlin, 2003, `doi:10.1007/978-3-642-55750-7`.
-/

public section

noncomputable section

namespace PaperLib.OreExtension

open TauCeti TauCeti.OreExtension

/-! ### 1. Formal adjoint anti-automorphism -/

section FormalAdjoint

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The `R`-algebra homomorphism from
`OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)` into its opposite
algebra sending `C a` to `MulOpposite.op (C a)` and `X` to `MulOpposite.op (-X)`. -/
def adjointAlgHom (δ : TauCeti.derivationLieAlgebra R A) :
    OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ) →ₐ[R]
      (OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ))ᵐᵒᵖ :=
  liftAlgHom
    { toFun := fun a ↦ MulOpposite.op (C a)
      map_one' := by simp
      map_mul' := fun a b ↦ by rw [mul_comm a b, C_mul, MulOpposite.op_mul]
      map_zero' := by simp
      map_add' := fun a b ↦ by rw [map_add, MulOpposite.op_add]
      commutes' := fun r ↦ by rw [MulOpposite.algebraMap_apply, algebraMap_apply] }
    (MulOpposite.op (-X))
    fun a ↦ MulOpposite.unop_injective <| by
      simp only [AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        AlgHom.id_apply, MulOpposite.unop_add, MulOpposite.unop_mul, MulOpposite.unop_op]
      have h := X_mul_C_sub_C_mul_X δ a
      rw [derivationLieAlgebra.coe_toSigmaDerivation, mul_neg, neg_mul, ← sub_eq_zero]
      rw [← sub_eq_zero] at h
      rw [← h]
      abel

/-- `adjointAlgHom` sends constant operators `C a` to `MulOpposite.op (C a)`. -/
@[simp]
theorem adjointAlgHom_C (δ : TauCeti.derivationLieAlgebra R A) (a : A) :
    adjointAlgHom δ (C a) = MulOpposite.op (C a) := liftAlgHom_C _ _ _ a

/-- `adjointAlgHom` sends the indeterminate `X` to `MulOpposite.op (-X)`. -/
@[simp]
theorem adjointAlgHom_X (δ : TauCeti.derivationLieAlgebra R A) :
    adjointAlgHom δ X = MulOpposite.op (-X) := liftAlgHom_X _ _ _

/-- The formal adjoint anti-automorphism on
`OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)`. -/
@[expose] def adjoint {δ : TauCeti.derivationLieAlgebra R A}
    (P : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)) :
    OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ) :=
  (adjointAlgHom δ P).unop

/-- Definitional unfolding of `PaperLib.OreExtension.adjoint`. -/
theorem adjoint_def {δ : TauCeti.derivationLieAlgebra R A}
    (P : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)) :
    adjoint P = (adjointAlgHom δ P).unop := rfl

/-- The formal adjoint of `0` is `0`. -/
@[simp, grind =] theorem adjoint_zero {δ : TauCeti.derivationLieAlgebra R A} :
    adjoint (0 : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)) = 0 := by
  simp [adjoint_def]

/-- The formal adjoint of `1` is `1`. -/
@[simp, grind =] theorem adjoint_one {δ : TauCeti.derivationLieAlgebra R A} :
    adjoint (1 : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)) = 1 := by
  simp [adjoint_def]

/-- The formal adjoint is additive. -/
@[simp, grind =] theorem adjoint_add {δ : TauCeti.derivationLieAlgebra R A}
    (P Q : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)) :
    adjoint (P + Q) = adjoint P + adjoint Q := by simp [adjoint_def]

/-- The formal adjoint commutes with negation. -/
@[simp, grind =] theorem adjoint_neg {δ : TauCeti.derivationLieAlgebra R A}
    (P : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)) :
    adjoint (-P) = -adjoint P := by simp [adjoint_def]

/-- The formal adjoint commutes with subtraction. -/
@[simp, grind =] theorem adjoint_sub {δ : TauCeti.derivationLieAlgebra R A}
    (P Q : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)) :
    adjoint (P - Q) = adjoint P - adjoint Q := by simp [adjoint_def]

/-- The formal adjoint commutes with `R`-scalar multiplication. -/
@[simp, grind =] theorem adjoint_smul {δ : TauCeti.derivationLieAlgebra R A} (r : R)
    (P : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)) :
    adjoint (r • P) = r • adjoint P := by simp [adjoint_def]

/-- The formal adjoint fixes constant operators `C a`. -/
@[simp, grind =] theorem adjoint_C {δ : TauCeti.derivationLieAlgebra R A} (a : A) :
    adjoint (C (σ := AlgHom.id R A) (δ := derivationLieAlgebra.toSigmaDerivation δ) a) = C a := by
  simp [adjoint_def]

/-- The formal adjoint sends `X` to `-X`. -/
@[simp, grind =] theorem adjoint_X {δ : TauCeti.derivationLieAlgebra R A} :
    adjoint (X : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)) = -X := by
  simp [adjoint_def]

/-- The formal adjoint reverses multiplication: `adjoint (P * Q) = adjoint Q * adjoint P`. -/
@[simp, grind =] theorem adjoint_mul {δ : TauCeti.derivationLieAlgebra R A}
    (P Q : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)) :
    adjoint (P * Q) = adjoint Q * adjoint P := by simp [adjoint_def]

/-- The formal adjoint commutes with natural-number powers. -/
@[simp, grind =] theorem adjoint_pow {δ : TauCeti.derivationLieAlgebra R A}
    (P : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)) (n : ℕ) :
    adjoint (P ^ n) = adjoint P ^ n := by simp [adjoint_def]

/-- The formal adjoint sends `monomial n a` to `(-X) ^ n * C a`. -/
@[simp, grind =] theorem adjoint_monomial {δ : TauCeti.derivationLieAlgebra R A} (n : ℕ) (a : A) :
    adjoint (monomial (σ := AlgHom.id R A) (δ := derivationLieAlgebra.toSigmaDerivation δ) n a) =
      (-X) ^ n * C a := by
  rw [← C_mul_X_pow_eq_monomial, adjoint_mul, adjoint_pow, adjoint_X, adjoint_C]

/-- The formal adjoint is an involution: `adjoint (adjoint P) = P`. -/
@[simp, grind =] theorem adjoint_adjoint {δ : TauCeti.derivationLieAlgebra R A}
    (P : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)) :
    adjoint (adjoint P) = P := by
  let φ : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ) →ₐ[R]
      OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ) :=
    { toFun := fun Q ↦ adjoint (adjoint Q)
      map_one' := by simp
      map_mul' := fun Q₁ Q₂ ↦ by simp
      map_zero' := by simp
      map_add' := fun Q₁ Q₂ ↦ by simp
      commutes' := fun r ↦ by simp [algebraMap_apply] }
  have hφ : φ =
      AlgHom.id R (OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)) :=
    algHom_ext (fun a ↦ by simp [φ]) (by simp [φ])
  exact AlgHom.congr_fun hφ P

/-- Injectivity of the formal adjoint anti-automorphism. -/
theorem adjoint_injective {δ : TauCeti.derivationLieAlgebra R A} :
    Function.Injective
      (adjoint : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ) → _) :=
  Function.LeftInverse.injective adjoint_adjoint

/-- The formal adjoint as an `R`-algebra isomorphism onto the opposite algebra. -/
@[expose] def adjointAlgEquiv (δ : TauCeti.derivationLieAlgebra R A) :
    OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ) ≃ₐ[R]
      (OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ))ᵐᵒᵖ where
  __ := adjointAlgHom δ
  invFun z := adjoint z.unop
  left_inv P := adjoint_adjoint P
  right_inv z := MulOpposite.unop_injective (adjoint_adjoint z.unop)

/-- Forward evaluation of `adjointAlgEquiv` agrees with `adjointAlgHom`. -/
@[simp] theorem adjointAlgEquiv_apply (δ : TauCeti.derivationLieAlgebra R A)
    (P : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)) :
    adjointAlgEquiv δ P = adjointAlgHom δ P := rfl

/-- Inverse evaluation of `adjointAlgEquiv` applies `adjoint` to `z.unop`. -/
@[simp] theorem adjointAlgEquiv_symm_apply (δ : TauCeti.derivationLieAlgebra R A)
    (z : (OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ))ᵐᵒᵖ) :
    (adjointAlgEquiv δ).symm z = adjoint z.unop := rfl

private theorem neg_X_pow_mul_C_eq {δ : TauCeti.derivationLieAlgebra R A} (i : ℕ) (a : A) :
    ((-X : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)) ^ i) * C a =
      monomial i ((-1 : A) ^ i) * C a := by
  have h1 :
      (-1 : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)) ^ i =
        C ((-1 : A) ^ i) := by
    rw [← CRingHom_eq_C, map_pow, map_neg, map_one]
  rw [neg_pow, h1, C_mul_X_pow_eq_monomial]

private theorem natDegree_neg_X_pow_mul_C_le {δ : TauCeti.derivationLieAlgebra R A}
    (i : ℕ) (a : A) :
    (((-X : OreExtension (AlgHom.id R A)
      (derivationLieAlgebra.toSigmaDerivation δ)) ^ i) * C a).natDegree ≤ i := by
  rw [neg_X_pow_mul_C_eq]
  refine (natDegree_mul_le _ _).trans ?_
  simpa using natDegree_monomial_le (σ := AlgHom.id R A)
    (δ := derivationLieAlgebra.toSigmaDerivation δ) i ((-1 : A) ^ i)

private theorem coeff_neg_X_pow_mul_C_self {δ : TauCeti.derivationLieAlgebra R A}
    (i : ℕ) (a : A) :
    coeff (((-X : OreExtension (AlgHom.id R A)
      (derivationLieAlgebra.toSigmaDerivation δ)) ^ i) * C a) i = (-1 : A) ^ i * a := by
  rw [neg_X_pow_mul_C_eq]
  have h := coeff_mul_add_eq_of_natDegree_le
    (natDegree_monomial_le (σ := AlgHom.id R A)
      (δ := derivationLieAlgebra.toSigmaDerivation δ) i ((-1 : A) ^ i))
    (natDegree_C (σ := AlgHom.id R A) (δ := derivationLieAlgebra.toSigmaDerivation δ) a).le
  simpa using h

private theorem adjoint_eq_sum {δ : TauCeti.derivationLieAlgebra R A}
    (P : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)) :
    adjoint P = ∑ i ∈ P.toFinsupp.support, (-X) ^ i * C (coeff P i) := by
  apply MulOpposite.op_injective
  conv_lhs => rw [← sum_monomial_eq P]
  have hop :
      MulOpposite.op (∑ i ∈ P.toFinsupp.support,
        ((-X : OreExtension (AlgHom.id R A)
          (derivationLieAlgebra.toSigmaDerivation δ)) ^ i) * C (coeff P i)) =
      ∑ i ∈ P.toFinsupp.support,
        MulOpposite.op (((-X : OreExtension (AlgHom.id R A)
          (derivationLieAlgebra.toSigmaDerivation δ)) ^ i) * C (coeff P i)) :=
    map_sum (MulOpposite.opAddEquiv :
      OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ) ≃+ _) _ _
  rw [adjoint_def, MulOpposite.op_unop, map_sum, hop]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← adjoint_monomial, adjoint_def, MulOpposite.op_unop]

private theorem natDegree_adjoint_le {δ : TauCeti.derivationLieAlgebra R A}
    (P : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)) :
    (adjoint P).natDegree ≤ P.natDegree := by
  refine natDegree_le_iff.mpr fun m hm ↦ ?_
  rw [adjoint_eq_sum, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi' : i ≤ P.natDegree :=
    le_natDegree_of_ne_zero (by simpa only [coeff_def] using Finsupp.mem_support_iff.mp hi)
  exact coeff_eq_zero_of_natDegree_lt
    ((natDegree_neg_X_pow_mul_C_le i (coeff P i)).trans_lt (lt_of_le_of_lt hi' hm))

/-- The formal adjoint preserves the natural degree of every differential operator. -/
@[simp, grind =] theorem natDegree_adjoint {δ : TauCeti.derivationLieAlgebra R A}
    (P : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)) :
    (adjoint P).natDegree = P.natDegree :=
  le_antisymm (natDegree_adjoint_le P)
    (by simpa only [adjoint_adjoint] using natDegree_adjoint_le (adjoint P))

/-- The leading coefficient of `adjoint P` is `(-1) ^ P.natDegree * P.leadingCoeff`. -/
theorem leadingCoeff_adjoint {δ : TauCeti.derivationLieAlgebra R A}
    (P : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)) :
    (adjoint P).leadingCoeff = (-1 : A) ^ P.natDegree * P.leadingCoeff := by
  rw [leadingCoeff_def, natDegree_adjoint, adjoint_eq_sum, finsetSum_coeff, leadingCoeff_def]
  rw [Finset.sum_eq_single P.natDegree]
  · exact coeff_neg_X_pow_mul_C_self P.natDegree (coeff P P.natDegree)
  · intro i hi hne
    have hi' : i ≤ P.natDegree :=
      le_natDegree_of_ne_zero (by simpa only [coeff_def] using Finsupp.mem_support_iff.mp hi)
    exact coeff_eq_zero_of_natDegree_lt
      ((natDegree_neg_X_pow_mul_C_le i (coeff P i)).trans_lt (lt_of_le_of_ne hi' hne))
  · intro hmem
    have h0 : coeff P P.natDegree = 0 := by
      simpa only [coeff_def] using Finsupp.notMem_support_iff.mp hmem
    simp [h0]

/-- `adjoint P = 0` if and only if `P = 0`. -/
@[simp] theorem adjoint_eq_zero_iff {δ : TauCeti.derivationLieAlgebra R A}
    (P : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)) :
    adjoint P = 0 ↔ P = 0 :=
  ⟨fun h ↦ by rw [← adjoint_adjoint P, h, adjoint_zero], fun h ↦ by rw [h, adjoint_zero]⟩

end FormalAdjoint

/-! ### 2. Differential operator module action and Abramov–van Hoeij 1-step identities -/

section DiffOpAction

variable {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A]
  (δ : TauCeti.derivationLieAlgebra R A)
  [Ring B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  (D_B : TauCeti.derivationLieAlgebra R B)
  (h_ext : ∀ a : A,
    (D_B : Module.End R B) (algebraMap A B a) = algebraMap A B ((δ : Module.End R A) a))

/-- The `R`-algebra homomorphism from
`OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)` into `Module.End R B`
induced by left `A`-multiplication and the extending derivation `D_B`. -/
def diffOpActionAlgHom :
    OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ) →ₐ[R]
      Module.End R B :=
  liftAlgHom
    (Algebra.lsmul R R B : A →ₐ[R] Module.End R B)
    (D_B : Module.End R B)
    (fun a ↦ LinearMap.ext fun b ↦ by
      simp only [mul_apply_eq_comp, Algebra.lsmul_apply, Algebra.smul_def,
        AlgHom.id_apply, derivationLieAlgebra.coe_toSigmaDerivation, LinearMap.add_apply]
      rw [TauCeti.derivationLieAlgebra.leibniz, h_ext a, add_comm])

/-- Left action of a differential operator
`P : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)` on an element `b : B`
of a differential `A`-algebra extension `(B, D_B)`. -/
@[expose] def diffOpAction
    (P : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)) (b : B) : B :=
  diffOpActionAlgHom δ D_B h_ext P b

/-- Definitional unfolding of `PaperLib.OreExtension.diffOpAction`. -/
theorem diffOpAction_def
    (P : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)) (b : B) :
    diffOpAction δ D_B h_ext P b = diffOpActionAlgHom δ D_B h_ext P b := rfl

/-- The zero differential operator acts by `0`. -/
@[simp, grind =] theorem diffOpAction_zero (b : B) : diffOpAction δ D_B h_ext 0 b = 0 := by
  simp [diffOpAction_def]

/-- The identity differential operator `1` acts as the identity map. -/
@[simp, grind =] theorem diffOpAction_one (b : B) : diffOpAction δ D_B h_ext 1 b = b := by
  simp [diffOpAction_def]

/-- Addition of differential operators acts pointwise. -/
@[simp, grind =] theorem diffOpAction_add
    (P Q : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)) (b : B) :
    diffOpAction δ D_B h_ext (P + Q) b =
      diffOpAction δ D_B h_ext P b + diffOpAction δ D_B h_ext Q b := by simp [diffOpAction_def]

/-- Subtraction of differential operators acts pointwise. -/
@[simp, grind =] theorem diffOpAction_sub
    (P Q : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)) (b : B) :
    diffOpAction δ D_B h_ext (P - Q) b =
      diffOpAction δ D_B h_ext P b - diffOpAction δ D_B h_ext Q b := by simp [diffOpAction_def]

/-- Negation of differential operators acts pointwise. -/
@[simp, grind =] theorem diffOpAction_neg
    (P : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)) (b : B) :
    diffOpAction δ D_B h_ext (-P) b = -diffOpAction δ D_B h_ext P b := by simp [diffOpAction_def]

/-- `R`-scalar multiplication on differential operators acts pointwise. -/
@[simp, grind =] theorem diffOpAction_smul (r : R)
    (P : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)) (b : B) :
    diffOpAction δ D_B h_ext (r • P) b = r • diffOpAction δ D_B h_ext P b := by
  simp [diffOpAction_def]

/-- Multiplication of differential operators corresponds to composition of actions. -/
@[simp, grind =] theorem diffOpAction_mul
    (P Q : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)) (b : B) :
    diffOpAction δ D_B h_ext (P * Q) b =
      diffOpAction δ D_B h_ext P (diffOpAction δ D_B h_ext Q b) := by simp [diffOpAction_def]

/-- Every differential operator acts as an `R`-linear map on `B`, hence sends `0` to `0`. -/
@[simp, grind =] theorem diffOpAction_apply_zero
    (P : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)) :
    diffOpAction δ D_B h_ext P 0 = 0 := (diffOpActionAlgHom δ D_B h_ext P).map_zero

/-- A constant operator `C a` acts by left multiplication by `algebraMap A B a`. -/
@[simp, grind =] theorem diffOpAction_C (a : A) (b : B) :
    diffOpAction δ D_B h_ext (C a) b = algebraMap A B a * b := by
  simp [diffOpAction_def, diffOpActionAlgHom, Algebra.smul_def]

/-- The indeterminate `X` acts by the derivation `D_B`. -/
@[simp, grind =] theorem diffOpAction_X (b : B) :
    diffOpAction δ D_B h_ext X b = (D_B : Module.End R B) b := by
  simp [diffOpAction_def, diffOpActionAlgHom]

/-- The power `X ^ n` acts by the `n`-fold iterate `(D_B : Module.End R B)^[n]`. -/
@[simp, grind =] theorem diffOpAction_X_pow (n : ℕ) (b : B) :
    diffOpAction δ D_B h_ext (X ^ n) b = (D_B : Module.End R B)^[n] b := by
  induction n generalizing b with
  | zero => simp
  | succ n ih => rw [pow_succ, diffOpAction_mul, diffOpAction_X, ih, Function.iterate_succ_apply]

/-- A monomial `monomial n a` acts by `b ↦ algebraMap A B a * (D_B : Module.End R B)^[n] b`. -/
@[simp, grind =] theorem diffOpAction_monomial (n : ℕ) (a : A) (b : B) :
    diffOpAction δ D_B h_ext (monomial n a) b =
      algebraMap A B a * (D_B : Module.End R B)^[n] b := by
  rw [← C_mul_X_pow_eq_monomial, diffOpAction_mul, diffOpAction_X_pow, diffOpAction_C]

/-- Expansion of `diffOpAction δ D_B h_ext P b` as a finite sum over the coefficient support. -/
theorem diffOpAction_eq_sum
    (P : OreExtension (AlgHom.id R A) (derivationLieAlgebra.toSigmaDerivation δ)) (b : B) :
    diffOpAction δ D_B h_ext P b =
      ∑ n ∈ P.toFinsupp.support,
        algebraMap A B (coeff P n) * (D_B : Module.End R B)^[n] b := by
  conv_lhs => rw [← sum_monomial_eq P]
  rw [diffOpAction_def, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun n _ ↦ diffOpAction_monomial δ D_B h_ext n (coeff P n) b

end DiffOpAction

section AbramovVanHoeijField

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]
  (δ : TauCeti.derivationLieAlgebra R F)

private theorem natDegree_add_eq_left_of_lt
    {p q : OreExtension (AlgHom.id R F) (derivationLieAlgebra.toSigmaDerivation δ)}
    (hlt : q.natDegree < p.natDegree) : (p + q).natDegree = p.natDegree := by
  refine le_antisymm ((natDegree_add_le p q).trans (max_le le_rfl hlt.le)) ?_
  refine le_natDegree_of_ne_zero ?_
  rw [coeff_add, coeff_eq_zero_of_natDegree_lt hlt, add_zero, ← leadingCoeff_def]
  exact leadingCoeff_eq_zero.not.mpr (fun hp0 ↦ by simp [hp0] at hlt)

private theorem exists_mul_X_add_C
    (Q : OreExtension (AlgHom.id R F) (derivationLieAlgebra.toSigmaDerivation δ)) :
    ∃ (S : OreExtension (AlgHom.id R F) (derivationLieAlgebra.toSigmaDerivation δ)) (c : F),
      Q = S * X + C c := by
  obtain ⟨S, rem, hQ_div, hrem⟩ :=
    exists_div_mod_of_isUnit_leadingCoeff
      (monic_X (σ := AlgHom.id R F)
        (δ := derivationLieAlgebra.toSigmaDerivation δ)).isUnit_leadingCoeff Q
  have hrem_deg : rem.natDegree = 0 := by
    rcases hrem with rfl | hlt
    · simp
    · rw [natDegree_X] at hlt; omega
  exact ⟨S, coeff rem 0, by rw [hQ_div, ← eq_C_coeff_zero_of_natDegree_eq_zero hrem_deg]⟩

private theorem eq_one_of_monic_of_natDegree_eq_zero
    {P : OreExtension (AlgHom.id R F) (derivationLieAlgebra.toSigmaDerivation δ)}
    (hP_monic : P.Monic) (hP_deg : P.natDegree = 0) : P = 1 := by
  rw [eq_C_coeff_zero_of_natDegree_eq_zero hP_deg, ← hP_deg, ← leadingCoeff_def,
    monic_iff.mp hP_monic, C_one]

/-- Pointwise evaluation identity for the formal adjoint of `1 - C l * L` at `1`. -/
theorem diffOpAction_adjoint_one_sub_C_mul (l : F)
    (L : OreExtension (AlgHom.id R F) (derivationLieAlgebra.toSigmaDerivation δ)) :
    diffOpAction δ δ (fun _ ↦ rfl) (adjoint (1 - C l * L)) 1 =
      1 - diffOpAction δ δ (fun _ ↦ rfl) (adjoint L) l := by simp

/-- **Abramov–van Hoeij one-step integration decomposition**: if
`diffOpAction δ δ (fun _ ↦ rfl) (adjoint L) l = 1` (which automatically forces `L ≠ 0`), then
there is a unique operator `H` with `C l * L + X * H = 1`. -/
theorem existsUnique_one_sub_C_mul_eq_X_mul
    {l : F} {L : OreExtension (AlgHom.id R F) (derivationLieAlgebra.toSigmaDerivation δ)}
    (hl : diffOpAction δ δ (fun _ ↦ rfl) (adjoint L) l = 1) :
    ∃! H : OreExtension (AlgHom.id R F) (derivationLieAlgebra.toSigmaDerivation δ),
      C l * L + X * H = 1 := by
  let Q := adjoint (1 - C l * L)
  obtain ⟨S, r, hQ_div⟩ := exists_mul_X_add_C δ Q
  have hr : r = 0 := by
    have hact : diffOpAction δ δ (fun _ ↦ rfl) Q 1 = r := by
      conv_lhs => rw [hQ_div]
      simp
    have hQ_zero : diffOpAction δ δ (fun _ ↦ rfl) Q 1 = 0 := by
      rw [diffOpAction_adjoint_one_sub_C_mul, hl, sub_self]
    rw [← hact, hQ_zero]
  rw [hr, map_zero, add_zero] at hQ_div
  have hadj : 1 - C l * L = X * (-adjoint S) := by
    calc
      1 - C l * L = adjoint Q := (adjoint_adjoint _).symm
      _ = adjoint (S * X) := by rw [hQ_div]
      _ = adjoint X * adjoint S := adjoint_mul S X
      _ = (-X) * adjoint S := by rw [adjoint_X]
      _ = X * (-adjoint S) := by rw [neg_mul, mul_neg]
  refine ⟨-adjoint S, add_eq_of_eq_sub' hadj.symm, fun H' hH' ↦ ?_⟩
  have hXH : X * H' = X * (-adjoint S) := by rw [← hadj]; exact eq_sub_of_add_eq' hH'
  exact mul_left_cancel₀ monic_X.ne_zero hXH

/-- Degree and leading-coefficient formulas for `H` satisfying `C l * L + X * H = 1` when
`0 < L.natDegree` and `l ≠ 0`. -/
theorem natDegree_and_leadingCoeff_of_C_mul_add_X_mul_eq_one
    {l : F} {L H : OreExtension (AlgHom.id R F) (derivationLieAlgebra.toSigmaDerivation δ)}
    (hl : l ≠ 0) (hdeg : 0 < L.natDegree) (hLH : C l * L + X * H = 1) :
    H.natDegree = L.natDegree - 1 ∧ H.leadingCoeff = -l * L.leadingCoeff := by
  have hCl_ne :
      (C (σ := AlgHom.id R F) (δ := derivationLieAlgebra.toSigmaDerivation δ) l) ≠ 0 := by
    simpa only [map_zero] using C_injective.ne hl
  have hL_ne : L ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  have hClL_deg : (C l * L).natDegree = L.natDegree := by
    rw [natDegree_mul (σ := AlgHom.id R F) Function.injective_id hCl_ne hL_ne, natDegree_C,
      zero_add]
  have hClL_lc : (C l * L).leadingCoeff = l * L.leadingCoeff := by
    rw [leadingCoeff_mul (σ := AlgHom.id R F) Function.injective_id, leadingCoeff_C, natDegree_C,
      Function.iterate_zero_apply]
  have hXH_eq : X * H = -(C l * L) + 1 := by rw [← hLH]; abel
  have hlt :
      (1 : OreExtension (AlgHom.id R F) (derivationLieAlgebra.toSigmaDerivation δ)).natDegree <
        (-(C l * L)).natDegree := by
    rw [natDegree_one, natDegree_neg, hClL_deg]; exact hdeg
  have hXH_deg : (X * H).natDegree = L.natDegree := by
    rw [hXH_eq, natDegree_add_eq_left_of_lt δ hlt, natDegree_neg, hClL_deg]
  have hXH_ne : X * H ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hXH_deg; omega
  have hH_ne : H ≠ 0 := right_ne_zero_of_mul hXH_ne
  have hXH_deg2 : (X * H).natDegree = 1 + H.natDegree := by
    rw [natDegree_mul (σ := AlgHom.id R F) Function.injective_id monic_X.ne_zero hH_ne, natDegree_X]
  refine ⟨by omega, ?_⟩
  have hXH_lc : (X * H).leadingCoeff = H.leadingCoeff := by
    rw [leadingCoeff_mul (σ := AlgHom.id R F) Function.injective_id, leadingCoeff_X, one_mul,
      AlgHom.coe_id, Function.iterate_id, id_eq]
  rw [← hXH_lc, leadingCoeff_def, hXH_deg, hXH_eq, coeff_add, ← C_one, coeff_C]
  split_ifs with h0
  · exact absurd h0 hdeg.ne'
  · rw [add_zero, coeff_neg, ← hClL_deg, ← leadingCoeff_def, hClL_lc, neg_mul]

/-- When `L` is monic of positive degree and `C l * L + X * H = 1`, `H` has degree `L.natDegree - 1`
and leading coefficient `-l`. -/
theorem Monic.natDegree_and_leadingCoeff_of_C_mul_add_X_mul_eq_one
    {l : F} {L H : OreExtension (AlgHom.id R F) (derivationLieAlgebra.toSigmaDerivation δ)}
    (hL : L.Monic) (hl : l ≠ 0) (hdeg : 0 < L.natDegree) (hLH : C l * L + X * H = 1) :
    H.natDegree = L.natDegree - 1 ∧ H.leadingCoeff = -l := by
  obtain ⟨hd, hlc⟩ :=
    PaperLib.OreExtension.natDegree_and_leadingCoeff_of_C_mul_add_X_mul_eq_one δ hl hdeg hLH
  exact ⟨hd, by rw [hlc, monic_iff.mp hL, mul_one]⟩

/-- **Abramov–van Hoeij right-shift factorization**: if `C l * L + X * H = 1` and `l ≠ 0`, then
`L * X = (X + C ((δ : Module.End R F) l / l)) * (C l⁻¹ * (1 - H * X))`. -/
theorem mul_X_eq_of_C_mul_add_X_mul
    {l : F} {L H : OreExtension (AlgHom.id R F) (derivationLieAlgebra.toSigmaDerivation δ)}
    (hLH : C l * L + X * H = 1) (hl : l ≠ 0) :
    L * X = (X + C ((δ : Module.End R F) l / l)) * (C l⁻¹ * (1 - H * X)) := by
  have h_inv_deriv :
      (δ : Module.End R F) l⁻¹ + ((δ : Module.End R F) l / l) * l⁻¹ = 0 := by
    have h1 : (δ : Module.End R F) (l * l⁻¹) = 0 := by
      rw [mul_inv_cancel₀ hl, TauCeti.derivationLieAlgebra.apply_one_eq_zero]
    rw [TauCeti.derivationLieAlgebra.leibniz] at h1
    have h2 := congrArg (fun x ↦ l⁻¹ * x) h1
    simp only [mul_zero] at h2
    calc
      (δ : Module.End R F) l⁻¹ + ((δ : Module.End R F) l / l) * l⁻¹
        = l⁻¹ * ((δ : Module.End R F) l * l⁻¹ + l * (δ : Module.End R F) l⁻¹) := by
          field_simp; ring
      _ = 0 := h2
  have hXC : (X + C ((δ : Module.End R F) l / l)) * C l⁻¹ =
      C l⁻¹ * (X : OreExtension (AlgHom.id R F) (derivationLieAlgebra.toSigmaDerivation δ)) := by
    rw [add_mul, X_mul_C_id, derivationLieAlgebra.coe_toSigmaDerivation, ← C_mul,
      add_assoc, ← map_add C, h_inv_deriv, map_zero, add_zero]
  have hL : L = C l⁻¹ * (1 - X * H) := by
    have hsub : C l * L = 1 - X * H := eq_sub_of_add_eq hLH
    calc
      L = (C l⁻¹ * C l) * L := by rw [← C_mul, inv_mul_cancel₀ hl, C_one, one_mul]
      _ = C l⁻¹ * (C l * L) := mul_assoc _ _ _
      _ = C l⁻¹ * (1 - X * H) := by rw [hsub]
  calc
    L * X = C l⁻¹ * ((1 - X * H) * X) := by rw [hL, mul_assoc]
    _ = C l⁻¹ * (X * (1 - H * X)) := by
      rw [sub_mul, one_mul, mul_sub (X : OreExtension _ _), mul_one, mul_assoc]
    _ = (C l⁻¹ * X) * (1 - H * X) := (mul_assoc _ _ _).symm
    _ = ((X + C ((δ : Module.End R F) l / l)) * C l⁻¹) * (1 - H * X) := by rw [hXC]
    _ = (X + C ((δ : Module.End R F) l / l)) * (C l⁻¹ * (1 - H * X)) := mul_assoc _ _ _

/-- **Abramov–van Hoeij adjoint solvability criterion**: if `1 - X * M = P * L`, then
`diffOpAction δ δ (fun _ ↦ rfl) (adjoint L) (diffOpAction δ δ (fun _ ↦ rfl) (adjoint P) 1) = 1`. -/
theorem exists_sol_adjoint_of_one_sub_X_mul
    {M P L : OreExtension (AlgHom.id R F) (derivationLieAlgebra.toSigmaDerivation δ)}
    (h : 1 - X * M = P * L) :
    diffOpAction δ δ (fun _ ↦ rfl) (adjoint L)
      (diffOpAction δ δ (fun _ ↦ rfl) (adjoint P) 1) = 1 := by
  have hadj := congrArg adjoint h
  rw [adjoint_sub, adjoint_one, adjoint_mul, adjoint_X, mul_neg, sub_neg_eq_add, adjoint_mul]
    at hadj
  simpa using congrArg (fun Q ↦ diffOpAction δ δ (fun _ ↦ rfl) Q 1) hadj.symm

end AbramovVanHoeijField

/-! ### 3. D-finiteness, minimal monic annihilating operators, and integration theorems -/

section DFinite

variable {R F K : Type*} [CommRing R] [Field F] [Algebra R F]
  (δ : TauCeti.derivationLieAlgebra R F)
  [Field K] [Algebra R K] [Algebra F K] [IsScalarTower R F K]
  (D_K : TauCeti.derivationLieAlgebra R K)
  (h_ext : ∀ a : F,
    (D_K : Module.End R K) (algebraMap F K a) = algebraMap F K ((δ : Module.End R F) a))

/-- The left ideal of differential operators in
`OreExtension (AlgHom.id R F) (derivationLieAlgebra.toSigmaDerivation δ)` annihilating `f : K`. -/
def annIdeal (f : K) :
    Ideal (OreExtension (AlgHom.id R F) (derivationLieAlgebra.toSigmaDerivation δ)) where
  carrier := {P | diffOpAction δ D_K h_ext P f = 0}
  zero_mem' := by simp
  add_mem' {P Q} hP hQ := by
    change diffOpAction δ D_K h_ext (P + Q) f = 0
    rw [diffOpAction_add, hP, hQ, add_zero]
  smul_mem' P {Q} hQ := by
    change diffOpAction δ D_K h_ext (P * Q) f = 0
    rw [diffOpAction_mul, hQ, diffOpAction_apply_zero]

/-- Membership in `annIdeal δ D_K h_ext f` means annihilating `f`. -/
@[simp, grind =] theorem mem_annIdeal_iff {f : K}
    {P : OreExtension (AlgHom.id R F) (derivationLieAlgebra.toSigmaDerivation δ)} :
    P ∈ annIdeal δ D_K h_ext f ↔ diffOpAction δ D_K h_ext P f = 0 := Iff.rfl

/-- An element `f : K` is *D-finite* over `(F, δ)` if its annihilating left ideal is nonzero. -/
def IsDFinite (f : K) : Prop := annIdeal δ D_K h_ext f ≠ ⊥

/-- Definitional unfolding of `PaperLib.OreExtension.IsDFinite`. -/
theorem isDFinite_def (f : K) :
    IsDFinite δ D_K h_ext f ↔ annIdeal δ D_K h_ext f ≠ ⊥ := Iff.rfl

/-- An element `f : K` is D-finite if and only if some nonzero operator annihilates `f`. -/
theorem isDFinite_iff_exists_ne_zero (f : K) :
    IsDFinite δ D_K h_ext f ↔
      ∃ P : OreExtension (AlgHom.id R F) (derivationLieAlgebra.toSigmaDerivation δ),
        P ≠ 0 ∧ diffOpAction δ D_K h_ext P f = 0 := by
  rw [isDFinite_def, Submodule.ne_bot_iff]
  simp only [mem_annIdeal_iff]
  exact ⟨fun ⟨P, hP, hne⟩ ↦ ⟨P, hne, hP⟩, fun ⟨P, hne, hP⟩ ↦ ⟨P, hP, hne⟩⟩

variable {δ D_K h_ext}

/-- The unique monic generator of `annIdeal δ D_K h_ext f` for a D-finite element `f : K`. -/
def minAnnOp {f : K} (hf : IsDFinite δ D_K h_ext f) :
    OreExtension (AlgHom.id R F) (derivationLieAlgebra.toSigmaDerivation δ) :=
  (exists_monic_span_singleton_of_ne_bot hf).choose

/-- `minAnnOp hf` is monic. -/
theorem minAnnOp_monic {f : K} (hf : IsDFinite δ D_K h_ext f) : (minAnnOp hf).Monic :=
  (exists_monic_span_singleton_of_ne_bot hf).choose_spec.1

/-- `minAnnOp hf` is nonzero. -/
theorem minAnnOp_ne_zero {f : K} (hf : IsDFinite δ D_K h_ext f) : minAnnOp hf ≠ 0 :=
  (minAnnOp_monic hf).ne_zero

/-- `minAnnOp hf` generates `annIdeal δ D_K h_ext f` as a principal left ideal. -/
theorem span_minAnnOp {f : K} (hf : IsDFinite δ D_K h_ext f) :
    Ideal.span ({minAnnOp hf} :
        Set (OreExtension (AlgHom.id R F) (derivationLieAlgebra.toSigmaDerivation δ))) =
      annIdeal δ D_K h_ext f :=
  (exists_monic_span_singleton_of_ne_bot hf).choose_spec.2.symm

/-- `minAnnOp hf` annihilates `f`. -/
@[simp] theorem diffOpAction_minAnnOp {f : K} (hf : IsDFinite δ D_K h_ext f) :
    diffOpAction δ D_K h_ext (minAnnOp hf) f = 0 :=
  (mem_annIdeal_iff δ D_K h_ext).mp
    ((span_minAnnOp hf) ▸ Ideal.mem_span_singleton_self (minAnnOp hf))

/-- Membership in `annIdeal δ D_K h_ext f` is equivalent to right divisibility by `minAnnOp hf`. -/
theorem mem_annIdeal_iff_rightDvd {f : K} (hf : IsDFinite δ D_K h_ext f)
    (P : OreExtension (AlgHom.id R F) (derivationLieAlgebra.toSigmaDerivation δ)) :
    P ∈ annIdeal δ D_K h_ext f ↔ TauCeti.OreExtension.RightDvd (minAnnOp hf) P := by
  rw [← span_minAnnOp hf, rightDvd_iff_mem_span]

/-- Any monic operator annihilating `f` of degree at most `(minAnnOp hf).natDegree` equals
`minAnnOp hf`. -/
theorem eq_minAnnOp_of_monic_of_natDegree_le {f : K} (hf : IsDFinite δ D_K h_ext f)
    {P : OreExtension (AlgHom.id R F) (derivationLieAlgebra.toSigmaDerivation δ)}
    (hP_monic : P.Monic) (hP_ann : diffOpAction δ D_K h_ext P f = 0)
    (hdeg : P.natDegree ≤ (minAnnOp hf).natDegree) :
    P = minAnnOp hf := by
  obtain ⟨Q, hQ⟩ := (mem_annIdeal_iff_rightDvd hf P).mp
    ((mem_annIdeal_iff δ D_K h_ext).mpr hP_ann)
  have hQ_ne : Q ≠ 0 := left_ne_zero_of_mul (hQ ▸ hP_monic.ne_zero)
  have hdeg_eq := natDegree_mul (σ := AlgHom.id R F) Function.injective_id
    hQ_ne (minAnnOp_ne_zero hf)
  rw [← hQ] at hdeg_eq
  have hQ_deg : Q.natDegree = 0 := by omega
  have hQC := eq_C_coeff_zero_of_natDegree_eq_zero hQ_deg
  have hlc : coeff Q 0 = 1 := by
    have h := (minAnnOp_monic hf).leadingCoeff_mul Q
    rw [← hQ, monic_iff.mp hP_monic, hQC, leadingCoeff_C] at h
    exact h.symm
  rw [hQ, hQC, hlc, C_one, one_mul]

variable (δ D_K h_ext)

/-- `0 : K` is D-finite. -/
theorem isDFinite_zero : IsDFinite δ D_K h_ext (0 : K) :=
  (isDFinite_iff_exists_ne_zero δ D_K h_ext 0).mpr ⟨1, one_ne_zero, by simp⟩

/-- The minimal monic annihilating operator of `0 : K` is `1`. -/
theorem minAnnOp_zero : minAnnOp (isDFinite_zero δ D_K h_ext) = 1 :=
  (eq_minAnnOp_of_monic_of_natDegree_le (isDFinite_zero δ D_K h_ext)
    monic_one (by simp) (by simp)).symm

variable {δ D_K h_ext}

/-- If `(D_K : Module.End R K) g = f` and `f` is D-finite, then `g` is D-finite. -/
theorem isDFinite_of_deriv {f g : K}
    (hf : IsDFinite δ D_K h_ext f) (hg : (D_K : Module.End R K) g = f) :
    IsDFinite δ D_K h_ext g := by
  refine (isDFinite_iff_exists_ne_zero δ D_K h_ext g).mpr
    ⟨minAnnOp hf * X, mul_ne_zero (minAnnOp_ne_zero hf) monic_X.ne_zero, ?_⟩
  simp [hg]

/-- If `f` is D-finite, then `(D_K : Module.End R K) f` is D-finite. -/
theorem isDFinite_deriv {f : K} (hf : IsDFinite δ D_K h_ext f) :
    IsDFinite δ D_K h_ext ((D_K : Module.End R K) f) := by
  have hinf := span_singleton_inf_ne_bot
    (monic_X (σ := AlgHom.id R F)
      (δ := derivationLieAlgebra.toSigmaDerivation δ)).ne_zero (minAnnOp_ne_zero hf)
  obtain ⟨R_op, hR_mem, hR_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  rw [Ideal.mem_inf, Ideal.mem_span_singleton', Ideal.mem_span_singleton'] at hR_mem
  obtain ⟨⟨Q, hQ⟩, ⟨M, hM⟩⟩ := hR_mem
  refine (isDFinite_iff_exists_ne_zero δ D_K h_ext ((D_K : Module.End R K) f)).mpr
    ⟨Q, left_ne_zero_of_mul (hQ ▸ hR_ne), ?_⟩
  calc
    diffOpAction δ D_K h_ext Q ((D_K : Module.End R K) f)
      = diffOpAction δ D_K h_ext (Q * X) f := by simp
    _ = diffOpAction δ D_K h_ext (M * minAnnOp hf) f := by rw [hQ, hM]
    _ = 0 := by simp

/-- The sum of two D-finite elements is D-finite. -/
theorem isDFinite_add {f g : K}
    (hf : IsDFinite δ D_K h_ext f) (hg : IsDFinite δ D_K h_ext g) :
    IsDFinite δ D_K h_ext (f + g) := by
  have hinf := span_singleton_inf_ne_bot (minAnnOp_ne_zero hf) (minAnnOp_ne_zero hg)
  obtain ⟨M, hM_mem, hM_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  rw [Ideal.mem_inf, Ideal.mem_span_singleton', Ideal.mem_span_singleton'] at hM_mem
  obtain ⟨⟨Qf, hQf⟩, ⟨Qg, hQg⟩⟩ := hM_mem
  refine (isDFinite_iff_exists_ne_zero δ D_K h_ext (f + g)).mpr ⟨M, hM_ne, ?_⟩
  have hMf : diffOpAction δ D_K h_ext M f = 0 := by rw [← hQf]; simp
  have hMg : diffOpAction δ D_K h_ext M g = 0 := by rw [← hQg]; simp
  rw [diffOpAction_def, map_add, ← diffOpAction_def, ← diffOpAction_def, hMf, hMg, add_zero]

/-- The negation of a D-finite element is D-finite. -/
theorem isDFinite_neg {f : K} (hf : IsDFinite δ D_K h_ext f) :
    IsDFinite δ D_K h_ext (-f) := by
  refine (isDFinite_iff_exists_ne_zero δ D_K h_ext (-f)).mpr
    ⟨minAnnOp hf, minAnnOp_ne_zero hf, ?_⟩
  rw [diffOpAction_def, map_neg, ← diffOpAction_def, diffOpAction_minAnnOp, neg_zero]

/-- The difference of two D-finite elements is D-finite. -/
theorem isDFinite_sub {f g : K}
    (hf : IsDFinite δ D_K h_ext f) (hg : IsDFinite δ D_K h_ext g) :
    IsDFinite δ D_K h_ext (f - g) := by
  rw [sub_eq_add_neg]; exact isDFinite_add hf (isDFinite_neg hg)

/-- An `F`-scalar multiple of a D-finite element is D-finite. -/
theorem isDFinite_smul (c : F) {f : K} (hf : IsDFinite δ D_K h_ext f) :
    IsDFinite δ D_K h_ext (c • f) := by
  by_cases hc : c = 0
  · rw [hc, zero_smul]; exact isDFinite_zero δ D_K h_ext
  · have hC_ne :
        (C (σ := AlgHom.id R F) (δ := derivationLieAlgebra.toSigmaDerivation δ) c⁻¹) ≠ 0 := by
      simpa only [map_zero] using C_injective.ne (inv_ne_zero hc)
    refine (isDFinite_iff_exists_ne_zero δ D_K h_ext (c • f)).mpr
      ⟨minAnnOp hf * C c⁻¹, mul_ne_zero (minAnnOp_ne_zero hf) hC_ne, ?_⟩
    rw [diffOpAction_mul, diffOpAction_C, Algebra.smul_def, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hc, map_one, one_mul, diffOpAction_minAnnOp]

/-- **Abramov–van Hoeij minimal operator without adjoint solution**: if
`(D_K : Module.End R K) g = f`, `f` is D-finite, and no `l : F` satisfies
`diffOpAction δ δ (fun _ ↦ rfl) (adjoint (minAnnOp hf)) l = 1`, then
`minAnnOp (isDFinite_of_deriv hf hg) = minAnnOp hf * X`. -/
theorem minAnnOp_integral_of_no_sol {f g : K}
    (hg : (D_K : Module.End R K) g = f) (hf : IsDFinite δ D_K h_ext f)
    (hno : ∀ l : F, diffOpAction δ δ (fun _ ↦ rfl) (adjoint (minAnnOp hf)) l ≠ 1) :
    minAnnOp (isDFinite_of_deriv hf hg) = minAnnOp hf * X := by
  set L := minAnnOp hf
  have hL_ne : L ≠ 0 := minAnnOp_ne_zero hf
  set hg_df := isDFinite_of_deriv hf hg
  set N := minAnnOp hg_df
  -- Step 1: Rule out `L.natDegree = 0` (`L = 1` admits the adjoint solution `l = 1`).
  have hL_deg_pos : 0 < L.natDegree := by
    by_contra! h0
    have hL1 : L = 1 :=
      eq_one_of_monic_of_natDegree_eq_zero δ (minAnnOp_monic hf) (Nat.eq_zero_of_le_zero h0)
    exact hno 1 (by simp [hL1])
  suffices hdeg : (L * X).natDegree ≤ N.natDegree from
    (eq_minAnnOp_of_monic_of_natDegree_le hg_df ((minAnnOp_monic hf).mul monic_X)
      (by simp [hg]) hdeg).symm
  -- Step 2: Suppose `N.natDegree < (L * X).natDegree` and right-divide `N` by `X`.
  by_contra! hlt
  have hN_le : N.natDegree ≤ L.natDegree := by
    rw [natDegree_mul (σ := AlgHom.id R F) Function.injective_id hL_ne monic_X.ne_zero,
      natDegree_X] at hlt
    omega
  obtain ⟨M, c, hN_eq⟩ := exists_mul_X_add_C δ N
  have hM_ne : M ≠ 0 := by
    rintro rfl
    rw [zero_mul, zero_add] at hN_eq
    have hc1 : c = 1 := by
      have hlc := monic_iff.mp (minAnnOp_monic hg_df)
      change N.leadingCoeff = 1 at hlc
      rwa [hN_eq, leadingCoeff_C] at hlc
    have hg0 : g = 0 := by
      have hNg := diffOpAction_minAnnOp hg_df
      change diffOpAction δ D_K h_ext N g = 0 at hNg
      simpa [hN_eq, hc1] using hNg
    have hL1 : L = 1 :=
      (eq_minAnnOp_of_monic_of_natDegree_le hf monic_one (by simp [← hg, hg0]) (by simp)).symm
    rw [hL1, natDegree_one] at hL_deg_pos
    exact Nat.lt_irrefl 0 hL_deg_pos
  have hMX_deg : (M * X).natDegree = M.natDegree + 1 := by
    rw [natDegree_mul (σ := AlgHom.id R F) Function.injective_id hM_ne monic_X.ne_zero,
      natDegree_X]
  have hN_deg : N.natDegree = M.natDegree + 1 := by
    have hlt_c :
        (C (σ := AlgHom.id R F) (δ := derivationLieAlgebra.toSigmaDerivation δ) c).natDegree <
          (M * X).natDegree := by
      rw [natDegree_C, hMX_deg]; omega
    rw [hN_eq, natDegree_add_eq_left_of_lt δ hlt_c, hMX_deg]
  have hM_lt : M.natDegree < L.natDegree := by omega
  -- Step 3: Split on `c = 0` (`M` annihilates `f`, contradicting minimality) vs `c ≠ 0`
  -- (producing an adjoint solution `l = coeff P 0` via `1 - X * (C (-c⁻¹) * M) = P * L`).
  by_cases hc : c = 0
  · rw [hc, map_zero, add_zero] at hN_eq
    have hM_ann : diffOpAction δ D_K h_ext M f = 0 := by
      have hNg := diffOpAction_minAnnOp hg_df
      change diffOpAction δ D_K h_ext N g = 0 at hNg
      simpa [hN_eq, hg] using hNg
    obtain ⟨Q, hQ⟩ := (mem_annIdeal_iff_rightDvd hf M).mp
      ((mem_annIdeal_iff δ D_K h_ext).mpr hM_ann)
    have hdeg_QL := natDegree_mul (σ := AlgHom.id R F) Function.injective_id
      (left_ne_zero_of_mul (hQ ▸ hM_ne)) hL_ne
    rw [← hQ] at hdeg_QL; omega
  · have hg_eq : g = diffOpAction δ D_K h_ext (C (-c⁻¹) * M) f := by
      have hNg := diffOpAction_minAnnOp hg_df
      change diffOpAction δ D_K h_ext N g = 0 at hNg
      rw [hN_eq, diffOpAction_add, diffOpAction_mul, diffOpAction_X, hg, diffOpAction_C] at hNg
      have hNg' := congrArg (fun x ↦ algebraMap F K (-c⁻¹) * x) hNg
      simp only [mul_zero, mul_add] at hNg'
      have h_id : algebraMap F K (-c⁻¹) * (algebraMap F K c * g) = -g := by
        rw [← mul_assoc, ← map_mul, neg_mul, inv_mul_cancel₀ hc, map_neg, map_one, neg_one_mul]
      rw [h_id, add_neg_eq_zero] at hNg'
      rw [diffOpAction_mul, diffOpAction_C, hNg']
    have h1XM_ann : diffOpAction δ D_K h_ext (1 - X * (C (-c⁻¹) * M)) f = 0 := by
      rw [diffOpAction_sub, diffOpAction_one, diffOpAction_mul, diffOpAction_X, ← hg_eq, hg,
        sub_self]
    obtain ⟨P, hP⟩ := (mem_annIdeal_iff_rightDvd hf (1 - X * (C (-c⁻¹) * M))).mp
      ((mem_annIdeal_iff δ D_K h_ext).mpr h1XM_ann)
    have hCc_ne :
        (C (σ := AlgHom.id R F) (δ := derivationLieAlgebra.toSigmaDerivation δ) (-c⁻¹)) ≠ 0 := by
      simpa only [map_zero] using C_injective.ne (neg_ne_zero.mpr (inv_ne_zero hc))
    have hXCcM_deg : (X * (C (-c⁻¹) * M)).natDegree = M.natDegree + 1 := by
      rw [natDegree_mul (σ := AlgHom.id R F) Function.injective_id monic_X.ne_zero
          (mul_ne_zero hCc_ne hM_ne),
        natDegree_mul (σ := AlgHom.id R F) Function.injective_id hCc_ne hM_ne,
        natDegree_X, natDegree_C, zero_add]
      omega
    have h1XM_deg : (1 - X * (C (-c⁻¹) * M)).natDegree = M.natDegree + 1 := by
      rw [sub_eq_add_neg, add_comm]
      have hlt_one :
          (1 : OreExtension (AlgHom.id R F)
            (derivationLieAlgebra.toSigmaDerivation δ)).natDegree <
            (-(X * (C (-c⁻¹) * M))).natDegree := by
        rw [natDegree_one, natDegree_neg, hXCcM_deg]; omega
      rw [natDegree_add_eq_left_of_lt δ hlt_one, natDegree_neg, hXCcM_deg]
    have h1XM_ne : 1 - X * (C (-c⁻¹) * M) ≠ 0 := fun h0 ↦ by
      rw [h0, natDegree_zero] at h1XM_deg; omega
    have hP_deg : P.natDegree = 0 := by
      have hdeg_PL := natDegree_mul (σ := AlgHom.id R F) Function.injective_id
        (left_ne_zero_of_mul (hP ▸ h1XM_ne)) hL_ne
      rw [← hP, h1XM_deg] at hdeg_PL; omega
    rw [eq_C_coeff_zero_of_natDegree_eq_zero hP_deg] at hP
    have hsol := exists_sol_adjoint_of_one_sub_X_mul δ hP
    rw [adjoint_C, diffOpAction_C] at hsol
    have harg : (algebraMap F F) (coeff P 0) * 1 = coeff P 0 := by simp
    rw [harg] at hsol
    exact hno (coeff P 0) hsol

/-- **Abramov–van Hoeij minimal operator with adjoint solution**: if `f` is D-finite,
`diffOpAction δ δ (fun _ ↦ rfl) (adjoint (minAnnOp hf)) l = 1`, `C l * minAnnOp hf + X * H = 1`,
and `g = diffOpAction δ D_K h_ext H f`, then `(D_K : Module.End R K) g = f` and for any
`hg : IsDFinite δ D_K h_ext g`, `minAnnOp hg = C l⁻¹ * (1 - H * X)` (both when `f = 0` and when
`f ≠ 0`). -/
theorem minAnnOp_integral_of_sol {f g : K} {l : F}
    {H : OreExtension (AlgHom.id R F) (derivationLieAlgebra.toSigmaDerivation δ)}
    (hf : IsDFinite δ D_K h_ext f)
    (hl : diffOpAction δ δ (fun _ ↦ rfl) (adjoint (minAnnOp hf)) l = 1)
    (hH : C l * minAnnOp hf + X * H = 1)
    (hg_eq : g = diffOpAction δ D_K h_ext H f) :
    (D_K : Module.End R K) g = f ∧ ∀ hg : IsDFinite δ D_K h_ext g,
      minAnnOp hg = C l⁻¹ * (1 - H * X) := by
  -- Step 1: Verify `D_K g = f` and show `M := C l⁻¹ * (1 - H * X)` is monic of degree
  -- `L.natDegree` and annihilates `g`.
  have hDg : (D_K : Module.End R K) g = f := by
    simpa [hg_eq] using congrArg (fun P ↦ diffOpAction δ D_K h_ext P f) hH
  refine ⟨hDg, fun hg ↦ ?_⟩
  set L := minAnnOp hf
  have hL_ne : L ≠ 0 := minAnnOp_ne_zero hf
  set M := C l⁻¹ * (1 - H * X)
  have hl_ne : l ≠ 0 := by rintro rfl; simp at hl
  have hM_ann : diffOpAction δ D_K h_ext M g = 0 := by
    simp only [M, diffOpAction_mul, diffOpAction_sub, diffOpAction_one, diffOpAction_X, hDg,
      ← hg_eq, sub_self, diffOpAction_apply_zero]
  have hLX_eq : L * X = (X + C ((δ : Module.End R F) l / l)) * M :=
    mul_X_eq_of_C_mul_add_X_mul δ hH hl_ne
  set E : OreExtension (AlgHom.id R F) (derivationLieAlgebra.toSigmaDerivation δ) :=
    X + C ((δ : Module.End R F) l / l)
  have hE_monic : E.Monic := by
    simpa [E, sub_neg_eq_add] using
      monic_X_sub_C (σ := AlgHom.id R F)
        (δ := derivationLieAlgebra.toSigmaDerivation δ) (-((δ : Module.End R F) l / l))
  have hLX_monic : (L * X).Monic := (minAnnOp_monic hf).mul monic_X
  have hM_ne : M ≠ 0 := right_ne_zero_of_mul (hLX_eq ▸ hLX_monic.ne_zero)
  have hM_monic : M.Monic := by
    rw [monic_iff]
    have hlc := leadingCoeff_mul (σ := AlgHom.id R F) Function.injective_id E M
    rw [monic_iff.mp hE_monic, one_mul, AlgHom.coe_id, Function.iterate_id, id_eq, ← hLX_eq,
      monic_iff.mp hLX_monic] at hlc
    exact hlc.symm
  have hM_deg : M.natDegree = L.natDegree := by
    have hdeg1 := natDegree_mul (σ := AlgHom.id R F) Function.injective_id hL_ne monic_X.ne_zero
    have hdeg2 := natDegree_mul (σ := AlgHom.id R F) Function.injective_id
      hE_monic.ne_zero hM_ne
    have hE_deg : E.natDegree = 1 := by
      simpa [E, sub_neg_eq_add] using
        natDegree_X_sub_C (σ := AlgHom.id R F)
          (δ := derivationLieAlgebra.toSigmaDerivation δ) (-((δ : Module.End R F) l / l))
    rw [hLX_eq, hdeg2, natDegree_X, hE_deg] at hdeg1
    omega
  -- Step 2: Establish minimality `M.natDegree ≤ (minAnnOp hg).natDegree` via Jacobson's
  -- degree-addition identity for `m = lclm L H` and `rgcd L H = 1`.
  suffices hdeg_le : M.natDegree ≤ (minAnnOp hg).natDegree from
    (eq_minAnnOp_of_monic_of_natDegree_le hg hM_monic hM_ann hdeg_le).symm
  rcases Nat.eq_zero_or_pos L.natDegree with hL0 | hL_pos
  · rw [hM_deg, hL0]; exact Nat.zero_le _
  · obtain ⟨_, hH_lc⟩ :=
      natDegree_and_leadingCoeff_of_C_mul_add_X_mul_eq_one δ hl_ne hL_pos hH
    have hH_ne : H ≠ 0 := leadingCoeff_eq_zero.not.mp <| by
      rw [hH_lc]
      exact mul_ne_zero (neg_ne_zero.mpr hl_ne) (leadingCoeff_eq_zero.not.mpr hL_ne)
    have hgcd : IsRightGcd L H 1 := by
      rw [isRightGcd_def, Ideal.span_singleton_one]
      refine le_antisymm le_top ?_
      rw [← Ideal.span_singleton_one, Ideal.span_singleton_le_iff_mem, ← hH]
      exact Submodule.add_mem_sup
        (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self L))
        (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self H))
    set m := lclm L H
    have hm_lclm : IsLclm L H m := isLclm_lclm L H
    have hjac := natDegree_add_natDegree_eq_lclm_add_rgcd hL_ne hH_ne hgcd hm_lclm
    rw [natDegree_one, add_zero] at hjac
    have hNH_ann : diffOpAction δ D_K h_ext (minAnnOp hg * H) f = 0 := by
      rw [diffOpAction_mul, ← hg_eq, diffOpAction_minAnnOp]
    have hm_dvd : TauCeti.OreExtension.RightDvd m (minAnnOp hg * H) :=
      hm_lclm.rightDvd_of_rightDvd
        ((mem_annIdeal_iff_rightDvd hf _).mp ((mem_annIdeal_iff δ D_K h_ext).mpr hNH_ann))
        (rightDvd_mul_left (minAnnOp hg) H)
    have hm_le := hm_dvd.natDegree_le (mul_ne_zero (minAnnOp_ne_zero hg) hH_ne)
    rw [natDegree_mul (σ := AlgHom.id R F) Function.injective_id
      (minAnnOp_ne_zero hg) hH_ne, ← hjac] at hm_le
    omega

end DFinite

/-! ### 4. Concrete non-vacuity witnesses on rational functions -/

section Witnesses

private theorem ratFunc_algebraMap_ne_zero (g : nonZeroDivisors (Polynomial ℚ)) :
    algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (g : Polynomial ℚ) ≠ 0 :=
  (IsFractionRing.to_map_eq_zero_iff (R := Polynomial ℚ)
    (K := FractionRing (Polynomial ℚ))).not.mpr (mem_nonZeroDivisors_iff_ne_zero.mp g.2)

private theorem ratFunc_mk_eq_div (f : Polynomial ℚ) (g : nonZeroDivisors (Polynomial ℚ)) :
    Localization.mk f g =
      algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) f /
        algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (g : Polynomial ℚ) := by
  rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]

private theorem ratFunc_deriv_well_def {f₁ f₂ : Polynomial ℚ}
    {g₁ g₂ : nonZeroDivisors (Polynomial ℚ)}
    (h : Localization.r (nonZeroDivisors (Polynomial ℚ)) (f₁, g₁) (f₂, g₂)) :
    algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))
        (Polynomial.derivative f₁ * (g₁ : Polynomial ℚ) -
          f₁ * Polynomial.derivative (g₁ : Polynomial ℚ)) /
        (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (g₁ : Polynomial ℚ)) ^ 2 =
      algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))
        (Polynomial.derivative f₂ * (g₂ : Polynomial ℚ) -
          f₂ * Polynomial.derivative (g₂ : Polynomial ℚ)) /
        (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (g₂ : Polynomial ℚ)) ^ 2 := by
  have hfg : f₁ * (g₂ : Polynomial ℚ) = (g₁ : Polynomial ℚ) * f₂ :=
    (Localization.r_iff_of_le_nonZeroDivisors le_rfl f₁ f₂ g₁ g₂).mp h
  have hderiv : Polynomial.derivative f₁ * (g₂ : Polynomial ℚ) =
      Polynomial.derivative (g₁ : Polynomial ℚ) * f₂ +
        (g₁ : Polynomial ℚ) * Polynomial.derivative f₂ -
        f₁ * Polynomial.derivative (g₂ : Polynomial ℚ) := by
    have hd := congrArg Polynomial.derivative hfg
    simp only [Polynomial.derivative_mul] at hd
    exact eq_sub_of_add_eq hd
  have hpoly :
      (Polynomial.derivative f₁ * (g₁ : Polynomial ℚ) -
        f₁ * Polynomial.derivative (g₁ : Polynomial ℚ)) * (g₂ : Polynomial ℚ) ^ 2 =
      (Polynomial.derivative f₂ * (g₂ : Polynomial ℚ) -
        f₂ * Polynomial.derivative (g₂ : Polynomial ℚ)) * (g₁ : Polynomial ℚ) ^ 2 := by
    calc
      (Polynomial.derivative f₁ * (g₁ : Polynomial ℚ) -
          f₁ * Polynomial.derivative (g₁ : Polynomial ℚ)) * (g₂ : Polynomial ℚ) ^ 2
        = (Polynomial.derivative f₁ * (g₂ : Polynomial ℚ)) * (g₁ : Polynomial ℚ) *
            (g₂ : Polynomial ℚ) -
          (f₁ * (g₂ : Polynomial ℚ)) * Polynomial.derivative (g₁ : Polynomial ℚ) *
            (g₂ : Polynomial ℚ) := by ring
      _ = (Polynomial.derivative (g₁ : Polynomial ℚ) * f₂ +
            (g₁ : Polynomial ℚ) * Polynomial.derivative f₂ -
            f₁ * Polynomial.derivative (g₂ : Polynomial ℚ)) * (g₁ : Polynomial ℚ) *
            (g₂ : Polynomial ℚ) -
          ((g₁ : Polynomial ℚ) * f₂) * Polynomial.derivative (g₁ : Polynomial ℚ) *
            (g₂ : Polynomial ℚ) := by rw [hderiv, hfg]
      _ = (Polynomial.derivative f₂ * (g₂ : Polynomial ℚ) -
            f₂ * Polynomial.derivative (g₂ : Polynomial ℚ)) * (g₁ : Polynomial ℚ) ^ 2 -
          ((f₁ * (g₂ : Polynomial ℚ)) - (g₁ : Polynomial ℚ) * f₂) *
            (g₁ : Polynomial ℚ) * Polynomial.derivative (g₂ : Polynomial ℚ) := by ring
      _ = (Polynomial.derivative f₂ * (g₂ : Polynomial ℚ) -
            f₂ * Polynomial.derivative (g₂ : Polynomial ℚ)) * (g₁ : Polynomial ℚ) ^ 2 := by
          rw [hfg, sub_self, zero_mul, zero_mul, sub_zero]
  rw [div_eq_div_iff (pow_ne_zero 2 (ratFunc_algebraMap_ne_zero g₁))
    (pow_ne_zero 2 (ratFunc_algebraMap_ne_zero g₂))]
  simpa only [map_mul, map_pow] using
    congrArg (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))) hpoly

private def ratFuncDerivFun (x : FractionRing (Polynomial ℚ)) : FractionRing (Polynomial ℚ) :=
  Localization.liftOn x
    (fun f g ↦
      algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))
        (Polynomial.derivative f * (g : Polynomial ℚ) -
          f * Polynomial.derivative (g : Polynomial ℚ)) /
        (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (g : Polynomial ℚ)) ^ 2)
    ratFunc_deriv_well_def

private theorem ratFuncDerivFun_mk (f : Polynomial ℚ) (g : nonZeroDivisors (Polynomial ℚ)) :
    ratFuncDerivFun (Localization.mk f g) =
      algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))
        (Polynomial.derivative f * (g : Polynomial ℚ) -
          f * Polynomial.derivative (g : Polynomial ℚ)) /
        (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (g : Polynomial ℚ)) ^ 2 :=
  Localization.liftOn_mk _ _ _ _

private def ratFuncDerivLinearMap :
    Module.End ℚ (FractionRing (Polynomial ℚ)) where
  toFun := ratFuncDerivFun
  map_add' x y := by
    induction x using Localization.induction_on with
    | H fg₁ =>
      rcases fg₁ with ⟨f₁, g₁⟩
      induction y using Localization.induction_on with
      | H fg₂ =>
        rcases fg₂ with ⟨f₂, g₂⟩
        rw [Localization.add_mk, ratFuncDerivFun_mk, ratFuncDerivFun_mk, ratFuncDerivFun_mk]
        have h1 := ratFunc_algebraMap_ne_zero g₁
        have h2 := ratFunc_algebraMap_ne_zero g₂
        simp only [Submonoid.coe_mul, Polynomial.derivative_mul, map_add, map_sub, map_mul]
        field_simp; ring
  map_smul' r x := by
    induction x using Localization.induction_on with
    | H fg =>
      rcases fg with ⟨f, g⟩
      rw [Algebra.smul_def,
        show algebraMap ℚ (FractionRing (Polynomial ℚ)) r =
          Localization.mk (Polynomial.C r) 1 from rfl,
        Localization.mk_mul, one_mul, ratFuncDerivFun_mk, ratFuncDerivFun_mk]
      have hr :
          algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (Polynomial.C r) =
            algebraMap ℚ (FractionRing (Polynomial ℚ)) r := by
        rw [← Polynomial.algebraMap_eq,
          IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ) (FractionRing (Polynomial ℚ)) r]
      simp only [Polynomial.derivative_C_mul, Algebra.smul_def, map_sub, map_mul, hr,
        RingHom.id_apply]
      ring

private theorem ratFuncDeriv_leibniz (x y : FractionRing (Polynomial ℚ)) :
    ratFuncDerivLinearMap (x * y) =
      ratFuncDerivLinearMap x * y + x * ratFuncDerivLinearMap y := by
  induction x using Localization.induction_on with
  | H fg₁ =>
    rcases fg₁ with ⟨f₁, g₁⟩
    induction y using Localization.induction_on with
    | H fg₂ =>
      rcases fg₂ with ⟨f₂, g₂⟩
      change ratFuncDerivFun (Localization.mk f₁ g₁ * Localization.mk f₂ g₂) =
        ratFuncDerivFun (Localization.mk f₁ g₁) * Localization.mk f₂ g₂ +
          Localization.mk f₁ g₁ * ratFuncDerivFun (Localization.mk f₂ g₂)
      rw [Localization.mk_mul, ratFuncDerivFun_mk, ratFuncDerivFun_mk, ratFuncDerivFun_mk,
        ratFunc_mk_eq_div f₁ g₁, ratFunc_mk_eq_div f₂ g₂]
      have h1 := ratFunc_algebraMap_ne_zero g₁
      have h2 := ratFunc_algebraMap_ne_zero g₂
      simp only [Submonoid.coe_mul, Polynomial.derivative_mul, map_add, map_sub, map_mul]
      field_simp; ring

/-- Standard `ℚ`-linear differentiation `d/dt` on `FractionRing (Polynomial ℚ)`. -/
def ratFuncDeriv :
    TauCeti.derivationLieAlgebra ℚ (FractionRing (Polynomial ℚ)) :=
  ⟨ratFuncDerivLinearMap, mem_derivationLieAlgebra.mpr ratFuncDeriv_leibniz⟩

private theorem ratFuncDeriv_algebraMap_rat (r : ℚ) :
    (ratFuncDeriv : Module.End ℚ (FractionRing (Polynomial ℚ)))
      (algebraMap ℚ (FractionRing (Polynomial ℚ)) r) = 0 := by
  have hr :
      algebraMap ℚ (FractionRing (Polynomial ℚ)) r = Localization.mk (Polynomial.C r) 1 := rfl
  rw [hr]
  change ratFuncDerivFun (Localization.mk (Polynomial.C r) 1) = 0
  rw [ratFuncDerivFun_mk]; simp

private theorem ratFuncDeriv_t :
    (ratFuncDeriv : Module.End ℚ (FractionRing (Polynomial ℚ)))
      (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) Polynomial.X) = 1 := by
  rw [← Localization.mk_one_eq_algebraMap]
  change ratFuncDerivFun (Localization.mk Polynomial.X 1) = 1
  rw [ratFuncDerivFun_mk]; simp

/-- Concrete non-vacuity witnesses for Abramov–van Hoeij minimal-operator integration on
`K = FractionRing (Polynomial ℚ)` with `t = algebraMap (Polynomial ℚ) K Polynomial.X` and `f = 1`:
1. Over `(ℚ, 0)`, `minAnnOp(1) = X` admits no adjoint solution `l ∈ ℚ` to `(-X)(l) = 1`, so
   `minAnnOp(t) = X ^ 2`.
2. Over `(K, d/dt)`, `minAnnOp(1) = X` admits `l = -t` and `H = C t` with `C (-t) * X + X * C t = 1`
   and `t = C t (1)`, so `minAnnOp(t) = X - C t⁻¹`. -/
theorem abramov_van_hoeij_witnesses_ratFunc :
    let K := FractionRing (Polynomial ℚ)
    let t : K := algebraMap (Polynomial ℚ) K Polynomial.X
    let δ₀ : TauCeti.derivationLieAlgebra ℚ ℚ := 0
    let h_ext₀ : ∀ r : ℚ,
        (ratFuncDeriv : Module.End ℚ K) (algebraMap ℚ K r) =
          algebraMap ℚ K ((δ₀ : Module.End ℚ ℚ) r) :=
      fun r ↦ by
        rw [ratFuncDeriv_algebraMap_rat r]
        have h0 : (δ₀ : Module.End ℚ ℚ) r = 0 := rfl
        rw [h0, map_zero]
    ∃ (hf₀ : IsDFinite δ₀ ratFuncDeriv h_ext₀ (1 : K))
      (hg₀ : IsDFinite δ₀ ratFuncDeriv h_ext₀ t)
      (hfK : IsDFinite ratFuncDeriv ratFuncDeriv (fun _ ↦ rfl) (1 : K))
      (hgK : IsDFinite ratFuncDeriv ratFuncDeriv (fun _ ↦ rfl) t),
      minAnnOp hf₀ = X ∧
      minAnnOp hg₀ = X ^ 2 ∧
      minAnnOp hfK = X ∧
      minAnnOp hgK = X - C t⁻¹ := by
  intro K t δ₀ h_ext₀
  have ht_ne : t ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff (R := Polynomial ℚ) (K := K)).not.mpr Polynomial.X_ne_zero
  have hX₀_ann : diffOpAction δ₀ ratFuncDeriv h_ext₀ X (1 : K) = 0 := by simp
  have hf₀ : IsDFinite δ₀ ratFuncDeriv h_ext₀ (1 : K) :=
    (isDFinite_iff_exists_ne_zero δ₀ ratFuncDeriv h_ext₀ (1 : K)).mpr
      ⟨X, monic_X.ne_zero, hX₀_ann⟩
  have hg₀ : IsDFinite δ₀ ratFuncDeriv h_ext₀ t := isDFinite_of_deriv hf₀ ratFuncDeriv_t
  have hXK_ann : diffOpAction ratFuncDeriv ratFuncDeriv (fun _ ↦ rfl) X (1 : K) = 0 := by simp
  have hfK : IsDFinite ratFuncDeriv ratFuncDeriv (fun _ ↦ rfl) (1 : K) :=
    (isDFinite_iff_exists_ne_zero ratFuncDeriv ratFuncDeriv (fun _ ↦ rfl) (1 : K)).mpr
      ⟨X, monic_X.ne_zero, hXK_ann⟩
  have hgK : IsDFinite ratFuncDeriv ratFuncDeriv (fun _ ↦ rfl) t :=
    isDFinite_of_deriv hfK ratFuncDeriv_t
  have h_one_ne : ∀ (F : Type) [Field F] [Algebra ℚ F] [Algebra F K] [IsScalarTower ℚ F K]
      (δF : TauCeti.derivationLieAlgebra ℚ F)
      (h_extF : ∀ a : F,
        (ratFuncDeriv : Module.End ℚ K) (algebraMap F K a) =
          algebraMap F K ((δF : Module.End ℚ F) a))
      (hfF : IsDFinite δF ratFuncDeriv h_extF (1 : K)),
      1 ≤ (minAnnOp hfF).natDegree := by
    intro F _ _ _ _ δF h_extF hfF
    by_contra! hlt
    have h0 : (minAnnOp hfF).natDegree = 0 := by omega
    have h1 : minAnnOp hfF = 1 :=
      eq_one_of_monic_of_natDegree_eq_zero δF (minAnnOp_monic hfF) h0
    have hann := diffOpAction_minAnnOp hfF
    rw [h1, diffOpAction_one] at hann
    exact one_ne_zero hann
  have hmin_f₀ : minAnnOp hf₀ = X :=
    (eq_minAnnOp_of_monic_of_natDegree_le hf₀ monic_X hX₀_ann
      (by rw [natDegree_X]; exact h_one_ne ℚ δ₀ h_ext₀ hf₀)).symm
  have hno : ∀ l : ℚ, diffOpAction δ₀ δ₀ (fun _ ↦ rfl) (adjoint (minAnnOp hf₀)) l ≠ 1 := by
    intro l hl
    rw [hmin_f₀, adjoint_X, diffOpAction_neg, diffOpAction_X] at hl
    have h0 : (δ₀ : Module.End ℚ ℚ) l = 0 := rfl
    rw [h0, neg_zero] at hl
    exact zero_ne_one hl
  have hmin_g₀ : minAnnOp hg₀ = X ^ 2 := by
    have h := minAnnOp_integral_of_no_sol ratFuncDeriv_t hf₀ hno
    rw [hmin_f₀, ← sq] at h
    exact h
  have hmin_fK : minAnnOp hfK = X :=
    (eq_minAnnOp_of_monic_of_natDegree_le hfK monic_X hXK_ann
      (by rw [natDegree_X]; exact h_one_ne K ratFuncDeriv (fun _ ↦ rfl) hfK)).symm
  have hl_sol : diffOpAction ratFuncDeriv ratFuncDeriv (fun _ ↦ rfl)
      (adjoint (minAnnOp hfK)) (-t) = 1 := by
    rw [hmin_fK, adjoint_X, diffOpAction_neg, diffOpAction_X, map_neg, ratFuncDeriv_t, neg_neg]
  have hH_eq : C (-t) * minAnnOp hfK + X * C t =
      (1 : OreExtension (AlgHom.id ℚ K)
        (derivationLieAlgebra.toSigmaDerivation ratFuncDeriv)) := by
    rw [hmin_fK, X_mul_C_id, derivationLieAlgebra.coe_toSigmaDerivation, ratFuncDeriv_t,
      C_one, ← add_assoc, ← add_mul, ← map_add, neg_add_cancel, map_zero, zero_mul, zero_add]
  have hgK_eq : t = diffOpAction ratFuncDeriv ratFuncDeriv (fun _ ↦ rfl) (C t) 1 := by simp
  have hmin_gK : minAnnOp hgK = X - C t⁻¹ := by
    have h := (minAnnOp_integral_of_sol hfK hl_sol hH_eq hgK_eq).2 hgK
    rw [h, mul_sub, mul_one, ← mul_assoc, ← C_mul, inv_neg, neg_mul, inv_mul_cancel₀ ht_ne]
    have hneg1 : C (-1 : K) * (X : OreExtension (AlgHom.id ℚ K)
        (derivationLieAlgebra.toSigmaDerivation ratFuncDeriv)) = -X :=
      eq_neg_of_add_eq_zero_left <| by
        calc
          C (-1 : K) * X + X = C (-1 : K) * X + C (1 : K) * X := by rw [C_one, one_mul]
          _ = C ((-1 : K) + 1) * X := by rw [← add_mul, ← map_add]
          _ = 0 := by rw [neg_add_cancel, map_zero, zero_mul]
    rw [hneg1, map_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
  exact ⟨hf₀, hg₀, hfK, hgK, hmin_f₀, hmin_g₀, hmin_fK, hmin_gK⟩

end Witnesses

end PaperLib.OreExtension
