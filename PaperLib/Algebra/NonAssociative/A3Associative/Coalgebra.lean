module

public import PaperLib.Algebra.NonAssociative.A3Associative.Representation
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.RingTheory.TensorProduct.Finite

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# $A_3$-Associative Coalgebras, Bialgebras, and Duality

This module develops $A_3$-associative coalgebras, admissible $A_3$-associative coalgebras,
$A_3$-associative bialgebras, coalgebra duality via `DualAlgebra Δ` and `dualComul e`, the
fundamental equivalence between coadjoint matched pairs and $A_3$-associative bialgebras on
finitely generated free `R`-modules, and concrete positive and negative witnesses on
`AdmissibleEx213 ℚ` and `NonAbelianLie2D ℚ`.

## Main declarations

- Triple-tensor cyclic symmetries: `PaperLib.A3Associative.cyclicPerm132`,
  `PaperLib.A3Associative.cyclicPerm123`, `PaperLib.A3Associative.cyclicSum`.
- Coalgebras: `PaperLib.A3Associative.IsCoalgebra`, `PaperLib.A3Associative.IsAdmissibleCoalgebra`,
  `PaperLib.A3Associative.isCoalgebra_zero`, `PaperLib.A3Associative.isAdmissibleCoalgebra_zero`,
  `PaperLib.A3Associative.isCoalgebra_of_coassoc`,
  `PaperLib.A3Associative.isAdmissibleCoalgebra_of_coassoc`.
- Bialgebras: `PaperLib.A3Associative.IsBialgebraCompat1`,
  `PaperLib.A3Associative.IsBialgebraCompat2`, `PaperLib.A3Associative.compat2_conj_eq`,
  `PaperLib.A3Associative.IsBialgebra`, `PaperLib.A3Associative.isBialgebra_zero`.
- Coalgebra duality: `PaperLib.A3Associative.dualMul`, `PaperLib.A3Associative.DualAlgebra`,
  `PaperLib.A3Associative.DualAlgebra.toDualEquiv`,
  `PaperLib.A3Associative.isCoalgebra_iff_isA3Associative_dualAlgebra`,
  `PaperLib.A3Associative.isAdmissibleCoalgebra_iff_dualAlgebra`,
  `PaperLib.A3Associative.isAdmissibleCoalgebra_iff_isAntiFlexible_dualAlgebra`.
- Transferred dual actions and dual comultiplication: `PaperLib.A3Associative.dualActionOn`,
  `PaperLib.A3Associative.evalEquivOfDual`, `PaperLib.A3Associative.evalDualActionOn`,
  `PaperLib.A3Associative.isRepresentation_coadjointOn`,
  `PaperLib.A3Associative.isAdmissibleRep_coadjointOn`, `PaperLib.A3Associative.dualizeMul`,
  `PaperLib.A3Associative.dualComul`, `PaperLib.A3Associative.isCoalgebra_dualComul_iff`,
  `PaperLib.A3Associative.isAdmissibleCoalgebra_dualComul_iff`,
  `PaperLib.A3Associative.dualComul_toDualEquiv`.
- Matched-pair equivalence: `PaperLib.A3Associative.isMatchedPair_coadjoint_iff_isBialgebra`,
  `PaperLib.A3Associative.isMatchedPair_coadjoint_dualAlgebra_iff_isBialgebra`.
- Witnesses: `PaperLib.A3Associative.admissibleEx213_diagComul_isBialgebra`,
  `PaperLib.A3Associative.nonAbelianLie2D_skewComul_isBialgebra`,
  `PaperLib.A3Associative.admissibleEx213_offDiagComul_not_isCoalgebra`,
  `PaperLib.A3Associative.admissibleEx213_skewComul_not_isBialgebra`.
-/

public section

open scoped TensorProduct

namespace PaperLib.A3Associative

/-! ### 1. Triple-Tensor Cyclic Permutations -/

section CyclicPerm
variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- Cyclic permutation `ξ : A ⊗[R] (A ⊗[R] A) ≃ₗ[R] A ⊗[R] (A ⊗[R] A)` sending
`x ⊗ₜ (y ⊗ₜ z)` to `y ⊗ₜ (z ⊗ₜ x)`. -/
@[expose] def cyclicPerm132 : A ⊗[R] (A ⊗[R] A) ≃ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  (TensorProduct.comm R A (A ⊗[R] A)).trans (TensorProduct.assoc R A A A)

/-- Inverse cyclic permutation `ξ² : A ⊗[R] (A ⊗[R] A) ≃ₗ[R] A ⊗[R] (A ⊗[R] A)` sending
`x ⊗ₜ (y ⊗ₜ z)` to `z ⊗ₜ (x ⊗ₜ y)`. -/
@[expose] def cyclicPerm123 : A ⊗[R] (A ⊗[R] A) ≃ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  (cyclicPerm132 (R := R) (A := A)).symm

/-- Cyclic sum operator `id + ξ + ξ²` on `A ⊗[R] (A ⊗[R] A)`. -/
@[expose] def cyclicSum : A ⊗[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  LinearMap.id + cyclicPerm132.toLinearMap + cyclicPerm123.toLinearMap

/-- Definitional formula for `A3Associative.cyclicPerm132`. -/
theorem cyclicPerm132_def :
    (cyclicPerm132 : A ⊗[R] (A ⊗[R] A) ≃ₗ[R] A ⊗[R] (A ⊗[R] A)) =
      (TensorProduct.comm R A (A ⊗[R] A)).trans (TensorProduct.assoc R A A A) := rfl

/-- Definitional formula for `A3Associative.cyclicPerm123`. -/
theorem cyclicPerm123_def :
    (cyclicPerm123 : A ⊗[R] (A ⊗[R] A) ≃ₗ[R] A ⊗[R] (A ⊗[R] A)) =
      (cyclicPerm132 (R := R) (A := A)).symm := rfl

/-- Definitional formula for `A3Associative.cyclicSum`. -/
theorem cyclicSum_def :
    (cyclicSum : A ⊗[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A)) =
      LinearMap.id + cyclicPerm132.toLinearMap + cyclicPerm123.toLinearMap := rfl

@[simp, grind =] theorem cyclicPerm132_tmul (x y z : A) :
    cyclicPerm132 (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = y ⊗ₜ[R] (z ⊗ₜ[R] x) := rfl

@[simp, grind =] theorem cyclicPerm123_tmul (x y z : A) :
    cyclicPerm123 (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = z ⊗ₜ[R] (x ⊗ₜ[R] y) := rfl

@[simp, grind =] theorem cyclicPerm132_symm :
    (cyclicPerm132 (R := R) (A := A)).symm = cyclicPerm123 := rfl

@[simp, grind =] theorem cyclicPerm123_symm :
    (cyclicPerm123 (R := R) (A := A)).symm = cyclicPerm132 := rfl

@[simp, grind =] theorem cyclicSum_apply (t : A ⊗[R] (A ⊗[R] A)) :
    cyclicSum t = t + cyclicPerm132 t + cyclicPerm123 t := rfl

private lemma triple_tensor_ext {f g : A ⊗[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] A)}
    (h : ∀ x y z : A, f (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = g (x ⊗ₜ[R] (y ⊗ₜ[R] z))) : f = g := by
  refine TensorProduct.ext' fun x yz ↦ ?_
  refine yz.inductionOn (fun y z ↦ h x y z) (fun u v hu hv ↦ ?_)
  simp only [TensorProduct.tmul_add, map_add, hu, hv]

theorem cyclicPerm132_comp_cyclicPerm132 :
    (cyclicPerm132 (R := R) (A := A)).toLinearMap ∘ₗ
        (cyclicPerm132 (R := R) (A := A)).toLinearMap =
      (cyclicPerm123 (R := R) (A := A)).toLinearMap :=
  triple_tensor_ext fun x y z ↦ by simp

theorem cyclicPerm123_comp_cyclicPerm123 :
    (cyclicPerm123 (R := R) (A := A)).toLinearMap ∘ₗ
        (cyclicPerm123 (R := R) (A := A)).toLinearMap =
      (cyclicPerm132 (R := R) (A := A)).toLinearMap :=
  triple_tensor_ext fun x y z ↦ by simp

@[simp, grind =] theorem cyclicPerm132_cyclicPerm123 (t : A ⊗[R] (A ⊗[R] A)) :
    cyclicPerm132 (cyclicPerm123 t) = t :=
  (cyclicPerm132 (R := R) (A := A)).apply_symm_apply t

@[simp, grind =] theorem cyclicPerm123_cyclicPerm132 (t : A ⊗[R] (A ⊗[R] A)) :
    cyclicPerm123 (cyclicPerm132 t) = t :=
  (cyclicPerm132 (R := R) (A := A)).symm_apply_apply t

@[simp, grind =] theorem cyclicPerm132_cyclicPerm132 (t : A ⊗[R] (A ⊗[R] A)) :
    cyclicPerm132 (cyclicPerm132 t) = cyclicPerm123 t :=
  DFunLike.congr_fun (cyclicPerm132_comp_cyclicPerm132 (R := R) (A := A)) t

@[simp, grind =] theorem cyclicPerm123_cyclicPerm123 (t : A ⊗[R] (A ⊗[R] A)) :
    cyclicPerm123 (cyclicPerm123 t) = cyclicPerm132 t :=
  DFunLike.congr_fun (cyclicPerm123_comp_cyclicPerm123 (R := R) (A := A)) t

theorem cyclicSum_cyclicPerm132 (t : A ⊗[R] (A ⊗[R] A)) :
    cyclicSum (cyclicPerm132 t) = cyclicSum t := by
  simp only [cyclicSum_apply, cyclicPerm132_cyclicPerm132, cyclicPerm123_cyclicPerm132]
  ac_rfl

theorem cyclicSum_cyclicPerm123 (t : A ⊗[R] (A ⊗[R] A)) :
    cyclicSum (cyclicPerm123 t) = cyclicSum t := by
  simp only [cyclicSum_apply, cyclicPerm132_cyclicPerm123, cyclicPerm123_cyclicPerm123]
  ac_rfl

end CyclicPerm

/-! ### 2. $A_3$-Associative Coalgebras and Admissible Coalgebras -/

section Coalgebra
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- An `R`-linear comultiplication `Δ : A →ₗ[R] A ⊗[R] A` defines an *$A_3$-associative coalgebra*
if `(id + ξ + ξ²) ∘ (assoc ∘ (Δ ⊗ id) ∘ Δ - (id ⊗ Δ) ∘ Δ) = 0`. -/
@[expose] def IsCoalgebra (Δ : A →ₗ[R] A ⊗[R] A) : Prop :=
  cyclicSum ∘ₗ ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ -
    Δ.lTensor A ∘ₗ Δ) = 0

/-- Definitional formula for `A3Associative.IsCoalgebra`. -/
theorem isCoalgebra_def (Δ : A →ₗ[R] A ⊗[R] A) :
    IsCoalgebra Δ = (cyclicSum ∘ₗ ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
      Δ.rTensor A ∘ₗ Δ - Δ.lTensor A ∘ₗ Δ) = 0) := rfl

@[simp, grind =] theorem isCoalgebra_iff (Δ : A →ₗ[R] A ⊗[R] A) :
    IsCoalgebra Δ ↔ cyclicSum ∘ₗ ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ
      Δ.rTensor A ∘ₗ Δ - Δ.lTensor A ∘ₗ Δ) = 0 := Iff.rfl

/-- An `R`-linear comultiplication `Δ : A →ₗ[R] A ⊗[R] A` defines an *admissible $A_3$-associative
coalgebra* if it is an $A_3$-associative coalgebra and satisfies the dual anti-flexible identity
`ξ ∘ assoc ∘ (τ ⊗ id) ∘ (Δ ⊗ id) ∘ Δ - (id ⊗ τ) ∘ (id ⊗ Δ) ∘ Δ + ξ² ∘ (assoc ∘ (Δ ⊗ id) ∘ Δ -
(id ⊗ Δ) ∘ Δ) = 0`. -/
@[expose] def IsAdmissibleCoalgebra (Δ : A →ₗ[R] A ⊗[R] A) : Prop :=
  IsCoalgebra Δ ∧
    (cyclicPerm132.toLinearMap ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
        (TensorProduct.comm R A A).toLinearMap.rTensor A ∘ₗ Δ.rTensor A ∘ₗ Δ -
      (TensorProduct.comm R A A).toLinearMap.lTensor A ∘ₗ Δ.lTensor A ∘ₗ Δ +
      cyclicPerm123.toLinearMap ∘ₗ
        ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ - Δ.lTensor A ∘ₗ Δ) = 0)

/-- Definitional formula for `A3Associative.IsAdmissibleCoalgebra`. -/
theorem isAdmissibleCoalgebra_def (Δ : A →ₗ[R] A ⊗[R] A) :
    IsAdmissibleCoalgebra Δ = (IsCoalgebra Δ ∧
      (cyclicPerm132.toLinearMap ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
          (TensorProduct.comm R A A).toLinearMap.rTensor A ∘ₗ Δ.rTensor A ∘ₗ Δ -
        (TensorProduct.comm R A A).toLinearMap.lTensor A ∘ₗ Δ.lTensor A ∘ₗ Δ +
        cyclicPerm123.toLinearMap ∘ₗ
          ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ -
            Δ.lTensor A ∘ₗ Δ) = 0)) := rfl

@[simp, grind =] theorem isAdmissibleCoalgebra_iff (Δ : A →ₗ[R] A ⊗[R] A) :
    IsAdmissibleCoalgebra Δ ↔ IsCoalgebra Δ ∧
      (cyclicPerm132.toLinearMap ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
          (TensorProduct.comm R A A).toLinearMap.rTensor A ∘ₗ Δ.rTensor A ∘ₗ Δ -
        (TensorProduct.comm R A A).toLinearMap.lTensor A ∘ₗ Δ.lTensor A ∘ₗ Δ +
        cyclicPerm123.toLinearMap ∘ₗ
          ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ -
            Δ.lTensor A ∘ₗ Δ) = 0) := Iff.rfl

/-- Extract the underlying $A_3$-associative coalgebra property from `IsAdmissibleCoalgebra`. -/
theorem IsAdmissibleCoalgebra.isCoalgebra {Δ : A →ₗ[R] A ⊗[R] A} (h : IsAdmissibleCoalgebra Δ) :
    IsCoalgebra Δ := h.1

/-- The zero comultiplication forms an $A_3$-associative coalgebra on any `R`-module `A`. -/
theorem isCoalgebra_zero : IsCoalgebra (0 : A →ₗ[R] A ⊗[R] A) := by
  rw [isCoalgebra_iff]; ext x; simp

/-- The zero comultiplication forms an admissible $A_3$-associative coalgebra on any `R`-module
`A`. -/
theorem isAdmissibleCoalgebra_zero : IsAdmissibleCoalgebra (0 : A →ₗ[R] A ⊗[R] A) := by
  refine ⟨isCoalgebra_zero, ?_⟩; ext x; simp

/-- Every coassociative comultiplication defines an $A_3$-associative coalgebra. -/
theorem isCoalgebra_of_coassoc {Δ : A →ₗ[R] A ⊗[R] A}
    (hco : (TensorProduct.assoc R A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ = Δ.lTensor A ∘ₗ Δ) :
    IsCoalgebra Δ := by
  rw [isCoalgebra_iff, hco, sub_self, LinearMap.comp_zero]

private lemma cyclicPerm132_assoc_comm_rTensor_eq :
    (cyclicPerm132 (R := R) (A := A)).toLinearMap ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
        (TensorProduct.comm R A A).toLinearMap.rTensor A =
      (TensorProduct.comm R A A).toLinearMap.lTensor A ∘ₗ
        (TensorProduct.assoc R A A A).toLinearMap := by
  refine TensorProduct.ext' fun xy z ↦ ?_
  refine xy.inductionOn (fun x y ↦ ?_) (fun u v hu hv ↦ ?_)
  · simp
  · simp only [TensorProduct.add_tmul, map_add, hu, hv]

/-- Every coassociative comultiplication defines an admissible $A_3$-associative coalgebra. -/
theorem isAdmissibleCoalgebra_of_coassoc {Δ : A →ₗ[R] A ⊗[R] A}
    (hco : (TensorProduct.assoc R A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ = Δ.lTensor A ∘ₗ Δ) :
    IsAdmissibleCoalgebra Δ := by
  refine ⟨isCoalgebra_of_coassoc hco, ?_⟩
  have h1 :
      (cyclicPerm132 (R := R) (A := A)).toLinearMap ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
          (TensorProduct.comm R A A).toLinearMap.rTensor A ∘ₗ Δ.rTensor A ∘ₗ Δ =
        (TensorProduct.comm R A A).toLinearMap.lTensor A ∘ₗ Δ.lTensor A ∘ₗ Δ := by
    calc
      (cyclicPerm132 (R := R) (A := A)).toLinearMap ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
          (TensorProduct.comm R A A).toLinearMap.rTensor A ∘ₗ Δ.rTensor A ∘ₗ Δ
        = ((cyclicPerm132 (R := R) (A := A)).toLinearMap ∘ₗ
            (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
            (TensorProduct.comm R A A).toLinearMap.rTensor A) ∘ₗ (Δ.rTensor A ∘ₗ Δ) := by
          simp only [LinearMap.comp_assoc]
      _ = ((TensorProduct.comm R A A).toLinearMap.lTensor A ∘ₗ
            (TensorProduct.assoc R A A A).toLinearMap) ∘ₗ (Δ.rTensor A ∘ₗ Δ) := by
          rw [cyclicPerm132_assoc_comm_rTensor_eq]
      _ = (TensorProduct.comm R A A).toLinearMap.lTensor A ∘ₗ
            ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ) := by
          simp only [LinearMap.comp_assoc]
      _ = (TensorProduct.comm R A A).toLinearMap.lTensor A ∘ₗ Δ.lTensor A ∘ₗ Δ := by
          rw [hco]
  rw [h1, hco, sub_self, sub_self, LinearMap.comp_zero, add_zero]

end Coalgebra

/-! ### 3. $A_3$-Associative Bialgebras -/

section Bialgebra
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- First compatibility condition of an $A_3$-associative bialgebra:
`(τ - id)(Δ(x * y) - (R(y) ⊗ id)(Δ x) - (id ⊗ L(x))(Δ y))
  + (id ⊗ L(y) - R(y) ⊗ id)(τ (Δ x)) + (L(x) ⊗ id - id ⊗ R(x))(Δ y) = 0`. -/
@[expose] def IsBialgebraCompat1 (Δ : A →ₗ[R] A ⊗[R] A) : Prop :=
  ∀ x y : A,
    ((TensorProduct.comm R A A).toLinearMap - (LinearMap.id : A ⊗[R] A →ₗ[R] A ⊗[R] A))
        (Δ (x * y) - (rightMul R A y).rTensor A (Δ x) - (leftMul R A x).lTensor A (Δ y)) +
      ((leftMul R A y).lTensor A - (rightMul R A y).rTensor A) (TensorProduct.comm R A A (Δ x)) +
      ((leftMul R A x).rTensor A - (rightMul R A x).lTensor A) (Δ y) = 0

/-- Definitional formula for `A3Associative.IsBialgebraCompat1`. -/
theorem isBialgebraCompat1_def (Δ : A →ₗ[R] A ⊗[R] A) :
    IsBialgebraCompat1 Δ = (∀ x y : A,
      ((TensorProduct.comm R A A).toLinearMap - (LinearMap.id : A ⊗[R] A →ₗ[R] A ⊗[R] A))
          (Δ (x * y) - (rightMul R A y).rTensor A (Δ x) - (leftMul R A x).lTensor A (Δ y)) +
        ((leftMul R A y).lTensor A - (rightMul R A y).rTensor A)
          (TensorProduct.comm R A A (Δ x)) +
        ((leftMul R A x).rTensor A - (rightMul R A x).lTensor A) (Δ y) = 0) := rfl

@[grind =] theorem isBialgebraCompat1_iff (Δ : A →ₗ[R] A ⊗[R] A) :
    IsBialgebraCompat1 Δ ↔ ∀ x y : A,
      ((TensorProduct.comm R A A).toLinearMap - (LinearMap.id : A ⊗[R] A →ₗ[R] A ⊗[R] A))
          (Δ (x * y) - (rightMul R A y).rTensor A (Δ x) - (leftMul R A x).lTensor A (Δ y)) +
        ((leftMul R A y).lTensor A - (rightMul R A y).rTensor A)
          (TensorProduct.comm R A A (Δ x)) +
        ((leftMul R A x).rTensor A - (rightMul R A x).lTensor A) (Δ y) = 0 := Iff.rfl

/-- Second compatibility condition of an $A_3$-associative bialgebra:
`Δ(x * y - y * x) + (L(y) ⊗ id + id ⊗ L(y) - id ⊗ R(y) - R(y) ⊗ id)(Δ x)
  - (id ⊗ L(x) - R(x) ⊗ id)(Δ y - τ (Δ y)) = 0`. -/
@[expose] def IsBialgebraCompat2 (Δ : A →ₗ[R] A ⊗[R] A) : Prop :=
  ∀ x y : A,
    Δ (x * y - y * x) +
      ((leftMul R A y).rTensor A + (leftMul R A y).lTensor A -
        (rightMul R A y).lTensor A - (rightMul R A y).rTensor A) (Δ x) -
      ((leftMul R A x).lTensor A - (rightMul R A x).rTensor A)
        (Δ y - TensorProduct.comm R A A (Δ y)) = 0

/-- Definitional formula for `A3Associative.IsBialgebraCompat2`. -/
theorem isBialgebraCompat2_def (Δ : A →ₗ[R] A ⊗[R] A) :
    IsBialgebraCompat2 Δ = (∀ x y : A,
      Δ (x * y - y * x) +
        ((leftMul R A y).rTensor A + (leftMul R A y).lTensor A -
          (rightMul R A y).lTensor A - (rightMul R A y).rTensor A) (Δ x) -
        ((leftMul R A x).lTensor A - (rightMul R A x).rTensor A)
          (Δ y - TensorProduct.comm R A A (Δ y)) = 0) := rfl

@[grind =] theorem isBialgebraCompat2_iff (Δ : A →ₗ[R] A ⊗[R] A) :
    IsBialgebraCompat2 Δ ↔ ∀ x y : A,
      Δ (x * y - y * x) +
        ((leftMul R A y).rTensor A + (leftMul R A y).lTensor A -
          (rightMul R A y).lTensor A - (rightMul R A y).rTensor A) (Δ x) -
        ((leftMul R A x).lTensor A - (rightMul R A x).rTensor A)
          (Δ y - TensorProduct.comm R A A (Δ y)) = 0 := Iff.rfl

/-- Conjugation normalization identity explaining the middle operator in `IsBialgebraCompat2`:
`τ ∘ (id ⊗ L(y) - R(y) ⊗ id) ∘ τ + (id ⊗ L(y) - R(y) ⊗ id) =
  L(y) ⊗ id + id ⊗ L(y) - id ⊗ R(y) - R(y) ⊗ id`. -/
theorem compat2_conj_eq (y : A) :
    (TensorProduct.comm R A A).toLinearMap ∘ₗ
        ((leftMul R A y).lTensor A - (rightMul R A y).rTensor A) ∘ₗ
        (TensorProduct.comm R A A).toLinearMap +
      ((leftMul R A y).lTensor A - (rightMul R A y).rTensor A) =
      (leftMul R A y).rTensor A + (leftMul R A y).lTensor A -
        (rightMul R A y).lTensor A - (rightMul R A y).rTensor A := by
  refine TensorProduct.ext' fun u v ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, map_sub]
  abel

/-- An *$A_3$-associative bialgebra* `(A, *, Δ)` is an $A_3$-associative algebra `A` together with
an $A_3$-associative comultiplication `Δ : A →ₗ[R] A ⊗[R] A` satisfying both compatibility
equations `IsBialgebraCompat1 Δ` and `IsBialgebraCompat2 Δ`. -/
@[expose] def IsBialgebra (Δ : A →ₗ[R] A ⊗[R] A) : Prop :=
  IsA3Associative A ∧ IsCoalgebra Δ ∧ IsBialgebraCompat1 Δ ∧ IsBialgebraCompat2 Δ

/-- Definitional formula for `A3Associative.IsBialgebra`. -/
theorem isBialgebra_def (Δ : A →ₗ[R] A ⊗[R] A) :
    IsBialgebra Δ = (IsA3Associative A ∧ IsCoalgebra Δ ∧ IsBialgebraCompat1 Δ ∧
      IsBialgebraCompat2 Δ) := rfl

@[grind =] theorem isBialgebra_iff (Δ : A →ₗ[R] A ⊗[R] A) :
    IsBialgebra Δ ↔ IsA3Associative A ∧ IsCoalgebra Δ ∧ IsBialgebraCompat1 Δ ∧
      IsBialgebraCompat2 Δ := Iff.rfl

/-- Extract `IsA3Associative A` from `IsBialgebra Δ`. -/
theorem IsBialgebra.isA3Associative {Δ : A →ₗ[R] A ⊗[R] A} (h : IsBialgebra Δ) :
    IsA3Associative A := h.1

/-- Extract `IsCoalgebra Δ` from `IsBialgebra Δ`. -/
theorem IsBialgebra.isCoalgebra {Δ : A →ₗ[R] A ⊗[R] A} (h : IsBialgebra Δ) :
    IsCoalgebra Δ := h.2.1

/-- Extract `IsBialgebraCompat1 Δ` from `IsBialgebra Δ`. -/
theorem IsBialgebra.compat1 {Δ : A →ₗ[R] A ⊗[R] A} (h : IsBialgebra Δ) :
    IsBialgebraCompat1 Δ := h.2.2.1

/-- Extract `IsBialgebraCompat2 Δ` from `IsBialgebra Δ`. -/
theorem IsBialgebra.compat2 {Δ : A →ₗ[R] A ⊗[R] A} (h : IsBialgebra Δ) :
    IsBialgebraCompat2 Δ := h.2.2.2

/-- The zero comultiplication defines an $A_3$-associative bialgebra on any $A_3$-associative
`R`-algebra `A`. -/
theorem isBialgebra_zero [IsA3Associative A] : IsBialgebra (0 : A →ₗ[R] A ⊗[R] A) :=
  ⟨inferInstance, isCoalgebra_zero, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

end Bialgebra

/-! ### 4. Coalgebra Duality and `DualAlgebra Δ` -/

section TensorPairingHelpers
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private def triplePair (a b c : Module.Dual R M) (t : M ⊗[R] (M ⊗[R] M)) : R :=
  TensorProduct.dualDistrib R M (M ⊗[R] M) (a ⊗ₜ[R] TensorProduct.dualDistrib R M M (b ⊗ₜ[R] c)) t

@[simp] private lemma triplePair_zero (a b c : Module.Dual R M) :
    triplePair a b c 0 = 0 := map_zero _

@[simp] private lemma triplePair_add (a b c : Module.Dual R M) (t₁ t₂ : M ⊗[R] (M ⊗[R] M)) :
    triplePair a b c (t₁ + t₂) = triplePair a b c t₁ + triplePair a b c t₂ := map_add _ _ _

@[simp] private lemma triplePair_sub (a b c : Module.Dual R M) (t₁ t₂ : M ⊗[R] (M ⊗[R] M)) :
    triplePair a b c (t₁ - t₂) = triplePair a b c t₁ - triplePair a b c t₂ := map_sub _ _ _

@[simp] private lemma triplePair_neg (a b c : Module.Dual R M) (t : M ⊗[R] (M ⊗[R] M)) :
    triplePair a b c (-t) = -triplePair a b c t := map_neg _ _

@[simp] private lemma triplePair_tmul (a b c : Module.Dual R M) (x y z : M) :
    triplePair a b c (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = a x * (b y * c z) := rfl

private lemma triplePair_cyclicPerm132 (a b c : Module.Dual R M) (t : M ⊗[R] (M ⊗[R] M)) :
    triplePair a b c (cyclicPerm132 t) = triplePair c a b t := by
  refine t.inductionOn (fun x yz ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, triplePair_add, h₁, h₂])
  refine yz.inductionOn (fun y z ↦ ?_) (fun _ _ h₁ h₂ ↦ by
    simp only [TensorProduct.tmul_add, map_add, triplePair_add, h₁, h₂])
  simp only [cyclicPerm132_tmul, triplePair_tmul]; ring

private lemma triplePair_cyclicPerm123 (a b c : Module.Dual R M) (t : M ⊗[R] (M ⊗[R] M)) :
    triplePair a b c (cyclicPerm123 t) = triplePair b c a t := by
  refine t.inductionOn (fun x yz ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, triplePair_add, h₁, h₂])
  refine yz.inductionOn (fun y z ↦ ?_) (fun _ _ h₁ h₂ ↦ by
    simp only [TensorProduct.tmul_add, map_add, triplePair_add, h₁, h₂])
  simp only [cyclicPerm123_tmul, triplePair_tmul]; ring

private lemma triplePair_cyclicSum (a b c : Module.Dual R M) (t : M ⊗[R] (M ⊗[R] M)) :
    triplePair a b c (cyclicSum t) =
      triplePair a b c t + triplePair c a b t + triplePair b c a t := by
  simp only [cyclicSum_apply, triplePair_add, triplePair_cyclicPerm132, triplePair_cyclicPerm123]

private lemma dualDistrib_rTensor_right (f : M →ₗ[R] M) (a b : Module.Dual R M) (t : M ⊗[R] M) :
    TensorProduct.dualDistrib R M M (a ⊗ₜ[R] b) (f.rTensor M t) =
      TensorProduct.dualDistrib R M M ((f.dualMap a) ⊗ₜ[R] b) t :=
  t.inductionOn (fun _ _ ↦ by simp) (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])

private lemma dualDistrib_lTensor_right (g : M →ₗ[R] M) (a b : Module.Dual R M) (t : M ⊗[R] M) :
    TensorProduct.dualDistrib R M M (a ⊗ₜ[R] b) (g.lTensor M t) =
      TensorProduct.dualDistrib R M M (a ⊗ₜ[R] (g.dualMap b)) t :=
  t.inductionOn (fun _ _ ↦ by simp) (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])

private lemma dualDistrib_comm_right (a b : Module.Dual R M) (t : M ⊗[R] M) :
    TensorProduct.dualDistrib R M M (a ⊗ₜ[R] b) (TensorProduct.comm R M M t) =
      TensorProduct.dualDistrib R M M (b ⊗ₜ[R] a) t :=
  t.inductionOn (fun _ _ ↦ by simp [mul_comm]) (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])

private lemma eq_of_dualDistrib_tmul_eq [Module.Free R M] [Module.Finite R M] {t₁ t₂ : M ⊗[R] M}
    (h : ∀ a b : Module.Dual R M,
      TensorProduct.dualDistrib R M M (a ⊗ₜ[R] b) t₁ =
        TensorProduct.dualDistrib R M M (a ⊗ₜ[R] b) t₂) : t₁ = t₂ := by
  let e : M ⊗[R] M ≃ₗ[R] Module.Dual R (Module.Dual R M ⊗[R] Module.Dual R M) :=
    (TensorProduct.congr (Module.evalEquiv R M) (Module.evalEquiv R M)).trans
      (TensorProduct.dualDistribEquiv R (Module.Dual R M) (Module.Dual R M))
  apply e.injective; apply LinearMap.ext; intro z
  refine z.inductionOn (fun a b ↦ ?_) (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
  have hev (t : M ⊗[R] M) : e t (a ⊗ₜ[R] b) = TensorProduct.dualDistrib R M M (a ⊗ₜ[R] b) t :=
    t.inductionOn (fun _ _ ↦ by simp [e]; ring) (fun _ _ hu hv ↦ by simp [map_add, hu, hv])
  rw [hev, hev, h a b]

private lemma eq_of_triplePair_eq [Module.Free R M] [Module.Finite R M]
    {t₁ t₂ : M ⊗[R] (M ⊗[R] M)}
    (h : ∀ a b c : Module.Dual R M, triplePair a b c t₁ = triplePair a b c t₂) : t₁ = t₂ := by
  let e₃ : M ⊗[R] (M ⊗[R] M) ≃ₗ[R]
      Module.Dual R (Module.Dual R M ⊗[R] Module.Dual R (M ⊗[R] M)) :=
    (TensorProduct.congr (Module.evalEquiv R M) (Module.evalEquiv R (M ⊗[R] M))).trans
      (TensorProduct.dualDistribEquiv R (Module.Dual R M) (Module.Dual R (M ⊗[R] M)))
  apply e₃.injective; apply LinearMap.ext; intro w
  refine w.inductionOn (fun a ψ ↦ ?_) (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
  have hψ : TensorProduct.dualDistrib R M M ((TensorProduct.dualDistribEquiv R M M).symm ψ) = ψ :=
    by rw [← TensorProduct.toLinearMap_dualDistribEquiv]; exact LinearEquiv.apply_symm_apply _ ψ
  rw [← hψ]
  refine ((TensorProduct.dualDistribEquiv R M M).symm ψ).inductionOn (fun b c ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, TensorProduct.tmul_add] at h₁ h₂ ⊢; rw [h₁, h₂])
  have hev (t : M ⊗[R] (M ⊗[R] M)) :
      e₃ t (a ⊗ₜ[R] TensorProduct.dualDistrib R M M (b ⊗ₜ[R] c)) = triplePair a b c t :=
    t.inductionOn (fun x yz ↦ yz.inductionOn (fun _ _ ↦ by simp [e₃]; ring)
      (fun _ _ hu hv ↦ by
        simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, triplePair_add] at hu hv ⊢
        rw [hu, hv])) (fun _ _ hu hv ↦ by simp [map_add, hu, hv])
  rw [hev, hev, h a b c]

end TensorPairingHelpers

section DualAlgebraSection
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Dual multiplication on `Module.Dual R A` induced by a comultiplication `Δ : A →ₗ[R] A ⊗[R] A`:
`dualMul Δ a b x = TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b) (Δ x)`. -/
@[expose] def dualMul (Δ : A →ₗ[R] A ⊗[R] A) :
    Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A :=
  LinearMap.mk₂ R
    (fun a b ↦ (TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b)).comp Δ)
    (fun a₁ a₂ b ↦ by ext x; simp [TensorProduct.add_tmul])
    (fun r a b ↦ by ext x; simp [← TensorProduct.smul_tmul'])
    (fun a b₁ b₂ ↦ by ext x; simp [TensorProduct.tmul_add])
    (fun r a b ↦ by ext x; simp [TensorProduct.tmul_smul])

/-- Definitional formula for `A3Associative.dualMul`. -/
theorem dualMul_def (Δ : A →ₗ[R] A ⊗[R] A) (a b : Module.Dual R A) :
    dualMul Δ a b = (TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b)).comp Δ := rfl

@[simp, grind =] theorem dualMul_apply (Δ : A →ₗ[R] A ⊗[R] A) (a b : Module.Dual R A) (x : A) :
    dualMul Δ a b x = TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b) (Δ x) := rfl

/-- Type wrapper around `Module.Dual R A` equipping it with the dual algebra multiplication
`a * b = dualMul Δ a b` induced by `Δ : A →ₗ[R] A ⊗[R] A`. -/
@[ext]
structure DualAlgebra (Δ : A →ₗ[R] A ⊗[R] A) where
  /-- Underlying dual linear functional in `Module.Dual R A`. -/
  val : Module.Dual R A

namespace DualAlgebra
variable {Δ : A →ₗ[R] A ⊗[R] A}
local notation "D" => DualAlgebra Δ

/-- Zero element of `DualAlgebra Δ`. -/
instance instZero : Zero D := ⟨⟨0⟩⟩

/-- Inhabited witness `0` on `DualAlgebra Δ`. -/
instance instInhabited : Inhabited D := ⟨0⟩

/-- Addition on `DualAlgebra Δ`. -/
instance instAdd : Add D := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩

/-- Negation on `DualAlgebra Δ`. -/
instance instNeg : Neg D := ⟨fun a ↦ ⟨-a.val⟩⟩

/-- Subtraction on `DualAlgebra Δ`. -/
instance instSub : Sub D := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩

/-- Natural-number scalar multiplication on `DualAlgebra Δ`. -/
instance instSMulNat : SMul ℕ D := ⟨fun n a ↦ ⟨n • a.val⟩⟩

/-- Integer scalar multiplication on `DualAlgebra Δ`. -/
instance instSMulInt : SMul ℤ D := ⟨fun z a ↦ ⟨z • a.val⟩⟩

/-- `R`-scalar multiplication on `DualAlgebra Δ`. -/
instance instSMul : SMul R D := ⟨fun r a ↦ ⟨r • a.val⟩⟩

/-- Dual multiplication `a * b = dualMul Δ a b` on `DualAlgebra Δ`. -/
instance instMul : Mul D := ⟨fun a b ↦ ⟨dualMul Δ a.val b.val⟩⟩

@[simp, grind =] theorem zero_val : (0 : D).val = 0 := rfl

@[simp, grind =] theorem add_val (a b : D) : (a + b).val = a.val + b.val := rfl

@[simp, grind =] theorem neg_val (a : D) : (-a).val = -a.val := rfl

@[simp, grind =] theorem sub_val (a b : D) : (a - b).val = a.val - b.val := rfl

@[simp] theorem nsmul_val (n : ℕ) (a : D) : (n • a).val = n • a.val := rfl

@[simp] theorem zsmul_val (z : ℤ) (a : D) : (z • a).val = z • a.val := rfl

@[simp, grind =] theorem smul_val (r : R) (a : D) : (r • a).val = r • a.val := rfl

@[simp, grind =] theorem mul_val (a b : D) : (a * b).val = dualMul Δ a.val b.val := rfl

/-- Additive commutative group structure on `DualAlgebra Δ`. -/
instance instAddCommGroup : AddCommGroup D :=
  Function.Injective.addCommGroup DualAlgebra.val (fun _ _ h ↦ DualAlgebra.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Non-unital non-associative ring structure on `DualAlgebra Δ`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing D where
  __ := instAddCommGroup
  left_distrib a b c := by ext x; simp [map_add]
  right_distrib a b c := by ext x; simp [map_add]
  zero_mul a := by ext x; simp
  mul_zero a := by ext x; simp

/-- `R`-module structure on `DualAlgebra Δ`. -/
instance instModule : Module R D :=
  Function.Injective.module R ⟨⟨DualAlgebra.val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ DualAlgebra.ext h) (fun _ _ ↦ rfl)

/-- Left scalar associativity on `DualAlgebra Δ`. -/
instance instIsScalarTower : IsScalarTower R D D where
  smul_assoc r a b := by
    change (r • a) * b = r • (a * b)
    ext x; simp

/-- Right scalar commutativity on `DualAlgebra Δ`. -/
instance instSMulCommClass : SMulCommClass R D D where
  smul_comm r a b := by
    change r • (a * b) = a * (r • b)
    ext x; simp

variable (Δ) in
/-- Canonical `R`-linear equivalence `DualAlgebra Δ ≃ₗ[R] Module.Dual R A`. -/
@[expose] def toDualEquiv : DualAlgebra Δ ≃ₗ[R] Module.Dual R A where
  toFun := DualAlgebra.val
  invFun := DualAlgebra.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem toDualEquiv_apply (a : D) : toDualEquiv Δ a = a.val := rfl

@[simp, grind =] theorem toDualEquiv_symm_val (a : Module.Dual R A) :
    ((toDualEquiv Δ).symm a).val = a := rfl

/-- `DualAlgebra Δ` is a free `R`-module whenever `A` is finitely generated and free. -/
instance instModuleFree [Module.Free R A] [Module.Finite R A] : Module.Free R D :=
  Module.Free.of_equiv (toDualEquiv Δ).symm

/-- `DualAlgebra Δ` is a finitely generated `R`-module whenever `A` is finitely generated and
free. -/
instance instModuleFinite [Module.Free R A] [Module.Finite R A] : Module.Finite R D :=
  Module.Finite.equiv (toDualEquiv Δ).symm

end DualAlgebra

private lemma triplePair_lTensor_comul (Δ : A →ₗ[R] A ⊗[R] A) (a b c : Module.Dual R A)
    (t : A ⊗[R] A) :
    triplePair a b c (Δ.lTensor A t) =
      TensorProduct.dualDistrib R A A (a ⊗ₜ[R] dualMul Δ b c) t :=
  t.inductionOn (fun x y ↦ by
    simp only [LinearMap.lTensor_tmul, TensorProduct.dualDistrib_apply, dualMul_apply]
    have h1 (u : A ⊗[R] A) : triplePair a b c (x ⊗ₜ[R] u) =
        a x * TensorProduct.dualDistrib R A A (b ⊗ₜ[R] c) u :=
      u.inductionOn (fun _ _ ↦ rfl) (fun _ _ h₁ h₂ ↦ by
        simp only [TensorProduct.tmul_add, triplePair_add, map_add, h₁, h₂, mul_add])
    exact h1 (Δ y))
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, triplePair_add, h₁, h₂])

private lemma triplePair_assoc_rTensor_comul (Δ : A →ₗ[R] A ⊗[R] A) (a b c : Module.Dual R A)
    (t : A ⊗[R] A) :
    triplePair a b c (TensorProduct.assoc R A A A (Δ.rTensor A t)) =
      TensorProduct.dualDistrib R A A (dualMul Δ a b ⊗ₜ[R] c) t :=
  t.inductionOn (fun x y ↦ by
    simp only [LinearMap.rTensor_tmul, TensorProduct.dualDistrib_apply, dualMul_apply]
    have h1 (u : A ⊗[R] A) : triplePair a b c (TensorProduct.assoc R A A A (u ⊗ₜ[R] y)) =
        TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b) u * c y :=
      u.inductionOn (fun _ _ ↦ by simp [mul_assoc]) (fun _ _ h₁ h₂ ↦ by
        simp only [TensorProduct.add_tmul, map_add, triplePair_add, h₁, h₂, add_mul])
    exact h1 (Δ x))
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, triplePair_add, h₁, h₂])

private lemma triplePair_coassocDefect (Δ : A →ₗ[R] A ⊗[R] A) (a b c : Module.Dual R A) (x : A) :
    triplePair a b c
        (((TensorProduct.assoc R A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ - Δ.lTensor A ∘ₗ Δ) x) =
      (associator (⟨a⟩ : DualAlgebra Δ) ⟨b⟩ ⟨c⟩).val x := by
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, triplePair_sub,
    triplePair_assoc_rTensor_comul, triplePair_lTensor_comul, associator_apply,
    DualAlgebra.sub_val, DualAlgebra.mul_val, LinearMap.sub_apply, dualMul_apply]

private lemma triplePair_comm_lTensor (a b c : Module.Dual R A) (t : A ⊗[R] (A ⊗[R] A)) :
    triplePair a b c ((TensorProduct.comm R A A).toLinearMap.lTensor A t) =
      triplePair a c b t := by
  refine t.inductionOn (fun x yz ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, triplePair_add, h₁, h₂])
  refine yz.inductionOn (fun y z ↦ ?_) (fun _ _ h₁ h₂ ↦ by
    simp only [TensorProduct.tmul_add, map_add, triplePair_add, h₁, h₂])
  simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
    triplePair_tmul]
  ring

private lemma triplePair_admissibleDefect (Δ : A →ₗ[R] A ⊗[R] A) (a b c : Module.Dual R A) (x : A) :
    triplePair a b c
        ((cyclicPerm132.toLinearMap ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
            (TensorProduct.comm R A A).toLinearMap.rTensor A ∘ₗ Δ.rTensor A ∘ₗ Δ -
          (TensorProduct.comm R A A).toLinearMap.lTensor A ∘ₗ Δ.lTensor A ∘ₗ Δ +
          cyclicPerm123.toLinearMap ∘ₗ
            ((TensorProduct.assoc R A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ -
              Δ.lTensor A ∘ₗ Δ)) x) =
      (associator (⟨a⟩ : DualAlgebra Δ) ⟨c⟩ ⟨b⟩ +
        associator (⟨b⟩ : DualAlgebra Δ) ⟨c⟩ ⟨a⟩).val x := by
  have h1 :
      triplePair a b c
          (cyclicPerm132 ((TensorProduct.assoc R A A A)
            ((TensorProduct.comm R A A).toLinearMap.rTensor A (Δ.rTensor A (Δ x))))) =
        dualMul Δ (dualMul Δ a c) b x := by
    have hrw := DFunLike.congr_fun (cyclicPerm132_assoc_comm_rTensor_eq (R := R) (A := A))
      (Δ.rTensor A (Δ x))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hrw
    rw [hrw, triplePair_comm_lTensor, triplePair_assoc_rTensor_comul, dualMul_apply]
  have h2 :
      triplePair a b c ((TensorProduct.comm R A A).toLinearMap.lTensor A (Δ.lTensor A (Δ x))) =
        dualMul Δ a (dualMul Δ c b) x := by
    rw [triplePair_comm_lTensor, triplePair_lTensor_comul, dualMul_apply]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    triplePair_add, triplePair_sub, h1, h2, triplePair_cyclicPerm123,
    triplePair_assoc_rTensor_comul, triplePair_lTensor_comul, associator_apply,
    DualAlgebra.add_val, DualAlgebra.sub_val, DualAlgebra.mul_val, dualMul_apply]

/-- **Coalgebra duality**: on a finitely generated free `R`-module `A`, `Δ : A →ₗ[R] A ⊗[R] A`
defines an $A_3$-associative coalgebra iff `DualAlgebra Δ` is an $A_3$-associative algebra. -/
theorem isCoalgebra_iff_isA3Associative_dualAlgebra [Module.Free R A] [Module.Finite R A]
    (Δ : A →ₗ[R] A ⊗[R] A) : IsCoalgebra Δ ↔ IsA3Associative (DualAlgebra Δ) := by
  rw [isCoalgebra_iff]
  refine ⟨fun h ↦ ⟨fun a b c ↦ DualAlgebra.ext <| LinearMap.ext fun x ↦ ?_⟩,
    fun h ↦ LinearMap.ext fun x ↦ eq_of_triplePair_eq fun a b c ↦ ?_⟩
  · have hx := congrArg (triplePair a.val b.val c.val) (DFunLike.congr_fun h x)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, triplePair_cyclicSum,
      triplePair_coassocDefect, triplePair_zero] at hx
    have hsum :
        (associator a b c + associator b c a + associator c a b).val x =
          (associator (⟨a.val⟩ : DualAlgebra Δ) ⟨b.val⟩ ⟨c.val⟩).val x +
            (associator (⟨c.val⟩ : DualAlgebra Δ) ⟨a.val⟩ ⟨b.val⟩).val x +
            (associator (⟨b.val⟩ : DualAlgebra Δ) ⟨c.val⟩ ⟨a.val⟩).val x := by
      simp only [DualAlgebra.add_val, LinearMap.add_apply]; abel
    rw [hsum, hx]; rfl
  · simp only [LinearMap.comp_apply, LinearMap.zero_apply, triplePair_cyclicSum,
      triplePair_coassocDefect, triplePair_zero]
    have ha := DFunLike.congr_fun (congrArg DualAlgebra.val
      (h.a3_assoc (⟨a⟩ : DualAlgebra Δ) ⟨b⟩ ⟨c⟩)) x
    simp only [DualAlgebra.add_val, DualAlgebra.zero_val, LinearMap.add_apply,
      LinearMap.zero_apply] at ha
    rw [← ha]; abel

/-- **Admissible coalgebra duality**: on a finitely generated free `R`-module `A`,
`Δ : A →ₗ[R] A ⊗[R] A` is an admissible $A_3$-associative coalgebra iff `DualAlgebra Δ` is both
$A_3$-associative and anti-flexible. -/
theorem isAdmissibleCoalgebra_iff_dualAlgebra [Module.Free R A] [Module.Finite R A]
    (Δ : A →ₗ[R] A ⊗[R] A) :
    IsAdmissibleCoalgebra Δ ↔
      IsA3Associative (DualAlgebra Δ) ∧ IsAntiFlexible (DualAlgebra Δ) := by
  rw [isAdmissibleCoalgebra_iff, isCoalgebra_iff_isA3Associative_dualAlgebra]
  refine and_congr_right fun _ ↦
    ⟨fun h ↦ ⟨fun a b c ↦ DualAlgebra.ext <| LinearMap.ext fun x ↦ ?_⟩,
      fun h ↦ LinearMap.ext fun x ↦ eq_of_triplePair_eq fun a b c ↦ ?_⟩
  · have hx := congrArg (triplePair a.val b.val c.val) (DFunLike.congr_fun h x)
    rw [LinearMap.zero_apply, triplePair_admissibleDefect, triplePair_zero] at hx
    simp only [DualAlgebra.add_val, DualAlgebra.neg_val, LinearMap.add_apply,
      LinearMap.neg_apply] at hx ⊢
    exact eq_neg_of_add_eq_zero_left hx
  · rw [LinearMap.zero_apply, triplePair_admissibleDefect, triplePair_zero]
    have ha := DFunLike.congr_fun (congrArg DualAlgebra.val
      (associator_add_swap_eq_zero (⟨a⟩ : DualAlgebra Δ) ⟨b⟩ ⟨c⟩)) x
    simpa only [DualAlgebra.zero_val, LinearMap.zero_apply] using ha

/-- Given `[IsA3Associative (DualAlgebra Δ)]` on a finitely generated free `R`-module `A`,
`IsAdmissibleCoalgebra Δ` is equivalent to `IsAntiFlexible (DualAlgebra Δ)`. -/
theorem isAdmissibleCoalgebra_iff_isAntiFlexible_dualAlgebra [Module.Free R A] [Module.Finite R A]
    (Δ : A →ₗ[R] A ⊗[R] A) [IsA3Associative (DualAlgebra Δ)] :
    IsAdmissibleCoalgebra Δ ↔ IsAntiFlexible (DualAlgebra Δ) := by
  rw [isAdmissibleCoalgebra_iff_dualAlgebra]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨inferInstance, h⟩⟩

end DualAlgebraSection

/-! ### 5. Transferred Dual Actions and Dual Comultiplication `dualComul` -/

section TransferredDualActions
variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]

/-- Transfer a dual operator family `f : A →ₗ[R] Module.End R A` onto `B` along
`e : B ≃ₗ[R] Module.Dual R A`. -/
@[expose] def dualActionOn (e : B ≃ₗ[R] Module.Dual R A) (f : A →ₗ[R] Module.End R A) :
    A →ₗ[R] Module.End R B :=
  e.symm.conj.toLinearMap ∘ₗ dualAction f

/-- Definitional formula for `A3Associative.dualActionOn`. -/
theorem dualActionOn_def (e : B ≃ₗ[R] Module.Dual R A) (f : A →ₗ[R] Module.End R A) :
    dualActionOn e f = e.symm.conj.toLinearMap ∘ₗ dualAction f := rfl

@[simp, grind =] theorem apply_dualActionOn (e : B ≃ₗ[R] Module.Dual R A)
    (f : A →ₗ[R] Module.End R A) (x y : A) (b : B) :
    e (dualActionOn e f x b) y = e b (f x y) := by simp [dualActionOn_def]

@[simp, grind =] theorem dualActionOn_zero (e : B ≃ₗ[R] Module.Dual R A) :
    dualActionOn e 0 = 0 := by ext x b; apply e.injective; ext y; simp

@[simp, grind =] theorem dualActionOn_add (e : B ≃ₗ[R] Module.Dual R A)
    (f g : A →ₗ[R] Module.End R A) :
    dualActionOn e (f + g) = dualActionOn e f + dualActionOn e g := by
  ext x b; apply e.injective; ext y; simp

@[simp, grind =] theorem dualActionOn_neg (e : B ≃ₗ[R] Module.Dual R A)
    (f : A →ₗ[R] Module.End R A) :
    dualActionOn e (-f) = -dualActionOn e f := by
  ext x b; apply e.injective; ext y; simp

/-- Canonical `R`-linear equivalence `A ≃ₗ[R] Module.Dual R B` induced by `Module.evalEquiv R A`
and `e : B ≃ₗ[R] Module.Dual R A` when `A` is reflexive. -/
@[expose] noncomputable def evalEquivOfDual [Module.IsReflexive R A] (e : B ≃ₗ[R] Module.Dual R A) :
    A ≃ₗ[R] Module.Dual R B :=
  (Module.evalEquiv R A).trans e.dualMap

/-- Definitional formula for `A3Associative.evalEquivOfDual`. -/
theorem evalEquivOfDual_def [Module.IsReflexive R A] (e : B ≃ₗ[R] Module.Dual R A) :
    evalEquivOfDual e = (Module.evalEquiv R A).trans e.dualMap := rfl

@[simp, grind =] theorem evalEquivOfDual_apply [Module.IsReflexive R A]
    (e : B ≃ₗ[R] Module.Dual R A) (x : A) (b : B) : evalEquivOfDual e x b = e b x := rfl

/-- Transfer a dual operator family `g : B →ₗ[R] Module.End R B` onto `A` via
`evalEquivOfDual e : A ≃ₗ[R] Module.Dual R B`. -/
@[expose] noncomputable def evalDualActionOn [Module.IsReflexive R A] (e : B ≃ₗ[R] Module.Dual R A)
    (g : B →ₗ[R] Module.End R B) : B →ₗ[R] Module.End R A :=
  dualActionOn (evalEquivOfDual e) g

/-- Definitional formula for `A3Associative.evalDualActionOn`. -/
theorem evalDualActionOn_def [Module.IsReflexive R A] (e : B ≃ₗ[R] Module.Dual R A)
    (g : B →ₗ[R] Module.End R B) :
    evalDualActionOn e g = dualActionOn (evalEquivOfDual e) g := rfl

@[simp, grind =] theorem apply_evalDualActionOn [Module.IsReflexive R A]
    (e : B ≃ₗ[R] Module.Dual R A) (g : B →ₗ[R] Module.End R B) (b₁ b₂ : B) (x : A) :
    e b₁ (evalDualActionOn e g b₂ x) = e (g b₂ b₁) x := by
  simpa only [evalDualActionOn_def, evalEquivOfDual_apply] using
    apply_dualActionOn (evalEquivOfDual e) g b₂ b₁ x

@[simp, grind =] theorem evalDualActionOn_zero [Module.IsReflexive R A]
    (e : B ≃ₗ[R] Module.Dual R A) : evalDualActionOn e 0 = 0 := by simp [evalDualActionOn_def]

@[simp, grind =] theorem evalDualActionOn_add [Module.IsReflexive R A]
    (e : B ≃ₗ[R] Module.Dual R A) (g₁ g₂ : B →ₗ[R] Module.End R B) :
    evalDualActionOn e (g₁ + g₂) = evalDualActionOn e g₁ + evalDualActionOn e g₂ := by
  simp [evalDualActionOn_def]

@[simp, grind =] theorem evalDualActionOn_neg [Module.IsReflexive R A]
    (e : B ≃ₗ[R] Module.Dual R A) (g : B →ₗ[R] Module.End R B) :
    evalDualActionOn e (-g) = -evalDualActionOn e g := by simp [evalDualActionOn_def]

/-- `evalEquivOfDual` is involutive when both `A` and `B` are reflexive. -/
@[simp, grind =] theorem evalEquivOfDual_evalEquivOfDual [Module.IsReflexive R A]
    [Module.IsReflexive R B] (e : B ≃ₗ[R] Module.Dual R A) :
    evalEquivOfDual (evalEquivOfDual e) = e := by ext b x; rfl

/-- Applying `evalDualActionOn` to `evalEquivOfDual e` recovers `dualActionOn e`. -/
@[simp, grind =] theorem evalDualActionOn_evalEquivOfDual [Module.IsReflexive R A]
    [Module.IsReflexive R B] (e : B ≃ₗ[R] Module.Dual R A) (f : A →ₗ[R] Module.End R A) :
    evalDualActionOn (evalEquivOfDual e) f = dualActionOn e f := by
  rw [evalDualActionOn_def, evalEquivOfDual_evalEquivOfDual]

end TransferredDualActions

section CoadjointOn
variable {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [AddCommGroup B] [Module R B]

/-- Transported coadjoint representation `(dualActionOn e (rightMul R A),
dualActionOn e (leftMul R A))` of an admissible $A_3$-associative algebra `A` on `B`. -/
theorem isRepresentation_coadjointOn [IsA3Associative A] [IsAntiFlexible A]
    (e : B ≃ₗ[R] Module.Dual R A) :
    IsRepresentation (dualActionOn e (rightMul R A)) (dualActionOn e (leftMul R A)) := by
  have h := ((isRepresentation_adjoint R A).isRepresentation_dual
    (isAdmissibleRep_adjoint R A)).conj e.symm
  simpa only [dualActionOn_def] using h

/-- The transported coadjoint action `(dualActionOn e (rightMul R A),
dualActionOn e (leftMul R A))` satisfies `IsAdmissibleRep` whenever `A` is anti-flexible. -/
theorem isAdmissibleRep_coadjointOn [IsAntiFlexible A] (e : B ≃ₗ[R] Module.Dual R A) :
    IsAdmissibleRep (dualActionOn e (rightMul R A)) (dualActionOn e (leftMul R A)) := by
  have h := (isAdmissibleRep_adjoint R A).dual_self.conj e.symm
  simpa only [dualActionOn_def] using h

end CoadjointOn

section DualComulSection
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Free R M] [Module.Finite R M]

/-- Dualize an `R`-bilinear multiplication `op : M →ₗ[R] M →ₗ[R] M` to a comultiplication
`Module.Dual R M →ₗ[R] Module.Dual R M ⊗[R] Module.Dual R M`. -/
@[expose] noncomputable def dualizeMul (op : M →ₗ[R] M →ₗ[R] M) :
    Module.Dual R M →ₗ[R] Module.Dual R M ⊗[R] Module.Dual R M :=
  (TensorProduct.dualDistribEquiv R M M).symm.toLinearMap ∘ₗ (TensorProduct.lift op).dualMap

/-- Definitional formula for `A3Associative.dualizeMul`. -/
theorem dualizeMul_def (op : M →ₗ[R] M →ₗ[R] M) :
    dualizeMul op =
      (TensorProduct.dualDistribEquiv R M M).symm.toLinearMap ∘ₗ
        (TensorProduct.lift op).dualMap := rfl

@[simp, grind =] theorem dualDistrib_dualizeMul (op : M →ₗ[R] M →ₗ[R] M) (a : Module.Dual R M)
    (x y : M) : TensorProduct.dualDistrib R M M (dualizeMul op a) (x ⊗ₜ[R] y) = a (op x y) := by
  rw [dualizeMul_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
    ← TensorProduct.toLinearMap_dualDistribEquiv, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rfl

end DualComulSection

private lemma dualDistrib_map_evalSymm {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [Module.Free R A] [Module.Finite R A] [AddCommGroup B] [Module R B]
    (e : B ≃ₗ[R] Module.Dual R A) (b₁ b₂ : B) (t : Module.Dual R B ⊗[R] Module.Dual R B) :
    TensorProduct.dualDistrib R A A (e b₁ ⊗ₜ[R] e b₂)
        ((TensorProduct.congr (evalEquivOfDual e).symm (evalEquivOfDual e).symm).toLinearMap t) =
      TensorProduct.dualDistrib R B B t (b₁ ⊗ₜ[R] b₂) := by
  have he (b : B) (u : Module.Dual R B) : e b ((evalEquivOfDual e).symm u) = u b := by
    have h := LinearMap.congr_fun ((evalEquivOfDual e).apply_symm_apply u) b
    simpa only [evalEquivOfDual_apply] using h
  exact t.inductionOn (fun u v ↦ by
      simp only [LinearEquiv.coe_coe, TensorProduct.congr_tmul, TensorProduct.dualDistrib_apply,
        he])
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, h₁, h₂])

section DualComulAlgebra
variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [Module.Free R A] [Module.Finite R A] [NonUnitalNonAssocRing B] [Module R B]
  [IsScalarTower R B B] [SMulCommClass R B B]

/-- Comultiplication `Δ : A →ₗ[R] A ⊗[R] A` dualizing the multiplication on `B` along
`e : B ≃ₗ[R] Module.Dual R A`. -/
@[expose] noncomputable def dualComul (e : B ≃ₗ[R] Module.Dual R A) : A →ₗ[R] A ⊗[R] A :=
  let _ : Module.Free R B := Module.Free.of_equiv e.symm
  let _ : Module.Finite R B := Module.Finite.equiv e.symm
  let eEval := evalEquivOfDual e
  (TensorProduct.congr eEval.symm eEval.symm).toLinearMap ∘ₗ
    dualizeMul (leftMul R B) ∘ₗ eEval.toLinearMap

/-- Definitional formula for `A3Associative.dualComul`. -/
theorem dualComul_def (e : B ≃ₗ[R] Module.Dual R A) :
    dualComul e =
      let _ : Module.Free R B := Module.Free.of_equiv e.symm
      let _ : Module.Finite R B := Module.Finite.equiv e.symm
      let eEval := evalEquivOfDual e
      (TensorProduct.congr eEval.symm eEval.symm).toLinearMap ∘ₗ
        dualizeMul (leftMul R B) ∘ₗ eEval.toLinearMap := rfl

@[simp, grind =] theorem dualDistrib_dualComul (e : B ≃ₗ[R] Module.Dual R A) (x : A)
    (b₁ b₂ : B) :
    TensorProduct.dualDistrib R A A (e b₁ ⊗ₜ[R] e b₂) (dualComul e x) = e (b₁ * b₂) x := by
  let _ : Module.Free R B := Module.Free.of_equiv e.symm
  let _ : Module.Finite R B := Module.Finite.equiv e.symm
  rw [dualComul_def, LinearMap.comp_apply, LinearMap.comp_apply, dualDistrib_map_evalSymm,
    dualDistrib_dualizeMul]
  rfl

private noncomputable def toDualAlgebraHom (e : B ≃ₗ[R] Module.Dual R A) :
    B →ₙₐ[R] DualAlgebra (dualComul e) where
  toFun b := ⟨e b⟩
  map_zero' := DualAlgebra.ext (map_zero e)
  map_add' b₁ b₂ := DualAlgebra.ext (map_add e b₁ b₂)
  map_smul' r b := DualAlgebra.ext (map_smul e r b)
  map_mul' b₁ b₂ := DualAlgebra.ext <| LinearMap.ext fun x ↦ by
    simp only [DualAlgebra.mul_val, dualMul_apply, dualDistrib_dualComul]

private noncomputable def ofDualAlgebraHom (e : B ≃ₗ[R] Module.Dual R A) :
    DualAlgebra (dualComul e) →ₙₐ[R] B where
  toFun d := e.symm d.val
  map_zero' := map_zero e.symm
  map_add' d₁ d₂ := map_add e.symm d₁.val d₂.val
  map_smul' r d := map_smul e.symm r d.val
  map_mul' d₁ d₂ := e.injective <| LinearMap.ext fun x ↦ by
    simp only [LinearEquiv.apply_symm_apply, DualAlgebra.mul_val, dualMul_apply,
      ← dualDistrib_dualComul e x (e.symm d₁.val) (e.symm d₂.val)]

/-- `dualComul e` is an $A_3$-associative coalgebra iff `B` is $A_3$-associative. -/
theorem isCoalgebra_dualComul_iff (e : B ≃ₗ[R] Module.Dual R A) :
    IsCoalgebra (dualComul e) ↔ IsA3Associative B := by
  rw [isCoalgebra_iff_isA3Associative_dualAlgebra]
  have hsurj₁ : Function.Surjective (toDualAlgebraHom e) :=
    fun d ↦ ⟨e.symm d.val, DualAlgebra.ext (e.apply_symm_apply d.val)⟩
  have hsurj₂ : Function.Surjective (ofDualAlgebraHom e) :=
    fun b ↦ ⟨⟨e b⟩, e.symm_apply_apply b⟩
  exact ⟨fun _ ↦ isA3Associative_of_surjective hsurj₂,
    fun _ ↦ isA3Associative_of_surjective hsurj₁⟩

/-- `dualComul e` is an admissible $A_3$-associative coalgebra iff `B` is both $A_3$-associative
and anti-flexible. -/
theorem isAdmissibleCoalgebra_dualComul_iff (e : B ≃ₗ[R] Module.Dual R A) :
    IsAdmissibleCoalgebra (dualComul e) ↔ IsA3Associative B ∧ IsAntiFlexible B := by
  rw [isAdmissibleCoalgebra_iff_dualAlgebra]
  have hsurj₁ : Function.Surjective (toDualAlgebraHom e) :=
    fun d ↦ ⟨e.symm d.val, DualAlgebra.ext (e.apply_symm_apply d.val)⟩
  have hsurj₂ : Function.Surjective (ofDualAlgebraHom e) :=
    fun b ↦ ⟨⟨e b⟩, e.symm_apply_apply b⟩
  exact ⟨fun ⟨_, _⟩ ↦
      ⟨isA3Associative_of_surjective hsurj₂, isAntiFlexible_of_surjective hsurj₂⟩,
    fun ⟨_, _⟩ ↦
      ⟨isA3Associative_of_surjective hsurj₁, isAntiFlexible_of_surjective hsurj₁⟩⟩

/-- Recovering `Δ` from its dual algebra: `dualComul (DualAlgebra.toDualEquiv Δ) = Δ`. -/
@[simp, grind =] theorem dualComul_toDualEquiv (Δ : A →ₗ[R] A ⊗[R] A) :
    dualComul (DualAlgebra.toDualEquiv Δ) = Δ := by
  ext x : 1
  refine eq_of_dualDistrib_tmul_eq fun a b ↦ ?_
  have h := dualDistrib_dualComul (DualAlgebra.toDualEquiv Δ) x ⟨a⟩ ⟨b⟩
  simpa only [DualAlgebra.toDualEquiv_apply, DualAlgebra.mul_val, dualMul_apply] using h

end DualComulAlgebra

/-! ### 6. Matched Pair and Bialgebra Equivalence -/

section MatchedPairHelpers
variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

private lemma eq_dualTensor_iff_pair [Module.Free R A] [Module.Finite R A]
    (e : B ≃ₗ[R] Module.Dual R A) (t₁ t₂ : A ⊗[R] A) :
    t₁ = t₂ ↔ ∀ a b : B,
      TensorProduct.dualDistrib R A A (e a ⊗ₜ[R] e b) t₁ =
        TensorProduct.dualDistrib R A A (e a ⊗ₜ[R] e b) t₂ :=
  ⟨fun h _ _ ↦ by rw [h], fun h ↦ eq_of_dualDistrib_tmul_eq fun u v ↦ by
    rw [← e.apply_symm_apply u, ← e.apply_symm_apply v]; exact h _ _⟩

private lemma dualMap_comp_e (e : B ≃ₗ[R] Module.Dual R A) (f : A →ₗ[R] Module.End R A)
    (x : A) (b : B) : (f x).dualMap (e b) = e (dualActionOn e f x b) := by ext y; simp

private lemma pair_swap [Module.IsReflexive R A] (e : B ≃ₗ[R] Module.Dual R A)
    (f : A →ₗ[R] Module.End R A) (g : B →ₗ[R] Module.End R B) (x y : A) (a b : B) :
    e b (f y (evalDualActionOn e g a x)) = e (g a (dualActionOn e f y b)) x := by
  rw [← apply_dualActionOn e f y (evalDualActionOn e g a x) b, apply_evalDualActionOn]

end MatchedPairHelpers

private lemma isRepresentation_evalCoadjointOn_iff {R A B : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [Module.Free R A] [Module.Finite R A]
    [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
    [IsAntiFlexible B] (e : B ≃ₗ[R] Module.Dual R A) :
    IsRepresentation (evalDualActionOn e (rightMul R B)) (evalDualActionOn e (leftMul R B)) ↔
      IsA3Associative B := by
  refine ⟨fun hRep ↦ ⟨fun a b c ↦ e.injective <| LinearMap.ext fun x ↦ ?_⟩, fun _ ↦ ?_⟩
  · have h0 := congrArg (e c) (hRep.rep_apply a b x)
    simp only [map_zero, map_sub, map_add, apply_evalDualActionOn, rightMul_apply,
      leftMul_apply] at h0
    have haf := DFunLike.congr_fun (congrArg e (associator_add_swap_eq_zero a b c)) x
    simp only [associator_apply, map_add, map_sub, map_zero, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.zero_apply] at haf
    have hgoal :
        e (associator a b c + associator b c a + associator c a b) x =
          (e ((a * c) * b) x - e (a * (c * b)) x + (e ((b * c) * a) x - e (b * (c * a)) x)) -
            (e (c * (a * b)) x - e ((a * b) * c) x + e ((a * c) * b) x - e ((c * a) * b) x +
              e (a * (b * c)) x - e (a * (c * b)) x) := by
      simp only [associator_apply, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
      abel
    rw [hgoal, haf, h0, sub_self, map_zero, LinearMap.zero_apply]
  · rw [evalDualActionOn_def, evalDualActionOn_def]
    exact isRepresentation_coadjointOn (evalEquivOfDual e)

section MatchedPairEquiv
variable {R A B : Type*} [CommRing R]
  [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
  [Module.Free R A] [Module.Finite R A]
  [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]

private lemma mpA_iff_compat1 (e : B ≃ₗ[R] Module.Dual R A) :
    (∀ (a : B) (x y : A),
      (evalDualActionOn e (leftMul R B) a - evalDualActionOn e (rightMul R B) a) (x * y) =
        x * (evalDualActionOn e (leftMul R B) a y) -
          (evalDualActionOn e (leftMul R B) a y) * x +
        y * (evalDualActionOn e (rightMul R B) a x) -
          (evalDualActionOn e (rightMul R B) a x) * y +
        (evalDualActionOn e (leftMul R B) (dualActionOn e (rightMul R A) y a) -
          evalDualActionOn e (rightMul R B) (dualActionOn e (rightMul R A) y a)) x +
        (evalDualActionOn e (leftMul R B) (dualActionOn e (leftMul R A) x a) -
          evalDualActionOn e (rightMul R B) (dualActionOn e (leftMul R A) x a)) y) ↔
      IsBialgebraCompat1 (dualComul e) := by
  have hEq (a b : B) (x y : A) :
      TensorProduct.dualDistrib R A A (e a ⊗ₜ[R] e b)
          (((TensorProduct.comm R A A).toLinearMap - (LinearMap.id : A ⊗[R] A →ₗ[R] A ⊗[R] A))
              (dualComul e (x * y) - (rightMul R A y).rTensor A (dualComul e x) -
                (leftMul R A x).lTensor A (dualComul e y)) +
            ((leftMul R A y).lTensor A - (rightMul R A y).rTensor A)
              (TensorProduct.comm R A A (dualComul e x)) +
            ((leftMul R A x).rTensor A - (rightMul R A x).lTensor A) (dualComul e y)) =
        e b ((x * (evalDualActionOn e (leftMul R B) a y) -
            (evalDualActionOn e (leftMul R B) a y) * x +
          y * (evalDualActionOn e (rightMul R B) a x) -
            (evalDualActionOn e (rightMul R B) a x) * y +
          (evalDualActionOn e (leftMul R B) (dualActionOn e (rightMul R A) y a) -
            evalDualActionOn e (rightMul R B) (dualActionOn e (rightMul R A) y a)) x +
          (evalDualActionOn e (leftMul R B) (dualActionOn e (leftMul R A) x a) -
            evalDualActionOn e (rightMul R B) (dualActionOn e (leftMul R A) x a)) y) -
          (evalDualActionOn e (leftMul R B) a -
            evalDualActionOn e (rightMul R B) a) (x * y)) := by
    simp only [map_add, map_sub, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
      dualDistrib_comm_right, dualDistrib_rTensor_right, dualDistrib_lTensor_right,
      dualMap_comp_e, dualDistrib_dualComul, apply_evalDualActionOn, leftMul_apply, rightMul_apply]
    have h1 : e b (x * evalDualActionOn e (leftMul R B) a y) =
        e (a * dualActionOn e (leftMul R A) x b) y := by
      rw [← leftMul_apply (R := R) x, pair_swap]; rfl
    have h2 : e b (evalDualActionOn e (leftMul R B) a y * x) =
        e (a * dualActionOn e (rightMul R A) x b) y := by
      rw [← rightMul_apply (R := R) x, pair_swap]; rfl
    have h3 : e b (y * evalDualActionOn e (rightMul R B) a x) =
        e (dualActionOn e (leftMul R A) y b * a) x := by
      rw [← leftMul_apply (R := R) y, pair_swap]; rfl
    have h4 : e b (evalDualActionOn e (rightMul R B) a x * y) =
        e (dualActionOn e (rightMul R A) y b * a) x := by
      rw [← rightMul_apply (R := R) y, pair_swap]; rfl
    rw [h1, h2, h3, h4]
    abel
  rw [isBialgebraCompat1_iff]
  simp only [eq_dualTensor_iff_pair e, map_zero, hEq]
  refine ⟨fun h x y a b ↦ ?_,
    fun h a x y ↦ (evalEquivOfDual e).injective <| LinearMap.ext fun b ↦ ?_⟩
  · have hxy := congrArg (e b) (h a x y)
    rw [map_sub, ← hxy, sub_self]
  · have hxy := h x y a b
    rw [map_sub, sub_eq_zero] at hxy
    simpa only [evalEquivOfDual_apply] using hxy.symm

private lemma mpB_iff_compat2 (e : B ≃ₗ[R] Module.Dual R A) :
    (∀ (x : A) (a b : B),
      (dualActionOn e (leftMul R A) x - dualActionOn e (rightMul R A) x) (a * b) =
        a * (dualActionOn e (leftMul R A) x b) - (dualActionOn e (leftMul R A) x b) * a +
        b * (dualActionOn e (rightMul R A) x a) - (dualActionOn e (rightMul R A) x a) * b +
        (dualActionOn e (leftMul R A) (evalDualActionOn e (rightMul R B) b x) -
          dualActionOn e (rightMul R A) (evalDualActionOn e (rightMul R B) b x)) a +
        (dualActionOn e (leftMul R A) (evalDualActionOn e (leftMul R B) a x) -
          dualActionOn e (rightMul R A) (evalDualActionOn e (leftMul R B) a x)) b) ↔
      IsBialgebraCompat2 (dualComul e) := by
  have hEq (a b : B) (x y : A) :
      TensorProduct.dualDistrib R A A (e a ⊗ₜ[R] e b)
          (dualComul e (x * y - y * x) +
            ((leftMul R A y).rTensor A + (leftMul R A y).lTensor A -
              (rightMul R A y).lTensor A - (rightMul R A y).rTensor A) (dualComul e x) -
            ((leftMul R A x).lTensor A - (rightMul R A x).rTensor A)
              (dualComul e y - TensorProduct.comm R A A (dualComul e y))) =
        e ((dualActionOn e (leftMul R A) x - dualActionOn e (rightMul R A) x) (a * b) -
          (a * (dualActionOn e (leftMul R A) x b) - (dualActionOn e (leftMul R A) x b) * a +
            b * (dualActionOn e (rightMul R A) x a) - (dualActionOn e (rightMul R A) x a) * b +
            (dualActionOn e (leftMul R A) (evalDualActionOn e (rightMul R B) b x) -
              dualActionOn e (rightMul R A) (evalDualActionOn e (rightMul R B) b x)) a +
            (dualActionOn e (leftMul R A) (evalDualActionOn e (leftMul R B) a x) -
              dualActionOn e (rightMul R A) (evalDualActionOn e (leftMul R B) a x)) b)) y := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      dualDistrib_rTensor_right, dualDistrib_lTensor_right, dualDistrib_comm_right,
      dualMap_comp_e, dualDistrib_dualComul, apply_dualActionOn, leftMul_apply, rightMul_apply]
    have h1 : e a (evalDualActionOn e (rightMul R B) b x * y) =
        e (dualActionOn e (rightMul R A) y a * b) x := by
      rw [← rightMul_apply (R := R) y, pair_swap]; rfl
    have h2 : e a (y * evalDualActionOn e (rightMul R B) b x) =
        e (dualActionOn e (leftMul R A) y a * b) x := by
      rw [← leftMul_apply (R := R) y, pair_swap]; rfl
    have h3 : e b (evalDualActionOn e (leftMul R B) a x * y) =
        e (a * dualActionOn e (rightMul R A) y b) x := by
      rw [← rightMul_apply (R := R) y, pair_swap]; rfl
    have h4 : e b (y * evalDualActionOn e (leftMul R B) a x) =
        e (a * dualActionOn e (leftMul R A) y b) x := by
      rw [← leftMul_apply (R := R) y, pair_swap]; rfl
    rw [h1, h2, h3, h4]
    abel
  rw [isBialgebraCompat2_iff]
  simp only [eq_dualTensor_iff_pair e, map_zero, hEq]
  refine ⟨fun h x y a b ↦ ?_, fun h x a b ↦ e.injective <| LinearMap.ext fun y ↦ ?_⟩
  · rw [h x a b, sub_self, map_zero, LinearMap.zero_apply]
  · have hxy := h x y a b
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at hxy
    exact hxy

/-- **Matched pair ↔ bialgebra equivalence**: for a finitely generated free admissible
$A_3$-associative `R`-algebra `A`, an anti-flexible `R`-algebra `B`, and
`e : B ≃ₗ[R] Module.Dual R A`, the coadjoint actions form a matched pair of $A_3$-associative
algebras iff `(A, dualComul e)` is an $A_3$-associative bialgebra. -/
theorem isMatchedPair_coadjoint_iff_isBialgebra [IsA3Associative A] [IsAntiFlexible A]
    [IsAntiFlexible B] (e : B ≃ₗ[R] Module.Dual R A) :
    IsMatchedPair (dualActionOn e (rightMul R A)) (dualActionOn e (leftMul R A))
        (evalDualActionOn e (rightMul R B)) (evalDualActionOn e (leftMul R B)) ↔
      IsBialgebra (dualComul e) := by
  rw [isMatchedPair_iff, isBialgebra_iff, isRepresentation_evalCoadjointOn_iff e,
    isCoalgebra_dualComul_iff e, mpA_iff_compat1 e, mpB_iff_compat2 e]
  exact ⟨fun ⟨_, hB, h1, h2⟩ ↦ ⟨inferInstance, hB, h1, h2⟩,
    fun ⟨_, hB, h1, h2⟩ ↦ ⟨isRepresentation_coadjointOn e, hB, h1, h2⟩⟩

/-- Specialization of `isMatchedPair_coadjoint_iff_isBialgebra` to `(A, Δ)` and its dual algebra
`DualAlgebra Δ` when `[IsAntiFlexible (DualAlgebra Δ)]`. -/
theorem isMatchedPair_coadjoint_dualAlgebra_iff_isBialgebra [IsA3Associative A] [IsAntiFlexible A]
    (Δ : A →ₗ[R] A ⊗[R] A) [IsAntiFlexible (DualAlgebra Δ)] :
    IsMatchedPair
        (dualActionOn (DualAlgebra.toDualEquiv Δ) (rightMul R A))
        (dualActionOn (DualAlgebra.toDualEquiv Δ) (leftMul R A))
        (evalDualActionOn (DualAlgebra.toDualEquiv Δ) (rightMul R (DualAlgebra Δ)))
        (evalDualActionOn (DualAlgebra.toDualEquiv Δ) (leftMul R (DualAlgebra Δ))) ↔
      IsBialgebra Δ := by
  simpa only [dualComul_toDualEquiv] using
    isMatchedPair_coadjoint_iff_isBialgebra (DualAlgebra.toDualEquiv Δ)

end MatchedPairEquiv

/-! ### 7. Concrete Positive and Negative Witnesses -/

section Witnesses

private def ex213Coord₀ : Module.Dual ℚ (AdmissibleEx213 ℚ) :=
  { toFun := fun x ↦ x.val 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private def ex213Coord₁ : Module.Dual ℚ (AdmissibleEx213 ℚ) :=
  { toFun := fun x ↦ x.val 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private def lie2dCoord₀ : Module.Dual ℚ (NonAbelianLie2D ℚ) :=
  { toFun := fun x ↦ x.val 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private def lie2dCoord₁ : Module.Dual ℚ (NonAbelianLie2D ℚ) :=
  { toFun := fun x ↦ x.val 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Diagonal comultiplication `Δ(e₀) = e₀ ⊗ₜ e₀`, `Δ(e₁) = 0` on `AdmissibleEx213 ℚ`. -/
@[expose] def admissibleEx213DiagComul :
    AdmissibleEx213 ℚ →ₗ[ℚ] AdmissibleEx213 ℚ ⊗[ℚ] AdmissibleEx213 ℚ where
  toFun x := x.val 0 • (AdmissibleEx213.e₀ ⊗ₜ[ℚ] AdmissibleEx213.e₀)
  map_add' x y := by simp [add_smul]
  map_smul' r x := by simp [smul_smul]

/-- Definitional formula for `A3Associative.admissibleEx213DiagComul`. -/
theorem admissibleEx213DiagComul_def (x : AdmissibleEx213 ℚ) :
    admissibleEx213DiagComul x = x.val 0 • (AdmissibleEx213.e₀ ⊗ₜ[ℚ] AdmissibleEx213.e₀) := rfl

@[simp, grind =] theorem admissibleEx213DiagComul_apply (x : AdmissibleEx213 ℚ) :
    admissibleEx213DiagComul x = x.val 0 • (AdmissibleEx213.e₀ ⊗ₜ[ℚ] AdmissibleEx213.e₀) := rfl

/-- Positive bialgebra witness on `AdmissibleEx213 ℚ`: `admissibleEx213DiagComul` is nonzero and
defines an admissible $A_3$-associative coalgebra and $A_3$-associative bialgebra. -/
theorem admissibleEx213_diagComul_isBialgebra :
    admissibleEx213DiagComul ≠ 0 ∧
      IsCoalgebra admissibleEx213DiagComul ∧
      IsAdmissibleCoalgebra admissibleEx213DiagComul ∧
      IsBialgebra admissibleEx213DiagComul := by
  have hne : admissibleEx213DiagComul ≠ 0 := fun h ↦ by
    have h1 := congrArg (TensorProduct.dualDistrib ℚ _ _ (ex213Coord₀ ⊗ₜ[ℚ] ex213Coord₀))
      (DFunLike.congr_fun h AdmissibleEx213.e₀)
    simp [ex213Coord₀] at h1
  have hco :
      (TensorProduct.assoc ℚ _ _ _).toLinearMap ∘ₗ
          admissibleEx213DiagComul.rTensor (AdmissibleEx213 ℚ) ∘ₗ admissibleEx213DiagComul =
        admissibleEx213DiagComul.lTensor (AdmissibleEx213 ℚ) ∘ₗ admissibleEx213DiagComul := by
    ext x : 1
    simp [LinearMap.comp_apply]
  have hadm : IsAdmissibleCoalgebra admissibleEx213DiagComul :=
    isAdmissibleCoalgebra_of_coassoc hco
  have hcomm (x y : AdmissibleEx213 ℚ) : x * y = y * x := IsMulCommutative.is_comm.comm x y
  have hc1 : IsBialgebraCompat1 admissibleEx213DiagComul := fun x y ↦ by
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe, map_sub,
      admissibleEx213DiagComul_apply, map_smul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.comm_tmul, leftMul_apply, rightMul_apply, hcomm _ AdmissibleEx213.e₀]
    rw [sub_self, smul_zero]
    abel
  have hc2 : IsBialgebraCompat2 admissibleEx213DiagComul := fun x y ↦ by
    simp only [hcomm y x, sub_self, map_zero, zero_add, LinearMap.sub_apply, LinearMap.add_apply,
      admissibleEx213DiagComul_apply, map_smul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.comm_tmul, leftMul_apply, rightMul_apply, hcomm _ AdmissibleEx213.e₀,
      sub_self, map_zero, sub_zero]
    abel_nf
    simp
  exact ⟨hne, hadm.isCoalgebra, hadm, ⟨inferInstance, hadm.isCoalgebra, hc1, hc2⟩⟩

/-- Skew-symmetric comultiplication `Δ(e₀) = e₀ ⊗ₜ e₁ - e₁ ⊗ₜ e₀`, `Δ(e₁) = 0` on
`NonAbelianLie2D ℚ`. -/
@[expose] def nonAbelianLie2DSkewComul :
    NonAbelianLie2D ℚ →ₗ[ℚ] NonAbelianLie2D ℚ ⊗[ℚ] NonAbelianLie2D ℚ where
  toFun x :=
    x.val 0 • (NonAbelianLie2D.e₀ ⊗ₜ[ℚ] NonAbelianLie2D.e₁ -
      NonAbelianLie2D.e₁ ⊗ₜ[ℚ] NonAbelianLie2D.e₀)
  map_add' x y := by simp [add_smul]
  map_smul' r x := by simp [smul_smul]

/-- Definitional formula for `A3Associative.nonAbelianLie2DSkewComul`. -/
theorem nonAbelianLie2DSkewComul_def (x : NonAbelianLie2D ℚ) :
    nonAbelianLie2DSkewComul x =
      x.val 0 • (NonAbelianLie2D.e₀ ⊗ₜ[ℚ] NonAbelianLie2D.e₁ -
        NonAbelianLie2D.e₁ ⊗ₜ[ℚ] NonAbelianLie2D.e₀) := rfl

@[simp, grind =] theorem nonAbelianLie2DSkewComul_apply (x : NonAbelianLie2D ℚ) :
    nonAbelianLie2DSkewComul x =
      x.val 0 • (NonAbelianLie2D.e₀ ⊗ₜ[ℚ] NonAbelianLie2D.e₁ -
        NonAbelianLie2D.e₁ ⊗ₜ[ℚ] NonAbelianLie2D.e₀) := rfl

private lemma lie2d_mul_e₀ (y : NonAbelianLie2D ℚ) :
    y * NonAbelianLie2D.e₀ = -(y.val 1) • NonAbelianLie2D.e₁ := by
  ext i; fin_cases i <;> simp

private lemma lie2d_e₀_mul (y : NonAbelianLie2D ℚ) :
    NonAbelianLie2D.e₀ * y = (y.val 1) • NonAbelianLie2D.e₁ := by
  ext i; fin_cases i <;> simp

private lemma lie2d_mul_e₁ (y : NonAbelianLie2D ℚ) :
    y * NonAbelianLie2D.e₁ = (y.val 0) • NonAbelianLie2D.e₁ := by
  ext i; fin_cases i <;> simp

private lemma lie2d_e₁_mul (y : NonAbelianLie2D ℚ) :
    NonAbelianLie2D.e₁ * y = -(y.val 0) • NonAbelianLie2D.e₁ := by
  ext i; fin_cases i <;> simp

private lemma isAdmissibleCoalgebra_skew_of_coord {M : Type*} [AddCommGroup M] [Module ℚ M]
    (Δ : M →ₗ[ℚ] M ⊗[ℚ] M) (f : M → ℚ) (u v : M)
    (hΔ : ∀ x : M, Δ x = f x • (u ⊗ₜ[ℚ] v - v ⊗ₜ[ℚ] u)) (hfu : f u = 1) (hfv : f v = 0) :
    IsAdmissibleCoalgebra Δ := by
  have hr (x : M) :
      TensorProduct.assoc ℚ M M M (Δ.rTensor M (Δ x)) =
        f x • (u ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] v) - v ⊗ₜ[ℚ] (u ⊗ₜ[ℚ] v)) := by
    simp only [hΔ, map_smul, map_sub, LinearMap.rTensor_tmul, hfu, hfv, one_smul, zero_smul,
      TensorProduct.zero_tmul, sub_zero, TensorProduct.sub_tmul, TensorProduct.assoc_tmul]
  have hl (x : M) :
      Δ.lTensor M (Δ x) =
        f x • (v ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] u) - v ⊗ₜ[ℚ] (u ⊗ₜ[ℚ] v)) := by
    simp only [hΔ, map_smul, map_sub, LinearMap.lTensor_tmul, hfu, hfv, one_smul, zero_smul,
      TensorProduct.tmul_zero, zero_sub, TensorProduct.tmul_sub]
    rw [neg_sub]
  have hcoalg : IsCoalgebra Δ := by
    rw [isCoalgebra_iff]; ext x : 1
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.zero_apply, LinearEquiv.coe_coe,
      hr, hl, ← smul_sub, map_smul, map_sub, cyclicSum_apply, cyclicPerm132_tmul,
      cyclicPerm123_tmul]
    have h0 :
        u ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] v) + v ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] u) + v ⊗ₜ[ℚ] (u ⊗ₜ[ℚ] v) -
            (v ⊗ₜ[ℚ] (u ⊗ₜ[ℚ] v) + u ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] v) + v ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] u)) -
          (v ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] u) + v ⊗ₜ[ℚ] (u ⊗ₜ[ℚ] v) + u ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] v) -
            (v ⊗ₜ[ℚ] (u ⊗ₜ[ℚ] v) + u ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] v) + v ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] u))) = 0 := by abel
    rw [h0, smul_zero]
  refine ⟨hcoalg, ?_⟩; ext x : 1
  have h1 :
      cyclicPerm132 (TensorProduct.assoc ℚ M M M
          ((TensorProduct.comm ℚ M M).toLinearMap.rTensor M (Δ.rTensor M (Δ x)))) =
        f x • (u ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] v) - v ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] u)) := by
    have hcomm := DFunLike.congr_fun (cyclicPerm132_assoc_comm_rTensor_eq (R := ℚ) (A := M))
      (Δ.rTensor M (Δ x))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hcomm
    rw [hcomm, hr]
    simp only [map_smul, map_sub, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.comm_tmul]
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.zero_apply,
    LinearEquiv.coe_coe, h1, hr, hl, ← smul_sub, ← smul_add, map_smul, map_sub,
    LinearMap.lTensor_tmul, TensorProduct.comm_tmul, cyclicPerm123_tmul]
  have h0 :
      u ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] v) - v ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] u) -
          (v ⊗ₜ[ℚ] (u ⊗ₜ[ℚ] v) - v ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] u)) +
        (v ⊗ₜ[ℚ] (u ⊗ₜ[ℚ] v) - v ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] u) -
          (u ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] v) - v ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] u))) = 0 := by abel
  rw [h0, smul_zero]

/-- Non-symmetric bialgebra witness on `NonAbelianLie2D ℚ`: `nonAbelianLie2DSkewComul` is an
admissible $A_3$-associative coalgebra and $A_3$-associative bialgebra whose coproduct on `e₀` is
strictly non-symmetric (`τ (Δ e₀) ≠ Δ e₀`). -/
theorem nonAbelianLie2D_skewComul_isBialgebra :
    TensorProduct.comm ℚ _ _ (nonAbelianLie2DSkewComul NonAbelianLie2D.e₀) ≠
        nonAbelianLie2DSkewComul NonAbelianLie2D.e₀ ∧
      IsAdmissibleCoalgebra nonAbelianLie2DSkewComul ∧
      IsBialgebra nonAbelianLie2DSkewComul := by
  have hnsymm :
      TensorProduct.comm ℚ _ _ (nonAbelianLie2DSkewComul NonAbelianLie2D.e₀) ≠
        nonAbelianLie2DSkewComul NonAbelianLie2D.e₀ := fun h ↦ by
    have h1 := congrArg (TensorProduct.dualDistrib ℚ _ _ (lie2dCoord₀ ⊗ₜ[ℚ] lie2dCoord₁)) h
    simp [lie2dCoord₀, lie2dCoord₁] at h1
    norm_num at h1
  have hadm : IsAdmissibleCoalgebra nonAbelianLie2DSkewComul :=
    isAdmissibleCoalgebra_skew_of_coord nonAbelianLie2DSkewComul (fun x ↦ x.val 0)
      NonAbelianLie2D.e₀ NonAbelianLie2D.e₁ (fun _ ↦ rfl) rfl rfl
  have hpair (a b : Module.Dual ℚ (NonAbelianLie2D ℚ)) (x : NonAbelianLie2D ℚ) :
      TensorProduct.dualDistrib ℚ _ _ (a ⊗ₜ[ℚ] b) (nonAbelianLie2DSkewComul x) =
        x.val 0 * (a NonAbelianLie2D.e₀ * b NonAbelianLie2D.e₁ -
          a NonAbelianLie2D.e₁ * b NonAbelianLie2D.e₀) := by
    simp only [nonAbelianLie2DSkewComul_apply, map_smul, map_sub, TensorProduct.dualDistrib_apply,
      smul_eq_mul]
  have hdual_l (a : Module.Dual ℚ (NonAbelianLie2D ℚ)) (y : NonAbelianLie2D ℚ) :
      (leftMul ℚ (NonAbelianLie2D ℚ) y).dualMap a NonAbelianLie2D.e₀ =
          -(y.val 1) * a NonAbelianLie2D.e₁ ∧
        (leftMul ℚ (NonAbelianLie2D ℚ) y).dualMap a NonAbelianLie2D.e₁ =
          y.val 0 * a NonAbelianLie2D.e₁ := by
    simp [lie2d_mul_e₀, lie2d_mul_e₁]
  have hdual_r (a : Module.Dual ℚ (NonAbelianLie2D ℚ)) (y : NonAbelianLie2D ℚ) :
      (rightMul ℚ (NonAbelianLie2D ℚ) y).dualMap a NonAbelianLie2D.e₀ =
          y.val 1 * a NonAbelianLie2D.e₁ ∧
        (rightMul ℚ (NonAbelianLie2D ℚ) y).dualMap a NonAbelianLie2D.e₁ =
          -(y.val 0) * a NonAbelianLie2D.e₁ := by
    simp [lie2d_e₀_mul, lie2d_e₁_mul]
  have hc1 : IsBialgebraCompat1 nonAbelianLie2DSkewComul := fun x y ↦ by
    refine eq_of_dualDistrib_tmul_eq fun a b ↦ ?_
    simp only [map_add, map_sub, map_zero, LinearMap.sub_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe, dualDistrib_comm_right, dualDistrib_rTensor_right,
      dualDistrib_lTensor_right, hpair, NonAbelianLie2D.mul_val_zero, hdual_l, hdual_r]
    ring
  have hc2 : IsBialgebraCompat2 nonAbelianLie2DSkewComul := fun x y ↦ by
    refine eq_of_dualDistrib_tmul_eq fun a b ↦ ?_
    simp only [map_add, map_sub, map_zero, LinearMap.add_apply, LinearMap.sub_apply,
      dualDistrib_comm_right, dualDistrib_rTensor_right, dualDistrib_lTensor_right, hpair,
      NonAbelianLie2D.mul_val_zero, hdual_l, hdual_r]
    ring
  exact ⟨hnsymm, hadm, ⟨inferInstance, hadm.isCoalgebra, hc1, hc2⟩⟩

/-- Off-diagonal comultiplication `Δ(e₀) = e₀ ⊗ₜ e₁`, `Δ(e₁) = 0` on `AdmissibleEx213 ℚ`. -/
@[expose] def admissibleEx213OffDiagComul :
    AdmissibleEx213 ℚ →ₗ[ℚ] AdmissibleEx213 ℚ ⊗[ℚ] AdmissibleEx213 ℚ where
  toFun x := x.val 0 • (AdmissibleEx213.e₀ ⊗ₜ[ℚ] AdmissibleEx213.e₁)
  map_add' x y := by simp [add_smul]
  map_smul' r x := by simp [smul_smul]

/-- Definitional formula for `A3Associative.admissibleEx213OffDiagComul`. -/
theorem admissibleEx213OffDiagComul_def (x : AdmissibleEx213 ℚ) :
    admissibleEx213OffDiagComul x = x.val 0 • (AdmissibleEx213.e₀ ⊗ₜ[ℚ] AdmissibleEx213.e₁) := rfl

@[simp, grind =] theorem admissibleEx213OffDiagComul_apply (x : AdmissibleEx213 ℚ) :
    admissibleEx213OffDiagComul x = x.val 0 • (AdmissibleEx213.e₀ ⊗ₜ[ℚ] AdmissibleEx213.e₁) := rfl

/-- Negative coalgebra witness on `AdmissibleEx213 ℚ`: `admissibleEx213OffDiagComul` fails
`IsCoalgebra` (hence also fails `IsBialgebra`). -/
theorem admissibleEx213_offDiagComul_not_isCoalgebra :
    ¬ IsCoalgebra admissibleEx213OffDiagComul := fun h ↦ by
  have h1 := congrArg (triplePair ex213Coord₀ ex213Coord₁ ex213Coord₁)
    (DFunLike.congr_fun h AdmissibleEx213.e₀)
  simp [ex213Coord₀, ex213Coord₁] at h1

/-- Skew-symmetric comultiplication `Δ(e₀) = e₀ ⊗ₜ e₁ - e₁ ⊗ₜ e₀`, `Δ(e₁) = 0` on
`AdmissibleEx213 ℚ`. -/
@[expose] def admissibleEx213SkewComul :
    AdmissibleEx213 ℚ →ₗ[ℚ] AdmissibleEx213 ℚ ⊗[ℚ] AdmissibleEx213 ℚ where
  toFun x :=
    x.val 0 • (AdmissibleEx213.e₀ ⊗ₜ[ℚ] AdmissibleEx213.e₁ -
      AdmissibleEx213.e₁ ⊗ₜ[ℚ] AdmissibleEx213.e₀)
  map_add' x y := by simp [add_smul]
  map_smul' r x := by simp [smul_smul]

/-- Definitional formula for `A3Associative.admissibleEx213SkewComul`. -/
theorem admissibleEx213SkewComul_def (x : AdmissibleEx213 ℚ) :
    admissibleEx213SkewComul x =
      x.val 0 • (AdmissibleEx213.e₀ ⊗ₜ[ℚ] AdmissibleEx213.e₁ -
        AdmissibleEx213.e₁ ⊗ₜ[ℚ] AdmissibleEx213.e₀) := rfl

@[simp, grind =] theorem admissibleEx213SkewComul_apply (x : AdmissibleEx213 ℚ) :
    admissibleEx213SkewComul x =
      x.val 0 • (AdmissibleEx213.e₀ ⊗ₜ[ℚ] AdmissibleEx213.e₁ -
        AdmissibleEx213.e₁ ⊗ₜ[ℚ] AdmissibleEx213.e₀) := rfl

/-- Negative bialgebra witness on `AdmissibleEx213 ℚ`: `admissibleEx213SkewComul` is an admissible
$A_3$-associative coalgebra yet fails both `IsBialgebraCompat1` and `IsBialgebraCompat2`, hence
fails `IsBialgebra`. -/
theorem admissibleEx213_skewComul_not_isBialgebra :
    IsAdmissibleCoalgebra admissibleEx213SkewComul ∧
      ¬ IsBialgebraCompat1 admissibleEx213SkewComul ∧
      ¬ IsBialgebraCompat2 admissibleEx213SkewComul ∧
      ¬ IsBialgebra admissibleEx213SkewComul := by
  have hadm : IsAdmissibleCoalgebra admissibleEx213SkewComul :=
    isAdmissibleCoalgebra_skew_of_coord admissibleEx213SkewComul (fun x ↦ x.val 0)
      AdmissibleEx213.e₀ AdmissibleEx213.e₁ (fun _ ↦ rfl) rfl rfl
  have hnc1 : ¬ IsBialgebraCompat1 admissibleEx213SkewComul := fun h ↦ by
    have h1 := congrArg (TensorProduct.dualDistrib ℚ _ _ (ex213Coord₀ ⊗ₜ[ℚ] ex213Coord₁))
      (h AdmissibleEx213.e₀ AdmissibleEx213.e₀)
    simp [ex213Coord₀, ex213Coord₁] at h1
    norm_num at h1
  have hnc2 : ¬ IsBialgebraCompat2 admissibleEx213SkewComul := fun h ↦ by
    have h1 := congrArg (TensorProduct.dualDistrib ℚ _ _ (ex213Coord₀ ⊗ₜ[ℚ] ex213Coord₀))
      (h AdmissibleEx213.e₀ AdmissibleEx213.e₀)
    simp [ex213Coord₀] at h1
    norm_num at h1
  exact ⟨hadm, hnc1, hnc2, fun h ↦ hnc1 h.compat1⟩

end Witnesses

end PaperLib.A3Associative
