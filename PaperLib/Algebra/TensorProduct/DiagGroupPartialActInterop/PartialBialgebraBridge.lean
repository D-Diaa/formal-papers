module

public import PaperLib.Algebra.HopfAlgebra.PartialAction.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import TauCeti.RingTheory.Idempotents.Corner.Basic

import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Group.Center
import Mathlib.Algebra.Group.Idempotent
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Ring.Units
import Mathlib.Algebra.WithConv
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.TensorProduct.Defs
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.RingTheory.Coalgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.FinCases

/-!
# Diagonalizable Group Algebras and Partial Bialgebra Action Bridge

This module bridges partial bialgebra actions (`Bialgebra.IsPartialAction`,
`Bialgebra.IsSymmetricPartialAction`, `Bialgebra.IsGlobalAction`) with diagonalizable
group algebras `MonoidAlgebra R G`, the character functor of points
`TauCeti.DiagonalizableGroup`, and central idempotent corners `IsIdempotentElem.Corner`.
All definitions and proofs use only standard Lean axioms.

## Main declarations

- `partialActComp_diagGroupAlgebra_simp`, `isPartialAction_diagGroupAlgebra_iff`,
  `isSymmetricPartialAction_diagGroupAlgebra_iff`, `isGlobalAction_diagGroupAlgebra_iff`:
  contraction formulas and basis characterizations on `MonoidAlgebra R G`.
- `diagGroupPartialActionOfFamily`, `diagGroupGlobalActionOfMulSemiringAction`,
  `baseChangePartialAction`: canonical action constructors and tensor base change `B ⊗[R] A`.
- `restrictToCentralIdempotentCorner`,
  `isSymmetricPartialAction_restrictToCentralIdempotentCorner`,
  `isGlobalAction_restrictToCentralIdempotentCorner_iff`: global-to-partial restriction along
  central idempotents `he : IsIdempotentElem e` (`IsMulCentral e`).
- `point_one_eq_counit`, `trivialAction_diagGroup_eq_point_one`,
  `charPointBaseChangeAlgEquiv`, `charPointAlgEquiv`, `charPointGlobalAction`,
  `charPointPartialAction`, `charPoint_partialAction_idempotent`: character-point winding
  automorphisms and partial actions on central idempotent corners.
- `finiteCyclicDiagGroup_partialAct_witness`: nontrivial rational witness over
  `Multiplicative (ZMod 2)` separating symmetric partial actions on corners from global actions.
-/

public section

open scoped Coalgebra TensorProduct

namespace Algebra.DiagGroupPartialActInterop

section GroupAlgebraContractions

private lemma single_eq_smul_single_one {R G : Type*} [CommSemiring R] (g : G) (r : R) :
    MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : R) := by
  rw [MonoidAlgebra.smul_single', mul_one]

private lemma counit_diagGroup_single {R G : Type*} [CommSemiring R] (g : G) (r : R) :
    Coalgebra.counit (R := R) (MonoidAlgebra.single g r) = r := by
  rw [MonoidAlgebra.counit_single]; rfl

private lemma comul_diagGroup_single {R G : Type*} [CommSemiring R] (g : G) (r : R) :
    Coalgebra.comul (R := R) (MonoidAlgebra.single g r) =
      r • (MonoidAlgebra.single g (1 : R) ⊗ₜ[R] MonoidAlgebra.single g (1 : R)) := by
  rw [single_eq_smul_single_one, map_smul,
    (MonoidAlgebra.isGroupLikeElem_single_one (R := R) g).comul_eq_tmul_self]

/-- Evaluation of `Bialgebra.partialActionTensorEquiv` on a single group-algebra tensor. -/
theorem partialActionTensorEquiv_diagGroup_single {R G A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (α : MonoidAlgebra R G →ₗ[R] A →ₗ[R] A) (g : G) (r : R) (a : A) :
    Bialgebra.partialActionTensorEquiv R (MonoidAlgebra R G) A α
      (MonoidAlgebra.single g r ⊗ₜ[R] a) = r • α (MonoidAlgebra.single g 1) a := by
  rw [Bialgebra.partialActionTensorEquiv_apply_tmul, single_eq_smul_single_one, map_smul,
    LinearMap.smul_apply]

variable {R G A : Type*} [CommSemiring R] [Monoid G] [Semiring A] [Algebra R A]

/-- Contraction `Bialgebra.partialActMul` on the comultiplication of `single g r`. -/
theorem partialActMul_diagGroup_comul_single
    (α : MonoidAlgebra R G →ₗ[R] A →ₗ[R] A) (g : G) (r : R) (a b : A) :
    Bialgebra.partialActMul α (Coalgebra.comul (R := R) (MonoidAlgebra.single g r)) a b =
      r • (α (MonoidAlgebra.single g 1) a * α (MonoidAlgebra.single g 1) b) := by
  rw [comul_diagGroup_single, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    Bialgebra.partialActMul_tmul]

/-- Contraction `Bialgebra.partialActComp` on the comultiplication of `single g r`. -/
theorem partialActComp_diagGroup_comul_single
    (α : MonoidAlgebra R G →ₗ[R] A →ₗ[R] A) (g : G) (r : R)
    (h : MonoidAlgebra R G) (a : A) :
    Bialgebra.partialActComp α (Coalgebra.comul (R := R) (MonoidAlgebra.single g r)) h a =
      r • (α (MonoidAlgebra.single g 1) 1 * α (MonoidAlgebra.single g 1 * h) a) := by
  rw [comul_diagGroup_single, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    Bialgebra.partialActComp_tmul]

/-- Contraction evaluation of `Bialgebra.partialActComp` on `MonoidAlgebra.single` elements. -/
@[grind =]
theorem partialActComp_diagGroupAlgebra_simp
    (α : MonoidAlgebra R G →ₗ[R] A →ₗ[R] A) (g h : G) (a : A) :
    Bialgebra.partialActComp α (Coalgebra.comul (MonoidAlgebra.single g (1 : R)))
      (MonoidAlgebra.single h (1 : R)) a =
      α (MonoidAlgebra.single g 1) 1 * α (MonoidAlgebra.single (g * h) 1) a := by
  rw [partialActComp_diagGroup_comul_single, one_smul, MonoidAlgebra.single_mul_single, one_mul]

/-- Symmetric contraction `Bialgebra.partialActCompSymm` on `comul (single g r)`. -/
theorem partialActCompSymm_diagGroup_comul_single
    (α : MonoidAlgebra R G →ₗ[R] A →ₗ[R] A) (g : G) (r : R)
    (h : MonoidAlgebra R G) (a : A) :
    Bialgebra.partialActCompSymm α (Coalgebra.comul (R := R) (MonoidAlgebra.single g r)) h a =
      r • (α (MonoidAlgebra.single g 1 * h) a * α (MonoidAlgebra.single g 1) 1) := by
  rw [comul_diagGroup_single, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    Bialgebra.partialActCompSymm_tmul]

/-- Contraction evaluation of `Bialgebra.partialActCompSymm` on `MonoidAlgebra.single`
elements. -/
@[grind =]
theorem partialActCompSymm_diagGroupAlgebra_simp
    (α : MonoidAlgebra R G →ₗ[R] A →ₗ[R] A) (g h : G) (a : A) :
    Bialgebra.partialActCompSymm α (Coalgebra.comul (MonoidAlgebra.single g (1 : R)))
      (MonoidAlgebra.single h (1 : R)) a =
      α (MonoidAlgebra.single (g * h) 1) a * α (MonoidAlgebra.single g 1) 1 := by
  rw [partialActCompSymm_diagGroup_comul_single, one_smul, MonoidAlgebra.single_mul_single,
    one_mul]

/-- Combined contraction `Bialgebra.partialActMulComp` on `comul (single g r)`. -/
theorem partialActMulComp_diagGroup_comul_single
    (α : MonoidAlgebra R G →ₗ[R] A →ₗ[R] A) (g : G) (r : R) (a : A)
    (h : MonoidAlgebra R G) (b : A) :
    Bialgebra.partialActMulComp α (Coalgebra.comul (R := R) (MonoidAlgebra.single g r)) a h b =
      r • (α (MonoidAlgebra.single g 1) a * α (MonoidAlgebra.single g 1 * h) b) := by
  rw [comul_diagGroup_single, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, Bialgebra.partialActMulComp_tmul]

/-- Contraction evaluation of `Bialgebra.partialActMulComp` on `MonoidAlgebra.single`
elements. -/
@[grind =]
theorem partialActMulComp_diagGroupAlgebra_simp
    (α : MonoidAlgebra R G →ₗ[R] A →ₗ[R] A) (a : A) (g h : G) (b : A) :
    Bialgebra.partialActMulComp α (Coalgebra.comul (MonoidAlgebra.single g (1 : R))) a
      (MonoidAlgebra.single h (1 : R)) b =
      α (MonoidAlgebra.single g 1) a * α (MonoidAlgebra.single (g * h) 1) b := by
  rw [partialActMulComp_diagGroup_comul_single, one_smul, MonoidAlgebra.single_mul_single,
    one_mul]

/-- Symmetric combined contraction `Bialgebra.partialActMulCompSymm` on `comul (single g r)`. -/
theorem partialActMulCompSymm_diagGroup_comul_single
    (α : MonoidAlgebra R G →ₗ[R] A →ₗ[R] A) (g : G) (r : R)
    (h : MonoidAlgebra R G) (a b : A) :
    Bialgebra.partialActMulCompSymm α
      (Coalgebra.comul (R := R) (MonoidAlgebra.single g r)) h a b =
      r • (α (MonoidAlgebra.single g 1 * h) a * α (MonoidAlgebra.single g 1) b) := by
  rw [comul_diagGroup_single, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, Bialgebra.partialActMulCompSymm_tmul]

/-- Contraction evaluation of `Bialgebra.partialActMulCompSymm` on `MonoidAlgebra.single`
elements. -/
@[grind =]
theorem partialActMulCompSymm_diagGroupAlgebra_simp
    (α : MonoidAlgebra R G →ₗ[R] A →ₗ[R] A) (g h : G) (a b : A) :
    Bialgebra.partialActMulCompSymm α (Coalgebra.comul (MonoidAlgebra.single g (1 : R)))
      (MonoidAlgebra.single h (1 : R)) a b =
      α (MonoidAlgebra.single (g * h) 1) a * α (MonoidAlgebra.single g 1) b := by
  rw [partialActMulCompSymm_diagGroup_comul_single, one_smul, MonoidAlgebra.single_mul_single,
    one_mul]

end GroupAlgebraContractions

section BasisCharacterizations

variable {R G A : Type*} [CommSemiring R] [Monoid G] [Semiring A] [Algebra R A]

private lemma act_mul_single_eq_of_basis (α : MonoidAlgebra R G →ₗ[R] A →ₗ[R] A)
    (hmul : ∀ (g : G) (a b : A), α (MonoidAlgebra.single g 1) (a * b) =
      α (MonoidAlgebra.single g 1) a * α (MonoidAlgebra.single g 1) b)
    (h : MonoidAlgebra R G) (a b : A) :
    α h (a * b) = Bialgebra.partialActMul α (Coalgebra.comul h) a b := by
  induction h using MonoidAlgebra.induction_linear with
  | zero => simp
  | add h₁ h₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single g r =>
    rw [partialActMul_diagGroup_comul_single, single_eq_smul_single_one g r, map_smul,
      LinearMap.smul_apply, hmul]

private lemma act_act_single_eq_of_basis (α : MonoidAlgebra R G →ₗ[R] A →ₗ[R] A)
    (hact : ∀ (g k : G) (a : A),
      α (MonoidAlgebra.single g 1) (α (MonoidAlgebra.single k 1) a) =
        α (MonoidAlgebra.single g 1) 1 * α (MonoidAlgebra.single (g * k) 1) a)
    (h g : MonoidAlgebra R G) (a : A) :
    α h (α g a) = Bialgebra.partialActComp α (Coalgebra.comul h) g a := by
  induction h using MonoidAlgebra.induction_linear with
  | zero => simp
  | add h₁ h₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single x r =>
    rw [partialActComp_diagGroup_comul_single, single_eq_smul_single_one x r, map_smul,
      LinearMap.smul_apply]
    congr 1
    induction g using MonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ ih₁ ih₂ => simp [mul_add, ih₁, ih₂]
    | single y s =>
      rw [single_eq_smul_single_one y s, map_smul, LinearMap.smul_apply, map_smul, mul_smul_comm,
        map_smul, LinearMap.smul_apply, mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul,
        hact x y a]

private lemma act_act_symm_single_eq_of_basis (α : MonoidAlgebra R G →ₗ[R] A →ₗ[R] A)
    (hsymm : ∀ (g k : G) (a : A),
      α (MonoidAlgebra.single g 1) (α (MonoidAlgebra.single k 1) a) =
        α (MonoidAlgebra.single (g * k) 1) a * α (MonoidAlgebra.single g 1) 1)
    (h g : MonoidAlgebra R G) (a : A) :
    α h (α g a) = Bialgebra.partialActCompSymm α (Coalgebra.comul h) g a := by
  induction h using MonoidAlgebra.induction_linear with
  | zero => simp
  | add h₁ h₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single x r =>
    rw [partialActCompSymm_diagGroup_comul_single, single_eq_smul_single_one x r, map_smul,
      LinearMap.smul_apply]
    congr 1
    induction g using MonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ ih₁ ih₂ => simp [mul_add, add_mul, ih₁, ih₂]
    | single y s =>
      rw [single_eq_smul_single_one y s, map_smul, LinearMap.smul_apply, map_smul, mul_smul_comm,
        map_smul, LinearMap.smul_apply, smul_mul_assoc, MonoidAlgebra.single_mul_single, one_mul,
        hsymm x y a]

/-- Basis characterization of `Bialgebra.IsPartialAction` for `MonoidAlgebra R G`. -/
theorem isPartialAction_diagGroupAlgebra_iff (α : MonoidAlgebra R G →ₗ[R] A →ₗ[R] A) :
    Bialgebra.IsPartialAction α ↔
      (∀ a : A, α (MonoidAlgebra.single 1 1) a = a) ∧
      (∀ (g : G) (a b : A), α (MonoidAlgebra.single g 1) (a * b) =
        α (MonoidAlgebra.single g 1) a * α (MonoidAlgebra.single g 1) b) ∧
      (∀ (g h : G) (a : A), α (MonoidAlgebra.single g 1) (α (MonoidAlgebra.single h 1) a) =
        α (MonoidAlgebra.single g 1) 1 * α (MonoidAlgebra.single (g * h) 1) a) := by
  refine ⟨fun hα ↦ ⟨?_, ?_, ?_⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · intro a; rw [← MonoidAlgebra.one_def, hα.one_act]
  · intro g a b; exact (MonoidAlgebra.isGroupLikeElem_single_one (R := R) g).act_mul hα a b
  · intro g h a
    have hact := (MonoidAlgebra.isGroupLikeElem_single_one (R := R) g).act_act
      hα (MonoidAlgebra.single h 1) a
    rwa [MonoidAlgebra.single_mul_single, one_mul] at hact
  · intro a; rw [MonoidAlgebra.one_def]; exact h1 a
  · exact act_mul_single_eq_of_basis α h2
  · exact act_act_single_eq_of_basis α h3

/-- Basis characterization of `Bialgebra.IsSymmetricPartialAction` for `MonoidAlgebra R G`. -/
theorem isSymmetricPartialAction_diagGroupAlgebra_iff
    (α : MonoidAlgebra R G →ₗ[R] A →ₗ[R] A) :
    Bialgebra.IsSymmetricPartialAction α ↔
      (∀ a : A, α (MonoidAlgebra.single 1 1) a = a) ∧
      (∀ (g : G) (a b : A), α (MonoidAlgebra.single g 1) (a * b) =
        α (MonoidAlgebra.single g 1) a * α (MonoidAlgebra.single g 1) b) ∧
      (∀ (g h : G) (a : A), α (MonoidAlgebra.single g 1) (α (MonoidAlgebra.single h 1) a) =
        α (MonoidAlgebra.single g 1) 1 * α (MonoidAlgebra.single (g * h) 1) a) ∧
      (∀ (g h : G) (a : A), α (MonoidAlgebra.single g 1) (α (MonoidAlgebra.single h 1) a) =
        α (MonoidAlgebra.single (g * h) 1) a * α (MonoidAlgebra.single g 1) 1) := by
  rw [Bialgebra.isSymmetricPartialAction_iff, isPartialAction_diagGroupAlgebra_iff]
  refine ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, fun g k a ↦ ?_⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2, h3⟩, act_act_symm_single_eq_of_basis α h4⟩⟩
  simpa using h4 (MonoidAlgebra.single g 1) (MonoidAlgebra.single k 1) a

/-- Basis characterization of `Bialgebra.IsGlobalAction` for `MonoidAlgebra R G`. -/
theorem isGlobalAction_diagGroupAlgebra_iff (α : MonoidAlgebra R G →ₗ[R] A →ₗ[R] A) :
    Bialgebra.IsGlobalAction α ↔
      (∀ a : A, α (MonoidAlgebra.single 1 1) a = a) ∧
      (∀ (g h : G) (a : A), α (MonoidAlgebra.single (g * h) 1) a =
        α (MonoidAlgebra.single g 1) (α (MonoidAlgebra.single h 1) a)) ∧
      (∀ (g : G) (a b : A), α (MonoidAlgebra.single g 1) (a * b) =
        α (MonoidAlgebra.single g 1) a * α (MonoidAlgebra.single g 1) b) ∧
      (∀ g : G, α (MonoidAlgebra.single g 1) 1 = 1) := by
  rw [Bialgebra.isGlobalAction_iff]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨?_, ?_, ?_, ?_⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · intro a; rw [← MonoidAlgebra.one_def, h1]
  · intro g h a
    have hm : MonoidAlgebra.single (g * h) (1 : R) =
        MonoidAlgebra.single g 1 * MonoidAlgebra.single h 1 := by
      rw [MonoidAlgebra.single_mul_single, one_mul]
    rw [hm, h2]
  · intro g a b
    simpa [partialActMul_diagGroup_comul_single] using h3 (MonoidAlgebra.single g 1) a b
  · intro g; have := h4 (MonoidAlgebra.single g 1); rwa [counit_diagGroup_single, one_smul] at this
  · intro a; rw [MonoidAlgebra.one_def]; exact h1 a
  · intro h g a
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add h₁ h₂ ih₁ ih₂ => simp [add_mul, ih₁, ih₂]
    | single x r =>
      rw [single_eq_smul_single_one x r, smul_mul_assoc, map_smul, LinearMap.smul_apply,
        map_smul, LinearMap.smul_apply]
      congr 1
      induction g using MonoidAlgebra.induction_linear with
      | zero => simp
      | add g₁ g₂ ih₁ ih₂ => simp [mul_add, ih₁, ih₂]
      | single y s =>
        rw [single_eq_smul_single_one y s, mul_smul_comm, map_smul, LinearMap.smul_apply,
          MonoidAlgebra.single_mul_single, one_mul, map_smul, LinearMap.smul_apply, map_smul, h2]
  · exact act_mul_single_eq_of_basis α h3
  · intro h
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add h₁ h₂ ih₁ ih₂ => simp [map_add, add_smul, ih₁, ih₂]
    | single g r =>
      rw [counit_diagGroup_single, single_eq_smul_single_one g r, map_smul, LinearMap.smul_apply,
        h4]

/-- A partial action of `MonoidAlgebra R G` on `A` is global iff every `single g 1` fixes `1`. -/
theorem isGlobalAction_diagGroupAlgebra_iff_act_one_eq_one
    (α : MonoidAlgebra R G →ₗ[R] A →ₗ[R] A) :
    Bialgebra.IsGlobalAction α ↔
      Bialgebra.IsPartialAction α ∧ ∀ g : G, α (MonoidAlgebra.single g 1) 1 = 1 := by
  rw [Bialgebra.isGlobalAction_iff_isPartialAction_and_act_one]
  refine ⟨fun ⟨hα, h1⟩ ↦ ⟨hα, fun g ↦ ?_⟩, fun ⟨hα, h1⟩ ↦ ⟨hα, fun h ↦ ?_⟩⟩
  · have hg := h1 (MonoidAlgebra.single g 1); rwa [counit_diagGroup_single, one_smul] at hg
  · induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add h₁ h₂ ih₁ ih₂ => simp [map_add, add_smul, ih₁, ih₂]
    | single g r =>
      rw [counit_diagGroup_single, single_eq_smul_single_one g r, map_smul, LinearMap.smul_apply,
        h1]

end BasisCharacterizations

section FamilyAndMulSemiringConstructors

variable {R G A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Extend `φ : G → A →ₗ[R] A` linearly to `MonoidAlgebra R G →ₗ[R] A →ₗ[R] A`. -/
noncomputable def diagGroupPartialActionOfFamily (φ : G → A →ₗ[R] A) :
    MonoidAlgebra R G →ₗ[R] A →ₗ[R] A :=
  (Finsupp.llift (A →ₗ[R] A) R R G φ).comp (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- Definitional unfolding of `diagGroupPartialActionOfFamily`. -/
theorem diagGroupPartialActionOfFamily_def (φ : G → A →ₗ[R] A) :
    diagGroupPartialActionOfFamily φ =
      (Finsupp.llift (A →ₗ[R] A) R R G φ).comp (MonoidAlgebra.coeffLinearEquiv R).toLinearMap :=
  (rfl)

/-- Evaluation of `diagGroupPartialActionOfFamily` on `MonoidAlgebra.single g r`. -/
@[simp, grind =]
theorem diagGroupPartialActionOfFamily_single (φ : G → A →ₗ[R] A) (g : G) (r : R) :
    diagGroupPartialActionOfFamily φ (MonoidAlgebra.single g r) = r • φ g := by
  change Finsupp.llift (A →ₗ[R] A) R R G φ (MonoidAlgebra.single g r).coeff = r • φ g
  rw [MonoidAlgebra.coeff_single, Finsupp.llift_apply, Finsupp.lift_apply,
    Finsupp.sum_single_index (zero_smul R (φ g))]

/-- Pointwise evaluation of `diagGroupPartialActionOfFamily` on `single g r` and `a : A`. -/
theorem diagGroupPartialActionOfFamily_single_apply (φ : G → A →ₗ[R] A)
    (g : G) (r : R) (a : A) :
    diagGroupPartialActionOfFamily φ (MonoidAlgebra.single g r) a = r • φ g a := by
  rw [diagGroupPartialActionOfFamily_single, LinearMap.smul_apply]

section MonoidFamily

variable [Monoid G]

/-- Characterization of when `diagGroupPartialActionOfFamily φ` is a partial action. -/
theorem isPartialAction_diagGroupPartialActionOfFamily_iff (φ : G → A →ₗ[R] A) :
    Bialgebra.IsPartialAction (diagGroupPartialActionOfFamily φ) ↔
      (∀ a : A, φ 1 a = a) ∧ (∀ (g : G) (a b : A), φ g (a * b) = φ g a * φ g b) ∧
      (∀ (g h : G) (a : A), φ g (φ h a) = φ g 1 * φ (g * h) a) := by
  rw [isPartialAction_diagGroupAlgebra_iff]; simp [diagGroupPartialActionOfFamily_single]

/-- Characterization of when `diagGroupPartialActionOfFamily φ` is a symmetric partial action. -/
theorem isSymmetricPartialAction_diagGroupPartialActionOfFamily_iff (φ : G → A →ₗ[R] A) :
    Bialgebra.IsSymmetricPartialAction (diagGroupPartialActionOfFamily φ) ↔
      (∀ a : A, φ 1 a = a) ∧ (∀ (g : G) (a b : A), φ g (a * b) = φ g a * φ g b) ∧
      (∀ (g h : G) (a : A), φ g (φ h a) = φ g 1 * φ (g * h) a) ∧
      (∀ (g h : G) (a : A), φ g (φ h a) = φ (g * h) a * φ g 1) := by
  rw [isSymmetricPartialAction_diagGroupAlgebra_iff]
  simp [diagGroupPartialActionOfFamily_single]

/-- Characterization of when `diagGroupPartialActionOfFamily φ` is a global action. -/
theorem isGlobalAction_diagGroupPartialActionOfFamily_iff (φ : G → A →ₗ[R] A) :
    Bialgebra.IsGlobalAction (diagGroupPartialActionOfFamily φ) ↔
      (∀ a : A, φ 1 a = a) ∧ (∀ (g h : G) (a : A), φ (g * h) a = φ g (φ h a)) ∧
      (∀ (g : G) (a b : A), φ g (a * b) = φ g a * φ g b) ∧ (∀ g : G, φ g 1 = 1) := by
  rw [isGlobalAction_diagGroupAlgebra_iff]; simp [diagGroupPartialActionOfFamily_single]

variable (R G A) in
/-- Global `MonoidAlgebra R G`-action on `A` induced by `[MulSemiringAction G A]`. -/
noncomputable def diagGroupGlobalActionOfMulSemiringAction
    [MulSemiringAction G A] [SMulCommClass G R A] :
    MonoidAlgebra R G →ₗ[R] A →ₗ[R] A :=
  diagGroupPartialActionOfFamily (fun g ↦ (MulSemiringAction.toAlgHom R A g).toLinearMap)

variable (R G A) in
/-- Definitional unfolding of `diagGroupGlobalActionOfMulSemiringAction`. -/
theorem diagGroupGlobalActionOfMulSemiringAction_def
    [MulSemiringAction G A] [SMulCommClass G R A] :
    diagGroupGlobalActionOfMulSemiringAction R G A =
      diagGroupPartialActionOfFamily (fun g ↦ (MulSemiringAction.toAlgHom R A g).toLinearMap) :=
  (rfl)

/-- Evaluation of `diagGroupGlobalActionOfMulSemiringAction` on `MonoidAlgebra.single g r`. -/
@[simp]
theorem diagGroupGlobalActionOfMulSemiringAction_single
    [MulSemiringAction G A] [SMulCommClass G R A] (g : G) (r : R) (a : A) :
    diagGroupGlobalActionOfMulSemiringAction R G A (MonoidAlgebra.single g r) a =
      r • (g • a) := by
  rw [diagGroupGlobalActionOfMulSemiringAction_def, diagGroupPartialActionOfFamily_single_apply]
  rfl

/-- `diagGroupGlobalActionOfMulSemiringAction` is a global `MonoidAlgebra R G`-action. -/
theorem isGlobalAction_diagGroupGlobalActionOfMulSemiringAction
    [MulSemiringAction G A] [SMulCommClass G R A] :
    Bialgebra.IsGlobalAction (diagGroupGlobalActionOfMulSemiringAction R G A) := by
  rw [diagGroupGlobalActionOfMulSemiringAction_def,
    isGlobalAction_diagGroupPartialActionOfFamily_iff]
  exact ⟨fun a ↦ one_smul G a, fun g h a ↦ mul_smul g h a, fun g a b ↦ smul_mul' g a b,
    fun g ↦ smul_one g⟩

end MonoidFamily

end FamilyAndMulSemiringConstructors

section TensorBaseChange

variable {R H A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring A] [Algebra R A]

/-- Lift `α : H →ₗ[R] A →ₗ[R] A` along scalar extension `B` to `B ⊗[R] A`. -/
noncomputable def baseChangePartialAction (B : Type*) [Semiring B] [Algebra R B]
    (α : H →ₗ[R] A →ₗ[R] A) : H →ₗ[R] (B ⊗[R] A) →ₗ[R] (B ⊗[R] A) :=
  (LinearMap.lTensorHom (R := R) (M := B) (N := A) (P := A)).comp α

/-- Definitional unfolding of `baseChangePartialAction`. -/
theorem baseChangePartialAction_def (B : Type*) [Semiring B] [Algebra R B]
    (α : H →ₗ[R] A →ₗ[R] A) :
    baseChangePartialAction B α =
      (LinearMap.lTensorHom (R := R) (M := B) (N := A) (P := A)).comp α :=
  (rfl)

/-- Evaluation of `baseChangePartialAction` on a pure tensor `b ⊗ₜ[R] a`. -/
@[simp, grind =]
theorem baseChangePartialAction_tmul (B : Type*) [Semiring B] [Algebra R B]
    (α : H →ₗ[R] A →ₗ[R] A) (h : H) (b : B) (a : A) :
    baseChangePartialAction B α h (b ⊗ₜ[R] a) = b ⊗ₜ[R] α h a := by
  change (α h).lTensor B (b ⊗ₜ[R] a) = b ⊗ₜ[R] α h a; rw [LinearMap.lTensor_tmul]

/-- Evaluation of `baseChangePartialAction` on the identity `1 : B ⊗[R] A`. -/
theorem baseChangePartialAction_one (B : Type*) [Semiring B] [Algebra R B]
    (α : H →ₗ[R] A →ₗ[R] A) (h : H) :
    baseChangePartialAction B α h (1 : B ⊗[R] A) = (1 : B) ⊗ₜ[R] α h 1 := by
  rw [Algebra.TensorProduct.one_def, baseChangePartialAction_tmul]

private lemma partialActMul_baseChange_tmul (B : Type*) [Semiring B] [Algebra R B]
    (α : H →ₗ[R] A →ₗ[R] A) (z : H ⊗[R] H) (b₁ b₂ : B) (a₁ a₂ : A) :
    Bialgebra.partialActMul (baseChangePartialAction B α) z (b₁ ⊗ₜ[R] a₁) (b₂ ⊗ₜ[R] a₂) =
      (b₁ * b₂) ⊗ₜ[R] Bialgebra.partialActMul α z a₁ a₂ := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul h₁ h₂ => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add, LinearMap.add_apply, _root_.TensorProduct.tmul_add, hz₁, hz₂]

private lemma partialActComp_baseChange_tmul (B : Type*) [Semiring B] [Algebra R B]
    (α : H →ₗ[R] A →ₗ[R] A) (z : H ⊗[R] H) (g : H) (b : B) (a : A) :
    Bialgebra.partialActComp (baseChangePartialAction B α) z g (b ⊗ₜ[R] a) =
      b ⊗ₜ[R] Bialgebra.partialActComp α z g a := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul h₁ h₂ => simp [baseChangePartialAction_one, Algebra.TensorProduct.tmul_mul_tmul]
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add, LinearMap.add_apply, _root_.TensorProduct.tmul_add, hz₁, hz₂]

private lemma partialActCompSymm_baseChange_tmul (B : Type*) [Semiring B] [Algebra R B]
    (α : H →ₗ[R] A →ₗ[R] A) (z : H ⊗[R] H) (g : H) (b : B) (a : A) :
    Bialgebra.partialActCompSymm (baseChangePartialAction B α) z g (b ⊗ₜ[R] a) =
      b ⊗ₜ[R] Bialgebra.partialActCompSymm α z g a := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul h₁ h₂ => simp [baseChangePartialAction_one, Algebra.TensorProduct.tmul_mul_tmul]
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add, LinearMap.add_apply, _root_.TensorProduct.tmul_add, hz₁, hz₂]

/-- Base change along `B` preserves `Bialgebra.IsPartialAction`. -/
theorem isPartialAction_baseChangePartialAction (B : Type*) [Semiring B] [Algebra R B]
    {α : H →ₗ[R] A →ₗ[R] A} (hα : Bialgebra.IsPartialAction α) :
    Bialgebra.IsPartialAction (baseChangePartialAction B α) where
  one_act x := by
    induction x using _root_.TensorProduct.inductionOn with
    | tmul b a => rw [baseChangePartialAction_tmul, hα.one_act]
    | add x y hx hy => simp [hx, hy]
  act_mul h x y := by
    induction x using _root_.TensorProduct.inductionOn with
    | tmul b₁ a₁ =>
      induction y using _root_.TensorProduct.inductionOn with
      | tmul b₂ a₂ =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, baseChangePartialAction_tmul, hα.act_mul,
          partialActMul_baseChange_tmul]
      | add y₁ y₂ hy₁ hy₂ => simp [mul_add, hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ => simp [add_mul, hx₁, hx₂]
  act_act h g x := by
    induction x using _root_.TensorProduct.inductionOn with
    | tmul b a =>
      rw [baseChangePartialAction_tmul, baseChangePartialAction_tmul, hα.act_act,
        partialActComp_baseChange_tmul]
    | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]

/-- Base change along `B` preserves `Bialgebra.IsSymmetricPartialAction`. -/
theorem isSymmetricPartialAction_baseChangePartialAction (B : Type*) [Semiring B] [Algebra R B]
    {α : H →ₗ[R] A →ₗ[R] A} (hα : Bialgebra.IsSymmetricPartialAction α) :
    Bialgebra.IsSymmetricPartialAction (baseChangePartialAction B α) where
  __ := isPartialAction_baseChangePartialAction B hα.toIsPartialAction
  act_act_symm h g x := by
    induction x using _root_.TensorProduct.inductionOn with
    | tmul b a =>
      rw [baseChangePartialAction_tmul, baseChangePartialAction_tmul, hα.act_act_symm,
        partialActCompSymm_baseChange_tmul]
    | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]

/-- Base change along `B` preserves `Bialgebra.IsGlobalAction`. -/
theorem isGlobalAction_baseChangePartialAction (B : Type*) [Semiring B] [Algebra R B]
    {α : H →ₗ[R] A →ₗ[R] A} (hα : Bialgebra.IsGlobalAction α) :
    Bialgebra.IsGlobalAction (baseChangePartialAction B α) where
  one_act := (isPartialAction_baseChangePartialAction B
    hα.isSymmetricPartialAction.toIsPartialAction).one_act
  mul_act h g x := by
    induction x using _root_.TensorProduct.inductionOn with
    | tmul b a => simp [hα.mul_act]
    | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]
  act_mul := (isPartialAction_baseChangePartialAction B
    hα.isSymmetricPartialAction.toIsPartialAction).act_mul
  act_one h := by
    rw [baseChangePartialAction_one, hα.act_one, _root_.TensorProduct.tmul_smul,
      ← Algebra.TensorProduct.one_def]

/-- Evaluation of `baseChangePartialAction` for `MonoidAlgebra R G` on `single g r`. -/
theorem baseChangePartialAction_diagGroup_single {G : Type*} [Monoid G]
    (B : Type*) [Semiring B] [Algebra R B]
    (α : MonoidAlgebra R G →ₗ[R] A →ₗ[R] A) (g : G) (r : R) (b : B) (a : A) :
    baseChangePartialAction B α (MonoidAlgebra.single g r) (b ⊗ₜ[R] a) =
      r • (b ⊗ₜ[R] α (MonoidAlgebra.single g 1) a) := by
  rw [single_eq_smul_single_one g r, map_smul, LinearMap.smul_apply,
    baseChangePartialAction_tmul]

end TensorBaseChange

section CentralIdempotentCornerRestriction

variable {R H A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring A] [Algebra R A]

/-- Inclusion of the corner `he.Corner` into `A` as an `R`-linear map. -/
@[expose]
def cornerValLinearMap {e : A} (he : IsIdempotentElem e) : he.Corner →ₗ[R] A where
  toFun b := b.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `cornerValLinearMap`. -/
@[simp]
theorem cornerValLinearMap_apply {e : A} (he : IsIdempotentElem e) (b : he.Corner) :
    cornerValLinearMap (R := R) he b = b.1 :=
  rfl

/-- Compression `he.compress : A → he.Corner` as an `R`-linear map. -/
@[expose]
def cornerCompressLinearMap {e : A} (he : IsIdempotentElem e) : A →ₗ[R] he.Corner where
  toFun := he.compress
  map_add' := he.compress_add
  map_smul' r x := he.compress_smul r x

/-- Evaluation of `cornerCompressLinearMap`. -/
@[simp]
theorem cornerCompressLinearMap_apply {e : A} (he : IsIdempotentElem e) (x : A) :
    cornerCompressLinearMap (R := R) he x = he.compress x :=
  rfl

/-- Restrict `β : H →ₗ[R] A →ₗ[R] A` to `he.Corner` via `b ↦ he.compress (β h b.1)`. -/
def restrictToCentralIdempotentCorner (β : H →ₗ[R] A →ₗ[R] A)
    {e : A} (he : IsIdempotentElem e) : H →ₗ[R] he.Corner →ₗ[R] he.Corner where
  toFun h :=
    (cornerCompressLinearMap (R := R) he).comp ((β h).comp (cornerValLinearMap (R := R) he))
  map_add' h₁ h₂ := by ext b; simp [cornerCompressLinearMap, cornerValLinearMap]
  map_smul' r h := by ext b; simp [cornerCompressLinearMap, cornerValLinearMap]

/-- Definitional unfolding of `restrictToCentralIdempotentCorner`. -/
theorem restrictToCentralIdempotentCorner_def (β : H →ₗ[R] A →ₗ[R] A)
    {e : A} (he : IsIdempotentElem e) (h : H) :
    restrictToCentralIdempotentCorner β he h =
      (cornerCompressLinearMap (R := R) he).comp
        ((β h).comp (cornerValLinearMap (R := R) he)) :=
  (rfl)

/-- Evaluation of `restrictToCentralIdempotentCorner`. -/
@[simp, grind =]
theorem restrictToCentralIdempotentCorner_apply (β : H →ₗ[R] A →ₗ[R] A)
    {e : A} (he : IsIdempotentElem e) (h : H) (b : he.Corner) :
    restrictToCentralIdempotentCorner β he h b = he.compress (β h b.1) :=
  (rfl)

/-- Underlying value in `A` of `restrictToCentralIdempotentCorner β he h b`. -/
theorem val_restrictToCentralIdempotentCorner_apply (β : H →ₗ[R] A →ₗ[R] A)
    {e : A} (he : IsIdempotentElem e) (h : H) (b : he.Corner) :
    (restrictToCentralIdempotentCorner β he h b).1 = e * β h b.1 * e := by
  rw [restrictToCentralIdempotentCorner_apply, he.val_compress]

private lemma compress_mul_compress_of_central {e : A} (he : IsIdempotentElem e)
    (hcent : IsMulCentral e) (x y : A) :
    (e * x * e) * (e * y * e) = e * (x * y) * e := by
  calc
    (e * x * e) * (e * y * e) = e * (x * (e * e)) * y * e := by simp only [mul_assoc]
    _ = e * (x * e) * y * e := by rw [he.eq]
    _ = e * (e * x) * y * e := by rw [(hcent.comm x).eq]
    _ = (e * e) * x * y * e := by simp only [mul_assoc]
    _ = e * (x * y) * e := by rw [he.eq]; simp only [mul_assoc]

private lemma partialActMul_restrictToCorner {β : H →ₗ[R] A →ₗ[R] A}
    {e : A} (he : IsIdempotentElem e) (hcent : IsMulCentral e)
    (z : H ⊗[R] H) (b c : he.Corner) :
    Bialgebra.partialActMul (restrictToCentralIdempotentCorner β he) z b c =
      he.compress (Bialgebra.partialActMul β z b.1 c.1) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul h₁ h₂ =>
    apply Subtype.ext
    simp only [Bialgebra.partialActMul_tmul, IsIdempotentElem.Corner.val_mul,
      val_restrictToCentralIdempotentCorner_apply, IsIdempotentElem.val_compress]
    exact compress_mul_compress_of_central he hcent (β h₁ b.1) (β h₂ c.1)
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add, LinearMap.add_apply, he.compress_add, hz₁, hz₂]

private lemma partialActComp_restrictToCorner {β : H →ₗ[R] A →ₗ[R] A}
    (hβ : Bialgebra.IsGlobalAction β) {e : A} (he : IsIdempotentElem e)
    (hcent : IsMulCentral e) (z : H ⊗[R] H) (g : H) (b : he.Corner) :
    Bialgebra.partialActComp (restrictToCentralIdempotentCorner β he) z g b =
      he.compress (Bialgebra.partialActMul β z e (β g b.1)) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul h₁ h₂ =>
    apply Subtype.ext
    simp only [Bialgebra.partialActComp_tmul, IsIdempotentElem.Corner.val_mul,
      val_restrictToCentralIdempotentCorner_apply, IsIdempotentElem.Corner.val_one,
      Bialgebra.partialActMul_tmul, IsIdempotentElem.val_compress, hβ.mul_act]
    exact compress_mul_compress_of_central he hcent (β h₁ e) (β h₂ (β g b.1))
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add, LinearMap.add_apply, he.compress_add, hz₁, hz₂]

private lemma partialActCompSymm_restrictToCorner {β : H →ₗ[R] A →ₗ[R] A}
    (hβ : Bialgebra.IsGlobalAction β) {e : A} (he : IsIdempotentElem e)
    (hcent : IsMulCentral e) (z : H ⊗[R] H) (g : H) (b : he.Corner) :
    Bialgebra.partialActCompSymm (restrictToCentralIdempotentCorner β he) z g b =
      he.compress (Bialgebra.partialActMul β z (β g b.1) e) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul h₁ h₂ =>
    apply Subtype.ext
    simp only [Bialgebra.partialActCompSymm_tmul, IsIdempotentElem.Corner.val_mul,
      val_restrictToCentralIdempotentCorner_apply, IsIdempotentElem.Corner.val_one,
      Bialgebra.partialActMul_tmul, IsIdempotentElem.val_compress, hβ.mul_act]
    exact compress_mul_compress_of_central he hcent (β h₁ (β g b.1)) (β h₂ e)
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add, LinearMap.add_apply, he.compress_add, hz₁, hz₂]

private lemma mul_central_idem_left {e : A} (he : IsIdempotentElem e)
    (hcent : IsMulCentral e) (x : A) : e * x * e = e * x := by
  rw [mul_assoc, ← (hcent.comm x).eq, ← mul_assoc, he.eq]

private lemma mul_central_idem_right {e : A} (he : IsIdempotentElem e)
    (hcent : IsMulCentral e) (x : A) : e * x * e = x * e := by
  rw [(hcent.comm x).eq, mul_assoc, he.eq]

/-- Restricting a global `H`-action on `A` along a central idempotent `e` gives a symmetric
partial `H`-action on `he.Corner`. -/
theorem isSymmetricPartialAction_restrictToCentralIdempotentCorner
    {β : H →ₗ[R] A →ₗ[R] A} (hβ : Bialgebra.IsGlobalAction β)
    {e : A} (he : IsIdempotentElem e) (hcent : IsMulCentral e) :
    Bialgebra.IsSymmetricPartialAction (restrictToCentralIdempotentCorner β he) where
  one_act b := by rw [restrictToCentralIdempotentCorner_apply, hβ.one_act, he.compress_val]
  act_mul h b c := by
    rw [restrictToCentralIdempotentCorner_apply, IsIdempotentElem.Corner.val_mul, hβ.act_mul,
      partialActMul_restrictToCorner he hcent]
  act_act h g b := by
    rw [restrictToCentralIdempotentCorner_apply, val_restrictToCentralIdempotentCorner_apply,
      mul_central_idem_left he hcent, hβ.act_mul, partialActComp_restrictToCorner hβ he hcent]
  act_act_symm h g b := by
    rw [restrictToCentralIdempotentCorner_apply, val_restrictToCentralIdempotentCorner_apply,
      mul_central_idem_right he hcent, hβ.act_mul,
      partialActCompSymm_restrictToCorner hβ he hcent]

/-- Restricting a global action along a central idempotent gives a partial action on `he.Corner`. -/
theorem isPartialAction_restrictToCentralIdempotentCorner
    {β : H →ₗ[R] A →ₗ[R] A} (hβ : Bialgebra.IsGlobalAction β)
    {e : A} (he : IsIdempotentElem e) (hcent : IsMulCentral e) :
    Bialgebra.IsPartialAction (restrictToCentralIdempotentCorner β he) :=
  (isSymmetricPartialAction_restrictToCentralIdempotentCorner hβ he hcent).toIsPartialAction

/-- A central-idempotent corner restriction of a global action is global iff
`he.compress (β h e) = ε(h) • 1` for all `h : H`. -/
theorem isGlobalAction_restrictToCentralIdempotentCorner_iff
    {β : H →ₗ[R] A →ₗ[R] A} (hβ : Bialgebra.IsGlobalAction β)
    {e : A} (he : IsIdempotentElem e) (hcent : IsMulCentral e) :
    Bialgebra.IsGlobalAction (restrictToCentralIdempotentCorner β he) ↔
      ∀ h : H, he.compress (β h e) = Coalgebra.counit (R := R) h • (1 : he.Corner) := by
  rw [Bialgebra.isGlobalAction_iff_isPartialAction_and_act_one]
  refine ⟨fun ⟨_, h1⟩ h ↦ ?_, fun h1 ↦ ⟨isPartialAction_restrictToCentralIdempotentCorner
    hβ he hcent, fun h ↦ ?_⟩⟩
  · simpa [restrictToCentralIdempotentCorner_apply] using h1 h
  · simpa [restrictToCentralIdempotentCorner_apply] using h1 h

/-- For `MonoidAlgebra R G`, the central-idempotent corner restriction of a global action is
global iff `e * β (single g 1) e = e` for all `g : G`. -/
theorem isGlobalAction_restrictToCentralIdempotentCorner_diagGroup_iff
    {G : Type*} [Monoid G] {β : MonoidAlgebra R G →ₗ[R] A →ₗ[R] A}
    (hβ : Bialgebra.IsGlobalAction β) {e : A} (he : IsIdempotentElem e)
    (hcent : IsMulCentral e) :
    Bialgebra.IsGlobalAction (restrictToCentralIdempotentCorner β he) ↔
      ∀ g : G, e * β (MonoidAlgebra.single g 1) e = e := by
  rw [isGlobalAction_diagGroupAlgebra_iff_act_one_eq_one]
  refine ⟨fun ⟨_, h1⟩ g ↦ ?_, fun h1 ↦ ⟨isPartialAction_restrictToCentralIdempotentCorner
    hβ he hcent, fun g ↦ ?_⟩⟩
  · have hg := congrArg Subtype.val (h1 g)
    rw [val_restrictToCentralIdempotentCorner_apply, IsIdempotentElem.Corner.val_one] at hg
    rwa [mul_central_idem_left he hcent] at hg
  · apply Subtype.ext
    rw [val_restrictToCentralIdempotentCorner_apply, IsIdempotentElem.Corner.val_one,
      mul_central_idem_left he hcent]
    exact h1 g

/-- Under a partial action of `MonoidAlgebra R G`, `α (single g 1) 1` is idempotent. -/
theorem act_single_one_isIdempotentElem {G : Type*} [Monoid G]
    {α : MonoidAlgebra R G →ₗ[R] A →ₗ[R] A} (hα : Bialgebra.IsPartialAction α) (g : G) :
    IsIdempotentElem (α (MonoidAlgebra.single g (1 : R)) 1) :=
  hα.isIdempotentElem_act_one (MonoidAlgebra.isGroupLikeElem_single_one g)

/-- Under a symmetric partial action of `MonoidAlgebra R G`, `α (single g 1) 1` is central. -/
theorem act_single_one_isMulCentral_of_symmetric {G : Type*} [Group G]
    {α : MonoidAlgebra R G →ₗ[R] A →ₗ[R] A} (hα : Bialgebra.IsSymmetricPartialAction α)
    (g : G) :
    IsMulCentral (α (MonoidAlgebra.single g (1 : R)) 1) :=
  ⟨fun a ↦ hα.act_one_mul_eq_mul_act_one_hopf (MonoidAlgebra.isGroupLikeElem_single_one g) a,
    fun _ _ ↦ (mul_assoc _ _ _).symm, fun _ _ ↦ mul_assoc _ _ _⟩

end CentralIdempotentCornerRestriction

section CharacterPointsAndWinding

open TauCeti.DiagonalizableGroup

variable {R G : Type*} [CommSemiring R] [CommGroup G]

/-- The point `TauCeti.DiagonalizableGroup.point 1` equals `Coalgebra.counit`. -/
@[scoped simp]
theorem point_one_eq_counit (x : MonoidAlgebra R G) :
    point (R := R) (A := R) (G := G) 1 x = Coalgebra.counit (R := R) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single g r =>
    rw [point_single, MonoidHom.one_apply, Units.val_one, smul_eq_mul, mul_one,
      counit_diagGroup_single]

/-- As an `R`-linear map, `TauCeti.DiagonalizableGroup.point 1` equals `Coalgebra.counit`. -/
theorem point_one_toLinearMap_eq_counit :
    (point (R := R) (A := R) (G := G) 1).toLinearMap =
      Coalgebra.counit (R := R) (A := MonoidAlgebra R G) :=
  LinearMap.ext point_one_eq_counit

/-- `Bialgebra.trivialAction` on `MonoidAlgebra R G` acts via `point 1`. -/
theorem trivialAction_diagGroup_eq_point_one {A : Type*} [Semiring A] [Algebra R A]
    (h : MonoidAlgebra R G) (a : A) :
    Bialgebra.trivialAction R (MonoidAlgebra R G) A h a =
      point (R := R) (A := R) (G := G) 1 h • a := by
  rw [Bialgebra.trivialAction_apply, point_one_eq_counit]

section BaseChangeWinding

variable {B : Type*} [CommSemiring B] [Algebra R B]

private noncomputable def charPointBaseChangeShiftHom (f : MonoidAlgebra R G →ₐ[R] B) :
    G →* B ⊗[R] MonoidAlgebra R G where
  toFun g := (charOfPoint f g : B) ⊗ₜ[R] MonoidAlgebra.single g 1
  map_one' := by rw [map_one, Units.val_one, ← MonoidAlgebra.one_def,
    ← Algebra.TensorProduct.one_def]
  map_mul' g h := by
    simp only [map_mul, Units.val_mul, Algebra.TensorProduct.tmul_mul_tmul,
      MonoidAlgebra.single_mul_single, one_mul]

/-- Character-shift `B`-algebra endomorphism of `B ⊗[R] MonoidAlgebra R G` induced by `f`. -/
noncomputable def charPointBaseChangeAlgHom (f : MonoidAlgebra R G →ₐ[R] B) :
    B ⊗[R] MonoidAlgebra R G →ₐ[B] B ⊗[R] MonoidAlgebra R G where
  __ := Algebra.TensorProduct.lift (S := R)
    (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] MonoidAlgebra R G)
    (MonoidAlgebra.lift R (B ⊗[R] MonoidAlgebra R G) G (charPointBaseChangeShiftHom f))
    (fun _ _ ↦ Commute.all _ _)
  commutes' b := by
    change Algebra.TensorProduct.lift (S := R)
      (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] MonoidAlgebra R G)
      (MonoidAlgebra.lift R (B ⊗[R] MonoidAlgebra R G) G (charPointBaseChangeShiftHom f))
      (fun _ _ ↦ Commute.all _ _) (algebraMap B (B ⊗[R] MonoidAlgebra R G) b) = _
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl

private lemma charPointBaseChangeAlgHom_tmul_single (f : MonoidAlgebra R G →ₐ[R] B)
    (b : B) (g : G) (r : R) :
    charPointBaseChangeAlgHom f (b ⊗ₜ[R] MonoidAlgebra.single g r) =
      (charOfPoint f g : B) • (b ⊗ₜ[R] MonoidAlgebra.single g r) := by
  change Algebra.TensorProduct.lift (S := R)
      (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] MonoidAlgebra R G)
      (MonoidAlgebra.lift R (B ⊗[R] MonoidAlgebra R G) G (charPointBaseChangeShiftHom f))
      (fun _ _ ↦ Commute.all _ _) (b ⊗ₜ[R] MonoidAlgebra.single g r) = _
  rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.includeLeft_apply,
    MonoidAlgebra.lift_single]
  change (b ⊗ₜ[R] (1 : MonoidAlgebra R G)) *
      (r • ((charOfPoint f g : B) ⊗ₜ[R] MonoidAlgebra.single g 1)) = _
  rw [mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm b,
    ← _root_.TensorProduct.tmul_smul, MonoidAlgebra.smul_single', mul_one, ← smul_eq_mul,
    ← _root_.TensorProduct.smul_tmul']

private lemma charPointBaseChangeAlgHom_convMul
    (f₁ f₂ : WithConv (MonoidAlgebra R G →ₐ[R] B)) :
    charPointBaseChangeAlgHom ((f₁ * f₂).ofConv) =
      (charPointBaseChangeAlgHom f₁.ofConv).comp (charPointBaseChangeAlgHom f₂.ofConv) := by
  apply AlgHom.ext; intro z
  induction z using _root_.TensorProduct.inductionOn with
  | tmul b x =>
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x₁ x₂ ih₁ ih₂ => simp [_root_.TensorProduct.tmul_add, ih₁, ih₂]
    | single g r =>
      simp only [AlgHom.comp_apply, charPointBaseChangeAlgHom_tmul_single, map_smul,
        charOfPoint_convMul, MonoidHom.mul_apply, Units.val_mul]
      rw [smul_smul, mul_comm (charOfPoint f₁.ofConv g : B)]
  | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]

private lemma charPointBaseChangeAlgHom_one :
    charPointBaseChangeAlgHom ((1 : WithConv (MonoidAlgebra R G →ₐ[R] B)).ofConv) =
      AlgHom.id B (B ⊗[R] MonoidAlgebra R G) := by
  apply AlgHom.ext; intro z
  induction z using _root_.TensorProduct.inductionOn with
  | tmul b x =>
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x₁ x₂ ih₁ ih₂ => simp [_root_.TensorProduct.tmul_add, ih₁, ih₂]
    | single g r =>
      rw [charPointBaseChangeAlgHom_tmul_single, AlgHom.id_apply]
      have h1 : (charOfPoint ((1 : WithConv (MonoidAlgebra R G →ₐ[R] B)).ofConv) g : B) = 1 := by
        rw [charOfPoint_apply_coe]
        change (1 : WithConv (MonoidAlgebra R G →ₐ[R] B)) (MonoidAlgebra.single g 1) = 1; simp
      rw [h1, one_smul]
  | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]

/-- The `B`-algebra automorphism of `B ⊗[R] MonoidAlgebra R G` acting on `single g 1` via
scalar multiplication by `charOfPoint f g : B`. -/
noncomputable def charPointBaseChangeAlgEquiv (f : MonoidAlgebra R G →ₐ[R] B) :
    B ⊗[R] MonoidAlgebra R G ≃ₐ[B] B ⊗[R] MonoidAlgebra R G where
  __ := charPointBaseChangeAlgHom f
  invFun := charPointBaseChangeAlgHom ((WithConv.toConv f)⁻¹).ofConv
  left_inv z := by
    change ((charPointBaseChangeAlgHom ((WithConv.toConv f)⁻¹).ofConv).comp
      (charPointBaseChangeAlgHom f)) z = z
    rw [← charPointBaseChangeAlgHom_convMul, inv_mul_cancel, charPointBaseChangeAlgHom_one,
      AlgHom.id_apply]
  right_inv z := by
    change ((charPointBaseChangeAlgHom f).comp
      (charPointBaseChangeAlgHom ((WithConv.toConv f)⁻¹).ofConv)) z = z
    rw [← charPointBaseChangeAlgHom_convMul, mul_inv_cancel, charPointBaseChangeAlgHom_one,
      AlgHom.id_apply]

/-- Definitional unfolding of `charPointBaseChangeAlgEquiv` as a `B`-algebra homomorphism. -/
theorem charPointBaseChangeAlgEquiv_def (f : MonoidAlgebra R G →ₐ[R] B) :
    (charPointBaseChangeAlgEquiv f : B ⊗[R] MonoidAlgebra R G →ₐ[B] B ⊗[R] MonoidAlgebra R G) =
      charPointBaseChangeAlgHom f :=
  (rfl)

/-- Evaluation of `charPointBaseChangeAlgEquiv` on `b ⊗ₜ[R] MonoidAlgebra.single g r`. -/
@[simp]
theorem charPointBaseChangeAlgEquiv_tmul_single (f : MonoidAlgebra R G →ₐ[R] B)
    (b : B) (g : G) (r : R) :
    charPointBaseChangeAlgEquiv f (b ⊗ₜ[R] MonoidAlgebra.single g r) =
      (charOfPoint f g : B) • (b ⊗ₜ[R] MonoidAlgebra.single g r) :=
  charPointBaseChangeAlgHom_tmul_single f b g r

/-- Evaluation of `charPointBaseChangeAlgEquiv` at `TauCeti.DiagonalizableGroup.point χ`. -/
theorem charPointBaseChangeAlgEquiv_point (χ : G →* Bˣ) (b : B) (g : G) (r : R) :
    charPointBaseChangeAlgEquiv (point (R := R) χ) (b ⊗ₜ[R] MonoidAlgebra.single g r) =
      (χ g : B) • (b ⊗ₜ[R] MonoidAlgebra.single g r) := by
  rw [charPointBaseChangeAlgEquiv_tmul_single, charOfPoint_point]

/-- Convolution multiplication of points corresponds to composition of
`charPointBaseChangeAlgEquiv`. -/
theorem charPointBaseChangeAlgEquiv_convMul (f₁ f₂ : WithConv (MonoidAlgebra R G →ₐ[R] B)) :
    charPointBaseChangeAlgEquiv ((f₁ * f₂).ofConv) =
      (charPointBaseChangeAlgEquiv f₁.ofConv).trans (charPointBaseChangeAlgEquiv f₂.ofConv) := by
  apply AlgEquiv.ext; intro z
  change charPointBaseChangeAlgHom ((f₁ * f₂).ofConv) z =
    charPointBaseChangeAlgHom f₂.ofConv (charPointBaseChangeAlgHom f₁.ofConv z)
  rw [mul_comm f₁ f₂, charPointBaseChangeAlgHom_convMul, AlgHom.comp_apply]

/-- Compatibility of `charPointBaseChangeAlgEquiv` with `pointsMulEquiv`. -/
theorem charPointBaseChangeAlgEquiv_pointsMulEquiv
    (f : WithConv (MonoidAlgebra R G →ₐ[R] B)) :
    charPointBaseChangeAlgEquiv (point (R := R) (pointsMulEquiv f)) =
      charPointBaseChangeAlgEquiv f.ofConv := by
  rw [pointsMulEquiv_apply, point_charOfPoint]

end BaseChangeWinding

section BaseRingWinding

private noncomputable def charPointShiftHom (f : MonoidAlgebra R G →ₐ[R] R) :
    G →* MonoidAlgebra R G where
  toFun g := MonoidAlgebra.single g (charOfPoint f g : R)
  map_one' := by rw [map_one, Units.val_one, MonoidAlgebra.one_def]
  map_mul' g h := by rw [map_mul, Units.val_mul, MonoidAlgebra.single_mul_single]

/-- The `R`-algebra endomorphism of `MonoidAlgebra R G` induced by `f : R[G] →ₐ[R] R`. -/
noncomputable def charPointAlgHom (f : MonoidAlgebra R G →ₐ[R] R) :
    MonoidAlgebra R G →ₐ[R] MonoidAlgebra R G :=
  MonoidAlgebra.lift R (MonoidAlgebra R G) G (charPointShiftHom f)

private lemma charPointAlgHom_single (f : MonoidAlgebra R G →ₐ[R] R) (g : G) (r : R) :
    charPointAlgHom f (MonoidAlgebra.single g r) =
      MonoidAlgebra.single g (r * (charOfPoint f g : R)) := by
  rw [charPointAlgHom, MonoidAlgebra.lift_single, charPointShiftHom, MonoidHom.coe_mk,
    OneHom.coe_mk, MonoidAlgebra.smul_single']

private lemma charPointAlgHom_convMul (f₁ f₂ : WithConv (MonoidAlgebra R G →ₐ[R] R)) :
    charPointAlgHom ((f₁ * f₂).ofConv) =
      (charPointAlgHom f₁.ofConv).comp (charPointAlgHom f₂.ofConv) := by
  apply MonoidAlgebra.algHom_ext
  · intro g
    rw [AlgHom.comp_apply, charPointAlgHom_single, charPointAlgHom_single, one_mul, one_mul,
      single_eq_smul_single_one g (charOfPoint f₂.ofConv g : R), map_smul, charPointAlgHom_single,
      one_mul, MonoidAlgebra.smul_single', charOfPoint_convMul, MonoidHom.mul_apply,
      Units.val_mul, mul_comm]
  · ext

private lemma charPointAlgHom_one :
    charPointAlgHom ((1 : WithConv (MonoidAlgebra R G →ₐ[R] R)).ofConv) =
      AlgHom.id R (MonoidAlgebra R G) := by
  apply MonoidAlgebra.algHom_ext
  · intro g
    rw [charPointAlgHom_single, one_mul, AlgHom.id_apply, charOfPoint_apply_coe]
    change MonoidAlgebra.single g
      ((1 : WithConv (MonoidAlgebra R G →ₐ[R] R)) (MonoidAlgebra.single g 1)) = _
    simp
  · ext

/-- The `R`-algebra automorphism of `MonoidAlgebra R G` induced by `f : R[G] →ₐ[R] R`,
acting by `single g r ↦ single g (r * charOfPoint f g)`. -/
noncomputable def charPointAlgEquiv (f : MonoidAlgebra R G →ₐ[R] R) :
    MonoidAlgebra R G ≃ₐ[R] MonoidAlgebra R G where
  __ := charPointAlgHom f
  invFun := charPointAlgHom ((WithConv.toConv f)⁻¹).ofConv
  left_inv x := by
    change ((charPointAlgHom ((WithConv.toConv f)⁻¹).ofConv).comp (charPointAlgHom f)) x = x
    rw [← charPointAlgHom_convMul, inv_mul_cancel, charPointAlgHom_one, AlgHom.id_apply]
  right_inv x := by
    change ((charPointAlgHom f).comp (charPointAlgHom ((WithConv.toConv f)⁻¹).ofConv)) x = x
    rw [← charPointAlgHom_convMul, mul_inv_cancel, charPointAlgHom_one, AlgHom.id_apply]

/-- Definitional unfolding of `charPointAlgEquiv` as an `R`-algebra homomorphism. -/
theorem charPointAlgEquiv_def (f : MonoidAlgebra R G →ₐ[R] R) :
    (charPointAlgEquiv f : MonoidAlgebra R G →ₐ[R] MonoidAlgebra R G) = charPointAlgHom f :=
  (rfl)

/-- Evaluation of `charPointAlgEquiv` on `MonoidAlgebra.single g r`. -/
@[simp]
theorem charPointAlgEquiv_single (f : MonoidAlgebra R G →ₐ[R] R) (g : G) (r : R) :
    charPointAlgEquiv f (MonoidAlgebra.single g r) =
      MonoidAlgebra.single g (r * (charOfPoint f g : R)) :=
  charPointAlgHom_single f g r

/-- Evaluation of `charPointAlgEquiv` at `TauCeti.DiagonalizableGroup.point χ`. -/
theorem charPointAlgEquiv_point (χ : G →* Rˣ) (g : G) (r : R) :
    charPointAlgEquiv (point (R := R) χ) (MonoidAlgebra.single g r) =
      MonoidAlgebra.single g (r * (χ g : R)) := by
  rw [charPointAlgEquiv_single, charOfPoint_point]

/-- The trivial character point induces the identity automorphism of `MonoidAlgebra R G`. -/
@[simp]
theorem charPointAlgEquiv_point_one :
    charPointAlgEquiv (point (R := R) (A := R) (G := G) 1) = AlgEquiv.refl := by
  apply AlgEquiv.ext; intro x
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single g r => simp

/-- Convolution multiplication of points corresponds to composition of `charPointAlgEquiv`. -/
theorem charPointAlgEquiv_convMul (f₁ f₂ : WithConv (MonoidAlgebra R G →ₐ[R] R)) :
    charPointAlgEquiv ((f₁ * f₂).ofConv) =
      (charPointAlgEquiv f₁.ofConv).trans (charPointAlgEquiv f₂.ofConv) := by
  apply AlgEquiv.ext; intro x
  change charPointAlgHom ((f₁ * f₂).ofConv) x =
    charPointAlgHom f₂.ofConv (charPointAlgHom f₁.ofConv x)
  rw [mul_comm f₁ f₂, charPointAlgHom_convMul, AlgHom.comp_apply]

/-- Compatibility of `charPointAlgEquiv` with `TauCeti.DiagonalizableGroup.pointsMulEquiv`. -/
theorem charPointAlgEquiv_pointsMulEquiv (f : WithConv (MonoidAlgebra R G →ₐ[R] R)) :
    charPointAlgEquiv (point (R := R) (pointsMulEquiv f)) = charPointAlgEquiv f.ofConv := by
  rw [pointsMulEquiv_apply, point_charOfPoint]

/-- `charPointBaseChangeAlgEquiv` over `B = R` agrees with `charPointAlgEquiv`. -/
theorem charPointBaseChangeAlgEquiv_lid (f : MonoidAlgebra R G →ₐ[R] R)
    (z : R ⊗[R] MonoidAlgebra R G) :
    Algebra.TensorProduct.lid R (MonoidAlgebra R G) (charPointBaseChangeAlgEquiv f z) =
      charPointAlgEquiv f (Algebra.TensorProduct.lid R (MonoidAlgebra R G) z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul c x =>
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x₁ x₂ ih₁ ih₂ => simp [_root_.TensorProduct.tmul_add, ih₁, ih₂]
    | single g r =>
      simp only [charPointBaseChangeAlgEquiv_tmul_single, map_smul,
        Algebra.TensorProduct.lid_tmul, MonoidAlgebra.smul_single', charPointAlgEquiv_single]
      rw [mul_comm (charOfPoint f g : R)]
  | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]

/-- Reading off `charOfPoint` after precomposition with `charPointAlgEquiv g` multiplies
the characters pointwise. -/
@[simp]
theorem charOfPoint_comp_charPointAlgEquiv (f g : MonoidAlgebra R G →ₐ[R] R) :
    charOfPoint (f.comp (charPointAlgEquiv g).toAlgHom) = charOfPoint f * charOfPoint g := by
  ext x
  rw [charOfPoint_apply_coe, AlgHom.comp_apply]
  change f (charPointAlgEquiv g (MonoidAlgebra.single x 1)) = _
  rw [charPointAlgEquiv_single, one_mul, MonoidHom.mul_apply, Units.val_mul,
    single_eq_smul_single_one x _, map_smul, smul_eq_mul, mul_comm]; rfl

/-- Compatibility of `TauCeti.DiagonalizableGroup.pointEquiv` with `charPointAlgEquiv`. -/
theorem pointEquiv_comp_charPointAlgEquiv (f g : MonoidAlgebra R G →ₐ[R] R) :
    pointEquiv (R := R) (f.comp (charPointAlgEquiv g).toAlgHom) =
      pointEquiv (R := R) f * pointEquiv (R := R) g := by
  simp

/-- Compatibility of `TauCeti.DiagonalizableGroup.pointsMulEquiv` with `charPointAlgEquiv`. -/
theorem pointsMulEquiv_comp_charPointAlgEquiv (f g : MonoidAlgebra R G →ₐ[R] R) :
    pointsMulEquiv (R := R) (WithConv.toConv (f.comp (charPointAlgEquiv g).toAlgHom)) =
      pointsMulEquiv (R := R) (WithConv.toConv f) *
        pointsMulEquiv (R := R) (WithConv.toConv g) := by
  simp

end BaseRingWinding

section CharacterPointActions

variable {K : Type*} [Monoid K]

/-- Global `MonoidAlgebra R K`-action on `MonoidAlgebra R G` induced by `ρ`. -/
noncomputable def charPointGlobalAction (ρ : K →* WithConv (MonoidAlgebra R G →ₐ[R] R)) :
    MonoidAlgebra R K →ₗ[R] MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G :=
  diagGroupPartialActionOfFamily (fun k ↦ (charPointAlgEquiv (ρ k).ofConv).toLinearMap)

/-- Definitional unfolding of `charPointGlobalAction`. -/
theorem charPointGlobalAction_def (ρ : K →* WithConv (MonoidAlgebra R G →ₐ[R] R)) :
    charPointGlobalAction ρ =
      diagGroupPartialActionOfFamily (fun k ↦ (charPointAlgEquiv (ρ k).ofConv).toLinearMap) :=
  (rfl)

/-- Evaluation of `charPointGlobalAction` on `MonoidAlgebra.single k r`. -/
@[simp]
theorem charPointGlobalAction_single (ρ : K →* WithConv (MonoidAlgebra R G →ₐ[R] R))
    (k : K) (r : R) (x : MonoidAlgebra R G) :
    charPointGlobalAction ρ (MonoidAlgebra.single k r) x =
      r • charPointAlgEquiv (ρ k).ofConv x := by
  rw [charPointGlobalAction_def, diagGroupPartialActionOfFamily_single_apply]; rfl

/-- `charPointGlobalAction ρ` is a global action of `MonoidAlgebra R K` on `MonoidAlgebra R G`. -/
theorem isGlobalAction_charPointGlobalAction
    (ρ : K →* WithConv (MonoidAlgebra R G →ₐ[R] R)) :
    Bialgebra.IsGlobalAction (charPointGlobalAction ρ) := by
  rw [charPointGlobalAction_def, isGlobalAction_diagGroupPartialActionOfFamily_iff]
  refine ⟨fun a ↦ ?_, fun k₁ k₂ a ↦ ?_, fun k a b ↦ ?_, fun k ↦ ?_⟩
  · change charPointAlgEquiv (ρ 1).ofConv a = a
    rw [map_one]
    have h1 : charPointAlgEquiv ((1 : WithConv (MonoidAlgebra R G →ₐ[R] R)).ofConv) =
        AlgEquiv.refl := by
      apply AlgEquiv.ext; intro x
      change charPointAlgHom ((1 : WithConv (MonoidAlgebra R G →ₐ[R] R)).ofConv) x = x
      rw [charPointAlgHom_one, AlgHom.id_apply]
    rw [h1]; rfl
  · change charPointAlgEquiv (ρ (k₁ * k₂)).ofConv a =
      charPointAlgEquiv (ρ k₁).ofConv (charPointAlgEquiv (ρ k₂).ofConv a)
    rw [map_mul, mul_comm (ρ k₁) (ρ k₂), charPointAlgEquiv_convMul, AlgEquiv.trans_apply]
  · exact map_mul (charPointAlgEquiv (ρ k).ofConv) a b
  · exact map_one (charPointAlgEquiv (ρ k).ofConv)

/-- Restrict `charPointGlobalAction ρ` along an idempotent `e : MonoidAlgebra R G` to obtain a
symmetric partial action on `he.Corner`. -/
noncomputable def charPointPartialAction (ρ : K →* WithConv (MonoidAlgebra R G →ₐ[R] R))
    {e : MonoidAlgebra R G} (he : IsIdempotentElem e) :
    MonoidAlgebra R K →ₗ[R] he.Corner →ₗ[R] he.Corner :=
  restrictToCentralIdempotentCorner (charPointGlobalAction ρ) he

/-- Definitional unfolding of `charPointPartialAction`. -/
theorem charPointPartialAction_def (ρ : K →* WithConv (MonoidAlgebra R G →ₐ[R] R))
    {e : MonoidAlgebra R G} (he : IsIdempotentElem e) :
    charPointPartialAction ρ he =
      restrictToCentralIdempotentCorner (charPointGlobalAction ρ) he :=
  (rfl)

/-- Evaluation of `charPointPartialAction`. -/
@[simp, grind =]
theorem charPointPartialAction_apply (ρ : K →* WithConv (MonoidAlgebra R G →ₐ[R] R))
    {e : MonoidAlgebra R G} (he : IsIdempotentElem e)
    (h : MonoidAlgebra R K) (b : he.Corner) :
    charPointPartialAction ρ he h b = he.compress (charPointGlobalAction ρ h b.1) :=
  (rfl)

private lemma isMulCentral_diagGroupAlgebra (e : MonoidAlgebra R G) : IsMulCentral e :=
  ⟨fun a ↦ Commute.all e a, fun _ _ ↦ (mul_assoc _ _ _).symm, fun _ _ ↦ mul_assoc _ _ _⟩

/-- `charPointPartialAction ρ he` is a symmetric partial action on `he.Corner`. -/
theorem isSymmetricPartialAction_charPointPartialAction
    (ρ : K →* WithConv (MonoidAlgebra R G →ₐ[R] R))
    {e : MonoidAlgebra R G} (he : IsIdempotentElem e) :
    Bialgebra.IsSymmetricPartialAction (charPointPartialAction ρ he) :=
  isSymmetricPartialAction_restrictToCentralIdempotentCorner
    (isGlobalAction_charPointGlobalAction ρ) he (isMulCentral_diagGroupAlgebra e)

/-- Characterization of `charPointPartialAction ρ he (single k 1) 1` via `point` and
`pointsMulEquiv`. -/
theorem charPoint_partialAction_idempotent (ρ : K →* WithConv (MonoidAlgebra R G →ₐ[R] R))
    {e : MonoidAlgebra R G} (he : IsIdempotentElem e) (k : K) :
    charPointPartialAction ρ he (MonoidAlgebra.single k 1) 1 =
      he.compress (charPointAlgEquiv (point (pointsMulEquiv (ρ k))) e) := by
  rw [charPointPartialAction_apply, IsIdempotentElem.Corner.val_one,
    charPointGlobalAction_single, one_smul, charPointAlgEquiv_pointsMulEquiv]

/-- The element `charPointPartialAction ρ he (single k 1) 1` is idempotent in `he.Corner`. -/
theorem isIdempotentElem_charPoint_partialAction_idempotent
    (ρ : K →* WithConv (MonoidAlgebra R G →ₐ[R] R))
    {e : MonoidAlgebra R G} (he : IsIdempotentElem e) (k : K) :
    IsIdempotentElem (charPointPartialAction ρ he (MonoidAlgebra.single k 1) 1) :=
  act_single_one_isIdempotentElem
    (isSymmetricPartialAction_charPointPartialAction ρ he).toIsPartialAction k

/-- The idempotent `charPointPartialAction ρ he (single k 1) 1` is central in `he.Corner`. -/
theorem isMulCentral_charPoint_partialAction_idempotent
    (ρ : K →* WithConv (MonoidAlgebra R G →ₐ[R] R))
    {e : MonoidAlgebra R G} (he : IsIdempotentElem e) (k : K) :
    IsMulCentral (charPointPartialAction ρ he (MonoidAlgebra.single k 1) 1) :=
  ⟨fun a ↦ Commute.all _ a, fun _ _ ↦ (mul_assoc _ _ _).symm, fun _ _ ↦ mul_assoc _ _ _⟩

/-- Exact equivalence characterizing when `charPointPartialAction ρ he` is a global action. -/
theorem isGlobalAction_charPointPartialAction_iff
    (ρ : K →* WithConv (MonoidAlgebra R G →ₐ[R] R))
    {e : MonoidAlgebra R G} (he : IsIdempotentElem e) :
    Bialgebra.IsGlobalAction (charPointPartialAction ρ he) ↔
      ∀ k : K, e * charPointAlgEquiv (point (pointsMulEquiv (ρ k))) e = e := by
  rw [charPointPartialAction_def,
    isGlobalAction_restrictToCentralIdempotentCorner_diagGroup_iff
      (isGlobalAction_charPointGlobalAction ρ) he (isMulCentral_diagGroupAlgebra e)]
  refine forall_congr' fun k ↦ ?_
  simp only [charPointGlobalAction_single, one_smul, charPointAlgEquiv_pointsMulEquiv]

end CharacterPointActions

end CharacterPointsAndWinding

section FiniteCyclicWitness

private lemma zmod2_mul_cases (x : Multiplicative (ZMod 2)) :
    x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 2) := by
  have hx : Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = 1 := by
    generalize Multiplicative.toAdd x = y
    fin_cases y
    · left; rfl
    · right; rfl
  rcases hx with h | h
  · left; exact Multiplicative.toAdd.injective (by simpa using h)
  · right; exact Multiplicative.toAdd.injective (by simpa using h)

private lemma zmod2_ofAdd_one_mul_self :
    Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 :=
  Multiplicative.toAdd.injective (by simp only [toAdd_mul, toAdd_ofAdd, toAdd_one]; decide)

private lemma zmod2_ofAdd_one_ne_one :
    Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : Multiplicative (ZMod 2)) := by
  intro h; have h1 := congrArg Multiplicative.toAdd h
  simp only [toAdd_ofAdd, toAdd_one] at h1; exact absurd h1 (by decide)

/-- Nontrivial rational sign character `Multiplicative (ZMod 2) →* ℚˣ` (`ofAdd 1 ↦ -1`). -/
def finiteCyclicDiagGroupSignChar : Multiplicative (ZMod 2) →* ℚˣ where
  toFun x := if Multiplicative.toAdd x = 0 then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    rcases zmod2_mul_cases x with rfl | rfl <;> rcases zmod2_mul_cases y with rfl | rfl
    · simp
    · simp
    · simp
    · rw [zmod2_ofAdd_one_mul_self]; simp

/-- Evaluation of `finiteCyclicDiagGroupSignChar` on any group element. -/
@[simp]
theorem finiteCyclicDiagGroupSignChar_apply (x : Multiplicative (ZMod 2)) :
    ((finiteCyclicDiagGroupSignChar x : ℚˣ) : ℚ) =
      if Multiplicative.toAdd x = 0 then 1 else -1 := by
  change ((if Multiplicative.toAdd x = 0 then (1 : ℚˣ) else (-1 : ℚˣ) : ℚˣ) : ℚ) = _
  split_ifs <;> simp

/-- `finiteCyclicDiagGroupSignChar` sends `Multiplicative.ofAdd 1` to `-1`. -/
@[simp]
theorem finiteCyclicDiagGroupSignChar_ofAdd_one :
    finiteCyclicDiagGroupSignChar (Multiplicative.ofAdd (1 : ZMod 2)) = -1 := by
  change (if (1 : ZMod 2) = 0 then (1 : ℚˣ) else -1) = -1
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [h10]

/-- Nontrivial central idempotent `(1/2) • (1 + single (ofAdd 1) 1)` in `ℚ[C₂]`. -/
noncomputable def finiteCyclicDiagGroupIdemp : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) :=
  (1 / 2 : ℚ) • (1 + MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℚ))

/-- Definitional unfolding of `finiteCyclicDiagGroupIdemp`. -/
theorem finiteCyclicDiagGroupIdemp_def :
    finiteCyclicDiagGroupIdemp =
      (1 / 2 : ℚ) • (1 + MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℚ)) :=
  (rfl)

/-- `finiteCyclicDiagGroupIdemp` is idempotent in `MonoidAlgebra ℚ (Multiplicative (ZMod 2))`. -/
theorem isIdempotentElem_finiteCyclicDiagGroupIdemp :
    IsIdempotentElem finiteCyclicDiagGroupIdemp := by
  change finiteCyclicDiagGroupIdemp * finiteCyclicDiagGroupIdemp = finiteCyclicDiagGroupIdemp
  rw [finiteCyclicDiagGroupIdemp_def, smul_mul_smul_comm]
  have hsq :
      (1 + MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℚ)) *
        (1 + MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℚ)) =
      (2 : ℚ) • (1 + MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℚ)) := by
    rw [add_mul, mul_add, mul_add, one_mul, mul_one, MonoidAlgebra.single_mul_single, one_mul,
      zmod2_ofAdd_one_mul_self, one_mul, ← MonoidAlgebra.one_def, two_smul]
    abel
  rw [hsq, smul_smul]; congr 1; norm_num

/-- `finiteCyclicDiagGroupIdemp` is central in `MonoidAlgebra ℚ (Multiplicative (ZMod 2))`. -/
theorem isMulCentral_finiteCyclicDiagGroupIdemp : IsMulCentral finiteCyclicDiagGroupIdemp :=
  ⟨fun a ↦ Commute.all _ a, fun _ _ ↦ (mul_assoc _ _ _).symm, fun _ _ ↦ mul_assoc _ _ _⟩

/-- `finiteCyclicDiagGroupIdemp ≠ 0`. -/
theorem finiteCyclicDiagGroupIdemp_ne_zero : finiteCyclicDiagGroupIdemp ≠ 0 := by
  intro h
  have hc := congrArg (fun x : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) ↦ x.coeff 1) h
  rw [finiteCyclicDiagGroupIdemp_def, MonoidAlgebra.one_def] at hc
  simp only [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, MonoidAlgebra.coeff_add,
    Finsupp.add_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply, MonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at hc
  norm_num [zmod2_ofAdd_one_ne_one.symm] at hc

/-- `finiteCyclicDiagGroupIdemp ≠ 1`. -/
theorem finiteCyclicDiagGroupIdemp_ne_one : finiteCyclicDiagGroupIdemp ≠ 1 := by
  intro h
  have hc := congrArg (fun x : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) ↦
    x.coeff (Multiplicative.ofAdd (1 : ZMod 2))) h
  rw [finiteCyclicDiagGroupIdemp_def, MonoidAlgebra.one_def] at hc
  simp only [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, MonoidAlgebra.coeff_add,
    Finsupp.add_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply] at hc
  split_ifs at hc with h0
  · exact zmod2_ofAdd_one_ne_one h0.symm
  · norm_num at hc

/-- The corner algebra cut out by `finiteCyclicDiagGroupIdemp` is nontrivial. -/
theorem nontrivial_finiteCyclicDiagGroupIdemp_corner :
    Nontrivial isIdempotentElem_finiteCyclicDiagGroupIdemp.Corner := by
  refine ⟨⟨1, 0, fun h ↦ finiteCyclicDiagGroupIdemp_ne_zero ?_⟩⟩
  have hv := congrArg Subtype.val h; simpa using hv

private def finiteCyclicDiagGroupCharHom :
    Multiplicative (ZMod 2) →* (Multiplicative (ZMod 2) →* ℚˣ) where
  toFun k := if Multiplicative.toAdd k = 0 then 1 else finiteCyclicDiagGroupSignChar
  map_one' := by simp
  map_mul' k₁ k₂ := by
    have hsq : finiteCyclicDiagGroupSignChar * finiteCyclicDiagGroupSignChar = 1 := by
      refine MonoidHom.ext fun x ↦ Units.ext ?_
      rcases zmod2_mul_cases x with rfl | rfl <;> simp
    rcases zmod2_mul_cases k₁ with rfl | rfl <;> rcases zmod2_mul_cases k₂ with rfl | rfl
    · simp
    · simp
    · simp
    · rw [zmod2_ofAdd_one_mul_self]
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp [h10, hsq]

/-- The group hom `Multiplicative (ZMod 2) →* WithConv (ℚ[C₂] →ₐ[ℚ] ℚ)` sending `1 ↦ 1`
and `ofAdd 1 ↦ TauCeti.DiagonalizableGroup.point finiteCyclicDiagGroupSignChar`. -/
noncomputable def finiteCyclicDiagGroupSignHom :
    Multiplicative (ZMod 2) →* WithConv (MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₐ[ℚ] ℚ) :=
  (TauCeti.DiagonalizableGroup.pointsMulEquiv (R := ℚ) (A := ℚ)
      (G := Multiplicative (ZMod 2))).symm.toMonoidHom.comp
    finiteCyclicDiagGroupCharHom

/-- Evaluation of `finiteCyclicDiagGroupSignHom` at `ofAdd 1`. -/
theorem finiteCyclicDiagGroupSignHom_ofAdd_one :
    (finiteCyclicDiagGroupSignHom (Multiplicative.ofAdd (1 : ZMod 2))).ofConv =
      TauCeti.DiagonalizableGroup.point (R := ℚ) finiteCyclicDiagGroupSignChar := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [finiteCyclicDiagGroupSignHom, finiteCyclicDiagGroupCharHom, h10]

private lemma finiteCyclicDiagGroupIdemp_mul_twist_eq_zero :
    finiteCyclicDiagGroupIdemp *
      charPointAlgEquiv
        (TauCeti.DiagonalizableGroup.point (R := ℚ) finiteCyclicDiagGroupSignChar)
        finiteCyclicDiagGroupIdemp = 0 := by
  rw [finiteCyclicDiagGroupIdemp_def, MonoidAlgebra.one_def]
  simp only [map_smul, map_add, charPointAlgEquiv_point, map_one, Units.val_one, mul_one,
    finiteCyclicDiagGroupSignChar_ofAdd_one, Units.val_neg]
  rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, zmod2_ofAdd_one_mul_self]
  simp only [one_mul, mul_one, mul_neg]
  rw [add_comm (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℚ)),
    add_add_add_comm, ← MonoidAlgebra.single_add, ← MonoidAlgebra.single_add]
  simp

/-- Concrete non-vacuity and strictness witness: over `ℚ[C₂]`, restricting the global character
action `finiteCyclicDiagGroupSignHom` to `finiteCyclicDiagGroupIdemp` yields a nontrivial
symmetric partial action that is NOT global, whereas restricting to `1` yields a global action. -/
theorem finiteCyclicDiagGroup_partialAct_witness :
    Nontrivial isIdempotentElem_finiteCyclicDiagGroupIdemp.Corner ∧
    finiteCyclicDiagGroupIdemp ≠ 0 ∧ finiteCyclicDiagGroupIdemp ≠ 1 ∧
    IsIdempotentElem finiteCyclicDiagGroupIdemp ∧ IsMulCentral finiteCyclicDiagGroupIdemp ∧
    Bialgebra.IsSymmetricPartialAction
      (charPointPartialAction finiteCyclicDiagGroupSignHom
        isIdempotentElem_finiteCyclicDiagGroupIdemp) ∧
    ¬ Bialgebra.IsGlobalAction
      (charPointPartialAction finiteCyclicDiagGroupSignHom
        isIdempotentElem_finiteCyclicDiagGroupIdemp) ∧
    Bialgebra.IsGlobalAction
      (charPointPartialAction finiteCyclicDiagGroupSignHom
        (IsIdempotentElem.one :
          IsIdempotentElem (1 : MonoidAlgebra ℚ (Multiplicative (ZMod 2))))) := by
  refine ⟨nontrivial_finiteCyclicDiagGroupIdemp_corner, finiteCyclicDiagGroupIdemp_ne_zero,
    finiteCyclicDiagGroupIdemp_ne_one, isIdempotentElem_finiteCyclicDiagGroupIdemp,
    isMulCentral_finiteCyclicDiagGroupIdemp,
    isSymmetricPartialAction_charPointPartialAction _ _, ?_, ?_⟩
  · rw [isGlobalAction_charPointPartialAction_iff]
    intro h
    have h1 := h (Multiplicative.ofAdd (1 : ZMod 2))
    rw [TauCeti.DiagonalizableGroup.pointsMulEquiv_apply, finiteCyclicDiagGroupSignHom_ofAdd_one,
      TauCeti.DiagonalizableGroup.charOfPoint_point,
      finiteCyclicDiagGroupIdemp_mul_twist_eq_zero] at h1
    exact finiteCyclicDiagGroupIdemp_ne_zero h1.symm
  · rw [isGlobalAction_charPointPartialAction_iff]
    intro k; simp

end FiniteCyclicWitness

end Algebra.DiagGroupPartialActInterop
