module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import TauCeti.Algebra.Category.FGModuleCat.Rigid
public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Rigid
public import TauCeti.CategoryTheory.Monoidal.Rigid.Closed

import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Coevaluation
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import PaperLib.Algebra.Bialgebra.SweedlerFour
import TauCeti.Algebra.Bialgebra.Module.TensorProduct
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.FGModuleCat.Dual
import TauCeti.Algebra.Category.FiniteHopfModuleCat.Basic
import TauCeti.Algebra.Category.FiniteHopfModuleCat.Monoidal
import TauCeti.Algebra.Category.FiniteHopfModuleCat.RightRigid
import TauCeti.Algebra.Category.HopfModuleCat.Monoidal
import TauCeti.Algebra.HopfAlgebra.InverseAntipode
import TauCeti.Algebra.HopfAlgebra.Module.Dual
import TauCeti.Algebra.HopfAlgebra.Module.LeftDual
import TauCeti.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Left-Dual Pairing and Monoidal Closed Bridge for Finite Hopf Modules

Let `k` be a field and `H` a Hopf algebra over `k` with bijective antipode `hS`. In
`TauCeti.Algebra.Category.FiniteHopfModuleCat.Rigid`, the monoidal category
`TauCeti.FiniteHopfModuleCat k H` carries left duals given by the inverse-antipode contragredient
`leftDual hS M`, with evaluation `leftDualEvaluation hS M`, coevaluation
`leftDualCoevaluation hS M`, and double-dual evaluation isomorphism `leftDualEvalIso hS M`.

This module develops the interoperability bridge between that rigid left-dual pairing, the
forgetful functors `forgetToModule k H` and `forgetToFiniteModule k H`, and the resulting
monoidal closed and internal-hom currying structures (proved under standard Lean axioms):

1. **Forgetful Compatibility and Dimension Preservation**: Constructs the `k`-linear equivalence
   `leftDualToDualLinearEquiv` and categorical comparisons `leftDualForgetToModuleIso` (in
   `ModuleCat k`) and `leftDualForgetFiniteIso` (in `FGModuleCat k`), and proves
   `finiteHopfModule_leftDual_forgetFinite_compat`, unifying `finrank` preservation, left-evaluation
   pairing compatibility, and naturality with respect to left adjoint mates.
2. **Snake Identities, Basis Formula, and Left Adjoint Mates**: Exposes the `simp`-normal zigzag
   laws `leftDualEvaluation_coevaluation_zigzag_simp` and
   `coevaluation_leftDualEvaluation_zigzag_simp`, proves the finite-basis sum expansion of
   `leftDualCoevaluation` and elementwise snake contractions, establishes non-degeneracy of
   `leftDualEvaluation`, and develops `leftDualMate` together with naturality of
   `leftDualEvalIso`.
3. **Monoidal Closed Structure and Currying on `forgetToModule`**: Defines explicit
   non-instance structures `closedOfLeftDual` and `monoidalClosedOfLeftDuals`, identifies
   internal homs via `ihomObjIsoLeftDualTensor` and `ihomUnitIsoLeftDual`, realizes
   `dualTensorHomEquiv` on `(LeftDual k H M hS ⊗[k] N) ≃ₗ[k] (M →ₗ[k] N)` through
   `forgetToModuleIhomIso`, proves compatibility with internal-hom evaluation, currying, and
   uncurrying (`forgetToModule_ihom_ev_compat`, `forgetToModule_curry_compat`,
   `forgetToModule_uncurry_compat`), and derives exact `finrank` formulas and hom-space bounds.
4. **Sweedler `H₄` Witness**: Exhibits an explicit 4-dimensional non-vacuity witness over `ℚ` with
   non-involutive bijective antipode, `finrank (leftDual) = 4`, `finrank (ihom M M) = 16`,
   non-degenerate `leftDualEvaluation`, and both snake equations.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace PaperLib.CategoryTheory.Monoidal.Hopf.LeftDual

open TauCeti TauCeti.BialgebraModule TauCeti.FiniteHopfModuleCat

universe u v

private def forgetToModuleEquiv {k : Type u} [Field k] {H : Type v} [Ring H] [Algebra k H]
    (M : FiniteHopfModuleCat k H) : ((forgetToModule k H).obj M : Type u) ≃ₗ[k] M where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem forgetToModule_map_hom_apply {k : Type u} [Field k] {H : Type v} [Ring H]
    [Algebra k H] {M N : FiniteHopfModuleCat k H} (f : M ⟶ N)
    (x : (forgetToModule k H).obj M) :
    forgetToModuleEquiv N (((forgetToModule k H).map f).hom x) =
      f.hom.hom (forgetToModuleEquiv M x) :=
  rfl

section ForgetfulLeftDual

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]
  (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H))

/-- The underlying `k`-linear equivalence identifying the inverse-antipode contragredient
`leftDual hS M` with the native linear dual `Module.Dual k M`. -/
def leftDualToDualLinearEquiv (M : FiniteHopfModuleCat k H) :
    (leftDual hS M : Type u) ≃ₗ[k] Module.Dual k M :=
  leftDualEquiv k H M hS

/-- Definitional formula for `leftDualToDualLinearEquiv`. -/
theorem leftDualToDualLinearEquiv_def (M : FiniteHopfModuleCat k H) :
    leftDualToDualLinearEquiv hS M = leftDualEquiv k H M hS := by
  unfold leftDualToDualLinearEquiv
  rfl

/-- Application of `leftDualToDualLinearEquiv` agrees with `leftDualEquiv`. -/
@[simp]
theorem leftDualToDualLinearEquiv_apply (M : FiniteHopfModuleCat k H)
    (φ : leftDual hS M) (m : M) :
    leftDualToDualLinearEquiv hS M φ m = leftDualEquiv k H M hS φ m := by
  rw [leftDualToDualLinearEquiv_def]
  rfl

/-- Applying `leftDualToDualLinearEquiv` to the inverse image of a dual functional recovers the
functional. -/
theorem leftDualToDualLinearEquiv_symm_apply_apply (M : FiniteHopfModuleCat k H)
    (ψ : Module.Dual k M) (m : M) :
    leftDualToDualLinearEquiv hS M ((leftDualToDualLinearEquiv hS M).symm ψ) m = ψ m := by
  rw [leftDualToDualLinearEquiv_def]
  exact congrArg (fun f : Module.Dual k M => f m)
    (LinearEquiv.apply_symm_apply (leftDualEquiv k H M hS) ψ)

/-- Scalar multiplication by `a : H` on `leftDual hS M` precomposes with `S⁻¹(a)`. -/
theorem leftDualToDualLinearEquiv_smul_apply (M : FiniteHopfModuleCat k H)
    (a : H) (φ : leftDual hS M) (m : M) :
    leftDualToDualLinearEquiv hS M (a • φ) m =
      leftDualToDualLinearEquiv hS M φ (TauCeti.HopfAlgebra.inverseAntipode hS a • m) := by
  rw [leftDualToDualLinearEquiv_def]
  exact leftDualEquiv_smul_apply k H M hS a φ m

/-- Taking the left dual preserves `k`-vector space dimension. -/
@[scoped simp]
theorem leftDual_finrank_eq (M : FiniteHopfModuleCat k H) :
    Module.finrank k (leftDual hS M) = Module.finrank k M :=
  (leftDualToDualLinearEquiv hS M).finrank_eq.trans Subspace.dual_finrank_eq

/-- Dimension preservation for `leftDual` viewed in `ModuleCat k` via `forgetToModule`. -/
theorem forgetToModule_leftDual_finrank_eq (M : FiniteHopfModuleCat k H) :
    Module.finrank k ((forgetToModule k H).obj (leftDual hS M)) =
      Module.finrank k ((forgetToModule k H).obj M) :=
  leftDual_finrank_eq hS M

/-- Dimension preservation for `leftDual` viewed in `FGModuleCat k` via `forgetToFiniteModule`. -/
theorem forgetToFiniteModule_leftDual_finrank_eq (M : FiniteHopfModuleCat k H) :
    Module.finrank k ((forgetToFiniteModule k H).obj (leftDual hS M)) =
      Module.finrank k ((forgetToFiniteModule k H).obj M) := by
  have eL := ((forgetToFiniteModuleCompIso k H).app (leftDual hS M)).toLinearEquiv
  have eM := ((forgetToFiniteModuleCompIso k H).app M).toLinearEquiv
  have h1 : Module.finrank k ((forgetToFiniteModule k H).obj (leftDual hS M)) =
      Module.finrank k ((forgetToModule k H).obj (leftDual hS M)) := eL.finrank_eq
  have h2 : Module.finrank k ((forgetToFiniteModule k H).obj M) =
      Module.finrank k ((forgetToModule k H).obj M) := eM.finrank_eq
  exact h1.trans ((forgetToModule_leftDual_finrank_eq hS M).trans h2.symm)

/-- Isomorphism in `ModuleCat.{u} k` between `(forgetToModule k H).obj (leftDual hS M)` and
`ModuleCat.of k (Module.Dual k M)`. -/
def leftDualForgetToModuleIso (M : FiniteHopfModuleCat k H) :
    (forgetToModule k H).obj (leftDual hS M) ≅ ModuleCat.of k (Module.Dual k M) :=
  (leftDualToDualLinearEquiv hS M).toModuleIso

/-- Definitional formula for the forward morphism of `leftDualForgetToModuleIso`. -/
theorem leftDualForgetToModuleIso_hom_def (M : FiniteHopfModuleCat k H) :
    (leftDualForgetToModuleIso hS M).hom =
      ModuleCat.ofHom (leftDualToDualLinearEquiv hS M).toLinearMap := by
  unfold leftDualForgetToModuleIso
  rfl

/-- Definitional formula for the inverse morphism of `leftDualForgetToModuleIso`. -/
theorem leftDualForgetToModuleIso_inv_def (M : FiniteHopfModuleCat k H) :
    (leftDualForgetToModuleIso hS M).inv =
      ModuleCat.ofHom (leftDualToDualLinearEquiv hS M).symm.toLinearMap := by
  unfold leftDualForgetToModuleIso
  rfl

/-- Elementwise action of `(leftDualForgetToModuleIso hS M).hom`. -/
theorem leftDualForgetToModuleIso_hom_apply (M : FiniteHopfModuleCat k H)
    (φ : leftDual hS M) :
    (leftDualForgetToModuleIso hS M).hom.hom φ = leftDualToDualLinearEquiv hS M φ := by
  rw [leftDualForgetToModuleIso_hom_def]
  rfl

/-- Elementwise action of `(leftDualForgetToModuleIso hS M).inv`. -/
theorem leftDualForgetToModuleIso_inv_apply (M : FiniteHopfModuleCat k H)
    (ψ : Module.Dual k M) :
    (leftDualForgetToModuleIso hS M).inv.hom ψ = (leftDualToDualLinearEquiv hS M).symm ψ := by
  rw [leftDualForgetToModuleIso_inv_def]
  rfl

/-- Isomorphism in `FGModuleCat.{u} k` identifying `(forgetToFiniteModule k H).obj (leftDual hS M)`
with the categorical left dual `ᘁ((forgetToFiniteModule k H).obj M)`. -/
def leftDualForgetFiniteIso (M : FiniteHopfModuleCat k H) :
    (forgetToFiniteModule k H).obj (leftDual hS M) ≅
      ᘁ((forgetToFiniteModule k H).obj M) :=
  let eBase : ((forgetToFiniteModule k H).obj M : Type u) ≃ₗ[k] M :=
    ((forgetToFiniteModuleCompIso k H).app M).toLinearEquiv
  ObjectProperty.isoMk (P := ModuleCat.isFG k)
    ((forgetToFiniteModuleCompIso k H).app (leftDual hS M) ≪≫
      leftDualForgetToModuleIso hS M ≪≫
      eBase.dualMap.toModuleIso)

/-- Definitional formula for the forward morphism of `leftDualForgetFiniteIso`. -/
theorem leftDualForgetFiniteIso_hom_def (M : FiniteHopfModuleCat k H) :
    (leftDualForgetFiniteIso hS M).hom.hom =
      (forgetToFiniteModuleCompIso k H).hom.app (leftDual hS M) ≫
        (leftDualForgetToModuleIso hS M).hom ≫
        ModuleCat.ofHom
          (((forgetToFiniteModuleCompIso k H).app M).toLinearEquiv.dualMap.toLinearMap) := by
  unfold leftDualForgetFiniteIso
  rfl

/-- Definitional formula for the inverse morphism of `leftDualForgetFiniteIso`. -/
theorem leftDualForgetFiniteIso_inv_def (M : FiniteHopfModuleCat k H) :
    (leftDualForgetFiniteIso hS M).inv.hom =
      ModuleCat.ofHom
          (((forgetToFiniteModuleCompIso k H).app M).toLinearEquiv.dualMap.symm.toLinearMap) ≫
        (leftDualForgetToModuleIso hS M).inv ≫
        (forgetToFiniteModuleCompIso k H).inv.app (leftDual hS M) := by
  unfold leftDualForgetFiniteIso
  rfl

/-- Forward map formula of `leftDualForgetFiniteIso` into `Module.Dual k`. -/
theorem leftDualForgetFiniteIso_hom_apply (M : FiniteHopfModuleCat k H)
    (φ : (forgetToFiniteModule k H).obj (leftDual hS M)) :
    (leftDualForgetFiniteIso hS M).hom.hom.hom φ =
      ((forgetToFiniteModuleCompIso k H).app M).toLinearEquiv.dualMap
        (leftDualToDualLinearEquiv hS M
          (((forgetToFiniteModuleCompIso k H).hom.app (leftDual hS M)).hom φ)) := by
  rw [leftDualForgetFiniteIso_hom_def]
  rfl

private theorem leftDualForgetFiniteIso_hom_eval (M : FiniteHopfModuleCat k H)
    (φ : (forgetToFiniteModule k H).obj (leftDual hS M))
    (m : (forgetToFiniteModule k H).obj M) :
    (show Module.Dual k ((forgetToFiniteModule k H).obj M) from
        (leftDualForgetFiniteIso hS M).hom.hom.hom φ) m =
      leftDualEquiv k H M hS
        (forgetToModuleEquiv (leftDual hS M)
          (((forgetToFiniteModuleCompIso k H).hom.app (leftDual hS M)).hom φ))
        (forgetToModuleEquiv M (((forgetToFiniteModuleCompIso k H).hom.app M).hom m)) := by
  rw [leftDualForgetFiniteIso_hom_def]
  rfl

/-- Elementwise action of `leftDualForgetFiniteIso` on elements transported from `leftDual hS M`
and `M` along `(forgetToFiniteModuleCompIso k H).inv`. -/
theorem leftDualForgetFiniteIso_hom_invApp_apply (M : FiniteHopfModuleCat k H)
    (φ : leftDual hS M) (m : M) :
    (show Module.Dual k ((forgetToFiniteModule k H).obj M) from
        (leftDualForgetFiniteIso hS M).hom.hom.hom
          (((forgetToFiniteModuleCompIso k H).inv.app (leftDual hS M)).hom φ))
        (((forgetToFiniteModuleCompIso k H).inv.app M).hom m) =
      leftDualEquiv k H M hS φ m := by
  let φ' : (forgetToFiniteModule k H).obj (leftDual hS M) :=
    ((forgetToFiniteModuleCompIso k H).inv.app (leftDual hS M)).hom φ
  let m' : (forgetToFiniteModule k H).obj M :=
    ((forgetToFiniteModuleCompIso k H).inv.app M).hom m
  have hhom := congrArg
    (fun g : Module.Dual k ((forgetToFiniteModule k H).obj M) => g m')
    (leftDualForgetFiniteIso_hom_apply hS M φ')
  have hdual : (((forgetToFiniteModuleCompIso k H).app M).toLinearEquiv.dualMap
      (leftDualToDualLinearEquiv hS M
        (((forgetToFiniteModuleCompIso k H).hom.app (leftDual hS M)).hom φ'))) m' =
      (leftDualToDualLinearEquiv hS M
        (((forgetToFiniteModuleCompIso k H).hom.app (leftDual hS M)).hom φ'))
        (((forgetToFiniteModuleCompIso k H).app M).toLinearEquiv m') :=
    LinearEquiv.dualMap_apply _ _ _
  have h1 : ((forgetToFiniteModuleCompIso k H).hom.app (leftDual hS M)).hom φ' = φ := by
    have hid := congrArg (fun u : (forgetToModule k H).obj (leftDual hS M) ⟶
        (forgetToModule k H).obj (leftDual hS M) => u.hom φ)
      ((forgetToFiniteModuleCompIso k H).inv_hom_id_app (leftDual hS M))
    rw [ModuleCat.hom_comp, ModuleCat.hom_id] at hid
    exact hid
  have h2 : ((forgetToFiniteModuleCompIso k H).app M).toLinearEquiv m' = m := by
    have hid := congrArg (fun u : (forgetToModule k H).obj M ⟶
        (forgetToModule k H).obj M => u.hom m)
      ((forgetToFiniteModuleCompIso k H).inv_hom_id_app M)
    rw [ModuleCat.hom_comp, ModuleCat.hom_id] at hid
    exact hid
  exact hhom.trans (hdual.trans (by rw [h1, h2, leftDualToDualLinearEquiv_apply]))

/-- Elementwise inverse map of `leftDualForgetFiniteIso`. -/
@[simp]
theorem leftDualForgetFiniteIso_inv_apply (M : FiniteHopfModuleCat k H)
    (ψ : (ᘁ((forgetToFiniteModule k H).obj M) : FGModuleCat.{u} k)) :
    (leftDualForgetFiniteIso hS M).inv.hom.hom ψ =
      ((forgetToFiniteModuleCompIso k H).inv.app (leftDual hS M)).hom
        ((leftDualToDualLinearEquiv hS M).symm
          (((forgetToFiniteModuleCompIso k H).app M).toLinearEquiv.dualMap.symm
            (show Module.Dual k ((forgetToFiniteModule k H).obj M) from ψ))) := by
  rw [leftDualForgetFiniteIso_inv_def]
  rfl

/-- Compatibility between the categorical left evaluation in `FGModuleCat.{u} k` and
`leftDualEvaluation` in `FiniteHopfModuleCat k H` across `leftDualForgetFiniteIso`. -/
theorem leftDualEvaluation_forgetFinite_compat (M : FiniteHopfModuleCat k H)
    (m : M) (φ : leftDual hS M) :
    (ε_ (ᘁ((forgetToFiniteModule k H).obj M))
        ((forgetToFiniteModule k H).obj M)).hom.hom
      (A := ((forgetToFiniteModule k H).obj M).obj ⊗
        (ᘁ((forgetToFiniteModule k H).obj M)).obj)
      (B := 𝟙_ (ModuleCat.{u} k))
      ((((forgetToFiniteModuleCompIso k H).inv.app M).hom m) ⊗ₜ[k]
        ((leftDualForgetFiniteIso hS M).hom.hom.hom
          (((forgetToFiniteModuleCompIso k H).inv.app (leftDual hS M)).hom φ) :
          Module.Dual k ((forgetToFiniteModule k H).obj M))) =
      trivialEquiv k H ((leftDualEvaluation hS M).hom.hom (tmul k H m φ)) := by
  rw [FGModuleCat.leftEvaluation_apply, leftDualForgetFiniteIso_hom_invApp_apply,
    leftDualEvaluation_tmul, LinearEquiv.apply_symm_apply]

/-- Compatibility of `leftDualEvalIso hS M : M ≅ dual (leftDual hS M)` with
`FGModuleCat.dualEvalIso` on `(forgetToFiniteModule k H).obj M` through
`leftDualForgetFiniteIso hS M`. -/
theorem leftDualEvalIsoForgetFiniteCompat (M : FiniteHopfModuleCat k H)
    (m : M) (φ : leftDual hS M) :
    dualEquiv k H (leftDual hS M) ((leftDualEvalIso hS M).hom.hom.hom m) φ =
      ((FGModuleCat.dualEvalIso ((forgetToFiniteModule k H).obj M)).inv.hom.hom
          (((forgetToFiniteModuleCompIso k H).inv.app M).hom m))
        ((leftDualForgetFiniteIso hS M).hom.hom.hom
          (((forgetToFiniteModuleCompIso k H).inv.app (leftDual hS M)).hom φ)) := by
  have hL : (leftDualEvalIso hS M).hom.hom.hom m = leftDualEvalEquiv k H M hS m :=
    congrArg (fun f : M →ₗ[H] dual (leftDual hS M) => f m) (leftDualEvalIso_hom_hom hS M)
  have hL' : dualEquiv k H (leftDual hS M) ((leftDualEvalIso hS M).hom.hom.hom m) φ =
      leftDualEquiv k H M hS φ m := by
    rw [hL]
    exact dualEquiv_leftDualEvalEquiv_apply k H M hS m φ
  have hR : ((FGModuleCat.dualEvalIso ((forgetToFiniteModule k H).obj M)).inv.hom.hom
      (((forgetToFiniteModuleCompIso k H).inv.app M).hom m))
      ((leftDualForgetFiniteIso hS M).hom.hom.hom
        (((forgetToFiniteModuleCompIso k H).inv.app (leftDual hS M)).hom φ)) =
      leftDualEquiv k H M hS φ m := by
    rw [FGModuleCat.dualEvalIso_inv]
    change (Module.evalEquiv k ((forgetToFiniteModule k H).obj M)
      (((forgetToFiniteModuleCompIso k H).inv.app M).hom m))
      (show Module.Dual k ((forgetToFiniteModule k H).obj M) from
        (leftDualForgetFiniteIso hS M).hom.hom.hom
          (((forgetToFiniteModuleCompIso k H).inv.app (leftDual hS M)).hom φ)) = _
    rw [Module.evalEquiv_apply, Module.Dual.eval_apply, leftDualForgetFiniteIso_hom_invApp_apply]
  exact hL'.trans hR.symm

end ForgetfulLeftDual

section ZigzagAndMates

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]
  (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H))

/-- **First left-dual zigzag identity** in `simp`-normal form: contracting
`leftDualCoevaluation` with `leftDualEvaluation` on `leftDual hS M` yields the unitors. -/
@[scoped simp]
theorem leftDualEvaluation_coevaluation_zigzag_simp (M : FiniteHopfModuleCat k H) :
    (leftDualCoevaluation hS M ▷ leftDual hS M) ≫
        (α_ (leftDual hS M) M (leftDual hS M)).hom ≫
        (leftDual hS M ◁ leftDualEvaluation hS M) =
      (λ_ (leftDual hS M)).hom ≫ (ρ_ (leftDual hS M)).inv := by
  let := rigidCategory hS
  have h := ExactPairing.evaluation_coevaluation (ᘁM) M
  rw [rigidCategory_coevaluation, rigidCategory_evaluation] at h
  exact h

/-- **Second left-dual zigzag identity** in `simp`-normal form: contracting
`leftDualCoevaluation` with `leftDualEvaluation` on `M` yields the unitors. -/
@[scoped simp]
theorem coevaluation_leftDualEvaluation_zigzag_simp (M : FiniteHopfModuleCat k H) :
    (M ◁ leftDualCoevaluation hS M) ≫
        (α_ M (leftDual hS M) M).inv ≫
        (leftDualEvaluation hS M ▷ M) =
      (ρ_ M).hom ≫ (λ_ M).inv := by
  let := rigidCategory hS
  have h := ExactPairing.coevaluation_evaluation (ᘁM) M
  rw [rigidCategory_coevaluation, rigidCategory_evaluation] at h
  exact h

/-- Explicit finite-basis expansion of the left coevaluation on the unit element:
`η₁(1) = ∑ i, (b.coord i) ⊗ b i` for any finite `k`-basis `b` of `M`. -/
theorem leftDualCoevaluation_apply_coord_sum (M : FiniteHopfModuleCat k H)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι k M) :
    (leftDualCoevaluation hS M).hom.hom ((trivialEquiv k H).symm 1) =
      ∑ i : ι, tmul k H ((leftDualToDualLinearEquiv hS M).symm (b.coord i)) (b i) := by
  let Ψ : Tensor k H (leftDual hS M) M ≃ₗ[k] (M →ₗ[k] M) :=
    (tensorEquiv k H (leftDual hS M) M).trans <|
      (_root_.TensorProduct.congr (leftDualToDualLinearEquiv hS M)
        (LinearEquiv.refl k M)).trans <| dualTensorHomEquiv k M M
  apply Ψ.injective
  ext m
  have hzip := LinearMap.congr_fun
    (congrArg (fun g => (g ≫ (λ_ M).hom).hom.hom)
      (coevaluation_leftDualEvaluation_zigzag_simp hS M))
    (tmul k H m ((trivialEquiv k H).symm 1))
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hom_hom_comp, LinearMap.comp_apply,
    whiskerLeft_tmul, rightUnitor_hom_tmul, LinearEquiv.apply_symm_apply, one_smul] at hzip
  have eval_tmul_pair : ∀ (x : ↑(leftDual hS M ⊗ M : FiniteHopfModuleCat k H)),
      (λ_ M).hom.hom.hom ((leftDualEvaluation hS M ▷ M).hom.hom
        ((α_ M (leftDual hS M) M).inv.hom.hom (tmul k H m x))) = Ψ x m := by
    intro x
    induction x using Tensor.inductionOn (R := k) (H := H) (M := leftDual hS M) (N := M) with
    | hadd x y hx hy =>
      have hadd1 : (tmul k H m (x + y) : ↑(M ⊗ (leftDual hS M ⊗ M) : FiniteHopfModuleCat k H)) =
          (tmul k H m x : ↑(M ⊗ (leftDual hS M ⊗ M) : FiniteHopfModuleCat k H)) +
          (tmul k H m y : ↑(M ⊗ (leftDual hS M ⊗ M) : FiniteHopfModuleCat k H)) :=
        tmul_add k H m x y
      have step : (λ_ M).hom.hom.hom ((leftDualEvaluation hS M ▷ M).hom.hom
          ((α_ M (leftDual hS M) M).inv.hom.hom (tmul k H m (x + y)))) =
          (λ_ M).hom.hom.hom ((leftDualEvaluation hS M ▷ M).hom.hom
            ((α_ M (leftDual hS M) M).inv.hom.hom (tmul k H m x))) +
          (λ_ M).hom.hom.hom ((leftDualEvaluation hS M ▷ M).hom.hom
            ((α_ M (leftDual hS M) M).inv.hom.hom (tmul k H m y))) := by
        rw [hadd1, map_add, map_add, map_add]
      rw [step, map_add, LinearMap.add_apply, hx, hy]
    | htmul φ n =>
      have h1 : (α_ M (leftDual hS M) M).inv.hom.hom
          (tmul k H m (tmul k H φ n : ↑(leftDual hS M ⊗ M : FiniteHopfModuleCat k H))) =
          tmul k H (tmul k H m φ : ↑(M ⊗ leftDual hS M : FiniteHopfModuleCat k H)) n :=
        associator_inv_tmul m φ n
      have h2 : (leftDualEvaluation hS M ▷ M).hom.hom
          (tmul k H (tmul k H m φ : ↑(M ⊗ leftDual hS M : FiniteHopfModuleCat k H)) n) =
          tmul k H ((leftDualEvaluation hS M).hom.hom (tmul k H m φ)) n :=
        whiskerRight_tmul (leftDualEvaluation hS M)
          (tmul k H m φ : ↑(M ⊗ leftDual hS M : FiniteHopfModuleCat k H)) n
      have h12 : (leftDualEvaluation hS M ▷ M).hom.hom
          ((α_ M (leftDual hS M) M).inv.hom.hom (tmul k H m (tmul k H φ n))) =
          tmul k H ((leftDualEvaluation hS M).hom.hom (tmul k H m φ)) n :=
        (congrArg (leftDualEvaluation hS M ▷ M).hom.hom h1).trans h2
      rw [h12, leftDualEvaluation_tmul, leftUnitor_hom_tmul, LinearEquiv.apply_symm_apply]
      change leftDualEquiv k H M hS φ m • n = Ψ (tmul k H φ n) m
      simp [Ψ, dualTensorHomEquiv_tmul]
  have hlhs : Ψ ((leftDualCoevaluation hS M).hom.hom ((trivialEquiv k H).symm 1)) m = m := by
    rw [← eval_tmul_pair, hzip]
  have hrhs : Ψ (∑ i : ι,
      tmul k H ((leftDualToDualLinearEquiv hS M).symm (b.coord i)) (b i)) m = m := by
    simp only [Ψ, map_sum, LinearEquiv.trans_apply, tensorEquiv_tmul,
      _root_.TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      leftDualToDualLinearEquiv_symm_apply_apply, LinearMap.coe_sum, Finset.sum_apply,
      dualTensorHomEquiv_tmul]
    exact b.sum_repr m
  exact hlhs.trans hrhs.symm

/-- Explicit finite-basis expansion of the left coevaluation on the unit element using
`b.dualBasis`: `η₁(1) = ∑ i, (b.dualBasis i) ⊗ b i`. -/
theorem leftDualCoevaluation_apply_basis_sum (M : FiniteHopfModuleCat k H)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k M) :
    (leftDualCoevaluation hS M).hom.hom ((trivialEquiv k H).symm 1) =
      ∑ i : ι, tmul k H ((leftDualToDualLinearEquiv hS M).symm (b.dualBasis i)) (b i) := by
  have hdb : ∀ i : ι, b.dualBasis i = b.coord i := fun i =>
    LinearMap.ext fun m => by rw [Module.Basis.coe_dualBasis]
  simp_rw [hdb]
  exact leftDualCoevaluation_apply_coord_sum hS M b

/-- Explicit coevaluation formula on the unit element using Mathlib's canonical vector-space
basis `Module.Basis.ofVectorSpace k M`. -/
theorem leftDualCoevaluation_apply_one (M : FiniteHopfModuleCat k H) :
    (leftDualCoevaluation hS M).hom.hom ((trivialEquiv k H).symm 1) =
      ∑ i : Module.Basis.ofVectorSpaceIndex k M,
        tmul k H ((leftDualToDualLinearEquiv hS M).symm
          ((Module.Basis.ofVectorSpace k M).coord i))
          (Module.Basis.ofVectorSpace k M i) :=
  leftDualCoevaluation_apply_coord_sum hS M (Module.Basis.ofVectorSpace k M)

/-- Elementwise evaluation of the first snake contraction on `1 ⊗ φ` yields `φ ⊗ 1`. -/
theorem leftDualEvaluation_coevaluation_zigzag_apply (M : FiniteHopfModuleCat k H)
    (φ : leftDual hS M) :
    ((leftDualCoevaluation hS M ▷ leftDual hS M) ≫
        (α_ (leftDual hS M) M (leftDual hS M)).hom ≫
        (leftDual hS M ◁ leftDualEvaluation hS M)).hom.hom
      (tmul k H ((trivialEquiv k H).symm 1) φ) =
      tmul k H φ ((trivialEquiv k H).symm 1) := by
  rw [leftDualEvaluation_coevaluation_zigzag_simp, hom_hom_comp, LinearMap.comp_apply,
    leftUnitor_hom_tmul, LinearEquiv.apply_symm_apply, one_smul, rightUnitor_inv_apply]

/-- Elementwise evaluation of the second snake contraction on `m ⊗ 1` yields `1 ⊗ m`. -/
theorem coevaluation_leftDualEvaluation_zigzag_apply (M : FiniteHopfModuleCat k H) (m : M) :
    ((M ◁ leftDualCoevaluation hS M) ≫
        (α_ M (leftDual hS M) M).inv ≫
        (leftDualEvaluation hS M ▷ M)).hom.hom
      (tmul k H m ((trivialEquiv k H).symm 1)) =
      tmul k H ((trivialEquiv k H).symm 1) m := by
  rw [coevaluation_leftDualEvaluation_zigzag_simp, hom_hom_comp, LinearMap.comp_apply,
    rightUnitor_hom_tmul, LinearEquiv.apply_symm_apply, one_smul, leftUnitor_inv_apply]

/-- Basis-sum contraction on a functional `φ : leftDual hS M`:
`∑ i, φ(b i) • (b i)^* = φ`. -/
theorem leftDualCoevaluation_sum_contract_left (M : FiniteHopfModuleCat k H)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k M)
    (φ : leftDual hS M) :
    ∑ i : ι, leftDualToDualLinearEquiv hS M φ (b i) •
        (leftDualToDualLinearEquiv hS M).symm (b.dualBasis i) = φ := by
  apply (leftDualToDualLinearEquiv hS M).injective
  ext m
  simp only [map_sum, map_smul, LinearMap.coe_sum, LinearMap.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  have hsub : ∀ i : ι,
      leftDualToDualLinearEquiv hS M φ (b i) *
        leftDualToDualLinearEquiv hS M ((leftDualToDualLinearEquiv hS M).symm (b.dualBasis i)) m =
        leftDualToDualLinearEquiv hS M φ (b.coord i m • b i) := fun i => by
    rw [leftDualToDualLinearEquiv_symm_apply_apply, Module.Basis.coe_dualBasis, map_smul,
      smul_eq_mul, mul_comm]
  simp_rw [hsub]
  rw [← map_sum, show (∑ x, b.coord x m • b x) = m from b.sum_repr m]

/-- Basis-sum contraction on a vector `m : M`: `∑ i, (b i)^*(m) • b i = m`. -/
theorem leftDualCoevaluation_sum_contract_right (M : FiniteHopfModuleCat k H)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k M) (m : M) :
    ∑ i : ι, leftDualToDualLinearEquiv hS M
        ((leftDualToDualLinearEquiv hS M).symm (b.dualBasis i)) m • b i = m := by
  have hsub : ∀ i : ι,
      leftDualToDualLinearEquiv hS M
        ((leftDualToDualLinearEquiv hS M).symm (b.dualBasis i)) m • b i =
        b.coord i m • b i := fun i => by
    rw [leftDualToDualLinearEquiv_symm_apply_apply, Module.Basis.coe_dualBasis]
  simp_rw [hsub]
  exact b.sum_repr m

/-- Left non-degeneracy of `leftDualEvaluation`: every nonzero `m : M` pairs non-trivially with
some `φ : leftDual hS M`. -/
theorem leftDualEvaluation_left_nondegenerate (M : FiniteHopfModuleCat k H)
    {m : M} (hm : m ≠ 0) :
    ∃ φ : leftDual hS M, (leftDualEvaluation hS M).hom.hom (tmul k H m φ) ≠ 0 := by
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero k hm
  refine ⟨(leftDualToDualLinearEquiv hS M).symm ψ, ?_⟩
  rw [leftDualEvaluation_tmul, ← leftDualToDualLinearEquiv_apply,
    leftDualToDualLinearEquiv_symm_apply_apply]
  intro h0
  exact hψ ((trivialEquiv k H).symm.injective (h0.trans (map_zero _).symm))

/-- Right non-degeneracy of `leftDualEvaluation`: every nonzero `φ : leftDual hS M` pairs
non-trivially with some `m : M`. -/
theorem leftDualEvaluation_right_nondegenerate (M : FiniteHopfModuleCat k H)
    {φ : leftDual hS M} (hφ : φ ≠ 0) :
    ∃ m : M, (leftDualEvaluation hS M).hom.hom (tmul k H m φ) ≠ 0 := by
  have hne : leftDualToDualLinearEquiv hS M φ ≠ 0 := fun h0 =>
    hφ ((leftDualToDualLinearEquiv hS M).injective (h0.trans (map_zero _).symm))
  obtain ⟨m, hm⟩ : ∃ m : M, leftDualToDualLinearEquiv hS M φ m ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (LinearMap.ext hall)
  refine ⟨m, ?_⟩
  rw [leftDualEvaluation_tmul, ← leftDualToDualLinearEquiv_apply]
  intro h0
  exact hm ((trivialEquiv k H).symm.injective (h0.trans (map_zero _).symm))

/-- On any nontrivial finite Hopf module, `leftDualEvaluation hS M` is a nonzero morphism. -/
theorem leftDualEvaluation_ne_zero (M : FiniteHopfModuleCat k H) [Nontrivial M] :
    leftDualEvaluation hS M ≠ 0 := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  obtain ⟨φ, hφ⟩ := leftDualEvaluation_left_nondegenerate hS M hm
  intro h0
  apply hφ
  have := congrArg (fun u : M ⊗ leftDual hS M ⟶ 𝟙_ (FiniteHopfModuleCat k H) =>
    u.hom.hom (tmul k H m φ)) h0
  exact this

/-- Explicit left adjoint mate of `f : M ⟶ N`, constructed directly by transposing `f` onto the
inverse-antipode contragredients. -/
def leftDualMate {M N : FiniteHopfModuleCat k H} (f : M ⟶ N) :
    leftDual hS N ⟶ leftDual hS M :=
  let g : (leftDual hS N : Type u) →ₗ[H] (leftDual hS M : Type u) :=
    { toFun := fun φ =>
        (leftDualToDualLinearEquiv hS M).symm
          ((f.hom.hom.restrictScalars k).dualMap (leftDualToDualLinearEquiv hS N φ))
      map_add' := fun φ ψ => by
        rw [map_add, map_add, map_add]
      map_smul' := fun a φ => by
        apply (leftDualToDualLinearEquiv hS M).injective
        refine LinearMap.ext fun m => ?_
        rw [leftDualToDualLinearEquiv_smul_apply, leftDualToDualLinearEquiv_symm_apply_apply,
          leftDualToDualLinearEquiv_symm_apply_apply, LinearMap.dualMap_apply,
          LinearMap.dualMap_apply, LinearMap.restrictScalars_apply,
          LinearMap.restrictScalars_apply, leftDualToDualLinearEquiv_smul_apply,
          f.hom.hom.map_smul]
        rfl }
  ObjectProperty.homMk (ModuleCat.ofHom g)

/-- Definitional action of `leftDualMate hS f` on a functional `φ : leftDual hS N`. -/
theorem leftDualMate_hom_hom_apply {M N : FiniteHopfModuleCat k H} (f : M ⟶ N)
    (φ : leftDual hS N) :
    (leftDualMate hS f).hom.hom φ =
      (leftDualToDualLinearEquiv hS M).symm
        ((f.hom.hom.restrictScalars k).dualMap (leftDualToDualLinearEquiv hS N φ)) := by
  unfold leftDualMate
  rfl

/-- Elementwise action of `leftDualMate hS f` under `leftDualEquiv`. -/
@[simp]
theorem leftDualEquiv_leftDualMate_apply {M N : FiniteHopfModuleCat k H} (f : M ⟶ N)
    (φ : leftDual hS N) (m : M) :
    leftDualEquiv k H M hS ((leftDualMate hS f).hom.hom φ) m =
      leftDualEquiv k H N hS φ (f.hom.hom m) := by
  rw [leftDualMate_hom_hom_apply, ← leftDualToDualLinearEquiv_apply,
    leftDualToDualLinearEquiv_symm_apply_apply, LinearMap.dualMap_apply,
    LinearMap.restrictScalars_apply, leftDualToDualLinearEquiv_apply]

/-- `leftDualMate` preserves identities. -/
@[simp]
theorem leftDualMate_id (M : FiniteHopfModuleCat k H) :
    leftDualMate hS (𝟙 M) = 𝟙 (leftDual hS M) := by
  refine hom_ext (LinearMap.ext fun φ => (leftDualEquiv k H M hS).injective
    (LinearMap.ext fun m => ?_))
  rw [leftDualEquiv_leftDualMate_apply, hom_hom_id, LinearMap.id_apply, hom_hom_id,
    LinearMap.id_apply]

/-- `leftDualMate` reverses composition. -/
@[simp]
theorem leftDualMate_comp {M N P : FiniteHopfModuleCat k H} (f : M ⟶ N) (g : N ⟶ P) :
    leftDualMate hS (f ≫ g) = leftDualMate hS g ≫ leftDualMate hS f := by
  refine hom_ext (LinearMap.ext fun φ => (leftDualEquiv k H M hS).injective
    (LinearMap.ext fun m => ?_))
  rw [leftDualEquiv_leftDualMate_apply, hom_hom_comp, LinearMap.comp_apply,
    hom_hom_comp, LinearMap.comp_apply, leftDualEquiv_leftDualMate_apply,
    leftDualEquiv_leftDualMate_apply]

/-- Under `rigidCategory hS`, the categorical left adjoint mate `ᘁf` coincides with
`leftDualMate hS f`. -/
theorem leftDualMate_eq_leftAdjointMate {M N : FiniteHopfModuleCat k H} (f : M ⟶ N) :
    let := rigidCategory hS
    leftDualMate hS f = ᘁf := by
  let := rigidCategory hS
  apply (cancel_mono (ρ_ (ᘁM)).inv).mp
  rw [← tensorLeftHomEquiv_whiskerRight_comp_evaluation]
  apply (tensorLeftHomEquiv (ᘁN) (ᘁM) M (𝟙_ (FiniteHopfModuleCat k H))).symm.injective
  rw [Equiv.symm_apply_apply]
  refine tensor_ext fun m φ => ?_
  let ψ : (ᘁM : FiniteHopfModuleCat k H) := (leftDualMate hS f).hom.hom φ
  let r1 : (𝟙_ (FiniteHopfModuleCat k H) : FiniteHopfModuleCat k H) := (trivialEquiv k H).symm 1
  let h1 := associator_inv_tmul m ψ r1
  let h2 := whiskerRight_tmul (leftDualEvaluation hS M) (tmul k H m ψ : ↑(M ⊗ leftDual hS M)) r1
  have hEval : (leftDualEvaluation hS M).hom.hom (tmul k H m ψ) =
      (trivialEquiv k H).symm (leftDualEquiv k H N hS φ (f.hom.hom m)) :=
    (leftDualEvaluation_tmul hS M m ψ).trans
      (congrArg (trivialEquiv k H).symm (leftDualEquiv_leftDualMate_apply hS f φ m))
  let h12 := (congrArg (leftDualEvaluation hS M ▷ 𝟙_ (FiniteHopfModuleCat k H)).hom.hom h1).trans
    (h2.trans (congrArg (fun r => tmul k H r r1) hEval))
  have hL : ((tensorLeftHomEquiv (ᘁN) (ᘁM) M (𝟙_ (FiniteHopfModuleCat k H))).symm
      (leftDualMate hS f ≫ (ρ_ (ᘁM)).inv)).hom.hom (tmul k H m φ) =
      (trivialEquiv k H).symm (leftDualEquiv k H N hS φ (f.hom.hom m)) := by
    simp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk, hom_hom_comp, LinearMap.comp_apply,
      rigidCategory_evaluation, whiskerLeft_tmul, rightUnitor_inv_apply]
    refine (congrArg (λ_ (𝟙_ (FiniteHopfModuleCat k H))).hom.hom.hom h12).trans ?_
    rw [leftUnitor_hom_tmul]
    apply (trivialEquiv k H).injective
    rw [map_smul, smul_eq_mul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      mul_one]
  have hR : (f ▷ (ᘁN : FiniteHopfModuleCat k H) ≫
        ε_ (ᘁN : FiniteHopfModuleCat k H) N).hom.hom (tmul k H m φ) =
      (trivialEquiv k H).symm (leftDualEquiv k H N hS φ (f.hom.hom m)) := by
    rw [rigidCategory_evaluation, hom_hom_comp, LinearMap.comp_apply, whiskerRight_tmul]
    exact leftDualEvaluation_tmul hS N (f.hom.hom m) φ
  exact hL.trans hR.symm

/-- Elementwise action of the categorical left adjoint mate `ᘁf` under `rigidCategory hS`. -/
@[scoped simp]
theorem leftDualEquiv_leftAdjointMate_apply {M N : FiniteHopfModuleCat k H} (f : M ⟶ N)
    (φ : leftDual hS N) (m : M) :
    let := rigidCategory hS
    leftDualEquiv k H M hS ((ᘁf).hom.hom φ) m = leftDualEquiv k H N hS φ (f.hom.hom m) := by
  intro inst
  have h : (ᘁf) = leftDualMate hS f := (leftDualMate_eq_leftAdjointMate hS f).symm
  exact (congrArg (fun g : leftDual hS N ⟶ leftDual hS M =>
    leftDualEquiv k H M hS (g.hom.hom φ) m) h).trans
    (leftDualEquiv_leftDualMate_apply hS f φ m)

/-- Naturality of `leftDualForgetFiniteIso` with respect to left adjoint mates in
`FiniteHopfModuleCat k H` and `FGModuleCat.{u} k`. -/
theorem leftDualForgetFiniteIso_naturality {M N : FiniteHopfModuleCat k H} (f : M ⟶ N) :
    let := TauCeti.FiniteHopfModuleCat.rigidCategory hS
    (forgetToFiniteModule k H).map (ᘁf) ≫ (leftDualForgetFiniteIso hS M).hom =
      (leftDualForgetFiniteIso hS N).hom ≫ ᘁ((forgetToFiniteModule k H).map f) := by
  let := TauCeti.FiniteHopfModuleCat.rigidCategory hS
  refine FGModuleCat.hom_ext (LinearMap.ext fun φ => LinearMap.ext fun m => ?_)
  let m' : M := forgetToModuleEquiv M (((forgetToFiniteModuleCompIso k H).hom.app M).hom m)
  let φ' : leftDual hS N :=
    forgetToModuleEquiv (leftDual hS N)
      (((forgetToFiniteModuleCompIso k H).hom.app (leftDual hS N)).hom φ)
  have hmate : leftDualEquiv k H M hS ((ᘁf).hom.hom φ') m' =
      leftDualEquiv k H N hS φ' (f.hom.hom m') :=
    leftDualEquiv_leftAdjointMate_apply hS f φ' m'
  have hnatL : forgetToModuleEquiv (leftDual hS M)
      (((forgetToFiniteModuleCompIso k H).hom.app (leftDual hS M)).hom
        (((forgetToFiniteModule k H).map (ᘁf)).hom.hom φ)) = (ᘁf).hom.hom φ' := by
    let g : leftDual hS N ⟶ leftDual hS M := ᘁf
    have hmap : ((forgetToFiniteModule k H).map (ᘁf)).hom =
        eqToHom (forgetToFiniteModule_obj_obj k H (leftDual hS N)) ≫
          (forgetToModule k H).map g ≫
          eqToHom (forgetToFiniteModule_obj_obj k H (leftDual hS M)).symm :=
      forgetToFiniteModule_map_hom k H g
    have hcomp : (((forgetToFiniteModule k H).map (ᘁf)).hom ≫
        (forgetToFiniteModuleCompIso k H).hom.app (leftDual hS M)) =
        (forgetToFiniteModuleCompIso k H).hom.app (leftDual hS N) ≫
          (forgetToModule k H).map g := by
      rw [hmap, forgetToFiniteModuleCompIso_hom_app, forgetToFiniteModuleCompIso_hom_app]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have h := congrArg (fun u : ((forgetToFiniteModule k H).obj (leftDual hS N)).obj ⟶
        (forgetToModule k H).obj (leftDual hS M) =>
        forgetToModuleEquiv (leftDual hS M) (u.hom φ)) hcomp
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp,
      LinearMap.comp_apply] at h
    exact h
  have hnatR : forgetToModuleEquiv N
      (((forgetToFiniteModuleCompIso k H).hom.app N).hom
        (((forgetToFiniteModule k H).map f).hom.hom m)) = f.hom.hom m' := by
    have hnat := (forgetToFiniteModuleCompIso k H).hom.naturality f
    rw [Functor.comp_map, FGModuleCat.forget₂_map] at hnat
    have h := congrArg (fun u : ((forgetToFiniteModule k H).obj M).obj ⟶
        (forgetToModule k H).obj N => forgetToModuleEquiv N (u.hom m)) hnat
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp,
      LinearMap.comp_apply] at h
    exact h
  have hlhs : (show Module.Dual k ((forgetToFiniteModule k H).obj M) from
      ((forgetToFiniteModule k H).map (ᘁf) ≫
        (leftDualForgetFiniteIso hS M).hom).hom.hom φ) m =
      leftDualEquiv k H M hS ((ᘁf).hom.hom φ') m' := by
    rw [FGModuleCat.hom_hom_comp, LinearMap.comp_apply, leftDualForgetFiniteIso_hom_eval, hnatL]
  have hrhs : (show Module.Dual k ((forgetToFiniteModule k H).obj M) from
      ((leftDualForgetFiniteIso hS N).hom ≫
        ᘁ((forgetToFiniteModule k H).map f)).hom.hom φ) m =
      leftDualEquiv k H N hS φ' (f.hom.hom m') := by
    rw [FGModuleCat.hom_hom_comp, LinearMap.comp_apply, FGModuleCat.leftAdjointMate_hom,
      LinearMap.dualMap_apply, leftDualForgetFiniteIso_hom_eval, hnatR]
  exact hlhs.trans (hmate.trans hrhs.symm)

/-- Unified compatibility of `leftDual` under `forgetToFiniteModule`: exact `k`-dimension
preservation, left-evaluation pairing compatibility under `leftDualForgetFiniteIso`, and
naturality with respect to left adjoint mates. -/
theorem finiteHopfModule_leftDual_forgetFinite_compat (M : FiniteHopfModuleCat k H) :
    Module.finrank k ((forgetToFiniteModule k H).obj (leftDual hS M)) =
        Module.finrank k ((forgetToFiniteModule k H).obj M) ∧
      (∀ (m : M) (φ : leftDual hS M),
        (ε_ (ᘁ((forgetToFiniteModule k H).obj M))
            ((forgetToFiniteModule k H).obj M)).hom.hom
          (A := ((forgetToFiniteModule k H).obj M).obj ⊗
            (ᘁ((forgetToFiniteModule k H).obj M)).obj)
          (B := 𝟙_ (ModuleCat.{u} k))
          ((((forgetToFiniteModuleCompIso k H).inv.app M).hom m) ⊗ₜ[k]
            ((leftDualForgetFiniteIso hS M).hom.hom.hom
              (((forgetToFiniteModuleCompIso k H).inv.app (leftDual hS M)).hom φ) :
              Module.Dual k ((forgetToFiniteModule k H).obj M))) =
          trivialEquiv k H ((leftDualEvaluation hS M).hom.hom (tmul k H m φ))) ∧
      (∀ {N : FiniteHopfModuleCat k H} (f : M ⟶ N),
        let := TauCeti.FiniteHopfModuleCat.rigidCategory hS
        (forgetToFiniteModule k H).map (ᘁf) ≫ (leftDualForgetFiniteIso hS M).hom =
          (leftDualForgetFiniteIso hS N).hom ≫ ᘁ((forgetToFiniteModule k H).map f)) :=
  ⟨forgetToFiniteModule_leftDual_finrank_eq hS M,
   fun m φ => leftDualEvaluation_forgetFinite_compat hS M m φ,
   fun f => leftDualForgetFiniteIso_naturality hS f⟩

/-- Naturality of `leftDualEvalIso hS` with respect to `f` and the double mate `(ᘁf)ᘁ`. -/
theorem leftDualEvalIso_hom_naturality {M N : FiniteHopfModuleCat k H} (f : M ⟶ N) :
    let := rigidCategory hS
    f ≫ (leftDualEvalIso hS N).hom = (leftDualEvalIso hS M).hom ≫ (ᘁf)ᘁ := by
  let := rigidCategory hS
  refine hom_ext (LinearMap.ext fun m => (dualEquiv k H (leftDual hS N)).injective
    (LinearMap.ext fun φ => ?_))
  change dualEquiv k H (leftDual hS N) ((leftDualEvalIso hS N).hom.hom.hom (f.hom.hom m)) φ =
    dualEquiv k H (leftDual hS N)
      (((ᘁf)ᘁ).hom.hom ((leftDualEvalIso hS M).hom.hom.hom m)) φ
  rw [dualEquiv_rightAdjointMate_apply, leftDualEvalIso_hom_hom, leftDualEvalIso_hom_hom]
  have hL : dualEquiv k H (leftDual hS N) (leftDualEvalEquiv k H N hS (f.hom.hom m)) φ =
      leftDualEquiv k H N hS φ (f.hom.hom m) :=
    dualEquiv_leftDualEvalEquiv_apply k H N hS (f.hom.hom m) φ
  have hR : dualEquiv k H (leftDual hS M) (leftDualEvalEquiv k H M hS m) ((ᘁf).hom.hom φ) =
      leftDualEquiv k H M hS ((ᘁf).hom.hom φ) m :=
    dualEquiv_leftDualEvalEquiv_apply k H M hS m ((ᘁf).hom.hom φ)
  exact hL.trans ((leftDualEquiv_leftAdjointMate_apply hS f φ m).symm.trans hR.symm)

/-- Naturality of `leftDualEvalIso hS` written with `leftDualMate hS f`. -/
theorem leftDualEvalIso_hom_naturality_leftDualMate {M N : FiniteHopfModuleCat k H} (f : M ⟶ N) :
    f ≫ (leftDualEvalIso hS N).hom = (leftDualEvalIso hS M).hom ≫ (leftDualMate hS f)ᘁ := by
  let := rigidCategory hS
  rw [leftDualMate_eq_leftAdjointMate hS f]
  exact leftDualEvalIso_hom_naturality hS f

end ZigzagAndMates

section ClosedStructureAndCurrying

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]
  (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H))

/-- Explicit closed structure on `M : FiniteHopfModuleCat k H` built from `rigidCategory hS`,
with internal-hom functor `leftDual hS M ⊗ -`. Not a global instance. -/
@[expose, instance_reducible]
def closedOfLeftDual (M : FiniteHopfModuleCat k H) : Closed M :=
  let := rigidCategory hS
  closedOfHasLeftDual M

/-- Explicit monoidal closed structure on `FiniteHopfModuleCat k H` obtained from left duals
`leftDual hS M`. Not a global instance. -/
@[expose, instance_reducible]
def monoidalClosedOfLeftDuals : MonoidalClosed (FiniteHopfModuleCat k H) where
  closed M := closedOfLeftDual hS M

/-- The right adjoint attached to `closedOfLeftDual hS M` is `tensorLeft (leftDual hS M)`. -/
theorem closedOfLeftDual_rightAdj_eq (M : FiniteHopfModuleCat k H) :
    (closedOfLeftDual hS M).rightAdj = tensorLeft (leftDual hS M) :=
  rfl

/-- The adjunction attached to `closedOfLeftDual hS M` is `tensorLeftAdjunction`. -/
theorem closedOfLeftDual_adj_eq (M : FiniteHopfModuleCat k H) :
    let := rigidCategory hS
    (closedOfLeftDual hS M).adj = tensorLeftAdjunction (ᘁM) M :=
  rfl

/-- The `closed` field of `monoidalClosedOfLeftDuals hS` is `closedOfLeftDual hS`. -/
theorem monoidalClosedOfLeftDuals_closed_eq (M : FiniteHopfModuleCat k H) :
    (monoidalClosedOfLeftDuals hS).closed M = closedOfLeftDual hS M :=
  rfl

/-- For any `[Closed M]` structure on `FiniteHopfModuleCat k H`, `TauCeti.ihomIsoTensorLeft`
identifies `(M ⟶[FiniteHopfModuleCat k H] N)` with `leftDual hS M ⊗ N`. -/
def ihomObjIsoLeftDualTensorOfClosed (M N : FiniteHopfModuleCat k H) [Closed M] :
    (M ⟶[FiniteHopfModuleCat k H] N) ≅ leftDual hS M ⊗ N :=
  let := rigidCategory hS
  (TauCeti.ihomIsoTensorLeft (ᘁM) M).app N

/-- Isomorphism `(M ⟶[FiniteHopfModuleCat k H] N) ≅ leftDual hS M ⊗ N` for the canonical
left-dual closed structure `monoidalClosedOfLeftDuals hS`. -/
def ihomObjIsoLeftDualTensor (M N : FiniteHopfModuleCat k H) :
    let := monoidalClosedOfLeftDuals hS
    (M ⟶[FiniteHopfModuleCat k H] N) ≅ leftDual hS M ⊗ N :=
  let := monoidalClosedOfLeftDuals hS
  ihomObjIsoLeftDualTensorOfClosed hS M N

/-- Definitional formula for `ihomObjIsoLeftDualTensor`. -/
theorem ihomObjIsoLeftDualTensor_def (M N : FiniteHopfModuleCat k H) :
    let := monoidalClosedOfLeftDuals hS
    let := rigidCategory hS
    ihomObjIsoLeftDualTensor hS M N = (TauCeti.ihomIsoTensorLeft (ᘁM) M).app N := by
  unfold ihomObjIsoLeftDualTensor ihomObjIsoLeftDualTensorOfClosed
  rfl

/-- Under `ihomObjIsoLeftDualTensor`, internal-hom evaluation becomes `leftDualEvaluation`
contracted with the left factor. -/
theorem whiskerLeft_ihomObjIsoLeftDualTensor_inv_comp_ev (M N : FiniteHopfModuleCat k H) :
    let := monoidalClosedOfLeftDuals hS
    M ◁ (ihomObjIsoLeftDualTensor hS M N).inv ≫ (ihom.ev M).app N =
      (α_ M (leftDual hS M) N).inv ≫ leftDualEvaluation hS M ▷ N ≫ (λ_ N).hom := by
  let := monoidalClosedOfLeftDuals hS
  let := rigidCategory hS
  rw [ihomObjIsoLeftDualTensor_def, ← rigidCategory_evaluation (hS := hS) M]
  exact TauCeti.whiskerLeft_ihomIsoTensorLeft_inv_app_comp_ev (D := ᘁM) (Y := M) N

/-- For any `[Closed M]` structure, `TauCeti.ihomUnitIso` identifies
`(M ⟶[FiniteHopfModuleCat k H] 𝟙_ _)` with `leftDual hS M`. -/
def ihomUnitIsoLeftDualOfClosed (M : FiniteHopfModuleCat k H) [Closed M] :
    (M ⟶[FiniteHopfModuleCat k H] 𝟙_ (FiniteHopfModuleCat k H)) ≅ leftDual hS M :=
  let := rigidCategory hS
  TauCeti.ihomUnitIso (ᘁM) M

/-- Isomorphism `(M ⟶[FiniteHopfModuleCat k H] 𝟙_ _) ≅ leftDual hS M` for the canonical
left-dual closed structure `monoidalClosedOfLeftDuals hS`. -/
def ihomUnitIsoLeftDual (M : FiniteHopfModuleCat k H) :
    let := monoidalClosedOfLeftDuals hS
    (M ⟶[FiniteHopfModuleCat k H] 𝟙_ (FiniteHopfModuleCat k H)) ≅ leftDual hS M :=
  let := monoidalClosedOfLeftDuals hS
  ihomUnitIsoLeftDualOfClosed hS M

/-- Definitional formula for `ihomUnitIsoLeftDual`. -/
theorem ihomUnitIsoLeftDual_def (M : FiniteHopfModuleCat k H) :
    let := monoidalClosedOfLeftDuals hS
    let := rigidCategory hS
    ihomUnitIsoLeftDual hS M = TauCeti.ihomUnitIso (ᘁM) M := by
  unfold ihomUnitIsoLeftDual ihomUnitIsoLeftDualOfClosed
  rfl

/-- Compatibility of `(ihom.ev M).app (𝟙_ _)` with `leftDualEvaluation hS M` via
`ihomUnitIsoLeftDual`. -/
theorem whiskerLeft_ihomUnitIsoLeftDual_inv_comp_ev (M : FiniteHopfModuleCat k H) :
    let := monoidalClosedOfLeftDuals hS
    M ◁ (ihomUnitIsoLeftDual hS M).inv ≫ (ihom.ev M).app (𝟙_ (FiniteHopfModuleCat k H)) =
      leftDualEvaluation hS M := by
  let := monoidalClosedOfLeftDuals hS
  let := rigidCategory hS
  rw [ihomUnitIsoLeftDual_def, ← rigidCategory_evaluation (hS := hS) M]
  exact TauCeti.whiskerLeft_ihomUnitIso_inv_comp_ev (ᘁM) M

/-- `(ihomUnitIsoLeftDual hS M).inv` is the currying of `leftDualEvaluation hS M`. -/
theorem ihomUnitIsoLeftDual_inv_eq_curry (M : FiniteHopfModuleCat k H) :
    let := monoidalClosedOfLeftDuals hS
    (ihomUnitIsoLeftDual hS M).inv = MonoidalClosed.curry (leftDualEvaluation hS M) := by
  let := monoidalClosedOfLeftDuals hS
  let := rigidCategory hS
  rw [ihomUnitIsoLeftDual_def, ← rigidCategory_evaluation (hS := hS) M]
  exact TauCeti.ihomUnitIso_inv (ᘁM) M

/-- Pairing morphisms `f : A ⟶ M` and `g : B ⟶ leftDual hS M` against `(ihom.ev M).app (𝟙_ _)`
agrees with pairing against `leftDualEvaluation hS M`. -/
theorem tensorHom_ihomUnitIsoLeftDual_inv_comp_ev {A B : FiniteHopfModuleCat k H}
    (M : FiniteHopfModuleCat k H) (f : A ⟶ M) (g : B ⟶ leftDual hS M) :
    let := monoidalClosedOfLeftDuals hS
    (f ⊗ₘ (g ≫ (ihomUnitIsoLeftDual hS M).inv)) ≫
        (ihom.ev M).app (𝟙_ (FiniteHopfModuleCat k H)) =
      (f ⊗ₘ g) ≫ leftDualEvaluation hS M := by
  let := monoidalClosedOfLeftDuals hS
  let := rigidCategory hS
  rw [ihomUnitIsoLeftDual_def, ← rigidCategory_evaluation (hS := hS) M]
  exact TauCeti.tensorHom_ihomUnitIso_inv_comp_ev (ᘁM) M f g

/-- Realization of `dualTensorHomEquiv` for the inverse-antipode contragredient:
`(LeftDual k H M hS ⊗[k] N) ≃ₗ[k] (M →ₗ[k] N)`. -/
def leftDualTensorHomLinearEquiv (M N : FiniteHopfModuleCat k H) :
    (LeftDual k H M hS ⊗[k] N) ≃ₗ[k] (M →ₗ[k] N) :=
  (_root_.TensorProduct.congr (leftDualEquiv k H M hS) (LinearEquiv.refl k N)).trans
    (dualTensorHomEquiv k M N)

/-- Definitional factorization of `leftDualTensorHomLinearEquiv` via `dualTensorHomEquiv`. -/
theorem leftDualTensorHomLinearEquiv_def (M N : FiniteHopfModuleCat k H) :
    leftDualTensorHomLinearEquiv hS M N =
      (_root_.TensorProduct.congr (leftDualEquiv k H M hS) (LinearEquiv.refl k N)).trans
        (dualTensorHomEquiv k M N) := by
  unfold leftDualTensorHomLinearEquiv
  rfl

/-- Evaluation of `leftDualTensorHomLinearEquiv` on a pure tensor `φ ⊗ₜ n` sends `m` to
`leftDualEquiv k H M hS φ m • n`. -/
@[simp]
theorem leftDualTensorHomLinearEquiv_tmul (M N : FiniteHopfModuleCat k H)
    (φ : LeftDual k H M hS) (n : N) (m : M) :
    leftDualTensorHomLinearEquiv hS M N (φ ⊗ₜ[k] n) m =
      leftDualEquiv k H M hS φ m • n := by
  rw [leftDualTensorHomLinearEquiv_def]
  simp only [LinearEquiv.trans_apply, _root_.TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    dualTensorHomEquiv_tmul]

/-- Under `forgetToModule k H`, the internal hom `M ⟶[FiniteHopfModuleCat k H] N` for any
`[Closed M]` is isomorphic in `ModuleCat.{u} k` to the internal hom of `ModuleCat.{u} k`. -/
def forgetToModuleIhomIsoOfClosed (M N : FiniteHopfModuleCat k H) [Closed M] :
    (forgetToModule k H).obj (M ⟶[FiniteHopfModuleCat k H] N) ≅
      ((forgetToModule k H).obj M ⟶[ModuleCat.{u} k] (forgetToModule k H).obj N) :=
  let e1 : (forgetToModule k H).obj (M ⟶[FiniteHopfModuleCat k H] N) ≃ₗ[k]
      Tensor k H (leftDual hS M) N :=
    ((forgetToModule k H).mapIso (ihomObjIsoLeftDualTensorOfClosed hS M N)).toLinearEquiv
  let e2 : Tensor k H (leftDual hS M) N ≃ₗ[k] (leftDual hS M : Type u) ⊗[k] N :=
    tensorEquiv k H (leftDual hS M) N
  let e3 : (leftDual hS M : Type u) ⊗[k] N ≃ₗ[k] (M →ₗ[k] N) :=
    (_root_.TensorProduct.congr (leftDualToDualLinearEquiv hS M) (LinearEquiv.refl k N)).trans
      (dualTensorHomEquiv k M N)
  let e4 : (M →ₗ[k] N) ≃ₗ[k]
      ((forgetToModule k H).obj M ⟶[ModuleCat.{u} k] (forgetToModule k H).obj N) :=
    (ModuleCat.homLinearEquiv (R := k) (S := k)
      (M := (forgetToModule k H).obj M) (N := (forgetToModule k H).obj N)).symm
  (e1.trans (e2.trans (e3.trans e4))).toModuleIso

/-- Under `forgetToModule k H`, the internal hom `M ⟶[FiniteHopfModuleCat k H] N` for
`monoidalClosedOfLeftDuals hS` is isomorphic in `ModuleCat.{u} k` to
`(forgetToModule k H).obj M ⟶[ModuleCat.{u} k] (forgetToModule k H).obj N`. -/
def forgetToModuleIhomIso (M N : FiniteHopfModuleCat k H) :
    let := monoidalClosedOfLeftDuals hS
    (forgetToModule k H).obj (M ⟶[FiniteHopfModuleCat k H] N) ≅
      ((forgetToModule k H).obj M ⟶[ModuleCat.{u} k] (forgetToModule k H).obj N) :=
  let := monoidalClosedOfLeftDuals hS
  forgetToModuleIhomIsoOfClosed hS M N

/-- Explicit formula for the forward linear map of `forgetToModuleIhomIso hS M N`. -/
theorem forgetToModuleIhomIso_hom_apply (M N : FiniteHopfModuleCat k H)
    (z : (let := monoidalClosedOfLeftDuals hS;
      (forgetToModule k H).obj (M ⟶[FiniteHopfModuleCat k H] N))) :
    let := monoidalClosedOfLeftDuals hS
    ((forgetToModuleIhomIso hS M N).hom z).hom =
      (_root_.TensorProduct.congr (leftDualToDualLinearEquiv hS M) (LinearEquiv.refl k N)
          |>.trans (dualTensorHomEquiv k M N))
        (tensorEquiv k H (leftDual hS M) N
          (((forgetToModule k H).map (ihomObjIsoLeftDualTensor hS M N).hom) z)) := by
  unfold forgetToModuleIhomIso forgetToModuleIhomIsoOfClosed ihomObjIsoLeftDualTensor
  rfl

/-- Explicit formula for `(forgetToModuleIhomIso hS M N).hom` on a pure tensor in
`leftDual hS M ⊗ N` (when `monoidalClosedOfLeftDuals hS` is used). -/
theorem forgetToModuleIhomIso_hom_comp_ihomObjIso_inv_tmul (M N : FiniteHopfModuleCat k H)
    (φ : leftDual hS M) (n : N) (m : M) :
    let := monoidalClosedOfLeftDuals hS
    (((forgetToModuleIhomIso hS M N).hom
      ((ihomObjIsoLeftDualTensor hS M N).inv.hom.hom (tmul k H φ n))).hom m) =
      leftDualEquiv k H M hS φ m • n := by
  let := monoidalClosedOfLeftDuals hS
  have hinv : (ihomObjIsoLeftDualTensor hS M N).hom.hom.hom
      ((ihomObjIsoLeftDualTensor hS M N).inv.hom.hom (tmul k H φ n)) = tmul k H φ n := by
    change ((ihomObjIsoLeftDualTensor hS M N).inv ≫
        (ihomObjIsoLeftDualTensor hS M N).hom).hom.hom (tmul k H φ n) = tmul k H φ n
    rw [(ihomObjIsoLeftDualTensor hS M N).inv_hom_id, hom_hom_id, LinearMap.id_apply]
  have h0 : (((forgetToModuleIhomIso hS M N).hom
      ((ihomObjIsoLeftDualTensor hS M N).inv.hom.hom (tmul k H φ n))).hom m) =
      ((_root_.TensorProduct.congr (leftDualToDualLinearEquiv hS M) (LinearEquiv.refl k N)
          |>.trans (dualTensorHomEquiv k M N))
        (tensorEquiv k H (leftDual hS M) N
          ((ihomObjIsoLeftDualTensor hS M N).hom.hom.hom
            ((ihomObjIsoLeftDualTensor hS M N).inv.hom.hom (tmul k H φ n))))) m := by
    unfold forgetToModuleIhomIso forgetToModuleIhomIsoOfClosed ihomObjIsoLeftDualTensor
    rfl
  refine h0.trans ?_
  rw [hinv, tensorEquiv_tmul]
  simp only [LinearEquiv.trans_apply, _root_.TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    dualTensorHomEquiv_tmul, leftDualToDualLinearEquiv_apply]
  rfl

private theorem forgetToModule_μ_tmul (M N : FiniteHopfModuleCat k H)
    (m : (forgetToModule k H).obj M) (n : (forgetToModule k H).obj N) :
    (Functor.LaxMonoidal.μ (forgetToModule k H) M N).hom (m ⊗ₜ[k] n) =
      (forgetToModuleEquiv (M ⊗ N : FiniteHopfModuleCat k H)).symm
        (tmul k H (forgetToModuleEquiv M m) (forgetToModuleEquiv N n)) := by
  rw [Functor.LaxMonoidal.comp_μ, toHopfModuleCat_μ, CategoryTheory.Functor.map_id,
    Category.comp_id, HopfModuleCat.forgetToModule_μ]
  exact tensorEquiv_symm_tmul (R := k) (H := H)
    (forgetToModuleEquiv M m) (forgetToModuleEquiv N n)

/-- Under `forgetToModule`, internal-hom evaluation in `FiniteHopfModuleCat k H` agrees with
internal-hom evaluation in `ModuleCat.{u} k` along `forgetToModuleIhomIso`. -/
theorem forgetToModule_ihom_ev_compat (M N : FiniteHopfModuleCat k H) :
    let := monoidalClosedOfLeftDuals hS
    ((forgetToModule k H).obj M ◁ (forgetToModuleIhomIso hS M N).hom) ≫
        (ihom.ev ((forgetToModule k H).obj M)).app ((forgetToModule k H).obj N) =
      Functor.LaxMonoidal.μ (forgetToModule k H) M (M ⟶[FiniteHopfModuleCat k H] N) ≫
        (forgetToModule k H).map ((ihom.ev M).app N) := by
  let := monoidalClosedOfLeftDuals hS
  let F := forgetToModule k H
  refine ModuleCat.hom_ext
    (_root_.TensorProduct.ext (LinearMap.ext fun m => LinearMap.ext fun z => ?_))
  have hz_eq : z = (F.map (ihomObjIsoLeftDualTensor hS M N).inv).hom
      ((F.map (ihomObjIsoLeftDualTensor hS M N).hom).hom z) := by
    have hcomp := congrArg (fun u : F.obj (M ⟶[FiniteHopfModuleCat k H] N) ⟶
        F.obj (M ⟶[FiniteHopfModuleCat k H] N) => u.hom z)
      (F.mapIso (ihomObjIsoLeftDualTensor hS M N)).hom_inv_id
    simpa only [Functor.mapIso_hom, Functor.mapIso_inv, ModuleCat.hom_comp,
      LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] using hcomp.symm
  have hcompat : ∀ w : Tensor k H (leftDual hS M) N,
      ((F.obj M ◁ (forgetToModuleIhomIso hS M N).hom) ≫
          (ihom.ev (F.obj M)).app (F.obj N)).hom
        (m ⊗ₜ[k] ((F.map (ihomObjIsoLeftDualTensor hS M N).inv).hom
          ((forgetToModuleEquiv (leftDual hS M ⊗ N : FiniteHopfModuleCat k H)).symm w))) =
      (Functor.LaxMonoidal.μ F M (M ⟶[FiniteHopfModuleCat k H] N) ≫
          F.map ((ihom.ev M).app N)).hom
        (m ⊗ₜ[k] ((F.map (ihomObjIsoLeftDualTensor hS M N).inv).hom
          ((forgetToModuleEquiv (leftDual hS M ⊗ N : FiniteHopfModuleCat k H)).symm w))) := by
    intro w
    induction w using Tensor.inductionOn (R := k) (H := H) (M := leftDual hS M) (N := N) with
    | hadd x y hx hy =>
      rw [map_add, map_add, _root_.TensorProduct.tmul_add, map_add, map_add, hx, hy]
    | htmul φ n =>
      apply (forgetToModuleEquiv N).injective
      let m₀ : M := forgetToModuleEquiv M m
      let z_tmul : F.obj (M ⟶[FiniteHopfModuleCat k H] N) :=
        (F.map (ihomObjIsoLeftDualTensor hS M N).inv).hom
          ((forgetToModuleEquiv (leftDual hS M ⊗ N : FiniteHopfModuleCat k H)).symm
            (tmul k H φ n))
      have hz_tmul_eq : forgetToModuleEquiv (M ⟶[FiniteHopfModuleCat k H] N) z_tmul =
          (ihomObjIsoLeftDualTensor hS M N).inv.hom.hom (tmul k H φ n) := by
        dsimp [z_tmul]
        rw [forgetToModule_map_hom_apply, LinearEquiv.apply_symm_apply]
      have hlhs : forgetToModuleEquiv N (((F.obj M ◁ (forgetToModuleIhomIso hS M N).hom) ≫
          (ihom.ev (F.obj M)).app (F.obj N)).hom (m ⊗ₜ[k] z_tmul)) =
          leftDualEquiv k H M hS φ m₀ • n := by
        have h1 : ((F.obj M ◁ (forgetToModuleIhomIso hS M N).hom) ≫
            (ihom.ev (F.obj M)).app (F.obj N)).hom (m ⊗ₜ[k] z_tmul) =
            ((ihom.ev (F.obj M)).app (F.obj N)).hom
              (m ⊗ₜ[k] ((forgetToModuleIhomIso hS M N).hom z_tmul)) := by
          rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_whiskerLeft,
            LinearMap.lTensor_tmul]
        rw [h1]
        have hev : ((ihom.ev (F.obj M)).app (F.obj N)).hom =
            (MonoidalClosed.uncurry (𝟙 (F.obj M ⟶[ModuleCat.{u} k] F.obj N))).hom := by
          rw [MonoidalClosed.uncurry_id_eq_ev]
        rw [hev]
        have hev' : (MonoidalClosed.uncurry (𝟙 (F.obj M ⟶[ModuleCat.{u} k] F.obj N))).hom
            (m ⊗ₜ[k] ((forgetToModuleIhomIso hS M N).hom z_tmul)) =
            ((forgetToModuleIhomIso hS M N).hom z_tmul).hom m :=
          (ModuleCat.monoidalClosed_uncurry (𝟙 (F.obj M ⟶[ModuleCat.{u} k] F.obj N)) m _).trans
            rfl
        rw [hev']
        exact forgetToModuleIhomIso_hom_comp_ihomObjIso_inv_tmul hS M N φ n m₀
      have hrhs : forgetToModuleEquiv N ((Functor.LaxMonoidal.μ F M
          (M ⟶[FiniteHopfModuleCat k H] N) ≫ F.map ((ihom.ev M).app N)).hom
          (m ⊗ₜ[k] z_tmul)) = leftDualEquiv k H M hS φ m₀ • n := by
        rw [ModuleCat.hom_comp, LinearMap.comp_apply, forgetToModule_μ_tmul,
          forgetToModule_map_hom_apply, LinearEquiv.apply_symm_apply, hz_tmul_eq]
        have hwh : tmul k H m₀ ((ihomObjIsoLeftDualTensor hS M N).inv.hom.hom (tmul k H φ n)) =
            (M ◁ (ihomObjIsoLeftDualTensor hS M N).inv).hom.hom
              (tmul k H m₀ (tmul k H φ n : ↑(leftDual hS M ⊗ N : FiniteHopfModuleCat k H))) :=
          (whiskerLeft_tmul (ihomObjIsoLeftDualTensor hS M N).inv m₀
            (tmul k H φ n : ↑(leftDual hS M ⊗ N : FiniteHopfModuleCat k H))).symm
        have hstep1 : ((α_ M (leftDual hS M) N).inv.hom.hom
            (tmul k H m₀ (tmul k H φ n : ↑(leftDual hS M ⊗ N : FiniteHopfModuleCat k H)))) =
            tmul k H (tmul k H m₀ φ : ↑(M ⊗ leftDual hS M : FiniteHopfModuleCat k H)) n :=
          associator_inv_tmul m₀ φ n
        have hstep2 : (leftDualEvaluation hS M ▷ N).hom.hom
            (tmul k H (tmul k H m₀ φ : ↑(M ⊗ leftDual hS M : FiniteHopfModuleCat k H)) n) =
            tmul k H ((leftDualEvaluation hS M).hom.hom (tmul k H m₀ φ)) n :=
          whiskerRight_tmul (leftDualEvaluation hS M)
            (tmul k H m₀ φ : ↑(M ⊗ leftDual hS M : FiniteHopfModuleCat k H)) n
        have hstep12 : (leftDualEvaluation hS M ▷ N).hom.hom
            ((α_ M (leftDual hS M) N).inv.hom.hom
              (tmul k H m₀ (tmul k H φ n : ↑(leftDual hS M ⊗ N : FiniteHopfModuleCat k H)))) =
            tmul k H ((leftDualEvaluation hS M).hom.hom (tmul k H m₀ φ)) n :=
          (congrArg (leftDualEvaluation hS M ▷ N).hom.hom hstep1).trans hstep2
        rw [hwh, ← LinearMap.comp_apply, ← hom_hom_comp,
          whiskerLeft_ihomObjIsoLeftDualTensor_inv_comp_ev, hom_hom_comp, LinearMap.comp_apply,
          hom_hom_comp, LinearMap.comp_apply, hstep12, leftDualEvaluation_tmul,
          leftUnitor_hom_tmul, LinearEquiv.apply_symm_apply]
      exact hlhs.trans hrhs.symm
  rw [hz_eq]
  exact hcompat _

/-- Currying compatibility along `forgetToModule k H`: currying an intertwiner `f : M ⊗ X ⟶ N`
and transporting through `forgetToModuleIhomIso` equals currying in `ModuleCat.{u} k` after the
monoidal comparison `μ`. -/
theorem forgetToModule_curry_compat {M X N : FiniteHopfModuleCat k H} (f : M ⊗ X ⟶ N) :
    let := monoidalClosedOfLeftDuals hS
    (forgetToModule k H).map (MonoidalClosed.curry f) ≫ (forgetToModuleIhomIso hS M N).hom =
      MonoidalClosed.curry
        (Functor.LaxMonoidal.μ (forgetToModule k H) M X ≫ (forgetToModule k H).map f) := by
  let := monoidalClosedOfLeftDuals hS
  let F := forgetToModule k H
  rw [MonoidalClosed.eq_curry_iff, MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, forgetToModule_ihom_ev_compat hS M N,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp,
    MonoidalClosed.whiskerLeft_curry_ihom_ev_app]

/-- Uncurrying compatibility along `forgetToModule k H`: uncurrying `g : X ⟶ (M ⟶[C] N)` and
transporting along `F` and `μ` equals uncurrying in `ModuleCat.{u} k` after
`forgetToModuleIhomIso`. -/
theorem forgetToModule_uncurry_compat {M X N : FiniteHopfModuleCat k H}
    (g : let := monoidalClosedOfLeftDuals hS; X ⟶ (M ⟶[FiniteHopfModuleCat k H] N)) :
    let := monoidalClosedOfLeftDuals hS
    Functor.LaxMonoidal.μ (forgetToModule k H) M X ≫
        (forgetToModule k H).map (MonoidalClosed.uncurry g) =
      MonoidalClosed.uncurry
        ((forgetToModule k H).map g ≫ (forgetToModuleIhomIso hS M N).hom) := by
  let := monoidalClosedOfLeftDuals hS
  let F := forgetToModule k H
  calc
    Functor.LaxMonoidal.μ F M X ≫ F.map (MonoidalClosed.uncurry g)
      = Functor.LaxMonoidal.μ F M X ≫ F.map (M ◁ g ≫ (ihom.ev M).app N) := by
          rw [MonoidalClosed.uncurry_eq g]
    _ = (Functor.LaxMonoidal.μ F M X ≫ F.map (M ◁ g)) ≫ F.map ((ihom.ev M).app N) := by
          rw [F.map_comp, Category.assoc]
    _ = (F.obj M ◁ F.map g) ≫ Functor.LaxMonoidal.μ F M (M ⟶[FiniteHopfModuleCat k H] N) ≫
          F.map ((ihom.ev M).app N) := by
          rw [← Functor.LaxMonoidal.μ_natural_right, Category.assoc]
    _ = (F.obj M ◁ F.map g) ≫ (F.obj M ◁ (forgetToModuleIhomIso hS M N).hom) ≫
          (ihom.ev (F.obj M)).app (F.obj N) := by
          rw [forgetToModule_ihom_ev_compat hS M N]
    _ = MonoidalClosed.uncurry (F.map g ≫ (forgetToModuleIhomIso hS M N).hom) := by
          rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← MonoidalClosed.uncurry_eq]

/-- Exact `k`-dimension of the internal hom object in `FiniteHopfModuleCat k H`. -/
theorem finrank_ihom_finiteHopfModule (M N : FiniteHopfModuleCat k H) :
    let := monoidalClosedOfLeftDuals hS
    Module.finrank k (M ⟶[FiniteHopfModuleCat k H] N) =
      Module.finrank k M * Module.finrank k N := by
  let := monoidalClosedOfLeftDuals hS
  have e : (M ⟶[FiniteHopfModuleCat k H] N) ≃ₗ[k] (M →ₗ[k] N) :=
    (((forgetToModule k H).mapIso (ihomObjIsoLeftDualTensor hS M N)).toLinearEquiv).trans <|
      (tensorEquiv k H (leftDual hS M) N).trans
        ((_root_.TensorProduct.congr (leftDualToDualLinearEquiv hS M)
          (LinearEquiv.refl k N)).trans (dualTensorHomEquiv k M N))
  exact e.finrank_eq.trans (Module.finrank_linearMap k k M N)

/-- Exact dimension preservation between the internal hom in `FiniteHopfModuleCat k H` and the
internal hom in `ModuleCat.{u} k` under `forgetToModule`. -/
theorem forgetToModule_ihom_finrank_eq (M N : FiniteHopfModuleCat k H) :
    let := monoidalClosedOfLeftDuals hS
    Module.finrank k ((forgetToModule k H).obj (M ⟶[FiniteHopfModuleCat k H] N)) =
      Module.finrank k
        ((forgetToModule k H).obj M ⟶[ModuleCat.{u} k] (forgetToModule k H).obj N) :=
  ((forgetToModuleIhomIso hS M N).toLinearEquiv).finrank_eq

/-- Upper bound on the dimension of `H`-intertwiners by the product of underlying dimensions. -/
theorem hom_finrank_le_mul (M N : FiniteHopfModuleCat k H) :
    Module.finrank k (M ⟶ N) ≤ Module.finrank k M * Module.finrank k N := by
  let e : ((forgetToModule k H).obj M ⟶ (forgetToModule k H).obj N) ≃ₗ[k] (M →ₗ[k] N) :=
    ModuleCat.homLinearEquiv (R := k) (S := k)
      (M := (forgetToModule k H).obj M) (N := (forgetToModule k H).obj N)
  have hinj : Function.Injective (e.toLinearMap ∘ₗ (forgetToModule k H).mapLinearMap k) :=
    e.injective.comp (Functor.map_injective (forgetToModule k H))
  exact (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq
    (Module.finrank_linearMap k k M N)

end ClosedStructureAndCurrying

section SweedlerWitness

open HopfAlgebra

/-- Concrete witness on Sweedler's 4-dimensional Hopf algebra `SweedlerFour ℚ`: there exists a
Hopf algebra over `ℚ` with non-involutive bijective antipode and a nontrivial 4-dimensional
finite Hopf module `M` satisfying `finrank (leftDual hS M) = 4`, `finrank (M ⟶[C] M) = 16`,
non-degenerate `leftDualEvaluation`, and both snake equations. -/
private theorem exists_nontrivial_leftDual_closedPairing_witness :
    ∃ (H : Type) (_ : Ring H) (_ : HopfAlgebra ℚ H)
      (hS : Function.Bijective (HopfAlgebra.antipode ℚ : H →ₗ[ℚ] H))
      (M : FiniteHopfModuleCat ℚ H),
      ((HopfAlgebra.antipode ℚ : H →ₗ[ℚ] H) ∘ₗ HopfAlgebra.antipode ℚ ≠ LinearMap.id) ∧
      Nontrivial M ∧
      Module.finrank ℚ M = 4 ∧
      Module.finrank ℚ (leftDual hS M) = 4 ∧
      (let := monoidalClosedOfLeftDuals hS;
        Module.finrank ℚ (M ⟶[FiniteHopfModuleCat ℚ H] M) = 16) ∧
      (∀ m : M, m ≠ 0 → ∃ φ : leftDual hS M,
        (leftDualEvaluation hS M).hom.hom (tmul ℚ H m φ) ≠ 0) ∧
      (∀ φ : leftDual hS M, φ ≠ 0 → ∃ m : M,
        (leftDualEvaluation hS M).hom.hom (tmul ℚ H m φ) ≠ 0) ∧
      leftDualEvaluation hS M ≠ 0 ∧
      ((leftDualCoevaluation hS M ▷ leftDual hS M) ≫
          (α_ (leftDual hS M) M (leftDual hS M)).hom ≫
          (leftDual hS M ◁ leftDualEvaluation hS M) =
        (λ_ (leftDual hS M)).hom ≫ (ρ_ (leftDual hS M)).inv) ∧
      ((M ◁ leftDualCoevaluation hS M) ≫
          (α_ M (leftDual hS M) M).inv ≫
          (leftDualEvaluation hS M ▷ M) =
        (ρ_ M).hom ≫ (λ_ M).inv) := by
  have hS4 : (HopfAlgebra.antipode ℚ ∘ₗ HopfAlgebra.antipode ℚ ∘ₗ
      HopfAlgebra.antipode ℚ ∘ₗ HopfAlgebra.antipode ℚ :
      SweedlerFour ℚ →ₗ[ℚ] SweedlerFour ℚ) = LinearMap.id :=
    SweedlerFour.linearMap_ext
      (by simp only [LinearMap.comp_apply, LinearMap.id_apply,
        show (HopfAlgebra.antipode ℚ : SweedlerFour ℚ →ₗ[ℚ] SweedlerFour ℚ) 1 = 1 from
          SweedlerFour.antipodeLinearMap_one])
      (by simp only [LinearMap.comp_apply, LinearMap.id_apply, SweedlerFour.antipode_g])
      (by simp only [LinearMap.comp_apply, LinearMap.id_apply, SweedlerFour.antipode_x, map_neg,
        SweedlerFour.antipode_gx, neg_neg])
      (by simp only [LinearMap.comp_apply, LinearMap.id_apply, SweedlerFour.antipode_gx,
        SweedlerFour.antipode_x, map_neg, neg_neg])
  have hSbij : Function.Bijective (HopfAlgebra.antipode ℚ : SweedlerFour ℚ →ₗ[ℚ] SweedlerFour ℚ) :=
    Function.bijective_iff_has_inverse.mpr
      ⟨fun u => HopfAlgebra.antipode ℚ (HopfAlgebra.antipode ℚ (HopfAlgebra.antipode ℚ u)),
        fun u => LinearMap.congr_fun hS4 u, fun u => LinearMap.congr_fun hS4 u⟩
  let M : FiniteHopfModuleCat ℚ (SweedlerFour ℚ) :=
    FiniteHopfModuleCat.ofShrink ℚ (SweedlerFour ℚ) (SweedlerFour ℚ)
  have hnt : Nontrivial M :=
    (FiniteHopfModuleCat.ofShrinkLinearEquiv ℚ (SweedlerFour ℚ)
      (SweedlerFour ℚ)).symm.injective.nontrivial
  have hm4 : Module.finrank ℚ M = 4 :=
    (FiniteHopfModuleCat.finrank_ofShrink ℚ (SweedlerFour ℚ) (SweedlerFour ℚ)).trans
      SweedlerFour.finrank_eq_four
  have hdual4 : Module.finrank ℚ (leftDual hSbij M) = 4 := by
    rw [leftDual_finrank_eq, hm4]
  have hihom16 :
      (let := monoidalClosedOfLeftDuals hSbij;
        Module.finrank ℚ (M ⟶[FiniteHopfModuleCat ℚ (SweedlerFour ℚ)] M) = 16) := by
    intro inst
    have h := finrank_ihom_finiteHopfModule hSbij M M
    dsimp only at h
    rw [h, hm4]
  refine ⟨SweedlerFour ℚ, inferInstance, inferInstance, hSbij, M,
    SweedlerFour.antipode_comp_antipode_ne_id (by norm_num),
    hnt, hm4, hdual4, hihom16,
    fun _ hm => leftDualEvaluation_left_nondegenerate hSbij M hm,
    fun _ hφ => leftDualEvaluation_right_nondegenerate hSbij M hφ,
    leftDualEvaluation_ne_zero hSbij M,
    leftDualEvaluation_coevaluation_zigzag_simp hSbij M,
    coevaluation_leftDualEvaluation_zigzag_simp hSbij M⟩

end SweedlerWitness

end PaperLib.CategoryTheory.Monoidal.Hopf.LeftDual
