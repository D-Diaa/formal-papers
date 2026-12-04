module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.RingTheory.TensorProduct.Maps

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.TensorProduct.Prod
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Submodule
import TauCeti.RingTheory.Flat.FractionRing

/-!
# Scalar Extension of Subalgebras and Base Change of Algebra Generation

Given a commutative semiring `R`, a commutative `R`-algebra `B`, and an associative unital
`R`-algebra `A`, Mathlib defines the scalar-extended subalgebra `C.baseChange B` of an
`R`-subalgebra `C ≤ A` inside `B ⊗[R] A` as the range of `id_B ⊗ C.val : B ⊗[R] C →ₐ[B] B ⊗[R] A`,
and `TauCeti.RingTheory.TensorProduct.Maps` identifies its underlying `B`-submodule via
`Subalgebra.toSubmodule_baseChange`. This module develops the lattice, functorial, scalar-tower,
generation, finite-generation, and flatness calculus of `Subalgebra.baseChange`:

1. **Generator presentation, Galois connection, bounds, naturality, and scalar towers**:
   `C.baseChange B` coincides with `Algebra.adjoin B (((1 : B) ⊗ₜ[R] ·) '' C)` and forms the left
   adjoint of preimage along `Algebra.TensorProduct.includeRight`, yielding monotonicity, bottom and
   top preservation, naturality along ambient `R`-algebra homomorphisms `f : A →ₐ[R] A'`, and
   transitivity along scalar towers `R → B → B'` for both noncommutative `A` (via
   `TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv`) and commutative `A` (via
   `Algebra.TensorProduct.cancelBaseChange`), packaged as
   `Subalgebra.cancelBaseChangeSubalgebraEquiv`.
2. **Commutation with `Algebra.adjoin`, finite generation, and arbitrary suprema**:
   `(Algebra.adjoin R s).baseChange B = Algebra.adjoin B (((1 : B) ⊗ₜ[R] ·) '' s)`, preserving
   finite generation (`Subalgebra.FG.baseChange`) and commuting with binary, indexed, and set
   suprema (`Subalgebra.baseChange_sup`, `Subalgebra.baseChange_iSup`,
   `Subalgebra.baseChange_sSup`).
3. **Flat base change of subalgebras and binary intersections, with non-flat failure**:
   when `B` is `R`-flat, `B ⊗[R] C` maps isomorphically onto `C.baseChange B`
   (`Subalgebra.flatBaseChangeAlgEquiv`), and over commutative rings `R` and `B` and a ring `A`,
   scalar extension commutes with binary intersections of submodules
   (`Submodule.baseChange_inf_of_flat`)
   and subalgebras (`Subalgebra.baseChange_inf_of_flat`). Over `R = ℤ`, `B = ZMod 2`, and
   `A = TrivSqZeroExt ℤ (ℤ × ℤ)`, explicit monogenic subalgebras witness strict containment
   `(C₁ ⊓ C₂).baseChange (ZMod 2) < C₁.baseChange (ZMod 2) ⊓ C₂.baseChange (ZMod 2)`, contrasted
   with nontrivial flat equality witnesses over `ℚ`.

## Main declarations

* `Subalgebra.one_tmul_mem_baseChange`, `Subalgebra.baseChange_eq_adjoin_one_tmul`,
  `Subalgebra.baseChange_le_iff_le_comap`, `Subalgebra.baseChange_gc`: pure-tensor generator
  description and Galois connection for `Subalgebra.baseChange`.
* `Subalgebra.baseChange_top`, `Subalgebra.map_lTensor_baseChange` (alongside re-exported
  `Subalgebra.baseChange_mono` and `Subalgebra.baseChange_bot`): monotonicity, extremal bounds,
  and ambient naturality.
* `Subalgebra.map_baseChangeTowerAlgEquiv_baseChange`, `Subalgebra.map_cancelBaseChange_baseChange`,
  `Subalgebra.cancelBaseChangeSubalgebraEquiv`, `Subalgebra.cancelBaseChangeSubalgebraEquiv_def`,
  `Subalgebra.cancelBaseChangeSubalgebraEquiv_apply`,
  `Subalgebra.cancelBaseChangeSubalgebraEquiv_symm_apply`,
  `Subalgebra.cancelBaseChangeSubalgebraEquiv_eq_cancelBaseChange`: transitivity of
  `Subalgebra.baseChange` in scalar towers `R → B → B'`.
* `Algebra.baseChange_adjoin`, `Algebra.baseChange_adjoin_singleton`, `Subalgebra.FG.baseChange`,
  `Subalgebra.baseChange_sup`, `Subalgebra.baseChange_iSup`, `Subalgebra.baseChange_sSup`,
  `Subalgebra.baseChange_inf_le`: commutation with subalgebra generation, finite generation, and
  suprema, plus unconditional binary-infimum containment.
* `Subalgebra.flatBaseChangeAlgEquiv`, `Subalgebra.flatBaseChangeAlgEquiv_def`,
  `Subalgebra.coe_flatBaseChangeAlgEquiv_tmul`, `Subalgebra.flatBaseChangeAlgEquiv_symm_tmul`,
  `Submodule.baseChange_inf_of_flat`, `Subalgebra.baseChange_inf_of_flat`: flat `B`-algebra
  isomorphism `B ⊗[R] C ≃ₐ[B] C.baseChange B` and flat commutation with binary intersections.
* `TrivSqZeroExt.adjoin_inr_one_zero_inf_adjoin_inr_one_two_eq_bot`,
  `TrivSqZeroExt.baseChange_zmod_two_adjoin_inr_one_zero_inf_eq_bot`,
  `TrivSqZeroExt.one_tmul_inr_one_zero_mem_baseChange_zmod_two_inf`,
  `TrivSqZeroExt.one_tmul_inr_one_zero_notMem_baseChange_zmod_two_inf`,
  `TrivSqZeroExt.baseChange_zmod_two_adjoin_inr_inf_lt`,
  `Subalgebra.exists_baseChange_inf_lt_zmod_two`,
  `TrivSqZeroExt.baseChange_rat_adjoin_inr_inf_eq_bot`,
  `Subalgebra.exists_flat_baseChange_inf_rat`: non-flat counterexample over `ℤ` and `ZMod 2` in
  `TrivSqZeroExt ℤ (ℤ × ℤ)` and nontrivial positive flat witnesses over `ℤ` and `ℚ`.
-/

public section

open scoped TensorProduct

/-! ### Lattice, functorial, and scalar-tower laws of `Subalgebra.baseChange` -/

namespace Subalgebra

section ExplicitBase

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- For every `R`-subalgebra `C ≤ A` and commutative `R`-algebra `B`, the scalar-extended
`B`-subalgebra `C.baseChange B ≤ B ⊗[R] A` equals the `B`-subalgebra generated by the pure tensors
`1 ⊗ₜ c` for `c ∈ C`. -/
theorem baseChange_eq_adjoin_one_tmul (B : Type*) [CommSemiring B] [Algebra R B]
    (C : Subalgebra R A) :
    C.baseChange B = Algebra.adjoin B (((1 : B) ⊗ₜ[R] ·) '' (C : Set A)) := by
  apply Subalgebra.toSubmodule_injective
  rw [Subalgebra.toSubmodule_baseChange, Submodule.baseChange_eq_span, Submodule.map_coe]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨c, hc, rfl⟩
    exact Algebra.subset_adjoin ⟨c, hc, rfl⟩
  · change (Algebra.adjoin B (((1 : B) ⊗ₜ[R] ·) '' (C : Set A)) : Set (B ⊗[R] A)) ⊆ _
    have hadj : Algebra.adjoin B (((1 : B) ⊗ₜ[R] ·) '' (C : Set A)) ≤ C.baseChange B :=
      Algebra.adjoin_le (by rintro _ ⟨c, hc, rfl⟩; exact Subalgebra.tmul_mem_baseChange hc 1)
    intro x hx
    have hx' : x ∈ Subalgebra.toSubmodule (C.baseChange B) := hadj hx
    rwa [Subalgebra.toSubmodule_baseChange, Submodule.baseChange_eq_span, Submodule.map_coe] at hx'

end ExplicitBase

section GaloisAndLattice

variable {R B A : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B]
  [Semiring A] [Algebra R A]

/-- If `x ∈ C`, then the pure tensor `1 ⊗ₜ[R] x` lies in `C.baseChange B`. -/
theorem one_tmul_mem_baseChange {C : Subalgebra R A} {x : A} (hx : x ∈ C) :
    (1 : B) ⊗ₜ[R] x ∈ C.baseChange B :=
  Subalgebra.tmul_mem_baseChange hx 1

/-- The scalar-extended `B`-subalgebra `C.baseChange B` is contained in `D ≤ B ⊗[R] A` if and only
if `C` is contained in the preimage of `D` along `Algebra.TensorProduct.includeRight`. -/
theorem baseChange_le_iff_le_comap {C : Subalgebra R A} {D : Subalgebra B (B ⊗[R] A)} :
    C.baseChange B ≤ D ↔
      C ≤ (D.restrictScalars R).comap
        (Algebra.TensorProduct.includeRight (R := R) (A := B) (B := A)) := by
  rw [C.baseChange_eq_adjoin_one_tmul B, Algebra.adjoin_le_iff]
  exact Set.image_subset_iff

variable (R B A) in
/-- Scalar extension `Subalgebra.baseChange B` and preimage along
`Algebra.TensorProduct.includeRight` form a Galois connection between `Subalgebra R A` and
`Subalgebra B (B ⊗[R] A)`. -/
theorem baseChange_gc :
    GaloisConnection (Subalgebra.baseChange (R := R) (A := A) B)
      fun D ↦ (D.restrictScalars R).comap
        (Algebra.TensorProduct.includeRight (R := R) (A := B) (B := A)) :=
  fun _ _ ↦ Subalgebra.baseChange_le_iff_le_comap

/-- Extending scalars of the top `R`-subalgebra `⊤ ≤ A` yields `⊤ ≤ B ⊗[R] A`. -/
theorem baseChange_top : (⊤ : Subalgebra R A).baseChange B = ⊤ := by
  apply Subalgebra.toSubmodule_injective
  rw [Subalgebra.toSubmodule_baseChange, Algebra.top_toSubmodule, Submodule.baseChange_top,
    Algebra.top_toSubmodule]

/-- Scalar extension of subalgebras commutes with binary suprema. -/
theorem baseChange_sup (C₁ C₂ : Subalgebra R A) :
    (C₁ ⊔ C₂).baseChange B = C₁.baseChange B ⊔ C₂.baseChange B :=
  (Subalgebra.baseChange_gc R B A).l_sup

/-- Scalar extension of subalgebras commutes with arbitrary indexed suprema. -/
theorem baseChange_iSup {ι : Sort*} (C : ι → Subalgebra R A) :
    (⨆ i, C i).baseChange B = ⨆ i, (C i).baseChange B :=
  (Subalgebra.baseChange_gc R B A).l_iSup

/-- Scalar extension of subalgebras commutes with suprema of arbitrary sets of subalgebras. -/
theorem baseChange_sSup (S : Set (Subalgebra R A)) :
    (sSup S).baseChange B = sSup ((·.baseChange B) '' S) := by
  rw [(Subalgebra.baseChange_gc R B A).l_sSup, sSup_image]

/-- Over arbitrary commutative semirings `R` and `B`, the base change of an intersection of
subalgebras is contained in the intersection of their base changes. -/
theorem baseChange_inf_le (C₁ C₂ : Subalgebra R A) :
    (C₁ ⊓ C₂).baseChange B ≤ C₁.baseChange B ⊓ C₂.baseChange B :=
  le_inf (Subalgebra.baseChange_mono B inf_le_left) (Subalgebra.baseChange_mono B inf_le_right)

end GaloisAndLattice

section Naturality

variable {R B A A' : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B]
  [Semiring A] [Algebra R A] [Semiring A'] [Algebra R A']

/-- Naturality of `Subalgebra.baseChange` in the ambient `R`-algebra: pushing `C.baseChange B`
forward along `Algebra.TensorProduct.lTensor B f : B ⊗[R] A →ₐ[B] B ⊗[R] A'` coincides with
`(C.map f).baseChange B`. -/
theorem map_lTensor_baseChange (f : A →ₐ[R] A') (C : Subalgebra R A) :
    (C.baseChange B).map (Algebra.TensorProduct.lTensor B f) = (C.map f).baseChange B := by
  apply Subalgebra.toSubmodule_injective
  have hmap : Subalgebra.toSubmodule ((C.baseChange B).map (Algebra.TensorProduct.lTensor B f)) =
      (Subalgebra.toSubmodule (C.baseChange B)).map (f.toLinearMap.baseChange B) := rfl
  have hmapC : Subalgebra.toSubmodule (C.map f) = (Subalgebra.toSubmodule C).map f.toLinearMap :=
    rfl
  rw [hmap, Subalgebra.toSubmodule_baseChange, Subalgebra.toSubmodule_baseChange, hmapC,
    Submodule.baseChange_map]

end Naturality

section TowerSemiring

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Transitivity of `Subalgebra.baseChange` along a scalar tower `R → B → B'` for a (not
necessarily commutative) `R`-algebra `A`: under
`TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv`, the two-stage base change
`(C.baseChange B).baseChange B'` maps onto `C.baseChange B'`. -/
theorem map_baseChangeTowerAlgEquiv_baseChange
    (B B' : Type*) [CommSemiring B] [Algebra R B] [CommSemiring B'] [Algebra R B']
    [Algebra B B'] [IsScalarTower R B B'] (C : Subalgebra R A) :
    ((C.baseChange B).baseChange B').map
        (TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv R B A B').toAlgHom =
      C.baseChange B' := by
  apply Subalgebra.toSubmodule_injective
  have hlin :
      (TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv R B A B').toLinearMap =
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R B B' B' A).toLinearMap := by
    ext
    simp
  have hmap :
      Subalgebra.toSubmodule (((C.baseChange B).baseChange B').map
        (TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv R B A B').toAlgHom) =
      (Subalgebra.toSubmodule ((C.baseChange B).baseChange B')).map
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R B B' B' A).toLinearMap := by
    change (Subalgebra.toSubmodule ((C.baseChange B).baseChange B')).map
        (TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv R B A B').toLinearMap = _
    rw [hlin]
  rw [hmap, Subalgebra.toSubmodule_baseChange, Subalgebra.toSubmodule_baseChange,
    Subalgebra.toSubmodule_baseChange, ← (Subalgebra.toSubmodule C).span_eq,
    Submodule.baseChange_span, Submodule.baseChange_span, Submodule.baseChange_span,
    Submodule.map_span]
  congr 1
  ext z
  simp only [Set.mem_image, exists_exists_and_eq_and, TensorProduct.mk_apply,
    LinearEquiv.coe_coe, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]

/-- Canonical `B'`-algebra isomorphism `(C.baseChange B).baseChange B' ≃ₐ[B'] C.baseChange B'` for
a scalar tower `R → B → B'` and an associative unital `R`-algebra `A`. -/
def cancelBaseChangeSubalgebraEquiv
    (B B' : Type*) [CommSemiring B] [Algebra R B] [CommSemiring B'] [Algebra R B']
    [Algebra B B'] [IsScalarTower R B B'] (C : Subalgebra R A) :
    (C.baseChange B).baseChange B' ≃ₐ[B'] C.baseChange B' :=
  ((TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv R B A B').subalgebraMap
    ((C.baseChange B).baseChange B')).trans
    (Subalgebra.equivOfEq _ _ (C.map_baseChangeTowerAlgEquiv_baseChange B B'))

/-- Definitional unfolding of `Subalgebra.cancelBaseChangeSubalgebraEquiv`. -/
theorem cancelBaseChangeSubalgebraEquiv_def
    (B B' : Type*) [CommSemiring B] [Algebra R B] [CommSemiring B'] [Algebra R B']
    [Algebra B B'] [IsScalarTower R B B'] (C : Subalgebra R A) :
    C.cancelBaseChangeSubalgebraEquiv B B' =
      ((TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv R B A B').subalgebraMap
        ((C.baseChange B).baseChange B')).trans
        (Subalgebra.equivOfEq _ _ (C.map_baseChangeTowerAlgEquiv_baseChange B B')) := by
  rfl

/-- Evaluating `Subalgebra.cancelBaseChangeSubalgebraEquiv` on an element `x` agrees in `B' ⊗[R] A`
with `TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv`. -/
@[simp, grind =]
theorem cancelBaseChangeSubalgebraEquiv_apply
    (B B' : Type*) [CommSemiring B] [Algebra R B] [CommSemiring B'] [Algebra R B']
    [Algebra B B'] [IsScalarTower R B B'] (C : Subalgebra R A)
    (x : (C.baseChange B).baseChange B') :
    (C.cancelBaseChangeSubalgebraEquiv B B' x : B' ⊗[R] A) =
      TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv R B A B'
        (x : B' ⊗[B] (B ⊗[R] A)) := by
  rfl

/-- Evaluating `(Subalgebra.cancelBaseChangeSubalgebraEquiv B B').symm` on an element `y` agrees in
`B' ⊗[B] (B ⊗[R] A)` with the inverse of
`TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv`. -/
@[simp, grind =]
theorem cancelBaseChangeSubalgebraEquiv_symm_apply
    (B B' : Type*) [CommSemiring B] [Algebra R B] [CommSemiring B'] [Algebra R B']
    [Algebra B B'] [IsScalarTower R B B'] (C : Subalgebra R A)
    (y : C.baseChange B') :
    ((C.cancelBaseChangeSubalgebraEquiv B B').symm y : B' ⊗[B] (B ⊗[R] A)) =
      (TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv R B A B').symm
        (y : B' ⊗[R] A) := by
  rfl

end TowerSemiring

section TowerCommSemiring

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

private theorem cancelBaseChange_toAlgHom_eq_baseChangeTowerAlgEquiv
    (B B' : Type*) [CommSemiring B] [Algebra R B] [CommSemiring B'] [Algebra R B']
    [Algebra B B'] [IsScalarTower R B B'] :
    (Algebra.TensorProduct.cancelBaseChange R B B' B' A).toAlgHom =
      (TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv R B A B').toAlgHom := by
  apply AlgHom.toLinearMap_injective
  ext
  simp

/-- Transitivity of `Subalgebra.baseChange` along a scalar tower `R → B → B'` for a commutative
`R`-algebra `A` via `Algebra.TensorProduct.cancelBaseChange`. -/
theorem map_cancelBaseChange_baseChange
    (B B' : Type*) [CommSemiring B] [Algebra R B] [CommSemiring B'] [Algebra R B']
    [Algebra B B'] [IsScalarTower R B B'] (C : Subalgebra R A) :
    ((C.baseChange B).baseChange B').map
        (Algebra.TensorProduct.cancelBaseChange R B B' B' A).toAlgHom =
      C.baseChange B' := by
  rw [cancelBaseChange_toAlgHom_eq_baseChangeTowerAlgEquiv]
  exact C.map_baseChangeTowerAlgEquiv_baseChange B B'

/-- Over a commutative `R`-algebra `A`, `Subalgebra.cancelBaseChangeSubalgebraEquiv` acts as
`Algebra.TensorProduct.cancelBaseChange`. -/
theorem cancelBaseChangeSubalgebraEquiv_eq_cancelBaseChange
    (B B' : Type*) [CommSemiring B] [Algebra R B] [CommSemiring B'] [Algebra R B']
    [Algebra B B'] [IsScalarTower R B B'] (C : Subalgebra R A)
    (x : (C.baseChange B).baseChange B') :
    (C.cancelBaseChangeSubalgebraEquiv B B' x : B' ⊗[R] A) =
      Algebra.TensorProduct.cancelBaseChange R B B' B' A (x : B' ⊗[B] (B ⊗[R] A)) := by
  rw [cancelBaseChangeSubalgebraEquiv_apply]
  exact DFunLike.congr_fun (cancelBaseChange_toAlgHom_eq_baseChangeTowerAlgEquiv B B').symm
    (x : B' ⊗[B] (B ⊗[R] A))

end TowerCommSemiring

end Subalgebra

/-! ### Base change of generated and finitely generated subalgebras -/

namespace Algebra

section Adjoin

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Commutation of subalgebra generation with scalar extension: extending scalars of
`Algebra.adjoin R s` along a commutative `R`-algebra `B` yields the `B`-subalgebra generated by
`{1 ⊗ₜ x | x ∈ s}` inside `B ⊗[R] A`. -/
theorem baseChange_adjoin (B : Type*) [CommSemiring B] [Algebra R B] (s : Set A) :
    (Algebra.adjoin R s).baseChange B = Algebra.adjoin B (((1 : B) ⊗ₜ[R] ·) '' s) := by
  let ι : A →ₐ[R] B ⊗[R] A := Algebra.TensorProduct.includeRight
  have hcoe : (((1 : B) ⊗ₜ[R] ·) '' ((Algebra.adjoin R s : Subalgebra R A) : Set A)) =
      (((Algebra.adjoin R (ι '' s) : Subalgebra R (B ⊗[R] A)) : Set (B ⊗[R] A))) := by
    rw [← AlgHom.map_adjoin ι s]
    rfl
  rw [(Algebra.adjoin R s).baseChange_eq_adjoin_one_tmul B, hcoe,
    Algebra.adjoin_adjoin_of_tower R]
  rfl

/-- Extending scalars of a monogenic `R`-subalgebra `Algebra.adjoin R {x}` along `B` yields the
monogenic `B`-subalgebra `Algebra.adjoin B {1 ⊗ₜ[R] x}`. -/
theorem baseChange_adjoin_singleton (B : Type*) [CommSemiring B] [Algebra R B] (x : A) :
    (Algebra.adjoin R ({x} : Set A)).baseChange B =
      Algebra.adjoin B ({(1 : B) ⊗ₜ[R] x} : Set (B ⊗[R] A)) := by
  rw [Algebra.baseChange_adjoin, Set.image_singleton]

end Adjoin

end Algebra

namespace Subalgebra

section FG

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Scalar extension preserves finite generation of subalgebras over arbitrary commutative
semirings. -/
theorem FG.baseChange {C : Subalgebra R A} (hC : C.FG) (B : Type*) [CommSemiring B]
    [Algebra R B] : (C.baseChange B).FG := by
  classical
  rcases hC with ⟨F, hF⟩
  refine ⟨F.image ((1 : B) ⊗ₜ[R] ·), ?_⟩
  rw [Finset.coe_image, ← Algebra.baseChange_adjoin, hF]

end FG

/-! ### Flat base change of subalgebras and binary intersections -/

section FlatEquiv

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- When `B` is a flat `R`-module, the natural `B`-algebra map `B ⊗[R] C →ₐ[B] B ⊗[R] A` maps
`B ⊗[R] C` isomorphically onto `C.baseChange B`. -/
noncomputable def flatBaseChangeAlgEquiv (B : Type*) [CommSemiring B] [Algebra R B]
    [Module.Flat R B] (C : Subalgebra R A) :
    B ⊗[R] C ≃ₐ[B] C.baseChange B :=
  AlgEquiv.ofInjective (Algebra.TensorProduct.map (AlgHom.id B B) C.val)
    (Module.Flat.lTensor_preserves_injective_linearMap C.val.toLinearMap Subtype.val_injective)

/-- Definitional unfolding of `Subalgebra.flatBaseChangeAlgEquiv`. -/
theorem flatBaseChangeAlgEquiv_def (B : Type*) [CommSemiring B] [Algebra R B] [Module.Flat R B]
    (C : Subalgebra R A) :
    C.flatBaseChangeAlgEquiv B =
      AlgEquiv.ofInjective (Algebra.TensorProduct.map (AlgHom.id B B) C.val)
        (Module.Flat.lTensor_preserves_injective_linearMap C.val.toLinearMap
          Subtype.val_injective) := by
  rfl

end FlatEquiv

section FlatEquivSimp

variable {R B A : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B] [Module.Flat R B]
  [Semiring A] [Algebra R A]

/-- Applying `Subalgebra.flatBaseChangeAlgEquiv` to a pure tensor `b ⊗ₜ[R] c` yields `b ⊗ₜ[R] c`
in `B ⊗[R] A`. -/
@[simp, grind =]
theorem coe_flatBaseChangeAlgEquiv_tmul (C : Subalgebra R A) (b : B) (c : C) :
    (C.flatBaseChangeAlgEquiv B (b ⊗ₜ[R] c) : B ⊗[R] A) = b ⊗ₜ[R] (c : A) := by
  rfl

/-- The inverse of `Subalgebra.flatBaseChangeAlgEquiv` sends a pure tensor `b ⊗ₜ[R] (c : A)` in
`C.baseChange B` back to `b ⊗ₜ[R] c` in `B ⊗[R] C`. -/
@[simp, grind =]
theorem flatBaseChangeAlgEquiv_symm_tmul (C : Subalgebra R A) (b : B) (c : C) :
    (C.flatBaseChangeAlgEquiv B).symm ⟨b ⊗ₜ[R] (c : A), Subalgebra.tmul_mem_baseChange c.2 b⟩ =
      b ⊗ₜ[R] c :=
  (C.flatBaseChangeAlgEquiv B).symm_apply_apply (b ⊗ₜ[R] c)

end FlatEquivSimp

end Subalgebra

namespace Submodule

section FlatInf

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- When `B` is a flat `R`-algebra over a commutative ring `R`, submodule scalar extension commutes
with binary intersections: `(p ⊓ q).baseChange B = p.baseChange B ⊓ q.baseChange B`. -/
theorem baseChange_inf_of_flat (B : Type*) [Ring B] [Algebra R B] [Module.Flat R B]
    (p q : Submodule R M) :
    (p ⊓ q).baseChange B = p.baseChange B ⊓ q.baseChange B := by
  have hpq : p ⊓ q = LinearMap.ker (p.mkQ.prod q.mkQ) := by
    rw [LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ]
  have hpB : p.baseChange B = LinearMap.ker (p.mkQ.baseChange B) := by
    rw [LinearMap.ker_baseChange_of_flat, Submodule.ker_mkQ]
  have hqB : q.baseChange B = LinearMap.ker (q.mkQ.baseChange B) := by
    rw [LinearMap.ker_baseChange_of_flat, Submodule.ker_mkQ]
  rw [hpq, ← LinearMap.ker_baseChange_of_flat, hpB, hqB]
  have hprod : (TensorProduct.prodRight R B B (M ⧸ p) (M ⧸ q)).toLinearMap ∘ₗ
      (p.mkQ.prod q.mkQ).baseChange B =
      (p.mkQ.baseChange B).prod (q.mkQ.baseChange B) :=
    TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ rfl
  ext z
  rw [LinearMap.mem_ker, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker,
    ← (TensorProduct.prodRight R B B (M ⧸ p) (M ⧸ q)).map_eq_zero_iff]
  change (TensorProduct.prodRight R B B (M ⧸ p) (M ⧸ q)).toLinearMap
      ((p.mkQ.prod q.mkQ).baseChange B z) = 0 ↔ _
  rw [← LinearMap.comp_apply, hprod, LinearMap.prod_apply, Prod.mk_eq_zero]
  rfl

end FlatInf

end Submodule

namespace Subalgebra

section FlatInf

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- When `B` is a flat commutative `R`-algebra over a commutative ring `R`, subalgebra scalar
extension commutes with binary intersections:
`(C₁ ⊓ C₂).baseChange B = C₁.baseChange B ⊓ C₂.baseChange B`. -/
theorem baseChange_inf_of_flat (B : Type*) [CommRing B] [Algebra R B] [Module.Flat R B]
    (C₁ C₂ : Subalgebra R A) :
    (C₁ ⊓ C₂).baseChange B = C₁.baseChange B ⊓ C₂.baseChange B := by
  apply Subalgebra.toSubmodule_injective
  rw [Subalgebra.toSubmodule_baseChange, Algebra.inf_toSubmodule, Algebra.inf_toSubmodule,
    Subalgebra.toSubmodule_baseChange, Subalgebra.toSubmodule_baseChange,
    Submodule.baseChange_inf_of_flat]

end FlatInf

end Subalgebra

/-! ### Non-flat intersection counterexample over `ℤ` and `ZMod 2` and flat witnesses over `ℚ` -/

namespace TrivSqZeroExt

section BaseChangeCounterexample

private lemma mem_adjoin_int_inr_iff (m : ℤ × ℤ) (x : TrivSqZeroExt ℤ (ℤ × ℤ)) :
    x ∈ Algebra.adjoin ℤ ({TrivSqZeroExt.inr m} : Set (TrivSqZeroExt ℤ (ℤ × ℤ))) ↔
      ∃ a : ℤ, x.snd = a • m := by
  constructor
  · intro hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro y (rfl : y = TrivSqZeroExt.inr m)
      exact ⟨1, (one_smul ℤ m).symm⟩
    · intro r
      exact ⟨0, by simp⟩
    · rintro y₁ y₂ - - ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
      exact ⟨a₁ + a₂, by rw [TrivSqZeroExt.snd_add, ha₁, ha₂, add_smul]⟩
    · rintro y₁ y₂ - - ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
      refine ⟨y₁.fst * a₂ + a₁ * y₂.fst, ?_⟩
      change y₁.fst • y₂.snd + MulOpposite.op y₂.fst • y₁.snd = _
      rw [op_smul_eq_smul, ha₁, ha₂, smul_smul, smul_smul, add_smul, mul_comm y₂.fst a₁]
  · rintro ⟨a, ha⟩
    have hx : x = algebraMap ℤ (TrivSqZeroExt ℤ (ℤ × ℤ)) x.fst + a • TrivSqZeroExt.inr m := by
      apply TrivSqZeroExt.ext
      · simp
      · simp [ha]
    rw [hx]
    exact add_mem (Subalgebra.algebraMap_mem _ x.fst)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin rfl) a)

private def sndFstIntLinearMap : TrivSqZeroExt ℤ (ℤ × ℤ) →ₗ[ℤ] ℤ :=
  (LinearMap.fst ℤ ℤ ℤ).comp (TrivSqZeroExt.sndHom ℤ (ℤ × ℤ))

private def sndSndIntLinearMap : TrivSqZeroExt ℤ (ℤ × ℤ) →ₗ[ℤ] ℤ :=
  (LinearMap.snd ℤ ℤ ℤ).comp (TrivSqZeroExt.sndHom ℤ (ℤ × ℤ))

/-- In the trivial square-zero extension `TrivSqZeroExt ℤ (ℤ × ℤ)`, the monogenic `ℤ`-subalgebras
generated by `inr (1, 0)` and `inr (1, 2)` intersect in the scalar subalgebra `⊥`. -/
theorem adjoin_inr_one_zero_inf_adjoin_inr_one_two_eq_bot :
    Algebra.adjoin ℤ ({TrivSqZeroExt.inr ((1, 0) : ℤ × ℤ)} : Set (TrivSqZeroExt ℤ (ℤ × ℤ))) ⊓
      Algebra.adjoin ℤ ({TrivSqZeroExt.inr ((1, 2) : ℤ × ℤ)} :
        Set (TrivSqZeroExt ℤ (ℤ × ℤ))) = ⊥ := by
  refine eq_bot_iff.mpr fun x ⟨hx1, hx2⟩ ↦ ?_
  obtain ⟨a, ha⟩ := (mem_adjoin_int_inr_iff (1, 0) x).mp hx1
  obtain ⟨b, hb⟩ := (mem_adjoin_int_inr_iff (1, 2) x).mp hx2
  have hab : a • ((1, 0) : ℤ × ℤ) = b • ((1, 2) : ℤ × ℤ) := ha.symm.trans hb
  have hb0 : b = 0 := by
    have h2 : (0 : ℤ) = 2 * b := by simpa [Prod.smul_mk, mul_comm] using congrArg Prod.snd hab
    omega
  have ha0 : a = 0 := by
    have h1 : a = b := by simpa [Prod.smul_mk] using congrArg Prod.fst hab
    omega
  have hsnd : x.snd = 0 := by simp [ha, ha0]
  rw [Algebra.mem_bot]
  refine ⟨x.fst, ?_⟩
  apply TrivSqZeroExt.ext <;> simp [hsnd]

/-- Base-changing the intersection `ℤ[inr (1, 0)] ⊓ ℤ[inr (1, 2)]` in `TrivSqZeroExt ℤ (ℤ × ℤ)` to
`ZMod 2` yields `⊥`. -/
theorem baseChange_zmod_two_adjoin_inr_one_zero_inf_eq_bot :
    (Algebra.adjoin ℤ ({TrivSqZeroExt.inr ((1, 0) : ℤ × ℤ)} : Set (TrivSqZeroExt ℤ (ℤ × ℤ))) ⊓
      Algebra.adjoin ℤ ({TrivSqZeroExt.inr ((1, 2) : ℤ × ℤ)} :
        Set (TrivSqZeroExt ℤ (ℤ × ℤ)))).baseChange (ZMod 2) = ⊥ := by
  rw [adjoin_inr_one_zero_inf_adjoin_inr_one_two_eq_bot, Subalgebra.baseChange_bot]

/-- Over `B = ZMod 2`, the pure tensor `1 ⊗ₜ[ℤ] inr (1, 0)` belongs to both base-changed
subalgebras `(ℤ[inr (1, 0)]).baseChange (ZMod 2)` and `(ℤ[inr (1, 2)]).baseChange (ZMod 2)`. -/
theorem one_tmul_inr_one_zero_mem_baseChange_zmod_two_inf :
    (1 : ZMod 2) ⊗ₜ[ℤ] (TrivSqZeroExt.inr ((1, 0) : ℤ × ℤ) : TrivSqZeroExt ℤ (ℤ × ℤ)) ∈
      (Algebra.adjoin ℤ
        ({TrivSqZeroExt.inr ((1, 0) : ℤ × ℤ)} : Set (TrivSqZeroExt ℤ (ℤ × ℤ)))).baseChange
          (ZMod 2) ⊓
      (Algebra.adjoin ℤ
        ({TrivSqZeroExt.inr ((1, 2) : ℤ × ℤ)} : Set (TrivSqZeroExt ℤ (ℤ × ℤ)))).baseChange
          (ZMod 2) := by
  refine ⟨Subalgebra.one_tmul_mem_baseChange (Algebra.subset_adjoin rfl), ?_⟩
  have heq :
      (1 : ZMod 2) ⊗ₜ[ℤ] (TrivSqZeroExt.inr ((1, 0) : ℤ × ℤ) : TrivSqZeroExt ℤ (ℤ × ℤ)) =
        (1 : ZMod 2) ⊗ₜ[ℤ] (TrivSqZeroExt.inr ((1, 2) : ℤ × ℤ) : TrivSqZeroExt ℤ (ℤ × ℤ)) := by
    have hsub : (TrivSqZeroExt.inr ((1, 2) : ℤ × ℤ) : TrivSqZeroExt ℤ (ℤ × ℤ)) =
        TrivSqZeroExt.inr ((1, 0) : ℤ × ℤ) + (2 : ℤ) • TrivSqZeroExt.inr ((0, 1) : ℤ × ℤ) := by
      apply TrivSqZeroExt.ext
      · simp
      · decide
    rw [hsub, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    have h2 : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
    rw [h2, TensorProduct.zero_tmul, add_zero]
  rw [heq]
  exact Subalgebra.one_tmul_mem_baseChange (Algebra.subset_adjoin rfl)

/-- Over `B = ZMod 2`, the pure tensor `1 ⊗ₜ[ℤ] inr (1, 0)` does not lie in the base change of
`ℤ[inr (1, 0)] ⊓ ℤ[inr (1, 2)]`. -/
theorem one_tmul_inr_one_zero_notMem_baseChange_zmod_two_inf :
    (1 : ZMod 2) ⊗ₜ[ℤ] (TrivSqZeroExt.inr ((1, 0) : ℤ × ℤ) : TrivSqZeroExt ℤ (ℤ × ℤ)) ∉
      (Algebra.adjoin ℤ ({TrivSqZeroExt.inr ((1, 0) : ℤ × ℤ)} : Set (TrivSqZeroExt ℤ (ℤ × ℤ))) ⊓
        Algebra.adjoin ℤ ({TrivSqZeroExt.inr ((1, 2) : ℤ × ℤ)} :
          Set (TrivSqZeroExt ℤ (ℤ × ℤ)))).baseChange (ZMod 2) := by
  rw [baseChange_zmod_two_adjoin_inr_one_zero_inf_eq_bot, Algebra.mem_bot]
  let π : ZMod 2 ⊗[ℤ] TrivSqZeroExt ℤ (ℤ × ℤ) →ₗ[ZMod 2] ZMod 2 :=
    (TensorProduct.AlgebraTensorModule.rid ℤ (ZMod 2) (ZMod 2)).toLinearMap.comp
      (sndFstIntLinearMap.baseChange (ZMod 2))
  rintro ⟨b, hb⟩
  have hval := congrArg π hb
  have h1 : π (algebraMap (ZMod 2) (ZMod 2 ⊗[ℤ] TrivSqZeroExt ℤ (ℤ × ℤ)) b) = 0 := by
    change π (b ⊗ₜ[ℤ] (1 : TrivSqZeroExt ℤ (ℤ × ℤ))) = 0
    simp [π, sndFstIntLinearMap]
  have h2 :
      π ((1 : ZMod 2) ⊗ₜ[ℤ] (TrivSqZeroExt.inr ((1, 0) : ℤ × ℤ) : TrivSqZeroExt ℤ (ℤ × ℤ))) =
        1 := by
    simp [π, sndFstIntLinearMap]
  rw [h1, h2] at hval
  exact zero_ne_one hval

/-- Without flatness of `B = ZMod 2` over `R = ℤ`, scalar extension of subalgebras in
`TrivSqZeroExt ℤ (ℤ × ℤ)` fails to commute with binary intersections:
`(C₁ ⊓ C₂).baseChange (ZMod 2) < C₁.baseChange (ZMod 2) ⊓ C₂.baseChange (ZMod 2)`. -/
theorem baseChange_zmod_two_adjoin_inr_inf_lt :
    (Algebra.adjoin ℤ ({TrivSqZeroExt.inr ((1, 0) : ℤ × ℤ)} : Set (TrivSqZeroExt ℤ (ℤ × ℤ))) ⊓
      Algebra.adjoin ℤ ({TrivSqZeroExt.inr ((1, 2) : ℤ × ℤ)} :
        Set (TrivSqZeroExt ℤ (ℤ × ℤ)))).baseChange (ZMod 2) <
      (Algebra.adjoin ℤ
        ({TrivSqZeroExt.inr ((1, 0) : ℤ × ℤ)} : Set (TrivSqZeroExt ℤ (ℤ × ℤ)))).baseChange
          (ZMod 2) ⊓
      (Algebra.adjoin ℤ
        ({TrivSqZeroExt.inr ((1, 2) : ℤ × ℤ)} : Set (TrivSqZeroExt ℤ (ℤ × ℤ)))).baseChange
          (ZMod 2) := by
  refine lt_of_le_of_ne (Subalgebra.baseChange_inf_le _ _) fun hEq ↦ ?_
  exact one_tmul_inr_one_zero_notMem_baseChange_zmod_two_inf
    (hEq ▸ one_tmul_inr_one_zero_mem_baseChange_zmod_two_inf)

/-- Over the flat `ℤ`-algebra `ℚ`, the base-changed subalgebras `(ℤ[inr (1, 0)]).baseChange ℚ` and
`(ℤ[inr (1, 2)]).baseChange ℚ` intersect in `⊥`, contrasting with the non-flat `ZMod 2` failure. -/
theorem baseChange_rat_adjoin_inr_inf_eq_bot :
    (Algebra.adjoin ℤ
      ({TrivSqZeroExt.inr ((1, 0) : ℤ × ℤ)} : Set (TrivSqZeroExt ℤ (ℤ × ℤ)))).baseChange ℚ ⊓
    (Algebra.adjoin ℤ
      ({TrivSqZeroExt.inr ((1, 2) : ℤ × ℤ)} : Set (TrivSqZeroExt ℤ (ℤ × ℤ)))).baseChange ℚ =
      ⊥ := by
  rw [← Subalgebra.baseChange_inf_of_flat, adjoin_inr_one_zero_inf_adjoin_inr_one_two_eq_bot,
    Subalgebra.baseChange_bot]

end BaseChangeCounterexample

end TrivSqZeroExt

namespace Subalgebra

section BaseChangeCounterexampleWitnesses

/-- Nontrivial witness over `R = ℤ` and flat `B = ℚ` in `TrivSqZeroExt ℤ (ℤ × ℤ)` where two distinct
`ℤ`-subalgebras `C₁ ≠ C₂` satisfy `⊥ < (C₁ ⊓ C₂).baseChange ℚ < ⊤` and
`(C₁ ⊓ C₂).baseChange ℚ = C₁.baseChange ℚ ⊓ C₂.baseChange ℚ`. -/
theorem exists_flat_baseChange_inf_rat :
    ∃ C₁ C₂ : Subalgebra ℤ (TrivSqZeroExt ℤ (ℤ × ℤ)),
      Module.Flat ℤ ℚ ∧ C₁ ≠ C₂ ∧ ⊥ < (C₁ ⊓ C₂).baseChange ℚ ∧
        (C₁ ⊓ C₂).baseChange ℚ < ⊤ ∧
        (C₁ ⊓ C₂).baseChange ℚ = C₁.baseChange ℚ ⊓ C₂.baseChange ℚ := by
  let C₁ : Subalgebra ℤ (TrivSqZeroExt ℤ (ℤ × ℤ)) :=
    Algebra.adjoin ℤ {TrivSqZeroExt.inr (1, 0)}
  let C₂ : Subalgebra ℤ (TrivSqZeroExt ℤ (ℤ × ℤ)) :=
    Algebra.adjoin ℤ {TrivSqZeroExt.inr (2, 0)}
  refine ⟨C₁, C₂, inferInstance, ?_, ?_, ?_, Subalgebra.baseChange_inf_of_flat ℚ C₁ C₂⟩
  · intro hEq
    have hmem : (TrivSqZeroExt.inr ((1, 0) : ℤ × ℤ) : TrivSqZeroExt ℤ (ℤ × ℤ)) ∈ C₂ :=
      hEq ▸ Algebra.subset_adjoin rfl
    obtain ⟨a, ha⟩ := (TrivSqZeroExt.mem_adjoin_int_inr_iff (2, 0) _).mp hmem
    have h1 : (1 : ℤ) = 2 * a := by simpa [Prod.smul_mk, mul_comm] using congrArg Prod.fst ha
    omega
  · refine lt_of_le_of_ne bot_le fun hbot ↦ ?_
    have hmem2 : (TrivSqZeroExt.inr ((2, 0) : ℤ × ℤ) : TrivSqZeroExt ℤ (ℤ × ℤ)) ∈ C₁ ⊓ C₂ :=
      ⟨(TrivSqZeroExt.mem_adjoin_int_inr_iff (1, 0) _).mpr ⟨2, by decide⟩,
        Algebra.subset_adjoin rfl⟩
    have htmul : (1 : ℚ) ⊗ₜ[ℤ] (TrivSqZeroExt.inr ((2, 0) : ℤ × ℤ) : TrivSqZeroExt ℤ (ℤ × ℤ)) ∈
        (⊥ : Subalgebra ℚ (ℚ ⊗[ℤ] TrivSqZeroExt ℤ (ℤ × ℤ))) :=
      hbot ▸ Subalgebra.one_tmul_mem_baseChange hmem2
    let π₁ : ℚ ⊗[ℤ] TrivSqZeroExt ℤ (ℤ × ℤ) →ₗ[ℚ] ℚ :=
      (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ).toLinearMap.comp
        (TrivSqZeroExt.sndFstIntLinearMap.baseChange ℚ)
    rw [Algebra.mem_bot] at htmul
    obtain ⟨q, hq⟩ := htmul
    have hval := congrArg π₁ hq
    have hq0 : π₁ (algebraMap ℚ (ℚ ⊗[ℤ] TrivSqZeroExt ℤ (ℤ × ℤ)) q) = 0 := by
      change π₁ (q ⊗ₜ[ℤ] (1 : TrivSqZeroExt ℤ (ℤ × ℤ))) = 0
      simp [π₁, TrivSqZeroExt.sndFstIntLinearMap]
    have hq2 :
        π₁ ((1 : ℚ) ⊗ₜ[ℤ] (TrivSqZeroExt.inr ((2, 0) : ℤ × ℤ) : TrivSqZeroExt ℤ (ℤ × ℤ))) = 2 := by
      simp [π₁, TrivSqZeroExt.sndFstIntLinearMap]
    rw [hq0, hq2] at hval
    norm_num at hval
  · refine lt_of_le_of_ne le_top fun htop ↦ ?_
    let π₂ : ℚ ⊗[ℤ] TrivSqZeroExt ℤ (ℤ × ℤ) →ₗ[ℚ] ℚ :=
      (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ).toLinearMap.comp
        (TrivSqZeroExt.sndSndIntLinearMap.baseChange ℚ)
    have hmem01 : (1 : ℚ) ⊗ₜ[ℤ] (TrivSqZeroExt.inr ((0, 1) : ℤ × ℤ) : TrivSqZeroExt ℤ (ℤ × ℤ)) ∈
        (C₁ ⊓ C₂).baseChange ℚ := htop ▸ Algebra.mem_top
    have hmemC1 : (1 : ℚ) ⊗ₜ[ℤ] (TrivSqZeroExt.inr ((0, 1) : ℤ × ℤ) : TrivSqZeroExt ℤ (ℤ × ℤ)) ∈
        Subalgebra.toSubmodule (C₁.baseChange ℚ) :=
      (Subalgebra.baseChange_mono ℚ inf_le_left) hmem01
    rw [Subalgebra.toSubmodule_baseChange, Submodule.baseChange_eq_span] at hmemC1
    have hker : Submodule.span ℚ ((Subalgebra.toSubmodule C₁).map
        (TensorProduct.mk ℤ ℚ (TrivSqZeroExt ℤ (ℤ × ℤ)) 1)) ≤ LinearMap.ker π₂ := by
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨a, ha⟩ := (TrivSqZeroExt.mem_adjoin_int_inr_iff (1, 0) x).mp hx
      have hsnd2 : x.snd.2 = 0 := by simpa [Prod.smul_mk] using congrArg Prod.snd ha
      simp [LinearMap.mem_ker, π₂, TrivSqZeroExt.sndSndIntLinearMap, hsnd2]
    have hzero :
        π₂ ((1 : ℚ) ⊗ₜ[ℤ] (TrivSqZeroExt.inr ((0, 1) : ℤ × ℤ) : TrivSqZeroExt ℤ (ℤ × ℤ))) = 0 :=
      hker hmemC1
    have hone :
        π₂ ((1 : ℚ) ⊗ₜ[ℤ] (TrivSqZeroExt.inr ((0, 1) : ℤ × ℤ) : TrivSqZeroExt ℤ (ℤ × ℤ))) = 1 := by
      simp [π₂, TrivSqZeroExt.sndSndIntLinearMap]
    rw [hone] at hzero
    exact one_ne_zero hzero

/-- Existential non-flat sharpness witness over `R = ℤ` and `B = ZMod 2` in
`TrivSqZeroExt ℤ (ℤ × ℤ)`: two finitely generated `ℤ`-subalgebras with `C₁ ⊓ C₂ = ⊥` satisfy
`(C₁ ⊓ C₂).baseChange (ZMod 2) < C₁.baseChange (ZMod 2) ⊓ C₂.baseChange (ZMod 2)`. -/
theorem exists_baseChange_inf_lt_zmod_two :
    ∃ C₁ C₂ : Subalgebra ℤ (TrivSqZeroExt ℤ (ℤ × ℤ)),
      C₁.FG ∧ C₂.FG ∧ C₁ ⊓ C₂ = ⊥ ∧
        (C₁ ⊓ C₂).baseChange (ZMod 2) < C₁.baseChange (ZMod 2) ⊓ C₂.baseChange (ZMod 2) :=
  ⟨Algebra.adjoin ℤ {TrivSqZeroExt.inr (1, 0)}, Algebra.adjoin ℤ {TrivSqZeroExt.inr (1, 2)},
    ⟨{TrivSqZeroExt.inr (1, 0)}, by simp⟩, ⟨{TrivSqZeroExt.inr (1, 2)}, by simp⟩,
    TrivSqZeroExt.adjoin_inr_one_zero_inf_adjoin_inr_one_two_eq_bot,
    TrivSqZeroExt.baseChange_zmod_two_adjoin_inr_inf_lt⟩

end BaseChangeCounterexampleWitnesses

end Subalgebra

end
