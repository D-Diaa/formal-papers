/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Decomposition
public import TauCeti.LinearAlgebra.GradedCorrespondence.Hom
public import TauCeti.LinearAlgebra.GradedCorrespondence.RestrictScalars

import TauCeti.Algebra.DirectSum.BaseChange
import TauCeti.Algebra.Module.GradedModule.Trivial

/-!
# Scalar Restriction, Flatness-Free Base Change, and Componentwise Product Correspondences

This module develops scalar functors and componentwise binary products for graded correspondences:

1. **Componentwise product decompositions (`PaperLib.DirectSum.Decomposition.prod`)**: internal
   direct-sum decomposition of `U₁ × U₂` into `(𝒰₁ i).prod (𝒰₂ i)` over an arbitrary index
   type `ι`.
2. **Scalar restriction of total lifts, total transfers, and correspondence morphisms**:
   compatibility of `TauCeti.GradedCorrespondence.restrictScalars` with `liftLeftTotal` and
   `totalTransfer`, together with functorial scalar restriction
   `PaperLib.GradedCorrespondence.Hom.restrictScalars` of correspondence morphisms.
3. **Flatness-free scalar extension (`PaperLib.GradedCorrespondence.baseChange`)**: over any
   commutative semiring `R` and arbitrary commutative `R`-algebra `S` (without flatness), extending
   total lifts along `S ⊗[R] -` defines a base-changed graded correspondence `baseChange C S`
   commuting with `symm`, `liftLeftTotal`, `totalTransfer`, and pure-tensor piece transfers, with a
   canonical scalar-extension morphism `PaperLib.GradedCorrespondence.toBaseChangeHom` from `C` to
   `(baseChange C S).restrictScalars R`.
4. **Componentwise product correspondences (`PaperLib.GradedCorrespondence.prod`)**: binary
   products of graded correspondences over shared degree types and admissible sets, coordinate
   projection morphisms `fstHom` and `sndHom`, and componentwise formulas for `liftLeftTotal`,
   `totalTransfer`, and homogeneous piece transfers.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.DirectSum.Decomposition.prod`: componentwise internal direct-sum decomposition of
  `U₁ × U₂` into `(𝒰₁ i).prod (𝒰₂ i)` over an arbitrary index type `ι`.
* `PaperLib.GradedCorrespondence.Hom.restrictScalars`: scalar restriction of correspondence
  morphisms along a compatible scalar tower.
* `PaperLib.GradedCorrespondence.baseChange`, `PaperLib.GradedCorrespondence.toBaseChangeHom`:
  flatness-free scalar extension `S ⊗[R] -` of a graded correspondence and the canonical
  scalar-extension morphism `C → (baseChange C S).restrictScalars R`.
* `PaperLib.GradedCorrespondence.prod`, `PaperLib.GradedCorrespondence.fstHom`,
  `PaperLib.GradedCorrespondence.sndHom`: componentwise product correspondences and coordinate
  projection morphisms.

## Main results

* `PaperLib.DirectSum.coe_decompose_prod`, `PaperLib.DirectSum.decompose_prod_apply`: coordinate
  formulas for homogeneous projections in the componentwise product decomposition.
* `PaperLib.GradedCorrespondence.restrictScalars_liftLeftTotal`,
  `PaperLib.GradedCorrespondence.restrictScalars_totalTransfer`,
  `PaperLib.GradedCorrespondence.Hom.restrictScalars_id`,
  `PaperLib.GradedCorrespondence.Hom.restrictScalars_comp`: compatibility of scalar restriction
  with total lifts, total transfers, identity morphisms, and composition.
* `PaperLib.GradedCorrespondence.baseChange_symm`,
  `PaperLib.GradedCorrespondence.baseChange_liftLeftTotal`,
  `PaperLib.GradedCorrespondence.baseChange_totalTransfer`,
  `PaperLib.GradedCorrespondence.baseChange_transfer_toBaseChange_tmul`: compatibility of
  flatness-free base change with leg reversal, total lifts, total transfers, and pure-tensor piece
  transfers.
* `PaperLib.GradedCorrespondence.prod_symm`,
  `PaperLib.GradedCorrespondence.prod_liftLeftTotal`,
  `PaperLib.GradedCorrespondence.prod_totalTransfer`,
  `PaperLib.GradedCorrespondence.coe_prod_transfer_apply`,
  `PaperLib.GradedCorrespondence.prod_transfer_apply`: leg reversal, total lift, total transfer,
  and homogeneous piece transfer formulas for product correspondences.
* `PaperLib.GradedCorrespondence.exists_nontrivial_prod_decomposition_int`,
  `PaperLib.GradedCorrespondence.exists_nontrivial_prod_and_baseChange_totalTransfer_int`:
  nontrivial `ℤ`-module existence results exercising `Decomposition.prod`, `prod`, `baseChange`,
  and `restrictScalars`.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Softcover edition of the 2nd
  printing 1989, Springer-Verlag, Berlin, Ch. II, Sections 1–5, ISBN 3-540-64243-9.
* [C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*] (2004), Lecture Notes in
  Mathematics 1836, Springer, doi:10.1007/b94904.
* [T. Y. Lam, *Lectures on Modules and Rings*][lam_1999] (1999), Graduate Texts in Mathematics
  189, Springer, doi:10.1007/978-1-4612-0525-8.

## Tags

graded correspondence, direct sum, scalar restriction, base change, tensor product, product
-/

open scoped _root_.DirectSum TensorProduct

public section

namespace PaperLib

namespace DirectSum

section ProdDecomposition

open _root_.DirectSum

variable {R U₁ U₂ ι : Type*} [Semiring R]
  [AddCommMonoid U₁] [Module R U₁] [AddCommMonoid U₂] [Module R U₂] [DecidableEq ι]
  (𝒰₁ : ι → Submodule R U₁) [_root_.DirectSum.Decomposition 𝒰₁]
  (𝒰₂ : ι → Submodule R U₂) [_root_.DirectSum.Decomposition 𝒰₂]

/-- Componentwise internal direct-sum decomposition of a product `U₁ × U₂` of internally decomposed
`R`-modules over an arbitrary index type `ι`. -/
@[instance_reducible, expose]
def Decomposition.prod : _root_.DirectSum.Decomposition fun i ↦ (𝒰₁ i).prod (𝒰₂ i) :=
  let inlPiece (i : ι) : 𝒰₁ i →ₗ[R] (𝒰₁ i).prod (𝒰₂ i) :=
    ((LinearMap.inl R U₁ U₂).comp (𝒰₁ i).subtype).codRestrict ((𝒰₁ i).prod (𝒰₂ i))
      fun x ↦ ⟨x.property, (𝒰₂ i).zero_mem⟩
  let inrPiece (i : ι) : 𝒰₂ i →ₗ[R] (𝒰₁ i).prod (𝒰₂ i) :=
    ((LinearMap.inr R U₁ U₂).comp (𝒰₂ i).subtype).codRestrict ((𝒰₁ i).prod (𝒰₂ i))
      fun x ↦ ⟨(𝒰₁ i).zero_mem, x.property⟩
  let decomp : U₁ × U₂ →ₗ[R] ⨁ i, (𝒰₁ i).prod (𝒰₂ i) :=
    (lmap inlPiece).comp
        ((decomposeLinearEquiv 𝒰₁).toLinearMap.comp (LinearMap.fst R U₁ U₂)) +
      (lmap inrPiece).comp
        ((decomposeLinearEquiv 𝒰₂).toLinearMap.comp (LinearMap.snd R U₁ U₂))
  have hmem : ∀ (i : ι) {x₁ : U₁} {x₂ : U₂} (hx₁ : x₁ ∈ 𝒰₁ i) (hx₂ : x₂ ∈ 𝒰₂ i),
      decomp (x₁, x₂) = lof R ι (fun k ↦ (𝒰₁ k).prod (𝒰₂ k)) i ⟨(x₁, x₂), hx₁, hx₂⟩ := by
    intro i x₁ x₂ hx₁ hx₂
    simp only [decomp, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, LinearEquiv.coe_coe]
    rw [decomposeLinearEquiv_apply_coe 𝒰₁ i ⟨x₁, hx₁⟩,
      decomposeLinearEquiv_apply_coe 𝒰₂ i ⟨x₂, hx₂⟩, lmap_lof, lmap_lof, ← map_add]
    refine congrArg (lof R ι (fun k ↦ (𝒰₁ k).prod (𝒰₂ k)) i) (Subtype.ext ?_)
    change (x₁, (0 : U₂)) + ((0 : U₁), x₂) = (x₁, x₂)
    simp
  _root_.DirectSum.Decomposition.ofLinearMap (fun i ↦ (𝒰₁ i).prod (𝒰₂ i)) decomp
    (by
      apply LinearMap.prod_ext
      · refine decompose_lhom_ext 𝒰₁ fun i ↦ LinearMap.ext fun x₁ ↦ ?_
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.inl_apply,
          LinearMap.id_apply]
        rw [hmem i x₁.property (𝒰₂ i).zero_mem, coeLinearMap_lof]
      · refine decompose_lhom_ext 𝒰₂ fun i ↦ LinearMap.ext fun x₂ ↦ ?_
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.inr_apply,
          LinearMap.id_apply]
        rw [hmem i (𝒰₁ i).zero_mem x₂.property, coeLinearMap_lof])
    (linearMap_ext R fun i ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, coeLinearMap_lof, LinearMap.id_apply]
      exact hmem i x.property.1 x.property.2)

attribute [scoped instance] Decomposition.prod

/-- Projecting a pair `x : U₁ × U₂` onto the `i`-th homogeneous piece of the product decomposition
projects each coordinate onto its `i`-th homogeneous piece. -/
theorem coe_decompose_prod (x : U₁ × U₂) (i : ι) :
    (decompose (fun i ↦ (𝒰₁ i).prod (𝒰₂ i)) x i : U₁ × U₂) =
      ((decompose 𝒰₁ x.1 i : U₁), (decompose 𝒰₂ x.2 i : U₂)) :=
  Prod.ext
    (map_decompose_shift (fun k ↦ (𝒰₁ k).prod (𝒰₂ k)) 𝒰₁
      (LinearMap.fst R U₁ U₂).toAddMonoidHom _root_.id Function.injective_id
      (fun _ _ h ↦ (Submodule.mem_prod.mp h).1) i x)
    (map_decompose_shift (fun k ↦ (𝒰₁ k).prod (𝒰₂ k)) 𝒰₂
      (LinearMap.snd R U₁ U₂).toAddMonoidHom _root_.id Function.injective_id
      (fun _ _ h ↦ (Submodule.mem_prod.mp h).2) i x)

/-- Subtype-level formula for the `i`-th component of the product decomposition on `U₁ × U₂`. -/
theorem decompose_prod_apply (x : U₁ × U₂) (i : ι) :
    decompose (fun i ↦ (𝒰₁ i).prod (𝒰₂ i)) x i =
      ⟨((decompose 𝒰₁ x.1 i : U₁), (decompose 𝒰₂ x.2 i : U₂)),
        (decompose 𝒰₁ x.1 i).property, (decompose 𝒰₂ x.2 i).property⟩ :=
  Subtype.ext (coe_decompose_prod 𝒰₁ 𝒰₂ x i)

end ProdDecomposition

end DirectSum

section GradedCorrespondence

open TauCeti
open TauCeti.GradedCorrespondence

namespace GradedCorrespondence

section RestrictScalarsDefs

variable {S B U V B' U' V' ι κ ι' κ' : Type*} [Semiring S]
  [AddCommMonoid B] [Module S B] [AddCommMonoid U] [Module S U] [AddCommMonoid V] [Module S V]
  [AddCommMonoid B'] [Module S B'] [AddCommMonoid U'] [Module S U']
  [AddCommMonoid V'] [Module S V']
  {𝒰 : ι → Submodule S U} {𝒱 : κ → Submodule S V} {I : Set ι} {J : Set κ}
  {𝒰' : ι' → Submodule S U'} {𝒱' : κ' → Submodule S V'} {I' : Set ι'} {J' : Set κ'}

/-- Restrict an `S`-linear correspondence morphism to an `R`-linear correspondence morphism along a
compatible scalar tower. -/
def Hom.restrictScalars
    {C : GradedCorrespondence (B := B) 𝒰 𝒱 I J}
    {D : GradedCorrespondence (B := B') 𝒰' 𝒱' I' J'}
    {σ : ι → ι'} {τ : κ → κ'}
    (f : Hom C D σ τ) (R : Type*) [Semiring R] [SMul R S]
    [Module R B] [Module R U] [Module R V]
    [IsScalarTower R S B] [IsScalarTower R S U] [IsScalarTower R S V]
    [Module R B'] [Module R U'] [Module R V']
    [IsScalarTower R S B'] [IsScalarTower R S U'] [IsScalarTower R S V'] :
    Hom (C.restrictScalars R) (D.restrictScalars R) σ τ where
  middle := f.middle.restrictScalars R
  left := f.left.restrictScalars R
  right := f.right.restrictScalars R
  left_comm := by ext b; simp
  right_comm := by ext b; simp
  left_mem i x hx := f.left_mem i x hx
  right_mem j y hy := f.right_mem j y hy
  admissible_left := f.admissible_left
  admissible_right := f.admissible_right
  middle_liftLeft i a := by
    rw [restrictScalars_liftLeft_apply, restrictScalars_liftLeft_apply,
      LinearMap.restrictScalars_apply]
    exact f.middle_liftLeft i ⟨a.1, a.2⟩
  middle_liftRight j a := by
    rw [restrictScalars_liftRight_apply, restrictScalars_liftRight_apply,
      LinearMap.restrictScalars_apply]
    exact f.middle_liftRight j ⟨a.1, a.2⟩

end RestrictScalarsDefs

section RestrictScalarsLemmas

variable {R S B U V B' U' V' B'' U'' V'' ι κ ι' κ' ι'' κ'' : Type*}
  [Semiring R] [Semiring S] [SMul R S]
  [AddCommMonoid B] [Module S B] [Module R B] [IsScalarTower R S B]
  [AddCommMonoid U] [Module S U] [Module R U] [IsScalarTower R S U]
  [AddCommMonoid V] [Module S V] [Module R V] [IsScalarTower R S V]
  [AddCommMonoid B'] [Module S B'] [Module R B'] [IsScalarTower R S B']
  [AddCommMonoid U'] [Module S U'] [Module R U'] [IsScalarTower R S U']
  [AddCommMonoid V'] [Module S V'] [Module R V'] [IsScalarTower R S V']
  [AddCommMonoid B''] [Module S B''] [Module R B''] [IsScalarTower R S B'']
  [AddCommMonoid U''] [Module S U''] [Module R U''] [IsScalarTower R S U'']
  [AddCommMonoid V''] [Module S V''] [Module R V''] [IsScalarTower R S V'']
  {𝒰 : ι → Submodule S U} {𝒱 : κ → Submodule S V} {I : Set ι} {J : Set κ}
  {𝒰' : ι' → Submodule S U'} {𝒱' : κ' → Submodule S V'} {I' : Set ι'} {J' : Set κ'}
  {𝒰'' : ι'' → Submodule S U''} {𝒱'' : κ'' → Submodule S V''}
  {I'' : Set ι''} {J'' : Set κ''}

/-- Restricting scalars on a graded correspondence commutes with forming the left total lift. -/
@[simp]
theorem restrictScalars_liftLeftTotal [DecidableEq ι] [_root_.DirectSum.Decomposition 𝒰]
    (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J) :
    (C.restrictScalars R).liftLeftTotal = C.liftLeftTotal.restrictScalars R := by
  symm
  apply (C.restrictScalars R).eq_liftLeftTotal
  · intro i
    ext a
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.restrictScalars_apply,
      restrictScalars_liftLeft_apply]
    exact C.liftLeftTotal_coe i ⟨a.1, a.2⟩
  · intro i hi
    ext a
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.restrictScalars_apply,
      LinearMap.zero_apply]
    exact C.liftLeftTotal_of_not_mem hi a.property

/-- Pointwise evaluation of `(C.restrictScalars R).liftLeftTotal` agrees with `C.liftLeftTotal`. -/
theorem restrictScalars_liftLeftTotal_apply [DecidableEq ι] [_root_.DirectSum.Decomposition 𝒰]
    (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J) (u : U) :
    (C.restrictScalars R).liftLeftTotal u = C.liftLeftTotal u := by
  rw [restrictScalars_liftLeftTotal, LinearMap.restrictScalars_apply]

/-- Restricting scalars on a graded correspondence commutes with forming the total transfer. -/
@[simp]
theorem restrictScalars_totalTransfer [DecidableEq ι] [_root_.DirectSum.Decomposition 𝒰]
    (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J) :
    (C.restrictScalars R).totalTransfer = C.totalTransfer.restrictScalars R := by
  ext u
  simp only [totalTransfer_apply, restrictScalars_right, restrictScalars_liftLeftTotal,
    LinearMap.restrictScalars_apply]

/-- Pointwise evaluation of `(C.restrictScalars R).totalTransfer` agrees with `C.totalTransfer`. -/
theorem restrictScalars_totalTransfer_apply [DecidableEq ι] [_root_.DirectSum.Decomposition 𝒰]
    (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J) (u : U) :
    (C.restrictScalars R).totalTransfer u = C.totalTransfer u := by
  rw [restrictScalars_totalTransfer, LinearMap.restrictScalars_apply]

@[simp] theorem Hom.restrictScalars_middle
    {C : GradedCorrespondence (B := B) 𝒰 𝒱 I J}
    {D : GradedCorrespondence (B := B') 𝒰' 𝒱' I' J'}
    {σ : ι → ι'} {τ : κ → κ'} (f : Hom C D σ τ) :
    (Hom.restrictScalars f R).middle = f.middle.restrictScalars R := by rfl

@[simp] theorem Hom.restrictScalars_left
    {C : GradedCorrespondence (B := B) 𝒰 𝒱 I J}
    {D : GradedCorrespondence (B := B') 𝒰' 𝒱' I' J'}
    {σ : ι → ι'} {τ : κ → κ'} (f : Hom C D σ τ) :
    (Hom.restrictScalars f R).left = f.left.restrictScalars R := by rfl

@[simp] theorem Hom.restrictScalars_right
    {C : GradedCorrespondence (B := B) 𝒰 𝒱 I J}
    {D : GradedCorrespondence (B := B') 𝒰' 𝒱' I' J'}
    {σ : ι → ι'} {τ : κ → κ'} (f : Hom C D σ τ) :
    (Hom.restrictScalars f R).right = f.right.restrictScalars R := by rfl

/-- Scalar restriction of correspondence morphisms preserves identity morphisms. -/
@[simp] theorem Hom.restrictScalars_id (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J) :
    Hom.restrictScalars (Hom.id C) R = Hom.id (C.restrictScalars R) := by ext <;> simp

/-- Scalar restriction of correspondence morphisms preserves composition. -/
@[simp] theorem Hom.restrictScalars_comp
    {C : GradedCorrespondence (B := B) 𝒰 𝒱 I J}
    {D : GradedCorrespondence (B := B') 𝒰' 𝒱' I' J'}
    {E : GradedCorrespondence (B := B'') 𝒰'' 𝒱'' I'' J''}
    {σ : ι → ι'} {τ : κ → κ'} {σ' : ι' → ι''} {τ' : κ' → κ''}
    (g : Hom D E σ' τ') (f : Hom C D σ τ) :
    Hom.restrictScalars (g.comp f) R =
      (Hom.restrictScalars g R).comp (Hom.restrictScalars f R) := by
  ext <;> simp

end RestrictScalarsLemmas

section BaseChange

variable {R B U V ι κ : Type*} [CommSemiring R]
  [AddCommMonoid B] [Module R B] [AddCommMonoid U] [Module R U] [AddCommMonoid V] [Module R V]
  {𝒰 : ι → Submodule R U} {𝒱 : κ → Submodule R V} {I : Set ι} {J : Set κ}
  [DecidableEq ι] [_root_.DirectSum.Decomposition 𝒰]
  [DecidableEq κ] [_root_.DirectSum.Decomposition 𝒱]

/-- Flatness-free extension of scalars `S ⊗[R] -` of a graded correspondence `C` along an arbitrary
commutative `R`-algebra `S`. Using the base-changed total lifts `C.liftLeftTotal.baseChange S` and
`C.symm.liftLeftTotal.baseChange S` avoids requiring injectivity of `S ⊗[R] 𝒰 i → S ⊗[R] U`. -/
noncomputable def baseChange (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J)
    (S : Type*) [CommSemiring S] [Algebra R S] :
    GradedCorrespondence (B := S ⊗[R] B)
      (fun i ↦ (𝒰 i).baseChange S) (fun j ↦ (𝒱 j).baseChange S) I J where
  left := C.left.baseChange S
  right := C.right.baseChange S
  liftLeft i := (C.liftLeftTotal.baseChange S).comp ((𝒰 i).baseChange S).subtype
  liftRight j := (C.symm.liftLeftTotal.baseChange S).comp ((𝒱 j).baseChange S).subtype
  left_liftLeft i := by
    rw [← LinearMap.cancel_right ((𝒰 i).toBaseChange_surjective S)]
    ext a
    simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
      LinearMap.restrictScalars_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.coe_toBaseChange_tmul, LinearMap.baseChange_tmul, C.liftLeftTotal_coe i a,
      C.left_liftLeft_apply i a]
  right_liftRight j := by
    rw [← LinearMap.cancel_right ((𝒱 j).toBaseChange_surjective S)]
    ext a
    simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
      LinearMap.restrictScalars_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.coe_toBaseChange_tmul, LinearMap.baseChange_tmul, C.symm.liftLeftTotal_coe j a,
      symm_liftLeft, C.right_liftRight_apply j a]

section WithAlgebra

variable (S : Type*) [CommSemiring S] [Algebra R S] (C : GradedCorrespondence (B := B) 𝒰 𝒱 I J)

@[simp] theorem baseChange_left : (baseChange C S).left = C.left.baseChange S := by rfl

@[simp] theorem baseChange_right : (baseChange C S).right = C.right.baseChange S := by rfl

@[simp] theorem baseChange_liftLeft (i : I) :
    (baseChange C S).liftLeft i =
      (C.liftLeftTotal.baseChange S).comp ((𝒰 i).baseChange S).subtype := by rfl

@[simp] theorem baseChange_liftRight (j : J) :
    (baseChange C S).liftRight j =
      (C.symm.liftLeftTotal.baseChange S).comp ((𝒱 j).baseChange S).subtype := by rfl

/-- Leg reversal commutes with flatness-free scalar extension of graded correspondences. -/
@[simp] theorem baseChange_symm : (baseChange C S).symm = baseChange C.symm S := by
  ext <;> simp

/-- The left total lift of `baseChange C S` is the base change of `C.liftLeftTotal`. -/
@[simp]
theorem baseChange_liftLeftTotal :
    (baseChange C S).liftLeftTotal = C.liftLeftTotal.baseChange S := by
  symm
  apply (baseChange C S).eq_liftLeftTotal
  · intro _; rfl
  · intro i hi
    rw [← LinearMap.cancel_right ((𝒰 i).toBaseChange_surjective S)]
    ext a
    simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
      LinearMap.restrictScalars_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.coe_toBaseChange_tmul, LinearMap.baseChange_tmul,
      C.liftLeftTotal_coe_of_not_mem a hi, TensorProduct.tmul_zero, LinearMap.zero_apply]

/-- The total transfer of `baseChange C S` is the base change of `C.totalTransfer`. -/
@[simp]
theorem baseChange_totalTransfer :
    (baseChange C S).totalTransfer = C.totalTransfer.baseChange S := by
  ext u
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
    LinearMap.restrictScalars_apply, totalTransfer_apply, baseChange_right,
    baseChange_liftLeftTotal, LinearMap.baseChange_tmul]

/-- Pure-tensor formula for homogeneous transfers after flatness-free scalar extension: evaluating
`(baseChange C S).transfer i j` on `(𝒰 i).toBaseChange S (s ⊗ₜ[R] a)` yields
`s ⊗ₜ[R] (C.transfer i j a : V)`. -/
theorem baseChange_transfer_toBaseChange_tmul (i : I) (j : κ) (s : S) (a : 𝒰 i) :
    ((baseChange C S).transfer i j ((𝒰 i).toBaseChange S (s ⊗ₜ[R] a)) : S ⊗[R] V) =
      s ⊗ₜ[R] (C.transfer i j a : V) := by
  rw [transfer_apply, baseChange_liftLeft, LinearMap.comp_apply, Submodule.coe_subtype,
    Submodule.coe_toBaseChange_tmul, LinearMap.baseChange_tmul, C.liftLeftTotal_coe i a,
    baseChange_right, LinearMap.baseChange_tmul,
    _root_.DirectSum.coe_decompose_baseChange_tmul 𝒱 s (C.right (C.liftLeft i a)) j,
    transfer_apply]

/-- Canonical `R`-linear correspondence morphism `C → (baseChange C S).restrictScalars R` given on
all three modules by `x ↦ 1 ⊗ₜ[R] x`. -/
noncomputable def toBaseChangeHom :
    Hom C ((baseChange C S).restrictScalars R) _root_.id _root_.id where
  middle := TensorProduct.mk R S B 1
  left := TensorProduct.mk R S U 1
  right := TensorProduct.mk R S V 1
  left_comm := by ext b; simp
  right_comm := by ext b; simp
  left_mem _ _ hx := Submodule.tmul_mem_baseChange_of_mem 1 hx
  right_mem _ _ hy := Submodule.tmul_mem_baseChange_of_mem 1 hy
  admissible_left _ h := h
  admissible_right _ h := h
  middle_liftLeft i a := by
    rw [restrictScalars_liftLeft_apply]
    change 1 ⊗ₜ[R] C.liftLeft i a = (C.liftLeftTotal.baseChange S) (1 ⊗ₜ[R] (a : U))
    rw [LinearMap.baseChange_tmul, C.liftLeftTotal_coe i a]
  middle_liftRight j a := by
    rw [restrictScalars_liftRight_apply]
    change 1 ⊗ₜ[R] C.liftRight j a = (C.symm.liftLeftTotal.baseChange S) (1 ⊗ₜ[R] (a : V))
    rw [LinearMap.baseChange_tmul, C.symm.liftLeftTotal_coe j a, symm_liftLeft]

@[simp] theorem toBaseChangeHom_middle :
    (toBaseChangeHom S C).middle = TensorProduct.mk R S B 1 := by rfl

@[simp] theorem toBaseChangeHom_left :
    (toBaseChangeHom S C).left = TensorProduct.mk R S U 1 := by rfl

@[simp] theorem toBaseChangeHom_right :
    (toBaseChangeHom S C).right = TensorProduct.mk R S V 1 := by rfl

end WithAlgebra

end BaseChange

section Prod

open scoped PaperLib.DirectSum

variable {R B₁ U₁ V₁ B₂ U₂ V₂ ι κ : Type*} [Semiring R]
  [AddCommMonoid B₁] [Module R B₁] [AddCommMonoid U₁] [Module R U₁] [AddCommMonoid V₁] [Module R V₁]
  [AddCommMonoid B₂] [Module R B₂] [AddCommMonoid U₂] [Module R U₂] [AddCommMonoid V₂] [Module R V₂]
  {𝒰₁ : ι → Submodule R U₁} {𝒱₁ : κ → Submodule R V₁}
  {𝒰₂ : ι → Submodule R U₂} {𝒱₂ : κ → Submodule R V₂}
  {I : Set ι} {J : Set κ}

/-- Componentwise product of two graded correspondences sharing the same degree types and admissible
degree sets. -/
def prod (C₁ : GradedCorrespondence (B := B₁) 𝒰₁ 𝒱₁ I J)
    (C₂ : GradedCorrespondence (B := B₂) 𝒰₂ 𝒱₂ I J) :
    GradedCorrespondence (B := B₁ × B₂)
      (fun i ↦ (𝒰₁ i).prod (𝒰₂ i)) (fun j ↦ (𝒱₁ j).prod (𝒱₂ j)) I J where
  left := C₁.left.prodMap C₂.left
  right := C₁.right.prodMap C₂.right
  liftLeft i :=
    ((C₁.liftLeft i).comp
        (((LinearMap.fst R U₁ U₂).comp ((𝒰₁ i).prod (𝒰₂ i)).subtype).codRestrict (𝒰₁ i)
          fun a ↦ a.property.1)).prod
      ((C₂.liftLeft i).comp
        (((LinearMap.snd R U₁ U₂).comp ((𝒰₁ i).prod (𝒰₂ i)).subtype).codRestrict (𝒰₂ i)
          fun a ↦ a.property.2))
  liftRight j :=
    ((C₁.liftRight j).comp
        (((LinearMap.fst R V₁ V₂).comp ((𝒱₁ j).prod (𝒱₂ j)).subtype).codRestrict (𝒱₁ j)
          fun a ↦ a.property.1)).prod
      ((C₂.liftRight j).comp
        (((LinearMap.snd R V₁ V₂).comp ((𝒱₁ j).prod (𝒱₂ j)).subtype).codRestrict (𝒱₂ j)
          fun a ↦ a.property.2))
  left_liftLeft i := LinearMap.ext fun a ↦
    Prod.ext (C₁.left_liftLeft_apply i ⟨a.1.1, a.2.1⟩) (C₂.left_liftLeft_apply i ⟨a.1.2, a.2.2⟩)
  right_liftRight j := LinearMap.ext fun a ↦
    Prod.ext (C₁.right_liftRight_apply j ⟨a.1.1, a.2.1⟩) (C₂.right_liftRight_apply j ⟨a.1.2, a.2.2⟩)

@[simp] theorem prod_left (C₁ : GradedCorrespondence (B := B₁) 𝒰₁ 𝒱₁ I J)
    (C₂ : GradedCorrespondence (B := B₂) 𝒰₂ 𝒱₂ I J) :
    (prod C₁ C₂).left = C₁.left.prodMap C₂.left := by rfl

@[simp] theorem prod_right (C₁ : GradedCorrespondence (B := B₁) 𝒰₁ 𝒱₁ I J)
    (C₂ : GradedCorrespondence (B := B₂) 𝒰₂ 𝒱₂ I J) :
    (prod C₁ C₂).right = C₁.right.prodMap C₂.right := by rfl

@[simp] theorem prod_liftLeft_apply (C₁ : GradedCorrespondence (B := B₁) 𝒰₁ 𝒱₁ I J)
    (C₂ : GradedCorrespondence (B := B₂) 𝒰₂ 𝒱₂ I J) (i : I) (a : (𝒰₁ i).prod (𝒰₂ i)) :
    (prod C₁ C₂).liftLeft i a = (C₁.liftLeft i ⟨a.1.1, a.2.1⟩, C₂.liftLeft i ⟨a.1.2, a.2.2⟩) := by
  rfl

@[simp] theorem prod_liftRight_apply (C₁ : GradedCorrespondence (B := B₁) 𝒰₁ 𝒱₁ I J)
    (C₂ : GradedCorrespondence (B := B₂) 𝒰₂ 𝒱₂ I J) (j : J) (a : (𝒱₁ j).prod (𝒱₂ j)) :
    (prod C₁ C₂).liftRight j a =
      (C₁.liftRight j ⟨a.1.1, a.2.1⟩, C₂.liftRight j ⟨a.1.2, a.2.2⟩) := by rfl

/-- Leg reversal commutes with componentwise products of graded correspondences. -/
@[simp] theorem prod_symm (C₁ : GradedCorrespondence (B := B₁) 𝒰₁ 𝒱₁ I J)
    (C₂ : GradedCorrespondence (B := B₂) 𝒰₂ 𝒱₂ I J) :
    (prod C₁ C₂).symm = prod C₁.symm C₂.symm := by ext <;> simp

/-- First coordinate projection as a morphism from `prod C₁ C₂` to `C₁`. -/
def fstHom (C₁ : GradedCorrespondence (B := B₁) 𝒰₁ 𝒱₁ I J)
    (C₂ : GradedCorrespondence (B := B₂) 𝒰₂ 𝒱₂ I J) :
    Hom (prod C₁ C₂) C₁ _root_.id _root_.id where
  middle := LinearMap.fst R B₁ B₂
  left := LinearMap.fst R U₁ U₂
  right := LinearMap.fst R V₁ V₂
  left_comm := LinearMap.ext fun _ ↦ rfl
  right_comm := LinearMap.ext fun _ ↦ rfl
  left_mem _ _ hx := hx.1
  right_mem _ _ hy := hy.1
  admissible_left _ h := h
  admissible_right _ h := h
  middle_liftLeft _ _ := rfl
  middle_liftRight _ _ := rfl

@[simp] theorem fstHom_middle (C₁ : GradedCorrespondence (B := B₁) 𝒰₁ 𝒱₁ I J)
    (C₂ : GradedCorrespondence (B := B₂) 𝒰₂ 𝒱₂ I J) :
    (fstHom C₁ C₂).middle = LinearMap.fst R B₁ B₂ := by rfl

@[simp] theorem fstHom_left (C₁ : GradedCorrespondence (B := B₁) 𝒰₁ 𝒱₁ I J)
    (C₂ : GradedCorrespondence (B := B₂) 𝒰₂ 𝒱₂ I J) :
    (fstHom C₁ C₂).left = LinearMap.fst R U₁ U₂ := by rfl

@[simp] theorem fstHom_right (C₁ : GradedCorrespondence (B := B₁) 𝒰₁ 𝒱₁ I J)
    (C₂ : GradedCorrespondence (B := B₂) 𝒰₂ 𝒱₂ I J) :
    (fstHom C₁ C₂).right = LinearMap.fst R V₁ V₂ := by rfl

/-- Second coordinate projection as a morphism from `prod C₁ C₂` to `C₂`. -/
def sndHom (C₁ : GradedCorrespondence (B := B₁) 𝒰₁ 𝒱₁ I J)
    (C₂ : GradedCorrespondence (B := B₂) 𝒰₂ 𝒱₂ I J) :
    Hom (prod C₁ C₂) C₂ _root_.id _root_.id where
  middle := LinearMap.snd R B₁ B₂
  left := LinearMap.snd R U₁ U₂
  right := LinearMap.snd R V₁ V₂
  left_comm := LinearMap.ext fun _ ↦ rfl
  right_comm := LinearMap.ext fun _ ↦ rfl
  left_mem _ _ hx := hx.2
  right_mem _ _ hy := hy.2
  admissible_left _ h := h
  admissible_right _ h := h
  middle_liftLeft _ _ := rfl
  middle_liftRight _ _ := rfl

@[simp] theorem sndHom_middle (C₁ : GradedCorrespondence (B := B₁) 𝒰₁ 𝒱₁ I J)
    (C₂ : GradedCorrespondence (B := B₂) 𝒰₂ 𝒱₂ I J) :
    (sndHom C₁ C₂).middle = LinearMap.snd R B₁ B₂ := by rfl

@[simp] theorem sndHom_left (C₁ : GradedCorrespondence (B := B₁) 𝒰₁ 𝒱₁ I J)
    (C₂ : GradedCorrespondence (B := B₂) 𝒰₂ 𝒱₂ I J) :
    (sndHom C₁ C₂).left = LinearMap.snd R U₁ U₂ := by rfl

@[simp] theorem sndHom_right (C₁ : GradedCorrespondence (B := B₁) 𝒰₁ 𝒱₁ I J)
    (C₂ : GradedCorrespondence (B := B₂) 𝒰₂ 𝒱₂ I J) :
    (sndHom C₁ C₂).right = LinearMap.snd R V₁ V₂ := by rfl

/-- The left total lift of a product correspondence is the product map of the left total lifts. -/
@[simp]
theorem prod_liftLeftTotal [DecidableEq ι]
    [_root_.DirectSum.Decomposition 𝒰₁] [_root_.DirectSum.Decomposition 𝒰₂]
    (C₁ : GradedCorrespondence (B := B₁) 𝒰₁ 𝒱₁ I J)
    (C₂ : GradedCorrespondence (B := B₂) 𝒰₂ 𝒱₂ I J) :
    (prod C₁ C₂).liftLeftTotal = C₁.liftLeftTotal.prodMap C₂.liftLeftTotal := by
  symm
  apply (prod C₁ C₂).eq_liftLeftTotal
  · intro i
    ext a
    · exact C₁.liftLeftTotal_coe i ⟨a.1.1, a.2.1⟩
    · exact C₂.liftLeftTotal_coe i ⟨a.1.2, a.2.2⟩
  · intro i hi
    ext a
    · exact C₁.liftLeftTotal_of_not_mem hi a.2.1
    · exact C₂.liftLeftTotal_of_not_mem hi a.2.2

/-- The total transfer of a product correspondence is the product map of the total transfers. -/
@[simp]
theorem prod_totalTransfer [DecidableEq ι]
    [_root_.DirectSum.Decomposition 𝒰₁] [_root_.DirectSum.Decomposition 𝒰₂]
    (C₁ : GradedCorrespondence (B := B₁) 𝒰₁ 𝒱₁ I J)
    (C₂ : GradedCorrespondence (B := B₂) 𝒰₂ 𝒱₂ I J) :
    (prod C₁ C₂).totalTransfer = C₁.totalTransfer.prodMap C₂.totalTransfer := by
  ext u <;> simp [totalTransfer_apply]

/-- Coerced evaluation formula for homogeneous piece transfers of a product correspondence. -/
theorem coe_prod_transfer_apply [DecidableEq κ]
    [_root_.DirectSum.Decomposition 𝒱₁] [_root_.DirectSum.Decomposition 𝒱₂]
    (C₁ : GradedCorrespondence (B := B₁) 𝒰₁ 𝒱₁ I J)
    (C₂ : GradedCorrespondence (B := B₂) 𝒰₂ 𝒱₂ I J)
    (i : I) (j : κ) (a : (𝒰₁ i).prod (𝒰₂ i)) :
    ((prod C₁ C₂).transfer i j a : V₁ × V₂) =
      ((C₁.transfer i j ⟨a.1.1, a.2.1⟩ : V₁), (C₂.transfer i j ⟨a.1.2, a.2.2⟩ : V₂)) := by
  rw [transfer_apply, prod_liftLeft_apply, prod_right, LinearMap.prodMap_apply,
    PaperLib.DirectSum.coe_decompose_prod, transfer_apply, transfer_apply]

/-- Subtype-level evaluation formula for homogeneous piece transfers of a product correspondence. -/
theorem prod_transfer_apply [DecidableEq κ]
    [_root_.DirectSum.Decomposition 𝒱₁] [_root_.DirectSum.Decomposition 𝒱₂]
    (C₁ : GradedCorrespondence (B := B₁) 𝒰₁ 𝒱₁ I J)
    (C₂ : GradedCorrespondence (B := B₂) 𝒰₂ 𝒱₂ I J)
    (i : I) (j : κ) (a : (𝒰₁ i).prod (𝒰₂ i)) :
    (prod C₁ C₂).transfer i j a =
      ⟨((C₁.transfer i j ⟨a.1.1, a.2.1⟩ : V₁), (C₂.transfer i j ⟨a.1.2, a.2.2⟩ : V₂)),
        (C₁.transfer i j ⟨a.1.1, a.2.1⟩).property,
        (C₂.transfer i j ⟨a.1.2, a.2.2⟩).property⟩ :=
  Subtype.ext (coe_prod_transfer_apply C₁ C₂ i j a)

end Prod

section IntExamples

open scoped PaperLib.DirectSum

/-- Over `ℤ`, the componentwise product decomposition `PaperLib.DirectSum.Decomposition.prod` on
the nontrivial module `ℤ × ℤ` has a nonzero degree-`0` projection at `(1, 1)`. -/
theorem exists_nontrivial_prod_decomposition_int :
    ∃ (𝒰₁ 𝒰₂ : ℤ → Submodule ℤ ℤ) (_ : _root_.DirectSum.Decomposition 𝒰₁)
      (_ : _root_.DirectSum.Decomposition 𝒰₂),
      Nontrivial (ℤ × ℤ) ∧
        (_root_.DirectSum.decompose (fun i ↦ (𝒰₁ i).prod (𝒰₂ i)) ((1 : ℤ), (1 : ℤ)) 0 :
          ℤ × ℤ) ≠ 0 := by
  refine ⟨trivialGrading ℤ ℤ, trivialGrading ℤ ℤ, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [PaperLib.DirectSum.coe_decompose_prod, proj_trivialGrading]
  decide

/-- Over `ℤ` with `ℤ`-graded modules, there exists a graded correspondence `C` on `ℤ` whose
componentwise product `prod C C`, flatness-free base change `baseChange C ℤ`, and scalar
restriction `C.restrictScalars ℕ` all have nonzero `totalTransfer`. -/
theorem exists_nontrivial_prod_and_baseChange_totalTransfer_int :
    ∃ (𝒰 : ℤ → Submodule ℤ ℤ) (_ : _root_.DirectSum.Decomposition 𝒰)
      (C : GradedCorrespondence (B := ℤ) 𝒰 𝒰 Set.univ Set.univ),
      (prod C C).totalTransfer ≠ 0 ∧ (baseChange C ℤ).totalTransfer ≠ 0 ∧
        (C.restrictScalars ℕ).totalTransfer ≠ 0 := by
  let 𝒰 : ℤ → Submodule ℤ ℤ := trivialGrading ℤ ℤ
  let C : GradedCorrespondence (B := ℤ) 𝒰 𝒰 Set.univ Set.univ :=
    graph 𝒰 𝒰 (LinearEquiv.refl ℤ ℤ)
  have hprod : (prod C C).totalTransfer ≠ 0 := fun h ↦ by
    have h1 := DFunLike.congr_fun h ((1 : ℤ), (1 : ℤ))
    simp only [C, prod_totalTransfer, graph_totalTransfer, LinearMap.prodMap_apply,
      LinearEquiv.coe_coe, LinearEquiv.refl_apply, LinearMap.zero_apply] at h1
    exact one_ne_zero (congrArg Prod.fst h1)
  have hbc : (baseChange C ℤ).totalTransfer ≠ 0 := fun h ↦ by
    have h1 := congrArg (TensorProduct.lid ℤ ℤ)
      (DFunLike.congr_fun h ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)))
    simp only [C, baseChange_totalTransfer, graph_totalTransfer, LinearMap.baseChange_tmul,
      LinearEquiv.coe_coe, LinearEquiv.refl_apply, LinearMap.zero_apply, map_zero,
      TensorProduct.lid_tmul, one_smul] at h1
    exact one_ne_zero h1
  have hres : (C.restrictScalars ℕ).totalTransfer ≠ 0 := fun h ↦ by
    have h1 := DFunLike.congr_fun h (1 : ℤ)
    simp only [C, restrictScalars_totalTransfer_apply, graph_totalTransfer,
      LinearEquiv.coe_coe, LinearEquiv.refl_apply, LinearMap.zero_apply] at h1
    exact one_ne_zero h1
  exact ⟨𝒰, inferInstance, C, hprod, hbc, hres⟩

end IntExamples

end GradedCorrespondence

end GradedCorrespondence

end PaperLib

end
