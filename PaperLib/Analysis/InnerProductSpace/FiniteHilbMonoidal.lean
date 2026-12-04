/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import PaperLib.CategoryTheory.Dagger.Monoidal
public import TauCeti.Analysis.InnerProductSpace.Category
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Finite-Dimensional Hilbert Spaces as a Symmetric Monoidal Dagger Category

This module constructs the category `PaperLib.Analysis.InnerProductSpace.FDHilbCat 𝕜` of
finite-dimensional `𝕜`-Hilbert spaces (`𝕜 ∈ {ℝ, ℂ}`, i.e. `[RCLike 𝕜]`) and continuous
`𝕜`-linear maps as the full subcategory of `TauCeti.HilbertCat 𝕜` cut out by `FiniteDimensional 𝕜`,
and equips it with:

* its operator-norm Banach-space structure on morphism spaces (`NormedAddCommGroup`,
  `NormedSpace 𝕜`) compatible with the inherited `Preadditive` and `Linear 𝕜` structures;
* the Hilbert-space adjoint dagger involution (`CategoryTheory.DaggerCategory`), together with the
  characterization of unitary morphisms as linear isometric isomorphisms (`≃ₗᵢ[𝕜]`);
* the Hilbert-space tensor product symmetric monoidal structure (`MonoidalCategory`,
  `SymmetricCategory`) with monoidal unit `EuclideanSpace 𝕜 PUnit` and tensor product
  `TensorProduct 𝕜 E F`;
* the symmetric monoidal dagger coherence instances (`CategoryTheory.DaggerMonoidalCategory`,
  `CategoryTheory.DaggerBraidedCategory`);
* concrete separation witnesses on `EuclideanSpace ℂ (Fin 2)` distinguishing unitary operators
  (`swapFinTwo`) from invertible non-unitary operators (`scaleTwoFinTwo`).

All results in this module are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.InnerProductSpace.isFiniteDimHilbert`: the `ObjectProperty` selecting
  finite-dimensional Hilbert spaces in `TauCeti.HilbertCat 𝕜`.
* `PaperLib.Analysis.InnerProductSpace.FDHilbCat`: the full subcategory of finite-dimensional
  `𝕜`-Hilbert spaces and continuous `𝕜`-linear maps.
* `PaperLib.Analysis.InnerProductSpace.FDHilbCat.of`,
  `PaperLib.Analysis.InnerProductSpace.FDHilbCat.toHilbertCat`,
  `PaperLib.Analysis.InnerProductSpace.FDHilbCat.ofCLM`: object constructor, full inclusion functor,
  and morphism packaging.
* `PaperLib.Analysis.InnerProductSpace.FDHilbCat.instNormedAddCommGroupHom`,
  `PaperLib.Analysis.InnerProductSpace.FDHilbCat.instNormedSpaceHom`: operator-norm structure on
  morphisms.
* `PaperLib.Analysis.InnerProductSpace.FDHilbCat.instDaggerCategory`,
  `PaperLib.Analysis.InnerProductSpace.FDHilbCat.ofLinearIsometryEquiv`,
  `PaperLib.Analysis.InnerProductSpace.FDHilbCat.linearIsometryEquivOfUnitary`: Hilbert-space
  adjoint dagger structure and correspondence between unitary morphisms and linear isometries.
* `PaperLib.Analysis.InnerProductSpace.FDHilbCat.tensorUnit`,
  `PaperLib.Analysis.InnerProductSpace.FDHilbCat.tensorObj`,
  `PaperLib.Analysis.InnerProductSpace.FDHilbCat.tensorHom`,
  `PaperLib.Analysis.InnerProductSpace.FDHilbCat.instMonoidalCategory`,
  `PaperLib.Analysis.InnerProductSpace.FDHilbCat.instSymmetricCategory`: Hilbert tensor product
  symmetric monoidal structure.
* `PaperLib.Analysis.InnerProductSpace.FDHilbCat.instDaggerMonoidalCategory`,
  `PaperLib.Analysis.InnerProductSpace.FDHilbCat.instDaggerBraidedCategory`: dagger monoidal and
  dagger braided coherence instances.
* `PaperLib.Analysis.InnerProductSpace.FDHilbCat.swapFinTwo`,
  `PaperLib.Analysis.InnerProductSpace.FDHilbCat.scaleTwoFinTwo`: concrete unitary and invertible
  non-unitary operators on `EuclideanSpace ℂ (Fin 2)`.

## Main results

* `PaperLib.Analysis.InnerProductSpace.FDHilbCat.isUnitary_iff_linearIsometryEquiv`: a morphism in
  `FDHilbCat 𝕜` is unitary if and only if it is induced by a `𝕜`-linear isometric isomorphism.
* `PaperLib.Analysis.InnerProductSpace.FDHilbCat.isUnitary_swapFinTwo`,
  `PaperLib.Analysis.InnerProductSpace.FDHilbCat.isIso_scaleTwoFinTwo`,
  `PaperLib.Analysis.InnerProductSpace.FDHilbCat.not_isUnitary_scaleTwoFinTwo`: separation between
  unitary morphisms and general isomorphisms on `EuclideanSpace ℂ (Fin 2)`.

## References

* C. Heunen and J. Vicary, *Categories for Quantum Theory: An Introduction*, Oxford University
  Press, 2019 (ISBN 978-0-19-873961-6).
* P. Selinger, *Dagger compact closed categories and completely positive maps (extended abstract)*,
  Electron. Notes Theor. Comput. Sci. 170 (2007), 139–163,
  doi:10.1016/j.entcs.2006.12.018.

## Tags

finite-dimensional Hilbert space, dagger category, symmetric monoidal category, dagger monoidal
category, Hilbert tensor product, unitary operator
-/

public section

universe u v

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
open CategoryTheory.DaggerCategory
open scoped TensorProduct InnerProductSpace DaggerCategory

namespace PaperLib.Analysis.InnerProductSpace

/-- Object property selecting finite-dimensional `𝕜`-Hilbert spaces inside
`TauCeti.HilbertCat.{u, max u v} 𝕜`. -/
@[expose] def isFiniteDimHilbert (𝕜 : Type u) [RCLike 𝕜] :
    ObjectProperty (TauCeti.HilbertCat.{u, max u v} 𝕜) :=
  fun E ↦ FiniteDimensional 𝕜 E

/-- Characterization of `isFiniteDimHilbert` in terms of `FiniteDimensional 𝕜`. -/
@[simp] theorem isFiniteDimHilbert_iff {𝕜 : Type u} [RCLike 𝕜]
    (E : TauCeti.HilbertCat.{u, max u v} 𝕜) :
    isFiniteDimHilbert.{u, v} 𝕜 E ↔ FiniteDimensional 𝕜 E := Iff.rfl

/-- The category of finite-dimensional `𝕜`-Hilbert spaces and continuous `𝕜`-linear maps,
constructed as the full subcategory of `TauCeti.HilbertCat.{u, max u v} 𝕜` on finite-dimensional
objects. -/
abbrev FDHilbCat (𝕜 : Type u) [RCLike 𝕜] : Type (max (u + 1) (v + 1)) :=
  (isFiniteDimHilbert.{u, v} 𝕜).FullSubcategory

namespace FDHilbCat

/-- Bundle a finite-dimensional `𝕜`-inner-product space as an object of `FDHilbCat 𝕜`. -/
noncomputable abbrev of (𝕜 : Type u) [RCLike 𝕜] (E : Type (max u v))
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    FDHilbCat.{u, v} 𝕜 :=
  ⟨@TauCeti.HilbertCat.of 𝕜 _ E _ _ (FiniteDimensional.completeSpace 𝕜 E),
    inferInstanceAs (FiniteDimensional 𝕜 E)⟩

/-- The full inclusion functor from `FDHilbCat 𝕜` into `TauCeti.HilbertCat 𝕜`. -/
noncomputable abbrev toHilbertCat (𝕜 : Type u) [RCLike 𝕜] :
    FDHilbCat.{u, v} 𝕜 ⥤ TauCeti.HilbertCat.{u, max u v} 𝕜 :=
  (isFiniteDimHilbert.{u, v} 𝕜).ι

section Basic

variable {𝕜 : Type u} [RCLike 𝕜]

/-- The underlying type of vectors of an object in `FDHilbCat 𝕜`. -/
@[expose, reducible] def carrier (E : FDHilbCat.{u, v} 𝕜) : Type (max u v) := E.obj.carrier

/-- Coercion of an object of `FDHilbCat 𝕜` to its underlying vector space type. -/
instance instCoeSort : CoeSort (FDHilbCat.{u, v} 𝕜) (Type (max u v)) := ⟨FDHilbCat.carrier⟩

attribute [coe] FDHilbCat.carrier

@[simp] theorem obj_carrier (E : FDHilbCat.{u, v} 𝕜) : E.obj.carrier = E.carrier := rfl

/-- Every object of `FDHilbCat 𝕜` is finite-dimensional over `𝕜`. -/
instance instFiniteDimensional (E : FDHilbCat.{u, v} 𝕜) : FiniteDimensional 𝕜 E := E.property

/-- Every object of `FDHilbCat 𝕜` inherits its `NormedAddCommGroup` structure. -/
instance instNormedAddCommGroup (E : FDHilbCat.{u, v} 𝕜) : NormedAddCommGroup E :=
  E.obj.normedAddCommGroup

/-- Every object of `FDHilbCat 𝕜` inherits its `InnerProductSpace 𝕜` structure. -/
instance instInnerProductSpace (E : FDHilbCat.{u, v} 𝕜) : InnerProductSpace 𝕜 E :=
  E.obj.innerProductSpace

/-- Every object of `FDHilbCat 𝕜` inherits its `CompleteSpace` structure. -/
instance instCompleteSpace (E : FDHilbCat.{u, v} 𝕜) : CompleteSpace E := E.obj.completeSpace

section Morphisms

variable {E F G : FDHilbCat.{u, v} 𝕜}

/-- Morphisms in `FDHilbCat 𝕜` are equal when their underlying continuous linear maps coincide. -/
theorem hom_ext {f g : E ⟶ F} (h : f.hom = g.hom) : f = g :=
  ObjectProperty.hom_ext (isFiniteDimHilbert.{u, v} 𝕜) h

/-- Morphisms in `FDHilbCat 𝕜` are equal when their underlying continuous linear maps agree
pointwise. -/
@[ext] theorem hom_ext_apply {f g : E ⟶ F} (h : ∀ x : E, f.hom x = g.hom x) : f = g :=
  hom_ext (ContinuousLinearMap.ext h)

/-- Package a continuous `𝕜`-linear map as a morphism in `FDHilbCat 𝕜`. -/
@[expose] noncomputable def ofCLM (L : E →L[𝕜] F) : E ⟶ F := ObjectProperty.homMk L

@[simp, grind =] theorem ofCLM_hom (L : E →L[𝕜] F) : (ofCLM L).hom = L := rfl

/-- Underlying continuous linear map of the identity morphism in `FDHilbCat 𝕜`. -/
@[grind =] theorem id_hom (E : FDHilbCat.{u, v} 𝕜) :
    (𝟙 E : E ⟶ E).hom = ContinuousLinearMap.id 𝕜 E := rfl

/-- Underlying continuous linear map of a composite morphism in `FDHilbCat 𝕜`. -/
@[grind =] theorem comp_hom (f : E ⟶ F) (g : F ⟶ G) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Underlying continuous linear map of the zero morphism in `FDHilbCat 𝕜`. -/
@[simp, grind =] theorem zero_hom : (0 : E ⟶ F).hom = 0 := rfl

/-- Underlying continuous linear map of a sum of morphisms in `FDHilbCat 𝕜`. -/
@[simp, grind =] theorem add_hom (f g : E ⟶ F) : (f + g).hom = f.hom + g.hom := rfl

/-- Underlying continuous linear map of the negation of a morphism in `FDHilbCat 𝕜`. -/
@[simp, grind =] theorem neg_hom (f : E ⟶ F) : (-f).hom = -f.hom := rfl

/-- Underlying continuous linear map of a difference of morphisms in `FDHilbCat 𝕜`. -/
@[simp, grind =] theorem sub_hom (f g : E ⟶ F) : (f - g).hom = f.hom - g.hom := rfl

/-- Underlying continuous linear map of a scalar multiple of a morphism in `FDHilbCat 𝕜`. -/
@[simp, grind =] theorem smul_hom (c : 𝕜) (f : E ⟶ F) : (c • f).hom = c • f.hom := rfl

/-- Operator-norm `NormedAddCommGroup` structure on morphism spaces of `FDHilbCat 𝕜`,
definitionally extending the inherited `Preadditive.homGroup`. -/
noncomputable instance instNormedAddCommGroupHom (E F : FDHilbCat.{u, v} 𝕜) :
    NormedAddCommGroup (E ⟶ F) :=
  NormedAddCommGroup.induced (E ⟶ F) (E.obj ⟶ F.obj)
    ({ toFun := fun f : E ⟶ F ↦ f.hom
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : (E ⟶ F) →ₗ[𝕜] (E.obj ⟶ F.obj))
    (fun _ _ h ↦ hom_ext h)

/-- Operator-norm `NormedSpace 𝕜` structure on morphism spaces of `FDHilbCat 𝕜`,
definitionally extending the inherited `Linear.homModule`. -/
noncomputable instance instNormedSpaceHom (E F : FDHilbCat.{u, v} 𝕜) :
    NormedSpace 𝕜 (E ⟶ F) :=
  NormedSpace.induced 𝕜 (E ⟶ F) (E.obj ⟶ F.obj)
    ({ toFun := fun f : E ⟶ F ↦ f.hom
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : (E ⟶ F) →ₗ[𝕜] (E.obj ⟶ F.obj))

/-- The norm of a morphism in `FDHilbCat 𝕜` is the operator norm of its underlying continuous
linear map. -/
@[simp, grind =] theorem norm_eq_opNorm (f : E ⟶ F) : ‖f‖ = ‖f.hom‖ := rfl

end Morphisms

end Basic

/-! ### Hilbert-Space Adjoint Dagger Category -/

section Dagger

variable {𝕜 : Type u} [RCLike 𝕜]

/-- The Hilbert-space adjoint dagger category structure on `FDHilbCat 𝕜`. -/
noncomputable instance instDaggerCategory : DaggerCategory.{max u v} (FDHilbCat.{u, v} 𝕜) where
  dagger f := ObjectProperty.homMk (TauCeti.dagger f.hom)
  dagger_id _ := ObjectProperty.hom_ext (isFiniteDimHilbert.{u, v} 𝕜) (TauCeti.dagger_id _)
  dagger_comp _ _ := ObjectProperty.hom_ext (isFiniteDimHilbert.{u, v} 𝕜) (TauCeti.dagger_comp _ _)
  dagger_dagger _ := ObjectProperty.hom_ext (isFiniteDimHilbert.{u, v} 𝕜) (TauCeti.dagger_dagger _)

variable {E F : FDHilbCat.{u, v} 𝕜}

/-- The full inclusion functor `toHilbertCat 𝕜` intertwines the categorical dagger on `FDHilbCat 𝕜`
with `TauCeti.dagger`. -/
theorem toHilbertCat_map_dagger (f : E ⟶ F) :
    (toHilbertCat.{u, v} 𝕜).map (f†) = TauCeti.dagger ((toHilbertCat.{u, v} 𝕜).map f) := rfl

/-- Underlying continuous linear map of the dagger of a morphism in `FDHilbCat 𝕜`. -/
@[simp, grind =] theorem dagger_hom (f : E ⟶ F) :
    (f†).hom = ContinuousLinearMap.adjoint f.hom := rfl

@[simp] theorem dagger_zero : (0 : E ⟶ F)† = 0 :=
  hom_ext (by simp)

@[simp] theorem dagger_neg (f : E ⟶ F) : (-f)† = -f† :=
  hom_ext (by simp)

@[simp] theorem dagger_add (f g : E ⟶ F) : (f + g)† = f† + g† :=
  hom_ext (by simp)

@[simp] theorem dagger_sub (f g : E ⟶ F) : (f - g)† = f† - g† :=
  hom_ext (by simp)

@[simp] theorem dagger_smul (c : 𝕜) (f : E ⟶ F) : (c • f)† = starRingEnd 𝕜 c • f† :=
  hom_ext (by rw [dagger_hom, smul_hom, map_smulₛₗ, smul_hom, dagger_hom])

/-- Package a `𝕜`-linear isometric isomorphism `E ≃ₗᵢ[𝕜] F` as a morphism in `FDHilbCat 𝕜`. -/
@[expose] noncomputable def ofLinearIsometryEquiv (e : E ≃ₗᵢ[𝕜] F) : E ⟶ F :=
  ofCLM e.toContinuousLinearEquiv.toContinuousLinearMap

@[simp, grind =] theorem ofLinearIsometryEquiv_hom (e : E ≃ₗᵢ[𝕜] F) :
    (ofLinearIsometryEquiv e).hom = e.toContinuousLinearEquiv.toContinuousLinearMap := rfl

@[grind =] theorem ofLinearIsometryEquiv_apply (e : E ≃ₗᵢ[𝕜] F) (x : E) :
    (ofLinearIsometryEquiv e).hom x = e x := rfl

/-- Every `𝕜`-linear isometric isomorphism induces a unitary morphism in `FDHilbCat 𝕜`. -/
theorem isUnitary_ofLinearIsometryEquiv (e : E ≃ₗᵢ[𝕜] F) :
    IsUnitary (ofLinearIsometryEquiv e) := by
  rw [isUnitary_iff]
  have hadj : ((ofLinearIsometryEquiv e)†).hom =
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    simp [dagger_hom, ofLinearIsometryEquiv_hom]
  constructor
  · apply hom_ext_apply
    intro x
    change ((ofLinearIsometryEquiv e)†).hom ((ofLinearIsometryEquiv e).hom x) = x
    rw [hadj]
    exact e.symm_apply_apply x
  · apply hom_ext_apply
    intro y
    change (ofLinearIsometryEquiv e).hom (((ofLinearIsometryEquiv e)†).hom y) = y
    rw [hadj]
    exact e.apply_symm_apply y

/-- Construct a `𝕜`-linear isometric isomorphism from a unitary morphism in `FDHilbCat 𝕜`. -/
noncomputable def linearIsometryEquivOfUnitary {u : E ⟶ F} (hu : IsUnitary u) : E ≃ₗᵢ[𝕜] F where
  toLinearEquiv :=
    { toLinearMap := (u.hom : E →L[𝕜] F).toLinearMap
      invFun := ((u†).hom : F →L[𝕜] E)
      left_inv := fun x ↦ congrArg (fun k : E ⟶ E ↦ (k.hom : E →L[𝕜] E) x) hu.left
      right_inv := fun y ↦ congrArg (fun k : F ⟶ F ↦ (k.hom : F →L[𝕜] F) y) hu.right }
  norm_map' := fun x ↦ by
    let L : E →L[𝕜] F := u.hom
    change ‖L x‖ = ‖x‖
    have hux : ContinuousLinearMap.adjoint L (L x) = x :=
      congrArg (fun k : E ⟶ E ↦ (k.hom : E →L[𝕜] E) x) hu.left
    have hinner : inner 𝕜 (L x) (L x) = inner 𝕜 x x := by
      rw [← ContinuousLinearMap.adjoint_inner_right L x (L x), hux]
    have hsq : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← inner_self_eq_norm_sq (𝕜 := 𝕜), hinner]
    nlinarith [norm_nonneg (L x), norm_nonneg x]

@[simp, grind =] theorem linearIsometryEquivOfUnitary_apply {u : E ⟶ F} (hu : IsUnitary u)
    (x : E) : linearIsometryEquivOfUnitary hu x = u.hom x := by
  rfl

@[simp, grind =] theorem linearIsometryEquivOfUnitary_symm_apply {u : E ⟶ F} (hu : IsUnitary u)
    (y : F) : (linearIsometryEquivOfUnitary hu).symm y = (u†).hom y := by
  rfl

/-- A morphism in `FDHilbCat 𝕜` is unitary if and only if it is induced by a `𝕜`-linear isometric
isomorphism `E ≃ₗᵢ[𝕜] F`. -/
theorem isUnitary_iff_linearIsometryEquiv {u : E ⟶ F} :
    IsUnitary u ↔ ∃ e : E ≃ₗᵢ[𝕜] F, u = ofLinearIsometryEquiv e := by
  constructor
  · intro hu
    refine ⟨linearIsometryEquivOfUnitary hu, ?_⟩
    exact hom_ext_apply fun x ↦ rfl
  · rintro ⟨e, rfl⟩
    exact isUnitary_ofLinearIsometryEquiv e

end Dagger

/-! ### Hilbert Tensor Product Symmetric Monoidal Structure -/

/-- The monoidal unit of `FDHilbCat 𝕜`, realized as the one-dimensional Hilbert space
`EuclideanSpace 𝕜 PUnit`. -/
noncomputable abbrev tensorUnit (𝕜 : Type u) [RCLike 𝕜] : FDHilbCat.{u, v} 𝕜 :=
  of 𝕜 (EuclideanSpace 𝕜 PUnit.{v + 1})

section Monoidal

variable {𝕜 : Type u} [RCLike 𝕜]

/-- The Hilbert-space tensor product of two objects in `FDHilbCat 𝕜`. -/
noncomputable abbrev tensorObj (E F : FDHilbCat.{u, v} 𝕜) : FDHilbCat.{u, v} 𝕜 :=
  of 𝕜 (TensorProduct 𝕜 E F)

/-- The tensor product of two morphisms in `FDHilbCat 𝕜`. -/
@[expose] noncomputable def tensorHom {E₁ F₁ E₂ F₂ : FDHilbCat.{u, v} 𝕜}
    (f : E₁ ⟶ F₁) (g : E₂ ⟶ F₂) : tensorObj E₁ E₂ ⟶ tensorObj F₁ F₂ :=
  ofCLM (TensorProduct.mapL f.hom g.hom)

private theorem tensorProduct_clm_ext {A B C : Type*}
    [NormedAddCommGroup A] [InnerProductSpace 𝕜 A]
    [NormedAddCommGroup B] [InnerProductSpace 𝕜 B]
    [NormedAddCommGroup C] [InnerProductSpace 𝕜 C]
    {f g : TensorProduct 𝕜 A B →L[𝕜] C}
    (h : ∀ x y, f (x ⊗ₜ[𝕜] y) = g (x ⊗ₜ[𝕜] y)) : f = g :=
  ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' h)

private theorem tensorProduct_clm_ext_three {A B C D : Type*}
    [NormedAddCommGroup A] [InnerProductSpace 𝕜 A]
    [NormedAddCommGroup B] [InnerProductSpace 𝕜 B]
    [NormedAddCommGroup C] [InnerProductSpace 𝕜 C]
    [NormedAddCommGroup D] [InnerProductSpace 𝕜 D]
    {f g : TensorProduct 𝕜 (TensorProduct 𝕜 A B) C →L[𝕜] D}
    (h : ∀ x y z, f ((x ⊗ₜ[𝕜] y) ⊗ₜ[𝕜] z) = g ((x ⊗ₜ[𝕜] y) ⊗ₜ[𝕜] z)) : f = g := by
  apply tensorProduct_clm_ext
  intro xy z
  induction xy using TensorProduct.inductionOn with
  | tmul x y => exact h x y z
  | add a b ha hb =>
    rw [TensorProduct.add_tmul, map_add, map_add, ha, hb]

private theorem tensorProduct_clm_ext_three_right {A B C D : Type*}
    [NormedAddCommGroup A] [InnerProductSpace 𝕜 A]
    [NormedAddCommGroup B] [InnerProductSpace 𝕜 B]
    [NormedAddCommGroup C] [InnerProductSpace 𝕜 C]
    [NormedAddCommGroup D] [InnerProductSpace 𝕜 D]
    {f g : TensorProduct 𝕜 A (TensorProduct 𝕜 B C) →L[𝕜] D}
    (h : ∀ x y z, f (x ⊗ₜ[𝕜] (y ⊗ₜ[𝕜] z)) = g (x ⊗ₜ[𝕜] (y ⊗ₜ[𝕜] z))) : f = g := by
  apply tensorProduct_clm_ext
  intro x yz
  induction yz using TensorProduct.inductionOn with
  | tmul y z => exact h x y z
  | add a b ha hb =>
    rw [TensorProduct.tmul_add, map_add, map_add, ha, hb]

private theorem tensorProduct_clm_ext_four {A B C D E : Type*}
    [NormedAddCommGroup A] [InnerProductSpace 𝕜 A]
    [NormedAddCommGroup B] [InnerProductSpace 𝕜 B]
    [NormedAddCommGroup C] [InnerProductSpace 𝕜 C]
    [NormedAddCommGroup D] [InnerProductSpace 𝕜 D]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {f g : TensorProduct 𝕜 (TensorProduct 𝕜 (TensorProduct 𝕜 A B) C) D →L[𝕜] E}
    (h : ∀ w x y z,
      f (((w ⊗ₜ[𝕜] x) ⊗ₜ[𝕜] y) ⊗ₜ[𝕜] z) = g (((w ⊗ₜ[𝕜] x) ⊗ₜ[𝕜] y) ⊗ₜ[𝕜] z)) : f = g := by
  apply tensorProduct_clm_ext_three
  intro wx y z
  induction wx using TensorProduct.inductionOn with
  | tmul w x => exact h w x y z
  | add a b ha hb =>
    rw [TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, map_add, ha, hb]

private theorem tensorProduct_inner_eq {A B C : Type*}
    [NormedAddCommGroup A] [InnerProductSpace 𝕜 A]
    [NormedAddCommGroup B] [InnerProductSpace 𝕜 B]
    [NormedAddCommGroup C] [InnerProductSpace 𝕜 C]
    (L : TensorProduct 𝕜 A B →L[𝕜] C)
    (h : ∀ x y x' y',
      inner 𝕜 (L (x ⊗ₜ[𝕜] y)) (L (x' ⊗ₜ[𝕜] y')) = inner 𝕜 (x ⊗ₜ[𝕜] y) (x' ⊗ₜ[𝕜] y')) :
    ∀ u v : TensorProduct 𝕜 A B, inner 𝕜 (L u) (L v) = inner 𝕜 u v := by
  intro u v
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ hu₁ hu₂ =>
    rw [map_add, inner_add_left, inner_add_left, hu₁, hu₂]
  | tmul x y =>
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ hv₁ hv₂ =>
      rw [map_add, inner_add_right, inner_add_right, hv₁, hv₂]
    | tmul x' y' => exact h x y x' y'

private theorem tensorProduct_inner_eq_three {A B C D : Type*}
    [NormedAddCommGroup A] [InnerProductSpace 𝕜 A]
    [NormedAddCommGroup B] [InnerProductSpace 𝕜 B]
    [NormedAddCommGroup C] [InnerProductSpace 𝕜 C]
    [NormedAddCommGroup D] [InnerProductSpace 𝕜 D]
    (L : TensorProduct 𝕜 (TensorProduct 𝕜 A B) C →L[𝕜] D)
    (h : ∀ x y z x' y' z',
      inner 𝕜 (L ((x ⊗ₜ[𝕜] y) ⊗ₜ[𝕜] z)) (L ((x' ⊗ₜ[𝕜] y') ⊗ₜ[𝕜] z')) =
        inner 𝕜 ((x ⊗ₜ[𝕜] y) ⊗ₜ[𝕜] z) ((x' ⊗ₜ[𝕜] y') ⊗ₜ[𝕜] z')) :
    ∀ u v : TensorProduct 𝕜 (TensorProduct 𝕜 A B) C, inner 𝕜 (L u) (L v) = inner 𝕜 u v := by
  apply tensorProduct_inner_eq
  intro xy z x'y' z'
  induction xy using TensorProduct.inductionOn with
  | add a₁ a₂ ha₁ ha₂ =>
    rw [TensorProduct.add_tmul, map_add, inner_add_left, inner_add_left, ha₁, ha₂]
  | tmul x y =>
    induction x'y' using TensorProduct.inductionOn with
    | add b₁ b₂ hb₁ hb₂ =>
      rw [TensorProduct.add_tmul, map_add, inner_add_right, inner_add_right, hb₁, hb₂]
    | tmul x' y' => exact h x y z x' y' z'

private theorem isUnitary_of_iso_inner_eq {E F : FDHilbCat.{u, v} 𝕜} (e : E ≅ F)
    (hinner : ∀ x y : E, inner 𝕜 ((e.hom.hom : E →L[𝕜] F) x) ((e.hom.hom : E →L[𝕜] F) y) =
      inner 𝕜 x y) : IsUnitary e.hom := by
  have hdag : e.hom† = e.inv := by
    apply hom_ext_apply
    intro y
    apply ext_inner_left 𝕜
    intro x
    let L : E →L[𝕜] F := e.hom.hom
    let R : F →L[𝕜] E := e.inv.hom
    change inner 𝕜 x (ContinuousLinearMap.adjoint L y) = inner 𝕜 x (R y)
    rw [ContinuousLinearMap.adjoint_inner_right]
    have hy : L (R y) = y :=
      congrArg (fun k : F ⟶ F ↦ (k.hom : F →L[𝕜] F) y) e.inv_hom_id
    conv_lhs => rw [← hy]
    exact hinner x (R y)
  rw [isUnitary_iff, hdag]
  exact ⟨e.hom_inv_id, e.inv_hom_id⟩

/-- The canonical Hilbert tensor product monoidal structure on `FDHilbCat 𝕜`. -/
noncomputable instance instMonoidalCategory : MonoidalCategory (FDHilbCat.{u, v} 𝕜) where
  tensorObj := tensorObj
  whiskerLeft := fun X _ _ f ↦ tensorHom (𝟙 X) f
  whiskerRight := fun f Y ↦ tensorHom f (𝟙 Y)
  tensorHom := fun f g ↦ tensorHom f g
  tensorUnit := tensorUnit.{u, v} 𝕜
  associator := fun X Y Z ↦
    { hom := ofCLM (TensorProduct.assoc 𝕜 X Y Z).toContinuousLinearEquiv.toContinuousLinearMap
      inv := ofCLM
        (TensorProduct.assoc 𝕜 X Y Z).symm.toContinuousLinearEquiv.toContinuousLinearMap
      hom_inv_id := by
        apply hom_ext_apply
        intro x
        exact (TensorProduct.assoc 𝕜 X Y Z).symm_apply_apply x
      inv_hom_id := by
        apply hom_ext_apply
        intro x
        exact (TensorProduct.assoc 𝕜 X Y Z).apply_symm_apply x }
  leftUnitor := fun X ↦
    let e := (TensorProduct.congr
      ((EuclideanSpace.equiv PUnit.{v + 1} 𝕜).toLinearEquiv.trans
        (LinearEquiv.funUnique PUnit.{v + 1} 𝕜 𝕜))
      (LinearEquiv.refl 𝕜 X)).trans (TensorProduct.lid 𝕜 X)
    { hom := ofCLM e.toContinuousLinearEquiv.toContinuousLinearMap
      inv := ofCLM e.symm.toContinuousLinearEquiv.toContinuousLinearMap
      hom_inv_id := by
        apply hom_ext_apply
        intro x
        exact e.symm_apply_apply x
      inv_hom_id := by
        apply hom_ext_apply
        intro x
        exact e.apply_symm_apply x }
  rightUnitor := fun X ↦
    let e := (TensorProduct.congr (LinearEquiv.refl 𝕜 X)
      ((EuclideanSpace.equiv PUnit.{v + 1} 𝕜).toLinearEquiv.trans
        (LinearEquiv.funUnique PUnit.{v + 1} 𝕜 𝕜))).trans (TensorProduct.rid 𝕜 X)
    { hom := ofCLM e.toContinuousLinearEquiv.toContinuousLinearMap
      inv := ofCLM e.symm.toContinuousLinearEquiv.toContinuousLinearMap
      hom_inv_id := by
        apply hom_ext_apply
        intro x
        exact e.symm_apply_apply x
      inv_hom_id := by
        apply hom_ext_apply
        intro x
        exact e.apply_symm_apply x }
  tensorHom_def := fun f g ↦ by
    apply hom_ext
    apply tensorProduct_clm_ext
    intro x y
    change (TensorProduct.mapL f.hom g.hom) (x ⊗ₜ[𝕜] y) =
      (TensorProduct.mapL (ContinuousLinearMap.id 𝕜 _) g.hom)
        ((TensorProduct.mapL f.hom (ContinuousLinearMap.id 𝕜 _)) (x ⊗ₜ[𝕜] y))
    simp
  id_tensorHom_id := fun X₁ X₂ ↦ by
    apply hom_ext
    apply tensorProduct_clm_ext
    intro x y
    change (TensorProduct.mapL (ContinuousLinearMap.id 𝕜 X₁) (ContinuousLinearMap.id 𝕜 X₂))
      (x ⊗ₜ[𝕜] y) = x ⊗ₜ[𝕜] y
    simp
  tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦ by
    apply hom_ext
    apply tensorProduct_clm_ext
    intro x y
    change (TensorProduct.mapL g₁.hom g₂.hom) ((TensorProduct.mapL f₁.hom f₂.hom) (x ⊗ₜ[𝕜] y)) =
      (TensorProduct.mapL (g₁.hom.comp f₁.hom) (g₂.hom.comp f₂.hom)) (x ⊗ₜ[𝕜] y)
    simp
  whiskerLeft_id := fun X Y ↦ by
    apply hom_ext
    apply tensorProduct_clm_ext
    intro x y
    change (TensorProduct.mapL (ContinuousLinearMap.id 𝕜 X) (ContinuousLinearMap.id 𝕜 Y))
      (x ⊗ₜ[𝕜] y) = x ⊗ₜ[𝕜] y
    simp
  id_whiskerRight := fun X Y ↦ by
    apply hom_ext
    apply tensorProduct_clm_ext
    intro x y
    change (TensorProduct.mapL (ContinuousLinearMap.id 𝕜 X) (ContinuousLinearMap.id 𝕜 Y))
      (x ⊗ₜ[𝕜] y) = x ⊗ₜ[𝕜] y
    simp
  associator_naturality := fun f₁ f₂ f₃ ↦ by
    apply hom_ext
    apply tensorProduct_clm_ext_three
    intro x y z
    change (TensorProduct.assoc 𝕜 _ _ _)
        ((TensorProduct.mapL (TensorProduct.mapL f₁.hom f₂.hom) f₃.hom)
          ((x ⊗ₜ[𝕜] y) ⊗ₜ[𝕜] z)) =
      (TensorProduct.mapL f₁.hom (TensorProduct.mapL f₂.hom f₃.hom))
        ((TensorProduct.assoc 𝕜 _ _ _) ((x ⊗ₜ[𝕜] y) ⊗ₜ[𝕜] z))
    simp
  leftUnitor_naturality := fun f ↦ by
    apply hom_ext
    apply tensorProduct_clm_ext
    intro c x
    change c.ofLp PUnit.unit • (f.hom : _ →L[𝕜] _) x =
      (f.hom : _ →L[𝕜] _) (c.ofLp PUnit.unit • x)
    exact (map_smul _ _ _).symm
  rightUnitor_naturality := fun f ↦ by
    apply hom_ext
    apply tensorProduct_clm_ext
    intro x c
    change c.ofLp PUnit.unit • (f.hom : _ →L[𝕜] _) x =
      (f.hom : _ →L[𝕜] _) (c.ofLp PUnit.unit • x)
    exact (map_smul _ _ _).symm
  pentagon := fun W X Y Z ↦ by
    apply hom_ext
    apply tensorProduct_clm_ext_four
    intro w x y z
    change (TensorProduct.mapL (ContinuousLinearMap.id 𝕜 W)
        (TensorProduct.assoc 𝕜 X Y Z).toContinuousLinearEquiv.toContinuousLinearMap)
        ((TensorProduct.assoc 𝕜 W (TensorProduct 𝕜 X Y) Z)
          ((TensorProduct.mapL
            (TensorProduct.assoc 𝕜 W X Y).toContinuousLinearEquiv.toContinuousLinearMap
            (ContinuousLinearMap.id 𝕜 Z)) (((w ⊗ₜ[𝕜] x) ⊗ₜ[𝕜] y) ⊗ₜ[𝕜] z))) =
      (TensorProduct.assoc 𝕜 W X (TensorProduct 𝕜 Y Z))
        ((TensorProduct.assoc 𝕜 (TensorProduct 𝕜 W X) Y Z) (((w ⊗ₜ[𝕜] x) ⊗ₜ[𝕜] y) ⊗ₜ[𝕜] z))
    simp
  triangle := fun X Y ↦ by
    apply hom_ext
    apply tensorProduct_clm_ext_three
    intro x c y
    let eL := (TensorProduct.congr
      ((EuclideanSpace.equiv PUnit.{v + 1} 𝕜).toLinearEquiv.trans
        (LinearEquiv.funUnique PUnit.{v + 1} 𝕜 𝕜))
      (LinearEquiv.refl 𝕜 Y)).trans (TensorProduct.lid 𝕜 Y)
    let eR := (TensorProduct.congr (LinearEquiv.refl 𝕜 X)
      ((EuclideanSpace.equiv PUnit.{v + 1} 𝕜).toLinearEquiv.trans
        (LinearEquiv.funUnique PUnit.{v + 1} 𝕜 𝕜))).trans (TensorProduct.rid 𝕜 X)
    change (TensorProduct.mapL (ContinuousLinearMap.id 𝕜 X)
        eL.toContinuousLinearEquiv.toContinuousLinearMap)
        ((TensorProduct.assoc 𝕜 X (EuclideanSpace 𝕜 PUnit.{v + 1}) Y)
          ((x ⊗ₜ[𝕜] c) ⊗ₜ[𝕜] y)) =
      (TensorProduct.mapL eR.toContinuousLinearEquiv.toContinuousLinearMap
        (ContinuousLinearMap.id 𝕜 Y)) ((x ⊗ₜ[𝕜] c) ⊗ₜ[𝕜] y)
    simp [eL, eR, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

/-- The underlying carrier of `E ⊗ F` in `FDHilbCat 𝕜` is `TensorProduct 𝕜 E F`. -/
@[simp, grind =] theorem tensorObj_carrier (E F : FDHilbCat.{u, v} 𝕜) :
    (E ⊗ F).carrier = TensorProduct 𝕜 E F := rfl

/-- The underlying carrier of `𝟙_ (FDHilbCat 𝕜)` is `EuclideanSpace 𝕜 PUnit`. -/
@[simp, grind =] theorem tensorUnit_carrier :
    (𝟙_ (FDHilbCat.{u, v} 𝕜)).carrier = EuclideanSpace 𝕜 PUnit.{v + 1} := rfl

/-- Underlying continuous linear map of a tensor product of morphisms in `FDHilbCat 𝕜`. -/
@[simp, grind =] theorem tensorHom_hom {E₁ F₁ E₂ F₂ : FDHilbCat.{u, v} 𝕜}
    (f : E₁ ⟶ F₁) (g : E₂ ⟶ F₂) :
    (f ⊗ₘ g).hom = TensorProduct.mapL f.hom g.hom := rfl

/-- Action of `f ⊗ₘ g` on a pure tensor `x ⊗ₜ[𝕜] y`. -/
@[grind =] theorem tensorHom_tmul {E₁ F₁ E₂ F₂ : FDHilbCat.{u, v} 𝕜}
    (f : E₁ ⟶ F₁) (g : E₂ ⟶ F₂) (x : E₁) (y : E₂) :
    (f ⊗ₘ g).hom (x ⊗ₜ[𝕜] y) = f.hom x ⊗ₜ[𝕜] g.hom y :=
  TensorProduct.mapL_tmul f.hom g.hom x y

/-- Underlying continuous linear map of left whiskering `X ◁ f` in `FDHilbCat 𝕜`. -/
@[simp, grind =] theorem whiskerLeft_hom (X : FDHilbCat.{u, v} 𝕜) {Y Z : FDHilbCat.{u, v} 𝕜}
    (f : Y ⟶ Z) :
    (X ◁ f).hom = TensorProduct.mapL (ContinuousLinearMap.id 𝕜 X) f.hom := rfl

/-- Action of left whiskering `X ◁ f` on a pure tensor `x ⊗ₜ[𝕜] y`. -/
@[grind =] theorem whiskerLeft_tmul (X : FDHilbCat.{u, v} 𝕜) {Y Z : FDHilbCat.{u, v} 𝕜}
    (f : Y ⟶ Z) (x : X) (y : Y) :
    (X ◁ f).hom (x ⊗ₜ[𝕜] y) = x ⊗ₜ[𝕜] f.hom y :=
  TensorProduct.mapL_tmul (ContinuousLinearMap.id 𝕜 X) f.hom x y

/-- Underlying continuous linear map of right whiskering `f ▷ Y` in `FDHilbCat 𝕜`. -/
@[simp, grind =] theorem whiskerRight_hom {X Y : FDHilbCat.{u, v} 𝕜} (f : X ⟶ Y)
    (Z : FDHilbCat.{u, v} 𝕜) :
    (f ▷ Z).hom = TensorProduct.mapL f.hom (ContinuousLinearMap.id 𝕜 Z) := rfl

/-- Action of right whiskering `f ▷ Z` on a pure tensor `x ⊗ₜ[𝕜] z`. -/
@[grind =] theorem whiskerRight_tmul {X Y : FDHilbCat.{u, v} 𝕜} (f : X ⟶ Y)
    (Z : FDHilbCat.{u, v} 𝕜) (x : X) (z : Z) :
    (f ▷ Z).hom (x ⊗ₜ[𝕜] z) = f.hom x ⊗ₜ[𝕜] z :=
  TensorProduct.mapL_tmul f.hom (ContinuousLinearMap.id 𝕜 Z) x z

/-- Action of the associator `(α_ E F G).hom` on a pure tensor `(x ⊗ₜ y) ⊗ₜ z`. -/
@[grind =] theorem associator_hom_tmul (E F G : FDHilbCat.{u, v} 𝕜) (x : E) (y : F) (z : G) :
    (α_ E F G).hom.hom ((x ⊗ₜ[𝕜] y) ⊗ₜ[𝕜] z) = x ⊗ₜ[𝕜] (y ⊗ₜ[𝕜] z) := by
  change (TensorProduct.assoc 𝕜 E F G) ((x ⊗ₜ[𝕜] y) ⊗ₜ[𝕜] z) = x ⊗ₜ[𝕜] (y ⊗ₜ[𝕜] z)
  exact TensorProduct.assoc_tmul x y z

/-- Action of the inverse associator `(α_ E F G).inv` on a pure tensor `x ⊗ₜ (y ⊗ₜ z)`. -/
@[grind =] theorem associator_inv_tmul (E F G : FDHilbCat.{u, v} 𝕜) (x : E) (y : F) (z : G) :
    (α_ E F G).inv.hom (x ⊗ₜ[𝕜] (y ⊗ₜ[𝕜] z)) = (x ⊗ₜ[𝕜] y) ⊗ₜ[𝕜] z := by
  change (TensorProduct.assoc 𝕜 E F G).symm (x ⊗ₜ[𝕜] (y ⊗ₜ[𝕜] z)) = (x ⊗ₜ[𝕜] y) ⊗ₜ[𝕜] z
  exact TensorProduct.assoc_symm_tmul x y z

/-- Action of the left unitor `(λ_ E).hom` on a pure tensor `c ⊗ₜ x`. -/
@[grind =] theorem leftUnitor_hom_tmul (E : FDHilbCat.{u, v} 𝕜)
    (c : EuclideanSpace 𝕜 PUnit.{v + 1}) (x : E) :
    (λ_ E).hom.hom (c ⊗ₜ[𝕜] x) = c.ofLp PUnit.unit • x := by
  change ((TensorProduct.congr
    ((EuclideanSpace.equiv PUnit.{v + 1} 𝕜).toLinearEquiv.trans
      (LinearEquiv.funUnique PUnit.{v + 1} 𝕜 𝕜))
    (LinearEquiv.refl 𝕜 E)).trans (TensorProduct.lid 𝕜 E)) (c ⊗ₜ[𝕜] x) = c.ofLp PUnit.unit • x
  simp

/-- Action of the inverse left unitor `(λ_ E).inv` on a vector `x`. -/
@[grind =] theorem leftUnitor_inv_apply (E : FDHilbCat.{u, v} 𝕜) (x : E) :
    (λ_ E).inv.hom x = (WithLp.toLp 2 (fun _ : PUnit.{v + 1} ↦ (1 : 𝕜))) ⊗ₜ[𝕜] x := by
  change ((TensorProduct.congr
    ((EuclideanSpace.equiv PUnit.{v + 1} 𝕜).toLinearEquiv.trans
      (LinearEquiv.funUnique PUnit.{v + 1} 𝕜 𝕜))
    (LinearEquiv.refl 𝕜 E)).trans (TensorProduct.lid 𝕜 E)).symm x = _
  simp only [TensorProduct.congr_symm, LinearEquiv.refl_symm, LinearEquiv.trans_symm]
  rfl

/-- Action of the right unitor `(ρ_ E).hom` on a pure tensor `x ⊗ₜ c`. -/
@[grind =] theorem rightUnitor_hom_tmul (E : FDHilbCat.{u, v} 𝕜) (x : E)
    (c : EuclideanSpace 𝕜 PUnit.{v + 1}) :
    (ρ_ E).hom.hom (x ⊗ₜ[𝕜] c) = c.ofLp PUnit.unit • x := by
  change ((TensorProduct.congr (LinearEquiv.refl 𝕜 E)
    ((EuclideanSpace.equiv PUnit.{v + 1} 𝕜).toLinearEquiv.trans
      (LinearEquiv.funUnique PUnit.{v + 1} 𝕜 𝕜))).trans (TensorProduct.rid 𝕜 E)) (x ⊗ₜ[𝕜] c) =
    c.ofLp PUnit.unit • x
  simp

/-- Action of the inverse right unitor `(ρ_ E).inv` on a vector `x`. -/
@[grind =] theorem rightUnitor_inv_apply (E : FDHilbCat.{u, v} 𝕜) (x : E) :
    (ρ_ E).inv.hom x = x ⊗ₜ[𝕜] (WithLp.toLp 2 (fun _ : PUnit.{v + 1} ↦ (1 : 𝕜))) := by
  change ((TensorProduct.congr (LinearEquiv.refl 𝕜 E)
    ((EuclideanSpace.equiv PUnit.{v + 1} 𝕜).toLinearEquiv.trans
      (LinearEquiv.funUnique PUnit.{v + 1} 𝕜 𝕜))).trans (TensorProduct.rid 𝕜 E)).symm x = _
  simp only [TensorProduct.congr_symm, LinearEquiv.refl_symm, LinearEquiv.trans_symm]
  rfl

/-- The canonical symmetric braiding on `FDHilbCat 𝕜` given by swapping tensor factors. -/
noncomputable instance instSymmetricCategory : SymmetricCategory (FDHilbCat.{u, v} 𝕜) where
  braiding X Y :=
    { hom := ofCLM (TensorProduct.comm 𝕜 X Y).toContinuousLinearEquiv.toContinuousLinearMap
      inv := ofCLM (TensorProduct.comm 𝕜 X Y).symm.toContinuousLinearEquiv.toContinuousLinearMap
      hom_inv_id := by
        apply hom_ext_apply
        intro x
        exact (TensorProduct.comm 𝕜 X Y).symm_apply_apply x
      inv_hom_id := by
        apply hom_ext_apply
        intro x
        exact (TensorProduct.comm 𝕜 X Y).apply_symm_apply x }
  braiding_naturality_right X _ _ f := by
    apply hom_ext
    apply tensorProduct_clm_ext
    intro x y
    change (TensorProduct.comm 𝕜 _ _)
        ((TensorProduct.mapL (ContinuousLinearMap.id 𝕜 X) f.hom) (x ⊗ₜ[𝕜] y)) =
      (TensorProduct.mapL f.hom (ContinuousLinearMap.id 𝕜 X))
        ((TensorProduct.comm 𝕜 _ _) (x ⊗ₜ[𝕜] y))
    simp
  braiding_naturality_left f Z := by
    apply hom_ext
    apply tensorProduct_clm_ext
    intro x z
    change (TensorProduct.comm 𝕜 _ _)
        ((TensorProduct.mapL f.hom (ContinuousLinearMap.id 𝕜 Z)) (x ⊗ₜ[𝕜] z)) =
      (TensorProduct.mapL (ContinuousLinearMap.id 𝕜 Z) f.hom)
        ((TensorProduct.comm 𝕜 _ _) (x ⊗ₜ[𝕜] z))
    simp
  hexagon_forward X Y Z := by
    apply hom_ext
    apply tensorProduct_clm_ext_three
    intro x y z
    change (TensorProduct.assoc 𝕜 Y Z X)
        ((TensorProduct.comm 𝕜 X (TensorProduct 𝕜 Y Z))
          ((TensorProduct.assoc 𝕜 X Y Z) ((x ⊗ₜ[𝕜] y) ⊗ₜ[𝕜] z))) =
      (TensorProduct.mapL (ContinuousLinearMap.id 𝕜 Y)
        (TensorProduct.comm 𝕜 X Z).toContinuousLinearEquiv.toContinuousLinearMap)
        ((TensorProduct.assoc 𝕜 Y X Z)
          ((TensorProduct.mapL
            (TensorProduct.comm 𝕜 X Y).toContinuousLinearEquiv.toContinuousLinearMap
            (ContinuousLinearMap.id 𝕜 Z)) ((x ⊗ₜ[𝕜] y) ⊗ₜ[𝕜] z)))
    simp
  hexagon_reverse X Y Z := by
    apply hom_ext
    apply tensorProduct_clm_ext_three_right
    intro x y z
    change (TensorProduct.assoc 𝕜 Z X Y).symm
        ((TensorProduct.comm 𝕜 (TensorProduct 𝕜 X Y) Z)
          ((TensorProduct.assoc 𝕜 X Y Z).symm (x ⊗ₜ[𝕜] (y ⊗ₜ[𝕜] z)))) =
      (TensorProduct.mapL
        (TensorProduct.comm 𝕜 X Z).toContinuousLinearEquiv.toContinuousLinearMap
        (ContinuousLinearMap.id 𝕜 Y))
        ((TensorProduct.assoc 𝕜 X Z Y).symm
          ((TensorProduct.mapL (ContinuousLinearMap.id 𝕜 X)
            (TensorProduct.comm 𝕜 Y Z).toContinuousLinearEquiv.toContinuousLinearMap)
            (x ⊗ₜ[𝕜] (y ⊗ₜ[𝕜] z))))
    simp
  symmetry X Y := by
    apply hom_ext
    apply tensorProduct_clm_ext
    intro x y
    change (TensorProduct.comm 𝕜 Y X) ((TensorProduct.comm 𝕜 X Y) (x ⊗ₜ[𝕜] y)) = x ⊗ₜ[𝕜] y
    simp

/-- Action of the braiding `(β_ E F).hom` on a pure tensor `x ⊗ₜ y`. -/
@[grind =] theorem braiding_hom_tmul (E F : FDHilbCat.{u, v} 𝕜) (x : E) (y : F) :
    (β_ E F).hom.hom (x ⊗ₜ[𝕜] y) = y ⊗ₜ[𝕜] x := by
  change (TensorProduct.comm 𝕜 E F) (x ⊗ₜ[𝕜] y) = y ⊗ₜ[𝕜] x
  simp

/-- Action of the inverse braiding `(β_ E F).inv` on a pure tensor `y ⊗ₜ x`. -/
@[grind =] theorem braiding_inv_tmul (E F : FDHilbCat.{u, v} 𝕜) (y : F) (x : E) :
    (β_ E F).inv.hom (y ⊗ₜ[𝕜] x) = x ⊗ₜ[𝕜] y := by
  change (TensorProduct.comm 𝕜 E F).symm (y ⊗ₜ[𝕜] x) = x ⊗ₜ[𝕜] y
  simp

/-- `FDHilbCat 𝕜` is a dagger monoidal category: adjoints distribute over Hilbert tensor products
and the associator and unitors are unitary. -/
instance instDaggerMonoidalCategory : DaggerMonoidalCategory (FDHilbCat.{u, v} 𝕜) where
  tensorHom_dagger f g := hom_ext (TensorProduct.adjoint_mapL f.hom g.hom)
  unitary_associator X Y Z := by
    apply isUnitary_of_iso_inner_eq (α_ X Y Z)
    apply tensorProduct_inner_eq_three (𝕜 := 𝕜) ((α_ X Y Z).hom.hom : _ →L[𝕜] _)
    intro x y z x' y' z'
    change inner 𝕜 (x ⊗ₜ[𝕜] (y ⊗ₜ[𝕜] z)) (x' ⊗ₜ[𝕜] (y' ⊗ₜ[𝕜] z')) =
      inner 𝕜 ((x ⊗ₜ[𝕜] y) ⊗ₜ[𝕜] z) ((x' ⊗ₜ[𝕜] y') ⊗ₜ[𝕜] z')
    simp [TensorProduct.inner_tmul, mul_assoc]
  unitary_leftUnitor X := by
    apply isUnitary_of_iso_inner_eq (λ_ X)
    apply tensorProduct_inner_eq (𝕜 := 𝕜) ((λ_ X).hom.hom : _ →L[𝕜] _)
    intro c x c' x'
    change inner 𝕜 (c.ofLp PUnit.unit • x) (c'.ofLp PUnit.unit • x') =
      inner 𝕜 (c ⊗ₜ[𝕜] x) (c' ⊗ₜ[𝕜] x')
    rw [inner_smul_left, inner_smul_right, TensorProduct.inner_tmul]
    change (starRingEnd 𝕜) (c.ofLp PUnit.unit) * (c'.ofLp PUnit.unit * inner 𝕜 x x') =
      inner 𝕜 (c : EuclideanSpace 𝕜 PUnit.{v + 1}) (c' : EuclideanSpace 𝕜 PUnit.{v + 1}) *
        inner 𝕜 x x'
    rw [PiLp.inner_apply, Fintype.sum_unique, RCLike.inner_apply]
    ring
  unitary_rightUnitor X := by
    apply isUnitary_of_iso_inner_eq (ρ_ X)
    apply tensorProduct_inner_eq (𝕜 := 𝕜) ((ρ_ X).hom.hom : _ →L[𝕜] _)
    intro x c x' c'
    change inner 𝕜 (c.ofLp PUnit.unit • x) (c'.ofLp PUnit.unit • x') =
      inner 𝕜 (x ⊗ₜ[𝕜] c) (x' ⊗ₜ[𝕜] c')
    rw [inner_smul_left, inner_smul_right, TensorProduct.inner_tmul]
    change (starRingEnd 𝕜) (c.ofLp PUnit.unit) * (c'.ofLp PUnit.unit * inner 𝕜 x x') =
      inner 𝕜 x x' *
        inner 𝕜 (c : EuclideanSpace 𝕜 PUnit.{v + 1}) (c' : EuclideanSpace 𝕜 PUnit.{v + 1})
    rw [PiLp.inner_apply, Fintype.sum_unique, RCLike.inner_apply]
    ring

/-- `FDHilbCat 𝕜` is a dagger braided (hence symmetric monoidal dagger) category: every tensor
swap braiding is unitary. -/
instance instDaggerBraidedCategory : DaggerBraidedCategory (FDHilbCat.{u, v} 𝕜) where
  unitary_braiding X Y := by
    apply isUnitary_of_iso_inner_eq (β_ X Y)
    apply tensorProduct_inner_eq (𝕜 := 𝕜) ((β_ X Y).hom.hom : _ →L[𝕜] _)
    intro x y x' y'
    change inner 𝕜 (y ⊗ₜ[𝕜] x) (y' ⊗ₜ[𝕜] x') = inner 𝕜 (x ⊗ₜ[𝕜] y) (x' ⊗ₜ[𝕜] y')
    simp [TensorProduct.inner_tmul, mul_comm]

end Monoidal

/-! ### Separation Witnesses on `ℂ²` -/

section SeparationWitnesses

private noncomputable def swapFinTwoLI :
    of ℂ (EuclideanSpace ℂ (Fin 2)) ≃ₗᵢ[ℂ] of ℂ (EuclideanSpace ℂ (Fin 2)) where
  toLinearEquiv :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ x.ofLp (Equiv.swap (0 : Fin 2) 1 i))
      invFun := fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ x.ofLp (Equiv.swap (0 : Fin 2) 1 i))
      left_inv := fun x ↦ by
        apply (WithLp.equiv 2 (Fin 2 → ℂ)).injective
        funext i
        simp [Equiv.swap_apply_self]
      right_inv := fun x ↦ by
        apply (WithLp.equiv 2 (Fin 2 → ℂ)).injective
        funext i
        simp [Equiv.swap_apply_self]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  norm_map' := fun x ↦ by
    let x' : EuclideanSpace ℂ (Fin 2) := x
    let y : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ x'.ofLp (Equiv.swap (0 : Fin 2) 1 i))
    change ‖y‖ = ‖x'‖
    have hinner : inner ℂ y y = inner ℂ x' x' := by
      simp only [y, PiLp.inner_apply, Fin.sum_univ_two, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      ring
    have hsq : ‖y‖ ^ 2 = ‖x'‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), hinner]
    nlinarith [norm_nonneg y, norm_nonneg x']

/-- The coordinate-swap operator on `EuclideanSpace ℂ (Fin 2)` as a morphism in `FDHilbCat ℂ`. -/
noncomputable def swapFinTwo :
    of ℂ (EuclideanSpace ℂ (Fin 2)) ⟶ of ℂ (EuclideanSpace ℂ (Fin 2)) :=
  ofLinearIsometryEquiv swapFinTwoLI

/-- Action of `swapFinTwo` on a vector `x ∈ EuclideanSpace ℂ (Fin 2)`. -/
@[simp] theorem swapFinTwo_apply (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    (swapFinTwo.hom x).ofLp i = x.ofLp (Equiv.swap (0 : Fin 2) 1 i) := by
  simp only [swapFinTwo]
  rfl

/-- Positive separation witness: `swapFinTwo` is a unitary morphism in `FDHilbCat ℂ`. -/
theorem isUnitary_swapFinTwo : IsUnitary swapFinTwo :=
  isUnitary_ofLinearIsometryEquiv swapFinTwoLI

/-- The scaling operator `2 • 𝟙` on `EuclideanSpace ℂ (Fin 2)` as a morphism in `FDHilbCat ℂ`. -/
noncomputable def scaleTwoFinTwo :
    of ℂ (EuclideanSpace ℂ (Fin 2)) ⟶ of ℂ (EuclideanSpace ℂ (Fin 2)) :=
  (2 : ℂ) • 𝟙 (of ℂ (EuclideanSpace ℂ (Fin 2)))

/-- Action of `scaleTwoFinTwo` on a vector `x ∈ EuclideanSpace ℂ (Fin 2)`. -/
@[simp] theorem scaleTwoFinTwo_apply (x : EuclideanSpace ℂ (Fin 2)) :
    scaleTwoFinTwo.hom x = (2 : ℂ) • x := by
  simp [scaleTwoFinTwo]

/-- `scaleTwoFinTwo` is an isomorphism in `FDHilbCat ℂ`. -/
theorem isIso_scaleTwoFinTwo : IsIso scaleTwoFinTwo := by
  refine ⟨⟨(2⁻¹ : ℂ) • 𝟙 (of ℂ (EuclideanSpace ℂ (Fin 2))), ?_, ?_⟩⟩
  · apply hom_ext_apply
    intro x
    simp [scaleTwoFinTwo, smul_smul]
  · apply hom_ext_apply
    intro x
    simp [scaleTwoFinTwo, smul_smul]

/-- Negative separation witness: the invertible scaling operator `2 • 𝟙` on
`EuclideanSpace ℂ (Fin 2)` is not unitary. -/
theorem not_isUnitary_scaleTwoFinTwo : ¬ IsUnitary scaleTwoFinTwo := by
  intro hu
  let e : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  have hnorm : ‖scaleTwoFinTwo.hom e‖ = ‖e‖ := by
    have := (linearIsometryEquivOfUnitary hu).norm_map e
    simpa [linearIsometryEquivOfUnitary_apply] using this
  have he : ‖e‖ = 1 := by
    simp [e]
  have h2e : ‖scaleTwoFinTwo.hom e‖ = 2 := by
    rw [scaleTwoFinTwo_apply, norm_smul, he, mul_one]
    norm_num
  linarith

end SeparationWitnesses

end FDHilbCat

end PaperLib.Analysis.InnerProductSpace
