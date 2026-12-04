/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Motives.NoriDiagram.Basic
public import PaperLib.CategoryTheory.PreTannakian.TraceAdditivity
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.Basic.Complex.Basic
public import Mathlib.CategoryTheory.Noetherian
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Rigid
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic
public import TauCeti.RepresentationTheory.FDRep.Pivotal

/-!
# Pre-Tannakian and Tannakian Categories, Scalar Dimension, and Fiber Functors

Over a field `k`, a *pre-Tannakian category* (or *symmetric tensor category* in the sense of
Deligne and Etingof--Gelaki--Nikshych--Ostrik) is an abelian, `k`-linear, symmetric rigid monoidal
category `C` with `k`-bilinear tensor product such that the canonical `k`-algebra homomorphism
`algebraMap k (End (𝟙_ C))` is bijective and every object of `C` has finite length
(`IsArtinianObject` and `IsNoetherianObject`). A *fiber functor* on `C` over `k` is an exact,
faithful, `k`-linear braided strong monoidal functor `C ⥤ FGModuleCat k`, and `C` is *Tannakian*
(neutral over `k`) when it is pre-Tannakian and admits a fiber functor over `k`.

Building on `TauCeti`'s canonical Drinfeld spherical structure on symmetric rigid categories and on
exact additivity of categorical traces (`PaperLib.CategoryTheory.PreTannakian.TraceAdditivity`),
this file develops:

1. **Finite-length objects (`IsArtinianObject` and `IsNoetherianObject`)** and descent of the
   ascending and descending chain conditions along any monomorphism-preserving,
   isomorphism-reflecting functor (in particular any faithful left-exact functor out of an abelian
   category), together with the concrete infinite-length separation witness `ℕ →₀ k` in
   `ModuleCat k`.
2. **Pre-Tannakian categories (`IsPreTannakian`) and scalar categorical dimension
   (`IsPreTannakian.scalarDim`)**, including invariance under `k`-linear braided strong monoidal
   functors, multiplicativity on tensor products, and exact additivity across short exact
   sequences.
3. **Fiber functors (`FiberFunctor`) and neutral Tannakian categories (`IsTannakian`)**, along with
   scalar restriction (`Linear.restrictScalars`, `MonoidalLinear.restrictScalars`) and concrete
   non-surjective field-extension separation witnesses (`FGModuleCat ℂ` over `ℝ`).
4. **Automatic faithfulness of exact monoidal functors and Deligne's characteristic-zero
   obstruction to abelianness**: every exact strong monoidal functor out of a `k`-linear rigid
   abelian category with `End (𝟙_ C) ≅ k` into an abelian monoidal category with `𝟙_ D ≠ 0` is
   faithful, and in characteristic zero no `k`-linear symmetric rigid category with
   `End (𝟙_ C) ≅ k` admitting a `k`-linear braided strong monoidal functor to `FGModuleCat k` that
   annihilates a nonzero object can be abelian.
5. **Canonical Tannakian examples**: `FGModuleCat k`, `FDRep k G` for any group `G`, and
   `TauCeti.FGComoduleCat k H` for any commutative `k`-Hopf algebra `H`, together with
   identification of `scalarDim` with `Module.finrank` in all three categories.

## Main declarations

* `CategoryTheory.isNoetherianObject_of_preservesMono_of_reflectsIsomorphisms`,
  `CategoryTheory.isArtinianObject_of_preservesMono_of_reflectsIsomorphisms`,
  `CategoryTheory.isNoetherianObject_of_faithful_of_preservesFiniteLimits`,
  `CategoryTheory.isArtinianObject_of_faithful_of_preservesFiniteLimits`:
  subobject chain-condition descent.
* `CategoryTheory.IsPreTannakian`: `Prop`-valued mixin class for pre-Tannakian categories over `k`,
  with unit endomorphism `k`-algebra equivalence `CategoryTheory.IsPreTannakian.unitEndAlgEquiv` and
  scalar dimension `CategoryTheory.IsPreTannakian.scalarDim` (including
  `CategoryTheory.IsPreTannakian.map_scalarDim` and
  `CategoryTheory.IsPreTannakian.scalarDim_shortExact`).
* `CategoryTheory.FiberFunctor`, `CategoryTheory.IsTannakian`: exact faithful `k`-linear braided
  strong monoidal fiber functors into `FGModuleCat k` and neutral Tannakian categories over `k`.
* `CategoryTheory.faithful_of_exact_monoidal`, `CategoryTheory.FiberFunctor.ofExact`,
  `CategoryTheory.FiberFunctor.ofPreTannakian`,
  `CategoryTheory.not_nonempty_abelian_of_map_isZero`: automatic faithfulness of exact monoidal
  functors and characteristic-zero obstruction to abelianness.
* `FGModuleCat.instIsPreTannakian`, `FGModuleCat.idFiberFunctor`, `FGModuleCat.isTannakian`,
  `FGModuleCat.scalarDim_eq_finrank`, `FDRep.instIsPreTannakian`, `FDRep.forgetFiberFunctor`,
  `FDRep.isTannakian`, `FDRep.scalarDim_eq_finrank`,
  `TauCeti.FGComoduleCat.instMonoidalPreadditive`, `TauCeti.FGComoduleCat.instMonoidalLinear`,
  `TauCeti.FGComoduleCat.forgetToFGModuleCat`, `TauCeti.FGComoduleCat.instIsPreTannakian`,
  `TauCeti.FGComoduleCat.forgetFiberFunctor`, `TauCeti.FGComoduleCat.isTannakian`,
  `TauCeti.FGComoduleCat.scalarDim_eq_finrank`: canonical Tannakian categories and vector-space
  rank formulas.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory ExactPairing
open scoped ZeroObject TensorProduct PaperLib.CategoryTheory

universe u v w z

/-! ### 1. Finite-Length Objects and Subobject Chain Descent -/

namespace CategoryTheory

section FiniteLengthDescent

variable {C : Type*} [Category* C] {D : Type*} [Category* D]

/-- Pushing subobjects forward along a functor `F : C ⥤ D` that preserves monomorphisms and
reflects isomorphisms defines a strictly monotone map `Subobject X → Subobject (F.obj X)`. -/
private theorem strictMono_subobjectMapFunctor (F : C ⥤ D) [F.PreservesMonomorphisms]
    [F.ReflectsIsomorphisms] (X : C) :
    StrictMono (fun S : Subobject X ↦ Subobject.mk (F.map S.arrow)) := by
  intro S₁ S₂ hlt
  have hle : Subobject.mk (F.map S₁.arrow) ≤ Subobject.mk (F.map S₂.arrow) :=
    Subobject.mk_le_mk_of_comm (F.map (Subobject.ofLE S₁ S₂ hlt.le))
      (by rw [← F.map_comp, Subobject.ofLE_arrow])
  refine lt_of_le_of_ne hle fun heq ↦ hlt.not_ge ?_
  let e : F.obj (S₁ : C) ≅ F.obj (S₂ : C) := Subobject.isoOfMkEqMk _ _ heq
  have he_comm : e.hom ≫ F.map S₂.arrow = F.map S₁.arrow := Subobject.ofMkLEMk_comp heq.le
  have hj_eq : F.map (Subobject.ofLE S₁ S₂ hlt.le) = e.hom := by
    apply (cancel_mono (F.map S₂.arrow)).mp
    rw [← F.map_comp, Subobject.ofLE_arrow, he_comm]
  have hiso_map : IsIso (F.map (Subobject.ofLE S₁ S₂ hlt.le)) := by
    rw [hj_eq]
    infer_instance
  have hiso : IsIso (Subobject.ofLE S₁ S₂ hlt.le) :=
    isIso_of_reflects_iso (Subobject.ofLE S₁ S₂ hlt.le) F
  exact Subobject.le_of_comm (inv (Subobject.ofLE S₁ S₂ hlt.le))
    (by rw [← Subobject.ofLE_arrow hlt.le, IsIso.inv_hom_id_assoc])

/-- If `F : C ⥤ D` preserves monomorphisms and reflects isomorphisms, then `IsNoetherianObject`
descends from `F.obj X` to `X`. -/
theorem isNoetherianObject_of_preservesMono_of_reflectsIsomorphisms (F : C ⥤ D)
    [F.PreservesMonomorphisms] [F.ReflectsIsomorphisms] (X : C) [IsNoetherianObject (F.obj X)] :
    IsNoetherianObject X := by
  rw [isNoetherianObject_iff_not_strictMono]
  intro c hc
  exact not_strictMono_of_isNoetherianObject _
    ((strictMono_subobjectMapFunctor F X).comp hc)

/-- If `F : C ⥤ D` preserves monomorphisms and reflects isomorphisms, then `IsArtinianObject`
descends from `F.obj X` to `X`. -/
theorem isArtinianObject_of_preservesMono_of_reflectsIsomorphisms (F : C ⥤ D)
    [F.PreservesMonomorphisms] [F.ReflectsIsomorphisms] (X : C) [IsArtinianObject (F.obj X)] :
    IsArtinianObject X := by
  rw [isArtinianObject_iff_not_strictAnti]
  intro c hc
  exact not_strictAnti_of_isArtinianObject _
    ((strictMono_subobjectMapFunctor F X).comp_strictAnti hc)

/-- Every faithful functor out of a balanced category reflects isomorphisms. -/
theorem Functor.reflectsIsomorphisms_of_faithful_of_balanced [Balanced C] (F : C ⥤ D)
    [F.Faithful] : F.ReflectsIsomorphisms where
  reflects f _ := by
    have : Mono f := F.mono_of_mono_map inferInstance
    have : Epi f := F.epi_of_epi_map inferInstance
    exact isIso_of_mono_of_epi f

/-- Out of an abelian category `C`, if `F : C ⥤ D` is faithful and preserves finite limits, then
`IsNoetherianObject` descends from `F.obj X` to `X`. -/
theorem isNoetherianObject_of_faithful_of_preservesFiniteLimits [Abelian C] (F : C ⥤ D)
    [F.Faithful] [PreservesFiniteLimits F] (X : C) [IsNoetherianObject (F.obj X)] :
    IsNoetherianObject X := by
  have := Functor.reflectsIsomorphisms_of_faithful_of_balanced F
  exact isNoetherianObject_of_preservesMono_of_reflectsIsomorphisms F X

/-- Out of an abelian category `C`, if `F : C ⥤ D` is faithful and preserves finite limits, then
`IsArtinianObject` descends from `F.obj X` to `X`. -/
theorem isArtinianObject_of_faithful_of_preservesFiniteLimits [Abelian C] (F : C ⥤ D)
    [F.Faithful] [PreservesFiniteLimits F] (X : C) [IsArtinianObject (F.obj X)] :
    IsArtinianObject X := by
  have := Functor.reflectsIsomorphisms_of_faithful_of_balanced F
  exact isArtinianObject_of_preservesMono_of_reflectsIsomorphisms F X

end FiniteLengthDescent

/-! ### 2. Pre-Tannakian Categories and Scalar Categorical Dimension -/

/-- A *pre-Tannakian category* (or *symmetric tensor category*) over a field `k` is an abelian,
`k`-linear, symmetric rigid monoidal category `C` with `k`-bilinear tensor product such that:
* `algebraMap k (End (𝟙_ C))` is bijective (`End (𝟙_ C) ≅ k`);
* every object of `C` has finite length (`IsArtinianObject` and `IsNoetherianObject`). -/
class IsPreTannakian (k : Type*) [Field k] (C : Type*) [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [SymmetricCategory C]
    [RigidCategory C] : Prop where
  /-- The canonical `k`-algebra map `k →+* End (𝟙_ C)` is bijective. -/
  bijective_algebraMap_end_unit : Function.Bijective (algebraMap k (End (𝟙_ C)))
  /-- Every object of `C` is Artinian. -/
  isArtinian : ∀ X : C, IsArtinianObject X
  /-- Every object of `C` is Noetherian. -/
  isNoetherian : ∀ X : C, IsNoetherianObject X

attribute [instance] IsPreTannakian.isArtinian IsPreTannakian.isNoetherian

section PreTannakianAPI

variable {k : Type*} [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [SymmetricCategory C]
  [RigidCategory C]

@[simp, grind =]
theorem isPreTannakian_iff :
    IsPreTannakian k C ↔
      Function.Bijective (algebraMap k (End (𝟙_ C))) ∧
        (∀ X : C, IsArtinianObject X) ∧ (∀ X : C, IsNoetherianObject X) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- If `algebraMap k (End (𝟙_ C))` is not bijective, `C` is not pre-Tannakian over `k`. -/
theorem not_isPreTannakian_of_not_bijective
    (h : ¬ Function.Bijective (algebraMap k (End (𝟙_ C)))) : ¬ IsPreTannakian k C :=
  fun hC ↦ h hC.bijective_algebraMap_end_unit

/-- If `C` contains a non-Noetherian object, `C` is not pre-Tannakian over `k`. -/
theorem not_isPreTannakian_of_not_isNoetherianObject {X : C} (hX : ¬ IsNoetherianObject X) :
    ¬ IsPreTannakian k C :=
  fun hC ↦ hX (hC.isNoetherian X)

/-- If `C` contains a non-Artinian object, `C` is not pre-Tannakian over `k`. -/
theorem not_isPreTannakian_of_not_isArtinianObject {X : C} (hX : ¬ IsArtinianObject X) :
    ¬ IsPreTannakian k C :=
  fun hC ↦ hX (hC.isArtinian X)

end PreTannakianAPI

section MapQuantumDimSmul

/-- Any `k`-linear braided strong monoidal functor `F : C ⥤ D` between `k`-linear symmetric rigid
categories carries scalar-multiple quantum dimensions `quantumDim X = c • 𝟙 (𝟙_ C)` to
`quantumDim (F.obj X) = c • 𝟙 (𝟙_ D)`. -/
theorem map_quantumDim_eq_smul {k : Type*} [Semiring k]
    {C : Type*} [Category* C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [SymmetricCategory C] [RigidCategory C]
    {D : Type*} [Category* D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [SymmetricCategory D] [RigidCategory D]
    (F : C ⥤ D) [F.Linear k] [F.Braided] {X : C} {c : k}
    (hc : TauCeti.quantumDim X = c • 𝟙 (𝟙_ C)) :
    TauCeti.quantumDim (F.obj X) = c • 𝟙 (𝟙_ D) := by
  rw [F.quantumDim_map X, hc, Functor.map_smul, F.map_id, Linear.smul_comp,
    Category.id_comp, Linear.comp_smul, Functor.Monoidal.ε_η]

end MapQuantumDimSmul

namespace IsPreTannakian

/-- In any pre-Tannakian category over a field `k`, the monoidal unit `𝟙_ C` is simple. -/
theorem simple_tensorUnit (k : Type*) [Field k] (C : Type*) [Category* C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [SymmetricCategory C] [RigidCategory C] [IsPreTannakian k C] : Simple (𝟙_ C) :=
  simple_tensorUnit_of_bijective_algebraMap
    (bijective_algebraMap_end_unit : Function.Bijective (algebraMap k (End (𝟙_ C))))

variable (k : Type*) [Field k] (C : Type*) [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [SymmetricCategory C]
  [RigidCategory C] [IsPreTannakian k C]

/-- Canonical `k`-algebra isomorphism `k ≃ₐ[k] End (𝟙_ C)` in a pre-Tannakian category `C` over
`k`. -/
noncomputable def unitEndAlgEquiv : k ≃ₐ[k] End (𝟙_ C) :=
  AlgEquiv.ofBijective (Algebra.ofId k (End (𝟙_ C))) bijective_algebraMap_end_unit

/-- Unfolding formula for `unitEndAlgEquiv`. -/
theorem unitEndAlgEquiv_def :
    unitEndAlgEquiv k C =
      AlgEquiv.ofBijective (Algebra.ofId k (End (𝟙_ C))) bijective_algebraMap_end_unit :=
  (rfl)

@[simp, grind =]
theorem unitEndAlgEquiv_apply (c : k) :
    unitEndAlgEquiv k C c = c • (1 : End (𝟙_ C)) :=
  Algebra.algebraMap_eq_smul_one c

theorem unitEndAlgEquiv_apply_asHom (c : k) :
    (unitEndAlgEquiv k C c).asHom = c • 𝟙 (𝟙_ C) := by
  simp

@[grind =]
theorem unitEndAlgEquiv_symm_of_id :
    (unitEndAlgEquiv k C).symm (End.of (𝟙 (𝟙_ C))) = 1 :=
  map_one (unitEndAlgEquiv k C).symm

@[grind =]
theorem unitEndAlgEquiv_symm_of_smul_id (c : k) :
    (unitEndAlgEquiv k C).symm (End.of (c • 𝟙 (𝟙_ C))) = c := by
  have h : End.of (c • 𝟙 (𝟙_ C)) = unitEndAlgEquiv k C c := by
    ext
    simp
  rw [h, AlgEquiv.symm_apply_apply]

/-- The scalar categorical dimension `scalarDim k C X : k` of an object `X` in a pre-Tannakian
category `C` over `k`, obtained from `TauCeti.quantumDim X` (for the canonical Drinfeld spherical
structure) via `unitEndAlgEquiv`. -/
noncomputable def scalarDim (X : C) : k :=
  (unitEndAlgEquiv k C).symm (End.of (TauCeti.quantumDim X))

/-- Unfolding formula for `scalarDim`. -/
theorem scalarDim_def (X : C) :
    scalarDim k C X = (unitEndAlgEquiv k C).symm (End.of (TauCeti.quantumDim X)) :=
  (rfl)

/-- In a pre-Tannakian category `C` over `k`, `TauCeti.quantumDim X` equals
`scalarDim k C X • 𝟙 (𝟙_ C)`. -/
theorem quantumDim_eq_scalarDim_smul (X : C) :
    TauCeti.quantumDim X = scalarDim k C X • 𝟙 (𝟙_ C) := by
  have h := congrArg End.asHom
    ((unitEndAlgEquiv k C).apply_symm_apply (End.of (TauCeti.quantumDim X)))
  rw [unitEndAlgEquiv_apply_asHom] at h
  exact h.symm

@[simp, grind =]
theorem scalarDim_unit : scalarDim k C (𝟙_ C) = 1 := by
  rw [scalarDim_def, TauCeti.quantumDim_unit, unitEndAlgEquiv_symm_of_id]

@[simp, grind =]
theorem scalarDim_zero : scalarDim k C (0 : C) = 0 := by
  rw [scalarDim_def, TauCeti.quantumDim_zero]
  exact map_zero (unitEndAlgEquiv k C).symm

/-- Isomorphic objects in a pre-Tannakian category have the same scalar dimension. -/
theorem scalarDim_eq_of_iso {X Y : C} (e : X ≅ Y) :
    scalarDim k C X = scalarDim k C Y := by
  rw [scalarDim_def, scalarDim_def, TauCeti.quantumDim_congr e]

@[simp, grind =]
theorem scalarDim_rightDual (X : C) : scalarDim k C Xᘁ = scalarDim k C X := by
  rw [scalarDim_def, scalarDim_def, TauCeti.quantumDim_rightDual]

@[simp, grind =]
theorem scalarDim_tensor (X Y : C) :
    scalarDim k C (X ⊗ Y) = scalarDim k C X * scalarDim k C Y := by
  have hmul : End.of (TauCeti.quantumDim (X ⊗ Y)) =
      End.of (TauCeti.quantumDim Y) * End.of (TauCeti.quantumDim X) := by
    ext
    simp [TauCeti.quantumDim_tensor]
  rw [scalarDim_def, hmul, map_mul, mul_comm, ← scalarDim_def, ← scalarDim_def]

@[simp, grind =]
theorem scalarDim_biprod (X Y : C) :
    scalarDim k C (X ⊞ Y) = scalarDim k C X + scalarDim k C Y := by
  have hadd : End.of (TauCeti.quantumDim (X ⊞ Y)) =
      End.of (TauCeti.quantumDim X) + End.of (TauCeti.quantumDim Y) := by
    ext
    simp [TauCeti.quantumDim_biprod]
  rw [scalarDim_def, hadd, map_add, ← scalarDim_def, ← scalarDim_def]

/-- **Additivity of scalar categorical dimension across short exact sequences**: in any
pre-Tannakian category `C` over `k`, `scalarDim k C S.X₂ = scalarDim k C S.X₁ + scalarDim k C S.X₃`
for every short exact sequence `S : ShortComplex C`. -/
theorem scalarDim_shortExact {S : ShortComplex C} (hS : S.ShortExact) :
    scalarDim k C S.X₂ = scalarDim k C S.X₁ + scalarDim k C S.X₃ := by
  have hadd : End.of (TauCeti.quantumDim S.X₂) =
      End.of (TauCeti.quantumDim S.X₁) + End.of (TauCeti.quantumDim S.X₃) := by
    ext
    simp [CategoryTheory.quantumDim_shortExact hS]
  rw [scalarDim_def, hadd, map_add, ← scalarDim_def, ← scalarDim_def]

/-- Any `k`-linear braided strong monoidal functor `F : C ⥤ D` between pre-Tannakian categories
over `k` preserves `scalarDim`. -/
@[simp, grind =]
theorem map_scalarDim {D : Type*} [Category* D] [Abelian D] [Linear k D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MonoidalLinear k D] [SymmetricCategory D] [RigidCategory D]
    [IsPreTannakian k D] (F : C ⥤ D) [F.Linear k] [F.Braided] (X : C) :
    scalarDim k D (F.obj X) = scalarDim k C X := by
  rw [scalarDim_def,
    map_quantumDim_eq_smul F (quantumDim_eq_scalarDim_smul k C X),
    unitEndAlgEquiv_symm_of_smul_id]

end IsPreTannakian

/-! ### 3. Fiber Functors, Neutral Tannakian Categories, and Scalar Restriction -/

/-- A *fiber functor* on an abelian `k`-linear symmetric monoidal category `C` over a field `k` is
an exact, faithful, `k`-linear braided strong monoidal functor `C ⥤ FGModuleCat k`. -/
structure FiberFunctor (k : Type u) [Field k] (C : Type v) [Category* C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [SymmetricCategory C] where
  /-- Underlying functor into finite-dimensional `k`-vector spaces `FGModuleCat k`. -/
  functor : C ⥤ FGModuleCat.{u} k
  /-- Faithfulness of the fiber functor. -/
  [faithful : functor.Faithful]
  /-- `k`-linearity of the fiber functor on morphism spaces. -/
  [linear : functor.Linear k]
  /-- Braided (hence symmetric) strong monoidal structure on the fiber functor. -/
  [braided : functor.Braided]
  /-- Left exactness (preservation of finite limits) of the fiber functor. -/
  [preservesFiniteLimits : PreservesFiniteLimits functor]
  /-- Right exactness (preservation of finite colimits) of the fiber functor. -/
  [preservesFiniteColimits : PreservesFiniteColimits functor]

attribute [instance] FiberFunctor.faithful FiberFunctor.linear FiberFunctor.braided
  FiberFunctor.preservesFiniteLimits FiberFunctor.preservesFiniteColimits

/-- Every fiber functor is automatically additive because it preserves binary products out of an
abelian category. -/
instance FiberFunctor.instAdditive {k : Type u} [Field k] {C : Type v} [Category* C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [SymmetricCategory C] (ω : FiberFunctor k C) : ω.functor.Additive :=
  Functor.additive_of_preserves_binary_products ω.functor

/-- A category `C` is *(neutral) Tannakian* over a field `k` if it is pre-Tannakian over `k` and
admits a fiber functor `FiberFunctor k C` into `FGModuleCat k`. -/
def IsTannakian (k : Type u) [Field k] (C : Type v) [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [SymmetricCategory C]
    [RigidCategory C] : Prop :=
  IsPreTannakian k C ∧ Nonempty (FiberFunctor k C)

@[simp, grind =]
theorem isTannakian_iff (k : Type u) [Field k] (C : Type v) [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [SymmetricCategory C]
    [RigidCategory C] :
    IsTannakian k C ↔ IsPreTannakian k C ∧ Nonempty (FiberFunctor k C) :=
  Iff.rfl

/-- Every Tannakian category over `k` is pre-Tannakian over `k`. -/
theorem IsTannakian.isPreTannakian {k : Type u} [Field k] {C : Type v} [Category* C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [SymmetricCategory C] [RigidCategory C] (h : IsTannakian k C) :
    IsPreTannakian k C :=
  h.1

/-- If `C` is not pre-Tannakian over `k`, then `C` is not Tannakian over `k`. -/
theorem not_isTannakian_of_not_isPreTannakian {k : Type u} [Field k] {C : Type v} [Category* C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [SymmetricCategory C] [RigidCategory C] (h : ¬ IsPreTannakian k C) :
    ¬ IsTannakian k C :=
  fun hT ↦ h hT.1

/-- If `C` contains a non-Noetherian object, then `C` is not Tannakian over `k`. -/
theorem not_isTannakian_of_not_isNoetherianObject {k : Type u} [Field k] {C : Type v}
    [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [SymmetricCategory C] [RigidCategory C] {X : C}
    (hX : ¬ IsNoetherianObject X) : ¬ IsTannakian k C :=
  not_isTannakian_of_not_isPreTannakian (not_isPreTannakian_of_not_isNoetherianObject hX)

/-- If `C` contains a non-Artinian object, then `C` is not Tannakian over `k`. -/
theorem not_isTannakian_of_not_isArtinianObject {k : Type u} [Field k] {C : Type v}
    [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [SymmetricCategory C] [RigidCategory C] {X : C}
    (hX : ¬ IsArtinianObject X) : ¬ IsTannakian k C :=
  not_isTannakian_of_not_isPreTannakian (not_isPreTannakian_of_not_isArtinianObject hX)

/-- Restrict the `K`-linear structure on a preadditive category `C` along a semiring homomorphism
`φ : k →+* K`. -/
@[instance_reducible]
def Linear.restrictScalars {k K : Type*} [Semiring k] [Semiring K] (φ : k →+* K)
    (C : Type*) [Category* C] [Preadditive C] [Linear K C] : Linear k C where
  homModule X Y := Module.compHom (X ⟶ Y) φ
  smul_comp X Y Z r f g := Linear.smul_comp X Y Z (φ r) f g
  comp_smul X Y Z f r g := Linear.comp_smul X Y Z f (φ r) g

/-- Scalar restriction of a `MonoidalLinear K C` structure along `φ : k →+* K`. -/
theorem MonoidalLinear.restrictScalars {k K : Type*} [Semiring k] [Semiring K] (φ : k →+* K)
    (C : Type*) [Category* C] [Preadditive C] [Linear K C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear K C] :
    @MonoidalLinear k _ C _ _ (Linear.restrictScalars φ C) _ _ :=
  @MonoidalLinear.mk k _ C _ _ (Linear.restrictScalars φ C) _ _
    (fun W {_ _} r f ↦ MonoidalLinear.whiskerLeft_smul W (φ r) f)
    (fun r {_ _} f W ↦ MonoidalLinear.smul_whiskerRight (φ r) f W)

/-! ### 4. Automatic Faithfulness and Characteristic-Zero Obstruction to Abelianness -/

section ZeroObstruction

/-- **Automatic faithfulness of exact monoidal functors**: over a field `k`, if `C` is a `k`-linear
rigid monoidal abelian category with additive tensor product and
`Function.Bijective (algebraMap k (End (𝟙_ C)))`, and `D` is an abelian monoidal category with
`¬ IsZero (𝟙_ D)`, then every exact (`PreservesFiniteLimits` and `PreservesFiniteColimits`) strong
monoidal functor `F : C ⥤ D` is faithful. -/
theorem faithful_of_exact_monoidal {k : Type*} [Field k]
    {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [RigidCategory C]
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C))))
    {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] (hD : ¬ IsZero (𝟙_ D))
    (F : C ⥤ D) [F.Monoidal] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    F.Faithful := by
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  have : Simple (𝟙_ C) := simple_tensorUnit_of_bijective_algebraMap hbij
  suffices hzero : ∀ {X Y : C} (f : X ⟶ Y), F.map f = 0 → f = 0 by
    exact ⟨fun {X Y} f g hfg ↦
      sub_eq_zero.mp (hzero (f - g) (by rw [F.map_sub, hfg, sub_self]))⟩
  intro X Y f hf
  let I : C := Abelian.image f
  let p : X ⟶ I := Abelian.factorThruImage f
  let m : I ⟶ Y := Abelian.image.ι f
  have hpm : F.map p ≫ F.map m = 0 := by
    rw [← F.map_comp, Abelian.image.fac, hf]
  have hFp : F.map p = 0 := (cancel_mono (F.map m)).mp (by simpa using hpm)
  have hFI : IsZero (F.obj I) := by
    rw [IsZero.iff_id_eq_zero]
    exact (cancel_epi (F.map p)).mp (by simp [hFp])
  have hI : IsZero I := by
    by_contra hI_ne
    have hη_ne : η_ I Iᘁ ≠ 0 := TauCeti.coevaluation_ne_zero hI_ne
    have : Mono (η_ I Iᘁ) := mono_of_ne_zero_from_simple hη_ne
    have hmono_Fη : Mono (F.map (η_ I Iᘁ)) := inferInstance
    let _ : ExactPairing (F.obj Iᘁ) (F.obj ((Iᘁ : C)ᘁ : C)) :=
      F.mapExactPairing (Iᘁ) ((Iᘁ : C)ᘁ : C)
    have hFII_zero : IsZero (F.obj I ⊗ F.obj Iᘁ) := by
      rw [IsZero.iff_id_eq_zero]
      apply (tensorRightHomEquiv (F.obj I) (F.obj Iᘁ) (F.obj ((Iᘁ : C)ᘁ : C))
        (F.obj I ⊗ F.obj Iᘁ)).injective
      exact hFI.eq_of_src _ _
    have hF_tensor_zero : IsZero (F.obj (I ⊗ Iᘁ)) :=
      hFII_zero.of_iso (Functor.Monoidal.μIso F I Iᘁ).symm
    have hFunit_zero : IsZero (F.obj (𝟙_ C)) := by
      rw [IsZero.iff_id_eq_zero]
      apply (cancel_mono (F.map (η_ I Iᘁ))).mp
      exact hF_tensor_zero.eq_of_tgt _ _
    exact hD (hFunit_zero.of_iso (Functor.Monoidal.εIso F))
  rw [← Abelian.image.fac f]
  change p ≫ m = 0
  rw [hI.eq_of_src m 0, comp_zero]

/-- In `FGModuleCat k` over a field `k`, the monoidal unit is nonzero. -/
private theorem not_isZero_tensorUnit_fgModuleCat (k : Type u) [Field k] :
    ¬ IsZero (𝟙_ (FGModuleCat.{u} k)) := by
  intro h0
  have hid := congrArg (fun g : 𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k) ↦
    g.hom.hom (1 : k)) ((IsZero.iff_id_eq_zero _).mp h0)
  exact one_ne_zero hid

/-- Build a `FiberFunctor k C` from an exact `k`-linear braided strong monoidal functor
`F : C ⥤ FGModuleCat k` when `C` is rigid and `algebraMap k (End (𝟙_ C))` is bijective; faithfulness
is supplied automatically by `faithful_of_exact_monoidal`. -/
def FiberFunctor.ofExact {k : Type u} [Field k] {C : Type v} [Category* C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [SymmetricCategory C] [RigidCategory C]
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (F : C ⥤ FGModuleCat.{u} k) [F.Linear k] [F.Braided]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] : FiberFunctor k C :=
  have := faithful_of_exact_monoidal hbij (not_isZero_tensorUnit_fgModuleCat k) F
  { functor := F }

/-- Build a `FiberFunctor k C` on a pre-Tannakian category `C` from any exact `k`-linear braided
strong monoidal functor `F : C ⥤ FGModuleCat k`. -/
def FiberFunctor.ofPreTannakian {k : Type u} [Field k] {C : Type v} [Category* C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [SymmetricCategory C] [RigidCategory C] [IsPreTannakian k C]
    (F : C ⥤ FGModuleCat.{u} k) [F.Linear k] [F.Braided]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] : FiberFunctor k C :=
  FiberFunctor.ofExact (IsPreTannakian.bijective_algebraMap_end_unit (k := k) (C := C)) F

/-- Any `Preadditive C` structure coincides with `instAb.toPreadditive` whenever `Abelian C`
exists, by uniqueness of preadditive structure from binary biproducts. -/
private theorem preadditive_eq_of_abelian {C : Type*} [Category* C] (p : Preadditive C)
    (instAb : Abelian C) : p = instAb.toPreadditive := by
  let _ : Abelian C := instAb
  have : HasBinaryBiproducts C := HasBinaryBiproducts.of_hasBinaryProducts
  exact subsingleton_preadditive_of_hasBinaryBiproducts.allEq p instAb.toPreadditive

/-- **Deligne's characteristic-zero obstruction to abelianness**: over a characteristic-zero field
`k`, if `C` is a `k`-linear symmetric rigid monoidal category with `k`-bilinear tensor product and
bijective `algebraMap k (End (𝟙_ C))`, and `F : C ⥤ FGModuleCat k` is a `k`-linear braided strong
monoidal functor sending some nonzero object `X : C` (`¬ IsZero X`) to a zero object
(`IsZero (F.obj X)`), then `C` admits no abelian category structure (`¬ Nonempty (Abelian C)`). -/
theorem not_nonempty_abelian_of_map_isZero {k : Type u} [Field k] [CharZero k]
    {C : Type*} [Category* C] [instPre : Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [SymmetricCategory C] [RigidCategory C]
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (F : C ⥤ FGModuleCat.{u} k) [F.Linear k] [F.Braided]
    (hX : ∃ X : C, ¬ IsZero X ∧ IsZero (F.obj X)) :
    ¬ Nonempty (Abelian C) := by
  rintro ⟨instAb⟩
  have hp : instPre = instAb.toPreadditive := preadditive_eq_of_abelian instPre instAb
  subst hp
  let _ : Abelian C := instAb
  have : Simple (𝟙_ C) := simple_tensorUnit_of_bijective_algebraMap hbij
  obtain ⟨X, hX0, hFX0⟩ := hX
  -- Right evaluation `ε_ X Xᘁ : Xᘁ ⊗ X ⟶ 𝟙_ C` is nonzero by the zigzag identity, hence epi.
  have hε_ne : ε_ X Xᘁ ≠ 0 := by
    intro h0
    have hz := ExactPairing.evaluation_coevaluation X Xᘁ
    rw [h0, MonoidalPreadditive.whiskerLeft_zero, comp_zero, comp_zero] at hz
    exact hX0 ((IsZero.iff_id_eq_zero X).mpr
      (by simpa using (λ_ X).inv ≫= hz.symm =≫ (ρ_ X).hom))
  have : Epi (ε_ X Xᘁ) := epi_of_ne_zero_to_simple hε_ne
  let K : C := kernel (ε_ X Xᘁ)
  let S : ShortComplex C :=
    ShortComplex.mk (kernel.ι (ε_ X Xᘁ)) (ε_ X Xᘁ) (kernel.condition (ε_ X Xᘁ))
  have hS : S.ShortExact := { exact := ShortComplex.exact_kernel (ε_ X Xᘁ) }
  -- Every object `Z : C` has `quantumDim Z = (finrank k (F.obj Z) : k) • 𝟙 (𝟙_ C)`.
  have hdim : ∀ Z : C, TauCeti.quantumDim Z = (Module.finrank k (F.obj Z) : k) • 𝟙 (𝟙_ C) := by
    intro Z
    obtain ⟨c, hc⟩ := hbij.surjective (End.of (TauCeti.quantumDim Z))
    have hc_hom : TauCeti.quantumDim Z = c • 𝟙 (𝟙_ C) := by
      have h := congrArg End.asHom hc.symm
      simpa [Algebra.algebraMap_eq_smul_one] using h
    have hFZ : TauCeti.quantumDim (F.obj Z) = c • 𝟙 (𝟙_ (FGModuleCat.{u} k)) :=
      map_quantumDim_eq_smul F hc_hom
    rw [FGModuleCat.quantumDim_eq_smul] at hFZ
    have hceq : (Module.finrank k (F.obj Z) : k) = c := by
      have h1 := congrArg (fun g : 𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k) ↦
        g.hom.hom (1 : k)) hFZ
      simpa [ObjectProperty.tensorUnit_obj] using h1
    rw [hceq, hc_hom]
  -- `F.obj (Xᘁ ⊗ X)` is zero, hence of `finrank` zero.
  have hFXX_zero : IsZero (F.obj (Xᘁ ⊗ X)) :=
    (((tensorLeft (F.obj Xᘁ)).map_isZero hFX0).of_iso (Functor.Monoidal.μIso F Xᘁ X).symm)
  have hsub_FXX : Subsingleton (F.obj (Xᘁ ⊗ X)) := by
    refine ⟨fun a b ↦ ?_⟩
    have hid := congrArg (fun g : F.obj (Xᘁ ⊗ X) ⟶ F.obj (Xᘁ ⊗ X) ↦ g.hom.hom (a - b))
      ((IsZero.iff_id_eq_zero _).mp hFXX_zero)
    exact sub_eq_zero.mp hid
  have hfin_XX : Module.finrank k (F.obj (Xᘁ ⊗ X)) = 0 := Module.finrank_zero_of_subsingleton
  -- Exact additivity of `quantumDim` on `0 ⟶ K ⟶ Xᘁ ⊗ X ⟶ 𝟙_ C ⟶ 0` contradicts `CharZero k`.
  have hadd := CategoryTheory.quantumDim_shortExact hS
  change TauCeti.quantumDim (Xᘁ ⊗ X) = TauCeti.quantumDim K + TauCeti.quantumDim (𝟙_ C) at hadd
  rw [hdim (Xᘁ ⊗ X), hfin_XX, Nat.cast_zero, zero_smul, hdim K, TauCeti.quantumDim_unit] at hadd
  have hsmul : ((Module.finrank k (F.obj K) + 1 : ℕ) : k) • (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) =
      (0 : k) • (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) := by
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, zero_smul, ← hadd]
  have hcast : ((Module.finrank k (F.obj K) : k) + 1) = 0 := by
    have h0 : ((Module.finrank k (F.obj K) + 1 : ℕ) : k) = 0 :=
      hbij.injective <| by
        ext
        simpa [Algebra.algebraMap_eq_smul_one] using hsmul
    simpa [Nat.cast_add, Nat.cast_one] using h0
  exact Nat.cast_add_one_ne_zero (Module.finrank k (F.obj K)) hcast

end ZeroObstruction

end CategoryTheory

/-! ### 5. Canonical Tannakian Categories and Separation Witnesses -/

namespace FGModuleCat

section PreTannakian

variable (k : Type u) [Field k]

/-- Every finite-dimensional `k`-vector space in `FGModuleCat k` is Artinian. -/
instance instIsArtinianObject (V : FGModuleCat.{u} k) : IsArtinianObject V := by
  let W : ModuleCat.{u} k := (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).obj V
  have _ : Module.Finite k W := V.property
  have _ : IsArtinianObject W :=
    (isArtinianObject_iff_not_strictAnti W).mpr fun _ hf ↦
      not_strictAnti_of_wellFoundedLT _
        ((ModuleCat.subobjectModule W).strictMono.comp_strictAnti hf)
  exact isArtinianObject_of_faithful_of_preservesFiniteLimits
    (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)) V

/-- Every finite-dimensional `k`-vector space in `FGModuleCat k` is Noetherian. -/
instance instIsNoetherianObject (V : FGModuleCat.{u} k) : IsNoetherianObject V := by
  let W : ModuleCat.{u} k := (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).obj V
  have _ : Module.Finite k W := V.property
  have _ : IsNoetherianObject W :=
    (isNoetherianObject_iff_not_strictMono W).mpr fun _ hf ↦
      not_strictMono_of_wellFoundedGT _
        ((ModuleCat.subobjectModule W).strictMono.comp hf)
  exact isNoetherianObject_of_faithful_of_preservesFiniteLimits
    (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)) V

/-- In `FGModuleCat k` over a field `k`, `algebraMap k (End (𝟙_ (FGModuleCat k)))` is bijective. -/
theorem bijective_algebraMap_end_unit :
    Function.Bijective (algebraMap k (End (𝟙_ (FGModuleCat.{u} k)))) := by
  refine ⟨fun a b hab ↦ ?_, fun f ↦ ⟨f.asHom.hom.hom (1 : k), ?_⟩⟩
  · have h := congrArg (fun g : End (𝟙_ (FGModuleCat.{u} k)) ↦ g.asHom.hom.hom (1 : k)) hab
    simpa [Algebra.algebraMap_eq_smul_one, ObjectProperty.tensorUnit_obj] using h
  · apply End.ext
    apply FGModuleCat.hom_ext
    ext1
    change (f.asHom.hom.hom (1 : k) • (𝟙 (𝟙_ (FGModuleCat.{u} k)))).hom.hom (1 : k) =
      f.asHom.hom.hom (1 : k)
    simp [ObjectProperty.tensorUnit_obj]

/-- `FGModuleCat k` is a pre-Tannakian category over any field `k`. -/
instance instIsPreTannakian : IsPreTannakian k (FGModuleCat.{u} k) where
  bijective_algebraMap_end_unit := bijective_algebraMap_end_unit k
  isArtinian := instIsArtinianObject k
  isNoetherian := instIsNoetherianObject k

/-- Identity fiber functor `𝟭 (FGModuleCat k)` on `FGModuleCat k`. -/
def idFiberFunctor : FiberFunctor k (FGModuleCat.{u} k) where
  functor := 𝟭 (FGModuleCat.{u} k)

@[simp, grind =]
theorem idFiberFunctor_functor : (idFiberFunctor k).functor = 𝟭 (FGModuleCat.{u} k) :=
  (rfl)

/-- `FGModuleCat k` is a neutral Tannakian category over any field `k`. -/
theorem isTannakian : IsTannakian k (FGModuleCat.{u} k) :=
  ⟨inferInstance, ⟨idFiberFunctor k⟩⟩

variable {k} in
/-- In `FGModuleCat k`, `IsPreTannakian.scalarDim` agrees with vector-space dimension
`Module.finrank`. -/
@[simp, grind =]
theorem scalarDim_eq_finrank (V : FGModuleCat.{u} k) :
    IsPreTannakian.scalarDim k (FGModuleCat.{u} k) V = (Module.finrank k V : k) := by
  rw [IsPreTannakian.scalarDim_def, FGModuleCat.quantumDim_eq_smul,
    IsPreTannakian.unitEndAlgEquiv_symm_of_smul_id]

end PreTannakian

section NegativeWitnesses

/-- Along a non-surjective field homomorphism `φ : k →+* K`, `FGModuleCat K` with scalars
restricted to `k` is not pre-Tannakian over `k` because `End (𝟙_ (FGModuleCat K)) ≅ K` strictly
exceeds `k`. -/
theorem not_isPreTannakian_of_not_surjective {k : Type*} [Field k] {K : Type u} [Field K]
    (φ : k →+* K) (hφ : ¬ Function.Surjective φ) :
    ¬ @IsPreTannakian k _ (FGModuleCat.{u} K) _ _
        (Linear.restrictScalars φ (FGModuleCat.{u} K)) _ _
        (MonoidalLinear.restrictScalars φ (FGModuleCat.{u} K)) _ _ := by
  let _ : Linear k (FGModuleCat.{u} K) := Linear.restrictScalars φ (FGModuleCat.{u} K)
  have _ : MonoidalLinear k (FGModuleCat.{u} K) :=
    MonoidalLinear.restrictScalars φ (FGModuleCat.{u} K)
  apply not_isPreTannakian_of_not_bijective
  intro hbij
  refine hφ fun x ↦ ?_
  let e : End (𝟙_ (FGModuleCat.{u} K)) := End.of (x • 𝟙 (𝟙_ (FGModuleCat.{u} K)))
  obtain ⟨c, hc⟩ := hbij.surjective e
  refine ⟨c, ?_⟩
  have h1 := congrArg (fun g : End (𝟙_ (FGModuleCat.{u} K)) ↦ g.asHom.hom.hom (1 : K)) hc
  change (φ c • (𝟙 (𝟙_ (FGModuleCat.{u} K)))).hom.hom (1 : K) =
    (x • (𝟙 (𝟙_ (FGModuleCat.{u} K)))).hom.hom (1 : K) at h1
  simpa [ObjectProperty.tensorUnit_obj] using h1

/-- Along a non-surjective field homomorphism `φ : k →+* K`, `FGModuleCat K` with scalars
restricted to `k` is not Tannakian over `k`. -/
theorem not_isTannakian_of_not_surjective {k : Type u} [Field k] {K : Type u} [Field K]
    (φ : k →+* K) (hφ : ¬ Function.Surjective φ) :
    ¬ @IsTannakian k _ (FGModuleCat.{u} K) _ _
        (Linear.restrictScalars φ (FGModuleCat.{u} K)) _ _
        (MonoidalLinear.restrictScalars φ (FGModuleCat.{u} K)) _ _ :=
  fun hT ↦ not_isPreTannakian_of_not_surjective φ hφ hT.1

/-- Concrete negative witness: `FGModuleCat ℂ` viewed as an `ℝ`-linear symmetric rigid abelian
category is not pre-Tannakian over `ℝ`. -/
theorem not_isPreTannakian_complex_over_real :
    ¬ @IsPreTannakian ℝ _ (FGModuleCat.{0} ℂ) _ _
        (Linear.restrictScalars Complex.ofRealHom (FGModuleCat.{0} ℂ)) _ _
        (MonoidalLinear.restrictScalars Complex.ofRealHom (FGModuleCat.{0} ℂ)) _ _ := by
  refine not_isPreTannakian_of_not_surjective Complex.ofRealHom ?_
  intro hsurj
  obtain ⟨r, hr⟩ := hsurj Complex.I
  have him := congrArg Complex.im hr
  simp at him

/-- Concrete negative witness: `FGModuleCat ℂ` viewed as an `ℝ`-linear symmetric rigid abelian
category is not Tannakian over `ℝ`. -/
theorem not_isTannakian_complex_over_real :
    ¬ @IsTannakian ℝ _ (FGModuleCat.{0} ℂ) _ _
        (Linear.restrictScalars Complex.ofRealHom (FGModuleCat.{0} ℂ)) _ _
        (MonoidalLinear.restrictScalars Complex.ofRealHom (FGModuleCat.{0} ℂ)) _ _ :=
  fun hT ↦ not_isPreTannakian_complex_over_real hT.1

end NegativeWitnesses

end FGModuleCat

namespace FDRep

section Monoid

variable (k : Type u) [Field k] (G : Type v) [Monoid G]

/-- Every finite-dimensional representation `V : FDRep k G` of a monoid `G` over a field `k` is
Artinian, descended from `FGModuleCat k` along the faithful exact forgetful functor. -/
instance instIsArtinianObject (V : FDRep k G) : IsArtinianObject V :=
  isArtinianObject_of_faithful_of_preservesFiniteLimits
    (Action.forget (FGModuleCat.{u} k) G) V

/-- Every finite-dimensional representation `V : FDRep k G` of a monoid `G` over a field `k` is
Noetherian, descended from `FGModuleCat k` along the faithful exact forgetful functor. -/
instance instIsNoetherianObject (V : FDRep k G) : IsNoetherianObject V :=
  isNoetherianObject_of_faithful_of_preservesFiniteLimits
    (Action.forget (FGModuleCat.{u} k) G) V

/-- In `FDRep k G` over a field `k`, `algebraMap k (End (𝟙_ (FDRep k G)))` is bijective. -/
theorem bijective_algebraMap_end_unit :
    Function.Bijective (algebraMap k (End (𝟙_ (FDRep k G)))) := by
  refine ⟨fun a b hab ↦ ?_, fun f ↦ ?_⟩
  · apply (FGModuleCat.bijective_algebraMap_end_unit k).injective
    apply End.ext
    exact congrArg Action.Hom.hom (congrArg End.asHom hab)
  · obtain ⟨c, hc⟩ := (FGModuleCat.bijective_algebraMap_end_unit k).surjective
      (End.of f.asHom.hom)
    refine ⟨c, ?_⟩
    apply End.ext
    apply Action.Hom.ext
    exact congrArg End.asHom hc

/-- Canonical forgetful fiber functor `FDRep k G ⥤ FGModuleCat k`. -/
noncomputable def forgetFiberFunctor : FiberFunctor k (FDRep k G) where
  functor := Action.forget (FGModuleCat.{u} k) G

@[simp, grind =]
theorem forgetFiberFunctor_functor :
    (forgetFiberFunctor k G).functor = Action.forget (FGModuleCat.{u} k) G :=
  (rfl)

end Monoid

section Group

variable (k : Type u) [Field k] (G : Type v) [Group G]

/-- For any group `G` and field `k`, `FDRep k G` is a pre-Tannakian category over `k`. -/
instance instIsPreTannakian : IsPreTannakian k (FDRep k G) where
  bijective_algebraMap_end_unit := bijective_algebraMap_end_unit k G
  isArtinian := instIsArtinianObject k G
  isNoetherian := instIsNoetherianObject k G

/-- For any group `G` and field `k`, `FDRep k G` is a neutral Tannakian category over `k`. -/
theorem isTannakian : IsTannakian k (FDRep k G) :=
  ⟨inferInstance, ⟨forgetFiberFunctor k G⟩⟩

variable {k G} in
/-- In `FDRep k G`, `IsPreTannakian.scalarDim` agrees with underlying vector-space dimension
`Module.finrank`. -/
@[simp, grind =]
theorem scalarDim_eq_finrank (V : FDRep k G) :
    IsPreTannakian.scalarDim k (FDRep k G) V = (Module.finrank k V : k) := by
  rw [IsPreTannakian.scalarDim_def, FDRep.quantumDim_eq_smul,
    IsPreTannakian.unitEndAlgEquiv_symm_of_smul_id]

end Group

end FDRep

namespace TauCeti.FGComoduleCat

section MonoidalLinearBialgebra

variable {R : Type u} [CommRing R] {C : Type v} [Ring C] [Bialgebra R C]

/-- Finitely generated right comodules over an `R`-bialgebra have an additive tensor product in
each variable (`MonoidalPreadditive`). -/
instance instMonoidalPreadditive : MonoidalPreadditive (FGComoduleCat.{u, v, u} R C) where
  whiskerLeft_zero {X Y Z} := by
    apply InducedCategory.hom_ext
    apply Comodule.Hom.toLinearMap_injective
    exact TensorProduct.ext' fun _ _ ↦ by simp [MonoidalCategoryStruct.whiskerLeft]
  zero_whiskerRight {X Y Z} := by
    apply InducedCategory.hom_ext
    apply Comodule.Hom.toLinearMap_injective
    exact TensorProduct.ext' fun _ _ ↦ by simp [MonoidalCategoryStruct.whiskerRight]
  whiskerLeft_add {X Y Z} f g := by
    apply InducedCategory.hom_ext
    apply Comodule.Hom.toLinearMap_injective
    refine TensorProduct.ext' fun x y ↦ ?_
    change x ⊗ₜ[R] (f y + g y) = x ⊗ₜ[R] f y + x ⊗ₜ[R] g y
    exact TensorProduct.tmul_add x (f y) (g y)
  add_whiskerRight {X Y Z} f g := by
    apply InducedCategory.hom_ext
    apply Comodule.Hom.toLinearMap_injective
    refine TensorProduct.ext' fun y x ↦ ?_
    change (f y + g y) ⊗ₜ[R] x = f y ⊗ₜ[R] x + g y ⊗ₜ[R] x
    exact TensorProduct.add_tmul (f y) (g y) x

/-- Finitely generated right comodules over an `R`-bialgebra have an `R`-bilinear tensor product
(`MonoidalLinear R`). -/
instance instMonoidalLinear : MonoidalLinear R (FGComoduleCat.{u, v, u} R C) where
  whiskerLeft_smul X {Y Z} r f := by
    apply InducedCategory.hom_ext
    apply Comodule.Hom.toLinearMap_injective
    refine TensorProduct.ext' fun x y ↦ ?_
    change x ⊗ₜ[R] (r • f y) = r • (x ⊗ₜ[R] f y)
    exact TensorProduct.tmul_smul r x (f y)
  smul_whiskerRight r {Y Z} f X := by
    apply InducedCategory.hom_ext
    apply Comodule.Hom.toLinearMap_injective
    refine TensorProduct.ext' fun y x ↦ ?_
    change (r • f y) ⊗ₜ[R] x = r • (f y ⊗ₜ[R] x)
    exact TensorProduct.smul_tmul' r (f y) x

end MonoidalLinearBialgebra

section ForgetToFGModuleCat

variable (R : Type u) [CommRing R] (C : Type v) [AddCommGroup C] [Module R C] [Coalgebra R C]

/-- Canonical forgetful functor `FGComoduleCat R C ⥤ FGModuleCat R` sending a finitely generated
right `C`-comodule to its underlying finitely generated `R`-module. -/
@[expose] def forgetToFGModuleCat :
    FGComoduleCat.{u, v, z} R C ⥤ FGModuleCat.{z} R where
  obj M := FGModuleCat.of R M
  map f := FGModuleCat.ofHom f.hom.toLinearMap

@[simp, grind =]
theorem forgetToFGModuleCat_obj (M : FGComoduleCat.{u, v, z} R C) :
    (forgetToFGModuleCat R C).obj M = FGModuleCat.of R M :=
  (rfl)

@[simp, grind =]
theorem forgetToFGModuleCat_map {M N : FGComoduleCat.{u, v, z} R C} (f : M ⟶ N) :
    (forgetToFGModuleCat R C).map f = FGModuleCat.ofHom f.hom.toLinearMap :=
  (rfl)

/-- `forgetToFGModuleCat R C` commutes strictly with `forget₂` to `ModuleCat R`. -/
theorem forgetToFGModuleCat_comp_forget₂ :
    forgetToFGModuleCat.{u, v, z} R C ⋙ forget₂ (FGModuleCat.{z} R) (ModuleCat.{z} R) =
      forget₂ (FGComoduleCat.{u, v, z} R C) (ModuleCat.{z} R) :=
  (rfl)

instance instFaithfulForgetToFGModuleCat : (forgetToFGModuleCat.{u, v, z} R C).Faithful where
  map_injective h := InducedCategory.hom_ext <|
    Comodule.Hom.toLinearMap_injective (congrArg (fun g ↦ g.hom.hom) h)

instance instAdditiveForgetToFGModuleCat : (forgetToFGModuleCat.{u, v, z} R C).Additive where
  map_add := by intros; rfl

instance instLinearForgetToFGModuleCat : (forgetToFGModuleCat.{u, v, z} R C).Linear R where
  map_smul := by intros; rfl

/-- Over a commutative ring `R` and `R`-coalgebra `C`, `forgetToFGModuleCat R C`
preserves all finite colimits. -/
noncomputable instance instPreservesFiniteColimitsForgetToFGModuleCat :
    PreservesFiniteColimits (forgetToFGModuleCat.{u, v, z} R C) := by
  let G := forget₂ (FGModuleCat.{z} R) (ModuleCat.{z} R)
  have : ReflectsFiniteColimits G := { reflects := fun _ _ _ ↦ inferInstance }
  have : PreservesFiniteColimits (forgetToFGModuleCat.{u, v, z} R C ⋙ G) :=
    inferInstanceAs
      (PreservesFiniteColimits (forget₂ (FGComoduleCat.{u, v, z} R C) (ModuleCat.{z} R)))
  exact preservesFiniteColimits_of_reflects_of_preserves (forgetToFGModuleCat.{u, v, z} R C) G

/-- Over a Noetherian commutative ring `R` and flat `R`-coalgebra `C`, `forgetToFGModuleCat R C`
preserves all finite limits. -/
noncomputable instance instPreservesFiniteLimitsForgetToFGModuleCat
    [IsNoetherianRing R] [Module.Flat R C] :
    PreservesFiniteLimits (forgetToFGModuleCat.{u, v, z} R C) := by
  let G := forget₂ (FGModuleCat.{z} R) (ModuleCat.{z} R)
  have : ReflectsFiniteLimits G := { reflects := fun _ _ _ ↦ inferInstance }
  have : PreservesFiniteLimits (forgetToFGModuleCat.{u, v, z} R C ⋙ G) :=
    inferInstanceAs
      (PreservesFiniteLimits (forget₂ (FGComoduleCat.{u, v, z} R C) (ModuleCat.{z} R)))
  exact preservesFiniteLimits_of_reflects_of_preserves (forgetToFGModuleCat.{u, v, z} R C) G

end ForgetToFGModuleCat

section ForgetToFGModuleCatMonoidal

variable (R : Type u) [CommRing R] (C : Type v) [Ring C] [Bialgebra R C]

/-- `forgetToFGModuleCat R C` is a strong monoidal functor for any `R`-bialgebra `C`. -/
noncomputable instance instMonoidalForgetToFGModuleCat :
    (forgetToFGModuleCat.{u, v, u} R C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso :=
        { hom := FGModuleCat.ofHom LinearMap.id
          inv := FGModuleCat.ofHom LinearMap.id }
      μIso _ _ :=
        { hom := FGModuleCat.ofHom LinearMap.id
          inv := FGModuleCat.ofHom LinearMap.id }
      μIso_hom_natural_left _ _ := by
        apply FGModuleCat.hom_ext
        exact TensorProduct.ext' fun _ _ ↦ rfl
      μIso_hom_natural_right _ _ := by
        apply FGModuleCat.hom_ext
        exact TensorProduct.ext' fun _ _ ↦ rfl
      associativity M N P := by
        apply FGModuleCat.hom_ext
        refine TensorProduct.ext_threefold fun m n p ↦ ?_
        change (α_ M N P).hom (m ⊗ₜ[R] n ⊗ₜ[R] p) = m ⊗ₜ[R] (n ⊗ₜ[R] p)
        exact associator_hom_apply m n p
      left_unitality M := by
        apply FGModuleCat.hom_ext
        refine TensorProduct.ext' fun r m ↦ ?_
        change r • m = (λ_ M).hom (r ⊗ₜ[R] m)
        exact (leftUnitor_hom_apply r m).symm
      right_unitality M := by
        apply FGModuleCat.hom_ext
        refine TensorProduct.ext' fun m r ↦ ?_
        change r • m = (ρ_ M).hom (m ⊗ₜ[R] r)
        exact (rightUnitor_hom_apply m r).symm }

end ForgetToFGModuleCatMonoidal

section ForgetToFGModuleCatBraided

variable (R : Type u) [CommRing R] (C : Type v) [CommRing C] [Bialgebra R C]

/-- `forgetToFGModuleCat R C` is a braided (hence symmetric) strong monoidal functor for any
commutative `R`-bialgebra `C`. -/
noncomputable instance instBraidedForgetToFGModuleCat :
    (forgetToFGModuleCat.{u, v, u} R C).Braided where
  braided M N := by
    apply FGModuleCat.hom_ext
    refine TensorProduct.ext' fun m n ↦ ?_
    change (β_ M N).hom (m ⊗ₜ[R] n) = n ⊗ₜ[R] m
    exact braiding_hom_apply m n

end ForgetToFGModuleCatBraided

section BialgebraField

variable (k : Type u) [Field k] (B : Type v) [CommRing B] [Bialgebra k B]

/-- Every finite-dimensional right comodule `M : FGComoduleCat k B` over a `k`-bialgebra over a
field `k` is Artinian, descended along `forgetToFGModuleCat k B`. -/
instance instIsArtinianObject (M : FGComoduleCat.{u, v, u} k B) : IsArtinianObject M :=
  isArtinianObject_of_faithful_of_preservesFiniteLimits (forgetToFGModuleCat k B) M

/-- Every finite-dimensional right comodule `M : FGComoduleCat k B` over a `k`-bialgebra over a
field `k` is Noetherian, descended along `forgetToFGModuleCat k B`. -/
instance instIsNoetherianObject (M : FGComoduleCat.{u, v, u} k B) : IsNoetherianObject M :=
  isNoetherianObject_of_faithful_of_preservesFiniteLimits (forgetToFGModuleCat k B) M

/-- In `FGComoduleCat k B` over a field `k`, `algebraMap k (End (𝟙_ (FGComoduleCat k B)))` is
bijective. -/
theorem bijective_algebraMap_end_unit :
    Function.Bijective (algebraMap k (End (𝟙_ (FGComoduleCat.{u, v, u} k B)))) := by
  refine ⟨fun a b hab ↦ ?_, fun f ↦ ⟨f.asHom.hom.toLinearMap (1 : k), ?_⟩⟩
  · have h := congrArg
      (fun g : End (𝟙_ (FGComoduleCat.{u, v, u} k B)) ↦ g.asHom.hom.toLinearMap (1 : k)) hab
    simpa [Algebra.algebraMap_eq_smul_one] using h
  · apply End.ext
    apply InducedCategory.hom_ext
    apply Comodule.Hom.toLinearMap_injective
    ext1
    change (f.asHom.hom.toLinearMap (1 : k) •
      (𝟙 (𝟙_ (FGComoduleCat.{u, v, u} k B)))).hom.toLinearMap (1 : k) =
        f.asHom.hom.toLinearMap (1 : k)
    simp

/-- Canonical forgetful fiber functor `FGComoduleCat k B ⥤ FGModuleCat k` over a commutative
`k`-bialgebra `B`. -/
noncomputable def forgetFiberFunctor : FiberFunctor k (FGComoduleCat.{u, v, u} k B) where
  functor := forgetToFGModuleCat k B

@[simp, grind =]
theorem forgetFiberFunctor_functor :
    (forgetFiberFunctor k B).functor = forgetToFGModuleCat k B :=
  (rfl)

end BialgebraField

section HopfAlgebraField

variable (k : Type u) [Field k] (H : Type v) [CommRing H] [HopfAlgebra k H]

/-- For any commutative `k`-Hopf algebra `H` over a field `k`, `FGComoduleCat k H` is a
pre-Tannakian category over `k`. -/
instance instIsPreTannakian : IsPreTannakian k (FGComoduleCat.{u, v, u} k H) where
  bijective_algebraMap_end_unit := bijective_algebraMap_end_unit k H
  isArtinian := instIsArtinianObject k H
  isNoetherian := instIsNoetherianObject k H

/-- For any commutative `k`-Hopf algebra `H` over a field `k`, `FGComoduleCat k H` is a neutral
Tannakian category over `k`. -/
theorem isTannakian : IsTannakian k (FGComoduleCat.{u, v, u} k H) :=
  ⟨inferInstance, ⟨forgetFiberFunctor k H⟩⟩

variable {k H} in
/-- In `FGComoduleCat k H`, `IsPreTannakian.scalarDim` agrees with underlying vector-space
dimension `Module.finrank`. -/
@[simp, grind =]
theorem scalarDim_eq_finrank (M : FGComoduleCat.{u, v, u} k H) :
    IsPreTannakian.scalarDim k (FGComoduleCat.{u, v, u} k H) M = (Module.finrank k M : k) :=
  (IsPreTannakian.map_scalarDim k (FGComoduleCat.{u, v, u} k H) (forgetToFGModuleCat k H)
    M).symm.trans (FGModuleCat.scalarDim_eq_finrank _)

end HopfAlgebraField

end TauCeti.FGComoduleCat

namespace CategoryTheory

/-- Concrete separation witness: over any field `k`, the infinite-dimensional free module
`ℕ →₀ k` in `ModuleCat k` is not a Noetherian object (hence does not have finite length). -/
theorem not_isNoetherianObject_finsupp_nat (k : Type u) [Field k] :
    ¬ IsNoetherianObject (ModuleCat.of k (ℕ →₀ k)) := by
  intro hnoeth
  let W : ModuleCat.{u} k := ModuleCat.of k (ℕ →₀ k)
  let c : ℕ → Submodule k (ℕ →₀ k) := fun n ↦
    Submodule.span k (Set.range (fun i : Fin n ↦ Finsupp.single (i : ℕ) (1 : k)))
  have hc_strict : StrictMono c := by
    refine strictMono_nat_of_lt_succ fun n ↦ lt_of_le_of_ne ?_ ?_
    · refine Submodule.span_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨i.castSucc, rfl⟩
    · intro heq
      have hmem : Finsupp.single n (1 : k) ∈ c n := by
        rw [heq]
        exact Submodule.subset_span ⟨Fin.last n, rfl⟩
      have hzero : ∀ x ∈ c n, x n = 0 := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨i, rfl⟩
          exact Finsupp.single_eq_of_ne (Nat.ne_of_gt i.isLt)
        | zero => rfl
        | add a b _ _ ha hb => simp [ha, hb]
        | smul r a _ ha => simp [ha]
      exact (one_ne_zero (α := k)) (by simpa using hzero _ hmem)
  exact not_strictMono_of_isNoetherianObject _
    ((ModuleCat.subobjectModule W).symm.strictMono.comp hc_strict)

end CategoryTheory
