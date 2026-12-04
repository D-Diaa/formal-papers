module

public import PaperLib.CategoryTheory.Monoidal.ProjectiveIdeal
public import PaperLib.Algebra.Module.ExactModuleCategories.ActionAdjunction
public import PaperLib.Algebra.Module.ExactModuleCategories.Basic

import Mathlib.Algebra.Field.ZMod

/-!
# Rigid Duality, Regular Actions, and the Internal Hom Criterion

When the acting monoidal category `C` is rigid, contravariant left and right duality inside `C`
exchange projective objects with injective objects. Combining internal duality with the action
adjunctions of `PaperLib.Algebra.Module.ExactModuleCategories.ActionAdjunction` yields three
structural consequences for module categories:

1. Every right-rigid (resp. left-rigid) monoidal category is an exact (resp. coexact) module
   category over itself under its regular left tensor action, including non-semisimple modular
   representation categories such as `FDRep (ZMod 2) (Multiplicative (ZMod 2))` whose monoidal
   unit is not projective.
2. Over a rigid monoidal category `C`, an abelian left `C`-module category `M` is exact if and
   only if it is coexact.
3. When the orbit functors `actionRight C X : C ⥤ M` (`c ↦ c ⊙ₗ X`) admit right adjoints
   `ihom X : M ⥤ C` (internal Hom functors), right rigidity of `C` makes each `ihom X` a strong
   left `C`-linear functor with lineator isomorphisms `c ⊗ (ihom X).obj Y ≅ (ihom X).obj (c ⊙ₗ Y)`,
   and when `C` has enough projectives, `M` is exact over `C` if and only if every `ihom X`
   preserves epimorphisms (and, when `C` and `M` are abelian, if and only if every `ihom X` is
   exact, preserving both finite limits and finite colimits).

Module path: `PaperLib.Algebra.Module.ExactModuleCategories.InternalHom`.

## Main declarations

* `PaperLib.CategoryTheory.injective_rightDual_iff`,
  `PaperLib.CategoryTheory.injective_leftDual_iff`,
  `PaperLib.CategoryTheory.projective_rightDual_iff`,
  `PaperLib.CategoryTheory.projective_leftDual_iff`:
  projective–injective duality in a rigid monoidal category.
* `PaperLib.CategoryTheory.isExactModuleCategory_self_of_rightRigid`,
  `PaperLib.CategoryTheory.isCoexactModuleCategory_self_of_leftRigid`: regular exactness and
  coexactness of right-rigid and left-rigid monoidal categories over themselves.
* `PaperLib.CategoryTheory.instNontrivialFDRep`,
  `PaperLib.CategoryTheory.instHasZeroObjectFDRep`,
  `PaperLib.CategoryTheory.isEmpty_iso_zero_tensorUnit_fdRep`,
  `PaperLib.CategoryTheory.isExactModuleCategory_fdRep_zmod_two`,
  `PaperLib.CategoryTheory.not_projective_unit_fdRep_zmod_two` (re-exported from
  `PaperLib.CategoryTheory.Monoidal.ProjectiveIdeal`),
  `PaperLib.CategoryTheory.exists_nontrivial_rigid_abelian_exact_self_not_projective_unit`:
  concrete non-semisimple modular representation witness in characteristic `2`.
* `PaperLib.CategoryTheory.isExactModuleCategory_iff_isCoexactModuleCategory`: equivalence of
  exactness and coexactness for abelian module categories over rigid monoidal categories.
* `PaperLib.CategoryTheory.Functor.preservesFiniteColimits_of_preservesEpimorphisms`: a left-exact
  functor between abelian categories that preserves epimorphisms preserves all finite colimits.
* In `PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction`:
  * `internalHomLeftLinear`, `internalHomLineatorIso`, `internalHomLineatorIso_hom`,
    `internalHomLineatorIso_inv`, `instLeftLinearRightAdjointActionRight`:
    canonical strong left `C`-linear structure and lineator isomorphisms on internal Hom functors.
  * `isExactModuleCategory_of_preservesEpimorphisms_internalHom`,
    `isExactModuleCategory_of_preservesEpimorphisms_rightAdjoint`,
    `preservesEpimorphisms_internalHom_of_isExactModuleCategory`,
    `isExactModuleCategory_iff_preservesEpimorphisms_internalHom`,
    `isExactModuleCategory_iff_preservesEpimorphisms_rightAdjoint`,
    `isExactModuleCategory_iff_preservesFiniteColimits_internalHom`,
    `isExactModuleCategory_iff_exact_internalHom`,
    `isExactModuleCategory_iff_preservesFiniteColimits_rightAdjoint`,
    `isExactModuleCategory_iff_exact_rightAdjoint`:
    internal Hom characterization of exact module categories.
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory
  _root_.CategoryTheory.MonoidalCategory.MonoidalLeftAction
  _root_.CategoryTheory.Limits ZeroObject
open PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction
open PaperLib.CategoryTheory.Adjunction

section RegularModuleCategory

/-- Every right-rigid monoidal category is an exact module category over itself under its regular
left tensor action. -/
instance isExactModuleCategory_self_of_rightRigid (C : Type*) [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] : IsExactModuleCategory C C where
  projective_actionObj P _ X := by
    have : (tensorRight (Xᘁ)).IsLeftAdjoint := TauCeti.isLeftAdjoint_tensorRight (Xᘁ)
    exact (tensorRightAdjunction X (Xᘁ)).map_projective P ‹Projective P›

/-- Every left-rigid monoidal category is a coexact module category over itself under its regular
left tensor action. -/
instance isCoexactModuleCategory_self_of_leftRigid (C : Type*) [Category* C] [MonoidalCategory C]
    [LeftRigidCategory C] : IsCoexactModuleCategory C C where
  injective_actionObj I _ X := by
    have : (tensorRight (ᘁX : C)).IsRightAdjoint := TauCeti.isRightAdjoint_tensorRight (ᘁX : C)
    exact (tensorRightAdjunction (ᘁX : C) X).map_injective I ‹Injective I›

/-- Over any nontrivial ring `R`, the category `FDRep R G` of finitely generated `R`-linear
representations of a monoid `G` is nontrivial, witnessed by the trivial actions on `PUnit` and on
the rank-one free module `R`. -/
instance instNontrivialFDRep.{u, v} {R : Type u} {G : Type v} [Ring R] [Nontrivial R] [Monoid G] :
    Nontrivial (FDRep R G) := by
  refine ⟨Action.trivial G (FGModuleCat.of R PUnit.{u + 1}),
    Action.trivial G (FGModuleCat.of R R), fun h ↦ ?_⟩
  have hobj : ModuleCat.of R PUnit.{u + 1} = ModuleCat.of R R :=
    congrArg (fun M : FDRep R G ↦ M.V.obj) h
  have hzero : IsZero (ModuleCat.of R R) :=
    hobj ▸ ModuleCat.isZero_of_subsingleton (ModuleCat.of R PUnit.{u + 1})
  have hid : 𝟙 (ModuleCat.of R R) = 0 := hzero.eq_of_src _ _
  have hfun : (1 : R) = 0 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hid) (1 : R)
  exact one_ne_zero hfun

/-- Over any ring `R` and monoid `G`, the category `FDRep R G` of finitely generated `R`-linear
representations of `G` has a zero object. -/
instance instHasZeroObjectFDRep.{u, v} {R : Type u} {G : Type v} [Ring R] [Monoid G] :
    HasZeroObject (FDRep R G) :=
  hasZeroObject_of_hasInitial_object

/-- Over any nontrivial commutative ring `R` and monoid `G`, the zero representation `0` and the
monoidal unit `𝟙_ (FDRep R G)` (the trivial action on the rank-one free module `R`) in `FDRep R G`
are not isomorphic. -/
theorem isEmpty_iso_zero_tensorUnit_fdRep.{u, v} {R : Type u} {G : Type v} [CommRing R]
    [Nontrivial R] [Monoid G] :
    IsEmpty ((0 : FDRep R G) ≅ 𝟙_ (FDRep R G)) := by
  refine ⟨fun e ↦ ?_⟩
  let uIso : 𝟙_ (FDRep R G) ≅ Action.mk (FGModuleCat.of R R) 1 :=
    Action.tensorUnitIso ((ModuleCat.isFG R).isoMk (Iso.refl (ModuleCat.of R R)))
  have hzeroU : IsZero (Action.mk (FGModuleCat.of R R) (1 : G →* End (FGModuleCat.of R R))) :=
    ((isZero_zero (FDRep R G)).of_iso e.symm).of_iso uIso.symm
  have hid : 𝟙 (Action.mk (FGModuleCat.of R R) (1 : G →* End (FGModuleCat.of R R))) = 0 :=
    hzeroU.eq_of_src _ _
  have hmod : 𝟙 (ModuleCat.of R R) = 0 := congrArg (fun k ↦ k.hom.hom) hid
  have hfun : (1 : R) = 0 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hmod) (1 : R)
  exact one_ne_zero hfun

/-- The modular representation category `FDRep (ZMod 2) (Multiplicative (ZMod 2))` of the cyclic
group of order two over `𝔽₂` is an exact module category over itself. -/
theorem isExactModuleCategory_fdRep_zmod_two :
    IsExactModuleCategory
      (FDRep (ZMod 2) (Multiplicative (ZMod 2)))
      (FDRep (ZMod 2) (Multiplicative (ZMod 2))) :=
  inferInstance

/-- Concrete `[Nontrivial]` non-semisimple modular witness: there exists a nontrivial rigid abelian
monoidal category `C` (namely `FDRep (ZMod 2) (Multiplicative (ZMod 2))`) with non-isomorphic zero
and unit objects (`IsEmpty ((0 : C) ≅ 𝟙_ C)`) that is an exact module category over itself while
its monoidal unit `𝟙_ C` is not projective. -/
theorem exists_nontrivial_rigid_abelian_exact_self_not_projective_unit :
    ∃ (C : Type 1) (_ : LargeCategory C) (_ : Abelian C) (_ : MonoidalCategory C)
      (_ : RigidCategory C),
      Nontrivial C ∧ IsEmpty ((0 : C) ≅ 𝟙_ C) ∧ IsExactModuleCategory C C ∧ ¬ Projective (𝟙_ C) :=
  ⟨FDRep (ZMod 2) (Multiplicative (ZMod 2)), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, isEmpty_iso_zero_tensorUnit_fdRep, inferInstance,
    PaperLib.CategoryTheory.not_projective_unit_fdRep_zmod_two⟩

end RegularModuleCategory

section ModuleDuality

/-- Over a rigid monoidal category `C`, an abelian left `C`-module category `M` is exact if and
only if it is coexact. -/
theorem isExactModuleCategory_iff_isCoexactModuleCategory (C M : Type*) [Category* C]
    [MonoidalCategory C] [RigidCategory C] [Category* M] [Abelian M] [MonoidalLeftAction C M] :
    IsExactModuleCategory C M ↔ IsCoexactModuleCategory C M := by
  refine ⟨fun _ ↦ ⟨fun I _ X ↦ ⟨fun {N₁ N₂} g i _ ↦ ?_⟩⟩,
    fun _ ↦ ⟨fun P _ X ↦ ⟨fun {N₁ N₂} f p _ ↦ ?_⟩⟩⟩
  · have : Projective (Iᘁ) :=
      (PaperLib.CategoryTheory.projective_rightDual_iff I).mpr ‹Injective I›
    have : (actionLeft M (Iᘁ)).Additive := additive_actionLeft_of_hasRightDual M (Iᘁ)
    let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
    have hS : S.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel i) inferInstance inferInstance
    have : Projective (S.map (actionLeft M (Iᘁ))).X₃ :=
      inferInstanceAs (Projective ((Iᘁ) ⊙ₗ cokernel i))
    let sp := (hS.map_of_exact (actionLeft M (Iᘁ))).splittingOfProjective
    let adj := actionLeftAdjunction M I (Iᘁ)
    let J : C := Iᘁ
    let g' : N₁ ⟶ (actionLeft M I).obj X := g
    let r' : (actionLeft M J).obj N₂ ⟶ (actionLeft M J).obj N₁ := sp.r
    refine ⟨(adj.homEquiv N₂ X) (r' ≫ (adj.homEquiv N₁ X).symm g'), ?_⟩
    change i ≫ (adj.homEquiv N₂ X) (r' ≫ (adj.homEquiv N₁ X).symm g') = g'
    rw [← adj.homEquiv_naturality_left]
    have hfr : (actionLeft M J).map i ≫ r' = 𝟙 ((actionLeft M J).obj N₁) := sp.f_r
    rw [reassoc_of% hfr, Equiv.apply_symm_apply]
  · have : Injective (ᘁP : C) :=
      (PaperLib.CategoryTheory.injective_leftDual_iff P).mpr ‹Projective P›
    have : (actionLeft M (ᘁP : C)).Additive := additive_actionLeft_of_hasRightDual M (ᘁP : C)
    let S := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
    have hS : S.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel p) inferInstance inferInstance
    have : Injective (S.map (actionLeft M (ᘁP : C))).X₁ :=
      inferInstanceAs (Injective ((ᘁP : C) ⊙ₗ kernel p))
    let sp := (hS.map_of_exact (actionLeft M (ᘁP : C))).splittingOfInjective
    let adj := actionLeftAdjunction M (ᘁP : C) P
    let f' : (actionLeft M P).obj X ⟶ N₂ := f
    let s' : (actionLeft M (ᘁP : C)).obj N₂ ⟶ (actionLeft M (ᘁP : C)).obj N₁ := sp.s
    refine ⟨(adj.homEquiv X N₁).symm ((adj.homEquiv X N₂) f' ≫ s'), ?_⟩
    change (adj.homEquiv X N₁).symm ((adj.homEquiv X N₂) f' ≫ s') ≫ p = f'
    rw [← adj.homEquiv_naturality_right_symm]
    have hsg : s' ≫ (actionLeft M (ᘁP : C)).map p = 𝟙 ((actionLeft M (ᘁP : C)).obj N₂) := sp.s_g
    rw [Category.assoc, hsg, Category.comp_id, Equiv.symm_apply_apply]

end ModuleDuality

section LeftExactAbelian

/-- A functor between abelian categories which preserves finite limits and epimorphisms preserves
finite colimits: being left exact, preserving epimorphisms makes it exact. -/
theorem Functor.preservesFiniteColimits_of_preservesEpimorphisms {C D : Type*} [Category* C]
    [Category* D] [Abelian C] [Abelian D] (F : C ⥤ D) [PreservesFiniteLimits F]
    [F.PreservesEpimorphisms] :
    PreservesFiniteColimits F := by
  have := preservesBinaryBiproducts_of_preservesBinaryProducts F
  have := F.additive_of_preservesBinaryBiproducts
  have := F.preservesHomology_of_preservesEpis_and_kernels
  exact F.preservesFiniteColimits_of_preservesHomology

end LeftExactAbelian

namespace MonoidalCategory.MonoidalLeftAction

section GeneralInternalHom

variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]

/-- Over a right-rigid monoidal category `C`, any right adjoint `ihom : M ⥤ C` to the orbit functor
`actionRight C X : C ⥤ M` (`c ↦ c ⊙ₗ X`) carries a canonical strong left `C`-linear structure. -/
@[instance_reducible]
noncomputable def internalHomLeftLinear [RightRigidCategory C] {X : M} {ihom : M ⥤ C}
    (adj : actionRight C X ⊣ ihom) :
    ihom.LeftLinear C :=
  rightAdjointLeftLinear C adj

/-- Definitional unfolding of `internalHomLeftLinear`. -/
lemma internalHomLeftLinear_def [RightRigidCategory C] {X : M} {ihom : M ⥤ C}
    (adj : actionRight C X ⊣ ihom) :
    internalHomLeftLinear adj = rightAdjointLeftLinear C adj := by
  rfl

/-- For a right-rigid monoidal category `C` acting on `M` and an adjunction
`adj : actionRight C X ⊣ ihom`, the canonical lineator isomorphism
`c ⊗ ihom.obj Y ≅ ihom.obj (c ⊙ₗ Y)` associated to `internalHomLeftLinear adj`. -/
noncomputable def internalHomLineatorIso [RightRigidCategory C] {X : M} {ihom : M ⥤ C}
    (adj : actionRight C X ⊣ ihom) (c : C) (Y : M) :
    c ⊗ ihom.obj Y ≅ ihom.obj (c ⊙ₗ Y) :=
  let _ : ihom.LeftLinear C := internalHomLeftLinear adj
  Functor.LeftLinear.μₗIso ihom c Y

/-- Definitional unfolding of `internalHomLineatorIso`. -/
lemma internalHomLineatorIso_def [RightRigidCategory C] {X : M} {ihom : M ⥤ C}
    (adj : actionRight C X ⊣ ihom) (c : C) (Y : M) :
    internalHomLineatorIso adj c Y =
      @Functor.LeftLinear.μₗIso M C _ _ ihom C _ _ _ _ (internalHomLeftLinear adj) c Y := by
  rfl

/-- Explicit formula for the forward morphism `(internalHomLineatorIso adj c Y).hom`. -/
@[simp, grind =]
lemma internalHomLineatorIso_hom [RightRigidCategory C] {X : M} {ihom : M ⥤ C}
    (adj : actionRight C X ⊣ ihom) (c : C) (Y : M) :
    (internalHomLineatorIso adj c Y).hom =
      adj.homEquiv (c ⊗ ihom.obj Y) (c ⊙ₗ Y)
        ((αₗ c (ihom.obj Y) X).hom ≫ c ⊴ₗ adj.counit.app Y) := by
  change @Functor.LaxLeftLinear.μₗ M C _ _ ihom C _ _ _ _
    (rightAdjointLeftLinear C adj).toLaxLeftLinear c Y = _
  exact (rightAdjointLeftLinear_μₗ adj c Y).trans (by rw [actionRight_δₗ]; rfl)

/-- The inverse morphism `(internalHomLineatorIso adj c Y).inv` is the oplax lineator `δₗ` of
`internalHomLeftLinear adj`. -/
@[simp, grind =]
lemma internalHomLineatorIso_inv [RightRigidCategory C] {X : M} {ihom : M ⥤ C}
    (adj : actionRight C X ⊣ ihom) (c : C) (Y : M) :
    (internalHomLineatorIso adj c Y).inv =
      @Functor.OplaxLeftLinear.δₗ M C _ _ ihom C _ _ _ _
        (internalHomLeftLinear adj).toOplaxLeftLinear c Y := by
  rfl

/-- Naturality of `(internalHomLineatorIso adj c Y).hom` in the first variable `c : C`. -/
@[reassoc]
lemma internalHomLineatorIso_hom_naturality_left [RightRigidCategory C] {X : M} {ihom : M ⥤ C}
    (adj : actionRight C X ⊣ ihom) {c c' : C} (f : c ⟶ c') (Y : M) :
    f ▷ ihom.obj Y ≫ (internalHomLineatorIso adj c' Y).hom =
      (internalHomLineatorIso adj c Y).hom ≫ ihom.map (f ⊵ₗ Y) := by
  let _ : ihom.LeftLinear C := internalHomLeftLinear adj
  exact Functor.LaxLeftLinear.μₗ_naturality_left ihom f Y

/-- Naturality of `(internalHomLineatorIso adj c Y).hom` in the second variable `Y : M`. -/
@[reassoc]
lemma internalHomLineatorIso_hom_naturality_right [RightRigidCategory C] {X : M} {ihom : M ⥤ C}
    (adj : actionRight C X ⊣ ihom) (c : C) {Y Y' : M} (g : Y ⟶ Y') :
    c ◁ ihom.map g ≫ (internalHomLineatorIso adj c Y').hom =
      (internalHomLineatorIso adj c Y).hom ≫ ihom.map (c ⊴ₗ g) := by
  let _ : ihom.LeftLinear C := internalHomLeftLinear adj
  exact Functor.LaxLeftLinear.μₗ_naturality_right ihom c g

/-- Naturality of `(internalHomLineatorIso adj c Y).inv` in the first variable `c : C`. -/
@[reassoc]
lemma internalHomLineatorIso_inv_naturality_left [RightRigidCategory C] {X : M} {ihom : M ⥤ C}
    (adj : actionRight C X ⊣ ihom) {c c' : C} (f : c ⟶ c') (Y : M) :
    ihom.map (f ⊵ₗ Y) ≫ (internalHomLineatorIso adj c' Y).inv =
      (internalHomLineatorIso adj c Y).inv ≫ f ▷ ihom.obj Y := by
  let _ : ihom.LeftLinear C := internalHomLeftLinear adj
  exact Functor.OplaxLeftLinear.δₗ_naturality_left ihom f Y

/-- Naturality of `(internalHomLineatorIso adj c Y).inv` in the second variable `Y : M`. -/
@[reassoc]
lemma internalHomLineatorIso_inv_naturality_right [RightRigidCategory C] {X : M} {ihom : M ⥤ C}
    (adj : actionRight C X ⊣ ihom) (c : C) {Y Y' : M} (g : Y ⟶ Y') :
    ihom.map (c ⊴ₗ g) ≫ (internalHomLineatorIso adj c Y').inv =
      (internalHomLineatorIso adj c Y).inv ≫ c ◁ ihom.map g := by
  let _ : ihom.LeftLinear C := internalHomLeftLinear adj
  exact Functor.OplaxLeftLinear.δₗ_naturality_right ihom c g

/-- Over a right-rigid monoidal category `C`, when the orbit functor `actionRight C X : C ⥤ M` is
a left adjoint, its chosen right adjoint `(actionRight C X).rightAdjoint` is canonically a strong
left `C`-linear functor. -/
noncomputable instance instLeftLinearRightAdjointActionRight [RightRigidCategory C] (X : M)
    [(actionRight C X).IsLeftAdjoint] :
    (actionRight C X).rightAdjoint.LeftLinear C :=
  internalHomLeftLinear (Adjunction.ofIsLeftAdjoint (actionRight C X))

/-- If every orbit functor `actionRight C X` admits a right adjoint `ihom X` that preserves
epimorphisms, then `M` is an exact module category over `C`. -/
theorem isExactModuleCategory_of_preservesEpimorphisms_internalHom {ihom : M → M ⥤ C}
    (adj : ∀ X : M, actionRight C X ⊣ ihom X)
    (h : ∀ X : M, (ihom X).PreservesEpimorphisms) :
    IsExactModuleCategory C M where
  projective_actionObj P _ X :=
    let _ := h X
    (adj X).map_projective P ‹Projective P›

/-- Specialization of `isExactModuleCategory_of_preservesEpimorphisms_internalHom` to the chosen
right adjoints `(actionRight C X).rightAdjoint`. -/
theorem isExactModuleCategory_of_preservesEpimorphisms_rightAdjoint
    [∀ X : M, (actionRight C X).IsLeftAdjoint]
    (h : ∀ X : M, (actionRight C X).rightAdjoint.PreservesEpimorphisms) :
    IsExactModuleCategory C M :=
  isExactModuleCategory_of_preservesEpimorphisms_internalHom
    (fun X ↦ Adjunction.ofIsLeftAdjoint (actionRight C X)) h

/-- Conversely, if `C` has enough projectives and `M` is an exact module category over `C`, then
any right adjoint `ihom` to an orbit functor `actionRight C X` preserves epimorphisms. -/
theorem preservesEpimorphisms_internalHom_of_isExactModuleCategory [EnoughProjectives C]
    [IsExactModuleCategory C M] {X : M} {ihom : M ⥤ C} (adj : actionRight C X ⊣ ihom) :
    ihom.PreservesEpimorphisms where
  preserves {A B} q _ := by
    have hproj : Projective ((actionRight C X).obj (Projective.over (ihom.obj B))) :=
      inferInstanceAs (Projective (Projective.over (ihom.obj B) ⊙ₗ X))
    obtain ⟨g, hg⟩ :=
      hproj.factors ((adj.homEquiv (Projective.over (ihom.obj B)) B).symm
        (Projective.π (ihom.obj B))) q
    have hfac : adj.homEquiv (Projective.over (ihom.obj B)) A g ≫ ihom.map q =
        Projective.π (ihom.obj B) := by
      rw [← adj.homEquiv_naturality_right, hg, Equiv.apply_symm_apply]
    exact epi_of_epi_fac hfac

/-- When `C` has enough projectives and every orbit functor `actionRight C X` admits a right
adjoint `ihom X`, `M` is an exact module category over `C` if and only if `ihom X` preserves
epimorphisms for every `X : M`. -/
theorem isExactModuleCategory_iff_preservesEpimorphisms_internalHom [EnoughProjectives C]
    {ihom : M → M ⥤ C} (adj : ∀ X : M, actionRight C X ⊣ ihom X) :
    IsExactModuleCategory C M ↔ ∀ X : M, (ihom X).PreservesEpimorphisms :=
  ⟨fun _ X ↦ preservesEpimorphisms_internalHom_of_isExactModuleCategory (adj X),
    isExactModuleCategory_of_preservesEpimorphisms_internalHom adj⟩

/-- Specialization of `isExactModuleCategory_iff_preservesEpimorphisms_internalHom` to the chosen
right adjoints `(actionRight C X).rightAdjoint`. -/
theorem isExactModuleCategory_iff_preservesEpimorphisms_rightAdjoint [EnoughProjectives C]
    [∀ X : M, (actionRight C X).IsLeftAdjoint] :
    IsExactModuleCategory C M ↔
      ∀ X : M, (actionRight C X).rightAdjoint.PreservesEpimorphisms :=
  isExactModuleCategory_iff_preservesEpimorphisms_internalHom
    fun X ↦ Adjunction.ofIsLeftAdjoint (actionRight C X)

end GeneralInternalHom

section AbelianInternalHom

variable {C M : Type*} [Category* C] [Abelian C] [EnoughProjectives C] [MonoidalCategory C]
  [Category* M] [Abelian M] [MonoidalLeftAction C M]

/-- For abelian categories `C` and `M` with `EnoughProjectives C`, `M` is an exact module category
over `C` if and only if every internal Hom functor `ihom X` preserves finite colimits. -/
theorem isExactModuleCategory_iff_preservesFiniteColimits_internalHom
    {ihom : M → M ⥤ C} (adj : ∀ X : M, actionRight C X ⊣ ihom X) :
    IsExactModuleCategory C M ↔ ∀ X : M, PreservesFiniteColimits (ihom X) := by
  rw [isExactModuleCategory_iff_preservesEpimorphisms_internalHom adj]
  refine ⟨fun h X ↦ ?_, fun h X ↦ ?_⟩
  · have : (ihom X).IsRightAdjoint := (adj X).isRightAdjoint
    have : (ihom X).PreservesEpimorphisms := h X
    exact PaperLib.CategoryTheory.Functor.preservesFiniteColimits_of_preservesEpimorphisms (ihom X)
  · have : PreservesFiniteColimits (ihom X) := h X
    infer_instance

/-- For abelian categories `C` and `M` with `EnoughProjectives C`, `M` is an exact module category
over `C` if and only if every internal Hom functor `ihom X` is exact (preserving both finite limits
and finite colimits). -/
theorem isExactModuleCategory_iff_exact_internalHom
    {ihom : M → M ⥤ C} (adj : ∀ X : M, actionRight C X ⊣ ihom X) :
    IsExactModuleCategory C M ↔
      ∀ X : M, PreservesFiniteLimits (ihom X) ∧ PreservesFiniteColimits (ihom X) := by
  rw [isExactModuleCategory_iff_preservesFiniteColimits_internalHom adj]
  refine ⟨fun h X ↦ ?_, fun h X ↦ (h X).2⟩
  have : (ihom X).IsRightAdjoint := (adj X).isRightAdjoint
  exact ⟨inferInstance, h X⟩

/-- Specialization of `isExactModuleCategory_iff_preservesFiniteColimits_internalHom` to the chosen
right adjoints `(actionRight C X).rightAdjoint`. -/
theorem isExactModuleCategory_iff_preservesFiniteColimits_rightAdjoint
    [∀ X : M, (actionRight C X).IsLeftAdjoint] :
    IsExactModuleCategory C M ↔
      ∀ X : M, PreservesFiniteColimits (actionRight C X).rightAdjoint :=
  isExactModuleCategory_iff_preservesFiniteColimits_internalHom
    fun X ↦ Adjunction.ofIsLeftAdjoint (actionRight C X)

/-- Specialization of `isExactModuleCategory_iff_exact_internalHom` to the chosen right adjoints
`(actionRight C X).rightAdjoint`. -/
theorem isExactModuleCategory_iff_exact_rightAdjoint
    [∀ X : M, (actionRight C X).IsLeftAdjoint] :
    IsExactModuleCategory C M ↔
      ∀ X : M, PreservesFiniteLimits (actionRight C X).rightAdjoint ∧
        PreservesFiniteColimits (actionRight C X).rightAdjoint :=
  isExactModuleCategory_iff_exact_internalHom
    fun X ↦ Adjunction.ofIsLeftAdjoint (actionRight C X)

end AbelianInternalHom

end MonoidalCategory.MonoidalLeftAction

end PaperLib.CategoryTheory
