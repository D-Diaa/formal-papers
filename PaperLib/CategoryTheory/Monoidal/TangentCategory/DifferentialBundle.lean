/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.TangentCategory.NonSingularFunctor
public import PaperLib.CategoryTheory.Monoidal.TangentCategory.NonSingularLift

/-!
# Differential Bundles and Pre-Differential Bundles in Tangent Categories

This module formalizes **pre-differential bundles** (lifts equipped with a chosen splitting of the
canonical natural idempotent `e = p ∘ λ`) and **differential bundles** (non-singular
pre-differential bundles admitting `T`-pullback powers of the bundle projection) in a tangent
category `C`, following Cockett–Cruttwell (2018) and MacAdam (Ch. 2, §2.4).

## Main declarations

* `CategoryTheory.TangentCategory.PreDifferentialBundle`, `total`, `liftMap`, `Hom`,
  `Hom.baseHom`, `Hom.proj_comm`, `Hom.zero_comm`, `Hom.existsUnique_baseHom`, `instCategory`,
  `toLiftFunctor`, `totalFunctor`, `baseFunctor`: pre-differential bundles, their morphisms, the
  unique induced base map, the category `PreDifferentialBundle C`, and its forgetful functors.
* `CategoryTheory.TangentCategory.DifferentialBundle`, `instIsNonSingular`, `preserves_two`,
  `zero_liftMap`, `liftMap_map_proj`, `Hom`, `instCategory`, `toPreDifferentialBundleFunctor`,
  `toLiftFunctor`, `totalFunctor`, `baseFunctor`: differential bundles, their categories,
  forgetful functors, and core structural identities.
* `CategoryTheory.TangentCategory.tangentDifferentialBundle`, `tangentDifferentialBundleFunctor`,
  `trivialDifferentialBundle`, `trivialDifferentialBundleFunctor`: canonical tangent and trivial
  (zero-rank) differential bundles and their functoriality.
* `CategoryTheory.TangentCategory.intTangentDifferentialBundle`,
  `intTangentDifferentialBundle_nontrivial`, `zeroPreDifferentialBundleInt`,
  `not_isNonSingular_zeroPreDifferentialBundleInt`,
  `not_exists_differentialBundle_zeroPreDifferentialBundleInt`,
  `not_exists_differentialBundle_zeroLiftInt`: universe-polymorphic non-degenerate positive witness
  and singular pre-differential bundle sharpness witness in `AddCommGrpCat.{u}`.

## References

* J. R. B. Cockett and G. S. H. Cruttwell, *Differential bundles and fibrations for tangent
  categories*, Cah. Topol. Géom. Différ. Catég. 59 (2018), 10–92.
* B. MacAdam, *Vector Bundles in Tangent Categories* (Ch. 2, §2.4: differential bundles).
-/

public section

universe v u

namespace CategoryTheory.TangentCategory

open Limits
open PaperLib.CategoryTheory.Functor (iter iterOneIso)

section PreDifferentialBundleSection

/-- A *pre-differential bundle* in a tangent category `C` is a lift `toLift = (E, λ)` equipped with
a chosen splitting `(zero, proj)` of the canonical natural idempotent `e_E = λ ≫ p_E`. -/
structure PreDifferentialBundle (C : Type u) [Category.{v} C] [TangentCategory C] :
    Type max u v where
  /-- The underlying lift `(E, λ)` in `Lift C`. -/
  toLift : Lift C
  /-- The base object of the bundle. -/
  base : C
  /-- The bundle projection from `toLift.A` to `base`. -/
  proj : toLift.A ⟶ base
  /-- The zero section from `base` to `toLift.A`. -/
  zero : base ⟶ toLift.A
  /-- `zero` is a section of `proj`: `zero ≫ proj = 𝟙 base`. -/
  zero_proj : zero ≫ proj = 𝟙 base
  /-- `(zero, proj)` splits the natural idempotent: `proj ≫ zero = toLift.a ≫ p.app toLift.A`. -/
  proj_zero : proj ≫ zero = toLift.a ≫ p.app toLift.A

namespace PreDifferentialBundle

variable {C : Type u} [Category.{v} C] [TangentCategory C]

attribute [reassoc (attr := simp)] zero_proj
attribute [reassoc] proj_zero

/-- The total object `E` of a pre-differential bundle `E`. -/
abbrev total (E : PreDifferentialBundle C) : C := E.toLift.A

/-- The vertical lift map `λ : E ⟶ T E` of a pre-differential bundle `E`. -/
abbrev liftMap (E : PreDifferentialBundle C) : E.total ⟶ T.obj E.total := E.toLift.a

/-- Coassociativity of the vertical lift map `E.liftMap`. -/
@[reassoc]
theorem liftMap_coassoc (E : PreDifferentialBundle C) :
    E.liftMap ≫ ℓ.app E.total = E.liftMap ≫ T.map E.liftMap := E.toLift.coassoc

/-- Projecting `E.liftMap` along `p.app E.total` yields `E.proj ≫ E.zero`. -/
@[reassoc]
theorem liftMap_proj (E : PreDifferentialBundle C) :
    E.liftMap ≫ p.app E.total = E.proj ≫ E.zero := E.proj_zero.symm

/-- `E.proj ≫ E.zero` agrees with the component of `Lift.naturalIdempotent` at `E.toLift`. -/
theorem proj_zero_eq_naturalIdempotent (E : PreDifferentialBundle C) :
    E.proj ≫ E.zero = ((Lift.naturalIdempotent C).app E.toLift).f := E.proj_zero

/-- `E.liftMap` commutes with `E.proj ≫ E.zero` and `T.map (E.proj ≫ E.zero)`. -/
@[reassoc]
theorem liftMap_map_proj_zero (E : PreDifferentialBundle C) :
    E.liftMap ≫ T.map (E.proj ≫ E.zero) = (E.proj ≫ E.zero) ≫ E.liftMap := by
  rw [proj_zero_eq_naturalIdempotent]
  exact ((Lift.naturalIdempotent C).app E.toLift).h

/-- A morphism of pre-differential bundles `E ⟶ F` in `C` is a morphism of their underlying
lifts. -/
@[ext]
structure Hom (E F : PreDifferentialBundle C) : Type v where
  /-- The underlying morphism on total objects `E.total ⟶ F.total`. -/
  f : E.total ⟶ F.total
  /-- Compatibility of `f` with the vertical lift maps. -/
  lift_comm : E.liftMap ≫ T.map f = f ≫ F.liftMap := by cat_disch

attribute [reassoc (attr := simp)] Hom.lift_comm

/-- View a morphism of pre-differential bundles as a morphism of underlying lifts. -/
@[expose]
def Hom.toLiftHom {E F : PreDifferentialBundle C} (φ : Hom E F) : E.toLift ⟶ F.toLift where
  f := φ.f
  h := φ.lift_comm

theorem Hom.toLiftHom_def {E F : PreDifferentialBundle C} (φ : Hom E F) :
    φ.toLiftHom = { f := φ.f, h := φ.lift_comm } := rfl

@[simp] theorem Hom.toLiftHom_f {E F : PreDifferentialBundle C} (φ : Hom E F) :
    φ.toLiftHom.f = φ.f := rfl

/-- Package a morphism of underlying lifts `E.toLift ⟶ F.toLift` as `Hom E F`. -/
@[expose]
def Hom.ofLiftHom {E F : PreDifferentialBundle C} (ψ : E.toLift ⟶ F.toLift) : Hom E F where
  f := ψ.f
  lift_comm := ψ.h

theorem Hom.ofLiftHom_def {E F : PreDifferentialBundle C} (ψ : E.toLift ⟶ F.toLift) :
    Hom.ofLiftHom ψ = { f := ψ.f, lift_comm := ψ.h } := rfl

@[simp] theorem Hom.ofLiftHom_f {E F : PreDifferentialBundle C} (ψ : E.toLift ⟶ F.toLift) :
    (Hom.ofLiftHom ψ).f = ψ.f := rfl

@[simp] theorem Hom.toLiftHom_ofLiftHom {E F : PreDifferentialBundle C} (ψ : E.toLift ⟶ F.toLift) :
    (Hom.ofLiftHom ψ).toLiftHom = ψ := WeakComonad.Coalgebra.Hom.ext rfl

@[simp] theorem Hom.ofLiftHom_toLiftHom {E F : PreDifferentialBundle C} (φ : Hom E F) :
    Hom.ofLiftHom φ.toLiftHom = φ := Hom.ext rfl

/-- The unique induced morphism on base objects `E.base ⟶ F.base` associated with `φ : Hom E F`.
-/
@[expose]
def Hom.baseHom {E F : PreDifferentialBundle C} (φ : Hom E F) : E.base ⟶ F.base :=
  E.zero ≫ φ.f ≫ F.proj

theorem Hom.baseHom_def {E F : PreDifferentialBundle C} (φ : Hom E F) :
    φ.baseHom = E.zero ≫ φ.f ≫ F.proj := rfl

/-- Every morphism of pre-differential bundles commutes with `proj ≫ zero`. -/
@[reassoc]
theorem Hom.proj_zero_comm {E F : PreDifferentialBundle C} (φ : Hom E F) :
    (E.proj ≫ E.zero) ≫ φ.f = φ.f ≫ F.proj ≫ F.zero := by
  have hp := p.naturality φ.f
  dsimp at hp
  rw [E.proj_zero, Category.assoc, ← hp, ← Category.assoc, φ.lift_comm, Category.assoc,
    F.proj_zero]

/-- Every morphism of pre-differential bundles commutes with the bundle projections over
`φ.baseHom`. -/
@[reassoc]
theorem Hom.proj_comm {E F : PreDifferentialBundle C} (φ : Hom E F) :
    φ.f ≫ F.proj = E.proj ≫ φ.baseHom := by
  rw [Hom.baseHom_def, Hom.proj_zero_comm_assoc, F.zero_proj, Category.comp_id]

/-- Every morphism of pre-differential bundles commutes with the zero sections over
`φ.baseHom`. -/
@[reassoc]
theorem Hom.zero_comm {E F : PreDifferentialBundle C} (φ : Hom E F) :
    E.zero ≫ φ.f = φ.baseHom ≫ F.zero := by
  rw [Hom.baseHom_def, Category.assoc, Category.assoc, ← Hom.proj_zero_comm, ← Category.assoc,
    ← Category.assoc, E.zero_proj, Category.id_comp]

/-- `φ.baseHom` is the unique morphism `E.base ⟶ F.base` making the projection square commute. -/
theorem Hom.eq_baseHom_of_proj {E F : PreDifferentialBundle C} (φ : Hom E F)
    {g : E.base ⟶ F.base} (hg : φ.f ≫ F.proj = E.proj ≫ g) : g = φ.baseHom := by
  rw [Hom.baseHom_def, hg, E.zero_proj_assoc]

/-- `φ.baseHom` is the unique morphism `E.base ⟶ F.base` making the zero-section square commute. -/
theorem Hom.eq_baseHom_of_zero {E F : PreDifferentialBundle C} (φ : Hom E F)
    {g : E.base ⟶ F.base} (hg : E.zero ≫ φ.f = g ≫ F.zero) : g = φ.baseHom := by
  rw [Hom.baseHom_def, ← Category.assoc, hg, Category.assoc, F.zero_proj, Category.comp_id]

/-- Existence and uniqueness of the induced base morphism for `φ : Hom E F`. -/
theorem Hom.existsUnique_baseHom {E F : PreDifferentialBundle C} (φ : Hom E F) :
    ∃! g : E.base ⟶ F.base, φ.f ≫ F.proj = E.proj ≫ g ∧ E.zero ≫ φ.f = g ≫ F.zero :=
  ⟨φ.baseHom, ⟨φ.proj_comm, φ.zero_comm⟩, fun _ ⟨hp, _⟩ ↦ φ.eq_baseHom_of_proj hp⟩

/-- Category structure on `PreDifferentialBundle C`. -/
instance instCategory : Category.{v} (PreDifferentialBundle C) where
  Hom := Hom
  id E := { f := 𝟙 E.total, lift_comm := by rw [T.map_id, Category.comp_id, Category.id_comp] }
  comp φ ψ :=
    { f := φ.f ≫ ψ.f
      lift_comm := by rw [T.map_comp, Hom.lift_comm_assoc, Hom.lift_comm, Category.assoc] }
  id_comp φ := Hom.ext (Category.id_comp φ.f)
  comp_id φ := Hom.ext (Category.comp_id φ.f)
  assoc φ ψ χ := Hom.ext (Category.assoc φ.f ψ.f χ.f)

/-- Extensionality for morphisms in `PreDifferentialBundle C` via their total-space maps. -/
@[ext]
theorem ext {E F : PreDifferentialBundle C} {φ ψ : E ⟶ F} (h : φ.f = ψ.f) : φ = ψ := Hom.ext h

theorem id_def (E : PreDifferentialBundle C) :
    (𝟙 E : E ⟶ E) = { f := 𝟙 E.total, lift_comm := (𝟙 E : E ⟶ E).lift_comm } := rfl

theorem comp_def {E F G : PreDifferentialBundle C} (φ : E ⟶ F) (ψ : F ⟶ G) :
    (φ ≫ ψ : E ⟶ G) = { f := φ.f ≫ ψ.f, lift_comm := (φ ≫ ψ).lift_comm } := rfl

@[simp, grind =] theorem id_f (E : PreDifferentialBundle C) : (𝟙 E : E ⟶ E).f = 𝟙 E.total := rfl

@[simp, grind =] theorem comp_f {E F G : PreDifferentialBundle C} (φ : E ⟶ F) (ψ : F ⟶ G) :
    (φ ≫ ψ).f = φ.f ≫ ψ.f := rfl

@[simp, grind =] theorem id_baseHom (E : PreDifferentialBundle C) :
    (𝟙 E : E ⟶ E).baseHom = 𝟙 E.base := by
  rw [Hom.baseHom_def, id_f, Category.id_comp, E.zero_proj]

@[simp, grind =] theorem comp_baseHom {E F G : PreDifferentialBundle C} (φ : E ⟶ F) (ψ : F ⟶ G) :
    (φ ≫ ψ).baseHom = φ.baseHom ≫ ψ.baseHom := by
  symm
  apply (φ ≫ ψ).eq_baseHom_of_proj
  rw [comp_f, Category.assoc, ψ.proj_comm, ← Category.assoc, φ.proj_comm, Category.assoc]

private theorem isIso_of_isIso_f {E F : PreDifferentialBundle C} (φ : E ⟶ F) [IsIso φ.f] :
    IsIso φ :=
  ⟨⟨{ f := inv φ.f
      lift_comm := by
        rw [IsIso.eq_inv_comp, ← Hom.lift_comm_assoc, ← T.map_comp]
        simp },
    ext (IsIso.hom_inv_id φ.f), ext (IsIso.inv_hom_id φ.f)⟩⟩

variable (C) in
/-- The forgetful functor `PreDifferentialBundle C ⥤ Lift C`. -/
@[expose]
def toLiftFunctor : PreDifferentialBundle C ⥤ Lift C where
  obj E := E.toLift
  map φ := φ.toLiftHom

theorem toLiftFunctor_def :
    toLiftFunctor C = { obj := fun E ↦ E.toLift, map := fun φ ↦ φ.toLiftHom } := rfl

@[simp] theorem toLiftFunctor_obj (E : PreDifferentialBundle C) :
    (toLiftFunctor C).obj E = E.toLift := rfl

@[simp] theorem toLiftFunctor_map {E F : PreDifferentialBundle C} (φ : E ⟶ F) :
    (toLiftFunctor C).map φ = φ.toLiftHom := rfl

instance instFaithfulToLiftFunctor : (toLiftFunctor C).Faithful where
  map_injective h := ext (congrArg WeakComonad.Coalgebra.Hom.f h)

instance instFullToLiftFunctor : (toLiftFunctor C).Full where
  map_surjective ψ := ⟨Hom.ofLiftHom ψ, WeakComonad.Coalgebra.Hom.ext rfl⟩

instance instReflectsIsomorphismsToLiftFunctor : (toLiftFunctor C).ReflectsIsomorphisms where
  reflects {_ _} φ h :=
    let _ : IsIso φ.toLiftHom := h
    @isIso_of_isIso_f C _ _ _ _ φ ((Lift.forget C).map_isIso φ.toLiftHom)

variable (C) in
/-- The forgetful functor `PreDifferentialBundle C ⥤ C` sending a bundle to its total object. -/
@[expose]
def totalFunctor : PreDifferentialBundle C ⥤ C where
  obj E := E.total
  map φ := φ.f

theorem totalFunctor_def :
    totalFunctor C = { obj := fun E ↦ E.total, map := fun φ ↦ φ.f } := rfl

@[simp] theorem totalFunctor_obj (E : PreDifferentialBundle C) :
    (totalFunctor C).obj E = E.total := rfl

@[simp] theorem totalFunctor_map {E F : PreDifferentialBundle C} (φ : E ⟶ F) :
    (totalFunctor C).map φ = φ.f := rfl

theorem toLiftFunctor_comp_forget :
    toLiftFunctor C ⋙ Lift.forget C = totalFunctor C := rfl

instance instFaithfulTotalFunctor : (totalFunctor C).Faithful where
  map_injective h := ext h

instance instReflectsIsomorphismsTotalFunctor : (totalFunctor C).ReflectsIsomorphisms where
  reflects {_ _} φ h :=
    let _ : IsIso φ.f := h
    isIso_of_isIso_f φ

variable (C) in
/-- The forgetful functor `PreDifferentialBundle C ⥤ C` sending a bundle to its base object. -/
@[expose]
def baseFunctor : PreDifferentialBundle C ⥤ C where
  obj E := E.base
  map φ := φ.baseHom

theorem baseFunctor_def :
    baseFunctor C = { obj := fun E ↦ E.base, map := fun φ ↦ φ.baseHom } := rfl

@[simp] theorem baseFunctor_obj (E : PreDifferentialBundle C) :
    (baseFunctor C).obj E = E.base := rfl

@[simp] theorem baseFunctor_map {E F : PreDifferentialBundle C} (φ : E ⟶ F) :
    (baseFunctor C).map φ = φ.baseHom := rfl

end PreDifferentialBundle

end PreDifferentialBundleSection

section DifferentialBundleSection

/-- A *differential bundle* in a tangent category `C` is a pre-differential bundle whose
underlying lift is non-singular and whose bundle projection admits `n`-fold fibered pullback
powers preserved by every iterate `iter T k`. -/
structure DifferentialBundle (C : Type u) [Category.{v} C] [TangentCategory C] :
    Type max u v extends PreDifferentialBundle C where
  /-- Non-singularity of the underlying lift `toLift`. -/
  isNonSingular : toLift.IsNonSingular
  /-- The fibered square object `total ×_{base} total`. -/
  two : C
  /-- The first pullback projection `two ⟶ total`. -/
  fst : two ⟶ toLift.A
  /-- The second pullback projection `two ⟶ total`. -/
  snd : two ⟶ toLift.A
  /-- Witness that `(two, fst, snd)` is a pullback of `proj` along itself. -/
  isPullback_two : IsPullback fst snd proj proj
  /-- Existence of `n`-fold fibered pullback powers of `proj` over `base`. -/
  hasWidePullback :
    ∀ n : ℕ, HasWidePullback base (fun _ : Fin n ↦ toLift.A) (fun _ ↦ proj)
  /-- Every iterate `iter T k` preserves the `n`-fold fibered pullback powers of `proj`. -/
  preservesWidePullback : ∀ (n k : ℕ), PreservesLimit
    (WidePullbackShape.wideCospan base (fun _ : Fin n ↦ toLift.A) (fun _ ↦ proj)) (iter T k)

namespace DifferentialBundle

variable {C : Type u} [Category.{v} C] [TangentCategory C]

attribute [instance] hasWidePullback preservesWidePullback

/-- Typeclass instance registering non-singularity of the underlying lift of any
`DifferentialBundle`. -/
instance instIsNonSingular (E : DifferentialBundle C) :
    E.toPreDifferentialBundle.toLift.IsNonSingular := E.isNonSingular

/-- Every iterate `iter T k` preserves the fibered square `E.isPullback_two`. -/
theorem preserves_two (E : DifferentialBundle C) (k : ℕ) :
    IsPullback ((iter T k).map E.fst) ((iter T k).map E.snd)
      ((iter T k).map E.proj) ((iter T k).map E.proj) :=
  @isPullback_map_of_preservesWidePullback _ _ _ _ (iter T k) _ _ _ _ _ _
    E.isPullback_two (E.preservesWidePullback 2 k)

/-- The tangent endofunctor `T` preserves the fibered square `E.isPullback_two`. -/
theorem preserves_two_one (E : DifferentialBundle C) :
    IsPullback (T.map E.fst) (T.map E.snd) (T.map E.proj) (T.map E.proj) :=
  @isPullback_map_of_preservesWidePullback _ _ _ _ T _ _ _ _ _ _ E.isPullback_two
    (preservesLimit_of_natIso _ (iterOneIso T))

/-- For any differential bundle `E`, the zero section intertwines `E.liftMap` with `zero`. -/
@[reassoc]
theorem zero_liftMap (E : DifferentialBundle C) :
    E.zero ≫ E.liftMap = E.zero ≫ zero.app E.total := by
  have hu : (E.zero ≫ zero.app E.total) ≫ Lift.liftIdemp E.toLift =
      (E.zero ≫ zero.app E.total) ≫ Lift.freeIdemp E.toLift := by
    rw [Lift.liftIdemp_eq, Lift.freeIdemp_eq, ← T.map_comp, ← E.proj_zero]
    have hz := zero.naturality (E.proj ≫ E.zero)
    dsimp at hz
    rw [Category.assoc, ← hz, ← Category.assoc, E.zero_proj_assoc, Category.assoc,
      zero_proj_assoc]
  let l : E.base ⟶ E.total :=
    (Lift.isLimitNonSingularFork E.toLift).lift (Fork.ofι (E.zero ≫ zero.app E.total) hu)
  have hl : l ≫ E.liftMap = E.zero ≫ zero.app E.total :=
    (Lift.isLimitNonSingularFork E.toLift).fac (Fork.ofι (E.zero ≫ zero.app E.total) hu)
      WalkingParallelPair.zero
  have h1 : (l ≫ E.liftMap) ≫ T.map E.liftMap =
      (E.zero ≫ E.liftMap) ≫ zero.app (T.obj E.total) := by
    have hz := zero.naturality E.liftMap
    dsimp at hz
    rw [hl, Category.assoc, ← hz, ← Category.assoc]
  have h2 : (l ≫ E.liftMap) ≫ T.map E.liftMap =
      (E.zero ≫ zero.app E.total) ≫ zero.app (T.obj E.total) := by
    rw [Category.assoc, ← E.liftMap_coassoc, ← Category.assoc, hl, Category.assoc,
      zero_ℓ_eq E.total, Category.assoc]
  have h3 := congrArg (· ≫ p.app (T.obj E.total)) (h1.symm.trans h2)
  simpa only [Category.assoc, zero_proj, Category.comp_id] using h3

/-- For any differential bundle `E`, `E.liftMap` projects along `T.map E.proj` to
`E.proj ≫ zero.app E.base`. -/
@[reassoc]
theorem liftMap_map_proj (E : DifferentialBundle C) :
    E.liftMap ≫ T.map E.proj = E.proj ≫ zero.app E.base := by
  have h := congrArg (· ≫ T.map E.proj) E.liftMap_map_proj_zero
  rw [Category.assoc, ← T.map_comp, Category.assoc, E.zero_proj, Category.comp_id] at h
  have hz := zero.naturality E.proj
  dsimp at hz
  rw [h, Category.assoc, Category.assoc, ← Category.assoc E.zero, E.zero_liftMap, Category.assoc,
    ← hz, E.zero_proj_assoc]

/-- A morphism of differential bundles is a morphism of their underlying pre-differential
bundles. -/
abbrev Hom (E F : DifferentialBundle C) : Type v :=
  PreDifferentialBundle.Hom E.toPreDifferentialBundle F.toPreDifferentialBundle

/-- Category structure on `DifferentialBundle C`. -/
instance instCategory : Category.{v} (DifferentialBundle C) where
  Hom := Hom
  id E := CategoryStruct.id (obj := PreDifferentialBundle C) E.toPreDifferentialBundle
  comp {E F G} (φ : Hom E F) (ψ : Hom F G) : Hom E G :=
    CategoryStruct.comp (obj := PreDifferentialBundle C) φ ψ
  id_comp φ := PreDifferentialBundle.Hom.ext (Category.id_comp φ.f)
  comp_id φ := PreDifferentialBundle.Hom.ext (Category.comp_id φ.f)
  assoc φ ψ χ := PreDifferentialBundle.Hom.ext (Category.assoc φ.f ψ.f χ.f)

/-- Extensionality for morphisms in `DifferentialBundle C` via their total-space maps. -/
@[ext]
theorem ext {E F : DifferentialBundle C} {φ ψ : E ⟶ F} (h : φ.f = ψ.f) : φ = ψ :=
  PreDifferentialBundle.Hom.ext h

theorem id_def (E : DifferentialBundle C) :
    (𝟙 E : E ⟶ E) = 𝟙 E.toPreDifferentialBundle := rfl

@[simp, grind =] theorem id_f (E : DifferentialBundle C) : (𝟙 E : E ⟶ E).f = 𝟙 E.total := rfl

@[simp, grind =] theorem comp_f {E F G : DifferentialBundle C} (φ : E ⟶ F) (ψ : F ⟶ G) :
    (φ ≫ ψ).f = φ.f ≫ ψ.f := rfl

@[simp, grind =] theorem id_baseHom (E : DifferentialBundle C) :
    (𝟙 E : E ⟶ E).baseHom = 𝟙 E.base :=
  PreDifferentialBundle.id_baseHom E.toPreDifferentialBundle

@[simp, grind =] theorem comp_baseHom {E F G : DifferentialBundle C} (φ : E ⟶ F) (ψ : F ⟶ G) :
    (φ ≫ ψ).baseHom = φ.baseHom ≫ ψ.baseHom :=
  PreDifferentialBundle.comp_baseHom φ ψ

private theorem isIso_of_isIso_f {E F : DifferentialBundle C} (φ : E ⟶ F) [IsIso φ.f] :
    IsIso φ :=
  ⟨⟨{ f := inv φ.f
      lift_comm := by
        rw [IsIso.eq_inv_comp, ← PreDifferentialBundle.Hom.lift_comm_assoc, ← T.map_comp]
        simp },
    ext (IsIso.hom_inv_id φ.f), ext (IsIso.inv_hom_id φ.f)⟩⟩

variable (C) in
/-- The forgetful functor `DifferentialBundle C ⥤ PreDifferentialBundle C`. -/
@[expose]
def toPreDifferentialBundleFunctor : DifferentialBundle C ⥤ PreDifferentialBundle C where
  obj E := E.toPreDifferentialBundle
  map φ := φ

theorem toPreDifferentialBundleFunctor_def :
    toPreDifferentialBundleFunctor C =
      { obj := fun E ↦ E.toPreDifferentialBundle, map := fun φ ↦ φ } := rfl

@[simp] theorem toPreDifferentialBundleFunctor_obj (E : DifferentialBundle C) :
    (toPreDifferentialBundleFunctor C).obj E = E.toPreDifferentialBundle := rfl

@[simp] theorem toPreDifferentialBundleFunctor_map {E F : DifferentialBundle C} (φ : E ⟶ F) :
    (toPreDifferentialBundleFunctor C).map φ = φ := rfl

instance instFaithfulToPreDifferentialBundleFunctor :
    (toPreDifferentialBundleFunctor C).Faithful where
  map_injective h := ext (congrArg PreDifferentialBundle.Hom.f h)

instance instFullToPreDifferentialBundleFunctor :
    (toPreDifferentialBundleFunctor C).Full where
  map_surjective φ := ⟨φ, rfl⟩

instance instReflectsIsomorphismsToPreDifferentialBundleFunctor :
    (toPreDifferentialBundleFunctor C).ReflectsIsomorphisms where
  reflects {_ _} φ h :=
    let _ : @IsIso (PreDifferentialBundle C) PreDifferentialBundle.instCategory _ _ φ := h
    @isIso_of_isIso_f C _ _ _ _ φ ((PreDifferentialBundle.totalFunctor C).map_isIso (φ : _ ⟶ _))

variable (C) in
/-- The forgetful functor `DifferentialBundle C ⥤ Lift C`. -/
@[expose]
def toLiftFunctor : DifferentialBundle C ⥤ Lift C where
  obj E := E.toLift
  map φ := φ.toLiftHom

theorem toLiftFunctor_def :
    toLiftFunctor C = { obj := fun E ↦ E.toLift, map := fun φ ↦ φ.toLiftHom } := rfl

@[simp] theorem toLiftFunctor_obj (E : DifferentialBundle C) :
    (toLiftFunctor C).obj E = E.toLift := rfl

@[simp] theorem toLiftFunctor_map {E F : DifferentialBundle C} (φ : E ⟶ F) :
    (toLiftFunctor C).map φ = φ.toLiftHom := rfl

theorem toLiftFunctor_eq_comp :
    toLiftFunctor C =
      toPreDifferentialBundleFunctor C ⋙ PreDifferentialBundle.toLiftFunctor C := rfl

instance instFaithfulToLiftFunctor : (toLiftFunctor C).Faithful where
  map_injective h := ext (congrArg WeakComonad.Coalgebra.Hom.f h)

instance instFullToLiftFunctor : (toLiftFunctor C).Full where
  map_surjective ψ := ⟨PreDifferentialBundle.Hom.ofLiftHom ψ, WeakComonad.Coalgebra.Hom.ext rfl⟩

instance instReflectsIsomorphismsToLiftFunctor : (toLiftFunctor C).ReflectsIsomorphisms where
  reflects {_ _} φ h :=
    let _ : IsIso φ.toLiftHom := h
    @isIso_of_isIso_f C _ _ _ _ φ ((Lift.forget C).map_isIso φ.toLiftHom)

variable (C) in
/-- The forgetful functor `DifferentialBundle C ⥤ C` sending a bundle to its total object. -/
@[expose]
def totalFunctor : DifferentialBundle C ⥤ C where
  obj E := E.total
  map φ := φ.f

theorem totalFunctor_def :
    totalFunctor C = { obj := fun E ↦ E.total, map := fun φ ↦ φ.f } := rfl

@[simp] theorem totalFunctor_obj (E : DifferentialBundle C) :
    (totalFunctor C).obj E = E.total := rfl

@[simp] theorem totalFunctor_map {E F : DifferentialBundle C} (φ : E ⟶ F) :
    (totalFunctor C).map φ = φ.f := rfl

theorem totalFunctor_eq_comp :
    totalFunctor C =
      toPreDifferentialBundleFunctor C ⋙ PreDifferentialBundle.totalFunctor C := rfl

instance instFaithfulTotalFunctor : (totalFunctor C).Faithful where
  map_injective h := ext h

instance instReflectsIsomorphismsTotalFunctor : (totalFunctor C).ReflectsIsomorphisms where
  reflects {_ _} φ h :=
    let _ : IsIso φ.f := h
    isIso_of_isIso_f φ

variable (C) in
/-- The forgetful functor `DifferentialBundle C ⥤ C` sending a bundle to its base object. -/
@[expose]
def baseFunctor : DifferentialBundle C ⥤ C where
  obj E := E.base
  map φ := φ.baseHom

theorem baseFunctor_def :
    baseFunctor C = { obj := fun E ↦ E.base, map := fun φ ↦ φ.baseHom } := rfl

@[simp] theorem baseFunctor_obj (E : DifferentialBundle C) :
    (baseFunctor C).obj E = E.base := rfl

@[simp] theorem baseFunctor_map {E F : DifferentialBundle C} (φ : E ⟶ F) :
    (baseFunctor C).map φ = φ.baseHom := rfl

theorem baseFunctor_eq_comp :
    baseFunctor C =
      toPreDifferentialBundleFunctor C ⋙ PreDifferentialBundle.baseFunctor C := rfl

end DifferentialBundle

end DifferentialBundleSection

section CanonicalBundles

variable {C : Type u} [Category.{v} C] [TangentCategory C]

/-- The canonical tangent differential bundle `(T X, p_X, zero_X, ℓ_X)` of `X : C`. -/
@[expose]
def tangentDifferentialBundle (X : C) : DifferentialBundle C where
  toLift := (Lift.free C).obj X
  base := X
  proj := p.app X
  zero := zero.app X
  zero_proj := zero_proj X
  proj_zero := (ℓ_proj_fst X).symm
  isNonSingular := Lift.isNonSingular_free X
  two := T₂.obj X
  fst := π₀.app X
  snd := π₁.app X
  isPullback_two := isPullback_T₂ X
  hasWidePullback n := TangentCategory.hasWidePullback n X
  preservesWidePullback n k := TangentCategory.preservesWidePullback n k X

theorem tangentDifferentialBundle_def (X : C) :
    tangentDifferentialBundle X =
      { toLift := (Lift.free C).obj X, base := X, proj := p.app X, zero := zero.app X,
        zero_proj := zero_proj X, proj_zero := (ℓ_proj_fst X).symm,
        isNonSingular := Lift.isNonSingular_free X, two := T₂.obj X, fst := π₀.app X,
        snd := π₁.app X, isPullback_two := isPullback_T₂ X,
        hasWidePullback := fun n ↦ TangentCategory.hasWidePullback n X,
        preservesWidePullback := fun n k ↦ TangentCategory.preservesWidePullback n k X } := rfl

@[simp] theorem tangentDifferentialBundle_toLift (X : C) :
    (tangentDifferentialBundle X).toLift = (Lift.free C).obj X := rfl

@[simp] theorem tangentDifferentialBundle_total (X : C) :
    (tangentDifferentialBundle X).total = T.obj X := rfl

@[simp] theorem tangentDifferentialBundle_liftMap (X : C) :
    (tangentDifferentialBundle X).liftMap = ℓ.app X := rfl

@[simp] theorem tangentDifferentialBundle_base (X : C) :
    (tangentDifferentialBundle X).base = X := rfl

@[simp] theorem tangentDifferentialBundle_proj (X : C) :
    (tangentDifferentialBundle X).proj = p.app X := rfl

@[simp] theorem tangentDifferentialBundle_zero (X : C) :
    (tangentDifferentialBundle X).zero = zero.app X := rfl

@[simp] theorem tangentDifferentialBundle_two (X : C) :
    (tangentDifferentialBundle X).two = T₂.obj X := rfl

@[simp] theorem tangentDifferentialBundle_fst (X : C) :
    (tangentDifferentialBundle X).fst = π₀.app X := rfl

@[simp] theorem tangentDifferentialBundle_snd (X : C) :
    (tangentDifferentialBundle X).snd = π₁.app X := rfl

variable (C) in
/-- The functor `C ⥤ DifferentialBundle C` sending each object `X` to its tangent
differential bundle `(T X, p_X, zero_X, ℓ_X)`. -/
@[expose]
def tangentDifferentialBundleFunctor : C ⥤ DifferentialBundle C where
  obj := tangentDifferentialBundle
  map f := { f := T.map f, lift_comm := (ℓ.naturality f).symm }
  map_id X := DifferentialBundle.ext (T.map_id X)
  map_comp f g := DifferentialBundle.ext (T.map_comp f g)

theorem tangentDifferentialBundleFunctor_def :
    tangentDifferentialBundleFunctor C =
      { obj := tangentDifferentialBundle
        map := fun f ↦ { f := T.map f, lift_comm := (ℓ.naturality f).symm }
        map_id := fun X ↦ DifferentialBundle.ext (T.map_id X)
        map_comp := fun f g ↦ DifferentialBundle.ext (T.map_comp f g) } := rfl

@[simp] theorem tangentDifferentialBundleFunctor_obj (X : C) :
    (tangentDifferentialBundleFunctor C).obj X = tangentDifferentialBundle X := rfl

@[simp] theorem tangentDifferentialBundleFunctor_map_f {X Y : C} (f : X ⟶ Y) :
    ((tangentDifferentialBundleFunctor C).map f).f = T.map f := rfl

@[simp] theorem tangentDifferentialBundleFunctor_map_baseHom {X Y : C} (f : X ⟶ Y) :
    ((tangentDifferentialBundleFunctor C).map f).baseHom = f := by
  symm
  apply ((tangentDifferentialBundleFunctor C).map f).eq_baseHom_of_proj
  exact p.naturality f

omit [TangentCategory C] in
private def wideCospanIdIso (X : C) (n : ℕ) :
    WidePullbackShape.wideCospan X (fun _ : Fin n ↦ X) (fun _ ↦ 𝟙 X) ≅
      (Functor.const (WidePullbackShape (Fin n))).obj X :=
  NatIso.ofComponents
    (fun j ↦ match j with
      | none => Iso.refl X
      | some _ => Iso.refl X)
    (fun {j j'} f ↦ by
      cases f with
      | id j => cases j <;> rfl
      | term _ => simp)

omit [TangentCategory C] in
@[reducible]
private def constBaseCone (X : C) (n : ℕ) :
    Cone ((Functor.const (WidePullbackShape (Fin n))).obj X) where
  pt := X
  π := { app := fun _ ↦ 𝟙 X }

omit [TangentCategory C] in
private def isLimitConstBaseCone (X : C) (n : ℕ) :
    IsLimit (constBaseCone X n) where
  lift s := s.π.app none
  fac s j := by
    cases j with
    | none => exact Category.comp_id _
    | some i =>
      have hw := s.w (WidePullbackShape.Hom.term i)
      simpa using hw.symm
  uniq s m hm := by
    have h0 := hm none
    rw [Category.comp_id] at h0
    exact h0

omit [TangentCategory C] in
private theorem hasWidePullback_id (X : C) (n : ℕ) :
    HasWidePullback X (fun _ : Fin n ↦ X) (fun _ ↦ 𝟙 X) := by
  have : HasLimit ((Functor.const (WidePullbackShape (Fin n))).obj X) :=
    ⟨⟨constBaseCone X n, isLimitConstBaseCone X n⟩⟩
  exact hasLimit_of_iso (wideCospanIdIso X n).symm

private theorem preservesWidePullback_id (X : C) (n k : ℕ) :
    PreservesLimit
      (WidePullbackShape.wideCospan X (fun _ : Fin n ↦ X) (fun _ ↦ 𝟙 X)) (iter T k) := by
  have hFc : IsLimit ((iter T k).mapCone (constBaseCone X n)) :=
    { lift := fun s ↦ s.π.app none
      fac := fun s j ↦ by
        cases j with
        | none => simp
        | some i =>
          have hw := s.w (WidePullbackShape.Hom.term i)
          simpa using hw.symm
      uniq := fun s m hm ↦ by simpa using hm none }
  have : PreservesLimit ((Functor.const (WidePullbackShape (Fin n))).obj X) (iter T k) :=
    preservesLimit_of_preserves_limit_cone (isLimitConstBaseCone X n) hFc
  exact preservesLimit_of_iso_diagram (iter T k) (wideCospanIdIso X n).symm

/-- The canonical trivial (zero-rank) differential bundle `(X, 𝟙 X, 𝟙 X, zero_X)` of `X : C`. -/
@[expose]
def trivialDifferentialBundle (X : C) : DifferentialBundle C where
  toLift := Lift.trivial X
  base := X
  proj := 𝟙 X
  zero := 𝟙 X
  zero_proj := Category.comp_id (𝟙 X)
  proj_zero := by
    change 𝟙 X ≫ 𝟙 X = zero.app X ≫ p.app X
    rw [Category.comp_id, zero_proj]
  isNonSingular := Lift.isNonSingular_trivial X
  two := X
  fst := 𝟙 X
  snd := 𝟙 X
  isPullback_two := IsPullback.of_id_fst
  hasWidePullback n := by exact hasWidePullback_id X n
  preservesWidePullback n k := by exact preservesWidePullback_id X n k

theorem trivialDifferentialBundle_def (X : C) :
    trivialDifferentialBundle X =
      { toLift := Lift.trivial X, base := X, proj := 𝟙 X, zero := 𝟙 X,
        zero_proj := Category.comp_id (𝟙 X),
        proj_zero := (trivialDifferentialBundle X).proj_zero,
        isNonSingular := Lift.isNonSingular_trivial X, two := X, fst := 𝟙 X, snd := 𝟙 X,
        isPullback_two := IsPullback.of_id_fst,
        hasWidePullback := (trivialDifferentialBundle X).hasWidePullback,
        preservesWidePullback := (trivialDifferentialBundle X).preservesWidePullback } := rfl

@[simp] theorem trivialDifferentialBundle_toLift (X : C) :
    (trivialDifferentialBundle X).toLift = Lift.trivial X := rfl

@[simp] theorem trivialDifferentialBundle_total (X : C) :
    (trivialDifferentialBundle X).total = X := rfl

@[simp] theorem trivialDifferentialBundle_liftMap (X : C) :
    (trivialDifferentialBundle X).liftMap = zero.app X := rfl

@[simp] theorem trivialDifferentialBundle_base (X : C) :
    (trivialDifferentialBundle X).base = X := rfl

@[simp] theorem trivialDifferentialBundle_proj (X : C) :
    (trivialDifferentialBundle X).proj = 𝟙 X := rfl

@[simp] theorem trivialDifferentialBundle_zero (X : C) :
    (trivialDifferentialBundle X).zero = 𝟙 X := rfl

@[simp] theorem trivialDifferentialBundle_two (X : C) :
    (trivialDifferentialBundle X).two = X := rfl

@[simp] theorem trivialDifferentialBundle_fst (X : C) :
    (trivialDifferentialBundle X).fst = 𝟙 X := rfl

@[simp] theorem trivialDifferentialBundle_snd (X : C) :
    (trivialDifferentialBundle X).snd = 𝟙 X := rfl

variable (C) in
/-- The functor `C ⥤ DifferentialBundle C` sending each object `X` to its trivial
differential bundle `(X, 𝟙 X, 𝟙 X, zero_X)`. -/
@[expose]
noncomputable def trivialDifferentialBundleFunctor : C ⥤ DifferentialBundle C where
  obj := trivialDifferentialBundle
  map f := { f := f, lift_comm := (zero.naturality f).symm }
  map_id _ := DifferentialBundle.ext rfl
  map_comp _ _ := DifferentialBundle.ext rfl

theorem trivialDifferentialBundleFunctor_def :
    trivialDifferentialBundleFunctor C =
      { obj := trivialDifferentialBundle
        map := fun f ↦ { f := f, lift_comm := (zero.naturality f).symm }
        map_id := fun _ ↦ DifferentialBundle.ext rfl
        map_comp := fun _ _ ↦ DifferentialBundle.ext rfl } := rfl

@[simp] theorem trivialDifferentialBundleFunctor_obj (X : C) :
    (trivialDifferentialBundleFunctor C).obj X = trivialDifferentialBundle X := rfl

@[simp] theorem trivialDifferentialBundleFunctor_map_f {X Y : C} (f : X ⟶ Y) :
    ((trivialDifferentialBundleFunctor C).map f).f = f := rfl

@[simp] theorem trivialDifferentialBundleFunctor_map_baseHom {X Y : C} (f : X ⟶ Y) :
    ((trivialDifferentialBundleFunctor C).map f).baseHom = f := by
  symm
  apply ((trivialDifferentialBundleFunctor C).map f).eq_baseHom_of_proj
  change f ≫ 𝟙 Y = 𝟙 X ≫ f
  rw [Category.comp_id, Category.id_comp]

end CanonicalBundles

section Witnesses

open MonoidalCategory

/-- Local tangent category instance on `AddCommGrpCat.{u}` for bundle witnesses. -/
noncomputable local instance instTangentCategoryAddCommGrpWitness :
    TangentCategory AddCommGrpCat.{u} :=
  addCommGrpCatTangent.{u}

/-- Non-degenerate positive witness: the tangent differential bundle of `ULift.{u} ℤ` in
`AddCommGrpCat.{u}` with tangent structure `addCommGrpCatTangent.{u}`. -/
@[expose]
noncomputable def intTangentDifferentialBundle :
    @DifferentialBundle AddCommGrpCat.{u} _ addCommGrpCatTangent.{u} :=
  @tangentDifferentialBundle AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}
    (AddCommGrpCat.of (ULift.{u} ℤ))

theorem intTangentDifferentialBundle_def :
    intTangentDifferentialBundle.{u} =
      @tangentDifferentialBundle AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}
        (AddCommGrpCat.of (ULift.{u} ℤ)) := rfl

@[simp] theorem intTangentDifferentialBundle_toLift :
    intTangentDifferentialBundle.{u}.toLift = Lift.freeLiftInt.{u} := rfl

@[simp] theorem intTangentDifferentialBundle_base :
    intTangentDifferentialBundle.{u}.base = AddCommGrpCat.of (ULift.{u} ℤ) := rfl

@[simp] theorem intTangentDifferentialBundle_proj :
    intTangentDifferentialBundle.{u}.proj =
      (addCommGrpCatTangent.{u}).p.app (AddCommGrpCat.of (ULift.{u} ℤ)) := rfl

@[simp] theorem intTangentDifferentialBundle_zero :
    intTangentDifferentialBundle.{u}.zero =
      (addCommGrpCatTangent.{u}).zero.app (AddCommGrpCat.of (ULift.{u} ℤ)) := rfl

/-- The projection of `intTangentDifferentialBundle` is not an isomorphism. -/
theorem intTangentDifferentialBundle_not_isIso_proj :
    ¬ IsIso intTangentDifferentialBundle.{u}.proj := by
  intro hiso
  let G := AddCommGrpCat.of (ULift.{u} ℤ)
  let _ := AddCommGrpCat.cartesianMonoidalCategory.{u}
  have hp : IsIso (CartesianMonoidalCategory.fst G G) := hiso
  let zeroMor : G ⟶ G ⊗ G := 0
  have h0 : CartesianMonoidalCategory.lift (0 : G ⟶ G) (𝟙 G) ≫
      CartesianMonoidalCategory.fst G G =
      zeroMor ≫ CartesianMonoidalCategory.fst G G := by
    rw [CartesianMonoidalCategory.lift_fst, Limits.zero_comp]
  have h1 := (cancel_mono (CartesianMonoidalCategory.fst G G)).mp h0
  have h2 := congrArg (· ≫ CartesianMonoidalCategory.snd G G) h1
  rw [CartesianMonoidalCategory.lift_snd, Limits.zero_comp] at h2
  exact one_ne_zero (congrArg (fun f : G ⟶ G ↦ ULift.down (f (ULift.up (1 : ℤ)))) h2)

/-- The lift map of `intTangentDifferentialBundle` differs from the zero section of its total
space. -/
theorem intTangentDifferentialBundle_liftMap_ne_zero :
    intTangentDifferentialBundle.{u}.liftMap ≠
      (@zero AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}).app
        intTangentDifferentialBundle.{u}.total :=
  Lift.freeLiftInt_a_ne_zero.{u}

/-- Combined non-degeneracy witness for `intTangentDifferentialBundle`: its projection is not an
isomorphism and its lift map does not coincide with the tangent zero section. -/
theorem intTangentDifferentialBundle_nontrivial :
    ¬ IsIso intTangentDifferentialBundle.{u}.proj ∧
      intTangentDifferentialBundle.{u}.liftMap ≠
        (@zero AddCommGrpCat.{u} _ addCommGrpCatTangent.{u}).app
          intTangentDifferentialBundle.{u}.total :=
  ⟨intTangentDifferentialBundle_not_isIso_proj.{u},
    intTangentDifferentialBundle_liftMap_ne_zero.{u}⟩

/-- Negative sharpness witness: a pre-differential bundle structure on `Lift.zeroLiftInt.{u}`
whose underlying lift is singular and therefore cannot extend to a `DifferentialBundle`. -/
@[expose]
noncomputable def zeroPreDifferentialBundleInt :
    @PreDifferentialBundle AddCommGrpCat.{u} _ addCommGrpCatTangent.{u} where
  toLift := Lift.zeroLiftInt.{u}
  base := AddCommGrpCat.of (ULift.{u} PUnit)
  proj := 0
  zero := 0
  zero_proj := by ext ⟨⟨⟩⟩
  proj_zero := Limits.zero_comp.trans Limits.zero_comp.symm

theorem zeroPreDifferentialBundleInt_def :
    zeroPreDifferentialBundleInt.{u} =
      { toLift := Lift.zeroLiftInt.{u}, base := AddCommGrpCat.of (ULift.{u} PUnit),
        proj := 0, zero := 0, zero_proj := zeroPreDifferentialBundleInt.{u}.zero_proj,
        proj_zero := zeroPreDifferentialBundleInt.{u}.proj_zero } := rfl

@[simp] theorem zeroPreDifferentialBundleInt_toLift :
    zeroPreDifferentialBundleInt.{u}.toLift = Lift.zeroLiftInt.{u} := rfl

@[simp] theorem zeroPreDifferentialBundleInt_total :
    zeroPreDifferentialBundleInt.{u}.total = AddCommGrpCat.of (ULift.{u} ℤ) := rfl

@[simp] theorem zeroPreDifferentialBundleInt_liftMap :
    zeroPreDifferentialBundleInt.{u}.liftMap =
      (0 : AddCommGrpCat.of (ULift.{u} ℤ) ⟶
        (addCommGrpCatTangent.{u}).T.obj (AddCommGrpCat.of (ULift.{u} ℤ))) := rfl

@[simp] theorem zeroPreDifferentialBundleInt_base :
    zeroPreDifferentialBundleInt.{u}.base = AddCommGrpCat.of (ULift.{u} PUnit) := rfl

@[simp] theorem zeroPreDifferentialBundleInt_proj :
    zeroPreDifferentialBundleInt.{u}.proj = 0 := rfl

@[simp] theorem zeroPreDifferentialBundleInt_zero :
    zeroPreDifferentialBundleInt.{u}.zero = 0 := rfl

/-- The underlying lift of `zeroPreDifferentialBundleInt` is not non-singular. -/
theorem not_isNonSingular_zeroPreDifferentialBundleInt :
    ¬ zeroPreDifferentialBundleInt.{u}.toLift.IsNonSingular :=
  Lift.not_isNonSingular_zeroLiftInt.{u}

/-- `zeroPreDifferentialBundleInt` cannot be extended to a `DifferentialBundle`. -/
theorem not_exists_differentialBundle_zeroPreDifferentialBundleInt :
    ¬ ∃ E : @DifferentialBundle AddCommGrpCat.{u} _ addCommGrpCatTangent.{u},
      E.toPreDifferentialBundle = zeroPreDifferentialBundleInt.{u} := by
  rintro ⟨E, hE⟩
  have hns : zeroPreDifferentialBundleInt.{u}.toLift.IsNonSingular := by
    rw [← hE]
    exact E.isNonSingular
  exact Lift.not_isNonSingular_zeroLiftInt.{u} hns

/-- No differential bundle in `(AddCommGrpCat.{u}, addCommGrpCatTangent.{u})` has underlying lift
`Lift.zeroLiftInt.{u}`. -/
theorem not_exists_differentialBundle_zeroLiftInt :
    ¬ ∃ E : @DifferentialBundle AddCommGrpCat.{u} _ addCommGrpCatTangent.{u},
      E.toLift = Lift.zeroLiftInt.{u} := by
  rintro ⟨E, hE⟩
  have hns : Lift.zeroLiftInt.{u}.IsNonSingular := by
    rw [← hE]
    exact E.isNonSingular
  exact Lift.not_isNonSingular_zeroLiftInt.{u} hns

end Witnesses

end CategoryTheory.TangentCategory
