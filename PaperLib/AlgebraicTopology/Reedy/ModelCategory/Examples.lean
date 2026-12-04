module

public import PaperLib.AlgebraicTopology.Reedy.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite

import PaperLib.AlgebraicTopology.Reedy.ModelCategory.CofibrantFibrant
import PaperLib.AlgebraicTopology.Reedy.WeakFactorization.Lifting
import PaperLib.CategoryTheory.MorphismProperty.OrthogonalFactorization
import Mathlib.Basic.Finite.Sigma

/-!
# Simplicial, Cosimplicial, and Walking-Arrow Examples of Reedy Model Structures

This module constructs the canonical simplicial and cosimplicial Reedy closed model structures
`HomotopicalAlgebra.simplicialReedyModelCategory` and
`HomotopicalAlgebra.cosimplicialReedyModelCategory`, establishes finiteness of latching and
matching categories over finite index categories, builds the nontrivial bicomplete model category
`HomotopicalAlgebra.typeProdModelCategory` on `Type 0 × Type 0`, and exhibits walking-arrow
strictness and Reedy cofibrant/fibrant separation witnesses over `Fin 2`.

## Main declarations
- `HomotopicalAlgebra.simplicialReedyModelCategory`,
  `HomotopicalAlgebra.cosimplicialReedyModelCategory`: simplicial and cosimplicial Reedy closed
  model structures over any closed model category `D`.
- `HomotopicalAlgebra.instFinCategoryLatchingOfFinCategory`,
  `HomotopicalAlgebra.instFinCategoryMatchingOfFinCategory`: finiteness of latching and matching
  categories over `[FinCategory C]`.
- `HomotopicalAlgebra.InverseStructure.finTwo`, `HomotopicalAlgebra.ReedyStructure.finTwoInv`:
  canonical inverse Reedy structure on `Fin 2`.
- `HomotopicalAlgebra.typeProdModelCategory`,
  `HomotopicalAlgebra.typeProd_classes_pairwise_ne_and_nontrivial`,
  `HomotopicalAlgebra.reedyLeft_typeProd_lt_functorCategory_fin_two`,
  `HomotopicalAlgebra.reedyRight_typeProd_lt_functorCategory_fin_two`,
  `HomotopicalAlgebra.exists_fin_two_reedy_cofibrant_and_not_cofibrant`,
  `HomotopicalAlgebra.exists_fin_two_reedy_fibrant_and_not_fibrant`,
  `HomotopicalAlgebra.exists_bicomplete_modelCategory_strict_reedy_fin_two`: bicomplete model
  category witness on `Type 0 × Type 0` and walking-arrow strictness and cofibrant/fibrant
  separation witnesses.
-/

open CategoryTheory Limits Opposite

private lemma hasLiftingProperty_mono_epi_type {A B X Y : Type 0} (i : A ⟶ B) (p : X ⟶ Y)
    (hi : Mono i) (hp : Epi p) : HasLiftingProperty i p where
  sq_hasLift {f g} sq := by
    classical
    have hinj : Function.Injective i := (mono_iff_injective i).mp hi
    have hsurj : Function.Surjective p := (epi_iff_surjective p).mp hp
    let l : B ⟶ X := ↾fun b ↦ if hb : ∃ a : A, i a = b then f hb.choose else (hsurj (g b)).choose
    refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
    · ext a
      change (if hb : ∃ a' : A, i a' = i a then f hb.choose else (hsurj (g (i a))).choose) = f a
      split_ifs with hb
      · exact congrArg (⇑f) (hinj hb.choose_spec)
      · exact (hb ⟨a, rfl⟩).elim
    · ext b
      change p (if hb : ∃ a : A, i a = b then f hb.choose else (hsurj (g b)).choose) = g b
      split_ifs with hb
      · have hw := ConcreteCategory.congr_hom sq.w hb.choose
        change p (f hb.choose) = g (i hb.choose) at hw; rw [hw, hb.choose_spec]
      · exact (hsurj (g b)).choose_spec

private lemma isWeakFactorizationSystem_mono_epi_type :
    MorphismProperty.IsWeakFactorizationSystem
      (MorphismProperty.monomorphisms (Type 0)) (MorphismProperty.epimorphisms (Type 0)) := by
  have hfac : MorphismProperty.HasFactorization
      (MorphismProperty.monomorphisms (Type 0)) (MorphismProperty.epimorphisms (Type 0)) :=
    ⟨fun {X Y} f ↦
      ⟨{ Z := X ⊕ Y
         i := ↾Sum.inl
         p := ↾Sum.elim (⇑f) id
         fac := by ext; rfl
         hi := (mono_iff_injective _).mpr Sum.inl_injective
         hp := (epi_iff_surjective _).mpr fun y ↦ ⟨Sum.inr y, rfl⟩ }⟩⟩
  exact MorphismProperty.IsWeakFactorizationSystem.mk' _ _
    fun i p hi hp ↦ hasLiftingProperty_mono_epi_type i p hi hp

private def finTwoConstFalse : Fin 2 ⥤ Type 0 × Type 0 where
  obj _ := (PUnit, Bool)
  map {a b} _ := if a = b then 𝟙 (PUnit, Bool) else (𝟙 PUnit, ↾fun _ ↦ false)
  map_id _ := by simp
  map_comp {a b c} φ ψ := by
    have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
    have hab : a.val ≤ b.val := Fin.le_def.mp (leOfHom φ)
    have hbc : b.val ≤ c.val := Fin.le_def.mp (leOfHom ψ)
    by_cases h1 : a = b <;> by_cases h2 : b = c
    · subst h1 h2; simp
    · subst h1; simp [h2]
    · subst h2; simp [h1]
    · have hac : a ≠ c := fun h ↦ h1 (Fin.ext (by subst h; omega))
      simp only [h1, h2, hac, ↓reduceIte]; rfl

@[expose] public section

namespace HomotopicalAlgebra

universe v₂ u₂

/-! ### Simplicial, cosimplicial, and walking-arrow strictness consequences -/

section SimplicialAndStrictness

/-- For every closed model category `D` (requiring no completeness or cocompleteness beyond finite
limits and finite colimits), `SimplicialObject D` carries the canonical Reedy model structure. -/
@[instance_reducible]
noncomputable def simplicialReedyModelCategory (D : Type u₂) [Category.{v₂} D] [ModelCategory D] :
    ModelCategory (SimplicialObject D) :=
  SimplexCategory.reedyStructure.op.modelCategory D

/-- Unfolding equation for `simplicialReedyModelCategory`. -/
lemma simplicialReedyModelCategory_def (D : Type u₂) [Category.{v₂} D] [ModelCategory D] :
    simplicialReedyModelCategory D = SimplexCategory.reedyStructure.op.modelCategory D := rfl

/-- The fibration structure of `simplicialReedyModelCategory D`. -/
@[simp] lemma simplicialReedyModelCategory_categoryWithFibrations
    (D : Type u₂) [Category.{v₂} D] [ModelCategory D] :
    (simplicialReedyModelCategory D).categoryWithFibrations =
      reedyCategoryWithFibrations (MorphismProperty.monomorphisms SimplexCategory).op D := rfl

/-- The cofibration structure of `simplicialReedyModelCategory D`. -/
@[simp] lemma simplicialReedyModelCategory_categoryWithCofibrations
    (D : Type u₂) [Category.{v₂} D] [ModelCategory D] :
    (simplicialReedyModelCategory D).categoryWithCofibrations =
      reedyCategoryWithCofibrations (MorphismProperty.epimorphisms SimplexCategory).op D := rfl

/-- The weak-equivalence structure of `simplicialReedyModelCategory D`. -/
@[simp] lemma simplicialReedyModelCategory_categoryWithWeakEquivalences
    (D : Type u₂) [Category.{v₂} D] [ModelCategory D] :
    (simplicialReedyModelCategory D).categoryWithWeakEquivalences =
      levelwiseCategoryWithWeakEquivalences SimplexCategoryᵒᵖ D := rfl

/-- For every closed model category `D` (requiring no completeness or cocompleteness beyond finite
limits and finite colimits), `CosimplicialObject D` carries the canonical Reedy model structure. -/
@[instance_reducible]
noncomputable def cosimplicialReedyModelCategory (D : Type u₂) [Category.{v₂} D] [ModelCategory D] :
    ModelCategory (CosimplicialObject D) :=
  SimplexCategory.reedyStructure.modelCategory D

/-- Unfolding equation for `cosimplicialReedyModelCategory`. -/
lemma cosimplicialReedyModelCategory_def (D : Type u₂) [Category.{v₂} D] [ModelCategory D] :
    cosimplicialReedyModelCategory D = SimplexCategory.reedyStructure.modelCategory D := rfl

/-- The fibration structure of `cosimplicialReedyModelCategory D`. -/
@[simp] lemma cosimplicialReedyModelCategory_categoryWithFibrations
    (D : Type u₂) [Category.{v₂} D] [ModelCategory D] :
    (cosimplicialReedyModelCategory D).categoryWithFibrations =
      reedyCategoryWithFibrations (MorphismProperty.epimorphisms SimplexCategory) D := rfl

/-- The cofibration structure of `cosimplicialReedyModelCategory D`. -/
@[simp] lemma cosimplicialReedyModelCategory_categoryWithCofibrations
    (D : Type u₂) [Category.{v₂} D] [ModelCategory D] :
    (cosimplicialReedyModelCategory D).categoryWithCofibrations =
      reedyCategoryWithCofibrations (MorphismProperty.monomorphisms SimplexCategory) D := rfl

/-- The weak-equivalence structure of `cosimplicialReedyModelCategory D`. -/
@[simp] lemma cosimplicialReedyModelCategory_categoryWithWeakEquivalences
    (D : Type u₂) [Category.{v₂} D] [ModelCategory D] :
    (cosimplicialReedyModelCategory D).categoryWithWeakEquivalences =
      levelwiseCategoryWithWeakEquivalences SimplexCategory D := rfl

/-- Over any finite category `C` (`[FinCategory C]`), every latching category is finite. -/
@[no_expose] noncomputable instance instFinCategoryLatchingOfFinCategory {C : Type*}
    [SmallCategory C] [FinCategory C] (W₂ : MorphismProperty C) (x : C) :
    FinCategory (LatchingCategory W₂ x) where
  fintypeObj := by
    have : Finite (LatchingCategory W₂ x) :=
      Finite.of_injective
        (fun u : LatchingCategory W₂ x ↦ (⟨u.obj.left, u.obj.hom⟩ : Σ y : C, y ⟶ x))
        fun u v huv ↦ ObjectProperty.FullSubcategory.ext <| by
          cases u with | mk uo _ => cases v with | mk vo _ =>
          cases uo with | mk ul ur uh => cases vo with | mk vl vr vh =>
          cases ur; cases vr
          have h1 : ul = vl := congrArg Sigma.fst huv; subst h1
          have h2 : uh = vh := eq_of_heq (Sigma.mk.inj huv).2; subst h2; rfl
    exact Fintype.ofFinite _
  fintypeHom u v := by
    have : Finite (u ⟶ v) := Finite.of_injective (fun k : u ⟶ v ↦ k.hom.left)
      fun _ _ h ↦ ObjectProperty.hom_ext _ (Over.OverMorphism.ext h)
    exact Fintype.ofFinite _

/-- Over any finite category `C` (`[FinCategory C]`), every matching category is finite. -/
@[no_expose] noncomputable instance instFinCategoryMatchingOfFinCategory {C : Type*}
    [SmallCategory C] [FinCategory C] (W₁ : MorphismProperty C) (x : C) :
    FinCategory (MatchingCategory W₁ x) where
  fintypeObj := by
    have : Finite (MatchingCategory W₁ x) :=
      Finite.of_injective
        (fun v : MatchingCategory W₁ x ↦ (⟨v.obj.right, v.obj.hom⟩ : Σ y : C, x ⟶ y))
        fun u v huv ↦ ObjectProperty.FullSubcategory.ext <| by
          cases u with | mk uo _ => cases v with | mk vo _ =>
          cases uo with | mk ul ur uh => cases vo with | mk vl vr vh =>
          cases ul; cases vl
          have h1 : ur = vr := congrArg Sigma.fst huv; subst h1
          have h2 : uh = vh := eq_of_heq (Sigma.mk.inj huv).2; subst h2; rfl
    exact Fintype.ofFinite _
  fintypeHom u v := by
    have : Finite (u ⟶ v) := Finite.of_injective (fun k : u ⟶ v ↦ k.hom.right)
      fun _ _ h ↦ ObjectProperty.hom_ext _ (Under.UnderMorphism.ext h)
    exact Fintype.ofFinite _

/-- The canonical `ℕ`-graded inverse structure on `Fin 2` (`0 ⟶ 1`) with `deg 0 = 1, deg 1 = 0`. -/
@[simps!] def InverseStructure.finTwo : InverseStructure (Fin 2) ℕ :=
  InverseStructure.ofStrictAnti (fun k : Fin 2 ↦ 1 - k.val) fun a b hab ↦ by
    have := a.isLt; have := b.isLt; change 1 - b.val < 1 - a.val; omega

/-- Unfolding equation for `InverseStructure.finTwo`. -/
lemma InverseStructure.finTwo_def : InverseStructure.finTwo =
    InverseStructure.ofStrictAnti (fun k : Fin 2 ↦ 1 - k.val) fun a b hab ↦ by
      have := a.isLt; have := b.isLt; change 1 - b.val < 1 - a.val; omega := rfl

/-- The canonical `ℕ`-graded inverse Reedy structure `(⊤, identities (Fin 2))` on `Fin 2`. -/
@[simps!] def ReedyStructure.finTwoInv : ReedyStructure ⊤ (MorphismProperty.identities (Fin 2)) ℕ :=
  InverseStructure.finTwo.toReedyStructure

/-- Unfolding equation for `ReedyStructure.finTwoInv`. -/
lemma ReedyStructure.finTwoInv_def :
    ReedyStructure.finTwoInv = InverseStructure.finTwo.toReedyStructure := rfl

section PrivateProdPrerequisites

universe w' w

private local instance {C₁ : Type*} [Category* C₁] {C₂ : Type*} [Category* C₂]
    (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂)
    [W₁.IsStableUnderRetracts] [W₂.IsStableUnderRetracts] :
    (W₁.prod W₂).IsStableUnderRetracts where
  of_retract h hg := ⟨W₁.of_retract (h.map (CategoryTheory.Prod.fst C₁ C₂)) hg.1,
    W₂.of_retract (h.map (CategoryTheory.Prod.snd C₁ C₂)) hg.2⟩

private local instance {C₁ : Type*} [Category* C₁] {C₂ : Type*} [Category* C₂]
    (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂)
    [W₁.HasTwoOutOfThreeProperty] [W₂.HasTwoOutOfThreeProperty] :
    (W₁.prod W₂).HasTwoOutOfThreeProperty where
  of_postcomp f g hg hfg := ⟨W₁.of_postcomp f.1 g.1 hg.1 hfg.1, W₂.of_postcomp f.2 g.2 hg.2 hfg.2⟩
  of_precomp f g hf hfg := ⟨W₁.of_precomp f.1 g.1 hf.1 hfg.1, W₂.of_precomp f.2 g.2 hf.2 hfg.2⟩

private local instance {C₁ : Type*} [Category* C₁] {C₂ : Type*} [Category* C₂]
    (L₁ R₁ : MorphismProperty C₁) (L₂ R₂ : MorphismProperty C₂)
    [L₁.HasFactorization R₁] [L₂.HasFactorization R₂] :
    (L₁.prod L₂).HasFactorization (R₁.prod R₂) where
  nonempty_mapFactorizationData f :=
    let d₁ := MorphismProperty.factorizationData L₁ R₁ f.1
    let d₂ := MorphismProperty.factorizationData L₂ R₂ f.2
    ⟨{ Z := (d₁.Z, d₂.Z), i := (d₁.i, d₂.i), p := (d₁.p, d₂.p),
       fac := CategoryTheory.Prod.hom_ext d₁.fac d₂.fac
       hi := ⟨d₁.hi, d₂.hi⟩
       hp := ⟨d₁.hp, d₂.hp⟩ }⟩

private local instance {C₁ : Type*} [Category* C₁] {C₂ : Type*} [Category* C₂]
    (L₁ R₁ : MorphismProperty C₁) (L₂ R₂ : MorphismProperty C₂)
    [L₁.IsWeakFactorizationSystem R₁] [L₂.IsWeakFactorizationSystem R₂] :
    (L₁.prod L₂).IsWeakFactorizationSystem (R₁.prod R₂) := by
  have : L₁.IsStableUnderRetracts := MorphismProperty.llp_eq_of_wfs L₁ R₁ ▸ inferInstance
  have : R₁.IsStableUnderRetracts := MorphismProperty.rlp_eq_of_wfs L₁ R₁ ▸ inferInstance
  have : L₂.IsStableUnderRetracts := MorphismProperty.llp_eq_of_wfs L₂ R₂ ▸ inferInstance
  have : R₂.IsStableUnderRetracts := MorphismProperty.rlp_eq_of_wfs L₂ R₂ ▸ inferInstance
  refine MorphismProperty.IsWeakFactorizationSystem.mk' _ _ fun i p hi hp ↦ ⟨fun {f g} sq ↦ ?_⟩
  have := MorphismProperty.hasLiftingProperty_of_wfs i.1 p.1 hi.1 hp.1
  have := MorphismProperty.hasLiftingProperty_of_wfs i.2 p.2 hi.2 hp.2
  let sq₁ : CommSq f.1 i.1 p.1 g.1 := ⟨congrArg _root_.Prod.fst sq.w⟩
  let sq₂ : CommSq f.2 i.2 p.2 g.2 := ⟨congrArg _root_.Prod.snd sq.w⟩
  exact ⟨⟨{ l := (sq₁.lift, sq₂.lift),
            fac_left := CategoryTheory.Prod.hom_ext sq₁.fac_left sq₂.fac_left,
            fac_right := CategoryTheory.Prod.hom_ext sq₁.fac_right sq₂.fac_right }⟩⟩

private local instance {C₁ : Type*} [Category* C₁] {C₂ : Type*} [Category* C₂]
    {J : Type*} [Category* J] (F : J ⥤ C₁ × C₂)
    [HasLimit (F ⋙ CategoryTheory.Prod.fst C₁ C₂)]
    [HasLimit (F ⋙ CategoryTheory.Prod.snd C₁ C₂)] : HasLimit F := by
  let c₁ := getLimitCone (F ⋙ CategoryTheory.Prod.fst C₁ C₂)
  let c₂ := getLimitCone (F ⋙ CategoryTheory.Prod.snd C₁ C₂)
  exact ⟨⟨{
    cone :=
      { pt := (c₁.cone.pt, c₂.cone.pt)
        π := { app := fun j ↦ (c₁.cone.π.app j, c₂.cone.π.app j)
               naturality := fun _ _ f ↦ CategoryTheory.Prod.hom_ext
                 (c₁.cone.π.naturality f) (c₂.cone.π.naturality f) } }
    isLimit := { lift := fun s ↦ (c₁.isLimit.lift ((CategoryTheory.Prod.fst C₁ C₂).mapCone s),
                   c₂.isLimit.lift ((CategoryTheory.Prod.snd C₁ C₂).mapCone s))
                 fac := fun s j ↦ CategoryTheory.Prod.hom_ext
                   (c₁.isLimit.fac ((CategoryTheory.Prod.fst C₁ C₂).mapCone s) j)
                   (c₂.isLimit.fac ((CategoryTheory.Prod.snd C₁ C₂).mapCone s) j)
                 uniq := fun s m hm ↦ CategoryTheory.Prod.hom_ext
                   (c₁.isLimit.uniq ((CategoryTheory.Prod.fst C₁ C₂).mapCone s) m.1
                     fun j ↦ congrArg _root_.Prod.fst (hm j))
                   (c₂.isLimit.uniq ((CategoryTheory.Prod.snd C₁ C₂).mapCone s) m.2
                     fun j ↦ congrArg _root_.Prod.snd (hm j)) } }⟩⟩

private local instance {C₁ : Type*} [Category* C₁] {C₂ : Type*} [Category* C₂]
    {J : Type*} [Category* J] [HasLimitsOfShape J C₁] [HasLimitsOfShape J C₂] :
    HasLimitsOfShape J (C₁ × C₂) := ⟨fun _ ↦ inferInstance⟩

private local instance {C₁ : Type*} [Category* C₁] {C₂ : Type*} [Category* C₂]
    [HasLimitsOfSize.{w', w} C₁] [HasLimitsOfSize.{w', w} C₂] :
    HasLimitsOfSize.{w', w} (C₁ × C₂) := ⟨fun _ ↦ inferInstance⟩

private local instance {C₁ : Type*} [Category* C₁] {C₂ : Type*} [Category* C₂]
    [HasFiniteLimits C₁] [HasFiniteLimits C₂] : HasFiniteLimits (C₁ × C₂) := ⟨fun _ ↦ inferInstance⟩

private local instance {C₁ : Type*} [Category* C₁] {C₂ : Type*} [Category* C₂]
    {J : Type*} [Category* J] (F : J ⥤ C₁ × C₂)
    [HasColimit (F ⋙ CategoryTheory.Prod.fst C₁ C₂)]
    [HasColimit (F ⋙ CategoryTheory.Prod.snd C₁ C₂)] : HasColimit F := by
  let c₁ := getColimitCocone (F ⋙ CategoryTheory.Prod.fst C₁ C₂)
  let c₂ := getColimitCocone (F ⋙ CategoryTheory.Prod.snd C₁ C₂)
  exact ⟨⟨{
    cocone :=
      { pt := (c₁.cocone.pt, c₂.cocone.pt)
        ι := { app := fun j ↦ (c₁.cocone.ι.app j, c₂.cocone.ι.app j)
               naturality := fun _ _ f ↦ CategoryTheory.Prod.hom_ext
                 (c₁.cocone.ι.naturality f) (c₂.cocone.ι.naturality f) } }
    isColimit := { desc := fun s ↦ (c₁.isColimit.desc ((CategoryTheory.Prod.fst C₁ C₂).mapCocone s),
                     c₂.isColimit.desc ((CategoryTheory.Prod.snd C₁ C₂).mapCocone s))
                   fac := fun s j ↦ CategoryTheory.Prod.hom_ext
                     (c₁.isColimit.fac ((CategoryTheory.Prod.fst C₁ C₂).mapCocone s) j)
                     (c₂.isColimit.fac ((CategoryTheory.Prod.snd C₁ C₂).mapCocone s) j)
                   uniq := fun s m hm ↦ CategoryTheory.Prod.hom_ext
                     (c₁.isColimit.uniq ((CategoryTheory.Prod.fst C₁ C₂).mapCocone s) m.1
                       fun j ↦ congrArg _root_.Prod.fst (hm j))
                     (c₂.isColimit.uniq ((CategoryTheory.Prod.snd C₁ C₂).mapCocone s) m.2
                       fun j ↦ congrArg _root_.Prod.snd (hm j)) } }⟩⟩

private local instance {C₁ : Type*} [Category* C₁] {C₂ : Type*} [Category* C₂]
    {J : Type*} [Category* J] [HasColimitsOfShape J C₁] [HasColimitsOfShape J C₂] :
    HasColimitsOfShape J (C₁ × C₂) := ⟨fun _ ↦ inferInstance⟩

private local instance {C₁ : Type*} [Category* C₁] {C₂ : Type*} [Category* C₂]
    [HasColimitsOfSize.{w', w} C₁] [HasColimitsOfSize.{w', w} C₂] :
    HasColimitsOfSize.{w', w} (C₁ × C₂) := ⟨fun _ ↦ inferInstance⟩

private lemma isWfs_typeProd_trivCof_fib :
    MorphismProperty.IsWeakFactorizationSystem
      ((MorphismProperty.isomorphisms (Type 0)).prod (MorphismProperty.monomorphisms (Type 0)))
      ((⊤ : MorphismProperty (Type 0)).prod (MorphismProperty.epimorphisms (Type 0))) := by
  have := isWeakFactorizationSystem_mono_epi_type; infer_instance

private lemma isWfs_typeProd_cof_trivFib :
    MorphismProperty.IsWeakFactorizationSystem
      ((⊤ : MorphismProperty (Type 0)).prod (MorphismProperty.monomorphisms (Type 0)))
      ((MorphismProperty.isomorphisms (Type 0)).prod (MorphismProperty.epimorphisms (Type 0))) := by
  have := isWeakFactorizationSystem_mono_epi_type; infer_instance

/-- The bicomplete closed model category structure on `Type 0 × Type 0` with
`cofibrations = ⊤ × Mono`, `fibrations = ⊤ × Epi`, and `weakEquivalences = Iso × ⊤`. -/
@[instance_reducible]
noncomputable def typeProdModelCategory : ModelCategory (Type 0 × Type 0) where
  categoryWithFibrations :=
    { fibrations := (⊤ : MorphismProperty (Type 0)).prod (MorphismProperty.epimorphisms (Type 0)) }
  categoryWithCofibrations :=
    { cofibrations :=
        (⊤ : MorphismProperty (Type 0)).prod (MorphismProperty.monomorphisms (Type 0)) }
  categoryWithWeakEquivalences :=
    { weakEquivalences := (MorphismProperty.isomorphisms (Type 0)).prod ⊤ }
  cm1a := by infer_instance
  cm1b := by infer_instance
  cm2 := by
    exact inferInstanceAs
      ((MorphismProperty.isomorphisms (Type 0)).prod
        (⊤ : MorphismProperty (Type 0))).HasTwoOutOfThreeProperty
  cm3a := by
    exact inferInstanceAs
      ((MorphismProperty.isomorphisms (Type 0)).prod
        (⊤ : MorphismProperty (Type 0))).IsStableUnderRetracts
  cm3b := by
    exact inferInstanceAs
      ((⊤ : MorphismProperty (Type 0)).prod
        (MorphismProperty.epimorphisms (Type 0))).IsStableUnderRetracts
  cm3c := by
    exact inferInstanceAs
      ((⊤ : MorphismProperty (Type 0)).prod
        (MorphismProperty.monomorphisms (Type 0))).IsStableUnderRetracts
  cm4a i p hi hw hp := by
    have := isWfs_typeProd_trivCof_fib
    exact MorphismProperty.hasLiftingProperty_of_wfs i p
      (W₁ := (MorphismProperty.isomorphisms (Type 0)).prod
        (MorphismProperty.monomorphisms (Type 0)))
      (W₂ := (⊤ : MorphismProperty (Type 0)).prod (MorphismProperty.epimorphisms (Type 0)))
      ⟨hw.mem.1, hi.mem.2⟩ hp.mem
  cm4b i p hi hp hw := by
    have := isWfs_typeProd_cof_trivFib
    exact MorphismProperty.hasLiftingProperty_of_wfs i p
      (W₁ := (⊤ : MorphismProperty (Type 0)).prod (MorphismProperty.monomorphisms (Type 0)))
      (W₂ := (MorphismProperty.isomorphisms (Type 0)).prod
        (MorphismProperty.epimorphisms (Type 0)))
      hi.mem ⟨hw.mem.1, hp.mem.2⟩
  cm5a := by
    have hEq :
        ((⊤ : MorphismProperty (Type 0)).prod (MorphismProperty.monomorphisms (Type 0))) ⊓
          ((MorphismProperty.isomorphisms (Type 0)).prod ⊤) =
        (MorphismProperty.isomorphisms (Type 0)).prod
          (MorphismProperty.monomorphisms (Type 0)) := by
      ext _ _ f; simp [MorphismProperty.prod_iff, and_comm]
    change MorphismProperty.HasFactorization
      (((⊤ : MorphismProperty (Type 0)).prod (MorphismProperty.monomorphisms (Type 0))) ⊓
        ((MorphismProperty.isomorphisms (Type 0)).prod ⊤))
      ((⊤ : MorphismProperty (Type 0)).prod (MorphismProperty.epimorphisms (Type 0)))
    rw [hEq]; exact isWfs_typeProd_trivCof_fib.hasFactorization
  cm5b := by
    have hEq :
        ((⊤ : MorphismProperty (Type 0)).prod (MorphismProperty.epimorphisms (Type 0))) ⊓
          ((MorphismProperty.isomorphisms (Type 0)).prod ⊤) =
        (MorphismProperty.isomorphisms (Type 0)).prod (MorphismProperty.epimorphisms (Type 0)) := by
      ext _ _ f; simp [MorphismProperty.prod_iff, and_comm]
    change MorphismProperty.HasFactorization
      ((⊤ : MorphismProperty (Type 0)).prod (MorphismProperty.monomorphisms (Type 0)))
      (((⊤ : MorphismProperty (Type 0)).prod (MorphismProperty.epimorphisms (Type 0))) ⊓
        ((MorphismProperty.isomorphisms (Type 0)).prod ⊤))
    rw [hEq]; exact isWfs_typeProd_cof_trivFib.hasFactorization

/-- The cofibrations of `typeProdModelCategory` are `⊤ × Mono`. -/
@[simp, grind =] lemma typeProdModelCategory_cofibrations :
    typeProdModelCategory.categoryWithCofibrations.cofibrations =
      (⊤ : MorphismProperty (Type 0)).prod (MorphismProperty.monomorphisms (Type 0)) := rfl

/-- The fibrations of `typeProdModelCategory` are `⊤ × Epi`. -/
@[simp, grind =] lemma typeProdModelCategory_fibrations :
    typeProdModelCategory.categoryWithFibrations.fibrations =
      (⊤ : MorphismProperty (Type 0)).prod (MorphismProperty.epimorphisms (Type 0)) := rfl

/-- The weak equivalences of `typeProdModelCategory` are `Iso × ⊤`. -/
@[simp, grind =] lemma typeProdModelCategory_weakEquivalences :
    typeProdModelCategory.categoryWithWeakEquivalences.weakEquivalences =
      (MorphismProperty.isomorphisms (Type 0)).prod ⊤ := rfl

section TypeProdWitnesses

attribute [local instance] typeProdModelCategory

/-- On `Type 0 × Type 0`, the weak equivalences, cofibrations, and fibrations of
`typeProdModelCategory` are pairwise distinct and each lies strictly between `⊥` and `⊤`. -/
theorem typeProd_classes_pairwise_ne_and_nontrivial :
    weakEquivalences (Type 0 × Type 0) ≠ cofibrations (Type 0 × Type 0) ∧
      weakEquivalences (Type 0 × Type 0) ≠ fibrations (Type 0 × Type 0) ∧
      cofibrations (Type 0 × Type 0) ≠ fibrations (Type 0 × Type 0) ∧
      ⊥ < weakEquivalences (Type 0 × Type 0) ∧ weakEquivalences (Type 0 × Type 0) < ⊤ ∧
      ⊥ < cofibrations (Type 0 × Type 0) ∧ cofibrations (Type 0 × Type 0) < ⊤ ∧
      ⊥ < fibrations (Type 0 × Type 0) ∧ fibrations (Type 0 × Type 0) < ⊤ := by
  let f₁ : (PEmpty, PUnit) ⟶ (PUnit, PUnit) := (↾PEmpty.elim, 𝟙 PUnit)
  let f₂ : (PUnit, PEmpty) ⟶ (PUnit, PUnit) := (𝟙 PUnit, ↾PEmpty.elim)
  let f₃ : (PUnit, Bool) ⟶ (PUnit, PUnit) := (𝟙 PUnit, ↾fun _ ↦ PUnit.unit)
  have hnotIso₁ : ¬ IsIso f₁.1 := fun h ↦ by
    obtain ⟨x, _⟩ := ((isIso_iff_bijective f₁.1).mp h).2 PUnit.unit; exact x.elim
  have hnotEpi₂ : ¬ Epi f₂.2 := fun h ↦ by
    obtain ⟨x, _⟩ := ((epi_iff_surjective f₂.2).mp h) PUnit.unit; exact x.elim
  have hnotMono₃ : ¬ Mono f₃.2 := fun h ↦
    Bool.noConfusion (((mono_iff_injective f₃.2).mp h) (a₁ := false) (a₂ := true) rfl)
  have hCof₁ : cofibrations (Type 0 × Type 0) f₁ := ⟨trivial, inferInstanceAs (Mono (𝟙 PUnit))⟩
  have hFib₁ : fibrations (Type 0 × Type 0) f₁ := ⟨trivial, inferInstanceAs (Epi (𝟙 PUnit))⟩
  have hCof₂ : cofibrations (Type 0 × Type 0) f₂ :=
    ⟨trivial, (mono_iff_injective _).mpr fun x ↦ x.elim⟩
  have hW_id : weakEquivalences (Type 0 × Type 0) (𝟙 (PUnit, PUnit)) :=
    ⟨inferInstanceAs (IsIso (𝟙 PUnit)), trivial⟩
  refine ⟨fun h ↦ hnotIso₁ (h.symm ▸ hCof₁).1, fun h ↦ hnotIso₁ (h.symm ▸ hFib₁).1,
    fun h ↦ hnotEpi₂ (h ▸ hCof₂).2,
    lt_of_le_of_ne bot_le fun h ↦ False.elim ((h ▸ hW_id : (⊥ : MorphismProperty _) _)),
    lt_of_le_of_ne le_top fun h ↦
      hnotIso₁ (h.symm ▸ (show (⊤ : MorphismProperty (Type 0 × Type 0)) f₁ from trivial)).1,
    lt_of_le_of_ne bot_le fun h ↦ False.elim ((h ▸ hCof₁ : (⊥ : MorphismProperty _) _)),
    lt_of_le_of_ne le_top fun h ↦
      hnotMono₃ (h.symm ▸ (show (⊤ : MorphismProperty (Type 0 × Type 0)) f₃ from trivial)).2,
    lt_of_le_of_ne bot_le fun h ↦ False.elim ((h ▸ hFib₁ : (⊥ : MorphismProperty _) _)),
    lt_of_le_of_ne le_top fun h ↦
      hnotEpi₂ (h.symm ▸ (show (⊤ : MorphismProperty (Type 0 × Type 0)) f₂ from trivial)).2⟩

private lemma not_cofibration_latchingMap_finTwoConstFalse :
    ¬ Cofibration (latchingMap (⊤ : MorphismProperty (Fin 2)) finTwoConstFalse 1) := by
  intro hB
  have hmono : Mono (latchingMap (⊤ : MorphismProperty (Fin 2)) finTwoConstFalse 1).2 := hB.mem.2
  let u₀ : LatchingCategory (⊤ : MorphismProperty (Fin 2)) (1 : Fin 2) :=
    ⟨Over.mk (homOfLE (by decide : (0 : Fin 2) ≤ 1)), trivial, fun hid ↦ by obtain ⟨_⟩ := hid⟩
  let g₁ : (PUnit, PUnit) ⟶ latchingObj ⊤ finTwoConstFalse 1 :=
    ((𝟙 PUnit, ↾fun _ : PUnit ↦ false) :
      (PUnit, PUnit) ⟶ (latchingDiagram ⊤ finTwoConstFalse 1).obj u₀) ≫
      colimit.ι (latchingDiagram ⊤ finTwoConstFalse 1) u₀
  let g₂ : (PUnit, PUnit) ⟶ latchingObj ⊤ finTwoConstFalse 1 :=
    ((𝟙 PUnit, ↾fun _ : PUnit ↦ true) :
      (PUnit, PUnit) ⟶ (latchingDiagram ⊤ finTwoConstFalse 1).obj u₀) ≫
      colimit.ι (latchingDiagram ⊤ finTwoConstFalse 1) u₀
  have hcomp₂ : g₁.2 ≫ (latchingMap ⊤ finTwoConstFalse 1).2 =
      g₂.2 ≫ (latchingMap ⊤ finTwoConstFalse 1).2 := by
    change (g₁ ≫ latchingMap ⊤ finTwoConstFalse 1).2 = (g₂ ≫ latchingMap ⊤ finTwoConstFalse 1).2
    dsimp only [g₁, g₂]; rw [Category.assoc, Category.assoc, ι_latchingMap]
    have h01 : u₀.obj.left ≠ 1 := by decide
    dsimp [finTwoConstFalse]; simp only [h01, ↓reduceIte]; rfl
  have hg₂ : g₁.2 = g₂.2 := (cancel_mono (latchingMap ⊤ finTwoConstFalse 1).2).mp hcomp₂
  let ret : latchingObj ⊤ finTwoConstFalse 1 ⟶ (PUnit, Bool) :=
    colimit.desc (latchingDiagram ⊤ finTwoConstFalse 1) ⟨(PUnit, Bool),
      { app := fun _ ↦ 𝟙 (PUnit, Bool)
        naturality := fun u₁ u₂ _ ↦ by
          have hlt₁ : u₁.obj.left.val < 1 := by
            simpa using (ReedyStructure.fin 2).latching_deg_lt u₁
          have hlt₂ : u₂.obj.left.val < 1 := by
            simpa using (ReedyStructure.fin 2).latching_deg_lt u₂
          have heq12 : u₁.obj.left = u₂.obj.left := Fin.ext (by omega)
          dsimp [finTwoConstFalse]; simp only [heq12, ↓reduceIte] }⟩
  have hr₁ : g₁.2 ≫ ret.2 = ↾fun _ : PUnit ↦ false := by
    change (g₁ ≫ ret).2 = _; dsimp only [g₁, ret]; rw [Category.assoc, colimit.ι_desc]; rfl
  have hr₂ : g₂.2 ≫ ret.2 = ↾fun _ : PUnit ↦ true := by
    change (g₂ ≫ ret).2 = _; dsimp only [g₂, ret]; rw [Category.assoc, colimit.ι_desc]; rfl
  exact Bool.noConfusion
    (ConcreteCategory.congr_hom (hr₁.symm.trans ((congrArg (· ≫ ret.2) hg₂).trans hr₂)) PUnit.unit)

private lemma not_fibration_matchingMap_finTwoConstFalse :
    ¬ Fibration (matchingMap (⊤ : MorphismProperty (Fin 2)) finTwoConstFalse 0) := by
  intro hY
  have hepi : Epi (matchingMap (⊤ : MorphismProperty (Fin 2)) finTwoConstFalse 0).2 := hY.mem.2
  let v₀ : MatchingCategory (⊤ : MorphismProperty (Fin 2)) (0 : Fin 2) :=
    ⟨Under.mk (homOfLE (by decide : (0 : Fin 2) ≤ 1)), trivial, fun hid ↦ by obtain ⟨_⟩ := hid⟩
  have hv_eq (v : MatchingCategory (⊤ : MorphismProperty (Fin 2)) (0 : Fin 2)) :
      v.obj.right = 1 := by
    have hlt := ReedyStructure.finTwoInv.matching_deg_lt v
    have hv := v.obj.right.isLt
    change 1 - v.obj.right.val < 1 - 0 at hlt; exact Fin.ext (by omega)
  let z : (PUnit, PUnit) ⟶ matchingObj ⊤ finTwoConstFalse 0 :=
    limit.lift (matchingDiagram ⊤ finTwoConstFalse 0) ⟨(PUnit, PUnit),
      { app := fun _ ↦ (𝟙 PUnit, ↾fun _ ↦ true)
        naturality := fun u₁ u₂ _ ↦ by
          have heq12 : u₁.obj.right = u₂.obj.right := (hv_eq u₁).trans (hv_eq u₂).symm
          dsimp [finTwoConstFalse]; simp only [heq12, ↓reduceIte]
          exact CategoryTheory.Prod.hom_ext (by simp) (by simp) }⟩
  obtain ⟨b, hb⟩ := ((epi_iff_surjective _).mp hepi) (z.2 PUnit.unit)
  have hcomp_b :
      ((matchingMap ⊤ finTwoConstFalse 0 ≫
        limit.π (matchingDiagram ⊤ finTwoConstFalse 0) v₀).2) b =
      ((z ≫ limit.π (matchingDiagram ⊤ finTwoConstFalse 0) v₀).2) PUnit.unit :=
    congrArg (⇑(limit.π (matchingDiagram ⊤ finTwoConstFalse 0) v₀).2) hb
  rw [matchingMap_π, limit.lift_π] at hcomp_b
  have h01 : (0 : Fin 2) ≠ v₀.obj.right := by decide
  dsimp [finTwoConstFalse] at hcomp_b; simp only [h01, ↓reduceIte] at hcomp_b
  exact Bool.noConfusion hcomp_b

/-- Over `Fin 2` equipped with its direct Reedy structure `ReedyStructure.fin 2` (`W₂ = ⊤`), Reedy
cofibrations on `Fin 2 ⥤ Type 0 × Type 0` are strictly contained in levelwise cofibrations. -/
theorem reedyLeft_typeProd_lt_functorCategory_fin_two :
    reedyLeft (⊤ : MorphismProperty (Fin 2))
        typeProdModelCategory.categoryWithCofibrations.cofibrations <
      typeProdModelCategory.categoryWithCofibrations.cofibrations.functorCategory (Fin 2) := by
  refine lt_of_le_of_ne
    ((ReedyStructure.fin 2).reedyLeft_le_functorCategory
      (cofibrations (Type 0 × Type 0)) (trivialFibrations (Type 0 × Type 0)))
    fun heq ↦ not_cofibration_latchingMap_finTwoConstFalse ?_
  have hlev : (cofibrations (Type 0 × Type 0)).functorCategory (Fin 2)
      (initial.to finTwoConstFalse) := fun j ↦ by
    have hIj : IsInitial ((⊥_ (Fin 2 ⥤ Type 0 × Type 0)).obj j) :=
      initialIsInitial.isInitialObj ((evaluation (Fin 2) (Type 0 × Type 0)).obj j)
    exact ⟨trivial, (mono_iff_injective _).mpr fun y _ _ ↦ ((hIj.to (PUnit, PEmpty)).2 y).elim⟩
  have hreedy : reedyLeft (⊤ : MorphismProperty (Fin 2)) (cofibrations (Type 0 × Type 0))
      (initial.to finTwoConstFalse) := heq.symm ▸ hlev
  exact (cofibration_iff _).mpr
    (((reedyLeft_initial_to_iff (⊤ : MorphismProperty (Fin 2))
      (cofibrations (Type 0 × Type 0)) finTwoConstFalse).mp hreedy) 1)

/-- Over `Fin 2` equipped with its inverse Reedy structure `ReedyStructure.finTwoInv` (`W₁ = ⊤`),
Reedy fibrations on `Fin 2 ⥤ Type 0 × Type 0` are strictly contained in levelwise fibrations. -/
theorem reedyRight_typeProd_lt_functorCategory_fin_two :
    reedyRight (⊤ : MorphismProperty (Fin 2))
        typeProdModelCategory.categoryWithFibrations.fibrations <
      typeProdModelCategory.categoryWithFibrations.fibrations.functorCategory (Fin 2) := by
  refine lt_of_le_of_ne
    (ReedyStructure.finTwoInv.reedyRight_le_functorCategory
      (trivialCofibrations (Type 0 × Type 0)) (fibrations (Type 0 × Type 0)))
    fun heq ↦ not_fibration_matchingMap_finTwoConstFalse ?_
  have hlev : (fibrations (Type 0 × Type 0)).functorCategory (Fin 2)
      (terminal.from finTwoConstFalse) := fun j ↦ by
    have hTj : IsTerminal ((⊤_ (Fin 2 ⥤ Type 0 × Type 0)).obj j) :=
      terminalIsTerminal.isTerminalObj ((evaluation (Fin 2) (Type 0 × Type 0)).obj j)
    refine ⟨trivial, (epi_iff_surjective _).mpr fun z ↦ ⟨false, ?_⟩⟩
    let m₁ : (PUnit, PUnit) ⟶ (⊤_ (Fin 2 ⥤ Type 0 × Type 0)).obj j :=
      (↾fun _ ↦ (((terminal.from finTwoConstFalse).app j).1 PUnit.unit),
       ↾fun _ ↦ (((terminal.from finTwoConstFalse).app j).2 false))
    let m₂ : (PUnit, PUnit) ⟶ (⊤_ (Fin 2 ⥤ Type 0 × Type 0)).obj j :=
      (↾fun _ ↦ (((terminal.from finTwoConstFalse).app j).1 PUnit.unit), ↾fun _ ↦ z)
    exact ConcreteCategory.congr_hom (congrArg _root_.Prod.snd (hTj.hom_ext m₁ m₂)) PUnit.unit
  have hreedy : reedyRight (⊤ : MorphismProperty (Fin 2)) (fibrations (Type 0 × Type 0))
      (terminal.from finTwoConstFalse) := heq.symm ▸ hlev
  exact (fibration_iff _).mpr
    (((reedyRight_terminal_from_iff (⊤ : MorphismProperty (Fin 2))
      (fibrations (Type 0 × Type 0)) finTwoConstFalse).mp hreedy) 0)

/-- Domain-authentic `[Nontrivial]` positive and negative witnesses for Reedy cofibrancy on
`Fin 2 ⥤ Type 0 × Type 0` under `ReedyStructure.fin 2`. -/
theorem exists_fin_two_reedy_cofibrant_and_not_cofibrant :
    let m := (ReedyStructure.fin 2).modelCategory (Type 0 × Type 0)
    Nontrivial (Fin 2 ⥤ Type 0 × Type 0) ∧
      (∃ A : Fin 2 ⥤ Type 0 × Type 0, @IsCofibrant _ _ m.categoryWithCofibrations _ A) ∧
      (∃ B : Fin 2 ⥤ Type 0 × Type 0, ¬ @IsCofibrant _ _ m.categoryWithCofibrations _ B) := by
  let A : Fin 2 ⥤ Type 0 × Type 0 := (Functor.const (Fin 2)).obj (PUnit, Bool)
  refine ⟨⟨(Functor.const (Fin 2)).obj (PEmpty, PUnit), A, fun h ↦ PEmpty.elim
      (cast (congrArg (fun F : Fin 2 ⥤ Type 0 × Type 0 ↦ (F.obj 0).1) h).symm PUnit.unit)⟩,
    ⟨A, ?_⟩, ⟨finTwoConstFalse, ?_⟩⟩
  · rw [@isCofibrant_reedy_iff _ _ _ _ (⊤ : MorphismProperty (Fin 2)) _ _ _ _ _
      (reedyCategoryWithCofibrations ⊤ (Type 0 × Type 0)) rfl]
    intro x; fin_cases x
    · have : IsEmpty (LatchingCategory (⊤ : MorphismProperty (Fin 2)) (0 : Fin 2)) :=
        (ReedyStructure.fin 2).isEmpty_latchingCategory_of_deg_eq_bot rfl
      have hIL := isInitialLatchingObj (⊤ : MorphismProperty (Fin 2)) A (0 : Fin 2)
      exact ⟨⟨trivial, (mono_iff_injective _).mpr fun y _ _ ↦ ((hIL.to (PUnit, PEmpty)).2 y).elim⟩⟩
    · let u₀ : LatchingCategory (⊤ : MorphismProperty (Fin 2)) (1 : Fin 2) :=
        ⟨Over.mk (homOfLE (by decide : (0 : Fin 2) ≤ 1)), trivial, fun hid ↦ by obtain ⟨_⟩ := hid⟩
      have hu_eq (u : LatchingCategory (⊤ : MorphismProperty (Fin 2)) (1 : Fin 2)) : u = u₀ := by
        have hlt : u.obj.left.val < 1 := by simpa using (ReedyStructure.fin 2).latching_deg_lt u
        have hu0 : u.obj.left = 0 := Fin.ext (by omega)
        apply ObjectProperty.FullSubcategory.ext
        cases u with | mk obj prop => cases obj with | mk left right hom =>
        cases right; dsimp at hu0; subst hu0; congr
      have hsplit : colimit.ι (latchingDiagram ⊤ A 1) u₀ ≫ latchingMap ⊤ A 1 = 𝟙 (PUnit, Bool) :=
        ι_latchingMap ⊤ A 1 u₀
      have : IsIso (latchingMap ⊤ A 1) :=
        ⟨⟨colimit.ι (latchingDiagram ⊤ A 1) u₀, latchingObj_hom_ext ⊤ A 1 fun u ↦ by
            rw [hu_eq u, ← Category.assoc, hsplit]
            exact CategoryTheory.Prod.hom_ext (by simp) (by simp), hsplit⟩⟩
      have : IsIso ((CategoryTheory.Prod.snd (Type 0) (Type 0)).map (latchingMap ⊤ A 1)) :=
        inferInstance
      exact ⟨⟨trivial, inferInstanceAs
        (Mono ((CategoryTheory.Prod.snd (Type 0) (Type 0)).map (latchingMap ⊤ A 1)))⟩⟩
  · rw [@isCofibrant_reedy_iff _ _ _ _ (⊤ : MorphismProperty (Fin 2)) _ _ _ _ _
      (reedyCategoryWithCofibrations ⊤ (Type 0 × Type 0)) rfl]
    exact fun hB ↦ not_cofibration_latchingMap_finTwoConstFalse (hB 1)

/-- Domain-authentic `[Nontrivial]` positive and negative witnesses for Reedy fibrancy on
`Fin 2 ⥤ Type 0 × Type 0` under `ReedyStructure.finTwoInv`. -/
theorem exists_fin_two_reedy_fibrant_and_not_fibrant :
    let m := ReedyStructure.finTwoInv.modelCategory (Type 0 × Type 0)
    Nontrivial (Fin 2 ⥤ Type 0 × Type 0) ∧
      (∃ X : Fin 2 ⥤ Type 0 × Type 0, @IsFibrant _ _ m.categoryWithFibrations _ X) ∧
      (∃ Y : Fin 2 ⥤ Type 0 × Type 0, ¬ @IsFibrant _ _ m.categoryWithFibrations _ Y) := by
  let X : Fin 2 ⥤ Type 0 × Type 0 := (Functor.const (Fin 2)).obj (PUnit, Bool)
  refine ⟨⟨(Functor.const (Fin 2)).obj (PEmpty, PUnit), X, fun h ↦ PEmpty.elim
      (cast (congrArg (fun F : Fin 2 ⥤ Type 0 × Type 0 ↦ (F.obj 0).1) h).symm PUnit.unit)⟩,
    ⟨X, ?_⟩, ⟨finTwoConstFalse, ?_⟩⟩
  · rw [@isFibrant_reedy_iff _ _ _ _ (⊤ : MorphismProperty (Fin 2)) _ _ _ _ _
      (reedyCategoryWithFibrations ⊤ (Type 0 × Type 0)) rfl]
    intro x; fin_cases x
    · let v₀ : MatchingCategory (⊤ : MorphismProperty (Fin 2)) (0 : Fin 2) :=
        ⟨Under.mk (homOfLE (by decide : (0 : Fin 2) ≤ 1)), trivial, fun hid ↦ by obtain ⟨_⟩ := hid⟩
      have hv_eq (v : MatchingCategory (⊤ : MorphismProperty (Fin 2)) (0 : Fin 2)) : v = v₀ := by
        have hlt := ReedyStructure.finTwoInv.matching_deg_lt v
        have hv := v.obj.right.isLt
        change 1 - v.obj.right.val < 1 - 0 at hlt
        have hv1 : v.obj.right = 1 := Fin.ext (by omega)
        apply ObjectProperty.FullSubcategory.ext
        cases v with | mk obj prop => cases obj with | mk left right hom =>
        cases left; dsimp at hv1; subst hv1; congr
      have hsplit : matchingMap ⊤ X 0 ≫ limit.π (matchingDiagram ⊤ X 0) v₀ = 𝟙 (PUnit, Bool) :=
        matchingMap_π ⊤ X 0 v₀
      have : IsIso (matchingMap ⊤ X 0) :=
        ⟨⟨limit.π (matchingDiagram ⊤ X 0) v₀, hsplit, matchingObj_hom_ext ⊤ X 0 fun v ↦ by
            rw [hv_eq v, Category.assoc, hsplit]
            exact CategoryTheory.Prod.hom_ext (by simp) (by simp)⟩⟩
      have : IsIso ((CategoryTheory.Prod.snd (Type 0) (Type 0)).map (matchingMap ⊤ X 0)) :=
        inferInstance
      exact ⟨⟨trivial, inferInstanceAs
        (Epi ((CategoryTheory.Prod.snd (Type 0) (Type 0)).map (matchingMap ⊤ X 0)))⟩⟩
    · have : IsEmpty (MatchingCategory (⊤ : MorphismProperty (Fin 2)) (1 : Fin 2)) :=
        ReedyStructure.finTwoInv.isEmpty_matchingCategory_of_deg_eq_bot rfl
      have hTM := isTerminalMatchingObj (⊤ : MorphismProperty (Fin 2)) X (1 : Fin 2)
      refine ⟨⟨trivial, (epi_iff_surjective _).mpr fun z ↦ ⟨false, ?_⟩⟩⟩
      let m₁ : (PUnit, PUnit) ⟶ matchingObj ⊤ X 1 :=
        (↾fun _ ↦ ((matchingMap ⊤ X 1).1 PUnit.unit), ↾fun _ ↦ (matchingMap ⊤ X 1).2 false)
      let m₂ : (PUnit, PUnit) ⟶ matchingObj ⊤ X 1 :=
        (↾fun _ ↦ ((matchingMap ⊤ X 1).1 PUnit.unit), ↾fun _ ↦ z)
      exact ConcreteCategory.congr_hom (congrArg _root_.Prod.snd (hTM.hom_ext m₁ m₂)) PUnit.unit
  · rw [@isFibrant_reedy_iff _ _ _ _ (⊤ : MorphismProperty (Fin 2)) _ _ _ _ _
      (reedyCategoryWithFibrations ⊤ (Type 0 × Type 0)) rfl]
    exact fun hY ↦ not_fibration_matchingMap_finTwoConstFalse (hY 0)

end TypeProdWitnesses

/-- Existential summary of walking-arrow strictness: there exists a bicomplete `[Nontrivial]`
closed model category `D` whose weak equivalences, cofibrations, and fibrations are pairwise
distinct and nontrivial (`⊥ < P` and `P < ⊤`), and for which over `Fin 2` both
`reedyLeft ⊤ (cofibrations D) < (cofibrations D).functorCategory (Fin 2)` and
`reedyRight ⊤ (fibrations D) < (fibrations D).functorCategory (Fin 2)` hold. -/
theorem exists_bicomplete_modelCategory_strict_reedy_fin_two :
    ∃ (D : Type 1) (instCat : LargeCategory D) (instMod : ModelCategory D),
      @HasLimits D instCat ∧ @HasColimits D instCat ∧ Nontrivial D ∧
        instMod.categoryWithWeakEquivalences.weakEquivalences ≠
          instMod.categoryWithCofibrations.cofibrations ∧
        instMod.categoryWithWeakEquivalences.weakEquivalences ≠
          instMod.categoryWithFibrations.fibrations ∧
        instMod.categoryWithCofibrations.cofibrations ≠
          instMod.categoryWithFibrations.fibrations ∧
        ⊥ < weakEquivalences D ∧ weakEquivalences D < ⊤ ∧
        ⊥ < cofibrations D ∧ cofibrations D < ⊤ ∧
        ⊥ < fibrations D ∧ fibrations D < ⊤ ∧
        reedyLeft (⊤ : MorphismProperty (Fin 2)) (cofibrations D) <
          (cofibrations D).functorCategory (Fin 2) ∧
        reedyRight (⊤ : MorphismProperty (Fin 2)) (fibrations D) <
          (fibrations D).functorCategory (Fin 2) := by
  obtain ⟨hWC, hWF, hCF, hbW, hWt, hbC, hCt, hbF, hFt⟩ :=
    typeProd_classes_pairwise_ne_and_nontrivial
  exact ⟨Type 0 × Type 0, inferInstance, typeProdModelCategory, inferInstance, inferInstance,
    ⟨(PEmpty, PUnit), (PUnit, PUnit), fun h ↦
      PEmpty.elim (cast (congrArg Prod.fst h).symm PUnit.unit)⟩,
    hWC, hWF, hCF, hbW, hWt, hbC, hCt, hbF, hFt,
    reedyLeft_typeProd_lt_functorCategory_fin_two,
    reedyRight_typeProd_lt_functorCategory_fin_two⟩

end PrivateProdPrerequisites

end SimplicialAndStrictness

end HomotopicalAlgebra
