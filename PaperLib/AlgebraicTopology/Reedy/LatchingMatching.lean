module

public import PaperLib.AlgebraicTopology.Reedy.Constructions

import PaperLib.AlgebraicTopology.Reedy.Orthogonal
import Mathlib.Basic.Finite.Sigma

/-!
# Latching and Matching Categories, Objects, and Relative Morphisms

This module develops latching and matching indexing categories, functorial latching and matching
objects and morphisms, relative latching and matching morphisms, arrow-category functors,
direct/inverse slice inheritance, iterated latching and matching equivalences, boundary
degeneracies, and simplicial local finiteness associated with morphism classes and Reedy structures
on a category `C`.

## Main declarations
- `HomotopicalAlgebra.latchingObjProp`, `HomotopicalAlgebra.LatchingCategory`,
  `HomotopicalAlgebra.latchingProj`, `HomotopicalAlgebra.matchingObjProp`,
  `HomotopicalAlgebra.MatchingCategory`, `HomotopicalAlgebra.matchingProj`:
  full subcategories of `Over x` and `Under x` spanned by non-identity morphisms in `W₂` and `W₁`.
- `HomotopicalAlgebra.mem_latchingObjProp_iff_deg_lt`,
  `HomotopicalAlgebra.ReedyStructure.latchingDirectStructure`,
  `HomotopicalAlgebra.mem_matchingObjProp_iff_deg_lt`,
  `HomotopicalAlgebra.ReedyStructure.matchingInverseStructure`,
  `HomotopicalAlgebra.latchingOpEquivalence`, `HomotopicalAlgebra.matchingOpEquivalence`:
  degree characterizations, direct/inverse slice structures, and opposite-category equivalences.
- `HomotopicalAlgebra.ReedyStructure.iteratedLatchingEquivalence`,
  `HomotopicalAlgebra.ReedyStructure.hasColimitsOfShape_iteratedLatching`,
  `HomotopicalAlgebra.ReedyStructure.iteratedMatchingEquivalence`,
  `HomotopicalAlgebra.ReedyStructure.hasLimitsOfShape_iteratedMatching`:
  iterated latching/matching equivalences and transfer of (co)limit existence.
- `HomotopicalAlgebra.latchingDiagram`, `HomotopicalAlgebra.latchingObj`,
  `HomotopicalAlgebra.latchingMap`, `HomotopicalAlgebra.latchingObjMap`,
  `HomotopicalAlgebra.relativeLatchingObj`, `HomotopicalAlgebra.relativeLatchingMap`,
  `HomotopicalAlgebra.relativeLatchingArrowFunctor`, `HomotopicalAlgebra.matchingDiagram`,
  `HomotopicalAlgebra.matchingObj`, `HomotopicalAlgebra.matchingMap`,
  `HomotopicalAlgebra.matchingObjMap`, `HomotopicalAlgebra.relativeMatchingObj`,
  `HomotopicalAlgebra.relativeMatchingMap`, `HomotopicalAlgebra.relativeMatchingArrowFunctor`:
  latching/matching objects, canonical and relative morphisms, and `Arrow (C ⥤ D) ⥤ Arrow D`.
- `HomotopicalAlgebra.isInitialLatchingObj`, `HomotopicalAlgebra.relativeLatchingArrowIsoOfIsEmpty`,
  `HomotopicalAlgebra.isTerminalMatchingObj`,
  `HomotopicalAlgebra.relativeMatchingArrowIsoOfIsEmpty`,
  `HomotopicalAlgebra.ReedyStructure.relativeLatchingArrowIsoIterated`,
  `HomotopicalAlgebra.ReedyStructure.relativeMatchingArrowIsoIterated`:
  boundary arrow isomorphisms over empty indexing categories and iterated arrow isomorphisms.
- `SimplexCategory.instFinCategoryLatching`, `SimplexCategory.instFinCategoryMatching`,
  `SimplexCategory.instFinCategoryOpLatching`, `SimplexCategory.instFinCategoryOpMatching`,
  `SimplexCategory.latching_matching_dichotomy`: local finiteness and `[Nontrivial]` dichotomy.
-/

open CategoryTheory Limits Opposite

private lemma eq_of_identities_aux {C : Type*} [Category* C] {X Y : C} {f : X ⟶ Y}
    (hf : MorphismProperty.identities C f) : X = Y := by obtain ⟨_⟩ := hf; rfl

private lemma over_eq_of_left_eq {C : Type*} [Category* C] {x : C} {f g : Over x}
    (hobj : f.left = g.left) (hhom : eqToHom hobj ≫ g.hom = f.hom) : f = g := by
  obtain ⟨fl, ⟨⟨⟩⟩, fh⟩ := f; obtain ⟨gl, ⟨⟨⟩⟩, gh⟩ := g; change fl = gl at hobj; subst hobj
  obtain rfl : gh = fh := by simpa using hhom
  rfl

private lemma under_eq_of_right_eq {C : Type*} [Category* C] {x : C} {f g : Under x}
    (hobj : f.right = g.right) (hhom : f.hom ≫ eqToHom hobj = g.hom) : f = g := by
  obtain ⟨⟨⟨⟩⟩, fr, fh⟩ := f; obtain ⟨⟨⟨⟩⟩, gr, gh⟩ := g; change fr = gr at hobj; subst hobj
  obtain rfl : fh = gh := by simpa using hhom
  rfl

private lemma sigma_snd_eqToHom {n : ℕ} {P : Fin n → SimplexCategory} {x : SimplexCategory}
    {a b : Σ k : Fin n, (P k ⟶ x)} (hab : a = b) :
    eqToHom (congrArg (fun s ↦ P s.1) hab.symm) ≫ a.2 = b.2 := by cases hab; simp

private lemma sigma_snd_comp_eqToHom {n : ℕ} {P : Fin n → SimplexCategory} {x : SimplexCategory}
    {a b : Σ k : Fin n, (x ⟶ P k)} (hab : a = b) :
    a.2 ≫ eqToHom (congrArg (fun s ↦ P s.1) hab) = b.2 := by cases hab; simp

private lemma unop_eqToHom {C : Type*} [Category* C] {a b : Cᵒᵖ} (h : a = b) :
    (eqToHom h).unop = eqToHom (congrArg Opposite.unop h.symm) := by cases h; rfl

@[expose] public section

namespace HomotopicalAlgebra

universe v₁ u₁ v₂ u₂

/-! ### Latching and matching indexing categories -/

section IndexingCategories

variable {C : Type u₁} [Category.{v₁} C]

/-- The object predicate on `Over x` selecting non-identity morphisms in `W₂` with target `x`. -/
def latchingObjProp (W₂ : MorphismProperty C) (x : C) : ObjectProperty (Over x) :=
  fun f ↦ W₂ f.hom ∧ ¬ MorphismProperty.identities C f.hom

/-- Unfolding equation for `latchingObjProp`. -/
lemma latchingObjProp_def (W₂ : MorphismProperty C) (x : C) :
    latchingObjProp W₂ x = fun f ↦ W₂ f.hom ∧ ¬ MorphismProperty.identities C f.hom := rfl

/-- Membership in `latchingObjProp W₂ x` characterizes non-identity morphisms in `W₂` into `x`. -/
@[simp, grind =] lemma mem_latchingObjProp_iff (W₂ : MorphismProperty C) (x : C) (f : Over x) :
    latchingObjProp W₂ x f ↔ W₂ f.hom ∧ ¬ MorphismProperty.identities C f.hom := .rfl

/-- The latching category `∂(W₂ / x)` of non-identity morphisms in `W₂` into `x`. -/
abbrev LatchingCategory (W₂ : MorphismProperty C) (x : C) :=
  (latchingObjProp W₂ x).FullSubcategory

/-- The forgetful projection `LatchingCategory W₂ x ⥤ C` sending `(z, m : z ⟶ x)` to `z`. -/
@[reducible] def latchingProj (W₂ : MorphismProperty C) (x : C) : LatchingCategory W₂ x ⥤ C :=
  (latchingObjProp W₂ x).ι ⋙ Over.forget x

/-- Unfolding equation for `latchingProj`. -/
lemma latchingProj_def (W₂ : MorphismProperty C) (x : C) :
    latchingProj W₂ x = (latchingObjProp W₂ x).ι ⋙ Over.forget x := rfl

/-- Action of `latchingProj W₂ x` on objects. -/
@[simp] lemma latchingProj_obj (W₂ : MorphismProperty C) (x : C) (u : LatchingCategory W₂ x) :
    (latchingProj W₂ x).obj u = u.obj.left := rfl

/-- Action of `latchingProj W₂ x` on morphisms. -/
@[simp] lemma latchingProj_map (W₂ : MorphismProperty C) (x : C)
    {u v : LatchingCategory W₂ x} (k : u ⟶ v) : (latchingProj W₂ x).map k = k.hom.left := rfl

/-- The object predicate on `Under x` selecting non-identity morphisms in `W₁` with source `x`. -/
def matchingObjProp (W₁ : MorphismProperty C) (x : C) : ObjectProperty (Under x) :=
  fun f ↦ W₁ f.hom ∧ ¬ MorphismProperty.identities C f.hom

/-- Unfolding equation for `matchingObjProp`. -/
lemma matchingObjProp_def (W₁ : MorphismProperty C) (x : C) :
    matchingObjProp W₁ x = fun f ↦ W₁ f.hom ∧ ¬ MorphismProperty.identities C f.hom := rfl

/-- Membership in `matchingObjProp W₁ x` characterizes non-identity morphisms in `W₁` out of `x`.
-/
@[simp, grind =] lemma mem_matchingObjProp_iff (W₁ : MorphismProperty C) (x : C) (f : Under x) :
    matchingObjProp W₁ x f ↔ W₁ f.hom ∧ ¬ MorphismProperty.identities C f.hom := .rfl

/-- The matching category `∂(x \ W₁)` of non-identity morphisms in `W₁` out of `x`. -/
abbrev MatchingCategory (W₁ : MorphismProperty C) (x : C) :=
  (matchingObjProp W₁ x).FullSubcategory

/-- The forgetful projection `MatchingCategory W₁ x ⥤ C` sending `(z, e : x ⟶ z)` to `z`. -/
@[reducible] def matchingProj (W₁ : MorphismProperty C) (x : C) : MatchingCategory W₁ x ⥤ C :=
  (matchingObjProp W₁ x).ι ⋙ Under.forget x

/-- Unfolding equation for `matchingProj`. -/
lemma matchingProj_def (W₁ : MorphismProperty C) (x : C) :
    matchingProj W₁ x = (matchingObjProp W₁ x).ι ⋙ Under.forget x := rfl

/-- Action of `matchingProj W₁ x` on objects. -/
@[simp] lemma matchingProj_obj (W₁ : MorphismProperty C) (x : C) (u : MatchingCategory W₁ x) :
    (matchingProj W₁ x).obj u = u.obj.right := rfl

/-- Action of `matchingProj W₁ x` on morphisms. -/
@[simp] lemma matchingProj_map (W₁ : MorphismProperty C) (x : C)
    {u v : MatchingCategory W₁ x} (k : u ⟶ v) : (matchingProj W₁ x).map k = k.hom.right := rfl

/-- Equivalence `LatchingCategory W₁.op (op x) ≌ (MatchingCategory W₁ x)ᵒᵖ`. -/
@[simps]
def latchingOpEquivalence (W₁ : MorphismProperty C) (x : C) :
    LatchingCategory W₁.op (op x) ≌ (MatchingCategory W₁ x)ᵒᵖ where
  functor :=
    { obj := fun u ↦ op ⟨Under.mk u.obj.hom.unop, u.property.1,
        by simpa [MorphismProperty.identities_op_iff] using u.property.2⟩
      map := fun k ↦ (ObjectProperty.homMk
        (Under.homMk k.hom.left.unop (by dsimp; rw [← unop_comp, Over.w k.hom]))).op }
  inverse :=
    { obj := fun v ↦ ⟨Over.mk v.unop.obj.hom.op, v.unop.property.1,
        by simpa [MorphismProperty.identities_op_iff] using v.unop.property.2⟩
      map := fun k ↦ ObjectProperty.homMk
        (Over.homMk k.unop.hom.right.op (by dsimp; rw [← Under.w k.unop.hom, op_comp])) }
  unitIso := NatIso.ofComponents (fun _ ↦
    (latchingObjProp W₁.op (op x)).isoMk (Over.isoMk (Iso.refl _) (by simp)))
  counitIso := NatIso.ofComponents (fun _ ↦
    ((matchingObjProp W₁ x).isoMk (Under.isoMk (Iso.refl _) (by simp))).op)

/-- Equivalence `MatchingCategory W₂.op (op x) ≌ (LatchingCategory W₂ x)ᵒᵖ`. -/
@[simps]
def matchingOpEquivalence (W₂ : MorphismProperty C) (x : C) :
    MatchingCategory W₂.op (op x) ≌ (LatchingCategory W₂ x)ᵒᵖ where
  functor :=
    { obj := fun u ↦ op ⟨Over.mk u.obj.hom.unop, u.property.1,
        by simpa [MorphismProperty.identities_op_iff] using u.property.2⟩
      map := fun k ↦ (ObjectProperty.homMk
        (Over.homMk k.hom.right.unop (by dsimp; rw [← unop_comp, Under.w k.hom]))).op }
  inverse :=
    { obj := fun v ↦ ⟨Under.mk v.unop.obj.hom.op, v.unop.property.1,
        by simpa [MorphismProperty.identities_op_iff] using v.unop.property.2⟩
      map := fun k ↦ ObjectProperty.homMk
        (Under.homMk k.unop.hom.left.op (by dsimp; rw [← Over.w k.unop.hom, op_comp])) }
  unitIso := NatIso.ofComponents (fun _ ↦
    (matchingObjProp W₂.op (op x)).isoMk (Under.isoMk (Iso.refl _) (by simp)))
  counitIso := NatIso.ofComponents (fun _ ↦
    ((latchingObjProp W₂ x).isoMk (Over.isoMk (Iso.refl _) (by simp))).op)

/-- When the direct class is `MorphismProperty.identities C`, every latching category is empty. -/
instance instIsEmptyLatchingCategoryIdentities (x : C) :
    IsEmpty (LatchingCategory (MorphismProperty.identities C) x) :=
  ⟨fun u ↦ u.property.2 u.property.1⟩

/-- When the inverse class is `MorphismProperty.identities C`, every matching category is empty. -/
instance instIsEmptyMatchingCategoryIdentities (x : C) :
    IsEmpty (MatchingCategory (MorphismProperty.identities C) x) :=
  ⟨fun u ↦ u.property.2 u.property.1⟩

end IndexingCategories

/-! ### Direct and inverse inheritance, iterated slices, and Reedy emptiness -/

section ReedySlice

variable {C : Type u₁} [Category.{v₁} C]
  {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
  {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]

/-- For `f : Over x` with `f.hom ∈ W₂`, `latchingObjProp W₂ x f ↔ r.deg f.left < r.deg x`. -/
theorem mem_latchingObjProp_iff_deg_lt (r : ReedyStructure W₁ W₂ α) {x : C} {f : Over x}
    (hf : W₂ f.hom) : latchingObjProp W₂ x f ↔ r.deg f.left < r.deg x :=
  ⟨fun h ↦ r.lt₂ f.hom hf h.2,
    fun hlt ↦ ⟨hf, fun hid ↦ lt_irrefl _ ((eq_of_identities_aux hid) ▸ hlt)⟩⟩

/-- For `f : Under x` with `f.hom ∈ W₁`, `matchingObjProp W₁ x f ↔ r.deg f.right < r.deg x`. -/
theorem mem_matchingObjProp_iff_deg_lt (r : ReedyStructure W₁ W₂ α) {x : C} {f : Under x}
    (hf : W₁ f.hom) : matchingObjProp W₁ x f ↔ r.deg f.right < r.deg x :=
  ⟨fun h ↦ r.lt₁ f.hom hf h.2,
    fun hlt ↦ ⟨hf, fun hid ↦ lt_irrefl _ ((eq_of_identities_aux hid).symm ▸ hlt)⟩⟩

namespace ReedyStructure

/-- Every object `u` of `LatchingCategory W₂ x` has degree strictly below `r.deg x`. -/
theorem latching_deg_lt (r : ReedyStructure W₁ W₂ α) {x : C} (u : LatchingCategory W₂ x) :
    r.deg u.obj.left < r.deg x := (mem_latchingObjProp_iff_deg_lt r u.property.1).mp u.property

/-- Every morphism `k : u ⟶ v` in `LatchingCategory W₂ x` projects to a direct morphism in `W₂`. -/
theorem latching_hom_prop₂ (r : ReedyStructure W₁ W₂ α) {x : C}
    {u v : LatchingCategory W₂ x} (k : u ⟶ v) : W₂ k.hom.left :=
  r.prop₂_of_comp_right v.property.1 ((Over.w k.hom).symm ▸ u.property.1)

/-- Direct structure on `LatchingCategory W₂ x` inherited from `r` (`deg u := r.deg u.obj.left`). -/
@[simps]
def latchingDirectStructure (r : ReedyStructure W₁ W₂ α) (x : C) :
    DirectStructure (LatchingCategory W₂ x) α where
  deg u := r.deg u.obj.left
  lt k hk := r.lt₂ k.hom.left (r.latching_hom_prop₂ k)
    (by simpa [MorphismProperty.identities_fullSubcategory_iff,
      MorphismProperty.identities_over_iff] using hk)

/-- Every object `u` of `MatchingCategory W₁ x` has degree strictly below `r.deg x`. -/
theorem matching_deg_lt (r : ReedyStructure W₁ W₂ α) {x : C} (u : MatchingCategory W₁ x) :
    r.deg u.obj.right < r.deg x := (mem_matchingObjProp_iff_deg_lt r u.property.1).mp u.property

/-- Every morphism `k : u ⟶ v` in `MatchingCategory W₁ x` projects to `W₁`. -/
theorem matching_hom_prop₁ (r : ReedyStructure W₁ W₂ α) {x : C}
    {u v : MatchingCategory W₁ x} (k : u ⟶ v) : W₁ k.hom.right :=
  r.prop₁_of_comp_left u.property.1 ((Under.w k.hom).symm ▸ v.property.1)

/-- Inverse structure on `MatchingCategory W₁ x` inherited from `r` via `r.deg u.obj.right`. -/
@[simps]
def matchingInverseStructure (r : ReedyStructure W₁ W₂ α) (x : C) :
    InverseStructure (MatchingCategory W₁ x) α where
  deg u := r.deg u.obj.right
  lt k hk := r.lt₁ k.hom.right (r.matching_hom_prop₁ k)
    (by simpa [MorphismProperty.identities_fullSubcategory_iff,
      MorphismProperty.identities_under_iff] using hk)

/-- Equivalence of the iterated latching category at `u` with `LatchingCategory W₂ u.obj.left`. -/
@[simps]
def iteratedLatchingEquivalence (r : ReedyStructure W₁ W₂ α) {x : C}
    (u : LatchingCategory W₂ x) :
    LatchingCategory (⊤ : MorphismProperty (LatchingCategory W₂ x)) u ≌
      LatchingCategory W₂ u.obj.left where
  functor :=
    { obj := fun w ↦ ⟨Over.mk w.obj.hom.hom.left, r.latching_hom_prop₂ w.obj.hom, by
        have h1 := w.property.2
        rwa [MorphismProperty.identities_fullSubcategory_iff,
          MorphismProperty.identities_over_iff] at h1⟩
      map := fun φ ↦ ObjectProperty.homMk
        (Over.homMk φ.hom.left.hom.left congr($(Over.w φ.hom).hom.left)) }
  inverse :=
    { obj := fun y ↦ ⟨Over.mk (ObjectProperty.homMk (Over.homMk y.obj.hom rfl) :
        (⟨Over.mk (y.obj.hom ≫ u.obj.hom),
          (mem_latchingObjProp_iff_deg_lt r (f := Over.mk (y.obj.hom ≫ u.obj.hom))
            (W₂.comp_mem _ _ y.property.1 u.property.1)).mpr
            (lt_trans (r.latching_deg_lt y) (r.latching_deg_lt u))⟩ :
            LatchingCategory W₂ x) ⟶ u),
        trivial, by simpa [MorphismProperty.identities_fullSubcategory_iff,
          MorphismProperty.identities_over_iff] using y.property.2⟩
      map := fun {y₁ y₂} ψ ↦ ObjectProperty.homMk (Over.homMk
        (ObjectProperty.homMk (Over.homMk ψ.hom.left
          ((Category.assoc ψ.hom.left y₂.obj.hom u.obj.hom).symm.trans
            (congrArg (· ≫ u.obj.hom) (Over.w ψ.hom)))))
        (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Over.w ψ.hom)))) }
  unitIso := NatIso.ofComponents
    (fun w ↦ (latchingObjProp ⊤ u).isoMk (Over.isoMk
      ((latchingObjProp W₂ x).isoMk (Over.isoMk (Iso.refl w.obj.left.obj.left)
        ((Category.id_comp _).trans (Over.w w.obj.hom.hom))))
      (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Category.id_comp _)))))
    (fun _ ↦ ObjectProperty.hom_ext _ (Over.OverMorphism.ext (ObjectProperty.hom_ext _
      (Over.OverMorphism.ext ((Category.comp_id _).trans (Category.id_comp _).symm)))))
  counitIso := NatIso.ofComponents
    (fun y ↦ (latchingObjProp W₂ u.obj.left).isoMk
      (Over.isoMk (Iso.refl y.obj.left) (Category.id_comp _)))
    (fun _ ↦ ObjectProperty.hom_ext _
      (Over.OverMorphism.ext ((Category.comp_id _).trans (Category.id_comp _).symm)))
  functor_unitIso_comp _ := ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Category.comp_id _))

/-- `iteratedLatchingEquivalence` commutes strictly with the forgetful projections to `C`. -/
@[simps!]
def iteratedLatchingProjIso (r : ReedyStructure W₁ W₂ α) {x : C} (u : LatchingCategory W₂ x) :
    (r.iteratedLatchingEquivalence u).functor ⋙ latchingProj W₂ u.obj.left ≅
      latchingProj ⊤ u ⋙ latchingProj W₂ x := Iso.refl _

/-- Transfer of `HasColimitsOfShape` across `iteratedLatchingEquivalence`. -/
theorem hasColimitsOfShape_iteratedLatching {D : Type u₂} [Category.{v₂} D]
    (r : ReedyStructure W₁ W₂ α) {x : C} (u : LatchingCategory W₂ x)
    [HasColimitsOfShape (LatchingCategory W₂ u.obj.left) D] :
    HasColimitsOfShape (LatchingCategory (⊤ : MorphismProperty (LatchingCategory W₂ x)) u) D :=
  hasColimitsOfShape_of_equivalence (r.iteratedLatchingEquivalence u).symm

/-- Equivalence of the iterated matching category at `v` with `MatchingCategory W₁ v.obj.right`. -/
@[simps]
def iteratedMatchingEquivalence (r : ReedyStructure W₁ W₂ α) {x : C}
    (v : MatchingCategory W₁ x) :
    MatchingCategory (⊤ : MorphismProperty (MatchingCategory W₁ x)) v ≌
      MatchingCategory W₁ v.obj.right where
  functor :=
    { obj := fun w ↦ ⟨Under.mk w.obj.hom.hom.right, r.matching_hom_prop₁ w.obj.hom, by
        have h1 := w.property.2
        rwa [MorphismProperty.identities_fullSubcategory_iff,
          MorphismProperty.identities_under_iff] at h1⟩
      map := fun φ ↦ ObjectProperty.homMk
        (Under.homMk φ.hom.right.hom.right congr($(Under.w φ.hom).hom.right)) }
  inverse :=
    { obj := fun y ↦ ⟨Under.mk (ObjectProperty.homMk (Under.homMk y.obj.hom rfl) :
        v ⟶ (⟨Under.mk (v.obj.hom ≫ y.obj.hom),
          (mem_matchingObjProp_iff_deg_lt r (f := Under.mk (v.obj.hom ≫ y.obj.hom))
            (W₁.comp_mem _ _ v.property.1 y.property.1)).mpr
            (lt_trans (r.matching_deg_lt y) (r.matching_deg_lt v))⟩ :
            MatchingCategory W₁ x)),
        trivial, by simpa [MorphismProperty.identities_fullSubcategory_iff,
          MorphismProperty.identities_under_iff] using y.property.2⟩
      map := fun {y₁ y₂} ψ ↦ ObjectProperty.homMk (Under.homMk
        (ObjectProperty.homMk (Under.homMk ψ.hom.right
          ((Category.assoc v.obj.hom y₁.obj.hom ψ.hom.right).trans
            (congrArg (v.obj.hom ≫ ·) (Under.w ψ.hom)))))
        (ObjectProperty.hom_ext _ (Under.UnderMorphism.ext (Under.w ψ.hom)))) }
  unitIso := NatIso.ofComponents
    (fun w ↦ (matchingObjProp ⊤ v).isoMk (Under.isoMk
      ((matchingObjProp W₁ x).isoMk (Under.isoMk (Iso.refl w.obj.right.obj.right)
        ((Category.comp_id _).trans (Under.w w.obj.hom.hom).symm)))
      (ObjectProperty.hom_ext _ (Under.UnderMorphism.ext (Category.comp_id _)))))
    (fun _ ↦ ObjectProperty.hom_ext _ (Under.UnderMorphism.ext (ObjectProperty.hom_ext _
      (Under.UnderMorphism.ext ((Category.comp_id _).trans (Category.id_comp _).symm)))))
  counitIso := NatIso.ofComponents
    (fun y ↦ (matchingObjProp W₁ v.obj.right).isoMk
      (Under.isoMk (Iso.refl y.obj.right) (Category.comp_id _)))
    (fun _ ↦ ObjectProperty.hom_ext _
      (Under.UnderMorphism.ext ((Category.comp_id _).trans (Category.id_comp _).symm)))
  functor_unitIso_comp _ := ObjectProperty.hom_ext _ (Under.UnderMorphism.ext (Category.comp_id _))

/-- `iteratedMatchingEquivalence` commutes strictly with the forgetful projections to `C`. -/
@[simps!]
def iteratedMatchingProjIso (r : ReedyStructure W₁ W₂ α) {x : C} (v : MatchingCategory W₁ x) :
    (r.iteratedMatchingEquivalence v).functor ⋙ matchingProj W₁ v.obj.right ≅
      matchingProj ⊤ v ⋙ matchingProj W₁ x := Iso.refl _

/-- Transfer of `HasLimitsOfShape` across `iteratedMatchingEquivalence`. -/
theorem hasLimitsOfShape_iteratedMatching {D : Type u₂} [Category.{v₂} D]
    (r : ReedyStructure W₁ W₂ α) {x : C} (v : MatchingCategory W₁ x)
    [HasLimitsOfShape (MatchingCategory W₁ v.obj.right) D] :
    HasLimitsOfShape (MatchingCategory (⊤ : MorphismProperty (MatchingCategory W₁ x)) v) D :=
  hasLimitsOfShape_of_equivalence (r.iteratedMatchingEquivalence v).symm

/-- At any object `x` of bottom degree `r.deg x = ⊥`, `LatchingCategory W₂ x` is empty. -/
theorem isEmpty_latchingCategory_of_deg_eq_bot (r : ReedyStructure W₁ W₂ α) {x : C}
    (hx : r.deg x = ⊥) : IsEmpty (LatchingCategory W₂ x) :=
  ⟨fun u ↦ not_lt_bot (hx ▸ r.latching_deg_lt u)⟩

/-- At any object `x` of bottom degree `r.deg x = ⊥`, `MatchingCategory W₁ x` is empty. -/
theorem isEmpty_matchingCategory_of_deg_eq_bot (r : ReedyStructure W₁ W₂ α) {x : C}
    (hx : r.deg x = ⊥) : IsEmpty (MatchingCategory W₁ x) :=
  ⟨fun u ↦ not_lt_bot (hx ▸ r.matching_deg_lt u)⟩

end ReedyStructure

end ReedySlice

/-! ### Latching and matching objects, morphisms, relative morphisms, and arrow functors -/

section LatchingObjectsAndMaps

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- The latching diagram `LatchingCategory W₂ x ⥤ D` of `F : C ⥤ D` at `x : C`. -/
@[reducible] def latchingDiagram (W₂ : MorphismProperty C) (F : C ⥤ D) (x : C) :
    LatchingCategory W₂ x ⥤ D := latchingProj W₂ x ⋙ F

/-- Unfolding equation for `latchingDiagram`. -/
lemma latchingDiagram_def (W₂ : MorphismProperty C) (F : C ⥤ D) (x : C) :
    latchingDiagram W₂ F x = latchingProj W₂ x ⋙ F := rfl

/-- Target cocone on `latchingDiagram W₂ F x` with vertex `F.obj x` and legs `F.map u.obj.hom`. -/
@[simps]
def latchingTargetCocone (W₂ : MorphismProperty C) (F : C ⥤ D) (x : C) :
    Cocone (latchingDiagram W₂ F x) where
  pt := F.obj x
  ι := { app := fun u ↦ F.map u.obj.hom
         naturality := fun _ _ k ↦ by dsimp; rw [Category.comp_id, ← F.map_comp, Over.w k.hom] }

/-- The latching object `L_x F = colimit (latchingDiagram W₂ F x)` of `F : C ⥤ D` at `x : C`. -/
@[reducible] noncomputable def latchingObj (W₂ : MorphismProperty C) (F : C ⥤ D) (x : C)
    [HasColimit (latchingDiagram W₂ F x)] : D := colimit (latchingDiagram W₂ F x)

/-- Unfolding equation for `latchingObj`. -/
lemma latchingObj_def (W₂ : MorphismProperty C) (F : C ⥤ D) (x : C)
    [HasColimit (latchingDiagram W₂ F x)] :
    latchingObj W₂ F x = colimit (latchingDiagram W₂ F x) := rfl

/-- The canonical latching morphism `L_x F ⟶ F.obj x` induced by `latchingTargetCocone`. -/
noncomputable def latchingMap (W₂ : MorphismProperty C) (F : C ⥤ D) (x : C)
    [HasColimit (latchingDiagram W₂ F x)] : latchingObj W₂ F x ⟶ F.obj x :=
  colimit.desc (latchingDiagram W₂ F x) (latchingTargetCocone W₂ F x)

/-- Unfolding equation for `latchingMap`. -/
lemma latchingMap_def (W₂ : MorphismProperty C) (F : C ⥤ D) (x : C)
    [HasColimit (latchingDiagram W₂ F x)] :
    latchingMap W₂ F x = colimit.desc (latchingDiagram W₂ F x) (latchingTargetCocone W₂ F x) := rfl

/-- Composing a latching colimit coprojection with `latchingMap W₂ F x` yields `F.map u.obj.hom`.
-/
@[reassoc (attr := simp)] lemma ι_latchingMap (W₂ : MorphismProperty C) (F : C ⥤ D) (x : C)
    [HasColimit (latchingDiagram W₂ F x)] (u : LatchingCategory W₂ x) :
    colimit.ι (latchingDiagram W₂ F x) u ≫ latchingMap W₂ F x = F.map u.obj.hom :=
  colimit.ι_desc (latchingTargetCocone W₂ F x) u

/-- Two morphisms out of `latchingObj W₂ F x` agree if they agree on all colimit coprojections. -/
lemma latchingObj_hom_ext (W₂ : MorphismProperty C) (F : C ⥤ D) (x : C)
    [HasColimit (latchingDiagram W₂ F x)] {Z : D} {f g : latchingObj W₂ F x ⟶ Z}
    (h : ∀ u, colimit.ι (latchingDiagram W₂ F x) u ≫ f =
      colimit.ι (latchingDiagram W₂ F x) u ≫ g) : f = g := colimit.hom_ext h

/-- The morphism `L_x τ : L_x F ⟶ L_x G` on latching objects induced by `τ : F ⟶ G`. -/
noncomputable def latchingObjMap (W₂ : MorphismProperty C) {F G : C ⥤ D} (τ : F ⟶ G) (x : C)
    [HasColimit (latchingDiagram W₂ F x)] [HasColimit (latchingDiagram W₂ G x)] :
    latchingObj W₂ F x ⟶ latchingObj W₂ G x :=
  colimMap (Functor.whiskerLeft (latchingProj W₂ x) τ)

/-- Unfolding equation for `latchingObjMap`. -/
lemma latchingObjMap_def (W₂ : MorphismProperty C) {F G : C ⥤ D} (τ : F ⟶ G) (x : C)
    [HasColimit (latchingDiagram W₂ F x)] [HasColimit (latchingDiagram W₂ G x)] :
    latchingObjMap W₂ τ x = colimMap (Functor.whiskerLeft (latchingProj W₂ x) τ) := rfl

/-- Action of `latchingObjMap W₂ τ x` on latching colimit coprojections. -/
@[reassoc (attr := simp)] lemma ι_latchingObjMap (W₂ : MorphismProperty C) {F G : C ⥤ D}
    (τ : F ⟶ G) (x : C) [HasColimit (latchingDiagram W₂ F x)] [HasColimit (latchingDiagram W₂ G x)]
    (u : LatchingCategory W₂ x) :
    colimit.ι (latchingDiagram W₂ F x) u ≫ latchingObjMap W₂ τ x =
      τ.app u.obj.left ≫ colimit.ι (latchingDiagram W₂ G x) u :=
  ι_colimMap (Functor.whiskerLeft (latchingProj W₂ x) τ) u

/-- Functoriality of `latchingObjMap` on identities. -/
@[simp] lemma latchingObjMap_id (W₂ : MorphismProperty C) (F : C ⥤ D) (x : C)
    [HasColimit (latchingDiagram W₂ F x)] :
    latchingObjMap W₂ (𝟙 F) x = 𝟙 (latchingObj W₂ F x) :=
  latchingObj_hom_ext _ _ _ fun u ↦ by simp

/-- Functoriality of `latchingObjMap` on composition of natural transformations. -/
@[reassoc, simp] lemma latchingObjMap_comp (W₂ : MorphismProperty C) {F G H : C ⥤ D}
    (τ : F ⟶ G) (σ : G ⟶ H) (x : C) [HasColimit (latchingDiagram W₂ F x)]
    [HasColimit (latchingDiagram W₂ G x)] [HasColimit (latchingDiagram W₂ H x)] :
    latchingObjMap W₂ (τ ≫ σ) x = latchingObjMap W₂ τ x ≫ latchingObjMap W₂ σ x :=
  latchingObj_hom_ext _ _ _ fun u ↦ by simp

/-- Naturality square relating `latchingObjMap` and `latchingMap`. -/
@[reassoc (attr := simp)] lemma latchingObjMap_latchingMap (W₂ : MorphismProperty C)
    {F G : C ⥤ D} (τ : F ⟶ G) (x : C) [HasColimit (latchingDiagram W₂ F x)]
    [HasColimit (latchingDiagram W₂ G x)] :
    latchingObjMap W₂ τ x ≫ latchingMap W₂ G x = latchingMap W₂ F x ≫ τ.app x :=
  latchingObj_hom_ext _ _ _ fun u ↦ by simp

/-- The relative latching pushout object `F(x) ⨿_{L_x F} L_x G` of `τ : F ⟶ G` at `x : C`. -/
@[reducible] noncomputable def relativeLatchingObj (W₂ : MorphismProperty C) {F G : C ⥤ D}
    (τ : F ⟶ G) (x : C) [HasColimit (latchingDiagram W₂ F x)] [HasColimit (latchingDiagram W₂ G x)]
    [HasPushouts D] : D := pushout (latchingMap W₂ F x) (latchingObjMap W₂ τ x)

/-- Unfolding equation for `relativeLatchingObj`. -/
lemma relativeLatchingObj_def (W₂ : MorphismProperty C) {F G : C ⥤ D} (τ : F ⟶ G) (x : C)
    [HasColimit (latchingDiagram W₂ F x)] [HasColimit (latchingDiagram W₂ G x)] [HasPushouts D] :
    relativeLatchingObj W₂ τ x = pushout (latchingMap W₂ F x) (latchingObjMap W₂ τ x) := rfl

/-- The relative latching morphism `F(x) ⨿_{L_x F} L_x G ⟶ G(x)` of `τ : F ⟶ G` at `x : C`. -/
noncomputable def relativeLatchingMap (W₂ : MorphismProperty C) {F G : C ⥤ D} (τ : F ⟶ G) (x : C)
    [HasColimit (latchingDiagram W₂ F x)] [HasColimit (latchingDiagram W₂ G x)]
    [HasPushouts D] : relativeLatchingObj W₂ τ x ⟶ G.obj x :=
  pushout.desc (τ.app x) (latchingMap W₂ G x) (latchingObjMap_latchingMap W₂ τ x).symm

/-- Unfolding equation for `relativeLatchingMap`. -/
lemma relativeLatchingMap_def (W₂ : MorphismProperty C) {F G : C ⥤ D} (τ : F ⟶ G) (x : C)
    [HasColimit (latchingDiagram W₂ F x)] [HasColimit (latchingDiagram W₂ G x)] [HasPushouts D] :
    relativeLatchingMap W₂ τ x =
      pushout.desc (τ.app x) (latchingMap W₂ G x) (latchingObjMap_latchingMap W₂ τ x).symm := rfl

/-- Composing the left pushout leg with `relativeLatchingMap W₂ τ x` recovers `τ.app x`. -/
@[reassoc (attr := simp)] lemma inl_relativeLatchingMap (W₂ : MorphismProperty C) {F G : C ⥤ D}
    (τ : F ⟶ G) (x : C) [HasColimit (latchingDiagram W₂ F x)] [HasColimit (latchingDiagram W₂ G x)]
    [HasPushouts D] :
    pushout.inl (latchingMap W₂ F x) (latchingObjMap W₂ τ x) ≫ relativeLatchingMap W₂ τ x =
      τ.app x := pushout.inl_desc _ _ _

/-- Composing the right pushout leg with `relativeLatchingMap W₂ τ x` recovers
`latchingMap W₂ G x`. -/
@[reassoc (attr := simp)] lemma inr_relativeLatchingMap (W₂ : MorphismProperty C) {F G : C ⥤ D}
    (τ : F ⟶ G) (x : C) [HasColimit (latchingDiagram W₂ F x)] [HasColimit (latchingDiagram W₂ G x)]
    [HasPushouts D] :
    pushout.inr (latchingMap W₂ F x) (latchingObjMap W₂ τ x) ≫ relativeLatchingMap W₂ τ x =
      latchingMap W₂ G x := pushout.inr_desc _ _ _

/-- Two morphisms out of `relativeLatchingObj W₂ τ x` agree if they agree on `inl` and `inr`. -/
lemma relativeLatchingObj_hom_ext (W₂ : MorphismProperty C) {F G : C ⥤ D} (τ : F ⟶ G) (x : C)
    [HasColimit (latchingDiagram W₂ F x)] [HasColimit (latchingDiagram W₂ G x)]
    [HasPushouts D] {Z : D} {f g : relativeLatchingObj W₂ τ x ⟶ Z}
    (hinl : pushout.inl (latchingMap W₂ F x) (latchingObjMap W₂ τ x) ≫ f =
      pushout.inl (latchingMap W₂ F x) (latchingObjMap W₂ τ x) ≫ g)
    (hinr : pushout.inr (latchingMap W₂ F x) (latchingObjMap W₂ τ x) ≫ f =
      pushout.inr (latchingMap W₂ F x) (latchingObjMap W₂ τ x) ≫ g) :
    f = g := pushout.hom_ext hinl hinr

/-- Functor `Arrow (C ⥤ D) ⥤ Arrow D` sending `τ : F ⟶ G` to `relativeLatchingMap W₂ τ x`. -/
@[simps]
noncomputable def relativeLatchingArrowFunctor (W₂ : MorphismProperty C) (x : C)
    [∀ (F : C ⥤ D), HasColimit (latchingDiagram W₂ F x)] [HasPushouts D] :
    Arrow (C ⥤ D) ⥤ Arrow D where
  obj f := Arrow.mk (relativeLatchingMap W₂ f.hom x)
  map {f g} φ := Arrow.homMk'
    (pushout.map (latchingMap W₂ f.left x) (latchingObjMap W₂ f.hom x)
      (latchingMap W₂ g.left x) (latchingObjMap W₂ g.hom x)
      (φ.left.app x) (latchingObjMap W₂ φ.right x) (latchingObjMap W₂ φ.left x)
      (latchingObjMap_latchingMap W₂ φ.left x).symm
      (by rw [← latchingObjMap_comp, ← latchingObjMap_comp, Arrow.w φ]))
    (φ.right.app x)
    (by apply relativeLatchingObj_hom_ext; (· simp [← NatTrans.comp_app]); simp)
  map_id _ := Arrow.hom_ext _ _ (by dsimp; apply relativeLatchingObj_hom_ext <;> simp) rfl
  map_comp _ _ := Arrow.hom_ext _ _ (by dsimp; apply relativeLatchingObj_hom_ext <;> simp) rfl

/-- The matching diagram `MatchingCategory W₁ x ⥤ D` of `F : C ⥤ D` at `x : C`. -/
@[reducible] def matchingDiagram (W₁ : MorphismProperty C) (F : C ⥤ D) (x : C) :
    MatchingCategory W₁ x ⥤ D := matchingProj W₁ x ⋙ F

/-- Unfolding equation for `matchingDiagram`. -/
lemma matchingDiagram_def (W₁ : MorphismProperty C) (F : C ⥤ D) (x : C) :
    matchingDiagram W₁ F x = matchingProj W₁ x ⋙ F := rfl

/-- Canonical cone on `matchingDiagram W₁ F x` with vertex `F.obj x` and legs `F.map u.obj.hom`. -/
@[simps]
def matchingSourceCone (W₁ : MorphismProperty C) (F : C ⥤ D) (x : C) :
    Cone (matchingDiagram W₁ F x) where
  pt := F.obj x
  π := { app := fun u ↦ F.map u.obj.hom
         naturality := fun _ _ k ↦ by dsimp; rw [Category.id_comp, ← F.map_comp, Under.w k.hom] }

/-- The matching object `M_x F = limit (matchingDiagram W₁ F x)` of `F : C ⥤ D` at `x : C`. -/
@[reducible] noncomputable def matchingObj (W₁ : MorphismProperty C) (F : C ⥤ D) (x : C)
    [HasLimit (matchingDiagram W₁ F x)] : D := limit (matchingDiagram W₁ F x)

/-- Unfolding equation for `matchingObj`. -/
lemma matchingObj_def (W₁ : MorphismProperty C) (F : C ⥤ D) (x : C)
    [HasLimit (matchingDiagram W₁ F x)] :
    matchingObj W₁ F x = limit (matchingDiagram W₁ F x) := rfl

/-- The canonical matching morphism `F.obj x ⟶ M_x F` induced by `matchingSourceCone`. -/
noncomputable def matchingMap (W₁ : MorphismProperty C) (F : C ⥤ D) (x : C)
    [HasLimit (matchingDiagram W₁ F x)] : F.obj x ⟶ matchingObj W₁ F x :=
  limit.lift (matchingDiagram W₁ F x) (matchingSourceCone W₁ F x)

/-- Unfolding equation for `matchingMap`. -/
lemma matchingMap_def (W₁ : MorphismProperty C) (F : C ⥤ D) (x : C)
    [HasLimit (matchingDiagram W₁ F x)] :
    matchingMap W₁ F x = limit.lift (matchingDiagram W₁ F x) (matchingSourceCone W₁ F x) := rfl

/-- Composing `matchingMap W₁ F x` with a matching limit projection yields `F.map u.obj.hom`. -/
@[reassoc (attr := simp)] lemma matchingMap_π (W₁ : MorphismProperty C) (F : C ⥤ D) (x : C)
    [HasLimit (matchingDiagram W₁ F x)] (u : MatchingCategory W₁ x) :
    matchingMap W₁ F x ≫ limit.π (matchingDiagram W₁ F x) u = F.map u.obj.hom :=
  limit.lift_π (matchingSourceCone W₁ F x) u

/-- Two morphisms into `matchingObj W₁ F x` agree if they agree on all limit projections. -/
lemma matchingObj_hom_ext (W₁ : MorphismProperty C) (F : C ⥤ D) (x : C)
    [HasLimit (matchingDiagram W₁ F x)] {Z : D} {f g : Z ⟶ matchingObj W₁ F x}
    (h : ∀ u, f ≫ limit.π (matchingDiagram W₁ F x) u =
      g ≫ limit.π (matchingDiagram W₁ F x) u) : f = g := limit.hom_ext h

/-- The morphism `M_x τ : M_x F ⟶ M_x G` on matching objects induced by `τ : F ⟶ G`. -/
noncomputable def matchingObjMap (W₁ : MorphismProperty C) {F G : C ⥤ D} (τ : F ⟶ G) (x : C)
    [HasLimit (matchingDiagram W₁ F x)] [HasLimit (matchingDiagram W₁ G x)] :
    matchingObj W₁ F x ⟶ matchingObj W₁ G x :=
  limMap (Functor.whiskerLeft (matchingProj W₁ x) τ)

/-- Unfolding equation for `matchingObjMap`. -/
lemma matchingObjMap_def (W₁ : MorphismProperty C) {F G : C ⥤ D} (τ : F ⟶ G) (x : C)
    [HasLimit (matchingDiagram W₁ F x)] [HasLimit (matchingDiagram W₁ G x)] :
    matchingObjMap W₁ τ x = limMap (Functor.whiskerLeft (matchingProj W₁ x) τ) := rfl

/-- Action of `matchingObjMap W₁ τ x` on matching limit projections. -/
@[reassoc (attr := simp)] lemma matchingObjMap_π (W₁ : MorphismProperty C) {F G : C ⥤ D}
    (τ : F ⟶ G) (x : C) [HasLimit (matchingDiagram W₁ F x)] [HasLimit (matchingDiagram W₁ G x)]
    (u : MatchingCategory W₁ x) :
    matchingObjMap W₁ τ x ≫ limit.π (matchingDiagram W₁ G x) u =
      limit.π (matchingDiagram W₁ F x) u ≫ τ.app u.obj.right :=
  limMap_π (Functor.whiskerLeft (matchingProj W₁ x) τ) u

/-- Functoriality of `matchingObjMap` on identities. -/
@[simp] lemma matchingObjMap_id (W₁ : MorphismProperty C) (F : C ⥤ D) (x : C)
    [HasLimit (matchingDiagram W₁ F x)] :
    matchingObjMap W₁ (𝟙 F) x = 𝟙 (matchingObj W₁ F x) :=
  matchingObj_hom_ext _ _ _ fun u ↦ by simp

/-- Functoriality of `matchingObjMap` on composition of natural transformations. -/
@[reassoc, simp] lemma matchingObjMap_comp (W₁ : MorphismProperty C) {F G H : C ⥤ D}
    (τ : F ⟶ G) (σ : G ⟶ H) (x : C) [HasLimit (matchingDiagram W₁ F x)]
    [HasLimit (matchingDiagram W₁ G x)] [HasLimit (matchingDiagram W₁ H x)] :
    matchingObjMap W₁ (τ ≫ σ) x = matchingObjMap W₁ τ x ≫ matchingObjMap W₁ σ x :=
  matchingObj_hom_ext _ _ _ fun u ↦ by simp

/-- Naturality square relating `matchingMap` and `matchingObjMap`. -/
@[reassoc (attr := simp)] lemma matchingMap_matchingObjMap (W₁ : MorphismProperty C)
    {F G : C ⥤ D} (τ : F ⟶ G) (x : C) [HasLimit (matchingDiagram W₁ F x)]
    [HasLimit (matchingDiagram W₁ G x)] :
    matchingMap W₁ F x ≫ matchingObjMap W₁ τ x = τ.app x ≫ matchingMap W₁ G x :=
  matchingObj_hom_ext _ _ _ fun u ↦ by simp

/-- The relative matching pullback object `M_x F ×_{M_x G} G(x)` of `τ : F ⟶ G` at `x : C`. -/
@[reducible] noncomputable def relativeMatchingObj (W₁ : MorphismProperty C) {F G : C ⥤ D}
    (τ : F ⟶ G) (x : C) [HasLimit (matchingDiagram W₁ F x)] [HasLimit (matchingDiagram W₁ G x)]
    [HasPullbacks D] : D := pullback (matchingObjMap W₁ τ x) (matchingMap W₁ G x)

/-- Unfolding equation for `relativeMatchingObj`. -/
lemma relativeMatchingObj_def (W₁ : MorphismProperty C) {F G : C ⥤ D} (τ : F ⟶ G) (x : C)
    [HasLimit (matchingDiagram W₁ F x)] [HasLimit (matchingDiagram W₁ G x)] [HasPullbacks D] :
    relativeMatchingObj W₁ τ x = pullback (matchingObjMap W₁ τ x) (matchingMap W₁ G x) := rfl

/-- The relative matching morphism `F(x) ⟶ M_x F ×_{M_x G} G(x)` of `τ : F ⟶ G` at `x : C`. -/
noncomputable def relativeMatchingMap (W₁ : MorphismProperty C) {F G : C ⥤ D} (τ : F ⟶ G) (x : C)
    [HasLimit (matchingDiagram W₁ F x)] [HasLimit (matchingDiagram W₁ G x)]
    [HasPullbacks D] : F.obj x ⟶ relativeMatchingObj W₁ τ x :=
  pullback.lift (matchingMap W₁ F x) (τ.app x) (matchingMap_matchingObjMap W₁ τ x)

/-- Unfolding equation for `relativeMatchingMap`. -/
lemma relativeMatchingMap_def (W₁ : MorphismProperty C) {F G : C ⥤ D} (τ : F ⟶ G) (x : C)
    [HasLimit (matchingDiagram W₁ F x)] [HasLimit (matchingDiagram W₁ G x)] [HasPullbacks D] :
    relativeMatchingMap W₁ τ x =
      pullback.lift (matchingMap W₁ F x) (τ.app x) (matchingMap_matchingObjMap W₁ τ x) := rfl

/-- Composing `relativeMatchingMap W₁ τ x` with the first pullback projection recovers
`matchingMap W₁ F x`. -/
@[reassoc (attr := simp)] lemma relativeMatchingMap_fst (W₁ : MorphismProperty C) {F G : C ⥤ D}
    (τ : F ⟶ G) (x : C) [HasLimit (matchingDiagram W₁ F x)] [HasLimit (matchingDiagram W₁ G x)]
    [HasPullbacks D] :
    relativeMatchingMap W₁ τ x ≫ pullback.fst (matchingObjMap W₁ τ x) (matchingMap W₁ G x) =
      matchingMap W₁ F x := pullback.lift_fst _ _ _

/-- Composing `relativeMatchingMap W₁ τ x` with the second pullback projection recovers `τ.app x`.
-/
@[reassoc (attr := simp)] lemma relativeMatchingMap_snd (W₁ : MorphismProperty C) {F G : C ⥤ D}
    (τ : F ⟶ G) (x : C) [HasLimit (matchingDiagram W₁ F x)] [HasLimit (matchingDiagram W₁ G x)]
    [HasPullbacks D] :
    relativeMatchingMap W₁ τ x ≫ pullback.snd (matchingObjMap W₁ τ x) (matchingMap W₁ G x) =
      τ.app x := pullback.lift_snd _ _ _

/-- Two morphisms into `relativeMatchingObj W₁ τ x` agree if they agree on `fst` and `snd`. -/
lemma relativeMatchingObj_hom_ext (W₁ : MorphismProperty C) {F G : C ⥤ D} (τ : F ⟶ G) (x : C)
    [HasLimit (matchingDiagram W₁ F x)] [HasLimit (matchingDiagram W₁ G x)]
    [HasPullbacks D] {Z : D} {f g : Z ⟶ relativeMatchingObj W₁ τ x}
    (hfst : f ≫ pullback.fst (matchingObjMap W₁ τ x) (matchingMap W₁ G x) =
      g ≫ pullback.fst (matchingObjMap W₁ τ x) (matchingMap W₁ G x))
    (hsnd : f ≫ pullback.snd (matchingObjMap W₁ τ x) (matchingMap W₁ G x) =
      g ≫ pullback.snd (matchingObjMap W₁ τ x) (matchingMap W₁ G x)) :
    f = g := pullback.hom_ext hfst hsnd

/-- Functor `Arrow (C ⥤ D) ⥤ Arrow D` sending `τ : F ⟶ G` to `relativeMatchingMap W₁ τ x`. -/
@[simps]
noncomputable def relativeMatchingArrowFunctor (W₁ : MorphismProperty C) (x : C)
    [∀ (F : C ⥤ D), HasLimit (matchingDiagram W₁ F x)] [HasPullbacks D] :
    Arrow (C ⥤ D) ⥤ Arrow D where
  obj f := Arrow.mk (relativeMatchingMap W₁ f.hom x)
  map {f g} φ := Arrow.homMk'
    (φ.left.app x)
    (pullback.map (matchingObjMap W₁ f.hom x) (matchingMap W₁ f.right x)
      (matchingObjMap W₁ g.hom x) (matchingMap W₁ g.right x)
      (matchingObjMap W₁ φ.left x) (φ.right.app x) (matchingObjMap W₁ φ.right x)
      (by rw [← matchingObjMap_comp, ← matchingObjMap_comp, Arrow.w φ])
      (matchingMap_matchingObjMap W₁ φ.right x))
    (by apply relativeMatchingObj_hom_ext; (· simp); simp [← NatTrans.comp_app])
  map_id _ := Arrow.hom_ext _ _ rfl (by dsimp; apply relativeMatchingObj_hom_ext <;> simp)
  map_comp _ _ := Arrow.hom_ext _ _ rfl (by dsimp; apply relativeMatchingObj_hom_ext <;> simp)

end LatchingObjectsAndMaps

/-! ### Boundary degeneracies and iterated relative arrow isomorphisms -/

section Comparisons

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- When `LatchingCategory W₂ x` is empty, `latchingObj W₂ F x` is an initial object of `D`. -/
noncomputable def isInitialLatchingObj (W₂ : MorphismProperty C) (F : C ⥤ D) (x : C)
    [IsEmpty (LatchingCategory W₂ x)] [HasColimit (latchingDiagram W₂ F x)] :
    IsInitial (latchingObj W₂ F x) :=
  isColimitEquivIsInitialOfIsEmpty D (colimit.cocone (latchingDiagram W₂ F x))
    (colimit.isColimit (latchingDiagram W₂ F x))

/-- Over an empty latching category, `relativeLatchingMap W₂ τ x` is isomorphic to `τ.app x`. -/
noncomputable def relativeLatchingArrowIsoOfIsEmpty (W₂ : MorphismProperty C) {F G : C ⥤ D}
    (τ : F ⟶ G) (x : C) [IsEmpty (LatchingCategory W₂ x)] [HasColimit (latchingDiagram W₂ F x)]
    [HasColimit (latchingDiagram W₂ G x)] [HasPushouts D] :
    Arrow.mk (relativeLatchingMap W₂ τ x) ≅ Arrow.mk (τ.app x) := by
  have hIF := isInitialLatchingObj W₂ F x
  have hIG := isInitialLatchingObj W₂ G x
  have : IsIso (latchingObjMap W₂ τ x) := ⟨⟨hIG.to _, hIF.hom_ext _ _, hIG.hom_ext _ _⟩⟩
  exact Arrow.isoMk (asIso (pushout.inl (latchingMap W₂ F x) (latchingObjMap W₂ τ x))).symm
    (Iso.refl (G.obj x))
    (by dsimp; rw [Category.comp_id, IsIso.inv_comp_eq]; exact (inl_relativeLatchingMap _ _ _).symm)

/-- When `MatchingCategory W₁ x` is empty, `matchingObj W₁ F x` is a terminal object of `D`. -/
noncomputable def isTerminalMatchingObj (W₁ : MorphismProperty C) (F : C ⥤ D) (x : C)
    [IsEmpty (MatchingCategory W₁ x)] [HasLimit (matchingDiagram W₁ F x)] :
    IsTerminal (matchingObj W₁ F x) :=
  isLimitEquivIsTerminalOfIsEmpty D (limit.cone (matchingDiagram W₁ F x))
    (limit.isLimit (matchingDiagram W₁ F x))

/-- Over an empty matching category, `relativeMatchingMap W₁ τ x` is isomorphic to `τ.app x`. -/
noncomputable def relativeMatchingArrowIsoOfIsEmpty (W₁ : MorphismProperty C)
    {F G : C ⥤ D} (τ : F ⟶ G) (x : C) [IsEmpty (MatchingCategory W₁ x)]
    [HasLimit (matchingDiagram W₁ F x)] [HasLimit (matchingDiagram W₁ G x)] [HasPullbacks D] :
    Arrow.mk (relativeMatchingMap W₁ τ x) ≅ Arrow.mk (τ.app x) := by
  have hTF := isTerminalMatchingObj W₁ F x
  have hTG := isTerminalMatchingObj W₁ G x
  have : IsIso (matchingObjMap W₁ τ x) := ⟨⟨hTF.from _, hTF.hom_ext _ _, hTG.hom_ext _ _⟩⟩
  exact Arrow.isoMk (Iso.refl (F.obj x))
    (asIso (pullback.snd (matchingObjMap W₁ τ x) (matchingMap W₁ G x)))
    (by dsimp; rw [Category.id_comp]; exact (relativeMatchingMap_snd W₁ τ x).symm)

namespace ReedyStructure

variable {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
  {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]

/-- Isomorphism `latchingObj ⊤ (latchingDiagram W₂ F x) u ≅ latchingObj W₂ F u.obj.left`. -/
noncomputable def latchingObjIsoIterated (r : ReedyStructure W₁ W₂ α) {x : C}
    (F : C ⥤ D) (u : LatchingCategory W₂ x)
    [HasColimit (latchingDiagram ⊤ (latchingDiagram W₂ F x) u)]
    [HasColimit (latchingDiagram W₂ F u.obj.left)] :
    latchingObj ⊤ (latchingDiagram W₂ F x) u ≅ latchingObj W₂ F u.obj.left :=
  HasColimit.isoOfEquivalence (r.iteratedLatchingEquivalence u)
    (Functor.isoWhiskerRight (r.iteratedLatchingProjIso u) F ≪≫
      Functor.associator (latchingProj ⊤ u) (latchingProj W₂ x) F)

/-- Action of `(r.latchingObjIsoIterated F u).hom` on iterated latching coprojections. -/
@[reassoc (attr := simp)] lemma ι_latchingObjIsoIterated_hom (r : ReedyStructure W₁ W₂ α) {x : C}
    (F : C ⥤ D) (u : LatchingCategory W₂ x)
    [HasColimit (latchingDiagram ⊤ (latchingDiagram W₂ F x) u)]
    [HasColimit (latchingDiagram W₂ F u.obj.left)]
    (w : LatchingCategory (⊤ : MorphismProperty (LatchingCategory W₂ x)) u) :
    colimit.ι (latchingDiagram ⊤ (latchingDiagram W₂ F x) u) w ≫
        (r.latchingObjIsoIterated F u).hom =
      (Functor.isoWhiskerRight (r.iteratedLatchingProjIso u) F ≪≫
        Functor.associator (latchingProj ⊤ u) (latchingProj W₂ x) F).inv.app w ≫
      colimit.ι (latchingDiagram W₂ F u.obj.left)
        ((r.iteratedLatchingEquivalence u).functor.obj w) :=
  HasColimit.ι_isoOfEquivalence_hom (r.iteratedLatchingEquivalence u) _ w

/-- Compatibility of `latchingObjIsoIterated` with the canonical latching maps. -/
@[reassoc (attr := simp)] lemma latchingObjIsoIterated_hom_latchingMap
    (r : ReedyStructure W₁ W₂ α) {x : C} (H : C ⥤ D) (u : LatchingCategory W₂ x)
    [HasColimit (latchingDiagram ⊤ (latchingDiagram W₂ H x) u)]
    [HasColimit (latchingDiagram W₂ H u.obj.left)] :
    (r.latchingObjIsoIterated H u).hom ≫ latchingMap W₂ H u.obj.left =
      latchingMap ⊤ (latchingDiagram W₂ H x) u := by
  apply latchingObj_hom_ext; intro w
  simp only [ι_latchingObjIsoIterated_hom_assoc, Iso.trans_inv, Functor.associator_inv_app,
    Functor.isoWhiskerRight_inv, NatTrans.comp_app, Functor.whiskerRight_app,
    iteratedLatchingProjIso_inv_app, Category.id_comp, ι_latchingMap]
  change H.map (𝟙 w.obj.left.obj.left) ≫ H.map w.obj.hom.hom.left = H.map w.obj.hom.hom.left
  rw [H.map_id, Category.id_comp]

/-- Arrow isomorphism of the iterated relative latching map at `u` with that at `u.obj.left`. -/
noncomputable def relativeLatchingArrowIsoIterated (r : ReedyStructure W₁ W₂ α)
    {F G : C ⥤ D} (τ : F ⟶ G) {x : C} (u : LatchingCategory W₂ x)
    [HasColimit (latchingDiagram ⊤ (latchingDiagram W₂ F x) u)]
    [HasColimit (latchingDiagram ⊤ (latchingDiagram W₂ G x) u)]
    [HasColimit (latchingDiagram W₂ F u.obj.left)]
    [HasColimit (latchingDiagram W₂ G u.obj.left)] [HasPushouts D] :
    Arrow.mk (relativeLatchingMap ⊤ (Functor.whiskerLeft (latchingProj W₂ x) τ) u) ≅
      Arrow.mk (relativeLatchingMap W₂ τ u.obj.left) := by
  let τ' : latchingDiagram W₂ F x ⟶ latchingDiagram W₂ G x :=
    Functor.whiskerLeft (latchingProj W₂ x) τ
  have hτ : latchingObjMap ⊤ τ' u ≫ (r.latchingObjIsoIterated G u).hom =
      (r.latchingObjIsoIterated F u).hom ≫ latchingObjMap W₂ τ u.obj.left := by
    apply latchingObj_hom_ext; intro w
    simp only [ι_latchingObjMap_assoc, ι_latchingObjIsoIterated_hom,
      ι_latchingObjIsoIterated_hom_assoc, ι_latchingObjMap, Iso.trans_inv,
      Functor.associator_inv_app, Functor.isoWhiskerRight_inv, NatTrans.comp_app,
      Functor.whiskerRight_app, iteratedLatchingProjIso_inv_app, Category.id_comp]
    rw [← Category.assoc, ← Category.assoc]; congr 1
    change τ.app w.obj.left.obj.left ≫ G.map (𝟙 w.obj.left.obj.left) =
      F.map (𝟙 w.obj.left.obj.left) ≫ τ.app w.obj.left.obj.left
    rw [F.map_id, G.map_id, Category.comp_id, Category.id_comp]
  have heq₁ : latchingMap ⊤ (latchingDiagram W₂ F x) u ≫ 𝟙 ((latchingDiagram W₂ F x).obj u) =
      (r.latchingObjIsoIterated F u).hom ≫ latchingMap W₂ F u.obj.left :=
    (Category.comp_id _).trans (r.latchingObjIsoIterated_hom_latchingMap F u).symm
  refine Arrow.isoMk (asIso (pushout.map (latchingMap ⊤ (latchingDiagram W₂ F x) u)
      (latchingObjMap ⊤ τ' u) (latchingMap W₂ F u.obj.left) (latchingObjMap W₂ τ u.obj.left)
      (𝟙 ((latchingDiagram W₂ F x).obj u)) (r.latchingObjIsoIterated G u).hom
      (r.latchingObjIsoIterated F u).hom heq₁ hτ)) (Iso.refl (G.obj u.obj.left)) ?_
  dsimp; apply relativeLatchingObj_hom_ext <;> simp [τ']

/-- Isomorphism `matchingObj ⊤ (matchingDiagram W₁ F x) v ≅ matchingObj W₁ F v.obj.right`. -/
noncomputable def matchingObjIsoIterated (r : ReedyStructure W₁ W₂ α) {x : C}
    (F : C ⥤ D) (v : MatchingCategory W₁ x)
    [HasLimit (matchingDiagram ⊤ (matchingDiagram W₁ F x) v)]
    [HasLimit (matchingDiagram W₁ F v.obj.right)] :
    matchingObj ⊤ (matchingDiagram W₁ F x) v ≅ matchingObj W₁ F v.obj.right :=
  HasLimit.isoOfEquivalence (r.iteratedMatchingEquivalence v)
    (Functor.isoWhiskerRight (r.iteratedMatchingProjIso v) F ≪≫
      Functor.associator (matchingProj ⊤ v) (matchingProj W₁ x) F)

/-- Action of `(r.matchingObjIsoIterated F v).inv` on iterated matching limit projections. -/
@[reassoc (attr := simp)] lemma matchingObjIsoIterated_inv_π (r : ReedyStructure W₁ W₂ α) {x : C}
    (F : C ⥤ D) (v : MatchingCategory W₁ x)
    [HasLimit (matchingDiagram ⊤ (matchingDiagram W₁ F x) v)]
    [HasLimit (matchingDiagram W₁ F v.obj.right)]
    (w : MatchingCategory (⊤ : MorphismProperty (MatchingCategory W₁ x)) v) :
    (r.matchingObjIsoIterated F v).inv ≫
        limit.π (matchingDiagram ⊤ (matchingDiagram W₁ F x) v) w =
      limit.π (matchingDiagram W₁ F v.obj.right)
        ((r.iteratedMatchingEquivalence v).functor.obj w) ≫
      (Functor.isoWhiskerRight (r.iteratedMatchingProjIso v) F ≪≫
        Functor.associator (matchingProj ⊤ v) (matchingProj W₁ x) F).hom.app w :=
  HasLimit.isoOfEquivalence_inv_π (r.iteratedMatchingEquivalence v) _ w

/-- Compatibility of `matchingObjIsoIterated` with the canonical matching maps. -/
@[reassoc (attr := simp)] lemma matchingMap_matchingObjIsoIterated_hom
    (r : ReedyStructure W₁ W₂ α) {x : C} (H : C ⥤ D) (v : MatchingCategory W₁ x)
    [HasLimit (matchingDiagram ⊤ (matchingDiagram W₁ H x) v)]
    [HasLimit (matchingDiagram W₁ H v.obj.right)] :
    matchingMap ⊤ (matchingDiagram W₁ H x) v ≫ (r.matchingObjIsoIterated H v).hom =
      matchingMap W₁ H v.obj.right := by
  rw [← Iso.eq_comp_inv]; apply matchingObj_hom_ext; intro w
  simp only [matchingMap_π, Category.assoc, matchingObjIsoIterated_inv_π, matchingMap_π_assoc,
    Iso.trans_hom, Functor.associator_hom_app, Functor.isoWhiskerRight_hom, NatTrans.comp_app,
    Functor.whiskerRight_app, iteratedMatchingProjIso_hom_app, Category.comp_id]
  change H.map w.obj.hom.hom.right =
    H.map w.obj.hom.hom.right ≫ H.map (𝟙 w.obj.right.obj.right)
  rw [H.map_id, Category.comp_id]

/-- Arrow isomorphism of the iterated relative matching map at `v` with that at `v.obj.right`. -/
noncomputable def relativeMatchingArrowIsoIterated (r : ReedyStructure W₁ W₂ α)
    {F G : C ⥤ D} (τ : F ⟶ G) {x : C} (v : MatchingCategory W₁ x)
    [HasLimit (matchingDiagram ⊤ (matchingDiagram W₁ F x) v)]
    [HasLimit (matchingDiagram ⊤ (matchingDiagram W₁ G x) v)]
    [HasLimit (matchingDiagram W₁ F v.obj.right)]
    [HasLimit (matchingDiagram W₁ G v.obj.right)] [HasPullbacks D] :
    Arrow.mk (relativeMatchingMap ⊤ (Functor.whiskerLeft (matchingProj W₁ x) τ) v) ≅
      Arrow.mk (relativeMatchingMap W₁ τ v.obj.right) := by
  let τ' : matchingDiagram W₁ F x ⟶ matchingDiagram W₁ G x :=
    Functor.whiskerLeft (matchingProj W₁ x) τ
  have hτ : matchingObjMap ⊤ τ' v ≫ (r.matchingObjIsoIterated G v).hom =
      (r.matchingObjIsoIterated F v).hom ≫ matchingObjMap W₁ τ v.obj.right := by
    rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq]
    apply matchingObj_hom_ext; intro w
    simp only [Category.assoc, matchingObjMap_π, matchingObjIsoIterated_inv_π_assoc,
      matchingObjIsoIterated_inv_π, matchingObjMap_π_assoc, Iso.trans_hom,
      Functor.associator_hom_app, Functor.isoWhiskerRight_hom, NatTrans.comp_app,
      Functor.whiskerRight_app, iteratedMatchingProjIso_hom_app, Category.comp_id]
    congr 1
    change F.map (𝟙 w.obj.right.obj.right) ≫ τ.app w.obj.right.obj.right =
      τ.app w.obj.right.obj.right ≫ G.map (𝟙 w.obj.right.obj.right)
    rw [F.map_id, G.map_id, Category.id_comp, Category.comp_id]
  have heq₂ : matchingMap ⊤ (matchingDiagram W₁ G x) v ≫ (r.matchingObjIsoIterated G v).hom =
      𝟙 ((matchingDiagram W₁ G x).obj v) ≫ matchingMap W₁ G v.obj.right :=
    (r.matchingMap_matchingObjIsoIterated_hom G v).trans (Category.id_comp _).symm
  refine Arrow.isoMk (Iso.refl (F.obj v.obj.right)) (asIso (pullback.map (matchingObjMap ⊤ τ' v)
      (matchingMap ⊤ (matchingDiagram W₁ G x) v) (matchingObjMap W₁ τ v.obj.right)
      (matchingMap W₁ G v.obj.right) (r.matchingObjIsoIterated F v).hom
      (𝟙 ((matchingDiagram W₁ G x).obj v)) (r.matchingObjIsoIterated G v).hom hτ heq₂)) ?_
  dsimp; apply relativeMatchingObj_hom_ext <;> simp [τ']

end ReedyStructure

end Comparisons

end HomotopicalAlgebra

/-! ### Simplicial local finiteness and `[Nontrivial]` dichotomy witnesses -/

namespace SimplexCategory

open HomotopicalAlgebra
open scoped Simplicial

@[instance_reducible]
private noncomputable def fintypeHomOfInjective {J : Type*} [Category* J] {u v : J}
    {α : Type*} [Finite α] (f : (u ⟶ v) → α) (hf : Function.Injective f) : Fintype (u ⟶ v) :=
  @Fintype.ofFinite _ (Finite.of_injective f hf)

/-- `LatchingCategory (MorphismProperty.monomorphisms SimplexCategory) x` is finite. -/
@[no_expose] noncomputable instance instFinCategoryLatching (x : SimplexCategory) :
    FinCategory (LatchingCategory (MorphismProperty.monomorphisms SimplexCategory) x) where
  fintypeObj := by
    let emb : LatchingCategory (MorphismProperty.monomorphisms SimplexCategory) x →
        Σ k : Fin x.len, (⦋k.val⦌ ⟶ x) := fun u ↦
      have hu := (mem_latchingObjProp_iff _ _ _).mp u.property
      ⟨⟨u.obj.left.len, SimplexCategory.reedyStructure.lt₂ u.obj.hom hu.1 hu.2⟩,
        eqToHom (SimplexCategory.ext rfl) ≫ u.obj.hom⟩
    have : Finite (LatchingCategory (MorphismProperty.monomorphisms SimplexCategory) x) :=
      Finite.of_injective emb fun u v huv ↦ by
        have hobj : u.obj.left = v.obj.left :=
          SimplexCategory.ext (congrArg (fun s ↦ s.1.val) huv)
        have h2 := sigma_snd_eqToHom huv
        dsimp only [emb] at h2; rw [← Category.assoc, eqToHom_trans] at h2
        have h3 : eqToHom (SimplexCategory.ext rfl) ≫ (eqToHom hobj.symm ≫ u.obj.hom) =
            eqToHom (SimplexCategory.ext rfl) ≫ v.obj.hom := by
          rw [← Category.assoc, eqToHom_trans]; exact h2
        have h4 := (cancel_epi (eqToHom (SimplexCategory.ext rfl))).mp h3
        rw [eqToHom_comp_iff] at h4
        exact ObjectProperty.FullSubcategory.ext (over_eq_of_left_eq hobj h4.symm)
    exact Fintype.ofFinite _
  fintypeHom _ _ := fintypeHomOfInjective (fun k ↦ k.hom.left)
    (fun _ _ h ↦ ObjectProperty.hom_ext _ (Over.OverMorphism.ext h))

/-- `MatchingCategory (MorphismProperty.epimorphisms SimplexCategory) x` is finite. -/
@[no_expose] noncomputable instance instFinCategoryMatching (x : SimplexCategory) :
    FinCategory (MatchingCategory (MorphismProperty.epimorphisms SimplexCategory) x) where
  fintypeObj := by
    let emb : MatchingCategory (MorphismProperty.epimorphisms SimplexCategory) x →
        Σ k : Fin x.len, (x ⟶ ⦋k.val⦌) := fun u ↦
      have hu := (mem_matchingObjProp_iff _ _ _).mp u.property
      ⟨⟨u.obj.right.len, SimplexCategory.reedyStructure.lt₁ u.obj.hom hu.1 hu.2⟩,
        u.obj.hom ≫ eqToHom (SimplexCategory.ext rfl)⟩
    have : Finite (MatchingCategory (MorphismProperty.epimorphisms SimplexCategory) x) :=
      Finite.of_injective emb fun u v huv ↦ by
        have hobj : u.obj.right = v.obj.right :=
          SimplexCategory.ext (congrArg (fun s ↦ s.1.val) huv)
        have h2 := sigma_snd_comp_eqToHom huv
        dsimp only [emb] at h2; rw [Category.assoc, eqToHom_trans] at h2
        have h3 : (u.obj.hom ≫ eqToHom hobj) ≫ eqToHom (SimplexCategory.ext rfl) =
            v.obj.hom ≫ eqToHom (SimplexCategory.ext rfl) := by simpa [Category.assoc] using h2
        exact ObjectProperty.FullSubcategory.ext
          (under_eq_of_right_eq hobj ((cancel_mono (eqToHom (SimplexCategory.ext rfl))).mp h3))
    exact Fintype.ofFinite _
  fintypeHom _ _ := fintypeHomOfInjective (fun k ↦ k.hom.right)
    (fun _ _ h ↦ ObjectProperty.hom_ext _ (Under.UnderMorphism.ext h))

/-- `LatchingCategory (MorphismProperty.epimorphisms SimplexCategory).op x` is finite. -/
@[no_expose] noncomputable instance instFinCategoryOpLatching (x : SimplexCategoryᵒᵖ) :
    FinCategory (LatchingCategory (MorphismProperty.epimorphisms SimplexCategory).op x) where
  fintypeObj := by
    let emb : LatchingCategory (MorphismProperty.epimorphisms SimplexCategory).op x →
        Σ k : Fin x.unop.len, (x.unop ⟶ ⦋k.val⦌) := fun u ↦
      have hu := (mem_latchingObjProp_iff _ _ _).mp u.property
      ⟨⟨u.obj.left.unop.len, SimplexCategory.reedyStructure.op.lt₂ u.obj.hom hu.1 hu.2⟩,
        u.obj.hom.unop ≫ eqToHom (SimplexCategory.ext rfl)⟩
    have : Finite (LatchingCategory (MorphismProperty.epimorphisms SimplexCategory).op x) :=
      Finite.of_injective emb fun u v huv ↦ by
        have hobj_u : u.obj.left.unop = v.obj.left.unop :=
          SimplexCategory.ext (congrArg (fun s ↦ s.1.val) huv)
        have hobj : u.obj.left = v.obj.left := Opposite.unop_injective hobj_u
        have h2 := sigma_snd_comp_eqToHom huv
        dsimp only [emb] at h2; rw [Category.assoc, eqToHom_trans] at h2
        have h3 : (u.obj.hom.unop ≫ eqToHom hobj_u) ≫ eqToHom (SimplexCategory.ext rfl) =
            v.obj.hom.unop ≫ eqToHom (SimplexCategory.ext rfl) := by simpa [Category.assoc] using h2
        have h4 := (cancel_mono (eqToHom (SimplexCategory.ext rfl))).mp h3
        have h5 : eqToHom hobj ≫ v.obj.hom = u.obj.hom := Quiver.Hom.unop_inj (by
          rw [unop_comp, ← h4, Category.assoc, unop_eqToHom, eqToHom_trans, eqToHom_refl,
            Category.comp_id])
        exact ObjectProperty.FullSubcategory.ext (over_eq_of_left_eq hobj h5)
    exact Fintype.ofFinite _
  fintypeHom _ _ := fintypeHomOfInjective (fun k ↦ k.hom.left.unop)
    (fun _ _ h ↦ ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Quiver.Hom.unop_inj h)))

/-- `MatchingCategory (MorphismProperty.monomorphisms SimplexCategory).op x` is finite. -/
@[no_expose] noncomputable instance instFinCategoryOpMatching (x : SimplexCategoryᵒᵖ) :
    FinCategory (MatchingCategory (MorphismProperty.monomorphisms SimplexCategory).op x) where
  fintypeObj := by
    let emb : MatchingCategory (MorphismProperty.monomorphisms SimplexCategory).op x →
        Σ k : Fin x.unop.len, (⦋k.val⦌ ⟶ x.unop) := fun u ↦
      have hu := (mem_matchingObjProp_iff _ _ _).mp u.property
      ⟨⟨u.obj.right.unop.len, SimplexCategory.reedyStructure.op.lt₁ u.obj.hom hu.1 hu.2⟩,
        eqToHom (SimplexCategory.ext rfl) ≫ u.obj.hom.unop⟩
    have : Finite (MatchingCategory (MorphismProperty.monomorphisms SimplexCategory).op x) :=
      Finite.of_injective emb fun u v huv ↦ by
        have hobj_u : u.obj.right.unop = v.obj.right.unop :=
          SimplexCategory.ext (congrArg (fun s ↦ s.1.val) huv)
        have hobj : u.obj.right = v.obj.right := Opposite.unop_injective hobj_u
        have h2 := sigma_snd_eqToHom huv
        dsimp only [emb] at h2; rw [← Category.assoc, eqToHom_trans] at h2
        have h3 : eqToHom (SimplexCategory.ext rfl) ≫ (eqToHom hobj_u.symm ≫ u.obj.hom.unop) =
            eqToHom (SimplexCategory.ext rfl) ≫ v.obj.hom.unop := by
          rw [← Category.assoc, eqToHom_trans]; exact h2
        have h4 := (cancel_epi (eqToHom (SimplexCategory.ext rfl))).mp h3
        have h5 : u.obj.hom ≫ eqToHom hobj = v.obj.hom :=
          Quiver.Hom.unop_inj (by rw [unop_comp, ← h4, unop_eqToHom])
        exact ObjectProperty.FullSubcategory.ext (under_eq_of_right_eq hobj h5)
    exact Fintype.ofFinite _
  fintypeHom _ _ := fintypeHomOfInjective (fun k ↦ k.hom.right.unop)
    (fun _ _ h ↦ ObjectProperty.hom_ext _ (Under.UnderMorphism.ext (Quiver.Hom.unop_inj h)))

/-- At `⦋0⦌ : SimplexCategory`, the latching category is empty. -/
theorem isEmpty_latchingCategory_zero :
    IsEmpty (LatchingCategory (MorphismProperty.monomorphisms SimplexCategory) ⦋0⦌) :=
  reedyStructure.isEmpty_latchingCategory_of_deg_eq_bot rfl

/-- At `⦋0⦌ : SimplexCategory`, the matching category is empty. -/
theorem isEmpty_matchingCategory_zero :
    IsEmpty (MatchingCategory (MorphismProperty.epimorphisms SimplexCategory) ⦋0⦌) :=
  reedyStructure.isEmpty_matchingCategory_of_deg_eq_bot rfl

/-- At `⦋1⦌ : SimplexCategory`, the latching category is nonempty (`δ 0 : ⦋0⦌ ⟶ ⦋1⦌`). -/
theorem nonempty_latchingCategory_one :
    Nonempty (LatchingCategory (MorphismProperty.monomorphisms SimplexCategory) ⦋1⦌) :=
  ⟨⟨Over.mk (δ (n := 0) 0), (mem_latchingObjProp_iff_deg_lt reedyStructure (f := Over.mk (δ 0))
    (MorphismProperty.monomorphisms.infer_property (δ 0))).mpr Nat.zero_lt_one⟩⟩

/-- At `⦋1⦌ : SimplexCategory`, the matching category is nonempty (`σ 0 : ⦋1⦌ ⟶ ⦋0⦌`). -/
theorem nonempty_matchingCategory_one :
    Nonempty (MatchingCategory (MorphismProperty.epimorphisms SimplexCategory) ⦋1⦌) :=
  ⟨⟨Under.mk (σ (n := 0) 0), (mem_matchingObjProp_iff_deg_lt reedyStructure (f := Under.mk (σ 0))
    (MorphismProperty.epimorphisms.infer_property (σ 0))).mpr Nat.zero_lt_one⟩⟩

/-- `[Nontrivial SimplexCategory]` dichotomy: empty at `⦋0⦌` and nonempty at `⦋1⦌`. -/
theorem latching_matching_dichotomy :
    Nontrivial SimplexCategory ∧
      IsEmpty (LatchingCategory (MorphismProperty.monomorphisms SimplexCategory) ⦋0⦌) ∧
      IsEmpty (MatchingCategory (MorphismProperty.epimorphisms SimplexCategory) ⦋0⦌) ∧
      Nonempty (LatchingCategory (MorphismProperty.monomorphisms SimplexCategory) ⦋1⦌) ∧
      Nonempty (MatchingCategory (MorphismProperty.epimorphisms SimplexCategory) ⦋1⦌) :=
  ⟨ReedyStructure.simplexCategory_nontrivial, isEmpty_latchingCategory_zero,
    isEmpty_matchingCategory_zero, nonempty_latchingCategory_one, nonempty_matchingCategory_one⟩

end SimplexCategory
