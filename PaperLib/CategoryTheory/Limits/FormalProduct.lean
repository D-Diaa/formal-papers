module

public import PaperLib.CategoryTheory.Adjunction.MultiAdjoint
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products

import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Free Product Completion (`FormalProduct`)

This module constructs the free `w`-small product completion `FormalProduct.{w} C` of an arbitrary
category `C` and establishes its universal property, opposite duality with `FormalCoproduct`,
codensity, coconnected objects, presheaf embedding, connected-limit creation and completeness
criterion, and functoriality. All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.CategoryTheory.Limits.FormalProduct`,
  `PaperLib.CategoryTheory.Limits.FormalProduct.Hom`,
  `PaperLib.CategoryTheory.Limits.FormalProduct.category`,
  `PaperLib.CategoryTheory.Limits.FormalProduct.hom_ext`,
  `PaperLib.CategoryTheory.Limits.FormalProduct.isoOfComponents`: the category of `w`-small formal
  products of objects of `C`, where morphisms `(A_i)_{i ∈ I} ⟶ (B_j)_{j ∈ J}` consist of a
  reindexing `f : J → I` and component morphisms `φ j : A_{f j} ⟶ B_j`.
* `PaperLib.CategoryTheory.Limits.FormalProduct.opEquivalence`,
  `PaperLib.CategoryTheory.Limits.FormalProduct.unopEquivalence`: canonical duality equivalences
  `(FormalProduct.{w} C)ᵒᵖ ≌ FormalCoproduct.{w} Cᵒᵖ` and
  `FormalProduct.{w} C ≌ (FormalCoproduct.{w} Cᵒᵖ)ᵒᵖ`.
* `PaperLib.CategoryTheory.Limits.FormalProduct.fan`,
  `PaperLib.CategoryTheory.Limits.FormalProduct.isLimitFan`,
  `PaperLib.CategoryTheory.Limits.FormalProduct.instHasProducts`,
  `PaperLib.CategoryTheory.Limits.FormalProduct.productIsoSelf`: explicit `w`-small products in
  `FormalProduct.{w} C` and decomposition of every formal product as a product of singletons.
* `PaperLib.CategoryTheory.Limits.FormalProduct.incl`,
  `PaperLib.CategoryTheory.Limits.FormalProduct.fullyFaithfulIncl`,
  `PaperLib.CategoryTheory.Limits.FormalProduct.isPointwiseRightKanExtensionIdIncl`,
  `PaperLib.CategoryTheory.Limits.FormalProduct.instIsRightKanExtensionIdIncl`: the full embedding
  `C ⥤ FormalProduct.{w} C` and its codensity (`𝟭 (FormalProduct.{w} C)` is the pointwise right
  Kan extension of `incl C` along itself).
* `PaperLib.CategoryTheory.Limits.FormalProduct.IsCoconnected`,
  `PaperLib.CategoryTheory.Limits.FormalProduct.isCoconnected_iff_essImage_incl`:
  characterization of coconnected objects of `FormalProduct.{w} C` as precisely the essential
  image of `incl C`.
* `PaperLib.CategoryTheory.Limits.FormalProduct.isLeftAdjoint_incl_iff_hasProducts`:
  `incl C` admits a right adjoint if and only if `C` has all `w`-small products.
* `PaperLib.CategoryTheory.Limits.FormalProduct.coyonedaOp`,
  `PaperLib.CategoryTheory.Limits.FormalProduct.fullyFaithfulCoyonedaOp`,
  `PaperLib.CategoryTheory.Limits.FormalProduct.essImage_coyonedaOp_iff`: full embedding
  `FormalProduct.{v} C ⥤ (C ⥤ Type v)ᵒᵖ` whose essential image consists of `v`-small products of
  corepresentable functors.
* `PaperLib.CategoryTheory.Limits.FormalProduct.extend`,
  `PaperLib.CategoryTheory.Limits.FormalProduct.productPreservingEquivalence`: universal equivalence
  `(C ⥤ D) ≌ (ProductPreserving.{w} C D).FullSubcategory` via pointwise right Kan extension and
  restriction along `incl C` whenever `D` has `w`-small products.
* `PaperLib.CategoryTheory.Limits.FormalProduct.instCreatesLimitsOfShapeInclOfIsConnected`,
  `PaperLib.CategoryTheory.Limits.FormalProduct.hasLimitsOfSize_iff_hasConnectedLimits`:
  creation of connected limits by `incl C` and completeness characterization of
  `FormalProduct.{w} C`.
* `PaperLib.CategoryTheory.Limits.FormalProduct.map`,
  `PaperLib.CategoryTheory.Limits.FormalProduct.incl_comp_map`,
  `PaperLib.CategoryTheory.Limits.FormalProduct.instIsRightKanExtensionMap`,
  `PaperLib.CategoryTheory.Limits.FormalProduct.mapUniqueUpToIso`: strict extension
  `FormalProduct.map U` of a functor `U : C ⥤ D`, identification with the right Kan extension of
  `U ⋙ incl D` along `incl C`, and uniqueness up to natural isomorphism.

## References

* H. Hu and W. Tholen, *Limits in free coproduct completions*, Journal of Pure and Applied
  Algebra (1995), `doi:10.1016/0022-4049(94)00153-7`.
* J. Adámek and J. Rosický, *Locally Presentable and Accessible Categories*, London Mathematical
  Society Lecture Note Series **189**, Cambridge University Press, 1994,
  `doi:10.1017/cbo9780511600579`, ISBN `0-521-42261-2`.
* F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*, Encyclopedia of
  Mathematics and its Applications **50**, Cambridge University Press, 1994,
  `doi:10.1017/cbo9780511525858`, ISBN `0-521-44178-1`.
-/

public section

universe w v v₁ v₂ u u₁ u₂

namespace PaperLib.CategoryTheory.Limits

open _root_.Opposite _root_.CategoryTheory
open _root_.CategoryTheory.Functor _root_.CategoryTheory.Limits

/-! ### 1. Definition, Category Structure, and Duality with `FormalCoproduct` -/

section Basic
variable (C : Type u) [Category.{v} C]

/-- A `w`-small formal product in `C` is a `w`-indexed family `obj : I → C`, representing the
formal product `∏_{i : I} obj i`. -/
structure FormalProduct where
  /-- The indexing type of the formal product. -/
  I : Type w
  /-- The `i`-th factor object in `C`. -/
  obj (i : I) : C

namespace FormalProduct
variable {C}

/-- A morphism `(A_i)_{i ∈ X.I} ⟶ (B_j)_{j ∈ Y.I}` in `FormalProduct.{w} C` consists of a
contravariant reindexing map `f : Y.I → X.I` together with a component morphism
`φ j : X.obj (f j) ⟶ Y.obj j` for each `j : Y.I`. -/
structure Hom (X Y : FormalProduct.{w} C) where
  /-- The contravariant function on indexing types. -/
  f : Y.I → X.I
  /-- The component morphism in `C` for each target index. -/
  φ (j : Y.I) : X.obj (f j) ⟶ Y.obj j

/-- The category structure on `FormalProduct.{w} C`. -/
@[simps!] instance category : Category (FormalProduct.{w} C) where
  Hom := Hom
  id _ := { f := id, φ := fun _ ↦ 𝟙 _ }
  comp α β := { f := α.f ∘ β.f, φ := fun j ↦ α.φ (β.f j) ≫ β.φ j }
  id_comp α := by cases α; simp [Function.comp_def]
  comp_id α := by cases α; simp [Function.comp_def]
  assoc α β γ := by cases α; cases β; cases γ; simp [Function.comp_def, Category.assoc]

/-- Extensionality for morphisms in `FormalProduct.{w} C`. -/
@[ext (iff := false)]
lemma hom_ext {X Y : FormalProduct.{w} C} {α β : X ⟶ Y} (h₁ : α.f = β.f)
    (h₂ : ∀ j : Y.I, eqToHom (by rw [h₁]) ≫ α.φ j = β.φ j) : α = β := by
  obtain ⟨f, F⟩ := α; obtain ⟨g, G⟩ := β; obtain rfl : f = g := h₁
  obtain rfl : F = G := by funext j; simpa using h₂ j
  rfl

/-- Characterization of equality of morphisms in `FormalProduct.{w} C`. -/
lemma hom_ext_iff {X Y : FormalProduct.{w} C} (α β : X ⟶ Y) :
    α = β ↔ ∃ h₁ : α.f = β.f, ∀ j : Y.I, eqToHom (by rw [h₁]) ≫ α.φ j = β.φ j :=
  ⟨fun h ↦ h ▸ ⟨rfl, fun _ ↦ by simp⟩, fun ⟨h₁, h₂⟩ ↦ hom_ext h₁ h₂⟩

/-- Componentwise characterization of equality of morphisms in `FormalProduct.{w} C`. -/
lemma hom_ext_iff' {X Y : FormalProduct.{w} C} (α β : X ⟶ Y) :
    α = β ↔ ∀ j : Y.I, ∃ h₁ : α.f j = β.f j, eqToHom (by rw [h₁]) ≫ α.φ j = β.φ j :=
  ⟨fun h ↦ h ▸ fun _ ↦ ⟨rfl, by simp⟩,
    fun h ↦ hom_ext (funext fun j ↦ (h j).1) (fun j ↦ (h j).2)⟩

private lemma eqToHom_comp_iso_inv {X Y : FormalProduct.{w} C} (e : Y.I ≃ X.I)
    (h : ∀ j : Y.I, X.obj (e j) ≅ Y.obj j) (j j' : Y.I) (hj : j' = j)
    (p₁ : Y.obj j = Y.obj j') (p₂ : X.obj (e j') = X.obj (e j)) :
    eqToHom p₁ ≫ (h j').inv ≫ eqToHom p₂ = (h j).inv := by subst hj; simp

/-- Construct an isomorphism in `FormalProduct.{w} C` from an equivalence of indexing types and
componentwise isomorphisms. -/
@[expose, simps!] def isoOfComponents {X Y : FormalProduct.{w} C} (e : Y.I ≃ X.I)
    (h : ∀ j : Y.I, X.obj (e j) ≅ Y.obj j) : X ≅ Y where
  hom := { f := e, φ := fun j ↦ (h j).hom }
  inv := { f := e.symm, φ := fun i ↦ (h (e.symm i)).inv ≫ eqToHom (by simp) }
  hom_inv_id := hom_ext (funext fun i ↦ e.apply_symm_apply i) fun i ↦ by
    simp only [category_comp_φ, category_id_φ]; rw [Iso.hom_inv_id_assoc]; simp
  inv_hom_id := hom_ext (funext fun j ↦ e.symm_apply_apply j) fun j ↦ by
    simp only [category_comp_φ, category_id_φ]
    rw [← Category.assoc, eqToHom_comp_iso_inv e h j (e.symm (e j)) (e.symm_apply_apply j) _ _,
      Iso.inv_hom_id]; rfl

/-- An isomorphism in `FormalProduct.{w} C` induces an equivalence of indexing types. -/
@[expose, simps] def equivOfIso {X Y : FormalProduct.{w} C} (e : X ≅ Y) : Y.I ≃ X.I where
  toFun := e.hom.f
  invFun := e.inv.f
  left_inv j := congrFun (congrArg Hom.f e.inv_hom_id) j
  right_inv i := congrFun (congrArg Hom.f e.hom_inv_id) i

variable (C) in
/-- Forward duality functor `(FormalProduct.{w} C)ᵒᵖ ⥤ FormalCoproduct.{w} Cᵒᵖ`. -/
@[expose, implicit_reducible, simps]
def opToFormalCoproduct : (FormalProduct.{w} C)ᵒᵖ ⥤ FormalCoproduct.{w} Cᵒᵖ where
  obj X := ⟨X.unop.I, fun i ↦ op (X.unop.obj i)⟩
  map α := ⟨α.unop.f, fun j ↦ (α.unop.φ j).op⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (C) in
/-- Backward duality functor `FormalCoproduct.{w} Cᵒᵖ ⥤ (FormalProduct.{w} C)ᵒᵖ`. -/
@[expose, implicit_reducible, simps]
def formalCoproductToOp : FormalCoproduct.{w} Cᵒᵖ ⥤ (FormalProduct.{w} C)ᵒᵖ where
  obj X := op ⟨X.I, fun i ↦ (X.obj i).unop⟩
  map α := Quiver.Hom.op ⟨α.f, fun j ↦ (α.φ j).unop⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (C) in
/-- Canonical duality equivalence `(FormalProduct.{w} C)ᵒᵖ ≌ FormalCoproduct.{w} Cᵒᵖ`. -/
@[expose, simps!] def opEquivalence : (FormalProduct.{w} C)ᵒᵖ ≌ FormalCoproduct.{w} Cᵒᵖ where
  functor := opToFormalCoproduct C
  inverse := formalCoproductToOp C
  unitIso := NatIso.ofComponents
    (fun _ ↦ Iso.op ⟨{ f := id, φ := fun _ ↦ 𝟙 _ }, { f := id, φ := fun _ ↦ 𝟙 _ },
      hom_ext rfl fun _ ↦ by change eqToHom _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _; simp,
      hom_ext rfl fun _ ↦ by change eqToHom _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _; simp⟩)
    (fun ⟨⟨f₁, _⟩⟩ ↦ Quiver.Hom.unop_inj <| congrArg (Hom.mk (C := C) f₁)
      (funext fun _ ↦ (Category.id_comp _).trans (Category.comp_id _).symm))
  counitIso := NatIso.ofComponents
    (fun _ ↦ ⟨{ f := id, φ := fun _ ↦ 𝟙 _ }, { f := id, φ := fun _ ↦ 𝟙 _ },
      FormalCoproduct.hom_ext rfl fun _ ↦ by change (𝟙 _ ≫ 𝟙 _) ≫ eqToHom _ = 𝟙 _; simp,
      FormalCoproduct.hom_ext rfl fun _ ↦ by change (𝟙 _ ≫ 𝟙 _) ≫ eqToHom _ = 𝟙 _; simp⟩)
    (fun ⟨f₁, _⟩ ↦ congrArg (FormalCoproduct.Hom.mk f₁)
      (funext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm))
  functor_unitIso_comp _ :=
    congrArg (FormalCoproduct.Hom.mk _) (funext fun _ ↦ Category.comp_id _)

variable (C) in
/-- Canonical duality equivalence `FormalProduct.{w} C ≌ (FormalCoproduct.{w} Cᵒᵖ)ᵒᵖ`. -/
@[expose, simps!] def unopEquivalence : FormalProduct.{w} C ≌ (FormalCoproduct.{w} Cᵒᵖ)ᵒᵖ :=
  (opOpEquivalence (FormalProduct.{w} C)).symm.trans (opEquivalence C).op

end FormalProduct
end Basic

/-! ### 2. Small Products in `FormalProduct.{w} C` -/

namespace FormalProduct
section Products
variable {C : Type u} [Category.{v} C] (J : Type w) (F : J → FormalProduct.{w} C)

/-- The explicit product fan of a `w`-indexed family of formal products. -/
@[expose, implicit_reducible] def fan : Fan F :=
  Fan.mk ⟨(j : J) × (F j).I, fun p ↦ (F p.1).obj p.2⟩
    fun j ↦ ⟨fun i ↦ ⟨j, i⟩, fun i ↦ 𝟙 ((F j).obj i)⟩

@[simp] lemma fan_pt_I : (fan J F).pt.I = ((j : J) × (F j).I) := rfl

@[simp] lemma fan_pt_obj (p : (j : J) × (F j).I) : (fan J F).pt.obj p = (F p.1).obj p.2 := rfl

@[simp] lemma fan_proj_f (j : J) (i : (F j).I) : ((fan J F).proj j).f i = ⟨j, i⟩ := rfl

@[simp] lemma fan_proj_φ (j : J) (i : (F j).I) : ((fan J F).proj j).φ i = 𝟙 ((F j).obj i) := rfl

/-- Universal bijection for morphisms into the explicit product fan `fan J F`. -/
@[expose, simps!] def fanHomEquiv (T : FormalProduct.{w} C) :
    (T ⟶ (fan J F).pt) ≃ ((j : J) → (T ⟶ F j)) where
  toFun m j := m ≫ (fan J F).proj j
  invFun s := ⟨fun p ↦ (s p.1).f p.2, fun p ↦ (s p.1).φ p.2⟩
  left_inv := fun ⟨mf, mφ⟩ ↦ congrArg (Hom.mk mf) (funext fun ⟨j, i⟩ ↦ Category.comp_id (mφ ⟨j, i⟩))
  right_inv s := funext fun j ↦
    (congrArg (Hom.mk (s j).f) (funext fun i ↦ Category.comp_id ((s j).φ i))).trans
      (by cases s j; rfl)

/-- The explicit fan `fan J F` is a limit cone (product) in `FormalProduct.{w} C`. -/
def isLimitFan : IsLimit (fan J F) :=
  Fan.IsLimit.mk (fan J F) (fun s ↦ (fanHomEquiv J F s.pt).symm s.proj)
    (fun s j ↦ congrFun ((fanHomEquiv J F s.pt).right_inv s.proj) j)
    (fun _ _ h ↦ (Equiv.eq_symm_apply _).2 (funext h))

/-- `FormalProduct.{w} C` has all `w`-small products. -/
instance instHasProducts : HasProducts.{w} (FormalProduct.{w} C) :=
  hasProducts_of_limit_fans _ (isLimitFan _)

/-- Canonical isomorphism between the chosen product `∏ᶜ F` and `(fan J F).pt`. -/
noncomputable def productIsoFanPt : ∏ᶜ F ≅ (fan J F).pt :=
  limit.isoLimitCone ⟨fan J F, isLimitFan J F⟩

@[reassoc (attr := simp)] lemma productIsoFanPt_hom_comp_proj (j : J) :
    (productIsoFanPt J F).hom ≫ (fan J F).proj j = Pi.π F j :=
  limit.isoLimitCone_hom_π ⟨fan J F, isLimitFan J F⟩ ⟨j⟩

@[reassoc (attr := simp)] lemma productIsoFanPt_inv_comp_π (j : J) :
    (productIsoFanPt J F).inv ≫ Pi.π F j = (fan J F).proj j :=
  limit.isoLimitCone_inv_π ⟨fan J F, isLimitFan J F⟩ ⟨j⟩

end Products

/-! ### 3. Inclusion `incl`, Codensity, and Coconnected Objects -/

section Incl
variable {C : Type u} [Category.{v} C]

variable (C) in
/-- The canonical embedding `C ⥤ FormalProduct.{w} C` sending an object to the `PUnit`-indexed
singleton family. -/
@[expose, implicit_reducible, simps!] def incl : C ⥤ FormalProduct.{w} C where
  obj A := ⟨PUnit, fun _ ↦ A⟩
  map f := ⟨fun _ ↦ PUnit.unit, fun _ ↦ f⟩

/-- A morphism `X ⟶ (incl C).obj A` constructed from an index `i : X.I` and `f : X.obj i ⟶ A`. -/
@[expose, implicit_reducible, simps!] def Hom.toIncl {X : FormalProduct.{w} C} {A : C}
    (i : X.I) (f : X.obj i ⟶ A) : X ⟶ (incl C).obj A := ⟨fun _ ↦ i, fun _ ↦ f⟩

/-- Extract the index and component morphism of a map `X ⟶ (incl C).obj A`. -/
@[expose, simps] def Hom.toSigma {X : FormalProduct.{w} C} {A : C} (α : X ⟶ (incl C).obj A) :
    Σ i : X.I, X.obj i ⟶ A := ⟨α.f PUnit.unit, α.φ PUnit.unit⟩

/-- Equivalence `(X ⟶ (incl C).obj A) ≃ Σ i : X.I, X.obj i ⟶ A`. -/
@[expose, simps!] def toInclHomEquiv (X : FormalProduct.{w} C) (A : C) :
    (X ⟶ (incl C).obj A) ≃ (i : X.I) × (X.obj i ⟶ A) where
  toFun α := α.toSigma
  invFun p := Hom.toIncl p.1 p.2
  left_inv := fun ⟨_, αφ⟩ ↦ hom_ext (funext fun ⟨⟩ ↦ rfl) fun ⟨⟩ ↦ Category.id_comp (αφ PUnit.unit)
  right_inv _ := rfl

/-- Equivalence `((incl C).obj A ⟶ X) ≃ ∀ i : X.I, A ⟶ X.obj i`. -/
@[expose, simps!] def fromInclHomEquiv (A : C) (X : FormalProduct.{w} C) :
    ((incl C).obj A ⟶ X) ≃ ((i : X.I) → (A ⟶ X.obj i)) where
  toFun α i := α.φ i
  invFun s := ⟨fun _ ↦ PUnit.unit, s⟩
  left_inv α := hom_ext (funext fun _ ↦ rfl) fun _ ↦ by simp
  right_inv _ := rfl

/-- `FormalProduct.incl C` is fully faithful. -/
@[expose, simps!] def fullyFaithfulIncl : (incl.{w} C).FullyFaithful where
  preimage f := f.φ PUnit.unit
  map_preimage f := hom_ext (funext fun _ ↦ rfl) fun ⟨⟩ ↦ by simp
  preimage_map _ := rfl

/-- `FormalProduct.incl C` is full. -/
instance instFullIncl : (incl.{w} C).Full := (fullyFaithfulIncl (C := C)).full

/-- `FormalProduct.incl C` is faithful. -/
instance instFaithfulIncl : (incl.{w} C).Faithful := (fullyFaithfulIncl (C := C)).faithful

/-- The family of singleton formal products `(incl C).obj (X.obj i)` indexed by `X.I`. -/
@[expose, implicit_reducible] def toFun (X : FormalProduct.{w} C) : X.I → FormalProduct.{w} C :=
  fun i ↦ (incl C).obj (X.obj i)

@[simp] lemma toFun_apply (X : FormalProduct.{w} C) (i : X.I) :
    X.toFun i = (incl C).obj (X.obj i) := rfl

/-- The explicit product fan `fan X.I X.toFun` has cone point isomorphic to `X`. -/
@[implicit_reducible] def fanPtIsoSelf (X : FormalProduct.{w} C) : (fan X.I X.toFun).pt ≅ X :=
  isoOfComponents (Equiv.sigmaPUnit X.I).symm fun _ ↦ Iso.refl _

@[reassoc (attr := simp)] lemma fanPtIsoSelf_inv_comp_proj (X : FormalProduct.{w} C) (i : X.I) :
    (fanPtIsoSelf X).inv ≫ (fan X.I X.toFun).proj i = Hom.toIncl i (𝟙 (X.obj i)) :=
  congrArg (Hom.mk (fun _ ↦ i)) <| funext fun ⟨⟩ ↦ by
    change (𝟙 (X.obj i) ≫ eqToHom _) ≫ 𝟙 (X.obj i) = 𝟙 (X.obj i)
    rw [Category.comp_id, Category.id_comp]; exact eqToHom_refl _ _

@[reassoc (attr := simp)] lemma fanPtIsoSelf_hom_comp_toIncl (X : FormalProduct.{w} C) (i : X.I) :
    (fanPtIsoSelf X).hom ≫ Hom.toIncl i (𝟙 (X.obj i)) = (fan X.I X.toFun).proj i :=
  (Iso.eq_inv_comp _).1 (fanPtIsoSelf_inv_comp_proj X i).symm

/-- Canonical fan expressing `X` as the product of its singleton components. -/
@[expose, implicit_reducible] def selfFan (X : FormalProduct.{w} C) : Fan X.toFun :=
  Fan.mk X fun i ↦ Hom.toIncl i (𝟙 (X.obj i))

@[simp] lemma selfFan_pt (X : FormalProduct.{w} C) : (selfFan X).pt = X := rfl

@[simp] lemma selfFan_proj (X : FormalProduct.{w} C) (i : X.I) :
    (selfFan X).proj i = Hom.toIncl i (𝟙 (X.obj i)) := rfl

/-- Every `X : FormalProduct.{w} C` is the product of its singleton factors. -/
def isLimitSelfFan (X : FormalProduct.{w} C) : IsLimit (selfFan X) :=
  IsLimit.ofIsoLimit (isLimitFan X.I X.toFun) <| Cone.ext (fanPtIsoSelf X) fun ⟨i⟩ ↦ by
    change (fan X.I X.toFun).proj i = (fanPtIsoSelf X).hom ≫ Hom.toIncl i (𝟙 (X.obj i)); simp

/-- Every `X : FormalProduct.{w} C` is canonically isomorphic to `∏ᶜ X.toFun`. -/
noncomputable def productIsoSelf (X : FormalProduct.{w} C) : ∏ᶜ X.toFun ≅ X :=
  productIsoFanPt X.I X.toFun ≪≫ fanPtIsoSelf X

@[reassoc (attr := simp)] lemma productIsoSelf_inv_comp_π (X : FormalProduct.{w} C) (i : X.I) :
    (productIsoSelf X).inv ≫ Pi.π X.toFun i = Hom.toIncl i (𝟙 (X.obj i)) := by
  simp [productIsoSelf]

@[reassoc (attr := simp)] lemma productIsoSelf_hom_comp_toIncl (X : FormalProduct.{w} C) (i : X.I) :
    (productIsoSelf X).hom ≫ Hom.toIncl i (𝟙 (X.obj i)) = Pi.π X.toFun i :=
  (Iso.eq_inv_comp _).1 (productIsoSelf_inv_comp_π X i).symm

/-- `FormalProduct.incl C` is codense: `(𝟭 (FormalProduct.{w} C), (incl C).rightUnitor.hom)` is a
pointwise right Kan extension of `incl C` along itself. -/
noncomputable def isPointwiseRightKanExtensionIdIncl :
    (Functor.RightExtension.mk (𝟭 (FormalProduct.{w} C))
      (incl.{w} C).rightUnitor.hom).IsPointwiseRightKanExtension := fun X ↦
  let fanS (s : Cone (StructuredArrow.proj X (incl C) ⋙ incl C)) : Fan X.toFun :=
    Fan.mk s.pt fun i ↦ s.π.app (StructuredArrow.mk (Hom.toIncl i (𝟙 (X.obj i))))
  { lift := fun s ↦ (isLimitSelfFan X).lift (fanS s)
    fac := fun s g ↦ by
      obtain ⟨A, f, rfl⟩ := StructuredArrow.mk_surjective g
      let i : X.I := f.f PUnit.unit; let φ : X.obj i ⟶ A := f.φ PUnit.unit
      let u : StructuredArrow.mk (Hom.toIncl i (𝟙 (X.obj i))) ⟶ StructuredArrow.mk f :=
        StructuredArrow.homMk φ (hom_ext (funext fun ⟨⟩ ↦ rfl) fun ⟨⟩ ↦ by simp [i, φ])
      have hw := s.w u; dsimp [u] at hw
      have hfac := (isLimitSelfFan X).fac (fanS s) ⟨i⟩; dsimp [selfFan, fanS] at hfac
      have hf : Hom.toIncl i (𝟙 (X.obj i)) ≫ (incl C).map φ = f :=
        hom_ext (funext fun ⟨⟩ ↦ rfl) fun ⟨⟩ ↦ by simp [i, φ]
      calc
        (isLimitSelfFan X).lift (fanS s) ≫
            ((RightExtension.mk (𝟭 (FormalProduct.{w} C))
              (incl.{w} C).rightUnitor.hom).coneAt X).π.app (StructuredArrow.mk f)
            = (isLimitSelfFan X).lift (fanS s) ≫ f := by dsimp; rw [Category.comp_id]
        _ = (isLimitSelfFan X).lift (fanS s) ≫ (Hom.toIncl i (𝟙 (X.obj i)) ≫ (incl C).map φ) :=
              congrArg ((isLimitSelfFan X).lift (fanS s) ≫ ·) hf.symm
        _ = ((isLimitSelfFan X).lift (fanS s) ≫ Hom.toIncl i (𝟙 (X.obj i))) ≫ (incl C).map φ :=
              (Category.assoc _ _ _).symm
        _ = s.π.app (StructuredArrow.mk f) := by rw [hfac, hw]
    uniq := fun s m hm ↦ (isLimitSelfFan X).hom_ext fun ⟨i⟩ ↦ by
      have hfac := (isLimitSelfFan X).fac (fanS s) ⟨i⟩
      have hmi := hm (StructuredArrow.mk (Hom.toIncl i (𝟙 (X.obj i))))
      dsimp [selfFan, fanS] at hfac hmi ⊢; rw [Category.comp_id] at hmi; exact hmi.trans hfac.symm }

/-- `𝟭 (FormalProduct.{w} C)` is a right Kan extension of `incl C` along `incl C`. -/
instance instIsRightKanExtensionIdIncl :
    (𝟭 (FormalProduct.{w} C)).IsRightKanExtension (incl.{w} C).rightUnitor.hom :=
  isPointwiseRightKanExtensionIdIncl.isRightKanExtension

/-- An object `X` of `D` with `w`-small products is `w`-coconnected if `Σ j, (F j ⟶ X) → (∏ᶜ F ⟶ X)`
is bijective for every `w`-indexed family `F : J → D`. -/
@[expose] def IsCoconnected {D : Type u₁} [Category.{v₁} D] [HasProducts.{w} D] (X : D) : Prop :=
  ∀ (J : Type w) (F : J → D),
    Function.Bijective (fun p : (j : J) × (F j ⟶ X) ↦ Pi.π F p.1 ≫ p.2)

/-- Definitional unfolding of `FormalProduct.IsCoconnected`. -/
theorem isCoconnected_def {D : Type u₁} [Category.{v₁} D] [HasProducts.{w} D] (X : D) :
    IsCoconnected.{w} X = ∀ (J : Type w) (F : J → D),
      Function.Bijective (fun p : (j : J) × (F j ⟶ X) ↦ Pi.π F p.1 ≫ p.2) := rfl

/-- `IsCoconnected` is invariant under isomorphism. -/
lemma IsCoconnected.of_iso {D : Type u₁} [Category.{v₁} D] [HasProducts.{w} D]
    {X Y : D} (hX : IsCoconnected.{w} X) (e : X ≅ Y) : IsCoconnected.{w} Y := fun J F ↦ by
  have he : (fun p : (j : J) × (F j ⟶ Y) ↦ Pi.π F p.1 ≫ p.2) =
      (fun f : ∏ᶜ F ⟶ X ↦ f ≫ e.hom) ∘ (fun p : (j : J) × (F j ⟶ X) ↦ Pi.π F p.1 ≫ p.2) ∘
        (fun p : (j : J) × (F j ⟶ Y) ↦ ⟨p.1, p.2 ≫ e.inv⟩) := by funext ⟨j, g⟩; simp
  rw [he]
  refine Function.Bijective.comp ⟨fun _ _ h ↦ (cancel_mono e.hom).1 h,
    fun f ↦ ⟨f ≫ e.inv, by simp⟩⟩ (Function.Bijective.comp (hX J F) ?_)
  refine ⟨fun ⟨j₁, g₁⟩ ⟨j₂, g₂⟩ h ↦ ?_, fun ⟨j, g⟩ ↦ ⟨⟨j, g ≫ e.hom⟩, by simp⟩⟩
  obtain ⟨rfl, hg⟩ := Sigma.mk.inj h
  obtain rfl : g₁ = g₂ := (cancel_mono e.inv).1 (eq_of_heq hg); rfl

/-- `IsCoconnected` is preserved and reflected by isomorphisms. -/
lemma isCoconnected_iff_of_iso {D : Type u₁} [Category.{v₁} D] [HasProducts.{w} D]
    {X Y : D} (e : X ≅ Y) : IsCoconnected.{w} X ↔ IsCoconnected.{w} Y :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Every object `(incl C).obj A` is `w`-coconnected in `FormalProduct.{w} C`. -/
lemma isCoconnected_incl_obj (A : C) : IsCoconnected.{w} ((incl.{w} C).obj A) := fun J F ↦ by
  have hcomp : (fun p : (j : J) × (F j ⟶ (incl C).obj A) ↦ Pi.π F p.1 ≫ p.2) =
      (fun g : (fan J F).pt ⟶ (incl C).obj A ↦ (productIsoFanPt J F).hom ≫ g) ∘
        (fun p : (j : J) × (F j ⟶ (incl C).obj A) ↦ (fan J F).proj p.1 ≫ p.2) := by
    funext ⟨j, g⟩; simp
  rw [hcomp]
  refine Function.Bijective.comp ⟨fun _ _ h ↦ (cancel_epi (productIsoFanPt J F).hom).1 h,
    fun g ↦ ⟨(productIsoFanPt J F).inv ≫ g, by simp⟩⟩ ⟨?_, ?_⟩
  · rintro ⟨j₁, g₁⟩ ⟨j₂, g₂⟩ h
    obtain ⟨rfl, hf₂⟩ := Sigma.mk.inj (congrFun (congrArg Hom.f h) PUnit.unit)
    have hf₂' : g₁.f PUnit.unit = g₂.f PUnit.unit := eq_of_heq hf₂
    have hφ : eqToHom (by rw [hf₂']) ≫ g₁.φ PUnit.unit = g₂.φ PUnit.unit := by
      simpa [fan] using ((hom_ext_iff _ _).1 h).2 PUnit.unit
    obtain rfl : g₁ = g₂ := hom_ext (funext fun ⟨⟩ ↦ hf₂') fun ⟨⟩ ↦ hφ; rfl
  · rintro ⟨gf, gφ⟩
    let p : (j : J) × (F j).I := gf PUnit.unit
    have hf : ((fan J F).proj p.1 ≫ Hom.toIncl p.2 (gφ PUnit.unit)).f = gf :=
      funext fun ⟨⟩ ↦ Sigma.eta (gf PUnit.unit)
    refine ⟨⟨p.1, Hom.toIncl p.2 (gφ PUnit.unit)⟩, hom_ext hf fun ⟨⟩ ↦ ?_⟩
    dsimp [fan, Hom.toIncl, p]; rw [Category.id_comp]
    exact eqToHom_refl _ (congrArg (fan J F).pt.obj (Sigma.eta (gf PUnit.unit)).symm) ▸
      Category.id_comp (gφ PUnit.unit)

/-- Every `w`-coconnected object of `FormalProduct.{w} C` lies in the essential image of `incl`. -/
lemma essImage_incl_of_isCoconnected {X : FormalProduct.{w} C}
    (hX : IsCoconnected.{w} X) : (incl.{w} C).essImage X := by
  obtain ⟨⟨i₀, g⟩, hg⟩ := (hX X.I X.toFun).2 (productIsoSelf X).hom
  have hcomp : Hom.toIncl i₀ (𝟙 (X.obj i₀)) ≫ g = 𝟙 X := by
    have h1 := congrArg (fun k ↦ (productIsoSelf X).inv ≫ k) hg
    dsimp at h1; rw [Iso.inv_hom_id, ← Category.assoc, productIsoSelf_inv_comp_π] at h1; exact h1
  have huniq : ∀ i : X.I, i = i₀ := fun i ↦ (congrFun (congrArg Hom.f hcomp) i).symm
  let e : PUnit.{w + 1} ≃ X.I :=
    { toFun := fun _ ↦ i₀, invFun := fun _ ↦ PUnit.unit,
      left_inv := fun ⟨⟩ ↦ rfl, right_inv := fun i ↦ (huniq i).symm }
  exact ⟨X.obj i₀, ⟨isoOfComponents e.symm fun i ↦ eqToIso (by rw [huniq i]; rfl)⟩⟩

/-- An object of `FormalProduct.{w} C` is `w`-coconnected iff it lies in `(incl C).essImage`. -/
@[simp, grind =] theorem isCoconnected_iff_essImage_incl (X : FormalProduct.{w} C) :
    IsCoconnected.{w} X ↔ (incl.{w} C).essImage X :=
  ⟨essImage_incl_of_isCoconnected, fun ⟨A, ⟨e⟩⟩ ↦ (isCoconnected_incl_obj A).of_iso e⟩

end Incl

/-! ### 4. Right Adjoint to `incl C` iff `C` Has Products -/

section RightAdjoint
variable {C : Type u} [Category.{v} C]

/-- When `C` has `w`-small products, the functor sending `X : FormalProduct.{w} C` to `∏ᶜ X.obj`. -/
@[expose, implicit_reducible, simps]
noncomputable def piFunctor [HasProducts.{w} C] : FormalProduct.{w} C ⥤ C where
  obj X := ∏ᶜ X.obj
  map α := Pi.lift fun j ↦ Pi.π _ (α.f j) ≫ α.φ j
  map_id _ := Pi.hom_ext _ _ fun _ ↦ by simp
  map_comp _ _ := Pi.hom_ext _ _ fun _ ↦ by simp

/-- The adjunction `incl C ⊣ piFunctor` when `C` has `w`-small products. -/
noncomputable def inclAdjunctionPi [HasProducts.{w} C] : incl.{w} C ⊣ piFunctor (C := C) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A X ↦ (fromInclHomEquiv A X).trans
        { toFun := fun s ↦ Pi.lift s
          invFun := fun f i ↦ f ≫ Pi.π X.obj i
          left_inv := fun s ↦ by funext i; simp
          right_inv := fun f ↦ Pi.hom_ext _ _ fun i ↦ by simp }
      homEquiv_naturality_left_symm := fun _ _ ↦ hom_ext (funext fun _ ↦ rfl) fun _ ↦ by simp
      homEquiv_naturality_right := fun _ _ ↦ Pi.hom_ext _ _ fun _ ↦ by simp }

/-- `FormalProduct.incl.{w} C` is a left adjoint if and only if `C` has all `w`-small products. -/
theorem isLeftAdjoint_incl_iff_hasProducts :
    (incl.{w} C).IsLeftAdjoint ↔ HasProducts.{w} C := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ (inclAdjunctionPi (C := C)).isLeftAdjoint⟩
  let adj : incl.{w} C ⊣ (incl.{w} C).rightAdjoint := Adjunction.ofIsLeftAdjoint (incl.{w} C)
  refine hasProducts_of_limit_fans
    (fun {J} F ↦ Fan.mk ((incl.{w} C).rightAdjoint.obj ⟨J, F⟩)
      fun j ↦ (adj.counit.app (⟨J, F⟩ : FormalProduct.{w} C)).φ j) fun {J} F ↦ ?_
  let X : FormalProduct.{w} C := ⟨J, F⟩
  let c : Fan F := Fan.mk ((incl.{w} C).rightAdjoint.obj X) fun j ↦ (adj.counit.app X).φ j
  refine Fan.IsLimit.mk c (fun s ↦ adj.homEquiv s.pt X ⟨fun _ ↦ PUnit.unit, s.proj⟩)
    (fun s j ↦ ?_) (fun s m hm ↦ ?_)
  · have hinv : (adj.homEquiv s.pt X).symm
        (adj.homEquiv s.pt X ⟨fun _ ↦ PUnit.unit, s.proj⟩) = ⟨fun _ ↦ PUnit.unit, s.proj⟩ :=
      (adj.homEquiv s.pt X).left_inv ⟨fun _ ↦ PUnit.unit, s.proj⟩
    rw [Adjunction.homEquiv_counit] at hinv; simpa [c] using ((hom_ext_iff _ _).1 hinv).2 j
  · refine (adj.homEquiv s.pt X).symm.injective ?_
    rw [(adj.homEquiv s.pt X).symm_apply_apply]; refine hom_ext (funext fun _ ↦ rfl) fun j ↦ ?_
    rw [Adjunction.homEquiv_counit]; simpa [c] using hm j

end RightAdjoint

/-! ### 5. Full Embedding into `(C ⥤ Type v)ᵒᵖ` -/

section CoyonedaEmbedding
variable (C : Type u) [Category.{v} C]

/-- Contravariant full embedding `FormalProduct.{v} C ⥤ (C ⥤ Type v)ᵒᵖ` sending `(A_i)_{i ∈ I}` to
`op (∐ i : I, coyoneda.obj (op (A_i)))`. -/
@[expose, implicit_reducible, simps]
noncomputable def coyonedaOp : FormalProduct.{v} C ⥤ (C ⥤ Type v)ᵒᵖ where
  obj X := op (∐ fun i : X.I ↦ coyoneda.obj (op (X.obj i)))
  map {X Y} α := Quiver.Hom.op (Sigma.desc fun j ↦
    coyoneda.map (α.φ j).op ≫ Sigma.ι (fun i : X.I ↦ coyoneda.obj (op (X.obj i))) (α.f j))
  map_id _ := Quiver.Hom.unop_inj <| Sigma.hom_ext _ _ fun _ ↦ by simp
  map_comp _ _ := Quiver.Hom.unop_inj <| Sigma.hom_ext _ _ fun _ ↦ by simp [Category.assoc]

variable {C}

/-- Bijection `(coyoneda.obj (op A) ⟶ ∐ i, coyoneda.obj (op (X.obj i))) ≃
Σ i : X.I, X.obj i ⟶ A`. -/
noncomputable def coyonedaSigmaEquiv (X : FormalProduct.{v} C) (A : C) :
    (coyoneda.obj (op A) ⟶ ∐ fun i : X.I ↦ coyoneda.obj (op (X.obj i))) ≃
      (i : X.I) × (X.obj i ⟶ A) :=
  coyonedaEquiv.trans <| (sigmaObjIso (fun i : X.I ↦ coyoneda.obj (op (X.obj i))) A).toEquiv.trans
    (Types.coproductIso (fun i : X.I ↦ (coyoneda.obj (op (X.obj i))).obj A)).toEquiv

private lemma coyonedaSigmaEquiv_apply_comp_ι (X : FormalProduct.{v} C) (i : X.I) {A : C}
    (f : X.obj i ⟶ A) :
    coyonedaSigmaEquiv X A
        (coyoneda.map f.op ≫ Sigma.ι (fun k : X.I ↦ coyoneda.obj (op (X.obj k))) i) = ⟨i, f⟩ := by
  dsimp [coyonedaSigmaEquiv]; rw [coyonedaEquiv_comp, coyonedaEquiv_coyoneda_map]
  have h1 := ConcreteCategory.congr_hom
    (ι_comp_sigmaObjIso_hom (fun k : X.I ↦ coyoneda.obj (op (X.obj k))) A i) f
  have h2 := ConcreteCategory.congr_hom
    (Types.coproductIso_ι_comp_hom (fun k : X.I ↦ (coyoneda.obj (op (X.obj k))).obj A) i) f
  dsimp at h1 h2 ⊢; rw [h1, h2]

private lemma coyonedaSigmaEquiv_symm_apply (X : FormalProduct.{v} C) (A : C)
    (p : (i : X.I) × (X.obj i ⟶ A)) :
    (coyonedaSigmaEquiv X A).symm p =
      coyoneda.map p.2.op ≫ Sigma.ι (fun k : X.I ↦ coyoneda.obj (op (X.obj k))) p.1 :=
  (coyonedaSigmaEquiv X A).injective <| by
    rw [(coyonedaSigmaEquiv X A).apply_symm_apply, coyonedaSigmaEquiv_apply_comp_ι]

private lemma sigma_snd_eqToHom {I : Type v} (obj : I → C) {B : C}
    {p q : (i : I) × (obj i ⟶ B)} (h : p = q) (pf : obj q.1 = obj p.1) :
    eqToHom pf ≫ p.2 = q.2 := by subst h; simp

/-- `FormalProduct.coyonedaOp C` is fully faithful. -/
noncomputable def fullyFaithfulCoyonedaOp : (coyonedaOp C).FullyFaithful where
  preimage {X Y} g :=
    { f := fun j ↦ (coyonedaSigmaEquiv X (Y.obj j)
        (Sigma.ι (fun k : Y.I ↦ coyoneda.obj (op (Y.obj k))) j ≫ g.unop)).1
      φ := fun j ↦ (coyonedaSigmaEquiv X (Y.obj j)
        (Sigma.ι (fun k : Y.I ↦ coyoneda.obj (op (Y.obj k))) j ≫ g.unop)).2 }
  map_preimage {X Y} g := Quiver.Hom.unop_inj <| Sigma.hom_ext _ _ fun j ↦ by
    dsimp [coyonedaOp]; rw [Sigma.ι_comp_desc]
    have h := coyonedaSigmaEquiv_symm_apply X (Y.obj j) (coyonedaSigmaEquiv X (Y.obj j)
      (Sigma.ι (fun k : Y.I ↦ coyoneda.obj (op (Y.obj k))) j ≫ g.unop))
    rw [Equiv.symm_apply_apply] at h; exact h.symm
  preimage_map {X Y} α := hom_ext
    (funext fun j ↦ by dsimp [coyonedaOp]; rw [Sigma.ι_comp_desc, coyonedaSigmaEquiv_apply_comp_ι])
    fun j ↦ by
      dsimp [coyonedaOp]
      have h : coyonedaSigmaEquiv X (Y.obj j)
          (Sigma.ι (fun k : Y.I ↦ coyoneda.obj (op (Y.obj k))) j ≫
            Sigma.desc fun j_1 ↦ coyoneda.map (α.φ j_1).op ≫
              Sigma.ι (fun i : X.I ↦ coyoneda.obj (op (X.obj i))) (α.f j_1)) = ⟨α.f j, α.φ j⟩ := by
        rw [Sigma.ι_comp_desc, coyonedaSigmaEquiv_apply_comp_ι]
      exact sigma_snd_eqToHom X.obj h _

/-- `FormalProduct.coyonedaOp C` is full. -/
instance instFullCoyonedaOp : (coyonedaOp C).Full := (fullyFaithfulCoyonedaOp (C := C)).full

/-- `FormalProduct.coyonedaOp C` is faithful. -/
instance instFaithfulCoyonedaOp : (coyonedaOp C).Faithful :=
  (fullyFaithfulCoyonedaOp (C := C)).faithful

/-- Essential image of `coyonedaOp C` consists of `v`-small products of corepresentables. -/
theorem essImage_coyonedaOp_iff (P : (C ⥤ Type v)ᵒᵖ) :
    (coyonedaOp C).essImage P ↔
      ∃ (I : Type v) (A : I → C), Nonempty (∏ᶜ (fun i : I ↦ op (coyoneda.obj (op (A i)))) ≅ P) :=
  ⟨fun ⟨X, ⟨e⟩⟩ ↦ ⟨X.I, X.obj,
      ⟨(opCoproductIsoProduct fun i : X.I ↦ coyoneda.obj (op (X.obj i))).symm ≪≫ e⟩⟩,
    fun ⟨I, A, ⟨e⟩⟩ ↦ ⟨⟨I, A⟩,
      ⟨opCoproductIsoProduct (fun i : I ↦ coyoneda.obj (op (A i))) ≪≫ e⟩⟩⟩

end CoyonedaEmbedding

/-! ### 6. Universal Property: Product-Preserving Extensions and Right Kan Extensions -/

section UniversalProperty
variable (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]

/-- Object property on `FormalProduct.{w} C ⥤ D` selecting `w`-small-product-preserving functors. -/
@[expose, implicit_reducible] def ProductPreserving : ObjectProperty (FormalProduct.{w} C ⥤ D) :=
  fun G ↦ ∀ J : Type w, PreservesLimitsOfShape (Discrete J) G

/-- Definitional unfolding of `FormalProduct.ProductPreserving`. -/
theorem productPreserving_def :
    ProductPreserving.{w} C D = fun G : FormalProduct.{w} C ⥤ D ↦
      ∀ J : Type w, PreservesLimitsOfShape (Discrete J) G := rfl

/-- `G` satisfies `ProductPreserving.{w} C D` iff `G` preserves all `w`-small products. -/
@[grind =] lemma productPreserving_iff (G : FormalProduct.{w} C ⥤ D) :
    ProductPreserving.{w} C D G ↔ ∀ J : Type w, PreservesLimitsOfShape (Discrete J) G := Iff.rfl

/-- Product-preserving extension functor `(C ⥤ D) ⥤ (FormalProduct.{w} C ⥤ D)`. -/
@[expose, implicit_reducible, simps!]
noncomputable def extend [HasProducts.{w} D] : (C ⥤ D) ⥤ (FormalProduct.{w} C ⥤ D) where
  obj F :=
    { obj := fun X ↦ ∏ᶜ fun i : X.I ↦ F.obj (X.obj i)
      map := fun α ↦ Pi.lift fun j ↦ Pi.π _ (α.f j) ≫ F.map (α.φ j)
      map_id := fun _ ↦ Pi.hom_ext _ _ fun _ ↦ by simp
      map_comp := fun _ _ ↦ Pi.hom_ext _ _ fun _ ↦ by simp }
  map τ :=
    { app := fun X ↦ _root_.CategoryTheory.Limits.Pi.map fun i ↦ τ.app (X.obj i)
      naturality := fun _ _ _ ↦ Pi.hom_ext _ _ fun _ ↦ by simp }
  map_id _ := by ext X i; simp
  map_comp _ _ := by ext X i; simp

/-- Restricting `(extend C D).obj F` along `incl C` recovers `F` naturally. -/
@[expose, simps!] noncomputable def extendCompInclIsoId [HasProducts.{w} D] :
    extend.{w} C D ⋙ (Functor.whiskeringLeft _ _ D).obj (incl.{w} C) ≅ 𝟭 (C ⥤ D) :=
  NatIso.ofComponents
    (fun F ↦ NatIso.ofComponents
      (fun A ↦ { hom := Pi.π (fun _ : PUnit ↦ F.obj A) PUnit.unit, inv := Pi.lift fun _ ↦ 𝟙 _,
                 hom_inv_id := Pi.hom_ext _ _ fun ⟨⟩ ↦ by simp, inv_hom_id := by simp })
      (fun _ ↦ by simp))
    (fun _ ↦ by ext A; simp)

variable {C D}

/-- `(extend C D).obj F` preserves the explicit fan `fan J f`. -/
noncomputable def isLimitExtendMapConeFan [HasProducts.{w} D]
    (J : Type w) (f : J → FormalProduct.{w} C) (F : C ⥤ D) :
    IsLimit (((extend.{w} C D).obj F).mapCone (fan J f)) where
  lift s := Pi.lift fun p ↦ s.π.app ⟨p.1⟩ ≫ Pi.π (fun i : (f p.1).I ↦ F.obj ((f p.1).obj i)) p.2
  fac _ _ := Pi.hom_ext _ _ fun _ ↦ by dsimp [fan]; simp
  uniq _ _ hm := Pi.hom_ext _ _ fun ⟨j, _⟩ ↦ by
    have := hm ⟨j⟩; dsimp [fan] at this ⊢; rw [Pi.lift_comp_π, ← this, Category.assoc]; simp

/-- `(extend C D).obj F` preserves the product of any `w`-indexed family `f`. -/
instance instPreservesLimitExtend [HasProducts.{w} D]
    (J : Type w) (f : J → FormalProduct.{w} C) (F : C ⥤ D) :
    PreservesLimit (Discrete.functor f) ((extend.{w} C D).obj F) :=
  ⟨fun hc ↦ ⟨IsLimit.ofIsoLimit (isLimitExtendMapConeFan J f F)
    ((Cone.functoriality _ _).mapIso ((isLimitFan J f).uniqueUpToIso hc))⟩⟩

/-- `(extend C D).obj F` preserves all `w`-small discrete limits (products). -/
instance instPreservesLimitsOfShapeDiscreteExtend [HasProducts.{w} D]
    (J : Type w) (F : C ⥤ D) : PreservesLimitsOfShape (Discrete J) ((extend.{w} C D).obj F) :=
  preservesLimitsOfShape_of_discrete _

/-- Any functor `G : FormalProduct.{w} C ⥤ D` preserving `w`-small products is a pointwise right
Kan extension of `incl C ⋙ G` along `incl C`. -/
noncomputable def isPointwiseRightKanExtensionOfPreservesProducts
    (G : FormalProduct.{w} C ⥤ D) [∀ J : Type w, PreservesLimitsOfShape (Discrete J) G] :
    (Functor.RightExtension.mk G (𝟙 (incl.{w} C ⋙ G))).IsPointwiseRightKanExtension := fun X ↦
  have hlim : IsLimit (G.mapCone (selfFan X)) := isLimitOfPreserves G (isLimitSelfFan X)
  let cS (s : Cone (StructuredArrow.proj X (incl C) ⋙ incl C ⋙ G)) :
      Cone (Discrete.functor X.toFun ⋙ G) :=
    Cone.mk s.pt
      { app := fun ⟨i⟩ ↦ s.π.app (StructuredArrow.mk (Hom.toIncl i (𝟙 (X.obj i))))
        naturality := fun ⟨i⟩ ⟨j⟩ f ↦ by
          obtain rfl : i = j := Discrete.eq_of_hom f
          obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _; simp }
  { lift := fun s ↦ hlim.lift (cS s)
    fac := fun s g ↦ by
      obtain ⟨A, f, rfl⟩ := StructuredArrow.mk_surjective g
      let i : X.I := f.f PUnit.unit; let φ : X.obj i ⟶ A := f.φ PUnit.unit
      let u : StructuredArrow.mk (Hom.toIncl i (𝟙 (X.obj i))) ⟶ StructuredArrow.mk f :=
        StructuredArrow.homMk φ (hom_ext (funext fun ⟨⟩ ↦ rfl) fun ⟨⟩ ↦ by simp [i, φ])
      have hw := s.w u; dsimp [u] at hw
      have hfac := hlim.fac (cS s) ⟨i⟩; dsimp [selfFan, cS] at hfac
      have hf : Hom.toIncl i (𝟙 (X.obj i)) ≫ (incl C).map φ = f :=
        hom_ext (funext fun ⟨⟩ ↦ rfl) fun ⟨⟩ ↦ by simp [i, φ]
      calc
        hlim.lift (cS s) ≫
            ((RightExtension.mk G (𝟙 (incl.{w} C ⋙ G))).coneAt X).π.app (StructuredArrow.mk f)
            = hlim.lift (cS s) ≫ G.map f := by dsimp; rw [Category.comp_id]
        _ = (hlim.lift (cS s) ≫ G.map (Hom.toIncl i (𝟙 (X.obj i)))) ≫ G.map ((incl C).map φ) := by
              rw [congrArg (fun k ↦ hlim.lift (cS s) ≫ G.map k) hf.symm, G.map_comp, Category.assoc]
        _ = s.π.app (StructuredArrow.mk f) := by rw [hfac, hw]
    uniq := fun s m hm ↦ hlim.hom_ext fun ⟨i⟩ ↦ by
      have hfac := hlim.fac (cS s) ⟨i⟩
      have hmi := hm (StructuredArrow.mk (Hom.toIncl i (𝟙 (X.obj i))))
      dsimp [selfFan, cS] at hfac hmi ⊢; rw [Category.comp_id] at hmi; exact hmi.trans hfac.symm }

/-- `(extend C D).obj F` is a pointwise right Kan extension of `F` along `incl C`. -/
noncomputable def isPointwiseRightKanExtensionExtend [HasProducts.{w} D] (F : C ⥤ D) :
    (Functor.RightExtension.mk ((extend.{w} C D).obj F)
      ((extendCompInclIsoId.{w} C D).hom.app F)).IsPointwiseRightKanExtension := fun X ↦
  let h0 := isPointwiseRightKanExtensionOfPreservesProducts ((extend.{w} C D).obj F) X
  let α := isoWhiskerLeft (StructuredArrow.proj X (incl.{w} C))
    ((extendCompInclIsoId.{w} C D).app F)
  IsLimit.ofIsoLimit ((IsLimit.postcomposeHomEquiv α _).symm h0)
    (Cone.ext (Iso.refl _) fun _ ↦ by dsimp [α]; simp)

/-- `(extend C D).obj F` is a right Kan extension of `F` along `incl C`. -/
instance instIsRightKanExtensionExtend [HasProducts.{w} D] (F : C ⥤ D) :
    ((extend.{w} C D).obj F).IsRightKanExtension ((extendCompInclIsoId.{w} C D).hom.app F) :=
  (isPointwiseRightKanExtensionExtend F).isRightKanExtension

/-- Every functor `F : C ⥤ D` into a category with `w`-small products has a pointwise right Kan
extension along `incl C`. -/
instance instHasPointwiseRightKanExtensionIncl [HasProducts.{w} D] (F : C ⥤ D) :
    (incl.{w} C).HasPointwiseRightKanExtension F :=
  (isPointwiseRightKanExtensionExtend F).hasPointwiseRightKanExtension

/-- Every functor `F : C ⥤ D` into a category with `w`-small products has a right Kan extension
along `incl C`. -/
instance instHasRightKanExtensionIncl [HasProducts.{w} D] (F : C ⥤ D) :
    (incl.{w} C).HasRightKanExtension F :=
  (isPointwiseRightKanExtensionExtend F).hasRightKanExtension

/-- `extend C D` is naturally isomorphic to `(incl C).ran`. -/
noncomputable def extendIsoRan [HasProducts.{w} D] : extend.{w} C D ≅ (incl.{w} C).ran :=
  NatIso.ofComponents
    (fun F ↦ Functor.rightKanExtensionUnique ((extend.{w} C D).obj F)
      ((extendCompInclIsoId.{w} C D).hom.app F)
      ((incl.{w} C).ran.obj F) ((incl.{w} C).ranCounit.app F))
    (fun {F₁ F₂} _ ↦ Functor.hom_ext_of_isRightKanExtension _ ((incl.{w} C).ranCounit.app F₂) _ _
      (by ext A; simp [Functor.ran, Functor.ranCounit, Functor.rightKanExtensionUnique]))

/-- Canonical isomorphism `G ≅ (extend C D).obj (incl C ⋙ G)` for product-preserving `G`. -/
noncomputable def isoExtendCompIncl [HasProducts.{w} D]
    (G : FormalProduct.{w} C ⥤ D) [∀ J : Type w, PreservesLimitsOfShape (Discrete J) G] :
    G ≅ (extend.{w} C D).obj (incl.{w} C ⋙ G) :=
  have : G.IsRightKanExtension (𝟙 (incl.{w} C ⋙ G)) :=
    (isPointwiseRightKanExtensionOfPreservesProducts G).isRightKanExtension
  Functor.rightKanExtensionUnique G (𝟙 (incl.{w} C ⋙ G))
    ((extend.{w} C D).obj (incl.{w} C ⋙ G))
    ((extendCompInclIsoId.{w} C D).hom.app (incl.{w} C ⋙ G))

@[simp] lemma isoExtendCompIncl_inv_app_incl [HasProducts.{w} D]
    (G : FormalProduct.{w} C ⥤ D) [∀ J : Type w, PreservesLimitsOfShape (Discrete J) G] (A : C) :
    (isoExtendCompIncl G).inv.app ((incl.{w} C).obj A) =
      ((extendCompInclIsoId.{w} C D).hom.app (incl.{w} C ⋙ G)).app A := by
  have : G.IsRightKanExtension (𝟙 (incl.{w} C ⋙ G)) :=
    (isPointwiseRightKanExtensionOfPreservesProducts G).isRightKanExtension
  dsimp [isoExtendCompIncl, Functor.rightKanExtensionUnique, Functor.rightKanExtensionUniqueOfIso]
  simpa using Functor.liftOfIsRightKanExtension_fac_app G (𝟙 (incl.{w} C ⋙ G))
    ((extend.{w} C D).obj (incl.{w} C ⋙ G))
    (((extendCompInclIsoId.{w} C D).hom.app (incl.{w} C ⋙ G)) ≫ 𝟙 (incl.{w} C ⋙ G)) A

variable (C D) in
/-- Equivalence `(C ⥤ D) ≌ (ProductPreserving.{w} C D).FullSubcategory` when `HasProducts.{w} D`. -/
noncomputable def productPreservingEquivalence [HasProducts.{w} D] :
    (C ⥤ D) ≌ (ProductPreserving.{w} C D).FullSubcategory where
  functor := (ProductPreserving.{w} C D).lift (extend.{w} C D)
    (fun F J ↦ instPreservesLimitsOfShapeDiscreteExtend J F)
  inverse := (ProductPreserving.{w} C D).ι ⋙ (Functor.whiskeringLeft _ _ D).obj (incl.{w} C)
  unitIso := (extendCompInclIsoId.{w} C D).symm
  counitIso := NatIso.ofComponents
    (fun G ↦ (ProductPreserving.{w} C D).isoMk (by
      have : ∀ J : Type w, PreservesLimitsOfShape (Discrete J) G.obj := G.property
      exact (isoExtendCompIncl G.obj).symm))
    (fun {G₁ G₂} α ↦ by
      apply ObjectProperty.hom_ext
      have : ∀ J : Type w, PreservesLimitsOfShape (Discrete J) G₁.obj := G₁.property
      have : ∀ J : Type w, PreservesLimitsOfShape (Discrete J) G₂.obj := G₂.property
      have : G₂.obj.IsRightKanExtension (𝟙 (incl.{w} C ⋙ G₂.obj)) :=
        (isPointwiseRightKanExtensionOfPreservesProducts G₂.obj).isRightKanExtension
      refine Functor.hom_ext_of_isRightKanExtension G₂.obj (𝟙 (incl.{w} C ⋙ G₂.obj)) _ _ ?_
      ext A
      change (((extend.{w} C D).map ((incl.{w} C).whiskerLeft α.hom)).app ((incl.{w} C).obj A) ≫
          (isoExtendCompIncl G₂.obj).inv.app ((incl.{w} C).obj A)) ≫ 𝟙 _ =
        ((isoExtendCompIncl G₁.obj).inv.app ((incl.{w} C).obj A) ≫
          α.hom.app ((incl.{w} C).obj A)) ≫ 𝟙 _
      rw [Category.comp_id, Category.comp_id, isoExtendCompIncl_inv_app_incl,
        isoExtendCompIncl_inv_app_incl]; simp)
  functor_unitIso_comp F := by
    apply ObjectProperty.hom_ext
    have : ((extend.{w} C D).obj F).IsRightKanExtension
        ((extendCompInclIsoId.{w} C D).hom.app F) := inferInstance
    refine Functor.hom_ext_of_isRightKanExtension ((extend.{w} C D).obj F)
      ((extendCompInclIsoId.{w} C D).hom.app F) _ _ ?_
    ext A
    change (((extend.{w} C D).map ((extendCompInclIsoId.{w} C D).inv.app F)).app
        ((incl.{w} C).obj A) ≫
        (isoExtendCompIncl ((extend.{w} C D).obj F)).inv.app ((incl.{w} C).obj A)) ≫
        ((extendCompInclIsoId.{w} C D).hom.app F).app A =
      𝟙 _ ≫ ((extendCompInclIsoId.{w} C D).hom.app F).app A
    rw [Category.assoc, ← Category.assoc _ _ (((extendCompInclIsoId.{w} C D).hom.app F).app A),
      isoExtendCompIncl_inv_app_incl]; simp

end UniversalProperty
end FormalProduct

/-! ### 7. Connected Limits and Completeness of `FormalProduct.{w} C` -/

section ConnectedLimits
variable {C : Type u} [Category.{v} C]

namespace FormalProduct
section ConnectedCreation
variable {J : Type u₁} [Category.{v₁} J] [IsConnected J]

/-- Every cone `s : Cone (K ⋙ incl C)` over a connected diagram `K` selects a constant index. -/
lemma cone_index_const {K : J ⥤ C} (s : Cone (K ⋙ incl.{w} C)) (j₁ j₂ : J) :
    (s.π.app j₁).f PUnit.unit = (s.π.app j₂).f PUnit.unit :=
  constant_of_preserves_morphisms (α := s.pt.I) (fun j ↦ (s.π.app j).f PUnit.unit)
    (fun _ _ g ↦ by simpa using congrFun (congrArg Hom.f (s.w g)) PUnit.unit) j₁ j₂

/-- Restrict a cone `s : Cone (K ⋙ incl C)` over connected `J` to a cone over `K` in `C`. -/
@[implicit_reducible]
noncomputable def restrictConnectedCone {K : J ⥤ C} (s : Cone (K ⋙ incl.{w} C)) : Cone K where
  pt := s.pt.obj ((s.π.app (Classical.arbitrary J)).f PUnit.unit)
  π :=
    { app := fun j ↦ eqToHom (congrArg s.pt.obj
        (cone_index_const s (Classical.arbitrary J) j)) ≫ (s.π.app j).φ PUnit.unit
      naturality := fun _ _ g ↦ by
        dsimp; rw [Category.id_comp]
        have hw := ((hom_ext_iff _ _).1 (s.w g)).2 PUnit.unit
        dsimp at hw; rw [Category.assoc, ← hw]; simp }

/-- `FormalProduct.incl C` preserves connected limits. -/
noncomputable def isLimitMapConeInclOfIsConnected {K : J ⥤ C} {c : Cone K} (hc : IsLimit c) :
    IsLimit ((incl.{w} C).mapCone c) where
  lift s := Hom.toIncl ((s.π.app (Classical.arbitrary J)).f PUnit.unit)
    (hc.lift (restrictConnectedCone s))
  fac s j := hom_ext (funext fun ⟨⟩ ↦ cone_index_const s (Classical.arbitrary J) j) fun ⟨⟩ ↦ by
    have hfac := hc.fac (restrictConnectedCone s) j; dsimp [restrictConnectedCone] at hfac ⊢; simp
  uniq s m hm := by
    have hf : m.f PUnit.unit = (s.π.app (Classical.arbitrary J)).f PUnit.unit :=
      congrFun (congrArg Hom.f (hm (Classical.arbitrary J))) PUnit.unit
    refine hom_ext (funext fun ⟨⟩ ↦ hf) fun ⟨⟩ ↦ ?_; dsimp [Hom.toIncl]
    refine hc.uniq (restrictConnectedCone s)
      (eqToHom (congrArg s.pt.obj hf.symm) ≫ m.φ PUnit.unit) fun j ↦ ?_
    have hmj := ((hom_ext_iff _ _).1 (hm j)).2 PUnit.unit
    dsimp [restrictConnectedCone] at hmj ⊢; rw [Category.assoc, ← hmj]; simp

/-- `FormalProduct.incl C` preserves limits of any connected shape `J`. -/
instance instPreservesLimitsOfShapeInclOfIsConnected :
    PreservesLimitsOfShape J (incl.{w} C) where
  preservesLimit := { preserves := fun hc ↦ ⟨isLimitMapConeInclOfIsConnected hc⟩ }

/-- Any limit cone of `K ⋙ incl C` over connected `J` has a coconnected cone point. -/
lemma isCoconnected_of_isLimit_comp_incl {K : J ⥤ C} {c : Cone (K ⋙ incl.{w} C)}
    (hc : IsLimit c) : IsCoconnected.{w} c.pt := fun I F ↦ by
  let j₀ : J := Classical.arbitrary J
  refine ⟨?_, ?_⟩
  · rintro ⟨i₁, g₁⟩ ⟨i₂, g₂⟩ h
    have hproj : Pi.π F i₁ ≫ (g₁ ≫ c.π.app j₀) = Pi.π F i₂ ≫ (g₂ ≫ c.π.app j₀) := by
      simpa [Category.assoc] using congrArg (fun k ↦ k ≫ c.π.app j₀) h
    obtain ⟨rfl, _⟩ := Sigma.mk.inj <| (isCoconnected_incl_obj (K.obj j₀) I F).1
      (a₁ := ⟨i₁, g₁ ≫ c.π.app j₀⟩) (a₂ := ⟨i₂, g₂ ≫ c.π.app j₀⟩) hproj
    congr 1; refine hc.hom_ext fun j ↦ ?_
    have hprojj : Pi.π F i₁ ≫ (g₁ ≫ c.π.app j) = Pi.π F i₁ ≫ (g₂ ≫ c.π.app j) := by
      simpa [Category.assoc] using congrArg (fun k ↦ k ≫ c.π.app j) h
    exact eq_of_heq (Sigma.mk.inj <| (isCoconnected_incl_obj (K.obj j) I F).1
      (a₁ := ⟨i₁, g₁ ≫ c.π.app j⟩) (a₂ := ⟨i₁, g₂ ≫ c.π.app j⟩) hprojj).2
  · intro g
    let idx (k : J) : I := ((isCoconnected_incl_obj (K.obj k) I F).2 (g ≫ c.π.app k)).choose.1
    have hconst : ∀ a b : J, idx a = idx b := constant_of_preserves_morphisms idx fun a b f ↦ by
      let pa := ((isCoconnected_incl_obj (K.obj a) I F).2 (g ≫ c.π.app a)).choose
      let pb := ((isCoconnected_incl_obj (K.obj b) I F).2 (g ≫ c.π.app b)).choose
      have hpa : Pi.π F pa.1 ≫ pa.2 = g ≫ c.π.app a :=
        ((isCoconnected_incl_obj (K.obj a) I F).2 (g ≫ c.π.app a)).choose_spec
      have hpb : Pi.π F pb.1 ≫ pb.2 = g ≫ c.π.app b :=
        ((isCoconnected_incl_obj (K.obj b) I F).2 (g ≫ c.π.app b)).choose_spec
      have heq : Pi.π F pa.1 ≫ (pa.2 ≫ (incl C).map (K.map f)) = Pi.π F pb.1 ≫ pb.2 := by
        rw [← Category.assoc, hpa, Category.assoc]
        exact (congrArg (fun k ↦ g ≫ k) (c.w f)).trans hpb.symm
      exact (Sigma.mk.inj ((isCoconnected_incl_obj (K.obj b) I F).1
        (a₁ := ⟨pa.1, pa.2 ≫ (incl C).map (K.map f)⟩) (a₂ := pb) heq)).1
    let i₀ : I := idx j₀
    have hex (j : J) : ∃ u : F i₀ ⟶ (incl C).obj (K.obj j), Pi.π F i₀ ≫ u = g ≫ c.π.app j := by
      let pj := ((isCoconnected_incl_obj (K.obj j) I F).2 (g ≫ c.π.app j)).choose
      have hpj : Pi.π F pj.1 ≫ pj.2 = g ≫ c.π.app j :=
        ((isCoconnected_incl_obj (K.obj j) I F).2 (g ≫ c.π.app j)).choose_spec
      have hj : pj.1 = i₀ := hconst j j₀
      exact hj ▸ ⟨pj.2, hpj⟩
    let s : Cone (K ⋙ incl.{w} C) :=
      { pt := F i₀
        π := { app := fun j ↦ (hex j).choose
               naturality := fun a b f ↦ by
                 dsimp; rw [Category.id_comp]
                 have heq : Pi.π F i₀ ≫ ((hex a).choose ≫ (incl C).map (K.map f)) =
                     Pi.π F i₀ ≫ (hex b).choose := by
                   rw [← Category.assoc, (hex a).choose_spec, Category.assoc]
                   exact (congrArg (fun k ↦ g ≫ k) (c.w f)).trans (hex b).choose_spec.symm
                 exact eq_of_heq (Sigma.mk.inj <| (isCoconnected_incl_obj (K.obj b) I F).1
                   (a₁ := ⟨i₀, (hex b).choose⟩)
                   (a₂ := ⟨i₀, (hex a).choose ≫ (incl C).map (K.map f)⟩) heq.symm).2 } }
    exact ⟨⟨i₀, hc.lift s⟩, hc.hom_ext fun j ↦ by
      rw [Category.assoc, hc.fac s j]; exact (hex j).choose_spec⟩

/-- `FormalProduct.incl C` creates all connected limits. -/
noncomputable instance instCreatesLimitsOfShapeInclOfIsConnected :
    CreatesLimitsOfShape J (incl.{w} C) where
  CreatesLimit {K} := createsLimitOfReflectsIso fun c hc ↦ by
    have hess : (incl.{w} C).essImage c.pt :=
      (isCoconnected_iff_essImage_incl c.pt).1 (isCoconnected_of_isLimit_comp_incl hc)
    let e : (incl.{w} C).obj hess.witness ≅ c.pt := hess.getIso
    let lifted : Cone K :=
      { pt := hess.witness
        π := { app := fun j ↦ (fullyFaithfulIncl (C := C)).preimage (e.hom ≫ c.π.app j)
               naturality := fun a b f ↦ by
                 dsimp; rw [Category.id_comp]; apply (fullyFaithfulIncl (C := C)).map_injective
                 rw [(incl.{w} C).map_comp, (fullyFaithfulIncl (C := C)).map_preimage,
                   (fullyFaithfulIncl (C := C)).map_preimage, Category.assoc]
                 exact (congrArg (fun k ↦ e.hom ≫ k) (c.w f)).symm } }
    have hv : (incl.{w} C).mapCone lifted ≅ c := Cone.ext e fun j ↦ by
      dsimp [lifted]; exact (fullyFaithfulIncl (C := C)).map_preimage (e.hom ≫ c.π.app j)
    exact { liftedCone := lifted, validLift := hv,
            makesLimit := isLimitOfReflects (incl.{w} C) (IsLimit.ofIsoLimit hc hv.symm) }

end ConnectedCreation

section Completeness
variable {J : Type w} [SmallCategory J]

private structure DiagramElement (F : J ⥤ FormalProduct.{w} C) : Type w where
  obj : J
  idx : (F.obj obj).I

private instance instSmallCategoryDiagramElement (F : J ⥤ FormalProduct.{w} C) :
    SmallCategory (DiagramElement F) where
  Hom x y := { u : x.obj ⟶ y.obj // (F.map u).f y.idx = x.idx }
  id x := ⟨𝟙 x.obj, by simp⟩
  comp u v := ⟨u.1 ≫ v.1, by simp [v.2, u.2]⟩
  id_comp u := Subtype.ext (Category.id_comp u.1)
  comp_id u := Subtype.ext (Category.comp_id u.1)
  assoc u v t := Subtype.ext (Category.assoc u.1 v.1 t.1)

@[simp] private lemma diagramElement_id_val {F : J ⥤ FormalProduct.{w} C} (x : DiagramElement F) :
    (𝟙 x : x ⟶ x).1 = 𝟙 x.obj := rfl

@[simp] private lemma diagramElement_comp_val {F : J ⥤ FormalProduct.{w} C}
    {x y z : DiagramElement F} (u : x ⟶ y) (v : y ⟶ z) : (u ≫ v).1 = u.1 ≫ v.1 := rfl

private lemma diagramElementFunctor_map_comp_aux {F : J ⥤ FormalProduct.{w} C}
    {x y z : DiagramElement F} (u : x.obj ⟶ y.obj) (v : y.obj ⟶ z.obj)
    (y_idx : (F.obj y.obj).I) (hv : (F.map v).f z.idx = y_idx)
    (p₁ : (F.obj x.obj).obj x.idx = (F.obj x.obj).obj ((F.map (u ≫ v)).f z.idx))
    (p₂ : (F.obj x.obj).obj ((F.map (u ≫ v)).f z.idx) =
      (F.obj x.obj).obj ((F.map u).f ((F.map v).f z.idx)))
    (p₃ : (F.obj x.obj).obj x.idx = (F.obj x.obj).obj ((F.map u).f y_idx))
    (p₄ : (F.obj y.obj).obj y_idx = (F.obj y.obj).obj ((F.map v).f z.idx)) :
    eqToHom p₁ ≫ eqToHom p₂ ≫ (F.map u).φ ((F.map v).f z.idx) ≫ (F.map v).φ z.idx =
      (eqToHom p₃ ≫ (F.map u).φ y_idx) ≫ eqToHom p₄ ≫ (F.map v).φ z.idx := by
  subst hv; simp [Category.assoc]

@[implicit_reducible]
private def diagramElementFunctor (F : J ⥤ FormalProduct.{w} C) : DiagramElement F ⥤ C where
  obj x := (F.obj x.obj).obj x.idx
  map {x y} u := eqToHom (congrArg (F.obj x.obj).obj u.2.symm) ≫ (F.map u.1).φ y.idx
  map_id x := ((hom_ext_iff _ _).1 (F.map_id x.obj)).2 x.idx
  map_comp {x y z} u v := by
    dsimp
    have h : eqToHom (congrArg (F.obj x.obj).obj
        (congrFun (congrArg Hom.f (F.map_comp u.1 v.1)) z.idx).symm) ≫
        (F.map (u.1 ≫ v.1)).φ z.idx =
        (F.map u.1).φ ((F.map v.1).f z.idx) ≫ (F.map v.1).φ z.idx :=
      ((hom_ext_iff _ _).1 (F.map_comp u.1 v.1)).2 z.idx
    have h1 : (F.map (u.1 ≫ v.1)).φ z.idx =
        eqToHom (congrArg (F.obj x.obj).obj
          (congrFun (congrArg Hom.f (F.map_comp u.1 v.1)) z.idx)) ≫
          (F.map u.1).φ ((F.map v.1).f z.idx) ≫ (F.map v.1).φ z.idx := by rw [← h]; simp
    rw [h1]; exact diagramElementFunctor_map_comp_aux u.1 v.1 y.idx v.2 _ _ _ _

private lemma cone_leg_naturality_aux {E : Type w} [SmallCategory E] {G : E ⥤ C}
    [∀ κ : ConnectedComponents E, HasLimit (κ.ι ⋙ G)]
    {e₁ e₂ : E} (m : e₁ ⟶ e₂) (κ₁ κ₂ : ConnectedComponents E)
    (he₁ : κ₁.objectProperty e₁) (he₂ : κ₂.objectProperty e₂) (hκ : κ₁ = κ₂)
    (p₀ : limit (κ₁.ι ⋙ G) = limit (κ₂.ι ⋙ G)) :
    eqToHom p₀ ≫ limit.π (κ₂.ι ⋙ G) ⟨e₂, he₂⟩ = limit.π (κ₁.ι ⋙ G) ⟨e₁, he₁⟩ ≫ G.map m := by
  subst hκ
  simpa using (limit.w (κ₁.ι ⋙ G)
    (ObjectProperty.homMk m : (⟨e₁, he₁⟩ : κ₁.Component) ⟶ ⟨e₂, he₂⟩)).symm

private lemma liftCone_naturality_aux {F : J ⥤ FormalProduct.{w} C} {s : Cone F}
    {jx jy : J} (u : jx ⟶ jy) (ix : (F.obj jx).I) (iy : (F.obj jy).I)
    (hu : (F.map u).f iy = ix) (idx₀ : s.pt.I)
    (p₁ : s.pt.obj idx₀ = s.pt.obj ((s.π.app jy).f iy))
    (p₂ : s.pt.obj ((s.π.app jy).f iy) = s.pt.obj ((s.π.app jx).f ((F.map u).f iy)))
    (p₃ : s.pt.obj idx₀ = s.pt.obj ((s.π.app jx).f ix))
    (p₄ : (F.obj jx).obj ix = (F.obj jx).obj ((F.map u).f iy)) :
    eqToHom p₁ ≫ eqToHom p₂ ≫ (s.π.app jx).φ ((F.map u).f iy) ≫ (F.map u).φ iy =
      (eqToHom p₃ ≫ (s.π.app jx).φ ix) ≫ eqToHom p₄ ≫ (F.map u).φ iy := by
  subst hu; simp [Category.assoc]

private lemma uniq_limit_π_aux {E : Type w} [SmallCategory E] {G : E ⥤ C}
    [∀ κ : ConnectedComponents E, HasLimit (κ.ι ⋙ G)]
    {I₀ : Type w} {obj₀ : I₀ → C} {f₀ f₁ : ConnectedComponents E → I₀}
    (mφ : ∀ κ : ConnectedComponents E, obj₀ (f₁ κ) ⟶ limit (κ.ι ⋙ G))
    (κ κ' : ConnectedComponents E) (hκ : κ' = κ) (e : E)
    (he' : κ'.objectProperty e) (he : κ.objectProperty e) (rhs : obj₀ (f₀ κ') ⟶ G.obj e)
    (p₀ : obj₀ (f₀ κ) = obj₀ (f₁ κ)) (p₁ : obj₀ (f₀ κ') = obj₀ (f₁ κ'))
    (p₂ : obj₀ (f₀ κ) = obj₀ (f₀ κ'))
    (hm : eqToHom p₁ ≫ mφ κ' ≫ limit.π (κ'.ι ⋙ G) ⟨e, he'⟩ = rhs) :
    (eqToHom p₀ ≫ mφ κ) ≫ limit.π (κ.ι ⋙ G) ⟨e, he⟩ = eqToHom p₂ ≫ rhs := by
  subst hκ; have h0 : p₀ = p₁ := rfl; subst h0; simpa [Category.assoc] using hm

private noncomputable def limitConeOfHasConnectedLimits (hC : HasConnectedLimits.{w} C)
    (F : J ⥤ FormalProduct.{w} C) : LimitCone F := by
  let E := DiagramElement F; let G : E ⥤ C := diagramElementFunctor F
  have hlim : ∀ κ : ConnectedComponents E, HasLimit (κ.ι ⋙ G) := fun κ ↦ by
    have : HasLimitsOfShape κ.Component C := hC.hasLimitsOfShape κ.Component; infer_instance
  let pt : FormalProduct.{w} C := ⟨ConnectedComponents E, fun κ ↦ limit (κ.ι ⋙ G)⟩
  let leg (j : J) : pt ⟶ F.obj j :=
    { f := fun i ↦ ConnectedComponents.mk ⟨j, i⟩
      φ := fun i ↦ limit.π ((ConnectedComponents.mk (⟨j, i⟩ : E)).ι ⋙ G)
        (⟨⟨j, i⟩, rfl⟩ : (ConnectedComponents.mk (⟨j, i⟩ : E)).Component) }
  let c : Cone F :=
    { pt := pt
      π := { app := leg
             naturality := fun j₁ j₂ u ↦ by
               dsimp; rw [Category.id_comp]; refine hom_ext (funext fun i₂ ↦ ?_) fun i₂ ↦ ?_
               · let m : ({ obj := j₁, idx := (F.map u).f i₂ } : E) ⟶ { obj := j₂, idx := i₂ } :=
                   ⟨u, rfl⟩
                 exact (Quotient.sound (Zigzag.of_hom m)).symm
               · dsimp [leg]
                 let e₁ : E := { obj := j₁, idx := (F.map u).f i₂ }
                 let e₂ : E := { obj := j₂, idx := i₂ }
                 let m : e₁ ⟶ e₂ := ⟨u, rfl⟩
                 have hκ : ConnectedComponents.mk e₁ = ConnectedComponents.mk e₂ :=
                   Quotient.sound (Zigzag.of_hom m)
                 have haux := cone_leg_naturality_aux (G := G) m
                   (ConnectedComponents.mk e₁) (ConnectedComponents.mk e₂)
                   (rfl : (ConnectedComponents.mk e₁).objectProperty e₁)
                   (rfl : (ConnectedComponents.mk e₂).objectProperty e₂) hκ (congrArg pt.obj hκ)
                 have hm : G.map m = (F.map u).φ i₂ := by
                   dsimp [G, diagramElementFunctor, m, e₂]; simp
                 rw [hm] at haux; exact haux } }
  have hidx : ∀ (s : Cone F) (x y : E), Zigzag x y →
      (s.π.app x.obj).f x.idx = (s.π.app y.obj).f y.idx := fun s x y h ↦ by
    refine Relation.ReflTransGen.head_induction_on h rfl ?_
    intro a b hab _ ih
    rw [← ih]; rcases hab with ⟨⟨u⟩⟩ | ⟨⟨u⟩⟩
    · have hw := congrFun (congrArg Hom.f (s.w u.1)) b.idx; dsimp at hw; rw [u.2] at hw; exact hw
    · have hw := congrFun (congrArg Hom.f (s.w u.1)) a.idx
      dsimp at hw; rw [u.2] at hw; exact hw.symm
  let fMap (s : Cone F) : ConnectedComponents E → s.pt.I :=
    fun κ ↦ Quotient.lift (fun x : E ↦ (s.π.app x.obj).f x.idx) (hidx s) κ
  refine ⟨c, { lift := fun s ↦ ?_, fac := fun s j ↦ ?_, uniq := fun s m hm ↦ ?_ }⟩
  · let liftCone (κ : ConnectedComponents E) : Cone (κ.ι ⋙ G) :=
      { pt := s.pt.obj (fMap s κ)
        π := { app := fun x ↦ eqToHom (congrArg s.pt.obj (by
                 simpa [fMap] using (congrArg (fMap s) x.property).symm)) ≫
                 (s.π.app x.obj.obj).φ x.obj.idx
               naturality := fun x y u ↦ by
                 dsimp [G, diagramElementFunctor]; rw [Category.id_comp]
                 have hw := ((hom_ext_iff _ _).1 (s.w u.hom.1)).2 y.obj.idx; dsimp at hw
                 have hfxy : (s.π.app y.obj.obj).f y.obj.idx =
                     (s.π.app x.obj.obj).f ((F.map u.hom.1).f y.obj.idx) :=
                   (congrFun (congrArg Hom.f (s.w u.hom.1)) y.obj.idx).symm
                 rw [hw.symm]
                 exact liftCone_naturality_aux u.hom.1 x.obj.idx y.obj.idx u.hom.2 (fMap s κ)
                   (congrArg s.pt.obj (by simpa [fMap] using (congrArg (fMap s) y.property).symm))
                   (congrArg s.pt.obj hfxy) _ _ } }
    exact ⟨fMap s, fun κ ↦ limit.lift (κ.ι ⋙ G) (liftCone κ)⟩
  · refine hom_ext rfl fun i ↦ ?_
    rw [eqToHom_comp_iff]; dsimp [c, leg, fMap]; rw [limit.lift_π]
  · have hf : m.f = fMap s := funext fun κ ↦ Quotient.inductionOn' κ fun x ↦ by
      simpa [c, leg, fMap] using congrFun (congrArg Hom.f (hm x.obj)) x.idx
    refine hom_ext hf fun κ ↦ limit.hom_ext fun ⟨⟨jx, ix⟩, hx⟩ ↦ ?_
    have hmx := ((hom_ext_iff _ _).1 (hm jx)).2 ix
    dsimp [c, leg] at hmx ⊢; rw [limit.lift_π]; dsimp
    let ex : E := { obj := jx, idx := ix }
    exact uniq_limit_π_aux (f₀ := fMap s) (f₁ := m.f) m.φ κ (ConnectedComponents.mk ex) hx
      ex (rfl : (ConnectedComponents.mk ex).objectProperty ex) hx ((s.π.app jx).φ ix)
      (congrArg s.pt.obj (congrFun hf.symm κ))
      (congrArg s.pt.obj (congrFun hf.symm (ConnectedComponents.mk ex)))
      (congrArg s.pt.obj (congrArg (fMap s) hx.symm)) hmx

/-- `FormalProduct.{w} C` is `w`-complete if and only if `C` has all `w`-small connected limits. -/
theorem hasLimitsOfSize_iff_hasConnectedLimits :
    HasLimitsOfSize.{w, w} (FormalProduct.{w} C) ↔ HasConnectedLimits.{w} C :=
  ⟨fun _ ↦ ⟨fun _ _ _ ↦ hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (incl.{w} C)⟩,
   fun hC ↦ ⟨fun _ _ ↦ ⟨fun F ↦ HasLimit.mk (limitConeOfHasConnectedLimits hC F)⟩⟩⟩

end Completeness
end FormalProduct
end ConnectedLimits

/-! ### 8. Functoriality `FormalProduct.map` and Universal Uniqueness -/

namespace FormalProduct
section Map
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- The free product extension `FormalProduct.map U : FormalProduct.{w} C ⥤ FormalProduct.{w} D`
of a functor `U : C ⥤ D`, sending `(A_i)_{i ∈ I}` to `(U.obj (A_i))_{i ∈ I}`. -/
@[expose, implicit_reducible, simps]
def map (U : C ⥤ D) : FormalProduct.{w} C ⥤ FormalProduct.{w} D where
  obj X := ⟨X.I, fun i ↦ U.obj (X.obj i)⟩
  map α := ⟨α.f, fun j ↦ U.map (α.φ j)⟩
  map_id _ := hom_ext rfl fun _ ↦ by simp
  map_comp _ _ := hom_ext rfl fun _ ↦ by simp

/-- Strict commutation `incl C ⋙ map U = U ⋙ incl D`. -/
@[simp] theorem incl_comp_map (U : C ⥤ D) : incl.{w} C ⋙ map.{w} U = U ⋙ incl.{w} D := rfl

/-- `FormalProduct.map` preserves the identity functor strictly. -/
@[simp] theorem map_id_functor : map.{w} (𝟭 C) = 𝟭 (FormalProduct.{w} C) := rfl

/-- `FormalProduct.map` preserves functor composition strictly. -/
@[simp] theorem map_comp_functor {E : Type u} [Category.{v} E] (U : C ⥤ D) (V : D ⥤ E) :
    map.{w} (U ⋙ V) = map.{w} U ⋙ map.{w} V := rfl

/-- `FormalProduct.map U` preserves the explicit fan `fan J F`. -/
def isLimitMapConeFan (U : C ⥤ D) (J : Type w) (F : J → FormalProduct.{w} C) :
    IsLimit ((map.{w} U).mapCone (fan J F)) :=
  (isLimitMapConeFanMkEquiv (map.{w} U) F _).symm <|
    IsLimit.ofIsoLimit (isLimitFan J fun j ↦ (map.{w} U).obj (F j)) <|
      Cone.ext (Iso.refl _) fun ⟨j⟩ ↦ hom_ext (funext fun _ ↦ rfl) fun _ ↦ by simp [fan, map]

/-- `FormalProduct.map U` preserves the product of any `w`-indexed family `F`. -/
instance instPreservesLimitMap (U : C ⥤ D) (J : Type w) (F : J → FormalProduct.{w} C) :
    PreservesLimit (Discrete.functor F) (map.{w} U) :=
  ⟨fun hc ↦ ⟨IsLimit.ofIsoLimit (isLimitMapConeFan U J F)
    ((Cone.functoriality _ _).mapIso ((isLimitFan J F).uniqueUpToIso hc))⟩⟩

/-- `FormalProduct.map U` preserves all `w`-small discrete limits (products). -/
instance instPreservesLimitsOfShapeDiscreteMap (U : C ⥤ D) (J : Type w) :
    PreservesLimitsOfShape (Discrete J) (map.{w} U) :=
  preservesLimitsOfShape_of_discrete _

/-- `FormalProduct.map U` is a right Kan extension of `U ⋙ incl D` along `incl C`. -/
instance instIsRightKanExtensionMap (U : C ⥤ D) :
    (map.{w} U).IsRightKanExtension (𝟙 (incl.{w} C ⋙ map.{w} U)) :=
  (isPointwiseRightKanExtensionOfPreservesProducts (map.{w} U)).isRightKanExtension

/-- Every functor `F : C ⥤ FormalProduct.{w} D` admits a pointwise right Kan extension along
`incl C` because `FormalProduct.{w} D` has `w`-small products. -/
instance instHasPointwiseRightKanExtensionFormalProduct (F : C ⥤ FormalProduct.{w} D) :
    (incl.{w} C).HasPointwiseRightKanExtension F := inferInstance

/-- `FormalProduct.map U` is naturally isomorphic to `(incl C).ran.obj (U ⋙ incl D)`. -/
noncomputable def mapIsoRan (U : C ⥤ D) :
    map.{w} U ≅ (incl.{w} C).ran.obj (U ⋙ incl.{w} D) :=
  Functor.rightKanExtensionUnique (map.{w} U) (𝟙 (incl.{w} C ⋙ map.{w} U))
    ((incl.{w} C).ran.obj (U ⋙ incl.{w} D)) ((incl.{w} C).ranCounit.app (U ⋙ incl.{w} D))

/-- Any `w`-small-product-preserving functor `G : FormalProduct.{w} C ⥤ FormalProduct.{w} D`
extending `U` along `incl` is uniquely naturally isomorphic to `FormalProduct.map U`. -/
noncomputable def mapUniqueUpToIso (U : C ⥤ D)
    (G : FormalProduct.{w} C ⥤ FormalProduct.{w} D)
    [∀ J : Type w, PreservesLimitsOfShape (Discrete J) G]
    (e : incl.{w} C ⋙ G ≅ U ⋙ incl.{w} D) : G ≅ map.{w} U :=
  have : G.IsRightKanExtension (𝟙 (incl.{w} C ⋙ G)) :=
    (isPointwiseRightKanExtensionOfPreservesProducts G).isRightKanExtension
  Functor.rightKanExtensionUniqueOfIso G (𝟙 (incl.{w} C ⋙ G)) e
    (map.{w} U) (𝟙 (incl.{w} C ⋙ map.{w} U))

end Map

/-! ### 9. Concrete Nontrivial Witnesses -/

section Examples

/-- The two-factor formal product `(false, true)` in `FormalProduct.{0} (Discrete Bool)` is not
coconnected, witnessing that `incl (Discrete Bool)` is not essentially surjective. -/
theorem not_isCoconnected_boolPair :
    ¬ IsCoconnected.{0} (⟨Bool, Discrete.mk⟩ : FormalProduct.{0} (Discrete Bool)) := by
  rw [isCoconnected_iff_essImage_incl]
  rintro ⟨_, ⟨e⟩⟩
  let eI : Bool ≃ PUnit.{1} := equivOfIso e
  exact Bool.false_ne_true (eI.injective (Subsingleton.elim _ _))

/-- Every singleton object `(incl (Discrete Bool)).obj (Discrete.mk true)` is coconnected in
`FormalProduct.{0} (Discrete Bool)`. -/
theorem isCoconnected_incl_discrete_true :
    IsCoconnected.{0} ((incl.{0} (Discrete Bool)).obj (Discrete.mk true)) :=
  isCoconnected_incl_obj (Discrete.mk true)

/-- The canonical functor `Discrete.functor (fun b : Bool ↦ if b then ℕ else ℤ)` extends via
`FormalProduct.map` sending `⟨Bool, Discrete.mk⟩` to `(ℤ, ℕ)`. -/
theorem map_bool_to_type_obj :
    let U : Discrete Bool ⥤ Type 0 := Discrete.functor fun b ↦ if b then ℕ else ℤ
    ((map.{0} U).obj ⟨Bool, Discrete.mk⟩).obj true = ℕ ∧
      ((map.{0} U).obj ⟨Bool, Discrete.mk⟩).obj false = ℤ :=
  ⟨rfl, rfl⟩

/-- `FormalProduct.{0} (Type 0)` is `0`-complete because `Type 0` has all `0`-small connected
limits. -/
theorem hasLimitsOfSize_formalProduct_type :
    HasLimitsOfSize.{0, 0} (FormalProduct.{0} (Type 0)) :=
  (hasLimitsOfSize_iff_hasConnectedLimits (C := Type 0)).2 ⟨fun _ _ _ ↦ inferInstance⟩

end Examples
end FormalProduct
end PaperLib.CategoryTheory.Limits
