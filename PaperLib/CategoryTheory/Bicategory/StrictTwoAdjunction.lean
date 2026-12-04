module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Data.ZMod.Basic

/-!
# Strict 2-Natural Transformations, Strict 2-Adjunctions, and Street's Criterion

Strict `2`-natural transformations, strict `2`-adjunctions, and strict `2`-isomorphisms between
strict bicategories at full universe generality, together with Street's `Cat`-enrichment criterion
for bifunctoriality and concrete separation witnesses.

## Main declarations

* `CategoryTheory.StrictPseudofunctor.{ext_heq, id_comp, comp_id, comp_assoc, map_eqToHom}`
* `CategoryTheory.Bicategory.StrictNatTrans.{ext, id, vcomp, whiskerLeft, whiskerRight,
  whisker_exchange, cast, toStrongTrans, toNatTrans, toNatTrans_injective}`
* `CategoryTheory.Bicategory.StrictTwoAdjunction.{left_triangle_trans, right_triangle_trans,
  homFunctor, homInverse, homFunctor_comp_homInverse, homInverse_comp_homFunctor,
  homEquivalence, homCatIso, toAdjunction, id, comp, conjugate, hom_comp_conjugate_left,
  hom_comp_conjugate_right, eq_conjugate_left_of_comm, eq_conjugate_right_of_comm}`
* `CategoryTheory.Bicategory.StrictTwoIso.{refl, symm, trans, toStrictTwoAdjunction,
  homEquivalence, homCatIso}`
* `CategoryTheory.Bicategory.{prodFunctorOfWhiskering, eq_prodFunctorOfWhiskering_of_whiskering,
  existsUnique_prodFunctor_of_whiskering, exists_prodFunctor_iff_whiskering, compBifunctor,
  compBifunctor_eq_prodFunctorOfWhiskering}`
* `CategoryTheory.LocallyDiscrete.{strictPseudofunctor, strictNatTrans}`,
  `CategoryTheory.Adjunction.toStrictTwoAdjunction`,
  `CategoryTheory.Bicategory.{finTwoInclStrictTwoAdj, finTwoInclStrictTwoAdj_witnesses,
  not_exists_strictNatTrans_toNatTrans_eq_zmodTwoIdNatTrans, not_surjective_toNatTrans_zmodTwo}`
-/

public section

namespace CategoryTheory
open Category
universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

/-! ### 1. Extensionality and Composition Laws for `StrictPseudofunctor` -/

namespace StrictPseudofunctor
section Extensionality
variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {E : Type u₄} [Bicategory.{w₄, v₄} E]

/-- Universe-polymorphic extensionality for `StrictPseudofunctor` between arbitrary bicategories. -/
theorem ext_heq {F G : StrictPseudofunctor B C} (hobj : F.obj = G.obj)
    (hmap : ∀ {x y : B} (f : x ⟶ y), HEq (F.map f) (G.map f))
    (hmap₂ : ∀ {x y : B} {f g : x ⟶ y} (η : f ⟶ g), HEq (F.map₂ η) (G.map₂ η)) : F = G := by
  cases F with | mk Fsu Fmc Fmceq => cases G with | mk Gsu Gmc Gmceq =>
  cases Fsu with | mk Fps Fmid Fmideq => cases Gsu with | mk Gps Gmid Gmideq =>
  cases Fps with | mk Fpl _ _ _ _ _ _ _ => cases Gps with | mk Gpl _ _ _ _ _ _ _ =>
  cases Fpl with | mk Fps' _ _ => cases Gpl with | mk Gps' _ _ =>
  cases Fps' with | mk Fpf Fmap₂ => cases Gps' with | mk Gpf Gmap₂ =>
  cases Fpf with | mk Fobj Fmap => cases Gpf with | mk Gobj Gmap =>
  dsimp at hobj hmap hmap₂; subst hobj
  have hm : @Fmap = @Gmap := funext fun _ ↦ funext fun _ ↦ funext fun f ↦ eq_of_heq (hmap f)
  subst hm
  have hm2 : @Fmap₂ = @Gmap₂ :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun η ↦ eq_of_heq (hmap₂ η)
  subst hm2; congr
  · exact funext fun x ↦ (Fmideq x).trans (Gmideq x).symm
  · exact funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun f ↦ funext fun g ↦
      (Fmceq f g).trans (Gmceq f g).symm

/-- Left identity law `(StrictPseudofunctor.id B).comp F = F`. -/
theorem id_comp (F : StrictPseudofunctor B C) : (StrictPseudofunctor.id B).comp F = F :=
  ext_heq rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
/-- Right identity law `F.comp (StrictPseudofunctor.id C) = F`. -/
theorem comp_id (F : StrictPseudofunctor B C) : F.comp (StrictPseudofunctor.id C) = F :=
  ext_heq rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
/-- Associativity of composition `(F.comp G).comp H = F.comp (G.comp H)`. -/
theorem comp_assoc (F : StrictPseudofunctor B C) (G : StrictPseudofunctor C D)
    (H : StrictPseudofunctor D E) : (F.comp G).comp H = F.comp (G.comp H) :=
  ext_heq rfl (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
/-- Image of `eqToHom` under a strict pseudofunctor between arbitrary bicategories. -/
theorem map_eqToHom (F : StrictPseudofunctor B C) {x y : B} (h : x = y) :
    F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by subst h; exact F.map_id x
/-- Heterogeneous equality of `1`-cell images under equal strict pseudofunctors. -/
theorem congr_map_heq {F G : StrictPseudofunctor B C} (h : F = G) {x y : B} (f : x ⟶ y) :
    HEq (F.map f) (G.map f) := by subst h; rfl
/-- Underlying `1`-functor of `StrictPseudofunctor.id B` is `𝟭 B`. -/
theorem toFunctor_id [Bicategory.Strict B] :
    (StrictPseudofunctor.id B).toFunctor = 𝟭 B := rfl
/-- Underlying `1`-functor of `F.comp G` is `F.toFunctor ⋙ G.toFunctor`. -/
theorem toFunctor_comp [Bicategory.Strict B] [Bicategory.Strict C] [Bicategory.Strict D]
    (F : StrictPseudofunctor B C) (G : StrictPseudofunctor C D) :
    (F.comp G).toFunctor = F.toFunctor ⋙ G.toFunctor := rfl
end Extensionality
end StrictPseudofunctor

namespace Bicategory
section HEqHelpers
private lemma eq_of_heq_nat₂ {X : Type*} [Bicategory X] {a b : X} {f₁ f₂ g₁ g₂ : a ⟶ b}
    (p : f₁ = g₁) (q : f₂ = g₂) {u : f₁ ⟶ f₂} {v : g₁ ⟶ g₂} (h : HEq u v) :
    u ≫ eqToHom q = eqToHom p ≫ v := by subst p q; simp [eq_of_heq h]
private lemma heq_of_nat₂ {X : Type*} [Bicategory X] {a b : X} {f₁ f₂ g₁ g₂ : a ⟶ b}
    {p : f₁ = g₁} {q : f₂ = g₂} {u : f₁ ⟶ f₂} {v : g₁ ⟶ g₂} (h : u ≫ eqToHom q = eqToHom p ≫ v) :
    HEq u v := by
  subst p q; simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h; exact heq_of_eq h
private lemma heq_id_whiskerLeft {X : Type*} [Bicategory X] [Bicategory.Strict X] {x y : X}
    {u v : x ⟶ y} (α : u ⟶ v) : 𝟙 x ◁ α ≍ α := by
  have h := leftUnitor_naturality α
  rw [Strict.leftUnitor_eqToIso, Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.hom] at h
  exact (conj_eqToHom_iff_heq _ _ (Strict.id_comp u) (Strict.id_comp v)).mp
    (((comp_eqToHom_iff _ _ _).mp h).trans (Category.assoc _ _ _))
private lemma heq_whiskerRight_id {X : Type*} [Bicategory X] [Bicategory.Strict X] {x y : X}
    {u v : x ⟶ y} (α : u ⟶ v) : α ▷ 𝟙 y ≍ α := by
  have h := rightUnitor_naturality α
  rw [Strict.rightUnitor_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.hom] at h
  exact (conj_eqToHom_iff_heq _ _ (Strict.comp_id u) (Strict.comp_id v)).mp
    (((comp_eqToHom_iff _ _ _).mp h).trans (Category.assoc _ _ _))
private lemma heq_comp_whiskerLeft {X : Type*} [Bicategory X] [Bicategory.Strict X] {x y z w : X}
    (u : x ⟶ y) (v : y ⟶ z) {p q : z ⟶ w} (α : p ⟶ q) : (u ≫ v) ◁ α ≍ u ◁ v ◁ α := by
  have h := associator_naturality_right u v α
  rw [Strict.associator_eqToIso, Strict.associator_eqToIso, eqToIso.hom, eqToIso.hom] at h
  exact (conj_eqToHom_iff_heq _ _ (Strict.assoc u v p) (Strict.assoc u v q)).mp
    (((comp_eqToHom_iff _ _ _).mp h).trans (Category.assoc _ _ _))
private lemma heq_whiskerRight_comp {X : Type*} [Bicategory X] [Bicategory.Strict X] {x y z w : X}
    {p q : x ⟶ y} (α : p ⟶ q) (v : y ⟶ z) (t : z ⟶ w) : α ▷ (v ≫ t) ≍ α ▷ v ▷ t := by
  have h := associator_naturality_left α v t
  rw [Strict.associator_eqToIso, Strict.associator_eqToIso, eqToIso.hom, eqToIso.hom] at h
  exact ((conj_eqToHom_iff_heq _ _ (Strict.assoc p v t) (Strict.assoc q v t)).mp
    (((comp_eqToHom_iff _ _ _).mp h).trans (Category.assoc _ _ _))).symm
private lemma heq_whisker_assoc {X : Type*} [Bicategory X] [Bicategory.Strict X] {x y z w : X}
    (u : x ⟶ y) {p q : y ⟶ z} (α : p ⟶ q) (t : z ⟶ w) : (u ◁ α) ▷ t ≍ u ◁ α ▷ t := by
  have h := associator_naturality_middle u α t
  rw [Strict.associator_eqToIso, Strict.associator_eqToIso, eqToIso.hom, eqToIso.hom] at h
  exact (conj_eqToHom_iff_heq _ _ (Strict.assoc u p t) (Strict.assoc u q t)).mp
    (((comp_eqToHom_iff _ _ _).mp h).trans (Category.assoc _ _ _))
private lemma heq_whiskerLeft_of_heq {X : Type*} [Bicategory X] {x y z : X} (f : x ⟶ y)
    {g₁ g₂ g₁' g₂' : y ⟶ z} (hg₁ : g₁ = g₁') (hg₂ : g₂ = g₂') {α : g₁ ⟶ g₂} {α' : g₁' ⟶ g₂'}
    (hα : HEq α α') : HEq (f ◁ α) (f ◁ α') := by subst hg₁ hg₂; cases eq_of_heq hα; rfl
private lemma heq_whiskerRight_of_heq {X : Type*} [Bicategory X] {x y z : X}
    {f₁ f₂ f₁' f₂' : x ⟶ y} (g : y ⟶ z) (hf₁ : f₁ = f₁') (hf₂ : f₂ = f₂') {α : f₁ ⟶ f₂}
    {α' : f₁' ⟶ f₂'} (hα : HEq α α') : HEq (α ▷ g) (α' ▷ g) := by
  subst hf₁ hf₂; cases eq_of_heq hα; rfl
private lemma heq_whiskerLeft_comp_eq {X : Type*} [Bicategory X] {x y z : X} {f₁ f₂ : x ⟶ y}
    (hf : f₁ = f₂) {g₁ g₂ : y ⟶ z} (α : g₁ ⟶ g₂) : HEq (f₁ ◁ α) (f₂ ◁ α) := by subst hf; rfl
private lemma heq_whiskerRight_comp_eq {X : Type*} [Bicategory X] {x y z : X} {f₁ f₂ : x ⟶ y}
    (α : f₁ ⟶ f₂) {g₁ g₂ : y ⟶ z} (hg : g₁ = g₂) : HEq (α ▷ g₁) (α ▷ g₂) := by subst hg; rfl
private lemma heq_oneCell_comp {X : Type*} [Bicategory X] {x x' y y' z z' : X} (hx : x = x')
    (hy : y = y') (hz : z = z') {f : x ⟶ y} {f' : x' ⟶ y'} {g : y ⟶ z} {g' : y' ⟶ z'}
    (hf : HEq f f') (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  subst hx hy hz; cases eq_of_heq hf; cases eq_of_heq hg; rfl
private lemma heq_strictMap_of_heq {X Y : Type*} [Bicategory X] [Bicategory Y]
    (P : StrictPseudofunctor X Y) {x x' y y' : X} (hx : x = x') (hy : y = y') {f : x ⟶ y}
    {f' : x' ⟶ y'} (hf : HEq f f') : HEq (P.map f) (P.map f') := by
  subst hx hy; cases eq_of_heq hf; rfl
private lemma heq_strictMap₂_of_heq {X Y : Type*} [Bicategory X] [Bicategory Y]
    (P : StrictPseudofunctor X Y) {x y : X} {f₁ f₂ f₁' f₂' : x ⟶ y} (hf₁ : f₁ = f₁')
    (hf₂ : f₂ = f₂') {η : f₁ ⟶ f₂} {η' : f₁' ⟶ f₂'} (hη : HEq η η') :
    HEq (P.map₂ η) (P.map₂ η') := by subst hf₁ hf₂; cases eq_of_heq hη; rfl
private lemma heq_eqToHom_whiskerLeft_whiskerRight {X : Type*} [Bicategory X] [Bicategory.Strict X]
    {x x' y y' : X} (hx : x' = x) (hy : y = y') {u v : x ⟶ y} (α : u ⟶ v) :
    HEq (eqToHom hx ◁ α ▷ eqToHom hy) α := by
  subst hx hy; simp only [eqToHom_refl]; exact (heq_id_whiskerLeft _).trans (heq_whiskerRight_id _)
end HEqHelpers

/-! ### 2. Strict 2-Natural Transformations (`StrictNatTrans`) -/

section StrictNatTrans
section
variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- A strict `2`-natural transformation between `F, G : StrictPseudofunctor B C` consists of
`1`-morphisms `app a : F.obj a ⟶ G.obj a` satisfying strict `1`-naturality and `2`-cell naturality
up to `eqToHom`. -/
structure StrictNatTrans (F G : StrictPseudofunctor B C) where
  /-- Component `1`-morphism at each object `a : B`. -/
  app (a : B) : F.obj a ⟶ G.obj a
  /-- Strict `1`-naturality square on each `1`-morphism `f : a ⟶ b`. -/
  naturality {a b : B} (f : a ⟶ b) : F.map f ≫ app b = app a ≫ G.map f
  /-- Compatibility with `2`-morphisms `η : f ⟶ g` up to `eqToHom` transport. -/
  naturality₂ {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    F.map₂ η ▷ app b ≫ eqToHom (naturality g) = eqToHom (naturality f) ≫ app a ◁ G.map₂ η
end

namespace StrictNatTrans
section Basic
variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {D : Type u₃} [Bicategory.{w₃, v₃} D]

/-- Two strict `2`-natural transformations are equal if they agree on all object components. -/
@[ext] theorem ext {F G : StrictPseudofunctor B C} {σ τ : StrictNatTrans F G}
    (h : ∀ a, σ.app a = τ.app a) : σ = τ := by
  cases σ; cases τ; have happ : _ = _ := funext h; subst happ; rfl

/-- Left whiskering of `σ : StrictNatTrans G H` by `F : StrictPseudofunctor B C`. -/
@[expose] def whiskerLeft (F : StrictPseudofunctor B C) {G H : StrictPseudofunctor C D}
    (σ : StrictNatTrans G H) : StrictNatTrans (F.comp G) (F.comp H) where
  app a := σ.app (F.obj a); naturality f := σ.naturality (F.map f)
  naturality₂ η := σ.naturality₂ (F.map₂ η)

/-- Component `1`-morphism of `whiskerLeft F σ`. -/
@[simp, grind =] theorem whiskerLeft_app (F : StrictPseudofunctor B C)
    {G H : StrictPseudofunctor C D} (σ : StrictNatTrans G H) (a : B) :
    (whiskerLeft F σ).app a = σ.app (F.obj a) := rfl

/-- Right whiskering of `σ : StrictNatTrans F G` by `H : StrictPseudofunctor C D`. -/
def whiskerRight {F G : StrictPseudofunctor B C} (σ : StrictNatTrans F G)
    (H : StrictPseudofunctor C D) : StrictNatTrans (F.comp H) (G.comp H) where
  app a := H.map (σ.app a)
  naturality {a b} f := by
    change H.map (F.map f) ≫ H.map (σ.app b) = H.map (σ.app a) ≫ H.map (G.map f)
    rw [← H.map_comp, σ.naturality f, H.map_comp]
  naturality₂ {a b} {f g} η := by
    refine eq_of_heq_nat₂ _ _ ?_
    have hr : HEq (H.map₂ (F.map₂ η) ▷ H.map (σ.app b)) (H.map₂ (F.map₂ η ▷ σ.app b)) := by
      have h := H.map₂_whisker_right (F.map₂ η) (σ.app b)
      rw [H.mapComp_eq_eqToIso, H.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv] at h
      exact ((heq_of_eq h).trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))).symm
    have hl : HEq (H.map₂ (σ.app a ◁ G.map₂ η)) (H.map (σ.app a) ◁ H.map₂ (G.map₂ η)) := by
      have h := H.map₂_whisker_left (σ.app a) (G.map₂ η)
      rw [H.mapComp_eq_eqToIso, H.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv] at h
      exact (heq_of_eq h).trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))
    exact hr.trans ((heq_strictMap₂_of_heq H (σ.naturality f) (σ.naturality g)
      (heq_of_nat₂ (σ.naturality₂ η))).trans hl)

/-- Component `1`-morphism of `whiskerRight σ H`. -/
@[simp] theorem whiskerRight_app {F G : StrictPseudofunctor B C}
    (σ : StrictNatTrans F G) (H : StrictPseudofunctor C D) (a : B) :
    (whiskerRight σ H).app a = H.map (σ.app a) := by rfl

/-- Transport a strict `2`-natural transformation along equalities of strict pseudofunctors. -/
@[expose] def cast {F F' G G' : StrictPseudofunctor B C} (hF : F = F') (hG : G = G')
    (σ : StrictNatTrans F G) : StrictNatTrans F' G' := by subst hF hG; exact σ

/-- Reflexive `cast` is the identity. -/
@[simp] theorem cast_rfl {F G : StrictPseudofunctor B C} (σ : StrictNatTrans F G) :
    σ.cast rfl rfl = σ := rfl
/-- Component `1`-morphism of `σ.cast hF hG` in a strict target bicategory. -/
@[simp, grind =] theorem cast_app [Bicategory.Strict C] {F F' G G' : StrictPseudofunctor B C}
    (hF : F = F') (hG : G = G') (σ : StrictNatTrans F G) (a : B) :
    (σ.cast hF hG).app a = eqToHom (congrArg (fun P ↦ P.obj a) hF).symm ≫ σ.app a ≫
      eqToHom (congrArg (fun P ↦ P.obj a) hG) := by subst hF hG; simp [cast]
/-- Heterogeneous equality between `(σ.cast hF hG).app a` and `σ.app a`. -/
theorem cast_app_heq {F F' G G' : StrictPseudofunctor B C} (hF : F = F') (hG : G = G')
    (σ : StrictNatTrans F G) (a : B) : HEq ((σ.cast hF hG).app a) (σ.app a) := by subst hF hG; rfl
/-- Composition of two `cast` transports. -/
@[simp] theorem cast_cast {F F' F'' G G' G'' : StrictPseudofunctor B C} (hF : F = F') (hG : G = G')
    (hF' : F' = F'') (hG' : G' = G'') (σ : StrictNatTrans F G) :
    (σ.cast hF hG).cast hF' hG' = σ.cast (hF.trans hF') (hG.trans hG') := by
  subst hF hG hF' hG'; rfl

/-- Underlying `1`-categorical natural transformation `F.toFunctor ⟶ G.toFunctor`. -/
@[expose] def toNatTrans [Bicategory.Strict B] [Bicategory.Strict C]
    {F G : StrictPseudofunctor B C} (σ : StrictNatTrans F G) : F.toFunctor ⟶ G.toFunctor where
  app := σ.app; naturality {_ _} f := σ.naturality f

/-- Component morphism of `σ.toNatTrans`. -/
@[simp, grind =] theorem toNatTrans_app [Bicategory.Strict B] [Bicategory.Strict C]
    {F G : StrictPseudofunctor B C} (σ : StrictNatTrans F G) (a : B) :
    σ.toNatTrans.app a = σ.app a := rfl
/-- The forgetful map `StrictNatTrans.toNatTrans` is injective. -/
theorem toNatTrans_injective [Bicategory.Strict B] [Bicategory.Strict C]
    {F G : StrictPseudofunctor B C} : Function.Injective (toNatTrans (F := F) (G := G)) :=
  fun _ _ h ↦ ext fun a ↦ congrArg (fun α ↦ α.app a) h
private theorem strongTrans_eq_of_app_heq {F G : B ⥤ᵖ C}
    {η θ : Pseudofunctor.StrongTrans F G} (h_app : η.app = θ.app)
    (h_nat : ∀ {a b : B} (f : a ⟶ b), HEq (η.naturality f).hom (θ.naturality f).hom) :
    η = θ := by
  cases η; cases θ; dsimp at h_app; subst h_app; congr; funext _ _ _; ext; exact eq_of_heq (h_nat _)
end Basic

section CastWhisker
variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {E : Type u₄} [Bicategory.{w₄, v₄} E]

/-- Left whiskering along a composite strict pseudofunctor. -/
theorem whiskerLeft_comp (F : StrictPseudofunctor B C) (G : StrictPseudofunctor C D)
    {H K : StrictPseudofunctor D E} (σ : StrictNatTrans H K) :
    (whiskerLeft (F.comp G) σ).cast (StrictPseudofunctor.comp_assoc F G H)
        (StrictPseudofunctor.comp_assoc F G K) = whiskerLeft F (whiskerLeft G σ) := by
  ext a; exact eq_of_heq (cast_app_heq _ _ _ a)
/-- Iterated right whiskering agrees with right whiskering by a composite strict pseudofunctor. -/
theorem whiskerRight_comp {F G : StrictPseudofunctor B C} (σ : StrictNatTrans F G)
    (H : StrictPseudofunctor C D) (K : StrictPseudofunctor D E) :
    (whiskerRight (whiskerRight σ H) K).cast (StrictPseudofunctor.comp_assoc F H K)
        (StrictPseudofunctor.comp_assoc G H K) = whiskerRight σ (H.comp K) := by
  ext a; exact eq_of_heq (cast_app_heq _ _ _ a)
/-- Left whiskering by `StrictPseudofunctor.id B`. -/
theorem whiskerLeft_id_left {F G : StrictPseudofunctor B C} (σ : StrictNatTrans F G) :
    (whiskerLeft (StrictPseudofunctor.id B) σ).cast
        (StrictPseudofunctor.id_comp F) (StrictPseudofunctor.id_comp G) = σ := by
  ext a; exact eq_of_heq (cast_app_heq _ _ _ a)
/-- Right whiskering by `StrictPseudofunctor.id C`. -/
theorem whiskerRight_id_right {F G : StrictPseudofunctor B C} (σ : StrictNatTrans F G) :
    (whiskerRight σ (StrictPseudofunctor.id C)).cast
        (StrictPseudofunctor.comp_id F) (StrictPseudofunctor.comp_id G) = σ := by
  ext a; exact eq_of_heq (cast_app_heq _ _ _ a)
/-- Mixed associativity of `whiskerLeft` and `whiskerRight`. -/
theorem whiskerLeft_whiskerRight (F : StrictPseudofunctor B C) {G H : StrictPseudofunctor C D}
    (σ : StrictNatTrans G H) (K : StrictPseudofunctor D E) :
    (whiskerRight (whiskerLeft F σ) K).cast (StrictPseudofunctor.comp_assoc F G K)
        (StrictPseudofunctor.comp_assoc F H K) = whiskerLeft F (whiskerRight σ K) := by
  ext a; exact eq_of_heq (cast_app_heq _ _ _ a)
end CastWhisker

section StrictTarget
variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [Bicategory.Strict C]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] [Bicategory.Strict D]

/-- Identity strict `2`-natural transformation on `F : StrictPseudofunctor B C`. -/
def id (F : StrictPseudofunctor B C) : StrictNatTrans F F where
  app a := 𝟙 (F.obj a)
  naturality f := by simp only [Strict.comp_id, Strict.id_comp]
  naturality₂ η :=
    eq_of_heq_nat₂ _ _ ((heq_whiskerRight_id (F.map₂ η)).trans (heq_id_whiskerLeft (F.map₂ η)).symm)

/-- Component `1`-morphism of `StrictNatTrans.id F`. -/
@[simp] theorem id_app (F : StrictPseudofunctor B C) (a : B) :
    (id F).app a = 𝟙 (F.obj a) := by rfl

/-- Vertical composition of strict `2`-natural transformations. -/
def vcomp {F G H : StrictPseudofunctor B C}
    (σ : StrictNatTrans F G) (τ : StrictNatTrans G H) : StrictNatTrans F H where
  app a := σ.app a ≫ τ.app a
  naturality f := by
    rw [← Strict.assoc, σ.naturality f, Strict.assoc, τ.naturality f, ← Strict.assoc]
  naturality₂ {a b} {f g} η :=
    eq_of_heq_nat₂ _ _ <|
      (heq_whiskerRight_comp (F.map₂ η) (σ.app b) (τ.app b)).trans
        ((heq_whiskerRight_of_heq (τ.app b) (σ.naturality f) (σ.naturality g)
          (heq_of_nat₂ (σ.naturality₂ η))).trans
        ((heq_whisker_assoc (σ.app a) (G.map₂ η) (τ.app b)).trans
        ((heq_whiskerLeft_of_heq (σ.app a) (τ.naturality f) (τ.naturality g)
          (heq_of_nat₂ (τ.naturality₂ η))).trans
        (heq_comp_whiskerLeft (σ.app a) (τ.app a) (H.map₂ η)).symm)))

/-- Component `1`-morphism of `σ.vcomp τ`. -/
@[simp] theorem vcomp_app {F G H : StrictPseudofunctor B C}
    (σ : StrictNatTrans F G) (τ : StrictNatTrans G H) (a : B) :
    (σ.vcomp τ).app a = σ.app a ≫ τ.app a := by rfl
/-- Left unit law for vertical composition. -/
@[simp] theorem id_vcomp {F G : StrictPseudofunctor B C} (σ : StrictNatTrans F G) :
    (id F).vcomp σ = σ := by ext a; simp only [vcomp_app, id_app, Strict.id_comp]
/-- Right unit law for vertical composition. -/
@[simp] theorem vcomp_id {F G : StrictPseudofunctor B C} (σ : StrictNatTrans F G) :
    σ.vcomp (id G) = σ := by ext a; simp only [vcomp_app, id_app, Strict.comp_id]
/-- Associativity of vertical composition. -/
@[simp] theorem vcomp_assoc {F G H K : StrictPseudofunctor B C}
    (σ : StrictNatTrans F G) (τ : StrictNatTrans G H) (υ : StrictNatTrans H K) :
    (σ.vcomp τ).vcomp υ = σ.vcomp (τ.vcomp υ) := by ext a; simp only [vcomp_app, Strict.assoc]
/-- Right whiskering preserves `StrictNatTrans.id`. -/
@[simp] theorem whiskerRight_id (F : StrictPseudofunctor B C) (H : StrictPseudofunctor C D) :
    whiskerRight (id F) H = id (F.comp H) := by
  ext a; simp only [whiskerRight_app, id_app, H.map_id]; rfl
/-- Right whiskering preserves vertical composition. -/
@[simp] theorem whiskerRight_vcomp {F G H : StrictPseudofunctor B C}
    (σ : StrictNatTrans F G) (τ : StrictNatTrans G H) (K : StrictPseudofunctor C D) :
    whiskerRight (σ.vcomp τ) K = (whiskerRight σ K).vcomp (whiskerRight τ K) := by
  ext a; simp only [whiskerRight_app, vcomp_app, K.map_comp]; rfl

/-- Promote `σ : StrictNatTrans F G` to `Pseudofunctor.StrongTrans`. -/
@[expose] def toStrongTrans {F G : StrictPseudofunctor B C} (σ : StrictNatTrans F G) :
    Pseudofunctor.StrongTrans F.toPseudofunctor G.toPseudofunctor where
  app := σ.app; naturality f := eqToIso (σ.naturality f); naturality_naturality η := σ.naturality₂ η
  naturality_id a := by
    simp only [eqToIso.hom, eqToIso.inv, F.mapId_eq_eqToIso, G.mapId_eq_eqToIso,
      Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, whiskerLeft_eqToHom,
      eqToHom_whiskerRight, eqToHom_trans]
  naturality_comp f g := by
    simp only [eqToIso.hom, F.mapComp_eq_eqToIso, G.mapComp_eq_eqToIso, Strict.associator_eqToIso,
      eqToIso.inv, whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans]

/-- Component `1`-morphism of `σ.toStrongTrans`. -/
@[simp, grind =] theorem toStrongTrans_app {F G : StrictPseudofunctor B C}
    (σ : StrictNatTrans F G) (a : B) : σ.toStrongTrans.app a = σ.app a := rfl
/-- Naturality `2`-isomorphism of `σ.toStrongTrans`. -/
@[simp, grind =] theorem toStrongTrans_naturality {F G : StrictPseudofunctor B C}
    (σ : StrictNatTrans F G) {a b : B} (f : a ⟶ b) :
    σ.toStrongTrans.naturality f = eqToIso (σ.naturality f) := rfl
/-- `toStrongTrans` preserves identity. -/
@[simp] theorem toStrongTrans_id (F : StrictPseudofunctor B C) :
    (id F).toStrongTrans = Pseudofunctor.StrongTrans.id F.toPseudofunctor := by
  refine strongTrans_eq_of_app_heq (funext fun _ ↦ rfl) fun {a b} f ↦ heq_of_eq ?_
  have hr : ((Pseudofunctor.StrongTrans.id F.toPseudofunctor).naturality f).hom =
      (ρ_ (F.map f)).hom ≫ (λ_ (F.map f)).inv := rfl
  rw [hr]; simp only [toStrongTrans_naturality, eqToIso.hom, eqToIso.inv,
    Strict.rightUnitor_eqToIso, Strict.leftUnitor_eqToIso, eqToHom_trans]; rfl
/-- `toStrongTrans` preserves vertical composition. -/
@[simp] theorem toStrongTrans_vcomp {F G H : StrictPseudofunctor B C}
    (σ : StrictNatTrans F G) (τ : StrictNatTrans G H) :
    (σ.vcomp τ).toStrongTrans =
      Pseudofunctor.StrongTrans.vcomp σ.toStrongTrans τ.toStrongTrans := by
  refine strongTrans_eq_of_app_heq (funext fun _ ↦ rfl) fun {a b} f ↦ heq_of_eq ?_
  have hr : ((Pseudofunctor.StrongTrans.vcomp σ.toStrongTrans τ.toStrongTrans).naturality f).hom =
      (α_ (F.map f) (σ.app b) (τ.app b)).inv ≫ (eqToIso (σ.naturality f)).hom ▷ τ.app b ≫
        (α_ (σ.app a) (G.map f) (τ.app b)).hom ≫
        σ.app a ◁ (eqToIso (τ.naturality f)).hom ≫ (α_ (σ.app a) (τ.app a) (H.map f)).inv := rfl
  rw [hr]; simp only [toStrongTrans_naturality, eqToIso.hom, eqToIso.inv,
    Strict.associator_eqToIso, eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_trans]; rfl
/-- `toNatTrans` maps `id` to `𝟙 F.toFunctor`. -/
@[simp] theorem toNatTrans_id [Bicategory.Strict B] (F : StrictPseudofunctor B C) :
    (id F).toNatTrans = 𝟙 F.toFunctor := by ext a; simp only [toNatTrans_app, id_app]; rfl
/-- `toNatTrans` maps `vcomp` to vertical composition of `1`-natural transformations. -/
@[simp] theorem toNatTrans_vcomp [Bicategory.Strict B] {F G H : StrictPseudofunctor B C}
    (σ : StrictNatTrans F G) (τ : StrictNatTrans G H) :
    (σ.vcomp τ).toNatTrans = σ.toNatTrans ≫ τ.toNatTrans := by
  ext a; simp only [toNatTrans_app, vcomp_app, NatTrans.comp_app]; rfl
/-- `toNatTrans` commutes with `whiskerLeft`. -/
@[simp] theorem toNatTrans_whiskerLeft [Bicategory.Strict B]
    (F : StrictPseudofunctor B C) {G H : StrictPseudofunctor C D} (σ : StrictNatTrans G H) :
    (whiskerLeft F σ).toNatTrans = Functor.whiskerLeft F.toFunctor σ.toNatTrans := by
  ext a; simp only [toNatTrans_app, whiskerLeft_app, Functor.whiskerLeft_app]; rfl
/-- `toNatTrans` commutes with `whiskerRight`. -/
@[simp] theorem toNatTrans_whiskerRight [Bicategory.Strict B] {F G : StrictPseudofunctor B C}
    (σ : StrictNatTrans F G) (H : StrictPseudofunctor C D) :
    (whiskerRight σ H).toNatTrans = Functor.whiskerRight σ.toNatTrans H.toFunctor := by
  ext a; simp only [toNatTrans_app, whiskerRight_app, Functor.whiskerRight_app]; rfl
end StrictTarget

section StrictTargetWhisker
variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] [Bicategory.Strict D]

/-- Left whiskering preserves `StrictNatTrans.id`. -/
@[simp] theorem whiskerLeft_id (F : StrictPseudofunctor B C) (G : StrictPseudofunctor C D) :
    whiskerLeft F (id G) = id (F.comp G) := by ext a; simp only [whiskerLeft_app, id_app]; rfl
/-- Left whiskering preserves vertical composition. -/
@[simp] theorem whiskerLeft_vcomp (F : StrictPseudofunctor B C) {G H K : StrictPseudofunctor C D}
    (σ : StrictNatTrans G H) (τ : StrictNatTrans H K) :
    whiskerLeft F (σ.vcomp τ) = (whiskerLeft F σ).vcomp (whiskerLeft F τ) := by
  ext a; simp only [whiskerLeft_app, vcomp_app]; rfl
/-- Horizontal middle-four interchange between `whiskerRight` and `whiskerLeft`. -/
theorem whisker_exchange {F F' : StrictPseudofunctor B C} {G G' : StrictPseudofunctor C D}
    (σ : StrictNatTrans F F') (τ : StrictNatTrans G G') :
    (whiskerRight σ G).vcomp (whiskerLeft F' τ) =
      (whiskerLeft F τ).vcomp (whiskerRight σ G') := by
  ext a; simp only [vcomp_app, whiskerRight_app, whiskerLeft_app]; exact τ.naturality (σ.app a)
end StrictTargetWhisker
end StrictNatTrans
end StrictNatTrans

/-! ### 3. Strict 2-Adjunctions (`StrictTwoAdjunction`) -/

section StrictTwoAdjunction
section
variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- A strict `2`-adjunction between `F : StrictPseudofunctor B C` and `G : StrictPseudofunctor C B`
consists of strict `2`-natural transformations `unit` and `counit` satisfying the triangle laws. -/
structure StrictTwoAdjunction (F : StrictPseudofunctor B C) (G : StrictPseudofunctor C B) where
  /-- Unit strict `2`-natural transformation `id B ⟶ F.comp G`. -/
  unit : StrictNatTrans (StrictPseudofunctor.id B) (F.comp G)
  /-- Counit strict `2`-natural transformation `G.comp F ⟶ id C`. -/
  counit : StrictNatTrans (G.comp F) (StrictPseudofunctor.id C)
  /-- Left triangle identity `F.map (unit.app a) ≫ counit.app (F.obj a) = 𝟙 (F.obj a)`. -/
  left_triangle (a : B) : F.map (unit.app a) ≫ counit.app (F.obj a) = 𝟙 (F.obj a)
  /-- Right triangle identity `unit.app (G.obj c) ≫ G.map (counit.app c) = 𝟙 (G.obj c)`. -/
  right_triangle (c : C) : unit.app (G.obj c) ≫ G.map (counit.app c) = 𝟙 (G.obj c)
end

namespace StrictTwoAdjunction
section Basic
variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Extensionality for `StrictTwoAdjunction`. -/
@[ext] theorem ext {F : StrictPseudofunctor B C} {G : StrictPseudofunctor C B}
    {adj₁ adj₂ : StrictTwoAdjunction F G}
    (hunit : adj₁.unit = adj₂.unit) (hcounit : adj₁.counit = adj₂.counit) : adj₁ = adj₂ := by
  cases adj₁; cases adj₂; subst hunit hcounit; rfl

/-- Hom-category functor `(F.obj a ⟶ c) ⥤ (a ⟶ G.obj c)` induced by `adj`. -/
@[expose, simps] def homFunctor {F : StrictPseudofunctor B C} {G : StrictPseudofunctor C B}
    (adj : StrictTwoAdjunction F G) (a : B) (c : C) : (F.obj a ⟶ c) ⥤ (a ⟶ G.obj c) where
  obj f := adj.unit.app a ≫ G.map f
  map α := adj.unit.app a ◁ G.map₂ α
  map_id f := by have h := G.map₂_id f; rw [h]; exact whiskerLeft_id (adj.unit.app a) (G.map f)
  map_comp α β := by
    have h := G.map₂_comp α β; rw [h]; exact whiskerLeft_comp (adj.unit.app a) (G.map₂ α) (G.map₂ β)

/-- Inverse hom-category functor `(a ⟶ G.obj c) ⥤ (F.obj a ⟶ c)` induced by `adj`. -/
@[expose, simps] def homInverse {F : StrictPseudofunctor B C} {G : StrictPseudofunctor C B}
    (adj : StrictTwoAdjunction F G) (a : B) (c : C) : (a ⟶ G.obj c) ⥤ (F.obj a ⟶ c) where
  obj g := F.map g ≫ adj.counit.app c
  map β := F.map₂ β ▷ adj.counit.app c
  map_id g := by have h := F.map₂_id g; rw [h]; exact id_whiskerRight (F.map g) (adj.counit.app c)
  map_comp β γ := by
    have h := F.map₂_comp β γ; rw [h]
    exact comp_whiskerRight (F.map₂ β) (F.map₂ γ) (adj.counit.app c)
end Basic

section TriangleAndHomInv

/-- Equivalence between the pointwise left triangle identity and the strict `2`-natural
transformation equation `(whiskerRight unit F).vcomp (whiskerLeft F counit) = id F`. -/
theorem left_triangle_trans {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] [Bicategory.Strict C]
    {F : StrictPseudofunctor B C} {G : StrictPseudofunctor C B}
    (unit : StrictNatTrans (StrictPseudofunctor.id B) (F.comp G))
    (counit : StrictNatTrans (G.comp F) (StrictPseudofunctor.id C)) :
    (∀ a : B, F.map (unit.app a) ≫ counit.app (F.obj a) = 𝟙 (F.obj a)) ↔
      ((unit.whiskerRight F).cast (StrictPseudofunctor.id_comp F)
          (StrictPseudofunctor.comp_assoc F G F)).vcomp
        ((counit.whiskerLeft F).cast rfl (StrictPseudofunctor.comp_id F)) =
      StrictNatTrans.id F := by
  rw [StrictNatTrans.ext_iff]; refine forall_congr' fun a ↦ ?_
  have h1 : ((unit.whiskerRight F).cast (StrictPseudofunctor.id_comp F)
      (StrictPseudofunctor.comp_assoc F G F)).app a = F.map (unit.app a) :=
    eq_of_heq (StrictNatTrans.cast_app_heq _ _ _ a)
  have h2 : ((counit.whiskerLeft F).cast rfl (StrictPseudofunctor.comp_id F)).app a =
      counit.app (F.obj a) := eq_of_heq (StrictNatTrans.cast_app_heq _ _ _ a)
  rw [StrictNatTrans.vcomp_app, h1, h2, StrictNatTrans.id_app]; exact Iff.rfl

/-- Equivalence between the pointwise right triangle identity and the strict `2`-natural
transformation equation `(whiskerLeft G unit).vcomp (whiskerRight counit G) = id G`. -/
theorem right_triangle_trans {B : Type u₁} [Bicategory.{w₁, v₁} B] [Bicategory.Strict B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C]
    {F : StrictPseudofunctor B C} {G : StrictPseudofunctor C B}
    (unit : StrictNatTrans (StrictPseudofunctor.id B) (F.comp G))
    (counit : StrictNatTrans (G.comp F) (StrictPseudofunctor.id C)) :
    (∀ c : C, unit.app (G.obj c) ≫ G.map (counit.app c) = 𝟙 (G.obj c)) ↔
      ((unit.whiskerLeft G).cast (StrictPseudofunctor.comp_id G)
          (StrictPseudofunctor.comp_assoc G F G).symm).vcomp
        ((counit.whiskerRight G).cast rfl (StrictPseudofunctor.id_comp G)) =
      StrictNatTrans.id G := by
  rw [StrictNatTrans.ext_iff]; refine forall_congr' fun c ↦ ?_
  have h1 : ((unit.whiskerLeft G).cast (StrictPseudofunctor.comp_id G)
      (StrictPseudofunctor.comp_assoc G F G).symm).app c = unit.app (G.obj c) :=
    eq_of_heq (StrictNatTrans.cast_app_heq _ _ _ c)
  have h2 : ((counit.whiskerRight G).cast rfl (StrictPseudofunctor.id_comp G)).app c =
      G.map (counit.app c) := eq_of_heq (StrictNatTrans.cast_app_heq _ _ _ c)
  rw [StrictNatTrans.vcomp_app, h1, h2, StrictNatTrans.id_app]; exact Iff.rfl

/-- Strict inverse equality `adj.homFunctor a c ⋙ adj.homInverse a c = 𝟭 (F.obj a ⟶ c)`. -/
@[simp] theorem homFunctor_comp_homInverse {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] [Bicategory.Strict C]
    {F : StrictPseudofunctor B C} {G : StrictPseudofunctor C B}
    (adj : StrictTwoAdjunction F G) (a : B) (c : C) :
    adj.homFunctor a c ⋙ adj.homInverse a c = 𝟭 (F.obj a ⟶ c) := by
  refine Functor.hext (fun f ↦ ?_) (fun {f₁ f₂} α ↦ ?_)
  · dsimp [homFunctor, homInverse]
    have h1 := congrArg (· ≫ adj.counit.app c) (F.map_comp (adj.unit.app a) (G.map f))
    have h2 : (F.map (adj.unit.app a) ≫ F.map (G.map f)) ≫ adj.counit.app c =
        F.map (adj.unit.app a) ≫ (F.map (G.map f) ≫ adj.counit.app c) := Strict.assoc _ _ _
    have h3 := congrArg (F.map (adj.unit.app a) ≫ ·) (adj.counit.naturality f)
    have h4 : F.map (adj.unit.app a) ≫ (adj.counit.app (F.obj a) ≫ f) =
        (F.map (adj.unit.app a) ≫ adj.counit.app (F.obj a)) ≫ f := (Strict.assoc _ _ _).symm
    exact h1.trans (h2.trans (h3.trans (h4.trans
      ((congrArg (· ≫ f) (adj.left_triangle a)).trans (Strict.id_comp f)))))
  · dsimp [homFunctor, homInverse]
    have h0 := F.map₂_whisker_left (adj.unit.app a) (G.map₂ α)
    have hm1 := F.mapComp_eq_eqToIso (adj.unit.app a) (G.map f₁)
    have hm2 := F.mapComp_eq_eqToIso (adj.unit.app a) (G.map f₂)
    rw [hm1, hm2, eqToIso.hom, eqToIso.inv] at h0
    have h1 := (heq_of_eq h0).trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))
    exact (heq_whiskerRight_of_heq (adj.counit.app c) (F.map_comp _ _) (F.map_comp _ _) h1).trans
      ((heq_whisker_assoc (F.map (adj.unit.app a)) (F.map₂ (G.map₂ α)) (adj.counit.app c)).trans
      ((heq_whiskerLeft_of_heq (F.map (adj.unit.app a)) (adj.counit.naturality f₁)
        (adj.counit.naturality f₂) (heq_of_nat₂ (adj.counit.naturality₂ α))).trans
      ((heq_comp_whiskerLeft (F.map (adj.unit.app a)) (adj.counit.app (F.obj a)) α).symm.trans
      ((heq_whiskerLeft_comp_eq (adj.left_triangle a) α).trans (heq_id_whiskerLeft α)))))

/-- Strict inverse equality `adj.homInverse a c ⋙ adj.homFunctor a c = 𝟭 (a ⟶ G.obj c)`. -/
@[simp] theorem homInverse_comp_homFunctor {B : Type u₁} [Bicategory.{w₁, v₁} B]
    [Bicategory.Strict B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
    {F : StrictPseudofunctor B C} {G : StrictPseudofunctor C B}
    (adj : StrictTwoAdjunction F G) (a : B) (c : C) :
    adj.homInverse a c ⋙ adj.homFunctor a c = 𝟭 (a ⟶ G.obj c) := by
  refine Functor.hext (fun g ↦ ?_) (fun {g₁ g₂} β ↦ ?_)
  · dsimp [homFunctor, homInverse]
    have h1 := congrArg (adj.unit.app a ≫ ·) (G.map_comp (F.map g) (adj.counit.app c))
    have h2 : adj.unit.app a ≫ (G.map (F.map g) ≫ G.map (adj.counit.app c)) =
        (adj.unit.app a ≫ G.map (F.map g)) ≫ G.map (adj.counit.app c) := (Strict.assoc _ _ _).symm
    have h3 := congrArg (· ≫ G.map (adj.counit.app c)) (adj.unit.naturality g).symm
    have h4 : (g ≫ adj.unit.app (G.obj c)) ≫ G.map (adj.counit.app c) =
        g ≫ (adj.unit.app (G.obj c) ≫ G.map (adj.counit.app c)) := Strict.assoc _ _ _
    exact h1.trans (h2.trans (h3.trans (h4.trans
      ((congrArg (g ≫ ·) (adj.right_triangle c)).trans (Strict.comp_id g)))))
  · dsimp [homFunctor, homInverse]
    have h0 := G.map₂_whisker_right (F.map₂ β) (adj.counit.app c)
    have hm1 := G.mapComp_eq_eqToIso (F.map g₁) (adj.counit.app c)
    have hm2 := G.mapComp_eq_eqToIso (F.map g₂) (adj.counit.app c)
    rw [hm1, hm2, eqToIso.hom, eqToIso.inv] at h0
    have h1 := (heq_of_eq h0).trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))
    exact (heq_whiskerLeft_of_heq (adj.unit.app a) (G.map_comp _ _) (G.map_comp _ _) h1).trans
      ((heq_whisker_assoc (adj.unit.app a) (G.map₂ (F.map₂ β))
        (G.map (adj.counit.app c))).symm.trans
      ((heq_whiskerRight_of_heq (G.map (adj.counit.app c)) (adj.unit.naturality g₁).symm
        (adj.unit.naturality g₂).symm (heq_of_nat₂ (adj.unit.naturality₂ β)).symm).trans
      ((heq_whiskerRight_comp β (adj.unit.app (G.obj c)) (G.map (adj.counit.app c))).symm.trans
      ((heq_whiskerRight_comp_eq β (adj.right_triangle c)).trans (heq_whiskerRight_id β)))))

/-- Uniqueness of the counit in a strict `2`-adjunction. -/
theorem ext_of_unit {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] [Bicategory.Strict C]
    {F : StrictPseudofunctor B C} {G : StrictPseudofunctor C B}
    {adj₁ adj₂ : StrictTwoAdjunction F G} (hunit : adj₁.unit = adj₂.unit) : adj₁ = adj₂ := by
  refine ext hunit ?_; ext c
  have hobj : (adj₁.homFunctor (G.obj c) c).obj (adj₁.counit.app c) =
      (adj₂.homFunctor (G.obj c) c).obj (adj₁.counit.app c) := by dsimp [homFunctor]; rw [hunit]
  have heq : (adj₂.homFunctor (G.obj c) c).obj (adj₁.counit.app c) =
      (adj₂.homFunctor (G.obj c) c).obj (adj₂.counit.app c) := by
    change _ = adj₂.unit.app (G.obj c) ≫ G.map (adj₂.counit.app c)
    rw [← hobj]; change adj₁.unit.app (G.obj c) ≫ G.map (adj₁.counit.app c) = _
    rw [adj₁.right_triangle c, adj₂.right_triangle c]
  have hinv := congrArg (adj₂.homInverse (G.obj c) c).obj heq
  exact (congrArg (fun H ↦ H.obj (adj₁.counit.app c))
    (adj₂.homFunctor_comp_homInverse (G.obj c) c)).symm.trans (hinv.trans
    (congrArg (fun H ↦ H.obj (adj₂.counit.app c)) (adj₂.homFunctor_comp_homInverse (G.obj c) c)))
end TriangleAndHomInv

section CompHelpers
private theorem comp_unit_dom {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] (F₁ : StrictPseudofunctor B C)
    (G₁ : StrictPseudofunctor C B) :
    F₁.comp ((StrictPseudofunctor.id C).comp G₁) = F₁.comp G₁ := by rw [StrictPseudofunctor.id_comp]
private theorem comp_unit_cod {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (F₁ : StrictPseudofunctor B C) (G₁ : StrictPseudofunctor C B)
    (F₂ : StrictPseudofunctor C D) (G₂ : StrictPseudofunctor D C) :
    F₁.comp ((F₂.comp G₂).comp G₁) = (F₁.comp F₂).comp (G₂.comp G₁) := by
  rw [StrictPseudofunctor.comp_assoc F₂ G₂ G₁, ← StrictPseudofunctor.comp_assoc F₁ F₂]
private theorem comp_counit_dom {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C] {D : Type u₃} [Bicategory.{w₃, v₃} D]
    (F₁ : StrictPseudofunctor B C) (G₁ : StrictPseudofunctor C B)
    (F₂ : StrictPseudofunctor C D) (G₂ : StrictPseudofunctor D C) :
    (G₂.comp (G₁.comp F₁)).comp F₂ = (G₂.comp G₁).comp (F₁.comp F₂) := by
  rw [StrictPseudofunctor.comp_assoc G₂ (G₁.comp F₁) F₂, StrictPseudofunctor.comp_assoc G₁ F₁ F₂,
    ← StrictPseudofunctor.comp_assoc G₂ G₁]
private theorem comp_counit_cod {C : Type u₂} [Bicategory.{w₂, v₂} C]
    {D : Type u₃} [Bicategory.{w₃, v₃} D] (F₂ : StrictPseudofunctor C D)
    (G₂ : StrictPseudofunctor D C) :
    (G₂.comp (StrictPseudofunctor.id C)).comp F₂ = G₂.comp F₂ := by rw [StrictPseudofunctor.comp_id]
end CompHelpers

section StrictLaws
variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [Bicategory.Strict B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [Bicategory.Strict C]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] [Bicategory.Strict D]

/-- Bundled equivalence of hom-categories `(F.obj a ⟶ c) ≌ (a ⟶ G.obj c)`. -/
@[expose] def homEquivalence {F : StrictPseudofunctor B C} {G : StrictPseudofunctor C B}
    (adj : StrictTwoAdjunction F G) (a : B) (c : C) : (F.obj a ⟶ c) ≌ (a ⟶ G.obj c) where
  functor := adj.homFunctor a c; inverse := adj.homInverse a c
  unitIso := eqToIso (adj.homFunctor_comp_homInverse a c).symm
  counitIso := eqToIso (adj.homInverse_comp_homFunctor a c)
  functor_unitIso_comp f := by
    simp only [eqToIso.hom, eqToHom_app, eqToHom_map, eqToHom_trans, eqToHom_refl]

/-- Forward functor of `adj.homEquivalence a c`. -/
@[simp, grind =] theorem homEquivalence_functor {F : StrictPseudofunctor B C}
    {G : StrictPseudofunctor C B} (adj : StrictTwoAdjunction F G) (a : B) (c : C) :
    (adj.homEquivalence a c).functor = adj.homFunctor a c := rfl
/-- Inverse functor of `adj.homEquivalence a c`. -/
@[simp, grind =] theorem homEquivalence_inverse {F : StrictPseudofunctor B C}
    {G : StrictPseudofunctor C B} (adj : StrictTwoAdjunction F G) (a : B) (c : C) :
    (adj.homEquivalence a c).inverse = adj.homInverse a c := rfl

/-- Isomorphism in `Cat.{w₁, v₁}` between `Cat.of (F.obj a ⟶ c)` and `Cat.of (a ⟶ G.obj c)`. -/
@[expose] def homCatIso {B' : Type u₁} [Bicategory.{w₁, v₁} B'] [Bicategory.Strict B']
    {C' : Type u₂} [Bicategory.{w₁, v₁} C'] [Bicategory.Strict C']
    {F : StrictPseudofunctor B' C'} {G : StrictPseudofunctor C' B'}
    (adj : StrictTwoAdjunction F G) (a : B') (c : C') :
    Cat.of (F.obj a ⟶ c) ≅ Cat.of (a ⟶ G.obj c) where
  hom := (adj.homFunctor a c).toCatHom; inv := (adj.homInverse a c).toCatHom
  hom_inv_id := congrArg Functor.toCatHom (adj.homFunctor_comp_homInverse a c)
  inv_hom_id := congrArg Functor.toCatHom (adj.homInverse_comp_homFunctor a c)

/-- Forward morphism of `adj.homCatIso a c`. -/
@[simp, grind =] theorem homCatIso_hom {B' : Type u₁} [Bicategory.{w₁, v₁} B']
    [Bicategory.Strict B'] {C' : Type u₂} [Bicategory.{w₁, v₁} C'] [Bicategory.Strict C']
    {F : StrictPseudofunctor B' C'} {G : StrictPseudofunctor C' B'}
    (adj : StrictTwoAdjunction F G) (a : B') (c : C') :
    (adj.homCatIso a c).hom = (adj.homFunctor a c).toCatHom := rfl
/-- Inverse morphism of `adj.homCatIso a c`. -/
@[simp, grind =] theorem homCatIso_inv {B' : Type u₁} [Bicategory.{w₁, v₁} B']
    [Bicategory.Strict B'] {C' : Type u₂} [Bicategory.{w₁, v₁} C'] [Bicategory.Strict C']
    {F : StrictPseudofunctor B' C'} {G : StrictPseudofunctor C' B'}
    (adj : StrictTwoAdjunction F G) (a : B') (c : C') :
    (adj.homCatIso a c).inv = (adj.homInverse a c).toCatHom := rfl

/-- Underlying `1`-categorical adjunction `F.toFunctor ⊣ G.toFunctor`. -/
@[expose] def toAdjunction {F : StrictPseudofunctor B C} {G : StrictPseudofunctor C B}
    (adj : StrictTwoAdjunction F G) : F.toFunctor ⊣ G.toFunctor where
  unit := adj.unit.toNatTrans; counit := adj.counit.toNatTrans
  left_triangle_components a := adj.left_triangle a
  right_triangle_components c := adj.right_triangle c

/-- Unit of `adj.toAdjunction`. -/
@[simp, grind =] theorem toAdjunction_unit {F : StrictPseudofunctor B C}
    {G : StrictPseudofunctor C B} (adj : StrictTwoAdjunction F G) :
    adj.toAdjunction.unit = adj.unit.toNatTrans := rfl
/-- Counit of `adj.toAdjunction`. -/
@[simp, grind =] theorem toAdjunction_counit {F : StrictPseudofunctor B C}
    {G : StrictPseudofunctor C B} (adj : StrictTwoAdjunction F G) :
    adj.toAdjunction.counit = adj.counit.toNatTrans := rfl
/-- Action of `adj.toAdjunction.homEquiv` agrees with `adj.homFunctor` on objects. -/
@[simp, grind =] theorem toAdjunction_homEquiv_apply {F : StrictPseudofunctor B C}
    {G : StrictPseudofunctor C B} (adj : StrictTwoAdjunction F G) {a : B} {c : C}
    (f : F.obj a ⟶ c) : adj.toAdjunction.homEquiv a c f = (adj.homFunctor a c).obj f := by
  simp only [homFunctor_obj]; rfl
/-- Inverse action of `adj.toAdjunction.homEquiv` agrees with `adj.homInverse` on objects. -/
@[simp, grind =] theorem toAdjunction_homEquiv_symm_apply {F : StrictPseudofunctor B C}
    {G : StrictPseudofunctor C B} (adj : StrictTwoAdjunction F G) {a : B} {c : C}
    (g : a ⟶ G.obj c) : (adj.toAdjunction.homEquiv a c).symm g = (adj.homInverse a c).obj g := by
  simp only [homInverse_obj]; rfl

/-- Vertical composition of strict `2`-adjunctions. -/
def comp {F₁ : StrictPseudofunctor B C} {G₁ : StrictPseudofunctor C B}
    {F₂ : StrictPseudofunctor C D} {G₂ : StrictPseudofunctor D C}
    (adj₁ : StrictTwoAdjunction F₁ G₁) (adj₂ : StrictTwoAdjunction F₂ G₂) :
    StrictTwoAdjunction (F₁.comp F₂) (G₂.comp G₁) where
  unit := adj₁.unit.vcomp (((adj₂.unit.whiskerRight G₁).whiskerLeft F₁).cast
    (comp_unit_dom F₁ G₁) (comp_unit_cod F₁ G₁ F₂ G₂))
  counit := (((adj₁.counit.whiskerLeft G₂).whiskerRight F₂).cast
    (comp_counit_dom F₁ G₁ F₂ G₂) (comp_counit_cod F₂ G₂)).vcomp adj₂.counit
  left_triangle a := by
    have hu : (((adj₂.unit.whiskerRight G₁).whiskerLeft F₁).cast (comp_unit_dom F₁ G₁)
        (comp_unit_cod F₁ G₁ F₂ G₂)).app a = G₁.map (adj₂.unit.app (F₁.obj a)) :=
      eq_of_heq (StrictNatTrans.cast_app_heq _ _ _ a)
    have hc : (((adj₁.counit.whiskerLeft G₂).whiskerRight F₂).cast (comp_counit_dom F₁ G₁ F₂ G₂)
        (comp_counit_cod F₂ G₂)).app (F₂.obj (F₁.obj a)) =
        F₂.map (adj₁.counit.app (G₂.obj (F₂.obj (F₁.obj a)))) :=
      eq_of_heq (StrictNatTrans.cast_app_heq _ _ _ _)
    rw [StrictNatTrans.vcomp_app, StrictNatTrans.vcomp_app]
    have htri := (adj₁.toAdjunction.comp adj₂.toAdjunction).left_triangle_components a
    simp only [Adjunction.comp_unit_app, Adjunction.comp_counit_app, toAdjunction_unit,
      toAdjunction_counit, StrictNatTrans.toNatTrans_app, Functor.comp_obj,
      Functor.comp_map] at htri
    exact (congrArg₂ (fun x y ↦ (F₁.comp F₂).map (adj₁.unit.app a ≫ x) ≫
      (y ≫ adj₂.counit.app (F₂.obj (F₁.obj a)))) hu hc).trans htri
  right_triangle d := by
    have hu : (((adj₂.unit.whiskerRight G₁).whiskerLeft F₁).cast (comp_unit_dom F₁ G₁)
        (comp_unit_cod F₁ G₁ F₂ G₂)).app (G₁.obj (G₂.obj d)) =
        G₁.map (adj₂.unit.app (F₁.obj (G₁.obj (G₂.obj d)))) :=
      eq_of_heq (StrictNatTrans.cast_app_heq _ _ _ _)
    have hc : (((adj₁.counit.whiskerLeft G₂).whiskerRight F₂).cast (comp_counit_dom F₁ G₁ F₂ G₂)
        (comp_counit_cod F₂ G₂)).app d = F₂.map (adj₁.counit.app (G₂.obj d)) :=
      eq_of_heq (StrictNatTrans.cast_app_heq _ _ _ d)
    rw [StrictNatTrans.vcomp_app, StrictNatTrans.vcomp_app]
    have htri := (adj₁.toAdjunction.comp adj₂.toAdjunction).right_triangle_components d
    simp only [Adjunction.comp_unit_app, Adjunction.comp_counit_app, toAdjunction_unit,
      toAdjunction_counit, StrictNatTrans.toNatTrans_app, Functor.comp_obj,
      Functor.comp_map] at htri
    exact (congrArg₂ (fun x y ↦ (adj₁.unit.app (G₁.obj (G₂.obj d)) ≫ x) ≫
      (G₂.comp G₁).map (y ≫ adj₂.counit.app d)) hu hc).trans htri
end StrictLaws
end StrictTwoAdjunction
end StrictTwoAdjunction

/-! ### 4. Strict 2-Isomorphisms (`StrictTwoIso`) and Conjugation -/

section StrictTwoIso

/-- A strict `2`-isomorphism between strict bicategories `B` and `C` consists of mutually
strict-inverse strict pseudofunctors `hom` and `inv`. -/
structure StrictTwoIso (B : Type u₁) [Bicategory.{w₁, v₁} B] [Bicategory.Strict B]
    (C : Type u₂) [Bicategory.{w₂, v₂} C] [Bicategory.Strict C] where
  /-- Forward strict pseudofunctor `B → C`. -/
  hom : StrictPseudofunctor B C
  /-- Inverse strict pseudofunctor `C → B`. -/
  inv : StrictPseudofunctor C B
  /-- Strict left-inverse identity `hom.comp inv = StrictPseudofunctor.id B`. -/
  hom_inv_id : hom.comp inv = StrictPseudofunctor.id B
  /-- Strict right-inverse identity `inv.comp hom = StrictPseudofunctor.id C`. -/
  inv_hom_id : inv.comp hom = StrictPseudofunctor.id C

section
variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [Bicategory.Strict B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C] [Bicategory.Strict C]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] [Bicategory.Strict D]

namespace StrictTwoIso

/-- Extensionality for `StrictTwoIso`. -/
@[ext] theorem ext {e₁ e₂ : StrictTwoIso B C} (hhom : e₁.hom = e₂.hom) (hinv : e₁.inv = e₂.inv) :
    e₁ = e₂ := by cases e₁; cases e₂; subst hhom hinv; rfl

variable (B) in
/-- Reflexivity strict `2`-isomorphism on `B`. -/
@[expose] def refl : StrictTwoIso B B where
  hom := StrictPseudofunctor.id B; inv := StrictPseudofunctor.id B
  hom_inv_id := StrictPseudofunctor.id_comp _; inv_hom_id := StrictPseudofunctor.id_comp _

/-- Forward strict pseudofunctor of `refl B`. -/
@[simp, grind =] theorem refl_hom : (refl B).hom = StrictPseudofunctor.id B := rfl
/-- Inverse strict pseudofunctor of `refl B`. -/
@[simp, grind =] theorem refl_inv : (refl B).inv = StrictPseudofunctor.id B := rfl

/-- Symmetry (inversion) of a strict `2`-isomorphism. -/
@[expose] def symm (e : StrictTwoIso B C) : StrictTwoIso C B where
  hom := e.inv; inv := e.hom; hom_inv_id := e.inv_hom_id; inv_hom_id := e.hom_inv_id

/-- Forward strict pseudofunctor of `e.symm`. -/
@[simp, grind =] theorem symm_hom (e : StrictTwoIso B C) : e.symm.hom = e.inv := rfl
/-- Inverse strict pseudofunctor of `e.symm`. -/
@[simp, grind =] theorem symm_inv (e : StrictTwoIso B C) : e.symm.inv = e.hom := rfl
/-- Involution `e.symm.symm = e`. -/
@[simp, grind =] theorem symm_symm (e : StrictTwoIso B C) : e.symm.symm = e := rfl

/-- Transitivity (composition) of strict `2`-isomorphisms. -/
@[expose] def trans (e₁ : StrictTwoIso B C) (e₂ : StrictTwoIso C D) : StrictTwoIso B D where
  hom := e₁.hom.comp e₂.hom; inv := e₂.inv.comp e₁.inv
  hom_inv_id := by
    rw [StrictPseudofunctor.comp_assoc, ← StrictPseudofunctor.comp_assoc e₂.hom e₂.inv e₁.inv,
      e₂.hom_inv_id, StrictPseudofunctor.id_comp, e₁.hom_inv_id]
  inv_hom_id := by
    rw [StrictPseudofunctor.comp_assoc, ← StrictPseudofunctor.comp_assoc e₁.inv e₁.hom e₂.hom,
      e₁.inv_hom_id, StrictPseudofunctor.id_comp, e₂.inv_hom_id]

/-- Forward strict pseudofunctor of `e₁.trans e₂`. -/
@[simp, grind =] theorem trans_hom (e₁ : StrictTwoIso B C) (e₂ : StrictTwoIso C D) :
    (e₁.trans e₂).hom = e₁.hom.comp e₂.hom := rfl
/-- Inverse strict pseudofunctor of `e₁.trans e₂`. -/
@[simp, grind =] theorem trans_inv (e₁ : StrictTwoIso B C) (e₂ : StrictTwoIso C D) :
    (e₁.trans e₂).inv = e₂.inv.comp e₁.inv := rfl
/-- Object cancellation `e.inv.obj (e.hom.obj a) = a`. -/
theorem obj_inv_hom (e : StrictTwoIso B C) (a : B) : e.inv.obj (e.hom.obj a) = a :=
  congrArg (fun P ↦ P.obj a) e.hom_inv_id
/-- Object cancellation `e.hom.obj (e.inv.obj c) = c`. -/
theorem obj_hom_inv (e : StrictTwoIso B C) (c : C) : e.hom.obj (e.inv.obj c) = c :=
  congrArg (fun P ↦ P.obj c) e.inv_hom_id
private lemma inv_hom_map_heq (e : StrictTwoIso B C) {a₁ a₂ : B} (f : a₁ ⟶ a₂) :
    HEq (e.inv.map (e.hom.map f)) f := by
  change HEq ((e.hom.comp e.inv).map f) ((StrictPseudofunctor.id B).map f); rw [e.hom_inv_id]
private lemma hom_inv_map_heq (e : StrictTwoIso B C) {c₁ c₂ : C} (g : c₁ ⟶ c₂) :
    HEq (e.hom.map (e.inv.map g)) g := by
  change HEq ((e.inv.comp e.hom).map g) ((StrictPseudofunctor.id C).map g); rw [e.inv_hom_id]

/-- Strict `2`-adjunction induced by `e : StrictTwoIso B C`. -/
def toStrictTwoAdjunction (e : StrictTwoIso B C) : StrictTwoAdjunction e.hom e.inv where
  unit := (StrictNatTrans.id (StrictPseudofunctor.id B)).cast rfl e.hom_inv_id.symm
  counit := (StrictNatTrans.id (StrictPseudofunctor.id C)).cast e.inv_hom_id.symm rfl
  left_triangle a := by
    let u := ((StrictNatTrans.id (StrictPseudofunctor.id B)).cast rfl e.hom_inv_id.symm).app a
    have hFu : HEq (e.hom.map u) (𝟙 (e.hom.obj a)) :=
      (heq_strictMap_of_heq e.hom rfl (obj_inv_hom e a)
        (StrictNatTrans.cast_app_heq _ _ _ a)).trans (heq_of_eq (e.hom.map_id a))
    have hc : HEq (((StrictNatTrans.id (StrictPseudofunctor.id C)).cast e.inv_hom_id.symm rfl).app
        (e.hom.obj a)) (𝟙 (e.hom.obj a)) := StrictNatTrans.cast_app_heq _ _ _ (e.hom.obj a)
    exact eq_of_heq ((heq_oneCell_comp rfl (congrArg e.hom.obj (obj_inv_hom e a)) rfl
      hFu hc).trans (heq_of_eq (Strict.id_comp (𝟙 (e.hom.obj a)))))
  right_triangle c := by
    let v := ((StrictNatTrans.id (StrictPseudofunctor.id C)).cast e.inv_hom_id.symm rfl).app c
    have hu : HEq (((StrictNatTrans.id (StrictPseudofunctor.id B)).cast rfl e.hom_inv_id.symm).app
        (e.inv.obj c)) (𝟙 (e.inv.obj c)) := StrictNatTrans.cast_app_heq _ _ _ (e.inv.obj c)
    have hGc : HEq (e.inv.map v) (𝟙 (e.inv.obj c)) :=
      (heq_strictMap_of_heq e.inv (obj_hom_inv e c) rfl
        (StrictNatTrans.cast_app_heq _ _ _ c)).trans (heq_of_eq (e.inv.map_id c))
    exact eq_of_heq ((heq_oneCell_comp rfl (obj_inv_hom e (e.inv.obj c)) rfl
      hu hGc).trans (heq_of_eq (Strict.id_comp (𝟙 (e.inv.obj c)))))

/-- Unit component of `e.toStrictTwoAdjunction`. -/
@[simp] theorem toStrictTwoAdjunction_unit_app (e : StrictTwoIso B C) (a : B) :
    e.toStrictTwoAdjunction.unit.app a = eqToHom (obj_inv_hom e a).symm :=
  eq_of_heq ((StrictNatTrans.cast_app_heq _ _ _ a).trans
    (eqToHom_heq_id_dom _ _ (obj_inv_hom e a).symm).symm)
/-- Counit component of `e.toStrictTwoAdjunction`. -/
@[simp] theorem toStrictTwoAdjunction_counit_app (e : StrictTwoIso B C) (c : C) :
    e.toStrictTwoAdjunction.counit.app c = eqToHom (obj_hom_inv e c) :=
  eq_of_heq ((StrictNatTrans.cast_app_heq _ _ _ c).trans
    (eqToHom_heq_id_cod _ _ (obj_hom_inv e c)).symm)

/-- Forward hom-category functor `(a ⟶ b) ⥤ (e.hom.obj a ⟶ e.hom.obj b)`. -/
@[expose, simps!] def homFunctor (e : StrictTwoIso B C) (a b : B) :
    (a ⟶ b) ⥤ (e.hom.obj a ⟶ e.hom.obj b) := e.hom.mapFunctor a b

/-- Inverse hom-category functor `(e.hom.obj a ⟶ e.hom.obj b) ⥤ (a ⟶ b)`. -/
@[expose, simps] def homInverse (e : StrictTwoIso B C) (a b : B) :
    (e.hom.obj a ⟶ e.hom.obj b) ⥤ (a ⟶ b) where
  obj g := eqToHom (obj_inv_hom e a).symm ≫ e.inv.map g ≫ eqToHom (obj_inv_hom e b)
  map β := eqToHom (obj_inv_hom e a).symm ◁ e.inv.map₂ β ▷ eqToHom (obj_inv_hom e b)
  map_id g := by simp only [PrelaxFunctor.map₂_id, id_whiskerRight, whiskerLeft_id]
  map_comp β γ := by simp only [PrelaxFunctor.map₂_comp, comp_whiskerRight, whiskerLeft_comp]

/-- Strict inverse law `e.homFunctor a b ⋙ e.homInverse a b = 𝟭 (a ⟶ b)`. -/
@[simp] theorem homFunctor_comp_homInverse (e : StrictTwoIso B C) (a b : B) :
    e.homFunctor a b ⋙ e.homInverse a b = 𝟭 (a ⟶ b) := by
  refine Functor.hext (fun f ↦ ?_) (fun {f₁ f₂} η ↦ ?_)
  · change eqToHom (obj_inv_hom e a).symm ≫ e.inv.map (e.hom.map f) ≫ eqToHom (obj_inv_hom e b) = f
    exact ((conj_eqToHom_iff_heq f (e.inv.map (e.hom.map f))
      (obj_inv_hom e a).symm (obj_inv_hom e b).symm).mpr (inv_hom_map_heq e f).symm).symm
  · dsimp [homFunctor, homInverse, PrelaxFunctor.mapFunctor]
    have h2 : HEq (e.inv.map₂ (e.hom.map₂ η)) η := by
      change HEq ((e.hom.comp e.inv).map₂ η) ((StrictPseudofunctor.id B).map₂ η); rw [e.hom_inv_id]
    exact (heq_eqToHom_whiskerLeft_whiskerRight (obj_inv_hom e a).symm (obj_inv_hom e b)
      (e.inv.map₂ (e.hom.map₂ η))).trans h2

/-- Strict inverse law `e.homInverse a b ⋙ e.homFunctor a b = 𝟭 (e.hom.obj a ⟶ e.hom.obj b)`. -/
@[simp] theorem homInverse_comp_homFunctor (e : StrictTwoIso B C) (a b : B) :
    e.homInverse a b ⋙ e.homFunctor a b = 𝟭 (e.hom.obj a ⟶ e.hom.obj b) := by
  refine Functor.hext (fun g ↦ ?_) (fun {g₁ g₂} β ↦ ?_)
  · change e.hom.map (eqToHom (obj_inv_hom e a).symm ≫ e.inv.map g ≫ eqToHom (obj_inv_hom e b)) = g
    rw [e.hom.map_comp, e.hom.map_comp, e.hom.map_eqToHom, e.hom.map_eqToHom]
    exact ((conj_eqToHom_iff_heq g (e.hom.map (e.inv.map g))
      (congrArg e.hom.obj (obj_inv_hom e a).symm)
      (congrArg e.hom.obj (obj_inv_hom e b).symm)).mpr (hom_inv_map_heq e g).symm).symm
  · dsimp [homFunctor, homInverse, PrelaxFunctor.mapFunctor]
    have hwl := e.hom.map₂_whisker_left (eqToHom (obj_inv_hom e a).symm)
      (e.inv.map₂ β ▷ eqToHom (obj_inv_hom e b))
    have hwr := e.hom.map₂_whisker_right (e.inv.map₂ β) (eqToHom (obj_inv_hom e b))
    rw [e.hom.mapComp_eq_eqToIso, e.hom.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv] at hwl hwr
    have h1 := (heq_of_eq hwl).trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))
    have h2 := (heq_of_eq hwr).trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))
    have h3 := heq_whiskerLeft_of_heq (e.hom.map (eqToHom (obj_inv_hom e a).symm))
      (e.hom.map_comp _ _) (e.hom.map_comp _ _) h2
    have h4 : HEq (e.hom.map (eqToHom (obj_inv_hom e a).symm) ◁
        (e.hom.map₂ (e.inv.map₂ β) ▷ e.hom.map (eqToHom (obj_inv_hom e b))))
        (e.hom.map₂ (e.inv.map₂ β)) := by
      rw [e.hom.map_eqToHom, e.hom.map_eqToHom]
      exact heq_eqToHom_whiskerLeft_whiskerRight _ _ (e.hom.map₂ (e.inv.map₂ β))
    have h5 : HEq (e.hom.map₂ (e.inv.map₂ β)) β := by
      change HEq ((e.inv.comp e.hom).map₂ β) ((StrictPseudofunctor.id C).map₂ β); rw [e.inv_hom_id]
    exact h1.trans (h3.trans (h4.trans h5))

/-- Equivalence of hom-categories `(a ⟶ b) ≌ (e.hom.obj a ⟶ e.hom.obj b)`. -/
@[expose] def homEquivalence (e : StrictTwoIso B C) (a b : B) :
    (a ⟶ b) ≌ (e.hom.obj a ⟶ e.hom.obj b) where
  functor := e.homFunctor a b; inverse := e.homInverse a b
  unitIso := eqToIso (e.homFunctor_comp_homInverse a b).symm
  counitIso := eqToIso (e.homInverse_comp_homFunctor a b)
  functor_unitIso_comp f := by
    simp only [eqToIso.hom, eqToHom_app, eqToHom_map, eqToHom_trans, eqToHom_refl]

/-- Forward functor of `e.homEquivalence a b`. -/
@[simp, grind =] theorem homEquivalence_functor (e : StrictTwoIso B C) (a b : B) :
    (e.homEquivalence a b).functor = e.homFunctor a b := rfl
/-- Inverse functor of `e.homEquivalence a b`. -/
@[simp, grind =] theorem homEquivalence_inverse (e : StrictTwoIso B C) (a b : B) :
    (e.homEquivalence a b).inverse = e.homInverse a b := rfl

/-- Isomorphism in `Cat` between `Cat.of (a ⟶ b)` and `Cat.of (e.hom.obj a ⟶ e.hom.obj b)`. -/
@[expose] def homCatIso {B' : Type u₁} [Bicategory.{w₁, v₁} B'] [Bicategory.Strict B']
    {C' : Type u₂} [Bicategory.{w₁, v₁} C'] [Bicategory.Strict C']
    (e : StrictTwoIso B' C') (a b : B') :
    Cat.of (a ⟶ b) ≅ Cat.of (e.hom.obj a ⟶ e.hom.obj b) where
  hom := (e.homFunctor a b).toCatHom; inv := (e.homInverse a b).toCatHom
  hom_inv_id := congrArg Functor.toCatHom (e.homFunctor_comp_homInverse a b)
  inv_hom_id := congrArg Functor.toCatHom (e.homInverse_comp_homFunctor a b)

/-- Forward morphism of `e.homCatIso a b`. -/
@[simp, grind =] theorem homCatIso_hom {B' : Type u₁} [Bicategory.{w₁, v₁} B']
    [Bicategory.Strict B'] {C' : Type u₂} [Bicategory.{w₁, v₁} C'] [Bicategory.Strict C']
    (e : StrictTwoIso B' C') (a b : B') :
    (e.homCatIso a b).hom = (e.homFunctor a b).toCatHom := rfl
/-- Inverse morphism of `e.homCatIso a b`. -/
@[simp, grind =] theorem homCatIso_inv {B' : Type u₁} [Bicategory.{w₁, v₁} B']
    [Bicategory.Strict B'] {C' : Type u₂} [Bicategory.{w₁, v₁} C'] [Bicategory.Strict C']
    (e : StrictTwoIso B' C') (a b : B') :
    (e.homCatIso a b).inv = (e.homInverse a b).toCatHom := rfl
end StrictTwoIso
end

/-- Identity strict `2`-adjunction on `B`. -/
def StrictTwoAdjunction.id (B : Type u₁) [Bicategory.{w₁, v₁} B] [Bicategory.Strict B] :
    StrictTwoAdjunction (StrictPseudofunctor.id B) (StrictPseudofunctor.id B) :=
  (StrictTwoIso.refl B).toStrictTwoAdjunction

section Conjugation
variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [Bicategory.Strict B]
  {B' : Type u₂} [Bicategory.{w₂, v₂} B'] [Bicategory.Strict B']
  {C : Type u₃} [Bicategory.{w₃, v₃} C] [Bicategory.Strict C]
  {C' : Type u₄} [Bicategory.{w₄, v₄} C'] [Bicategory.Strict C']
namespace StrictTwoAdjunction

/-- Transport (conjugation) of `adj : StrictTwoAdjunction F G` along strict `2`-isomorphisms
`eB : StrictTwoIso B B'` and `eC : StrictTwoIso C C'`. -/
def conjugate {F : StrictPseudofunctor B C} {G : StrictPseudofunctor C B}
    (adj : StrictTwoAdjunction F G) (eB : StrictTwoIso B B') (eC : StrictTwoIso C C') :
    StrictTwoAdjunction (eB.inv.comp (F.comp eC.hom)) (eC.inv.comp (G.comp eB.hom)) := by
  have hR : (eC.inv.comp G).comp eB.symm.inv = eC.inv.comp (G.comp eB.hom) :=
    StrictPseudofunctor.comp_assoc eC.inv G eB.hom
  exact hR ▸ eB.symm.toStrictTwoAdjunction.comp (adj.comp eC.toStrictTwoAdjunction)

/-- Serial commutation law: `eB.hom.comp (eB.inv.comp (F.comp eC.hom)) = F.comp eC.hom`. -/
theorem hom_comp_conjugate_left (eB : StrictTwoIso B B') (eC : StrictTwoIso C C')
    (F : StrictPseudofunctor B C) :
    eB.hom.comp (eB.inv.comp (F.comp eC.hom)) = F.comp eC.hom := by
  rw [← StrictPseudofunctor.comp_assoc, eB.hom_inv_id, StrictPseudofunctor.id_comp]
/-- Serial commutation law: `eC.hom.comp (eC.inv.comp (G.comp eB.hom)) = G.comp eB.hom`. -/
theorem hom_comp_conjugate_right (eB : StrictTwoIso B B') (eC : StrictTwoIso C C')
    (G : StrictPseudofunctor C B) :
    eC.hom.comp (eC.inv.comp (G.comp eB.hom)) = G.comp eB.hom := by
  rw [← StrictPseudofunctor.comp_assoc, eC.hom_inv_id, StrictPseudofunctor.id_comp]
/-- General serial commutation criterion for the left adjoint. -/
theorem eq_conjugate_left_of_comm (eB : StrictTwoIso B B') (eC : StrictTwoIso C C')
    (F : StrictPseudofunctor B C) (F' : StrictPseudofunctor B' C') :
    eB.hom.comp F' = F.comp eC.hom ↔ F' = eB.inv.comp (F.comp eC.hom) :=
  ⟨fun h ↦ by rw [← StrictPseudofunctor.id_comp F', ← eB.inv_hom_id,
      StrictPseudofunctor.comp_assoc, h], fun h ↦ h ▸ hom_comp_conjugate_left eB eC F⟩
/-- General serial commutation criterion for the right adjoint. -/
theorem eq_conjugate_right_of_comm (eB : StrictTwoIso B B') (eC : StrictTwoIso C C')
    (G : StrictPseudofunctor C B) (G' : StrictPseudofunctor C' B') :
    eC.hom.comp G' = G.comp eB.hom ↔ G' = eC.inv.comp (G.comp eB.hom) :=
  ⟨fun h ↦ by rw [← StrictPseudofunctor.id_comp G', ← eC.inv_hom_id,
      StrictPseudofunctor.comp_assoc, h], fun h ↦ h ▸ hom_comp_conjugate_right eB eC G⟩
end StrictTwoAdjunction
end Conjugation
end StrictTwoIso

/-! ### 5. Bifunctoriality via Whiskerings & Interchange (Street's Criterion) -/

section BifunctorWhiskering
open scoped CategoryTheory.Prod
section General
variable {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y]
  {Z : Type u₃} [Category.{v₃} Z]
private lemma heq_prod_comp {a₀ a₁ a₂ b₀ b₁ c₁ b₂ d₂ : Z} (ha₀ : a₀ = b₀) (ha₁ : a₁ = b₁)
    (ha₂ : a₂ = b₂) (hc₁ : b₁ = c₁) (hd₂ : b₂ = d₂) (u : b₀ ⟶ b₁) (v : c₁ ⟶ d₂) :
    HEq ((eqToHom ha₀ ≫ u ≫ eqToHom ha₁.symm) ≫
        (eqToHom (ha₁.trans hc₁) ≫ v ≫ eqToHom (ha₂.trans hd₂).symm))
      (u ≫ eqToHom hc₁ ≫ v ≫ eqToHom hd₂.symm) := by subst ha₀ ha₁ ha₂ hc₁ hd₂; simp
private lemma heq_prod_comp_right {a₀ a₁ a₂ b₀ d₀ b₁ c₁ b₂ : Z} (ha₀ : a₀ = b₀) (ha₁ : a₁ = b₁)
    (ha₂ : a₂ = b₂) (hb₀ : b₀ = d₀) (hc₁ : b₁ = c₁) (u : d₀ ⟶ c₁) (v : b₁ ⟶ b₂) :
    HEq ((eqToHom (ha₀.trans hb₀) ≫ u ≫ eqToHom (ha₁.trans hc₁).symm) ≫
        (eqToHom ha₁ ≫ v ≫ eqToHom ha₂.symm))
      (eqToHom hb₀ ≫ u ≫ eqToHom hc₁.symm ≫ v) := by subst ha₀ ha₁ ha₂ hb₀ hc₁; simp

section WithWhiskering
variable (wL : X → (Y ⥤ Z)) (wR : Y → (X ⥤ Z))
  (obj_eq : ∀ x y, (wL x).obj y = (wR y).obj x)
  (interchange : ∀ {x x' : X} {y y' : Y} (α : x ⟶ x') (γ : y ⟶ y'),
    (wL x).map γ ≫ eqToHom (obj_eq x y') ≫ (wR y').map α ≫ eqToHom (obj_eq x' y').symm =
      eqToHom (obj_eq x y) ≫ (wR y).map α ≫ eqToHom (obj_eq x' y).symm ≫ (wL x').map γ)

/-- Street's `Cat`-enrichment criterion: builds `X × Y ⥤ Z` from left and right partial functors
`wL : X → (Y ⥤ Z)` and `wR : Y → (X ⥤ Z)` agreeing on objects and satisfying interchange. -/
@[expose] def prodFunctorOfWhiskering : X × Y ⥤ Z where
  obj p := (wL p.1).obj p.2
  map {p q} f := (wL p.1).map f.2 ≫ eqToHom (obj_eq p.1 q.2) ≫
    (wR q.2).map f.1 ≫ eqToHom (obj_eq q.1 q.2).symm
  map_id p := by
    rcases p with ⟨x, y⟩; simp only [prod_id, Functor.map_id, Category.id_comp,
      eqToHom_trans, eqToHom_refl]
  map_comp {p q r} f g := by
    rcases p with ⟨x, y⟩; rcases q with ⟨x', y'⟩; rcases r with ⟨x'', y''⟩
    rcases f with ⟨α, γ⟩; rcases g with ⟨α', γ'⟩
    simp only [prod_comp, Functor.map_comp, Category.assoc]
    calc (wL x).map γ ≫ (wL x).map γ' ≫ eqToHom (obj_eq x y'') ≫ (wR y'').map α ≫
          (wR y'').map α' ≫ eqToHom (obj_eq x'' y'').symm
        = (wL x).map γ ≫ ((wL x).map γ' ≫ eqToHom (obj_eq x y'') ≫ (wR y'').map α ≫
            eqToHom (obj_eq x' y'').symm) ≫
          eqToHom (obj_eq x' y'') ≫ (wR y'').map α' ≫ eqToHom (obj_eq x'' y'').symm := by
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      _ = (wL x).map γ ≫ (eqToHom (obj_eq x y') ≫ (wR y').map α ≫
            eqToHom (obj_eq x' y').symm ≫ (wL x').map γ') ≫
          eqToHom (obj_eq x' y'') ≫ (wR y'').map α' ≫ eqToHom (obj_eq x'' y'').symm := by
          rw [interchange α γ']
      _ = _ := by simp only [Category.assoc]

/-- Object map of `prodFunctorOfWhiskering`. -/
@[simp, grind =] theorem prodFunctorOfWhiskering_obj (p : X × Y) :
    (prodFunctorOfWhiskering wL wR obj_eq interchange).obj p = (wL p.1).obj p.2 := rfl
/-- Morphism map of `prodFunctorOfWhiskering`. -/
@[simp, grind =] theorem prodFunctorOfWhiskering_map {p q : X × Y} (f : p ⟶ q) :
    (prodFunctorOfWhiskering wL wR obj_eq interchange).map f =
      (wL p.1).map f.2 ≫ eqToHom (obj_eq p.1 q.2) ≫
        (wR q.2).map f.1 ≫ eqToHom (obj_eq q.1 q.2).symm := rfl
/-- Restricting `prodFunctorOfWhiskering` along `Prod.sectR x Y` recovers `wL x`. -/
@[simp] theorem prodFunctorOfWhiskering_sectR (x : X) :
    Prod.sectR x Y ⋙ prodFunctorOfWhiskering wL wR obj_eq interchange = wL x := by
  refine Functor.hext (fun _ ↦ rfl) fun {y₁ y₂} γ ↦ ?_
  dsimp [prodFunctorOfWhiskering, Prod.sectR]
  simp only [Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl, Category.comp_id]; rfl
/-- Natural isomorphism `Prod.sectL X y ⋙ prodFunctorOfWhiskering ... ≅ wR y`. -/
@[expose] def prodFunctorOfWhiskeringSectLIso (y : Y) :
    Prod.sectL X y ⋙ prodFunctorOfWhiskering wL wR obj_eq interchange ≅ wR y :=
  NatIso.ofComponents (fun x ↦ eqToIso (obj_eq x y)) fun {x x'} α ↦ by
    dsimp [prodFunctorOfWhiskering, Prod.sectL]
    simp only [Functor.map_id, Category.id_comp, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]

/-- Uniqueness for Street's criterion. -/
theorem eq_prodFunctorOfWhiskering_of_whiskering (F : X × Y ⥤ Z)
    (hL : ∀ x, Prod.sectR x Y ⋙ F = wL x)
    (hR : ∀ y {x x' : X} (α : x ⟶ x'), HEq (F.map (α ×ₘ 𝟙 y)) ((wR y).map α)) :
    F = prodFunctorOfWhiskering wL wR obj_eq interchange := by
  refine Functor.hext (fun ⟨x, y⟩ ↦ congrArg (fun G : Y ⥤ Z ↦ G.obj y) (hL x))
    (fun {p q} f ↦ ?_)
  rcases p with ⟨x, y⟩; rcases q with ⟨x', y'⟩; rcases f with ⟨α, γ⟩; dsimp at α γ
  have hx₀ : F.obj (x, y') = (wL x).obj y' := congrArg (fun G : Y ⥤ Z ↦ G.obj y') (hL x)
  have hx₁ : F.obj (x', y') = (wL x').obj y' := congrArg (fun G : Y ⥤ Z ↦ G.obj y') (hL x')
  have h1 : F.map (𝟙 x ×ₘ γ) = eqToHom (congrArg (fun G : Y ⥤ Z ↦ G.obj y) (hL x)) ≫
      (wL x).map γ ≫ eqToHom hx₀.symm := Functor.congr_hom (hL x) γ
  have h2 : F.map (α ×ₘ 𝟙 y') = eqToHom (hx₀.trans (obj_eq x y')) ≫ (wR y').map α ≫
      eqToHom (hx₁.trans (obj_eq x' y')).symm :=
    (conj_eqToHom_iff_heq _ _ (hx₀.trans (obj_eq x y'))
      (hx₁.trans (obj_eq x' y'))).mpr (hR y' α)
  have hfac : (α, γ) = (𝟙 x ×ₘ γ) ≫ (α ×ₘ 𝟙 y') := Prod.fac (α ×ₘ γ)
  rw [hfac, F.map_comp, h1, h2]
  dsimp [prodFunctorOfWhiskering]; simp only [Category.comp_id, Category.id_comp]
  exact heq_prod_comp (congrArg (fun G : Y ⥤ Z ↦ G.obj y) (hL x)) hx₀ hx₁
    (obj_eq x y') (obj_eq x' y') ((wL x).map γ) ((wR y').map α)
end WithWhiskering

/-- Existence and uniqueness of a product functor `X × Y ⥤ Z` realizing `wL` and `wR`. -/
theorem existsUnique_prodFunctor_of_whiskering
    (wL : X → (Y ⥤ Z)) (wR : Y → (X ⥤ Z)) (obj_eq : ∀ x y, (wL x).obj y = (wR y).obj x)
    (interchange : ∀ {x x' : X} {y y' : Y} (α : x ⟶ x') (γ : y ⟶ y'),
      (wL x).map γ ≫ eqToHom (obj_eq x y') ≫ (wR y').map α ≫ eqToHom (obj_eq x' y').symm =
        eqToHom (obj_eq x y) ≫ (wR y).map α ≫ eqToHom (obj_eq x' y).symm ≫ (wL x').map γ) :
    ∃! F : X × Y ⥤ Z, (∀ x, Prod.sectR x Y ⋙ F = wL x) ∧
      (∀ y {x x' : X} (α : x ⟶ x'), HEq (F.map (α ×ₘ 𝟙 y)) ((wR y).map α)) := by
  refine ⟨prodFunctorOfWhiskering wL wR obj_eq interchange,
    ⟨prodFunctorOfWhiskering_sectR wL wR obj_eq interchange, fun y {x x'} α ↦ ?_⟩,
    fun F ⟨hL, hR⟩ ↦ eq_prodFunctorOfWhiskering_of_whiskering wL wR obj_eq interchange F hL hR⟩
  simp only [prodFunctorOfWhiskering_map, Functor.map_id, Category.id_comp]
  exact (conj_eqToHom_iff_heq _ _ (obj_eq x y) (obj_eq x' y)).mp rfl

/-- Street's criterion (`iff` characterization): given `wL`, `wR`, and `obj_eq`, a compatible
product functor `X × Y ⥤ Z` exists if and only if the interchange identity holds. -/
theorem exists_prodFunctor_iff_whiskering (wL : X → (Y ⥤ Z)) (wR : Y → (X ⥤ Z))
    (obj_eq : ∀ x y, (wL x).obj y = (wR y).obj x) :
    (∃ F : X × Y ⥤ Z, (∀ x, Prod.sectR x Y ⋙ F = wL x) ∧
      (∀ y {x x' : X} (α : x ⟶ x'), HEq (F.map (α ×ₘ 𝟙 y)) ((wR y).map α))) ↔
    (∀ {x x' : X} {y y' : Y} (α : x ⟶ x') (γ : y ⟶ y'),
      (wL x).map γ ≫ eqToHom (obj_eq x y') ≫ (wR y').map α ≫ eqToHom (obj_eq x' y').symm =
        eqToHom (obj_eq x y) ≫ (wR y).map α ≫ eqToHom (obj_eq x' y).symm ≫ (wL x').map γ) := by
  constructor
  · rintro ⟨F, hL, hR⟩ x x' y y' α γ
    have hx₀y : F.obj (x, y) = (wL x).obj y := congrArg (fun G : Y ⥤ Z ↦ G.obj y) (hL x)
    have hx₁y : F.obj (x', y) = (wL x').obj y := congrArg (fun G : Y ⥤ Z ↦ G.obj y) (hL x')
    have hx₀y' : F.obj (x, y') = (wL x).obj y' := congrArg (fun G : Y ⥤ Z ↦ G.obj y') (hL x)
    have hx₁y' : F.obj (x', y') = (wL x').obj y' := congrArg (fun G : Y ⥤ Z ↦ G.obj y') (hL x')
    have hL₁ : F.map (𝟙 x ×ₘ γ) = eqToHom hx₀y ≫ (wL x).map γ ≫ eqToHom hx₀y'.symm :=
      Functor.congr_hom (hL x) γ
    have hL₂ : F.map (𝟙 x' ×ₘ γ) = eqToHom hx₁y ≫ (wL x').map γ ≫ eqToHom hx₁y'.symm :=
      Functor.congr_hom (hL x') γ
    have hR₁ := (conj_eqToHom_iff_heq _ _ (hx₀y.trans (obj_eq x y))
      (hx₁y.trans (obj_eq x' y))).mpr (hR y α)
    have hR₂ := (conj_eqToHom_iff_heq _ _ (hx₀y'.trans (obj_eq x y'))
      (hx₁y'.trans (obj_eq x' y'))).mpr (hR y' α)
    have hdiag : F.map (𝟙 x ×ₘ γ) ≫ F.map (α ×ₘ 𝟙 y') = F.map (α ×ₘ 𝟙 y) ≫ F.map (𝟙 x' ×ₘ γ) := by
      rw [← F.map_comp, ← F.map_comp]; simp only [prod_comp, Category.id_comp, Category.comp_id]
    rw [hL₁, hL₂, hR₁, hR₂] at hdiag
    exact eq_of_heq ((heq_prod_comp hx₀y hx₀y' hx₁y' (obj_eq x y') (obj_eq x' y')
      ((wL x).map γ) ((wR y').map α)).symm.trans ((heq_of_eq hdiag).trans
      (heq_prod_comp_right hx₀y hx₁y hx₁y' (obj_eq x y) (obj_eq x' y)
        ((wR y).map α) ((wL x').map γ))))
  · intro hinter
    obtain ⟨F, hF, _⟩ := existsUnique_prodFunctor_of_whiskering wL wR obj_eq hinter; exact ⟨F, hF⟩
end General

section BicategoryComp
variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- Horizontal composition in any bicategory `B` as a bifunctor `(a ⟶ b) × (b ⟶ c) ⥤ (a ⟶ c)`,
matching `prodFunctorOfWhiskering` applied to `precomp c` and `postcomp a`. -/
@[expose] def compBifunctor (a b c : B) : (a ⟶ b) × (b ⟶ c) ⥤ (a ⟶ c) where
  obj p := p.1 ≫ p.2
  map {p q} η := (η.1 ▷ p.2) ≫ (q.1 ◁ η.2)
  map_id p := by
    rcases p with ⟨f, g⟩; simp only [prod_id, id_whiskerRight, whiskerLeft_id, Category.id_comp]
  map_comp η θ := by
    simp only [prod_comp, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [← Category.assoc (_ ◁ η.2), whisker_exchange, Category.assoc]

/-- Object map of `compBifunctor`. -/
@[simp, grind =] theorem compBifunctor_obj (a b c : B) (p : (a ⟶ b) × (b ⟶ c)) :
    (compBifunctor a b c).obj p = p.1 ≫ p.2 := rfl
/-- Morphism map of `compBifunctor`. -/
@[simp, grind =] theorem compBifunctor_map (a b c : B) {p q : (a ⟶ b) × (b ⟶ c)} (η : p ⟶ q) :
    (compBifunctor a b c).map η = (η.1 ▷ p.2) ≫ (q.1 ◁ η.2) := rfl
/-- Alternative expression for `(compBifunctor a b c).map η` via `whisker_exchange`. -/
theorem compBifunctor_map_exchange (a b c : B) {p q : (a ⟶ b) × (b ⟶ c)} (η : p ⟶ q) :
    (compBifunctor a b c).map η = (p.1 ◁ η.2) ≫ (η.1 ▷ q.2) := (whisker_exchange η.1 η.2).symm
/-- Restricting `compBifunctor a b c` to a fixed left `1`-morphism `f` recovers `precomp c f`. -/
@[simp] theorem compBifunctor_sectR {a b : B} (f : a ⟶ b) (c : B) :
    Prod.sectR f (b ⟶ c) ⋙ compBifunctor a b c = precomp c f := by
  refine Functor.hext (fun _ ↦ rfl) fun {g₁ g₂} β ↦ ?_
  dsimp [compBifunctor, Prod.sectR, precomp]; simp only [id_whiskerRight, Category.id_comp]; rfl
/-- Restricting `compBifunctor a b c` to a fixed right `1`-morphism `g` recovers `postcomp a g`. -/
@[simp] theorem compBifunctor_sectL (a : B) {b c : B} (g : b ⟶ c) :
    Prod.sectL (a ⟶ b) g ⋙ compBifunctor a b c = postcomp a g := by
  refine Functor.hext (fun _ ↦ rfl) fun {f₁ f₂} α ↦ ?_
  dsimp [compBifunctor, Prod.sectL, postcomp]; simp only [whiskerLeft_id, Category.comp_id]; rfl
/-- `compBifunctor a b c` coincides strictly with `prodFunctorOfWhiskering` applied to
`precomp c` and `postcomp a`. -/
theorem compBifunctor_eq_prodFunctorOfWhiskering (a b c : B) :
    compBifunctor a b c =
      prodFunctorOfWhiskering (fun f : a ⟶ b ↦ precomp c f) (fun g : b ⟶ c ↦ postcomp a g)
        (fun _ _ ↦ rfl) (fun {x x' y y'} α β ↦ by
          change x ◁ β ≫ eqToHom rfl ≫ α ▷ y' ≫ eqToHom rfl =
            eqToHom rfl ≫ α ▷ y ≫ eqToHom rfl ≫ x' ◁ β
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          exact whisker_exchange α β) := by
  refine eq_prodFunctorOfWhiskering_of_whiskering _ _ _ _ (compBifunctor a b c)
    (fun f ↦ compBifunctor_sectR f c) fun g {f f'} α ↦ ?_
  simp only [compBifunctor_map, whiskerLeft_id, Category.comp_id, postcomp_map]; rfl
end BicategoryComp
end BifunctorWhiskering
end Bicategory

/-! ### 6. Concrete Nontrivial Witnesses -/

namespace LocallyDiscrete
section
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- Promote any ordinary functor `F : C ⥤ D` to a `StrictPseudofunctor` between locally
discrete strict bicategories. -/
@[expose] def strictPseudofunctor (F : C ⥤ D) :
    StrictPseudofunctor (LocallyDiscrete C) (LocallyDiscrete D) :=
  StrictPseudofunctor.mk''
    { obj := fun X ↦ LocallyDiscrete.mk (F.obj X.as)
      map := fun f ↦ (F.map f.as).toLoc
      map₂ := fun η ↦ eqToHom (congrArg (fun m ↦ (F.map m.as).toLoc) (eq_of_hom η))
      map₂_id := fun _ ↦ Subsingleton.elim _ _
      map₂_comp := fun _ _ ↦ Subsingleton.elim _ _
      map_id := fun X ↦ Discrete.ext (F.map_id X.as)
      map_comp := fun f g ↦ Discrete.ext (F.map_comp f.as g.as)
      map₂_whisker_left := fun _ _ _ _ ↦ Subsingleton.elim _ _
      map₂_whisker_right := fun _ _ ↦ Subsingleton.elim _ _ }

/-- Object map of `LocallyDiscrete.strictPseudofunctor F`. -/
@[simp, grind =] theorem strictPseudofunctor_obj (F : C ⥤ D) (X : LocallyDiscrete C) :
    (strictPseudofunctor F).obj X = LocallyDiscrete.mk (F.obj X.as) := rfl
/-- `1`-morphism map of `LocallyDiscrete.strictPseudofunctor F`. -/
@[simp, grind =] theorem strictPseudofunctor_map (F : C ⥤ D) {X Y : LocallyDiscrete C}
    (f : X ⟶ Y) : (strictPseudofunctor F).map f = (F.map f.as).toLoc := rfl
/-- `LocallyDiscrete.strictPseudofunctor` preserves identity functors. -/
@[simp] theorem strictPseudofunctor_id (C : Type u₁) [Category.{v₁} C] :
    strictPseudofunctor (𝟭 C) = StrictPseudofunctor.id (LocallyDiscrete C) := by
  refine StrictPseudofunctor.ext_heq rfl (fun _ ↦ HEq.rfl) fun {X Y} {f g} η ↦ ?_
  obtain rfl := eq_of_hom η; exact heq_of_eq (Subsingleton.elim _ _)
/-- `LocallyDiscrete.strictPseudofunctor` preserves functor composition. -/
@[simp] theorem strictPseudofunctor_comp (F : C ⥤ D) (G : D ⥤ E) :
    strictPseudofunctor (F ⋙ G) = (strictPseudofunctor F).comp (strictPseudofunctor G) := by
  refine StrictPseudofunctor.ext_heq rfl (fun _ ↦ HEq.rfl) fun {X Y} {f g} η ↦ ?_
  obtain rfl := eq_of_hom η; exact heq_of_eq (Subsingleton.elim _ _)

/-- Promote a natural transformation `α : F ⟶ G` between `1`-functors to a strict `2`-natural
transformation between `LocallyDiscrete.strictPseudofunctor F` and `G`. -/
@[expose] def strictNatTrans {F G : C ⥤ D} (α : F ⟶ G) :
    Bicategory.StrictNatTrans (strictPseudofunctor F) (strictPseudofunctor G) where
  app a := (α.app a.as).toLoc
  naturality f := Discrete.ext (α.naturality f.as)
  naturality₂ _ := Subsingleton.elim _ _

/-- Component `1`-morphism of `LocallyDiscrete.strictNatTrans α`. -/
@[simp, grind =] theorem strictNatTrans_app {F G : C ⥤ D} (α : F ⟶ G) (a : LocallyDiscrete C) :
    (strictNatTrans α).app a = (α.app a.as).toLoc := rfl
end
end LocallyDiscrete

namespace Adjunction
section
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Promote any ordinary adjunction `adj : L ⊣ R` to a `StrictTwoAdjunction` between
`LocallyDiscrete.strictPseudofunctor L` and `LocallyDiscrete.strictPseudofunctor R`. -/
@[expose] def toStrictTwoAdjunction {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    Bicategory.StrictTwoAdjunction
      (LocallyDiscrete.strictPseudofunctor L) (LocallyDiscrete.strictPseudofunctor R) where
  unit := { app := fun a ↦ (adj.unit.app a.as).toLoc
            naturality := fun f ↦ Discrete.ext (adj.unit.naturality f.as)
            naturality₂ := fun _ ↦ Subsingleton.elim _ _ }
  counit := { app := fun c ↦ (adj.counit.app c.as).toLoc
              naturality := fun f ↦ Discrete.ext (adj.counit.naturality f.as)
              naturality₂ := fun _ ↦ Subsingleton.elim _ _ }
  left_triangle a := Discrete.ext (adj.left_triangle_components a.as)
  right_triangle c := Discrete.ext (adj.right_triangle_components c.as)

/-- Unit component of `adj.toStrictTwoAdjunction`. -/
@[simp, grind =] theorem toStrictTwoAdjunction_unit_app {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) (a : LocallyDiscrete C) :
    adj.toStrictTwoAdjunction.unit.app a = (adj.unit.app a.as).toLoc := rfl
/-- Counit component of `adj.toStrictTwoAdjunction`. -/
@[simp, grind =] theorem toStrictTwoAdjunction_counit_app {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) (c : LocallyDiscrete D) :
    adj.toStrictTwoAdjunction.counit.app c = (adj.counit.app c.as).toLoc := rfl
end
end Adjunction

namespace Bicategory
section Witnesses

/-- Order-preserving embedding `Fin 2 ⥤ Fin 3` (`0 ↦ 0`, `1 ↦ 1`). -/
@[expose] def finTwoInclFunctor : Fin 2 ⥤ Fin 3 where obj := Fin.castSucc; map h := h

/-- Order-preserving retraction `Fin 3 ⥤ Fin 2` sending `0 ↦ 0` and `1, 2 ↦ 1`. -/
@[expose] def finThreeRetractFunctor : Fin 3 ⥤ Fin 2 where
  obj i := if i = 0 then 0 else 1
  map {a b} hab := homOfLE (by
    apply Fin.le_iff_val_le_val.mpr; have hle : (a : ℕ) ≤ (b : ℕ) := leOfHom hab
    split_ifs <;> simp_all only [Fin.val_zero, Fin.val_one] <;> omega)

/-- Galois-connection adjunction `finTwoInclFunctor ⊣ finThreeRetractFunctor`. -/
@[expose] def finTwoInclAdj : finTwoInclFunctor ⊣ finThreeRetractFunctor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun i j ↦
        { toFun := fun h ↦ homOfLE (by
            have hle : (Fin.castSucc i : ℕ) ≤ (j : ℕ) := leOfHom h
            change (i : ℕ) ≤ (finThreeRetractFunctor.obj j : ℕ); dsimp [finThreeRetractFunctor]
            split_ifs <;> simp_all only [Fin.val_zero, Fin.val_one, Fin.val_castSucc]; omega)
          invFun := fun h ↦ homOfLE (by
            have hle : (i : ℕ) ≤ (finThreeRetractFunctor.obj j : ℕ) := leOfHom h
            dsimp [finThreeRetractFunctor] at hle; change (Fin.castSucc i : ℕ) ≤ (j : ℕ)
            split_ifs at hle <;> simp_all only [Fin.val_zero, Fin.val_castSucc]; omega)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl } }

/-- Nontrivial strict `2`-adjunction on locally discrete preorder bicategories induced by
`finTwoInclFunctor ⊣ finThreeRetractFunctor`. -/
@[expose] def finTwoInclStrictTwoAdj :
    StrictTwoAdjunction (LocallyDiscrete.strictPseudofunctor finTwoInclFunctor)
      (LocallyDiscrete.strictPseudofunctor finThreeRetractFunctor) :=
  finTwoInclAdj.toStrictTwoAdjunction

/-- Nontriviality and separation properties of `finTwoInclStrictTwoAdj`. -/
theorem finTwoInclStrictTwoAdj_witnesses :
    Nontrivial (LocallyDiscrete (Fin 2)) ∧ Nontrivial (LocallyDiscrete (Fin 3)) ∧
      ¬ IsIso (finTwoInclStrictTwoAdj.counit.app ⟨2⟩).as ∧
      IsEmpty (LocallyDiscrete.mk (finTwoInclFunctor.obj 1) ⟶ LocallyDiscrete.mk (0 : Fin 3)) ∧
      Nonempty ((finTwoInclStrictTwoAdj.homEquivalence ⟨0⟩ ⟨2⟩).functor.obj
        ⟨homOfLE (by decide : finTwoInclFunctor.obj 0 ≤ 2)⟩ =
        ⟨homOfLE (by decide : 0 ≤ finThreeRetractFunctor.obj 2)⟩) := by
  refine ⟨⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ by cases h⟩⟩, ⟨⟨⟨0⟩, ⟨2⟩, fun h ↦ by cases h⟩⟩, ?_, ?_, ?_⟩
  · rintro ⟨g, _, _⟩; exact (by decide : ¬ ((2 : Fin 3) ≤ 1)) (leOfHom g)
  · exact ⟨fun h ↦ (by decide : ¬ ((1 : Fin 3) ≤ 0)) (leOfHom h.as)⟩
  · exact ⟨Discrete.ext rfl⟩

/-- One-object groupoid `Cat.of (SingleObj (Multiplicative (ZMod 2)))`. -/
@[expose] def zmodTwoCatObj : Cat.{0, 0} := Cat.of (SingleObj (Multiplicative (ZMod 2)))

/-- Full one-object strict sub-`2`-category of `Cat.{0, 0}` on `zmodTwoCatObj`. -/
abbrev zmodTwoInducedBicat : Type := InducedBicategory Cat.{0, 0} (fun _ : PUnit ↦ zmodTwoCatObj)

/-- Unique object of `zmodTwoInducedBicat`. -/
@[expose] def zmodTwoUnitObj : zmodTwoInducedBicat := PUnit.unit

/-- Any natural transformation between endofunctors of `SingleObj (Multiplicative (ZMod 2))` forces
the two endofunctors to be equal. -/
theorem singleObj_zmodTwo_eq_of_natTrans
    {F G : SingleObj (Multiplicative (ZMod 2)) ⥤ SingleObj (Multiplicative (ZMod 2))}
    (η : F ⟶ G) : F = G := by
  refine Functor.ext (fun ⟨⟩ ↦ rfl) fun {x y} m ↦ ?_
  have hnat := η.naturality m
  change F.map m ≫ η.app (SingleObj.star _) = η.app (SingleObj.star _) ≫ G.map m at hnat
  have hmul : Multiplicative.toAdd (η.app (SingleObj.star _)) + Multiplicative.toAdd (F.map m) =
      Multiplicative.toAdd (G.map m) + Multiplicative.toAdd (η.app (SingleObj.star _)) :=
    congrArg Multiplicative.toAdd hnat
  have hfg : Multiplicative.toAdd (F.map m) = Multiplicative.toAdd (G.map m) := by
    rw [add_comm] at hmul; exact add_right_cancel hmul
  simpa using congrArg Multiplicative.ofAdd hfg

/-- Inclusion `zmodTwoInducedBicat → Cat.{0, 0}` as a strict pseudofunctor. -/
@[expose] def zmodTwoForgetStrictPseudofunctor :
    StrictPseudofunctor zmodTwoInducedBicat Cat.{0, 0} := InducedBicategory.forget

/-- Strict pseudofunctor `zmodTwoInducedBicat → Cat.{0, 0}` agreeing with
`zmodTwoForgetStrictPseudofunctor` on `0`-cells and `1`-cells while collapsing `2`-cells. -/
@[expose] def zmodTwoCollapseStrictPseudofunctor :
    StrictPseudofunctor zmodTwoInducedBicat Cat.{0, 0} :=
  StrictPseudofunctor.mk''
    { obj := fun _ ↦ zmodTwoCatObj, map := fun f ↦ f.hom,
      map₂ := fun {a b} {f g} η ↦
        eqToHom (Cat.ext (singleObj_zmodTwo_eq_of_natTrans η.hom.toNatTrans)),
      map₂_id := fun _ ↦ by simp only [eqToHom_refl],
      map₂_comp := fun _ _ ↦ by simp only [eqToHom_trans],
      map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl,
      map₂_whisker_left := fun f g g' η ↦ by
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id, whiskerLeft_eqToHom],
      map₂_whisker_right := fun η g ↦ by
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id, eqToHom_whiskerRight] }

/-- Object map of `zmodTwoCollapseStrictPseudofunctor`. -/
@[simp, grind =] theorem zmodTwoCollapseStrictPseudofunctor_obj (x : zmodTwoInducedBicat) :
    zmodTwoCollapseStrictPseudofunctor.obj x = zmodTwoCatObj := rfl
/-- `1`-morphism map of `zmodTwoCollapseStrictPseudofunctor`. -/
@[simp, grind =] theorem zmodTwoCollapseStrictPseudofunctor_map {x y : zmodTwoInducedBicat}
    (f : x ⟶ y) : zmodTwoCollapseStrictPseudofunctor.map f = f.hom := rfl

/-- Non-identity `2`-endomorphism of `𝟙 zmodTwoUnitObj` given by `1 : ZMod 2`. -/
@[expose] def zmodTwoNontrivialTwoCell : (𝟙 zmodTwoUnitObj) ⟶ 𝟙 zmodTwoUnitObj :=
  InducedBicategory.mkHom₂ (Cat.Hom₂.ofNatTrans
    { app := fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)
      naturality := fun {x y} m ↦ by
        change (m : Multiplicative (ZMod 2)) ≫ Multiplicative.ofAdd (1 : ZMod 2) =
          Multiplicative.ofAdd (1 : ZMod 2) ≫ m
        exact congrArg Multiplicative.ofAdd (add_comm _ _) })

/-- Identity `1`-categorical natural transformation between the underlying `1`-functors of
`zmodTwoForgetStrictPseudofunctor` and `zmodTwoCollapseStrictPseudofunctor`. -/
@[expose] def zmodTwoIdNatTrans :
    zmodTwoForgetStrictPseudofunctor.toFunctor ⟶ zmodTwoCollapseStrictPseudofunctor.toFunctor where
  app _ := 𝟙 zmodTwoCatObj
  naturality {_ _} f := by
    change zmodTwoForgetStrictPseudofunctor.map f ≫ 𝟙 zmodTwoCatObj =
      𝟙 zmodTwoCatObj ≫ zmodTwoCollapseStrictPseudofunctor.map f
    simp only [zmodTwoForgetStrictPseudofunctor, InducedBicategory.forget_map,
      zmodTwoCollapseStrictPseudofunctor_map]
    exact (Strict.comp_id f.hom).trans (Strict.id_comp f.hom).symm

/-- Component of `zmodTwoIdNatTrans`. -/
@[simp, grind =] theorem zmodTwoIdNatTrans_app (x : zmodTwoInducedBicat) :
    zmodTwoIdNatTrans.app x = 𝟙 zmodTwoCatObj := rfl

/-- No strict `2`-natural transformation `σ : StrictNatTrans zmodTwoForgetStrictPseudofunctor
zmodTwoCollapseStrictPseudofunctor` has `σ.toNatTrans = zmodTwoIdNatTrans`. -/
theorem not_exists_strictNatTrans_toNatTrans_eq_zmodTwoIdNatTrans :
    ¬ ∃ σ : StrictNatTrans zmodTwoForgetStrictPseudofunctor zmodTwoCollapseStrictPseudofunctor,
      σ.toNatTrans = zmodTwoIdNatTrans := by
  rintro ⟨σ, hσ⟩
  have happ : σ.app zmodTwoUnitObj = 𝟙 zmodTwoCatObj :=
    congrArg (fun α ↦ α.app zmodTwoUnitObj) hσ
  have happF : (σ.app zmodTwoUnitObj).toFunctor = 𝟭 zmodTwoCatObj := congrArg Cat.Hom.toFunctor happ
  let f0 : zmodTwoCatObj ⟶ zmodTwoCatObj := σ.app zmodTwoUnitObj
  let η0 : (𝟙 zmodTwoCatObj : zmodTwoCatObj ⟶ zmodTwoCatObj) ⟶ 𝟙 zmodTwoCatObj :=
    zmodTwoNontrivialTwoCell.hom
  let θ0 : (𝟙 zmodTwoCatObj : zmodTwoCatObj ⟶ zmodTwoCatObj) ⟶ 𝟙 zmodTwoCatObj :=
    zmodTwoCollapseStrictPseudofunctor.map₂ zmodTwoNontrivialTwoCell
  have hθ0 : θ0 = 𝟙 (𝟙 zmodTwoCatObj) := by dsimp [θ0, zmodTwoCollapseStrictPseudofunctor]; simp
  have hnat_eq : 𝟙 zmodTwoCatObj ≫ f0 = f0 ≫ 𝟙 zmodTwoCatObj := σ.naturality (𝟙 zmodTwoUnitObj)
  have hnat2 : η0 ▷ f0 ≫ eqToHom hnat_eq = eqToHom hnat_eq ≫ f0 ◁ θ0 :=
    σ.naturality₂ zmodTwoNontrivialTwoCell
  have hnat2' : η0 ▷ f0 = 𝟙 (𝟙 zmodTwoCatObj ≫ f0) := by
    simpa only [hθ0, whiskerLeft_id, eqToHom_refl, Category.comp_id, Category.id_comp] using hnat2
  have hcomp := congrArg (fun m ↦ Multiplicative.toAdd
    (m.toNatTrans.app (SingleObj.star (Multiplicative (ZMod 2))))) hnat2'
  have hLHS : Multiplicative.toAdd
      ((η0 ▷ f0).toNatTrans.app (SingleObj.star (Multiplicative (ZMod 2)))) = 1 := by
    change Multiplicative.toAdd (f0.toFunctor.map (Multiplicative.ofAdd (1 : ZMod 2))) = 1
    rw [happF]; rfl
  have hRHS : Multiplicative.toAdd ((𝟙 (𝟙 zmodTwoCatObj ≫ f0) :
      (𝟙 zmodTwoCatObj ≫ f0) ⟶ (𝟙 zmodTwoCatObj ≫ f0)).toNatTrans.app
      (SingleObj.star (Multiplicative (ZMod 2)))) = 0 := rfl
  rw [hLHS, hRHS] at hcomp; exact (by decide : (1 : ZMod 2) ≠ 0) hcomp

/-- `StrictNatTrans.toNatTrans` is not surjective on `1`-natural transformations from
`zmodTwoForgetStrictPseudofunctor` to `zmodTwoCollapseStrictPseudofunctor`. -/
theorem not_surjective_toNatTrans_zmodTwo :
    ¬ Function.Surjective
      (StrictNatTrans.toNatTrans (F := zmodTwoForgetStrictPseudofunctor)
        (G := zmodTwoCollapseStrictPseudofunctor)) :=
  fun hsurj ↦ not_exists_strictNatTrans_toNatTrans_eq_zmodTwoIdNatTrans (hsurj zmodTwoIdNatTrans)
end Witnesses
end Bicategory
end CategoryTheory
