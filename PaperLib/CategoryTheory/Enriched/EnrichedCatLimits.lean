module

public import Mathlib.CategoryTheory.Enriched.HomCongr
public import Mathlib.CategoryTheory.Limits.Shapes.StrictInitial
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.MorphismProperty.Retract
public import TauCeti.CategoryTheory.Enriched.EnrichedCat

import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# Morphism Properties, Limits, and Colimits of Enriched Categories

Building on `TauCeti.CategoryTheory.Enriched.EnrichedCat`, this module develops the object functor
on `CategoryTheory.EnrichedCat`, naturality of enriched hom-object maps along underlying
isomorphisms, local (`isLocallyIn`) and object-map (`surjectiveOnObj`, `bijectiveOnObj`,
`injectiveOnObj`) morphism properties, and explicit initial, coproduct, terminal, chaotic, binary
product, and pullback $\mathcal{V}$-categories together with finite limits.

## Main declarations
- `CategoryTheory.EnrichedCat.ob`, `CategoryTheory.EnrichedCat.hom_ext`,
  `CategoryTheory.EnrichedFunctor.eHomNatTrans`, `CategoryTheory.EnrichedFunctor.eHomIsoOfIso`,
  `CategoryTheory.EnrichedFunctor.arrowIsoOfIso`,
  `CategoryTheory.EnrichedFunctor.map_mem_iff_of_iso`
- `CategoryTheory.EnrichedCat.isLocallyIn`, `CategoryTheory.EnrichedCat.surjectiveOnObj`,
  `CategoryTheory.EnrichedCat.bijectiveOnObj`, `CategoryTheory.EnrichedCat.injectiveOnObj`
- `CategoryTheory.EnrichedCat.initialVCat`, `CategoryTheory.EnrichedCat.coprodVCat`,
  `CategoryTheory.EnrichedCat.terminalVCat`, `CategoryTheory.EnrichedCat.chaoticIntObj`,
  `CategoryTheory.EnrichedCat.prodVCat`, `CategoryTheory.EnrichedCat.pullbackVCat`,
  `CategoryTheory.EnrichedCat.instHasFiniteLimits`,
  `CategoryTheory.EnrichedCat.instIsStableUnderBaseChangeIsLocallyIn`
-/

@[expose] public section
open CategoryTheory MonoidalCategory Opposite Limits
universe w v u u₁

namespace CategoryTheory.EnrichedCat
section CategorySimps
variable {V : Type v} [Category.{w} V] [MonoidalCategory V] {A B C : EnrichedCat.{w, v, u} V}
/-- Object action of the identity morphism in `EnrichedCat V`. -/
@[grind =] lemma id_obj (x : A) : (𝟙 A : A ⟶ A).obj x = x := rfl

/-- Hom-object action of the identity morphism in `EnrichedCat V`. -/
@[grind =] lemma id_map (x y : A) : (𝟙 A : A ⟶ A).map x y = 𝟙 (x ⟶[V] y) := rfl

/-- Object action of composition in `EnrichedCat V`. -/
@[grind =] lemma comp_obj (f : A ⟶ B) (g : B ⟶ C) (x : A) : (f ≫ g).obj x = g.obj (f.obj x) := rfl

/-- Hom-object action of composition in `EnrichedCat V`. -/
@[grind =, reassoc] lemma comp_map (f : A ⟶ B) (g : B ⟶ C) (x y : A) :
    (f ≫ g).map x y = f.map x y ≫ g.map (f.obj x) (f.obj y) := rfl

/-- Two morphisms in `EnrichedCat` are equal when they agree on objects and hom-object maps. -/
lemma hom_ext {f g : A ⟶ B} (h_obj : ∀ x : A, f.obj x = g.obj x)
    (h_map : ∀ x y : A,
      f.map x y ≫ eqToHom (congrArg₂ (· ⟶[V] ·) (h_obj x) (h_obj y)) = g.map x y) : f = g :=
  EnrichedFunctor.ext V h_obj h_map
end CategorySimps

/-- The underlying object functor `ob : EnrichedCat V ⥤ Type u` sending `A` to its object type. -/
@[simps] def ob (V : Type v) [Category.{w} V] [MonoidalCategory V] :
    EnrichedCat.{w, v, u} V ⥤ Type u := { obj A := A, map f := ↾f.obj }
end CategoryTheory.EnrichedCat

namespace CategoryTheory.EnrichedFunctor
variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {C : Type u} [EnrichedCategory V C] {D : Type u₁} [EnrichedCategory V D]

/-- Naturality of `F.map` with respect to `eHomWhiskerLeft` in `ForgetEnrichment V C`. -/
@[reassoc] lemma eHomWhiskerLeft_map (F : EnrichedFunctor V C D) (X : ForgetEnrichment V C)
    {Y Y' : ForgetEnrichment V C} (g : Y ⟶ Y') :
    eHomWhiskerLeft V X g ≫ F.map (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y') =
      F.map (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y) ≫
        eHomWhiskerLeft V (F.forget.obj X) (F.forget.map g) := by
  let x := ForgetEnrichment.to V X; let y := ForgetEnrichment.to V Y
  let y' := ForgetEnrichment.to V Y'; let gf := ForgetEnrichment.homTo V g
  change ((ρ_ (x ⟶[V] y)).inv ≫ (x ⟶[V] y) ◁ gf ≫ eComp V x y y') ≫ F.map x y' =
    F.map x y ≫ (ρ_ (F.obj x ⟶[V] F.obj y)).inv ≫
      (F.obj x ⟶[V] F.obj y) ◁ (gf ≫ F.map y y') ≫ eComp V (F.obj x) (F.obj y) (F.obj y')
  rw [Category.assoc, Category.assoc, F.map_comp, MonoidalCategory.rightUnitor_inv_naturality_assoc,
    ← tensorHom_def_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- Naturality of `F.map` with respect to `eHomWhiskerRight` in `ForgetEnrichment V C`. -/
@[reassoc] lemma eHomWhiskerRight_map (F : EnrichedFunctor V C D) {X X' : ForgetEnrichment V C}
    (f : X ⟶ X') (Y : ForgetEnrichment V C) :
    eHomWhiskerRight V f Y ≫ F.map (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y) =
      F.map (ForgetEnrichment.to V X') (ForgetEnrichment.to V Y) ≫
        eHomWhiskerRight V (F.forget.map f) (F.forget.obj Y) := by
  let x := ForgetEnrichment.to V X; let x' := ForgetEnrichment.to V X'
  let y := ForgetEnrichment.to V Y; let ff := ForgetEnrichment.homTo V f
  change ((λ_ (x' ⟶[V] y)).inv ≫ (ff ▷ (x' ⟶[V] y)) ≫ eComp V x x' y) ≫ F.map x y =
    F.map x' y ≫ (λ_ (F.obj x' ⟶[V] F.obj y)).inv ≫
      ((ff ≫ F.map x x') ▷ (F.obj x' ⟶[V] F.obj y)) ≫ eComp V (F.obj x) (F.obj x') (F.obj y)
  rw [Category.assoc, Category.assoc, F.map_comp, MonoidalCategory.leftUnitor_inv_naturality_assoc,
    ← tensorHom_def'_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- The natural transformation between enriched hom bifunctors induced by a `V`-functor `F`. -/
@[simps] def eHomNatTrans (F : EnrichedFunctor V C D) :
    eHomFunctor V (ForgetEnrichment V C) ⟶ F.forget.op ⋙ eHomFunctor V (ForgetEnrichment V D) ⋙
      (Functor.whiskeringLeft (ForgetEnrichment V C) (ForgetEnrichment V D) V).obj F.forget where
  app X := { app Y := F.map (ForgetEnrichment.to V X.unop) (ForgetEnrichment.to V Y)
             naturality _ _ g := F.eHomWhiskerLeft_map X.unop g }
  naturality _ _ f := by ext Y; exact F.eHomWhiskerRight_map f.unop Y

/-- Hom-object isomorphism `(X ⟶[V] Y) ≅ (X' ⟶[V] Y')` from isomorphisms in `ForgetEnrichment`. -/
@[simps!] def eHomIsoOfIso {X X' Y Y' : ForgetEnrichment V C} (eX : X ≅ X') (eY : Y ≅ Y') :
    (X ⟶[V] Y) ≅ (X' ⟶[V] Y') := Iso.eHomCongr V eX eY

/-- Isomorphism `F.map X Y ≅ F.map X' Y'` in `Arrow V` from `X ≅ X'` and `Y ≅ Y'`. -/
def arrowIsoOfIso (F : EnrichedFunctor V C D) {X X' Y Y' : ForgetEnrichment V C}
    (eX : X ≅ X') (eY : Y ≅ Y') :
    Arrow.mk (F.map (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y)) ≅
      Arrow.mk (F.map (ForgetEnrichment.to V X') (ForgetEnrichment.to V Y')) :=
  Arrow.isoMk (eHomIsoOfIso eX eY) (eHomIsoOfIso (F.forget.mapIso eX) (F.forget.mapIso eY))
    (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((F.eHomNatTrans.app (op X')).naturality eY.hom))).trans
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (NatTrans.congr_app (F.eHomNatTrans.naturality eX.inv.op) Y))).trans
        (Category.assoc _ _ _)))

/-- Membership of `F.map X Y` in `P` (`[P.RespectsIso]`) respects isomorphisms in `C`. -/
theorem map_mem_iff_of_iso (F : EnrichedFunctor V C D) (P : MorphismProperty V) [P.RespectsIso]
    {X X' Y Y' : ForgetEnrichment V C} (eX : X ≅ X') (eY : Y ≅ Y') :
    P (F.map (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y)) ↔
      P (F.map (ForgetEnrichment.to V X') (ForgetEnrichment.to V Y')) :=
  P.arrow_mk_iso_iff (F.arrowIsoOfIso eX eY)
end CategoryTheory.EnrichedFunctor

namespace CategoryTheory.EnrichedCat
section EqToHomHelpers
variable {V : Type v} [Category.{w} V]
private lemma retract_left_comp_eq_id {W Z : V} {u : W ⟶ Z}
    (e₁ : Z = W) (e₂ : W = Z) (hu : u = 𝟙 W ≫ eqToHom e₂) : u ≫ eqToHom e₁ = 𝟙 W := by
  subst e₁; simpa using hu

private lemma retract_comp_eq_id {W X Y Z₁ Z₂ : V} {u : W ⟶ X} {v : X ⟶ Z₂} {v' : Y ⟶ Z₁}
    (e₁ : X = Y) (e₂ : Z₁ = W) (e₃ : Z₂ = Z₁) (e₄ : W = Z₂)
    (hv : eqToHom e₁ ≫ v' = v ≫ eqToHom e₃) (huv : u ≫ v = 𝟙 W ≫ eqToHom e₄) :
    (u ≫ eqToHom e₁) ≫ (v' ≫ eqToHom e₂) = 𝟙 W := by
  subst e₁ e₂ e₃; simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hv huv ⊢
  rw [hv, huv]

private lemma hom_ext_proj {W X₁ X₂ Y Z : V} {m : W ⟶ X₁} {π₁ : X₁ ⟶ Y} {π₂ : X₂ ⟶ Z} {u : W ⟶ X₂}
    (eX : X₁ = X₂) (eY : Y = Z) (hπ : eqToHom eX ≫ π₂ = π₁ ≫ eqToHom eY)
    (hm : m ≫ π₁ = (u ≫ π₂) ≫ eqToHom eY.symm) : (m ≫ eqToHom eX) ≫ π₂ = u ≫ π₂ := by
  subst eX eY; simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hπ hm ⊢
  rw [← hm, hπ]
end EqToHomHelpers

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]

/-- Congruence lemma for the action of a `V`-functor on objects. -/
lemma congr_obj {A : Type u} [EnrichedCategory V A] {B : Type u₁} [EnrichedCategory V B]
    {f g : EnrichedFunctor V A B} (h : f = g) (x : A) : f.obj x = g.obj x := congrArg (·.obj x) h

/-- Congruence lemma for the action of a `V`-functor on hom-objects. -/
lemma congr_map {A : Type u} [EnrichedCategory V A] {B : Type u₁} [EnrichedCategory V B]
    {f g : EnrichedFunctor V A B} (h : f = g) (x y : A) : f.map x y = g.map x y ≫
      eqToHom (congrArg₂ (· ⟶[V] ·) (congr_obj h.symm x) (congr_obj h.symm y)) := by subst h; simp

/-- Naturality of `eqToHom` with respect to the action of a `V`-functor on hom-objects. -/
@[reassoc] lemma eqToHom_map {A : Type u} [EnrichedCategory V A] {B : Type u₁}
    [EnrichedCategory V B] (f : EnrichedFunctor V A B) {x x' y y' : A} (hx : x = x') (hy : y = y') :
    eqToHom (congrArg₂ (· ⟶[V] ·) hx hy) ≫ f.map x' y' =
      f.map x y ≫ eqToHom (congrArg₂ (· ⟶[V] ·) (congrArg f.obj hx) (congrArg f.obj hy)) := by
  subst hx hy; simp

local macro "VCat" : term =>
  `(EnrichedCat.{$(Lean.mkIdent `w), $(Lean.mkIdent `v), $(Lean.mkIdent `u)} $(Lean.mkIdent `V))
local macro "PropVCat" : term => `(MorphismProperty VCat)

/-- A `V`-functor `f : A ⟶ B` is locally in `S` if `S (f.map x y)` holds for all `x, y : A`. -/
def isLocallyIn (S : MorphismProperty V) : PropVCat := fun A _ f ↦ ∀ x y : A, S (f.map x y)

/-- Unfolding equation for `isLocallyIn S`. -/
lemma isLocallyIn_def (S : MorphismProperty V) :
    (isLocallyIn S : PropVCat) = (fun A _ f ↦ ∀ x y : A, S (f.map x y) : PropVCat) := rfl

/-- Characterization of `isLocallyIn S f` via hom-object morphisms `f.map x y`. -/
@[grind =] lemma isLocallyIn_iff {S : MorphismProperty V} {A B : VCat} (f : A ⟶ B) :
    isLocallyIn S f ↔ ∀ x y : A, S (f.map x y) := Iff.rfl

/-- `isLocallyIn` is monotone with respect to inclusion of morphism properties on `V`. -/
theorem isLocallyIn_monotone : Monotone (isLocallyIn (V := V) : _ → PropVCat) :=
  fun _ _ h _ _ _ hf x y ↦ h _ (hf x y)

/-- `isLocallyIn` preserves binary intersections of morphism properties. -/
@[simp, grind =] theorem isLocallyIn_inf (S T : MorphismProperty V) :
    (isLocallyIn (S ⊓ T) : PropVCat) = isLocallyIn S ⊓ isLocallyIn T := by
  ext _ _ f
  exact ⟨fun h ↦ ⟨fun x y ↦ (h x y).1, fun x y ↦ (h x y).2⟩, fun h x y ↦ ⟨h.1 x y, h.2 x y⟩⟩

/-- `isLocallyIn` maps `⊤` to `⊤`. -/
@[simp, grind =] theorem isLocallyIn_top :
    (isLocallyIn (⊤ : MorphismProperty V) : PropVCat) = ⊤ := by ext; simp [isLocallyIn_iff]

/-- `isLocallyIn S` contains identity `V`-functors when `S` contains identities. -/
instance instContainsIdentitiesIsLocallyIn (S : MorphismProperty V) [S.ContainsIdentities] :
    (isLocallyIn S : PropVCat).ContainsIdentities := ⟨fun _ x y ↦ S.id_mem (x ⟶[V] y)⟩

/-- `isLocallyIn S` is closed under composition when `S` is closed under composition. -/
instance instIsStableUnderCompositionIsLocallyIn (S : MorphismProperty V)
    [S.IsStableUnderComposition] : (isLocallyIn S : PropVCat).IsStableUnderComposition :=
  ⟨fun f _ hf hg x y ↦ S.comp_mem _ _ (hf x y) (hg (f.obj x) (f.obj y))⟩

/-- `isLocallyIn S` is multiplicative when `S` is multiplicative. -/
instance instIsMultiplicativeIsLocallyIn (S : MorphismProperty V) [S.IsMultiplicative] :
    (isLocallyIn S : PropVCat).IsMultiplicative where

/-- Right cancellation for `isLocallyIn S` with respect to `isLocallyIn S'`. -/
instance instHasOfPostcompPropertyIsLocallyIn (S S' : MorphismProperty V)
    [S.HasOfPostcompProperty S'] : (isLocallyIn S : PropVCat).HasOfPostcompProperty (isLocallyIn S')
    := ⟨fun f _ hg hfg x y ↦ S.of_postcomp _ _ (hg (f.obj x) (f.obj y)) (hfg x y)⟩

/-- Left cancellation for `isLocallyIn S` along surjective-on-objects maps in `isLocallyIn S'`. -/
theorem isLocallyIn_of_precomp_of_surjective {S S' : MorphismProperty V} [S.HasOfPrecompProperty S']
    {A B C : VCat} (f : A ⟶ B) (g : B ⟶ C) (hsurj : Function.Surjective f.obj)
    (hf : isLocallyIn S' f) (hfg : isLocallyIn S (f ≫ g)) : isLocallyIn S g := fun b₁ b₂ ↦
  let ⟨x, hx⟩ := hsurj b₁; let ⟨y, hy⟩ := hsurj b₂
  hx ▸ hy ▸ S.of_precomp (f.map x y) (g.map (f.obj x) (f.obj y)) (hf x y) (hfg x y)

/-- A retract `RetractArrow f g` in `EnrichedCat V` induces hom-object retracts in `Arrow V`. -/
def retractArrowMap {A B C D : VCat} {f : A ⟶ B} {g : C ⟶ D} (h : RetractArrow f g) (x y : A) :
    RetractArrow (f.map x y) (g.map (h.i.left.obj x) (h.i.left.obj y)) where
  i := { left := h.i.left.map x y
         right := h.i.right.map (f.obj x) (f.obj y) ≫ eqToHom
           (congrArg₂ (· ⟶[V] ·) (congr_obj h.i_w.symm x) (congr_obj h.i_w.symm y))
         w := (congr_map h.i_w x y).trans (Category.assoc _ _ _) }
  r := { left := h.r.left.map (h.i.left.obj x) (h.i.left.obj y) ≫
           eqToHom (congrArg₂ (· ⟶[V] ·) (congr_obj h.retract_left x) (congr_obj h.retract_left y))
         right := h.r.right.map (g.obj (h.i.left.obj x)) (g.obj (h.i.left.obj y)) ≫
           eqToHom (congrArg₂ (· ⟶[V] ·)
             ((congr_obj h.r_w.symm _).trans (congrArg f.obj (congr_obj h.retract_left x)))
             ((congr_obj h.r_w.symm _).trans (congrArg f.obj (congr_obj h.retract_left y))))
         w := (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
             (eqToHom_map f (congr_obj h.retract_left x) (congr_obj h.retract_left y)))).trans
           (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
             (congr_map h.r_w (h.i.left.obj x) (h.i.left.obj y)))).trans
             ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))))).trans
           (Category.assoc _ _ _) }
  retract := by
    exact Arrow.hom_ext _ _ ((Category.assoc _ _ _).symm.trans
        (retract_left_comp_eq_id _ _ (congr_map h.retract_left x y)))
      (retract_comp_eq_id _ _ _ _ (eqToHom_map h.r.right (congr_obj h.i_w.symm x)
        (congr_obj h.i_w.symm y)) (congr_map h.retract_right (f.obj x) (f.obj y)))

/-- `isLocallyIn S` is stable under retracts when `S` is stable under retracts. -/
instance instIsStableUnderRetractsIsLocallyIn (S : MorphismProperty V) [S.IsStableUnderRetracts] :
    (isLocallyIn S : PropVCat).IsStableUnderRetracts :=
  ⟨fun h hg x y ↦ S.of_retract (retractArrowMap h x y) (hg (h.i.left.obj x) (h.i.left.obj y))⟩

/-- An isomorphism `e : A ≅ B` in `EnrichedCat V` induces an isomorphism on each hom-object. -/
@[simps] def isoMap {A B : VCat} (e : A ≅ B) (x y : A) :
    (x ⟶[V] y) ≅ (e.hom.obj x ⟶[V] e.hom.obj y) where
  hom := e.hom.map x y
  inv := e.inv.map (e.hom.obj x) (e.hom.obj y) ≫
    eqToHom (congrArg₂ (· ⟶[V] ·) (congr_obj e.hom_inv_id x) (congr_obj e.hom_inv_id y))
  hom_inv_id := by
    exact (Category.assoc _ _ _).symm.trans
      (retract_left_comp_eq_id _ _ (congr_map e.hom_inv_id x y))
  inv_hom_id := by
    exact (congrArg ((e.inv.map (e.hom.obj x) (e.hom.obj y) ≫ _) ≫ ·)
      ((Category.comp_id (e.hom.map x y)).symm.trans
        (congrArg (e.hom.map x y ≫ ·) (eqToHom_refl _ rfl).symm))).trans
      (retract_comp_eq_id _ rfl _ _ (eqToHom_map e.hom (congr_obj e.hom_inv_id x)
        (congr_obj e.hom_inv_id y)) (congr_map e.inv_hom_id (e.hom.obj x) (e.hom.obj y)))

/-- Every isomorphism `f : A ⟶ B` in `EnrichedCat V` induces an isomorphism on each hom-object. -/
instance instIsIsoMap {A B : VCat} (f : A ⟶ B) [IsIso f] (x y : A) : IsIso (f.map x y) :=
  (isoMap (asIso f) x y).isIso_hom

/-- `isLocallyIn S` respects isomorphisms when `S` respects isomorphisms. -/
instance instRespectsIsoIsLocallyIn (S : MorphismProperty V) [S.RespectsIso] :
    (isLocallyIn S : PropVCat).RespectsIso where
  precomp e _ _ hf x y := (S.cancel_left_of_respectsIso (e.map x y) _).2 (hf (e.obj x) (e.obj y))
  postcomp e _ _ hf x y := (S.cancel_right_of_respectsIso _ (e.map _ _)).2 (hf x y)

/-- The morphism property on `EnrichedCat V` of `V`-functors surjective on objects. -/
def surjectiveOnObj : PropVCat := fun _ _ f ↦ Function.Surjective f.obj

/-- Unfolding equation for `surjectiveOnObj`. -/
lemma surjectiveOnObj_def :
    (surjectiveOnObj : PropVCat) = (fun _ _ f ↦ Function.Surjective f.obj : PropVCat) := rfl

/-- Characterization of `surjectiveOnObj f` as `Function.Surjective f.obj`. -/
@[simp, grind =] lemma surjectiveOnObj_iff {A B : VCat} (f : A ⟶ B) :
    surjectiveOnObj f ↔ Function.Surjective f.obj := Iff.rfl

/-- `surjectiveOnObj` contains identities. -/
instance instContainsIdentitiesSurjectiveOnObj : (surjectiveOnObj : PropVCat).ContainsIdentities :=
  ⟨fun _ ↦ Function.surjective_id⟩

/-- `surjectiveOnObj` is multiplicative. -/
instance instIsMultiplicativeSurjectiveOnObj : (surjectiveOnObj : PropVCat).IsMultiplicative where
  comp_mem _ _ hf hg := hg.comp hf

/-- `surjectiveOnObj` is stable under retracts. -/
instance instIsStableUnderRetractsSurjectiveOnObj :
    (surjectiveOnObj : PropVCat).IsStableUnderRetracts := by
  rw [(MorphismProperty.ext _ _ fun _ _ f ↦ (epi_iff_surjective (↾f.obj)).symm :
      (surjectiveOnObj : PropVCat) = (MorphismProperty.epimorphisms (Type u)).inverseImage (ob V))]
  infer_instance

/-- The morphism property on `EnrichedCat V` of `V`-functors bijective on objects. -/
def bijectiveOnObj : PropVCat := fun _ _ f ↦ Function.Bijective f.obj

/-- Unfolding equation for `bijectiveOnObj`. -/
lemma bijectiveOnObj_def :
    (bijectiveOnObj : PropVCat) = (fun _ _ f ↦ Function.Bijective f.obj : PropVCat) := rfl

/-- Characterization of `bijectiveOnObj f` as `Function.Bijective f.obj`. -/
@[simp, grind =] lemma bijectiveOnObj_iff {A B : VCat} (f : A ⟶ B) :
    bijectiveOnObj f ↔ Function.Bijective f.obj := Iff.rfl

/-- `bijectiveOnObj` contains identities. -/
instance instContainsIdentitiesBijectiveOnObj : (bijectiveOnObj : PropVCat).ContainsIdentities :=
  ⟨fun _ ↦ Function.bijective_id⟩

/-- `bijectiveOnObj` is multiplicative. -/
instance instIsMultiplicativeBijectiveOnObj : (bijectiveOnObj : PropVCat).IsMultiplicative where
  comp_mem _ _ hf hg := hg.comp hf

/-- `bijectiveOnObj` satisfies the two-out-of-three property. -/
instance instHasTwoOutOfThreeBijectiveOnObj :
    (bijectiveOnObj : PropVCat).HasTwoOutOfThreeProperty where
  of_postcomp f _ hg hfg := (Function.Bijective.of_comp_iff' hg f.obj).mp hfg
  of_precomp _ g hf hfg := (Function.Bijective.of_comp_iff g.obj hf).mp hfg

/-- `bijectiveOnObj` is stable under retracts. -/
instance instIsStableUnderRetractsBijectiveOnObj :
    (bijectiveOnObj : PropVCat).IsStableUnderRetracts := by
  rw [(MorphismProperty.ext _ _ fun _ _ f ↦ (isIso_iff_bijective (↾f.obj)).symm :
      (bijectiveOnObj : PropVCat) = (MorphismProperty.isomorphisms (Type u)).inverseImage (ob V))]
  infer_instance

/-- The morphism property on `EnrichedCat V` of `V`-functors injective on objects. -/
def injectiveOnObj : PropVCat := fun _ _ i ↦ Function.Injective i.obj

/-- Unfolding equation for `injectiveOnObj`. -/
lemma injectiveOnObj_def :
    (injectiveOnObj : PropVCat) = (fun _ _ i ↦ Function.Injective i.obj : PropVCat) := rfl

/-- Characterization of `injectiveOnObj i` as `Function.Injective i.obj`. -/
@[simp, grind =] lemma injectiveOnObj_iff {A B : VCat} (i : A ⟶ B) :
    injectiveOnObj i ↔ Function.Injective i.obj := Iff.rfl

/-- `injectiveOnObj` contains identities. -/
instance instContainsIdentitiesInjectiveOnObj : (injectiveOnObj : PropVCat).ContainsIdentities :=
  ⟨fun _ ↦ Function.injective_id⟩

/-- `injectiveOnObj` is multiplicative. -/
instance instIsMultiplicativeInjectiveOnObj : (injectiveOnObj : PropVCat).IsMultiplicative where
  comp_mem _ _ hi hj := hj.comp hi

/-- `injectiveOnObj` is stable under retracts. -/
instance instIsStableUnderRetractsInjectiveOnObj :
    (injectiveOnObj : PropVCat).IsStableUnderRetracts := by
  rw [(MorphismProperty.ext _ _ fun _ _ f ↦ (mono_iff_injective (↾f.obj)).symm :
      (injectiveOnObj : PropVCat) = (MorphismProperty.monomorphisms (Type u)).inverseImage (ob V))]
  infer_instance

/-- The empty type of objects underlying the initial `V`-category. -/
inductive InitialVCatObj : Type u

/-- Enriched category structure on the empty type `InitialVCatObj`. -/
instance instEnrichedCategoryInitialVCatObj : EnrichedCategory V InitialVCatObj.{u} where
  Hom x := nomatch x; id x := nomatch x; comp x := nomatch x
  id_comp x := nomatch x; comp_id x := nomatch x; assoc x := nomatch x

variable (V) in
/-- The initial `V`-category, with empty type of objects. -/
def initialVCat : VCat := EnrichedCat.of V InitialVCatObj.{u}

/-- The canonical `V`-functor from the initial `V`-category to any `V`-category `A`. -/
def initialVCatFrom (A : VCat) : initialVCat.{w, v, u} V ⟶ A :=
  (EnrichedFunctor.mk (fun x ↦ nomatch x) (fun x ↦ nomatch x) (fun x ↦ nomatch x)
    (fun x ↦ nomatch x) : EnrichedFunctor V InitialVCatObj.{u} A)

/-- There is a unique `V`-functor out of `initialVCat V` into any `V`-category `A`. -/
instance uniqueFromInitialVCat (A : VCat) : Unique (initialVCat.{w, v, u} V ⟶ A) :=
  ⟨⟨initialVCatFrom A⟩, fun _ ↦ EnrichedCat.hom_ext (fun x : InitialVCatObj.{u} ↦ nomatch x)
    (fun x : InitialVCatObj.{u} ↦ nomatch x)⟩

variable (V) in
/-- `initialVCat V` is an initial object in `EnrichedCat V`. -/
def initialVCatIsInitial : IsInitial (initialVCat.{w, v, u} V) := IsInitial.ofUnique _

/-- `EnrichedCat V` has an initial object. -/
instance hasInitial : HasInitial VCat := hasInitial_of_unique (initialVCat.{w, v, u} V)

/-- Canonical isomorphism between `initialVCat V` and `⊥_ (EnrichedCat V)`. -/
noncomputable def initialVCatIsoBot : initialVCat.{w, v, u} V ≅ ⊥_ VCat :=
  IsInitial.uniqueUpToIso (initialVCatIsInitial V) initialIsInitial

/-- Composing `initialVCatIsoBot.inv` with `initialVCatFrom A` gives `initial.to A`. -/
@[grind =, reassoc] lemma initialVCatIsoBot_inv_comp_initialVCatFrom (A : VCat) :
    (initialVCatIsoBot (V := V)).inv ≫ initialVCatFrom A = initial.to A :=
  initialIsInitial.hom_ext _ _

/-- Enriched-functor composition form of `initialVCatIsoBot_inv_comp_initialVCatFrom`. -/
@[simp] lemma initialVCatIsoBot_inv_comp_initialVCatFrom' (A : VCat) :
    ((initialVCatIsoBot (V := V)).inv).comp V (initialVCatFrom A) = initial.to A :=
  initialVCatIsoBot_inv_comp_initialVCatFrom A

/-- Every `V`-functor with target `initialVCat V` is an isomorphism. -/
instance instIsIsoToInitialVCat {A : VCat} (f : A ⟶ initialVCat.{w, v, u} V) : IsIso f :=
  ⟨⟨initialVCatFrom A,
    EnrichedCat.hom_ext (fun x : A ↦ nomatch (f.obj x)) (fun x : A ↦ nomatch (f.obj x)),
    (initialVCatIsInitial V).hom_ext _ _⟩⟩

/-- `EnrichedCat V` has strict initial objects: every morphism into an initial object is `IsIso`. -/
instance hasStrictInitialObjects : HasStrictInitialObjects VCat :=
  ⟨fun {_ A} f hI ↦ ⟨⟨hI.to A,
    EnrichedCat.hom_ext (fun x : A ↦ nomatch ((f ≫ hI.to (initialVCat.{w, v, u} V)).obj x))
      (fun x : A ↦ nomatch ((f ≫ hI.to (initialVCat.{w, v, u} V)).obj x)), hI.hom_ext _ _⟩⟩⟩

/-- Every enriched functor out of `initialVCat V` is vacuously locally in any morphism class `S`. -/
theorem isLocallyIn_from_initialVCat (S : MorphismProperty V) {A : VCat}
    (f : initialVCat.{w, v, u} V ⟶ A) : isLocallyIn S f := fun x : InitialVCatObj.{u} ↦ nomatch x
section Coproducts
/-- The disjoint union type `A ⊕ B` underlying the binary coproduct of two `V`-categories. -/
@[ext] structure CoprodVCatObj (A B : Type u) : Type u where
  /-- The underlying `Sum` element. -/
  val : A ⊕ B
variable [HasInitial V] [∀ Z : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft Z)]
  [∀ Z : V, PreservesColimit (Functor.empty.{0} V) (tensorRight Z)]
/-- Tensoring on the left with `Z` preserves `⊥_ V`. -/
noncomputable def isInitialTensorLeft (Z : V) : IsInitial (Z ⊗ ⊥_ V) :=
  isColimitOfHasInitialOfPreservesColimit (tensorLeft Z)

/-- Tensoring on the right with `Z` preserves `⊥_ V`. -/
noncomputable def isInitialTensorRight (Z : V) : IsInitial ((⊥_ V) ⊗ Z) :=
  isColimitOfHasInitialOfPreservesColimit (tensorRight Z)

/-- The `V`-enriched category structure on the disjoint union `CoprodVCatObj A B`. -/
noncomputable instance instEnrichedCategoryCoprodVCatObj {A B : Type u}
    [EnrichedCategory V A] [EnrichedCategory V B] : EnrichedCategory V (CoprodVCatObj A B) where
  Hom | ⟨.inl a₁⟩, ⟨.inl a₂⟩ => a₁ ⟶[V] a₂ | ⟨.inr b₁⟩, ⟨.inr b₂⟩ => b₁ ⟶[V] b₂ | _, _ => ⊥_ V
  id | ⟨.inl a⟩ => eId V a | ⟨.inr b⟩ => eId V b
  comp
    | ⟨.inl a₁⟩, ⟨.inl a₂⟩, ⟨.inl a₃⟩ => eComp V a₁ a₂ a₃
    | ⟨.inl a₁⟩, ⟨.inl a₂⟩, ⟨.inr _⟩ => (isInitialTensorLeft (a₁ ⟶[V] a₂)).to _
    | ⟨.inr b₁⟩, ⟨.inr b₂⟩, ⟨.inl _⟩ => (isInitialTensorLeft (b₁ ⟶[V] b₂)).to _
    | ⟨.inr b₁⟩, ⟨.inr b₂⟩, ⟨.inr b₃⟩ => eComp V b₁ b₂ b₃
    | ⟨.inl _⟩, ⟨.inr _⟩, _ | ⟨.inr _⟩, ⟨.inl _⟩, _ => (isInitialTensorRight _).to _
  id_comp
    | ⟨.inl a₁⟩, ⟨.inl a₂⟩ => e_id_comp V a₁ a₂ | ⟨.inr b₁⟩, ⟨.inr b₂⟩ => e_id_comp V b₁ b₂
    | ⟨.inl _⟩, ⟨.inr _⟩ | ⟨.inr _⟩, ⟨.inl _⟩ => initialIsInitial.hom_ext _ _
  comp_id
    | ⟨.inl a₁⟩, ⟨.inl a₂⟩ => e_comp_id V a₁ a₂ | ⟨.inr b₁⟩, ⟨.inr b₂⟩ => e_comp_id V b₁ b₂
    | ⟨.inl _⟩, ⟨.inr _⟩ | ⟨.inr _⟩, ⟨.inl _⟩ => initialIsInitial.hom_ext _ _
  assoc
    | ⟨.inl a₁⟩, ⟨.inl a₂⟩, ⟨.inl a₃⟩, ⟨.inl a₄⟩ => e_assoc V a₁ a₂ a₃ a₄
    | ⟨.inr b₁⟩, ⟨.inr b₂⟩, ⟨.inr b₃⟩, ⟨.inr b₄⟩ => e_assoc V b₁ b₂ b₃ b₄
    | ⟨.inl _⟩, ⟨.inl _⟩, ⟨.inl _⟩, ⟨.inr _⟩ | ⟨.inr _⟩, ⟨.inr _⟩, ⟨.inr _⟩, ⟨.inl _⟩ =>
      ((isInitialTensorLeft _).isInitialObj (tensorLeft _) _).hom_ext _ _
    | ⟨.inl _⟩, ⟨.inl _⟩, ⟨.inr _⟩, _ | ⟨.inr _⟩, ⟨.inr _⟩, ⟨.inl _⟩, _ =>
      ((isInitialTensorRight _).isInitialObj (tensorLeft _) _).hom_ext _ _
    | ⟨.inl _⟩, ⟨.inr _⟩, _, _ | ⟨.inr _⟩, ⟨.inl _⟩, _, _ => (isInitialTensorRight _).hom_ext _ _

/-- The binary coproduct of two bundled `V`-categories in `EnrichedCat V`. -/
noncomputable def coprodVCat (A B : VCat) : VCat := EnrichedCat.of V (CoprodVCatObj A B)

/-- Left coproduct injection `A ⟶ coprodVCat A B` in `EnrichedCat V`. -/
@[simps! obj map] noncomputable def coprodInl (A B : VCat) : A ⟶ coprodVCat A B :=
  (EnrichedFunctor.mk (fun a ↦ ⟨Sum.inl a⟩) (fun a₁ a₂ ↦ 𝟙 (a₁ ⟶[V] a₂))
    (fun _ ↦ Category.comp_id _) fun a₁ a₂ a₃ ↦
      ((Category.comp_id (eComp V a₁ a₂ a₃)).trans (Category.id_comp _).symm).trans
        (congrArg (· ≫ _) ((id_whiskerRight _ _).symm.trans (tensorHom_id _ _).symm)) :
    EnrichedFunctor V A (CoprodVCatObj A B))

/-- Right coproduct injection `B ⟶ coprodVCat A B` in `EnrichedCat V`. -/
@[simps! obj map] noncomputable def coprodInr (A B : VCat) : B ⟶ coprodVCat A B :=
  (EnrichedFunctor.mk (fun b ↦ ⟨Sum.inr b⟩) (fun b₁ b₂ ↦ 𝟙 (b₁ ⟶[V] b₂))
    (fun _ ↦ Category.comp_id _) fun b₁ b₂ b₃ ↦
      ((Category.comp_id (eComp V b₁ b₂ b₃)).trans (Category.id_comp _).symm).trans
        (congrArg (· ≫ _) ((id_whiskerRight _ _).symm.trans (tensorHom_id _ _).symm)) :
    EnrichedFunctor V B (CoprodVCatObj A B))

/-- Coproduct descender `coprodVCat A B ⟶ X` from `f : A ⟶ X` and `g : B ⟶ X`. -/
noncomputable def coprodDesc {A B X : VCat} (f : A ⟶ X) (g : B ⟶ X) : coprodVCat A B ⟶ X :=
  ({ obj := fun x ↦ Sum.casesOn x.val f.obj g.obj
     map | ⟨.inl a₁⟩, ⟨.inl a₂⟩ => f.map a₁ a₂ | ⟨.inr b₁⟩, ⟨.inr b₂⟩ => g.map b₁ b₂
         | ⟨.inl _⟩, ⟨.inr _⟩ | ⟨.inr _⟩, ⟨.inl _⟩ => initial.to _
     map_id | ⟨.inl a⟩ => f.map_id a | ⟨.inr b⟩ => g.map_id b
     map_comp
       | ⟨.inl a₁⟩, ⟨.inl a₂⟩, ⟨.inl a₃⟩ => f.map_comp a₁ a₂ a₃
       | ⟨.inr b₁⟩, ⟨.inr b₂⟩, ⟨.inr b₃⟩ => g.map_comp b₁ b₂ b₃
       | ⟨.inl a₁⟩, ⟨.inl a₂⟩, ⟨.inr _⟩ => (isInitialTensorLeft (a₁ ⟶[V] a₂)).hom_ext _ _
       | ⟨.inr b₁⟩, ⟨.inr b₂⟩, ⟨.inl _⟩ => (isInitialTensorLeft (b₁ ⟶[V] b₂)).hom_ext _ _
       | ⟨.inl _⟩, ⟨.inr _⟩, _ | ⟨.inr _⟩, ⟨.inl _⟩, _ => (isInitialTensorRight _).hom_ext _ _ } :
    EnrichedFunctor V (CoprodVCatObj A B) X)

/-- Composing `coprodInl A B` with `coprodDesc f g` recovers `f`. -/
@[grind =, reassoc] lemma coprodInl_desc {A B X : VCat} (f : A ⟶ X) (g : B ⟶ X) :
    coprodInl A B ≫ coprodDesc f g = f :=
  EnrichedCat.hom_ext (fun _ ↦ rfl) fun _ _ ↦ (Category.comp_id _).trans (Category.id_comp _)

/-- Enriched-functor composition form of `coprodInl_desc`. -/
@[simp] lemma coprodInl_comp_desc {A B X : VCat} (f : A ⟶ X) (g : B ⟶ X) :
    (coprodInl A B).comp V (coprodDesc f g) = f := coprodInl_desc f g

/-- Composing `coprodInr A B` with `coprodDesc f g` recovers `g`. -/
@[grind =, reassoc] lemma coprodInr_desc {A B X : VCat} (f : A ⟶ X) (g : B ⟶ X) :
    coprodInr A B ≫ coprodDesc f g = g :=
  EnrichedCat.hom_ext (fun _ ↦ rfl) fun _ _ ↦ (Category.comp_id _).trans (Category.id_comp _)

/-- Enriched-functor composition form of `coprodInr_desc`. -/
@[simp] lemma coprodInr_comp_desc {A B X : VCat} (f : A ⟶ X) (g : B ⟶ X) :
    (coprodInr A B).comp V (coprodDesc f g) = g := coprodInr_desc f g

/-- Extensionality for morphisms out of `coprodVCat A B`. -/
lemma coprod_hom_ext {A B X : VCat} {h k : coprodVCat A B ⟶ X}
    (hl : coprodInl A B ≫ h = coprodInl A B ≫ k) (hr : coprodInr A B ≫ h = coprodInr A B ≫ k) :
    h = k := by
  let hF : EnrichedFunctor V (CoprodVCatObj A.α B.α) X.α := h
  let kF : EnrichedFunctor V (CoprodVCatObj A.α B.α) X.α := k
  have hx : ∀ x : CoprodVCatObj A.α B.α, hF.obj x = kF.obj x
    | ⟨.inl a⟩ => congr_obj hl a | ⟨.inr b⟩ => congr_obj hr b
  exact EnrichedFunctor.ext V hx fun
    | ⟨.inl a₁⟩, ⟨.inl a₂⟩ =>
      (congrArg (· ≫ _) (Category.id_comp (hF.map ⟨.inl a₁⟩ ⟨.inl a₂⟩))).symm.trans
        ((congr_map hl.symm a₁ a₂).symm.trans (Category.id_comp (kF.map ⟨.inl a₁⟩ ⟨.inl a₂⟩)))
    | ⟨.inl _⟩, ⟨.inr _⟩ | ⟨.inr _⟩, ⟨.inl _⟩ => initialIsInitial.hom_ext _ _
    | ⟨.inr b₁⟩, ⟨.inr b₂⟩ =>
      (congrArg (· ≫ _) (Category.id_comp (hF.map ⟨.inr b₁⟩ ⟨.inr b₂⟩))).symm.trans
        ((congr_map hr.symm b₁ b₂).symm.trans (Category.id_comp (kF.map ⟨.inr b₁⟩ ⟨.inr b₂⟩)))

/-- The binary cofan `(coprodInl A B, coprodInr A B)` is a colimit cocone in `EnrichedCat V`. -/
noncomputable def coprodIsColimit (A B : VCat) :
    IsColimit (BinaryCofan.mk (coprodInl A B) (coprodInr A B)) :=
  BinaryCofan.IsColimit.mk _ (fun f g ↦ coprodDesc f g) (fun f g ↦ coprodInl_desc f g)
    (fun f g ↦ coprodInr_desc f g) fun f g _ hm₁ hm₂ ↦
      coprod_hom_ext (hm₁.trans (coprodInl_desc f g).symm) (hm₂.trans (coprodInr_desc f g).symm)

/-- Binary coproduct witness in `EnrichedCat V`. -/
instance hasBinaryCoproduct (A B : VCat) : HasBinaryCoproduct A B :=
  HasColimit.mk ⟨BinaryCofan.mk (coprodInl A B) (coprodInr A B), coprodIsColimit A B⟩

/-- `EnrichedCat V` has all binary coproducts when `V` has initial object preserved by tensoring. -/
instance hasBinaryCoproducts : HasBinaryCoproducts VCat :=
  hasBinaryCoproducts_of_hasColimit_pair VCat

/-- Functorial action of `coprodVCat` on `f : A ⟶ A'` and `g : B ⟶ B'`. -/
noncomputable def coprodMap {A A' B B' : VCat} (f : A ⟶ A') (g : B ⟶ B') :
    coprodVCat A B ⟶ coprodVCat A' B' := coprodDesc (f ≫ coprodInl A' B') (g ≫ coprodInr A' B')

/-- Naturality of `coprodInl` with respect to `coprodMap f g`. -/
@[grind =, reassoc] lemma coprodInl_coprodMap {A A' B B' : VCat} (f : A ⟶ A') (g : B ⟶ B') :
    coprodInl A B ≫ coprodMap f g = f ≫ coprodInl A' B' := coprodInl_desc _ _

/-- Enriched-functor composition form of `coprodInl_coprodMap`. -/
@[simp] lemma coprodInl_comp_coprodMap {A A' B B' : VCat} (f : A ⟶ A') (g : B ⟶ B') :
    (coprodInl A B).comp V (coprodMap f g) = f.comp V (coprodInl A' B') := coprodInl_coprodMap f g

/-- Naturality of `coprodInr` with respect to `coprodMap f g`. -/
@[grind =, reassoc] lemma coprodInr_coprodMap {A A' B B' : VCat} (f : A ⟶ A') (g : B ⟶ B') :
    coprodInr A B ≫ coprodMap f g = g ≫ coprodInr A' B' := coprodInr_desc _ _

/-- Enriched-functor composition form of `coprodInr_coprodMap`. -/
@[simp] lemma coprodInr_comp_coprodMap {A A' B B' : VCat} (f : A ⟶ A') (g : B ⟶ B') :
    (coprodInr A B).comp V (coprodMap f g) = g.comp V (coprodInr A' B') := coprodInr_coprodMap f g

/-- Hom-object action of `coprodMap f g` on left-summand objects. -/
@[simp, grind =] lemma coprodMap_map_inl_inl {A A' B B' : VCat} (f : A ⟶ A') (g : B ⟶ B')
    (a₁ a₂ : A) : (coprodMap f g).map ⟨.inl a₁⟩ ⟨.inl a₂⟩ = f.map a₁ a₂ := Category.comp_id _

/-- Hom-object action of `coprodMap f g` from a left-summand object to a right-summand object. -/
@[simp, grind =] lemma coprodMap_map_inl_inr {A A' B B' : VCat} (f : A ⟶ A') (g : B ⟶ B')
    (a : A) (b : B) : (coprodMap f g).map ⟨.inl a⟩ ⟨.inr b⟩ = initial.to (⊥_ V) := rfl

/-- Hom-object action of `coprodMap f g` from a right-summand object to a left-summand object. -/
@[simp, grind =] lemma coprodMap_map_inr_inl {A A' B B' : VCat} (f : A ⟶ A') (g : B ⟶ B')
    (b : B) (a : A) : (coprodMap f g).map ⟨.inr b⟩ ⟨.inl a⟩ = initial.to (⊥_ V) := rfl

/-- Hom-object action of `coprodMap f g` on right-summand objects. -/
@[simp, grind =] lemma coprodMap_map_inr_inr {A A' B B' : VCat} (f : A ⟶ A') (g : B ⟶ B')
    (b₁ b₂ : B) : (coprodMap f g).map ⟨.inr b₁⟩ ⟨.inr b₂⟩ = g.map b₁ b₂ := Category.comp_id _

/-- `coprodMap f g` is locally in `S` (`[S.ContainsIdentities]`) when `f` and `g` are. -/
theorem isLocallyIn_coprodMap {S : MorphismProperty V} [S.ContainsIdentities] {A A' B B' : VCat}
    {f : A ⟶ A'} {g : B ⟶ B'} (hf : isLocallyIn S f) (hg : isLocallyIn S g) :
    isLocallyIn S (coprodMap f g) := by
  rintro ⟨a₁ | b₁⟩ ⟨a₂ | b₂⟩
  · exact (coprodMap_map_inl_inl f g a₁ a₂).symm ▸ hf a₁ a₂
  · exact (initialIsInitial.hom_ext ((coprodMap f g).map ⟨.inl a₁⟩ ⟨.inr b₂⟩) (𝟙 (⊥_ V))) ▸
      S.id_mem (⊥_ V)
  · exact (initialIsInitial.hom_ext ((coprodMap f g).map ⟨.inr b₁⟩ ⟨.inl a₂⟩) (𝟙 (⊥_ V))) ▸
      S.id_mem (⊥_ V)
  · exact (coprodMap_map_inr_inr f g b₁ b₂).symm ▸ hg b₁ b₂
end Coproducts
/-- The one-element type of objects underlying the terminal `V`-category. -/
structure TerminalVCatObj : Type u where
  /-- The unique object of `TerminalVCatObj`. -/
  mk ::

/-- Any two elements of `TerminalVCatObj` are equal. -/
@[ext] lemma TerminalVCatObj.ext (x y : TerminalVCatObj.{u}) : x = y := rfl

/-- `TerminalVCatObj` has a unique inhabitant. -/
instance instUniqueTerminalVCatObj : Unique TerminalVCatObj.{u} := ⟨⟨⟨⟩⟩, fun _ ↦ rfl⟩

/-- The `V`-enriched category structure on `TerminalVCatObj` with unique hom-object `⊤_ V`. -/
noncomputable instance instEnrichedCategoryTerminalVCatObj [HasTerminal V] :
    EnrichedCategory V TerminalVCatObj.{u} where
  Hom _ _ := ⊤_ V; id _ := terminal.from (𝟙_ V); comp _ _ _ := terminal.from ((⊤_ V) ⊗ (⊤_ V))
  id_comp _ _ := terminal.hom_ext _ _; comp_id _ _ := terminal.hom_ext _ _
  assoc _ _ _ _ := terminal.hom_ext _ _

variable (V) in
/-- The terminal `V`-category, with one object and `⊤_ V` as its unique hom-object. -/
noncomputable def terminalVCat [HasTerminal V] : VCat := EnrichedCat.of V TerminalVCatObj.{u}

/-- The canonical `V`-functor from any `V`-category `A` to `terminalVCat V`. -/
noncomputable def terminalVCatTo [HasTerminal V] (A : VCat) : A ⟶ terminalVCat.{w, v, u} V :=
  (EnrichedFunctor.mk (fun _ ↦ TerminalVCatObj.mk) (fun _ _ ↦ terminal.from _)
    (fun _ ↦ terminal.hom_ext _ _) (fun _ _ _ ↦ terminal.hom_ext _ _) : EnrichedFunctor V A _)

/-- Object action of `terminalVCatTo A`. -/
@[simp, grind =] lemma terminalVCatTo_obj [HasTerminal V] (A : VCat) (a : A) :
    (terminalVCatTo A).obj a = TerminalVCatObj.mk := rfl

/-- Hom-object action of `terminalVCatTo A`. -/
@[simp, grind =] lemma terminalVCatTo_map [HasTerminal V] (A : VCat) (a₁ a₂ : A) :
    (terminalVCatTo A).map a₁ a₂ = terminal.from (a₁ ⟶[V] a₂) := rfl

/-- Unique `V`-functor into `terminalVCat V`. -/
noncomputable instance uniqueToTerminalVCat [HasTerminal V] (A : VCat) :
    Unique (A ⟶ terminalVCat.{w, v, u} V) :=
  ⟨⟨terminalVCatTo A⟩, fun _ ↦ EnrichedCat.hom_ext (fun _ ↦ rfl) fun _ _ ↦ terminal.hom_ext _ _⟩

variable (V) in
/-- `terminalVCat V` is a terminal object in `EnrichedCat V`. -/
noncomputable def terminalVCatIsTerminal [HasTerminal V] : IsTerminal (terminalVCat.{w, v, u} V) :=
  IsTerminal.ofUnique _

/-- `EnrichedCat V` has a terminal object when `V` has a terminal object. -/
instance hasTerminal [HasTerminal V] : HasTerminal VCat := hasTerminal_of_unique (terminalVCat V)

/-- Canonical isomorphism between `terminalVCat V` and `⊤_ (EnrichedCat V)`. -/
noncomputable def terminalVCatIsoTop [HasTerminal V] : terminalVCat.{w, v, u} V ≅ ⊤_ VCat :=
  IsTerminal.uniqueUpToIso (terminalVCatIsTerminal V) terminalIsTerminal

/-- Composing `terminalVCatTo A` with `terminalVCatIsoTop.hom` gives `terminal.from A`. -/
@[grind =, reassoc] lemma terminalVCatTo_comp_terminalVCatIsoTop_hom [HasTerminal V]
    (A : VCat) : terminalVCatTo A ≫ (terminalVCatIsoTop (V := V)).hom = terminal.from A :=
  terminal.hom_ext _ _

/-- Enriched-functor composition form of `terminalVCatTo_comp_terminalVCatIsoTop_hom`. -/
@[simp] lemma terminalVCatTo_comp_terminalVCatIsoTop_hom' [HasTerminal V] (A : VCat) :
    (terminalVCatTo A).comp V (terminalVCatIsoTop (V := V)).hom = terminal.from A :=
  terminalVCatTo_comp_terminalVCatIsoTop_hom A

/-- The identity functor on `terminalVCat V` is not locally in the empty morphism class `⊥`. -/
theorem not_isLocallyIn_bot_id_terminalVCat [HasTerminal V] :
    ¬ isLocallyIn (⊥ : MorphismProperty V) (𝟙 (terminalVCat.{w, v, u} V)) := fun h ↦ h ⟨⟩ ⟨⟩

/-- The chaotic `V`-category on `ULift.{u} ℤ`, in which every hom-object is `⊤_ V`. -/
@[instance_reducible] noncomputable def instEnrichedCategoryChaoticInt [HasTerminal V] :
    EnrichedCategory V (ULift.{u} ℤ) where
  Hom _ _ := ⊤_ V; id _ := terminal.from (𝟙_ V); comp _ _ _ := terminal.from ((⊤_ V) ⊗ (⊤_ V))
  id_comp _ _ := terminal.hom_ext _ _; comp_id _ _ := terminal.hom_ext _ _
  assoc _ _ _ _ := terminal.hom_ext _ _
attribute [local instance] instEnrichedCategoryChaoticInt
/-- Bundled chaotic `V`-category on `ULift.{u} ℤ`. -/
noncomputable def chaoticIntObj [HasTerminal V] : VCat := EnrichedCat.of V (ULift.{u} ℤ)

/-- The `V`-functor `terminalVCat V ⟶ chaoticIntObj` sending `mk` to `ULift.up 0`. -/
@[simps! obj map] noncomputable def terminalToChaoticInt [HasTerminal V] :
    terminalVCat.{w, v, u} V ⟶ chaoticIntObj.{w, v, u} :=
  (EnrichedFunctor.mk (fun _ ↦ ULift.up (0 : ℤ)) (fun _ _ ↦ 𝟙 (⊤_ V))
    (fun _ ↦ terminal.hom_ext _ _) (fun _ _ _ ↦ terminal.hom_ext _ _) : EnrichedFunctor V _ _)

/-- Extend any function `φ : A → ℤ` to a `V`-functor `A ⟶ chaoticIntObj`. -/
@[simps! obj map] noncomputable def toChaoticInt [HasTerminal V] {A : VCat} (φ : A → ℤ) :
    A ⟶ chaoticIntObj.{w, v, u} (V := V) :=
  (EnrichedFunctor.mk (fun a ↦ ULift.up (φ a)) (fun _ _ ↦ terminal.from _)
    (fun _ ↦ terminal.hom_ext _ _) (fun _ _ _ ↦ terminal.hom_ext _ _) : EnrichedFunctor V A _)

/-- `terminalVCatTo chaoticIntObj` does not have the left lifting property against itself. -/
theorem not_hasLiftingProperty_terminalVCatTo_chaoticInt [HasTerminal V] :
    ¬ HasLiftingProperty (terminalVCatTo (chaoticIntObj.{w, v, u} (V := V)))
      (terminalVCatTo (chaoticIntObj.{w, v, u} (V := V))) := fun h ↦ by
  have sq : CommSq (𝟙 (chaoticIntObj.{w, v, u} (V := V))) (terminalVCatTo _) (terminalVCatTo _)
      (𝟙 (terminalVCat.{w, v, u} V)) := ⟨by rw [Category.id_comp, Category.comp_id]⟩
  have := h.sq_hasLift sq
  exact Int.zero_ne_one (ULift.up.inj
    ((congr_obj sq.fac_left.symm (ULift.up 0)).trans (congr_obj sq.fac_left (ULift.up 1))))

/-- The unique morphism `initialVCat V ⟶ terminalVCat V` is not surjective on objects. -/
theorem not_surjectiveOnObj_initialVCatFrom [HasTerminal V] :
    ¬ surjectiveOnObj (initialVCatFrom (terminalVCat.{w, v, u} V)) := by
  intro h; obtain ⟨x, _⟩ := h TerminalVCatObj.mk; exact nomatch x

/-- The unique morphism `initialVCat V ⟶ terminalVCat V` is not bijective on objects. -/
theorem not_bijectiveOnObj_initialVCatFrom [HasTerminal V] :
    ¬ bijectiveOnObj (initialVCatFrom (terminalVCat.{w, v, u} V)) :=
  fun ⟨_, h⟩ ↦ not_surjectiveOnObj_initialVCatFrom h

/-- The terminal morphism `terminalVCatTo chaoticIntObj` is surjective on objects. -/
theorem surjectiveOnObj_terminalVCatTo_chaoticInt [HasTerminal V] :
    surjectiveOnObj (terminalVCatTo (chaoticIntObj.{w, v, u} (V := V))) := fun ⟨⟩ ↦ ⟨⟨(0 : ℤ)⟩, rfl⟩

/-- The terminal morphism `terminalVCatTo chaoticIntObj` is not injective on objects. -/
theorem not_injectiveOnObj_terminalVCatTo_chaoticInt [HasTerminal V] :
    ¬ injectiveOnObj (terminalVCatTo (chaoticIntObj.{w, v, u} (V := V))) := fun hInj ↦
  Int.zero_ne_one (ULift.up.inj (hInj (rfl :
    (terminalVCatTo (chaoticIntObj.{w, v, u} (V := V))).obj (ULift.up 0) =
      (terminalVCatTo (chaoticIntObj.{w, v, u} (V := V))).obj (ULift.up 1))))

private lemma lift_id_comp {C : Type u} [EnrichedCategory V C] {a b : C}
    {H_aa H_ab : V} {π_aa : H_aa ⟶ (a ⟶[V] a)} {π_ab : H_ab ⟶ (a ⟶[V] b)}
    {p_id : 𝟙_ V ⟶ H_aa} {p_comp : H_aa ⊗ H_ab ⟶ H_ab} (hid : p_id ≫ π_aa = eId V a)
    (hcomp : p_comp ≫ π_ab = (π_aa ⊗ₘ π_ab) ≫ eComp V a a b) :
    ((λ_ H_ab).inv ≫ (p_id ▷ H_ab) ≫ p_comp) ≫ π_ab = 𝟙 H_ab ≫ π_ab := by
  rw [Category.id_comp, Category.assoc, Category.assoc, hcomp, ← Category.assoc (p_id ▷ H_ab),
    ← tensorHom_id, tensorHom_comp_tensorHom, hid, Category.id_comp,
    tensorHom_def'_assoc, ← MonoidalCategory.leftUnitor_inv_naturality_assoc,
    e_id_comp, Category.comp_id]

private lemma lift_comp_id {C : Type u} [EnrichedCategory V C] {a b : C}
    {H_ab H_bb : V} {π_ab : H_ab ⟶ (a ⟶[V] b)} {π_bb : H_bb ⟶ (b ⟶[V] b)}
    {p_id : 𝟙_ V ⟶ H_bb} {p_comp : H_ab ⊗ H_bb ⟶ H_ab} (hid : p_id ≫ π_bb = eId V b)
    (hcomp : p_comp ≫ π_ab = (π_ab ⊗ₘ π_bb) ≫ eComp V a b b) :
    ((ρ_ H_ab).inv ≫ (H_ab ◁ p_id) ≫ p_comp) ≫ π_ab = 𝟙 H_ab ≫ π_ab := by
  rw [Category.id_comp, Category.assoc, Category.assoc, hcomp, ← Category.assoc (H_ab ◁ p_id),
    ← id_tensorHom, tensorHom_comp_tensorHom, hid, Category.id_comp,
    tensorHom_def_assoc, ← MonoidalCategory.rightUnitor_inv_naturality_assoc,
    e_comp_id, Category.comp_id]

private lemma lift_assoc {C : Type u} [EnrichedCategory V C] {a b c d : C}
    {H_ab H_bc H_cd H_ac H_bd H_ad : V}
    {π_ab : H_ab ⟶ (a ⟶[V] b)} {π_bc : H_bc ⟶ (b ⟶[V] c)} {π_cd : H_cd ⟶ (c ⟶[V] d)}
    {π_ac : H_ac ⟶ (a ⟶[V] c)} {π_bd : H_bd ⟶ (b ⟶[V] d)} {π_ad : H_ad ⟶ (a ⟶[V] d)}
    {p_abc : H_ab ⊗ H_bc ⟶ H_ac} {p_acd : H_ac ⊗ H_cd ⟶ H_ad}
    {p_bcd : H_bc ⊗ H_cd ⟶ H_bd} {p_abd : H_ab ⊗ H_bd ⟶ H_ad}
    (h₁ : p_abc ≫ π_ac = (π_ab ⊗ₘ π_bc) ≫ eComp V a b c)
    (h₂ : p_acd ≫ π_ad = (π_ac ⊗ₘ π_cd) ≫ eComp V a c d)
    (h₃ : p_bcd ≫ π_bd = (π_bc ⊗ₘ π_cd) ≫ eComp V b c d)
    (h₄ : p_abd ≫ π_ad = (π_ab ⊗ₘ π_bd) ≫ eComp V a b d) :
    ((α_ H_ab H_bc H_cd).inv ≫ (p_abc ▷ H_cd) ≫ p_acd) ≫ π_ad =
      ((H_ab ◁ p_bcd) ≫ p_abd) ≫ π_ad := by
  have hL : ((π_ab ⊗ₘ π_bc) ≫ eComp V a b c) ⊗ₘ π_cd =
      ((π_ab ⊗ₘ π_bc) ⊗ₘ π_cd) ≫ (eComp V a b c ▷ (c ⟶[V] d)) := by
    conv_lhs => rw [← Category.comp_id π_cd, ← tensorHom_comp_tensorHom, tensorHom_id]
  have hR : π_ab ⊗ₘ ((π_bc ⊗ₘ π_cd) ≫ eComp V b c d) =
      (π_ab ⊗ₘ (π_bc ⊗ₘ π_cd)) ≫ ((a ⟶[V] b) ◁ eComp V b c d) := by
    conv_lhs => rw [← Category.comp_id π_ab, ← tensorHom_comp_tensorHom, id_tensorHom]
  calc ((α_ H_ab H_bc H_cd).inv ≫ (p_abc ▷ H_cd) ≫ p_acd) ≫ π_ad
      = (π_ab ⊗ₘ (π_bc ⊗ₘ π_cd)) ≫ ((a ⟶[V] b) ◁ eComp V b c d) ≫ eComp V a b d := by
        rw [Category.assoc, Category.assoc, h₂, ← Category.assoc (p_abc ▷ H_cd), ← tensorHom_id,
          tensorHom_comp_tensorHom, h₁, Category.id_comp, hL, Category.assoc,
          ← MonoidalCategory.associator_inv_naturality_assoc, e_assoc]
    _ = ((H_ab ◁ p_bcd) ≫ p_abd) ≫ π_ad := by
        symm; rw [Category.assoc, h₄, ← Category.assoc (H_ab ◁ p_bcd), ← id_tensorHom,
          tensorHom_comp_tensorHom, h₃, Category.id_comp, hR, Category.assoc]

private lemma lift_map_comp {X : Type u} [EnrichedCategory V X] {A : Type u₁} [EnrichedCategory V A]
    (h : EnrichedFunctor V X A) (x y z : X) {H_xy H_yz H_xz : V}
    {π_xy : H_xy ⟶ (h.obj x ⟶[V] h.obj y)} {π_yz : H_yz ⟶ (h.obj y ⟶[V] h.obj z)}
    {π_xz : H_xz ⟶ (h.obj x ⟶[V] h.obj z)}
    {l_xy : (x ⟶[V] y) ⟶ H_xy} {l_yz : (y ⟶[V] z) ⟶ H_yz} {l_xz : (x ⟶[V] z) ⟶ H_xz}
    {e_comp : H_xy ⊗ H_yz ⟶ H_xz} (hl_xy : l_xy ≫ π_xy = h.map x y)
    (hl_yz : l_yz ≫ π_yz = h.map y z) (hl_xz : l_xz ≫ π_xz = h.map x z)
    (he : e_comp ≫ π_xz = (π_xy ⊗ₘ π_yz) ≫ eComp V (h.obj x) (h.obj y) (h.obj z)) :
    (eComp V x y z ≫ l_xz) ≫ π_xz = ((l_xy ⊗ₘ l_yz) ≫ e_comp) ≫ π_xz := by
  rw [Category.assoc, hl_xz, h.map_comp, Category.assoc, he, tensorHom_comp_tensorHom_assoc,
    hl_xy, hl_yz]

/-- Binary product `EnrichedCategory` on `C × D` (kept local). -/
@[instance_reducible] noncomputable def instEnrichedCategoryProd {C : Type u} [EnrichedCategory V C]
    {D : Type u₁} [EnrichedCategory V D] [HasBinaryProducts V] : EnrichedCategory V (C × D) where
  Hom x y := (x.1 ⟶[V] y.1) ⨯ (x.2 ⟶[V] y.2); id x := prod.lift (eId V x.1) (eId V x.2)
  comp x y z := prod.lift ((prod.fst ⊗ₘ prod.fst) ≫ eComp V x.1 y.1 z.1)
    ((prod.snd ⊗ₘ prod.snd) ≫ eComp V x.2 y.2 z.2)
  id_comp _ _ := by
    exact prod.hom_ext (lift_id_comp (prod.lift_fst _ _) (prod.lift_fst _ _))
      (lift_id_comp (prod.lift_snd _ _) (prod.lift_snd _ _))
  comp_id _ _ := by
    exact prod.hom_ext (lift_comp_id (prod.lift_fst _ _) (prod.lift_fst _ _))
      (lift_comp_id (prod.lift_snd _ _) (prod.lift_snd _ _))
  assoc _ _ _ _ := by
    exact prod.hom_ext
      (lift_assoc (prod.lift_fst _ _) (prod.lift_fst _ _) (prod.lift_fst _ _) (prod.lift_fst _ _))
      (lift_assoc (prod.lift_snd _ _) (prod.lift_snd _ _) (prod.lift_snd _ _) (prod.lift_snd _ _))
attribute [local instance] instEnrichedCategoryProd
private lemma prod_eComp {C : Type u} [EnrichedCategory V C] {D : Type u₁} [EnrichedCategory V D]
    [HasBinaryProducts V] (x y z : C × D) :
    eComp V x y z = prod.lift ((prod.fst ⊗ₘ prod.fst) ≫ eComp V x.1 y.1 z.1)
      ((prod.snd ⊗ₘ prod.snd) ≫ eComp V x.2 y.2 z.2) := rfl

/-- The binary product of two bundled `V`-categories in `EnrichedCat V`. -/
noncomputable def prodVCat [HasBinaryProducts V] (A B : VCat) : VCat := EnrichedCat.of V (A × B)

/-- The first projection `prodVCat A B ⟶ A` in `EnrichedCat V`. -/
@[simps! obj map] noncomputable def prodFst [HasBinaryProducts V] (A B : VCat) : prodVCat A B ⟶ A :=
  (EnrichedFunctor.mk (fun x ↦ x.1) (fun _ _ ↦ prod.fst)
    (fun x ↦ prod.lift_fst (eId V x.1) (eId V x.2))
    (fun x y z ↦ by exact (congrArg (· ≫ _) (prod_eComp x y z)).trans (prod.lift_fst _ _)) :
    EnrichedFunctor V (A × B) A)

/-- The second projection `prodVCat A B ⟶ B` in `EnrichedCat V`. -/
@[simps! obj map] noncomputable def prodSnd [HasBinaryProducts V] (A B : VCat) : prodVCat A B ⟶ B :=
  (EnrichedFunctor.mk (fun x ↦ x.2) (fun _ _ ↦ prod.snd)
    (fun x ↦ prod.lift_snd (eId V x.1) (eId V x.2))
    (fun x y z ↦ by exact (congrArg (· ≫ _) (prod_eComp x y z)).trans (prod.lift_snd _ _)) :
    EnrichedFunctor V (A × B) B)

/-- Pairing of two `V`-functors `f : X ⟶ A` and `g : X ⟶ B` into `prodVCat A B`. -/
@[simps! obj map] noncomputable def prodLift [HasBinaryProducts V] {X A B : VCat}
    (f : X ⟶ A) (g : X ⟶ B) : X ⟶ prodVCat A B :=
  (EnrichedFunctor.mk (fun x ↦ (f.obj x, g.obj x)) (fun x y ↦ prod.lift (f.map x y) (g.map x y))
    (fun x ↦ prod.hom_ext
      ((Category.assoc _ _ _).trans ((congrArg (eId V x ≫ ·) (prod.lift_fst _ _)).trans
        ((f.map_id x).trans (prod.lift_fst (eId V (f.obj x)) (eId V (g.obj x))).symm)))
      ((Category.assoc _ _ _).trans ((congrArg (eId V x ≫ ·) (prod.lift_snd _ _)).trans
        ((g.map_id x).trans (prod.lift_snd (eId V (f.obj x)) (eId V (g.obj x))).symm))))
    (fun x y z ↦ by
      exact prod.hom_ext
        (lift_map_comp f x y z (prod.lift_fst _ _) (prod.lift_fst _ _) (prod.lift_fst _ _)
          ((congrArg (· ≫ _) (prod_eComp _ _ _)).trans (prod.lift_fst _ _)))
        (lift_map_comp g x y z (prod.lift_snd _ _) (prod.lift_snd _ _) (prod.lift_snd _ _)
          ((congrArg (· ≫ _) (prod_eComp _ _ _)).trans (prod.lift_snd _ _)))) :
    EnrichedFunctor V X (A × B))

/-- Composing `prodLift f g` with `prodFst A B` recovers `f`. -/
@[grind =, reassoc] lemma prodLift_fst [HasBinaryProducts V] {X A B : VCat}
    (f : X ⟶ A) (g : X ⟶ B) : prodLift f g ≫ prodFst A B = f :=
  EnrichedCat.hom_ext (fun _ ↦ rfl) fun _ _ ↦ (Category.comp_id _).trans (prod.lift_fst _ _)

/-- Enriched-functor composition form of `prodLift_fst`. -/
@[simp] lemma prodLift_comp_fst [HasBinaryProducts V] {X A B : VCat} (f : X ⟶ A) (g : X ⟶ B) :
    (prodLift f g).comp V (prodFst A B) = f := prodLift_fst f g

/-- Composing `prodLift f g` with `prodSnd A B` recovers `g`. -/
@[grind =, reassoc] lemma prodLift_snd [HasBinaryProducts V] {X A B : VCat}
    (f : X ⟶ A) (g : X ⟶ B) : prodLift f g ≫ prodSnd A B = g :=
  EnrichedCat.hom_ext (fun _ ↦ rfl) fun _ _ ↦ (Category.comp_id _).trans (prod.lift_snd _ _)

/-- Enriched-functor composition form of `prodLift_snd`. -/
@[simp] lemma prodLift_comp_snd [HasBinaryProducts V] {X A B : VCat} (f : X ⟶ A) (g : X ⟶ B) :
    (prodLift f g).comp V (prodSnd A B) = g := prodLift_snd f g

/-- Extensionality for morphisms into `prodVCat A B`. -/
lemma prod_hom_ext [HasBinaryProducts V] {X A B : VCat} {h k : X ⟶ prodVCat A B}
    (h₁ : h ≫ prodFst A B = k ≫ prodFst A B) (h₂ : h ≫ prodSnd A B = k ≫ prodSnd A B) : h = k := by
  have hx (x : X) : (h.obj x : A × B) = (k.obj x : A × B) :=
    Prod.ext (congr_obj h₁ x) (congr_obj h₂ x)
  exact EnrichedCat.hom_ext hx fun x y ↦ prod.hom_ext
    (hom_ext_proj _ _ (eqToHom_map (prodFst A B) (hx x) (hx y)) (congr_map h₁ x y))
    (hom_ext_proj _ _ (eqToHom_map (prodSnd A B) (hx x) (hx y)) (congr_map h₂ x y))

/-- The binary fan `(prodFst A B, prodSnd A B)` is a limit cone in `EnrichedCat V`. -/
noncomputable def prodIsLimit [HasBinaryProducts V] (A B : VCat) :
    IsLimit (BinaryFan.mk (prodFst A B) (prodSnd A B)) :=
  BinaryFan.IsLimit.mk _ (fun f g ↦ prodLift f g) (fun f g ↦ prodLift_fst f g)
    (fun f g ↦ prodLift_snd f g) fun f g _ hm₁ hm₂ ↦
      prod_hom_ext (hm₁.trans (prodLift_fst f g).symm) (hm₂.trans (prodLift_snd f g).symm)

/-- Binary product witness in `EnrichedCat V`. -/
instance hasBinaryProduct [HasBinaryProducts V] (A B : VCat) : HasBinaryProduct A B :=
  HasLimit.mk ⟨BinaryFan.mk (prodFst A B) (prodSnd A B), prodIsLimit A B⟩

/-- `EnrichedCat V` has all binary products when `V` has binary products. -/
instance hasBinaryProducts [HasBinaryProducts V] : HasBinaryProducts VCat :=
  hasBinaryProducts_of_hasLimit_pair VCat

/-- Canonical isomorphism between `prodVCat A B` and `A ⨯ B` in `EnrichedCat V`. -/
noncomputable def prodVCatIsoProd [HasBinaryProducts V] (A B : VCat) : prodVCat A B ≅ A ⨯ B :=
  IsLimit.conePointUniqueUpToIso (prodIsLimit A B) (limit.isLimit (pair A B))

/-- Composing `prodLift f g` with `(prodVCatIsoProd A B).hom` gives `prod.lift f g`. -/
@[grind =, reassoc] lemma prodLift_comp_prodVCatIsoProd_hom [HasBinaryProducts V]
    {X A B : VCat} (f : X ⟶ A) (g : X ⟶ B) :
    prodLift f g ≫ (prodVCatIsoProd A B).hom = prod.lift f g := by
  refine prod.hom_ext ?_ ?_ <;> rw [Category.assoc]
  · rw [prod.lift_fst]; exact (congrArg (prodLift f g ≫ ·) (IsLimit.conePointUniqueUpToIso_hom_comp
      (prodIsLimit A B) (limit.isLimit (pair A B)) ⟨WalkingPair.left⟩)).trans (prodLift_fst f g)
  · rw [prod.lift_snd]; exact (congrArg (prodLift f g ≫ ·) (IsLimit.conePointUniqueUpToIso_hom_comp
      (prodIsLimit A B) (limit.isLimit (pair A B)) ⟨WalkingPair.right⟩)).trans (prodLift_snd f g)

/-- Enriched-functor composition form of `prodLift_comp_prodVCatIsoProd_hom`. -/
@[simp] lemma prodLift_comp_prodVCatIsoProd_hom' [HasBinaryProducts V] {X A B : VCat}
    (f : X ⟶ A) (g : X ⟶ B) : (prodLift f g).comp V (prodVCatIsoProd A B).hom = prod.lift f g :=
  prodLift_comp_prodVCatIsoProd_hom f g

/-- Objects of the pullback of `f` and `g`, given by pairs with equal images in `C`. -/
inductive PullbackVCatObj {A B C : Type u} [EnrichedCategory V A] [EnrichedCategory V B]
    [EnrichedCategory V C] (f : EnrichedFunctor V A C) (g : EnrichedFunctor V B C) : Type u
  | /-- Construct a pullback object from factor objects and an image equality. -/
    mk (fst : A) (snd : B) (eq : f.obj fst = g.obj snd)
section PullbackObjAPI
variable {A B C : Type u} [EnrichedCategory V A] [EnrichedCategory V B] [EnrichedCategory V C]
  {f : EnrichedFunctor V A C} {g : EnrichedFunctor V B C}
/-- First component of an object in `PullbackVCatObj f g`. -/
abbrev PullbackVCatObj.fst (x : PullbackVCatObj f g) : A := x.1

/-- Second component of an object in `PullbackVCatObj f g`. -/
abbrev PullbackVCatObj.snd (x : PullbackVCatObj f g) : B := x.2

/-- Image equality in `C` for `x : PullbackVCatObj f g`. -/
lemma PullbackVCatObj.eq (x : PullbackVCatObj f g) : f.obj x.fst = g.obj x.snd := x.3

/-- Extensionality for `PullbackVCatObj f g`: equality is determined by `fst` and `snd`. -/
@[ext] lemma PullbackVCatObj.ext {x y : PullbackVCatObj f g} (h₁ : x.fst = y.fst)
    (h₂ : x.snd = y.snd) : x = y := by
  rcases x with ⟨a₁, b₁, _⟩; rcases y with ⟨a₂, b₂, _⟩; subst h₁ h₂; rfl

/-- Equality of target hom-objects used to form hom-object pullbacks in `PullbackVCatObj f g`. -/
lemma pullbackHomEq (x y : PullbackVCatObj f g) :
    (g.obj x.snd ⟶[V] g.obj y.snd) = (f.obj x.fst ⟶[V] f.obj y.fst) :=
  congrArg₂ (· ⟶[V] ·) x.eq.symm y.eq.symm
end PullbackObjAPI
private lemma eId_eqToHom {C : Type u} [EnrichedCategory V C] {c₁ c₂ : C} (h : c₁ = c₂) :
    eId V c₁ ≫ eqToHom (congrArg₂ (· ⟶[V] ·) h h) = eId V c₂ := by subst h; simp

private lemma eqToHom_tensor_eComp {C : Type u} [EnrichedCategory V C] {x₁ y₁ z₁ x₂ y₂ z₂ : C}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂) :
    (eqToHom (congrArg₂ (· ⟶[V] ·) hx hy) ⊗ₘ eqToHom (congrArg₂ (· ⟶[V] ·) hy hz)) ≫
      eComp V x₂ y₂ z₂ = eComp V x₁ y₁ z₁ ≫ eqToHom (congrArg₂ (· ⟶[V] ·) hx hz) := by
  subst hx hy hz; simp

private lemma pullback_id_condition {A B C : Type u} [EnrichedCategory V A] [EnrichedCategory V B]
    [EnrichedCategory V C] {f : EnrichedFunctor V A C} {g : EnrichedFunctor V B C}
    (x : PullbackVCatObj f g) : eId V x.fst ≫ f.map x.fst x.fst =
      eId V x.snd ≫ g.map x.snd x.snd ≫ eqToHom (pullbackHomEq x x) := by
  rw [f.map_id, ← Category.assoc, g.map_id, eId_eqToHom x.eq.symm]

private lemma pullback_comp_condition [HasPullbacks V]
    {A B C : Type u} [EnrichedCategory V A] [EnrichedCategory V B] [EnrichedCategory V C]
    {f : EnrichedFunctor V A C} {g : EnrichedFunctor V B C} (x y z : PullbackVCatObj f g) :
    ((pullback.fst (f.map x.fst y.fst) (g.map x.snd y.snd ≫ eqToHom (pullbackHomEq x y)) ⊗ₘ
        pullback.fst (f.map y.fst z.fst) (g.map y.snd z.snd ≫ eqToHom (pullbackHomEq y z))) ≫
      eComp V x.fst y.fst z.fst) ≫ f.map x.fst z.fst =
    ((pullback.snd (f.map x.fst y.fst) (g.map x.snd y.snd ≫ eqToHom (pullbackHomEq x y)) ⊗ₘ
        pullback.snd (f.map y.fst z.fst) (g.map y.snd z.snd ≫ eqToHom (pullbackHomEq y z))) ≫
      eComp V x.snd y.snd z.snd) ≫ (g.map x.snd z.snd ≫ eqToHom (pullbackHomEq x z)) := by
  rw [Category.assoc, f.map_comp, tensorHom_comp_tensorHom_assoc,
    pullback.condition, pullback.condition,
    Category.assoc, ← Category.assoc (eComp V x.snd y.snd z.snd), g.map_comp,
    Category.assoc, ← eqToHom_tensor_eComp x.eq.symm y.eq.symm z.eq.symm,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc]

/-- Enriched category structure on `PullbackVCatObj f g` with pullback hom-objects in `V`. -/
noncomputable instance instEnrichedCategoryPullback [HasPullbacks V]
    {A B C : Type u} [EnrichedCategory V A] [EnrichedCategory V B] [EnrichedCategory V C]
    (f : EnrichedFunctor V A C) (g : EnrichedFunctor V B C) :
    EnrichedCategory V (PullbackVCatObj f g) where
  Hom x y := pullback (f.map x.fst y.fst) (g.map x.snd y.snd ≫ eqToHom (pullbackHomEq x y))
  id x := pullback.lift (eId V x.fst) (eId V x.snd) (by exact pullback_id_condition x)
  comp x y z := pullback.lift
    ((pullback.fst _ _ ⊗ₘ pullback.fst _ _) ≫ eComp V x.fst y.fst z.fst)
    ((pullback.snd _ _ ⊗ₘ pullback.snd _ _) ≫ eComp V x.snd y.snd z.snd)
    (by exact pullback_comp_condition x y z)
  id_comp _ _ := by
    exact pullback.hom_ext (lift_id_comp (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _))
      (lift_id_comp (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _))
  comp_id _ _ := by
    exact pullback.hom_ext (lift_comp_id (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _))
      (lift_comp_id (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _))
  assoc _ _ _ _ := by
    exact pullback.hom_ext
      (lift_assoc (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _)
        (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _))
      (lift_assoc (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _)
        (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _))

private lemma pullback_eId [HasPullbacks V]
    {A B C : Type u} [EnrichedCategory V A] [EnrichedCategory V B] [EnrichedCategory V C]
    {f : EnrichedFunctor V A C} {g : EnrichedFunctor V B C} (x : PullbackVCatObj f g) :
    eId V x = pullback.lift (eId V x.fst) (eId V x.snd) (by exact pullback_id_condition x) := rfl

private lemma pullback_eComp [HasPullbacks V]
    {A B C : Type u} [EnrichedCategory V A] [EnrichedCategory V B] [EnrichedCategory V C]
    {f : EnrichedFunctor V A C} {g : EnrichedFunctor V B C} (x y z : PullbackVCatObj f g) :
    eComp V x y z = pullback.lift
      ((pullback.fst _ _ ⊗ₘ pullback.fst _ _) ≫ eComp V x.fst y.fst z.fst)
      ((pullback.snd _ _ ⊗ₘ pullback.snd _ _) ≫ eComp V x.snd y.snd z.snd)
      (by exact pullback_comp_condition x y z) := rfl

/-- The explicit pullback `V`-category of `f : A ⟶ C` and `g : B ⟶ C` in `EnrichedCat V`. -/
noncomputable def pullbackVCat [HasPullbacks V] {A B C : VCat} (f : A ⟶ C) (g : B ⟶ C) : VCat :=
  EnrichedCat.of V (PullbackVCatObj f g)

/-- The first projection `pullbackVCat f g ⟶ A` in `EnrichedCat V`. -/
@[simps! obj map] noncomputable def pullbackFst [HasPullbacks V] {A B C : VCat}
    (f : A ⟶ C) (g : B ⟶ C) : pullbackVCat f g ⟶ A :=
  (EnrichedFunctor.mk (·.fst) (fun x y ↦ pullback.fst (f.map x.fst y.fst)
      (g.map x.snd y.snd ≫ eqToHom (pullbackHomEq x y)))
    (fun x ↦ by exact (congrArg (· ≫ _) (pullback_eId x)).trans (pullback.lift_fst _ _ _))
    (fun x y z ↦ by exact (congrArg (· ≫ _) (pullback_eComp x y z)).trans (pullback.lift_fst _ _ _))
    : EnrichedFunctor V (PullbackVCatObj f g) A)

/-- The second projection `pullbackVCat f g ⟶ B` in `EnrichedCat V`. -/
@[simps! obj map] noncomputable def pullbackSnd [HasPullbacks V] {A B C : VCat}
    (f : A ⟶ C) (g : B ⟶ C) : pullbackVCat f g ⟶ B :=
  (EnrichedFunctor.mk (·.snd) (fun x y ↦ pullback.snd (f.map x.fst y.fst)
      (g.map x.snd y.snd ≫ eqToHom (pullbackHomEq x y)))
    (fun x ↦ by exact (congrArg (· ≫ _) (pullback_eId x)).trans (pullback.lift_snd _ _ _))
    (fun x y z ↦ by exact (congrArg (· ≫ _) (pullback_eComp x y z)).trans (pullback.lift_snd _ _ _))
    : EnrichedFunctor V (PullbackVCatObj f g) B)

/-- Universal lift into `pullbackVCat f g` from a commutative square `h₁ ≫ f = h₂ ≫ g`. -/
@[simps! obj map] noncomputable def pullbackLift [HasPullbacks V] {X A B C : VCat}
    {f : A ⟶ C} {g : B ⟶ C} (h₁ : X ⟶ A) (h₂ : X ⟶ B) (w : h₁ ≫ f = h₂ ≫ g) :
    X ⟶ pullbackVCat f g :=
  (EnrichedFunctor.mk (fun x ↦ ⟨h₁.obj x, h₂.obj x, congr_obj w x⟩)
    (fun x y ↦ pullback.lift (h₁.map x y) (h₂.map x y)
      ((congr_map w x y).trans (Category.assoc _ _ _)))
    (fun x ↦
      let p : PullbackVCatObj f g := ⟨h₁.obj x, h₂.obj x, congr_obj w x⟩
      pullback.hom_ext
        ((Category.assoc _ _ _).trans ((congrArg (eId V x ≫ ·) (pullback.lift_fst _ _ _)).trans
          ((h₁.map_id x).trans ((pullbackFst f g).map_id p).symm)))
        ((Category.assoc _ _ _).trans ((congrArg (eId V x ≫ ·) (pullback.lift_snd _ _ _)).trans
          ((h₂.map_id x).trans ((pullbackSnd f g).map_id p).symm))))
    (fun x y z ↦ by
      exact pullback.hom_ext
        (lift_map_comp h₁ x y z (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _)
          (pullback.lift_fst _ _ _)
          ((congrArg (· ≫ _) (pullback_eComp _ _ _)).trans (pullback.lift_fst _ _ _)))
        (lift_map_comp h₂ x y z (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _)
          (pullback.lift_snd _ _ _)
          ((congrArg (· ≫ _) (pullback_eComp _ _ _)).trans (pullback.lift_snd _ _ _)))) :
    EnrichedFunctor V X (PullbackVCatObj f g))

/-- Composing `pullbackLift h₁ h₂ w` with `pullbackFst f g` recovers `h₁`. -/
@[grind =, reassoc] lemma pullbackLift_fst [HasPullbacks V] {X A B C : VCat}
    {f : A ⟶ C} {g : B ⟶ C} (h₁ : X ⟶ A) (h₂ : X ⟶ B) (w : h₁ ≫ f = h₂ ≫ g) :
    pullbackLift h₁ h₂ w ≫ pullbackFst f g = h₁ :=
  EnrichedCat.hom_ext (fun _ ↦ rfl) fun _ _ ↦ (Category.comp_id _).trans (pullback.lift_fst _ _ _)

/-- Enriched-functor composition form of `pullbackLift_fst`. -/
@[simp] lemma pullbackLift_comp_fst [HasPullbacks V] {X A B C : VCat} {f : A ⟶ C} {g : B ⟶ C}
    (h₁ : X ⟶ A) (h₂ : X ⟶ B) (w : h₁ ≫ f = h₂ ≫ g) :
    (pullbackLift h₁ h₂ w).comp V (pullbackFst f g) = h₁ := pullbackLift_fst h₁ h₂ w

/-- Composing `pullbackLift h₁ h₂ w` with `pullbackSnd f g` recovers `h₂`. -/
@[grind =, reassoc] lemma pullbackLift_snd [HasPullbacks V] {X A B C : VCat}
    {f : A ⟶ C} {g : B ⟶ C} (h₁ : X ⟶ A) (h₂ : X ⟶ B) (w : h₁ ≫ f = h₂ ≫ g) :
    pullbackLift h₁ h₂ w ≫ pullbackSnd f g = h₂ :=
  EnrichedCat.hom_ext (fun _ ↦ rfl) fun _ _ ↦ (Category.comp_id _).trans (pullback.lift_snd _ _ _)

/-- Enriched-functor composition form of `pullbackLift_snd`. -/
@[simp] lemma pullbackLift_comp_snd [HasPullbacks V] {X A B C : VCat} {f : A ⟶ C} {g : B ⟶ C}
    (h₁ : X ⟶ A) (h₂ : X ⟶ B) (w : h₁ ≫ f = h₂ ≫ g) :
    (pullbackLift h₁ h₂ w).comp V (pullbackSnd f g) = h₂ := pullbackLift_snd h₁ h₂ w

/-- Extensionality for morphisms into `pullbackVCat f g`. -/
lemma pullback_hom_ext [HasPullbacks V] {X A B C : VCat} {f : A ⟶ C} {g : B ⟶ C}
    {h k : X ⟶ pullbackVCat f g} (h₁ : h ≫ pullbackFst f g = k ≫ pullbackFst f g)
    (h₂ : h ≫ pullbackSnd f g = k ≫ pullbackSnd f g) : h = k := by
  have hx (x : X) : (h.obj x : PullbackVCatObj f g) = (k.obj x : PullbackVCatObj f g) :=
    PullbackVCatObj.ext (congr_obj h₁ x) (congr_obj h₂ x)
  exact EnrichedCat.hom_ext hx fun x y ↦ pullback.hom_ext
    (hom_ext_proj _ _ (eqToHom_map (pullbackFst f g) (hx x) (hx y)) (congr_map h₁ x y))
    (hom_ext_proj _ _ (eqToHom_map (pullbackSnd f g) (hx x) (hx y)) (congr_map h₂ x y))

/-- The pullback cone `(pullbackFst f g, pullbackSnd f g)` is a limit cone in `EnrichedCat V`. -/
noncomputable def pullbackIsLimit [HasPullbacks V] {A B C : VCat} (f : A ⟶ C) (g : B ⟶ C) :
    IsLimit (PullbackCone.mk (pullbackFst f g) (pullbackSnd f g)
      (EnrichedCat.hom_ext (fun x : PullbackVCatObj f g ↦ x.eq.symm)
        (fun _ _ ↦ (Category.assoc _ _ _).trans pullback.condition.symm)).symm) :=
  PullbackCone.IsLimit.mk _ (fun s ↦ pullbackLift s.fst s.snd s.condition)
    (fun s ↦ pullbackLift_fst s.fst s.snd s.condition)
    (fun s ↦ pullbackLift_snd s.fst s.snd s.condition) fun s _ hm₁ hm₂ ↦
      pullback_hom_ext (hm₁.trans (pullbackLift_fst s.fst s.snd s.condition).symm)
        (hm₂.trans (pullbackLift_snd s.fst s.snd s.condition).symm)

/-- `(pullbackFst f g, pullbackSnd f g)` forms a pullback square in `EnrichedCat V`. -/
theorem pullbackIsPullback [HasPullbacks V] {A B C : VCat} (f : A ⟶ C) (g : B ⟶ C) :
    IsPullback (pullbackFst f g) (pullbackSnd f g) f g := .of_isLimit (pullbackIsLimit f g)

/-- Pullback witness in `EnrichedCat V`. -/
instance hasPullback [HasPullbacks V] {A B C : VCat} (f : A ⟶ C) (g : B ⟶ C) : HasPullback f g :=
  ⟨⟨⟨_, pullbackIsLimit f g⟩⟩⟩

/-- `EnrichedCat V` has all pullbacks when `V` has pullbacks. -/
instance hasPullbacks [HasPullbacks V] : HasPullbacks VCat := hasPullbacks_of_hasLimit_cospan _

/-- `EnrichedCat V` has all finite limits whenever `V` has a terminal object and pullbacks. -/
instance instHasFiniteLimits [HasTerminal V] [HasPullbacks V] : HasFiniteLimits VCat :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks

/-- `isLocallyIn S` is stable under base change in `EnrichedCat V` when `S` is in `V`. -/
instance instIsStableUnderBaseChangeIsLocallyIn [HasPullbacks V] (S : MorphismProperty V)
    [S.IsStableUnderBaseChange] : (isLocallyIn S : MorphismProperty VCat).IsStableUnderBaseChange :=
  MorphismProperty.IsStableUnderBaseChange.of_forall_exists_isPullback
    (fun f g _ hg ↦ ⟨pullbackVCat f g, pullbackFst f g, pullbackSnd f g,
      pullbackIsPullback f g, fun (x y : PullbackVCatObj f g) ↦
        MorphismProperty.pullback_fst (P := S) (f.map x.fst y.fst)
          (g.map x.snd y.snd ≫ eqToHom (pullbackHomEq x y))
          ((S.cancel_right_of_respectsIso (g.map x.snd y.snd) _).2 (hg x.snd y.snd))⟩)

/-- `surjectiveOnObj` is preserved by pullback along any `V`-functor (`pullbackSnd`). -/
theorem surjectiveOnObj_pullbackSnd [HasPullbacks V] {A B C : VCat} (f : A ⟶ B) (g : C ⟶ B)
    (hf : surjectiveOnObj f) : surjectiveOnObj (pullbackSnd f g) :=
  fun c ↦ let ⟨a, ha⟩ := hf (g.obj c); ⟨⟨a, c, ha⟩, rfl⟩

/-- `surjectiveOnObj` is preserved by pullback along any `V`-functor (`pullbackFst`). -/
theorem surjectiveOnObj_pullbackFst [HasPullbacks V] {A B C : VCat} (f : A ⟶ B) (g : C ⟶ B)
    (hg : surjectiveOnObj g) : surjectiveOnObj (pullbackFst f g) :=
  fun a ↦ let ⟨c, hc⟩ := hg (f.obj a); ⟨⟨a, c, hc.symm⟩, rfl⟩

/-- `bijectiveOnObj` is preserved by pullback along any `V`-functor (`pullbackSnd`). -/
theorem bijectiveOnObj_pullbackSnd [HasPullbacks V] {A B C : VCat} (f : A ⟶ B) (g : C ⟶ B)
    (hf : bijectiveOnObj f) : bijectiveOnObj (pullbackSnd f g) := by
  refine ⟨?_, surjectiveOnObj_pullbackSnd f g hf.2⟩
  rintro ⟨a₁, c₁, h₁⟩ ⟨a₂, c₂, h₂⟩ (hc : c₁ = c₂)
  subst hc; obtain rfl : a₁ = a₂ := hf.1 (h₁.trans h₂.symm); rfl

/-- `bijectiveOnObj` is preserved by pullback along any `V`-functor (`pullbackFst`). -/
theorem bijectiveOnObj_pullbackFst [HasPullbacks V] {A B C : VCat} (f : A ⟶ B) (g : C ⟶ B)
    (hg : bijectiveOnObj g) : bijectiveOnObj (pullbackFst f g) := by
  refine ⟨?_, surjectiveOnObj_pullbackFst f g hg.2⟩
  rintro ⟨a₁, c₁, h₁⟩ ⟨a₂, c₂, h₂⟩ (ha : a₁ = a₂)
  subst ha; obtain rfl : c₁ = c₂ := hg.1 (h₁.symm.trans h₂); rfl
end CategoryTheory.EnrichedCat
