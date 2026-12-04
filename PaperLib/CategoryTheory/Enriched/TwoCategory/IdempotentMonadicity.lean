module

public import PaperLib.CategoryTheory.Enriched.Monad.EilenbergMoore
public import PaperLib.CategoryTheory.HigherCategory.HigherDimensional.Monad.EilenbergMoore
public import PaperLib.CategoryTheory.Monad.Idempotent.Basic
public import Mathlib.CategoryTheory.Bicategory.CatEnriched
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import TauCeti.CategoryTheory.Enriched.EnrichedCat

import Mathlib.Tactic.TFAE

/-!
# Enriched 2-Categories, Eilenberg–Moore & Kleisli Duality, and Idempotent Enriched Monadicity

Building on `PaperLib.CategoryTheory.Enriched.Monad.EilenbergMoore`,
`PaperLib.CategoryTheory.HigherCategory.HigherDimensional.Monad.EilenbergMoore`, and
`PaperLib.CategoryTheory.Monad.Idempotent.Basic`, this module develops the formal 2-categorical
and `Cat`-enriched theory of monads and idempotent enriched monads under standard Lean axioms
(Kelly 1982, §§1.2, 3.7–3.10; Street 1972, §§1–3; Borceux 1994, Vol. 2, §4.2 & §6.7; Lack 2010):

1. **Enriched 2-categories and `Cat`-enrichment**:
   `EnrichedTwoCategory`, `EnrichedTwoCategory.toCatEnrichedOrdinaryCategory`,
   `Bicategory.Opposite.strict`, and instances on `Cat`, `EnrichedCat V`, `CatEnriched C`,
   `CatEnrichedOrdinary C`, and `Kᵒᵖ`.
2. **Eilenberg–Moore objects and strict monadicity**:
   `EnrichedTwoCategory.HasEilenbergMooreObject`, `EnrichedMonad.toEnrichedCatMonad`,
   `EnrichedMonad.ofEnrichedCatMonad`, `EnrichedMonad.enrichedCatAlgebra`,
   `EnrichedMonad.isStrictEM_enrichedCatAlgebra`,
   `EnrichedMonad.hasEilenbergMooreObject_enrichedCat`.
3. **Kleisli duality in `Kᵒᵖ`**:
   `Bicategory.Monad.opMonad`, `Bicategory.Monad.KleisliAlgebra`,
   `Bicategory.Monad.IsKleisliObject`,
   `Bicategory.Monad.isKleisliObject_iff_isEilenbergMoore_op`,
   `EnrichedTwoCategory.HasKleisliObject`, `EnrichedTwoCategory.HasKleisliObject.exists_adj`.
4. **Idempotent enriched monads**:
   `EnrichedMonad.IsIdempotentEnrichedMonad`, `EnrichedMonad.isIdempotentEnrichedMonad_tfae`,
   `EnrichedMonad.isFullyFaithful_forgetEnrichedFunctor_iff_isIdempotent`,
   `EnrichedMonad.LocalEnrichedSubcategory`, `EnrichedMonad.localReflectorEnrichedAdjunction`,
   `EnrichedMonad.algebraEquivLocalEnrichedSubcategory`, and separating witnesses on `Type 0`
   (`EnrichedMonad.boolWriterEnrichedMonad`,
   `EnrichedMonad.not_isIdempotentEnrichedMonad_boolWriter`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory

universe w w' v v' u u' u₁ u₂

/-! ### Enriched 2-Categories and the `Cat`-Enrichment Bridge -/

section EnrichedTwoCategory

open CategoryTheory.Bicategory
open scoped CategoryTheory.Bicategory

/-- A strict 2-category (`EnrichedTwoCategory K`): a bicategory whose 1-cell composition is
strictly associative and unital with `eqToIso` coherence isomorphisms. -/
class EnrichedTwoCategory (K : Type u) extends Bicategory.{w, v} K, Bicategory.Strict K

/-- Package a bicategory equipped with `[Bicategory.Strict K]` as an `EnrichedTwoCategory K`. -/
@[instance_reducible]
def EnrichedTwoCategory.ofStrict (K : Type u) [Bicategory.{w, v} K] [Bicategory.Strict K] :
    EnrichedTwoCategory.{w, v} K where

/-- `Cat.{v, u}` is an `EnrichedTwoCategory`. -/
instance EnrichedTwoCategory.instCat : EnrichedTwoCategory Cat.{v, u} :=
  EnrichedTwoCategory.ofStrict Cat.{v, u}

/-- `EnrichedCat.{w, v, u} V` is an `EnrichedTwoCategory` for any monoidal category `V`. -/
instance EnrichedTwoCategory.instEnrichedCat (V : Type v) [Category.{w} V] [MonoidalCategory V] :
    EnrichedTwoCategory (EnrichedCat.{w, v, u} V) :=
  EnrichedTwoCategory.ofStrict (EnrichedCat.{w, v, u} V)

/-- `CatEnriched C` is an `EnrichedTwoCategory` for any `Cat`-enriched category `C`. -/
instance EnrichedTwoCategory.instCatEnriched (C : Type u) [EnrichedCategory Cat.{v', u'} C] :
    EnrichedTwoCategory (CatEnriched C) :=
  EnrichedTwoCategory.ofStrict (CatEnriched C)

/-- `CatEnrichedOrdinary C` is an `EnrichedTwoCategory` for any `Cat`-enriched ordinary category
`C`. -/
instance EnrichedTwoCategory.instCatEnrichedOrdinary (C : Type u) [Category.{v} C]
    [EnrichedOrdinaryCategory Cat.{v', u'} C] :
    EnrichedTwoCategory (CatEnrichedOrdinary C) :=
  EnrichedTwoCategory.ofStrict (CatEnrichedOrdinary C)

private lemma hom2_ext {B : Type u} [Bicategory.{w, v} B] {a b : Bᵒᵖ} {f g : a ⟶ b}
    {η θ : f ⟶ g} (h : η.unop2 = θ.unop2) : η = θ := by
  cases η; cases θ; cases h; rfl

private lemma unop2_eqToIso_hom {B : Type u} [Bicategory.{w, v} B] {a b : Bᵒᵖ} {f g : a ⟶ b}
    (h : f = g) :
    Bicategory.Opposite.Hom2.unop2 (eqToIso h).hom = eqToHom (congrArg Quiver.Hom.unop h) := by
  cases h; rfl

/-- If `K` is a strict bicategory, then its 1-cell opposite `Kᵒᵖ` is also a strict bicategory. -/
theorem Bicategory.Opposite.strict (K : Type u) [Bicategory.{w, v} K] [Bicategory.Strict K] :
    Bicategory.Strict Kᵒᵖ where
  id_comp {_ _} f := Quiver.Hom.unop_inj (Bicategory.Strict.comp_id f.unop)
  comp_id {_ _} f := Quiver.Hom.unop_inj (Bicategory.Strict.id_comp f.unop)
  assoc {_ _ _ _} f g h := Quiver.Hom.unop_inj (Bicategory.Strict.assoc h.unop g.unop f.unop).symm
  leftUnitor_eqToIso {_ _} f := Iso.ext <| hom2_ext <|
    (congrArg Iso.hom (Bicategory.Strict.rightUnitor_eqToIso f.unop)).trans
      (unop2_eqToIso_hom _).symm
  rightUnitor_eqToIso {_ _} f := Iso.ext <| hom2_ext <|
    (congrArg Iso.hom (Bicategory.Strict.leftUnitor_eqToIso f.unop)).trans
      (unop2_eqToIso_hom _).symm
  associator_eqToIso {_ _ _ _} f g h := Iso.ext <| hom2_ext <|
    (congrArg Iso.inv (Bicategory.Strict.associator_eqToIso h.unop g.unop f.unop)).trans
      (unop2_eqToIso_hom _).symm

/-- The 1-cell opposite `Kᵒᵖ` of any `EnrichedTwoCategory K` is an `EnrichedTwoCategory`. -/
instance EnrichedTwoCategory.instOpposite (K : Type u) [EnrichedTwoCategory.{w, v} K] :
    EnrichedTwoCategory.{w, v} Kᵒᵖ :=
  @EnrichedTwoCategory.ofStrict Kᵒᵖ _ (Bicategory.Opposite.strict K)

/-- Horizontal composition bifunctor `(a ⟶ b) × (b ⟶ c) ⥤ (a ⟶ c)` in a bicategory `K`. -/
@[simps]
def EnrichedTwoCategory.hcompFunctor {K : Type u} [Bicategory.{w, v} K] (a b c : K) :
    (a ⟶ b) × (b ⟶ c) ⥤ (a ⟶ c) where
  obj fg := fg.1 ≫ fg.2
  map {fg fg'} ηθ := ηθ.1 ▷ fg.2 ≫ fg'.1 ◁ ηθ.2
  map_id fg := by simp
  map_comp {fg₁ fg₂ fg₃} ηθ₁ ηθ₂ := by
    dsimp
    rw [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc, Category.assoc,
      ← Category.assoc (ηθ₂.1 ▷ fg₁.2), ← whisker_exchange, Category.assoc]

private lemma heq_of_eqToHom_conj {C : Type u₁} [Category.{v'} C] {a a' b b' : C}
    (ha : a = a') (hb : b = b') (u : a' ⟶ b') :
    HEq (eqToHom ha ≫ u ≫ eqToHom hb.symm) u := by
  subst ha; subst hb; simp

private lemma eq_eqToHom_conj_of_comp {C : Type u₁} [Category.{v'} C] {a a' b b' : C}
    (ha : a = a') (hb : b = b') (u : a ⟶ b) (v : a' ⟶ b')
    (h : u ≫ eqToHom hb = eqToHom ha ≫ v) :
    u = eqToHom ha ≫ v ≫ eqToHom hb.symm := by
  subst ha; subst hb; simpa using h

/-- Every `EnrichedTwoCategory K` canonically equips `(StrictBicategory.category K)` with the
structure of a `Cat`-enriched ordinary category. -/
@[instance_reducible]
def EnrichedTwoCategory.toCatEnrichedOrdinaryCategory (K : Type u)
    [EnrichedTwoCategory.{w, v} K] :
    @EnrichedOrdinaryCategory Cat.{w, v} _ _ K (StrictBicategory.category K) :=
  let ec : EnrichedCategory Cat.{w, v} K :=
    { Hom X Y := Cat.of (X ⟶ Y)
      id X := ((Functor.const Cat.chosenTerminal.{w, v}).obj (𝟙 X)).toCatHom
      comp X Y Z := (EnrichedTwoCategory.hcompFunctor X Y Z).toCatHom
      id_comp X Y := Cat.Hom.ext <| Functor.hext
        (fun f ↦ Bicategory.Strict.id_comp f)
        (fun {f g} η ↦ by
          let f₀ : X ⟶ Y := f; let g₀ : X ⟶ Y := g; let η₀ : f₀ ⟶ g₀ := η
          have h0 : 𝟙 (𝟙 X) ▷ f₀ ≫ 𝟙 X ◁ η₀ = 𝟙 X ◁ η₀ :=
            (congrArg (· ≫ 𝟙 X ◁ η₀) (Bicategory.id_whiskerRight (𝟙 X) f₀)).trans
              (Category.id_comp (𝟙 X ◁ η₀))
          have hnat : 𝟙 X ◁ η₀ ≫ eqToHom (Bicategory.Strict.id_comp g₀) =
              eqToHom (Bicategory.Strict.id_comp f₀) ≫ η₀ :=
            (congrArg (𝟙 X ◁ η₀ ≫ ·)
              (congrArg Iso.hom (Bicategory.Strict.leftUnitor_eqToIso g₀)).symm).trans <|
              (leftUnitor_naturality η₀).trans
                (congrArg (· ≫ η₀) (congrArg Iso.hom (Bicategory.Strict.leftUnitor_eqToIso f₀)))
          have h1 := h0.trans (eq_eqToHom_conj_of_comp _ _ _ _ hnat)
          exact HEq.trans (heq_of_eq h1)
            (heq_of_eqToHom_conj (Bicategory.Strict.id_comp f₀)
              (Bicategory.Strict.id_comp g₀) η₀))
      comp_id X Y := Cat.Hom.ext <| Functor.hext
        (fun f ↦ Bicategory.Strict.comp_id f)
        (fun {f g} η ↦ by
          let f₀ : X ⟶ Y := f; let g₀ : X ⟶ Y := g; let η₀ : f₀ ⟶ g₀ := η
          have h0 : η₀ ▷ 𝟙 Y ≫ g₀ ◁ 𝟙 (𝟙 Y) = η₀ ▷ 𝟙 Y :=
            (congrArg (η₀ ▷ 𝟙 Y ≫ ·) (Bicategory.whiskerLeft_id g₀ (𝟙 Y))).trans
              (Category.comp_id (η₀ ▷ 𝟙 Y))
          have hnat : η₀ ▷ 𝟙 Y ≫ eqToHom (Bicategory.Strict.comp_id g₀) =
              eqToHom (Bicategory.Strict.comp_id f₀) ≫ η₀ :=
            (congrArg (η₀ ▷ 𝟙 Y ≫ ·)
              (congrArg Iso.hom (Bicategory.Strict.rightUnitor_eqToIso g₀)).symm).trans <|
              (rightUnitor_naturality η₀).trans
                (congrArg (· ≫ η₀) (congrArg Iso.hom (Bicategory.Strict.rightUnitor_eqToIso f₀)))
          have h1 := h0.trans (eq_eqToHom_conj_of_comp _ _ _ _ hnat)
          exact HEq.trans (heq_of_eq h1)
            (heq_of_eqToHom_conj (Bicategory.Strict.comp_id f₀)
              (Bicategory.Strict.comp_id g₀) η₀))
      assoc W X Y Z := Cat.Hom.ext <| Functor.hext
        (fun fgh ↦ Bicategory.Strict.assoc fgh.1 fgh.2.1 fgh.2.2)
        (fun {fgh fgh'} ηθκ ↦ by
          let f : W ⟶ X := fgh.1; let g : X ⟶ Y := fgh.2.1; let h : Y ⟶ Z := fgh.2.2
          let f' : W ⟶ X := fgh'.1; let g' : X ⟶ Y := fgh'.2.1; let h' : Y ⟶ Z := fgh'.2.2
          let η : f ⟶ f' := ηθκ.1; let θ : g ⟶ g' := ηθκ.2.1; let κ : h ⟶ h' := ηθκ.2.2
          have hbicat : ((η ▷ g ≫ f' ◁ θ) ▷ h ≫ (f' ≫ g') ◁ κ) ≫ (α_ f' g' h').hom =
              (α_ f g h).hom ≫ (η ▷ (g ≫ h) ≫ f' ◁ (θ ▷ h ≫ g' ◁ κ)) := by
            bicategory
          have hnat : ((η ▷ g ≫ f' ◁ θ) ▷ h ≫ (f' ≫ g') ◁ κ) ≫
              eqToHom (Bicategory.Strict.assoc f' g' h') =
              eqToHom (Bicategory.Strict.assoc f g h) ≫
                (η ▷ (g ≫ h) ≫ f' ◁ (θ ▷ h ≫ g' ◁ κ)) :=
            (congrArg (_ ≫ ·)
              (congrArg Iso.hom (Bicategory.Strict.associator_eqToIso f' g' h')).symm).trans <|
              hbicat.trans
                (congrArg (· ≫ _)
                  (congrArg Iso.hom (Bicategory.Strict.associator_eqToIso f g h)))
          have hα := eq_eqToHom_conj_of_comp _ _ _ _ hnat
          exact HEq.trans (heq_of_eq hα)
            (heq_of_eqToHom_conj (Bicategory.Strict.assoc f g h)
              (Bicategory.Strict.assoc f' g' h') _)) }
  let e (X Y : K) : (Cat.chosenTerminal.{w, v} ⟶ Cat.of (X ⟶ Y)) ≃ (X ⟶ Y) :=
    (Cat.Hom.equivFunctor Cat.chosenTerminal.{w, v} (Cat.of (X ⟶ Y))).trans
      Cat.fromChosenTerminalEquiv
  @EnrichedOrdinaryCategory.mk Cat.{w, v} _ _ K (StrictBicategory.category K) ec
    (fun {X Y} ↦ (e X Y).symm)
    (fun X ↦ (e X X).symm_apply_eq.mpr rfl)
    (fun {X Y Z} _ _ ↦ (e X Z).symm_apply_eq.mpr rfl)

end EnrichedTwoCategory

/-! ### Eilenberg–Moore Objects in `EnrichedTwoCategory` and Strict Monadicity in `EnrichedCat` -/

section EilenbergMooreObjects

open CategoryTheory.Bicategory
open scoped CategoryTheory.Bicategory

namespace EnrichedTwoCategory

/-- Existence of a universal Eilenberg–Moore object in an `EnrichedTwoCategory K` for an internal
monad `t : a ⟶ a`. -/
class HasEilenbergMooreObject {K : Type u} [EnrichedTwoCategory.{w, v} K] {a : K}
    (t : a ⟶ a) [Bicategory.Monad t] : Prop where
  /-- Existence of an apex `e : K` and a right `t`-algebra `alg` satisfying `IsEilenbergMoore`. -/
  exists_isEilenbergMoore :
    ∃ (e : K) (alg : Bicategory.Monad.RightAlgebra e t), Bicategory.Monad.IsEilenbergMoore alg

/-- Definitional characterization of `HasEilenbergMooreObject t`. -/
theorem hasEilenbergMooreObject_iff {K : Type u} [EnrichedTwoCategory.{w, v} K]
    {a : K} (t : a ⟶ a) [Bicategory.Monad t] :
    HasEilenbergMooreObject t ↔
      ∃ (e : K) (alg : Bicategory.Monad.RightAlgebra e t), Bicategory.Monad.IsEilenbergMoore alg :=
  ⟨fun h ↦ h.exists_isEilenbergMoore, fun h ↦ ⟨h⟩⟩

namespace HasEilenbergMooreObject

variable {K : Type u} [EnrichedTwoCategory.{w, v} K] {a : K} (t : a ⟶ a) [Bicategory.Monad t]
  [HasEilenbergMooreObject t]

/-- Chosen Eilenberg–Moore object `a^t : K` of `t`. -/
noncomputable def emObj : K :=
  (exists_isEilenbergMoore (t := t)).choose

/-- Chosen universal right `t`-algebra on `emObj t`. -/
noncomputable def emAlg : Bicategory.Monad.RightAlgebra (emObj t) t :=
  (exists_isEilenbergMoore (t := t)).choose_spec.choose

/-- `emAlg t` satisfies `Bicategory.Monad.IsEilenbergMoore`. -/
instance instIsEilenbergMooreEmAlg : Bicategory.Monad.IsEilenbergMoore (emAlg t) :=
  (exists_isEilenbergMoore (t := t)).choose_spec.choose_spec

/-- Canonical comparison equivalence `(x ⟶ emObj t) ≌ Bicategory.Monad.RightAlgebra x t` for every
object `x : K`. -/
noncomputable def comparisonEquivalence (x : K) :
    (x ⟶ emObj t) ≌ Bicategory.Monad.RightAlgebra x t :=
  (Bicategory.Monad.emComparison (emAlg t) x).asEquivalence

/-- Street's free `1`-cell `a ⟶ emObj t` associated to `HasEilenbergMooreObject t`. -/
noncomputable def freeHom : a ⟶ emObj t :=
  Bicategory.Monad.IsEilenbergMoore.freeHom (emAlg t)

/-- Street's monadic internal adjunction `freeHom t ⊣ (emAlg t).hom` in `K`. -/
noncomputable def adj : freeHom t ⊣ (emAlg t).hom :=
  Bicategory.Monad.IsEilenbergMoore.adj (emAlg t)

end HasEilenbergMooreObject

/-- Every internal monad `t : C ⟶ C` in `Cat.{v, v}` admits an Eilenberg–Moore object. -/
instance instHasEilenbergMooreObjectCat {C : Cat.{v, v}} (t : C ⟶ C) [Bicategory.Monad t] :
    HasEilenbergMooreObject t :=
  ⟨⟨Cat.of (Bicategory.Monad.toCatMonad t).Algebra, Cat.eilenbergMooreAlgebra t, inferInstance⟩⟩

end EnrichedTwoCategory

namespace EnrichedMonad

section EnrichedCatBridge

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]

/-- Every `T : EnrichedMonad V C` equips `T.toEnrichedFunctor : EnrichedCat.of V C ⟶
EnrichedCat.of V C` with an internal `Bicategory.Monad` structure in `EnrichedCat.{w, v, u} V`. -/
@[instance_reducible]
def toEnrichedCatMonad {C : Type u} [EnrichedCategory.{w} V C] (T : EnrichedMonad V C) :
    Bicategory.Monad (B := EnrichedCat.{w, v, u} V) (a := EnrichedCat.of V C)
      T.toEnrichedFunctor where
  one := T.η.toEnrichedNatTrans
  mul := T.μ.toEnrichedNatTrans
  one_mul := EnrichedFunctor.hom_ext_of_out_eq <| NatTrans.ext <| funext fun X ↦
    (congrArg (· ≫ _) (EnrichedCat.whiskerRight_out_app _ _ X)).trans <|
      (T.right_unit_homApp (ForgetEnrichment.to V X)).trans
        (EnrichedCat.leftUnitor_hom_out_app _ X).symm
  mul_one := EnrichedFunctor.hom_ext_of_out_eq <| NatTrans.ext <| funext fun X ↦
    (congrArg (· ≫ _) (EnrichedCat.whiskerLeft_out_app _ _ X)).trans <|
      (T.left_unit_homApp (ForgetEnrichment.to V X)).trans
        (EnrichedCat.rightUnitor_hom_out_app _ X).symm
  mul_assoc := EnrichedFunctor.hom_ext_of_out_eq <| NatTrans.ext <| funext fun X ↦
    (congrArg (· ≫ _) (EnrichedCat.whiskerRight_out_app _ _ X)).trans <|
      (T.assoc_homApp (ForgetEnrichment.to V X)).trans <|
        (Category.id_comp _).symm.trans <|
          congrArg₂ CategoryStruct.comp
            (EnrichedCat.associator_hom_out_app T.toEnrichedFunctor T.toEnrichedFunctor
              T.toEnrichedFunctor X).symm
            (congrArg (· ≫ _)
              (EnrichedCat.whiskerLeft_out_app T.toEnrichedFunctor T.μ.toEnrichedNatTrans X).symm)

/-- When `V` is well-pointed, any internal `Bicategory.Monad` on `F : C ⟶ C` in
`EnrichedCat.{w, v, u} V` promotes canonically to an `EnrichedMonad V C`. -/
noncomputable def ofEnrichedCatMonad (hV : IsWellPointed V) {C : EnrichedCat.{w, v, u} V}
    (F : C ⟶ C) [Bicategory.Monad F] : EnrichedMonad V C where
  toEnrichedFunctor := F
  η := (EnrichedVNatTrans.equivEnrichedNatTrans hV _ _).symm (Bicategory.Monad.eta (t := F))
  μ := (EnrichedVNatTrans.equivEnrichedNatTrans hV _ _).symm (Bicategory.Monad.mu (t := F))
  left_unit X :=
    let x₀ := ForgetEnrichment.of V X
    let hm₀ := congrArg (fun α ↦ α.out.app x₀) (Bicategory.Monad.mu_eta F)
    let hm := (congrArg (· ≫ _)
      (EnrichedCat.whiskerLeft_out_app F (Bicategory.Monad.eta (t := F)) x₀)).symm.trans <|
      hm₀.trans (EnrichedCat.rightUnitor_hom_out_app F x₀)
    (homTo_comp_eq_eHomComp V _ _).symm.trans <|
      (congrArg (ForgetEnrichment.homTo V) hm).trans (ForgetEnrichment.homTo_id V _)
  right_unit X :=
    let x₀ := ForgetEnrichment.of V X
    let hm₀ := congrArg (fun α ↦ α.out.app x₀) (Bicategory.Monad.eta_mu F)
    let hm := (congrArg (· ≫ _)
      (EnrichedCat.whiskerRight_out_app (Bicategory.Monad.eta (t := F)) F x₀)).symm.trans <|
      hm₀.trans (EnrichedCat.leftUnitor_hom_out_app F x₀)
    (homTo_comp_eq_eHomComp V _ _).symm.trans <|
      (congrArg (ForgetEnrichment.homTo V) hm).trans (ForgetEnrichment.homTo_id V _)
  assoc X :=
    let x₀ := ForgetEnrichment.of V X
    let hm₀ := congrArg (fun α ↦ α.out.app x₀) (Bicategory.Monad.mu_assoc F)
    let hm := (congrArg (· ≫ _)
      (EnrichedCat.whiskerRight_out_app (Bicategory.Monad.mu (t := F)) F x₀)).symm.trans <|
      hm₀.trans <|
        (congrArg₂ CategoryStruct.comp (EnrichedCat.associator_hom_out_app F F F x₀)
          (congrArg (· ≫ _)
            (EnrichedCat.whiskerLeft_out_app F (Bicategory.Monad.mu (t := F)) x₀))).trans
          (Category.id_comp _)
    (homTo_comp_eq_eHomComp V _ _).symm.trans <|
      (congrArg (ForgetEnrichment.homTo V) hm).trans (homTo_comp_eq_eHomComp V _ _)

private lemma enrichedNatTrans_heq_of_out_app {C₁ D₁ : EnrichedCat.{w, v, max w u} V}
    {F₁ F₂ G₁ G₂ : C₁ ⟶ D₁} (hF : F₁ = F₂) (hG : G₁ = G₂)
    (α : F₁ ⟶ G₁) (β : F₂ ⟶ G₂)
    (happ : ∀ x : ForgetEnrichment V C₁, HEq (α.out.app x) (β.out.app x)) :
    HEq α β := by
  subst hF; subst hG
  exact heq_of_eq (EnrichedFunctor.hom_ext_of_out_eq
    (NatTrans.ext (funext fun x ↦ eq_of_heq (happ x))))

private lemma algebra_eq_of_homOf_heq {C : Type (max w u)} [EnrichedCategory.{w} V C]
    {T : EnrichedMonad V C} {X₁ X₂ : T.Algebra} (hA : X₁.A = X₂.A)
    (ha : HEq (ForgetEnrichment.homOf V X₁.a) (ForgetEnrichment.homOf V X₂.a)) :
    X₁ = X₂ := by
  rcases X₁ with ⟨A₁, a₁, u₁, as₁⟩
  rcases X₂ with ⟨A₂, a₂, u₂, as₂⟩
  dsimp at hA ha; subst hA
  have ha' : a₁ = a₂ := congrArg (ForgetEnrichment.homTo V) (eq_of_heq ha)
  subst ha'; rfl

private lemma eqToHom_enriched_map {E D₁ : Type (max w u)} [EnrichedCategory.{w} V E]
    [EnrichedCategory.{w} V D₁] (G : EnrichedFunctor V E D₁) {a₁ a₂ b₁ b₂ : E}
    (ha : a₁ = a₂) (hb : b₁ = b₂) :
    eqToHom (by rw [ha, hb] : (a₁ ⟶[V] b₁) = (a₂ ⟶[V] b₂)) ≫ G.map a₂ b₂ =
      G.map a₁ b₁ ≫ eqToHom (by rw [ha, hb]) := by
  subst ha; subst hb; simp

private lemma enrichedFunctor_congr_map {D₁ E : Type (max w u)} [EnrichedCategory.{w} V D₁]
    [EnrichedCategory.{w} V E] {H₁ H₂ : EnrichedFunctor V D₁ E} (hH : H₁ = H₂) (x y : D₁) :
    H₁.map x y ≫ eqToHom (by
      rw [congrFun (congrArg EnrichedFunctor.obj hH) x,
        congrFun (congrArg EnrichedFunctor.obj hH) y]) = H₂.map x y := by
  subst hH; simp

private lemma toEnrichedCatMonad_ofEnrichedCatMonad (hV : IsWellPointed V)
    {C₀ : Type (max w u)} [EnrichedCategory.{w} V C₀]
    (F : EnrichedCat.of V C₀ ⟶ EnrichedCat.of V C₀) [instF : Bicategory.Monad F] :
    (ofEnrichedCatMonad hV (C := EnrichedCat.of V C₀) F).toEnrichedCatMonad = instF := by
  have hη : (ofEnrichedCatMonad hV (C := EnrichedCat.of V C₀) F).η.toEnrichedNatTrans =
      @Bicategory.Monad.eta _ _ _ F instF :=
    (EnrichedVNatTrans.equivEnrichedNatTrans hV _ _).apply_symm_apply _
  have hμ : (ofEnrichedCatMonad hV (C := EnrichedCat.of V C₀) F).μ.toEnrichedNatTrans =
      @Bicategory.Monad.mu _ _ _ F instF :=
    (EnrichedVNatTrans.equivEnrichedNatTrans hV _ _).apply_symm_apply _
  rcases instF with ⟨one, mul, one_mul, mul_one, mul_assoc⟩
  change (@ofEnrichedCatMonad V _ _ hV (EnrichedCat.of V C₀) F
      ⟨one, mul, one_mul, mul_one, mul_assoc⟩).η.toEnrichedNatTrans = one at hη
  change (@ofEnrichedCatMonad V _ _ hV (EnrichedCat.of V C₀) F
      ⟨one, mul, one_mul, mul_one, mul_assoc⟩).μ.toEnrichedNatTrans = mul at hμ
  dsimp only [toEnrichedCatMonad]
  congr

attribute [local instance] toEnrichedCatMonad

section StrictEMInEnrichedCat

variable [HasEqualizers V]

/-- Structure `V`-natural transformation `(forgetEnrichedFunctor T).comp V T ⟹
forgetEnrichedFunctor T` with component `Y.a` at `Y : T.Algebra`. -/
noncomputable def enrichedCatActVNatTrans {C : Type (max w u)} [EnrichedCategory.{w} V C]
    (T : EnrichedMonad V C) :
    EnrichedVNatTrans V ((forgetEnrichedFunctor T).comp V T.toEnrichedFunctor)
      (forgetEnrichedFunctor T) where
  app Y := Y.a
  naturality Y₁ Y₂ :=
    (Category.assoc _ _ _).trans (equalizer.condition (algHomLeft T Y₁ Y₂) (algHomRight T Y₁ Y₂))

/-- Canonical right `T.toEnrichedFunctor`-algebra structure on `EnrichedCat.of V T.Algebra` in
`EnrichedCat.{w, v, max w u} V`. -/
noncomputable def enrichedCatAlgebra {C : Type (max w u)} [EnrichedCategory.{w} V C]
    (T : EnrichedMonad V C) :
    @Bicategory.Monad.RightAlgebra (EnrichedCat.{w, v, max w u} V) _
      (EnrichedCat.of V T.Algebra) (EnrichedCat.of V C) T.toEnrichedFunctor
      T.toEnrichedCatMonad where
  hom := forgetEnrichedFunctor T
  act := (enrichedCatActVNatTrans T).toEnrichedNatTrans
  unit := EnrichedFunctor.hom_ext_of_out_eq <| NatTrans.ext <| funext fun Y ↦
    (congrArg (· ≫ _)
      (EnrichedCat.whiskerLeft_out_app (forgetEnrichedFunctor T)
        T.η.toEnrichedNatTrans Y)).trans <|
      ((ForgetEnrichment.to V Y).unit_homOf).trans
        (EnrichedCat.rightUnitor_hom_out_app (forgetEnrichedFunctor T) Y).symm
  assoc := EnrichedFunctor.hom_ext_of_out_eq <| NatTrans.ext <| funext fun Y ↦
    (congrArg₂ CategoryStruct.comp
      (EnrichedCat.associator_inv_out_app (forgetEnrichedFunctor T) T.toEnrichedFunctor
        T.toEnrichedFunctor Y)
      (congrArg (· ≫ _)
        (EnrichedCat.whiskerRight_out_app (enrichedCatActVNatTrans T).toEnrichedNatTrans
          T.toEnrichedFunctor Y))).trans <|
      (Category.id_comp _).trans <|
        ((ForgetEnrichment.to V Y).assoc_homOf).trans
          (congrArg (· ≫ _)
            (EnrichedCat.whiskerLeft_out_app (forgetEnrichedFunctor T)
              T.μ.toEnrichedNatTrans Y).symm)

/-- When `V` has equalizers and is well-pointed, `T.enrichedCatAlgebra` is a *strict*
Eilenberg–Moore object for `T.toEnrichedFunctor` in `EnrichedCat.{w, v, max w u} V`. -/
theorem isStrictEM_enrichedCatAlgebra {C : Type (max w u)} [EnrichedCategory.{w} V C]
    (T : EnrichedMonad V C) (hV : IsWellPointed V) :
    @Bicategory.Monad.IsStrictEM (EnrichedCat.{w, v, max w u} V) _
      (EnrichedCat.of V T.Algebra) (EnrichedCat.of V C) T.toEnrichedFunctor
      T.toEnrichedCatMonad T.enrichedCatAlgebra := by
  let _ := T.toEnrichedCatMonad
  let U : EnrichedCat.of V T.Algebra ⟶ EnrichedCat.of V C := forgetEnrichedFunctor T
  let TF : EnrichedCat.of V C ⟶ EnrichedCat.of V C := T.toEnrichedFunctor
  refine ⟨fun D u ↦ ?_, fun {D k₁ k₂} ↦ ?_⟩
  · let α : EnrichedVNatTrans V (u.hom.comp V T.toEnrichedFunctor) u.hom :=
      (EnrichedVNatTrans.equivEnrichedNatTrans hV _ _).symm u.act
    have hα_app : ∀ x : D, ForgetEnrichment.homOf V (α.app x) =
        u.act.out.app (ForgetEnrichment.of V x) := fun _ ↦ rfl
    let objAlg : D → T.Algebra := fun x ↦
      { A := u.hom.obj x
        a := α.app x
        unit :=
          let x₀ := ForgetEnrichment.of V x
          let hu₀ := congrArg (fun γ ↦ γ.out.app x₀) u.unit
          let hu := (congrArg (· ≫ _)
            (EnrichedCat.whiskerLeft_out_app u.hom T.η.toEnrichedNatTrans x₀)).symm.trans <|
            hu₀.trans (EnrichedCat.rightUnitor_hom_out_app u.hom x₀)
          (homTo_comp_eq_eHomComp V _ _).symm.trans <|
            (congrArg (ForgetEnrichment.homTo V) hu).trans (ForgetEnrichment.homTo_id V _)
        assoc :=
          let x₀ := ForgetEnrichment.of V x
          let ha₀ := congrArg (fun γ ↦ γ.out.app x₀) u.assoc
          let ha := (Category.id_comp _).symm.trans <|
            (congrArg₂ CategoryStruct.comp
              (EnrichedCat.associator_inv_out_app u.hom TF TF x₀).symm
              (congrArg (· ≫ _)
                (EnrichedCat.whiskerRight_out_app u.act TF x₀).symm)).trans <|
              ha₀.trans (congrArg (· ≫ _)
                (EnrichedCat.whiskerLeft_out_app u.hom T.μ.toEnrichedNatTrans x₀))
          (homTo_comp_eq_eHomComp V _ _).symm.trans <|
            (congrArg (ForgetEnrichment.homTo V) ha).trans (homTo_comp_eq_eHomComp V _ _) }
    let liftK : D ⟶ EnrichedCat.of V T.Algebra :=
      { obj := objAlg
        map x y := equalizer.lift (u.hom.map x y) <| by
          let αx : MonoidalCategory.tensorUnit V ⟶ (T.obj (u.hom.obj x) ⟶[V] u.hom.obj x) :=
            α.app x
          let αy : MonoidalCategory.tensorUnit V ⟶ (T.obj (u.hom.obj y) ⟶[V] u.hom.obj y) :=
            α.app y
          have hnat : (u.hom.map x y ≫ T.map (u.hom.obj x) (u.hom.obj y)) ≫
              eWhiskerLeft V (T.obj (u.hom.obj x)) αy =
              u.hom.map x y ≫ eWhiskerRight V αx (u.hom.obj y) := α.naturality x y
          exact (Category.assoc _ _ _).symm.trans hnat
        map_id x := equalizer.hom_ext <|
          (Category.assoc _ _ _).trans <|
            (congrArg (eId V x ≫ ·) (equalizer.lift_ι _ _)).trans <|
              (u.hom.map_id x).trans (equalizer.lift_ι _ _).symm
        map_comp x y z := equalizer.hom_ext <|
          have hL : (eComp V x y z ≫ _) ≫ _ =
              MonoidalCategory.tensorHom (u.hom.map x y) (u.hom.map y z) ≫
                eComp V (u.hom.obj x) (u.hom.obj y) (u.hom.obj z) :=
            (Category.assoc _ _ _).trans <|
              (congrArg (eComp V x y z ≫ ·) (equalizer.lift_ι _ _)).trans (u.hom.map_comp x y z)
          have hR : (MonoidalCategory.tensorHom _ _ ≫ _) ≫ _ =
              MonoidalCategory.tensorHom (u.hom.map x y) (u.hom.map y z) ≫
                eComp V (u.hom.obj x) (u.hom.obj y) (u.hom.obj z) :=
            (Category.assoc _ _ _).trans <|
              (congrArg (_ ≫ ·) (equalizer.lift_ι _ _)).trans <|
                (MonoidalCategory.tensorHom_comp_tensorHom_assoc _ _ _ _ _).trans <|
                  congrArg (· ≫ eComp V (u.hom.obj x) (u.hom.obj y) (u.hom.obj z))
                    (congrArg₂ MonoidalCategory.tensorHom
                      (equalizer.lift_ι _ _) (equalizer.lift_ι _ _))
          hL.trans hR.symm }
    let emC := @Bicategory.Monad.emComparison (EnrichedCat.{w, v, max w u} V) _
      (EnrichedCat.of V T.Algebra) (EnrichedCat.of V C) TF T.toEnrichedCatMonad
      T.enrichedCatAlgebra D
    have hlift_hom : (emC.obj liftK).hom = u.hom :=
      EnrichedFunctor.ext V (fun _ ↦ rfl) fun _ _ ↦
        (Category.comp_id _).trans (equalizer.lift_ι _ _)
    have hlift : emC.obj liftK = u := by
      refine Bicategory.Monad.RightAlgebra.ext hlift_hom ?_
      refine enrichedNatTrans_heq_of_out_app (C₁ := D) (D₁ := EnrichedCat.of V C)
        (congrArg (· ≫ TF) hlift_hom) hlift_hom _ _ fun x ↦ heq_of_eq ?_
      have hLHS : (emC.obj liftK).act.out.app x =
          ForgetEnrichment.homOf V (α.app (ForgetEnrichment.to V x)) :=
        (congrArg₂ CategoryStruct.comp
          (EnrichedCat.associator_hom_out_app liftK U TF x)
          (EnrichedCat.whiskerLeft_out_app liftK
            (enrichedCatActVNatTrans T).toEnrichedNatTrans x)).trans
          (Category.id_comp _)
      exact hLHS.trans (hα_app (ForgetEnrichment.to V x))
    refine ⟨liftK, hlift, fun k' hk' ↦ ?_⟩
    have hkeq : emC.obj k' = emC.obj liftK := hk'.trans hlift.symm
    have hU : k'.comp V U = liftK.comp V U :=
      congrArg (@Bicategory.Monad.RightAlgebra.hom (EnrichedCat.{w, v, max w u} V) _ D
        (EnrichedCat.of V C) TF T.toEnrichedCatMonad) hkeq
    have hA : ∀ x : D, (k'.obj x).A = (liftK.obj x).A :=
      fun x ↦ congrFun (congrArg EnrichedFunctor.obj hU) x
    have hobj : ∀ x : D, k'.obj x = liftK.obj x := fun x ↦ by
      let x₀ := ForgetEnrichment.of V x
      have h1 : (emC.obj k').act.out.app x₀ = ForgetEnrichment.homOf V (k'.obj x).a :=
        (congrArg₂ CategoryStruct.comp
          (EnrichedCat.associator_hom_out_app k' U TF x₀)
          (EnrichedCat.whiskerLeft_out_app k'
            (enrichedCatActVNatTrans T).toEnrichedNatTrans x₀)).trans
          (Category.id_comp _)
      have h2 : (emC.obj liftK).act.out.app x₀ = ForgetEnrichment.homOf V (liftK.obj x).a :=
        (congrArg₂ CategoryStruct.comp
          (EnrichedCat.associator_hom_out_app liftK U TF x₀)
          (EnrichedCat.whiskerLeft_out_app liftK
            (enrichedCatActVNatTrans T).toEnrichedNatTrans x₀)).trans
          (Category.id_comp _)
      have hact_heq : HEq ((emC.obj k').act.out.app x₀) ((emC.obj liftK).act.out.app x₀) :=
        congr_arg_heq
          (fun R : @Bicategory.Monad.RightAlgebra (EnrichedCat.{w, v, max w u} V) _ D
            (EnrichedCat.of V C) TF T.toEnrichedCatMonad ↦ R.act.out.app x₀) hkeq
      exact algebra_eq_of_homOf_heq (hA x)
        ((heq_of_eq h1.symm).trans (hact_heq.trans (heq_of_eq h2)))
    refine EnrichedFunctor.ext V hobj fun x y ↦ equalizer.hom_ext ?_
    have hmapU := enrichedFunctor_congr_map hU x y
    exact (Category.assoc _ _ _).trans <|
      (congrArg (k'.map x y ≫ ·) (eqToHom_enriched_map U (hobj x) (hobj y))).trans <|
        (Category.assoc _ _ _).symm.trans hmapU
  · constructor
    · intro γ₁ γ₂ hγ
      apply EnrichedFunctor.hom_ext_of_out_eq
      ext x
      have hx0 : (γ₁ ▷ U).out.app x = (γ₂ ▷ U).out.app x :=
        congrArg (fun φ ↦ φ.hom₂.out.app x) hγ
      have hx1 := (EnrichedCat.whiskerRight_out_app γ₁ U x).symm.trans <|
        hx0.trans (EnrichedCat.whiskerRight_out_app γ₂ U x)
      have hx := congrArg (ForgetEnrichment.homTo V) hx1
      exact congrArg (ForgetEnrichment.homOf V) (equalizer.hom_ext hx)
    · intro φ
      let β : EnrichedVNatTrans V (k₁.comp V (forgetEnrichedFunctor T))
          (k₂.comp V (forgetEnrichedFunctor T)) :=
        (EnrichedVNatTrans.equivEnrichedNatTrans hV _ _).symm φ.hom₂
      have hcomm : ∀ x : D, eHomComp V (β.app x ≫ T.map (k₁.obj x).A (k₂.obj x).A) (k₂.obj x).a =
          eHomComp V (k₁.obj x).a (β.app x) := fun x ↦
        let x₀ := ForgetEnrichment.of V x
        let hc0 := congrArg (fun τ ↦ τ.out.app x₀) φ.comm
        let hcL := congrArg₂ CategoryStruct.comp
          (EnrichedCat.whiskerRight_out_app φ.hom₂ TF x₀)
          ((congrArg₂ CategoryStruct.comp
            (EnrichedCat.associator_hom_out_app k₂ U TF x₀)
            (EnrichedCat.whiskerLeft_out_app k₂
              (enrichedCatActVNatTrans T).toEnrichedNatTrans x₀)).trans (Category.id_comp _))
        let hcR := congrArg (· ≫ φ.hom₂.out.app x₀)
          ((congrArg₂ CategoryStruct.comp
            (EnrichedCat.associator_hom_out_app k₁ U TF x₀)
            (EnrichedCat.whiskerLeft_out_app k₁
              (enrichedCatActVNatTrans T).toEnrichedNatTrans x₀)).trans (Category.id_comp _))
        (homTo_comp_eq_eHomComp V _ _).symm.trans <|
          (congrArg (ForgetEnrichment.homTo V) (hcL.symm.trans (hc0.trans hcR))).trans
            (homTo_comp_eq_eHomComp V _ _)
      let γV : EnrichedVNatTrans V k₁ k₂ :=
        { app x := equalizer.lift (β.app x)
            ((algHom_condition_iff T (k₁.obj x) (k₂.obj x) (β.app x)).mpr (hcomm x))
          naturality x y := equalizer.hom_ext <|
            let hcy := (algHom_condition_iff T (k₁.obj y) (k₂.obj y) (β.app y)).mpr (hcomm y)
            let hcx := (algHom_condition_iff T (k₁.obj x) (k₂.obj x) (β.app x)).mpr (hcomm x)
            have hL := (Category.assoc _ _ _).trans <|
              (congrArg (k₁.map x y ≫ ·)
                ((EnrichedFunctor.eWhiskerLeft_map V (forgetEnrichedFunctor T)
                  (k₁.obj x) (equalizer.lift (β.app y) hcy)).trans
                  (congrArg ((forgetEnrichedFunctor T).map (k₁.obj x) (k₁.obj y) ≫ ·)
                    (congrArg (eWhiskerLeft V (k₁.obj x).A)
                      (equalizer.lift_ι (β.app y) hcy))))).trans <|
                (Category.assoc _ _ _).symm.trans (β.naturality x y)
            have hR := (Category.assoc _ _ _).trans <|
              (congrArg (k₂.map x y ≫ ·)
                ((EnrichedFunctor.eWhiskerRight_map V (forgetEnrichedFunctor T)
                  (equalizer.lift (β.app x) hcx) (k₂.obj y)).trans
                  (congrArg ((forgetEnrichedFunctor T).map (k₂.obj x) (k₂.obj y) ≫ ·)
                    (congrArg (eWhiskerRight V · (k₂.obj y).A)
                      (equalizer.lift_ι (β.app x) hcx))))).trans
                (Category.assoc _ _ _).symm
            hL.trans hR.symm }
      refine ⟨γV.toEnrichedNatTrans, ?_⟩
      apply Bicategory.Monad.RightAlgebra.Hom.ext
      apply EnrichedFunctor.hom_ext_of_out_eq
      ext x
      exact (EnrichedCat.whiskerRight_out_app γV.toEnrichedNatTrans U x).trans
        (congrArg (ForgetEnrichment.homOf V) (equalizer.lift_ι _ _))

/-- Every internal monad `F : C ⟶ C` in `EnrichedCat.{w, v, max w u} V` over a well-pointed
monoidal base `V` with equalizers admits an Eilenberg–Moore object. -/
theorem hasEilenbergMooreObject_enrichedCat (hV : IsWellPointed V)
    {C : EnrichedCat.{w, v, max w u} V} (F : C ⟶ C) [instF : Bicategory.Monad F] :
    EnrichedTwoCategory.HasEilenbergMooreObject F := by
  rcases C with ⟨C₀, instC₀⟩
  let C' : EnrichedCat.{w, v, max w u} V := EnrichedCat.of V C₀
  let _ : Bicategory.Monad (B := EnrichedCat.{w, v, max w u} V) (a := C') F := instF
  let T : EnrichedMonad V C₀ := ofEnrichedCatMonad hV (C := C') F
  have hM : T.toEnrichedCatMonad = instF := toEnrichedCatMonad_ofEnrichedCatMonad hV F
  exact @Eq.mp _ _ (congrArg (@EnrichedTwoCategory.HasEilenbergMooreObject _ _ C' F) hM)
    ⟨⟨EnrichedCat.of V T.Algebra, T.enrichedCatAlgebra,
      @Bicategory.Monad.instIsEilenbergMooreOfIsStrictEM _ _ _ _ _ T.toEnrichedCatMonad
        T.enrichedCatAlgebra (isStrictEM_enrichedCatAlgebra T hV)⟩⟩

end StrictEMInEnrichedCat
end EnrichedCatBridge
end EnrichedMonad
end EilenbergMooreObjects

/-! ### Kleisli Duality in `Kᵒᵖ` -/

section KleisliDuality
open CategoryTheory.Bicategory
open scoped CategoryTheory.Bicategory

namespace Bicategory.Monad
variable {B : Type u} [Bicategory.{w, v} B]

/-- Every internal monad `t : a ⟶ a` in `B` induces a dual internal monad `t.op : op a ⟶ op a` in
the 1-cell opposite bicategory `Bᵒᵖ`. -/
@[instance_reducible]
def opMonad {a : B} (t : a ⟶ a) [Bicategory.Monad t] :
    Bicategory.Monad (B := Bᵒᵖ) (a := op a) t.op where
  one := Bicategory.Opposite.op2 (Monad.eta (t := t))
  mul := Bicategory.Opposite.op2 (Monad.mu (t := t))
  one_mul := by
    change Bicategory.Opposite.op2 (t ◁ Monad.eta (t := t)) ≫
        Bicategory.Opposite.op2 (Monad.mu (t := t)) =
      Bicategory.Opposite.op2 (ρ_ t).hom
    rw [← Bicategory.Opposite.op2_comp, Monad.mu_eta]
  mul_one := by
    change Bicategory.Opposite.op2 (Monad.eta (t := t) ▷ t) ≫
        Bicategory.Opposite.op2 (Monad.mu (t := t)) =
      Bicategory.Opposite.op2 (λ_ t).hom
    rw [← Bicategory.Opposite.op2_comp, Monad.eta_mu]
  mul_assoc := by
    change Bicategory.Opposite.op2 (t ◁ Monad.mu (t := t)) ≫
        Bicategory.Opposite.op2 (Monad.mu (t := t)) =
      Bicategory.Opposite.op2 (α_ t t t).inv ≫
        Bicategory.Opposite.op2 (Monad.mu (t := t) ▷ t) ≫
          Bicategory.Opposite.op2 (Monad.mu (t := t))
    rw [← Bicategory.Opposite.op2_comp, ← Bicategory.Opposite.op2_comp,
      ← Bicategory.Opposite.op2_comp, Monad.mu_assoc_flip]

attribute [local instance] opMonad

/-- A generalized Kleisli `t`-algebra (left `t`-module) at stage `x : B` for a monad `t : a ⟶ a`
in `B`. -/
@[ext]
structure KleisliAlgebra (x : B) {a : B} (t : a ⟶ a) [Bicategory.Monad t] where
  /-- The underlying `1`-morphism `a ⟶ x`. -/
  hom : a ⟶ x
  /-- The left `t`-action `2`-morphism `t ≫ hom ⟶ hom`. -/
  act : t ≫ hom ⟶ hom
  /-- Left-unit law `(Monad.eta ▷ hom) ≫ act = (λ_ hom).hom`. -/
  unit : Monad.eta ▷ hom ≫ act = (λ_ hom).hom := by cat_disch
  /-- Associativity law `(α_ t t hom).hom ≫ (t ◁ act) ≫ act = (Monad.mu ▷ hom) ≫ act`. -/
  assoc : (α_ t t hom).hom ≫ t ◁ act ≫ act = Monad.mu ▷ hom ≫ act := by cat_disch

attribute [reassoc (attr := simp)] KleisliAlgebra.unit
attribute [reassoc] KleisliAlgebra.assoc

namespace KleisliAlgebra

/-- A morphism of generalized Kleisli `t`-algebras at stage `x`. -/
@[ext]
structure Hom {x a : B} {t : a ⟶ a} [Bicategory.Monad t] (u v : KleisliAlgebra x t) where
  /-- The underlying `2`-morphism `u.hom ⟶ v.hom`. -/
  hom₂ : u.hom ⟶ v.hom
  /-- Left `t`-equivariance `(t ◁ hom₂) ≫ v.act = u.act ≫ hom₂`. -/
  comm : t ◁ hom₂ ≫ v.act = u.act ≫ hom₂ := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm

/-- Category structure on `KleisliAlgebra x t`. -/
instance instCategory {x a : B} (t : a ⟶ a) [Bicategory.Monad t] :
    Category (KleisliAlgebra x t) where
  Hom := Hom
  id u :=
    { hom₂ := 𝟙 u.hom
      comm := by rw [Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id] }
  comp φ ψ :=
    { hom₂ := φ.hom₂ ≫ ψ.hom₂
      comm := by rw [Bicategory.whiskerLeft_comp_assoc, ψ.comm, φ.comm_assoc] }
  id_comp f := Hom.ext (Category.id_comp f.hom₂)
  comp_id f := Hom.ext (Category.comp_id f.hom₂)
  assoc f g h := Hom.ext (Category.assoc f.hom₂ g.hom₂ h.hom₂)

@[ext] lemma hom_ext {x a : B} {t : a ⟶ a} [Bicategory.Monad t] {u v : KleisliAlgebra x t}
    {φ ψ : u ⟶ v} (h : φ.hom₂ = ψ.hom₂) : φ = ψ := Hom.ext h

@[simp] lemma id_hom₂ {x a : B} {t : a ⟶ a} [Bicategory.Monad t] (u : KleisliAlgebra x t) :
    (𝟙 u : u ⟶ u).hom₂ = 𝟙 u.hom := rfl

@[simp] lemma comp_hom₂ {x a : B} {t : a ⟶ a} [Bicategory.Monad t] {u v w : KleisliAlgebra x t}
    (φ : u ⟶ v) (ψ : v ⟶ w) : (φ ≫ ψ).hom₂ = φ.hom₂ ≫ ψ.hom₂ := rfl

/-- Translate a `KleisliAlgebra x t` in `B` into a `RightAlgebra (op x) t.op` in `Bᵒᵖ`. -/
def toOpRightAlgebra {x a : B} {t : a ⟶ a} [Bicategory.Monad t] (u : KleisliAlgebra x t) :
    @RightAlgebra Bᵒᵖ _ (op x) (op a) t.op (opMonad t) where
  hom := u.hom.op
  act := Bicategory.Opposite.op2 u.act
  unit := by
    change Bicategory.Opposite.op2 (Monad.eta ▷ u.hom) ≫ Bicategory.Opposite.op2 u.act =
      Bicategory.Opposite.op2 (λ_ u.hom).hom
    rw [← Bicategory.Opposite.op2_comp, u.unit]
  assoc := by
    change Bicategory.Opposite.op2 (α_ t t u.hom).hom ≫
        Bicategory.Opposite.op2 (t ◁ u.act) ≫ Bicategory.Opposite.op2 u.act =
      Bicategory.Opposite.op2 (Monad.mu ▷ u.hom) ≫ Bicategory.Opposite.op2 u.act
    rw [← Bicategory.Opposite.op2_comp, ← Bicategory.Opposite.op2_comp,
      ← Bicategory.Opposite.op2_comp, u.assoc]

/-- Translate a `RightAlgebra (op x) t.op` in `Bᵒᵖ` back into a `KleisliAlgebra x t` in `B`. -/
def ofOpRightAlgebra {x a : B} {t : a ⟶ a} [Bicategory.Monad t]
    (u : @RightAlgebra Bᵒᵖ _ (op x) (op a) t.op (opMonad t)) : KleisliAlgebra x t where
  hom := u.hom.unop
  act := u.act.unop2
  unit := congrArg Bicategory.Opposite.Hom2.unop2 u.unit
  assoc := congrArg Bicategory.Opposite.Hom2.unop2 u.assoc

/-- Canonical equivalence (isomorphism) of categories between `KleisliAlgebra x t` in `B` and
`RightAlgebra (op x) t.op` in `Bᵒᵖ`. -/
@[simps]
def opEquiv (x : B) {a : B} (t : a ⟶ a) [Bicategory.Monad t] :
    KleisliAlgebra x t ≌ @RightAlgebra Bᵒᵖ _ (op x) (op a) t.op (opMonad t) where
  functor :=
    { obj u := u.toOpRightAlgebra
      map φ :=
        { hom₂ := Bicategory.Opposite.op2 φ.hom₂
          comm := by
            change Bicategory.Opposite.op2 (t ◁ φ.hom₂) ≫ Bicategory.Opposite.op2 _ =
              Bicategory.Opposite.op2 _ ≫ Bicategory.Opposite.op2 φ.hom₂
            rw [← Bicategory.Opposite.op2_comp, ← Bicategory.Opposite.op2_comp, φ.comm] } }
  inverse :=
    { obj u := ofOpRightAlgebra u
      map φ :=
        { hom₂ := φ.hom₂.unop2
          comm := congrArg Bicategory.Opposite.Hom2.unop2 φ.comm } }
  unitIso := NatIso.ofComponents (fun u ↦ Iso.refl u)
    (fun φ ↦ KleisliAlgebra.hom_ext ((Category.comp_id φ.hom₂).trans
      (Category.id_comp φ.hom₂).symm))
  counitIso := NatIso.ofComponents (fun u ↦ Iso.refl u)
    (fun φ ↦ RightAlgebra.Hom.ext ((Category.comp_id φ.hom₂).trans
      (Category.id_comp φ.hom₂).symm))
  functor_unitIso_comp u := RightAlgebra.Hom.ext (Category.comp_id _)

end KleisliAlgebra

/-- Pushforward of generalized Kleisli `t`-algebras along `q : x ⟶ y`. -/
@[simps]
def kleisliPostcomp {x y : B} (q : x ⟶ y) {a : B} (t : a ⟶ a) [Bicategory.Monad t] :
    KleisliAlgebra x t ⥤ KleisliAlgebra y t where
  obj u :=
    { hom := u.hom ≫ q
      act := (α_ t u.hom q).inv ≫ u.act ▷ q
      unit := by
        calc
          Monad.eta ▷ (u.hom ≫ q) ≫ (α_ t u.hom q).inv ≫ u.act ▷ q =
              (α_ (𝟙 a) u.hom q).inv ≫ (Monad.eta ▷ u.hom ≫ u.act) ▷ q := by bicategory
          _ = (α_ (𝟙 a) u.hom q).inv ≫ (λ_ u.hom).hom ▷ q := by rw [u.unit]
          _ = (λ_ (u.hom ≫ q)).hom := by bicategory
      assoc := by
        calc
          (α_ t t (u.hom ≫ q)).hom ≫ t ◁ ((α_ t u.hom q).inv ≫ u.act ▷ q) ≫
              (α_ t u.hom q).inv ≫ u.act ▷ q =
              𝟙 _ ⊗≫ ((α_ t t u.hom).hom ≫ t ◁ u.act ≫ u.act) ▷ q ⊗≫ 𝟙 _ := by bicategory
          _ = 𝟙 _ ⊗≫ (Monad.mu ▷ u.hom ≫ u.act) ▷ q ⊗≫ 𝟙 _ := by rw [u.assoc]
          _ = Monad.mu ▷ (u.hom ≫ q) ≫ (α_ t u.hom q).inv ≫ u.act ▷ q := by bicategory }
  map {u v} φ :=
    { hom₂ := φ.hom₂ ▷ q
      comm := by
        calc
          t ◁ (φ.hom₂ ▷ q) ≫ (α_ t v.hom q).inv ≫ v.act ▷ q =
              (α_ t u.hom q).inv ≫ (t ◁ φ.hom₂ ≫ v.act) ▷ q := by bicategory
          _ = (α_ t u.hom q).inv ≫ (u.act ≫ φ.hom₂) ▷ q := by rw [φ.comm]
          _ = ((α_ t u.hom q).inv ≫ u.act ▷ q) ≫ φ.hom₂ ▷ q := by bicategory }
  map_id u := KleisliAlgebra.hom_ext (Bicategory.id_whiskerRight u.hom q)
  map_comp φ ψ := KleisliAlgebra.hom_ext (Bicategory.comp_whiskerRight φ.hom₂ ψ.hom₂ q)

/-- Canonical Kleisli comparison functor `(k ⟶ x) ⥤ KleisliAlgebra x t` induced by a Kleisli
candidate `kl : KleisliAlgebra k t`. -/
@[simps]
def kleisliComparison {k a : B} {t : a ⟶ a} [Bicategory.Monad t] (kl : KleisliAlgebra k t)
    (x : B) : (k ⟶ x) ⥤ KleisliAlgebra x t where
  obj q := (kleisliPostcomp q t).obj kl
  map {q₁ q₂} σ :=
    { hom₂ := kl.hom ◁ σ
      comm := by
        change t ◁ (kl.hom ◁ σ) ≫ (α_ t kl.hom q₂).inv ≫ kl.act ▷ q₂ =
          ((α_ t kl.hom q₁).inv ≫ kl.act ▷ q₁) ≫ kl.hom ◁ σ
        calc
          t ◁ (kl.hom ◁ σ) ≫ (α_ t kl.hom q₂).inv ≫ kl.act ▷ q₂
            = (α_ t kl.hom q₁).inv ≫ ((t ≫ kl.hom) ◁ σ ≫ kl.act ▷ q₂) := by bicategory
          _ = (α_ t kl.hom q₁).inv ≫ (kl.act ▷ q₁ ≫ kl.hom ◁ σ) := by
            rw [Bicategory.whisker_exchange]
          _ = ((α_ t kl.hom q₁).inv ≫ kl.act ▷ q₁) ≫ kl.hom ◁ σ := by bicategory }
  map_id q := KleisliAlgebra.hom_ext (Bicategory.whiskerLeft_id kl.hom q)
  map_comp σ τ := KleisliAlgebra.hom_ext (Bicategory.whiskerLeft_comp kl.hom σ τ)

/-- Universal property of a Kleisli object `(k, kl)` for `t : a ⟶ a` in `B`: every stagewise
comparison functor `kleisliComparison kl x` is an equivalence of categories. -/
class IsKleisliObject {k a : B} {t : a ⟶ a} [Bicategory.Monad t]
    (kl : KleisliAlgebra k t) : Prop where
  /-- Stagewise equivalence of `kleisliComparison kl x` for every `x : B`. -/
  isEquivalence_kleisliComparison : ∀ x : B, (kleisliComparison kl x).IsEquivalence

/-- Natural isomorphism intertwining `kleisliComparison kl x` with `emComparison kl.toOpRightAlgebra
(op x)` across `Bicategory.Opposite.opFunctor k x` and `KleisliAlgebra.opEquiv x t`. -/
def kleisliComparisonOpIso {k a : B} {t : a ⟶ a} [Bicategory.Monad t]
    (kl : KleisliAlgebra k t) (x : B) :
    kleisliComparison kl x ⋙ (KleisliAlgebra.opEquiv x t).functor ≅
      Bicategory.Opposite.opFunctor k x ⋙
        @emComparison Bᵒᵖ _ (op k) (op a) t.op (opMonad t) kl.toOpRightAlgebra (op x) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun _ ↦ RightAlgebra.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- Street's Kleisli–Eilenberg–Moore duality: `kl : KleisliAlgebra k t` is a Kleisli object in `B`
if and only if `kl.toOpRightAlgebra` is an Eilenberg–Moore object for `t.op` in `Bᵒᵖ`. -/
theorem isKleisliObject_iff_isEilenbergMoore_op {k a : B} {t : a ⟶ a} [Bicategory.Monad t]
    (kl : KleisliAlgebra k t) :
    IsKleisliObject kl ↔
      @IsEilenbergMoore Bᵒᵖ _ (op k) (op a) t.op (opMonad t) kl.toOpRightAlgebra := by
  let _ := opMonad t
  have hopEquiv : ∀ (y z : B), (Bicategory.Opposite.opFunctor y z).IsEquivalence := fun y z ↦
    (CategoryTheory.Equivalence.mk (Bicategory.Opposite.opFunctor y z)
      (Bicategory.Opposite.unopFunctor (op z) (op y))
      (NatIso.ofComponents (fun _ ↦ Iso.refl _)
        (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm))
      (NatIso.ofComponents (fun _ ↦ Iso.refl _)
        (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm))).isEquivalence_functor
  constructor
  · intro hK
    refine ⟨fun xOp ↦ ?_⟩
    rcases xOp with ⟨x⟩
    have _ : (kleisliComparison kl x).IsEquivalence := hK.isEquivalence_kleisliComparison x
    have _ : (kleisliComparison kl x ⋙ (KleisliAlgebra.opEquiv x t).functor).IsEquivalence :=
      Functor.isEquivalence_trans _ _
    have _ : (Bicategory.Opposite.opFunctor k x ⋙
        emComparison kl.toOpRightAlgebra (op x)).IsEquivalence :=
      Functor.isEquivalence_of_iso (kleisliComparisonOpIso kl x)
    have _ : (Bicategory.Opposite.opFunctor k x).IsEquivalence := hopEquiv k x
    exact Functor.isEquivalence_of_comp_left (Bicategory.Opposite.opFunctor k x)
      (emComparison kl.toOpRightAlgebra (op x))
  · intro hEM
    refine ⟨fun x ↦ ?_⟩
    have _ : (emComparison kl.toOpRightAlgebra (op x)).IsEquivalence :=
      hEM.isEquivalence_emComparison (op x)
    have _ : (Bicategory.Opposite.opFunctor k x).IsEquivalence := hopEquiv k x
    have _ : (Bicategory.Opposite.opFunctor k x ⋙
        emComparison kl.toOpRightAlgebra (op x)).IsEquivalence :=
      Functor.isEquivalence_trans _ _
    have _ : (kleisliComparison kl x ⋙ (KleisliAlgebra.opEquiv x t).functor).IsEquivalence :=
      Functor.isEquivalence_of_iso (kleisliComparisonOpIso kl x).symm
    exact Functor.isEquivalence_of_comp_right (kleisliComparison kl x)
      (KleisliAlgebra.opEquiv x t).functor

end Bicategory.Monad

namespace EnrichedTwoCategory

/-- Existence of a universal Kleisli object in an `EnrichedTwoCategory K` for an internal monad
`t : a ⟶ a`. -/
class HasKleisliObject {K : Type u} [EnrichedTwoCategory.{w, v} K] {a : K}
    (t : a ⟶ a) [Bicategory.Monad t] : Prop where
  /-- Existence of a Kleisli object `(k, kl)` for `t` in `K`. -/
  exists_isKleisliObject :
    ∃ (k : K) (kl : Bicategory.Monad.KleisliAlgebra k t), Bicategory.Monad.IsKleisliObject kl

/-- Kleisli duality for `EnrichedTwoCategory`: `t : a ⟶ a` admits a Kleisli object in `K` if and
only if `t.op : op a ⟶ op a` admits an Eilenberg–Moore object in `Kᵒᵖ`. -/
theorem hasKleisliObject_iff_op_hasEilenbergMooreObject {K : Type u} [EnrichedTwoCategory.{w, v} K]
    {a : K} (t : a ⟶ a) [Bicategory.Monad t] :
    HasKleisliObject t ↔
      @HasEilenbergMooreObject Kᵒᵖ _ (op a) t.op (Bicategory.Monad.opMonad t) := by
  let _ := Bicategory.Monad.opMonad t
  constructor
  · rintro ⟨k, kl, hkl⟩
    exact ⟨⟨op k, kl.toOpRightAlgebra,
      (Bicategory.Monad.isKleisliObject_iff_isEilenbergMoore_op kl).mp hkl⟩⟩
  · rintro ⟨⟨⟨k⟩, alg, halg⟩⟩
    refine ⟨⟨k, Bicategory.Monad.KleisliAlgebra.ofOpRightAlgebra alg, ?_⟩⟩
    exact (Bicategory.Monad.isKleisliObject_iff_isEilenbergMoore_op _).mpr halg

/-- From any `HasKleisliObject t` in an `EnrichedTwoCategory K`, Kleisli duality recovers an
internal adjunction `kl.hom ⊣ u` in `K` between `a` and the Kleisli apex. -/
theorem HasKleisliObject.exists_adj {K : Type u} [EnrichedTwoCategory.{w, v} K] {a : K}
    (t : a ⟶ a) [Bicategory.Monad t] [HasKleisliObject t] :
    ∃ (k : K) (f : a ⟶ k) (u : k ⟶ a), Nonempty (f ⊣ u) ∧ Nonempty (f ≫ u ≅ t) := by
  let _ := Bicategory.Monad.opMonad t
  have _ : HasEilenbergMooreObject (K := Kᵒᵖ) t.op :=
    (hasKleisliObject_iff_op_hasEilenbergMooreObject t).mp ‹_›
  let eOp : Kᵒᵖ := HasEilenbergMooreObject.emObj (K := Kᵒᵖ) t.op
  let algOp := HasEilenbergMooreObject.emAlg (K := Kᵒᵖ) t.op
  let uOp : op a ⟶ eOp := Bicategory.Monad.IsEilenbergMoore.freeHom algOp
  let adjOp : uOp ⊣ algOp.hom := HasEilenbergMooreObject.adj (K := Kᵒᵖ) t.op
  let isoOp : uOp ≫ algOp.hom ≅ t.op := Bicategory.Monad.IsEilenbergMoore.monadIso algOp
  have hR_op : algOp.hom ◁ adjOp.unit ≫ (α_ algOp.hom uOp algOp.hom).inv ≫
      adjOp.counit ▷ algOp.hom = (ρ_ algOp.hom).hom ≫ (λ_ algOp.hom).inv := by
    calc
      algOp.hom ◁ adjOp.unit ≫ (α_ algOp.hom uOp algOp.hom).inv ≫ adjOp.counit ▷ algOp.hom
        = rightZigzag adjOp.unit adjOp.counit := by dsimp only [rightZigzag]; bicategory
      _ = (ρ_ algOp.hom).hom ≫ (λ_ algOp.hom).inv := adjOp.right_triangle
  have hL_op : adjOp.unit ▷ uOp ≫ (α_ uOp algOp.hom uOp).hom ≫ uOp ◁ adjOp.counit =
      (λ_ uOp).hom ≫ (ρ_ uOp).inv := by
    calc
      adjOp.unit ▷ uOp ≫ (α_ uOp algOp.hom uOp).hom ≫ uOp ◁ adjOp.counit
        = leftZigzag adjOp.unit adjOp.counit := by dsimp only [leftZigzag]; bicategory
      _ = (λ_ uOp).hom ≫ (ρ_ uOp).inv := adjOp.left_triangle
  refine ⟨unop eOp, algOp.hom.unop, uOp.unop,
    ⟨{ unit := adjOp.unit.unop2
       counit := adjOp.counit.unop2
       left_triangle := by
         calc
           leftZigzag adjOp.unit.unop2 adjOp.counit.unop2
             = adjOp.unit.unop2 ▷ algOp.hom.unop ≫
                 (α_ algOp.hom.unop uOp.unop algOp.hom.unop).hom ≫
                 algOp.hom.unop ◁ adjOp.counit.unop2 := by dsimp only [leftZigzag]; bicategory
           _ = (λ_ algOp.hom.unop).hom ≫ (ρ_ algOp.hom.unop).inv :=
             congrArg Bicategory.Opposite.Hom2.unop2 hR_op
       right_triangle := by
         calc
           rightZigzag adjOp.unit.unop2 adjOp.counit.unop2
             = uOp.unop ◁ adjOp.unit.unop2 ≫
                 (α_ uOp.unop algOp.hom.unop uOp.unop).inv ≫
                 adjOp.counit.unop2 ▷ uOp.unop := by dsimp only [rightZigzag]; bicategory
           _ = (ρ_ uOp.unop).hom ≫ (λ_ uOp.unop).inv :=
             congrArg Bicategory.Opposite.Hom2.unop2 hL_op }⟩,
    ⟨(Bicategory.Opposite.unopFunctor (op a) (op a)).mapIso isoOp⟩⟩

end EnrichedTwoCategory

end KleisliDuality

/-! ### Idempotent Enriched Monads and Reflective Enriched Subcategories -/

section IdempotentEnrichedMonads

open CategoryTheory.MonoidalCategory

namespace EnrichedMonad

section GeneralMonoidalBase

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
variable {C : Type u} [EnrichedCategory V C]

/-- A `V`-enriched monad `T : EnrichedMonad V C` is *idempotent* if every multiplication component
`T.μ.homApp X` is an isomorphism in `ForgetEnrichment V C`. -/
class IsIdempotentEnrichedMonad (T : EnrichedMonad V C) : Prop where
  /-- Componentwise invertibility of `T.μ` in `ForgetEnrichment V C`. -/
  isIso_μ (X : C) : IsIso (T.μ.homApp X)

attribute [instance] IsIdempotentEnrichedMonad.isIso_μ

/-- Definitional characterization of `IsIdempotentEnrichedMonad T`. -/
theorem isIdempotentEnrichedMonad_iff (T : EnrichedMonad V C) :
    T.IsIdempotentEnrichedMonad ↔ ∀ X : C, IsIso (T.μ.homApp X) :=
  ⟨fun h ↦ h.isIso_μ, fun h ↦ ⟨h⟩⟩

/-- `T : EnrichedMonad V C` is idempotent if and only if its underlying ordinary monad
`T.toForgetMonad : Monad (ForgetEnrichment V C)` is idempotent. -/
theorem isIdempotentEnrichedMonad_iff_toForgetMonad (T : EnrichedMonad V C) :
    T.IsIdempotentEnrichedMonad ↔ T.toForgetMonad.IsIdempotent := by
  rw [isIdempotentEnrichedMonad_iff, Monad.isIdempotent_iff]
  constructor
  · intro h
    have _ : ∀ X : ForgetEnrichment V C, IsIso (T.toForgetMonad.μ.app X) := fun X ↦
      h (ForgetEnrichment.to V X)
    exact NatIso.isIso_of_isIso_app T.toForgetMonad.μ
  · intro h X
    exact inferInstanceAs (IsIso (T.toForgetMonad.μ.app (ForgetEnrichment.of V X)))

/-- Instance propagating `T.IsIdempotentEnrichedMonad` to `T.toForgetMonad.IsIdempotent`. -/
instance instIsIdempotentToForgetMonad (T : EnrichedMonad V C) [T.IsIdempotentEnrichedMonad] :
    T.toForgetMonad.IsIdempotent :=
  (isIdempotentEnrichedMonad_iff_toForgetMonad T).mp ‹_›

/-- Genuine `V`-natural inverse `T ⟶ T ∘ T` of `T.μ` for an idempotent enriched monad `T`. -/
noncomputable def μInvVNatTrans (T : EnrichedMonad V C) [T.IsIdempotentEnrichedMonad] :
    EnrichedVNatTrans V T.toEnrichedFunctor (T.toEnrichedFunctor.comp V T.toEnrichedFunctor) :=
  T.μ.invOfIsIso

/-- Right inverse law `T.μ.vcomp T.μInvVNatTrans = id`. -/
@[simp] theorem μ_vcomp_μInvVNatTrans (T : EnrichedMonad V C) [T.IsIdempotentEnrichedMonad] :
    T.μ.vcomp T.μInvVNatTrans = EnrichedVNatTrans.id _ :=
  T.μ.vcomp_invOfIsIso

/-- Left inverse law `T.μInvVNatTrans.vcomp T.μ = id`. -/
@[simp] theorem μInvVNatTrans_vcomp_μ (T : EnrichedMonad V C) [T.IsIdempotentEnrichedMonad] :
    T.μInvVNatTrans.vcomp T.μ = EnrichedVNatTrans.id _ :=
  T.μ.invOfIsIso_vcomp

/-- Over any monoidal category `V`, `T` is idempotent if and only if its left- and right-whiskered
units coincide componentwise (`η_{T X} = T(η_X)` in `V`). -/
theorem whiskerLeft_η_eq_whiskerRight_η_iff (T : EnrichedMonad V C) :
    (∀ X : C, T.η.app (T.obj X) = T.η.app X ≫ T.map X (T.obj X)) ↔
      T.IsIdempotentEnrichedMonad := by
  rw [isIdempotentEnrichedMonad_iff_toForgetMonad]
  constructor
  · intro h
    refine Monad.IsIdempotent.of_η_app_eq_map_η fun X ↦ ?_
    exact congrArg (ForgetEnrichment.homOf V) (h (ForgetEnrichment.to V X))
  · intro h X
    exact congrArg (ForgetEnrichment.homTo V)
      (T.toForgetMonad.η_app_obj_eq_map_η (ForgetEnrichment.of V X))

/-- Five-way equivalence characterizing `IsIdempotentEnrichedMonad T` over an arbitrary monoidal
category `V`. -/
theorem isIdempotentEnrichedMonad_tfae (T : EnrichedMonad V C) :
    List.TFAE
      [ T.IsIdempotentEnrichedMonad
      , ∃ β : EnrichedVNatTrans V T.toEnrichedFunctor
          (T.toEnrichedFunctor.comp V T.toEnrichedFunctor),
          T.μ.vcomp β = EnrichedVNatTrans.id _ ∧ β.vcomp T.μ = EnrichedVNatTrans.id _
      , ∀ X : C, IsIso (T.η.homApp (T.obj X))
      , ∀ X : C, IsIso (T.toEnrichedFunctor.forget.map (T.η.homApp X))
      , ∀ X : C, T.η.app (T.obj X) = T.η.app X ≫ T.map X (T.obj X) ] := by
  tfae_have 1 → 2 := fun h ↦
    ⟨@μInvVNatTrans V _ _ C _ T h, @μ_vcomp_μInvVNatTrans V _ _ C _ T h,
      @μInvVNatTrans_vcomp_μ V _ _ C _ T h⟩
  tfae_have 2 → 1 := by
    rintro ⟨β, h₁, h₂⟩
    refine ⟨fun X ↦ ⟨⟨β.homApp X, ?_, ?_⟩⟩⟩
    · simpa using congrArg (fun γ ↦ γ.homApp X) h₁
    · simpa using congrArg (fun γ ↦ γ.homApp X) h₂
  tfae_have 1 → 3 := fun h X ↦ by
    have _ := (isIdempotentEnrichedMonad_iff_toForgetMonad T).mp h
    exact inferInstanceAs (IsIso (T.toForgetMonad.η.app (T.toForgetMonad.obj
      (ForgetEnrichment.of V X))))
  tfae_have 3 → 1 := fun h ↦
    (isIdempotentEnrichedMonad_iff_toForgetMonad T).mpr
      (Monad.IsIdempotent.of_isIso_η_app_obj fun X ↦ h (ForgetEnrichment.to V X))
  tfae_have 1 → 4 := fun h X ↦ by
    have _ := (isIdempotentEnrichedMonad_iff_toForgetMonad T).mp h
    exact inferInstanceAs (IsIso (T.toForgetMonad.map
      (T.toForgetMonad.η.app (ForgetEnrichment.of V X))))
  tfae_have 4 → 1 := fun h ↦
    (isIdempotentEnrichedMonad_iff_toForgetMonad T).mpr
      (Monad.IsIdempotent.of_isIso_map_η_app fun X ↦ h (ForgetEnrichment.to V X))
  tfae_have 5 ↔ 1 := whiskerLeft_η_eq_whiskerRight_η_iff T
  tfae_finish

/-- An object `X : C` is `T`-local if `T.η.homApp X` is an isomorphism in `ForgetEnrichment V C`. -/
def IsLocalObject (T : EnrichedMonad V C) (X : C) : Prop :=
  IsIso (T.η.homApp X)

/-- Every free image `T.obj X` of an idempotent enriched monad `T` is `T`-local. -/
theorem isLocalObject_obj (T : EnrichedMonad V C) [T.IsIdempotentEnrichedMonad] (X : C) :
    T.IsLocalObject (T.obj X) :=
  inferInstanceAs (IsIso (T.toForgetMonad.η.app (T.toForgetMonad.obj (ForgetEnrichment.of V X))))

/-- For any algebra `X : T.Algebra` over an idempotent enriched monad `T`, `eHomComp V X.a
(T.η.app X.A) = eId V (T.obj X.A)`. -/
theorem Algebra.eHomComp_a_η (T : EnrichedMonad V C) [T.IsIdempotentEnrichedMonad]
    (X : T.Algebra) :
    eHomComp V X.a (T.η.app X.A) = eId V (T.obj X.A) := by
  let X₀ : T.toForgetMonad.Algebra := (Algebra.equivForgetAlgebra T).functor.obj X
  have h := Monad.Algebra.a_comp_η_app X₀
  have hto := congrArg (ForgetEnrichment.homTo V) h
  rwa [homTo_comp_eq_eHomComp, ForgetEnrichment.homTo_id] at hto

/-- Every carrier `X.A` of an algebra `X : T.Algebra` over an idempotent enriched monad is
`T`-local. -/
theorem Algebra.isLocalObject (T : EnrichedMonad V C) [T.IsIdempotentEnrichedMonad]
    (X : T.Algebra) : T.IsLocalObject X.A :=
  ⟨⟨ForgetEnrichment.homOf V X.a, X.unit_homOf,
    (homOf_eHomComp V X.a (T.η.app X.A)).symm.trans
      ((congrArg (ForgetEnrichment.homOf V) (Algebra.eHomComp_a_η T X)).trans
        (ForgetEnrichment.homTo_id V _).symm)⟩⟩

/-- Dedicated `V`-enriched full subcategory of `T`-local objects in `C`. -/
@[ext]
structure LocalEnrichedSubcategory (T : EnrichedMonad V C) : Type u where
  /-- Underlying object in `C`. -/
  obj : C
  /-- Proof that `obj` is `T`-local. -/
  isLocal : T.IsLocalObject obj

/-- Ordinary category structure on `T.LocalEnrichedSubcategory` via global elements. -/
instance LocalEnrichedSubcategory.instCategory (T : EnrichedMonad V C) :
    Category T.LocalEnrichedSubcategory where
  Hom X Y := ForgetEnrichment.of V X.obj ⟶ ForgetEnrichment.of V Y.obj
  id X := 𝟙 (ForgetEnrichment.of V X.obj)
  comp f g := f ≫ g

/-- Canonical `EnrichedOrdinaryCategory V` (and hence `EnrichedCategory V`) structure on
`T.LocalEnrichedSubcategory` inherited from `C`. -/
instance LocalEnrichedSubcategory.instEnrichedOrdinaryCategory (T : EnrichedMonad V C) :
    EnrichedOrdinaryCategory V T.LocalEnrichedSubcategory where
  Hom X Y := X.obj ⟶[V] Y.obj
  id X := eId V X.obj
  comp X Y Z := eComp V X.obj Y.obj Z.obj
  id_comp X Y := e_id_comp V X.obj Y.obj
  comp_id X Y := e_comp_id V X.obj Y.obj
  assoc W X Y Z := e_assoc V W.obj X.obj Y.obj Z.obj
  homEquiv :=
    { toFun f := ForgetEnrichment.homTo V f
      invFun u := ForgetEnrichment.homOf V u
      left_inv _ := rfl
      right_inv _ := rfl }
  homEquiv_id X := ForgetEnrichment.homTo_id V (ForgetEnrichment.of V X.obj)
  homEquiv_comp _ _ := Category.assoc _ _ _

/-- Canonical `V`-fully-faithful inclusion `V`-functor `T.LocalEnrichedSubcategory → C`. -/
def localInclusionEnrichedFunctor (T : EnrichedMonad V C) :
    EnrichedFunctor V T.LocalEnrichedSubcategory C where
  obj X := X.obj
  map X Y := 𝟙 (X.obj ⟶[V] Y.obj)
  map_id _ := Category.comp_id _
  map_comp X Y Z :=
    (Category.comp_id (eComp V X.obj Y.obj Z.obj)).trans <|
      (Category.id_comp (eComp V X.obj Y.obj Z.obj)).symm.trans <|
        congrArg (· ≫ eComp V X.obj Y.obj Z.obj)
          ((tensorHom_id _ _).trans (id_whiskerRight _ _)).symm

/-- Object action of `localInclusionEnrichedFunctor T`. -/
@[simp, grind =] lemma localInclusionEnrichedFunctor_obj (T : EnrichedMonad V C)
    (X : T.LocalEnrichedSubcategory) :
    (localInclusionEnrichedFunctor T).obj X = X.obj := rfl

/-- Hom-object action of `localInclusionEnrichedFunctor T`. -/
@[simp, grind =] lemma localInclusionEnrichedFunctor_map (T : EnrichedMonad V C)
    (X Y : T.LocalEnrichedSubcategory) :
    (localInclusionEnrichedFunctor T).map X Y = 𝟙 (X.obj ⟶[V] Y.obj) := rfl

/-- `localInclusionEnrichedFunctor T` is `V`-fully-faithful. -/
theorem isFullyFaithful_localInclusionEnrichedFunctor (T : EnrichedMonad V C) :
    (localInclusionEnrichedFunctor T).IsFullyFaithful V :=
  fun X Y ↦ inferInstanceAs (IsIso (𝟙 (X.obj ⟶[V] Y.obj)))

/-- When `T` is idempotent, `T` factors through a `V`-enriched reflector
`C → T.LocalEnrichedSubcategory`. -/
def localReflectorEnrichedFunctor (T : EnrichedMonad V C) [T.IsIdempotentEnrichedMonad] :
    EnrichedFunctor V C T.LocalEnrichedSubcategory where
  obj X := ⟨T.obj X, T.isLocalObject_obj X⟩
  map X Y := T.map X Y
  map_id X := T.map_id X
  map_comp X Y Z := T.map_comp X Y Z

/-- Object action of `localReflectorEnrichedFunctor T`. -/
@[simp, grind =] lemma localReflectorEnrichedFunctor_obj (T : EnrichedMonad V C)
    [T.IsIdempotentEnrichedMonad] (X : C) :
    (localReflectorEnrichedFunctor T).obj X = ⟨T.obj X, T.isLocalObject_obj X⟩ := rfl

/-- Hom-object action of `localReflectorEnrichedFunctor T`. -/
@[simp, grind =] lemma localReflectorEnrichedFunctor_map (T : EnrichedMonad V C)
    [T.IsIdempotentEnrichedMonad] (X Y : C) :
    (localReflectorEnrichedFunctor T).map X Y = T.map X Y := rfl

/-- Restricted unit `V`-natural transformation on `T.LocalEnrichedSubcategory`, whose components
are isomorphisms. -/
def localUnitVNatTrans (T : EnrichedMonad V C) [T.IsIdempotentEnrichedMonad] :
    EnrichedVNatTrans V (EnrichedFunctor.id V T.LocalEnrichedSubcategory)
      ((localInclusionEnrichedFunctor T).comp V (localReflectorEnrichedFunctor T)) where
  app Y := T.η.app Y.obj
  naturality Y₁ Y₂ :=
    (T.η.naturality Y₁.obj Y₂.obj).trans (congrArg (· ≫ _) (Category.id_comp _).symm)

/-- Reflective `V`-enriched adjunction `localReflectorEnrichedFunctor T ⊣_V
localInclusionEnrichedFunctor T` for any idempotent enriched monad `T`. -/
noncomputable def localReflectorEnrichedAdjunction (T : EnrichedMonad V C)
    [T.IsIdempotentEnrichedMonad] :
    EnrichedAdjunction V (localReflectorEnrichedFunctor T) (localInclusionEnrichedFunctor T) :=
  let hIso : ∀ Y : T.LocalEnrichedSubcategory, IsIso ((localUnitVNatTrans T).homApp Y) := fun Y ↦
    let iIso := @asIso _ _ _ _ (T.η.homApp Y.obj) Y.isLocal
    let v : 𝟙_ V ⟶ (T.obj Y.obj ⟶[V] Y.obj) := ForgetEnrichment.homTo V iIso.inv
    ⟨⟨ForgetEnrichment.homOf V v,
      (homOf_eHomComp V _ _).symm.trans <|
        (congrArg (ForgetEnrichment.homOf V)
          ((homTo_comp_eq_eHomComp V iIso.hom iIso.inv).symm.trans
            ((congrArg (ForgetEnrichment.homTo V) iIso.hom_inv_id).trans
              (ForgetEnrichment.homTo_id V _)))).trans
          (ForgetEnrichment.homOf_eId V Y),
      (homOf_eHomComp V _ _).symm.trans <|
        (congrArg (ForgetEnrichment.homOf V)
          ((homTo_comp_eq_eHomComp V iIso.inv iIso.hom).symm.trans
            ((congrArg (ForgetEnrichment.homTo V) iIso.inv_hom_id).trans
              (ForgetEnrichment.homTo_id V _)))).trans
          (ForgetEnrichment.homOf_eId V ((localReflectorEnrichedFunctor T).obj Y.obj))⟩⟩
  let ε := @EnrichedVNatTrans.invOfIsIso V _ _ _ _ _ _ _ _ (localUnitVNatTrans T) hIso
  let hε := @EnrichedVNatTrans.vcomp_invOfIsIso V _ _ _ _ _ _ _ _ (localUnitVNatTrans T) hIso
  { unit :=
      { app X := T.η.app X
        naturality X Y :=
          (T.η.naturality X Y).trans (congrArg (· ≫ _) (Category.comp_id _).symm) }
    counit := ε
    left_triangle X := by
      have hX : T.η.app X ≫ T.map X (T.obj X) = T.η.app (T.obj X) :=
        (((whiskerLeft_η_eq_whiskerRight_η_iff T).mpr ‹_›) X).symm
      exact (congrArg (fun u ↦ eHomComp V u (ε.app ⟨T.obj X, T.isLocalObject_obj X⟩)) hX).trans
        (congrArg (fun γ ↦ γ.app ⟨T.obj X, T.isLocalObject_obj X⟩) hε)
    right_triangle Y :=
      (congrArg (eHomComp V (T.η.app Y.obj)) (Category.comp_id _)).trans
        (congrArg (fun γ ↦ γ.app Y) hε) }

/-- Canonical `T`-algebra attached to any `T`-local object `Y : T.LocalEnrichedSubcategory` when
`T` is idempotent. -/
noncomputable def localObjToAlgebra (T : EnrichedMonad V C) [T.IsIdempotentEnrichedMonad]
    (Y : T.LocalEnrichedSubcategory) : T.Algebra :=
  (Algebra.equivForgetAlgebra T).inverse.obj
    (@Monad.algebraOfIsLocal _ _ T.toForgetMonad _ (ForgetEnrichment.of V Y.obj) Y.isLocal)

/-- Ordinary equivalence of categories `T.Algebra ≌ T.LocalEnrichedSubcategory` for any idempotent
enriched monad `T` over an arbitrary monoidal category `V`. -/
noncomputable def algebraEquivLocalEnrichedSubcategory (T : EnrichedMonad V C)
    [T.IsIdempotentEnrichedMonad] :
    T.Algebra ≌ T.LocalEnrichedSubcategory :=
  (Algebra.equivForgetAlgebra T).trans <|
    (Monad.algebraEquivLocalSubcategory T.toForgetMonad).trans
      { functor :=
          { obj Y := ⟨ForgetEnrichment.to V Y.obj,
              (T.toForgetMonad.isLocalObj_iff Y.obj).mp Y.property⟩
            map f := f.hom }
        inverse :=
          { obj Y := ⟨ForgetEnrichment.of V Y.obj,
              (T.toForgetMonad.isLocalObj_iff (ForgetEnrichment.of V Y.obj)).mpr Y.isLocal⟩
            map f := ObjectProperty.homMk f }
        unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
          ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)
        counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦
          (Category.comp_id _).trans (Category.id_comp _).symm)
        functor_unitIso_comp _ := Category.comp_id _ }

/-- When `T : EnrichedMonad V C` is idempotent, the two parallel morphisms `algHomLeft T X Y` and
`algHomRight T X Y` in `V` coincide identically for all `X, Y : T.Algebra`. -/
theorem algHomLeft_eq_algHomRight_of_isIdempotent (T : EnrichedMonad V C)
    [T.IsIdempotentEnrichedMonad] (X Y : T.Algebra) :
    algHomLeft T X Y = algHomRight T X Y := by
  let ηX : 𝟙_ V ⟶ (X.A ⟶[V] T.obj X.A) := T.η.app X.A
  let ηY : 𝟙_ V ⟶ (Y.A ⟶[V] T.obj Y.A) := T.η.app Y.A
  have hId : eWhiskerRight V ηX Y.A ≫ eWhiskerRight V X.a Y.A =
      𝟙 (T.obj X.A ⟶[V] Y.A) := by
    rw [← eWhiskerRight_eHomComp]
    have haη : eHomComp V X.a ηX = eId V (T.obj X.A) := Algebra.eHomComp_a_η T X
    rw [haη, eWhiskerRight_eId]
  change T.map X.A Y.A ≫ eWhiskerLeft V (T.obj X.A) Y.a = eWhiskerRight V X.a Y.A
  rw [← Category.comp_id (T.map X.A Y.A ≫ eWhiskerLeft V (T.obj X.A) Y.a), ← hId]
  simp only [Category.assoc]
  rw [← Category.assoc (eWhiskerLeft V (T.obj X.A) Y.a),
    eWhisker_exchange V ηX Y.a,
    ← Category.assoc (T.map X.A Y.A)]
  have hη : T.map X.A Y.A ≫ eWhiskerRight V ηX (T.obj Y.A) = eWhiskerLeft V X.A ηY :=
    (T.η.naturality X.A Y.A).symm.trans (Category.id_comp _)
  have hunit : eHomComp V ηY Y.a = eId V Y.A := Y.unit
  rw [reassoc_of% hη, ← eWhiskerLeft_eHomComp, hunit, eWhiskerLeft_eId, Category.id_comp]

section EqualizerEnrichedCharacterization

variable [HasEqualizers V]

/-- If `T : EnrichedMonad V C` is idempotent, then `forgetEnrichedFunctor T` is `V`-fully-faithful
(every equalizer inclusion `(X ⟶[V] Y) ⟶ (X.A ⟶[V] Y.A)` is an isomorphism in `V`). -/
theorem isFullyFaithful_forgetEnrichedFunctor_of_isIdempotent (T : EnrichedMonad V C)
    [T.IsIdempotentEnrichedMonad] :
    (forgetEnrichedFunctor T).IsFullyFaithful V := fun X Y ↦
  let halg := algHomLeft_eq_algHomRight_of_isIdempotent T X Y
  let hcond : 𝟙 (X.A ⟶[V] Y.A) ≫ algHomLeft T X Y =
      𝟙 (X.A ⟶[V] Y.A) ≫ algHomRight T X Y :=
    (Category.id_comp _).trans (halg.trans (Category.id_comp _).symm)
  ⟨⟨equalizer.lift (𝟙 (X.A ⟶[V] Y.A)) hcond,
    equalizer.hom_ext <|
      (Category.assoc _ _ _).trans <|
        (congrArg ((forgetEnrichedFunctor T).map X Y ≫ ·) (equalizer.lift_ι _ _)).trans <|
          (Category.comp_id _).trans (Category.id_comp _).symm,
    equalizer.lift_ι _ _⟩⟩

/-- Over any monoidal category `V` with equalizers, `forgetEnrichedFunctor T` is `V`-fully-faithful
if and only if `T` is an idempotent enriched monad. -/
theorem isFullyFaithful_forgetEnrichedFunctor_iff_isIdempotent (T : EnrichedMonad V C) :
    (forgetEnrichedFunctor T).IsFullyFaithful V ↔ T.IsIdempotentEnrichedMonad := by
  refine ⟨fun hFF ↦ ?_, fun hIdem ↦ by
    have _ := hIdem
    exact isFullyFaithful_forgetEnrichedFunctor_of_isIdempotent T⟩
  rw [isIdempotentEnrichedMonad_iff_toForgetMonad]
  have hFull : T.toForgetMonad.forget.Full :=
    { map_surjective {X₀ Y₀} g := by
        let X : T.Algebra := (Algebra.equivForgetAlgebra T).inverse.obj X₀
        let Y : T.Algebra := (Algebra.equivForgetAlgebra T).inverse.obj Y₀
        let eIso := @asIso _ _ _ _ ((forgetEnrichedFunctor T).map X Y) (hFF X Y)
        let u : 𝟙_ V ⟶ (X ⟶[V] Y) := ForgetEnrichment.homTo V g ≫ eIso.inv
        let φ : X ⟶ Y := (eHomEquiv V).symm u
        refine ⟨(Algebra.equivForgetAlgebra T).functor.map φ, ?_⟩
        change ForgetEnrichment.homOf V (AlgebraHom.f φ) = g
        have hu : AlgebraHom.f φ = ForgetEnrichment.homTo V g := by
          rw [← Algebra.eHomEquiv_comp_ι φ, Equiv.apply_symm_apply]
          exact (Category.assoc _ _ _).trans <|
            (congrArg (ForgetEnrichment.homTo V g ≫ ·) eIso.inv_hom_id).trans (Category.comp_id _)
        exact (congrArg (ForgetEnrichment.homOf V) hu).trans (ForgetEnrichment.homOf_homTo V g) }
  exact @Monad.IsIdempotent.of_full_forget _ _ T.toForgetMonad hFull

/-- Enriched comparison `V`-functor `T.Algebra → T.LocalEnrichedSubcategory` for an idempotent
enriched monad `T`. -/
noncomputable def algebraToLocalEnrichedFunctor (T : EnrichedMonad V C)
    [T.IsIdempotentEnrichedMonad] :
    EnrichedFunctor V T.Algebra T.LocalEnrichedSubcategory where
  obj X := ⟨X.A, Algebra.isLocalObject T X⟩
  map X Y := (forgetEnrichedFunctor T).map X Y
  map_id X := (forgetEnrichedFunctor T).map_id X
  map_comp X Y Z := (forgetEnrichedFunctor T).map_comp X Y Z

/-- Enriched inverse `V`-functor `T.LocalEnrichedSubcategory → T.Algebra` for an idempotent
enriched monad `T`. -/
noncomputable def localToAlgebraEnrichedFunctor (T : EnrichedMonad V C)
    [T.IsIdempotentEnrichedMonad] :
    EnrichedFunctor V T.LocalEnrichedSubcategory T.Algebra where
  obj Y := localObjToAlgebra T Y
  map Y₁ Y₂ :=
    equalizer.lift (𝟙 (Y₁.obj ⟶[V] Y₂.obj)) <|
      (Category.id_comp _).trans <|
        (algHomLeft_eq_algHomRight_of_isIdempotent T (localObjToAlgebra T Y₁)
          (localObjToAlgebra T Y₂)).trans
          (Category.id_comp _).symm
  map_id Y := equalizer.hom_ext <|
    (Category.assoc _ _ _).trans <|
      (congrArg (eId V Y.obj ≫ ·) (equalizer.lift_ι _ _)).trans <|
        (Category.comp_id _).trans (equalizer.lift_ι _ _).symm
  map_comp Y₁ Y₂ Y₃ := equalizer.hom_ext <|
    have hL : (eComp V Y₁.obj Y₂.obj Y₃.obj ≫ _) ≫ _ = eComp V Y₁.obj Y₂.obj Y₃.obj :=
      (Category.assoc _ _ _).trans <|
        (congrArg (eComp V Y₁.obj Y₂.obj Y₃.obj ≫ ·) (equalizer.lift_ι _ _)).trans
          (Category.comp_id _)
    have hR : ((_ ⊗ₘ _) ≫ _) ≫ _ = eComp V Y₁.obj Y₂.obj Y₃.obj :=
      (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) (equalizer.lift_ι _ _)).trans <|
          (tensorHom_comp_tensorHom_assoc _ _ _ _ _).trans <|
            (congrArg (· ≫ eComp V Y₁.obj Y₂.obj Y₃.obj)
              ((congrArg₂ tensorHom (equalizer.lift_ι _ _) (equalizer.lift_ι _ _)).trans
                ((tensorHom_id _ _).trans (id_whiskerRight _ _)))).trans
              (Category.id_comp _)
    hL.trans hR.symm

/-- `algebraToLocalEnrichedFunctor T` is `V`-fully-faithful and essentially surjective on
underlying categories. -/
theorem isFullyFaithful_algebraToLocalEnrichedFunctor (T : EnrichedMonad V C)
    [T.IsIdempotentEnrichedMonad] :
    (algebraToLocalEnrichedFunctor T).IsFullyFaithful V :=
  isFullyFaithful_forgetEnrichedFunctor_of_isIdempotent T

end EqualizerEnrichedCharacterization
end GeneralMonoidalBase

/-! ### Positive and Negative Separating Witnesses on `Type 0` -/

section SeparatingWitnesses
open scoped MonoidalClosed

/-- `EnrichedMonad.id (Type 0) (Type 0)` is an idempotent enriched monad. -/
instance instIsIdempotentEnrichedMonadIdType :
    (EnrichedMonad.id (Type 0) (Type 0)).IsIdempotentEnrichedMonad where
  isIso_μ X := by
    have h : (EnrichedMonad.id (Type 0) (Type 0)).μ.homApp X =
        𝟙 (ForgetEnrichment.of (Type 0) X) :=
      ForgetEnrichment.homOf_eId (Type 0) X
    rw [h]
    exact inferInstanceAs (IsIso (𝟙 (ForgetEnrichment.of (Type 0) X)))

/-- `terminalTypeEnrichedMonad` is a non-identity idempotent `(Type 0)`-enriched monad. -/
instance instIsIdempotentTerminalTypeEnrichedMonad :
    terminalTypeEnrichedMonad.IsIdempotentEnrichedMonad where
  isIso_μ X := by
    have hμ : terminalTypeEnrichedMonad.μ.app X = eId (Type 0) PUnit := by
      ext; rfl
    have h : terminalTypeEnrichedMonad.μ.homApp X =
        𝟙 (ForgetEnrichment.of (Type 0) PUnit) :=
      (congrArg (ForgetEnrichment.homOf (Type 0)) hμ).trans
        (ForgetEnrichment.homOf_eId (Type 0) PUnit)
    exact ⟨⟨𝟙 (ForgetEnrichment.of (Type 0) PUnit), h, h⟩⟩

/-- Ordinary writer monad `X ↦ X × Bool` on `Type 0` with unit `(x, true)` and conjunction
multiplication `(x, b₁ && b₂)`. -/
def boolWriterOrdinaryMonad : Monad (Type 0) where
  obj X := X × Bool
  map f := ↾fun p ↦ (f p.1, p.2)
  map_id _ := rfl
  map_comp _ _ := rfl
  η := { app _ := ↾fun x ↦ (x, true) }
  μ := { app _ := ↾fun p ↦ (p.1.1, p.1.2 && p.2) }
  assoc _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ⟨⟨⟨_, b₁⟩, b₂⟩, b₃⟩ ↦
    Prod.ext rfl (Bool.and_assoc b₁ b₂ b₃)
  left_unit _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ⟨_, b⟩ ↦
    Prod.ext rfl (Bool.and_true b)
  right_unit _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ⟨_, b⟩ ↦
    Prod.ext rfl (Bool.true_and b)
/-- `(Type 0)`-enriched writer monad `X ↦ X × Bool` obtained from `boolWriterOrdinaryMonad`. -/
noncomputable def boolWriterEnrichedMonad : EnrichedMonad (Type 0) (Type 0) :=
  EnrichedMonad.ofTypeMonad boolWriterOrdinaryMonad
/-- `boolWriterEnrichedMonad` is NOT an idempotent enriched monad (`|(PUnit × Bool) × Bool| = 4`
whereas `|PUnit × Bool| = 2`, and its left- and right-whiskered units disagree on `((), false)`). -/
theorem not_isIdempotentEnrichedMonad_boolWriter :
    ¬ boolWriterEnrichedMonad.IsIdempotentEnrichedMonad := by
  intro h
  have hη := ((whiskerLeft_η_eq_whiskerRight_η_iff boolWriterEnrichedMonad).mpr h) PUnit
  have hp : ((PUnit.unit, false), true) = ((PUnit.unit, true), false) :=
    congrArg (fun k ↦ (TypeCat.Hom.hom' (k.hom'.toFun PUnit.unit)).toFun (PUnit.unit, false)) hη
  exact Bool.noConfusion (congrArg (fun p : (PUnit × Bool) × Bool ↦ p.2) hp)

/-- Non-vacuity and separation theorem: `(Type 0)`-enriched monads admit both nontrivial idempotent
monads (`terminalTypeEnrichedMonad ≠ id`) and non-idempotent monads (`boolWriterEnrichedMonad`). -/
theorem exists_idempotent_and_non_idempotent_enrichedMonad_type :
    (∃ T₁ : EnrichedMonad (Type 0) (Type 0),
      T₁.IsIdempotentEnrichedMonad ∧ T₁ ≠ EnrichedMonad.id (Type 0) (Type 0)) ∧
    (∃ T₂ : EnrichedMonad (Type 0) (Type 0), ¬ T₂.IsIdempotentEnrichedMonad) :=
  ⟨⟨terminalTypeEnrichedMonad, inferInstance, terminalTypeEnrichedMonad_ne_id⟩,
    ⟨boolWriterEnrichedMonad, not_isIdempotentEnrichedMonad_boolWriter⟩⟩

end SeparatingWitnesses

end EnrichedMonad

end IdempotentEnrichedMonads

end CategoryTheory
