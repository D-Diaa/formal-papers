module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.Yoneda

import PaperLib.CategoryTheory.Bicategory.Homotopy

/-!
# Strict Functor Bicategories and the Bicategorical Yoneda Lemma

Pseudofunctor bicategories inherit strictness from any strict target bicategory regardless of
whether the source bicategory is strict, contravariant `Cat`-valued pseudofunctors satisfy the
universe-polymorphic bicategorical Yoneda lemma, and `CategoryTheory.Bicategory.yoneda` is locally
an equivalence reflecting `2`-isomorphisms and internal equivalences:

1. **Extensionality for strong transformations and strictness of functor bicategories**:
   Strong transformations `η, θ : F ⟶ G` in `B ⥤ᵖ C` agree iff their object components agree and
   their naturality `2`-isomorphisms agree up to `eqToHom` transport (`StrongTrans.ext_of_app_eq`,
   `StrongTrans.ext`, `StrongTrans.ext_iff`). Whenever `[Bicategory.Strict C]` holds, `B ⥤ᵖ C`
   satisfies `Bicategory.Strict (B ⥤ᵖ C)` (`StrongTrans.instStrict`); in particular,
   `Bᵒᵖ ⥤ᵖ Cat.{w, v}` is strict for every bicategory `B` (`Bicategory.strict_presheafCat`).
2. **The bicategorical Yoneda lemma**:
   For `x : B` and `F : Bᵒᵖ ⥤ᵖ Cat.{w, v}`, evaluating at `op x` and `𝟙 x` defines
   `Bicategory.yonedaEval`, commuting strictly with postcomposition (`yonedaEval_comp_app`).
   Sending `u : F.obj (op x)` to `f ↦ (F.map f.op).toFunctor.obj u` with naturality
   `(F.mapComp f.op k).hom` (inverse `(F.mapComp f.op k).inv`) defines `Bicategory.yonedaLift`,
   assembling via `yonedaLemmaUnitIso` and `yonedaLemmaCounitIso` into
   `Bicategory.yonedaLemmaEquiv : (yoneda.obj x ⟶ F) ≌ F.obj (op x)`.
3. **Local equivalence, conservativity, and equivalence detection for `Bicategory.yoneda`**:
   Left unitors `λ_ f` define `yonedaMapFunctorCompEvalIso :
   yoneda.mapFunctor x x' ⋙ yonedaEval x (yoneda.obj x') ≅ 𝟭 (x ⟶ x')`, making every hom-functor
   `(yoneda (B := B)).mapFunctor x x'` an equivalence (`yoneda_mapFunctor_isEquivalence`) and
   detecting `2`-isomorphisms (`nonempty_iso_iff_yoneda_map_iso`) and internal equivalences
   (`exists_equivalence_hom_iff_yoneda_map`, `nonempty_equivalence_iff_yoneda_obj`), witnessed on
   `(LocallyDiscrete (Discrete Bool))ᵒᵖ ⥤ᵖ Cat.{0, 0}`.

## Main declarations

* `CategoryTheory.Pseudofunctor.StrongTrans.ext_of_app_eq`,
  `CategoryTheory.Pseudofunctor.StrongTrans.ext`,
  `CategoryTheory.Pseudofunctor.StrongTrans.ext_of_heq`,
  `CategoryTheory.Pseudofunctor.StrongTrans.ext_iff`: extensionality for strong transformations.
* `CategoryTheory.Pseudofunctor.StrongTrans.instStrict`,
  `CategoryTheory.Bicategory.strict_presheafCat`: strictness of `B ⥤ᵖ C` and `Bᵒᵖ ⥤ᵖ Cat.{w, v}`.
* `CategoryTheory.Bicategory.yonedaEval`, `CategoryTheory.Bicategory.yonedaLift`,
  `CategoryTheory.Bicategory.yonedaLemmaUnitIso`, `CategoryTheory.Bicategory.yonedaLemmaCounitIso`,
  `CategoryTheory.Bicategory.yonedaLemmaEquiv`,
  `CategoryTheory.Bicategory.instIsEquivalenceYonedaEval`,
  `CategoryTheory.Bicategory.instIsEquivalenceYonedaLift`: bicategorical Yoneda equivalence.
* `CategoryTheory.Bicategory.yonedaMapFunctorCompEvalIso`,
  `CategoryTheory.Bicategory.yoneda_mapFunctor_isEquivalence`,
  `CategoryTheory.Bicategory.nonempty_iso_iff_yoneda_map_iso`,
  `CategoryTheory.Bicategory.exists_equivalence_hom_iff_yoneda_map`,
  `CategoryTheory.Bicategory.nonempty_equivalence_iff_yoneda_obj`: local equivalence and
  conservativity of `Bicategory.yoneda`.
* `CategoryTheory.Bicategory.instNontrivialLocallyDiscreteBoolPresheaf`,
  `CategoryTheory.Bicategory.not_nonempty_equivalence_yoneda_locallyDiscrete_bool`,
  `CategoryTheory.Bicategory.nonempty_equivalence_yoneda_locallyDiscrete_bool_refl`:
  domain-authentic `[Nontrivial]` presheaf witnesses.
-/

public section

namespace CategoryTheory

open CategoryTheory.Bicategory

/-! ### 1. Extensionality for strong transformations and strictness of functor bicategories -/

namespace Pseudofunctor.StrongTrans

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Two strong transformations between the same pseudofunctors are equal once their object
components agree and their naturality `2`-isomorphisms agree after whiskered `eqToHom` transport. -/
theorem ext_of_app_eq {F G : B ⥤ᵖ C} {η θ : F ⟶ G} (h_app : ∀ a, η.app a = θ.app a)
    (h_nat : ∀ {a b : B} (f : a ⟶ b), (η.naturality f).hom =
      F.map f ◁ eqToHom (h_app b) ≫ (θ.naturality f).hom ≫ eqToHom (h_app a).symm ▷ G.map f) :
    η = θ := by
  cases η with | mk app₁ nat₁ _ _ _ =>
  cases θ with | mk app₂ nat₂ _ _ _ =>
  have happ : app₁ = app₂ := funext h_app
  subst happ; congr; funext a b f; ext; simpa using h_nat f

/-- Extensionality for strong transformations `η, θ : F ⟶ G` in `B ⥤ᵖ C` via `eqToHom`
conjugation of their naturality `2`-morphisms. -/
@[ext (iff := false)]
theorem ext {F G : B ⥤ᵖ C} {η θ : F ⟶ G} (h_app : ∀ a, η.app a = θ.app a)
    (h_nat : ∀ {a b : B} (f : a ⟶ b),
      eqToHom (congrArg (F.map f ≫ ·) (h_app b)).symm ≫ (η.naturality f).hom =
        (θ.naturality f).hom ≫ eqToHom (congrArg (· ≫ G.map f) (h_app a)).symm) :
    η = θ := by
  refine ext_of_app_eq h_app fun f ↦ ?_
  rw [whiskerLeft_eqToHom, eqToHom_whiskerRight]
  exact (eqToHom_comp_iff _ _ _).mp (h_nat f)

/-- Heterogeneous-equality extensionality for strong transformations `η, θ : F ⟶ G`. -/
theorem ext_of_heq {F G : B ⥤ᵖ C} {η θ : F ⟶ G} (h_app : ∀ a, η.app a = θ.app a)
    (h_nat : ∀ {a b : B} (f : a ⟶ b), (η.naturality f).hom ≍ (θ.naturality f).hom) :
    η = θ := by
  refine ext_of_app_eq h_app fun {a b} f ↦ ?_
  rw [whiskerLeft_eqToHom, eqToHom_whiskerRight]
  exact (conj_eqToHom_iff_heq _ _ _ (congrArg (· ≫ G.map f) (h_app a))).mpr (h_nat f)

/-- Biconditional characterization of equality for strong transformations `η, θ : F ⟶ G`. -/
theorem ext_iff {F G : B ⥤ᵖ C} {η θ : F ⟶ G} :
    η = θ ↔ ∃ h_app : ∀ a, η.app a = θ.app a, ∀ {a b : B} (f : a ⟶ b),
      (η.naturality f).hom =
        F.map f ◁ eqToHom (h_app b) ≫ (θ.naturality f).hom ≫ eqToHom (h_app a).symm ▷ G.map f := by
  refine ⟨fun h ↦ ?_, fun ⟨h_app, h_nat⟩ ↦ ext_of_app_eq h_app h_nat⟩
  subst h; exact ⟨fun _ ↦ rfl, fun _ ↦ by simp⟩

section TwoCellHEq

private lemma eqToHom_twoCell_heq {x y : C} {u v : x ⟶ y} (p : u = v) :
    eqToHom p ≍ 𝟙 u := by subst p; rfl

private lemma eqToHom_comp_twoCell_heq {x y : C} {u v w : x ⟶ y} (p : u = v) (α : v ⟶ w) :
    eqToHom p ≫ α ≍ α := by subst p; exact heq_of_eq (Category.id_comp α)

private lemma comp_eqToHom_twoCell_heq {x y : C} {u v w : x ⟶ y} (α : u ⟶ v) (p : v = w) :
    α ≫ eqToHom p ≍ α := by subst p; exact heq_of_eq (Category.comp_id α)

private lemma heq_twoCell_comp {x y : C} {u v w u' v' w' : x ⟶ y}
    {α : u ⟶ v} {β : v ⟶ w} {α' : u' ⟶ v'} {β' : v' ⟶ w'}
    (hu : u = u') (hv : v = v') (hw : w = w') (hα : α ≍ α') (hβ : β ≍ β') :
    α ≫ β ≍ α' ≫ β' := by subst hu hv hw hα hβ; rfl

private lemma eqToHom_as_app {F G : B ⥤ᵖ C} {u v : F ⟶ G} (h : u = v) (a : B)
    {p : u.app a = v.app a} : (eqToHom h).as.app a = eqToHom p := by subst h; rfl

end TwoCellHEq

section Strict

variable [Bicategory.Strict C]

private lemma heq_id_whiskerLeft {x y : C} {u v : x ⟶ y} (α : u ⟶ v) : 𝟙 x ◁ α ≍ α := by
  have h := leftUnitor_naturality α
  rw [Strict.leftUnitor_eqToIso, Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.hom] at h
  exact (conj_eqToHom_iff_heq _ _ (Strict.id_comp u) (Strict.id_comp v)).mp
    (((comp_eqToHom_iff _ _ _).mp h).trans (Category.assoc _ _ _))

private lemma heq_whiskerRight_id {x y : C} {u v : x ⟶ y} (α : u ⟶ v) : α ▷ 𝟙 y ≍ α := by
  have h := rightUnitor_naturality α
  rw [Strict.rightUnitor_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.hom] at h
  exact (conj_eqToHom_iff_heq _ _ (Strict.comp_id u) (Strict.comp_id v)).mp
    (((comp_eqToHom_iff _ _ _).mp h).trans (Category.assoc _ _ _))

private lemma heq_comp_whiskerLeft {x y z w : C} (u : x ⟶ y) (v : y ⟶ z)
    {p q : z ⟶ w} (α : p ⟶ q) : (u ≫ v) ◁ α ≍ u ◁ v ◁ α := by
  have h := associator_naturality_right u v α
  rw [Strict.associator_eqToIso, Strict.associator_eqToIso, eqToIso.hom, eqToIso.hom] at h
  exact (conj_eqToHom_iff_heq _ _ (Strict.assoc u v p) (Strict.assoc u v q)).mp
    (((comp_eqToHom_iff _ _ _).mp h).trans (Category.assoc _ _ _))

private lemma heq_whiskerRight_comp {x y z w : C} {p q : x ⟶ y} (α : p ⟶ q)
    (v : y ⟶ z) (t : z ⟶ w) : α ▷ (v ≫ t) ≍ α ▷ v ▷ t := by
  have h := associator_naturality_left α v t
  rw [Strict.associator_eqToIso, Strict.associator_eqToIso, eqToIso.hom, eqToIso.hom] at h
  exact ((conj_eqToHom_iff_heq _ _ (Strict.assoc p v t) (Strict.assoc q v t)).mp
    (((comp_eqToHom_iff _ _ _).mp h).trans (Category.assoc _ _ _))).symm

private lemma heq_whisker_assoc {x y z w : C} (u : x ⟶ y) {p q : y ⟶ z} (α : p ⟶ q)
    (t : z ⟶ w) : (u ◁ α) ▷ t ≍ u ◁ α ▷ t := by
  have h := associator_naturality_middle u α t
  rw [Strict.associator_eqToIso, Strict.associator_eqToIso, eqToIso.hom, eqToIso.hom] at h
  exact (conj_eqToHom_iff_heq _ _ (Strict.assoc u p t) (Strict.assoc u q t)).mp
    (((comp_eqToHom_iff _ _ _).mp h).trans (Category.assoc _ _ _))

private lemma id_naturality_heq (F : B ⥤ᵖ C) {a b : B} (f : a ⟶ b) :
    (StrongTrans.naturality (𝟙 F) f).hom ≍ 𝟙 (F.map f) := by
  rw [categoryStruct_id_naturality_hom, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv]
  exact (eqToHom_comp_twoCell_heq _ _).trans (eqToHom_twoCell_heq _)

private lemma comp_naturality_heq {F G H : B ⥤ᵖ C} (η : F ⟶ G) (θ : G ⟶ H)
    {a b : B} (f : a ⟶ b) :
    (StrongTrans.naturality (η ≫ θ) f).hom ≍
      (η.naturality f).hom ▷ θ.app b ≫
        eqToHom (Strict.assoc (η.app a) (G.map f) (θ.app b)) ≫ η.app a ◁ (θ.naturality f).hom := by
  have h_raw := categoryStruct_comp_naturality_hom η θ f
  have h_rhs :
      (α_ (F.map f) (η.app b) (θ.app b)).inv ≫ (η.naturality f).hom ▷ θ.app b ≫
          (α_ (η.app a) (G.map f) (θ.app b)).hom ≫ η.app a ◁ (θ.naturality f).hom ≫
          (α_ (η.app a) (θ.app a) (H.map f)).inv ≍
        (η.naturality f).hom ▷ θ.app b ≫
          eqToHom (Strict.assoc (η.app a) (G.map f) (θ.app b)) ≫
          η.app a ◁ (θ.naturality f).hom := by
    rw [Strict.associator_eqToIso, Strict.associator_eqToIso, Strict.associator_eqToIso,
      eqToIso.hom, eqToIso.inv]
    refine (eqToHom_comp_twoCell_heq _ _).trans ?_
    refine heq_twoCell_comp rfl rfl (Strict.assoc (η.app a) (θ.app a) (H.map f)) HEq.rfl ?_
    exact heq_twoCell_comp rfl rfl (Strict.assoc (η.app a) (θ.app a) (H.map f)) HEq.rfl
      (comp_eqToHom_twoCell_heq (η.app a ◁ (θ.naturality f).hom)
        (Strict.assoc (η.app a) (θ.app a) (H.map f)).symm)
  exact (heq_of_eq h_raw).trans h_rhs

private lemma id_comp_strongTrans {F G : B ⥤ᵖ C} (η : F ⟶ G) : 𝟙 F ≫ η = η := by
  refine ext_of_heq (fun a ↦ Strict.id_comp (η.app a)) fun {a b} f ↦ ?_
  refine (comp_naturality_heq (𝟙 F) η f).trans ?_
  have h₁ : (StrongTrans.naturality (𝟙 F) f).hom ▷ η.app b ≍ 𝟙 (F.map f ≫ η.app b) := by
    have h_id := id_naturality_heq F f
    rw [← id_whiskerRight (F.map f) (η.app b)]
    congr! 1
    · exact Strict.comp_id (F.map f)
    · exact Strict.id_comp (F.map f)
  have h₂ :
      eqToHom (Strict.assoc (StrongTrans.app (𝟙 F) a) (F.map f) (η.app b)) ≫
          StrongTrans.app (𝟙 F) a ◁ (η.naturality f).hom ≍ (η.naturality f).hom :=
    (eqToHom_comp_twoCell_heq _ _).trans (heq_id_whiskerLeft (η.naturality f).hom)
  exact (heq_twoCell_comp (by simp [categoryStruct_id_app]) (by simp [categoryStruct_id_app])
    (by simp [categoryStruct_id_app]) h₁ h₂).trans (heq_of_eq (Category.id_comp _))

private lemma comp_id_strongTrans {F G : B ⥤ᵖ C} (η : F ⟶ G) : η ≫ 𝟙 G = η := by
  refine ext_of_heq (fun a ↦ Strict.comp_id (η.app a)) fun {a b} f ↦ ?_
  refine (comp_naturality_heq η (𝟙 G) f).trans ?_
  have h₁ : (η.naturality f).hom ▷ StrongTrans.app (𝟙 G) b ≍ (η.naturality f).hom :=
    heq_whiskerRight_id (η.naturality f).hom
  have h₂ :
      eqToHom (Strict.assoc (η.app a) (G.map f) (StrongTrans.app (𝟙 G) b)) ≫
          η.app a ◁ (StrongTrans.naturality (𝟙 G) f).hom ≍ 𝟙 (η.app a ≫ G.map f) := by
    refine (eqToHom_comp_twoCell_heq _ _).trans ?_
    have h_id := id_naturality_heq G f
    rw [← whiskerLeft_id (η.app a) (G.map f)]
    congr! 1
    · exact Strict.comp_id (G.map f)
    · exact Strict.id_comp (G.map f)
  exact (heq_twoCell_comp (by simp [categoryStruct_id_app]) (by simp [categoryStruct_id_app])
    (by simp [categoryStruct_id_app]) h₁ h₂).trans (heq_of_eq (Category.comp_id _))

private lemma assoc_strongTrans {F G H I : B ⥤ᵖ C} (η : F ⟶ G) (θ : G ⟶ H) (ι : H ⟶ I) :
    (η ≫ θ) ≫ ι = η ≫ θ ≫ ι := by
  refine ext_of_heq (fun a ↦ Strict.assoc (η.app a) (θ.app a) (ι.app a)) fun {a b} f ↦ ?_
  let m₁ := (η.naturality f).hom ▷ θ.app b ▷ ι.app b
  let m₂ := η.app a ◁ (θ.naturality f).hom ▷ ι.app b
  let m₃ := η.app a ◁ θ.app a ◁ (ι.naturality f).hom
  have hm₁₂ : ((η.app a ≫ G.map f) ≫ θ.app b) ≫ ι.app b =
      η.app a ≫ (G.map f ≫ θ.app b) ≫ ι.app b := by simp
  have hm₂₃ : η.app a ≫ (θ.app a ≫ H.map f) ≫ ι.app b =
      η.app a ≫ θ.app a ≫ H.map f ≫ ι.app b := by simp
  have hL₁ :
      (StrongTrans.naturality (η ≫ θ) f).hom ▷ ι.app b ≍ m₁ ≫ eqToHom hm₁₂ ≫ m₂ := by
    have h_inner :
        (StrongTrans.naturality (η ≫ θ) f).hom ▷ ι.app b ≍
          ((η.naturality f).hom ▷ θ.app b ≫
            eqToHom (Strict.assoc (η.app a) (G.map f) (θ.app b)) ≫
            η.app a ◁ (θ.naturality f).hom) ▷ ι.app b := by
      have hc := comp_naturality_heq η θ f
      congr! 1 <;> simp [comp_app]
    refine h_inner.trans ?_
    rw [comp_whiskerRight, comp_whiskerRight, eqToHom_whiskerRight]
    refine heq_twoCell_comp rfl rfl (by simp) HEq.rfl ((eqToHom_comp_twoCell_heq _ _).trans ?_)
    exact (heq_whisker_assoc (η.app a) (θ.naturality f).hom (ι.app b)).trans
      (eqToHom_comp_twoCell_heq hm₁₂ m₂).symm
  have hL₂ :
      eqToHom (Strict.assoc ((η ≫ θ).app a) (H.map f) (ι.app b)) ≫
          (η ≫ θ).app a ◁ (ι.naturality f).hom ≍ eqToHom hm₂₃ ≫ m₃ :=
    (eqToHom_comp_twoCell_heq _ _).trans
      ((heq_comp_whiskerLeft (η.app a) (θ.app a) (ι.naturality f).hom).trans
        (eqToHom_comp_twoCell_heq hm₂₃ m₃).symm)
  have hL :
      (StrongTrans.naturality ((η ≫ θ) ≫ ι) f).hom ≍
        m₁ ≫ eqToHom hm₁₂ ≫ m₂ ≫ eqToHom hm₂₃ ≫ m₃ :=
    (comp_naturality_heq (η ≫ θ) ι f).trans
      ((heq_twoCell_comp (by simp [comp_app]) (by simp [comp_app]) (by simp [comp_app])
        hL₁ hL₂).trans (heq_of_eq (by simp only [Category.assoc])))
  have hR₁ : (η.naturality f).hom ▷ (θ ≫ ι).app b ≍ m₁ :=
    heq_whiskerRight_comp (η.naturality f).hom (θ.app b) (ι.app b)
  have hR₂ :
      eqToHom (Strict.assoc (η.app a) (G.map f) ((θ ≫ ι).app b)) ≫
          η.app a ◁ (StrongTrans.naturality (θ ≫ ι) f).hom ≍
        eqToHom hm₁₂ ≫ m₂ ≫ eqToHom hm₂₃ ≫ m₃ := by
    refine (eqToHom_comp_twoCell_heq _ _).trans ?_
    have h_inner :
        η.app a ◁ (StrongTrans.naturality (θ ≫ ι) f).hom ≍
          η.app a ◁ ((θ.naturality f).hom ▷ ι.app b ≫
            eqToHom (Strict.assoc (θ.app a) (H.map f) (ι.app b)) ≫
            θ.app a ◁ (ι.naturality f).hom) := by
      have hc := comp_naturality_heq θ ι f
      congr! 1 <;> simp [comp_app]
    refine h_inner.trans ?_
    rw [whiskerLeft_comp, whiskerLeft_comp, whiskerLeft_eqToHom]
    exact (eqToHom_comp_twoCell_heq hm₁₂ (m₂ ≫ eqToHom hm₂₃ ≫ m₃)).symm
  have hR :
      (StrongTrans.naturality (η ≫ θ ≫ ι) f).hom ≍
        m₁ ≫ eqToHom hm₁₂ ≫ m₂ ≫ eqToHom hm₂₃ ≫ m₃ :=
    (comp_naturality_heq η (θ ≫ ι) f).trans
      (heq_twoCell_comp (by simp [comp_app]) (by simp [comp_app]) (by simp [comp_app]) hR₁ hR₂)
  exact hL.trans hR.symm

variable (B C) in
/-- Whenever the target bicategory `C` is strict, the functor bicategory `B ⥤ᵖ C` of
pseudofunctors, strong transformations, and modifications is a strict bicategory, regardless of
whether `B` is strict. -/
scoped instance instStrict : Bicategory.Strict (B ⥤ᵖ C) where
  id_comp := id_comp_strongTrans
  comp_id := comp_id_strongTrans
  assoc := assoc_strongTrans
  leftUnitor_eqToIso {F G} η := by
    ext a; rw [leftUnitor_hom_as_app, Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.hom]
    exact (eqToHom_as_app (id_comp_strongTrans η) a).symm
  rightUnitor_eqToIso {F G} η := by
    ext a; rw [rightUnitor_hom_as_app, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.hom]
    exact (eqToHom_as_app (comp_id_strongTrans η) a).symm
  associator_eqToIso {F G H I} η θ ι := by
    ext a; rw [associator_hom_as_app, Strict.associator_eqToIso, eqToIso.hom, eqToIso.hom]
    exact (eqToHom_as_app (assoc_strongTrans η θ ι) a).symm

end Strict

end Pseudofunctor.StrongTrans

/-! ### 2. The bicategorical Yoneda lemma -/

namespace Bicategory

open Opposite Bicategory.Opposite Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe w v u

/-- For every bicategory `B`, the contravariant `Cat`-valued presheaf bicategory
`Bᵒᵖ ⥤ᵖ Cat.{w, v}` is a strict bicategory. -/
theorem strict_presheafCat (B : Type u) [Bicategory.{w, v} B] :
    Bicategory.Strict (Bᵒᵖ ⥤ᵖ Cat.{w, v}) :=
  inferInstance

section YonedaLemma

variable {B : Type u} [Bicategory.{w, v} B]

/-- Evaluation functor `(yoneda.obj x ⟶ F) ⥤ F.obj (op x)` sending a strong transformation
`η : yoneda.obj x ⟶ F` to `(η.app (op x)).toFunctor.obj (𝟙 x)` and a modification
`Γ : η ⟶ θ` to `(Γ.as.app (op x)).toNatTrans.app (𝟙 x)`. -/
@[expose, simps]
def yonedaEval (x : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v}) : (yoneda.obj x ⟶ F) ⥤ F.obj (op x) where
  obj η := (η.app (op x)).toFunctor.obj (𝟙 x)
  map Γ := (Γ.as.app (op x)).toNatTrans.app (𝟙 x)

/-- Definitional unfolding of `yonedaEval x F`. -/
lemma yonedaEval_def (x : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v}) :
    yonedaEval x F =
      { obj := fun η ↦ (η.app (op x)).toFunctor.obj (𝟙 x)
        map := fun Γ ↦ (Γ.as.app (op x)).toNatTrans.app (𝟙 x) } :=
  rfl

/-- Postcomposition along any strong transformation `σ : F ⟶ G` commutes strictly on objects with
`yonedaEval`. -/
@[simp]
lemma yonedaEval_comp_app (x : B) {F G : Bᵒᵖ ⥤ᵖ Cat.{w, v}}
    (η : yoneda.obj x ⟶ F) (σ : F ⟶ G) :
    (yonedaEval x G).obj (η ≫ σ) = (σ.app (op x)).toFunctor.obj ((yonedaEval x F).obj η) :=
  rfl

/-- Component functor `(unop a ⟶ x) ⥤ F.obj a` of the Yoneda extension of `u : F.obj (op x)`,
sending `f : unop a ⟶ x` to `(F.map f.op).toFunctor.obj u` and `α : f ⟶ g` to
`(F.map₂ (op2 α)).toNatTrans.app u`. -/
@[expose, simps]
def yonedaLiftObjAppFunctor (x : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v})
    (u : F.obj (op x)) (a : Bᵒᵖ) : (unop a ⟶ x) ⥤ F.obj a where
  obj f := (F.map f.op).toFunctor.obj u
  map α := (F.map₂ (op2 α)).toNatTrans.app u
  map_id f := by simp
  map_comp α β := by simp

/-- Strong naturality `2`-isomorphism in `Cat` along `k : a ⟶ b` in `Bᵒᵖ` for the Yoneda
extension of `u : F.obj (op x)`, with forward component `((F.mapComp f.op k).hom).toNatTrans.app u`
and inverse component `((F.mapComp f.op k).inv).toNatTrans.app u` at `f : unop a ⟶ x`. -/
@[expose, simps]
def yonedaLiftObjNaturality (x : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v}) (u : F.obj (op x))
    {a b : Bᵒᵖ} (k : a ⟶ b) :
    (yoneda.obj x).map k ≫ Cat.Hom.ofFunctor (yonedaLiftObjAppFunctor x F u b) ≅
      Cat.Hom.ofFunctor (yonedaLiftObjAppFunctor x F u a) ≫ F.map k where
  hom := Cat.Hom₂.ofNatTrans
    { app := fun (f : unop a ⟶ x) ↦ ((F.mapComp f.op k).hom).toNatTrans.app u
      naturality := fun {f g} (α : f ⟶ g) ↦ by
        have h := congrArg (fun m ↦ m.toNatTrans.app u) (F.map₂_whisker_right (op2 α) k)
        simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app] at h
        have hop : op2 α ▷ k = op2 (k.unop ◁ α) := rfl
        rw [hop] at h
        have h' :
            (F.map₂ (op2 (k.unop ◁ α))).toNatTrans.app u ≫
                ((F.mapComp g.op k).hom).toNatTrans.app u =
              ((F.mapComp f.op k).hom).toNatTrans.app u ≫
                (F.map k).toFunctor.map ((F.map₂ (op2 α)).toNatTrans.app u) := by
          rw [h, Category.assoc, Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app,
            Category.comp_id]
        exact h' }
  inv := Cat.Hom₂.ofNatTrans
    { app := fun (f : unop a ⟶ x) ↦ ((F.mapComp f.op k).inv).toNatTrans.app u
      naturality := fun {f g} (α : f ⟶ g) ↦ by
        have h := congrArg (fun m ↦ m.toNatTrans.app u) (F.map₂_whisker_right (op2 α) k)
        simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app] at h
        have hop : op2 α ▷ k = op2 (k.unop ◁ α) := rfl
        rw [hop] at h
        have h' :
            (F.map k).toFunctor.map ((F.map₂ (op2 α)).toNatTrans.app u) ≫
                ((F.mapComp g.op k).inv).toNatTrans.app u =
              ((F.mapComp f.op k).inv).toNatTrans.app u ≫
                (F.map₂ (op2 (k.unop ◁ α))).toNatTrans.app u := by
          rw [← cancel_epi (((F.mapComp f.op k).hom).toNatTrans.app u),
            Cat.Hom.hom_inv_id_toNatTrans_app_assoc]
          exact h.symm
        exact h' }
  hom_inv_id := by
    ext (f : unop a ⟶ x); exact Cat.Hom.hom_inv_id_toNatTrans_app (F.mapComp f.op k) u
  inv_hom_id := by
    ext (f : unop a ⟶ x); exact Cat.Hom.inv_hom_id_toNatTrans_app (F.mapComp f.op k) u

/-- Strong transformation `yoneda.obj x ⟶ F` associated to an object `u : F.obj (op x)`. -/
@[expose, simps]
def yonedaLiftObj (x : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v}) (u : F.obj (op x)) :
    yoneda.obj x ⟶ F where
  app a := Cat.Hom.ofFunctor (yonedaLiftObjAppFunctor x F u a)
  naturality k := yonedaLiftObjNaturality x F u k
  naturality_naturality {a b} {k₁ k₂} θ := by
    ext (f : unop a ⟶ x)
    have h := congrArg (fun m ↦ m.toNatTrans.app u) (F.map₂_whisker_left f.op θ)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app] at h
    have hop : f.op ◁ θ = op2 (Hom2.unop2 θ ▷ f) := rfl
    rw [hop] at h
    have h' :
        (F.map₂ (op2 (Hom2.unop2 θ ▷ f))).toNatTrans.app u ≫
            ((F.mapComp f.op k₂).hom).toNatTrans.app u =
          ((F.mapComp f.op k₁).hom).toNatTrans.app u ≫
            (F.map₂ θ).toNatTrans.app ((F.map f.op).toFunctor.obj u) := by
      rw [h, Category.assoc, Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app, Category.comp_id]
    exact h'
  naturality_id a := by
    ext (f : unop a ⟶ x)
    have h := congrArg (fun m ↦ m.toNatTrans.app u) (F.map₂_right_unitor f.op)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.rightUnitor_hom_app,
      eqToHom_refl, Category.comp_id] at h
    have hid : (ρ_ f.op).hom = op2 (λ_ f).hom := rfl
    rw [hid] at h
    have h' :
        ((F.mapComp f.op (𝟙 a)).hom).toNatTrans.app u ≫
            ((F.mapId a).hom).toNatTrans.app ((F.map f.op).toFunctor.obj u) =
          (F.map₂ (op2 (λ_ f).hom)).toNatTrans.app u ≫ 𝟙 _ ≫ 𝟙 _ := by
      rw [Category.id_comp, Category.comp_id]; exact h.symm
    exact h'
  naturality_comp {a b c} k₁ k₂ := by
    ext (f : unop a ⟶ x)
    have h := congrArg (fun m ↦ m.toNatTrans.app u) (F.mapComp_assoc_right_hom f.op k₁ k₂)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, eqToHom_refl, Category.comp_id] at h
    have hop : (α_ f.op k₁ k₂).inv = op2 (α_ k₂.unop k₁.unop f).hom := rfl
    rw [hop] at h
    have h' :
        ((F.mapComp f.op (k₁ ≫ k₂)).hom).toNatTrans.app u ≫
            ((F.mapComp k₁ k₂).hom).toNatTrans.app ((F.map f.op).toFunctor.obj u) =
          (F.map₂ (op2 (α_ k₂.unop k₁.unop f).hom)).toNatTrans.app u ≫
            𝟙 _ ≫ ((F.mapComp (k₁.unop ≫ f).op k₂).hom).toNatTrans.app u ≫
            𝟙 _ ≫ (F.map k₂).toFunctor.map (((F.mapComp f.op k₁).hom).toNatTrans.app u) ≫
            𝟙 _ := by
      simp only [Category.id_comp, Category.comp_id]; exact h
    exact h'

/-- Modification `yonedaLiftObj x F u ⟶ yonedaLiftObj x F v` induced by a morphism `φ : u ⟶ v`
in `F.obj (op x)`. -/
@[expose]
def yonedaLiftMap (x : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v}) {u v : F.obj (op x)} (φ : u ⟶ v) :
    yonedaLiftObj x F u ⟶ yonedaLiftObj x F v where
  as :=
    { app := fun a ↦ Cat.Hom₂.ofNatTrans
        { app := fun (f : unop a ⟶ x) ↦ (F.map f.op).toFunctor.map φ
          naturality := fun {f g} (α : f ⟶ g) ↦
            ((F.map₂ (op2 α)).toNatTrans.naturality φ).symm }
      naturality := fun {a b} k ↦ by
        ext (f : unop a ⟶ x); exact ((F.mapComp f.op k).hom).toNatTrans.naturality φ }

/-- Yoneda extension functor `F.obj (op x) ⥤ (yoneda.obj x ⟶ F)` inverse to `yonedaEval x F`. -/
@[expose, simps]
def yonedaLift (x : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v}) : F.obj (op x) ⥤ (yoneda.obj x ⟶ F) where
  obj u := yonedaLiftObj x F u
  map φ := yonedaLiftMap x F φ
  map_id u := by ext a (f : unop a ⟶ x); exact (F.map f.op).toFunctor.map_id u
  map_comp φ ψ := by ext a (f : unop a ⟶ x); exact (F.map f.op).toFunctor.map_comp φ ψ

/-- Definitional unfolding of `(yonedaLift x F).obj` as `yonedaLiftObj x F`. -/
lemma yonedaLift_def (x : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v}) :
    (yonedaLift x F).obj = yonedaLiftObj x F :=
  rfl

/-- Object action of `((yonedaLift x F).obj u).app a` on `f : unop a ⟶ x`. -/
@[simp]
lemma yonedaLift_obj_app_obj (x : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v}) (u : F.obj (op x))
    (a : Bᵒᵖ) (f : unop a ⟶ x) :
    (((yonedaLift x F).obj u).app a).toFunctor.obj f = (F.map f.op).toFunctor.obj u :=
  rfl

/-- Morphism action of `((yonedaLift x F).obj u).app a` on a `2`-morphism `α : f ⟶ g`. -/
@[simp]
lemma yonedaLift_obj_app_map (x : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v}) (u : F.obj (op x))
    (a : Bᵒᵖ) {f g : unop a ⟶ x} (α : f ⟶ g) :
    (((yonedaLift x F).obj u).app a).toFunctor.map α = (F.map₂ (op2 α)).toNatTrans.app u :=
  rfl

/-- Forward naturality component of `(yonedaLift x F).obj u` along `k : a ⟶ b` at `f`. -/
@[simp]
lemma yonedaLift_obj_naturality_hom_app (x : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v}) (u : F.obj (op x))
    {a b : Bᵒᵖ} (k : a ⟶ b) (f : unop a ⟶ x) :
    ((((yonedaLift x F).obj u).naturality k).hom).toNatTrans.app f =
      ((F.mapComp f.op k).hom).toNatTrans.app u :=
  rfl

/-- Inverse naturality component of `(yonedaLift x F).obj u` along `k : a ⟶ b` at `f`. -/
@[simp]
lemma yonedaLift_obj_naturality_inv_app (x : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v}) (u : F.obj (op x))
    {a b : Bᵒᵖ} (k : a ⟶ b) (f : unop a ⟶ x) :
    ((((yonedaLift x F).obj u).naturality k).inv).toNatTrans.app f =
      ((F.mapComp f.op k).inv).toNatTrans.app u :=
  rfl

/-- Component of the modification `(yonedaLift x F).map φ` at `a : Bᵒᵖ` and `f : unop a ⟶ x`. -/
@[simp]
lemma yonedaLift_map_as_app_app (x : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v}) {u v : F.obj (op x)}
    (φ : u ⟶ v) (a : Bᵒᵖ) (f : unop a ⟶ x) :
    (((yonedaLift x F).map φ).as.app a).toNatTrans.app f = (F.map f.op).toFunctor.map φ :=
  rfl

private lemma cat_strongTrans_nat_nat_app {D : Type*} [Bicategory D] {P Q : D ⥤ᵖ Cat.{w, v}}
    (η : P ⟶ Q) {c d : D} {p q : c ⟶ d} (α : p ⟶ q) (X : P.obj c) :
    (η.app d).toFunctor.map ((P.map₂ α).toNatTrans.app X) ≫
        ((η.naturality q).hom).toNatTrans.app X =
      ((η.naturality p).hom).toNatTrans.app X ≫
        (Q.map₂ α).toNatTrans.app ((η.app c).toFunctor.obj X) :=
  congrArg (fun m ↦ m.toNatTrans.app X) (η.naturality_naturality α)

private lemma cat_strongTrans_nat_id_app {D : Type*} [Bicategory D] {P Q : D ⥤ᵖ Cat.{w, v}}
    (η : P ⟶ Q) (c : D) (X : P.obj c) :
    ((η.naturality (𝟙 c)).hom).toNatTrans.app X =
      (η.app c).toFunctor.map (((P.mapId c).hom).toNatTrans.app X) ≫
        ((Q.mapId c).inv).toNatTrans.app ((η.app c).toFunctor.obj X) := by
  have h := congrArg (fun m ↦ m.toNatTrans.app X) (η.naturality_id_hom c)
  simpa only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app,
    Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app, eqToHom_refl,
    Category.id_comp, Category.comp_id, Category.assoc] using h

private lemma cat_strongTrans_nat_comp_app {D : Type*} [Bicategory D] {P Q : D ⥤ᵖ Cat.{w, v}}
    (η : P ⟶ Q) {c d e : D} (p : c ⟶ d) (q : d ⟶ e) (X : P.obj c) :
    ((η.naturality (p ≫ q)).hom).toNatTrans.app X =
      (η.app e).toFunctor.map (((P.mapComp p q).hom).toNatTrans.app X) ≫
        ((η.naturality q).hom).toNatTrans.app ((P.map p).toFunctor.obj X) ≫
        (Q.map q).toFunctor.map (((η.naturality p).hom).toNatTrans.app X) ≫
        ((Q.mapComp p q).inv).toNatTrans.app ((η.app c).toFunctor.obj X) := by
  have h := congrArg (fun m ↦ m.toNatTrans.app X) (η.naturality_comp_hom p q)
  simpa only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app,
    Cat.associator_hom_app, Cat.associator_inv_app, eqToHom_refl,
    Category.id_comp, Category.comp_id, Category.assoc] using h

private lemma cat_mod_nat_app {D : Type*} [Bicategory D] {P Q : D ⥤ᵖ Cat.{w, v}}
    {η θ : P ⟶ Q} (Γ : η ⟶ θ) {c d : D} (p : c ⟶ d) (X : P.obj c) :
    (Γ.as.app d).toNatTrans.app ((P.map p).toFunctor.obj X) ≫
        ((θ.naturality p).hom).toNatTrans.app X =
      ((η.naturality p).hom).toNatTrans.app X ≫
        (Q.map p).toFunctor.map ((Γ.as.app c).toNatTrans.app X) :=
  congrArg (fun m ↦ m.toNatTrans.app X) (Γ.as.naturality p)

private lemma cat_unit_app_naturality_hom {C₀ D₀ : Type*} [Category C₀] [Category D₀]
    (G : C₀ ⥤ D₀) {f g : C₀} (α : f ⟶ g) {r_f r_g : C₀} (ρf : f ⟶ r_f) (ρg : g ⟶ r_g)
    (α' : r_f ⟶ r_g) (hρ : α ≫ ρg = ρf ≫ α')
    {u_f u_g : D₀} (nf : G.obj r_f ⟶ u_f) (ng : G.obj r_g ⟶ u_g) (mα : u_f ⟶ u_g)
    (hnat : G.map α' ≫ ng = nf ≫ mα) :
    G.map α ≫ (G.map ρg ≫ ng) = (G.map ρf ≫ nf) ≫ mα := by
  rw [← Category.assoc, ← G.map_comp, hρ, G.map_comp, Category.assoc, hnat, Category.assoc]

private lemma cat_unit_app_naturality_inv {C₀ D₀ : Type*} [Category C₀] [Category D₀]
    (G : C₀ ⥤ D₀) {f g : C₀} (α : f ⟶ g) {r_f r_g : C₀} (ρf : r_f ⟶ f) (ρg : r_g ⟶ g)
    (α' : r_f ⟶ r_g) (hρ : α' ≫ ρg = ρf ≫ α)
    {u_f u_g : D₀} (ef : G.obj r_f ≅ u_f) (eg : G.obj r_g ≅ u_g) (mα : u_f ⟶ u_g)
    (hnat : G.map α' ≫ eg.hom = ef.hom ≫ mα) :
    mα ≫ (eg.inv ≫ G.map ρg) = (ef.inv ≫ G.map ρf) ≫ G.map α := by
  have hinv : mα ≫ eg.inv = ef.inv ≫ G.map α' := by
    rw [← cancel_epi ef.hom, Iso.hom_inv_id_assoc, ← Category.assoc, ← hnat,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc, hinv, Category.assoc, ← G.map_comp, hρ, G.map_comp, Category.assoc]

private lemma cat_unit_app_hom_inv_id {C₀ D₀ : Type*} [Category C₀] [Category D₀]
    (G : C₀ ⥤ D₀) {f r_f : C₀} (ρf : r_f ≅ f) {u_f : D₀} (ef : G.obj r_f ≅ u_f) :
    (G.map ρf.inv ≫ ef.hom) ≫ (ef.inv ≫ G.map ρf.hom) = 𝟙 (G.obj f) := by
  rw [Category.assoc, Iso.hom_inv_id_assoc, ← G.map_comp, Iso.inv_hom_id, G.map_id]

private lemma cat_unit_app_inv_hom_id {C₀ D₀ : Type*} [Category C₀] [Category D₀]
    (G : C₀ ⥤ D₀) {f r_f : C₀} (ρf : r_f ≅ f) {u_f : D₀} (ef : G.obj r_f ≅ u_f) :
    (ef.inv ≫ G.map ρf.hom) ≫ (G.map ρf.inv ≫ ef.hom) = 𝟙 u_f := by
  rw [Category.assoc, ← Category.assoc (G.map ρf.hom), ← G.map_comp, Iso.hom_inv_id,
    G.map_id, Category.id_comp, Iso.inv_hom_id]

private lemma cat_unit_mod_naturality {C₁ C₂ D₁ D₂ : Type*} [Category C₁] [Category C₂]
    [Category D₁] [Category D₂] (Kb : C₁ ⥤ C₂) (ηa : C₁ ⥤ D₁) (ηb : C₂ ⥤ D₂) (Fk : D₁ ⥤ D₂)
    (nat_k : Kb ⋙ ηb ⟶ ηa ⋙ Fk) {f rf : C₁} (ρf : f ⟶ rf) {rkf : C₂} (ρkf : Kb.obj f ⟶ rkf)
    (αf : rkf ≅ Kb.obj rf) (hρ : ρkf = Kb.map ρf ≫ αf.inv) {uf : D₁} {ukf : D₂}
    (n_kf : ηb.obj rkf ⟶ ukf) (m_comp : ukf ≅ Fk.obj uf) (n_f : ηa.obj rf ⟶ uf)
    (hcomp : n_kf = ηb.map αf.hom ≫ nat_k.app rf ≫ Fk.map n_f ≫ m_comp.inv) :
    (ηb.map ρkf ≫ n_kf) ≫ m_comp.hom = nat_k.app f ≫ Fk.map (ηa.map ρf ≫ n_f) := by
  rw [hcomp, hρ, ηb.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc (ηb.map αf.inv), ← ηb.map_comp, Iso.inv_hom_id, ηb.map_id,
    Category.id_comp]
  have hnat : ηb.map (Kb.map ρf) ≫ nat_k.app rf = nat_k.app f ≫ Fk.map (ηa.map ρf) :=
    nat_k.naturality ρf
  rw [← Category.assoc, hnat, Category.assoc, ← Fk.map_comp]

private lemma cat_unit_nat_in_mod {C₀ D₀ : Type*} [Category C₀] [Category D₀]
    {G H : C₀ ⥤ D₀} (γ : G ⟶ H) {f rf : C₀} (ρf : f ⟶ rf)
    {u v : D₀} (nf : G.obj rf ⟶ u) (mf : H.obj rf ⟶ v) (φ : u ⟶ v)
    (hmod : γ.app rf ≫ mf = nf ≫ φ) :
    γ.app f ≫ (H.map ρf ≫ mf) = (G.map ρf ≫ nf) ≫ φ := by
  rw [← Category.assoc, ← γ.naturality ρf, Category.assoc, hmod, Category.assoc]

private lemma cat_unit_counit_triangle {C₀ D₀ : Type*} [Category C₀] [Category D₀]
    (G : C₀ ⥤ D₀) {f rf : C₀} (ρf : rf ≅ f) {uf : D₀} (nf : G.obj rf ⟶ uf)
    (mId : uf ≅ G.obj f) (hid : nf = G.map ρf.hom ≫ mId.inv) :
    (G.map ρf.inv ≫ nf) ≫ mId.hom = 𝟙 (G.obj f) := by
  rw [hid, ← Category.assoc, ← G.map_comp, Iso.inv_hom_id, G.map_id, Category.id_comp,
    Iso.inv_hom_id]

/-- Component `2`-isomorphism in `Cat` at `a : Bᵒᵖ` for the unit of the bicategorical Yoneda
lemma, sending `f : unop a ⟶ x` via `(η.app a).toFunctor.map (ρ_ f).inv ≫
((η.naturality f.op).hom).toNatTrans.app (𝟙 x)`. -/
def yonedaLemmaUnitAppCatIso (x : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v})
    (η : yoneda.obj x ⟶ F) (a : Bᵒᵖ) :
    η.app a ≅ ((yonedaEval x F ⋙ yonedaLift x F).obj η).app a where
  hom := Cat.Hom₂.ofNatTrans
    { app := fun (f : unop a ⟶ x) ↦
        (η.app a).toFunctor.map (ρ_ f).inv ≫ ((η.naturality f.op).hom).toNatTrans.app (𝟙 x)
      naturality := by
        intro (f : unop a ⟶ x) (g : unop a ⟶ x) (α : f ⟶ g)
        exact cat_unit_app_naturality_hom (η.app a).toFunctor α
          (ρ_ f).inv (ρ_ g).inv (α ▷ 𝟙 x) (rightUnitor_inv_naturality α)
          (((η.naturality f.op).hom).toNatTrans.app (𝟙 x))
          (((η.naturality g.op).hom).toNatTrans.app (𝟙 x))
          ((F.map₂ (op2 α)).toNatTrans.app ((η.app (op x)).toFunctor.obj (𝟙 x)))
          (cat_strongTrans_nat_nat_app η (op2 α) (𝟙 x)) }
  inv := Cat.Hom₂.ofNatTrans
    { app := fun (f : unop a ⟶ x) ↦
        ((η.naturality f.op).inv).toNatTrans.app (𝟙 x) ≫ (η.app a).toFunctor.map (ρ_ f).hom
      naturality := by
        intro (f : unop a ⟶ x) (g : unop a ⟶ x) (α : f ⟶ g)
        exact cat_unit_app_naturality_inv (η.app a).toFunctor α
          (ρ_ f).hom (ρ_ g).hom (α ▷ 𝟙 x) (rightUnitor_naturality α)
          ((Cat.Hom.toNatIso (η.naturality f.op)).app (𝟙 x))
          ((Cat.Hom.toNatIso (η.naturality g.op)).app (𝟙 x))
          ((F.map₂ (op2 α)).toNatTrans.app ((η.app (op x)).toFunctor.obj (𝟙 x)))
          (cat_strongTrans_nat_nat_app η (op2 α) (𝟙 x)) }
  hom_inv_id := by
    ext (f : unop a ⟶ x)
    exact cat_unit_app_hom_inv_id (η.app a).toFunctor (ρ_ f)
      ((Cat.Hom.toNatIso (η.naturality f.op)).app (𝟙 x))
  inv_hom_id := by
    ext (f : unop a ⟶ x)
    exact cat_unit_app_inv_hom_id (η.app a).toFunctor (ρ_ f)
      ((Cat.Hom.toNatIso (η.naturality f.op)).app (𝟙 x))

/-- Component of `(yonedaLemmaUnitAppCatIso x F η a).hom` at `f : unop a ⟶ x`. -/
@[simp]
lemma yonedaLemmaUnitAppCatIso_hom_app (x : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v})
    (η : yoneda.obj x ⟶ F) (a : Bᵒᵖ) (f : unop a ⟶ x) :
    (yonedaLemmaUnitAppCatIso x F η a).hom.toNatTrans.app f =
      (η.app a).toFunctor.map (ρ_ f).inv ≫
        ((η.naturality f.op).hom).toNatTrans.app (𝟙 x) := by
  rfl

/-- Component of `(yonedaLemmaUnitAppCatIso x F η a).inv` at `f : unop a ⟶ x`. -/
@[simp]
lemma yonedaLemmaUnitAppCatIso_inv_app (x : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v})
    (η : yoneda.obj x ⟶ F) (a : Bᵒᵖ) (f : unop a ⟶ x) :
    (yonedaLemmaUnitAppCatIso x F η a).inv.toNatTrans.app f =
      ((η.naturality f.op).inv).toNatTrans.app (𝟙 x) ≫
        (η.app a).toFunctor.map (ρ_ f).hom := by
  rfl

/-- Modification isomorphism `η ≅ (yonedaEval x F ⋙ yonedaLift x F).obj η` for a strong
transformation `η : yoneda.obj x ⟶ F`. -/
def yonedaLemmaUnitComponentIso (x : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v}) (η : yoneda.obj x ⟶ F) :
    η ≅ (yonedaEval x F ⋙ yonedaLift x F).obj η :=
  StrongTrans.isoMk (yonedaLemmaUnitAppCatIso x F η) (by
    intro a b k
    ext (f : unop a ⟶ x)
    exact cat_unit_mod_naturality
      ((yoneda.obj x).map k).toFunctor (η.app a).toFunctor (η.app b).toFunctor (F.map k).toFunctor
      (η.naturality k).hom.toNatTrans (ρ_ f).inv (ρ_ (k.unop ≫ f)).inv (α_ k.unop f (𝟙 x))
      (rightUnitor_comp_inv k.unop f)
      (((η.naturality (f.op ≫ k)).hom).toNatTrans.app (𝟙 x))
      ((Cat.Hom.toNatIso (F.mapComp f.op k)).app ((η.app (op x)).toFunctor.obj (𝟙 x)))
      (((η.naturality f.op).hom).toNatTrans.app (𝟙 x))
      (cat_strongTrans_nat_comp_app η f.op k (𝟙 x)))

/-- Component of `(yonedaLemmaUnitComponentIso x F η).hom` at `a : Bᵒᵖ` and `f : unop a ⟶ x`. -/
@[simp]
lemma yonedaLemmaUnitComponentIso_hom_as_app_app (x : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v})
    (η : yoneda.obj x ⟶ F) (a : Bᵒᵖ) (f : unop a ⟶ x) :
    ((yonedaLemmaUnitComponentIso x F η).hom.as.app a).toNatTrans.app f =
      (η.app a).toFunctor.map (ρ_ f).inv ≫
        ((η.naturality f.op).hom).toNatTrans.app (𝟙 x) := by
  rfl

/-- Component of `(yonedaLemmaUnitComponentIso x F η).inv` at `a : Bᵒᵖ` and `f : unop a ⟶ x`. -/
@[simp]
lemma yonedaLemmaUnitComponentIso_inv_as_app_app (x : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v})
    (η : yoneda.obj x ⟶ F) (a : Bᵒᵖ) (f : unop a ⟶ x) :
    ((yonedaLemmaUnitComponentIso x F η).inv.as.app a).toNatTrans.app f =
      ((η.naturality f.op).inv).toNatTrans.app (𝟙 x) ≫
        (η.app a).toFunctor.map (ρ_ f).hom := by
  rfl

/-- Unit natural isomorphism `𝟭 (yoneda.obj x ⟶ F) ≅ yonedaEval x F ⋙ yonedaLift x F` of
the bicategorical Yoneda lemma. -/
def yonedaLemmaUnitIso (x : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v}) :
    𝟭 (yoneda.obj x ⟶ F) ≅ yonedaEval x F ⋙ yonedaLift x F :=
  NatIso.ofComponents (yonedaLemmaUnitComponentIso x F) (by
    intro η θ Γ
    ext a (f : unop a ⟶ x)
    exact cat_unit_nat_in_mod (Γ.as.app a).toNatTrans (ρ_ f).inv
      (((η.naturality f.op).hom).toNatTrans.app (𝟙 x))
      (((θ.naturality f.op).hom).toNatTrans.app (𝟙 x))
      ((F.map f.op).toFunctor.map ((Γ.as.app (op x)).toNatTrans.app (𝟙 x)))
      (cat_mod_nat_app Γ f.op (𝟙 x)))

/-- Component of `(yonedaLemmaUnitIso x F).hom.app η` at `a : Bᵒᵖ` and `f : unop a ⟶ x`. -/
@[simp]
lemma yonedaLemmaUnitIso_hom_app_as_app_app (x : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v})
    (η : yoneda.obj x ⟶ F) (a : Bᵒᵖ) (f : unop a ⟶ x) :
    (((yonedaLemmaUnitIso x F).hom.app η).as.app a).toNatTrans.app f =
      (η.app a).toFunctor.map (ρ_ f).inv ≫
        ((η.naturality f.op).hom).toNatTrans.app (𝟙 x) := by
  rfl

/-- Component of `(yonedaLemmaUnitIso x F).inv.app η` at `a : Bᵒᵖ` and `f : unop a ⟶ x`. -/
@[simp]
lemma yonedaLemmaUnitIso_inv_app_as_app_app (x : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v})
    (η : yoneda.obj x ⟶ F) (a : Bᵒᵖ) (f : unop a ⟶ x) :
    (((yonedaLemmaUnitIso x F).inv.app η).as.app a).toNatTrans.app f =
      ((η.naturality f.op).inv).toNatTrans.app (𝟙 x) ≫
        (η.app a).toFunctor.map (ρ_ f).hom := by
  rfl

/-- Counit natural isomorphism `yonedaLift x F ⋙ yonedaEval x F ≅ 𝟭 (F.obj (op x))` of the
bicategorical Yoneda lemma, given on components by `Cat.Hom.toNatIso (F.mapId (op x))`. -/
@[expose, simps!]
def yonedaLemmaCounitIso (x : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v}) :
    yonedaLift x F ⋙ yonedaEval x F ≅ 𝟭 (F.obj (op x)) :=
  Cat.Hom.toNatIso (F.mapId (op x))

/-- Definitional unfolding of `yonedaLemmaCounitIso x F` as
`Cat.Hom.toNatIso (F.mapId (op x))`. -/
lemma yonedaLemmaCounitIso_def (x : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v}) :
    yonedaLemmaCounitIso x F = Cat.Hom.toNatIso (F.mapId (op x)) :=
  rfl

/-- **The Bicategorical Yoneda Lemma**: for every object `x : B` and contravariant pseudofunctor
`F : Bᵒᵖ ⥤ᵖ Cat.{w, v}`, `yonedaEval x F` and `yonedaLift x F` form an equivalence of
categories `(yoneda.obj x ⟶ F) ≌ F.obj (op x)`. -/
@[expose, simps]
def yonedaLemmaEquiv (x : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v}) :
    (yoneda.obj x ⟶ F) ≌ F.obj (op x) where
  functor := yonedaEval x F
  inverse := yonedaLift x F
  unitIso := yonedaLemmaUnitIso x F
  counitIso := yonedaLemmaCounitIso x F
  functor_unitIso_comp η := by
    have h_lhs :
        (yonedaEval x F).map ((yonedaLemmaUnitIso x F).hom.app η) ≫
            (yonedaLemmaCounitIso x F).hom.app ((yonedaEval x F).obj η) =
          ((η.app (op x)).toFunctor.map (ρ_ (𝟙 x)).inv ≫
              ((η.naturality (𝟙 (op x))).hom).toNatTrans.app (𝟙 x)) ≫
            ((Cat.Hom.toNatIso (F.mapId (op x))).app
              ((η.app (op x)).toFunctor.obj (𝟙 x))).hom :=
      rfl
    rw [h_lhs]
    refine cat_unit_counit_triangle (η.app (op x)).toFunctor (ρ_ (𝟙 x))
      (((η.naturality (𝟙 (op x))).hom).toNatTrans.app (𝟙 x))
      ((Cat.Hom.toNatIso (F.mapId (op x))).app ((η.app (op x)).toFunctor.obj (𝟙 x))) ?_
    have h := cat_strongTrans_nat_id_app η (op x) (𝟙 x)
    have hmapId :
        (((yoneda.obj x).mapId (op x)).hom).toNatTrans.app (𝟙 x) = (λ_ (𝟙 x)).hom :=
      rfl
    rw [hmapId, unitors_equal] at h
    exact h

/-- `yonedaEval x F` is an equivalence of categories. -/
instance instIsEquivalenceYonedaEval (x : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v}) :
    (yonedaEval x F).IsEquivalence :=
  (yonedaLemmaEquiv x F).isEquivalence_functor

/-- `yonedaLift x F` is an equivalence of categories. -/
instance instIsEquivalenceYonedaLift (x : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w, v}) :
    (yonedaLift x F).IsEquivalence :=
  (yonedaLemmaEquiv x F).isEquivalence_inverse

end YonedaLemma

/-! ### 3. Local equivalence, conservativity, and equivalence detection for `Bicategory.yoneda` -/

section FullyFaithful

variable {B : Type u} [Bicategory.{w, v} B]

/-- Natural isomorphism between `yoneda.mapFunctor x x' ⋙ yonedaEval x (yoneda.obj x')` and
`𝟭 (x ⟶ x')` whose component at `f : x ⟶ x'` is the left unitor `λ_ f : 𝟙 x ≫ f ≅ f`. -/
@[expose, simps!]
def yonedaMapFunctorCompEvalIso (x x' : B) :
    yoneda.mapFunctor x x' ⋙ yonedaEval x (yoneda.obj x') ≅ 𝟭 (x ⟶ x') :=
  NatIso.ofComponents (fun f ↦ λ_ f) (fun α ↦ leftUnitor_naturality α)

/-- Every hom-functor `(yoneda (B := B)).mapFunctor x x'` of the bicategorical Yoneda embedding is
an equivalence of categories. -/
instance yoneda_mapFunctor_isEquivalence (x x' : B) :
    ((yoneda (B := B)).mapFunctor x x').IsEquivalence := by
  have : (yoneda.mapFunctor x x' ⋙ yonedaEval x (yoneda.obj x')).IsEquivalence :=
    Functor.isEquivalence_of_iso (F := 𝟭 (x ⟶ x')) (yonedaMapFunctorCompEvalIso x x').symm
  exact Functor.isEquivalence_of_comp_right
    (yoneda.mapFunctor x x') (yonedaEval x (yoneda.obj x'))

/-- Every hom-functor `(yoneda (B := B)).mapFunctor x x'` is full on `2`-morphisms. -/
instance yoneda_mapFunctor_full (x x' : B) :
    Functor.Full ((yoneda (B := B)).mapFunctor x x') :=
  inferInstance

/-- Every hom-functor `(yoneda (B := B)).mapFunctor x x'` is faithful on `2`-morphisms. -/
instance yoneda_mapFunctor_faithful (x x' : B) :
    Functor.Faithful ((yoneda (B := B)).mapFunctor x x') :=
  inferInstance

/-- Every hom-functor `(yoneda (B := B)).mapFunctor x x'` is essentially surjective on
`1`-morphisms. -/
instance yoneda_mapFunctor_essSurj (x x' : B) :
    Functor.EssSurj ((yoneda (B := B)).mapFunctor x x') :=
  inferInstance

/-- Every hom-functor `(yoneda (B := B)).mapFunctor x x'` reflects `2`-isomorphisms. -/
instance yoneda_mapFunctor_reflectsIsomorphisms (x x' : B) :
    Functor.ReflectsIsomorphisms ((yoneda (B := B)).mapFunctor x x') :=
  inferInstance

/-- Two `1`-morphisms `f, g : x ⟶ x'` in `B` are `2`-isomorphic if and only if `yoneda.map f` and
`yoneda.map g` are isomorphic in `yoneda.obj x ⟶ yoneda.obj x'`. -/
theorem nonempty_iso_iff_yoneda_map_iso {x x' : B} (f g : x ⟶ x') :
    Nonempty (f ≅ g) ↔ Nonempty (yoneda.map f ≅ yoneda.map g) :=
  ⟨fun ⟨e⟩ ↦ ⟨((yoneda (B := B)).mapFunctor x x').mapIso e⟩,
   fun ⟨e⟩ ↦ ⟨((yoneda (B := B)).mapFunctor x x').preimageIso e⟩⟩

/-- A `1`-morphism `f : x ⟶ x'` in `B` extends to an internal equivalence `x ≌ x'` if and only
if `yoneda.map f` extends to an internal equivalence `yoneda.obj x ≌ yoneda.obj x'` in
`Bᵒᵖ ⥤ᵖ Cat.{w, v}`. -/
theorem exists_equivalence_hom_iff_yoneda_map {x x' : B} (f : x ⟶ x') :
    (∃ e : x ≌ x', e.hom = f) ↔
      (∃ e : yoneda.obj x ≌ yoneda.obj x', e.hom = yoneda.map f) := by
  refine ⟨fun ⟨e, he⟩ ↦ ⟨yoneda.mapEquivalence e, congrArg yoneda.map he⟩, ?_⟩
  rintro ⟨e, he⟩
  let g : x' ⟶ x := ((yoneda (B := B)).mapFunctor x' x).objPreimage e.inv
  let eg : yoneda.map g ≅ e.inv := ((yoneda (B := B)).mapFunctor x' x).objObjPreimageIso e.inv
  have e_fg : yoneda.map (f ≫ g) ≅ yoneda.map (𝟙 x) :=
    yoneda.mapComp f g ≪≫ whiskerLeftIso (yoneda.map f) eg ≪≫
      whiskerRightIso (eqToIso he.symm) e.inv ≪≫ e.unit.symm ≪≫ (yoneda.mapId x).symm
  have e_gf : yoneda.map (g ≫ f) ≅ yoneda.map (𝟙 x') :=
    yoneda.mapComp g f ≪≫ whiskerRightIso eg (yoneda.map f) ≪≫
      whiskerLeftIso e.inv (eqToIso he.symm) ≪≫ e.counit ≪≫ (yoneda.mapId x').symm
  let η : 𝟙 x ≅ f ≫ g := (((yoneda (B := B)).mapFunctor x x).preimageIso e_fg).symm
  let ε : g ≫ f ≅ 𝟙 x' := ((yoneda (B := B)).mapFunctor x' x').preimageIso e_gf
  exact ⟨Equivalence.mkOfAdjointifyCounit η ε, rfl⟩

/-- Two objects `x, x' : B` are internally equivalent in `B` if and only if `yoneda.obj x` and
`yoneda.obj x'` are internally equivalent in `Bᵒᵖ ⥤ᵖ Cat.{w, v}`. -/
theorem nonempty_equivalence_iff_yoneda_obj {x x' : B} :
    Nonempty (x ≌ x') ↔ Nonempty (yoneda.obj x ≌ yoneda.obj x') := by
  refine ⟨fun ⟨e⟩ ↦ ⟨yoneda.mapEquivalence e⟩, fun ⟨e⟩ ↦ ?_⟩
  let f : x ⟶ x' := ((yoneda (B := B)).mapFunctor x x').objPreimage e.hom
  let ef : yoneda.map f ≅ e.hom := ((yoneda (B := B)).mapFunctor x x').objObjPreimageIso e.hom
  obtain ⟨e', _⟩ := (exists_equivalence_hom_iff_yoneda_map f).mpr
    ⟨Equivalence.mkOfAdjointifyCounit
      (e.unit ≪≫ whiskerRightIso ef.symm e.inv)
      (whiskerLeftIso e.inv ef ≪≫ e.counit), rfl⟩
  exact ⟨e'⟩

end FullyFaithful

/-! ### 4. Domain-authentic `[Nontrivial]` witnesses -/

section Witnesses

/-- In the locally discrete bicategory on `Discrete Bool`, the representable pseudofunctors at
`false` and `true` are distinct objects of
`(LocallyDiscrete (Discrete Bool))ᵒᵖ ⥤ᵖ Cat.{0, 0}`. -/
theorem yoneda_locallyDiscrete_discrete_bool_ne :
    (yoneda (B := LocallyDiscrete (Discrete Bool))).obj ⟨⟨false⟩⟩ ≠
      (yoneda (B := LocallyDiscrete (Discrete Bool))).obj ⟨⟨true⟩⟩ := by
  intro h
  let yBool := (yoneda (B := LocallyDiscrete (Discrete Bool)))
  have heq :
      ((yBool.obj ⟨⟨false⟩⟩).obj (op ⟨⟨true⟩⟩) : Type) =
        ((yBool.obj ⟨⟨true⟩⟩).obj (op ⟨⟨true⟩⟩) : Type) :=
    congrArg (fun F ↦ (F.obj (op ⟨⟨true⟩⟩) : Type)) h
  have hne : Nonempty ((yBool.obj ⟨⟨true⟩⟩).obj (op ⟨⟨true⟩⟩)) :=
    ⟨𝟙 (⟨⟨true⟩⟩ : LocallyDiscrete (Discrete Bool))⟩
  rw [← heq] at hne
  obtain ⟨f⟩ := hne
  exact Bool.false_ne_true (Discrete.eq_of_hom f.as).symm

/-- The contravariant presheaf bicategory
`(LocallyDiscrete (Discrete Bool))ᵒᵖ ⥤ᵖ Cat.{0, 0}` is nontrivial. -/
scoped instance instNontrivialLocallyDiscreteBoolPresheaf :
    Nontrivial ((LocallyDiscrete (Discrete Bool))ᵒᵖ ⥤ᵖ Cat.{0, 0}) :=
  ⟨⟨(yoneda (B := LocallyDiscrete (Discrete Bool))).obj ⟨⟨false⟩⟩,
    (yoneda (B := LocallyDiscrete (Discrete Bool))).obj ⟨⟨true⟩⟩,
    yoneda_locallyDiscrete_discrete_bool_ne⟩⟩

/-- Negative witness: `yoneda.obj ⟨⟨false⟩⟩` and `yoneda.obj ⟨⟨true⟩⟩` are not internally
equivalent in `(LocallyDiscrete (Discrete Bool))ᵒᵖ ⥤ᵖ Cat.{0, 0}`. -/
theorem not_nonempty_equivalence_yoneda_locallyDiscrete_bool :
    ¬ Nonempty
      ((yoneda (B := LocallyDiscrete (Discrete Bool))).obj ⟨⟨false⟩⟩ ≌
        (yoneda (B := LocallyDiscrete (Discrete Bool))).obj ⟨⟨true⟩⟩) := by
  rw [← nonempty_equivalence_iff_yoneda_obj]
  rintro ⟨e⟩
  exact Bool.false_ne_true (Discrete.eq_of_hom e.hom.as)

/-- Positive witness: `yoneda.obj ⟨⟨false⟩⟩` is internally equivalent to itself in the
nontrivial presheaf bicategory `(LocallyDiscrete (Discrete Bool))ᵒᵖ ⥤ᵖ Cat.{0, 0}`. -/
theorem nonempty_equivalence_yoneda_locallyDiscrete_bool_refl :
    Nonempty
      ((yoneda (B := LocallyDiscrete (Discrete Bool))).obj ⟨⟨false⟩⟩ ≌
        (yoneda (B := LocallyDiscrete (Discrete Bool))).obj ⟨⟨false⟩⟩) :=
  ⟨Equivalence.id _⟩

end Witnesses

end Bicategory

end CategoryTheory

end
