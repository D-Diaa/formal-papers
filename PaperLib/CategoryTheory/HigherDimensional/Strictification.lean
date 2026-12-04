/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.HigherDimensional.Yoneda
public import Mathlib.CategoryTheory.Bicategory.Coherence

/-!
# Free Bicategory Normalization and Strictification via Induced Sub-Bicategories

This module establishes two complementary strictification mechanisms for bicategories:

1. **Free bicategory normalization biequivalence**: for every quiver `B`, the normalization
   pseudofunctor `FreeBicategory.normalize B : FreeBicategory B ⥤ᵖ LocallyDiscrete (Paths B)` and
   the path-inclusion pseudofunctor
   `FreeBicategory.inclusion B : LocallyDiscrete (Paths B) ⥤ᵖ FreeBicategory B` assemble into a
   constructive biequivalence `FreeBicategory.normalizeBiequivalence B` between `FreeBicategory B`
   and the strict locally discrete bicategory `LocallyDiscrete (Paths B)`. On any nonempty quiver
   (in particular on the `[Nontrivial]` two-vertex quiver `Discrete (Fin 2)`), `FreeBicategory B`
   is itself non-strict because `Hom.comp (Hom.id a) (Hom.id a) ≠ Hom.id a`.
2. **Image strictification along local equivalences and Yoneda strictification**:
   using the strictness of strict-target functor bicategories
   (`CategoryTheory.Pseudofunctor.StrongTrans.instStrict` and `StrongTrans.ext`, imported
   transitively from `PaperLib.CategoryTheory.Bicategory.Yoneda`), pulling back a target
   bicategory `D` along the object map of any pseudofunctor `J : B ⥤ᵖ D` defines the full induced
   bicategory `J.StrictifyOf := InducedBicategory D J.obj` together with a canonical factorization
   `J.toStrictifyOf : B ⥤ᵖ J.StrictifyOf` that is unconditionally biessentially surjective, is a
   local equivalence if and only if `J` is a local equivalence, and upgrades to an explicit
   biequivalence `J.strictifyOfBiequivalence : TauCeti.Biequivalence B J.StrictifyOf` whenever
   `[J.IsLocalEquivalence]` holds (inheriting `[Bicategory.Strict J.StrictifyOf]` from
   `[Bicategory.Strict D]`).

## Main declarations

* `CategoryTheory.FreeBicategory.normalizeUnitStrongTrans`,
  `CategoryTheory.FreeBicategory.normalizeUnitEquiv`,
  `CategoryTheory.FreeBicategory.normalizeCounitStrongTrans`,
  `CategoryTheory.FreeBicategory.normalizeCounitEquiv`,
  `CategoryTheory.FreeBicategory.normalizeBiequivalence`: constructive normalization biequivalence
  between `FreeBicategory B` and `LocallyDiscrete (Paths B)`, together with `IsLocalEquivalence`,
  `IsBiessSurj`, and `IsBiequivalence` instances on `normalize B` and `inclusion B`.
* `CategoryTheory.FreeBicategory.not_strict`,
  `CategoryTheory.FreeBicategory.not_strict_discreteFin2`,
  `CategoryTheory.FreeBicategory.not_strict_and_strict_normalize`: non-strictness of
  `FreeBicategory B` for `[Nonempty B]` and `[Nontrivial]` separation from strict
  `LocallyDiscrete (Paths B)`.
* `CategoryTheory.Pseudofunctor.StrongTrans.eqToHom_as_app`: evaluation of `eqToHom` modifications
  between equal strong transformations at an object.
* `CategoryTheory.Pseudofunctor.StrictifyOf`,
  `CategoryTheory.Pseudofunctor.toStrictifyOf`,
  `CategoryTheory.Pseudofunctor.toStrictifyOf_comp_forget`,
  `CategoryTheory.Pseudofunctor.isBiessSurj_toStrictifyOf`,
  `CategoryTheory.Pseudofunctor.isLocalEquivalence_toStrictifyOf_iff`,
  `CategoryTheory.Pseudofunctor.strictifyOfBiequivalence`: induced-sub-bicategory image
  factorization and strictification biequivalence along any local equivalence `J : B ⥤ᵖ D`.
* `CategoryTheory.Bicategory.YonedaStrictification`,
  `CategoryTheory.Bicategory.toYonedaStrictification`,
  `CategoryTheory.Bicategory.yonedaStrictificationBiequivalence`: canonical strictification
  `Strict(B)` of any bicategory `B` pulled back along `Bicategory.yoneda`, equipped with
  `Bicategory.Strict (YonedaStrictification B)` and an explicit biequivalence
  `TauCeti.Biequivalence B (YonedaStrictification B)`.

## Source correspondence

* `\label{thm:hd-strictification}` —
  Part (1): `CategoryTheory.FreeBicategory.normalizeBiequivalence`,
  `CategoryTheory.FreeBicategory.isLocalEquivalence_normalize`,
  `CategoryTheory.FreeBicategory.isBiessSurj_normalize`,
  `CategoryTheory.FreeBicategory.isBiequivalence_normalize`,
  `CategoryTheory.FreeBicategory.isLocalEquivalence_inclusion`,
  `CategoryTheory.FreeBicategory.isBiessSurj_inclusion`,
  `CategoryTheory.FreeBicategory.isBiequivalence_inclusion`,
  `CategoryTheory.FreeBicategory.not_strict`,
  `CategoryTheory.FreeBicategory.not_strict_and_strict_normalize`.
  Part (2): `CategoryTheory.Pseudofunctor.StrongTrans.ext` and
  `CategoryTheory.Pseudofunctor.StrongTrans.instStrict` (imported from
  `PaperLib.CategoryTheory.Bicategory.Yoneda`),
  `CategoryTheory.Pseudofunctor.StrictifyOf`,
  `CategoryTheory.Pseudofunctor.toStrictifyOf`,
  `CategoryTheory.Pseudofunctor.toStrictifyOf_comp_forget`,
  `CategoryTheory.Pseudofunctor.isBiessSurj_toStrictifyOf`,
  `CategoryTheory.Pseudofunctor.isLocalEquivalence_toStrictifyOf_iff`,
  `CategoryTheory.Pseudofunctor.strictifyOfBiequivalence`,
  `CategoryTheory.Bicategory.YonedaStrictification`,
  `CategoryTheory.Bicategory.instStrictYonedaStrictification`,
  `CategoryTheory.Bicategory.toYonedaStrictification`,
  `CategoryTheory.Bicategory.yonedaStrictificationBiequivalence`.
-/

public section

universe w₁ w₂ v v₁ v₂ u u₁ u₂

namespace CategoryTheory.FreeBicategory

open _root_.CategoryTheory.Bicategory Pseudofunctor Quiver
open Quiver.Path
open scoped Pseudofunctor.StrongTrans

section NormalizationBiequivalence

variable {B : Type u} [Quiver.{v} B]

/-- Normalizing the formal inclusion `inclusionPathAux q` of a path `q` with prefix `p` recovers
the concatenated path `p.comp q`. -/
theorem normalizeAux_inclusionPathAux {a : B} :
    ∀ {b c : B} (p : Path a b) (q : Path b c),
      normalizeAux p (inclusionPathAux q) = p.comp q
  | _, _, _, nil => rfl
  | _, _, p, cons q f => by
    simp only [inclusionPathAux, normalizeAux, comp_cons]
    rw [normalizeAux_inclusionPathAux p q]

@[simp, grind =]
theorem normalizeAux_nil_inclusionPathAux {a b : B} (p : Path a b) :
    normalizeAux nil (inclusionPathAux p) = p := by
  simpa using normalizeAux_inclusionPathAux nil p

variable (B) in
/-- Forward unit strong transformation `Pseudofunctor.id (FreeBicategory B) ⟶
(normalize B).comp (inclusion B)` with identity object components and naturality `2`-isomorphisms
assembled from `normalizeIso nil f` and unitors, using local thinness of `FreeBicategory B` for
`2`-cell coherence. -/
@[expose] def normalizeUnitStrongTrans :
    Pseudofunctor.id (FreeBicategory B) ⟶ (normalize B).comp (inclusion B) where
  app a := 𝟙 a
  naturality f :=
    ρ_ f ≪≫ (λ_ f).symm ≪≫ normalizeIso nil f ≪≫
      (λ_ (((normalize B).comp (inclusion B)).map f)).symm
  naturality_naturality _ := Subsingleton.elim _ _
  naturality_id _ := Subsingleton.elim _ _
  naturality_comp _ _ := Subsingleton.elim _ _

@[simp, grind =]
theorem normalizeUnitStrongTrans_app (a : FreeBicategory B) :
    (normalizeUnitStrongTrans B).app a = 𝟙 a := rfl

@[simp, grind =]
theorem normalizeUnitStrongTrans_naturality {a b : FreeBicategory B} (f : a ⟶ b) :
    (normalizeUnitStrongTrans B).naturality f =
      ρ_ f ≪≫ (λ_ f).symm ≪≫ normalizeIso nil f ≪≫
        (λ_ (((normalize B).comp (inclusion B)).map f)).symm := rfl

variable (B) in
/-- Internal adjoint equivalence `Pseudofunctor.id (FreeBicategory B) ≌
(normalize B).comp (inclusion B)` in the functor bicategory `FreeBicategory B ⥤ᵖ FreeBicategory B`
upgrading `normalizeUnitStrongTrans B` via pointwise identity equivalences. -/
def normalizeUnitEquiv :
    Pseudofunctor.id (FreeBicategory B) ≌ (normalize B).comp (inclusion B) :=
  StrongTrans.equivOfApp (normalizeUnitStrongTrans B)
    (fun a ↦ Bicategory.Equivalence.id a) (fun _ ↦ rfl)

@[simp, grind =]
theorem normalizeUnitEquiv_hom :
    (normalizeUnitEquiv B).hom = normalizeUnitStrongTrans B :=
  StrongTrans.equivOfApp_hom _ _ _

@[simp, grind =]
theorem normalizeUnitEquiv_inv_app (a : FreeBicategory B) :
    (normalizeUnitEquiv B).inv.app a = 𝟙 a :=
  StrongTrans.equivOfApp_inv_app _ _ _ a

/-- On the locally discrete path bicategory `LocallyDiscrete (Paths B)`, normalizing the inclusion
of a path `1`-cell `f : a ⟶ b` agrees strictly with `f` up to left and right identity composition.
-/
theorem normalizeCounit_map_comp_id {a b : LocallyDiscrete (Paths B)} (f : a ⟶ b) :
    ((inclusion B).comp (normalize B)).map f ≫ 𝟙 b = 𝟙 a ≫ f := by
  rcases a with ⟨a⟩
  rcases b with ⟨b⟩
  rcases f with ⟨p⟩
  apply Discrete.ext
  let a₀ : B := a
  let b₀ : B := b
  let p₀ : Path a₀ b₀ := p
  have hp : Path.comp (normalizeAux nil (inclusionPathAux p₀)) nil = Path.comp nil p₀ := by
    rw [normalizeAux_nil_inclusionPathAux p₀, Path.comp_nil, Path.nil_comp]
  exact hp

variable (B) in
/-- Forward counit strong transformation `(inclusion B).comp (normalize B) ⟶
Pseudofunctor.id (LocallyDiscrete (Paths B))` with identity object components and `eqToIso`
naturality `2`-isomorphisms. -/
@[expose] def normalizeCounitStrongTrans :
    (inclusion B).comp (normalize B) ⟶ Pseudofunctor.id (LocallyDiscrete (Paths B)) where
  app a := 𝟙 a
  naturality f := eqToIso (normalizeCounit_map_comp_id f)
  naturality_naturality _ := Subsingleton.elim _ _
  naturality_id _ := Subsingleton.elim _ _
  naturality_comp _ _ := Subsingleton.elim _ _

@[simp, grind =]
theorem normalizeCounitStrongTrans_app (a : LocallyDiscrete (Paths B)) :
    (normalizeCounitStrongTrans B).app a = 𝟙 a := rfl

@[simp, grind =]
theorem normalizeCounitStrongTrans_naturality {a b : LocallyDiscrete (Paths B)} (f : a ⟶ b) :
    (normalizeCounitStrongTrans B).naturality f = eqToIso (normalizeCounit_map_comp_id f) := rfl

variable (B) in
/-- Internal adjoint equivalence `(inclusion B).comp (normalize B) ≌
Pseudofunctor.id (LocallyDiscrete (Paths B))` in the functor bicategory upgrading
`normalizeCounitStrongTrans B` via pointwise identity equivalences. -/
def normalizeCounitEquiv :
    (inclusion B).comp (normalize B) ≌ Pseudofunctor.id (LocallyDiscrete (Paths B)) :=
  StrongTrans.equivOfApp (normalizeCounitStrongTrans B)
    (fun a ↦ Bicategory.Equivalence.id a) (fun ⟨_⟩ ↦ rfl)

@[simp, grind =]
theorem normalizeCounitEquiv_hom :
    (normalizeCounitEquiv B).hom = normalizeCounitStrongTrans B :=
  StrongTrans.equivOfApp_hom _ _ _

@[simp, grind =]
theorem normalizeCounitEquiv_inv_app (a : LocallyDiscrete (Paths B)) :
    (normalizeCounitEquiv B).inv.app a = 𝟙 a :=
  StrongTrans.equivOfApp_inv_app _ _ _ a

variable (B) in
/-- Constructive normalization biequivalence between the free bicategory `FreeBicategory B` on any
quiver `B` and the strict locally discrete bicategory `LocallyDiscrete (Paths B)` on the path
category of `B`, with forward pseudofunctor `FreeBicategory.normalize B` and inverse pseudofunctor
`FreeBicategory.inclusion B`. -/
@[expose] def normalizeBiequivalence :
    TauCeti.Biequivalence (FreeBicategory B) (LocallyDiscrete (Paths B)) where
  functor := normalize B
  inverse := inclusion B
  unitEquiv := normalizeUnitEquiv B
  counitEquiv := normalizeCounitEquiv B

@[simp, grind =]
theorem normalizeBiequivalence_functor :
    (normalizeBiequivalence B).functor = normalize B := rfl

@[simp, grind =]
theorem normalizeBiequivalence_inverse :
    (normalizeBiequivalence B).inverse = inclusion B := rfl

@[simp, grind =]
theorem normalizeBiequivalence_unitEquiv :
    (normalizeBiequivalence B).unitEquiv = normalizeUnitEquiv B := rfl

@[simp, grind =]
theorem normalizeBiequivalence_counitEquiv :
    (normalizeBiequivalence B).counitEquiv = normalizeCounitEquiv B := rfl

variable (B) in
/-- The normalization pseudofunctor `FreeBicategory.normalize B` is a local equivalence. -/
instance isLocalEquivalence_normalize : (normalize B).IsLocalEquivalence :=
  (normalizeBiequivalence B).isLocalEquivalence_functor

variable (B) in
/-- The normalization pseudofunctor `FreeBicategory.normalize B` is biessentially surjective. -/
instance isBiessSurj_normalize : (normalize B).IsBiessSurj :=
  (normalizeBiequivalence B).isBiessSurj_functor

variable (B) in
/-- The normalization pseudofunctor `FreeBicategory.normalize B` is a biequivalence pseudofunctor.
-/
instance isBiequivalence_normalize : (normalize B).IsBiequivalence :=
  (normalizeBiequivalence B).isBiequivalence_functor

variable (B) in
/-- The path-inclusion pseudofunctor `FreeBicategory.inclusion B` is a local equivalence. -/
instance isLocalEquivalence_inclusion : (inclusion B).IsLocalEquivalence :=
  (normalizeBiequivalence B).symm.isLocalEquivalence_functor

variable (B) in
/-- The path-inclusion pseudofunctor `FreeBicategory.inclusion B` is biessentially surjective. -/
instance isBiessSurj_inclusion : (inclusion B).IsBiessSurj :=
  (normalizeBiequivalence B).symm.isBiessSurj_functor

variable (B) in
/-- The path-inclusion pseudofunctor `FreeBicategory.inclusion B` is a biequivalence
pseudofunctor. -/
instance isBiequivalence_inclusion : (inclusion B).IsBiequivalence :=
  (normalizeBiequivalence B).isBiequivalence_inverse

/-- In `FreeBicategory B`, the formal composite `Hom.comp (Hom.id a) (Hom.id a)` is syntactically
distinct from `Hom.id a`. -/
theorem hom_comp_id_ne_id (a : B) : Hom.comp (Hom.id (B := B) a) (Hom.id a) ≠ Hom.id a :=
  fun h ↦ nomatch h

variable (B) in
/-- For any nonempty quiver `B`, the free bicategory `FreeBicategory B` is not strict because
left identity composition `𝟙 a ≫ 𝟙 a = 𝟙 a` fails on formal `1`-cell syntax trees. -/
theorem not_strict [Nonempty B] : ¬ Bicategory.Strict (FreeBicategory B) := by
  rintro ⟨hid, _, _, _, _, _⟩
  obtain ⟨a⟩ := ‹Nonempty B›
  let x : FreeBicategory B := a
  exact hom_comp_id_ne_id a (hid (𝟙 x))

/-- Transfer `[Nontrivial B]` to `FreeBicategory B`. -/
instance instNontrivial [Nontrivial B] : Nontrivial (FreeBicategory B) :=
  inferInstanceAs (Nontrivial B)

/-- Transfer `[Nontrivial B]` to `Paths B`. -/
instance _root_.CategoryTheory.Paths.instNontrivial [Nontrivial B] : Nontrivial (Paths B) :=
  inferInstanceAs (Nontrivial B)

/-- Concrete `[Nontrivial]` witness: `FreeBicategory (Discrete (Fin 2))` is a `[Nontrivial]`
non-strict bicategory. -/
theorem not_strict_discreteFin2 : ¬ Bicategory.Strict (FreeBicategory (Discrete (Fin 2))) :=
  not_strict (Discrete (Fin 2))

variable (B) in
/-- For any `[Nontrivial]` quiver `B`, `FreeBicategory B` and `LocallyDiscrete (Paths B)` are both
`[Nontrivial]` and biequivalent via `normalizeBiequivalence B`, while `FreeBicategory B` is not
strict and `LocallyDiscrete (Paths B)` is strict. -/
theorem not_strict_and_strict_normalize [Nontrivial B] :
    Nontrivial (FreeBicategory B) ∧
      Nontrivial (LocallyDiscrete (Paths B)) ∧
      ¬ Bicategory.Strict (FreeBicategory B) ∧
      Bicategory.Strict (LocallyDiscrete (Paths B)) ∧
      Nonempty (TauCeti.Biequivalence (FreeBicategory B) (LocallyDiscrete (Paths B))) :=
  ⟨inferInstance, inferInstance, not_strict B, inferInstance, ⟨normalizeBiequivalence B⟩⟩

end NormalizationBiequivalence

end CategoryTheory.FreeBicategory

namespace CategoryTheory.Pseudofunctor.StrongTrans

open _root_.CategoryTheory.Bicategory

section Extensionality

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- Evaluating an `eqToHom` modification between strong transformations `σ₁ = σ₂` at an object
`a : A` gives `eqToHom` of the component equality `σ₁.app a = σ₂.app a`. -/
@[simp, grind =]
theorem eqToHom_as_app {F G : A ⥤ᵖ D} {σ₁ σ₂ : F ⟶ G} (h : σ₁ = σ₂) (a : A) :
    (eqToHom h).as.app a = eqToHom (congrArg (fun τ ↦ τ.app a) h) := by
  subst h; rfl

end Extensionality

end CategoryTheory.Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

open _root_.CategoryTheory.Bicategory
open scoped Pseudofunctor.StrongTrans

section ImageStrictification

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- Full sub-bicategory of `D` induced along the object map `J.obj : B → D` of a pseudofunctor
`J : B ⥤ᵖ D`. Its `0`-cells are the objects of `B`, while its hom-categories `(a ⟶ b)` are the full
hom-categories `(J.obj a ⟶ J.obj b)` of `D`. When `[Bicategory.Strict D]` holds, `J.StrictifyOf`
inherits `Bicategory.Strict` automatically from `InducedBicategory`. -/
abbrev StrictifyOf (J : B ⥤ᵖ D) : Type u₁ :=
  InducedBicategory D J.obj

/-- Transfer `[Nontrivial B]` to `J.StrictifyOf`. -/
instance instNontrivialStrictifyOf (J : B ⥤ᵖ D) [Nontrivial B] :
    Nontrivial J.StrictifyOf :=
  inferInstanceAs (Nontrivial B)

/-- Canonical factorization of a pseudofunctor `J : B ⥤ᵖ D` through its full image induced
bicategory `J.StrictifyOf`, acting as the identity on `0`-cells and forwarding `1`-cells, `2`-cells,
and coherence `2`-isomorphisms via `J`. -/
@[expose] def toStrictifyOf (J : B ⥤ᵖ D) : B ⥤ᵖ J.StrictifyOf where
  obj a := a
  map f := InducedBicategory.mkHom (J.map f)
  map₂ θ := InducedBicategory.mkHom₂ (J.map₂ θ)
  map₂_id f := by ext; exact J.map₂_id f
  map₂_comp θ φ := by ext; exact J.map₂_comp θ φ
  mapId a := InducedBicategory.isoMk (J.mapId a)
  mapComp f g := InducedBicategory.isoMk (J.mapComp f g)
  map₂_whisker_left f _ _ θ := by ext; exact J.map₂_whisker_left f θ
  map₂_whisker_right θ g := by ext; exact J.map₂_whisker_right θ g
  map₂_associator f g h := by ext; exact J.map₂_associator f g h
  map₂_left_unitor f := by ext; exact J.map₂_left_unitor f
  map₂_right_unitor f := by ext; exact J.map₂_right_unitor f

@[simp, grind =]
theorem toStrictifyOf_obj (J : B ⥤ᵖ D) (a : B) : J.toStrictifyOf.obj a = a := rfl

@[simp, grind =]
theorem toStrictifyOf_map (J : B ⥤ᵖ D) {a b : B} (f : a ⟶ b) :
    J.toStrictifyOf.map f = InducedBicategory.mkHom (J.map f) := rfl

@[simp, grind =]
theorem toStrictifyOf_map_hom (J : B ⥤ᵖ D) {a b : B} (f : a ⟶ b) :
    (J.toStrictifyOf.map f).hom = J.map f := rfl

@[simp, grind =]
theorem toStrictifyOf_map₂ (J : B ⥤ᵖ D) {a b : B} {f g : a ⟶ b} (θ : f ⟶ g) :
    J.toStrictifyOf.map₂ θ = InducedBicategory.mkHom₂ (J.map₂ θ) := rfl

@[simp, grind =]
theorem toStrictifyOf_mapId (J : B ⥤ᵖ D) (a : B) :
    J.toStrictifyOf.mapId a = InducedBicategory.isoMk (J.mapId a) := rfl

@[simp, grind =]
theorem toStrictifyOf_mapComp (J : B ⥤ᵖ D) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    J.toStrictifyOf.mapComp f g = InducedBicategory.isoMk (J.mapComp f g) := rfl

/-- Composing `J.toStrictifyOf` with the strict forgetful pseudofunctor
`InducedBicategory.forget : StrictPseudofunctor J.StrictifyOf D` recovers `J` strictly as a
`Pseudofunctor B D`. -/
@[simp, grind =]
theorem toStrictifyOf_comp_forget (J : B ⥤ᵖ D) :
    J.toStrictifyOf.comp (InducedBicategory.forget (C := D) (F := J.obj)).toPseudofunctor = J := by
  have h1 : ∀ a : B,
      ((InducedBicategory.forget (C := D) (F := J.obj)).toPseudofunctor.map₂Iso
        (J.toStrictifyOf.mapId a) ≪≫
        (InducedBicategory.forget (C := D) (F := J.obj)).toPseudofunctor.mapId
          (J.toStrictifyOf.obj a)) = J.mapId a := by
    intro a
    ext
    change (J.mapId a).hom ≫ (eqToIso rfl).hom = (J.mapId a).hom
    exact Category.comp_id _
  have h2 : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      ((InducedBicategory.forget (C := D) (F := J.obj)).toPseudofunctor.map₂Iso
        (J.toStrictifyOf.mapComp f g) ≪≫
        (InducedBicategory.forget (C := D) (F := J.obj)).toPseudofunctor.mapComp
          (J.toStrictifyOf.map f) (J.toStrictifyOf.map g)) = J.mapComp f g := by
    intro a b c f g
    ext
    change (J.mapComp f g).hom ≫ (eqToIso rfl).hom = (J.mapComp f g).hom
    exact Category.comp_id _
  cases J with
  | mk pre mapId mapComp =>
    cases pre with
    | mk preS =>
      cases preS with
      | mk preF =>
        cases preF
        dsimp only [toStrictifyOf, Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
          Prefunctor.comp] at h1 h2 ⊢
        congr
        · funext a
          exact h1 a
        · funext a b c f g
          exact h2 f g

/-- Canonical isomorphism (packaged as an equivalence of categories) between each hom-category of
`InducedBicategory D F` and the corresponding hom-category `(F a ⟶ F b)` in `D`. -/
@[expose] def inducedForgetHomEquiv {X : Type u₁} {F : X → D}
    (a b : InducedBicategory D F) :
    (a ⟶ b) ≌ (F a ⟶ F b) where
  functor := (InducedBicategory.forget (C := D) (F := F)).toPseudofunctor.mapFunctor a b
  inverse :=
    { obj := fun f ↦ InducedBicategory.mkHom f
      map := fun θ ↦ InducedBicategory.mkHom₂ θ }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun θ ↦ by
    ext
    exact (Category.comp_id θ.hom).trans (Category.id_comp θ.hom).symm)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun θ ↦
    (Category.comp_id θ).trans (Category.id_comp θ).symm)
  functor_unitIso_comp f := by
    change 𝟙 f.hom ≫ 𝟙 f.hom = 𝟙 f.hom
    exact Category.id_comp _

@[simp, grind =]
theorem inducedForgetHomEquiv_functor {X : Type u₁} {F : X → D}
    (a b : InducedBicategory D F) :
    (inducedForgetHomEquiv a b).functor =
      (InducedBicategory.forget (C := D) (F := F)).toPseudofunctor.mapFunctor a b := rfl

@[simp, grind =]
theorem inducedForgetHomEquiv_inverse_obj {X : Type u₁} {F : X → D}
    (a b : InducedBicategory D F) (f : F a ⟶ F b) :
    (inducedForgetHomEquiv a b).inverse.obj f = InducedBicategory.mkHom f := rfl

/-- The forgetful pseudofunctor `(InducedBicategory.forget).toPseudofunctor` from any full induced
bicategory `InducedBicategory D F` to `D` is a local equivalence. -/
instance isLocalEquivalence_inducedBicategory_forget {X : Type u₁} (F : X → D) :
    (InducedBicategory.forget (C := D) (F := F)).toPseudofunctor.IsLocalEquivalence :=
  ⟨fun a b ↦ (inducedForgetHomEquiv a b).isEquivalence_functor⟩

/-- For every pseudofunctor `J : B ⥤ᵖ D`, the image factorization `J.toStrictifyOf : B ⥤ᵖ
J.StrictifyOf` is surjective on `0`-cells and therefore unconditionally biessentially surjective. -/
instance isBiessSurj_toStrictifyOf (J : B ⥤ᵖ D) : J.toStrictifyOf.IsBiessSurj :=
  ⟨fun c ↦ ⟨c, ⟨Bicategory.Equivalence.id c⟩⟩⟩

/-- The image factorization `J.toStrictifyOf : B ⥤ᵖ J.StrictifyOf` is a local equivalence if and
only if `J : B ⥤ᵖ D` is a local equivalence. -/
@[grind =]
theorem isLocalEquivalence_toStrictifyOf_iff (J : B ⥤ᵖ D) :
    J.toStrictifyOf.IsLocalEquivalence ↔ J.IsLocalEquivalence := by
  constructor
  · intro h
    have hcomp :
        (J.toStrictifyOf.comp
          (InducedBicategory.forget (C := D) (F := J.obj)).toPseudofunctor).IsLocalEquivalence :=
      inferInstance
    rwa [J.toStrictifyOf_comp_forget] at hcomp
  · intro h
    refine ⟨fun a b ↦ ?_⟩
    let G := (InducedBicategory.forget (C := D) (F := J.obj)).toPseudofunctor.mapFunctor
      (J.toStrictifyOf.obj a) (J.toStrictifyOf.obj b)
    have hG : G.IsEquivalence := inferInstance
    have hcomp : (J.toStrictifyOf.mapFunctor a b ⋙ G).IsEquivalence := by
      change ((J.toStrictifyOf.comp
        (InducedBicategory.forget (C := D) (F := J.obj)).toPseudofunctor).mapFunctor a b
        ).IsEquivalence
      rw [J.toStrictifyOf_comp_forget]
      infer_instance
    exact @Functor.isEquivalence_of_comp_right _ _ _ _ _ _
      (J.toStrictifyOf.mapFunctor a b) G hG hcomp

/-- Whenever `J : B ⥤ᵖ D` is a local equivalence, its factorization `J.toStrictifyOf` onto the full
induced bicategory `J.StrictifyOf` is also a local equivalence. -/
instance isLocalEquivalence_toStrictifyOf (J : B ⥤ᵖ D) [J.IsLocalEquivalence] :
    J.toStrictifyOf.IsLocalEquivalence :=
  (J.isLocalEquivalence_toStrictifyOf_iff).mpr inferInstance

/-- The image factorization `J.toStrictifyOf` is a biequivalence pseudofunctor if and only if `J`
is a local equivalence. -/
@[grind =]
theorem isBiequivalence_toStrictifyOf_iff (J : B ⥤ᵖ D) :
    J.toStrictifyOf.IsBiequivalence ↔ J.IsLocalEquivalence := by
  rw [isBiequivalence_iff, and_iff_right (inferInstance : J.toStrictifyOf.IsBiessSurj),
    J.isLocalEquivalence_toStrictifyOf_iff]

/-- Whenever `J : B ⥤ᵖ D` is a local equivalence, `J.toStrictifyOf` is a biequivalence
pseudofunctor. -/
instance isBiequivalence_toStrictifyOf (J : B ⥤ᵖ D) [J.IsLocalEquivalence] :
    J.toStrictifyOf.IsBiequivalence :=
  (J.isBiequivalence_toStrictifyOf_iff).mpr inferInstance

/-- Explicit biequivalence `TauCeti.Biequivalence B J.StrictifyOf` induced by any locally
equivalent pseudofunctor `J : B ⥤ᵖ D` via Whitehead's criterion. When `[Bicategory.Strict D]` holds
(for instance `D = (Bᵒᵖ ⥤ᵖ Cat)` with `J` the bicategorical Yoneda embedding), `J.StrictifyOf` is a
strict bicategory biequivalent to `B`. -/
noncomputable def strictifyOfBiequivalence (J : B ⥤ᵖ D) [J.IsLocalEquivalence] :
    TauCeti.Biequivalence B J.StrictifyOf :=
  J.toStrictifyOf.biequivalenceOfBiessSurjOfLocalEquivalence

@[simp, grind =]
theorem strictifyOfBiequivalence_functor (J : B ⥤ᵖ D) [J.IsLocalEquivalence] :
    (J.strictifyOfBiequivalence).functor = J.toStrictifyOf :=
  J.toStrictifyOf.biequivalenceOfBiessSurjOfLocalEquivalence_functor

end ImageStrictification

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Bicategory

open Pseudofunctor
open scoped Pseudofunctor.StrongTrans

section YonedaStrictification

variable (B : Type u₁) [Bicategory.{w₁, v₁} B]

/-- Canonical Yoneda strictification `Strict(B)` of a bicategory `B`, defined as the full induced
sub-bicategory `(Bicategory.yoneda (B := B)).StrictifyOf` of the strict functor bicategory
`Bᵒᵖ ⥤ᵖ Cat.{w₁, v₁}` along the object map `a ↦ yoneda.obj a`. -/
abbrev YonedaStrictification : Type u₁ :=
  (Bicategory.yoneda (B := B)).StrictifyOf

/-- The Yoneda strictification `YonedaStrictification B` of any bicategory `B` is a strict
bicategory. -/
instance instStrictYonedaStrictification : Bicategory.Strict (YonedaStrictification B) :=
  inferInstance

/-- Canonical Yoneda strictification pseudofunctor `B ⥤ᵖ YonedaStrictification B` factoring
`Bicategory.yoneda` through `YonedaStrictification B`. -/
@[expose] def toYonedaStrictification : B ⥤ᵖ YonedaStrictification B :=
  (Bicategory.yoneda (B := B)).toStrictifyOf

@[simp, grind =]
theorem toYonedaStrictification_obj (a : B) :
    (toYonedaStrictification B).obj a = a := rfl

@[simp, grind =]
theorem toYonedaStrictification_map {a b : B} (f : a ⟶ b) :
    (toYonedaStrictification B).map f = InducedBicategory.mkHom (yoneda.map f) := rfl

/-- `toYonedaStrictification B` is biessentially surjective. -/
instance isBiessSurj_toYonedaStrictification : (toYonedaStrictification B).IsBiessSurj :=
  inferInstanceAs (Bicategory.yoneda (B := B)).toStrictifyOf.IsBiessSurj

/-- `toYonedaStrictification B` is a local equivalence. -/
instance isLocalEquivalence_toYonedaStrictification :
    (toYonedaStrictification B).IsLocalEquivalence :=
  inferInstanceAs (Bicategory.yoneda (B := B)).toStrictifyOf.IsLocalEquivalence

/-- `toYonedaStrictification B` is a biequivalence pseudofunctor. -/
instance isBiequivalence_toYonedaStrictification :
    (toYonedaStrictification B).IsBiequivalence :=
  inferInstanceAs (Bicategory.yoneda (B := B)).toStrictifyOf.IsBiequivalence

/-- **Street–Yoneda Strictification Theorem**: every bicategory `B` is biequivalent to the strict
bicategory `YonedaStrictification B` via `toYonedaStrictification B`. -/
noncomputable def yonedaStrictificationBiequivalence :
    TauCeti.Biequivalence B (YonedaStrictification B) :=
  (Bicategory.yoneda (B := B)).strictifyOfBiequivalence

@[simp, grind =]
theorem yonedaStrictificationBiequivalence_functor :
    (yonedaStrictificationBiequivalence B).functor = toYonedaStrictification B :=
  (Bicategory.yoneda (B := B)).strictifyOfBiequivalence_functor

end YonedaStrictification

end CategoryTheory.Bicategory
