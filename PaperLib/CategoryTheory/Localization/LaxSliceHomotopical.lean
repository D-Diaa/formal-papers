/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Bicategory.LaxSlice
public import PaperLib.CategoryTheory.Localization.Homotopical

/-!
# Homotopical Reflection and Isomorphism Characterization in Lax and Pseudo-Slices

This module studies forgetful functors, `1`- and `2`-isomorphism characterizations, local triple
lifting, and reflection of two-out-of-six, homotopicality, and retract stability for lax slice
and pseudo-slice strict `2`-categories `LaxSlice K X` and `PseudoSlice K X` over an object `X`
in a strict `2`-category `K`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.CategoryTheory.Localization.laxSliceForget`,
  `PaperLib.CategoryTheory.Localization.pseudoSliceForget`,
  `PaperLib.CategoryTheory.Localization.pseudoSliceToLaxSlice`,
  `PaperLib.CategoryTheory.Localization.laxSliceHomForget`,
  `PaperLib.CategoryTheory.Localization.pseudoSliceHomForget`:
  forgetful and inclusion functors on `1`-morphisms and hom-categories of `LaxSlice K X` and
  `PseudoSlice K X`.

## Main results

* `PaperLib.CategoryTheory.Localization.laxSlice_isIso_iff`,
  `PaperLib.CategoryTheory.Localization.pseudoSlice_isIso_iff`,
  `PaperLib.CategoryTheory.Localization.pseudoSlice_forget_reflects_isomorphisms`,
  `PaperLib.CategoryTheory.Localization.pseudoSliceToLaxSlice_map_isIso_iff`,
  `PaperLib.CategoryTheory.Localization.laxSlice_twoHom_isIso_iff`,
  `PaperLib.CategoryTheory.Localization.pseudoSlice_twoHom_isIso_iff`:
  exact characterizations of `1`-isomorphisms and `2`-isomorphisms in `LaxSlice K X` and
  `PseudoSlice K X`.
* `PaperLib.CategoryTheory.Localization.laxSlice_lift_triple`,
  `PaperLib.CategoryTheory.Localization.pseudoSlice_lift_triple`:
  local lifting of composable triples from `K` into `LaxSlice K X` and `PseudoSlice K X`.
* `PaperLib.CategoryTheory.Localization.laxSlice_forget_reflects_hasTwoOutOfSix`,
  `PaperLib.CategoryTheory.Localization.pseudoSlice_forget_reflects_hasTwoOutOfSix`,
  `PaperLib.CategoryTheory.Localization.laxSlice_forget_reflects_hasTwoOutOfSix_of_unique`,
  `PaperLib.CategoryTheory.Localization.laxSlice_forget_reflects_isHomotopical`,
  `PaperLib.CategoryTheory.Localization.laxSlice_forget_reflects_isStableUnderRetracts`,
  `PaperLib.CategoryTheory.Localization.laxSlice_invertibleTri_containsIdentities_and_comp`:
  reflection of `HasTwoOutOfSix`, `IsHomotopical`, and `IsStableUnderRetracts` from
  `LaxSlice K X` and `PseudoSlice K X` to `K`, and closure of invertible-triangle morphisms under
  identities and composition.
* `PaperLib.CategoryTheory.Localization.retracts_eq_self_of_isSaturated`,
  `PaperLib.CategoryTheory.Localization.laxSlice_oneIso_strict_separation`:
  idempotence of retract closure for saturated morphism classes and strict separation between
  underlying `1`-isomorphisms and lax-slice isomorphisms in `Cat`.

## References

* [D. G. Quillen, *Homotopical algebra*][Quillen1967] (1967), Lecture Notes in Mathematics 43, Ch.
  I, MR223432.
* [M. Kashiwara and P. Schapira, *Categories and Sheaves*][Kashiwara2006] (2006), Grundlehren der
  mathematischen Wissenschaften 332, Ch. 7, doi:10.1007/3-540-27950-4.
* [E. Riehl, *Category theory in context*][riehl2017] (2017), Dover Publications, Ch. 1 & Ch. 5,
  ISBN 048680903X.
* [E. Riehl and D. Verity, *Elements of ∞-Category Theory*][RiehlVerity2022] (2022), Cambridge
  Studies in Advanced Mathematics, Appendix B, doi:10.1017/9781108936880.

## Tags

homotopical category, two-out-of-six, saturation, lax slice, pseudo-slice, strict 2-category
-/

public section

universe w v v' u u'

open CategoryTheory Bicategory

namespace PaperLib.CategoryTheory.Localization

/-! ### 1. Forgetful and Inclusion Functors on Lax and Pseudo-Slices -/

section ForgetfulFunctors

variable (K : Type u) [Bicategory.{w, v} K] [Bicategory.Strict K] (X : K)

/-- Forgetful functor from the lax slice strict `2`-category `LaxSlice K X` to `K`, mapping
`⟨Z, p⟩ ↦ Z` and `⟨f, a⟩ ↦ f`. -/
@[expose, simps]
def laxSliceForget : Bicategory.LaxSlice K X ⥤ K where
  obj Z := Z.left
  map f := f.left
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Componentwise definitional equations for `laxSliceForget`. -/
theorem laxSliceForget_def (Z₁ Z₂ : Bicategory.LaxSlice K X) (f : Z₁ ⟶ Z₂) :
    (laxSliceForget K X).obj Z₁ = Z₁.left ∧ (laxSliceForget K X).map f = f.left :=
  ⟨rfl, rfl⟩

/-- Forgetful functor from the pseudo-slice strict `2`-category `PseudoSlice K X` to `K`, mapping
`⟨Z, p⟩ ↦ Z` and `⟨f, e⟩ ↦ f`. -/
@[expose, simps]
def pseudoSliceForget : Bicategory.PseudoSlice K X ⥤ K where
  obj Z := Z.left
  map f := f.left
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Componentwise definitional equations for `pseudoSliceForget`. -/
theorem pseudoSliceForget_def (Z₁ Z₂ : Bicategory.PseudoSlice K X) (f : Z₁ ⟶ Z₂) :
    (pseudoSliceForget K X).obj Z₁ = Z₁.left ∧ (pseudoSliceForget K X).map f = f.left :=
  ⟨rfl, rfl⟩

/-- Canonical `1`-functor embedding `PseudoSlice K X` into `LaxSlice K X` by forgetting
invertibility of the triangle `2`-cell. -/
@[expose, simps]
def pseudoSliceToLaxSlice : Bicategory.PseudoSlice K X ⥤ Bicategory.LaxSlice K X where
  obj Z := ⟨Z.left, Z.hom⟩
  map f := ⟨f.left, f.tri.hom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusion `PseudoSlice K X ⥤ LaxSlice K X` strictly intertwines the forgetful functors to
`K`. -/
@[simp]
theorem pseudoSliceToLaxSlice_comp_laxSliceForget :
    pseudoSliceToLaxSlice K X ⋙ laxSliceForget K X = pseudoSliceForget K X := rfl

/-- `pseudoSliceToLaxSlice` is faithful on `1`-morphisms. -/
instance instFaithfulPseudoSliceToLaxSlice : (pseudoSliceToLaxSlice K X).Faithful where
  map_injective {Z₁ Z₂} f g h := by
    have hleft : f.left = g.left := congrArg Bicategory.LaxSlice.Hom.left h
    rcases f with ⟨fl, ft⟩
    rcases g with ⟨gl, gt⟩
    dsimp only [pseudoSliceToLaxSlice] at h hleft
    subst hleft
    have hhom : ft.hom = gt.hom := by
      injection h
    congr
    exact Iso.ext hhom

end ForgetfulFunctors

section HomForgetfulFunctors

variable {K : Type u} [Bicategory.{w, v} K] [Bicategory.Strict K] {X : K}

/-- Forgetful functor on hom-categories `(Z₁ ⟶ Z₂) ⥤ (Z₁.left ⟶ Z₂.left)` in `LaxSlice K X`. -/
@[expose, simps]
def laxSliceHomForget (Z₁ Z₂ : Bicategory.LaxSlice K X) : (Z₁ ⟶ Z₂) ⥤ (Z₁.left ⟶ Z₂.left) where
  obj f := f.left
  map η := η.left
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `laxSliceHomForget` is faithful on `2`-morphisms. -/
instance instFaithfulLaxSliceHomForget (Z₁ Z₂ : Bicategory.LaxSlice K X) :
    (laxSliceHomForget Z₁ Z₂).Faithful where
  map_injective h := Bicategory.LaxSlice.TwoHom.ext h

/-- Forgetful functor on hom-categories `(Z₁ ⟶ Z₂) ⥤ (Z₁.left ⟶ Z₂.left)` in
`PseudoSlice K X`. -/
@[expose, simps]
def pseudoSliceHomForget (Z₁ Z₂ : Bicategory.PseudoSlice K X) :
    (Z₁ ⟶ Z₂) ⥤ (Z₁.left ⟶ Z₂.left) where
  obj f := f.left
  map η := η.left
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `pseudoSliceHomForget` is faithful on `2`-morphisms. -/
instance instFaithfulPseudoSliceHomForget (Z₁ Z₂ : Bicategory.PseudoSlice K X) :
    (pseudoSliceHomForget Z₁ Z₂).Faithful where
  map_injective h := Bicategory.PseudoSlice.TwoHom.ext h

end HomForgetfulFunctors

/-! ### 2. Isomorphism Characterization in Lax and Pseudo-Slices -/

section IsoCharacterization

variable {K : Type u} [Bicategory.{w, v} K] [Bicategory.Strict K] {X : K}

private theorem strict_whiskerLeft_of_id_eq {a b : K} {p : a ⟶ a} (hp : p = 𝟙 a)
    {s t : a ⟶ b} (η : s ⟶ t) :
    p ◁ η =
      eqToHom (by rw [hp, Bicategory.Strict.id_comp]) ≫ η ≫
        eqToHom (by rw [hp, Bicategory.Strict.id_comp]) := by
  subst hp
  have hnat := Bicategory.leftUnitor_naturality η
  rw [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.leftUnitor_eqToIso,
    eqToIso.hom, eqToIso.hom] at hnat
  calc
    𝟙 a ◁ η
      = (𝟙 a ◁ η) ≫ eqToHom (Bicategory.Strict.id_comp t) ≫
          eqToHom (Bicategory.Strict.id_comp t).symm := by simp
    _ = ((𝟙 a ◁ η) ≫ eqToHom (Bicategory.Strict.id_comp t)) ≫
          eqToHom (Bicategory.Strict.id_comp t).symm := by simp only [Category.assoc]
    _ = (eqToHom (Bicategory.Strict.id_comp s) ≫ η) ≫
          eqToHom (Bicategory.Strict.id_comp t).symm := by rw [hnat]
    _ = eqToHom (Bicategory.Strict.id_comp s) ≫ η ≫
          eqToHom (Bicategory.Strict.id_comp t).symm := by simp only [Category.assoc]

private theorem strict_double_whiskerLeft_of_comp_eq_id {a b c : K}
    {u : a ⟶ b} {v : b ⟶ a} (huv : u ≫ v = 𝟙 a) {s t : a ⟶ c} (η : s ⟶ t) :
    u ◁ (v ◁ η) =
      eqToHom (by rw [← Bicategory.Strict.assoc, huv, Bicategory.Strict.id_comp]) ≫ η ≫
        eqToHom (by rw [← Bicategory.Strict.assoc, huv, Bicategory.Strict.id_comp]) := by
  have hnat := Bicategory.associator_naturality_right u v η
  rw [Bicategory.Strict.associator_eqToIso, Bicategory.Strict.associator_eqToIso,
    eqToIso.hom, eqToIso.hom] at hnat
  have hw := strict_whiskerLeft_of_id_eq huv η
  have h1 :
      u ◁ (v ◁ η) =
        eqToHom (Bicategory.Strict.assoc u v s).symm ≫
          ((u ≫ v) ◁ η) ≫ eqToHom (Bicategory.Strict.assoc u v t) := by
    calc
      u ◁ (v ◁ η)
        = (eqToHom (Bicategory.Strict.assoc u v s).symm ≫
            eqToHom (Bicategory.Strict.assoc u v s)) ≫ u ◁ (v ◁ η) := by simp
      _ = eqToHom (Bicategory.Strict.assoc u v s).symm ≫
            (eqToHom (Bicategory.Strict.assoc u v s) ≫ u ◁ (v ◁ η)) := by
          simp only [Category.assoc]
      _ = eqToHom (Bicategory.Strict.assoc u v s).symm ≫
            (((u ≫ v) ◁ η) ≫ eqToHom (Bicategory.Strict.assoc u v t)) := by
          rw [hnat]
      _ = eqToHom (Bicategory.Strict.assoc u v s).symm ≫
            ((u ≫ v) ◁ η) ≫ eqToHom (Bicategory.Strict.assoc u v t) := rfl
  rw [h1, hw]
  simp only [Category.assoc]
  rw [eqToHom_trans_assoc]
  simp only [eqToHom_trans]

private theorem laxSlice_eq_tri {Z₁ Z₂ : Bicategory.LaxSlice K X} {f₁ f₂ : Z₁ ⟶ Z₂}
    (h : f₁ = f₂) :
    f₁.tri = eqToHom (congrArg (fun φ ↦ φ.left ≫ Z₂.hom) h) ≫ f₂.tri ≫
      eqToHom (congrArg (fun _ ↦ Z₁.hom) h).symm := by
  subst h
  simp

private theorem laxSlice_comp_eq_id_tri {Z₁ Z₂ : Bicategory.LaxSlice K X}
    (a : Z₁ ⟶ Z₂) (b : Z₂ ⟶ Z₁) (h : a ≫ b = 𝟙 Z₁) :
    (a.left ◁ b.tri) ≫ a.tri =
      eqToHom (by
        have hl : a.left ≫ b.left = 𝟙 Z₁.left := by
          simpa [Bicategory.LaxSlice.comp_left, Bicategory.LaxSlice.id_left] using
            congrArg Bicategory.LaxSlice.Hom.left h
        rw [← Bicategory.Strict.assoc, hl, Bicategory.Strict.id_comp]) := by
  have ht := laxSlice_eq_tri h
  simp only [Bicategory.LaxSlice.comp_tri, Bicategory.LaxSlice.id_tri,
    Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso,
    eqToIso.hom, eqToHom_refl, Category.comp_id] at ht
  have h2 := congrArg (eqToHom (Bicategory.Strict.assoc a.left b.left Z₁.hom).symm ≫ ·) ht
  simpa [Category.assoc, eqToHom_trans] using h2

private theorem laxSlice_tri_isIso {Z₁ Z₂ : Bicategory.LaxSlice K X} (f : Z₁ ⟶ Z₂) [IsIso f] :
    IsIso f.tri := by
  let g : Z₂ ⟶ Z₁ := inv f
  have hfg : f ≫ g = 𝟙 Z₁ := IsIso.hom_inv_id f
  have hgf : g ≫ f = 𝟙 Z₂ := IsIso.inv_hom_id f
  have hfgLeft : f.left ≫ g.left = 𝟙 Z₁.left := by
    simpa [Bicategory.LaxSlice.comp_left, Bicategory.LaxSlice.id_left] using
      congrArg Bicategory.LaxSlice.Hom.left hfg
  have hfgTri := laxSlice_comp_eq_id_tri f g hfg
  have hgfTri := laxSlice_comp_eq_id_tri g f hgf
  have hfgL_id : (f.left ≫ g.left) ≫ Z₁.hom = Z₁.hom := by
    rw [hfgLeft, Bicategory.Strict.id_comp]
  let e1 : Z₁.hom = f.left ≫ g.left ≫ Z₁.hom :=
    (Bicategory.Strict.assoc f.left g.left Z₁.hom ▸ hfgL_id).symm
  let k : Z₁.hom ⟶ f.left ≫ Z₂.hom := eqToHom e1 ≫ (f.left ◁ g.tri)
  refine ⟨⟨k, ?_, ?_⟩⟩
  · have hw := strict_double_whiskerLeft_of_comp_eq_id hfgLeft f.tri
    have heqA' : f.left ≫ g.left ≫ f.left ≫ Z₂.hom = f.left ≫ Z₂.hom := by
      rw [← Bicategory.Strict.assoc, hfgLeft, Bicategory.Strict.id_comp]
    have hcomp1 :
        f.tri ≫ eqToHom e1 =
          eqToHom heqA'.symm ≫
            (eqToHom (by rw [← Bicategory.Strict.assoc, hfgLeft, Bicategory.Strict.id_comp]) ≫
              f.tri ≫
              eqToHom (by rw [← Bicategory.Strict.assoc, hfgLeft, Bicategory.Strict.id_comp])) := by
      simp
    have hcomp3 :
        f.left ◁ ((g.left ◁ f.tri) ≫ g.tri) = eqToHom heqA' := by
      rw [hgfTri, Bicategory.whiskerLeft_eqToHom]
    calc
      f.tri ≫ k
        = (f.tri ≫ eqToHom e1) ≫ (f.left ◁ g.tri) := by simp only [k, Category.assoc]
      _ = eqToHom heqA'.symm ≫
            ((f.left ◁ (g.left ◁ f.tri)) ≫ (f.left ◁ g.tri)) := by
          rw [hcomp1, Category.assoc, ← hw]
      _ = eqToHom heqA'.symm ≫ (f.left ◁ ((g.left ◁ f.tri) ≫ g.tri)) := by
          rw [← Bicategory.whiskerLeft_comp]
      _ = 𝟙 (f.left ≫ Z₂.hom) := by
          rw [hcomp3, eqToHom_trans, eqToHom_refl]
  · calc
      k ≫ f.tri
        = eqToHom e1 ≫ ((f.left ◁ g.tri) ≫ f.tri) := by simp only [k, Category.assoc]
      _ = 𝟙 Z₁.hom := by
          rw [hfgTri, eqToHom_trans, eqToHom_refl]

/-- Exact characterization of `1`-isomorphisms in `LaxSlice K X`: a `1`-morphism `f : Z₁ ⟶ Z₂`
is an isomorphism if and only if both `f.left` and `f.tri` are isomorphisms in `K`. -/
theorem laxSlice_isIso_iff {Z₁ Z₂ : Bicategory.LaxSlice K X} (f : Z₁ ⟶ Z₂) :
    IsIso f ↔ IsIso f.left ∧ IsIso f.tri := by
  constructor
  · intro hf
    exact ⟨Functor.map_isIso (laxSliceForget K X) f, laxSlice_tri_isIso f⟩
  · rintro ⟨hfLeft, hfTri⟩
    have hfgLeft : f.left ≫ inv f.left = 𝟙 Z₁.left := IsIso.hom_inv_id f.left
    have hgfLeft : inv f.left ≫ f.left = 𝟙 Z₂.left := IsIso.inv_hom_id f.left
    let g : Z₂ ⟶ Z₁ :=
      { left := inv f.left
        tri := (inv f.left ◁ inv f.tri) ≫
          (α_ (inv f.left) f.left Z₂.hom).inv ≫
          eqToHom (by rw [hgfLeft, Bicategory.Strict.id_comp]) }
    refine ⟨⟨g, ?_, ?_⟩⟩
    · have hleftEq : (f ≫ g).left = 𝟙 Z₁.left := hfgLeft
      refine Bicategory.LaxSlice.Hom.ext hleftEq ?_
      have hw := strict_double_whiskerLeft_of_comp_eq_id hfgLeft (inv f.tri)
      have hwhisk :
          f.left ◁ g.tri =
            (f.left ◁ (inv f.left ◁ inv f.tri)) ≫ eqToHom (by
              rw [← Bicategory.Strict.assoc, ← Bicategory.Strict.assoc]
              have hleft' : (f.left ≫ inv f.left) ≫ f.left = f.left := by
                rw [hfgLeft, Bicategory.Strict.id_comp]
              exact congrArg (· ≫ Z₂.hom) hleft') := by
        simp [g, Bicategory.whiskerLeft_comp, Bicategory.Strict.associator_eqToIso,
          eqToIso.inv, Bicategory.whiskerLeft_eqToHom]
      have hidTri : (𝟙 Z₁ : Z₁ ⟶ Z₁).tri = eqToHom (Bicategory.Strict.id_comp Z₁.hom) := by
        simp [Bicategory.LaxSlice.id_tri, Bicategory.Strict.leftUnitor_eqToIso]
      have htri :
          (f ≫ g).tri = eqToHom (by rw [show (f ≫ g).left = 𝟙 Z₁.left from hleftEq]) ≫
            eqToHom (Bicategory.Strict.id_comp Z₁.hom) := by
        simp only [Bicategory.LaxSlice.comp_tri, Bicategory.Strict.associator_eqToIso, eqToIso.hom]
        rw [hwhisk, hw]
        simp [Category.assoc, eqToHom_trans]
      rw [htri, hidTri]
    · have hleftEq : (g ≫ f).left = 𝟙 Z₂.left := hgfLeft
      refine Bicategory.LaxSlice.Hom.ext hleftEq ?_
      have hidTri : (𝟙 Z₂ : Z₂ ⟶ Z₂).tri = eqToHom (Bicategory.Strict.id_comp Z₂.hom) := by
        simp [Bicategory.LaxSlice.id_tri, Bicategory.Strict.leftUnitor_eqToIso]
      have htri :
          (g ≫ f).tri = eqToHom (by rw [show (g ≫ f).left = 𝟙 Z₂.left from hleftEq]) ≫
            eqToHom (Bicategory.Strict.id_comp Z₂.hom) := by
        have htriRaw :
            (g ≫ f).tri =
              (α_ (inv f.left) f.left Z₂.hom).hom ≫ (inv f.left ◁ f.tri) ≫ g.tri := rfl
        have hcomp :
            (inv f.left ◁ f.tri) ≫ (inv f.left ◁ inv f.tri) =
              𝟙 (inv f.left ≫ f.left ≫ Z₂.hom) := by
          rw [← Bicategory.whiskerLeft_comp, IsIso.hom_inv_id, Bicategory.whiskerLeft_id]
        have hstep :
            (inv f.left ◁ f.tri) ≫ g.tri =
              (α_ (inv f.left) f.left Z₂.hom).inv ≫
                eqToHom (by rw [hgfLeft, Bicategory.Strict.id_comp]) := by
          calc
            (inv f.left ◁ f.tri) ≫ g.tri
              = ((inv f.left ◁ f.tri) ≫ (inv f.left ◁ inv f.tri)) ≫
                  (α_ (inv f.left) f.left Z₂.hom).inv ≫
                    eqToHom (by rw [hgfLeft, Bicategory.Strict.id_comp]) := by
                  simp only [g, Category.assoc]
            _ = (α_ (inv f.left) f.left Z₂.hom).inv ≫
                  eqToHom (by rw [hgfLeft, Bicategory.Strict.id_comp]) := by
                  rw [hcomp, Category.id_comp]
        rw [htriRaw, hstep, Iso.hom_inv_id_assoc]
        simp
      rw [htri, hidTri]

/-- Exact characterization of `1`-isomorphisms in `PseudoSlice K X`: a `1`-morphism `f : Z₁ ⟶ Z₂`
is an isomorphism if and only if `f.left` is an isomorphism in `K`. -/
theorem pseudoSlice_isIso_iff {Z₁ Z₂ : Bicategory.PseudoSlice K X} (f : Z₁ ⟶ Z₂) :
    IsIso f ↔ IsIso f.left := by
  constructor
  · intro hf
    exact Functor.map_isIso (pseudoSliceForget K X) f
  · intro hfLeft
    let J := pseudoSliceToLaxSlice K X
    have hTriF : IsIso (J.map f).tri := by
      change IsIso f.tri.hom
      infer_instance
    have : IsIso (J.map f) := (laxSlice_isIso_iff (J.map f)).2 ⟨hfLeft, hTriF⟩
    let gLax : J.obj Z₂ ⟶ J.obj Z₁ := inv (J.map f)
    have hTriG : IsIso gLax.tri := ((laxSlice_isIso_iff gLax).1 inferInstance).2
    let g : Z₂ ⟶ Z₁ := ⟨gLax.left, @asIso _ _ _ _ gLax.tri hTriG⟩
    have hgMap : J.map g = gLax := rfl
    have hfg : f ≫ g = 𝟙 Z₁ := J.map_injective (by
      rw [Functor.map_comp, hgMap, IsIso.hom_inv_id, Functor.map_id])
    have hgf : g ≫ f = 𝟙 Z₂ := J.map_injective (by
      rw [Functor.map_comp, hgMap, IsIso.inv_hom_id, Functor.map_id])
    exact ⟨⟨g, hfg, hgf⟩⟩

/-- The forgetful functor `pseudoSliceForget K X` reflects `1`-isomorphisms. -/
instance pseudoSlice_forget_reflects_isomorphisms :
    (pseudoSliceForget K X).ReflectsIsomorphisms where
  reflects f hf := (pseudoSlice_isIso_iff f).2 hf

/-- `1`-isomorphisms in `PseudoSlice K X` are reflected and preserved by `pseudoSliceToLaxSlice`. -/
theorem pseudoSliceToLaxSlice_map_isIso_iff {Z₁ Z₂ : Bicategory.PseudoSlice K X}
    (f : Z₁ ⟶ Z₂) :
    IsIso ((pseudoSliceToLaxSlice K X).map f) ↔ IsIso f := by
  rw [laxSlice_isIso_iff, pseudoSlice_isIso_iff]
  have htri : IsIso ((pseudoSliceToLaxSlice K X).map f).tri := by
    change IsIso f.tri.hom
    infer_instance
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, htri⟩⟩

/-- Every `2`-morphism `η : f₁ ⟶ f₂` in `LaxSlice K X` is an isomorphism in `Z₁ ⟶ Z₂` if and
only if `η.left : f₁.left ⟶ f₂.left` is an isomorphism in `K`. -/
theorem laxSlice_twoHom_isIso_iff {Z₁ Z₂ : Bicategory.LaxSlice K X} {f₁ f₂ : Z₁ ⟶ Z₂}
    (η : f₁ ⟶ f₂) : IsIso η ↔ IsIso η.left := by
  constructor
  · intro h
    exact Functor.map_isIso (laxSliceHomForget Z₁ Z₂) η
  · intro h
    let e : f₁.left ≅ f₂.left := asIso η.left
    let ηIso : f₁ ≅ f₂ := Bicategory.LaxSlice.isoMk e (by simp [e])
    have hη : η = ηIso.hom := Bicategory.LaxSlice.TwoHom.ext (by simp [ηIso, e])
    rw [hη]
    infer_instance

/-- Every `2`-morphism `η : f₁ ⟶ f₂` in `PseudoSlice K X` is an isomorphism in `Z₁ ⟶ Z₂` if and
only if `η.left : f₁.left ⟶ f₂.left` is an isomorphism in `K`. -/
theorem pseudoSlice_twoHom_isIso_iff {Z₁ Z₂ : Bicategory.PseudoSlice K X} {f₁ f₂ : Z₁ ⟶ Z₂}
    (η : f₁ ⟶ f₂) : IsIso η ↔ IsIso η.left := by
  constructor
  · intro h
    exact Functor.map_isIso (pseudoSliceHomForget Z₁ Z₂) η
  · intro h
    let e : f₁.left ≅ f₂.left := asIso η.left
    let ηIso : f₁ ≅ f₂ := Bicategory.PseudoSlice.isoMk e (by simp [e])
    have hη : η = ηIso.hom := Bicategory.PseudoSlice.TwoHom.ext (by simp [ηIso, e])
    rw [hη]
    infer_instance

/-- The hom-category forgetful functor `laxSliceHomForget Z₁ Z₂` reflects `2`-isomorphisms. -/
instance laxSliceHomForget_reflects_isomorphisms (Z₁ Z₂ : Bicategory.LaxSlice K X) :
    (laxSliceHomForget Z₁ Z₂).ReflectsIsomorphisms where
  reflects η h := (laxSlice_twoHom_isIso_iff η).2 h

/-- The hom-category forgetful functor `pseudoSliceHomForget Z₁ Z₂` reflects `2`-isomorphisms. -/
instance pseudoSliceHomForget_reflects_isomorphisms (Z₁ Z₂ : Bicategory.PseudoSlice K X) :
    (pseudoSliceHomForget Z₁ Z₂).ReflectsIsomorphisms where
  reflects η h := (pseudoSlice_twoHom_isIso_iff η).2 h

end IsoCharacterization

/-! ### 3. Reflection of Two-out-of-Six, Homotopicality, and Retract Stability -/

section Reflection

variable {K : Type u} [Bicategory.{w, v} K] [Bicategory.Strict K] {X : K}

/-- Local lifting of a composable triple in `K` to `LaxSlice K X` given any target slice
projection `p₄ : X₄ ⟶ X`, using identity triangle `2`-cells `𝟙`. -/
theorem laxSlice_lift_triple {X₁ X₂ X₃ X₄ : K} (u : X₁ ⟶ X₂) (v : X₂ ⟶ X₃) (w : X₃ ⟶ X₄)
    (p₄ : X₄ ⟶ X) :
    ∃ (Z₁ Z₂ Z₃ Z₄ : Bicategory.LaxSlice K X) (u' : Z₁ ⟶ Z₂) (v' : Z₂ ⟶ Z₃) (w' : Z₃ ⟶ Z₄)
      (h₁ : Z₁.left = X₁) (h₂ : Z₂.left = X₂) (h₃ : Z₃.left = X₃) (h₄ : Z₄.left = X₄),
      u'.left = eqToHom h₁ ≫ u ≫ eqToHom h₂.symm ∧
      v'.left = eqToHom h₂ ≫ v ≫ eqToHom h₃.symm ∧
      w'.left = eqToHom h₃ ≫ w ≫ eqToHom h₄.symm := by
  let Z₄ : Bicategory.LaxSlice K X := ⟨X₄, p₄⟩
  let Z₃ : Bicategory.LaxSlice K X := ⟨X₃, w ≫ p₄⟩
  let Z₂ : Bicategory.LaxSlice K X := ⟨X₂, v ≫ w ≫ p₄⟩
  let Z₁ : Bicategory.LaxSlice K X := ⟨X₁, u ≫ v ≫ w ≫ p₄⟩
  let w' : Z₃ ⟶ Z₄ := ⟨w, 𝟙 (w ≫ p₄)⟩
  let v' : Z₂ ⟶ Z₃ := ⟨v, 𝟙 (v ≫ w ≫ p₄)⟩
  let u' : Z₁ ⟶ Z₂ := ⟨u, 𝟙 (u ≫ v ≫ w ≫ p₄)⟩
  exact ⟨Z₁, Z₂, Z₃, Z₄, u', v', w', rfl, rfl, rfl, rfl, by simp [u'], by simp [v'], by simp [w']⟩

/-- Local lifting of a composable triple in `K` to `PseudoSlice K X` given any target slice
projection `p₄ : X₄ ⟶ X`, using identity triangle `2`-isomorphisms `Iso.refl`. -/
theorem pseudoSlice_lift_triple {X₁ X₂ X₃ X₄ : K} (u : X₁ ⟶ X₂) (v : X₂ ⟶ X₃) (w : X₃ ⟶ X₄)
    (p₄ : X₄ ⟶ X) :
    ∃ (Z₁ Z₂ Z₃ Z₄ : Bicategory.PseudoSlice K X) (u' : Z₁ ⟶ Z₂) (v' : Z₂ ⟶ Z₃) (w' : Z₃ ⟶ Z₄)
      (h₁ : Z₁.left = X₁) (h₂ : Z₂.left = X₂) (h₃ : Z₃.left = X₃) (h₄ : Z₄.left = X₄),
      u'.left = eqToHom h₁ ≫ u ≫ eqToHom h₂.symm ∧
      v'.left = eqToHom h₂ ≫ v ≫ eqToHom h₃.symm ∧
      w'.left = eqToHom h₃ ≫ w ≫ eqToHom h₄.symm := by
  let Z₄ : Bicategory.PseudoSlice K X := ⟨X₄, p₄⟩
  let Z₃ : Bicategory.PseudoSlice K X := ⟨X₃, w ≫ p₄⟩
  let Z₂ : Bicategory.PseudoSlice K X := ⟨X₂, v ≫ w ≫ p₄⟩
  let Z₁ : Bicategory.PseudoSlice K X := ⟨X₁, u ≫ v ≫ w ≫ p₄⟩
  let w' : Z₃ ⟶ Z₄ := ⟨w, Iso.refl (w ≫ p₄)⟩
  let v' : Z₂ ⟶ Z₃ := ⟨v, Iso.refl (v ≫ w ≫ p₄)⟩
  let u' : Z₁ ⟶ Z₂ := ⟨u, Iso.refl (u ≫ v ≫ w ≫ p₄)⟩
  exact ⟨Z₁, Z₂, Z₃, Z₄, u', v', w', rfl, rfl, rfl, rfl, by simp [u'], by simp [v'], by simp [w']⟩

/-- **Lax-slice reflection of two-out-of-six**: whenever every object of `K` admits a `1`-morphism
into `X`, a morphism property `W : MorphismProperty K` satisfies `HasTwoOutOfSix` if and only if
its pullback along `laxSliceForget K X` satisfies `HasTwoOutOfSix`. -/
theorem laxSlice_forget_reflects_hasTwoOutOfSix (W : MorphismProperty K)
    (hNon : ∀ A : K, Nonempty (A ⟶ X)) :
    (W.inverseImage (laxSliceForget K X)).HasTwoOutOfSix ↔ W.HasTwoOutOfSix := by
  refine ⟨fun hW ↦ ⟨fun {X₁ X₂ X₃ X₄} u v w huv hvw ↦ ?_⟩, fun hW ↦ inferInstance⟩
  obtain ⟨p₄⟩ := hNon X₄
  let Z₄ : Bicategory.LaxSlice K X := ⟨X₄, p₄⟩
  let Z₃ : Bicategory.LaxSlice K X := ⟨X₃, w ≫ p₄⟩
  let Z₂ : Bicategory.LaxSlice K X := ⟨X₂, v ≫ w ≫ p₄⟩
  let Z₁ : Bicategory.LaxSlice K X := ⟨X₁, u ≫ v ≫ w ≫ p₄⟩
  let w' : Z₃ ⟶ Z₄ := ⟨w, 𝟙 (w ≫ p₄)⟩
  let v' : Z₂ ⟶ Z₃ := ⟨v, 𝟙 (v ≫ w ≫ p₄)⟩
  let u' : Z₁ ⟶ Z₂ := ⟨u, 𝟙 (u ≫ v ≫ w ≫ p₄)⟩
  have huv' : (W.inverseImage (laxSliceForget K X)) (u' ≫ v') := huv
  have hvw' : (W.inverseImage (laxSliceForget K X)) (v' ≫ w') := hvw
  exact @MorphismProperty.HasTwoOutOfSix.twoOutOfSix _ _
    (W.inverseImage (laxSliceForget K X)) hW _ _ _ _ u' v' w' huv' hvw'

/-- Pseudo-slice reflection of `HasTwoOutOfSix` along `pseudoSliceForget K X`. -/
theorem pseudoSlice_forget_reflects_hasTwoOutOfSix (W : MorphismProperty K)
    (hNon : ∀ A : K, Nonempty (A ⟶ X)) :
    (W.inverseImage (pseudoSliceForget K X)).HasTwoOutOfSix ↔ W.HasTwoOutOfSix := by
  refine ⟨fun hW ↦ ⟨fun {X₁ X₂ X₃ X₄} u v w huv hvw ↦ ?_⟩, fun hW ↦ inferInstance⟩
  obtain ⟨p₄⟩ := hNon X₄
  let Z₄ : Bicategory.PseudoSlice K X := ⟨X₄, p₄⟩
  let Z₃ : Bicategory.PseudoSlice K X := ⟨X₃, w ≫ p₄⟩
  let Z₂ : Bicategory.PseudoSlice K X := ⟨X₂, v ≫ w ≫ p₄⟩
  let Z₁ : Bicategory.PseudoSlice K X := ⟨X₁, u ≫ v ≫ w ≫ p₄⟩
  let w' : Z₃ ⟶ Z₄ := ⟨w, Iso.refl (w ≫ p₄)⟩
  let v' : Z₂ ⟶ Z₃ := ⟨v, Iso.refl (v ≫ w ≫ p₄)⟩
  let u' : Z₁ ⟶ Z₂ := ⟨u, Iso.refl (u ≫ v ≫ w ≫ p₄)⟩
  have huv' : (W.inverseImage (pseudoSliceForget K X)) (u' ≫ v') := huv
  have hvw' : (W.inverseImage (pseudoSliceForget K X)) (v' ≫ w') := hvw
  exact @MorphismProperty.HasTwoOutOfSix.twoOutOfSix _ _
    (W.inverseImage (pseudoSliceForget K X)) hW _ _ _ _ u' v' w' huv' hvw'

/-- Unique-morphism (terminal-object) specialization of
`laxSlice_forget_reflects_hasTwoOutOfSix`. -/
theorem laxSlice_forget_reflects_hasTwoOutOfSix_of_unique (W : MorphismProperty K)
    (hX : ∀ A : K, Unique (A ⟶ X)) :
    (W.inverseImage (laxSliceForget K X)).HasTwoOutOfSix ↔ W.HasTwoOutOfSix :=
  laxSlice_forget_reflects_hasTwoOutOfSix W (fun A ↦ ⟨(hX A).default⟩)

/-- Reflection of DHKS homotopicality (`MorphismProperty.IsHomotopical`) along `laxSliceForget K X`
when every object of `K` maps into `X`. -/
theorem laxSlice_forget_reflects_isHomotopical (W : MorphismProperty K)
    (hNon : ∀ A : K, Nonempty (A ⟶ X)) :
    (W.inverseImage (laxSliceForget K X)).IsHomotopical ↔ W.IsHomotopical := by
  rw [MorphismProperty.isHomotopical_iff, MorphismProperty.isHomotopical_iff,
    laxSlice_forget_reflects_hasTwoOutOfSix W hNon]
  refine ⟨fun ⟨hid, h26⟩ ↦ ⟨⟨fun A ↦ ?_⟩, h26⟩, fun ⟨hid, h26⟩ ↦ ⟨inferInstance, h26⟩⟩
  obtain ⟨p⟩ := hNon A
  exact hid.id_mem (⟨A, p⟩ : Bicategory.LaxSlice K X)

/-- Reflection of retract stability (`MorphismProperty.IsStableUnderRetracts`) along
`laxSliceForget K X` when every object of `K` maps into `X`. -/
theorem laxSlice_forget_reflects_isStableUnderRetracts (W : MorphismProperty K)
    (hNon : ∀ A : K, Nonempty (A ⟶ X)) :
    (W.inverseImage (laxSliceForget K X)).IsStableUnderRetracts ↔ W.IsStableUnderRetracts := by
  refine ⟨fun hW ↦ ⟨fun {A B C D} f g h hr ↦ ?_⟩, fun hW ↦ inferInstance⟩
  obtain ⟨pB⟩ := hNon B
  let ZB : Bicategory.LaxSlice K X := ⟨B, pB⟩
  let ZA : Bicategory.LaxSlice K X := ⟨A, f ≫ pB⟩
  let ZD : Bicategory.LaxSlice K X := ⟨D, h.r.right ≫ pB⟩
  let ZC : Bicategory.LaxSlice K X := ⟨C, g ≫ h.r.right ≫ pB⟩
  let f' : ZA ⟶ ZB := ⟨f, 𝟙 (f ≫ pB)⟩
  let g' : ZC ⟶ ZD := ⟨g, 𝟙 (g ≫ h.r.right ≫ pB)⟩
  have hrR : h.i.right ≫ h.r.right = 𝟙 B := congrArg Arrow.Hom.right h.retract
  have hrL : h.i.left ≫ h.r.left = 𝟙 A := congrArg Arrow.Hom.left h.retract
  have hwi : h.i.left ≫ g = f ≫ h.i.right := h.i.w
  have hwr : h.r.left ≫ f = g ≫ h.r.right := h.r.w
  have hcomp_i : (h.i.left ≫ g) ≫ h.r.right ≫ pB = f ≫ pB := by
    calc
      (h.i.left ≫ g) ≫ h.r.right ≫ pB
        = (f ≫ h.i.right) ≫ h.r.right ≫ pB := by rw [hwi]
      _ = f ≫ (h.i.right ≫ h.r.right) ≫ pB := by
          rw [Bicategory.Strict.assoc, Bicategory.Strict.assoc]
      _ = f ≫ 𝟙 B ≫ pB := by rw [hrR]
      _ = f ≫ pB := by rw [Bicategory.Strict.id_comp]
  have hcomp_r : (h.r.left ≫ f) ≫ pB = g ≫ h.r.right ≫ pB := by
    rw [hwr, Bicategory.Strict.assoc]
  let iL : ZA ⟶ ZC :=
    ⟨h.i.left, eqToHom (by rw [← Bicategory.Strict.assoc, hcomp_i])⟩
  let iR : ZB ⟶ ZD :=
    ⟨h.i.right, eqToHom (by rw [← Bicategory.Strict.assoc, hrR, Bicategory.Strict.id_comp])⟩
  let rL : ZC ⟶ ZA :=
    ⟨h.r.left, eqToHom (by rw [← Bicategory.Strict.assoc, hcomp_r])⟩
  let rR : ZD ⟶ ZB := ⟨h.r.right, 𝟙 (h.r.right ≫ pB)⟩
  have hiEq : iL ≫ g' = f' ≫ iR := by
    apply Bicategory.LaxSlice.Hom.ext hwi
    simp only [ZA, ZB, ZC, ZD, f', g', iL, iR, Bicategory.LaxSlice.comp_tri,
      Bicategory.Strict.associator_eqToIso, eqToIso.hom, Bicategory.whiskerLeft_id,
      Bicategory.whiskerLeft_eqToHom, Category.comp_id, Category.id_comp, eqToHom_trans]
  have hrEq : rL ≫ f' = g' ≫ rR := by
    apply Bicategory.LaxSlice.Hom.ext hwr
    simp only [ZA, ZB, ZC, ZD, f', g', rL, rR, Bicategory.LaxSlice.comp_tri,
      Bicategory.Strict.associator_eqToIso, eqToIso.hom, Bicategory.whiskerLeft_id,
      Category.comp_id, Category.id_comp, eqToHom_trans]
  let iHom : Arrow.mk f' ⟶ Arrow.mk g' :=
    CommaMorphism.mk iL iR hiEq
  let rHom : Arrow.mk g' ⟶ Arrow.mk f' :=
    CommaMorphism.mk rL rR hrEq
  have hretrL : iL ≫ rL = 𝟙 ZA := by
    apply Bicategory.LaxSlice.Hom.ext hrL
    simp only [ZA, ZC, iL, rL, Bicategory.LaxSlice.comp_tri, Bicategory.LaxSlice.id_tri,
      Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom,
      Bicategory.whiskerLeft_eqToHom, eqToHom_trans]
  have hretrR : iR ≫ rR = 𝟙 ZB := by
    apply Bicategory.LaxSlice.Hom.ext hrR
    simp only [ZB, ZD, iR, rR, Bicategory.LaxSlice.comp_tri, Bicategory.LaxSlice.id_tri,
      Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom,
      Bicategory.whiskerLeft_id, Category.id_comp, eqToHom_trans]
  let retr : RetractArrow f' g' :=
    { i := iHom
      r := rHom
      retract := CommaMorphism.ext hretrL hretrR }
  exact @MorphismProperty.of_retract _ _ (W.inverseImage (laxSliceForget K X)) hW _ _ _ _ f' g'
    retr hr

/-- Closure of `LaxSlice K X` `1`-morphisms with `W`-underlying `1`-cells and invertible
`2`-cell triangles under identities and composition, whenever `W` is homotopical (`HasTwoOutOfSix`
and `ContainsIdentities`). -/
theorem laxSlice_invertibleTri_containsIdentities_and_comp (W : MorphismProperty K)
    [W.IsHomotopical] :
    let Wtri : MorphismProperty (Bicategory.LaxSlice K X) :=
      fun _ _ f ↦ W f.left ∧ IsIso f.tri
    Wtri.ContainsIdentities ∧ Wtri.IsStableUnderComposition := by
  intro Wtri
  refine ⟨⟨fun Z ↦ ⟨MorphismProperty.id_mem W Z.left, ?_⟩⟩, ⟨fun {Z₁ Z₂ Z₃} f g hf hg ↦ ?_⟩⟩
  · change IsIso (λ_ Z.hom).hom
    infer_instance
  · have : W.HasTwoOutOfThreeProperty :=
      MorphismProperty.HasTwoOutOfSix.hasTwoOutOfThree (W := W)
    refine ⟨MorphismProperty.comp_mem W f.left g.left hf.1 hg.1, ?_⟩
    have : IsIso f.tri := hf.2
    have : IsIso g.tri := hg.2
    change IsIso ((α_ f.left g.left Z₃.hom).hom ≫ (f.left ◁ g.tri) ≫ f.tri)
    infer_instance

end Reflection

/-! ### 4. Retract Closure of Saturated Classes and Strict Separation in `Cat` -/

section SaturationAndSeparation

/-- Retract closure acts idempotently on saturated morphism properties: `W.retracts = W` whenever
`W` is saturated with respect to some functor `L`. -/
theorem retracts_eq_self_of_isSaturated {C : Type u} [Category.{v} C]
    {H : Type u'} [Category.{v'} H] {W : MorphismProperty C} {L : C ⥤ H}
    (hW : W.IsSaturated L) :
    W.retracts = W := by
  have hRet : W.IsStableUnderRetracts := hW.isStableUnderRetracts
  exact le_antisymm ((MorphismProperty.isStableUnderRetracts_iff_retracts_le W).1 hRet)
    (MorphismProperty.le_retracts W)

/-- Concrete separation in `LaxSlice Cat.{0, 0} walkingArrow`: `CatLaxSliceWitness.morF` lies in
`(isomorphisms Cat).inverseImage (laxSliceForget ...)` because its underlying functor `swapBool`
is an isomorphism, yet `morF` is not an isomorphism in `LaxSlice` because `morF.tri` fails to be
invertible, while `morW` fails to be an isomorphism despite having invertible `morW.tri`. -/
theorem laxSlice_oneIso_strict_separation :
    ((MorphismProperty.isomorphisms Cat.{0, 0}).inverseImage
      (laxSliceForget Cat.{0, 0} Bicategory.CatLaxSliceWitness.walkingArrow))
        Bicategory.CatLaxSliceWitness.morF ∧
      ¬ IsIso Bicategory.CatLaxSliceWitness.morF ∧
      IsIso Bicategory.CatLaxSliceWitness.morW.tri ∧
      ¬ IsIso Bicategory.CatLaxSliceWitness.morW := by
  refine ⟨?_, ?_, inferInstance, ?_⟩
  · change IsIso Bicategory.CatLaxSliceWitness.swapBool
    have hSwapInv :
        Bicategory.CatLaxSliceWitness.swapBool ≫ Bicategory.CatLaxSliceWitness.swapBool =
          𝟙 Bicategory.CatLaxSliceWitness.discreteBool := by
      apply Cat.Hom.ext
      refine Functor.ext (fun b ↦ ?_) (fun _ _ _ ↦ ?_)
      · rcases b with ⟨_ | _⟩ <;> rfl
      · exact (Discrete.instSubsingletonDiscreteHom _ _).allEq _ _
    exact ⟨⟨Bicategory.CatLaxSliceWitness.swapBool, hSwapInv, hSwapInv⟩⟩
  · intro h
    exact Bicategory.CatLaxSliceWitness.not_isIso_morF_tri ((laxSlice_isIso_iff _).1 h).2
  · intro h
    have hLeftIso : IsIso Bicategory.CatLaxSliceWitness.morW.left :=
      ((laxSlice_isIso_iff _).1 h).1
    let g := inv Bicategory.CatLaxSliceWitness.morW.left
    have hinv :
        g ≫ Bicategory.CatLaxSliceWitness.morW.left =
          𝟙 Bicategory.CatLaxSliceWitness.discreteBool := IsIso.inv_hom_id _
    have hobj := congrArg (fun φ : Bicategory.CatLaxSliceWitness.discreteBool ⟶
      Bicategory.CatLaxSliceWitness.discreteBool ↦ φ.toFunctor.obj (Discrete.mk true)) hinv
    have hfalse : (Bicategory.CatLaxSliceWitness.morW.left).toFunctor.obj
        (g.toFunctor.obj (Discrete.mk true)) = Discrete.mk true := hobj
    have hpt : (Bicategory.CatLaxSliceWitness.morW.left).toFunctor.obj
        (g.toFunctor.obj (Discrete.mk true)) = Discrete.mk false := rfl
    have hneq : Discrete.mk false = Discrete.mk true := hpt.symm.trans hfalse
    exact absurd (congrArg Discrete.as hneq) (by decide)

end SaturationAndSeparation

end PaperLib.CategoryTheory.Localization

end
