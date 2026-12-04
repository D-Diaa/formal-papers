/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Triangulated.GorensteinShift
public import TauCeti.CategoryTheory.Shift.Prod

/-!
# Categorical Gorenstein Shifts on Product Categories

This module defines the coordinatewise internal-Hom bifunctor
`PaperLib.CategoryTheory.prodHomBifunctor` on a product category `C × D` and characterizes
categorical Gorenstein and relative Gorenstein shifts with respect to the componentwise `A`-shift
from `TauCeti.CategoryTheory.Shift.Prod`. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.prodHomBifunctor`: componentwise internal-Hom bifunctor on `C × D`,
  equipped with unfolding lemma `PaperLib.CategoryTheory.prodHomBifunctor_def` and
  `@[simp, grind =]` evaluation lemmas `PaperLib.CategoryTheory.prodHomBifunctor_obj_obj`,
  `PaperLib.CategoryTheory.prodHomBifunctor_obj_map`, and
  `PaperLib.CategoryTheory.prodHomBifunctor_map_app`.

## Main results

- `PaperLib.CategoryTheory.isRelativelyGorensteinOfShift_prodHomBifunctor_iff`,
  `PaperLib.CategoryTheory.isGorensteinOfShift_prodHomBifunctor_iff`: shift-indexed Gorenstein
  equivalences on `C × D` under `prodHomBifunctor`.
- `PaperLib.CategoryTheory.isRelativelyGorenstein_prodHomBifunctor_iff`,
  `PaperLib.CategoryTheory.isGorenstein_prodHomBifunctor_iff`: common-shift existential
  characterizations of Gorenstein and relative Gorenstein properties on `C × D`.
- `PaperLib.CategoryTheory.IsRelativelyGorenstein.of_prodHomBifunctor`,
  `PaperLib.CategoryTheory.IsGorenstein.of_prodHomBifunctor`: coordinate descent of Gorenstein
  and relative Gorenstein properties from `C × D` to `C` and `D`.

## References

- Lars Winther Christensen, *Gorenstein Dimensions*, Lecture Notes in Math. **1747**, Springer
  (2000), doi:10.1007/bfb0103980.
- Apostolos Beligiannis and Idun Reiten, *Homological and homotopical aspects of torsion theories*,
  Mem. Amer. Math. Soc. **188** (2007), no. 883, doi:10.1090/memo/0883.
- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press (1994),
  doi:10.1017/cbo9781139644136.
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory

section ProdHomBifunctor

variable {C D : Type*} [Category* C] [Category* D]

/-- Componentwise internal-Hom bifunctor on the product category `C × D` constructed from
internal-Hom bifunctors `homC : Cᵒᵖ ⥤ C ⥤ C` and `homD : Dᵒᵖ ⥤ D ⥤ D`. -/
@[expose]
def prodHomBifunctor (homC : Cᵒᵖ ⥤ C ⥤ C) (homD : Dᵒᵖ ⥤ D ⥤ D) :
    (C × D)ᵒᵖ ⥤ (C × D) ⥤ C × D where
  obj R :=
    { obj S := ((homC.obj (Opposite.op R.unop.1)).obj S.1,
        (homD.obj (Opposite.op R.unop.2)).obj S.2)
      map g := ((homC.obj (Opposite.op R.unop.1)).map g.1,
        (homD.obj (Opposite.op R.unop.2)).map g.2)
      map_id S := by ext <;> simp
      map_comp f g := by ext <;> simp }
  map f :=
    { app S := ((homC.map (Quiver.Hom.op f.unop.1)).app S.1,
        (homD.map (Quiver.Hom.op f.unop.2)).app S.2)
      naturality _ _ g := by
        ext
        · exact (homC.map (Quiver.Hom.op f.unop.1)).naturality g.1
        · exact (homD.map (Quiver.Hom.op f.unop.2)).naturality g.2 }
  map_id R := by ext S <;> simp
  map_comp f g := by ext S <;> simp

/-- Definitional unfolding of `prodHomBifunctor homC homD`. -/
lemma prodHomBifunctor_def (homC : Cᵒᵖ ⥤ C ⥤ C) (homD : Dᵒᵖ ⥤ D ⥤ D) :
    prodHomBifunctor homC homD =
      { obj R :=
          { obj S := ((homC.obj (Opposite.op R.unop.1)).obj S.1,
              (homD.obj (Opposite.op R.unop.2)).obj S.2)
            map g := ((homC.obj (Opposite.op R.unop.1)).map g.1,
              (homD.obj (Opposite.op R.unop.2)).map g.2)
            map_id S := by ext <;> simp
            map_comp f g := by ext <;> simp }
        map f :=
          { app S := ((homC.map (Quiver.Hom.op f.unop.1)).app S.1,
              (homD.map (Quiver.Hom.op f.unop.2)).app S.2)
            naturality _ _ g := by
              ext
              · exact (homC.map (Quiver.Hom.op f.unop.1)).naturality g.1
              · exact (homD.map (Quiver.Hom.op f.unop.2)).naturality g.2 }
        map_id R := by ext S <;> simp
        map_comp f g := by ext S <;> simp } :=
  rfl

/-- Object evaluation of `prodHomBifunctor homC homD` acts coordinatewise. -/
@[simp, grind =]
lemma prodHomBifunctor_obj_obj (homC : Cᵒᵖ ⥤ C ⥤ C) (homD : Dᵒᵖ ⥤ D ⥤ D)
    (R : (C × D)ᵒᵖ) (S : C × D) :
    ((prodHomBifunctor homC homD).obj R).obj S =
      ((homC.obj (Opposite.op R.unop.1)).obj S.1, (homD.obj (Opposite.op R.unop.2)).obj S.2) :=
  rfl

/-- Covariant morphism evaluation of `prodHomBifunctor homC homD` acts coordinatewise. -/
@[simp, grind =]
lemma prodHomBifunctor_obj_map (homC : Cᵒᵖ ⥤ C ⥤ C) (homD : Dᵒᵖ ⥤ D ⥤ D)
    (R : (C × D)ᵒᵖ) {S₁ S₂ : C × D} (g : S₁ ⟶ S₂) :
    ((prodHomBifunctor homC homD).obj R).map g =
      ((homC.obj (Opposite.op R.unop.1)).map g.1, (homD.obj (Opposite.op R.unop.2)).map g.2) :=
  rfl

/-- Contravariant morphism evaluation of `prodHomBifunctor homC homD` acts coordinatewise. -/
@[simp, grind =]
lemma prodHomBifunctor_map_app (homC : Cᵒᵖ ⥤ C ⥤ C) (homD : Dᵒᵖ ⥤ D ⥤ D)
    {R₁ R₂ : (C × D)ᵒᵖ} (f : R₁ ⟶ R₂) (S : C × D) :
    ((prodHomBifunctor homC homD).map f).app S =
      ((homC.map (Quiver.Hom.op f.unop.1)).app S.1,
        (homD.map (Quiver.Hom.op f.unop.2)).app S.2) :=
  rfl

end ProdHomBifunctor

section ProdShift

variable {C D : Type*} [Category* C] [Category* D] {A : Type*} [AddMonoid A]
  [HasShift C A] [HasShift D A]

/-- On a product category `C × D` equipped with the componentwise `A`-shift, `S` is relatively
Gorenstein over `R` of shift `a : A` under `prodHomBifunctor homC homD` if and only if both
coordinates are relatively Gorenstein of shift `a`. -/
lemma isRelativelyGorensteinOfShift_prodHomBifunctor_iff
    (homC : Cᵒᵖ ⥤ C ⥤ C) (homD : Dᵒᵖ ⥤ D ⥤ D) (S R : C × D) (a : A) :
    IsRelativelyGorensteinOfShift (prodHomBifunctor homC homD) S R a ↔
      IsRelativelyGorensteinOfShift homC S.1 R.1 a ∧
        IsRelativelyGorensteinOfShift homD S.2 R.2 a :=
  ⟨fun ⟨e⟩ ↦ ⟨⟨(CategoryTheory.Prod.fst C D).mapIso e⟩,
    ⟨(CategoryTheory.Prod.snd C D).mapIso e⟩⟩,
    fun ⟨⟨e₁⟩, ⟨e₂⟩⟩ ↦ ⟨Iso.prod e₁ e₂⟩⟩

/-- On a product category `C × D` equipped with the componentwise `A`-shift, `S` is Gorenstein
relative to `k` of shift `a : A` under `prodHomBifunctor homC homD` if and only if both coordinates
are Gorenstein of shift `a`. -/
lemma isGorensteinOfShift_prodHomBifunctor_iff
    (homC : Cᵒᵖ ⥤ C ⥤ C) (homD : Dᵒᵖ ⥤ D ⥤ D) (S k : C × D) (a : A) :
    IsGorensteinOfShift (prodHomBifunctor homC homD) S k a ↔
      IsGorensteinOfShift homC S.1 k.1 a ∧ IsGorensteinOfShift homD S.2 k.2 a :=
  isRelativelyGorensteinOfShift_prodHomBifunctor_iff homC homD S k a

/-- On a product category `C × D` equipped with the componentwise `A`-shift, `S` is relatively
Gorenstein over `R` under `prodHomBifunctor homC homD` if and only if there exists a common shift
`a : A` such that both coordinates are relatively Gorenstein of shift `a`. -/
lemma isRelativelyGorenstein_prodHomBifunctor_iff
    (homC : Cᵒᵖ ⥤ C ⥤ C) (homD : Dᵒᵖ ⥤ D ⥤ D) (S R : C × D) :
    IsRelativelyGorenstein A (prodHomBifunctor homC homD) S R ↔
      ∃ a : A, IsRelativelyGorensteinOfShift homC S.1 R.1 a ∧
        IsRelativelyGorensteinOfShift homD S.2 R.2 a :=
  exists_congr (isRelativelyGorensteinOfShift_prodHomBifunctor_iff homC homD S R)

/-- On a product category `C × D` equipped with the componentwise `A`-shift, `S` is Gorenstein
relative to `k` under `prodHomBifunctor homC homD` if and only if there exists a common shift
`a : A` such that both coordinates are Gorenstein of shift `a`. -/
lemma isGorenstein_prodHomBifunctor_iff
    (homC : Cᵒᵖ ⥤ C ⥤ C) (homD : Dᵒᵖ ⥤ D ⥤ D) (S k : C × D) :
    IsGorenstein A (prodHomBifunctor homC homD) S k ↔
      ∃ a : A, IsGorensteinOfShift homC S.1 k.1 a ∧ IsGorensteinOfShift homD S.2 k.2 a :=
  isRelativelyGorenstein_prodHomBifunctor_iff homC homD S k

/-- If `S` is relatively Gorenstein over `R` on `C × D` under `prodHomBifunctor homC homD`, then
`S.1` is relatively Gorenstein over `R.1` in `C` and `S.2` is relatively Gorenstein over `R.2` in
`D`. -/
lemma IsRelativelyGorenstein.of_prodHomBifunctor {homC : Cᵒᵖ ⥤ C ⥤ C} {homD : Dᵒᵖ ⥤ D ⥤ D}
    {S R : C × D} (h : IsRelativelyGorenstein A (prodHomBifunctor homC homD) S R) :
    IsRelativelyGorenstein A homC S.1 R.1 ∧ IsRelativelyGorenstein A homD S.2 R.2 := by
  obtain ⟨a, h₁, h₂⟩ := (isRelativelyGorenstein_prodHomBifunctor_iff homC homD S R).mp h
  exact ⟨⟨a, h₁⟩, ⟨a, h₂⟩⟩

/-- If `S` is Gorenstein relative to `k` on `C × D` under `prodHomBifunctor homC homD`, then `S.1`
is Gorenstein relative to `k.1` in `C` and `S.2` is Gorenstein relative to `k.2` in `D`. -/
lemma IsGorenstein.of_prodHomBifunctor {homC : Cᵒᵖ ⥤ C ⥤ C} {homD : Dᵒᵖ ⥤ D ⥤ D}
    {S k : C × D} (h : IsGorenstein A (prodHomBifunctor homC homD) S k) :
    IsGorenstein A homC S.1 k.1 ∧ IsGorenstein A homD S.2 k.2 :=
  IsRelativelyGorenstein.of_prodHomBifunctor h

end ProdShift

end PaperLib.CategoryTheory
