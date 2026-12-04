module

public import PaperLib.CategoryTheory.Triangulated.GorensteinShift
public import Mathlib.CategoryTheory.Shift.Pullback

/-!
# Categorical Gorenstein Shifts Along Shift Pullbacks

This module transfers internal-Hom bifunctors and categorical Gorenstein and relative Gorenstein
shift predicates along `CategoryTheory.PullbackShift C φ` for an additive monoid homomorphism
`φ : A →+ B`. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.pullbackShiftHomBifunctor`: internal-Hom bifunctor transported to
  `PullbackShift C φ`, equipped with `@[simp, grind =]` evaluation lemmas
  `PaperLib.CategoryTheory.pullbackShiftHomBifunctor_obj_obj`,
  `PaperLib.CategoryTheory.pullbackShiftHomBifunctor_obj_map`, and
  `PaperLib.CategoryTheory.pullbackShiftHomBifunctor_map_app`.

## Main results

- `PaperLib.CategoryTheory.isRelativelyGorensteinOfShift_pullbackShift_iff`,
  `PaperLib.CategoryTheory.isGorensteinOfShift_pullbackShift_iff`: shift-indexed Gorenstein
  equivalences on `PullbackShift C φ` at shift `a : A` versus `φ a : B`.
- `PaperLib.CategoryTheory.isRelativelyGorenstein_pullbackShift_iff`,
  `PaperLib.CategoryTheory.isGorenstein_pullbackShift_iff`,
  `PaperLib.CategoryTheory.isRelativelyGorenstein_of_pullbackShift`,
  `PaperLib.CategoryTheory.isGorenstein_of_pullbackShift`: existential characterizations and
  descent of unindexed Gorenstein properties along arbitrary `φ : A →+ B`.
- `PaperLib.CategoryTheory.isRelativelyGorenstein_pullbackShift_iff_of_surjective`,
  `PaperLib.CategoryTheory.isGorenstein_pullbackShift_iff_of_surjective`: unindexed Gorenstein
  equivalences when `φ : A →+ B` is surjective.
- `PaperLib.CategoryTheory.not_isRelativelyGorenstein_pullbackShift_of_not_mem_range`,
  `PaperLib.CategoryTheory.not_isGorenstein_pullbackShift_of_not_mem_range`: sharpness
  obstructions showing surjectivity cannot be dropped in general over an additive group `B`.

## References

- W. G. Dwyer, J. P. C. Greenlees, and S. Iyengar, *Duality in algebra and topology*, Adv. Math.
  **200** (2006), 357–402.
- Masaki Kashiwara and Pierre Schapira, *Categories and Sheaves*, Springer Berlin Heidelberg
  (2006), doi:10.1007/3-540-27950-4.
- Jean-Louis Verdier, *Des catégories dérivées des catégories abéliennes*, Astérisque **239**
  (1996), MR1453167.
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory

section PullbackShift

variable {C : Type*} [Category* C] {A B : Type*} [AddMonoid A] [AddMonoid B] [HasShift C B]

/-- An internal-Hom bifunctor `homS : Cᵒᵖ ⥤ C ⥤ C` viewed as an internal-Hom bifunctor on the
pulled-back shift category `PullbackShift C φ` along `φ : A →+ B`. -/
@[expose]
def pullbackShiftHomBifunctor (φ : A →+ B) (homS : Cᵒᵖ ⥤ C ⥤ C) :
    (PullbackShift C φ)ᵒᵖ ⥤ PullbackShift C φ ⥤ PullbackShift C φ where
  obj R :=
    { obj S := (homS.obj (Opposite.op (R.unop : C))).obj (S : C)
      map g := (homS.obj (Opposite.op (R.unop : C))).map g
      map_id S := (homS.obj (Opposite.op (R.unop : C))).map_id (S : C)
      map_comp f g := (homS.obj (Opposite.op (R.unop : C))).map_comp f g }
  map {R₁ R₂} f :=
    { app S := (homS.map (Quiver.Hom.op (f.unop : (R₂.unop : C) ⟶ (R₁.unop : C)))).app (S : C)
      naturality _ _ g :=
        (homS.map (Quiver.Hom.op (f.unop : (R₂.unop : C) ⟶ (R₁.unop : C)))).naturality g }
  map_id R := by
    ext S
    exact NatTrans.congr_app (homS.map_id (Opposite.op (R.unop : C))) (S : C)
  map_comp {R₁ R₂ R₃} f g := by
    ext S
    exact NatTrans.congr_app
      (homS.map_comp
        (Quiver.Hom.op (f.unop : (R₂.unop : C) ⟶ (R₁.unop : C)))
        (Quiver.Hom.op (g.unop : (R₃.unop : C) ⟶ (R₂.unop : C)))) (S : C)

/-- Object evaluation of `pullbackShiftHomBifunctor φ homS` agrees with `homS` on `C`. -/
@[simp, grind =]
lemma pullbackShiftHomBifunctor_obj_obj (φ : A →+ B) (homS : Cᵒᵖ ⥤ C ⥤ C)
    (R : (PullbackShift C φ)ᵒᵖ) (S : PullbackShift C φ) :
    ((pullbackShiftHomBifunctor φ homS).obj R).obj S =
      (homS.obj (Opposite.op (R.unop : C))).obj (S : C) :=
  rfl

/-- Covariant morphism action of `pullbackShiftHomBifunctor φ homS` agrees with `homS` on `C`. -/
@[simp, grind =]
lemma pullbackShiftHomBifunctor_obj_map (φ : A →+ B) (homS : Cᵒᵖ ⥤ C ⥤ C)
    (R : (PullbackShift C φ)ᵒᵖ) {S₁ S₂ : PullbackShift C φ} (g : S₁ ⟶ S₂) :
    ((pullbackShiftHomBifunctor φ homS).obj R).map g =
      (homS.obj (Opposite.op (R.unop : C))).map g :=
  rfl

/-- Contravariant morphism action of `pullbackShiftHomBifunctor φ homS` agrees with `homS` on
`C`. -/
@[simp, grind =]
lemma pullbackShiftHomBifunctor_map_app (φ : A →+ B) (homS : Cᵒᵖ ⥤ C ⥤ C)
    {R₁ R₂ : (PullbackShift C φ)ᵒᵖ} (f : R₁ ⟶ R₂) (S : PullbackShift C φ) :
    ((pullbackShiftHomBifunctor φ homS).map f).app S =
      (homS.map (Quiver.Hom.op (f.unop : (R₂.unop : C) ⟶ (R₁.unop : C)))).app (S : C) :=
  rfl

/-- In `PullbackShift C φ` along `φ : A →+ B`, `S` is relatively Gorenstein over `R` of shift
`a : A` if and only if `S` is relatively Gorenstein over `R` of shift `φ a : B` in `C`. -/
theorem isRelativelyGorensteinOfShift_pullbackShift_iff (φ : A →+ B) (homS : Cᵒᵖ ⥤ C ⥤ C)
    (S R : PullbackShift C φ) (a : A) :
    IsRelativelyGorensteinOfShift (pullbackShiftHomBifunctor φ homS) S R a ↔
      IsRelativelyGorensteinOfShift homS (S : C) (R : C) (φ a) :=
  let pIso :
      ((shiftFunctor (PullbackShift C φ) a).obj R : C) ≅ (shiftFunctor C (φ a)).obj (R : C) :=
    (pullbackShiftIso C φ a (φ a) rfl).app R
  ⟨fun ⟨e⟩ ↦ ⟨(e : ((homS.obj (Opposite.op (R : C))).obj (S : C)) ≅
      ((shiftFunctor (PullbackShift C φ) a).obj R : C)) ≪≫ pIso⟩,
    fun ⟨e⟩ ↦ ⟨(e ≪≫ pIso.symm :
      ((pullbackShiftHomBifunctor φ homS).obj (Opposite.op R)).obj S ≅ R⟦a⟧)⟩⟩

/-- In `PullbackShift C φ` along `φ : A →+ B`, `S` is Gorenstein relative to `k` of shift `a : A`
if and only if `S` is Gorenstein relative to `k` of shift `φ a : B` in `C`. -/
theorem isGorensteinOfShift_pullbackShift_iff (φ : A →+ B) (homS : Cᵒᵖ ⥤ C ⥤ C)
    (S k : PullbackShift C φ) (a : A) :
    IsGorensteinOfShift (pullbackShiftHomBifunctor φ homS) S k a ↔
      IsGorensteinOfShift homS (S : C) (k : C) (φ a) :=
  isRelativelyGorensteinOfShift_pullbackShift_iff φ homS S k a

/-- `S` is relatively Gorenstein over `R` in `PullbackShift C φ` if and only if there exists
`a : A` such that `S` is relatively Gorenstein over `R` of shift `φ a` in `C`. -/
theorem isRelativelyGorenstein_pullbackShift_iff (φ : A →+ B) (homS : Cᵒᵖ ⥤ C ⥤ C)
    (S R : PullbackShift C φ) :
    IsRelativelyGorenstein A (pullbackShiftHomBifunctor φ homS) S R ↔
      ∃ a : A, IsRelativelyGorensteinOfShift homS (S : C) (R : C) (φ a) :=
  exists_congr (isRelativelyGorensteinOfShift_pullbackShift_iff φ homS S R)

/-- `S` is Gorenstein relative to `k` in `PullbackShift C φ` if and only if there exists `a : A`
such that `S` is Gorenstein relative to `k` of shift `φ a` in `C`. -/
theorem isGorenstein_pullbackShift_iff (φ : A →+ B) (homS : Cᵒᵖ ⥤ C ⥤ C)
    (S k : PullbackShift C φ) :
    IsGorenstein A (pullbackShiftHomBifunctor φ homS) S k ↔
      ∃ a : A, IsGorensteinOfShift homS (S : C) (k : C) (φ a) :=
  isRelativelyGorenstein_pullbackShift_iff φ homS S k

/-- If `S` is relatively Gorenstein over `R` in `PullbackShift C φ`, then `S` is relatively
Gorenstein over `R` in `C`. -/
theorem isRelativelyGorenstein_of_pullbackShift {φ : A →+ B} {homS : Cᵒᵖ ⥤ C ⥤ C}
    {S R : PullbackShift C φ}
    (h : IsRelativelyGorenstein A (pullbackShiftHomBifunctor φ homS) S R) :
    IsRelativelyGorenstein B homS (S : C) (R : C) :=
  let ⟨a, ha⟩ := h
  ⟨φ a, (isRelativelyGorensteinOfShift_pullbackShift_iff φ homS S R a).mp ha⟩

/-- If `S` is Gorenstein relative to `k` in `PullbackShift C φ`, then `S` is Gorenstein relative
to `k` in `C`. -/
theorem isGorenstein_of_pullbackShift {φ : A →+ B} {homS : Cᵒᵖ ⥤ C ⥤ C}
    {S k : PullbackShift C φ}
    (h : IsGorenstein A (pullbackShiftHomBifunctor φ homS) S k) :
    IsGorenstein B homS (S : C) (k : C) :=
  isRelativelyGorenstein_of_pullbackShift h

/-- When `φ : A →+ B` is surjective, `S` is relatively Gorenstein over `R` in `PullbackShift C φ`
if and only if `S` is relatively Gorenstein over `R` in `C`. -/
theorem isRelativelyGorenstein_pullbackShift_iff_of_surjective (φ : A →+ B)
    (hφ : Function.Surjective φ) (homS : Cᵒᵖ ⥤ C ⥤ C) (S R : PullbackShift C φ) :
    IsRelativelyGorenstein A (pullbackShiftHomBifunctor φ homS) S R ↔
      IsRelativelyGorenstein B homS (S : C) (R : C) := by
  refine ⟨isRelativelyGorenstein_of_pullbackShift, fun ⟨b, hb⟩ ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hφ b
  exact ⟨a, (isRelativelyGorensteinOfShift_pullbackShift_iff φ homS S R a).mpr hb⟩

/-- When `φ : A →+ B` is surjective, `S` is Gorenstein relative to `k` in `PullbackShift C φ` if
and only if `S` is Gorenstein relative to `k` in `C`. -/
theorem isGorenstein_pullbackShift_iff_of_surjective (φ : A →+ B)
    (hφ : Function.Surjective φ) (homS : Cᵒᵖ ⥤ C ⥤ C) (S k : PullbackShift C φ) :
    IsGorenstein A (pullbackShiftHomBifunctor φ homS) S k ↔
      IsGorenstein B homS (S : C) (k : C) :=
  isRelativelyGorenstein_pullbackShift_iff_of_surjective φ hφ homS S k

end PullbackShift

section Sharpness

variable {C : Type*} [Category* C] {A B : Type*} [AddMonoid A] [AddGroup B] [HasShift C B]

/-- Over an additive group `B`, if `S` is relatively Gorenstein over `R` of shift `b ∉ range φ`
and `R` admits no nontrivial self-shift isomorphism `R⟦d⟧ ≅ R` for `d ≠ 0`, then `S` is not
relatively Gorenstein over `R` in `PullbackShift C φ`. -/
theorem not_isRelativelyGorenstein_pullbackShift_of_not_mem_range {φ : A →+ B}
    {homS : Cᵒᵖ ⥤ C ⥤ C} {S R : PullbackShift C φ} {b : B}
    (hb : IsRelativelyGorensteinOfShift homS (S : C) (R : C) b) (hRange : b ∉ Set.range φ)
    (hR : ∀ d : B, Nonempty ((shiftFunctor C d).obj (R : C) ≅ (R : C)) → d = 0) :
    ¬ IsRelativelyGorenstein A (pullbackShiftHomBifunctor φ homS) S R := by
  intro ⟨a, ha⟩
  have hφa := (isRelativelyGorensteinOfShift_pullbackShift_iff φ homS S R a).mp ha
  exact hRange ⟨a, hφa.eq_of_shift_iso_self hb hR⟩

/-- Over an additive group `B`, if `S` is Gorenstein relative to `k` of shift `b ∉ range φ` and
`k` admits no nontrivial self-shift isomorphism `k⟦d⟧ ≅ k` for `d ≠ 0`, then `S` is not
Gorenstein relative to `k` in `PullbackShift C φ`. -/
theorem not_isGorenstein_pullbackShift_of_not_mem_range {φ : A →+ B}
    {homS : Cᵒᵖ ⥤ C ⥤ C} {S k : PullbackShift C φ} {b : B}
    (hb : IsGorensteinOfShift homS (S : C) (k : C) b) (hRange : b ∉ Set.range φ)
    (hk : ∀ d : B, Nonempty ((shiftFunctor C d).obj (k : C) ≅ (k : C)) → d = 0) :
    ¬ IsGorenstein A (pullbackShiftHomBifunctor φ homS) S k :=
  not_isRelativelyGorenstein_pullbackShift_of_not_mem_range hb hRange hk

end Sharpness

end PaperLib.CategoryTheory
