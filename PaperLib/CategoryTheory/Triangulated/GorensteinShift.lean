module

public import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Categorical Gorenstein Shifts and Tensor-Hom Shift Adjunctions

This module develops categorical Gorenstein and relative Gorenstein shift predicates in a category
equipped with a shift by an additive monoid or additive group `A` and internal-Hom bifunctors
`Cᵒᵖ ⥤ C ⥤ C`. We establish zero-shift characterizations, invariance under object and bifunctor
isomorphisms, transport and reflection along shift-commuting functors, zero-object reflection and
shift uniqueness over additive groups, tensor-Hom shift transport isomorphisms, and relative
Gorenstein shift descent and ascent. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.IsRelativelyGorensteinOfShift`,
  `PaperLib.CategoryTheory.IsRelativelyGorenstein`,
  `PaperLib.CategoryTheory.IsGorensteinOfShift`, `PaperLib.CategoryTheory.IsGorenstein`:
  categorical relative Gorenstein and Gorenstein shift predicates, together with isomorphism and
  shift extractors `.iso` and `.shift`.
- `PaperLib.CategoryTheory.relGorensteinHomIso`, `PaperLib.CategoryTheory.relGorensteinShiftIso`:
  tensor-Hom adjunction isomorphism and relative Gorenstein shift transport isomorphism.

## Main results

- `PaperLib.CategoryTheory.isRelativelyGorensteinOfShift_zero_iff`,
  `PaperLib.CategoryTheory.isGorensteinOfShift_zero_iff`: zero-shift characterizations.
- `PaperLib.CategoryTheory.isRelativelyGorensteinOfShift_congr`,
  `PaperLib.CategoryTheory.isRelativelyGorensteinOfShift_congr_natIso`,
  `PaperLib.CategoryTheory.isRelativelyGorensteinOfShift_map_iff`: invariance under object and
  bifunctor isomorphisms and functoriality along shift-commuting functors.
- `PaperLib.CategoryTheory.IsRelativelyGorensteinOfShift.isZero_of_isZero`,
  `PaperLib.CategoryTheory.not_isRelativelyGorensteinOfShift_of_isZero`,
  `PaperLib.CategoryTheory.IsRelativelyGorensteinOfShift.eq_of_shift_iso_self`,
  `PaperLib.CategoryTheory.existsUnique_shift_of_isRelativelyGorenstein`: zero-object reflection
  and uniqueness of Gorenstein shifts over an additive group.
- `PaperLib.CategoryTheory.isGorensteinOfShift_of_isRelativelyGorensteinOfShift`,
  `PaperLib.CategoryTheory.isRelativelyGorensteinOfShift_of_isGorensteinOfShift`,
  `PaperLib.CategoryTheory.isGorensteinOfShift_iff_of_isRelativelyGorensteinOfShift`,
  `PaperLib.CategoryTheory.isGorenstein_iff_of_isRelativelyGorensteinOfShift`: relative Gorenstein
  shift descent over additive monoids and full ascent/descent equivalence over additive groups.

## Implementation notes

The exposition corresponds
1-to-1 with this module as follows:

## References

- Apostolos Beligiannis and Idun Reiten, *Homological and homotopical aspects of torsion
  theories*, Mem. Amer. Math. Soc. **188** (2007), no. 883, doi:10.1090/memo/0883.
- Lars Winther Christensen, *Gorenstein Dimensions*, Lecture Notes in Math. **1747**, Springer,
  2000, doi:10.1007/bfb0103980.
- W. G. Dwyer, J. P. C. Greenlees, and S. Iyengar, *Duality in algebra and topology*, Adv. Math.
  **200** (2006), no. 2, 357–402, doi:10.1016/j.aim.2005.11.004.
- Masaki Kashiwara and Pierre Schapira, *Categories and Sheaves*, Grundlehren Math. Wiss. **332**,
  Springer, 2006, doi:10.1007/3-540-27950-4.
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory

section DefsAndInvariance

variable {C : Type*} [Category* C] {A : Type*} [AddMonoid A] [HasShift C A]

/-- In a category `C` equipped with a shift by an additive monoid `A` and a contravariant-covariant
internal-Hom bifunctor `homS : Cᵒᵖ ⥤ C ⥤ C`, `IsRelativelyGorensteinOfShift homS S R a`
($\mathrm{shift}(S\mid R) = a$) holds if there exists an isomorphism
$\mathrm{Hom}_S(R, S) \cong R\llbracket a \rrbracket$. -/
@[expose]
def IsRelativelyGorensteinOfShift (homS : Cᵒᵖ ⥤ C ⥤ C) (S R : C) (a : A) : Prop :=
  Nonempty ((homS.obj (Opposite.op R)).obj S ≅ R⟦a⟧)

/-- `IsRelativelyGorensteinOfShift homS S R a` holds if and only if there is an isomorphism
`(homS.obj (Opposite.op R)).obj S ≅ R⟦a⟧`. -/
@[simp, grind =]
lemma isRelativelyGorensteinOfShift_iff (homS : Cᵒᵖ ⥤ C ⥤ C) (S R : C) (a : A) :
    IsRelativelyGorensteinOfShift homS S R a ↔
      Nonempty ((homS.obj (Opposite.op R)).obj S ≅ R⟦a⟧) :=
  Iff.rfl

/-- Chosen isomorphism `(homS.obj (Opposite.op R)).obj S ≅ R⟦a⟧` extracted from
`IsRelativelyGorensteinOfShift homS S R a`. -/
@[expose]
noncomputable def IsRelativelyGorensteinOfShift.iso {homS : Cᵒᵖ ⥤ C ⥤ C} {S R : C} {a : A}
    (h : IsRelativelyGorensteinOfShift homS S R a) :
    (homS.obj (Opposite.op R)).obj S ≅ R⟦a⟧ :=
  h.some

variable (A) in
/-- In a category `C` with a shift by an additive monoid `A`, `IsRelativelyGorenstein A homS S R`
holds if `S` is relatively Gorenstein over `R` of some shift `a : A`. -/
@[expose]
def IsRelativelyGorenstein (homS : Cᵒᵖ ⥤ C ⥤ C) (S R : C) : Prop :=
  ∃ a : A, IsRelativelyGorensteinOfShift homS S R a

/-- `IsRelativelyGorenstein A homS S R` holds if and only if there exists `a : A` satisfying
`IsRelativelyGorensteinOfShift homS S R a`. -/
@[grind =]
lemma isRelativelyGorenstein_iff (homS : Cᵒᵖ ⥤ C ⥤ C) (S R : C) :
    IsRelativelyGorenstein A homS S R ↔ ∃ a : A, IsRelativelyGorensteinOfShift homS S R a :=
  Iff.rfl

/-- An object `S` that is relatively Gorenstein over `R` of shift `a` is relatively Gorenstein
over `R`. -/
lemma IsRelativelyGorensteinOfShift.isRelativelyGorenstein {homS : Cᵒᵖ ⥤ C ⥤ C} {S R : C} {a : A}
    (h : IsRelativelyGorensteinOfShift homS S R a) :
    IsRelativelyGorenstein A homS S R :=
  ⟨a, h⟩

/-- Chosen shift `a : A` extracted from `IsRelativelyGorenstein A homS S R`. -/
noncomputable def IsRelativelyGorenstein.shift {homS : Cᵒᵖ ⥤ C ⥤ C} {S R : C}
    (h : IsRelativelyGorenstein A homS S R) : A :=
  h.choose

/-- The chosen shift `h.shift` of `h : IsRelativelyGorenstein A homS S R` satisfies
`IsRelativelyGorensteinOfShift homS S R h.shift`. -/
lemma IsRelativelyGorenstein.shift_spec {homS : Cᵒᵖ ⥤ C ⥤ C} {S R : C}
    (h : IsRelativelyGorenstein A homS S R) :
    IsRelativelyGorensteinOfShift homS S R h.shift :=
  h.choose_spec

/-- For `h : IsRelativelyGorenstein A homS S R`, there exists an isomorphism
`(homS.obj (Opposite.op R)).obj S ≅ R⟦h.shift⟧`. -/
@[simp]
lemma IsRelativelyGorenstein.nonempty_iso_shift {homS : Cᵒᵖ ⥤ C ⥤ C} {S R : C}
    (h : IsRelativelyGorenstein A homS S R) :
    Nonempty ((homS.obj (Opposite.op R)).obj S ≅ R⟦h.shift⟧) :=
  h.shift_spec

/-- In a category `C` equipped with a shift by an additive monoid `A` and an internal-Hom bifunctor
`homS : Cᵒᵖ ⥤ C ⥤ C`, `IsGorensteinOfShift homS S k a` ($\mathrm{shift}(S\mid k) = a$) holds for an
object `S : C` and coefficient object `k : C` if there exists an isomorphism
$\mathrm{Hom}_S(k, S) \cong k\llbracket a \rrbracket$. -/
@[expose]
def IsGorensteinOfShift (homS : Cᵒᵖ ⥤ C ⥤ C) (S k : C) (a : A) : Prop :=
  IsRelativelyGorensteinOfShift homS S k a

/-- `IsGorensteinOfShift homS S k a` holds if and only if there is an isomorphism
`(homS.obj (Opposite.op k)).obj S ≅ k⟦a⟧`. -/
@[simp, grind =]
lemma isGorensteinOfShift_iff (homS : Cᵒᵖ ⥤ C ⥤ C) (S k : C) (a : A) :
    IsGorensteinOfShift homS S k a ↔ Nonempty ((homS.obj (Opposite.op k)).obj S ≅ k⟦a⟧) :=
  Iff.rfl

/-- Chosen isomorphism `(homS.obj (Opposite.op k)).obj S ≅ k⟦a⟧` extracted from
`IsGorensteinOfShift homS S k a`. -/
@[expose]
noncomputable def IsGorensteinOfShift.iso {homS : Cᵒᵖ ⥤ C ⥤ C} {S k : C} {a : A}
    (h : IsGorensteinOfShift homS S k a) :
    (homS.obj (Opposite.op k)).obj S ≅ k⟦a⟧ :=
  h.some

variable (A) in
/-- In a category `C` with a shift by an additive monoid `A`, `IsGorenstein A homS S k` holds if
`S` is Gorenstein relative to `k` of some shift `a : A`. -/
@[expose]
def IsGorenstein (homS : Cᵒᵖ ⥤ C ⥤ C) (S k : C) : Prop :=
  ∃ a : A, IsGorensteinOfShift homS S k a

/-- `IsGorenstein A homS S k` holds if and only if there exists `a : A` satisfying
`IsGorensteinOfShift homS S k a`. -/
@[grind =]
lemma isGorenstein_iff (homS : Cᵒᵖ ⥤ C ⥤ C) (S k : C) :
    IsGorenstein A homS S k ↔ ∃ a : A, IsGorensteinOfShift homS S k a :=
  Iff.rfl

/-- An object `S` that is Gorenstein relative to `k` of shift `a` is Gorenstein relative to `k`. -/
lemma IsGorensteinOfShift.isGorenstein {homS : Cᵒᵖ ⥤ C ⥤ C} {S k : C} {a : A}
    (h : IsGorensteinOfShift homS S k a) :
    IsGorenstein A homS S k :=
  ⟨a, h⟩

/-- Chosen Gorenstein shift `a : A` extracted from `IsGorenstein A homS S k`. -/
noncomputable def IsGorenstein.shift {homS : Cᵒᵖ ⥤ C ⥤ C} {S k : C}
    (h : IsGorenstein A homS S k) : A :=
  h.choose

/-- The chosen shift `h.shift` of `h : IsGorenstein A homS S k` satisfies
`IsGorensteinOfShift homS S k h.shift`. -/
lemma IsGorenstein.shift_spec {homS : Cᵒᵖ ⥤ C ⥤ C} {S k : C}
    (h : IsGorenstein A homS S k) :
    IsGorensteinOfShift homS S k h.shift :=
  h.choose_spec

/-- For `h : IsGorenstein A homS S k`, there exists an isomorphism
`(homS.obj (Opposite.op k)).obj S ≅ k⟦h.shift⟧`. -/
@[simp]
lemma IsGorenstein.nonempty_iso_shift {homS : Cᵒᵖ ⥤ C ⥤ C} {S k : C}
    (h : IsGorenstein A homS S k) :
    Nonempty ((homS.obj (Opposite.op k)).obj S ≅ k⟦h.shift⟧) :=
  h.shift_spec

/-- `IsGorensteinOfShift homS S k a` coincides with `IsRelativelyGorensteinOfShift homS S k a`. -/
lemma isGorensteinOfShift_iff_isRelativelyGorensteinOfShift
    (homS : Cᵒᵖ ⥤ C ⥤ C) (S k : C) (a : A) :
    IsGorensteinOfShift homS S k a ↔ IsRelativelyGorensteinOfShift homS S k a :=
  Iff.rfl

/-- `IsGorenstein A homS S k` coincides with `IsRelativelyGorenstein A homS S k`. -/
lemma isGorenstein_iff_isRelativelyGorenstein (homS : Cᵒᵖ ⥤ C ⥤ C) (S k : C) :
    IsGorenstein A homS S k ↔ IsRelativelyGorenstein A homS S k :=
  Iff.rfl

/-- Over an additive monoid `A`, `S` is relatively Gorenstein over `R` of shift `0 : A` if and only
if `(homS.obj (Opposite.op R)).obj S` is isomorphic to `R`. -/
lemma isRelativelyGorensteinOfShift_zero_iff (homS : Cᵒᵖ ⥤ C ⥤ C) (S R : C) :
    IsRelativelyGorensteinOfShift homS S R (0 : A) ↔
      Nonempty ((homS.obj (Opposite.op R)).obj S ≅ R) :=
  ⟨fun ⟨e⟩ ↦ ⟨e ≪≫ (shiftFunctorZero C A).app R⟩,
    fun ⟨e⟩ ↦ ⟨e ≪≫ (shiftFunctorZero C A).symm.app R⟩⟩

/-- Over an additive monoid `A`, `S` is Gorenstein relative to `k` of shift `0 : A` if and only if
`(homS.obj (Opposite.op k)).obj S` is isomorphic to `k`. -/
lemma isGorensteinOfShift_zero_iff (homS : Cᵒᵖ ⥤ C ⥤ C) (S k : C) :
    IsGorensteinOfShift homS S k (0 : A) ↔
      Nonempty ((homS.obj (Opposite.op k)).obj S ≅ k) :=
  isRelativelyGorensteinOfShift_zero_iff homS S k

/-- `IsRelativelyGorensteinOfShift` transports along isomorphisms `S ≅ S'` and `R ≅ R'`. -/
lemma IsRelativelyGorensteinOfShift.of_iso {homS : Cᵒᵖ ⥤ C ⥤ C} {S S' R R' : C} {a : A}
    (h : IsRelativelyGorensteinOfShift homS S R a) (eS : S ≅ S') (eR : R ≅ R') :
    IsRelativelyGorensteinOfShift homS S' R' a :=
  ⟨(homS.mapIso eR.op).app S' ≪≫ (homS.obj (Opposite.op R)).mapIso eS.symm ≪≫
    h.iso ≪≫ (shiftFunctor C a).mapIso eR⟩

/-- `IsRelativelyGorensteinOfShift` transports along a natural isomorphism `homS ≅ homS'` of
internal-Hom bifunctors. -/
lemma IsRelativelyGorensteinOfShift.of_natIso {homS homS' : Cᵒᵖ ⥤ C ⥤ C} {S R : C} {a : A}
    (h : IsRelativelyGorensteinOfShift homS S R a) (eHom : homS ≅ homS') :
    IsRelativelyGorensteinOfShift homS' S R a :=
  ⟨(eHom.symm.app (Opposite.op R)).app S ≪≫ h.iso⟩

/-- `IsRelativelyGorensteinOfShift` transports simultaneously along a bifunctor isomorphism
`homS ≅ homS'` and object isomorphisms `S ≅ S'` and `R ≅ R'`. -/
lemma IsRelativelyGorensteinOfShift.of_natIso_of_iso {homS homS' : Cᵒᵖ ⥤ C ⥤ C} {S S' R R' : C}
    {a : A} (h : IsRelativelyGorensteinOfShift homS S R a)
    (eHom : homS ≅ homS') (eS : S ≅ S') (eR : R ≅ R') :
    IsRelativelyGorensteinOfShift homS' S' R' a :=
  (h.of_natIso eHom).of_iso eS eR

/-- `IsRelativelyGorensteinOfShift` is invariant under object isomorphisms `S ≅ S'` and `R ≅ R'`. -/
lemma isRelativelyGorensteinOfShift_congr {homS : Cᵒᵖ ⥤ C ⥤ C} {S S' R R' : C} (a : A)
    (eS : S ≅ S') (eR : R ≅ R') :
    IsRelativelyGorensteinOfShift homS S R a ↔ IsRelativelyGorensteinOfShift homS S' R' a :=
  ⟨fun h ↦ h.of_iso eS eR, fun h ↦ h.of_iso eS.symm eR.symm⟩

/-- `IsGorensteinOfShift` is invariant under object isomorphisms `S ≅ S'` and `k ≅ k'`. -/
lemma isGorensteinOfShift_congr {homS : Cᵒᵖ ⥤ C ⥤ C} {S S' k k' : C} (a : A)
    (eS : S ≅ S') (ek : k ≅ k') :
    IsGorensteinOfShift homS S k a ↔ IsGorensteinOfShift homS S' k' a :=
  isRelativelyGorensteinOfShift_congr a eS ek

/-- `IsRelativelyGorenstein` is invariant under object isomorphisms `S ≅ S'` and `R ≅ R'`. -/
lemma isRelativelyGorenstein_congr {homS : Cᵒᵖ ⥤ C ⥤ C} {S S' R R' : C}
    (eS : S ≅ S') (eR : R ≅ R') :
    IsRelativelyGorenstein A homS S R ↔ IsRelativelyGorenstein A homS S' R' :=
  exists_congr fun a ↦ isRelativelyGorensteinOfShift_congr a eS eR

/-- `IsGorenstein` is invariant under object isomorphisms `S ≅ S'` and `k ≅ k'`. -/
lemma isGorenstein_congr {homS : Cᵒᵖ ⥤ C ⥤ C} {S S' k k' : C}
    (eS : S ≅ S') (ek : k ≅ k') :
    IsGorenstein A homS S k ↔ IsGorenstein A homS S' k' :=
  isRelativelyGorenstein_congr eS ek

/-- `IsRelativelyGorensteinOfShift` is invariant under a bifunctor isomorphism `homS ≅ homS'` and
object isomorphisms `S ≅ S'` and `R ≅ R'`. -/
lemma isRelativelyGorensteinOfShift_congr_natIso {homS homS' : Cᵒᵖ ⥤ C ⥤ C} {S S' R R' : C} (a : A)
    (eHom : homS ≅ homS') (eS : S ≅ S') (eR : R ≅ R') :
    IsRelativelyGorensteinOfShift homS S R a ↔ IsRelativelyGorensteinOfShift homS' S' R' a :=
  ⟨fun h ↦ h.of_natIso_of_iso eHom eS eR,
    fun h ↦ h.of_natIso_of_iso eHom.symm eS.symm eR.symm⟩

/-- `IsGorensteinOfShift` is invariant under a bifunctor isomorphism `homS ≅ homS'` and object
isomorphisms `S ≅ S'` and `k ≅ k'`. -/
lemma isGorensteinOfShift_congr_natIso {homS homS' : Cᵒᵖ ⥤ C ⥤ C} {S S' k k' : C} (a : A)
    (eHom : homS ≅ homS') (eS : S ≅ S') (ek : k ≅ k') :
    IsGorensteinOfShift homS S k a ↔ IsGorensteinOfShift homS' S' k' a :=
  isRelativelyGorensteinOfShift_congr_natIso a eHom eS ek

/-- `IsRelativelyGorenstein` is invariant under a bifunctor isomorphism `homS ≅ homS'` and object
isomorphisms `S ≅ S'` and `R ≅ R'`. -/
lemma isRelativelyGorenstein_congr_natIso {homS homS' : Cᵒᵖ ⥤ C ⥤ C} {S S' R R' : C}
    (eHom : homS ≅ homS') (eS : S ≅ S') (eR : R ≅ R') :
    IsRelativelyGorenstein A homS S R ↔ IsRelativelyGorenstein A homS' S' R' :=
  exists_congr fun a ↦ isRelativelyGorensteinOfShift_congr_natIso a eHom eS eR

/-- `IsGorenstein` is invariant under a bifunctor isomorphism `homS ≅ homS'` and object
isomorphisms `S ≅ S'` and `k ≅ k'`. -/
lemma isGorenstein_congr_natIso {homS homS' : Cᵒᵖ ⥤ C ⥤ C} {S S' k k' : C}
    (eHom : homS ≅ homS') (eS : S ≅ S') (ek : k ≅ k') :
    IsGorenstein A homS S k ↔ IsGorenstein A homS' S' k' :=
  isRelativelyGorenstein_congr_natIso eHom eS ek

end DefsAndInvariance

section MapCommShift

variable {C D : Type*} [Category* C] [Category* D] {A : Type*} [AddMonoid A]
  [HasShift C A] [HasShift D A]

/-- A functor `F : C ⥤ D` commuting with shifts by `A` transports `IsRelativelyGorensteinOfShift`
along an isomorphism `F.obj ((homC.obj (op R)).obj S) ≅ (homD.obj (op (F.obj R))).obj (F.obj S)`. -/
lemma IsRelativelyGorensteinOfShift.map_commShift {homC : Cᵒᵖ ⥤ C ⥤ C} {homD : Dᵒᵖ ⥤ D ⥤ D}
    {S R : C} {a : A} (h : IsRelativelyGorensteinOfShift homC S R a) (F : C ⥤ D) [F.CommShift A]
    (eF : F.obj ((homC.obj (Opposite.op R)).obj S) ≅
      (homD.obj (Opposite.op (F.obj R))).obj (F.obj S)) :
    IsRelativelyGorensteinOfShift homD (F.obj S) (F.obj R) a :=
  ⟨eF.symm ≪≫ F.mapIso h.iso ≪≫ (F.commShiftIso a).app R⟩

/-- A full and faithful functor `F : C ⥤ D` commuting with shifts by `A` preserves and reflects
`IsRelativelyGorensteinOfShift` along a comparison isomorphism `eF`. -/
lemma isRelativelyGorensteinOfShift_map_iff (F : C ⥤ D) [F.CommShift A] [F.Full] [F.Faithful]
    {homC : Cᵒᵖ ⥤ C ⥤ C} {homD : Dᵒᵖ ⥤ D ⥤ D} {S R : C} (a : A)
    (eF : F.obj ((homC.obj (Opposite.op R)).obj S) ≅
      (homD.obj (Opposite.op (F.obj R))).obj (F.obj S)) :
    IsRelativelyGorensteinOfShift homD (F.obj S) (F.obj R) a ↔
      IsRelativelyGorensteinOfShift homC S R a :=
  ⟨fun ⟨e'⟩ ↦ ⟨F.preimageIso (eF ≪≫ e' ≪≫ (F.commShiftIso a).symm.app R)⟩,
    fun h ↦ h.map_commShift F eF⟩

/-- A full and faithful functor `F : C ⥤ D` commuting with shifts by `A` preserves and reflects
`IsGorensteinOfShift` along a comparison isomorphism `eF`. -/
lemma isGorensteinOfShift_map_iff (F : C ⥤ D) [F.CommShift A] [F.Full] [F.Faithful]
    {homC : Cᵒᵖ ⥤ C ⥤ C} {homD : Dᵒᵖ ⥤ D ⥤ D} {S k : C} (a : A)
    (eF : F.obj ((homC.obj (Opposite.op k)).obj S) ≅
      (homD.obj (Opposite.op (F.obj k))).obj (F.obj S)) :
    IsGorensteinOfShift homD (F.obj S) (F.obj k) a ↔ IsGorensteinOfShift homC S k a :=
  isRelativelyGorensteinOfShift_map_iff F a eF

/-- A full and faithful functor `F : C ⥤ D` commuting with shifts by `A` preserves and reflects
`IsRelativelyGorenstein` along a comparison isomorphism `eF`. -/
lemma isRelativelyGorenstein_map_iff (F : C ⥤ D) [F.CommShift A] [F.Full] [F.Faithful]
    {homC : Cᵒᵖ ⥤ C ⥤ C} {homD : Dᵒᵖ ⥤ D ⥤ D} {S R : C}
    (eF : F.obj ((homC.obj (Opposite.op R)).obj S) ≅
      (homD.obj (Opposite.op (F.obj R))).obj (F.obj S)) :
    IsRelativelyGorenstein A homD (F.obj S) (F.obj R) ↔ IsRelativelyGorenstein A homC S R :=
  exists_congr fun a ↦ isRelativelyGorensteinOfShift_map_iff F a eF

/-- A full and faithful functor `F : C ⥤ D` commuting with shifts by `A` preserves and reflects
`IsGorenstein` along a comparison isomorphism `eF`. -/
lemma isGorenstein_map_iff (F : C ⥤ D) [F.CommShift A] [F.Full] [F.Faithful]
    {homC : Cᵒᵖ ⥤ C ⥤ C} {homD : Dᵒᵖ ⥤ D ⥤ D} {S k : C}
    (eF : F.obj ((homC.obj (Opposite.op k)).obj S) ≅
      (homD.obj (Opposite.op (F.obj k))).obj (F.obj S)) :
    IsGorenstein A homD (F.obj S) (F.obj k) ↔ IsGorenstein A homC S k :=
  isRelativelyGorenstein_map_iff F eF

end MapCommShift

section ZeroAndUniqueness

variable {C : Type*} [Category* C] {A : Type*} [AddGroup A] [HasShift C A]

/-- In a category `C` with a shift by an additive group `A`, if `(homS.obj (op R)).obj S` is a zero
object and `S` is relatively Gorenstein over `R` of shift `a : A`, then `R` is a zero object. -/
lemma IsRelativelyGorensteinOfShift.isZero_of_isZero {homS : Cᵒᵖ ⥤ C ⥤ C} {S R : C} {a : A}
    (h : IsRelativelyGorensteinOfShift homS S R a)
    (hS : Limits.IsZero ((homS.obj (Opposite.op R)).obj S)) :
    Limits.IsZero R :=
  Limits.IsZero.of_full_of_faithful_of_isZero (shiftFunctor C a) R (hS.of_iso h.iso.symm)

/-- In a category `C` with a shift by an additive group `A`, if `(homS.obj (op k)).obj S` is a zero
object and `S` is Gorenstein relative to `k` of shift `a : A`, then `k` is a zero object. -/
lemma IsGorensteinOfShift.isZero_of_isZero {homS : Cᵒᵖ ⥤ C ⥤ C} {S k : C} {a : A}
    (h : IsGorensteinOfShift homS S k a)
    (hS : Limits.IsZero ((homS.obj (Opposite.op k)).obj S)) :
    Limits.IsZero k :=
  IsRelativelyGorensteinOfShift.isZero_of_isZero h hS

/-- In a category `C` with a shift by an additive group `A`, if `(homS.obj (op R)).obj S` is a zero
object and `S` is relatively Gorenstein over `R`, then `R` is a zero object. -/
lemma IsRelativelyGorenstein.isZero_of_isZero {homS : Cᵒᵖ ⥤ C ⥤ C} {S R : C}
    (h : IsRelativelyGorenstein A homS S R)
    (hS : Limits.IsZero ((homS.obj (Opposite.op R)).obj S)) :
    Limits.IsZero R :=
  h.shift_spec.isZero_of_isZero hS

/-- In a category `C` with a shift by an additive group `A`, if `(homS.obj (op k)).obj S` is a zero
object and `S` is Gorenstein relative to `k`, then `k` is a zero object. -/
lemma IsGorenstein.isZero_of_isZero {homS : Cᵒᵖ ⥤ C ⥤ C} {S k : C}
    (h : IsGorenstein A homS S k)
    (hS : Limits.IsZero ((homS.obj (Opposite.op k)).obj S)) :
    Limits.IsZero k :=
  h.shift_spec.isZero_of_isZero hS

/-- In a category `C` with a shift by an additive group `A`, if `(homS.obj (op R)).obj S` is a zero
object while `R` is not a zero object, then `S` is not relatively Gorenstein of shift `a : A` over
`R`. -/
lemma not_isRelativelyGorensteinOfShift_of_isZero {homS : Cᵒᵖ ⥤ C ⥤ C} {S R : C} {a : A}
    (hS : Limits.IsZero ((homS.obj (Opposite.op R)).obj S)) (hR : ¬ Limits.IsZero R) :
    ¬ IsRelativelyGorensteinOfShift homS S R a :=
  fun h ↦ hR (h.isZero_of_isZero hS)

/-- In a category `C` with a shift by an additive group `A`, if `(homS.obj (op k)).obj S` is a zero
object while `k` is not a zero object, then `S` is not Gorenstein of shift `a : A` relative to
`k`. -/
lemma not_isGorensteinOfShift_of_isZero {homS : Cᵒᵖ ⥤ C ⥤ C} {S k : C} {a : A}
    (hS : Limits.IsZero ((homS.obj (Opposite.op k)).obj S)) (hk : ¬ Limits.IsZero k) :
    ¬ IsGorensteinOfShift homS S k a :=
  fun h ↦ hk (h.isZero_of_isZero hS)

/-- In a category `C` with a shift by an additive group `A`, if `(homS.obj (op R)).obj S` is a zero
object while `R` is not a zero object, then `S` is not relatively Gorenstein over `R`. -/
lemma not_isRelativelyGorenstein_of_isZero {homS : Cᵒᵖ ⥤ C ⥤ C} {S R : C}
    (hS : Limits.IsZero ((homS.obj (Opposite.op R)).obj S)) (hR : ¬ Limits.IsZero R) :
    ¬ IsRelativelyGorenstein A homS S R :=
  fun h ↦ hR (h.isZero_of_isZero hS)

/-- In a category `C` with a shift by an additive group `A`, if `(homS.obj (op k)).obj S` is a zero
object while `k` is not a zero object, then `S` is not Gorenstein relative to `k`. -/
lemma not_isGorenstein_of_isZero {homS : Cᵒᵖ ⥤ C ⥤ C} {S k : C}
    (hS : Limits.IsZero ((homS.obj (Opposite.op k)).obj S)) (hk : ¬ Limits.IsZero k) :
    ¬ IsGorenstein A homS S k :=
  fun h ↦ hk (h.isZero_of_isZero hS)

/-- Over an additive group `A`, if `R` admits no nontrivial self-shift isomorphism `R⟦d⟧ ≅ R` for
`d ≠ 0`, then any two relative Gorenstein shifts of `S` over `R` are equal. -/
lemma IsRelativelyGorensteinOfShift.eq_of_shift_iso_self {homS : Cᵒᵖ ⥤ C ⥤ C} {S R : C}
    {a b : A} (ha : IsRelativelyGorensteinOfShift homS S R a)
    (hb : IsRelativelyGorensteinOfShift homS S R b)
    (hR : ∀ d : A, Nonempty (R⟦d⟧ ≅ R) → d = 0) :
    a = b := by
  have e : R⟦a - b⟧ ≅ R :=
    (shiftFunctorAdd' C a (-b) (a - b) (sub_eq_add_neg a b).symm).app R ≪≫
      (shiftFunctor C (-b)).mapIso (ha.iso.symm ≪≫ hb.iso) ≪≫
      shiftShiftNeg R b
  exact sub_eq_zero.mp (hR (a - b) ⟨e⟩)

/-- Over an additive group `A`, if `k` admits no nontrivial self-shift isomorphism `k⟦d⟧ ≅ k` for
`d ≠ 0`, then any two Gorenstein shifts of `S` relative to `k` are equal. -/
lemma IsGorensteinOfShift.eq_of_shift_iso_self {homS : Cᵒᵖ ⥤ C ⥤ C} {S k : C}
    {a b : A} (ha : IsGorensteinOfShift homS S k a)
    (hb : IsGorensteinOfShift homS S k b)
    (hk : ∀ d : A, Nonempty (k⟦d⟧ ≅ k) → d = 0) :
    a = b :=
  IsRelativelyGorensteinOfShift.eq_of_shift_iso_self ha hb hk

/-- Over an additive group `A`, if `S` is relatively Gorenstein over `R` and `R` has no nonzero
self-shift isomorphism `R⟦d⟧ ≅ R`, then the relative Gorenstein shift of `S` over `R` is unique. -/
lemma existsUnique_shift_of_isRelativelyGorenstein {homS : Cᵒᵖ ⥤ C ⥤ C} {S R : C}
    (h : IsRelativelyGorenstein A homS S R)
    (hR : ∀ d : A, Nonempty (R⟦d⟧ ≅ R) → d = 0) :
    ∃! a : A, IsRelativelyGorensteinOfShift homS S R a :=
  ⟨h.shift, h.shift_spec, fun _ ha ↦ ha.eq_of_shift_iso_self h.shift_spec hR⟩

/-- Over an additive group `A`, if `S` is Gorenstein relative to `k` and `k` has no nonzero
self-shift isomorphism `k⟦d⟧ ≅ k`, then the Gorenstein shift of `S` relative to `k` is unique. -/
lemma existsUnique_shift_of_isGorenstein {homS : Cᵒᵖ ⥤ C ⥤ C} {S k : C}
    (h : IsGorenstein A homS S k)
    (hk : ∀ d : A, Nonempty (k⟦d⟧ ≅ k) → d = 0) :
    ∃! a : A, IsGorensteinOfShift homS S k a :=
  existsUnique_shift_of_isRelativelyGorenstein h hk

end ZeroAndUniqueness

section RelGorensteinHomIso

variable {C : Type*} [Category* C]

/-- Given bifunctors `homS homR tensorR : Cᵒᵖ ⥤ C ⥤ C`, a tensor-Hom adjunction isomorphism
$\alpha : \mathrm{Hom}_R(k, \mathrm{Hom}_S(R, S)) \cong \mathrm{Hom}_S(R \otimes_R k, S)$, and a
unit isomorphism $\eta : R \otimes_R k \cong k$, `relGorensteinHomIso` is the composite isomorphism
$\mathrm{Hom}_R(k, \mathrm{Hom}_S(R, S)) \cong \mathrm{Hom}_S(k, S)$. -/
@[expose]
def relGorensteinHomIso (homS homR tensorR : Cᵒᵖ ⥤ C ⥤ C) {S R k : C}
    (adjIso : (homR.obj (Opposite.op k)).obj ((homS.obj (Opposite.op R)).obj S) ≅
      (homS.obj (Opposite.op ((tensorR.obj (Opposite.op R)).obj k))).obj S)
    (unitRk : (tensorR.obj (Opposite.op R)).obj k ≅ k) :
    (homR.obj (Opposite.op k)).obj ((homS.obj (Opposite.op R)).obj S) ≅
      (homS.obj (Opposite.op k)).obj S :=
  adjIso ≪≫ (homS.mapIso unitRk.op.symm).app S

/-- Definitional unfolding of `relGorensteinHomIso homS homR tensorR adjIso unitRk`. -/
lemma relGorensteinHomIso_def (homS homR tensorR : Cᵒᵖ ⥤ C ⥤ C) {S R k : C}
    (adjIso : (homR.obj (Opposite.op k)).obj ((homS.obj (Opposite.op R)).obj S) ≅
      (homS.obj (Opposite.op ((tensorR.obj (Opposite.op R)).obj k))).obj S)
    (unitRk : (tensorR.obj (Opposite.op R)).obj k ≅ k) :
    relGorensteinHomIso homS homR tensorR adjIso unitRk =
      adjIso ≪≫ (homS.mapIso unitRk.op.symm).app S :=
  rfl

/-- Forward morphism of `relGorensteinHomIso homS homR tensorR adjIso unitRk`. -/
@[simp, grind =]
lemma relGorensteinHomIso_hom (homS homR tensorR : Cᵒᵖ ⥤ C ⥤ C) {S R k : C}
    (adjIso : (homR.obj (Opposite.op k)).obj ((homS.obj (Opposite.op R)).obj S) ≅
      (homS.obj (Opposite.op ((tensorR.obj (Opposite.op R)).obj k))).obj S)
    (unitRk : (tensorR.obj (Opposite.op R)).obj k ≅ k) :
    (relGorensteinHomIso homS homR tensorR adjIso unitRk).hom =
      adjIso.hom ≫ (homS.map unitRk.inv.op).app S :=
  rfl

/-- Inverse morphism of `relGorensteinHomIso homS homR tensorR adjIso unitRk`. -/
@[simp, grind =]
lemma relGorensteinHomIso_inv (homS homR tensorR : Cᵒᵖ ⥤ C ⥤ C) {S R k : C}
    (adjIso : (homR.obj (Opposite.op k)).obj ((homS.obj (Opposite.op R)).obj S) ≅
      (homS.obj (Opposite.op ((tensorR.obj (Opposite.op R)).obj k))).obj S)
    (unitRk : (tensorR.obj (Opposite.op R)).obj k ≅ k) :
    (relGorensteinHomIso homS homR tensorR adjIso unitRk).inv =
      (homS.map unitRk.hom.op).app S ≫ adjIso.inv :=
  rfl

end RelGorensteinHomIso

section AscentDescentMonoid

variable {C : Type*} [Category* C] {A : Type*} [AddMonoid A] [HasShift C A]

/-- In a category `C` with a shift by an additive monoid `A`, when `homR.obj (Opposite.op k)`
commutes with the `A`-shift, `relGorensteinShiftIso` combines an adjunction isomorphism
$\mathrm{Hom}_R(k, \mathrm{Hom}_S(R, S)) \cong \mathrm{Hom}_S(k, S)$ and a relative Gorenstein
isomorphism $\mathrm{Hom}_S(R, S) \cong R\llbracket c \rrbracket$ into
$\mathrm{Hom}_S(k, S) \cong (\mathrm{Hom}_R(k, R))\llbracket c \rrbracket$. -/
@[expose]
noncomputable def relGorensteinShiftIso (homS homR : Cᵒᵖ ⥤ C ⥤ C) {S R k : C} {c : A}
    [(homR.obj (Opposite.op k)).CommShift A]
    (adjIso : (homR.obj (Opposite.op k)).obj ((homS.obj (Opposite.op R)).obj S) ≅
      (homS.obj (Opposite.op k)).obj S)
    (eSR : (homS.obj (Opposite.op R)).obj S ≅ R⟦c⟧) :
    (homS.obj (Opposite.op k)).obj S ≅ ((homR.obj (Opposite.op k)).obj R)⟦c⟧ :=
  adjIso.symm ≪≫ (homR.obj (Opposite.op k)).mapIso eSR ≪≫
    ((homR.obj (Opposite.op k)).commShiftIso c).app R

/-- Definitional unfolding of `relGorensteinShiftIso homS homR adjIso eSR`. -/
lemma relGorensteinShiftIso_def (homS homR : Cᵒᵖ ⥤ C ⥤ C) {S R k : C} {c : A}
    [(homR.obj (Opposite.op k)).CommShift A]
    (adjIso : (homR.obj (Opposite.op k)).obj ((homS.obj (Opposite.op R)).obj S) ≅
      (homS.obj (Opposite.op k)).obj S)
    (eSR : (homS.obj (Opposite.op R)).obj S ≅ R⟦c⟧) :
    relGorensteinShiftIso homS homR adjIso eSR =
      adjIso.symm ≪≫ (homR.obj (Opposite.op k)).mapIso eSR ≪≫
        ((homR.obj (Opposite.op k)).commShiftIso c).app R :=
  rfl

/-- Forward morphism of `relGorensteinShiftIso homS homR adjIso eSR`. -/
@[simp, grind =]
lemma relGorensteinShiftIso_hom (homS homR : Cᵒᵖ ⥤ C ⥤ C) {S R k : C} {c : A}
    [(homR.obj (Opposite.op k)).CommShift A]
    (adjIso : (homR.obj (Opposite.op k)).obj ((homS.obj (Opposite.op R)).obj S) ≅
      (homS.obj (Opposite.op k)).obj S)
    (eSR : (homS.obj (Opposite.op R)).obj S ≅ R⟦c⟧) :
    (relGorensteinShiftIso homS homR adjIso eSR).hom =
      adjIso.inv ≫ (homR.obj (Opposite.op k)).map eSR.hom ≫
        (((homR.obj (Opposite.op k)).commShiftIso c).app R).hom :=
  rfl

/-- Inverse morphism of `relGorensteinShiftIso homS homR adjIso eSR`. -/
@[simp, grind =]
lemma relGorensteinShiftIso_inv (homS homR : Cᵒᵖ ⥤ C ⥤ C) {S R k : C} {c : A}
    [(homR.obj (Opposite.op k)).CommShift A]
    (adjIso : (homR.obj (Opposite.op k)).obj ((homS.obj (Opposite.op R)).obj S) ≅
      (homS.obj (Opposite.op k)).obj S)
    (eSR : (homS.obj (Opposite.op R)).obj S ≅ R⟦c⟧) :
    (relGorensteinShiftIso homS homR adjIso eSR).inv =
      (((homR.obj (Opposite.op k)).commShiftIso c).app R).inv ≫
        (homR.obj (Opposite.op k)).map eSR.inv ≫ adjIso.hom := by
  simp [relGorensteinShiftIso]

/-- Relative Gorenstein shift descent over an additive monoid `A`: if `homR.obj (Opposite.op k)`
commutes with the `A`-shift, `S` is relatively Gorenstein over `R` of shift `c`, and `R` is
Gorenstein relative to `k` of shift `b`, then `S` is Gorenstein relative to `k` of shift
`b + c`. -/
theorem isGorensteinOfShift_of_isRelativelyGorensteinOfShift (homS homR : Cᵒᵖ ⥤ C ⥤ C)
    {S R k : C} {b c : A} [(homR.obj (Opposite.op k)).CommShift A]
    (adjIso : (homR.obj (Opposite.op k)).obj ((homS.obj (Opposite.op R)).obj S) ≅
      (homS.obj (Opposite.op k)).obj S)
    (hSR : IsRelativelyGorensteinOfShift homS S R c)
    (hR : IsGorensteinOfShift homR R k b) :
    IsGorensteinOfShift homS S k (b + c) :=
  ⟨relGorensteinShiftIso homS homR adjIso hSR.iso ≪≫
    (shiftFunctor C c).mapIso hR.iso ≪≫ (shiftFunctorAdd C b c).symm.app k⟩

/-- Unindexed Gorenstein descent over an additive monoid `A`: if `homR.obj (Opposite.op k)`
commutes with the `A`-shift, `S` is relatively Gorenstein over `R`, and `R` is Gorenstein relative
to `k`, then `S` is Gorenstein relative to `k`. -/
theorem isGorenstein_of_isRelativelyGorenstein (homS homR : Cᵒᵖ ⥤ C ⥤ C)
    {S R k : C} [(homR.obj (Opposite.op k)).CommShift A]
    (adjIso : (homR.obj (Opposite.op k)).obj ((homS.obj (Opposite.op R)).obj S) ≅
      (homS.obj (Opposite.op k)).obj S)
    (hSR : IsRelativelyGorenstein A homS S R)
    (hR : IsGorenstein A homR R k) :
    IsGorenstein A homS S k := by
  obtain ⟨c, hc⟩ := hSR
  obtain ⟨b, hb⟩ := hR
  exact ⟨b + c, isGorensteinOfShift_of_isRelativelyGorensteinOfShift homS homR adjIso hc hb⟩

end AscentDescentMonoid

section AscentDescentGroup

variable {C : Type*} [Category* C] {A : Type*} [AddGroup A] [HasShift C A]

/-- Relative Gorenstein shift ascent over an additive group `A`: if `homR.obj (Opposite.op k)`
commutes with the `A`-shift, `S` is relatively Gorenstein over `R` of shift `c`, and `S` is
Gorenstein relative to `k` of shift `b + c`, then `R` is relatively Gorenstein (and Gorenstein)
over `k` of shift `b`. -/
theorem isRelativelyGorensteinOfShift_of_isGorensteinOfShift (homS homR : Cᵒᵖ ⥤ C ⥤ C)
    {S R k : C} {b c : A} [(homR.obj (Opposite.op k)).CommShift A]
    (adjIso : (homR.obj (Opposite.op k)).obj ((homS.obj (Opposite.op R)).obj S) ≅
      (homS.obj (Opposite.op k)).obj S)
    (hSR : IsRelativelyGorensteinOfShift homS S R c)
    (hS : IsGorensteinOfShift homS S k (b + c)) :
    IsRelativelyGorensteinOfShift homR R k b := by
  let eHom := relGorensteinShiftIso homS homR adjIso hSR.iso
  have eShift : ((homR.obj (Opposite.op k)).obj R)⟦c⟧ ≅ (k⟦b⟧)⟦c⟧ :=
    eHom.symm ≪≫ hS.iso ≪≫ (shiftFunctorAdd C b c).app k
  exact ⟨(shiftShiftNeg ((homR.obj (Opposite.op k)).obj R) c).symm ≪≫
    (shiftFunctor C (-c)).mapIso eShift ≪≫ shiftShiftNeg (k⟦b⟧) c⟩

/-- Relative Gorenstein shift equivalence over an additive group `A`: when
`homR.obj (Opposite.op k)` commutes with the `A`-shift and `S` is relatively Gorenstein over `R` of
shift `c`, `R` is Gorenstein relative to `k` of shift `b` if and only if `S` is Gorenstein relative
to `k` of shift `b + c`. -/
theorem isGorensteinOfShift_iff_of_isRelativelyGorensteinOfShift (homS homR : Cᵒᵖ ⥤ C ⥤ C)
    {S R k : C} {b c : A} [(homR.obj (Opposite.op k)).CommShift A]
    (adjIso : (homR.obj (Opposite.op k)).obj ((homS.obj (Opposite.op R)).obj S) ≅
      (homS.obj (Opposite.op k)).obj S)
    (hSR : IsRelativelyGorensteinOfShift homS S R c) :
    IsGorensteinOfShift homR R k b ↔ IsGorensteinOfShift homS S k (b + c) :=
  ⟨isGorensteinOfShift_of_isRelativelyGorensteinOfShift homS homR adjIso hSR,
    isRelativelyGorensteinOfShift_of_isGorensteinOfShift homS homR adjIso hSR⟩

/-- Subtraction form of relative Gorenstein shift equivalence over an additive group `A`: when
`homR.obj (Opposite.op k)` commutes with the `A`-shift and `S` is relatively Gorenstein over `R` of
shift `c`, `S` is Gorenstein relative to `k` of shift `a` if and only if `R` is Gorenstein relative
to `k` of shift `a - c`. -/
theorem isGorensteinOfShift_sub_iff_of_isRelativelyGorensteinOfShift (homS homR : Cᵒᵖ ⥤ C ⥤ C)
    {S R k : C} {a c : A} [(homR.obj (Opposite.op k)).CommShift A]
    (adjIso : (homR.obj (Opposite.op k)).obj ((homS.obj (Opposite.op R)).obj S) ≅
      (homS.obj (Opposite.op k)).obj S)
    (hSR : IsRelativelyGorensteinOfShift homS S R c) :
    IsGorensteinOfShift homS S k a ↔ IsGorensteinOfShift homR R k (a - c) := by
  rw [isGorensteinOfShift_iff_of_isRelativelyGorensteinOfShift homS homR adjIso hSR,
    sub_add_cancel]

/-- Ascent and descent of the unindexed Gorenstein property over an additive group `A`: when
`homR.obj (Opposite.op k)` commutes with the `A`-shift and `S` is relatively Gorenstein over `R` of
shift `c`, `R` is Gorenstein relative to `k` if and only if `S` is Gorenstein relative to `k`. -/
theorem isGorenstein_iff_of_isRelativelyGorensteinOfShift (homS homR : Cᵒᵖ ⥤ C ⥤ C)
    {S R k : C} {c : A} [(homR.obj (Opposite.op k)).CommShift A]
    (adjIso : (homR.obj (Opposite.op k)).obj ((homS.obj (Opposite.op R)).obj S) ≅
      (homS.obj (Opposite.op k)).obj S)
    (hSR : IsRelativelyGorensteinOfShift homS S R c) :
    IsGorenstein A homR R k ↔ IsGorenstein A homS S k :=
  ⟨fun ⟨b, hb⟩ ↦ ⟨b + c,
    (isGorensteinOfShift_iff_of_isRelativelyGorensteinOfShift homS homR adjIso hSR).mp hb⟩,
    fun ⟨a, ha⟩ ↦ ⟨a - c,
      (isGorensteinOfShift_sub_iff_of_isRelativelyGorensteinOfShift
        homS homR adjIso hSR).mp ha⟩⟩

end AscentDescentGroup

end PaperLib.CategoryTheory
