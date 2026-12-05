module

public import PaperLib.CategoryTheory.Linear.Graded.ShiftClosure
public import Mathlib.CategoryTheory.Idempotents.Biproducts
public import TauCeti.CategoryTheory.Linear.Karoubi
public import TauCeti.CategoryTheory.Linear.Mat

import Mathlib.Algebra.Category.ModuleCat.Biproducts
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct

/-!
# Pure Graded Motives, Tate Twists, and Manin's Identity Principle

For a semiring `R` and an internally `ℤ`-graded `R`-linear preadditive category `C`
(`PaperLib.CategoryTheory.GradedLinear R ℤ C`), restricting `GradedShiftClosure ℤ C` to
degree-`0` morphisms and taking the Karoubi envelope yields Grothendieck's pure motives
`PureMotive R C`:

1. **Degree-zero slices, effective/pure motives, and Tate twists**: `DegreeZeroSlice R ι C` over any
   `[Semiring R]` and `[AddMonoid ι]` (via `GradedLinear.neg_mem_homPiece`), `inclusion`,
   `mapGraded`, `EffectiveMotive`, `PureMotive`, `ofObjShift`, `ofObj`, and `tateTwist`.
2. **Effective embedding and Tate twist autoequivalences**: fully faithful `R`-linear
   `fromEffective`, `tateTwistZeroIso`, `tateTwistCompIso`, `tateTwistEquivalence`,
   `homOfObjShiftTateTwistLinearEquiv`, and `[Nontrivial R]` witnesses on `ModuleCat R`.
3. **Retract-biproduct spans and Manin's identity principle**: `InRetractBiproductSpan G`, closure
   properties, vanishing and isomorphism criteria (`eq_zero_iff`, `isIso_iff`), `Karoubi (Mat_ A)`
   specialization, and positive/negative witnesses on `ModuleCat ℤ`.
4. **Additive pure motives and split Tate rank uniqueness**: `AdditivePureMotive R C`,
   `dualBasisBiproductIso`, and split Tate rank uniqueness (`card_fiber_eq_of_biproduct_iso`,
   `card_eq_of_biproduct_iso`) over `[CommRing R] [Nontrivial R]`.

## Main declarations

* `DegreeZeroSlice`, `DegreeZeroSlice.inclusion`, `DegreeZeroSlice.mapGraded`, `EffectiveMotive`,
  `PureMotive`, `PureMotive.ofObjShift`, `PureMotive.ofObj`, `PureMotive.fromEffective`
* `PureMotive.tateTwist`, `PureMotive.tateTwistZeroIso`, `PureMotive.tateTwistCompIso`,
  `PureMotive.tateTwistEquivalence`, `PureMotive.homOfObjShiftTateTwistLinearEquiv`
* `InRetractBiproductSpan`, `InRetractBiproductSpan.eq_zero_iff`,
  `InRetractBiproductSpan.isIso_iff`, `inRetractBiproductSpan_karoubi_mat`
* `AdditivePureMotive`, `AdditivePureMotive.ofObjShift`, `AdditivePureMotive.tateTwist`,
  `AdditivePureMotive.dualBasisBiproductIso`,
  `AdditivePureMotive.card_fiber_eq_of_biproduct_iso`,
  `AdditivePureMotive.card_eq_of_biproduct_iso`
-/

@[expose] public section

open scoped DirectSum BigOperators

namespace CategoryTheory

open Limits Idempotents
open PaperLib.CategoryTheory (GradedLinear GradedShiftClosure moduleCatTrivialGradedLinear)

universe w v v' u u'

/-! ### Part 1: Degree-Zero Wide Subcategories, Effective Motives, Pure Motives, and Tate Twists -/

/-- The degree-zero wide subcategory `D⁰` of an internally `ι`-graded `R`-linear category `C`,
with objects of `C` and degree-`0` morphisms `GradedLinear.GrHom R ι X.obj Y.obj 0`. -/
@[ext]
structure DegreeZeroSlice (R : Type w) (ι : Type) (C : Type u) where
  /-- The underlying object in `C`. -/
  obj : C

namespace DegreeZeroSlice

section CategoryAndLinear

variable {R : Type w} [Semiring R] {ι : Type} [DecidableEq ι] [AddMonoid ι]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [GradedLinear R ι C]

/-- Morphisms in `DegreeZeroSlice R ι C` are homogeneous degree-`0` morphisms in `C`. -/
instance instCategory : Category.{v} (DegreeZeroSlice R ι C) where
  Hom X Y := GradedLinear.GrHom R ι X.obj Y.obj 0
  id X := ⟨𝟙 X.obj, GradedLinear.id_mem_homPiece X.obj⟩
  comp f g := ⟨f.1 ≫ g.1, by simpa using GradedLinear.comp_mem_homPiece f.2 g.2⟩

/-- Morphism extensionality in `DegreeZeroSlice R ι C`. -/
@[ext] theorem hom_ext {X Y : DegreeZeroSlice R ι C} {f g : X ⟶ Y} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

/-- Hom abelian group in `DegreeZeroSlice R ι C` over any semiring `R` via `neg_mem_homPiece`. -/
instance instAddCommGroupHom (X Y : DegreeZeroSlice R ι C) : AddCommGroup (X ⟶ Y) where
  add f g := ⟨f.1 + g.1, GradedLinear.add_mem_homPiece f.2 g.2⟩
  zero := ⟨0, GradedLinear.zero_mem_homPiece X.obj Y.obj 0⟩
  neg f := ⟨-f.1, GradedLinear.neg_mem_homPiece f.2⟩
  sub f g := ⟨f.1 - g.1, GradedLinear.sub_mem_homPiece f.2 g.2⟩
  nsmul n f := ⟨n • f.1, nsmul_mem f.2 n⟩
  zsmul n f := ⟨n • f.1, GradedLinear.zsmul_mem_homPiece n f.2⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := Subtype.ext (zero_smul ℕ _)
  nsmul_succ n f := Subtype.ext (succ_nsmul f.1 n)
  zsmul_zero' _ := Subtype.ext (zero_smul ℤ _)
  zsmul_succ' n f := Subtype.ext (SubNegMonoid.zsmul_succ' n f.1)
  zsmul_neg' n f := Subtype.ext (SubNegMonoid.zsmul_neg' n f.1)

/-- `DegreeZeroSlice R ι C` is a preadditive category over any semiring `R`. -/
instance instPreadditive : Preadditive (DegreeZeroSlice R ι C) where
  add_comp X Y Z f f' g := Subtype.ext (Preadditive.add_comp X.obj Y.obj Z.obj f.1 f'.1 g.1)
  comp_add X Y Z f g g' := Subtype.ext (Preadditive.comp_add X.obj Y.obj Z.obj f.1 g.1 g'.1)

/-- `R`-module structure on `X ⟶ Y` in `DegreeZeroSlice R ι C`. -/
instance instModuleHom (X Y : DegreeZeroSlice R ι C) : Module R (X ⟶ Y) :=
  inferInstanceAs (Module R (GradedLinear.homPiece R ι X.obj Y.obj 0))

/-- `DegreeZeroSlice R ι C` is an `R`-linear category over any semiring `R`. -/
instance instLinear : Linear R (DegreeZeroSlice R ι C) where
  smul_comp X Y Z r f g := Subtype.ext (Linear.smul_comp X.obj Y.obj Z.obj r f.1 g.1)
  comp_smul X Y Z f r g := Subtype.ext (Linear.comp_smul X.obj Y.obj Z.obj f.1 r g.1)

variable (R ι C) in
/-- The wide subcategory inclusion functor `DegreeZeroSlice R ι C ⥤ C`. -/
def inclusion : DegreeZeroSlice R ι C ⥤ C where
  obj X := X.obj
  map f := f.1

/-- Structural unfolding of `DegreeZeroSlice.inclusion`. -/
theorem inclusion_def : inclusion R ι C = { obj := fun X ↦ X.obj, map := fun f ↦ f.1 } := rfl

/-- Object action of `DegreeZeroSlice.inclusion`. -/
@[simp, grind =]
theorem inclusion_obj (X : DegreeZeroSlice R ι C) : (inclusion R ι C).obj X = X.obj := rfl

/-- Morphism action of `DegreeZeroSlice.inclusion`. -/
@[simp, grind =]
theorem inclusion_map {X Y : DegreeZeroSlice R ι C} (f : X ⟶ Y) :
    (inclusion R ι C).map f = f.1 := rfl

/-- `DegreeZeroSlice.inclusion` is faithful. -/
instance instFaithfulInclusion : (inclusion R ι C).Faithful where map_injective h := Subtype.ext h

/-- `DegreeZeroSlice.inclusion` is additive. -/
instance instAdditiveInclusion : (inclusion R ι C).Additive where map_add := rfl

/-- `DegreeZeroSlice.inclusion` is `R`-linear. -/
instance instLinearInclusion : (inclusion R ι C).Linear R where map_smul _ _ := rfl

end CategoryAndLinear

section MapGraded

variable (R : Type w) [Semiring R] (ι : Type) [DecidableEq ι] [AddMonoid ι]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [GradedLinear R ι C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear R D] [GradedLinear R ι D]

/-- An `ι`-graded `R`-linear functor `F : C ⥤ D` restricts to an `R`-linear functor between
degree-zero slices. -/
def mapGraded (F : C ⥤ D) [F.Additive] [F.Linear R]
    [PaperLib.CategoryTheory.Functor.IsGradedLinear F R ι] :
    DegreeZeroSlice R ι C ⥤ DegreeZeroSlice R ι D where
  obj X := ⟨F.obj X.obj⟩
  map f := ⟨F.map f.1, PaperLib.CategoryTheory.Functor.IsGradedLinear.map_mem (F := F) f.2⟩
  map_id X := Subtype.ext (F.map_id X.obj)
  map_comp f g := Subtype.ext (F.map_comp f.1 g.1)

/-- Structural unfolding of `DegreeZeroSlice.mapGraded`. -/
theorem mapGraded_def (F : C ⥤ D) [F.Additive] [F.Linear R]
    [PaperLib.CategoryTheory.Functor.IsGradedLinear F R ι] :
    mapGraded R ι F =
      { obj := fun X ↦ ⟨F.obj X.obj⟩
        map := fun f ↦
          ⟨F.map f.1, PaperLib.CategoryTheory.Functor.IsGradedLinear.map_mem (F := F) f.2⟩
        map_id := fun X ↦ Subtype.ext (F.map_id X.obj)
        map_comp := fun f g ↦ Subtype.ext (F.map_comp f.1 g.1) } := rfl

/-- Object action of `DegreeZeroSlice.mapGraded`. -/
@[simp, grind =] theorem mapGraded_obj (F : C ⥤ D) [F.Additive] [F.Linear R]
    [PaperLib.CategoryTheory.Functor.IsGradedLinear F R ι] (X : DegreeZeroSlice R ι C) :
    (mapGraded R ι F).obj X = ⟨F.obj X.obj⟩ := rfl

/-- Underlying morphism of `(DegreeZeroSlice.mapGraded R ι F).map f`. -/
@[simp, grind =] theorem mapGraded_map_val (F : C ⥤ D) [F.Additive] [F.Linear R]
    [PaperLib.CategoryTheory.Functor.IsGradedLinear F R ι] {X Y : DegreeZeroSlice R ι C}
    (f : X ⟶ Y) :
    (((mapGraded R ι F).map f).1 : F.obj X.obj ⟶ F.obj Y.obj) = F.map f.1 := rfl

/-- Compatibility of `DegreeZeroSlice.mapGraded` with `DegreeZeroSlice.inclusion` on morphisms. -/
@[grind =] theorem inclusion_map_mapGraded_map (F : C ⥤ D) [F.Additive] [F.Linear R]
    [PaperLib.CategoryTheory.Functor.IsGradedLinear F R ι] {X Y : DegreeZeroSlice R ι C}
    (f : X ⟶ Y) :
    (inclusion R ι D).map ((mapGraded R ι F).map f) = F.map ((inclusion R ι C).map f) := rfl

/-- `DegreeZeroSlice.mapGraded` preserves addition of morphisms. -/
instance instAdditiveMapGraded (F : C ⥤ D) [F.Additive] [F.Linear R]
    [PaperLib.CategoryTheory.Functor.IsGradedLinear F R ι] :
    (mapGraded R ι F).Additive where
  map_add {X Y f g} := Subtype.ext (F.map_add (X := X.obj) (Y := Y.obj) (f := f.1) (g := g.1))

/-- `DegreeZeroSlice.mapGraded` is `R`-linear. -/
instance instLinearMapGraded (F : C ⥤ D) [F.Additive] [F.Linear R]
    [PaperLib.CategoryTheory.Functor.IsGradedLinear F R ι] :
    (mapGraded R ι F).Linear R where
  map_smul {X Y} f r := Subtype.ext (F.map_smul (X := X.obj) (Y := Y.obj) r f.1)

/-- `DegreeZeroSlice.mapGraded` preserves faithfulness. -/
instance instFaithfulMapGraded (F : C ⥤ D) [F.Additive] [F.Linear R]
    [PaperLib.CategoryTheory.Functor.IsGradedLinear F R ι] [F.Faithful] :
    (mapGraded R ι F).Faithful where
  map_injective h := Subtype.ext (F.map_injective (congrArg Subtype.val h))

end MapGraded

end DegreeZeroSlice

/-- The category of effective graded motives `Kar(C⁰)` of `C`. -/
abbrev EffectiveMotive (R : Type w) [Semiring R] (ι : Type) [DecidableEq ι] [AddMonoid ι]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear R C] [GradedLinear R ι C] :
    Type (max u v) := Idempotents.Karoubi (DegreeZeroSlice R ι C)

/-- The `ℤ`-graded specialization `Kar(C⁰)` of `EffectiveMotive`. -/
abbrev EffectiveMotiveInt (R : Type w) [Semiring R] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear R C] [GradedLinear R ℤ C] : Type (max u v) := EffectiveMotive R ℤ C

/-- The category of pure `ℤ`-graded motives `Kar((C[ℤ])⁰)` of `C`. -/
abbrev PureMotive (R : Type w) [Semiring R] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear R C] [GradedLinear R ℤ C] : Type (max u v) :=
  Idempotents.Karoubi (DegreeZeroSlice R ℤ (GradedShiftClosure ℤ C))

namespace PureMotive

section BasicAndTwists

/-- Degree-`0` membership in `GradedShiftClosure ℤ C` depends only on `b - a`. -/
theorem mem_homPiece_zero_of_sub_eq {R : Type w} [Semiring R]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [GradedLinear R ℤ C]
    {X Y : C} (a b c d : ℤ) {u : X ⟶ Y}
    (hu : (u : (⟨X, a⟩ : GradedShiftClosure ℤ C) ⟶ ⟨Y, b⟩) ∈
      GradedLinear.homPiece R ℤ (⟨X, a⟩ : GradedShiftClosure ℤ C) ⟨Y, b⟩ 0) (h : d - c = b - a) :
    (u : (⟨X, c⟩ : GradedShiftClosure ℤ C) ⟶ ⟨Y, d⟩) ∈
      GradedLinear.homPiece R ℤ (⟨X, c⟩ : GradedShiftClosure ℤ C) ⟨Y, d⟩ 0 :=
  GradedShiftClosure.mem_homPiece_iff.mpr (by
    rw [show 0 + (d - c) = 0 + (b - a) by omega]
    exact GradedShiftClosure.mem_homPiece_iff.mp hu)

variable (R : Type w) [Semiring R]
  (C : Type u) [Category.{v} C] [Preadditive C] [Linear R C] [GradedLinear R ℤ C]

/-- The shifted geometric pure motive `𝔥(X)(m) := ((X, m), 𝟙 X)` in `PureMotive R C`. -/
def ofObjShift (X : C) (m : ℤ) : PureMotive R C :=
  (toKaroubi (DegreeZeroSlice R ℤ (GradedShiftClosure ℤ C))).obj ⟨⟨X, m⟩⟩

/-- Structural unfolding of `PureMotive.ofObjShift`. -/
theorem ofObjShift_def (X : C) (m : ℤ) : ofObjShift R C X m =
    (toKaroubi (DegreeZeroSlice R ℤ (GradedShiftClosure ℤ C))).obj ⟨⟨X, m⟩⟩ := rfl

/-- Underlying object of `PureMotive.ofObjShift R C X m`. -/
@[simp, grind =] theorem ofObjShift_X (X : C) (m : ℤ) : (ofObjShift R C X m).X = ⟨⟨X, m⟩⟩ := rfl

/-- Underlying idempotent of `PureMotive.ofObjShift R C X m`. -/
@[simp, grind =] theorem ofObjShift_p (X : C) (m : ℤ) :
    (ofObjShift R C X m).p = 𝟙 (⟨⟨X, m⟩⟩ : DegreeZeroSlice R ℤ (GradedShiftClosure ℤ C)) := rfl

/-- The unshifted geometric pure motive `𝔥(X) := 𝔥(X)(0)` in `PureMotive R C`. -/
def ofObj (X : C) : PureMotive R C := ofObjShift R C X 0

/-- Structural unfolding of `PureMotive.ofObj`. -/
theorem ofObj_def (X : C) : ofObj R C X = ofObjShift R C X 0 := rfl

/-- Underlying object of `PureMotive.ofObj R C X`. -/
@[simp, grind =] theorem ofObj_X (X : C) : (ofObj R C X).X = ⟨⟨X, 0⟩⟩ := rfl

/-- Underlying idempotent of `PureMotive.ofObj R C X`. -/
@[simp, grind =] theorem ofObj_p (X : C) :
    (ofObj R C X).p = 𝟙 (⟨⟨X, 0⟩⟩ : DegreeZeroSlice R ℤ (GradedShiftClosure ℤ C)) := rfl

/-- Underlying composition equality `P.p.1 ≫ P.p.1 = P.p.1` in `Karoubi (DegreeZeroSlice ...)`. -/
theorem karoubi_idem_val {ι : Type} [DecidableEq ι] [AddMonoid ι] {D : Type u} [Category.{v} D]
    [Preadditive D] [Linear R D] [GradedLinear R ι D] (P : Karoubi (DegreeZeroSlice R ι D)) :
    (P.p.1 : P.X.obj ⟶ P.X.obj) ≫ P.p.1 = P.p.1 := congrArg Subtype.val P.idem

/-- Underlying absorption `P.p.1 ≫ f.f.1 ≫ Q.p.1 = f.f.1` in `Karoubi (DegreeZeroSlice ...)`. -/
theorem karoubi_comm_val {ι : Type} [DecidableEq ι] [AddMonoid ι] {D : Type u} [Category.{v} D]
    [Preadditive D] [Linear R D] [GradedLinear R ι D] {P Q : Karoubi (DegreeZeroSlice R ι D)}
    (f : P ⟶ Q) : (P.p.1 : P.X.obj ⟶ P.X.obj) ≫ f.f.1 ≫ Q.p.1 = f.f.1 :=
  congrArg Subtype.val f.comm

/-- A degree-`0` morphism in `C` is degree-`0` at shift `0` in `GradedShiftClosure ℤ C`. -/
theorem mem_homPiece_shift_zero {X Y : C} {u : X ⟶ Y} (hu : u ∈ GradedLinear.homPiece R ℤ X Y 0) :
    (u : (⟨X, 0⟩ : GradedShiftClosure ℤ C) ⟶ ⟨Y, 0⟩) ∈
      GradedLinear.homPiece R ℤ (⟨X, 0⟩ : GradedShiftClosure ℤ C) ⟨Y, 0⟩ 0 := by
  rw [GradedShiftClosure.mem_homPiece_iff, sub_self, add_zero]; exact hu

/-- The canonical embedding `ι_eff : EffectiveMotive R ℤ C ⥤ PureMotive R C` sending `(X, p)` to
`((X, 0), p)`. -/
def fromEffective : EffectiveMotive R ℤ C ⥤ PureMotive R C where
  obj M :=
    { X := ⟨⟨M.X.obj, 0⟩⟩
      p := ⟨M.p.1, mem_homPiece_shift_zero R C M.p.2⟩
      idem := Subtype.ext (karoubi_idem_val R M) }
  map f :=
    { f := ⟨f.f.1, mem_homPiece_shift_zero R C f.f.2⟩
      comm := Subtype.ext (karoubi_comm_val R f) }

/-- Structural unfolding of `PureMotive.fromEffective` on objects. -/
theorem fromEffective_def (M : EffectiveMotive R ℤ C) :
    ((fromEffective R C).obj M).X = ⟨⟨M.X.obj, 0⟩⟩ ∧
      (((fromEffective R C).obj M).p.1 : M.X.obj ⟶ M.X.obj) = M.p.1 := ⟨rfl, rfl⟩

/-- Underlying object of `(PureMotive.fromEffective R C).obj M`. -/
@[simp, grind =] theorem fromEffective_obj_X (M : EffectiveMotive R ℤ C) :
    ((fromEffective R C).obj M).X = ⟨⟨M.X.obj, 0⟩⟩ := rfl

/-- Underlying idempotent morphism of `(PureMotive.fromEffective R C).obj M`. -/
@[simp, grind =] theorem fromEffective_obj_p_val (M : EffectiveMotive R ℤ C) :
    (((fromEffective R C).obj M).p.1 : M.X.obj ⟶ M.X.obj) = M.p.1 := rfl

/-- Underlying morphism of `(PureMotive.fromEffective R C).map f`. -/
@[simp, grind =] theorem fromEffective_map_f_val {M N : EffectiveMotive R ℤ C} (f : M ⟶ N) :
    (((fromEffective R C).map f).f.1 : M.X.obj ⟶ N.X.obj) = f.f.1 := rfl

/-- `PureMotive.fromEffective` is additive. -/
instance instAdditiveFromEffective : (fromEffective R C).Additive where map_add := rfl

/-- `PureMotive.fromEffective` is `R`-linear. -/
instance instLinearFromEffective : (fromEffective R C).Linear R where map_smul _ _ := rfl

/-- Explicit witness that `PureMotive.fromEffective R C` is fully faithful. -/
def fullyFaithfulFromEffective : (fromEffective R C).FullyFaithful where
  preimage {M N} g :=
    { f := ⟨(g.f.1 : M.X.obj ⟶ N.X.obj), by
        have hg : (g.f.1 : M.X.obj ⟶ N.X.obj) ∈
            GradedLinear.homPiece R ℤ M.X.obj N.X.obj (0 + ((0 : ℤ) - 0)) :=
          GradedShiftClosure.mem_homPiece_iff.mp g.f.2
        rwa [sub_self, add_zero] at hg⟩
      comm := Subtype.ext (karoubi_comm_val R g) }
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- `PureMotive.fromEffective` is full. -/
instance instFullFromEffective : (fromEffective R C).Full := (fullyFaithfulFromEffective R C).full

/-- `PureMotive.fromEffective` is faithful. -/
instance instFaithfulFromEffective : (fromEffective R C).Faithful :=
  (fullyFaithfulFromEffective R C).faithful

/-- The `r`-th Tate twist functor `(-)(r) : PureMotive R C ⥤ PureMotive R C`, sending `((X, m), p)`
to `((X, m + r), p)` and acting identically on underlying morphisms in `C`. -/
def tateTwist (r : ℤ) : PureMotive R C ⥤ PureMotive R C where
  obj M :=
    { X := ⟨⟨M.X.obj.obj, M.X.obj.shift + r⟩⟩
      p := ⟨M.p.1, mem_homPiece_zero_of_sub_eq M.X.obj.shift M.X.obj.shift
        (M.X.obj.shift + r) (M.X.obj.shift + r) M.p.2 (by omega)⟩
      idem := Subtype.ext (karoubi_idem_val R M) }
  map {M N} f :=
    { f := ⟨f.f.1, mem_homPiece_zero_of_sub_eq M.X.obj.shift N.X.obj.shift
        (M.X.obj.shift + r) (N.X.obj.shift + r) f.f.2 (by omega)⟩
      comm := Subtype.ext (karoubi_comm_val R f) }

/-- Structural unfolding of `PureMotive.tateTwist` on objects. -/
theorem tateTwist_def (r : ℤ) (M : PureMotive R C) :
    ((tateTwist R C r).obj M).X = ⟨⟨M.X.obj.obj, M.X.obj.shift + r⟩⟩ ∧
      (((tateTwist R C r).obj M).p.1 : M.X.obj.obj ⟶ M.X.obj.obj) = M.p.1 := ⟨rfl, rfl⟩

/-- Underlying object of `(PureMotive.tateTwist R C r).obj M`. -/
@[simp, grind =] theorem tateTwist_obj_X (r : ℤ) (M : PureMotive R C) :
    ((tateTwist R C r).obj M).X = ⟨⟨M.X.obj.obj, M.X.obj.shift + r⟩⟩ := rfl

/-- Underlying idempotent morphism of `(PureMotive.tateTwist R C r).obj M`. -/
@[simp, grind =] theorem tateTwist_obj_p_val (r : ℤ) (M : PureMotive R C) :
    (((tateTwist R C r).obj M).p.1 : M.X.obj.obj ⟶ M.X.obj.obj) = M.p.1 := rfl

/-- Underlying morphism of `(PureMotive.tateTwist R C r).map f`. -/
@[simp, grind =] theorem tateTwist_map_f_val (r : ℤ) {M N : PureMotive R C} (f : M ⟶ N) :
    (((tateTwist R C r).map f).f.1 : M.X.obj.obj ⟶ N.X.obj.obj) = f.f.1 := rfl

/-- `PureMotive.tateTwist R C r` is additive. -/
instance instAdditiveTateTwist (r : ℤ) : (tateTwist R C r).Additive where map_add := rfl

/-- `PureMotive.tateTwist R C r` is `R`-linear. -/
instance instLinearTateTwist (r : ℤ) : (tateTwist R C r).Linear R where map_smul _ _ := rfl

/-- Triple-composition idempotence of the underlying morphism `M.p.1` of `M : PureMotive R C`. -/
theorem p_val_comp_p_val_comp_p_val (M : PureMotive R C) :
    (M.p.1 : M.X.obj.obj ⟶ M.X.obj.obj) ≫ M.p.1 ≫ M.p.1 = M.p.1 := by
  rw [karoubi_idem_val R M, karoubi_idem_val R M]

/-- Natural isomorphism `(-)(0) ≅ 𝟭 (PureMotive R C)` with underlying component `M.p`. -/
def tateTwistZeroIso : tateTwist R C 0 ≅ 𝟭 (PureMotive R C) :=
  NatIso.ofComponents
    (fun M ↦
      { hom := { f := ⟨(M.p.1 : M.X.obj.obj ⟶ M.X.obj.obj),
                   mem_homPiece_zero_of_sub_eq M.X.obj.shift M.X.obj.shift
                     (M.X.obj.shift + 0) M.X.obj.shift M.p.2 (by omega)⟩
                 comm := Subtype.ext (p_val_comp_p_val_comp_p_val R C M) }
        inv := { f := ⟨(M.p.1 : M.X.obj.obj ⟶ M.X.obj.obj),
                   mem_homPiece_zero_of_sub_eq M.X.obj.shift M.X.obj.shift
                     M.X.obj.shift (M.X.obj.shift + 0) M.p.2 (by omega)⟩
                 comm := Subtype.ext (p_val_comp_p_val_comp_p_val R C M) }
        hom_inv_id := Karoubi.hom_ext _ _ (Subtype.ext (karoubi_idem_val R M))
        inv_hom_id := Karoubi.hom_ext _ _ (Subtype.ext (karoubi_idem_val R M)) })
    (fun f ↦ Karoubi.hom_ext _ _ (Subtype.ext
      ((congrArg Subtype.val (Karoubi.comp_p f)).trans
        (congrArg Subtype.val (Karoubi.p_comp f)).symm)))

/-- Underlying morphism of `(tateTwistZeroIso R C).hom.app M`. -/
@[simp, grind =] theorem tateTwistZeroIso_hom_app_f_val (M : PureMotive R C) :
    (((tateTwistZeroIso R C).hom.app M).f.1 : M.X.obj.obj ⟶ M.X.obj.obj) = M.p.1 := rfl

/-- Underlying morphism of `(tateTwistZeroIso R C).inv.app M`. -/
@[simp, grind =] theorem tateTwistZeroIso_inv_app_f_val (M : PureMotive R C) :
    (((tateTwistZeroIso R C).inv.app M).f.1 : M.X.obj.obj ⟶ M.X.obj.obj) = M.p.1 := rfl

/-- Natural isomorphism `(-)(r) ⋙ (-)(s) ≅ (-)(r + s)` on `PureMotive R C`. -/
def tateTwistCompIso (r s : ℤ) :
    tateTwist R C r ⋙ tateTwist R C s ≅ tateTwist R C (r + s) :=
  NatIso.ofComponents
    (fun M ↦
      { hom := { f := ⟨(M.p.1 : M.X.obj.obj ⟶ M.X.obj.obj),
                   mem_homPiece_zero_of_sub_eq M.X.obj.shift M.X.obj.shift
                     ((M.X.obj.shift + r) + s) (M.X.obj.shift + (r + s)) M.p.2 (by omega)⟩
                 comm := Subtype.ext (p_val_comp_p_val_comp_p_val R C M) }
        inv := { f := ⟨(M.p.1 : M.X.obj.obj ⟶ M.X.obj.obj),
                   mem_homPiece_zero_of_sub_eq M.X.obj.shift M.X.obj.shift
                     (M.X.obj.shift + (r + s)) ((M.X.obj.shift + r) + s) M.p.2 (by omega)⟩
                 comm := Subtype.ext (p_val_comp_p_val_comp_p_val R C M) }
        hom_inv_id := Karoubi.hom_ext _ _ (Subtype.ext (karoubi_idem_val R M))
        inv_hom_id := Karoubi.hom_ext _ _ (Subtype.ext (karoubi_idem_val R M)) })
    (fun f ↦ Karoubi.hom_ext _ _ (Subtype.ext
      ((congrArg Subtype.val (Karoubi.comp_p f)).trans
        (congrArg Subtype.val (Karoubi.p_comp f)).symm)))

/-- Underlying morphism of `(tateTwistCompIso R C r s).hom.app M`. -/
@[simp, grind =] theorem tateTwistCompIso_hom_app_f_val (r s : ℤ) (M : PureMotive R C) :
    (((tateTwistCompIso R C r s).hom.app M).f.1 : M.X.obj.obj ⟶ M.X.obj.obj) = M.p.1 := rfl

/-- Underlying morphism of `(tateTwistCompIso R C r s).inv.app M`. -/
@[simp, grind =] theorem tateTwistCompIso_inv_app_f_val (r s : ℤ) (M : PureMotive R C) :
    (((tateTwistCompIso R C r s).inv.app M).f.1 : M.X.obj.obj ⟶ M.X.obj.obj) = M.p.1 := rfl

/-- The `r`-th Tate twist `R`-linear self-equivalence of `PureMotive R C`. -/
def tateTwistEquivalence (r : ℤ) : PureMotive R C ≌ PureMotive R C :=
  Equivalence.mk (tateTwist R C r) (tateTwist R C (-r))
    ((tateTwistZeroIso R C).symm ≪≫ eqToIso (by rw [← add_neg_cancel r]) ≪≫
      (tateTwistCompIso R C r (-r)).symm)
    (tateTwistCompIso R C (-r) r ≪≫ eqToIso (by rw [neg_add_cancel r]) ≪≫ tateTwistZeroIso R C)

/-- Forward and inverse functors of `PureMotive.tateTwistEquivalence`. -/
theorem tateTwistEquivalence_def (r : ℤ) :
    (tateTwistEquivalence R C r).functor = tateTwist R C r ∧
      (tateTwistEquivalence R C r).inverse = tateTwist R C (-r) := ⟨rfl, rfl⟩

/-- Forward functor of `PureMotive.tateTwistEquivalence R C r`. -/
@[simp, grind =] theorem tateTwistEquivalence_functor (r : ℤ) :
    (tateTwistEquivalence R C r).functor = tateTwist R C r := rfl

/-- Inverse functor of `PureMotive.tateTwistEquivalence R C r`. -/
@[simp, grind =] theorem tateTwistEquivalence_inverse (r : ℤ) :
    (tateTwistEquivalence R C r).inverse = tateTwist R C (-r) := rfl

/-- Every Tate twist endofunctor `tateTwist R C r` is an equivalence of categories. -/
instance instIsEquivalenceTateTwist (r : ℤ) : (tateTwist R C r).IsEquivalence :=
  (tateTwistEquivalence R C r).isEquivalence_functor

/-- Canonical `R`-linear Hom equivalence
`Hom_{Mot(C)}(𝔥(U)(m), M(r)) ≃ₗ[R] Hom_{Mot(C)}(𝔥(U)(m - r), M)`. -/
def homOfObjShiftTateTwistLinearEquiv (M : PureMotive R C) (U : C) (r m : ℤ) :
    (ofObjShift R C U m ⟶ (tateTwist R C r).obj M) ≃ₗ[R]
      (ofObjShift R C U (m - r) ⟶ M) where
  toFun f :=
    { f := ⟨(f.f.1 : U ⟶ M.X.obj.obj), mem_homPiece_zero_of_sub_eq m (M.X.obj.shift + r)
        (m - r) M.X.obj.shift f.f.2 (by omega)⟩
      comm := Subtype.ext (karoubi_comm_val R f) }
  invFun g :=
    { f := ⟨(g.f.1 : U ⟶ M.X.obj.obj), mem_homPiece_zero_of_sub_eq (m - r) M.X.obj.shift
        m (M.X.obj.shift + r) g.f.2 (by omega)⟩
      comm := Subtype.ext (karoubi_comm_val R g) }
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Underlying morphism formula for `PureMotive.homOfObjShiftTateTwistLinearEquiv`. -/
@[simp, grind =] theorem homOfObjShiftTateTwistLinearEquiv_apply
    (M : PureMotive R C) (U : C) (r m : ℤ) (f : ofObjShift R C U m ⟶ (tateTwist R C r).obj M) :
    ((homOfObjShiftTateTwistLinearEquiv R C M U r m f).f.1 : U ⟶ M.X.obj.obj) = f.f.1 := rfl

/-- Underlying morphism formula for the inverse of
`PureMotive.homOfObjShiftTateTwistLinearEquiv`. -/
@[simp, grind =] theorem homOfObjShiftTateTwistLinearEquiv_symm_apply
    (M : PureMotive R C) (U : C) (r m : ℤ) (g : ofObjShift R C U (m - r) ⟶ M) :
    (((homOfObjShiftTateTwistLinearEquiv R C M U r m).symm g).f.1 : U ⟶ M.X.obj.obj) = g.f.1 := rfl

end BasicAndTwists

section Witnesses

variable (R : Type w) [CommRing R] [Nontrivial R]

attribute [local instance] moduleCatTrivialGradedLinear

/-- Over any nontrivial commutative ring `R` with the trivial `ℤ`-grading on `ModuleCat.{w} R`,
`PureMotive R (ModuleCat.{w} R)` has nonzero identity on `𝔥(R)(0)` while every morphism
`𝔥(R)(0) ⟶ 𝔥(R)(1)` vanishes. -/
theorem exists_nontrivial_pureMotive_and_hom_shift_eq_zero :
    (𝟙 (ofObjShift R (ModuleCat.{w} R) (ModuleCat.of R R) 0) ≠ 0) ∧
      ∀ f : ofObjShift R (ModuleCat.{w} R) (ModuleCat.of R R) 0 ⟶
          ofObjShift R (ModuleCat.{w} R) (ModuleCat.of R R) 1, f = 0 := by
  refine ⟨fun hid ↦ ?_, fun f ↦ ?_⟩
  · have hval : (𝟙 (ModuleCat.of R R) : ModuleCat.of R R ⟶ ModuleCat.of R R) = 0 :=
      congrArg Subtype.val (congrArg Karoubi.Hom.f hid)
    exact one_ne_zero (congrArg (fun g : ModuleCat.of R R ⟶ ModuleCat.of R R ↦ g.hom 1) hval)
  · ext
    have hf := f.f.2
    rw [GradedShiftClosure.mem_homPiece_iff, GradedLinear.mem_homPiece_ofTrivialInt_iff] at hf
    rcases hf with hdeg | hf0
    · change (0 : ℤ) + (1 - 0) = 0 at hdeg; omega
    · exact hf0

end Witnesses

end PureMotive

/-! ### Part 2: Retract-Biproduct Spans and Manin's Identity Principle -/

section RetractBiproductSpan

variable {M : Type u} [Category.{v} M] [Preadditive M]

/-- An object `X : M` lies in the retract-biproduct span of `G : ObjectProperty M` if `X` is a
retract of a finite biproduct `⨁ i : I, g i` of objects `g i` satisfying `G`. -/
def InRetractBiproductSpan (G : ObjectProperty M) : ObjectProperty M :=
  fun X ↦ ∃ (I : Type) (_ : Fintype I) (g : I → M) (_ : HasBiproduct g),
    (∀ i, G (g i)) ∧ Nonempty (Retract X (⨁ g))

/-- Structural unfolding of `InRetractBiproductSpan`. -/
theorem inRetractBiproductSpan_def (G : ObjectProperty M) : InRetractBiproductSpan G =
    fun X ↦ ∃ (I : Type) (_ : Fintype I) (g : I → M) (_ : HasBiproduct g),
      (∀ i, G (g i)) ∧ Nonempty (Retract X (⨁ g)) := rfl

/-- Membership characterization for `InRetractBiproductSpan G X`. -/
@[grind =] theorem inRetractBiproductSpan_iff (G : ObjectProperty M) (X : M) :
    InRetractBiproductSpan G X ↔ ∃ (I : Type) (_ : Fintype I) (g : I → M) (_ : HasBiproduct g),
      (∀ i, G (g i)) ∧ Nonempty (Retract X (⨁ g)) := Iff.rfl

/-- `InRetractBiproductSpan` is monotone in `G`. -/
theorem InRetractBiproductSpan.mono {G H : ObjectProperty M} (hGH : G ≤ H) :
    InRetractBiproductSpan G ≤ InRetractBiproductSpan H :=
  fun _ ⟨I, hI, g, hg, hGg, hr⟩ ↦ ⟨I, hI, g, hg, fun i ↦ hGH _ (hGg i), hr⟩

/-- `InRetractBiproductSpan G` is closed under retracts. -/
theorem InRetractBiproductSpan.of_retract {G : ObjectProperty M} {X Y : M}
    (r : Retract X Y) : InRetractBiproductSpan G Y → InRetractBiproductSpan G X
  | ⟨I, hI, g, hg, hGg, ⟨rY⟩⟩ => ⟨I, hI, g, hg, hGg, ⟨r.trans rY⟩⟩

/-- `InRetractBiproductSpan G` satisfies `ObjectProperty.IsStableUnderRetracts`. -/
instance instIsStableUnderRetractsInRetractBiproductSpan (G : ObjectProperty M) :
    (InRetractBiproductSpan G).IsStableUnderRetracts where
  of_retract r hY := hY.of_retract r

/-- `InRetractBiproductSpan G` is closed under isomorphisms. -/
theorem InRetractBiproductSpan.of_iso {G : ObjectProperty M} {X Y : M}
    (e : X ≅ Y) (hX : InRetractBiproductSpan G X) : InRetractBiproductSpan G Y :=
  hX.of_retract e.symm.retract

/-- Every object satisfying `G` lies in `InRetractBiproductSpan G`. -/
theorem InRetractBiproductSpan.of_prop {G : ObjectProperty M} {X : M} (hX : G X) :
    InRetractBiproductSpan G X :=
  ⟨Fin 1, inferInstance, fun _ ↦ X, inferInstance, fun _ ↦ hX,
    ⟨{ i := biproduct.ι (fun _ : Fin 1 ↦ X) 0, r := biproduct.π _ 0 }⟩⟩

/-- When `M` has finite biproducts, every zero object lies in `InRetractBiproductSpan G`. -/
theorem InRetractBiproductSpan.of_isZero [HasFiniteBiproducts M] (G : ObjectProperty M) {Z : M}
    (hZ : IsZero Z) : InRetractBiproductSpan G Z := by
  let g : Fin 0 → M := fun i ↦ i.elim0
  exact ⟨Fin 0, inferInstance, g, inferInstance, fun i ↦ i.elim0,
    ⟨(hZ.iso (TauCeti.isZero_biproduct_of_isEmpty g)).retract⟩⟩

/-- When `M` has finite biproducts, `InRetractBiproductSpan G` is closed under finite biproducts. -/
theorem InRetractBiproductSpan.biproduct [HasFiniteBiproducts M] {G : ObjectProperty M}
    {A : Type} [Finite A] (f : A → M) (hf : ∀ a, InRetractBiproductSpan G (f a)) :
    InRetractBiproductSpan G (⨁ f) := by
  let _ : Fintype A := Fintype.ofFinite A
  choose I hI g hg hGg hr using hf
  let r : ∀ a, Retract (f a) (⨁ g a) := fun a ↦ Classical.choice (hr a)
  let h : (Σ a : A, I a) → M := fun p ↦ g p.1 p.2
  let ιMap : ⨁ f ⟶ ⨁ h :=
    Limits.biproduct.desc fun a ↦
      (r a).i ≫ Limits.biproduct.desc (f := g a) fun i ↦ Limits.biproduct.ι h ⟨a, i⟩
  let ρMap : ⨁ h ⟶ ⨁ f :=
    Limits.biproduct.desc fun p ↦
      Limits.biproduct.ι (g p.1) p.2 ≫ (r p.1).r ≫ Limits.biproduct.ι f p.1
  have hret : ιMap ≫ ρMap = 𝟙 (⨁ f) := by
    apply Limits.biproduct.hom_ext'; intro a
    rw [Limits.biproduct.ι_desc_assoc, Category.assoc]
    have hcomp :
        (Limits.biproduct.desc (f := g a) fun i ↦ Limits.biproduct.ι h ⟨a, i⟩) ≫ ρMap =
          (r a).r ≫ Limits.biproduct.ι f a := by
      apply Limits.biproduct.hom_ext'; intro i; simp [ρMap]
    rw [hcomp, ← Category.assoc, (r a).retract, Category.id_comp, Category.comp_id]
  exact ⟨Σ a : A, I a, inferInstance, h, inferInstance, fun p ↦ hGg p.1 p.2, ⟨⟨ιMap, ρMap, hret⟩⟩⟩

/-- When `M` has finite biproducts, `InRetractBiproductSpan G` is closed under binary biproducts. -/
theorem InRetractBiproductSpan.biprod [HasFiniteBiproducts M] {G : ObjectProperty M}
    {X Y : M} [HasBinaryBiproduct X Y]
    (hX : InRetractBiproductSpan G X) (hY : InRetractBiproductSpan G Y) :
    InRetractBiproductSpan G (X ⊞ Y) := by
  let _ : HasBinaryBiproducts M := hasBinaryBiproducts_of_finite_biproducts M
  rcases hX with ⟨I, hI, gX, hgX, hGX, ⟨rX⟩⟩
  rcases hY with ⟨J, hJ, gY, hgY, hGY, ⟨rY⟩⟩
  have hGh : ∀ k : I ⊕ J, G (Sum.elim gX gY k) := by rintro (i | j); exacts [hGX i, hGY j]
  let rProd : Retract (X ⊞ Y) ((⨁ gX) ⊞ (⨁ gY)) :=
    { i := Limits.biprod.map rX.i rY.i, r := Limits.biprod.map rX.r rY.r }
  exact ⟨I ⊕ J, inferInstance, Sum.elim gX gY, inferInstance, hGh,
    ⟨rProd.trans (TauCeti.biproductSumIso gX gY).symm.retract⟩⟩

/-- **Manin's identity principle (vanishing criterion)**: a morphism `ψ : X ⟶ Y` out of an object
`X` in the retract-biproduct span of `G` vanishes if and only if `f ≫ ψ = 0` for every test object
`U` satisfying `G` and every morphism `f : U ⟶ X`. -/
theorem InRetractBiproductSpan.eq_zero_iff {G : ObjectProperty M} {X Y : M}
    (hX : InRetractBiproductSpan G X) (ψ : X ⟶ Y) :
    ψ = 0 ↔ ∀ ⦃U : M⦄, G U → ∀ (f : U ⟶ X), f ≫ ψ = 0 := by
  refine ⟨fun h _ _ f ↦ by rw [h, Limits.comp_zero], fun h ↦ ?_⟩
  rcases hX with ⟨I, hI, g, hg, hGg, ⟨r⟩⟩
  have hsum : ∑ i : I, r.i ≫ Limits.biproduct.π g i ≫ (Limits.biproduct.ι g i ≫ r.r) ≫ ψ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [h (hGg i) (Limits.biproduct.ι g i ≫ r.r), Limits.comp_zero, Limits.comp_zero]
  calc
    ψ = (r.i ≫ 𝟙 (⨁ g) ≫ r.r) ≫ ψ := by simp [r.retract]
    _ = (r.i ≫ (∑ i : I, Limits.biproduct.π g i ≫ Limits.biproduct.ι g i) ≫ r.r) ≫ ψ := by
      rw [Limits.biproduct.total]
    _ = ∑ i : I, r.i ≫ Limits.biproduct.π g i ≫ (Limits.biproduct.ι g i ≫ r.r) ≫ ψ := by
      simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    _ = 0 := hsum

/-- Equality criterion for parallel morphisms `ψ₁, ψ₂ : X ⟶ Y` out of an object `X` in the
retract-biproduct span of `G`. -/
theorem InRetractBiproductSpan.hom_ext_iff {G : ObjectProperty M} {X Y : M}
    (hX : InRetractBiproductSpan G X) (ψ₁ ψ₂ : X ⟶ Y) :
    ψ₁ = ψ₂ ↔ ∀ ⦃U : M⦄, G U → ∀ (f : U ⟶ X), f ≫ ψ₁ = f ≫ ψ₂ := by
  rw [← sub_eq_zero, hX.eq_zero_iff]; simp only [Preadditive.comp_sub, sub_eq_zero]

/-- **Manin's identity principle (isomorphism criterion)**: for objects `X, Y` in the
retract-biproduct span of `G`, a morphism `ψ : X ⟶ Y` is an isomorphism if and only if
postcomposition `f ↦ f ≫ ψ` is bijective on `U ⟶ -` for every `U` satisfying `G`. -/
theorem InRetractBiproductSpan.isIso_iff {G : ObjectProperty M} {X Y : M}
    (hX : InRetractBiproductSpan G X) (hY : InRetractBiproductSpan G Y) (ψ : X ⟶ Y) :
    IsIso ψ ↔ ∀ ⦃U : M⦄, G U → Function.Bijective (fun f : U ⟶ X ↦ f ≫ ψ) := by
  refine ⟨fun _ _ _ ↦ ⟨fun _ _ hf ↦ (cancel_mono ψ).mp hf,
    fun f ↦ ⟨f ≫ inv ψ, by simp⟩⟩, fun hbij ↦ ?_⟩
  rcases hY with ⟨J, hJ, hObj, hhObj, hGh, ⟨rY⟩⟩
  have hsurj : ∀ j : J, ∃ u : hObj j ⟶ X, u ≫ ψ = Limits.biproduct.ι hObj j ≫ rY.r :=
    fun j ↦ (hbij (hGh j)).2 (Limits.biproduct.ι hObj j ≫ rY.r)
  choose u hu using hsurj
  let φ : Y ⟶ X := ∑ j : J, rY.i ≫ Limits.biproduct.π hObj j ≫ u j
  have hψφ : φ ≫ ψ = 𝟙 Y := by
    calc
      φ ≫ ψ = ∑ j : J, rY.i ≫ Limits.biproduct.π hObj j ≫ (u j ≫ ψ) := by
        simp only [φ, Preadditive.sum_comp, Category.assoc]
      _ = ∑ j : J, rY.i ≫ Limits.biproduct.π hObj j ≫ Limits.biproduct.ι hObj j ≫ rY.r :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hu j]
      _ = rY.i ≫ (∑ j : J, Limits.biproduct.π hObj j ≫ Limits.biproduct.ι hObj j) ≫ rY.r := by
        simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
      _ = rY.i ≫ 𝟙 (⨁ hObj) ≫ rY.r := by rw [Limits.biproduct.total]
      _ = 𝟙 Y := by simp [rY.retract]
  have hφψ : ψ ≫ φ = 𝟙 X := by
    rw [← sub_eq_zero]
    refine (hX.eq_zero_iff (ψ ≫ φ - 𝟙 X)).mpr fun U hU f ↦ ?_
    have heq : (f ≫ ψ ≫ φ) ≫ ψ = f ≫ ψ := by
      rw [Category.assoc, Category.assoc, hψφ, Category.comp_id]
    rw [Preadditive.comp_sub, (hbij hU).1 heq, Category.comp_id, sub_self]
  exact ⟨φ, hφψ, hψφ⟩

end RetractBiproductSpan

section KaroubiMatSpecialization

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- In `Karoubi (Mat_ A)`, every object `P` whose formal direct-sum summands `P.X.X i` satisfy
`S : ObjectProperty A` lies in the retract-biproduct span of the strict image of `S` along
`Mat_.embedding A ⋙ toKaroubi (Mat_ A)`. -/
theorem inRetractBiproductSpan_karoubi_mat (S : ObjectProperty A)
    (P : Karoubi (Mat_ A)) (hP : ∀ i : P.X.ι, S (P.X.X i)) :
    InRetractBiproductSpan (S.strictMap (Mat_.embedding A ⋙ toKaroubi (Mat_ A))) P := by
  let emb : A ⥤ Karoubi (Mat_ A) := Mat_.embedding A ⋙ toKaroubi (Mat_ A)
  let e : (toKaroubi (Mat_ A)).obj P.X ≅ ⨁ fun i ↦ emb.obj (P.X.X i) :=
    (toKaroubi (Mat_ A)).mapIso (Mat_.isoBiproductEmbedding P.X) ≪≫
      (toKaroubi (Mat_ A)).mapBiproduct (fun i ↦ (Mat_.embedding A).obj (P.X.X i))
  let r₀ : Retract P ((toKaroubi (Mat_ A)).obj P.X) :=
    { i := P.decompId_i, r := P.decompId_p, retract := P.decompId.symm }
  exact ⟨P.X.ι, P.X.fintype, fun i ↦ emb.obj (P.X.X i), inferInstance,
    fun i ↦ S.strictMap_obj emb (hP i), ⟨r₀.trans e.retract⟩⟩

/-- Vanishing of a morphism `ψ : P ⟶ Q` out of `P : Karoubi (Mat_ A)` with `S`-summands is
detected by postcomposition on objects `U : A` satisfying `S`. -/
theorem eq_zero_iff_karoubi_mat {S : ObjectProperty A} {P Q : Karoubi (Mat_ A)}
    (hP : ∀ i : P.X.ι, S (P.X.X i)) (ψ : P ⟶ Q) :
    ψ = 0 ↔ ∀ ⦃U : A⦄, S U →
      ∀ (f : (Mat_.embedding A ⋙ toKaroubi (Mat_ A)).obj U ⟶ P), f ≫ ψ = 0 := by
  rw [(inRetractBiproductSpan_karoubi_mat S P hP).eq_zero_iff ψ]
  exact ⟨fun h U hU f ↦ h (S.strictMap_obj _ hU) f, by rintro h _ ⟨U, hU⟩ f; exact h hU f⟩

/-- Invertibility of a morphism `ψ : P ⟶ Q` between objects `P, Q : Karoubi (Mat_ A)` with
`S`-summands is detected by bijectivity of postcomposition on objects `U : A` satisfying `S`. -/
theorem isIso_iff_karoubi_mat {S : ObjectProperty A} {P Q : Karoubi (Mat_ A)}
    (hP : ∀ i : P.X.ι, S (P.X.X i)) (hQ : ∀ j : Q.X.ι, S (Q.X.X j)) (ψ : P ⟶ Q) :
    IsIso ψ ↔ ∀ ⦃U : A⦄, S U →
      Function.Bijective
        (fun f : (Mat_.embedding A ⋙ toKaroubi (Mat_ A)).obj U ⟶ P ↦ f ≫ ψ) := by
  rw [(inRetractBiproductSpan_karoubi_mat S P hP).isIso_iff
    (inRetractBiproductSpan_karoubi_mat S Q hQ) ψ]
  exact ⟨fun h U hU ↦ h (S.strictMap_obj _ hU), by rintro h _ ⟨U, hU⟩; exact h hU⟩

end KaroubiMatSpecialization

section RetractBiproductSpanWitnesses

/-- Positive witness for `InRetractBiproductSpan`: in `ModuleCat ℤ`, the rank-`2` free module
`ℤ × ℤ` lies in the retract-biproduct span of `{ℤ}`. -/
theorem inRetractBiproductSpan_moduleCat_int_prod :
    InRetractBiproductSpan (ObjectProperty.singleton (ModuleCat.of ℤ ℤ))
      (ModuleCat.of ℤ (ℤ × ℤ)) := by
  have h1 : InRetractBiproductSpan (ObjectProperty.singleton (ModuleCat.of ℤ ℤ))
      (ModuleCat.of ℤ ℤ) :=
    InRetractBiproductSpan.of_prop ((ObjectProperty.singleton_iff _ _).mpr rfl)
  let e : (ModuleCat.of ℤ ℤ ⊞ ModuleCat.of ℤ ℤ) ≅ ModuleCat.of ℤ (ℤ × ℤ) :=
    ⟨biprod.desc (ModuleCat.ofHom (.inl ℤ ℤ ℤ)) (ModuleCat.ofHom (.inr ℤ ℤ ℤ)),
      biprod.lift (ModuleCat.ofHom (.fst ℤ ℤ ℤ)) (ModuleCat.ofHom (.snd ℤ ℤ ℤ)),
      by apply biprod.hom_ext' <;> apply biprod.hom_ext <;> ext <;> simp,
      by ext <;> simp [biprod.lift_desc]⟩
  exact (h1.biprod h1).of_iso e

/-- Negative witness for `InRetractBiproductSpan`: in `ModuleCat ℤ`, the nontrivial torsion module
`ZMod 2` does not lie in the retract-biproduct span of `{ℤ}`. -/
theorem not_inRetractBiproductSpan_moduleCat_zmodTwo :
    ¬ InRetractBiproductSpan (ObjectProperty.singleton (ModuleCat.of ℤ ℤ))
        (ModuleCat.of ℤ (ZMod 2)) := by
  rintro ⟨I, hI, g, hg, hGg, ⟨r⟩⟩
  have hri : ∀ i : I, r.i ≫ biproduct.π g i = 0 := fun i ↦ by
    have hgi : ModuleCat.of ℤ ℤ = g i :=
      (ObjectProperty.singleton_iff (ModuleCat.of ℤ ℤ) (g i)).mp (hGg i)
    have hcomp0 : r.i ≫ biproduct.π g i ≫ eqToHom hgi.symm = 0 := by
      ext y
      have h2 : (2 : ℤ) • ((r.i ≫ biproduct.π g i ≫ eqToHom hgi.symm).hom y) = 0 := by
        rw [← map_smul, show (2 : ℤ) • y = 0 by rw [two_zsmul]; fin_cases y <;> decide, map_zero]
      exact (smul_eq_zero.mp h2).resolve_left (by decide)
    exact (cancel_mono (eqToHom hgi.symm)).mp (by simp [hcomp0])
  have hri0 : r.i = 0 := biproduct.hom_ext _ _ fun i ↦ by simp [hri i]
  have hid : 𝟙 (ModuleCat.of ℤ (ZMod 2)) = 0 := by rw [← r.retract, hri0, Limits.zero_comp]
  exact (by decide : (1 : ZMod 2) ≠ 0)
    (congrArg (fun f : ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ (ZMod 2) ↦ f.hom 1) hid)

end RetractBiproductSpanWitnesses

/-! ### Part 3: Additive Pure Motives, Dual-Basis Decompositions, and Split Tate Rank Uniqueness -/

/-- The additive biproduct-completed pure motive category
`Mot^⊕(C) := Kar(Mat((C[ℤ])⁰))` of an internally `ℤ`-graded `R`-linear category `C`. -/
abbrev AdditivePureMotive (R : Type w) [Semiring R]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear R C] [GradedLinear R ℤ C] :
    Type (max (max 1 u) v) :=
  Idempotents.Karoubi (Mat_ (DegreeZeroSlice R ℤ (GradedShiftClosure ℤ C)))

namespace AdditivePureMotive

section StructureAndTwists

variable (R : Type w) [Semiring R]
  (C : Type u) [Category.{v} C] [Preadditive C] [Linear R C] [GradedLinear R ℤ C]

/-- The geometric pure motive `𝔥^⊕(X)(m)` in `AdditivePureMotive R C`. -/
noncomputable def ofObjShift (X : C) (m : ℤ) : AdditivePureMotive R C :=
  (toKaroubi (Mat_ (DegreeZeroSlice R ℤ (GradedShiftClosure ℤ C)))).obj
    ((Mat_.embedding (DegreeZeroSlice R ℤ (GradedShiftClosure ℤ C))).obj ⟨⟨X, m⟩⟩)

/-- Structural unfolding of `AdditivePureMotive.ofObjShift`. -/
theorem ofObjShift_def (X : C) (m : ℤ) : ofObjShift R C X m =
    (toKaroubi (Mat_ (DegreeZeroSlice R ℤ (GradedShiftClosure ℤ C)))).obj
      ((Mat_.embedding (DegreeZeroSlice R ℤ (GradedShiftClosure ℤ C))).obj ⟨⟨X, m⟩⟩) := rfl

/-- The unshifted geometric pure motive `𝔥^⊕(X) := 𝔥^⊕(X)(0)` in `AdditivePureMotive R C`. -/
noncomputable def ofObj (X : C) : AdditivePureMotive R C := ofObjShift R C X 0

/-- Structural unfolding of `AdditivePureMotive.ofObj`. -/
theorem ofObj_def (X : C) : ofObj R C X = ofObjShift R C X 0 := rfl

/-- The `r`-th Tate twist endofunctor on `AdditivePureMotive R C`, induced via `Functor.mapMat_` and
`Idempotents.functorExtension₂` by `GradedShiftClosure.shiftFunctor C r`. -/
noncomputable def tateTwist (r : ℤ) : AdditivePureMotive R C ⥤ AdditivePureMotive R C :=
  (functorExtension₂ _ _).obj
    (DegreeZeroSlice.mapGraded R ℤ (GradedShiftClosure.shiftFunctor C r)).mapMat_

/-- Structural unfolding of `AdditivePureMotive.tateTwist`. -/
theorem tateTwist_def (r : ℤ) : tateTwist R C r = (functorExtension₂ _ _).obj
    (DegreeZeroSlice.mapGraded R ℤ (GradedShiftClosure.shiftFunctor C r)).mapMat_ := rfl

/-- `AdditivePureMotive.tateTwist R C r` is `R`-linear. -/
noncomputable instance instLinearTateTwist (r : ℤ) : (tateTwist R C r).Linear R :=
  inferInstanceAs (((functorExtension₂ _ _).obj
    (DegreeZeroSlice.mapGraded R ℤ (GradedShiftClosure.shiftFunctor C r)).mapMat_).Linear R)

/-- `AdditivePureMotive.tateTwist R C r` is additive. -/
instance instAdditiveTateTwist (r : ℤ) : (tateTwist R C r).Additive where
  map_add := by intros; ext; rfl

/-- Canonical `R`-linear isomorphism identifying morphisms `𝔥^⊕(X)(m) ⟶ 𝔥^⊕(Y)(n)` in
`AdditivePureMotive R C` with homogeneous morphisms `GradedLinear.GrHom R ℤ X Y (n - m)` in `C`. -/
noncomputable def ofObjShiftHomLinearEquiv (X Y : C) (m n : ℤ) :
    (ofObjShift R C X m ⟶ ofObjShift R C Y n) ≃ₗ[R]
      GradedLinear.GrHom R ℤ X Y (n - m) where
  toFun f :=
    ⟨((f.f PUnit.unit PUnit.unit).1 : X ⟶ Y), by
      have hmem := (f.f PUnit.unit PUnit.unit).2
      rw [GradedShiftClosure.mem_homPiece_iff, zero_add] at hmem; exact hmem⟩
  invFun g :=
    (toKaroubi _).map ((Mat_.embedding _).map
      (⟨g.1, by rw [GradedShiftClosure.mem_homPiece_iff, zero_add]; exact g.2⟩ :
        (⟨⟨X, m⟩⟩ : DegreeZeroSlice R ℤ (GradedShiftClosure ℤ C)) ⟶ ⟨⟨Y, n⟩⟩))
  left_inv f := by ext ⟨⟩ ⟨⟩; simp [ofObjShift]
  right_inv g := by ext; simp [ofObjShift]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Underlying morphism formula for `AdditivePureMotive.ofObjShiftHomLinearEquiv`. -/
@[simp, grind =] theorem coe_ofObjShiftHomLinearEquiv_apply (X Y : C) (m n : ℤ)
    (f : ofObjShift R C X m ⟶ ofObjShift R C Y n) :
    ((ofObjShiftHomLinearEquiv R C X Y m n f).1 : X ⟶ Y) = (f.f PUnit.unit PUnit.unit).1 := rfl

/-- Underlying morphism formula for the inverse of
`AdditivePureMotive.ofObjShiftHomLinearEquiv`. -/
@[simp, grind =] theorem ofObjShiftHomLinearEquiv_symm_apply_val (X Y : C) (m n : ℤ)
    (g : GradedLinear.GrHom R ℤ X Y (n - m)) :
    ((((ofObjShiftHomLinearEquiv R C X Y m n).symm g).f PUnit.unit PUnit.unit).1 : X ⟶ Y) = g.1 :=
  rfl

end StructureAndTwists

section DualBasisDecomposition

variable {R : Type w} [Semiring R]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [GradedLinear R ℤ C]

/-- Dual-basis projector decomposition in `AdditivePureMotive R C`: mutually orthogonal split
projectors `α i : 𝔥^⊕(U i)(s i) ⟶ M` and `β i : M ⟶ 𝔥^⊕(U i)(s i)` summing to `𝟙 M` assemble into
an explicit isomorphism `M ≅ ⨁ i, 𝔥^⊕(U i)(s i)`. -/
noncomputable def dualBasisBiproductIso {I : Type} [Fintype I] [DecidableEq I]
    (M : AdditivePureMotive R C) (U : I → C) (s : I → ℤ)
    (α : ∀ i, ofObjShift R C (U i) (s i) ⟶ M) (β : ∀ i, M ⟶ ofObjShift R C (U i) (s i))
    (hαβ : ∀ i j, α i ≫ β j = if h : i = j then eqToHom (by subst h; rfl) else 0)
    (hsum : ∑ i : I, β i ≫ α i = 𝟙 M) :
    M ≅ ⨁ fun i ↦ ofObjShift R C (U i) (s i) where
  hom := biproduct.lift β
  inv := biproduct.desc α
  hom_inv_id := by rw [biproduct.lift_desc, hsum]
  inv_hom_id := by
    apply biproduct.hom_ext; intro j; apply biproduct.hom_ext'; intro i
    rw [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp, hαβ i j,
      biproduct.ι_π]

/-- Forward and inverse morphisms of `AdditivePureMotive.dualBasisBiproductIso`. -/
theorem dualBasisBiproductIso_def {I : Type} [Fintype I] [DecidableEq I]
    (M : AdditivePureMotive R C) (U : I → C) (s : I → ℤ)
    (α : ∀ i, ofObjShift R C (U i) (s i) ⟶ M) (β : ∀ i, M ⟶ ofObjShift R C (U i) (s i))
    (hαβ : ∀ i j, α i ≫ β j = if h : i = j then eqToHom (by subst h; rfl) else 0)
    (hsum : ∑ i : I, β i ≫ α i = 𝟙 M) :
    (dualBasisBiproductIso M U s α β hαβ hsum).hom = biproduct.lift β ∧
      (dualBasisBiproductIso M U s α β hαβ hsum).inv = biproduct.desc α := ⟨rfl, rfl⟩

/-- Forward morphism of `AdditivePureMotive.dualBasisBiproductIso`. -/
@[simp, grind =] theorem dualBasisBiproductIso_hom {I : Type} [Fintype I] [DecidableEq I]
    (M : AdditivePureMotive R C) (U : I → C) (s : I → ℤ)
    (α : ∀ i, ofObjShift R C (U i) (s i) ⟶ M) (β : ∀ i, M ⟶ ofObjShift R C (U i) (s i))
    (hαβ : ∀ i j, α i ≫ β j = if h : i = j then eqToHom (by subst h; rfl) else 0)
    (hsum : ∑ i : I, β i ≫ α i = 𝟙 M) :
    (dualBasisBiproductIso M U s α β hαβ hsum).hom = biproduct.lift β := rfl

/-- Inverse morphism of `AdditivePureMotive.dualBasisBiproductIso`. -/
@[simp, grind =] theorem dualBasisBiproductIso_inv {I : Type} [Fintype I] [DecidableEq I]
    (M : AdditivePureMotive R C) (U : I → C) (s : I → ℤ)
    (α : ∀ i, ofObjShift R C (U i) (s i) ⟶ M) (β : ∀ i, M ⟶ ofObjShift R C (U i) (s i))
    (hαβ : ∀ i j, α i ≫ β j = if h : i = j then eqToHom (by subst h; rfl) else 0)
    (hsum : ∑ i : I, β i ≫ α i = 𝟙 M) :
    (dualBasisBiproductIso M U s α β hαβ hsum).inv = biproduct.desc α := rfl

end DualBasisDecomposition

section SplitTateRankUniqueness

variable {R : Type w} [CommRing R] [Nontrivial R]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [GradedLinear R ℤ C]

private noncomputable def grHomCastZero {oneObj : C} {q : ℤ} (hq : q = 0) :
    GradedLinear.GrHom R ℤ oneObj oneObj q ≃ₗ[R] GradedLinear.GrHom R ℤ oneObj oneObj 0 := by
  subst hq; exact LinearEquiv.refl R _

private noncomputable def fiberSummandLinearEquiv {oneObj : C}
    (h0 : GradedLinear.GrHom R ℤ oneObj oneObj 0 ≃ₗ[R] R)
    (hne : ∀ p : ℤ, p ≠ 0 → GradedLinear.homPiece R ℤ oneObj oneObj p = ⊥) (q : ℤ) :
    GradedLinear.GrHom R ℤ oneObj oneObj q ≃ₗ[R] (PLift (q = 0) → R) :=
  if hq : q = 0 then
    let _ : Unique (PLift (q = 0)) := ⟨⟨⟨hq⟩⟩, fun ⟨_⟩ ↦ rfl⟩
    grHomCastZero hq ≪≫ₗ h0 ≪≫ₗ (LinearEquiv.funUnique (PLift (q = 0)) R R).symm
  else
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ 0
      left_inv := fun x ↦ by
        apply Subtype.ext
        let u : oneObj ⟶ oneObj := x.1
        have hmem : u ∈ GradedLinear.homPiece R ℤ oneObj oneObj q := x.2
        rw [hne q hq, Submodule.mem_bot] at hmem; exact hmem.symm
      right_inv := fun f ↦ by funext ⟨hq0⟩; exact False.elim (hq hq0)
      map_add' := fun _ _ ↦ by ext ⟨hq0⟩; exact False.elim (hq hq0)
      map_smul' := fun _ _ ↦ by ext ⟨hq0⟩; exact False.elim (hq hq0) }

private noncomputable def fiberPiLinearEquiv {I : Type}
    (a : I → ℤ) (m : ℤ) (oneObj : C)
    (h0 : GradedLinear.GrHom R ℤ oneObj oneObj 0 ≃ₗ[R] R)
    (hne : ∀ p : ℤ, p ≠ 0 → GradedLinear.homPiece R ℤ oneObj oneObj p = ⊥) :
    (∀ i : I, GradedLinear.GrHom R ℤ oneObj oneObj (a i - m)) ≃ₗ[R]
      ({i : I // a i = m} → R) :=
  LinearEquiv.piCongrRight (fun i ↦ fiberSummandLinearEquiv h0 hne (a i - m)) ≪≫ₗ
    (LinearEquiv.piCurry R (fun (i : I) (_ : PLift (a i - m = 0)) ↦ R)).symm ≪≫ₗ
    LinearEquiv.funCongrLeft R R
      { toFun := fun idx ↦ ⟨idx.1, ⟨sub_eq_zero.mpr idx.2⟩⟩
        invFun := fun p ↦ ⟨p.1, sub_eq_zero.mp p.2.down⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_⟩⟩ ↦ rfl }

/-- **Split Tate rank uniqueness (degreewise multiplicities)**: over a nontrivial commutative ring
`R`, if `oneObj : C` has `GrHom R ℤ oneObj oneObj 0 ≃ₗ[R] R` and vanishing nonzero homogeneous
endomorphism pieces, then any isomorphism `⨁ i, 1(a i) ≅ ⨁ j, 1(b j)` in `AdditivePureMotive R C`
preserves twist multiplicities `|{i : I // a i = m}| = |{j : J // b j = m}|` for every `m : ℤ`. -/
theorem card_fiber_eq_of_biproduct_iso {I J : Type} [Fintype I] [Fintype J] {oneObj : C}
    (h0 : Nonempty (GradedLinear.GrHom R ℤ oneObj oneObj 0 ≃ₗ[R] R))
    (hne : ∀ p : ℤ, p ≠ 0 → GradedLinear.homPiece R ℤ oneObj oneObj p = ⊥) {a : I → ℤ} {b : J → ℤ}
    (e : (⨁ fun i : I ↦ ofObjShift R C oneObj (a i)) ≅
      (⨁ fun j : J ↦ ofObjShift R C oneObj (b j))) (m : ℤ) :
    Fintype.card {i : I // a i = m} = Fintype.card {j : J // b j = m} := by
  classical
  rcases h0 with ⟨e0⟩
  let M₀ := ofObjShift R C oneObj m
  let lhsEquiv :=
    TauCeti.homToBiproductLinearEquiv R (fun i : I ↦ ofObjShift R C oneObj (a i)) M₀ ≪≫ₗ
      LinearEquiv.piCongrRight (fun i ↦ ofObjShiftHomLinearEquiv R C oneObj oneObj m (a i)) ≪≫ₗ
      fiberPiLinearEquiv a m oneObj e0 hne
  let rhsEquiv :=
    TauCeti.homToBiproductLinearEquiv R (fun j : J ↦ ofObjShift R C oneObj (b j)) M₀ ≪≫ₗ
      LinearEquiv.piCongrRight (fun j ↦ ofObjShiftHomLinearEquiv R C oneObj oneObj m (b j)) ≪≫ₗ
      fiberPiLinearEquiv b m oneObj e0 hne
  exact card_eq_of_linearEquiv R (lhsEquiv.symm ≪≫ₗ Linear.homCongr R (Iso.refl M₀) e ≪≫ₗ rhsEquiv)

/-- **Split Tate rank uniqueness (total rank)**: under the hypotheses of
`card_fiber_eq_of_biproduct_iso`, any isomorphism `⨁ i, 1(a i) ≅ ⨁ j, 1(b j)` between finite split
Tate motives implies `Fintype.card I = Fintype.card J`. -/
theorem card_eq_of_biproduct_iso {I J : Type} [Fintype I] [Fintype J] {oneObj : C}
    (h0 : Nonempty (GradedLinear.GrHom R ℤ oneObj oneObj 0 ≃ₗ[R] R))
    (hne : ∀ p : ℤ, p ≠ 0 → GradedLinear.homPiece R ℤ oneObj oneObj p = ⊥) {a : I → ℤ} {b : J → ℤ}
    (e : (⨁ fun i : I ↦ ofObjShift R C oneObj (a i)) ≅
      (⨁ fun j : J ↦ ofObjShift R C oneObj (b j))) :
    Fintype.card I = Fintype.card J := by
  classical
  let S : Finset ℤ := Finset.univ.image a ∪ Finset.univ.image b
  rw [← Finset.card_univ, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := a) (t := S)
      (fun i _ ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i))),
    Finset.card_eq_sum_card_fiberwise (f := b) (t := S)
      (fun j _ ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ j)))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simpa only [Fintype.card_subtype] using card_fiber_eq_of_biproduct_iso h0 hne e m

end SplitTateRankUniqueness

end AdditivePureMotive

end CategoryTheory
