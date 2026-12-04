module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import TauCeti.Algebra.Module.GradedModule.Internal

/-!
# Internally Graded Linear Categories, Graded Linear Functors, and Isomorphism Rigidity

An `R`-linear preadditive category `C` is internally `ι`-graded
(`PaperLib.CategoryTheory.GradedLinear R ι C`) when each morphism `R`-module `X ⟶ Y` carries an
internal direct-sum decomposition `TauCeti.InternalGrading R (X ⟶ Y) ι` whose degree-zero pieces
contain all identity morphisms and whose pieces add degrees under categorical composition:

1. **Internally graded linear categories and graded linear functors**:
   homogeneous morphism pieces `GradedLinear.homPiece`, subtypes `GradedLinear.GrHom`, closure
   under negation and subtraction over arbitrary semirings `R` (deduced via `DirectSum.decompose`
   inside the ambient abelian group `X ⟶ Y`), homogeneity of `Linear.rightComp` and
   `Linear.leftComp`, the wide multiplicative degree-zero morphism property
   `GradedLinear.degreeZeroMorphismProperty`, and `Functor.IsGradedLinear` with degreewise linear
   maps `Functor.grHomLinearMap` and degree-zero natural-isomorphism transfer.
2. **Automatic homogeneity of categorical inverses and cancellative degree rigidity**:
   vanishing of off-cancelling homogeneous components of `e.inv` when `(p + ·)` is injective,
   zero-identity collapse when `p` admits no right additive inverse, degree-zero rigidity for
   `ℕ`-gradings on nonzero objects, automatic degree `-p` homogeneity of `e.inv` over additive
   groups, and conjugation linear equivalences `conjPieceLinearEquiv` and
   `conjPieceLinearEquivComm`.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.CategoryTheory.GradedLinear`, `PaperLib.CategoryTheory.GradedLinear.homPiece`,
  `PaperLib.CategoryTheory.GradedLinear.GrHom`,
  `PaperLib.CategoryTheory.GradedLinear.instDecompositionHomPiece`,
  `PaperLib.CategoryTheory.GradedLinear.degreeZeroMorphismProperty`: internally `ι`-graded
  `R`-linear preadditive categories, homogeneous morphism submodules, subtypes, decomposition
  instances, and the degree-zero multiplicative morphism property.
* `PaperLib.CategoryTheory.Functor.IsGradedLinear`,
  `PaperLib.CategoryTheory.Functor.grHomLinearMap`: graded linear functors and induced
  `R`-linear maps on homogeneous morphism pieces.
* `PaperLib.CategoryTheory.conjPieceLinearEquiv`,
  `PaperLib.CategoryTheory.conjPieceLinearEquivComm`: conjugation `R`-linear equivalences on
  homogeneous endomorphism pieces along homogeneous isomorphisms.

## Main results

* `PaperLib.CategoryTheory.GradedLinear.neg_mem_homPiece`,
  `PaperLib.CategoryTheory.GradedLinear.sub_mem_homPiece`,
  `PaperLib.CategoryTheory.GradedLinear.zsmul_mem_homPiece`,
  `PaperLib.CategoryTheory.GradedLinear.npow_asHom_mem_homPiece`: additive group, `ℤ`-action, and
  endomorphism power closure of homogeneous morphism pieces over general semirings and monoids.
* `PaperLib.CategoryTheory.isHomogeneous_rightComp`,
  `PaperLib.CategoryTheory.isHomogeneous_leftComp`: homogeneity of categorical postcomposition
  and precomposition linear maps.
* `PaperLib.CategoryTheory.Functor.isGradedLinear_iff_isHomogeneous_mapLinearMap`,
  `PaperLib.CategoryTheory.Functor.isGradedLinear_of_natIso_zero`,
  `PaperLib.CategoryTheory.Functor.isGradedLinear_iff_of_natIso_zero`: homogeneous-map
  characterization and degree-zero natural-isomorphism invariance of graded linear functors.
* `PaperLib.CategoryTheory.decompose_inv_eq_zero_of_add_ne_zero`,
  `PaperLib.CategoryTheory.id_eq_zero_of_hom_mem_of_forall_add_ne_zero`,
  `PaperLib.CategoryTheory.deg_eq_zero_of_iso_nat`,
  `PaperLib.CategoryTheory.inv_mem_neg_of_hom_mem`,
  `PaperLib.CategoryTheory.hom_mem_iff_inv_mem_neg`: automatic homogeneity of categorical
  inverses and cancellative degree rigidity.

## References

* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Lecture Notes in Mathematics,
  Springer, 2004, doi:10.1007/b94904.
* Á. del Río, *Categorical methods in graded ring theory*, Publicacions Matemàtiques (1992),
  doi:10.5565/publmat_362a92_15.
* R. Hazrat, *Graded Rings and Graded Grothendieck Groups*, Cambridge University Press, 2016,
  doi:10.1017/cbo9781316717134.
-/

public section

open CategoryTheory
open scoped DirectSum BigOperators

namespace PaperLib.CategoryTheory

universe w uι v v' v'' u u' u''

/-! ### Part 1: Internally Graded Linear Categories and Graded Linear Functors -/

/-- An `R`-linear preadditive category `C` is internally `ι`-graded if every morphism `R`-module
`X ⟶ Y` carries an internal direct-sum decomposition `grading X Y` indexed by `ι` such that
identities lie in degree `0` and composition adds degrees. -/
class GradedLinear (R : Type w) [Semiring R] (ι : Type uι) [DecidableEq ι] [AddMonoid ι]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear R C] where
  /-- The internal `ι`-grading on the morphism `R`-module `X ⟶ Y`. -/
  grading (X Y : C) : TauCeti.InternalGrading R (X ⟶ Y) ι
  /-- Every identity morphism lies in the degree-zero piece. -/
  id_mem (X : C) : 𝟙 X ∈ (grading X X).piece 0
  /-- Categorical composition maps homogeneous morphisms of degrees `p` and `q` into degree
  `p + q`. -/
  comp_mem {X Y Z : C} {p q : ι} {f : X ⟶ Y} {g : Y ⟶ Z} :
    f ∈ (grading X Y).piece p → g ∈ (grading Y Z).piece q →
      f ≫ g ∈ (grading X Z).piece (p + q)

namespace GradedLinear

section Basic

variable (R : Type w) [Semiring R] (ι : Type uι) [DecidableEq ι] [AddMonoid ι]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [GradedLinear R ι C]

/-- The `R`-submodule of homogeneous morphisms `X ⟶ Y` of degree `p : ι`. -/
@[expose]
def homPiece (X Y : C) (p : ι) : Submodule R (X ⟶ Y) :=
  (grading (R := R) (ι := ι) X Y).piece p

/-- Structural unfolding of `GradedLinear.homPiece`. -/
theorem homPiece_def (X Y : C) (p : ι) :
    homPiece R ι X Y p = (grading (R := R) (ι := ι) X Y).piece p :=
  rfl

/-- The type of homogeneous morphisms `X ⟶ Y` of degree `p : ι`. -/
abbrev GrHom (X Y : C) (p : ι) : Type v := ↥(homPiece R ι X Y p)

/-- The homogeneous morphism submodules `homPiece R ι X Y` form an internal direct sum. -/
theorem isInternal_homPiece (X Y : C) : DirectSum.IsInternal (homPiece R ι X Y) :=
  (grading (R := R) (ι := ι) X Y).isInternal

/-- Internal direct-sum decomposition of `X ⟶ Y` into `homPiece R ι X Y p`. -/
noncomputable instance instDecompositionHomPiece (X Y : C) :
    DirectSum.Decomposition (homPiece R ι X Y) :=
  (isInternal_homPiece R ι X Y).chooseDecomposition

variable {R ι}

/-- Membership in `homPiece R ι X Y p` is equivalent to membership in the `p`-th piece of
`GradedLinear.grading X Y`. -/
theorem mem_homPiece_iff {X Y : C} {p : ι} {f : X ⟶ Y} :
    f ∈ homPiece R ι X Y p ↔ f ∈ (grading (R := R) (ι := ι) X Y).piece p :=
  Iff.rfl

/-- If every homogeneous component of `f : X ⟶ Y` outside degree `p` vanishes, then `f` lies in
`homPiece R ι X Y p`. -/
theorem mem_homPiece_of_decompose_eq_zero_of_ne {X Y : C} {p : ι} {f : X ⟶ Y}
    (h : ∀ q : ι, q ≠ p → DirectSum.decompose (grading (R := R) (ι := ι) X Y).piece f q = 0) :
    f ∈ homPiece R ι X Y p := by
  classical
  let G := (grading (R := R) (ι := ι) X Y).piece
  have hsum := DirectSum.sum_support_decompose G f
  have hsingle :
      ∑ q ∈ (DirectSum.decompose G f).support, (DirectSum.decompose G f q : X ⟶ Y) =
        (DirectSum.decompose G f p : X ⟶ Y) := by
    refine Finset.sum_eq_single p (fun q _ hqp ↦ ?_) fun hp ↦ ?_
    · rw [h q hqp, ZeroMemClass.coe_zero]
    · rw [DFinsupp.notMem_support_iff.mp hp, ZeroMemClass.coe_zero]
  rw [hsingle] at hsum
  rw [← hsum]
  exact (DirectSum.decompose G f p).2

/-- The zero morphism belongs to every homogeneous piece `homPiece R ι X Y p`. -/
theorem zero_mem_homPiece (X Y : C) (p : ι) : (0 : X ⟶ Y) ∈ homPiece R ι X Y p :=
  (homPiece R ι X Y p).zero_mem

/-- Each homogeneous piece `homPiece R ι X Y p` is closed under addition. -/
theorem add_mem_homPiece {X Y : C} {p : ι} {f g : X ⟶ Y}
    (hf : f ∈ homPiece R ι X Y p) (hg : g ∈ homPiece R ι X Y p) :
    f + g ∈ homPiece R ι X Y p :=
  (homPiece R ι X Y p).add_mem hf hg

/-- Each homogeneous piece `homPiece R ι X Y p` is closed under `R`-scalar multiplication. -/
theorem smul_mem_homPiece {X Y : C} {p : ι} (r : R) {f : X ⟶ Y} (hf : f ∈ homPiece R ι X Y p) :
    r • f ∈ homPiece R ι X Y p :=
  (homPiece R ι X Y p).smul_mem r hf

/-- Every homogeneous piece `homPiece R ι X Y p` is closed under negation inside the ambient
abelian group `X ⟶ Y`, even when `R` is only a `Semiring`. -/
theorem neg_mem_homPiece {X Y : C} {p : ι} {f : X ⟶ Y} (hf : f ∈ homPiece R ι X Y p) :
    -f ∈ homPiece R ι X Y p := by
  refine mem_homPiece_of_decompose_eq_zero_of_ne fun q hqp ↦ Subtype.ext ?_
  let G := (grading (R := R) (ι := ι) X Y).piece
  have h0 : DirectSum.decompose G (f + -f) q = 0 := by
    rw [add_neg_cancel, DirectSum.decompose_zero, DirectSum.zero_apply]
  rw [DirectSum.decompose_add, DirectSum.add_apply] at h0
  have hfq : (DirectSum.decompose G f q : X ⟶ Y) = 0 :=
    DirectSum.decompose_of_mem_ne G hf hqp.symm
  have hval :
      (DirectSum.decompose G f q : X ⟶ Y) + (DirectSum.decompose G (-f) q : X ⟶ Y) = 0 :=
    congrArg Subtype.val h0
  rw [hfq, zero_add] at hval
  exact hval

@[simp, grind =]
theorem neg_mem_homPiece_iff {X Y : C} {p : ι} {f : X ⟶ Y} :
    -f ∈ homPiece R ι X Y p ↔ f ∈ homPiece R ι X Y p :=
  ⟨fun h ↦ neg_neg f ▸ neg_mem_homPiece h, neg_mem_homPiece⟩

/-- Each homogeneous piece `homPiece R ι X Y p` is closed under subtraction over any semiring
`R`. -/
theorem sub_mem_homPiece {X Y : C} {p : ι} {f g : X ⟶ Y}
    (hf : f ∈ homPiece R ι X Y p) (hg : g ∈ homPiece R ι X Y p) :
    f - g ∈ homPiece R ι X Y p :=
  sub_eq_add_neg f g ▸ add_mem_homPiece hf (neg_mem_homPiece hg)

/-- Each homogeneous piece `homPiece R ι X Y p` is closed under `ℤ`-scalar multiplication over any
semiring `R`. -/
theorem zsmul_mem_homPiece {X Y : C} {p : ι} (n : ℤ) {f : X ⟶ Y} (hf : f ∈ homPiece R ι X Y p) :
    n • f ∈ homPiece R ι X Y p := by
  cases n with
  | ofNat k => simpa [Int.ofNat_eq_natCast] using nsmul_mem hf k
  | negSucc k => rw [negSucc_zsmul]; exact neg_mem_homPiece (nsmul_mem hf (k + 1))

@[simp, grind ←]
theorem id_mem_homPiece (X : C) : 𝟙 X ∈ homPiece R ι X X 0 := GradedLinear.id_mem X

/-- Categorical composition adds homogeneous degrees. -/
@[grind →]
theorem comp_mem_homPiece {X Y Z : C} {p q : ι} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : f ∈ homPiece R ι X Y p) (hg : g ∈ homPiece R ι Y Z q) :
    f ≫ g ∈ homPiece R ι X Z (p + q) :=
  GradedLinear.comp_mem hf hg

/-- Natural powers of a degree-`p` endomorphism `u : End X` have degree `n • p` over any additive
monoid `ι`. -/
theorem npow_asHom_mem_homPiece {X : C} {p : ι} {u : End X}
    (hu : u.asHom ∈ homPiece R ι X X p) (n : ℕ) :
    (u ^ n).asHom ∈ homPiece R ι X X (n • p) := by
  induction n with
  | zero => rw [pow_zero, zero_smul, End.one_asHom]; exact id_mem_homPiece X
  | succ k ih => rw [pow_succ, End.mul_asHom, succ_nsmul']; exact comp_mem_homPiece hu ih

/-- Natural powers `(End.of f ^ n).asHom` of a degree-`p` endomorphism `f : X ⟶ X` lie in
`homPiece R ι X X (n • p)`. -/
theorem end_of_npow_asHom_mem_homPiece {X : C} {p : ι} {f : X ⟶ X}
    (hf : f ∈ homPiece R ι X X p) (n : ℕ) :
    (End.of f ^ n).asHom ∈ homPiece R ι X X (n • p) :=
  npow_asHom_mem_homPiece hf n

variable (R ι C) in
/-- The wide morphism property of homogeneous morphisms of degree `0` in `C`. -/
@[expose]
def degreeZeroMorphismProperty : MorphismProperty C := fun X Y f ↦ f ∈ homPiece R ι X Y 0

/-- Structural unfolding of `GradedLinear.degreeZeroMorphismProperty`. -/
theorem degreeZeroMorphismProperty_def :
    degreeZeroMorphismProperty R ι C = fun X Y f ↦ f ∈ homPiece R ι X Y 0 :=
  rfl

@[simp, grind =]
theorem degreeZeroMorphismProperty_iff {X Y : C} (f : X ⟶ Y) :
    degreeZeroMorphismProperty R ι C f ↔ f ∈ homPiece R ι X Y 0 :=
  Iff.rfl

/-- `degreeZeroMorphismProperty R ι C` contains all identity morphisms. -/
instance instContainsIdentitiesDegreeZeroMorphismProperty :
    (degreeZeroMorphismProperty R ι C).ContainsIdentities where
  id_mem X := id_mem_homPiece X

/-- `degreeZeroMorphismProperty R ι C` is closed under categorical composition. -/
instance instIsStableUnderCompositionDegreeZeroMorphismProperty :
    (degreeZeroMorphismProperty R ι C).IsStableUnderComposition where
  comp_mem _ _ hf hg := by simpa using comp_mem_homPiece hf hg

/-- `degreeZeroMorphismProperty R ι C` is a multiplicative morphism property. -/
instance instIsMultiplicativeDegreeZeroMorphismProperty :
    (degreeZeroMorphismProperty R ι C).IsMultiplicative where

/-- Zero morphisms satisfy `degreeZeroMorphismProperty R ι C`. -/
theorem zero_mem_degreeZeroMorphismProperty (X Y : C) :
    degreeZeroMorphismProperty R ι C (0 : X ⟶ Y) :=
  zero_mem_homPiece X Y 0

/-- `degreeZeroMorphismProperty R ι C` is closed under addition of parallel morphisms. -/
theorem add_mem_degreeZeroMorphismProperty {X Y : C} {f g : X ⟶ Y}
    (hf : degreeZeroMorphismProperty R ι C f) (hg : degreeZeroMorphismProperty R ι C g) :
    degreeZeroMorphismProperty R ι C (f + g) :=
  add_mem_homPiece hf hg

/-- `degreeZeroMorphismProperty R ι C` is closed under negation of morphisms. -/
theorem neg_mem_degreeZeroMorphismProperty {X Y : C} {f : X ⟶ Y}
    (hf : degreeZeroMorphismProperty R ι C f) :
    degreeZeroMorphismProperty R ι C (-f) :=
  neg_mem_homPiece hf

/-- `degreeZeroMorphismProperty R ι C` is closed under subtraction of parallel morphisms. -/
theorem sub_mem_degreeZeroMorphismProperty {X Y : C} {f g : X ⟶ Y}
    (hf : degreeZeroMorphismProperty R ι C f) (hg : degreeZeroMorphismProperty R ι C g) :
    degreeZeroMorphismProperty R ι C (f - g) :=
  sub_mem_homPiece hf hg

/-- `degreeZeroMorphismProperty R ι C` is closed under `R`-scalar multiplication. -/
theorem smul_mem_degreeZeroMorphismProperty {X Y : C} (r : R) {f : X ⟶ Y}
    (hf : degreeZeroMorphismProperty R ι C f) :
    degreeZeroMorphismProperty R ι C (r • f) :=
  smul_mem_homPiece r hf

end Basic

end GradedLinear

section CompHomogeneous

/-- Postcomposition with a homogeneous morphism `g : Y ⟶ Z` of degree `q` is a homogeneous
`R`-linear map of degree `q` over any additive monoid `ι`. -/
theorem isHomogeneous_rightComp {R : Type w} [Semiring R] {ι : Type uι} [DecidableEq ι]
    [AddMonoid ι] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [GradedLinear R ι C]
    (X : C) {Y Z : C} {q : ι} {g : Y ⟶ Z} (hg : g ∈ GradedLinear.homPiece R ι Y Z q) :
    TauCeti.LinearMap.IsHomogeneous (Linear.rightComp R X g)
      (GradedLinear.homPiece R ι X Y) (GradedLinear.homPiece R ι X Z) q :=
  TauCeti.LinearMap.isHomogeneous_def.2 fun _ _ hf ↦ GradedLinear.comp_mem_homPiece hf hg

/-- Over an additive commutative monoid `ι`, precomposition with a homogeneous morphism `f : X ⟶ Y`
of degree `p` is a homogeneous `R`-linear map of degree `p`. -/
theorem isHomogeneous_leftComp {R : Type w} [Semiring R] {ι : Type uι} [DecidableEq ι]
    [AddCommMonoid ι] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
    [GradedLinear R ι C] {X Y : C} (Z : C) {p : ι} {f : X ⟶ Y}
    (hf : f ∈ GradedLinear.homPiece R ι X Y p) :
    TauCeti.LinearMap.IsHomogeneous (Linear.leftComp R Z f)
      (GradedLinear.homPiece R ι Y Z) (GradedLinear.homPiece R ι X Z) p :=
  TauCeti.LinearMap.isHomogeneous_def.2 fun q _ hg ↦
    add_comm p q ▸ GradedLinear.comp_mem_homPiece hf hg

end CompHomogeneous

namespace Functor

/-- An additive `R`-linear functor `F : C ⥤ D` between internally `ι`-graded `R`-linear categories
is graded linear if `F.map` preserves every homogeneous morphism piece of degree `p : ι`. -/
class IsGradedLinear {C : Type u} [Category.{v} C] [Preadditive C]
    {D : Type u'} [Category.{v'} D] [Preadditive D] (F : C ⥤ D)
    (R : Type w) [Semiring R] (ι : Type uι) [DecidableEq ι] [AddMonoid ι]
    [Linear R C] [Linear R D] [GradedLinear R ι C] [GradedLinear R ι D]
    [CategoryTheory.Functor.Additive F] [CategoryTheory.Functor.Linear R F] : Prop where
  /-- Action on morphisms preserves every homogeneous degree piece. -/
  map_mem : ∀ {X Y : C} {p : ι} {f : X ⟶ Y},
    f ∈ GradedLinear.homPiece R ι X Y p →
      F.map f ∈ GradedLinear.homPiece R ι (F.obj X) (F.obj Y) p

section GradedLinearFunctor

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  {E : Type u''} [Category.{v''} E] [Preadditive E]
  (R : Type w) [Semiring R] (ι : Type uι) [DecidableEq ι] [AddMonoid ι]
  [Linear R C] [Linear R D] [Linear R E]
  [GradedLinear R ι C] [GradedLinear R ι D] [GradedLinear R ι E]

/-- Characterization of `Functor.IsGradedLinear`: `F` preserves every homogeneous morphism
piece. -/
@[grind =]
theorem isGradedLinear_iff (F : C ⥤ D)
    [CategoryTheory.Functor.Additive F] [CategoryTheory.Functor.Linear R F] :
    IsGradedLinear F R ι ↔
      ∀ {X Y : C} {p : ι} {f : X ⟶ Y},
        f ∈ GradedLinear.homPiece R ι X Y p →
          F.map f ∈ GradedLinear.homPiece R ι (F.obj X) (F.obj Y) p :=
  ⟨fun h ↦ h.map_mem, fun h ↦ ⟨h⟩⟩

/-- Each Hom-module linear map `F.mapLinearMap R` of a graded linear functor `F` is homogeneous of
degree `0`. -/
theorem isHomogeneous_mapLinearMap (F : C ⥤ D)
    [CategoryTheory.Functor.Additive F] [CategoryTheory.Functor.Linear R F]
    [IsGradedLinear F R ι] (X Y : C) :
    TauCeti.LinearMap.IsHomogeneous (F.mapLinearMap R (X := X) (Y := Y))
      (GradedLinear.homPiece R ι X Y) (GradedLinear.homPiece R ι (F.obj X) (F.obj Y)) 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro p f hf
  rw [add_zero]
  exact IsGradedLinear.map_mem (F := F) hf

/-- An additive `R`-linear functor `F` is `ι`-graded `R`-linear if and only if each linear map
`F.mapLinearMap R` on Hom modules is homogeneous of degree `0`. -/
theorem isGradedLinear_iff_isHomogeneous_mapLinearMap (F : C ⥤ D)
    [CategoryTheory.Functor.Additive F] [CategoryTheory.Functor.Linear R F] :
    IsGradedLinear F R ι ↔
      ∀ X Y : C,
        TauCeti.LinearMap.IsHomogeneous (F.mapLinearMap R (X := X) (Y := Y))
          (GradedLinear.homPiece R ι X Y)
          (GradedLinear.homPiece R ι (F.obj X) (F.obj Y)) 0 := by
  refine ⟨fun h X Y ↦ let _ := h; isHomogeneous_mapLinearMap R ι F X Y,
    fun h ↦ ⟨fun {X Y p f} hf ↦ ?_⟩⟩
  have hmem := (TauCeti.LinearMap.isHomogeneous_def.mp (h X Y)) p f hf
  rwa [add_zero] at hmem

/-- The identity functor `𝟭 C` is graded linear. -/
instance instIsGradedLinearId : IsGradedLinear (𝟭 C) R ι where
  map_mem hf := hf

/-- The composite `F ⋙ G` of two graded linear functors is graded linear. -/
instance instIsGradedLinearComp (F : C ⥤ D) (G : D ⥤ E)
    [CategoryTheory.Functor.Additive F] [CategoryTheory.Functor.Linear R F]
    [IsGradedLinear F R ι]
    [CategoryTheory.Functor.Additive G] [CategoryTheory.Functor.Linear R G]
    [IsGradedLinear G R ι] :
    IsGradedLinear (F ⋙ G) R ι where
  map_mem hf := IsGradedLinear.map_mem (F := G) (IsGradedLinear.map_mem (F := F) hf)

/-- The `R`-linear map induced by a graded linear functor `F` on homogeneous morphisms of degree
`p`. -/
@[expose]
def grHomLinearMap (F : C ⥤ D)
    [CategoryTheory.Functor.Additive F] [CategoryTheory.Functor.Linear R F]
    [IsGradedLinear F R ι] (X Y : C) (p : ι) :
    GradedLinear.GrHom R ι X Y p →ₗ[R] GradedLinear.GrHom R ι (F.obj X) (F.obj Y) p :=
  ((F.mapLinearMap R).comp (GradedLinear.homPiece R ι X Y p).subtype).codRestrict
    (GradedLinear.homPiece R ι (F.obj X) (F.obj Y) p)
    (fun f ↦ IsGradedLinear.map_mem (F := F) f.2)

/-- Structural unfolding of `Functor.grHomLinearMap`. -/
theorem grHomLinearMap_def (F : C ⥤ D)
    [CategoryTheory.Functor.Additive F] [CategoryTheory.Functor.Linear R F]
    [IsGradedLinear F R ι] (X Y : C) (p : ι) :
    grHomLinearMap R ι F X Y p =
      ((F.mapLinearMap R).comp (GradedLinear.homPiece R ι X Y p).subtype).codRestrict
        (GradedLinear.homPiece R ι (F.obj X) (F.obj Y) p)
        (fun f ↦ IsGradedLinear.map_mem (F := F) f.2) :=
  rfl

@[simp, grind =]
theorem coe_grHomLinearMap_apply (F : C ⥤ D)
    [CategoryTheory.Functor.Additive F] [CategoryTheory.Functor.Linear R F]
    [IsGradedLinear F R ι] (X Y : C) (p : ι) (f : GradedLinear.GrHom R ι X Y p) :
    (grHomLinearMap R ι F X Y p f : F.obj X ⟶ F.obj Y) = F.map f.1 :=
  rfl

@[simp, grind =]
theorem grHomLinearMap_id (X Y : C) (p : ι) :
    grHomLinearMap R ι (𝟭 C) X Y p = LinearMap.id := by
  ext; rfl

/-- Functoriality of `Functor.grHomLinearMap` under composition of graded linear functors. -/
theorem grHomLinearMap_comp (F : C ⥤ D) (G : D ⥤ E)
    [CategoryTheory.Functor.Additive F] [CategoryTheory.Functor.Linear R F]
    [IsGradedLinear F R ι]
    [CategoryTheory.Functor.Additive G] [CategoryTheory.Functor.Linear R G]
    [IsGradedLinear G R ι]
    (X Y : C) (p : ι) :
    grHomLinearMap R ι (F ⋙ G) X Y p =
      (grHomLinearMap R ι G (F.obj X) (F.obj Y) p).comp (grHomLinearMap R ι F X Y p) := by
  ext; rfl

variable {R ι}

/-- Graded linearity transfers across a natural isomorphism `α : F ≅ G` whose forward and inverse
components have homogeneous degree `0` at every object. -/
theorem isGradedLinear_of_natIso_zero {F G : C ⥤ D}
    [CategoryTheory.Functor.Additive F] [CategoryTheory.Functor.Linear R F]
    [IsGradedLinear F R ι]
    [CategoryTheory.Functor.Additive G] [CategoryTheory.Functor.Linear R G] (α : F ≅ G)
    (hhom : ∀ X : C, α.hom.app X ∈ GradedLinear.homPiece R ι (F.obj X) (G.obj X) 0)
    (hinv : ∀ X : C, α.inv.app X ∈ GradedLinear.homPiece R ι (G.obj X) (F.obj X) 0) :
    IsGradedLinear G R ι where
  map_mem {X Y p f} hf := by
    have hnat : G.map f = α.inv.app X ≫ F.map f ≫ α.hom.app Y := by
      rw [α.hom.naturality f, Iso.inv_hom_id_app_assoc]
    rw [hnat]
    simpa using GradedLinear.comp_mem_homPiece (hinv X)
      (GradedLinear.comp_mem_homPiece (IsGradedLinear.map_mem (F := F) hf) (hhom Y))

/-- Along a natural isomorphism `α : F ≅ G` between additive `R`-linear functors whose forward and
inverse components lie in degree `0` at every object, `F` is `ι`-graded `R`-linear if and only if
`G` is `ι`-graded `R`-linear. -/
theorem isGradedLinear_iff_of_natIso_zero {F G : C ⥤ D}
    [CategoryTheory.Functor.Additive F] [CategoryTheory.Functor.Linear R F]
    [CategoryTheory.Functor.Additive G] [CategoryTheory.Functor.Linear R G] (α : F ≅ G)
    (hhom : ∀ X : C, α.hom.app X ∈ GradedLinear.homPiece R ι (F.obj X) (G.obj X) 0)
    (hinv : ∀ X : C, α.inv.app X ∈ GradedLinear.homPiece R ι (G.obj X) (F.obj X) 0) :
    IsGradedLinear F R ι ↔ IsGradedLinear G R ι :=
  ⟨fun hF ↦ let _ := hF; isGradedLinear_of_natIso_zero α hhom hinv,
    fun hG ↦ let _ := hG; isGradedLinear_of_natIso_zero α.symm hinv hhom⟩

end GradedLinearFunctor

end Functor

/-! ### Part 2: Automatic Homogeneity of Categorical Inverses and Cancellative Rigidity -/

section IsoRigidity

variable {R : Type w} [Semiring R] {ι : Type uι} [DecidableEq ι] [AddMonoid ι]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [GradedLinear R ι C]

/-- Let `e : X ≅ Y` have `e.hom ∈ homPiece R ι X Y p`. If left addition by `p` is injective on `ι`,
then for every `q : ι` with `p + q ≠ 0`, the degree-`q` homogeneous component of `e.inv`
vanishes. -/
theorem decompose_inv_eq_zero_of_add_ne_zero {X Y : C} (e : X ≅ Y) {p q : ι}
    (he : e.hom ∈ GradedLinear.homPiece R ι X Y p)
    (hinj : Function.Injective (p + · : ι → ι)) (hpq : p + q ≠ 0) :
    DirectSum.decompose (GradedLinear.grading (R := R) (ι := ι) Y X).piece e.inv q = 0 := by
  classical
  let G := (GradedLinear.grading (R := R) (ι := ι) Y X).piece
  let H := (GradedLinear.grading (R := R) (ι := ι) X X).piece
  let proj : (X ⟶ X) →+ (X ⟶ X) :=
    (H (p + q)).subtype.toAddMonoidHom.comp
      ((DFinsupp.evalAddMonoidHom (p + q)).comp (DirectSum.decomposeAddEquiv H).toAddMonoidHom)
  have hproj_apply (u : X ⟶ X) : proj u = (DirectSum.decompose H u (p + q) : X ⟶ X) := rfl
  have hid : ∑ r ∈ (DirectSum.decompose G e.inv).support,
      e.hom ≫ (DirectSum.decompose G e.inv r : Y ⟶ X) = 𝟙 X := by
    rw [← Preadditive.comp_sum, DirectSum.sum_support_decompose G e.inv, e.hom_inv_id]
  have hproj_id := congrArg proj hid
  rw [map_sum, hproj_apply,
    DirectSum.decompose_of_mem_ne H (GradedLinear.id_mem X) hpq.symm] at hproj_id
  have hsingle :
      ∑ r ∈ (DirectSum.decompose G e.inv).support,
          proj (e.hom ≫ (DirectSum.decompose G e.inv r : Y ⟶ X)) =
        e.hom ≫ (DirectSum.decompose G e.inv q : Y ⟶ X) := by
    by_cases hq : q ∈ (DirectSum.decompose G e.inv).support
    · rw [Finset.sum_eq_single_of_mem q hq]
      · rw [hproj_apply]
        exact DirectSum.decompose_of_mem_same H
          (GradedLinear.comp_mem he (DirectSum.decompose G e.inv q).2)
      · intro r _ hrq
        rw [hproj_apply]
        exact DirectSum.decompose_of_mem_ne H
          (GradedLinear.comp_mem he (DirectSum.decompose G e.inv r).2) (hinj.ne hrq)
    · have huq : DirectSum.decompose G e.inv q = 0 := DFinsupp.notMem_support_iff.mp hq
      rw [huq, ZeroMemClass.coe_zero, Limits.comp_zero]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [hproj_apply]
      exact DirectSum.decompose_of_mem_ne H
        (GradedLinear.comp_mem he (DirectSum.decompose G e.inv r).2)
        (hinj.ne fun h ↦ hq (h ▸ hr))
  rw [hsingle] at hproj_id
  refine Subtype.ext ?_
  calc
    (DirectSum.decompose G e.inv q : Y ⟶ X)
        = e.inv ≫ e.hom ≫ (DirectSum.decompose G e.inv q : Y ⟶ X) := by simp
    _ = e.inv ≫ 0 := by rw [hproj_id]
    _ = 0 := Limits.comp_zero

/-- If `e : X ≅ Y` has `e.hom ∈ homPiece R ι X Y p` for a degree `p` with no right additive inverse
(`∀ q, p + q ≠ 0`), then `e.inv = 0` and `𝟙 X = 0`. -/
theorem id_eq_zero_of_hom_mem_of_forall_add_ne_zero {X Y : C} (e : X ≅ Y) {p : ι}
    (he : e.hom ∈ GradedLinear.homPiece R ι X Y p) (h : ∀ q : ι, p + q ≠ 0) :
    e.inv = 0 ∧ 𝟙 X = 0 := by
  classical
  let G := (GradedLinear.grading (R := R) (ι := ι) Y X).piece
  let H := (GradedLinear.grading (R := R) (ι := ι) X X).piece
  let proj0 : (X ⟶ X) →+ (X ⟶ X) :=
    (H 0).subtype.toAddMonoidHom.comp
      ((DFinsupp.evalAddMonoidHom 0).comp (DirectSum.decomposeAddEquiv H).toAddMonoidHom)
  have hproj0_apply (u : X ⟶ X) : proj0 u = (DirectSum.decompose H u 0 : X ⟶ X) := rfl
  have hid : 𝟙 X = ∑ q ∈ (DirectSum.decompose G e.inv).support,
      e.hom ≫ (DirectSum.decompose G e.inv q : Y ⟶ X) := by
    rw [← Preadditive.comp_sum, DirectSum.sum_support_decompose G e.inv, e.hom_inv_id]
  have hproj := congrArg proj0 hid
  rw [hproj0_apply, DirectSum.decompose_of_mem_same H (GradedLinear.id_mem X), map_sum] at hproj
  have hsum0 : ∑ q ∈ (DirectSum.decompose G e.inv).support,
      proj0 (e.hom ≫ (DirectSum.decompose G e.inv q : Y ⟶ X)) = 0 :=
    Finset.sum_eq_zero fun q _ ↦ by
      rw [hproj0_apply]
      exact DirectSum.decompose_of_mem_ne H
        (GradedLinear.comp_mem he (DirectSum.decompose G e.inv q).2) (h q)
  rw [hsum0] at hproj
  exact ⟨by rw [← Category.comp_id e.inv, hproj, Limits.comp_zero], hproj⟩

end IsoRigidity

section IsoCancel

variable {R : Type w} [Semiring R] {ι : Type uι} [DecidableEq ι] [AddLeftCancelMonoid ι]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [GradedLinear R ι C]

/-- Specialization of `decompose_inv_eq_zero_of_add_ne_zero` to left-cancellative additive
monoids. -/
theorem decompose_inv_eq_zero_of_add_ne_zero_of_cancel {X Y : C} (e : X ≅ Y) {p q : ι}
    (he : e.hom ∈ GradedLinear.homPiece R ι X Y p) (hpq : p + q ≠ 0) :
    DirectSum.decompose (GradedLinear.grading (R := R) (ι := ι) Y X).piece e.inv q = 0 :=
  decompose_inv_eq_zero_of_add_ne_zero e he (add_right_injective p) hpq

end IsoCancel

section IsoNat

variable {R : Type w} [Semiring R]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [GradedLinear R ℕ C]

/-- In an `ℕ`-graded `R`-linear category, any homogeneous isomorphism `e : X ≅ Y` out of an object
with `𝟙 X ≠ 0` has degree `0`, and its inverse also lies in degree `0`. -/
theorem deg_eq_zero_of_iso_nat {X Y : C} (e : X ≅ Y) {p : ℕ}
    (he : e.hom ∈ GradedLinear.homPiece R ℕ X Y p) (hX : 𝟙 X ≠ 0) :
    p = 0 ∧ e.inv ∈ GradedLinear.homPiece R ℕ Y X 0 := by
  have hp : p = 0 := by
    by_contra hp0
    exact hX (id_eq_zero_of_hom_mem_of_forall_add_ne_zero e he fun q ↦ by omega).2
  subst hp
  exact ⟨rfl, GradedLinear.mem_homPiece_of_decompose_eq_zero_of_ne fun q hq0 ↦
    decompose_inv_eq_zero_of_add_ne_zero_of_cancel e he (by omega)⟩

end IsoNat

section IsoAddGroup

variable {R : Type w} [Semiring R] {ι : Type uι} [DecidableEq ι] [AddGroup ι]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [GradedLinear R ι C]

/-- Over an additive group `ι`, the categorical inverse of an isomorphism `e : X ≅ Y` with
`e.hom ∈ homPiece R ι X Y p` automatically lies in degree `-p`. -/
theorem inv_mem_neg_of_hom_mem {X Y : C} (e : X ≅ Y) {p : ι}
    (he : e.hom ∈ GradedLinear.homPiece R ι X Y p) :
    e.inv ∈ GradedLinear.homPiece R ι Y X (-p) :=
  GradedLinear.mem_homPiece_of_decompose_eq_zero_of_ne fun _ hq ↦
    decompose_inv_eq_zero_of_add_ne_zero_of_cancel e he fun hpq ↦
      hq (eq_neg_of_add_eq_zero_right hpq)

/-- Over an additive group `ι`, `e.hom` has homogeneous degree `p` if and only if `e.inv` has
homogeneous degree `-p`. -/
theorem hom_mem_iff_inv_mem_neg {X Y : C} (e : X ≅ Y) (p : ι) :
    e.hom ∈ GradedLinear.homPiece R ι X Y p ↔ e.inv ∈ GradedLinear.homPiece R ι Y X (-p) :=
  ⟨inv_mem_neg_of_hom_mem e, fun h ↦ neg_neg p ▸ inv_mem_neg_of_hom_mem e.symm h⟩

/-- Conjugation `e.inv ≫ u ≫ e.hom` by an isomorphism `e : X ≅ Y` of degree `p` sends a degree-`r`
endomorphism of `X` into degree `-p + r + p` on `Y`. -/
theorem conj_mem_homPiece {X Y : C} (e : X ≅ Y) {p r : ι} {u : X ⟶ X}
    (he : e.hom ∈ GradedLinear.homPiece R ι X Y p) (hu : u ∈ GradedLinear.homPiece R ι X X r) :
    e.inv ≫ u ≫ e.hom ∈ GradedLinear.homPiece R ι Y Y (-p + r + p) := by
  rw [← Category.assoc]
  exact GradedLinear.comp_mem_homPiece
    (GradedLinear.comp_mem_homPiece (inv_mem_neg_of_hom_mem e he) hu) he

/-- Over an additive group `ι`, conjugation `u ↦ e.inv ≫ u ≫ e.hom` by an isomorphism `e : X ≅ Y`
with `e.hom ∈ homPiece R ι X Y p` defines an `R`-linear equivalence from `homPiece R ι X X r` to
`homPiece R ι Y Y (-p + r + p)`. -/
@[expose]
def conjPieceLinearEquiv {X Y : C} (e : X ≅ Y) {p : ι}
    (he : e.hom ∈ GradedLinear.homPiece R ι X Y p) (r : ι) :
    GradedLinear.homPiece R ι X X r ≃ₗ[R] GradedLinear.homPiece R ι Y Y (-p + r + p) where
  toFun u := ⟨e.inv ≫ u.1 ≫ e.hom, conj_mem_homPiece e he u.2⟩
  invFun v :=
    ⟨e.hom ≫ v.1 ≫ e.inv, by
      have hmem := GradedLinear.comp_mem_homPiece (GradedLinear.comp_mem_homPiece he v.2)
        (inv_mem_neg_of_hom_mem e he)
      have hdeg : (p + (-p + r + p)) + -p = r := by
        rw [← add_assoc p (-p + r) p, ← add_assoc p (-p) r, add_neg_cancel, zero_add,
          add_neg_cancel_right]
      rwa [Category.assoc, hdeg] at hmem⟩
  left_inv u := by ext; simp
  right_inv v := by ext; simp
  map_add' u₁ u₂ := by ext; simp [Preadditive.comp_add, Preadditive.add_comp]
  map_smul' c u := by ext; simp

/-- Structural unfolding of `conjPieceLinearEquiv`. -/
theorem conjPieceLinearEquiv_def {X Y : C} (e : X ≅ Y) {p : ι}
    (he : e.hom ∈ GradedLinear.homPiece R ι X Y p) (r : ι)
    (u : GradedLinear.homPiece R ι X X r) :
    conjPieceLinearEquiv e he r u = ⟨e.inv ≫ u.1 ≫ e.hom, conj_mem_homPiece e he u.2⟩ :=
  rfl

@[simp, grind =]
theorem coe_conjPieceLinearEquiv_apply {X Y : C} (e : X ≅ Y) {p : ι}
    (he : e.hom ∈ GradedLinear.homPiece R ι X Y p) (r : ι)
    (u : GradedLinear.homPiece R ι X X r) :
    (conjPieceLinearEquiv e he r u : Y ⟶ Y) = e.inv ≫ u.1 ≫ e.hom :=
  rfl

@[simp, grind =]
theorem coe_conjPieceLinearEquiv_symm_apply {X Y : C} (e : X ≅ Y) {p : ι}
    (he : e.hom ∈ GradedLinear.homPiece R ι X Y p) (r : ι)
    (v : GradedLinear.homPiece R ι Y Y (-p + r + p)) :
    ((conjPieceLinearEquiv e he r).symm v : X ⟶ X) = e.hom ≫ v.1 ≫ e.inv :=
  rfl

end IsoAddGroup

section IsoAddCommGroup

variable {R : Type w} [Semiring R] {ι : Type uι} [DecidableEq ι] [AddCommGroup ι]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [GradedLinear R ι C]

/-- Over an additive commutative group `ι`, conjugation `e.inv ≫ u ≫ e.hom` by a homogeneous
isomorphism `e : X ≅ Y` of degree `p` preserves degree `r`. -/
theorem conj_mem_homPiece_comm {X Y : C} (e : X ≅ Y) {p r : ι} {u : X ⟶ X}
    (he : e.hom ∈ GradedLinear.homPiece R ι X Y p) (hu : u ∈ GradedLinear.homPiece R ι X X r) :
    e.inv ≫ u ≫ e.hom ∈ GradedLinear.homPiece R ι Y Y r := by
  have hdeg : -p + r + p = r := by abel
  exact hdeg ▸ conj_mem_homPiece e he hu

/-- Over an additive commutative group `ι`, conjugation `u ↦ e.inv ≫ u ≫ e.hom` by any homogeneous
isomorphism `e : X ≅ Y` of degree `p` preserves every endomorphism degree `r : ι`. -/
@[expose]
def conjPieceLinearEquivComm {X Y : C} (e : X ≅ Y) {p : ι}
    (he : e.hom ∈ GradedLinear.homPiece R ι X Y p) (r : ι) :
    GradedLinear.homPiece R ι X X r ≃ₗ[R] GradedLinear.homPiece R ι Y Y r where
  toFun u := ⟨e.inv ≫ u.1 ≫ e.hom, conj_mem_homPiece_comm e he u.2⟩
  invFun v :=
    ⟨e.hom ≫ v.1 ≫ e.inv, by
      have hmem := GradedLinear.comp_mem_homPiece (GradedLinear.comp_mem_homPiece he v.2)
        (inv_mem_neg_of_hom_mem e he)
      have hdeg : p + r + -p = r := by abel
      rwa [Category.assoc, hdeg] at hmem⟩
  left_inv u := by ext; simp
  right_inv v := by ext; simp
  map_add' u₁ u₂ := by ext; simp [Preadditive.comp_add, Preadditive.add_comp]
  map_smul' c u := by ext; simp

/-- Structural unfolding of `conjPieceLinearEquivComm`. -/
theorem conjPieceLinearEquivComm_def {X Y : C} (e : X ≅ Y) {p : ι}
    (he : e.hom ∈ GradedLinear.homPiece R ι X Y p) (r : ι)
    (u : GradedLinear.homPiece R ι X X r) :
    conjPieceLinearEquivComm e he r u = ⟨e.inv ≫ u.1 ≫ e.hom, conj_mem_homPiece_comm e he u.2⟩ :=
  rfl

@[simp, grind =]
theorem coe_conjPieceLinearEquivComm_apply {X Y : C} (e : X ≅ Y) {p : ι}
    (he : e.hom ∈ GradedLinear.homPiece R ι X Y p) (r : ι)
    (u : GradedLinear.homPiece R ι X X r) :
    (conjPieceLinearEquivComm e he r u : Y ⟶ Y) = e.inv ≫ u.1 ≫ e.hom :=
  rfl

@[simp, grind =]
theorem coe_conjPieceLinearEquivComm_symm_apply {X Y : C} (e : X ≅ Y) {p : ι}
    (he : e.hom ∈ GradedLinear.homPiece R ι X Y p) (r : ι)
    (v : GradedLinear.homPiece R ι Y Y r) :
    ((conjPieceLinearEquivComm e he r).symm v : X ⟶ X) = e.hom ≫ v.1 ≫ e.inv :=
  rfl

@[simp, grind =]
theorem conjPieceLinearEquivComm_refl (X : C) (r : ι) :
    conjPieceLinearEquivComm (Iso.refl X) (GradedLinear.id_mem_homPiece X) r =
      LinearEquiv.refl R (GradedLinear.homPiece R ι X X r) := by
  ext; simp

/-- Symmetrizing `conjPieceLinearEquivComm e he r` agrees with conjugation by `e.symm`. -/
theorem conjPieceLinearEquivComm_symm {X Y : C} (e : X ≅ Y) {p : ι}
    (he : e.hom ∈ GradedLinear.homPiece R ι X Y p) (r : ι) :
    (conjPieceLinearEquivComm e he r).symm =
      conjPieceLinearEquivComm e.symm (inv_mem_neg_of_hom_mem e he) r := by
  ext; rfl

end IsoAddCommGroup

end PaperLib.CategoryTheory
