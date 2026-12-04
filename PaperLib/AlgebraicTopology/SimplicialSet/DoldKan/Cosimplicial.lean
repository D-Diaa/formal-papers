module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.AlgebraicTopology.DoldKan.Equivalence
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import TauCeti.AlgebraicTopology.DoldKan.Monoidal

import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# The Cosimplicial Dold–Kan Correspondence

This file establishes the cosimplicial Dold–Kan correspondence
`CosimplicialObject C ≌ CochainComplex C ℕ`, resolving the cosimplicial dualization TODO in
`Mathlib.AlgebraicTopology.DoldKan.Equivalence` for both idempotent complete preadditive categories
with finite products (pseudoabelian categories) and abelian categories, together with its split
retraction, cochain homotopy equivalence, and cohomology comparison with
`AlgebraicTopology.alternatingCofaceMapComplex`.

Dualizing a category `C` identifies cosimplicial objects in `C` with the opposite of simplicial
objects in `Cᵒᵖ` (`PaperLib.AlgebraicTopology.cosimplicialEquivSimplicialOp`), while
`HomologicalComplex.unopEquivalence C (ComplexShape.down ℕ)` identifies `(ChainComplex Cᵒᵖ ℕ)ᵒᵖ`
with `CochainComplex C ℕ` since `(ComplexShape.down ℕ).symm = ComplexShape.up ℕ` definitionally.
Under these identifications, the opposite of `AlgebraicTopology.alternatingFaceMapComplex Cᵒᵖ` is
naturally isomorphic to `AlgebraicTopology.alternatingCofaceMapComplex C` via degreewise identity
morphisms (`PaperLib.AlgebraicTopology.cosimplicialAlternatingIso`).

When `C` is preadditive, idempotent complete, and has finite products, `Cᵒᵖ` is preadditive,
idempotent complete, and has finite coproducts. Transporting the simplicial pseudoabelian Dold–Kan
equivalence `CategoryTheory.Idempotents.DoldKan.equivalence` on `Cᵒᵖ` yields the cosimplicial
Dold–Kan equivalence `PaperLib.CategoryTheory.Idempotents.DoldKan.cosimplicialEquivalence` between
`CosimplicialObject C` and `CochainComplex C ℕ`, with normalized cochain functor `cosimplicialN`
and inverse `cosimplicialΓ` preserving all limits and colimits. Contravariance reverses the
simplicial normalized-chain inclusion and projection of
`TauCeti.AlgebraicTopology.DoldKan.Monoidal`:
the simplicial projection `PInftyToN` on `Cᵒᵖ` transports to the cochain section
`cosimplicialNToAlternatingCoface`, while `inclusionN` transports to the cochain retraction
`alternatingCofaceToCosimplicialN`, exhibiting `cosimplicialN` as a functorial retract
(`retractCosimplicialN`) and termwise cochain homotopy equivalent
(`homotopyEquivCosimplicialNAlternatingCoface`) to `alternatingCofaceMapComplex C`.

Specializing to an abelian category `A` in `PaperLib.CategoryTheory.Abelian.DoldKan` yields the
abelian cosimplicial Dold–Kan equivalence and the natural cohomology isomorphism
`cosimplicialNHomologyIsoAlternatingCoface` in every degree `q : ℕ`. Finally, the concrete
two-term cochain complex `cosimplicialTwoTermComplex` (`ℤ ⟶ ℤ` given by multiplication by `2` in
degrees `0 → 1` and `0` in degrees `≥ 2`) provides a nontrivial example whose associated
cosimplicial object has non-zero first cohomology (`ℤ / 2ℤ`) and zero second cohomology.

## Main declarations

* `PaperLib.AlgebraicTopology.cosimplicialEquivSimplicialOp`: the categorical equivalence
  `CosimplicialObject C ≌ (SimplicialObject Cᵒᵖ)ᵒᵖ`.
* `PaperLib.AlgebraicTopology.cosimplicialAlternatingIso`: the natural isomorphism identifying the
  dualized alternating face map complex on `Cᵒᵖ` with `alternatingCofaceMapComplex C`.
* `PaperLib.CategoryTheory.Idempotents.DoldKan.cosimplicialN`,
  `PaperLib.CategoryTheory.Idempotents.DoldKan.cosimplicialΓ`,
  `PaperLib.CategoryTheory.Idempotents.DoldKan.cosimplicialEquivalence`: the pseudoabelian
  cosimplicial Dold–Kan functors and equivalence `CosimplicialObject C ≌ CochainComplex C ℕ`.
* `PaperLib.CategoryTheory.Idempotents.DoldKan.cosimplicialNToAlternatingCoface`,
  `PaperLib.CategoryTheory.Idempotents.DoldKan.alternatingCofaceToCosimplicialN`,
  `PaperLib.CategoryTheory.Idempotents.DoldKan.retractCosimplicialN`: the explicit section,
  retraction, and functorial retract making `cosimplicialN` a direct summand of
  `alternatingCofaceMapComplex C`.
* `PaperLib.CategoryTheory.Idempotents.DoldKan.homotopyEquivCosimplicialNAlternatingCoface`: the
  cochain homotopy equivalence between `cosimplicialN.obj X` and
  `(alternatingCofaceMapComplex C).obj X`.
* `PaperLib.CategoryTheory.Abelian.DoldKan.cosimplicialN`,
  `PaperLib.CategoryTheory.Abelian.DoldKan.cosimplicialΓ`,
  `PaperLib.CategoryTheory.Abelian.DoldKan.cosimplicialΓ_def`,
  `PaperLib.CategoryTheory.Abelian.DoldKan.cosimplicialEquivalence`: the cosimplicial Dold–Kan
  functors and equivalence for an abelian category `A`.
* `PaperLib.CategoryTheory.Abelian.DoldKan.cosimplicialNHomologyIsoAlternatingCoface`,
  `PaperLib.CategoryTheory.Abelian.DoldKan.cosimplicialNHomologyNatIsoAlternatingCoface`: the
  natural cohomology isomorphism `(cosimplicialN.obj X).homology q ≅
  ((alternatingCofaceMapComplex A).obj X).homology q`.
* `PaperLib.CategoryTheory.Abelian.DoldKan.cosimplicialTwoTermComplex`,
  `PaperLib.CategoryTheory.Abelian.DoldKan.not_isZero_alternatingCoface_twoTermComplex_homology_one`
  and
  `PaperLib.CategoryTheory.Abelian.DoldKan.isZero_alternatingCoface_twoTermComplex_homology_two`:
  concrete nontrivial example in `AddCommGrpCat.{0}` separating non-vanishing degree-`1` cohomology
  from vanishing degree-`2` cohomology.
-/

public section

noncomputable section

open CategoryTheory Category Limits Opposite HomologicalComplex
open scoped Simplicial ZeroObject

universe w' w v u

namespace PaperLib.AlgebraicTopology

open _root_.AlgebraicTopology

/-! ### Opposite cosimplicial–simplicial equivalence and alternating coface identification -/

section Equivalence

variable (C : Type u) [Category.{v} C]

/-- The equivalence `CosimplicialObject C ≌ (SimplicialObject Cᵒᵖ)ᵒᵖ` obtained by composing the
double-opposite equivalence on `CosimplicialObject C` with the opposite of
`AlgebraicTopology.cosimplicialSimplicialEquiv`. -/
@[expose]
def cosimplicialEquivSimplicialOp : CosimplicialObject C ≌ (SimplicialObject Cᵒᵖ)ᵒᵖ :=
  (opOpEquivalence (CosimplicialObject C)).symm.trans (cosimplicialSimplicialEquiv C).op

/-- Explicit formula for `PaperLib.AlgebraicTopology.cosimplicialEquivSimplicialOp`. -/
lemma cosimplicialEquivSimplicialOp_def :
    cosimplicialEquivSimplicialOp C =
      (opOpEquivalence (CosimplicialObject C)).symm.trans (cosimplicialSimplicialEquiv C).op :=
  rfl

/-- Action of `(cosimplicialEquivSimplicialOp C).functor` on objects. -/
@[simp, grind =]
lemma cosimplicialEquivSimplicialOp_functor_obj (X : CosimplicialObject C) :
    (cosimplicialEquivSimplicialOp C).functor.obj X =
      op ((cosimplicialSimplicialEquiv C).functor.obj (op X)) :=
  rfl

/-- Action of `(cosimplicialEquivSimplicialOp C).functor` on morphisms. -/
@[simp, grind =]
lemma cosimplicialEquivSimplicialOp_functor_map {X Y : CosimplicialObject C} (f : X ⟶ Y) :
    (cosimplicialEquivSimplicialOp C).functor.map f =
      ((cosimplicialSimplicialEquiv C).functor.map f.op).op :=
  rfl

/-- Action of `(cosimplicialEquivSimplicialOp C).inverse` on objects. -/
@[simp, grind =]
lemma cosimplicialEquivSimplicialOp_inverse_obj (Y : (SimplicialObject Cᵒᵖ)ᵒᵖ) :
    (cosimplicialEquivSimplicialOp C).inverse.obj Y =
      unop ((cosimplicialSimplicialEquiv C).inverse.obj (unop Y)) :=
  rfl

/-- Action of `(cosimplicialEquivSimplicialOp C).inverse` on morphisms. -/
@[simp, grind =]
lemma cosimplicialEquivSimplicialOp_inverse_map {X Y : (SimplicialObject Cᵒᵖ)ᵒᵖ} (f : X ⟶ Y) :
    (cosimplicialEquivSimplicialOp C).inverse.map f =
      ((cosimplicialSimplicialEquiv C).inverse.map f.unop).unop :=
  rfl

end Equivalence

section AlternatingCoface

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- **Alternating coface identification**: transporting `alternatingFaceMapComplex Cᵒᵖ` along
`cosimplicialEquivSimplicialOp C` and `HomologicalComplex.unopEquivalence C (ComplexShape.down ℕ)`
is naturally isomorphic to `alternatingCofaceMapComplex C` via degreewise identity morphisms. -/
def cosimplicialAlternatingIso :
    (cosimplicialEquivSimplicialOp C).functor ⋙
      (alternatingFaceMapComplex Cᵒᵖ).op ⋙
        (HomologicalComplex.unopEquivalence C (ComplexShape.down ℕ)).functor ≅
      alternatingCofaceMapComplex C :=
  NatIso.ofComponents
    (fun X ↦ HomologicalComplex.Hom.isoOfComponents (fun n ↦ Iso.refl (X.obj ⦋n⦌)) (by
      rintro i j (rfl : i + 1 = j)
      let Y := (cosimplicialSimplicialEquiv C).functor.obj (op X)
      have hd : AlternatingFaceMapComplex.objD Y i =
          ((alternatingFaceMapComplex Cᵒᵖ).obj Y).d (i + 1) i :=
        (ChainComplex.of_d (fun n ↦ Y.obj (op ⦋n⦌)) (AlternatingFaceMapComplex.objD Y) i).symm
      exact (Category.id_comp _).trans <|
        (CochainComplex.of_d _ _ i).trans <|
          (AlternatingCofaceMapComplex.d_eq_unop_d X i).trans <|
            (congrArg Quiver.Hom.unop hd).trans (Category.comp_id _).symm))
    (fun {_ _} _ ↦ by
      ext n
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Degreewise component of `(cosimplicialAlternatingIso C).hom` is the identity. -/
@[simp, grind =]
lemma cosimplicialAlternatingIso_hom_app_f (X : CosimplicialObject C) (n : ℕ) :
    ((cosimplicialAlternatingIso C).hom.app X).f n = 𝟙 (X.obj ⦋n⦌) := by
  rw [cosimplicialAlternatingIso.eq_def]
  rfl

/-- Degreewise component of `(cosimplicialAlternatingIso C).inv` is the identity. -/
@[simp, grind =]
lemma cosimplicialAlternatingIso_inv_app_f (X : CosimplicialObject C) (n : ℕ) :
    ((cosimplicialAlternatingIso C).inv.app X).f n = 𝟙 (X.obj ⦋n⦌) := by
  rw [cosimplicialAlternatingIso.eq_def]
  rfl

end AlternatingCoface

end PaperLib.AlgebraicTopology

namespace PaperLib.CategoryTheory.Idempotents.DoldKan

open PaperLib.AlgebraicTopology _root_.AlgebraicTopology _root_.CategoryTheory.Idempotents.DoldKan

/-! ### Pseudoabelian cosimplicial Dold–Kan correspondence and split coface retraction -/

variable {C : Type u} [Category.{v} C] [Preadditive C] [IsIdempotentComplete C]
  [HasFiniteProducts C]

/-- The normalized cochain functor `CosimplicialObject C ⥤ CochainComplex C ℕ` of the
pseudoabelian cosimplicial Dold–Kan correspondence, obtained by transporting the simplicial
normalized chain functor `CategoryTheory.Idempotents.DoldKan.N` on `Cᵒᵖ`. -/
@[expose]
def cosimplicialN : CosimplicialObject C ⥤ CochainComplex C ℕ :=
  (cosimplicialEquivSimplicialOp C).functor ⋙
    (N (C := Cᵒᵖ)).op ⋙
      (HomologicalComplex.unopEquivalence C (ComplexShape.down ℕ)).functor

/-- Explicit functor-composition formula for
`PaperLib.CategoryTheory.Idempotents.DoldKan.cosimplicialN`. -/
lemma cosimplicialN_def :
    cosimplicialN (C := C) =
      (cosimplicialEquivSimplicialOp C).functor ⋙
        (N (C := Cᵒᵖ)).op ⋙
          (HomologicalComplex.unopEquivalence C (ComplexShape.down ℕ)).functor :=
  rfl

/-- The inverse functor `CochainComplex C ℕ ⥤ CosimplicialObject C` of the pseudoabelian
cosimplicial Dold–Kan correspondence, obtained by transporting
`CategoryTheory.Idempotents.DoldKan.Γ`
on `Cᵒᵖ`. -/
@[expose]
def cosimplicialΓ : CochainComplex C ℕ ⥤ CosimplicialObject C :=
  ((HomologicalComplex.unopEquivalence C (ComplexShape.down ℕ)).inverse ⋙
    (Γ (C := Cᵒᵖ)).op) ⋙
      (cosimplicialEquivSimplicialOp C).inverse

/-- Explicit functor-composition formula for
`PaperLib.CategoryTheory.Idempotents.DoldKan.cosimplicialΓ`. -/
lemma cosimplicialΓ_def :
    cosimplicialΓ (C := C) =
      ((HomologicalComplex.unopEquivalence C (ComplexShape.down ℕ)).inverse ⋙
        (Γ (C := Cᵒᵖ)).op) ⋙
          (cosimplicialEquivSimplicialOp C).inverse :=
  rfl

/-- **The pseudoabelian cosimplicial Dold–Kan equivalence**: for any idempotent complete
preadditive category `C` with finite products, the category of cosimplicial objects in `C` is
equivalent to the category of nonnegatively graded cochain complexes in `C`. -/
@[expose]
def cosimplicialEquivalence : CosimplicialObject C ≌ CochainComplex C ℕ :=
  (cosimplicialEquivSimplicialOp C).trans <|
    (equivalence (C := Cᵒᵖ)).op.trans
      (HomologicalComplex.unopEquivalence C (ComplexShape.down ℕ))

/-- Explicit equivalence-composition formula for
`PaperLib.CategoryTheory.Idempotents.DoldKan.cosimplicialEquivalence`. -/
lemma cosimplicialEquivalence_def :
    cosimplicialEquivalence (C := C) =
      (cosimplicialEquivSimplicialOp C).trans
        ((equivalence (C := Cᵒᵖ)).op.trans
          (HomologicalComplex.unopEquivalence C (ComplexShape.down ℕ))) :=
  rfl

/-- The forward functor of `Idempotents.DoldKan.cosimplicialEquivalence` is `cosimplicialN`. -/
@[simp, grind =]
lemma cosimplicialEquivalence_functor :
    (cosimplicialEquivalence (C := C)).functor = cosimplicialN :=
  rfl

/-- The inverse functor of `Idempotents.DoldKan.cosimplicialEquivalence` is `cosimplicialΓ`. -/
@[simp, grind =]
lemma cosimplicialEquivalence_inverse :
    (cosimplicialEquivalence (C := C)).inverse = cosimplicialΓ :=
  rfl

/-- The normalized cochain functor `cosimplicialN` is an equivalence of categories. -/
instance instIsEquivalenceCosimplicialN : (cosimplicialN (C := C)).IsEquivalence :=
  (cosimplicialEquivalence (C := C)).isEquivalence_functor

/-- The inverse Dold–Kan functor `cosimplicialΓ` is an equivalence of categories. -/
instance instIsEquivalenceCosimplicialΓ : (cosimplicialΓ (C := C)).IsEquivalence :=
  (cosimplicialEquivalence (C := C)).isEquivalence_inverse

/-- Being an equivalence functor, `cosimplicialN` preserves limits of arbitrary size. -/
instance instPreservesLimitsOfSizeCosimplicialN :
    PreservesLimitsOfSize.{w', w} (cosimplicialN (C := C)) :=
  inferInstance

/-- Being an equivalence functor, `cosimplicialN` preserves colimits of arbitrary size. -/
instance instPreservesColimitsOfSizeCosimplicialN :
    PreservesColimitsOfSize.{w', w} (cosimplicialN (C := C)) :=
  inferInstance

/-- Being an equivalence functor, `cosimplicialΓ` preserves limits of arbitrary size. -/
instance instPreservesLimitsOfSizeCosimplicialΓ :
    PreservesLimitsOfSize.{w', w} (cosimplicialΓ (C := C)) :=
  inferInstance

/-- Being an equivalence functor, `cosimplicialΓ` preserves colimits of arbitrary size. -/
instance instPreservesColimitsOfSizeCosimplicialΓ :
    PreservesColimitsOfSize.{w', w} (cosimplicialΓ (C := C)) :=
  inferInstance

/-- The natural section embedding the normalized cochain functor `cosimplicialN` into
`alternatingCofaceMapComplex C`, obtained by dualizing `PInftyToN` on `Cᵒᵖ` across
`cosimplicialAlternatingIso C`. -/
@[expose]
def cosimplicialNToAlternatingCoface :
    (cosimplicialN : CosimplicialObject C ⥤ _) ⟶ alternatingCofaceMapComplex C :=
  Functor.whiskerLeft (cosimplicialEquivSimplicialOp C).functor
    (Functor.whiskerRight (NatTrans.op (PInftyToN (C := Cᵒᵖ)))
      (HomologicalComplex.unopEquivalence C (ComplexShape.down ℕ)).functor) ≫
    (cosimplicialAlternatingIso C).hom

/-- Explicit formula for
`PaperLib.CategoryTheory.Idempotents.DoldKan.cosimplicialNToAlternatingCoface`. -/
lemma cosimplicialNToAlternatingCoface_def :
    cosimplicialNToAlternatingCoface (C := C) =
      Functor.whiskerLeft (cosimplicialEquivSimplicialOp C).functor
        (Functor.whiskerRight (NatTrans.op (PInftyToN (C := Cᵒᵖ)))
          (HomologicalComplex.unopEquivalence C (ComplexShape.down ℕ)).functor) ≫
        (cosimplicialAlternatingIso C).hom :=
  rfl

/-- The natural retraction projecting `alternatingCofaceMapComplex C` onto the normalized cochain
functor `cosimplicialN`, obtained by dualizing `inclusionN` on `Cᵒᵖ` across
`cosimplicialAlternatingIso C`. -/
@[expose]
def alternatingCofaceToCosimplicialN :
    alternatingCofaceMapComplex C ⟶ (cosimplicialN : CosimplicialObject C ⥤ _) :=
  (cosimplicialAlternatingIso C).inv ≫
    Functor.whiskerLeft (cosimplicialEquivSimplicialOp C).functor
      (Functor.whiskerRight (NatTrans.op (inclusionN (C := Cᵒᵖ)))
        (HomologicalComplex.unopEquivalence C (ComplexShape.down ℕ)).functor)

/-- Explicit formula for
`PaperLib.CategoryTheory.Idempotents.DoldKan.alternatingCofaceToCosimplicialN`. -/
lemma alternatingCofaceToCosimplicialN_def :
    alternatingCofaceToCosimplicialN (C := C) =
      (cosimplicialAlternatingIso C).inv ≫
        Functor.whiskerLeft (cosimplicialEquivSimplicialOp C).functor
          (Functor.whiskerRight (NatTrans.op (inclusionN (C := Cᵒᵖ)))
            (HomologicalComplex.unopEquivalence C (ComplexShape.down ℕ)).functor) :=
  rfl

/-- **Split coface retraction identity**: `alternatingCofaceToCosimplicialN` is a left inverse to
`cosimplicialNToAlternatingCoface`. -/
@[reassoc (attr := simp)]
lemma cosimplicialNToAlternatingCoface_comp_alternatingCofaceToCosimplicialN :
    cosimplicialNToAlternatingCoface (C := C) ≫ alternatingCofaceToCosimplicialN = 𝟙 _ := by
  ext X : 2
  let Y : SimplicialObject Cᵒᵖ := unop ((cosimplicialEquivSimplicialOp C).functor.obj X)
  let U := (HomologicalComplex.unopEquivalence C (ComplexShape.down ℕ)).functor
  exact (Category.assoc _ _ _).trans <|
    (congrArg (U.map (PInftyToN.app Y).op ≫ ·)
      (Iso.hom_inv_id_app_assoc (cosimplicialAlternatingIso C) X
        (U.map (inclusionN.app Y).op))).trans <|
      (U.map_comp _ _).symm.trans <|
        (congrArg U.map (op_comp.symm.trans
          ((congrArg Quiver.Hom.op (inclusionN_app_comp_PInftyToN_app Y)).trans op_id))).trans
          (U.map_id _)

/-- Objectwise split retraction identity for `cosimplicialN` inside
`alternatingCofaceMapComplex C`. -/
@[reassoc (attr := simp)]
lemma cosimplicialNToAlternatingCoface_app_retract (X : CosimplicialObject C) :
    cosimplicialNToAlternatingCoface.app X ≫ alternatingCofaceToCosimplicialN.app X =
      𝟙 (cosimplicialN.obj X) :=
  NatTrans.congr_app cosimplicialNToAlternatingCoface_comp_alternatingCofaceToCosimplicialN X

/-- The normalized cochain functor `cosimplicialN` is a functorial retract of
`alternatingCofaceMapComplex C`. -/
def retractCosimplicialN :
    Retract (cosimplicialN (C := C)) (alternatingCofaceMapComplex C) where
  i := cosimplicialNToAlternatingCoface
  r := alternatingCofaceToCosimplicialN
  retract := cosimplicialNToAlternatingCoface_comp_alternatingCofaceToCosimplicialN

/-- The section of `retractCosimplicialN` is `cosimplicialNToAlternatingCoface`. -/
@[simp, grind =]
lemma retractCosimplicialN_i :
    (retractCosimplicialN (C := C)).i = cosimplicialNToAlternatingCoface := by
  rw [retractCosimplicialN.eq_def]

/-- The retraction of `retractCosimplicialN` is `alternatingCofaceToCosimplicialN`. -/
@[simp, grind =]
lemma retractCosimplicialN_r :
    (retractCosimplicialN (C := C)).r = alternatingCofaceToCosimplicialN := by
  rw [retractCosimplicialN.eq_def]

/-! ### Cochain homotopy equivalence with the alternating coface map complex -/

/-- The idempotent endomorphism on `(alternatingCofaceMapComplex C).obj X` factoring through
`cosimplicialN.obj X` is cochain homotopic to the identity, obtained by conjugating
`Homotopy.unop (AlgebraicTopology.DoldKan.homotopyPInftyToId Y)` across
`(cosimplicialAlternatingIso C).app X`. -/
def homotopyCosimplicialPInftyToId (X : CosimplicialObject C) :
    Homotopy (alternatingCofaceToCosimplicialN.app X ≫ cosimplicialNToAlternatingCoface.app X)
      (𝟙 ((alternatingCofaceMapComplex C).obj X)) := by
  let Y : SimplicialObject Cᵒᵖ := unop ((cosimplicialEquivSimplicialOp C).functor.obj X)
  let U := HomologicalComplex.unopFunctor C (ComplexShape.down ℕ)
  let e : U.obj (op ((alternatingFaceMapComplex Cᵒᵖ).obj Y)) ≅
      (alternatingCofaceMapComplex C).obj X := (cosimplicialAlternatingIso C).app X
  have hmid : U.map (inclusionN.app Y).op ≫ U.map (PInftyToN.app Y).op =
      U.map (_root_.AlgebraicTopology.DoldKan.PInfty (X := Y)).op :=
    (U.map_comp _ _).symm.trans <|
      congrArg U.map (op_comp.symm.trans
        (congrArg Quiver.Hom.op (PInftyToN_app_comp_inclusionN_app Y)))
  have hcomp :
      alternatingCofaceToCosimplicialN.app X ≫ cosimplicialNToAlternatingCoface.app X =
        e.inv ≫ U.map (_root_.AlgebraicTopology.DoldKan.PInfty (X := Y)).op ≫ e.hom :=
    (Category.assoc _ _ _).trans <|
      congrArg (e.inv ≫ ·) ((Category.assoc _ _ _).symm.trans (hmid =≫ e.hom))
  have hid : e.inv ≫ U.map (𝟙 ((alternatingFaceMapComplex Cᵒᵖ).obj Y)).op ≫ e.hom =
      𝟙 ((alternatingCofaceMapComplex C).obj X) :=
    (congrArg (fun g ↦ e.inv ≫ g ≫ e.hom) ((congrArg U.map op_id).trans (U.map_id _))).trans <|
      (congrArg (e.inv ≫ ·) (Category.id_comp e.hom)).trans e.inv_hom_id
  exact (Homotopy.ofEq hcomp).trans <|
    (((Homotopy.unop (_root_.AlgebraicTopology.DoldKan.homotopyPInftyToId Y)).compRight
      e.hom).compLeft e.inv).trans (Homotopy.ofEq hid)

/-- **Cochain homotopy equivalence**: for every cosimplicial object `X` in an idempotent complete
preadditive category `C` with finite products, the normalized cochain complex `cosimplicialN.obj X`
is cochain homotopy equivalent to `(alternatingCofaceMapComplex C).obj X`. -/
def homotopyEquivCosimplicialNAlternatingCoface (X : CosimplicialObject C) :
    HomotopyEquiv (cosimplicialN.obj X) ((alternatingCofaceMapComplex C).obj X) where
  hom := cosimplicialNToAlternatingCoface.app X
  inv := alternatingCofaceToCosimplicialN.app X
  homotopyHomInvId := Homotopy.ofEq (cosimplicialNToAlternatingCoface_app_retract X)
  homotopyInvHomId := homotopyCosimplicialPInftyToId X

/-- Forward morphism of `homotopyEquivCosimplicialNAlternatingCoface X`. -/
@[simp, grind =]
lemma homotopyEquivCosimplicialNAlternatingCoface_hom (X : CosimplicialObject C) :
    (homotopyEquivCosimplicialNAlternatingCoface X).hom =
      cosimplicialNToAlternatingCoface.app X := by
  rw [homotopyEquivCosimplicialNAlternatingCoface.eq_def]

/-- Inverse morphism of `homotopyEquivCosimplicialNAlternatingCoface X`. -/
@[simp, grind =]
lemma homotopyEquivCosimplicialNAlternatingCoface_inv (X : CosimplicialObject C) :
    (homotopyEquivCosimplicialNAlternatingCoface X).inv =
      alternatingCofaceToCosimplicialN.app X := by
  rw [homotopyEquivCosimplicialNAlternatingCoface.eq_def]

end PaperLib.CategoryTheory.Idempotents.DoldKan

namespace PaperLib.CategoryTheory.Abelian.DoldKan

open PaperLib.AlgebraicTopology _root_.AlgebraicTopology

/-! ### Abelian cosimplicial Dold–Kan correspondence, cohomology comparison, and example -/

section Abelian

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The normalized cochain functor `CosimplicialObject A ⥤ CochainComplex A ℕ` of the cosimplicial
Dold–Kan correspondence for an abelian category `A`. -/
@[expose]
def cosimplicialN : CosimplicialObject A ⥤ CochainComplex A ℕ :=
  Idempotents.DoldKan.cosimplicialN

/-- Explicit formula for `PaperLib.CategoryTheory.Abelian.DoldKan.cosimplicialN`. -/
lemma cosimplicialN_def :
    cosimplicialN (A := A) = Idempotents.DoldKan.cosimplicialN :=
  rfl

/-- The inverse functor `CochainComplex A ℕ ⥤ CosimplicialObject A` of the cosimplicial Dold–Kan
correspondence for an abelian category `A`. -/
@[expose]
def cosimplicialΓ : CochainComplex A ℕ ⥤ CosimplicialObject A :=
  Idempotents.DoldKan.cosimplicialΓ

/-- Explicit formula for `PaperLib.CategoryTheory.Abelian.DoldKan.cosimplicialΓ`. -/
lemma cosimplicialΓ_def :
    cosimplicialΓ (A := A) = Idempotents.DoldKan.cosimplicialΓ :=
  rfl

/-- **The abelian cosimplicial Dold–Kan equivalence**: for any abelian category `A`, the category
of cosimplicial objects in `A` is equivalent to the category of nonnegatively graded cochain
complexes in `A`. -/
@[expose]
def cosimplicialEquivalence : CosimplicialObject A ≌ CochainComplex A ℕ :=
  Idempotents.DoldKan.cosimplicialEquivalence

/-- Explicit formula for `PaperLib.CategoryTheory.Abelian.DoldKan.cosimplicialEquivalence`. -/
lemma cosimplicialEquivalence_def :
    cosimplicialEquivalence (A := A) = Idempotents.DoldKan.cosimplicialEquivalence :=
  rfl

/-- The forward functor of `Abelian.DoldKan.cosimplicialEquivalence` is `cosimplicialN`. -/
@[simp, grind =]
lemma cosimplicialEquivalence_functor :
    (cosimplicialEquivalence (A := A)).functor = cosimplicialN :=
  rfl

/-- The inverse functor of `Abelian.DoldKan.cosimplicialEquivalence` is `cosimplicialΓ`. -/
@[simp, grind =]
lemma cosimplicialEquivalence_inverse :
    (cosimplicialEquivalence (A := A)).inverse = cosimplicialΓ :=
  rfl

/-- In an abelian category, `cosimplicialN` is an equivalence of categories. -/
instance instIsEquivalenceCosimplicialN : (cosimplicialN (A := A)).IsEquivalence :=
  (cosimplicialEquivalence (A := A)).isEquivalence_functor

/-- In an abelian category, `cosimplicialΓ` is an equivalence of categories. -/
instance instIsEquivalenceCosimplicialΓ : (cosimplicialΓ (A := A)).IsEquivalence :=
  (cosimplicialEquivalence (A := A)).isEquivalence_inverse

/-- In an abelian category, `cosimplicialN` preserves limits of arbitrary size. -/
instance instPreservesLimitsOfSizeCosimplicialN :
    PreservesLimitsOfSize.{w', w} (cosimplicialN (A := A)) :=
  inferInstance

/-- In an abelian category, `cosimplicialN` preserves colimits of arbitrary size. -/
instance instPreservesColimitsOfSizeCosimplicialN :
    PreservesColimitsOfSize.{w', w} (cosimplicialN (A := A)) :=
  inferInstance

/-- In an abelian category, `cosimplicialΓ` preserves limits of arbitrary size. -/
instance instPreservesLimitsOfSizeCosimplicialΓ :
    PreservesLimitsOfSize.{w', w} (cosimplicialΓ (A := A)) :=
  inferInstance

/-- In an abelian category, `cosimplicialΓ` preserves colimits of arbitrary size. -/
instance instPreservesColimitsOfSizeCosimplicialΓ :
    PreservesColimitsOfSize.{w', w} (cosimplicialΓ (A := A)) :=
  inferInstance

/-- **Cohomology comparison isomorphism**: for any cosimplicial object `X` in an abelian category
`A` and degree `q : ℕ`, the `q`-th cohomology of `cosimplicialN.obj X` is canonically isomorphic to
the `q`-th cohomology of `(alternatingCofaceMapComplex A).obj X`. -/
def cosimplicialNHomologyIsoAlternatingCoface (X : CosimplicialObject A) (q : ℕ) :
    (cosimplicialN.obj X).homology q ≅ ((alternatingCofaceMapComplex A).obj X).homology q :=
  (Idempotents.DoldKan.homotopyEquivCosimplicialNAlternatingCoface X).toHomologyIso q

/-- Forward morphism of `cosimplicialNHomologyIsoAlternatingCoface X q`. -/
@[simp, grind =]
lemma cosimplicialNHomologyIsoAlternatingCoface_hom (X : CosimplicialObject A) (q : ℕ) :
    (cosimplicialNHomologyIsoAlternatingCoface X q).hom =
      homologyMap (Idempotents.DoldKan.cosimplicialNToAlternatingCoface.app X) q := by
  rw [cosimplicialNHomologyIsoAlternatingCoface.eq_def]
  rfl

/-- Inverse morphism of `cosimplicialNHomologyIsoAlternatingCoface X q`. -/
@[simp, grind =]
lemma cosimplicialNHomologyIsoAlternatingCoface_inv (X : CosimplicialObject A) (q : ℕ) :
    (cosimplicialNHomologyIsoAlternatingCoface X q).inv =
      homologyMap (Idempotents.DoldKan.alternatingCofaceToCosimplicialN.app X) q := by
  rw [cosimplicialNHomologyIsoAlternatingCoface.eq_def]
  rfl

/-- Naturality in `X` of the forward cohomology isomorphism
`cosimplicialNHomologyIsoAlternatingCoface`. -/
@[reassoc]
lemma cosimplicialNHomologyIsoAlternatingCoface_hom_naturality
    {X Y : CosimplicialObject A} (f : X ⟶ Y) (q : ℕ) :
    homologyMap (cosimplicialN.map f) q ≫ (cosimplicialNHomologyIsoAlternatingCoface Y q).hom =
      (cosimplicialNHomologyIsoAlternatingCoface X q).hom ≫
        homologyMap ((alternatingCofaceMapComplex A).map f) q :=
  (homologyMap_comp (cosimplicialN.map f)
    (Idempotents.DoldKan.cosimplicialNToAlternatingCoface.app Y) q).symm.trans <|
    (congrArg (fun φ ↦ homologyMap φ q)
      (Idempotents.DoldKan.cosimplicialNToAlternatingCoface.naturality f)).trans
      (homologyMap_comp (Idempotents.DoldKan.cosimplicialNToAlternatingCoface.app X)
        ((alternatingCofaceMapComplex A).map f) q)

/-- Naturality in `X` of the inverse cohomology isomorphism
`cosimplicialNHomologyIsoAlternatingCoface`. -/
@[reassoc]
lemma cosimplicialNHomologyIsoAlternatingCoface_inv_naturality
    {X Y : CosimplicialObject A} (f : X ⟶ Y) (q : ℕ) :
    homologyMap ((alternatingCofaceMapComplex A).map f) q ≫
      (cosimplicialNHomologyIsoAlternatingCoface Y q).inv =
      (cosimplicialNHomologyIsoAlternatingCoface X q).inv ≫ homologyMap (cosimplicialN.map f) q :=
  (homologyMap_comp ((alternatingCofaceMapComplex A).map f)
    (Idempotents.DoldKan.alternatingCofaceToCosimplicialN.app Y) q).symm.trans <|
    (congrArg (fun φ ↦ homologyMap φ q)
      (Idempotents.DoldKan.alternatingCofaceToCosimplicialN.naturality f)).trans
      (homologyMap_comp (Idempotents.DoldKan.alternatingCofaceToCosimplicialN.app X)
        (cosimplicialN.map f) q)

/-- Bundled natural isomorphism between the `q`-th cohomology functors of `cosimplicialN` and
`alternatingCofaceMapComplex A`. -/
def cosimplicialNHomologyNatIsoAlternatingCoface (q : ℕ) :
    cosimplicialN (A := A) ⋙ HomologicalComplex.homologyFunctor A (ComplexShape.up ℕ) q ≅
      alternatingCofaceMapComplex A ⋙ HomologicalComplex.homologyFunctor A (ComplexShape.up ℕ) q :=
  NatIso.ofComponents (fun X ↦ cosimplicialNHomologyIsoAlternatingCoface X q)
    (fun f ↦ cosimplicialNHomologyIsoAlternatingCoface_hom_naturality f q)

/-- Component of `cosimplicialNHomologyNatIsoAlternatingCoface q` at `X`. -/
@[simp, grind =]
lemma cosimplicialNHomologyNatIsoAlternatingCoface_app (X : CosimplicialObject A) (q : ℕ) :
    (cosimplicialNHomologyNatIsoAlternatingCoface (A := A) q).app X =
      cosimplicialNHomologyIsoAlternatingCoface X q :=
  Iso.ext rfl

/-- Evaluating the alternating coface map complex on `cosimplicialΓ.obj K` recovers the cohomology
of any cochain complex `K` in every degree `q : ℕ`. -/
def alternatingCofaceCosimplicialΓHomologyIso (K : CochainComplex A ℕ) (q : ℕ) :
    ((alternatingCofaceMapComplex A).obj (cosimplicialΓ.obj K)).homology q ≅ K.homology q :=
  (cosimplicialNHomologyIsoAlternatingCoface (cosimplicialΓ.obj K) q).symm ≪≫
    (HomologicalComplex.homologyFunctor A (ComplexShape.up ℕ) q).mapIso
      (cosimplicialEquivalence.counitIso.app K)

end Abelian

section Example

/-- Concrete nontrivial two-term cochain complex of abelian groups `ℤ ⟶ ℤ ⟶ 0 ⟶ ⋯` concentrated
in degrees `0` and `1` with differential `0 → 1` given by multiplication by `2`, and zero in
degrees `≥ 2`. -/
@[expose]
def cosimplicialTwoTermComplex : CochainComplex AddCommGrpCat.{0} ℕ :=
  CochainComplex.of
    (fun
      | 0 => AddCommGrpCat.of ℤ
      | 1 => AddCommGrpCat.of ℤ
      | _ + 2 => 0)
    (fun
      | 0 => (2 : ℕ) • 𝟙 (AddCommGrpCat.of ℤ)
      | _ + 1 => 0)
    (fun
      | 0 => comp_zero
      | _ + 1 => zero_comp)

/-- Explicit `CochainComplex.of` formula for `cosimplicialTwoTermComplex`. -/
lemma cosimplicialTwoTermComplex_def :
    cosimplicialTwoTermComplex =
      CochainComplex.of
        (fun
          | 0 => AddCommGrpCat.of ℤ
          | 1 => AddCommGrpCat.of ℤ
          | _ + 2 => 0)
        (fun
          | 0 => (2 : ℕ) • 𝟙 (AddCommGrpCat.of ℤ)
          | _ + 1 => 0)
        (fun
          | 0 => comp_zero
          | _ + 1 => zero_comp) :=
  rfl

/-- The degree `0 → 1` differential of `cosimplicialTwoTermComplex` is multiplication by `2`. -/
@[simp, grind =]
lemma cosimplicialTwoTermComplex_d_zero_one :
    cosimplicialTwoTermComplex.d 0 1 = (2 : ℕ) • 𝟙 (AddCommGrpCat.of ℤ) := by
  dsimp [cosimplicialTwoTermComplex]
  exact CochainComplex.of_d _ _ 0

/-- Degree `0` of `cosimplicialTwoTermComplex` is the nontrivial group `ℤ`. -/
instance instNontrivialCosimplicialTwoTermComplexXZero :
    Nontrivial (cosimplicialTwoTermComplex.X 0) :=
  inferInstanceAs (Nontrivial ℤ)

/-- **Non-vanishing first cohomology**: for the cosimplicial abelian group associated under
`cosimplicialΓ` to `cosimplicialTwoTermComplex`, the first cohomology of its alternating coface map
complex is non-zero (representing `ℤ / 2ℤ`). -/
theorem not_isZero_alternatingCoface_twoTermComplex_homology_one :
    ¬ IsZero (((alternatingCofaceMapComplex AddCommGrpCat.{0}).obj
      (cosimplicialΓ.obj cosimplicialTwoTermComplex)).homology 1) := by
  rw [(alternatingCofaceCosimplicialΓHomologyIso cosimplicialTwoTermComplex 1).isZero_iff]
  change ¬ IsZero (cosimplicialTwoTermComplex.sc 1).homology
  rw [← ShortComplex.exact_iff_isZero_homology]
  intro hex
  have hex' : (cosimplicialTwoTermComplex.sc' 0 1 2).Exact :=
    ShortComplex.exact_of_iso (cosimplicialTwoTermComplex.isoSc' 0 1 2 (by simp) (by simp)) hex
  rw [ShortComplex.ab_exact_iff] at hex'
  have hg : (cosimplicialTwoTermComplex.sc' 0 1 2).g (1 : ℤ) = 0 :=
    DFunLike.congr_fun
      (congrArg ConcreteCategory.hom
        ((isZero_zero AddCommGrpCat.{0}).eq_of_tgt (cosimplicialTwoTermComplex.sc' 0 1 2).g 0))
      (1 : ℤ)
  obtain ⟨k : ℤ, hk⟩ := hex' (1 : ℤ) hg
  have hd0 : (cosimplicialTwoTermComplex.sc' 0 1 2).f = (2 : ℕ) • 𝟙 (AddCommGrpCat.of ℤ) :=
    cosimplicialTwoTermComplex_d_zero_one
  have hk0 : ((2 : ℕ) • 𝟙 (AddCommGrpCat.of ℤ)).hom k = 1 :=
    (DFunLike.congr_fun (congrArg ConcreteCategory.hom hd0) k).symm.trans hk
  have hk' : k + k = 1 := by
    simpa [two_nsmul] using hk0
  omega

/-- The first cohomology of `(alternatingCofaceMapComplex AddCommGrpCat.{0}).obj` on
`cosimplicialΓ.obj cosimplicialTwoTermComplex` is a nontrivial abelian group. -/
instance instNontrivialAlternatingCofaceTwoTermComplexHomologyOne :
    Nontrivial (((alternatingCofaceMapComplex AddCommGrpCat.{0}).obj
      (cosimplicialΓ.obj cosimplicialTwoTermComplex)).homology 1) := by
  by_contra! hsub
  apply not_isZero_alternatingCoface_twoTermComplex_homology_one
  refine
    { unique_to := fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ ?_⟩⟩
      unique_from := fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ ?_⟩⟩ }
  · ext x
    rw [hsub.elim x 0, map_zero]
    rfl
  · ext x
    exact hsub.elim (f x) 0

/-- **Vanishing second cohomology**: for the cosimplicial abelian group associated under
`cosimplicialΓ` to `cosimplicialTwoTermComplex`, the second cohomology of its alternating coface
map complex is zero. -/
theorem isZero_alternatingCoface_twoTermComplex_homology_two :
    IsZero (((alternatingCofaceMapComplex AddCommGrpCat.{0}).obj
      (cosimplicialΓ.obj cosimplicialTwoTermComplex)).homology 2) := by
  rw [(alternatingCofaceCosimplicialΓHomologyIso cosimplicialTwoTermComplex 2).isZero_iff]
  exact ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_zero AddCommGrpCat.{0})

end Example

end PaperLib.CategoryTheory.Abelian.DoldKan

end
