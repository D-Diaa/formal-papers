/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialSet.DoldKan.CochainShift
public import PaperLib.AlgebraicTopology.SimplicialSet.DoldKan.Cosimplicial
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Relative

import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.Preadditive
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import TauCeti.Algebra.Homology.LinearYoneda
import TauCeti.Algebra.Homology.Opposite
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Cosimplicial Dold–Kan, Cochain-to-Chain Shift, and Linear Dual Bridge

This module bridges the cosimplicial Dold–Kan correspondence
(`PaperLib.AlgebraicTopology.SimplicialSet.DoldKan.Cosimplicial`), the homological
cochain-to-chain shift functor `PaperLib.CategoryTheory.cochainToChainShift`
(`PaperLib.AlgebraicTopology.SimplicialSet.DoldKan.CochainShift`), the linear-Yoneda dual of
simplicial chain complexes (`TauCeti.Algebra.Homology.LinearYoneda`), and cohomological
Mayer–Vietoris and excision (`TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic`,
`TauCeti.AlgebraicTopology.Cohomology.Relative`).

## Main declarations

- `AlgebraicTopology.SSetExcisionMVInterop.shiftedCosimplicialN`,
  `AlgebraicTopology.SSetExcisionMVInterop.cosimplicialN_cochainShift_naturalIso`: natural
  isomorphism identifying the `q`-th homology of `(cochainToChainShift n).obj (cosimplicialN.obj X)`
  with degree `n - q` cohomology of `(alternatingCofaceMapComplex A).obj X` for `0 < q ≤ n`,
  plus the truncated degree-`0` extension and higher-degree vanishing.
- `AlgebraicTopology.SSetExcisionMVInterop.linearYonedaSimplicialToCosimplicial`,
  `AlgebraicTopology.SSetExcisionMVInterop.linearYonedaSSetCosimplicial`,
  `AlgebraicTopology.SSetExcisionMVInterop.cochainComplexLinearYonedaIso`,
  `AlgebraicTopology.SSetExcisionMVInterop.cosimplicialNLinearYonedaIso`: cosimplicial functor
  computing linear duals of simplicial objects and simplicial sets, naturally comparing its
  alternating coface and normalized Dold–Kan cochains with `ChainComplex.linearYonedaObj`.
- `AlgebraicTopology.SSetExcisionMVInterop.linearDual_mayerVietoris_cosimplicialExact`:
  for any pushout square of simplicial sets with monomorphic top map, the dual Mayer–Vietoris
  short complex in `CosimplicialObject (ModuleCat k)` is short exact (and remains short exact
  under both `cosimplicialN` and `alternatingCofaceMapComplex`).
- `AlgebraicTopology.SSetExcisionMVInterop.cochainToChainShift_shortComplex_exact`:
  `PaperLib.CategoryTheory.cochainToChainShift n` preserves exactness and short exactness of
  short complexes of cochain complexes unconditionally.
- `AlgebraicTopology.SSetExcisionMVInterop.cosimplicialAlternating_excisionPullback`:
  the alternating coface complex of the dual cosimplicial Mayer–Vietoris square of a cover
  `A ⊔ B = ⊤` is a pullback square in `CochainComplex (ModuleCat k) ℕ`, accompanied by
  `isIso_cochainComplexMap_excisionMap` identifying the relative cochain kernels.
-/

public section

noncomputable section

open CategoryTheory Category Limits Opposite Simplicial
open scoped Simplicial

universe w u' v u

namespace AlgebraicTopology.SSetExcisionMVInterop

open PaperLib

section CosimplicialShift

variable (A : Type u) [Category.{v} A] [Abelian A]

/-- Composition of the abelian cosimplicial Dold–Kan normalized cochain functor `cosimplicialN`
with the degree-`n` cochain-to-chain shift `CategoryTheory.cochainToChainShift n`. -/
abbrev shiftedCosimplicialN (n : ℕ) : CosimplicialObject A ⥤ ChainComplex A ℕ :=
  CategoryTheory.Abelian.DoldKan.cosimplicialN (A := A) ⋙ CategoryTheory.cochainToChainShift n

/-- Higher-degree homology vanishing for `shiftedCosimplicialN`: when `n < q`, the `q`-th
homology of `(shiftedCosimplicialN A n).obj X` is zero. -/
theorem isZero_shiftedCosimplicialN_homology (n : ℕ) (X : CosimplicialObject A)
    (q : ℕ) (hq : n < q) :
    IsZero (((shiftedCosimplicialN A n).obj X).homology q) :=
  CategoryTheory.isZero_cochainToChainShift_homology n _ q hq

/-- **Cosimplicial Dold–Kan and cochain-to-chain shift homology bridge.**
For `0 < q ≤ n`, the `q`-th homology of `(cochainToChainShift n).obj (cosimplicialN.obj X)` is
naturally isomorphic in `X : CosimplicialObject A` to the `(n - q)`-th cohomology of the
alternating coface map complex `(alternatingCofaceMapComplex A).obj X`. -/
@[nolint defsWithUnderscore]
def cosimplicialN_cochainShift_naturalIso (n q : ℕ) (hq0 : 0 < q) (hqn : q ≤ n) :
    (CategoryTheory.Abelian.DoldKan.cosimplicialN (A := A) ⋙
        CategoryTheory.cochainToChainShift n) ⋙
      HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) q ≅
    AlgebraicTopology.alternatingCofaceMapComplex A ⋙
      HomologicalComplex.homologyFunctor A (ComplexShape.up ℕ) (n - q) :=
  NatIso.ofComponents
    (fun X ↦
      CategoryTheory.cochainToChainShiftHomologyIso n
        (CategoryTheory.Abelian.DoldKan.cosimplicialN.obj X) q hq0 hqn ≪≫
        CategoryTheory.Abelian.DoldKan.cosimplicialNHomologyIsoAlternatingCoface X (n - q))
    (fun {X Y} f ↦ by
      dsimp only [Functor.comp_obj, Functor.comp_map,
        HomologicalComplex.homologyFunctor_map, Iso.trans_hom]
      erw [← Category.assoc,
        CategoryTheory.cochainToChainShiftHomologyIso_hom_naturality n
          (CategoryTheory.Abelian.DoldKan.cosimplicialN.map f) q hq0 hqn,
        Category.assoc,
        CategoryTheory.Abelian.DoldKan.cosimplicialNHomologyIsoAlternatingCoface_hom_naturality f
          (n - q),
        Category.assoc])

@[simp, grind =]
lemma cosimplicialN_cochainShift_naturalIso_app (n q : ℕ) (hq0 : 0 < q) (hqn : q ≤ n)
    (X : CosimplicialObject A) :
    (cosimplicialN_cochainShift_naturalIso A n q hq0 hqn).app X =
      CategoryTheory.cochainToChainShiftHomologyIso n
          (CategoryTheory.Abelian.DoldKan.cosimplicialN.obj X) q hq0 hqn ≪≫
        CategoryTheory.Abelian.DoldKan.cosimplicialNHomologyIsoAlternatingCoface X (n - q) := by
  rw [cosimplicialN_cochainShift_naturalIso.eq_def]
  rfl

/-- Truncated homology comparison covering `q = 0` when the normalized differential
`(cosimplicialN.obj X).d n (n + 1)` vanishes. -/
def cosimplicialNCochainShiftHomologyIsoOfTruncated (n : ℕ) (X : CosimplicialObject A)
    (hd : (CategoryTheory.Abelian.DoldKan.cosimplicialN.obj X).d n (n + 1) = 0)
    (q : ℕ) (hqn : q ≤ n) :
    ((shiftedCosimplicialN A n).obj X).homology q ≅
      ((AlgebraicTopology.alternatingCofaceMapComplex A).obj X).homology (n - q) :=
  CategoryTheory.cochainToChainShiftHomologyIsoOfTruncated n
      (CategoryTheory.Abelian.DoldKan.cosimplicialN.obj X) hd q hqn ≪≫
    CategoryTheory.Abelian.DoldKan.cosimplicialNHomologyIsoAlternatingCoface X (n - q)

/-- Naturality of `cosimplicialNCochainShiftHomologyIsoOfTruncated` in cosimplicial morphisms
`f : X ⟶ Y` between complexes with vanishing `d n (n + 1)`. -/
@[reassoc]
lemma cosimplicialNCochainShiftHomologyIsoOfTruncated_hom_naturality (n : ℕ)
    {X Y : CosimplicialObject A} (f : X ⟶ Y)
    (hdX : (CategoryTheory.Abelian.DoldKan.cosimplicialN.obj X).d n (n + 1) = 0)
    (hdY : (CategoryTheory.Abelian.DoldKan.cosimplicialN.obj Y).d n (n + 1) = 0)
    (q : ℕ) (hqn : q ≤ n) :
    HomologicalComplex.homologyMap ((shiftedCosimplicialN A n).map f) q ≫
        (cosimplicialNCochainShiftHomologyIsoOfTruncated A n Y hdY q hqn).hom =
      (cosimplicialNCochainShiftHomologyIsoOfTruncated A n X hdX q hqn).hom ≫
        HomologicalComplex.homologyMap ((AlgebraicTopology.alternatingCofaceMapComplex A).map f)
          (n - q) := by
  dsimp only [cosimplicialNCochainShiftHomologyIsoOfTruncated, Iso.trans_hom,
    shiftedCosimplicialN, Functor.comp_map]
  rw [← Category.assoc,
    CategoryTheory.cochainToChainShiftHomologyIsoOfTruncated_hom_naturality n _ hdX hdY q hqn,
    Category.assoc,
    CategoryTheory.Abelian.DoldKan.cosimplicialNHomologyIsoAlternatingCoface_hom_naturality f
      (n - q),
    Category.assoc]

end CosimplicialShift

section KaroubiCosimplicialShift

/-- Composition of the pseudoabelian (Karoubi) cosimplicial Dold–Kan normalized cochain functor
`CategoryTheory.Idempotents.DoldKan.cosimplicialN` with `CategoryTheory.cochainToChainShift n`. -/
abbrev idempotentsShiftedCosimplicialN (C : Type u) [Category.{v} C] [Preadditive C]
    [IsIdempotentComplete C] [HasFiniteProducts C] [HasZeroObject C] (n : ℕ) :
    CosimplicialObject C ⥤ ChainComplex C ℕ :=
  CategoryTheory.Idempotents.DoldKan.cosimplicialN (C := C) ⋙ CategoryTheory.cochainToChainShift n

/-- In any abelian category `A`, `shiftedCosimplicialN A n` coincides with
`idempotentsShiftedCosimplicialN A n`. -/
theorem shiftedCosimplicialN_eq_idempotents (A : Type u) [Category.{v} A] [Abelian A] (n : ℕ) :
    shiftedCosimplicialN A n = idempotentsShiftedCosimplicialN A n := by
  rw [shiftedCosimplicialN, idempotentsShiftedCosimplicialN,
    CategoryTheory.Abelian.DoldKan.cosimplicialN_def]

@[grind =]
lemma idempotentsShiftedCosimplicialN_obj (C : Type u) [Category.{v} C] [Preadditive C]
    [IsIdempotentComplete C] [HasFiniteProducts C] [HasZeroObject C]
    (n : ℕ) (X : CosimplicialObject C) :
    (idempotentsShiftedCosimplicialN C n).obj X =
      CategoryTheory.cochainToChainShiftObj n
        (CategoryTheory.Idempotents.DoldKan.cosimplicialN.obj X) :=
  rfl

/-- Middle-degree short-complex compatibility between
`CategoryTheory.cochainToChainShiftObj` and `CategoryTheory.Idempotents.DoldKan.cosimplicialN`
via `CategoryTheory.cochainToChainShiftScMidIso` for `0 < q < n`. -/
def cosimplicialNCochainShiftScMidIso (C : Type u) [Category.{v} C] [Preadditive C]
    [IsIdempotentComplete C] [HasFiniteProducts C] [HasZeroObject C]
    (n : ℕ) (X : CosimplicialObject C) (q : ℕ) (hq0 : 0 < q) (hqlt : q < n) :
    (CategoryTheory.cochainToChainShiftObj n
        (CategoryTheory.Idempotents.DoldKan.cosimplicialN.obj X)).sc' (q + 1) q (q - 1) ≅
      (CategoryTheory.Idempotents.DoldKan.cosimplicialN.obj X).sc'
        (n - (q + 1)) (n - q) (n - (q - 1)) :=
  CategoryTheory.cochainToChainShiftScMidIso n
    (CategoryTheory.Idempotents.DoldKan.cosimplicialN (C := C).obj X) q hq0 hqlt

/-- Karoubi-normalized cochain retract transported along `CategoryTheory.cochainToChainShift n`:
`idempotentsShiftedCosimplicialN C n` is a natural functor retract of
`alternatingCofaceMapComplex C ⋙ cochainToChainShift n`. -/
def cosimplicialNCochainShiftRetract (C : Type u) [Category.{v} C] [Preadditive C]
    [IsIdempotentComplete C] [HasFiniteProducts C] [HasZeroObject C] (n : ℕ) :
    Retract (idempotentsShiftedCosimplicialN C n)
      (AlgebraicTopology.alternatingCofaceMapComplex C ⋙
        CategoryTheory.cochainToChainShift n) where
  i := Functor.whiskerRight
    (CategoryTheory.Idempotents.DoldKan.cosimplicialNToAlternatingCoface (C := C))
    (CategoryTheory.cochainToChainShift n)
  r := Functor.whiskerRight
    (CategoryTheory.Idempotents.DoldKan.alternatingCofaceToCosimplicialN (C := C))
    (CategoryTheory.cochainToChainShift n)
  retract := NatTrans.ext (funext fun X ↦ by
    dsimp [Functor.whiskerRight]
    erw [← (CategoryTheory.cochainToChainShift n).map_comp,
      CategoryTheory.Idempotents.DoldKan.cosimplicialNToAlternatingCoface_app_retract,
      (CategoryTheory.cochainToChainShift n).map_id]
    rfl)

@[simp, grind =]
lemma cosimplicialNCochainShiftRetract_i (C : Type u) [Category.{v} C] [Preadditive C]
    [IsIdempotentComplete C] [HasFiniteProducts C] [HasZeroObject C] (n : ℕ) :
    (cosimplicialNCochainShiftRetract C n).i =
      Functor.whiskerRight
        (CategoryTheory.Idempotents.DoldKan.cosimplicialNToAlternatingCoface (C := C))
        (CategoryTheory.cochainToChainShift n) := by
  rw [cosimplicialNCochainShiftRetract.eq_def]

@[simp, grind =]
lemma cosimplicialNCochainShiftRetract_r (C : Type u) [Category.{v} C] [Preadditive C]
    [IsIdempotentComplete C] [HasFiniteProducts C] [HasZeroObject C] (n : ℕ) :
    (cosimplicialNCochainShiftRetract C n).r =
      Functor.whiskerRight
        (CategoryTheory.Idempotents.DoldKan.alternatingCofaceToCosimplicialN (C := C))
        (CategoryTheory.cochainToChainShift n) := by
  rw [cosimplicialNCochainShiftRetract.eq_def]

end KaroubiCosimplicialShift

section LinearYonedaCosimplicial

variable {C : Type u} [Category.{v} C] [Preadditive C] (k : Type u') [Ring k] [Linear k C]

/-- Contravariant functor sending a simplicial object `Y : SimplicialObject C` and target
`M : C` to the cosimplicial `k`-module `[n] ↦ Hom_C(Yₙ, M)`. -/
@[expose]
def linearYonedaSimplicialToCosimplicial (M : C) :
    (SimplicialObject C)ᵒᵖ ⥤ CosimplicialObject (ModuleCat.{v} k) :=
  ((Functor.whiskeringRight SimplexCategoryᵒᵖ C (ModuleCat.{v} k)ᵒᵖ).obj
    ((linearYoneda k C).obj M).rightOp).op ⋙
    (AlgebraicTopology.cosimplicialEquivSimplicialOp (ModuleCat.{v} k)).inverse

@[grind =]
lemma linearYonedaSimplicialToCosimplicial_obj_obj (M : C) (Y : (SimplicialObject C)ᵒᵖ)
    (n : ℕ) :
    ((linearYonedaSimplicialToCosimplicial k M).obj Y).obj ⦋n⦌ =
      ModuleCat.of k (Y.unop.obj (op ⦋n⦌) ⟶ M) :=
  rfl

@[simp, grind =]
lemma linearYonedaSimplicialToCosimplicial_map_app (M : C) {Y Z : (SimplicialObject C)ᵒᵖ}
    (φ : Y ⟶ Z) (n : ℕ) (g : Y.unop.obj (op ⦋n⦌) ⟶ M) :
    ((linearYonedaSimplicialToCosimplicial k M).map φ).app ⦋n⦌ g =
      φ.unop.app (op ⦋n⦌) ≫ g :=
  rfl

/-- Natural isomorphism identifying the alternating coface map complex of
`linearYonedaSimplicialToCosimplicial k M` with `ChainComplex.linearYonedaObj` on the
alternating face map complex of `Y`. -/
def cochainComplexLinearYonedaIso (M : C) :
    linearYonedaSimplicialToCosimplicial k M ⋙
        AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{v} k) ≅
      (AlgebraicTopology.alternatingFaceMapComplex C).op ⋙
        TauCeti.ChainComplex.linearYonedaFunctor k M :=
  NatIso.ofComponents
    (fun Y ↦ HomologicalComplex.Hom.isoOfComponents
      (fun n ↦ Iso.refl (ModuleCat.of k (Y.unop.obj (op ⦋n⦌) ⟶ M)))
      (by
        rintro i j (rfl : i + 1 = j)
        ext g
        let g' : Y.unop.obj (op ⦋i⦌) ⟶ M := g
        let X := (linearYonedaSimplicialToCosimplicial k M).obj Y
        let gX : X.obj ⦋i⦌ := g
        have hlhs :
            ((AlgebraicTopology.alternatingFaceMapComplex C).obj Y.unop).d (i + 1) i ≫ g' =
              ∑ r : Fin (i + 2), (-1 : ℤ) ^ (r : ℕ) • (Y.unop.δ r ≫ g') := by
          rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d,
            AlgebraicTopology.AlternatingFaceMapComplex.objD, Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Preadditive.zsmul_comp]
        have hrhs :
            ModuleCat.Hom.hom (AlgebraicTopology.AlternatingCofaceMapComplex.objD X i) gX =
              ∑ r : Fin (i + 2), (-1 : ℤ) ^ (r : ℕ) • (Y.unop.δ r ≫ g') := by
          rw [AlgebraicTopology.AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum,
            LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [ModuleCat.hom_zsmul, LinearMap.smul_apply]
          rfl
        have hd : ((AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{v} k)).obj X).d i
            (i + 1) = AlgebraicTopology.AlternatingCofaceMapComplex.objD X i := by
          change (CochainComplex.of (fun n ↦ X.obj ⦋n⦌)
            (AlgebraicTopology.AlternatingCofaceMapComplex.objD X)
            (AlgebraicTopology.AlternatingCofaceMapComplex.d_squared X)).d i (i + 1) = _
          exact CochainComplex.of_d (fun n ↦ X.obj ⦋n⦌)
            (AlgebraicTopology.AlternatingCofaceMapComplex.objD X) i
        change ((AlgebraicTopology.alternatingFaceMapComplex C).obj Y.unop).d (i + 1) i ≫ g' =
          ModuleCat.Hom.hom
            (((AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{v} k)).obj X).d i
              (i + 1)) gX
        rw [hd]
        exact hlhs.trans hrhs.symm))
    (fun {Y Z} φ ↦ by
      ext n g
      rfl)

@[simp, grind =]
lemma cochainComplexLinearYonedaIso_hom_app_f (M : C) (Y : (SimplicialObject C)ᵒᵖ) (n : ℕ) :
    ((cochainComplexLinearYonedaIso k M).hom.app Y).f n = 𝟙 _ := by
  rw [cochainComplexLinearYonedaIso.eq_def]
  simp
  rfl

@[simp, grind =]
lemma cochainComplexLinearYonedaIso_inv_app_f (M : C) (Y : (SimplicialObject C)ᵒᵖ) (n : ℕ) :
    ((cochainComplexLinearYonedaIso k M).inv.app Y).f n = 𝟙 _ := by
  rw [cochainComplexLinearYonedaIso.eq_def]
  simp
  rfl

/-- Unification of `AlgebraicTopology.cosimplicialEquivSimplicialOp` and
`AlgebraicTopology.cosimplicialAlternatingIso` with `linearYonedaSimplicialToCosimplicial` and
`TauCeti.ChainComplex.linearYonedaFunctor`. -/
def cosimplicialAlternatingLinearYonedaIso (M : C) :
    linearYonedaSimplicialToCosimplicial k M ⋙
        ((AlgebraicTopology.cosimplicialEquivSimplicialOp (ModuleCat.{v} k)).functor ⋙
          (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{v} k)ᵒᵖ).op ⋙
            (HomologicalComplex.unopEquivalence (ModuleCat.{v} k)
              (ComplexShape.down ℕ)).functor) ≅
      (AlgebraicTopology.alternatingFaceMapComplex C).op ⋙
        TauCeti.ChainComplex.linearYonedaFunctor k M :=
  Functor.isoWhiskerLeft (linearYonedaSimplicialToCosimplicial k M)
      (AlgebraicTopology.cosimplicialAlternatingIso (ModuleCat.{v} k)) ≪≫
    cochainComplexLinearYonedaIso k M

@[simp, grind =]
lemma cosimplicialAlternatingLinearYonedaIso_hom_app_f (M : C)
    (Y : (SimplicialObject C)ᵒᵖ) (n : ℕ) :
    ((cosimplicialAlternatingLinearYonedaIso k M).hom.app Y).f n = 𝟙 _ := by
  rw [cosimplicialAlternatingLinearYonedaIso.eq_def]
  erw [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    HomologicalComplex.comp_f, PaperLib.AlgebraicTopology.cosimplicialAlternatingIso_hom_app_f,
    cochainComplexLinearYonedaIso_hom_app_f, Category.comp_id]
  rfl

@[simp, grind =]
lemma cosimplicialAlternatingLinearYonedaIso_inv_app_f (M : C)
    (Y : (SimplicialObject C)ᵒᵖ) (n : ℕ) :
    ((cosimplicialAlternatingLinearYonedaIso k M).inv.app Y).f n = 𝟙 _ := by
  rw [cosimplicialAlternatingLinearYonedaIso.eq_def]
  erw [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app,
    HomologicalComplex.comp_f, cochainComplexLinearYonedaIso_inv_app_f,
    PaperLib.AlgebraicTopology.cosimplicialAlternatingIso_inv_app_f, Category.comp_id]
  rfl

end LinearYonedaCosimplicial

section LinearYonedaCohomology

variable {C : Type u} [Category.{v} C] [Abelian C] (k : Type u') [Ring k] [Linear k C]

/-- Natural cohomology comparison between normalized Dold–Kan cochains of
`linearYonedaSimplicialToCosimplicial k M` and `ChainComplex.linearYonedaObj`. -/
def cosimplicialNLinearYonedaIso (M : C) (Y : SimplicialObject C) (q : ℕ) :
    (CategoryTheory.Abelian.DoldKan.cosimplicialN.obj
        ((linearYonedaSimplicialToCosimplicial k M).obj (op Y))).homology q ≅
      (((AlgebraicTopology.alternatingFaceMapComplex C).obj Y).linearYonedaObj k M).homology q :=
  CategoryTheory.Abelian.DoldKan.cosimplicialNHomologyIsoAlternatingCoface
      ((linearYonedaSimplicialToCosimplicial k M).obj (op Y)) q ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{v} k) (ComplexShape.up ℕ) q).mapIso
      ((cochainComplexLinearYonedaIso k M).app (op Y))

/-- Composition of `cochainToChainShift n` with `cosimplicialN` on
`linearYonedaSimplicialToCosimplicial k M`, naturally isomorphic to `linearYonedaObj` cohomology
in degrees `0 < q ≤ n`. -/
def cochainToChainShiftLinearYonedaIso (M : C) (Y : SimplicialObject C)
    (n q : ℕ) (hq0 : 0 < q) (hqn : q ≤ n) :
    ((shiftedCosimplicialN (ModuleCat.{v} k) n).obj
        ((linearYonedaSimplicialToCosimplicial k M).obj (op Y))).homology q ≅
      (((AlgebraicTopology.alternatingFaceMapComplex C).obj Y).linearYonedaObj k M).homology
        (n - q) :=
  (cosimplicialN_cochainShift_naturalIso (ModuleCat.{v} k) n q hq0 hqn).app
      ((linearYonedaSimplicialToCosimplicial k M).obj (op Y)) ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{v} k) (ComplexShape.up ℕ) (n - q)).mapIso
      ((cochainComplexLinearYonedaIso k M).app (op Y))

end LinearYonedaCohomology

section SSetLinearYonedaCosimplicial

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (k : Type u') [Ring k] [Linear k C]

/-- Contravariant functor assigning to a simplicial set `X : SSet.{w}` the cosimplicial
`k`-module `[n] ↦ Hom_C((X.chainComplex R)ₙ, M)` of degree-`n` cochains with coefficients in
`(R, M)`. -/
@[expose]
def linearYonedaSSetCosimplicial (R : C) (M : C) :
    SSet.{w}ᵒᵖ ⥤ CosimplicialObject (ModuleCat.{v} k) :=
  ((SimplicialObject.whiskering (Type w) C).obj (sigmaConst.obj R)).op ⋙
    linearYonedaSimplicialToCosimplicial k M

@[grind =]
lemma linearYonedaSSetCosimplicial_obj_obj (R M : C) (X : SSet.{w}ᵒᵖ) (n : ℕ) :
    ((linearYonedaSSetCosimplicial (C := C) k R M).obj X).obj ⦋n⦌ =
      ModuleCat.of k ((X.unop.chainComplex R).X n ⟶ M) :=
  rfl

@[simp, grind =]
lemma linearYonedaSSetCosimplicial_map_app (R M : C) {X Y : SSet.{w}ᵒᵖ} (f : X ⟶ Y)
    (n : ℕ) (g : (X.unop.chainComplex R).X n ⟶ M) :
    ((linearYonedaSSetCosimplicial (C := C) k R M).map f).app ⦋n⦌ g =
      (SSet.chainComplexMap f.unop R).f n ≫ g :=
  rfl

/-- Natural isomorphism identifying the alternating coface complex of
`linearYonedaSSetCosimplicial` on `X : SSet.{w}` with the linear-Yoneda cochain complex
`(X.chainComplex R).linearYonedaObj k M`. -/
def sSetAlternatingCofaceLinearYonedaIso (R M : C) (X : SSet.{w}) :
    (AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{v} k)).obj
        ((linearYonedaSSetCosimplicial (C := C) k R M).obj (op X)) ≅
      (X.chainComplex R).linearYonedaObj k M :=
  (cochainComplexLinearYonedaIso k M).app
    (op (((SimplicialObject.whiskering (Type w) C).obj (sigmaConst.obj R)).obj X))

@[simp, grind =]
lemma sSetAlternatingCofaceLinearYonedaIso_hom_f (R M : C) (X : SSet.{w}) (n : ℕ) :
    ((sSetAlternatingCofaceLinearYonedaIso (C := C) k R M X).hom).f n = 𝟙 _ := by
  rw [sSetAlternatingCofaceLinearYonedaIso.eq_def]
  simp
  rfl

@[simp, grind =]
lemma sSetAlternatingCofaceLinearYonedaIso_inv_f (R M : C) (X : SSet.{w}) (n : ℕ) :
    ((sSetAlternatingCofaceLinearYonedaIso (C := C) k R M X).inv).f n = 𝟙 _ := by
  rw [sSetAlternatingCofaceLinearYonedaIso.eq_def]
  simp
  rfl

/-- Naturality of `sSetAlternatingCofaceLinearYonedaIso.hom` along simplicial set morphisms. -/
lemma sSetAlternatingCofaceLinearYonedaIso_naturality (R M : C) {X Y : SSet.{w}} (f : X ⟶ Y) :
    (AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{v} k)).map
        ((linearYonedaSSetCosimplicial (C := C) k R M).map f.op) ≫
        (sSetAlternatingCofaceLinearYonedaIso k R M X).hom =
      (sSetAlternatingCofaceLinearYonedaIso k R M Y).hom ≫
        SSet.cochainComplexMap (R := R) (k := k) (M := M) f := by
  ext n g; rfl

/-- Naturality of `sSetAlternatingCofaceLinearYonedaIso.inv` along simplicial set morphisms. -/
lemma sSetAlternatingCofaceLinearYonedaIso_inv_naturality (R M : C)
    {X Y : SSet.{w}} (f : X ⟶ Y) :
    SSet.cochainComplexMap (R := R) (k := k) (M := M) f ≫
        (sSetAlternatingCofaceLinearYonedaIso k R M X).inv =
      (sSetAlternatingCofaceLinearYonedaIso k R M Y).inv ≫
        (AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{v} k)).map
          ((linearYonedaSSetCosimplicial (C := C) k R M).map f.op) := by
  ext n g; rfl

end SSetLinearYonedaCosimplicial

section DualMayerVietoris

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type u') [Ring k] [Linear k C] (M : C)

/-- The cosimplicial Mayer–Vietoris short complex of duals associated to a commutative square
of simplicial sets. -/
abbrev mayerVietorisLinearYonedaCosimplicialShortComplex
    {X₁ X₂ X₃ X₄ : SSet.{w}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}
    (sq : CommSq t l r b) :
    ShortComplex (CosimplicialObject (ModuleCat.{v} k)) :=
  ShortComplex.mk
    (biprod.lift
      ((linearYonedaSSetCosimplicial (C := C) k R M).map r.op)
      ((linearYonedaSSetCosimplicial (C := C) k R M).map b.op))
    (biprod.desc
      ((linearYonedaSSetCosimplicial (C := C) k R M).map t.op)
      (-((linearYonedaSSetCosimplicial (C := C) k R M).map l.op)))
    (by
      rw [biprod.lift_desc]
      simp [← Functor.map_comp, ← op_comp, sq.w])

/-- **Short exactness of the cosimplicial linear-dual Mayer–Vietoris sequence.**
For any pushout square `sq : IsPushout t l r b` of simplicial sets with `[Mono t]`, the
linear-Yoneda dual Mayer–Vietoris short complex in `CosimplicialObject (ModuleCat.{v} k)` is
short exact. -/
theorem linearDual_mayerVietoris_cosimplicialExact
    {X₁ X₂ X₃ X₄ : SSet.{w}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}
    (sq : IsPushout t l r b) [Mono t] :
    (mayerVietorisLinearYonedaCosimplicialShortComplex R k M sq.toCommSq).ShortExact := by
  dsimp only [mayerVietorisLinearYonedaCosimplicialShortComplex]
  refine ShortComplex.shortExact_of_forall_evaluation _ fun m ↦ ?_
  have _ : PreservesBinaryBiproducts ((evaluation SimplexCategory (ModuleCat.{v} k)).obj m) :=
    preservesBinaryBiproducts_of_preservesBinaryProducts _
  have _ : PreservesBinaryBiproducts
      (HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) m.len) :=
    preservesBinaryBiproducts_of_preservesBinaryProducts _
  have hmc := SSet.shortExact_mayerVietorisCochainShortComplex R k M sq
  have hmce := ((HomologicalComplex.shortExact_iff_degreewise_shortExact
    (SSet.mayerVietorisCochainShortComplex R k M sq.toCommSq)).1 hmc) m.len
  obtain ⟨n⟩ := m
  dsimp only [SimplexCategory.len_mk] at hmce
  let e₁ :
      (HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) n).obj
          ((X₄.chainComplex R).linearYonedaObj k M) ≅
        ((evaluation SimplexCategory (ModuleCat.{v} k)).obj ⦋n⦌).obj
          ((linearYonedaSSetCosimplicial (C := C) k R M).obj (op X₄)) :=
    eqToIso rfl
  let e₃ :
      (HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) n).obj
          ((X₁.chainComplex R).linearYonedaObj k M) ≅
        ((evaluation SimplexCategory (ModuleCat.{v} k)).obj ⦋n⦌).obj
          ((linearYonedaSSetCosimplicial (C := C) k R M).obj (op X₁)) :=
    eqToIso rfl
  let eX₂ :
      (HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) n).obj
          ((X₂.chainComplex R).linearYonedaObj k M) ≅
        ((evaluation SimplexCategory (ModuleCat.{v} k)).obj ⦋n⦌).obj
          ((linearYonedaSSetCosimplicial (C := C) k R M).obj (op X₂)) :=
    eqToIso rfl
  let eX₃ :
      (HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) n).obj
          ((X₃.chainComplex R).linearYonedaObj k M) ≅
        ((evaluation SimplexCategory (ModuleCat.{v} k)).obj ⦋n⦌).obj
          ((linearYonedaSSetCosimplicial (C := C) k R M).obj (op X₃)) :=
    eqToIso rfl
  let a := (HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) n).mapBiprod
    ((X₂.chainComplex R).linearYonedaObj k M)
    ((X₃.chainComplex R).linearYonedaObj k M)
  let c := biprod.mapIso eX₂ eX₃
  let b := ((evaluation SimplexCategory (ModuleCat.{v} k)).obj ⦋n⦌).mapBiprod
    ((linearYonedaSSetCosimplicial (C := C) k R M).obj (op X₂))
    ((linearYonedaSSetCosimplicial (C := C) k R M).obj (op X₃))
  refine ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk e₁ (a ≪≫ c ≪≫ b.symm) e₃ ?_ ?_) hmce
  · rw [ShortComplex.map_f, ShortComplex.map_f, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
      ← Category.assoc, ← Category.assoc, Iso.eq_comp_inv]
    apply biprod.hom_ext
    · rw [Category.assoc (e₁.hom ≫ _), Functor.mapBiprod_hom, biprod.lift_fst,
        Category.assoc, ← Functor.map_comp]
      erw [biprod.lift_fst]
      rw [Category.assoc (_ ≫ a.hom), biprod.mapIso_hom, biprod.map_fst,
        ← Category.assoc (_ ≫ a.hom), Category.assoc _ a.hom, Functor.mapBiprod_hom,
        biprod.lift_fst, ← Functor.map_comp]
      erw [biprod.lift_fst]
      ext g
      rfl
    · rw [Category.assoc (e₁.hom ≫ _), Functor.mapBiprod_hom, biprod.lift_snd,
        Category.assoc, ← Functor.map_comp]
      erw [biprod.lift_snd]
      rw [Category.assoc (_ ≫ a.hom), biprod.mapIso_hom, biprod.map_snd,
        ← Category.assoc (_ ≫ a.hom), Category.assoc _ a.hom, Functor.mapBiprod_hom,
        biprod.lift_snd, ← Functor.map_comp]
      erw [biprod.lift_snd]
      ext g
      rfl
  · rw [ShortComplex.map_g, ShortComplex.map_g, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
      Category.assoc a.hom, ← Iso.eq_inv_comp, Category.assoc c.hom, ← Iso.eq_inv_comp]
    apply biprod.hom_ext'
    · rw [← Category.assoc, Functor.mapBiprod_inv, biprod.inl_desc, ← Functor.map_comp]
      erw [biprod.inl_desc]
      rw [biprod.mapIso_inv, biprod.inl_map_assoc, ← Category.assoc biprod.inl a.inv,
        Functor.mapBiprod_inv, biprod.inl_desc,
        ← Category.assoc _ ((HomologicalComplex.eval (ModuleCat.{v} k)
          (ComplexShape.up ℕ) n).map _) e₃.hom,
        ← Functor.map_comp]
      erw [biprod.inl_desc]
      ext g
      rfl
    · rw [← Category.assoc, Functor.mapBiprod_inv, biprod.inr_desc, ← Functor.map_comp]
      erw [biprod.inr_desc]
      rw [biprod.mapIso_inv, biprod.inr_map_assoc, ← Category.assoc biprod.inr a.inv,
        Functor.mapBiprod_inv, biprod.inr_desc,
        ← Category.assoc _ ((HomologicalComplex.eval (ModuleCat.{v} k)
          (ComplexShape.up ℕ) n).map _) e₃.hom,
        ← Functor.map_comp]
      erw [biprod.inr_desc]
      ext g
      rfl

/-- Normalized Dold–Kan image of the dual Mayer–Vietoris short complex is short exact in
`CochainComplex (ModuleCat.{v} k) ℕ`. -/
theorem linearDual_mayerVietoris_cosimplicialN_shortExact
    {X₁ X₂ X₃ X₄ : SSet.{w}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}
    (sq : IsPushout t l r b) [Mono t] :
    ((mayerVietorisLinearYonedaCosimplicialShortComplex R k M sq.toCommSq).map
      CategoryTheory.Abelian.DoldKan.cosimplicialN).ShortExact :=
  (linearDual_mayerVietoris_cosimplicialExact R k M sq).map_of_exact
    CategoryTheory.Abelian.DoldKan.cosimplicialN

/-- Alternating coface complex of any short exact sequence of cosimplicial objects in an abelian
category `A` is short exact in `CochainComplex A ℕ`. -/
theorem alternatingCofaceMapComplex_shortComplex_shortExact
    {B : Type u} [Category.{v} B] [Abelian B] (S : ShortComplex (CosimplicialObject B))
    (hS : S.ShortExact) :
    (ShortComplex.mk
      ((AlgebraicTopology.alternatingCofaceMapComplex B).map S.f)
      ((AlgebraicTopology.alternatingCofaceMapComplex B).map S.g)
      (by
        ext n
        change S.f.app ⦋n⦌ ≫ S.g.app ⦋n⦌ = 0
        rw [← NatTrans.comp_app, S.zero]
        rfl)).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro n
  exact hS.map_of_exact ((evaluation SimplexCategory B).obj ⦋n⦌)

/-- Alternating coface complex of the dual Mayer–Vietoris short complex is short exact in
`CochainComplex (ModuleCat.{v} k) ℕ`. -/
theorem linearDual_mayerVietoris_alternatingCoface_shortExact
    {X₁ X₂ X₃ X₄ : SSet.{w}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}
    (sq : IsPushout t l r b) [Mono t] :
    (ShortComplex.mk
      ((AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{v} k)).map
        (mayerVietorisLinearYonedaCosimplicialShortComplex R k M sq.toCommSq).f)
      ((AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{v} k)).map
        (mayerVietorisLinearYonedaCosimplicialShortComplex R k M sq.toCommSq).g)
      (by
        refine HomologicalComplex.Hom.ext (funext fun n ↦ ?_)
        change (mayerVietorisLinearYonedaCosimplicialShortComplex R k M sq.toCommSq).f.app ⦋n⦌ ≫
          (mayerVietorisLinearYonedaCosimplicialShortComplex R k M sq.toCommSq).g.app ⦋n⦌ = 0
        rw [← NatTrans.comp_app,
          (mayerVietorisLinearYonedaCosimplicialShortComplex R k M sq.toCommSq).zero]
        rfl)).ShortExact :=
  alternatingCofaceMapComplex_shortComplex_shortExact _
    (linearDual_mayerVietoris_cosimplicialExact R k M sq)

end DualMayerVietoris

section CochainShiftExactness

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- Degreewise short-complex isomorphism comparing `(S.map (cochainToChainShift n))` at degree
`q ≤ n` with `S` at degree `n - q`. -/
def cochainToChainShiftEvalIsoOfLe (n : ℕ) (S : ShortComplex (CochainComplex A ℕ))
    {q : ℕ} (hq : q ≤ n) :
    (S.map (CategoryTheory.cochainToChainShift n)).map
        (HomologicalComplex.eval A (ComplexShape.down ℕ) q) ≅
      S.map (HomologicalComplex.eval A (ComplexShape.up ℕ) (n - q)) :=
  ShortComplex.isoMk
    (eqToIso (by
      dsimp only [ShortComplex.map_X₁, HomologicalComplex.eval_obj]
      rw [CategoryTheory.cochainToChainShift_obj]
      exact CategoryTheory.cochainToChainShiftObj_X_of_le n S.X₁ hq))
    (eqToIso (by
      dsimp only [ShortComplex.map_X₂, HomologicalComplex.eval_obj]
      rw [CategoryTheory.cochainToChainShift_obj]
      exact CategoryTheory.cochainToChainShiftObj_X_of_le n S.X₂ hq))
    (eqToIso (by
      dsimp only [ShortComplex.map_X₃, HomologicalComplex.eval_obj]
      rw [CategoryTheory.cochainToChainShift_obj]
      exact CategoryTheory.cochainToChainShiftObj_X_of_le n S.X₃ hq))
    (by
      dsimp only [ShortComplex.map_f, HomologicalComplex.eval_obj, HomologicalComplex.eval_map]
      rw [CategoryTheory.eqToIso.hom, CategoryTheory.eqToIso.hom]
      erw [CategoryTheory.cochainToChainShift_map_f_of_le n S.f hq, Category.assoc,
        Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rfl)
    (by
      dsimp only [ShortComplex.map_g, HomologicalComplex.eval_obj, HomologicalComplex.eval_map]
      rw [CategoryTheory.eqToIso.hom, CategoryTheory.eqToIso.hom]
      erw [CategoryTheory.cochainToChainShift_map_f_of_le n S.g hq, Category.assoc,
        Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rfl)

/-- Characterization of exactness of `S.map (cochainToChainShift n)`: it holds if and only if
`S` is degreewise exact in all degrees `m ≤ n`. -/
theorem cochainToChainShift_shortComplex_exact_iff (n : ℕ)
    (S : ShortComplex (CochainComplex A ℕ)) :
    (S.map (CategoryTheory.cochainToChainShift n)).Exact ↔
      ∀ m ≤ n, (S.map (HomologicalComplex.eval A (ComplexShape.up ℕ) m)).Exact := by
  rw [HomologicalComplex.exact_iff_degreewise_exact]
  constructor
  · intro h m hm
    have hq := h (n - m)
    have hle : n - m ≤ n := Nat.sub_le n m
    have hsub : n - (n - m) = m := Nat.sub_sub_self hm
    have e := cochainToChainShiftEvalIsoOfLe n S hle
    have hres := ShortComplex.exact_of_iso e hq
    simpa [hsub] using hres
  · intro h q
    by_cases hq : q ≤ n
    · exact ShortComplex.exact_of_iso (cochainToChainShiftEvalIsoOfLe n S hq).symm
        (h (n - q) (Nat.sub_le n q))
    · have hz : IsZero (((S.map (CategoryTheory.cochainToChainShift n)).map
          (HomologicalComplex.eval A (ComplexShape.down ℕ) q)).X₂) :=
        CategoryTheory.isZero_cochainToChainShiftObj_X n S.X₂ q (Nat.lt_of_not_le hq)
      exact ShortComplex.exact_of_isZero_X₂ _ hz

/-- **Exactness preservation of `cochainToChainShift`.**
For any exact short complex `S` in `CochainComplex A ℕ`, its image under
`CategoryTheory.cochainToChainShift n` is exact in `ChainComplex A ℕ`. -/
theorem cochainToChainShift_shortComplex_exact (n : ℕ)
    {S : ShortComplex (CochainComplex A ℕ)} (hS : S.Exact) :
    (S.map (CategoryTheory.cochainToChainShift n)).Exact := by
  rw [cochainToChainShift_shortComplex_exact_iff]
  intro m _
  rw [HomologicalComplex.exact_iff_degreewise_exact] at hS
  exact hS m

/-- **Short exactness preservation of `cochainToChainShift`.**
For any short exact sequence `S` in `CochainComplex A ℕ`, its image under
`CategoryTheory.cochainToChainShift n` is short exact in `ChainComplex A ℕ`. -/
theorem cochainToChainShift_shortComplex_shortExact (n : ℕ)
    {S : ShortComplex (CochainComplex A ℕ)} (hS : S.ShortExact) :
    (S.map (CategoryTheory.cochainToChainShift n)).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  have hSd := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS
  intro q
  by_cases hq : q ≤ n
  · exact ShortComplex.shortExact_of_iso (cochainToChainShiftEvalIsoOfLe n S hq).symm
      (hSd (n - q))
  · have hqgt : n < q := Nat.lt_of_not_le hq
    have hz₁ : IsZero (((S.map (CategoryTheory.cochainToChainShift n)).map
        (HomologicalComplex.eval A (ComplexShape.down ℕ) q)).X₁) :=
      CategoryTheory.isZero_cochainToChainShiftObj_X n S.X₁ q hqgt
    have hz₂ : IsZero (((S.map (CategoryTheory.cochainToChainShift n)).map
        (HomologicalComplex.eval A (ComplexShape.down ℕ) q)).X₂) :=
      CategoryTheory.isZero_cochainToChainShiftObj_X n S.X₂ q hqgt
    have hz₃ : IsZero (((S.map (CategoryTheory.cochainToChainShift n)).map
        (HomologicalComplex.eval A (ComplexShape.down ℕ) q)).X₃) :=
      CategoryTheory.isZero_cochainToChainShiftObj_X n S.X₃ q hqgt
    refine
      { exact := ShortComplex.exact_of_isZero_X₂ _ hz₂
        mono_f := hz₁.mono _
        epi_g := hz₃.epi _ }

/-- Shifted cochain Mayer–Vietoris short exactness via `cosimplicialN ⋙ cochainToChainShift n`. -/
theorem cochainToChainShift_mayerVietoris_shortExact
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    (R : C) (k : Type u') [Ring k] [Linear k C] (M : C) (n : ℕ)
    {X₁ X₂ X₃ X₄ : SSet.{w}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}
    (sq : IsPushout t l r b) [Mono t] :
    ((mayerVietorisLinearYonedaCosimplicialShortComplex R k M sq.toCommSq).map
      (shiftedCosimplicialN (ModuleCat.{v} k) n)).ShortExact :=
  cochainToChainShift_shortComplex_shortExact n
    (linearDual_mayerVietoris_cosimplicialN_shortExact R k M sq)

private lemma up_prev_sub {n p : ℕ} (hpn : p ≤ n) :
    (ComplexShape.up ℕ).prev (n - p) = n - (p + 1) := by
  by_cases hp : p < n
  · exact (ComplexShape.up ℕ).prev_eq' (by rw [ComplexShape.up_Rel]; omega)
  · have hpeq : n = p := by omega
    subst hpeq
    rw [Nat.sub_self, show n - (n + 1) = 0 by omega]
    exact (ComplexShape.up ℕ).prev_eq_self 0 (fun hk ↦ by rw [ComplexShape.up_Rel] at hk; omega)

private lemma shift_X_of_le (n : ℕ) (K : CochainComplex A ℕ) {q : ℕ} (hq : q ≤ n) :
    ((CategoryTheory.cochainToChainShift n).obj K).X q = K.X (n - q) :=
  CategoryTheory.cochainToChainShiftObj_X_of_le n K hq

private lemma shift_d_of_le (n : ℕ) (K : CochainComplex A ℕ) {i j : ℕ}
    (hi : i ≤ n) (hij : j + 1 = i) :
    ((CategoryTheory.cochainToChainShift n).obj K).d i j =
      eqToHom (shift_X_of_le n K hi) ≫ K.d (n - i) (n - j) ≫
        eqToHom (shift_X_of_le n K (by omega : j ≤ n)).symm :=
  CategoryTheory.cochainToChainShiftObj_d_of_le n K hi hij

private lemma shift_d_of_not (n : ℕ) (K : CochainComplex A ℕ) {i j : ℕ}
    (h : ¬ (i ≤ n ∧ j + 1 = i)) :
    ((CategoryTheory.cochainToChainShift n).obj K).d i j = 0 :=
  CategoryTheory.cochainToChainShiftObj_d_of_not n K h

private lemma shift_map_f_of_le (n : ℕ) {K L : CochainComplex A ℕ} (φ : K ⟶ L)
    {q : ℕ} (hq : q ≤ n) :
    ((CategoryTheory.cochainToChainShift n).map φ).f q =
      eqToHom (shift_X_of_le n K hq) ≫ φ.f (n - q) ≫
        eqToHom (shift_X_of_le n L hq).symm :=
  CategoryTheory.cochainToChainShift_map_f_of_le n φ hq

private def shiftTopOrMidScHom (n p : ℕ) (hp0 : 0 < p) (hpn : p ≤ n)
    (K : CochainComplex A ℕ) :
    ((CategoryTheory.cochainToChainShift n).obj K).sc' (p + 1) p (p - 1) ⟶
      K.sc' (n - (p + 1)) (n - p) (n - (p - 1)) where
  τ₁ := if hp : p < n then
      eqToHom (shift_X_of_le n K (by omega : p + 1 ≤ n))
    else 0
  τ₂ := eqToHom (shift_X_of_le n K hpn)
  τ₃ := eqToHom (shift_X_of_le n K (by omega : p - 1 ≤ n))
  comm₁₂ := by
    dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
    by_cases hp : p < n
    · rw [dite_eq_left hp, shift_d_of_le n K (by omega : p + 1 ≤ n) rfl]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    · have hpeq : p = n := by omega
      subst p
      rw [dite_eq_right (lt_irrefl n), shift_d_of_not n K (by omega), zero_comp, zero_comp]
  comm₂₃ := by
    dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
    rw [shift_d_of_le n K hpn (Nat.sub_add_cancel hp0)]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

private lemma shiftTopOrMidScHom_homologyMap (n p : ℕ) (hp0 : 0 < p) (hpn : p ≤ n)
    (K : CochainComplex A ℕ) :
    (((CategoryTheory.cochainToChainShift n).obj K).homologyIsoSc' (p + 1) p (p - 1)
        (ComplexShape.prev_eq' _ (by rw [ComplexShape.down_Rel]))
        (ComplexShape.next_eq' _ (by rw [ComplexShape.down_Rel]; omega))).hom ≫
      ShortComplex.homologyMap (shiftTopOrMidScHom n p hp0 hpn K) ≫
      (K.homologyIsoSc' (n - (p + 1)) (n - p) (n - (p - 1))
        (up_prev_sub hpn)
        (ComplexShape.next_eq' _ (by rw [ComplexShape.up_Rel]; omega))).inv =
      (CategoryTheory.cochainToChainShiftHomologyIso n K p hp0 hpn).hom := by
  by_cases hp : p < n
  · let α :
        ((CategoryTheory.cochainToChainShift n).obj K).sc' (p + 1) p (p - 1) ⟶
          K.sc' (n - (p + 1)) (n - p) (n - (p - 1)) :=
      (CategoryTheory.cochainToChainShiftScMidIso n K p hp0 hp).hom
    have hα :
        ShortComplex.homologyMap (shiftTopOrMidScHom n p hp0 hpn K) =
          ShortComplex.homologyMap α :=
      CategoryTheory.shortComplex_homologyMap_ext_of_τ₂_eq rfl
    have hrhs :
        (CategoryTheory.cochainToChainShiftHomologyIso n K p hp0 hpn).hom =
          (((CategoryTheory.cochainToChainShift n).obj K).homologyIsoSc' (p + 1) p (p - 1)
              (ComplexShape.prev_eq' _ (by rw [ComplexShape.down_Rel]))
              (ComplexShape.next_eq' _ (by rw [ComplexShape.down_Rel]; omega))).hom ≫
            ShortComplex.homologyMap α ≫
            (K.homologyIsoSc' (n - (p + 1)) (n - p) (n - (p - 1))
              (up_prev_sub hpn)
              (ComplexShape.next_eq' _ (by rw [ComplexShape.up_Rel]; omega))).inv := by
      rw [CategoryTheory.cochainToChainShiftHomologyIso_of_lt n K hp0 hp]
      exact (ShortComplex.homologyMap_comp _ _).trans
        (congrArg (_ ≫ ·) (ShortComplex.homologyMap_comp _ _))
    rw [hα, hrhs]
  · have hpeq : p = n := by omega
    subst p
    let β :
        ((CategoryTheory.cochainToChainShift n).obj K).sc' (n + 1) n (n - 1) ⟶
          K.sc' (n - n) (n - n) (n - (n - 1)) :=
      CategoryTheory.cochainToChainShiftTopScHom n K hp0
    have hrhs :
        (CategoryTheory.cochainToChainShiftHomologyIso n K n hp0 (le_refl n)).hom =
          (((CategoryTheory.cochainToChainShift n).obj K).homologyIsoSc' (n + 1) n (n - 1)
              (ComplexShape.prev_eq' _ (by rw [ComplexShape.down_Rel]))
              (ComplexShape.next_eq' _ (by rw [ComplexShape.down_Rel]; omega))).hom ≫
            ShortComplex.homologyMap β ≫
            (K.homologyIsoSc' (n - n) (n - n) (n - (n - 1))
              ((ComplexShape.up ℕ).prev_eq_self (n - n)
                (fun hk ↦ by rw [ComplexShape.up_Rel] at hk; omega))
              (ComplexShape.next_eq' _ (by rw [ComplexShape.up_Rel]; omega))).inv := by
      have h1 :
          (CategoryTheory.cochainToChainShiftHomologyIso n K n hp0 (le_refl n)).hom =
            ((CategoryTheory.cochainToChainShiftHomologyTopIsoAux n K hp0).hom ≫
              eqToHom (congrArg (fun m ↦ K.homology m) (Nat.sub_self n))) ≫
              eqToHom (congrArg (fun m ↦ K.homology m) (Nat.sub_self n).symm) := by
        rw [CategoryTheory.cochainToChainShiftHomologyIso_self n K hp0]
        rfl
      rw [h1]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rfl
    rw [hrhs]
    congr 1
    change ShortComplex.homologyMap (shiftTopOrMidScHom n n hp0 hpn K) ≫
        ShortComplex.homologyMap (K.isoSc' (n - (n + 1)) (n - n) (n - (n - 1))
          (up_prev_sub (le_refl n))
          (ComplexShape.next_eq' _ (by rw [ComplexShape.up_Rel]; omega))).inv =
      ShortComplex.homologyMap β ≫
        ShortComplex.homologyMap (K.isoSc' (n - n) (n - n) (n - (n - 1))
          ((ComplexShape.up ℕ).prev_eq_self (n - n)
            (fun hk ↦ by rw [ComplexShape.up_Rel] at hk; omega))
          (ComplexShape.next_eq' _ (by rw [ComplexShape.up_Rel]; omega))).inv
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
    exact CategoryTheory.shortComplex_homologyMap_ext_of_τ₂_eq (by
      rw [ShortComplex.comp_τ₂, ShortComplex.comp_τ₂]
      dsimp only [shiftTopOrMidScHom, β, HomologicalComplex.isoSc', Iso.app_inv]
      rw [CategoryTheory.cochainToChainShiftTopScHom_τ₂,
        HomologicalComplex.natIsoSc'_inv_app_τ₂, HomologicalComplex.natIsoSc'_inv_app_τ₂]
      rfl)

private def shiftOpcyclesMap (n p : ℕ) (hp0 : 0 < p) (hpn : p ≤ n) (K : CochainComplex A ℕ) :
    ((CategoryTheory.cochainToChainShift n).obj K).opcycles p ⟶ K.opcycles (n - p) :=
  (((CategoryTheory.cochainToChainShift n).obj K).opcyclesIsoSc' (p + 1) p (p - 1)
      (ComplexShape.prev_eq' _ (by rw [ComplexShape.down_Rel]))
      (ComplexShape.next_eq' _ (by rw [ComplexShape.down_Rel]; omega))).hom ≫
    ShortComplex.opcyclesMap (shiftTopOrMidScHom n p hp0 hpn K) ≫
    (K.opcyclesIsoSc' (n - (p + 1)) (n - p) (n - (p - 1))
      (up_prev_sub hpn)
      (ComplexShape.next_eq' _ (by rw [ComplexShape.up_Rel]; omega))).inv

@[reassoc]
private lemma pOpcycles_shiftOpcyclesMap (n p : ℕ) (hp0 : 0 < p) (hpn : p ≤ n)
    (K : CochainComplex A ℕ) :
    ((CategoryTheory.cochainToChainShift n).obj K).pOpcycles p ≫
        shiftOpcyclesMap n p hp0 hpn K =
      eqToHom (shift_X_of_le n K hpn) ≫ K.pOpcycles (n - p) := by
  dsimp only [shiftOpcyclesMap]
  rw [HomologicalComplex.pOpcycles_opcyclesIsoSc'_hom_assoc, ShortComplex.p_opcyclesMap_assoc,
    HomologicalComplex.pOpcycles_opcyclesIsoSc'_inv]
  rfl

private lemma shiftOpcyclesMap_naturality (n p : ℕ) (hp0 : 0 < p) (hpn : p ≤ n)
    {K L : CochainComplex A ℕ} (φ : K ⟶ L) :
    HomologicalComplex.opcyclesMap ((CategoryTheory.cochainToChainShift n).map φ) p ≫
        shiftOpcyclesMap n p hp0 hpn L =
      shiftOpcyclesMap n p hp0 hpn K ≫ HomologicalComplex.opcyclesMap φ (n - p) := by
  rw [← cancel_epi (((CategoryTheory.cochainToChainShift n).obj K).pOpcycles p),
    HomologicalComplex.p_opcyclesMap_assoc, pOpcycles_shiftOpcyclesMap,
    pOpcycles_shiftOpcyclesMap_assoc, HomologicalComplex.p_opcyclesMap,
    shift_map_f_of_le n φ hpn]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private def shiftCyclesMap (n q : ℕ) (hq0 : 0 < q) (hqlt : q < n) (K : CochainComplex A ℕ) :
    ((CategoryTheory.cochainToChainShift n).obj K).cycles q ⟶ K.cycles (n - q) :=
  (((CategoryTheory.cochainToChainShift n).obj K).cyclesIsoSc' (q + 1) q (q - 1)
      (ComplexShape.prev_eq' _ (by rw [ComplexShape.down_Rel]))
      (ComplexShape.next_eq' _ (by rw [ComplexShape.down_Rel]; omega))).hom ≫
    ShortComplex.cyclesMap (shiftTopOrMidScHom n q hq0 (le_of_lt hqlt) K) ≫
    (K.cyclesIsoSc' (n - (q + 1)) (n - q) (n - (q - 1))
      (ComplexShape.prev_eq' _ (by rw [ComplexShape.up_Rel]; omega))
      (ComplexShape.next_eq' _ (by rw [ComplexShape.up_Rel]; omega))).inv

@[reassoc]
private lemma shiftCyclesMap_iCycles (n q : ℕ) (hq0 : 0 < q) (hqlt : q < n)
    (K : CochainComplex A ℕ) :
    shiftCyclesMap n q hq0 hqlt K ≫ K.iCycles (n - q) =
      ((CategoryTheory.cochainToChainShift n).obj K).iCycles q ≫
        eqToHom (shift_X_of_le n K (le_of_lt hqlt)) := by
  dsimp only [shiftCyclesMap]
  rw [Category.assoc, Category.assoc, HomologicalComplex.cyclesIsoSc'_inv_iCycles,
    ShortComplex.cyclesMap_i, HomologicalComplex.cyclesIsoSc'_hom_iCycles_assoc]
  rfl

private lemma shiftCyclesMap_naturality (n q : ℕ) (hq0 : 0 < q) (hqlt : q < n)
    {K L : CochainComplex A ℕ} (φ : K ⟶ L) :
    HomologicalComplex.cyclesMap ((CategoryTheory.cochainToChainShift n).map φ) q ≫
        shiftCyclesMap n q hq0 hqlt L =
      shiftCyclesMap n q hq0 hqlt K ≫ HomologicalComplex.cyclesMap φ (n - q) := by
  rw [← cancel_mono (L.iCycles (n - q)), Category.assoc, Category.assoc,
    shiftCyclesMap_iCycles, HomologicalComplex.cyclesMap_i,
    shiftCyclesMap_iCycles_assoc, HomologicalComplex.cyclesMap_i_assoc,
    shift_map_f_of_le n φ (le_of_lt hqlt)]
  simp only [Category.assoc, eqToHom_refl, eqToHom_trans, Category.comp_id]

/-- **Connecting-morphism compatibility under `CategoryTheory.cochainToChainShift`**.
For any short exact sequence `S` in `CochainComplex A ℕ`, `n ≥ p = q + 1`, and `0 < q`, the
connecting morphism of `S.map (cochainToChainShift n)` from degree `p` to degree `q` agrees with
the cochain connecting morphism `hS.δ (n - p) (n - q)` via `cochainToChainShiftHomologyIso`. -/
theorem cochainToChainShift_shortExact_δ (n : ℕ)
    {S : ShortComplex (CochainComplex A ℕ)} (hS : S.ShortExact)
    (p q : ℕ) (hq0 : 0 < q) (hpq : q + 1 = p) (hpn : p ≤ n) :
    (cochainToChainShift_shortComplex_shortExact n hS).δ p q hpq ≫
        (CategoryTheory.cochainToChainShiftHomologyIso n S.X₁ q hq0 (by omega)).hom =
      (CategoryTheory.cochainToChainShiftHomologyIso n S.X₃ p (by omega) hpn).hom ≫
        hS.δ (n - p) (n - q) (by rw [ComplexShape.up_Rel]; omega) := by
  have hp0 : 0 < p := by omega
  have hqlt : q < n := by omega
  let hSn := cochainToChainShift_shortComplex_shortExact n hS
  let S₁ := HomologicalComplex.HomologySequence.snakeInput hSn p q hpq
  let S₂ := HomologicalComplex.HomologySequence.snakeInput hS (n - p) (n - q)
    (by rw [ComplexShape.up_Rel]; omega)
  have hι : ∀ K : CochainComplex A ℕ,
      (CategoryTheory.cochainToChainShiftHomologyIso n K p hp0 hpn).hom ≫
          K.homologyι (n - p) =
        ((CategoryTheory.cochainToChainShift n).obj K).homologyι p ≫
          shiftOpcyclesMap n p hp0 hpn K := fun K ↦ by
    rw [← shiftTopOrMidScHom_homologyMap n p hp0 hpn K]
    dsimp only [shiftOpcyclesMap]
    simp only [Category.assoc]
    rw [HomologicalComplex.homologyIsoSc'_inv_ι,
      ShortComplex.homologyι_naturality_assoc,
      HomologicalComplex.homologyIsoSc'_hom_ι_assoc]
  have hπ : ∀ K : CochainComplex A ℕ,
      shiftCyclesMap n q hq0 hqlt K ≫ K.homologyπ (n - q) =
        ((CategoryTheory.cochainToChainShift n).obj K).homologyπ q ≫
          (CategoryTheory.cochainToChainShiftHomologyIso n K q hq0
            (le_of_lt hqlt)).hom := fun K ↦ by
    rw [← shiftTopOrMidScHom_homologyMap n q hq0 (le_of_lt hqlt) K]
    dsimp only [shiftCyclesMap]
    simp only [Category.assoc]
    rw [HomologicalComplex.π_homologyIsoSc'_hom_assoc,
      ShortComplex.homologyπ_naturality_assoc,
      HomologicalComplex.π_homologyIsoSc'_inv]
  have hopc : ∀ K : CochainComplex A ℕ,
      shiftOpcyclesMap n p hp0 hpn K ≫ K.opcyclesToCycles (n - p) (n - q) =
        ((CategoryTheory.cochainToChainShift n).obj K).opcyclesToCycles p q ≫
          shiftCyclesMap n q hq0 hqlt K := fun K ↦ by
    rw [← cancel_epi (((CategoryTheory.cochainToChainShift n).obj K).pOpcycles p),
      ← cancel_mono (K.iCycles (n - q)), Category.assoc, Category.assoc, Category.assoc,
      HomologicalComplex.opcyclesToCycles_iCycles, pOpcycles_shiftOpcyclesMap_assoc,
      HomologicalComplex.p_fromOpcycles]
    simp only [Category.assoc]
    rw [shiftCyclesMap_iCycles, HomologicalComplex.opcyclesToCycles_iCycles_assoc,
      HomologicalComplex.p_fromOpcycles_assoc, shift_d_of_le n K hpn hpq]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  let φ : S₁ ⟶ S₂ :=
    { f₀ :=
        { τ₁ := (CategoryTheory.cochainToChainShiftHomologyIso n S.X₁ p hp0 hpn).hom
          τ₂ := (CategoryTheory.cochainToChainShiftHomologyIso n S.X₂ p hp0 hpn).hom
          τ₃ := (CategoryTheory.cochainToChainShiftHomologyIso n S.X₃ p hp0 hpn).hom
          comm₁₂ := (CategoryTheory.cochainToChainShiftHomologyIso_hom_naturality
            n S.f p hp0 hpn).symm
          comm₂₃ := (CategoryTheory.cochainToChainShiftHomologyIso_hom_naturality
            n S.g p hp0 hpn).symm }
      f₁ :=
        { τ₁ := shiftOpcyclesMap n p hp0 hpn S.X₁
          τ₂ := shiftOpcyclesMap n p hp0 hpn S.X₂
          τ₃ := shiftOpcyclesMap n p hp0 hpn S.X₃
          comm₁₂ := (shiftOpcyclesMap_naturality n p hp0 hpn S.f).symm
          comm₂₃ := (shiftOpcyclesMap_naturality n p hp0 hpn S.g).symm }
      f₂ :=
        { τ₁ := shiftCyclesMap n q hq0 hqlt S.X₁
          τ₂ := shiftCyclesMap n q hq0 hqlt S.X₂
          τ₃ := shiftCyclesMap n q hq0 hqlt S.X₃
          comm₁₂ := (shiftCyclesMap_naturality n q hq0 hqlt S.f).symm
          comm₂₃ := (shiftCyclesMap_naturality n q hq0 hqlt S.g).symm }
      f₃ :=
        { τ₁ := (CategoryTheory.cochainToChainShiftHomologyIso n S.X₁ q hq0 (le_of_lt hqlt)).hom
          τ₂ := (CategoryTheory.cochainToChainShiftHomologyIso n S.X₂ q hq0 (le_of_lt hqlt)).hom
          τ₃ := (CategoryTheory.cochainToChainShiftHomologyIso n S.X₃ q hq0 (le_of_lt hqlt)).hom
          comm₁₂ := (CategoryTheory.cochainToChainShiftHomologyIso_hom_naturality n S.f q hq0
            (le_of_lt hqlt)).symm
          comm₂₃ := (CategoryTheory.cochainToChainShiftHomologyIso_hom_naturality n S.g q hq0
            (le_of_lt hqlt)).symm }
      comm₀₁ := ShortComplex.hom_ext _ _ (hι S.X₁) (hι S.X₂) (hι S.X₃)
      comm₁₂ := ShortComplex.hom_ext _ _ (hopc S.X₁) (hopc S.X₂) (hopc S.X₃)
      comm₂₃ := ShortComplex.hom_ext _ _ (hπ S.X₁) (hπ S.X₂) (hπ S.X₃) }
  exact ShortComplex.SnakeInput.naturality_δ φ

end CochainShiftExactness

section DualConnectingMorphisms

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type u') [Ring k] [Linear k C] (M : C)

/-- **Dualized Mayer–Vietoris connecting morphism via `cochainToChainShift`.**
For any pushout square `sq : IsPushout t l r b` of simplicial sets with `[Mono t]`, the
connecting morphism of the shifted dual Mayer–Vietoris sequence in degrees `0 < q`, `q + 1 = p ≤ n`
agrees with `SSet.mayerVietorisCochainδ R k M sq (n - p) (n - q)` via
`cosimplicialN_cochainShift_naturalIso` and `sSetAlternatingCofaceLinearYonedaIso`. -/
theorem cochainToChainShift_mayerVietoris_δ (n : ℕ)
    {X₁ X₂ X₃ X₄ : SSet.{w}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}
    (sq : IsPushout t l r b) [Mono t]
    (p q : ℕ) (hq0 : 0 < q) (hpq : q + 1 = p) (hpn : p ≤ n) :
    let hS := cochainToChainShift_mayerVietoris_shortExact R k M n sq
    hS.δ p q hpq ≫
        ((cosimplicialN_cochainShift_naturalIso (ModuleCat.{v} k) n q hq0 (by omega)).app
            ((linearYonedaSSetCosimplicial (C := C) k R M).obj (op X₄))).hom ≫
          HomologicalComplex.homologyMap
            (sSetAlternatingCofaceLinearYonedaIso (C := C) k R M X₄).hom (n - q) =
      ((cosimplicialN_cochainShift_naturalIso (ModuleCat.{v} k) n p (by omega) hpn).app
          ((linearYonedaSSetCosimplicial (C := C) k R M).obj (op X₁))).hom ≫
        HomologicalComplex.homologyMap
          (sSetAlternatingCofaceLinearYonedaIso (C := C) k R M X₁).hom (n - p) ≫
        SSet.mayerVietorisCochainδ R k M sq (n - p) (n - q) (by omega) := by
  dsimp only
  have hdpq : (n - p) + 1 = n - q := by omega
  have hmvN := linearDual_mayerVietoris_cosimplicialN_shortExact R k M sq
  have hshift := cochainToChainShift_shortExact_δ n hmvN p q hq0 hpq hpn
  dsimp only [ShortComplex.map_X₁, ShortComplex.map_X₃,
    mayerVietorisLinearYonedaCosimplicialShortComplex] at hshift
  change (cochainToChainShift_shortComplex_shortExact n hmvN).δ p q hpq ≫ _ = _
  let N := CategoryTheory.Abelian.DoldKan.cosimplicialN (A := ModuleCat.{v} k)
  let _ : PreservesBinaryBiproducts N :=
    preservesBinaryBiproducts_of_preservesBinaryProducts N
  let _ : N.Additive := Functor.additive_of_preservesBinaryBiproducts N
  let toAlt : ∀ Y : SSet.{w},
      N.obj ((linearYonedaSSetCosimplicial (C := C) k R M).obj (op Y)) ⟶
        (Y.chainComplex R).linearYonedaObj k M := fun Y ↦
    (CategoryTheory.Idempotents.DoldKan.cosimplicialNToAlternatingCoface.app
        ((linearYonedaSSetCosimplicial (C := C) k R M).obj (op Y)) :
        N.obj ((linearYonedaSSetCosimplicial (C := C) k R M).obj (op Y)) ⟶ _) ≫
      (sSetAlternatingCofaceLinearYonedaIso (C := C) k R M Y).hom
  have htoAlt : ∀ {Y Z : SSet.{w}} (g : Z ⟶ Y),
      N.map ((linearYonedaSSetCosimplicial (C := C) k R M).map g.op) ≫ toAlt Z =
        toAlt Y ≫ SSet.cochainComplexMap (R := R) (k := k) (M := M) g := fun {Y Z} g ↦
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ (sSetAlternatingCofaceLinearYonedaIso (C := C) k R M Z).hom)
        (CategoryTheory.Idempotents.DoldKan.cosimplicialNToAlternatingCoface.naturality
          ((linearYonedaSSetCosimplicial (C := C) k R M).map g.op))).trans <|
        (Category.assoc _ _ _).trans <|
          congrArg (_ ≫ ·) (sSetAlternatingCofaceLinearYonedaIso_naturality (C := C) k R M g)
  let e :
      (mayerVietorisLinearYonedaCosimplicialShortComplex R k M sq.toCommSq).map N ⟶
        SSet.mayerVietorisCochainShortComplex R k M sq.toCommSq :=
    { τ₁ := toAlt X₄
      τ₂ := (N.mapBiprod
          ((linearYonedaSSetCosimplicial (C := C) k R M).obj (op X₂))
          ((linearYonedaSSetCosimplicial (C := C) k R M).obj (op X₃))).hom ≫
        biprod.map (toAlt X₂) (toAlt X₃)
      τ₃ := toAlt X₁
      comm₁₂ := by
        dsimp only [mayerVietorisLinearYonedaCosimplicialShortComplex, ShortComplex.map_f,
          ShortComplex.map_X₁, ShortComplex.map_X₂]
        apply biprod.hom_ext
        · simp only [Category.assoc]
          rw [biprod.lift_fst, biprod.map_fst, ← Category.assoc (N.mapBiprod _ _).hom,
            Functor.mapBiprod_hom, biprod.lift_fst, ← Functor.map_comp_assoc, biprod.lift_fst]
          exact (htoAlt r).symm
        · simp only [Category.assoc]
          rw [biprod.lift_snd, biprod.map_snd, ← Category.assoc (N.mapBiprod _ _).hom,
            Functor.mapBiprod_hom, biprod.lift_snd, ← Functor.map_comp_assoc, biprod.lift_snd]
          exact (htoAlt b).symm
      comm₂₃ := by
        dsimp only [mayerVietorisLinearYonedaCosimplicialShortComplex, ShortComplex.map_g,
          ShortComplex.map_X₂, ShortComplex.map_X₃]
        rw [Category.assoc, ← Iso.eq_inv_comp]
        apply biprod.hom_ext'
        · rw [biprod.inl_map_assoc, biprod.inl_desc, ← Category.assoc biprod.inl,
            Functor.mapBiprod_inv, biprod.inl_desc, ← Functor.map_comp_assoc, biprod.inl_desc]
          exact (htoAlt t).symm
        · rw [biprod.inr_map_assoc, biprod.inr_desc, ← Category.assoc biprod.inr,
            Functor.mapBiprod_inv, biprod.inr_desc, ← Functor.map_comp_assoc, biprod.inr_desc,
            Functor.map_neg, Preadditive.comp_neg, Preadditive.neg_comp]
          exact congrArg (-·) (htoAlt l).symm }
  have hnat := HomologicalComplex.HomologySequence.δ_naturality e hmvN
    (SSet.shortExact_mayerVietorisCochainShortComplex R k M sq) (n - p) (n - q)
    (by rw [ComplexShape.up_Rel]; omega)
  dsimp only [ShortComplex.map_X₁, ShortComplex.map_X₃,
    mayerVietorisLinearYonedaCosimplicialShortComplex] at hnat
  rw [← SSet.mayerVietorisCochainδ_def R k M sq (n - p) (n - q) hdpq] at hnat
  have hcomp₁ :
      HomologicalComplex.homologyMap e.τ₁ (n - q) =
        (CategoryTheory.Abelian.DoldKan.cosimplicialNHomologyIsoAlternatingCoface
            ((linearYonedaSSetCosimplicial (C := C) k R M).obj (op X₄)) (n - q)).hom ≫
          HomologicalComplex.homologyMap
            (sSetAlternatingCofaceLinearYonedaIso (C := C) k R M X₄).hom (n - q) :=
    (HomologicalComplex.homologyMap_comp
      (CategoryTheory.Idempotents.DoldKan.cosimplicialNToAlternatingCoface.app
        ((linearYonedaSSetCosimplicial (C := C) k R M).obj (op X₄)))
      (sSetAlternatingCofaceLinearYonedaIso (C := C) k R M X₄).hom (n - q)).trans
      (congrArg (· ≫ _)
        (CategoryTheory.Abelian.DoldKan.cosimplicialNHomologyIsoAlternatingCoface_hom
          ((linearYonedaSSetCosimplicial (C := C) k R M).obj (op X₄)) (n - q)).symm)
  have hcomp₃ :
      HomologicalComplex.homologyMap e.τ₃ (n - p) =
        (CategoryTheory.Abelian.DoldKan.cosimplicialNHomologyIsoAlternatingCoface
            ((linearYonedaSSetCosimplicial (C := C) k R M).obj (op X₁)) (n - p)).hom ≫
          HomologicalComplex.homologyMap
            (sSetAlternatingCofaceLinearYonedaIso (C := C) k R M X₁).hom (n - p) :=
    (HomologicalComplex.homologyMap_comp
      (CategoryTheory.Idempotents.DoldKan.cosimplicialNToAlternatingCoface.app
        ((linearYonedaSSetCosimplicial (C := C) k R M).obj (op X₁)))
      (sSetAlternatingCofaceLinearYonedaIso (C := C) k R M X₁).hom (n - p)).trans
      (congrArg (· ≫ _)
        (CategoryTheory.Abelian.DoldKan.cosimplicialNHomologyIsoAlternatingCoface_hom
          ((linearYonedaSSetCosimplicial (C := C) k R M).obj (op X₁)) (n - p)).symm)
  rw [hcomp₁, hcomp₃] at hnat
  simp only [cosimplicialN_cochainShift_naturalIso_app, Iso.trans_hom]
  have hshift' := congrArg (· ≫
    (CategoryTheory.Abelian.DoldKan.cosimplicialNHomologyIsoAlternatingCoface
        ((linearYonedaSSetCosimplicial (C := C) k R M).obj (op X₄)) (n - q)).hom ≫
      HomologicalComplex.homologyMap
        (sSetAlternatingCofaceLinearYonedaIso (C := C) k R M X₄).hom (n - q)) hshift
  have hnat' := congrArg
    ((CategoryTheory.cochainToChainShiftHomologyIso n
      (N.obj ((linearYonedaSSetCosimplicial (C := C) k R M).obj (op X₁))) p (by omega) hpn).hom ≫
      ·) hnat
  simp only [Category.assoc] at hshift' hnat' ⊢
  exact hshift'.trans hnat'

/-- The relative cochain short complex
`0 ⟶ Hom(C(P; R), M) ⟶ Hom(C(P.right; R), M) ⟶ Hom(C(P.left; R), M) ⟶ 0`
of a simplicial-set pair `P : SSetPair.{w}`. -/
def relativeCochainShortComplex (P : SSetPair.{w}) :
    ShortComplex (CochainComplex (ModuleCat.{v} k) ℕ) :=
  (P.chainComplexShortComplex R).op.map (TauCeti.ChainComplex.linearYonedaFunctor k M)

/-- The relative cochain short complex of any simplicial-set pair `P : SSetPair.{w}` is short
exact. -/
theorem shortExact_relativeCochainShortComplex (P : SSetPair.{w}) :
    (relativeCochainShortComplex R k M P).ShortExact := by
  rw [relativeCochainShortComplex.eq_def]
  exact TauCeti.ChainComplex.shortExact_map_linearYonedaFunctor k M
    (P.shortExact_chainComplexShortComplex R)

/-- Shifting `relativeCochainShortComplex R k M P` by `CategoryTheory.cochainToChainShift n`
preserves short exactness in `ChainComplex (ModuleCat.{v} k) ℕ`. -/
theorem cochainToChainShift_relativeCochain_shortExact (P : SSetPair.{w}) (n : ℕ) :
    ((relativeCochainShortComplex R k M P).map (CategoryTheory.cochainToChainShift n)).ShortExact :=
  cochainToChainShift_shortComplex_shortExact n (shortExact_relativeCochainShortComplex R k M P)

/-- **Relative simplicial cohomology connecting morphism via `cochainToChainShift`.**
For any pair `P : SSetPair.{w}` and `0 < q`, `q + 1 = p ≤ n`, the connecting morphism of the
shifted relative cochain sequence identifies with the relative cochain connecting morphism
`(shortExact_relativeCochainShortComplex R k M P).δ (n - p) (n - q)` via
`CategoryTheory.cochainToChainShiftHomologyIso`. -/
theorem cochainToChainShift_relativeCohomology_δ (P : SSetPair.{w}) (n : ℕ)
    (p q : ℕ) (hq0 : 0 < q) (hpq : q + 1 = p) (hpn : p ≤ n) :
    (cochainToChainShift_relativeCochain_shortExact R k M P n).δ p q hpq ≫
        (CategoryTheory.cochainToChainShiftHomologyIso n
          (relativeCochainShortComplex R k M P).X₁ q hq0 (by omega)).hom =
      (CategoryTheory.cochainToChainShiftHomologyIso n
          (relativeCochainShortComplex R k M P).X₃ p (by omega) hpn).hom ≫
        (shortExact_relativeCochainShortComplex R k M P).δ (n - p) (n - q)
          (by rw [ComplexShape.up_Rel]; omega) :=
  cochainToChainShift_shortExact_δ n
    (shortExact_relativeCochainShortComplex R k M P) p q hq0 hpq hpn

end DualConnectingMorphisms

section ExcisionPullback

private lemma coverSubcomplex_isPushout {X : SSet.{w}} {A B : X.Subcomplex} (hcov : A ⊔ B = ⊤) :
    IsPushout
      (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A))
      (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B))
      A.ι B.ι := by
  have hsq : SSet.Subcomplex.BicartSq (A ⊓ B) A B ⊤ := ⟨hcov, rfl⟩
  refine IsPushout.of_iso hsq.isPushout (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (SSet.Subcomplex.topIso X) ?_ ?_ ?_ ?_
  all_goals simp [SSet.Subcomplex.topIso_hom]

section AbelianPullback

variable {B : Type u} [Category.{v} B] [Abelian B]

/-- Any short exact sequence `0 ⟶ P --(f, g)--> X ⊞ Y --(h - k)--> Z ⟶ 0` in an abelian category
presents `P` as the pullback of `h : X ⟶ Z` and `k : Y ⟶ Z`. -/
theorem isPullback_of_biprod_shortComplex {P X Y Z : B}
    {f : P ⟶ X} {g : P ⟶ Y} {h : X ⟶ Z} {k : Y ⟶ Z} (w : f ≫ h = g ≫ k)
    (hS : (ShortComplex.mk (biprod.lift f g) (biprod.desc h (-k))
      (by simp [w])).ShortExact) :
    IsPullback f g h k := by
  let fork : PullbackCone h k → KernelFork (biprod.desc h (-k)) :=
    fun s ↦ KernelFork.ofι (biprod.lift s.fst s.snd) (by simp [s.condition])
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w
    (fun s ↦ hS.fIsKernel.lift (fork s))
    (fun s ↦ by
      have hfst := congrArg (· ≫ biprod.fst) (hS.fIsKernel.fac (fork s) WalkingParallelPair.zero)
      simpa [fork] using hfst)
    (fun s ↦ by
      have hsnd := congrArg (· ≫ biprod.snd) (hS.fIsKernel.fac (fork s) WalkingParallelPair.zero)
      simpa [fork] using hsnd)
    (fun s m hm₁ hm₂ ↦ by
      refine Fork.IsLimit.hom_ext hS.fIsKernel ?_
      have hk := hS.fIsKernel.fac (fork s) WalkingParallelPair.zero
      apply biprod.hom_ext
      · simpa [fork, hm₁] using (congrArg (· ≫ biprod.fst) hk).symm
      · simpa [fork, hm₂] using (congrArg (· ≫ biprod.snd) hk).symm))

end AbelianPullback

section SimplicialPullback

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type u') [Ring k] [Linear k C] (M : C)

/-- Dual Mayer–Vietoris square in `CosimplicialObject (ModuleCat.{v} k)` is a pullback square
for any pushout square `sq : IsPushout t l r b` of simplicial sets with `[Mono t]`. -/
theorem linearDual_mayerVietoris_cosimplicial_isPullback
    {X₁ X₂ X₃ X₄ : SSet.{w}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}
    (sq : IsPushout t l r b) [Mono t] :
    IsPullback
      ((linearYonedaSSetCosimplicial (C := C) k R M).map r.op)
      ((linearYonedaSSetCosimplicial (C := C) k R M).map b.op)
      ((linearYonedaSSetCosimplicial (C := C) k R M).map t.op)
      ((linearYonedaSSetCosimplicial (C := C) k R M).map l.op) :=
  isPullback_of_biprod_shortComplex
    (by simp [← Functor.map_comp, ← op_comp, sq.w])
    (linearDual_mayerVietoris_cosimplicialExact R k M sq)

/-- Excision isomorphism on relative cochains: when `A ⊔ B = ⊤`, `SSet.Subcomplex.excisionMap A B`
induces an isomorphism `(B.pair.chainComplex R).linearYonedaObj k M ≅ ((interPair A B).chainComplex
R).linearYonedaObj k M`. -/
theorem isIso_cochainComplexMap_excisionMap {X : SSet.{w}} {A B : X.Subcomplex}
    (hcov : A ⊔ B = ⊤) :
    IsIso (SSetPair.cochainComplexMap (R := R) (k := k) (M := M)
      (SSet.Subcomplex.excisionMap A B)) :=
  SSetPair.isIso_cochainComplexMap_of_relativeSimplex_equiv (SSet.Subcomplex.excisionMap A B)
    (SSet.Subcomplex.excisionRelativeSimplexEquiv hcov)
    (fun n x ↦ by
      rw [SSet.Subcomplex.excisionRelativeSimplexEquiv_apply_val, SSet.Subcomplex.excisionMap_right]
      rfl)

/-- **Alternating coface excision pullback square.**
For a cover `A ⊔ B = ⊤` of a simplicial set `X`, applying `alternatingCofaceMapComplex` to the
cosimplicial linear-Yoneda dual of the cover square yields a pullback square in
`CochainComplex (ModuleCat.{v} k) ℕ`. -/
theorem cosimplicialAlternating_excisionPullback {X : SSet.{w}} {A B : X.Subcomplex}
    (hcov : A ⊔ B = ⊤) :
    IsPullback
      ((AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{v} k)).map
        ((linearYonedaSSetCosimplicial (C := C) k R M).map A.ι.op))
      ((AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{v} k)).map
        ((linearYonedaSSetCosimplicial (C := C) k R M).map B.ι.op))
      ((AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{v} k)).map
        ((linearYonedaSSetCosimplicial (C := C) k R M).map
          (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A)).op))
      ((AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{v} k)).map
        ((linearYonedaSSetCosimplicial (C := C) k R M).map
          (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)).op)) := by
  let F := AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{v} k)
  let t := SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A)
  let l := SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)
  let r := A.ι
  let b := B.ι
  have sq : IsPushout t l r b := coverSubcomplex_isPushout hcov
  have hcomm :
      F.map ((linearYonedaSSetCosimplicial (C := C) k R M).map r.op) ≫
        F.map ((linearYonedaSSetCosimplicial (C := C) k R M).map t.op) =
      F.map ((linearYonedaSSetCosimplicial (C := C) k R M).map b.op) ≫
        F.map ((linearYonedaSSetCosimplicial (C := C) k R M).map l.op) := by
    rw [← F.map_comp, ← F.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← op_comp,
      ← op_comp, sq.w]
  have hse : (ShortComplex.mk
      (biprod.lift (F.map ((linearYonedaSSetCosimplicial (C := C) k R M).map r.op))
        (F.map ((linearYonedaSSetCosimplicial (C := C) k R M).map b.op)))
      (biprod.desc (F.map ((linearYonedaSSetCosimplicial (C := C) k R M).map t.op))
        (-(F.map ((linearYonedaSSetCosimplicial (C := C) k R M).map l.op))))
      (by simp [hcomm])).ShortExact := by
    refine ShortComplex.shortExact_of_iso ?_
      (SSet.shortExact_mayerVietorisCochainShortComplex R k M sq)
    let e := fun (Y : SSet.{w}) ↦ (sSetAlternatingCofaceLinearYonedaIso (C := C) k R M Y).symm
    refine ShortComplex.isoMk (e X) (biprod.mapIso (e (A : SSet.{w})) (e (B : SSet.{w})))
      (e ((A ⊓ B : X.Subcomplex) : SSet.{w})) ?_ ?_
    · apply biprod.hom_ext
      · dsimp only [e, Iso.symm_hom]
        rw [Category.assoc, biprod.lift_fst, biprod.mapIso_hom, Category.assoc, biprod.map_fst]
        erw [← Category.assoc, biprod.lift_fst]
        exact (sSetAlternatingCofaceLinearYonedaIso_inv_naturality (C := C) k R M r).symm
      · dsimp only [e, Iso.symm_hom]
        rw [Category.assoc, biprod.lift_snd, biprod.mapIso_hom, Category.assoc, biprod.map_snd]
        erw [← Category.assoc, biprod.lift_snd]
        exact (sSetAlternatingCofaceLinearYonedaIso_inv_naturality (C := C) k R M b).symm
    · apply biprod.hom_ext'
      · dsimp only [e, Iso.symm_hom]
        rw [biprod.mapIso_hom, biprod.inl_map_assoc, biprod.inl_desc]
        erw [biprod.inl_desc_assoc]
        exact (sSetAlternatingCofaceLinearYonedaIso_inv_naturality (C := C) k R M t).symm
      · dsimp only [e, Iso.symm_hom]
        rw [biprod.mapIso_hom, biprod.inr_map_assoc, biprod.inr_desc, Preadditive.comp_neg]
        erw [biprod.inr_desc_assoc, Preadditive.neg_comp]
        rw [Iso.symm_hom]
        rfl
  exact isPullback_of_biprod_shortComplex hcomm hse

/-- Normalized Dold–Kan `cosimplicialN` image of the cover square is likewise a pullback square
in `CochainComplex (ModuleCat.{v} k) ℕ`. -/
theorem cosimplicialN_excisionPullback {X : SSet.{w}} {A B : X.Subcomplex}
    (hcov : A ⊔ B = ⊤) :
    IsPullback
      (CategoryTheory.Abelian.DoldKan.cosimplicialN.map
        ((linearYonedaSSetCosimplicial (C := C) k R M).map A.ι.op))
      (CategoryTheory.Abelian.DoldKan.cosimplicialN.map
        ((linearYonedaSSetCosimplicial (C := C) k R M).map B.ι.op))
      (CategoryTheory.Abelian.DoldKan.cosimplicialN.map
        ((linearYonedaSSetCosimplicial (C := C) k R M).map
          (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A)).op))
      (CategoryTheory.Abelian.DoldKan.cosimplicialN.map
        ((linearYonedaSSetCosimplicial (C := C) k R M).map
          (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)).op)) :=
  (linearDual_mayerVietoris_cosimplicial_isPullback R k M
    (coverSubcomplex_isPushout hcov)).map CategoryTheory.Abelian.DoldKan.cosimplicialN

end SimplicialPullback

end ExcisionPullback

section Witness

/-- Concrete nontrivial witness combining `CategoryTheory.Abelian.DoldKan.cosimplicialΓ`,
`cosimplicialN_cochainShift_naturalIso`, and
`CategoryTheory.Abelian.DoldKan.cosimplicialTwoTermComplex`: in `AddCommGrpCat.{0}`, shifting
`cosimplicialN.obj (cosimplicialΓ.obj K)` at `n = 2` yields a nontrivial homology group at
`q = 1` (corresponding to `H¹(K) ≅ ℤ / 2ℤ`) and a zero homology group at `q = 3`. -/
theorem mulTwoCosimplicialShift_witness :
    let X := CategoryTheory.Abelian.DoldKan.cosimplicialΓ.obj
      CategoryTheory.Abelian.DoldKan.cosimplicialTwoTermComplex
    Nontrivial (((shiftedCosimplicialN AddCommGrpCat.{0} 2).obj X).homology 1) ∧
      IsZero (((shiftedCosimplicialN AddCommGrpCat.{0} 2).obj X).homology 3) := by
  let X := CategoryTheory.Abelian.DoldKan.cosimplicialΓ.obj
    CategoryTheory.Abelian.DoldKan.cosimplicialTwoTermComplex
  have e := (cosimplicialN_cochainShift_naturalIso AddCommGrpCat.{0} 2 1
    (by omega) (by omega)).app X
  have hn : ¬ IsZero (((shiftedCosimplicialN AddCommGrpCat.{0} 2).obj X).homology 1) := by
    intro hz
    exact CategoryTheory.Abelian.DoldKan.not_isZero_alternatingCoface_twoTermComplex_homology_one
      (hz.of_iso e.symm)
  have hnt : Nontrivial (((shiftedCosimplicialN AddCommGrpCat.{0} 2).obj X).homology 1) :=
    not_subsingleton_iff_nontrivial.mp fun h ↦
      hn (AddCommGrpCat.isZero_iff_subsingleton.mpr h)
  exact ⟨hnt, isZero_shiftedCosimplicialN_homology AddCommGrpCat.{0} 2 X 3 (by omega)⟩

end Witness

end AlgebraicTopology.SSetExcisionMVInterop

end
