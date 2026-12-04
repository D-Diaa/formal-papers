/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.DG.Cohomology.Basic
public import TauCeti.CategoryTheory.DG.QuasiEquivalence
public import TauCeti.CategoryTheory.DG.ShiftClosure.Basic

/-!
# Graded Cohomology Functoriality, Quasi-Equivalence Detection, and Shift Closure

For differential graded functors `F : C → D` over a commutative ring `R`, this module (in
namespace `PaperLib.CategoryTheory.DG`) constructs the internally `ℤ`-graded `R`-linear total
cohomology functor `PaperLib.CategoryTheory.DG.mapDGCohomologyCategory : H*(C) ⥤ H*(D)`, proves
sharp cohomological detection of quasi-fully faithful functors and quasi-equivalences, establishes
shifted cohomology identifications in `TauCeti.DGShiftClosure C` together with degree-zero
isomorphism reflection, and constructs a `[Nontrivial R]` separation example showing that
equivalence on `H⁰` alone does not detect quasi-fully faithfulness. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.CategoryTheory.DG.mapDGCohomologyHomLinearMap`: morphism-level direct sum of induced
  cohomology `R`-linear maps `⨁ n : ℤ, H^n(F_{X,Y})`.
* `PaperLib.CategoryTheory.DG.mapDGCohomologyCategory`: total graded cohomology functor
  `H*(F) : H*(C) ⥤ H*(D)`.
* `PaperLib.CategoryTheory.DG.mapDGCohomologyCategoryIdIso` and
  `PaperLib.CategoryTheory.DG.mapDGCohomologyCategoryCompIso`: canonical natural isomorphisms
  witnessing pseudofunctoriality `H*(Id_C) ≅ 𝟭 H*(C)` and `H*(F ≫ G) ≅ H*(F) ⋙ H*(G)`.
* `PaperLib.CategoryTheory.DG.DGShiftClosure.dgCohomologyEquiv`,
  `PaperLib.CategoryTheory.DG.DGShiftClosure.dgCohomologyIsoOfEq`, and
  `PaperLib.CategoryTheory.DG.DGShiftClosure.dgHomotopyHomEquivCohomology`: shifted cohomology
  linear equivalences `H^n(C[ℤ])(X[r], Y[s]) ≃ₗ[R] H^{n + s - r}(C)(X, Y)` and the
  degree-zero homotopy recovery `H⁰(C[ℤ])(X[0], Y[n]) ≃ₗ[R] H^n(C)(X, Y)`.

## Main results

* `PaperLib.CategoryTheory.DG.dgMap_mem_dgCyclesDeg`,
  `PaperLib.CategoryTheory.DG.dgMap_mem_dgBoundariesDeg`,
  `PaperLib.CategoryTheory.DG.homologyMap_dgCohomologyId`,
  `PaperLib.CategoryTheory.DG.homologyMap_dgCohomologyComp`,
  `PaperLib.CategoryTheory.DG.mapDGCohomologyHomLinearMap_lof`,
  `PaperLib.CategoryTheory.DG.mapDGCohomologyHomLinearMap_dgTotalCohomologyComp`,
  `PaperLib.CategoryTheory.DG.mapDGCohomologyCategory_map_homLof`, and
  `PaperLib.CategoryTheory.DG.mapDGCohomologyCategory_map_homLof_dgCohomologyClass`:
  cocycle/coboundary preservation and identity/composition compatibility of `H*(F)`.
* `PaperLib.CategoryTheory.DG.instAdditiveMapDGCohomologyCategory`,
  `PaperLib.CategoryTheory.DG.instLinearMapDGCohomologyCategory`,
  `PaperLib.CategoryTheory.DG.instIsGradedLinearMapDGCohomologyCategory`,
  `PaperLib.CategoryTheory.DG.dgHomotopyToCohomology_comp_mapDGCohomologyCategory`,
  `PaperLib.CategoryTheory.DG.mapDGCohomologyHomLinearMap_id`, and
  `PaperLib.CategoryTheory.DG.mapDGCohomologyHomLinearMap_comp`:
  graded linearity, natural compatibility with `dgHomotopyToCohomology`, and direct-sum
  functoriality laws.
* `PaperLib.CategoryTheory.DG.faithful_mapDGCohomologyCategory_iff`,
  `PaperLib.CategoryTheory.DG.full_mapDGCohomologyCategory_iff`,
  `PaperLib.CategoryTheory.DG.isQuasiFullyFaithful_iff_full_and_faithful_mapDGCohomologyCategory`,
  `PaperLib.CategoryTheory.DG.isQuasiEquivalence_iff_mapDGCohomologyCategory`,
  `PaperLib.CategoryTheory.DG.IsQuasiEquivalence.isEquivalence_mapDGCohomologyCategory`,
  `PaperLib.CategoryTheory.DG.IsQuasiFullyFaithful.isIso_mapDGHomotopyCategory_map_iff`, and
  `PaperLib.CategoryTheory.DG.IsQuasiFullyFaithful.nonempty_iso_mapDGHomotopyCategory_iff`:
  cohomological detection of quasi-full-faithfulness and quasi-equivalences, and `H⁰`
  isomorphism reflection.
* `PaperLib.CategoryTheory.DG.DGShiftClosure.dgHomEquiv_mem_dgCyclesDeg_iff`,
  `PaperLib.CategoryTheory.DG.DGShiftClosure.dgHomEquiv_mem_dgBoundariesDeg_iff`,
  `PaperLib.CategoryTheory.DG.DGShiftClosure.dgCohomologyEquiv_dgCohomologyClass`, and
  `PaperLib.CategoryTheory.DG.DGShiftClosure.dgHomotopyHomEquivCohomology_homOf`: shift-closure
  cocycle/coboundary and cohomology-class identifications.
* `PaperLib.CategoryTheory.DG.exists_isEquivalence_mapDGHomotopyCategory_not_isQuasiFullyFaithful`:
  sharpness separation showing an equivalence on `H⁰` need not be quasi-fully faithful.

## References

* B. Keller, *On differential graded categories*, International Congress of Mathematicians,
  Vol. II, Eur. Math. Soc., Zürich (2006), pp. 151–190, Sections 2.2–2.3.
* [M. Kashiwara and P. Schapira, *Categories and Sheaves*][Kashiwara2006] (2006), Springer Berlin
  Heidelberg, Chapters 1, 10–13, doi:10.1007/3-540-27950-4.
* [E. Riehl, *Category theory in context*][riehl2017] (2017), Dover Publications, Chapter 1,
  ISBN 048680903X.
* C. A. Weibel, *An Introduction to Homological Algebra* (1994), Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, Chapters 1, 10, ISBN 0-521-43500-5,
  doi:10.1017/CBO9781139644136, MR1269324.

## Tags

differential graded category, differential graded functor, cohomology category, quasi-equivalence,
shift closure
-/

public section

open CategoryTheory CategoryTheory.EnrichedFunctor HomologicalComplex TauCeti
open scoped DirectSum BigOperators

universe v u u₁ u₂ u₃

namespace PaperLib.CategoryTheory.DG

noncomputable section

/-! ### Total Graded Cohomology Functor and Quasi-Equivalence Detection -/

section Functoriality

variable {R : Type v} [CommRing R] {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [DGCategory R C] [DGCategory R D] [DGCategory R E]
  (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
  (G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) D E)

/-- Every DG functor preserves degree-`n` cocycles. -/
theorem dgMap_mem_dgCyclesDeg {X Y : C} {n : ℤ} {f : DGHom R n X Y}
    (hf : f ∈ dgCyclesDeg R n X Y) :
    F.dgMap n f ∈ dgCyclesDeg R n (F.obj X) (F.obj Y) := by
  rw [EnrichedFunctor.dgMap_apply]
  exact map_mem_dgCyclesDeg R (F.map X Y) hf

/-- Every DG functor preserves degree-`n` coboundaries. -/
theorem dgMap_mem_dgBoundariesDeg {X Y : C} {n : ℤ} {f : DGHom R n X Y}
    (hf : f ∈ dgBoundariesDeg R n X Y) :
    F.dgMap n f ∈ dgBoundariesDeg R n (F.obj X) (F.obj Y) := by
  obtain ⟨h, rfl⟩ := (mem_dgBoundariesDeg R).mp hf
  exact (mem_dgBoundariesDeg R).mpr ⟨F.dgMap (n - 1) h, (F.dgMap_d (n - 1) n h).symm⟩

/-- Induced degree-`0` homology map preserves the identity cohomology class `dgCohomologyId`. -/
@[simp]
theorem homologyMap_dgCohomologyId (X : C) :
    (homologyMap (F.map X X) 0).hom (dgCohomologyId R X) = dgCohomologyId R (F.obj X) := by
  rw [dgCohomologyId_def, dgCohomologyId_def, homologyMap_dgCohomologyClass,
    dgCohomologyClass_def, dgCohomologyClass_def]
  exact congrArg (dgCohomologyClassLinearMap R 0 (F.obj X) (F.obj X))
    (Subtype.ext ((F.dgMap_apply (dgId R X)).symm.trans (F.dgMap_dgId X)))

/-- Compatibility of `homologyMap` with bilinear graded cohomology composition. -/
theorem homologyMap_dgCohomologyComp {X Y Z : C} {p q n : ℤ} (h : p + q = n)
    (u : DGCohomology R p X Y) (v : DGCohomology R q Y Z) :
    (homologyMap (F.map X Z) n).hom (dgCohomologyComp R p q n h u v) =
      dgCohomologyComp R p q n h ((homologyMap (F.map X Y) p).hom u)
        ((homologyMap (F.map Y Z) q).hom v) := by
  obtain ⟨f, hf, rfl⟩ := exists_dgCohomologyClass_eq R u
  obtain ⟨g, hg, rfl⟩ := exists_dgCohomologyClass_eq R v
  rw [dgCohomologyComp_dgCohomologyClass, homologyMap_dgCohomologyClass,
    homologyMap_dgCohomologyClass, homologyMap_dgCohomologyClass,
    dgCohomologyComp_dgCohomologyClass, dgCohomologyClass_def, dgCohomologyClass_def]
  refine congrArg (dgCohomologyClassLinearMap R n (F.obj X) (F.obj Z)) (Subtype.ext ?_)
  change ((F.map X Z).f n).hom (dgComp R f g h) =
    dgComp R (((F.map X Y).f p).hom f) (((F.map Y Z).f q).hom g) h
  simp only [← F.dgMap_apply, F.dgMap_dgComp]

/-- Morphism-level linear map of `mapDGCohomologyCategory F` on
`⨁ n : ℤ, DGCohomology R n X Y`. -/
@[expose]
def mapDGCohomologyHomLinearMap (X Y : C) :
    (⨁ n : ℤ, DGCohomology R n X Y) →ₗ[R]
      (⨁ n : ℤ, DGCohomology R n (F.obj X) (F.obj Y)) :=
  DirectSum.lmap (R := R) (ι := ℤ) (M := fun n ↦ DGCohomology R n X Y)
    (N := fun n ↦ DGCohomology R n (F.obj X) (F.obj Y)) fun n ↦ (homologyMap (F.map X Y) n).hom

/-- Action of `mapDGCohomologyHomLinearMap F X Y` on homogeneous summands `DirectSum.lof`. -/
@[simp]
theorem mapDGCohomologyHomLinearMap_lof (X Y : C) (n : ℤ) (u : DGCohomology R n X Y) :
    mapDGCohomologyHomLinearMap F X Y
        (DirectSum.lof R ℤ (fun k ↦ DGCohomology R k X Y) n u) =
      DirectSum.lof R ℤ (fun k ↦ DGCohomology R k (F.obj X) (F.obj Y)) n
        ((homologyMap (F.map X Y) n).hom u) :=
  DirectSum.lmap_lof (R := R) (ι := ℤ) (M := fun k ↦ DGCohomology R k X Y)
    (N := fun k ↦ DGCohomology R k (F.obj X) (F.obj Y))
    (fun k ↦ (homologyMap (F.map X Y) k).hom) n u

/-- Compatibility of `mapDGCohomologyHomLinearMap` with total graded cohomology composition. -/
theorem mapDGCohomologyHomLinearMap_dgTotalCohomologyComp (X₀ Y₀ Z₀ : C)
    (a : ⨁ p : ℤ, DGCohomology R p X₀ Y₀) (b : ⨁ q : ℤ, DGCohomology R q Y₀ Z₀) :
    mapDGCohomologyHomLinearMap F X₀ Z₀ (dgTotalCohomologyComp R X₀ Y₀ Z₀ a b) =
      dgTotalCohomologyComp R (F.obj X₀) (F.obj Y₀) (F.obj Z₀)
        (mapDGCohomologyHomLinearMap F X₀ Y₀ a)
        (mapDGCohomologyHomLinearMap F Y₀ Z₀ b) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | of p u =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | of q v =>
      simp only [← DirectSum.lof_eq_of R]
      rw [dgTotalCohomologyComp_lof_self, mapDGCohomologyHomLinearMap_lof,
        mapDGCohomologyHomLinearMap_lof, mapDGCohomologyHomLinearMap_lof,
        dgTotalCohomologyComp_lof_self, homologyMap_dgCohomologyComp F rfl]

/-- Total graded cohomology functor `H*(F) : H*(C) ⥤ H*(D)` induced by a DG functor `F`. -/
@[expose]
def mapDGCohomologyCategory : DGCohomologyCategory R C ⥤ DGCohomologyCategory R D where
  obj X := DGCohomologyCategory.of R (F.obj (DGCohomologyCategory.underlying R X))
  map {X Y} φ := mapDGCohomologyHomLinearMap F
    (DGCohomologyCategory.underlying R X) (DGCohomologyCategory.underlying R Y) φ
  map_id X := by
    let X₀ := DGCohomologyCategory.underlying R X
    rw [DGCohomologyCategory.id_def, mapDGCohomologyHomLinearMap_lof,
      homologyMap_dgCohomologyId]
    exact DGCohomologyCategory.homLof_dgCohomologyId R (F.obj X₀)
  map_comp {X Y Z} f g :=
    mapDGCohomologyHomLinearMap_dgTotalCohomologyComp F
      (DGCohomologyCategory.underlying R X) (DGCohomologyCategory.underlying R Y)
      (DGCohomologyCategory.underlying R Z) f g

/-- Object action of `mapDGCohomologyCategory F` on `DGCohomologyCategory.of R X`. -/
@[simp]
theorem mapDGCohomologyCategory_obj_of (X : C) :
    (mapDGCohomologyCategory F).obj (DGCohomologyCategory.of R X) =
      DGCohomologyCategory.of R (F.obj X) :=
  rfl

/-- Morphism action of `mapDGCohomologyCategory F` is `mapDGCohomologyHomLinearMap F`. -/
theorem mapDGCohomologyCategory_map {X Y : DGCohomologyCategory R C} (φ : X ⟶ Y) :
    (mapDGCohomologyCategory F).map φ = mapDGCohomologyHomLinearMap F
      (DGCohomologyCategory.underlying R X) (DGCohomologyCategory.underlying R Y) φ :=
  rfl

/-- Action of `mapDGCohomologyCategory F` on homogeneous cohomology inclusions `homLof`. -/
@[simp]
theorem mapDGCohomologyCategory_map_homLof {X Y : C} (n : ℤ) (u : DGCohomology R n X Y) :
    (mapDGCohomologyCategory F).map (DGCohomologyCategory.homLof R X Y n u) =
      DGCohomologyCategory.homLof R (F.obj X) (F.obj Y) n ((homologyMap (F.map X Y) n).hom u) :=
  mapDGCohomologyHomLinearMap_lof F X Y n u

/-- Action of `mapDGCohomologyCategory F` on the `homLof` image of `dgCohomologyClass`. -/
theorem mapDGCohomologyCategory_map_homLof_dgCohomologyClass {X Y : C} (n : ℤ)
    (f : DGHom R n X Y) (hf : f ∈ dgCyclesDeg R n X Y) :
    (mapDGCohomologyCategory F).map
        (DGCohomologyCategory.homLof R X Y n (dgCohomologyClass R n f hf)) =
      DGCohomologyCategory.homLof R (F.obj X) (F.obj Y) n
        (dgCohomologyClass R n (F.dgMap n f) (dgMap_mem_dgCyclesDeg F hf)) := by
  rw [mapDGCohomologyCategory_map_homLof, homologyMap_dgCohomologyClass,
    dgCohomologyClass_def, dgCohomologyClass_def]
  exact congrArg (DGCohomologyCategory.homLof R (F.obj X) (F.obj Y) n)
    (congrArg (dgCohomologyClassLinearMap R n (F.obj X) (F.obj Y))
      (Subtype.ext (F.dgMap_apply f).symm))

/-- `mapDGCohomologyCategory F` is additive. -/
instance instAdditiveMapDGCohomologyCategory : (mapDGCohomologyCategory F).Additive where
  map_add {X Y} f g := map_add (mapDGCohomologyHomLinearMap F
    (DGCohomologyCategory.underlying R X) (DGCohomologyCategory.underlying R Y)) f g

/-- `mapDGCohomologyCategory F` is `R`-linear. -/
instance instLinearMapDGCohomologyCategory : (mapDGCohomologyCategory F).Linear R where
  map_smul {X Y} f r := map_smul (mapDGCohomologyHomLinearMap F
    (DGCohomologyCategory.underlying R X) (DGCohomologyCategory.underlying R Y)) r f

/-- `mapDGCohomologyCategory F` is an internally `ℤ`-graded `R`-linear functor. -/
instance instIsGradedLinearMapDGCohomologyCategory :
    PaperLib.CategoryTheory.Functor.IsGradedLinear (mapDGCohomologyCategory F) R ℤ where
  map_mem := by
    rintro X Y n _ ⟨u, rfl⟩
    let X₀ := DGCohomologyCategory.underlying R X
    let Y₀ := DGCohomologyCategory.underlying R Y
    change (mapDGCohomologyCategory F).map (DGCohomologyCategory.homLof R X₀ Y₀ n u) ∈ _
    rw [mapDGCohomologyCategory_map_homLof]
    exact DGCohomologyCategory.homLof_mem_homPiece R (F.obj X₀) (F.obj Y₀) n _

/-- Commutativity `dgHomotopyToCohomology ⋙ H*(F) = H⁰(F) ⋙ dgHomotopyToCohomology`. -/
theorem dgHomotopyToCohomology_comp_mapDGCohomologyCategory :
    dgHomotopyToCohomology (C := C) R ⋙ mapDGCohomologyCategory F =
      F.mapDGHomotopyCategory ⋙ dgHomotopyToCohomology (C := D) R := by
  refine _root_.CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y φ ↦ ?_
  refine Eq.trans ?_ (Category.id_comp _).symm
  refine Eq.trans ?_ (Category.comp_id _).symm
  exact mapDGCohomologyHomLinearMap_lof F
    (DGHomotopyCategory.underlying R X) (DGHomotopyCategory.underlying R Y) 0 φ

/-- `mapDGCohomologyHomLinearMap` of the identity DG functor is `LinearMap.id`. -/
@[simp]
theorem mapDGCohomologyHomLinearMap_id (X Y : C) :
    mapDGCohomologyHomLinearMap
        (EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ) C) X Y =
      LinearMap.id :=
  DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun u ↦ by
    change mapDGCohomologyHomLinearMap
        (EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ) C) X Y
        (DirectSum.lof R ℤ (fun k ↦ DGCohomology R k X Y) n u) =
      DirectSum.lof R ℤ (fun k ↦ DGCohomology R k X Y) n u
    rw [mapDGCohomologyHomLinearMap_lof]
    exact congrArg (DirectSum.lof R ℤ (fun k ↦ DGCohomology R k X Y) n)
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (homologyMap_id (dgHomComplex R X Y) n)) u)

/-- Natural isomorphism `H*(Id_C) ≅ 𝟭 H*(C)`. -/
def mapDGCohomologyCategoryIdIso :
    mapDGCohomologyCategory
        (EnrichedFunctor.id (CochainComplex (ModuleCat.{v} R) ℤ) C) ≅
      𝟭 (DGCohomologyCategory R C) :=
  NatIso.ofComponents (fun X ↦ eqToIso (DGCohomologyCategory.of_underlying R X)) fun {X Y} φ ↦ by
    rcases X with ⟨X₀⟩
    rcases Y with ⟨Y₀⟩
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact LinearMap.congr_fun (mapDGCohomologyHomLinearMap_id (R := R) X₀ Y₀) φ

/-- Forward component of `mapDGCohomologyCategoryIdIso` at `DGCohomologyCategory.of R X`. -/
@[simp]
theorem mapDGCohomologyCategoryIdIso_hom_app (X : C) :
    (mapDGCohomologyCategoryIdIso (R := R) (C := C)).hom.app (DGCohomologyCategory.of R X) =
      𝟙 (DGCohomologyCategory.of R X) := by
  rfl

/-- Inverse component of `mapDGCohomologyCategoryIdIso` at `DGCohomologyCategory.of R X`. -/
@[simp]
theorem mapDGCohomologyCategoryIdIso_inv_app (X : C) :
    (mapDGCohomologyCategoryIdIso (R := R) (C := C)).inv.app (DGCohomologyCategory.of R X) =
      𝟙 (DGCohomologyCategory.of R X) := by
  rfl

/-- `mapDGCohomologyHomLinearMap` respects composition of DG functors. -/
@[simp]
theorem mapDGCohomologyHomLinearMap_comp (X Y : C) :
    mapDGCohomologyHomLinearMap (F.comp (CochainComplex (ModuleCat.{v} R) ℤ) G) X Y =
      (mapDGCohomologyHomLinearMap G (F.obj X) (F.obj Y)).comp
        (mapDGCohomologyHomLinearMap F X Y) :=
  DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun u ↦ by
    change mapDGCohomologyHomLinearMap (F.comp (CochainComplex (ModuleCat.{v} R) ℤ) G) X Y
        (DirectSum.lof R ℤ (fun k ↦ DGCohomology R k X Y) n u) =
      mapDGCohomologyHomLinearMap G (F.obj X) (F.obj Y)
        (mapDGCohomologyHomLinearMap F X Y
          (DirectSum.lof R ℤ (fun k ↦ DGCohomology R k X Y) n u))
    rw [mapDGCohomologyHomLinearMap_lof, mapDGCohomologyHomLinearMap_lof,
      mapDGCohomologyHomLinearMap_lof]
    exact congrArg (DirectSum.lof R ℤ
        (fun k ↦ DGCohomology R k (G.obj (F.obj X)) (G.obj (F.obj Y))) n)
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (homologyMap_comp (F.map X Y) (G.map (F.obj X) (F.obj Y)) n)) u)

/-- Natural isomorphism `H*(F ≫ G) ≅ H*(F) ⋙ H*(G)`. -/
def mapDGCohomologyCategoryCompIso :
    mapDGCohomologyCategory (F.comp (CochainComplex (ModuleCat.{v} R) ℤ) G) ≅
      mapDGCohomologyCategory F ⋙ mapDGCohomologyCategory G :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {X Y} φ ↦ by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    let X₀ := DGCohomologyCategory.underlying R X
    let Y₀ := DGCohomologyCategory.underlying R Y
    exact LinearMap.congr_fun (mapDGCohomologyHomLinearMap_comp F G X₀ Y₀) φ

/-- Forward component of `mapDGCohomologyCategoryCompIso F G`. -/
@[simp]
theorem mapDGCohomologyCategoryCompIso_hom_app (X : DGCohomologyCategory R C) :
    (mapDGCohomologyCategoryCompIso F G).hom.app X = 𝟙 _ := by
  rfl

/-- Inverse component of `mapDGCohomologyCategoryCompIso F G`. -/
@[simp]
theorem mapDGCohomologyCategoryCompIso_inv_app (X : DGCohomologyCategory R C) :
    (mapDGCohomologyCategoryCompIso F G).inv.app X = 𝟙 _ := by
  rfl

/-- `mapDGCohomologyCategory F` is faithful iff every induced homology map is injective. -/
theorem faithful_mapDGCohomologyCategory_iff :
    (mapDGCohomologyCategory F).Faithful ↔
      ∀ (X Y : C) (n : ℤ), Function.Injective (homologyMap (F.map X Y) n).hom := by
  refine ⟨fun hF X Y n u v huv ↦ ?_,
    fun hinj ↦ ⟨fun {X Y} _ _ h ↦ (DirectSum.lmap_injective _).mpr
      (fun n ↦ hinj (DGCohomologyCategory.underlying R X)
        (DGCohomologyCategory.underlying R Y) n) h⟩⟩
  have hhom : DGCohomologyCategory.homLof R X Y n u = DGCohomologyCategory.homLof R X Y n v := by
    apply hF.map_injective
    rw [mapDGCohomologyCategory_map_homLof, mapDGCohomologyCategory_map_homLof, huv]
  exact DirectSum.of_injective n hhom

/-- `mapDGCohomologyCategory F` is full iff every induced homology map is surjective. -/
theorem full_mapDGCohomologyCategory_iff :
    (mapDGCohomologyCategory F).Full ↔
      ∀ (X Y : C) (n : ℤ), Function.Surjective (homologyMap (F.map X Y) n).hom := by
  refine ⟨fun hF X Y n w ↦ ?_, fun hsurj ↦ ⟨fun {X Y} w ↦ ?_⟩⟩
  · obtain ⟨φ, hφ⟩ := hF.map_surjective (DGCohomologyCategory.homLof R (F.obj X) (F.obj Y) n w)
    let ψ : ⨁ k : ℤ, DGCohomology R k X Y := φ
    refine ⟨ψ n, ?_⟩
    have hn : mapDGCohomologyHomLinearMap F X Y ψ n =
        (DirectSum.lof R ℤ (fun k ↦ DGCohomology R k (F.obj X) (F.obj Y)) n w) n :=
      congrArg (fun z : ⨁ k : ℤ, DGCohomology R k (F.obj X) (F.obj Y) ↦ z n) hφ
    rwa [mapDGCohomologyHomLinearMap, DirectSum.lmap_apply, DirectSum.lof_eq_of,
      DirectSum.of_eq_same] at hn
  · let X₀ := DGCohomologyCategory.underlying R X
    let Y₀ := DGCohomologyCategory.underlying R Y
    have hsurj_all : ∀ z : ⨁ n : ℤ, DGCohomology R n (F.obj X₀) (F.obj Y₀),
        ∃ φ : ⨁ n : ℤ, DGCohomology R n X₀ Y₀, mapDGCohomologyHomLinearMap F X₀ Y₀ φ = z :=
      fun z ↦ by
        induction z using DirectSum.induction_on with
        | zero => exact ⟨0, map_zero _⟩
        | add a b ha hb =>
          obtain ⟨φa, rfl⟩ := ha
          obtain ⟨φb, rfl⟩ := hb
          exact ⟨φa + φb, map_add _ _ _⟩
        | of n y =>
          obtain ⟨x, rfl⟩ := hsurj X₀ Y₀ n y
          exact ⟨DirectSum.lof R ℤ (fun k ↦ DGCohomology R k X₀ Y₀) n x, by
            rw [mapDGCohomologyHomLinearMap_lof, DirectSum.lof_eq_of]⟩
    exact hsurj_all w

/-- `F` is quasi-fully faithful iff `mapDGCohomologyCategory F` is full and faithful. -/
theorem isQuasiFullyFaithful_iff_full_and_faithful_mapDGCohomologyCategory :
    F.IsQuasiFullyFaithful ↔
      (mapDGCohomologyCategory F).Full ∧ (mapDGCohomologyCategory F).Faithful := by
  rw [isQuasiFullyFaithful_iff_isIso_homologyMap, full_mapDGCohomologyCategory_iff,
    faithful_mapDGCohomologyCategory_iff]
  exact ⟨fun h ↦ ⟨fun X Y n ↦ have := h X Y n;
      (ConcreteCategory.bijective_of_isIso (homologyMap (F.map X Y) n)).2,
    fun X Y n ↦ have := h X Y n;
      (ConcreteCategory.bijective_of_isIso (homologyMap (F.map X Y) n)).1⟩,
    fun ⟨hsurj, hinj⟩ X Y n ↦
      (ConcreteCategory.isIso_iff_bijective (homologyMap (F.map X Y) n)).mpr
        ⟨hinj X Y n, hsurj X Y n⟩⟩

/-- A quasi-fully faithful DG functor induces a full functor on `DGCohomologyCategory`. -/
theorem IsQuasiFullyFaithful.full_mapDGCohomologyCategory (hF : F.IsQuasiFullyFaithful) :
    (mapDGCohomologyCategory F).Full :=
  (isQuasiFullyFaithful_iff_full_and_faithful_mapDGCohomologyCategory F).mp hF |>.1

/-- A quasi-fully faithful DG functor induces a faithful functor on `DGCohomologyCategory`. -/
theorem IsQuasiFullyFaithful.faithful_mapDGCohomologyCategory (hF : F.IsQuasiFullyFaithful) :
    (mapDGCohomologyCategory F).Faithful :=
  (isQuasiFullyFaithful_iff_full_and_faithful_mapDGCohomologyCategory F).mp hF |>.2

/-- **Sharp detection of quasi-equivalences by `H*(F)`**: a differential graded functor `F` is a
quasi-equivalence if and only if `mapDGCohomologyCategory F` is fully faithful and every object
`Y : D` admits an object `X : C` together with a homogeneous degree-`0` isomorphism
`F(X) ≅ Y` in `DGCohomologyCategory R D`. -/
theorem isQuasiEquivalence_iff_mapDGCohomologyCategory :
    F.IsQuasiEquivalence ↔
      ((mapDGCohomologyCategory F).Full ∧ (mapDGCohomologyCategory F).Faithful) ∧
        ∀ Y : D, ∃ (X : C)
          (e : DGCohomologyCategory.of R (F.obj X) ≅ DGCohomologyCategory.of R Y),
          e.hom ∈ PaperLib.CategoryTheory.GradedLinear.homPiece R ℤ
            (DGCohomologyCategory.of R (F.obj X)) (DGCohomologyCategory.of R Y) 0 := by
  have hdef : F.IsQuasiEquivalence ↔ F.IsQuasiFullyFaithful ∧
      ∀ Y : D, ∃ X : C,
        Nonempty (DGHomotopyCategory.of R (F.obj X) ≅ DGHomotopyCategory.of R Y) := by
    rw [isQuasiEquivalence_iff_isQuasiFullyFaithful_and_essSurj]
    refine and_congr_right fun _ ↦ ⟨fun h Y ↦ ?_, fun h ↦ ⟨fun Y ↦ ?_⟩⟩
    · obtain ⟨X, ⟨e⟩⟩ := h.mem_essImage (DGHomotopyCategory.of R Y)
      exact ⟨DGHomotopyCategory.underlying R X, ⟨e⟩⟩
    · obtain ⟨X, ⟨e⟩⟩ := h (DGHomotopyCategory.underlying R Y)
      exact ⟨DGHomotopyCategory.of R X, ⟨e ≪≫ eqToIso (DGHomotopyCategory.of_underlying R Y)⟩⟩
  rw [hdef]
  refine and_congr (isQuasiFullyFaithful_iff_full_and_faithful_mapDGCohomologyCategory F)
    (forall_congr' fun Y ↦ exists_congr fun X ↦ ?_)
  exact ⟨fun ⟨e⟩ ↦ ⟨(dgHomotopyIsoEquivDegZeroIso R (F.obj X) Y e).1,
      (dgHomotopyIsoEquivDegZeroIso R (F.obj X) Y e).2⟩,
    fun ⟨e, he⟩ ↦ ⟨(dgHomotopyIsoEquivDegZeroIso R (F.obj X) Y).symm ⟨e, he⟩⟩⟩

/-- Every quasi-equivalence induces an equivalence `mapDGCohomologyCategory F`. -/
theorem IsQuasiEquivalence.isEquivalence_mapDGCohomologyCategory (hF : F.IsQuasiEquivalence) :
    (mapDGCohomologyCategory F).IsEquivalence where
  full := IsQuasiFullyFaithful.full_mapDGCohomologyCategory F hF.isQuasiFullyFaithful
  faithful := IsQuasiFullyFaithful.faithful_mapDGCohomologyCategory F hF.isQuasiFullyFaithful
  essSurj := ⟨fun Y ↦ by
    obtain ⟨X, e, _⟩ := (isQuasiEquivalence_iff_mapDGCohomologyCategory F).mp hF |>.2
      (DGCohomologyCategory.underlying R Y)
    exact ⟨DGCohomologyCategory.of R X, ⟨eqToIso (mapDGCohomologyCategory_obj_of F X) ≪≫ e ≪≫
      eqToIso (DGCohomologyCategory.of_underlying R Y)⟩⟩⟩

/-- Quasi-fully faithful DG functors reflect and lift homotopy equivalences in `H⁰`. -/
theorem IsQuasiFullyFaithful.isIso_mapDGHomotopyCategory_map_iff (hF : F.IsQuasiFullyFaithful)
    {X Y : DGHomotopyCategory R C} (φ : X ⟶ Y) :
    IsIso (F.mapDGHomotopyCategory.map φ) ↔ IsIso φ := by
  have := hF.full_mapDGHomotopyCategory
  have := hF.faithful_mapDGHomotopyCategory
  let hff := _root_.CategoryTheory.Functor.FullyFaithful.ofFullyFaithful F.mapDGHomotopyCategory
  exact ⟨fun _ ↦ hff.isIso_of_isIso_map φ, fun _ ↦ inferInstance⟩

/-- Quasi-fully faithful DG functors reflect object isomorphisms in `H⁰`. -/
theorem IsQuasiFullyFaithful.nonempty_iso_mapDGHomotopyCategory_iff (hF : F.IsQuasiFullyFaithful)
    (X Y : C) :
    Nonempty (DGHomotopyCategory.of R (F.obj X) ≅ DGHomotopyCategory.of R (F.obj Y)) ↔
      Nonempty (DGHomotopyCategory.of R X ≅ DGHomotopyCategory.of R Y) := by
  have := hF.full_mapDGHomotopyCategory
  have := hF.faithful_mapDGHomotopyCategory
  let hff := _root_.CategoryTheory.Functor.FullyFaithful.ofFullyFaithful F.mapDGHomotopyCategory
  exact ⟨fun ⟨e⟩ ↦ ⟨hff.preimageIso e⟩, fun ⟨e⟩ ↦ ⟨F.mapDGHomotopyCategory.mapIso e⟩⟩

end Functoriality

/-! ### Shifted Cohomology Identification in the Shift Closure -/

namespace DGShiftClosure

variable (R : Type v) [CommRing R] {C : Type u} [DGCategory R C]

/-- Shifting preserves degree-wise cocycle membership under `dgHomEquiv`. -/
theorem dgHomEquiv_mem_dgCyclesDeg_iff {X Y : TauCeti.DGShiftClosure C} {n : ℤ}
    {f : DGHom R n X Y} :
    TauCeti.DGShiftClosure.dgHomEquiv R X Y n f ∈
        dgCyclesDeg R (n + (Y.shift - X.shift)) X.obj Y.obj ↔
      f ∈ dgCyclesDeg R n X Y := by
  rw [mem_dgCyclesDeg, mem_dgCyclesDeg]
  have hd := TauCeti.DGShiftClosure.dgHomEquiv_dgDifferential R n f
  have hcast := d_castDeg R (X := X.obj) (Y := Y.obj)
    (rfl : n + (Y.shift - X.shift) = n + (Y.shift - X.shift))
    (show n + (Y.shift - X.shift) + 1 = n + 1 + (Y.shift - X.shift) by omega)
    (TauCeti.DGShiftClosure.dgHomEquiv R X Y n f)
  rw [castDeg_self] at hcast
  rw [hcast] at hd
  refine ⟨fun h0 ↦ (TauCeti.DGShiftClosure.dgHomEquiv R X Y (n + 1)).injective ?_, fun h0 ↦ ?_⟩
  · rw [hd, h0, map_zero, smul_zero, map_zero]
  · rw [h0, map_zero] at hd
    have h1 := (smul_eq_zero_iff_eq _).mp hd.symm
    simpa only [castDeg_castDeg, castDeg_self, map_zero] using congrArg
      (castDeg R (show n + 1 + (Y.shift - X.shift) = n + (Y.shift - X.shift) + 1 by omega)) h1

private lemma dgHomEquiv_castDeg {X Y : TauCeti.DGShiftClosure C} {a b : ℤ} (hab : a = b)
    (x : DGHom R a X Y) :
    TauCeti.DGShiftClosure.dgHomEquiv R X Y b (castDeg R hab x) =
      castDeg R (by omega) (TauCeti.DGShiftClosure.dgHomEquiv R X Y a x) := by
  subst hab
  rw [castDeg_self, castDeg_self]

/-- Shifting preserves degree-wise coboundary membership under `dgHomEquiv`. -/
theorem dgHomEquiv_mem_dgBoundariesDeg_iff {X Y : TauCeti.DGShiftClosure C} {n : ℤ}
    {f : DGHom R n X Y} :
    TauCeti.DGShiftClosure.dgHomEquiv R X Y n f ∈
        dgBoundariesDeg R (n + (Y.shift - X.shift)) X.obj Y.obj ↔
      f ∈ dgBoundariesDeg R n X Y := by
  rw [mem_dgBoundariesDeg_iff_castDeg, mem_dgBoundariesDeg_iff_castDeg]
  have hcomm : ∀ h : DGHom R (n - 1) X Y,
      TauCeti.DGShiftClosure.dgHomEquiv R X Y n
          (castDeg R (sub_add_cancel n 1) (dgDifferential R (n - 1) h)) =
        (Y.shift - X.shift).negOnePow •
          castDeg R (sub_add_cancel (n + (Y.shift - X.shift)) 1)
            (dgDifferential R (n + (Y.shift - X.shift) - 1)
              (castDeg R (show n - 1 + (Y.shift - X.shift) = n + (Y.shift - X.shift) - 1 by omega)
                (TauCeti.DGShiftClosure.dgHomEquiv R X Y (n - 1) h))) := fun h ↦ by
    rw [dgHomEquiv_castDeg R (sub_add_cancel n 1),
      TauCeti.DGShiftClosure.dgHomEquiv_dgDifferential, map_zsmul_unit]
    congr 1
    rw [d_castDeg R (show n - 1 + (Y.shift - X.shift) = n + (Y.shift - X.shift) - 1 by omega)
      (show n - 1 + 1 + (Y.shift - X.shift) = n + (Y.shift - X.shift) - 1 + 1 by omega),
      castDeg_castDeg]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨(Y.shift - X.shift).negOnePow •
      (TauCeti.DGShiftClosure.dgHomEquiv R X Y (n - 1)).symm (castDeg R (by omega) u),
    (TauCeti.DGShiftClosure.dgHomEquiv R X Y n).injective <| by
      rw [map_zsmul_unit, map_zsmul_unit, map_zsmul_unit, hcomm, smul_smul, Int.units_mul_self,
        one_smul, LinearEquiv.apply_symm_apply, castDeg_castDeg, castDeg_self, hu]⟩,
    fun ⟨h, hh⟩ ↦ ⟨(Y.shift - X.shift).negOnePow •
      castDeg R (by omega) (TauCeti.DGShiftClosure.dgHomEquiv R X Y (n - 1) h), by
      rw [← hh, hcomm, map_zsmul_unit, map_zsmul_unit]⟩⟩

/-- Shifted cohomology isomorphism `H^n(C[ℤ])(X, Y) ≃ₗ[R] H^{n + Y.shift - X.shift}(C)`. -/
def dgCohomologyEquiv (X Y : TauCeti.DGShiftClosure C) (n : ℤ) :
    DGCohomology R n X Y ≃ₗ[R] DGCohomology R (n + (Y.shift - X.shift)) X.obj Y.obj :=
  let m := n + (Y.shift - X.shift)
  let π₁ := dgCohomologyClassLinearMap R n X Y
  let π₂ := dgCohomologyClassLinearMap R m X.obj Y.obj
  let eZ : dgCyclesDeg R n X Y ≃ₗ[R] dgCyclesDeg R m X.obj Y.obj :=
    { toFun := fun f ↦
        ⟨TauCeti.DGShiftClosure.dgHomEquiv R X Y n f.1,
          (dgHomEquiv_mem_dgCyclesDeg_iff R).mpr f.2⟩
      invFun := fun g ↦
        ⟨(TauCeti.DGShiftClosure.dgHomEquiv R X Y n).symm g.1,
          (dgHomEquiv_mem_dgCyclesDeg_iff R).mp
            (by rw [LinearEquiv.apply_symm_apply]; exact g.2)⟩
      left_inv := fun f ↦ Subtype.ext (LinearEquiv.symm_apply_apply _ f.1)
      right_inv := fun g ↦ Subtype.ext (LinearEquiv.apply_symm_apply _ g.1)
      map_add' := fun a b ↦
        Subtype.ext (map_add (TauCeti.DGShiftClosure.dgHomEquiv R X Y n) a.1 b.1)
      map_smul' := fun r a ↦
        Subtype.ext (map_smul (TauCeti.DGShiftClosure.dgHomEquiv R X Y n) r a.1) }
  have hker :
      (LinearMap.ker π₁).map (eZ : dgCyclesDeg R n X Y →ₗ[R] dgCyclesDeg R m X.obj Y.obj) =
        LinearMap.ker π₂ := by
    ext g
    rw [Submodule.mem_map, LinearMap.mem_ker, ← dgCohomologyClass_def R m g.1 g.2,
      dgCohomologyClass_eq_zero_iff]
    refine ⟨fun ⟨f, hf, hfg⟩ ↦ ?_, fun hg ↦ ⟨eZ.symm g, ?_, eZ.apply_symm_apply g⟩⟩
    · rw [LinearMap.mem_ker, ← dgCohomologyClass_def R n f.1 f.2,
        dgCohomologyClass_eq_zero_iff] at hf
      rw [← hfg]
      exact (dgHomEquiv_mem_dgBoundariesDeg_iff R).mpr hf
    · rw [LinearMap.mem_ker, ← dgCohomologyClass_def R n (eZ.symm g).1 (eZ.symm g).2,
        dgCohomologyClass_eq_zero_iff, ← dgHomEquiv_mem_dgBoundariesDeg_iff R]
      change TauCeti.DGShiftClosure.dgHomEquiv R X Y n
          ((TauCeti.DGShiftClosure.dgHomEquiv R X Y n).symm g.1) ∈ _
      rwa [LinearEquiv.apply_symm_apply]
  ((π₁.quotKerEquivOfSurjective (dgCohomologyClassLinearMap_surjective R n X Y)).symm.trans
    (Submodule.Quotient.equiv (LinearMap.ker π₁) (LinearMap.ker π₂) eZ hker)).trans
    (π₂.quotKerEquivOfSurjective (dgCohomologyClassLinearMap_surjective R m X.obj Y.obj))

/-- `dgCohomologyEquiv` sends the cohomology class of `f` to that of `dgHomEquiv R X Y n f`. -/
@[simp]
theorem dgCohomologyEquiv_dgCohomologyClass {X Y : TauCeti.DGShiftClosure C} (n : ℤ)
    (f : DGHom R n X Y) (hf : f ∈ dgCyclesDeg R n X Y) :
    dgCohomologyEquiv R X Y n (dgCohomologyClass R n f hf) =
      dgCohomologyClass R (n + (Y.shift - X.shift))
        (TauCeti.DGShiftClosure.dgHomEquiv R X Y n f)
        ((dgHomEquiv_mem_dgCyclesDeg_iff R).mpr hf) := by
  simp only [dgCohomologyEquiv, dgCohomologyClass_def, LinearEquiv.trans_apply,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.Quotient.equiv_apply,
    Submodule.mapQ_apply, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

/-- Degree transport preserves cocycles. -/
theorem castDeg_mem_dgCyclesDeg {X Y : C} {p q : ℤ} (hp : p = q) {f : DGHom R p X Y}
    (hf : f ∈ dgCyclesDeg R p X Y) : castDeg R hp f ∈ dgCyclesDeg R q X Y := by
  subst hp
  rw [castDeg_self]
  exact hf

/-- Transport of `DGCohomology R p X Y` along `hp : p = q`. -/
def dgCohomologyIsoOfEq {X Y : C} {p q : ℤ} (hp : p = q) :
    DGCohomology R p X Y ≃ₗ[R] DGCohomology R q X Y :=
  (eqToIso (congrArg (fun k ↦ (dgHomComplex R X Y).homology k) hp)).toLinearEquiv

/-- `dgCohomologyIsoOfEq` acts on cocycle classes via `castDeg R hp`. -/
@[simp]
theorem dgCohomologyIsoOfEq_dgCohomologyClass {X Y : C} {p q : ℤ} (hp : p = q)
    (f : DGHom R p X Y) (hf : f ∈ dgCyclesDeg R p X Y) :
    dgCohomologyIsoOfEq R hp (dgCohomologyClass R p f hf) =
      dgCohomologyClass R q (castDeg R hp f) (castDeg_mem_dgCyclesDeg R hp hf) := by
  subst hp
  simp [dgCohomologyIsoOfEq]

/-- Homotopy morphisms `X[0] ⟶ Y[n]` in `DGShiftClosure C` compute `DGCohomology R n X Y`. -/
def dgHomotopyHomEquivCohomology (X Y : C) (n : ℤ) :
    (DGHomotopyCategory.of R ((TauCeti.DGShiftClosure.ι R).obj X) ⟶
        DGHomotopyCategory.of R ⟨Y, n⟩) ≃ₗ[R]
      DGCohomology R n X Y :=
  (dgCohomologyEquiv R ((TauCeti.DGShiftClosure.ι R).obj X) ⟨Y, n⟩ 0).trans
    (dgCohomologyIsoOfEq R (X := X) (Y := Y)
      (by dsimp only [TauCeti.DGShiftClosure.ι_obj]; omega))

/-- Explicit formula for `dgHomotopyHomEquivCohomology` on `DGHomotopyCategory.homOf`. -/
theorem dgHomotopyHomEquivCohomology_homOf {X Y : C} (n : ℤ)
    (f : DGHom R 0 ((TauCeti.DGShiftClosure.ι R).obj X) ⟨Y, n⟩)
    (hf : f ∈ dgCycles R ((TauCeti.DGShiftClosure.ι R).obj X) ⟨Y, n⟩) :
    dgHomotopyHomEquivCohomology R X Y n (DGHomotopyCategory.homOf R f hf) =
      dgCohomologyClass R n
        (castDeg R (X := X) (Y := Y) (by dsimp only [TauCeti.DGShiftClosure.ι_obj]; omega)
          (TauCeti.DGShiftClosure.dgHomEquiv R ((TauCeti.DGShiftClosure.ι R).obj X) ⟨Y, n⟩ 0 f))
        (castDeg_mem_dgCyclesDeg R (X := X) (Y := Y)
          (by dsimp only [TauCeti.DGShiftClosure.ι_obj]; omega)
          ((dgHomEquiv_mem_dgCyclesDeg_iff R).mpr
            ((mem_dgCyclesDeg R).mpr ((mem_dgCycles R).mp hf)))) := by
  have hf' : f ∈ dgCyclesDeg R 0 ((TauCeti.DGShiftClosure.ι R).obj X) ⟨Y, n⟩ :=
    (mem_dgCyclesDeg R).mpr ((mem_dgCycles R).mp hf)
  have hhom : (DGHomotopyCategory.homOf R f hf :
        DGCohomology R 0 ((TauCeti.DGShiftClosure.ι R).obj X) ⟨Y, n⟩) =
      dgCohomologyClass R 0 f hf' :=
    (DGHomotopyCategory.homOf_def R f hf).trans (dgCohomologyClass_zero_deg R f hf').symm
  refine (congrArg (fun z ↦ dgCohomologyIsoOfEq R (X := X) (Y := Y) _
    (dgCohomologyEquiv R ((TauCeti.DGShiftClosure.ι R).obj X) ⟨Y, n⟩ 0 z)) hhom).trans ?_
  rw [dgCohomologyEquiv_dgCohomologyClass]
  exact dgCohomologyIsoOfEq_dgCohomologyClass R (X := X) (Y := Y) _ _ _

end DGShiftClosure

/-! ### Sharp Separation Between `H⁰` Equivalences and Quasi-Equivalences -/

section DegreeZeroSeparation

private inductive TruncObj (_b : Bool) : Type v
  | mk : TruncObj _b

private def truncSub (R : Type v) [CommRing R] (b : Bool) (n : ℤ) : Submodule R R :=
  if n = 0 ∨ (b = true ∧ n = 1) then ⊤ else ⊥

private lemma coe_truncSub_eq_zero {R : Type v} [CommRing R] {b : Bool} {p : ℤ}
    (hp : ¬(p = 0 ∨ (b = true ∧ p = 1))) (x : truncSub R b p) : (x : R) = 0 := by
  have hx : (x : R) ∈ truncSub R b p := x.2
  simpa [truncSub, hp] using hx

private abbrev truncComplex (R : Type v) [CommRing R] (b : Bool) :
    CochainComplex (ModuleCat.{v} R) ℤ where
  X n := ModuleCat.of R (truncSub R b n)
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := Limits.zero_comp

private def truncComp (R : Type v) [CommRing R] (b : Bool) (p q n : ℤ) :
    (truncComplex R b).X p →ₗ[R] (truncComplex R b).X q →ₗ[R] (truncComplex R b).X n :=
  if hn : n = 0 ∨ (b = true ∧ n = 1) then
    LinearMap.mk₂ R (fun x y ↦ ⟨(x : R) * (y : R), by simp [truncSub, hn]⟩)
      (fun x x' y ↦ Subtype.ext (add_mul (x : R) (x' : R) (y : R)))
      (fun r x y ↦ Subtype.ext (smul_mul_assoc r (x : R) (y : R)))
      (fun x y y' ↦ Subtype.ext (mul_add (x : R) (y : R) (y' : R)))
      (fun r x y ↦ Subtype.ext (mul_smul_comm r (x : R) (y : R)))
  else 0

private lemma val_truncComp {R : Type v} [CommRing R] (b : Bool) (p q n : ℤ)
    (x : truncSub R b p) (y : truncSub R b q) :
    ((truncComp R b p q n x y : truncSub R b n) : R) =
      if n = 0 ∨ (b = true ∧ n = 1) then (x : R) * (y : R) else 0 := by
  dsimp only [truncComp]
  split_ifs <;> rfl

private abbrev truncData (R : Type v) [CommRing R] (b : Bool) :
    DGCategoryData R (TruncObj.{v} b) where
  hom _ _ := truncComplex R b
  comp p q n _ := truncComp R b p q n
  id _ := ⟨1, by simp [truncSub]⟩
  d_comp {_ _ _ p q n} _ f g := by
    have h0a : (((truncComplex R b).d n (n + 1)).hom (truncComp R b p q n f g)) = 0 := rfl
    have h0b : (((truncComplex R b).d p (p + 1)).hom f) = 0 := rfl
    have h0c : (((truncComplex R b).d q (q + 1)).hom g) = 0 := rfl
    rw [h0a, h0b, h0c, LinearMap.map_zero₂, map_zero, smul_zero, add_zero]
  comp_assoc {_ _ _ _ p q r _ _ _} hpq hqr hn f g k := by
    subst hpq hqr hn
    apply Subtype.ext
    rw [val_truncComp, val_truncComp, val_truncComp, val_truncComp]
    by_cases hn01 : p + q + r = 0 ∨ (b = true ∧ p + q + r = 1)
    · simp only [hn01, ↓reduceIte]
      by_cases hp : p = 0 ∨ (b = true ∧ p = 1)
      · by_cases hq : q = 0 ∨ (b = true ∧ q = 1)
        · by_cases hr : r = 0 ∨ (b = true ∧ r = 1)
          · have hpq01 : p + q = 0 ∨ (b = true ∧ p + q = 1) := by
              rcases hp with rfl | ⟨_, rfl⟩ <;> rcases hq with rfl | ⟨_, rfl⟩ <;>
                rcases hr with rfl | ⟨_, rfl⟩ <;> simp_all
            have hqr01 : q + r = 0 ∨ (b = true ∧ q + r = 1) := by
              rcases hp with rfl | ⟨_, rfl⟩ <;> rcases hq with rfl | ⟨_, rfl⟩ <;>
                rcases hr with rfl | ⟨_, rfl⟩ <;> simp_all
            simp only [hpq01, hqr01, ↓reduceIte, mul_assoc]
          · simp [coe_truncSub_eq_zero hr k]
        · simp [coe_truncSub_eq_zero hq g]
      · simp [coe_truncSub_eq_zero hp f]
    · simp [hn01]
  id_comp {_ _ q} g := Subtype.ext <| by
    rw [val_truncComp]
    by_cases hq : q = 0 ∨ (b = true ∧ q = 1)
    · simp [hq]
    · simp [hq, coe_truncSub_eq_zero hq g]
  comp_id {_ _ p} f := Subtype.ext <| by
    rw [val_truncComp]
    by_cases hp : p = 0 ∨ (b = true ∧ p = 1)
    · simp [hp]
    · simp [hp, coe_truncSub_eq_zero hp f]

private instance instDGCategoryTrunc (R : Type v) [CommRing R] (b : Bool) :
    DGCategory R (TruncObj.{v} b) :=
  (truncData R b).toDGCategory

private def augHomMap (R : Type v) [CommRing R] (n : ℤ) :
    (truncComplex R true).X n →ₗ[R] (truncComplex R false).X n :=
  if hn0 : n = 0 then
    { toFun := fun x ↦ ⟨(x : R), by simp [truncSub, hn0]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  else 0

private def augDGFunctor (R : Type v) [CommRing R] :
    EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ)
      (TruncObj.{v} true) (TruncObj.{v} false) :=
  EnrichedFunctor.ofDGMap
    (fun _ ↦ TruncObj.mk) (fun {_ _} n ↦ augHomMap R n)
    (fun {_ _} n _ ↦ map_zero (augHomMap R (n + 1)))
    (fun _ ↦ by
      rw [(truncData R true).dgId_toDGCategory, (truncData R false).dgId_toDGCategory]
      rfl)
    (fun {_ _ _ p q _} f g h ↦ by
      subst h
      rw [(truncData R true).dgComp_toDGCategory, (truncData R false).dgComp_toDGCategory]
      let f' : truncSub R true p := f
      let g' : truncSub R true q := g
      apply Subtype.ext
      by_cases hpq0 : p + q = 0
      · have hval :
            ((augHomMap R (p + q) (truncComp R true p q (p + q) f' g') :
              truncSub R false (p + q)) : R) =
            ((truncComp R true p q (p + q) f' g' : truncSub R true (p + q)) : R) := by
          simp [augHomMap, hpq0]
        rw [hval, val_truncComp, val_truncComp]
        simp only [hpq0, true_or, ↓reduceIte]
        by_cases hp0 : p = 0
        · subst hp0
          have hq0 : q = 0 := by omega
          subst hq0
          rfl
        · have hzero : ¬(p = 0 ∨ (true = true ∧ p = 1)) ∨
              ¬(q = 0 ∨ (true = true ∧ q = 1)) := by omega
          have hlhs : (f' : R) * (g' : R) = 0 := by
            rcases hzero with hp | hq
            · rw [coe_truncSub_eq_zero hp f', zero_mul]
            · rw [coe_truncSub_eq_zero hq g', mul_zero]
          have hrhs : (augHomMap R p f' : R) = 0 := by simp [augHomMap, hp0]
          rw [hlhs, hrhs, zero_mul]
      · have hlhs : (augHomMap R (p + q) (truncComp R true p q (p + q) f' g') : R) = 0 := by
          simp [augHomMap, hpq0]
        rw [hlhs, val_truncComp]
        simp [hpq0])

private lemma augDGFunctor_not_faithful (R : Type v) [CommRing R] [Nontrivial R] :
    ¬ (mapDGCohomologyCategory (augDGFunctor R)).Faithful := by
  rw [faithful_mapDGCohomologyCategory_iff]
  push Not
  refine ⟨TruncObj.mk, TruncObj.mk, 1, fun hinj ↦ ?_⟩
  let η : DGHom R 1 (TruncObj.mk : TruncObj.{v} true) TruncObj.mk :=
    show (truncComplex R true).X 1 from ⟨1, by simp [truncSub]⟩
  have hη_cyc : η ∈ dgCyclesDeg R 1 TruncObj.mk TruncObj.mk := (mem_dgCyclesDeg R).mpr rfl
  have hmap0 : (((augDGFunctor R).map TruncObj.mk TruncObj.mk).f 1).hom η = 0 := rfl
  have hclass_eq : (homologyMap ((augDGFunctor R).map TruncObj.mk TruncObj.mk) 1).hom
      (dgCohomologyClass R 1 η hη_cyc) =
    (homologyMap ((augDGFunctor R).map TruncObj.mk TruncObj.mk) 1).hom 0 := by
    rw [map_zero, homologyMap_dgCohomologyClass, dgCohomologyClass_eq_zero_iff, hmap0]
    exact (dgBoundariesDeg R 1 _ _).zero_mem
  obtain ⟨b, hb⟩ := (mem_dgBoundariesDeg R).mp
    ((dgCohomologyClass_eq_zero_iff R hη_cyc).mp (hinj hclass_eq))
  have hb0 :
      ((dgHomComplex R (TruncObj.mk : TruncObj.{v} true) TruncObj.mk).d (1 - 1) 1).hom b = 0 :=
    rfl
  rw [hb0] at hb
  exact one_ne_zero (congrArg Subtype.val hb.symm : (1 : R) = 0)

private lemma augDGFunctor_bijective_homologyMap_zero (R : Type v) [CommRing R]
    (X Y : TruncObj.{v} true) :
    Function.Bijective (homologyMap ((augDGFunctor R).map X Y) 0).hom := by
  refine ⟨fun u v huv ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨fu, hfu, rfl⟩ := exists_dgCohomologyClass_eq R u
    obtain ⟨fv, hfv, rfl⟩ := exists_dgCohomologyClass_eq R v
    rw [homologyMap_dgCohomologyClass, homologyMap_dgCohomologyClass,
      dgCohomologyClass_eq_iff] at huv
    obtain ⟨b, hb⟩ := (mem_dgBoundariesDeg R).mp huv
    have hb0 :
        ((dgHomComplex R ((augDGFunctor R).obj X) ((augDGFunctor R).obj Y)).d (0 - 1) 0).hom b =
          0 :=
      rfl
    rw [hb0] at hb
    have hsub : (((augDGFunctor R).map X Y).f 0).hom fu =
        (((augDGFunctor R).map X Y).f 0).hom fv := sub_eq_zero.mp hb.symm
    have hfuv : fu = fv := Subtype.ext (congrArg Subtype.val hsub)
    subst hfuv
    rfl
  · obtain ⟨gw, hgw, rfl⟩ := exists_dgCohomologyClass_eq R w
    let gw' : truncSub R false 0 := gw
    let fw : DGHom R 0 X Y := show (truncComplex R true).X 0 from ⟨gw'.1, by simp [truncSub]⟩
    have hfw_c : fw ∈ dgCyclesDeg R 0 X Y := (mem_dgCyclesDeg R).mpr rfl
    refine ⟨dgCohomologyClass R 0 fw hfw_c, ?_⟩
    rw [homologyMap_dgCohomologyClass, dgCohomologyClass_def, dgCohomologyClass_def]
    have hmap_fw : (((augDGFunctor R).map X Y).f 0).hom fw = gw := Subtype.ext rfl
    exact congrArg (dgCohomologyClassLinearMap R 0 _ _) (Subtype.ext hmap_fw)

/-- **Sharp failure of detection by `H⁰` alone**: over every nontrivial commutative ring `R`,
there exist differential graded categories `C` and `D` over `R` and a differential graded functor
`F : C → D` such that `F.mapDGHomotopyCategory : H⁰(C) ⥤ H⁰(D)` is an equivalence of `R`-linear
categories, yet `F` is neither quasi-fully faithful nor a quasi-equivalence, and
`mapDGCohomologyCategory F` is not faithful. -/
theorem exists_isEquivalence_mapDGHomotopyCategory_not_isQuasiFullyFaithful
    (R : Type v) [CommRing R] [Nontrivial R] :
    ∃ (C D : Type v) (_ : DGCategory R C) (_ : DGCategory R D)
      (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D),
      F.mapDGHomotopyCategory.IsEquivalence ∧ ¬ F.IsQuasiFullyFaithful ∧
        ¬ F.IsQuasiEquivalence ∧ ¬ (mapDGCohomologyCategory F).Faithful := by
  -- Step 1: Exhibit the augmentation DG functor `augDGFunctor R` killing degree `1`.
  have hnot_faith := augDGFunctor_not_faithful R
  refine ⟨TruncObj.{v} true, TruncObj.{v} false, instDGCategoryTrunc R true,
    instDGCategoryTrunc R false, augDGFunctor R, ?_,
    fun hqff ↦ hnot_faith (IsQuasiFullyFaithful.faithful_mapDGCohomologyCategory _ hqff),
    fun hqe ↦ hnot_faith
      (IsQuasiFullyFaithful.faithful_mapDGCohomologyCategory _ hqe.isQuasiFullyFaithful),
    hnot_faith⟩
  -- Step 2: Verify `augDGFunctor R` induces an equivalence on degree-zero homotopy categories `H⁰`.
  exact
    { faithful := ⟨fun {X Y} _ _ hfg ↦
        (augDGFunctor_bijective_homologyMap_zero R
          (DGHomotopyCategory.underlying R X) (DGHomotopyCategory.underlying R Y)).1 hfg⟩
      full := ⟨fun {X Y} g ↦
        (augDGFunctor_bijective_homologyMap_zero R
          (DGHomotopyCategory.underlying R X) (DGHomotopyCategory.underlying R Y)).2 g⟩
      essSurj := ⟨fun Y ↦ ⟨DGHomotopyCategory.of R TruncObj.mk,
        ⟨eqToIso (by ext; cases Y.obj; rfl)⟩⟩⟩ }

end DegreeZeroSeparation

end

end PaperLib.CategoryTheory.DG
