/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Spectra.OmegaSpectrum

import PaperLib.AlgebraicTopology.Spectra.MappingFibration
import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits
import TauCeti.CategoryTheory.Adjunction.Mates

/-!
# Stable Homotopy Equivalences of Symmetric Spectra

This module develops Hovey–Shipley–Smith stable homotopy equivalences of symmetric spectra
(`TauCeti.SymmetricSpectrum.IsStableHomotopyEquivalence` and `stableHomotopyEquivalences`):
monoidal isomorphisms for `addBasepoint` and `levelSmash`, the natural mapping-space cotensor
adjunction `Fun(A, Map(Z, E)^un) ≅ Map(Z, E^{A₊})^un`, spectrum-level cylinders `A ∧ Δ[1]₊` and
cylinder lifting over level trivial fibrations, unconditional cofibrant-object invariance of
`Map(q_A, E)^un`, the simplicial mapping-space upgrade to weak homotopy equivalences and
Kan–Quillen weak equivalences, two-out-of-three and closure under isomorphisms and level trivial
fibrations, and the fundamental stabilization theorem with strict separation from level
equivalences.

## Main declarations

* `TauCeti.PointedSSet.addBasepointProdIso`,
  `TauCeti.SymmetricSequence.freeZeroTensorIso`, `TauCeti.SymmetricSpectrum.levelSmashAssocIso`:
  monoidal isomorphisms for `addBasepoint` and associativity of `levelSmash`.
* `TauCeti.SymmetricSpectrum.{mappingSpaceCotensorIso,
  ihom_map_mappingSpacePre_right_comp_mappingSpaceCotensorIso_hom}`: natural isomorphism
  `Fun(A, Map(Z, E)^un) ≅ Map(Z, E^{A₊})^un`.
* `TauCeti.SymmetricSpectrum.{levelSmashStdSimplexZeroIso, cylinderIotaZero, cylinderIotaOne,
  cylinderProj, mappingSpacePreHomotopyOfCylinder,
  exists_cylinder_homotopy_of_levelTrivialFibrations}`: spectrum cylinders, simplicial homotopies on
  mapping spaces, and cylinder lifting over level trivial fibrations.
* `TauCeti.SymmetricSpectrum.{exists_homotopy_inverse, isWeakHomotopyEquivalence, weakEquivalence,
  bijective_mapπ₀}_mappingSpacePre_cofibrantReplacementπ` and `*_map_of_ltf`: unconditional
  cofibrant-object invariance and level-trivial-fibration homotopy inverses on `Map(-, E)^un`.
* `TauCeti.SymmetricSpectrum.{IsStableHomotopyEquivalence, isStableHomotopyEquivalence_iff,
  stableHomotopyEquivalences, stableHomotopyEquivalences_iff}`: stable homotopy equivalences.
* `TauCeti.SymmetricSpectrum.{isStableHomotopyEquivalence_iff_isWeakHomotopyEquivalence,
  weakEquivalence_mappingSpacePre_cofibrantReplacement}`: simplicial mapping-space upgrade.
* `TauCeti.SymmetricSpectrum.{isStableHomotopyEquivalence_iff_of_cofibrant,
  isStableHomotopyEquivalence_iff_whe_of_cofibrant}`: direct testing on projectively cofibrant
  objects.
* `TauCeti.SymmetricSpectrum.{isStableHomotopyEquivalence_of_isIso,
  isStableHomotopyEquivalence_of_levelTrivialFibrations, isStableHomotopyEquivalence_comp,
  isStableHomotopyEquivalence_of_comp_left, isStableHomotopyEquivalence_of_comp_right,
  isMultiplicative_stableHomotopyEquivalences,
  hasTwoOutOfThreeProperty_stableHomotopyEquivalences}`: closure and two-out-of-three properties.
* `TauCeti.SymmetricSpectrum.{isStableHomotopyEquivalence_freeStabilizationMap_addBasepoint,
  isStableHomotopyEquivalence_freeStabilizationMap_unit,
  isStableHomotopyEquivalence_and_not_levelEquivalences_zero_unit}`: fundamental stabilization
  theorem and strict separation from level equivalences.
-/
public section
universe u
open CategoryTheory CategoryTheory.ConcreteCategory MonoidalCategory CartesianMonoidalCategory
  Limits Opposite Simplicial SSet.modelCategoryQuillen
namespace TauCeti
/-! ### Monoidal isomorphisms for adjoining a disjoint basepoint -/
namespace PointedSSet
private lemma sset_hom_ext {X Y : SSet.{u}} {f g : X ⟶ Y} (h : ∀ n x, f.app n x = g.app n x) :
    f = g := by ext n x; exact h n x

private def addBasepointSome (A : SSet.{u}) (n : SimplexCategoryᵒᵖ) (a : A.obj n) :
    (addBasepoint.obj A).right.obj n := some a

private def addBasepointNone (A : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    (addBasepoint.obj A).right.obj n := none

private def ssetProdMk {A B : SSet.{u}} {n : SimplexCategoryᵒᵖ} (a : A.obj n) (b : B.obj n) :
    (A ⊗ B).obj n := (a, b)

private lemma addBasepoint_cases (A : SSet.{u}) (n : SimplexCategoryᵒᵖ)
    (x : (addBasepoint.obj A).right.obj n) :
    x = (addBasepoint.obj A).point n ∨ ∃ a : A.obj n, x = addBasepointSome A n a := by
  rcases (x : Option (A.obj n)) with _ | a
  exacts [.inl (addBasepoint_obj_point A n).symm, .inr ⟨a, rfl⟩]

private def addBasepointProdInvFun (A B : SSet.{u}) (n : SimplexCategoryᵒᵖ)
    (z : ((addBasepoint.obj A).right ⊗ (addBasepoint.obj B).right).obj n) :
    (addBasepoint.obj (A ⊗ B)).right.obj n := match z with
  | (some a, some b) => addBasepointSome (A ⊗ B) n (ssetProdMk a b)
  | _ => addBasepointNone (A ⊗ B) n

private def addBasepointProdInv (A B : SSet.{u}) :
    addBasepoint.obj A ⊗ addBasepoint.obj B ⟶ addBasepoint.obj (A ⊗ B) :=
  smashLift (Z := addBasepoint.obj (A ⊗ B))
    { app n := ↾addBasepointProdInvFun A B n
      naturality _ _ _ := by ext z; rcases z with ⟨_ | a, _ | b⟩ <;> rfl }
    (fun n _ ↦ by rw [addBasepoint_obj_point A n, addBasepoint_obj_point (A ⊗ B) n]; rfl)
    (fun n a ↦ by rw [addBasepoint_obj_point B, addBasepoint_obj_point]; cases a <;> rfl)

private lemma addBasepointProdInv_app_smashMk_some (A B : SSet.{u}) (n : SimplexCategoryᵒᵖ)
    (a : A.obj n) (b : B.obj n) : (addBasepointProdInv A B).right.app n
      (smashMk (addBasepointSome A n a) (addBasepointSome B n b)) =
        addBasepointSome (A ⊗ B) n (ssetProdMk a b) :=
  smashLift_app_smashMk (X := addBasepoint.obj A) (Y := addBasepoint.obj B) _ _ _ _ _

/-- The canonical isomorphism `(A × B)₊ ≅ A₊ ∧ B₊` for strong monoidality of `addBasepoint`. -/
def addBasepointProdIso (A B : SSet.{u}) :
    addBasepoint.obj (A ⊗ B) ≅ addBasepoint.obj A ⊗ addBasepoint.obj B where
  hom := (addBasepointHomEquiv (A ⊗ B) (addBasepoint.obj A ⊗ addBasepoint.obj B)).symm
    { app n := ↾fun z ↦ smashMk (addBasepointSome A n ((fst A B).app n z))
        (addBasepointSome B n ((snd A B).app n z))
      naturality n m θ := ConcreteCategory.hom_ext _ _ fun z ↦ by
        have h1 := congrArg (· z) ((fst A B).naturality θ)
        have h2 := congrArg (· z) ((snd A B).naturality θ)
        simp only [ConcreteCategory.comp_apply, TypeCat.ofHom_apply, map_smashMk,
          show ∀ (X : SSet.{u}) (x : X.obj n), (addBasepoint.obj X).right.map θ
            (addBasepointSome X n x) = addBasepointSome X m (X.map θ x) from
            fun X ↦ addBasepoint_obj_map_some X θ] at h1 h2 ⊢; rw [h1, h2] }
  inv := addBasepointProdInv A B
  hom_inv_id := by
    apply (addBasepointHomEquiv (A ⊗ B) _).injective
    rw [addBasepointHomEquiv_comp, Equiv.apply_symm_apply]; refine sset_hom_ext fun n p ↦ ?_
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, addBasepointHomEquiv_apply_app]
    exact addBasepointProdInv_app_smashMk_some A B n ((fst A B).app n p) ((snd A B).app n p)
  inv_hom_id := tensor_ext fun n a b ↦ by
    rw [comp_right_app_apply]; rcases addBasepoint_cases A n a with rfl | ⟨a, rfl⟩
    · rw [smashMk_point_left, app_point, app_point, app_point]
    · rcases addBasepoint_cases B n b with rfl | ⟨b, rfl⟩
      · rw [smashMk_point_right, app_point, app_point, app_point]
      · rw [addBasepointProdInv_app_smashMk_some]; exact addBasepointHomEquiv_symm_app_some _ n _

/-- `addBasepointProdIso.hom` sends a non-basepoint simplex `some p` to `some p.1 ∧ some p.2`. -/
@[simp] lemma addBasepointProdIso_hom_right_app_some (A B : SSet.{u}) (n : SimplexCategoryᵒᵖ)
    (p : (A ⊗ B).obj n) : (addBasepointProdIso A B).hom.right.app n (some p) =
      smashMk (some p.1) (some p.2) := addBasepointHomEquiv_symm_app_some _ n p

/-- `addBasepointProdIso.inv` sends `some a ∧ some b` back to `some (a, b)`. -/
@[simp] lemma addBasepointProdIso_inv_right_app_smashMk_some (A B : SSet.{u})
    (n : SimplexCategoryᵒᵖ) (a : A.obj n) (b : B.obj n) : (addBasepointProdIso A B).inv.right.app n
      (smashMk (some a) (some b)) = some (a, b) := addBasepointProdInv_app_smashMk_some A B n a b

private lemma addBasepointProdIso_hom_apply (A B : SSet.{u}) (n : SimplexCategoryᵒᵖ)
    (p : (A ⊗ B).obj n) : (addBasepointProdIso A B).hom.right.app n (some p) = smashMk
      (addBasepointSome A n ((fst A B).app n p)) (addBasepointSome B n ((snd A B).app n p)) :=
  addBasepointHomEquiv_symm_app_some _ n p

/-- Naturality of `addBasepointProdIso` in both simplicial sets. -/
@[reassoc] lemma addBasepointProdIso_hom_naturality {A A' B B' : SSet.{u}} (f : A ⟶ A')
    (g : B ⟶ B') : addBasepoint.map (f ⊗ₘ g) ≫ (addBasepointProdIso A' B').hom =
      (addBasepointProdIso A B).hom ≫ (addBasepoint.map f ⊗ₘ addBasepoint.map g) := by
  apply (addBasepointHomEquiv (A ⊗ B) _).injective
  rw [addBasepointHomEquiv_map_comp, addBasepointHomEquiv_comp]; refine sset_hom_ext fun n p ↦ ?_
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, addBasepointHomEquiv_apply_app,
    addBasepointProdIso_hom_apply, tensorHom_app_smashMk]; rfl

/-- Naturality of `addBasepointProdIso` in the right factor. -/
@[reassoc] lemma addBasepointProdIso_hom_naturality_right (A : SSet.{u}) {B B' : SSet.{u}}
    (g : B ⟶ B') : addBasepoint.map (A ◁ g) ≫ (addBasepointProdIso A B').hom =
      (addBasepointProdIso A B).hom ≫ (addBasepoint.obj A ◁ addBasepoint.map g) := by
  have h := addBasepointProdIso_hom_naturality (𝟙 A) g
  rwa [addBasepoint.map_id, id_tensorHom, id_tensorHom] at h

/-- Naturality of `(addBasepointProdIso A B).inv` in the right factor. -/
@[reassoc] lemma addBasepointProdIso_inv_naturality_right (A : SSet.{u}) {B B' : SSet.{u}}
    (g : B ⟶ B') : (addBasepoint.obj A ◁ addBasepoint.map g) ≫ (addBasepointProdIso A B').inv =
      (addBasepointProdIso A B).inv ≫ addBasepoint.map (A ◁ g) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, addBasepointProdIso_hom_naturality_right]

/-- Identifying `(M × Δ[0])₊ ≅ Δ[0]₊ ∧ M₊ ≅ S⁰ ∧ M₊ ≅ M₊` recovers `(fst M Δ[0])₊`. -/
@[reassoc] lemma addBasepointProdIso_hom_braiding_unit_eq_fst (M : SSet.{u}) :
    (addBasepointProdIso M Δ[0]).hom ≫ (β_ (addBasepoint.obj M) (addBasepoint.obj Δ[0])).hom ≫
        (addBasepointObj₀Iso.{u}.hom ▷ addBasepoint.obj M) ≫ (λ_ (addBasepoint.obj M)).hom =
      addBasepoint.map (fst M Δ[0]) := by
  apply (addBasepointHomEquiv (M ⊗ Δ[0]) _).injective
  rw [addBasepointHomEquiv_comp]; refine sset_hom_ext fun n p ↦ ?_
  simp only [Under.comp_right, NatTrans.comp_app, ConcreteCategory.comp_apply,
    addBasepointHomEquiv_apply_app, addBasepointProdIso_hom_apply, braiding_hom_app_smashMk,
    whiskerRight_app_smashMk, show ∀ x, addBasepointObj₀Iso.{u}.hom.right.app n
      (addBasepointSome Δ[0] n x) = tensorUnitSimplex n from addBasepointObj₀Iso_hom_right_app_some
      n, leftUnitor_hom_app_smashMk, addBasepoint_map_right_app_some]; rfl
end PointedSSet
/-! ### Multiplicativity of `SymmetricSequence.free 0` -/
namespace SymmetricSequence
open FiniteBijection
open scoped DayFunctor
private noncomputable def freeZeroTensorHom (K L : PointedSSet.{0}) :
    (free 0).obj (K ⊗ L) ⟶ (free 0).obj K ⊗ (free 0).obj L :=
  ((freeEvaluationAdjunction 0).homEquiv (K ⊗ L) ((free 0).obj K ⊗ (free 0).obj L)).symm
    (freeι 0 K ▷ L ≫ tensorFreeZeroι ((free 0).obj K) L 0)

private lemma freeι_comp_freeZeroTensorHom (K L : PointedSSet.{0}) :
    freeι 0 (K ⊗ L) ≫ (freeZeroTensorHom K L).natTrans.app (mk 0) =
      freeι 0 K ▷ L ≫ tensorFreeZeroι ((free 0).obj K) L 0 :=
  freeι_comp_homEquiv_symm 0 (freeι 0 K ▷ L ≫ tensorFreeZeroι ((free 0).obj K) L 0)

private lemma isIso_freeZeroTensorHom (K L : PointedSSet.{0}) : IsIso (freeZeroTensorHom K L) := by
  have hn : ∀ c : FiniteBijection, IsIso ((freeZeroTensorHom K L).natTrans.app c) := by
    rintro ⟨_ | m⟩
    · have : IsIso (freeι 0 (K ⊗ L) ≫ (freeZeroTensorHom K L).natTrans.app (mk 0)) := by
        rw [freeι_comp_freeZeroTensorHom]; infer_instance
      exact IsIso.of_isIso_comp_left (freeι 0 (K ⊗ L)) _
    · exact isIso_of_isInitial (isInitialFreeObj (K ⊗ L) m.succ_ne_zero)
        (IsInitial.ofIso (IsInitial.isInitialObj (MonoidalCategory.tensorLeft L) _
          (isInitialFreeObj K m.succ_ne_zero)) (β_ L _ ≪≫ asIso (tensorFreeZeroι _ L (m + 1)))) _
  have : IsIso ((DayFunctor.equiv FiniteBijection PointedSSet.{0}).functor.map
      (freeZeroTensorHom K L)) := @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ hn
  exact isIso_of_reflects_iso _ (DayFunctor.equiv FiniteBijection PointedSSet.{0}).functor

/-- Canonical monoidal isomorphism `G₀(K ∧ L) ≅ G₀ K ⊗ G₀ L` for free sequences in level `0`. -/
noncomputable def freeZeroTensorIso (K L : PointedSSet.{0}) :
    (free 0).obj (K ⊗ L) ≅ (free 0).obj K ⊗ (free 0).obj L :=
  have := isIso_freeZeroTensorHom K L; asIso (freeZeroTensorHom K L)

/-- On the level-`0` generator, `freeZeroTensorIso` is the identity-shuffle inclusion. -/
@[reassoc (attr := simp)] lemma freeι_comp_freeZeroTensorIso_hom (K L : PointedSSet.{0}) :
    freeι 0 (K ⊗ L) ≫ (freeZeroTensorIso K L).hom.natTrans.app (mk 0) =
      freeι 0 K ▷ L ≫ tensorFreeZeroι ((free 0).obj K) L 0 := freeι_comp_freeZeroTensorHom K L

/-- Naturality of `freeZeroTensorIso` in both pointed simplicial sets. -/
@[reassoc] lemma freeZeroTensorIso_hom_naturality {K K' L L' : PointedSSet.{0}} (k : K ⟶ K')
    (l : L ⟶ L') : (free 0).map (k ⊗ₘ l) ≫ (freeZeroTensorIso K' L').hom =
      (freeZeroTensorIso K L).hom ≫ ((free 0).map k ⊗ₘ (free 0).map l) := by
  apply ((freeEvaluationAdjunction 0).homEquiv (K ⊗ L) _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, freeEvaluationAdjunction_unit_app]
  change freeι 0 (K ⊗ L) ≫ (((free 0).map (k ⊗ₘ l)).natTrans.app (mk 0) ≫
      (freeZeroTensorIso K' L').hom.natTrans.app (mk 0)) = freeι 0 (K ⊗ L) ≫
    ((freeZeroTensorIso K L).hom.natTrans.app (mk 0) ≫
      ((free 0).map k ⊗ₘ (free 0).map l).natTrans.app (mk 0))
  rw [← Category.assoc, ← freeι_naturality 0 (k ⊗ₘ l), Category.assoc,
    freeι_comp_freeZeroTensorIso_hom, MonoidalCategory.tensorHom_def ((free 0).map k) _,
    DayFunctor.comp_natTrans, NatTrans.comp_app]
  slice_rhs 1 2 => rw [freeι_comp_freeZeroTensorIso_hom]
  slice_rhs 2 3 => rw [← tensorFreeZeroι_naturality_left ((free 0).map k) L 0]
  rw [Category.assoc, ← tensorFreeZeroι_naturality_right ((free 0).obj K') l 0,
    ← comp_whiskerRight_assoc, ← freeι_naturality 0 k, comp_whiskerRight_assoc]
  slice_rhs 2 3 => rw [← whisker_exchange]
  simp only [MonoidalCategory.tensorHom_def, Category.assoc]

/-- Left-unit coherence of `freeZeroTensorIso` with `freeZeroUnitIso`. -/
@[reassoc] lemma freeZeroTensorIso_hom_leftUnitor (L : PointedSSet.{0}) :
    (freeZeroTensorIso (𝟙_ PointedSSet.{0}) L).hom ≫ (freeZeroUnitIso.hom ▷ (free 0).obj L) ≫
      (λ_ ((free 0).obj L)).hom = (free 0).map (λ_ L).hom := by
  apply ((freeEvaluationAdjunction 0).homEquiv (𝟙_ PointedSSet.{0} ⊗ L) _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, freeEvaluationAdjunction_unit_app]
  change freeι 0 (𝟙_ PointedSSet.{0} ⊗ L) ≫
      ((freeZeroTensorIso (𝟙_ PointedSSet.{0}) L).hom.natTrans.app (mk 0) ≫
        (freeZeroUnitIso.hom ▷ (free 0).obj L).natTrans.app (mk 0) ≫
        (λ_ ((free 0).obj L)).hom.natTrans.app (mk 0)) =
    freeι 0 (𝟙_ PointedSSet.{0} ⊗ L) ≫ ((free 0).map (λ_ L).hom).natTrans.app (mk 0)
  rw [← Category.assoc, ← Category.assoc, freeι_comp_freeZeroTensorIso_hom, Category.assoc,
    Category.assoc]
  slice_lhs 2 3 => rw [← tensorFreeZeroι_naturality_left freeZeroUnitIso.hom L 0]
  rw [Category.assoc, ← comp_whiskerRight_assoc, freeι_comp_freeZeroUnitIso_hom,
    tensorFreeZeroι_def, ← freeι_naturality 0 (λ_ L).hom]
  let FL := (free 0).obj L; let U := 𝟙_ SymmetricSequence.{0}
  let ν := DayFunctor.ν FiniteBijection PointedSSet.{0}; let m00 := 𝟙_ FiniteBijection ⊗ mk 0
  have hrho : (U ⊗ FL).functor.map (ρ_ (FiniteBijection.mk 0)).hom ≫
      (λ_ FL).hom.natTrans.app m00 = (λ_ FL).hom.natTrans.app m00 := by
    rw [rightUnitor_hom_mk 0]; exact (congrArg (· ≫ _) ((U ⊗ FL).functor.map_id _)).trans
      (Category.id_comp _)
  have hnu : ν ▷ FL.functor.obj (mk 0) ≫ (DayFunctor.η U FL).app (𝟙_ FiniteBijection, mk 0) ≫
      (λ_ FL).hom.natTrans.app m00 = (λ_ (FL.functor.obj (mk 0))).hom := by
    have h := DayFunctor.ν_whiskerRight_comp_η_app_comp_leftUnitor_hom_natTrans_app FL (mk 0)
    have h1 : (λ_ (FiniteBijection.mk 0)).inv = 𝟙 (FiniteBijection.mk 0) := by ext i; exact i.elim0
    rwa [h1, FL.functor.map_id, Category.comp_id] at h
  have hw : ν ▷ L ≫ U.functor.obj (mk 0) ◁ freeι 0 L =
      𝟙_ PointedSSet.{0} ◁ freeι 0 L ≫ ν ▷ FL.functor.obj (mk 0) := (whisker_exchange _ _).symm
  calc ν ▷ L ≫ (U.functor.obj (mk 0) ◁ freeι 0 L ≫ (DayFunctor.η U FL).app
          (𝟙_ FiniteBijection, mk 0) ≫ (U ⊗ FL).functor.map (ρ_ (FiniteBijection.mk 0)).hom) ≫
        (λ_ FL).hom.natTrans.app m00
      = 𝟙_ PointedSSet.{0} ◁ freeι 0 L ≫ (ν ▷ FL.functor.obj (mk 0) ≫ (DayFunctor.η U FL).app
          (𝟙_ FiniteBijection, mk 0) ≫ (λ_ FL).hom.natTrans.app m00) := by
        simp only [Category.assoc]; rw [hrho, reassoc_of% hw]
    _ = (λ_ L).hom ≫ freeι 0 L := by rw [hnu]; exact leftUnitor_naturality _
end SymmetricSequence
/-! ### Associativity of levelwise smashing on symmetric spectra -/
namespace SymmetricSpectrum
open PointedSSet FiniteBijection
open scoped DayFunctor MonObj
private def tensorLeftAssocIso {C : Type*} [Category C] [MonoidalCategory C] {A : C} [MonObj A]
    (M : Mod C A) (V W : C) :
    (Mod.tensorLeft ((Mod.tensorLeft M).obj V)).obj W ≅ (Mod.tensorLeft M).obj (V ⊗ W) := by
  let MV := (Mod.tensorLeft M).obj V
  let MVW := (Mod.tensorLeft MV).obj W; let M_VW := (Mod.tensorLeft M).obj (V ⊗ W)
  have h1 : MVW.mod.smul = (α_ A (M.X ⊗ V) W).inv ≫ ((α_ A M.X V).inv ≫ γ[A, M.X] ▷ V) ▷ W :=
    (Mod.tensorLeft_smul MV W).trans (congrArg (_ ≫ · ▷ W) (Mod.tensorLeft_smul M V))
  have h2 : M_VW.mod.smul = (α_ A M.X (V ⊗ W)).inv ≫ γ[A, M.X] ▷ (V ⊗ W) := Mod.tensorLeft_smul M _
  refine ⟨Mod.Hom.mk' (M := MVW) (N := M_VW) (α_ M.X V W).hom ?_,
    Mod.Hom.mk' (M := M_VW) (N := MVW) (α_ M.X V W).inv ?_,
    Mod.Hom.ext (α_ M.X V W).hom_inv_id, Mod.Hom.ext (α_ M.X V W).inv_hom_id⟩
  · rw [h1, h2]; simp only [selfLeftAction_actionObj, selfLeftAction_actionHomRight,
      comp_whiskerRight, Category.assoc, associator_naturality_left]
    slice_lhs 1 3 => rw [show (α_ A (M.X ⊗ V) W).inv ≫ (α_ A M.X V).inv ▷ W ≫
      (α_ (A ⊗ M.X) V W).hom = A ◁ (α_ M.X V W).hom ≫ (α_ A M.X (V ⊗ W)).inv by monoidal]
    simp only [Category.assoc]
  · rw [h1, h2]; simp only [selfLeftAction_actionObj, selfLeftAction_actionHomRight,
      comp_whiskerRight, Category.assoc, associator_inv_naturality_left]
    slice_lhs 1 2 => rw [show (α_ A M.X (V ⊗ W)).inv ≫ (α_ (A ⊗ M.X) V W).inv =
      A ◁ (α_ M.X V W).inv ≫ (α_ A (M.X ⊗ V) W).inv ≫ (α_ A M.X V).inv ▷ W by monoidal]
    simp only [Category.assoc]

private lemma assoc_inv_rightUnitor {C : Type*} [Category C] [MonoidalCategory C] (X Y : C) :
    (α_ X (𝟙_ C) Y).inv ≫ (ρ_ X).hom ▷ Y = X ◁ (λ_ Y).hom := by monoidal

private lemma levelSmashUnitIso_hom_hom (Z : SymmetricSpectrum) :
    (levelSmashUnitIso Z).hom.hom = Z.X ◁ SymmetricSequence.freeZeroUnitIso.hom ≫ (ρ_ Z.X).hom := by
  apply DayFunctor.hom_ext; apply NatTrans.ext; funext ⟨n⟩
  apply (cancel_epi (SymmetricSequence.tensorFreeZeroι Z.X (𝟙_ PointedSSet.{0}) n)).1
  exact (tensorFreeZeroι_comp_levelSmashUnitIso_hom Z n).trans
    (SymmetricSequence.tensorFreeZeroι_comp_whiskerLeft_freeZeroUnitIso_hom Z.X n).symm

/-- Canonical associativity isomorphism `(Z ∧ K) ∧ L ≅ Z ∧ (K ∧ L)` for `levelSmash`. -/
noncomputable def levelSmashAssocIso (Z : SymmetricSpectrum) (K L : PointedSSet.{0}) :
    (levelSmash ((levelSmash Z).obj K)).obj L ≅ (levelSmash Z).obj (K ⊗ L) :=
  tensorLeftAssocIso Z ((SymmetricSequence.free 0).obj K) ((SymmetricSequence.free 0).obj L) ≪≫
    (Mod.tensorLeft Z).mapIso (SymmetricSequence.freeZeroTensorIso K L).symm

/-- Underlying symmetric-sequence morphism of `(levelSmashAssocIso Z K L).hom`. -/
@[simp] lemma levelSmashAssocIso_hom_hom (Z : SymmetricSpectrum) (K L : PointedSSet.{0}) :
    (levelSmashAssocIso Z K L).hom.hom = (α_ Z.X ((SymmetricSequence.free 0).obj K)
      ((SymmetricSequence.free 0).obj L)).hom ≫
        Z.X ◁ (SymmetricSequence.freeZeroTensorIso K L).inv := by rfl

/-- Underlying symmetric-sequence morphism of `(levelSmashAssocIso Z K L).inv`. -/
@[simp] lemma levelSmashAssocIso_inv_hom (Z : SymmetricSpectrum) (K L : PointedSSet.{0}) :
    (levelSmashAssocIso Z K L).inv.hom = Z.X ◁ (SymmetricSequence.freeZeroTensorIso K L).hom ≫
      (α_ Z.X ((SymmetricSequence.free 0).obj K) ((SymmetricSequence.free 0).obj L)).inv := by rfl

/-- Naturality of `levelSmashAssocIso` in the spectrum `Z`. -/
@[reassoc] lemma levelSmashAssocIso_hom_naturality_left {X Y : SymmetricSpectrum} (f : X ⟶ Y)
    (K L : PointedSSet.{0}) :
    (levelSmashRight L).map ((levelSmashRight K).map f) ≫ (levelSmashAssocIso Y K L).hom =
      (levelSmashAssocIso X K L).hom ≫ (levelSmashRight (K ⊗ L)).map f := by
  apply Mod.Hom.ext; simp only [Mod.comp_hom', Mod.Hom.mk'_hom, levelSmashAssocIso_hom_hom]
  rw [associator_naturality_left_assoc, Category.assoc, whisker_exchange]

/-- Naturality of `levelSmashAssocIso` in both pointed simplicial sets `K` and `L`. -/
@[reassoc] lemma levelSmashAssocIso_hom_naturality_right (Z : SymmetricSpectrum)
    {K K' L L' : PointedSSet.{0}} (k : K ⟶ K') (l : L ⟶ L') :
    (levelSmashRight L).map ((levelSmash Z).map k) ≫ (levelSmash ((levelSmash Z).obj K')).map l ≫
        (levelSmashAssocIso Z K' L').hom =
      (levelSmashAssocIso Z K L).hom ≫ (levelSmash Z).map (k ⊗ₘ l) := by
  apply Mod.Hom.ext; simp only [Mod.comp_hom', Mod.Hom.mk'_hom, levelSmashAssocIso_hom_hom]
  slice_lhs 2 3 => rw [associator_naturality_right]
  slice_lhs 1 2 => rw [associator_naturality_middle]
  simp only [Category.assoc, ← whiskerLeft_comp]; congr 2
  rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
    ← MonoidalCategory.tensorHom_def, SymmetricSequence.freeZeroTensorIso_hom_naturality]

/-- Naturality of `(levelSmashAssocIso Z K L).inv` in the middle argument `K`. -/
lemma levelSmashAssocIso_inv_naturality_middle (Z : SymmetricSpectrum) {K K' : PointedSSet.{0}}
    (k : K ⟶ K') (L : PointedSSet.{0}) : (levelSmash Z).map (k ▷ L) ≫
      (levelSmashAssocIso Z K' L).inv = (levelSmashAssocIso Z K L).inv ≫
        (levelSmashRight L).map ((levelSmash Z).map k) := by
  have h := levelSmashAssocIso_hom_naturality_right Z k (𝟙 L)
  rw [(levelSmash _).map_id, Category.id_comp, tensorHom_id] at h
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, h]

/-- Left-unit coherence of `levelSmashAssocIso` with `levelSmashUnitIso`. -/
lemma levelSmashAssocIso_inv_comp_map_levelSmashUnitIso (Z : SymmetricSpectrum)
    (L : PointedSSet.{0}) : (levelSmashAssocIso Z (𝟙_ PointedSSet.{0}) L).inv ≫
      (levelSmashRight L).map (levelSmashUnitIso Z).hom = (levelSmash Z).map (λ_ L).hom := by
  apply Mod.Hom.ext
  simp only [Mod.comp_hom', Mod.Hom.mk'_hom, levelSmashAssocIso_inv_hom, levelSmashUnitIso_hom_hom]
  rw [Category.assoc, comp_whiskerRight, ← associator_inv_naturality_middle_assoc,
    assoc_inv_rightUnitor, ← whiskerLeft_comp, ← whiskerLeft_comp,
    SymmetricSequence.freeZeroTensorIso_hom_leftUnitor]

/-! ### Mapping-space cotensor adjunction isomorphism -/

private noncomputable def levelSmashAddBasepointAdjunction (Z : SymmetricSpectrum) :
    PointedSSet.addBasepoint ⋙ levelSmash Z ⊣ mappingSpace Z ⋙ PointedSSet.forgetBasepoint :=
  PointedSSet.addBasepointForgetAdjunction.comp (levelSmashMappingSpaceAdjunction Z)

private noncomputable def levelSmashProdAdjunction (Z : SymmetricSpectrum) (A : SSet.{0}) :
    MonoidalCategory.tensorLeft A ⋙ PointedSSet.addBasepoint ⋙ levelSmash Z ⊣
      (mappingSpace Z ⋙ PointedSSet.forgetBasepoint) ⋙ CategoryTheory.ihom A :=
  (CategoryTheory.ihom.adjunction A).comp (levelSmashAddBasepointAdjunction Z)

private noncomputable def levelSmashDoubleAdjunction (Z : SymmetricSpectrum) (A : SSet.{0}) :
    (PointedSSet.addBasepoint ⋙ levelSmash Z) ⋙ levelSmashRight (addBasepoint.obj A) ⊣
      cotensor (addBasepoint.obj A) ⋙ mappingSpace Z ⋙ PointedSSet.forgetBasepoint :=
  (levelSmashAddBasepointAdjunction Z).comp (levelSmashCotensorAdjunction (addBasepoint.obj A))

private noncomputable def levelSmashDoubleIsoProd (Z : SymmetricSpectrum) (A : SSet.{0}) :
    (PointedSSet.addBasepoint ⋙ levelSmash Z) ⋙ levelSmashRight (addBasepoint.obj A) ≅
      MonoidalCategory.tensorLeft A ⋙ PointedSSet.addBasepoint ⋙ levelSmash Z :=
  NatIso.ofComponents
    (fun T ↦ levelSmashAssocIso Z (addBasepoint.obj T) (addBasepoint.obj A) ≪≫
      (levelSmash Z).mapIso (β_ (addBasepoint.obj T) (addBasepoint.obj A)) ≪≫
      (levelSmash Z).mapIso (addBasepointProdIso A T).symm)
    (fun {T T'} t ↦ by
      change (levelSmashRight (addBasepoint.obj A)).map ((levelSmash Z).map (addBasepoint.map t)) ≫
          (levelSmashAssocIso Z (addBasepoint.obj T') (addBasepoint.obj A)).hom ≫
          (levelSmash Z).map (β_ (addBasepoint.obj T') (addBasepoint.obj A)).hom ≫
          (levelSmash Z).map (addBasepointProdIso A T').inv =
        ((levelSmashAssocIso Z (addBasepoint.obj T) (addBasepoint.obj A)).hom ≫
          (levelSmash Z).map (β_ (addBasepoint.obj T) (addBasepoint.obj A)).hom ≫
          (levelSmash Z).map (addBasepointProdIso A T).inv) ≫
          (levelSmash Z).map (addBasepoint.map (A ◁ t))
      have hmid := levelSmashAssocIso_hom_naturality_right Z (addBasepoint.map t)
        (𝟙 (addBasepoint.obj A))
      rw [(levelSmash _).map_id, Category.id_comp, tensorHom_id] at hmid
      rw [← Category.assoc, ← Category.assoc, hmid, Category.assoc, Category.assoc,
        ← (levelSmash Z).map_comp_assoc, BraidedCategory.braiding_naturality_left,
        (levelSmash Z).map_comp_assoc, ← (levelSmash Z).map_comp,
        addBasepointProdIso_inv_naturality_right, (levelSmash Z).map_comp]
      simp only [Category.assoc])

private noncomputable def mappingSpaceCotensorNatIso (Z : SymmetricSpectrum) (A : SSet.{0}) :
    (mappingSpace Z ⋙ PointedSSet.forgetBasepoint) ⋙ CategoryTheory.ihom A ≅
      cotensor (addBasepoint.obj A) ⋙ mappingSpace Z ⋙ PointedSSet.forgetBasepoint :=
  conjugateIsoEquiv (levelSmashProdAdjunction Z A) (levelSmashDoubleAdjunction Z A)
    (levelSmashDoubleIsoProd Z A)

/-- Canonical isomorphism `Fun(A, Map(Z, E)^un) ≅ Map(Z, E^{A₊})^un`. -/
noncomputable def mappingSpaceCotensorIso (Z : SymmetricSpectrum) (A : SSet.{0})
    (E : SymmetricSpectrum) : (CategoryTheory.ihom A).obj ((mappingSpace Z).obj E).right ≅
      ((mappingSpace Z).obj ((cotensor (PointedSSet.addBasepoint.obj A)).obj E)).right :=
  (mappingSpaceCotensorNatIso Z A).app E

/-- Covariant naturality of `mappingSpaceCotensorIso` in the target spectrum `E`. -/
@[reassoc] lemma mappingSpaceCotensorIso_hom_naturality_right (Z : SymmetricSpectrum)
    (A : SSet.{0}) {E F : SymmetricSpectrum} (g : E ⟶ F) :
    (CategoryTheory.ihom A).map ((mappingSpace Z).map g).right ≫
        (mappingSpaceCotensorIso Z A F).hom = (mappingSpaceCotensorIso Z A E).hom ≫
      ((mappingSpace Z).map ((cotensor (PointedSSet.addBasepoint.obj A)).map g)).right :=
  (mappingSpaceCotensorNatIso Z A).hom.naturality g

private lemma levelSmashAddBasepointAdjunction_homEquiv_map_comp {X Y E : SymmetricSpectrum}
    (f : X ⟶ Y) (T : SSet.{0}) (a : (levelSmash Y).obj (addBasepoint.obj T) ⟶ E) :
    (levelSmashAddBasepointAdjunction X).homEquiv T E ((levelSmashRight _).map f ≫ a) =
      (levelSmashAddBasepointAdjunction Y).homEquiv T E a ≫ (mappingSpacePre f E).right := by
  simp only [levelSmashAddBasepointAdjunction, Adjunction.comp_homEquiv, Equiv.trans_apply]
  rw [levelSmashMappingSpaceAdjunction_homEquiv_map_comp]
  exact Adjunction.homEquiv_naturality_right PointedSSet.addBasepointForgetAdjunction _ _

private lemma conjugateEquiv_app_eq_homEquiv {C D : Type*} [Category C] [Category D]
    {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (σ : L₂ ⟶ L₁) (F : D) :
    (conjugateEquiv adj₁ adj₂ σ).app F = adj₂.homEquiv (R₁.obj F) F
      (σ.app (R₁.obj F) ≫ (adj₁.homEquiv (R₁.obj F) F).symm (𝟙 _)) := by
  have h := Adjunction.homEquiv_conjugateEquiv adj₁ adj₂ σ ((adj₁.homEquiv _ F).symm (𝟙 _))
  rwa [Equiv.apply_symm_apply, Category.id_comp] at h

/-- Contravariant naturality of `mappingSpaceCotensorIso` in `Z` along `mappingSpacePre`. -/
@[reassoc] theorem ihom_map_mappingSpacePre_right_comp_mappingSpaceCotensorIso_hom
    {X Y : SymmetricSpectrum} (f : X ⟶ Y) (A : SSet.{0}) (E : SymmetricSpectrum) :
    (CategoryTheory.ihom A).map (mappingSpacePre f E).right ≫ (mappingSpaceCotensorIso X A E).hom =
      (mappingSpaceCotensorIso Y A E).hom ≫
        (mappingSpacePre f ((cotensor (PointedSSet.addBasepoint.obj A)).obj E)).right := by
  have hcomm {K L : PointedSSet.{0}} (k : K ⟶ L) : (levelSmash X).map k ≫
      (levelSmashRight L).map f = (levelSmashRight K).map f ≫ (levelSmash Y).map k := by
    apply Mod.Hom.ext; simp only [Mod.comp_hom', Mod.Hom.mk'_hom]
    exact whisker_exchange f.hom ((SymmetricSequence.free 0).map k)
  let Ap := addBasepoint.obj A
  let σ : PointedSSet.addBasepoint ⋙ levelSmash X ⟶ PointedSSet.addBasepoint ⋙ levelSmash Y :=
    { app T := (levelSmashRight (addBasepoint.obj T)).map f
      naturality _ _ t := hcomm (addBasepoint.map t) }
  let σ₁ := Functor.whiskerLeft (MonoidalCategory.tensorLeft A) σ
  let σ₂ := Functor.whiskerRight σ (levelSmashRight Ap)
  let adjP (Z) := levelSmashProdAdjunction Z A; let adjD (Z) := levelSmashDoubleAdjunction Z A
  have hconj₁ : conjugateEquiv (adjP Y) (adjP X) σ₁ = Functor.whiskerRight
      (Functor.whiskerRight (mappingSpacePreNatTrans f) PointedSSet.forgetBasepoint)
      (CategoryTheory.ihom A) := by
    apply NatTrans.ext; funext F; rw [conjugateEquiv_app_eq_homEquiv]
    set a := ((adjP Y).homEquiv _ F).symm (𝟙 _)
    have ha : (adjP Y).homEquiv _ F a = 𝟙 _ := Equiv.apply_symm_apply _ _
    simp only [adjP, levelSmashProdAdjunction, Adjunction.comp_homEquiv, Equiv.trans_apply,
      Functor.whiskerLeft_app, σ₁, σ] at ha ⊢
    rw [levelSmashAddBasepointAdjunction_homEquiv_map_comp, Adjunction.homEquiv_naturality_right,
      ha, Category.id_comp]; simp only [Functor.whiskerRight_app, mappingSpacePreNatTrans_app]; rfl
  have hconj₂ : conjugateEquiv (adjD Y) (adjD X) σ₂ = Functor.whiskerLeft (cotensor Ap)
      (Functor.whiskerRight (mappingSpacePreNatTrans f) PointedSSet.forgetBasepoint) := by
    apply NatTrans.ext; funext F; rw [conjugateEquiv_app_eq_homEquiv]
    set a := ((adjD Y).homEquiv _ F).symm (𝟙 _)
    have ha : (adjD Y).homEquiv _ F a = 𝟙 _ := Equiv.apply_symm_apply _ _
    simp only [adjD, levelSmashDoubleAdjunction, Adjunction.comp_homEquiv, Equiv.trans_apply,
      Functor.whiskerRight_app, σ₂, σ] at ha ⊢
    rw [Adjunction.homEquiv_naturality_left, levelSmashAddBasepointAdjunction_homEquiv_map_comp,
      ha, Category.id_comp]
    simp only [Functor.whiskerLeft_app, Functor.whiskerRight_app, mappingSpacePreNatTrans_app]; rfl
  have hsq : (levelSmashDoubleIsoProd X A).hom ≫ σ₁ = σ₂ ≫ (levelSmashDoubleIsoProd Y A).hom := by
    apply NatTrans.ext; funext T; let Tp := addBasepoint.obj T
    change ((levelSmashAssocIso X Tp Ap).hom ≫ (levelSmash X).map (β_ Tp Ap).hom ≫
        (levelSmash X).map (addBasepointProdIso A T).inv) ≫
        (levelSmashRight (addBasepoint.obj (A ⊗ T))).map f =
      (levelSmashRight Ap).map ((levelSmashRight Tp).map f) ≫ (levelSmashAssocIso Y Tp Ap).hom ≫
        (levelSmash Y).map (β_ Tp Ap).hom ≫ (levelSmash Y).map (addBasepointProdIso A T).inv
    slice_lhs 3 4 => rw [hcomm (addBasepointProdIso A T).inv]
    slice_lhs 2 3 => rw [hcomm (β_ Tp Ap).hom]
    slice_lhs 1 2 => rw [← levelSmashAssocIso_hom_naturality_left f]
    simp only [Category.assoc]
  have hnat : conjugateEquiv (adjP Y) (adjP X) σ₁ ≫ (mappingSpaceCotensorNatIso X A).hom =
      (mappingSpaceCotensorNatIso Y A).hom ≫ conjugateEquiv (adjD Y) (adjD X) σ₂ := by
    change conjugateEquiv _ _ σ₁ ≫ conjugateEquiv _ _ (levelSmashDoubleIsoProd X A).hom =
      conjugateEquiv _ _ (levelSmashDoubleIsoProd Y A).hom ≫ conjugateEquiv _ _ σ₂
    rw [conjugateEquiv_comp, conjugateEquiv_comp, hsq]
  rw [hconj₁, hconj₂] at hnat; have he := congr_app hnat E
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    mappingSpacePreNatTrans_app] at he; exact he
/-! ### Spectrum cylinders and induced simplicial homotopies on mapping spaces -/
section Cylinder
variable (A : SymmetricSpectrum)
/-- Canonical isomorphism `A ∧ Δ[0]₊ ≅ A` induced by `Δ[0]₊ ≅ S⁰` and `A ∧ S⁰ ≅ A`. -/
noncomputable def levelSmashStdSimplexZeroIso : (levelSmash A).obj (addBasepoint.obj Δ[0]) ≅ A :=
  (levelSmash A).mapIso addBasepointObj₀Iso ≪≫ levelSmashUnitIso A

/-- Forward morphism expansion of `levelSmashStdSimplexZeroIso A`. -/
lemma levelSmashStdSimplexZeroIso_hom : (levelSmashStdSimplexZeroIso A).hom =
    (levelSmash A).map addBasepointObj₀Iso.hom ≫ (levelSmashUnitIso A).hom := by rfl

/-- Inverse morphism expansion of `levelSmashStdSimplexZeroIso A`. -/
lemma levelSmashStdSimplexZeroIso_inv : (levelSmashStdSimplexZeroIso A).inv =
    (levelSmashUnitIso A).inv ≫ (levelSmash A).map addBasepointObj₀Iso.inv := by rfl

/-- Bottom endpoint inclusion `A ⟶ A ∧ Δ[1]₊` (vertex `0`, `stdSimplex.δ 1`). -/
noncomputable def cylinderIotaZero : A ⟶ (levelSmash A).obj (addBasepoint.obj Δ[1]) :=
  (levelSmashStdSimplexZeroIso A).inv ≫ (levelSmash A).map (addBasepoint.map (SSet.stdSimplex.δ 1))

/-- Top endpoint inclusion `A ⟶ A ∧ Δ[1]₊` (vertex `1`, `stdSimplex.δ 0`). -/
noncomputable def cylinderIotaOne : A ⟶ (levelSmash A).obj (addBasepoint.obj Δ[1]) :=
  (levelSmashStdSimplexZeroIso A).inv ≫ (levelSmash A).map (addBasepoint.map (SSet.stdSimplex.δ 0))

/-- Canonical projection `A ∧ Δ[1]₊ ⟶ A` collapsing `Δ[1] ⟶ Δ[0]`. -/
noncomputable def cylinderProj : (levelSmash A).obj (addBasepoint.obj Δ[1]) ⟶ A :=
  (levelSmash A).map (addBasepoint.map (SSet.stdSimplex.isTerminalObj₀.from Δ[1])) ≫
    (levelSmashStdSimplexZeroIso A).hom

/-- Definition expansion for `cylinderIotaZero A`. -/
lemma cylinderIotaZero_def : cylinderIotaZero A = (levelSmashStdSimplexZeroIso A).inv ≫
    (levelSmash A).map (addBasepoint.map (SSet.stdSimplex.δ (1 : Fin 2))) := by rfl

/-- Definition expansion for `cylinderIotaOne A`. -/
lemma cylinderIotaOne_def : cylinderIotaOne A = (levelSmashStdSimplexZeroIso A).inv ≫
    (levelSmash A).map (addBasepoint.map (SSet.stdSimplex.δ (0 : Fin 2))) := by rfl

/-- Definition expansion for `cylinderProj A`. -/
lemma cylinderProj_def : cylinderProj A = (levelSmash A).map (addBasepoint.map
    (SSet.stdSimplex.isTerminalObj₀.from Δ[1])) ≫ (levelSmashStdSimplexZeroIso A).hom := by rfl

private lemma stdSimplex_δ_comp_cylinderProj (j : Fin 2) :
    (levelSmash A).map (addBasepoint.map (SSet.stdSimplex.δ j)) ≫ cylinderProj A =
      (levelSmashStdSimplexZeroIso A).hom := by
  rw [cylinderProj_def, ← (levelSmash A).map_comp_assoc, ← addBasepoint.map_comp,
    SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 Δ[0]), addBasepoint.map_id,
    (levelSmash A).map_id, Category.id_comp]

/-- The bottom endpoint inclusion is a section of `cylinderProj`. -/
@[reassoc (attr := simp)] lemma cylinderIotaZero_comp_cylinderProj :
    cylinderIotaZero A ≫ cylinderProj A = 𝟙 A := by
  rw [cylinderIotaZero_def, Category.assoc, stdSimplex_δ_comp_cylinderProj, Iso.inv_hom_id]

/-- The top endpoint inclusion is a section of `cylinderProj`. -/
@[reassoc (attr := simp)] lemma cylinderIotaOne_comp_cylinderProj :
    cylinderIotaOne A ≫ cylinderProj A = 𝟙 A := by
  rw [cylinderIotaOne_def, Category.assoc, stdSimplex_δ_comp_cylinderProj, Iso.inv_hom_id]
end Cylinder
private lemma levelSmash_prod_fst_eq (A : SymmetricSpectrum) (M : SSet.{0}) :
    (levelSmash A).map ((addBasepointProdIso M Δ[0]).hom ≫
        (β_ (addBasepoint.obj M) (addBasepoint.obj Δ[0])).hom) ≫
      (levelSmashAssocIso A (addBasepoint.obj Δ[0]) (addBasepoint.obj M)).inv ≫
      (levelSmashRight (addBasepoint.obj M)).map (levelSmashStdSimplexZeroIso A).hom =
    (levelSmash A).map (addBasepoint.map (fst M Δ[0])) := by
  rw [levelSmashStdSimplexZeroIso_hom, (levelSmashRight _).map_comp]
  slice_lhs 2 3 => rw [← levelSmashAssocIso_inv_naturality_middle]
  rw [Category.assoc, levelSmashAssocIso_inv_comp_map_levelSmashUnitIso, ← (levelSmash A).map_comp,
    ← (levelSmash A).map_comp, Category.assoc, addBasepointProdIso_hom_braiding_unit_eq_fst]

/-- A spectrum cylinder homotopy `A ∧ Δ[1]₊ ⟶ B` induces an unpointed simplicial homotopy. -/
noncomputable def mappingSpacePreHomotopyOfCylinder {A B : SymmetricSpectrum} {f g : A ⟶ B}
    (H : (levelSmash A).obj (PointedSSet.addBasepoint.obj Δ[1]) ⟶ B)
    (h₀ : cylinderIotaZero A ≫ H = f) (h₁ : cylinderIotaOne A ≫ H = g) (E : SymmetricSpectrum) :
    SSet.Homotopy (mappingSpacePre f E).right (mappingSpacePre g E).right := by
  let M_B : SSet.{0} := ((mappingSpace B).obj E).right
  let adjA := levelSmashAddBasepointAdjunction A
  let ev_B := ((levelSmashAddBasepointAdjunction B).homEquiv M_B E).symm (𝟙 M_B)
  let hSpec := (levelSmash A).map ((addBasepointProdIso M_B Δ[1]).hom ≫
        (β_ (addBasepoint.obj M_B) (addBasepoint.obj Δ[1])).hom) ≫
      (levelSmashAssocIso A (addBasepoint.obj Δ[1]) (addBasepoint.obj M_B)).inv ≫
      (levelSmashRight (addBasepoint.obj M_B)).map H ≫ ev_B
  let h := adjA.homEquiv (M_B ⊗ Δ[1]) E hSpec
  have hend (j : Fin 2) (u : A ⟶ B) (hu : (levelSmash A).map
        (addBasepoint.map (SSet.stdSimplex.δ j)) ≫ H = (levelSmashStdSimplexZeroIso A).hom ≫ u) :
      M_B ◁ SSet.stdSimplex.δ j ≫ h = fst M_B Δ[0] ≫ (mappingSpacePre u E).right := by
    rw [← Adjunction.homEquiv_naturality_left]
    have hpre : fst M_B Δ[0] ≫ (mappingSpacePre u E).right = adjA.homEquiv (M_B ⊗ Δ[0]) E
        ((PointedSSet.addBasepoint ⋙ levelSmash A).map (fst M_B Δ[0]) ≫
          (levelSmashRight (addBasepoint.obj M_B)).map u ≫ ev_B) := by
      rw [Adjunction.homEquiv_naturality_left, levelSmashAddBasepointAdjunction_homEquiv_map_comp,
        Equiv.apply_symm_apply, Category.id_comp]
    rw [hpre]; congr 1
    change (levelSmash A).map (addBasepoint.map (M_B ◁ SSet.stdSimplex.δ j)) ≫ hSpec = _
    dsimp only [hSpec]
    rw [← (levelSmash A).map_comp_assoc, addBasepointProdIso_hom_naturality_right_assoc,
      BraidedCategory.braiding_naturality_right, (levelSmash A).map_comp_assoc,
      (levelSmash A).map_comp_assoc]
    slice_lhs 3 4 => rw [levelSmashAssocIso_inv_naturality_middle]
    rw [Category.assoc, Category.assoc, ← (levelSmashRight _).map_comp_assoc, hu,
      (levelSmashRight _).map_comp_assoc, ← (levelSmash A).map_comp_assoc]
    slice_lhs 1 3 => rw [levelSmash_prod_fst_eq]
    rw [Category.assoc]; rfl
  refine SSet.Homotopy.mk' h ((cancel_epi (fst M_B Δ[0])).1 <| by
      rw [← Category.assoc, ← SSet.whiskerLeft_stdSimplex_δ_one]
      exact hend 1 f (by rw [← h₀, cylinderIotaZero_def, Category.assoc, Iso.hom_inv_id_assoc]))
    ((cancel_epi (fst M_B Δ[0])).1 <| by
      rw [← Category.assoc, ← SSet.whiskerLeft_stdSimplex_δ_zero]
      exact hend 0 g (by rw [← h₁, cylinderIotaOne_def, Category.assoc, Iso.hom_inv_id_assoc]))

/-! ### Cylinder lifting over level trivial fibrations and cofibrant invariance -/

/-- Parallel maps over a level trivial fibration admit a cylinder homotopy under `hcyl`. -/
theorem exists_cylinder_homotopy_of_levelTrivialFibrations {Z X Y : SymmetricSpectrum}
    {p : X ⟶ Y} (hp : levelTrivialFibrations p) (u v : Z ⟶ X) (w : u ≫ p = v ≫ p)
    (hcyl : projectiveCofibrations
      ((levelSmash Z).map (PointedSSet.addBasepoint.map (SSet.boundary 1).ι))) :
    ∃ H : (levelSmash Z).obj (PointedSSet.addBasepoint.obj Δ[1]) ⟶ X,
      cylinderIotaZero Z ≫ H = u ∧ cylinderIotaOne Z ≫ H = v ∧
      H ≫ p = cylinderProj Z ≫ u ≫ p := by
  let adj := levelSmashAddBasepointAdjunction Z
  let u' := adj.homEquiv Δ[0] X ((levelSmashStdSimplexZeroIso Z).hom ≫ u)
  let v' := adj.homEquiv Δ[0] X ((levelSmashStdSimplexZeroIso Z).hom ≫ v)
  let faces : Fin 2 → _ := fun j ↦ if j = 1 then u' else v'
  have hcomp : SSet.boundary.IsCompatible faces := by simp
  let φ := (adj.homEquiv (SSet.boundary.{0} 1) X).symm hcomp.desc
  have hface (j : Fin 2) : (levelSmash Z).map (addBasepoint.map (SSet.boundary.ι j)) ≫ φ =
      (adj.homEquiv Δ[0] X).symm (faces j) := by
    apply (adj.homEquiv Δ[0] X).injective
    exact (adj.homEquiv_naturality_left (SSet.boundary.ι j) φ).trans
      (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hcomp.ι_desc j)
  have hsq_comm : φ ≫ p = (levelSmash Z).map (addBasepoint.map (SSet.boundary.{0} 1).ι) ≫
      (cylinderProj Z ≫ u ≫ p) := by
    apply (adj.homEquiv (SSet.boundary.{0} 1) Y).injective; apply SSet.boundary.hom_ext; intro j
    rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left]
    change adj.homEquiv Δ[0] Y (((levelSmash Z).map (addBasepoint.map (SSet.boundary.ι j)) ≫ φ) ≫
      p) = adj.homEquiv Δ[0] Y ((levelSmash Z).map (addBasepoint.map (SSet.boundary.ι j)) ≫
        (levelSmash Z).map (addBasepoint.map (SSet.boundary.{0} 1).ι) ≫ cylinderProj Z ≫ u ≫ p)
    rw [← (levelSmash Z).map_comp_assoc, ← addBasepoint.map_comp, SSet.boundary.ι_ι,
      ← Category.assoc, stdSimplex_δ_comp_cylinderProj, hface j]
    fin_cases j
    · simp [faces, v', w]
    · simp [faces, u']
  obtain ⟨⟨l⟩⟩ := (MorphismProperty.hasLiftingProperty_of_wfs _ _ hcyl hp).sq_hasLift ⟨hsq_comm⟩
  refine ⟨l.l, ?_, ?_, l.fac_right⟩
  · rw [cylinderIotaZero_def, Category.assoc, ← SSet.boundary.ι_ι 1, addBasepoint.map_comp,
      (levelSmash Z).map_comp_assoc, l.fac_left, hface 1]; simp [faces, u']
  · rw [cylinderIotaOne_def, Category.assoc, ← SSet.boundary.ι_ι 0, addBasepoint.map_comp,
      (levelSmash Z).map_comp_assoc, l.fac_left, hface 0]; simp [faces, v']

private lemma bijective_mapπ₀_of_homotopy {U V : SSet.{0}} {f : U ⟶ V} {g : V ⟶ U}
    (H₁ : SSet.Homotopy (f ≫ g) (𝟙 U)) (H₂ : SSet.Homotopy (g ≫ f) (𝟙 V)) :
    Function.Bijective (SSet.mapπ₀ f) :=
  Function.bijective_iff_has_inverse.2 ⟨SSet.mapπ₀ g,
    fun _ ↦ by rw [← SSet.mapπ₀_comp_apply, H₁.mapπ₀_eq, SSet.mapπ₀_id_apply],
    fun _ ↦ by rw [← SSet.mapπ₀_comp_apply, H₂.mapπ₀_eq, SSet.mapπ₀_id_apply]⟩

private lemma exists_homotopy_inverse_mappingSpacePre_cofibrantReplacementπ_aux
    (A : SymmetricSpectrum) [hA : A.IsProjectivelyCofibrant]
    (hcyl : projectiveCofibrations ((levelSmash (cofibrantReplacement.obj A)).map
      (PointedSSet.addBasepoint.map (SSet.boundary 1).ι))) (E : SymmetricSpectrum) :
    ∃ s : A ⟶ cofibrantReplacement.obj A, s ≫ cofibrantReplacementπ.app A = 𝟙 A ∧
      Nonempty (SSet.Homotopy
        ((mappingSpacePre (cofibrantReplacementπ.app A) E).right ≫ (mappingSpacePre s E).right)
        (𝟙 ((mappingSpace A).obj E).right)) ∧
      Nonempty (SSet.Homotopy
        ((mappingSpacePre s E).right ≫ (mappingSpacePre (cofibrantReplacementπ.app A) E).right)
        (𝟙 ((mappingSpace (cofibrantReplacement.obj A)).obj E).right)) := by
  have hp := levelTrivialFibrations_cofibrantReplacementπ_app A
  obtain ⟨⟨l⟩⟩ := (MorphismProperty.hasLiftingProperty_of_wfs _ _
    hA.projectiveCofibrations_initial_to hp).sq_hasLift ⟨(initial.hom_ext _ _ :
      initial.to _ ≫ cofibrantReplacementπ.app A = initial.to A ≫ 𝟙 A)⟩
  have hs : l.l ≫ cofibrantReplacementπ.app A = 𝟙 A := l.fac_right
  have hw : (cofibrantReplacementπ.app A ≫ l.l) ≫ cofibrantReplacementπ.app A =
      𝟙 (cofibrantReplacement.obj A) ≫ cofibrantReplacementπ.app A := by
    rw [Category.assoc, hs]; exact (Category.comp_id _).trans (Category.id_comp _).symm
  obtain ⟨H, hH₀, hH₁, -⟩ := exists_cylinder_homotopy_of_levelTrivialFibrations hp
    (cofibrantReplacementπ.app A ≫ l.l) (𝟙 (cofibrantReplacement.obj A)) hw hcyl
  have hcomp₁ : (mappingSpacePre (cofibrantReplacementπ.app A) E).right ≫
      (mappingSpacePre l.l E).right = 𝟙 _ := by
    change (mappingSpacePre (cofibrantReplacementπ.app A) E ≫ mappingSpacePre l.l E).right = _
    rw [← mappingSpacePre_comp, hs, mappingSpacePre_id]; rfl
  have hH := mappingSpacePreHomotopyOfCylinder H hH₀ hH₁ E
  rw [mappingSpacePre_comp, mappingSpacePre_id] at hH
  exact ⟨l.l, hs, ⟨SSet.RelativeMorphism.Homotopy.ofEq (congrArg _ hcomp₁)⟩, ⟨hH⟩⟩

/-- For every projectively cofibrant symmetric spectrum `A` and every symmetric spectrum `E`,
the cofibrant replacement map `q_A : QA ⟶ A` admits a section `s : A ⟶ QA` whose precomposition
`s^*` is a two-sided unpointed simplicial homotopy inverse to `(q_A^*)^un`. -/
theorem exists_homotopy_inverse_mappingSpacePre_cofibrantReplacementπ
    (A E : SymmetricSpectrum) [A.IsProjectivelyCofibrant] :
    ∃ s : A ⟶ cofibrantReplacement.obj A, s ≫ cofibrantReplacementπ.app A = 𝟙 A ∧
      Nonempty (SSet.Homotopy
        ((mappingSpacePre (cofibrantReplacementπ.app A) E).right ≫ (mappingSpacePre s E).right)
        (𝟙 ((mappingSpace A).obj E).right)) ∧
      Nonempty (SSet.Homotopy
        ((mappingSpacePre s E).right ≫ (mappingSpacePre (cofibrantReplacementπ.app A) E).right)
        (𝟙 ((mappingSpace (cofibrantReplacement.obj A)).obj E).right)) :=
  exists_homotopy_inverse_mappingSpacePre_cofibrantReplacementπ_aux A
    (projectiveCofibrations_levelSmash_addBasepoint_map (cofibrantReplacement.obj A)
      (SSet.boundary 1).ι) E

/-- For every projectively cofibrant `A` and every symmetric spectrum `E`, `(q_A^*)^un` is a weak
homotopy equivalence of simplicial sets. -/
theorem isWeakHomotopyEquivalence_mappingSpacePre_cofibrantReplacementπ
    (A E : SymmetricSpectrum) [A.IsProjectivelyCofibrant] :
    SSet.IsWeakHomotopyEquivalence (mappingSpacePre (cofibrantReplacementπ.app A) E).right :=
  let ⟨_, _, ⟨H₁⟩, ⟨H₂⟩⟩ := exists_homotopy_inverse_mappingSpacePre_cofibrantReplacementπ A E
  SSet.IsWeakHomotopyEquivalence.of_homotopy _ H₁ H₂

/-- For every projectively cofibrant `A` and every symmetric spectrum `E`, `(q_A^*)^un` is a
Kan–Quillen weak equivalence of simplicial sets. -/
theorem weakEquivalence_mappingSpacePre_cofibrantReplacementπ
    (A E : SymmetricSpectrum) [A.IsProjectivelyCofibrant] :
    HomotopicalAlgebra.WeakEquivalence (mappingSpacePre (cofibrantReplacementπ.app A) E).right :=
  let ⟨s, _, ⟨H₁⟩, ⟨H₂⟩⟩ := exists_homotopy_inverse_mappingSpacePre_cofibrantReplacementπ A E
  weakEquivalence_of_homotopyEquiv _ (mappingSpacePre s E).right H₁ H₂

/-- For every projectively cofibrant `A` and every symmetric spectrum `E`, `(q_A^*)^un` induces a
bijection on `π₀`. -/
theorem bijective_mapπ₀_mappingSpacePre_cofibrantReplacementπ
    (A E : SymmetricSpectrum) [A.IsProjectivelyCofibrant] :
    Function.Bijective (SSet.mapπ₀ (mappingSpacePre (cofibrantReplacementπ.app A) E).right) :=
  let ⟨_, _, ⟨H₁⟩, ⟨H₂⟩⟩ := exists_homotopy_inverse_mappingSpacePre_cofibrantReplacementπ A E
  bijective_mapπ₀_of_homotopy H₁ H₂

private lemma exists_homotopy_inverse_mappingSpacePre_cofibrantReplacement_map_aux
    {X Y : SymmetricSpectrum} {p : X ⟶ Y} (hp : levelTrivialFibrations p)
    (hcylX : projectiveCofibrations ((levelSmash (cofibrantReplacement.obj X)).map
      (PointedSSet.addBasepoint.map (SSet.boundary 1).ι)))
    (hcylY : projectiveCofibrations ((levelSmash (cofibrantReplacement.obj Y)).map
      (PointedSSet.addBasepoint.map (SSet.boundary 1).ι))) (E : SymmetricSpectrum) :
    ∃ s : cofibrantReplacement.obj Y ⟶ cofibrantReplacement.obj X,
      Nonempty (SSet.Homotopy
        ((mappingSpacePre (cofibrantReplacement.map p) E).right ≫ (mappingSpacePre s E).right)
        (𝟙 ((mappingSpace (cofibrantReplacement.obj Y)).obj E).right)) ∧
      Nonempty (SSet.Homotopy
        ((mappingSpacePre s E).right ≫ (mappingSpacePre (cofibrantReplacement.map p) E).right)
        (𝟙 ((mappingSpace (cofibrantReplacement.obj X)).obj E).right)) := by
  have hqp : levelTrivialFibrations (cofibrantReplacementπ.app X ≫ p) :=
    (levelTrivialFibrations_iff _).2 fun n ↦ MorphismProperty.comp_mem _ _ _
      ((levelTrivialFibrations_iff _).1 (levelTrivialFibrations_cofibrantReplacementπ_app X) n)
      ((levelTrivialFibrations_iff _).1 hp n)
  obtain ⟨⟨l⟩⟩ := (MorphismProperty.hasLiftingProperty_of_wfs _ _
    (isProjectivelyCofibrant_cofibrantReplacement_obj Y).projectiveCofibrations_initial_to
    hqp).sq_hasLift ⟨(initial.hom_ext _ _ : initial.to _ ≫ (cofibrantReplacementπ.app X ≫ p) =
      initial.to _ ≫ cofibrantReplacementπ.app Y)⟩
  have hs : l.l ≫ cofibrantReplacementπ.app X ≫ p = cofibrantReplacementπ.app Y := l.fac_right
  have hnat : cofibrantReplacement.map p ≫ cofibrantReplacementπ.app Y =
      cofibrantReplacementπ.app X ≫ p := cofibrantReplacementπ.naturality p
  obtain ⟨HX, hHX₀, hHX₁, -⟩ := exists_cylinder_homotopy_of_levelTrivialFibrations hqp
    (cofibrantReplacement.map p ≫ l.l) (𝟙 _)
    (by rw [Category.assoc, hs, hnat, Category.id_comp]) hcylX
  obtain ⟨HY, hHY₀, hHY₁, -⟩ := exists_cylinder_homotopy_of_levelTrivialFibrations
    (levelTrivialFibrations_cofibrantReplacementπ_app Y) (l.l ≫ cofibrantReplacement.map p) (𝟙 _)
    (by rw [Category.assoc, hnat, hs, Category.id_comp]) hcylY
  have hX := mappingSpacePreHomotopyOfCylinder HX hHX₀ hHX₁ E
  have hY := mappingSpacePreHomotopyOfCylinder HY hHY₀ hHY₁ E
  rw [mappingSpacePre_comp, mappingSpacePre_id] at hX hY; exact ⟨l.l, ⟨hY⟩, ⟨hX⟩⟩

/-- For every level trivial fibration `p : X ⟶ Y` and every symmetric spectrum `E`, `((Qp)^*)^un`
admits a two-sided unpointed simplicial homotopy inverse induced by a morphism `QY ⟶ QX`. -/
theorem exists_homotopy_inverse_mappingSpacePre_cofibrantReplacement_map_of_ltf
    {X Y : SymmetricSpectrum} {p : X ⟶ Y} (hp : levelTrivialFibrations p)
    (E : SymmetricSpectrum) :
    ∃ s : cofibrantReplacement.obj Y ⟶ cofibrantReplacement.obj X,
      Nonempty (SSet.Homotopy
        ((mappingSpacePre (cofibrantReplacement.map p) E).right ≫ (mappingSpacePre s E).right)
        (𝟙 ((mappingSpace (cofibrantReplacement.obj Y)).obj E).right)) ∧
      Nonempty (SSet.Homotopy
        ((mappingSpacePre s E).right ≫ (mappingSpacePre (cofibrantReplacement.map p) E).right)
        (𝟙 ((mappingSpace (cofibrantReplacement.obj X)).obj E).right)) :=
  exists_homotopy_inverse_mappingSpacePre_cofibrantReplacement_map_aux hp
    (projectiveCofibrations_levelSmash_addBasepoint_map (cofibrantReplacement.obj X)
      (SSet.boundary 1).ι)
    (projectiveCofibrations_levelSmash_addBasepoint_map (cofibrantReplacement.obj Y)
      (SSet.boundary 1).ι) E

/-- For every level trivial fibration `p : X ⟶ Y` and every symmetric spectrum `E`, `((Qp)^*)^un`
is a weak homotopy equivalence of simplicial sets. -/
theorem isWeakHomotopyEquivalence_mappingSpacePre_cofibrantReplacement_map_of_ltf
    {X Y : SymmetricSpectrum} {p : X ⟶ Y} (hp : levelTrivialFibrations p)
    (E : SymmetricSpectrum) :
    SSet.IsWeakHomotopyEquivalence (mappingSpacePre (cofibrantReplacement.map p) E).right :=
  let ⟨_, ⟨H₁⟩, ⟨H₂⟩⟩ :=
    exists_homotopy_inverse_mappingSpacePre_cofibrantReplacement_map_of_ltf hp E
  SSet.IsWeakHomotopyEquivalence.of_homotopy _ H₁ H₂

/-- For every level trivial fibration `p : X ⟶ Y` and every symmetric spectrum `E`, `((Qp)^*)^un`
is a Kan–Quillen weak equivalence of simplicial sets. -/
theorem weakEquivalence_mappingSpacePre_cofibrantReplacement_map_of_ltf
    {X Y : SymmetricSpectrum} {p : X ⟶ Y} (hp : levelTrivialFibrations p)
    (E : SymmetricSpectrum) :
    HomotopicalAlgebra.WeakEquivalence (mappingSpacePre (cofibrantReplacement.map p) E).right :=
  let ⟨s, ⟨H₁⟩, ⟨H₂⟩⟩ :=
    exists_homotopy_inverse_mappingSpacePre_cofibrantReplacement_map_of_ltf hp E
  weakEquivalence_of_homotopyEquiv _ (mappingSpacePre s E).right H₁ H₂

/-- For every level trivial fibration `p : X ⟶ Y` and every symmetric spectrum `E`, `((Qp)^*)^un`
induces a bijection on `π₀`. -/
theorem bijective_mapπ₀_mappingSpacePre_cofibrantReplacement_map_of_ltf
    {X Y : SymmetricSpectrum} {p : X ⟶ Y} (hp : levelTrivialFibrations p)
    (E : SymmetricSpectrum) :
    Function.Bijective (SSet.mapπ₀ (mappingSpacePre (cofibrantReplacement.map p) E).right) :=
  let ⟨_, ⟨H₁⟩, ⟨H₂⟩⟩ :=
    exists_homotopy_inverse_mappingSpacePre_cofibrantReplacement_map_of_ltf hp E
  bijective_mapπ₀_of_homotopy H₁ H₂

/-! ### Stable homotopy equivalences: definition, mapping-space upgrade, and closure properties -/

/-- A morphism `f : X ⟶ Y` of symmetric spectra is a *stable homotopy equivalence* if for every
`Ω`-spectrum `E`, precomposition along `Qf : QX ⟶ QY` induces a bijection on connected components
`π₀ Map(QY, E)^un ⟶ π₀ Map(QX, E)^un`. -/
class IsStableHomotopyEquivalence {X Y : SymmetricSpectrum} (f : X ⟶ Y) : Prop where
  /-- Precomposition along `Qf` induces a bijection on `π₀ Map(-, E)^un` for every `Ω`-spectrum. -/
  bijective_mapπ₀_cofibrantReplacement (E : SymmetricSpectrum) [E.IsOmegaSpectrum] :
    Function.Bijective (SSet.mapπ₀ (mappingSpacePre (cofibrantReplacement.map f) E).right)

/-- Characterization of `IsStableHomotopyEquivalence f` via bijectivity on `π₀ Map(Q-, E)^un`. -/
@[simp, grind =]
lemma isStableHomotopyEquivalence_iff {X Y : SymmetricSpectrum} (f : X ⟶ Y) :
    IsStableHomotopyEquivalence f ↔
      ∀ (E : SymmetricSpectrum) [E.IsOmegaSpectrum],
        Function.Bijective (SSet.mapπ₀ (mappingSpacePre (cofibrantReplacement.map f) E).right) :=
  ⟨fun h ↦ h.bijective_mapπ₀_cofibrantReplacement, fun h ↦ ⟨h⟩⟩

/-- The class of stable homotopy equivalences as a `MorphismProperty SymmetricSpectrum`. -/
def stableHomotopyEquivalences : MorphismProperty SymmetricSpectrum :=
  fun _ _ f ↦ IsStableHomotopyEquivalence f

/-- Membership in `stableHomotopyEquivalences` is `IsStableHomotopyEquivalence`. -/
@[simp, grind =]
lemma stableHomotopyEquivalences_iff {X Y : SymmetricSpectrum} (f : X ⟶ Y) :
    stableHomotopyEquivalences f ↔ IsStableHomotopyEquivalence f :=
  Iff.rfl

private lemma mapπ₀_comp_eq {U V W : SSet.{0}} (f : U ⟶ V) (g : V ⟶ W) :
    SSet.mapπ₀ (f ≫ g) = SSet.mapπ₀ g ∘ SSet.mapπ₀ f :=
  funext (SSet.mapπ₀_comp_apply f g)

private lemma bijective_iff_of_comm {α β γ' δ' : Type*} {f : α → β} {g : γ' → δ'}
    {u : α → γ'} {v : β → δ'} (hu : Function.Bijective u) (hv : Function.Bijective v)
    (h : v ∘ f = g ∘ u) : Function.Bijective f ↔ Function.Bijective g := by
  have h1 : Function.Bijective (v ∘ f) ↔ Function.Bijective f := hv.of_comp_iff' f
  have h2 : Function.Bijective (g ∘ u) ↔ Function.Bijective g := hu.of_comp_iff g
  rw [← h1, h, h2]

/-- Simplicial mapping-space upgrade: `f : X ⟶ Y` is a stable homotopy equivalence if and only if
`((Qf)^*)^un : Map(QY, E)^un ⟶ Map(QX, E)^un` is a weak homotopy equivalence for every
`Ω`-spectrum `E`. -/
theorem isStableHomotopyEquivalence_iff_isWeakHomotopyEquivalence {X Y : SymmetricSpectrum}
    (f : X ⟶ Y) :
    IsStableHomotopyEquivalence f ↔
      ∀ (E : SymmetricSpectrum) [E.IsOmegaSpectrum],
        SSet.IsWeakHomotopyEquivalence (mappingSpacePre (cofibrantReplacement.map f) E).right := by
  constructor
  · intro hf E _
    have hbij : ∀ A : SSet.{0},
        Function.Bijective (SSet.mapπ₀
          ((ihom A).map (mappingSpacePre (cofibrantReplacement.map f) E).right)) := fun A ↦ by
      have hcomm :=
        ihom_map_mappingSpacePre_right_comp_mappingSpaceCotensorIso_hom
          (cofibrantReplacement.map f) A E
      have hπ : SSet.mapπ₀ (mappingSpaceCotensorIso (cofibrantReplacement.obj X) A E).hom ∘
            SSet.mapπ₀ ((ihom A).map (mappingSpacePre (cofibrantReplacement.map f) E).right) =
          SSet.mapπ₀ (mappingSpacePre (cofibrantReplacement.map f)
            ((cotensor (PointedSSet.addBasepoint.obj A)).obj E)).right ∘
            SSet.mapπ₀ (mappingSpaceCotensorIso (cofibrantReplacement.obj Y) A E).hom := by
        rw [← mapπ₀_comp_eq, ← mapπ₀_comp_eq, hcomm]
      exact (bijective_iff_of_comm
        (SSet.π₀EquivOfIso (mappingSpaceCotensorIso (cofibrantReplacement.obj Y) A E)).bijective
        (SSet.π₀EquivOfIso (mappingSpaceCotensorIso (cofibrantReplacement.obj X) A E)).bijective
        hπ).2 (hf.bijective_mapπ₀_cofibrantReplacement
          ((cotensor (PointedSSet.addBasepoint.obj A)).obj E))
    obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := SSet.exists_homotopy_inverse_of_bijective_mapπ₀_ihom_map
      (mappingSpacePre (cofibrantReplacement.map f) E).right hbij
    exact SSet.IsWeakHomotopyEquivalence.of_homotopy _ H₁ H₂
  · intro h
    refine ⟨fun E _ ↦ ?_⟩
    obtain ⟨_, ⟨H₁⟩, ⟨H₂⟩⟩ :=
      (SSet.isWeakHomotopyEquivalence_iff_exists_homotopy_inverse _).1 (h E)
    exact bijective_mapπ₀_of_homotopy H₁ H₂

/-- If `f : X ⟶ Y` is a stable homotopy equivalence, then for every `Ω`-spectrum `E`,
`((Qf)^*)^un : Map(QY, E)^un ⟶ Map(QX, E)^un` is a Kan–Quillen weak equivalence. -/
theorem weakEquivalence_mappingSpacePre_cofibrantReplacement {X Y : SymmetricSpectrum} (f : X ⟶ Y)
    [hf : IsStableHomotopyEquivalence f] (E : SymmetricSpectrum) [E.IsOmegaSpectrum] :
    HomotopicalAlgebra.WeakEquivalence (mappingSpacePre (cofibrantReplacement.map f) E).right := by
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := (SSet.isWeakHomotopyEquivalence_iff_exists_homotopy_inverse _).1
    ((isStableHomotopyEquivalence_iff_isWeakHomotopyEquivalence f).1 hf E)
  exact weakEquivalence_of_homotopyEquiv _ g H₁ H₂

private lemma mappingSpacePre_cofibrantReplacement_comm {X Y : SymmetricSpectrum} (f : X ⟶ Y)
    (E : SymmetricSpectrum) :
    (mappingSpacePre (cofibrantReplacementπ.app Y) E).right ≫
        (mappingSpacePre (cofibrantReplacement.map f) E).right =
      (mappingSpacePre f E).right ≫ (mappingSpacePre (cofibrantReplacementπ.app X) E).right := by
  have hnat : cofibrantReplacement.map f ≫ cofibrantReplacementπ.app Y =
      cofibrantReplacementπ.app X ≫ f := cofibrantReplacementπ.naturality f
  have h := congrArg (fun g ↦ (mappingSpacePre g E).right) hnat
  simpa only [mappingSpacePre_comp, Under.comp_right] using h

/-- For projectively cofibrant `X` and `Y`, `f : X ⟶ Y` is a stable homotopy equivalence if and
only if `(f^*)^un` induces a bijection on `π₀ Map(-, E)^un` for every `Ω`-spectrum `E`. -/
theorem isStableHomotopyEquivalence_iff_of_cofibrant {X Y : SymmetricSpectrum}
    [X.IsProjectivelyCofibrant] [Y.IsProjectivelyCofibrant] (f : X ⟶ Y) :
    IsStableHomotopyEquivalence f ↔
      ∀ (E : SymmetricSpectrum) [E.IsOmegaSpectrum],
        Function.Bijective (SSet.mapπ₀ (mappingSpacePre f E).right) := by
  rw [isStableHomotopyEquivalence_iff]
  refine forall_congr' fun E ↦ forall_congr' fun _ ↦ ?_
  have hπ : SSet.mapπ₀ (mappingSpacePre (cofibrantReplacementπ.app X) E).right ∘
        SSet.mapπ₀ (mappingSpacePre f E).right =
      SSet.mapπ₀ (mappingSpacePre (cofibrantReplacement.map f) E).right ∘
        SSet.mapπ₀ (mappingSpacePre (cofibrantReplacementπ.app Y) E).right := by
    rw [← mapπ₀_comp_eq, ← mapπ₀_comp_eq, ← mappingSpacePre_cofibrantReplacement_comm f E]
  exact (bijective_iff_of_comm
    (bijective_mapπ₀_mappingSpacePre_cofibrantReplacementπ Y E)
    (bijective_mapπ₀_mappingSpacePre_cofibrantReplacementπ X E) hπ).symm

/-- For projectively cofibrant `X` and `Y`, `f : X ⟶ Y` is a stable homotopy equivalence if and
only if `(f^*)^un : Map(Y, E)^un ⟶ Map(X, E)^un` is a weak homotopy equivalence for every
`Ω`-spectrum `E`. -/
theorem isStableHomotopyEquivalence_iff_whe_of_cofibrant {X Y : SymmetricSpectrum}
    [X.IsProjectivelyCofibrant] [Y.IsProjectivelyCofibrant] (f : X ⟶ Y) :
    IsStableHomotopyEquivalence f ↔
      ∀ (E : SymmetricSpectrum) [E.IsOmegaSpectrum],
        SSet.IsWeakHomotopyEquivalence (mappingSpacePre f E).right := by
  rw [isStableHomotopyEquivalence_iff_isWeakHomotopyEquivalence]
  refine forall_congr' fun E ↦ forall_congr' fun _ ↦ ?_
  have : SSet.IsWeakHomotopyEquivalence (mappingSpacePre (cofibrantReplacementπ.app X) E).right :=
    isWeakHomotopyEquivalence_mappingSpacePre_cofibrantReplacementπ X E
  have : SSet.IsWeakHomotopyEquivalence (mappingSpacePre (cofibrantReplacementπ.app Y) E).right :=
    isWeakHomotopyEquivalence_mappingSpacePre_cofibrantReplacementπ Y E
  exact (SSet.isWeakHomotopyEquivalence_iff_of_comm
    (mappingSpacePre_cofibrantReplacement_comm f E).symm).symm

/-- Every isomorphism of symmetric spectra is a stable homotopy equivalence. -/
instance isStableHomotopyEquivalence_of_isIso {X Y : SymmetricSpectrum} (f : X ⟶ Y) [IsIso f] :
    IsStableHomotopyEquivalence f where
  bijective_mapπ₀_cofibrantReplacement E _ := by
    let e : ((mappingSpace (cofibrantReplacement.obj Y)).obj E).right ≅
        ((mappingSpace (cofibrantReplacement.obj X)).obj E).right :=
      { hom := (mappingSpacePre (cofibrantReplacement.map f) E).right
        inv := (mappingSpacePre (cofibrantReplacement.map (inv f)) E).right
        hom_inv_id := by
          change (mappingSpacePre (cofibrantReplacement.map f) E ≫
            mappingSpacePre (cofibrantReplacement.map (inv f)) E).right = _
          rw [← mappingSpacePre_comp, ← cofibrantReplacement.map_comp, IsIso.inv_hom_id,
            cofibrantReplacement.map_id, mappingSpacePre_id]; rfl
        inv_hom_id := by
          change (mappingSpacePre (cofibrantReplacement.map (inv f)) E ≫
            mappingSpacePre (cofibrantReplacement.map f) E).right = _
          rw [← mappingSpacePre_comp, ← cofibrantReplacement.map_comp, IsIso.hom_inv_id,
            cofibrantReplacement.map_id, mappingSpacePre_id]; rfl }
    exact (SSet.π₀EquivOfIso e).bijective

/-- Every level trivial fibration of symmetric spectra is a stable homotopy equivalence. -/
theorem isStableHomotopyEquivalence_of_levelTrivialFibrations {X Y : SymmetricSpectrum}
    {p : X ⟶ Y} (hp : levelTrivialFibrations p) : IsStableHomotopyEquivalence p where
  bijective_mapπ₀_cofibrantReplacement E _ :=
    bijective_mapπ₀_mappingSpacePre_cofibrantReplacement_map_of_ltf hp E

private lemma mapπ₀_mappingSpacePre_cofibrantReplacement_comp {X Y Z : SymmetricSpectrum}
    (f : X ⟶ Y) (g : Y ⟶ Z) (E : SymmetricSpectrum) :
    SSet.mapπ₀ (mappingSpacePre (cofibrantReplacement.map (f ≫ g)) E).right =
      SSet.mapπ₀ (mappingSpacePre (cofibrantReplacement.map f) E).right ∘
        SSet.mapπ₀ (mappingSpacePre (cofibrantReplacement.map g) E).right := by
  rw [cofibrantReplacement.map_comp, mappingSpacePre_comp, Under.comp_right, mapπ₀_comp_eq]

/-- The composite of two stable homotopy equivalences is a stable homotopy equivalence. -/
instance isStableHomotopyEquivalence_comp {X Y Z : SymmetricSpectrum} (f : X ⟶ Y) (g : Y ⟶ Z)
    [hf : IsStableHomotopyEquivalence f] [hg : IsStableHomotopyEquivalence g] :
    IsStableHomotopyEquivalence (f ≫ g) where
  bijective_mapπ₀_cofibrantReplacement E _ := by
    rw [mapπ₀_mappingSpacePre_cofibrantReplacement_comp]
    exact (hf.bijective_mapπ₀_cofibrantReplacement E).comp
      (hg.bijective_mapπ₀_cofibrantReplacement E)

/-- Two-out-of-three (left factor): if `g` and `f ≫ g` are stable homotopy equivalences, then so
is `f`. -/
theorem isStableHomotopyEquivalence_of_comp_left {X Y Z : SymmetricSpectrum} (f : X ⟶ Y)
    (g : Y ⟶ Z) [hg : IsStableHomotopyEquivalence g] [hfg : IsStableHomotopyEquivalence (f ≫ g)] :
    IsStableHomotopyEquivalence f where
  bijective_mapπ₀_cofibrantReplacement E _ := by
    have h := hfg.bijective_mapπ₀_cofibrantReplacement E
    rw [mapπ₀_mappingSpacePre_cofibrantReplacement_comp] at h
    exact (Function.Bijective.of_comp_iff _ (hg.bijective_mapπ₀_cofibrantReplacement E)).1 h

/-- Two-out-of-three (right factor): if `f` and `f ≫ g` are stable homotopy equivalences, then so
is `g`. -/
theorem isStableHomotopyEquivalence_of_comp_right {X Y Z : SymmetricSpectrum} (f : X ⟶ Y)
    (g : Y ⟶ Z) [hf : IsStableHomotopyEquivalence f] [hfg : IsStableHomotopyEquivalence (f ≫ g)] :
    IsStableHomotopyEquivalence g where
  bijective_mapπ₀_cofibrantReplacement E _ := by
    have h := hfg.bijective_mapπ₀_cofibrantReplacement E
    rw [mapπ₀_mappingSpacePre_cofibrantReplacement_comp] at h
    exact (Function.Bijective.of_comp_iff' (hf.bijective_mapπ₀_cofibrantReplacement E) _).1 h

/-- `stableHomotopyEquivalences` contains identities and is closed under composition. -/
instance isMultiplicative_stableHomotopyEquivalences :
    stableHomotopyEquivalences.IsMultiplicative where
  id_mem _ := isStableHomotopyEquivalence_of_isIso _
  comp_mem f g hf hg :=
    @isStableHomotopyEquivalence_comp _ _ _ f g hf hg

/-- `stableHomotopyEquivalences` satisfies the two-out-of-three property. -/
instance hasTwoOutOfThreeProperty_stableHomotopyEquivalences :
    stableHomotopyEquivalences.HasTwoOutOfThreeProperty where
  comp_mem f g hf hg :=
    @isStableHomotopyEquivalence_comp _ _ _ f g hf hg
  of_postcomp f g hg hfg :=
    @isStableHomotopyEquivalence_of_comp_left _ _ _ f g hg hfg
  of_precomp f g hf hfg :=
    @isStableHomotopyEquivalence_of_comp_right _ _ _ f g hf hfg

/-! ### Fundamental stabilization theorem and strict separation from level equivalences -/

/-- Fundamental stabilization theorem: for every `n : ℕ` and simplicial set `A`, the stabilization
morphism `λ_{n, A₊} : F_{1+n}(S¹ ∧ A₊) ⟶ F_n(A₊)` is a stable homotopy equivalence. -/
instance isStableHomotopyEquivalence_freeStabilizationMap_addBasepoint (n : ℕ) (A : SSet.{0}) :
    IsStableHomotopyEquivalence (freeStabilizationMap n (PointedSSet.addBasepoint.obj A)) :=
  (isStableHomotopyEquivalence_iff_whe_of_cofibrant _).2 fun E hE ↦
    (isOmegaSpectrum_iff_freeStabilizationMap_addBasepoint E).1 hE n A

/-- Fundamental stabilization theorem (unit case): for every `n : ℕ`, the unit stabilization
morphism `λ_{n, S⁰} : F_{1+n}(S¹ ∧ S⁰) ⟶ F_n(S⁰)` is a stable homotopy equivalence. -/
instance isStableHomotopyEquivalence_freeStabilizationMap_unit (n : ℕ) :
    IsStableHomotopyEquivalence (freeStabilizationMap n (𝟙_ PointedSSet.{0})) :=
  (isStableHomotopyEquivalence_iff_whe_of_cofibrant _).2 fun E hE ↦
    (isOmegaSpectrum_iff_freeStabilizationMap_unit E).1 hE n

/-- Strict separation of stable homotopy equivalences from level equivalences: `λ_{0, S⁰}` is a
stable homotopy equivalence that is not a level equivalence. -/
theorem isStableHomotopyEquivalence_and_not_levelEquivalences_zero_unit :
    IsStableHomotopyEquivalence (freeStabilizationMap 0 (𝟙_ PointedSSet.{0})) ∧
      ¬ levelEquivalences (freeStabilizationMap 0 (𝟙_ PointedSSet.{0})) :=
  ⟨inferInstance, not_levelEquivalences_freeStabilizationMap_zero_unit⟩

end SymmetricSpectrum
end TauCeti
