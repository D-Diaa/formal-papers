/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Spectra.HomotopyCofibrancy
public import PaperLib.AlgebraicTopology.Spectra.LevelFibrancy
public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying

import PaperLib.AlgebraicTopology.Spectra.MappingFibration
import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.Fibration
import TauCeti.AlgebraicTopology.SimplicialSet.RealizationPiZero
import TauCeti.AlgebraicTopology.Spectra.Suspension

/-!
# `Ω`-Spectra, Stabilization Localness, and Separation Witnesses

This module defines `Ω`-spectra of symmetric spectra (extending `IsLevelFibrant`), establishes
their five equivalent characterizations (weak homotopy equivalence, simplicial homotopy equivalence,
underlying sequential `Ω`-prespectrum, unit stabilization localness, and general `A₊` stabilization
localness), proves permanence under simplicial cotensors `E^{A_+}`, shifts `sh_m(E)`, levelwise
pointed homotopy equivalences, and isomorphisms, and exhibits explicit `[Nontrivial]` separation
witnesses.

## Main declarations

* `SSet.exists_homotopy_inverse_of_bijective_mapπ₀_ihom_map`: Yoneda simplicial homotopy-equivalence
  upgrade for morphisms between Kan complexes inducing bijections on `π₀(Fun(A, -))`.
* `TauCeti.SequentialSpectrum.isOmegaPrespectrum_of_iso`,
  `TauCeti.SequentialSpectrum.isOmegaPrespectrum_iff_of_iso`: isomorphism invariance of sequential
  `Ω`-prespectra.
* `TauCeti.SymmetricSpectrum.IsOmegaSpectrum`, `TauCeti.SymmetricSpectrum.isOmegaSpectrum_iff`:
  `Ω`-spectra of symmetric spectra extending `IsLevelFibrant`.
* `TauCeti.SymmetricSpectrum.mappingSpacePre_freeStabilizationMap_comp_freeMappingSpaceIso`,
  `SymmetricSpectrum.mappingSpacePre_freeStabilizationMap_unit_comp_freeUnitMappingSpaceIso`,
  `TauCeti.SymmetricSpectrum.isWeakHomotopyEquivalence_mappingSpacePre_unit_iff`:
  intertwining of stabilization precomposition with adjoint structure maps on mapping spaces.
* `TauCeti.SymmetricSpectrum.weakEquivalence_adjointStructureMap_of_isOmegaSpectrum`,
  `TauCeti.SymmetricSpectrum.isOmegaSpectrum_tfae`,
  `TauCeti.SymmetricSpectrum.isOmegaSpectrum_iff_exists_homotopy_inverse`,
  `TauCeti.SymmetricSpectrum.isOmegaSpectrum_iff_toSequentialSpectrum`,
  `TauCeti.SymmetricSpectrum.isOmegaSpectrum_iff_freeStabilizationMap_unit`,
  `TauCeti.SymmetricSpectrum.isOmegaSpectrum_iff_freeStabilizationMap_addBasepoint`: five equivalent
  characterizations of `Ω`-spectra and geometric-realization weak equivalence of adjoint structure
  maps.
* `TauCeti.SymmetricSpectrum.isOmegaSpectrum_cotensor_addBasepoint`,
  `TauCeti.SymmetricSpectrum.isOmegaSpectrum_shift`,
  `TauCeti.SymmetricSpectrum.isOmegaSpectrum_iff_of_levelwise_homotopyEquivalence`,
  `TauCeti.SymmetricSpectrum.isOmegaSpectrum_iff_of_iso`: permanence of `Ω`-spectra under cotensors
  by `A₊`, shifts, levelwise pointed homotopy equivalences, and isomorphisms.
* `TauCeti.SymmetricSpectrum.codiscreteIntSpectrum`,
  `TauCeti.SymmetricSpectrum.isOmegaSpectrum_codiscreteIntSpectrum`,
  `TauCeti.SymmetricSpectrum.truncatedDiscreteIntSpectrum`,
  `TauCeti.SymmetricSpectrum.isLevelFibrant_truncatedDiscreteIntSpectrum`,
  `TauCeti.SymmetricSpectrum.kanComplex_truncatedDiscreteIntSpectrum_level`,
  `TauCeti.SymmetricSpectrum.not_isOmegaSpectrum_truncatedDiscreteIntSpectrum`: explicit symmetric
  spectra separating `Ω`-spectra from level-fibrant symmetric spectra.
* `TauCeti.SymmetricSpectrum.not_levelEquivalences_freeStabilizationMap_zero_unit`: the `0`-th unit
  stabilization morphism `F_1(S¹ ∧ S⁰) ⟶ F_0(S⁰)` is not a level equivalence.
-/

public section

universe u

open CategoryTheory CategoryTheory.ConcreteCategory MonoidalCategory Limits Opposite Simplicial
open HomotopicalAlgebra SSet.modelCategoryQuillen
open scoped DayFunctor MonoidalCategory.ExternalProduct

/-! ### Simplicial mapping-space Yoneda homotopy-equivalence upgrade -/

namespace SSet

open CategoryTheory.MonoidalClosed

/-- If `f : X ⟶ Y` is a morphism between Kan complexes such that postcomposition
`Fun(A, X) ⟶ Fun(A, Y)` induces a bijection on `π₀` for every simplicial set `A`, then `f` has a
two-sided simplicial homotopy inverse. -/
theorem exists_homotopy_inverse_of_bijective_mapπ₀_ihom_map {X Y : SSet.{u}}
    [KanComplex X] [KanComplex Y] (f : X ⟶ Y)
    (hf : ∀ A : SSet.{u}, Function.Bijective (mapπ₀ ((ihom A).map f))) :
    ∃ g : Y ⟶ X, Nonempty (Homotopy (f ≫ g) (𝟙 X)) ∧ Nonempty (Homotopy (g ≫ f) (𝟙 Y)) := by
  have hmap : ∀ (A : SSet.{u}) (u : A ⟶ X),
      mapπ₀ ((ihom A).map f) (π₀.mk ((ihomObj₀Equiv A X).symm u)) =
        π₀.mk ((ihomObj₀Equiv A Y).symm (u ≫ f)) := fun A u ↦ by
    rw [mapπ₀_mk]
    exact congrArg π₀.mk ((ihomObj₀Equiv A Y).injective (by simp))
  obtain ⟨c, hc⟩ := (hf Y).2 (π₀.mk ((ihomObj₀Equiv Y Y).symm (𝟙 Y)))
  obtain ⟨g, rfl⟩ := π₀_mk_ihomObj₀Equiv_symm_surjective Y X c
  rw [hmap Y g, π₀_mk_ihomObj₀Equiv_symm_eq_iff] at hc
  refine ⟨g, ?_, hc⟩
  rw [← π₀_mk_ihomObj₀Equiv_symm_eq_iff]
  apply (hf X).1
  rw [hmap X (f ≫ g), hmap X (𝟙 X), Category.id_comp, Category.assoc,
    π₀_mk_ihomObj₀Equiv_symm_eq_iff]
  obtain ⟨H⟩ := hc
  have H' := H.precomp f
  rw [Category.comp_id] at H'
  exact ⟨H'⟩

end SSet

namespace TauCeti

/-! ### Isomorphism invariance of sequential `Ω`-prespectra -/

namespace SequentialSpectrum

/-- Being a sequential `Ω`-prespectrum transfers along isomorphisms of sequential spectra. -/
theorem isOmegaPrespectrum_of_iso {X Y : SequentialSpectrum} (e : X ≅ Y) [X.IsOmegaPrespectrum] :
    Y.IsOmegaPrespectrum := by
  have : Y.IsLevelFibrant := isLevelFibrant_of_iso e
  refine { isWeakHomotopyEquivalence_adjointStructureMap := fun n ↦ ?_ }
  have hcomm := congrArg CommaMorphism.right
    (SequentialPrespectrum.adjointStructureMap_hom e.hom n)
  simp only [Under.comp_right] at hcomm
  let en : (X.level n).right ≅ (Y.level n).right :=
    PointedSSet.forgetBasepoint.mapIso
      ((SequentialPrespectrum.evaluation PointedSSet.circle n).mapIso e)
  let el : (PointedSSet.loops.obj (X.level (n + 1))).right ≅
      (PointedSSet.loops.obj (Y.level (n + 1))).right :=
    PointedSSet.forgetBasepoint.mapIso (PointedSSet.loops.mapIso
      ((SequentialPrespectrum.evaluation PointedSSet.circle (n + 1)).mapIso e))
  have : IsIso (e.hom.app n).right := en.isIso_hom
  have : IsIso ((ihom PointedSSet.circle).map (e.hom.app (n + 1))).right := el.isIso_hom
  have : SSet.IsWeakHomotopyEquivalence
      ((e.hom.app n).right ≫ (Y.adjointStructureMap n).right) := by
    rw [← hcomm]
    infer_instance
  exact SSet.IsWeakHomotopyEquivalence.of_precomp (e.hom.app n).right
    (Y.adjointStructureMap n).right

/-- Being a sequential `Ω`-prespectrum is invariant under isomorphism of sequential spectra. -/
theorem isOmegaPrespectrum_iff_of_iso {X Y : SequentialSpectrum} (e : X ≅ Y) :
    X.IsOmegaPrespectrum ↔ Y.IsOmegaPrespectrum :=
  ⟨fun _ ↦ isOmegaPrespectrum_of_iso e, fun _ ↦ isOmegaPrespectrum_of_iso e.symm⟩

end SequentialSpectrum

/-! ### Stabilization mapping-space intertwining -/

namespace SymmetricSpectrum

private lemma mod_tensorLeft_dayStructureMap_η (X : SymmetricSpectrum)
    (G : SymmetricSequence.{0}) (n : ℕ) :
    (α_ (SymmetricSequence.sphere.functor.obj (FiniteBijection.mk 1))
        (X.X.functor.obj (FiniteBijection.mk n))
        (G.functor.obj (FiniteBijection.mk 0))).hom ≫
      SymmetricSequence.sphere.functor.obj (FiniteBijection.mk 1) ◁
        (DayFunctor.η X.X G).app (FiniteBijection.mk n, FiniteBijection.mk 0) ≫
      ((Mod.tensorLeft X).obj G).dayStructureMap (FiniteBijection.mk 1) (FiniteBijection.mk n) =
    X.dayStructureMap (FiniteBijection.mk 1) (FiniteBijection.mk n) ▷
        G.functor.obj (FiniteBijection.mk 0) ≫
      (DayFunctor.η X.X G).app (FiniteBijection.mk (1 + n), FiniteBijection.mk 0) := by
  have h1 := DayFunctor.whiskerLeft_η_app_comp_η_app_comp_associator_inv_natTrans_app
    SymmetricSequence.sphere X.X G (FiniteBijection.mk 1) (FiniteBijection.mk n)
    (FiniteBijection.mk 0)
  have h2 : (DayFunctor.η (SymmetricSequence.sphere ⊗ X.X) G).app
        (FiniteBijection.mk 1 ⊗ FiniteBijection.mk n, FiniteBijection.mk 0) ≫
      (X.mod.smul ▷ G).natTrans.app
        ((FiniteBijection.mk 1 ⊗ FiniteBijection.mk n) ⊗ FiniteBijection.mk 0) =
    X.mod.smul.natTrans.app (FiniteBijection.mk 1 ⊗ FiniteBijection.mk n) ▷
        G.functor.obj (FiniteBijection.mk 0) ≫
      (DayFunctor.η X.X G).app
        (FiniteBijection.mk 1 ⊗ FiniteBijection.mk n, FiniteBijection.mk 0) :=
    DayFunctor.η_app_comp_whiskerRight_natTrans_app
      X.mod.smul G (FiniteBijection.mk 1 ⊗ FiniteBijection.mk n) (FiniteBijection.mk 0)
  have h3 : ((SymmetricSequence.sphere ⊗ X.X) ⊗ G).functor.map
      (α_ (FiniteBijection.mk 1) (FiniteBijection.mk n) (FiniteBijection.mk 0)).hom ≫
      (X.mod.smul ▷ G).natTrans.app
        ((FiniteBijection.mk 1 ⊗ FiniteBijection.mk n) ⊗ FiniteBijection.mk 0) =
      (X.mod.smul ▷ G).natTrans.app
        ((FiniteBijection.mk 1 ⊗ FiniteBijection.mk n) ⊗ FiniteBijection.mk 0) := by
    have ha : (α_ (FiniteBijection.mk 1) (FiniteBijection.mk n) (FiniteBijection.mk 0)).hom =
        𝟙 (FiniteBijection.mk (1 + n)) := by ext i; rfl
    have hm : ((SymmetricSequence.sphere ⊗ X.X) ⊗ G).functor.map
        (α_ (FiniteBijection.mk 1) (FiniteBijection.mk n) (FiniteBijection.mk 0)).hom = 𝟙 _ := by
      rw [ha]; exact ((SymmetricSequence.sphere ⊗ X.X) ⊗ G).functor.map_id _
    exact (congrArg (· ≫ _) hm).trans (Category.id_comp _)
  have hd1 : ((Mod.tensorLeft X).obj G).dayStructureMap
        (FiniteBijection.mk 1) (FiniteBijection.mk n) =
      (DayFunctor.η SymmetricSequence.sphere (X.X ⊗ G)).app
        (FiniteBijection.mk 1, FiniteBijection.mk n ⊗ FiniteBijection.mk 0) ≫
      (α_ SymmetricSequence.sphere X.X G).inv.natTrans.app
        (FiniteBijection.mk 1 ⊗ (FiniteBijection.mk n ⊗ FiniteBijection.mk 0)) ≫
      (X.mod.smul ▷ G).natTrans.app
        ((FiniteBijection.mk 1 ⊗ FiniteBijection.mk n) ⊗ FiniteBijection.mk 0) := by
    rw [Mod.dayStructureMap_def, Mod.tensorLeft_smul, DayFunctor.comp_natTrans, NatTrans.comp_app]
    rfl
  rw [hd1, Mod.dayStructureMap_def, comp_whiskerRight_assoc]
  have h1' := congrArg
    ((α_ (SymmetricSequence.sphere.functor.obj (FiniteBijection.mk 1))
        (X.X.functor.obj (FiniteBijection.mk n))
        (G.functor.obj (FiniteBijection.mk 0))).hom ≫ · ≫
      (X.mod.smul ▷ G).natTrans.app
        ((FiniteBijection.mk 1 ⊗ FiniteBijection.mk n) ⊗ FiniteBijection.mk 0)) h1
  simp only [Category.assoc, Iso.hom_inv_id_assoc] at h1'
  rw [h3, h2] at h1'
  exact h1'

private lemma levelSmash_dayStructureMap (X : SymmetricSpectrum) (L : PointedSSet.{0}) (n : ℕ) :
    PointedSSet.circle.smashPow (Fin 1) ◁ SymmetricSequence.tensorFreeZeroι X.X L n ≫
        ((levelSmash X).obj L).dayStructureMap (FiniteBijection.mk 1) (FiniteBijection.mk n) =
      (α_ (PointedSSet.circle.smashPow (Fin 1)) ((evaluation n).obj X) L).inv ≫
        X.dayStructureMap (FiniteBijection.mk 1) (FiniteBijection.mk n) ▷ L ≫
        SymmetricSequence.tensorFreeZeroι X.X L (1 + n) := by
  apply (cancel_epi (α_ (PointedSSet.circle.smashPow (Fin 1)) ((evaluation n).obj X) L).hom).1
  rw [Iso.hom_inv_id_assoc, SymmetricSequence.tensorFreeZeroι_def,
    SymmetricSequence.tensorFreeZeroι_def,
    SymmetricSequence.η_app_comp_map_rightUnitor X.X ((SymmetricSequence.free 0).obj L) n,
    SymmetricSequence.η_app_comp_map_rightUnitor X.X ((SymmetricSequence.free 0).obj L) (1 + n)]
  change (α_ (SymmetricSequence.sphere.functor.obj (FiniteBijection.mk 1))
        (X.X.functor.obj (FiniteBijection.mk n)) L).hom ≫
      SymmetricSequence.sphere.functor.obj (FiniteBijection.mk 1) ◁
        (X.X.functor.obj (FiniteBijection.mk n) ◁ SymmetricSequence.freeι 0 L ≫
          (DayFunctor.η X.X ((SymmetricSequence.free 0).obj L)).app
            (FiniteBijection.mk n, FiniteBijection.mk 0)) ≫
      ((Mod.tensorLeft X).obj ((SymmetricSequence.free 0).obj L)).dayStructureMap
        (FiniteBijection.mk 1) (FiniteBijection.mk n) =
    X.dayStructureMap (FiniteBijection.mk 1) (FiniteBijection.mk n) ▷ L ≫
      X.X.functor.obj (FiniteBijection.mk (1 + n)) ◁ SymmetricSequence.freeι 0 L ≫
        (DayFunctor.η X.X ((SymmetricSequence.free 0).obj L)).app
          (FiniteBijection.mk (1 + n), FiniteBijection.mk 0)
  rw [whiskerLeft_comp_assoc, ← associator_naturality_right_assoc,
    mod_tensorLeft_dayStructureMap_η X ((SymmetricSequence.free 0).obj L) n,
    whisker_exchange_assoc]
  rfl

private lemma levelSmash_smashPowStructureMap (X : SymmetricSpectrum) (L : PointedSSet.{0})
    (n : ℕ) :
    PointedSSet.circle ◁ SymmetricSequence.tensorFreeZeroι X.X L n ≫
        ((levelSmash X).obj L).smashPowStructureMap n =
      (α_ PointedSSet.circle ((evaluation n).obj X) L).inv ≫
        X.smashPowStructureMap n ▷ L ≫
        SymmetricSequence.tensorFreeZeroι X.X L (1 + n) := by
  rw [Mod.smashPowStructureMap_def, Mod.smashPowStructureMap_def,
    whisker_exchange_assoc, levelSmash_dayStructureMap,
    associator_inv_naturality_left_assoc, comp_whiskerRight_assoc]

private lemma uncurry_ihomUncurry_helper {C : Type*} [Category C] [MonoidalCategory C]
    [MonoidalClosed C] {X K L Z Z' : C} (u : L ⟶ (ihom K).obj Z) (v : Z ⟶ (ihom X).obj Z') :
    MonoidalClosed.uncurry (u ≫ (ihom K).map v ≫ (MonoidalClosed.ihomCurryIso X K Z').inv) =
      (α_ X K L).hom ≫ X ◁ MonoidalClosed.uncurry u ≫ MonoidalClosed.uncurry v := by
  rw [MonoidalClosed.ihomCurryIso_inv, ← Category.assoc u, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_ihomUncurry, associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc, ← MonoidalClosed.uncurry_eq (u ≫ (ihom K).map v),
    MonoidalClosed.uncurry_natural_right, whiskerLeft_comp_assoc, ← MonoidalClosed.uncurry_eq v]

/-- Under `freeMappingSpaceIso` and `MonoidalClosed.ihomCurryIso`, mapping-space precomposition
along `freeStabilizationMap n K` is postcomposition `(ihom K).map` with the adjoint structure map
`E.smashPowAdjointStructureMap n`. -/
@[reassoc]
theorem mappingSpacePre_freeStabilizationMap_comp_freeMappingSpaceIso
    (n : ℕ) (K : PointedSSet.{0}) (E : SymmetricSpectrum) :
    mappingSpacePre (freeStabilizationMap n K) E ≫
        (freeMappingSpaceIso (1 + n) (PointedSSet.circle ⊗ K) E).hom ≫
        (MonoidalClosed.ihomCurryIso PointedSSet.circle K ((evaluation (1 + n)).obj E)).hom =
      (freeMappingSpaceIso n K E).hom ≫ (ihom K).map (E.smashPowAdjointStructureMap n) := by
  rw [← Category.assoc, ← Iso.eq_comp_inv]
  suffices hY : ∀ (L : PointedSSet.{0}) (g : L ⟶ (mappingSpace ((free n).obj K)).obj E),
      g ≫ mappingSpacePre (freeStabilizationMap n K) E ≫
          (freeMappingSpaceIso (1 + n) (PointedSSet.circle ⊗ K) E).hom =
        g ≫ ((freeMappingSpaceIso n K E).hom ≫ (ihom K).map (E.smashPowAdjointStructureMap n)) ≫
          (MonoidalClosed.ihomCurryIso PointedSSet.circle K ((evaluation (1 + n)).obj E)).inv by
    simpa only [Category.id_comp] using hY _ (𝟙 _)
  intro L g
  apply MonoidalClosed.uncurry_injective
  have hlhs := uncurry_comp_mappingSpacePre_comp_freeMappingSpaceIso_hom (1 + n)
    (freeStabilizationMap n K) g
  have hstab : (freeEvaluationAdjunction (1 + n)).homEquiv (PointedSSet.circle ⊗ K)
      ((free n).obj K) (freeStabilizationMap n K) =
      PointedSSet.circle ◁ freeι n K ≫ ((free n).obj K).smashPowStructureMap n := by
    rw [Adjunction.homEquiv_unit, freeEvaluationAdjunction_unit_app, freeι_stabilizationMap]
  rw [hstab] at hlhs
  let ftilde := ((levelSmashMappingSpaceAdjunction ((free n).obj K)).homEquiv L E).symm g
  have hrhs : MonoidalClosed.uncurry
      (g ≫ ((freeMappingSpaceIso n K E).hom ≫ (ihom K).map (E.smashPowAdjointStructureMap n)) ≫
        (MonoidalClosed.ihomCurryIso PointedSSet.circle K ((evaluation (1 + n)).obj E)).inv) =
      (α_ PointedSSet.circle K L).hom ≫
        PointedSSet.circle ◁ (freeι n K ▷ L ≫
          SymmetricSequence.tensorFreeZeroι ((free n).obj K).X L n ≫
          (evaluation n).map ftilde) ≫ E.smashPowStructureMap n := by
    rw [← Category.assoc g, ← Category.assoc g, Category.assoc _ (ihom K |>.map _),
      uncurry_ihomUncurry_helper (g ≫ (freeMappingSpaceIso n K E).hom)
        (E.smashPowAdjointStructureMap n),
      uncurry_comp_freeMappingSpaceIso_hom, Mod.uncurry_smashPowAdjointStructureMap]
  rw [hlhs, hrhs]
  simp only [whiskerLeft_comp, comp_whiskerRight_assoc, Category.assoc]
  have hmid : (PointedSSet.circle ◁ freeι n K) ▷ L =
      (α_ PointedSSet.circle K L).hom ≫ PointedSSet.circle ◁ (freeι n K ▷ L) ≫
        (α_ PointedSSet.circle ((evaluation n).obj ((free n).obj K)) L).inv :=
    (Iso.eq_comp_inv _).2 (associator_naturality_middle PointedSSet.circle (freeι n K) L)
  rw [reassoc_of% hmid]
  refine congrArg ((α_ PointedSSet.circle K L).hom ≫ PointedSSet.circle ◁ (freeι n K ▷ L) ≫ ·) ?_
  have hnat : ((levelSmash ((free n).obj K)).obj L).smashPowStructureMap n ≫
      (evaluation (1 + n)).map ftilde =
      PointedSSet.circle ◁ (evaluation n).map ftilde ≫ E.smashPowStructureMap n :=
    ((levelSmash ((free n).obj K)).obj L).smashPowStructureMap_hom ftilde n
  have hlsm : PointedSSet.circle ◁ SymmetricSequence.tensorFreeZeroι ((free n).obj K).X L n ≫
      ((levelSmash ((free n).obj K)).obj L).smashPowStructureMap n ≫
        (evaluation (1 + n)).map ftilde =
      (α_ PointedSSet.circle ((evaluation n).obj ((free n).obj K)) L).inv ≫
        ((free n).obj K).smashPowStructureMap n ▷ L ≫
          SymmetricSequence.tensorFreeZeroι ((free n).obj K).X L (1 + n) ≫
            (evaluation (1 + n)).map ftilde := by
    simpa only [Category.assoc] using
      congrArg (· ≫ (evaluation (1 + n)).map ftilde)
        (levelSmash_smashPowStructureMap ((free n).obj K) L n)
  exact hlsm.symm.trans (by rw [hnat])

/-- Specializing `mappingSpacePre_freeStabilizationMap_comp_freeMappingSpaceIso` to `K = S⁰`
identifies mapping-space precomposition along `freeStabilizationMap n (𝟙_ PointedSSet)` with
`E.smashPowAdjointStructureMap n` under `freeUnitMappingSpaceIso` and `(ρ_ S¹).inv`. -/
@[reassoc]
theorem mappingSpacePre_freeStabilizationMap_unit_comp_freeUnitMappingSpaceIso
    (n : ℕ) (E : SymmetricSpectrum) :
    mappingSpacePre (freeStabilizationMap n (𝟙_ PointedSSet.{0})) E ≫
        (freeMappingSpaceIso (1 + n) (PointedSSet.circle ⊗ 𝟙_ PointedSSet.{0}) E).hom ≫
        (MonoidalClosed.pre (ρ_ PointedSSet.circle).inv).app ((evaluation (1 + n)).obj E) =
      (freeUnitMappingSpaceIso n E).hom ≫ E.smashPowAdjointStructureMap n := by
  let L1 := (ihom PointedSSet.circle).obj ((evaluation (1 + n)).obj E)
  have h1 := congrArg (· ≫ (MonoidalClosed.unitIsoSelf (X := L1)).hom)
    (mappingSpacePre_freeStabilizationMap_comp_freeMappingSpaceIso n (𝟙_ PointedSSet.{0}) E)
  have hrhs : ((freeMappingSpaceIso n (𝟙_ PointedSSet.{0}) E).hom ≫
        (ihom (𝟙_ PointedSSet.{0})).map (E.smashPowAdjointStructureMap n)) ≫
      (MonoidalClosed.unitIsoSelf (X := L1)).hom =
      (freeUnitMappingSpaceIso n E).hom ≫ E.smashPowAdjointStructureMap n := by
    rw [Category.assoc, freeUnitMappingSpaceIso_hom, Category.assoc]
    exact congrArg _ (MonoidalClosed.unitNatIso.inv.naturality (E.smashPowAdjointStructureMap n))
  have hcur : (MonoidalClosed.ihomCurryIso PointedSSet.circle (𝟙_ PointedSSet.{0})
        ((evaluation (1 + n)).obj E)).hom ≫
      (MonoidalClosed.unitIsoSelf (X := L1)).hom =
      (MonoidalClosed.pre (ρ_ PointedSSet.circle).inv).app ((evaluation (1 + n)).obj E) := by
    apply MonoidalClosed.uncurry_injective
    have hunit : (MonoidalClosed.unitIsoSelf (X := L1)).hom =
        (λ_ ((ihom (𝟙_ PointedSSet.{0})).obj L1)).inv ≫ (ihom.ev (𝟙_ PointedSSet.{0})).app L1 := by
      change (conjugateEquiv (ihom.adjunction (𝟙_ PointedSSet.{0})) Adjunction.id
        (leftUnitorNatIso PointedSSet.{0}).inv).app L1 = _
      rw [conjugateEquiv_adjunction_id]; rfl
    rw [MonoidalClosed.uncurry_pre, MonoidalClosed.ihomCurryIso_hom, MonoidalClosed.ihomCurry,
      hunit, leftUnitor_inv_naturality_assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    let M1 := (ihom (PointedSSet.circle ⊗ 𝟙_ PointedSSet.{0})).obj ((evaluation (1 + n)).obj E)
    have hcoh : PointedSSet.circle ◁ (λ_ M1).inv ≫
        (α_ PointedSSet.circle (𝟙_ PointedSSet.{0}) M1).inv =
        (ρ_ PointedSSet.circle).inv ▷ M1 := by monoidal
    rw [reassoc_of% hcoh]
  calc
    mappingSpacePre (freeStabilizationMap n (𝟙_ PointedSSet.{0})) E ≫
        (freeMappingSpaceIso (1 + n) (PointedSSet.circle ⊗ 𝟙_ PointedSSet.{0}) E).hom ≫
        (MonoidalClosed.pre (ρ_ PointedSSet.circle).inv).app ((evaluation (1 + n)).obj E)
      = (mappingSpacePre (freeStabilizationMap n (𝟙_ PointedSSet.{0})) E ≫
          (freeMappingSpaceIso (1 + n) (PointedSSet.circle ⊗ 𝟙_ PointedSSet.{0}) E).hom ≫
          (MonoidalClosed.ihomCurryIso PointedSSet.circle (𝟙_ PointedSSet.{0})
            ((evaluation (1 + n)).obj E)).hom) ≫
        (MonoidalClosed.unitIsoSelf (X := L1)).hom := by
      rw [← hcur, Category.assoc, Category.assoc]
    _ = (freeUnitMappingSpaceIso n E).hom ≫ E.smashPowAdjointStructureMap n := h1.trans hrhs

/-! ### `Ω`-spectra, equivalent characterizations, and permanence -/

/-- A symmetric spectrum `E` is an *`Ω`-spectrum* if it is level fibrant and every adjoint
structure morphism `E_n ⟶ Ω E_{1+n}` is a weak homotopy equivalence on underlying simplicial
sets. -/
class IsOmegaSpectrum (E : SymmetricSpectrum) : Prop extends E.IsLevelFibrant where
  /-- Every adjoint structure morphism `E_n ⟶ Ω E_{1+n}` is a weak homotopy equivalence on
  underlying simplicial sets. -/
  isWeakHomotopyEquivalence_adjointStructureMap (n : ℕ) :
    SSet.IsWeakHomotopyEquivalence (E.smashPowAdjointStructureMap n).right

attribute [instance] IsOmegaSpectrum.isWeakHomotopyEquivalence_adjointStructureMap

/-- Characterization of `IsOmegaSpectrum E` by level fibrancy and adjoint structure weak homotopy
equivalences. -/
@[simp, grind =]
lemma isOmegaSpectrum_iff (E : SymmetricSpectrum) :
    E.IsOmegaSpectrum ↔
      E.IsLevelFibrant ∧
        ∀ n : ℕ, SSet.IsWeakHomotopyEquivalence (E.smashPowAdjointStructureMap n).right :=
  ⟨fun h ↦ ⟨h.toIsLevelFibrant, h.isWeakHomotopyEquivalence_adjointStructureMap⟩,
    fun ⟨h₁, h₂⟩ ↦
      { toIsLevelFibrant := h₁
        isWeakHomotopyEquivalence_adjointStructureMap := h₂ }⟩

private instance isIso_right_of_isIso {X Y : PointedSSet.{u}} (f : X ⟶ Y) [IsIso f] :
    IsIso f.right :=
  (PointedSSet.forgetBasepoint.mapIso (asIso f)).isIso_hom

private noncomputable def ihomDeltaZeroNatIso : ihom (Δ[0] : SSet.{u}) ≅ 𝟭 SSet.{u} :=
  let e : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
    SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  { hom := MonoidalClosed.pre e.inv ≫ MonoidalClosed.unitNatIso.inv
    inv := MonoidalClosed.unitNatIso.hom ≫ MonoidalClosed.pre e.hom
    hom_inv_id := by
      rw [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalClosed.pre_map, Iso.hom_inv_id,
        MonoidalClosed.pre_id]
    inv_hom_id := by
      rw [Category.assoc, ← Category.assoc (MonoidalClosed.pre e.hom), ← MonoidalClosed.pre_map,
        Iso.inv_hom_id, MonoidalClosed.pre_id, Category.id_comp, Iso.hom_inv_id] }

private noncomputable def ihomMapHomotopy (A : SSet.{u}) {X Y : SSet.{u}} {f g : X ⟶ Y}
    (H : SSet.Homotopy f g) : SSet.Homotopy ((ihom A).map f) ((ihom A).map g) := by
  have h : ∀ u : X ⟶ Y, MonoidalClosed.curry ((ihom.ev A).app X ≫ u) = (ihom A).map u := fun u ↦ by
    rw [← MonoidalClosed.uncurry_id_eq_ev, MonoidalClosed.curry_natural_right,
      MonoidalClosed.curry_uncurry, Category.id_comp]
  simpa only [h] using (H.precomp ((ihom.ev A).app X)).curry

private lemma isWeakHomotopyEquivalence_ihom_map_of_homotopy (A : SSet.{u}) {X Y : SSet.{u}}
    {f : X ⟶ Y} {g : Y ⟶ X}
    (H₁ : SSet.Homotopy (f ≫ g) (𝟙 X)) (H₂ : SSet.Homotopy (g ≫ f) (𝟙 Y)) :
    SSet.IsWeakHomotopyEquivalence ((ihom A).map f) := by
  have h₁ := ihomMapHomotopy A H₁
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h₁
  have h₂ := ihomMapHomotopy A H₂
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h₂
  exact SSet.IsWeakHomotopyEquivalence.of_homotopy ((ihom A).map f) h₁ h₂

private lemma mappingSpacePre_freeStabilizationMap_addBasepoint_right_comp
    (n : ℕ) (A : SSet.{0}) (E : SymmetricSpectrum) :
    (mappingSpacePre (freeStabilizationMap n (PointedSSet.addBasepoint.obj A)) E).right ≫
        ((freeMappingSpaceIso (1 + n)
          (PointedSSet.circle ⊗ PointedSSet.addBasepoint.obj A) E).hom.right ≫
        (MonoidalClosed.ihomCurryIso PointedSSet.circle (PointedSSet.addBasepoint.obj A)
          ((evaluation (1 + n)).obj E)).hom.right ≫
        (PointedSSet.ihomAddBasepointRightIso A
          ((ihom PointedSSet.circle).obj ((evaluation (1 + n)).obj E))).hom) =
      ((freeMappingSpaceIso n (PointedSSet.addBasepoint.obj A) E).hom.right ≫
          (PointedSSet.ihomAddBasepointRightIso A ((evaluation n).obj E)).hom) ≫
        (ihom A).map (E.smashPowAdjointStructureMap n).right := by
  have h1 := congrArg CommaMorphism.right
    (mappingSpacePre_freeStabilizationMap_comp_freeMappingSpaceIso n
      (PointedSSet.addBasepoint.obj A) E)
  simp only [Under.comp_right] at h1
  calc
    _ = ((mappingSpacePre (freeStabilizationMap n (PointedSSet.addBasepoint.obj A)) E).right ≫
          (freeMappingSpaceIso (1 + n)
            (PointedSSet.circle ⊗ PointedSSet.addBasepoint.obj A) E).hom.right ≫
          (MonoidalClosed.ihomCurryIso PointedSSet.circle (PointedSSet.addBasepoint.obj A)
            ((evaluation (1 + n)).obj E)).hom.right) ≫
          (PointedSSet.ihomAddBasepointRightIso A
            ((ihom PointedSSet.circle).obj ((evaluation (1 + n)).obj E))).hom := by
        simp only [Category.assoc]
    _ = ((freeMappingSpaceIso n (PointedSSet.addBasepoint.obj A) E).hom.right ≫
          ((ihom (PointedSSet.addBasepoint.obj A)).map (E.smashPowAdjointStructureMap n)).right) ≫
          (PointedSSet.ihomAddBasepointRightIso A
            ((ihom PointedSSet.circle).obj ((evaluation (1 + n)).obj E))).hom := by
        rw [h1]
    _ = _ := by
        rw [Category.assoc, PointedSSet.ihomAddBasepointRightIso_hom_naturality_right,
          Category.assoc]

private lemma isWeakHomotopyEquivalence_ihom_addBasepoint_map_iff (A : SSet.{u})
    {X Y : PointedSSet.{u}} (f : X ⟶ Y) :
    SSet.IsWeakHomotopyEquivalence ((ihom (PointedSSet.addBasepoint.obj A)).map f).right ↔
      SSet.IsWeakHomotopyEquivalence ((ihom A).map f.right) :=
  SSet.isWeakHomotopyEquivalence_iff_of_comm
    (PointedSSet.ihomAddBasepointRightIso_hom_naturality_right A f)

private lemma isWeakHomotopyEquivalence_mappingSpacePre_addBasepoint_iff
    (n : ℕ) (A : SSet.{0}) (E : SymmetricSpectrum) :
    SSet.IsWeakHomotopyEquivalence
        (mappingSpacePre (freeStabilizationMap n (PointedSSet.addBasepoint.obj A)) E).right ↔
      SSet.IsWeakHomotopyEquivalence ((ihom A).map (E.smashPowAdjointStructureMap n).right) :=
  SSet.isWeakHomotopyEquivalence_iff_of_comm
    (mappingSpacePre_freeStabilizationMap_addBasepoint_right_comp n A E)

/-- Precomposition along the unit stabilization map `λ_{n, S⁰}` is a weak homotopy equivalence on
underlying simplicial sets if and only if the `n`-th adjoint structure map
`E.smashPowAdjointStructureMap n` is. -/
theorem isWeakHomotopyEquivalence_mappingSpacePre_unit_iff
    (n : ℕ) (E : SymmetricSpectrum) :
    SSet.IsWeakHomotopyEquivalence
        (mappingSpacePre (freeStabilizationMap n (𝟙_ PointedSSet.{0})) E).right ↔
      SSet.IsWeakHomotopyEquivalence (E.smashPowAdjointStructureMap n).right := by
  have : IsIso ((MonoidalClosed.pre (ρ_ PointedSSet.circle).inv).app
      ((evaluation (1 + n)).obj E)) :=
    ⟨(MonoidalClosed.pre (ρ_ PointedSSet.circle).hom).app ((evaluation (1 + n)).obj E),
      by rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.hom_inv_id, MonoidalClosed.pre_id,
          NatTrans.id_app],
      by rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.inv_hom_id, MonoidalClosed.pre_id,
          NatTrans.id_app]⟩
  have hcomm := congrArg CommaMorphism.right
    (mappingSpacePre_freeStabilizationMap_unit_comp_freeUnitMappingSpaceIso n E)
  simp only [Under.comp_right] at hcomm
  exact SSet.isWeakHomotopyEquivalence_iff_of_comm hcomm

private lemma isWeakHomotopyEquivalence_adjointStructureMap_iff_toSequentialSpectrum
    (E : SymmetricSpectrum) (n : ℕ) :
    SSet.IsWeakHomotopyEquivalence (E.smashPowAdjointStructureMap n).right ↔
      SSet.IsWeakHomotopyEquivalence ((toSequentialSpectrum.obj E).adjointStructureMap n).right :=
  SSet.isWeakHomotopyEquivalence_iff_of_comm <|
    show (E.smashPowAdjointStructureMap n).right ≫
        ((ihom PointedSSet.circle).map (E.X.functor.map (FiniteBijection.oneAddIso n).hom)).right =
        𝟙 _ ≫ ((toSequentialSpectrum.obj E).adjointStructureMap n).right by
      rw [Category.id_comp]
      exact (congrArg CommaMorphism.right (toSequentialSpectrum_adjointStructureMap E n)).symm

/-- Every adjoint structure morphism of an `Ω`-spectrum is a geometric-realization weak
equivalence on underlying simplicial sets. -/
theorem weakEquivalence_adjointStructureMap_of_isOmegaSpectrum (E : SymmetricSpectrum)
    [hE : E.IsOmegaSpectrum] (n : ℕ) :
    WeakEquivalence (E.smashPowAdjointStructureMap n).right := by
  have : SSet.KanComplex ((ihom PointedSSet.circle).obj ((evaluation (1 + n)).obj E)).right :=
    PointedSSet.kanComplex_ihom PointedSSet.circle ((evaluation (1 + n)).obj E)
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := (SSet.isWeakHomotopyEquivalence_iff_exists_homotopy_inverse
    (E.smashPowAdjointStructureMap n).right).1 (hE.isWeakHomotopyEquivalence_adjointStructureMap n)
  exact SSet.modelCategoryQuillen.weakEquivalence_of_homotopyEquiv
    (E.smashPowAdjointStructureMap n).right g H₁ H₂

private lemma isOmegaSpectrum_iff_toSequentialSpectrum_unconditional (E : SymmetricSpectrum) :
    E.IsOmegaSpectrum ↔ (toSequentialSpectrum.obj E).IsOmegaPrespectrum := by
  rw [isOmegaSpectrum_iff, SequentialSpectrum.isOmegaPrespectrum_iff]
  exact and_congr (isLevelFibrant_iff_toSequentialSpectrum E)
    (forall_congr' (isWeakHomotopyEquivalence_adjointStructureMap_iff_toSequentialSpectrum E))

/-- For a level-fibrant symmetric spectrum `E`, being an `Ω`-spectrum is equivalent to its
underlying sequential spectrum `toSequentialSpectrum.obj E` being a sequential
`Ω`-prespectrum. -/
theorem isOmegaSpectrum_iff_toSequentialSpectrum (E : SymmetricSpectrum) [hE : E.IsLevelFibrant] :
    E.IsOmegaSpectrum ↔ (toSequentialSpectrum.obj E).IsOmegaPrespectrum := by
  rw [isOmegaSpectrum_iff, SequentialSpectrum.isOmegaPrespectrum_iff]
  exact ⟨fun h ↦ ⟨isLevelFibrant_toSequentialSpectrum E, fun n ↦
      (isWeakHomotopyEquivalence_adjointStructureMap_iff_toSequentialSpectrum E n).1 (h.2 n)⟩,
    fun h ↦ ⟨hE, fun n ↦
      (isWeakHomotopyEquivalence_adjointStructureMap_iff_toSequentialSpectrum E n).2 (h.2 n)⟩⟩

/-- For a level-fibrant symmetric spectrum `E`, being an `Ω`-spectrum is equivalent to every
adjoint structure morphism admitting a two-sided unpointed simplicial homotopy inverse. -/
theorem isOmegaSpectrum_iff_exists_homotopy_inverse (E : SymmetricSpectrum)
    [hE : E.IsLevelFibrant] :
    E.IsOmegaSpectrum ↔
      ∀ n : ℕ, ∃ g : ((ihom PointedSSet.circle).obj ((evaluation (1 + n)).obj E)).right ⟶
          ((evaluation n).obj E).right,
        Nonempty (SSet.Homotopy ((E.smashPowAdjointStructureMap n).right ≫ g) (𝟙 _)) ∧
        Nonempty (SSet.Homotopy (g ≫ (E.smashPowAdjointStructureMap n).right) (𝟙 _)) := by
  rw [isOmegaSpectrum_iff]
  refine ⟨fun h n ↦ ?_, fun h ↦ ⟨hE, fun n ↦ ?_⟩⟩
  · have : SSet.KanComplex ((ihom PointedSSet.circle).obj ((evaluation (1 + n)).obj E)).right :=
      PointedSSet.kanComplex_ihom PointedSSet.circle ((evaluation (1 + n)).obj E)
    exact (SSet.isWeakHomotopyEquivalence_iff_exists_homotopy_inverse _).1 (h.2 n)
  · have : SSet.KanComplex ((ihom PointedSSet.circle).obj ((evaluation (1 + n)).obj E)).right :=
      PointedSSet.kanComplex_ihom PointedSSet.circle ((evaluation (1 + n)).obj E)
    exact (SSet.isWeakHomotopyEquivalence_iff_exists_homotopy_inverse _).2 (h n)

/-- For a level-fibrant symmetric spectrum `E`, being an `Ω`-spectrum is equivalent to
precomposition along every unit stabilization map `λ_{n, S⁰}` being a weak homotopy equivalence on
underlying simplicial sets. -/
theorem isOmegaSpectrum_iff_freeStabilizationMap_unit (E : SymmetricSpectrum)
    [hE : E.IsLevelFibrant] :
    E.IsOmegaSpectrum ↔
      ∀ n : ℕ, SSet.IsWeakHomotopyEquivalence
        (mappingSpacePre (freeStabilizationMap n (𝟙_ PointedSSet.{0})) E).right := by
  rw [isOmegaSpectrum_iff]
  exact ⟨fun h n ↦ (isWeakHomotopyEquivalence_mappingSpacePre_unit_iff n E).2 (h.2 n),
    fun h ↦ ⟨hE, fun n ↦ (isWeakHomotopyEquivalence_mappingSpacePre_unit_iff n E).1 (h n)⟩⟩

/-- For a level-fibrant symmetric spectrum `E`, being an `Ω`-spectrum is equivalent to
precomposition along every stabilization map `λ_{n, A₊}` (`n : ℕ`, `A : SSet`) being a weak
homotopy equivalence on underlying simplicial sets. -/
theorem isOmegaSpectrum_iff_freeStabilizationMap_addBasepoint (E : SymmetricSpectrum)
    [hE : E.IsLevelFibrant] :
    E.IsOmegaSpectrum ↔
      ∀ (n : ℕ) (A : SSet.{0}), SSet.IsWeakHomotopyEquivalence
        (mappingSpacePre (freeStabilizationMap n (PointedSSet.addBasepoint.obj A)) E).right := by
  constructor
  · intro h n A
    obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := (isOmegaSpectrum_iff_exists_homotopy_inverse E).1 h n
    exact (isWeakHomotopyEquivalence_mappingSpacePre_addBasepoint_iff n A E).2
      (isWeakHomotopyEquivalence_ihom_map_of_homotopy A H₁ H₂)
  · intro h
    rw [isOmegaSpectrum_iff]
    refine ⟨hE, fun n ↦ ?_⟩
    have h0 := (isWeakHomotopyEquivalence_mappingSpacePre_addBasepoint_iff n
      (Δ[0] : SSet.{0}) E).1 (h n Δ[0])
    exact (SSet.isWeakHomotopyEquivalence_iff_of_comm
      (ihomDeltaZeroNatIso.hom.naturality (E.smashPowAdjointStructureMap n).right)).1 h0

/-- Five equivalent characterizations of `Ω`-spectra for a level-fibrant symmetric spectrum `E`. -/
theorem isOmegaSpectrum_tfae (E : SymmetricSpectrum) [E.IsLevelFibrant] :
    List.TFAE
      [ E.IsOmegaSpectrum,
        ∀ n : ℕ, ∃ g : ((ihom PointedSSet.circle).obj ((evaluation (1 + n)).obj E)).right ⟶
            ((evaluation n).obj E).right,
          Nonempty (SSet.Homotopy ((E.smashPowAdjointStructureMap n).right ≫ g) (𝟙 _)) ∧
          Nonempty (SSet.Homotopy (g ≫ (E.smashPowAdjointStructureMap n).right) (𝟙 _)),
        (toSequentialSpectrum.obj E).IsOmegaPrespectrum,
        ∀ n : ℕ, SSet.IsWeakHomotopyEquivalence
          (mappingSpacePre (freeStabilizationMap n (𝟙_ PointedSSet.{0})) E).right,
        ∀ (n : ℕ) (A : SSet.{0}), SSet.IsWeakHomotopyEquivalence
          (mappingSpacePre (freeStabilizationMap n
            (PointedSSet.addBasepoint.obj A)) E).right ] := by
  tfae_have 1 ↔ 2 := isOmegaSpectrum_iff_exists_homotopy_inverse E
  tfae_have 1 ↔ 3 := isOmegaSpectrum_iff_toSequentialSpectrum E
  tfae_have 1 ↔ 4 := isOmegaSpectrum_iff_freeStabilizationMap_unit E
  tfae_have 1 ↔ 5 := isOmegaSpectrum_iff_freeStabilizationMap_addBasepoint E
  tfae_finish

/-- If `E` is an `Ω`-spectrum and `A` is any simplicial set, then the simplicial cotensor
`E^{A_+}` is again an `Ω`-spectrum. -/
instance isOmegaSpectrum_cotensor_addBasepoint (A : SSet.{0}) (E : SymmetricSpectrum)
    [hE : E.IsOmegaSpectrum] :
    ((cotensor (PointedSSet.addBasepoint.obj A)).obj E).IsOmegaSpectrum where
  isWeakHomotopyEquivalence_adjointStructureMap n := by
    let K := PointedSSet.addBasepoint.obj A
    have hcomm :
        (((cotensor K).obj E).smashPowAdjointStructureMap n).right ≫
            (((ihom PointedSSet.circle).map (cotensorLevelIso K E (1 + n)).hom).right ≫
              (PointedSSet.ihomSwapIso PointedSSet.circle K
                ((evaluation (1 + n)).obj E)).hom.right) =
          (cotensorLevelIso K E n).hom.right ≫
            ((ihom K).map (E.smashPowAdjointStructureMap n)).right :=
      congrArg CommaMorphism.right (cotensor_smashPowAdjointStructureMap K E n)
    rw [SSet.isWeakHomotopyEquivalence_iff_of_comm hcomm,
      isWeakHomotopyEquivalence_ihom_addBasepoint_map_iff]
    obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := (isOmegaSpectrum_iff_exists_homotopy_inverse E).1 hE n
    exact isWeakHomotopyEquivalence_ihom_map_of_homotopy A H₁ H₂

/-- If `E` is an `Ω`-spectrum, then the `m`-fold shift spectrum `(shift m).obj E` is again an
`Ω`-spectrum for every `m : ℕ`. -/
instance isOmegaSpectrum_shift (m : ℕ) (E : SymmetricSpectrum) [hE : E.IsOmegaSpectrum] :
    ((shift m).obj E).IsOmegaSpectrum where
  isWeakHomotopyEquivalence_adjointStructureMap n := by
    have := hE.isWeakHomotopyEquivalence_adjointStructureMap (m + n)
    have hcomm :
        (((shift m).obj E).smashPowAdjointStructureMap n).right ≫
            ((ihom PointedSSet.circle).map (shiftLevelIso m E (1 + n)).hom).right =
          (shiftLevelIso m E n).hom.right ≫
            ((E.smashPowAdjointStructureMap (m + n)).right ≫
              ((ihom PointedSSet.circle).map
                (E.X.functor.map (FiniteBijection.blockTransposition 1 m n).hom)).right) :=
      congrArg CommaMorphism.right (shift_smashPowAdjointStructureMap m E n)
    exact (SSet.isWeakHomotopyEquivalence_iff_of_comm hcomm).2 inferInstance

/-- If `f : E ⟶ F` is a morphism between level-fibrant symmetric spectra whose level maps `f_n`
are pointed simplicial homotopy equivalences for all `n : ℕ`, then `E` is an `Ω`-spectrum if and
only if `F` is an `Ω`-spectrum. -/
theorem isOmegaSpectrum_iff_of_levelwise_homotopyEquivalence {E F : SymmetricSpectrum}
    [hE : E.IsLevelFibrant] [hF : F.IsLevelFibrant] (f : E ⟶ F)
    (hf : ∀ n, PointedSSet.IsHomotopyEquivalence ((evaluation n).map f)) :
    E.IsOmegaSpectrum ↔ F.IsOmegaSpectrum := by
  have hiff : ∀ n : ℕ,
      SSet.IsWeakHomotopyEquivalence (E.smashPowAdjointStructureMap n).right ↔
        SSet.IsWeakHomotopyEquivalence (F.smashPowAdjointStructureMap n).right := fun n ↦ by
    have : SSet.IsWeakHomotopyEquivalence ((evaluation n).map f).right :=
      PointedSSet.IsHomotopyEquivalence.isWeakHomotopyEquivalence_right (hf n)
    have : SSet.IsWeakHomotopyEquivalence
        ((ihom PointedSSet.circle).map ((evaluation (1 + n)).map f)).right :=
      PointedSSet.IsHomotopyEquivalence.isWeakHomotopyEquivalence_right
        (PointedSSet.IsHomotopyEquivalence.ihom_map PointedSSet.circle (hf (1 + n)))
    have hcomm := congrArg CommaMorphism.right (Mod.smashPowAdjointStructureMap_hom f n)
    simp only [Under.comp_right] at hcomm
    exact SSet.isWeakHomotopyEquivalence_iff_of_comm hcomm
  rw [isOmegaSpectrum_iff, isOmegaSpectrum_iff]
  exact ⟨fun h ↦ ⟨hF, fun n ↦ (hiff n).1 (h.2 n)⟩, fun h ↦ ⟨hE, fun n ↦ (hiff n).2 (h.2 n)⟩⟩

/-- Being an `Ω`-spectrum is invariant under isomorphism of symmetric spectra. -/
theorem isOmegaSpectrum_iff_of_iso {E F : SymmetricSpectrum} (e : E ≅ F) :
    E.IsOmegaSpectrum ↔ F.IsOmegaSpectrum :=
  (isOmegaSpectrum_iff_toSequentialSpectrum_unconditional E).trans
    ((SequentialSpectrum.isOmegaPrespectrum_iff_of_iso (toSequentialSpectrum.mapIso e)).trans
      (isOmegaSpectrum_iff_toSequentialSpectrum_unconditional F).symm)

/-! ### Explicit separation spectra -/

private lemma trivialActionFunctor_smashPowStructureMap (G : SymmetricSequence.{0}) (n : ℕ) :
    (trivialActionFunctor.obj G).smashPowStructureMap n =
      SequentialPrespectrum.isTerminalBasepoint.from _ ≫ Under.mkIdInitial.to _ := by
  let P0 : PointedSSet.{0} := Under.mk (𝟙 (Δ[0] : SSet.{0}))
  let Gn := G.functor.obj (FiniteBijection.mk n)
  let G1n := G.functor.obj (FiniteBijection.mk (1 + n))
  let hinitT := IsInitial.isInitialObj (tensorRight Gn) _ (isInitialSmashPowBasepointSucc 0)
  have hz : IsZero (P0.smashPow (Fin 1) ⊗ Gn) :=
    PointedSSet.isZero_of_isInitial hinitT
  have hd : (trivialActionFunctor.obj G).dayStructureMap
        (FiniteBijection.mk 1) (FiniteBijection.mk n) =
      sphereToUnit.natTrans.app (FiniteBijection.mk 1) ▷ Gn ≫
        (CategoryTheory.Mod.mk G).dayStructureMap (FiniteBijection.mk 1) (FiniteBijection.mk n) :=
    Mod.dayStructureMap_comap sphereToUnit (CategoryTheory.Mod.mk G)
      (FiniteBijection.mk 1) (FiniteBijection.mk n)
  let u : PointedSSet.circle ⊗ Gn ⟶ P0.smashPow (Fin 1) ⊗ Gn :=
    (PointedSSet.smashPowUniqueIso PointedSSet.circle (Fin 1)).inv ▷ Gn ≫
      (SymmetricSequence.smashPowMap
        (SequentialPrespectrum.isTerminalBasepoint.from PointedSSet.circle)).natTrans.app
        (FiniteBijection.mk 1) ▷ Gn
  let v : P0.smashPow (Fin 1) ⊗ Gn ⟶ G1n :=
    unitSmashPowBasepointIso.inv.natTrans.app (FiniteBijection.mk 1) ▷ Gn ≫
      (CategoryTheory.Mod.mk G).dayStructureMap (FiniteBijection.mk 1) (FiniteBijection.mk n)
  have h1 : (trivialActionFunctor.obj G).smashPowStructureMap n = u ≫ v := by
    rw [Mod.smashPowStructureMap_def, hd, sphereToUnit_natTrans_app, comp_whiskerRight_assoc]
    rfl
  have hu : u = SequentialPrespectrum.isTerminalBasepoint.from _ ≫ Under.mkIdInitial.to _ :=
    hz.eq_of_tgt u _
  rw [h1, hu, Category.assoc]
  exact congrArg (SequentialPrespectrum.isTerminalBasepoint.from _ ≫ ·)
    (Under.mkIdInitial.hom_ext _ _)

private noncomputable def constSymmetricSequence (C : PointedSSet.{0}) : SymmetricSequence.{0} :=
  DayFunctor.mk ((Functor.const FiniteBijection).obj C)

private def truncatedLevelObj (C : PointedSSet.{0}) (c : FiniteBijection) : PointedSSet.{0} :=
  match c.len with
  | 0 => C
  | _ + 1 => Under.mk (𝟙 (Δ[0] : SSet.{0}))

private noncomputable def truncatedSymmetricSequence (C : PointedSSet.{0}) :
    SymmetricSequence.{0} :=
  DayFunctor.mk
    { obj := truncatedLevelObj C
      map := fun {c _} f ↦ by
        cases FiniteBijection.eq_of_hom f
        exact match c with
          | ⟨0⟩ => 𝟙 C
          | ⟨_ + 1⟩ => 𝟙 (Under.mk (𝟙 (Δ[0] : SSet.{0})))
      map_id := fun ⟨n⟩ ↦ match n with
        | 0 => rfl
        | _ + 1 => rfl
      map_comp := fun {c _ _} f g ↦ by
        cases FiniteBijection.eq_of_hom f; cases FiniteBijection.eq_of_hom g
        exact match c with
          | ⟨0⟩ => (Category.id_comp _).symm
          | ⟨_ + 1⟩ => (Category.id_comp _).symm }

/-- The symmetric spectrum with `(nerve (Codiscrete ℤ), 0)` and trivial `Σ_n`-action in every
degree and trivial structure morphisms factoring through the basepoint. -/
noncomputable def codiscreteIntSpectrum : SymmetricSpectrum :=
  trivialActionFunctor.obj (constSymmetricSequence SequentialSpectrum.pointedCodiscreteInt)

/-- Every level of `codiscreteIntSpectrum` is `SequentialSpectrum.pointedCodiscreteInt`. -/
@[simp, grind =]
lemma codiscreteIntSpectrum_level (n : ℕ) :
    (evaluation n).obj codiscreteIntSpectrum = SequentialSpectrum.pointedCodiscreteInt := by
  change (codiscreteIntSpectrum).X.functor.obj (FiniteBijection.mk n) = _
  rw [codiscreteIntSpectrum, trivialActionFunctor_obj_X, constSymmetricSequence]; rfl

/-- The `0`-simplices of `codiscreteIntSpectrum` in every degree `n` are in bijection with `ℤ`. -/
noncomputable def codiscreteIntSpectrumZeroSimplicesEquiv (n : ℕ) :
    ((evaluation n).obj codiscreteIntSpectrum).right _⦋0⦌ ≃ ℤ :=
  (Equiv.cast (congrArg (fun X : SSet.{0} ↦ X _⦋0⦌)
    ((congrArg Comma.right (codiscreteIntSpectrum_level n)).trans
      SequentialSpectrum.pointedCodiscreteInt_right))).trans (nerveEquiv.trans codiscreteEquiv)

/-- Every level of `codiscreteIntSpectrum` has `[Nontrivial]` `0`-simplices. -/
instance nontrivial_codiscreteIntSpectrum_level (n : ℕ) :
    Nontrivial (((evaluation n).obj codiscreteIntSpectrum).right _⦋0⦌) :=
  (codiscreteIntSpectrumZeroSimplicesEquiv n).nontrivial

/-- The underlying sequential spectrum of `codiscreteIntSpectrum` is isomorphic to
`SequentialSpectrum.codiscreteInt`. -/
noncomputable def toSequentialSpectrumCodiscreteIntIso :
    toSequentialSpectrum.obj codiscreteIntSpectrum ≅ SequentialSpectrum.codiscreteInt :=
  SequentialPrespectrum.isoMk
    (fun n ↦ eqToIso (by rw [toSequentialSpectrum_obj_level, codiscreteIntSpectrum_level,
      SequentialSpectrum.codiscreteInt_level]))
    (fun n ↦ by
      have hstr : codiscreteIntSpectrum.smashPowStructureMap n =
          SequentialPrespectrum.isTerminalBasepoint.from _ ≫ Under.mkIdInitial.to _ :=
        trivialActionFunctor_smashPowStructureMap _ n
      change (codiscreteIntSpectrum.smashPowStructureMap n ≫
          codiscreteIntSpectrum.X.functor.map (FiniteBijection.oneAddIso n).hom) ≫ _ = _ ≫
        (SequentialPrespectrum.isTerminalBasepoint.from _ ≫ Under.mkIdInitial.to _)
      rw [hstr, Category.assoc, Category.assoc, ← Category.assoc (PointedSSet.circle ◁ _)]
      exact (congrArg (SequentialPrespectrum.isTerminalBasepoint.from _ ≫ ·)
        (Under.mkIdInitial.hom_ext _ (Under.mkIdInitial.to _))).trans
        (congrArg (· ≫ Under.mkIdInitial.to _)
          (SequentialPrespectrum.isTerminalBasepoint.hom_ext _ _)))

/-- `codiscreteIntSpectrum` is an `Ω`-spectrum (with `ℤ`-indexed `0`-simplices in every degree). -/
instance isOmegaSpectrum_codiscreteIntSpectrum : codiscreteIntSpectrum.IsOmegaSpectrum :=
  (isOmegaSpectrum_iff_toSequentialSpectrum_unconditional codiscreteIntSpectrum).2
    ((SequentialSpectrum.isOmegaPrespectrum_iff_of_iso
      toSequentialSpectrumCodiscreteIntIso).2 inferInstance)

/-- The truncated symmetric spectrum with discrete `(const ℤ, 0)` in degree `0` and the point in
all positive degrees. -/
noncomputable def truncatedDiscreteIntSpectrum : SymmetricSpectrum :=
  trivialActionFunctor.obj
    (truncatedSymmetricSequence (SequentialSpectrum.truncatedDiscreteInt.level 0))

/-- Level `0` of `truncatedDiscreteIntSpectrum` is level `0` of `truncatedDiscreteInt`. -/
@[simp, grind =]
lemma truncatedDiscreteIntSpectrum_level_zero :
    (evaluation 0).obj truncatedDiscreteIntSpectrum =
      SequentialSpectrum.truncatedDiscreteInt.level 0 := by
  change (truncatedDiscreteIntSpectrum).X.functor.obj (FiniteBijection.mk 0) = _
  rw [truncatedDiscreteIntSpectrum, trivialActionFunctor_obj_X, truncatedSymmetricSequence]; rfl

/-- Every positive level of `truncatedDiscreteIntSpectrum` is the basepoint `(Δ[0], 𝟙 Δ[0])`. -/
@[simp, grind =]
lemma truncatedDiscreteIntSpectrum_level_succ (n : ℕ) :
    (evaluation (n + 1)).obj truncatedDiscreteIntSpectrum =
      Under.mk (𝟙 (Δ[0] : SSet.{0})) := by
  change (truncatedDiscreteIntSpectrum).X.functor.obj (FiniteBijection.mk (n + 1)) = _
  rw [truncatedDiscreteIntSpectrum, trivialActionFunctor_obj_X, truncatedSymmetricSequence]; rfl

/-- Connected components `π₀` of level `0` of `truncatedDiscreteIntSpectrum` are in bijection with
`ℤ`. -/
noncomputable def truncatedDiscreteIntSpectrumπ₀LevelZeroEquiv :
    SSet.π₀ ((evaluation 0).obj truncatedDiscreteIntSpectrum).right ≃ ℤ :=
  Equiv.cast (by rw [truncatedDiscreteIntSpectrum_level_zero,
      SequentialSpectrum.truncatedDiscreteInt_level_zero_right]) |>.trans (SSet.constπ₀Equiv ℤ)

/-- Level `0` of `truncatedDiscreteIntSpectrum` has `[Nontrivial]` `0`-simplices. -/
instance nontrivial_truncatedDiscreteIntSpectrum_level_zero :
    Nontrivial (((evaluation 0).obj truncatedDiscreteIntSpectrum).right _⦋0⦌) := by
  rw [truncatedDiscreteIntSpectrum_level_zero]
  infer_instance

/-- The underlying sequential spectrum of `truncatedDiscreteIntSpectrum` is isomorphic to
`SequentialSpectrum.truncatedDiscreteInt`. -/
noncomputable def toSequentialSpectrumTruncatedDiscreteIntIso :
    toSequentialSpectrum.obj truncatedDiscreteIntSpectrum ≅
      SequentialSpectrum.truncatedDiscreteInt :=
  SequentialPrespectrum.isoMk
    (fun n ↦ match n with
      | 0 => eqToIso (by
          rw [toSequentialSpectrum_obj_level, truncatedDiscreteIntSpectrum_level_zero])
      | n + 1 => eqToIso (by
          rw [toSequentialSpectrum_obj_level, truncatedDiscreteIntSpectrum_level_succ,
            SequentialSpectrum.truncatedDiscreteInt_level_succ]))
    (fun _ ↦ SequentialPrespectrum.isTerminalBasepoint.hom_ext _ _)

/-- `truncatedDiscreteIntSpectrum` is level fibrant. -/
instance isLevelFibrant_truncatedDiscreteIntSpectrum :
    truncatedDiscreteIntSpectrum.IsLevelFibrant :=
  (isLevelFibrant_iff_toSequentialSpectrum truncatedDiscreteIntSpectrum).2
    ((SequentialSpectrum.isLevelFibrant_iff_of_iso
      toSequentialSpectrumTruncatedDiscreteIntIso).2 inferInstance)

/-- Every level of `truncatedDiscreteIntSpectrum` has a Kan-complex underlying simplicial set. -/
theorem kanComplex_truncatedDiscreteIntSpectrum_level (n : ℕ) :
    SSet.KanComplex ((evaluation n).obj truncatedDiscreteIntSpectrum).right :=
  isLevelFibrant_truncatedDiscreteIntSpectrum.kanComplex_level n

/-- `truncatedDiscreteIntSpectrum` is level fibrant with `π₀(E₀) ≃ ℤ`, yet is not an
`Ω`-spectrum. -/
theorem not_isOmegaSpectrum_truncatedDiscreteIntSpectrum :
    ¬ truncatedDiscreteIntSpectrum.IsOmegaSpectrum := fun h ↦
  SequentialSpectrum.not_isOmegaPrespectrum_truncatedDiscreteInt
    ((SequentialSpectrum.isOmegaPrespectrum_iff_of_iso
      toSequentialSpectrumTruncatedDiscreteIntIso).1
      ((isOmegaSpectrum_iff_toSequentialSpectrum truncatedDiscreteIntSpectrum).1 h))

/-! ### Strict separation of stabilization from level equivalences -/

private noncomputable def isInitialFreeOneLevelZero (K : PointedSSet.{0}) :
    IsInitial ((evaluation 0).obj ((free 1).obj K)) := by
  let S := SymmetricSequence.sphere
  let G := (SymmetricSequence.free 1).obj K
  let hc : IsColimit (DayFunctor.shuffleCofan S G (FiniteBijection.mk 0)) :=
    DayFunctor.isColimitShuffleCofan S G (FiniteBijection.mk 0)
  have hS : ∀ S' : Finset (Fin (FiniteBijection.mk 0).len),
      IsInitial (S.functor.obj (FiniteBijection.mk S'.card) ⊗
        G.functor.obj (FiniteBijection.mk S'ᶜ.card)) := fun S' ↦ by
    have hcard : S'ᶜ.card ≠ 1 := by
      have h0 : S'ᶜ.card ≤ Fintype.card (Fin 0) := Finset.card_le_univ _
      rw [Fintype.card_fin] at h0; omega
    exact IsInitial.isInitialObj (MonoidalCategory.tensorLeft _) _
      (SymmetricSequence.isInitialFreeObj K hcard)
  exact IsInitial.ofUniqueHom
    (fun Y ↦ hc.desc (Cofan.mk Y fun S' ↦ (hS S').to Y))
    (fun Y f ↦ hc.hom_ext fun ⟨S'⟩ ↦ (hS S').hom_ext _ _)

private lemma subsingleton_π₀_of_isInitial {Z : PointedSSet.{0}} (hZ : IsInitial Z) :
    Subsingleton (SSet.π₀ Z.right) := by
  refine ⟨fun c₁ c₂ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c₁
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c₂
  have hid := congrArg CommaMorphism.right
    (hZ.hom_ext (SequentialPrespectrum.isTerminalBasepoint.from Z ≫ Under.mkIdInitial.to Z) (𝟙 Z))
  have hx := congr_hom (NatTrans.congr_app hid (op ⦋0⦌)) x
  have hy := congr_hom (NatTrans.congr_app hid (op ⦋0⦌)) y
  dsimp at hx hy
  have h0 : ((SequentialPrespectrum.isTerminalBasepoint.from Z).right.app (op ⦋0⦌) x) =
      ((SequentialPrespectrum.isTerminalBasepoint.from Z).right.app (op ⦋0⦌) y) :=
    SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  exact congrArg SSet.π₀.mk (hx.symm.trans ((congrArg ((Under.mkIdInitial.to Z).right.app (op ⦋0⦌))
    h0).trans hy))

private lemma nontrivial_π₀_tensorUnit : Nontrivial (SSet.π₀ (𝟙_ PointedSSet.{0}).right) := by
  classical
  let proj : (𝟙_ PointedSSet.{0}).right ⟶ (Functor.const SimplexCategoryᵒᵖ).obj Bool :=
    { app := fun n ↦ ↾fun x ↦ if x = (𝟙_ PointedSSet.{0}).point n then false else true
      naturality := fun n m θ ↦ by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        rcases PointedSSet.eq_point_or_eq_tensorUnitSimplex x with rfl | rfl
        · change (if (𝟙_ PointedSSet.{0}).right.map θ ((𝟙_ PointedSSet.{0}).point n) =
              (𝟙_ PointedSSet.{0}).point m then false else true) =
            (if (𝟙_ PointedSSet.{0}).point n = (𝟙_ PointedSSet.{0}).point n then false else true)
          rw [PointedSSet.map_point, ite_eq_left rfl, ite_eq_left rfl]
        · change (if (𝟙_ PointedSSet.{0}).right.map θ (PointedSSet.tensorUnitSimplex n) =
              (𝟙_ PointedSSet.{0}).point m then false else true) =
            (if PointedSSet.tensorUnitSimplex n = (𝟙_ PointedSSet.{0}).point n then false else true)
          rw [PointedSSet.map_tensorUnitSimplex,
            ite_eq_right (PointedSSet.tensorUnitSimplex_ne_point m),
            ite_eq_right (PointedSSet.tensorUnitSimplex_ne_point n)] }
  refine ⟨⟨SSet.π₀.mk ((𝟙_ PointedSSet.{0}).point (op ⦋0⦌)),
    SSet.π₀.mk (PointedSSet.tensorUnitSimplex (op ⦋0⦌)), fun h ↦ ?_⟩⟩
  have himg := congrArg (fun c ↦ SSet.constπ₀Equiv Bool (SSet.mapπ₀ proj c)) h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.constπ₀Equiv_mk, SSet.constπ₀Equiv_mk] at himg
  change (if (𝟙_ PointedSSet.{0}).point (op ⦋0⦌) = (𝟙_ PointedSSet.{0}).point (op ⦋0⦌)
      then false else true) =
    (if PointedSSet.tensorUnitSimplex (op ⦋0⦌) = (𝟙_ PointedSSet.{0}).point (op ⦋0⦌)
      then false else true) at himg
  rw [ite_eq_left rfl, ite_eq_right (PointedSSet.tensorUnitSimplex_ne_point (op ⦋0⦌))] at himg
  exact Bool.false_ne_true himg

/-- The stabilization morphism `freeStabilizationMap 0 (𝟙_ PointedSSet) : F_1(S¹ ∧ S⁰) ⟶ F_0(S⁰)`
is not a level equivalence of symmetric spectra. -/
theorem not_levelEquivalences_freeStabilizationMap_zero_unit :
    ¬ levelEquivalences (freeStabilizationMap 0 (𝟙_ PointedSSet.{0})) := by
  intro hle
  have hw0 : WeakEquivalence
      ((evaluation 0).map (freeStabilizationMap 0 (𝟙_ PointedSSet.{0}))).right :=
    (levelEquivalences_iff _).1 hle 0
  have hbij0 := SSet.bijective_mapπ₀_of_weakEquivalence
    ((evaluation 0).map (freeStabilizationMap 0 (𝟙_ PointedSSet.{0}))).right
  let e0 : (evaluation 0).obj ((free 0).obj (𝟙_ PointedSSet.{0})) ≅ 𝟙_ PointedSSet.{0} :=
    (evaluation 0).mapIso suspensionUnitIso ≪≫
      (PointedSSet.smashPowUnitIso PointedSSet.circle (Fin 0)).symm
  let e0r : ((evaluation 0).obj ((free 0).obj (𝟙_ PointedSSet.{0}))).right ≅
      (𝟙_ PointedSSet.{0}).right :=
    PointedSSet.forgetBasepoint.mapIso e0
  have : IsIso e0.hom.right := e0r.isIso_hom
  have hbij_e : Function.Bijective (SSet.mapπ₀ e0.hom.right) :=
    SSet.bijective_mapπ₀_of_weakEquivalence e0.hom.right
  have hsub : Subsingleton
      (SSet.π₀ ((evaluation 0).obj
        ((free 1).obj (PointedSSet.circle ⊗ 𝟙_ PointedSSet.{0}))).right) :=
    subsingleton_π₀_of_isInitial (isInitialFreeOneLevelZero _)
  obtain ⟨c₁, c₂, hc⟩ := nontrivial_π₀_tensorUnit
  obtain ⟨d₁, hd₁⟩ := (hbij_e.comp hbij0).2 c₁
  obtain ⟨d₂, hd₂⟩ := (hbij_e.comp hbij0).2 c₂
  exact hc (hd₁.symm.trans ((congrArg _ (hsub.elim d₁ d₂)).trans hd₂))

end SymmetricSpectrum

end TauCeti

end
