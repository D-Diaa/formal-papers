/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.ThickSubcategory.Balmer
public import PaperLib.AlgebraicTopology.Spectra.StableEquivalence
public import PaperLib.Meta.Megatheorem
public import Mathlib.CategoryTheory.Localization.Construction
public import Mathlib.Data.ZMod.Defs

import PaperLib.AlgebraicTopology.Spectra.EilenbergMacLane.OmegaSpectrum
import PaperLib.AlgebraicTopology.Spectra.MappingFibration
import Mathlib.Data.ZMod.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits
import TauCeti.AlgebraicTopology.Spectra.Suspension
import TauCeti.CategoryTheory.Monoidal.Mod.Free.Closed

/-!
# Chromatic Nilpotence and the Hopkins–Smith Thick Subcategory Theorem

Chromatic homotopy foundations on `TauCeti.SymmetricSpectrum` under standard Lean axioms (zero
object and morphisms, stable homotopy localization, stable nullhomotopy, contractibility, derived
homology acyclicity, smash powers, smash nilpotence, sphere suspensions, mapping cones, stable
thick subcategories, finite spectra, and prime thick smash ideals), base-case and
hypothesis-sharpness witnesses under standard Lean axioms, and the atomic megatheorem
`hopkins_smith_thick_subcategory` with its `@[megatheorem_corollary]` consequences.

## Main definitions

* `PaperLib.SymmetricSpectrum.{stableHoCategory, stableHoFunctor, IsStablyNullhomotopic,
  IsStablyContractible, IsHomologyAcyclic, smashPowObj, smashPowMap, smashPowUnitIso,
  IsSmashNilpotent, sphereSuspension, sphereSuspensionZeroIso, StablyEquivalent, coneObj, coneInl,
  mappingCone, IsStableThick, IsFiniteSpectrum, IsPrimeThickSmashIdeal, IsHopkinsSmithTower}`:
  chromatic homotopy foundations on `TauCeti.SymmetricSpectrum`.
* `PaperLib.SymmetricSpectrum.chromaticTower`: the unique Hopkins–Smith chromatic tower at a
  prime `p`.

## Main results

* `PaperLib.SymmetricSpectrum.{isZero_initial, isZero_tensor_right,
  isStablyNullhomotopic_iff_of_cofibrant, isStablyNullhomotopic_of_cylinderHomotopy,
  isHomologyAcyclic_zero, isStableThick_sInf, eq_of_isHopkinsSmithTower}`: categorical,
  homotopical, and uniqueness foundations under standard Lean axioms.
* `PaperLib.SymmetricSpectrum.{isSmashNilpotent_of_isStablyNullhomotopic, isSmashNilpotent_zero,
  isSmashNilpotent_of_smashSquare_null, not_isStablyContractible_unit,
  not_isSmashNilpotent_id_unit, not_isStablyContractible_eilenbergMacLane,
  not_isHomologyAcyclic_eilenbergMacLane_unit, thick_eq_top_of_mem_unit,
  ratAcyclic_lt_finiteSpectrum, not_isStableThick_bot, not_isPrimeThickSmashIdeal_isFiniteSpectrum,
  not_isHopkinsSmithTower_const_isFiniteSpectrum}`,
  `PaperLib.HomotopyCategory.{not_le_prodFst_prodSnd_rat, not_le_prodSnd_prodFst_rat}`: base-case,
  non-vacuity, and sharpness witnesses under standard Lean axioms.
* `PaperLib.SymmetricSpectrum.{hopkins_smith_thick_subcategory,
  existsUnique_chromaticTower_of_prime, isHopkinsSmithTower_chromaticTower, chromaticTower_zero,
  chromaticTower_one, iInf_chromaticTower, isStableThick_chromaticTower,
  chromaticTower_le_isFiniteSpectrum, chromaticTower_succ_lt,
  isPrimeThickSmashIdeal_chromaticTower, isPrimeThickSmashIdeal_modP_acyclic,
  chromaticTower_exhaust, chromatic_thick_total_order,
  existsUnique_chromaticType_of_not_modP_acyclic, chromaticType_sphere_eq_zero,
  isPrimeThickSmashIdeal_of_proper_above_modP_acyclic}`: the Hopkins–Smith Thick Subcategory
  Theorem and its corollaries.

## References

* M. J. Hopkins and J. H. Smith, *Nilpotence and Stable Homotopy Theory II*, Ann. of Math. 148
  (1998), 1–49, Theorem 7. DOI: 10.2307/120991.
* E. S. Devinatz, M. J. Hopkins, and J. H. Smith, *Nilpotence and Stable Homotopy Theory I*,
  Ann. of Math. 128 (1988), 207–241. DOI: 10.2307/1971440.
* M. Hovey, B. Shipley, and J. Smith, *Symmetric spectra*, J. Amer. Math. Soc. 13 (2000),
  149–208. DOI: 10.1090/s0894-0347-99-00320-3.
* D. C. Ravenel, *Nilpotence and Periodicity in Stable Homotopy Theory*, Annals of Mathematics
  Studies 128, Princeton University Press, 1992. DOI: 10.1515/9781400882489.
-/

public section

open CategoryTheory MonoidalCategory Limits Opposite
open TauCeti
open TauCeti.SymmetricSpectrum
open scoped ZeroObject

namespace PaperLib.SymmetricSpectrum

/-! ### 1. Zero object, zero morphisms, and the stable homotopy category -/

section ZeroAndLocalization
open Simplicial
private def isTerminalPointedPoint :
    IsTerminal (Under.mk (𝟙 (Δ[0] : SSet.{0})) : PointedSSet.{0}) :=
  IsTerminal.ofUniqueHom
    (fun X ↦ Under.homMk (SSet.stdSimplex.isTerminalObj₀.from X.right)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
    (fun _ _ ↦ Under.UnderMorphism.ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- The initial symmetric spectrum `⊥_ SymmetricSpectrum` is also terminal, hence a zero object. -/
theorem isZero_initial : IsZero (⊥_ SymmetricSpectrum) := by
  refine ⟨fun Y ↦ ⟨⟨⟨initial.to Y⟩, fun f ↦ initial.hom_ext f _⟩⟩, ?_⟩
  have hterm : IsTerminal (⊥_ SymmetricSpectrum) :=
    isLimitOfLevelwise (asEmptyCone (⊥_ SymmetricSpectrum)) fun n ↦ by
      refine IsLimit.equivOfNatIsoOfIso (Functor.emptyExt _ _) _ _ ?_
        (isTerminalPointedPoint.ofIso (IsInitial.uniqueUpToIso Under.mkIdInitial
          (initialIsInitial.isInitialObj (evaluation n) _)))
      exact Cone.ext (Iso.refl _) fun j ↦ j.as.elim
  exact fun Y ↦ ⟨⟨⟨hterm.from Y⟩, fun f ↦ hterm.hom_ext f _⟩⟩

/-- `SymmetricSpectrum` has a zero object, witnessed by `⊥_ SymmetricSpectrum`. -/
instance instHasZeroObject : HasZeroObject SymmetricSpectrum := isZero_initial.hasZeroObject

/-- `SymmetricSpectrum` has zero morphisms induced by its zero object. -/
noncomputable instance instHasZeroMorphisms : HasZeroMorphisms SymmetricSpectrum :=
  isZero_initial.hasZeroMorphisms

/-- Tensoring on the right with any symmetric spectrum preserves the zero object. -/
theorem isZero_tensor_right (E : SymmetricSpectrum) : IsZero ((0 : SymmetricSpectrum) ⊗ E) := by
  have hR : IsInitial ((⊥_ SymmetricSpectrum) ⊗ E) :=
    (initialIsInitial.isInitialObj (MonoidalCategory.tensorLeft E) _).ofIso
      (β_ E (⊥_ SymmetricSpectrum))
  exact isZero_initial.of_iso
    ((IsInitial.uniqueUpToIso hR initialIsInitial).symm.trans
      (whiskerRightIso isZero_initial.isoZero E)).symm

/-- Whiskering a zero morphism on the right by any symmetric spectrum yields the zero morphism. -/
@[simp] theorem zero_whiskerRight {A B : SymmetricSpectrum} (E : SymmetricSpectrum) :
    (0 : A ⟶ B) ▷ E = 0 := by
  have hfac : (0 : A ⟶ B) = (0 : A ⟶ 0) ≫ (0 : 0 ⟶ B) := by simp
  rw [hfac, comp_whiskerRight, (isZero_tensor_right E).eq_of_tgt ((0 : A ⟶ 0) ▷ E) 0, zero_comp]

/-- The stable homotopy category of symmetric spectra (`stableHomotopyEquivalences.Localization`).
-/
abbrev stableHoCategory : Type 1 := stableHomotopyEquivalences.Localization

/-- The canonical localization functor `SymmetricSpectrum ⥤ stableHoCategory`. -/
noncomputable abbrev stableHoFunctor : SymmetricSpectrum ⥤ stableHoCategory :=
  stableHomotopyEquivalences.Q
end ZeroAndLocalization

/-! ### 2. Stable nullhomotopy, stable contractibility, and homology acyclicity -/

section StableNullhomotopy
open Simplicial
private lemma mapπ₀_comp_eq {U V W : SSet.{0}} (f : U ⟶ V) (g : V ⟶ W) :
    SSet.mapπ₀ (f ≫ g) = SSet.mapπ₀ g ∘ SSet.mapπ₀ f := funext (SSet.mapπ₀_comp_apply f g)

private lemma mapπ₀_mappingSpacePre_cofibrantReplacement_comp {X Y Z : SymmetricSpectrum}
    (f : X ⟶ Y) (g : Y ⟶ Z) (E : SymmetricSpectrum) :
    SSet.mapπ₀ (mappingSpacePre (cofibrantReplacement.map (f ≫ g)) E).right =
      SSet.mapπ₀ (mappingSpacePre (cofibrantReplacement.map f) E).right ∘
        SSet.mapπ₀ (mappingSpacePre (cofibrantReplacement.map g) E).right := by
  rw [cofibrantReplacement.map_comp, mappingSpacePre_comp, Under.comp_right, mapπ₀_comp_eq]

private lemma mapπ₀_mappingSpacePre_cofibrantReplacement_comm {X Y : SymmetricSpectrum}
    (f : X ⟶ Y) (E : SymmetricSpectrum) :
    SSet.mapπ₀ (mappingSpacePre (cofibrantReplacementπ.app X) E).right ∘
        SSet.mapπ₀ (mappingSpacePre f E).right =
      SSet.mapπ₀ (mappingSpacePre (cofibrantReplacement.map f) E).right ∘
        SSet.mapπ₀ (mappingSpacePre (cofibrantReplacementπ.app Y) E).right := by
  rw [← mapπ₀_comp_eq, ← mapπ₀_comp_eq]; congr 1
  have hnat : cofibrantReplacement.map f ≫ cofibrantReplacementπ.app Y =
      cofibrantReplacementπ.app X ≫ f := cofibrantReplacementπ.naturality f
  simpa only [mappingSpacePre_comp, Under.comp_right] using
    (congrArg (fun g ↦ (mappingSpacePre g E).right) hnat).symm

/-- A morphism `f : X ⟶ Y` of symmetric spectra is *stably nullhomotopic* if for every
`Ω`-spectrum `E`, precomposition along `Qf : QX ⟶ QY` agrees on `π₀ Map(-, E)^un` with `Q(0)`. -/
def IsStablyNullhomotopic {X Y : SymmetricSpectrum} (f : X ⟶ Y) : Prop :=
  ∀ (E : SymmetricSpectrum) [E.IsOmegaSpectrum],
    SSet.mapπ₀ (mappingSpacePre (cofibrantReplacement.map f) E).right =
      SSet.mapπ₀ (mappingSpacePre (cofibrantReplacement.map (0 : X ⟶ Y)) E).right

/-- Unfolding lemma for `IsStablyNullhomotopic`. -/
theorem isStablyNullhomotopic_def {X Y : SymmetricSpectrum} (f : X ⟶ Y) :
    IsStablyNullhomotopic f ↔
      ∀ (E : SymmetricSpectrum) [E.IsOmegaSpectrum],
        SSet.mapπ₀ (mappingSpacePre (cofibrantReplacement.map f) E).right =
          SSet.mapπ₀ (mappingSpacePre (cofibrantReplacement.map (0 : X ⟶ Y)) E).right := Iff.rfl

/-- Every zero morphism in `SymmetricSpectrum` is stably nullhomotopic. -/
@[simp] theorem isStablyNullhomotopic_zero (X Y : SymmetricSpectrum) :
    IsStablyNullhomotopic (0 : X ⟶ Y) := fun _ _ ↦ rfl

/-- Stably nullhomotopic morphisms are closed under precomposition. -/
theorem IsStablyNullhomotopic.comp_left {W X Y : SymmetricSpectrum} (g : W ⟶ X) {f : X ⟶ Y}
    (hf : IsStablyNullhomotopic f) : IsStablyNullhomotopic (g ≫ f) := fun E _ ↦ by
  rw [mapπ₀_mappingSpacePre_cofibrantReplacement_comp, hf E,
    ← mapπ₀_mappingSpacePre_cofibrantReplacement_comp, comp_zero]

/-- Stably nullhomotopic morphisms are closed under postcomposition. -/
theorem IsStablyNullhomotopic.comp_right {X Y Z : SymmetricSpectrum} {f : X ⟶ Y}
    (hf : IsStablyNullhomotopic f) (h : Y ⟶ Z) : IsStablyNullhomotopic (f ≫ h) := fun E _ ↦ by
  rw [mapπ₀_mappingSpacePre_cofibrantReplacement_comp, hf E,
    ← mapπ₀_mappingSpacePre_cofibrantReplacement_comp, zero_comp]

/-- For projectively cofibrant `X` and `Y`, `f : X ⟶ Y` is stably nullhomotopic iff `f^*` agrees
directly with `0^*` on `π₀ Map(-, E)^un` for every `Ω`-spectrum `E`. -/
theorem isStablyNullhomotopic_iff_of_cofibrant {X Y : SymmetricSpectrum}
    [X.IsProjectivelyCofibrant] [Y.IsProjectivelyCofibrant] (f : X ⟶ Y) :
    IsStablyNullhomotopic f ↔
      ∀ (E : SymmetricSpectrum) [E.IsOmegaSpectrum],
        SSet.mapπ₀ (mappingSpacePre f E).right =
          SSet.mapπ₀ (mappingSpacePre (0 : X ⟶ Y) E).right := by
  refine forall_congr' fun E ↦ forall_congr' fun _ ↦ ?_
  have hX := bijective_mapπ₀_mappingSpacePre_cofibrantReplacementπ X E
  have hY := bijective_mapπ₀_mappingSpacePre_cofibrantReplacementπ Y E
  have hf := mapπ₀_mappingSpacePre_cofibrantReplacement_comm f E
  have h0 := mapπ₀_mappingSpacePre_cofibrantReplacement_comm (0 : X ⟶ Y) E
  refine ⟨fun hQ ↦ funext fun c ↦ hX.1 ?_, fun hF ↦ funext fun c ↦ ?_⟩
  · change (SSet.mapπ₀ (mappingSpacePre (cofibrantReplacementπ.app X) E).right ∘ _) c =
      (SSet.mapπ₀ (mappingSpacePre (cofibrantReplacementπ.app X) E).right ∘ _) c
    rw [hf, h0, hQ]
  · obtain ⟨d, rfl⟩ := hY.2 c
    change (SSet.mapπ₀ (mappingSpacePre (cofibrantReplacement.map f) E).right ∘ _) d =
      (SSet.mapπ₀ (mappingSpacePre (cofibrantReplacement.map (0 : X ⟶ Y)) E).right ∘ _) d
    rw [← hf, ← h0, hF]

private noncomputable def levelSmashAddBasepointAdj (Z : SymmetricSpectrum) :
    PointedSSet.addBasepoint ⋙ levelSmash Z ⊣ mappingSpace Z ⋙ PointedSSet.forgetBasepoint :=
  PointedSSet.addBasepointForgetAdjunction.comp (levelSmashMappingSpaceAdjunction Z)

private lemma levelSmash_map_comp_levelSmashRight_map {A B : SymmetricSpectrum}
    {K L : PointedSSet.{0}} (f : A ⟶ B) (g : K ⟶ L) :
    (levelSmash A).map g ≫ (levelSmashRight L).map f =
      (levelSmashRight K).map f ≫ (levelSmash B).map g := by
  apply Mod.Hom.ext; simp only [Mod.comp_hom', Mod.Hom.mk'_hom, whisker_exchange]

private lemma levelSmashRight_comp_levelSmashStdSimplexZeroIso_hom {A B : SymmetricSpectrum}
    (f : A ⟶ B) :
    (levelSmashRight (PointedSSet.addBasepoint.obj Δ[0])).map f ≫
        (levelSmashStdSimplexZeroIso B).hom = (levelSmashStdSimplexZeroIso A).hom ≫ f := by
  rw [levelSmashStdSimplexZeroIso_hom, levelSmashStdSimplexZeroIso_hom, Category.assoc,
    ← levelSmashRight_map_comp_levelSmashUnitIso_hom f, ← Category.assoc,
    ← levelSmash_map_comp_levelSmashRight_map f PointedSSet.addBasepointObj₀Iso.hom,
    Category.assoc]

private noncomputable def cylinderBoundaryMap {Z Y : SymmetricSpectrum}
    (g₀ g₁ : (levelSmash Z).obj (PointedSSet.addBasepoint.obj Δ[0]) ⟶ Y) :
    (levelSmash Z).obj (PointedSSet.addBasepoint.obj (SSet.boundary.{0} 1)) ⟶ Y :=
  let adj := levelSmashAddBasepointAdj Z
  let faces : Fin 2 → (Δ[0] ⟶ (mappingSpace Z ⋙ PointedSSet.forgetBasepoint).obj Y) :=
    fun j ↦ if j = 1 then adj.homEquiv Δ[0] Y g₁ else adj.homEquiv Δ[0] Y g₀
  (adj.homEquiv (SSet.boundary.{0} 1) Y).symm
    (SSet.boundary.IsCompatible.desc (by simp : SSet.boundary.IsCompatible faces))

private lemma cylinderBoundaryMap_ι {Z Y : SymmetricSpectrum}
    (g₀ g₁ : (levelSmash Z).obj (PointedSSet.addBasepoint.obj Δ[0]) ⟶ Y) (j : Fin 2) :
    (levelSmash Z).map (PointedSSet.addBasepoint.map (SSet.boundary.ι j)) ≫
        cylinderBoundaryMap g₀ g₁ = if j = 1 then g₁ else g₀ := by
  let adj := levelSmashAddBasepointAdj Z
  let faces : Fin 2 → (Δ[0] ⟶ (mappingSpace Z ⋙ PointedSSet.forgetBasepoint).obj Y) :=
    fun j ↦ if j = 1 then adj.homEquiv Δ[0] Y g₁ else adj.homEquiv Δ[0] Y g₀
  have hcomp : SSet.boundary.IsCompatible faces := by simp
  apply (adj.homEquiv Δ[0] Y).injective
  change adj.homEquiv Δ[0] Y
      ((levelSmash Z).map (PointedSSet.addBasepoint.map (SSet.boundary.ι j)) ≫
        (adj.homEquiv (SSet.boundary.{0} 1) Y).symm hcomp.desc) = _
  rw [show (levelSmash Z).map (PointedSSet.addBasepoint.map (SSet.boundary.ι j)) =
      (PointedSSet.addBasepoint ⋙ levelSmash Z).map (SSet.boundary.ι j) from rfl]
  rw [adj.homEquiv_naturality_left (SSet.boundary.ι j)
      ((adj.homEquiv (SSet.boundary.{0} 1) Y).symm hcomp.desc),
    Equiv.apply_symm_apply, hcomp.ι_desc j]
  fin_cases j <;> simp [faces]

private lemma levelSmash_addBasepoint_boundary_hom_ext {Z B : SymmetricSpectrum}
    {h₁ h₂ : (levelSmash Z).obj (PointedSSet.addBasepoint.obj (SSet.boundary.{0} 1)) ⟶ B}
    (h0 : (levelSmash Z).map (PointedSSet.addBasepoint.map (SSet.boundary.ι 0)) ≫ h₁ =
      (levelSmash Z).map (PointedSSet.addBasepoint.map (SSet.boundary.ι 0)) ≫ h₂)
    (h1 : (levelSmash Z).map (PointedSSet.addBasepoint.map (SSet.boundary.ι 1)) ≫ h₁ =
      (levelSmash Z).map (PointedSSet.addBasepoint.map (SSet.boundary.ι 1)) ≫ h₂) :
    h₁ = h₂ := by
  let adj := levelSmashAddBasepointAdj Z
  apply (adj.homEquiv (SSet.boundary.{0} 1) B).injective
  apply SSet.boundary.hom_ext
  intro j
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left]
  fin_cases j
  · exact congrArg (adj.homEquiv Δ[0] B) h0
  · exact congrArg (adj.homEquiv Δ[0] B) h1

/-- A spectrum-level cylinder homotopy from `f : A ⟶ B` to `0` implies `IsStablyNullhomotopic f`.
-/
theorem isStablyNullhomotopic_of_cylinderHomotopy {A B : SymmetricSpectrum} {f : A ⟶ B}
    (H : (levelSmash A).obj (PointedSSet.addBasepoint.obj Δ[1]) ⟶ B)
    (h₀ : cylinderIotaZero A ≫ H = f) (h₁ : cylinderIotaOne A ≫ H = 0) :
    IsStablyNullhomotopic f := by
  let QA := cofibrantReplacement.obj A
  let QB := cofibrantReplacement.obj B
  let πA : QA ⟶ A := cofibrantReplacementπ.app A
  let πB : QB ⟶ B := cofibrantReplacementπ.app B
  let u := cofibrantReplacement.map f
  let v := cofibrantReplacement.map (0 : A ⟶ B)
  let g₀ := (levelSmashStdSimplexZeroIso QA).hom ≫ v
  let g₁ := (levelSmashStdSimplexZeroIso QA).hom ≫ u
  let φ := cylinderBoundaryMap g₀ g₁
  have hface₀ : (levelSmash QA).map (PointedSSet.addBasepoint.map (SSet.boundary.ι 0)) ≫ φ =
      g₀ := by
    simpa only [Fin.zero_eta, Fin.isValue, zero_ne_one, ↓reduceIte] using
      cylinderBoundaryMap_ι g₀ g₁ 0
  have hface₁ : (levelSmash QA).map (PointedSSet.addBasepoint.map (SSet.boundary.ι 1)) ≫ φ =
      g₁ := by
    simpa only [Fin.mk_one, Fin.isValue, ↓reduceIte] using
      cylinderBoundaryMap_ι g₀ g₁ 1
  let H' : (levelSmash QA).obj (PointedSSet.addBasepoint.obj Δ[1]) ⟶ B :=
    (levelSmashRight (PointedSSet.addBasepoint.obj Δ[1])).map πA ≫ H
  have hcomm : (levelSmashRight (PointedSSet.addBasepoint.obj Δ[0])).map πA =
      (levelSmashStdSimplexZeroIso QA).hom ≫ πA ≫ (levelSmashStdSimplexZeroIso A).inv := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv _).2 (levelSmashRight_comp_levelSmashStdSimplexZeroIso_hom πA)
  have hδ (j : Fin 2) :
      (levelSmash QA).map (PointedSSet.addBasepoint.map (SSet.boundary.ι j)) ≫
          (levelSmash QA).map (PointedSSet.addBasepoint.map (SSet.boundary.{0} 1).ι) ≫ H' =
        (levelSmashStdSimplexZeroIso QA).hom ≫ πA ≫ (levelSmashStdSimplexZeroIso A).inv ≫
          (levelSmash A).map (PointedSSet.addBasepoint.map (SSet.stdSimplex.δ j)) ≫ H := by
    rw [← (levelSmash QA).map_comp_assoc, ← PointedSSet.addBasepoint.map_comp,
      SSet.boundary.ι_ι]
    dsimp only [H']
    rw [← Category.assoc, levelSmash_map_comp_levelSmashRight_map, hcomm, Category.assoc,
      Category.assoc, Category.assoc]
  have hsq : φ ≫ πB =
      (levelSmash QA).map (PointedSSet.addBasepoint.map (SSet.boundary.{0} 1).ι) ≫ H' := by
    apply levelSmash_addBasepoint_boundary_hom_ext
    · rw [← Category.assoc, hface₀, hδ 0]
      dsimp only [g₀]
      rw [Category.assoc, cofibrantReplacementπ.naturality 0, Functor.id_map,
        ← Category.assoc (levelSmashStdSimplexZeroIso A).inv, ← cylinderIotaOne_def, h₁]
    · rw [← Category.assoc, hface₁, hδ 1]
      dsimp only [g₁]
      rw [Category.assoc, cofibrantReplacementπ.naturality f, Functor.id_map,
        ← Category.assoc (levelSmashStdSimplexZeroIso A).inv, ← cylinderIotaZero_def, h₀]
  obtain ⟨⟨l⟩⟩ := (MorphismProperty.hasLiftingProperty_of_wfs _ _
    (projectiveCofibrations_levelSmash_addBasepoint_map QA (SSet.boundary.{0} 1).ι)
    (levelTrivialFibrations_cofibrantReplacementπ_app B)).sq_hasLift ⟨hsq⟩
  have hl₀ : cylinderIotaZero QA ≫ l.l = u := by
    rw [cylinderIotaZero_def, Category.assoc, ← SSet.boundary.ι_ι 1,
      PointedSSet.addBasepoint.map_comp, (levelSmash QA).map_comp_assoc, l.fac_left, hface₁]
    dsimp only [g₁]
    rw [Iso.inv_hom_id_assoc]
  have hl₁ : cylinderIotaOne QA ≫ l.l = v := by
    rw [cylinderIotaOne_def, Category.assoc, ← SSet.boundary.ι_ι 0,
      PointedSSet.addBasepoint.map_comp, (levelSmash QA).map_comp_assoc, l.fac_left, hface₀]
    dsimp only [g₀]
    rw [Iso.inv_hom_id_assoc]
  exact fun E _ ↦ (mappingSpacePreHomotopyOfCylinder l.l hl₀ hl₁ E).mapπ₀_eq

/-- A symmetric spectrum `X` is *stably contractible* if `𝟙 X` is stably nullhomotopic. -/
def IsStablyContractible (X : SymmetricSpectrum) : Prop := IsStablyNullhomotopic (𝟙 X)

/-- Unfolding lemma for `IsStablyContractible`. -/
theorem isStablyContractible_def (X : SymmetricSpectrum) :
    IsStablyContractible X ↔ IsStablyNullhomotopic (𝟙 X) := Iff.rfl

/-- Every zero object of `SymmetricSpectrum` is stably contractible. -/
theorem isStablyContractible_of_isZero {X : SymmetricSpectrum} (hX : IsZero X) :
    IsStablyContractible X := by
  rw [isStablyContractible_def, hX.eq_of_src (𝟙 X) 0]; exact isStablyNullhomotopic_zero X X

/-- The zero symmetric spectrum is stably contractible. -/
@[simp] theorem isStablyContractible_zero : IsStablyContractible (0 : SymmetricSpectrum) :=
  isStablyContractible_of_isZero (isZero_zero SymmetricSpectrum)

/-- Stable contractibility is closed under retracts in `SymmetricSpectrum`. -/
theorem IsStablyContractible.of_retract {X Y : SymmetricSpectrum} (r : Retract X Y)
    (hY : IsStablyContractible Y) : IsStablyContractible X := by
  rw [isStablyContractible_def, ← r.retract, ← Category.comp_id r.i, Category.assoc]
  exact (hY.comp_left r.i).comp_right r.r

/-- Stable contractibility transfers across isomorphisms in `SymmetricSpectrum`. -/
theorem IsStablyContractible.of_iso {X Y : SymmetricSpectrum} (e : X ≅ Y)
    (hY : IsStablyContractible Y) : IsStablyContractible X := hY.of_retract e.retract

/-- Stable contractibility is invariant under isomorphisms in `SymmetricSpectrum`. -/
theorem isStablyContractible_iff_of_iso {X Y : SymmetricSpectrum} (e : X ≅ Y) :
    IsStablyContractible X ↔ IsStablyContractible Y :=
  ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩

/-- A symmetric spectrum `X` is *`E`-homology acyclic* if `Q(X) ⊗ E` is stably contractible. -/
def IsHomologyAcyclic (E X : SymmetricSpectrum) : Prop :=
  IsStablyContractible (cofibrantReplacement.obj X ⊗ E)

/-- Unfolding lemma for `IsHomologyAcyclic`. -/
theorem isHomologyAcyclic_def (E X : SymmetricSpectrum) :
    IsHomologyAcyclic E X ↔ IsStablyContractible (cofibrantReplacement.obj X ⊗ E) := Iff.rfl

private noncomputable def tensorFreeZeroIso (X : SymmetricSpectrum) (K : PointedSSet.{0}) :
    X ⊗ (free 0).obj K ≅ (levelSmash X).obj K :=
  (Mod.tensorFreeIso X).app ((SymmetricSequence.free 0).obj K)

private lemma tensorFreeZeroIso_hom_naturality (X : SymmetricSpectrum) {K L : PointedSSet.{0}}
    (f : K ⟶ L) :
    (X ◁ (free 0).map f) ≫ (tensorFreeZeroIso X L).hom =
      (tensorFreeZeroIso X K).hom ≫ (levelSmash X).map f :=
  (Mod.tensorFreeIso X).hom.naturality ((SymmetricSequence.free 0).map f)

private lemma tensorFreeZeroIso_inv_naturality (X : SymmetricSpectrum) {K L : PointedSSet.{0}}
    (f : K ⟶ L) :
    (levelSmash X).map f ≫ (tensorFreeZeroIso X L).inv =
      (tensorFreeZeroIso X K).inv ≫ (X ◁ (free 0).map f) :=
  (Mod.tensorFreeIso X).inv.naturality ((SymmetricSequence.free 0).map f)

private noncomputable def tensorRightBraiding {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] (A E Z : C) : (A ⊗ E) ⊗ Z ≅ (A ⊗ Z) ⊗ E :=
  α_ A E Z ≪≫ whiskerLeftIso A (β_ E Z) ≪≫ (α_ A Z E).symm

private lemma tensorRightBraiding_hom {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] (A E Z : C) :
    (tensorRightBraiding A E Z).hom =
      (α_ A E Z).hom ≫ A ◁ (β_ E Z).hom ≫ (α_ A Z E).inv := by
  dsimp only [tensorRightBraiding]
  rw [Iso.trans_hom, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]

private lemma tensorRightBraiding_naturality {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] (A E : C) {Z₁ Z₂ : C} (g : Z₁ ⟶ Z₂) :
    ((A ⊗ E) ◁ g) ≫ (tensorRightBraiding A E Z₂).hom =
      (tensorRightBraiding A E Z₁).hom ≫ ((A ◁ g) ▷ E) := by
  rw [tensorRightBraiding_hom, tensorRightBraiding_hom,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    BraidedCategory.braiding_naturality_right, whiskerLeft_comp_assoc,
    associator_inv_naturality_middle, Category.assoc, Category.assoc]

private lemma isoTrans3Naturality {C : Type*} [Category C]
    {X₁ X₂ Y₁ Y₂ Z₁ Z₂ W₁ W₂ : C}
    (a₁ : X₁ ≅ Y₁) (a₂ : X₂ ≅ Y₂)
    (b₁ : Y₁ ≅ Z₁) (b₂ : Y₂ ≅ Z₂)
    (c₁ : Z₁ ≅ W₁) (c₂ : Z₂ ≅ W₂)
    (fX : X₁ ⟶ X₂) (fY : Y₁ ⟶ Y₂) (fZ : Z₁ ⟶ Z₂) (fW : W₁ ⟶ W₂)
    (ha : fX ≫ a₂.hom = a₁.hom ≫ fY)
    (hb : fY ≫ b₂.hom = b₁.hom ≫ fZ)
    (hc : fZ ≫ c₂.hom = c₁.hom ≫ fW) :
    fX ≫ (a₂ ≪≫ b₂ ≪≫ c₂).hom = (a₁ ≪≫ b₁ ≪≫ c₁).hom ≫ fW := by
  simp only [Iso.trans_hom]
  rw [← Category.assoc, ha, Category.assoc, ← Category.assoc fY, hb, Category.assoc,
    Category.assoc, hc]
  simp only [Category.assoc]

private noncomputable def levelSmashTensorRightApp (A E : SymmetricSpectrum) (K : PointedSSet.{0}) :
    (levelSmash (A ⊗ E)).obj K ≅ (levelSmash A).obj K ⊗ E :=
  (tensorFreeZeroIso (A ⊗ E) K).symm ≪≫
    tensorRightBraiding A E ((free 0).obj K) ≪≫
    whiskerRightIso (tensorFreeZeroIso A K) E

private lemma levelSmashTensorRightApp_naturality (A E : SymmetricSpectrum)
    {K L : PointedSSet.{0}} (f : K ⟶ L) :
    (levelSmash (A ⊗ E)).map f ≫ (levelSmashTensorRightApp A E L).hom =
      (levelSmashTensorRightApp A E K).hom ≫ ((levelSmash A).map f ▷ E) :=
  isoTrans3Naturality
    (tensorFreeZeroIso (A ⊗ E) K).symm (tensorFreeZeroIso (A ⊗ E) L).symm
    (tensorRightBraiding A E ((free 0).obj K)) (tensorRightBraiding A E ((free 0).obj L))
    (whiskerRightIso (tensorFreeZeroIso A K) E) (whiskerRightIso (tensorFreeZeroIso A L) E)
    ((levelSmash (A ⊗ E)).map f) ((A ⊗ E) ◁ (free 0).map f)
    ((A ◁ (free 0).map f) ▷ E) ((levelSmash A).map f ▷ E)
    (tensorFreeZeroIso_inv_naturality (A ⊗ E) f)
    (tensorRightBraiding_naturality A E ((free 0).map f))
    (by rw [whiskerRightIso_hom, whiskerRightIso_hom, ← comp_whiskerRight,
      tensorFreeZeroIso_hom_naturality A f, comp_whiskerRight])

/-- The zero symmetric spectrum is `E`-homology acyclic for every symmetric spectrum `E`. -/
theorem isHomologyAcyclic_zero (E : SymmetricSpectrum) :
    IsHomologyAcyclic E (0 : SymmetricSpectrum) := by
  let A := cofibrantReplacement.obj (0 : SymmetricSpectrum)
  obtain ⟨H, hH₀, hH₁, -⟩ := exists_cylinder_homotopy_of_levelTrivialFibrations
    (levelTrivialFibrations_cofibrantReplacementπ_app (0 : SymmetricSpectrum))
    (𝟙 A) (0 : A ⟶ A) ((isZero_zero SymmetricSpectrum).eq_of_tgt _ _)
    (projectiveCofibrations_levelSmash_addBasepoint_map A (SSet.boundary.{0} 1).ι)
  let φ : A ⊗ E ≅ A ⊗ E :=
    (levelSmashStdSimplexZeroIso (A ⊗ E)).symm ≪≫
      levelSmashTensorRightApp A E (PointedSSet.addBasepoint.obj Δ[0]) ≪≫
      whiskerRightIso (levelSmashStdSimplexZeroIso A) E
  let H_E : (levelSmash (A ⊗ E)).obj (PointedSSet.addBasepoint.obj Δ[1]) ⟶ A ⊗ E :=
    (levelSmashTensorRightApp A E (PointedSSet.addBasepoint.obj Δ[1])).hom ≫ (H ▷ E) ≫ φ.inv
  have hE (j : Fin 2) :
      (levelSmashStdSimplexZeroIso (A ⊗ E)).inv ≫
        (levelSmash (A ⊗ E)).map (PointedSSet.addBasepoint.map (SSet.stdSimplex.δ j)) ≫ H_E =
      (levelSmashStdSimplexZeroIso (A ⊗ E)).inv ≫
        (levelSmashTensorRightApp A E (PointedSSet.addBasepoint.obj Δ[0])).hom ≫
        (((levelSmash A).map (PointedSSet.addBasepoint.map (SSet.stdSimplex.δ j)) ≫ H) ▷ E) ≫
        φ.inv := by
    dsimp only [H_E]
    rw [← Category.assoc ((levelSmash (A ⊗ E)).map _), levelSmashTensorRightApp_naturality A E,
      Category.assoc, ← comp_whiskerRight_assoc]
  have h0' : (levelSmash A).map (PointedSSet.addBasepoint.map (SSet.stdSimplex.δ (1 : Fin 2))) ≫
      H = (levelSmashStdSimplexZeroIso A).hom :=
    ((Iso.inv_comp_eq _).1 (by rw [← Category.assoc, ← cylinderIotaZero_def, hH₀])).trans
      (Category.comp_id _)
  have h1' : (levelSmash A).map (PointedSSet.addBasepoint.map (SSet.stdSimplex.δ (0 : Fin 2))) ≫
      H = 0 :=
    ((Iso.inv_comp_eq _).1 (by rw [← Category.assoc, ← cylinderIotaOne_def, hH₁])).trans comp_zero
  have hE₀ : cylinderIotaZero (A ⊗ E) ≫ H_E = 𝟙 (A ⊗ E) := by
    rw [cylinderIotaZero_def, Category.assoc, hE 1, h0']
    simpa only [φ, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc] using
      φ.hom_inv_id
  have hE₁ : cylinderIotaOne (A ⊗ E) ≫ H_E = 0 := by
    rw [cylinderIotaOne_def, Category.assoc, hE 0, h1', zero_whiskerRight, zero_comp, comp_zero,
      comp_zero]
  exact isStablyNullhomotopic_of_cylinderHomotopy H_E hE₀ hE₁
end StableNullhomotopy

/-! ### 3. Iterated smash powers, smash nilpotence, sphere suspensions, and stable equivalence -/

/-- The `k`-fold iterated smash power `X^{\wedge k}`, reusing `TauCeti.tensorPow`. -/
@[expose, reducible] noncomputable def smashPowObj (X : SymmetricSpectrum) (k : ℕ) :
    SymmetricSpectrum := TauCeti.tensorPow X k

/-- Unfolding lemma for `smashPowObj`. -/
theorem smashPowObj_def (X : SymmetricSpectrum) (k : ℕ) :
    smashPowObj X k = TauCeti.tensorPow X k := rfl

/-- The `0`-th smash power of `X` is the sphere spectrum `𝟙_ SymmetricSpectrum`. -/
theorem smashPowObj_zero (X : SymmetricSpectrum) :
    smashPowObj X 0 = 𝟙_ SymmetricSpectrum := rfl

/-- The `(k + 1)`-st smash power of `X` is `X ⊗ smashPowObj X k`. -/
theorem smashPowObj_succ (X : SymmetricSpectrum) (k : ℕ) :
    smashPowObj X (k + 1) = X ⊗ smashPowObj X k := rfl

/-- The `k`-fold iterated smash power `f^{\wedge k}`, reusing `TauCeti.tensorPowMap`. -/
noncomputable def smashPowMap {X Y : SymmetricSpectrum} (f : X ⟶ Y) (k : ℕ) :
    smashPowObj X k ⟶ smashPowObj Y k := TauCeti.tensorPowMap f k

/-- Unfolding lemma for `smashPowMap`. -/
theorem smashPowMap_def {X Y : SymmetricSpectrum} (f : X ⟶ Y) (k : ℕ) :
    smashPowMap f k = TauCeti.tensorPowMap f k := by unfold smashPowMap; rfl

/-- The `0`-th smash power of any morphism is the identity on the sphere spectrum. -/
@[simp] theorem smashPowMap_zero {X Y : SymmetricSpectrum} (f : X ⟶ Y) :
    smashPowMap f 0 = 𝟙 (𝟙_ SymmetricSpectrum) := by
  unfold smashPowMap; exact TauCeti.tensorPowMap_zero f

/-- The `(k + 1)`-st smash power of `f` is `f ⊗ₘ smashPowMap f k`. -/
@[simp] theorem smashPowMap_succ {X Y : SymmetricSpectrum} (f : X ⟶ Y) (k : ℕ) :
    smashPowMap f (k + 1) = f ⊗ₘ smashPowMap f k := by
  unfold smashPowMap; exact TauCeti.tensorPowMap_succ f k

/-- The `k`-th smash power of an identity morphism is the identity on `smashPowObj X k`. -/
@[simp] theorem smashPowMap_id (X : SymmetricSpectrum) (k : ℕ) :
    smashPowMap (𝟙 X) k = 𝟙 (smashPowObj X k) := TauCeti.tensorPowMap_id X k

/-- Taking `k`-th smash powers is functorial with respect to composition. -/
@[simp, reassoc] theorem smashPowMap_comp {X Y Z : SymmetricSpectrum} (f : X ⟶ Y) (g : Y ⟶ Z)
    (k : ℕ) : smashPowMap (f ≫ g) k = smashPowMap f k ≫ smashPowMap g k :=
  TauCeti.tensorPowMap_comp f g k

/-- Canonical isomorphism `𝕊^{\wedge k} ≅ 𝕊` for every `k : ℕ`. -/
noncomputable def smashPowUnitIso :
    (k : ℕ) → smashPowObj (𝟙_ SymmetricSpectrum) k ≅ 𝟙_ SymmetricSpectrum
  | 0 => Iso.refl _
  | k + 1 => whiskerLeftIso (𝟙_ SymmetricSpectrum) (smashPowUnitIso k) ≪≫ λ_ (𝟙_ SymmetricSpectrum)

/-- A morphism `f : X ⟶ Y` is *smash-nilpotent* if `f^{\wedge k}` is stably nullhomotopic for
some `k ≥ 1`. -/
def IsSmashNilpotent {X Y : SymmetricSpectrum} (f : X ⟶ Y) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ IsStablyNullhomotopic (smashPowMap f k)

/-- Unfolding lemma for `IsSmashNilpotent`. -/
theorem isSmashNilpotent_def {X Y : SymmetricSpectrum} (f : X ⟶ Y) :
    IsSmashNilpotent f ↔ ∃ k : ℕ, 1 ≤ k ∧ IsStablyNullhomotopic (smashPowMap f k) := Iff.rfl

/-- The `d`-sphere suspension symmetric spectrum `Σ^∞ S^d = F_0((S^1)^{\wedge d})`. -/
noncomputable def sphereSuspension (d : ℕ) : SymmetricSpectrum :=
  (free 0).obj (PointedSSet.circle.smashPow (Fin d))

/-- Unfolding lemma for `sphereSuspension`. -/
theorem sphereSuspension_def (d : ℕ) :
    sphereSuspension d = (free 0).obj (PointedSSet.circle.smashPow (Fin d)) := by
  unfold sphereSuspension; rfl

/-- Every sphere suspension spectrum `Σ^∞ S^d` is projectively cofibrant. -/
instance isProjectivelyCofibrant_sphereSuspension (d : ℕ) :
    (sphereSuspension d).IsProjectivelyCofibrant :=
  isProjectivelyCofibrant_free_obj 0 (PointedSSet.circle.smashPow (Fin d))

/-- Canonical isomorphism `Σ^∞ S^0 ≅ 𝕊`. -/
noncomputable def sphereSuspensionZeroIso : sphereSuspension 0 ≅ 𝟙_ SymmetricSpectrum :=
  (free 0).mapIso (PointedSSet.smashPowUnitIso PointedSSet.circle (Fin 0)).symm ≪≫
    suspensionUnitIso

/-- Two symmetric spectra are *stably equivalent* if their images in `stableHoCategory` are
isomorphic. -/
def StablyEquivalent (X Y : SymmetricSpectrum) : Prop :=
  Nonempty (stableHoFunctor.obj X ≅ stableHoFunctor.obj Y)

/-- Unfolding lemma for `StablyEquivalent`. -/
theorem stablyEquivalent_def (X Y : SymmetricSpectrum) :
    StablyEquivalent X Y ↔ Nonempty (stableHoFunctor.obj X ≅ stableHoFunctor.obj Y) := Iff.rfl

/-- Reflexivity of `StablyEquivalent`. -/
theorem StablyEquivalent.refl (X : SymmetricSpectrum) : StablyEquivalent X X := ⟨Iso.refl _⟩

/-- Symmetry of `StablyEquivalent`. -/
theorem StablyEquivalent.symm {X Y : SymmetricSpectrum} (h : StablyEquivalent X Y) :
    StablyEquivalent Y X := let ⟨e⟩ := h; ⟨e.symm⟩

/-- Transitivity of `StablyEquivalent`. -/
theorem StablyEquivalent.trans {X Y Z : SymmetricSpectrum} (h₁ : StablyEquivalent X Y)
    (h₂ : StablyEquivalent Y Z) : StablyEquivalent X Z := let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨e₁ ≪≫ e₂⟩

/-- Isomorphic symmetric spectra are stably equivalent. -/
theorem StablyEquivalent.of_iso {X Y : SymmetricSpectrum} (e : X ≅ Y) : StablyEquivalent X Y :=
  ⟨stableHoFunctor.mapIso e⟩

/-- A stable homotopy equivalence induces a stable equivalence. -/
theorem StablyEquivalent.of_isStableHomotopyEquivalence {X Y : SymmetricSpectrum} (f : X ⟶ Y)
    [hf : IsStableHomotopyEquivalence f] : StablyEquivalent X Y := by
  have : IsIso (stableHoFunctor.map f) :=
    stableHomotopyEquivalences.Q_inverts f ((stableHomotopyEquivalences_iff f).2 hf)
  exact ⟨asIso (stableHoFunctor.map f)⟩

/-! ### 4. Mapping cones, stable thick subcategories, finite spectra, and prime ideals -/

/-- The reduced cone `CX` of `X`, collapsing the top end `i_1` of `X ∧ Δ[1]₊` to `0`. -/
@[expose] noncomputable def coneObj (X : SymmetricSpectrum) : SymmetricSpectrum :=
  pushout (cylinderIotaOne X) (0 : X ⟶ (0 : SymmetricSpectrum))

/-- Unfolding lemma for `coneObj`. -/
theorem coneObj_def (X : SymmetricSpectrum) :
    coneObj X = pushout (cylinderIotaOne X) (0 : X ⟶ (0 : SymmetricSpectrum)) := rfl

/-- The canonical base inclusion `X ⟶ CX` into the reduced cone via `i_0`. -/
noncomputable def coneInl (X : SymmetricSpectrum) : X ⟶ coneObj X :=
  cylinderIotaZero X ≫ pushout.inl (cylinderIotaOne X) (0 : X ⟶ (0 : SymmetricSpectrum))

/-- Unfolding lemma for `coneInl`. -/
theorem coneInl_def (X : SymmetricSpectrum) :
    coneInl X =
      cylinderIotaZero X ≫ pushout.inl (cylinderIotaOne X) (0 : X ⟶ (0 : SymmetricSpectrum)) := by
  unfold coneInl; rfl

/-- The mapping cone (cofiber) `C(f) = Y ∪_X CX` of `f : X ⟶ Y`. -/
noncomputable def mappingCone {X Y : SymmetricSpectrum} (f : X ⟶ Y) : SymmetricSpectrum :=
  pushout f (coneInl X)

/-- Unfolding lemma for `mappingCone`. -/
theorem mappingCone_def {X Y : SymmetricSpectrum} (f : X ⟶ Y) :
    mappingCone f = pushout f (coneInl X) := by unfold mappingCone; rfl

/-- A *stable thick subcategory* of `SymmetricSpectrum`: contains `0`, closed under retracts in
`stableHoCategory`, invariant under `- ∧ S^1`, and satisfies two-out-of-three on mapping cones. -/
class IsStableThick (P : ObjectProperty SymmetricSpectrum) : Prop where
  /-- Every stable thick subcategory contains `0`. -/
  prop_zero : P (0 : SymmetricSpectrum)
  /-- Closure under retracts in `stableHoCategory`. -/
  prop_of_retract : ∀ {X Y : SymmetricSpectrum},
    Retract (stableHoFunctor.obj X) (stableHoFunctor.obj Y) → P Y → P X
  /-- Invariance under circle suspension `X ↦ X ∧ S^1`. -/
  prop_shift_iff : ∀ X : SymmetricSpectrum, P ((levelSmash X).obj PointedSSet.circle) ↔ P X
  /-- Two-out-of-three on every mapping cone sequence `X ⟶ Y ⟶ C(f)`. -/
  prop_mappingCone_two_of_three : ∀ {X Y : SymmetricSpectrum} (f : X ⟶ Y),
    (P X → P Y → P (mappingCone f)) ∧
      (P X → P (mappingCone f) → P Y) ∧ (P Y → P (mappingCone f) → P X)

/-- Stable thick subcategories are closed under `StablyEquivalent`. -/
theorem IsStableThick.prop_of_stablyEquivalent {P : ObjectProperty SymmetricSpectrum}
    [hP : IsStableThick P] {X Y : SymmetricSpectrum} (h : StablyEquivalent X Y) (hY : P Y) :
    P X := let ⟨e⟩ := h; hP.prop_of_retract e.retract hY

/-- Membership in a stable thick subcategory is invariant under `StablyEquivalent`. -/
theorem IsStableThick.prop_iff_of_stablyEquivalent {P : ObjectProperty SymmetricSpectrum}
    [IsStableThick P] {X Y : SymmetricSpectrum} (h : StablyEquivalent X Y) : P X ↔ P Y :=
  ⟨fun hX ↦ IsStableThick.prop_of_stablyEquivalent h.symm hX,
    fun hY ↦ IsStableThick.prop_of_stablyEquivalent h hY⟩

/-- Membership in a stable thick subcategory is invariant under stable homotopy equivalences. -/
theorem IsStableThick.prop_iff_of_isStableHomotopyEquivalence
    {P : ObjectProperty SymmetricSpectrum} [IsStableThick P] {X Y : SymmetricSpectrum} (f : X ⟶ Y)
    [IsStableHomotopyEquivalence f] : P X ↔ P Y :=
  IsStableThick.prop_iff_of_stablyEquivalent (StablyEquivalent.of_isStableHomotopyEquivalence f)

/-- Membership in a stable thick subcategory is invariant under isomorphisms. -/
theorem IsStableThick.prop_iff_of_iso {P : ObjectProperty SymmetricSpectrum} [IsStableThick P]
    {X Y : SymmetricSpectrum} (e : X ≅ Y) : P X ↔ P Y :=
  IsStableThick.prop_iff_of_stablyEquivalent (StablyEquivalent.of_iso e)

/-- `⊤` is a stable thick subcategory of `SymmetricSpectrum`. -/
instance instIsStableThickTop : IsStableThick (⊤ : ObjectProperty SymmetricSpectrum) where
  prop_zero := trivial; prop_of_retract _ _ := trivial; prop_shift_iff _ := Iff.rfl
  prop_mappingCone_two_of_three _ := ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- Binary intersection of stable thick subcategories is stable thick. -/
instance instIsStableThickInf (P Q : ObjectProperty SymmetricSpectrum) [hP : IsStableThick P]
    [hQ : IsStableThick Q] : IsStableThick (P ⊓ Q) where
  prop_zero := ⟨hP.prop_zero, hQ.prop_zero⟩
  prop_of_retract r h := ⟨hP.prop_of_retract r h.1, hQ.prop_of_retract r h.2⟩
  prop_shift_iff X := and_congr (hP.prop_shift_iff X) (hQ.prop_shift_iff X)
  prop_mappingCone_two_of_three f :=
    ⟨fun hX hY ↦ ⟨(hP.prop_mappingCone_two_of_three f).1 hX.1 hY.1,
        (hQ.prop_mappingCone_two_of_three f).1 hX.2 hY.2⟩,
      fun hX hC ↦ ⟨(hP.prop_mappingCone_two_of_three f).2.1 hX.1 hC.1,
        (hQ.prop_mappingCone_two_of_three f).2.1 hX.2 hC.2⟩,
      fun hY hC ↦ ⟨(hP.prop_mappingCone_two_of_three f).2.2 hY.1 hC.1,
        (hQ.prop_mappingCone_two_of_three f).2.2 hY.2 hC.2⟩⟩

/-- Indexed infimum of stable thick subcategories is stable thick. -/
instance instIsStableThickIInf {ι : Sort*} (P : ι → ObjectProperty SymmetricSpectrum)
    [hP : ∀ i, IsStableThick (P i)] : IsStableThick (⨅ i, P i) where
  prop_zero := by simp only [iInf_apply, iInf_Prop_eq]; exact fun i ↦ (hP i).prop_zero
  prop_of_retract r h := by
    simp only [iInf_apply, iInf_Prop_eq] at h ⊢; exact fun i ↦ (hP i).prop_of_retract r (h i)
  prop_shift_iff X := by
    simp only [iInf_apply, iInf_Prop_eq]; exact forall_congr' fun i ↦ (hP i).prop_shift_iff X
  prop_mappingCone_two_of_three f := by
    simp only [iInf_apply, iInf_Prop_eq]
    exact ⟨fun hX hY i ↦ ((hP i).prop_mappingCone_two_of_three f).1 (hX i) (hY i),
      fun hX hC i ↦ ((hP i).prop_mappingCone_two_of_three f).2.1 (hX i) (hC i),
      fun hY hC i ↦ ((hP i).prop_mappingCone_two_of_three f).2.2 (hY i) (hC i)⟩

/-- Arbitrary set infimum of stable thick subcategories is stable thick. -/
theorem isStableThick_sInf {S : Set (ObjectProperty SymmetricSpectrum)}
    (hS : ∀ P ∈ S, IsStableThick P) : IsStableThick (sInf S) := by
  rw [sInf_eq_iInf]; have (P : S) : IsStableThick P.1 := hS P.1 P.2
  simpa only [iInf_subtype] using (inferInstance : IsStableThick (⨅ P : S, P.1))

/-- The stable thick subcategory of *finite symmetric spectra*: the smallest stable thick
subcategory containing `𝕊 = 𝟙_ SymmetricSpectrum`. -/
def IsFiniteSpectrum : ObjectProperty SymmetricSpectrum :=
  sInf {P : ObjectProperty SymmetricSpectrum | IsStableThick P ∧ P (𝟙_ SymmetricSpectrum)}

/-- Unfolding lemma for `IsFiniteSpectrum`. -/
theorem isFiniteSpectrum_def : IsFiniteSpectrum =
    sInf {P : ObjectProperty SymmetricSpectrum | IsStableThick P ∧ P (𝟙_ SymmetricSpectrum)} := by
  unfold IsFiniteSpectrum; rfl

/-- Characterization of `IsFiniteSpectrum` via stable thick subcategories containing `𝕊`. -/
theorem isFiniteSpectrum_iff (X : SymmetricSpectrum) : IsFiniteSpectrum X ↔
    ∀ P : ObjectProperty SymmetricSpectrum, IsStableThick P → P (𝟙_ SymmetricSpectrum) → P X := by
  simp [IsFiniteSpectrum]

/-- `IsFiniteSpectrum` is a stable thick subcategory of `SymmetricSpectrum`. -/
instance instIsStableThickIsFiniteSpectrum : IsStableThick IsFiniteSpectrum :=
  isStableThick_sInf fun _ hP ↦ hP.1

/-- The sphere spectrum `𝕊 = 𝟙_ SymmetricSpectrum` is a finite symmetric spectrum. -/
@[simp] theorem isFiniteSpectrum_unit : IsFiniteSpectrum (𝟙_ SymmetricSpectrum) :=
  (isFiniteSpectrum_iff _).2 fun _ _ hunit ↦ hunit

/-- The zero symmetric spectrum is a finite symmetric spectrum. -/
@[simp] theorem isFiniteSpectrum_zero : IsFiniteSpectrum (0 : SymmetricSpectrum) :=
  instIsStableThickIsFiniteSpectrum.prop_zero

/-- A stable thick subcategory contains all finite spectra iff it contains `𝕊`. -/
@[simp] theorem isFiniteSpectrum_le_iff {P : ObjectProperty SymmetricSpectrum}
    [hP : IsStableThick P] : IsFiniteSpectrum ≤ P ↔ P (𝟙_ SymmetricSpectrum) :=
  ⟨fun h ↦ h _ isFiniteSpectrum_unit, fun hunit X hX ↦ (isFiniteSpectrum_iff X).1 hX P hP hunit⟩

/-- A *prime thick smash ideal* of finite symmetric spectra: a proper stable thick subcategory
`P ≤ IsFiniteSpectrum` satisfying `P(Q(X) ⊗ Q(Y)) ↔ P X ∨ P Y` for finite `X, Y`. -/
def IsPrimeThickSmashIdeal (P : ObjectProperty SymmetricSpectrum) : Prop :=
  IsStableThick P ∧ P ≤ IsFiniteSpectrum ∧ ¬ P (𝟙_ SymmetricSpectrum) ∧
    ∀ {X Y : SymmetricSpectrum}, IsFiniteSpectrum X → IsFiniteSpectrum Y →
      (P (cofibrantReplacement.obj X ⊗ cofibrantReplacement.obj Y) ↔ P X ∨ P Y)

/-- Unfolding lemma for `IsPrimeThickSmashIdeal`. -/
theorem isPrimeThickSmashIdeal_def (P : ObjectProperty SymmetricSpectrum) :
    IsPrimeThickSmashIdeal P ↔
      IsStableThick P ∧ P ≤ IsFiniteSpectrum ∧ ¬ P (𝟙_ SymmetricSpectrum) ∧
        ∀ {X Y : SymmetricSpectrum}, IsFiniteSpectrum X → IsFiniteSpectrum Y →
          (P (cofibrantReplacement.obj X ⊗ cofibrantReplacement.obj Y) ↔ P X ∨ P Y) := Iff.rfl

/-- Specification predicate for the Hopkins–Smith chromatic tower at a prime `p`. -/
def IsHopkinsSmithTower (p : ℕ) (C : ℕ → ObjectProperty SymmetricSpectrum) : Prop :=
  C 0 = IsFiniteSpectrum ∧ C 1 = IsFiniteSpectrum ⊓ IsHomologyAcyclic (eilenbergMacLane ℚ) ∧
  (⨅ n, C n) = IsFiniteSpectrum ⊓ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) ∧
  (∀ n, IsStableThick (C n) ∧ C n ≤ IsFiniteSpectrum) ∧ (∀ n, C (n + 1) < C n) ∧
  (∀ n, 1 ≤ n → IsPrimeThickSmashIdeal (C n)) ∧
  IsPrimeThickSmashIdeal (IsFiniteSpectrum ⊓ IsHomologyAcyclic (eilenbergMacLane (ZMod p))) ∧
  (∀ P : ObjectProperty SymmetricSpectrum, IsStableThick P → P ≤ IsFiniteSpectrum →
    (IsFiniteSpectrum ⊓ IsHomologyAcyclic (eilenbergMacLane (ZMod p))) ≤ P →
    P = IsFiniteSpectrum ⊓ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) ∨ ∃ n, P = C n)

/-- Unfolding lemma for `IsHopkinsSmithTower`. -/
theorem isHopkinsSmithTower_def (p : ℕ) (C : ℕ → ObjectProperty SymmetricSpectrum) :
    IsHopkinsSmithTower p C ↔
      C 0 = IsFiniteSpectrum ∧ C 1 = IsFiniteSpectrum ⊓ IsHomologyAcyclic (eilenbergMacLane ℚ) ∧
      (⨅ n, C n) = IsFiniteSpectrum ⊓ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) ∧
      (∀ n, IsStableThick (C n) ∧ C n ≤ IsFiniteSpectrum) ∧ (∀ n, C (n + 1) < C n) ∧
      (∀ n, 1 ≤ n → IsPrimeThickSmashIdeal (C n)) ∧
      IsPrimeThickSmashIdeal (IsFiniteSpectrum ⊓ IsHomologyAcyclic (eilenbergMacLane (ZMod p))) ∧
      (∀ P : ObjectProperty SymmetricSpectrum, IsStableThick P → P ≤ IsFiniteSpectrum →
        (IsFiniteSpectrum ⊓ IsHomologyAcyclic (eilenbergMacLane (ZMod p))) ≤ P →
        P = IsFiniteSpectrum ⊓ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) ∨ ∃ n, P = C n) :=
  Iff.rfl

private lemma hopkinsSmithTower_le_step {p : ℕ} {C C' : ℕ → ObjectProperty SymmetricSpectrum}
    (hC : IsHopkinsSmithTower p C) (hC' : IsHopkinsSmithTower p C') {n : ℕ} (ih : C n = C' n) :
    C (n + 1) ≤ C' (n + 1) := by
  have hanti' : StrictAnti C' := strictAnti_nat_of_succ_lt hC'.2.2.2.2.1
  have hmod : IsFiniteSpectrum ⊓ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) ≤ C (n + 1) := by
    rw [← hC.2.2.1]; exact iInf_le C (n + 1)
  rcases hC'.2.2.2.2.2.2.2 (C (n + 1)) (hC.2.2.2.1 (n + 1)).1 (hC.2.2.2.1 (n + 1)).2 hmod with
    hbot | ⟨m, hm⟩
  · exfalso
    have hle : C (n + 1) ≤ C (n + 2) := by rw [hbot, ← hC.2.2.1]; exact iInf_le C (n + 2)
    exact not_lt_of_ge hle (hC.2.2.2.2.1 (n + 1))
  · have hlt : C' m < C' n := by rw [← hm, ← ih]; exact hC.2.2.2.2.1 n
    have hnm : n + 1 ≤ m := by
      by_contra! hmn; exact not_lt_of_ge (hanti'.antitone (Nat.le_of_lt_succ hmn)) hlt
    rw [hm]; exact hanti'.antitone hnm

/-- Under standard Lean axioms, uniqueness of the Hopkins–Smith chromatic tower. -/
theorem eq_of_isHopkinsSmithTower {p : ℕ} {C C' : ℕ → ObjectProperty SymmetricSpectrum}
    (hC : IsHopkinsSmithTower p C) (hC' : IsHopkinsSmithTower p C') : C = C' := by
  funext n; induction n with
  | zero => exact hC.1.trans hC'.1.symm
  | succ n ih =>
    exact le_antisymm (hopkinsSmithTower_le_step hC hC' ih)
      (hopkinsSmithTower_le_step hC' hC ih.symm)

/-! ### 5. Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples
-/

section BaseCasesAndSharpness
open Simplicial
private lemma tensorPowMap_one_eq {C : Type*} [Category C] [MonoidalCategory C] {X Y : C}
    (f : X ⟶ Y) :
    TauCeti.tensorPowMap f 1 = (ρ_ X).hom ≫ f ≫ (ρ_ Y).inv := by
  rw [TauCeti.tensorPowMap_succ, TauCeti.tensorPowMap_zero, tensorHom_id]
  change f ▷ 𝟙_ C = (ρ_ X).hom ≫ f ≫ (ρ_ Y).inv
  rw [← Category.assoc, Iso.eq_comp_inv]; exact rightUnitor_naturality f

private lemma tensorPowMap_two_eq {C : Type*} [Category C] [MonoidalCategory C] {X Y : C}
    (f : X ⟶ Y) :
    TauCeti.tensorPowMap f 2 = (X ◁ (ρ_ X).hom) ≫ (f ⊗ₘ f) ≫ (Y ◁ (ρ_ Y).inv) := by
  change TauCeti.tensorPowMap f (1 + 1) = _
  rw [TauCeti.tensorPowMap_succ, tensorPowMap_one_eq, ← id_tensorHom, ← id_tensorHom,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]

/-- Base case (under standard Lean axioms) for nilpotence: any stably nullhomotopic morphism is
smash-nilpotent. -/
theorem isSmashNilpotent_of_isStablyNullhomotopic {X Y : SymmetricSpectrum} {f : X ⟶ Y}
    (hf : IsStablyNullhomotopic f) : IsSmashNilpotent f :=
  ⟨1, le_rfl, by
    rw [smashPowMap_def, tensorPowMap_one_eq]
    exact (hf.comp_right (ρ_ Y).inv).comp_left (ρ_ X).hom⟩

/-- Base case (under standard Lean axioms) for nilpotence: every zero morphism is smash-nilpotent.
-/
theorem isSmashNilpotent_zero (X Y : SymmetricSpectrum) : IsSmashNilpotent (0 : X ⟶ Y) :=
  isSmashNilpotent_of_isStablyNullhomotopic (isStablyNullhomotopic_zero X Y)

/-- Base case (under standard Lean axioms) for nilpotence: if `f ⊗ₘ f` is stably nullhomotopic, `f`
is smash-nilpotent.
-/
theorem isSmashNilpotent_of_smashSquare_null {X Y : SymmetricSpectrum} {f : X ⟶ Y}
    (hf : IsStablyNullhomotopic (f ⊗ₘ f)) : IsSmashNilpotent f :=
  ⟨2, by omega, by
    rw [smashPowMap_def, tensorPowMap_two_eq]
    exact (hf.comp_right (Y ◁ (ρ_ Y).inv)).comp_left (X ◁ (ρ_ X).hom)⟩

private def π₀EquivOfIso {X Y : SSet.{0}} (e : X ≅ Y) : SSet.π₀ X ≃ SSet.π₀ Y where
  toFun := SSet.mapπ₀ e.hom; invFun := SSet.mapπ₀ e.inv
  left_inv c := by rw [← SSet.mapπ₀_comp_apply, e.hom_inv_id, SSet.mapπ₀_id_apply]
  right_inv c := by rw [← SSet.mapπ₀_comp_apply, e.inv_hom_id, SSet.mapπ₀_id_apply]

private lemma subsingleton_π₀_mappingSpace_initial (E : SymmetricSpectrum) :
    Subsingleton (SSet.π₀ ((mappingSpace (⊥_ SymmetricSpectrum)).obj E).right) := by
  have h0 : Subsingleton (((mappingSpace (⊥_ SymmetricSpectrum)).obj E).right _⦋0⦌) :=
    ((mappingSpaceSimplexEquiv (⊥_ SymmetricSpectrum) E ⦋0⦌).trans
      ((levelSmashStdSimplexZeroIso (⊥_ SymmetricSpectrum)).homCongr (Iso.refl E))).subsingleton
  refine ⟨fun c₁ c₂ ↦ ?_⟩
  obtain ⟨x₁, rfl⟩ := SSet.π₀.mk_surjective c₁; obtain ⟨x₂, rfl⟩ := SSet.π₀.mk_surjective c₂
  exact congrArg SSet.π₀.mk (h0.elim x₁ x₂)

private lemma mapπ₀_mappingSpacePre_zero_eq {X Y : SymmetricSpectrum} (E : SymmetricSpectrum)
    (c₁ c₂ : SSet.π₀ ((mappingSpace Y).obj E).right) :
    SSet.mapπ₀ (mappingSpacePre (0 : X ⟶ Y) E).right c₁ =
      SSet.mapπ₀ (mappingSpacePre (0 : X ⟶ Y) E).right c₂ := by
  have hfac : (0 : X ⟶ Y) = isZero_initial.from_ X ≫ isZero_initial.to_ Y := by
    rw [← isZero_initial.eq_of_src (0 : ⊥_ SymmetricSpectrum ⟶ Y) (isZero_initial.to_ Y), comp_zero]
  rw [hfac, mappingSpacePre_comp, Under.comp_right, SSet.mapπ₀_comp_apply, SSet.mapπ₀_comp_apply]
  exact congrArg _ ((subsingleton_π₀_mappingSpace_initial E).elim _ _)

private noncomputable def mappingSpaceUnitEilenbergMacLaneπ₀Equiv (R : Type) [CommRing R] :
    SSet.π₀ ((mappingSpace (𝟙_ SymmetricSpectrum)).obj (eilenbergMacLane R)).right ≃ R :=
  let eS : ((mappingSpace (𝟙_ SymmetricSpectrum)).obj (eilenbergMacLane R)).right ≅
      ((mappingSpace ((free 0).obj (𝟙_ PointedSSet.{0}))).obj (eilenbergMacLane R)).right :=
    PointedSSet.forgetBasepoint.mapIso
      { hom := mappingSpacePre suspensionUnitIso.hom (eilenbergMacLane R)
        inv := mappingSpacePre suspensionUnitIso.inv (eilenbergMacLane R)
        hom_inv_id := by rw [← mappingSpacePre_comp, Iso.inv_hom_id, mappingSpacePre_id]
        inv_hom_id := by rw [← mappingSpacePre_comp, Iso.hom_inv_id, mappingSpacePre_id] }
  ((π₀EquivOfIso eS).trans (π₀EquivOfIso (PointedSSet.forgetBasepoint.mapIso
    (freeUnitMappingSpaceIso 0 (eilenbergMacLane R))))).trans (eilenbergMacLaneπ₀LevelZeroEquiv R)

private noncomputable def mappingSpaceVertex {A E : SymmetricSpectrum} (h : A ⟶ E) :
    ((mappingSpace A).obj E).right _⦋0⦌ :=
  ((unitHomMappingSpaceEquiv A E).symm h).right.app (op ⦋0⦌)
    (PointedSSet.tensorUnitSimplex (op ⦋0⦌))

private lemma mappingSpacePre_app_mappingSpaceVertex {A B E : SymmetricSpectrum} (f : A ⟶ B)
    (h : B ⟶ E) :
    (mappingSpacePre f E).right.app (op ⦋0⦌) (mappingSpaceVertex h) =
      mappingSpaceVertex (f ≫ h) := by
  change ((unitHomMappingSpaceEquiv B E).symm h ≫ mappingSpacePre f E).right.app (op ⦋0⦌)
      (PointedSSet.tensorUnitSimplex (op ⦋0⦌)) = _
  rw [unitHomMappingSpaceEquiv_symm_comp]; rfl

private lemma mappingSpaceVertex_surjective (A E : SymmetricSpectrum) :
    Function.Surjective (mappingSpaceVertex (A := A) (E := E)) := fun x ↦ by
  let g : 𝟙_ PointedSSet.{0} ⟶ (mappingSpace A).obj E :=
    PointedSSet.addBasepointObj₀Iso.inv ≫
      (PointedSSet.addBasepointHomEquiv Δ[0] ((mappingSpace A).obj E)).symm
        (SSet.yonedaEquiv.symm x)
  refine ⟨unitHomMappingSpaceEquiv A E g, ?_⟩
  dsimp only [mappingSpaceVertex]; rw [Equiv.symm_apply_apply]
  change ((PointedSSet.addBasepointHomEquiv Δ[0] ((mappingSpace A).obj E)).symm
      (SSet.yonedaEquiv.symm x)).right.app (op ⦋0⦌)
      (PointedSSet.addBasepointObj₀Iso.inv.right.app (op ⦋0⦌)
        (PointedSSet.tensorUnitSimplex (op ⦋0⦌))) = x
  rw [PointedSSet.addBasepointObj₀Iso_inv_right_app_tensorUnitSimplex,
    PointedSSet.addBasepointHomEquiv_symm_app_some,
    show SSet.stdSimplex.const 0 0 (op ⦋0⦌) = SSet.yonedaEquiv (𝟙 _) from
      SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _), SSet.yonedaEquiv_symm_app_id]

/-- The sphere spectrum `𝕊 = 𝟙_ SymmetricSpectrum` is not stably contractible, detected by `Hℤ`. -/
theorem not_isStablyContractible_unit : ¬ IsStablyContractible (𝟙_ SymmetricSpectrum) := by
  intro hunit
  have heq := (isStablyNullhomotopic_iff_of_cofibrant (𝟙 (𝟙_ SymmetricSpectrum))).1 hunit
    (eilenbergMacLane ℤ)
  obtain ⟨c₁, c₂, hne⟩ :=
    @Equiv.nontrivial _ _ (mappingSpaceUnitEilenbergMacLaneπ₀Equiv ℤ) inferInstance
  have hc₁ := congrFun heq c₁; have hc₂ := congrFun heq c₂
  simp only [mappingSpacePre_id, Under.id_right, SSet.mapπ₀_id_apply] at hc₁ hc₂
  exact hne (hc₁.trans ((mapπ₀_mappingSpacePre_zero_eq (eilenbergMacLane ℤ) c₁ c₂).trans hc₂.symm))

/-- Sharpness witness (under standard Lean axioms) for positive-degree smash-nilpotence:
at degree `0`, the identity `𝟙 𝕊 : 𝕊 ⟶ 𝕊` is not smash-nilpotent. -/
theorem not_isSmashNilpotent_id_unit : ¬ IsSmashNilpotent (𝟙 (𝟙_ SymmetricSpectrum)) := by
  rintro ⟨k, -, hk⟩; rw [smashPowMap_id] at hk
  exact not_isStablyContractible_unit (IsStablyContractible.of_iso (smashPowUnitIso k).symm hk)

/-- For every nontrivial commutative ring `R`, `HR` is not stably contractible. -/
theorem not_isStablyContractible_eilenbergMacLane (R : Type) [CommRing R] [Nontrivial R] :
    ¬ IsStablyContractible (eilenbergMacLane R) := by
  intro hHR
  obtain ⟨c₁, c₂, hne⟩ :=
    @Equiv.nontrivial _ _ (mappingSpaceUnitEilenbergMacLaneπ₀Equiv R) inferInstance
  obtain ⟨x₁, rfl⟩ := SSet.π₀.mk_surjective c₁; obtain ⟨x₂, rfl⟩ := SSet.π₀.mk_surjective c₂
  obtain ⟨f₁, rfl⟩ := mappingSpaceVertex_surjective (𝟙_ SymmetricSpectrum) (eilenbergMacLane R) x₁
  obtain ⟨f₂, rfl⟩ := mappingSpaceVertex_surjective (𝟙_ SymmetricSpectrum) (eilenbergMacLane R) x₂
  have hnull (f : 𝟙_ SymmetricSpectrum ⟶ eilenbergMacLane R) :
      SSet.mapπ₀ (mappingSpacePre (cofibrantReplacementπ.app (𝟙_ SymmetricSpectrum))
            (eilenbergMacLane R)).right (SSet.π₀.mk (mappingSpaceVertex f)) =
        SSet.mapπ₀ (mappingSpacePre
            (cofibrantReplacement.map (0 : 𝟙_ SymmetricSpectrum ⟶ eilenbergMacLane R))
            (eilenbergMacLane R)).right
          (SSet.π₀.mk (mappingSpaceVertex (cofibrantReplacementπ.app (eilenbergMacLane R)))) := by
    have hfn : IsStablyNullhomotopic f := by
      simpa only [Category.comp_id] using IsStablyNullhomotopic.comp_left f hHR
    have heval := congrFun (hfn (eilenbergMacLane R))
      (SSet.π₀.mk (mappingSpaceVertex (cofibrantReplacementπ.app (eilenbergMacLane R))))
    rw [SSet.mapπ₀_mk, mappingSpacePre_app_mappingSpaceVertex,
      cofibrantReplacementπ.naturality f, ← mappingSpacePre_app_mappingSpaceVertex,
      ← SSet.mapπ₀_mk] at heval
    exact heval
  exact hne ((bijective_mapπ₀_mappingSpacePre_cofibrantReplacementπ
    (𝟙_ SymmetricSpectrum) (eilenbergMacLane R)).1 ((hnull f₁).trans (hnull f₂).symm))

/-- Base case (under standard Lean axioms) for `hopkins_smith_thick_subcategory`: for every
nontrivial commutative ring `R`, the sphere spectrum `𝕊` is not `HR`-homology acyclic. -/
theorem not_isHomologyAcyclic_eilenbergMacLane_unit (R : Type) [CommRing R] [Nontrivial R] :
    ¬ IsHomologyAcyclic (eilenbergMacLane R) (𝟙_ SymmetricSpectrum) := by
  intro hacyc
  obtain ⟨s, hs, -, -⟩ :=
    exists_homotopy_inverse_mappingSpacePre_cofibrantReplacementπ
      (𝟙_ SymmetricSpectrum) (eilenbergMacLane R)
  let r : Retract (eilenbergMacLane R)
      (cofibrantReplacement.obj (𝟙_ SymmetricSpectrum) ⊗ eilenbergMacLane R) :=
    { i := (λ_ (eilenbergMacLane R)).inv ≫ (s ▷ eilenbergMacLane R)
      r := (cofibrantReplacementπ.app (𝟙_ SymmetricSpectrum) ▷ eilenbergMacLane R) ≫
        (λ_ (eilenbergMacLane R)).hom
      retract := by
        rw [Category.assoc, ← comp_whiskerRight_assoc, hs, id_whiskerRight, Category.id_comp,
          Iso.inv_hom_id] }
  exact not_isStablyContractible_eilenbergMacLane R (hacyc.of_retract r)

/-- Base case (under standard Lean axioms): any stable thick subcategory of finite spectra
containing `𝕊` equals `IsFiniteSpectrum`. -/
theorem thick_eq_top_of_mem_unit {P : ObjectProperty SymmetricSpectrum} [IsStableThick P]
    (hPle : P ≤ IsFiniteSpectrum) (hunit : P (𝟙_ SymmetricSpectrum)) : P = IsFiniteSpectrum :=
  le_antisymm hPle (isFiniteSpectrum_le_iff.2 hunit)

/-- Strictness `C 1 < C 0` under standard Lean axioms: rationally acyclic finite spectra form a
proper subcategory of `IsFiniteSpectrum`, witnessed by `𝕊`. -/
theorem ratAcyclic_lt_finiteSpectrum :
    IsFiniteSpectrum ⊓ IsHomologyAcyclic (eilenbergMacLane ℚ) < IsFiniteSpectrum :=
  lt_of_le_of_ne inf_le_left fun h ↦
    not_isHomologyAcyclic_eilenbergMacLane_unit ℚ
      ((congrFun h (𝟙_ SymmetricSpectrum)).mpr isFiniteSpectrum_unit).2

/-- Non-vacuity witness under standard Lean axioms: `⊥` is not a stable thick subcategory (it
omits `0`). -/
theorem not_isStableThick_bot : ¬ IsStableThick (⊥ : ObjectProperty SymmetricSpectrum) :=
  fun h ↦ h.prop_zero

/-- Non-vacuity witness under standard Lean axioms: `IsFiniteSpectrum` is not a prime thick smash
ideal (it contains `𝕊`). -/
theorem not_isPrimeThickSmashIdeal_isFiniteSpectrum :
    ¬ IsPrimeThickSmashIdeal IsFiniteSpectrum :=
  fun h ↦ h.2.2.1 isFiniteSpectrum_unit

/-- Non-vacuity witness under standard Lean axioms: the constant family `fun _ ↦ IsFiniteSpectrum`
is not a Hopkins–Smith chromatic tower (failing strict descent `C 1 < C 0`). -/
theorem not_isHopkinsSmithTower_const_isFiniteSpectrum (p : ℕ) :
    ¬ IsHopkinsSmithTower p (fun _ ↦ IsFiniteSpectrum) :=
  fun h ↦ lt_irrefl IsFiniteSpectrum (h.2.2.2.2.1 0)
end BaseCasesAndSharpness

/-! ### 6. Canonical megatheorem and `@[megatheorem_corollary]` consequences -/

private lemma isHopkinsSmithTower_of_minimal {p : ℕ} [Fact p.Prime]
    {C : ℕ → ObjectProperty SymmetricSpectrum}
    (h1 : C 1 = IsFiniteSpectrum ⊓ IsHomologyAcyclic (eilenbergMacLane ℚ))
    (hinf : (⨅ n, C n) = IsFiniteSpectrum ⊓ IsHomologyAcyclic (eilenbergMacLane (ZMod p)))
    (hlt : ∀ n, C (n + 1) < C n)
    (hprime : ∀ n, 1 ≤ n → IsPrimeThickSmashIdeal (C n))
    (hexh : ∀ P : ObjectProperty SymmetricSpectrum, IsStableThick P → P ≤ IsFiniteSpectrum →
      (IsFiniteSpectrum ⊓ IsHomologyAcyclic (eilenbergMacLane (ZMod p))) ≤ P →
      P = IsFiniteSpectrum ⊓ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) ∨ ∃ n, P = C n) :
    IsHopkinsSmithTower p C := by
  have h0 : C 0 = IsFiniteSpectrum := by
    have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
    rcases hexh IsFiniteSpectrum instIsStableThickIsFiniteSpectrum le_rfl inf_le_left with
      hbot | ⟨n, hn⟩
    · exfalso
      exact not_isHomologyAcyclic_eilenbergMacLane_unit (ZMod p)
        ((congrFun hbot (𝟙_ SymmetricSpectrum)).mp isFiniteSpectrum_unit).2
    · cases n with
      | zero => exact hn.symm
      | succ k =>
        exact absurd (hn ▸ isFiniteSpectrum_unit) (hprime (k + 1) (Nat.succ_pos k)).2.2.1
  have hthick_le : ∀ n, IsStableThick (C n) ∧ C n ≤ IsFiniteSpectrum := fun n ↦ by
    cases n with
    | zero => rw [h0]; exact ⟨instIsStableThickIsFiniteSpectrum, le_rfl⟩
    | succ k =>
      have hp := hprime (k + 1) (Nat.succ_pos k)
      exact ⟨hp.1, hp.2.1⟩
  have hprime_mod : IsPrimeThickSmashIdeal
      (IsFiniteSpectrum ⊓ IsHomologyAcyclic (eilenbergMacLane (ZMod p))) := by
    rw [← hinf]
    have (n : ℕ) : IsStableThick (C n) := (hthick_le n).1
    have hanti : Antitone C := (strictAnti_nat_of_succ_lt hlt).antitone
    refine ⟨inferInstance, (iInf_le C 0).trans h0.le,
      fun h ↦ (hprime 1 le_rfl).2.2.1 (iInf_le C 1 _ h), fun {X Y} hX hY ↦ ?_⟩
    constructor
    · intro hZ
      by_contra hnot
      obtain ⟨hnotX, hnotY⟩ := not_or.1 hnot
      have hXnot : ∃ m, ¬ C m X :=
        Classical.not_forall.1 fun hall ↦ hnotX (by rw [iInf_apply, iInf_Prop_eq]; exact hall)
      have hYnot : ∃ k, ¬ C k Y :=
        Classical.not_forall.1 fun hall ↦ hnotY (by rw [iInf_apply, iInf_Prop_eq]; exact hall)
      obtain ⟨m, hm⟩ := hXnot
      obtain ⟨k, hk⟩ := hYnot
      let N := max (max m k) 1
      have hZN : C N (cofibrantReplacement.obj X ⊗ cofibrantReplacement.obj Y) :=
        iInf_le C N _ hZ
      rcases ((hprime N (le_max_right _ _)).2.2.2 hX hY).1 hZN with hNX | hNY
      · exact hm (hanti (le_trans (le_max_left m k) (le_max_left _ 1)) _ hNX)
      · exact hk (hanti (le_trans (le_max_right m k) (le_max_left _ 1)) _ hNY)
    · intro hXY
      rw [iInf_apply, iInf_Prop_eq]
      intro n
      cases n with
      | zero =>
        exact (hlt 0).le _ (((hprime 1 le_rfl).2.2.2 hX hY).2
          (hXY.imp (iInf_le C 1 X) (iInf_le C 1 Y)))
      | succ k =>
        exact ((hprime (k + 1) (Nat.succ_pos k)).2.2.2 hX hY).2
          (hXY.imp (iInf_le C (k + 1) X) (iInf_le C (k + 1) Y))
  exact ⟨h0, h1, hinf, hthick_le, hlt, hprime, hprime_mod, hexh⟩

/-- **Hopkins–Smith Thick Subcategory Theorem** (M. J. Hopkins and J. H. Smith, *Nilpotence and
Stable Homotopy Theory II*, Ann. of Math. 148 (1998), 1–49, Theorem 7; building on
E. S. Devinatz, M. J. Hopkins, and J. H. Smith, *Nilpotence and Stable Homotopy Theory I*,
Ann. of Math. 128 (1988), 207–241): for every prime `p`, there exists a strictly descending
tower `C : ℕ → ObjectProperty SymmetricSpectrum` of prime thick smash ideals (`n ≥ 1`), with
`C 1` equal to the rationally acyclic finite spectra and `⨅ n, C n` equal to the `H(ℤ/p)`-acyclic
finite spectra, that exhausts all stable thick subcategories of finite symmetric spectra
containing the `H(ℤ/p)`-acyclic finite spectra. -/
megatheorem hopkins_smith_thick_subcategory (p : ℕ) [Fact p.Prime] :
    ∃ C : ℕ → ObjectProperty SymmetricSpectrum,
      C 1 = IsFiniteSpectrum ⊓ IsHomologyAcyclic (eilenbergMacLane ℚ) ∧
      (⨅ n, C n) = IsFiniteSpectrum ⊓ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) ∧
      (∀ n, C (n + 1) < C n) ∧
      (∀ n, 1 ≤ n → IsPrimeThickSmashIdeal (C n)) ∧
      (∀ P : ObjectProperty SymmetricSpectrum, IsStableThick P → P ≤ IsFiniteSpectrum →
        (IsFiniteSpectrum ⊓ IsHomologyAcyclic (eilenbergMacLane (ZMod p))) ≤ P →
        P = IsFiniteSpectrum ⊓ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) ∨ ∃ n, P = C n)

/-- Existence and uniqueness of the Hopkins–Smith chromatic tower `C` for every prime `p`. -/
@[megatheorem_corollary]
theorem existsUnique_chromaticTower_of_prime (p : ℕ) [Fact p.Prime] :
    ∃! C : ℕ → ObjectProperty SymmetricSpectrum, IsHopkinsSmithTower p C := by
  obtain ⟨C, h1, hinf, hlt, hprime, hexh⟩ := hopkins_smith_thick_subcategory p
  have hC := isHopkinsSmithTower_of_minimal h1 hinf hlt hprime hexh
  exact ⟨C, hC, fun C' hC' ↦ eq_of_isHopkinsSmithTower hC' hC⟩

/-- The unique Hopkins–Smith chromatic tower `C_p : ℕ → ObjectProperty SymmetricSpectrum`. -/
@[megatheorem_corollary]
noncomputable def chromaticTower (p : ℕ) [Fact p.Prime] : ℕ → ObjectProperty SymmetricSpectrum :=
  (hopkins_smith_thick_subcategory p).choose

/-- `chromaticTower p` satisfies `IsHopkinsSmithTower p`. -/
@[megatheorem_corollary]
theorem isHopkinsSmithTower_chromaticTower (p : ℕ) [Fact p.Prime] :
    IsHopkinsSmithTower p (chromaticTower p) := by
  obtain ⟨h1, hinf, hlt, hprime, hexh⟩ := (hopkins_smith_thick_subcategory p).choose_spec
  exact isHopkinsSmithTower_of_minimal h1 hinf hlt hprime hexh

/-- Degree-`0` stage of the Hopkins–Smith chromatic tower is `IsFiniteSpectrum`. -/
@[megatheorem_corollary]
theorem chromaticTower_zero (p : ℕ) [Fact p.Prime] :
    chromaticTower p 0 = IsFiniteSpectrum :=
  (isHopkinsSmithTower_chromaticTower p).1

/-- Degree-`1` stage of the Hopkins–Smith chromatic tower is rationally acyclic finite spectra. -/
@[megatheorem_corollary]
theorem chromaticTower_one (p : ℕ) [Fact p.Prime] :
    chromaticTower p 1 = IsFiniteSpectrum ⊓ IsHomologyAcyclic (eilenbergMacLane ℚ) :=
  (isHopkinsSmithTower_chromaticTower p).2.1

/-- The intersection of all stages of `chromaticTower p` is `H(ℤ/p)`-acyclic finite spectra. -/
@[megatheorem_corollary]
theorem iInf_chromaticTower (p : ℕ) [Fact p.Prime] :
    (⨅ n, chromaticTower p n) = IsFiniteSpectrum ⊓ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) :=
  (isHopkinsSmithTower_chromaticTower p).2.2.1

/-- Every stage `chromaticTower p n` is a stable thick subcategory. -/
@[megatheorem_corollary]
theorem isStableThick_chromaticTower (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsStableThick (chromaticTower p n) :=
  ((isHopkinsSmithTower_chromaticTower p).2.2.2.1 n).1

/-- Every stage `chromaticTower p n` is contained in `IsFiniteSpectrum`. -/
@[megatheorem_corollary]
theorem chromaticTower_le_isFiniteSpectrum (p : ℕ) [Fact p.Prime] (n : ℕ) :
    chromaticTower p n ≤ IsFiniteSpectrum :=
  ((isHopkinsSmithTower_chromaticTower p).2.2.2.1 n).2

/-- The Hopkins–Smith chromatic tower is strictly descending at every step. -/
@[megatheorem_corollary]
theorem chromaticTower_succ_lt (p : ℕ) [Fact p.Prime] (n : ℕ) :
    chromaticTower p (n + 1) < chromaticTower p n :=
  (isHopkinsSmithTower_chromaticTower p).2.2.2.2.1 n

/-- Every positive stage `chromaticTower p n` (`1 ≤ n`) is a prime thick smash ideal. -/
@[megatheorem_corollary]
theorem isPrimeThickSmashIdeal_chromaticTower (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    IsPrimeThickSmashIdeal (chromaticTower p n) :=
  (isHopkinsSmithTower_chromaticTower p).2.2.2.2.2.1 n hn

/-- The `H(ℤ/p)`-acyclic finite spectra form a prime thick smash ideal. -/
@[megatheorem_corollary]
theorem isPrimeThickSmashIdeal_modP_acyclic (p : ℕ) [Fact p.Prime] :
    IsPrimeThickSmashIdeal (IsFiniteSpectrum ⊓ IsHomologyAcyclic (eilenbergMacLane (ZMod p))) :=
  (isHopkinsSmithTower_chromaticTower p).2.2.2.2.2.2.1

/-- Exhaustion of the `p`-local thick lattice above `H(ℤ/p)`-acyclic finite spectra. -/
@[megatheorem_corollary]
theorem chromaticTower_exhaust (p : ℕ) [Fact p.Prime] {P : ObjectProperty SymmetricSpectrum}
    (hP : IsStableThick P) (hPfin : P ≤ IsFiniteSpectrum)
    (hPmod : IsFiniteSpectrum ⊓ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) ≤ P) :
    P = IsFiniteSpectrum ⊓ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) ∨
      ∃ n, P = chromaticTower p n :=
  (isHopkinsSmithTower_chromaticTower p).2.2.2.2.2.2.2 P hP hPfin hPmod

/-- Total ordering of the `p`-local thick lattice above `H(ℤ/p)`-acyclic finite spectra. -/
@[megatheorem_corollary]
theorem chromatic_thick_total_order (p : ℕ) [Fact p.Prime] {P Q : ObjectProperty SymmetricSpectrum}
    (hP : IsStableThick P) (hPfin : P ≤ IsFiniteSpectrum)
    (hPmod : IsFiniteSpectrum ⊓ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) ≤ P)
    (hQ : IsStableThick Q) (hQfin : Q ≤ IsFiniteSpectrum)
    (hQmod : IsFiniteSpectrum ⊓ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) ≤ Q) :
    P ≤ Q ∨ Q ≤ P := by
  have hC := isHopkinsSmithTower_chromaticTower p
  have hanti : Antitone (chromaticTower p) := (strictAnti_nat_of_succ_lt hC.2.2.2.2.1).antitone
  rcases hC.2.2.2.2.2.2.2 P hP hPfin hPmod with rfl | ⟨m, rfl⟩
  · exact Or.inl hQmod
  · rcases hC.2.2.2.2.2.2.2 Q hQ hQfin hQmod with rfl | ⟨n, rfl⟩
    · exact Or.inr hPmod
    · exact (le_total m n).elim (fun h ↦ Or.inr (hanti h)) (fun h ↦ Or.inl (hanti h))

/-- Every finite spectrum that is not `H(ℤ/p)`-acyclic has a unique chromatic type `n`. -/
@[megatheorem_corollary]
theorem existsUnique_chromaticType_of_not_modP_acyclic (p : ℕ) [Fact p.Prime]
    {X : SymmetricSpectrum} (hfin : IsFiniteSpectrum X)
    (hacyc : ¬ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) X) :
    ∃! n : ℕ, chromaticTower p n X ∧ ¬ chromaticTower p (n + 1) X := by
  classical
  have hC := isHopkinsSmithTower_chromaticTower p
  have hanti : Antitone (chromaticTower p) := (strictAnti_nat_of_succ_lt hC.2.2.2.2.1).antitone
  have hex : ∃ k : ℕ, ¬ chromaticTower p k X :=
    Classical.byContradiction fun h ↦ by
      have hall : ∀ k : ℕ, chromaticTower p k X :=
        fun k ↦ Classical.byContradiction fun hk ↦ h ⟨k, hk⟩
      have hinf : (⨅ k, chromaticTower p k) X := by rw [iInf_apply, iInf_Prop_eq]; exact hall
      rw [hC.2.2.1] at hinf; exact hacyc hinf.2
  have hm : ¬ chromaticTower p (Nat.find hex) X := Nat.find_spec hex
  have hm0 : Nat.find hex ≠ 0 := fun h0 ↦ hm (by rw [h0, hC.1]; exact hfin)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hn_mem : chromaticTower p n X := by
    by_contra hnot; exact Nat.find_min hex (by omega : n < Nat.find hex) hnot
  have hn_not : ¬ chromaticTower p (n + 1) X := by rw [← Nat.succ_eq_add_one, ← hn]; exact hm
  refine ⟨n, ⟨hn_mem, hn_not⟩, fun k ⟨hk_mem, hk_not⟩ ↦ by_contra fun hne ↦
    (lt_or_gt_of_ne hne).elim (fun h ↦ hk_not (hanti (Nat.succ_le_of_lt h) X hn_mem))
      (fun h ↦ hn_not (hanti (Nat.succ_le_of_lt h) X hk_mem))⟩

/-- The sphere spectrum `𝕊 = 𝟙_ SymmetricSpectrum` has chromatic type `0` at every prime `p`. -/
@[megatheorem_corollary]
theorem chromaticType_sphere_eq_zero (p : ℕ) [Fact p.Prime] :
    chromaticTower p 0 (𝟙_ SymmetricSpectrum) ∧ ¬ chromaticTower p 1 (𝟙_ SymmetricSpectrum) := by
  have hC := isHopkinsSmithTower_chromaticTower p; rw [hC.1, hC.2.1]
  exact ⟨isFiniteSpectrum_unit, fun h ↦ not_isHomologyAcyclic_eilenbergMacLane_unit ℚ h.2⟩

/-- Every proper stable thick subcategory of finite spectra above `H(ℤ/p)`-acyclic spectra is a
prime thick smash ideal. -/
@[megatheorem_corollary]
theorem isPrimeThickSmashIdeal_of_proper_above_modP_acyclic (p : ℕ) [Fact p.Prime]
    {P : ObjectProperty SymmetricSpectrum} (hP : IsStableThick P) (hPlt : P < IsFiniteSpectrum)
    (hPmod : IsFiniteSpectrum ⊓ IsHomologyAcyclic (eilenbergMacLane (ZMod p)) ≤ P) :
    IsPrimeThickSmashIdeal P := by
  have hC := isHopkinsSmithTower_chromaticTower p
  rcases hC.2.2.2.2.2.2.2 P hP hPlt.le hPmod with rfl | ⟨n, rfl⟩
  · exact hC.2.2.2.2.2.2.1
  · exact (eq_or_ne n 0).elim (fun h ↦ absurd (h ▸ hC.1) hPlt.ne)
      (fun h ↦ hC.2.2.2.2.2.1 n (Nat.one_le_iff_ne_zero.2 h))

end PaperLib.SymmetricSpectrum

/-! ### 7. Sharpness (under standard Lean axioms) counterexample for total ordering without
single-prime locality -/

namespace PaperLib.HomotopyCategory
open CategoryTheory.Triangulated

private lemma not_le_toThickSubcategory_of_mem {C : Type*} [Category C] [HasZeroObject C]
    [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [MonoidalCategory C] {P Q : BalmerSpectrum C} {X : C}
    (hP : P.carrier X) (hQ : ¬ Q.carrier X) :
    ¬ (P.toThickSubcategory ≤ Q.toThickSubcategory) := fun hle ↦
  hQ ((by simpa only [BalmerSpectrum.carrier_toThickSubcategory] using
      ThickSubcategory.carrier_le_carrier_iff.2 hle : P.carrier ≤ Q.carrier) X hP)

/-- Sharpness (under standard Lean axioms) counterexample for `hopkins_smith_thick_subcategory`: on
`K(Mod_ℚ) × K(Mod_ℚ)`, the first coordinate Balmer prime is not contained in the second. -/
theorem not_le_prodFst_prodSnd_rat :
    ¬ ((BalmerSpectrum.prodFst
          (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ))).toThickSubcategory ≤
        (BalmerSpectrum.prodSnd
          (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ))).toThickSubcategory) :=
  not_le_toThickSubcategory_of_mem (X := (0, 𝟙_ _))
    (by simpa [BalmerSpectrum.carrier_prodFst] using isZero_zero _)
    (fun h ↦ ObjectProperty.IsPrimeThickIdeal.not_mem_unit (IsZero (C := _))
      (by simpa [BalmerSpectrum.carrier_prodSnd] using h))

/-- Sharpness (under standard Lean axioms) counterexample for `hopkins_smith_thick_subcategory`: on
`K(Mod_ℚ) × K(Mod_ℚ)`, the second coordinate Balmer prime is not contained in the first. -/
theorem not_le_prodSnd_prodFst_rat :
    ¬ ((BalmerSpectrum.prodSnd
          (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ))).toThickSubcategory ≤
        (BalmerSpectrum.prodFst
          (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ))).toThickSubcategory) :=
  not_le_toThickSubcategory_of_mem (X := (𝟙_ _, 0))
    (by simpa [BalmerSpectrum.carrier_prodSnd] using isZero_zero _)
    (fun h ↦ ObjectProperty.IsPrimeThickIdeal.not_mem_unit (IsZero (C := _))
      (by simpa [BalmerSpectrum.carrier_prodFst] using h))

end PaperLib.HomotopyCategory
