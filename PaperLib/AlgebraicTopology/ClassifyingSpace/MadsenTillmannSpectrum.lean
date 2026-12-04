/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.ClassifyingSpace.TangentialStructure
public import Mathlib.Topology.Category.TopCat.Basic

import PaperLib.AlgebraicTopology.ClassifyingSpace.MadsenTillmannThom
import PaperLib.AlgebraicTopology.DyerLashof.InfiniteLoopSpace

/-!
# Zero-th Infinite Loop Spaces of Madsen–Tillmann Spectra

Defines the infinite loop space `omegaInftyMinusOneMt d Θ` representing
$\Omega^{\infty - 1}\mathrm{MT}\theta = \Omega^\infty(\Sigma\mathrm{MT}\theta)$ in `TopCat`,
together with its canonical stage-$0$ basepoint `omegaInftyMinusOneMtBasepoint d Θ` and its
covariant functorial action `omegaInftyMinusOneMtMap` on equivariant tangential structure morphisms
`TangentialStructureHom`, proving compatibility with identities and composition.

## Main definitions

- `PaperLib.AlgebraicTopology.ClassifyingSpace.omegaInftyMinusOneMt`: the infinite loop space
  $\Omega^{\infty - 1}\mathrm{MT}\theta = \Omega^\infty(\Sigma\mathrm{MT}\theta)$ in
  `TopCat.{u}`.
- `PaperLib.AlgebraicTopology.ClassifyingSpace.omegaInftyMinusOneMtBasepoint`: the canonical
  basepoint of $\Omega^{\infty - 1}\mathrm{MT}\theta$ induced from spectrum stage $0$.
- `PaperLib.AlgebraicTopology.ClassifyingSpace.omegaInftyMinusOneMtMap`: covariant induced morphism
  $\Omega^{\infty - 1}\mathrm{MT}\theta_1 \to \Omega^{\infty - 1}\mathrm{MT}\theta_2$ for a
  tangential structure morphism `φ : TangentialStructureHom Θ₁ Θ₂`.

## Main results

- `PaperLib.AlgebraicTopology.ClassifyingSpace.omegaInftyMinusOneMtMap_id`:
  `omegaInftyMinusOneMtMap` sends identity tangential morphisms to identity morphisms in `TopCat`.
- `PaperLib.AlgebraicTopology.ClassifyingSpace.omegaInftyMinusOneMtMap_comp`:
  `omegaInftyMinusOneMtMap` preserves composition of tangential structure morphisms.

## References

- S. Galatius, I. Madsen, U. Tillmann, and M. Weiss, *The homotopy type of the cobordism category*,
  *Acta Math.* **202** (2009), no. 2, 195–239.
-/

public section
noncomputable section
open CategoryTheory Limits
universe u
namespace PaperLib.AlgebraicTopology.ClassifyingSpace

/-- Infinite loop space $\Omega^{\infty - 1} \mathrm{MT}\theta =
\Omega^\infty(\Sigma \mathrm{MT}\theta)$ in `TopCat.{u}`. -/
def omegaInftyMinusOneMt (d : ℕ) (Θ : TangentialStructure.{u} d) : TopCat.{u} :=
  TauCeti.TopSequentialSpectrum.omegaInfty (shiftedMadsenTillmannSpectrum d Θ)

/-- Canonical basepoint of $\Omega^{\infty - 1} \mathrm{MT}\theta$ induced by stage $0$. -/
def omegaInftyMinusOneMtBasepoint (d : ℕ) (Θ : TangentialStructure.{u} d) :
    omegaInftyMinusOneMt d Θ :=
  TauCeti.TopSequentialSpectrum.omegaInftyStage (shiftedMadsenTillmannSpectrum d Θ) 0
    ((shiftedMadsenTillmannSpectrum d Θ).level 0).basepoint

private lemma zeroSpaceDiagram_comm {E₁ E₂ : PaperLib.TopSequentialSpectrum.{u}}
    (f : E₁ ⟶ E₂) (n : ℕ) :
    (TauCeti.TopSequentialSpectrum.zeroSpaceDiagram E₁).map (homOfLE (Nat.le_succ n)) ≫
        (PaperLib.BasedTopologicalSpace.iteratedLoopFunctor (n + 1)).map (f.app (n + 1)) =
      (PaperLib.BasedTopologicalSpace.iteratedLoopFunctor n).map (f.app n) ≫
        (TauCeti.TopSequentialSpectrum.zeroSpaceDiagram E₂).map (homOfLE (Nat.le_succ n)) := by
  have hL : (TauCeti.TopSequentialSpectrum.zeroSpaceDiagram E₁).map (homOfLE (Nat.le_succ n)) =
      (PaperLib.BasedTopologicalSpace.iteratedLoopFunctor n).map (E₁.adjointStructureMap n) :=
    Functor.ofSequence_map_homOfLE_succ _ n
  have hR : (TauCeti.TopSequentialSpectrum.zeroSpaceDiagram E₂).map (homOfLE (Nat.le_succ n)) =
      (PaperLib.BasedTopologicalSpace.iteratedLoopFunctor n).map (E₂.adjointStructureMap n) :=
    Functor.ofSequence_map_homOfLE_succ _ n
  exact (congrArg (· ≫ (PaperLib.BasedTopologicalSpace.iteratedLoopFunctor (n + 1)).map
      (f.app (n + 1))) hL).trans <|
    ((PaperLib.BasedTopologicalSpace.iteratedLoopFunctor n).map_comp
      (E₁.adjointStructureMap n)
      (PaperLib.BasedTopologicalSpace.loopFunctor.map (f.app (n + 1)))).symm.trans <|
      (congrArg (PaperLib.BasedTopologicalSpace.iteratedLoopFunctor n).map (f.comm n)).trans <|
        ((PaperLib.BasedTopologicalSpace.iteratedLoopFunctor n).map_comp
          (f.app n) (E₂.adjointStructureMap n)).trans
          (congrArg ((PaperLib.BasedTopologicalSpace.iteratedLoopFunctor n).map (f.app n) ≫ ·)
            hR.symm)

private def zeroSpaceDiagramMap {E₁ E₂ : PaperLib.TopSequentialSpectrum.{u}} (f : E₁ ⟶ E₂) :
    TauCeti.TopSequentialSpectrum.zeroSpaceDiagram E₁ ⟶
      TauCeti.TopSequentialSpectrum.zeroSpaceDiagram E₂ :=
  NatTrans.ofSequence
    (F := TauCeti.TopSequentialSpectrum.zeroSpaceDiagram E₁)
    (G := TauCeti.TopSequentialSpectrum.zeroSpaceDiagram E₂)
    (fun n ↦ (PaperLib.BasedTopologicalSpace.iteratedLoopFunctor n).map (f.app n))
    (zeroSpaceDiagram_comm f)

/-- Covariant infinite-loop map $\Omega^{\infty - 1} \mathrm{MT}\theta_1 \to
\Omega^{\infty - 1} \mathrm{MT}\theta_2$ induced by `φ : TangentialStructureHom Θ₁ Θ₂`. -/
def omegaInftyMinusOneMtMap {d : ℕ} {Θ₁ Θ₂ : TangentialStructure.{u} d}
    (φ : TangentialStructureHom Θ₁ Θ₂) :
    omegaInftyMinusOneMt d Θ₁ ⟶ omegaInftyMinusOneMt d Θ₂ :=
  Limits.colimMap <| Functor.whiskerRight (zeroSpaceDiagramMap (shiftedMadsenTillmannMap φ))
    TauCeti.BasedTopologicalSpace.forgetToTopCat

/-- Functoriality of `omegaInftyMinusOneMtMap` on the identity tangential structure morphism. -/
@[simp, grind =] theorem omegaInftyMinusOneMtMap_id {d : ℕ} (Θ : TangentialStructure.{u} d) :
    omegaInftyMinusOneMtMap (TangentialStructureHom.id Θ) = 𝟙 (omegaInftyMinusOneMt d Θ) :=
  Limits.colimit.hom_ext fun n ↦ by
    have h0 := Limits.ι_colimMap (Functor.whiskerRight
      (zeroSpaceDiagramMap (shiftedMadsenTillmannMap (TangentialStructureHom.id Θ)))
      TauCeti.BasedTopologicalSpace.forgetToTopCat) n
    have happ : (Functor.whiskerRight
          (zeroSpaceDiagramMap (shiftedMadsenTillmannMap (TangentialStructureHom.id Θ)))
          TauCeti.BasedTopologicalSpace.forgetToTopCat).app n = 𝟙 _ :=
      (congrArg (fun g ↦ TauCeti.BasedTopologicalSpace.forgetToTopCat.map
          ((PaperLib.BasedTopologicalSpace.iteratedLoopFunctor n).map g))
        (shiftedMadsenTillmannMap_id Θ n)).trans <|
        (congrArg TauCeti.BasedTopologicalSpace.forgetToTopCat.map
          ((PaperLib.BasedTopologicalSpace.iteratedLoopFunctor n).map_id _)).trans
          (TauCeti.BasedTopologicalSpace.forgetToTopCat.map_id _)
    exact h0.trans <| (congrArg (· ≫ _) happ).trans <|
      (Category.id_comp _).trans (Category.comp_id _).symm

/-- Functorial compatibility of `omegaInftyMinusOneMtMap` with composition of tangential
morphisms. -/
@[simp, grind =] theorem omegaInftyMinusOneMtMap_comp {d : ℕ}
    {Θ₁ Θ₂ Θ₃ : TangentialStructure.{u} d}
    (ψ : TangentialStructureHom Θ₂ Θ₃) (φ : TangentialStructureHom Θ₁ Θ₂) :
    omegaInftyMinusOneMtMap (ψ.comp φ) =
      omegaInftyMinusOneMtMap φ ≫ omegaInftyMinusOneMtMap ψ :=
  Limits.colimit.hom_ext fun n ↦ by
    have h0 := Limits.ι_colimMap (Functor.whiskerRight
      (zeroSpaceDiagramMap (shiftedMadsenTillmannMap (ψ.comp φ)))
      TauCeti.BasedTopologicalSpace.forgetToTopCat) n
    have h1 := Limits.ι_colimMap_assoc (Functor.whiskerRight
      (zeroSpaceDiagramMap (shiftedMadsenTillmannMap φ))
      TauCeti.BasedTopologicalSpace.forgetToTopCat) n (omegaInftyMinusOneMtMap ψ)
    have h2 := Limits.ι_colimMap (Functor.whiskerRight
      (zeroSpaceDiagramMap (shiftedMadsenTillmannMap ψ))
      TauCeti.BasedTopologicalSpace.forgetToTopCat) n
    have happ : (Functor.whiskerRight
          (zeroSpaceDiagramMap (shiftedMadsenTillmannMap (ψ.comp φ)))
          TauCeti.BasedTopologicalSpace.forgetToTopCat).app n =
        (Functor.whiskerRight (zeroSpaceDiagramMap (shiftedMadsenTillmannMap φ))
          TauCeti.BasedTopologicalSpace.forgetToTopCat).app n ≫
        (Functor.whiskerRight (zeroSpaceDiagramMap (shiftedMadsenTillmannMap ψ))
          TauCeti.BasedTopologicalSpace.forgetToTopCat).app n :=
      (congrArg (fun g ↦ TauCeti.BasedTopologicalSpace.forgetToTopCat.map
          ((PaperLib.BasedTopologicalSpace.iteratedLoopFunctor n).map g))
        (shiftedMadsenTillmannMap_comp ψ φ n)).trans <|
        (congrArg TauCeti.BasedTopologicalSpace.forgetToTopCat.map
          ((PaperLib.BasedTopologicalSpace.iteratedLoopFunctor n).map_comp _ _)).trans
          (TauCeti.BasedTopologicalSpace.forgetToTopCat.map_comp _ _)
    exact h0.trans <| (congrArg (· ≫ _) happ).trans <|
      (Category.assoc _ _ _).trans (h1.trans (congrArg _ h2)).symm

end PaperLib.AlgebraicTopology.ClassifyingSpace
