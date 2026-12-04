/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.AlgebraicGeometry.Morphisms.Descent
public import TauCeti.AlgebraicGeometry.Morphisms.UniversalHomeomorphism
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.RingTheory.Flat.Noetherian
import TauCeti.RingTheory.TrivSqZeroExt

/-!
# Fpqc and Fppf Descent of Morphism and Scheme Properties

We prove fpqc and fppf descent for eight classes of scheme morphisms (quasi-compact,
quasi-separated, separated, finite type, finite presentation, proper, integral, and universal
homeomorphisms), descent of absolute scheme properties along covering morphisms, and concrete
witnesses for the irredundancy of each fpqc hypothesis and the non-descent of affineness.

## Main declarations

* `AlgebraicGeometry.QuasiCompact.of_pullback_snd_of_fpqc`,
  `AlgebraicGeometry.QuasiCompact.descendsAlong_surjective_inf_flat_inf_quasiCompact`,
  `AlgebraicGeometry.QuasiSeparated.descendsAlong_surjective_inf_flat_inf_quasiCompact`,
  `AlgebraicGeometry.IsSeparated.descendsAlong_surjective_inf_flat_inf_quasiCompact`,
  `AlgebraicGeometry.descendsAlong_locallyOfFiniteType_inf_quasiCompact_fpqc`,
  `AlgebraicGeometry.descendsAlong_finitePresentation_fpqc`,
  `AlgebraicGeometry.IsProper.descendsAlong_surjective_inf_flat_inf_quasiCompact`,
  `AlgebraicGeometry.IsIntegralHom.descendsAlong_surjective_inf_flat_inf_quasiCompact`,
  `AlgebraicGeometry.IsUniversalHomeomorphism.descendsAlong_surjective_inf_flat_inf_quasiCompact`:
  fpqc (and corresponding fppf) `MorphismProperty.DescendsAlong` instances and `pullback.snd`
  equivalences for the eight morphism classes.
* `AlgebraicGeometry.compactSpace_iff_of_surjective_of_quasiCompact`,
  `AlgebraicGeometry.quasiSeparatedSpace_of_surjective_of_quasiCompact`,
  `AlgebraicGeometry.isReduced_of_surjective_of_flat`,
  `AlgebraicGeometry.isLocallyNoetherian_of_fpqc`, `AlgebraicGeometry.isNoetherian_of_fpqc`:
  descent of absolute topological and ring-theoretic scheme properties.
* `AlgebraicGeometry.sharpness_without_quasiCompact`,
  `AlgebraicGeometry.sharpness_without_surjective`, `AlgebraicGeometry.sharpness_without_flat`,
  `AlgebraicGeometry.non_descent_isAffine_projectiveLine`:
  concrete irredundancy and non-descent witnesses.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

universe u

/-! ### Section 1: Fpqc and fppf descent of morphism properties -/

private theorem isStableUnderBaseChange_fpqc :
    IsStableUnderBaseChange (@Surjective.{u} ⊓ @Flat.{u} ⊓ @QuasiCompact.{u}) :=
  have : IsStableUnderBaseChange (@Surjective.{u} ⊓ @Flat.{u}) := .inf; .inf

private theorem isStableUnderBaseChange_fppf :
    IsStableUnderBaseChange (@Surjective.{u} ⊓ @Flat.{u} ⊓ @LocallyOfFinitePresentation.{u}) :=
  have : IsStableUnderBaseChange (@Surjective.{u} ⊓ @Flat.{u}) := .inf; .inf

attribute [local instance] isStableUnderBaseChange_fpqc isStableUnderBaseChange_fppf

private theorem descendsAlong_fppf_of_fpqc (P : MorphismProperty Scheme.{u})
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] [IsZariskiLocalAtTarget P] :
    P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) := by
  refine IsZariskiLocalAtTarget.descendsAlong P _ fun {R X Y} f g ⟨⟨h₁, h₂⟩, h₃⟩ H ↦ ?_
  obtain ⟨V : X.Opens, hV, e⟩ := f.isOpenMap.exists_opens_image_eq_of_prespectralSpace
    f.continuous (by simp) isOpen_univ isCompact_univ
  have hqc : QuasiCompact (V.ι ≫ f) :=
    (quasiCompact_iff_compactSpace _).mpr (isCompact_iff_compactSpace.mp hV)
  have hsurj : Surjective (V.ι ≫ f) :=
    ⟨fun x ↦ have ⟨y, hyV, e⟩ := e.ge (Set.mem_univ x); ⟨⟨y, hyV⟩, e⟩⟩
  exact MorphismProperty.of_isPullback_of_descendsAlong (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (.paste_vert (.of_hasPullback V.ι _) (.of_hasPullback f g)) ⟨⟨hsurj, inferInstance⟩, hqc⟩
    (IsZariskiLocalAtTarget.of_isPullback (.flip <| .of_hasPullback _ _) H)

/-- If `pullback.snd f p : X ×_S S' ⟶ S'` is quasi-compact along a surjective quasi-compact
morphism `p : S' ⟶ S`, then `f` is quasi-compact. -/
theorem QuasiCompact.of_pullback_snd_of_fpqc {X S S' : Scheme.{u}} (f : X ⟶ S) (p : S' ⟶ S)
    [Surjective p] [QuasiCompact p] [QuasiCompact (pullback.snd f p)] : QuasiCompact f := by
  refine ⟨fun U hU hUc ↦ ?_⟩
  have hcomp : IsCompact ((pullback.snd f p) ⁻¹' (p ⁻¹' U)) :=
    QuasiCompact.isCompact_preimage (f := pullback.snd f p) (p ⁻¹' U) (hU.preimage p.continuous)
      (QuasiCompact.isCompact_preimage (f := p) U hU hUc)
  have hpre : (pullback.snd f p) ⁻¹' (p ⁻¹' U) = (pullback.fst f p) ⁻¹' (f ⁻¹' U) := by
    rw [← Set.preimage_comp, ← Set.preimage_comp]
    change (pullback.snd f p ≫ p) ⁻¹' U = (pullback.fst f p ≫ f) ⁻¹' U
    rw [pullback.condition]
  rw [← Set.image_preimage_eq (f ⁻¹' U) (pullback.fst f p).surjective]
  exact (hpre ▸ hcomp).image (pullback.fst f p).continuous

/-- Quasi-compact morphisms of schemes satisfy fpqc descent. -/
instance QuasiCompact.descendsAlong_surjective_inf_flat_inf_quasiCompact :
    DescendsAlong @QuasiCompact.{u} (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  have : RespectsIso @QuasiCompact.{u} := IsStableUnderBaseChange.respectsIso
  refine DescendsAlong.mk' fun {X Y Z f g} _ ⟨⟨_, _⟩, _⟩ hfst ↦ ?_
  have : QuasiCompact (pullback.snd g f) := by
    rwa [← pullbackSymmetry_hom_comp_fst g f, cancel_left_of_respectsIso (P := @QuasiCompact)]
  exact QuasiCompact.of_pullback_snd_of_fpqc g f

/-- Quasi-compact morphisms of schemes satisfy fppf descent. -/
instance QuasiCompact.descendsAlong_fppf :
    DescendsAlong @QuasiCompact.{u} (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) := by
  observe h : HasAffineProperty @QuasiCompact.{u} (fun X _ _ _ ↦ CompactSpace X)
  have : IsZariskiLocalAtTarget @QuasiCompact.{u} :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _ h
  exact descendsAlong_fppf_of_fpqc @QuasiCompact.{u}

/-- Quasi-separated morphisms of schemes satisfy fpqc descent. -/
instance QuasiSeparated.descendsAlong_surjective_inf_flat_inf_quasiCompact :
    DescendsAlong @QuasiSeparated.{u} (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  rw [quasiSeparated_eq_diagonal_is_quasiCompact]
  have : RespectsIso @QuasiCompact.{u} := IsStableUnderBaseChange.respectsIso
  observe h : DescendsAlong (diagonal @QuasiCompact.{u}) (@Surjective ⊓ @Flat ⊓ @QuasiCompact)
  exact h

/-- Quasi-separated morphisms of schemes satisfy fppf descent. -/
instance QuasiSeparated.descendsAlong_fppf :
    DescendsAlong @QuasiSeparated.{u} (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) := by
  observe h : HasAffineProperty @QuasiSeparated.{u} (fun X _ _ _ ↦ QuasiSeparatedSpace X)
  have : IsZariskiLocalAtTarget @QuasiSeparated.{u} :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _ h
  exact descendsAlong_fppf_of_fpqc @QuasiSeparated.{u}

/-- Separated morphisms of schemes satisfy fpqc descent. -/
instance IsSeparated.descendsAlong_surjective_inf_flat_inf_quasiCompact :
    DescendsAlong @IsSeparated.{u} (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  rw [IsSeparated.isSeparated_eq_diagonal_isClosedImmersion]
  have : RespectsIso @IsClosedImmersion.{u} := IsStableUnderBaseChange.respectsIso
  observe h : DescendsAlong (diagonal @IsClosedImmersion.{u}) (@Surjective ⊓ @Flat ⊓ @QuasiCompact)
  exact h

/-- Separated morphisms of schemes satisfy fppf descent. -/
instance IsSeparated.descendsAlong_fppf :
    DescendsAlong @IsSeparated.{u} (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) := by
  have : IsZariskiLocalAtTarget @IsSeparated.{u} := by
    rw [IsSeparated.isSeparated_eq_diagonal_isClosedImmersion]
    have : IsZariskiLocalAtTarget @IsClosedImmersion.{u} :=
      @HasAffineProperty.instIsZariskiLocalAtTarget _ _ IsClosedImmersion.hasAffineProperty
    observe h : IsZariskiLocalAtTarget (diagonal @IsClosedImmersion.{u})
    exact h
  exact descendsAlong_fppf_of_fpqc @IsSeparated.{u}

/-- Morphisms of finite type (locally of finite type and quasi-compact) satisfy fpqc descent. -/
instance descendsAlong_locallyOfFiniteType_inf_quasiCompact_fpqc :
    DescendsAlong (@LocallyOfFiniteType.{u} ⊓ @QuasiCompact.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := DescendsAlong.inf

/-- Morphisms of finite type (locally of finite type and quasi-compact) satisfy fppf descent. -/
instance descendsAlong_locallyOfFiniteType_inf_quasiCompact_fppf :
    DescendsAlong (@LocallyOfFiniteType.{u} ⊓ @QuasiCompact.{u})
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
  have : IsZariskiLocalAtTarget @LocallyOfFiniteType.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @LocallyOfFiniteType.{u})
      (Q := @RingHom.FiniteType)
  have : DescendsAlong @LocallyOfFiniteType.{u}
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
    descendsAlong_fppf_of_fpqc @LocallyOfFiniteType.{u}
  DescendsAlong.inf

/-- Morphisms of finite presentation satisfy fpqc descent. -/
instance descendsAlong_finitePresentation_fpqc :
    DescendsAlong (@LocallyOfFinitePresentation.{u} ⊓ @QuasiCompact.{u} ⊓ @QuasiSeparated.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
  have : DescendsAlong (@LocallyOfFinitePresentation.{u} ⊓ @QuasiCompact.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := DescendsAlong.inf
  DescendsAlong.inf

/-- Morphisms of finite presentation satisfy fppf descent. -/
instance descendsAlong_finitePresentation_fppf :
    DescendsAlong (@LocallyOfFinitePresentation.{u} ⊓ @QuasiCompact.{u} ⊓ @QuasiSeparated.{u})
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
  have : IsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @LocallyOfFinitePresentation.{u})
      (Q := @RingHom.FinitePresentation)
  have : DescendsAlong @LocallyOfFinitePresentation.{u}
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
    descendsAlong_fppf_of_fpqc @LocallyOfFinitePresentation.{u}
  have : DescendsAlong (@LocallyOfFinitePresentation.{u} ⊓ @QuasiCompact.{u})
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) := DescendsAlong.inf
  DescendsAlong.inf

/-- Proper morphisms of schemes satisfy fpqc descent. -/
instance IsProper.descendsAlong_surjective_inf_flat_inf_quasiCompact :
    DescendsAlong @IsProper.{u} (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  rw [isProper_eq]
  have : DescendsAlong (@IsSeparated.{u} ⊓ @UniversallyClosed.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := DescendsAlong.inf
  exact DescendsAlong.inf

/-- Proper morphisms of schemes satisfy fppf descent. -/
instance IsProper.descendsAlong_fppf :
    DescendsAlong @IsProper.{u} (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) := by
  rw [isProper_eq]
  have : DescendsAlong @UniversallyClosed.{u}
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
    descendsAlong_fppf_of_fpqc @UniversallyClosed.{u}
  have : IsZariskiLocalAtTarget @LocallyOfFiniteType.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @LocallyOfFiniteType.{u})
      (Q := @RingHom.FiniteType)
  have : DescendsAlong @LocallyOfFiniteType.{u}
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
    descendsAlong_fppf_of_fpqc @LocallyOfFiniteType.{u}
  have : DescendsAlong (@IsSeparated.{u} ⊓ @UniversallyClosed.{u})
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) := DescendsAlong.inf
  exact DescendsAlong.inf

/-- Integral morphisms of schemes satisfy fpqc descent. -/
instance IsIntegralHom.descendsAlong_surjective_inf_flat_inf_quasiCompact :
    DescendsAlong @IsIntegralHom.{u} (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  rw [IsIntegralHom.eq_universallyClosed_inf_isAffineHom]; exact DescendsAlong.inf

/-- Integral morphisms of schemes satisfy fppf descent. -/
instance IsIntegralHom.descendsAlong_fppf :
    DescendsAlong @IsIntegralHom.{u} (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
  have : IsZariskiLocalAtTarget @IsIntegralHom.{u} :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _ IsIntegralHom.hasAffineProperty
  descendsAlong_fppf_of_fpqc @IsIntegralHom.{u}

/-- Universal homeomorphisms of schemes satisfy fpqc descent. -/
instance IsUniversalHomeomorphism.descendsAlong_surjective_inf_flat_inf_quasiCompact :
    DescendsAlong @IsUniversalHomeomorphism.{u} (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  have heq : @IsUniversalHomeomorphism.{u} =
      ((@UniversallyClosed.{u} ⊓ @UniversallyInjective.{u} : MorphismProperty Scheme.{u}) ⊓
        @Surjective.{u}) := by
    ext X Y f
    exact (isUniversalHomeomorphism_iff_universallyClosed_universallyInjective_surjective f).trans
      and_assoc.symm
  rw [heq]
  have : DescendsAlong (@UniversallyClosed.{u} ⊓ @UniversallyInjective.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := DescendsAlong.inf
  exact DescendsAlong.inf

/-- Universal homeomorphisms of schemes satisfy fppf descent. -/
instance IsUniversalHomeomorphism.descendsAlong_fppf :
    DescendsAlong @IsUniversalHomeomorphism.{u}
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
  descendsAlong_fppf_of_fpqc @IsUniversalHomeomorphism.{u}

section PullbackSndIff

variable {X S S' : Scheme.{u}} (f : X ⟶ S) (p : S' ⟶ S)

/-- Along an fpqc covering `p : S' ⟶ S`, `pullback.snd f p` is quasi-compact iff `f` is. -/
theorem quasiCompact_pullback_snd_iff_of_fpqc [Surjective p] [Flat p] [QuasiCompact p] :
    QuasiCompact (pullback.snd f p) ↔ QuasiCompact f :=
  pullback_snd_iff (P := @QuasiCompact) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩

/-- Along an fppf covering `p : S' ⟶ S`, `pullback.snd f p` is quasi-compact iff `f` is. -/
theorem quasiCompact_pullback_snd_iff_of_fppf [Surjective p] [Flat p]
    [LocallyOfFinitePresentation p] : QuasiCompact (pullback.snd f p) ↔ QuasiCompact f :=
  pullback_snd_iff (P := @QuasiCompact) (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩

/-- Along an fpqc covering `p : S' ⟶ S`, `pullback.snd f p` is quasi-separated iff `f` is. -/
theorem quasiSeparated_pullback_snd_iff_of_fpqc [Surjective p] [Flat p] [QuasiCompact p] :
    QuasiSeparated (pullback.snd f p) ↔ QuasiSeparated f :=
  pullback_snd_iff (P := @QuasiSeparated) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩

/-- Along an fppf covering `p : S' ⟶ S`, `pullback.snd f p` is quasi-separated iff `f` is. -/
theorem quasiSeparated_pullback_snd_iff_of_fppf [Surjective p] [Flat p]
    [LocallyOfFinitePresentation p] : QuasiSeparated (pullback.snd f p) ↔ QuasiSeparated f :=
  pullback_snd_iff (P := @QuasiSeparated) (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩

/-- Along an fpqc covering `p : S' ⟶ S`, `pullback.snd f p` is separated iff `f` is. -/
theorem isSeparated_pullback_snd_iff_of_fpqc [Surjective p] [Flat p] [QuasiCompact p] :
    IsSeparated (pullback.snd f p) ↔ IsSeparated f :=
  pullback_snd_iff (P := @IsSeparated) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩

/-- Along an fppf covering `p : S' ⟶ S`, `pullback.snd f p` is separated iff `f` is. -/
theorem isSeparated_pullback_snd_iff_of_fppf [Surjective p] [Flat p]
    [LocallyOfFinitePresentation p] : IsSeparated (pullback.snd f p) ↔ IsSeparated f :=
  pullback_snd_iff (P := @IsSeparated) (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩

/-- Along an fpqc covering `p : S' ⟶ S`, `pullback.snd f p` is of finite type iff `f` is. -/
theorem locallyOfFiniteType_and_quasiCompact_pullback_snd_iff_of_fpqc [Surjective p] [Flat p]
    [QuasiCompact p] : (LocallyOfFiniteType (pullback.snd f p) ∧ QuasiCompact (pullback.snd f p)) ↔
      (LocallyOfFiniteType f ∧ QuasiCompact f) :=
  have : IsStableUnderBaseChange (@LocallyOfFiniteType.{u} ⊓ @QuasiCompact.{u}) :=
    IsStableUnderBaseChange.inf
  pullback_snd_iff (P := @LocallyOfFiniteType ⊓ @QuasiCompact)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩

/-- Along an fppf covering `p : S' ⟶ S`, `pullback.snd f p` is of finite type iff `f` is. -/
theorem locallyOfFiniteType_and_quasiCompact_pullback_snd_iff_of_fppf [Surjective p] [Flat p]
    [LocallyOfFinitePresentation p] :
    (LocallyOfFiniteType (pullback.snd f p) ∧ QuasiCompact (pullback.snd f p)) ↔
      (LocallyOfFiniteType f ∧ QuasiCompact f) :=
  have : IsStableUnderBaseChange (@LocallyOfFiniteType.{u} ⊓ @QuasiCompact.{u}) :=
    IsStableUnderBaseChange.inf
  pullback_snd_iff (P := @LocallyOfFiniteType ⊓ @QuasiCompact)
    (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩

/-- Along an fpqc covering `p : S' ⟶ S`, `pullback.snd f p` is of finite presentation iff `f` is. -/
theorem finitePresentation_pullback_snd_iff_of_fpqc [Surjective p] [Flat p] [QuasiCompact p] :
    (LocallyOfFinitePresentation (pullback.snd f p) ∧
        QuasiCompact (pullback.snd f p) ∧ QuasiSeparated (pullback.snd f p)) ↔
      (LocallyOfFinitePresentation f ∧ QuasiCompact f ∧ QuasiSeparated f) :=
  have : IsStableUnderBaseChange (@LocallyOfFinitePresentation.{u} ⊓ @QuasiCompact.{u}) :=
    IsStableUnderBaseChange.inf
  have : IsStableUnderBaseChange
      (@LocallyOfFinitePresentation.{u} ⊓ @QuasiCompact.{u} ⊓ @QuasiSeparated.{u}) :=
    IsStableUnderBaseChange.inf
  (and_assoc.symm.trans (pullback_snd_iff
    (P := @LocallyOfFinitePresentation ⊓ @QuasiCompact ⊓ @QuasiSeparated)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩)).trans and_assoc

/-- Along an fppf covering `p : S' ⟶ S`, `pullback.snd f p` is of finite presentation iff `f` is. -/
theorem finitePresentation_pullback_snd_iff_of_fppf
    [Surjective p] [Flat p] [LocallyOfFinitePresentation p] :
    (LocallyOfFinitePresentation (pullback.snd f p) ∧
        QuasiCompact (pullback.snd f p) ∧ QuasiSeparated (pullback.snd f p)) ↔
      (LocallyOfFinitePresentation f ∧ QuasiCompact f ∧ QuasiSeparated f) :=
  have : IsStableUnderBaseChange (@LocallyOfFinitePresentation.{u} ⊓ @QuasiCompact.{u}) :=
    IsStableUnderBaseChange.inf
  have : IsStableUnderBaseChange
      (@LocallyOfFinitePresentation.{u} ⊓ @QuasiCompact.{u} ⊓ @QuasiSeparated.{u}) :=
    IsStableUnderBaseChange.inf
  (and_assoc.symm.trans (pullback_snd_iff
    (P := @LocallyOfFinitePresentation ⊓ @QuasiCompact ⊓ @QuasiSeparated)
    (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩)).trans and_assoc

/-- Along an fpqc covering `p : S' ⟶ S`, `pullback.snd f p` is proper iff `f` is. -/
theorem isProper_pullback_snd_iff_of_fpqc [Surjective p] [Flat p] [QuasiCompact p] :
    IsProper (pullback.snd f p) ↔ IsProper f :=
  pullback_snd_iff (P := @IsProper) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩

/-- Along an fppf covering `p : S' ⟶ S`, `pullback.snd f p` is proper iff `f` is. -/
theorem isProper_pullback_snd_iff_of_fppf [Surjective p] [Flat p] [LocallyOfFinitePresentation p] :
    IsProper (pullback.snd f p) ↔ IsProper f :=
  pullback_snd_iff (P := @IsProper) (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩

/-- Along an fpqc covering `p : S' ⟶ S`, `pullback.snd f p` is integral iff `f` is. -/
theorem isIntegralHom_pullback_snd_iff_of_fpqc [Surjective p] [Flat p] [QuasiCompact p] :
    IsIntegralHom (pullback.snd f p) ↔ IsIntegralHom f :=
  pullback_snd_iff (P := @IsIntegralHom) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩

/-- Along an fppf covering `p : S' ⟶ S`, `pullback.snd f p` is integral iff `f` is. -/
theorem isIntegralHom_pullback_snd_iff_of_fppf [Surjective p] [Flat p]
    [LocallyOfFinitePresentation p] : IsIntegralHom (pullback.snd f p) ↔ IsIntegralHom f :=
  pullback_snd_iff (P := @IsIntegralHom) (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩

/-- Along an fpqc cover `p : S' ⟶ S`, `pullback.snd f p` is a universal homeomorphism iff `f` is. -/
theorem isUniversalHomeomorphism_pullback_snd_iff_of_fpqc [Surjective p] [Flat p] [QuasiCompact p] :
    IsUniversalHomeomorphism (pullback.snd f p) ↔ IsUniversalHomeomorphism f :=
  pullback_snd_iff (P := @IsUniversalHomeomorphism) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩

/-- Along an fppf cover `p : S' ⟶ S`, `pullback.snd f p` is a universal homeomorphism iff `f` is. -/
theorem isUniversalHomeomorphism_pullback_snd_iff_of_fppf [Surjective p] [Flat p]
    [LocallyOfFinitePresentation p] :
    IsUniversalHomeomorphism (pullback.snd f p) ↔ IsUniversalHomeomorphism f :=
  pullback_snd_iff (P := @IsUniversalHomeomorphism)
    (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩

end PullbackSndIff

/-! ### Section 2: Descent of absolute scheme properties along covering morphisms -/

section AbsoluteProperties

variable {S S' : Scheme.{u}} (p : S' ⟶ S)

/-- Along a surjective, quasi-compact morphism `p : S' ⟶ S`, `S'` is quasi-compact iff `S` is. -/
theorem compactSpace_iff_of_surjective_of_quasiCompact [Surjective p] [QuasiCompact p] :
    CompactSpace S' ↔ CompactSpace S :=
  ⟨fun _ ↦ ⟨Set.image_univ_of_surjective p.surjective ▸ isCompact_univ.image p.continuous⟩,
   fun _ ↦ QuasiCompact.compactSpace_of_compactSpace p⟩

/-- Along a surjective, quasi-compact morphism `p : S' ⟶ S`, `QuasiSeparatedSpace` descends. -/
theorem quasiSeparatedSpace_of_surjective_of_quasiCompact [Surjective p] [QuasiCompact p]
    (hS' : QuasiSeparatedSpace S') : QuasiSeparatedSpace S := by
  rw [quasiSeparatedSpace_iff] at hS' ⊢
  intro U V hUo hUc hVo hVc
  have hcomp : IsCompact (p ⁻¹' (U ∩ V)) :=
    hS' (p ⁻¹' U) (p ⁻¹' V) (hUo.preimage p.continuous)
      (QuasiCompact.isCompact_preimage (f := p) U hUo hUc)
      (hVo.preimage p.continuous) (QuasiCompact.isCompact_preimage (f := p) V hVo hVc)
  exact Set.image_preimage_eq (U ∩ V) p.surjective ▸ hcomp.image p.continuous

/-- Along a surjective, flat morphism `p : S' ⟶ S`, if `S'` is reduced, then `S` is reduced. -/
theorem isReduced_of_surjective_of_flat [Surjective p] [Flat p] [IsReduced S'] : IsReduced S := by
  have : ∀ x : S, _root_.IsReduced (S.presheaf.stalk x) := fun x ↦ ⟨fun r ⟨n, hrn⟩ ↦ by
    obtain ⟨y, rfl⟩ := p.surjective x
    have hflat : (p.stalkMap y).hom.Flat := Flat.stalkMap p y
    algebraize [(p.stalkMap y).hom]
    have : IsLocalHom (algebraMap (S.presheaf.stalk (p y)) (S'.presheaf.stalk y)) :=
      inferInstanceAs (IsLocalHom (p.stalkMap y).hom)
    have : Module.FaithfullyFlat (S.presheaf.stalk (p y)) (S'.presheaf.stalk y) :=
      Module.FaithfullyFlat.of_flat_of_isLocalHom
    have hinj : Function.Injective (p.stalkMap y).hom :=
      (faithfulSMul_iff_algebraMap_injective (S.presheaf.stalk (p y)) (S'.presheaf.stalk y)).mp
        inferInstance
    exact hinj
      ((_root_.IsReduced.eq_zero _ ⟨n, by rw [← map_pow, hrn, map_zero]⟩).trans (map_zero _).symm)⟩
  exact isReduced_of_isReduced_stalk S

/-- Along an fpqc morphism `p : S' ⟶ S`, `IsLocallyNoetherian` descends. -/
theorem isLocallyNoetherian_of_fpqc [Surjective p] [Flat p] [QuasiCompact p]
    [IsLocallyNoetherian S'] : IsLocallyNoetherian S := by
  refine ⟨fun U ↦ ?_⟩
  have : IsIso U.2.isoSpec.hom := inferInstance
  have : Surjective (p ∣_ U.1) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict p U.1).flip inferInstance
  let f : (p ⁻¹ᵁ U.1 : S'.Opens).toScheme ⟶ Spec (.of Γ(S, U.1)) := p ∣_ U.1 ≫ U.2.isoSpec.hom
  have hf_surj : Surjective f := ⟨U.2.isoSpec.hom.surjective.comp (p ∣_ U.1).surjective⟩
  have hf_flat : Flat f := inferInstance
  have hf_qc : QuasiCompact f := inferInstance
  have : IsLocallyNoetherian (p ⁻¹ᵁ U.1 : S'.Opens).toScheme :=
    isLocallyNoetherian_of_isOpenImmersion (p ⁻¹ᵁ U.1).ι
  have : CompactSpace (p ⁻¹ᵁ U.1 : S'.Opens).toScheme := QuasiCompact.compactSpace_of_compactSpace f
  let X := (p ⁻¹ᵁ U.1 : S'.Opens).toScheme
  let 𝒰 := X.affineCover.finiteSubcover
  have : Finite 𝒰.I₀ := inferInstance
  let T : Scheme.{u} := ∐ fun i : 𝒰.I₀ ↦ 𝒰.X i
  let q : T ⟶ X := Sigma.desc 𝒰.f
  have hq_open : ∀ i : 𝒰.I₀, IsOpenImmersion (𝒰.f i) := fun i ↦ 𝒰.map_prop i
  have : IsZariskiLocalAtSource @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  have hq_flat : Flat q := IsZariskiLocalAtSource.sigmaDesc fun _ ↦ inferInstance
  have hq_surj : Surjective q := ⟨fun x ↦
    have ⟨i, y, hy⟩ := 𝒰.exists_eq x
    ⟨Sigma.ι (fun j : 𝒰.I₀ ↦ 𝒰.X j) i y, by simp [q, ← Scheme.Hom.comp_apply, hy]⟩⟩
  have hT_aff : IsAffine T := by
    have : ∀ i : 𝒰.I₀, IsAffine (𝒰.X i) := fun i ↦
      show IsAffine (X.affineCover.X (X.affineCover.idx i.1)) from inferInstance
    infer_instance
  have : IsLocallyNoetherian T :=
    (isLocallyNoetherian_iff_openCover (sigmaOpenCover fun i : 𝒰.I₀ ↦ 𝒰.X i)).mpr fun i ↦
      @isLocallyNoetherian_of_isOpenImmersion _ _ (𝒰.f i) (hq_open i) inferInstance
  have : IsNoetherianRing Γ(T, ⊤) :=
    isLocallyNoetherian_Spec.mp (isLocallyNoetherian_of_isOpenImmersion T.isoSpec.inv)
  let g : Spec (.of Γ(T, ⊤)) ⟶ Spec (.of Γ(S, U.1)) := T.isoSpec.inv ≫ q ≫ f
  have hg_flat : Flat g := inferInstance
  have hg_surj : Surjective g := ⟨(f.surjective.comp q.surjective).comp T.isoSpec.inv.surjective⟩
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective g
  have hψ_ff : ψ.hom.FaithfullyFlat := by
    rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
    have hg' : Flat (Spec.map ψ) ∧ Surjective (Spec.map ψ) := hψ ▸ ⟨hg_flat, hg_surj⟩
    exact ⟨Flat.SpecMap_iff.mp hg'.1, (surjective_iff (Spec.map ψ)).mp hg'.2⟩
  algebraize [ψ.hom]
  exact IsNoetherianRing.of_faithfullyFlat Γ(T, ⊤)

/-- Along a surjective, flat, quasi-compact morphism `p : S' ⟶ S`, `IsNoetherian` descends. -/
theorem isNoetherian_of_fpqc [Surjective p] [Flat p] [QuasiCompact p] [IsNoetherian S'] :
    IsNoetherian S :=
  @IsNoetherian.mk S (isLocallyNoetherian_of_fpqc p)
    ((compactSpace_iff_of_surjective_of_quasiCompact p).mp inferInstance)

end AbsoluteProperties

/-! ### Section 3: Irredundancy of the fpqc hypotheses and non-descent of affineness -/

private lemma not_compactSpace_coprod_of_infinite {ι : Type} [Infinite ι] (F : ι → Scheme.{0})
    (hne : ∀ i, Nonempty ↥(F i)) : ¬ CompactSpace ↥(∐ F) := fun _ ↦ by
  have : CompactSpace (Σ i, F i) := (sigmaMk F).symm.compactSpace
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have hsurj : Function.Surjective (Sigma.fst : (Σ i, F i) → ι) := fun i ↦ ⟨⟨i, (hne i).some⟩, rfl⟩
  exact Set.infinite_univ (Set.image_univ_of_surjective hsurj ▸
    isCompact_univ.image (continuous_sigma fun _ ↦ continuous_const)).finite_of_discrete

/-! #### Part (i): Failure without quasi-compactness of the covering morphism -/

/-- The canonical localization morphism `Spec(ℤ_p) ⟶ Spec ℤ` at a prime `p ∈ Spec ℤ`. -/
noncomputable def specIntLocHom (p : ↥(Spec (.of ℤ))) :
    (have := p.isPrime; Spec (.of (Localization.AtPrime p.asIdeal))) ⟶ Spec (.of ℤ) :=
  have := p.isPrime
  Spec.map (CommRingCat.ofHom (algebraMap ℤ (Localization.AtPrime p.asIdeal)))

/-- Definitional equation for `specIntLocHom p` as the spectrum of `ℤ →+* ℤ_p`. -/
theorem specIntLocHom_def (p : ↥(Spec (.of ℤ))) :
    specIntLocHom p = (have := p.isPrime
      Spec.map (CommRingCat.ofHom (algebraMap ℤ (Localization.AtPrime p.asIdeal)))) := rfl

/-- The infinite coproduct covering `∐_{p ∈ Spec ℤ} Spec(ℤ_p) ⟶ Spec ℤ`. -/
noncomputable def specIntLocCover :
    (∐ fun p : ↥(Spec (.of ℤ)) ↦
      have := p.isPrime; Spec (.of (Localization.AtPrime p.asIdeal))) ⟶ Spec (.of ℤ) :=
  Sigma.desc specIntLocHom

/-- Definitional equation for `specIntLocCover` as the coproduct map `Sigma.desc specIntLocHom`. -/
theorem specIntLocCover_def : specIntLocCover = Sigma.desc specIntLocHom := rfl

/-- Restricting `specIntLocCover` to the `p`-th summand recovers `specIntLocHom p`. -/
@[simp, grind =]
theorem ι_specIntLocCover (p : ↥(Spec (.of ℤ))) :
    Sigma.ι (fun q : ↥(Spec (.of ℤ)) ↦
        have := q.isPrime; Spec (.of (Localization.AtPrime q.asIdeal))) p ≫
      specIntLocCover = specIntLocHom p := Sigma.ι_comp_desc _ _

/-- The coproduct morphism `∐_{p ∈ Spec ℤ} Spec(ℤ_p) ⟶ Spec ℤ` is surjective. -/
theorem surjective_specIntLocCover : Surjective specIntLocCover := ⟨fun p ↦ by
  have := p.isPrime
  let x : ↥(have := p.isPrime; Spec (.of (Localization.AtPrime p.asIdeal))) :=
    ⟨IsLocalRing.maximalIdeal _, IsLocalRing.maximalIdeal.isMaximal _ |>.isPrime⟩
  refine ⟨Sigma.ι (fun r : ↥(Spec (.of ℤ)) ↦
      have := r.isPrime; Spec (.of (Localization.AtPrime r.asIdeal))) p x, ?_⟩
  exact (Scheme.Hom.comp_apply _ _ x).symm.trans
    (congr($(ι_specIntLocCover p) x).trans
      (PrimeSpectrum.ext Localization.AtPrime.under_maximalIdeal))⟩

/-- The coproduct morphism `∐_{p ∈ Spec ℤ} Spec(ℤ_p) ⟶ Spec ℤ` is flat. -/
theorem flat_specIntLocCover : Flat specIntLocCover := by
  have : IsZariskiLocalAtSource @Flat.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  refine IsZariskiLocalAtSource.sigmaDesc fun p ↦ ?_
  have := p.isPrime; rw [specIntLocHom_def]
  exact Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ p.asIdeal.primeCompl))

/-- The coproduct morphism `∐_{p ∈ Spec ℤ} Spec(ℤ_p) ⟶ Spec ℤ` is not quasi-compact. -/
theorem not_quasiCompact_specIntLocCover : ¬ QuasiCompact specIntLocCover := by
  have : Infinite ↥(Spec (.of ℤ)) := by
    have : Infinite Nat.Primes := Nat.Primes.infinite
    refine Infinite.of_injective (fun p : Nat.Primes ↦ (⟨Ideal.span {(p.1 : ℤ)},
      (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr p.2.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp p.2)⟩ : PrimeSpectrum ℤ)) fun a b hab ↦ ?_
    have hassoc := Ideal.span_singleton_eq_span_singleton.mp (congrArg PrimeSpectrum.asIdeal hab)
    exact Subtype.ext (by simpa using Int.associated_iff_natAbs.mp hassoc)
  exact fun hqc ↦ not_compactSpace_coprod_of_infinite
    (fun p : ↥(Spec (.of ℤ)) ↦ have := p.isPrime; Spec (.of (Localization.AtPrime p.asIdeal)))
    (fun p ↦ have := p.isPrime; ⟨⟨IsLocalRing.maximalIdeal _,
      IsLocalRing.maximalIdeal.isMaximal _ |>.isPrime⟩⟩)
    ((quasiCompact_iff_compactSpace specIntLocCover).mp hqc)

/-- The infinite disjoint union `∐_{p : Nat.Primes} Spec(ℤ/pℤ) ⟶ Spec ℤ`. -/
noncomputable def specZModPrimesToSpecInt :
    (∐ fun p : Nat.Primes ↦ Spec (.of (ZMod p.1))) ⟶ Spec (.of ℤ) :=
  Sigma.desc fun p : Nat.Primes ↦ Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod p.1)))

/-- Definitional equation for `specZModPrimesToSpecInt` as a coproduct over `Nat.Primes`. -/
theorem specZModPrimesToSpecInt_def : specZModPrimesToSpecInt =
    Sigma.desc fun p : Nat.Primes ↦ Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod p.1))) := rfl

/-- Restricting `specZModPrimesToSpecInt` to the `p`-th summand gives `Spec(ℤ/pℤ) ⟶ Spec ℤ`. -/
@[simp, grind =]
theorem ι_specZModPrimesToSpecInt (p : Nat.Primes) :
    Sigma.ι (fun q : Nat.Primes ↦ Spec (.of (ZMod q.1))) p ≫ specZModPrimesToSpecInt =
      Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod p.1))) := Sigma.ι_comp_desc _ _

/-- The morphism `∐_{p : Nat.Primes} Spec(ℤ/pℤ) ⟶ Spec ℤ` is not quasi-compact. -/
theorem not_quasiCompact_specZModPrimesToSpecInt : ¬ QuasiCompact specZModPrimesToSpecInt := by
  have : Infinite Nat.Primes := Nat.Primes.infinite
  exact fun hqc ↦ not_compactSpace_coprod_of_infinite (fun p : Nat.Primes ↦ Spec (.of (ZMod p.1)))
    (fun p ↦ have : Fact (Nat.Prime p.1) := ⟨p.2⟩; ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum _)⟩)
    ((quasiCompact_iff_compactSpace specZModPrimesToSpecInt).mp hqc)

/-- The morphism `∐_{p : Nat.Primes} Spec(ℤ/pℤ) ⟶ Spec ℤ` is not an affine morphism. -/
theorem not_isAffineHom_specZModPrimesToSpecInt : ¬ IsAffineHom specZModPrimesToSpecInt :=
  fun _ ↦ not_quasiCompact_specZModPrimesToSpecInt inferInstance

private theorem isEmpty_pullback_specZModPrime_of_notMem (p : Nat.Primes) (q : ↥(Spec (.of ℤ)))
    (hpq : (p.1 : ℤ) ∉ q.asIdeal) :
    IsEmpty ↥(pullback (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod p.1))))
      (specIntLocHom q)) := by
  have := q.isPrime
  refine Scheme.isEmpty_pullback _ _ (Set.disjoint_iff.mpr ?_)
  rintro _ ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
  have hmem : (p.1 : ℤ) ∈ (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod p.1))) x).asIdeal :=
    show (Int.castRingHom (ZMod p.1)) (p.1 : ℤ) ∈ x.asIdeal by simp
  rw [← hy] at hmem
  change algebraMap ℤ (Localization.AtPrime q.asIdeal) (p.1 : ℤ) ∈ y.asIdeal at hmem
  exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
    (IsLocalization.map_units (Localization.AtPrime q.asIdeal)
      (⟨(p.1 : ℤ), hpq⟩ : q.asIdeal.primeCompl)))

/-- For every `q ∈ Spec ℤ`, the base change of `∐_{p : Nat.Primes} Spec(ℤ/pℤ) ⟶ Spec ℤ` along
`Spec(ℤ_q) ⟶ Spec ℤ` is finite and quasi-compact. -/
theorem isFinite_and_quasiCompact_pullback_snd_specZModPrimes (q : ↥(Spec (.of ℤ))) :
    IsFinite (pullback.snd specZModPrimesToSpecInt (specIntLocHom q)) ∧
      QuasiCompact (pullback.snd specZModPrimesToSpecInt (specIntLocHom q)) := by
  suffices hfin : IsFinite (pullback.snd specZModPrimesToSpecInt (specIntLocHom q)) from
    ⟨hfin, inferInstance⟩
  have := q.isPrime
  have : RespectsIso @IsFinite.{0} := MorphismProperty.IsStableUnderBaseChange.respectsIso
  let F : Nat.Primes → Scheme.{0} := fun p ↦ Spec (.of (ZMod p.1))
  let 𝒰 := Scheme.Pullback.openCoverOfLeft (sigmaOpenCover F)
    specZModPrimesToSpecInt (specIntLocHom q)
  by_cases hex : ∃ p : Nat.Primes, (p.1 : ℤ) ∈ q.asIdeal
  · obtain ⟨p₀, hp₀⟩ := hex
    let i₀ : 𝒰.I₀ := p₀
    have huniq : ∀ p : 𝒰.I₀, p ≠ i₀ → IsEmpty ↥(𝒰.X p) := fun p hp ↦ by
      let p' : Nat.Primes := p
      change IsEmpty ↥(pullback (Sigma.ι F p' ≫ specZModPrimesToSpecInt) (specIntLocHom q))
      have hcomp := ι_specZModPrimesToSpecInt p'
      have : IsEmpty ↥(pullback (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod p'.1))))
          (specIntLocHom q)) := by
        refine isEmpty_pullback_specZModPrime_of_notMem p' q fun hp' ↦ hp ?_
        obtain ⟨a, b, hab⟩ :=
          (Nat.coprime_primes p'.2 p₀.2).mpr (Subtype.coe_ne_coe.mpr hp) |>.isCoprime
        have hone : (1 : ℤ) ∈ q.asIdeal :=
          hab ▸ Ideal.add_mem _ (Ideal.mul_mem_left _ a hp') (Ideal.mul_mem_left _ b hp₀)
        exact False.elim (q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hone))
      exact Function.isEmpty (pullback.congrHom hcomp (rfl : specIntLocHom q = specIntLocHom q)).hom
    have hsurj : Surjective (𝒰.f i₀) := ⟨fun z ↦ by
      obtain ⟨i, x, hx⟩ := 𝒰.exists_eq z
      by_cases hi : i = i₀
      · exact hi ▸ ⟨x, hx⟩
      · exact (huniq i hi).elim x⟩
    have hiso : IsIso (𝒰.f i₀) :=
      have : IsOpenImmersion (𝒰.f i₀) := 𝒰.map_prop i₀
      (isIso_iff_isOpenImmersion_and_surjective (𝒰.f i₀)).mpr ⟨this, hsurj⟩
    rw [← MorphismProperty.cancel_left_of_respectsIso (P := @IsFinite) (𝒰.f i₀)]
    change IsFinite (pullback.map (Sigma.ι F p₀ ≫ specZModPrimesToSpecInt) (specIntLocHom q)
      specZModPrimesToSpecInt (specIntLocHom q) (Sigma.ι F p₀) (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
      pullback.snd specZModPrimesToSpecInt (specIntLocHom q))
    rw [pullback.lift_snd, Category.comp_id]
    have hcomp : Sigma.ι F p₀ ≫ specZModPrimesToSpecInt =
        Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod p₀.1))) :=
      ι_specZModPrimesToSpecInt p₀
    have hcongr : pullback.snd (Sigma.ι F p₀ ≫ specZModPrimesToSpecInt) (specIntLocHom q) =
        (pullback.congrHom hcomp (rfl : specIntLocHom q = specIntLocHom q)).hom ≫
          pullback.snd (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod p₀.1))))
            (specIntLocHom q) := by simp
    rw [hcongr, MorphismProperty.cancel_left_of_respectsIso (P := @IsFinite)]
    have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod p₀.1)))) :=
      IsClosedImmersion.spec_of_surjective _ (ZMod.ringHom_surjective _)
    infer_instance
  · push Not at hex
    have : IsEmpty ↥(pullback specZModPrimesToSpecInt (specIntLocHom q)) := ⟨fun z ↦ by
      obtain ⟨i, x, -⟩ := 𝒰.exists_eq z
      let p : Nat.Primes := i
      have hcomp : Sigma.ι F p ≫ specZModPrimesToSpecInt =
          Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod p.1))) :=
        ι_specZModPrimesToSpecInt p
      exact (isEmpty_pullback_specZModPrime_of_notMem p q (hex p)).false
        ((pullback.congrHom hcomp (rfl : specIntLocHom q = specIntLocHom q)).hom x)⟩
    infer_instance

/-- Irredundancy of quasi-compactness in fpqc descent: `specIntLocCover` is surjective and flat
(with nonempty source) but not quasi-compact, and `specZModPrimesToSpecInt` becomes finite and
quasi-compact over every `Spec(ℤ_q)` while failing to be quasi-compact or affine over `Spec ℤ`. -/
theorem sharpness_without_quasiCompact :
    Nonempty ↥(∐ fun p : ↥(Spec (.of ℤ)) ↦
        have := p.isPrime; Spec (.of (Localization.AtPrime p.asIdeal))) ∧
      Surjective specIntLocCover ∧ Flat specIntLocCover ∧ ¬ QuasiCompact specIntLocCover ∧
      (∀ q : ↥(Spec (.of ℤ)),
        QuasiCompact (pullback.snd specZModPrimesToSpecInt (specIntLocHom q)) ∧
          IsFinite (pullback.snd specZModPrimesToSpecInt (specIntLocHom q))) ∧
      ¬ QuasiCompact specZModPrimesToSpecInt ∧ ¬ IsAffineHom specZModPrimesToSpecInt := by
  let p₀ : ↥(Spec (.of ℤ)) := ⟨⊥, Ideal.isPrime_bot⟩
  have := p₀.isPrime
  exact ⟨⟨Sigma.ι (fun p : ↥(Spec (.of ℤ)) ↦
      have := p.isPrime; Spec (.of (Localization.AtPrime p.asIdeal))) p₀
    ⟨IsLocalRing.maximalIdeal _, IsLocalRing.maximalIdeal.isMaximal _ |>.isPrime⟩⟩,
    surjective_specIntLocCover, flat_specIntLocCover, not_quasiCompact_specIntLocCover,
    fun q ↦ (isFinite_and_quasiCompact_pullback_snd_specZModPrimes q).symm,
    not_quasiCompact_specZModPrimesToSpecInt, not_isAffineHom_specZModPrimesToSpecInt⟩

/-! #### Part (ii): Failure without surjectivity of the covering morphism -/

/-- The open immersion `Spec(ℤ[1/2]) ⟶ Spec ℤ` induced by localization away from `2`. -/
noncomputable def awayTwoToSpecInt : Spec (.of (Localization.Away (2 : ℤ))) ⟶ Spec (.of ℤ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ (Localization.Away (2 : ℤ))))

/-- Definitional equation for `awayTwoToSpecInt` as the spectrum of `ℤ →+* ℤ[1/2]`. -/
theorem awayTwoToSpecInt_def :
    awayTwoToSpecInt = Spec.map (CommRingCat.ofHom (algebraMap ℤ (Localization.Away (2 : ℤ)))) :=
  rfl

/-- The closed immersion `Spec(ℤ/2ℤ) ⟶ Spec ℤ` of the characteristic-`2` closed point. -/
noncomputable def zmodTwoToSpecInt : Spec (.of (ZMod 2)) ⟶ Spec (.of ℤ) :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2)))

/-- Definitional equation for `zmodTwoToSpecInt` as the spectrum of `ℤ →+* ℤ/2ℤ`. -/
theorem zmodTwoToSpecInt_def :
    zmodTwoToSpecInt = Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2))) := rfl

/-- Localization away from `2 : ℤ` gives an open immersion `Spec(ℤ[1/2]) ⟶ Spec ℤ`. -/
theorem isOpenImmersion_awayTwoToSpecInt : IsOpenImmersion awayTwoToSpecInt :=
  IsOpenImmersion.of_isLocalization (2 : ℤ)

/-- The open immersion `Spec(ℤ[1/2]) ⟶ Spec ℤ` misses `(2)` and is therefore not surjective. -/
theorem not_surjective_awayTwoToSpecInt : ¬ Surjective awayTwoToSpecInt := fun h ↦ by
  obtain ⟨q, hq⟩ := (surjective_iff awayTwoToSpecInt).mp h
    ⟨Ideal.span {(2 : ℤ)}, (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two⟩
  have hmem : (2 : ℤ) ∈ (awayTwoToSpecInt q).asIdeal := hq ▸ Ideal.subset_span rfl
  change algebraMap ℤ (Localization.Away (2 : ℤ)) 2 ∈ q.asIdeal at hmem
  exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
    (IsLocalization.Away.algebraMap_isUnit (2 : ℤ)))

/-- The fibre product of `Spec(ℤ/2ℤ) ⟶ Spec ℤ` and `Spec(ℤ[1/2]) ⟶ Spec ℤ` is empty. -/
theorem isEmpty_pullback_zmodTwo_awayTwo :
    IsEmpty ↥(pullback zmodTwoToSpecInt awayTwoToSpecInt) := by
  refine Scheme.isEmpty_pullback _ _ (Set.disjoint_iff.mpr ?_)
  rintro _ ⟨⟨p, rfl⟩, ⟨q, hq⟩⟩
  have hmem : (2 : ℤ) ∈ (zmodTwoToSpecInt p).asIdeal :=
    show (Int.castRingHom (ZMod 2)) 2 ∈ p.asIdeal by
      rw [show (Int.castRingHom (ZMod 2)) 2 = 0 by decide]; exact zero_mem _
  rw [← hq] at hmem
  change algebraMap ℤ (Localization.Away (2 : ℤ)) 2 ∈ q.asIdeal at hmem
  exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
    (IsLocalization.Away.algebraMap_isUnit (2 : ℤ)))

/-- The closed immersion `Spec(ℤ/2ℤ) ⟶ Spec ℤ` is not flat because `ℤ/2ℤ` has `2`-torsion. -/
theorem not_flat_zmodTwoToSpecInt : ¬ Flat zmodTwoToSpecInt := fun h ↦ by
  rw [zmodTwoToSpecInt_def] at h
  have hmod : Module.Flat ℤ (ZMod 2) := RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp h)
  have hreg : IsSMulRegular (ZMod 2) (2 : ℤ) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero (by decide))
  exact one_ne_zero (hreg (by decide : (2 : ℤ) • (1 : ZMod 2) = (2 : ℤ) • (0 : ZMod 2)))

/-- The closed immersion `Spec(ℤ/2ℤ) ⟶ Spec ℤ` is not an open immersion. -/
theorem not_isOpenImmersion_zmodTwoToSpecInt : ¬ IsOpenImmersion zmodTwoToSpecInt := fun _ ↦ by
  let gen : ↥(Spec (.of ℤ)) := ⟨⊥, Ideal.isPrime_bot⟩
  let pt2 : ↥(Spec (.of ℤ)) :=
    ⟨Ideal.span {(2 : ℤ)}, (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two⟩
  let q0 : ↥(Spec (.of (ZMod 2))) := ⟨⊥, Ideal.isPrime_bot⟩
  have hpt2 : zmodTwoToSpecInt q0 = pt2 := PrimeSpectrum.ext (Ideal.ext fun x : ℤ ↦ by
    change (x : ZMod 2) = 0 ↔ x ∈ Ideal.span {(2 : ℤ)}
    simpa [Ideal.mem_span_singleton] using ZMod.intCast_zmod_eq_zero_iff_dvd x 2)
  obtain ⟨q, hq⟩ := ((PrimeSpectrum.le_iff_specializes gen pt2).mp bot_le).mem_open
    zmodTwoToSpecInt.isOpenEmbedding.isOpen_range ⟨q0, hpt2⟩
  have hmem_two : (2 : ℤ) ∈ (zmodTwoToSpecInt q).asIdeal :=
    show (Int.castRingHom (ZMod 2)) 2 ∈ q.asIdeal by
      rw [show (Int.castRingHom (ZMod 2)) 2 = 0 by decide]; exact zero_mem _
  rw [hq] at hmem_two
  exact (by decide : (2 : ℤ) ≠ 0) (Ideal.mem_bot.mp hmem_two)

/-- Irredundancy of surjectivity in fpqc descent: `awayTwoToSpecInt` is a flat, quasi-compact,
finitely presented open immersion (with nonempty source) that is not surjective, and pulling back
`zmodTwoToSpecInt` along it yields a flat open immersion whereas `zmodTwoToSpecInt` is not. -/
theorem sharpness_without_surjective :
    Nonempty ↥(Spec (.of (Localization.Away (2 : ℤ)))) ∧
      IsOpenImmersion awayTwoToSpecInt ∧ Flat awayTwoToSpecInt ∧
      QuasiCompact awayTwoToSpecInt ∧ LocallyOfFinitePresentation awayTwoToSpecInt ∧
      QuasiSeparated awayTwoToSpecInt ∧ ¬ Surjective awayTwoToSpecInt ∧
      IsEmpty ↥(pullback zmodTwoToSpecInt awayTwoToSpecInt) ∧
      IsOpenImmersion (pullback.snd zmodTwoToSpecInt awayTwoToSpecInt) ∧
      Flat (pullback.snd zmodTwoToSpecInt awayTwoToSpecInt) ∧
      ¬ Flat zmodTwoToSpecInt ∧ ¬ IsOpenImmersion zmodTwoToSpecInt := by
  have hopen_away := isOpenImmersion_awayTwoToSpecInt
  have hemp := isEmpty_pullback_zmodTwo_awayTwo
  have hopen_pb : IsOpenImmersion (pullback.snd zmodTwoToSpecInt awayTwoToSpecInt) := inferInstance
  have : IsDomain (Localization.Away (2 : ℤ)) := IsLocalization.isDomain_localization
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (by decide)))
  exact ⟨⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Localization.Away (2 : ℤ)))⟩,
    hopen_away, inferInstance, inferInstance,
    HasRingHomProperty.of_isOpenImmersion
      RingHom.finitePresentation_holdsForLocalizationAway.containsIdentities,
    inferInstance, not_surjective_awayTwoToSpecInt, hemp, hopen_pb, inferInstance,
    not_flat_zmodTwoToSpecInt, not_isOpenImmersion_zmodTwoToSpecInt⟩

/-! #### Part (iii): Failure without flatness of the covering morphism -/

/-- The closed immersion `Spec ℚ ⟶ Spec(ℚ[ε]/(ε²))` induced by `ε ↦ 0` on dual numbers over `ℚ`. -/
noncomputable def specRatToSpecDualNumber : Spec (.of ℚ) ⟶ Spec (.of (DualNumber ℚ)) :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom)

/-- Definitional equation for `specRatToSpecDualNumber` via `TrivSqZeroExt.fstHom ℚ ℚ ℚ`. -/
theorem specRatToSpecDualNumber_def : specRatToSpecDualNumber =
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom) := rfl

/-- The morphism `Spec ℚ ⟶ Spec(ℚ[ε]/(ε²))` is a closed immersion. -/
theorem isClosedImmersion_specRatToSpecDualNumber : IsClosedImmersion specRatToSpecDualNumber :=
  IsClosedImmersion.spec_of_surjective _ fun r ↦ ⟨TrivSqZeroExt.inl r, rfl⟩

/-- The closed immersion `Spec ℚ ⟶ Spec(ℚ[ε]/(ε²))` is surjective. -/
theorem surjective_specRatToSpecDualNumber : Surjective specRatToSpecDualNumber := ⟨fun p ↦ by
  refine ⟨(⟨⊥, Ideal.isPrime_bot⟩ : ↥(Spec (.of ℚ))), PrimeSpectrum.ext (Ideal.ext fun x ↦ ?_)⟩
  change (TrivSqZeroExt.fstHom ℚ ℚ ℚ) x ∈ (⊥ : Ideal ℚ) ↔ x ∈ p.asIdeal
  simp only [Ideal.mem_bot]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by_contra fun hne ↦ p.isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem _ hx (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (Ne.isUnit hne)))⟩
  have heq : x = TrivSqZeroExt.inr x.snd := by ext <;> [exact hx; rfl]
  exact heq ▸ p.isPrime.mem_of_pow_mem 2 (by simp [sq])⟩

/-- The closed immersion `Spec ℚ ⟶ Spec(ℚ[ε]/(ε²))` is locally of finite presentation. -/
theorem locallyOfFinitePresentation_specRatToSpecDualNumber :
    LocallyOfFinitePresentation specRatToSpecDualNumber := by
  rw [specRatToSpecDualNumber_def, HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
  have hsurj : Function.Surjective (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom :=
    fun r ↦ ⟨TrivSqZeroExt.inl r, rfl⟩
  algebraize [(TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom]
  change (algebraMap (DualNumber ℚ) ℚ).FinitePresentation
  rw [RingHom.finitePresentation_algebraMap]
  have : Algebra.FiniteType (DualNumber ℚ) ℚ :=
    Algebra.FiniteType.of_surjective (Algebra.ofId (DualNumber ℚ) ℚ) hsurj
  exact Algebra.FinitePresentation.of_finiteType.mp inferInstance

/-- The scheme `Spec(ℚ[ε]/(ε²))` is not reduced because `ε ≠ 0` satisfies `ε² = 0`. -/
theorem not_isReduced_specDualNumberRat : ¬ IsReduced (Spec (.of (DualNumber ℚ))) := fun hred ↦
  have hred_ring : _root_.IsReduced (DualNumber ℚ) :=
    (affine_isReduced_iff (.of (DualNumber ℚ))).mp hred
  one_ne_zero (congrArg TrivSqZeroExt.snd
    (hred_ring.eq_zero (DualNumber.eps : DualNumber ℚ) ⟨2, by simp [sq]⟩))

/-- The closed immersion `Spec ℚ ⟶ Spec(ℚ[ε]/(ε²))` is not flat. -/
theorem not_flat_specRatToSpecDualNumber : ¬ Flat specRatToSpecDualNumber := fun _ ↦
  have := surjective_specRatToSpecDualNumber
  not_isReduced_specDualNumberRat (isReduced_of_surjective_of_flat specRatToSpecDualNumber)

/-- Irredundancy of flatness in fpqc descent: `specRatToSpecDualNumber` is a surjective, finite,
finitely presented closed immersion with reduced nonempty source `Spec ℚ`, whose self-pullback is
an isomorphism, open immersion, and flat, while `specRatToSpecDualNumber` is not flat and
`Spec(ℚ[ε]/(ε²))` is not reduced. -/
theorem sharpness_without_flat :
    Nonempty ↥(Spec (.of ℚ)) ∧ IsReduced (Spec (.of ℚ)) ∧
      Surjective specRatToSpecDualNumber ∧ IsClosedImmersion specRatToSpecDualNumber ∧
      IsFinite specRatToSpecDualNumber ∧ LocallyOfFinitePresentation specRatToSpecDualNumber ∧
      QuasiCompact specRatToSpecDualNumber ∧ QuasiSeparated specRatToSpecDualNumber ∧
      ¬ Flat specRatToSpecDualNumber ∧
      IsIso (pullback.snd specRatToSpecDualNumber specRatToSpecDualNumber) ∧
      IsOpenImmersion (pullback.snd specRatToSpecDualNumber specRatToSpecDualNumber) ∧
      Flat (pullback.snd specRatToSpecDualNumber specRatToSpecDualNumber) ∧
      ¬ IsIso specRatToSpecDualNumber ∧ ¬ IsOpenImmersion specRatToSpecDualNumber ∧
      ¬ IsReduced (Spec (.of (DualNumber ℚ))) := by
  have hci := isClosedImmersion_specRatToSpecDualNumber
  have : Mono specRatToSpecDualNumber := inferInstance
  have hiso : IsIso (pullback.snd specRatToSpecDualNumber specRatToSpecDualNumber) := inferInstance
  exact ⟨⟨⟨⊥, Ideal.isPrime_bot⟩⟩, inferInstance, surjective_specRatToSpecDualNumber, hci,
    inferInstance, locallyOfFinitePresentation_specRatToSpecDualNumber, inferInstance,
    inferInstance, not_flat_specRatToSpecDualNumber, hiso, inferInstance, inferInstance,
    fun _ ↦ not_flat_specRatToSpecDualNumber inferInstance,
    fun _ ↦ not_flat_specRatToSpecDualNumber inferInstance, not_isReduced_specDualNumberRat⟩

/-! #### Part (iv): Non-descent of absolute affineness along an fppf/fpqc cover -/

/-- The standard two-chart affine open covering morphism `𝔸¹_ℚ ⨿ 𝔸¹_ℚ ⟶ ℙ¹_ℚ`. -/
noncomputable def projectiveLineTwoChartCover :
    Spec (.of (Polynomial ℚ)) ⨿ Spec (.of (Polynomial ℚ)) ⟶ projectiveLine ℚ :=
  coprod.desc (projectiveLine.polynomialChartι ℚ 0) (projectiveLine.polynomialChartι ℚ 1)

/-- Definitional equation for `projectiveLineTwoChartCover` as a coproduct of the two charts. -/
theorem projectiveLineTwoChartCover_def : projectiveLineTwoChartCover =
    coprod.desc (projectiveLine.polynomialChartι ℚ 0) (projectiveLine.polynomialChartι ℚ 1) := rfl

/-- Composing `projectiveLineTwoChartCover` with `coprod.inl` yields the `0`-th chart. -/
@[simp, grind =]
theorem inl_projectiveLineTwoChartCover :
    coprod.inl ≫ projectiveLineTwoChartCover = projectiveLine.polynomialChartι ℚ 0 :=
  coprod.inl_desc _ _

/-- Composing `projectiveLineTwoChartCover` with `coprod.inr` yields the `1`-st chart. -/
@[simp, grind =]
theorem inr_projectiveLineTwoChartCover :
    coprod.inr ≫ projectiveLineTwoChartCover = projectiveLine.polynomialChartι ℚ 1 :=
  coprod.inr_desc _ _

/-- The two-chart covering `𝔸¹_ℚ ⨿ 𝔸¹_ℚ ⟶ ℙ¹_ℚ` is surjective. -/
theorem surjective_projectiveLineTwoChartCover : Surjective projectiveLineTwoChartCover :=
  ⟨fun x ↦ by
    rcases (projectiveLine.range_polynomialChartι_union_range_polynomialChartι ℚ ▸ Set.mem_univ x :
        x ∈ Set.range (projectiveLine.polynomialChartι ℚ 0) ∪
          Set.range (projectiveLine.polynomialChartι ℚ 1)) with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨(coprod.inl : Spec (.of (Polynomial ℚ)) ⟶ _) y,
        by rw [← Scheme.Hom.comp_apply, inl_projectiveLineTwoChartCover]⟩
    · exact ⟨(coprod.inr : Spec (.of (Polynomial ℚ)) ⟶ _) y,
        by rw [← Scheme.Hom.comp_apply, inr_projectiveLineTwoChartCover]⟩⟩

/-- The two-chart covering `𝔸¹_ℚ ⨿ 𝔸¹_ℚ ⟶ ℙ¹_ℚ` is both fppf and fpqc. -/
theorem fppf_and_fpqc_projectiveLineTwoChartCover :
    Flat projectiveLineTwoChartCover ∧ QuasiCompact projectiveLineTwoChartCover ∧
      LocallyOfFinitePresentation projectiveLineTwoChartCover := by
  have : IsZariskiLocalAtSource @Flat.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  have : IsZariskiLocalAtSource @LocallyOfFinitePresentation.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.FinitePresentation)
  have hlfp_chart {X Y : Scheme.{0}} (g : X ⟶ Y) [IsOpenImmersion g] :
      LocallyOfFinitePresentation g :=
    HasRingHomProperty.of_isOpenImmersion
      RingHom.finitePresentation_holdsForLocalizationAway.containsIdentities
  refine ⟨?_, QuasiCompact.of_comp projectiveLineTwoChartCover (terminal.from _), ?_⟩
  · rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Flat) (coprodOpenCover.{0, 0} _ _)]
    rintro (⟨⟩ | ⟨⟩)
    · change Flat (coprod.inl ≫ projectiveLineTwoChartCover)
      rw [inl_projectiveLineTwoChartCover]; infer_instance
    · change Flat (coprod.inr ≫ projectiveLineTwoChartCover)
      rw [inr_projectiveLineTwoChartCover]; infer_instance
  · rw [IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFinitePresentation)
      (coprodOpenCover.{0, 0} _ _)]
    rintro (⟨⟩ | ⟨⟩)
    · change LocallyOfFinitePresentation (coprod.inl ≫ projectiveLineTwoChartCover)
      rw [inl_projectiveLineTwoChartCover]; exact hlfp_chart _
    · change LocallyOfFinitePresentation (coprod.inr ≫ projectiveLineTwoChartCover)
      rw [inr_projectiveLineTwoChartCover]; exact hlfp_chart _

/-- The projective line `ℙ¹_ℚ` is not an affine scheme. -/
theorem not_isAffine_projectiveLine_rat : ¬ IsAffine (projectiveLine ℚ) := fun _ ↦ by
  have hfield : IsField Γ(projectiveLine ℚ, ⊤) :=
    isField_of_universallyClosed ℚ (projectiveLine ℚ ↘ Spec (.of ℚ))
  have : Subsingleton ↥(Spec Γ(projectiveLine ℚ, ⊤)) := by
    change Subsingleton (PrimeSpectrum ↑Γ(projectiveLine ℚ, ⊤))
    let _ : Field ↑Γ(projectiveLine ℚ, ⊤) := hfield.toField; infer_instance
  have : Subsingleton (projectiveLine ℚ) :=
    (projectiveLine ℚ).isoSpec.hom.homeomorph.injective.subsingleton
  let q₀ : ↥(Spec (.of (Polynomial ℚ))) := ⟨⊥, Ideal.isPrime_bot⟩
  exact projectiveLine.infinity_notMem_range_polynomialChartι ℚ
    ⟨q₀, (Subsingleton.elim (projectiveLine.infinity ℚ)
      (projectiveLine.polynomialChartι ℚ 0 q₀)).symm⟩

/-- Absolute affineness does not descend along fppf/fpqc covers (`𝔸¹_ℚ ⨿ 𝔸¹_ℚ ⟶ ℙ¹_ℚ`). -/
theorem non_descent_isAffine_projectiveLine :
    Nontrivial ↥(Spec (.of (Polynomial ℚ)) ⨿ Spec (.of (Polynomial ℚ))) ∧
      IsAffine (Spec (.of (Polynomial ℚ)) ⨿ Spec (.of (Polynomial ℚ))) ∧
      Surjective projectiveLineTwoChartCover ∧ Flat projectiveLineTwoChartCover ∧
      QuasiCompact projectiveLineTwoChartCover ∧
      LocallyOfFinitePresentation projectiveLineTwoChartCover ∧
      ¬ IsAffine (projectiveLine ℚ) := by
  let q₀ : ↥(Spec (.of (Polynomial ℚ))) := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨hf, hqc, hlfp⟩ := fppf_and_fpqc_projectiveLineTwoChartCover
  exact ⟨⟨(coprod.inl : Spec (.of (Polynomial ℚ)) ⟶ _) q₀,
    (coprod.inr : Spec (.of (Polynomial ℚ)) ⟶ _) q₀, inl_ne_inr _ _ q₀ q₀⟩,
    inferInstance, surjective_projectiveLineTwoChartCover, hf, hqc, hlfp,
    not_isAffine_projectiveLine_rat⟩

end AlgebraicGeometry
