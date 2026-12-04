module

public import PaperLib.RepresentationTheory.Quiver.ExceptionalSequence.Mutation

/-!
# Orthogonality Preservation, Braid Action, and Uniqueness of Mutations

This module establishes the categorical properties of the Crawley-Boevey (1993) / Ringel (1994)
mutations `leftMutation` and `rightMutation` on exceptional pairs and sequences in
`TauCeti.QuiverRep k Q`:

1. **Hom–Ext orthogonality and 2-out-of-3**:
   `IsHomExtOrthogonal A B := (∀ f : A ⟶ B, f = 0) ∧ ExtZero A B` satisfies the 2-out-of-3 property
   in both variables on any short exact sequence (`isHomExtOrthogonal_shortExact_right`,
   `isHomExtOrthogonal_shortExact_left`).
2. **Preservation of orthogonal complements**:
   Left and right mutations preserve both left and right Hom–Ext orthogonal complements
   (`isHomExtOrthogonal_leftMutation_right_iff`, `isHomExtOrthogonal_leftMutation_left_iff`,
   `isHomExtOrthogonal_rightMutation_right_iff`, `isHomExtOrthogonal_rightMutation_left_iff`).
3. **Braid group action on exceptional sequences**:
   Adjacent mutations `leftMutateSeq` and `rightMutateSeq` preserve `IsExceptionalSeq`
   (`IsExceptionalSeq.leftMutateSeq`, `IsExceptionalSeq.rightMutateSeq`).
4. **Uniqueness and mutual inverses**:
   * Exceptional representations with equal dimension vector and vanishing `Ext¹` are isomorphic
     (`iso_of_isExceptional_of_dimVector_eq_of_extZero`).
   * Left and right mutations are mutually inverse up to isomorphism:
     `Nonempty (rightMutation (leftMutation X Y) X ≅ Y)` (`rightMutation_leftMutation_iso`) and
     `Nonempty (leftMutation Y (rightMutation X Y) ≅ X)` (`leftMutation_rightMutation_iso`).

## Main declarations

* `TauCeti.QuiverRep.IsHomExtOrthogonal`, `TauCeti.QuiverRep.isHomExtOrthogonal_def`,
  `TauCeti.QuiverRep.isHomExtOrthogonal_iff`,
  `TauCeti.QuiverRep.isHomExtOrthogonal_shortExact_right`,
  `TauCeti.QuiverRep.isHomExtOrthogonal_shortExact_left`.
* `TauCeti.QuiverRep.isHomExtOrthogonal_leftMutation_right_iff`,
  `TauCeti.QuiverRep.isHomExtOrthogonal_leftMutation_left_iff`,
  `TauCeti.QuiverRep.isHomExtOrthogonal_rightMutation_right_iff`,
  `TauCeti.QuiverRep.isHomExtOrthogonal_rightMutation_left_iff`.
* `TauCeti.QuiverRep.leftMutateSeq`, `TauCeti.QuiverRep.rightMutateSeq`,
  `TauCeti.QuiverRep.IsExceptionalSeq.leftMutateSeq`,
  `TauCeti.QuiverRep.IsExceptionalSeq.rightMutateSeq`.
* `TauCeti.QuiverRep.iso_of_isExceptional_of_dimVector_eq_of_extZero`,
  `TauCeti.QuiverRep.rightMutation_leftMutation_iso`,
  `TauCeti.QuiverRep.leftMutation_rightMutation_iso`.
-/

public section

namespace TauCeti.QuiverRep

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

section BraidAndUniqueness
universe u v w t
variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]

/-- Orthogonality relation `Hom(A, B) = 0 ∧ Ext¹(A, B) = 0` (`A ⊥ B`). -/
def IsHomExtOrthogonal (A B : QuiverRep.{u, v, w, t} k Q) : Prop :=
  (∀ f : A ⟶ B, f = 0) ∧ ExtZero A B

/-- Definitional unfolding of `TauCeti.QuiverRep.IsHomExtOrthogonal`. -/
theorem isHomExtOrthogonal_def (A B : QuiverRep.{u, v, w, t} k Q) :
    IsHomExtOrthogonal A B = ((∀ f : A ⟶ B, f = 0) ∧ ExtZero A B) := (rfl)

/-- Equivalence unfolding `TauCeti.QuiverRep.IsHomExtOrthogonal`. -/
@[grind =] theorem isHomExtOrthogonal_iff (A B : QuiverRep.{u, v, w, t} k Q) :
    IsHomExtOrthogonal A B ↔ (∀ f : A ⟶ B, f = 0) ∧ ExtZero A B := Iff.rfl

/-- Two-out-of-three property of `IsHomExtOrthogonal` in the second variable on any short exact
sequence `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0`. -/
theorem isHomExtOrthogonal_shortExact_right {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)}
    (hS : S.ShortExact) (Z : QuiverRep.{u, v, w, t} k Q) :
    (IsHomExtOrthogonal Z S.X₁ → IsHomExtOrthogonal Z S.X₃ → IsHomExtOrthogonal Z S.X₂) ∧
    (IsHomExtOrthogonal Z S.X₁ → IsHomExtOrthogonal Z S.X₂ → IsHomExtOrthogonal Z S.X₃) ∧
    (IsHomExtOrthogonal Z S.X₂ → IsHomExtOrthogonal Z S.X₃ → IsHomExtOrthogonal Z S.X₁) := by
  have := hS.mono_f
  have := hS.epi_g
  refine ⟨fun h₁ h₃ ↦ ⟨fun f ↦ ?_, ExtZero.of_shortExact_right hS h₁.2 h₃.2⟩,
    fun h₁ h₂ ↦ ⟨fun f ↦ ?_, h₂.2.of_epi_right S.g⟩,
    fun h₂ h₃ ↦ ⟨fun f ↦ ?_, ?_⟩⟩
  · have hfg : f ≫ S.g = 0 := h₃.1 (f ≫ S.g)
    obtain ⟨h, hh⟩ := hom_covariant_exact hS f hfg
    rw [← hh, h₁.1 h, zero_comp]
  · have hδ0 : extSpaceConnectingRight hS Z f = 0 :=
      Subsingleton.elim (α := extSpace Z S.X₁)
        (h := (extZero_iff_subsingleton Z S.X₁).mp h₁.2) _ _
    obtain ⟨ψ, hψ⟩ := (extSpace_covariant_exact_hom_to_ext hS Z f).mp hδ0
    rw [← hψ, h₂.1 ψ, zero_comp]
  · exact (cancel_mono S.f).mp ((h₂.1 (f ≫ S.f)).trans (zero_comp).symm)
  · rw [extZero_iff_subsingleton]
    refine subsingleton_of_forall_eq 0 fun e ↦ ?_
    have hfe : extSpaceMapRight Z S.f e = 0 :=
      Subsingleton.elim (α := extSpace Z S.X₂)
        (h := (extZero_iff_subsingleton Z S.X₂).mp h₂.2) _ _
    obtain ⟨φ, rfl⟩ := (extSpace_covariant_exact_ext_to_ext₁ hS Z e).mp hfe
    rw [h₃.1 φ, map_zero]

/-- Two-out-of-three property of `IsHomExtOrthogonal` in the first variable on any short exact
sequence `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0`. -/
theorem isHomExtOrthogonal_shortExact_left {S : ShortComplex (QuiverRep.{u, v, w, t} k Q)}
    (hS : S.ShortExact) (Z : QuiverRep.{u, v, w, t} k Q) :
    (IsHomExtOrthogonal S.X₁ Z → IsHomExtOrthogonal S.X₃ Z → IsHomExtOrthogonal S.X₂ Z) ∧
    (IsHomExtOrthogonal S.X₁ Z → IsHomExtOrthogonal S.X₂ Z → IsHomExtOrthogonal S.X₃ Z) ∧
    (IsHomExtOrthogonal S.X₂ Z → IsHomExtOrthogonal S.X₃ Z → IsHomExtOrthogonal S.X₁ Z) := by
  have := hS.mono_f
  have := hS.epi_g
  refine ⟨fun h₁ h₃ ↦ ⟨fun f ↦ ?_, ExtZero.of_shortExact_left hS h₁.2 h₃.2⟩,
    fun h₁ h₂ ↦ ⟨fun f ↦ ?_, ?_⟩,
    fun h₂ h₃ ↦ ⟨fun f ↦ ?_, h₂.2.of_mono_left S.f⟩⟩
  · have hff : S.f ≫ f = 0 := h₁.1 (S.f ≫ f)
    obtain ⟨h, hh⟩ := hom_contravariant_exact hS f hff
    rw [← hh, h₃.1 h, comp_zero]
  · exact (cancel_epi S.g).mp ((h₂.1 (S.g ≫ f)).trans (comp_zero).symm)
  · rw [extZero_iff_subsingleton]
    refine subsingleton_of_forall_eq 0 fun e ↦ ?_
    have hge : extSpaceMapLeft S.g Z e = 0 :=
      Subsingleton.elim (α := extSpace S.X₂ Z)
        (h := (extZero_iff_subsingleton S.X₂ Z).mp h₂.2) _ _
    obtain ⟨φ, rfl⟩ := (extSpace_contravariant_exact_ext_to_ext₃ hS Z e).mp hge
    rw [h₁.1 φ, map_zero]
  · have hδ0 : extSpaceConnectingLeft hS Z f = 0 :=
      Subsingleton.elim (α := extSpace S.X₃ Z)
        (h := (extZero_iff_subsingleton S.X₃ Z).mp h₃.2) _ _
    obtain ⟨ψ, hψ⟩ := (extSpace_contravariant_exact_hom_to_ext hS Z f).mp hδ0
    rw [← hψ, h₂.1 ψ, comp_zero]

private lemma shortExact_cokernel {A B : QuiverRep.{u, v, w, t} k Q} (f : A ⟶ B) [Mono f] :
    (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f))
    inferInstance inferInstance

private lemma shortExact_kernel {A B : QuiverRep.{u, v, w, t} k Q} (f : A ⟶ B) [Epi f] :
    (ShortComplex.mk (kernel.ι f) f (kernel.condition f)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel f))
    inferInstance inferInstance

/-- **Right-orthogonality preservation under left mutation**:
`Z ⊥ {X, Y}` iff `Z ⊥ {leftMutation X Y, X}`. -/
theorem isHomExtOrthogonal_leftMutation_right_iff [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    [IsAlgClosed k] {X Y : QuiverRep.{u, v, w, t} k Q} (hXY : IsExceptionalPair X Y)
    (Z : QuiverRep.{u, v, w, t} k Q) :
    (IsHomExtOrthogonal Z X ∧ IsHomExtOrthogonal Z Y) ↔
      (IsHomExtOrthogonal Z (leftMutation X Y) ∧ IsHomExtOrthogonal Z X) := by
  have h1X := hXY.left.finrank_hom_self_eq_one
  have hXfd := hXY.left.isFinDim
  have hYfd := hXY.right.isFinDim
  rcases leftMutation_cases hXY h1X with
    ⟨_, _, hL⟩ | ⟨_, _, hL⟩ | ⟨_, _, hmono, hL⟩ | ⟨_, _, _, hepi, hL⟩
  · rw [hL]; exact and_comm
  · rw [hL]
    let d := Module.finrank k (extSpace X Y)
    have hS := arrowExtensionComplex_shortExact (copyRep X d) Y
      (canonicalUniversalCocycleLeft hXfd hYfd)
    have h23 := isHomExtOrthogonal_shortExact_right hS Z
    refine ⟨fun ⟨hZX, hZY⟩ ↦ ⟨h23.1 hZY ⟨hom_copyRep_right_eq_zero hZX.1 d, hZX.2.copyRep_right d⟩,
      hZX⟩, fun ⟨hZL, hZX⟩ ↦ ⟨hZX, h23.2.2 hZL
      ⟨hom_copyRep_right_eq_zero hZX.1 d, hZX.2.copyRep_right d⟩⟩⟩
  · rw [hL]
    let d := Module.finrank k (X ⟶ Y)
    have := hmono
    have h23 :=
      isHomExtOrthogonal_shortExact_right (shortExact_cokernel (canonicalEval hXfd hYfd)) Z
    refine ⟨fun ⟨hZX, hZY⟩ ↦ ⟨h23.2.1
      ⟨hom_copyRep_right_eq_zero hZX.1 d, hZX.2.copyRep_right d⟩ hZY, hZX⟩,
      fun ⟨hZL, hZX⟩ ↦ ⟨hZX, h23.1
        ⟨hom_copyRep_right_eq_zero hZX.1 d, hZX.2.copyRep_right d⟩ hZL⟩⟩
  · rw [hL]
    let d := Module.finrank k (X ⟶ Y)
    have := hepi
    have h23 :=
      isHomExtOrthogonal_shortExact_right (shortExact_kernel (canonicalEval hXfd hYfd)) Z
    refine ⟨fun ⟨hZX, hZY⟩ ↦ ⟨h23.2.2
      ⟨hom_copyRep_right_eq_zero hZX.1 d, hZX.2.copyRep_right d⟩ hZY, hZX⟩,
      fun ⟨hZL, hZX⟩ ↦ ⟨hZX, h23.2.1 hZL
        ⟨hom_copyRep_right_eq_zero hZX.1 d, hZX.2.copyRep_right d⟩⟩⟩

/-- **Left-orthogonality preservation under left mutation**:
`{X, Y} ⊥ Z` iff `{leftMutation X Y, X} ⊥ Z`. -/
theorem isHomExtOrthogonal_leftMutation_left_iff [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    [IsAlgClosed k] {X Y : QuiverRep.{u, v, w, t} k Q} (hXY : IsExceptionalPair X Y)
    (Z : QuiverRep.{u, v, w, t} k Q) :
    (IsHomExtOrthogonal X Z ∧ IsHomExtOrthogonal Y Z) ↔
      (IsHomExtOrthogonal (leftMutation X Y) Z ∧ IsHomExtOrthogonal X Z) := by
  have h1X := hXY.left.finrank_hom_self_eq_one
  have hXfd := hXY.left.isFinDim
  have hYfd := hXY.right.isFinDim
  rcases leftMutation_cases hXY h1X with
    ⟨_, _, hL⟩ | ⟨_, _, hL⟩ | ⟨_, _, hmono, hL⟩ | ⟨_, _, _, hepi, hL⟩
  · rw [hL]; exact and_comm
  · rw [hL]
    let d := Module.finrank k (extSpace X Y)
    have hS := arrowExtensionComplex_shortExact (copyRep X d) Y
      (canonicalUniversalCocycleLeft hXfd hYfd)
    have h23 := isHomExtOrthogonal_shortExact_left hS Z
    refine ⟨fun ⟨hXZ, hYZ⟩ ↦ ⟨h23.1 hYZ ⟨hom_copyRep_left_eq_zero hXZ.1 d, hXZ.2.copyRep_left d⟩,
      hXZ⟩, fun ⟨hLZ, hXZ⟩ ↦ ⟨hXZ, h23.2.2 hLZ
      ⟨hom_copyRep_left_eq_zero hXZ.1 d, hXZ.2.copyRep_left d⟩⟩⟩
  · rw [hL]
    let d := Module.finrank k (X ⟶ Y)
    have := hmono
    have h23 := isHomExtOrthogonal_shortExact_left (shortExact_cokernel (canonicalEval hXfd hYfd)) Z
    refine ⟨fun ⟨hXZ, hYZ⟩ ↦ ⟨h23.2.1 ⟨hom_copyRep_left_eq_zero hXZ.1 d, hXZ.2.copyRep_left d⟩ hYZ,
      hXZ⟩, fun ⟨hLZ, hXZ⟩ ↦ ⟨hXZ, h23.1
      ⟨hom_copyRep_left_eq_zero hXZ.1 d, hXZ.2.copyRep_left d⟩ hLZ⟩⟩
  · rw [hL]
    let d := Module.finrank k (X ⟶ Y)
    have := hepi
    have h23 := isHomExtOrthogonal_shortExact_left (shortExact_kernel (canonicalEval hXfd hYfd)) Z
    refine ⟨fun ⟨hXZ, hYZ⟩ ↦ ⟨h23.2.2 ⟨hom_copyRep_left_eq_zero hXZ.1 d, hXZ.2.copyRep_left d⟩ hYZ,
      hXZ⟩, fun ⟨hLZ, hXZ⟩ ↦ ⟨hXZ, h23.2.1 hLZ
      ⟨hom_copyRep_left_eq_zero hXZ.1 d, hXZ.2.copyRep_left d⟩⟩⟩

/-- **Right-orthogonality preservation under right mutation**:
`Z ⊥ {X, Y}` iff `Z ⊥ {Y, rightMutation X Y}`. -/
theorem isHomExtOrthogonal_rightMutation_right_iff [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    [IsAlgClosed k] {X Y : QuiverRep.{u, v, w, t} k Q} (hXY : IsExceptionalPair X Y)
    (Z : QuiverRep.{u, v, w, t} k Q) :
    (IsHomExtOrthogonal Z X ∧ IsHomExtOrthogonal Z Y) ↔
      (IsHomExtOrthogonal Z Y ∧ IsHomExtOrthogonal Z (rightMutation X Y)) := by
  have h1Y := hXY.right.finrank_hom_self_eq_one
  have hXfd := hXY.left.isFinDim
  have hYfd := hXY.right.isFinDim
  rcases rightMutation_cases hXY h1Y with
    ⟨_, _, hR⟩ | ⟨_, _, hR⟩ | ⟨_, _, hmono, hR⟩ | ⟨_, _, _, hepi, hR⟩
  · rw [hR]; exact and_comm
  · rw [hR]
    let d := Module.finrank k (extSpace X Y)
    have hS := arrowExtensionComplex_shortExact X (copyRep Y d)
      (canonicalUniversalCocycleRight hXfd hYfd)
    have h23 := isHomExtOrthogonal_shortExact_right hS Z
    refine ⟨fun ⟨hZX, hZY⟩ ↦ ⟨hZY, h23.1 ⟨hom_copyRep_right_eq_zero hZY.1 d, hZY.2.copyRep_right d⟩
      hZX⟩, fun ⟨hZY, hZR⟩ ↦ ⟨h23.2.1 ⟨hom_copyRep_right_eq_zero hZY.1 d, hZY.2.copyRep_right d⟩
      hZR, hZY⟩⟩
  · rw [hR]
    let d := Module.finrank k (X ⟶ Y)
    have := hmono
    have h23 :=
      isHomExtOrthogonal_shortExact_right (shortExact_cokernel (canonicalCoeval hXfd hYfd)) Z
    refine ⟨fun ⟨hZX, hZY⟩ ↦ ⟨hZY, h23.2.1 hZX
      ⟨hom_copyRep_right_eq_zero hZY.1 d, hZY.2.copyRep_right d⟩⟩, fun ⟨hZY, hZR⟩ ↦ ⟨h23.2.2
      ⟨hom_copyRep_right_eq_zero hZY.1 d, hZY.2.copyRep_right d⟩ hZR, hZY⟩⟩
  · rw [hR]
    let d := Module.finrank k (X ⟶ Y)
    have := hepi
    have h23 :=
      isHomExtOrthogonal_shortExact_right (shortExact_kernel (canonicalCoeval hXfd hYfd)) Z
    refine ⟨fun ⟨hZX, hZY⟩ ↦ ⟨hZY, h23.2.2 hZX
      ⟨hom_copyRep_right_eq_zero hZY.1 d, hZY.2.copyRep_right d⟩⟩, fun ⟨hZY, hZR⟩ ↦ ⟨h23.1 hZR
      ⟨hom_copyRep_right_eq_zero hZY.1 d, hZY.2.copyRep_right d⟩, hZY⟩⟩

/-- **Left-orthogonality preservation under right mutation**:
`{X, Y} ⊥ Z` iff `{Y, rightMutation X Y} ⊥ Z`. -/
theorem isHomExtOrthogonal_rightMutation_left_iff [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    [IsAlgClosed k] {X Y : QuiverRep.{u, v, w, t} k Q} (hXY : IsExceptionalPair X Y)
    (Z : QuiverRep.{u, v, w, t} k Q) :
    (IsHomExtOrthogonal X Z ∧ IsHomExtOrthogonal Y Z) ↔
      (IsHomExtOrthogonal Y Z ∧ IsHomExtOrthogonal (rightMutation X Y) Z) := by
  have h1Y := hXY.right.finrank_hom_self_eq_one
  have hXfd := hXY.left.isFinDim
  have hYfd := hXY.right.isFinDim
  rcases rightMutation_cases hXY h1Y with
    ⟨_, _, hR⟩ | ⟨_, _, hR⟩ | ⟨_, _, hmono, hR⟩ | ⟨_, _, _, hepi, hR⟩
  · rw [hR]; exact and_comm
  · rw [hR]
    let d := Module.finrank k (extSpace X Y)
    have hS := arrowExtensionComplex_shortExact X (copyRep Y d)
      (canonicalUniversalCocycleRight hXfd hYfd)
    have h23 := isHomExtOrthogonal_shortExact_left hS Z
    refine ⟨fun ⟨hXZ, hYZ⟩ ↦ ⟨hYZ, h23.1 ⟨hom_copyRep_left_eq_zero hYZ.1 d, hYZ.2.copyRep_left d⟩
      hXZ⟩, fun ⟨hYZ, hRZ⟩ ↦ ⟨h23.2.1 ⟨hom_copyRep_left_eq_zero hYZ.1 d, hYZ.2.copyRep_left d⟩
      hRZ, hYZ⟩⟩
  · rw [hR]
    let d := Module.finrank k (X ⟶ Y)
    have := hmono
    have h23 :=
      isHomExtOrthogonal_shortExact_left (shortExact_cokernel (canonicalCoeval hXfd hYfd)) Z
    refine ⟨fun ⟨hXZ, hYZ⟩ ↦ ⟨hYZ, h23.2.1 hXZ
      ⟨hom_copyRep_left_eq_zero hYZ.1 d, hYZ.2.copyRep_left d⟩⟩, fun ⟨hYZ, hRZ⟩ ↦ ⟨h23.2.2
      ⟨hom_copyRep_left_eq_zero hYZ.1 d, hYZ.2.copyRep_left d⟩ hRZ, hYZ⟩⟩
  · rw [hR]
    let d := Module.finrank k (X ⟶ Y)
    have := hepi
    have h23 :=
      isHomExtOrthogonal_shortExact_left (shortExact_kernel (canonicalCoeval hXfd hYfd)) Z
    refine ⟨fun ⟨hXZ, hYZ⟩ ↦ ⟨hYZ, h23.2.2 hXZ
      ⟨hom_copyRep_left_eq_zero hYZ.1 d, hYZ.2.copyRep_left d⟩⟩, fun ⟨hYZ, hRZ⟩ ↦ ⟨h23.1 hRZ
      ⟨hom_copyRep_left_eq_zero hYZ.1 d, hYZ.2.copyRep_left d⟩, hYZ⟩⟩

/-- **Uniqueness of exceptional representations with equal dimension vector and vanishing
`Ext¹`**: if `M` and `N` are exceptional over a finite quiver `Q` and an algebraically closed field
`k` with `dimVector M = dimVector N` and `ExtZero N M`, then `M ≅ N`. -/
theorem iso_of_isExceptional_of_dimVector_eq_of_extZero [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]
    [IsAlgClosed k] {M N : QuiverRep.{u, v, w, t} k Q}
    (hM : IsExceptional M) (hN : IsExceptional N) (hdim : dimVector M = dimVector N)
    (hext : ExtZero N M) : Nonempty (M ≅ N) := by
  let _ := Fintype.ofFinite Q
  let _ := fun i j : Q ↦ Fintype.ofFinite (i ⟶ j)
  have heul : eulerForm Q (fun i ↦ (dimVector M i : ℤ)) (fun i ↦ (dimVector N i : ℤ)) = 1 := by
    rw [← hdim]
    exact hM.eulerForm_self_eq_one
  rw [eulerForm_eq_finrank_hom_sub_finrank_ext hM.isFinDim hN.isFinDim] at heul
  have hpos : 0 < Module.finrank k (M ⟶ N) := by omega
  have hnt : Nontrivial (M ⟶ N) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨f, hf⟩ := exists_ne (0 : M ⟶ N)
  have hiso : IsIso f := by
    rcases mono_or_epi_of_extZero hM.isFinDim hN.isFinDim hM.indecomposable hN.indecomposable
        hext hf with hmono | hepi
    · refine (NatTrans.isIso_iff_isIso_app f).mpr fun a ↦ ?_
      let _ : FiniteDimensional k (M.obj a) := isFinDim_iff.mp hM.isFinDim a
      let _ : FiniteDimensional k (N.obj a) := isFinDim_iff.mp hN.isFinDim a
      have hinj : Function.Injective (f.app a).hom :=
        (ModuleCat.mono_iff_injective _).mp inferInstance
      have hfr : Module.finrank k (M.obj a) = Module.finrank k (N.obj a) :=
        (dimVector_apply M (a : Q)).symm.trans
          ((congrFun hdim (a : Q)).trans (dimVector_apply N (a : Q)))
      exact (ConcreteCategory.isIso_iff_bijective (f.app a)).mpr
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj⟩
    · refine (NatTrans.isIso_iff_isIso_app f).mpr fun a ↦ ?_
      let _ : FiniteDimensional k (M.obj a) := isFinDim_iff.mp hM.isFinDim a
      let _ : FiniteDimensional k (N.obj a) := isFinDim_iff.mp hN.isFinDim a
      have hsurj : Function.Surjective (f.app a).hom :=
        (ModuleCat.epi_iff_surjective _).mp inferInstance
      have hfr : Module.finrank k (M.obj a) = Module.finrank k (N.obj a) :=
        (dimVector_apply M (a : Q)).symm.trans
          ((congrFun hdim (a : Q)).trans (dimVector_apply N (a : Q)))
      exact (ConcreteCategory.isIso_iff_bijective (f.app a)).mpr
        ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mpr hsurj, hsurj⟩
  exact ⟨asIso f⟩

/-- **Mutual Inverse Theorem (Right after Left)**: for any exceptional pair `(X, Y)` over a finite
quiver `Q` and an algebraically closed field `k`, `rightMutation (leftMutation X Y) X ≅ Y`. -/
theorem rightMutation_leftMutation_iso [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] [IsAlgClosed k]
    {X Y : QuiverRep.{u, v, w, t} k Q} (hXY : IsExceptionalPair X Y) :
    Nonempty (rightMutation (leftMutation X Y) X ≅ Y) := by
  let _ := Fintype.ofFinite Q
  let _ := fun i j : Q ↦ Fintype.ofFinite (i ⟶ j)
  let L := leftMutation X Y
  let R := rightMutation L X
  have hLX : IsExceptionalPair L X := isExceptionalPair_leftMutation hXY
  have hXR : IsExceptionalPair X R := isExceptionalPair_rightMutation hLX
  -- Step 1: dimVector R = dimVector Y via the involutive Euler reflection!
  let x : Q → ℤ := fun i ↦ (dimVector X i : ℤ)
  let y : Q → ℤ := fun i ↦ (dimVector Y i : ℤ)
  let l : Q → ℤ := fun i ↦ (dimVector L i : ℤ)
  let r : Q → ℤ := fun i ↦ (dimVector R i : ℤ)
  have hxx : eulerForm Q x x = 1 := hXY.left.eulerForm_self_eq_one
  have hyx : eulerForm Q y x = 0 := by
    rw [eulerForm_eq_finrank_hom_sub_finrank_ext hXY.right.isFinDim hXY.left.isFinDim]
    have _ : Subsingleton (Y ⟶ X) := subsingleton_of_forall_eq 0 hXY.hom_eq_zero
    have _ : Subsingleton (extSpace Y X) := (extZero_iff_subsingleton Y X).mp hXY.extZero_right_left
    have h1 : Module.finrank k (Y ⟶ X) = 0 := Module.finrank_zero_of_subsingleton
    have h2 : Module.finrank k (extSpace Y X) = 0 := Module.finrank_zero_of_subsingleton
    rw [h1, h2]; norm_num
  have hdimL : l = y - eulerForm Q x y • x ∨ l = -(y - eulerForm Q x y • x) :=
    dimVector_leftMutation_euler_reflection hXY
  have hdimR : r = l - eulerForm Q l x • x ∨ r = -(l - eulerForm Q l x • x) :=
    dimVector_rightMutation_euler_reflection hLX
  have hlx : eulerForm Q l x = -eulerForm Q x y ∨ eulerForm Q l x = eulerForm Q x y := by
    rcases hdimL with hl | hl
    · left; rw [hl, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hyx, hxx]; ring
    · right; rw [hl, map_neg, map_sub, map_smul, LinearMap.neg_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, hyx, hxx]; ring
  have hr_eq_pm_y : r = y ∨ r = -y := by
    rcases hdimL with hl | hl <;> rcases hdimR with hr | hr
    · left
      have hlx' : eulerForm Q l x = -eulerForm Q x y := by
        rw [hl, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          hyx, hxx]; ring
      rw [hr, hlx', hl]; ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    · right
      have hlx' : eulerForm Q l x = -eulerForm Q x y := by
        rw [hl, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          hyx, hxx]; ring
      rw [hr, hlx', hl]; ext i
      simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    · right
      have hlx' : eulerForm Q l x = eulerForm Q x y := by
        rw [hl, map_neg, map_sub, map_smul, LinearMap.neg_apply, LinearMap.sub_apply,
          LinearMap.smul_apply, smul_eq_mul, hyx, hxx]; ring
      rw [hr, hlx', hl]; ext i
      simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    · left
      have hlx' : eulerForm Q l x = eulerForm Q x y := by
        rw [hl, map_neg, map_sub, map_smul, LinearMap.neg_apply, LinearMap.sub_apply,
          LinearMap.smul_apply, smul_eq_mul, hyx, hxx]; ring
      rw [hr, hlx', hl]; ext i
      simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hdim_eq : dimVector R = dimVector Y := by
    rcases hr_eq_pm_y with hry | hry
    · funext i
      exact Int.ofNat.inj (congrFun hry i)
    · exfalso
      have hY0 : dimVector Y = 0 := by
        funext i
        have hi := congrFun hry i
        change (dimVector R i : ℤ) = -(dimVector Y i : ℤ) at hi
        simp only [Pi.zero_apply]
        omega
      exact dimVector_ne_zero_of_indecomposable
        (fun i : Q ↦ isFinDim_iff.mp hXY.right.isFinDim ((Paths.of Q).obj i))
        hXY.right.indecomposable hY0
  have h1X := hXY.left.finrank_hom_self_eq_one
  have hXfd := hXY.left.isFinDim
  have hYfd := hXY.right.isFinDim
  have hExtYR : ExtZero Y R := by
    have hYX_orth : ∀ m : ℕ, IsHomExtOrthogonal Y (copyRep X m) := fun m ↦
      ⟨hom_copyRep_right_eq_zero hXY.hom_eq_zero m, hXY.extZero_right_left.copyRep_right m⟩
    have h_of_extYL : ExtZero Y L → ExtZero Y R := fun hExtYL ↦ by
      rcases rightMutation_cases hLX h1X with
        ⟨_, _, hR⟩ | ⟨_, _, hR⟩ | ⟨_, _, hmono, hR⟩ | ⟨_, _, _, hepi, hR⟩
      · change ExtZero Y (rightMutation L X); rw [hR]; exact hExtYL
      · change ExtZero Y (rightMutation L X); rw [hR]
        let m := Module.finrank k (extSpace L X)
        have hS := arrowExtensionComplex_shortExact L (copyRep X m)
          (canonicalUniversalCocycleRight hLX.left.isFinDim hXfd)
        exact ExtZero.of_shortExact_right hS (hYX_orth m).2 hExtYL
      · change ExtZero Y (rightMutation L X); rw [hR]
        let m := Module.finrank k (L ⟶ X)
        let coev := canonicalCoeval hLX.left.isFinDim hXfd
        exact (hYX_orth m).2.of_epi_right (cokernel.π coev)
      · change ExtZero Y (rightMutation L X); rw [hR]
        let m := Module.finrank k (L ⟶ X)
        let coev := canonicalCoeval hLX.left.isFinDim hXfd
        have := hepi
        let S := ShortComplex.mk (kernel.ι coev) coev (kernel.condition coev)
        have hS : S.ShortExact :=
          ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel coev))
            inferInstance inferInstance
        rw [extZero_iff_subsingleton]
        refine subsingleton_of_forall_eq 0 fun e ↦ ?_
        have hfe : extSpaceMapRight Y S.f e = 0 :=
          Subsingleton.elim (α := extSpace Y L) (h := (extZero_iff_subsingleton Y L).mp hExtYL) _ _
        obtain ⟨φ, rfl⟩ := (extSpace_covariant_exact_ext_to_ext₁ hS Y e).mp hfe
        rw [(hYX_orth m).1 φ, map_zero]
    rcases leftMutation_cases hXY h1X with
      ⟨_, _, hL⟩ | ⟨_, _, hL⟩ | ⟨_, _, _, hL⟩ | ⟨_, _, _, hepi, hL⟩
    · exact h_of_extYL (by change ExtZero Y (leftMutation X Y); rw [hL]; exact hXY.right.extZero)
    · apply h_of_extYL
      change ExtZero Y (leftMutation X Y); rw [hL]
      let d := Module.finrank k (extSpace X Y)
      have hS := arrowExtensionComplex_shortExact (copyRep X d) Y
        (canonicalUniversalCocycleLeft hXfd hYfd)
      exact ExtZero.of_shortExact_right hS hXY.right.extZero (hYX_orth d).2
    · apply h_of_extYL
      change ExtZero Y (leftMutation X Y); rw [hL]
      exact hXY.right.extZero.of_epi_right (cokernel.π (canonicalEval hXfd hYfd))
    · let d := Module.finrank k (X ⟶ Y)
      let ev := canonicalEval hXfd hYfd
      have hLeq : L = kernel ev := hL
      let ιL : L ⟶ copyRep X d := eqToHom hLeq ≫ kernel.ι ev
      have hιL_mono : Mono ιL := mono_comp (eqToHom hLeq) (kernel.ι ev)
      have hHomLX_ne : ¬ (∀ f : L ⟶ X, f = 0) := by
        intro hall
        have hι0 : ιL = 0 := hom_copyRep_right_eq_zero hall d ιL
        have hL0 : IsZero L := by
          refine (IsZero.iff_id_eq_zero L).mpr ?_
          exact (cancel_mono ιL).mp (by rw [Category.id_comp, zero_comp, hι0])
        exact hLX.left.not_isZero hL0
      let m := Module.finrank k (L ⟶ X)
      let _ : FiniteDimensional k (L ⟶ X) := finiteDimensional_hom hLX.left.isFinDim hXfd
      let bL := Module.finBasis k (L ⟶ X)
      let coev := canonicalCoeval hLX.left.isFinDim hXfd
      have hcoev_π : ∀ r : Fin m, coev ≫ biproduct.π (fun _ : Fin m ↦ X) r = bL r :=
        canonicalCoeval_π hLX.left.isFinDim hXfd
      have hcoev_mono : Mono coev := by
        let ψ : copyRep X m ⟶ copyRep X d :=
          biproduct.lift fun j : Fin d ↦
            ∑ r : Fin m, bL.repr (ιL ≫ biproduct.π (fun _ : Fin d ↦ X) j) r •
              biproduct.π (fun _ : Fin m ↦ X) r
        have hfac : coev ≫ ψ = ιL := by
          apply biproduct.hom_ext; intro j
          rw [Category.assoc, biproduct.lift_π, Preadditive.comp_sum]
          simp only [Linear.comp_smul, hcoev_π]
          exact bL.sum_repr (ιL ≫ biproduct.π (fun _ : Fin d ↦ X) j)
        exact mono_of_mono_fac hfac
      rcases rightMutation_cases hLX h1X with
        ⟨hhom, _, _⟩ | ⟨hhom, _, _⟩ | ⟨_, _, _, hR⟩ | ⟨_, _, hnmono, _, _⟩
      · exact (hHomLX_ne hhom).elim
      · exact (hHomLX_ne hhom).elim
      · change ExtZero Y (rightMutation L X); rw [hR]
        exact (hYX_orth m).2.of_epi_right (cokernel.π coev)
      · exact (hnmono hcoev_mono).elim
  exact iso_of_isExceptional_of_dimVector_eq_of_extZero hXR.right hXY.right hdim_eq hExtYR

/-- **Mutual Inverse Theorem (Left after Right)**: for any exceptional pair `(X, Y)` over a finite
quiver `Q` and an algebraically closed field `k`, `leftMutation Y (rightMutation X Y) ≅ X`. -/
theorem leftMutation_rightMutation_iso [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] [IsAlgClosed k]
    {X Y : QuiverRep.{u, v, w, t} k Q} (hXY : IsExceptionalPair X Y) :
    Nonempty (leftMutation Y (rightMutation X Y) ≅ X) := by
  let _ := Fintype.ofFinite Q
  let _ := fun i j : Q ↦ Fintype.ofFinite (i ⟶ j)
  let R := rightMutation X Y
  let L := leftMutation Y R
  have hYR : IsExceptionalPair Y R := isExceptionalPair_rightMutation hXY
  have hLY : IsExceptionalPair L Y := isExceptionalPair_leftMutation hYR
  let x : Q → ℤ := fun i ↦ (dimVector X i : ℤ)
  let y : Q → ℤ := fun i ↦ (dimVector Y i : ℤ)
  let r : Q → ℤ := fun i ↦ (dimVector R i : ℤ)
  let l : Q → ℤ := fun i ↦ (dimVector L i : ℤ)
  have hyy : eulerForm Q y y = 1 := hXY.right.eulerForm_self_eq_one
  have hyx : eulerForm Q y x = 0 := by
    rw [eulerForm_eq_finrank_hom_sub_finrank_ext hXY.right.isFinDim hXY.left.isFinDim]
    have _ : Subsingleton (Y ⟶ X) := subsingleton_of_forall_eq 0 hXY.hom_eq_zero
    have _ : Subsingleton (extSpace Y X) := (extZero_iff_subsingleton Y X).mp hXY.extZero_right_left
    have h1 : Module.finrank k (Y ⟶ X) = 0 := Module.finrank_zero_of_subsingleton
    have h2 : Module.finrank k (extSpace Y X) = 0 := Module.finrank_zero_of_subsingleton
    rw [h1, h2]; norm_num
  have hdimR : r = x - eulerForm Q x y • y ∨ r = -(x - eulerForm Q x y • y) :=
    dimVector_rightMutation_euler_reflection hXY
  have hdimL : l = r - eulerForm Q y r • y ∨ l = -(r - eulerForm Q y r • y) :=
    dimVector_leftMutation_euler_reflection hYR
  have hl_eq_pm_x : l = x ∨ l = -x := by
    rcases hdimR with hr | hr <;> rcases hdimL with hl | hl
    · left
      have hyr : eulerForm Q y r = -eulerForm Q x y := by
        rw [hr, map_sub, map_smul, hyx, hyy]; ring
      rw [hl, hyr, hr]; ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    · right
      have hyr : eulerForm Q y r = -eulerForm Q x y := by
        rw [hr, map_sub, map_smul, hyx, hyy]; ring
      rw [hl, hyr, hr]; ext i
      simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    · right
      have hyr : eulerForm Q y r = eulerForm Q x y := by
        rw [hr, map_neg, map_sub, map_smul, hyx, hyy]; ring
      rw [hl, hyr, hr]; ext i
      simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    · left
      have hyr : eulerForm Q y r = eulerForm Q x y := by
        rw [hr, map_neg, map_sub, map_smul, hyx, hyy]; ring
      rw [hl, hyr, hr]; ext i
      simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hdim_eq : dimVector X = dimVector L := by
    rcases hl_eq_pm_x with hlx | hlx
    · funext i
      exact (Int.ofNat.inj (congrFun hlx i)).symm
    · exfalso
      have hX0 : dimVector X = 0 := by
        funext i
        have hi := congrFun hlx i
        change (dimVector L i : ℤ) = -(dimVector X i : ℤ) at hi
        simp only [Pi.zero_apply]
        omega
      exact dimVector_ne_zero_of_indecomposable
        (fun i : Q ↦ isFinDim_iff.mp hXY.left.isFinDim ((Paths.of Q).obj i))
        hXY.left.indecomposable hX0
  have h1Y := hXY.right.finrank_hom_self_eq_one
  have hXfd := hXY.left.isFinDim
  have hYfd := hXY.right.isFinDim
  have hExtLX : ExtZero L X := by
    have hYX_orth : ∀ m : ℕ, IsHomExtOrthogonal (copyRep Y m) X := fun m ↦
      ⟨hom_copyRep_left_eq_zero hXY.hom_eq_zero m, hXY.extZero_right_left.copyRep_left m⟩
    have h_of_extRX : ExtZero R X → ExtZero L X := fun hExtRX ↦ by
      rcases leftMutation_cases hYR h1Y with
        ⟨_, _, hL⟩ | ⟨_, _, hL⟩ | ⟨_, _, hmono, hL⟩ | ⟨_, _, _, hepi, hL⟩
      · change ExtZero (leftMutation Y R) X; rw [hL]; exact hExtRX
      · change ExtZero (leftMutation Y R) X; rw [hL]
        let m := Module.finrank k (extSpace Y R)
        have hS := arrowExtensionComplex_shortExact (copyRep Y m) R
          (canonicalUniversalCocycleLeft hYfd hYR.right.isFinDim)
        exact ExtZero.of_shortExact_left hS hExtRX (hYX_orth m).2
      · change ExtZero (leftMutation Y R) X; rw [hL]
        let m := Module.finrank k (Y ⟶ R)
        let ev := canonicalEval hYfd hYR.right.isFinDim
        have := hmono
        let S := ShortComplex.mk ev (cokernel.π ev) (cokernel.condition ev)
        have hS : S.ShortExact :=
          ShortComplex.ShortExact.mk'
            (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel ev))
            inferInstance inferInstance
        rw [extZero_iff_subsingleton]
        refine subsingleton_of_forall_eq 0 fun e ↦ ?_
        have hge : extSpaceMapLeft S.g X e = 0 :=
          Subsingleton.elim (α := extSpace R X) (h := (extZero_iff_subsingleton R X).mp hExtRX) _ _
        obtain ⟨φ, rfl⟩ := (extSpace_contravariant_exact_ext_to_ext₃ hS X e).mp hge
        rw [(hYX_orth m).1 φ, map_zero]
      · change ExtZero (leftMutation Y R) X; rw [hL]
        let m := Module.finrank k (Y ⟶ R)
        let ev := canonicalEval hYfd hYR.right.isFinDim
        exact (hYX_orth m).2.of_mono_left (kernel.ι ev)
    rcases rightMutation_cases hXY h1Y with
      ⟨_, _, hR⟩ | ⟨_, _, hR⟩ | ⟨_, _, hmono, hR⟩ | ⟨_, _, _, _, hR⟩
    · exact h_of_extRX (by change ExtZero (rightMutation X Y) X; rw [hR]; exact hXY.left.extZero)
    · apply h_of_extRX
      change ExtZero (rightMutation X Y) X; rw [hR]
      let d := Module.finrank k (extSpace X Y)
      have hS := arrowExtensionComplex_shortExact X (copyRep Y d)
        (canonicalUniversalCocycleRight hXfd hYfd)
      exact ExtZero.of_shortExact_left hS (hYX_orth d).2 hXY.left.extZero
    · let d := Module.finrank k (X ⟶ Y)
      let coev := canonicalCoeval hXfd hYfd
      have hReq : R = cokernel coev := hR
      let πR : copyRep Y d ⟶ R := cokernel.π coev ≫ eqToHom hReq.symm
      have hπR_epi : Epi πR := epi_comp (cokernel.π coev) (eqToHom hReq.symm)
      have hHomYR_ne : ¬ (∀ f : Y ⟶ R, f = 0) := by
        intro hall
        have hπ0 : πR = 0 := hom_copyRep_left_eq_zero hall d πR
        have hR0 : IsZero R := by
          refine (IsZero.iff_id_eq_zero R).mpr ?_
          exact (cancel_epi πR).mp (by rw [Category.comp_id, comp_zero, hπ0])
        exact hYR.right.not_isZero hR0
      let m := Module.finrank k (Y ⟶ R)
      let _ : FiniteDimensional k (Y ⟶ R) := finiteDimensional_hom hYfd hYR.right.isFinDim
      let bR := Module.finBasis k (Y ⟶ R)
      let ev := canonicalEval hYfd hYR.right.isFinDim
      have hι_ev : ∀ r : Fin m, biproduct.ι (fun _ : Fin m ↦ Y) r ≫ ev = bR r :=
        ι_canonicalEval hYfd hYR.right.isFinDim
      have hev_epi : Epi ev := by
        let ψ : copyRep Y d ⟶ copyRep Y m :=
          biproduct.desc fun j : Fin d ↦
            ∑ r : Fin m, bR.repr (biproduct.ι (fun _ : Fin d ↦ Y) j ≫ πR) r •
              biproduct.ι (fun _ : Fin m ↦ Y) r
        have hfac : ψ ≫ ev = πR := by
          apply biproduct.hom_ext'; intro j
          rw [← Category.assoc, biproduct.ι_desc, Preadditive.sum_comp]
          simp only [Linear.smul_comp, hι_ev]
          exact bR.sum_repr (biproduct.ι (fun _ : Fin d ↦ Y) j ≫ πR)
        exact epi_of_epi_fac hfac
      rcases leftMutation_cases hYR h1Y with
        ⟨hhom, _, _⟩ | ⟨hhom, _, _⟩ | ⟨_, _, hmono', hL⟩ | ⟨_, _, _, _, hL⟩
      · exact (hHomYR_ne hhom).elim
      · exact (hHomYR_ne hhom).elim
      · exfalso
        have : Mono ev := hmono'
        have : IsIso ev := isIso_of_mono_of_epi ev
        have hL0 : IsZero L := by
          change IsZero (leftMutation Y R); rw [hL]
          exact Limits.isZero_cokernel_of_epi ev
        exact hLY.left.not_isZero hL0
      · change ExtZero (leftMutation Y R) X; rw [hL]
        exact (hYX_orth m).2.of_mono_left (kernel.ι ev)
    · apply h_of_extRX
      change ExtZero (rightMutation X Y) X; rw [hR]
      exact hXY.left.extZero.of_mono_left (kernel.ι (canonicalCoeval hXfd hYfd))
  obtain ⟨e⟩ := iso_of_isExceptional_of_dimVector_eq_of_extZero hXY.left hLY.left hdim_eq hExtLX
  exact ⟨e.symm⟩

/-- Left braid mutation `σ_i` on an `r`-term sequence `X : Fin r → QuiverRep k Q` at index `i`
(`i + 1 < r`), replacing `(X i, X (i+1))` by `(leftMutation (X i) (X (i+1)), X i)`. -/
noncomputable def leftMutateSeq [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    {r : ℕ} (X : Fin r → QuiverRep.{u, v, w, t} k Q) (i : ℕ) (hi : i + 1 < r) :
    Fin r → QuiverRep.{u, v, w, t} k Q :=
  fun j ↦
    if j.val = i then leftMutation (X ⟨i, by omega⟩) (X ⟨i + 1, hi⟩)
    else if j.val = i + 1 then X ⟨i, by omega⟩
    else X j

/-- Evaluating `leftMutateSeq` at index `i` yields `leftMutation (X i) (X (i+1))`. -/
@[simp]
theorem leftMutateSeq_at [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    {r : ℕ} (X : Fin r → QuiverRep.{u, v, w, t} k Q) (i : ℕ) (hi : i + 1 < r) :
    leftMutateSeq X i hi ⟨i, by omega⟩ = leftMutation (X ⟨i, by omega⟩) (X ⟨i + 1, hi⟩) := by
  unfold leftMutateSeq; exact ite_eq_left rfl

/-- Evaluating `leftMutateSeq` at index `i + 1` yields `X i`. -/
@[simp]
theorem leftMutateSeq_succ [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    {r : ℕ} (X : Fin r → QuiverRep.{u, v, w, t} k Q) (i : ℕ) (hi : i + 1 < r) :
    leftMutateSeq X i hi ⟨i + 1, hi⟩ = X ⟨i, by omega⟩ := by
  unfold leftMutateSeq
  rw [ite_eq_right (by omega : i + 1 ≠ i), ite_eq_left rfl]

/-- Evaluating `leftMutateSeq` away from `i` and `i + 1` leaves `X j` unchanged. -/
@[simp]
theorem leftMutateSeq_of_ne [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    {r : ℕ} (X : Fin r → QuiverRep.{u, v, w, t} k Q) (i : ℕ) (hi : i + 1 < r)
    {j : Fin r} (hj1 : j.val ≠ i) (hj2 : j.val ≠ i + 1) :
    leftMutateSeq X i hi j = X j := by
  unfold leftMutateSeq
  rw [ite_eq_right hj1, ite_eq_right hj2]

/-- Right braid mutation `σ_i⁻¹` on an `r`-term sequence `X : Fin r → QuiverRep k Q` at index `i`
(`i + 1 < r`), replacing `(X i, X (i+1))` by `(X (i+1), rightMutation (X i) (X (i+1)))`. -/
noncomputable def rightMutateSeq [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    {r : ℕ} (X : Fin r → QuiverRep.{u, v, w, t} k Q) (i : ℕ) (hi : i + 1 < r) :
    Fin r → QuiverRep.{u, v, w, t} k Q :=
  fun j ↦
    if j.val = i then X ⟨i + 1, hi⟩
    else if j.val = i + 1 then rightMutation (X ⟨i, by omega⟩) (X ⟨i + 1, hi⟩)
    else X j

/-- Evaluating `rightMutateSeq` at index `i` yields `X (i + 1)`. -/
@[simp]
theorem rightMutateSeq_at [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    {r : ℕ} (X : Fin r → QuiverRep.{u, v, w, t} k Q) (i : ℕ) (hi : i + 1 < r) :
    rightMutateSeq X i hi ⟨i, by omega⟩ = X ⟨i + 1, hi⟩ := by
  unfold rightMutateSeq; exact ite_eq_left rfl

/-- Evaluating `rightMutateSeq` at index `i + 1` yields `rightMutation (X i) (X (i+1))`. -/
@[simp]
theorem rightMutateSeq_succ [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    {r : ℕ} (X : Fin r → QuiverRep.{u, v, w, t} k Q) (i : ℕ) (hi : i + 1 < r) :
    rightMutateSeq X i hi ⟨i + 1, hi⟩ = rightMutation (X ⟨i, by omega⟩) (X ⟨i + 1, hi⟩) := by
  unfold rightMutateSeq
  rw [ite_eq_right (by omega : i + 1 ≠ i), ite_eq_left rfl]

/-- Evaluating `rightMutateSeq` away from `i` and `i + 1` leaves `X j` unchanged. -/
@[simp]
theorem rightMutateSeq_of_ne [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    {r : ℕ} (X : Fin r → QuiverRep.{u, v, w, t} k Q) (i : ℕ) (hi : i + 1 < r)
    {j : Fin r} (hj1 : j.val ≠ i) (hj2 : j.val ≠ i + 1) :
    rightMutateSeq X i hi j = X j := by
  unfold rightMutateSeq
  rw [ite_eq_right hj1, ite_eq_right hj2]

/-- **Braid action on exceptional sequences (left mutation)**: mutating adjacent entries
`(X i, X (i+1))` of an exceptional sequence produces an exceptional sequence. -/
theorem IsExceptionalSeq.leftMutateSeq [Finite Q] [∀ a b : Q, Finite (a ⟶ b)] [IsAlgClosed k]
    {r : ℕ} {X : Fin r → QuiverRep.{u, v, w, t} k Q} (hX : IsExceptionalSeq X)
    (i : ℕ) (hi : i + 1 < r) :
    IsExceptionalSeq (QuiverRep.leftMutateSeq X i hi) := by
  have hpair : IsExceptionalPair (X ⟨i, by omega⟩) (X ⟨i + 1, hi⟩) :=
    hX.pair (show (⟨i, by omega⟩ : Fin r) < ⟨i + 1, hi⟩ by change i < i + 1; omega)
  have hmut : IsExceptionalPair (leftMutation (X ⟨i, by omega⟩) (X ⟨i + 1, hi⟩))
      (X ⟨i, by omega⟩) := isExceptionalPair_leftMutation hpair
  rw [isExceptionalSeq_iff]
  refine ⟨fun j ↦ ?_, fun a b hba ↦ ?_⟩
  · unfold QuiverRep.leftMutateSeq
    split_ifs
    · exact hmut.left
    · exact hmut.right
    · exact hX.isExceptional j
  · change b.val < a.val at hba
    unfold QuiverRep.leftMutateSeq
    by_cases ha1 : a.val = i
    · rw [ite_eq_left ha1]
      have hb1 : b.val ≠ i := by omega
      have hb2 : b.val ≠ i + 1 := by omega
      rw [ite_eq_right hb1, ite_eq_right hb2]
      have hb_lt_i : b < ⟨i, by omega⟩ := by change b.val < i; omega
      have hb_lt_i1 : b < ⟨i + 1, hi⟩ := by change b.val < i + 1; omega
      have horth := (isHomExtOrthogonal_leftMutation_left_iff hpair (X b)).mp
        ⟨⟨hX.hom_eq_zero hb_lt_i, hX.extZero hb_lt_i⟩,
          ⟨hX.hom_eq_zero hb_lt_i1, hX.extZero hb_lt_i1⟩⟩
      exact horth.1
    · rw [ite_eq_right ha1]
      by_cases ha2 : a.val = i + 1
      · rw [ite_eq_left ha2]
        by_cases hb1 : b.val = i
        · rw [ite_eq_left hb1]
          exact ⟨hmut.hom_eq_zero, hmut.extZero_right_left⟩
        · have hb2 : b.val ≠ i + 1 := by omega
          rw [ite_eq_right hb1, ite_eq_right hb2]
          exact ⟨hX.hom_eq_zero (by change b.val < i; omega),
            hX.extZero (by change b.val < i; omega)⟩
      · rw [ite_eq_right ha2]
        by_cases hb1 : b.val = i
        · rw [ite_eq_left hb1]
          have hi_lt_a : ⟨i, by omega⟩ < a := by change i < a.val; omega
          have hi1_lt_a : ⟨i + 1, hi⟩ < a := by change i + 1 < a.val; omega
          have horth := (isHomExtOrthogonal_leftMutation_right_iff hpair (X a)).mp
            ⟨⟨hX.hom_eq_zero hi_lt_a, hX.extZero hi_lt_a⟩,
              ⟨hX.hom_eq_zero hi1_lt_a, hX.extZero hi1_lt_a⟩⟩
          exact horth.1
        · rw [ite_eq_right hb1]
          by_cases hb2 : b.val = i + 1
          · rw [ite_eq_left hb2]
            exact ⟨hX.hom_eq_zero (by change i < a.val; omega),
              hX.extZero (by change i < a.val; omega)⟩
          · rw [ite_eq_right hb2]
            exact ⟨hX.hom_eq_zero hba, hX.extZero hba⟩

/-- **Braid action on exceptional sequences (right mutation)**: mutating adjacent entries
`(X i, X (i+1))` of an exceptional sequence produces an exceptional sequence. -/
theorem IsExceptionalSeq.rightMutateSeq [Finite Q] [∀ a b : Q, Finite (a ⟶ b)] [IsAlgClosed k]
    {r : ℕ} {X : Fin r → QuiverRep.{u, v, w, t} k Q} (hX : IsExceptionalSeq X)
    (i : ℕ) (hi : i + 1 < r) :
    IsExceptionalSeq (QuiverRep.rightMutateSeq X i hi) := by
  have hpair : IsExceptionalPair (X ⟨i, by omega⟩) (X ⟨i + 1, hi⟩) :=
    hX.pair (show (⟨i, by omega⟩ : Fin r) < ⟨i + 1, hi⟩ by change i < i + 1; omega)
  have hmut : IsExceptionalPair (X ⟨i + 1, hi⟩)
      (rightMutation (X ⟨i, by omega⟩) (X ⟨i + 1, hi⟩)) := isExceptionalPair_rightMutation hpair
  rw [isExceptionalSeq_iff]
  refine ⟨fun j ↦ ?_, fun a b hba ↦ ?_⟩
  · unfold QuiverRep.rightMutateSeq
    split_ifs
    · exact hmut.left
    · exact hmut.right
    · exact hX.isExceptional j
  · change b.val < a.val at hba
    unfold QuiverRep.rightMutateSeq
    by_cases ha1 : a.val = i
    · rw [ite_eq_left ha1]
      have hb1 : b.val ≠ i := by omega
      have hb2 : b.val ≠ i + 1 := by omega
      rw [ite_eq_right hb1, ite_eq_right hb2]
      exact ⟨hX.hom_eq_zero (by change b.val < i + 1; omega),
        hX.extZero (by change b.val < i + 1; omega)⟩
    · rw [ite_eq_right ha1]
      by_cases ha2 : a.val = i + 1
      · rw [ite_eq_left ha2]
        by_cases hb1 : b.val = i
        · rw [ite_eq_left hb1]
          exact ⟨hmut.hom_eq_zero, hmut.extZero_right_left⟩
        · have hb2 : b.val ≠ i + 1 := by omega
          rw [ite_eq_right hb1, ite_eq_right hb2]
          have hb_lt_i : b < ⟨i, by omega⟩ := by change b.val < i; omega
          have hb_lt_i1 : b < ⟨i + 1, hi⟩ := by change b.val < i + 1; omega
          have horth := (isHomExtOrthogonal_rightMutation_left_iff hpair (X b)).mp
            ⟨⟨hX.hom_eq_zero hb_lt_i, hX.extZero hb_lt_i⟩,
              ⟨hX.hom_eq_zero hb_lt_i1, hX.extZero hb_lt_i1⟩⟩
          exact horth.2
      · rw [ite_eq_right ha2]
        by_cases hb1 : b.val = i
        · rw [ite_eq_left hb1]
          exact ⟨hX.hom_eq_zero (by change i + 1 < a.val; omega),
            hX.extZero (by change i + 1 < a.val; omega)⟩
        · rw [ite_eq_right hb1]
          by_cases hb2 : b.val = i + 1
          · rw [ite_eq_left hb2]
            have hi_lt_a : ⟨i, by omega⟩ < a := by change i < a.val; omega
            have hi1_lt_a : ⟨i + 1, hi⟩ < a := by change i + 1 < a.val; omega
            have horth := (isHomExtOrthogonal_rightMutation_right_iff hpair (X a)).mp
              ⟨⟨hX.hom_eq_zero hi_lt_a, hX.extZero hi_lt_a⟩,
                ⟨hX.hom_eq_zero hi1_lt_a, hX.extZero hi1_lt_a⟩⟩
            exact horth.2
          · rw [ite_eq_right hb2]
            exact ⟨hX.hom_eq_zero hba, hX.extZero hba⟩

end BraidAndUniqueness

end TauCeti.QuiverRep
