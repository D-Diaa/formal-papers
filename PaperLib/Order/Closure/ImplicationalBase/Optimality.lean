module

public import PaperLib.Order.Closure.ImplicationalBase.ClosureSystem
public import PaperLib.Order.Closure.ImplicationalBase.Defs

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

/-!
# Saturation via Bases, Canonical Base Minimality, and Optimality Decomposition

This module establishes the structural characterization and optimality theory of implicational bases
of finite closure systems over `Set α`, following Maier (1980, 1983), Mannila–Räihä (1983),
Ausiello–D'Atri–Saccà (1986), Guigues–Duquenne (1986), Wild (1994, 2017), Ganter–Wille (1999), and
Bichoupan (2022).

Connecting the closure-system and saturation operators of
`PaperLib.Order.Closure.ImplicationalBase.ClosureSystem` with the forward-chaining and size-measure
API of `PaperLib.Order.Closure.ImplicationalBase.Defs`, we prove four main pillars:

1. **Wild's saturation-via-base formula**: for any implicational base `Γ` of a finite closure system
   `C` and any subset `Y : Set α`, the saturation `PaperLib.Set.saturation C Y` equals forward
   chaining from `Y` under the restricted implication family excluding the premise-closure class of
   `Set.convexityHull C Y`.
2. **Quasi-closed characterization and slice independence**: a valid subbase `Γ` of a finite closure
   system `C` is an implicational base if and only if every quasi-closed set `Q` admits a rule in
   `Γ` contained in `Q` with premise hull `Set.convexityHull C Q` and conclusion meeting
   `Set.convexityHull C Q \ Q`; equivalently, every class `PaperLib.Set.implicationClass C Γ K` for
   `K ∈ C` independently satisfies `PaperLib.Set.CoversQuasiClosedOf C K`.
3. **Duquenne–Guigues canonical base and left-optimum premises**: the canonical base
   `PaperLib.Set.canonicalBase C` of pseudo-closed implications `P → Set.convexityHull C P \ P` is a
   cardinality-minimum implicational base of `C`, and every left-optimum base `Γ` contains for each
   pseudo-closed set `P` a rule whose premise attains minimum cardinality among spanning subsets of
   `Set.convexityHull C P` inside `P`.
4. **Optimality decomposition and empty-premise boundary witnesses**: on `[Finite α]`, total-size
   optimality decouples unconditionally as
   `PaperLib.Set.IsOptimumBase C Γ ↔ PaperLib.Set.IsLeftOptimumBase C Γ ∧`
   `PaperLib.Set.IsRightOptimumBase C Γ`, decouples across premise-closure equivalence classes via
   `PaperLib.Set.IsOptimumEquivClass`, and implies `PaperLib.Set.IsMinimumBase C Γ` under the sharp
   guards `∅ ∈ C` and `⟨∅, ∅⟩ ∉ Γ`, accompanied by two-element `Fin 2` counterexamples certifying
   the necessity of both guards.

## Main declarations

- `PaperLib.Set.saturation_eq_forwardChain_diff`,
  `PaperLib.Set.saturation_eq_forwardChain_diff_implicationClass`: Wild's formula computing
  `PaperLib.Set.saturation C Y` by forward chaining on `Γ` minus the premise-closure class of
  `Set.convexityHull C Y`.
- `PaperLib.Set.isImplicationalBase_iff_forall_isQuasiClosed`,
  `PaperLib.Set.IsImplicationalBase.exists_mem_of_isQuasiClosed`,
  `PaperLib.Set.CoversQuasiClosedOf`,
  `PaperLib.Set.isImplicationalBase_iff_forall_coversQuasiClosedOf`,
  `PaperLib.Set.IsImplicationalBase.sdiff_implicationClass_union`: quasi-closed characterization of
  valid implicational bases and independent splicing of premise-closure classes.
- `PaperLib.Set.canonicalBase`, `PaperLib.Set.isImplicationalBase_canonicalBase`,
  `PaperLib.Set.ncard_canonicalBase`,
  `PaperLib.Set.IsImplicationalBase.exists_premise_subset_of_isPseudoClosed`,
  `PaperLib.Set.IsImplicationalBase.ncard_isPseudoClosed_le`,
  `PaperLib.Set.isMinimumBase_canonicalBase`,
  `PaperLib.Set.IsLeftOptimumBase.exists_min_premise_of_isPseudoClosed`: canonical Duquenne–Guigues
  base minimality and left-optimum premise minimality.
- `PaperLib.Set.exists_isLeftOptimumBase`, `PaperLib.Set.exists_isRightOptimumBase`,
  `PaperLib.Set.exists_isOptimumBase`,
  `PaperLib.Set.isOptimumBase_iff_isLeftOptimumBase_and_isRightOptimumBase`,
  `PaperLib.Set.IsLeftOptimumBase.isMinimumBase_of_empty_mem`,
  `PaperLib.Set.IsOptimumBase.isMinimumBase_of_empty_mem`,
  `PaperLib.Set.IsOptimumBase.isOptimumEquivClass`,
  `PaperLib.Set.isOptimumBase_iff_forall_isOptimumEquivClass`,
  `PaperLib.Set.isOptimumBase_iff_forall_implicationClass_le`: left–right and equivalence-class
  optimality decompositions and empty-set guarded cardinality minimality.
- `PaperLib.Set.exists_isOptimumBase_not_isMinimumBase_of_empty_notMem_fin2`,
  `PaperLib.Set.exists_convexGeometry_emptyImp_isOptimumBase_not_isMinimumBase_fin2`: `Fin 2`
  counterexamples establishing sharpness of `∅ ∈ C` and `⟨∅, ∅⟩ ∉ Γ`.
-/

public section

open Set

namespace PaperLib.Set

/-! ### 1. Wild's Saturation-via-Base Formula -/

section WildSaturation

variable {α : Type*}

private lemma iterate_forwardChainStep_subset_diff_implicationClass [Finite α]
    {C : Set (Set α)} {Γ : Set (Implication α)} (hC : IsClosureSystem C)
    (hΓ : IsImplicationalBase C Γ) {Z K : Set α} (hZ : convexityHull C Z ⊂ K) (k : ℕ) :
    (forwardChainStep Γ)^[k] Z ⊆
      (forwardChainStep (Γ \ implicationClass C Γ K))^[k] Z := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    intro x hx
    rcases mem_forwardChainStep_iff.mp hx with hxPrev | ⟨r, hr, hprem, hxc⟩
    · exact subset_forwardChainStep _ _ (ih hxPrev)
    · have hIterSub : (forwardChainStep Γ)^[k] Z ⊆ convexityHull C Z := by
        rw [hΓ.convexityHull_eq_forwardChain Z]
        intro y hy
        exact mem_forwardChain_iff.mpr ⟨k, hy⟩
      have hHullSub : convexityHull C r.premise ⊆ convexityHull C Z :=
        (convexityHull_mono (hprem.trans hIterSub)).trans_eq (hC.convexityHull_idem Z)
      have hrDiff : r ∈ Γ \ implicationClass C Γ K := by
        refine ⟨hr, fun hmem ↦ ?_⟩
        exact (hHullSub.trans_ssubset hZ).ne (mem_implicationClass_iff.mp hmem).2
      exact conclusion_subset_forwardChainStep hrDiff (hprem.trans ih) hxc

/-- **Wild's saturation formula** (premise-closure class form; Wild, 1994): on a finite ground type
`α`, for any closure system `C`, any implicational base `Γ` of `C`, and any subset `Y : Set α`, the
saturation `PaperLib.Set.saturation C Y` equals forward chaining from `Y` under
`Γ \ PaperLib.Set.implicationClass C Γ (Set.convexityHull C Y)`. -/
theorem saturation_eq_forwardChain_diff_implicationClass [Finite α] {C : Set (Set α)}
    {Γ : Set (Implication α)} (hC : IsClosureSystem C) (hΓ : IsImplicationalBase C Γ)
    (Y : Set α) :
    saturation C Y = forwardChain (Γ \ implicationClass C Γ (convexityHull C Y)) Y := by
  let ΓY : Set (Implication α) := Γ \ implicationClass C Γ (convexityHull C Y)
  apply subset_antisymm
  · let W : Set α := forwardChain ΓY Y
    have hYW : Y ⊆ W := subset_forwardChain ΓY Y
    have hWsub : W ⊆ convexityHull C Y :=
      (ValidSubbase.anti sdiff_subset hΓ.validSubbase).forwardChain_subset_convexityHull Y
    have hHullW : convexityHull C W = convexityHull C Y :=
      subset_antisymm ((convexityHull_mono hWsub).trans_eq (hC.convexityHull_idem Y))
        (convexityHull_mono hYW)
    have hStepW : saturationStep C W = W := by
      refine subset_antisymm (fun x hx ↦ ?_) (subset_saturationStep C W)
      rcases mem_saturationStep_iff.mp hx with hxW | ⟨Z, hZW, hZss, hxZ⟩
      · exact hxW
      · rw [hHullW] at hZss
        have hZeq : convexityHull C Z = forwardChain Γ Z := hΓ.convexityHull_eq_forwardChain Z
        obtain ⟨k, hk⟩ := mem_forwardChain_iff.mp (hZeq ▸ hxZ)
        have hkY : x ∈ forwardChain ΓY Z :=
          mem_forwardChain_iff.mpr
            ⟨k, iterate_forwardChainStep_subset_diff_implicationClass hC hΓ hZss k hk⟩
        have hZW_fc : forwardChain ΓY Z ⊆ W :=
          (forwardChain_mono hZW).trans_eq (forwardChain_idem ΓY Y)
        exact hZW_fc hkY
    have hSatW : saturation C W = W :=
      saturation_eq_self_iff.mpr (saturationStep_eq_self_iff.mp hStepW)
    exact (saturation_mono hYW).trans_eq hSatW
  · refine forwardChain_subset_of_satisfiesBase (subset_saturation C Y) (satisfiesBase_iff.mpr ?_)
    intro r hr
    rw [Implication.satisfiedBy_iff]
    intro hprem
    have hrΓ : r ∈ Γ := hr.1
    have hHullNe : convexityHull C r.premise ≠ convexityHull C Y := fun hEq ↦
      hr.2 (mem_implicationClass_iff.mpr ⟨hrΓ, hEq⟩)
    have hSatHull : convexityHull C (saturation C Y) = convexityHull C Y :=
      convexityHull_saturation hC Y
    have hHullSub : convexityHull C r.premise ⊆ convexityHull C (saturation C Y) :=
      convexityHull_mono hprem
    have hHullSsub : convexityHull C r.premise ⊂ convexityHull C (saturation C Y) :=
      ssubset_iff_subset_ne.mpr ⟨hHullSub, hSatHull.symm ▸ hHullNe⟩
    have hStepSat : saturationStep C (saturation C Y) = saturation C Y :=
      saturationStep_eq_self_iff.mpr (saturation_eq_self_iff.mp (saturation_idem C Y))
    have hConcSub : r.conclusion ⊆ convexityHull C r.premise :=
      Implication.validIn_iff_subset_convexityHull.mp (hΓ.validSubbase hrΓ)
    intro x hxc
    rw [← hStepSat, mem_saturationStep_iff]
    exact Or.inr ⟨r.premise, hprem, hHullSsub, hConcSub hxc⟩

/-- **Wild's saturation formula** (explicit set-difference form; Wild, 1994): on a finite ground
type `α`, for any closure system `C`, any implicational base `Γ` of `C`, and any subset `Y : Set α`,
`PaperLib.Set.saturation C Y` equals forward chaining from `Y` under the rules `r ∈ Γ` with
`Set.convexityHull C r.premise ≠ Set.convexityHull C Y`. -/
theorem saturation_eq_forwardChain_diff [Finite α] {C : Set (Set α)} {Γ : Set (Implication α)}
    (hC : IsClosureSystem C) (hΓ : IsImplicationalBase C Γ) (Y : Set α) :
    saturation C Y =
      forwardChain (Γ \ {r ∈ Γ | convexityHull C r.premise = convexityHull C Y}) Y := by
  rw [← implicationClass_def]
  exact saturation_eq_forwardChain_diff_implicationClass hC hΓ Y

end WildSaturation

/-! ### 2. Quasi-Closed Characterization and Equivalence-Class Slice Coverage -/

section QuasiClosedCharacterization

variable {α : Type*}

/-- **Quasi-closed characterization of valid implicational bases**: on a finite ground type `α`, a
valid subbase `Γ` of a closure system `C` is an implicational base of `C` if and only if for every
quasi-closed set `Q` of `C`, there exists an implication `r ∈ Γ` with `r.premise ⊆ Q`,
`Set.convexityHull C r.premise = Set.convexityHull C Q`, and
`(r.conclusion ∩ (Set.convexityHull C Q \ Q)).Nonempty`. -/
theorem isImplicationalBase_iff_forall_isQuasiClosed [Finite α] {C : Set (Set α)}
    {Γ : Set (Implication α)} (hC : IsClosureSystem C) (hV : ValidSubbase C Γ) :
    IsImplicationalBase C Γ ↔
      ∀ ⦃Q : Set α⦄, IsQuasiClosed C Q →
        ∃ r ∈ Γ, r.premise ⊆ Q ∧ convexityHull C r.premise = convexityHull C Q ∧
          (r.conclusion ∩ (convexityHull C Q \ Q)).Nonempty := by
  refine ⟨fun hΓ Q hQ ↦ ?_, fun hQC ↦ ?_⟩
  · have hNotSat : ¬ SatisfiesBase Γ Q := fun hSat ↦
      hQ.notMem (hΓ.mem_iff_satisfiesBase.mpr hSat)
    rw [satisfiesBase_iff] at hNotSat
    push Not at hNotSat
    obtain ⟨r, hr, hNotR⟩ := hNotSat
    rw [Implication.satisfiedBy_iff] at hNotR
    push Not at hNotR
    obtain ⟨hprem, hNotConc⟩ := hNotR
    obtain ⟨x, hxc, hxQ⟩ := not_subset.mp hNotConc
    have hConcHull : r.conclusion ⊆ convexityHull C r.premise :=
      Implication.validIn_iff_subset_convexityHull.mp (hV hr)
    have hHullSub : convexityHull C r.premise ⊆ convexityHull C Q := convexityHull_mono hprem
    have hHullEq : convexityHull C r.premise = convexityHull C Q := by
      apply eq_of_subset_of_not_ssubset hHullSub
      intro hss
      exact hxQ ((isQuasiClosed_iff.mp hQ).2 hprem hss (hConcHull hxc))
    exact ⟨r, hr, hprem, hHullEq, ⟨x, hxc, hHullSub (hConcHull hxc), hxQ⟩⟩
  · rw [isImplicationalBase_iff]
    refine subset_antisymm ?_ (validSubbase_iff_subset_baseClosedSets.mp hV)
    by_contra hNotSub
    let D : Set (Set α) := baseClosedSets Γ \ C
    obtain ⟨S₀, hS₀Γ, hS₀C⟩ := not_subset.mp hNotSub
    have hHne : (convexityHull C '' D).Nonempty := ⟨convexityHull C S₀, ⟨S₀, ⟨hS₀Γ, hS₀C⟩, rfl⟩⟩
    obtain ⟨K, ⟨S, ⟨hSΓ, hSC⟩, hSK⟩, hKmin⟩ := (convexityHull C '' D).toFinite.exists_minimal hHne
    have hSatS : SatisfiesBase Γ S := mem_baseClosedSets_iff.mp hSΓ
    have hSQC : IsQuasiClosed C S := by
      rw [isQuasiClosed_iff]
      refine ⟨hSC, fun A hAS hAss ↦ ?_⟩
      let U : Set α := forwardChain Γ A
      have hUΓ : U ∈ baseClosedSets Γ :=
        mem_baseClosedSets_iff.mpr (satisfiesBase_forwardChain Γ A)
      have hUS : U ⊆ S := forwardChain_subset_of_satisfiesBase hAS hSatS
      have hAU : A ⊆ U := subset_forwardChain Γ A
      have hUHullSub : U ⊆ convexityHull C A := hV.forwardChain_subset_convexityHull A
      have hUHull : convexityHull C U = convexityHull C A :=
        subset_antisymm ((convexityHull_mono hUHullSub).trans_eq (hC.convexityHull_idem A))
          (convexityHull_mono hAU)
      have hUKss : convexityHull C U ⊂ K := hSK ▸ (hUHull.trans_ssubset hAss)
      have hUC : U ∈ C := by
        by_contra hUnC
        have hKin : K ⊆ convexityHull C U :=
          hKmin ⟨U, ⟨hUΓ, hUnC⟩, rfl⟩ hUKss.subset
        exact hUKss.not_subset hKin
      exact (convexityHull_min hAU hUC).trans hUS
    obtain ⟨r, hr, hprem, -, ⟨x, hxc, -, hxS⟩⟩ := hQC hSQC
    exact hxS (hSatS hr hprem hxc)

/-- Every implicational base `Γ` of a closure system `C` on `[Finite α]` furnishes for each
quasi-closed set `Q` an implication `r ∈ Γ` with `r.premise ⊆ Q`,
`Set.convexityHull C r.premise = Set.convexityHull C Q`, and conclusion meeting
`Set.convexityHull C Q \ Q`. -/
theorem IsImplicationalBase.exists_mem_of_isQuasiClosed [Finite α] {C : Set (Set α)}
    {Γ : Set (Implication α)} (hC : IsClosureSystem C) (hΓ : IsImplicationalBase C Γ)
    {Q : Set α} (hQ : IsQuasiClosed C Q) :
    ∃ r ∈ Γ, r.premise ⊆ Q ∧ convexityHull C r.premise = convexityHull C Q ∧
      (r.conclusion ∩ (convexityHull C Q \ Q)).Nonempty :=
  (isImplicationalBase_iff_forall_isQuasiClosed hC hΓ.validSubbase).mp hΓ hQ

/-- A set of implications `E` *covers the quasi-closed sets of hull `K`* relative to `C` if `E` is a
valid subbase of `C`, every rule in `E` has premise closure `K`, and every quasi-closed set `Q` of
`C` with `Set.convexityHull C Q = K` admits a rule `r ∈ E` with `r.premise ⊆ Q` whose conclusion
meets `K \ Q`. -/
@[expose]
def CoversQuasiClosedOf (C : Set (Set α)) (K : Set α) (E : Set (Implication α)) : Prop :=
  ValidSubbase C E ∧ (∀ r ∈ E, convexityHull C r.premise = K) ∧
    ∀ ⦃Q : Set α⦄, IsQuasiClosed C Q → convexityHull C Q = K →
      ∃ r ∈ E, r.premise ⊆ Q ∧ (r.conclusion ∩ (K \ Q)).Nonempty

/-- Definitional equality for `PaperLib.Set.CoversQuasiClosedOf`. -/
theorem coversQuasiClosedOf_def (C : Set (Set α)) (K : Set α) (E : Set (Implication α)) :
    CoversQuasiClosedOf C K E =
      (ValidSubbase C E ∧ (∀ r ∈ E, convexityHull C r.premise = K) ∧
        ∀ ⦃Q : Set α⦄, IsQuasiClosed C Q → convexityHull C Q = K →
          ∃ r ∈ E, r.premise ⊆ Q ∧ (r.conclusion ∩ (K \ Q)).Nonempty) :=
  rfl

/-- Logical characterization of `PaperLib.Set.CoversQuasiClosedOf`. -/
@[grind =]
theorem coversQuasiClosedOf_iff {C : Set (Set α)} {K : Set α} {E : Set (Implication α)} :
    CoversQuasiClosedOf C K E ↔
      ValidSubbase C E ∧ (∀ r ∈ E, convexityHull C r.premise = K) ∧
        ∀ ⦃Q : Set α⦄, IsQuasiClosed C Q → convexityHull C Q = K →
          ∃ r ∈ E, r.premise ⊆ Q ∧ (r.conclusion ∩ (K \ Q)).Nonempty :=
  Iff.rfl

/-- **Local slice characterization of valid implicational bases**: on a finite ground type `α`, a
valid subbase `Γ` of a closure system `C` is an implicational base of `C` if and only if for every
closed set `K ∈ C`, the premise-closure class `PaperLib.Set.implicationClass C Γ K` satisfies
`PaperLib.Set.CoversQuasiClosedOf C K`. -/
theorem isImplicationalBase_iff_forall_coversQuasiClosedOf [Finite α] {C : Set (Set α)}
    {Γ : Set (Implication α)} (hC : IsClosureSystem C) (hV : ValidSubbase C Γ) :
    IsImplicationalBase C Γ ↔
      ∀ ⦃K : Set α⦄, K ∈ C → CoversQuasiClosedOf C K (implicationClass C Γ K) := by
  rw [isImplicationalBase_iff_forall_isQuasiClosed hC hV]
  refine ⟨fun hQC K _ ↦ ?_, fun hCov Q hQ ↦ ?_⟩
  · rw [coversQuasiClosedOf_iff]
    refine ⟨ValidSubbase.anti (implicationClass_subset C Γ K) hV,
      fun r hr ↦ (mem_implicationClass_iff.mp hr).2, fun Q hQ hQK ↦ ?_⟩
    obtain ⟨r, hr, hprem, hHull, hne⟩ := hQC hQ
    rw [hQK] at hHull hne
    exact ⟨r, mem_implicationClass_iff.mpr ⟨hr, hHull⟩, hprem, hne⟩
  · have hKC : convexityHull C Q ∈ C := hC.convexityHull_mem Q
    obtain ⟨r, hr, hprem, hne⟩ := (coversQuasiClosedOf_iff.mp (hCov hKC)).2.2 hQ rfl
    obtain ⟨hrΓ, hHull⟩ := mem_implicationClass_iff.mp hr
    exact ⟨r, hrΓ, hprem, hHull, hne⟩

end QuasiClosedCharacterization

/-! ### 3. Canonical Duquenne–Guigues Base and Left-Optimum Premises -/

section DuquenneGuigues

variable {α : Type*}

/-- The *canonical* (or *Duquenne–Guigues*) implicational base of `C`, consisting of the
implications `P → Set.convexityHull C P \ P` as `P` ranges over all pseudo-closed sets of `C`. -/
@[expose]
def canonicalBase (C : Set (Set α)) : Set (Implication α) :=
  {r : Implication α | ∃ P : Set α, IsPseudoClosed C P ∧ r = ⟨P, convexityHull C P \ P⟩}

/-- Definitional equality for `PaperLib.Set.canonicalBase`. -/
theorem canonicalBase_def (C : Set (Set α)) :
    canonicalBase C =
      {r : Implication α | ∃ P : Set α, IsPseudoClosed C P ∧ r = ⟨P, convexityHull C P \ P⟩} :=
  rfl

@[grind =]
theorem mem_canonicalBase_iff {C : Set (Set α)} {r : Implication α} :
    r ∈ canonicalBase C ↔
      ∃ P : Set α, IsPseudoClosed C P ∧ r = ⟨P, convexityHull C P \ P⟩ :=
  Iff.rfl

/-- Unconditionally, `PaperLib.Set.canonicalBase C` is a valid subbase of `C`. -/
theorem validSubbase_canonicalBase (C : Set (Set α)) : ValidSubbase C (canonicalBase C) := by
  rw [validSubbase_iff]
  rintro r ⟨P, -, rfl⟩
  exact Implication.validIn_iff_subset_convexityHull.mpr sdiff_subset

private lemma convexityHull_sdiff_nonempty_of_isQuasiClosed {C : Set (Set α)}
    (hC : IsClosureSystem C) {Q : Set α} (hQ : IsQuasiClosed C Q) :
    (convexityHull C Q \ Q).Nonempty := by
  rw [nonempty_iff_ne_empty]
  intro hemp
  have hEq : convexityHull C Q = Q :=
    subset_antisymm (sdiff_eq_empty.mp hemp) (subset_convexityHull C Q)
  exact hQ.notMem (hC.convexityHull_eq_self_iff.mp hEq)

/-- On a finite ground type `α`, `PaperLib.Set.canonicalBase C` is an implicational base of every
closure system `C`. -/
theorem isImplicationalBase_canonicalBase [Finite α] {C : Set (Set α)}
    (hC : IsClosureSystem C) : IsImplicationalBase C (canonicalBase C) := by
  rw [isImplicationalBase_iff_forall_isQuasiClosed hC (validSubbase_canonicalBase C)]
  intro Q hQ
  obtain ⟨P, hP, hPQ, hHull⟩ := exists_isPseudoClosed_subset_of_isQuasiClosed hQ
  obtain ⟨x, hxHull, hxQ⟩ := convexityHull_sdiff_nonempty_of_isQuasiClosed hC hQ
  refine ⟨⟨P, convexityHull C P \ P⟩, mem_canonicalBase_iff.mpr ⟨P, hP, rfl⟩, hPQ, hHull, ?_⟩
  exact ⟨x, ⟨hHull.symm ▸ hxHull, fun hxP ↦ hxQ (hPQ hxP)⟩, hxHull, hxQ⟩

/-- The cardinality of `PaperLib.Set.canonicalBase C` equals the cardinality of the family of
pseudo-closed sets of `C`. -/
theorem ncard_canonicalBase {C : Set (Set α)} :
    (canonicalBase C).ncard = {P : Set α | IsPseudoClosed C P}.ncard := by
  let f : Set α → Implication α := fun P ↦ ⟨P, convexityHull C P \ P⟩
  have hEq : canonicalBase C = f '' {P : Set α | IsPseudoClosed C P} := by
    ext r
    simp only [mem_canonicalBase_iff, mem_image, mem_ofPred_eq, f]
    exact exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm
  have hinj : Function.Injective f := fun _ _ h ↦ congrArg Implication.premise h
  rw [hEq, ncard_image_of_injective _ hinj]

/-- Every implicational base `Γ` of a closure system `C` on `[Finite α]` contains, for each
pseudo-closed set `P` of `C`, an implication `r ∈ Γ` with `r.premise ⊆ P` and
`Set.convexityHull C r.premise = Set.convexityHull C P`. -/
theorem IsImplicationalBase.exists_premise_subset_of_isPseudoClosed [Finite α]
    {C : Set (Set α)} {Γ : Set (Implication α)} (hC : IsClosureSystem C)
    (hΓ : IsImplicationalBase C Γ) {P : Set α} (hP : IsPseudoClosed C P) :
    ∃ r ∈ Γ, r.premise ⊆ P ∧ convexityHull C r.premise = convexityHull C P := by
  obtain ⟨r, hr, hprem, hHull, -⟩ := hΓ.exists_mem_of_isQuasiClosed hC hP.isQuasiClosed
  exact ⟨r, hr, hprem, hHull⟩

private noncomputable def chooseBaseRule [Finite α] (C : Set (Set α)) (Γ : Set (Implication α))
    (hC : IsClosureSystem C) (hΓ : IsImplicationalBase C Γ) (P : Set α) : Implication α :=
  by
    classical
    exact if hP : IsPseudoClosed C P then
      (hΓ.exists_premise_subset_of_isPseudoClosed hC hP).choose
    else ⟨∅, ∅⟩

private lemma chooseBaseRule_spec [Finite α] {C : Set (Set α)} {Γ : Set (Implication α)}
    (hC : IsClosureSystem C) (hΓ : IsImplicationalBase C Γ) {P : Set α}
    (hP : IsPseudoClosed C P) :
    chooseBaseRule C Γ hC hΓ P ∈ Γ ∧
      (chooseBaseRule C Γ hC hΓ P).premise ⊆ P ∧
      convexityHull C (chooseBaseRule C Γ hC hΓ P).premise = convexityHull C P := by
  classical
  simp only [chooseBaseRule, hP, ↓reduceDIte]
  exact (hΓ.exists_premise_subset_of_isPseudoClosed hC hP).choose_spec

private lemma injOn_chooseBaseRule [Finite α] {C : Set (Set α)} {Γ : Set (Implication α)}
    (hC : IsClosureSystem C) (hΓ : IsImplicationalBase C Γ) :
    {P : Set α | IsPseudoClosed C P}.InjOn (chooseBaseRule C Γ hC hΓ) := by
  intro P₁ hP₁ P₂ hP₂ hEq
  obtain ⟨-, hsub₁, hHull₁⟩ := chooseBaseRule_spec hC hΓ hP₁
  obtain ⟨-, hsub₂, hHull₂⟩ := chooseBaseRule_spec hC hΓ hP₂
  have hpEq : (chooseBaseRule C Γ hC hΓ P₁).premise = (chooseBaseRule C Γ hC hΓ P₂).premise :=
    congrArg Implication.premise hEq
  have hHull₁₂ : convexityHull C P₁ = convexityHull C P₂ :=
    hHull₁.symm.trans ((congrArg (convexityHull C) hpEq).trans hHull₂)
  exact hP₁.eq_of_exists_spanning_subset hC hP₂ hHull₁₂
    ⟨(chooseBaseRule C Γ hC hΓ P₁).premise, hsub₁, hpEq ▸ hsub₂, isSpanningSet_iff.mpr hHull₁⟩

private lemma image_chooseBaseRule_subset [Finite α] {C : Set (Set α)} {Γ : Set (Implication α)}
    (hC : IsClosureSystem C) (hΓ : IsImplicationalBase C Γ) :
    chooseBaseRule C Γ hC hΓ '' {P : Set α | IsPseudoClosed C P} ⊆ Γ := by
  rintro _ ⟨P, hP, rfl⟩
  exact (chooseBaseRule_spec hC hΓ hP).1

/-- On a finite ground type `α`, the number of pseudo-closed sets of a closure system `C` is bounded
above by the cardinality of every implicational base `Γ` of `C`. -/
theorem IsImplicationalBase.ncard_isPseudoClosed_le [Finite α] {C : Set (Set α)}
    {Γ : Set (Implication α)} (hC : IsClosureSystem C) (hΓ : IsImplicationalBase C Γ) :
    {P : Set α | IsPseudoClosed C P}.ncard ≤ Γ.ncard := by
  rw [← (injOn_chooseBaseRule hC hΓ).ncard_image]
  exact ncard_le_ncard (image_chooseBaseRule_subset hC hΓ) Γ.toFinite

/-- **Duquenne–Guigues canonical base minimality theorem** (Guigues–Duquenne, 1986): on a finite
ground type `α`, `PaperLib.Set.canonicalBase C` is a cardinality-minimum implicational base of
every closure system `C`. -/
theorem isMinimumBase_canonicalBase [Finite α] {C : Set (Set α)} (hC : IsClosureSystem C) :
    IsMinimumBase C (canonicalBase C) := by
  rw [isMinimumBase_iff]
  refine ⟨isImplicationalBase_canonicalBase hC, fun Γ' hΓ' ↦ ?_⟩
  rw [ncard_canonicalBase]
  exact hΓ'.ncard_isPseudoClosed_le hC

private lemma finsum_mem_nat_le {β : Type*} {f g : β → ℕ} {s : Set β} (hs : s.Finite)
    (hle : ∀ x ∈ s, f x ≤ g x) : (∑ᶠ x ∈ s, f x) ≤ ∑ᶠ x ∈ s, g x := by
  refine Set.Finite.induction_on_subset (motive := fun t _ ↦ (∑ᶠ x ∈ t, f x) ≤ ∑ᶠ x ∈ t, g x)
    s hs (by simp) fun {a t} has hts hat ih ↦ ?_
  rw [finsum_mem_insert f hat (hs.subset hts), finsum_mem_insert g hat (hs.subset hts)]
  exact Nat.add_le_add (hle a has) ih

private lemma finsum_mem_nat_eq_iff_of_le {β : Type*} {f g : β → ℕ} {s : Set β} (hs : s.Finite)
    (hle : ∀ x ∈ s, f x ≤ g x) :
    (∑ᶠ x ∈ s, f x) = (∑ᶠ x ∈ s, g x) ↔ ∀ x ∈ s, f x = g x := by
  refine Set.Finite.induction_on_subset
    (motive := fun t _ ↦ (∑ᶠ x ∈ t, f x) = (∑ᶠ x ∈ t, g x) ↔ ∀ x ∈ t, f x = g x)
    s hs (by simp) fun {a t} has hts hat ih ↦ ?_
  have ht : t.Finite := hs.subset hts
  rw [finsum_mem_insert f hat ht, finsum_mem_insert g hat ht]
  have hfa : f a ≤ g a := hle a has
  have hsum : (∑ᶠ x ∈ t, f x) ≤ ∑ᶠ x ∈ t, g x :=
    finsum_mem_nat_le ht fun x hxt ↦ hle x (hts hxt)
  refine ⟨fun hEq x hx ↦ ?_, fun hAll ↦ ?_⟩
  · rcases mem_insert_iff.mp hx with rfl | hxt
    · omega
    · exact ih.mp (by omega) x hxt
  · rw [hAll a (mem_insert a t), ih.mpr fun x hxt ↦ hAll x (mem_insert_of_mem a hxt)]

private lemma finsum_mem_nat_eq_zero_iff {β : Type*} {f : β → ℕ} {s : Set β} (hs : s.Finite) :
    (∑ᶠ x ∈ s, f x) = 0 ↔ ∀ x ∈ s, f x = 0 := by
  have h := finsum_mem_nat_eq_iff_of_le (f := fun _ ↦ 0) (g := f) hs (fun _ _ ↦ Nat.zero_le _)
  simpa [eq_comm] using h

private lemma ncard_biUnion_le {β : Type*} {s : Set β} {t : β → Set α}
    (hs : s.Finite) : (⋃ x ∈ s, t x).ncard ≤ ∑ᶠ x ∈ s, (t x).ncard := by
  refine Set.Finite.induction_on_subset
    (motive := fun u _ ↦ (⋃ x ∈ u, t x).ncard ≤ ∑ᶠ x ∈ u, (t x).ncard)
    s hs (by simp) fun {a u} _ hus hau ih ↦ ?_
  rw [biUnion_insert, finsum_mem_insert _ hau (hs.subset hus)]
  exact (ncard_union_le (t a) (⋃ x ∈ u, t x)).trans (Nat.add_le_add_left ih _)

private noncomputable def minSpanningSubset (C : Set (Set α)) (P : Set α) : Set α :=
  (InvImage.wf (Set.ncard (α := α)) wellFounded_lt).min
    {Y : Set α | Y ⊆ P ∧ convexityHull C Y = convexityHull C P} ⟨P, Subset.rfl, rfl⟩

private lemma minSpanningSubset_spec (C : Set (Set α)) (P : Set α) :
    minSpanningSubset C P ⊆ P ∧
      convexityHull C (minSpanningSubset C P) = convexityHull C P ∧
      ∀ ⦃Y : Set α⦄, Y ⊆ P → convexityHull C Y = convexityHull C P →
        (minSpanningSubset C P).ncard ≤ Y.ncard := by
  let wf := InvImage.wf (Set.ncard (α := α)) wellFounded_lt
  let S : Set (Set α) := {Y : Set α | Y ⊆ P ∧ convexityHull C Y = convexityHull C P}
  have hmem : minSpanningSubset C P ∈ S := wf.min_mem S ⟨P, Subset.rfl, rfl⟩
  refine ⟨hmem.1, hmem.2, fun Y hYP hYHull ↦ ?_⟩
  exact Nat.le_of_not_lt (wf.not_lt_min S ⟨hYP, hYHull⟩)

private lemma saturation_minSpanningSubset [Finite α] {C : Set (Set α)} (hC : IsClosureSystem C)
    {P : Set α} (hP : IsPseudoClosed C P) :
    saturation C (minSpanningSubset C P) = P := by
  obtain ⟨hsub, hHull, -⟩ := minSpanningSubset_spec C P
  exact hP.saturation_eq_of_subset_of_convexityHull_eq hC hsub hHull

private lemma injOn_minSpanningSubset [Finite α] {C : Set (Set α)} (hC : IsClosureSystem C) :
    {P : Set α | IsPseudoClosed C P}.InjOn (minSpanningSubset C) := by
  intro P₁ hP₁ P₂ hP₂ hEq
  rw [← saturation_minSpanningSubset hC hP₁, ← saturation_minSpanningSubset hC hP₂, hEq]

private noncomputable def minPremiseCanonicalBase (C : Set (Set α)) : Set (Implication α) :=
  (fun P ↦ ⟨minSpanningSubset C P, convexityHull C P \ P⟩) '' {P : Set α | IsPseudoClosed C P}

private lemma isImplicationalBase_minPremiseCanonicalBase [Finite α] {C : Set (Set α)}
    (hC : IsClosureSystem C) :
    IsImplicationalBase C (minPremiseCanonicalBase C) := by
  have hV : ValidSubbase C (minPremiseCanonicalBase C) := by
    rw [validSubbase_iff]
    rintro r ⟨P, -, rfl⟩
    rw [Implication.validIn_iff_subset_convexityHull, (minSpanningSubset_spec C P).2.1]
    exact sdiff_subset
  rw [isImplicationalBase_iff_forall_isQuasiClosed hC hV]
  intro Q hQ
  obtain ⟨P, hP, hPQ, hHull⟩ := exists_isPseudoClosed_subset_of_isQuasiClosed hQ
  obtain ⟨hMinSub, hMinHull, -⟩ := minSpanningSubset_spec C P
  obtain ⟨x, hxHull, hxQ⟩ := convexityHull_sdiff_nonempty_of_isQuasiClosed hC hQ
  refine ⟨⟨minSpanningSubset C P, convexityHull C P \ P⟩, ⟨P, hP, rfl⟩, hMinSub.trans hPQ,
    hMinHull.trans hHull, ?_⟩
  exact ⟨x, ⟨hHull.symm ▸ hxHull, fun hxP ↦ hxQ (hPQ hxP)⟩, hxHull, hxQ⟩

private lemma leftSize_minPremiseCanonicalBase [Finite α] {C : Set (Set α)}
    (hC : IsClosureSystem C) :
    leftSize (minPremiseCanonicalBase C) =
      ∑ᶠ P ∈ {P : Set α | IsPseudoClosed C P}, (minSpanningSubset C P).ncard := by
  have hinj : {P : Set α | IsPseudoClosed C P}.InjOn
      (fun P ↦ (⟨minSpanningSubset C P, convexityHull C P \ P⟩ : Implication α)) :=
    fun P₁ hP₁ P₂ hP₂ hEq ↦ injOn_minSpanningSubset hC hP₁ hP₂ (congrArg Implication.premise hEq)
  rw [leftSize_def, minPremiseCanonicalBase, finsum_mem_image hinj]

private lemma finsum_minSpanningSubset_le_leftSize [Finite α] {C : Set (Set α)}
    {Γ : Set (Implication α)} (hC : IsClosureSystem C) (hΓ : IsImplicationalBase C Γ) :
    (∑ᶠ P ∈ {P : Set α | IsPseudoClosed C P}, (minSpanningSubset C P).ncard) ≤ leftSize Γ := by
  let PC : Set (Set α) := {P : Set α | IsPseudoClosed C P}
  have hle : (∑ᶠ P ∈ PC, (minSpanningSubset C P).ncard) ≤
      ∑ᶠ P ∈ PC, (chooseBaseRule C Γ hC hΓ P).premise.ncard := by
    refine finsum_mem_nat_le PC.toFinite fun P hP ↦ ?_
    obtain ⟨-, hsub, hHull⟩ := chooseBaseRule_spec hC hΓ hP
    exact (minSpanningSubset_spec C P).2.2 hsub hHull
  have himg : (∑ᶠ P ∈ PC, (chooseBaseRule C Γ hC hΓ P).premise.ncard) =
      leftSize (chooseBaseRule C Γ hC hΓ '' PC) := by
    rw [leftSize_def, finsum_mem_image (injOn_chooseBaseRule hC hΓ)]
  exact hle.trans (himg.trans_le (leftSize_mono (image_chooseBaseRule_subset hC hΓ)))

private lemma leftOptimum_chooseBaseRule_eq_and_sdiff_zero [Finite α] {C : Set (Set α)}
    {Γ : Set (Implication α)} (hC : IsClosureSystem C) (hL : IsLeftOptimumBase C Γ) :
    (∀ ⦃P : Set α⦄, IsPseudoClosed C P →
      (chooseBaseRule C Γ hC hL.1 P).premise.ncard = (minSpanningSubset C P).ncard) ∧
      ∀ ⦃r : Implication α⦄,
        r ∈ Γ \ (chooseBaseRule C Γ hC hL.1 '' {P : Set α | IsPseudoClosed C P}) →
          r.premise = ∅ := by
  let PC : Set (Set α) := {P : Set α | IsPseudoClosed C P}
  let g : Set α → Implication α := chooseBaseRule C Γ hC hL.1
  have hOptLe : leftSize Γ ≤ ∑ᶠ P ∈ PC, (minSpanningSubset C P).ncard := by
    rw [← leftSize_minPremiseCanonicalBase hC]
    exact hL.2 (isImplicationalBase_minPremiseCanonicalBase hC)
  have hPointLe : ∀ P ∈ PC, (minSpanningSubset C P).ncard ≤ (g P).premise.ncard := by
    intro P hP
    obtain ⟨-, hsub, hHull⟩ := chooseBaseRule_spec hC hL.1 hP
    exact (minSpanningSubset_spec C P).2.2 hsub hHull
  have hSumLe : (∑ᶠ P ∈ PC, (minSpanningSubset C P).ncard) ≤ ∑ᶠ P ∈ PC, (g P).premise.ncard :=
    finsum_mem_nat_le PC.toFinite hPointLe
  have hImgEq : leftSize (g '' PC) = ∑ᶠ P ∈ PC, (g P).premise.ncard := by
    rw [leftSize_def, finsum_mem_image (injOn_chooseBaseRule hC hL.1)]
  have hSplit : leftSize (g '' PC) + leftSize (Γ \ g '' PC) = leftSize Γ := by
    simp only [leftSize_def]
    exact finsum_mem_add_sdiff (image_chooseBaseRule_subset hC hL.1) Γ.toFinite
  have hSumEq : (∑ᶠ P ∈ PC, (minSpanningSubset C P).ncard) = ∑ᶠ P ∈ PC, (g P).premise.ncard := by
    omega
  have hDiffZero : leftSize (Γ \ g '' PC) = 0 := by omega
  refine ⟨fun P hP ↦ ?_, fun r hr ↦ ?_⟩
  · exact ((finsum_mem_nat_eq_iff_of_le PC.toFinite hPointLe).mp hSumEq P hP).symm
  · rw [leftSize_def, finsum_mem_nat_eq_zero_iff (Γ \ g '' PC).toFinite] at hDiffZero
    exact (ncard_eq_zero (s := r.premise)).mp (hDiffZero r hr)

/-- **Left-optimum premise minimality theorem**: on a finite ground type `α`, every left-optimum
implicational base `Γ` of a closure system `C` contains, for each pseudo-closed set `P` of `C`, an
implication `r ∈ Γ` with `r.premise ⊆ P` and `Set.convexityHull C r.premise = Set.convexityHull C P`
whose premise has minimum cardinality among all subsets `Y ⊆ P` spanning
`Set.convexityHull C P`. -/
theorem IsLeftOptimumBase.exists_min_premise_of_isPseudoClosed [Finite α] {C : Set (Set α)}
    {Γ : Set (Implication α)} (hC : IsClosureSystem C) (hL : IsLeftOptimumBase C Γ)
    {P : Set α} (hP : IsPseudoClosed C P) :
    ∃ r ∈ Γ, r.premise ⊆ P ∧ convexityHull C r.premise = convexityHull C P ∧
      ∀ ⦃Y : Set α⦄, Y ⊆ P → convexityHull C Y = convexityHull C P →
        r.premise.ncard ≤ Y.ncard := by
  obtain ⟨hr, hsub, hHull⟩ := chooseBaseRule_spec hC hL.1 hP
  have hCardEq := (leftOptimum_chooseBaseRule_eq_and_sdiff_zero hC hL).1 hP
  refine ⟨chooseBaseRule C Γ hC hL.1 P, hr, hsub, hHull, fun Y hYP hYHull ↦ ?_⟩
  rw [hCardEq]
  exact (minSpanningSubset_spec C P).2.2 hYP hYHull

end DuquenneGuigues

/-! ### 4. Optimality Decomposition Theorems -/

section OptimalityDecomposition

variable {α : Type*}

/-- On a finite ground type `α`, every closure system `C` admits a left-optimum implicational
base. -/
theorem exists_isLeftOptimumBase [Finite α] {C : Set (Set α)} (hC : IsClosureSystem C) :
    ∃ Γ : Set (Implication α), IsLeftOptimumBase C Γ := by
  have hBase := isImplicationalBase_minPremiseCanonicalBase hC
  refine ⟨minPremiseCanonicalBase C, isLeftOptimumBase_iff.mpr ⟨hBase, fun Γ' hΓ' ↦ ?_⟩⟩
  rw [leftSize_minPremiseCanonicalBase hC]
  exact finsum_minSpanningSubset_le_leftSize hC hΓ'

/-- On a finite ground type `α`, every closure system `C` admits a right-optimum implicational
base. -/
theorem exists_isRightOptimumBase [Finite α] {C : Set (Set α)} (hC : IsClosureSystem C) :
    ∃ Γ : Set (Implication α), IsRightOptimumBase C Γ := by
  let wf := InvImage.wf (rightSize (α := α)) wellFounded_lt
  let B : Set (Set (Implication α)) := {Γ : Set (Implication α) | IsImplicationalBase C Γ}
  have hBne : B.Nonempty := ⟨canonicalBase C, isImplicationalBase_canonicalBase hC⟩
  refine ⟨wf.min B hBne, isRightOptimumBase_iff.mpr ⟨wf.min_mem B hBne, fun Γ' hΓ' ↦ ?_⟩⟩
  exact Nat.le_of_not_lt (wf.not_lt_min B hΓ')

private lemma exists_hybrid_base_le [Finite α] {C : Set (Set α)} {ΓR : Set (Implication α)}
    (hC : IsClosureSystem C) (hΓR : IsImplicationalBase C ΓR) :
    ∃ ΓS : Set (Implication α),
      IsLeftOptimumBase C ΓS ∧ rightSize ΓS ≤ rightSize ΓR := by
  classical
  let PC : Set (Set α) := {P : Set α | IsPseudoClosed C P}
  let U : Set (Implication α) := {r : Implication α | r ∈ ΓR ∧ saturation C r.premise ∉ C}
  have hSatQC : ∀ {r : Implication α}, r ∈ U → IsQuasiClosed C (saturation C r.premise) :=
    fun {r} hr ↦ isQuasiClosed_iff_saturation.mpr ⟨hr.2, saturation_idem C r.premise⟩
  let p : Implication α → Set α := fun r ↦
    if hr : r ∈ U then (exists_isPseudoClosed_subset_of_isQuasiClosed (hSatQC hr)).choose else ∅
  have hpSpec : ∀ {r : Implication α}, r ∈ U →
      IsPseudoClosed C (p r) ∧ p r ⊆ saturation C r.premise ∧
        convexityHull C (p r) = convexityHull C r.premise := by
    intro r hr
    simp only [p, hr, ↓reduceDIte]
    obtain ⟨hP, hsub, hHull⟩ :=
      (exists_isPseudoClosed_subset_of_isQuasiClosed (hSatQC hr)).choose_spec
    exact ⟨hP, hsub, hHull.trans (convexityHull_saturation hC r.premise)⟩
  let fiber : Set α → Set (Implication α) := fun P ↦ {r : Implication α | r ∈ U ∧ p r = P}
  let Bstar : Set α → Set α := fun P ↦ ⋃ r ∈ fiber P, r.conclusion
  let hstar : Set α → Implication α := fun P ↦ ⟨minSpanningSubset C P, Bstar P⟩
  let ΓS : Set (Implication α) := hstar '' PC
  have hInj : PC.InjOn hstar :=
    fun P₁ hP₁ P₂ hP₂ hEq ↦ injOn_minSpanningSubset hC hP₁ hP₂ (congrArg Implication.premise hEq)
  have hVS : ValidSubbase C ΓS := by
    rw [validSubbase_iff]
    rintro _ ⟨P, -, rfl⟩
    rw [Implication.validIn_iff_subset_convexityHull, (minSpanningSubset_spec C P).2.1]
    refine iUnion₂_subset fun r hr ↦ ?_
    obtain ⟨hrU, rfl⟩ := hr
    have hConc : r.conclusion ⊆ convexityHull C r.premise :=
      Implication.validIn_iff_subset_convexityHull.mp (hΓR.validSubbase hrU.1)
    exact hConc.trans_eq (hpSpec hrU).2.2.symm
  have hBaseS : IsImplicationalBase C ΓS := by
    rw [isImplicationalBase_iff_forall_isQuasiClosed hC hVS]
    intro Q hQ
    obtain ⟨r, hrΓ, hprem, hHull, hne⟩ := hΓR.exists_mem_of_isQuasiClosed hC hQ
    have hSatSubQ : saturation C r.premise ⊆ Q :=
      (saturation_mono hprem).trans_eq (isQuasiClosed_iff_saturation.mp hQ).2
    have hrU : r ∈ U := by
      refine ⟨hrΓ, fun hSatC ↦ ?_⟩
      have hSatEq : saturation C r.premise = convexityHull C Q := by
        rw [← hHull, ← convexityHull_saturation hC r.premise, convexityHull_eq_self hSatC]
      have hQeq : convexityHull C Q = Q :=
        subset_antisymm (hSatEq ▸ hSatSubQ) (subset_convexityHull C Q)
      exact hQ.notMem (hC.convexityHull_eq_self_iff.mp hQeq)
    obtain ⟨hpPC, hpSub, hpHull⟩ := hpSpec hrU
    obtain ⟨hMinSub, hMinHull, -⟩ := minSpanningSubset_spec C (p r)
    have hConcSub : r.conclusion ⊆ Bstar (p r) := subset_biUnion_of_mem ⟨hrU, rfl⟩
    refine ⟨hstar (p r), ⟨p r, hpPC, rfl⟩, hMinSub.trans (hpSub.trans hSatSubQ),
      hMinHull.trans (hpHull.trans hHull), ?_⟩
    exact hne.mono (inter_subset_inter_left _ hConcSub)
  have hLeftS : IsLeftOptimumBase C ΓS := by
    rw [isLeftOptimumBase_iff]
    refine ⟨hBaseS, fun Γ' hΓ' ↦ ?_⟩
    rw [leftSize_def, finsum_mem_image hInj]
    exact finsum_minSpanningSubset_le_leftSize hC hΓ'
  have hRightS : rightSize ΓS ≤ rightSize ΓR := by
    have hRimg : rightSize ΓS = ∑ᶠ P ∈ PC, (Bstar P).ncard := by
      rw [rightSize_def, finsum_mem_image hInj]
    have hBstarLe : (∑ᶠ P ∈ PC, (Bstar P).ncard) ≤
        ∑ᶠ P ∈ PC, ∑ᶠ r ∈ fiber P, r.conclusion.ncard :=
      finsum_mem_nat_le PC.toFinite fun P _ ↦ ncard_biUnion_le (fiber P).toFinite
    have hDisj : PC.PairwiseDisjoint fiber :=
      fun P₁ _ P₂ _ hne ↦ disjoint_left.mpr fun r hr₁ hr₂ ↦ hne (hr₁.2.symm.trans hr₂.2)
    have hBiUnionEq : (⋃ P ∈ PC, fiber P) = U := by
      ext r
      simp only [mem_iUnion, exists_prop, fiber, mem_ofPred_eq]
      exact ⟨fun ⟨_, _, hrU, _⟩ ↦ hrU, fun hrU ↦ ⟨p r, (hpSpec hrU).1, hrU, rfl⟩⟩
    have hBiUnionSum :
        (∑ᶠ P ∈ PC, ∑ᶠ r ∈ fiber P, r.conclusion.ncard) = rightSize U := by
      rw [rightSize_def, ← hBiUnionEq,
        finsum_mem_biUnion hDisj PC.toFinite (fun P _ ↦ (fiber P).toFinite)]
    have hUsub : U ⊆ ΓR := fun _ hr ↦ hr.1
    calc
      rightSize ΓS = ∑ᶠ P ∈ PC, (Bstar P).ncard := hRimg
      _ ≤ ∑ᶠ P ∈ PC, ∑ᶠ r ∈ fiber P, r.conclusion.ncard := hBstarLe
      _ = rightSize U := hBiUnionSum
      _ ≤ rightSize ΓR := rightSize_mono hUsub
  exact ⟨ΓS, hLeftS, hRightS⟩

private lemma exists_isLeftAndRightOptimumBase [Finite α] {C : Set (Set α)}
    (hC : IsClosureSystem C) :
    ∃ ΓS : Set (Implication α), IsLeftOptimumBase C ΓS ∧ IsRightOptimumBase C ΓS := by
  obtain ⟨ΓR, hR⟩ := exists_isRightOptimumBase hC
  obtain ⟨ΓS, hLS, hRSle⟩ := exists_hybrid_base_le hC hR.1
  exact ⟨ΓS, hLS, isRightOptimumBase_iff.mpr ⟨hLS.1, fun Γ' hΓ' ↦ hRSle.trans (hR.2 hΓ')⟩⟩

/-- On a finite ground type `α`, every closure system `C` admits an optimum implicational base
(which is simultaneously left-optimum and right-optimum). -/
theorem exists_isOptimumBase [Finite α] {C : Set (Set α)} (hC : IsClosureSystem C) :
    ∃ Γ : Set (Implication α), IsOptimumBase C Γ := by
  obtain ⟨ΓS, hLS, hRS⟩ := exists_isLeftAndRightOptimumBase hC
  exact ⟨ΓS, isOptimumBase_of_isLeftOptimumBase_of_isRightOptimumBase hLS hRS⟩

/-- **Left–right optimality decomposition theorem** (Maier, 1980; Mannila–Räihä, 1983): on a finite
ground type `α`, an implicational base `Γ` of a closure system `C` is total-size optimum if and only
if `Γ` is simultaneously left-optimum and right-optimum. -/
theorem isOptimumBase_iff_isLeftOptimumBase_and_isRightOptimumBase [Finite α] {C : Set (Set α)}
    {Γ : Set (Implication α)} (hC : IsClosureSystem C) :
    IsOptimumBase C Γ ↔ IsLeftOptimumBase C Γ ∧ IsRightOptimumBase C Γ := by
  refine ⟨fun hOpt ↦ ?_, fun ⟨hL, hR⟩ ↦
    isOptimumBase_of_isLeftOptimumBase_of_isRightOptimumBase hL hR⟩
  obtain ⟨ΓS, hLS, hRS⟩ := exists_isLeftAndRightOptimumBase hC
  have hLle : leftSize ΓS ≤ leftSize Γ := hLS.2 hOpt.1
  have hRle : rightSize ΓS ≤ rightSize Γ := hRS.2 hOpt.1
  have hTotLe : totalSize Γ ≤ totalSize ΓS := hOpt.2 hLS.1
  rw [totalSize_eq_leftSize_add_rightSize, totalSize_eq_leftSize_add_rightSize] at hTotLe
  have hLeq : leftSize Γ = leftSize ΓS := by omega
  have hReq : rightSize Γ = rightSize ΓS := by omega
  exact ⟨isLeftOptimumBase_iff.mpr ⟨hOpt.1, fun Γ' hΓ' ↦ hLeq.trans_le (hLS.2 hΓ')⟩,
    isRightOptimumBase_iff.mpr ⟨hOpt.1, fun Γ' hΓ' ↦ hReq.trans_le (hRS.2 hΓ')⟩⟩

/-- **Left-optimum implies minimum under empty-set guards**: on a finite ground type `α`, if `C` is
a closure system with `∅ ∈ C`, `Γ` is a left-optimum implicational base of `C`, and `⟨∅, ∅⟩ ∉ Γ`,
then `Γ` is a cardinality-minimum base of `C`. -/
theorem IsLeftOptimumBase.isMinimumBase_of_empty_mem [Finite α] {C : Set (Set α)}
    {Γ : Set (Implication α)} (hC : IsClosureSystem C) (hemp : ∅ ∈ C)
    (hL : IsLeftOptimumBase C Γ) (hno : (⟨∅, ∅⟩ : Implication α) ∉ Γ) :
    IsMinimumBase C Γ := by
  let PC : Set (Set α) := {P : Set α | IsPseudoClosed C P}
  let g : Set α → Implication α := chooseBaseRule C Γ hC hL.1
  have hSdiff := (leftOptimum_chooseBaseRule_eq_and_sdiff_zero hC hL).2
  have hEq : Γ = g '' PC := by
    refine subset_antisymm (fun r hr ↦ ?_) (image_chooseBaseRule_subset hC hL.1)
    by_contra hNotImg
    have hpEmpty : r.premise = ∅ := hSdiff ⟨hr, hNotImg⟩
    have hcSub : r.conclusion ⊆ convexityHull C r.premise :=
      Implication.validIn_iff_subset_convexityHull.mp (hL.1.validSubbase hr)
    rw [hpEmpty, convexityHull_empty hemp] at hcSub
    have hcEmpty : r.conclusion = ∅ := subset_empty_iff.mp hcSub
    have hrEmpty : r = ⟨∅, ∅⟩ := Implication.ext hpEmpty hcEmpty
    exact hno (hrEmpty ▸ hr)
  rw [isMinimumBase_iff]
  refine ⟨hL.1, fun Γ' hΓ' ↦ ?_⟩
  rw [hEq, (injOn_chooseBaseRule hC hL.1).ncard_image]
  exact hΓ'.ncard_isPseudoClosed_le hC

/-- On a finite ground type `α`, any left-optimum implicational base `Γ` of a closure system `C`
with `∅ ∈ C` whose conclusions are all nonempty is a minimum base of `C`. -/
theorem IsLeftOptimumBase.isMinimumBase_of_empty_mem_of_nonempty [Finite α] {C : Set (Set α)}
    {Γ : Set (Implication α)} (hC : IsClosureSystem C) (hemp : ∅ ∈ C)
    (hL : IsLeftOptimumBase C Γ) (hne : ∀ r ∈ Γ, r.conclusion.Nonempty) :
    IsMinimumBase C Γ :=
  hL.isMinimumBase_of_empty_mem hC hemp fun hmem ↦ (not_nonempty_empty (hne _ hmem))

/-- **Optimum implies minimum under empty-set guards**: on a finite ground type `α`, if `C` is a
closure system with `∅ ∈ C`, `Γ` is an optimum implicational base of `C`, and `⟨∅, ∅⟩ ∉ Γ`, then
`Γ` is a cardinality-minimum base of `C`. -/
theorem IsOptimumBase.isMinimumBase_of_empty_mem [Finite α] {C : Set (Set α)}
    {Γ : Set (Implication α)} (hC : IsClosureSystem C) (hemp : ∅ ∈ C)
    (hOpt : IsOptimumBase C Γ) (hno : (⟨∅, ∅⟩ : Implication α) ∉ Γ) :
    IsMinimumBase C Γ := by
  have hL : IsLeftOptimumBase C Γ :=
    ((isOptimumBase_iff_isLeftOptimumBase_and_isRightOptimumBase hC).mp hOpt).1
  exact hL.isMinimumBase_of_empty_mem hC hemp hno

/-- On a finite ground type `α`, any optimum implicational base `Γ` of a closure system `C` with
`∅ ∈ C` whose conclusions are all nonempty is a minimum base of `C`. -/
theorem IsOptimumBase.isMinimumBase_of_empty_mem_of_nonempty [Finite α] {C : Set (Set α)}
    {Γ : Set (Implication α)} (hC : IsClosureSystem C) (hemp : ∅ ∈ C)
    (hOpt : IsOptimumBase C Γ) (hne : ∀ r ∈ Γ, r.conclusion.Nonempty) :
    IsMinimumBase C Γ :=
  hOpt.isMinimumBase_of_empty_mem hC hemp fun hmem ↦ (not_nonempty_empty (hne _ hmem))

/-- Replacing the premise-closure class `PaperLib.Set.implicationClass C Γ K` of an implicational
base `Γ` at `K ∈ C` by any set `E'` satisfying `PaperLib.Set.CoversQuasiClosedOf C K E'` yields an
implicational base of `C`. -/
theorem IsImplicationalBase.sdiff_implicationClass_union_of_coversQuasiClosedOf [Finite α]
    {C : Set (Set α)} {Γ E' : Set (Implication α)} {K : Set α} (hC : IsClosureSystem C)
    (hΓ : IsImplicationalBase C Γ) (hE' : CoversQuasiClosedOf C K E') :
    IsImplicationalBase C ((Γ \ implicationClass C Γ K) ∪ E') := by
  obtain ⟨hVE', _, hCovE'⟩ := coversQuasiClosedOf_iff.mp hE'
  have hV : ValidSubbase C ((Γ \ implicationClass C Γ K) ∪ E') := by
    rw [validSubbase_iff]
    rintro r (hrDiff | hrE')
    · exact hΓ.validSubbase hrDiff.1
    · exact hVE' hrE'
  rw [isImplicationalBase_iff_forall_isQuasiClosed hC hV]
  intro Q hQ
  by_cases hQK : convexityHull C Q = K
  · obtain ⟨r, hrE', hprem, hne⟩ := hCovE' hQ hQK
    have hHull : convexityHull C r.premise = convexityHull C Q :=
      ((coversQuasiClosedOf_iff.mp hE').2.1 r hrE').trans hQK.symm
    exact ⟨r, Or.inr hrE', hprem, hHull, hQK ▸ hne⟩
  · obtain ⟨r, hrΓ, hprem, hHull, hne⟩ := hΓ.exists_mem_of_isQuasiClosed hC hQ
    have hrNot : r ∉ implicationClass C Γ K := fun hmem ↦
      hQK (hHull.symm.trans (mem_implicationClass_iff.mp hmem).2)
    exact ⟨r, Or.inl ⟨hrΓ, hrNot⟩, hprem, hHull, hne⟩

/-- **Equivalence-class splicing theorem**: for any two implicational bases `Γ` and `Γ'` of a
closure system `C` on `[Finite α]` and any closed set `K ∈ C`, replacing
`PaperLib.Set.implicationClass C Γ K` by `PaperLib.Set.implicationClass C Γ' K` inside `Γ` yields
an implicational base of `C`. -/
theorem IsImplicationalBase.sdiff_implicationClass_union [Finite α] {C : Set (Set α)}
    {Γ Γ' : Set (Implication α)} {K : Set α} (hC : IsClosureSystem C)
    (hΓ : IsImplicationalBase C Γ) (hΓ' : IsImplicationalBase C Γ') (hK : K ∈ C) :
    IsImplicationalBase C ((Γ \ implicationClass C Γ K) ∪ implicationClass C Γ' K) :=
  hΓ.sdiff_implicationClass_union_of_coversQuasiClosedOf hC
    ((isImplicationalBase_iff_forall_coversQuasiClosedOf hC hΓ'.validSubbase).mp hΓ' hK)

/-- For every essential closed set `K` of a closure system `C` on `[Finite α]` and every
implicational base `Γ` of `C`, the premise-closure class `PaperLib.Set.implicationClass C Γ K` is
nonempty. -/
theorem IsImplicationalBase.implicationClass_nonempty_of_isEssentialClosed [Finite α]
    {C : Set (Set α)} {Γ : Set (Implication α)} {K : Set α} (hC : IsClosureSystem C)
    (hΓ : IsImplicationalBase C Γ) (hK : IsEssentialClosed C K) :
    (implicationClass C Γ K).Nonempty := by
  obtain ⟨_, Q, hQ, hQK⟩ := isEssentialClosed_iff.mp hK
  obtain ⟨r, hr, -, hHull, -⟩ := hΓ.exists_mem_of_isQuasiClosed hC hQ
  exact ⟨r, mem_implicationClass_iff.mpr ⟨hr, hHull.trans hQK⟩⟩

/-- On a finite ground type `α`, every equivalence class
`E ∈ PaperLib.Set.implicationEquivClasses C Γ` of an optimum implicational base `Γ` of `C` is an
optimum equivalence class. -/
theorem IsOptimumBase.isOptimumEquivClass [Finite α] {C : Set (Set α)}
    {Γ E : Set (Implication α)} (hOpt : IsOptimumBase C Γ)
    (hE : E ∈ implicationEquivClasses C Γ) : IsOptimumEquivClass C Γ E := by
  rw [isOptimumEquivClass_iff]
  refine ⟨hE, fun E' hBase' ↦ ?_⟩
  have hEsub : E ⊆ Γ := subset_of_mem_implicationEquivClasses hE
  have hSplit : totalSize Γ = totalSize (Γ \ E) + totalSize E := by
    conv_lhs => rw [← sdiff_union_of_subset hEsub]
    exact totalSize_union disjoint_sdiff_left
  have hLe : totalSize Γ ≤ totalSize (Γ \ E) + totalSize E' :=
    (hOpt.2 hBase').trans (totalSize_union_le (Γ \ E) E')
  omega

/-- Characterization of `PaperLib.Set.IsOptimumBase` via classwise `PaperLib.Set.totalSize`
minimality over all closed sets `K ∈ C`. -/
theorem isOptimumBase_iff_forall_implicationClass_le [Finite α] {C : Set (Set α)}
    {Γ : Set (Implication α)} (hC : IsClosureSystem C) (hΓ : IsImplicationalBase C Γ) :
    IsOptimumBase C Γ ↔
      ∀ ⦃K : Set α⦄, K ∈ C → ∀ ⦃Γ' : Set (Implication α)⦄, IsImplicationalBase C Γ' →
        totalSize (implicationClass C Γ K) ≤ totalSize (implicationClass C Γ' K) := by
  refine ⟨fun hOpt K hK Γ' hΓ' ↦ ?_, fun hClass ↦ ?_⟩
  · rcases (implicationClass C Γ K).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, totalSize_empty]
      exact Nat.zero_le _
    · have hEmem : implicationClass C Γ K ∈ implicationEquivClasses C Γ :=
        mem_implicationEquivClasses_iff.mpr ⟨hne, K, rfl⟩
      exact (isOptimumEquivClass_iff.mp (hOpt.isOptimumEquivClass hEmem)).2
        (hΓ.sdiff_implicationClass_union hC hΓ' hK)
  · rw [isOptimumBase_iff]
    refine ⟨hΓ, fun Γ' hΓ' ↦ ?_⟩
    rw [totalSize_eq_finsum_implicationClass C Γ, totalSize_eq_finsum_implicationClass C Γ',
      ← finsum_mem_univ (fun K ↦ totalSize (implicationClass C Γ K)),
      ← finsum_mem_univ (fun K ↦ totalSize (implicationClass C Γ' K))]
    refine finsum_mem_nat_le (Set.univ : Set (Set α)).toFinite fun K _ ↦ ?_
    rcases (implicationClass C Γ K).eq_empty_or_nonempty with hemp | ⟨r, hr⟩
    · rw [hemp, totalSize_empty]
      exact Nat.zero_le _
    · exact hClass ((mem_implicationClass_iff.mp hr).2 ▸ hC.convexityHull_mem r.premise) hΓ'

/-- **Equivalence-class optimality decomposition theorem** (Ausiello–D'Atri–Saccà, 1986): on a
finite ground type `α`, an implicational base `Γ` of a closure system `C` is optimum if and only if
every nonempty equivalence class `E ∈ PaperLib.Set.implicationEquivClasses C Γ` is an optimum
equivalence class (`PaperLib.Set.IsOptimumEquivClass C Γ E`). -/
theorem isOptimumBase_iff_forall_isOptimumEquivClass [Finite α] {C : Set (Set α)}
    {Γ : Set (Implication α)} (hC : IsClosureSystem C) (hΓ : IsImplicationalBase C Γ) :
    IsOptimumBase C Γ ↔
      ∀ ⦃E : Set (Implication α)⦄, E ∈ implicationEquivClasses C Γ →
        IsOptimumEquivClass C Γ E := by
  refine ⟨fun hOpt _ hE ↦ hOpt.isOptimumEquivClass hE, fun hAll ↦ ?_⟩
  rw [isOptimumBase_iff_forall_implicationClass_le hC hΓ]
  intro K hK Γ' hΓ'
  rcases (implicationClass C Γ K).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, totalSize_empty]
    exact Nat.zero_le _
  · exact (isOptimumEquivClass_iff.mp
      (hAll (mem_implicationEquivClasses_iff.mpr ⟨hne, K, rfl⟩))).2
      (hΓ.sdiff_implicationClass_union hC hΓ' hK)

end OptimalityDecomposition

/-! ### 5. Two-Element Boundary Counterexamples (`Fin 2`) -/

section BoundaryCounterexamples

/-- **Sharpness of `∅ ∈ C` for optimum-implies-minimum**: on `Fin 2`, the closure system
`C = {Set.univ}` (`∅ ∉ C`) and two-rule base `Γ = {⟨∅, {0}⟩, ⟨∅, {1}⟩}` have nonempty conclusions
and satisfy `PaperLib.Set.IsReducedBase C Γ`, `PaperLib.Set.IsLeftOptimumBase C Γ`, and
`PaperLib.Set.IsOptimumBase C Γ`, yet `¬ PaperLib.Set.IsMinimumBase C Γ` because `{⟨∅, Set.univ⟩}`
is a single-rule implicational base of `C`. -/
theorem exists_isOptimumBase_not_isMinimumBase_of_empty_notMem_fin2 :
    ∃ (C : Set (Set (Fin 2))) (Γ : Set (Implication (Fin 2))),
      IsClosureSystem C ∧ ∅ ∉ C ∧ (∀ r ∈ Γ, r.conclusion.Nonempty) ∧
        IsReducedBase C Γ ∧ IsLeftOptimumBase C Γ ∧ IsOptimumBase C Γ ∧
        ¬ IsMinimumBase C Γ := by
  let C : Set (Set (Fin 2)) := {Set.univ}
  let Γ : Set (Implication (Fin 2)) := {⟨∅, {0}⟩, ⟨∅, {1}⟩}
  have hC : IsClosureSystem C :=
    isClosureSystem_of_finite (mem_singleton _) fun S T hS hT ↦ by
      rw [mem_singleton_iff.mp hS, mem_singleton_iff.mp hT, univ_inter]
      exact mem_singleton _
  have hempNotMem : ∅ ∉ C := fun h ↦
    absurd (Set.ext_iff.mp (mem_singleton_iff.mp h) 0) (by simp)
  have hNeConc : ∀ r ∈ Γ, r.conclusion.Nonempty := by
    rintro r (rfl | rfl)
    · exact singleton_nonempty 0
    · exact singleton_nonempty 1
  have hRuleNe : (⟨∅, {0}⟩ : Implication (Fin 2)) ≠ ⟨∅, {1}⟩ := fun h ↦ by
    have hc : ({0} : Set (Fin 2)) = {1} := congrArg Implication.conclusion h
    have h0 : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := hc ▸ mem_singleton 0
    simp at h0
  have hBase : IsImplicationalBase C Γ := by
    rw [isImplicationalBase_iff]
    ext S
    simp only [mem_baseClosedSets_iff, Γ, C, satisfiesBase_insert_iff, satisfiesBase_singleton_iff,
      Implication.satisfiedBy_iff, empty_subset, forall_const, singleton_subset_iff,
      mem_singleton_iff]
    refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun hEq ↦ ?_⟩
    · ext x
      fin_cases x <;> simp [h0, h1]
    · rw [hEq]
      exact ⟨mem_univ 0, mem_univ 1⟩
  have hLeft0 : leftSize Γ = 0 := by
    rw [leftSize_insert (by simp [hRuleNe]), leftSize_singleton, ncard_empty]
  have hRight2 : rightSize Γ = 2 := by
    rw [rightSize_insert (by simp [hRuleNe]), rightSize_singleton, ncard_singleton, ncard_singleton]
  have hTot2 : totalSize Γ = 2 := by
    rw [totalSize_eq_leftSize_add_rightSize, hLeft0, hRight2]
  have hLeftOpt : IsLeftOptimumBase C Γ :=
    isLeftOptimumBase_iff.mpr ⟨hBase, fun _ _ ↦ hLeft0 ▸ Nat.zero_le _⟩
  have hOpt : IsOptimumBase C Γ := by
    rw [isOptimumBase_iff]
    refine ⟨hBase, fun Γ' hΓ' ↦ ?_⟩
    rw [hTot2, totalSize_eq_leftSize_add_rightSize]
    suffices hR2 : 2 ≤ rightSize Γ' by omega
    have hex (x : Fin 2) : ∃ r ∈ Γ', x ∈ r.conclusion := by
      have hNot : ¬ SatisfiesBase Γ' ({x}ᶜ) := fun hSat ↦
        absurd (Set.ext_iff.mp (mem_singleton_iff.mp (hΓ'.mem_iff_satisfiesBase.mpr hSat)) x)
          (by simp)
      rw [satisfiesBase_iff] at hNot
      push Not at hNot
      obtain ⟨r, hr, hNotR⟩ := hNot
      rw [Implication.satisfiedBy_iff] at hNotR
      push Not at hNotR
      obtain ⟨y, hyc, hyCompl⟩ := not_subset.mp hNotR.2
      rw [mem_compl_iff, mem_singleton_iff, not_not] at hyCompl
      exact ⟨r, hr, hyCompl ▸ hyc⟩
    obtain ⟨r₀, hr₀, h0in⟩ := hex 0
    obtain ⟨r₁, hr₁, h1in⟩ := hex 1
    by_cases hEq : r₀ = r₁
    · subst hEq
      have hSub : ({0, 1} : Set (Fin 2)) ⊆ r₀.conclusion :=
        pair_subset h0in h1in
      have hCard : 2 ≤ r₀.conclusion.ncard :=
        calc
          2 = ({0, 1} : Set (Fin 2)).ncard := (ncard_pair (by decide)).symm
          _ ≤ r₀.conclusion.ncard := ncard_le_ncard hSub
      exact hCard.trans (rightSize_singleton r₀ ▸ rightSize_mono (singleton_subset_iff.mpr hr₀))
    · have hpair : rightSize {r₀, r₁} ≤ rightSize Γ' :=
        rightSize_mono (pair_subset hr₀ hr₁)
      rw [rightSize_insert (by simp [hEq]), rightSize_singleton] at hpair
      have hc₀Ne : r₀.conclusion.Nonempty := ⟨0, h0in⟩
      have hc₁Ne : r₁.conclusion.Nonempty := ⟨1, h1in⟩
      have hc₀Pos : 1 ≤ r₀.conclusion.ncard := Nat.succ_le_of_lt hc₀Ne.ncard_pos
      have hc₁Pos : 1 ≤ r₁.conclusion.ncard := Nat.succ_le_of_lt hc₁Ne.ncard_pos
      omega
  have hNotMin : ¬ IsMinimumBase C Γ := by
    intro hMin
    let Γ₁ : Set (Implication (Fin 2)) := {⟨∅, Set.univ⟩}
    have hBase₁ : IsImplicationalBase C Γ₁ := by
      rw [isImplicationalBase_iff]
      ext S
      simp [Γ₁, C, univ_subset_iff]
    have hle := (isMinimumBase_iff.mp hMin).2 hBase₁
    rw [ncard_pair hRuleNe, ncard_singleton] at hle
    omega
  exact ⟨C, Γ, hC, hempNotMem, hNeConc, hOpt.isReducedBase, hLeftOpt, hOpt, hNotMin⟩

/-- **Sharpness of `⟨∅, ∅⟩ ∉ Γ` for optimum-implies-minimum**: on `Fin 2`, the convex geometry
`C = {∅, {0}, Set.univ}` and two-rule base `Γ = {⟨{1}, {0}⟩, ⟨∅, ∅⟩}` satisfy
`Set.IsConvexGeometryFamily C`, `⟨∅, ∅⟩ ∈ Γ`, `PaperLib.Set.IsLeftOptimumBase C Γ`,
`PaperLib.Set.IsRightOptimumBase C Γ`, and `PaperLib.Set.IsOptimumBase C Γ`, yet
`¬ PaperLib.Set.IsMinimumBase C Γ` because `{⟨{1}, {0}⟩}` is a single-rule implicational base of
`C`. -/
theorem exists_convexGeometry_emptyImp_isOptimumBase_not_isMinimumBase_fin2 :
    ∃ (C : Set (Set (Fin 2))) (Γ : Set (Implication (Fin 2))),
      IsConvexGeometryFamily C ∧ (⟨∅, ∅⟩ : Implication (Fin 2)) ∈ Γ ∧
        IsLeftOptimumBase C Γ ∧ IsRightOptimumBase C Γ ∧ IsOptimumBase C Γ ∧
        ¬ IsMinimumBase C Γ := by
  let C : Set (Set (Fin 2)) := {∅, {0}, Set.univ}
  let Γ : Set (Implication (Fin 2)) := {⟨{1}, {0}⟩, ⟨∅, ∅⟩}
  have hC : IsClosureSystem C := by
    refine isClosureSystem_of_finite (Or.inr (Or.inr rfl)) fun S T hS hT ↦ ?_
    have hsub : S ⊆ T ∨ T ⊆ S := by
      rcases hS with rfl | rfl | rfl <;> rcases hT with rfl | rfl | rfl
      all_goals
        first
        | exact Or.inl (empty_subset _)
        | exact Or.inr (empty_subset _)
        | exact Or.inl (subset_univ _)
        | exact Or.inr (subset_univ _)
        | exact Or.inl Subset.rfl
    rcases hsub with h | h
    · rwa [inter_eq_self_of_subset_left h]
    · rwa [inter_eq_self_of_subset_right h]
  have hCG : IsConvexGeometryFamily C := by
    rw [isConvexGeometryFamily_iff_shelling]
    refine ⟨hC, Or.inl rfl, fun K hK hKss ↦ ?_⟩
    rcases hK with rfl | rfl | rfl
    · refine ⟨0, notMem_empty 0, ?_⟩
      rw [insert_empty_eq]
      exact Or.inr (Or.inl rfl)
    · refine ⟨1, by simp, ?_⟩
      have hU : insert (1 : Fin 2) ({0} : Set (Fin 2)) = Set.univ := by
        ext x
        fin_cases x <;> simp
      rw [hU]
      exact Or.inr (Or.inr rfl)
    · exact (hKss.ne rfl).elim
  have hMemC : ∀ {S : Set (Fin 2)}, S ∈ C ↔ ((1 : Fin 2) ∈ S → (0 : Fin 2) ∈ S) := by
    intro S
    refine ⟨by rintro (rfl | rfl | rfl) <;> simp, fun h10 ↦ ?_⟩
    by_cases h1 : (1 : Fin 2) ∈ S
    · exact Or.inr (Or.inr (eq_univ_of_forall fun x ↦ by fin_cases x <;> simp [h10 h1, h1]))
    · by_cases h0 : (0 : Fin 2) ∈ S
      · exact Or.inr (Or.inl (ext fun x ↦ by fin_cases x <;> simp [h0, h1]))
      · exact Or.inl (ext fun x ↦ by fin_cases x <;> simp [h0, h1])
  have hBase₀ : IsImplicationalBase C {⟨{1}, {0}⟩} := by
    rw [isImplicationalBase_iff]
    ext S
    simp only [mem_baseClosedSets_iff, satisfiesBase_singleton_iff, Implication.satisfiedBy_iff,
      singleton_subset_iff, hMemC]
  have hBase : IsImplicationalBase C Γ := by
    rw [isImplicationalBase_iff]
    ext S
    simp only [mem_baseClosedSets_iff, Γ, satisfiesBase_insert_iff, satisfiesBase_singleton_iff,
      Implication.satisfiedBy_iff, singleton_subset_iff, imp_self, and_true, hMemC]
  have hRuleNe : (⟨{1}, {0}⟩ : Implication (Fin 2)) ≠ ⟨∅, ∅⟩ := fun h ↦ by
    have hp : ({1} : Set (Fin 2)) = ∅ := congrArg Implication.premise h
    have h1 : (1 : Fin 2) ∈ (∅ : Set (Fin 2)) := hp ▸ mem_singleton 1
    simp at h1
  have hLeft1 : leftSize Γ = 1 := by
    rw [leftSize_insert (by simp [hRuleNe]), leftSize_singleton, ncard_singleton, ncard_empty]
  have hRight1 : rightSize Γ = 1 := by
    rw [rightSize_insert (by simp [hRuleNe]), rightSize_singleton, ncard_singleton, ncard_empty]
  have hLower : ∀ {Γ' : Set (Implication (Fin 2))}, IsImplicationalBase C Γ' →
      1 ≤ leftSize Γ' ∧ 1 ≤ rightSize Γ' := by
    intro Γ' hΓ'
    have hNot1 : ¬ SatisfiesBase Γ' {1} := by
      rw [← hΓ'.mem_iff_satisfiesBase, hMemC]
      simp
    rw [satisfiesBase_iff] at hNot1
    push Not at hNot1
    obtain ⟨r, hr, hNotR⟩ := hNot1
    rw [Implication.satisfiedBy_iff] at hNotR
    push Not at hNotR
    obtain ⟨-, hc⟩ := hNotR
    have hSatEmpty : SatisfiesBase Γ' ∅ := hΓ'.mem_iff_satisfiesBase.mp (Or.inl rfl)
    have hpNe : r.premise.Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦
      hc ((hSatEmpty hr h0.subset).trans (empty_subset _))
    have hcNe : r.conclusion.Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦
      hc (h0.symm ▸ empty_subset _)
    exact ⟨(Nat.succ_le_of_lt hpNe.ncard_pos).trans
        (leftSize_singleton r ▸ leftSize_mono (singleton_subset_iff.mpr hr)),
      (Nat.succ_le_of_lt hcNe.ncard_pos).trans
        (rightSize_singleton r ▸ rightSize_mono (singleton_subset_iff.mpr hr))⟩
  have hLeftOpt : IsLeftOptimumBase C Γ :=
    isLeftOptimumBase_iff.mpr ⟨hBase, fun _ hΓ' ↦ hLeft1 ▸ (hLower hΓ').1⟩
  have hRightOpt : IsRightOptimumBase C Γ :=
    isRightOptimumBase_iff.mpr ⟨hBase, fun _ hΓ' ↦ hRight1 ▸ (hLower hΓ').2⟩
  have hOpt : IsOptimumBase C Γ :=
    isOptimumBase_of_isLeftOptimumBase_of_isRightOptimumBase hLeftOpt hRightOpt
  have hNotMin : ¬ IsMinimumBase C Γ := by
    intro hMin
    have hle := (isMinimumBase_iff.mp hMin).2 hBase₀
    rw [ncard_pair hRuleNe, ncard_singleton] at hle
    omega
  exact ⟨C, Γ, hCG, Or.inr (mem_singleton _), hLeftOpt, hRightOpt, hOpt, hNotMin⟩

end BoundaryCounterexamples

end PaperLib.Set
