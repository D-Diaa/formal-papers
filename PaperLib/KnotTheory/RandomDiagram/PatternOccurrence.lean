module

public import PaperLib.KnotTheory.RandomDiagram.Ensembles

/-!
# Two-Leg Tangle Occurrences, Rigidity, Asymmetric Trefoil Witness, and Greedy Separation

This module develops the pattern-occurrence infrastructure for Chapman's pattern theorem on
`TauCeti.PDCode`:
* embeddings `PatternOccurrence P rP D rD` of `(P, rP)^\circ` into `(D, rD)` avoiding the host root
  crossing, occurrence counts `occurrenceCount`, transport along `IsRootedDiagramIso`, and descent
  to `ChapmanDiagram.occurrenceCount`;
* connected-tangle rigidity (`PatternOccurrence.eq_of_halfEdgeMap_eq`) and the bound
  `P.occurrenceCount rP D rD ≤ 4 * n` (`\label{prop:rd-pattern-sharpness}`(1));
* two-leg primality (`IsTwoLegPrime`), tangle asymmetry (`IsTangleAsymmetric`), and Chapman
  admissibility (`IsChapmanAdmissible`, `\label{def:rd-pattern-occurrence}`);
* the explicit asymmetric `3`-crossing trefoil witness `trefoilAsymPattern` (`trefoilAsymRoot = 0`)
  satisfying `IsChapmanAdmissible` for `.gen` and `.red` (`\label{cor:rd-trefoil-pattern}`);
* distance-`3` separation (`PatternOccurrence.AreDistanceThreeSeparated`) and greedy extraction
  (`\label{prop:rd-greedy-separated}`).

## Main declarations

* `TauCeti.PDCode.PatternOccurrence`, `TauCeti.PDCode.PatternOccurrence.halfEdgeMap`,
  `TauCeti.PDCode.PatternOccurrence.carrier`, `TauCeti.PDCode.occurrenceCount`,
  `TauCeti.PDCode.IsRootedDiagramIso.patternOccurrenceEquiv`,
  `TauCeti.PDCode.ChapmanDiagram.occurrenceCount`.
* `TauCeti.PDCode.PatternOccurrence.eq_of_halfEdgeMap_eq`,
  `TauCeti.PDCode.occurrenceCount_le_four_mul`,
  `TauCeti.PDCode.ChapmanDiagram.occurrenceCount_le_four_mul`.
* `TauCeti.PDCode.IsTwoLegPrime`, `TauCeti.PDCode.tangleMap`,
  `TauCeti.PDCode.IsTangleAsymmetric`, `TauCeti.PDCode.IsChapmanAdmissible`.
* `TauCeti.PDCode.trefoilAsymPattern`, `TauCeti.PDCode.trefoilAsymRoot`,
  `TauCeti.PDCode.trefoilAsymPattern_isChapmanAdmissible`.
* `TauCeti.PDCode.PatternOccurrence.AreDistanceThreeSeparated`,
  `TauCeti.PDCode.exists_separated_patternOccurrences`.
-/

public section

open scoped Finset

namespace TauCeti

open Equiv Equiv.Perm

namespace PDCode

section PatternOccurrenceDef

variable {k n : ℕ}

/-- An occurrence of the opened two-leg tangle `(P, rP)^\circ` inside a rooted host diagram
`(D, rD)` (`\label{def:rd-pattern-occurrence}`): an injective crossing embedding `crossingMap` with
cyclic port shifts `slotShift` preserving over/under signs and all internal arc pairings while
avoiding the host root crossing `D.crossingIndex rD`. -/
@[ext]
structure PatternOccurrence {k n : ℕ} (P : PDCode k) (rP : Fin (4 * k))
    (D : PDCode n) (rD : Fin (4 * n)) where
  /-- Injective map of pattern crossings into host crossings. -/
  crossingMap : Fin k ↪ Fin n
  /-- Cyclic counterclockwise slot shift at each embedded pattern crossing. -/
  slotShift : Fin k → Fin 4
  /-- Preservation of over/under half-edge signs at every embedded slot. -/
  over_pres : ∀ (i : Fin k) (s : Fin 4),
    D.halfEdgeIsOver (D.crossing (crossingMap i) (s + slotShift i)) =
      P.halfEdgeIsOver (P.crossing i s)
  /-- Preservation of every internal arc pairing outside `{rP, P.edgePair.val rP}`. -/
  internal_edge : ∀ h : Fin (4 * k), h ≠ rP → h ≠ P.edgePair.val rP →
    D.edgePair.val (D.crossing (crossingMap (P.crossingIndex h))
      (P.slotIndex h + slotShift (P.crossingIndex h))) =
      D.crossing (crossingMap (P.crossingIndex (P.edgePair.val h)))
        (P.slotIndex (P.edgePair.val h) + slotShift (P.crossingIndex (P.edgePair.val h)))
  /-- The host root crossing `D.crossingIndex rD` does not lie in the image of `crossingMap`. -/
  root_not_mem : ∀ i : Fin k, D.crossingIndex rD ≠ crossingMap i

namespace PatternOccurrence

variable {P : PDCode k} {rP : Fin (4 * k)} {D : PDCode n} {rD : Fin (4 * n)}

/-- Induced half-edge embedding `ι : Fin (4 * k) → Fin (4 * n)` of a pattern occurrence. -/
def halfEdgeMap (ι : PatternOccurrence P rP D rD) (h : Fin (4 * k)) : Fin (4 * n) :=
  D.crossing (ι.crossingMap (P.crossingIndex h)) (P.slotIndex h + ι.slotShift (P.crossingIndex h))

/-- Definitional unfolding of `TauCeti.PDCode.PatternOccurrence.halfEdgeMap`. -/
theorem halfEdgeMap_def (ι : PatternOccurrence P rP D rD) (h : Fin (4 * k)) :
    ι.halfEdgeMap h =
      D.crossing (ι.crossingMap (P.crossingIndex h))
        (P.slotIndex h + ι.slotShift (P.crossingIndex h)) := (rfl)

/-- Finite set of host crossings occupied by a pattern occurrence `ι`. -/
def carrier (ι : PatternOccurrence P rP D rD) : Finset (Fin n) :=
  Finset.univ.map ι.crossingMap

/-- Definitional unfolding of `TauCeti.PDCode.PatternOccurrence.carrier`. -/
theorem carrier_def (ι : PatternOccurrence P rP D rD) :
    ι.carrier = Finset.univ.map ι.crossingMap := (rfl)

@[grind =]
theorem halfEdgeMap_crossing (ι : PatternOccurrence P rP D rD) (i : Fin k) (s : Fin 4) :
    ι.halfEdgeMap (P.crossing i s) = D.crossing (ι.crossingMap i) (s + ι.slotShift i) := by
  rw [halfEdgeMap_def, P.crossingIndex_crossing, P.slotIndex_crossing]

@[simp, grind =]
theorem halfEdgeMap_halfEdge_crossingSlotEquiv (ι : PatternOccurrence P rP D rD)
    (i : Fin k) (s : Fin 4) :
    ι.halfEdgeMap (P.halfEdge (crossingSlotEquiv k (i, s))) =
      D.halfEdge (crossingSlotEquiv n (ι.crossingMap i, s + ι.slotShift i)) := by
  rw [← crossing_apply, ← crossing_apply, ι.halfEdgeMap_crossing]

@[simp, grind =]
theorem crossingIndex_halfEdgeMap (ι : PatternOccurrence P rP D rD) (h : Fin (4 * k)) :
    D.crossingIndex (ι.halfEdgeMap h) = ι.crossingMap (P.crossingIndex h) := by
  rw [halfEdgeMap_def, D.crossingIndex_crossing]

@[simp, grind =]
theorem slotIndex_halfEdgeMap (ι : PatternOccurrence P rP D rD) (h : Fin (4 * k)) :
    D.slotIndex (ι.halfEdgeMap h) = P.slotIndex h + ι.slotShift (P.crossingIndex h) := by
  rw [halfEdgeMap_def, D.slotIndex_crossing]

/-- The induced half-edge map `ι.halfEdgeMap` is injective. -/
theorem halfEdgeMap_injective (ι : PatternOccurrence P rP D rD) :
    Function.Injective ι.halfEdgeMap := by
  intro x y hxy
  have hcr : P.crossingIndex x = P.crossingIndex y := by
    have := congrArg D.crossingIndex hxy
    simp only [crossingIndex_halfEdgeMap] at this
    exact ι.crossingMap.injective this
  have hsl : P.slotIndex x = P.slotIndex y := by
    have := congrArg D.slotIndex hxy
    simp only [slotIndex_halfEdgeMap, hcr] at this
    exact add_right_cancel this
  rw [← P.crossing_crossingIndex_slotIndex x, ← P.crossing_crossingIndex_slotIndex y, hcr, hsl]

@[simp, grind =]
theorem halfEdgeMap_crossingRotation (ι : PatternOccurrence P rP D rD) (h : Fin (4 * k)) :
    ι.halfEdgeMap (P.crossingRotation h) = D.crossingRotation (ι.halfEdgeMap h) := by
  rw [halfEdgeMap_def, P.crossingIndex_crossingRotation, P.slotIndex_crossingRotation,
    halfEdgeMap_def, D.crossingRotation_apply_crossing]
  congr 1
  exact (show ∀ a b : Fin 4, a + 1 + b = a + b + 1 by decide) _ _

@[simp, grind =]
theorem halfEdgeMap_over (ι : PatternOccurrence P rP D rD) (h : Fin (4 * k)) :
    D.halfEdgeIsOver (ι.halfEdgeMap h) = P.halfEdgeIsOver h := by
  conv_lhs => rw [← P.crossing_crossingIndex_slotIndex h, ι.halfEdgeMap_crossing]
  conv_rhs => rw [← P.crossing_crossingIndex_slotIndex h]
  exact ι.over_pres (P.crossingIndex h) (P.slotIndex h)

/-- `ι.halfEdgeMap` commutes with `edgePair` on every internal half-edge `h ∉ {rP, α_P(rP)}`. -/
theorem halfEdgeMap_internal_edge (ι : PatternOccurrence P rP D rD) {h : Fin (4 * k)}
    (hr : h ≠ rP) (hre : h ≠ P.edgePair.val rP) :
    D.edgePair.val (ι.halfEdgeMap h) = ι.halfEdgeMap (P.edgePair.val h) :=
  ι.internal_edge h hr hre

/-- Every embedded half-edge avoids the host root `rD`. -/
theorem halfEdgeMap_ne_root (ι : PatternOccurrence P rP D rD) (h : Fin (4 * k)) :
    ι.halfEdgeMap h ≠ rD := by
  intro heq
  have hcr := congrArg D.crossingIndex heq
  rw [crossingIndex_halfEdgeMap] at hcr
  exact ι.root_not_mem (P.crossingIndex h) hcr.symm

@[simp, grind =]
theorem mem_carrier_iff (ι : PatternOccurrence P rP D rD) {v : Fin n} :
    v ∈ ι.carrier ↔ ∃ i : Fin k, ι.crossingMap i = v := by
  simp [carrier_def]

@[simp]
theorem card_carrier (ι : PatternOccurrence P rP D rD) :
    ι.carrier.card = k := by
  simp [carrier_def]

/-- The host root crossing does not belong to `ι.carrier`. -/
theorem crossingIndex_root_not_mem_carrier (ι : PatternOccurrence P rP D rD) :
    D.crossingIndex rD ∉ ι.carrier := by
  rw [mem_carrier_iff]
  rintro ⟨i, hi⟩
  exact ι.root_not_mem i hi.symm

/-- A host half-edge lies in the range of `ι.halfEdgeMap` iff its crossing lies in `ι.carrier`. -/
@[grind =]
theorem mem_range_halfEdgeMap_iff (ι : PatternOccurrence P rP D rD) {x : Fin (4 * n)} :
    x ∈ Set.range ι.halfEdgeMap ↔ D.crossingIndex x ∈ ι.carrier := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ι.mem_carrier_iff.mpr ⟨P.crossingIndex h, by simp⟩
  · intro hx
    obtain ⟨i, hi⟩ := ι.mem_carrier_iff.mp hx
    refine ⟨P.crossing i (D.slotIndex x - ι.slotShift i), ?_⟩
    rw [ι.halfEdgeMap_crossing, sub_add_cancel, hi, D.crossing_crossingIndex_slotIndex]

/-- On a connected host diagram `D`, the external partner of the incoming boundary leg
`ι.halfEdgeMap rP` lies outside `ι.carrier`. -/
theorem crossingIndex_edgePair_halfEdgeMap_root_not_mem_carrier
    (ι : PatternOccurrence P rP D rD) (hconn : D.toPermutationTriple.IsConnected) :
    D.crossingIndex (D.edgePair.val (ι.halfEdgeMap rP)) ∉ ι.carrier := by
  intro hmem
  have hmem_pair : D.crossingIndex (D.edgePair.val (ι.halfEdgeMap (P.edgePair.val rP))) ∈
      ι.carrier := by
    by_contra hnot
    obtain ⟨h0, hh0⟩ := ι.mem_range_halfEdgeMap_iff.mpr hmem
    have h0_ne_rP : h0 ≠ rP := fun heq ↦ D.edgePair.apply_ne _ (heq ▸ hh0).symm
    have h0_eq : h0 = P.edgePair.val rP := by
      by_contra h0_ne
      have hint := ι.halfEdgeMap_internal_edge h0_ne_rP h0_ne
      rw [hh0, D.edgePair.apply_apply] at hint
      exact h0_ne (by rw [← ι.halfEdgeMap_injective hint.symm, P.edgePair.apply_apply])
    rw [h0_eq] at hh0
    have hback := congrArg D.edgePair.val hh0
    rw [D.edgePair.apply_apply] at hback
    exact hnot (by rw [hback, crossingIndex_halfEdgeMap]; exact ι.mem_carrier_iff.mpr ⟨_, rfl⟩)
  have hcut_empty : D.cutBoundary ι.carrier = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_cutBoundary] at hx
    obtain ⟨h, rfl⟩ := ι.mem_range_halfEdgeMap_iff.mpr hx.1
    by_cases hr : h = rP
    · exact hx.2 (hr ▸ hmem)
    by_cases hre : h = P.edgePair.val rP
    · exact hx.2 (hre ▸ hmem_pair)
    apply hx.2
    rw [ι.halfEdgeMap_internal_edge hr hre, crossingIndex_halfEdgeMap]
    exact ι.mem_carrier_iff.mpr ⟨_, rfl⟩
  have hne : ι.carrier.Nonempty := ⟨ι.crossingMap (P.crossingIndex rP),
    ι.mem_carrier_iff.mpr ⟨_, rfl⟩⟩
  have hnot_univ : ι.carrier ≠ Finset.univ := fun hu ↦
    ι.crossingIndex_root_not_mem_carrier (hu ▸ Finset.mem_univ _)
  have h2 := D.two_le_card_cutBoundary hconn hne hnot_univ
  rw [hcut_empty, Finset.card_empty] at h2
  omega

/-- On a connected host diagram `D`, the external partner of the outgoing boundary leg
`ι.halfEdgeMap (P.edgePair.val rP)` lies outside `ι.carrier`. -/
theorem crossingIndex_edgePair_halfEdgeMap_edgePair_root_not_mem_carrier
    (ι : PatternOccurrence P rP D rD) (hconn : D.toPermutationTriple.IsConnected) :
    D.crossingIndex (D.edgePair.val (ι.halfEdgeMap (P.edgePair.val rP))) ∉ ι.carrier := by
  intro hmem
  have hroot_out := ι.crossingIndex_edgePair_halfEdgeMap_root_not_mem_carrier hconn
  obtain ⟨h0, hh0⟩ := ι.mem_range_halfEdgeMap_iff.mpr hmem
  have h0_ne_rPe : h0 ≠ P.edgePair.val rP := fun heq ↦ D.edgePair.apply_ne _ (heq ▸ hh0).symm
  by_cases h0_rP : h0 = rP
  · rw [h0_rP] at hh0
    have hback := congrArg D.edgePair.val hh0
    rw [D.edgePair.apply_apply] at hback
    exact hroot_out (by rw [hback, crossingIndex_halfEdgeMap]; exact ι.mem_carrier_iff.mpr ⟨_, rfl⟩)
  · have hint := ι.halfEdgeMap_internal_edge h0_rP h0_ne_rPe
    rw [hh0, D.edgePair.apply_apply] at hint
    have := congrArg P.edgePair.val (ι.halfEdgeMap_injective hint.symm)
    rw [P.edgePair.apply_apply, P.edgePair.apply_apply] at this
    exact h0_rP this

/-- Finiteness of `PatternOccurrence P rP D rD`. -/
noncomputable instance instFintypePatternOccurrence :
    Fintype (PatternOccurrence P rP D rD) := by
  classical
  exact Fintype.ofInjective (fun ι : PatternOccurrence P rP D rD ↦ (ι.crossingMap, ι.slotShift))
    fun _ _ h ↦ by simp only [Prod.mk.injEq] at h; exact PatternOccurrence.ext h.1 h.2

/-- Classical decidable equality on `PatternOccurrence P rP D rD`. -/
noncomputable instance instDecidableEqPatternOccurrence :
    DecidableEq (PatternOccurrence P rP D rD) := Classical.decEq _

end PatternOccurrence

/-- Number `ν_P(D, rD)` of occurrences of `(P, rP)^\circ` in `(D, rD)`. -/
noncomputable def occurrenceCount (P : PDCode k) (rP : Fin (4 * k))
    (D : PDCode n) (rD : Fin (4 * n)) : ℕ :=
  Fintype.card (PatternOccurrence P rP D rD)

/-- Definitional unfolding of `TauCeti.PDCode.occurrenceCount`. -/
theorem occurrenceCount_def (P : PDCode k) (rP : Fin (4 * k))
    (D : PDCode n) (rD : Fin (4 * n)) :
    P.occurrenceCount rP D rD = Fintype.card (PatternOccurrence P rP D rD) := (rfl)

/-- Transport of a pattern occurrence along a rooted diagram isomorphism
`ψ : (D₁, r₁) ⟶ (D₂, r₂)`. -/
noncomputable def IsRootedDiagramIso.mapPatternOccurrence
    {P : PDCode k} {rP : Fin (4 * k)} {D₁ D₂ : PDCode n} {r₁ r₂ : Fin (4 * n)}
    {ψ : Perm (Fin (4 * n))} (hψ : IsRootedDiagramIso D₁ r₁ D₂ r₂ ψ)
    (ι : PatternOccurrence P rP D₁ r₁) : PatternOccurrence P rP D₂ r₂ :=
  have hiso : D₁.IsDiagramIso D₂ ψ := (isRootedDiagramIso_iff.mp hψ).1
  have hroot : ψ r₁ = r₂ := (isRootedDiagramIso_iff.mp hψ).2
  { crossingMap := ι.crossingMap.trans hiso.crossingPerm.toEmbedding
    slotShift := fun i ↦ ι.slotShift i + hiso.slotShift (ι.crossingMap i)
    over_pres := fun i s ↦ by
      have hcr : D₂.crossing (hiso.crossingPerm (ι.crossingMap i))
          (s + (ι.slotShift i + hiso.slotShift (ι.crossingMap i))) =
          ψ (D₁.crossing (ι.crossingMap i) (s + ι.slotShift i)) := by
        rw [hiso.apply_crossing, add_assoc]
      have hover := (isDiagramIso_iff.mp hiso).2.2.1
      simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, hcr, hover]
      exact ι.over_pres i s
    internal_edge := fun h hr hre ↦ by
      have hmap (z : Fin (4 * k)) :
          D₂.crossing (hiso.crossingPerm (ι.crossingMap (P.crossingIndex z)))
            (P.slotIndex z + (ι.slotShift (P.crossingIndex z) +
              hiso.slotShift (ι.crossingMap (P.crossingIndex z)))) =
          ψ (ι.halfEdgeMap z) := by
        rw [PatternOccurrence.halfEdgeMap_def, hiso.apply_crossing, add_assoc]
      have hedge := (isDiagramIso_iff.mp hiso).2.1
      simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, hmap]
      rw [← hedge, ι.halfEdgeMap_internal_edge hr hre]
    root_not_mem := fun i heq ↦ by
      simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply] at heq
      have hcr : D₂.crossingIndex r₂ = hiso.crossingPerm (D₁.crossingIndex r₁) := by
        calc
          D₂.crossingIndex r₂ = D₂.crossingIndex (ψ r₁) := by rw [hroot]
          _ = D₂.crossingIndex (ψ (D₁.crossing (D₁.crossingIndex r₁) (D₁.slotIndex r₁))) := by
                rw [D₁.crossing_crossingIndex_slotIndex]
          _ = hiso.crossingPerm (D₁.crossingIndex r₁) := by
                rw [hiso.apply_crossing, D₂.crossingIndex_crossing]
      rw [hcr] at heq
      exact ι.root_not_mem i (hiso.crossingPerm.injective heq) }

@[simp]
theorem IsRootedDiagramIso.halfEdgeMap_mapPatternOccurrence
    {P : PDCode k} {rP : Fin (4 * k)} {D₁ D₂ : PDCode n} {r₁ r₂ : Fin (4 * n)}
    {ψ : Perm (Fin (4 * n))} (hψ : IsRootedDiagramIso D₁ r₁ D₂ r₂ ψ)
    (ι : PatternOccurrence P rP D₁ r₁) (h : Fin (4 * k)) :
    (hψ.mapPatternOccurrence ι).halfEdgeMap h = ψ (ι.halfEdgeMap h) := by
  have hiso : D₁.IsDiagramIso D₂ ψ := (isRootedDiagramIso_iff.mp hψ).1
  rw [PatternOccurrence.halfEdgeMap_def, PatternOccurrence.halfEdgeMap_def]
  simp only [mapPatternOccurrence, Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
  rw [hiso.apply_crossing, add_assoc]

/-- Bijection `PatternOccurrence P rP D₁ r₁ ≃ PatternOccurrence P rP D₂ r₂` induced by a rooted
diagram isomorphism `ψ : (D₁, r₁) ⟶ (D₂, r₂)`. -/
noncomputable def IsRootedDiagramIso.patternOccurrenceEquiv
    {P : PDCode k} {rP : Fin (4 * k)} {D₁ D₂ : PDCode n} {r₁ r₂ : Fin (4 * n)}
    {ψ : Perm (Fin (4 * n))} (hψ : IsRootedDiagramIso D₁ r₁ D₂ r₂ ψ) :
    PatternOccurrence P rP D₁ r₁ ≃ PatternOccurrence P rP D₂ r₂ :=
  have hiso : D₁.IsDiagramIso D₂ ψ := (isRootedDiagramIso_iff.mp hψ).1
  have hroot : ψ r₁ = r₂ := (isRootedDiagramIso_iff.mp hψ).2
  have hψ' : IsRootedDiagramIso D₂ r₂ D₁ r₁ ψ⁻¹ :=
    isRootedDiagramIso_iff.mpr ⟨hiso.symm, by simp [← hroot]⟩
  { toFun := hψ.mapPatternOccurrence
    invFun := hψ'.mapPatternOccurrence
    left_inv := fun ι ↦ by
      have hall (i : Fin k) :
          (hψ'.mapPatternOccurrence (hψ.mapPatternOccurrence ι)).halfEdgeMap (P.crossing i 0) =
            ι.halfEdgeMap (P.crossing i 0) := by
        rw [hψ'.halfEdgeMap_mapPatternOccurrence, hψ.halfEdgeMap_mapPatternOccurrence]
        simp
      exact PatternOccurrence.ext
        (Function.Embedding.ext fun i ↦ by
          simpa [PatternOccurrence.halfEdgeMap_crossing, D₁.crossingIndex_crossing] using
            congrArg D₁.crossingIndex (hall i))
        (funext fun i ↦ by
          simpa [PatternOccurrence.halfEdgeMap_crossing, D₁.slotIndex_crossing] using
            congrArg D₁.slotIndex (hall i))
    right_inv := fun ι ↦ by
      have hall (i : Fin k) :
          (hψ.mapPatternOccurrence (hψ'.mapPatternOccurrence ι)).halfEdgeMap (P.crossing i 0) =
            ι.halfEdgeMap (P.crossing i 0) := by
        rw [hψ.halfEdgeMap_mapPatternOccurrence, hψ'.halfEdgeMap_mapPatternOccurrence]
        simp
      exact PatternOccurrence.ext
        (Function.Embedding.ext fun i ↦ by
          simpa [PatternOccurrence.halfEdgeMap_crossing, D₂.crossingIndex_crossing] using
            congrArg D₂.crossingIndex (hall i))
        (funext fun i ↦ by
          simpa [PatternOccurrence.halfEdgeMap_crossing, D₂.slotIndex_crossing] using
            congrArg D₂.slotIndex (hall i)) }

/-- Rooted diagram isomorphisms preserve pattern occurrence counts. -/
theorem IsRootedDiagramIso.occurrenceCount_eq
    {P : PDCode k} {rP : Fin (4 * k)} {D₁ D₂ : PDCode n} {r₁ r₂ : Fin (4 * n)}
    {ψ : Perm (Fin (4 * n))} (hψ : IsRootedDiagramIso D₁ r₁ D₂ r₂ ψ) :
    P.occurrenceCount rP D₁ r₁ = P.occurrenceCount rP D₂ r₂ :=
  Fintype.card_congr hψ.patternOccurrenceEquiv

/-- Occurrence count `ν_P([D])` descended to rooted isomorphism classes `ChapmanDiagram mode n`. -/
noncomputable def ChapmanDiagram.occurrenceCount {mode : DiagramMode}
    (P : PDCode k) (rP : Fin (4 * k)) (C : ChapmanDiagram mode n) : ℕ :=
  Quotient.liftOn C (fun x ↦ P.occurrenceCount rP x.1.1 x.1.2) fun _ _ hxy ↦ by
    obtain ⟨_, hψ⟩ := rootedIso_iff.mp hxy
    exact hψ.occurrenceCount_eq

@[simp]
theorem ChapmanDiagram.occurrenceCount_toChapmanDiagram {mode : DiagramMode}
    (P : PDCode k) (rP : Fin (4 * k)) (x : LabelledRootedDiagram mode n) :
    ChapmanDiagram.occurrenceCount P rP (toChapmanDiagram mode n x) =
      P.occurrenceCount rP x.1.1 x.1.2 := by
  simp [ChapmanDiagram.occurrenceCount, toChapmanDiagram_def]

end PatternOccurrenceDef

section RigidityAndBound

variable {k n : ℕ}

/-- **Connected-tangle occurrence rigidity (`\label{prop:rd-pattern-sharpness}`(1))**: if `P` is
connected, any two occurrences of `(P, rP)^\circ` in `(D, rD)` agreeing on a single half-edge `h₀`
are equal. -/
theorem PatternOccurrence.eq_of_halfEdgeMap_eq {P : PDCode k} {rP : Fin (4 * k)}
    {D : PDCode n} {rD : Fin (4 * n)} (hconn : P.toPermutationTriple.IsConnected)
    {ι₁ ι₂ : PatternOccurrence P rP D rD} {h₀ : Fin (4 * k)}
    (hh₀ : ι₁.halfEdgeMap h₀ = ι₂.halfEdgeMap h₀) : ι₁ = ι₂ := by
  set α' : Perm (Fin (4 * k)) := P.edgePair.val * Equiv.swap rP (P.edgePair.val rP)
  set H := Subgroup.closure ({P.crossingRotation, α'} : Set (Perm (Fin (4 * k))))
  have hpre : MulAction.IsPretransitive H (Fin (4 * k)) := P.isPretransitive_deleteEdge hconn rP
  let S : Set (Fin (4 * k)) := {h | ι₁.halfEdgeMap h = ι₂.halfEdgeMap h}
  have hrot : ∀ h ∈ S, P.crossingRotation h ∈ S := fun h hh ↦ by
    change ι₁.halfEdgeMap (P.crossingRotation h) = ι₂.halfEdgeMap (P.crossingRotation h)
    rw [ι₁.halfEdgeMap_crossingRotation, ι₂.halfEdgeMap_crossingRotation, hh]
  have hrot_inv : ∀ h ∈ S, P.crossingRotation⁻¹ h ∈ S := fun h hh ↦ by
    change ι₁.halfEdgeMap (P.crossingRotation⁻¹ h) = ι₂.halfEdgeMap (P.crossingRotation⁻¹ h)
    apply D.crossingRotation.injective
    rw [← ι₁.halfEdgeMap_crossingRotation, ← ι₂.halfEdgeMap_crossingRotation]
    have hinv : P.crossingRotation (P.crossingRotation⁻¹ h) = h := by simp
    rw [hinv]; exact hh
  have hα' : ∀ h ∈ S, α' h ∈ S := fun h hh ↦ by
    change ι₁.halfEdgeMap (α' h) = ι₂.halfEdgeMap (α' h)
    by_cases hr : h = rP
    · rw [hr, show α' rP = rP by simp [α', Perm.mul_apply]]; exact hr ▸ hh
    by_cases hre : h = P.edgePair.val rP
    · rw [hre, show α' (P.edgePair.val rP) = P.edgePair.val rP by simp [α', Perm.mul_apply]]
      exact hre ▸ hh
    have hstep : α' h = P.edgePair.val h := by
      simp [α', Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hr hre]
    rw [hstep, ← ι₁.halfEdgeMap_internal_edge hr hre, ← ι₂.halfEdgeMap_internal_edge hr hre, hh]
  have hα'_inv : ∀ h ∈ S, α'⁻¹ h ∈ S := fun h hh ↦ by
    have hsq : α' * α' = 1 := by
      ext z
      by_cases hr : z = rP
      · rw [hr]; simp [α', Perm.mul_apply]
      by_cases hre : z = P.edgePair.val rP
      · rw [hre]; simp [α', Perm.mul_apply]
      have h1 : P.edgePair.val z ≠ rP := fun he ↦ hre (by rw [← he, P.edgePair.apply_apply])
      have h2 : P.edgePair.val z ≠ P.edgePair.val rP := fun he ↦ hr (P.edgePair.val.injective he)
      simp [α', Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hr hre,
        Equiv.swap_apply_of_ne_of_ne h1 h2]
    exact (inv_eq_of_mul_eq_one_right hsq).symm ▸ hα' h hh
  have hact : ∀ g ∈ H, ∀ h : Fin (4 * k), g h ∈ S ↔ h ∈ S := fun g hg ↦
    Subgroup.closure_induction (p := fun g _ ↦ ∀ h : Fin (4 * k), g h ∈ S ↔ h ∈ S)
      (fun x hx h ↦ by
        rcases hx with rfl | rfl
        · exact ⟨fun hz ↦ by simpa using hrot_inv _ hz, hrot h⟩
        · exact ⟨fun hz ↦ by simpa using hα'_inv _ hz, hα' h⟩)
      (fun _ ↦ Iff.rfl) (fun _ _ _ _ hx hy h ↦ (hx _).trans (hy h))
      (fun x _ hx h ↦ by simpa using (hx (x⁻¹ h)).symm) hg
  have hall (h : Fin (4 * k)) : ι₁.halfEdgeMap h = ι₂.halfEdgeMap h := by
    obtain ⟨⟨g, hg⟩, rfl⟩ := hpre.exists_smul_eq h₀ h
    exact (hact g hg h₀).mpr hh₀
  exact PatternOccurrence.ext
    (Function.Embedding.ext fun i ↦ by
      simpa [PatternOccurrence.halfEdgeMap_crossing, D.crossingIndex_crossing] using
        congrArg D.crossingIndex (hall (P.crossing i 0)))
    (funext fun i ↦ by
      simpa [PatternOccurrence.halfEdgeMap_crossing, D.slotIndex_crossing] using
        congrArg D.slotIndex (hall (P.crossing i 0)))

/-- **Linear upper bound (`\label{prop:rd-pattern-sharpness}`(1))**: for any connected pattern
`(P, rP)` on `k ≥ 1` crossings, `P.occurrenceCount rP D rD ≤ 4 * n`. -/
theorem occurrenceCount_le_four_mul {P : PDCode k} {rP : Fin (4 * k)}
    (hk : 0 < k) (hconn : P.toPermutationTriple.IsConnected) (D : PDCode n) (rD : Fin (4 * n)) :
    P.occurrenceCount rP D rD ≤ 4 * n := by
  rw [occurrenceCount_def]
  have hcard : Fintype.card (PatternOccurrence P rP D rD) ≤ Fintype.card (Fin (4 * n)) :=
    Fintype.card_le_of_injective (fun ι ↦ ι.halfEdgeMap ⟨0, by omega⟩)
      fun _ _ h ↦ PatternOccurrence.eq_of_halfEdgeMap_eq hconn h
  simpa using hcard

/-- Linear upper bound on `ChapmanDiagram.occurrenceCount`
(`\label{prop:rd-pattern-sharpness}`(1)). -/
theorem ChapmanDiagram.occurrenceCount_le_four_mul {mode : DiagramMode}
    {P : PDCode k} {rP : Fin (4 * k)} (hk : 0 < k) (hconn : P.toPermutationTriple.IsConnected)
    (C : ChapmanDiagram mode n) :
    ChapmanDiagram.occurrenceCount P rP C ≤ 4 * n := by
  induction C using Quotient.inductionOn with
  | h x =>
    simpa [ChapmanDiagram.occurrenceCount] using
      PDCode.occurrenceCount_le_four_mul hk hconn x.1.1 x.1.2

end RigidityAndBound

section Admissibility

variable {k : ℕ}

/-- **Two-leg primality (`\label{def:rd-pattern-occurrence}`)**: every nonempty proper subset `U`
of crossings has at least `3` internal cut-boundary half-edges in `(P, rP)^\circ`. -/
def IsTwoLegPrime (P : PDCode k) (rP : Fin (4 * k)) : Prop :=
  ∀ U : Finset (Fin k), U.Nonempty → U ≠ Finset.univ → 3 ≤ (P.internalCutBoundary rP U).card

/-- Definitional unfolding of `TauCeti.PDCode.IsTwoLegPrime`. -/
theorem isTwoLegPrime_def (P : PDCode k) (rP : Fin (4 * k)) :
    P.IsTwoLegPrime rP =
      ∀ U : Finset (Fin k), U.Nonempty → U ≠ Finset.univ →
        3 ≤ (P.internalCutBoundary rP U).card := (rfl)

@[grind =]
theorem isTwoLegPrime_iff {P : PDCode k} {rP : Fin (4 * k)} :
    P.IsTwoLegPrime rP ↔
      ∀ U : Finset (Fin k), U.Nonempty → U ≠ Finset.univ →
        3 ≤ (P.internalCutBoundary rP U).card := Iff.rfl

/-- By even vertex-cut parity (`three_le_card_internalCutBoundary_iff`), two-leg primality is
equivalent to requiring every nonempty proper crossing subset to have cut boundary at least `4`. -/
theorem isTwoLegPrime_iff_four_le_cutBoundary (P : PDCode k) (rP : Fin (4 * k)) :
    P.IsTwoLegPrime rP ↔
      ∀ U : Finset (Fin k), U.Nonempty → U ≠ Finset.univ → 4 ≤ (P.cutBoundary U).card := by
  simp only [isTwoLegPrime_iff, three_le_card_internalCutBoundary_iff]

/-- Decidability of `TauCeti.PDCode.IsTwoLegPrime`. -/
instance instDecidableIsTwoLegPrime (P : PDCode k) (rP : Fin (4 * k)) :
    Decidable (P.IsTwoLegPrime rP) :=
  inferInstanceAs (Decidable (∀ U : Finset (Fin k), U.Nonempty → U ≠ Finset.univ →
    3 ≤ (P.internalCutBoundary rP U).card))

/-- Half-edge permutation induced on `P : PDCode k` by a crossing permutation `σ`, orientation bit
`ε : Bool` (`true` = `+1`, `false` = `-1` for a `180°` spatial turnover), and slot shifts `θ`:
`P.crossing i s ↦ P.crossing (σ i) ((if ε then s else -s) + θ i)`. -/
def tangleMap (P : PDCode k) (σ : Perm (Fin k)) (ε : Bool) (θ : Fin k → Fin 4) :
    Perm (Fin (4 * k)) :=
  let slotPerm (i : Fin k) : Perm (Fin 4) :=
    (if ε then (1 : Perm (Fin 4)) else Equiv.neg (Fin 4)).trans (Equiv.addRight (θ i))
  ((crossingSlotEquiv k).trans P.halfEdge).permCongr
    ((Equiv.prodCongrRight slotPerm).trans (Equiv.prodCongr σ (Equiv.refl (Fin 4))))

/-- Definitional unfolding of `TauCeti.PDCode.tangleMap`. -/
theorem tangleMap_def (P : PDCode k) (σ : Perm (Fin k)) (ε : Bool) (θ : Fin k → Fin 4) :
    P.tangleMap σ ε θ =
      ((crossingSlotEquiv k).trans P.halfEdge).permCongr
        ((Equiv.prodCongrRight fun i ↦
            (if ε then (1 : Perm (Fin 4)) else Equiv.neg (Fin 4)).trans
              (Equiv.addRight (θ i))).trans
          (Equiv.prodCongr σ (Equiv.refl (Fin 4)))) := (rfl)

@[grind =]
theorem tangleMap_crossing (P : PDCode k) (σ : Perm (Fin k)) (ε : Bool) (θ : Fin k → Fin 4)
    (i : Fin k) (s : Fin 4) :
    P.tangleMap σ ε θ (P.crossing i s) = P.crossing (σ i) ((if ε then s else -s) + θ i) := by
  cases ε <;> simp [tangleMap, crossing_apply, Equiv.permCongr_apply]

@[simp, grind =]
theorem tangleMap_halfEdge_crossingSlotEquiv (P : PDCode k) (σ : Perm (Fin k)) (ε : Bool)
    (θ : Fin k → Fin 4) (i : Fin k) (s : Fin 4) :
    P.tangleMap σ ε θ (P.halfEdge (crossingSlotEquiv k (i, s))) =
      P.halfEdge (crossingSlotEquiv k (σ i, (if ε then s else -s) + θ i)) := by
  rw [← crossing_apply, ← crossing_apply, P.tangleMap_crossing]

/-- **Tangle asymmetry (`\label{def:rd-pattern-occurrence}`)**: the only dihedral automorphism
`ψ` of the opened two-leg tangle `(P, rP)^\circ` (allowing a `180°` spatial turnover `ε = false`
reversing cyclic port order and flipping over/under signs) is the identity `ψ = 1`. -/
def IsTangleAsymmetric (P : PDCode k) (rP : Fin (4 * k)) : Prop :=
  ∀ (ψ : Perm (Fin (4 * k))) (σ : Perm (Fin k)) (ε : Bool) (θ : Fin k → Fin 4),
    (∀ i s, ψ (P.crossing i s) = P.crossing (σ i) ((if ε then s else -s) + θ i)) →
    (∀ h, h = rP ∨ h = P.edgePair.val rP → ψ h = rP ∨ ψ h = P.edgePair.val rP) →
    (∀ h, h ≠ rP → h ≠ P.edgePair.val rP → ψ (P.edgePair.val h) = P.edgePair.val (ψ h)) →
    (∀ h, P.halfEdgeIsOver (ψ h) = if ε then P.halfEdgeIsOver h else !P.halfEdgeIsOver h) →
    ψ = 1

/-- Definitional unfolding of `TauCeti.PDCode.IsTangleAsymmetric`. -/
theorem isTangleAsymmetric_def (P : PDCode k) (rP : Fin (4 * k)) :
    P.IsTangleAsymmetric rP =
      ∀ (ψ : Perm (Fin (4 * k))) (σ : Perm (Fin k)) (ε : Bool) (θ : Fin k → Fin 4),
        (∀ i s, ψ (P.crossing i s) = P.crossing (σ i) ((if ε then s else -s) + θ i)) →
        (∀ h, h = rP ∨ h = P.edgePair.val rP → ψ h = rP ∨ ψ h = P.edgePair.val rP) →
        (∀ h, h ≠ rP → h ≠ P.edgePair.val rP → ψ (P.edgePair.val h) = P.edgePair.val (ψ h)) →
        (∀ h, P.halfEdgeIsOver (ψ h) = if ε then P.halfEdgeIsOver h else !P.halfEdgeIsOver h) →
        ψ = 1 := (rfl)

/-- Finite-parameter characterization of `IsTangleAsymmetric` quantifying only over `(σ, ε, θ)`
via `P.tangleMap σ ε θ`. -/
theorem isTangleAsymmetric_iff_tangleMap (P : PDCode k) (rP : Fin (4 * k)) :
    P.IsTangleAsymmetric rP ↔
      ∀ (σ : Perm (Fin k)) (ε : Bool) (θ : Fin k → Fin 4),
        (P.tangleMap σ ε θ rP = rP ∨ P.tangleMap σ ε θ rP = P.edgePair.val rP) →
        (P.tangleMap σ ε θ (P.edgePair.val rP) = rP ∨
          P.tangleMap σ ε θ (P.edgePair.val rP) = P.edgePair.val rP) →
        (∀ h, h ≠ rP → h ≠ P.edgePair.val rP →
          P.tangleMap σ ε θ (P.edgePair.val h) = P.edgePair.val (P.tangleMap σ ε θ h)) →
        (∀ h, P.halfEdgeIsOver (P.tangleMap σ ε θ h) =
          if ε then P.halfEdgeIsOver h else !P.halfEdgeIsOver h) →
        P.tangleMap σ ε θ = 1 := by
  constructor
  · intro hasym σ ε θ h1 h2 hedge hover
    refine hasym (P.tangleMap σ ε θ) σ ε θ (P.tangleMap_crossing σ ε θ) ?_ hedge hover
    intro h hh
    rcases hh with rfl | rfl
    · exact h1
    · exact h2
  · intro hmap ψ σ ε θ hact hroot hedge hover
    have hψ : ψ = P.tangleMap σ ε θ := by
      ext h
      conv_lhs => rw [← P.crossing_crossingIndex_slotIndex h]
      conv_rhs => rw [← P.crossing_crossingIndex_slotIndex h]
      rw [hact, P.tangleMap_crossing]
    subst hψ
    exact hmap σ ε θ (hroot rP (.inl rfl)) (hroot (P.edgePair.val rP) (.inr rfl)) hedge hover

/-- **Chapman admissibility (`\label{def:rd-pattern-occurrence}`)**: `(P, rP)` is admissible for
Chapman's pattern theorem in ensemble `mode` when `1 ≤ k`, `P` is planar, `P` has `1` link
component, `(P, rP)^\circ` is two-leg-prime and tangle-asymmetric, and `P` is reduced when
`mode = .red`. -/
def IsChapmanAdmissible (mode : DiagramMode) (P : PDCode k) (rP : Fin (4 * k)) : Prop :=
  1 ≤ k ∧ P.IsPlanar ∧ P.componentCount = 1 ∧ P.IsTwoLegPrime rP ∧ P.IsTangleAsymmetric rP ∧
    (mode = .red → P.IsReduced)

/-- Definitional unfolding of `TauCeti.PDCode.IsChapmanAdmissible`. -/
theorem isChapmanAdmissible_def (mode : DiagramMode) (P : PDCode k) (rP : Fin (4 * k)) :
    P.IsChapmanAdmissible mode rP =
      (1 ≤ k ∧ P.IsPlanar ∧ P.componentCount = 1 ∧ P.IsTwoLegPrime rP ∧ P.IsTangleAsymmetric rP ∧
        (mode = .red → P.IsReduced)) := (rfl)

@[grind =]
theorem isChapmanAdmissible_iff {mode : DiagramMode} {P : PDCode k} {rP : Fin (4 * k)} :
    P.IsChapmanAdmissible mode rP ↔
      1 ≤ k ∧ P.IsPlanar ∧ P.componentCount = 1 ∧ P.IsTwoLegPrime rP ∧ P.IsTangleAsymmetric rP ∧
        (mode = .red → P.IsReduced) := Iff.rfl

/-- Every Chapman-admissible pattern has connected underlying permutation triple. -/
theorem IsChapmanAdmissible.isConnected {mode : DiagramMode} {P : PDCode k} {rP : Fin (4 * k)}
    (hadm : P.IsChapmanAdmissible mode rP) : P.toPermutationTriple.IsConnected := by
  have hk : 0 < k := hadm.1
  have hcc : P.crossingComponentCount = 1 :=
    ((P.componentCount_eq_one_iff_of_pos hk).mp hadm.2.2.1).1
  exact isConnected_toPermutationTriple_of_crossingComponentCount_eq_one hcc

end Admissibility

section TrefoilWitness

/-- Asymmetric `3`-crossing doubled-triangle trefoil pattern `P_{\mathrm{tref}}^{\mathrm{asym}}`
(`\label{cor:rd-trefoil-pattern}`): `rightHandedTrefoilArcPair` with `halfEdge = 1` and
`overPair = ![false, false, true]` (i.e., `slotZeroOverSign = ![true, true, false]`). -/
def trefoilAsymPattern : PDCode 3 :=
  { rightHandedTrefoilPDCode.toPDCode with overPair := ![false, false, true] }

/-- Definitional unfolding of `TauCeti.PDCode.trefoilAsymPattern`. -/
theorem trefoilAsymPattern_def : trefoilAsymPattern =
    { rightHandedTrefoilPDCode.toPDCode with overPair := ![false, false, true] } := (rfl)

/-- Root half-edge `r₀ = 0` of `trefoilAsymPattern`. -/
def trefoilAsymRoot : Fin (4 * 3) := 0

/-- Definitional unfolding of `TauCeti.PDCode.trefoilAsymRoot`. -/
theorem trefoilAsymRoot_def : trefoilAsymRoot = (0 : Fin (4 * 3)) := (rfl)

@[simp] theorem trefoilAsymPattern_halfEdge : trefoilAsymPattern.halfEdge = 1 :=
  (halfEdge_withOverPair _ _).trans rightHandedTrefoilPDCode_halfEdge

@[simp] theorem trefoilAsymPattern_overPair :
    trefoilAsymPattern.overPair = ![false, false, true] := (rfl)

@[simp] theorem trefoilAsymPattern_edgePair_crossingSlotEquiv (i : Fin 3) (s : Fin 4) :
    trefoilAsymPattern.edgePair.val (crossingSlotEquiv 3 (i, s)) =
      crossingSlotEquiv 3 (rightHandedTrefoilArcPair.val (i, s)) :=
  rightHandedTrefoilPDCode_edgePair_apply i s

/-- `trefoilAsymPattern` is planar. -/
theorem trefoilAsymPattern_isPlanar : trefoilAsymPattern.IsPlanar :=
  (isPlanar_withOverPair _ _).mpr isPlanar_rightHandedTrefoilPDCode

/-- `trefoilAsymPattern` has `1` link component. -/
theorem trefoilAsymPattern_componentCount : trefoilAsymPattern.componentCount = 1 :=
  (componentCount_withOverPair _ _).trans rightHandedTrefoilPDCode_componentCount

/-- `trefoilAsymPattern` is diagrammatically reduced. -/
theorem trefoilAsymPattern_isReduced : trefoilAsymPattern.IsReduced :=
  (isReduced_withOverPair _ _).mpr isReduced_rightHandedTrefoilPDCode

/-- `(trefoilAsymPattern, trefoilAsymRoot)^\circ` is two-leg-prime. -/
theorem trefoilAsymPattern_isTwoLegPrime :
    trefoilAsymPattern.IsTwoLegPrime trefoilAsymRoot := by
  rw [isTwoLegPrime_iff_four_le_cutBoundary]
  intro U hU hU'
  have hloopless (i : Fin 3) (s : Fin 4) :
      trefoilAsymPattern.crossingIndex
        (trefoilAsymPattern.edgePair.val (crossingSlotEquiv 3 (i, s))) ≠ i := by
    rw [trefoilAsymPattern_edgePair_crossingSlotEquiv]
    have hcr : crossingSlotEquiv 3 (rightHandedTrefoilArcPair.val (i, s)) =
        trefoilAsymPattern.halfEdge (crossingSlotEquiv 3 (rightHandedTrefoilArcPair.val (i, s))) :=
      by simp
    rw [hcr, crossingIndex_halfEdge_crossingSlotEquiv]
    fin_cases i <;> fin_cases s <;> simp [rightHandedTrefoilArcPair_pairs]
  have hcard_lt : U.card < 3 := by
    have hle : U.card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_univ U
    have hne : U.card ≠ (Finset.univ : Finset (Fin 3)).card :=
      fun h ↦ hU' (Finset.eq_univ_of_card U (by simpa using h))
    simp only [Finset.card_univ, Fintype.card_fin] at hle hne; omega
  have hcard_pos : 0 < U.card := Finset.card_pos.mpr hU
  rcases (by omega : U.card = 1 ∨ U.card = 2) with h1 | h2
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    have hsub : trefoilAsymPattern.halfEdgesOf {i} ⊆ trefoilAsymPattern.cutBoundary {i} := by
      intro h hh
      rw [mem_cutBoundary]; rw [mem_halfEdgesOf] at hh
      have hi : trefoilAsymPattern.crossingIndex h = i := Finset.mem_singleton.mp hh
      refine ⟨hh, Finset.mem_singleton.not.mpr ?_⟩
      have hrepr : h = crossingSlotEquiv 3 (i, trefoilAsymPattern.slotIndex h) := by
        have ht := trefoilAsymPattern.crossing_crossingIndex_slotIndex h
        simpa [crossing_apply, hi] using ht.symm
      rw [hrepr]; exact hloopless i _
    have hcard := Finset.card_le_card hsub
    rwa [card_halfEdgesOf, Finset.card_singleton] at hcard
  · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp
      (show Uᶜ.card = 1 by rw [Finset.card_compl, Fintype.card_fin, h2])
    have hj_not : j ∉ U := Finset.mem_compl.mp (hj ▸ Finset.mem_singleton_self j)
    have hother : ∀ v : Fin 3, v ≠ j → v ∈ U := fun v hv ↦ by
      by_contra hnv; exact hv (Finset.mem_singleton.mp (hj ▸ Finset.mem_compl.mpr hnv))
    have hsub : (trefoilAsymPattern.halfEdgesOf {j}).image trefoilAsymPattern.edgePair.val ⊆
        trefoilAsymPattern.cutBoundary U := by
      intro h hh
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hh
      rw [mem_halfEdgesOf, Finset.mem_singleton] at hx
      rw [mem_cutBoundary, trefoilAsymPattern.edgePair.apply_apply, hx]
      refine ⟨hother _ ?_, hj_not⟩
      have hrepr : x = crossingSlotEquiv 3 (j, trefoilAsymPattern.slotIndex x) := by
        have ht := trefoilAsymPattern.crossing_crossingIndex_slotIndex x
        simpa [crossing_apply, hx] using ht.symm
      rw [hrepr]; exact hloopless j _
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ trefoilAsymPattern.edgePair.val.injective,
      card_halfEdgesOf, Finset.card_singleton] at hcard

/-- `(trefoilAsymPattern, trefoilAsymRoot)^\circ` is tangle-asymmetric: no nontrivial dihedral
automorphism (including `180°` spatial turnover) preserves its internal arcs, root pair, and
asymmetric crossing signs `(+, +, -)`. -/
theorem trefoilAsymPattern_isTangleAsymmetric :
    trefoilAsymPattern.IsTangleAsymmetric trefoilAsymRoot := by
  rw [isTangleAsymmetric_iff_tangleMap]
  intro σ ε θ h1 h2 hedge hover
  have hcr (i : Fin 3) (s : Fin 4) :
      trefoilAsymPattern.crossing i s = crossingSlotEquiv 3 (i, s) := by simp [crossing_apply]
  have hψ_val (i : Fin 3) (s : Fin 4) :
      trefoilAsymPattern.tangleMap σ ε θ (crossingSlotEquiv 3 (i, s)) =
        crossingSlotEquiv 3 (σ i, (if ε then s else -s) + θ i) := by
    rw [← hcr, ← hcr, trefoilAsymPattern.tangleMap_crossing]
  have hroot_cs : trefoilAsymRoot = crossingSlotEquiv 3 (0, 0) :=
    Fin.ext (by rw [trefoilAsymRoot_def, crossingSlotEquiv_apply_val]; rfl)
  have hroot_ep : trefoilAsymPattern.edgePair.val trefoilAsymRoot = crossingSlotEquiv 3 (2, 3) := by
    rw [hroot_cs, trefoilAsymPattern_edgePair_crossingSlotEquiv,
      rightHandedTrefoilArcPair_pairs.2.2.2.2.2.2.2.2.2.2.2]
  rw [hroot_ep, hroot_cs, hψ_val] at h1 h2
  have hsign (i : Fin 3) (s : Fin 4) :
      trefoilAsymPattern.isOver (σ i) ((if ε then s else -s) + θ i) =
        if ε then trefoilAsymPattern.isOver i s else !trefoilAsymPattern.isOver i s := by
    have h := hover (crossingSlotEquiv 3 (i, s))
    rwa [hψ_val, ← hcr, ← hcr, halfEdgeIsOver_crossing, halfEdgeIsOver_crossing] at h
  have hi_edge (i : Fin 3) (s : Fin 4) (h1' : (i, s) ≠ (0, 0)) (h2' : (i, s) ≠ (2, 3)) :
      trefoilAsymPattern.tangleMap σ ε θ
          (trefoilAsymPattern.edgePair.val (crossingSlotEquiv 3 (i, s))) =
        trefoilAsymPattern.edgePair.val
          (crossingSlotEquiv 3 (σ i, (if ε then s else -s) + θ i)) := by
    rw [← hψ_val]
    exact hedge (crossingSlotEquiv 3 (i, s))
      (fun heq ↦ h1' ((crossingSlotEquiv 3).injective (heq.trans hroot_cs)))
      (fun heq ↦ h2' ((crossingSlotEquiv 3).injective (heq.trans hroot_ep)))
  have hσ02 : (σ 0 = 0 ∧ θ 0 = 0 ∧ σ 2 = 2 ∧ (if ε then (3 : Fin 4) else -3) + θ 2 = 3) ∨
      (σ 0 = 2 ∧ θ 0 = 3 ∧ σ 2 = 0 ∧ (if ε then (3 : Fin 4) else -3) + θ 2 = 0) := by
    simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, ite_self, zero_add, neg_zero] at h1 h2
    rcases h1 with ⟨hσ0, hθ0⟩ | ⟨hσ0, hθ0⟩ <;> rcases h2 with ⟨hσ2, hθ2⟩ | ⟨hσ2, hθ2⟩
    · exact absurd (σ.injective (hσ0.trans hσ2.symm)) (by decide)
    · exact .inl ⟨hσ0, hθ0, hσ2, hθ2⟩
    · exact .inr ⟨hσ0, hθ0, hσ2, hθ2⟩
    · exact absurd (σ.injective (hσ0.trans hσ2.symm)) (by decide)
  have hσ1 : σ 1 = 1 := by
    have hcases : σ 1 = 0 ∨ σ 1 = 1 ∨ σ 1 = 2 := by generalize σ 1 = x; fin_cases x <;> decide
    rcases hσ02 with ⟨h0, _, h2, _⟩ | ⟨h0, _, h2, _⟩ <;> rcases hcases with h1' | h1' | h1'
    · exact absurd (σ.injective (h1'.trans h0.symm)) (by decide)
    · exact h1'
    · exact absurd (σ.injective (h1'.trans h2.symm)) (by decide)
    · exact absurd (σ.injective (h1'.trans h2.symm)) (by decide)
    · exact h1'
    · exact absurd (σ.injective (h1'.trans h0.symm)) (by decide)
  have hcheck : σ = 1 ∧ ε = true ∧ θ = 0 := by
    rcases hσ02 with ⟨hσ0, hθ0, hσ2, hθ2⟩ | ⟨hσ0, hθ0, hσ2, hθ2⟩
    · cases ε
      · have hs0 := hsign 0 0; rw [hσ0, hθ0] at hs0; simp [isOver_def] at hs0
      · have hθ2' : θ 2 = 0 :=
          (show ∀ t : Fin 4, (3 : Fin 4) + t = 3 → t = 0 by decide) (θ 2) (by simpa using hθ2)
        have he03 := hi_edge 0 3 (by decide) (by decide)
        rw [trefoilAsymPattern_edgePair_crossingSlotEquiv,
          rightHandedTrefoilArcPair_pairs.2.2.2.2.2.2.1, hψ_val, hσ0, hθ0, hσ1] at he03
        have hθ1 : θ 1 = 0 := by
          simp only [↓reduceIte, zero_add, add_zero] at he03
          rw [trefoilAsymPattern_edgePair_crossingSlotEquiv,
            rightHandedTrefoilArcPair_pairs.2.2.2.2.2.2.1] at he03
          exact (Prod.mk.inj ((crossingSlotEquiv 3).injective he03)).2
        refine ⟨Perm.ext fun i ↦ by fin_cases i <;> simp [hσ0, hσ1, hσ2], rfl,
          funext fun i ↦ by fin_cases i <;> simp [hθ0, hθ1, hθ2']⟩
    · cases ε
      · have hs0 := hsign 0 0; rw [hσ0, hθ0] at hs0; simp [isOver_def] at hs0
      · have he03 := hi_edge 0 3 (by decide) (by decide)
        rw [trefoilAsymPattern_edgePair_crossingSlotEquiv,
          rightHandedTrefoilArcPair_pairs.2.2.2.2.2.2.1, hψ_val, hσ0, hθ0, hσ1] at he03
        simp only [↓reduceIte, zero_add] at he03
        rw [show (3 : Fin 4) + 3 = 2 by decide, trefoilAsymPattern_edgePair_crossingSlotEquiv,
          rightHandedTrefoilArcPair_pairs.2.2.2.2.1] at he03
        exact absurd (Prod.mk.inj ((crossingSlotEquiv 3).injective he03)).1 (by decide)
  obtain ⟨rfl, rfl, rfl⟩ := hcheck
  refine Perm.ext fun h ↦ ?_
  calc trefoilAsymPattern.tangleMap 1 true 0 h
      = trefoilAsymPattern.tangleMap 1 true 0
          (trefoilAsymPattern.crossing (trefoilAsymPattern.crossingIndex h)
            (trefoilAsymPattern.slotIndex h)) := by
        rw [trefoilAsymPattern.crossing_crossingIndex_slotIndex]
    _ = trefoilAsymPattern.crossing (trefoilAsymPattern.crossingIndex h)
          (trefoilAsymPattern.slotIndex h) := by
        rw [trefoilAsymPattern.tangleMap_crossing]; simp
    _ = h := trefoilAsymPattern.crossing_crossingIndex_slotIndex h

/-- **Trefoil Chapman admissibility (`\label{cor:rd-trefoil-pattern}`)**: `(trefoilAsymPattern,
trefoilAsymRoot)` is Chapman-admissible for both `.gen` and `.red`. -/
theorem trefoilAsymPattern_isChapmanAdmissible (mode : DiagramMode) :
    trefoilAsymPattern.IsChapmanAdmissible mode trefoilAsymRoot :=
  ⟨by omega, trefoilAsymPattern_isPlanar, trefoilAsymPattern_componentCount,
    trefoilAsymPattern_isTwoLegPrime, trefoilAsymPattern_isTangleAsymmetric,
    fun _ ↦ trefoilAsymPattern_isReduced⟩

end TrefoilWitness

section GreedySeparation

variable {k n : ℕ}

/-- Two occurrences `ι₁, ι₂` of `(P, rP)^\circ` in `(D, rD)` are **distance-`3` separated**
(`\label{prop:rd-greedy-separated}`) when their crossing carriers are disjoint, non-adjacent in
`D.crossingGraph`, and share no common neighbor in `D.crossingGraph`. -/
def PatternOccurrence.AreDistanceThreeSeparated {P : PDCode k} {rP : Fin (4 * k)}
    {D : PDCode n} {rD : Fin (4 * n)} (ι₁ ι₂ : PatternOccurrence P rP D rD) : Prop :=
  Disjoint ι₁.carrier ι₂.carrier ∧
    (∀ u ∈ ι₁.carrier, ∀ v ∈ ι₂.carrier, ¬ D.crossingGraph.Adj u v) ∧
    (∀ w : Fin n, ∀ u ∈ ι₁.carrier, ∀ v ∈ ι₂.carrier,
      ¬ D.crossingGraph.Adj u w ∨ ¬ D.crossingGraph.Adj w v)

/-- Definitional unfolding of `TauCeti.PDCode.PatternOccurrence.AreDistanceThreeSeparated`. -/
theorem PatternOccurrence.areDistanceThreeSeparated_def {P : PDCode k} {rP : Fin (4 * k)}
    {D : PDCode n} {rD : Fin (4 * n)} (ι₁ ι₂ : PatternOccurrence P rP D rD) :
    ι₁.AreDistanceThreeSeparated ι₂ =
      (Disjoint ι₁.carrier ι₂.carrier ∧
        (∀ u ∈ ι₁.carrier, ∀ v ∈ ι₂.carrier, ¬ D.crossingGraph.Adj u v) ∧
        (∀ w : Fin n, ∀ u ∈ ι₁.carrier, ∀ v ∈ ι₂.carrier,
          ¬ D.crossingGraph.Adj u w ∨ ¬ D.crossingGraph.Adj w v)) := (rfl)

@[grind =]
theorem PatternOccurrence.areDistanceThreeSeparated_iff {P : PDCode k} {rP : Fin (4 * k)}
    {D : PDCode n} {rD : Fin (4 * n)} {ι₁ ι₂ : PatternOccurrence P rP D rD} :
    ι₁.AreDistanceThreeSeparated ι₂ ↔
      Disjoint ι₁.carrier ι₂.carrier ∧
        (∀ u ∈ ι₁.carrier, ∀ v ∈ ι₂.carrier, ¬ D.crossingGraph.Adj u v) ∧
        (∀ w : Fin n, ∀ u ∈ ι₁.carrier, ∀ v ∈ ι₂.carrier,
          ¬ D.crossingGraph.Adj u w ∨ ¬ D.crossingGraph.Adj w v) := Iff.rfl

/-- Symmetry of `PatternOccurrence.AreDistanceThreeSeparated`. -/
theorem PatternOccurrence.AreDistanceThreeSeparated.symm {P : PDCode k} {rP : Fin (4 * k)}
    {D : PDCode n} {rD : Fin (4 * n)} {ι₁ ι₂ : PatternOccurrence P rP D rD}
    (h : ι₁.AreDistanceThreeSeparated ι₂) : ι₂.AreDistanceThreeSeparated ι₁ :=
  ⟨h.1.symm, fun v hv u hu hadj ↦ h.2.1 u hu v hv hadj.symm,
    fun w v hv u hu ↦ (h.2.2 w u hu v hv).elim
      (fun h1 ↦ .inr fun hadj ↦ h1 hadj.symm)
      (fun h2 ↦ .inl fun hadj ↦ h2 hadj.symm)⟩

/-- Neighbors of a crossing `u` in `D.crossingGraph` (at most `4`). -/
private def crossingNeighbors (D : PDCode n) (u : Fin n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin 4)).image fun s ↦ D.crossingIndex (D.edgePair.val (D.crossing u s))

private theorem card_crossingNeighbors_le (D : PDCode n) (u : Fin n) :
    (crossingNeighbors D u).card ≤ 4 := Finset.card_image_le.trans (by simp)

private theorem mem_crossingNeighbors_of_adj {D : PDCode n} {u w : Fin n}
    (hadj : D.crossingGraph.Adj u w) : w ∈ crossingNeighbors D u := by
  obtain ⟨_, h, hu, hw⟩ := crossingGraph_adj.mp hadj
  exact Finset.mem_image.mpr ⟨D.slotIndex h, Finset.mem_univ _,
    by rw [← hu, D.crossing_crossingIndex_slotIndex, hw]⟩

/-- Closed `2`-ball around a single crossing `u` in `D.crossingGraph` (at most `21` vertices). -/
private def crossingBallTwo (D : PDCode n) (u : Fin n) : Finset (Fin n) :=
  insert u (crossingNeighbors D u ∪ (crossingNeighbors D u).biUnion (crossingNeighbors D))

private theorem card_crossingBallTwo_le (D : PDCode n) (u : Fin n) :
    (crossingBallTwo D u).card ≤ 21 := by
  have h1 : (crossingNeighbors D u).card ≤ 4 := card_crossingNeighbors_le D u
  have h2 : ((crossingNeighbors D u).biUnion (crossingNeighbors D)).card ≤ 16 :=
    calc ((crossingNeighbors D u).biUnion (crossingNeighbors D)).card
        ≤ ∑ w ∈ crossingNeighbors D u, (crossingNeighbors D w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ crossingNeighbors D u, 4 :=
            Finset.sum_le_sum fun w _ ↦ card_crossingNeighbors_le D w
      _ = (crossingNeighbors D u).card * 4 := by simp
      _ ≤ 16 := Nat.le_trans (Nat.mul_le_mul_right 4 h1) (by norm_num)
  have h3 : (crossingNeighbors D u ∪ (crossingNeighbors D u).biUnion (crossingNeighbors D)).card ≤
      20 := (Finset.card_union_le _ _).trans (by omega)
  exact (Finset.card_insert_le _ _).trans (by omega)

/-- **Greedy extraction of distance-`3` separated occurrences
(`\label{prop:rd-greedy-separated}`)**: for any connected pattern `(P, rP)` on `k ≥ 1` crossings and
any rooted host diagram `(D, rD)`, there exists a subset `S` of pairwise distance-`3` separated
occurrences satisfying `P.occurrenceCount rP D rD ≤ 84 * k ^ 2 * S.card`. -/
theorem exists_separated_patternOccurrences {P : PDCode k} {rP : Fin (4 * k)}
    (hk : 0 < k) (hconn : P.toPermutationTriple.IsConnected) (D : PDCode n) (rD : Fin (4 * n)) :
    ∃ S : Finset (PatternOccurrence P rP D rD),
      (S : Set (PatternOccurrence P rP D rD)).Pairwise
        PatternOccurrence.AreDistanceThreeSeparated ∧
      P.occurrenceCount rP D rD ≤ 84 * k ^ 2 * S.card := by
  classical
  let Occ := PatternOccurrence P rP D rD
  let sep : Occ → Occ → Prop := PatternOccurrence.AreDistanceThreeSeparated
  have hconflict (ι : Occ) :
      (Finset.univ.filter fun ι' : Occ ↦ ¬ sep ι ι').card ≤ 84 * k ^ 2 := by
    let B : Finset (Fin n) := ι.carrier.biUnion (crossingBallTwo D)
    have hB_card : B.card ≤ 21 * k := by
      calc B.card ≤ ∑ u ∈ ι.carrier, (crossingBallTwo D u).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ ι.carrier, 21 := Finset.sum_le_sum fun u _ ↦ card_crossingBallTwo_le D u
        _ = 21 * k := by simp [ι.card_carrier, mul_comm]
    let C : Finset Occ := Finset.univ.filter fun ι' : Occ ↦ ¬ sep ι ι'
    let witness : Occ → Fin k × Fin n × Fin 4 := fun ι' ↦
      if h : ∃ j : Fin k, ι'.crossingMap j ∈ B then
        (Classical.choose h, ι'.crossingMap (Classical.choose h), ι'.slotShift (Classical.choose h))
      else (⟨0, hk⟩, ι'.crossingMap ⟨0, hk⟩, ι'.slotShift ⟨0, hk⟩)
    have hmem_B : ∀ ι' ∈ C, ∃ j : Fin k, ι'.crossingMap j ∈ B := by
      intro ι' hι'
      have hnot : ¬ sep ι ι' := (Finset.mem_filter.mp hι').2
      simp only [sep, PatternOccurrence.areDistanceThreeSeparated_iff, not_and_or,
        Finset.not_disjoint_iff, not_forall, not_not, not_or] at hnot
      rcases hnot with ⟨v, hv1, hv2⟩ | ⟨u, hu, v, hv, hadj⟩ | ⟨w, u, hu, v, hv, hadj1, hadj2⟩
      · obtain ⟨j, rfl⟩ := ι'.mem_carrier_iff.mp hv2
        exact ⟨j, Finset.mem_biUnion.mpr ⟨_, hv1, Finset.mem_insert_self _ _⟩⟩
      · obtain ⟨j, rfl⟩ := ι'.mem_carrier_iff.mp hv
        exact ⟨j, Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (mem_crossingNeighbors_of_adj hadj))⟩⟩
      · obtain ⟨j, rfl⟩ := ι'.mem_carrier_iff.mp hv
        exact ⟨j, Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨w, mem_crossingNeighbors_of_adj hadj1,
            mem_crossingNeighbors_of_adj hadj2⟩))⟩⟩
    let T : Finset (Fin k × Fin n × Fin 4) :=
      (Finset.univ : Finset (Fin k)) ×ˢ (B ×ˢ (Finset.univ : Finset (Fin 4)))
    have hmaps : Set.MapsTo witness (C : Set Occ) (T : Set (Fin k × Fin n × Fin 4)) := by
      intro ι' hι'
      have hex := hmem_B ι' hι'
      simp only [Finset.mem_coe, T, Finset.mem_product, Finset.mem_univ, true_and, and_true,
        witness, hex, ↓reduceDIte]
      exact Classical.choose_spec hex
    have hinj : Set.InjOn witness (C : Set Occ) := by
      intro ι₁ h₁ ι₂ h₂ heq
      have hex₁ := hmem_B ι₁ h₁
      have hex₂ := hmem_B ι₂ h₂
      simp only [witness, hex₁, hex₂, ↓reduceDIte, Prod.mk.injEq] at heq
      obtain ⟨hj, hmap, hsh⟩ := heq
      set j₁ := Classical.choose hex₁
      have hh0 : ι₁.halfEdgeMap (P.crossing j₁ 0) = ι₂.halfEdgeMap (P.crossing j₁ 0) := by
        rw [ι₁.halfEdgeMap_crossing, ι₂.halfEdgeMap_crossing, hmap, hsh, hj]
      exact PatternOccurrence.eq_of_halfEdgeMap_eq hconn hh0
    calc C.card ≤ T.card := Finset.card_le_card_of_injOn witness hmaps hinj
      _ = k * (B.card * 4) := by simp [T]
      _ ≤ k * (21 * k * 4) := Nat.mul_le_mul_left k (Nat.mul_le_mul_right 4 hB_card)
      _ = 84 * k ^ 2 := by ring
  let valid : Finset (Finset Occ) :=
    Finset.univ.filter fun S : Finset Occ ↦ (S : Set Occ).Pairwise sep
  obtain ⟨S, hS_mem, hS_max⟩ := valid.exists_max_image Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  have hS_pw : (S : Set Occ).Pairwise sep := (Finset.mem_filter.mp hS_mem).2
  have hcover : (Finset.univ : Finset Occ) ⊆
      S.biUnion fun ι ↦ Finset.univ.filter fun ι' : Occ ↦ ¬ sep ι ι' := by
    intro ι' _
    by_contra hnot
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_and, not_not] at hnot
    have hnot_mem : ι' ∉ S := fun hmem ↦
      Finset.disjoint_left.mp (hnot ι' hmem).1
        (ι'.mem_carrier_iff.mpr ⟨⟨0, hk⟩, rfl⟩) (ι'.mem_carrier_iff.mpr ⟨⟨0, hk⟩, rfl⟩)
    have hpw_ins : ((insert ι' S : Finset Occ) : Set Occ).Pairwise sep := by
      rw [Finset.coe_insert]
      exact hS_pw.insert fun ι hι _ ↦ ⟨(hnot ι hι).symm, hnot ι hι⟩
    have hle := hS_max (insert ι' S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpw_ins⟩)
    rw [Finset.card_insert_of_notMem hnot_mem] at hle; omega
  refine ⟨S, hS_pw, ?_⟩
  rw [occurrenceCount_def, ← Finset.card_univ]
  calc (Finset.univ : Finset Occ).card
        ≤ (S.biUnion fun ι ↦ Finset.univ.filter fun ι' : Occ ↦ ¬ sep ι ι').card :=
          Finset.card_le_card hcover
    _ ≤ ∑ ι ∈ S, (Finset.univ.filter fun ι' : Occ ↦ ¬ sep ι ι').card := Finset.card_biUnion_le
    _ ≤ ∑ _ι ∈ S, 84 * k ^ 2 := Finset.sum_le_sum fun ι _ ↦ hconflict ι
    _ = 84 * k ^ 2 * S.card := by simp [mul_comm]

end GreedySeparation

end PDCode

end TauCeti
