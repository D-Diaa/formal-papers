module

public import PaperLib.KnotTheory.RandomDiagram.DiagramRigidity

import TauCeti.Combinatorics.PermutationTriple.ComputedInvariants
import TauCeti.Combinatorics.PermutationTriple.Decidable
import TauCeti.KnotTheory.PDCode.Reidemeister.One.Planar

/-!
# Chapman's Planar Diagram Ensembles, Non-Emptiness Thresholds, and Reidemeister Knot Carriers

This module completes the ensemble foundations for random knot diagrams:
* shadow-invariance lemmas showing that replacing `overPair` on a `PDCode n` (`{D with overPair :=
  σ}`) preserves `halfEdge`, `IsPlanar`, `componentCount`, and `IsReduced`;
* explicit witness families (`figureEightLoopCode`, `generalChainCode`, `twistCode`) populating
  Chapman's general (`\mathrm{gen}`, `1 ≤ n`) and diagrammatically reduced (`\mathrm{red}`, `3 ≤ n`)
  rooted `1`-component planar diagram ensembles, establishing exact non-emptiness thresholds
  (`\label{prop:rd-twist-nonempty}`);
* canonical Reidemeister knot-type carriers `TauCeti.OrientedKnot` and `TauCeti.UnorientedKnot`
  together with well-defined `normalizedAlexanderPoly` and `foxDeterminant` invariants, concrete
  `unknot` and `rightHandedTrefoil` constructors (`rightHandedTrefoil ≠ unknot`), and canonical
  projections from `ChapmanDiagram mode n`.

## Main declarations

* `TauCeti.PDCode.halfEdge_withOverPair`, `TauCeti.PDCode.isPlanar_withOverPair`,
  `TauCeti.PDCode.componentCount_withOverPair`, `TauCeti.PDCode.isReduced_withOverPair`.
* `TauCeti.PDCode.figureEightLoopCode`, `TauCeti.PDCode.generalChainCode`,
  `TauCeti.PDCode.twistCode`, `TauCeti.PDCode.nonempty_chapmanDiagram_iff`.
* `TauCeti.OrientedKnot`, `TauCeti.OrientedKnot.normalizedAlexanderPoly`,
  `TauCeti.OrientedKnot.foxDeterminant`, `TauCeti.OrientedKnot.unknot`,
  `TauCeti.OrientedKnot.rightHandedTrefoil`, `TauCeti.OrientedKnot.rightHandedTrefoil_ne_unknot`.
* `TauCeti.UnorientedKnot`, `TauCeti.OrientedKnot.toUnorientedKnot`,
  `TauCeti.UnorientedKnot.foxDeterminant`.
* `TauCeti.PDCode.ChapmanDiagram.toOrientedKnot`,
  `TauCeti.PDCode.ChapmanDiagram.toUnorientedKnot`,
  `TauCeti.PDCode.ChapmanDiagram.normalizedAlexanderPoly`,
  `TauCeti.PDCode.ChapmanDiagram.foxDeterminant`.
-/

public section

open scoped Finset

namespace TauCeti

open Equiv Equiv.Perm LaurentPolynomial

namespace PDCode

section OverPairInvariance

variable {n : ℕ}

/-- Replacing `overPair` on `D : PDCode n` preserves `halfEdge`. -/
theorem halfEdge_withOverPair (D : PDCode n) (σ : Fin n → Bool) :
    {D with overPair := σ}.halfEdge = D.halfEdge := (rfl)

/-- Replacing `overPair` on `D : PDCode n` preserves `crossingRotation`. -/
@[simp]
theorem crossingRotation_withOverPair (D : PDCode n) (σ : Fin n → Bool) :
    {D with overPair := σ}.crossingRotation = D.crossingRotation := by
  rw [crossingRotation_def, crossingRotation_def]

/-- Replacing `overPair` on `D : PDCode n` preserves `facePerm`. -/
@[simp]
theorem facePerm_withOverPair (D : PDCode n) (σ : Fin n → Bool) :
    {D with overPair := σ}.facePerm = D.facePerm := by
  rw [facePerm_def, facePerm_def, crossingRotation_withOverPair]

/-- Replacing `overPair` on `D : PDCode n` preserves `toPermutationTriple`. -/
@[simp]
theorem toPermutationTriple_withOverPair (D : PDCode n) (σ : Fin n → Bool) :
    {D with overPair := σ}.toPermutationTriple = D.toPermutationTriple :=
  PermutationTriple.ext_of_two (by simp) (by simp)

/-- Replacing `overPair` on `D : PDCode n` preserves and reflects `IsPlanar`. -/
@[simp]
theorem isPlanar_withOverPair (D : PDCode n) (σ : Fin n → Bool) :
    {D with overPair := σ}.IsPlanar ↔ D.IsPlanar := by
  rw [isPlanar_def, isPlanar_def, toPermutationTriple_withOverPair]

/-- Replacing `overPair` on `D : PDCode n` preserves `crossingTurn`. -/
@[simp]
theorem crossingTurn_withOverPair (D : PDCode n) (σ : Fin n → Bool) :
    {D with overPair := σ}.crossingTurn = D.crossingTurn := by
  rw [crossingTurn_def, crossingTurn_def]

/-- Replacing `overPair` on `D : PDCode n` preserves `componentPerm`. -/
@[simp]
theorem componentPerm_withOverPair (D : PDCode n) (σ : Fin n → Bool) :
    {D with overPair := σ}.componentPerm = D.componentPerm := by
  rw [componentPerm_def, componentPerm_def, crossingTurn_withOverPair]

/-- Replacing `overPair` on `D : PDCode n` preserves `crossingComponentCount`. -/
@[simp]
theorem crossingComponentCount_withOverPair (D : PDCode n) (σ : Fin n → Bool) :
    {D with overPair := σ}.crossingComponentCount = D.crossingComponentCount := by
  rw [crossingComponentCount_def, crossingComponentCount_def, componentPerm_withOverPair]

/-- Replacing `overPair` on `D : PDCode n` preserves `componentCount`. -/
@[simp]
theorem componentCount_withOverPair (D : PDCode n) (σ : Fin n → Bool) :
    {D with overPair := σ}.componentCount = D.componentCount := by
  rw [componentCount_eq, componentCount_eq, crossingComponentCount_withOverPair]

/-- Replacing `overPair` on `D : PDCode n` preserves and reflects `IsReduced`. -/
@[simp]
theorem isReduced_withOverPair (D : PDCode n) (σ : Fin n → Bool) :
    {D with overPair := σ}.IsReduced ↔ D.IsReduced := by
  simp only [isReduced_iff_forall_slot, ne_eq, face_eq_face_iff, facePerm_withOverPair,
    crossing_apply]

end OverPairInvariance

section GeneralChain

/-- Explicit `1`-crossing planar `1`-component diagram code (`halfEdge = 1`). -/
def figureEightLoopCode : PDCode 1 := kink.mirror

@[simp]
theorem figureEightLoopCode_halfEdge : figureEightLoopCode.halfEdge = 1 := by
  simp [figureEightLoopCode]

/-- `figureEightLoopCode` is planar. -/
theorem figureEightLoopCode_isPlanar : figureEightLoopCode.IsPlanar := by
  simp [figureEightLoopCode, isPlanar_kink]

/-- `figureEightLoopCode` has exactly `1` link component. -/
theorem figureEightLoopCode_componentCount : figureEightLoopCode.componentCount = 1 := by
  rw [figureEightLoopCode, componentCount_mirror]
  refine reidemeisterEquiv_kink_unknot.componentCount_eq.trans ?_
  rw [componentCount_eq, crossingComponentCount_eq_zero, zero_add,
    ← (OrientedPDCode.unknot true).card_crossinglessComponents,
    OrientedPDCode.crossinglessComponents_unknot]
  rfl

/-- Iterated kink-splicing diagram code on `n ≥ 1` crossings for the general ensemble
`\mathcal{D}_n^{\mathrm{gen}}`. -/
def generalChainCode : (n : ℕ) → 0 < n → PDCode n
  | 0, hn => absurd hn (Nat.lt_irrefl 0)
  | 1, _ => figureEightLoopCode
  | n + 2, _ => (generalChainCode (n + 1) (Nat.succ_pos n)).reidemeisterOne 0 false

/-- `generalChainCode n hn` is standardly half-edge labelled (`halfEdge = 1`). -/
theorem generalChainCode_halfEdge {n : ℕ} (hn : 0 < n) :
    (generalChainCode n hn).halfEdge = 1 := by
  match n with
  | 0 => exact absurd hn (Nat.lt_irrefl 0)
  | 1 => exact figureEightLoopCode_halfEdge
  | k + 2 =>
    rw [generalChainCode, reidemeisterOne_halfEdge, generalChainCode_halfEdge (Nat.succ_pos k)]
    ext x
    simp

/-- `generalChainCode n hn` is planar for every `n ≥ 1`. -/
theorem generalChainCode_isPlanar {n : ℕ} (hn : 0 < n) :
    (generalChainCode n hn).IsPlanar := by
  match n with
  | 0 => exact absurd hn (Nat.lt_irrefl 0)
  | 1 => exact figureEightLoopCode_isPlanar
  | k + 2 =>
    rw [generalChainCode, isPlanar_reidemeisterOne]
    exact generalChainCode_isPlanar (Nat.succ_pos k)

/-- `generalChainCode n hn` has `1` link component for every `n ≥ 1`. -/
theorem generalChainCode_componentCount {n : ℕ} (hn : 0 < n) :
    (generalChainCode n hn).componentCount = 1 := by
  match n with
  | 0 => exact absurd hn (Nat.lt_irrefl 0)
  | 1 => exact figureEightLoopCode_componentCount
  | k + 2 =>
    have hprev := generalChainCode_componentCount (Nat.succ_pos k)
    rw [generalChainCode, componentCount_eq, crossingComponentCount_reidemeisterOne,
      reidemeisterOne_crossinglessComponentCount, ← componentCount_eq]
    exact hprev

/-- `figureEightLoopCode` is unoriented Reidemeister equivalent to the `0`-crossing unknot. -/
theorem figureEightLoopCode_reidemeisterEquiv_unknot :
    PDCode.ReidemeisterEquiv figureEightLoopCode (OrientedPDCode.unknot true).toPDCode := by
  have h1 : PDCode.ReidemeisterEquiv kink.mirror ((OrientedPDCode.unknot true).toPDCode).mirror :=
    reidemeisterEquiv_kink_unknot.mirror
  have h2 : ((OrientedPDCode.unknot true).toPDCode).mirror =
      (OrientedPDCode.unknot true).toPDCode := PDCode.mirror_eq_self_of_zero_crossings _
  simpa [figureEightLoopCode, h2] using h1

/-- `generalChainCode n hn` is unoriented Reidemeister equivalent to the `0`-crossing unknot
for every `n ≥ 1`. -/
theorem generalChainCode_reidemeisterEquiv_unknot {n : ℕ} (hn : 0 < n) :
    PDCode.ReidemeisterEquiv (generalChainCode n hn) (OrientedPDCode.unknot true).toPDCode := by
  match n with
  | 0 => exact absurd hn (Nat.lt_irrefl 0)
  | 1 => exact figureEightLoopCode_reidemeisterEquiv_unknot
  | k + 2 =>
    rw [generalChainCode]
    exact (PDCode.reidemeisterEquiv_reidemeisterOne _ 0 false).symm.trans
      (generalChainCode_reidemeisterEquiv_unknot (Nat.succ_pos k))

end GeneralChain

section TwistCode

/-- Helper pairing `(i, s)` to its partner in the `n`-crossing doubled-twist knot shadow `T_n`
for `n ≥ 3`. -/
private def twistPairCoord (n : ℕ) (hn : 3 ≤ n) (p : Fin n × Fin 4) : Fin n × Fin 4 :=
  let i := p.1.val
  have hi : i < n := p.1.isLt
  if i = 0 then
    match p.2 with
    | 0 => (⟨2, by omega⟩, 0)
    | 1 => (⟨n - 1, by omega⟩, 3)
    | 2 => (⟨1, by omega⟩, 1)
    | 3 => (⟨1, by omega⟩, 0)
  else if i = 1 then
    match p.2 with
    | 0 => (⟨0, by omega⟩, 3)
    | 1 => (⟨0, by omega⟩, 2)
    | 2 => (⟨n - 1, by omega⟩, 2)
    | 3 => (⟨2, by omega⟩, 1)
  else
    match p.2 with
    | 0 => if i = 2 then (⟨0, by omega⟩, 0) else (⟨i - 1, by omega⟩, 3)
    | 1 => (⟨i - 1, by omega⟩, if i = 2 then 3 else 2)
    | 2 => if hlast : i + 1 < n then (⟨i + 1, hlast⟩, 1) else (⟨1, by omega⟩, 2)
    | 3 => if hlast : i + 1 < n then (⟨i + 1, hlast⟩, 0) else (⟨0, by omega⟩, 1)

private theorem fin4_or (s : Fin 4) : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by
  fin_cases s <;> decide

private theorem twistPairCoord_invol {n : ℕ} (hn : 3 ≤ n) (p : Fin n × Fin 4) :
    twistPairCoord n hn (twistPairCoord n hn p) = p := by
  rcases p with ⟨⟨i, hi⟩, s⟩
  rcases fin4_or s with rfl | rfl | rfl | rfl
  · by_cases h0 : i = 0; · subst h0; simp [twistPairCoord]
    by_cases h1 : i = 1; · subst h1; simp [twistPairCoord]
    by_cases h2 : i = 2; · subst h2; simp [twistPairCoord]
    simp only [twistPairCoord, h0, h1, h2, ↓reduceIte, show i - 1 ≠ 0 by omega,
      show i - 1 ≠ 1 by omega, show i - 1 + 1 < n by omega, ↓reduceDIte]
    exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
  · by_cases h0 : i = 0
    · subst h0
      simp only [twistPairCoord, ↓reduceIte, show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega,
        show ¬ (n - 1 + 1 < n) by omega, ↓reduceDIte]
    by_cases h1 : i = 1; · subst h1; simp [twistPairCoord]
    by_cases h2 : i = 2; · subst h2; simp [twistPairCoord]
    simp only [twistPairCoord, h0, h1, h2, ↓reduceIte, show i - 1 ≠ 0 by omega,
      show i - 1 ≠ 1 by omega, show i - 1 + 1 < n by omega, ↓reduceDIte]
    exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
  · by_cases h0 : i = 0; · subst h0; simp [twistPairCoord]
    by_cases h1 : i = 1
    · subst h1
      simp only [twistPairCoord, h0, ↓reduceIte, show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega,
        show ¬ (n - 1 + 1 < n) by omega, ↓reduceDIte]
    by_cases hl : i + 1 < n
    · simp only [twistPairCoord, h0, h1, hl, ↓reduceIte, ↓reduceDIte, show i + 1 ≠ 0 by omega,
        show i + 1 ≠ 1 by omega, show i + 1 ≠ 2 by omega]; rfl
    · simp only [twistPairCoord, h0, h1, hl, ↓reduceIte, ↓reduceDIte]
      exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
  · by_cases h0 : i = 0; · subst h0; simp [twistPairCoord]
    by_cases h1 : i = 1; · subst h1; simp [twistPairCoord]
    by_cases hl : i + 1 < n
    · simp only [twistPairCoord, h0, h1, hl, ↓reduceIte, ↓reduceDIte, show i + 1 ≠ 0 by omega,
        show i + 1 ≠ 1 by omega, show i + 1 ≠ 2 by omega]; rfl
    · simp only [twistPairCoord, h0, h1, hl, ↓reduceIte, ↓reduceDIte]
      exact Prod.ext (Fin.ext (by dsimp; omega)) rfl

private theorem twistPairCoord_ne {n : ℕ} (hn : 3 ≤ n) (p : Fin n × Fin 4) :
    (twistPairCoord n hn p).1 ≠ p.1 := by
  rcases p with ⟨⟨i, hi⟩, s⟩
  rcases fin4_or s with rfl | rfl | rfl | rfl
  · by_cases h0 : i = 0; · subst h0; simp [twistPairCoord]
    by_cases h1 : i = 1; · subst h1; simp [twistPairCoord]
    by_cases h2 : i = 2; · subst h2; simp [twistPairCoord]
    simp [twistPairCoord, h0, h1, h2, Fin.ext_iff]; omega
  · by_cases h0 : i = 0; · subst h0; simp [twistPairCoord, Fin.ext_iff]; omega
    by_cases h1 : i = 1; · subst h1; simp [twistPairCoord]
    simp [twistPairCoord, h0, h1, Fin.ext_iff]; omega
  · by_cases h0 : i = 0; · subst h0; simp [twistPairCoord]
    by_cases h1 : i = 1; · subst h1; simp [twistPairCoord, Fin.ext_iff]; omega
    by_cases hl : i + 1 < n
    · simp [twistPairCoord, h0, h1, hl, Fin.ext_iff]
    · simp [twistPairCoord, h0, h1, hl, Fin.ext_iff]; omega
  · by_cases h0 : i = 0; · subst h0; simp [twistPairCoord]
    by_cases h1 : i = 1; · subst h1; simp [twistPairCoord]
    by_cases hl : i + 1 < n
    · simp [twistPairCoord, h0, h1, hl, Fin.ext_iff]
    · simp [twistPairCoord, h0, h1, hl, Fin.ext_iff]; omega

private def twistMatching (n : ℕ) (hn : 3 ≤ n) : PerfectMatching (Fin (4 * n)) :=
  let f : Fin (4 * n) → Fin (4 * n) :=
    fun h ↦ crossingSlotEquiv n (twistPairCoord n hn ((crossingSlotEquiv n).symm h))
  have hinv : Function.Involutive f := fun h ↦ by simp [f, twistPairCoord_invol]
  ⟨⟨f, f, hinv, hinv⟩, isPerfectMatching_iff.mpr ⟨hinv, fun x heq ↦ by
    change f x = x at heq
    have h1 := congrArg (fun z : Fin (4 * n) ↦ ((crossingSlotEquiv n).symm z).1) heq
    simp only [f, Equiv.symm_apply_apply] at h1
    exact twistPairCoord_ne hn ((crossingSlotEquiv n).symm x) h1⟩⟩

/-- Explicit `n`-crossing reduced planar `1`-component twist-knot diagram code `T_n`
(`halfEdge = 1`, `3 ≤ n`) for the reduced ensemble `\mathcal{D}_n^{\mathrm{red}}`. -/
def twistCode (n : ℕ) (hn : 3 ≤ n) : PDCode n where
  halfEdge := 1
  edgePair := twistMatching n hn
  crossinglessComponentCount := 0
  overPair := fun _ ↦ false

@[simp]
theorem twistCode_halfEdge (n : ℕ) (hn : 3 ≤ n) : (twistCode n hn).halfEdge = 1 := by rfl

@[simp]
theorem twistCode_crossinglessComponentCount (n : ℕ) (hn : 3 ≤ n) :
    (twistCode n hn).crossinglessComponentCount = 0 := by rfl

private theorem twistCode_edgePair_crossing (n : ℕ) (hn : 3 ≤ n) (i : Fin n) (s : Fin 4) :
    (twistCode n hn).edgePair.val (crossingSlotEquiv n (i, s)) =
      crossingSlotEquiv n (twistPairCoord n hn (i, s)) := by
  simp [twistCode, twistMatching]

private theorem twistCode_crossing (n : ℕ) (hn : 3 ≤ n) (i : Fin n) (s : Fin 4) :
    (twistCode n hn).crossing i s = crossingSlotEquiv n (i, s) := by
  simp [crossing_apply]

private theorem twistCode_facePerm_crossing (n : ℕ) (hn : 3 ≤ n) (i : Fin n) (s : Fin 4) :
    (twistCode n hn).facePerm (crossingSlotEquiv n (i, s)) =
      crossingSlotEquiv n (twistPairCoord n hn (i, s + 1)) := by
  rw [facePerm_def, Perm.mul_apply, ← twistCode_crossing n hn, crossingRotation_apply_crossing,
    twistCode_crossing, twistCode_edgePair_crossing]

private theorem twistCode_componentPerm_crossing (n : ℕ) (hn : 3 ≤ n) (i : Fin n) (s : Fin 4) :
    (twistCode n hn).componentPerm (crossingSlotEquiv n (i, s)) =
      crossingSlotEquiv n ((twistPairCoord n hn (i, s)).1, (twistPairCoord n hn (i, s)).2 + 2) := by
  rw [componentPerm_def, Perm.mul_apply, twistCode_edgePair_crossing, ← twistCode_crossing n hn,
    crossingTurn_apply_crossing, twistCode_crossing]

private theorem twistCode_componentPerm_sameCycle_chain (n : ℕ) (hn : 3 ≤ n) :
    ∀ k : ℕ, 2 ≤ k → (hkn : k < n) →
      let κ := (twistCode n hn).componentPerm
      let r0 := crossingSlotEquiv n (⟨0, by omega⟩, 0)
      let r1 := crossingSlotEquiv n (⟨0, by omega⟩, 2)
      κ.SameCycle r0 (crossingSlotEquiv n (⟨k, hkn⟩, if k % 2 = 0 then 2 else 3)) ∧
      κ.SameCycle r1 (crossingSlotEquiv n (⟨k, hkn⟩, if k % 2 = 0 then 3 else 2)) ∧
      κ.SameCycle (crossingSlotEquiv n (⟨k, hkn⟩, if k % 2 = 0 then 1 else 0))
        (crossingSlotEquiv n (⟨2, by omega⟩, 1)) ∧
      κ.SameCycle (crossingSlotEquiv n (⟨k, hkn⟩, if k % 2 = 0 then 0 else 1))
        (crossingSlotEquiv n (⟨2, by omega⟩, 0)) := by
  intro k hk2
  set κ := (twistCode n hn).componentPerm
  have hstep (i : Fin n) (s : Fin 4) :
      κ (crossingSlotEquiv n (i, s)) =
        crossingSlotEquiv n ((twistPairCoord n hn (i, s)).1, (twistPairCoord n hn (i, s)).2 + 2) :=
    twistCode_componentPerm_crossing n hn i s
  induction k, hk2 using Nat.le_induction with
  | base =>
    intro hkn; dsimp only
    refine ⟨⟨1, ?_⟩, ⟨2, ?_⟩, SameCycle.refl _ _, SameCycle.refl _ _⟩
    · rw [zpow_one, hstep]; simp [twistPairCoord]
    · have h02 : κ (crossingSlotEquiv n (⟨0, by omega⟩, 2)) =
          crossingSlotEquiv n (⟨1, by omega⟩, 3) := by rw [hstep]; simp [twistPairCoord]
      have h13 : κ (crossingSlotEquiv n (⟨1, by omega⟩, 3)) =
          crossingSlotEquiv n (⟨2, hkn⟩, 3) := by rw [hstep]; simp [twistPairCoord]
      change (κ ^ (2 : ℕ)) _ = _
      rw [sq, Perm.mul_apply, h02, h13]; rfl
  | succ k hk ih =>
    intro hkn; dsimp only
    have hk_lt : k < n := by omega
    obtain ⟨ih0, ih1, ih2, ih3⟩ := ih hk_lt
    have hk0 : k ≠ 0 := by omega
    have hk1 : k ≠ 1 := by omega
    have hk1_2 : k + 1 ≠ 2 := by omega
    have hstep_fwd (s : Fin 4) (hs : s = 2 ∨ s = 3) :
        κ (crossingSlotEquiv n (⟨k, hk_lt⟩, s)) =
          crossingSlotEquiv n (⟨k + 1, hkn⟩, if s = 2 then 3 else 2) := by
      rw [hstep]; rcases hs with rfl | rfl <;> simp [twistPairCoord, hk0, hk1, hkn]
    have hstep_bwd (s : Fin 4) (hs : s = 0 ∨ s = 1) :
        κ (crossingSlotEquiv n (⟨k + 1, hkn⟩, s)) =
          crossingSlotEquiv n (⟨k, hk_lt⟩, if s = 0 then 1 else 0) := by
      rw [hstep]; rcases hs with rfl | rfl <;> simp [twistPairCoord, hk0, hk1_2]
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · simp only [show k % 2 = 0 by omega, ↓reduceIte, show (k + 1) % 2 = 1 by omega,
        show (1 : ℕ) ≠ 0 by omega] at ih0 ih1 ih2 ih3 ⊢
      refine ⟨ih0.trans ⟨1, by simpa using hstep_fwd 2 (.inl rfl)⟩,
        ih1.trans ⟨1, by simpa using hstep_fwd 3 (.inr rfl)⟩,
        SameCycle.trans ⟨1, by simpa using hstep_bwd 0 (.inl rfl)⟩ ih2,
        SameCycle.trans ⟨1, by simpa using hstep_bwd 1 (.inr rfl)⟩ ih3⟩
    · simp only [show k % 2 = 1 by omega, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte,
        show (k + 1) % 2 = 0 by omega] at ih0 ih1 ih2 ih3 ⊢
      refine ⟨ih0.trans ⟨1, by simpa using hstep_fwd 3 (.inr rfl)⟩,
        ih1.trans ⟨1, by simpa using hstep_fwd 2 (.inl rfl)⟩,
        SameCycle.trans ⟨1, by simpa using hstep_bwd 1 (.inr rfl)⟩ ih2,
        SameCycle.trans ⟨1, by simpa using hstep_bwd 0 (.inl rfl)⟩ ih3⟩

/-- `twistCode n hn` has `1` link component for every `n ≥ 3`. -/
theorem twistCode_componentCount (n : ℕ) (hn : 3 ≤ n) :
    (twistCode n hn).componentCount = 1 := by
  have hcc : (twistCode n hn).crossingComponentCount = 1 := by
    rw [crossingComponentCount_eq_one_iff]
    set κ := (twistCode n hn).componentPerm
    set r0 := crossingSlotEquiv n (⟨0, by omega⟩, 0) with hr0
    set r1 := crossingSlotEquiv n (⟨0, by omega⟩, 2) with hr1
    have hstep (i : Fin n) (s : Fin 4) :
        κ (crossingSlotEquiv n (i, s)) = crossingSlotEquiv n
          ((twistPairCoord n hn (i, s)).1, (twistPairCoord n hn (i, s)).2 + 2) :=
      twistCode_componentPerm_crossing n hn i s
    have hchain := twistCode_componentPerm_sameCycle_chain n hn
    obtain ⟨hL0, hL1, _, _⟩ := hchain (n - 1) (by omega) (by omega)
    have h03 : κ.SameCycle (crossingSlotEquiv n (⟨0, by omega⟩, 3))
        (crossingSlotEquiv n (⟨1, by omega⟩, 2)) :=
      ⟨1, by rw [zpow_one, hstep]; simp [twistPairCoord]⟩
    have h10 : κ.SameCycle (crossingSlotEquiv n (⟨1, by omega⟩, 0))
        (crossingSlotEquiv n (⟨0, by omega⟩, 1)) :=
      ⟨1, by rw [zpow_one, hstep]; simp [twistPairCoord]⟩
    have h11 : κ.SameCycle (crossingSlotEquiv n (⟨1, by omega⟩, 1)) r0 :=
      ⟨1, by rw [zpow_one, hstep, hr0]; simp [twistPairCoord]⟩
    have h20 : κ.SameCycle (crossingSlotEquiv n (⟨2, by omega⟩, 0)) r1 :=
      ⟨1, by rw [zpow_one, hstep, hr1]; simp [twistPairCoord]⟩
    have h21 : κ.SameCycle (crossingSlotEquiv n (⟨2, by omega⟩, 1))
        (crossingSlotEquiv n (⟨1, by omega⟩, 1)) :=
      ⟨1, by rw [zpow_one, hstep]; simp [twistPairCoord]⟩
    have hr1_13 : κ.SameCycle r1 (crossingSlotEquiv n (⟨1, by omega⟩, 3)) :=
      ⟨1, by rw [zpow_one, hr1, hstep]; simp [twistPairCoord]⟩
    have hnl2 : κ.SameCycle (crossingSlotEquiv n (⟨n - 1, by omega⟩, 2))
        (crossingSlotEquiv n (⟨1, by omega⟩, 0)) :=
      ⟨1, by rw [zpow_one, hstep]; simp [twistPairCoord, show n - 1 ≠ 0 by omega,
        show n - 1 ≠ 1 by omega, show ¬ (n - 1 + 1 < n) by omega]⟩
    have hnl3 : κ.SameCycle (crossingSlotEquiv n (⟨n - 1, by omega⟩, 3))
        (crossingSlotEquiv n (⟨0, by omega⟩, 3)) :=
      ⟨1, by rw [zpow_one, hstep]; simp [twistPairCoord, show n - 1 ≠ 0 by omega,
        show n - 1 ≠ 1 by omega, show ¬ (n - 1 + 1 < n) by omega]⟩
    have h_or (x : Fin (4 * n)) : κ.SameCycle r0 x ∨ κ.SameCycle r1 x := by
      obtain ⟨⟨⟨i, hi⟩, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
      by_cases hi2 : 2 ≤ i
      · obtain ⟨hc0, hc1, hc2, hc3⟩ := hchain i hi2 hi
        rcases Nat.even_or_odd i with ⟨j, hj⟩ | ⟨j, hj⟩
        · simp only [show i % 2 = 0 by omega, ↓reduceIte] at hc0 hc1 hc2 hc3
          fin_cases s
          · exact .inr ((hc3.trans h20).symm)
          · exact .inl (h11.symm.trans (h21.symm.trans hc2.symm))
          · exact .inl hc0
          · exact .inr hc1
        · simp only [show i % 2 = 1 by omega, show (1 : ℕ) ≠ 0 by omega,
            ↓reduceIte] at hc0 hc1 hc2 hc3
          fin_cases s
          · exact .inl (h11.symm.trans (h21.symm.trans hc2.symm))
          · exact .inr ((hc3.trans h20).symm)
          · exact .inr hc1
          · exact .inl hc0
      · rcases Nat.even_or_odd (n - 1) with ⟨m, hm⟩ | ⟨m, hm⟩
        · simp only [show (n - 1) % 2 = 0 by omega, ↓reduceIte] at hL0 hL1
          by_cases h0 : i = 0
          · subst h0; fin_cases s
            · exact .inl (SameCycle.refl _ _)
            · exact .inl ((hL0.trans hnl2).trans h10)
            · exact .inr (SameCycle.refl _ _)
            · exact .inr (hL1.trans hnl3)
          · have h1 : i = 1 := by omega
            subst h1; fin_cases s
            · exact .inl (hL0.trans hnl2)
            · exact .inl h11.symm
            · exact .inr ((hL1.trans hnl3).trans h03)
            · exact .inr hr1_13
        · simp only [show (n - 1) % 2 = 1 by omega, show (1 : ℕ) ≠ 0 by omega,
            ↓reduceIte] at hL0 hL1
          by_cases h0 : i = 0
          · subst h0; fin_cases s
            · exact .inl (SameCycle.refl _ _)
            · exact .inr ((hL1.trans hnl2).trans h10)
            · exact .inr (SameCycle.refl _ _)
            · exact .inl (hL0.trans hnl3)
          · have h1 : i = 1 := by omega
            subst h1; fin_cases s
            · exact .inr (hL1.trans hnl2)
            · exact .inl h11.symm
            · exact .inl ((hL0.trans hnl3).trans h03)
            · exact .inr hr1_13
    classical
    let Q := Quotient (SameCycle.setoid κ)
    let _ : Fintype Q := @Quotient.fintype _ _ (SameCycle.setoid κ)
      (inferInstanceAs (DecidableRel κ.SameCycle))
    let q0 : Q := Quotient.mk _ r0
    let q1 : Q := Quotient.mk _ r1
    have hne : q0 ≠ q1 := fun heq ↦ by
      have hsc : κ.SameCycle r0 r1 := Quotient.exact heq
      have hcon := (twistCode n hn).not_sameCycle_componentPerm_crossingTurn r0
      have hr1_eq : (twistCode n hn).crossingTurn r0 = r1 := by
        rw [hr0, hr1, ← twistCode_crossing n hn, crossingTurn_apply_crossing, twistCode_crossing]
        rfl
      exact hcon (hr1_eq ▸ hsc)
    have huniv : ({q0, q1} : Finset Q) = Finset.univ := by
      refine Finset.eq_univ_of_forall fun q ↦ ?_
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      rcases h_or x with h0 | h1
      · exact Finset.mem_insert.mpr (.inl (Quotient.sound h0.symm))
      · exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (Quotient.sound h1.symm)))
    rw [orbitCount_def, Nat.card_eq_fintype_card, ← Finset.card_univ, ← huniv,
      Finset.card_pair hne]
  rw [componentCount_eq, hcc, twistCode_crossinglessComponentCount]

private def twistFaceLabel (n : ℕ) (hn : 3 ≤ n) (h : Fin (4 * n)) : Fin (n + 2) :=
  let c := (crossingSlotEquiv n).symm h
  let i := c.1.val
  have hi : i < n := c.1.isLt
  if i = 0 then
    match c.2 with
    | 0 => ⟨3, by omega⟩
    | 1 => ⟨2, by omega⟩
    | 2 => ⟨0, by omega⟩
    | 3 => ⟨1, by omega⟩
  else if i = 1 then
    match c.2 with
    | 0 => ⟨0, by omega⟩
    | 1 => ⟨2, by omega⟩
    | 2 => ⟨4, by omega⟩
    | 3 => ⟨1, by omega⟩
  else
    match c.2 with
    | 0 => if i = 2 then ⟨1, by omega⟩ else ⟨i + 2, by omega⟩
    | 1 => ⟨4, by omega⟩
    | 2 => if _ : i + 1 < n then ⟨i + 3, by omega⟩ else ⟨2, by omega⟩
    | 3 => ⟨3, by omega⟩

private theorem twistFaceLabel_facePerm (n : ℕ) (hn : 3 ≤ n) (h : Fin (4 * n)) :
    twistFaceLabel n hn ((twistCode n hn).facePerm h) = twistFaceLabel n hn h := by
  obtain ⟨⟨⟨i, hi⟩, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective h
  rcases fin4_or s with rfl | rfl | rfl | rfl
  · rw [twistCode_facePerm_crossing]; simp only [twistFaceLabel, Equiv.symm_apply_apply]
    by_cases h0 : i = 0
    · subst h0; simp [twistPairCoord, show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega]
    by_cases h1 : i = 1; · subst h1; simp [twistPairCoord]
    by_cases h2 : i = 2; · subst h2; simp [twistPairCoord]
    simp only [show (0 : Fin 4) + 1 = 1 by decide, twistPairCoord, h0, h1, h2, ↓reduceIte,
      show i - 1 ≠ 0 by omega, show i - 1 ≠ 1 by omega, show i - 1 + 1 < n by omega, ↓reduceDIte]
    exact Fin.ext (by dsimp; omega)
  · rw [twistCode_facePerm_crossing]; simp only [twistFaceLabel, Equiv.symm_apply_apply]
    by_cases h0 : i = 0; · subst h0; simp [twistPairCoord]
    by_cases h1 : i = 1
    · subst h1
      simp [twistPairCoord, show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega,
        show ¬ (n - 1 + 1 < n) by omega]
    by_cases hl : i + 1 < n <;> simp [twistPairCoord, h0, h1, hl]
  · rw [twistCode_facePerm_crossing]; simp only [twistFaceLabel, Equiv.symm_apply_apply]
    by_cases h0 : i = 0; · subst h0; simp [twistPairCoord]
    by_cases h1 : i = 1; · subst h1; simp [twistPairCoord]
    by_cases hl : i + 1 < n
    · simp only [show (2 : Fin 4) + 1 = 3 by decide, twistPairCoord, h0, h1, hl, ↓reduceIte,
        ↓reduceDIte, show i + 1 ≠ 0 by omega, show i + 1 ≠ 1 by omega, show i + 1 ≠ 2 by omega]
    · simp [twistPairCoord, h0, h1, hl]
  · rw [twistCode_facePerm_crossing]; simp only [twistFaceLabel, Equiv.symm_apply_apply]
    by_cases h0 : i = 0; · subst h0; simp [twistPairCoord]
    by_cases h1 : i = 1; · subst h1; simp [twistPairCoord]
    by_cases h2 : i = 2; · subst h2; simp [twistPairCoord]
    simp [twistPairCoord, h0, h1, h2, show i - 1 ≠ 0 by omega, show i - 1 ≠ 1 by omega]

private noncomputable def twistFaceEquiv (n : ℕ) (hn : 3 ≤ n) :
    Quotient (SameCycle.setoid (twistCode n hn).facePerm) ≃ Fin (n + 2) :=
  let φ := (twistCode n hn).facePerm
  let f : Fin (4 * n) → Fin (n + 2) := twistFaceLabel n hn
  let toFun : Quotient (SameCycle.setoid φ) → Fin (n + 2) :=
    Quotient.lift f fun a b hab ↦
      (SameCycle.map_of_forall_sameCycle_apply (π := (1 : Perm (Fin (n + 2)))) (g := f)
        (fun z ↦ by simpa using (twistFaceLabel_facePerm n hn z).symm) hab).eq_of_left rfl
  let rep : Fin (n + 2) → Fin (4 * n) := fun l ↦
    if l.val = 0 then crossingSlotEquiv n (⟨0, by omega⟩, 2)
    else if l.val = 1 then crossingSlotEquiv n (⟨0, by omega⟩, 3)
    else if l.val = 2 then crossingSlotEquiv n (⟨0, by omega⟩, 1)
    else if l.val = 3 then crossingSlotEquiv n (⟨0, by omega⟩, 0)
    else if l.val = 4 then crossingSlotEquiv n (⟨1, by omega⟩, 2)
    else crossingSlotEquiv n (⟨l.val - 3, by have := l.isLt; omega⟩, 2)
  have hstep (i : Fin n) (s : Fin 4) :
      φ (crossingSlotEquiv n (i, s)) = crossingSlotEquiv n (twistPairCoord n hn (i, s + 1)) :=
    twistCode_facePerm_crossing n hn i s
  have hinv_f (l : Fin (n + 2)) : f (rep l) = l := by
    rcases l with ⟨k, hk⟩
    by_cases k0 : k = 0; · subst k0; simp [f, rep, twistFaceLabel]
    by_cases k1 : k = 1; · subst k1; simp [f, rep, twistFaceLabel]
    by_cases k2 : k = 2; · subst k2; simp [f, rep, twistFaceLabel]
    by_cases k3 : k = 3; · subst k3; simp [f, rep, twistFaceLabel]
    by_cases k4 : k = 4; · subst k4; simp [f, rep, twistFaceLabel]
    simp only [rep, k0, k1, k2, k3, k4, ↓reduceIte, f, twistFaceLabel, Equiv.symm_apply_apply,
      show k - 3 ≠ 0 by omega, show k - 3 ≠ 1 by omega, show k - 3 + 1 < n by omega, ↓reduceDIte]
    exact Fin.ext (by dsimp; omega)
  have hsame_rep (x : Fin (4 * n)) : φ.SameCycle (rep (f x)) x := by
    obtain ⟨⟨⟨i, hi⟩, s⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
    have hf3 : ∀ m : ℕ, (hm2 : 2 ≤ m) → (hmn : m < n) →
        φ.SameCycle (crossingSlotEquiv n (⟨0, by omega⟩, 0))
          (crossingSlotEquiv n (⟨m, hmn⟩, 3)) := by
      intro m hm2 hmn
      have hd : ∀ d : ℕ, (hdn : 2 + d < n) →
          φ.SameCycle (crossingSlotEquiv n (⟨0, by omega⟩, 0))
            (crossingSlotEquiv n (⟨n - 1 - d, by omega⟩, 3)) := by
        intro d hdn
        induction d with
        | zero => exact ⟨1, by rw [zpow_one, hstep]; simp [twistPairCoord]⟩
        | succ d ih =>
          refine (ih (by omega)).trans ⟨1, ?_⟩
          rw [zpow_one, hstep]
          simp only [show (3 : Fin 4) + 1 = 0 by decide, twistPairCoord,
            show n - 1 - d ≠ 0 by omega, show n - 1 - d ≠ 1 by omega,
            show n - 1 - d ≠ 2 by omega, ↓reduceIte, EmbeddingLike.apply_eq_iff_eq]
          exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
      simpa [show n - 1 - (n - 1 - m) = m by omega] using hd (n - 1 - m) (by omega)
    have hf4 : ∀ m : ℕ, (hm2 : 2 ≤ m) → (hmn : m < n) →
        φ.SameCycle (crossingSlotEquiv n (⟨1, by omega⟩, 2))
          (crossingSlotEquiv n (⟨m, hmn⟩, 1)) := by
      intro m hm2 hmn
      induction m, hm2 using Nat.le_induction with
      | base => exact ⟨1, by rw [zpow_one, hstep]; simp [twistPairCoord]⟩
      | succ m hm ih =>
        refine (ih (by omega)).trans ⟨1, ?_⟩
        rw [zpow_one, hstep]; simp [twistPairCoord, show m ≠ 0 by omega, show m ≠ 1 by omega, hmn]
    by_cases h0 : i = 0
    · subst h0
      rcases fin4_or s with rfl | rfl | rfl | rfl <;> simp [f, rep, twistFaceLabel, SameCycle.refl]
    by_cases h1 : i = 1
    · subst h1
      rcases fin4_or s with rfl | rfl | rfl | rfl
      · refine ⟨1, ?_⟩; rw [zpow_one]; simp [f, rep, twistFaceLabel, hstep, twistPairCoord]
      · refine ⟨1, ?_⟩; rw [zpow_one]; simp [f, rep, twistFaceLabel, hstep, twistPairCoord]
      · simp [f, rep, twistFaceLabel, SameCycle.refl]
      · have hfx : rep (f (crossingSlotEquiv n (⟨1, hi⟩, 3))) =
            crossingSlotEquiv n (⟨0, by omega⟩, 3) := by simp [f, rep, twistFaceLabel]
        rw [hfx]; refine ⟨2, ?_⟩; change (φ ^ (2 : ℕ)) _ = _
        rw [sq, Perm.mul_apply, hstep, show (3 : Fin 4) + 1 = 0 by decide]
        simp only [twistPairCoord, ↓reduceIte]; rw [hstep]; simp [twistPairCoord]
    · have hi2 : 2 ≤ i := by omega
      rcases fin4_or s with rfl | rfl | rfl | rfl
      · by_cases hi2' : i = 2
        · subst hi2'
          have hfx : rep (f (crossingSlotEquiv n (⟨2, hi⟩, 0))) =
              crossingSlotEquiv n (⟨0, by omega⟩, 3) := by simp [f, rep, twistFaceLabel]
          rw [hfx]; exact ⟨1, by rw [zpow_one, hstep]; simp [twistPairCoord]⟩
        · have hfx : rep (f (crossingSlotEquiv n (⟨i, hi⟩, 0))) =
              crossingSlotEquiv n (⟨i - 1, by omega⟩, 2) := by
            simp only [f, twistFaceLabel, Equiv.symm_apply_apply, h0, h1, hi2', ↓reduceIte, rep,
              show i + 2 ≠ 0 by omega, show i + 2 ≠ 1 by omega, show i + 2 ≠ 2 by omega,
              show i + 2 ≠ 3 by omega, show i + 2 ≠ 4 by omega]
            exact congrArg (fun k : Fin n ↦ crossingSlotEquiv n (k, 2)) (Fin.ext (by dsimp; omega))
          rw [hfx]; refine ⟨1, ?_⟩
          rw [zpow_one, hstep, show (2 : Fin 4) + 1 = 3 by decide]
          simp only [twistPairCoord, show i - 1 ≠ 0 by omega, show i - 1 ≠ 1 by omega,
            show i - 1 + 1 < n by omega, ↓reduceIte, ↓reduceDIte, EmbeddingLike.apply_eq_iff_eq]
          exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
      · have hfx : rep (f (crossingSlotEquiv n (⟨i, hi⟩, 1))) =
            crossingSlotEquiv n (⟨1, by omega⟩, 2) := by simp [f, rep, twistFaceLabel, h0, h1]
        rw [hfx]; exact hf4 i hi2 hi
      · by_cases hil : i + 1 < n
        · have hfx : rep (f (crossingSlotEquiv n (⟨i, hi⟩, 2))) =
              crossingSlotEquiv n (⟨i, hi⟩, 2) := by
            simp only [f, twistFaceLabel, Equiv.symm_apply_apply, h0, h1, hil, ↓reduceIte,
              ↓reduceDIte, rep, show i + 3 ≠ 0 by omega, show i + 3 ≠ 1 by omega,
              show i + 3 ≠ 2 by omega, show i + 3 ≠ 3 by omega, show i + 3 ≠ 4 by omega]; rfl
          rw [hfx]
        · have hfx : rep (f (crossingSlotEquiv n (⟨i, hi⟩, 2))) =
              crossingSlotEquiv n (⟨0, by omega⟩, 1) := by
            simp [f, rep, twistFaceLabel, h0, h1, hil]
          rw [hfx]; refine ⟨2, ?_⟩; change (φ ^ (2 : ℕ)) _ = _
          rw [sq, Perm.mul_apply, hstep, show (1 : Fin 4) + 1 = 2 by decide]
          simp only [twistPairCoord, ↓reduceIte]; rw [hstep, show (1 : Fin 4) + 1 = 2 by decide]
          simp only [twistPairCoord, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte,
            EmbeddingLike.apply_eq_iff_eq]
          exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
      · have hfx : rep (f (crossingSlotEquiv n (⟨i, hi⟩, 3))) =
            crossingSlotEquiv n (⟨0, by omega⟩, 0) := by simp [f, rep, twistFaceLabel, h0, h1]
        rw [hfx]; exact hf3 i hi2 hi
  { toFun := toFun
    invFun := fun l ↦ Quotient.mk _ (rep l)
    left_inv := Quotient.ind fun x ↦ Quotient.sound (hsame_rep x)
    right_inv := hinv_f }

/-- `twistCode n hn` is planar (`faceCount = n + 2`) for every `n ≥ 3`. -/
theorem twistCode_isPlanar (n : ℕ) (hn : 3 ≤ n) : (twistCode n hn).IsPlanar := by
  have hcc : (twistCode n hn).crossingComponentCount = 1 := by
    have := twistCode_componentCount n hn
    rw [componentCount_eq, twistCode_crossinglessComponentCount] at this; exact this
  have hconn := isConnected_toPermutationTriple_of_crossingComponentCount_eq_one hcc
  rw [isPlanar_iff_faceCount_eq_of_isConnected hconn, faceCount_def, orbitCount_def,
    Nat.card_congr (twistFaceEquiv n hn), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `twistCode n hn` is diagrammatically reduced (`IsReduced`) for every `n ≥ 3`. -/
theorem twistCode_isReduced (n : ℕ) (hn : 3 ≤ n) : (twistCode n hn).IsReduced := by
  rw [isReduced_iff_forall_slot]
  intro ⟨i, hi⟩ s
  rw [ne_eq, face_eq_face_iff]
  intro hsame
  have hlabel := (SameCycle.map_of_forall_sameCycle_apply
    (π := (1 : Perm (Fin (n + 2)))) (g := twistFaceLabel n hn)
    (fun z ↦ by simpa using (twistFaceLabel_facePerm n hn z).symm) hsame).eq_of_left rfl
  rw [twistCode_crossing n hn, twistCode_crossing n hn] at hlabel
  rcases fin4_or s with rfl | rfl | rfl | rfl
  · by_cases h0 : i = 0; · subst h0; simp [twistFaceLabel] at hlabel
    by_cases h1 : i = 1; · subst h1; simp [twistFaceLabel] at hlabel
    simp only [show (0 : Fin 4) + 2 = 2 by decide, twistFaceLabel, Equiv.symm_apply_apply,
      h0, h1, ↓reduceIte] at hlabel
    split_ifs at hlabel <;> simp only [Fin.ext_iff] at hlabel <;> omega
  · by_cases h0 : i = 0; · subst h0; simp [twistFaceLabel] at hlabel
    by_cases h1 : i = 1; · subst h1; simp [twistFaceLabel] at hlabel
    simp [show (1 : Fin 4) + 2 = 3 by decide, twistFaceLabel, h0, h1] at hlabel
  · by_cases h0 : i = 0; · subst h0; simp [twistFaceLabel] at hlabel
    by_cases h1 : i = 1; · subst h1; simp [twistFaceLabel] at hlabel
    simp only [show (2 : Fin 4) + 2 = 0 by decide, twistFaceLabel, Equiv.symm_apply_apply,
      h0, h1, ↓reduceIte] at hlabel
    split_ifs at hlabel <;> simp only [Fin.ext_iff] at hlabel <;> omega
  · by_cases h0 : i = 0; · subst h0; simp [twistFaceLabel] at hlabel
    by_cases h1 : i = 1; · subst h1; simp [twistFaceLabel] at hlabel
    simp [show (3 : Fin 4) + 2 = 1 by decide, twistFaceLabel, h0, h1] at hlabel

end TwistCode

/-- Exact non-emptiness classification for Chapman's general (`1 ≤ n`) and reduced (`3 ≤ n`)
rooted planar knot diagram ensembles (`\label{prop:rd-twist-nonempty}`). -/
theorem nonempty_chapmanDiagram_iff (mode : DiagramMode) (n : ℕ) :
    Nonempty (ChapmanDiagram mode n) ↔ mode.threshold ≤ n := by
  constructor
  · rintro ⟨C⟩
    obtain ⟨⟨⟨D, r⟩, _, hplan, hc, hred⟩⟩ := toChapmanDiagram_surjective mode n C
    have hpos : 0 < n := Nat.pos_of_ne_zero fun hn ↦ by subst hn; exact Fin.elim0 r
    cases mode with
    | gen => exact hpos
    | red =>
      have hcc : D.crossingComponentCount = 1 :=
        ((D.componentCount_eq_one_iff_of_pos hpos).mp hc).1
      exact D.three_le_of_isReduced hplan hcc (hred rfl)
  · intro hn
    cases mode with
    | gen =>
      have hpos : 0 < n := hn
      exact ⟨toChapmanDiagram .gen n ⟨⟨generalChainCode n hpos, ⟨0, by omega⟩⟩,
        generalChainCode_halfEdge hpos, generalChainCode_isPlanar hpos,
        generalChainCode_componentCount hpos, fun h ↦ by contradiction⟩⟩
    | red =>
      have h3 : 3 ≤ n := hn
      exact ⟨toChapmanDiagram .red n ⟨⟨twistCode n h3, ⟨0, by omega⟩⟩,
        twistCode_halfEdge n h3, twistCode_isPlanar n h3,
        twistCode_componentCount n h3, fun _ ↦ twistCode_isReduced n h3⟩⟩

end PDCode

/-! ### Canonical Reidemeister knot-type carriers -/

/-- Setoid of oriented Reidemeister equivalence on planar `1`-component oriented PD-codes. -/
@[expose] def OrientedPDCode.knotSetoid :
    Setoid {x : Σ n, OrientedPDCode n // x.2.toPDCode.IsPlanar ∧ x.2.componentCount = 1} where
  r x y := OrientedPDCode.ReidemeisterEquiv x.1.2 y.1.2
  iseqv := ⟨fun x ↦ .refl x.1.2, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Canonical type of oriented knot types, realized as planar `1`-component oriented PD-codes
modulo `TauCeti.OrientedPDCode.ReidemeisterEquiv`. -/
@[expose] def OrientedKnot : Type :=
  Quotient OrientedPDCode.knotSetoid

/-- Setoid of unoriented Reidemeister equivalence on planar `1`-component PD-codes. -/
@[expose] def PDCode.knotSetoid :
    Setoid {x : Σ n, PDCode n // x.2.IsPlanar ∧ x.2.componentCount = 1} where
  r x y := PDCode.ReidemeisterEquiv x.1.2 y.1.2
  iseqv := ⟨fun x ↦ .refl x.1.2, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Canonical type of unoriented knot types, realized as planar `1`-component PD-codes modulo
`TauCeti.PDCode.ReidemeisterEquiv`. -/
@[expose] def UnorientedKnot : Type :=
  Quotient PDCode.knotSetoid

namespace OrientedKnot

/-- Quotient constructor sending a planar `1`-component `D : OrientedPDCode n` to its oriented
knot type in `TauCeti.OrientedKnot`. -/
def mk {n : ℕ} (D : OrientedPDCode n) (hplanar : D.toPDCode.IsPlanar)
    (hcomp : D.componentCount = 1) : OrientedKnot :=
  Quotient.mk OrientedPDCode.knotSetoid ⟨⟨n, D⟩, hplanar, hcomp⟩

@[simp, grind =]
theorem mk_eq_mk_iff {n m : ℕ} {D₁ : OrientedPDCode n} {D₂ : OrientedPDCode m}
    {hp₁ : D₁.toPDCode.IsPlanar} {hc₁ : D₁.componentCount = 1}
    {hp₂ : D₂.toPDCode.IsPlanar} {hc₂ : D₂.componentCount = 1} :
    mk D₁ hp₁ hc₁ = mk D₂ hp₂ hc₂ ↔ OrientedPDCode.ReidemeisterEquiv D₁ D₂ :=
  Quotient.eq

/-- Conway-normalized Alexander polynomial `Δ_K(T) ∈ ℤ[T;T⁻¹]` of an oriented knot type `K`. -/
noncomputable def normalizedAlexanderPoly (K : OrientedKnot) : ℤ[T;T⁻¹] :=
  Quotient.liftOn K (fun x ↦ x.1.2.normalizedAlexanderPoly) fun x _ hxy ↦
    hxy.normalizedAlexanderPoly_eq x.2.1 x.2.2

@[simp]
theorem normalizedAlexanderPoly_mk {n : ℕ} (D : OrientedPDCode n)
    (hp : D.toPDCode.IsPlanar) (hc : D.componentCount = 1) :
    (mk D hp hc).normalizedAlexanderPoly = D.normalizedAlexanderPoly := by rfl

/-- Fox `2`-coloring determinant `det(K) ∈ ℕ` of an oriented knot type `K`. -/
noncomputable def foxDeterminant (K : OrientedKnot) : ℕ :=
  Quotient.liftOn K (fun x ↦ x.1.2.toPDCode.foxDeterminant) fun x _ hxy ↦
    hxy.foxDeterminant_eq x.2.1 x.2.2

@[simp]
theorem foxDeterminant_mk {n : ℕ} (D : OrientedPDCode n)
    (hp : D.toPDCode.IsPlanar) (hc : D.componentCount = 1) :
    (mk D hp hc).foxDeterminant = D.toPDCode.foxDeterminant := by rfl

/-- For every oriented knot `K`, `det(K) = |Δ_K(-1)|`. -/
theorem foxDeterminant_eq_natAbs_evalNegOne_normalizedAlexanderPoly (K : OrientedKnot) :
    K.foxDeterminant = K.normalizedAlexanderPoly.evalNegOne.natAbs := by
  induction K using Quotient.inductionOn with
  | h x => exact x.1.2.foxDeterminant_eq_natAbs_evalNegOne_normalizedAlexanderPoly x.2.1 x.2.2

/-- For every oriented knot `K`, `Δ_K(1) = 1`. -/
@[simp]
theorem evalOne_normalizedAlexanderPoly (K : OrientedKnot) :
    K.normalizedAlexanderPoly.evalOne = 1 := by
  induction K using Quotient.inductionOn with
  | h x => exact x.1.2.evalOne_normalizedAlexanderPoly x.2.1 x.2.2

/-- Every oriented knot has odd Fox determinant. -/
theorem odd_foxDeterminant (K : OrientedKnot) : Odd K.foxDeterminant := by
  induction K using Quotient.inductionOn with
  | h x => exact x.1.2.toPDCode.odd_foxDeterminant x.2.1 x.2.2

/-- Every oriented knot satisfies `1 ≤ K.foxDeterminant`. -/
theorem one_le_foxDeterminant (K : OrientedKnot) : 1 ≤ K.foxDeterminant := by
  induction K using Quotient.inductionOn with
  | h x => exact x.1.2.toPDCode.one_le_foxDeterminant x.2.1 x.2.2

private theorem componentCount_unknot_true :
    (OrientedPDCode.unknot true).componentCount = 1 := by
  rw [PDCode.componentCount_eq, PDCode.crossingComponentCount_eq_zero, zero_add,
    ← (OrientedPDCode.unknot true).card_crossinglessComponents,
    OrientedPDCode.crossinglessComponents_unknot]
  rfl

/-- The oriented unknot, represented by the `0`-crossing circle `OrientedPDCode.unknot true`. -/
def unknot : OrientedKnot :=
  mk (OrientedPDCode.unknot true) (by simp) componentCount_unknot_true

@[simp]
theorem foxDeterminant_unknot : unknot.foxDeterminant = 1 := by
  simp [unknot]

@[simp]
theorem normalizedAlexanderPoly_unknot : unknot.normalizedAlexanderPoly = 1 := by
  simp [unknot]

/-- The oriented right-handed trefoil knot, represented by `TauCeti.rightHandedTrefoilPDCode`. -/
def rightHandedTrefoil : OrientedKnot :=
  mk rightHandedTrefoilPDCode isPlanar_rightHandedTrefoilPDCode
    rightHandedTrefoilPDCode_componentCount

@[simp]
theorem foxDeterminant_rightHandedTrefoil : rightHandedTrefoil.foxDeterminant = 3 := by
  simp [rightHandedTrefoil]

@[simp]
theorem normalizedAlexanderPoly_rightHandedTrefoil :
    rightHandedTrefoil.normalizedAlexanderPoly = T 1 - 1 + T (-1) := by
  simp [rightHandedTrefoil]

/-- The oriented right-handed trefoil is non-trivial (`rightHandedTrefoil ≠ unknot`). -/
theorem rightHandedTrefoil_ne_unknot : rightHandedTrefoil ≠ unknot := fun h ↦ by
  have hdet := congrArg foxDeterminant h
  simp at hdet

end OrientedKnot

namespace UnorientedKnot

/-- Quotient constructor sending a planar `1`-component `D : PDCode n` to its unoriented knot type
in `TauCeti.UnorientedKnot`. -/
def mk {n : ℕ} (D : PDCode n) (hplanar : D.IsPlanar) (hcomp : D.componentCount = 1) :
    UnorientedKnot :=
  Quotient.mk PDCode.knotSetoid ⟨⟨n, D⟩, hplanar, hcomp⟩

@[simp, grind =]
theorem mk_eq_mk_iff {n m : ℕ} {D₁ : PDCode n} {D₂ : PDCode m}
    {hp₁ : D₁.IsPlanar} {hc₁ : D₁.componentCount = 1}
    {hp₂ : D₂.IsPlanar} {hc₂ : D₂.componentCount = 1} :
    mk D₁ hp₁ hc₁ = mk D₂ hp₂ hc₂ ↔ PDCode.ReidemeisterEquiv D₁ D₂ :=
  Quotient.eq

/-- Fox `2`-coloring determinant `det(K) ∈ ℕ` of an unoriented knot type `K`. -/
noncomputable def foxDeterminant (K : UnorientedKnot) : ℕ :=
  Quotient.liftOn K (fun x ↦ x.1.2.foxDeterminant) fun x _ hxy ↦
    hxy.foxDeterminant_eq x.2.1 x.2.2

@[simp]
theorem foxDeterminant_mk {n : ℕ} (D : PDCode n) (hp : D.IsPlanar) (hc : D.componentCount = 1) :
    (mk D hp hc).foxDeterminant = D.foxDeterminant := by rfl

/-- Every unoriented knot has odd Fox determinant. -/
theorem odd_foxDeterminant (K : UnorientedKnot) : Odd K.foxDeterminant := by
  induction K using Quotient.inductionOn with
  | h x => exact x.1.2.odd_foxDeterminant x.2.1 x.2.2

/-- Every unoriented knot satisfies `1 ≤ K.foxDeterminant`. -/
theorem one_le_foxDeterminant (K : UnorientedKnot) : 1 ≤ K.foxDeterminant := by
  induction K using Quotient.inductionOn with
  | h x => exact x.1.2.one_le_foxDeterminant x.2.1 x.2.2

end UnorientedKnot

/-- Forgetful projection from oriented knot types to unoriented knot types. -/
def OrientedKnot.toUnorientedKnot (K : OrientedKnot) : UnorientedKnot :=
  Quotient.liftOn K (fun x ↦ UnorientedKnot.mk x.1.2.toPDCode x.2.1 x.2.2) fun _ _ hxy ↦
    Quotient.sound hxy.toPDCode

@[simp]
theorem OrientedKnot.toUnorientedKnot_mk {n : ℕ} (D : OrientedPDCode n)
    (hp : D.toPDCode.IsPlanar) (hc : D.componentCount = 1) :
    (OrientedKnot.mk D hp hc).toUnorientedKnot = UnorientedKnot.mk D.toPDCode hp hc := by rfl

/-- Forgetting orientation on `OrientedKnot.unknot` yields `UnorientedKnot.mk` of the unknot. -/
theorem OrientedKnot.toUnorientedKnot_unknot :
    OrientedKnot.unknot.toUnorientedKnot =
      UnorientedKnot.mk (OrientedPDCode.unknot true).toPDCode (by simp)
        (by
          rw [PDCode.componentCount_eq, PDCode.crossingComponentCount_eq_zero, zero_add,
            ← (OrientedPDCode.unknot true).card_crossinglessComponents,
            OrientedPDCode.crossinglessComponents_unknot]
          rfl) := by rfl

/-- Forgetting orientation on `OrientedKnot.rightHandedTrefoil` yields `UnorientedKnot.mk` of the
right-handed trefoil PD code. -/
theorem OrientedKnot.toUnorientedKnot_rightHandedTrefoil :
    OrientedKnot.rightHandedTrefoil.toUnorientedKnot =
      UnorientedKnot.mk rightHandedTrefoilPDCode.toPDCode isPlanar_rightHandedTrefoilPDCode
        rightHandedTrefoilPDCode_componentCount := by rfl

/-- Forgetting knot orientation preserves `foxDeterminant`. -/
@[simp]
theorem OrientedKnot.foxDeterminant_toUnorientedKnot (K : OrientedKnot) :
    K.toUnorientedKnot.foxDeterminant = K.foxDeterminant := by
  induction K using Quotient.inductionOn with
  | h _ => rfl

/-! ### Knot and invariant projections on Chapman's rooted diagram ensembles -/

namespace PDCode

section ChapmanProjections

variable {mode : DiagramMode} {n : ℕ}

/-- Canonical oriented knot type of a rooted diagram class `D ∈ ChapmanDiagram mode n` induced by
its canonical root orientation `toRootedOrientedPDCode`. -/
noncomputable def ChapmanDiagram.toOrientedKnot (D : ChapmanDiagram mode n) : OrientedKnot :=
  Quotient.liftOn D
    (fun x ↦ OrientedKnot.mk (x.1.1.toRootedOrientedPDCode x.2.2.2.1 x.1.2)
      (by simpa using x.2.2.1) (by simpa using x.2.2.2.1))
    fun x y hxy ↦ by
      obtain ⟨_, hψ⟩ := rootedIso_iff.mp hxy
      exact Quotient.sound (hψ.toRootedOrientedPDCode_reidemeisterEquiv x.2.2.2.1 y.2.2.2.1)

@[simp]
theorem ChapmanDiagram.toOrientedKnot_toChapmanDiagram (mode : DiagramMode) (n : ℕ)
    (x : LabelledRootedDiagram mode n) :
    (toChapmanDiagram mode n x).toOrientedKnot =
      OrientedKnot.mk (x.1.1.toRootedOrientedPDCode x.2.2.2.1 x.1.2)
        (by simpa using x.2.2.1) (by simpa using x.2.2.2.1) := by
  simp [ChapmanDiagram.toOrientedKnot, toChapmanDiagram_def]

/-- Canonical unoriented knot type of a rooted diagram class `D ∈ ChapmanDiagram mode n`. -/
noncomputable def ChapmanDiagram.toUnorientedKnot (D : ChapmanDiagram mode n) : UnorientedKnot :=
  D.toOrientedKnot.toUnorientedKnot

/-- Definitional unfolding of `TauCeti.PDCode.ChapmanDiagram.toUnorientedKnot`. -/
theorem ChapmanDiagram.toUnorientedKnot_def (D : ChapmanDiagram mode n) :
    D.toUnorientedKnot = D.toOrientedKnot.toUnorientedKnot := by rfl

@[simp]
theorem ChapmanDiagram.toUnorientedKnot_toChapmanDiagram (mode : DiagramMode) (n : ℕ)
    (x : LabelledRootedDiagram mode n) :
    (toChapmanDiagram mode n x).toUnorientedKnot =
      UnorientedKnot.mk x.1.1 x.2.2.1 x.2.2.2.1 := by
  simp [ChapmanDiagram.toUnorientedKnot_def]

/-- Conway-normalized Alexander polynomial `Δ_D(T) ∈ ℤ[T;T⁻¹]` of `D ∈ ChapmanDiagram mode n`. -/
noncomputable def ChapmanDiagram.normalizedAlexanderPoly (D : ChapmanDiagram mode n) : ℤ[T;T⁻¹] :=
  D.toOrientedKnot.normalizedAlexanderPoly

/-- Definitional unfolding of `TauCeti.PDCode.ChapmanDiagram.normalizedAlexanderPoly`. -/
theorem ChapmanDiagram.normalizedAlexanderPoly_def (D : ChapmanDiagram mode n) :
    D.normalizedAlexanderPoly = D.toOrientedKnot.normalizedAlexanderPoly := by rfl

@[simp]
theorem ChapmanDiagram.normalizedAlexanderPoly_toChapmanDiagram (mode : DiagramMode) (n : ℕ)
    (x : LabelledRootedDiagram mode n) :
    (toChapmanDiagram mode n x).normalizedAlexanderPoly =
      (x.1.1.toRootedOrientedPDCode x.2.2.2.1 x.1.2).normalizedAlexanderPoly := by
  simp [ChapmanDiagram.normalizedAlexanderPoly_def]

@[simp]
theorem ChapmanDiagram.evalOne_normalizedAlexanderPoly (D : ChapmanDiagram mode n) :
    D.normalizedAlexanderPoly.evalOne = 1 :=
  D.toOrientedKnot.evalOne_normalizedAlexanderPoly

/-- Fox `2`-coloring determinant `det(D) ∈ ℕ` of `D ∈ ChapmanDiagram mode n`. -/
noncomputable def ChapmanDiagram.foxDeterminant (D : ChapmanDiagram mode n) : ℕ :=
  D.toOrientedKnot.foxDeterminant

/-- Definitional unfolding of `TauCeti.PDCode.ChapmanDiagram.foxDeterminant`. -/
theorem ChapmanDiagram.foxDeterminant_def (D : ChapmanDiagram mode n) :
    D.foxDeterminant = D.toOrientedKnot.foxDeterminant := by rfl

@[simp]
theorem ChapmanDiagram.foxDeterminant_toChapmanDiagram (mode : DiagramMode) (n : ℕ)
    (x : LabelledRootedDiagram mode n) :
    (toChapmanDiagram mode n x).foxDeterminant = x.1.1.foxDeterminant := by
  simp [ChapmanDiagram.foxDeterminant_def]

/-- On every rooted diagram class `D ∈ ChapmanDiagram mode n`, `det(D) = |Δ_D(-1)|`. -/
theorem ChapmanDiagram.foxDeterminant_eq_natAbs_evalNegOne (D : ChapmanDiagram mode n) :
    D.foxDeterminant = D.normalizedAlexanderPoly.evalNegOne.natAbs :=
  D.toOrientedKnot.foxDeterminant_eq_natAbs_evalNegOne_normalizedAlexanderPoly

/-- Every rooted diagram class `D ∈ ChapmanDiagram mode n` has odd Fox determinant. -/
theorem ChapmanDiagram.odd_foxDeterminant (D : ChapmanDiagram mode n) : Odd D.foxDeterminant :=
  D.toOrientedKnot.odd_foxDeterminant

/-- Every rooted diagram class `D ∈ ChapmanDiagram mode n` satisfies `1 ≤ D.foxDeterminant`. -/
theorem ChapmanDiagram.one_le_foxDeterminant (D : ChapmanDiagram mode n) : 1 ≤ D.foxDeterminant :=
  D.toOrientedKnot.one_le_foxDeterminant

end ChapmanProjections

end PDCode

end TauCeti
