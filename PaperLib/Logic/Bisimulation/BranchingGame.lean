/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Bisimulation.BoundedGame
public import PaperLib.Logic.Bisimulation.Branching
public import PaperLib.Logic.Bisimulation.StrongGame

/-!
# Branching Bisimulation Game and Branching Apartness Correspondence

This module formalizes the branching bisimulation game of Yin--Fu--He--Huang--Tao and
Rot--Junges--Beohar as a two-step Spoiler reachability game (`ReachabilityGame.twoStepGameStep`)
over an arbitrary labelled transition system `T : A → SetRel X X` with silent action `τ : A`,
establishing the fixed-point and apartness correspondence, complement determinacy, finite-state
boundedness, and image-finiteness sharpness counterexamples. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.SetRel.branchingSpoilerStep1`, `PaperLib.SetRel.branchingDuplicatorStep`,
  `PaperLib.SetRel.branchingSpoilerStep2`, `PaperLib.SetRel.branchingGameStep`: transition
  relations of the two-step branching bisimulation game on
  `((X × X) ⊕ (X × X × X × X × X)) ⊕ (X × A × X × X)`.
* `PaperLib.SetRel.branchingWinningRegionS`, `PaperLib.SetRel.branchingWinningRegionD`: Spoiler
  and Duplicator winning regions in the branching bisimulation game.

## Main results

* `PaperLib.SetRel.lfp_twoStepSpoilerOp_branchingGame_eq_branchingApartRel`,
  `PaperLib.SetRel.branchingWinningRegionS_eq_branchingApartRel`,
  `PaperLib.SetRel.branchingApart_iff_mem_branchingWinningRegionS`: least fixed point of
  $\lozenge_{S,1} \Box_D \lozenge_{S,2}$ and equivalence between branching apartness and
  Spoiler's winning region.
* `PaperLib.SetRel.branchingWinningRegionS_eq_compl_branchingWinningRegionD`,
  `PaperLib.SetRel.branchingBisim_iff_mem_branchingWinningRegionD`: complement determinacy and
  equivalence between branching bisimilarity and Duplicator's winning region.
* `PaperLib.SetRel.isDuplicatorImageFinite_branchingGameStep_of_finite`,
  `PaperLib.SetRel.branchingWinningRegionS_eq_iUnion_bounded_of_finite`,
  `PaperLib.SetRel.branchingWinningRegionS_eq_bounded_of_finite`: finite-state boundedness of the
  branching bisimulation game.
* `PaperLib.SetRel.exists_nontrivial_branchingWinningRegionS`,
  `PaperLib.SetRel.exists_nontrivial_branchingWinningRegionD`,
  `PaperLib.SetRel.exists_isImageFiniteLTS_not_isDuplicatorImageFinite_branchingGame`:
  non-vacuity on `ℤ`, separation from strong bisimulation winning regions on `Fin 3`, and
  sharpness counterexample showing image-finiteness of `T` alone does not ensure finite Duplicator
  branching in the branching game.

## Implementation notes

Duplicator moves from `(x, α, x', y)` record the silent prefix `y ⟹ y'` and optional step
`y' ⟶(α) y''` as `(x, x', y, y', y'')`, ensuring both target pairs `(x, y')` and `(x', y'')` are
determined for the secondary Spoiler choice.

## References

* Q. Yin, Y. Fu, C. He, M. Huang, and X. Tao, *Branching Bisimilarity Checking for PRS*,
  in *Automata, Languages, and Programming (ICALP 2014)*, Springer, 2014,
  doi:10.1007/978-3-662-43951-7_31.
* J. Rot, S. Junges, and H. Beohar, *Relating Apartness and Branching Bisimulation Games*,
  Lecture Notes in Computer Science, Springer, 2024, doi:10.1007/978-3-031-61716-4_13.
* C. Stirling, *Modal and Temporal Properties of Processes*, Springer, 2001,
  ISBN 978-0-387-98717-0, MR1855427, Zbl 0981.68114.

## Tags

branching bisimulation, branching apartness, two-step reachability game, labelled transition system
-/

public section

section BranchingBisimulationGame

open _root_.SetRel

universe u v

namespace PaperLib.SetRel

variable {X : Type u} {A : Type v}

/-! ### 1. Moves and winning regions of the branching bisimulation game -/

/-- Primary Spoiler moves from `[x, y]` to `⟨u, α, u', v⟩` via either `(x, u') ∈ T α` or
`(y, u') ∈ T α`. -/
@[expose] def branchingSpoilerStep1 (T : A → SetRel X X) : SetRel (X × X) (X × A × X × X) :=
  {p |
    let (x, y) := p.1
    let (u, α, u', v) := p.2
    (u = x ∧ v = y ∧ (x, u') ∈ T α) ∨ (u = y ∧ v = x ∧ (y, u') ∈ T α)}

/-- Definitional expansion of `PaperLib.SetRel.branchingSpoilerStep1`. -/
lemma branchingSpoilerStep1_def (T : A → SetRel X X) :
    branchingSpoilerStep1 T =
      {p |
        let (x, y) := p.1
        let (u, α, u', v) := p.2
        (u = x ∧ v = y ∧ (x, u') ∈ T α) ∨ (u = y ∧ v = x ∧ (y, u') ∈ T α)} := rfl

/-- Membership characterization of `PaperLib.SetRel.branchingSpoilerStep1`. -/
@[simp, grind =]
theorem mem_branchingSpoilerStep1_iff {T : A → SetRel X X} {x y u u' v : X} {α : A} :
    ((x, y), (u, α, u', v)) ∈ branchingSpoilerStep1 T ↔
      (u = x ∧ v = y ∧ (x, u') ∈ T α) ∨ (u = y ∧ v = x ∧ (y, u') ∈ T α) := Iff.rfl

/-- First-component primary Spoiler move in `PaperLib.SetRel.branchingSpoilerStep1`. -/
theorem mem_branchingSpoilerStep1_left {T : A → SetRel X X} {x y x' : X} {α : A}
    (hx : (x, x') ∈ T α) : ((x, y), (x, α, x', y)) ∈ branchingSpoilerStep1 T :=
  Or.inl ⟨rfl, rfl, hx⟩

/-- Second-component primary Spoiler move in `PaperLib.SetRel.branchingSpoilerStep1`. -/
theorem mem_branchingSpoilerStep1_right {T : A → SetRel X X} {x y y' : X} {α : A}
    (hy : (y, y') ∈ T α) : ((x, y), (y, α, y', x)) ∈ branchingSpoilerStep1 T :=
  Or.inr ⟨rfl, rfl, hy⟩

/-- Duplicator moves from `⟨x, α, x', y⟩` to `[x, x', y, y', y'']` whenever
$y \Longrightarrow y' \xrightarrow{(\alpha)} y''$. -/
@[expose] def branchingDuplicatorStep (T : A → SetRel X X) (τ : A) :
    SetRel (X × A × X × X) (X × X × X × X × X) :=
  {p |
    let (x, α, x', y) := p.1
    let (a, a', b, b', b'') := p.2
    a = x ∧ a' = x' ∧ b = y ∧ (y, b') ∈ tauStar T τ ∧ (b', b'') ∈ optStep T τ α}

/-- Definitional expansion of `PaperLib.SetRel.branchingDuplicatorStep`. -/
lemma branchingDuplicatorStep_def (T : A → SetRel X X) (τ : A) :
    branchingDuplicatorStep T τ =
      {p |
        let (x, α, x', y) := p.1
        let (a, a', b, b', b'') := p.2
        a = x ∧ a' = x' ∧ b = y ∧ (y, b') ∈ tauStar T τ ∧ (b', b'') ∈ optStep T τ α} := rfl

/-- Membership characterization of `PaperLib.SetRel.branchingDuplicatorStep`. -/
@[grind =]
theorem mem_branchingDuplicatorStep_iff {T : A → SetRel X X} {τ : A}
    {x x' y a a' b b' b'' : X} {α : A} :
    ((x, α, x', y), (a, a', b, b', b'')) ∈ branchingDuplicatorStep T τ ↔
      a = x ∧ a' = x' ∧ b = y ∧ (y, b') ∈ tauStar T τ ∧ (b', b'') ∈ optStep T τ α := Iff.rfl

/-- Canonical Duplicator move `((x, α, x', y), (x, x', y, y', y''))` in
`PaperLib.SetRel.branchingDuplicatorStep`. -/
theorem mem_branchingDuplicatorStep_mk {T : A → SetRel X X} {τ : A}
    {x x' y y' y'' : X} {α : A} (hy' : (y, y') ∈ tauStar T τ)
    (hy'' : (y', y'') ∈ optStep T τ α) :
    ((x, α, x', y), (x, x', y, y', y'')) ∈ branchingDuplicatorStep T τ :=
  ⟨rfl, rfl, rfl, hy', hy''⟩

/-- Extracts the silent $\tau^*$-reachability step from a Duplicator move in
`PaperLib.SetRel.branchingDuplicatorStep`. -/
theorem tauStar_of_mem_branchingDuplicatorStep {T : A → SetRel X X} {τ : A}
    {x x' y a a' b b' b'' : X} {α : A}
    (h : ((x, α, x', y), (a, a', b, b', b'')) ∈ branchingDuplicatorStep T τ) :
    (y, b') ∈ tauStar T τ :=
  h.2.2.2.1

/-- Extracts the optional transition step from a Duplicator move in
`PaperLib.SetRel.branchingDuplicatorStep`. -/
theorem optStep_of_mem_branchingDuplicatorStep {T : A → SetRel X X} {τ : A}
    {x x' y a a' b b' b'' : X} {α : A}
    (h : ((x, α, x', y), (a, a', b, b', b'')) ∈ branchingDuplicatorStep T τ) :
    (b', b'') ∈ optStep T τ α :=
  h.2.2.2.2

/-- Secondary Spoiler moves from `[x, x', y, y', y'']` to either `[x, y']` or `[x', y'']`. -/
@[expose] def branchingSpoilerStep2 (X : Type u) : SetRel (X × X × X × X × X) (X × X) :=
  {p : (X × X × X × X × X) × (X × X) |
    let (x, x', _, y', y'') := p.1
    let (u, v) := p.2
    (u = x ∧ v = y') ∨ (u = x' ∧ v = y'')}

/-- Definitional expansion of `PaperLib.SetRel.branchingSpoilerStep2`. -/
lemma branchingSpoilerStep2_def (X : Type u) :
    branchingSpoilerStep2 X =
      {p : (X × X × X × X × X) × (X × X) |
        let (x, x', _, y', y'') := p.1
        let (u, v) := p.2
        (u = x ∧ v = y') ∨ (u = x' ∧ v = y'')} := rfl

/-- Membership characterization of `PaperLib.SetRel.branchingSpoilerStep2`. -/
@[simp, grind =]
theorem mem_branchingSpoilerStep2_iff {x x' y y' y'' u v : X} :
    ((x, x', y, y', y''), (u, v)) ∈ branchingSpoilerStep2 X ↔
      (u = x ∧ v = y') ∨ (u = x' ∧ v = y'') := Iff.rfl

/-- Left branch choice `[x, x', y, y', y''] → [x, y']` in
`PaperLib.SetRel.branchingSpoilerStep2`. -/
theorem mem_branchingSpoilerStep2_left (x x' y y' y'' : X) :
    ((x, x', y, y', y''), (x, y')) ∈ branchingSpoilerStep2 X :=
  Or.inl ⟨rfl, rfl⟩

/-- Right branch choice `[x, x', y, y', y''] → [x', y'']` in
`PaperLib.SetRel.branchingSpoilerStep2`. -/
theorem mem_branchingSpoilerStep2_right (x x' y y' y'' : X) :
    ((x, x', y, y', y''), (x', y'')) ∈ branchingSpoilerStep2 X :=
  Or.inr ⟨rfl, rfl⟩

/-- Transition relation of the branching bisimulation game as a `twoStepGameStep` on
`((X × X) ⊕ (X × X × X × X × X)) ⊕ (X × A × X × X)`. -/
@[expose] def branchingGameStep (T : A → SetRel X X) (τ : A) :
    SetRel (((X × X) ⊕ (X × X × X × X × X)) ⊕ (X × A × X × X))
      (((X × X) ⊕ (X × X × X × X × X)) ⊕ (X × A × X × X)) :=
  ReachabilityGame.twoStepGameStep
    (branchingSpoilerStep1 T) (branchingDuplicatorStep T τ) (branchingSpoilerStep2 X)

/-- Definitional expansion of `PaperLib.SetRel.branchingGameStep`. -/
lemma branchingGameStep_def (T : A → SetRel X X) (τ : A) :
    branchingGameStep T τ =
      ReachabilityGame.twoStepGameStep
        (branchingSpoilerStep1 T) (branchingDuplicatorStep T τ) (branchingSpoilerStep2 X) := rfl

/-- Spoiler's winning region `PaperLib.SetRel.branchingWinningRegionS T τ : SetRel X X` in the
branching bisimulation game. -/
@[expose] def branchingWinningRegionS (T : A → SetRel X X) (τ : A) : SetRel X X :=
  ReachabilityGame.twoStepWinningRegionS
    (branchingSpoilerStep1 T) (branchingDuplicatorStep T τ) (branchingSpoilerStep2 X)

/-- Definitional expansion of `PaperLib.SetRel.branchingWinningRegionS`. -/
lemma branchingWinningRegionS_def (T : A → SetRel X X) (τ : A) :
    branchingWinningRegionS T τ =
      ReachabilityGame.twoStepWinningRegionS
        (branchingSpoilerStep1 T) (branchingDuplicatorStep T τ) (branchingSpoilerStep2 X) := rfl

/-- Membership characterization of `PaperLib.SetRel.branchingWinningRegionS`. -/
@[simp, grind =]
theorem mem_branchingWinningRegionS_iff {T : A → SetRel X X} {τ : A} {x y : X} :
    (x, y) ∈ branchingWinningRegionS T τ ↔
      (x, y) ∈ ReachabilityGame.twoStepWinningRegionS
        (branchingSpoilerStep1 T) (branchingDuplicatorStep T τ) (branchingSpoilerStep2 X) :=
  Iff.rfl

/-- Duplicator's winning region `PaperLib.SetRel.branchingWinningRegionD T τ : SetRel X X` in the
branching bisimulation game. -/
@[expose] def branchingWinningRegionD (T : A → SetRel X X) (τ : A) : SetRel X X :=
  {p : X × X | Sum.inl (Sum.inl p) ∈ ReachabilityGame.winningConfigsD (branchingGameStep T τ)}

/-- Definitional expansion of `PaperLib.SetRel.branchingWinningRegionD`. -/
lemma branchingWinningRegionD_def (T : A → SetRel X X) (τ : A) :
    branchingWinningRegionD T τ =
      {p : X × X |
        Sum.inl (Sum.inl p) ∈ ReachabilityGame.winningConfigsD (branchingGameStep T τ)} := rfl

/-- Membership characterization of `PaperLib.SetRel.branchingWinningRegionD`. -/
@[simp, grind =]
theorem mem_branchingWinningRegionD_iff {T : A → SetRel X X} {τ : A} {x y : X} :
    (x, y) ∈ branchingWinningRegionD T τ ↔
      Sum.inl (Sum.inl (x, y)) ∈ ReachabilityGame.winningConfigsD (branchingGameStep T τ) :=
  Iff.rfl

/-! ### 2. Modal fixed-point, branching apartness, and determinacy -/

private lemma forall_duplicator_exists_step2_iff {T : A → SetRel X X} {τ : A}
    {W : SetRel X X} {u u' v : X} {α : A} :
    (∀ s₂ : X × X × X × X × X,
        ((u, α, u', v), s₂) ∈ branchingDuplicatorStep T τ →
          ∃ s₁' : X × X, (s₂, s₁') ∈ branchingSpoilerStep2 X ∧ s₁' ∈ W) ↔
      ∀ y' y'' : X, (v, y') ∈ tauStar T τ → (y', y'') ∈ optStep T τ α →
        (u, y') ∈ W ∨ (u', y'') ∈ W := by
  constructor
  · intro hD y' y'' hy' hy''
    obtain ⟨⟨p₁, p₂⟩, hS₂, hpW⟩ := hD (u, u', v, y', y'') (mem_branchingDuplicatorStep_mk hy' hy'')
    rcases hS₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hpW
    · exact Or.inr hpW
  · rintro hall ⟨a, a', b, b', b''⟩ ⟨rfl, rfl, rfl, hb', hb''⟩
    rcases hall b' b'' hb' hb'' with h1 | h2
    · exact ⟨(a, b'), mem_branchingSpoilerStep2_left a a' b b' b'', h1⟩
    · exact ⟨(a', b''), mem_branchingSpoilerStep2_right a a' b b' b'', h2⟩

private lemma mem_twoStepSpoilerOp_branchingGame_iff {T : A → SetRel X X} {τ : A}
    {W : SetRel X X} {x y : X} :
    (x, y) ∈ ReachabilityGame.twoStepSpoilerOp
        (branchingSpoilerStep1 T) (branchingDuplicatorStep T τ) (branchingSpoilerStep2 X) W ↔
      (∃ (α : A) (x' : X), (x, x') ∈ T α ∧
        ∀ y' y'' : X, (y, y') ∈ tauStar T τ → (y', y'') ∈ optStep T τ α →
          (x, y') ∈ W ∨ (x', y'') ∈ W) ∨
      (∃ (α : A) (y' : X), (y, y') ∈ T α ∧
        ∀ x' x'' : X, (x, x') ∈ tauStar T τ → (x', x'') ∈ optStep T τ α →
          (y, x') ∈ W ∨ (y', x'') ∈ W) := by
  rw [ReachabilityGame.mem_twoStepSpoilerOp_iff]
  constructor
  · rintro ⟨⟨u, α, u', v⟩, hS₁, hD⟩
    rcases hS₁ with ⟨rfl, rfl, hx⟩ | ⟨rfl, rfl, hy⟩
    · exact Or.inl ⟨α, u', hx, forall_duplicator_exists_step2_iff.mp hD⟩
    · exact Or.inr ⟨α, u', hy, forall_duplicator_exists_step2_iff.mp hD⟩
  · rintro (⟨α, x', hx, hall⟩ | ⟨α, y', hy, hall⟩)
    · exact ⟨(x, α, x', y), mem_branchingSpoilerStep1_left hx,
        forall_duplicator_exists_step2_iff.mpr hall⟩
    · exact ⟨(y, α, y', x), mem_branchingSpoilerStep1_right hy,
        forall_duplicator_exists_step2_iff.mpr hall⟩

private lemma symm_twoStepSpoilerOp_branchingGame (T : A → SetRel X X) (τ : A) (W : SetRel X X) :
    _root_.SetRel.IsSymm (ReachabilityGame.twoStepSpoilerOp
      (branchingSpoilerStep1 T) (branchingDuplicatorStep T τ)
      (branchingSpoilerStep2 X) W) := by
  refine ⟨fun x y h ↦ ?_⟩
  rw [mem_twoStepSpoilerOp_branchingGame_iff] at h ⊢
  exact h.symm

/-- The least fixed point of $\lozenge_{S,1} \Box_D \lozenge_{S,2}$ in the branching bisimulation
game equals `SetRel.branchingApartRel T τ`. -/
theorem lfp_twoStepSpoilerOp_branchingGame_eq_branchingApartRel
    (T : A → SetRel X X) (τ : A) :
    OrderHom.lfp (ReachabilityGame.twoStepSpoilerOp
      (branchingSpoilerStep1 T) (branchingDuplicatorStep T τ) (branchingSpoilerStep2 X)) =
      branchingApartRel T τ := by
  let Φ := ReachabilityGame.twoStepSpoilerOp
    (branchingSpoilerStep1 T) (branchingDuplicatorStep T τ) (branchingSpoilerStep2 X)
  apply le_antisymm
  · refine OrderHom.lfp_le Φ ?_
    rintro ⟨x, y⟩ hxy
    rw [mem_twoStepSpoilerOp_branchingGame_iff] at hxy
    rw [mem_branchingApartRel_iff]
    rcases hxy with ⟨α, x', hx, hall⟩ | ⟨α, y', hy, hall⟩
    · exact BranchingApart.step hx fun y' y'' hy' hy'' ↦ hall y' y'' hy' hy''
    · exact (BranchingApart.step hy fun x' x'' hx' hx'' ↦ hall x' x'' hx' hx'').symm
  · have hfix : Φ (OrderHom.lfp Φ) = OrderHom.lfp Φ := OrderHom.map_lfp Φ
    have hsym : _root_.SetRel.IsSymm (OrderHom.lfp Φ) := by
      rw [← hfix]
      exact symm_twoStepSpoilerOp_branchingGame T τ (OrderHom.lfp Φ)
    refine branchingApartRel_subset_of_isBranchingApartness ⟨hsym, fun x y α x' hx hall ↦ ?_⟩
    rw [← hfix, mem_twoStepSpoilerOp_branchingGame_iff]
    exact Or.inl ⟨α, x', hx, hall⟩

/-- Spoiler's winning region in the branching bisimulation game equals
`SetRel.branchingApartRel T τ`. -/
theorem branchingWinningRegionS_eq_branchingApartRel (T : A → SetRel X X) (τ : A) :
    branchingWinningRegionS T τ = branchingApartRel T τ := by
  rw [branchingWinningRegionS_def, ReachabilityGame.twoStepWinningRegionS_eq_lfp,
    lfp_twoStepSpoilerOp_branchingGame_eq_branchingApartRel]

/-- Two states $x, y \in X$ are branching apart (`SetRel.BranchingApart T τ x y`) if and only if
`(x, y)` lies in Spoiler's winning region `PaperLib.SetRel.branchingWinningRegionS T τ`. -/
theorem branchingApart_iff_mem_branchingWinningRegionS {T : A → SetRel X X} {τ : A} {x y : X} :
    BranchingApart T τ x y ↔ (x, y) ∈ branchingWinningRegionS T τ := by
  rw [branchingWinningRegionS_eq_branchingApartRel, mem_branchingApartRel_iff]

/-- Complement determinacy of the branching bisimulation game: Spoiler wins `[x, y]` iff Duplicator
does not win `[x, y]`. -/
theorem branchingWinningRegionS_eq_compl_branchingWinningRegionD (T : A → SetRel X X) (τ : A) :
    branchingWinningRegionS T τ = (branchingWinningRegionD T τ)ᶜ := by
  ext ⟨x, y⟩
  rw [Set.mem_compl_iff, mem_branchingWinningRegionS_iff,
    ReachabilityGame.mem_twoStepWinningRegionS_iff, mem_branchingWinningRegionD_iff,
    ReachabilityGame.winningConfigsS_eq_compl_winningConfigsD,
    Set.mem_compl_iff, branchingGameStep_def]

/-- Two states $x, y \in X$ are branching bisimilar (`SetRel.BranchingBisim T τ x y`) if and only
if `(x, y)` lies in Duplicator's winning region `PaperLib.SetRel.branchingWinningRegionD T τ`. -/
theorem branchingBisim_iff_mem_branchingWinningRegionD {T : A → SetRel X X} {τ : A} {x y : X} :
    BranchingBisim T τ x y ↔ (x, y) ∈ branchingWinningRegionD T τ := by
  have hdet : (x, y) ∈ branchingWinningRegionS T τ ↔ (x, y) ∉ branchingWinningRegionD T τ := by
    rw [branchingWinningRegionS_eq_compl_branchingWinningRegionD, Set.mem_compl_iff]
  rw [← not_not (a := (x, y) ∈ branchingWinningRegionD T τ), ← hdet,
    ← branchingApart_iff_mem_branchingWinningRegionS, branchingApart_iff_not_branchingBisim,
    not_not]

/-! ### 3. Finite-state boundedness and image-finite sharpness -/

/-- On a finite state space `X`, the branching bisimulation game has finitely branching Duplicator
moves. -/
theorem isDuplicatorImageFinite_branchingGameStep_of_finite [Finite X]
    (T : A → SetRel X X) (τ : A) :
    ReachabilityGame.IsDuplicatorImageFinite (branchingGameStep T τ) := by
  rw [branchingGameStep_def, ReachabilityGame.isDuplicatorImageFinite_twoStepGameStep_iff]
  intro _
  exact Set.toFinite _

/-- On a finite state space `X`, Spoiler's branching bisimulation winning region is the union of
the bounded two-step Spoiler winning regions. -/
theorem branchingWinningRegionS_eq_iUnion_bounded_of_finite [Finite X]
    (T : A → SetRel X X) (τ : A) :
    branchingWinningRegionS T τ =
      ⋃ n : ℕ, ReachabilityGame.boundedTwoStepWinningRegionS
        (branchingSpoilerStep1 T) (branchingDuplicatorStep T τ) (branchingSpoilerStep2 X) n := by
  rw [branchingWinningRegionS_def]
  exact ReachabilityGame.twoStepWinningRegionS_eq_iUnion_bounded fun _ ↦ Set.toFinite _

/-- On a finite state space `X`, Spoiler's branching bisimulation winning region coincides with the
explicit bounded region at depth `Nat.card ((X × X) ⊕ (X × X × X × X × X))`. -/
theorem branchingWinningRegionS_eq_bounded_of_finite [Finite X] (T : A → SetRel X X) (τ : A) :
    branchingWinningRegionS T τ =
      ReachabilityGame.boundedTwoStepWinningRegionS
        (branchingSpoilerStep1 T) (branchingDuplicatorStep T τ) (branchingSpoilerStep2 X)
        (Nat.card ((X × X) ⊕ (X × X × X × X × X))) := by
  rw [branchingWinningRegionS_def]
  exact ReachabilityGame.twoStepWinningRegionS_eq_bounded_of_finite
    (branchingSpoilerStep1 T) (branchingDuplicatorStep T τ) (branchingSpoilerStep2 X)

/-! ### 4. Non-vacuity and sharpness witnesses -/

/-- Positive and negative non-vacuity witness for `PaperLib.SetRel.branchingWinningRegionS` on
`ℤ`. -/
theorem exists_nontrivial_branchingWinningRegionS :
    ∃ (X : Type) (_ : Nontrivial X) (A : Type) (τ : A) (T : A → SetRel X X) (x y : X),
      (x, y) ∈ branchingWinningRegionS T τ ∧ (x, x) ∉ branchingWinningRegionS T τ := by
  obtain ⟨X, hX, A, τ, T, x, y, hap, _⟩ := exists_nontrivial_branchingApart
  refine ⟨X, hX, A, τ, T, x, y, branchingApart_iff_mem_branchingWinningRegionS.mp hap, ?_⟩
  intro hxx
  exact (branchingApart_iff_not_branchingBisim.mp
    (branchingApart_iff_mem_branchingWinningRegionS.mpr hxx)) (BranchingBisim.refl T τ x)

/-- Separation witness on `Fin 3` (`Option Unit` actions): two states in
`PaperLib.SetRel.branchingWinningRegionD T τ` that fail to belong to
`SetRel.strongWinningRegionD T`. -/
theorem exists_nontrivial_branchingWinningRegionD :
    ∃ (X : Type) (_ : Nontrivial X) (A : Type) (τ : A) (T : A → SetRel X X) (x y : X),
      (x, y) ∈ branchingWinningRegionD T τ ∧ (x, y) ∉ strongWinningRegionD T := by
  obtain ⟨X, hX, A, τ, T, x, y, hbb, hnsb⟩ :=
    exists_nontrivial_branchingBisim_not_strongBisim
  refine ⟨X, hX, A, τ, T, x, y, branchingBisim_iff_mem_branchingWinningRegionD.mp hbb, ?_⟩
  intro hsd
  exact hnsb (strongBisim_iff_mem_strongWinningRegionD.mpr hsd)

/-- Sharpness witness showing that `SetRel.IsImageFiniteLTS T` alone does not guarantee finite
Duplicator branching in `PaperLib.SetRel.branchingGameStep T τ` (due to unbounded
$\tau^*$-chains on `ℕ`). -/
theorem exists_isImageFiniteLTS_not_isDuplicatorImageFinite_branchingGame :
    ∃ (X : Type) (_ : Nontrivial X) (A : Type) (τ : A) (T : A → SetRel X X),
      IsImageFiniteLTS T ∧ ¬ ReachabilityGame.IsDuplicatorImageFinite (branchingGameStep T τ) := by
  let T : Unit → SetRel ℕ ℕ := fun _ ↦ {p : ℕ × ℕ | p.2 = p.1 + 1}
  refine ⟨ℕ, inferInstance, Unit, (), T, ?_, ?_⟩
  · intro _ n
    have hsub : (T ()).succ n = {n + 1} := by
      ext m
      rfl
    rw [hsub]
    exact Set.finite_singleton (n + 1)
  · rw [branchingGameStep_def, ReachabilityGame.isDuplicatorImageFinite_twoStepGameStep_iff]
    push Not
    refine ⟨(0, (), 1, 0), ?_⟩
    have htau : ∀ n : ℕ, (0, n) ∈ tauStar T () := by
      intro n
      induction n with
      | zero => exact tauStar_refl T () 0
      | succ k ih => exact tauStar_tail ih rfl
    have hsub : Set.range (fun n : ℕ ↦ ((0, 1, 0, n, n) : ℕ × ℕ × ℕ × ℕ × ℕ)) ⊆
        {s₂ | ((0, (), 1, 0), s₂) ∈ branchingDuplicatorStep T ()} := by
      rintro _ ⟨n, rfl⟩
      exact mem_branchingDuplicatorStep_mk (htau n) (mem_optStep_tau_refl T () n)
    intro hfin
    have hrange_fin :
        (Set.range (fun n : ℕ ↦ ((0, 1, 0, n, n) : ℕ × ℕ × ℕ × ℕ × ℕ))).Finite :=
      hfin.subset hsub
    have hinj : Function.Injective (fun n : ℕ ↦ ((0, 1, 0, n, n) : ℕ × ℕ × ℕ × ℕ × ℕ)) := by
      intro a b hab
      exact congrArg (fun p : ℕ × ℕ × ℕ × ℕ × ℕ ↦ p.2.2.2.1) hab
    exact Set.infinite_range_of_injective hinj hrange_fin

end PaperLib.SetRel

end BranchingBisimulationGame

end
