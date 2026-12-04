/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.InfiniteMatching.TightDecomposition
public import Mathlib.Data.Set.Card

import Mathlib.Order.Zorn

/-!
# Separator–Matching Waves, Zorn Maximal Waves, Hindrances, and Saturated Tight Blocks

This module develops Aharoni's separator–matching formulation of waves in arbitrary (possibly
infinite) bipartite graphs, equips separator–matching waves with their natural extension partial
order, establishes Zorn-lemma maximal wave extensions and quotient–residual decompositions, proves
the arbitrary well-ordered wave-union theorem and uniqueness of the maximum wave separator,
characterizes hindrance absorption and inadmissibility, proves the tight-union dichotomy and
existence of a unique maximum saturated tight block in every hindrance-free bipartite graph, and
establishes the exact quantitative defect bound for finite bottom-vertex deletions from wave-free
bipartite graphs, under standard Lean axioms.

## Main definitions

- `PaperLib.InfiniteMatching.WavePair`: separator–matching wave `(sepTop, sepBot, matching)` in
  `BipartiteGraph A B`, where `(sepTop, sepBot)` separates `A` from `B` and `matching` saturates
  `sepBot` from `sepTopᶜ`.
- `PaperLib.InfiniteMatching.WavePair.topSet`, `PaperLib.InfiniteMatching.WavePair.residualGraph`,
  `PaperLib.InfiniteMatching.WavePair.ofIsWave`,
  `PaperLib.InfiniteMatching.WavePair.equivSubtypeIsWave`,
  `PaperLib.InfiniteMatching.WavePair.empty`, `PaperLib.InfiniteMatching.WavePair.IsHindrance`,
  `PaperLib.InfiniteMatching.WavePair.IsBalanced`,
  `PaperLib.InfiniteMatching.WavePair.IsImpediment`: basic API and canonical bridge to `IsWave`.
- `PaperLib.InfiniteMatching.WavePair.diffWave`, `PaperLib.InfiniteMatching.WavePair.compose`,
  `PaperLib.InfiniteMatching.WavePair.chainSup`: quotient waves, residual composition, and chain
  suprema under the natural extension partial order.
- `PaperLib.InfiniteMatching.maxWaveTop`, `PaperLib.InfiniteMatching.IsHindered`,
  `PaperLib.InfiniteMatching.IsInadmissibleTop`, `PaperLib.InfiniteMatching.IsInadmissible`,
  `PaperLib.InfiniteMatching.IsTightFree`, `PaperLib.InfiniteMatching.maxTightSet`: unique maximum
  wave top set, hindered and inadmissible predicates, tight-freeness, and maximum tight set.

## Main results

- `PaperLib.InfiniteMatching.WavePair.sepBot_eq_topNeighborImage`,
  `PaperLib.InfiniteMatching.WavePair.compose_diffWave`,
  `PaperLib.InfiniteMatching.WavePair.isLUB_chainSup`,
  `PaperLib.InfiniteMatching.WavePair.exists_maximal_ge`,
  `PaperLib.InfiniteMatching.WavePair.exists_maximal`,
  `PaperLib.InfiniteMatching.WavePair.isMaximal_iff_isWaveFree_residual`: separator
  characterization, residual quotient–composition inverse, Zorn maximal wave extension, and
  wave-free residual characterization.
- `PaperLib.InfiniteMatching.IsWave.union_wave`,
  `PaperLib.InfiniteMatching.exists_isWave_iUnion`,
  `PaperLib.InfiniteMatching.exists_isHindrance_iUnion_of_exists`,
  `PaperLib.InfiniteMatching.exists_isWave_maxWaveTop`,
  `PaperLib.InfiniteMatching.WavePair.topSet_eq_maxWaveTop_of_isMaximal`,
  `PaperLib.InfiniteMatching.WavePair.sepTop_eq_of_isMaximal`,
  `PaperLib.InfiniteMatching.WavePair.sepBot_eq_of_isMaximal`,
  `PaperLib.InfiniteMatching.isHindered_iff_exists_maximal_wavePair_isHindrance`,
  `PaperLib.InfiniteMatching.IsWave.isHindranceFree_residual_of_isHindranceFree`: arbitrary
  well-ordered wave union, uniqueness of the maximum wave separator, and hindrance absorption.
- `PaperLib.InfiniteMatching.isTightSet_iUnion_or_isHindrance`,
  `PaperLib.InfiniteMatching.IsHindranceFree.isTightSet_iUnion`,
  `PaperLib.InfiniteMatching.IsTightSet.union_residual`,
  `PaperLib.InfiniteMatching.IsHindranceFree.isTightSet_maxTightSet`,
  `PaperLib.InfiniteMatching.IsHindranceFree.exists_maxTightSet_decomposition`,
  `PaperLib.InfiniteMatching.IsInadmissible.isHindered_of_countable`: tight-union dichotomy,
  residual stacking, maximum saturated tight block decomposition, and countable inadmissibility.
- `PaperLib.InfiniteMatching.IsWaveFree.encard_uncovered_lt_of_finite_delete`: exact quantitative
  hindrance-defect bound for finite bottom-vertex deletions from wave-free graphs.

## References

- R. Aharoni, *König's duality theorem for infinite bipartite graphs*, J. London Math. Soc. (2)
  29 (1984), no. 1, 1–12, doi:10.1112/jlms/s2-29.1.1.
- R. Aharoni, *Infinite matching theory*, Discrete Math. 95 (1991), 5–22,
  doi:10.1016/0012-365x(91)90327-x.
- R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer, 2017,
  Section 8.4, doi:10.1007/978-3-662-53622-3.
-/

public section

open Set

namespace PaperLib.InfiniteMatching

universe u v

/-! ### 1. Separator–Matching Waves and the Natural Partial Order -/

section WavePairAPI

variable {A : Type u} {B : Type v}

/-- A *separator–matching wave* `(sepTop, sepBot, matching)` in a bipartite graph
`G : BipartiteGraph A B`: `(sepTop, sepBot)` is a vertex cover of `G` separating `A` from `B`,
`matching` is a matching in `G` with top endpoints in `sepTopᶜ` and bottom endpoints in `sepBot`,
and `matching` saturates `sepBot`. -/
@[ext]
structure WavePair (G : BipartiteGraph A B) where
  /-- The top part of the separator `S = (sepTop, sepBot)`. -/
  sepTop : Set A
  /-- The bottom part of the separator `S = (sepTop, sepBot)`. -/
  sepBot : Set B
  /-- The matching saturating `sepBot` from `sepTopᶜ`. -/
  matching : Set (A × B)
  /-- `(sepTop, sepBot)` separates `A` from `B` (covers every edge of `G`). -/
  isVertexCover : IsVertexCover G sepTop sepBot
  /-- `matching` is a matching in `G`. -/
  isMatching : G.IsMatching matching
  /-- Every edge of `matching` starts outside `sepTop`. -/
  fstNotMemSepTop : ∀ p ∈ matching, p.fst ∉ sepTop
  /-- Every edge of `matching` lands inside `sepBot`. -/
  sndMemSepBot : ∀ p ∈ matching, p.snd ∈ sepBot
  /-- `matching` covers every vertex of `sepBot`. -/
  coversBotSepBot : BipartiteGraph.CoversBot matching sepBot

/-- The wave top set `W(w) = w.sepTopᶜ` behind the separator of a wave `w`. -/
def WavePair.topSet {G : BipartiteGraph A B} (w : WavePair G) : Set A :=
  w.sepTopᶜ

@[grind =]
theorem WavePair.topSet_def {G : BipartiteGraph A B} (w : WavePair G) :
    w.topSet = w.sepTopᶜ := by rfl

/-- The bottom separator `w.sepBot` of a wave equals the neighborhood image of `w.topSet`. -/
theorem WavePair.sepBot_eq_topNeighborImage {G : BipartiteGraph A B} (w : WavePair G) :
    w.sepBot = topNeighborImage G w.topSet := by
  ext b
  constructor
  · intro hb
    obtain ⟨a, hab⟩ := w.coversBotSepBot b hb
    exact mem_topNeighborImage_iff.mpr ⟨a, w.fstNotMemSepTop (a, b) hab, w.isMatching.adj hab⟩
  · intro hb
    obtain ⟨a, ha, hadj⟩ := mem_topNeighborImage_iff.mp hb
    exact ((isVertexCover_def G w.sepTop w.sepBot).mp w.isVertexCover hadj).resolve_left ha

/-- Two separator–matching waves with the same top separator and matching are equal. -/
theorem WavePair.ext_sepTop_matching {G : BipartiteGraph A B} {w₁ w₂ : WavePair G}
    (hsep : w₁.sepTop = w₂.sepTop) (hM : w₁.matching = w₂.matching) : w₁ = w₂ := by
  apply WavePair.ext hsep _ hM
  rw [w₁.sepBot_eq_topNeighborImage, w₂.sepBot_eq_topNeighborImage, topSet_def, topSet_def, hsep]

/-- Two separator–matching waves with the same wave top set and matching are equal. -/
theorem WavePair.ext_topSet_matching {G : BipartiteGraph A B} {w₁ w₂ : WavePair G}
    (htop : w₁.topSet = w₂.topSet) (hM : w₁.matching = w₂.matching) : w₁ = w₂ := by
  apply WavePair.ext_sepTop_matching _ hM
  exact compl_injective htop

/-- Every separator–matching wave yields a neighborhood wave `(w.topSet, w.matching)`. -/
theorem WavePair.isWave {G : BipartiteGraph A B} (w : WavePair G) :
    IsWave G w.topSet w.matching := by
  rw [isWave_def]
  refine ⟨w.isMatching, fun p hp ↦ w.fstNotMemSepTop p hp, ?_⟩
  rw [← w.sepBot_eq_topNeighborImage]
  exact w.coversBotSepBot

/-- Construct a separator–matching wave from a neighborhood wave `(W, M)`. -/
def WavePair.ofIsWave {G : BipartiteGraph A B} {W : Set A} {M : Set (A × B)}
    (hW : IsWave G W M) : WavePair G where
  sepTop := Wᶜ
  sepBot := topNeighborImage G W
  matching := M
  isVertexCover := (isVertexCover_def G Wᶜ (topNeighborImage G W)).mpr fun a b hab ↦ by
    by_cases ha : a ∈ W
    · exact Or.inr (mem_topNeighborImage_iff.mpr ⟨a, ha, hab⟩)
    · exact Or.inl ha
  isMatching := hW.isMatching
  fstNotMemSepTop p hp := not_not.mpr (hW.fst_mem hp)
  sndMemSepBot p hp := hW.snd_mem_neighborImage hp
  coversBotSepBot := hW.coversBot_neighborImage

@[simp, grind =]
theorem WavePair.ofIsWave_sepTop {G : BipartiteGraph A B} {W : Set A} {M : Set (A × B)}
    (hW : IsWave G W M) : (WavePair.ofIsWave hW).sepTop = Wᶜ := by rfl

@[simp, grind =]
theorem WavePair.ofIsWave_sepBot {G : BipartiteGraph A B} {W : Set A} {M : Set (A × B)}
    (hW : IsWave G W M) : (WavePair.ofIsWave hW).sepBot = topNeighborImage G W := by rfl

@[simp, grind =]
theorem WavePair.ofIsWave_matching {G : BipartiteGraph A B} {W : Set A} {M : Set (A × B)}
    (hW : IsWave G W M) : (WavePair.ofIsWave hW).matching = M := by rfl

@[simp, grind =]
theorem WavePair.ofIsWave_topSet {G : BipartiteGraph A B} {W : Set A} {M : Set (A × B)}
    (hW : IsWave G W M) : (WavePair.ofIsWave hW).topSet = W := by
  rw [WavePair.topSet_def, WavePair.ofIsWave_sepTop, compl_compl]

/-- Canonical equivalence between separator–matching waves `WavePair G` and neighborhood waves
`{p : Set A × Set (A × B) // IsWave G p.fst p.snd}`. -/
def WavePair.equivSubtypeIsWave (G : BipartiteGraph A B) :
    WavePair G ≃ {p : Set A × Set (A × B) // IsWave G p.fst p.snd} where
  toFun w := ⟨(w.topSet, w.matching), w.isWave⟩
  invFun p := WavePair.ofIsWave p.property
  left_inv w := by
    apply WavePair.ext_topSet_matching
    · exact WavePair.ofIsWave_topSet w.isWave
    · rfl
  right_inv p := by
    apply Subtype.ext
    ext <;> simp [WavePair.ofIsWave_topSet]

/-- The trivial empty wave `(Set.univ, ∅, ∅)` in `G`. -/
def WavePair.empty (G : BipartiteGraph A B) : WavePair G :=
  WavePair.ofIsWave (isWave_empty G)

@[simp, grind =]
theorem WavePair.empty_sepTop (G : BipartiteGraph A B) :
    (WavePair.empty G).sepTop = Set.univ := by
  change (WavePair.ofIsWave (isWave_empty G)).sepTop = Set.univ
  simp

@[simp, grind =]
theorem WavePair.empty_sepBot (G : BipartiteGraph A B) :
    (WavePair.empty G).sepBot = ∅ := by
  change (WavePair.ofIsWave (isWave_empty G)).sepBot = ∅
  simp

@[simp, grind =]
theorem WavePair.empty_matching (G : BipartiteGraph A B) :
    (WavePair.empty G).matching = ∅ := by rfl

@[simp, grind =]
theorem WavePair.empty_topSet (G : BipartiteGraph A B) :
    (WavePair.empty G).topSet = ∅ := by
  rw [WavePair.topSet_def, WavePair.empty_sepTop, compl_univ]

/-- A separator–matching wave `w` is a *hindrance* if `w.topSet` contains an unmatched vertex. -/
def WavePair.IsHindrance {G : BipartiteGraph A B} (w : WavePair G) : Prop :=
  (w.topSet ∩ topUncovered w.matching).Nonempty

@[grind =]
theorem WavePair.isHindrance_def {G : BipartiteGraph A B} (w : WavePair G) :
    w.IsHindrance ↔ (w.topSet ∩ topUncovered w.matching).Nonempty := by rfl

theorem WavePair.isHindrance_iff {G : BipartiteGraph A B} (w : WavePair G) :
    w.IsHindrance ↔ PaperLib.InfiniteMatching.IsHindrance G w.topSet w.matching := by
  rw [WavePair.isHindrance_def, PaperLib.InfiniteMatching.isHindrance_def]
  exact ⟨fun h ↦ ⟨w.isWave, h⟩, fun h ↦ h.2⟩

/-- A separator–matching wave `w` is *balanced* if `w.matching` covers all of `w.topSet`. -/
def WavePair.IsBalanced {G : BipartiteGraph A B} (w : WavePair G) : Prop :=
  BipartiteGraph.CoversTop w.matching w.topSet

@[grind =]
theorem WavePair.isBalanced_def {G : BipartiteGraph A B} (w : WavePair G) :
    w.IsBalanced ↔ BipartiteGraph.CoversTop w.matching w.topSet := by rfl

theorem WavePair.isBalanced_iff {G : BipartiteGraph A B} (w : WavePair G) :
    w.IsBalanced ↔ IsBalancedWave G w.topSet w.matching := by
  rw [WavePair.isBalanced_def, isBalancedWave_def]
  exact ⟨fun h ↦ ⟨w.isWave, h⟩, fun h ↦ h.2⟩

/-- A separator–matching wave `w` is an *impediment* if `(w.topSet, w.matching)` is a rayless
hindrance in `G`. -/
def WavePair.IsImpediment {G : BipartiteGraph A B} (w : WavePair G) : Prop :=
  PaperLib.InfiniteMatching.IsImpediment G w.topSet w.matching

@[grind =]
theorem WavePair.isImpediment_def {G : BipartiteGraph A B} (w : WavePair G) :
    w.IsImpediment ↔ PaperLib.InfiniteMatching.IsImpediment G w.topSet w.matching := by rfl

/-- The residual induced bipartite graph `G[w.sepTop, w.sepBotᶜ]` after removing a wave `w`. -/
@[expose]
def WavePair.residualGraph {G : BipartiteGraph A B} (w : WavePair G) :
    BipartiteGraph ↑w.sepTop ↑(w.sepBotᶜ) :=
  G.induce w.sepTop w.sepBotᶜ

@[grind =]
theorem WavePair.residualGraph_def {G : BipartiteGraph A B} (w : WavePair G) :
    w.residualGraph = G.induce w.sepTop w.sepBotᶜ := by rfl

/-- The natural extension partial order on separator–matching waves: `w₁ ≤ w₂` iff
`w₂.sepTop ⊆ w₁.sepTop` (equivalently `w₁.topSet ⊆ w₂.topSet`) and `w₁.matching ⊆ w₂.matching`. -/
instance WavePair.instPartialOrder {G : BipartiteGraph A B} : PartialOrder (WavePair G) where
  le w₁ w₂ := w₂.sepTop ⊆ w₁.sepTop ∧ w₁.matching ⊆ w₂.matching
  le_refl _ := ⟨Subset.rfl, Subset.rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₂₃.1.trans h₁₂.1, h₁₂.2.trans h₂₃.2⟩
  le_antisymm _ _ h₁₂ h₂₁ :=
    WavePair.ext_sepTop_matching (Subset.antisymm h₂₁.1 h₁₂.1) (Subset.antisymm h₁₂.2 h₂₁.2)

/-- The trivial wave `WavePair.empty G` is the least element of `WavePair G`. -/
instance WavePair.instOrderBot {G : BipartiteGraph A B} : OrderBot (WavePair G) where
  bot := WavePair.empty G
  bot_le w := ⟨by simp, by rw [WavePair.empty_matching]; exact empty_subset _⟩

theorem WavePair.le_iff_sepTop_and_matching {G : BipartiteGraph A B} {w₁ w₂ : WavePair G} :
    w₁ ≤ w₂ ↔ w₂.sepTop ⊆ w₁.sepTop ∧ w₁.matching ⊆ w₂.matching := by rfl

theorem WavePair.le_iff_topSet_and_matching {G : BipartiteGraph A B} {w₁ w₂ : WavePair G} :
    w₁ ≤ w₂ ↔ w₁.topSet ⊆ w₂.topSet ∧ w₁.matching ⊆ w₂.matching := by
  rw [WavePair.le_iff_sepTop_and_matching, WavePair.topSet_def, WavePair.topSet_def,
    compl_subset_compl]

theorem WavePair.sepBot_mono_of_le {G : BipartiteGraph A B} {w₁ w₂ : WavePair G} (h : w₁ ≤ w₂) :
    w₁.sepBot ⊆ w₂.sepBot := by
  rw [w₁.sepBot_eq_topNeighborImage, w₂.sepBot_eq_topNeighborImage]
  exact topNeighborImage_mono (WavePair.le_iff_topSet_and_matching.mp h).1

/-- Every edge of `w₂.matching \ w₁.matching` when `w₁ ≤ w₂` starts in `w₁.sepTop` and lands
outside `w₁.sepBot`. -/
theorem WavePair.mem_sepTop_and_notMem_sepBot_of_mem_diff {G : BipartiteGraph A B}
    {w₁ w₂ : WavePair G} (h : w₁ ≤ w₂) {p : A × B} (hp : p ∈ w₂.matching \ w₁.matching) :
    p.fst ∈ w₁.sepTop ∧ p.snd ∉ w₁.sepBot := by
  rcases p with ⟨a, b⟩
  rcases hp with ⟨hp₂, hp₁⟩
  have hle := WavePair.le_iff_sepTop_and_matching.mp h
  have hb : b ∉ w₁.sepBot := by
    intro hb₁
    obtain ⟨a₁, ha₁⟩ := w₁.coversBotSepBot b hb₁
    have ha_eq : a = a₁ := w₂.isMatching.eq_of_right hp₂ (hle.2 ha₁)
    exact hp₁ (ha_eq ▸ ha₁)
  have ha : a ∈ w₁.sepTop :=
    ((isVertexCover_def G w₁.sepTop w₁.sepBot).mp w₁.isVertexCover
      (w₂.isMatching.adj hp₂)).resolve_right hb
  exact ⟨ha, hb⟩

/-- Every vertex of `w₁.topSet` left uncovered by `w₁.matching` remains uncovered in any extension
`w₂ ≥ w₁`. -/
theorem WavePair.topUncovered_mono_of_le {G : BipartiteGraph A B} {w₁ w₂ : WavePair G}
    (h : w₁ ≤ w₂) {a : A} (ha₁ : a ∈ w₁.topSet) (hunc : a ∈ topUncovered w₁.matching) :
    a ∈ w₂.topSet ∧ a ∈ topUncovered w₂.matching := by
  refine ⟨(WavePair.le_iff_topSet_and_matching.mp h).1 ha₁, ?_⟩
  rw [mem_topUncovered_iff]
  intro b hab₂
  by_cases hab₁ : (a, b) ∈ w₁.matching
  · exact (mem_topUncovered_iff.mp hunc) b hab₁
  · exact ha₁ (w₁.mem_sepTop_and_notMem_sepBot_of_mem_diff h ⟨hab₂, hab₁⟩).1

/-- The quotient wave `w₂ / w₁` in the residual graph `w₁.residualGraph` for `w₁ ≤ w₂`. -/
def WavePair.diffWave {G : BipartiteGraph A B} {w₁ w₂ : WavePair G} (h : w₁ ≤ w₂) :
    WavePair w₁.residualGraph where
  sepTop := {a : ↑w₁.sepTop | a.val ∈ w₂.sepTop}
  sepBot := {b : ↑(w₁.sepBotᶜ) | b.val ∈ w₂.sepBot}
  matching := {p : ↑w₁.sepTop × ↑(w₁.sepBotᶜ) | (p.fst.val, p.snd.val) ∈ w₂.matching \ w₁.matching}
  isVertexCover := (isVertexCover_def w₁.residualGraph _ _).mpr fun a b hab ↦
    (isVertexCover_def G w₂.sepTop w₂.sepBot).mp w₂.isVertexCover hab
  isMatching := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, b⟩ hp
      exact w₂.isMatching.adj hp.1
    · intro a b₁ b₂ h₁ h₂
      exact Subtype.ext (w₂.isMatching.eq_of_left h₁.1 h₂.1)
    · intro a₁ a₂ b h₁ h₂
      exact Subtype.ext (w₂.isMatching.eq_of_right h₁.1 h₂.1)
  fstNotMemSepTop p hp := w₂.fstNotMemSepTop (p.fst.val, p.snd.val) hp.1
  sndMemSepBot p hp := w₂.sndMemSepBot (p.fst.val, p.snd.val) hp.1
  coversBotSepBot b hb := by
    obtain ⟨a, hab⟩ := w₂.coversBotSepBot b.val hb
    have hnot : (a, b.val) ∉ w₁.matching := fun hm ↦ b.property (w₁.sndMemSepBot _ hm)
    have ha : a ∈ w₁.sepTop := (w₁.mem_sepTop_and_notMem_sepBot_of_mem_diff h ⟨hab, hnot⟩).1
    exact ⟨⟨a, ha⟩, hab, hnot⟩

@[simp, grind =]
theorem WavePair.diffWave_sepTop {G : BipartiteGraph A B} {w₁ w₂ : WavePair G} (h : w₁ ≤ w₂) :
    (w₁.diffWave h).sepTop = {a : ↑w₁.sepTop | a.val ∈ w₂.sepTop} := by rfl

@[simp, grind =]
theorem WavePair.diffWave_sepBot {G : BipartiteGraph A B} {w₁ w₂ : WavePair G} (h : w₁ ≤ w₂) :
    (w₁.diffWave h).sepBot = {b : ↑(w₁.sepBotᶜ) | b.val ∈ w₂.sepBot} := by rfl

@[simp, grind =]
theorem WavePair.diffWave_matching {G : BipartiteGraph A B} {w₁ w₂ : WavePair G} (h : w₁ ≤ w₂) :
    (w₁.diffWave h).matching =
      {p : ↑w₁.sepTop × ↑(w₁.sepBotᶜ) | (p.fst.val, p.snd.val) ∈ w₂.matching \ w₁.matching} := by
  rfl

/-- Composing a wave `w₁` in `G` with a wave `w₂` in `w₁.residualGraph` produces a wave in `G`. -/
def WavePair.compose {G : BipartiteGraph A B} (w₁ : WavePair G)
    (w₂ : WavePair w₁.residualGraph) : WavePair G where
  sepTop := Subtype.val '' w₂.sepTop
  sepBot := w₁.sepBot ∪ Subtype.val '' w₂.sepBot
  matching := w₁.matching ∪ Prod.map Subtype.val Subtype.val '' w₂.matching
  isVertexCover := (isVertexCover_def G _ _).mpr fun a b hab ↦ by
    by_cases ha : a ∈ w₁.sepTop
    · by_cases hb : b ∈ w₁.sepBot
      · exact Or.inr (Or.inl hb)
      · have hab' : w₁.residualGraph.Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
        have hvc := (isVertexCover_def w₁.residualGraph w₂.sepTop w₂.sepBot).mp w₂.isVertexCover
        rcases hvc hab' with ha₂ | hb₂
        · exact Or.inl ⟨⟨a, ha⟩, ha₂, rfl⟩
        · exact Or.inr (Or.inr ⟨⟨b, hb⟩, hb₂, rfl⟩)
    · exact Or.inr (Or.inl
        (((isVertexCover_def G w₁.sepTop w₁.sepBot).mp w₁.isVertexCover hab).resolve_left ha))
  isMatching := by
    have hM₂ : G.IsMatching (Prod.map Subtype.val Subtype.val '' w₂.matching) :=
      w₂.isMatching.induce_image
    refine ⟨union_subset w₁.isMatching.subset_edgeSet hM₂.subset_edgeSet, ?_, ?_⟩
    · intro a b₁ b₂ h₁ h₂
      rcases h₁ with h₁ | ⟨⟨a₁, b₁'⟩, hm₁, heq₁⟩ <;>
        rcases h₂ with h₂ | ⟨⟨a₂, b₂'⟩, hm₂, heq₂⟩
      · exact w₁.isMatching.eq_of_left h₁ h₂
      · simp only [Prod.map_apply, Prod.mk.injEq] at heq₂
        exact False.elim (w₁.fstNotMemSepTop (a, b₁) h₁ (heq₂.1 ▸ a₂.property))
      · simp only [Prod.map_apply, Prod.mk.injEq] at heq₁
        exact False.elim (w₁.fstNotMemSepTop (a, b₂) h₂ (heq₁.1 ▸ a₁.property))
      · exact hM₂.eq_of_left ⟨(a₁, b₁'), hm₁, heq₁⟩ ⟨(a₂, b₂'), hm₂, heq₂⟩
    · intro a₁ a₂ b h₁ h₂
      rcases h₁ with h₁ | ⟨⟨a₁', b₁⟩, hm₁, heq₁⟩ <;>
        rcases h₂ with h₂ | ⟨⟨a₂', b₂⟩, hm₂, heq₂⟩
      · exact w₁.isMatching.eq_of_right h₁ h₂
      · simp only [Prod.map_apply, Prod.mk.injEq] at heq₂
        exact False.elim (b₂.property (heq₂.2.symm ▸ w₁.sndMemSepBot (a₁, b) h₁))
      · simp only [Prod.map_apply, Prod.mk.injEq] at heq₁
        exact False.elim (b₁.property (heq₁.2.symm ▸ w₁.sndMemSepBot (a₂, b) h₂))
      · exact hM₂.eq_of_right ⟨(a₁', b₁), hm₁, heq₁⟩ ⟨(a₂', b₂), hm₂, heq₂⟩
  fstNotMemSepTop := by
    rintro ⟨a, b⟩ (h₁ | ⟨⟨a', b'⟩, hm, heq⟩) ⟨a₂, ha₂, haeq⟩
    · exact w₁.fstNotMemSepTop (a, b) h₁ (haeq ▸ a₂.property)
    · simp only [Prod.map_apply, Prod.mk.injEq] at heq
      have hsub : a' = a₂ := Subtype.ext (heq.1.trans haeq.symm)
      exact w₂.fstNotMemSepTop (a', b') hm (hsub ▸ ha₂)
  sndMemSepBot := by
    rintro ⟨a, b⟩ (h₁ | ⟨⟨a', b'⟩, hm, heq⟩)
    · exact Or.inl (w₁.sndMemSepBot (a, b) h₁)
    · simp only [Prod.map_apply, Prod.mk.injEq] at heq
      exact Or.inr ⟨b', w₂.sndMemSepBot (a', b') hm, heq.2⟩
  coversBotSepBot := by
    rintro b (hb₁ | ⟨b', hb₂, rfl⟩)
    · obtain ⟨a, ha⟩ := w₁.coversBotSepBot b hb₁
      exact ⟨a, Or.inl ha⟩
    · obtain ⟨a', ha'⟩ := w₂.coversBotSepBot b' hb₂
      exact ⟨a'.val, Or.inr ⟨(a', b'), ha', rfl⟩⟩

@[simp, grind =]
theorem WavePair.compose_sepTop {G : BipartiteGraph A B} (w₁ : WavePair G)
    (w₂ : WavePair w₁.residualGraph) : (w₁.compose w₂).sepTop = Subtype.val '' w₂.sepTop := by rfl

@[simp, grind =]
theorem WavePair.compose_sepBot {G : BipartiteGraph A B} (w₁ : WavePair G)
    (w₂ : WavePair w₁.residualGraph) :
    (w₁.compose w₂).sepBot = w₁.sepBot ∪ Subtype.val '' w₂.sepBot := by rfl

@[simp, grind =]
theorem WavePair.compose_matching {G : BipartiteGraph A B} (w₁ : WavePair G)
    (w₂ : WavePair w₁.residualGraph) :
    (w₁.compose w₂).matching =
      w₁.matching ∪ Prod.map Subtype.val Subtype.val '' w₂.matching := by rfl

theorem WavePair.le_compose {G : BipartiteGraph A B} (w₁ : WavePair G)
    (w₂ : WavePair w₁.residualGraph) : w₁ ≤ w₁.compose w₂ := by
  rw [WavePair.le_iff_sepTop_and_matching, WavePair.compose_sepTop, WavePair.compose_matching]
  exact ⟨fun _ ⟨a', _, ha⟩ ↦ ha ▸ a'.property, subset_union_left⟩

/-- Composing `w₁` with the quotient wave `w₁.diffWave h` recovers `w₂`. -/
theorem WavePair.compose_diffWave {G : BipartiteGraph A B} {w₁ w₂ : WavePair G} (h : w₁ ≤ w₂) :
    w₁.compose (w₁.diffWave h) = w₂ := by
  have hle := WavePair.le_iff_sepTop_and_matching.mp h
  apply WavePair.ext_sepTop_matching
  · rw [WavePair.compose_sepTop, WavePair.diffWave_sepTop]
    ext a
    constructor
    · rintro ⟨a', ha', rfl⟩; exact ha'
    · intro ha; exact ⟨⟨a, hle.1 ha⟩, ha, rfl⟩
  · rw [WavePair.compose_matching, WavePair.diffWave_matching]
    ext ⟨a, b⟩
    constructor
    · rintro (hm₁ | ⟨⟨a', b'⟩, hm₂, heq⟩)
      · exact hle.2 hm₁
      · simp only [Prod.map_apply, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact hm₂.1
    · intro hm₂
      by_cases hm₁ : (a, b) ∈ w₁.matching
      · exact Or.inl hm₁
      · obtain ⟨ha, hb⟩ := w₁.mem_sepTop_and_notMem_sepBot_of_mem_diff h ⟨hm₂, hm₁⟩
        exact Or.inr ⟨(⟨a, ha⟩, ⟨b, hb⟩), ⟨hm₂, hm₁⟩, rfl⟩

/-- Least upper bound of a chain of separator–matching waves in `WavePair G`. -/
def WavePair.chainSup {G : BipartiteGraph A B} {c : Set (WavePair G)}
    (hc : IsChain (· ≤ ·) c) : WavePair G :=
  WavePair.ofIsWave (W := ⋃ w ∈ c, w.topSet) (M := ⋃ w ∈ c, w.matching) <| by
    let φ : WavePair G → Set A × Set (A × B) := fun w ↦ (w.topSet, w.matching)
    let c' : Set (Set A × Set (A × B)) := φ '' c
    have hcW : ∀ p ∈ c', IsWave G p.fst p.snd := by
      rintro _ ⟨w, _, rfl⟩; exact w.isWave
    have hch' : IsChain (fun p q : Set A × Set (A × B) ↦ p.fst ⊆ q.fst ∧ p.snd ⊆ q.snd) c' := by
      rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ hne
      have hwne : w₁ ≠ w₂ := fun h ↦ hne (congrArg φ h)
      rcases hc hw₁ hw₂ hwne with hle | hle
      · exact Or.inl (WavePair.le_iff_topSet_and_matching.mp hle)
      · exact Or.inr (WavePair.le_iff_topSet_and_matching.mp hle)
    have hU := IsWave.iUnion_of_chain hcW hch'
    have hW : (⋃ p ∈ c', p.fst) = ⋃ w ∈ c, w.topSet := by
      ext a; simp [c', φ]
    have hM : (⋃ p ∈ c', p.snd) = ⋃ w ∈ c, w.matching := by
      ext p; simp [c', φ]
    rwa [hW, hM] at hU

@[simp, grind =]
theorem WavePair.chainSup_topSet {G : BipartiteGraph A B} {c : Set (WavePair G)}
    (hc : IsChain (· ≤ ·) c) : (WavePair.chainSup hc).topSet = ⋃ w ∈ c, w.topSet := by
  exact WavePair.ofIsWave_topSet _

@[simp, grind =]
theorem WavePair.chainSup_matching {G : BipartiteGraph A B} {c : Set (WavePair G)}
    (hc : IsChain (· ≤ ·) c) : (WavePair.chainSup hc).matching = ⋃ w ∈ c, w.matching := by rfl

/-- `WavePair.chainSup hc` is the least upper bound of `c` in `WavePair G`. -/
theorem WavePair.isLUB_chainSup {G : BipartiteGraph A B} {c : Set (WavePair G)}
    (hc : IsChain (· ≤ ·) c) : IsLUB c (WavePair.chainSup hc) := by
  constructor
  · intro w hw
    rw [WavePair.le_iff_topSet_and_matching, WavePair.chainSup_topSet, WavePair.chainSup_matching]
    exact ⟨subset_biUnion_of_mem (u := fun w : WavePair G ↦ w.topSet) hw,
      subset_biUnion_of_mem (u := fun w : WavePair G ↦ w.matching) hw⟩
  · intro u hu
    rw [WavePair.le_iff_topSet_and_matching, WavePair.chainSup_topSet, WavePair.chainSup_matching]
    refine ⟨iUnion₂_subset fun w hw ↦ (WavePair.le_iff_topSet_and_matching.mp (hu hw)).1,
      iUnion₂_subset fun w hw ↦ (WavePair.le_iff_topSet_and_matching.mp (hu hw)).2⟩

/-- **Zorn-lemma maximal wave extension**: every separator–matching wave `w₀` extends to a maximal
wave `w ≥ w₀` in `WavePair G`. -/
theorem WavePair.exists_maximal_ge {G : BipartiteGraph A B} (w₀ : WavePair G) :
    ∃ w : WavePair G, w₀ ≤ w ∧ Maximal (fun _ : WavePair G ↦ True) w := by
  have hz := zorn_le₀ (s := Set.Ici w₀) fun c hcS hch ↦ by
    by_cases hne : c.Nonempty
    · obtain ⟨w₁, hw₁⟩ := hne
      refine ⟨WavePair.chainSup hch, ?_, fun w hw ↦ (WavePair.isLUB_chainSup hch).1 hw⟩
      exact (hcS hw₁).trans ((WavePair.isLUB_chainSup hch).1 hw₁)
    · rw [not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨w₀, show w₀ ≤ w₀ from le_rfl, fun _ h ↦ False.elim h⟩
  obtain ⟨w, hw₀, hmax⟩ := hz
  refine ⟨w, hw₀, trivial, fun u _ hwu ↦ ?_⟩
  exact hmax (hw₀.trans hwu) hwu

/-- Every bipartite graph `G` admits a maximal separator–matching wave. -/
theorem WavePair.exists_maximal (G : BipartiteGraph A B) :
    ∃ w : WavePair G, Maximal (fun _ : WavePair G ↦ True) w := by
  obtain ⟨w, _, hmax⟩ := (WavePair.empty G).exists_maximal_ge
  exact ⟨w, hmax⟩

/-- A separator–matching wave `w` is maximal in `WavePair G` if and only if its residual graph
`w.residualGraph` is wave-free. -/
theorem WavePair.isMaximal_iff_isWaveFree_residual {G : BipartiteGraph A B} (w : WavePair G) :
    Maximal (fun _ : WavePair G ↦ True) w ↔ IsWaveFree w.residualGraph := by
  constructor
  · intro hmax
    rw [isWaveFree_def]
    intro W' M' hW'
    let w' : WavePair w.residualGraph := WavePair.ofIsWave hW'
    have hle : w ≤ w.compose w' := w.le_compose w'
    have hge : w.compose w' ≤ w := hmax.2 trivial hle
    have hsep : (w.compose w').sepTop = w.sepTop :=
      Subset.antisymm (WavePair.le_iff_sepTop_and_matching.mp hle).1
        (WavePair.le_iff_sepTop_and_matching.mp hge).1
    ext a
    simp only [mem_empty_iff_false, iff_false]
    intro haW'
    have ha_in : a.val ∈ (w.compose w').sepTop := hsep.symm ▸ a.property
    rw [WavePair.compose_sepTop] at ha_in
    rcases ha_in with ⟨a', ha', haeq⟩
    have haeq' : a' = a := Subtype.ext haeq
    have ha_compl : a ∈ W'ᶜ := by
      have : a' ∈ w'.sepTop := ha'
      rwa [WavePair.ofIsWave_sepTop, haeq'] at this
    exact ha_compl haW'
  · intro hWF
    refine ⟨trivial, fun u _ hwu ↦ ?_⟩
    have hW : (w.diffWave hwu).topSet = ∅ :=
      (isWaveFree_def w.residualGraph).mp hWF _ _ (w.diffWave hwu).isWave
    have hM : (w.diffWave hwu).matching = ∅ := by
      ext p
      simp only [mem_empty_iff_false, iff_false]
      intro hp
      have hp_mem : p.fst ∈ (w.diffWave hwu).topSet := (w.diffWave hwu).fstNotMemSepTop p hp
      rw [hW] at hp_mem
      exact hp_mem
    have hdiff_eq : w.diffWave hwu = WavePair.empty w.residualGraph :=
      WavePair.ext_topSet_matching (by rw [hW, WavePair.empty_topSet]) hM
    have hu_eq : u = w := by
      rw [← w.compose_diffWave hwu, hdiff_eq]
      apply WavePair.ext_sepTop_matching
      · rw [WavePair.compose_sepTop, WavePair.empty_sepTop]
        ext a
        simp
      · rw [WavePair.compose_matching, WavePair.empty_matching]
        simp
    exact hu_eq.le

end WavePairAPI

/-! ### 2. Arbitrary Well-Ordered Wave Unions and Uniqueness of the Maximum Wave Separator -/

section ArbitraryWaveUnions

variable {A : Type u} {B : Type v}

/-- Union of two waves `(W₁, M₁)` and `(W₂, M₂)` preserving `(W₁, M₁)` on `W₁ × N_G(W₁)`:
`M₁ ∪ {p ∈ M₂ | p.snd ∉ topNeighborImage G W₁}` is a wave on `W₁ ∪ W₂`, and every vertex of
`W₁ ∩ topUncovered M₁` remains uncovered. -/
theorem IsWave.union_wave {G : BipartiteGraph A B} {W₁ W₂ : Set A} {M₁ M₂ : Set (A × B)}
    (h₁ : IsWave G W₁ M₁) (h₂ : IsWave G W₂ M₂) :
    let M := M₁ ∪ {p ∈ M₂ | p.snd ∉ topNeighborImage G W₁}
    IsWave G (W₁ ∪ W₂) M ∧ M₁ ⊆ M ∧
      W₁ ∩ topUncovered M₁ ⊆ (W₁ ∪ W₂) ∩ topUncovered M := by
  intro M
  have hM_match : G.IsMatching M := by
    refine ⟨union_subset h₁.isMatching.subset_edgeSet
      ((sep_subset M₂ _).trans h₂.isMatching.subset_edgeSet), ?_, ?_⟩
    · intro a b₁ b₂ hm₁ hm₂
      rcases hm₁ with hm₁ | ⟨hm₁, hnb₁⟩ <;> rcases hm₂ with hm₂ | ⟨hm₂, hnb₂⟩
      · exact h₁.isMatching.eq_of_left hm₁ hm₂
      · exact False.elim (hnb₂ (mem_topNeighborImage_iff.mpr
          ⟨a, h₁.fst_mem hm₁, h₂.isMatching.adj hm₂⟩))
      · exact False.elim (hnb₁ (mem_topNeighborImage_iff.mpr
          ⟨a, h₁.fst_mem hm₂, h₂.isMatching.adj hm₁⟩))
      · exact h₂.isMatching.eq_of_left hm₁ hm₂
    · intro a₁ a₂ b hm₁ hm₂
      rcases hm₁ with hm₁ | ⟨hm₁, hnb₁⟩ <;> rcases hm₂ with hm₂ | ⟨hm₂, hnb₂⟩
      · exact h₁.isMatching.eq_of_right hm₁ hm₂
      · exact False.elim (hnb₂ (h₁.snd_mem_neighborImage (p := (a₁, b)) hm₁))
      · exact False.elim (hnb₁ (h₁.snd_mem_neighborImage (p := (a₂, b)) hm₂))
      · exact h₂.isMatching.eq_of_right hm₁ hm₂
  have hM_wave : IsWave G (W₁ ∪ W₂) M := by
    rw [isWave_def]
    refine ⟨hM_match, ?_, ?_⟩
    · rintro p (hp₁ | ⟨hp₂, _⟩)
      · exact Or.inl (h₁.fst_mem hp₁)
      · exact Or.inr (h₂.fst_mem hp₂)
    · intro b hb
      rw [topNeighborImage_union] at hb
      by_cases hb₁ : b ∈ topNeighborImage G W₁
      · obtain ⟨a, ha⟩ := h₁.coversBot_neighborImage b hb₁
        exact ⟨a, Or.inl ha⟩
      · obtain ⟨a, ha⟩ := h₂.coversBot_neighborImage b (hb.resolve_left hb₁)
        exact ⟨a, Or.inr ⟨ha, hb₁⟩⟩
  refine ⟨hM_wave, subset_union_left, ?_⟩
  rintro a ⟨haW₁, haunc⟩
  refine ⟨Or.inl haW₁, ?_⟩
  rw [mem_topUncovered_iff]
  rintro b (hm₁ | ⟨hm₂, hnb⟩)
  · exact (mem_topUncovered_iff.mp haunc) b hm₁
  · exact hnb (mem_topNeighborImage_iff.mpr ⟨a, haW₁, h₂.isMatching.adj hm₂⟩)

/-- **Arbitrary well-ordered wave union**: the union `⋃ i, W i` of any indexed family of waves
(without any chain hypothesis) carries a wave matching in `G`. -/
theorem exists_isWave_iUnion {G : BipartiteGraph A B} {ι : Type*}
    {W : ι → Set A} {M : ι → Set (A × B)} (hW : ∀ i, IsWave G (W i) (M i)) :
    ∃ M_tot : Set (A × B), IsWave G (⋃ i, W i) M_tot := by
  let r : ι → ι → Prop := WellOrderingRel
  have hwo : IsWellOrder ι r := inferInstance
  have hwf : WellFounded r := hwo.wf
  let M_tot : Set (A × B) :=
    ⋃ i : ι, {p ∈ M i | ∀ j, r j i → p.snd ∉ topNeighborImage G (W j)}
  refine ⟨M_tot, (isWave_def G (⋃ i, W i) M_tot).mpr ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · refine iUnion_subset fun i ↦ (sep_subset (M i) _).trans (hW i).isMatching.subset_edgeSet
  · intro a b₁ b₂ h₁ h₂
    rcases mem_iUnion.mp h₁ with ⟨i₁, hm₁, hmin₁⟩
    rcases mem_iUnion.mp h₂ with ⟨i₂, hm₂, hmin₂⟩
    rcases trichotomous_of r i₁ i₂ with hlt | rfl | hgt
    · exact False.elim (hmin₂ i₁ hlt (mem_topNeighborImage_iff.mpr
        ⟨a, (hW i₁).fst_mem hm₁, (hW i₂).isMatching.adj hm₂⟩))
    · exact (hW i₁).isMatching.eq_of_left hm₁ hm₂
    · exact False.elim (hmin₁ i₂ hgt (mem_topNeighborImage_iff.mpr
        ⟨a, (hW i₂).fst_mem hm₂, (hW i₁).isMatching.adj hm₁⟩))
  · intro a₁ a₂ b h₁ h₂
    rcases mem_iUnion.mp h₁ with ⟨i₁, hm₁, hmin₁⟩
    rcases mem_iUnion.mp h₂ with ⟨i₂, hm₂, hmin₂⟩
    rcases trichotomous_of r i₁ i₂ with hlt | rfl | hgt
    · exact False.elim (hmin₂ i₁ hlt ((hW i₁).snd_mem_neighborImage (p := (a₁, b)) hm₁))
    · exact (hW i₁).isMatching.eq_of_right hm₁ hm₂
    · exact False.elim (hmin₁ i₂ hgt ((hW i₂).snd_mem_neighborImage (p := (a₂, b)) hm₂))
  · intro p hp
    rcases mem_iUnion.mp hp with ⟨i, hm, _⟩
    exact mem_iUnion.mpr ⟨i, (hW i).fst_mem hm⟩
  · intro b hb
    obtain ⟨a, haU, hadj⟩ := mem_topNeighborImage_iff.mp hb
    obtain ⟨i_wit, hi_wit⟩ := mem_iUnion.mp haU
    have hne : {i : ι | b ∈ topNeighborImage G (W i)}.Nonempty :=
      ⟨i_wit, mem_topNeighborImage_iff.mpr ⟨a, hi_wit, hadj⟩⟩
    let i₀ : ι := hwf.min _ hne
    have hi₀ : b ∈ topNeighborImage G (W i₀) := hwf.min_mem _ hne
    obtain ⟨a₀, ha₀⟩ := (hW i₀).coversBot_neighborImage b hi₀
    refine ⟨a₀, mem_iUnion.mpr ⟨i₀, ha₀, fun j hj hbj ↦ hwf.not_lt_min _ hbj hj⟩⟩

/-- If at least one member of an indexed family of waves is a hindrance, then their union carries a
hindrance matching in `G`. -/
theorem exists_isHindrance_iUnion_of_exists {G : BipartiteGraph A B} {ι : Type*}
    {W : ι → Set A} {M : ι → Set (A × B)} (hW : ∀ i, IsWave G (W i) (M i))
    {i₀ : ι} (hH : IsHindrance G (W i₀) (M i₀)) :
    ∃ M_tot : Set (A × B), IsHindrance G (⋃ i, W i) M_tot := by
  obtain ⟨hWi₀, hHne⟩ := (isHindrance_def G (W i₀) (M i₀)).mp hH
  obtain ⟨M_all, hWall⟩ := exists_isWave_iUnion hW
  have hunion := hWi₀.union_wave hWall
  have hWeq : W i₀ ∪ ⋃ i, W i = ⋃ i, W i := union_eq_right.mpr (subset_iUnion W i₀)
  refine ⟨M i₀ ∪ {p ∈ M_all | p.snd ∉ topNeighborImage G (W i₀)}, ?_⟩
  rw [isHindrance_def, ← hWeq]
  exact ⟨hunion.1, hHne.mono hunion.2.2⟩

/-- The canonical maximum wave top set `W_max(G) = ⋃ {W | ∃ M, IsWave G W M}` of `G`. -/
def maxWaveTop (G : BipartiteGraph A B) : Set A :=
  ⋃ (W : Set A) (_ : ∃ M : Set (A × B), IsWave G W M), W

@[grind =]
theorem maxWaveTop_def (G : BipartiteGraph A B) :
    maxWaveTop G = ⋃ (W : Set A) (_ : ∃ M : Set (A × B), IsWave G W M), W := by rfl

theorem subset_maxWaveTop_of_isWave {G : BipartiteGraph A B} {W : Set A} {M : Set (A × B)}
    (hW : IsWave G W M) : W ⊆ maxWaveTop G := by
  rw [maxWaveTop_def]
  exact subset_iUnion₂_of_subset W ⟨M, hW⟩ Subset.rfl

/-- `maxWaveTop G` itself carries a wave matching in `G`. -/
theorem exists_isWave_maxWaveTop (G : BipartiteGraph A B) :
    ∃ M : Set (A × B), IsWave G (maxWaveTop G) M := by
  let ι := {W : Set A // ∃ M : Set (A × B), IsWave G W M}
  obtain ⟨M_tot, hM⟩ := exists_isWave_iUnion (G := G) (ι := ι) (W := fun p ↦ p.val)
    (M := fun p ↦ p.property.choose) (fun p ↦ p.property.choose_spec)
  have hEq : (⋃ p : ι, p.val) = maxWaveTop G := by
    rw [maxWaveTop_def]
    ext a
    simp [ι]
  exact ⟨M_tot, hEq ▸ hM⟩

/-- **Uniqueness of the maximum wave top set**: every maximal separator–matching wave `w` in
`WavePair G` has `w.topSet = maxWaveTop G`. -/
theorem WavePair.topSet_eq_maxWaveTop_of_isMaximal {G : BipartiteGraph A B} {w : WavePair G}
    (hmax : Maximal (fun _ : WavePair G ↦ True) w) : w.topSet = maxWaveTop G := by
  apply Subset.antisymm (subset_maxWaveTop_of_isWave w.isWave)
  rw [maxWaveTop_def]
  refine iUnion₂_subset fun W ⟨M, hW⟩ ↦ ?_
  have hu := w.isWave.union_wave hW
  let w' : WavePair G := WavePair.ofIsWave hu.1
  have hle : w ≤ w' := by
    rw [WavePair.le_iff_topSet_and_matching]
    exact ⟨by rw [WavePair.ofIsWave_topSet]; exact subset_union_left, hu.2.1⟩
  have hge : w' ≤ w := hmax.2 trivial hle
  have hsub := (WavePair.le_iff_topSet_and_matching.mp hge).1
  rw [WavePair.ofIsWave_topSet] at hsub
  exact subset_union_right.trans hsub

/-- Any two maximal separator–matching waves in `G` have the exact same top separator `sepTop`. -/
theorem WavePair.sepTop_eq_of_isMaximal {G : BipartiteGraph A B} {w₁ w₂ : WavePair G}
    (h₁ : Maximal (fun _ : WavePair G ↦ True) w₁)
    (h₂ : Maximal (fun _ : WavePair G ↦ True) w₂) : w₁.sepTop = w₂.sepTop := by
  apply compl_injective
  exact (w₁.topSet_eq_maxWaveTop_of_isMaximal h₁).trans
    (w₂.topSet_eq_maxWaveTop_of_isMaximal h₂).symm

/-- Any two maximal separator–matching waves in `G` have the exact same bottom separator
`sepBot`. -/
theorem WavePair.sepBot_eq_of_isMaximal {G : BipartiteGraph A B} {w₁ w₂ : WavePair G}
    (h₁ : Maximal (fun _ : WavePair G ↦ True) w₁)
    (h₂ : Maximal (fun _ : WavePair G ↦ True) w₂) : w₁.sepBot = w₂.sepBot := by
  rw [w₁.sepBot_eq_topNeighborImage, w₂.sepBot_eq_topNeighborImage,
    w₁.topSet_eq_maxWaveTop_of_isMaximal h₁, w₂.topSet_eq_maxWaveTop_of_isMaximal h₂]

/-- A bipartite graph `G` is *hindered* if it admits at least one hindrance. -/
def IsHindered (G : BipartiteGraph A B) : Prop :=
  ∃ (W : Set A) (M : Set (A × B)), IsHindrance G W M

@[grind =]
theorem isHindered_def (G : BipartiteGraph A B) :
    IsHindered G ↔ ∃ (W : Set A) (M : Set (A × B)), IsHindrance G W M := by rfl

theorem isHindered_iff_not_isHindranceFree (G : BipartiteGraph A B) :
    IsHindered G ↔ ¬ IsHindranceFree G := by
  rw [isHindered_def, isHindranceFree_def]
  push Not
  rfl

/-- **Hindrance absorption into maximal waves**: a bipartite graph `G` is hindered if and only if
it admits a maximal separator–matching wave that is a hindrance. -/
theorem isHindered_iff_exists_maximal_wavePair_isHindrance (G : BipartiteGraph A B) :
    IsHindered G ↔ ∃ w : WavePair G, Maximal (fun _ : WavePair G ↦ True) w ∧ w.IsHindrance := by
  constructor
  · rintro ⟨W, M, hH⟩
    obtain ⟨hW, a₀, haW, haunc⟩ := (isHindrance_def G W M).mp hH
    let w₀ : WavePair G := WavePair.ofIsWave hW
    obtain ⟨w, hle, hmax⟩ := w₀.exists_maximal_ge
    have haW' : a₀ ∈ w₀.topSet := by rw [WavePair.ofIsWave_topSet]; exact haW
    obtain ⟨ha_top, ha_unc⟩ := w₀.topUncovered_mono_of_le hle haW' haunc
    exact ⟨w, hmax, (WavePair.isHindrance_def w).mpr ⟨a₀, ha_top, ha_unc⟩⟩
  · rintro ⟨w, _, hH⟩
    exact ⟨w.topSet, w.matching, w.isHindrance_iff.mp hH⟩

/-- Removing any wave `(W, M)` from a hindrance-free bipartite graph leaves a hindrance-free
residual graph. -/
theorem IsWave.isHindranceFree_residual_of_isHindranceFree {G : BipartiteGraph A B}
    (hHF : IsHindranceFree G) {W : Set A} {M : Set (A × B)} (hW : IsWave G W M) :
    IsHindranceFree (G.induce Wᶜ (topNeighborImage G W)ᶜ) := by
  rw [isHindranceFree_def]
  intro W' M' hH'
  obtain ⟨hW', a', ha'W', ha'unc⟩ :=
    (isHindrance_def (G.induce Wᶜ (topNeighborImage G W)ᶜ) W' M').mp hH'
  have hWU := hW.union_residual hW'
  refine (isHindranceFree_def G).mp hHF (W ∪ Subtype.val '' W')
    (M ∪ Prod.map Subtype.val Subtype.val '' M') ?_
  rw [isHindrance_def]
  refine ⟨hWU, a'.val, Or.inr ⟨a', ha'W', rfl⟩, ?_⟩
  rw [mem_topUncovered_iff]
  rintro b (hm₁ | ⟨⟨a'', b''⟩, hm₂, heq⟩)
  · exact a'.property (hW.fst_mem hm₁)
  · simp only [Prod.map_apply, Prod.mk.injEq] at heq
    have haeq : a'' = a' := Subtype.ext heq.1
    exact (mem_topUncovered_iff.mp ha'unc) b'' (haeq ▸ hm₂)

end ArbitraryWaveUnions

/-! ### 3. Inadmissible Sets, Saturated Tight Blocks, and Finite Bottom-Deletion Defect Bounds -/

section TightBlocksAndDefect

variable {A : Type u} {B : Type v}

/-- A top subset `X : Set A` is *inadmissible* in `G` if it cannot be matched in `G`. -/
def IsInadmissibleTop (G : BipartiteGraph A B) (X : Set A) : Prop :=
  ¬ IsMatchableTop G X

@[grind =]
theorem isInadmissibleTop_def (G : BipartiteGraph A B) (X : Set A) :
    IsInadmissibleTop G X ↔ ¬ IsMatchableTop G X := by rfl

/-- A bipartite graph `G` is *inadmissible* if its top part cannot be matched in `G`. -/
def IsInadmissible (G : BipartiteGraph A B) : Prop :=
  ¬ IsMatchable G

@[grind =]
theorem isInadmissible_def (G : BipartiteGraph A B) :
    IsInadmissible G ↔ ¬ IsMatchable G := by rfl

theorem IsImpediment.isInadmissibleTop {G : BipartiteGraph A B} {W : Set A} {M : Set (A × B)}
    (hImp : IsImpediment G W M) : IsInadmissibleTop G W :=
  hImp.not_isMatchableTop

theorem IsImpediment.isInadmissible {G : BipartiteGraph A B} {W : Set A} {M : Set (A × B)}
    (hImp : IsImpediment G W M) : IsInadmissible G :=
  hImp.not_isMatchable

/-- On a countable top part, inadmissibility implies hinderedness. -/
theorem IsInadmissible.isHindered_of_countable [Countable A] {G : BipartiteGraph A B}
    (hInadm : IsInadmissible G) : IsHindered G := by
  rw [isHindered_iff_not_isHindranceFree]
  intro hHF
  exact hInadm hHF.isMatchable_of_countable

/-- A bipartite graph `G` is *tight-free* if `∅` is its only tight subset. -/
def IsTightFree (G : BipartiteGraph A B) : Prop :=
  ∀ W : Set A, IsTightSet G W → W = ∅

@[grind =]
theorem isTightFree_def (G : BipartiteGraph A B) :
    IsTightFree G ↔ ∀ W : Set A, IsTightSet G W → W = ∅ := by rfl

theorem IsWaveFree.isTightFree {G : BipartiteGraph A B} (hWF : IsWaveFree G) : IsTightFree G :=
  fun _ hT ↦ hWF.eq_empty_of_isTightSet hT

/-- **Tight-union dichotomy**: for any indexed family `(W i)` of tight sets in `G`, their union
`⋃ i, W i` is either tight in `G` or carries a hindrance in `G`. -/
theorem isTightSet_iUnion_or_isHindrance {G : BipartiteGraph A B} {ι : Type*} {W : ι → Set A}
    (hT : ∀ i, IsTightSet G (W i)) :
    IsTightSet G (⋃ i, W i) ∨ ∃ M : Set (A × B), IsHindrance G (⋃ i, W i) M := by
  have hBW : ∀ i, ∃ M : Set (A × B), IsBalancedWave G (W i) M :=
    fun i ↦ (hT i).exists_balancedWave
  obtain ⟨M, hMW⟩ := exists_isWave_iUnion (G := G) (W := W) (M := fun i ↦ (hBW i).choose)
    (fun i ↦ ((isBalancedWave_def G (W i) _).mp (hBW i).choose_spec).1)
  by_cases hH : ((⋃ i, W i) ∩ topUncovered M).Nonempty
  · exact Or.inr ⟨M, (isHindrance_def G (⋃ i, W i) M).mpr ⟨hMW, hH⟩⟩
  · left
    have hcov : BipartiteGraph.CoversTop M (⋃ i, W i) := by
      intro a ha
      by_contra hnot
      exact hH ⟨a, ha, mem_topUncovered_iff.mpr fun b hb ↦ hnot ⟨b, hb⟩⟩
    rw [isTightSet_def]
    refine ⟨(isMatchableTop_def G (⋃ i, W i)).mpr ⟨M, hMW.isMatching, hcov⟩, ?_⟩
    intro M' hM' hcov' b hb
    obtain ⟨a, haU, hadj⟩ := mem_topNeighborImage_iff.mp hb
    obtain ⟨i, hai⟩ := mem_iUnion.mp haU
    have hcov_i : BipartiteGraph.CoversTop M' (W i) :=
      hcov'.mono Subset.rfl (subset_iUnion W i)
    exact ((isTightSet_def G (W i)).mp (hT i)).2 M' hM' hcov_i b
      (mem_topNeighborImage_iff.mpr ⟨a, hai, hadj⟩)

/-- In a hindrance-free bipartite graph, arbitrary unions of tight sets are tight. -/
theorem IsHindranceFree.isTightSet_iUnion {G : BipartiteGraph A B} (hHF : IsHindranceFree G)
    {ι : Type*} {W : ι → Set A} (hT : ∀ i, IsTightSet G (W i)) :
    IsTightSet G (⋃ i, W i) :=
  (isTightSet_iUnion_or_isHindrance hT).resolve_right fun ⟨M, hH⟩ ↦
    (isHindranceFree_def G).mp hHF _ M hH

/-- **Residual stacking of tight sets**: if `W₁` is tight in `G` and `W₂` is tight in the residual
`G.induce W₁ᶜ (topNeighborImage G W₁)ᶜ`, then `W₁ ∪ Subtype.val '' W₂` is tight in `G`. -/
theorem IsTightSet.union_residual {G : BipartiteGraph A B} {W₁ : Set A} (hT₁ : IsTightSet G W₁)
    {W₂ : Set ↑W₁ᶜ} (hT₂ : IsTightSet (G.induce W₁ᶜ (topNeighborImage G W₁)ᶜ) W₂) :
    IsTightSet G (W₁ ∪ Subtype.val '' W₂) := by
  obtain ⟨M₁, hBW₁⟩ := hT₁.exists_balancedWave
  obtain ⟨M₂, hBW₂⟩ := hT₂.exists_balancedWave
  obtain ⟨hW₁, hcov₁⟩ := (isBalancedWave_def G W₁ M₁).mp hBW₁
  obtain ⟨hW₂, hcov₂⟩ := (isBalancedWave_def (G.induce W₁ᶜ (topNeighborImage G W₁)ᶜ) W₂ M₂).mp hBW₂
  have hWU := hW₁.union_residual hW₂
  have hcov : BipartiteGraph.CoversTop (M₁ ∪ Prod.map Subtype.val Subtype.val '' M₂)
      (W₁ ∪ Subtype.val '' W₂) := by
    rintro a (ha₁ | ⟨a', ha₂, rfl⟩)
    · obtain ⟨b, hb⟩ := hcov₁ a ha₁
      exact ⟨b, Or.inl hb⟩
    · obtain ⟨b', hb'⟩ := hcov₂ a' ha₂
      exact ⟨b'.val, Or.inr ⟨(a', b'), hb', rfl⟩⟩
  rw [isTightSet_def]
  refine ⟨(isMatchableTop_def G _).mpr ⟨_, hWU.isMatching, hcov⟩, ?_⟩
  intro M hM hcovM b hb
  let M_res₁ : Set (A × B) := {p ∈ M | p.fst ∈ W₁}
  have hM_res₁_match : G.IsMatching M_res₁ := hM.mono (sep_subset M _)
  have hM_res₁_cov : BipartiteGraph.CoversTop M_res₁ W₁ := by
    intro a ha₁
    obtain ⟨y, hy⟩ := hcovM a (Or.inl ha₁)
    exact ⟨y, hy, ha₁⟩
  have hcovN₁ : BipartiteGraph.CoversBot M_res₁ (topNeighborImage G W₁) :=
    ((isTightSet_def G W₁).mp hT₁).2 M_res₁ hM_res₁_match hM_res₁_cov
  by_cases hb₁ : b ∈ topNeighborImage G W₁
  · obtain ⟨a, ha, _⟩ := hcovN₁ b hb₁
    exact ⟨a, ha⟩
  · let M_res₂ : Set (↑W₁ᶜ × ↑(topNeighborImage G W₁)ᶜ) :=
      {p | (p.fst.val, p.snd.val) ∈ M}
    have hM_res₂_match : (G.induce W₁ᶜ (topNeighborImage G W₁)ᶜ).IsMatching M_res₂ := by
      refine ⟨fun p hp ↦ hM.adj hp, ?_, ?_⟩
      · intro x y₁ y₂ hy₁ hy₂; exact Subtype.ext (hM.eq_of_left hy₁ hy₂)
      · intro x₁ x₂ y hx₁ hx₂; exact Subtype.ext (hM.eq_of_right hx₁ hx₂)
    have hM_res₂_cov : BipartiteGraph.CoversTop M_res₂ W₂ := by
      intro x hx₂
      obtain ⟨y, hy⟩ := hcovM x.val (Or.inr ⟨x, hx₂, rfl⟩)
      have hy_notN₁ : y ∉ topNeighborImage G W₁ := by
        intro hyN₁
        obtain ⟨a₁, ha₁M, ha₁W₁⟩ := hcovN₁ y hyN₁
        exact x.property (hM.eq_of_right hy ha₁M ▸ ha₁W₁)
      exact ⟨⟨y, hy_notN₁⟩, hy⟩
    have hb₂ : (⟨b, hb₁⟩ : ↑(topNeighborImage G W₁)ᶜ) ∈
        topNeighborImage (G.induce W₁ᶜ (topNeighborImage G W₁)ᶜ) W₂ := by
      obtain ⟨a, haU, hadj⟩ := mem_topNeighborImage_iff.mp hb
      rcases haU with ha₁ | ⟨a', ha₂, rfl⟩
      · exact False.elim (hb₁ (mem_topNeighborImage_iff.mpr ⟨a, ha₁, hadj⟩))
      · exact mem_topNeighborImage_iff.mpr ⟨a', ha₂, hadj⟩
    obtain ⟨a', ha'⟩ := ((isTightSet_def _ W₂).mp hT₂).2 M_res₂ hM_res₂_match hM_res₂_cov
      ⟨b, hb₁⟩ hb₂
    exact ⟨a'.val, ha'⟩

/-- The canonical union `T_max(G) = ⋃ {W | IsTightSet G W}` of all tight subsets of `G`. -/
def maxTightSet (G : BipartiteGraph A B) : Set A :=
  ⋃ (W : Set A) (_ : IsTightSet G W), W

@[grind =]
theorem maxTightSet_def (G : BipartiteGraph A B) :
    maxTightSet G = ⋃ (W : Set A) (_ : IsTightSet G W), W := by rfl

theorem subset_maxTightSet_of_isTightSet {G : BipartiteGraph A B} {W : Set A}
    (hT : IsTightSet G W) : W ⊆ maxTightSet G := by
  rw [maxTightSet_def]
  exact subset_iUnion₂_of_subset W hT Subset.rfl

/-- In a hindrance-free bipartite graph `G`, `maxTightSet G` is itself tight. -/
theorem IsHindranceFree.isTightSet_maxTightSet {G : BipartiteGraph A B}
    (hHF : IsHindranceFree G) : IsTightSet G (maxTightSet G) := by
  let ι := {W : Set A // IsTightSet G W}
  have hU := hHF.isTightSet_iUnion (ι := ι) (W := fun p ↦ p.val) (fun p ↦ p.property)
  have hEq : (⋃ p : ι, p.val) = maxTightSet G := by
    rw [maxTightSet_def]
    ext a; simp [ι]
  exact hEq ▸ hU

/-- **Maximum saturated tight-block decomposition**: every hindrance-free bipartite graph `G`
decomposes into its unique maximum tight set `maxTightSet G`, saturated by a balanced wave
matching `M`, and a residual graph that is both tight-free and hindrance-free. -/
theorem IsHindranceFree.exists_maxTightSet_decomposition {G : BipartiteGraph A B}
    (hHF : IsHindranceFree G) :
    ∃ M : Set (A × B),
      IsTightSet G (maxTightSet G) ∧
      IsBalancedWave G (maxTightSet G) M ∧
      IsTightFree (G.induce (maxTightSet G)ᶜ (topNeighborImage G (maxTightSet G))ᶜ) ∧
      IsHindranceFree (G.induce (maxTightSet G)ᶜ (topNeighborImage G (maxTightSet G))ᶜ) := by
  have hTmax := hHF.isTightSet_maxTightSet
  obtain ⟨M, hBW⟩ := hTmax.exists_balancedWave
  have hMW := ((isBalancedWave_def G (maxTightSet G) M).mp hBW).1
  refine ⟨M, hTmax, hBW, ?_, hMW.isHindranceFree_residual_of_isHindranceFree hHF⟩
  intro W₂ hT₂
  have hTu := hTmax.union_residual hT₂
  ext x
  simp only [mem_empty_iff_false, iff_false]
  intro hx
  exact x.property (subset_maxTightSet_of_isTightSet hTu (Or.inr ⟨x, hx, rfl⟩))

private lemma isWave_of_induce_compl_insert {G : BipartiteGraph A B} {S : Set A} {F' : Set B}
    {b₀ : B} (hb₀ : b₀ ∉ F') {W : Set S} {M : Set (S × ↑(insert b₀ F')ᶜ)}
    (hW : IsWave (G.induce S (insert b₀ F')ᶜ) W M) :
    let G₁ := G.induce S F'ᶜ
    let emb : ↑(insert b₀ F')ᶜ → ↑F'ᶜ := fun y ↦ ⟨y.val, fun hy ↦ y.property (Or.inr hy)⟩
    let M₁ : Set (S × ↑F'ᶜ) := Prod.map id emb '' M
    G₁.IsMatching M₁ ∧ (∀ p ∈ M₁, p.fst ∈ W) ∧
      (∀ y : ↑F'ᶜ, y ∈ topNeighborImage G₁ W → y.val ≠ b₀ → ∃ x : S, (x, y) ∈ M₁) ∧
      (⟨b₀, hb₀⟩ : ↑F'ᶜ) ∈ botUncovered M₁ ∧
      W ∩ topUncovered M₁ = W ∩ topUncovered M := by
  intro G₁ emb M₁
  have hemb_inj : Function.Injective emb := fun y₁ y₂ h ↦
    Subtype.ext (congrArg (Subtype.val : ↑F'ᶜ → B) h)
  have hM₁ : G₁.IsMatching M₁ := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨⟨x, y⟩, hm, rfl⟩; exact hW.isMatching.adj hm
    · rintro x y₁ y₂ ⟨⟨x₁, y₁'⟩, hm₁, heq₁⟩ ⟨⟨x₂, y₂'⟩, hm₂, heq₂⟩
      simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at heq₁ heq₂
      rcases heq₁ with ⟨rfl, rfl⟩; rcases heq₂ with ⟨rfl, rfl⟩
      exact congrArg emb (hW.isMatching.eq_of_left hm₁ hm₂)
    · rintro x₁ x₂ y ⟨⟨x₁', y₁⟩, hm₁, heq₁⟩ ⟨⟨x₂', y₂⟩, hm₂, heq₂⟩
      simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at heq₁ heq₂
      rcases heq₁ with ⟨rfl, rfl⟩; rcases heq₂ with ⟨rfl, hyeq⟩
      exact hW.isMatching.eq_of_right hm₁ (hemb_inj hyeq ▸ hm₂)
  refine ⟨hM₁, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩; exact hW.fst_mem hp
  · intro y hy hne
    have hy' : y.val ∈ (insert b₀ F')ᶜ := by
      rintro (rfl | hyF)
      · exact hne rfl
      · exact y.property hyF
    obtain ⟨x, hxW, hadj⟩ := mem_topNeighborImage_iff.mp hy
    obtain ⟨x', hx'⟩ := hW.coversBot_neighborImage ⟨y.val, hy'⟩
      (mem_topNeighborImage_iff.mpr ⟨x, hxW, hadj⟩)
    exact ⟨x', ⟨(x', ⟨y.val, hy'⟩), hx', rfl⟩⟩
  · rw [mem_botUncovered_iff]
    rintro x ⟨⟨x', y'⟩, _, heq⟩
    simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at heq
    exact y'.property (Or.inl (congrArg Subtype.val heq.2))
  · ext x
    simp only [mem_inter_iff, mem_topUncovered_iff]
    constructor
    · rintro ⟨hxW, hunc⟩; exact ⟨hxW, fun y hm ↦ hunc (emb y) ⟨(x, y), hm, rfl⟩⟩
    · rintro ⟨hxW, hunc⟩
      refine ⟨hxW, ?_⟩
      rintro y ⟨⟨x', y'⟩, hm, heq⟩
      simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at heq
      exact hunc y' (heq.1 ▸ hm)

/-- **Quantitative hindrance-defect bound for finite bottom deletions**: in a wave-free bipartite
graph `G`, deleting any finite nonempty bottom subset `F` leaves every wave `(W, M)` of
`G.induce S Fᶜ` with strictly fewer uncovered top vertices than `F.encard`. -/
theorem IsWaveFree.encard_uncovered_lt_of_finite_delete {G : BipartiteGraph A B}
    (hWF : IsWaveFree G) (S : Set A) {F : Set B} (hFfin : F.Finite) (hFne : F.Nonempty)
    {W : Set S} {M : Set (S × ↑Fᶜ)} (hW : IsWave (G.induce S Fᶜ) W M) :
    (W ∩ topUncovered M).encard < F.encard := by
  revert hFne W M
  refine Set.Finite.induction_on F hFfin ?_ ?_
  · intro hFne; exact False.elim (not_nonempty_empty hFne)
  · intro b₀ F' hb₀ hF'fin ih _ W M hW
    by_cases hF'ne : F'.Nonempty
    · let G₁ := G.induce S F'ᶜ
      have hlift := isWave_of_induce_compl_insert (G := G) (S := S) hb₀ hW
      let emb : ↑(insert b₀ F')ᶜ → ↑F'ᶜ := fun y ↦ ⟨y.val, fun hy ↦ y.property (Or.inr hy)⟩
      let M₁ : Set (S × ↑F'ᶜ) := Prod.map id emb '' M
      have hM₁ : G₁.IsMatching M₁ := hlift.1
      have hM₁_fst : ∀ p ∈ M₁, p.fst ∈ W := hlift.2.1
      have hM₁_cov : ∀ y : ↑F'ᶜ, y ∈ topNeighborImage G₁ W → y.val ≠ b₀ →
          ∃ x : S, (x, y) ∈ M₁ := hlift.2.2.1
      have hb₀_unc : (⟨b₀, hb₀⟩ : ↑F'ᶜ) ∈ botUncovered M₁ := hlift.2.2.2.1
      have hU_eq : W ∩ topUncovered M₁ = W ∩ topUncovered M := hlift.2.2.2.2
      rw [← hU_eq]
      let U : Set S := W ∩ topUncovered M₁
      by_cases hUne : U.Nonempty
      · have hRA_sub : ∀ x : S, AltReachTop G₁ M₁ U x → x ∈ W := by
          intro x hx
          induction hx with
          | base hxU => exact hxU.1
          | step _ _ _ hm _ => exact hM₁_fst _ hm
        by_cases hb₀_reach : (⟨b₀, hb₀⟩ : ↑F'ᶜ) ∈ AltReachBot G₁ M₁ U
        · obtain ⟨k, a, b, hP, ha₀U, hbk, haReach⟩ :=
            exists_isAltPath_of_mem_altReachBot hM₁ hb₀_reach
          have hAug : IsAugPath G₁ M₁ k a b :=
            (isAugPath_def G₁ M₁ k a b).mpr ⟨hP, ha₀U.2, hbk ▸ hb₀_unc⟩
          let M₂ := augmentAlongPath M₁ k a b
          have hW₂ : IsWave G₁ W M₂ := by
            rw [isWave_def]
            refine ⟨hAug.isMatching_augmentAlongPath hM₁, ?_, ?_⟩
            · intro p hp
              dsimp only [M₂] at hp
              rw [augmentAlongPath_eq_diff_union hP] at hp
              rcases hp with ⟨hp₁, _⟩ | ⟨i, rfl⟩
              · exact hM₁_fst p hp₁
              · exact hRA_sub (a i) (haReach i)
            · intro y hy
              rw [← mem_botCovered_iff]
              dsimp only [M₂]
              rw [hAug.botCovered_augmentAlongPath, hbk]
              by_cases hyb : y.val = b₀
              · exact Or.inl (Subtype.ext hyb)
              · exact Or.inr (mem_botCovered_iff.mpr (hM₁_cov y hy hyb))
          have hIH := ih hF'ne hW₂
          have hU_diff : W ∩ topUncovered M₂ = U \ {a 0} := by
            ext x
            simp only [U, mem_inter_iff, mem_sdiff, mem_singleton_iff, mem_topUncovered_iff]
            have hcov₂ := hAug.topCovered_augmentAlongPath
            have hiff : (∀ y, (x, y) ∉ M₂) ↔ x ∉ insert (a 0) (topCovered M₁) := by
              rw [← hcov₂, mem_topCovered_iff]; push Not; rfl
            have hiff₁ : (∀ y, (x, y) ∉ M₁) ↔ x ∉ topCovered M₁ := by
              rw [mem_topCovered_iff]; push Not; rfl
            rw [hiff, hiff₁, mem_insert_iff, not_or]
            tauto
          rw [hU_diff] at hIH
          have hU_ins : insert (a 0) (U \ {a 0}) = U := by
            rw [insert_sdiff_singleton, insert_eq_of_mem ha₀U]
          change U.encard < (insert b₀ F').encard
          have hnot_mem : a 0 ∉ U \ {a 0} := fun h ↦ h.2 rfl
          rw [← hU_ins, encard_insert_of_notMem hnot_mem, encard_insert_of_notMem hb₀]
          exact WithTop.add_lt_add_right ENat.one_ne_top hIH
        · let R_A : Set S := {x : S | AltReachTop G₁ M₁ U x}
          let M_R : Set (S × ↑F'ᶜ) := {p ∈ M₁ | p.fst ∈ R_A}
          have hWR : IsWave G₁ R_A M_R := by
            rw [isWave_def]
            refine ⟨hM₁.mono (sep_subset M₁ _), fun _ hp ↦ hp.2, ?_⟩
            intro y hy
            obtain ⟨x, hxR, hadj⟩ := mem_topNeighborImage_iff.mp hy
            have hyRB : y ∈ AltReachBot G₁ M₁ U := by
              by_cases hxy : (x, y) ∈ M₁
              · exact mem_altReachBot_of_altReachTop_of_mem hM₁
                  (fun (x' : S) (h : x' ∈ U) ↦ h.2) hxR hxy
              · exact (mem_altReachBot_iff).mpr ⟨x, hxR, hadj, hxy⟩
            have hyne : y.val ≠ b₀ := fun heq ↦
              hb₀_reach ((show y = ⟨b₀, hb₀⟩ from Subtype.ext heq) ▸ hyRB)
            obtain ⟨x', hx'⟩ := hM₁_cov y
              (mem_topNeighborImage_iff.mpr ⟨x, hRA_sub x hxR, hadj⟩) hyne
            exact ⟨x', hx', altReachTop_of_mem_altReachBot_of_mem hyRB hx'⟩
          have hU_sub : U ⊆ R_A ∩ topUncovered M_R := fun x hxU ↦
            ⟨AltReachTop.base hxU, mem_topUncovered_iff.mpr fun y hy ↦
              (mem_topUncovered_iff.mp hxU.2) y hy.1⟩
          have hIH := ih hF'ne hWR
          have hltF : F'.encard < (insert b₀ F').encard := by
            rw [encard_insert_of_notMem hb₀]
            have hne_top : F'.encard ≠ ⊤ := encard_ne_top_iff.mpr hF'fin
            calc F'.encard = F'.encard + 0 := (add_zero _).symm
              _ < F'.encard + 1 :=
                  WithTop.add_lt_add_left hne_top (WithTop.coe_lt_coe.mpr Nat.zero_lt_one)
          exact ((encard_le_encard hU_sub).trans_lt hIH).trans hltF
      · change U.encard < (insert b₀ F').encard
        rw [not_nonempty_iff_eq_empty.mp hUne, encard_empty]
        exact encard_pos.mpr (insert_nonempty b₀ F')
    · rw [not_nonempty_iff_eq_empty] at hF'ne
      subst hF'ne
      generalize hF₀ : insert b₀ (∅ : Set B) = F₀ at M hW ⊢
      have hFeq : F₀ = {b₀} := hF₀ ▸ insert_empty_eq b₀
      subst hFeq
      have hHF : IsHindranceFree (G.induce S {b₀}ᶜ) :=
        hWF.isHindranceFree_induce_compl_singleton S b₀
      have hU_empty : W ∩ topUncovered M = ∅ := by
        by_contra hne
        exact (isHindranceFree_def _).mp hHF W M
          ((isHindrance_def _ W M).mpr ⟨hW, nonempty_iff_ne_empty.mpr hne⟩)
      rw [hU_empty, encard_empty, encard_singleton]
      exact zero_lt_one

end TightBlocksAndDefect

/-! ### 4. Private Non-Vacuity and Sharpness Witnesses -/

section PrivateWitnesses

/-- Non-vacuity of `WavePair`, `maxWaveTop`, and hindrance absorption on
`natShiftBipartiteGraph`. -/
private example :
    ∃ w : WavePair BipartiteGraph.natShiftBipartiteGraph,
      Maximal (fun _ : WavePair BipartiteGraph.natShiftBipartiteGraph ↦ True) w ∧
      w.IsHindrance ∧ w.topSet = Set.univ := by
  have hW : IsWave BipartiteGraph.natShiftBipartiteGraph Set.univ
      BipartiteGraph.natShiftBackwardMatching :=
    (isWave_def _ _ _).mpr ⟨BipartiteGraph.isMatching_natShiftBackwardMatching, fun _ _ ↦ trivial,
      fun n _ ↦ ⟨n + 1, n, rfl⟩⟩
  have h0unc : (0 : ℕ) ∈ topUncovered BipartiteGraph.natShiftBackwardMatching := by
    rw [mem_topUncovered_iff]
    rintro b ⟨m, hm⟩
    simp only [Prod.mk.injEq] at hm
    omega
  have hH : IsHindered BipartiteGraph.natShiftBipartiteGraph :=
    ⟨Set.univ, BipartiteGraph.natShiftBackwardMatching,
      (isHindrance_def _ _ _).mpr ⟨hW, ⟨0, trivial, h0unc⟩⟩⟩
  obtain ⟨w, hmax, hwH⟩ :=
    (isHindered_iff_exists_maximal_wavePair_isHindrance _).mp hH
  refine ⟨w, hmax, hwH, Subset.antisymm (subset_univ _) ?_⟩
  rw [w.topSet_eq_maxWaveTop_of_isMaximal hmax]
  exact subset_maxWaveTop_of_isWave hW

/-- Sharpness of the finite bottom-deletion defect bound: deleting `F = Set.univ` from `K_{1, 2}`
(which is wave-free) leaves `1 < 2` uncovered vertex. -/
private example :
    let G : BipartiteGraph PUnit (Fin 2) := BipartiteGraph.completeGraph PUnit (Fin 2)
    IsWaveFree G ∧
      ∃ (W : Set ↑(Set.univ : Set PUnit))
        (M : Set (↑(Set.univ : Set PUnit) × ↑(Set.univ : Set (Fin 2))ᶜ)),
        IsWave (G.induce Set.univ (Set.univ : Set (Fin 2))ᶜ) W M ∧
        (W ∩ topUncovered M).encard = 1 ∧ (Set.univ : Set (Fin 2)).encard = 2 := by
  intro G
  have hWF : IsWaveFree G := by
    rw [isWaveFree_def]
    intro W M hW
    ext ⟨⟩
    simp only [mem_empty_iff_false, iff_false]
    intro hmem
    obtain ⟨⟨⟩, h0⟩ := hW.coversBot_neighborImage (0 : Fin 2)
      (mem_topNeighborImage_iff.mpr ⟨PUnit.unit, hmem, trivial⟩)
    obtain ⟨⟨⟩, h1⟩ := hW.coversBot_neighborImage (1 : Fin 2)
      (mem_topNeighborImage_iff.mpr ⟨PUnit.unit, hmem, trivial⟩)
    have h01 : (0 : Fin 2) = 1 := hW.isMatching.eq_of_left h0 h1
    exact absurd h01 (by decide)
  refine ⟨hWF, Set.univ, ∅, ?_, ?_, ?_⟩
  · rw [isWave_def]
    refine ⟨(G.induce _ _).isMatching_empty, fun _ h ↦ False.elim h, ?_⟩
    intro y _
    exact False.elim (y.property trivial)
  · have hEq : (Set.univ : Set ↑(Set.univ : Set PUnit)) ∩
        topUncovered (∅ : Set (↑(Set.univ : Set PUnit) × ↑(Set.univ : Set (Fin 2))ᶜ)) =
        Set.univ := by
      ext x
      simp [mem_topUncovered_iff]
    rw [hEq, encard_univ]
    simp
  · simp

end PrivateWitnesses

end PaperLib.InfiniteMatching
