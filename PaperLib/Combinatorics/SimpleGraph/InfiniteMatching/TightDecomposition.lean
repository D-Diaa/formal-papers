/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.InfiniteMatching.AlternatingPath

import Mathlib.Order.Zorn
import Mathlib.Basic.Countable.Defs

/-!
# Waves, Tight Sets, Structural Decomposition, and Countable Infinite König Duality

This module develops Aharoni's structural theory of matchable sets, waves, hindrances, balanced
waves, tight (critical) sets, and rayless impediments in arbitrary (possibly infinite) bipartite
graphs, proves the Zorn-lemma decomposition into a maximal wave and a wave-free residual,
establishes the one-step balanced-wave peeling lemma, and proves both countable-side matchability
and the countable-case infinite König duality theorem unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.InfiniteMatching.topNeighborImage`, `PaperLib.InfiniteMatching.botNeighborImage`:
  neighborhood images of vertex subsets in `BipartiteGraph A B`.
- `PaperLib.InfiniteMatching.IsMatchableTop`, `PaperLib.InfiniteMatching.IsMatchable`,
  `PaperLib.InfiniteMatching.IsMatchableBot`: matchability of subsets and full parts.
- `PaperLib.InfiniteMatching.IsWave`, `PaperLib.InfiniteMatching.IsWaveFree`,
  `PaperLib.InfiniteMatching.IsHindrance`, `PaperLib.InfiniteMatching.IsHindranceFree`,
  `PaperLib.InfiniteMatching.IsBalancedWave`, `PaperLib.InfiniteMatching.IsTightSet`,
  `PaperLib.InfiniteMatching.IsImpediment`: waves, hindrances, balanced waves, tight (critical)
  sets, and rayless impediments.

## Main results

- `PaperLib.InfiniteMatching.IsTightSet.exists_balancedWave`,
  `PaperLib.InfiniteMatching.IsBalancedWave.isTightSet_iff_not_exists_botAltRay`,
  `PaperLib.InfiniteMatching.isTightSet_iff_exists_balancedWave_not_exists_botAltRay`,
  `PaperLib.InfiniteMatching.IsImpediment.not_isMatchableTop`,
  `PaperLib.InfiniteMatching.IsImpediment.not_isMatchable`: ray characterization of tight sets and
  impediment obstruction to matchability.
- `PaperLib.InfiniteMatching.IsWave.iUnion_of_chain`,
  `PaperLib.InfiniteMatching.IsWave.union_residual`,
  `PaperLib.InfiniteMatching.exists_maximal_wave_decomposition`,
  `PaperLib.InfiniteMatching.isOrthogonalPair_of_wave_of_residual_matchable`: Zorn-lemma maximal
  wave decomposition into a wave and a wave-free residual, and orthogonal gluing across waves.
- `PaperLib.InfiniteMatching.IsWaveFree.isHindranceFree_induce_compl_singleton`,
  `PaperLib.InfiniteMatching.IsWaveFree.exists_balancedWave_step`: deleting a bottom vertex from a
  wave-free graph leaves a hindrance-free graph, enabling one-step balanced-wave peeling.
- `PaperLib.InfiniteMatching.IsWaveFree.isMatchable_of_countable`,
  `PaperLib.InfiniteMatching.IsHindranceFree.isMatchable_of_countable`,
  `PaperLib.InfiniteMatching.exists_wave_matchable_decomposition_of_countable`: countable-side
  matchability and structural wave–matchable decomposition.
- `PaperLib.InfiniteMatching.exists_isOrthogonalPair_of_countable_left`,
  `PaperLib.InfiniteMatching.exists_isOrthogonalPair_of_countable_right`,
  `PaperLib.InfiniteMatching.exists_isOrthogonalPairSimple_of_countable_colorClass`,
  `PaperLib.InfiniteMatching.exists_isOrthogonalPairSimple_of_countable`,
  `PaperLib.InfiniteMatching.exists_isMatching_vertexCoverNum_eq_of_countable`: countable-case
  infinite König duality on `BipartiteGraph` and `SimpleGraph`.

## References

- R. Aharoni, *König's duality theorem for infinite bipartite graphs*, J. London Math. Soc. (2)
  29 (1984), no. 1, 1–12, doi:10.1112/jlms/s2-29.1.1.
- R. Aharoni, *Infinite matching theory*, Discrete Math. 95 (1991), 5–22,
  doi:10.1016/0012-365x(91)90327-x.
- R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer, 2017,
  Section 8.4, doi:10.1007/978-3-662-53622-3.
- L. Lovász and M. D. Plummer, *Matching Theory*, AMS Chelsea Publishing, 2009,
  doi:10.1090/chel/367.
-/

public section

open Set

namespace PaperLib.InfiniteMatching

universe u v

/-! ### 1. Neighborhood Images, Matchability, Waves, Hindrances, Tight Sets, and Impediments -/

section Definitions

variable {A : Type u} {B : Type v}

/-- The bottom neighborhood image `N_G(W) = ⋃ a ∈ W, G.topNeighborSet a` of `W : Set A`. -/
def topNeighborImage (G : BipartiteGraph A B) (W : Set A) : Set B :=
  ⋃ a ∈ W, G.topNeighborSet a

/-- The top neighborhood image `N_G⁻¹(Y) = ⋃ b ∈ Y, G.botNeighborSet b` of `Y : Set B`. -/
def botNeighborImage (G : BipartiteGraph A B) (Y : Set B) : Set A :=
  ⋃ b ∈ Y, G.botNeighborSet b

@[grind =]
theorem mem_topNeighborImage_iff {G : BipartiteGraph A B} {W : Set A} {b : B} :
    b ∈ topNeighborImage G W ↔ ∃ a ∈ W, G.Adj a b := by
  simp [topNeighborImage]

@[grind =]
theorem mem_botNeighborImage_iff {G : BipartiteGraph A B} {Y : Set B} {a : A} :
    a ∈ botNeighborImage G Y ↔ ∃ b ∈ Y, G.Adj a b := by
  simp [botNeighborImage]

@[simp]
theorem topNeighborImage_empty (G : BipartiteGraph A B) :
    topNeighborImage G ∅ = ∅ := by
  ext b; simp [mem_topNeighborImage_iff]

@[simp]
theorem topNeighborImage_union (G : BipartiteGraph A B) (W₁ W₂ : Set A) :
    topNeighborImage G (W₁ ∪ W₂) = topNeighborImage G W₁ ∪ topNeighborImage G W₂ := by
  ext b; simp [mem_topNeighborImage_iff, or_and_right, exists_or]

theorem topNeighborImage_mono {G : BipartiteGraph A B} {W₁ W₂ : Set A} (h : W₁ ⊆ W₂) :
    topNeighborImage G W₁ ⊆ topNeighborImage G W₂ := fun _ hb ↦ by
  rcases mem_topNeighborImage_iff.mp hb with ⟨a, ha, hab⟩
  exact mem_topNeighborImage_iff.mpr ⟨a, h ha, hab⟩

@[simp]
theorem topNeighborImage_swap (G : BipartiteGraph A B) (Y : Set B) :
    topNeighborImage G.swap Y = botNeighborImage G Y := by
  ext a; simp [mem_topNeighborImage_iff, mem_botNeighborImage_iff]

/-- A top subset `X : Set A` is *matchable* in `G` if `G` admits a matching covering `X`. -/
def IsMatchableTop (G : BipartiteGraph A B) (X : Set A) : Prop :=
  ∃ M : Set (A × B), G.IsMatching M ∧ BipartiteGraph.CoversTop M X

@[grind =]
theorem isMatchableTop_def (G : BipartiteGraph A B) (X : Set A) :
    IsMatchableTop G X ↔
      ∃ M : Set (A × B), G.IsMatching M ∧ BipartiteGraph.CoversTop M X := by rfl

/-- A bipartite graph `G : BipartiteGraph A B` is *matchable* if its entire top part is
matchable. -/
def IsMatchable (G : BipartiteGraph A B) : Prop :=
  IsMatchableTop G Set.univ

@[grind =]
theorem isMatchable_def (G : BipartiteGraph A B) :
    IsMatchable G ↔
      ∃ M : Set (A × B), G.IsMatching M ∧ BipartiteGraph.CoversTop M Set.univ := by rfl

/-- A bottom subset `Y : Set B` is *matchable* in `G` if `G` admits a matching covering `Y`. -/
def IsMatchableBot (G : BipartiteGraph A B) (Y : Set B) : Prop :=
  ∃ M : Set (A × B), G.IsMatching M ∧ BipartiteGraph.CoversBot M Y

@[grind =]
theorem isMatchableBot_def (G : BipartiteGraph A B) (Y : Set B) :
    IsMatchableBot G Y ↔ ∃ M : Set (A × B), G.IsMatching M ∧ BipartiteGraph.CoversBot M Y := Iff.rfl

/-- A pair `(W, M)` is a *wave* in `G : BipartiteGraph A B` if `M` is a matching in `G` whose edges
all have top endpoint in `W` and which covers every vertex of `topNeighborImage G W`. -/
def IsWave (G : BipartiteGraph A B) (W : Set A) (M : Set (A × B)) : Prop :=
  G.IsMatching M ∧ (∀ p ∈ M, p.fst ∈ W) ∧ BipartiteGraph.CoversBot M (topNeighborImage G W)

@[grind =]
theorem isWave_def (G : BipartiteGraph A B) (W : Set A) (M : Set (A × B)) :
    IsWave G W M ↔
      G.IsMatching M ∧ (∀ p ∈ M, p.fst ∈ W) ∧ BipartiteGraph.CoversBot M (topNeighborImage G W) :=
  Iff.rfl

theorem IsWave.isMatching {G : BipartiteGraph A B} {W : Set A} {M : Set (A × B)}
    (h : IsWave G W M) : G.IsMatching M := h.1

theorem IsWave.fst_mem {G : BipartiteGraph A B} {W : Set A} {M : Set (A × B)}
    (h : IsWave G W M) {p : A × B} (hp : p ∈ M) : p.fst ∈ W := h.2.1 p hp

theorem IsWave.snd_mem_neighborImage {G : BipartiteGraph A B} {W : Set A} {M : Set (A × B)}
    (h : IsWave G W M) {p : A × B} (hp : p ∈ M) : p.snd ∈ topNeighborImage G W :=
  mem_topNeighborImage_iff.mpr ⟨p.fst, h.2.1 p hp, h.1.adj hp⟩

theorem IsWave.coversBot_neighborImage {G : BipartiteGraph A B} {W : Set A} {M : Set (A × B)}
    (h : IsWave G W M) : BipartiteGraph.CoversBot M (topNeighborImage G W) := h.2.2

@[simp]
theorem isWave_empty (G : BipartiteGraph A B) : IsWave G ∅ ∅ :=
  ⟨G.isMatching_empty, fun _ h ↦ False.elim h, by simp⟩

/-- A bipartite graph `G` is *wave-free* if its only wave has empty top set `W = ∅`. -/
def IsWaveFree (G : BipartiteGraph A B) : Prop :=
  ∀ (W : Set A) (M : Set (A × B)), IsWave G W M → W = ∅

@[grind =]
theorem isWaveFree_def (G : BipartiteGraph A B) :
    IsWaveFree G ↔ ∀ (W : Set A) (M : Set (A × B)), IsWave G W M → W = ∅ := Iff.rfl

/-- A *hindrance* in `G` is a wave `(W, M)` leaving at least one vertex of `W` uncovered by `M`. -/
def IsHindrance (G : BipartiteGraph A B) (W : Set A) (M : Set (A × B)) : Prop :=
  IsWave G W M ∧ (W ∩ topUncovered M).Nonempty

@[grind =]
theorem isHindrance_def (G : BipartiteGraph A B) (W : Set A) (M : Set (A × B)) :
    IsHindrance G W M ↔ IsWave G W M ∧ (W ∩ topUncovered M).Nonempty := Iff.rfl

/-- A bipartite graph `G` is *hindrance-free* if it admits no hindrance. -/
def IsHindranceFree (G : BipartiteGraph A B) : Prop :=
  ∀ (W : Set A) (M : Set (A × B)), ¬ IsHindrance G W M

@[grind =]
theorem isHindranceFree_def (G : BipartiteGraph A B) :
    IsHindranceFree G ↔ ∀ (W : Set A) (M : Set (A × B)), ¬ IsHindrance G W M := Iff.rfl

/-- A *balanced wave* in `G` is a wave `(W, M)` that also covers all of `W` (so `M` is a perfect
matching between `W` and `topNeighborImage G W`). -/
def IsBalancedWave (G : BipartiteGraph A B) (W : Set A) (M : Set (A × B)) : Prop :=
  IsWave G W M ∧ BipartiteGraph.CoversTop M W

@[grind =]
theorem isBalancedWave_def (G : BipartiteGraph A B) (W : Set A) (M : Set (A × B)) :
    IsBalancedWave G W M ↔ IsWave G W M ∧ BipartiteGraph.CoversTop M W := Iff.rfl

/-- A subset `W : Set A` is *tight* (or *critical*) in `G` if `W` is matchable in `G` and every
matching in `G` covering `W` also covers `topNeighborImage G W`. -/
def IsTightSet (G : BipartiteGraph A B) (W : Set A) : Prop :=
  IsMatchableTop G W ∧
    ∀ M : Set (A × B), G.IsMatching M → BipartiteGraph.CoversTop M W →
      BipartiteGraph.CoversBot M (topNeighborImage G W)

@[grind =]
theorem isTightSet_def (G : BipartiteGraph A B) (W : Set A) :
    IsTightSet G W ↔
      IsMatchableTop G W ∧
        ∀ M : Set (A × B), G.IsMatching M → BipartiteGraph.CoversTop M W →
          BipartiteGraph.CoversBot M (topNeighborImage G W) := Iff.rfl

/-- An *impediment* (rayless hindrance) is a wave `(W, M)` with an uncovered vertex `a₀ ∈ W`
initiating no `M`-augmenting ray inside `W`. -/
def IsImpediment (G : BipartiteGraph A B) (W : Set A) (M : Set (A × B)) : Prop :=
  IsWave G W M ∧
    ∃ a₀ ∈ W ∩ topUncovered M,
      ¬ ∃ (a : ℕ → A) (b : ℕ → B), a 0 = a₀ ∧ (∀ n : ℕ, a n ∈ W) ∧ IsAugRay G M a b

@[grind =]
theorem isImpediment_def (G : BipartiteGraph A B) (W : Set A) (M : Set (A × B)) :
    IsImpediment G W M ↔
      IsWave G W M ∧
        ∃ a₀ ∈ W ∩ topUncovered M,
          ¬ ∃ (a : ℕ → A) (b : ℕ → B), a 0 = a₀ ∧ (∀ n : ℕ, a n ∈ W) ∧ IsAugRay G M a b := Iff.rfl

/-- Every wave-free graph is hindrance-free. -/
theorem IsWaveFree.isHindranceFree {G : BipartiteGraph A B} (hWF : IsWaveFree G) :
    IsHindranceFree G := by
  intro W M ⟨hW, ⟨a, ha, _⟩⟩
  have hEmp := hWF W M hW
  rw [hEmp] at ha
  exact ha

/-- Every vertex in a wave-free graph has at least one neighbor. -/
theorem IsWaveFree.topNeighborSet_nonempty {G : BipartiteGraph A B} (hWF : IsWaveFree G) (a : A) :
    (G.topNeighborSet a).Nonempty := by
  by_contra hEmp
  rw [Set.not_nonempty_iff_eq_empty] at hEmp
  have hW : IsWave G {a} ∅ := by
    refine ⟨G.isMatching_empty, fun _ h ↦ False.elim h, ?_⟩
    intro b hb
    rcases mem_topNeighborImage_iff.mp hb with ⟨x, hx, hxb⟩
    rw [Set.mem_singleton_iff] at hx
    rw [hx] at hxb
    have hmem : b ∈ G.topNeighborSet a := hxb
    rw [hEmp] at hmem
    exact False.elim hmem
  have hEq := hWF {a} ∅ hW
  exact Set.singleton_ne_empty a hEq

/-- In a hindrance-free graph, every wave is balanced. -/
theorem IsHindranceFree.isBalancedWave_of_isWave {G : BipartiteGraph A B} (hHF : IsHindranceFree G)
    {W : Set A} {M : Set (A × B)} (hW : IsWave G W M) : IsBalancedWave G W M := by
  refine ⟨hW, fun a ha ↦ ?_⟩
  by_contra hnot
  exact hHF W M ⟨hW, ⟨a, ha, mem_topUncovered_iff.mpr fun b hb ↦ hnot ⟨b, hb⟩⟩⟩

/-- Part-preserving isomorphisms preserve wave-freeness. -/
theorem IsWaveFree.of_iso {A₁ A₂ : Type*} {B₁ B₂ : Type*}
    {G₁ : BipartiteGraph A₁ B₁} {G₂ : BipartiteGraph A₂ B₂}
    (e : G₁.Iso G₂) (hWF : IsWaveFree G₁) : IsWaveFree G₂ := by
  intro W₂ M₂ hW₂
  let W₁ : Set A₁ := e.topEquiv ⁻¹' W₂
  let M₁ : Set (A₁ × B₁) := {p | (e.topEquiv p.fst, e.botEquiv p.snd) ∈ M₂}
  have hW₁ : IsWave G₁ W₁ M₁ := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨a, b⟩ hm
      exact (BipartiteGraph.mem_edgeSet_iff G₁ a b).mpr
        ((e.map_rel_iff' (a := a) (b := b)).mp (hW₂.isMatching.adj hm))
    · intro a b₁ b₂ h₁ h₂
      exact e.botEquiv.injective (hW₂.isMatching.eq_of_left h₁ h₂)
    · intro a₁ a₂ b h₁ h₂
      exact e.topEquiv.injective (hW₂.isMatching.eq_of_right h₁ h₂)
    · intro p hp
      exact hW₂.fst_mem hp
    · intro b hb
      rcases mem_topNeighborImage_iff.mp hb with ⟨a, ha, hab⟩
      have hb₂ : e.botEquiv b ∈ topNeighborImage G₂ W₂ :=
        mem_topNeighborImage_iff.mpr ⟨e.topEquiv a, ha, (e.map_rel_iff' (a := a) (b := b)).mpr hab⟩
      obtain ⟨a₂, ha₂⟩ := hW₂.coversBot_neighborImage (e.botEquiv b) hb₂
      refine ⟨e.topEquiv.symm a₂, ?_⟩
      change (e.topEquiv (e.topEquiv.symm a₂), e.botEquiv b) ∈ M₂
      simpa using ha₂
  have hEmp := hWF W₁ M₁ hW₁
  ext a₂
  simp only [Set.mem_empty_iff_false, iff_false]
  intro ha₂
  have hmem : e.topEquiv.symm a₂ ∈ W₁ := by simp [W₁, ha₂]
  rw [hEmp] at hmem
  exact hmem

end Definitions

/-! ### 2. Ray Characterization of Tight Sets and Impediment Obstruction -/

section TightAndImpediments

variable {A : Type u} {B : Type v}

/-- Every tight set admits a balanced wave. -/
theorem IsTightSet.exists_balancedWave {G : BipartiteGraph A B} {W : Set A} (hT : IsTightSet G W) :
    ∃ M : Set (A × B), IsBalancedWave G W M := by
  obtain ⟨M₀, hM₀, hcov⟩ := hT.1
  let M : Set (A × B) := {p ∈ M₀ | p.fst ∈ W}
  have hM : G.IsMatching M := hM₀.mono fun _ hp ↦ hp.1
  have hcovM : BipartiteGraph.CoversTop M W := fun a ha ↦
    let ⟨b, hb⟩ := hcov a ha
    ⟨b, hb, ha⟩
  refine ⟨M, ⟨hM, fun _ hp ↦ hp.2, hT.2 M hM hcovM⟩, hcovM⟩

/-- In a wave-free graph, the only tight set is `∅`. -/
theorem IsWaveFree.eq_empty_of_isTightSet {G : BipartiteGraph A B} (hWF : IsWaveFree G)
    {W : Set A} (hT : IsTightSet G W) : W = ∅ := by
  obtain ⟨M, hBW⟩ := hT.exists_balancedWave
  exact hWF W M hBW.1

/-- **Ray characterization of tight sets**: given a balanced wave `(W, M)`, the set `W` is tight
if and only if `G` admits no bottom-started `M`-alternating ray inside `W`. -/
theorem IsBalancedWave.isTightSet_iff_not_exists_botAltRay {G : BipartiteGraph A B} {W : Set A}
    {M : Set (A × B)} (hBW : IsBalancedWave G W M) :
    IsTightSet G W ↔
      ¬ ∃ (b : ℕ → B) (a : ℕ → A), (∀ n : ℕ, a n ∈ W) ∧ IsBotAltRay G M b a := by
  constructor
  · rintro hT ⟨b, a, haW, hR⟩
    let M' := flipAlongBotAltRay M b a
    have hM' : G.IsMatching M' := hR.isMatching_flip hBW.1.isMatching
    have hcovA : BipartiteGraph.CoversTop M' W := by
      rw [coversTop_iff_subset_topCovered, hR.topCovered_flip, ← coversTop_iff_subset_topCovered]
      exact hBW.2
    have hR0 : (a 0, b 0) ∈ M := ((isBotAltRay_def G M b a).mp hR).2.2.1 0
    have hb0_mem : b 0 ∈ topNeighborImage G W :=
      mem_topNeighborImage_iff.mpr ⟨a 0, haW 0, hBW.1.isMatching.adj hR0⟩
    have hb0_cov : b 0 ∈ botCovered M' :=
      mem_botCovered_iff.mpr (hT.2 M' hM' hcovA (b 0) hb0_mem)
    rw [hR.botCovered_flip hBW.1.isMatching] at hb0_cov
    exact hb0_cov.2 rfl
  · intro hno
    refine ⟨⟨M, hBW.1.isMatching, hBW.2⟩, fun M' hM' hcov' b₀ hb₀ ↦ ?_⟩
    by_contra hnotcov
    classical
    let mateM : {y : B // y ∈ topNeighborImage G W} → {x : A // x ∈ W} := fun y ↦
      let h := hBW.1.coversBot_neighborImage y.val y.property
      ⟨h.choose, hBW.1.fst_mem h.choose_spec⟩
    have hmateM : ∀ y : {y : B // y ∈ topNeighborImage G W}, ((mateM y).val, y.val) ∈ M :=
      fun y ↦ (hBW.1.coversBot_neighborImage y.val y.property).choose_spec
    let mateM' : {x : A // x ∈ W} → {y : B // y ∈ topNeighborImage G W} := fun x ↦
      let h := hcov' x.val x.property
      ⟨h.choose, mem_topNeighborImage_iff.mpr ⟨x.val, x.property, hM'.adj h.choose_spec⟩⟩
    have hmateM' : ∀ x : {x : A // x ∈ W}, (x.val, (mateM' x).val) ∈ M' :=
      fun x ↦ (hcov' x.val x.property).choose_spec
    let step : {y : B // y ∈ topNeighborImage G W} → {y : B // y ∈ topNeighborImage G W} :=
      fun y ↦ mateM' (mateM y)
    let bseq : ℕ → {y : B // y ∈ topNeighborImage G W} := fun n ↦ step^[n] ⟨b₀, hb₀⟩
    let aseq : ℕ → {x : A // x ∈ W} := fun n ↦ mateM (bseq n)
    have hM_edge : ∀ n : ℕ, ((aseq n).val, (bseq n).val) ∈ M := fun n ↦ hmateM (bseq n)
    have hM'_edge : ∀ n : ℕ, ((aseq n).val, (bseq (n + 1)).val) ∈ M' := by
      intro n
      have hsucc : bseq (n + 1) = mateM' (aseq n) := Function.iterate_succ_apply' step n ⟨b₀, hb₀⟩
      rw [hsucc]
      exact hmateM' (aseq n)
    have hb_ne : ∀ m k : ℕ, k < m → (bseq k).val ≠ (bseq m).val := by
      intro m
      induction m with
      | zero => intro k hk; omega
      | succ m ih =>
        intro k hk hEq
        cases k with
        | zero =>
          have hb0_eq : (bseq 0).val = b₀ := rfl
          rw [hb0_eq] at hEq
          exact hnotcov ⟨(aseq m).val, hEq ▸ hM'_edge m⟩
        | succ k' =>
          have ha_eq : (aseq k').val = (aseq m).val :=
            hM'.eq_of_right (hM'_edge k') (hEq ▸ hM'_edge m)
          have hb_eq : (bseq k').val = (bseq m).val :=
            hBW.1.isMatching.eq_of_left (hM_edge k') (ha_eq ▸ hM_edge m)
          exact ih k' (by omega) hb_eq
    have hb_inj : Function.Injective (fun n ↦ (bseq n).val) := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hb_ne j i hlt hij
      · exact hb_ne i j hgt hij.symm
    have ha_inj : Function.Injective (fun n ↦ (aseq n).val) := by
      intro i j hij
      dsimp only at hij
      have hb_eq : (bseq i).val = (bseq j).val :=
        hBW.1.isMatching.eq_of_left (hM_edge i) (hij ▸ hM_edge j)
      exact hb_inj hb_eq
    refine hno ⟨fun n ↦ (bseq n).val, fun n ↦ (aseq n).val, fun n ↦ (aseq n).property,
      (isBotAltRay_def G M _ _).mpr ⟨hb_inj, ha_inj, hM_edge,
        fun n ↦ ⟨hM'.adj (hM'_edge n), fun hmem ↦ ?_⟩⟩⟩
    have hEq := hBW.1.isMatching.eq_of_left (hM_edge n) hmem
    have h0 := hb_inj hEq
    omega

/-- Global ray characterization of tight sets in an arbitrary bipartite graph. -/
theorem isTightSet_iff_exists_balancedWave_not_exists_botAltRay {G : BipartiteGraph A B}
    {W : Set A} :
    IsTightSet G W ↔
      ∃ M : Set (A × B), IsBalancedWave G W M ∧
        ¬ ∃ (b : ℕ → B) (a : ℕ → A), (∀ n : ℕ, a n ∈ W) ∧ IsBotAltRay G M b a := by
  constructor
  · intro hT
    obtain ⟨M, hBW⟩ := hT.exists_balancedWave
    exact ⟨M, hBW, hBW.isTightSet_iff_not_exists_botAltRay.mp hT⟩
  · rintro ⟨M, hBW, hno⟩
    exact hBW.isTightSet_iff_not_exists_botAltRay.mpr hno

/-- **Impediment obstruction theorem**: if `(W, M)` is an impediment (rayless hindrance), then `W`
cannot be matched in `G`. -/
theorem IsImpediment.not_isMatchableTop {G : BipartiteGraph A B} {W : Set A} {M : Set (A × B)}
    (hImp : IsImpediment G W M) : ¬ IsMatchableTop G W := by
  rintro ⟨M', hM', hcov'⟩
  rcases hImp with ⟨hW, a₀, ⟨ha₀W, ha₀unc⟩, hno⟩
  classical
  let mateM' : {x : A // x ∈ W} → {y : B // y ∈ topNeighborImage G W} := fun x ↦
    let h := hcov' x.val x.property
    ⟨h.choose, mem_topNeighborImage_iff.mpr ⟨x.val, x.property, hM'.adj h.choose_spec⟩⟩
  have hmateM' : ∀ x : {x : A // x ∈ W}, (x.val, (mateM' x).val) ∈ M' :=
    fun x ↦ (hcov' x.val x.property).choose_spec
  let mateM : {y : B // y ∈ topNeighborImage G W} → {x : A // x ∈ W} := fun y ↦
    let h := hW.coversBot_neighborImage y.val y.property
    ⟨h.choose, hW.fst_mem h.choose_spec⟩
  have hmateM : ∀ y : {y : B // y ∈ topNeighborImage G W}, ((mateM y).val, y.val) ∈ M :=
    fun y ↦ (hW.coversBot_neighborImage y.val y.property).choose_spec
  let step : {x : A // x ∈ W} → {x : A // x ∈ W} := fun x ↦ mateM (mateM' x)
  let aseq : ℕ → {x : A // x ∈ W} := fun n ↦ step^[n] ⟨a₀, ha₀W⟩
  let bseq : ℕ → {y : B // y ∈ topNeighborImage G W} := fun n ↦ mateM' (aseq n)
  have hM'_edge : ∀ n : ℕ, ((aseq n).val, (bseq n).val) ∈ M' := fun n ↦ hmateM' (aseq n)
  have hM_edge : ∀ n : ℕ, ((aseq (n + 1)).val, (bseq n).val) ∈ M := by
    intro n
    have hsucc : aseq (n + 1) = mateM (bseq n) := Function.iterate_succ_apply' step n ⟨a₀, ha₀W⟩
    rw [hsucc]
    exact hmateM (bseq n)
  have ha_ne : ∀ m k : ℕ, k < m → (aseq k).val ≠ (aseq m).val := by
    intro m
    induction m with
    | zero => intro k hk; omega
    | succ m ih =>
      intro k hk hEq
      cases k with
      | zero =>
        have ha0_eq : (aseq 0).val = a₀ := rfl
        rw [ha0_eq] at hEq
        exact (mem_topUncovered_iff.mp ha₀unc) (bseq m).val (hEq ▸ hM_edge m)
      | succ k' =>
        have hb_eq : (bseq k').val = (bseq m).val :=
          hW.isMatching.eq_of_left (hM_edge k') (hEq ▸ hM_edge m)
        have ha_eq : (aseq k').val = (aseq m).val :=
          hM'.eq_of_right (hM'_edge k') (hb_eq ▸ hM'_edge m)
        exact ih k' (by omega) ha_eq
  have ha_inj : Function.Injective (fun n ↦ (aseq n).val) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ha_ne j i hlt hij
    · exact ha_ne i j hgt hij.symm
  have hb_inj : Function.Injective (fun n ↦ (bseq n).val) := by
    intro i j hij
    dsimp only at hij
    have ha_eq : (aseq i).val = (aseq j).val :=
      hM'.eq_of_right (hM'_edge i) (hij ▸ hM'_edge j)
    exact ha_inj ha_eq
  refine hno ⟨fun n ↦ (aseq n).val, fun n ↦ (bseq n).val, rfl, fun n ↦ (aseq n).property,
    (isAugRay_def G M _ _).mpr ⟨(isAltRay_def G M _ _).mpr
      ⟨ha_inj, hb_inj, fun n ↦ ⟨hM'.adj (hM'_edge n), fun hmem ↦ ?_⟩, hM_edge⟩, ha₀unc⟩⟩
  have hEq := hW.isMatching.eq_of_right (hM_edge n) hmem
  have h0 := ha_inj hEq
  omega

/-- If `G` contains an impediment, then `G` is not matchable. -/
theorem IsImpediment.not_isMatchable {G : BipartiteGraph A B} {W : Set A} {M : Set (A × B)}
    (hImp : IsImpediment G W M) : ¬ IsMatchable G :=
  fun ⟨M', hM', hcov⟩ ↦ hImp.not_isMatchableTop ⟨M', hM', hcov.mono Subset.rfl (subset_univ W)⟩

end TightAndImpediments

/-! ### 3. Zorn-Lemma Maximal Wave Decomposition and One-Step Balanced-Wave Peeling -/

section WaveDecomposition

variable {A : Type u} {B : Type v}

/-- The union of a chain of waves ordered componentwise by inclusion is a wave. -/
theorem IsWave.iUnion_of_chain {G : BipartiteGraph A B} {c : Set (Set A × Set (A × B))}
    (hcW : ∀ p ∈ c, IsWave G p.fst p.snd)
    (hchain : IsChain (fun p q : Set A × Set (A × B) ↦ p.fst ⊆ q.fst ∧ p.snd ⊆ q.snd) c) :
    IsWave G (⋃ p ∈ c, p.fst) (⋃ p ∈ c, p.snd) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro e he
    rcases Set.mem_iUnion₂.mp he with ⟨p, hp, hep⟩
    exact (hcW p hp).isMatching.subset_edgeSet hep
  · intro a b₁ b₂ h₁ h₂
    rcases Set.mem_iUnion₂.mp h₁ with ⟨p₁, hp₁, he₁⟩
    rcases Set.mem_iUnion₂.mp h₂ with ⟨p₂, hp₂, he₂⟩
    rcases hchain.total hp₁ hp₂ with ⟨_, hsub⟩ | ⟨_, hsub⟩
    · exact (hcW p₂ hp₂).isMatching.eq_of_left (hsub he₁) he₂
    · exact (hcW p₁ hp₁).isMatching.eq_of_left he₁ (hsub he₂)
  · intro a₁ a₂ b h₁ h₂
    rcases Set.mem_iUnion₂.mp h₁ with ⟨p₁, hp₁, he₁⟩
    rcases Set.mem_iUnion₂.mp h₂ with ⟨p₂, hp₂, he₂⟩
    rcases hchain.total hp₁ hp₂ with ⟨_, hsub⟩ | ⟨_, hsub⟩
    · exact (hcW p₂ hp₂).isMatching.eq_of_right (hsub he₁) he₂
    · exact (hcW p₁ hp₁).isMatching.eq_of_right he₁ (hsub he₂)
  · intro e he
    rcases Set.mem_iUnion₂.mp he with ⟨p, hp, hep⟩
    exact Set.mem_iUnion₂.mpr ⟨p, hp, (hcW p hp).fst_mem hep⟩
  · intro b hb
    rcases mem_topNeighborImage_iff.mp hb with ⟨a, ha, hab⟩
    rcases Set.mem_iUnion₂.mp ha with ⟨p, hp, hap⟩
    have hb_p : b ∈ topNeighborImage G p.fst := mem_topNeighborImage_iff.mpr ⟨a, hap, hab⟩
    obtain ⟨a', ha'⟩ := (hcW p hp).coversBot_neighborImage b hb_p
    exact ⟨a', Set.mem_iUnion₂.mpr ⟨p, hp, ha'⟩⟩

/-- Gluing a wave `(W, M)` in `G` with a wave `(W', M')` in the residual graph
`G.induce Wᶜ (topNeighborImage G W)ᶜ` yields a wave in `G`. -/
theorem IsWave.union_residual {G : BipartiteGraph A B} {W : Set A} {M : Set (A × B)}
    (hW : IsWave G W M) {W' : Set ↑Wᶜ} {M' : Set (↑Wᶜ × ↑(topNeighborImage G W)ᶜ)}
    (hW' : IsWave (G.induce Wᶜ (topNeighborImage G W)ᶜ) W' M') :
    IsWave G (W ∪ Subtype.val '' W') (M ∪ Prod.map Subtype.val Subtype.val '' M') := by
  have hM'_img : G.IsMatching (Prod.map Subtype.val Subtype.val '' M') :=
    hW'.isMatching.induce_image
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact Set.union_subset hW.isMatching.subset_edgeSet hM'_img.subset_edgeSet
  · intro a b₁ b₂ h₁ h₂
    rcases h₁ with h₁ | ⟨⟨⟨a₁, ha₁⟩, b₁'⟩, hm₁, heq₁⟩ <;>
      rcases h₂ with h₂ | ⟨⟨⟨a₂, ha₂⟩, b₂'⟩, hm₂, heq₂⟩
    · exact hW.isMatching.eq_of_left h₁ h₂
    · simp only [Prod.map_apply, Prod.mk.injEq] at heq₂
      exact False.elim (ha₂ (heq₂.1.symm ▸ hW.fst_mem h₁))
    · simp only [Prod.map_apply, Prod.mk.injEq] at heq₁
      exact False.elim (ha₁ (heq₁.1.symm ▸ hW.fst_mem h₂))
    · exact hM'_img.eq_of_left ⟨_, hm₁, heq₁⟩ ⟨_, hm₂, heq₂⟩
  · intro a₁ a₂ b h₁ h₂
    rcases h₁ with h₁ | ⟨⟨a₁', ⟨b₁, hb₁⟩⟩, hm₁, heq₁⟩ <;>
      rcases h₂ with h₂ | ⟨⟨a₂', ⟨b₂, hb₂⟩⟩, hm₂, heq₂⟩
    · exact hW.isMatching.eq_of_right h₁ h₂
    · simp only [Prod.map_apply, Prod.mk.injEq] at heq₂
      exact False.elim (hb₂ (heq₂.2.symm ▸ hW.snd_mem_neighborImage h₁))
    · simp only [Prod.map_apply, Prod.mk.injEq] at heq₁
      exact False.elim (hb₁ (heq₁.2.symm ▸ hW.snd_mem_neighborImage h₂))
    · exact hM'_img.eq_of_right ⟨_, hm₁, heq₁⟩ ⟨_, hm₂, heq₂⟩
  · rintro p (hp | ⟨⟨a', b'⟩, hm', rfl⟩)
    · exact Or.inl (hW.fst_mem hp)
    · exact Or.inr ⟨a', hW'.fst_mem hm', rfl⟩
  · intro b hb
    by_cases hbW : b ∈ topNeighborImage G W
    · obtain ⟨a, ha⟩ := hW.coversBot_neighborImage b hbW
      exact ⟨a, Or.inl ha⟩
    · rcases mem_topNeighborImage_iff.mp hb with ⟨a, haW | ⟨a', ha', rfl⟩, hab⟩
      · exact False.elim (hbW (mem_topNeighborImage_iff.mpr ⟨a, haW, hab⟩))
      · have hb' : (⟨b, hbW⟩ : ↑(topNeighborImage G W)ᶜ) ∈
            topNeighborImage (G.induce Wᶜ (topNeighborImage G W)ᶜ) W' :=
          mem_topNeighborImage_iff.mpr ⟨a', ha', hab⟩
        obtain ⟨a'', ha''⟩ := hW'.coversBot_neighborImage ⟨b, hbW⟩ hb'
        exact ⟨a''.val, Or.inr ⟨(a'', ⟨b, hbW⟩), ha'', rfl⟩⟩

/-- **Maximal wave decomposition theorem**: every bipartite graph `G : BipartiteGraph A B` (of
arbitrary cardinality) admits a wave `(W, M)` whose residual graph
`G.induce Wᶜ (topNeighborImage G W)ᶜ` is wave-free. -/
theorem exists_maximal_wave_decomposition (G : BipartiteGraph A B) :
    ∃ (W : Set A) (M : Set (A × B)),
      IsWave G W M ∧ IsWaveFree (G.induce Wᶜ (topNeighborImage G W)ᶜ) := by
  let S : Set (Set A × Set (A × B)) := {p | IsWave G p.fst p.snd}
  have hzorn : ∃ m ∈ S, ∀ a ∈ S, m ≤ a → a ≤ m := by
    refine zorn_le₀ S fun c hcS hchain ↦ ?_
    refine ⟨(⋃ p ∈ c, p.fst, ⋃ p ∈ c, p.snd), ?_, ?_⟩
    · exact IsWave.iUnion_of_chain (fun p hp ↦ hcS hp) hchain
    · intro p hp
      exact ⟨Set.subset_biUnion_of_mem hp, Set.subset_biUnion_of_mem hp⟩
  obtain ⟨⟨W, M⟩, hW, hmax⟩ := hzorn
  refine ⟨W, M, hW, fun W' M' hW' ↦ ?_⟩
  have hglued : IsWave G (W ∪ Subtype.val '' W') (M ∪ Prod.map Subtype.val Subtype.val '' M') :=
    hW.union_residual hW'
  have hle : (W, M) ≤ (W ∪ Subtype.val '' W', M ∪ Prod.map Subtype.val Subtype.val '' M') :=
    ⟨Set.subset_union_left, Set.subset_union_left⟩
  have hge := hmax _ hglued hle
  ext ⟨a, ha⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  intro haW'
  have hmem : a ∈ W := hge.1 (Or.inr ⟨⟨a, ha⟩, haW', rfl⟩)
  exact ha hmem

/-- Gluing an orthogonal pair from a wave `(W, M₁)` and a top-covering matching `M₂` in the
residual graph `G.induce Wᶜ (topNeighborImage G W)ᶜ`. -/
theorem isOrthogonalPair_of_wave_of_residual_matchable {G : BipartiteGraph A B}
    {W : Set A} {M₁ : Set (A × B)} (hW : IsWave G W M₁)
    {M₂ : Set (↑Wᶜ × ↑(topNeighborImage G W)ᶜ)}
    (hM₂ : (G.induce Wᶜ (topNeighborImage G W)ᶜ).IsMatching M₂)
    (hcov₂ : BipartiteGraph.CoversTop M₂ Set.univ) :
    IsOrthogonalPair G (M₁ ∪ Prod.map Subtype.val Subtype.val '' M₂) Wᶜ (topNeighborImage G W) := by
  have hM₂_img : G.IsMatching (Prod.map Subtype.val Subtype.val '' M₂) := hM₂.induce_image
  rw [isOrthogonalPair_def, isVertexCover_def]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact Set.union_subset hW.isMatching.subset_edgeSet hM₂_img.subset_edgeSet
  · intro a b₁ b₂ h₁ h₂
    rcases h₁ with h₁ | ⟨⟨⟨a₁, ha₁⟩, b₁'⟩, hm₁, heq₁⟩ <;>
      rcases h₂ with h₂ | ⟨⟨⟨a₂, ha₂⟩, b₂'⟩, hm₂, heq₂⟩
    · exact hW.isMatching.eq_of_left h₁ h₂
    · simp only [Prod.map_apply, Prod.mk.injEq] at heq₂
      exact False.elim (ha₂ (heq₂.1.symm ▸ hW.fst_mem h₁))
    · simp only [Prod.map_apply, Prod.mk.injEq] at heq₁
      exact False.elim (ha₁ (heq₁.1.symm ▸ hW.fst_mem h₂))
    · exact hM₂_img.eq_of_left ⟨_, hm₁, heq₁⟩ ⟨_, hm₂, heq₂⟩
  · intro a₁ a₂ b h₁ h₂
    rcases h₁ with h₁ | ⟨⟨a₁', ⟨b₁, hb₁⟩⟩, hm₁, heq₁⟩ <;>
      rcases h₂ with h₂ | ⟨⟨a₂', ⟨b₂, hb₂⟩⟩, hm₂, heq₂⟩
    · exact hW.isMatching.eq_of_right h₁ h₂
    · simp only [Prod.map_apply, Prod.mk.injEq] at heq₂
      exact False.elim (hb₂ (heq₂.2.symm ▸ hW.snd_mem_neighborImage h₁))
    · simp only [Prod.map_apply, Prod.mk.injEq] at heq₁
      exact False.elim (hb₁ (heq₁.2.symm ▸ hW.snd_mem_neighborImage h₂))
    · exact hM₂_img.eq_of_right ⟨_, hm₁, heq₁⟩ ⟨_, hm₂, heq₂⟩
  · intro a b hab
    by_cases ha : a ∈ W
    · exact Or.inr (mem_topNeighborImage_iff.mpr ⟨a, ha, hab⟩)
    · exact Or.inl ha
  · intro a ha
    obtain ⟨b, hb⟩ := hcov₂ ⟨a, ha⟩ trivial
    exact mem_topCovered_iff.mpr ⟨b.val, Or.inr ⟨(⟨a, ha⟩, b), hb, rfl⟩⟩
  · intro b hb
    obtain ⟨a, ha⟩ := hW.coversBot_neighborImage b hb
    exact mem_botCovered_iff.mpr ⟨a, Or.inl ha⟩
  · rintro a b (hm₁ | ⟨⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩, _, heq⟩)
    · have haW : a ∈ W := hW.fst_mem hm₁
      have hbN : b ∈ topNeighborImage G W := hW.snd_mem_neighborImage hm₁
      simp [haW, hbN]
    · simp only [Prod.map_apply, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨fun _ ↦ hb', fun _ ↦ ha'⟩

/-- **Single-vertex deletion lemma**: deleting a single bottom vertex `b₀` (and restricting the top
part to any `S ⊆ A`) from a wave-free bipartite graph leaves a hindrance-free bipartite graph. -/
theorem IsWaveFree.isHindranceFree_induce_compl_singleton {G : BipartiteGraph A B}
    (hWF : IsWaveFree G) (S : Set A) (b₀ : B) :
    IsHindranceFree (G.induce S {b₀}ᶜ) := by
  intro W' M' ⟨hW', ⟨u₀, hu₀W', hu₀unc⟩⟩
  let W : Set A := Subtype.val '' W'
  let M : Set (A × B) := Prod.map Subtype.val Subtype.val '' M'
  have hM : G.IsMatching M := hW'.isMatching.induce_image
  have hMfst : ∀ p ∈ M, p.fst ∈ W := by
    rintro p ⟨⟨x, y⟩, hm, rfl⟩
    exact ⟨x, hW'.fst_mem hm, rfl⟩
  have hMsnd_ne : ∀ p ∈ M, p.snd ≠ b₀ := by
    rintro p ⟨⟨x, ⟨y, hy⟩⟩, _, rfl⟩
    exact hy
  have hMcov : BipartiteGraph.CoversBot M (topNeighborImage G W \ {b₀}) := by
    rintro b ⟨hb, hbne⟩
    rcases mem_topNeighborImage_iff.mp hb with ⟨a, ⟨a', ha', rfl⟩, hab⟩
    have hb' : (⟨b, hbne⟩ : ↑({b₀}ᶜ : Set B)) ∈ topNeighborImage (G.induce S {b₀}ᶜ) W' :=
      mem_topNeighborImage_iff.mpr ⟨a', ha', hab⟩
    obtain ⟨x, hx⟩ := hW'.coversBot_neighborImage ⟨b, hbne⟩ hb'
    exact ⟨x.val, ⟨(x, ⟨b, hbne⟩), hx, rfl⟩⟩
  let U : Set A := W ∩ topUncovered M
  have hu₀_mem_U : u₀.val ∈ U := by
    refine ⟨⟨u₀, hu₀W', rfl⟩, mem_topUncovered_iff.mpr fun b hb ↦ ?_⟩
    rcases hb with ⟨⟨x, y⟩, hm, heq⟩
    simp only [Prod.map_apply, Prod.mk.injEq] at heq
    have hx : x = u₀ := Subtype.ext heq.1
    subst hx
    exact (mem_topUncovered_iff.mp hu₀unc) y hm
  have hreach_sub_W : ∀ a : A, AltReachTop G M U a → a ∈ W := by
    intro a ha
    induction ha with
    | base hmem => exact hmem.1
    | step _ _ _ hm _ => exact hMfst _ hm
  by_cases hb₀_reach : b₀ ∈ AltReachBot G M U
  · obtain ⟨k, aseq, bseq, hP, ha0U, hlast, hall⟩ :=
      exists_isAltPath_of_mem_altReachBot hM hb₀_reach
    have hb₀_unc : b₀ ∈ botUncovered M :=
      mem_botUncovered_iff.mpr fun a ha ↦ hMsnd_ne (a, b₀) ha rfl
    have hAug : IsAugPath G M k aseq bseq :=
      (isAugPath_def G M k aseq bseq).mpr ⟨hP, ha0U.2, hlast.symm ▸ hb₀_unc⟩
    let M_aug := augmentAlongPath M k aseq bseq
    have hW_aug : IsWave G W M_aug := by
      refine ⟨hAug.isMatching_augmentAlongPath hM, ?_, ?_⟩
      · intro p hp
        dsimp only [M_aug] at hp
        rw [augmentAlongPath_eq_diff_union hP] at hp
        rcases hp with ⟨hm, _⟩ | ⟨i, rfl⟩
        · exact hMfst p hm
        · exact hreach_sub_W (aseq i) (hall i)
      · intro b hb
        refine mem_botCovered_iff.mp ?_
        dsimp only [M_aug]
        rw [hAug.botCovered_augmentAlongPath, hlast]
        by_cases hbe : b = b₀
        · exact Or.inl hbe
        · exact Or.inr (mem_botCovered_iff.mpr (hMcov b ⟨hb, hbe⟩))
    have hEmp := hWF W M_aug hW_aug
    have hmem : u₀.val ∈ W := hu₀_mem_U.1
    rw [hEmp] at hmem
    exact hmem
  · let RA : Set A := {a | AltReachTop G M U a}
    let MR : Set (A × B) := {p ∈ M | p.fst ∈ RA}
    have hW_R : IsWave G RA MR := by
      refine ⟨hM.mono fun _ hp ↦ hp.1, fun _ hp ↦ hp.2, fun b hb ↦ ?_⟩
      rcases mem_topNeighborImage_iff.mp hb with ⟨a, haRA, hab⟩
      have hbRB : b ∈ AltReachBot G M U := by
        by_cases hm : (a, b) ∈ M
        · exact mem_altReachBot_of_altReachTop_of_mem hM Set.inter_subset_right haRA hm
        · exact mem_altReachBot_iff.mpr ⟨a, haRA, hab, hm⟩
      have hbne : b ≠ b₀ := fun hEq ↦ hb₀_reach (hEq ▸ hbRB)
      have hbW : b ∈ topNeighborImage G W :=
        mem_topNeighborImage_iff.mpr ⟨a, hreach_sub_W a haRA, hab⟩
      obtain ⟨a', ha'⟩ := hMcov b ⟨hbW, hbne⟩
      exact ⟨a', ha', altReachTop_of_mem_altReachBot_of_mem hbRB ha'⟩
    have hEmp := hWF RA MR hW_R
    have hmem : u₀.val ∈ RA := AltReachTop.base hu₀_mem_U
    rw [hEmp] at hmem
    exact hmem

/-- **One-step balanced-wave peeling lemma**: in a wave-free bipartite graph `G`, given any edge
`G.Adj a₀ b₀`, there exist subsets `A_step ⊆ A`, `B_step ⊆ B` containing `a₀, b₀` and a matching
`M_step` inside `A_step × B_step` covering `A_step` on the top and `B_step` on the bottom, such
that the residual graph `G.induce A_stepᶜ B_stepᶜ` is again wave-free. -/
theorem IsWaveFree.exists_balancedWave_step {G : BipartiteGraph A B} (hWF : IsWaveFree G)
    {a₀ : A} {b₀ : B} (hab : G.Adj a₀ b₀) :
    ∃ (A_step : Set A) (B_step : Set B) (M_step : Set (A × B)),
      a₀ ∈ A_step ∧ b₀ ∈ B_step ∧ G.IsMatching M_step ∧
      (∀ p ∈ M_step, p.fst ∈ A_step ∧ p.snd ∈ B_step) ∧
      BipartiteGraph.CoversTop M_step A_step ∧ BipartiteGraph.CoversBot M_step B_step ∧
      IsWaveFree (G.induce A_stepᶜ B_stepᶜ) := by
  let G' := G.induce ({a₀}ᶜ : Set A) ({b₀}ᶜ : Set B)
  obtain ⟨W', M', hW', hWF'⟩ := exists_maximal_wave_decomposition G'
  have hHF' : IsHindranceFree G' := hWF.isHindranceFree_induce_compl_singleton {a₀}ᶜ b₀
  have hBW' : IsBalancedWave G' W' M' := hHF'.isBalancedWave_of_isWave hW'
  let W : Set A := Subtype.val '' W'
  let Y : Set B := Subtype.val '' topNeighborImage G' W'
  let A_step : Set A := insert a₀ W
  let B_step : Set B := insert b₀ Y
  let M_img : Set (A × B) := Prod.map Subtype.val Subtype.val '' M'
  let M_step : Set (A × B) := insert (a₀, b₀) M_img
  have hM_img : G.IsMatching M_img := hW'.isMatching.induce_image
  have ha₀_not_W : a₀ ∉ W := by
    rintro ⟨⟨a, ha⟩, _, hEq⟩
    exact ha hEq
  have hb₀_not_Y : b₀ ∉ Y := by
    rintro ⟨⟨b, hb⟩, _, hEq⟩
    exact hb hEq
  have hM_img_fst : ∀ p ∈ M_img, p.fst ∈ W := by
    rintro p ⟨⟨x, y⟩, hm, rfl⟩
    exact ⟨x, hW'.fst_mem hm, rfl⟩
  have hM_img_snd : ∀ p ∈ M_img, p.snd ∈ Y := by
    rintro p ⟨⟨x, y⟩, hm, rfl⟩
    exact ⟨y, hW'.snd_mem_neighborImage hm, rfl⟩
  have hM_step : G.IsMatching M_step := by
    refine ⟨?_, ?_, ?_⟩
    · exact Set.insert_subset ((BipartiteGraph.mem_edgeSet_iff G a₀ b₀).mpr hab)
        hM_img.subset_edgeSet
    · intro a b₁ b₂ h₁ h₂
      rcases Set.mem_insert_iff.mp h₁ with h₁ | h₁ <;>
        rcases Set.mem_insert_iff.mp h₂ with h₂ | h₂
      · simp only [Prod.mk.injEq] at h₁ h₂
        exact h₁.2.trans h₂.2.symm
      · simp only [Prod.mk.injEq] at h₁
        exact False.elim (ha₀_not_W (h₁.1 ▸ hM_img_fst _ h₂))
      · simp only [Prod.mk.injEq] at h₂
        exact False.elim (ha₀_not_W (h₂.1 ▸ hM_img_fst _ h₁))
      · exact hM_img.eq_of_left h₁ h₂
    · intro a₁ a₂ b h₁ h₂
      rcases Set.mem_insert_iff.mp h₁ with h₁ | h₁ <;>
        rcases Set.mem_insert_iff.mp h₂ with h₂ | h₂
      · simp only [Prod.mk.injEq] at h₁ h₂
        exact h₁.1.trans h₂.1.symm
      · simp only [Prod.mk.injEq] at h₁
        exact False.elim (hb₀_not_Y (h₁.2 ▸ hM_img_snd _ h₂))
      · simp only [Prod.mk.injEq] at h₂
        exact False.elim (hb₀_not_Y (h₂.2 ▸ hM_img_snd _ h₁))
      · exact hM_img.eq_of_right h₁ h₂
  have hM_step_mem : ∀ p ∈ M_step, p.fst ∈ A_step ∧ p.snd ∈ B_step := by
    rintro p (rfl | hm)
    · exact ⟨Set.mem_insert a₀ W, Set.mem_insert b₀ Y⟩
    · exact ⟨Set.mem_insert_of_mem a₀ (hM_img_fst p hm),
        Set.mem_insert_of_mem b₀ (hM_img_snd p hm)⟩
  have hcovA : BipartiteGraph.CoversTop M_step A_step := by
    rintro a (ha | ⟨a', ha', rfl⟩)
    · rw [ha]
      exact ⟨b₀, Set.mem_insert (a₀, b₀) M_img⟩
    · obtain ⟨b', hb'⟩ := hBW'.2 a' ha'
      exact ⟨b'.val, Set.mem_insert_of_mem _ ⟨(a', b'), hb', rfl⟩⟩
  have hcovB : BipartiteGraph.CoversBot M_step B_step := by
    rintro b (hb | ⟨b', hb', rfl⟩)
    · rw [hb]
      exact ⟨a₀, Set.mem_insert (a₀, b₀) M_img⟩
    · obtain ⟨a', ha'⟩ := hW'.coversBot_neighborImage b' hb'
      exact ⟨a'.val, Set.mem_insert_of_mem _ ⟨(a', b'), ha', rfl⟩⟩
  have hWF_res : IsWaveFree (G.induce A_stepᶜ B_stepᶜ) := by
    let eTop : ↑(W'ᶜ : Set ↑({a₀}ᶜ : Set A)) ≃ ↑(A_stepᶜ : Set A) :=
      { toFun := fun x ↦ ⟨x.val.val, by
          rintro (h1 | ⟨x', hx', h2⟩)
          · exact x.val.property h1
          · exact x.property (Subtype.ext h2.symm ▸ hx')⟩
        invFun := fun x ↦ ⟨⟨x.val, fun h ↦ x.property (Or.inl h)⟩,
          fun h ↦ x.property (Or.inr ⟨⟨x.val, fun h0 ↦ x.property (Or.inl h0)⟩, h, rfl⟩)⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    let eBot : ↑((topNeighborImage G' W')ᶜ : Set ↑({b₀}ᶜ : Set B)) ≃ ↑(B_stepᶜ : Set B) :=
      { toFun := fun y ↦ ⟨y.val.val, by
          rintro (h1 | ⟨y', hy', h2⟩)
          · exact y.val.property h1
          · exact y.property (Subtype.ext h2.symm ▸ hy')⟩
        invFun := fun y ↦ ⟨⟨y.val, fun h ↦ y.property (Or.inl h)⟩,
          fun h ↦ y.property (Or.inr ⟨⟨y.val, fun h0 ↦ y.property (Or.inl h0)⟩, h, rfl⟩)⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    let iso : (G'.induce W'ᶜ (topNeighborImage G' W')ᶜ).Iso (G.induce A_stepᶜ B_stepᶜ) :=
      { topEquiv := eTop
        botEquiv := eBot
        map_rel_iff' := Iff.rfl }
    exact hWF'.of_iso iso
  exact ⟨A_step, B_step, M_step, Set.mem_insert a₀ W, Set.mem_insert b₀ Y,
    hM_step, hM_step_mem, hcovA, hcovB, hWF_res⟩

end WaveDecomposition

/-! ### 4. Countable-Side Matchability and Countable Infinite König Duality -/

section CountableKonig

variable {A : Type u} {B : Type v}

private structure PeelState (G : BipartiteGraph A B) where
  Aset : Set A
  Bset : Set B
  Mset : Set (A × B)
  isMatching : G.IsMatching Mset
  mem_parts : ∀ p ∈ Mset, p.fst ∈ Aset ∧ p.snd ∈ Bset
  coversTop : BipartiteGraph.CoversTop Mset Aset
  waveFree_compl : IsWaveFree (G.induce Asetᶜ Bsetᶜ)

private noncomputable def peelStep (G : BipartiteGraph A B) (f : A → ℕ)
    (n : ℕ) (s : PeelState G) : PeelState G :=
  @dite (PeelState G) (∃ a : A, f a = n ∧ a ∉ s.Aset) (Classical.propDecidable _) (fun h ↦
    let a : A := h.choose
    have ha_compl : a ∈ s.Asetᶜ := h.choose_spec.2
    have hnb : ((G.induce s.Asetᶜ s.Bsetᶜ).topNeighborSet ⟨a, ha_compl⟩).Nonempty :=
      s.waveFree_compl.topNeighborSet_nonempty ⟨a, ha_compl⟩
    let b : ↑s.Bsetᶜ := hnb.choose
    have hab : (G.induce s.Asetᶜ s.Bsetᶜ).Adj ⟨a, ha_compl⟩ b := hnb.choose_spec
    have hstep := s.waveFree_compl.exists_balancedWave_step hab
    let A' : Set ↑s.Asetᶜ := hstep.choose
    let B' : Set ↑s.Bsetᶜ := hstep.choose_spec.choose
    let M' : Set (↑s.Asetᶜ × ↑s.Bsetᶜ) := hstep.choose_spec.choose_spec.choose
    have hspec := hstep.choose_spec.choose_spec.choose_spec
    let A_img : Set A := Subtype.val '' A'
    let B_img : Set B := Subtype.val '' B'
    let M_img : Set (A × B) := Prod.map Subtype.val Subtype.val '' M'
    have hM_img : G.IsMatching M_img := hspec.2.2.1.induce_image
    { Aset := s.Aset ∪ A_img
      Bset := s.Bset ∪ B_img
      Mset := s.Mset ∪ M_img
      isMatching := by
        refine ⟨Set.union_subset s.isMatching.subset_edgeSet hM_img.subset_edgeSet, ?_, ?_⟩
        · intro x y₁ y₂ h₁ h₂
          rcases h₁ with h₁ | ⟨⟨⟨x₁, hx₁⟩, y₁'⟩, hm₁, heq₁⟩ <;>
            rcases h₂ with h₂ | ⟨⟨⟨x₂, hx₂⟩, y₂'⟩, hm₂, heq₂⟩
          · exact s.isMatching.eq_of_left h₁ h₂
          · simp only [Prod.map_apply, Prod.mk.injEq] at heq₂
            exact False.elim (hx₂ (heq₂.1.symm ▸ (s.mem_parts _ h₁).1))
          · simp only [Prod.map_apply, Prod.mk.injEq] at heq₁
            exact False.elim (hx₁ (heq₁.1.symm ▸ (s.mem_parts _ h₂).1))
          · exact hM_img.eq_of_left ⟨_, hm₁, heq₁⟩ ⟨_, hm₂, heq₂⟩
        · intro x₁ x₂ y h₁ h₂
          rcases h₁ with h₁ | ⟨⟨x₁', ⟨y₁, hy₁⟩⟩, hm₁, heq₁⟩ <;>
            rcases h₂ with h₂ | ⟨⟨x₂', ⟨y₂, hy₂⟩⟩, hm₂, heq₂⟩
          · exact s.isMatching.eq_of_right h₁ h₂
          · simp only [Prod.map_apply, Prod.mk.injEq] at heq₂
            exact False.elim (hy₂ (heq₂.2.symm ▸ (s.mem_parts _ h₁).2))
          · simp only [Prod.map_apply, Prod.mk.injEq] at heq₁
            exact False.elim (hy₁ (heq₁.2.symm ▸ (s.mem_parts _ h₂).2))
          · exact hM_img.eq_of_right ⟨_, hm₁, heq₁⟩ ⟨_, hm₂, heq₂⟩
      mem_parts := by
        rintro p (hp | ⟨⟨x, y⟩, hm, rfl⟩)
        · exact ⟨Or.inl (s.mem_parts p hp).1, Or.inl (s.mem_parts p hp).2⟩
        · exact ⟨Or.inr ⟨x, (hspec.2.2.2.1 _ hm).1, rfl⟩,
            Or.inr ⟨y, (hspec.2.2.2.1 _ hm).2, rfl⟩⟩
      coversTop := by
        rintro x (hx | ⟨x', hx', rfl⟩)
        · obtain ⟨y, hy⟩ := s.coversTop x hx
          exact ⟨y, Or.inl hy⟩
        · obtain ⟨y', hy'⟩ := hspec.2.2.2.2.1 x' hx'
          exact ⟨y'.val, Or.inr ⟨(x', y'), hy', rfl⟩⟩
      waveFree_compl := by
        let eTop : ↑(A'ᶜ : Set ↑s.Asetᶜ) ≃ ↑((s.Aset ∪ A_img)ᶜ : Set A) :=
          { toFun := fun x ↦ ⟨x.val.val, by
              rintro (h1 | ⟨x', hx', h2⟩)
              · exact x.val.property h1
              · exact x.property (Subtype.ext h2.symm ▸ hx')⟩
            invFun := fun x ↦ ⟨⟨x.val, fun h1 ↦ x.property (Or.inl h1)⟩,
              fun h2 ↦ x.property (Or.inr ⟨⟨x.val, fun h1 ↦ x.property (Or.inl h1)⟩, h2, rfl⟩)⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        let eBot : ↑(B'ᶜ : Set ↑s.Bsetᶜ) ≃ ↑((s.Bset ∪ B_img)ᶜ : Set B) :=
          { toFun := fun y ↦ ⟨y.val.val, by
              rintro (h1 | ⟨y', hy', h2⟩)
              · exact y.val.property h1
              · exact y.property (Subtype.ext h2.symm ▸ hy')⟩
            invFun := fun y ↦ ⟨⟨y.val, fun h1 ↦ y.property (Or.inl h1)⟩,
              fun h2 ↦ y.property (Or.inr ⟨⟨y.val, fun h1 ↦ y.property (Or.inl h1)⟩, h2, rfl⟩)⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        let iso : ((G.induce s.Asetᶜ s.Bsetᶜ).induce A'ᶜ B'ᶜ).Iso
            (G.induce (s.Aset ∪ A_img)ᶜ (s.Bset ∪ B_img)ᶜ) :=
          { topEquiv := eTop
            botEquiv := eBot
            map_rel_iff' := Iff.rfl }
        exact hspec.2.2.2.2.2.2.of_iso iso }) (fun _ ↦ s)

private lemma peelStep_Mset_subset (G : BipartiteGraph A B) (f : A → ℕ)
    (n : ℕ) (s : PeelState G) : s.Mset ⊆ (peelStep G f n s).Mset := by
  classical
  unfold peelStep
  split_ifs with h
  · exact Set.subset_union_left
  · exact Subset.rfl

private lemma peelStep_Aset_subset (G : BipartiteGraph A B) (f : A → ℕ)
    (n : ℕ) (s : PeelState G) : s.Aset ⊆ (peelStep G f n s).Aset := by
  classical
  unfold peelStep
  split_ifs with h
  · exact Set.subset_union_left
  · exact Subset.rfl

private lemma mem_peelStep_Aset_of_eq (G : BipartiteGraph A B) {f : A → ℕ}
    (hf : Function.Injective f) (n : ℕ) (s : PeelState G) {a : A} (hfa : f a = n) :
    a ∈ (peelStep G f n s).Aset := by
  classical
  by_cases ha : a ∈ s.Aset
  · exact peelStep_Aset_subset G f n s ha
  · have hex : ∃ x : A, f x = n ∧ x ∉ s.Aset := ⟨a, hfa, ha⟩
    unfold peelStep
    rw [dite_eq_left hex]
    have hEq : hex.choose = a := hf (hex.choose_spec.1.trans hfa.symm)
    refine Or.inr ⟨⟨hex.choose, hex.choose_spec.2⟩, ?_, hEq⟩
    have hstep := s.waveFree_compl.exists_balancedWave_step
      (s.waveFree_compl.topNeighborSet_nonempty ⟨hex.choose, hex.choose_spec.2⟩).choose_spec
    exact hstep.choose_spec.choose_spec.choose_spec.1

/-- **Countable-side wave-free matchability**: every wave-free bipartite graph
`G : BipartiteGraph A B` with countable top part `[Countable A]` (and arbitrary, possibly
uncountable bottom part `B`) is matchable. -/
theorem IsWaveFree.isMatchable_of_countable [Countable A] {G : BipartiteGraph A B}
    (hWF : IsWaveFree G) : IsMatchable G := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat A
  let s₀ : PeelState G :=
    { Aset := ∅
      Bset := ∅
      Mset := ∅
      isMatching := G.isMatching_empty
      mem_parts := fun _ h ↦ False.elim h
      coversTop := BipartiteGraph.coversTop_empty ∅
      waveFree_compl := by
        let eTop : A ≃ ↑(∅ᶜ : Set A) :=
          { toFun := fun a ↦ ⟨a, fun h ↦ h⟩
            invFun := Subtype.val
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        let eBot : B ≃ ↑(∅ᶜ : Set B) :=
          { toFun := fun b ↦ ⟨b, fun h ↦ h⟩
            invFun := Subtype.val
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        let iso : G.Iso (G.induce (∅ᶜ : Set A) (∅ᶜ : Set B)) :=
          { topEquiv := eTop
            botEquiv := eBot
            map_rel_iff' := Iff.rfl }
        exact hWF.of_iso iso }
  let seq : ℕ → PeelState G := Nat.rec s₀ fun n s ↦ peelStep G f n s
  have hmonoM : Monotone (fun n ↦ (seq n).Mset) :=
    monotone_nat_of_le_succ fun n ↦ peelStep_Mset_subset G f n (seq n)
  let M : Set (A × B) := ⋃ n : ℕ, (seq n).Mset
  refine ⟨M, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    rcases Set.mem_iUnion.mp hp with ⟨n, hn⟩
    exact (seq n).isMatching.subset_edgeSet hn
  · intro a b₁ b₂ h₁ h₂
    rcases Set.mem_iUnion.mp h₁ with ⟨n₁, hn₁⟩
    rcases Set.mem_iUnion.mp h₂ with ⟨n₂, hn₂⟩
    rcases le_total n₁ n₂ with hle | hle
    · exact (seq n₂).isMatching.eq_of_left (hmonoM hle hn₁) hn₂
    · exact (seq n₁).isMatching.eq_of_left hn₁ (hmonoM hle hn₂)
  · intro a₁ a₂ b h₁ h₂
    rcases Set.mem_iUnion.mp h₁ with ⟨n₁, hn₁⟩
    rcases Set.mem_iUnion.mp h₂ with ⟨n₂, hn₂⟩
    rcases le_total n₁ n₂ with hle | hle
    · exact (seq n₂).isMatching.eq_of_right (hmonoM hle hn₁) hn₂
    · exact (seq n₁).isMatching.eq_of_right hn₁ (hmonoM hle hn₂)
  · intro a _
    have ha : a ∈ (seq (f a + 1)).Aset := mem_peelStep_Aset_of_eq G hf (f a) (seq (f a)) rfl
    obtain ⟨b, hb⟩ := (seq (f a + 1)).coversTop a ha
    exact ⟨b, Set.mem_iUnion.mpr ⟨f a + 1, hb⟩⟩

/-- **Countable-side hindrance-free matchability**: every hindrance-free bipartite graph
`G : BipartiteGraph A B` with countable top part `[Countable A]` is matchable. -/
theorem IsHindranceFree.isMatchable_of_countable [Countable A] {G : BipartiteGraph A B}
    (hHF : IsHindranceFree G) : IsMatchable G := by
  obtain ⟨W, M₁, hW, hWF⟩ := exists_maximal_wave_decomposition G
  have hBW : IsBalancedWave G W M₁ := hHF.isBalancedWave_of_isWave hW
  obtain ⟨M₂, hM₂, hcov₂⟩ := hWF.isMatchable_of_countable
  have hO := isOrthogonalPair_of_wave_of_residual_matchable hW hM₂ hcov₂
  refine ⟨M₁ ∪ Prod.map Subtype.val Subtype.val '' M₂, hO.isMatching, fun a _ ↦ ?_⟩
  by_cases ha : a ∈ W
  · obtain ⟨b, hb⟩ := hBW.2 a ha
    exact ⟨b, Or.inl hb⟩
  · exact mem_topCovered_iff.mp (hO.subset_topCovered ha)

/-- **Countable-side structural wave–matchable decomposition**: every bipartite graph
`G : BipartiteGraph A B` with `[Countable A]` decomposes into a maximal wave `(W, M₁)` and a
wave-free residual `G.induce Wᶜ (topNeighborImage G W)ᶜ` equipped with a matching `M₂` covering
all of `Wᶜ`. -/
theorem exists_wave_matchable_decomposition_of_countable [Countable A] (G : BipartiteGraph A B) :
    ∃ (W : Set A) (M₁ : Set (A × B)) (M₂ : Set (↑Wᶜ × ↑(topNeighborImage G W)ᶜ)),
      IsWave G W M₁ ∧ IsWaveFree (G.induce Wᶜ (topNeighborImage G W)ᶜ) ∧
      (G.induce Wᶜ (topNeighborImage G W)ᶜ).IsMatching M₂ ∧
      BipartiteGraph.CoversTop M₂ Set.univ := by
  obtain ⟨W, M₁, hW, hWF⟩ := exists_maximal_wave_decomposition G
  obtain ⟨M₂, hM₂, hcov₂⟩ := hWF.isMatchable_of_countable
  exact ⟨W, M₁, M₂, hW, hWF, hM₂, hcov₂⟩

/-- **Countable-case infinite König duality (countable top part)**: every bipartite graph
`G : BipartiteGraph A B` with `[Countable A]` (and arbitrary `B`) admits an orthogonal
matching–cover pair `(M, CA, CB)`. -/
theorem exists_isOrthogonalPair_of_countable_left [Countable A] (G : BipartiteGraph A B) :
    ∃ (M : Set (A × B)) (CA : Set A) (CB : Set B), IsOrthogonalPair G M CA CB := by
  obtain ⟨W, M₁, M₂, hW, _, hM₂, hcov₂⟩ := exists_wave_matchable_decomposition_of_countable G
  exact ⟨M₁ ∪ Prod.map Subtype.val Subtype.val '' M₂, Wᶜ, topNeighborImage G W,
    isOrthogonalPair_of_wave_of_residual_matchable hW hM₂ hcov₂⟩

/-- **Countable-case infinite König duality (countable bottom part)**: every bipartite graph
`G : BipartiteGraph A B` with `[Countable B]` (and arbitrary `A`) admits an orthogonal
matching–cover pair `(M, CA, CB)`. -/
theorem exists_isOrthogonalPair_of_countable_right [Countable B] (G : BipartiteGraph A B) :
    ∃ (M : Set (A × B)) (CA : Set A) (CB : Set B), IsOrthogonalPair G M CA CB := by
  obtain ⟨M', CB, CA, hO'⟩ := exists_isOrthogonalPair_of_countable_left G.swap
  refine ⟨Prod.swap '' M', CA, CB, ?_⟩
  have hsw : Prod.swap '' (Prod.swap '' M') = M' := by
    ext ⟨b, a⟩
    simp [Set.mem_image]
  exact (isOrthogonalPair_swap_iff G (Prod.swap '' M') CA CB).mp (hsw.symm ▸ hO')

private noncomputable def isBipartiteToBoolColoring {V : Type u} {G : SimpleGraph V}
    (hbip : G.IsBipartite) : G.Coloring Bool :=
  SimpleGraph.Coloring.mk (fun v ↦ decide (hbip.some v = 1)) fun {u v} huv hEq ↦ by
    have hne : hbip.some u ≠ hbip.some v := hbip.some.valid huv
    revert hne hEq
    generalize hbip.some u = a, hbip.some v = b
    decide +revert

/-- **Countable-color-class infinite König duality on `SimpleGraph`**: if a simple graph `G`
admits a proper `Bool`-coloring `c` for which at least one color class is countable (with no
cardinality restriction on the other color class), then `G` admits an orthogonal matching–cover
pair `(M, C)`. -/
theorem exists_isOrthogonalPairSimple_of_countable_colorClass {V : Type u} {G : SimpleGraph V}
    (c : G.Coloring Bool)
    (hcnt : ({v : V | c v = false}).Countable ∨ ({v : V | c v = true}).Countable) :
    ∃ (M : G.Subgraph) (C : Set V), IsOrthogonalPairSimple G M C := by
  rcases hcnt with hfalse | htrue
  · have : Countable {v : V // c v = false} := Set.countable_coe_iff.mpr hfalse
    obtain ⟨M, CA, CB, hO⟩ := exists_isOrthogonalPair_of_countable_left (coloringToBipartite c)
    exact exists_isOrthogonalPairSimple_of_coloringToBipartite c hO
  · have : Countable {v : V // c v = true} := Set.countable_coe_iff.mpr htrue
    obtain ⟨M, CA, CB, hO⟩ := exists_isOrthogonalPair_of_countable_right (coloringToBipartite c)
    exact exists_isOrthogonalPairSimple_of_coloringToBipartite c hO

/-- **Countable-case infinite König duality theorem on `SimpleGraph`** (Aharoni 1984; Diestel
Section 8.4): every bipartite simple graph `G` on a countable vertex type `[Countable V]` admits an
orthogonal matching–cover pair `(M, C)`. -/
theorem exists_isOrthogonalPairSimple_of_countable {V : Type u} [Countable V]
    {G : SimpleGraph V} (hbip : G.IsBipartite) :
    ∃ (M : G.Subgraph) (C : Set V), IsOrthogonalPairSimple G M C :=
  exists_isOrthogonalPairSimple_of_countable_colorClass (isBipartiteToBoolColoring hbip)
    (Or.inl (Set.to_countable _))

/-- Singleton-intersection, bijection, and `vertexCoverNum` duality corollaries of countable-case
infinite König duality. -/
theorem exists_isMatching_vertexCoverNum_eq_of_countable {V : Type u} [Countable V]
    {G : SimpleGraph V} (hbip : G.IsBipartite) :
    ∃ (M : G.Subgraph) (C : Set V),
      M.IsMatching ∧ G.IsVertexCover C ∧ C ⊆ M.verts ∧
        (∀ e ∈ M.edgeSet, ((e : Set V) ∩ C).encard = 1) ∧
        Nonempty (↥C ≃ ↥M.edgeSet) ∧ C.encard = M.edgeSet.encard ∧
        G.vertexCoverNum = M.edgeSet.encard := by
  obtain ⟨M, C, hO⟩ := exists_isOrthogonalPairSimple_of_countable hbip
  obtain ⟨hM, hC, hCM, _⟩ := (isOrthogonalPairSimple_def G M C).mp hO
  exact ⟨M, C, hM, hC, hCM, hO.singleton_inter_encard,
    hO.nonempty_equiv, hO.encard_eq, hO.vertexCoverNum_eq⟩

end CountableKonig

/-! ### 5. Private Non-Vacuity and Sharpness Witnesses -/

section PrivateWitnesses

/-- In `natShiftBipartiteGraph`, `(Set.univ, natShiftBackwardMatching)` is a hindrance that is not
an impediment (because `0` initiates an augmenting ray), and the graph is nonetheless matchable. -/
private example :
    IsHindrance BipartiteGraph.natShiftBipartiteGraph Set.univ
      BipartiteGraph.natShiftBackwardMatching ∧
    ¬ IsImpediment BipartiteGraph.natShiftBipartiteGraph Set.univ
      BipartiteGraph.natShiftBackwardMatching ∧
    IsMatchable BipartiteGraph.natShiftBipartiteGraph := by
  have hM := BipartiteGraph.isMatching_natShiftBackwardMatching
  have hW : IsWave BipartiteGraph.natShiftBipartiteGraph Set.univ
      BipartiteGraph.natShiftBackwardMatching :=
    ⟨hM, fun _ _ ↦ trivial, fun n _ ↦ ⟨n + 1, n, rfl⟩⟩
  have h0unc : (0 : ℕ) ∈ topUncovered BipartiteGraph.natShiftBackwardMatching := by
    rw [mem_topUncovered_iff]
    rintro b ⟨m, hm⟩
    simp only [Prod.mk.injEq] at hm
    omega
  have hmatch : IsMatchable BipartiteGraph.natShiftBipartiteGraph :=
    ⟨BipartiteGraph.natShiftForwardMatching, BipartiteGraph.isMatching_natShiftForwardMatching,
      BipartiteGraph.coversTop_natShiftForwardMatching⟩
  exact ⟨⟨hW, ⟨0, trivial, h0unc⟩⟩, fun hImp ↦ hImp.not_isMatchable hmatch, hmatch⟩

/-- Sharpness of bipartiteness: the triangle `⊤ : SimpleGraph (Fin 3)` admits no orthogonal
matching–cover pair. -/
private example :
    ¬ ∃ (M : (⊤ : SimpleGraph (Fin 3)).Subgraph) (C : Set (Fin 3)),
      IsOrthogonalPairSimple (⊤ : SimpleGraph (Fin 3)) M C := by
  rintro ⟨M, C, hO⟩
  obtain ⟨hM, hC, hCM, hxor⟩ := (isOrthogonalPairSimple_def (⊤ : SimpleGraph (Fin 3)) M C).mp hO
  have hne01 : (0 : Fin 3) ≠ 1 := by decide
  have hne02 : (0 : Fin 3) ≠ 2 := by decide
  have hne12 : (1 : Fin 3) ≠ 2 := by decide
  have h01 : (0 : Fin 3) ∈ C ∨ (1 : Fin 3) ∈ C := hC hne01
  have h02 : (0 : Fin 3) ∈ C ∨ (2 : Fin 3) ∈ C := hC hne02
  have h12 : (1 : Fin 3) ∈ C ∨ (2 : Fin 3) ∈ C := hC hne12
  have htwo : ∃ u v : Fin 3, u ≠ v ∧ u ∈ C ∧ v ∈ C := by
    by_cases h0 : (0 : Fin 3) ∈ C
    · by_cases h1 : (1 : Fin 3) ∈ C
      · exact ⟨0, 1, hne01, h0, h1⟩
      · exact ⟨0, 2, hne02, h0, h12.resolve_left h1⟩
    · exact ⟨1, 2, hne12, h01.resolve_left h0, h02.resolve_left h0⟩
  obtain ⟨u, v, huv, huC, hvC⟩ := htwo
  obtain ⟨w, hMw, _⟩ := hM (hCM huC)
  obtain ⟨z, hMz, _⟩ := hM (hCM hvC)
  have hw_notC : w ∉ C := (hxor hMw).mp huC
  have hz_notC : z ∉ C := (hxor hMz).mp hvC
  have hwz : w = z := by
    have huw : u ≠ w := M.adj_sub hMw
    have hvz : v ≠ z := M.adj_sub hMz
    have hvw : v ≠ w := fun h ↦ hw_notC (h ▸ hvC)
    have huz : u ≠ z := fun h ↦ hz_notC (h ▸ huC)
    omega
  subst hwz
  exact huv (hM.eq_of_adj_right hMw hMz)

end PrivateWitnesses

end PaperLib.InfiniteMatching
