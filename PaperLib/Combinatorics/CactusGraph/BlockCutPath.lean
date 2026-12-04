/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.CactusGraph.CycleAttachment
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Basic

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Path-Shaped Block-Cut Graphs and Cycle-Attachment Decomposition

Universe-polymorphic structural theory of simple graphs whose block-cut incidence graph is
isomorphic to a path graph `pathGraph (2 * k - 1)`, together with automatic finiteness without
ambient `[Finite V]` assumptions and block-cut decomposition/extension/restriction lemmas across
pointed cycle attachments `attachCycle`.

## Main declarations

- **Block-cut functoriality and automatic finiteness**:
  `SimpleGraph.Iso.blockCutGraphIso`, `SimpleGraph.exists_isBlock_mem_univ`,
  `SimpleGraph.finite_of_finite_blockVertex`, `SimpleGraph.isBlock_finite_of_iso_cycleGraph`,
  `SimpleGraph.finite_of_blockCutGraph_iso_pathGraph`.
- **Blocks and cut vertices along a block-cut path**:
  `SimpleGraph.blockAlongPath`, `SimpleGraph.blockAlongPath_spec`,
  `SimpleGraph.cutAlongPath`, `SimpleGraph.cutAlongPath_spec`,
  `SimpleGraph.blockAlongPathEquiv`, `SimpleGraph.cutAlongPathEquiv`,
  `SimpleGraph.blockCount_eq_of_blockCutGraph_iso_pathGraph`,
  `SimpleGraph.mem_blockAlongPath_cutAlongPath_iff`,
  `SimpleGraph.cutAlongPath_mem_inter_succ`,
  `SimpleGraph.blockAlongPath_inter_eq_empty_of_lt`,
  `SimpleGraph.blockAlongPath_inter_succ_eq_singleton`,
  `SimpleGraph.blockAlongPath_zero_inter_isCutVertex_eq_empty`,
  `SimpleGraph.blockAlongPath_zero_inter_isCutVertex_eq_singleton`,
  `SimpleGraph.blockAlongPath_last_inter_isCutVertex_eq_singleton`,
  `SimpleGraph.blockAlongPath_succ_inter_isCutVertex_eq_pair`,
  `SimpleGraph.cutAlongPath_coe_ne_succ`, `SimpleGraph.cutAlongPath_dist_bounds`,
  `SimpleGraph.blockAlongPath_pathGraphRevIso`, `SimpleGraph.cutAlongPath_pathGraphRevIso`.
- **Cycle-attachment decomposition and block-cut path extension/restriction**:
  `SimpleGraph.attachCycleDecompIso`, `SimpleGraph.liftAttachBlockCut`,
  `SimpleGraph.attachCycleNewCut`, `SimpleGraph.attachCycleNewBlock`,
  `SimpleGraph.attachCycleBlockCutExtend`, `SimpleGraph.attachCycleBlockCutRestrict`,
  `SimpleGraph.attachCycleInlInduceIso`, `SimpleGraph.pathGraphCongr`.
-/

public section

namespace SimpleGraph

open Set

/-! ### 1. Block-Cut Functoriality, Automatic Finiteness, and Path Parity -/

section BlockCutPath

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Graph isomorphism induced on block-cut incidence graphs by `e : G ≃g H`. -/
def Iso.blockCutGraphIso (e : G ≃g H) : G.blockCutGraph ≃g H.blockCutGraph where
  toFun
    | .inl B => .inl ⟨e '' B.1, (e.isBlock_image_iff (B := B.1)).mpr B.2⟩
    | .inr c => .inr ⟨e c.1, (e.isCutVertex_iff (v := c.1)).mpr c.2⟩
  invFun
    | .inl B => .inl ⟨e.symm '' B.1, (e.symm.isBlock_image_iff (B := B.1)).mpr B.2⟩
    | .inr c => .inr ⟨e.symm c.1, (e.symm.isCutVertex_iff (v := c.1)).mpr c.2⟩
  left_inv
    | .inl _ => congrArg Sum.inl (Subtype.ext (by ext; simp [RelIso.symm_apply_apply]))
    | .inr _ => congrArg Sum.inr (Subtype.ext (by simp))
  right_inv
    | .inl _ => congrArg Sum.inl (Subtype.ext (by ext; simp [RelIso.apply_symm_apply]))
    | .inr _ => congrArg Sum.inr (Subtype.ext (by simp))
  map_rel_iff' {x y} := by
    rcases x with B | c <;> rcases y with C | d <;>
      simp [blockCutGraph_adj_block_cutVertex, blockCutGraph_adj_cutVertex_block,
        not_blockCutGraph_adj_block_block, not_blockCutGraph_adj_cutVertex_cutVertex,
        e.injective.eq_iff]

@[simp] theorem Iso.blockCutGraphIso_apply_inl (e : G ≃g H) (B : G.BlockVertex) :
    e.blockCutGraphIso (.inl B) = .inl ⟨e '' B.1, (e.isBlock_image_iff (B := B.1)).mpr B.2⟩ := by
  rfl

@[simp] theorem Iso.blockCutGraphIso_apply_inr (e : G ≃g H) (c : G.CutVertex) :
    e.blockCutGraphIso (.inr c) = .inr ⟨e c.1, (e.isCutVertex_iff (v := c.1)).mpr c.2⟩ := by rfl

@[simp] theorem Iso.blockCutGraphIso_symm_apply_inl (e : G ≃g H) (B : H.BlockVertex) :
    e.blockCutGraphIso.symm (.inl B) =
      .inl ⟨e.symm '' B.1, (e.symm.isBlock_image_iff (B := B.1)).mpr B.2⟩ := by rfl

@[simp] theorem Iso.blockCutGraphIso_symm_apply_inr (e : G ≃g H) (c : H.CutVertex) :
    e.blockCutGraphIso.symm (.inr c) =
      .inr ⟨e.symm c.1, (e.symm.isCutVertex_iff (v := c.1)).mpr c.2⟩ := by rfl

@[simp] theorem Iso.blockCutGraphIso_symm (e : G ≃g H) :
    e.symm.blockCutGraphIso = e.blockCutGraphIso.symm := by
  ext x; rcases x with B | c <;> rfl

/-- Every vertex of a simple graph belongs to at least one block. -/
theorem exists_isBlock_mem_univ (G : SimpleGraph V) (v : V) :
    ∃ B, G.IsBlock B ∧ v ∈ B := by
  have hconn : (G.induce ({v} : Set V)).Connected := by
    rw [G.induce_singleton_eq_top]; exact Connected.of_subsingleton
  obtain ⟨B, hB, hvB⟩ :=
    exists_isBlock_superset_of_connected hconn (G.not_isCutVertex_induce_singleton v)
  exact ⟨B, hB, hvB (mem_singleton v)⟩

/-- If `G` has finitely many blocks and every block of `G` is finite, then `V` is automatically
finite because `Set.univ` is covered by the blocks of `G`. -/
theorem finite_of_finite_blockVertex (hBV : Finite G.BlockVertex)
    (hB : ∀ B, G.IsBlock B → B.Finite) : Finite V := by
  have huniv : (Set.univ : Set V) = ⋃ B : G.BlockVertex, B.1 := by
    ext v; simp only [mem_univ, mem_iUnion, true_iff]
    obtain ⟨B, hBb, hvB⟩ := exists_isBlock_mem_univ G v; exact ⟨⟨B, hBb⟩, hvB⟩
  exact Set.finite_univ_iff.mp (huniv ▸ Set.finite_iUnion fun B ↦ hB B.1 B.2)

/-- Every block of `G` is finite whenever every block induces a cycle graph. -/
theorem isBlock_finite_of_iso_cycleGraph
    (hB : ∀ B, G.IsBlock B → ∃ n ≥ 3, Nonempty (G.induce B ≃g cycleGraph n)) :
    ∀ B, G.IsBlock B → B.Finite := fun B hBb ↦ by
  obtain ⟨_, -, ⟨e⟩⟩ := hB B hBb
  have : Finite ↥B := e.toEquiv.finite_iff.mpr inferInstance
  exact Set.toFinite B

/-- If `G.blockCutGraph` is isomorphic to `pathGraph m` and every block of `G` induces a cycle
graph, then `V` is automatically finite without any ambient finiteness assumption. -/
theorem finite_of_blockCutGraph_iso_pathGraph {m : ℕ}
    (hφ : Nonempty (pathGraph m ≃g G.blockCutGraph))
    (hB : ∀ B, G.IsBlock B → ∃ n ≥ 3, Nonempty (G.induce B ≃g cycleGraph n)) : Finite V := by
  obtain ⟨φ⟩ := hφ
  have : Finite G.BlockCutVertex := φ.toEquiv.finite_iff.mp inferInstance
  exact finite_of_finite_blockVertex
    (Finite.of_injective (Sum.inl : G.BlockVertex → G.BlockCutVertex) Sum.inl_injective)
    (isBlock_finite_of_iso_cycleGraph hB)

private lemma path_blockCut_parity {k : ℕ} (φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph)
    (hfin : ∀ B, G.IsBlock B → B.Finite) :
    ∀ j (hj : j < 2 * k - 1),
      (Even j → ∃ B, φ ⟨j, hj⟩ = .inl B) ∧ (Odd j → ∃ c, φ ⟨j, hj⟩ = .inr c) := by
  have : Finite G.BlockCutVertex := φ.toEquiv.finite_iff.mp inferInstance
  have : Finite V := finite_of_finite_blockVertex
    (Finite.of_injective (Sum.inl : G.BlockVertex → G.BlockCutVertex) Sum.inl_injective) hfin
  intro j; induction j with
  | zero =>
    intro hj; refine ⟨fun _ ↦ ?_, fun hodd ↦ by simp at hodd⟩
    rcases h0 : φ ⟨0, hj⟩ with B | c
    · exact ⟨B, rfl⟩
    · obtain ⟨B, C, hBb, hCb, hBC, hvB, hvC⟩ := c.2.exists_isBlock_ne
      have hadjB : (pathGraph (2 * k - 1)).Adj ⟨0, hj⟩ (φ.symm (.inl ⟨B, hBb⟩)) := by
        rw [← φ.map_adj_iff, h0, RelIso.apply_symm_apply, blockCutGraph_adj_cutVertex_block]
        exact hvB
      have hadjC : (pathGraph (2 * k - 1)).Adj ⟨0, hj⟩ (φ.symm (.inl ⟨C, hCb⟩)) := by
        rw [← φ.map_adj_iff, h0, RelIso.apply_symm_apply, blockCutGraph_adj_cutVertex_block]
        exact hvC
      rw [pathGraph_adj] at hadjB hadjC; dsimp at hadjB hadjC
      have hBC_idx : (φ.symm (.inl ⟨B, hBb⟩)).val = (φ.symm (.inl ⟨C, hCb⟩)).val := by omega
      exact False.elim (hBC (congrArg Subtype.val
        (Sum.inl.inj (φ.symm.injective (Fin.ext hBC_idx)))))
  | succ j ih =>
    intro hj1
    have hj : j < 2 * k - 1 := by omega
    have hadj : G.blockCutGraph.Adj (φ ⟨j, hj⟩) (φ ⟨j + 1, hj1⟩) :=
      φ.map_adj_iff.mpr (pathGraph_adj.mpr (Or.inl rfl))
    refine ⟨fun ⟨r, _⟩ ↦ ?_, fun ⟨r, _⟩ ↦ ?_⟩
    · obtain ⟨c, hc⟩ := (ih hj).2 ⟨r - 1, by omega⟩; rw [hc] at hadj
      rcases h1 : φ ⟨j + 1, hj1⟩ with B | d
      · exact ⟨B, rfl⟩
      · rw [h1] at hadj; exact False.elim (not_blockCutGraph_adj_cutVertex_cutVertex G _ _ hadj)
    · obtain ⟨B, hB⟩ := (ih hj).1 ⟨r, by omega⟩; rw [hB] at hadj
      rcases h1 : φ ⟨j + 1, hj1⟩ with C | c
      · rw [h1] at hadj; exact False.elim (not_blockCutGraph_adj_block_block G _ _ hadj)
      · exact ⟨c, rfl⟩

/-- The `t`-th block vertex along `φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph` (at `2 * t`). -/
def blockAlongPath {k : ℕ} (φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph)
    (hfin : ∀ B, G.IsBlock B → B.Finite) (t : Fin k) : G.BlockVertex :=
  match h : φ ⟨2 * t.val, by omega⟩ with
  | .inl B => B
  | .inr _ => False.elim <| by
      obtain ⟨_, hB⟩ := (path_blockCut_parity φ hfin (2 * t.val) (by omega)).1 ⟨t.val, by omega⟩
      exact nomatch h.symm.trans hB

/-- Even vertices of `pathGraph (2 * k - 1)` map to `.inl (blockAlongPath φ hfin t)`. -/
theorem blockAlongPath_spec {k : ℕ} (φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph)
    (hfin : ∀ B, G.IsBlock B → B.Finite) (t : Fin k) :
    φ ⟨2 * t.val, by omega⟩ = .inl (blockAlongPath φ hfin t) := by
  dsimp [blockAlongPath]; split
  · rename_i _ h; exact h
  · rename_i _ h
    obtain ⟨_, hB⟩ := (path_blockCut_parity φ hfin (2 * t.val) (by omega)).1 ⟨t.val, by omega⟩
    exact nomatch h.symm.trans hB

/-- The `i`-th cut vertex along `φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph` (at `2 * i + 1`). -/
def cutAlongPath {k : ℕ} (φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph)
    (hfin : ∀ B, G.IsBlock B → B.Finite) (i : Fin (k - 1)) : G.CutVertex :=
  match h : φ ⟨2 * i.val + 1, by omega⟩ with
  | .inr c => c
  | .inl _ => False.elim <| by
      obtain ⟨_, hc⟩ := (path_blockCut_parity φ hfin (2 * i.val + 1) (by omega)).2 ⟨i.val, rfl⟩
      exact nomatch h.symm.trans hc

/-- Odd vertices of `pathGraph (2 * k - 1)` map to `.inr (cutAlongPath φ hfin i)`. -/
theorem cutAlongPath_spec {k : ℕ} (φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph)
    (hfin : ∀ B, G.IsBlock B → B.Finite) (i : Fin (k - 1)) :
    φ ⟨2 * i.val + 1, by omega⟩ = .inr (cutAlongPath φ hfin i) := by
  dsimp [cutAlongPath]; split
  · rename_i _ h; exact h
  · rename_i _ h
    obtain ⟨_, hc⟩ := (path_blockCut_parity φ hfin (2 * i.val + 1) (by omega)).2 ⟨i.val, rfl⟩
    exact nomatch h.symm.trans hc

private lemma even_symm_inl {k : ℕ} (φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph)
    (hfin : ∀ B, G.IsBlock B → B.Finite) (B : G.BlockVertex) :
    Even (φ.symm (.inl B)).val := by
  rw [← Nat.not_odd_iff_even]; intro hodd
  obtain ⟨_, hc⟩ := (path_blockCut_parity φ hfin _ (φ.symm (.inl B)).isLt).2 hodd
  exact nomatch (RelIso.apply_symm_apply φ (.inl B)).symm.trans hc

private lemma odd_symm_inr {k : ℕ} (φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph)
    (hfin : ∀ B, G.IsBlock B → B.Finite) (c : G.CutVertex) :
    Odd (φ.symm (.inr c)).val := by
  rw [← Nat.not_even_iff_odd]; intro hev
  obtain ⟨_, hB⟩ := (path_blockCut_parity φ hfin _ (φ.symm (.inr c)).isLt).1 hev
  exact nomatch (RelIso.apply_symm_apply φ (.inr c)).symm.trans hB

/-- Canonical bijection `Fin k ≃ G.BlockVertex` induced by `φ : pathGraph (2 * k - 1) ≃g
G.blockCutGraph`. -/
def blockAlongPathEquiv {k : ℕ} (φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph)
    (hfin : ∀ B, G.IsBlock B → B.Finite) : Fin k ≃ G.BlockVertex where
  toFun := blockAlongPath φ hfin
  invFun B := ⟨(φ.symm (.inl B)).val / 2, by have := (φ.symm (.inl B)).isLt; omega⟩
  left_inv t := by
    have h := (RelIso.symm_apply_apply φ _).symm.trans
      (congrArg φ.symm (blockAlongPath_spec φ hfin t))
    ext; dsimp; rw [← h]; dsimp; omega
  right_inv B := by
    rcases even_symm_inl φ hfin B with ⟨r, hr⟩
    have hspec := blockAlongPath_spec φ hfin ⟨(φ.symm (.inl B)).val / 2,
      by have := (φ.symm (.inl B)).isLt; omega⟩
    have hx : (⟨2 * ((φ.symm (.inl B)).val / 2), by omega⟩ : Fin (2 * k - 1)) =
        φ.symm (.inl B) := Fin.ext (by dsimp; omega)
    rw [hx, RelIso.apply_symm_apply] at hspec; exact Sum.inl.inj hspec.symm

@[simp] theorem blockAlongPathEquiv_apply {k : ℕ} (φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph)
    (hfin : ∀ B, G.IsBlock B → B.Finite) (t : Fin k) :
    blockAlongPathEquiv φ hfin t = blockAlongPath φ hfin t := by rfl

/-- Canonical bijection `Fin (k - 1) ≃ G.CutVertex` induced by `φ : pathGraph (2 * k - 1) ≃g
G.blockCutGraph`. -/
def cutAlongPathEquiv {k : ℕ} (φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph)
    (hfin : ∀ B, G.IsBlock B → B.Finite) : Fin (k - 1) ≃ G.CutVertex where
  toFun := cutAlongPath φ hfin
  invFun c := ⟨(φ.symm (.inr c)).val / 2, by
    rcases odd_symm_inr φ hfin c with ⟨r, hr⟩; have := (φ.symm (.inr c)).isLt; omega⟩
  left_inv i := by
    have h := (RelIso.symm_apply_apply φ _).symm.trans
      (congrArg φ.symm (cutAlongPath_spec φ hfin i))
    ext; dsimp; rw [← h]; dsimp; omega
  right_inv c := by
    rcases odd_symm_inr φ hfin c with ⟨r, hr⟩
    have hspec := cutAlongPath_spec φ hfin ⟨(φ.symm (.inr c)).val / 2,
      by have := (φ.symm (.inr c)).isLt; omega⟩
    have hy : (⟨2 * ((φ.symm (.inr c)).val / 2) + 1, by omega⟩ : Fin (2 * k - 1)) =
        φ.symm (.inr c) := Fin.ext (by dsimp; omega)
    rw [hy, RelIso.apply_symm_apply] at hspec; exact Sum.inr.inj hspec.symm

@[simp] theorem cutAlongPathEquiv_apply {k : ℕ} (φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph)
    (hfin : ∀ B, G.IsBlock B → B.Finite) (i : Fin (k - 1)) :
    cutAlongPathEquiv φ hfin i = cutAlongPath φ hfin i := by rfl

/-- When `G.blockCutGraph ≃g pathGraph (2 * k - 1)` and all blocks are finite,
`G.blockCount = k`. -/
theorem blockCount_eq_of_blockCutGraph_iso_pathGraph {k : ℕ}
    (φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph) (hfin : ∀ B, G.IsBlock B → B.Finite) :
    G.blockCount = k := by
  rw [blockCount_def, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (blockAlongPathEquiv φ hfin).symm).trans (Nat.card_fin k)

/-- Cut vertex `c_i` belongs to block `B_t` if and only if `t = i` or `t = i + 1`. -/
theorem mem_blockAlongPath_cutAlongPath_iff {k : ℕ}
    (φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph) (hfin : ∀ B, G.IsBlock B → B.Finite)
    (t : Fin k) (i : Fin (k - 1)) :
    (cutAlongPath φ hfin i : V) ∈ (blockAlongPath φ hfin t : Set V) ↔
      t.val = i.val ∨ t.val = i.val + 1 := by
  rw [← blockCutGraph_adj_block_cutVertex, ← blockAlongPath_spec φ hfin t,
    ← cutAlongPath_spec φ hfin i, φ.map_adj_iff, pathGraph_adj]; dsimp; omega

/-- Each cut vertex `c_i` belongs to `B_i ∩ B_{i + 1}`. -/
theorem cutAlongPath_mem_inter_succ {k : ℕ} (φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph)
    (hfin : ∀ B, G.IsBlock B → B.Finite) (i : Fin (k - 1)) :
    (cutAlongPath φ hfin i : V) ∈
      (blockAlongPath φ hfin ⟨i.val, by omega⟩ : Set V) ∩
        (blockAlongPath φ hfin ⟨i.val + 1, by omega⟩ : Set V) :=
  ⟨(mem_blockAlongPath_cutAlongPath_iff φ hfin _ i).mpr (Or.inl rfl),
    (mem_blockAlongPath_cutAlongPath_iff φ hfin _ i).mpr (Or.inr rfl)⟩

/-- Non-consecutive blocks `B_s` and `B_t` (`s + 2 ≤ t`) along `φ` are disjoint. -/
theorem blockAlongPath_inter_eq_empty_of_lt {k : ℕ}
    (φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph) (hfin : ∀ B, G.IsBlock B → B.Finite)
    (s t : Fin k) (hst : s.val + 2 ≤ t.val) :
    (blockAlongPath φ hfin s : Set V) ∩ (blockAlongPath φ hfin t : Set V) = ∅ := by
  ext v; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]; intro hvs hvt
  have hvcut : G.IsCutVertex v := (blockAlongPath φ hfin s).2.isCutVertex_of_ne
    (blockAlongPath φ hfin t).2 (Subtype.coe_ne_coe.mpr
      ((blockAlongPathEquiv φ hfin).injective.ne fun h ↦ by subst h; omega)) hvs hvt
  let i := (cutAlongPathEquiv φ hfin).symm ⟨v, hvcut⟩
  have hci : (cutAlongPath φ hfin i : V) = v :=
    congrArg Subtype.val ((cutAlongPathEquiv φ hfin).apply_symm_apply ⟨v, hvcut⟩)
  rw [← hci, mem_blockAlongPath_cutAlongPath_iff] at hvs hvt; omega

/-- Consecutive blocks `B_i` and `B_{i + 1}` intersect in the singleton `{c_i}`. -/
theorem blockAlongPath_inter_succ_eq_singleton {k : ℕ}
    (φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph) (hfin : ∀ B, G.IsBlock B → B.Finite)
    (i : Fin (k - 1)) :
    (blockAlongPath φ hfin ⟨i.val, by omega⟩ : Set V) ∩
        (blockAlongPath φ hfin ⟨i.val + 1, by omega⟩ : Set V) =
      {(cutAlongPath φ hfin i : V)} := by
  ext v; refine ⟨fun ⟨hv0, hv1⟩ ↦ ?_, fun hv ↦ hv.symm ▸ cutAlongPath_mem_inter_succ φ hfin i⟩
  have hvcut : G.IsCutVertex v := (blockAlongPath φ hfin _).2.isCutVertex_of_ne
    (blockAlongPath φ hfin _).2 (Subtype.coe_ne_coe.mpr
      ((blockAlongPathEquiv φ hfin).injective.ne (by simp))) hv0 hv1
  let j := (cutAlongPathEquiv φ hfin).symm ⟨v, hvcut⟩
  have hcj : (cutAlongPath φ hfin j : V) = v :=
    congrArg Subtype.val ((cutAlongPathEquiv φ hfin).apply_symm_apply ⟨v, hvcut⟩)
  rw [← hcj, mem_blockAlongPath_cutAlongPath_iff] at hv0 hv1
  rw [mem_singleton_iff, ← hcj, show j = i by ext; dsimp at hv0 hv1; omega]

private lemma mem_blockAlongPath_and_isCutVertex_iff {k : ℕ}
    (φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph) (hfin : ∀ B, G.IsBlock B → B.Finite)
    (t : Fin k) (v : V) :
    v ∈ (blockAlongPath φ hfin t : Set V) ∩ {x : V | G.IsCutVertex x} ↔
      ∃ i : Fin (k - 1), v = (cutAlongPath φ hfin i : V) ∧
        (t.val = i.val ∨ t.val = i.val + 1) := by
  refine ⟨fun ⟨hvB, hvC⟩ ↦ ?_, fun ⟨i, hv, hit⟩ ↦
    ⟨hv ▸ (mem_blockAlongPath_cutAlongPath_iff φ hfin t i).mpr hit,
      hv ▸ (cutAlongPath φ hfin i).2⟩⟩
  let i := (cutAlongPathEquiv φ hfin).symm ⟨v, hvC⟩
  have hci : (cutAlongPath φ hfin i : V) = v :=
    congrArg Subtype.val ((cutAlongPathEquiv φ hfin).apply_symm_apply ⟨v, hvC⟩)
  exact ⟨i, hci.symm, (mem_blockAlongPath_cutAlongPath_iff φ hfin t i).mp (hci ▸ hvB)⟩

/-- For `k = 1`, the single block `B_0` contains no cut vertices of `G`. -/
theorem blockAlongPath_zero_inter_isCutVertex_eq_empty
    (φ : pathGraph (2 * 1 - 1) ≃g G.blockCutGraph) (hfin : ∀ B, G.IsBlock B → B.Finite) :
    (blockAlongPath φ hfin ⟨0, Nat.zero_lt_one⟩ : Set V) ∩ {x : V | G.IsCutVertex x} = ∅ := by
  ext v; rw [mem_blockAlongPath_and_isCutVertex_iff]; simp

/-- For `k ≥ 2`, the initial end-block `B_0` contains the unique cut vertex `c_0`. -/
theorem blockAlongPath_zero_inter_isCutVertex_eq_singleton {k : ℕ} (hk : 2 ≤ k)
    (φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph) (hfin : ∀ B, G.IsBlock B → B.Finite) :
    (blockAlongPath φ hfin ⟨0, by omega⟩ : Set V) ∩ {x : V | G.IsCutVertex x} =
      {(cutAlongPath φ hfin ⟨0, by omega⟩ : V)} := by
  ext v; rw [mem_blockAlongPath_and_isCutVertex_iff, mem_singleton_iff]
  exact ⟨fun ⟨_, hv, hi⟩ ↦ hv.trans (by congr 2; ext; dsimp at hi ⊢; omega),
    fun hv ↦ ⟨⟨0, by omega⟩, hv, Or.inl rfl⟩⟩

/-- For `k ≥ 2`, the terminal end-block `B_{k - 1}` contains the unique cut vertex `c_{k - 2}`. -/
theorem blockAlongPath_last_inter_isCutVertex_eq_singleton {k : ℕ} (hk : 2 ≤ k)
    (φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph) (hfin : ∀ B, G.IsBlock B → B.Finite) :
    (blockAlongPath φ hfin ⟨k - 1, by omega⟩ : Set V) ∩ {x : V | G.IsCutVertex x} =
      {(cutAlongPath φ hfin ⟨k - 2, by omega⟩ : V)} := by
  ext v; rw [mem_blockAlongPath_and_isCutVertex_iff, mem_singleton_iff]
  exact ⟨fun ⟨i, hv, hi⟩ ↦ hv.trans (by have := i.isLt; congr 2; ext; dsimp at hi ⊢; omega),
    fun hv ↦ ⟨⟨k - 2, by omega⟩, hv, Or.inr (by dsimp; omega)⟩⟩

/-- Every internal block `B_{i + 1}` (`i : Fin (k - 2)`) contains exactly the two cut vertices
`c_i` and `c_{i + 1}`. -/
theorem blockAlongPath_succ_inter_isCutVertex_eq_pair {k : ℕ}
    (φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph) (hfin : ∀ B, G.IsBlock B → B.Finite)
    (i : Fin (k - 2)) :
    (blockAlongPath φ hfin ⟨i.val + 1, by omega⟩ : Set V) ∩ {x : V | G.IsCutVertex x} =
      {(cutAlongPath φ hfin ⟨i.val, by omega⟩ : V),
        (cutAlongPath φ hfin ⟨i.val + 1, by omega⟩ : V)} := by
  ext v; rw [mem_blockAlongPath_and_isCutVertex_iff, mem_insert_iff, mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, rfl, hj⟩; dsimp at hj
    rcases hj with hj | hj
    · exact Or.inr (by congr 2; ext; dsimp; omega)
    · exact Or.inl (by congr 2; ext; dsimp; omega)
  · rintro (rfl | rfl)
    · exact ⟨⟨i.val, by omega⟩, rfl, Or.inr rfl⟩
    · exact ⟨⟨i.val + 1, by omega⟩, rfl, Or.inl rfl⟩

/-- Consecutive cut vertices `c_i` and `c_{i + 1}` along `φ` are distinct vertices of `G`. -/
theorem cutAlongPath_coe_ne_succ {k : ℕ} (φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph)
    (hfin : ∀ B, G.IsBlock B → B.Finite) (i : Fin (k - 2)) :
    (cutAlongPath φ hfin ⟨i.val, by omega⟩ : V) ≠
      (cutAlongPath φ hfin ⟨i.val + 1, by omega⟩ : V) :=
  fun h ↦ absurd (congrArg Fin.val ((cutAlongPathEquiv φ hfin).injective (Subtype.ext h)))
    (by dsimp; omega)

/-- If internal block `B_{i + 1}` induces `cycleGraph m` (`m ≥ 3`), the distance between its two
cut vertices `c_i` and `c_{i + 1}` satisfies `1 ≤ G.dist c_i c_{i + 1} ≤ m / 2`. -/
theorem cutAlongPath_dist_bounds {k m : ℕ} (hm : 3 ≤ m)
    (φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph) (hfin : ∀ B, G.IsBlock B → B.Finite)
    (i : Fin (k - 2))
    (hcyc : Nonempty (G.induce (blockAlongPath φ hfin ⟨i.val + 1, by omega⟩ : Set V) ≃g
      cycleGraph m)) :
    1 ≤ G.dist (cutAlongPath φ hfin ⟨i.val, by omega⟩ : V)
          (cutAlongPath φ hfin ⟨i.val + 1, by omega⟩ : V) ∧
      G.dist (cutAlongPath φ hfin ⟨i.val, by omega⟩ : V)
        (cutAlongPath φ hfin ⟨i.val + 1, by omega⟩ : V) ≤ m / 2 := by
  obtain ⟨e⟩ := hcyc
  set B := blockAlongPath φ hfin ⟨i.val + 1, by omega⟩
  have hc1 : (cutAlongPath φ hfin ⟨i.val, by omega⟩ : V) ∈ (B : Set V) :=
    (mem_blockAlongPath_cutAlongPath_iff φ hfin _ _).mpr (Or.inr rfl)
  have hc2 : (cutAlongPath φ hfin ⟨i.val + 1, by omega⟩ : V) ∈ (B : Set V) :=
    (mem_blockAlongPath_cutAlongPath_iff φ hfin _ _).mpr (Or.inl rfl)
  rw [← B.2.induce_dist_eq ⟨_, hc1⟩ ⟨_, hc2⟩, ← e.dist_eq ⟨_, hc1⟩ ⟨_, hc2⟩]
  exact ⟨(cycleGraph_dist_pos_iff hm _ _).mpr
    (e.injective.ne (Subtype.coe_ne_coe.mp (cutAlongPath_coe_ne_succ φ hfin i))),
    cycleGraph_dist_le_half hm _ _⟩

/-- Reversing `φ` via `pathGraphRevIso (2 * k - 1)` reverses the order of blocks along the path. -/
theorem blockAlongPath_pathGraphRevIso {k : ℕ}
    (φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph) (hfin : ∀ B, G.IsBlock B → B.Finite)
    (t : Fin k) :
    blockAlongPath ((pathGraphRevIso (2 * k - 1)).trans φ) hfin t =
      blockAlongPath φ hfin t.rev := by
  apply Sum.inl.inj
  rw [← blockAlongPath_spec ((pathGraphRevIso (2 * k - 1)).trans φ) hfin t,
    ← blockAlongPath_spec φ hfin t.rev, RelIso.trans_apply, pathGraphRevIso_apply]
  congr 1; ext; dsimp; have := t.isLt; omega

/-- Reversing `φ` via `pathGraphRevIso (2 * k - 1)` reverses the order of cut vertices. -/
theorem cutAlongPath_pathGraphRevIso {k : ℕ}
    (φ : pathGraph (2 * k - 1) ≃g G.blockCutGraph) (hfin : ∀ B, G.IsBlock B → B.Finite)
    (i : Fin (k - 1)) :
    cutAlongPath ((pathGraphRevIso (2 * k - 1)).trans φ) hfin i =
      cutAlongPath φ hfin i.rev := by
  apply Sum.inr.inj
  rw [← cutAlongPath_spec ((pathGraphRevIso (2 * k - 1)).trans φ) hfin i,
    ← cutAlongPath_spec φ hfin i.rev, RelIso.trans_apply, pathGraphRevIso_apply]
  congr 1; ext; dsimp; have := i.isLt; omega

end BlockCutPath

/-! ### 2. Decomposition, Extension, and Restriction across `attachCycle` -/

section AttachDecomp

private noncomputable def attachCycleDecompFun {V : Type*} {G : SimpleGraph V}
    {Uset Rset : Set V} {M : ℕ} (hM : 3 ≤ M) (ψ : G.induce Rset ≃g cycleGraph M) :
    ↥Uset ⊕ Fin (M - 1) → V :=
  Sum.elim Subtype.val fun i ↦ (ψ.symm ⟨i.val + 1, by omega⟩).1

/-- Decomposition isomorphism `attachCycle (G.induce Uset) ⟨v₀, hv₀U⟩ M ≃g G` whenever `Uset`
and a cycle block `Rset` partition `V` along a single shared cut vertex `v₀` with no cross edges.
-/
noncomputable def attachCycleDecompIso {V : Type*} {G : SimpleGraph V} {Uset Rset : Set V}
    {v₀ : V} (hv₀U : v₀ ∈ Uset) (hv₀R : v₀ ∈ Rset)
    (hcov : ∀ x, x ∈ Uset ∨ x ∈ Rset) (hinter : ∀ x, x ∈ Uset → x ∈ Rset → x = v₀)
    (hedges : ∀ x y, G.Adj x y → (x ∈ Uset ∧ y ∈ Uset) ∨ (x ∈ Rset ∧ y ∈ Rset))
    {M : ℕ} (hM : 3 ≤ M) (ψ : G.induce Rset ≃g cycleGraph M)
    (hψ0 : ψ ⟨v₀, hv₀R⟩ = ⟨0, by omega⟩) :
    attachCycle (G.induce Uset) ⟨v₀, hv₀U⟩ M ≃g G := by
  classical
  let f := attachCycleDecompFun (G := G) (Uset := Uset) hM ψ
  have hnz : ∀ x (hxR : x ∈ Rset), x ∉ Uset → (ψ ⟨x, hxR⟩).val ≠ 0 := fun x hxR hxU h0 ↦ by
    have hsub : (⟨x, hxR⟩ : ↥Rset) = ⟨v₀, hv₀R⟩ := ψ.injective ((Fin.ext h0).trans hψ0.symm)
    have hxv : x = v₀ := congrArg Subtype.val hsub
    exact hxU (hxv ▸ hv₀U)
  let g : V → ↥Uset ⊕ Fin (M - 1) := fun x ↦
    if hx : x ∈ Uset then Sum.inl ⟨x, hx⟩
    else let hxR := (hcov x).resolve_left hx; let _ := hnz x hxR hx
      Sum.inr ⟨(ψ ⟨x, hxR⟩).val - 1, by omega⟩
  have hfg : ∀ z, g (f z) = z := by
    rintro (⟨x, hx⟩ | i)
    · simp [f, attachCycleDecompFun, g, hx]
    · have hnotU : (ψ.symm ⟨i.val + 1, by omega⟩).1 ∉ Uset := fun hmemU ↦ by
        have hveq : (ψ.symm ⟨i.val + 1, by omega⟩).1 = v₀ :=
          hinter _ hmemU (ψ.symm ⟨i.val + 1, by omega⟩).2
        have hsub : ψ.symm ⟨i.val + 1, by omega⟩ = ⟨v₀, hv₀R⟩ := Subtype.ext hveq
        have h1 : ψ (ψ.symm ⟨i.val + 1, by omega⟩) = ψ ⟨v₀, hv₀R⟩ := congrArg ψ hsub
        rw [ψ.apply_symm_apply, hψ0] at h1
        have h2 := congrArg Fin.val h1
        change i.val + 1 = 0 at h2; omega
      simp only [f, attachCycleDecompFun, g, Sum.elim_inr, hnotU, ↓reduceDIte, Subtype.coe_eta,
        RelIso.apply_symm_apply, Nat.add_sub_cancel, Fin.eta]
  have hgf : ∀ x, f (g x) = x := fun x ↦ by
    dsimp [g]; split_ifs with hx
    · rfl
    · have hval := hnz x ((hcov x).resolve_left hx) hx
      have hfin : (⟨(ψ ⟨x, (hcov x).resolve_left hx⟩).val - 1 + 1, by omega⟩ : Fin M) =
          ψ ⟨x, (hcov x).resolve_left hx⟩ := Fin.ext (by dsimp; omega)
      dsimp [f, attachCycleDecompFun]
      rw [hfin, RelIso.symm_apply_apply]
  let φR := attachCycleIso (G.induce Uset) ⟨v₀, hv₀U⟩ hM
  have hf_R : ∀ z : attachRightSet (⟨v₀, hv₀U⟩ : ↥Uset) (Fin (M - 1)),
      f z.1 = (ψ.symm (φR z)).1 := by
    rintro ⟨⟨x, hxU⟩ | i, hz⟩
    · have hxv : (⟨x, hxU⟩ : ↥Uset) = ⟨v₀, hv₀U⟩ := (mem_attachRightSet_inl _ _).mp hz
      have h0 : φR ⟨Sum.inl ⟨x, hxU⟩, hz⟩ = ⟨0, by omega⟩ := by simp [φR, attachCycleIso_apply]
      have hx_eq : x = v₀ := congrArg Subtype.val hxv
      have hv_eq : (ψ.symm ⟨0, by omega⟩).1 = v₀ :=
        congrArg Subtype.val (ψ.symm_apply_eq.mpr hψ0.symm)
      rw [h0]; change x = _; rw [hx_eq, hv_eq]
    · simp only [f, attachCycleDecompFun, Sum.elim_inr, φR, attachCycleIso_apply]
  have hf_adj : ∀ {a b}, G.Adj (f a) (f b) ↔
      (attachCycle (G.induce Uset) ⟨v₀, hv₀U⟩ M).Adj a b := fun {a b} ↦ by
    have hRR (za zb : attachRightSet (⟨v₀, hv₀U⟩ : ↥Uset) (Fin (M - 1))) :
        G.Adj (f za.1) (f zb.1) ↔ (attachCycle (G.induce Uset) ⟨v₀, hv₀U⟩ M).Adj za.1 zb.1 := by
      rw [hf_R za, hf_R zb]
      change (G.induce Rset).Adj (ψ.symm (φR za)) (ψ.symm (φR zb)) ↔
        ((attachCycle (G.induce Uset) ⟨v₀, hv₀U⟩ M).induce _).Adj za zb
      rw [ψ.symm.map_adj_iff, φR.map_adj_iff]
    have hno (x : ↥Uset) (hxne : x ≠ ⟨v₀, hv₀U⟩) (j : Fin (M - 1)) :
        ¬G.Adj x.1 (ψ.symm ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩).1 := by
      intro hadj
      rcases hedges x.1 _ hadj with ⟨_, hmemU⟩ | ⟨hxR, _⟩
      · have hveq : (ψ.symm ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩).1 = v₀ :=
          hinter _ hmemU (ψ.symm _).2
        have hsub : ψ.symm ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩ = ⟨v₀, hv₀R⟩ := Subtype.ext hveq
        have h1 : (⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩ : Fin M) = ψ ⟨v₀, hv₀R⟩ := by
          simpa only [RelIso.apply_symm_apply] using congrArg ψ hsub
        have h2 : j.val + 1 = 0 := by simpa [hψ0] using congrArg Fin.val h1
        omega
      · exact hxne (Subtype.ext (hinter x.1 x.2 hxR))
    rcases a with x | i <;> rcases b with y | j
    · simp [f, attachCycleDecompFun]
    · by_cases hxv : x = ⟨v₀, hv₀U⟩
      · subst hxv
        exact hRR ⟨Sum.inl _, (mem_attachRightSet_inl _ _).mpr rfl⟩
          ⟨Sum.inr j, mem_attachRightSet_inr _ j⟩
      · simp only [attachCycle_adj_inl_inr, f, attachCycleDecompFun, Sum.elim_inl, Sum.elim_inr]
        exact ⟨fun hadj ↦ absurd hadj (hno x hxv j), fun h ↦ absurd h.1 hxv⟩
    · by_cases hyv : y = ⟨v₀, hv₀U⟩
      · subst hyv
        exact hRR ⟨Sum.inr i, mem_attachRightSet_inr _ i⟩
          ⟨Sum.inl _, (mem_attachRightSet_inl _ _).mpr rfl⟩
      · simp only [attachCycle_adj_inr_inl, f, attachCycleDecompFun, Sum.elim_inr, Sum.elim_inl]
        exact ⟨fun hadj ↦ absurd hadj.symm (hno y hyv i), fun h ↦ absurd h.1 hyv⟩
    · exact hRR ⟨Sum.inr i, mem_attachRightSet_inr _ i⟩ ⟨Sum.inr j, mem_attachRightSet_inr _ j⟩
  exact ⟨⟨f, g, hfg, hgf⟩, hf_adj⟩

@[simp] theorem attachCycleDecompIso_inl {V : Type*} {G : SimpleGraph V}
    {Uset Rset : Set V} {v₀ : V} (hv₀U : v₀ ∈ Uset) (hv₀R : v₀ ∈ Rset)
    (hcov : ∀ x, x ∈ Uset ∨ x ∈ Rset) (hinter : ∀ x, x ∈ Uset → x ∈ Rset → x = v₀)
    (hedges : ∀ x y, G.Adj x y → (x ∈ Uset ∧ y ∈ Uset) ∨ (x ∈ Rset ∧ y ∈ Rset))
    {M : ℕ} (hM : 3 ≤ M) (ψ : G.induce Rset ≃g cycleGraph M)
    (hψ0 : ψ ⟨v₀, hv₀R⟩ = ⟨0, by omega⟩) (x : ↥Uset) :
    attachCycleDecompIso hv₀U hv₀R hcov hinter hedges hM ψ hψ0 (Sum.inl x) = x.1 := by
  dsimp [attachCycleDecompIso, attachCycleDecompFun]; rfl

@[simp] theorem attachCycleDecompIso_inr {V : Type*} {G : SimpleGraph V}
    {Uset Rset : Set V} {v₀ : V} (hv₀U : v₀ ∈ Uset) (hv₀R : v₀ ∈ Rset)
    (hcov : ∀ x, x ∈ Uset ∨ x ∈ Rset) (hinter : ∀ x, x ∈ Uset → x ∈ Rset → x = v₀)
    (hedges : ∀ x y, G.Adj x y → (x ∈ Uset ∧ y ∈ Uset) ∨ (x ∈ Rset ∧ y ∈ Rset))
    {M : ℕ} (hM : 3 ≤ M) (ψ : G.induce Rset ≃g cycleGraph M)
    (hψ0 : ψ ⟨v₀, hv₀R⟩ = ⟨0, by omega⟩) (i : Fin (M - 1)) :
    attachCycleDecompIso hv₀U hv₀R hcov hinter hedges hM ψ hψ0 (Sum.inr i) =
      (ψ.symm ⟨i.val + 1, by omega⟩).1 := by
  dsimp [attachCycleDecompIso, attachCycleDecompFun]; rfl

/-- Image of the right cycle vertex set under `attachCycleDecompIso`. -/
theorem attachCycleDecompIso_image_right {V : Type*} {G : SimpleGraph V}
    {Uset Rset : Set V} {v₀ : V} (hv₀U : v₀ ∈ Uset) (hv₀R : v₀ ∈ Rset)
    (hcov : ∀ x, x ∈ Uset ∨ x ∈ Rset) (hinter : ∀ x, x ∈ Uset → x ∈ Rset → x = v₀)
    (hedges : ∀ x y, G.Adj x y → (x ∈ Uset ∧ y ∈ Uset) ∨ (x ∈ Rset ∧ y ∈ Rset))
    {M : ℕ} (hM : 3 ≤ M) (ψ : G.induce Rset ≃g cycleGraph M)
    (hψ0 : ψ ⟨v₀, hv₀R⟩ = ⟨0, by omega⟩) :
    attachCycleDecompIso hv₀U hv₀R hcov hinter hedges hM ψ hψ0 ''
        attachRightSet ⟨v₀, hv₀U⟩ (Fin (M - 1)) = Rset := by
  ext y; simp only [mem_image, mem_attachRightSet_iff]
  refine ⟨?_, fun hyR ↦ ?_⟩
  · rintro ⟨a, rfl | ⟨i, rfl⟩, rfl⟩
    · rw [attachCycleDecompIso_inl]; exact hv₀R
    · rw [attachCycleDecompIso_inr]; exact (ψ.symm _).2
  · by_cases hyv : y = v₀
    · exact ⟨Sum.inl ⟨v₀, hv₀U⟩, Or.inl rfl, by rw [attachCycleDecompIso_inl]; exact hyv.symm⟩
    · have hk0 : (ψ ⟨y, hyR⟩).val ≠ 0 := fun h0 ↦ hyv (congrArg Subtype.val
        (ψ.injective ((Fin.ext h0).trans hψ0.symm)))
      refine ⟨Sum.inr ⟨(ψ ⟨y, hyR⟩).val - 1, by omega⟩, Or.inr ⟨_, rfl⟩, ?_⟩
      have hfin : (⟨(ψ ⟨y, hyR⟩).val - 1 + 1, by omega⟩ : Fin M) = ψ ⟨y, hyR⟩ :=
        Fin.ext (by dsimp; omega)
      rw [attachCycleDecompIso_inr, hfin, RelIso.symm_apply_apply]

/-- Embedding of block-cut vertices of `G₀` into `attachCycle G₀ u₀ M` along `Sum.inl`. -/
def liftAttachBlockCut {U : Type*} [Nontrivial U] {G₀ : SimpleGraph U}
    (hG₀ : G₀.Connected) (u₀ : U) {M : ℕ} (hM : 3 ≤ M) :
    G₀.BlockCutVertex → (attachCycle G₀ u₀ M).BlockCutVertex
  | .inl D => .inl ⟨Sum.inl '' D.1,
      (isBlock_attachCycle_iff hG₀ u₀ hM).mpr (Or.inr ⟨D.1, D.2, rfl⟩)⟩
  | .inr c => .inr ⟨Sum.inl c.1,
      (isCutVertex_attachCycle_iff_of_connected hG₀ u₀ hM _).mpr ⟨c.1, rfl, Or.inl c.2⟩⟩

@[simp] theorem liftAttachBlockCut_inl {U : Type*} [Nontrivial U] {G₀ : SimpleGraph U}
    (hG₀ : G₀.Connected) (u₀ : U) {M : ℕ} (hM : 3 ≤ M) (D : G₀.BlockVertex) :
    liftAttachBlockCut hG₀ u₀ hM (.inl D) = .inl ⟨Sum.inl '' D.1,
      (isBlock_attachCycle_iff hG₀ u₀ hM).mpr (Or.inr ⟨D.1, D.2, rfl⟩)⟩ := by rfl

@[simp] theorem liftAttachBlockCut_inr {U : Type*} [Nontrivial U] {G₀ : SimpleGraph U}
    (hG₀ : G₀.Connected) (u₀ : U) {M : ℕ} (hM : 3 ≤ M) (c : G₀.CutVertex) :
    liftAttachBlockCut hG₀ u₀ hM (.inr c) = .inr ⟨Sum.inl c.1,
      (isCutVertex_attachCycle_iff_of_connected hG₀ u₀ hM _).mpr ⟨c.1, rfl, Or.inl c.2⟩⟩ := by rfl

/-- New cut vertex `Sum.inl u₀` created by attaching an `M`-cycle to `G₀` at `u₀`. -/
def attachCycleNewCut {U : Type*} [Nontrivial U] {G₀ : SimpleGraph U}
    (hG₀ : G₀.Connected) (u₀ : U) {M : ℕ} (hM : 3 ≤ M) :
    (attachCycle G₀ u₀ M).CutVertex :=
  ⟨Sum.inl u₀, (isCutVertex_attachCycle_iff_of_connected hG₀ u₀ hM _).mpr ⟨u₀, rfl, Or.inr rfl⟩⟩

@[simp] theorem attachCycleNewCut_coe {U : Type*} [Nontrivial U] {G₀ : SimpleGraph U}
    (hG₀ : G₀.Connected) (u₀ : U) {M : ℕ} (hM : 3 ≤ M) :
    ((attachCycleNewCut hG₀ u₀ hM : (attachCycle G₀ u₀ M).CutVertex) : U ⊕ Fin (M - 1)) =
      Sum.inl u₀ := by rfl

/-- New cycle block `attachRightSet u₀ (Fin (M - 1))` created by `attachCycle G₀ u₀ M`. -/
def attachCycleNewBlock {U : Type*} [Nontrivial U] {G₀ : SimpleGraph U}
    (hG₀ : G₀.Connected) (u₀ : U) {M : ℕ} (hM : 3 ≤ M) :
    (attachCycle G₀ u₀ M).BlockVertex :=
  ⟨attachRightSet u₀ (Fin (M - 1)), (isBlock_attachCycle_iff hG₀ u₀ hM).mpr (Or.inl rfl)⟩

@[simp] theorem attachCycleNewBlock_coe {U : Type*} [Nontrivial U] {G₀ : SimpleGraph U}
    (hG₀ : G₀.Connected) (u₀ : U) {M : ℕ} (hM : 3 ≤ M) :
    ((attachCycleNewBlock hG₀ u₀ hM : (attachCycle G₀ u₀ M).BlockVertex) :
        Set (U ⊕ Fin (M - 1))) =
      attachRightSet u₀ (Fin (M - 1)) := by rfl

/-- `liftAttachBlockCut` is injective. -/
theorem liftAttachBlockCut_injective {U : Type*} [Nontrivial U] {G₀ : SimpleGraph U}
    (hG₀ : G₀.Connected) (u₀ : U) {M : ℕ} (hM : 3 ≤ M) :
    Function.Injective (liftAttachBlockCut hG₀ u₀ hM) := by
  rintro (D₁ | c₁) (D₂ | c₂) h
  · exact congrArg Sum.inl (Subtype.ext
      (Set.image_injective.mpr Sum.inl_injective (Subtype.ext_iff.mp (Sum.inl.inj h))))
  · exact nomatch h
  · exact nomatch h
  · exact congrArg Sum.inr (Subtype.ext (Sum.inl_injective (Subtype.ext_iff.mp (Sum.inr.inj h))))

/-- When `u₀` is not a cut vertex of `G₀`, `liftAttachBlockCut` avoids `attachCycleNewCut`. -/
theorem liftAttachBlockCut_ne_newCut {U : Type*} [Nontrivial U] {G₀ : SimpleGraph U}
    (hG₀ : G₀.Connected) {u₀ : U} (hncut : ¬G₀.IsCutVertex u₀) {M : ℕ} (hM : 3 ≤ M)
    (x : G₀.BlockCutVertex) :
    liftAttachBlockCut hG₀ u₀ hM x ≠ .inr (attachCycleNewCut hG₀ u₀ hM) := by
  rcases x with D | c <;> simp only [liftAttachBlockCut, attachCycleNewCut, ne_eq]
  · exact Sum.inl_ne_inr
  · intro h; exact hncut (Sum.inl_injective (Subtype.ext_iff.mp (Sum.inr.inj h)) ▸ c.2)

/-- `liftAttachBlockCut` never hits the newly attached cycle block `attachCycleNewBlock`. -/
theorem liftAttachBlockCut_ne_newBlock {U : Type*} [Nontrivial U] {G₀ : SimpleGraph U}
    (hG₀ : G₀.Connected) (u₀ : U) {M : ℕ} (hM : 3 ≤ M) (x : G₀.BlockCutVertex) :
    liftAttachBlockCut hG₀ u₀ hM x ≠ .inl (attachCycleNewBlock hG₀ u₀ hM) := by
  rcases x with D | c <;> simp only [liftAttachBlockCut, attachCycleNewBlock, ne_eq]
  · intro h
    have heq : Sum.inl '' D.1 = attachRightSet u₀ (Fin (M - 1)) :=
      Subtype.ext_iff.mp (Sum.inl.inj h)
    have hw : Sum.inr (⟨0, by omega⟩ : Fin (M - 1)) ∈ attachRightSet u₀ (Fin (M - 1)) :=
      mem_attachRightSet_inr u₀ _
    rw [← heq] at hw; simp at hw
  · exact Sum.inr_ne_inl

private lemma liftAttachBlockCut_adj_iff {U : Type*} [Nontrivial U] {G₀ : SimpleGraph U}
    (hG₀ : G₀.Connected) {u₀ : U} (hncut : ¬G₀.IsCutVertex u₀)
    (B_last : G₀.BlockVertex) (huB : u₀ ∈ (B_last : Set U)) {M : ℕ} (hM : 3 ≤ M) :
    (∀ x y, (attachCycle G₀ u₀ M).blockCutGraph.Adj
        (liftAttachBlockCut hG₀ u₀ hM x) (liftAttachBlockCut hG₀ u₀ hM y) ↔
      G₀.blockCutGraph.Adj x y) ∧
    (∀ x, (attachCycle G₀ u₀ M).blockCutGraph.Adj
        (liftAttachBlockCut hG₀ u₀ hM x) (.inr (attachCycleNewCut hG₀ u₀ hM)) ↔
      x = .inl B_last) ∧
    (∀ x, ¬(attachCycle G₀ u₀ M).blockCutGraph.Adj
        (liftAttachBlockCut hG₀ u₀ hM x) (.inl (attachCycleNewBlock hG₀ u₀ hM))) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rcases x with D₁ | c₁ <;> rcases y with D₂ | c₂
    · simp [liftAttachBlockCut, not_blockCutGraph_adj_block_block]
    · simp [liftAttachBlockCut, blockCutGraph_adj_block_cutVertex, Sum.inl_injective.eq_iff]
    · simp [liftAttachBlockCut, blockCutGraph_adj_cutVertex_block, Sum.inl_injective.eq_iff]
    · simp [liftAttachBlockCut, not_blockCutGraph_adj_cutVertex_cutVertex]
  · rcases x with D | c
    · simp only [liftAttachBlockCut, attachCycleNewCut, blockCutGraph_adj_block_cutVertex,
        mem_image, Sum.inl.injEq, exists_eq_right, Sum.inl.injEq]
      refine ⟨fun huD ↦ Subtype.ext (by_contra fun hne ↦
        hncut (D.2.isCutVertex_of_ne B_last.2 hne huD huB)), fun h ↦ h ▸ huB⟩
    · simp [liftAttachBlockCut, attachCycleNewCut, not_blockCutGraph_adj_cutVertex_cutVertex]
  · rcases x with D | c
    · simp [liftAttachBlockCut, attachCycleNewBlock, not_blockCutGraph_adj_block_block]
    · simp only [liftAttachBlockCut, attachCycleNewBlock, blockCutGraph_adj_cutVertex_block,
        mem_attachRightSet_inl]
      exact fun h ↦ hncut (h ▸ c.2)

private noncomputable def attachCycleBlockCutExtendFun {U : Type*} [Nontrivial U]
    {G₀ : SimpleGraph U} (hG₀ : G₀.Connected) (u₀ : U) {M : ℕ} (hM : 3 ≤ M)
    {N : ℕ} (φ₀ : pathGraph N ≃g G₀.blockCutGraph) :
    Fin (N + 2) → (attachCycle G₀ u₀ M).BlockCutVertex := fun i ↦
  if hi : i.val < N then liftAttachBlockCut hG₀ u₀ hM (φ₀ ⟨i.val, hi⟩)
  else if i.val = N then .inr (attachCycleNewCut hG₀ u₀ hM)
  else .inl (attachCycleNewBlock hG₀ u₀ hM)

private lemma attachCycleBlockCutExtendFun_of_lt {U : Type*} [Nontrivial U]
    {G₀ : SimpleGraph U} (hG₀ : G₀.Connected) (u₀ : U) {M : ℕ} (hM : 3 ≤ M)
    {N : ℕ} (φ₀ : pathGraph N ≃g G₀.blockCutGraph) {i : Fin (N + 2)} (hi : i.val < N) :
    attachCycleBlockCutExtendFun hG₀ u₀ hM φ₀ i =
      liftAttachBlockCut hG₀ u₀ hM (φ₀ ⟨i.val, hi⟩) := by
  dsimp [attachCycleBlockCutExtendFun]; exact dite_eq_left hi

private lemma attachCycleBlockCutExtendFun_of_eq {U : Type*} [Nontrivial U]
    {G₀ : SimpleGraph U} (hG₀ : G₀.Connected) (u₀ : U) {M : ℕ} (hM : 3 ≤ M)
    {N : ℕ} (φ₀ : pathGraph N ≃g G₀.blockCutGraph) {i : Fin (N + 2)} (hi : i.val = N) :
    attachCycleBlockCutExtendFun hG₀ u₀ hM φ₀ i =
      .inr (attachCycleNewCut hG₀ u₀ hM) := by
  dsimp [attachCycleBlockCutExtendFun]
  rw [dite_eq_right (by omega), ite_eq_left hi]

private lemma attachCycleBlockCutExtendFun_of_gt {U : Type*} [Nontrivial U]
    {G₀ : SimpleGraph U} (hG₀ : G₀.Connected) (u₀ : U) {M : ℕ} (hM : 3 ≤ M)
    {N : ℕ} (φ₀ : pathGraph N ≃g G₀.blockCutGraph) {i : Fin (N + 2)} (hi : N < i.val) :
    attachCycleBlockCutExtendFun hG₀ u₀ hM φ₀ i =
      .inl (attachCycleNewBlock hG₀ u₀ hM) := by
  dsimp [attachCycleBlockCutExtendFun]
  rw [dite_eq_right (by omega), ite_eq_right (by omega)]

/-- Extend a block-cut path isomorphism `φ₀ : pathGraph N ≃g G₀.blockCutGraph` across a cycle
attachment at a non-cut vertex `u₀` of the terminal block `B_last`. -/
noncomputable def attachCycleBlockCutExtend {U : Type*} [Nontrivial U]
    {G₀ : SimpleGraph U} (hG₀ : G₀.Connected) {u₀ : U} (hncut : ¬G₀.IsCutVertex u₀)
    (B_last : G₀.BlockVertex) (huB : u₀ ∈ (B_last : Set U)) {M : ℕ} (hM : 3 ≤ M)
    {N : ℕ} (hN : 1 ≤ N) (φ₀ : pathGraph N ≃g G₀.blockCutGraph)
    (hlast : φ₀ ⟨N - 1, by omega⟩ = .inl B_last) :
    pathGraph (N + 2) ≃g (attachCycle G₀ u₀ M).blockCutGraph := by
  classical
  let f := attachCycleBlockCutExtendFun hG₀ u₀ hM φ₀
  have hbij : Function.Bijective f := by
    refine ⟨fun i j h ↦ ?_, fun z ↦ ?_⟩
    · dsimp only [f] at h
      rcases lt_trichotomy i.val N with hi | hi | hi <;>
          rcases lt_trichotomy j.val N with hj | hj | hj
      · rw [attachCycleBlockCutExtendFun_of_lt _ _ _ _ hi,
          attachCycleBlockCutExtendFun_of_lt _ _ _ _ hj] at h
        exact Fin.ext (congrArg (Fin.val : Fin N → ℕ)
          (φ₀.injective (liftAttachBlockCut_injective hG₀ u₀ hM h)))
      · rw [attachCycleBlockCutExtendFun_of_lt _ _ _ _ hi,
          attachCycleBlockCutExtendFun_of_eq _ _ _ _ hj] at h
        exact False.elim (liftAttachBlockCut_ne_newCut hG₀ hncut hM _ h)
      · rw [attachCycleBlockCutExtendFun_of_lt _ _ _ _ hi,
          attachCycleBlockCutExtendFun_of_gt _ _ _ _ hj] at h
        exact False.elim (liftAttachBlockCut_ne_newBlock hG₀ u₀ hM _ h)
      · rw [attachCycleBlockCutExtendFun_of_eq _ _ _ _ hi,
          attachCycleBlockCutExtendFun_of_lt _ _ _ _ hj] at h
        exact False.elim (liftAttachBlockCut_ne_newCut hG₀ hncut hM _ h.symm)
      · exact Fin.ext (hi.trans hj.symm)
      · rw [attachCycleBlockCutExtendFun_of_eq _ _ _ _ hi,
          attachCycleBlockCutExtendFun_of_gt _ _ _ _ hj] at h
        exact False.elim (Sum.inr_ne_inl h)
      · rw [attachCycleBlockCutExtendFun_of_gt _ _ _ _ hi,
          attachCycleBlockCutExtendFun_of_lt _ _ _ _ hj] at h
        exact False.elim (liftAttachBlockCut_ne_newBlock hG₀ u₀ hM _ h.symm)
      · rw [attachCycleBlockCutExtendFun_of_gt _ _ _ _ hi,
          attachCycleBlockCutExtendFun_of_eq _ _ _ _ hj] at h
        exact False.elim (Sum.inl_ne_inr h)
      · exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
    · dsimp only [f]
      rcases z with C | a
      · rcases (isBlock_attachCycle_iff hG₀ u₀ hM).mp C.2 with hR | ⟨D, hD, hCD⟩
        · refine ⟨⟨N + 1, by omega⟩, ?_⟩
          rw [attachCycleBlockCutExtendFun_of_gt (i := ⟨N + 1, by omega⟩)
            hG₀ u₀ hM φ₀ (Nat.lt_succ_self N)]
          exact congrArg Sum.inl (Subtype.ext hR.symm)
        · let j := φ₀.symm (.inl ⟨D, hD⟩)
          refine ⟨⟨j.val, by omega⟩, ?_⟩
          rw [attachCycleBlockCutExtendFun_of_lt (i := ⟨j.val, by omega⟩) hG₀ u₀ hM φ₀ j.isLt,
            Fin.eta, RelIso.apply_symm_apply]
          exact congrArg Sum.inl (Subtype.ext hCD.symm)
      · obtain ⟨x, hx, hxc | hxu⟩ :=
          (isCutVertex_attachCycle_iff_of_connected hG₀ u₀ hM a.1).mp a.2
        · let j := φ₀.symm (.inr ⟨x, hxc⟩)
          refine ⟨⟨j.val, by omega⟩, ?_⟩
          rw [attachCycleBlockCutExtendFun_of_lt (i := ⟨j.val, by omega⟩) hG₀ u₀ hM φ₀ j.isLt,
            Fin.eta, RelIso.apply_symm_apply]
          exact congrArg Sum.inr (Subtype.ext hx.symm)
        · refine ⟨⟨N, by omega⟩, ?_⟩
          rw [attachCycleBlockCutExtendFun_of_eq (i := ⟨N, by omega⟩) hG₀ u₀ hM φ₀ rfl]
          exact congrArg Sum.inr (Subtype.ext (hx.trans (congrArg Sum.inl hxu)).symm)
  have hadj := liftAttachBlockCut_adj_iff hG₀ hncut B_last huB hM
  refine ⟨Equiv.ofBijective f hbij, fun {i j} ↦ ?_⟩
  change (attachCycle G₀ u₀ M).blockCutGraph.Adj (f i) (f j) ↔ (pathGraph (N + 2)).Adj i j
  dsimp [f]
  rcases lt_trichotomy i.val N with hi | hi | hi <;>
      rcases lt_trichotomy j.val N with hj | hj | hj
  · rw [attachCycleBlockCutExtendFun_of_lt _ _ _ _ hi,
      attachCycleBlockCutExtendFun_of_lt _ _ _ _ hj,
      hadj.1, φ₀.map_adj_iff, pathGraph_adj, pathGraph_adj]
  · rw [attachCycleBlockCutExtendFun_of_lt _ _ _ _ hi,
      attachCycleBlockCutExtendFun_of_eq _ _ _ _ hj,
      hadj.2.1, ← hlast, φ₀.injective.eq_iff, pathGraph_adj, Fin.ext_iff]; dsimp; omega
  · rw [attachCycleBlockCutExtendFun_of_lt _ _ _ _ hi,
      attachCycleBlockCutExtendFun_of_gt _ _ _ _ hj,
      iff_false_intro (hadj.2.2 _)]
    simp [pathGraph_adj]; omega
  · rw [attachCycleBlockCutExtendFun_of_eq _ _ _ _ hi,
      attachCycleBlockCutExtendFun_of_lt _ _ _ _ hj,
      adj_comm, hadj.2.1, ← hlast, φ₀.injective.eq_iff, pathGraph_adj, Fin.ext_iff]; dsimp; omega
  · rw [attachCycleBlockCutExtendFun_of_eq _ _ _ _ hi,
      attachCycleBlockCutExtendFun_of_eq _ _ _ _ hj]
    simp [pathGraph_adj]; omega
  · rw [attachCycleBlockCutExtendFun_of_eq _ _ _ _ hi,
      attachCycleBlockCutExtendFun_of_gt _ _ _ _ hj]
    simp [attachCycleNewCut, attachCycleNewBlock, blockCutGraph_adj_cutVertex_block,
      mem_attachRightSet_inl, pathGraph_adj]; omega
  · rw [attachCycleBlockCutExtendFun_of_gt _ _ _ _ hi,
      attachCycleBlockCutExtendFun_of_lt _ _ _ _ hj,
      adj_comm, iff_false_intro (hadj.2.2 _)]
    simp [pathGraph_adj]; omega
  · rw [attachCycleBlockCutExtendFun_of_gt _ _ _ _ hi,
      attachCycleBlockCutExtendFun_of_eq _ _ _ _ hj]
    simp [attachCycleNewCut, attachCycleNewBlock, blockCutGraph_adj_block_cutVertex,
      mem_attachRightSet_inl, pathGraph_adj]; omega
  · rw [attachCycleBlockCutExtendFun_of_gt _ _ _ _ hi,
      attachCycleBlockCutExtendFun_of_gt _ _ _ _ hj]
    have hiLt := i.isLt; have hjLt := j.isLt
    simp [pathGraph_adj]; omega

/-- Evaluation of `attachCycleBlockCutExtend` on indices `< N`. -/
theorem attachCycleBlockCutExtend_apply_lt {U : Type*} [Nontrivial U]
    {G₀ : SimpleGraph U} (hG₀ : G₀.Connected) {u₀ : U} (hncut : ¬G₀.IsCutVertex u₀)
    (B_last : G₀.BlockVertex) (huB : u₀ ∈ (B_last : Set U)) {M : ℕ} (hM : 3 ≤ M)
    {N : ℕ} (hN : 1 ≤ N) (φ₀ : pathGraph N ≃g G₀.blockCutGraph)
    (hlast : φ₀ ⟨N - 1, by omega⟩ = .inl B_last) (j : Fin N) :
    attachCycleBlockCutExtend hG₀ hncut B_last huB hM hN φ₀ hlast ⟨j.val, by omega⟩ =
      liftAttachBlockCut hG₀ u₀ hM (φ₀ j) := by
  dsimp [attachCycleBlockCutExtend]
  exact attachCycleBlockCutExtendFun_of_lt (i := ⟨j.val, by omega⟩) hG₀ u₀ hM φ₀ j.isLt

/-- Evaluation of `attachCycleBlockCutExtend` at the new cut-vertex index `N`. -/
theorem attachCycleBlockCutExtend_apply_cut {U : Type*} [Nontrivial U]
    {G₀ : SimpleGraph U} (hG₀ : G₀.Connected) {u₀ : U} (hncut : ¬G₀.IsCutVertex u₀)
    (B_last : G₀.BlockVertex) (huB : u₀ ∈ (B_last : Set U)) {M : ℕ} (hM : 3 ≤ M)
    {N : ℕ} (hN : 1 ≤ N) (φ₀ : pathGraph N ≃g G₀.blockCutGraph)
    (hlast : φ₀ ⟨N - 1, by omega⟩ = .inl B_last) :
    attachCycleBlockCutExtend hG₀ hncut B_last huB hM hN φ₀ hlast ⟨N, by omega⟩ =
      .inr (attachCycleNewCut hG₀ u₀ hM) := by
  dsimp [attachCycleBlockCutExtend]
  exact attachCycleBlockCutExtendFun_of_eq (i := ⟨N, by omega⟩) hG₀ u₀ hM φ₀ rfl

/-- Evaluation of `attachCycleBlockCutExtend` at the new block index `N + 1`. -/
theorem attachCycleBlockCutExtend_apply_blk {U : Type*} [Nontrivial U]
    {G₀ : SimpleGraph U} (hG₀ : G₀.Connected) {u₀ : U} (hncut : ¬G₀.IsCutVertex u₀)
    (B_last : G₀.BlockVertex) (huB : u₀ ∈ (B_last : Set U)) {M : ℕ} (hM : 3 ≤ M)
    {N : ℕ} (hN : 1 ≤ N) (φ₀ : pathGraph N ≃g G₀.blockCutGraph)
    (hlast : φ₀ ⟨N - 1, by omega⟩ = .inl B_last) :
    attachCycleBlockCutExtend hG₀ hncut B_last huB hM hN φ₀ hlast ⟨N + 1, by omega⟩ =
      .inl (attachCycleNewBlock hG₀ u₀ hM) := by
  dsimp [attachCycleBlockCutExtend]
  exact attachCycleBlockCutExtendFun_of_gt (i := ⟨N + 1, by omega⟩)
    hG₀ u₀ hM φ₀ (Nat.lt_succ_self N)

/-- Restrict a block-cut path isomorphism
`φ₁ : pathGraph (N + 2) ≃g (attachCycle G₀ u₀ M).blockCutGraph` that terminates at
`attachCycleNewCut` and `attachCycleNewBlock` back to `G₀.blockCutGraph`. -/
noncomputable def attachCycleBlockCutRestrict {U : Type*} [Nontrivial U]
    {G₀ : SimpleGraph U} (hG₀ : G₀.Connected) {u₀ : U} (hncut : ¬G₀.IsCutVertex u₀)
    (B_last : G₀.BlockVertex) (huB : u₀ ∈ (B_last : Set U)) {M : ℕ} (hM : 3 ≤ M) {N : ℕ}
    (φ₁ : pathGraph (N + 2) ≃g (attachCycle G₀ u₀ M).blockCutGraph)
    (hcut : φ₁ ⟨N, by omega⟩ = .inr (attachCycleNewCut hG₀ u₀ hM))
    (hblk : φ₁ ⟨N + 1, by omega⟩ = .inl (attachCycleNewBlock hG₀ u₀ hM)) :
    pathGraph N ≃g G₀.blockCutGraph := by
  have hlt : ∀ x : G₀.BlockCutVertex, (φ₁.symm (liftAttachBlockCut hG₀ u₀ hM x)).val < N :=
    fun x ↦ by
      have h1 : φ₁.symm (liftAttachBlockCut hG₀ u₀ hM x) ≠ ⟨N, by omega⟩ := fun heq ↦
        liftAttachBlockCut_ne_newCut hG₀ hncut hM x
          ((RelIso.apply_symm_apply φ₁ _).symm.trans ((congrArg φ₁ heq).trans hcut))
      have h2 : φ₁.symm (liftAttachBlockCut hG₀ u₀ hM x) ≠ ⟨N + 1, by omega⟩ := fun heq ↦
        liftAttachBlockCut_ne_newBlock hG₀ u₀ hM x
          ((RelIso.apply_symm_apply φ₁ _).symm.trans ((congrArg φ₁ heq).trans hblk))
      have hlt' := (φ₁.symm (liftAttachBlockCut hG₀ u₀ hM x)).isLt
      have hne1 : (φ₁.symm (liftAttachBlockCut hG₀ u₀ hM x)).val ≠ N := fun e ↦ h1 (Fin.ext e)
      have hne2 : (φ₁.symm (liftAttachBlockCut hG₀ u₀ hM x)).val ≠ N + 1 := fun e ↦ h2 (Fin.ext e)
      omega
  let g : G₀.BlockCutVertex → Fin N := fun x ↦
    ⟨(φ₁.symm (liftAttachBlockCut hG₀ u₀ hM x)).val, hlt x⟩
  have hbij : Function.Bijective g := by
    refine ⟨fun x y h ↦ liftAttachBlockCut_injective hG₀ u₀ hM (φ₁.symm.injective
      (Fin.ext (congrArg (Fin.val : Fin N → ℕ) h))), fun i ↦ ?_⟩
    rcases hφ : φ₁ ⟨i.val, by omega⟩ with C | a
    · have hCne : C.1 ≠ attachRightSet u₀ (Fin (M - 1)) := fun hCeq ↦ by
        have hEq : φ₁ ⟨i.val, by omega⟩ = .inl (attachCycleNewBlock hG₀ u₀ hM) :=
          hφ.trans (congrArg Sum.inl (Subtype.ext hCeq))
        have hidx := congrArg Fin.val (φ₁.injective (hEq.trans hblk.symm))
        dsimp at hidx; omega
      obtain ⟨D, hD, hCD⟩ := ((isBlock_attachCycle_iff hG₀ u₀ hM).mp C.2).resolve_left hCne
      refine ⟨.inl ⟨D, hD⟩, Fin.ext ?_⟩
      have heq : liftAttachBlockCut hG₀ u₀ hM (.inl ⟨D, hD⟩) = φ₁ ⟨i.val, by omega⟩ :=
        (congrArg Sum.inl (Subtype.ext hCD.symm)).trans hφ.symm
      simp [g, heq]
    · have hane : a.1 ≠ Sum.inl u₀ := fun haeq ↦ by
        have hEq : φ₁ ⟨i.val, by omega⟩ = .inr (attachCycleNewCut hG₀ u₀ hM) :=
          hφ.trans (congrArg Sum.inr (Subtype.ext haeq))
        have hidx := congrArg Fin.val (φ₁.injective (hEq.trans hcut.symm))
        dsimp at hidx; omega
      obtain ⟨x, hax, hxC | rfl⟩ :=
          (isCutVertex_attachCycle_iff_of_connected hG₀ u₀ hM a.1).mp a.2
      · refine ⟨.inr ⟨x, hxC⟩, Fin.ext ?_⟩
        have heq : liftAttachBlockCut hG₀ u₀ hM (.inr ⟨x, hxC⟩) = φ₁ ⟨i.val, by omega⟩ :=
          (congrArg Sum.inr (Subtype.ext hax.symm)).trans hφ.symm
        simp [g, heq]
      · exact False.elim (hane hax)
  have hadj := (liftAttachBlockCut_adj_iff hG₀ hncut B_last huB hM).1
  let eBij := Equiv.ofBijective g hbij
  exact (⟨eBij, fun {x y} ↦ by
    change (pathGraph N).Adj (g x) (g y) ↔ G₀.blockCutGraph.Adj x y
    rw [← hadj x y, ← φ₁.symm.map_adj_iff, pathGraph_adj, pathGraph_adj]⟩ :
      G₀.blockCutGraph ≃g pathGraph N).symm

/-- Specification of `attachCycleBlockCutRestrict` via `liftAttachBlockCut`. -/
theorem attachCycleBlockCutRestrict_spec {U : Type*} [Nontrivial U]
    {G₀ : SimpleGraph U} (hG₀ : G₀.Connected) {u₀ : U} (hncut : ¬G₀.IsCutVertex u₀)
    (B_last : G₀.BlockVertex) (huB : u₀ ∈ (B_last : Set U)) {M : ℕ} (hM : 3 ≤ M) {N : ℕ}
    (φ₁ : pathGraph (N + 2) ≃g (attachCycle G₀ u₀ M).blockCutGraph)
    (hcut : φ₁ ⟨N, by omega⟩ = .inr (attachCycleNewCut hG₀ u₀ hM))
    (hblk : φ₁ ⟨N + 1, by omega⟩ = .inl (attachCycleNewBlock hG₀ u₀ hM)) (i : Fin N) :
    liftAttachBlockCut hG₀ u₀ hM
        (attachCycleBlockCutRestrict hG₀ hncut B_last huB hM φ₁ hcut hblk i) =
      φ₁ ⟨i.val, by omega⟩ := by
  let φ₀ := attachCycleBlockCutRestrict hG₀ hncut B_last huB hM φ₁ hcut hblk
  have hgx : (φ₁.symm (liftAttachBlockCut hG₀ u₀ hM (φ₀ i))).val = i.val :=
    congrArg Fin.val (φ₀.symm.apply_symm_apply i)
  exact (RelIso.apply_symm_apply φ₁ _).symm.trans (congrArg φ₁ (Fin.ext hgx))

/-- Induced subgraph isomorphism lifting `G₀.induce D` into
`(attachCycle G₀ u₀ M).induce (Sum.inl '' D)`. -/
def attachCycleInlInduceIso {U : Type*} (G₀ : SimpleGraph U) (u₀ : U) (M : ℕ)
    (D : Set U) : G₀.induce D ≃g (attachCycle G₀ u₀ M).induce (Sum.inl '' D) :=
  (attachCycle_def G₀ u₀ M).symm ▸ attachGraphInlInduceIso G₀ u₀ _ (pathGraph (M - 1)) D

/-- Congruence isomorphism `pathGraph a ≃g pathGraph b` induced by an equality `a = b`. -/
def pathGraphCongr {a b : ℕ} (h : a = b) : pathGraph a ≃g pathGraph b where
  toEquiv := finCongr h; map_rel_iff' := by simp [pathGraph_adj]

@[simp] theorem pathGraphCongr_apply {a b : ℕ} (h : a = b) (i : Fin a) :
    pathGraphCongr h i = finCongr h i := by rfl

end AttachDecomp

end SimpleGraph
