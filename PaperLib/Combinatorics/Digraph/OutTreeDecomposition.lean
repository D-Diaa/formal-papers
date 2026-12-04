/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Digraph.OutSubtree
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Node-Weighted Out-Tree Partition and Cover Decompositions

Under standard Lean axioms, this module proves two foundational node-weighted decomposition
theorems for finite rooted out-subtrees (`PaperLib.Digraph.OutSubtree`):

1. **Bateni–Hajiaghayi–Liaghat rooted out-tree partition (`exists_bhl_partition`)**: for any
   `T : OutSubtree D r`, nonnegative vertex weights `c : V → ℝ` bounded singly by `B`, and
   `0 < θ ≤ B` with `B + θ < T.weight c`, `T.verts` partitions into a root out-subtree `T₀` with
   `θ / 2 ≤ T₀.weight c ≤ B + θ` and disjoint vertex pieces `(v_i, X_i)` each satisfying
   `θ / 2 ≤ ∑ x ∈ X_i, c x`, `∑ x ∈ X_i.erase v_i, c x ≤ θ`, and spanning an `OutSubtree D v_i`
   on `insert v_i X_i`.
2. **Kuo–Lin–Tsai induced out-subtree cover (`exists_outSubtree_cover_card_le`)**: for any
   `T : OutSubtree D r`, nonnegative vertex weights `c : V → ℝ`, and `0 < m ≤ T.weight c`, `T` is
   covered by at most `5 * ⌊T.weight c / m⌋₊` induced out-subtrees `(r_i, T_i)` each satisfying
   `T_i.weight c ≤ m + c r_i`.

## Main definitions

* `PaperLib.Digraph.BHLSubtreePiece`: bounded-cost partition piece `(anchor, piece)` in a
  Bateni–Hajiaghayi–Liaghat partition.
* `PaperLib.Digraph.InducedOutSubtree`: induced out-subtree component `(root, tree)` in a
  Kuo–Lin–Tsai cover.

## Main results

* `PaperLib.Digraph.exists_bhl_partition`: Bateni–Hajiaghayi–Liaghat bounded-cost partition.
* `PaperLib.Digraph.exists_outSubtree_cover_card_le`: Kuo–Lin–Tsai `5 * ⌊T.weight c / m⌋₊` induced
  out-subtree cover.

## References

* T.-W. Kuo, K. C.-J. Lin, and M.-J. Tsai, *Maximizing submodular set function with connectivity
  constraint: Theory and application to networks*, IEEE/ACM Transactions on Networking **23**
  (2015), 533–546, doi:10.1109/TNET.2014.2303477.
* M. Bateni, M. T. Hajiaghayi, and V. Liaghat, *Improved approximation algorithms for (budgeted)
  node-weighted Steiner problems*, SIAM Journal on Computing **47** (2018), 1275–1293,
  doi:10.1137/15M103000X.

## Tags

digraph, out-tree, tree partition, tree cover, node-weighted Steiner problems
-/

public section

namespace PaperLib.Digraph

section BHLPartition

variable {V : Type*}

/-- A piece `(v, X)` in a Bateni–Hajiaghayi–Liaghat partition of `T`: `X ⊆ T.verts` has weight at
least `θ / 2`, `X.erase v` has weight at most `θ`, and `insert v X` spans an out-subtree of `T`
rooted at `v ∈ T.verts`. -/
structure BHLSubtreePiece {D : _root_.Digraph V} {r : V} [DecidableEq V] (T : OutSubtree D r)
    (c : V → ℝ) (θ : ℝ) where
  /-- Anchor vertex in `T.verts` serving as root of the local out-subtree. -/
  anchor : V
  /-- Disjoint vertex set assigned to this piece. -/
  piece : Finset V
  /-- Anchor lies in `T.verts`. -/
  anchor_mem : anchor ∈ T.verts
  /-- Piece lies in `T.verts`. -/
  piece_subset : piece ⊆ T.verts
  /-- Piece has weight at least `θ / 2`. -/
  half_theta_le : θ / 2 ≤ ∑ x ∈ piece, c x
  /-- Non-anchor vertices of `piece` have total weight at most `θ`. -/
  erase_le_theta : ∑ x ∈ piece.erase anchor, c x ≤ θ
  /-- `insert anchor piece` spans an out-subtree of `T` rooted at `anchor`. -/
  exists_subtree : ∃ S : OutSubtree D anchor, S.verts = insert anchor piece ∧ S.graph ≤ T.graph

private lemma exists_subset_sum_between {ι : Type*} {I : Finset ι} {w : ι → ℝ} {θ : ℝ}
    (hθ_pos : 0 < θ) (hw_le : ∀ i ∈ I, w i ≤ θ / 2) (hsum : θ < ∑ i ∈ I, w i) :
    ∃ C ⊆ I, θ / 2 < ∑ i ∈ C, w i ∧ ∑ i ∈ C, w i ≤ θ := by
  classical
  induction I using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty] at hsum
    linarith
  | cons a s ha ih =>
    rw [Finset.cons_eq_insert] at hw_le hsum ⊢
    by_cases hs : θ < ∑ i ∈ s, w i
    · obtain ⟨C, hCs, hgt, hle⟩ := ih (fun i hi ↦ hw_le i (Finset.mem_insert_of_mem hi)) hs
      exact ⟨C, hCs.trans (Finset.subset_insert a s), hgt, hle⟩
    · push Not at hs
      by_cases hs_half : θ / 2 < ∑ i ∈ s, w i
      · exact ⟨s, Finset.subset_insert a s, hs_half, hs⟩
      · push Not at hs_half
        rw [Finset.sum_insert ha] at hsum
        have ha_le := hw_le a (Finset.mem_insert_self a s)
        refine ⟨insert a s, Finset.Subset.rfl, ?_, ?_⟩
        · rw [Finset.sum_insert ha]
          linarith
        · rw [Finset.sum_insert ha]
          linarith

private lemma peel_step [DecidableEq V] {D : _root_.Digraph V} {r : V} (R : OutSubtree D r)
    {c : V → ℝ} {B θ : ℝ} (hc_nonneg : ∀ v ∈ R.verts, 0 ≤ c v)
    (hc_le_B : ∀ v ∈ R.verts, c v ≤ B) (hθ_pos : 0 < θ)
    (hheavy : B + θ < R.weight c) :
    ∃ (v : V) (X : Finset V) (R' : OutSubtree D r),
      v ∈ R.verts ∧
      X.Nonempty ∧
      X ⊆ R.verts ∧
      r ∉ X ∧
      R'.verts = R.verts \ X ∧
      R'.graph ≤ R.graph ∧
      θ / 2 < ∑ x ∈ X, c x ∧
      ∑ x ∈ X.erase v, c x ≤ θ ∧
      (∃ S : OutSubtree D v, S.verts = insert v X ∧ S.graph ≤ R.graph) ∧
      (θ < ∑ x ∈ X, c x → v ∈ X ∧ X = R.descendants v ∧ v ≠ r ∧
        ∃ p ∈ R'.verts, R.graph.Adj p v) := by
  let Hset : Finset V := R.verts.filter fun v ↦ θ / 2 < ∑ x ∈ R.descendants v, c x
  have hrH : r ∈ Hset := by
    rw [Finset.mem_filter, R.descendants_root]
    refine ⟨R.root_mem, ?_⟩
    have hB0 : 0 ≤ B := (hc_nonneg r R.root_mem).trans (hc_le_B r R.root_mem)
    have hwt : R.weight c = ∑ x ∈ R.verts, c x := by rfl
    linarith
  obtain ⟨v, hvH, hvmin⟩ := Hset.exists_min_image (fun w ↦ (R.descendants w).card) ⟨r, hrH⟩
  obtain ⟨hvR, hv_gt⟩ := Finset.mem_filter.mp hvH
  have hchild_le : ∀ u ∈ R.children v, ∑ x ∈ R.descendants u, c x ≤ θ / 2 := by
    intro u hu
    have hvu : R.graph.Adj v u := (R.mem_children_iff).mp hu
    by_contra hgt
    push Not at hgt
    have huH : u ∈ Hset := Finset.mem_filter.mpr ⟨(R.edge_mem hvu).2, hgt⟩
    exact Nat.not_lt.mpr (hvmin u huH) (R.card_descendants_lt_of_adj hvu)
  have herase_sum :
      ∑ x ∈ (R.descendants v).erase v, c x =
        ∑ u ∈ R.children v, ∑ x ∈ R.descendants u, c x := by
    rw [R.descendants_erase_eq_biUnion_children v, Finset.sum_biUnion]
    intro u₁ hu₁ u₂ hu₂ hne
    exact R.disjoint_descendants_children ((R.mem_children_iff).mp hu₁)
      ((R.mem_children_iff).mp hu₂) hne
  by_cases hcase : ∑ x ∈ (R.descendants v).erase v, c x ≤ θ
  · have hvr : v ≠ r := by
      intro hveq
      have hcase_r : ∑ x ∈ (R.descendants r).erase r, c x ≤ θ := hveq ▸ hcase
      have hsplit : ∑ x ∈ (R.descendants r).erase r, c x + c r = R.weight c := by
        rw [R.descendants_root]
        exact Finset.sum_erase_add _ _ R.root_mem
      have hcr : c r ≤ B := hc_le_B r R.root_mem
      linarith
    let X := R.descendants v
    have hrX : r ∉ X := R.root_notMem_descendants_of_ne hvr
    let R' := R.removeUpward X hrX (fun _ _ hx hxy ↦ R.descendants_upward hx hxy)
    obtain ⟨p, hpv, _⟩ := R.in_unique hvR hvr
    have hpR : p ∈ R.verts := (R.edge_mem hpv).1
    have hpX : p ∉ X := R.parent_notMem_descendants hpv
    have hvX : v ∈ X := R.self_mem_descendants hvR
    refine ⟨v, X, R', hvR, ⟨v, hvX⟩, R.descendants_subset_verts v, hrX,
      R.removeUpward_verts X hrX _,
      fun x y h ↦ ((R.removeUpward_graph_adj X hrX _ x y).mp h).2.2,
      hv_gt, hcase, ?_, ?_⟩
    · exact ⟨R.subtreeAt hvR, by rw [R.subtreeAt_verts, Finset.insert_eq_of_mem hvX],
        fun x y h ↦ ((R.subtreeAt_graph_adj hvR x y).mp h).2.2⟩
    · intro _
      refine ⟨hvX, rfl, hvr, p, ?_, hpv⟩
      rw [R.removeUpward_verts]
      exact Finset.mem_sdiff.mpr ⟨hpR, hpX⟩
  · push Not at hcase
    rw [herase_sum] at hcase
    obtain ⟨C₁, hC₁, hC₁_gt, hC₁_le⟩ := exists_subset_sum_between hθ_pos hchild_le hcase
    let X := C₁.biUnion R.descendants
    have hsum_X : ∑ x ∈ X, c x = ∑ u ∈ C₁, ∑ x ∈ R.descendants u, c x := by
      refine Finset.sum_biUnion fun u₁ hu₁ u₂ hu₂ hne ↦ ?_
      exact R.disjoint_descendants_children ((R.mem_children_iff).mp (hC₁ hu₁))
        ((R.mem_children_iff).mp (hC₁ hu₂)) hne
    have hX_gt : θ / 2 < ∑ x ∈ X, c x := hsum_X ▸ hC₁_gt
    have hX_le : ∑ x ∈ X, c x ≤ θ := hsum_X ▸ hC₁_le
    have hX_ne : X.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hX_gt
      linarith
    have hv_notX : v ∉ X := by
      intro hvX
      obtain ⟨u, huC₁, hvu_desc⟩ := Finset.mem_biUnion.mp hvX
      exact R.parent_notMem_descendants ((R.mem_children_iff).mp (hC₁ huC₁)) hvu_desc
    have hrX : r ∉ X := by
      intro hr_in
      obtain ⟨u, huC₁, hru⟩ := Finset.mem_biUnion.mp hr_in
      have hvu : R.graph.Adj v u := (R.mem_children_iff).mp (hC₁ huC₁)
      exact R.root_notMem_descendants_of_ne (fun h ↦ R.no_in_root (h ▸ hvu)) hru
    have hupX : ∀ ⦃x y : V⦄, x ∈ X → R.graph.Adj x y → y ∈ X := by
      intro x y hx hxy
      obtain ⟨u, huC₁, hxu⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨u, huC₁, R.descendants_upward hxu hxy⟩
    let R' := R.removeUpward X hrX hupX
    have hX_sub : X ⊆ R.verts :=
      Finset.biUnion_subset.mpr fun u _ ↦ R.descendants_subset_verts u
    refine ⟨v, X, R', hvR, hX_ne, hX_sub, hrX, R.removeUpward_verts X hrX hupX,
      fun x y h ↦ ((R.removeUpward_graph_adj X hrX hupX x y).mp h).2.2,
      hX_gt, by rwa [Finset.erase_eq_of_notMem hv_notX],
      ⟨R.childBundle hvR C₁ hC₁, R.childBundle_verts hvR C₁ hC₁,
        fun x y h ↦ ((R.childBundle_graph_adj hvR C₁ hC₁ x y).mp h).2.2⟩,
      fun hgt_theta ↦ absurd hgt_theta (not_lt.mpr hX_le)⟩

/-- **Bateni–Hajiaghayi–Liaghat Rooted Out-Tree Partition**: if `T : OutSubtree D r` has
nonnegative vertex weights `c v ≤ B` and `0 < θ ≤ B` with `B + θ < T.weight c`, then `T.verts`
partitions into a root out-subtree `T₀ : OutSubtree D r` (`θ / 2 ≤ T₀.weight c ≤ B + θ`) and a
list `L` of `BHLSubtreePiece`s whose vertex sets `T₀.verts :: L.map (·.piece)` are pairwise
disjoint and cover `T.verts`. -/
theorem exists_bhl_partition [DecidableEq V] {D : _root_.Digraph V} {r : V} (T : OutSubtree D r)
    {c : V → ℝ} {B θ : ℝ} (hc_nonneg : ∀ v ∈ T.verts, 0 ≤ c v)
    (hc_le_B : ∀ v ∈ T.verts, c v ≤ B) (hθ_pos : 0 < θ) (hθ_le_B : θ ≤ B)
    (hheavy : B + θ < T.weight c) :
    ∃ (T₀ : OutSubtree D r) (L : List (BHLSubtreePiece T c θ)),
      T₀.verts ⊆ T.verts ∧
      T₀.graph ≤ T.graph ∧
      θ / 2 ≤ T₀.weight c ∧
      T₀.weight c ≤ B + θ ∧
      (T₀.verts :: L.map BHLSubtreePiece.piece).Pairwise Disjoint ∧
      (L.foldr (fun P acc ↦ P.piece ∪ acc) T₀.verts) = T.verts := by
  suffices hrec : ∀ (k : ℕ) (R : OutSubtree D r),
      R.verts.card ≤ k → R.verts ⊆ T.verts → R.graph ≤ T.graph →
      B + θ < R.weight c →
      ∃ (T₀ : OutSubtree D r) (L : List (BHLSubtreePiece T c θ)),
        T₀.verts ⊆ R.verts ∧
        T₀.graph ≤ R.graph ∧
        θ / 2 ≤ T₀.weight c ∧
        T₀.weight c ≤ B + θ ∧
        (T₀.verts :: L.map BHLSubtreePiece.piece).Pairwise Disjoint ∧
        (L.foldr (fun P acc ↦ P.piece ∪ acc) T₀.verts) = R.verts by
    obtain ⟨T₀, L, hsub, hgle, hlo, hhi, hdisj, hunion⟩ :=
      hrec T.verts.card T le_rfl Finset.Subset.rfl le_rfl hheavy
    exact ⟨T₀, L, hsub, hgle, hlo, hhi, hdisj, hunion⟩
  intro k
  induction k with
  | zero =>
    intro R hk
    exact absurd (R.verts.card_pos.mpr ⟨r, R.root_mem⟩) (by omega)
  | succ m ih =>
    intro R hk hRT hRgraph hRheavy
    have hcR_nn : ∀ v ∈ R.verts, 0 ≤ c v := fun v hv ↦ hc_nonneg v (hRT hv)
    have hcR_B : ∀ v ∈ R.verts, c v ≤ B := fun v hv ↦ hc_le_B v (hRT hv)
    obtain ⟨v, X, R', hvR, hXne, hXR, _, hR'verts, hR'graph, hX_gt, hX_erase,
      ⟨Sv, hSv_verts, hSv_graph⟩, hcaseA⟩ :=
      peel_step R hcR_nn hcR_B hθ_pos hRheavy
    have hcard_lt : R'.verts.card ≤ m := by
      have hlt : R'.verts.card < R.verts.card := by
        rw [hR'verts]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hXR hXne)
      omega
    have hdisj_R'_X : Disjoint R'.verts X := by
      rw [hR'verts]
      exact Finset.disjoint_left.mpr fun _ hx hy ↦ (Finset.mem_sdiff.mp hx).2 hy
    have hunion_R'_X : X ∪ R'.verts = R.verts := by
      rw [hR'verts, Finset.union_comm, Finset.sdiff_union_of_subset hXR]
    have hw_split : R.weight c = R'.weight c + ∑ x ∈ X, c x := by
      have hwR : R.weight c = ∑ x ∈ R.verts, c x := by rfl
      have hwR' : R'.weight c = ∑ x ∈ R'.verts, c x := by rfl
      rw [hwR, hwR', ← hunion_R'_X, Finset.sum_union hdisj_R'_X.symm, add_comm]
    by_cases hR'_heavy : B + θ < R'.weight c
    · obtain ⟨T₀, L', hT₀_sub, hT₀_gle, hT₀_lo, hT₀_hi, hdisj', hunion'⟩ :=
        ih R' hcard_lt (hR'verts ▸ Finset.sdiff_subset.trans hRT)
          (hR'graph.trans hRgraph) hR'_heavy
      let P₀ : BHLSubtreePiece T c θ := {
        anchor := v
        piece := X
        anchor_mem := hRT hvR
        piece_subset := hXR.trans hRT
        half_theta_le := hX_gt.le
        erase_le_theta := hX_erase
        exists_subtree := ⟨Sv, hSv_verts, hSv_graph.trans hRgraph⟩
      }
      have hX_disj_all :
          ∀ Q ∈ T₀.verts :: L'.map BHLSubtreePiece.piece, Disjoint P₀.piece Q := by
        intro Q hQ
        have hQ_sub : Q ⊆ R'.verts := by
          rcases List.mem_cons.mp hQ with rfl | hQL'
          · exact hT₀_sub
          · obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hQL'
            rw [← hunion']
            have hmem : ∀ (zs : List (BHLSubtreePiece T c θ)), P ∈ zs →
                P.piece ⊆ zs.foldr (fun P acc ↦ P.piece ∪ acc) T₀.verts := by
              intro zs hzs
              induction zs with
              | nil => simp at hzs
              | cons z zs' ihz =>
                rcases List.mem_cons.mp hzs with rfl | hzs'
                · exact Finset.subset_union_left
                · exact (ihz hzs').trans Finset.subset_union_right
            exact hmem L' hP
        exact Disjoint.mono_right hQ_sub hdisj_R'_X.symm
      have hpair_new : (T₀.verts :: (P₀ :: L').map BHLSubtreePiece.piece).Pairwise Disjoint := by
        rcases hdisj' with _ | ⟨hd_T₀, hd_L'⟩
        rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun Q hQ ↦ ?_, List.pairwise_cons.mpr ⟨fun Q hQ ↦ hX_disj_all Q
          (List.mem_cons_of_mem _ hQ), hd_L'⟩⟩
        rcases List.mem_cons.mp hQ with rfl | hQL'
        · exact (hX_disj_all T₀.verts List.mem_cons_self).symm
        · exact hd_T₀ Q hQL'
      refine ⟨T₀, P₀ :: L', hT₀_sub.trans (hR'verts ▸ Finset.sdiff_subset),
        hT₀_gle.trans hR'graph, hT₀_lo, hT₀_hi, hpair_new, ?_⟩
      simp only [List.foldr_cons, hunion']
      exact hunion_R'_X
    · push Not at hR'_heavy
      by_cases hR'_lo : θ / 2 ≤ R'.weight c
      · let P₀ : BHLSubtreePiece T c θ := {
          anchor := v
          piece := X
          anchor_mem := hRT hvR
          piece_subset := hXR.trans hRT
          half_theta_le := hX_gt.le
          erase_le_theta := hX_erase
          exists_subtree := ⟨Sv, hSv_verts, hSv_graph.trans hRgraph⟩
        }
        refine ⟨R', [P₀], hR'verts ▸ Finset.sdiff_subset, hR'graph, hR'_lo, hR'_heavy, ?_, ?_⟩
        · simp [P₀, List.pairwise_cons, hdisj_R'_X]
        · simp [P₀, hunion_R'_X]
      · push Not at hR'_lo
        have hX_gt_theta : θ < ∑ x ∈ X, c x := by linarith
        obtain ⟨hvX, _, hvr, p, hpR', hpv⟩ := hcaseA hX_gt_theta
        let Y : Finset V := X.erase v
        have hv_notR' : v ∉ R'.verts := by
          rw [hR'verts]
          simp [hvX]
        have hY_sum : ∑ x ∈ Y, c x + c v = ∑ x ∈ X, c x :=
          Finset.sum_erase_add X c hvX
        have hcv_le_B : c v ≤ B := hcR_B v hvR
        have hY_lo : θ / 2 ≤ ∑ x ∈ Y, c x := by linarith
        have hY_erase : ∑ x ∈ Y.erase v, c x ≤ θ := by
          simpa [Y, Finset.erase_idem] using hX_erase
        let G₀ : _root_.Digraph V :=
          { Adj := fun a b ↦ R'.graph.Adj a b ∨ (a = p ∧ b = v) }
        have hG₀_le_R : G₀ ≤ R.graph := by
          rintro a b (hab | ⟨rfl, rfl⟩)
          · exact hR'graph hab
          · exact hpv
        let T₀ : OutSubtree D r := {
          verts := insert v R'.verts
          graph := G₀
          root_mem := Finset.mem_insert_of_mem R'.root_mem
          graph_le := (hG₀_le_R.trans hRgraph).trans T.graph_le
          edge_mem := by
            rintro a b (hab | ⟨rfl, hbv⟩)
            · exact ⟨Finset.mem_insert_of_mem (R'.edge_mem hab).1,
                Finset.mem_insert_of_mem (R'.edge_mem hab).2⟩
            · subst hbv
              exact ⟨Finset.mem_insert_of_mem hpR', Finset.mem_insert_self b _⟩
          no_in_root := by
            rintro a (har | ⟨rfl, hvr'⟩)
            · exact R'.no_in_root har
            · exact hvr hvr'.symm
          in_unique := by
            intro w hw hwr
            rcases Finset.mem_insert.mp hw with rfl | hwR'
            · refine ⟨p, Or.inr ⟨rfl, rfl⟩, fun z hz ↦ ?_⟩
              rcases hz with hzv | ⟨rfl, _⟩
              · exact absurd (R'.edge_mem hzv).2 hv_notR'
              · rfl
            · obtain ⟨u, huw, huniq⟩ := R'.in_unique hwR' hwr
              refine ⟨u, Or.inl huw, fun z hz ↦ ?_⟩
              rcases hz with hzw | ⟨_, heq⟩
              · exact huniq z hzw
              · subst heq
                exact absurd hwR' hv_notR'
          reachable := by
            intro w hw
            have hlift : ∀ {x : V}, Relation.ReflTransGen R'.graph.Adj r x →
                Relation.ReflTransGen G₀.Adj r x := by
              intro x hrx
              induction hrx with
              | refl => exact .refl
              | tail _ hbc ih_l => exact ih_l.tail (Or.inl hbc)
            rcases Finset.mem_insert.mp hw with rfl | hwR'
            · exact (hlift (R'.reachable hpR')).tail (Or.inr ⟨rfl, rfl⟩)
            · exact hlift (R'.reachable hwR')
        }
        have hT₀_wt : T₀.weight c = R'.weight c + c v := by
          have hw₀ : T₀.weight c = ∑ x ∈ insert v R'.verts, c x := by rfl
          have hwR' : R'.weight c = ∑ x ∈ R'.verts, c x := by rfl
          rw [hw₀, hwR', Finset.sum_insert hv_notR', add_comm]
        have hT₀_lo : θ / 2 ≤ T₀.weight c := by linarith
        have hT₀_hi : T₀.weight c ≤ B + θ := by linarith
        have hdisj_T₀_Y : Disjoint T₀.verts Y := by
          rw [Finset.disjoint_left]
          intro z hzT₀ hzY
          obtain ⟨hzne_v, hzX⟩ := Finset.mem_erase.mp hzY
          rcases Finset.mem_insert.mp hzT₀ with rfl | hzR'
          · exact hzne_v rfl
          · exact Finset.disjoint_left.mp hdisj_R'_X hzR' hzX
        have hunion_T₀_Y : Y ∪ T₀.verts = R.verts := by
          ext z
          simp only [T₀, Y, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
          rw [← hunion_R'_X, Finset.mem_union]
          by_cases hzv : z = v
          · subst hzv
            exact ⟨fun _ ↦ Or.inl hvX, fun _ ↦ Or.inr (Or.inl rfl)⟩
          · simp [hzv]
        let PY : BHLSubtreePiece T c θ := {
          anchor := v
          piece := Y
          anchor_mem := hRT hvR
          piece_subset := (Finset.erase_subset v X).trans (hXR.trans hRT)
          half_theta_le := hY_lo
          erase_le_theta := hY_erase
          exists_subtree := ⟨Sv, by rw [hSv_verts, Finset.insert_erase hvX,
            Finset.insert_eq_of_mem hvX], hSv_graph.trans hRgraph⟩
        }
        refine ⟨T₀, [PY], ?_, hG₀_le_R, hT₀_lo, hT₀_hi, ?_, ?_⟩
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzR'
          · exact hvR
          · exact (hR'verts ▸ Finset.sdiff_subset) hzR'
        · simp [PY, List.pairwise_cons, hdisj_T₀_Y]
        · simp [PY, hunion_T₀_Y]

end BHLPartition

section KuoLinTsaiCover

variable {V : Type*}

/-- An induced out-subtree component `(root, tree)` in a Kuo–Lin–Tsai cover of `T`. -/
structure InducedOutSubtree {D : _root_.Digraph V} {r : V} (T : OutSubtree D r) where
  /-- Root vertex of this induced out-subtree. -/
  root : V
  /-- Out-subtree of `D` rooted at `root`. -/
  tree : OutSubtree D root
  /-- Vertices of `tree` lie inside `T.verts`. -/
  verts_subset : tree.verts ⊆ T.verts
  /-- `tree.graph` is the induced subdigraph of `T.graph` on `tree.verts`. -/
  is_induced : ∀ x y, tree.graph.Adj x y ↔
    x ∈ tree.verts ∧ y ∈ tree.verts ∧ T.graph.Adj x y

private lemma pack_light_gt {ι : Type*} [DecidableEq ι] {L : Finset ι} {w : ι → ℝ} {m : ℝ}
    (hm : 0 < m) (hw_light : ∀ u ∈ L, w u ≤ m / 2)
    (hgt : m < ∑ u ∈ L, w u) :
    ∃ (full : List (Finset ι)) (rem : Finset ι),
      full ≠ [] ∧
      (rem :: full).Pairwise Disjoint ∧
      full.foldr (· ∪ ·) rem = L ∧
      (∀ B ∈ full, B ⊆ L ∧ m / 2 < ∑ u ∈ B, w u ∧ ∑ u ∈ B, w u ≤ m) ∧
      rem ⊆ L ∧ ∑ u ∈ rem, w u ≤ m := by
  suffices hrec : ∀ (k : ℕ) (S : Finset ι), S.card ≤ k → S ⊆ L → m < ∑ u ∈ S, w u →
      ∃ (full : List (Finset ι)) (rem : Finset ι),
        full ≠ [] ∧
        (rem :: full).Pairwise Disjoint ∧
        full.foldr (· ∪ ·) rem = S ∧
        (∀ B ∈ full, B ⊆ S ∧ m / 2 < ∑ u ∈ B, w u ∧ ∑ u ∈ B, w u ≤ m) ∧
        rem ⊆ S ∧ ∑ u ∈ rem, w u ≤ m by
    exact hrec L.card L le_rfl Finset.Subset.rfl hgt
  intro k
  induction k with
  | zero =>
    intro S hk _ hS_gt
    have h0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
    rw [h0, Finset.sum_empty] at hS_gt
    linarith
  | succ k' ih =>
    intro S hk hSL hS_gt
    obtain ⟨B, hBS, hB_gt, hB_le⟩ :=
      exists_subset_sum_between hm (fun u hu ↦ hw_light u (hSL hu)) hS_gt
    have hB_ne : B.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hB_gt
      linarith
    let S' := S \ B
    have hcard_lt : S'.card ≤ k' := by
      have hlt : S'.card < S.card := Finset.card_lt_card (Finset.sdiff_ssubset hBS hB_ne)
      omega
    have hdisj_S'_B : Disjoint S' B :=
      Finset.disjoint_left.mpr fun _ hx hy ↦ (Finset.mem_sdiff.mp hx).2 hy
    have hunion_B_S' : B ∪ S' = S := by
      rw [Finset.union_comm, Finset.sdiff_union_of_subset hBS]
    by_cases hS'_gt : m < ∑ u ∈ S', w u
    · obtain ⟨full', rem, _, hdisj', hunion', hfull', hrem_sub, hrem_le⟩ :=
        ih S' hcard_lt (Finset.sdiff_subset.trans hSL) hS'_gt
      have hB_disj_all : ∀ Q ∈ rem :: full', Disjoint B Q := by
        intro Q hQ
        have hQ_sub : Q ⊆ S' := by
          rcases List.mem_cons.mp hQ with rfl | hQf
          · exact hrem_sub
          · exact (hfull' Q hQf).1
        exact Disjoint.mono_right hQ_sub hdisj_S'_B.symm
      rcases hdisj' with _ | ⟨hd_rem, hd_full'⟩
      have hpair : (rem :: B :: full').Pairwise Disjoint :=
        List.pairwise_cons.mpr ⟨fun Q hQ ↦ by
          rcases List.mem_cons.mp hQ with rfl | hQf
          · exact (hB_disj_all rem List.mem_cons_self).symm
          · exact hd_rem Q hQf,
          List.pairwise_cons.mpr ⟨fun Q hQ ↦ hB_disj_all Q (List.mem_cons_of_mem _ hQ), hd_full'⟩⟩
      refine ⟨B :: full', rem, List.cons_ne_nil _ _, hpair, ?_, ?_,
        hrem_sub.trans Finset.sdiff_subset, hrem_le⟩
      · simp only [List.foldr_cons, hunion']
        exact hunion_B_S'
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQf
        · exact ⟨hBS, hB_gt, hB_le⟩
        · obtain ⟨hQS', h1, h2⟩ := hfull' Q hQf
          exact ⟨hQS'.trans Finset.sdiff_subset, h1, h2⟩
    · push Not at hS'_gt
      refine ⟨[B], S', List.cons_ne_nil _ _, ?_, ?_, ?_, Finset.sdiff_subset, hS'_gt⟩
      · simp [List.pairwise_cons, hdisj_S'_B]
      · simp [hunion_B_S']
      · intro Q hQ
        rw [List.mem_singleton] at hQ
        subst hQ
        exact ⟨hBS, hB_gt, hB_le⟩

private lemma split_heavy_node [DecidableEq V] {D : _root_.Digraph V} {r : V}
    (T : OutSubtree D r) (R : OutSubtree D r) (hRT : R.verts ⊆ T.verts)
    (hR_ind : ∀ x y, R.graph.Adj x y ↔ x ∈ R.verts ∧ y ∈ R.verts ∧ T.graph.Adj x y)
    {c : V → ℝ} {m : ℝ} (hm : 0 < m) (hc_nn : ∀ x ∈ T.verts, 0 ≤ c x)
    {v : V} (hvR : v ∈ R.verts)
    (hv_gt : m < ∑ x ∈ (R.descendants v).erase v, c x)
    (hchild_le : ∀ u ∈ R.children v, ∑ x ∈ (R.descendants u).erase u, c x ≤ m) :
    ∃ pieces : List (InducedOutSubtree T),
      pieces ≠ [] ∧
      pieces.foldr (fun P acc ↦ P.tree.verts ∪ acc) ∅ = R.descendants v ∧
      (∀ P ∈ pieces, P.tree.verts ⊆ R.descendants v ∧ P.tree.weight c ≤ m + c P.root) ∧
      ((pieces.length - 1 : ℕ) : ℝ) * (m / 2) < ∑ x ∈ R.descendants v, c x := by
  let w : V → ℝ := fun u ↦ ∑ x ∈ R.descendants u, c x
  have hw_nn : ∀ u ∈ R.children v, 0 ≤ w u :=
    fun u _ ↦ Finset.sum_nonneg fun x hx ↦ hc_nn x (hRT (R.descendants_subset_verts u hx))
  let Hch : Finset V := (R.children v).filter fun u ↦ m / 2 < w u
  let Lch : Finset V := (R.children v).filter fun u ↦ w u ≤ m / 2
  have hpart_ch : Hch ∪ Lch = R.children v := by
    ext u
    simp only [Hch, Lch, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hu ↦
      (lt_or_ge (m / 2) (w u)).imp (fun h ↦ ⟨hu, h⟩) (fun h ↦ ⟨hu, h⟩)⟩
  have hdisj_ch : Disjoint Hch Lch := by
    rw [Finset.disjoint_left]
    intro u huH huL
    have h1 := (Finset.mem_filter.mp huH).2
    have h2 := (Finset.mem_filter.mp huL).2
    linarith
  have herase_sum :
      ∑ x ∈ (R.descendants v).erase v, c x = ∑ u ∈ R.children v, w u := by
    rw [R.descendants_erase_eq_biUnion_children v, Finset.sum_biUnion]
    intro u₁ hu₁ u₂ hu₂ hne
    exact R.disjoint_descendants_children ((R.mem_children_iff).mp hu₁)
      ((R.mem_children_iff).mp hu₂) hne
  let mk_heavy : ∀ u ∈ Hch, InducedOutSubtree T := fun u hu ↦
    have huR : u ∈ R.verts :=
      (R.edge_mem ((R.mem_children_iff).mp (Finset.mem_filter.mp hu).1)).2
    { root := u
      tree := R.subtreeAt huR
      verts_subset := by
        rw [R.subtreeAt_verts]
        exact (R.descendants_subset_verts u).trans hRT
      is_induced := fun x y ↦ by
        rw [R.subtreeAt_graph_adj, R.subtreeAt_verts, hR_ind x y]
        exact ⟨fun ⟨hx, hy, _, _, hT⟩ ↦ ⟨hx, hy, hT⟩,
          fun ⟨hx, hy, hT⟩ ↦ ⟨hx, hy, R.descendants_subset_verts u hx,
            R.descendants_subset_verts u hy, hT⟩⟩ }
  let mk_bundle : ∀ (B : Finset V), B ⊆ R.children v → InducedOutSubtree T := fun B hB ↦
    { root := v
      tree := R.childBundle hvR B hB
      verts_subset := by
        rw [R.childBundle_verts]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxB
        · exact hRT hvR
        · obtain ⟨u, _, hxu⟩ := Finset.mem_biUnion.mp hxB
          exact hRT (R.descendants_subset_verts u hxu)
      is_induced := fun x y ↦ by
        rw [R.childBundle_graph_adj, R.childBundle_verts, hR_ind x y]
        refine ⟨fun ⟨hx, hy, _, _, hT⟩ ↦ ⟨hx, hy, hT⟩,
          fun ⟨hx, hy, hT⟩ ↦ ⟨hx, hy, ?_, ?_, hT⟩⟩
        · rcases Finset.mem_insert.mp hx with rfl | hxB
          · exact hvR
          · obtain ⟨u, _, hxu⟩ := Finset.mem_biUnion.mp hxB
            exact R.descendants_subset_verts u hxu
        · rcases Finset.mem_insert.mp hy with rfl | hyB
          · exact hvR
          · obtain ⟨u, _, hyu⟩ := Finset.mem_biUnion.mp hyB
            exact R.descendants_subset_verts u hyu }
  have hheavy_wt : ∀ (u : V) (hu : u ∈ Hch),
      (mk_heavy u hu).tree.weight c ≤ m + c (mk_heavy u hu).root := by
    intro u hu
    have hu_ch : u ∈ R.children v := (Finset.mem_filter.mp hu).1
    have huR : u ∈ R.verts := (R.edge_mem ((R.mem_children_iff).mp hu_ch)).2
    have hsplit : ∑ x ∈ (R.descendants u).erase u, c x + c u = ∑ x ∈ R.descendants u, c x :=
      Finset.sum_erase_add _ _ (R.self_mem_descendants huR)
    have hwt : (mk_heavy u hu).tree.weight c = ∑ x ∈ R.descendants u, c x := by
      dsimp only [mk_heavy]
      rw [OutSubtree.weight_eq_sum, R.subtreeAt_verts]
    have hrt : (mk_heavy u hu).root = u := rfl
    rw [hwt, hrt]
    linarith [hchild_le u hu_ch]
  have hbundle_wt : ∀ (B : Finset V) (hB : B ⊆ R.children v),
      ∑ u ∈ B, w u ≤ m →
      (mk_bundle B hB).tree.weight c ≤ m + c (mk_bundle B hB).root := by
    intro B hB hBle
    have hv_not : v ∉ B.biUnion R.descendants := by
      intro hmem
      obtain ⟨u, huB, hvu_d⟩ := Finset.mem_biUnion.mp hmem
      exact R.parent_notMem_descendants ((R.mem_children_iff).mp (hB huB)) hvu_d
    have hbi_sum : ∑ x ∈ B.biUnion R.descendants, c x = ∑ u ∈ B, w u := by
      refine Finset.sum_biUnion fun u₁ hu₁ u₂ hu₂ hne ↦ ?_
      exact R.disjoint_descendants_children ((R.mem_children_iff).mp (hB hu₁))
        ((R.mem_children_iff).mp (hB hu₂)) hne
    have hwt : (mk_bundle B hB).tree.weight c = c v + ∑ x ∈ B.biUnion R.descendants, c x := by
      dsimp only [mk_bundle]
      rw [OutSubtree.weight_eq_sum, R.childBundle_verts, Finset.sum_insert hv_not]
    have hrt : (mk_bundle B hB).root = v := rfl
    rw [hwt, hrt, hbi_sum]
    linarith
  let heavyList : List (InducedOutSubtree T) := Hch.attach.toList.map fun z ↦ mk_heavy z.1 z.2
  have hheavyList_len : heavyList.length = Hch.card := by
    simp [heavyList]
  have hheavyList_union :
      heavyList.foldr (fun P acc ↦ P.tree.verts ∪ acc) ∅ = Hch.biUnion R.descendants := by
    ext x
    simp only [heavyList, Finset.mem_biUnion]
    have hfold : ∀ (zs : List {u // u ∈ Hch}),
        x ∈ (zs.map fun z ↦ mk_heavy z.1 z.2).foldr (fun P acc ↦ P.tree.verts ∪ acc) ∅ ↔
          ∃ z ∈ zs, x ∈ R.descendants z.1 := by
      intro zs
      induction zs with
      | nil => simp
      | cons z zs' ihz =>
        simp only [List.map_cons, List.foldr_cons, Finset.mem_union, ihz, List.mem_cons,
          exists_eq_or_imp]
        have hvz : (mk_heavy z.1 z.2).tree.verts = R.descendants z.1 := by
          dsimp only [mk_heavy]
          rw [R.subtreeAt_verts]
        rw [hvz]
    rw [hfold]
    exact ⟨fun ⟨⟨u, hu⟩, _, hxu⟩ ↦ ⟨u, hu, hxu⟩,
      fun ⟨u, hu, hxu⟩ ↦ ⟨⟨u, hu⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), hxu⟩⟩
  by_cases hL_le : ∑ u ∈ Lch, w u ≤ m
  · have hL_sub : Lch ⊆ R.children v := Finset.filter_subset _ _
    let B₀ := mk_bundle Lch hL_sub
    have hB₀_verts : B₀.tree.verts = insert v (Lch.biUnion R.descendants) := by
      dsimp only [B₀, mk_bundle]
      rw [R.childBundle_verts]
    have hH_gt : 0 < ∑ u ∈ Hch, w u := by
      have htot : ∑ u ∈ R.children v, w u = ∑ u ∈ Hch, w u + ∑ u ∈ Lch, w u := by
        rw [← hpart_ch, Finset.sum_union hdisj_ch]
      linarith
    have hH_ne : Hch.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hH_gt
      linarith
    refine ⟨B₀ :: heavyList, List.cons_ne_nil _ _, ?_, ?_, ?_⟩
    · simp only [List.foldr_cons, hheavyList_union, hB₀_verts]
      have hbi_eq :
          insert v (Lch.biUnion R.descendants) ∪ Hch.biUnion R.descendants =
            insert v ((Hch ∪ Lch).biUnion R.descendants) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion]
        constructor
        · rintro ((rfl | ⟨a, ha, hx⟩) | ⟨a, ha, hx⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨a, Or.inr ha, hx⟩
          · exact Or.inr ⟨a, Or.inl ha, hx⟩
        · rintro (rfl | ⟨a, ha | ha, hx⟩)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨a, ha, hx⟩
          · exact Or.inl (Or.inr ⟨a, ha, hx⟩)
      rw [hbi_eq, hpart_ch, ← R.descendants_erase_eq_biUnion_children v,
        Finset.insert_erase (R.self_mem_descendants hvR)]
    · intro P hP
      rcases List.mem_cons.mp hP with rfl | hPh
      · refine ⟨?_, hbundle_wt Lch hL_sub hL_le⟩
        rw [hB₀_verts]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxL
        · exact R.self_mem_descendants hvR
        · obtain ⟨u, huL, hxu⟩ := Finset.mem_biUnion.mp hxL
          have hx_ch : x ∈ (R.children v).biUnion R.descendants :=
            Finset.mem_biUnion.mpr ⟨u, hL_sub huL, hxu⟩
          rw [← R.descendants_erase_eq_biUnion_children v] at hx_ch
          exact Finset.erase_subset v _ hx_ch
      · obtain ⟨z, _, rfl⟩ := List.mem_map.mp hPh
        refine ⟨?_, hheavy_wt z.1 z.2⟩
        have hvz : (mk_heavy z.1 z.2).tree.verts = R.descendants z.1 := by
          dsimp only [mk_heavy]
          rw [R.subtreeAt_verts]
        rw [hvz]
        intro x hx
        have hx_ch : x ∈ (R.children v).biUnion R.descendants :=
          Finset.mem_biUnion.mpr ⟨z.1, (Finset.mem_filter.mp z.2).1, hx⟩
        rw [← R.descendants_erase_eq_biUnion_children v] at hx_ch
        exact Finset.erase_subset v _ hx_ch
    · simp only [List.length_cons, Nat.add_sub_cancel, hheavyList_len]
      have hH_strict : (Hch.card : ℝ) * (m / 2) < ∑ u ∈ Hch, w u := by
        calc
          (Hch.card : ℝ) * (m / 2) = ∑ _u ∈ Hch, (m / 2) := by simp [nsmul_eq_mul]
          _ < ∑ u ∈ Hch, w u := Finset.sum_lt_sum_of_nonempty hH_ne
              fun u hu ↦ (Finset.mem_filter.mp hu).2
      have hH_le_all : ∑ u ∈ Hch, w u ≤ ∑ x ∈ R.descendants v, c x := by
        have htot : ∑ u ∈ Hch, w u + ∑ u ∈ Lch, w u = ∑ x ∈ (R.descendants v).erase v, c x := by
          rw [← Finset.sum_union hdisj_ch, hpart_ch, herase_sum]
        have hL_nn : 0 ≤ ∑ u ∈ Lch, w u :=
          Finset.sum_nonneg fun u hu ↦ hw_nn u (hL_sub hu)
        have hcv_nn : 0 ≤ c v := hc_nn v (hRT hvR)
        have her_le : ∑ x ∈ (R.descendants v).erase v, c x + c v = ∑ x ∈ R.descendants v, c x :=
          Finset.sum_erase_add _ _ (R.self_mem_descendants hvR)
        linarith
      linarith
  · push Not at hL_le
    have hL_sub : Lch ⊆ R.children v := Finset.filter_subset _ _
    obtain ⟨full, rem, hfull_ne, hdisj_bins, hunion_bins, hfull_spec, hrem_sub, hrem_le⟩ :=
      pack_light_gt hm (fun u hu ↦ (Finset.mem_filter.mp hu).2) hL_le
    let remPiece := mk_bundle rem (hrem_sub.trans hL_sub)
    have hremPiece_verts : remPiece.tree.verts = insert v (rem.biUnion R.descendants) := by
      dsimp only [remPiece, mk_bundle]
      rw [R.childBundle_verts]
    let fullPieces : List (InducedOutSubtree T) :=
      full.attach.map fun b ↦ mk_bundle b.1 ((hfull_spec b.1 b.2).1.trans hL_sub)
    let allPieces : List (InducedOutSubtree T) := remPiece :: (fullPieces ++ heavyList)
    refine ⟨allPieces, List.cons_ne_nil _ _, ?_, ?_, ?_⟩
    · have hfold_full :
          (fullPieces ++ heavyList).foldr (fun P acc ↦ P.tree.verts ∪ acc) remPiece.tree.verts =
            insert v ((Lch ∪ Hch).biUnion R.descendants) := by
        have h1 : ∀ (bs : List {B // B ∈ full}),
            (bs.map (fun b ↦ mk_bundle b.1 ((hfull_spec b.1 b.2).1.trans hL_sub)) ++
              heavyList).foldr (fun P acc ↦ P.tree.verts ∪ acc) remPiece.tree.verts =
            insert v (((bs.map Subtype.val).foldr (· ∪ ·) rem ∪ Hch).biUnion R.descendants) := by
          intro bs
          induction bs with
          | nil =>
            simp only [List.map_nil, List.nil_append, List.foldr_nil]
            have hhl : heavyList.foldr (fun P acc ↦ P.tree.verts ∪ acc) remPiece.tree.verts =
                remPiece.tree.verts ∪ heavyList.foldr (fun P acc ↦ P.tree.verts ∪ acc) ∅ := by
              clear * -
              induction heavyList with
              | nil => simp
              | cons p ps ih =>
                simp only [List.foldr_cons, ih]
                ext x
                simp only [Finset.mem_union]
                tauto
            rw [hhl, hheavyList_union, hremPiece_verts]
            ext x
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion]
            constructor
            · rintro ((rfl | ⟨a, ha, hx⟩) | ⟨a, ha, hx⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨a, Or.inl ha, hx⟩
              · exact Or.inr ⟨a, Or.inr ha, hx⟩
            · rintro (rfl | ⟨a, ha | ha, hx⟩)
              · exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr ⟨a, ha, hx⟩)
              · exact Or.inr ⟨a, ha, hx⟩
          | cons b bs' ihb =>
            simp only [List.map_cons, List.cons_append, List.foldr_cons, ihb]
            have hbv : (mk_bundle b.1 ((hfull_spec b.1 b.2).1.trans hL_sub)).tree.verts =
                insert v (b.1.biUnion R.descendants) := by
              dsimp only [mk_bundle]
              rw [R.childBundle_verts]
            rw [hbv]
            ext x
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion]
            constructor
            · rintro ((rfl | ⟨a, ha, hx⟩) | rfl | ⟨a, ha | ha, hx⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨a, Or.inl (Or.inl ha), hx⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨a, Or.inl (Or.inr ha), hx⟩
              · exact Or.inr ⟨a, Or.inr ha, hx⟩
            · rintro (rfl | ⟨a, (ha | ha) | ha, hx⟩)
              · exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr ⟨a, ha, hx⟩)
              · exact Or.inr (Or.inr ⟨a, Or.inl ha, hx⟩)
              · exact Or.inr (Or.inr ⟨a, Or.inr ha, hx⟩)
        have hmap_att : full.attach.map Subtype.val = full := full.attach_map_subtype_val
        have res := h1 full.attach
        dsimp only [fullPieces]
        rwa [hmap_att, hunion_bins] at res
      simp only [allPieces, List.foldr_cons]
      have hdup : remPiece.tree.verts ∪
          (fullPieces ++ heavyList).foldr (fun P acc ↦ P.tree.verts ∪ acc) ∅ =
          (fullPieces ++ heavyList).foldr (fun P acc ↦ P.tree.verts ∪ acc) remPiece.tree.verts := by
        clear * -
        induction (fullPieces ++ heavyList) with
        | nil => simp
        | cons p ps ih =>
          simp only [List.foldr_cons, ← ih]
          ext x
          simp only [Finset.mem_union]
          tauto
      rw [hdup, hfold_full, Finset.union_comm Lch Hch, hpart_ch,
        ← R.descendants_erase_eq_biUnion_children v,
        Finset.insert_erase (R.self_mem_descendants hvR)]
    · intro P hP
      rcases List.mem_cons.mp hP with rfl | hPrest
      · refine ⟨?_, hbundle_wt rem (hrem_sub.trans hL_sub) hrem_le⟩
        rw [hremPiece_verts]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxB
        · exact R.self_mem_descendants hvR
        · obtain ⟨u, huB, hxu⟩ := Finset.mem_biUnion.mp hxB
          have hx_ch : x ∈ (R.children v).biUnion R.descendants :=
            Finset.mem_biUnion.mpr ⟨u, hL_sub (hrem_sub huB), hxu⟩
          rw [← R.descendants_erase_eq_biUnion_children v] at hx_ch
          exact Finset.erase_subset v _ hx_ch
      · rcases List.mem_append.mp hPrest with hPf | hPh
        · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hPf
          obtain ⟨hBL, _, hBle⟩ := hfull_spec b.1 b.2
          refine ⟨?_, hbundle_wt b.1 (hBL.trans hL_sub) hBle⟩
          have hbv : (mk_bundle b.1 (hBL.trans hL_sub)).tree.verts =
              insert v (b.1.biUnion R.descendants) := by
            dsimp only [mk_bundle]
            rw [R.childBundle_verts]
          rw [hbv]
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxB
          · exact R.self_mem_descendants hvR
          · obtain ⟨u, huB, hxu⟩ := Finset.mem_biUnion.mp hxB
            have hx_ch : x ∈ (R.children v).biUnion R.descendants :=
              Finset.mem_biUnion.mpr ⟨u, hL_sub (hBL huB), hxu⟩
            rw [← R.descendants_erase_eq_biUnion_children v] at hx_ch
            exact Finset.erase_subset v _ hx_ch
        · obtain ⟨z, _, rfl⟩ := List.mem_map.mp hPh
          refine ⟨?_, hheavy_wt z.1 z.2⟩
          have hvz : (mk_heavy z.1 z.2).tree.verts = R.descendants z.1 := by
            dsimp only [mk_heavy]
            rw [R.subtreeAt_verts]
          rw [hvz]
          intro x hx
          have hx_ch : x ∈ (R.children v).biUnion R.descendants :=
            Finset.mem_biUnion.mpr ⟨z.1, (Finset.mem_filter.mp z.2).1, hx⟩
          rw [← R.descendants_erase_eq_biUnion_children v] at hx_ch
          exact Finset.erase_subset v _ hx_ch
    · have hlen_eq : allPieces.length - 1 = full.length + Hch.card := by
        simp [allPieces, fullPieces, hheavyList_len]
      rw [hlen_eq, Nat.cast_add, add_mul]
      have hH_ge : (Hch.card : ℝ) * (m / 2) ≤ ∑ u ∈ Hch, w u := by
        calc
          (Hch.card : ℝ) * (m / 2) = ∑ _u ∈ Hch, (m / 2) := by simp [nsmul_eq_mul]
          _ ≤ ∑ u ∈ Hch, w u := Finset.sum_le_sum fun u hu ↦ (Finset.mem_filter.mp hu).2.le
      have hfull_strict : (full.length : ℝ) * (m / 2) < ∑ u ∈ Lch, w u := by
        rcases hdisj_bins with _ | ⟨_, hd_full⟩
        have hsum_fold : ∀ (bs : List (Finset V)),
            bs.Pairwise Disjoint →
            (∀ B ∈ bs, m / 2 < ∑ u ∈ B, w u) →
            bs ≠ [] →
            (bs.length : ℝ) * (m / 2) < ∑ u ∈ bs.foldr (· ∪ ·) ∅, w u := by
          intro bs hbs hgt_bs hne_bs
          induction bs with
          | nil => exact absurd rfl hne_bs
          | cons b bs' ih =>
            rcases bs' with _ | ⟨b₂, bs''⟩
            · simp only [List.length_singleton, Nat.cast_one, one_mul, List.foldr_cons,
                List.foldr_nil, Finset.union_empty]
              exact hgt_bs b List.mem_cons_self
            · rcases hbs with _ | ⟨hb_disj, hbs'_pw⟩
              have hb_disj_fold : Disjoint b ((b₂ :: bs'').foldr (· ∪ ·) ∅) := by
                rw [Finset.disjoint_left]
                intro u hub hu_rest
                have hmem_fold : ∀ (zs : List (Finset V)), u ∈ zs.foldr (· ∪ ·) ∅ →
                    ∃ Z ∈ zs, u ∈ Z := by
                  intro zs hzs
                  induction zs with
                  | nil => simp at hzs
                  | cons z zs₁ ihz =>
                    rcases Finset.mem_union.mp hzs with huz | hrest
                    · exact ⟨z, List.mem_cons_self, huz⟩
                    · obtain ⟨Z, hZ, huZ⟩ := ihz hrest
                      exact ⟨Z, List.mem_cons_of_mem _ hZ, huZ⟩
                obtain ⟨Z, hZ, huZ⟩ := hmem_fold (b₂ :: bs'') hu_rest
                exact Finset.disjoint_left.mp (hb_disj Z hZ) hub huZ
              have ih_step := ih hbs'_pw (fun B hB ↦ hgt_bs B (List.mem_cons_of_mem _ hB))
                (List.cons_ne_nil _ _)
              have hb_gt := hgt_bs b List.mem_cons_self
              simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at ih_step ⊢
              rw [List.foldr_cons, Finset.sum_union hb_disj_fold]
              linarith
        have hlt_fold := hsum_fold full hd_full (fun B hB ↦ (hfull_spec B hB).2.1) hfull_ne
        have hsub_L : full.foldr (· ∪ ·) ∅ ⊆ Lch := by
          intro u hu
          dsimp only [Lch]
          rw [← hunion_bins]
          clear * - hu
          induction full with
          | nil => simp at hu
          | cons b bs ih =>
            rcases Finset.mem_union.mp hu with hub | hubs
            · exact Finset.mem_union_left _ hub
            · exact Finset.mem_union_right _ (ih hubs)
        exact hlt_fold.trans_le
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_L fun u hu _ ↦ hw_nn u (hL_sub hu))
      have htot_le : ∑ u ∈ Lch, w u + ∑ u ∈ Hch, w u ≤ ∑ x ∈ R.descendants v, c x := by
        rw [add_comm, ← Finset.sum_union hdisj_ch, hpart_ch, ← herase_sum]
        have hcv_nn : 0 ≤ c v := hc_nn v (hRT hvR)
        have her_le : ∑ x ∈ (R.descendants v).erase v, c x + c v = ∑ x ∈ R.descendants v, c x :=
          Finset.sum_erase_add _ _ (R.self_mem_descendants hvR)
        linarith
      linarith

/-- **Kuo–Lin–Tsai Induced Out-Subtree Cover**: for any finite out-subtree `T : OutSubtree D r`,
nonnegative vertex weights `c : V → ℝ`, and `0 < m ≤ T.weight c`, there exists a list `pieces` of
at most `5 * ⌊T.weight c / m⌋₊` induced out-subtrees of `T` whose vertex sets cover `T.verts` and
each satisfy `P.tree.weight c ≤ m + c P.root`. -/
theorem exists_outSubtree_cover_card_le [DecidableEq V] {D : _root_.Digraph V} {r : V}
    (T : OutSubtree D r) {c : V → ℝ} {m : ℝ} (hc_nn : ∀ v ∈ T.verts, 0 ≤ c v)
    (hm_pos : 0 < m) (hm_le : m ≤ T.weight c) :
    ∃ pieces : List (InducedOutSubtree T),
      pieces.length ≤ 5 * ⌊T.weight c / m⌋₊ ∧
      pieces.foldr (fun P acc ↦ P.tree.verts ∪ acc) ∅ = T.verts ∧
      ∀ P ∈ pieces, P.tree.weight c ≤ m + c P.root := by
  suffices hpeel : ∀ (k : ℕ) (R : OutSubtree D r),
      R.verts.card ≤ k →
      R.verts ⊆ T.verts →
      (∀ x y, R.graph.Adj x y ↔ x ∈ R.verts ∧ y ∈ R.verts ∧ T.graph.Adj x y) →
      ∃ (s : ℕ) (rem : ℕ) (pieces : List (InducedOutSubtree T)),
        rem ≤ 1 ∧
        (s = 0 → rem = 1 ∧ pieces.length = 1) ∧
        (1 ≤ s →
          (s : ℝ) * m < R.weight c ∧
          ((pieces.length - (s + rem) : ℕ) : ℝ) * (m / 2) < R.weight c ∧
          s + rem ≤ pieces.length) ∧
        pieces.foldr (fun P acc ↦ P.tree.verts ∪ acc) ∅ = R.verts ∧
        ∀ P ∈ pieces, P.tree.weight c ≤ m + c P.root by
    have hT_ind : ∀ x y, T.graph.Adj x y ↔ x ∈ T.verts ∧ y ∈ T.verts ∧ T.graph.Adj x y :=
      fun x y ↦ ⟨fun h ↦ ⟨(T.edge_mem h).1, (T.edge_mem h).2, h⟩, fun h ↦ h.2.2⟩
    obtain ⟨s, rem, pieces, hrem_le1, hs0, hs_pos, hunion, hwt⟩ :=
      hpeel T.verts.card T le_rfl Finset.Subset.rfl hT_ind
    set K : ℕ := ⌊T.weight c / m⌋₊
    have hK_ge1 : 1 ≤ K :=
      Nat.le_floor ((le_div_iff₀ hm_pos).mpr (by simpa using hm_le))
    have hdiv_lt : T.weight c / m < (K : ℝ) + 1 := Nat.lt_floor_add_one (T.weight c / m)
    have hwt_lt : T.weight c < ((K : ℝ) + 1) * m := (div_lt_iff₀ hm_pos).mp hdiv_lt
    refine ⟨pieces, ?_, hunion, hwt⟩
    rcases Nat.eq_zero_or_pos s with rfl | hs1
    · obtain ⟨_, hlen1⟩ := hs0 rfl
      omega
    · obtain ⟨hsm_lt, hexcess_lt, hge_srem⟩ := hs_pos hs1
      have hs_lt_K1 : (s : ℝ) < (K : ℝ) + 1 :=
        lt_of_mul_lt_mul_right (hsm_lt.trans hwt_lt) hm_pos.le
      have hs_le_K : s ≤ K := by
        have : s < K + 1 := by exact_mod_cast hs_lt_K1
        omega
      set E : ℕ := pieces.length - (s + rem)
      have hE_lt : (E : ℝ) < 2 * ((K : ℝ) + 1) := by
        have h1 : (E : ℝ) * (m / 2) < (2 * ((K : ℝ) + 1)) * (m / 2) := by
          have h2 : (2 * ((K : ℝ) + 1)) * (m / 2) = ((K : ℝ) + 1) * m := by ring
          linarith
        exact lt_of_mul_lt_mul_right h1 (by positivity)
      have hE_nat : E ≤ 2 * K + 1 := by
        have hlt_nat : E < 2 * (K + 1) := by exact_mod_cast hE_lt
        omega
      omega
  intro k
  induction k with
  | zero =>
    intro R hk
    exact absurd (R.verts.card_pos.mpr ⟨r, R.root_mem⟩) (by omega)
  | succ k' ih =>
    intro R hk hRT hR_ind
    let Heavy : Finset V := R.verts.filter fun v ↦ m < ∑ x ∈ (R.descendants v).erase v, c x
    rcases Heavy.eq_empty_or_nonempty with hH_empty | hH_ne
    · have hr_not : r ∉ Heavy := by simp [hH_empty]
      have hr_le : ∑ x ∈ R.verts.erase r, c x ≤ m := by
        by_contra hgt
        push Not at hgt
        exact hr_not (Finset.mem_filter.mpr ⟨R.root_mem, by rwa [R.descendants_root]⟩)
      let P_R : InducedOutSubtree T := {
        root := r
        tree := R
        verts_subset := hRT
        is_induced := hR_ind
      }
      have hPR_wt : P_R.tree.weight c ≤ m + c P_R.root := by
        have hwR : P_R.tree.weight c = ∑ x ∈ R.verts, c x := by rfl
        have hrt : P_R.root = r := rfl
        have hsplit := Finset.sum_erase_add R.verts c R.root_mem
        rw [hwR, hrt]
        linarith
      refine ⟨0, 1, [P_R], le_rfl, fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ by omega, by simp [P_R], ?_⟩
      intro P hP
      rw [List.mem_singleton] at hP
      exact hP ▸ hPR_wt
    · obtain ⟨v, hvH, hvmin⟩ :=
        Heavy.exists_min_image (fun w ↦ (R.descendants w).card) hH_ne
      obtain ⟨hvR, hv_gt⟩ := Finset.mem_filter.mp hvH
      have hchild_le : ∀ u ∈ R.children v, ∑ x ∈ (R.descendants u).erase u, c x ≤ m := by
        intro u hu
        have hvu : R.graph.Adj v u := (R.mem_children_iff).mp hu
        by_contra hgt
        push Not at hgt
        have huH : u ∈ Heavy := Finset.mem_filter.mpr ⟨(R.edge_mem hvu).2, hgt⟩
        exact Nat.not_lt.mpr (hvmin u huH) (R.card_descendants_lt_of_adj hvu)
      obtain ⟨p_v, hp_v_ne, hp_v_union, hp_v_spec, hp_v_cnt⟩ :=
        split_heavy_node T R hRT hR_ind hm_pos hc_nn hvR hv_gt hchild_le
      have hc_desc_gt_m : m < ∑ x ∈ R.descendants v, c x := by
        have hsplit := Finset.sum_erase_add (R.descendants v) c (R.self_mem_descendants hvR)
        have hcv_nn : 0 ≤ c v := hc_nn v (hRT hvR)
        linarith
      have hp_v_len_ge1 : 1 ≤ p_v.length := List.length_pos_iff.mpr hp_v_ne
      by_cases hvr : v = r
      · subst hvr
        rw [R.descendants_root] at hp_v_union hp_v_cnt hc_desc_gt_m
        have hwR : R.weight c = ∑ x ∈ R.verts, c x := by rfl
        refine ⟨1, 0, p_v, by omega, fun h ↦ by omega, fun _ ↦ ?_, hp_v_union,
          fun P hP ↦ (hp_v_spec P hP).2⟩
        simp only [Nat.cast_one, one_mul, Nat.add_zero, hwR]
        exact ⟨hc_desc_gt_m, hp_v_cnt, hp_v_len_ge1⟩
      · let I := R.descendants v
        have hrI : r ∉ I := R.root_notMem_descendants_of_ne hvr
        let R' := R.removeUpward I hrI (fun _ _ hx hxy ↦ R.descendants_upward hx hxy)
        have hR'_verts : R'.verts = R.verts \ I := R.removeUpward_verts I hrI _
        have hcard_lt : R'.verts.card ≤ k' := by
          rw [hR'_verts]
          have hlt : (R.verts \ I).card < R.verts.card :=
            Finset.card_lt_card
              (Finset.sdiff_ssubset (R.descendants_subset_verts v) ⟨v, R.self_mem_descendants hvR⟩)
          omega
        have hR'_sub : R'.verts ⊆ T.verts := hR'_verts ▸ Finset.sdiff_subset.trans hRT
        have hR'_ind :
            ∀ x y, R'.graph.Adj x y ↔ x ∈ R'.verts ∧ y ∈ R'.verts ∧ T.graph.Adj x y := by
          intro x y
          rw [R.removeUpward_graph_adj, hR'_verts, hR_ind x y]
          exact ⟨fun ⟨hx, hy, _, _, hT⟩ ↦ ⟨hx, hy, hT⟩,
            fun ⟨hx, hy, hT⟩ ↦ ⟨hx, hy, Finset.sdiff_subset hx, Finset.sdiff_subset hy, hT⟩⟩
        obtain ⟨s', rem', p_rest, hrem'_le1, hs'0, hs'_pos, hrest_union, hrest_wt⟩ :=
          ih R' hcard_lt hR'_sub hR'_ind
        have hdisj_R'_I : Disjoint R'.verts I := by
          rw [hR'_verts]
          exact Finset.disjoint_left.mpr fun _ hx hy ↦ (Finset.mem_sdiff.mp hx).2 hy
        have hunion_R'_I : I ∪ R'.verts = R.verts := by
          rw [hR'_verts, Finset.union_comm]
          exact Finset.sdiff_union_of_subset (R.descendants_subset_verts v)
        have hw_split : R.weight c = ∑ x ∈ I, c x + R'.weight c := by
          have hwR : R.weight c = ∑ x ∈ R.verts, c x := by rfl
          have hwR' : R'.weight c = ∑ x ∈ R'.verts, c x := by rfl
          rw [hwR, hwR', ← hunion_R'_I, Finset.sum_union hdisj_R'_I.symm]
        have hfold_app :
            (p_v ++ p_rest).foldr (fun P acc ↦ P.tree.verts ∪ acc) ∅ = R.verts := by
          have happ : ∀ (xs : List (InducedOutSubtree T)),
              (xs ++ p_rest).foldr (fun P acc ↦ P.tree.verts ∪ acc) ∅ =
                xs.foldr (fun P acc ↦ P.tree.verts ∪ acc) ∅ ∪
                  p_rest.foldr (fun P acc ↦ P.tree.verts ∪ acc) ∅ := by
            intro xs
            induction xs with
            | nil => simp
            | cons x xs' ihx =>
              simp only [List.cons_append, List.foldr_cons, ihx, Finset.union_assoc]
          rw [happ, hp_v_union, hrest_union, hunion_R'_I]
        refine ⟨s' + 1, rem', p_v ++ p_rest, hrem'_le1, fun h ↦ by omega, fun _ ↦ ?_,
          hfold_app, fun P hP ↦ ?_⟩
        · rcases Nat.eq_zero_or_pos s' with rfl | hs'1
          · obtain ⟨rfl, hlen_rest1⟩ := hs'0 rfl
            have hR'_nn : 0 ≤ R'.weight c :=
              R'.weight_nonneg fun x hx ↦ hc_nn x (hR'_sub hx)
            have hlen_app : (p_v ++ p_rest).length = p_v.length + 1 := by
              simp [hlen_rest1]
            have hsub_eq : (p_v ++ p_rest).length - (0 + 1 + 1) = p_v.length - 1 := by
              omega
            refine ⟨?_, ?_, ?_⟩
            · simp only [Nat.zero_add, Nat.cast_one, one_mul]
              linarith
            · rw [hsub_eq]
              linarith
            · omega
          · obtain ⟨hs'm_lt, hexcess'_lt, hge'_srem⟩ := hs'_pos hs'1
            have hlen_app : (p_v ++ p_rest).length = p_v.length + p_rest.length :=
              List.length_append
            have hsub_eq :
                (p_v ++ p_rest).length - (s' + 1 + rem') =
                  (p_v.length - 1) + (p_rest.length - (s' + rem')) := by
              omega
            refine ⟨?_, ?_, ?_⟩
            · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
              linarith
            · rw [hsub_eq, Nat.cast_add, add_mul]
              linarith
            · omega
        · rcases List.mem_append.mp hP with hPv | hPrest
          · exact (hp_v_spec P hPv).2
          · exact hrest_wt P hPrest

/-- Non-degenerate sanity check on a 4-vertex directed path out-tree over `Fin 4`. -/
private theorem star_path_cover_check :
    let D : _root_.Digraph (Fin 4) := { Adj := fun u v ↦ u.val + 1 = v.val }
    ∃ T : OutSubtree D 0,
      T.verts = Finset.univ ∧
      ∃ pieces : List (InducedOutSubtree T),
        pieces.length ≤ 5 * ⌊T.weight (fun _ ↦ (1 : ℝ)) / 2⌋₊ ∧
        pieces.foldr (fun P acc ↦ P.tree.verts ∪ acc) ∅ = T.verts := by
  let D : _root_.Digraph (Fin 4) := { Adj := fun u v ↦ u.val + 1 = v.val }
  have hreach : ∀ v ∈ (Finset.univ : Finset (Fin 4)),
      Relation.ReflTransGen
        (fun x y : Fin 4 ↦ x ∈ (Finset.univ : Finset (Fin 4)) ∧
          y ∈ (Finset.univ : Finset (Fin 4)) ∧ D.Adj x y) 0 v := by
    intro v _
    rcases v with ⟨_ | _ | _ | _ | k, hk⟩
    · exact .refl
    · exact .single ⟨Finset.mem_univ _, Finset.mem_univ _, rfl⟩
    · exact (Relation.ReflTransGen.single
        (b := (1 : Fin 4)) ⟨Finset.mem_univ _, Finset.mem_univ _, rfl⟩).tail
        ⟨Finset.mem_univ _, Finset.mem_univ _, rfl⟩
    · exact ((Relation.ReflTransGen.single
        (b := (1 : Fin 4)) ⟨Finset.mem_univ _, Finset.mem_univ _, rfl⟩).tail
        (c := (2 : Fin 4)) ⟨Finset.mem_univ _, Finset.mem_univ _, rfl⟩).tail
        ⟨Finset.mem_univ _, Finset.mem_univ _, rfl⟩
    · omega
  obtain ⟨T, hTverts, _⟩ := exists_spanning_outSubtree le_rfl (Finset.mem_univ (0 : Fin 4)) hreach
  have hwt : 2 ≤ T.weight (fun _ ↦ (1 : ℝ)) := by
    have hw : T.weight (fun _ ↦ (1 : ℝ)) = ∑ _v ∈ T.verts, (1 : ℝ) := by rfl
    rw [hw, hTverts]
    norm_num
  obtain ⟨pieces, hlen, hunion, _⟩ :=
    exists_outSubtree_cover_card_le T (fun _ _ ↦ by norm_num) (m := 2) (by norm_num) hwt
  exact ⟨T, hTverts, pieces, hlen, hunion⟩

end KuoLinTsaiCover

end PaperLib.Digraph
