/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphMinor.PlacementCopRobber.ExactnessDepth

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card

/-!
# Monotonicity and Game–Treewidth Equivalences for Placement Cops and Robber

Following Adler and Fluck (2024), this module proves the constructive embedding of
$(k, q)$-bounded-depth tree decompositions into monotone cop-winning strategies for the
vertex-robber placement game over arbitrary (possibly infinite) universe-polymorphic vertex types,
and combines it with the Exactness Theorem for $\mathrm{CR}^k_q(G^\circ)$ to establish the full
game–treewidth biconditionals and monotonicity equivalences on finite simple graphs for all
$k, q \in \mathbb{N}$ under standard Lean axioms.

## Main declarations

* Vertex-robber placement game equivalences (`SimpleGraph`):
  `SimpleGraph.isMonVertexPlacementCopWin_of_hasBoundedDepthTreewidth`,
  `SimpleGraph.isMonVertexPlacementCopWin_iff_hasBoundedDepthTreewidth`,
  `SimpleGraph.isVertexPlacementCopWin_iff_hasBoundedDepthTreewidth`,
  `SimpleGraph.isVertexPlacementCopWin_iff_isMonVertexPlacementCopWin`.
* Self-loop closure edge-robber placement game equivalences (`SimpleGraph.PlacementCopRobber`):
  `SimpleGraph.PlacementCopRobber.isMonEdgeCopWin_loopClosure_of_hasBoundedDepthTreewidth`,
  `SimpleGraph.PlacementCopRobber.isMonEdgeCopWin_loopClosure_iff_hasBoundedDepthTreewidth`,
  `SimpleGraph.PlacementCopRobber.isEdgeCopWin_loopClosure_iff_hasBoundedDepthTreewidth`,
  `SimpleGraph.PlacementCopRobber.isEdgeCopWin_loopClosure_iff_isMonEdgeCopWin`.
-/

public section

namespace SimpleGraph

open Set

private lemma walk_mem_sector_of_avoid_parent_inter {V I : Type*} {G : SimpleGraph V}
    {T : SimpleGraph I} {hT : T.IsTree} {r_root : I} {X : I → Set V}
    (hTD : G.IsTreeDecomposition T X) {t : I} (ht : t ≠ r_root) {a b : V}
    (p : G.Walk a b) (ha : a ∈ ⋃ s ∈ hT.sector r_root t, X s)
    (hp : ∀ w ∈ p.support, w ∉ X (hT.treeParent r_root t) ∩ X t) :
    ∀ w ∈ p.support, w ∈ ⋃ s ∈ hT.sector r_root t, X s := by
  induction p with
  | nil =>
    intro w hw
    simp only [Walk.support_nil, List.mem_singleton] at hw
    rwa [hw]
  | @cons x _ _ hadj _ ih =>
    have hx_not : x ∉ X (hT.treeParent r_root t) ∩ X t := hp x (by simp)
    obtain ⟨sₓ, hsₓ, hxsₓ⟩ := mem_iUnion₂.mp ha
    obtain ⟨sₑ, hxsₑ, hysₑ⟩ := hTD.exists_bag_of_adj hadj
    have hy_sec : sₑ ∈ hT.sector r_root t := by
      by_contra hnot
      have hmem := PlacementCopRobber.treeParent_mem_support_of_mem_sector_notMem hT ht
        (hT.uniquePath sₓ sₑ) hsₓ hnot
      have hfib :=
        hT.preconnected_induce_iff_forall_isPath_subset.mp (hTD.preconnected_fiber x)
      exact hx_not ⟨hfib hxsₓ hxsₑ (hT.uniquePath_isPath _ _) hmem.2,
        hfib hxsₓ hxsₑ (hT.uniquePath_isPath _ _) hmem.1⟩
    intro w hw
    rw [Walk.support_cons, List.mem_cons] at hw
    exact hw.elim (fun h ↦ h ▸ ha)
      (ih (mem_biUnion hy_sec hysₑ) (fun u hu ↦ hp u (List.mem_cons_of_mem x hu)) w)

/-- Constructive forward implication for all `k, q : ℕ`: if `G` has `(k, q)`-bounded-depth
treewidth, then `k` cops making at most `q` placements have a monotone winning strategy in the
vertex-robber placement game on `G` (over any vertex type `V`). -/
theorem isMonVertexPlacementCopWin_of_hasBoundedDepthTreewidth {V : Type*} {G : SimpleGraph V}
    {k q : ℕ} (h : G.HasBoundedDepthTreewidth k q) : G.IsMonVertexPlacementCopWin k q := by
  classical
  obtain ⟨n, T, hT, r_root, X, hTD⟩ := hasBoundedDepthTreewidth_iff.mp h
  let pathUnion : Fin n → Set V :=
    fun t ↦ ⋃ s ∈ {s : Fin n | hT.IsAncestor r_root s t}, X s
  let M : ℕ := Finset.univ.sup (T.vertexLength r_root)
  have hmain : ∀ m : ℕ, ∀ (t : Fin n) (Y : Set V) (r_rob : V) (rem : ℕ),
      (M - T.vertexLength r_root t) * (k + 1) + (X t \ Y).ncard = m →
      Y ⊆ X t → (t ≠ r_root → X (hT.treeParent r_root t) ∩ X t ⊆ Y) →
      r_rob ∈ ⋃ s ∈ hT.sector r_root t, X s → r_rob ∉ Y →
      (∀ ℓ ∈ hT.sector r_root t,
        (X t \ Y).ncard + (pathUnion ℓ \ pathUnion t).ncard ≤ rem) →
      G.MonVertexCopWinFrom k Y r_rob rem := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro t Y r_rob rem hm hY_sub hpar hr_sec hr_nY hbud
      by_cases hfull : (X t \ Y).Nonempty
      · obtain ⟨v, hvX, hvY⟩ := hfull
        have hpos_diff : 0 < (X t \ Y).ncard :=
          (ncard_pos (hTD.finite_bag t).sdiff).mpr ⟨v, hvX, hvY⟩
        have hrem_pos : 0 < rem := by
          have := hbud t (hT.self_mem_sector r_root t)
          omega
        obtain ⟨rem', rfl⟩ : ∃ r', rem = r' + 1 := ⟨rem - 1, by omega⟩
        have hins_sub : insert v Y ⊆ X t := insert_subset hvX hY_sub
        refine .place v ((hTD.finite_bag t).subset hins_sub)
          ((ncard_le_ncard hins_sub (hTD.finite_bag t)).trans (hTD.ncard_bag_le t))
          fun r' hr' ⟨p, hp⟩ ↦ ?_
        have hr'_sec : r' ∈ ⋃ s ∈ hT.sector r_root t, X s := by
          by_cases htr : t = r_root
          · subst htr
            rw [hT.sector_root]
            obtain ⟨s, hs⟩ := hTD.isTreeDecomposition.exists_mem_of_vertex r'
            exact mem_biUnion (mem_univ s) hs
          · exact walk_mem_sector_of_avoid_parent_inter hTD.isTreeDecomposition htr p hr_sec
              (fun w hw hw_par ↦ hp w hw (hpar htr hw_par)) r' p.end_mem_support
        have hcard_step : (X t \ Y).ncard = (X t \ insert v Y).ncard + 1 := by
          rw [show X t \ Y = insert v (X t \ insert v Y) by
              ext w
              by_cases h : w = v <;> simp [h, hvX, hvY],
            ncard_insert_of_notMem (by simp) (hTD.finite_bag t).sdiff]
        exact ih ((M - T.vertexLength r_root t) * (k + 1) + (X t \ insert v Y).ncard)
          (by omega) t (insert v Y) r' rem' rfl hins_sub
          (fun htr ↦ (hpar htr).trans (subset_insert v Y)) hr'_sec hr'
          (fun ℓ hℓ ↦ by
            have := hbud ℓ hℓ
            omega)
      · have hXt_sub : X t ⊆ Y := sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp hfull)
        obtain ⟨s₀, hs₀, hrs₀⟩ := mem_iUnion₂.mp hr_sec
        obtain ⟨c, ⟨htc, hs₀c⟩, _⟩ := hT.mem_sector_ne_iff_existsUnique_child.mp
          ⟨hs₀, fun h ↦ hr_nY (hXt_sub (h ▸ hrs₀))⟩
        let Y' := X t ∩ X c
        have hpar_c : hT.treeParent r_root c = t := hT.isAncestor_treeParent_of_isChild htc
        have hwalk_sec : ∀ {r' : V} (p : G.Walk r_rob r'), (∀ w ∈ p.support, w ∉ Y') →
            ∀ w ∈ p.support, w ∈ ⋃ s ∈ hT.sector r_root c, X s :=
          fun p hp ↦
            walk_mem_sector_of_avoid_parent_inter hTD.isTreeDecomposition htc.ne_root p
              (mem_biUnion hs₀c hrs₀) fun w hw hmem ↦ hp w hw (by
                rw [hpar_c] at hmem
                exact hmem)
        refine .drop (X' := Y') (inter_subset_left.trans hXt_sub)
          ⟨(hTD.finite_bag t).inter_of_left _,
            (ncard_le_ncard inter_subset_left (hTD.finite_bag t)).trans (hTD.ncard_bag_le t)⟩
          ?_ ?_
        · rintro r' _ ⟨p, hp⟩
          refine ⟨p, fun w hw hwY ↦ ?_⟩
          obtain ⟨s_w, hs_w, hws_w⟩ := mem_iUnion₂.mp (hwalk_sec p hp w hw)
          have hwc : w ∈ X c := hT.preconnected_induce_iff_forall_isPath_subset.mp
            (hTD.isTreeDecomposition.preconnected_fiber w) hws_w (hY_sub hwY)
            (hT.uniquePath_isPath s_w t)
            (hpar_c ▸ (PlacementCopRobber.treeParent_mem_support_of_mem_sector_notMem
              hT htc.ne_root (hT.uniquePath s_w t) hs_w
              (hT.notMem_sector_of_isChild htc)).1)
          exact hp w hw ⟨hY_sub hwY, hwc⟩
        · rintro r' hr' ⟨p, hp⟩
          have hbud' : ∀ ℓ ∈ hT.sector r_root c,
              (X c \ Y').ncard + (pathUnion ℓ \ pathUnion c).ncard ≤ rem := by
            intro ℓ hℓ
            have hsub_c : X c \ Y' ⊆ pathUnion c \ pathUnion t := by
              intro w ⟨hwc, hwn⟩
              refine ⟨mem_biUnion (hT.isAncestor_refl r_root c) hwc, fun hw_pt ↦ ?_⟩
              obtain ⟨s, hst, hws⟩ := mem_iUnion₂.mp hw_pt
              have hs_not : s ∉ hT.sector r_root c :=
                fun hsc ↦ hT.notMem_sector_of_isChild htc (hT.isAncestor_trans hsc hst)
              have hwt : w ∈ X t := hT.preconnected_induce_iff_forall_isPath_subset.mp
                (hTD.isTreeDecomposition.preconnected_fiber w) hwc hws
                (hT.uniquePath_isPath c s)
                (hpar_c ▸ (PlacementCopRobber.treeParent_mem_support_of_mem_sector_notMem
                  hT htc.ne_root (hT.uniquePath c s) (hT.self_mem_sector r_root c) hs_not).2)
              exact hwn ⟨hwt, hwc⟩
            have hunion_sub : (pathUnion c \ pathUnion t) ∪ (pathUnion ℓ \ pathUnion c) ⊆
                pathUnion ℓ \ pathUnion t := by
              rintro w (⟨hwc, hwt⟩ | ⟨hwℓ, hwc⟩)
              · obtain ⟨s, hsc, hws⟩ := mem_iUnion₂.mp hwc
                exact ⟨mem_biUnion (hT.isAncestor_trans hsc hℓ) hws, hwt⟩
              · refine ⟨hwℓ, fun hwt ↦ hwc ?_⟩
                obtain ⟨s, hst, hws⟩ := mem_iUnion₂.mp hwt
                exact mem_biUnion (hT.isAncestor_trans hst htc.isAncestor) hws
            have hcard₁ := ncard_le_ncard hsub_c (hTD.finite_pathUnion c).sdiff
            have hcard₂ :
                (pathUnion c \ pathUnion t).ncard + (pathUnion ℓ \ pathUnion c).ncard ≤
                  (pathUnion ℓ \ pathUnion t).ncard := by
              rw [← ncard_union_eq (disjoint_sdiff_self_right.mono_left sdiff_subset)
                (hTD.finite_pathUnion c).sdiff (hTD.finite_pathUnion ℓ).sdiff]
              exact ncard_le_ncard hunion_sub (hTD.finite_pathUnion ℓ).sdiff
            have := hbud ℓ (hT.isAncestor_trans htc.isAncestor hℓ)
            omega
          have hM_c : T.vertexLength r_root c ≤ M := Finset.le_sup (Finset.mem_univ c)
          have hlen_c := htc.vertexLength_eq
          have hdiff_c : (X c \ Y').ncard ≤ k :=
            (ncard_le_ncard sdiff_subset (hTD.finite_bag c)).trans (hTD.ncard_bag_le c)
          have hlt_m : (M - T.vertexLength r_root c) * (k + 1) + (X c \ Y').ncard < m := by
            have : M - T.vertexLength r_root t = (M - T.vertexLength r_root c) + 1 := by omega
            rw [← hm, this, Nat.add_mul, Nat.one_mul]
            omega
          exact ih _ hlt_m c Y' r' rem rfl inter_subset_right (fun _ ↦ hpar_c ▸ Subset.rfl)
            (hwalk_sec p hp r' p.end_mem_support) hr' hbud'
  rw [isMonVertexPlacementCopWin_iff]
  intro r_rob
  obtain ⟨s₀, hs₀⟩ := hTD.isTreeDecomposition.exists_mem_of_vertex r_rob
  have hbud₀ : ∀ ℓ ∈ hT.sector r_root r_root,
      (X r_root \ ∅).ncard + (pathUnion ℓ \ pathUnion r_root).ncard ≤ q := fun ℓ _ ↦ by
    have hpu_r : pathUnion r_root = X r_root := by
      ext v
      simp [pathUnion, hT.isAncestor_root_iff]
    rw [sdiff_empty, ← ncard_union_eq (by
        rw [hpu_r]
        exact disjoint_sdiff_self_right)
        (hTD.finite_bag r_root) (hTD.finite_pathUnion ℓ).sdiff, hpu_r,
      Set.union_sdiff_cancel (subset_biUnion_of_mem (hT.isAncestor_root r_root ℓ))]
    exact hTD.ncard_path_le ℓ
  exact hmain _ r_root ∅ r_rob q rfl (empty_subset _) (fun h ↦ (h rfl).elim)
    (by
      rw [hT.sector_root]
      exact mem_biUnion (mem_univ s₀) hs₀)
    (notMem_empty r_rob) hbud₀

/-- Full biconditional between monotone `(k, q)`-cop-win in the vertex-robber placement game and
`(k, q)`-bounded-depth treewidth on finite simple graphs for all `k, q : ℕ`. -/
theorem isMonVertexPlacementCopWin_iff_hasBoundedDepthTreewidth {V : Type*} [Finite V]
    (G : SimpleGraph V) (k q : ℕ) :
    G.IsMonVertexPlacementCopWin k q ↔ G.HasBoundedDepthTreewidth k q :=
  ⟨fun h ↦ PlacementCopRobber.hasBoundedDepthTreewidth_of_isEdgeCopWin_loopClosure
      ((PlacementCopRobber.isEdgeCopWin_loopClosure_iff_isVertexPlacementCopWin G k q).mpr
        h.isVertexPlacementCopWin),
    isMonVertexPlacementCopWin_of_hasBoundedDepthTreewidth⟩

/-- Characterization of non-monotone vertex-robber `(k, q)`-cop-win via `(k, q)`-bounded-depth
treewidth on finite simple graphs for all `k, q : ℕ`. -/
theorem isVertexPlacementCopWin_iff_hasBoundedDepthTreewidth {V : Type*} [Finite V]
    (G : SimpleGraph V) (k q : ℕ) :
    G.IsVertexPlacementCopWin k q ↔ G.HasBoundedDepthTreewidth k q :=
  ⟨fun h ↦ PlacementCopRobber.hasBoundedDepthTreewidth_of_isEdgeCopWin_loopClosure
      ((PlacementCopRobber.isEdgeCopWin_loopClosure_iff_isVertexPlacementCopWin G k q).mpr h),
    fun h ↦ (isMonVertexPlacementCopWin_of_hasBoundedDepthTreewidth h).isVertexPlacementCopWin⟩

/-- Monotonicity of the vertex-robber $q$-placement $k$-cops-and-robber game on finite simple
graphs across all `k, q : ℕ`: existence of a non-monotone winning strategy implies existence of a
monotone winning strategy. -/
theorem isVertexPlacementCopWin_iff_isMonVertexPlacementCopWin {V : Type*} [Finite V]
    (G : SimpleGraph V) (k q : ℕ) :
    G.IsVertexPlacementCopWin k q ↔ G.IsMonVertexPlacementCopWin k q :=
  (isVertexPlacementCopWin_iff_hasBoundedDepthTreewidth G k q).trans
    (isMonVertexPlacementCopWin_iff_hasBoundedDepthTreewidth G k q).symm

end SimpleGraph

namespace SimpleGraph.PlacementCopRobber

/-- Constructive forward implication in the self-loop closure $G^\circ$ for all `k, q : ℕ`: if
`G` has `(k, q)`-bounded-depth treewidth, then the cop player has a monotone winning strategy in
$\mathrm{mon\text{-}CR}^k_q(G^\circ)$ (over any vertex type `V`). -/
theorem isMonEdgeCopWin_loopClosure_of_hasBoundedDepthTreewidth {V : Type*} {G : SimpleGraph V}
    {k q : ℕ} (h : G.HasBoundedDepthTreewidth k q) : IsMonEdgeCopWin (loopClosure G) k q :=
  (isMonEdgeCopWin_loopClosure_iff_isMonVertexPlacementCopWin G k q).mpr
    (SimpleGraph.isMonVertexPlacementCopWin_of_hasBoundedDepthTreewidth h)

/-- Full biconditional between $\mathrm{mon\text{-}CR}^k_q(G^\circ)$ and `(k, q)`-bounded-depth
treewidth on finite simple graphs for all `k, q : ℕ`. -/
theorem isMonEdgeCopWin_loopClosure_iff_hasBoundedDepthTreewidth {V : Type*} [Finite V]
    (G : SimpleGraph V) (k q : ℕ) :
    IsMonEdgeCopWin (loopClosure G) k q ↔ G.HasBoundedDepthTreewidth k q :=
  (isMonEdgeCopWin_loopClosure_iff_isMonVertexPlacementCopWin G k q).trans
    (SimpleGraph.isMonVertexPlacementCopWin_iff_hasBoundedDepthTreewidth G k q)

/-- Characterization of $\mathrm{CR}^k_q(G^\circ)$ via `(k, q)`-bounded-depth treewidth on finite
simple graphs for all `k, q : ℕ`. -/
theorem isEdgeCopWin_loopClosure_iff_hasBoundedDepthTreewidth {V : Type*} [Finite V]
    (G : SimpleGraph V) (k q : ℕ) :
    IsEdgeCopWin (loopClosure G) k q ↔ G.HasBoundedDepthTreewidth k q :=
  ⟨hasBoundedDepthTreewidth_of_isEdgeCopWin_loopClosure,
    fun h ↦ (isMonEdgeCopWin_loopClosure_of_hasBoundedDepthTreewidth h).isEdgeCopWin⟩

/-- Monotonicity of $\mathrm{CR}^k_q(G^\circ)$ on finite simple graphs for all `k, q : ℕ`:
existence of a non-monotone winning strategy on $G^\circ$ is equivalent to existence of a monotone
winning strategy on $G^\circ$. -/
theorem isEdgeCopWin_loopClosure_iff_isMonEdgeCopWin {V : Type*} [Finite V]
    (G : SimpleGraph V) (k q : ℕ) :
    IsEdgeCopWin (loopClosure G) k q ↔ IsMonEdgeCopWin (loopClosure G) k q :=
  (isEdgeCopWin_loopClosure_iff_hasBoundedDepthTreewidth G k q).trans
    (isMonEdgeCopWin_loopClosure_iff_hasBoundedDepthTreewidth G k q).symm

end SimpleGraph.PlacementCopRobber
