module

public import PaperLib.Geometry.Metric.TreeGraded.Geodesic

/-!
# Metric-Tree Permanence for Rooted Tree-Glued Metric Spaces

This module proves that gluing metric trees (`Metric.IsRealTree`) along a rooted tree index
`Metric.RootedTreeIndex` via positive-length edges yields a metric tree
(`TreeGluedSpace.isRealTree`, `Metric.instIsRealTreeTreeGluedSpace`). The proof evaluates Gromov
products at the root attachment basepoint in closed lowest-common-ancestor form and applies
`IsGromovHyperbolicWith.of_basepoint` with $\delta = 0$.

## Main declarations

- `Metric.TreeGluedSpace.isRealTree`: metric-tree permanence for `Metric.TreeGluedSpace D`.
- `Metric.instIsRealTreeTreeGluedSpace`: typeclass instance for `IsRealTree (TreeGluedSpace D)`.
-/

@[expose] public section

universe u

namespace Metric

namespace TreeGluedSpace

section IsRealTree

variable {I : Type u} (D : TreeGluing I)

private def rootBase : TreeGluedSpace D := piecePt D.tree.root (D.attachChild D.tree.root)

private noncomputable def vertRootDist (p : Σ j, D.X j) : ℝ :=
  vertDist D (chEnd D D.tree.root) p

private noncomputable def vertGromov (p q : Σ j, D.X j) : ℝ :=
  (vertRootDist D p + vertRootDist D q - vertDist D p q) / 2

private noncomputable def sigmaGromov (o p q : Σ j, D.X j) : ℝ :=
  @dite _ (o.1 = p.1 ∧ o.1 = q.1) (Classical.propDecidable _)
    (fun h ↦ gromovProduct o.2 (h.1 ▸ p.2) (h.2 ▸ q.2)) (fun _ ↦ 0)

private lemma sigmaGromov_same (a : I) (o x y : D.X a) :
    sigmaGromov D ⟨a, o⟩ ⟨a, x⟩ ⟨a, y⟩ = gromovProduct o x y := by
  simp [sigmaGromov]

private lemma sigmaGromov_nonneg (o p q : Σ j, D.X j) :
    0 ≤ sigmaGromov D o p q := by
  rcases o with ⟨a, ox⟩; rcases p with ⟨b, px⟩; rcases q with ⟨c, qx⟩
  by_cases h : a = b ∧ a = c
  · rcases h with ⟨rfl, rfl⟩; simp only [sigmaGromov_same]; exact gromovProduct_nonneg ox px qx
  · simp [sigmaGromov, h]

private lemma sigmaGromov_le_dist_left (a : I) (o x y : D.X a) :
    gromovProduct o x y ≤ dist o x := by
  have ht := dist_triangle o x y
  rw [gromovProduct_eq]; linarith

private lemma min_sigmaGromov_le [∀ i, IsRealTree (D.X i)] {o p q r : Σ j, D.X j}
    (hp : o.1 = p.1) (hq : o.1 = q.1) (hr : o.1 = r.1) :
    min (sigmaGromov D o p q) (sigmaGromov D o q r) ≤ sigmaGromov D o p r := by
  rcases o with ⟨a, ox⟩; rcases p with ⟨b, px⟩; rcases q with ⟨c, qx⟩; rcases r with ⟨d, rx⟩
  dsimp only at hp hq hr; subst hp; subst hq; subst hr
  simp only [sigmaGromov_same]; exact IsRealTree.min_le_gromovProduct ox px qx rx

private lemma vertRootDist_eq_upWalk (p : Σ j, D.X j) :
    vertRootDist D p =
      (upWalk D p.1 p.2 (D.tree.depth p.1)).1 +
        sigmaPieceDist D (chEnd D D.tree.root) (upWalk D p.1 p.2 (D.tree.depth p.1)).2 := by
  have hd : D.tree.lcaDepth D.tree.root p.1 = 0 := by
    have := D.tree.lcaDepth_le_left D.tree.root p.1; rw [D.tree.depth_root] at this; omega
  simp only [vertRootDist, vertDist_def, chEnd_def, hd, D.tree.depth_root, Nat.sub_zero,
    upWalk_zero]
  ring

private lemma vertRootDist_piece (a : I) (u : D.X a) :
    vertRootDist D ⟨a, u⟩ = dist u (D.attachChild a) + vertRootDist D (chEnd D a) := by
  by_cases ha : a = D.tree.root
  · subst ha; simp [vertRootDist, chEnd_def, dist_comm]
  · have hpos : 0 < D.tree.depth a :=
      Nat.pos_of_ne_zero fun h0 ↦ ha (D.tree.eq_root_of_depth_zero a h0)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
    rw [vertRootDist_eq_upWalk D ⟨a, u⟩, vertRootDist_eq_upWalk D (chEnd D a)]
    change (upWalk D a u (D.tree.depth a)).1 +
        sigmaPieceDist D (chEnd D D.tree.root) (upWalk D a u (D.tree.depth a)).2 =
      dist u (D.attachChild a) +
        ((upWalk D a (D.attachChild a) (D.tree.depth a)).1 +
          sigmaPieceDist D (chEnd D D.tree.root)
            (upWalk D a (D.attachChild a) (D.tree.depth a)).2)
    rw [hk, upWalk_succ_left D a u k, upWalk_succ_left D a (D.attachChild a) k, dist_self, zero_add]
    ring

private lemma vertRootDist_upWalk_split {p : Σ j, D.X j} {d : ℕ} (hd : d ≤ D.tree.depth p.1) :
    vertRootDist D p =
      (upWalk D p.1 p.2 (D.tree.depth p.1 - d)).1 +
        vertRootDist D (upWalk D p.1 p.2 (D.tree.depth p.1 - d)).2 := by
  set up := upWalk D p.1 p.2 (D.tree.depth p.1 - d)
  have hadd := upWalk_add D p.1 p.2 (D.tree.depth p.1 - d) d
  rw [Nat.sub_add_cancel hd] at hadd
  have hd_up : D.tree.depth up.2.1 = d := by
    simp only [up, upWalk_vert_fst]; exact D.tree.depth_ancAt hd
  rw [vertRootDist_eq_upWalk D p, vertRootDist_eq_upWalk D up.2, hd_up, hadd]; dsimp only [up]; ring

private lemma vertGromov_eq_lca (p q : Σ j, D.X j) :
    vertGromov D p q = vertRootDist D (chEnd D (D.tree.lca p.1 q.1)) +
      sigmaGromov D (chEnd D (D.tree.lca p.1 q.1))
        (upWalk D p.1 p.2 (D.tree.depth p.1 - D.tree.lcaDepth p.1 q.1)).2
        (upWalk D q.1 q.2 (D.tree.depth q.1 - D.tree.lcaDepth p.1 q.1)).2 := by
  set d := D.tree.lcaDepth p.1 q.1
  set a := D.tree.lca p.1 q.1
  have hp_sp := vertRootDist_upWalk_split D (p := p) (D.tree.lcaDepth_le_left p.1 q.1)
  have hq_sp := vertRootDist_upWalk_split D (p := q) (D.tree.lcaDepth_le_right p.1 q.1)
  set upP := upWalk D p.1 p.2 (D.tree.depth p.1 - d)
  set upQ := upWalk D q.1 q.2 (D.tree.depth q.1 - d)
  have hpa : upP.2.1 = a := by
    simp only [upP, upWalk_vert_fst, a, RootedTreeIndex.lca_def, RootedTreeIndex.ancAt_def, d]
  have hqa : upQ.2.1 = a := by
    simp only [upQ, upWalk_vert_fst, a, RootedTreeIndex.lca_def, d]
    exact (D.tree.ancAt_lcaDepth p.1 q.1).symm
  rcases hupP : upP.2 with ⟨a₁, px⟩; rcases hupQ : upQ.2 with ⟨a₂, qx⟩
  rw [hupP] at hpa hp_sp; rw [hupQ] at hqa hq_sp; dsimp only at hpa hqa
  cases hpa; cases hqa
  have hvd : vertDist D p q = upP.1 + dist px qx + upQ.1 := by
    rw [vertDist_def]; dsimp only; rw [hupP, hupQ, sigmaPieceDist_same]
  rw [vertGromov, hp_sp, hq_sp, hvd, vertRootDist_piece D a px, vertRootDist_piece D a qx,
    chEnd_def, sigmaGromov_same, gromovProduct_eq, dist_comm (D.attachChild a) px,
    dist_comm (D.attachChild a) qx]
  ring

private lemma vertRootDist_add_sigma_le {a b : I} (hab : D.tree.IsAnc a b) :
    vertRootDist D (chEnd D a) +
      sigmaPieceDist D (chEnd D a)
        (upWalk D b (D.attachChild b) (D.tree.depth b - D.tree.depth a)).2 ≤
      vertRootDist D (chEnd D b) := by
  have hsp := vertRootDist_upWalk_split D (p := chEnd D b) hab.depth_le
  set up := upWalk D b (D.attachChild b) (D.tree.depth b - D.tree.depth a)
  have hsp' : vertRootDist D (chEnd D b) = up.1 + vertRootDist D up.2 := hsp
  have hua : up.2.1 = a := by
    simp only [up, upWalk_vert_fst]; exact (D.tree.isAnc_iff_ancAt.mp hab).2
  rcases hup : up.2 with ⟨a', ux⟩; rw [hup] at hua hsp'; dsimp only at hua; subst hua
  have hnn : 0 ≤ up.1 := upWalk_cost_nonneg D (D.attachChild b) (Nat.sub_le _ _)
  have hsd : sigmaPieceDist D (chEnd D a') ⟨a', ux⟩ = dist (D.attachChild a') ux := by
    rw [chEnd_def, sigmaPieceDist_same]
  rw [hsp', hsd, vertRootDist_piece D a' ux, dist_comm]
  linarith

private lemma min_vertGromov_le_aux [∀ i, IsRealTree (D.X i)] {p q r : Σ j, D.X j}
    (hle : D.tree.lcaDepth p.1 q.1 ≤ D.tree.lcaDepth q.1 r.1) :
    min (vertGromov D p q) (vertGromov D q r) ≤ vertGromov D p r := by
  set d₁₂ := D.tree.lcaDepth p.1 q.1 with hd₁₂
  set d₂₃ := D.tree.lcaDepth q.1 r.1 with hd₂₃
  set d₁₃ := D.tree.lcaDepth p.1 r.1 with hd₁₃
  have h12_13 : d₁₂ ≤ d₁₃ := by
    have := D.tree.min_lcaDepth_le p.1 q.1 r.1; rwa [min_eq_left hle] at this
  have hmin_le : min d₁₃ d₂₃ ≤ d₁₂ := by
    simpa only [D.tree.lcaDepth_comm r.1 q.1] using D.tree.min_lcaDepth_le p.1 r.1 q.1
  have hsame : d₁₂ = d₁₃ → d₁₂ = d₂₃ →
      min (vertGromov D p q) (vertGromov D q r) ≤ vertGromov D p r := by
    intro h13 h23
    have ha13 : D.tree.lca p.1 r.1 = D.tree.lca p.1 q.1 := by
      rw [RootedTreeIndex.lca_def, RootedTreeIndex.lca_def, ← hd₁₃, ← hd₁₂, h13]
    have ha23 : D.tree.lca q.1 r.1 = D.tree.lca p.1 q.1 := by
      rw [RootedTreeIndex.lca_def, RootedTreeIndex.lca_def, ← hd₂₃, ← h23]
      exact (D.tree.ancAt_lcaDepth p.1 q.1).symm
    rw [vertGromov_eq_lca D p q, vertGromov_eq_lca D q r, vertGromov_eq_lca D p r,
      ha13, ha23, ← hd₁₂, ← hd₂₃, ← hd₁₃, ← h13, ← h23]
    refine (min_add_add_left _ _ _).le.trans (add_le_add_right (min_sigmaGromov_le D ?_ ?_ ?_) _)
    · simp only [chEnd_def, upWalk_vert_fst, RootedTreeIndex.lca_def, RootedTreeIndex.ancAt_def,
        hd₁₂]
    · simp only [chEnd_def, upWalk_vert_fst, RootedTreeIndex.lca_def, hd₁₂]
      exact D.tree.ancAt_lcaDepth p.1 q.1
    · simp only [chEnd_def, upWalk_vert_fst, RootedTreeIndex.lca_def]
      rw [← hd₁₂, h13, hd₁₃]; exact D.tree.ancAt_lcaDepth p.1 r.1
  rcases (by omega : d₁₂ = d₁₃ ∨ d₁₂ = d₂₃) with h13 | h23
  · rcases eq_or_lt_of_le hle with h23 | hlt
    · exact hsame h13 h23
    · refine (min_le_left _ _).trans ?_
      have ha13 : D.tree.lca p.1 r.1 = D.tree.lca p.1 q.1 := by
        rw [RootedTreeIndex.lca_def, RootedTreeIndex.lca_def, ← hd₁₃, ← hd₁₂, h13]
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d₂₃ - d₁₂ ≠ 0)
      have hq_add := upWalk_add D q.1 q.2 (D.tree.depth q.1 - d₂₃) (d₂₃ - d₁₂)
      have hr_add := upWalk_add D r.1 r.2 (D.tree.depth r.1 - d₂₃) (d₂₃ - d₁₂)
      have hql := D.tree.lcaDepth_le_left q.1 r.1; have hrr := D.tree.lcaDepth_le_right q.1 r.1
      rw [show D.tree.depth q.1 - d₂₃ + (d₂₃ - d₁₂) = D.tree.depth q.1 - d₁₂ by omega] at hq_add
      rw [show D.tree.depth r.1 - d₂₃ + (d₂₃ - d₁₂) = D.tree.depth r.1 - d₁₂ by omega] at hr_add
      have hqbrb : (upWalk D q.1 q.2 (D.tree.depth q.1 - d₂₃)).2.1 =
          (upWalk D r.1 r.2 (D.tree.depth r.1 - d₂₃)).2.1 := by
        simp only [upWalk_vert_fst]; exact D.tree.ancAt_lcaDepth q.1 r.1
      have hqa_ra : (upWalk D q.1 q.2 (D.tree.depth q.1 - d₁₂)).2 =
          (upWalk D r.1 r.2 (D.tree.depth r.1 - d₁₂)).2 := by
        rw [hq_add, hr_add]; dsimp only; rw [hn]; exact (upWalk_succ_eq_of_fst_eq D hqbrb n).1
      rw [vertGromov_eq_lca D p q, vertGromov_eq_lca D p r, ha13, ← hd₁₂, ← hd₁₃, ← h13, hqa_ra]
  · rcases eq_or_lt_of_le h12_13 with h13 | hlt
    · exact hsame h13 h23
    · refine (min_le_left _ _).trans ?_
      set a := D.tree.lca p.1 q.1 with ha_def
      set b := D.tree.lca p.1 r.1 with hb_def
      have hdb : D.tree.depth b = d₁₃ := D.tree.depth_ancAt (D.tree.lcaDepth_le_left p.1 r.1)
      have hda : D.tree.depth a = d₁₂ := D.tree.depth_ancAt (D.tree.lcaDepth_le_left p.1 q.1)
      have hab : D.tree.IsAnc a b := D.tree.isAnc_iff_ancAt.mpr ⟨by omega, by
        rw [RootedTreeIndex.ancAt_def, hdb, hda, hb_def, ha_def, RootedTreeIndex.lca_def,
          RootedTreeIndex.lca_def, ← hd₁₃, ← hd₁₂]
        exact D.tree.anc_ancAt hlt.le (D.tree.lcaDepth_le_left p.1 r.1)⟩
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d₁₃ - d₁₂ ≠ 0)
      have hp_add := upWalk_add D p.1 p.2 (D.tree.depth p.1 - d₁₃) (d₁₃ - d₁₂)
      have hpl := D.tree.lcaDepth_le_left p.1 r.1
      rw [show D.tree.depth p.1 - d₁₃ + (d₁₃ - d₁₂) = D.tree.depth p.1 - d₁₂ by omega] at hp_add
      have hpb_fst : (upWalk D p.1 p.2 (D.tree.depth p.1 - d₁₃)).2.1 = b := by
        rw [upWalk_vert_fst, hb_def, RootedTreeIndex.lca_def, RootedTreeIndex.ancAt_def, ← hd₁₃]
      have hpa_eq : (upWalk D p.1 p.2 (D.tree.depth p.1 - d₁₂)).2 =
          (upWalk D b (D.attachChild b) (D.tree.depth b - D.tree.depth a)).2 := by
        rw [hp_add]; dsimp only; rw [hdb, hda, hn]
        exact (upWalk_succ_eq_of_fst_eq D (q := ⟨b, D.attachChild b⟩) hpb_fst n).1
      have hsg_le : sigmaGromov D (chEnd D a)
          (upWalk D p.1 p.2 (D.tree.depth p.1 - d₁₂)).2
          (upWalk D q.1 q.2 (D.tree.depth q.1 - d₁₂)).2 ≤
          sigmaPieceDist D (chEnd D a)
            (upWalk D b (D.attachChild b) (D.tree.depth b - D.tree.depth a)).2 := by
        rw [hpa_eq]
        set ub := (upWalk D b (D.attachChild b) (D.tree.depth b - D.tree.depth a)).2
        set uq := (upWalk D q.1 q.2 (D.tree.depth q.1 - d₁₂)).2
        have hub : ub.1 = a := by
          simp only [ub, upWalk_vert_fst]; exact (D.tree.isAnc_iff_ancAt.mp hab).2
        have huq : uq.1 = a := by
          rw [ show uq.1 = D.tree.anc (D.tree.depth q.1 - d₁₂) q.1 from upWalk_vert_fst D _ _ _,
            ha_def, RootedTreeIndex.lca_def, hd₁₂]
          exact (D.tree.ancAt_lcaDepth p.1 q.1).symm
        rcases hub_eq : ub with ⟨a₁, bx⟩; rcases huq_eq : uq with ⟨a₂, qx⟩
        rw [hub_eq] at hub; rw [huq_eq] at huq; dsimp only at hub huq
        cases hub; cases huq
        rw [chEnd_def, sigmaGromov_same, sigmaPieceDist_same]
        exact sigmaGromov_le_dist_left D a (D.attachChild a) bx qx
      have hnn := sigmaGromov_nonneg D (chEnd D b)
        (upWalk D p.1 p.2 (D.tree.depth p.1 - d₁₃)).2
        (upWalk D r.1 r.2 (D.tree.depth r.1 - d₁₃)).2
      have hstep := vertRootDist_add_sigma_le D hab
      rw [vertGromov_eq_lca D p q, vertGromov_eq_lca D p r, ← ha_def, ← hb_def, ← hd₁₂, ← hd₁₃]
      linarith

private lemma min_vertGromov_le [∀ i, IsRealTree (D.X i)] (p q r : Σ j, D.X j) :
    min (vertGromov D p q) (vertGromov D q r) ≤ vertGromov D p r := by
  have hcomm : ∀ u v, vertGromov D u v = vertGromov D v u := fun u v ↦ by
    simp only [vertGromov, vertDist_comm]; ring
  rcases le_total (D.tree.lcaDepth p.1 q.1) (D.tree.lcaDepth q.1 r.1) with h | h
  · exact min_vertGromov_le_aux D h
  · rw [hcomm p r, hcomm p q, hcomm q r, min_comm]
    exact min_vertGromov_le_aux D (by simpa only [D.tree.lcaDepth_comm] using h)

private def projVert : TreeGluedSpace D → Σ j, D.X j
  | piecePt i p => ⟨i, p⟩
  | edgePt i _ _ _ => chEnd D i

private lemma dist_rootBase_piecePt (p : Σ j, D.X j) :
    dist (rootBase D) (piecePt p.1 p.2) = vertRootDist D p := by
  simp [rootBase, vertRootDist, chEnd_def]

private lemma dist_rootBase_edgePt {i : I} (hi : i ≠ D.tree.root) {t : ℝ}
    (ht : 0 < t ∧ t < D.edgeLen i) :
    dist (rootBase D) (edgePt i hi t ht) = t + vertRootDist D (parEnd D i) ∧
      vertRootDist D (chEnd D i) = vertRootDist D (parEnd D i) + D.edgeLen i := by
  have hne : ∀ k hk a ha b hb, rootBase D = edgePt k hk a ha →
      edgePt i hi t ht = edgePt k hk b hb → False := by rintro _ _ _ _ _ _ ⟨⟩
  have hna : ¬ D.tree.IsAnc i D.tree.root := fun h ↦ hi (by
    have := h.depth_le; rw [D.tree.depth_root] at this
    exact D.tree.eq_root_of_depth_zero i (by omega))
  have hd : dist (rootBase D) (edgePt i hi t ht) = t + vertRootDist D (parEnd D i) := by
    rw [dist_eq_selectPortal D hne, rootBase]
    simp only [selectPortal_piecePt, selectPortal_edgePt, lowerIdx_piecePt, hna, decide_false,
      portalPairDist_def, portal_piecePt, portal_edgePt_false, zero_add, add_comm]
    rfl
  have hch : vertRootDist D (chEnd D i) = vertRootDist D (parEnd D i) + D.edgeLen i := by
    simp only [vertRootDist]
    rw [vertDist_comm D _ (chEnd D i), vertDist_chEnd_of_not_isAnc D hi hna,
      vertDist_comm D (parEnd D i), add_comm]
  exact ⟨hd, hch⟩

private lemma gromovProduct_rootBase_piecePt_edgePt (i j : I) (p : D.X i) (hj : j ≠ D.tree.root)
    (s : ℝ) (hs : 0 < s ∧ s < D.edgeLen j) :
    gromovProduct (rootBase D) (piecePt i p) (edgePt j hj s hs) =
      min (min (dist (rootBase D) (piecePt i p)) (dist (rootBase D) (edgePt j hj s hs)))
        (vertGromov D ⟨i, p⟩ (chEnd D j)) := by
  have hvg_le_left : ∀ u v : Σ k, D.X k, vertGromov D u v ≤ vertRootDist D u := fun u v ↦ by
    have ht := vertDist_triangle D (chEnd D D.tree.root) u v
    simp only [vertGromov, vertRootDist]; linarith
  have hvg_le_right : ∀ u v : Σ k, D.X k, vertGromov D u v ≤ vertRootDist D v := fun u v ↦ by
    have ht := vertDist_triangle D (chEnd D D.tree.root) v u
    have hc := vertDist_comm D v u
    simp only [vertGromov, vertRootDist]; linarith
  obtain ⟨hdy, hch⟩ := dist_rootBase_edgePt D hj hs
  have hdx := dist_rootBase_piecePt D ⟨i, p⟩
  have hne : ∀ k hk a ha b hb, piecePt (D := D) i p = edgePt k hk a ha →
      edgePt j hj s hs = edgePt k hk b hb → False := by rintro _ _ _ _ _ _ ⟨⟩
  rw [gromovProduct_eq, dist_eq_selectPortal D hne, selectPortal_piecePt, selectPortal_edgePt,
    lowerIdx_piecePt, hdx, hdy]
  by_cases hji : D.tree.IsAnc j i
  · simp only [hji, decide_true, portalPairDist_def, portal_piecePt, portal_edgePt_true, zero_add]
    have hna_r : ¬ D.tree.IsAnc j D.tree.root := fun h ↦ hj (by
      have := h.depth_le; rw [D.tree.depth_root] at this
      exact D.tree.eq_root_of_depth_zero j (by omega))
    have hsp1 : vertRootDist D ⟨i, p⟩ =
        vertDist D ⟨i, p⟩ (chEnd D j) + D.edgeLen j + vertRootDist D (parEnd D j) := by
      simp only [vertRootDist]
      rw [vertDist_comm D _ ⟨i, p⟩, vertDist_split_edge D hj hji hna_r,
        vertDist_comm D (parEnd D j)]
    have hvg : vertGromov D ⟨i, p⟩ (chEnd D j) = vertRootDist D (chEnd D j) := by
      rw [vertGromov, hsp1, hch]; ring
    rw [hvg]
    have h1 : s + vertRootDist D (parEnd D j) ≤ vertRootDist D ⟨i, p⟩ := by
      have := vertDist_nonneg D ⟨i, p⟩ (chEnd D j); linarith [hs.2]
    have h2 : s + vertRootDist D (parEnd D j) ≤ vertRootDist D (chEnd D j) := by linarith [hs.2]
    rw [min_eq_right h1, min_eq_left h2, hsp1]; ring
  · simp only [hji, decide_false, portalPairDist_def, portal_piecePt, portal_edgePt_false, zero_add]
    have hvg : vertGromov D ⟨i, p⟩ (chEnd D j) = vertGromov D ⟨i, p⟩ (parEnd D j) := by
      simp only [vertGromov]
      rw [vertDist_comm D ⟨i, p⟩ (chEnd D j), vertDist_chEnd_of_not_isAnc D hj hji,
        vertDist_comm D (parEnd D j) ⟨i, p⟩, hch]; ring
    rw [hvg]
    have h1 : vertGromov D ⟨i, p⟩ (parEnd D j) ≤ vertRootDist D ⟨i, p⟩ := hvg_le_left _ _
    have h2 : vertGromov D ⟨i, p⟩ (parEnd D j) ≤ s + vertRootDist D (parEnd D j) := by
      linarith [hvg_le_right ⟨i, p⟩ (parEnd D j), hs.1]
    rw [min_eq_right (le_min h1 h2)]; dsimp only [vertGromov]; ring

private lemma gromovProduct_rootBase_eq (x y : TreeGluedSpace D) :
    gromovProduct (rootBase D) x y =
      min (min (dist (rootBase D) x) (dist (rootBase D) y))
        (vertGromov D (projVert D x) (projVert D y)) := by
  have hle_vg : ∀ p : Σ j, D.X j, vertGromov D p p = vertRootDist D p := fun p ↦ by
    simp only [vertGromov, vertDist_self]; ring
  have hvg_le_left : ∀ p q : Σ j, D.X j, vertGromov D p q ≤ vertRootDist D p := fun p q ↦ by
    have ht := vertDist_triangle D (chEnd D D.tree.root) p q
    simp only [vertGromov, vertRootDist]; linarith
  have hvg_le_right : ∀ p q : Σ j, D.X j, vertGromov D p q ≤ vertRootDist D q := fun p q ↦ by
    have ht := vertDist_triangle D (chEnd D D.tree.root) q p
    have hc := vertDist_comm D q p
    simp only [vertGromov, vertRootDist]; linarith
  cases x with
  | piecePt i p =>
    cases y with
    | piecePt j q =>
      have hdx := dist_rootBase_piecePt D ⟨i, p⟩
      have hdy := dist_rootBase_piecePt D ⟨j, q⟩
      have hxy : dist (piecePt (D := D) i p) (piecePt j q) = vertDist D ⟨i, p⟩ ⟨j, q⟩ :=
        dist_piecePt_piecePt D i j p q
      have hgp : gromovProduct (rootBase D) (piecePt i p) (piecePt j q) =
          vertGromov D ⟨i, p⟩ ⟨j, q⟩ := by
        rw [gromovProduct_eq, hdx, hdy, hxy]; rfl
      rw [hgp, projVert, projVert, hdx, hdy,
        min_eq_right (le_min (hvg_le_left ⟨i, p⟩ ⟨j, q⟩) (hvg_le_right ⟨i, p⟩ ⟨j, q⟩))]
    | edgePt j hj s hs =>
      exact gromovProduct_rootBase_piecePt_edgePt D i j p hj s hs
  | edgePt i hi t ht =>
    cases y with
    | piecePt j q =>
      rw [gromovProduct_comm, gromovProduct_rootBase_piecePt_edgePt D j i q hi t ht,
        min_comm (dist (rootBase D) (piecePt j q)), projVert, projVert]
      have hcomm : vertGromov D ⟨j, q⟩ (chEnd D i) = vertGromov D (chEnd D i) ⟨j, q⟩ := by
        simp only [vertGromov, vertDist_comm]; ring
      rw [hcomm]
    | edgePt j hj s hs =>
      obtain ⟨hdx, hch_i⟩ := dist_rootBase_edgePt D hi ht
      obtain ⟨hdy, hch_j⟩ := dist_rootBase_edgePt D hj hs
      by_cases hij_eq : i = j
      · subst hij_eq
        rw [gromovProduct_eq, dist_edgePt_same, projVert, projVert, hle_vg, hdx, hdy, hch_i]
        rcases le_total t s with hts | hst
        · have hm1 : min (t + vertRootDist D (parEnd D i)) (s + vertRootDist D (parEnd D i)) =
              t + vertRootDist D (parEnd D i) := min_eq_left (by linarith)
          have hm2 : min (t + vertRootDist D (parEnd D i))
              (vertRootDist D (parEnd D i) + D.edgeLen i) =
              t + vertRootDist D (parEnd D i) := min_eq_left (by linarith [ht.2])
          rw [abs_of_nonpos (by linarith), hm1, hm2]; ring
        · have hm1 : min (t + vertRootDist D (parEnd D i)) (s + vertRootDist D (parEnd D i)) =
              s + vertRootDist D (parEnd D i) := min_eq_right (by linarith)
          have hm2 : min (s + vertRootDist D (parEnd D i))
              (vertRootDist D (parEnd D i) + D.edgeLen i) =
              s + vertRootDist D (parEnd D i) := min_eq_left (by linarith [hs.2])
          rw [abs_of_nonneg (by linarith), hm1, hm2]; ring
      · have hne : ∀ k hk a ha b hb, edgePt (D := D) i hi t ht = edgePt k hk a ha →
            edgePt j hj s hs = edgePt k hk b hb → False := by
          rintro k hk a ha b hb ⟨⟩ ⟨⟩; exact hij_eq rfl
        rw [gromovProduct_eq, dist_eq_selectPortal D hne, selectPortal_edgePt, selectPortal_edgePt,
          lowerIdx_edgePt, lowerIdx_edgePt, projVert, projVert, hdx, hdy]
        by_cases hij : D.tree.IsAnc i j
        · have hnji : ¬ D.tree.IsAnc j i := fun h ↦ hij_eq (D.tree.isAnc_antisymm hij h)
          simp only [hij, hnji, decide_true, decide_false, portalPairDist_def, portal_edgePt_true,
            portal_edgePt_false]
          have hna_r : ¬ D.tree.IsAnc i D.tree.root := fun h ↦ hi (by
            have := h.depth_le; rw [D.tree.depth_root] at this
            exact D.tree.eq_root_of_depth_zero i (by omega))
          have hipj : D.tree.IsAnc i (D.tree.parent j) := D.tree.isAnc_parent_of_ne hij hij_eq
          have hchj_sp : vertRootDist D (chEnd D j) =
              vertDist D (chEnd D i) (chEnd D j) + D.edgeLen i + vertRootDist D (parEnd D i) := by
            simp only [vertRootDist]
            rw [vertDist_comm D _ (chEnd D j), vertDist_split_edge D hi hij hna_r,
              vertDist_comm D (chEnd D j) (chEnd D i), vertDist_comm D (parEnd D i)]
          have hvg : vertGromov D (chEnd D i) (chEnd D j) = vertRootDist D (chEnd D i) := by
            rw [vertGromov, hchj_sp, hch_i]; ring
          have hpj : vertRootDist D (parEnd D j) =
              vertRootDist D (chEnd D i) + vertDist D (chEnd D i) (parEnd D j) := by
            have hsp : vertRootDist D (parEnd D j) =
                vertDist D (parEnd D j) (chEnd D i) + D.edgeLen i +
                  vertRootDist D (parEnd D i) := by
              simp only [vertRootDist]
              rw [vertDist_comm D _ (parEnd D j), vertDist_split_edge D hi hipj hna_r,
                vertDist_comm D (parEnd D i)]
            rw [hsp, hch_i, vertDist_comm D (parEnd D j)]; ring
          rw [hvg, hpj, hch_i]
          have hnn := vertDist_nonneg D (chEnd D i) (parEnd D j)
          have hm1 : min (t + vertRootDist D (parEnd D i))
              (s + (vertRootDist D (parEnd D i) + D.edgeLen i +
                vertDist D (chEnd D i) (parEnd D j))) = t + vertRootDist D (parEnd D i) :=
            min_eq_left (by linarith [ht.2, hs.1])
          have hm2 : min (t + vertRootDist D (parEnd D i))
              (vertRootDist D (parEnd D i) + D.edgeLen i) = t + vertRootDist D (parEnd D i) :=
            min_eq_left (by linarith [ht.2])
          rw [hm1, hm2]; ring
        · by_cases hji : D.tree.IsAnc j i
          · simp only [hij, hji, decide_false, decide_true, portalPairDist_def, portal_edgePt_false,
              portal_edgePt_true]
            have hna_r : ¬ D.tree.IsAnc j D.tree.root := fun h ↦ hj (by
              have := h.depth_le; rw [D.tree.depth_root] at this
              exact D.tree.eq_root_of_depth_zero j (by omega))
            have hjpi : D.tree.IsAnc j (D.tree.parent i) :=
              D.tree.isAnc_parent_of_ne hji (Ne.symm hij_eq)
            have hchi_sp : vertRootDist D (chEnd D i) =
                vertDist D (chEnd D i) (chEnd D j) + D.edgeLen j + vertRootDist D (parEnd D j) := by
              simp only [vertRootDist]
              rw [vertDist_comm D _ (chEnd D i), vertDist_split_edge D hj hji hna_r,
                vertDist_comm D (parEnd D j)]
            have hvg : vertGromov D (chEnd D i) (chEnd D j) = vertRootDist D (chEnd D j) := by
              rw [vertGromov, hchi_sp, hch_j]; ring
            have hpi : vertRootDist D (parEnd D i) =
                vertRootDist D (chEnd D j) + vertDist D (parEnd D i) (chEnd D j) := by
              have hsp : vertRootDist D (parEnd D i) =
                  vertDist D (parEnd D i) (chEnd D j) + D.edgeLen j +
                    vertRootDist D (parEnd D j) := by
                simp only [vertRootDist]
                rw [vertDist_comm D _ (parEnd D i), vertDist_split_edge D hj hjpi hna_r,
                  vertDist_comm D (parEnd D j)]
              rw [hsp, hch_j]; ring
            rw [hvg, hpi, hch_j]
            have hnn := vertDist_nonneg D (parEnd D i) (chEnd D j)
            have hm1 : min (t + (vertRootDist D (parEnd D j) + D.edgeLen j +
                vertDist D (parEnd D i) (chEnd D j))) (s + vertRootDist D (parEnd D j)) =
                s + vertRootDist D (parEnd D j) := min_eq_right (by linarith [hs.2, ht.1])
            have hm2 : min (s + vertRootDist D (parEnd D j))
                (vertRootDist D (parEnd D j) + D.edgeLen j) = s + vertRootDist D (parEnd D j) :=
              min_eq_left (by linarith [hs.2])
            rw [hm1, hm2]; ring
          · simp only [hij, hji, decide_false, portalPairDist_def, portal_edgePt_false]
            have hvg : vertGromov D (chEnd D i) (chEnd D j) =
                vertGromov D (parEnd D i) (parEnd D j) := by
              simp only [vertGromov]
              rw [vertDist_chEnd_of_not_isAnc D hi hij, vertDist_comm D (parEnd D i) (chEnd D j),
                vertDist_chEnd_of_not_isAnc D hj (fun h ↦ hji (D.tree.isAnc_trans h ⟨1, rfl⟩)),
                vertDist_comm D (parEnd D j) (parEnd D i), hch_i, hch_j]; ring
            rw [hvg]
            have h1 : vertGromov D (parEnd D i) (parEnd D j) ≤ t + vertRootDist D (parEnd D i) := by
              linarith [hvg_le_left (parEnd D i) (parEnd D j), ht.1]
            have h2 : vertGromov D (parEnd D i) (parEnd D j) ≤ s + vertRootDist D (parEnd D j) := by
              linarith [hvg_le_right (parEnd D i) (parEnd D j), hs.1]
            rw [min_eq_right (le_min h1 h2)]; dsimp only [vertGromov]; ring

/-- **Metric-Tree Permanence**: if every piece `D.X i` is a metric tree (`Metric.IsRealTree`),
then the tree-glued space `Metric.TreeGluedSpace D` is a metric tree. -/
theorem isRealTree [∀ i, IsRealTree (D.X i)] : IsRealTree (TreeGluedSpace D) where
  toIsGeodesicSpace := isGeodesicSpace D
  isGromovHyperbolicWith_zero := by
    simpa only [mul_zero] using
      IsGromovHyperbolicWith.of_basepoint le_rfl (rootBase D) fun x y z ↦ by
        rw [sub_zero, gromovProduct_rootBase_eq, gromovProduct_rootBase_eq,
          gromovProduct_rootBase_eq]
        refine le_min (le_min ?_ ?_) ?_
        · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
        · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
        · exact (min_le_min (min_le_right _ _) (min_le_right _ _)).trans
            (min_vertGromov_le D _ _ _)

end IsRealTree

end TreeGluedSpace

/-- Typeclass instance witnessing that gluing metric trees produces a metric tree. -/
instance instIsRealTreeTreeGluedSpace {I : Type u} (D : TreeGluing I) [∀ i, IsRealTree (D.X i)] :
    IsRealTree (TreeGluedSpace D) :=
  TreeGluedSpace.isRealTree D

end Metric
