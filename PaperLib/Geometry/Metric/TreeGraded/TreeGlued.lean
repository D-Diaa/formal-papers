module

public import PaperLib.Geometry.Metric.TreeGraded.GluedRealTree

/-!
# Rooted Tree-Glued Spaces: Piece-Replacement Tree-Product Permanence and Witnesses

This module publicly re-exports the rooted tree-glued metric space hierarchy (`RootedTree`,
`GluedMetric`, `Geodesic`, `GluedRealTree`) and proves sharp quantitative piece-replacement
tree-product embedding permanence together with a concrete `[Nontrivial]` two-line witness:

1. `TreeGluedSpace.admitsTreeProductEmbeddingWith_of_uniform`: if `0 < δ` lower-bounds all
   non-root gluing edge lengths of `D`, `1 ≤ m`, `1 ≤ L`, `0 ≤ C`, and every piece `D.X i`
   uniformly admits a rank-`m` `(L, C)`-quasi-isometric metric-tree-product embedding, then
   `TreeGluedSpace D` admits a rank-`m` `(max (m * L) (L + 2 * C / δ), C)`-quasi-isometric
   metric-tree-product embedding.
2. `TreeGluedSpace.admitsTreeProductEmbeddingWith_zero_of_uniform`: in the bounded-piece `m = 0`
   regime (`1 ≤ L`, `0 ≤ C`), collapsing pieces to `PUnit` along `D.tree` with edge lengths
   `D.edgeLen i + L * C` yields a rank-`1` `(1 + L * C / δ, L * C)`-quasi-isometric metric-tree
   embedding.
3. `TreeGluedSpace.admitsTreeProductEmbedding_of_uniform`: combined qualitative theorem of rank
   `max m 1` for arbitrary `m : ℕ`.
4. `Metric.twoRealTreeIndex`, `Metric.twoRealGluing`: concrete `[Nontrivial]` witness gluing two
   copies of `ℝ` at `0` by a unit edge, proved to be a metric tree and tree-graded.

## Main declarations

- `Metric.TreeGluedSpace.admitsTreeProductEmbeddingWith_of_uniform`
- `Metric.TreeGluedSpace.admitsTreeProductEmbeddingWith_zero_of_uniform`
- `Metric.TreeGluedSpace.admitsTreeProductEmbedding_of_uniform`
- `Metric.twoRealTreeIndex`, `Metric.twoRealGluing`, `Metric.instNontrivialTwoRealGluing`,
  `Metric.isRealTree_twoRealGluing`, `Metric.isTreeGradedSpace_twoRealGluing`,
  `Metric.dist_twoRealGluing_zeros`
-/

@[expose] public section

open Set

universe u

namespace Metric

namespace TreeGluedSpace

section TreeProductPermanence

variable {I : Type u} (D : TreeGluing I)

private lemma rescaled_edgePt_mem {ℓ L C t : ℝ} (hℓ : 0 < ℓ) (hL : 1 ≤ L) (hC : 0 ≤ C)
    (ht : 0 < t ∧ t < ℓ) : 0 < t * (L * ℓ + C) / ℓ ∧ t * (L * ℓ + C) / ℓ < L * ℓ + C := by
  have hℓ' : 0 < L * ℓ + C := by nlinarith
  exact ⟨div_pos (mul_pos ht.1 hℓ') hℓ,
    (div_lt_iff₀ hℓ).mpr (by rw [mul_comm (L * ℓ + C) ℓ]; exact mul_lt_mul_of_pos_right ht.2 hℓ')⟩

private lemma selectPortal_congr {D' : TreeGluing I} (htree : D'.tree = D.tree)
    {x y : TreeGluedSpace D} {x' y' : TreeGluedSpace D'}
    (hx_idx : lowerIdx D' x' = lowerIdx D x) (hy_idx : lowerIdx D' y' = lowerIdx D y)
    (hx_piece : (∃ i p, x = piecePt i p) ↔ ∃ i p', x' = piecePt i p') :
    selectPortal D' x' y' = selectPortal D x y := by
  cases x with
  | piecePt i p =>
    obtain ⟨j, p', rfl⟩ := hx_piece.mp ⟨i, p, rfl⟩; rfl
  | edgePt i hi t ht =>
    cases x' with
    | piecePt j p' => exfalso; obtain ⟨k, q, hk⟩ := hx_piece.mpr ⟨j, p', rfl⟩; cases hk
    | edgePt j hj t' ht' =>
      have hji : j = i := by simpa only [lowerIdx_edgePt] using hx_idx
      subst hji
      by_cases h : D.tree.IsAnc j (lowerIdx D y)
      · have h' : D'.tree.IsAnc j (lowerIdx D' y') := by rwa [htree, hy_idx]
        simp only [selectPortal_edgePt, h, h', decide_true]
      · have h' : ¬ D'.tree.IsAnc j (lowerIdx D' y') := by rwa [htree, hy_idx]
        simp only [selectPortal_edgePt, h, h', decide_false]

/-- **Sharp Piece-Replacement Tree-Product Permanence** (`1 ≤ m`): if `0 < δ` lower-bounds every
non-root gluing edge length of `D`, `1 ≤ m`, `1 ≤ L`, `0 ≤ C`, and every piece `D.X i` admits a
rank-`m` `(L, C)`-quasi-isometric metric-tree-product embedding, then `TreeGluedSpace D` admits a
rank-`m` `(max (m * L) (L + 2 * C / δ), C)`-quasi-isometric metric-tree-product embedding. -/
theorem admitsTreeProductEmbeddingWith_of_uniform {m : ℕ} (hm : 1 ≤ m) {δ L C : ℝ}
    (hδ : 0 < δ) (hedge : ∀ i, i ≠ D.tree.root → δ ≤ D.edgeLen i)
    (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hX : ∀ i, AdmitsTreeProductEmbeddingWith.{u} m L C (D.X i)) :
    AdmitsTreeProductEmbeddingWith.{u} m (max ((m : ℝ) * L) (L + 2 * C / δ)) C
      (TreeGluedSpace D) := by
  classical
  choose T instT hne htree f hf using hX
  let _ : ∀ i j, MetricSpace (T i j) := instT
  have _ : ∀ i j, IsRealTree (T i j) := htree
  have hL_pos : 0 < L := zero_lt_one.trans_le hL
  let Dj : Fin m → TreeGluing I := fun j ↦
    { tree := D.tree
      X := fun i ↦ T i j
      instMetric := fun i ↦ instT i j
      attachChild := fun i ↦ f i (D.attachChild i) j
      attachParent := fun i ↦ f (D.tree.parent i) (D.attachParent i) j
      edgeLen := fun i ↦ L * D.edgeLen i + C
      edgeLen_pos := fun i hi ↦ by
        have hmpos := mul_pos hL_pos (D.edgeLen_pos i hi)
        linarith }
  let F : TreeGluedSpace D → ∀ j : Fin m, TreeGluedSpace (Dj j) := fun x j ↦
    match x with
    | piecePt i p => piecePt i (f i p j)
    | edgePt i hi t ht =>
      edgePt i hi (t * (L * D.edgeLen i + C) / D.edgeLen i)
        (rescaled_edgePt_mem (D.edgeLen_pos i hi) hL hC ht)
  have hne_glued : ∀ j, Nonempty (TreeGluedSpace (Dj j)) :=
    fun j ↦ ⟨piecePt D.tree.root (Classical.choice (hne D.tree.root j))⟩
  have htree_glued : ∀ j, IsRealTree (TreeGluedSpace (Dj j)) :=
    fun j ↦ isRealTree (Dj j)
  set K : ℝ := max ((m : ℝ) * L) (L + 2 * C / δ)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hK_ge_mL : (m : ℝ) * L ≤ K := le_max_left _ _
  have hK_ge_edge : L + 2 * C / δ ≤ K := le_max_right _ _
  have hK_ge_one : 1 ≤ K := (by nlinarith : 1 ≤ (m : ℝ) * L).trans hK_ge_mL
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge_one
  have hscale_bounds : ∀ {i : I} (hi : i ≠ D.tree.root),
      L ≤ (L * D.edgeLen i + C) / D.edgeLen i ∧ (L * D.edgeLen i + C) / D.edgeLen i ≤ K := by
    intro i hi
    have hℓ := D.edgeLen_pos i hi
    have hδi := hedge i hi
    have hdiv : C / D.edgeLen i ≤ C / δ :=
      div_le_div_of_nonneg_left hC hδ hδi
    have hsplit : (L * D.edgeLen i + C) / D.edgeLen i = L + C / D.edgeLen i := by
      rw [add_div, mul_div_cancel_right₀ L hℓ.ne']
    have h2div : C / δ ≤ 2 * C / δ := by rw [mul_div_assoc]; linarith [div_nonneg hC hδ.le]
    rw [hsplit]
    exact ⟨by linarith [div_nonneg hC hℓ.le],
      (by linarith : L + C / D.edgeLen i ≤ L + 2 * C / δ).trans hK_ge_edge⟩
  have hf_coord_le : ∀ (i : I) (x y : D.X i) (j : Fin m),
      dist (f i x j) (f i y j) ≤ L * dist x y + C :=
    fun i x y j ↦ (dist_le_pi_dist (f i x) (f i y) j).trans ((hf i).dist_le x y)
  have hf_sum_ge : ∀ (i : I) (x y : D.X i),
      L⁻¹ * dist x y - C ≤ ∑ j : Fin m, dist (f i x j) (f i y j) := by
    intro i x y
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun j : Fin m ↦ dist (f i x j) (f i y j))
    have hpi : dist (f i x) (f i y) = dist (f i x j₀) (f i y j₀) := by
      refine le_antisymm ((dist_pi_le_iff dist_nonneg).mpr fun j ↦ ?_)
        (dist_le_pi_dist (f i x) (f i y) j₀)
      rw [← hj₀]
      exact Finset.le_sup' (fun k : Fin m ↦ dist (f i x k) (f i y k)) (Finset.mem_univ j)
    have hsum : dist (f i x j₀) (f i y j₀) ≤ ∑ j : Fin m, dist (f i x j) (f i y j) :=
      Finset.single_le_sum (fun j _ ↦ dist_nonneg) (Finset.mem_univ j₀)
    linarith [(hf i).le_dist x y]
  have hupWalk_rel : ∀ (n : ℕ) (i : I) (x : D.X i) (hn : n ≤ D.tree.depth i),
      (∀ j : Fin m,
        (upWalk (Dj j) i (f i x j) n).2 =
          ⟨(upWalk D i x n).2.1, f (upWalk D i x n).2.1 (upWalk D i x n).2.2 j⟩ ∧
        (upWalk (Dj j) i (f i x j) n).1 ≤ K * (upWalk D i x n).1) ∧
      L⁻¹ * (upWalk D i x n).1 ≤ ∑ j : Fin m, (upWalk (Dj j) i (f i x j) n).1 := by
    intro n; induction n with
    | zero =>
      intro i x _
      refine ⟨fun j ↦ ⟨rfl, by simp [upWalk_zero]⟩, by simp [upWalk_zero]⟩
    | succ n ih =>
      intro i x hn
      have hi : i ≠ D.tree.root := D.tree.ne_root_of_depth_pos (by omega)
      have hdp : n ≤ D.tree.depth (D.tree.parent i) := by
        have := D.tree.depth_parent i hi; omega
      obtain ⟨hih_j, hih_sum⟩ := ih (D.tree.parent i) (D.attachParent i) hdp
      have hℓ := D.edgeLen_pos i hi
      have hδi := hedge i hi
      have h2C : 2 * C ≤ (2 * C / δ) * D.edgeLen i := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        exact mul_le_mul_of_nonneg_left hδi (by positivity)
      refine ⟨fun j ↦ ?_, ?_⟩
      · obtain ⟨hv, hc⟩ := hih_j j
        rw [upWalk_succ_left (Dj j) i (f i x j) n, upWalk_succ_left D i x n]
        refine ⟨hv, ?_⟩
        have hstep : dist (f i x j) ((Dj j).attachChild i) + (Dj j).edgeLen i ≤
            (L + 2 * C / δ) * (dist x (D.attachChild i) + D.edgeLen i) := by
          change dist (f i x j) (f i (D.attachChild i) j) + (L * D.edgeLen i + C) ≤ _
          have h1 := hf_coord_le i x (D.attachChild i) j
          have hnn : 0 ≤ (2 * C / δ) * dist x (D.attachChild i) :=
            mul_nonneg (div_nonneg (by positivity) hδ.le) dist_nonneg
          linarith
        have hstepK : dist (f i x j) ((Dj j).attachChild i) + (Dj j).edgeLen i ≤
            K * (dist x (D.attachChild i) + D.edgeLen i) :=
          hstep.trans (mul_le_mul_of_nonneg_right hK_ge_edge (by positivity))
        linarith
      · have hsum_eq : ∑ j : Fin m, (upWalk (Dj j) i (f i x j) (n + 1)).1 =
            (∑ j : Fin m, dist (f i x j) (f i (D.attachChild i) j)) +
              (m : ℝ) * (L * D.edgeLen i + C) +
              ∑ j : Fin m, (upWalk (Dj j) (D.tree.parent i)
                (f (D.tree.parent i) (D.attachParent i) j) n).1 := by
          simp only [upWalk_succ_left, Finset.sum_add_distrib]
          have hc : ∑ j : Fin m, (Dj j).edgeLen i = (m : ℝ) * (L * D.edgeLen i + C) := by
            change ∑ _ : Fin m, (L * D.edgeLen i + C) = _
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hc]
        rw [hsum_eq, upWalk_succ_left D i x n]
        have hd_lo := hf_sum_ge i x (D.attachChild i)
        have hmC : C ≤ (m : ℝ) * C := le_mul_of_one_le_left hC hm_ge
        have hmL_inv : L⁻¹ ≤ (m : ℝ) * L := by
          have : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
          linarith [show 1 ≤ (m : ℝ) * L by nlinarith]
        have hedge_lo : L⁻¹ * D.edgeLen i ≤ (m : ℝ) * L * D.edgeLen i :=
          mul_le_mul_of_nonneg_right hmL_inv hℓ.le
        linarith
  have hvert_rel : ∀ (p q : Σ k, D.X k),
      (∀ j : Fin m, vertDist (Dj j) ⟨p.1, f p.1 p.2 j⟩ ⟨q.1, f q.1 q.2 j⟩ ≤
        K * vertDist D p q + C) ∧
      L⁻¹ * vertDist D p q - C ≤
        ∑ j : Fin m, vertDist (Dj j) ⟨p.1, f p.1 p.2 j⟩ ⟨q.1, f q.1 q.2 j⟩ := by
    intro p q
    set d := D.tree.lcaDepth p.1 q.1
    obtain ⟨hp_j, hp_sum⟩ := hupWalk_rel (D.tree.depth p.1 - d) p.1 p.2 (Nat.sub_le _ _)
    obtain ⟨hq_j, hq_sum⟩ := hupWalk_rel (D.tree.depth q.1 - d) q.1 q.2 (Nat.sub_le _ _)
    set upP := upWalk D p.1 p.2 (D.tree.depth p.1 - d)
    set upQ := upWalk D q.1 q.2 (D.tree.depth q.1 - d)
    have hfst : upP.2.1 = upQ.2.1 := by
      simp only [upP, upQ, upWalk_vert_fst]; exact D.tree.ancAt_lcaDepth p.1 q.1
    rcases hupP : upP.2 with ⟨a, px⟩; rcases hupQ : upQ.2 with ⟨b, qx⟩
    rw [hupP] at hfst; rw [hupQ] at hfst; dsimp only at hfst; subst hfst
    have hvd_D : vertDist D p q = upP.1 + dist px qx + upQ.1 := by
      rw [vertDist_def]; dsimp only; rw [hupP, hupQ, sigmaPieceDist_same]
    have hvd_j : ∀ j : Fin m, vertDist (Dj j) ⟨p.1, f p.1 p.2 j⟩ ⟨q.1, f q.1 q.2 j⟩ =
        (upWalk (Dj j) p.1 (f p.1 p.2 j) (D.tree.depth p.1 - d)).1 +
          dist (f a px j) (f a qx j) +
          (upWalk (Dj j) q.1 (f q.1 q.2 j) (D.tree.depth q.1 - d)).1 := by
      intro j
      rw [vertDist_def]; change _ + sigmaPieceDist (Dj j) _ _ + _ = _
      rw [(hp_j j).1, (hq_j j).1, hupP, hupQ, sigmaPieceDist_same]
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [hvd_j j, hvd_D]
      have hLK : L * dist px qx ≤ K * dist px qx :=
        mul_le_mul_of_nonneg_right (le_trans (by nlinarith) hK_ge_mL) dist_nonneg
      linarith [(hp_j j).2, (hq_j j).2, hf_coord_le a px qx j]
    · have hsum_vd : ∑ j : Fin m, vertDist (Dj j) ⟨p.1, f p.1 p.2 j⟩ ⟨q.1, f q.1 q.2 j⟩ =
          (∑ j : Fin m, (upWalk (Dj j) p.1 (f p.1 p.2 j) (D.tree.depth p.1 - d)).1) +
            (∑ j : Fin m, dist (f a px j) (f a qx j)) +
            (∑ j : Fin m, (upWalk (Dj j) q.1 (f q.1 q.2 j) (D.tree.depth q.1 - d)).1) := by
        simp only [hvd_j, Finset.sum_add_distrib]
      rw [hsum_vd, hvd_D]
      linarith [hp_sum, hq_sum, hf_sum_ge a px qx]
  have hportal_rel : ∀ (z : TreeGluedSpace D) (b : Bool),
      (∀ j : Fin m,
        (portal (Dj j) (F z j) b).2 =
          ⟨(portal D z b).2.1, f (portal D z b).2.1 (portal D z b).2.2 j⟩ ∧
        L * (portal D z b).1 ≤ (portal (Dj j) (F z j) b).1 ∧
        (portal (Dj j) (F z j) b).1 ≤ K * (portal D z b).1) := by
    intro z b j
    cases z with
    | piecePt i p => simp [F]
    | edgePt i hi t ht =>
      have hℓ := D.edgeLen_pos i hi
      obtain ⟨hlo, hhi⟩ := hscale_bounds hi
      cases b
      · simp only [F, portal_edgePt_false, parEnd_def]
        have heq : t * (L * D.edgeLen i + C) / D.edgeLen i =
            ((L * D.edgeLen i + C) / D.edgeLen i) * t := by ring
        rw [heq]
        exact ⟨rfl, mul_le_mul_of_nonneg_right hlo ht.1.le, mul_le_mul_of_nonneg_right hhi ht.1.le⟩
      · simp only [F, portal_edgePt_true, chEnd_def]
        have heq : L * D.edgeLen i + C - t * (L * D.edgeLen i + C) / D.edgeLen i =
            ((L * D.edgeLen i + C) / D.edgeLen i) * (D.edgeLen i - t) := by
          field_simp [hℓ.ne']
        rw [heq]
        have hsub : 0 ≤ D.edgeLen i - t := sub_nonneg.mpr ht.2.le
        exact ⟨rfl, mul_le_mul_of_nonneg_right hlo hsub, mul_le_mul_of_nonneg_right hhi hsub⟩
  have hidx_eq : ∀ (z : TreeGluedSpace D) (j : Fin m), lowerIdx (Dj j) (F z j) = lowerIdx D z := by
    intro z j; cases z <;> rfl
  have hsel_eq : ∀ (x y : TreeGluedSpace D) (j : Fin m),
      selectPortal (Dj j) (F x j) (F y j) = selectPortal D x y := by
    intro x y j
    refine selectPortal_congr D (D' := Dj j) rfl (hidx_eq x j) (hidx_eq y j) ?_
    cases x <;> simp [F]
  refine ⟨fun j ↦ TreeGluedSpace (Dj j), fun j ↦ inferInstance, hne_glued, htree_glued, F,
    ⟨hK_ge_one, hC, fun x y ↦ ?_⟩⟩
  have hpair : (∀ j : Fin m, dist (F x j) (F y j) ≤ K * dist x y + C) ∧
      L⁻¹ * dist x y - C ≤ ∑ j : Fin m, dist (F x j) (F y j) := by
    by_cases hsame : ∃ i hi t ht s hs, x = edgePt i hi t ht ∧ y = edgePt i hi s hs
    · rcases hsame with ⟨i, hi, t, ht, s, hs, rfl, rfl⟩
      have hℓ := D.edgeLen_pos i hi
      obtain ⟨hlo, hhi⟩ := hscale_bounds hi
      have hdj : ∀ j : Fin m, dist (F (edgePt i hi t ht) j) (F (edgePt i hi s hs) j) =
          ((L * D.edgeLen i + C) / D.edgeLen i) * |t - s| := by
        intro j
        simp only [F, dist_edgePt_same]
        have hsub : t * (L * D.edgeLen i + C) / D.edgeLen i -
            s * (L * D.edgeLen i + C) / D.edgeLen i =
            ((L * D.edgeLen i + C) / D.edgeLen i) * (t - s) := by ring
        rw [hsub, abs_mul, abs_of_nonneg (le_trans hL_pos.le hlo)]
      rw [dist_edgePt_same]
      refine ⟨fun j ↦ by rw [hdj j]; linarith [mul_le_mul_of_nonneg_right hhi (abs_nonneg (t - s))],
        ?_⟩
      have hsum : ∑ j : Fin m, dist (F (edgePt i hi t ht) j) (F (edgePt i hi s hs) j) =
          (m : ℝ) * (((L * D.edgeLen i + C) / D.edgeLen i) * |t - s|) := by
        simp only [hdj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum]
      have h1 : L⁻¹ ≤ (m : ℝ) * ((L * D.edgeLen i + C) / D.edgeLen i) := by
        have : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
        have : 1 ≤ (m : ℝ) * L := by nlinarith
        nlinarith
      linarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg (t - s))]
    · have hne_xy : ∀ i hi t ht s hs, x = edgePt i hi t ht → y = edgePt i hi s hs → False :=
        fun i hi t ht s hs hx hy ↦ hsame ⟨i, hi, t, ht, s, hs, hx, hy⟩
      have hne_F : ∀ (j : Fin m) i hi t' ht' s' hs',
          F x j = edgePt i hi t' ht' → F y j = edgePt i hi s' hs' → False := by
        intro j i hi t' ht' s' hs' hx' hy'
        cases x with
        | piecePt _ _ => cases hx'
        | edgePt i₁ hi₁ t ht =>
          cases y with
          | piecePt _ _ => cases hy'
          | edgePt i₂ hi₂ s hs =>
            dsimp only [F] at hx' hy'; cases hx'; cases hy'
            exact hne_xy i hi t ht s hs rfl rfl
      set a := selectPortal D x y
      set b := selectPortal D y x
      have hd_xy : dist x y =
          (portal D x a).1 + vertDist D (portal D x a).2 (portal D y b).2 + (portal D y b).1 := by
        rw [dist_eq_selectPortal D hne_xy, portalPairDist_def]
      have hd_Fj : ∀ j : Fin m, dist (F x j) (F y j) =
          (portal (Dj j) (F x j) a).1 +
            vertDist (Dj j) ⟨(portal D x a).2.1, f (portal D x a).2.1 (portal D x a).2.2 j⟩
              ⟨(portal D y b).2.1, f (portal D y b).2.1 (portal D y b).2.2 j⟩ +
            (portal (Dj j) (F y j) b).1 := by
        intro j
        rw [dist_eq_selectPortal (Dj j) (hne_F j), hsel_eq x y j, hsel_eq y x j,
          portalPairDist_def, (hportal_rel x a j).1, (hportal_rel y b j).1]
      obtain ⟨hv_hi, hv_lo⟩ := hvert_rel (portal D x a).2 (portal D y b).2
      refine ⟨fun j ↦ ?_, ?_⟩
      · rw [hd_Fj j, hd_xy]
        linarith [(hportal_rel x a j).2.2, (hportal_rel y b j).2.2, hv_hi j]
      · have hsum_F : ∑ j : Fin m, dist (F x j) (F y j) =
            (∑ j : Fin m, (portal (Dj j) (F x j) a).1) +
              (∑ j : Fin m, vertDist (Dj j)
                ⟨(portal D x a).2.1, f (portal D x a).2.1 (portal D x a).2.2 j⟩
                ⟨(portal D y b).2.1, f (portal D y b).2.1 (portal D y b).2.2 j⟩) +
              (∑ j : Fin m, (portal (Dj j) (F y j) b).1) := by
          simp only [hd_Fj, Finset.sum_add_distrib]
        have hport_lo : ∀ (z : TreeGluedSpace D) (c : Bool),
            L⁻¹ * (portal D z c).1 ≤ ∑ j : Fin m, (portal (Dj j) (F z j) c).1 := by
          intro z c
          have h1 : (m : ℝ) * (L * (portal D z c).1) ≤
              ∑ j : Fin m, (portal (Dj j) (F z j) c).1 := by
            simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
              Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
                fun j _ ↦ (hportal_rel z c j).2.1
          have hnn : 0 ≤ (portal D z c).1 := by
            cases z with
            | piecePt _ _ => simp
            | edgePt _ _ _ ht => cases c <;> simp <;> linarith [ht.1, ht.2]
          have h2 : L⁻¹ * (portal D z c).1 ≤ (m : ℝ) * (L * (portal D z c).1) := by
            have : L⁻¹ ≤ (m : ℝ) * L :=
              (inv_le_one_of_one_le₀ hL).trans (by nlinarith)
            nlinarith
          linarith
        have hpx_lo := hport_lo x a
        have hpy_lo := hport_lo y b
        rw [hsum_F, hd_xy]; linarith
  refine ⟨?_, ?_⟩
  · have hsum_le_pi : ∑ j : Fin m, dist (F x j) (F y j) ≤ (m : ℝ) * dist (F x) (F y) := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
          fun j _ ↦ dist_le_pi_dist (F x) (F y) j
    have hK_inv : K⁻¹ * dist x y ≤ ((m : ℝ) * L)⁻¹ * dist x y :=
      mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos hm_pos hL_pos) hK_ge_mL) dist_nonneg
    have hdiv : ((m : ℝ) * L)⁻¹ * dist x y - C / m ≤ dist (F x) (F y) := by
      have h1 : L⁻¹ * dist x y - C ≤ dist (F x) (F y) * (m : ℝ) := by
        linarith [hpair.2, hsum_le_pi]
      have h2 := (div_le_iff₀ hm_pos).mpr h1
      have heq : (L⁻¹ * dist x y - C) / m = ((m : ℝ) * L)⁻¹ * dist x y - C / m := by
        rw [sub_div, mul_inv, div_eq_mul_inv]; ring
      rwa [heq] at h2
    have hCm : C / m ≤ C := div_le_self hC hm_ge
    linarith
  · exact (dist_pi_le_iff (by positivity)).mpr hpair.1

private instance instIsRealTreePUnit : IsRealTree PUnit.{u + 1} where
  exists_isGeodesicSegment x y := by
    cases x; cases y; exact ⟨fun _ ↦ PUnit.unit, TauCeti.isGeodesicSegment_const PUnit.unit⟩
  isGromovHyperbolicWith_zero := by
    simpa only [mul_zero] using
      IsGromovHyperbolicWith.of_basepoint le_rfl PUnit.unit fun x y z ↦ by
        cases x; cases y; cases z; simp

/-- **Sharp Zero-Rank Piece-Replacement Tree-Product Permanence** (`m = 0`): if `0 < δ`
lower-bounds every non-root gluing edge length of `D`, `1 ≤ L`, `0 ≤ C`, and every piece `D.X i`
admits a rank-`0` `(L, C)`-quasi-isometric tree-product embedding (so every piece has diameter
`≤ L * C`), then `TreeGluedSpace D` admits a rank-`1` `(1 + L * C / δ, L * C)`-quasi-isometric
metric-tree embedding obtained by collapsing pieces to `PUnit` along `D.tree` with edge lengths
`D.edgeLen i + L * C`. -/
theorem admitsTreeProductEmbeddingWith_zero_of_uniform {δ L C : ℝ}
    (hδ : 0 < δ) (hedge : ∀ i, i ≠ D.tree.root → δ ≤ D.edgeLen i)
    (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hX : ∀ i, AdmitsTreeProductEmbeddingWith.{u} 0 L C (D.X i)) :
    AdmitsTreeProductEmbeddingWith.{u} 1 (1 + L * C / δ) (L * C) (TreeGluedSpace D) := by
  have hdiam : ∀ (i : I) (x y : D.X i), dist x y ≤ L * C := by
    intro i x y
    obtain ⟨T, instT, -, -, f, hf⟩ := hX i
    let _ := instT
    have h0 : dist (f x) (f y) = 0 := by
      rw [show f x = f y from funext fun j ↦ j.elim0, dist_self]
    have hlo := hf.le_dist x y; rw [h0] at hlo
    have hmul := mul_le_mul_of_nonneg_left (show L⁻¹ * dist x y ≤ C by linarith) hf.pos.le
    rwa [mul_inv_cancel_left₀ hf.pos.ne'] at hmul
  have hLC : 0 ≤ L * C := mul_nonneg (zero_le_one.trans hL) hC
  let D₀ : TreeGluing I :=
    { tree := D.tree
      X := fun _ ↦ PUnit.{u + 1}
      instMetric := fun _ ↦ inferInstance
      attachChild := fun _ ↦ PUnit.unit
      attachParent := fun _ ↦ PUnit.unit
      edgeLen := fun i ↦ D.edgeLen i + L * C
      edgeLen_pos := fun i hi ↦ by linarith [D.edgeLen_pos i hi] }
  let g : TreeGluedSpace D → TreeGluedSpace D₀ := fun x ↦
    match x with
    | piecePt i _ => piecePt i PUnit.unit
    | edgePt i hi t ht =>
      edgePt i hi (t * (D.edgeLen i + L * C) / D.edgeLen i)
        (by simpa only [one_mul] using rescaled_edgePt_mem (D.edgeLen_pos i hi) le_rfl hLC ht)
  set K : ℝ := 1 + L * C / δ
  have hK_ge_one : 1 ≤ K := by dsimp only [K]; linarith [div_nonneg hLC hδ.le]
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge_one
  have hscale : ∀ {i : I} (hi : i ≠ D.tree.root),
      1 ≤ (D.edgeLen i + L * C) / D.edgeLen i ∧ (D.edgeLen i + L * C) / D.edgeLen i ≤ K := by
    intro i hi
    have hℓ := D.edgeLen_pos i hi
    have hsplit : (D.edgeLen i + L * C) / D.edgeLen i = 1 + L * C / D.edgeLen i := by
      rw [add_div, div_self hℓ.ne']
    rw [hsplit]
    exact ⟨by linarith [div_nonneg hLC hℓ.le],
      by dsimp only [K]; linarith [div_le_div_of_nonneg_left hLC hδ (hedge i hi)]⟩
  have hup_rel : ∀ (n : ℕ) (i : I) (x : D.X i) (hn : n ≤ D.tree.depth i),
      (upWalk D₀ i PUnit.unit n).2 = ⟨(upWalk D i x n).2.1, PUnit.unit⟩ ∧
      (upWalk D i x n).1 ≤ (upWalk D₀ i PUnit.unit n).1 ∧
      (upWalk D₀ i PUnit.unit n).1 ≤ K * (upWalk D i x n).1 := by
    intro n; induction n with
    | zero => intro i x _; exact ⟨rfl, by simp [upWalk_zero], by simp [upWalk_zero]⟩
    | succ n ih =>
      intro i x hn
      have hi : i ≠ D.tree.root := D.tree.ne_root_of_depth_pos (by omega)
      have hdp : n ≤ D.tree.depth (D.tree.parent i) := by
        have := D.tree.depth_parent i hi; omega
      obtain ⟨hv, hlo, hhi⟩ := ih (D.tree.parent i) (D.attachParent i) hdp
      rw [upWalk_succ_left D₀ i PUnit.unit n, upWalk_succ_left D i x n]
      change _ ∧ _ ≤ dist PUnit.unit PUnit.unit + (D.edgeLen i + L * C) +
          (upWalk D₀ (D.tree.parent i) PUnit.unit n).1 ∧
        dist PUnit.unit PUnit.unit + (D.edgeLen i + L * C) +
          (upWalk D₀ (D.tree.parent i) PUnit.unit n).1 ≤ _
      rw [dist_self, zero_add]
      have hd := hdiam i x (D.attachChild i)
      have hLC_le : L * C ≤ (L * C / δ) * D.edgeLen i := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        exact mul_le_mul_of_nonneg_left (hedge i hi) hLC
      have hnn : 0 ≤ (L * C / δ) * dist x (D.attachChild i) :=
        mul_nonneg (div_nonneg hLC hδ.le) dist_nonneg
      have hdn : 0 ≤ dist x (D.attachChild i) := dist_nonneg
      exact ⟨hv, by linarith, by dsimp only [K] at hhi ⊢; linarith⟩
  have hvert_rel : ∀ (p q : Σ k, D.X k),
      vertDist D p q - L * C ≤ vertDist D₀ ⟨p.1, PUnit.unit⟩ ⟨q.1, PUnit.unit⟩ ∧
      vertDist D₀ ⟨p.1, PUnit.unit⟩ ⟨q.1, PUnit.unit⟩ ≤ K * vertDist D p q := by
    intro p q
    set d := D.tree.lcaDepth p.1 q.1
    obtain ⟨hp_v, hp_lo, hp_hi⟩ := hup_rel (D.tree.depth p.1 - d) p.1 p.2 (Nat.sub_le _ _)
    obtain ⟨hq_v, hq_lo, hq_hi⟩ := hup_rel (D.tree.depth q.1 - d) q.1 q.2 (Nat.sub_le _ _)
    set upP := upWalk D p.1 p.2 (D.tree.depth p.1 - d)
    set upQ := upWalk D q.1 q.2 (D.tree.depth q.1 - d)
    have hfst : upP.2.1 = upQ.2.1 := by
      simp only [upP, upQ, upWalk_vert_fst]; exact D.tree.ancAt_lcaDepth p.1 q.1
    rcases hupP : upP.2 with ⟨a, px⟩; rcases hupQ : upQ.2 with ⟨b, qx⟩
    rw [hupP] at hfst; rw [hupQ] at hfst; dsimp only at hfst; subst hfst
    have hvd_D : vertDist D p q = upP.1 + dist px qx + upQ.1 := by
      rw [vertDist_def]; dsimp only; rw [hupP, hupQ, sigmaPieceDist_same]
    have hvd_0 : vertDist D₀ ⟨p.1, PUnit.unit⟩ ⟨q.1, PUnit.unit⟩ =
        (upWalk D₀ p.1 PUnit.unit (D.tree.depth p.1 - d)).1 +
          (upWalk D₀ q.1 PUnit.unit (D.tree.depth q.1 - d)).1 := by
      rw [vertDist_def]; change _ + sigmaPieceDist D₀ _ _ + _ = _
      rw [hp_v, hq_v, hupP, hupQ, sigmaPieceDist_same, dist_self, add_zero]
    rw [hvd_D, hvd_0]
    have hKd : 0 ≤ K * dist px qx := mul_nonneg hK_pos.le dist_nonneg
    exact ⟨by linarith [hdiam a px qx], by linarith⟩
  have hportal_rel : ∀ (z : TreeGluedSpace D) (b : Bool),
      (portal D₀ (g z) b).2 = ⟨(portal D z b).2.1, PUnit.unit⟩ ∧
      (portal D z b).1 ≤ (portal D₀ (g z) b).1 ∧
      (portal D₀ (g z) b).1 ≤ K * (portal D z b).1 := by
    intro z b
    cases z with
    | piecePt i p => simp [g]
    | edgePt i hi t ht =>
      have hℓ := D.edgeLen_pos i hi
      obtain ⟨hlo, hhi⟩ := hscale hi
      cases b
      · simp only [g, portal_edgePt_false, parEnd_def]
        have heq : t * (D.edgeLen i + L * C) / D.edgeLen i =
            ((D.edgeLen i + L * C) / D.edgeLen i) * t := by ring
        rw [heq]
        exact ⟨rfl, le_mul_of_one_le_left ht.1.le hlo, mul_le_mul_of_nonneg_right hhi ht.1.le⟩
      · simp only [g, portal_edgePt_true, chEnd_def]
        have heq : D.edgeLen i + L * C - t * (D.edgeLen i + L * C) / D.edgeLen i =
            ((D.edgeLen i + L * C) / D.edgeLen i) * (D.edgeLen i - t) := by
          field_simp [hℓ.ne']
        rw [heq]
        have hsub : 0 ≤ D.edgeLen i - t := sub_nonneg.mpr ht.2.le
        exact ⟨rfl, le_mul_of_one_le_left hsub hlo, mul_le_mul_of_nonneg_right hhi hsub⟩
  have hqi : IsQuasiIsometricEmbedding K (L * C) g := by
    refine ⟨hK_ge_one, hLC, fun x y ↦ ?_⟩
    have hK_inv : K⁻¹ * dist x y ≤ dist x y := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hK_ge_one) (dist_nonneg (x := x) (y := y))
    by_cases hsame : ∃ i hi t ht s hs, x = edgePt i hi t ht ∧ y = edgePt i hi s hs
    · rcases hsame with ⟨i, hi, t, ht, s, hs, rfl, rfl⟩
      obtain ⟨hlo, hhi⟩ := hscale hi
      rw [dist_edgePt_same] at hK_inv
      simp only [g, dist_edgePt_same]
      have hsub : t * (D.edgeLen i + L * C) / D.edgeLen i -
          s * (D.edgeLen i + L * C) / D.edgeLen i =
          ((D.edgeLen i + L * C) / D.edgeLen i) * (t - s) := by ring
      rw [hsub, abs_mul, abs_of_nonneg (zero_le_one.trans hlo)]
      exact ⟨by linarith [le_mul_of_one_le_left (abs_nonneg (t - s)) hlo],
        by linarith [mul_le_mul_of_nonneg_right hhi (abs_nonneg (t - s))]⟩
    · have hne_xy : ∀ i hi t ht s hs, x = edgePt i hi t ht → y = edgePt i hi s hs → False :=
        fun i hi t ht s hs hx hy ↦ hsame ⟨i, hi, t, ht, s, hs, hx, hy⟩
      have hne_g : ∀ i hi t' ht' s' hs',
          g x = edgePt i hi t' ht' → g y = edgePt i hi s' hs' → False := by
        intro i hi t' ht' s' hs' hx' hy'
        cases x with
        | piecePt _ _ => cases hx'
        | edgePt i₁ hi₁ t ht =>
          cases y with
          | piecePt _ _ => cases hy'
          | edgePt i₂ hi₂ s hs =>
            dsimp only [g] at hx' hy'; cases hx'; cases hy'
            exact hne_xy i hi t ht s hs rfl rfl
      have hsel_x : selectPortal D₀ (g x) (g y) = selectPortal D x y :=
        selectPortal_congr D (D' := D₀) rfl (by cases x <;> rfl) (by cases y <;> rfl)
          (by cases x <;> simp [g])
      have hsel_y : selectPortal D₀ (g y) (g x) = selectPortal D y x :=
        selectPortal_congr D (D' := D₀) rfl (by cases y <;> rfl) (by cases x <;> rfl)
          (by cases y <;> simp [g])
      set a := selectPortal D x y
      set b := selectPortal D y x
      rw [dist_eq_selectPortal D₀ hne_g, hsel_x, hsel_y, portalPairDist_def,
        (hportal_rel x a).1, (hportal_rel y b).1]
      have hd_xy : dist x y =
          (portal D x a).1 + vertDist D (portal D x a).2 (portal D y b).2 + (portal D y b).1 := by
        rw [dist_eq_selectPortal D hne_xy, portalPairDist_def]
      obtain ⟨hv_lo, hv_hi⟩ := hvert_rel (portal D x a).2 (portal D y b).2
      refine ⟨by linarith [(hportal_rel x a).2.1, (hportal_rel y b).2.1],
        by rw [hd_xy]; linarith [(hportal_rel x a).2.2, (hportal_rel y b).2.2]⟩
  have _ : Nonempty (TreeGluedSpace D₀) := ⟨piecePt D.tree.root PUnit.unit⟩
  have _ : IsRealTree (TreeGluedSpace D₀) := isRealTree D₀
  have hiso : Isometry (fun z : TreeGluedSpace D₀ ↦ fun _ : Fin 1 ↦ z) :=
    Isometry.of_dist_eq fun u v ↦ dist_pi_const u v
  exact AdmitsTreeProductEmbeddingWith.of_isQuasiIsometricEmbedding
    (by simpa only [mul_one, one_mul, add_zero] using hiso.isQuasiIsometricEmbedding.comp hqi)

/-- **Qualitative Piece-Replacement Tree-Product Permanence**: if `0 < δ` lower-bounds every
non-root gluing edge length of `D`, `1 ≤ L`, `0 ≤ C`, and every piece `D.X i` uniformly admits a
rank-`m` `(L, C)`-quasi-isometric metric-tree-product embedding, then `TreeGluedSpace D` admits a
metric-tree-product embedding of rank `max m 1`. -/
theorem admitsTreeProductEmbedding_of_uniform (m : ℕ) {δ L C : ℝ}
    (hδ : 0 < δ) (hedge : ∀ i, i ≠ D.tree.root → δ ≤ D.edgeLen i)
    (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hX : ∀ i, AdmitsTreeProductEmbeddingWith.{u} m L C (D.X i)) :
    AdmitsTreeProductEmbedding.{u} (max m 1) (TreeGluedSpace D) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa only [Nat.zero_max] using
      (admitsTreeProductEmbeddingWith_zero_of_uniform D hδ hedge hL hC
        hX).admitsTreeProductEmbedding
  · simpa only [Nat.max_eq_left hm] using
      (admitsTreeProductEmbeddingWith_of_uniform D hm hδ hedge hL hC
        hX).admitsTreeProductEmbedding

end TreeProductPermanence

end TreeGluedSpace

/-! ### Concrete `[Nontrivial]` Witness: Two Copies of `ℝ` Glued by a Unit Edge -/

/-- Two-vertex rooted tree index on `Bool`: root `false` and single child `true` at depth `1`. -/
def twoRealTreeIndex : RootedTreeIndex Bool where
  root := false
  parent _ := false
  depth b := cond b 1 0
  parent_root := rfl
  depth_root := rfl
  depth_parent b hb := by
    cases b
    · exact absurd rfl hb
    · rfl
  eq_root_of_depth_zero b hb := by
    cases b
    · rfl
    · cases hb

/-- Tree-gluing of two copies of `ℝ` attached at `0 : ℝ` by a bridging edge of length `1`. -/
def twoRealGluing : TreeGluing Bool where
  tree := twoRealTreeIndex
  X _ := ℝ
  instMetric _ := inferInstance
  attachChild _ := 0
  attachParent _ := 0
  edgeLen _ := 1
  edgeLen_pos _ _ := zero_lt_one

/-- `TreeGluedSpace twoRealGluing` is nontrivial. -/
instance instNontrivialTwoRealGluing : Nontrivial (TreeGluedSpace twoRealGluing) :=
  ⟨.piecePt false (0 : ℝ), .piecePt true (0 : ℝ), fun h ↦ by cases h⟩

/-- `TreeGluedSpace twoRealGluing` is a metric tree. -/
theorem isRealTree_twoRealGluing : IsRealTree (TreeGluedSpace twoRealGluing) :=
  let _ : ∀ b : Bool, IsRealTree (twoRealGluing.X b) := fun _ ↦ isRealTree_real
  TreeGluedSpace.isRealTree twoRealGluing

/-- `TreeGluedSpace twoRealGluing` is tree-graded with respect to its two `ℝ`-pieces. -/
theorem isTreeGradedSpace_twoRealGluing :
    IsTreeGradedSpace (TreeGluedSpace twoRealGluing)
      (fun b : Bool ↦ range (TreeGluedSpace.pieceIncl twoRealGluing b)) :=
  let _ : ∀ b : Bool, TauCeti.IsGeodesicSpace (twoRealGluing.X b) :=
    fun _ ↦ isRealTree_real.toIsGeodesicSpace
  TreeGluedSpace.isTreeGradedSpace twoRealGluing

/-- The two attaching origins in `TreeGluedSpace twoRealGluing` are at unit distance `1`. -/
theorem dist_twoRealGluing_zeros :
    dist (TreeGluedSpace.piecePt (D := twoRealGluing) false (0 : ℝ))
      (TreeGluedSpace.piecePt true (0 : ℝ)) = 1 :=
  (TreeGluedSpace.dist_piecePt_piecePt twoRealGluing false true (0 : ℝ) (0 : ℝ)).trans
    (TreeGluedSpace.vertDist_parEnd_chEnd twoRealGluing (i := true) (by decide))

end Metric
