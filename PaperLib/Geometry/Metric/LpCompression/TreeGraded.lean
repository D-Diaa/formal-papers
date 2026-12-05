module

public import PaperLib.Geometry.Metric.TreeGraded.TreeGlued
public import PaperLib.Geometry.Metric.LpCompression.TreeEmbedding

/-!
# $\ell^1$ Embeddings and $\ell^p$ Compression Permanence for Tree-Glued Spaces

Hume's §3 permanence theorems for $\ell^1$ quasi-isometric embeddings, polynomial $\ell^q$
compression, $\ell^q$ compression exponents, and concave $(C_q)$ compression on countable-index
rooted tree-glued metric spaces `Metric.TreeGluedSpace D`:
- Radial-tree collapse (`radialGluing`, `radialCollapse`, `isRealTree_radialGluing`,
  `separableSpace_radialGluing`, `dist_radialCollapse_le`, `dist_le_dist_radialCollapse_add_lca`).
- Direct-sum piece embedding (`pieceSumEmbed`, `dist_pieceSumEmbed_le`,
  `dist_piece_le_dist_pieceSumEmbed`).
- Permanence theorems (`admitsLpEmbedding_one_of_uniform`, `hasLpCompressionWith_of_uniform`,
  `lpCompressionExponent_ge_of_uniform`, `lpCompressionExponent_ge_min_of_uniform_qi_finite`,
  `lpCompressionExponent_eq_one_of_uniform_qi_finite`, `hasConcaveLpCompression_of_uniform`)
  and `[Nontrivial]` witnesses on `TreeGluedSpace twoRealGluing`.
-/

@[expose] public section

open Set
open scoped ENNReal
universe u

namespace Metric
namespace TreeGluedSpace

/-! ### Section 1: The Radial-Tree Collapse -/
section RadialCollapse
variable {I : Type u} (D : TreeGluing I)

/-- The radial-tree gluing obtained from `D` by replacing every piece `D.X i` with `ULift ℝ`,
attaching children at `0` and parents at `dist (D.attachChild (D.tree.parent i)) (D.attachParent i)`
while preserving the tree structure and all gluing edge lengths. -/
noncomputable def radialGluing : TreeGluing I where
  tree := D.tree; X _ := ULift.{u} ℝ; instMetric _ := inferInstance
  attachChild _ := ULift.up (0 : ℝ)
  attachParent i := ULift.up (dist (D.attachChild (D.tree.parent i)) (D.attachParent i))
  edgeLen := D.edgeLen; edgeLen_pos := D.edgeLen_pos

/-- The radial-tree glued space `TreeGluedSpace (radialGluing D)` is a metric tree. -/
theorem isRealTree_radialGluing : IsRealTree (TreeGluedSpace (radialGluing D)) :=
  let _ : ∀ i : I, IsRealTree ((radialGluing D).X i) :=
    fun _ ↦ inferInstanceAs (IsRealTree (ULift.{u} ℝ))
  isRealTree (radialGluing D)

/-- `TreeGluedSpace (radialGluing D)` is separable whenever `I` is countable. -/
theorem separableSpace_radialGluing [Countable I] :
    TopologicalSpace.SeparableSpace (TreeGluedSpace (radialGluing D)) := by
  let S : Set (TreeGluedSpace (radialGluing D)) :=
    (⋃ i : I, pieceIncl (radialGluing D) i '' (ULift.up '' Set.range ((↑) : ℚ → ℝ))) ∪
      ⋃ (i : {j : I // j ≠ D.tree.root}),
        edgeCurve (radialGluing D) i.1 i.2 '' (Set.range ((↑) : ℚ → ℝ) ∩ Set.Icc (0 : ℝ) 1)
  refine ⟨⟨S, (Set.countable_iUnion fun _ ↦ ((Set.countable_range _).image _).image _).union
    (Set.countable_iUnion fun _ ↦
      ((Set.countable_range _).mono Set.inter_subset_left).image _), Metric.dense_iff.mpr ?_⟩⟩
  rintro (⟨i, x⟩ | ⟨i, hi, t, ht⟩) ε hε
  · obtain ⟨q, hq⟩ := exists_rat_near x.down hε
    let qx : (radialGluing D).X i := ULift.up (q : ℝ)
    refine ⟨pieceIncl (radialGluing D) i qx, ?_,
      Or.inl (Set.mem_iUnion.mpr ⟨i, qx, ⟨(q : ℝ), ⟨q, rfl⟩, rfl⟩, rfl⟩)⟩
    rw [Metric.mem_ball, pieceIncl_def, dist_piecePt_piecePt, vertDist_same_piece]
    change dist (ULift.up.{u} (q : ℝ)) (ULift.up.{u} x.down) < ε
    rw [ULift.dist_eq, Real.dist_eq, abs_sub_comm]; exact hq
  · have hℓ := D.edgeLen_pos i hi; let u : ℝ := t / D.edgeLen i
    have hu0 : 0 < u := div_pos ht.1 hℓ; have hu1 : u < 1 := (div_lt_one hℓ).mpr ht.2
    let δ : ℝ := min (min (ε / D.edgeLen i) u) (1 - u)
    obtain ⟨q, hq_lo, hq_hi⟩ :=
      exists_rat_btwn (sub_lt_self u (lt_min (lt_min (div_pos hε hℓ) hu0) (sub_pos.mpr hu1)))
    have hq_mem : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [((min_le_left _ _).trans (min_le_right _ _) : δ ≤ u)], by linarith⟩
    have hcurve : edgeCurve (radialGluing D) i hi u = edgePt i hi t ht := by
      change edgeArc (radialGluing D) i hi (t / D.edgeLen i * D.edgeLen i) = _
      rw [div_mul_cancel₀ t hℓ.ne']; exact edgeArc_of_mem_Ioo (radialGluing D) hi ht
    refine ⟨edgeCurve (radialGluing D) i hi (q : ℝ), ?_,
      Or.inr (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, (q : ℝ), ⟨⟨q, rfl⟩, hq_mem⟩, rfl⟩)⟩
    rw [Metric.mem_ball, ← hcurve, (isGeodesicSegment_edgeCurve (radialGluing D) i hi).dist_eq
        (q : ℝ) hq_mem u ⟨hu0.le, hu1.le⟩, pieceIncl_def, pieceIncl_def, dist_piecePt_piecePt,
      ← parEnd_def, ← chEnd_def, vertDist_parEnd_chEnd (radialGluing D) hi,
      abs_of_neg (sub_neg.mpr hq_hi), neg_sub]
    exact (lt_div_iff₀ hℓ).mp
      (by linarith [((min_le_left _ _).trans (min_le_left _ _) : δ ≤ ε / D.edgeLen i)])

/-- Lift of a piece point `(i, x)` into the radial piece `(radialGluing D).X i`. -/
noncomputable def radialPt (i : I) (x : D.X i) : (radialGluing D).X i :=
  ULift.up (dist (D.attachChild i) x)

/-- The radial collapse map `TreeGluedSpace D → TreeGluedSpace (radialGluing D)`, sending each
piece point `(i, x)` to `(i, dist (D.attachChild i) x)` and fixing open-edge points. -/
noncomputable def radialCollapse : TreeGluedSpace D → TreeGluedSpace (radialGluing D)
  | piecePt i x => piecePt (D := radialGluing D) i (radialPt D i x)
  | edgePt i hi t ht => edgePt (D := radialGluing D) i hi t ht

@[simp, grind =] theorem radialCollapse_piecePt (i : I) (x : D.X i) :
    radialCollapse D (piecePt i x) = piecePt (D := radialGluing D) i (radialPt D i x) := rfl

@[simp, grind =] theorem radialCollapse_edgePt {i : I} (hi : i ≠ D.tree.root) {t : ℝ}
    (ht : 0 < t ∧ t < D.edgeLen i) :
    radialCollapse D (edgePt (D := D) i hi t ht) = edgePt (D := radialGluing D) i hi t ht := rfl

private lemma upWalk_radialGluing (n : ℕ) (i : I) (x : D.X i) :
    (upWalk (radialGluing D) i (radialPt D i x) n).1 = (upWalk D i x n).1 ∧
    (upWalk (radialGluing D) i (radialPt D i x) n).2 =
      ⟨(upWalk D i x n).2.1, radialPt D (upWalk D i x n).2.1 (upWalk D i x n).2.2⟩ := by
  induction n generalizing i x with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [upWalk_succ_left (radialGluing D), upWalk_succ_left D]
    have hstep : dist (radialPt D i x) ((radialGluing D).attachChild i) =
        dist x (D.attachChild i) := by
      change dist (ULift.up.{u} (dist (D.attachChild i) x)) (ULift.up.{u} (0 : ℝ)) = _
      rw [ULift.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]
    have hih := ih (D.tree.parent i) (D.attachParent i)
    exact ⟨by change dist (radialPt D i x) ((radialGluing D).attachChild i) + D.edgeLen i +
        (upWalk (radialGluing D) (D.tree.parent i)
          (radialPt D (D.tree.parent i) (D.attachParent i)) n).1 = _; rw [hstep, hih.1], hih.2⟩

/-- On the same open edge, `radialCollapse D` preserves distances exactly. -/
theorem dist_radialCollapse_edgePt_same {i : I} (hi : i ≠ D.tree.root) {t s : ℝ}
    (ht : 0 < t ∧ t < D.edgeLen i) (hs : 0 < s ∧ s < D.edgeLen i) :
    dist (radialCollapse D (edgePt i hi t ht)) (radialCollapse D (edgePt i hi s hs)) =
      dist (edgePt (D := D) i hi t ht) (edgePt i hi s hs) :=
  (dist_edgePt_same (radialGluing D) hi ht hs).trans (dist_edgePt_same D hi ht hs).symm

private lemma dist_radialCollapse_bounds_of_ne {z₁ z₂ : TreeGluedSpace D}
    (hne : ∀ i hi t ht s hs, z₁ = edgePt i hi t ht → z₂ = edgePt i hi s hs → False) :
    let p₁ := (portal D z₁ (selectPortal D z₁ z₂)).2
    let p₂ := (portal D z₂ (selectPortal D z₂ z₁)).2
    let d := D.tree.lcaDepth p₁.1 p₂.1
    dist (radialCollapse D z₁) (radialCollapse D z₂) ≤ dist z₁ z₂ ∧
      dist z₁ z₂ ≤ dist (radialCollapse D z₁) (radialCollapse D z₂) +
        sigmaPieceDist D (upWalk D p₁.1 p₁.2 (D.tree.depth p₁.1 - d)).2
          (upWalk D p₂.1 p₂.2 (D.tree.depth p₂.1 - d)).2 := by
  dsimp only
  have hneR : ∀ i hi t ht s hs, radialCollapse D z₁ = edgePt i hi t ht →
      radialCollapse D z₂ = edgePt i hi s hs → False := fun i hi t ht s hs h1 h2 ↦ by
    cases z₁ <;> cases z₂
    · cases h1
    · cases h1
    · cases h2
    · cases h1; cases h2; exact hne i hi t ht s hs rfl rfl
  have hsel : ∀ x y : TreeGluedSpace D,
      selectPortal (radialGluing D) (radialCollapse D x) (radialCollapse D y) =
        selectPortal D x y := fun x y ↦ by
    have hidx : lowerIdx (radialGluing D) (radialCollapse D y) = lowerIdx D y := by cases y <;> rfl
    cases x with
    | piecePt _ _ => rfl
    | edgePt i _ _ _ =>
      change @decide ((radialGluing D).tree.IsAnc i
        (lowerIdx (radialGluing D) (radialCollapse D y))) (Classical.propDecidable _) = _
      rw [selectPortal_edgePt, hidx]; rfl
  have hport : ∀ (z : TreeGluedSpace D) (b : Bool),
      (portal (radialGluing D) (radialCollapse D z) b).1 = (portal D z b).1 ∧
      (portal (radialGluing D) (radialCollapse D z) b).2 =
        ⟨(portal D z b).2.1, radialPt D (portal D z b).2.1 (portal D z b).2.2⟩ := fun z b ↦ by
    cases z with
    | piecePt _ _ => exact ⟨rfl, rfl⟩
    | edgePt i _ _ _ => cases b with
      | false => exact ⟨rfl, rfl⟩
      | true => exact ⟨rfl, Sigma.ext rfl (heq_of_eq (by
          change ULift.up.{u} (0 : ℝ) = ULift.up.{u} (dist (D.attachChild i) (D.attachChild i))
          rw [dist_self]))⟩
  rw [dist_eq_selectPortal D hne, dist_eq_selectPortal (radialGluing D) hneR, hsel z₁ z₂,
    hsel z₂ z₁, portalPairDist_def, portalPairDist_def,
    (hport z₁ _).1, (hport z₁ _).2, (hport z₂ _).1, (hport z₂ _).2]
  set p := (portal D z₁ (selectPortal D z₁ z₂)).2; set q := (portal D z₂ (selectPortal D z₂ z₁)).2
  set d := D.tree.lcaDepth p.1 q.1; set upP := upWalk D p.1 p.2 (D.tree.depth p.1 - d)
  set upQ := upWalk D q.1 q.2 (D.tree.depth q.1 - d)
  have hP := upWalk_radialGluing D (D.tree.depth p.1 - d) p.1 p.2
  have hQ := upWalk_radialGluing D (D.tree.depth q.1 - d) q.1 q.2
  have hfst : upP.2.1 = upQ.2.1 := by
    simp only [upP, upQ, upWalk_vert_fst]; exact D.tree.ancAt_lcaDepth p.1 q.1
  rcases hupP : upP.2 with ⟨a, px⟩; rcases hupQ : upQ.2 with ⟨b, qx⟩
  rw [hupP] at hfst hP; rw [hupQ] at hfst hQ; dsimp only at hfst hP hQ; subst hfst
  have hvd_D : vertDist D p q = upP.1 + dist px qx + upQ.1 := by
    rw [vertDist_def]; dsimp only; rw [hupP, hupQ, sigmaPieceDist_same]
  have hvd_R : vertDist (radialGluing D) ⟨p.1, radialPt D p.1 p.2⟩ ⟨q.1, radialPt D q.1 q.2⟩ =
      upP.1 + |dist (D.attachChild a) px - dist (D.attachChild a) qx| + upQ.1 := by
    rw [vertDist_def]; dsimp only [d] at hP hQ ⊢
    have htree : (radialGluing D).tree = D.tree := rfl
    rw [htree, hP.1, hP.2, hQ.1, hQ.2, sigmaPieceDist_same]
    change upP.1 + dist (ULift.up.{u} (dist (D.attachChild a) px))
        (ULift.up.{u} (dist (D.attachChild a) qx)) + upQ.1 = _
    rw [ULift.dist_eq, Real.dist_eq]
  rw [hvd_D, hvd_R, sigmaPieceDist_same]
  have habs_le : |dist (D.attachChild a) px - dist (D.attachChild a) qx| ≤ dist px qx := by
    rw [dist_comm (D.attachChild a) px, dist_comm (D.attachChild a) qx]
    exact abs_dist_sub_le px qx (D.attachChild a)
  exact ⟨by linarith,
    by linarith [abs_nonneg (dist (D.attachChild a) px - dist (D.attachChild a) qx)]⟩

/-- The radial collapse map `radialCollapse D` is `1`-Lipschitz. -/
theorem dist_radialCollapse_le (z₁ z₂ : TreeGluedSpace D) :
    dist (radialCollapse D z₁) (radialCollapse D z₂) ≤ dist z₁ z₂ := by
  by_cases hsame : ∃ i hi t ht s hs, z₁ = edgePt i hi t ht ∧ z₂ = edgePt i hi s hs
  · rcases hsame with ⟨i, hi, t, ht, s, hs, rfl, rfl⟩
    exact (dist_radialCollapse_edgePt_same D hi ht hs).le
  · exact (dist_radialCollapse_bounds_of_ne D
      fun i hi t ht s hs h1 h2 ↦ hsame ⟨i, hi, t, ht, s, hs, h1, h2⟩).1

/-- Exact LCA decomposition upper bound: when `z₁, z₂` do not lie on the same open edge,
`dist z₁ z₂` is bounded above by the radial-tree distance plus the LCA intra-piece distance. -/
theorem dist_le_dist_radialCollapse_add_lca {z₁ z₂ : TreeGluedSpace D}
    (hne : ∀ i hi t ht s hs, z₁ = edgePt i hi t ht → z₂ = edgePt i hi s hs → False) :
    let p₁ := (portal D z₁ (selectPortal D z₁ z₂)).2
    let p₂ := (portal D z₂ (selectPortal D z₂ z₁)).2
    let d := D.tree.lcaDepth p₁.1 p₂.1
    dist z₁ z₂ ≤ dist (radialCollapse D z₁) (radialCollapse D z₂) +
      sigmaPieceDist D (upWalk D p₁.1 p₁.2 (D.tree.depth p₁.1 - d)).2
        (upWalk D p₂.1 p₂.2 (D.tree.depth p₂.1 - d)).2 :=
  (dist_radialCollapse_bounds_of_ne D hne).2

end RadialCollapse
/-! ### Section 2: Direct-Sum Piece Embedding into $\ell^p(\mathbb{N})$ -/
section PieceSumEmbed
variable {I : Type u} (D : TreeGluing I)

/-- Parent of the depth-`depth a + 1` ancestor of `i` equals `a` whenever `a` is a strict
ancestor of `i`. -/
theorem parent_ancAt_succ {a i : I} (hne : i ≠ a) (hanc : D.tree.IsAnc a i) :
    D.tree.parent (D.tree.ancAt i (D.tree.depth a + 1)) = a := by
  have hlt : D.tree.depth a < D.tree.depth i := lt_of_le_of_ne hanc.depth_le fun hd ↦ hne
    (by have hs := hanc.anc_sub; rw [← hd, Nat.sub_self, D.tree.anc_zero] at hs; exact hs)
  have h1 := D.tree.anc_ancAt (i := i) (d₁ := D.tree.depth a) (d₂ := D.tree.depth a + 1)
    (Nat.le_succ _) (Nat.succ_le_of_lt hlt)
  rw [Nat.add_sub_cancel_left, (D.tree.isAnc_iff_ancAt.mp hanc).2] at h1
  simpa [RootedTreeIndex.anc_def] using h1

/-- The point of piece `a` determined by a sigma vertex `p = ⟨i, x⟩`. -/
noncomputable def pieceShadowVert (p : Σ j, D.X j) (a : I) : D.X a :=
  let _ := Classical.propDecidable
  if h : p.1 = a then h ▸ p.2
  else if hanc : D.tree.IsAnc a p.1 then
    parent_ancAt_succ D h hanc ▸ D.attachParent (D.tree.ancAt p.1 (D.tree.depth a + 1))
  else D.attachChild a

private lemma pieceShadowVert_self (i : I) (x : D.X i) :
    pieceShadowVert D ⟨i, x⟩ i = x := by unfold pieceShadowVert; simp

private lemma pieceShadowVert_of_not_isAnc (p : Σ j, D.X j) {a : I} (hna : ¬ D.tree.IsAnc a p.1) :
    pieceShadowVert D p a = D.attachChild a := by
  unfold pieceShadowVert
  simp only [dite_eq_right (fun h : p.1 = a ↦ hna (h ▸ D.tree.isAnc_refl a)), dite_eq_right hna]

private lemma pieceShadowVert_strict_anc (p : Σ j, D.X j) {a : I} (hne : p.1 ≠ a)
    (hanc : D.tree.IsAnc a p.1) : pieceShadowVert D p a =
      parent_ancAt_succ D hne hanc ▸ D.attachParent (D.tree.ancAt p.1 (D.tree.depth a + 1)) := by
  unfold pieceShadowVert; simp only [dite_eq_right hne, dite_eq_left hanc]

private lemma pieceShadowVert_parent_step (i : I) (hi : i ≠ D.tree.root) (x : D.X i) {a : I}
    (hai : a ≠ i) : pieceShadowVert D ⟨i, x⟩ a = pieceShadowVert D (parEnd D i) a := by
  have hdp := D.tree.depth_parent i hi
  by_cases hanc : D.tree.IsAnc a i
  · have hanc_par := D.tree.isAnc_parent_of_ne hanc hai
    rw [pieceShadowVert_strict_anc D ⟨i, x⟩ (Ne.symm hai) hanc, parEnd_def]
    by_cases hpar_eq : D.tree.parent i = a
    · subst hpar_eq; rw [pieceShadowVert_self]
      have hj : D.tree.ancAt i (D.tree.depth (D.tree.parent i) + 1) = i := by
        rw [hdp, D.tree.ancAt_depth]
      exact eq_of_heq ((eqRec_heq _ _).trans (by rw [hj]))
    · rw [pieceShadowVert_strict_anc D ⟨D.tree.parent i, D.attachParent i⟩ hpar_eq hanc_par]
      have hlt_par : D.tree.depth a < D.tree.depth (D.tree.parent i) :=
        lt_of_le_of_ne hanc_par.depth_le fun hd ↦ hpar_eq (by
          have hs := hanc_par.anc_sub; rw [← hd, Nat.sub_self, D.tree.anc_zero] at hs; exact hs)
      have hj_eq : D.tree.ancAt i (D.tree.depth a + 1) =
          D.tree.ancAt (D.tree.parent i) (D.tree.depth a + 1) := by
        rw [RootedTreeIndex.ancAt_def, RootedTreeIndex.ancAt_def, ← D.tree.anc_succ_right,
          show D.tree.depth (D.tree.parent i) - (D.tree.depth a + 1) + 1 =
            D.tree.depth i - (D.tree.depth a + 1) by omega]
      exact eq_of_heq ((eqRec_heq _ _).trans
        ((congr_arg_heq D.attachParent hj_eq).trans (eqRec_heq _ _).symm))
  · exact (pieceShadowVert_of_not_isAnc D ⟨i, x⟩ hanc).trans
      (pieceShadowVert_of_not_isAnc D (parEnd D i)
        (fun h ↦ hanc (D.tree.isAnc_trans h ⟨1, rfl⟩))).symm

private lemma pieceShadowVert_eq_upWalk (p : Σ j, D.X j) {n : ℕ} (hn : n ≤ D.tree.depth p.1) :
    pieceShadowVert D p (upWalk D p.1 p.2 n).2.1 = (upWalk D p.1 p.2 n).2.2 := by
  induction n generalizing p with
  | zero => rcases p with ⟨i, x⟩; simp [upWalk_zero, pieceShadowVert_self]
  | succ n ih =>
    rcases p with ⟨i, x⟩; dsimp only at hn
    have hi : i ≠ D.tree.root := D.tree.ne_root_of_depth_pos (by omega)
    have hdp := D.tree.depth_parent i hi; rw [upWalk_succ_left]
    have hne : (upWalk D (D.tree.parent i) (D.attachParent i) n).2.1 ≠ i := fun heq ↦ by
      have h1 : D.tree.depth (upWalk D (D.tree.parent i) (D.attachParent i) n).2.1 =
          D.tree.depth (D.tree.parent i) - n := by rw [upWalk_vert_fst, D.tree.depth_anc]
      rw [heq] at h1; omega
    rw [pieceShadowVert_parent_step D i hi x hne]
    exact ih ⟨D.tree.parent i, D.attachParent i⟩ (by dsimp only; omega)

/-- The point of piece `a` determined by `z : TreeGluedSpace D`. -/
noncomputable def pieceShadow (z : TreeGluedSpace D) (a : I) : D.X a :=
  match z with
  | piecePt i x => pieceShadowVert D ⟨i, x⟩ a
  | edgePt i _ _ _ => pieceShadowVert D (parEnd D i) a

/-- Finite set of all ancestor indices of `i` in `D.tree`. -/
noncomputable def ancFinset (i : I) : Finset I :=
  let _ : DecidableEq I := Classical.decEq I
  (Finset.range (D.tree.depth i + 1)).image (fun k ↦ D.tree.anc k i)

private lemma enc_snd_inj (enc : I × ℕ ↪ ℕ) (a : I) :
    Function.Injective (fun n : ℕ ↦ enc (a, n)) :=
  fun _ _ h ↦ (Prod.mk.inj (enc.injective h)).2

private lemma extend_norm_rpow (enc : I × ℕ ↪ ℕ) (a : I) {r : ℝ} (hr : 0 < r) (v : ℕ → ℝ) :
    (fun k ↦ ‖Function.extend (fun n ↦ enc (a, n)) v 0 k‖ ^ r) =
      Function.extend (fun n ↦ enc (a, n)) (fun n ↦ ‖v n‖ ^ r) 0 := by
  have hi := enc_snd_inj enc a
  ext k; by_cases hex : k ∈ Set.range (fun n : ℕ ↦ enc (a, n))
  · rcases hex with ⟨n, rfl⟩; rw [hi.extend_apply, hi.extend_apply]
  · rw [Function.extend_apply' _ _ _ hex, Function.extend_apply' _ _ _ hex,
      Pi.zero_apply, norm_zero, Real.zero_rpow hr.ne']

private lemma extend_norm_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (enc : I × ℕ ↪ ℕ) (a : I)
    (v : lp (fun _ : ℕ ↦ ℝ) p) (k : ℕ) :
    ‖Function.extend (fun n ↦ enc (a, n)) (fun n ↦ v n) 0 k‖ ≤ ‖v‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  by_cases hex : k ∈ Set.range (fun n : ℕ ↦ enc (a, n))
  · rcases hex with ⟨n, rfl⟩
    rw [(enc_snd_inj enc a).extend_apply]; exact lp.norm_apply_le_norm hp0 v n
  · rw [Function.extend_apply' _ _ _ hex, Pi.zero_apply, norm_zero]; exact norm_nonneg v

/-- Isometric inclusion of `lp (fun _ : ℕ ↦ ℝ) p` into the `a`-th coordinate block of `enc`. -/
noncomputable def blockEmbed {p : ℝ≥0∞} [Fact (1 ≤ p)] (enc : I × ℕ ↪ ℕ) (a : I)
    (v : lp (fun _ : ℕ ↦ ℝ) p) : lp (fun _ : ℕ ↦ ℝ) p :=
  ⟨Function.extend (fun n ↦ enc (a, n)) (fun n ↦ v n) 0, by
    change Memℓp (Function.extend (fun n ↦ enc (a, n)) (fun n ↦ v n) 0) p
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    rcases eq_or_ne p ∞ with rfl | hp_top
    · exact memℓp_infty ⟨‖v‖, by rintro _ ⟨k, rfl⟩; exact extend_norm_le enc a v k⟩
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
      rw [memℓp_gen_iff hp_pos, extend_norm_rpow enc a hp_pos,
        summable_extend_zero (enc_snd_inj enc a)]
      exact (lp.memℓp v).summable hp_pos⟩

private lemma norm_blockEmbed_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (enc : I × ℕ ↪ ℕ) (a : I)
    (v : lp (fun _ : ℕ ↦ ℝ) p) : ‖blockEmbed enc a v‖ ≤ ‖v‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rcases eq_or_ne p ∞ with rfl | hp_top
  · exact lp.norm_le_of_forall_le (norm_nonneg v) (extend_norm_le enc a v)
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    refine lp.norm_le_of_tsum_le hp_pos (norm_nonneg v) ?_
    change ∑' k, ‖Function.extend (fun n ↦ enc (a, n)) (fun n ↦ v n) 0 k‖ ^ p.toReal ≤ _
    rw [extend_norm_rpow enc a hp_pos, tsum_extend_zero (enc_snd_inj enc a),
      lp.norm_rpow_eq_tsum hp_pos]

private lemma blockEmbed_sub {p : ℝ≥0∞} [Fact (1 ≤ p)] (enc : I × ℕ ↪ ℕ) (a : I)
    (v w : lp (fun _ : ℕ ↦ ℝ) p) :
    blockEmbed enc a v - blockEmbed enc a w = blockEmbed enc a (v - w) := by
  ext k; change Function.extend (fun n ↦ enc (a, n)) (fun n ↦ v n) 0 k -
      Function.extend (fun n ↦ enc (a, n)) (fun n ↦ w n) 0 k =
    Function.extend (fun n ↦ enc (a, n)) (fun n ↦ (v - w) n) 0 k
  by_cases hex : k ∈ Set.range (fun n : ℕ ↦ enc (a, n))
  · rcases hex with ⟨n, rfl⟩
    simp only [(enc_snd_inj enc a).extend_apply, lp.coeFn_sub, Pi.sub_apply]
  · simp only [Function.extend_apply' _ _ _ hex, Pi.zero_apply, sub_self]

private lemma blockEmbed_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] (enc : I × ℕ ↪ ℕ) (a : I) :
    blockEmbed (p := p) enc a 0 = 0 := by
  simpa only [sub_self] using (blockEmbed_sub enc a (0 : lp (fun _ : ℕ ↦ ℝ) p) 0).symm

/-- Block-packed direct-sum map from `TreeGluedSpace D` into `lp (fun _ : ℕ ↦ ℝ) p` using a
countable encoding `enc : I × ℕ ↪ ℕ` and piece maps `f i : D.X i → lp (fun _ : ℕ ↦ ℝ) p`. -/
noncomputable def pieceSumEmbed {p : ℝ≥0∞} [Fact (1 ≤ p)] (enc : I × ℕ ↪ ℕ)
    (f : ∀ i : I, D.X i → lp (fun _ : ℕ ↦ ℝ) p) (z : TreeGluedSpace D) :
    lp (fun _ : ℕ ↦ ℝ) p :=
  ∑ a ∈ ancFinset D (lowerIdx D z), blockEmbed enc a (f a (pieceShadow D z a))

private lemma pieceSumEmbed_eq_sum_of_subset {p : ℝ≥0∞} [Fact (1 ≤ p)] (enc : I × ℕ ↪ ℕ)
    (f : ∀ i : I, D.X i → lp (fun _ : ℕ ↦ ℝ) p) (hf0 : ∀ i, f i (D.attachChild i) = 0)
    (z : TreeGluedSpace D) {T : Finset I} (hT : ancFinset D (lowerIdx D z) ⊆ T) :
    pieceSumEmbed D enc f z = ∑ a ∈ T, blockEmbed enc a (f a (pieceShadow D z a)) :=
  Finset.sum_subset hT fun a _ ha ↦ by
    have hna : ¬ D.tree.IsAnc a (lowerIdx D z) := by
      rintro ⟨k, hk⟩; refine ha ?_; classical
      simp only [ancFinset, Finset.mem_image, Finset.mem_range]; subst hk
      by_cases hle : k ≤ D.tree.depth (lowerIdx D z)
      · exact ⟨k, by omega, rfl⟩
      · exact ⟨D.tree.depth (lowerIdx D z), Nat.lt_succ_self _,
          by rw [D.tree.anc_depth, D.tree.anc_of_depth_le (by omega)]⟩
    have hsh : pieceShadow D z a = D.attachChild a := by
      cases z with
      | piecePt i x => exact pieceShadowVert_of_not_isAnc D ⟨i, x⟩ hna
      | edgePt i _ _ _ =>
        exact pieceShadowVert_of_not_isAnc D (parEnd D i)
          fun h ↦ hna (D.tree.isAnc_trans h ⟨1, rfl⟩)
    rw [hsh, hf0, blockEmbed_zero]

private lemma pieceSumEmbed_eq_portal {p : ℝ≥0∞} [Fact (1 ≤ p)] (enc : I × ℕ ↪ ℕ)
    (f : ∀ i : I, D.X i → lp (fun _ : ℕ ↦ ℝ) p) (hf0 : ∀ i, f i (D.attachChild i) = 0)
    (z : TreeGluedSpace D) (b : Bool) :
    pieceSumEmbed D enc f z =
      pieceSumEmbed D enc f (piecePt (portal D z b).2.1 (portal D z b).2.2) := by
  classical
  rw [pieceSumEmbed_eq_sum_of_subset D enc f hf0 z
      (Finset.subset_union_left (s₂ := ancFinset D (portal D z b).2.1)),
    pieceSumEmbed_eq_sum_of_subset D enc f hf0 (piecePt (portal D z b).2.1 (portal D z b).2.2)
      (Finset.subset_union_right (s₁ := ancFinset D (lowerIdx D z)))]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg (blockEmbed enc a ∘ f a) ?_
  cases z with
  | piecePt _ _ => rfl
  | edgePt i hi _ _ => cases b with
    | false => rw [portal_edgePt_false]; rfl
    | true =>
      rw [portal_edgePt_true]
      by_cases hai : a = i
      · subst hai; change pieceShadowVert D (parEnd D a) a = pieceShadowVert D (chEnd D a) a
        rw [chEnd_def, pieceShadowVert_self,
          pieceShadowVert_of_not_isAnc D (parEnd D a) (not_isAnc_parent D hi)]
      · change pieceShadowVert D (parEnd D i) a = pieceShadowVert D (chEnd D i) a
        rw [chEnd_def, pieceShadowVert_parent_step D i hi (D.attachChild i) hai]

private lemma pieceSumEmbed_upWalk_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (enc : I × ℕ ↪ ℕ)
    (f : ∀ i : I, D.X i → lp (fun _ : ℕ ↦ ℝ) p) (hf0 : ∀ i, f i (D.attachChild i) = 0)
    {δ L C : ℝ} (hδ : 0 < δ) (hedge : ∀ i, i ≠ D.tree.root → δ ≤ D.edgeLen i)
    (hL : 0 < L) (hC : 0 ≤ C)
    (hf_lip : ∀ i (x y : D.X i), dist (f i x) (f i y) ≤ L * dist x y + C)
    (n : ℕ) (i : I) (x : D.X i) (hn : n ≤ D.tree.depth i) :
    dist (pieceSumEmbed D enc f (piecePt i x))
        (pieceSumEmbed D enc f (piecePt (upWalk D i x n).2.1 (upWalk D i x n).2.2)) ≤
      (L + C / δ) * (upWalk D i x n).1 := by
  classical
  induction n generalizing i x with
  | zero => simp [upWalk_zero]
  | succ n ih =>
    have hi : i ≠ D.tree.root := D.tree.ne_root_of_depth_pos (by omega)
    have hdp := D.tree.depth_parent i hi; rw [upWalk_succ_left]
    have h1 : pieceSumEmbed D enc f (piecePt i x) -
        pieceSumEmbed D enc f (piecePt (D.tree.parent i) (D.attachParent i)) =
        blockEmbed enc i (f i x) := by
      rw [pieceSumEmbed_eq_sum_of_subset D enc f hf0 (piecePt i x)
          (Finset.subset_union_left (s₂ := ancFinset D (D.tree.parent i))),
        pieceSumEmbed_eq_sum_of_subset D enc f hf0 (piecePt (D.tree.parent i) (D.attachParent i))
          (Finset.subset_union_right (s₁ := ancFinset D i))]
      change (∑ a ∈ ancFinset D i ∪ ancFinset D (D.tree.parent i),
          blockEmbed enc a (f a (pieceShadowVert D ⟨i, x⟩ a))) -
        (∑ a ∈ ancFinset D i ∪ ancFinset D (D.tree.parent i),
          blockEmbed enc a (f a (pieceShadowVert D (parEnd D i) a))) = _
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · rw [pieceShadowVert_self,
          pieceShadowVert_of_not_isAnc D (parEnd D i) (not_isAnc_parent D hi),
          hf0, blockEmbed_zero, sub_zero]
      · intro a _ hai; rw [pieceShadowVert_parent_step D i hi x hai, sub_self]
      · exact fun h ↦ absurd (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, by simp, rfl⟩)) h
    have hstep : dist (pieceSumEmbed D enc f (piecePt i x))
        (pieceSumEmbed D enc f (piecePt (D.tree.parent i) (D.attachParent i))) ≤
        dist (f i x) (f i (D.attachChild i)) := by
      rw [dist_eq_norm, h1, dist_eq_norm, hf0, sub_zero]; exact norm_blockEmbed_le enc i (f i x)
    have hC_le : C ≤ (C / δ) * D.edgeLen i := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; exact mul_le_mul_of_nonneg_left (hedge i hi) hC
    dsimp only
    linarith [dist_triangle (pieceSumEmbed D enc f (piecePt i x))
      (pieceSumEmbed D enc f (piecePt (D.tree.parent i) (D.attachParent i)))
      (pieceSumEmbed D enc f (piecePt (upWalk D (D.tree.parent i) (D.attachParent i) n).2.1
        (upWalk D (D.tree.parent i) (D.attachParent i) n).2.2)),
      ih (D.tree.parent i) (D.attachParent i) (by omega), hf_lip i x (D.attachChild i),
      mul_nonneg hL.le (D.edgeLen_pos i hi).le,
      mul_nonneg (div_nonneg hC hδ.le) (dist_nonneg (x := x) (y := D.attachChild i))]

/-- Global coarse Lipschitz upper bound for `pieceSumEmbed`:
`dist (pieceSumEmbed z₁) (pieceSumEmbed z₂) ≤ (L + C / δ) * dist z₁ z₂ + C`. -/
theorem dist_pieceSumEmbed_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (enc : I × ℕ ↪ ℕ)
    (f : ∀ i : I, D.X i → lp (fun _ : ℕ ↦ ℝ) p) (hf0 : ∀ i, f i (D.attachChild i) = 0)
    {δ L C : ℝ} (hδ : 0 < δ) (hedge : ∀ i, i ≠ D.tree.root → δ ≤ D.edgeLen i)
    (hL : 0 < L) (hC : 0 ≤ C)
    (hf_lip : ∀ i (x y : D.X i), dist (f i x) (f i y) ≤ L * dist x y + C)
    (z₁ z₂ : TreeGluedSpace D) :
    dist (pieceSumEmbed D enc f z₁) (pieceSumEmbed D enc f z₂) ≤
      (L + C / δ) * dist z₁ z₂ + C := by
  classical
  have hK_nn : 0 ≤ L + C / δ := by positivity
  by_cases hsame : ∃ i hi t ht s hs, z₁ = edgePt i hi t ht ∧ z₂ = edgePt i hi s hs
  · rcases hsame with ⟨i, hi, t, ht, s, hs, rfl, rfl⟩
    have heq : pieceSumEmbed D enc f (edgePt i hi t ht) =
        pieceSumEmbed D enc f (edgePt i hi s hs) := by
      rw [pieceSumEmbed_eq_portal D enc f hf0 (edgePt i hi t ht) false,
        pieceSumEmbed_eq_portal D enc f hf0 (edgePt i hi s hs) false,
        portal_edgePt_false, portal_edgePt_false]
    rw [heq, dist_self]; exact add_nonneg (mul_nonneg hK_nn dist_nonneg) hC
  · have hne : ∀ i hi t ht s hs, z₁ = edgePt i hi t ht → z₂ = edgePt i hi s hs → False :=
      fun i hi t ht s hs h1 h2 ↦ hsame ⟨i, hi, t, ht, s, hs, h1, h2⟩
    set pa := selectPortal D z₁ z₂; set pb := selectPortal D z₂ z₁
    rw [pieceSumEmbed_eq_portal D enc f hf0 z₁ pa, pieceSumEmbed_eq_portal D enc f hf0 z₂ pb,
      dist_eq_selectPortal D hne, portalPairDist_def]
    set v₁ := (portal D z₁ pa).2; set v₂ := (portal D z₂ pb).2; set d := D.tree.lcaDepth v₁.1 v₂.1
    set up1 := upWalk D v₁.1 v₁.2 (D.tree.depth v₁.1 - d)
    set up2 := upWalk D v₂.1 v₂.2 (D.tree.depth v₂.1 - d)
    have hfst : up1.2.1 = up2.2.1 := by
      simp only [up1, up2, upWalk_vert_fst]; exact D.tree.ancAt_lcaDepth v₁.1 v₂.1
    have hu1 := pieceSumEmbed_upWalk_le D enc f hf0 hδ hedge hL hC hf_lip
      (D.tree.depth v₁.1 - d) v₁.1 v₁.2 (Nat.sub_le _ _)
    have hu2 := pieceSumEmbed_upWalk_le D enc f hf0 hδ hedge hL hC hf_lip
      (D.tree.depth v₂.1 - d) v₂.1 v₂.2 (Nat.sub_le _ _)
    rcases hup1 : up1.2 with ⟨a, px⟩; rcases hup2 : up2.2 with ⟨b, qx⟩
    rw [hup1] at hfst hu1; rw [hup2] at hfst hu2; dsimp only at hfst hu1 hu2; subst hfst
    have hmid : dist (pieceSumEmbed D enc f (piecePt a px))
        (pieceSumEmbed D enc f (piecePt a qx)) ≤ dist (f a px) (f a qx) := by
      have hdiff : pieceSumEmbed D enc f (piecePt a px) - pieceSumEmbed D enc f (piecePt a qx) =
          blockEmbed enc a (f a px - f a qx) := by
        rw [pieceSumEmbed, pieceSumEmbed]
        change (∑ c ∈ ancFinset D a, blockEmbed enc c (f c (pieceShadowVert D ⟨a, px⟩ c))) -
          (∑ c ∈ ancFinset D a, blockEmbed enc c (f c (pieceShadowVert D ⟨a, qx⟩ c))) = _
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a]
        · rw [pieceShadowVert_self, pieceShadowVert_self, blockEmbed_sub]
        · intro c _ hca
          by_cases hanc : D.tree.IsAnc c a
          · rw [pieceShadowVert_strict_anc D ⟨a, px⟩ (Ne.symm hca) hanc,
              pieceShadowVert_strict_anc D ⟨a, qx⟩ (Ne.symm hca) hanc, sub_self]
          · rw [pieceShadowVert_of_not_isAnc D ⟨a, px⟩ hanc,
              pieceShadowVert_of_not_isAnc D ⟨a, qx⟩ hanc, sub_self]
        · exact fun ha_nm ↦ absurd (Finset.mem_image.mpr ⟨0, by simp, rfl⟩) ha_nm
      rw [dist_eq_norm, dist_eq_norm, hdiff]; exact norm_blockEmbed_le enc a _
    have htri := dist_triangle4 (pieceSumEmbed D enc f (piecePt v₁.1 v₁.2))
      (pieceSumEmbed D enc f (piecePt a px)) (pieceSumEmbed D enc f (piecePt a qx))
      (pieceSumEmbed D enc f (piecePt v₂.1 v₂.2))
    rw [dist_comm (pieceSumEmbed D enc f (piecePt a qx))] at htri
    have hvd : vertDist D v₁ v₂ = up1.1 + dist px qx + up2.1 := by
      rw [vertDist_def]; dsimp only; rw [hup1, hup2, sigmaPieceDist_same]
    have hport_nn : ∀ (z : TreeGluedSpace D) (c : Bool), 0 ≤ (portal D z c).1 := fun z c ↦ by
      cases z with
      | piecePt _ _ => rw [portal_piecePt]
      | edgePt _ _ _ ht => cases c <;> [rw [portal_edgePt_false]; rw [portal_edgePt_true]] <;>
          linarith [ht.1, ht.2]
    have hmul : (L + C / δ) * vertDist D v₁ v₂ ≤
        (L + C / δ) * ((portal D z₁ pa).1 + vertDist D v₁ v₂ + (portal D z₂ pb).1) :=
      mul_le_mul_of_nonneg_left (by linarith [hport_nn z₁ pa, hport_nn z₂ pb]) hK_nn
    rw [hvd] at hmul ⊢
    linarith [hf_lip a px qx, mul_nonneg (div_nonneg hC hδ.le) (dist_nonneg (x := px) (y := qx))]

/-- Single-LCA-piece lower bound: for any `z₁, z₂` with selected portals `p₁, p₂` and LCA piece
`a`, there exist `q₁, q₂ : D.X a` realizing `sigmaPieceDist` at `a` with
`dist (f a q₁) (f a q₂) ≤ dist (pieceSumEmbed z₁) (pieceSumEmbed z₂)`. -/
theorem dist_piece_le_dist_pieceSumEmbed {p : ℝ≥0∞} [Fact (1 ≤ p)] (enc : I × ℕ ↪ ℕ)
    (f : ∀ i : I, D.X i → lp (fun _ : ℕ ↦ ℝ) p) (hf0 : ∀ i, f i (D.attachChild i) = 0)
    (z₁ z₂ : TreeGluedSpace D) :
    let p₁ := (portal D z₁ (selectPortal D z₁ z₂)).2
    let p₂ := (portal D z₂ (selectPortal D z₂ z₁)).2
    let d := D.tree.lcaDepth p₁.1 p₂.1
    let a := D.tree.lca p₁.1 p₂.1
    ∃ (q₁ q₂ : D.X a), sigmaPieceDist D (upWalk D p₁.1 p₁.2 (D.tree.depth p₁.1 - d)).2
        (upWalk D p₂.1 p₂.2 (D.tree.depth p₂.1 - d)).2 = dist q₁ q₂ ∧
      dist (f a q₁) (f a q₂) ≤ dist (pieceSumEmbed D enc f z₁) (pieceSumEmbed D enc f z₂) := by
  dsimp only
  set b₁ := selectPortal D z₁ z₂; set b₂ := selectPortal D z₂ z₁
  set p₁ := (portal D z₁ b₁).2; set p₂ := (portal D z₂ b₂).2
  set d := D.tree.lcaDepth p₁.1 p₂.1; set a := D.tree.lca p₁.1 p₂.1
  set up1 := upWalk D p₁.1 p₁.2 (D.tree.depth p₁.1 - d)
  set up2 := upWalk D p₂.1 p₂.2 (D.tree.depth p₂.1 - d)
  have h1_fst : up1.2.1 = a := by
    simp only [up1, upWalk_vert_fst, a, RootedTreeIndex.lca_def, RootedTreeIndex.ancAt_def, d]
  have h2_fst : up2.2.1 = a := by
    simp only [up2, upWalk_vert_fst, a, RootedTreeIndex.lca_def, d]
    exact (D.tree.ancAt_lcaDepth p₁.1 p₂.1).symm
  have hsh1 := pieceShadowVert_eq_upWalk D p₁ (Nat.sub_le (D.tree.depth p₁.1) d)
  have hsh2 := pieceShadowVert_eq_upWalk D p₂ (Nat.sub_le (D.tree.depth p₂.1) d)
  rcases hup1 : up1.2 with ⟨a₁, q₁⟩; rcases hup2 : up2.2 with ⟨a₂, q₂⟩
  rw [hup1] at h1_fst hsh1; rw [hup2] at h2_fst hsh2; dsimp only at h1_fst h2_fst hsh1 hsh2
  cases h1_fst; cases h2_fst
  refine ⟨q₁, q₂, sigmaPieceDist_same D a q₁ q₂, ?_⟩
  rw [pieceSumEmbed_eq_portal D enc f hf0 z₁ b₁, pieceSumEmbed_eq_portal D enc f hf0 z₂ b₂,
    ← hsh1, ← hsh2, dist_eq_norm, dist_eq_norm]
  have henc_val : ∀ (z : TreeGluedSpace D) (n : ℕ),
      pieceSumEmbed D enc f z (enc (a, n)) = f a (pieceShadow D z a) n := fun z n ↦ by
    classical
    have hlp_sum : ∀ (s : Finset I) (g : I → lp (fun _ : ℕ ↦ ℝ) p) (k : ℕ),
        (∑ b ∈ s, g b) k = ∑ b ∈ s, g b k := fun s g k ↦
      Finset.induction_on s (by simp) fun b s hb ih ↦ by
        rw [Finset.sum_insert hb, Finset.sum_insert hb, lp.coeFn_add, Pi.add_apply, ih]
    rw [pieceSumEmbed_eq_sum_of_subset D enc f hf0 z (Finset.subset_insert a _), hlp_sum,
      Finset.sum_eq_single a]
    · exact (enc_snd_inj enc a).extend_apply _ _ n
    · intro b _ hba
      exact Function.extend_apply' _ _ _ fun ⟨m, hm⟩ ↦ hba (Prod.mk.inj (enc.injective hm)).1
    · exact fun ha ↦ absurd (Finset.mem_insert_self a _) ha
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rcases eq_or_ne p ∞ with rfl | hp_top
  · refine lp.norm_le_of_forall_le (norm_nonneg _) fun n ↦ ?_
    have h := lp.norm_apply_le_norm hp0
      (pieceSumEmbed D enc f (piecePt p₁.1 p₁.2) - pieceSumEmbed D enc f (piecePt p₂.1 p₂.2))
      (enc (a, n))
    simp only [lp.coeFn_sub, Pi.sub_apply, henc_val] at h; exact h
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    refine lp.norm_le_of_forall_sum_le hp_pos (norm_nonneg _) fun s ↦ ?_
    have hsum : ∑ n ∈ s, ‖(f a (pieceShadowVert D p₁ a) - f a (pieceShadowVert D p₂ a)) n‖ ^
          p.toReal =
        ∑ k ∈ s.image (fun n ↦ enc (a, n)),
          ‖(pieceSumEmbed D enc f (piecePt p₁.1 p₁.2) -
            pieceSumEmbed D enc f (piecePt p₂.1 p₂.2)) k‖ ^ p.toReal := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd (enc.injective h))]
      exact Finset.sum_congr rfl fun n _ ↦ by simp only [lp.coeFn_sub, Pi.sub_apply, henc_val]; rfl
    rw [hsum]; exact lp.sum_rpow_le_norm_rpow hp_pos _ _

end PieceSumEmbed
/-! ### Section 3: Hume's $\ell^1$ Embedding and $\ell^p$ Compression Permanence Theorems -/
section Permanence
variable {I : Type u} (D : TreeGluing I)

/-- Helper `Fact (1 ≤ ENNReal.ofReal q)` from `1 ≤ q`. -/
theorem fact_one_le_ofReal {q : ℝ} (hq : 1 ≤ q) : Fact (1 ≤ ENNReal.ofReal q) :=
  ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq⟩

/-- Every countable-index radial tree-glued space $(1, 6)$-quasi-isometrically embeds into a
countable simplicial tree. -/
theorem exists_radialTree_tree [Countable I] :
    ∃ (V : Type u) (_ : Countable V) (G : SimpleGraph V) (hG : G.IsTree),
      let _ : MetricSpace V := hG.connected.metricSpace
      ∃ ψ : TreeGluedSpace (radialGluing D) → V, IsQuasiIsometricEmbedding 1 6 ψ := by
  have _ := isRealTree_radialGluing D; have _ := separableSpace_radialGluing D
  obtain ⟨V, hV, G, hG, ψ, hψ⟩ := IsRealTree.exists_roughIsometry_countable_tree
    (T := TreeGluedSpace (radialGluing D))
  let _ : MetricSpace V := hG.connected.metricSpace
  exact ⟨V, hV, G, hG, ψ, hψ.isQuasiIsometricEmbedding⟩

/-- Assembles a radial-tree $\ell^p$ profile embedding and uniform piece $\ell^p$ profile embeddings
into an $\ell^p$ profile embedding of `TreeGluedSpace D` for any monotone doubling profile `ρ`. -/
theorem exists_assembled_profile [Countable I] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {δ L₁ C₁ L₂ C₂ M B : ℝ} (hδ : 0 < δ) (hedge : ∀ i, i ≠ D.tree.root → δ ≤ D.edgeLen i)
    (hL₁ : 0 < L₁) (hC₁ : 0 ≤ C₁) (hL₂ : 0 < L₂) (hC₂ : 0 ≤ C₂)
    {ρ : ℝ → ℝ} (hρ_mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → ρ a ≤ ρ b)
    (hρ_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ ρ t) (hM : 1 ≤ M) (hB : 0 ≤ B)
    (hρ_half : ∀ t : ℝ, 0 ≤ t → ρ t ≤ M * ρ (t / 2) + B)
    (φT : TreeGluedSpace (radialGluing D) → lp (fun _ : ℕ ↦ ℝ) p)
    (hφT : ∀ r₁ r₂, L₁⁻¹ * ρ (dist r₁ r₂) - C₁ ≤ dist (φT r₁) (φT r₂) ∧
      dist (φT r₁) (φT r₂) ≤ L₁ * dist r₁ r₂ + C₁)
    (f : ∀ i : I, D.X i → lp (fun _ : ℕ ↦ ℝ) p)
    (hf : ∀ i (x y : D.X i), L₂⁻¹ * ρ (dist x y) - C₂ ≤ dist (f i x) (f i y) ∧
      dist (f i x) (f i y) ≤ L₂ * dist x y + C₂) :
    ∃ (Φ : TreeGluedSpace D → lp (fun _ : ℕ ↦ ℝ) p) (L C : ℝ), 1 ≤ L ∧ 0 ≤ C ∧
      ∀ z₁ z₂ : TreeGluedSpace D, L⁻¹ * ρ (dist z₁ z₂) - C ≤ dist (Φ z₁) (Φ z₂) ∧
        dist (Φ z₁) (Φ z₂) ≤ L * dist z₁ z₂ + C := by
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  have hlp : AdmitsLpEmbedding p (lp (fun _ : ℕ ↦ ℝ) p) :=
    ⟨1, 0, id, isometry_id.isQuasiIsometricEmbedding⟩
  obtain ⟨Lp, Cp, pack, hpack⟩ := hlp.prod hlp
  have hLp_pos : 0 < Lp := hpack.pos
  let f0 : ∀ i : I, D.X i → lp (fun _ : ℕ ↦ ℝ) p := fun i x ↦ f i x - f i (D.attachChild i)
  have hf0_zero : ∀ i, f0 i (D.attachChild i) = 0 := fun i ↦ sub_self _
  have hf0_dist : ∀ i (x y : D.X i), dist (f0 i x) (f0 i y) = dist (f i x) (f i y) :=
    fun i x y ↦ by simp [f0, dist_eq_norm]
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat (I × ℕ)
  let emb : I × ℕ ↪ ℕ := ⟨enc, henc⟩; let Ψ := pieceSumEmbed D emb f0
  let L₀ : ℝ := max L₁ L₂; let C₀ : ℝ := max C₁ C₂
  let L : ℝ := max 1 (max (Lp * max L₁ (L₂ + C₂ / δ)) (M * (Lp * L₀)))
  let C : ℝ := max (Lp * C₀ + Cp) (Lp⁻¹ * C₀ + Cp + (Lp * L₀)⁻¹ * B)
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le hL₁ (le_max_left _ _)
  have hC₀_nn : 0 ≤ C₀ := hC₁.trans (le_max_left _ _)
  refine ⟨fun z ↦ pack (φT (radialCollapse D z), Ψ z), L, C, le_max_left _ _,
    (add_nonneg (mul_nonneg hLp_pos.le hC₀_nn) hpack.nonneg).trans (le_max_left _ _),
    fun z₁ z₂ ↦ ?_⟩
  let u₁ := (φT (radialCollapse D z₁), Ψ z₁); let u₂ := (φT (radialCollapse D z₂), Ψ z₂)
  have hhi : dist (pack u₁) (pack u₂) ≤ L * dist z₁ z₂ + C := by
    have hmax : dist u₁ u₂ ≤ max L₁ (L₂ + C₂ / δ) * dist z₁ z₂ + C₀ := by
      rw [Prod.dist_eq, max_le_iff]; refine ⟨?_, ?_⟩
      · linarith [(hφT (radialCollapse D z₁) (radialCollapse D z₂)).2,
          mul_le_mul_of_nonneg_left (dist_radialCollapse_le D z₁ z₂) hL₁.le,
          mul_le_mul_of_nonneg_right (le_max_left L₁ (L₂ + C₂ / δ))
            (dist_nonneg (x := z₁) (y := z₂)), le_max_left C₁ C₂]
      · linarith [dist_pieceSumEmbed_le D emb f0 hf0_zero hδ hedge hL₂ hC₂
            (fun i x y ↦ by rw [hf0_dist]; exact (hf i x y).2) z₁ z₂,
          mul_le_mul_of_nonneg_right (le_max_right L₁ (L₂ + C₂ / δ))
            (dist_nonneg (x := z₁) (y := z₂)), le_max_right C₁ C₂]
    linarith [hpack.dist_le u₁ u₂, mul_le_mul_of_nonneg_left hmax hLp_pos.le,
      mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _) :
        Lp * max L₁ (L₂ + C₂ / δ) ≤ L) (dist_nonneg (x := z₁) (y := z₂)),
      le_max_left (Lp * C₀ + Cp) (Lp⁻¹ * C₀ + Cp + (Lp * L₀)⁻¹ * B)]
  have hlo : ∀ r : ℝ, dist z₁ z₂ / 2 ≤ r → L₀⁻¹ * ρ r - C₀ ≤ dist u₁ u₂ →
      L⁻¹ * ρ (dist z₁ z₂) - C ≤ dist (pack u₁) (pack u₂) := fun r hr hbound ↦ by
    have hinv : L⁻¹ ≤ M⁻¹ * (Lp * L₀)⁻¹ := by
      rw [← mul_inv]; exact inv_anti₀ (by positivity) ((le_max_right _ _).trans (le_max_right _ _))
    have h1 : ρ (dist z₁ z₂) ≤ M * ρ r + B := by
      linarith [hρ_half (dist z₁ z₂) dist_nonneg,
        mul_le_mul_of_nonneg_left (hρ_mono (by positivity) hr) hM_pos.le]
    have hstep2 : (M⁻¹ * (Lp * L₀)⁻¹) * (M * ρ r + B) =
        (Lp * L₀)⁻¹ * ρ r + M⁻¹ * ((Lp * L₀)⁻¹ * B) := by field_simp [hM_pos.ne']
    have hM_inv : M⁻¹ * ((Lp * L₀)⁻¹ * B) ≤ (Lp * L₀)⁻¹ * B := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hM)
        (by positivity : 0 ≤ (Lp * L₀)⁻¹ * B)
    have hprod_inv : Lp⁻¹ * (L₀⁻¹ * ρ r - C₀) = (Lp * L₀)⁻¹ * ρ r - Lp⁻¹ * C₀ := by
      rw [mul_sub, ← mul_assoc, ← mul_inv]
    linarith [mul_le_mul hinv h1 (hρ_nn _ dist_nonneg) (by positivity), hpack.le_dist u₁ u₂,
      mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hLp_pos.le),
      le_max_right (Lp * C₀ + Cp) (Lp⁻¹ * C₀ + Cp + (Lp * L₀)⁻¹ * B)]
  have hfrom_T : dist z₁ z₂ / 2 ≤ dist (radialCollapse D z₁) (radialCollapse D z₂) →
      L⁻¹ * ρ (dist z₁ z₂) - C ≤ dist (pack u₁) (pack u₂) := fun hR ↦ hlo _ hR (by
    linarith [(hφT (radialCollapse D z₁) (radialCollapse D z₂)).1,
      (by rw [Prod.dist_eq]; exact le_max_left _ _ :
        dist (φT (radialCollapse D z₁)) (φT (radialCollapse D z₂)) ≤ dist u₁ u₂),
      mul_le_mul_of_nonneg_right (inv_anti₀ hL₁ (le_max_left L₁ L₂))
        (hρ_nn _ (dist_nonneg (x := radialCollapse D z₁) (y := radialCollapse D z₂))),
      le_max_left C₁ C₂])
  refine ⟨?_, hhi⟩
  by_cases hsame : ∃ i hi t ht s hs, z₁ = edgePt i hi t ht ∧ z₂ = edgePt i hi s hs
  · rcases hsame with ⟨i, hi, t, ht, s, hs, rfl, rfl⟩
    exact hfrom_T
      (by rw [dist_radialCollapse_edgePt_same D hi ht hs]; exact half_le_self dist_nonneg)
  · have hlca_add := dist_le_dist_radialCollapse_add_lca D
      fun i hi t ht s hs h1 h2 ↦ hsame ⟨i, hi, t, ht, s, hs, h1, h2⟩
    dsimp only at hlca_add
    obtain ⟨q₁, q₂, hsig, hblock⟩ := dist_piece_le_dist_pieceSumEmbed D emb f0 hf0_zero z₁ z₂
    rw [hsig] at hlca_add
    rcases le_total (dist z₁ z₂ / 2) (dist (radialCollapse D z₁) (radialCollapse D z₂)) with hR | hR
    · exact hfrom_T hR
    · have hP := (hf _ q₁ q₂).1; rw [← hf0_dist] at hP
      exact hlo (dist q₁ q₂) (by linarith) (by
        linarith [(by rw [Prod.dist_eq]; exact le_max_right _ _ : dist (Ψ z₁) (Ψ z₂) ≤ dist u₁ u₂),
          mul_le_mul_of_nonneg_right (inv_anti₀ hL₂ (le_max_right L₁ L₂))
            (hρ_nn _ (dist_nonneg (x := q₁) (y := q₂))), le_max_right C₁ C₂])

/-- **Hume's $\ell^1$ Embedding Permanence for Tree-Glued Spaces**: if `I` is countable, `0 < δ`
lower-bounds all non-root edge lengths of `D`, `1 ≤ L`, `0 ≤ C`, and every piece `D.X i` admits an
`(L, C)`-quasi-isometric embedding into $\ell^1(\mathbb{N}, \mathbb{R})$, then
`TreeGluedSpace D` admits an $\ell^1$ quasi-isometric embedding. -/
theorem admitsLpEmbedding_one_of_uniform [Countable I] {δ L C : ℝ}
    (hδ : 0 < δ) (hedge : ∀ i, i ≠ D.tree.root → δ ≤ D.edgeLen i) (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hX : ∀ i : I, ∃ f : D.X i → lp (fun _ : ℕ ↦ ℝ) 1, IsQuasiIsometricEmbedding L C f) :
    AdmitsLpEmbedding 1 (TreeGluedSpace D) := by
  classical
  obtain ⟨V, _, G, hG, ψ, hψ⟩ := exists_radialTree_tree D
  let _ : MetricSpace V := hG.connected.metricSpace
  obtain ⟨L₁, C₁, φT, hφT⟩ := hψ.admitsLpEmbedding hG.admitsLpEmbedding_one
  choose f hf using hX
  obtain ⟨Φ, L', C', hL', hC', hdist⟩ := exists_assembled_profile D (p := 1)
    hδ hedge hφT.pos hφT.nonneg (zero_lt_one.trans_le hL) hC
    (ρ := id) (fun _ h ↦ h) (fun _ ht ↦ ht) (M := 2) (B := 0) (by norm_num) le_rfl
    (fun t _ ↦ by dsimp only [id]; linarith) φT (fun r₁ r₂ ↦ ⟨hφT.le_dist r₁ r₂, hφT.dist_le r₁ r₂⟩)
    f (fun i x y ↦ ⟨(hf i).le_dist x y, (hf i).dist_le x y⟩)
  exact ⟨L', C', Φ, hL', hC', hdist⟩

/-- **Hume's Polynomial $\ell^q$ Compression Permanence**: if `I` is countable, `0 < δ`
lower-bounds all non-root edge lengths of `D`, `1 ≤ q`, `α ≤ 1`, `β ∈ (0, α)`, and every piece
`D.X i` uniformly admits an `(L, C)` $\ell^q$ compression embedding at exponent `α`, then
`TreeGluedSpace D` has $\ell^q$ compression at exponent `β`. -/
theorem hasLpCompressionWith_of_uniform [Countable I] {δ q α β L C : ℝ}
    (hδ : 0 < δ) (hedge : ∀ i, i ≠ D.tree.root → δ ≤ D.edgeLen i)
    (hq : 1 ≤ q) (hα1 : α ≤ 1) (hβ : β ∈ Set.Ioo (0 : ℝ) α) (hL : 0 < L) (hC : 0 ≤ C)
    (hX : let _ := fact_one_le_ofReal hq
      ∀ i : I, ∃ f : D.X i → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal q),
        ∀ x y : D.X i, L⁻¹ * (dist x y) ^ α - C ≤ dist (f x) (f y) ∧
          dist (f x) (f y) ≤ L * dist x y + C) :
    let _ := fact_one_le_ofReal hq
    HasLpCompressionWith (ENNReal.ofReal q) β (TreeGluedSpace D) := by
  classical
  let _ := fact_one_le_ofReal hq; have hβ0 := hβ.1; have hβα := hβ.2
  obtain ⟨V, _, G, hG, ψ, hψ⟩ := exists_radialTree_tree D
  let _ : MetricSpace V := hG.connected.metricSpace
  obtain ⟨-, φT, L₁, C₁, hL₁, hC₁, hφT⟩ := hψ.hasLpCompressionWith
    (hG.hasLpCompressionWith hq hβ0 (hβα.trans_le hα1))
  choose f hf using hX
  have hf_β : ∀ i (x y : D.X i), L⁻¹ * (dist x y) ^ β - (C + L⁻¹) ≤ dist (f i x) (f i y) ∧
      dist (f i x) (f i y) ≤ L * dist x y + (C + L⁻¹) := fun i x y ↦ by
    obtain ⟨hlo, hhi⟩ := hf i x y; refine ⟨?_, by linarith [inv_nonneg.mpr hL.le]⟩
    by_cases hd : dist x y ≤ 1
    · linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_one dist_nonneg hd hβ0.le)
        (inv_nonneg.mpr hL.le), dist_nonneg (x := f i x) (y := f i y)]
    · linarith [mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hd) hβα.le) (inv_nonneg.mpr hL.le),
        inv_nonneg.mpr hL.le]
  obtain ⟨Φ, L', C', hL', hC', hdist⟩ := exists_assembled_profile D (p := ENNReal.ofReal q)
    hδ hedge hL₁ hC₁ hL (by positivity : 0 ≤ C + L⁻¹) (ρ := fun t ↦ t ^ β)
    (fun ha hab ↦ Real.rpow_le_rpow ha hab hβ0.le) (fun t ht ↦ Real.rpow_nonneg ht β)
    (M := (2 : ℝ) ^ β) (B := 0) (Real.one_le_rpow (by norm_num) hβ0.le) le_rfl
    (fun t ht ↦ by rw [add_zero, ← Real.mul_rpow (by norm_num) (by positivity)]; ring_nf; rfl)
    φT hφT f hf_β
  exact ⟨hβ0.le, Φ, L', C', zero_lt_one.trans_le hL', hC', hdist⟩

/-- **$\ell^q$ Compression Exponent Lower Bound for Uniform Pieces**: under uniform `(L, C)`
$\ell^q$ compression at exponent `α ∈ (0, 1]` on all pieces of a countable-index tree-glued space
with positive lower edge-length bound,
`α ≤ lpCompressionExponent (ENNReal.ofReal q) (TreeGluedSpace D)`. -/
theorem lpCompressionExponent_ge_of_uniform [Countable I] {δ q α L C : ℝ}
    (hδ : 0 < δ) (hedge : ∀ i, i ≠ D.tree.root → δ ≤ D.edgeLen i)
    (hq : 1 ≤ q) (hα0 : 0 < α) (hα1 : α ≤ 1) (hL : 0 < L) (hC : 0 ≤ C)
    (hX : let _ := fact_one_le_ofReal hq
      ∀ i : I, ∃ f : D.X i → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal q),
        ∀ x y : D.X i, L⁻¹ * (dist x y) ^ α - C ≤ dist (f x) (f y) ∧
          dist (f x) (f y) ≤ L * dist x y + C) :
    let _ := fact_one_le_ofReal hq
    α ≤ lpCompressionExponent (ENNReal.ofReal q) (TreeGluedSpace D) := by
  let _ := fact_one_le_ofReal hq; dsimp only; by_contra hlt; push Not at hlt
  let β : ℝ := max (α / 2) ((lpCompressionExponent (ENNReal.ofReal q) (TreeGluedSpace D) + α) / 2)
  have hβ0 : 0 < β := lt_of_lt_of_le (half_pos hα0) (le_max_left _ _)
  have hβα : β < α := max_lt (half_lt_self hα0) (by linarith)
  have hle := (hasLpCompressionWith_of_uniform D hδ hedge hq hα1 ⟨hβ0, hβα⟩ hL hC
    hX).le_lpCompressionExponent (hβα.le.trans hα1)
  linarith [le_max_right (α / 2)
    ((lpCompressionExponent (ENNReal.ofReal q) (TreeGluedSpace D) + α) / 2)]

/-- **Finite-Family Quasi-Isometric Piece Permanence**: if `I` is countable, `0 < δ` lower-bounds
all non-root edge lengths of `D`, `κ` is finite and nonempty, `M : κ → Type*` is a finite family
of pseudometric spaces, and every piece `D.X i` uniformly `(L, C)`-quasi-isometrically embeds into
some `M (μ i)`, then the minimum $\ell^q$ compression exponent of `M` lower-bounds that of
`TreeGluedSpace D`. -/
theorem lpCompressionExponent_ge_min_of_uniform_qi_finite [Countable I]
    {κ : Type*} [Fintype κ] [Nonempty κ] (M : κ → Type*) [∀ k, PseudoMetricSpace (M k)]
    {δ q L C : ℝ} (hδ : 0 < δ) (hedge : ∀ i, i ≠ D.tree.root → δ ≤ D.edgeLen i)
    (hq : 1 ≤ q) (hL : 1 ≤ L) (hC : 0 ≤ C) (μ : I → κ)
    (hX : ∀ i : I, ∃ g : D.X i → M (μ i), IsQuasiIsometricEmbedding L C g) :
    let _ := fact_one_le_ofReal hq
    Finset.univ.inf' Finset.univ_nonempty
        (fun k : κ ↦ lpCompressionExponent (ENNReal.ofReal q) (M k)) ≤
      lpCompressionExponent (ENNReal.ofReal q) (TreeGluedSpace D) := by
  classical
  let _ := fact_one_le_ofReal hq; dsimp only
  set α₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun k : κ ↦ lpCompressionExponent (ENNReal.ofReal q) (M k))
  have hα0_nn : 0 ≤ α₀ := Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦
    (lpCompressionExponent_mem_Icc (ENNReal.ofReal q) (M k)).1
  rcases eq_or_lt_of_le hα0_nn with hα0_eq | hα0_pos
  · rw [← hα0_eq]; exact (lpCompressionExponent_mem_Icc (ENNReal.ofReal q) (TreeGluedSpace D)).1
  · obtain ⟨k₀⟩ := ‹Nonempty κ›
    have hα0_le1 : α₀ ≤ 1 := (Finset.inf'_le _ (Finset.mem_univ k₀)).trans
      (lpCompressionExponent_mem_Icc (ENNReal.ofReal q) (M k₀)).2
    by_contra hlt; push Not at hlt
    let γ : ℝ :=
      max (α₀ / 2) ((lpCompressionExponent (ENNReal.ofReal q) (TreeGluedSpace D) + α₀) / 2)
    have hγ0 : 0 < γ := lt_of_lt_of_le (half_pos hα0_pos) (le_max_left _ _)
    have hγα₀ : γ < α₀ := max_lt (half_lt_self hα0_pos) (by linarith)
    have hM_γ : ∀ k : κ, HasLpCompressionWith (ENNReal.ofReal q) γ (M k) := fun k ↦ by
      obtain ⟨β, ⟨_, hβ⟩, hγβ⟩ := exists_lt_of_lt_csSup
        (⟨0, zero_le_one, hasLpCompressionWith_zero (ENNReal.ofReal q) (M k)⟩ :
          {β : ℝ | β ≤ 1 ∧ HasLpCompressionWith (ENNReal.ofReal q) β (M k)}.Nonempty)
        (hγα₀.trans_le (Finset.inf'_le _ (Finset.mem_univ k)))
      exact hβ.anti hγ0.le hγβ.le
    choose φM LM CM hLM hCM hφM using fun k ↦ (hM_γ k).2
    let S_L : ℝ := Finset.univ.sup' Finset.univ_nonempty LM
    let S_C : ℝ := Finset.univ.sup' Finset.univ_nonempty CM
    let L' : ℝ := max S_L 1 * max L ((2 * L) ^ γ)
    let C' : ℝ := max S_C 0 + S_L * C + L'⁻¹ * (2 * L * C) ^ γ
    have hL_pos : 0 < L := zero_lt_one.trans_le hL
    have hLM_le : ∀ k, LM k ≤ S_L := fun k ↦ Finset.le_sup' LM (Finset.mem_univ k)
    have hCM_le : ∀ k, CM k ≤ S_C := fun k ↦ Finset.le_sup' CM (Finset.mem_univ k)
    have hLM_pos : 0 < S_L := (hLM k₀).trans_le (hLM_le k₀); have hL'_pos : 0 < L' := by positivity
    have hX_unif : ∀ i : I, ∃ f : D.X i → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal q),
        ∀ x y : D.X i, L'⁻¹ * (dist x y) ^ γ - C' ≤ dist (f x) (f y) ∧
          dist (f x) (f y) ≤ L' * dist x y + C' := fun i ↦ by
      obtain ⟨g, hg⟩ := hX i; refine ⟨φM (μ i) ∘ g, fun x y ↦ ?_⟩
      obtain ⟨hloM, hhiM⟩ := hφM (μ i) (g x) (g y)
      have hCM_i : CM (μ i) ≤ C' := by
        linarith [hCM_le (μ i), le_max_left S_C 0,
          (by positivity : 0 ≤ S_L * C + L'⁻¹ * (2 * L * C) ^ γ)]
      refine ⟨?_, ?_⟩
      · by_cases hsmall : dist x y ≤ 2 * L * C
        · linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hsmall hγ0.le)
            (inv_nonneg.mpr hL'_pos.le), (by positivity : 0 ≤ max S_C 0 + S_L * C),
            dist_nonneg (x := (φM (μ i) ∘ g) x) (y := (φM (μ i) ∘ g) y)]
        · have hsub : (2 * L)⁻¹ * dist x y ≤ dist (g x) (g y) := by
            have hC_le : C ≤ (2 * L)⁻¹ * dist x y := by
              rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith [lt_of_not_ge hsmall]
            have heq : L⁻¹ * dist x y - (2 * L)⁻¹ * dist x y = (2 * L)⁻¹ * dist x y := by
              field_simp [hL_pos.ne']; ring
            linarith [hg.le_dist x y]
          have hpow : ((2 * L)⁻¹) ^ γ * (dist x y) ^ γ ≤ (dist (g x) (g y)) ^ γ := by
            rw [← Real.mul_rpow (by positivity) dist_nonneg]
            exact Real.rpow_le_rpow (by positivity) hsub hγ0.le
          have hinv : L'⁻¹ ≤ (LM (μ i))⁻¹ * ((2 * L)⁻¹) ^ γ := by
            rw [Real.inv_rpow (by positivity), ← mul_inv]
            exact inv_anti₀ (mul_pos (hLM (μ i)) (by positivity))
              (mul_le_mul ((hLM_le (μ i)).trans (le_max_left _ 1)) (le_max_right _ _)
                (by positivity) (by positivity))
          have h1 : L'⁻¹ * (dist x y) ^ γ ≤ (LM (μ i))⁻¹ * (((2 * L)⁻¹) ^ γ * (dist x y) ^ γ) :=
            (mul_le_mul_of_nonneg_right hinv (by positivity)).trans_eq (mul_assoc _ _ _)
          exact (by linarith [mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (hLM (μ i)).le)] :
            L'⁻¹ * dist x y ^ γ - C' ≤ dist (φM (μ i) (g x)) (φM (μ i) (g y)))
      · exact (by linarith [mul_le_mul (hLM_le (μ i)) (hg.dist_le x y) dist_nonneg hLM_pos.le,
            mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left S_L 1) (le_max_left L ((2 * L) ^ γ))
              hL_pos.le (by positivity) : S_L * L ≤ L') (dist_nonneg (x := x) (y := y)),
            hCM_le (μ i), le_max_left S_C 0, (by positivity : 0 ≤ L'⁻¹ * (2 * L * C) ^ γ)] :
          dist (φM (μ i) (g x)) (φM (μ i) (g y)) ≤ L' * dist x y + C')
    have hγ_le := lpCompressionExponent_ge_of_uniform D hδ hedge hq hγ0 (hγα₀.le.trans hα0_le1)
      hL'_pos (by positivity) hX_unif
    linarith [le_max_right (α₀ / 2)
      ((lpCompressionExponent (ENNReal.ofReal q) (TreeGluedSpace D) + α₀) / 2)]

/-- **Unit Compression Exponent Corollary for Finite Quasi-Isometric Piece Families**: if every
member `M k` of the finite family has $\ell^q$ compression exponent $1$, then
`TreeGluedSpace D` has $\ell^q$ compression exponent $1$. -/
theorem lpCompressionExponent_eq_one_of_uniform_qi_finite [Countable I]
    {κ : Type*} [Finite κ] [Nonempty κ] (M : κ → Type*) [∀ k, PseudoMetricSpace (M k)]
    {δ q L C : ℝ} (hδ : 0 < δ) (hedge : ∀ i, i ≠ D.tree.root → δ ≤ D.edgeLen i)
    (hq : 1 ≤ q) (hL : 1 ≤ L) (hC : 0 ≤ C) (μ : I → κ)
    (hX : ∀ i : I, ∃ g : D.X i → M (μ i), IsQuasiIsometricEmbedding L C g)
    (hM1 : ∀ k : κ, let _ := fact_one_le_ofReal hq
      lpCompressionExponent (ENNReal.ofReal q) (M k) = 1) :
    let _ := fact_one_le_ofReal hq
    lpCompressionExponent (ENNReal.ofReal q) (TreeGluedSpace D) = 1 := by
  let _ := fact_one_le_ofReal hq; have _ : Fintype κ := Fintype.ofFinite κ
  refine le_antisymm (lpCompressionExponent_mem_Icc (ENNReal.ofReal q) (TreeGluedSpace D)).2 ?_
  have hge := lpCompressionExponent_ge_min_of_uniform_qi_finite D M hδ hedge hq hL hC μ hX
  dsimp only at hge; obtain ⟨k₀⟩ := ‹Nonempty κ›
  rwa [le_antisymm ((Finset.inf'_le _ (Finset.mem_univ k₀)).trans (hM1 k₀).le)
    (Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ (hM1 k).ge)] at hge

/-- **Hume's Concave $(C_q)$ Compression Permanence**: if `I` is countable, `0 < δ` lower-bounds
all non-root edge lengths of `D`, `1 ≤ q`, `f : ℕ → ℕ` is discrete concave and satisfies Hume's
condition $(C_q)$, and every piece `D.X i` uniformly admits an `(L, C)` concave `f`-compression
embedding into $\ell^q(\mathbb{N}, \mathbb{R})$, then `TreeGluedSpace D` admits concave $\ell^q$
compression `f`. -/
theorem hasConcaveLpCompression_of_uniform [Countable I] {δ q L C : ℝ}
    (hδ : 0 < δ) (hedge : ∀ i, i ≠ D.tree.root → δ ≤ D.edgeLen i)
    (hq : 1 ≤ q) {f : ℕ → ℕ} (hf : IsConcaveNat f) (hCp : SatisfiesCpCondition q f)
    (hL : 0 < L) (hC : 0 ≤ C)
    (hX : let _ := fact_one_le_ofReal hq
      ∀ i : I, ∃ φ : D.X i → lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal q),
        ∀ x y : D.X i, L⁻¹ * (f ⌊dist x y⌋₊ : ℝ) - C ≤ dist (φ x) (φ y) ∧
          dist (φ x) (φ y) ≤ L * dist x y + C) :
    let _ := fact_one_le_ofReal hq
    HasConcaveLpCompression (ENNReal.ofReal q) f (TreeGluedSpace D) := by
  classical
  let _ := fact_one_le_ofReal hq
  obtain ⟨V, _, G, hG, ψ, hψ⟩ := exists_radialTree_tree D
  let _ : MetricSpace V := hG.connected.metricSpace
  obtain ⟨φT, L₁, C₁, hL₁, hC₁, hφT⟩ :=
    hψ.hasConcaveLpCompression hf (hG.hasConcaveLpCompression hq hf hCp)
  choose φ hφ using hX
  have hρ_half : ∀ t : ℝ, 0 ≤ t → (f ⌊t⌋₊ : ℝ) ≤ 2 * (f ⌊t / 2⌋₊ : ℝ) + (f 1 : ℝ) := fun t ht ↦ by
    have hfl_le : ⌊t⌋₊ ≤ 2 * ⌊t / 2⌋₊ + 1 := Nat.le_of_lt_succ (Nat.cast_lt (α := ℝ).mp (by
      push_cast; linarith [Nat.lt_floor_add_one (t / 2), Nat.floor_le ht]))
    exact_mod_cast (hf.monotone hfl_le).trans
      ((hf.add_le _ 1).trans (Nat.add_le_add_right (hf.le_two_mul _) (f 1)))
  obtain ⟨Φ, L', C', hL', hC', hdist⟩ := exists_assembled_profile D (p := ENNReal.ofReal q)
    hδ hedge hL₁ hC₁ hL hC (ρ := fun t ↦ (f ⌊t⌋₊ : ℝ))
    (fun _ hab ↦ Nat.cast_le.mpr (hf.monotone (Nat.floor_mono hab)))
    (fun _ _ ↦ Nat.cast_nonneg _)
    (M := 2) (B := (f 1 : ℝ)) (by norm_num) (Nat.cast_nonneg _) hρ_half φT hφT φ hφ
  exact ⟨Φ, L', C', zero_lt_one.trans_le hL', hC', hdist⟩

end Permanence
end TreeGluedSpace

/-! ### Concrete `[Nontrivial]` Witnesses on `TreeGluedSpace twoRealGluing` -/
section Witnesses

/-- Positive `[Nontrivial]` witness: `TreeGluedSpace twoRealGluing` admits an $\ell^1$
quasi-isometric embedding via `TreeGluedSpace.admitsLpEmbedding_one_of_uniform`. -/
theorem admitsLpEmbedding_one_twoRealGluing :
    AdmitsLpEmbedding 1 (TreeGluedSpace twoRealGluing) := by
  obtain ⟨L, C, f, hf⟩ := admitsLpEmbedding_real 1
  exact TreeGluedSpace.admitsLpEmbedding_one_of_uniform twoRealGluing
    (δ := 1) zero_lt_one (fun _ _ ↦ le_rfl) hf.one_le hf.nonneg (fun _ ↦ ⟨f, hf⟩)

/-- Positive `[Nontrivial]` witness: `TreeGluedSpace twoRealGluing` has $\ell^q$ compression
exponent $1$ for every real $q \ge 1$. -/
theorem lpCompressionExponent_twoRealGluing {q : ℝ} (hq : 1 ≤ q) :
    let _ := TreeGluedSpace.fact_one_le_ofReal hq
    lpCompressionExponent (ENNReal.ofReal q) (TreeGluedSpace twoRealGluing) = 1 := by
  let _ := TreeGluedSpace.fact_one_le_ofReal hq
  exact TreeGluedSpace.lpCompressionExponent_eq_one_of_uniform_qi_finite twoRealGluing
    (κ := Unit) (fun _ ↦ ℝ) (δ := 1) zero_lt_one (fun _ _ ↦ le_rfl) hq le_rfl le_rfl
    (fun _ ↦ ()) (fun _ ↦ ⟨id, isometry_id.isQuasiIsometricEmbedding⟩)
    (fun _ ↦ lpCompressionExponent_real (ENNReal.ofReal q))

end Witnesses
end Metric
