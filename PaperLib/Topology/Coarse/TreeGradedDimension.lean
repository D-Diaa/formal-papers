module

public import PaperLib.Geometry.Metric.TreeGraded.TreeGlued
public import PaperLib.Topology.Coarse.AssouadNagataProduct

/-!
# Brodskiy--Higes Assouad--Nagata Dimension Permanence for Rooted Tree-Glued Spaces

This module proves Brodskiy--Higes permanence of asymptotic Assouad--Nagata dimension
(`Metric.HasAsymptoticAssouadNagataDimLE`, `Metric.asymptoticAssouadNagataDim`) for arbitrary
rooted tree-glued metric spaces `Metric.TreeGluedSpace D`, with **no lower bound** on gluing edge
lengths.

Given a rooted tree gluing `D : Metric.TreeGluing I` whose pieces `D.X i` uniformly admit
`(n + 1)`-metric colorings at every scale `s > 0` with affine diameter bound `c * s + b`, we
construct an explicit `((2 * n + 3) + 1)`-metric coloring of `TreeGluedSpace D` at scale `s` with
diameter bound `(c + 6) * s + b` by partitioning radial annuli of width `2 * s` around the root
attaching point into an edge-cut color class and `n + 1` lifted piece-cut color classes for each
annulus parity.

## Main declarations

- `Metric.IsQuasiIsometricEmbedding.hasMetricColoring_preimage`: pullback of a metric coloring
  along a quasi-isometric embedding.
- `Metric.TreeGluedSpace.hasAsymptoticAssouadNagataDimLE_of_uniform`: Brodskiy--Higes permanence
  giving `HasAsymptoticAssouadNagataDimLE (2 * n + 3) (TreeGluedSpace D)` from uniform affine
  `(n + 1)`-metric colorings on all pieces `D.X i`.
- `Metric.TreeGluedSpace.hasAsymptoticAssouadNagataDimLE_of_uniform_cover`: uniform
  scale-multiplicity cover form giving `HasAsymptoticAssouadNagataDimLE (2 * n + 3)`.
- `Metric.TreeGluedSpace.asymptoticAssouadNagataDim_lt_top_of_uniform`: finiteness of
  `asymptoticAssouadNagataDim (TreeGluedSpace D)` under uniform `HasAsymptoticAssouadNagataDimLE`
  bounds across all pieces.
- `Metric.TreeGluedSpace.asymptoticAssouadNagataDim_lt_top_of_uniform_qi_finite`: finiteness of
  `asymptoticAssouadNagataDim (TreeGluedSpace D)` when every piece uniformly quasi-isometrically
  embeds into one of finitely many model spaces of finite asymptotic Assouad--Nagata dimension.
- `Metric.asymptoticAssouadNagataDim_twoRealGluing_lt_top`: concrete `[Nontrivial]` witness on
  `TreeGluedSpace twoRealGluing`.
-/

@[expose] public section

open Set

universe u

namespace Metric

/-! ### 1. Quasi-Isometric Pullback of Metric Colorings -/

/-- Pulling back an `(n + 1)`-metric coloring at scale `L * s + C` and diameter `D` along an
`(L, C)`-quasi-isometric embedding yields an `(n + 1)`-metric coloring at scale `s` and diameter
`L * D + L * C`. -/
theorem IsQuasiIsometricEmbedding.hasMetricColoring_preimage {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {L C s D : ℝ} {n : ℕ} {f : X → Y}
    (hf : IsQuasiIsometricEmbedding L C f) {𝒲 : Fin (n + 1) → Set (Set Y)}
    (h𝒲 : HasMetricColoring (L * s + C) D n 𝒲) :
    HasMetricColoring s (L * D + L * C) n (fun col ↦ (fun W ↦ f ⁻¹' W) '' 𝒲 col) := by
  have hL : 0 < L := hf.pos
  refine ⟨fun col ↦ ?_, fun col ↦ ?_, fun x ↦ ?_⟩
  · rintro _ ⟨W, hW, rfl⟩ x hx y hy
    have hmul := mul_le_mul_of_nonneg_left
      (show L⁻¹ * dist x y ≤ dist (f x) (f y) + C by linarith [hf.le_dist x y]) hL.le
    rw [mul_inv_cancel_left₀ hL.ne'] at hmul
    linarith [mul_le_mul_of_nonneg_left (h𝒲.1 col W hW (f x) hx (f y) hy) hL.le]
  · rintro _ ⟨W₁, hW₁, rfl⟩ _ ⟨W₂, hW₂, rfl⟩ hne x hx y hy
    have hWne : W₁ ≠ W₂ := fun h ↦ hne (h ▸ rfl)
    have hsep : L * s + C < dist (f x) (f y) := h𝒲.2.1 col hW₁ hW₂ hWne (f x) hx (f y) hy
    have hhi : dist (f x) (f y) ≤ L * dist x y + C := hf.dist_le x y
    exact (mul_lt_mul_iff_right₀ hL).mp (by linarith)
  · obtain ⟨W, hW, hfx⟩ := h𝒲.2.2 (f x)
    obtain ⟨col, hWcol⟩ := mem_iUnion.mp hW
    exact ⟨f ⁻¹' W, mem_iUnion.mpr ⟨col, W, hWcol, rfl⟩, hfx⟩

namespace TreeGluedSpace

variable {I : Type u} (D : TreeGluing I)

/-! ### 2. Radial Geometry and Edge-Splitting Helpers on `TreeGluedSpace D` -/

private lemma isAnc_comparable {a b i : I} (ha : D.tree.IsAnc a i) (hb : D.tree.IsAnc b i) :
    D.tree.IsAnc a b ∨ D.tree.IsAnc b a := by
  rcases le_total (D.tree.depth a) (D.tree.depth b) with hle | hle
  · left
    have h := D.tree.anc_ancAt (i := i) hle hb.depth_le
    rw [(D.tree.isAnc_iff_ancAt.mp hb).2, (D.tree.isAnc_iff_ancAt.mp ha).2] at h
    exact ⟨D.tree.depth b - D.tree.depth a, h⟩
  · right
    have h := D.tree.anc_ancAt (i := i) hle ha.depth_le
    rw [(D.tree.isAnc_iff_ancAt.mp ha).2, (D.tree.isAnc_iff_ancAt.mp hb).2] at h
    exact ⟨D.tree.depth a - D.tree.depth b, h⟩

private lemma not_isAnc_root {j : I} (hj : j ≠ D.tree.root) : ¬ D.tree.IsAnc j D.tree.root := by
  intro h
  have hd := h.depth_le
  rw [D.tree.depth_root] at hd
  exact hj (D.tree.eq_root_of_depth_zero j (Nat.eq_zero_of_le_zero hd))

private lemma isAnc_iff_isAnc_parent_of_not_isAnc {j i₁ i₂ : I}
    (h1 : D.tree.IsAnc j i₁) (h2 : ¬ D.tree.IsAnc j i₂) :
    D.tree.IsAnc i₂ i₁ ↔ D.tree.IsAnc i₂ (D.tree.parent j) := by
  constructor
  · intro h
    rcases isAnc_comparable D h h1 with hle | hge
    · have hne : i₂ ≠ j := fun heq ↦ h2 (heq ▸ D.tree.isAnc_refl j)
      exact D.tree.isAnc_parent_of_ne hle hne
    · exact absurd hge h2
  · intro h
    exact D.tree.isAnc_trans h (D.tree.isAnc_trans ⟨1, rfl⟩ h1)

/-- Exact path-splitting identity at the parent endpoint of a non-root gluing edge `j`: any path
between a point below edge `j` and a point outside the subtree of `j` passes through
`piecePt (D.tree.parent j) (D.attachParent j)`. -/
private lemma dist_split_parEnd {j : I} (hj : j ≠ D.tree.root) {z₁ z₂ : TreeGluedSpace D}
    (h1 : D.tree.IsAnc j (lowerIdx D z₁)) (h2 : ¬ D.tree.IsAnc j (lowerIdx D z₂)) :
    dist z₁ z₂ =
      dist z₁ (piecePt (D.tree.parent j) (D.attachParent j)) +
        dist (piecePt (D.tree.parent j) (D.attachParent j)) z₂ := by
  set p : TreeGluedSpace D := piecePt (D.tree.parent j) (D.attachParent j)
  have hne12 : ∀ i hi t ht s hs, z₁ = edgePt i hi t ht → z₂ = edgePt i hi s hs → False := by
    intro i hi t ht s hs hz₁ hz₂
    rw [hz₁, lowerIdx_edgePt] at h1
    rw [hz₂, lowerIdx_edgePt] at h2
    exact h2 h1
  have hne1p : ∀ i hi t ht s hs, z₁ = edgePt i hi t ht → p = edgePt i hi s hs → False := by
    intro _ _ _ _ _ _ _ hp; dsimp only [p] at hp; cases hp
  have hnep2 : ∀ i hi t ht s hs, p = edgePt i hi t ht → z₂ = edgePt i hi s hs → False := by
    intro _ _ _ _ _ _ hp _; dsimp only [p] at hp; cases hp
  have hsel_z₂ : selectPortal D z₂ z₁ = selectPortal D z₂ p := by
    cases z₂ with
    | piecePt _ _ => rfl
    | edgePt i₂ hi₂ t₂ ht₂ =>
      have h2' : ¬ D.tree.IsAnc j i₂ := by simpa only [lowerIdx_edgePt] using h2
      have hiff := isAnc_iff_isAnc_parent_of_not_isAnc D h1 h2'
      simp only [selectPortal_edgePt, lowerIdx_piecePt, p]
      by_cases h : D.tree.IsAnc i₂ (lowerIdx D z₁)
      · simp only [h, hiff.mp h, decide_true]
      · simp only [h, mt hiff.mpr h, decide_false]
  have hsel_z₁_z₂ : selectPortal D z₁ z₂ = false := by
    cases z₁ with
    | piecePt _ _ => rfl
    | edgePt i₁ hi₁ t₁ ht₁ =>
      have hnot : ¬ D.tree.IsAnc i₁ (lowerIdx D z₂) :=
        fun h ↦ h2 (D.tree.isAnc_trans (by simpa only [lowerIdx_edgePt] using h1) h)
      simp only [selectPortal_edgePt, hnot, decide_false]
  have hsel_z₁_p : selectPortal D z₁ p = false := by
    cases z₁ with
    | piecePt _ _ => rfl
    | edgePt i₁ hi₁ t₁ ht₁ =>
      have hnot : ¬ D.tree.IsAnc i₁ (D.tree.parent j) :=
        fun h ↦ not_isAnc_parent D hj
          (D.tree.isAnc_trans (by simpa only [lowerIdx_edgePt] using h1) h)
      simp only [selectPortal_edgePt, lowerIdx_piecePt, p, hnot, decide_false]
  set b := selectPortal D z₂ p
  have hv₂_not : ¬ D.tree.IsAnc j (portal D z₂ b).2.1 := by
    cases z₂ with
    | piecePt i₂ x₂ => simpa only [portal_piecePt, lowerIdx_piecePt] using h2
    | edgePt i₂ hi₂ t₂ ht₂ =>
      cases b with
      | false =>
        simp only [portal_edgePt_false, parEnd_def]
        exact fun h ↦ h2 (D.tree.isAnc_trans h ⟨1, rfl⟩)
      | true =>
        simp only [portal_edgePt_true, chEnd_def]
        simpa only [lowerIdx_edgePt] using h2
  rw [dist_eq_selectPortal D hne12, dist_eq_selectPortal D hne1p, dist_eq_selectPortal D hnep2,
    hsel_z₂, hsel_z₁_z₂, hsel_z₁_p, selectPortal_piecePt, selectPortal_piecePt,
    portalPairDist_def, portalPairDist_def, portalPairDist_def]
  simp only [portal_piecePt, zero_add, add_zero, p]
  change _ + vertDist D _ _ + _ = (_ + vertDist D _ (parEnd D j)) +
    (vertDist D (parEnd D j) _ + _)
  cases z₁ with
  | piecePt i₁ x₁ =>
    simp only [portal_piecePt, zero_add]
    have hsp := vertDist_split_edge D hj (p := ⟨i₁, x₁⟩) (q := (portal D z₂ b).2)
      (by simpa only [lowerIdx_piecePt] using h1) hv₂_not
    have hpar := vertDist_parEnd_of_isAnc D hj (v := ⟨i₁, x₁⟩)
      (by simpa only [lowerIdx_piecePt] using h1)
    rw [vertDist_comm D (parEnd D j) ⟨i₁, x₁⟩, vertDist_comm D (chEnd D j) ⟨i₁, x₁⟩] at hpar
    linarith
  | edgePt i₁ hi₁ t₁ ht₁ =>
    simp only [portal_edgePt_false]
    by_cases hij : i₁ = j
    · subst hij
      rw [vertDist_self, add_zero]
      ring
    · have h1p : D.tree.IsAnc j (D.tree.parent i₁) :=
        D.tree.isAnc_parent_of_ne (by simpa only [lowerIdx_edgePt] using h1) (Ne.symm hij)
      have hsp := vertDist_split_edge D hj (p := parEnd D i₁) (q := (portal D z₂ b).2) h1p hv₂_not
      have hpar := vertDist_parEnd_of_isAnc D hj (v := parEnd D i₁) h1p
      rw [vertDist_comm D (parEnd D j) (parEnd D i₁),
        vertDist_comm D (chEnd D j) (parEnd D i₁)] at hpar
      linarith

/-- Root basepoint of `TreeGluedSpace D`. -/
private def rootOrigin : TreeGluedSpace D := piecePt D.tree.root (D.attachChild D.tree.root)

/-- Distance from `rootOrigin D` to the entry point `piecePt i (D.attachChild i)` of piece `i`. -/
private noncomputable def entryDist (i : I) : ℝ :=
  dist (rootOrigin D) (piecePt i (D.attachChild i))

/-- Distance from `rootOrigin D` to the parent endpoint of the edge above `i`. -/
private noncomputable def parDist (i : I) : ℝ :=
  dist (rootOrigin D) (piecePt (D.tree.parent i) (D.attachParent i))

private lemma entryDist_root : entryDist D D.tree.root = 0 :=
  dist_self _

private lemma dist_rootOrigin_of_isAnc {j : I} (hj : j ≠ D.tree.root) {z : TreeGluedSpace D}
    (h : D.tree.IsAnc j (lowerIdx D z)) :
    dist (rootOrigin D) z =
      parDist D j + dist (piecePt (D.tree.parent j) (D.attachParent j)) z := by
  have hsp := dist_split_parEnd D hj (z₁ := z) (z₂ := rootOrigin D) h (not_isAnc_root D hj)
  rw [dist_comm z (rootOrigin D),
    dist_comm z (piecePt (D.tree.parent j) (D.attachParent j)),
    dist_comm (piecePt (D.tree.parent j) (D.attachParent j)) (rootOrigin D)] at hsp
  change dist (rootOrigin D) z =
    dist (piecePt (D.tree.parent j) (D.attachParent j)) z + parDist D j at hsp
  linarith

private lemma entryDist_eq_parDist_add_edgeLen {j : I} (hj : j ≠ D.tree.root) :
    entryDist D j = parDist D j + D.edgeLen j := by
  have h := dist_rootOrigin_of_isAnc D hj (z := piecePt j (D.attachChild j)) (D.tree.isAnc_refl j)
  rw [dist_piecePt_piecePt] at h
  change _ = parDist D j + vertDist D (parEnd D j) (chEnd D j) at h
  rw [vertDist_parEnd_chEnd D hj] at h
  exact h

private lemma parDist_lt_entryDist {j : I} (hj : j ≠ D.tree.root) :
    parDist D j < entryDist D j := by
  rw [entryDist_eq_parDist_add_edgeLen D hj]
  linarith [D.edgeLen_pos j hj]

private lemma entryDist_le_parDist_of_ne {a b : I} (hab : D.tree.IsAnc a b) (hne : a ≠ b) :
    entryDist D a ≤ parDist D b := by
  by_cases ha : a = D.tree.root
  · subst ha; rw [entryDist_root]; exact dist_nonneg
  · have hap : D.tree.IsAnc a (D.tree.parent b) := D.tree.isAnc_parent_of_ne hab hne
    have h := dist_rootOrigin_of_isAnc D ha
      (z := piecePt (D.tree.parent b) (D.attachParent b)) hap
    rw [dist_piecePt_piecePt] at h
    change parDist D b = parDist D a + vertDist D (parEnd D a) (parEnd D b) at h
    rw [vertDist_parEnd_of_isAnc D ha hap, ← add_assoc,
      ← entryDist_eq_parDist_add_edgeLen D ha] at h
    linarith [vertDist_nonneg D (chEnd D a) (parEnd D b)]

private lemma dist_rootOrigin_edgePt {i : I} (hi : i ≠ D.tree.root) {t : ℝ}
    (ht : 0 < t ∧ t < D.edgeLen i) :
    dist (rootOrigin D) (edgePt i hi t ht) = parDist D i + t := by
  have h := dist_rootOrigin_of_isAnc D hi (z := edgePt i hi t ht) (D.tree.isAnc_refl i)
  have hedge : dist (piecePt (D.tree.parent i) (D.attachParent i)) (edgePt i hi t ht) = t := by
    rw [← edgeArc_zero D hi, ← edgeArc_of_mem_Ioo D hi ht,
      dist_edgeArc D hi ⟨le_rfl, (D.edgeLen_pos i hi).le⟩ ⟨ht.1.le, ht.2.le⟩,
      zero_sub, abs_neg, abs_of_pos ht.1]
  rw [hedge] at h
  exact h

/-- Any point `z` below an edge `j` that is cut at radial distance `T ∈ (parDist j, entryDist j]`
and satisfies `T ≤ dist o z` lies at distance `dist o z - T` from the cut point
`edgeArc D j hj (T - parDist D j)`. -/
private lemma dist_edgeArc_cut {j : I} (hj : j ≠ D.tree.root) {T : ℝ}
    (hlo : parDist D j < T) (hhi : T ≤ entryDist D j) {z : TreeGluedSpace D}
    (hanc : D.tree.IsAnc j (lowerIdx D z)) (hz : T ≤ dist (rootOrigin D) z) :
    dist (edgeArc D j hj (T - parDist D j)) z = dist (rootOrigin D) z - T := by
  set t₀ : ℝ := T - parDist D j
  have ht₀_pos : 0 < t₀ := sub_pos.mpr hlo
  have ht₀_le : t₀ ≤ D.edgeLen j := by
    have := entryDist_eq_parDist_add_edgeLen D hj; linarith
  have hsplit : dist (rootOrigin D) z =
      parDist D j + dist (piecePt (D.tree.parent j) (D.attachParent j)) z :=
    dist_rootOrigin_of_isAnc D hj hanc
  cases z with
  | piecePt i x =>
    have hanc' : D.tree.IsAnc j i := by simpa only [lowerIdx_piecePt] using hanc
    have hpar : dist (piecePt (D.tree.parent j) (D.attachParent j)) (piecePt i x) =
        D.edgeLen j + vertDist D (chEnd D j) ⟨i, x⟩ := by
      rw [dist_piecePt_piecePt]
      exact vertDist_parEnd_of_isAnc D hj hanc'
    rcases eq_or_lt_of_le ht₀_le with heq | hlt
    · rw [heq, edgeArc_edgeLen D hj, dist_piecePt_piecePt]
      change vertDist D (chEnd D j) ⟨i, x⟩ = _
      linarith
    · rw [edgeArc_of_mem_Ioo D hj ⟨ht₀_pos, hlt⟩,
        dist_eq_selectPortal D (by intro _ _ _ _ _ _ _ h; cases h)]
      simp only [selectPortal_edgePt, lowerIdx_piecePt, hanc', decide_true, selectPortal_piecePt,
        portalPairDist_def, portal_edgePt_true, portal_piecePt, add_zero]
      linarith
  | edgePt i hi t ht =>
    by_cases hij : i = j
    · subst hij
      have hdist_o := dist_rootOrigin_edgePt D hi ht
      rw [hdist_o, ← edgeArc_of_mem_Ioo D hi ht,
        dist_edgeArc D hi ⟨ht₀_pos.le, ht₀_le⟩ ⟨ht.1.le, ht.2.le⟩]
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      ring
    · have hanc' : D.tree.IsAnc j i := by simpa only [lowerIdx_edgePt] using hanc
      have hanc_p : D.tree.IsAnc j (D.tree.parent i) :=
        D.tree.isAnc_parent_of_ne hanc' (Ne.symm hij)
      have hni : ¬ D.tree.IsAnc i j := fun h ↦ hij (D.tree.isAnc_antisymm h hanc')
      have hdist_o : dist (rootOrigin D) (edgePt i hi t ht) =
          parDist D j + D.edgeLen j + vertDist D (chEnd D j) (parEnd D i) + t := by
        rw [dist_rootOrigin_edgePt D hi ht]
        have hp := dist_rootOrigin_of_isAnc D hj (z := piecePt (D.tree.parent i) (D.attachParent i))
          hanc_p
        rw [dist_piecePt_piecePt] at hp
        change parDist D i = parDist D j + vertDist D (parEnd D j) (parEnd D i) at hp
        rw [vertDist_parEnd_of_isAnc D hj hanc_p] at hp
        linarith
      rcases eq_or_lt_of_le ht₀_le with heq | hlt
      · rw [heq, edgeArc_edgeLen D hj,
          dist_eq_selectPortal D (by intro _ _ _ _ _ _ h _; cases h)]
        simp only [selectPortal_piecePt, selectPortal_edgePt, lowerIdx_piecePt, hni, decide_false,
          portalPairDist_def, portal_piecePt, portal_edgePt_false, zero_add]
        change vertDist D (chEnd D j) (parEnd D i) + t = _
        linarith
      · rw [edgeArc_of_mem_Ioo D hj ⟨ht₀_pos, hlt⟩,
          dist_eq_selectPortal D (by intro _ _ _ _ _ _ h₁ h₂; cases h₁; cases h₂; exact hij rfl)]
        simp only [selectPortal_edgePt, lowerIdx_edgePt, hanc', hni, decide_true, decide_false,
          portalPairDist_def, portal_edgePt_true, portal_edgePt_false]
        linarith

/-- Deepest depth `d ≤ D.tree.depth i` whose ancestor of `i` satisfies `entryDist < T`. -/
private noncomputable def topDepth (T : ℝ) (i : I) : ℕ :=
  @Nat.findGreatest (fun d ↦ entryDist D (D.tree.ancAt i d) < T) (Classical.decPred _)
    (D.tree.depth i)

/-- Deepest ancestor of `i` satisfying `entryDist < T`. -/
private noncomputable def topIdx (T : ℝ) (i : I) : I :=
  D.tree.ancAt i (topDepth D T i)

private lemma topDepth_le (T : ℝ) (i : I) : topDepth D T i ≤ D.tree.depth i :=
  @Nat.findGreatest_le _ (Classical.decPred _) _

private lemma entryDist_topIdx_lt {T : ℝ} (hT : 0 < T) (i : I) :
    entryDist D (topIdx D T i) < T :=
  @Nat.findGreatest_spec 0 (fun d ↦ entryDist D (D.tree.ancAt i d) < T) (Classical.decPred _)
    (D.tree.depth i) (Nat.zero_le _) (by simpa [entryDist_root] using hT)

private lemma depth_topIdx (T : ℝ) (i : I) : D.tree.depth (topIdx D T i) = topDepth D T i :=
  D.tree.depth_ancAt (topDepth_le D T i)

private lemma isAnc_topIdx (T : ℝ) (i : I) : D.tree.IsAnc (topIdx D T i) i :=
  D.tree.isAnc_iff_ancAt.mpr
    ⟨by rw [depth_topIdx]; exact topDepth_le D T i, by rw [depth_topIdx]; rfl⟩

private lemma depth_le_topDepth_of_isAnc {T : ℝ} {a i : I} (hanc : D.tree.IsAnc a i)
    (hlt : entryDist D a < T) : D.tree.depth a ≤ topDepth D T i :=
  @Nat.le_findGreatest (D.tree.depth a) (fun d ↦ entryDist D (D.tree.ancAt i d) < T)
    (Classical.decPred _) (D.tree.depth i) hanc.depth_le
    (by rwa [(D.tree.isAnc_iff_ancAt.mp hanc).2])

/-- Relation asserting that `x : D.X i₀` is the canonical tree-projection of `z` onto piece `i₀`:
either `z = piecePt i₀ x`, or `z` lies strictly below a child `j` of `i₀` whose parent attachment
point is `piecePt i₀ x`. -/
private def IsPieceProj (i₀ : I) (z : TreeGluedSpace D) (x : D.X i₀) : Prop :=
  z = piecePt i₀ x ∨
    ∃ j : I, j ≠ D.tree.root ∧ D.tree.parent j = i₀ ∧ D.tree.IsAnc j (lowerIdx D z) ∧
      piecePt i₀ x = piecePt (D.tree.parent j) (D.attachParent j)

/-- The canonical piece projection `IsPieceProj` is `1`-Lipschitz. -/
private lemma dist_le_of_isPieceProj {i₀ : I} {z₁ z₂ : TreeGluedSpace D} {x₁ x₂ : D.X i₀}
    (h1 : IsPieceProj D i₀ z₁ x₁) (h2 : IsPieceProj D i₀ z₂ x₂) :
    dist x₁ x₂ ≤ dist z₁ z₂ := by
  have hiso : dist x₁ x₂ = dist (piecePt (D := D) i₀ x₁) (piecePt i₀ x₂) :=
    ((isometry_pieceIncl D i₀).dist_eq x₁ x₂).symm
  rw [hiso]
  rcases h1 with rfl | ⟨j₁, hj₁, hp₁, ha₁, heq₁⟩
  · rcases h2 with rfl | ⟨j₂, hj₂, hp₂, ha₂, heq₂⟩
    · exact le_rfl
    · have hnot : ¬ D.tree.IsAnc j₂ (lowerIdx D (piecePt (D := D) i₀ x₁)) := by
        rw [lowerIdx_piecePt, ← hp₂]; exact not_isAnc_parent D hj₂
      have hsp := dist_split_parEnd D hj₂ ha₂ hnot
      rw [dist_comm z₂ (piecePt i₀ x₁), ← heq₂] at hsp
      linarith [dist_nonneg (x := z₂) (y := piecePt i₀ x₂),
        dist_comm (piecePt i₀ x₁) (piecePt i₀ x₂)]
  · rcases h2 with rfl | ⟨j₂, hj₂, hp₂, ha₂, heq₂⟩
    · have hnot : ¬ D.tree.IsAnc j₁ (lowerIdx D (piecePt (D := D) i₀ x₂)) := by
        rw [lowerIdx_piecePt, ← hp₁]; exact not_isAnc_parent D hj₁
      have hsp := dist_split_parEnd D hj₁ ha₁ hnot
      rw [← heq₁] at hsp
      linarith [dist_nonneg (x := z₁) (y := piecePt i₀ x₁)]
    · by_cases hj : j₁ = j₂
      · subst hj
        rw [heq₁, ← heq₂, dist_self]
        exact dist_nonneg
      · have hd1 : D.tree.depth j₁ = D.tree.depth i₀ + 1 := by
          have := D.tree.depth_parent j₁ hj₁; rw [hp₁] at this; omega
        have hd2 : D.tree.depth j₂ = D.tree.depth i₀ + 1 := by
          have := D.tree.depth_parent j₂ hj₂; rw [hp₂] at this; omega
        have hnot1 : ¬ D.tree.IsAnc j₁ (lowerIdx D z₂) := fun h ↦ hj (by
          have h1' := (D.tree.isAnc_iff_ancAt.mp h).2
          have h2' := (D.tree.isAnc_iff_ancAt.mp ha₂).2
          rw [hd1] at h1'; rw [hd2] at h2'; exact h1'.symm.trans h2')
        have hsp1 := dist_split_parEnd D hj₁ ha₁ hnot1
        rw [← heq₁] at hsp1
        have hnot2 : ¬ D.tree.IsAnc j₂ (lowerIdx D (piecePt (D := D) i₀ x₁)) := by
          rw [lowerIdx_piecePt, ← hp₂]; exact not_isAnc_parent D hj₂
        have hsp2 := dist_split_parEnd D hj₂ ha₂ hnot2
        rw [← heq₂, dist_comm z₂ (piecePt i₀ x₁), dist_comm (piecePt i₀ x₂) (piecePt i₀ x₁)] at hsp2
        linarith [dist_nonneg (x := z₁) (y := piecePt i₀ x₁),
          dist_nonneg (x := z₂) (y := piecePt i₀ x₂)]

/-! ### 3. Brodskiy--Higes Assouad--Nagata Dimension Permanence -/

/-- **Brodskiy--Higes Assouad--Nagata Dimension Permanence** (uniform coloring form): if every
piece `D.X i` of a rooted tree gluing `D : TreeGluing I` admits an `(n + 1)`-metric coloring at
every scale `s > 0` with uniform affine diameter bound `c * s + b` (`0 < c`, `0 ≤ b`), then
`TreeGluedSpace D` satisfies `HasAsymptoticAssouadNagataDimLE (2 * n + 3) (TreeGluedSpace D)`.
No positive lower bound on the gluing edge lengths `D.edgeLen i` is required. -/
theorem hasAsymptoticAssouadNagataDimLE_of_uniform {n : ℕ} {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b)
    (hpieces : ∀ (i : I) (s : ℝ), 0 < s →
      ∃ 𝒰 : Fin (n + 1) → Set (Set (D.X i)), HasMetricColoring s (c * s + b) n 𝒰) :
    HasAsymptoticAssouadNagataDimLE (2 * n + 3) (TreeGluedSpace D) := by
  classical
  refine hasAsymptoticAssouadNagataDimLE_iff_coloring.mpr
    ⟨c + 6, b, by linarith, hb, fun s hs ↦ ?_⟩
  choose 𝒰_piece h𝒰_piece using fun i ↦ hpieces i s hs
  set r : ℝ := 2 * s
  have hr : 0 < r := by positivity
  let base : Fin 2 → ℕ → ℝ := fun p k ↦ (2 * (k : ℝ) + (p.1 : ℝ)) * r
  let ann : Fin 2 → ℕ → Set (TreeGluedSpace D) := fun p k ↦
    {z | base p k ≤ dist (rootOrigin D) z ∧ dist (rootOrigin D) z < base p k + r}
  have hann_sep : ∀ {p : Fin 2} {k₁ k₂ : ℕ}, k₁ ≠ k₂ →
      ∀ {z₁ z₂ : TreeGluedSpace D}, z₁ ∈ ann p k₁ → z₂ ∈ ann p k₂ → s < dist z₁ z₂ := by
    intro p k₁ k₂ hk z₁ z₂ hz₁ hz₂
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have hk12 : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have htri : dist (rootOrigin D) z₂ ≤ dist (rootOrigin D) z₁ + dist z₁ z₂ :=
        dist_triangle (rootOrigin D) z₁ z₂
      have hbase : base p k₁ + 2 * r ≤ base p k₂ := by dsimp only [base]; nlinarith
      linarith [hz₁.2, hz₂.1]
    · have hk21 : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have htri : dist (rootOrigin D) z₁ ≤ dist (rootOrigin D) z₂ + dist z₁ z₂ := by
        rw [dist_comm z₁ z₂]; exact dist_triangle (rootOrigin D) z₂ z₁
      have hbase : base p k₂ + 2 * r ≤ base p k₁ := by dsimp only [base]; nlinarith
      linarith [hz₁.1, hz₂.2]
  have hT_pos : ∀ {p : Fin 2} {k : ℕ}, 1 ≤ 2 * k + p.1 → 0 < base p k - s := by
    intro p k hpk
    have hge : (1 : ℝ) ≤ 2 * (k : ℝ) + (p.1 : ℝ) := by exact_mod_cast hpk
    dsimp only [base, r]; nlinarith
  let edgeCluster : Fin 2 → ℕ → I → Set (TreeGluedSpace D) := fun p k j ↦
    {z | z ∈ ann p k ∧ D.tree.IsAnc j (lowerIdx D z) ∧
      parDist D j < base p k - s ∧ base p k - s ≤ entryDist D j}
  let pieceCluster : Fin 2 → ℕ → (i₀ : I) → Set (D.X i₀) → Set (TreeGluedSpace D) :=
    fun p k i₀ U ↦
      {z | z ∈ ann p k ∧ topIdx D (base p k - s) (lowerIdx D z) = i₀ ∧
        (∀ j : I, j ≠ D.tree.root → D.tree.IsAnc j (lowerIdx D z) →
          ¬ (parDist D j < base p k - s ∧ base p k - s ≤ entryDist D j)) ∧
        ∃ x ∈ U, IsPieceProj D i₀ z x}
  let fam : Fin 2 × Option (Fin (n + 1)) → Set (Set (TreeGluedSpace D)) := fun col ↦
    match col with
    | (p, none) =>
      {W | (p = 0 ∧ W = ann 0 0) ∨
        ∃ k : ℕ, 1 ≤ 2 * k + p.1 ∧ ∃ j : I, j ≠ D.tree.root ∧ W = edgeCluster p k j}
    | (p, some c₀) =>
      {W | ∃ k : ℕ, 1 ≤ 2 * k + p.1 ∧ ∃ i₀ : I, ∃ U ∈ 𝒰_piece i₀ c₀,
        W = pieceCluster p k i₀ U}
  have hcard : Fintype.card (Fin 2 × Option (Fin (n + 1))) = (2 * n + 3) + 1 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    omega
  let e : Fin ((2 * n + 3) + 1) ≃ Fin 2 × Option (Fin (n + 1)) :=
    (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun idx ↦ fam (e idx), ?_, ?_, ?_⟩
  · -- Uniform diameter bound `(c + 6) * s + b`
    intro idx W hW z₁ hz₁ z₂ hz₂
    dsimp only at hW
    rcases he : e idx with ⟨p, opt⟩
    rw [he] at hW
    cases opt with
    | none =>
      rcases hW with ⟨rfl, rfl⟩ | ⟨k, hpk, j, hj, rfl⟩
      · have h0 : base 0 0 = 0 := by simp [base]
        have htri : dist z₁ z₂ ≤ dist (rootOrigin D) z₁ + dist (rootOrigin D) z₂ := by
          rw [dist_comm (rootOrigin D) z₁]; exact dist_triangle z₁ (rootOrigin D) z₂
        have h1 : dist (rootOrigin D) z₁ < 2 * s := by simpa [h0, r] using hz₁.2
        have h2 : dist (rootOrigin D) z₂ < 2 * s := by simpa [h0, r] using hz₂.2
        nlinarith
      · set T : ℝ := base p k - s
        set q : TreeGluedSpace D := edgeArc D j hj (T - parDist D j)
        have hq1 := dist_edgeArc_cut D hj hz₁.2.2.1 hz₁.2.2.2 hz₁.2.1 (by linarith [hz₁.1.1])
        have hq2 := dist_edgeArc_cut D hj hz₂.2.2.1 hz₂.2.2.2 hz₂.2.1 (by linarith [hz₂.1.1])
        have htri : dist z₁ z₂ ≤ dist q z₁ + dist q z₂ := by
          rw [dist_comm q z₁]; exact dist_triangle z₁ q z₂
        have hlt1 : dist q z₁ < 3 * s := by rw [hq1]; linarith [hz₁.1.2]
        have hlt2 : dist q z₂ < 3 * s := by rw [hq2]; linarith [hz₂.1.2]
        nlinarith
    | some c₀ =>
      rcases hW with ⟨k, hpk, i₀, U, hU, rfl⟩
      rcases hz₁ with ⟨hz₁_ann, htop₁, hnoA₁, x₁, hx₁U, hproj₁⟩
      rcases hz₂ with ⟨hz₂_ann, htop₂, hnoA₂, x₂, hx₂U, hproj₂⟩
      have hproj_dist : ∀ {z : TreeGluedSpace D} {x : D.X i₀},
          z ∈ ann p k → topIdx D (base p k - s) (lowerIdx D z) = i₀ →
          (∀ j : I, j ≠ D.tree.root → D.tree.IsAnc j (lowerIdx D z) →
            ¬ (parDist D j < base p k - s ∧ base p k - s ≤ entryDist D j)) →
          IsPieceProj D i₀ z x → dist z (piecePt i₀ x) ≤ 3 * s := by
        intro z x hz_ann htop hnoA hproj
        rcases hproj with rfl | ⟨j, hj, hpj, hanc_j, heq_x⟩
        · rw [dist_self]; positivity
        · have hdj : D.tree.depth j = topDepth D (base p k - s) (lowerIdx D z) + 1 := by
            have := D.tree.depth_parent j hj
            rw [hpj] at this
            have ht := depth_topIdx D (base p k - s) (lowerIdx D z)
            rw [htop] at ht; omega
          have hT_le_entry : base p k - s ≤ entryDist D j := by
            by_contra hlt
            push Not at hlt
            have hle := depth_le_topDepth_of_isAnc D hanc_j hlt
            omega
          have hT_le_par : base p k - s ≤ parDist D j := by
            by_contra hlt
            push Not at hlt
            exact hnoA j hj hanc_j ⟨hlt, hT_le_entry⟩
          have hsp := dist_rootOrigin_of_isAnc D hj hanc_j
          rw [← heq_x, dist_comm (piecePt i₀ x) z] at hsp
          linarith [hz_ann.2]
      have hd₁ := hproj_dist hz₁_ann htop₁ hnoA₁ hproj₁
      have hd₂ := hproj_dist hz₂_ann htop₂ hnoA₂ hproj₂
      have hdx : dist (piecePt (D := D) i₀ x₁) (piecePt i₀ x₂) ≤ c * s + b := by
        rw [dist_piecePt_piecePt, vertDist_same_piece]
        exact (h𝒰_piece i₀).1 c₀ U hU x₁ hx₁U x₂ hx₂U
      have htri1 := dist_triangle z₁ (piecePt i₀ x₁) z₂
      have htri2 := dist_triangle (piecePt i₀ x₁) (piecePt i₀ x₂) z₂
      rw [dist_comm (piecePt i₀ x₂) z₂] at htri2
      linarith
  · -- `s`-disjointness inside each color class
    intro idx W₁ hW₁ W₂ hW₂ hne z₁ hz₁ z₂ hz₂
    dsimp only at hW₁ hW₂
    rcases he : e idx with ⟨p, opt⟩
    rw [he] at hW₁ hW₂
    cases opt with
    | none =>
      rcases hW₁ with ⟨rfl, rfl⟩ | ⟨k₁, hpk₁, j₁, hj₁, rfl⟩
      · rcases hW₂ with ⟨_, rfl⟩ | ⟨k₂, hpk₂, j₂, hj₂, rfl⟩
        · exact absurd rfl hne
        · have hk2 : 0 ≠ k₂ := by omega
          exact hann_sep hk2 hz₁ hz₂.1
      · rcases hW₂ with ⟨rfl, rfl⟩ | ⟨k₂, hpk₂, j₂, hj₂, rfl⟩
        · have hk1 : k₁ ≠ 0 := by omega
          exact hann_sep hk1 hz₁.1 hz₂
        · by_cases hk : k₁ = k₂
          · subst hk
            have hjne : j₁ ≠ j₂ := fun h ↦ hne (h ▸ rfl)
            have hnot12 : ¬ D.tree.IsAnc j₁ (lowerIdx D z₂) := by
              intro h12
              rcases isAnc_comparable D h12 hz₂.2.1 with hle | hge
              · have := entryDist_le_parDist_of_ne D hle hjne
                linarith [hz₁.2.2.2, hz₂.2.2.1]
              · have := entryDist_le_parDist_of_ne D hge hjne.symm
                linarith [hz₂.2.2.2, hz₁.2.2.1]
            have hsp := dist_split_parEnd D hj₁ hz₁.2.1 hnot12
            have hro := dist_rootOrigin_of_isAnc D hj₁ hz₁.2.1
            rw [dist_comm (piecePt (D.tree.parent j₁) (D.attachParent j₁)) z₁] at hro
            linarith [hz₁.1.1, hz₁.2.2.1,
              dist_nonneg (x := piecePt (D.tree.parent j₁) (D.attachParent j₁)) (y := z₂)]
          · exact hann_sep hk hz₁.1 hz₂.1
    | some c₀ =>
      rcases hW₁ with ⟨k₁, hpk₁, i₁, U₁, hU₁, rfl⟩
      rcases hW₂ with ⟨k₂, hpk₂, i₂, U₂, hU₂, rfl⟩
      by_cases hk : k₁ = k₂
      · subst hk
        by_cases hi : i₁ = i₂
        · subst hi
          have hUne : U₁ ≠ U₂ := fun h ↦ hne (h ▸ rfl)
          rcases hz₁.2.2.2 with ⟨x₁, hx₁U, hproj₁⟩
          rcases hz₂.2.2.2 with ⟨x₂, hx₂U, hproj₂⟩
          exact ((h𝒰_piece i₁).2.1 c₀ hU₁ hU₂ hUne x₁ hx₁U x₂ hx₂U).trans_le
            (dist_le_of_isPieceProj D hproj₁ hproj₂)
        · set T : ℝ := base p k₁ - s
          have hT : 0 < T := hT_pos hpk₁
          have hsep_deep : ∀ {a b : I} {za zb : TreeGluedSpace D},
              a ≠ b → D.tree.depth a ≤ D.tree.depth b →
              za ∈ ann p k₁ → zb ∈ ann p k₁ →
              topIdx D T (lowerIdx D za) = a → topIdx D T (lowerIdx D zb) = b →
              s < dist za zb := by
            intro a b za zb hab hdep hza hzb hta htb
            have hb_ne : b ≠ D.tree.root := fun h ↦ hab (by
              rw [h, D.tree.depth_root] at hdep
              exact (D.tree.eq_root_of_depth_zero a (Nat.eq_zero_of_le_zero hdep)).trans h.symm)
            have hnot_b : ¬ D.tree.IsAnc b (lowerIdx D za) := by
              intro hba
              have hlt_b : entryDist D b < T := htb ▸ entryDist_topIdx_lt D hT (lowerIdx D zb)
              have hle := depth_le_topDepth_of_isAnc D hba hlt_b
              have hda : D.tree.depth a = topDepth D T (lowerIdx D za) := by
                rw [← hta, depth_topIdx]
              have hdeq : D.tree.depth a = D.tree.depth b := by omega
              have ha_anc : D.tree.IsAnc a (lowerIdx D za) := hta ▸ isAnc_topIdx D T (lowerIdx D za)
              have h1' := (D.tree.isAnc_iff_ancAt.mp ha_anc).2
              have h2' := (D.tree.isAnc_iff_ancAt.mp hba).2
              rw [hdeq] at h1'
              exact hab (h1'.symm.trans h2')
            have hb_anc : D.tree.IsAnc b (lowerIdx D zb) := htb ▸ isAnc_topIdx D T (lowerIdx D zb)
            have hsp := dist_split_parEnd D hb_ne hb_anc hnot_b
            have hro := dist_rootOrigin_of_isAnc D hb_ne hb_anc
            have hpar_lt : parDist D b < T :=
              (parDist_lt_entryDist D hb_ne).trans (htb ▸ entryDist_topIdx_lt D hT (lowerIdx D zb))
            rw [dist_comm za zb]
            rw [dist_comm (piecePt (D.tree.parent b) (D.attachParent b)) zb] at hro
            linarith [hzb.1,
              dist_nonneg (x := piecePt (D.tree.parent b) (D.attachParent b)) (y := za)]
          rcases le_total (D.tree.depth i₁) (D.tree.depth i₂) with hdep | hdep
          · exact hsep_deep hi hdep hz₁.1 hz₂.1 hz₁.2.1 hz₂.2.1
          · rw [dist_comm]
            exact hsep_deep (Ne.symm hi) hdep hz₂.1 hz₁.1 hz₂.2.1 hz₁.2.1
      · exact hann_sep hk hz₁.1 hz₂.1
  · -- Covering of `TreeGluedSpace D`
    intro z
    let m : ℕ := ⌊dist (rootOrigin D) z / r⌋₊
    let k : ℕ := m / 2
    let p : Fin 2 := ⟨m % 2, Nat.mod_lt m zero_lt_two⟩
    have hm_eq : (m : ℝ) = 2 * (k : ℝ) + (p.1 : ℝ) := by
      have hdiv : 2 * k + p.1 = m := Nat.div_add_mod m 2
      exact_mod_cast hdiv.symm
    have hm₁ : (m : ℝ) * r ≤ dist (rootOrigin D) z :=
      (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg dist_nonneg hr.le))
    have hm₂ : dist (rootOrigin D) z < ((m : ℝ) + 1) * r :=
      (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (dist (rootOrigin D) z / r))
    rw [hm_eq] at hm₁ hm₂
    have hz_ann : z ∈ ann p k := ⟨by dsimp only [base]; linarith, by dsimp only [base]; linarith⟩
    by_cases hpk0 : 2 * k + p.1 = 0
    · have hk0 : k = 0 := by omega
      have hp0 : p = 0 := Fin.ext (by omega)
      rw [hp0, hk0] at hz_ann
      refine ⟨ann 0 0, mem_iUnion.mpr ⟨e.symm (0, none), ?_⟩, hz_ann⟩
      simp only [Equiv.apply_symm_apply]
      exact Or.inl ⟨rfl, rfl⟩
    · have hpk : 1 ≤ 2 * k + p.1 := Nat.one_le_iff_ne_zero.mpr hpk0
      set T : ℝ := base p k - s
      have hT : 0 < T := hT_pos hpk
      by_cases hcaseA : ∃ j : I, j ≠ D.tree.root ∧ D.tree.IsAnc j (lowerIdx D z) ∧
          parDist D j < T ∧ T ≤ entryDist D j
      · rcases hcaseA with ⟨j, hj, hanc, hpar, hent⟩
        refine ⟨edgeCluster p k j, mem_iUnion.mpr ⟨e.symm (p, none), ?_⟩,
          ⟨hz_ann, hanc, hpar, hent⟩⟩
        simp only [Equiv.apply_symm_apply, fam, mem_ofPred_eq]
        exact Or.inr ⟨k, hpk, j, hj, rfl⟩
      · have hnoA : ∀ j : I, j ≠ D.tree.root → D.tree.IsAnc j (lowerIdx D z) →
            ¬ (parDist D j < T ∧ T ≤ entryDist D j) :=
          fun j hj hanc h ↦ hcaseA ⟨j, hj, hanc, h.1, h.2⟩
        have hex_proj : ∀ i₀ : I, i₀ = topIdx D T (lowerIdx D z) →
            ∃ x : D.X i₀, IsPieceProj D i₀ z x := by
          intro i₀ hi₀
          rcases eq_or_lt_of_le (topDepth_le D T (lowerIdx D z)) with hdeq | hdlt
          · have hi_eq : i₀ = lowerIdx D z := by
              rw [hi₀, topIdx, hdeq, D.tree.ancAt_depth]
            cases z with
            | piecePt i x =>
              have hieq : i₀ = i := hi_eq
              subst hieq
              exact ⟨x, Or.inl rfl⟩
            | edgePt i hi t ht =>
              exfalso
              have hdo := dist_rootOrigin_edgePt D hi ht
              have hent_eq := entryDist_eq_parDist_add_edgeLen D hi
              have hent_lt : entryDist D i < T := by
                have hlt := entryDist_topIdx_lt D hT (lowerIdx D (edgePt i hi t ht))
                rw [← hi₀, hi_eq, lowerIdx_edgePt] at hlt
                exact hlt
              linarith [hz_ann.1, ht.2]
          · set d₀ : ℕ := topDepth D T (lowerIdx D z)
            set j : I := D.tree.ancAt (lowerIdx D z) (d₀ + 1)
            have hdj : D.tree.depth j = d₀ + 1 := D.tree.depth_ancAt hdlt
            have hj_ne : j ≠ D.tree.root := D.tree.ne_root_of_depth_pos (by omega)
            have hpar_j : D.tree.parent j = i₀ := by
              have hanc1 := D.tree.anc_ancAt (i := lowerIdx D z) (d₁ := d₀) (d₂ := d₀ + 1)
                (Nat.le_succ d₀) hdlt
              rw [hi₀]
              simpa [j, topIdx, RootedTreeIndex.anc_succ, RootedTreeIndex.anc_zero] using hanc1
            have hj_anc : D.tree.IsAnc j (lowerIdx D z) :=
              D.tree.isAnc_iff_ancAt.mpr ⟨by rw [hdj]; exact hdlt, by rw [hdj]⟩
            have hcast : piecePt (D := D) i₀ (hpar_j ▸ D.attachParent j) =
                piecePt (D.tree.parent j) (D.attachParent j) := by
              cases hpar_j; rfl
            exact ⟨hpar_j ▸ D.attachParent j, Or.inr ⟨j, hj_ne, hpar_j, hj_anc, hcast⟩⟩
        obtain ⟨x, hx_proj⟩ := hex_proj (topIdx D T (lowerIdx D z)) rfl
        obtain ⟨U, hU, hxU⟩ := (h𝒰_piece (topIdx D T (lowerIdx D z))).2.2 x
        obtain ⟨c₀, hUc₀⟩ := mem_iUnion.mp hU
        refine ⟨pieceCluster p k (topIdx D T (lowerIdx D z)) U,
          mem_iUnion.mpr ⟨e.symm (p, some c₀), ?_⟩,
          ⟨hz_ann, rfl, hnoA, x, hxU, hx_proj⟩⟩
        simp only [Equiv.apply_symm_apply, fam, mem_ofPred_eq]
        exact ⟨k, hpk, topIdx D T (lowerIdx D z), U, hUc₀, rfl⟩

/-- **Brodskiy--Higes Assouad--Nagata Dimension Permanence** (uniform cover-multiplicity form): if
all pieces `D.X i` uniformly admit `(c * s + b)`-bounded covers of `s`-multiplicity at most `n + 1`
for every `s > 0`, then `HasAsymptoticAssouadNagataDimLE (2 * n + 3) (TreeGluedSpace D)`. -/
theorem hasAsymptoticAssouadNagataDimLE_of_uniform_cover {n : ℕ} {c b : ℝ} (hc : 0 < c)
    (hb : 0 ≤ b)
    (hpieces : ∀ (i : I) (s : ℝ), 0 < s →
      ∃ 𝒰 : Set (Set (D.X i)), IsCoverFamily 𝒰 ∧ IsBoundedCover (c * s + b) 𝒰 ∧
        HasScaleMultiplicityLE s (n + 1) 𝒰) :
    HasAsymptoticAssouadNagataDimLE (2 * n + 3) (TreeGluedSpace D) := by
  refine hasAsymptoticAssouadNagataDimLE_of_uniform D (n := n)
    (c := 4 * ((n : ℝ) + 1) * (c + 2)) (b := b) (by positivity) hb fun i s hs ↦ ?_
  set s' : ℝ := 4 * ((n : ℝ) + 1) * s
  have hs' : 0 < s' := by positivity
  obtain ⟨𝒲, hCov, hBdd, hMult⟩ := hpieces i s' hs'
  have hBdd' : IsBoundedCover ((c + 2) * s' + b) (thicken s' '' 𝒲) :=
    (isBoundedCover_image_thicken (s := s') hBdd).mono_bound (by linarith)
  have hMult' : HasPointMultiplicityLE (n + 1) (thicken s' '' 𝒲) :=
    hasPointMultiplicityLE_image_thicken hMult
  have hLeb' : HasLebesgueNumberGE s' (thicken s' '' 𝒲) :=
    hasLebesgueNumberGE_image_thicken hCov
  exact exists_metricColoring_of_lebesgue_pointMultiplicity hs
    (hBdd'.mono_bound (by dsimp only [s']; ring_nf; exact le_rfl)) hMult' hLeb'

/-- If all pieces `D.X i` uniformly satisfy `HasAsymptoticAssouadNagataDimLE` with common dimension
`n` and affine constants `(c, b)`, then `TreeGluedSpace D` has finite asymptotic Assouad--Nagata
dimension. -/
theorem asymptoticAssouadNagataDim_lt_top_of_uniform {n : ℕ} {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b)
    (hpieces : ∀ (i : I) (s : ℝ), 0 < s →
      ∃ 𝒰 : Set (Set (D.X i)), IsCoverFamily 𝒰 ∧ IsBoundedCover (c * s + b) 𝒰 ∧
        HasScaleMultiplicityLE s (n + 1) 𝒰) :
    asymptoticAssouadNagataDim (TreeGluedSpace D) < ⊤ :=
  (asymptoticAssouadNagataDim_le_natCast_iff.mpr
    (hasAsymptoticAssouadNagataDimLE_of_uniform_cover D hc hb hpieces)).trans_lt
      (WithTop.coe_lt_top _)

/-- **Finite-Family Quasi-Isometric Permanence for `TreeGluedSpace`**: if `κ` is a finite index
type, `M k` has finite asymptotic Assouad--Nagata dimension for every `k : κ`, and each piece
`D.X i` admits an `(L, C)`-quasi-isometric embedding into `M (μ i)` with uniform constants
`(L, C)`, then `asymptoticAssouadNagataDim (TreeGluedSpace D) < ⊤`. -/
theorem asymptoticAssouadNagataDim_lt_top_of_uniform_qi_finite {κ : Type*} [Finite κ]
    {M : κ → Type*} [∀ k, PseudoMetricSpace (M k)]
    (hM : ∀ k : κ, asymptoticAssouadNagataDim (M k) < ⊤)
    {L C : ℝ} (μ : I → κ) (f : ∀ i : I, D.X i → M (μ i))
    (hf : ∀ i : I, IsQuasiIsometricEmbedding L C (f i)) :
    asymptoticAssouadNagataDim (TreeGluedSpace D) < ⊤ := by
  classical
  cases nonempty_fintype κ
  have hcol : ∀ k : κ, ∃ n : ℕ, ∃ c b : ℝ, 0 < c ∧ 0 ≤ b ∧ ∀ s : ℝ, 0 < s →
      ∃ 𝒰 : Fin (n + 1) → Set (Set (M k)), HasMetricColoring s (c * s + b) n 𝒰 := fun k ↦ by
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (hM k).ne
    have hle : HasAsymptoticAssouadNagataDimLE n (M k) :=
      asymptoticAssouadNagataDim_le_natCast_iff.mp (hn ▸ le_rfl)
    exact ⟨n, hasAsymptoticAssouadNagataDimLE_iff_coloring.mp hle⟩
  choose n c b hc hb hcov using hcol
  let N : ℕ := Finset.univ.sup n
  let Sc : Finset ℝ := insert 1 (Finset.univ.image c)
  let Sb : Finset ℝ := insert 0 (Finset.univ.image b)
  let c₀ : ℝ := Sc.max' (Finset.insert_nonempty _ _)
  let b₀ : ℝ := Sb.max' (Finset.insert_nonempty _ _)
  have hc₀ : 0 < c₀ := zero_lt_one.trans_le (Sc.le_max' 1 (Finset.mem_insert_self _ _))
  have hb₀ : 0 ≤ b₀ := Sb.le_max' 0 (Finset.mem_insert_self _ _)
  have hle_n : ∀ k : κ, n k ≤ N := fun k ↦ Finset.le_sup (Finset.mem_univ k)
  have hle_c : ∀ k : κ, c k ≤ c₀ := fun k ↦
    Sc.le_max' (c k) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ k)))
  have hle_b : ∀ k : κ, b k ≤ b₀ := fun k ↦
    Sb.le_max' (b k) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem b (Finset.mem_univ k)))
  have hL : 0 < L := (hf D.tree.root).pos
  have hC : 0 ≤ C := (hf D.tree.root).nonneg
  have hpad : ∀ {k : κ} {s : ℝ}, 0 < s →
      ∃ 𝒰 : Fin (N + 1) → Set (Set (M k)), HasMetricColoring s (c₀ * s + b₀) N 𝒰 := by
    intro k s hs
    obtain ⟨𝒱, h𝒱⟩ := hcov k s hs
    let 𝒰 : Fin (N + 1) → Set (Set (M k)) := fun j ↦
      if hj : j.1 < n k + 1 then 𝒱 ⟨j.1, hj⟩ else ∅
    refine ⟨𝒰, fun j ↦ ?_, fun j ↦ ?_, fun y ↦ ?_⟩
    · dsimp only [𝒰]
      split_ifs with hj
      · exact (h𝒱.1 ⟨j.1, hj⟩).mono_bound
          (add_le_add (mul_le_mul_of_nonneg_right (hle_c k) hs.le) (hle_b k))
      · rintro U hU; exact hU.elim
    · dsimp only [𝒰]
      split_ifs with hj
      · exact h𝒱.2.1 ⟨j.1, hj⟩
      · exact Set.pairwise_empty _
    · obtain ⟨V, hV, hyV⟩ := h𝒱.2.2 y
      obtain ⟨j, hVj⟩ := mem_iUnion.mp hV
      have hjN : j.1 < N + 1 := Nat.lt_of_lt_of_le j.2 (Nat.add_le_add_right (hle_n k) 1)
      refine ⟨V, mem_iUnion.mpr ⟨⟨j.1, hjN⟩, ?_⟩, hyV⟩
      simp only [𝒰, j.2, ↓reduceDIte, Fin.eta]
      exact hVj
  have hpieces : ∀ (i : I) (s : ℝ), 0 < s →
      ∃ 𝒰 : Fin (N + 1) → Set (Set (D.X i)),
        HasMetricColoring s ((L * c₀ * L) * s + (L * (c₀ * C + b₀) + L * C)) N 𝒰 := by
    intro i s hs
    obtain ⟨𝒲, h𝒲⟩ := hpad (k := μ i) (s := L * s + C) (by positivity)
    exact ⟨fun col ↦ (fun W ↦ f i ⁻¹' W) '' 𝒲 col,
      ((hf i).hasMetricColoring_preimage h𝒲).mono_bound (by ring_nf; exact le_rfl)⟩
  exact (asymptoticAssouadNagataDim_le_natCast_iff.mpr
    (hasAsymptoticAssouadNagataDimLE_of_uniform D (n := N)
      (c := L * c₀ * L) (b := L * (c₀ * C + b₀) + L * C)
      (by positivity) (by positivity) hpieces)).trans_lt (WithTop.coe_lt_top _)

end TreeGluedSpace

/-! ### 4. Concrete `[Nontrivial]` Witness -/

/-- Concrete `[Nontrivial]` witness: the tree-glued space `TreeGluedSpace twoRealGluing` of two
copies of `ℝ` bridged by a unit edge has finite asymptotic Assouad--Nagata dimension. -/
theorem asymptoticAssouadNagataDim_twoRealGluing_lt_top :
    asymptoticAssouadNagataDim (TreeGluedSpace twoRealGluing) < ⊤ :=
  TreeGluedSpace.asymptoticAssouadNagataDim_lt_top_of_uniform_qi_finite twoRealGluing
    (κ := Unit) (M := fun _ ↦ ℝ)
    (fun _ ↦ asymptoticAssouadNagataDim_real.symm ▸ WithTop.coe_lt_top 1)
    (L := 1) (C := 0) (fun _ ↦ ()) (fun _ ↦ id)
    (fun _ ↦ isometry_id.isQuasiIsometricEmbedding)

end Metric
