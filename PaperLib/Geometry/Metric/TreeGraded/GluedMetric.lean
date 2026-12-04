module

public import PaperLib.Geometry.Metric.TreeGraded.Defs
public import PaperLib.Geometry.Metric.TreeGraded.RootedTree

/-!
# Explicit LCA Path Metric on Rooted Tree-Glued Spaces

This module defines the gluing specification (`Metric.TreeGluing`), the quotient-free carrier
(`Metric.TreeGluedSpace`), the upward-walk and lowest-common-ancestor vertex distance
(`Metric.TreeGluedSpace.upWalk`, `Metric.TreeGluedSpace.vertDist`), the portal-based explicit path
metric (`Metric.instMetricSpaceTreeGluedSpace`), isometric piece inclusions
(`Metric.TreeGluedSpace.isometry_pieceIncl`, `Metric.TreeGluedSpace.isClosed_range_pieceIncl`,
`Metric.TreeGluedSpace.disjoint_range_pieceIncl`), and isometric edge geodesics
(`Metric.TreeGluedSpace.edgeCurve`, `Metric.TreeGluedSpace.isGeodesicSegment_edgeCurve`).

## Main declarations

- `Metric.TreeGluing`, `Metric.TreeGluedSpace`, `Metric.instNonemptyTreeGluedSpace`
- `Metric.TreeGluedSpace.pieceIncl`, `Metric.TreeGluedSpace.parEnd`, `Metric.TreeGluedSpace.chEnd`,
  `Metric.TreeGluedSpace.upWalk`, `Metric.TreeGluedSpace.sigmaPieceDist`,
  `Metric.TreeGluedSpace.vertDist`, `Metric.TreeGluedSpace.vertDist_triangle`,
  `Metric.TreeGluedSpace.vertDist_split_edge`
- `Metric.TreeGluedSpace.portal`, `Metric.TreeGluedSpace.lowerIdx`,
  `Metric.TreeGluedSpace.portalPairDist`, `Metric.TreeGluedSpace.portalDist`,
  `Metric.TreeGluedSpace.gluedDist`, `Metric.instMetricSpaceTreeGluedSpace`
- `Metric.TreeGluedSpace.selectPortal`, `Metric.TreeGluedSpace.dist_eq_selectPortal`
- `Metric.TreeGluedSpace.isometry_pieceIncl`, `Metric.TreeGluedSpace.disjoint_range_pieceIncl`,
  `Metric.TreeGluedSpace.isClosed_range_pieceIncl`, `Metric.TreeGluedSpace.edgeArc`,
  `Metric.TreeGluedSpace.edgeCurve`, `Metric.TreeGluedSpace.isGeodesicSegment_edgeCurve`
-/

@[expose] public section

open Set

namespace Metric

universe u

/-- Gluing specification for a tree of metric spaces indexed by a rooted tree `I : Type u`:
each vertex `i` carries a metric space `X i`, and each non-root vertex `i` is joined to its
parent `tree.parent i` by an edge of positive length `edgeLen i` attaching `attachChild i : X i`
to `attachParent i : X (tree.parent i)`. -/
structure TreeGluing (I : Type u) where
  /-- The underlying rooted index tree. -/
  tree : RootedTreeIndex I
  /-- The family of piece metric spaces indexed by `I`. -/
  X : I → Type u
  /-- The metric space structure on each piece `X i`. -/
  instMetric : ∀ i, MetricSpace (X i)
  /-- Attaching point on the child piece `X i`. -/
  attachChild : ∀ i : I, X i
  /-- Attaching point on the parent piece `X (tree.parent i)`. -/
  attachParent : ∀ i : I, X (tree.parent i)
  /-- Length of the edge joining `attachParent i` to `attachChild i`. -/
  edgeLen : I → ℝ
  /-- Positivity of every non-root edge length. -/
  edgeLen_pos : ∀ i : I, i ≠ tree.root → 0 < edgeLen i

attribute [instance] TreeGluing.instMetric

/-- Quotient-free carrier of the metric space obtained by gluing `D.X i` along positive-length
edges `D.edgeLen i` over `D.tree`. -/
inductive TreeGluedSpace {I : Type u} (D : TreeGluing I) : Type u
  | piecePt (i : I) (x : D.X i) : TreeGluedSpace D
  | edgePt (i : I) (hi : i ≠ D.tree.root) (t : ℝ) (ht : 0 < t ∧ t < D.edgeLen i) :
      TreeGluedSpace D

/-- Every `Metric.TreeGluedSpace D` is nonempty (inhabited by the root attaching point). -/
instance instNonemptyTreeGluedSpace {I : Type u} (D : TreeGluing I) :
    Nonempty (TreeGluedSpace D) :=
  ⟨TreeGluedSpace.piecePt D.tree.root (D.attachChild D.tree.root)⟩

namespace TreeGluedSpace

variable {I : Type u} (D : TreeGluing I)

/-- Canonical inclusion of the `i`-th piece `D.X i` into `Metric.TreeGluedSpace D`. -/
def pieceIncl (i : I) (x : D.X i) : TreeGluedSpace D := piecePt i x

theorem pieceIncl_def (i : I) (x : D.X i) : pieceIncl D i x = piecePt i x := rfl

/-- Parent endpoint of the edge above `i` as a sigma vertex point. -/
def parEnd (i : I) : Σ j, D.X j := ⟨D.tree.parent i, D.attachParent i⟩

theorem parEnd_def (i : I) : parEnd D i = ⟨D.tree.parent i, D.attachParent i⟩ := rfl

/-- Child endpoint of the edge above `i` as a sigma vertex point. -/
def chEnd (i : I) : Σ j, D.X j := ⟨i, D.attachChild i⟩

theorem chEnd_def (i : I) : chEnd D i = ⟨i, D.attachChild i⟩ := rfl

/-- Upward walk of `n` tree-edge steps from `(i, x)`, accumulating path length and vertex point. -/
noncomputable def upWalk (i : I) (x : D.X i) : ℕ → ℝ × (Σ j, D.X j)
  | 0 => (0, ⟨i, x⟩)
  | n + 1 =>
    let res := upWalk i x n
    (res.1 + dist res.2.2 (D.attachChild res.2.1) + D.edgeLen res.2.1,
      ⟨D.tree.parent res.2.1, D.attachParent res.2.1⟩)

theorem upWalk_zero (i : I) (x : D.X i) : upWalk D i x 0 = (0, ⟨i, x⟩) := rfl

theorem upWalk_succ (i : I) (x : D.X i) (n : ℕ) :
    upWalk D i x (n + 1) =
      let res := upWalk D i x n
      (res.1 + dist res.2.2 (D.attachChild res.2.1) + D.edgeLen res.2.1,
        ⟨D.tree.parent res.2.1, D.attachParent res.2.1⟩) := rfl

theorem upWalk_vert_fst (i : I) (x : D.X i) (n : ℕ) :
    (upWalk D i x n).2.1 = D.tree.anc n i := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [upWalk_succ, D.tree.anc_succ, ih]

theorem upWalk_add (i : I) (x : D.X i) (m n : ℕ) :
    let res := upWalk D i x m
    upWalk D i x (m + n) =
      (res.1 + (upWalk D res.2.1 res.2.2 n).1, (upWalk D res.2.1 res.2.2 n).2) := by
  induction n with
  | zero => simp [upWalk_zero]
  | succ n ih =>
    rw [Nat.add_succ, upWalk_succ, ih]; dsimp only; rw [upWalk_succ]; exact Prod.ext (by ring) rfl

theorem upWalk_succ_left (i : I) (x : D.X i) (n : ℕ) :
    upWalk D i x (n + 1) =
      (dist x (D.attachChild i) + D.edgeLen i +
        (upWalk D (D.tree.parent i) (D.attachParent i) n).1,
      (upWalk D (D.tree.parent i) (D.attachParent i) n).2) := by
  have h := upWalk_add D i x 1 n; rw [Nat.add_comm] at h
  rw [h, upWalk_succ, upWalk_zero]; dsimp only; rw [zero_add]

theorem upWalk_cost_nonneg {i : I} (x : D.X i) {n : ℕ} (hn : n ≤ D.tree.depth i) :
    0 ≤ (upWalk D i x n).1 := by
  induction n with
  | zero => simp [upWalk_zero]
  | succ n ih =>
    rw [upWalk_succ]
    have hne : (upWalk D i x n).2.1 ≠ D.tree.root := by
      rw [upWalk_vert_fst]; exact D.tree.ne_root_of_depth_pos (by rw [D.tree.depth_anc]; omega)
    linarith [ih (Nat.le_of_succ_le hn), D.edgeLen_pos _ hne,
      dist_nonneg (x := (upWalk D i x n).2.2) (y := D.attachChild (upWalk D i x n).2.1)]

theorem dist_add_edgeLen_le_upWalk_cost {i : I} (x : D.X i) {n : ℕ} (hpos : 0 < n)
    (hn : n ≤ D.tree.depth i) :
    dist x (D.attachChild i) + D.edgeLen i ≤ (upWalk D i x n).1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
  rw [upWalk_succ_left]
  have hi : i ≠ D.tree.root := D.tree.ne_root_of_depth_pos (by omega)
  have hk : k ≤ D.tree.depth (D.tree.parent i) := by have := D.tree.depth_parent i hi; omega
  linarith [upWalk_cost_nonneg D (D.attachParent i) hk]

/-- Intra-piece distance between sigma vertex points (returning `0` on distinct pieces). -/
noncomputable def sigmaPieceDist (p q : Σ j, D.X j) : ℝ :=
  @dite _ (p.1 = q.1) (Classical.propDecidable _) (fun h ↦ dist (h ▸ p.2) q.2) (fun _ ↦ 0)

@[simp, grind =] theorem sigmaPieceDist_same (i : I) (x y : D.X i) :
    sigmaPieceDist D ⟨i, x⟩ ⟨i, y⟩ = dist x y := by simp [sigmaPieceDist]

@[simp] theorem sigmaPieceDist_self (p : Σ j, D.X j) : sigmaPieceDist D p p = 0 := by
  rcases p with ⟨i, x⟩; simp

theorem sigmaPieceDist_comm (p q : Σ j, D.X j) :
    sigmaPieceDist D p q = sigmaPieceDist D q p := by
  rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩
  by_cases h : i = j
  · subst h; simp [dist_comm]
  · simp [sigmaPieceDist, h, Ne.symm h]

theorem sigmaPieceDist_nonneg (p q : Σ j, D.X j) : 0 ≤ sigmaPieceDist D p q := by
  rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩
  by_cases h : i = j
  · subst h; simp
  · simp [sigmaPieceDist, h]

theorem sigmaPieceDist_triangle {p q r : Σ j, D.X j} (hpq : p.1 = q.1) (hqr : q.1 = r.1) :
    sigmaPieceDist D p r ≤ sigmaPieceDist D p q + sigmaPieceDist D q r := by
  rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩; rcases r with ⟨k, z⟩
  dsimp only at hpq hqr; subst hpq; subst hqr
  simpa only [sigmaPieceDist_same] using dist_triangle x y z

theorem eq_of_sigmaPieceDist_eq_zero {p q : Σ j, D.X j} (hpq : p.1 = q.1)
    (h0 : sigmaPieceDist D p q = 0) : p = q := by
  rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩
  dsimp only at hpq; subst hpq; rw [sigmaPieceDist_same, dist_eq_zero] at h0; rw [h0]

/-- Explicit closed-form lowest-common-ancestor distance between piece points in
`Metric.TreeGluedSpace D`. -/
noncomputable def vertDist (p q : Σ j, D.X j) : ℝ :=
  let d := D.tree.lcaDepth p.1 q.1
  let upP := upWalk D p.1 p.2 (D.tree.depth p.1 - d)
  let upQ := upWalk D q.1 q.2 (D.tree.depth q.1 - d)
  upP.1 + sigmaPieceDist D upP.2 upQ.2 + upQ.1

theorem vertDist_def (p q : Σ j, D.X j) :
    vertDist D p q =
      let d := D.tree.lcaDepth p.1 q.1
      let upP := upWalk D p.1 p.2 (D.tree.depth p.1 - d)
      let upQ := upWalk D q.1 q.2 (D.tree.depth q.1 - d)
      upP.1 + sigmaPieceDist D upP.2 upQ.2 + upQ.1 := rfl

@[simp] theorem vertDist_same_piece (i : I) (x y : D.X i) :
    vertDist D ⟨i, x⟩ ⟨i, y⟩ = dist x y := by simp [vertDist, upWalk_zero]

theorem vertDist_self (p : Σ j, D.X j) : vertDist D p p = 0 := by rcases p with ⟨i, x⟩; simp

theorem vertDist_comm (p q : Σ j, D.X j) : vertDist D p q = vertDist D q p := by
  simp only [vertDist, D.tree.lcaDepth_comm p.1 q.1, sigmaPieceDist_comm]; ring

theorem vertDist_nonneg (p q : Σ j, D.X j) : 0 ≤ vertDist D p q := by
  set d := D.tree.lcaDepth p.1 q.1
  have h1 := upWalk_cost_nonneg D p.2 (Nat.sub_le (D.tree.depth p.1) d)
  have h2 := upWalk_cost_nonneg D q.2 (Nat.sub_le (D.tree.depth q.1) d)
  have h3 := sigmaPieceDist_nonneg D (upWalk D p.1 p.2 (D.tree.depth p.1 - d)).2
    (upWalk D q.1 q.2 (D.tree.depth q.1 - d)).2
  rw [vertDist_def]; linarith

theorem vertDist_parEnd_chEnd {i : I} (hi : i ≠ D.tree.root) :
    vertDist D (parEnd D i) (chEnd D i) = D.edgeLen i := by
  have hdp := D.tree.depth_parent i hi
  have hd : D.tree.lcaDepth (D.tree.parent i) i = D.tree.depth (D.tree.parent i) :=
    D.tree.lcaDepth_eq_left_iff.mpr ⟨1, rfl⟩
  simp only [vertDist, parEnd, chEnd, hd, Nat.sub_self,
    show D.tree.depth i - D.tree.depth (D.tree.parent i) = 1 by omega,
    upWalk_succ_left, upWalk_zero, dist_self, zero_add, add_zero, sigmaPieceDist_self]

theorem eq_of_vertDist_eq_zero {p q : Σ j, D.X j} (h0 : vertDist D p q = 0) : p = q := by
  set d := D.tree.lcaDepth p.1 q.1
  have h1 := upWalk_cost_nonneg D p.2 (Nat.sub_le (D.tree.depth p.1) d)
  have h2 := upWalk_cost_nonneg D q.2 (Nat.sub_le (D.tree.depth q.1) d)
  have h3 := sigmaPieceDist_nonneg D (upWalk D p.1 p.2 (D.tree.depth p.1 - d)).2
    (upWalk D q.1 q.2 (D.tree.depth q.1 - d)).2
  have hc1 : (upWalk D p.1 p.2 (D.tree.depth p.1 - d)).1 = 0 := by rw [vertDist_def] at h0; linarith
  have hc2 : (upWalk D q.1 q.2 (D.tree.depth q.1 - d)).1 = 0 := by rw [vertDist_def] at h0; linarith
  have hsd : sigmaPieceDist D (upWalk D p.1 p.2 (D.tree.depth p.1 - d)).2
      (upWalk D q.1 q.2 (D.tree.depth q.1 - d)).2 = 0 := by rw [vertDist_def] at h0; linarith
  have hsub0 : ∀ (r : Σ j, D.X j), d ≤ D.tree.depth r.1 →
      (upWalk D r.1 r.2 (D.tree.depth r.1 - d)).1 = 0 → D.tree.depth r.1 - d = 0 := by
    intro r hr hcr; by_contra hne
    have hpos := Nat.pos_of_ne_zero hne
    have hrne : r.1 ≠ D.tree.root := D.tree.ne_root_of_depth_pos (by omega)
    linarith [dist_add_edgeLen_le_upWalk_cost D r.2 hpos (Nat.sub_le _ _), D.edgeLen_pos r.1 hrne,
      dist_nonneg (x := r.2) (y := D.attachChild r.1)]
  have hp0 := hsub0 p (D.tree.lcaDepth_le_left p.1 q.1) hc1
  have hq0 := hsub0 q (D.tree.lcaDepth_le_right p.1 q.1) hc2
  rw [hp0, hq0, upWalk_zero, upWalk_zero] at hsd
  have hle1 : d ≤ D.tree.depth p.1 := D.tree.lcaDepth_le_left p.1 q.1
  have hle2 : d ≤ D.tree.depth q.1 := D.tree.lcaDepth_le_right p.1 q.1
  have hanc : D.tree.ancAt p.1 d = D.tree.ancAt q.1 d := D.tree.ancAt_lcaDepth p.1 q.1
  rw [show d = D.tree.depth p.1 by omega, D.tree.ancAt_depth,
    show D.tree.depth p.1 = D.tree.depth q.1 by omega, D.tree.ancAt_depth] at hanc
  exact eq_of_sigmaPieceDist_eq_zero D hanc hsd

theorem upWalk_succ_eq_of_fst_eq {p q : Σ j, D.X j} (hpq : p.1 = q.1) (n : ℕ) :
    (upWalk D p.1 p.2 (n + 1)).2 = (upWalk D q.1 q.2 (n + 1)).2 ∧
    (upWalk D p.1 p.2 (n + 1)).1 - (upWalk D q.1 q.2 (n + 1)).1 =
      dist p.2 (D.attachChild p.1) - dist q.2 (D.attachChild q.1) := by
  rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩; dsimp only at hpq; subst hpq
  simp only [upWalk_succ_left, true_and]; ring

private lemma vertDist_triangle_aux {p q r : Σ j, D.X j}
    (hle : D.tree.lcaDepth p.1 q.1 ≤ D.tree.lcaDepth q.1 r.1) :
    vertDist D p r ≤ vertDist D p q + vertDist D q r := by
  set d₁₂ := D.tree.lcaDepth p.1 q.1 with hd₁₂
  set d₂₃ := D.tree.lcaDepth q.1 r.1 with hd₂₃
  set d₁₃ := D.tree.lcaDepth p.1 r.1 with hd₁₃
  have h12_13 : d₁₂ ≤ d₁₃ := by
    have := D.tree.min_lcaDepth_le p.1 q.1 r.1; rwa [min_eq_left hle] at this
  have hmin_le : min d₁₃ d₂₃ ≤ d₁₂ := by
    simpa only [D.tree.lcaDepth_comm r.1 q.1] using D.tree.min_lcaDepth_le p.1 r.1 q.1
  have hsame_d : d₁₂ = d₁₃ → d₁₂ = d₂₃ → vertDist D p r ≤ vertDist D p q + vertDist D q r := by
    intro h13 h23
    have hpq_f : (upWalk D p.1 p.2 (D.tree.depth p.1 - d₁₂)).2.1 =
        (upWalk D q.1 q.2 (D.tree.depth q.1 - d₁₂)).2.1 := by
      simp only [upWalk_vert_fst]; exact D.tree.ancAt_lcaDepth p.1 q.1
    have hqr_f : (upWalk D q.1 q.2 (D.tree.depth q.1 - d₁₂)).2.1 =
        (upWalk D r.1 r.2 (D.tree.depth r.1 - d₁₂)).2.1 := by
      simp only [upWalk_vert_fst]; rw [h23]; exact D.tree.ancAt_lcaDepth q.1 r.1
    simp only [vertDist, ← hd₁₂, ← hd₂₃, ← hd₁₃, ← h13, ← h23]
    linarith [sigmaPieceDist_triangle D hpq_f hqr_f,
      upWalk_cost_nonneg D q.2 (Nat.sub_le (D.tree.depth q.1) d₁₂)]
  rcases (by omega : d₁₂ = d₁₃ ∨ d₁₂ = d₂₃) with h13 | h23
  · rcases eq_or_lt_of_le hle with h_eq | h_lt
    · exact hsame_d h13 h_eq
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d₂₃ - d₁₂ ≠ 0)
      have hq_add := upWalk_add D q.1 q.2 (D.tree.depth q.1 - d₂₃) (d₂₃ - d₁₂)
      have hr_add := upWalk_add D r.1 r.2 (D.tree.depth r.1 - d₂₃) (d₂₃ - d₁₂)
      have hql := D.tree.lcaDepth_le_left q.1 r.1; have hrr := D.tree.lcaDepth_le_right q.1 r.1
      rw [show D.tree.depth q.1 - d₂₃ + (d₂₃ - d₁₂) = D.tree.depth q.1 - d₁₂ by omega] at hq_add
      rw [show D.tree.depth r.1 - d₂₃ + (d₂₃ - d₁₂) = D.tree.depth r.1 - d₁₂ by omega] at hr_add
      set qb := (upWalk D q.1 q.2 (D.tree.depth q.1 - d₂₃)).2
      set rb := (upWalk D r.1 r.2 (D.tree.depth r.1 - d₂₃)).2
      have hqbrb : qb.1 = rb.1 := by
        simp only [qb, rb, upWalk_vert_fst]; exact D.tree.ancAt_lcaDepth q.1 r.1
      have hsame := upWalk_succ_eq_of_fst_eq D hqbrb n
      have hqa_ra : (upWalk D q.1 q.2 (D.tree.depth q.1 - d₁₂)).2 =
          (upWalk D r.1 r.2 (D.tree.depth r.1 - d₁₂)).2 := by
        rw [hq_add, hr_add]; dsimp only; rw [hn]; exact hsame.1
      have htri : dist rb.2 (D.attachChild rb.1) ≤
          sigmaPieceDist D qb rb + dist qb.2 (D.attachChild qb.1) := by
        rcases qb with ⟨b, qx⟩; rcases rb with ⟨b', rx⟩; dsimp only at hqbrb; subst hqbrb
        rw [sigmaPieceDist_same]; linarith [dist_triangle rx qx (D.attachChild b), dist_comm rx qx]
      have hcost : (upWalk D r.1 r.2 (D.tree.depth r.1 - d₁₂)).1 -
          (upWalk D r.1 r.2 (D.tree.depth r.1 - d₂₃)).1 ≤ sigmaPieceDist D qb rb +
          ((upWalk D q.1 q.2 (D.tree.depth q.1 - d₁₂)).1 -
            (upWalk D q.1 q.2 (D.tree.depth q.1 - d₂₃)).1) := by
        rw [hq_add, hr_add]; dsimp only; rw [hn]; linarith [hsame.2]
      have hq_nn := upWalk_cost_nonneg D q.2 (Nat.sub_le (D.tree.depth q.1) d₂₃)
      simp only [vertDist, ← hd₁₂, ← hd₂₃, ← hd₁₃, ← h13]; rw [← hqa_ra]; linarith
  · rcases eq_or_lt_of_le h12_13 with h13 | h13_lt
    · exact hsame_d h13 h23
    · have hp_add := upWalk_add D p.1 p.2 (D.tree.depth p.1 - d₁₃) (d₁₃ - d₁₂)
      have hr_add := upWalk_add D r.1 r.2 (D.tree.depth r.1 - d₁₃) (d₁₃ - d₁₂)
      have hpl := D.tree.lcaDepth_le_left p.1 r.1; have hrr := D.tree.lcaDepth_le_right p.1 r.1
      rw [show D.tree.depth p.1 - d₁₃ + (d₁₃ - d₁₂) = D.tree.depth p.1 - d₁₂ by omega] at hp_add
      rw [show D.tree.depth r.1 - d₁₃ + (d₁₃ - d₁₂) = D.tree.depth r.1 - d₁₂ by omega] at hr_add
      set pb := (upWalk D p.1 p.2 (D.tree.depth p.1 - d₁₃)).2
      set rb := (upWalk D r.1 r.2 (D.tree.depth r.1 - d₁₃)).2
      have hpbrb : pb.1 = rb.1 := by
        simp only [pb, rb, upWalk_vert_fst]; exact D.tree.ancAt_lcaDepth p.1 r.1
      have hdpb : D.tree.depth pb.1 = d₁₃ := by
        simp only [pb, upWalk_vert_fst]; exact D.tree.depth_ancAt hpl
      have hpb_nn : dist pb.2 (D.attachChild pb.1) ≤ (upWalk D pb.1 pb.2 (d₁₃ - d₁₂)).1 := by
        have := dist_add_edgeLen_le_upWalk_cost D pb.2 (n := d₁₃ - d₁₂) (by omega) (by omega)
        linarith [D.edgeLen_pos pb.1 (D.tree.ne_root_of_depth_pos (by omega))]
      have hrb_nn : dist rb.2 (D.attachChild rb.1) ≤ (upWalk D rb.1 rb.2 (d₁₃ - d₁₂)).1 := by
        have hdrb : D.tree.depth rb.1 = d₁₃ := by rw [← hpbrb, hdpb]
        have := dist_add_edgeLen_le_upWalk_cost D rb.2 (n := d₁₃ - d₁₂) (by omega) (by omega)
        linarith [D.edgeLen_pos rb.1 (D.tree.ne_root_of_depth_pos (by omega))]
      have htri : sigmaPieceDist D pb rb ≤
          dist pb.2 (D.attachChild pb.1) + dist rb.2 (D.attachChild rb.1) := by
        rcases pb with ⟨b, px⟩; rcases rb with ⟨b', rx⟩; dsimp only at hpbrb; subst hpbrb
        rw [sigmaPieceDist_same]
        linarith [dist_triangle px (D.attachChild b) rx, dist_comm rx (D.attachChild b)]
      have hq_nn := upWalk_cost_nonneg D q.2 (Nat.sub_le (D.tree.depth q.1) d₁₂)
      have hs1 := sigmaPieceDist_nonneg D (upWalk D p.1 p.2 (D.tree.depth p.1 - d₁₂)).2
        (upWalk D q.1 q.2 (D.tree.depth q.1 - d₁₂)).2
      have hs2 := sigmaPieceDist_nonneg D (upWalk D q.1 q.2 (D.tree.depth q.1 - d₁₂)).2
        (upWalk D r.1 r.2 (D.tree.depth r.1 - d₁₂)).2
      have hpc : (upWalk D p.1 p.2 (D.tree.depth p.1 - d₁₂)).1 =
          (upWalk D p.1 p.2 (D.tree.depth p.1 - d₁₃)).1 + (upWalk D pb.1 pb.2 (d₁₃ - d₁₂)).1 := by
        rw [hp_add]
      have hrc : (upWalk D r.1 r.2 (D.tree.depth r.1 - d₁₂)).1 =
          (upWalk D r.1 r.2 (D.tree.depth r.1 - d₁₃)).1 + (upWalk D rb.1 rb.2 (d₁₃ - d₁₂)).1 := by
        rw [hr_add]
      simp only [vertDist, ← hd₁₂, ← hd₂₃, ← hd₁₃, ← h23]; linarith

theorem vertDist_triangle (p q r : Σ j, D.X j) :
    vertDist D p r ≤ vertDist D p q + vertDist D q r := by
  rcases le_total (D.tree.lcaDepth p.1 q.1) (D.tree.lcaDepth q.1 r.1) with h | h
  · exact vertDist_triangle_aux D h
  · rw [vertDist_comm D p r, vertDist_comm D p q, vertDist_comm D q r, add_comm]
    exact vertDist_triangle_aux D (by simpa only [D.tree.lcaDepth_comm] using h)

theorem vertDist_split_edge {i : I} (hi : i ≠ D.tree.root) {p q : Σ j, D.X j}
    (hp : D.tree.IsAnc i p.1) (hq : ¬ D.tree.IsAnc i q.1) :
    vertDist D p q = vertDist D p (chEnd D i) + D.edgeLen i + vertDist D (parEnd D i) q := by
  have hpi : D.tree.lcaDepth p.1 i = D.tree.depth i := by
    rw [D.tree.lcaDepth_comm]; exact D.tree.lcaDepth_eq_left_iff.mpr hp
  set d := D.tree.lcaDepth p.1 q.1 with hd
  have hdi : d < D.tree.depth i := by
    by_contra hge; push Not at hge
    have h1 := D.tree.le_lcaDepth_iff.mp hge
    exact hq (D.tree.isAnc_iff_ancAt.mpr
      ⟨h1.2.1, h1.2.2.symm.trans (D.tree.isAnc_iff_ancAt.mp hp).2⟩)
  have hpar_lca : D.tree.lcaDepth (D.tree.parent i) q.1 = d := by
    have h1 : D.tree.lcaDepth i q.1 = d := le_antisymm
      (let hle := D.tree.lcaDepth_le_left i q.1
       D.tree.le_lcaDepth_iff.mpr ⟨hle.trans hp.depth_le, D.tree.lcaDepth_le_right i q.1,
         by rw [← D.tree.anc_ancAt hle hp.depth_le, (D.tree.isAnc_iff_ancAt.mp hp).2]
            exact D.tree.ancAt_lcaDepth i q.1⟩)
      (D.tree.le_lcaDepth_iff.mpr ⟨hdi.le, D.tree.lcaDepth_le_right p.1 q.1,
         by rw [← (D.tree.isAnc_iff_ancAt.mp hp).2, RootedTreeIndex.ancAt_def,
              D.tree.depth_ancAt hp.depth_le, D.tree.anc_ancAt hdi.le hp.depth_le]
            exact D.tree.ancAt_lcaDepth p.1 q.1⟩)
    rw [D.tree.lcaDepth_parent_eq_of_not_isAnc hi hq, h1]
  have hdp := D.tree.depth_parent i hi
  set k₁ := D.tree.depth p.1 - D.tree.depth i
  set k₂ := D.tree.depth (D.tree.parent i) - d
  have hadd := upWalk_add D p.1 p.2 k₁ (k₂ + 1)
  rw [show k₁ + (k₂ + 1) = D.tree.depth p.1 - d by have := hp.depth_le; omega] at hadd
  set u := (upWalk D p.1 p.2 k₁).2
  have hu_fst : u.1 = i := by
    simp only [u, upWalk_vert_fst]; exact (D.tree.isAnc_iff_ancAt.mp hp).2
  have hstep : upWalk D u.1 u.2 (k₂ + 1) =
      (dist u.2 (D.attachChild u.1) + D.edgeLen i +
        (upWalk D (D.tree.parent i) (D.attachParent i) k₂).1,
      (upWalk D (D.tree.parent i) (D.attachParent i) k₂).2) := by
    rw [upWalk_succ_left]; rcases u with ⟨u1, u2⟩; dsimp only at hu_fst; subst hu_fst; rfl
  have hsd_ch : sigmaPieceDist D u (chEnd D i) = dist u.2 (D.attachChild u.1) := by
    rcases u with ⟨u1, u2⟩; dsimp only at hu_fst; subst hu_fst; exact sigmaPieceDist_same D _ _ _
  simp only [vertDist, ← hd, chEnd, parEnd, hpi, hpar_lca, Nat.sub_self, upWalk_zero, add_zero]
  rw [hadd]; dsimp only; rw [hstep, ← hsd_ch]; dsimp only [k₁, k₂, u, chEnd]; ring

/-! ### Portal Distance and `MetricSpace` Structure on `TreeGluedSpace D` -/

/-- Portal pair `(offset, vertex)` for a point of `TreeGluedSpace D`: piece points have a single
zero-offset portal, while an open-edge point `edgePt i hi t ht` has `false ↦ (t, parEnd i)` and
`true ↦ (D.edgeLen i - t, chEnd i)`. -/
def portal (x : TreeGluedSpace D) (b : Bool) : ℝ × (Σ j, D.X j) :=
  match x, b with
  | piecePt i p, _ => (0, ⟨i, p⟩)
  | edgePt i _ t _, false => (t, parEnd D i)
  | edgePt i _ t _, true => (D.edgeLen i - t, chEnd D i)

/-- Lower tree index of a point (`i` for both `piecePt i _` and `edgePt i _ _ _`). -/
def lowerIdx : TreeGluedSpace D → I
  | piecePt i _ => i
  | edgePt i _ _ _ => i

/-- Distance between `x` and `y` routed through their portals `a, b : Bool`. -/
noncomputable def portalPairDist (x : TreeGluedSpace D) (a : Bool)
    (y : TreeGluedSpace D) (b : Bool) : ℝ :=
  (portal D x a).1 + vertDist D (portal D x a).2 (portal D y b).2 + (portal D y b).1

/-- Minimum portal-routed distance between `x` and `y`. -/
noncomputable def portalDist (x y : TreeGluedSpace D) : ℝ :=
  min (min (portalPairDist D x false y false) (portalPairDist D x false y true))
      (min (portalPairDist D x true y false) (portalPairDist D x true y true))

/-- Explicit closed-form distance on `Metric.TreeGluedSpace D`. -/
noncomputable def gluedDist (x y : TreeGluedSpace D) : ℝ :=
  match x, y with
  | edgePt i _ t _, edgePt j _ s _ =>
    @ite _ (i = j) (Classical.propDecidable _) |t - s| (portalDist D x y)
  | _, _ => portalDist D x y

private lemma portal_offset_nonneg (x : TreeGluedSpace D) (b : Bool) : 0 ≤ (portal D x b).1 := by
  cases x with
  | piecePt _ _ => exact le_rfl
  | edgePt _ _ _ ht => cases b <;> dsimp only [portal] <;> linarith [ht.1, ht.2]

private lemma portal_vertDist_le (y : TreeGluedSpace D) (b₁ b₂ : Bool) :
    vertDist D (portal D y b₁).2 (portal D y b₂).2 ≤ (portal D y b₁).1 + (portal D y b₂).1 := by
  cases y with
  | piecePt i p => cases b₁ <;> cases b₂ <;> simp [portal, vertDist_self]
  | edgePt i hi t ht =>
    cases b₁ <;> cases b₂ <;> simp only [portal]
    · rw [vertDist_self]; linarith [ht.1]
    · rw [vertDist_parEnd_chEnd D hi]; linarith
    · rw [vertDist_comm, vertDist_parEnd_chEnd D hi]; linarith
    · rw [vertDist_self]; linarith [ht.2]

private lemma portalPairDist_comm (x : TreeGluedSpace D) (a : Bool)
    (y : TreeGluedSpace D) (b : Bool) :
    portalPairDist D x a y b = portalPairDist D y b x a := by
  simp only [portalPairDist, vertDist_comm]; ring

private lemma portalDist_le (x y : TreeGluedSpace D) (a b : Bool) :
    portalDist D x y ≤ portalPairDist D x a y b := by
  cases a <;> cases b <;> simp only [portalDist]
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

private lemma exists_portalPairDist_eq (x y : TreeGluedSpace D) :
    ∃ a b : Bool, portalDist D x y = portalPairDist D x a y b := by
  simp only [portalDist]
  rcases min_choice (min (portalPairDist D x false y false) (portalPairDist D x false y true))
      (min (portalPairDist D x true y false) (portalPairDist D x true y true)) with h | h <;>
    rw [h]
  · rcases min_choice (portalPairDist D x false y false) (portalPairDist D x false y true) with
      h1 | h1 <;> rw [h1]
    · exact ⟨false, false, rfl⟩
    · exact ⟨false, true, rfl⟩
  · rcases min_choice (portalPairDist D x true y false) (portalPairDist D x true y true) with
      h1 | h1 <;> rw [h1]
    · exact ⟨true, false, rfl⟩
    · exact ⟨true, true, rfl⟩

private lemma portalDist_comm (x y : TreeGluedSpace D) :
    portalDist D x y = portalDist D y x := by
  refine le_antisymm ?_ ?_
  · obtain ⟨a, b, h⟩ := exists_portalPairDist_eq D y x
    rw [h, portalPairDist_comm]; exact portalDist_le D x y b a
  · obtain ⟨a, b, h⟩ := exists_portalPairDist_eq D x y
    rw [h, portalPairDist_comm]; exact portalDist_le D y x b a

private lemma portalDist_triangle (x y z : TreeGluedSpace D) :
    portalDist D x z ≤ portalDist D x y + portalDist D y z := by
  obtain ⟨a, b₁, hxy⟩ := exists_portalPairDist_eq D x y
  obtain ⟨b₂, c, hyz⟩ := exists_portalPairDist_eq D y z
  rw [hxy, hyz]
  calc portalDist D x z ≤ portalPairDist D x a z c := portalDist_le D x z a c
    _ ≤ portalPairDist D x a y b₁ + portalPairDist D y b₂ z c := by
      simp only [portalPairDist]
      have h1 := vertDist_triangle D (portal D x a).2 (portal D y b₁).2 (portal D z c).2
      have h2 := vertDist_triangle D (portal D y b₁).2 (portal D y b₂).2 (portal D z c).2
      have h3 := portal_vertDist_le D y b₁ b₂
      linarith

private lemma abs_sub_le_portalDist {i : I} (hi : i ≠ D.tree.root) {t s : ℝ}
    (ht : 0 < t ∧ t < D.edgeLen i) (hs : 0 < s ∧ s < D.edgeLen i) :
    |t - s| ≤ portalDist D (edgePt i hi t ht) (edgePt i hi s hs) := by
  obtain ⟨a, b, h⟩ := exists_portalPairDist_eq D (edgePt i hi t ht) (edgePt i hi s hs)
  rw [h]; cases a <;> cases b <;> simp only [portalPairDist, portal]
  · rw [vertDist_self]; exact abs_le.mpr ⟨by linarith [ht.1, hs.1], by linarith [ht.1, hs.1]⟩
  · rw [vertDist_parEnd_chEnd D hi]
    exact abs_le.mpr ⟨by linarith [ht.1, ht.2, hs.1, hs.2], by linarith [ht.1, ht.2, hs.1, hs.2]⟩
  · rw [vertDist_comm, vertDist_parEnd_chEnd D hi]
    exact abs_le.mpr ⟨by linarith [ht.1, ht.2, hs.1, hs.2], by linarith [ht.1, ht.2, hs.1, hs.2]⟩
  · rw [vertDist_self]; exact abs_le.mpr ⟨by linarith [ht.2, hs.2], by linarith [ht.2, hs.2]⟩

private lemma gluedDist_le_portalDist (x y : TreeGluedSpace D) :
    gluedDist D x y ≤ portalDist D x y := by
  cases x with
  | piecePt _ _ => exact le_rfl
  | edgePt i hi t ht =>
    cases y with
    | piecePt _ _ => exact le_rfl
    | edgePt j hj s hs =>
      dsimp only [gluedDist]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; exact abs_sub_le_portalDist D hi ht hs
      · simp only [hij, ↓reduceIte]; exact le_rfl

private lemma portalDist_same_edge_le {i : I} (hi : i ≠ D.tree.root) {t s : ℝ}
    (ht : 0 < t ∧ t < D.edgeLen i) (hs : 0 < s ∧ s < D.edgeLen i) (z : TreeGluedSpace D) :
    portalDist D (edgePt i hi t ht) z ≤ |t - s| + portalDist D (edgePt i hi s hs) z := by
  obtain ⟨a, c, h⟩ := exists_portalPairDist_eq D (edgePt i hi s hs) z
  rw [h]
  refine (portalDist_le D (edgePt i hi t ht) z a c).trans ?_
  cases a <;> simp only [portalPairDist, portal]
  · linarith [le_abs_self (t - s)]
  · linarith [neg_le_abs (t - s)]

private lemma gluedDist_triangle (x y z : TreeGluedSpace D) :
    gluedDist D x z ≤ gluedDist D x y + gluedDist D y z := by
  cases x with
  | piecePt i p =>
    cases y with
    | piecePt j q =>
      exact (gluedDist_le_portalDist D _ _).trans (portalDist_triangle D _ _ _)
    | edgePt j hj s hs =>
      cases z with
      | piecePt k r =>
        exact (gluedDist_le_portalDist D _ _).trans (portalDist_triangle D _ _ _)
      | edgePt k hk u hu =>
        dsimp only [gluedDist]
        by_cases hjk : j = k
        · subst hjk; simp only [↓reduceIte]
          rw [portalDist_comm D (piecePt i p), portalDist_comm D (piecePt i p), abs_sub_comm,
            add_comm]
          exact portalDist_same_edge_le D hj hu hs _
        · simp only [hjk, ↓reduceIte]; exact portalDist_triangle D _ _ _
  | edgePt i hi t ht =>
    cases y with
    | piecePt j q =>
      exact (gluedDist_le_portalDist D _ _).trans (portalDist_triangle D _ _ _)
    | edgePt j hj s hs =>
      cases z with
      | piecePt k r =>
        dsimp only [gluedDist]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]; exact portalDist_same_edge_le D hi ht hs _
        · simp only [hij, ↓reduceIte]; exact portalDist_triangle D _ _ _
      | edgePt k hk u hu =>
        by_cases hij : i = j <;> by_cases hjk : j = k
        · subst hij; subst hjk; simp only [gluedDist, ↓reduceIte]; exact abs_sub_le t s u
        · subst hij
          simp only [gluedDist, hjk, ↓reduceIte]; exact portalDist_same_edge_le D hi ht hs _
        · subst hjk
          simp only [gluedDist, hij, ↓reduceIte]
          rw [portalDist_comm D (edgePt i hi t ht), portalDist_comm D (edgePt i hi t ht),
            abs_sub_comm, add_comm]
          exact portalDist_same_edge_le D hj hu hs _
        · have hle := gluedDist_le_portalDist D (edgePt i hi t ht) (edgePt k hk u hu)
          have hxy : gluedDist D (edgePt i hi t ht) (edgePt j hj s hs) =
              portalDist D (edgePt i hi t ht) (edgePt j hj s hs) := by
            simp [gluedDist, hij]
          have hyz : gluedDist D (edgePt j hj s hs) (edgePt k hk u hu) =
              portalDist D (edgePt j hj s hs) (edgePt k hk u hu) := by
            simp [gluedDist, hjk]
          rw [hxy, hyz]; exact hle.trans (portalDist_triangle D _ _ _)

end TreeGluedSpace

/-- Explicit quotient-free metric space structure on `Metric.TreeGluedSpace D`. -/
noncomputable instance instMetricSpaceTreeGluedSpace {I : Type u} (D : TreeGluing I) :
    MetricSpace (TreeGluedSpace D) where
  dist := TreeGluedSpace.gluedDist D
  dist_self x := by
    cases x with
    | piecePt i p => simp [TreeGluedSpace.gluedDist, TreeGluedSpace.portalDist,
        TreeGluedSpace.portalPairDist, TreeGluedSpace.portal, TreeGluedSpace.vertDist_self]
    | edgePt i hi t ht => simp [TreeGluedSpace.gluedDist]
  dist_comm x y := by
    cases x with
    | piecePt i p => cases y <;> exact TreeGluedSpace.portalDist_comm D _ _
    | edgePt i hi t ht =>
      cases y with
      | piecePt j q => exact TreeGluedSpace.portalDist_comm D _ _
      | edgePt j hj s hs =>
        dsimp only [TreeGluedSpace.gluedDist]
        by_cases hij : i = j
        · subst hij; simp [abs_sub_comm]
        · simp only [hij, Ne.symm hij, ↓reduceIte]; exact TreeGluedSpace.portalDist_comm D _ _
  dist_triangle x y z := by exact TreeGluedSpace.gluedDist_triangle D x y z
  eq_of_dist_eq_zero {x y} h := by
    cases x with
    | piecePt i p =>
      cases y with
      | piecePt j q =>
        have h' : TreeGluedSpace.vertDist D ⟨i, p⟩ ⟨j, q⟩ = 0 := by
          simpa [TreeGluedSpace.gluedDist, TreeGluedSpace.portalDist,
            TreeGluedSpace.portalPairDist, TreeGluedSpace.portal] using h
        cases TreeGluedSpace.eq_of_vertDist_eq_zero D h'; rfl
      | edgePt j hj s hs =>
        obtain ⟨a, b, hab⟩ := TreeGluedSpace.exists_portalPairDist_eq D
          (TreeGluedSpace.piecePt i p) (TreeGluedSpace.edgePt j hj s hs)
        have h0 : TreeGluedSpace.portalPairDist D (TreeGluedSpace.piecePt i p) a
            (TreeGluedSpace.edgePt j hj s hs) b = 0 := hab.symm.trans h
        cases b <;> simp only [TreeGluedSpace.portalPairDist, TreeGluedSpace.portal] at h0
        · linarith [TreeGluedSpace.vertDist_nonneg D ⟨i, p⟩ (TreeGluedSpace.parEnd D j), hs.1]
        · linarith [TreeGluedSpace.vertDist_nonneg D ⟨i, p⟩ (TreeGluedSpace.chEnd D j), hs.2]
    | edgePt i hi t ht =>
      cases y with
      | piecePt j q =>
        obtain ⟨a, b, hab⟩ := TreeGluedSpace.exists_portalPairDist_eq D
          (TreeGluedSpace.edgePt i hi t ht) (TreeGluedSpace.piecePt j q)
        have h0 : TreeGluedSpace.portalPairDist D (TreeGluedSpace.edgePt i hi t ht) a
            (TreeGluedSpace.piecePt j q) b = 0 := hab.symm.trans h
        cases a <;> simp only [TreeGluedSpace.portalPairDist, TreeGluedSpace.portal] at h0
        · linarith [TreeGluedSpace.vertDist_nonneg D (TreeGluedSpace.parEnd D i) ⟨j, q⟩, ht.1]
        · linarith [TreeGluedSpace.vertDist_nonneg D (TreeGluedSpace.chEnd D i) ⟨j, q⟩, ht.2]
      | edgePt j hj s hs =>
        dsimp only [TreeGluedSpace.gluedDist] at h
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte] at h
          have hts : t = s := sub_eq_zero.mp (abs_eq_zero.mp h); subst hts; rfl
        · simp only [hij, ↓reduceIte] at h
          obtain ⟨a, b, hab⟩ := TreeGluedSpace.exists_portalPairDist_eq D
            (TreeGluedSpace.edgePt i hi t ht) (TreeGluedSpace.edgePt j hj s hs)
          have h0 : TreeGluedSpace.portalPairDist D (TreeGluedSpace.edgePt i hi t ht) a
              (TreeGluedSpace.edgePt j hj s hs) b = 0 := hab.symm.trans h
          have hvn := TreeGluedSpace.vertDist_nonneg D
            (TreeGluedSpace.portal D (TreeGluedSpace.edgePt i hi t ht) a).2
            (TreeGluedSpace.portal D (TreeGluedSpace.edgePt j hj s hs) b).2
          have hnb := TreeGluedSpace.portal_offset_nonneg D (TreeGluedSpace.edgePt j hj s hs) b
          cases a <;>
            simp only [TreeGluedSpace.portalPairDist, TreeGluedSpace.portal] at h0 hvn hnb <;>
            linarith [ht.1, ht.2]

namespace TreeGluedSpace

variable {I : Type u} (D : TreeGluing I)

@[simp] theorem dist_piecePt_piecePt (i j : I) (x : D.X i) (y : D.X j) :
    dist (piecePt (D := D) i x) (piecePt j y) = vertDist D ⟨i, x⟩ ⟨j, y⟩ := by
  change gluedDist D _ _ = _; simp [gluedDist, portalDist, portalPairDist, portal]

@[simp] theorem dist_edgePt_same {i : I} (hi : i ≠ D.tree.root) {t s : ℝ}
    (ht : 0 < t ∧ t < D.edgeLen i) (hs : 0 < s ∧ s < D.edgeLen i) :
    dist (edgePt (D := D) i hi t ht) (edgePt i hi s hs) = |t - s| := by
  change gluedDist D _ _ = _; simp [gluedDist]

/-- Canonical portal selector for `x` when measuring distance toward `y` (depends only on
`D.tree` and the indices of `x` and `y`). -/
noncomputable def selectPortal (x y : TreeGluedSpace D) : Bool :=
  match x with
  | piecePt _ _ => false
  | edgePt i _ _ _ => @decide (D.tree.IsAnc i (lowerIdx D y)) (Classical.propDecidable _)

@[simp, grind =] theorem portal_piecePt (i : I) (p : D.X i) (b : Bool) :
    portal D (piecePt i p) b = (0, ⟨i, p⟩) := rfl

@[simp, grind =] theorem portal_edgePt_false {i : I} (hi : i ≠ D.tree.root) {t : ℝ}
    (ht : 0 < t ∧ t < D.edgeLen i) : portal D (edgePt i hi t ht) false = (t, parEnd D i) := rfl

@[simp, grind =] theorem portal_edgePt_true {i : I} (hi : i ≠ D.tree.root) {t : ℝ}
    (ht : 0 < t ∧ t < D.edgeLen i) :
    portal D (edgePt i hi t ht) true = (D.edgeLen i - t, chEnd D i) := rfl

@[simp, grind =] theorem lowerIdx_piecePt (i : I) (p : D.X i) :
    lowerIdx D (piecePt i p) = i := rfl

@[simp, grind =] theorem lowerIdx_edgePt {i : I} (hi : i ≠ D.tree.root) {t : ℝ}
    (ht : 0 < t ∧ t < D.edgeLen i) : lowerIdx D (edgePt i hi t ht) = i := rfl

theorem portalPairDist_def (x : TreeGluedSpace D) (a : Bool) (y : TreeGluedSpace D) (b : Bool) :
    portalPairDist D x a y b =
      (portal D x a).1 + vertDist D (portal D x a).2 (portal D y b).2 + (portal D y b).1 := rfl

@[simp, grind =] theorem selectPortal_piecePt (i : I) (p : D.X i) (y : TreeGluedSpace D) :
    selectPortal D (piecePt i p) y = false := rfl

theorem selectPortal_edgePt {i : I} (hi : i ≠ D.tree.root) {t : ℝ}
    (ht : 0 < t ∧ t < D.edgeLen i) (y : TreeGluedSpace D) :
    selectPortal D (edgePt i hi t ht) y =
      @decide (D.tree.IsAnc i (lowerIdx D y)) (Classical.propDecidable _) := rfl

theorem not_isAnc_parent {k : I} (hk : k ≠ D.tree.root) :
    ¬ D.tree.IsAnc k (D.tree.parent k) := fun h ↦ by
  have := h.depth_le; have := D.tree.depth_parent k hk; omega

theorem vertDist_parEnd_of_isAnc {k : I} (hk : k ≠ D.tree.root) {v : Σ j, D.X j}
    (hv : D.tree.IsAnc k v.1) :
    vertDist D (parEnd D k) v = D.edgeLen k + vertDist D (chEnd D k) v := by
  have hsp := vertDist_split_edge D hk (p := v) (q := parEnd D k) hv (not_isAnc_parent D hk)
  rw [vertDist_comm D (parEnd D k) v, hsp, vertDist_self, add_zero, vertDist_comm]; ring

theorem vertDist_chEnd_of_not_isAnc {k : I} (hk : k ≠ D.tree.root) {v : Σ j, D.X j}
    (hv : ¬ D.tree.IsAnc k v.1) :
    vertDist D (chEnd D k) v = D.edgeLen k + vertDist D (parEnd D k) v := by
  have hsp := vertDist_split_edge D hk (p := chEnd D k) (q := v) (D.tree.isAnc_refl k) hv
  rw [hsp, vertDist_self, zero_add]

/-- Canonical portal distance evaluation when `x` and `y` do not lie on the same open edge. -/
theorem dist_eq_selectPortal {x y : TreeGluedSpace D}
    (hne : ∀ i hi t ht s hs, x = edgePt i hi t ht → y = edgePt i hi s hs → False) :
    dist x y = portalPairDist D x (selectPortal D x y) y (selectPortal D y x) := by
  have hg : dist x y = portalDist D x y := by
    cases x with
    | piecePt _ _ => rfl
    | edgePt i hi t ht =>
      cases y with
      | piecePt _ _ => rfl
      | edgePt j hj s hs =>
        change gluedDist D _ _ = _
        have hij : i ≠ j := fun h ↦ by subst h; exact hne i hi t ht s hs rfl rfl
        simp [gluedDist, hij]
  rw [hg]; refine le_antisymm (portalDist_le D x y _ _) ?_
  obtain ⟨a, b, hab⟩ := exists_portalPairDist_eq D x y; rw [hab]
  cases x with
  | piecePt i p =>
    cases y with
    | piecePt j q => simp [portalPairDist, portal]
    | edgePt j hj s hs =>
      simp only [selectPortal, lowerIdx]
      by_cases hji : D.tree.IsAnc j i
      · simp only [hji, decide_true]
        cases b
        · simp only [portalPairDist, portal]
          rw [vertDist_comm D ⟨i, p⟩ (parEnd D j), vertDist_parEnd_of_isAnc D hj hji,
            vertDist_comm D (chEnd D j) ⟨i, p⟩]; linarith [hs.1]
        · simp [portalPairDist, portal]
      · simp only [hji, decide_false]
        cases b
        · simp [portalPairDist, portal]
        · simp only [portalPairDist, portal]
          rw [vertDist_comm D ⟨i, p⟩ (chEnd D j), vertDist_chEnd_of_not_isAnc D hj hji,
            vertDist_comm D (parEnd D j) ⟨i, p⟩]; linarith [hs.2]
  | edgePt i hi t ht =>
    cases y with
    | piecePt j q =>
      simp only [selectPortal, lowerIdx]
      by_cases hij : D.tree.IsAnc i j
      · simp only [hij, decide_true]
        cases a
        · simp only [portalPairDist, portal]
          rw [vertDist_parEnd_of_isAnc D hi hij]; linarith [ht.1]
        · simp [portalPairDist, portal]
      · simp only [hij, decide_false]
        cases a
        · simp [portalPairDist, portal]
        · simp only [portalPairDist, portal]
          rw [vertDist_chEnd_of_not_isAnc D hi hij]; linarith [ht.2]
    | edgePt j hj s hs =>
      have hij_ne : i ≠ j := fun h ↦ by subst h; exact hne i hi t ht s hs rfl rfl
      simp only [selectPortal, lowerIdx]
      by_cases hij : D.tree.IsAnc i j
      · have hnji : ¬ D.tree.IsAnc j i := fun h ↦ hij_ne (D.tree.isAnc_antisymm hij h)
        have hipj : D.tree.IsAnc i (D.tree.parent j) := D.tree.isAnc_parent_of_ne hij hij_ne
        simp only [hij, hnji, decide_true, decide_false]
        cases a <;> cases b <;> simp only [portalPairDist, portal]
        · rw [vertDist_parEnd_of_isAnc D hi hipj]; linarith [ht.1]
        · rw [vertDist_parEnd_of_isAnc D hi hij, vertDist_comm D (chEnd D i) (chEnd D j),
            vertDist_chEnd_of_not_isAnc D hj hnji, vertDist_comm D (parEnd D j) (chEnd D i)]
          linarith [ht.1, hs.2]
        · exact le_rfl
        · rw [vertDist_comm D (chEnd D i) (chEnd D j), vertDist_chEnd_of_not_isAnc D hj hnji,
            vertDist_comm D (parEnd D j) (chEnd D i)]
          linarith [hs.2]
      · by_cases hji : D.tree.IsAnc j i
        · have hjpi : D.tree.IsAnc j (D.tree.parent i) :=
            D.tree.isAnc_parent_of_ne hji hij_ne.symm
          simp only [hij, hji, decide_false, decide_true]
          have hnp : ¬ D.tree.IsAnc i (D.tree.parent j) :=
            fun h ↦ hij (D.tree.isAnc_trans h ⟨1, rfl⟩)
          cases a <;> cases b <;> simp only [portalPairDist, portal]
          · rw [vertDist_comm D (parEnd D i) (parEnd D j), vertDist_parEnd_of_isAnc D hj hjpi,
              vertDist_comm D (chEnd D j) (parEnd D i)]; linarith [hs.1]
          · exact le_rfl
          · rw [vertDist_chEnd_of_not_isAnc D hi hnp, vertDist_comm D (parEnd D i) (parEnd D j),
              vertDist_parEnd_of_isAnc D hj hjpi, vertDist_comm D (chEnd D j) (parEnd D i)]
            linarith [ht.2, hs.1]
          · rw [vertDist_chEnd_of_not_isAnc D hi hij]; linarith [ht.2]
        · simp only [hij, hji, decide_false]
          have hnp_i : ¬ D.tree.IsAnc i (D.tree.parent j) :=
            fun h ↦ hij (D.tree.isAnc_trans h ⟨1, rfl⟩)
          have hnp_j : ¬ D.tree.IsAnc j (D.tree.parent i) :=
            fun h ↦ hji (D.tree.isAnc_trans h ⟨1, rfl⟩)
          cases a <;> cases b <;> simp only [portalPairDist, portal]
          · exact le_rfl
          · rw [vertDist_comm D (parEnd D i) (chEnd D j), vertDist_chEnd_of_not_isAnc D hj hnp_j,
              vertDist_comm D (parEnd D j) (parEnd D i)]; linarith [hs.2]
          · rw [vertDist_chEnd_of_not_isAnc D hi hnp_i]; linarith [ht.2]
          · rw [vertDist_chEnd_of_not_isAnc D hi hij, vertDist_comm D (parEnd D i) (chEnd D j),
              vertDist_chEnd_of_not_isAnc D hj hnp_j, vertDist_comm D (parEnd D j) (parEnd D i)]
            linarith [ht.2, hs.2]

/-- Each piece inclusion `pieceIncl D i : D.X i → TreeGluedSpace D` is an isometry. -/
theorem isometry_pieceIncl (i : I) : Isometry (pieceIncl D i) :=
  Isometry.of_dist_eq fun x y ↦ by simp [pieceIncl_def]

/-- Distinct piece images are disjoint in `Metric.TreeGluedSpace D`. -/
theorem disjoint_range_pieceIncl {i j : I} (hij : i ≠ j) :
    Disjoint (range (pieceIncl D i)) (range (pieceIncl D j)) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x, rfl⟩ ⟨y, h⟩; cases h; exact hij rfl

/-- Each piece image `Set.range (pieceIncl D i)` is closed in `Metric.TreeGluedSpace D`. -/
theorem isClosed_range_pieceIncl (i : I) : IsClosed (range (pieceIncl D i)) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro y hy
  cases y with
  | piecePt j q =>
    have hji : j ≠ i := fun h ↦ by subst h; exact hy ⟨q, rfl⟩
    by_cases hij : D.tree.IsAnc i j
    · have hjne : j ≠ D.tree.root := fun h ↦ hji (by
        have := hij.depth_le; rw [h, D.tree.depth_root] at this
        exact h.trans (D.tree.eq_root_of_depth_zero i (by omega)).symm)
      refine ⟨D.edgeLen j, D.edgeLen_pos j hjne, fun z hz ↦ ?_⟩
      rintro ⟨x, rfl⟩
      rw [Metric.mem_ball, pieceIncl_def, dist_piecePt_piecePt, vertDist_comm] at hz
      have hnj : ¬ D.tree.IsAnc j i := fun h ↦ hji (D.tree.isAnc_antisymm h hij)
      have hsp := vertDist_split_edge D hjne (p := ⟨j, q⟩) (q := ⟨i, x⟩) (D.tree.isAnc_refl j) hnj
      linarith [vertDist_nonneg D ⟨j, q⟩ (chEnd D j), vertDist_nonneg D (parEnd D j) ⟨i, x⟩]
    · have hine : i ≠ D.tree.root := fun h ↦ hij (h ▸ D.tree.isAnc_root j)
      refine ⟨D.edgeLen i, D.edgeLen_pos i hine, fun z hz ↦ ?_⟩
      rintro ⟨x, rfl⟩
      rw [Metric.mem_ball, pieceIncl_def, dist_piecePt_piecePt] at hz
      have hsp := vertDist_split_edge D hine (p := ⟨i, x⟩) (q := ⟨j, q⟩) (D.tree.isAnc_refl i) hij
      linarith [vertDist_nonneg D ⟨i, x⟩ (chEnd D i), vertDist_nonneg D (parEnd D i) ⟨j, q⟩]
  | edgePt j hj t ht =>
    refine ⟨min t (D.edgeLen j - t), lt_min ht.1 (sub_pos.mpr ht.2), fun z hz ↦ ?_⟩
    rintro ⟨x, rfl⟩
    rw [Metric.mem_ball, pieceIncl_def, dist_comm] at hz
    obtain ⟨a, b, hab⟩ := exists_portalPairDist_eq D (edgePt j hj t ht) (piecePt i x)
    have hge : min t (D.edgeLen j - t) ≤ dist (edgePt j hj t ht) (piecePt i x) := by
      change _ ≤ portalDist D _ _; rw [hab]
      cases a <;> simp only [portalPairDist, portal]
      · linarith [vertDist_nonneg D (parEnd D j) ⟨i, x⟩, min_le_left t (D.edgeLen j - t)]
      · linarith [vertDist_nonneg D (chEnd D j) ⟨i, x⟩, min_le_right t (D.edgeLen j - t)]
    linarith

/-- Unit-speed curve along the gluing edge above `i ≠ D.tree.root`, parametrized on
`[0, D.edgeLen i]` from `pieceIncl (parent i) (attachParent i)` to `pieceIncl i (attachChild i)`. -/
noncomputable def edgeArc (i : I) (hi : i ≠ D.tree.root) (t : ℝ) : TreeGluedSpace D :=
  if ht0 : t ≤ 0 then piecePt (D.tree.parent i) (D.attachParent i)
  else if ht1 : t < D.edgeLen i then edgePt i hi t ⟨lt_of_not_ge ht0, ht1⟩
  else piecePt i (D.attachChild i)

theorem dist_edgeArc {i : I} (hi : i ≠ D.tree.root) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (D.edgeLen i)) (ht : t ∈ Icc (0 : ℝ) (D.edgeLen i)) :
    dist (edgeArc D i hi s) (edgeArc D i hi t) = |s - t| := by
  have hlen := D.edgeLen_pos i hi
  have hpar_edge : ∀ u (hu : 0 < u ∧ u < D.edgeLen i),
      dist (piecePt (D := D) (D.tree.parent i) (D.attachParent i)) (edgePt i hi u hu) = u := by
    intro u hu
    rw [dist_eq_selectPortal D (by rintro _ _ _ _ _ _ ⟨⟩)]
    have hnp := not_isAnc_parent D hi
    simp only [selectPortal, lowerIdx, hnp, decide_false, portalPairDist, portal, parEnd,
      vertDist_self, zero_add]
  have hch_edge : ∀ u (hu : 0 < u ∧ u < D.edgeLen i),
      dist (edgePt (D := D) i hi u hu) (piecePt i (D.attachChild i)) = D.edgeLen i - u := by
    intro u hu
    rw [dist_eq_selectPortal D (by rintro _ _ _ _ _ _ _ ⟨⟩)]
    have hrefl := D.tree.isAnc_refl i
    simp only [selectPortal, lowerIdx, hrefl, decide_true, portalPairDist, portal, chEnd,
      vertDist_self, add_zero]
  rcases eq_or_lt_of_le hs.1 with rfl | hs0 <;> rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [edgeArc]
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simp only [edgeArc, le_rfl, ↓reduceDIte, not_le.mpr ht0, lt_irrefl, dist_piecePt_piecePt]
      rw [show (⟨D.tree.parent i, D.attachParent i⟩ : Σ j, D.X j) = parEnd D i from rfl,
        show (⟨i, D.attachChild i⟩ : Σ j, D.X j) = chEnd D i from rfl, vertDist_parEnd_chEnd D hi,
        zero_sub, abs_neg, abs_of_pos hlen]
    · simp only [edgeArc, le_rfl, ↓reduceDIte, not_le.mpr ht0, ht1]
      rw [hpar_edge t ⟨ht0, ht1⟩, zero_sub, abs_neg, abs_of_pos ht0]
  · rw [dist_comm, abs_sub_comm]
    rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · simp only [edgeArc, le_rfl, ↓reduceDIte, not_le.mpr hs0, lt_irrefl, dist_piecePt_piecePt]
      rw [show (⟨D.tree.parent i, D.attachParent i⟩ : Σ j, D.X j) = parEnd D i from rfl,
        show (⟨i, D.attachChild i⟩ : Σ j, D.X j) = chEnd D i from rfl, vertDist_parEnd_chEnd D hi,
        zero_sub, abs_neg, abs_of_pos hlen]
    · simp only [edgeArc, le_rfl, ↓reduceDIte, not_le.mpr hs0, hs1]
      rw [hpar_edge s ⟨hs0, hs1⟩, zero_sub, abs_neg, abs_of_pos hs0]
  · rcases eq_or_lt_of_le hs.2 with rfl | hs1 <;> rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simp [edgeArc, not_le.mpr hs0]
    · simp only [edgeArc, not_le.mpr hs0, lt_irrefl, ↓reduceDIte, not_le.mpr ht0, ht1]
      rw [dist_comm, hch_edge t ⟨ht0, ht1⟩, abs_of_pos (sub_pos.mpr ht1)]
    · simp only [edgeArc, not_le.mpr hs0, hs1, ↓reduceDIte, not_le.mpr ht0, lt_irrefl]
      rw [hch_edge s ⟨hs0, hs1⟩, abs_sub_comm, abs_of_pos (sub_pos.mpr hs1)]
    · simp only [edgeArc, not_le.mpr hs0, hs1, ↓reduceDIte, not_le.mpr ht0, ht1, dist_edgePt_same]

/-- Affine `[0, 1]`-parametrized geodesic segment along the gluing edge above `i ≠ D.tree.root`,
from `pieceIncl (parent i) (attachParent i)` to `pieceIncl i (attachChild i)`. -/
noncomputable def edgeCurve (i : I) (hi : i ≠ D.tree.root) (u : ℝ) : TreeGluedSpace D :=
  edgeArc D i hi (u * D.edgeLen i)

theorem isGeodesicSegment_edgeCurve (i : I) (hi : i ≠ D.tree.root) :
    TauCeti.IsGeodesicSegment (edgeCurve D i hi)
      (pieceIncl D (D.tree.parent i) (D.attachParent i))
      (pieceIncl D i (D.attachChild i)) where
  source := by simp [edgeCurve, edgeArc, pieceIncl]
  target := by simp [edgeCurve, edgeArc, pieceIncl, not_le.mpr (D.edgeLen_pos i hi)]
  dist_eq s hs t ht := by
    have hlen := D.edgeLen_pos i hi
    have hmem : ∀ r ∈ Icc (0 : ℝ) 1, r * D.edgeLen i ∈ Icc (0 : ℝ) (D.edgeLen i) :=
      fun r hr ↦ ⟨mul_nonneg hr.1 hlen.le, (mul_le_iff_le_one_left hlen).mpr hr.2⟩
    have hd : dist (pieceIncl D (D.tree.parent i) (D.attachParent i))
        (pieceIncl D i (D.attachChild i)) = D.edgeLen i := by
      simpa [pieceIncl, parEnd, chEnd] using vertDist_parEnd_chEnd D hi
    rw [edgeCurve, edgeCurve, dist_edgeArc D hi (hmem s hs) (hmem t ht), hd, ← sub_mul, abs_mul,
      abs_of_pos hlen]

theorem edgeArc_zero {i : I} (hi : i ≠ D.tree.root) :
    edgeArc D i hi 0 = piecePt (D.tree.parent i) (D.attachParent i) := by
  simp [edgeArc]

theorem edgeArc_edgeLen {i : I} (hi : i ≠ D.tree.root) :
    edgeArc D i hi (D.edgeLen i) = piecePt i (D.attachChild i) := by
  simp [edgeArc, not_le.mpr (D.edgeLen_pos i hi)]

theorem edgeArc_of_mem_Ioo {i : I} (hi : i ≠ D.tree.root) {t : ℝ} (ht : 0 < t ∧ t < D.edgeLen i) :
    edgeArc D i hi t = edgePt i hi t ht := by
  simp [edgeArc, not_le.mpr ht.1, ht.2]

end TreeGluedSpace

end Metric
