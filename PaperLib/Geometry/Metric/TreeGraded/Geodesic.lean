module

public import PaperLib.Geometry.Metric.TreeGraded.GluedMetric

/-!
# Geodesic and Tree-Graded Permanence for Rooted Tree-Glued Spaces

This module proves that gluing geodesic metric spaces along a rooted tree yields a geodesic metric
space (`Metric.TreeGluedSpace.isGeodesicSpace`) which is tree-graded in the sense of Druţu–Sapir
with respect to the family of closed piece images (`Metric.TreeGluedSpace.isTreeGradedSpace`).

## Main declarations

- `Metric.TreeGluedSpace.isGeodesicSpace`
- `Metric.TreeGluedSpace.isTreeGradedSpace`
-/

@[expose] public section

open Set

namespace Metric

universe u

namespace TreeGluedSpace

variable {I : Type u} (D : TreeGluing I)

/-! ### Geodesic Space Permanence -/

private lemma exists_isGeodesicSegment_of_dist_eq_add {Y : Type*} [MetricSpace Y]
    {a b c : Y} (hdist : dist a c = dist a b + dist b c)
    (hab : ∃ γ₁, TauCeti.IsGeodesicSegment γ₁ a b)
    (hbc : ∃ γ₂, TauCeti.IsGeodesicSegment γ₂ b c) :
    ∃ γ, TauCeti.IsGeodesicSegment γ a c := by
  by_cases h1 : dist a b = 0
  · obtain rfl := dist_eq_zero.mp h1; exact hbc
  by_cases h2 : dist b c = 0
  · obtain rfl := dist_eq_zero.mp h2; exact hab
  have hd1 : 0 < dist a b := lt_of_le_of_ne dist_nonneg (Ne.symm h1)
  have hd2 : 0 < dist b c := lt_of_le_of_ne dist_nonneg (Ne.symm h2)
  have hd : 0 < dist a c := by linarith
  obtain ⟨γ₁, hγ₁⟩ := hab; obtain ⟨γ₂, hγ₂⟩ := hbc
  let α : ℝ := dist a b / dist a c
  have hα0 : 0 < α := div_pos hd1 hd
  have hα1 : α < 1 := (div_lt_one hd).mpr (by linarith)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1α_eq : (1 - α) * dist a c = dist b c := by
    dsimp only [α]; field_simp [hd.ne']; linarith
  have hα_eq : α * dist a c = dist a b := div_mul_cancel₀ _ hd.ne'
  refine ⟨fun t ↦ if t ≤ α then γ₁ (t / α) else γ₂ ((t - α) / (1 - α)),
    TauCeti.isGeodesicSegment_of_dist_le
      (by simp [hα0.le, hγ₁.source])
      (by simp [not_le.mpr hα1, div_self h1α.ne', hγ₂.target])
      fun s hs t ht hst ↦ ?_⟩
  by_cases hsα : s ≤ α <;> by_cases htα : t ≤ α
  · simp only [hsα, htα, ↓reduceIte]
    have hs' : s / α ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 hα0.le, (div_le_one hα0).mpr hsα⟩
    have ht' : t / α ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hα0.le, (div_le_one hα0).mpr htα⟩
    rw [hγ₁.dist_eq _ hs' _ ht', ← sub_div, abs_div, abs_of_pos hα0,
      abs_of_nonpos (sub_nonpos.mpr hst), neg_sub, ← hα_eq]
    have heq : (t - s) / α * (α * dist a c) = (t - s) * dist a c := by field_simp [hα0.ne']
    linarith
  · simp only [hsα, htα, ↓reduceIte]
    have hs' : s / α ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 hα0.le, (div_le_one hα0).mpr hsα⟩
    have ht' : (t - α) / (1 - α) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) h1α.le, (div_le_one h1α).mpr (by linarith [ht.2])⟩
    have hle1 : dist (γ₁ (s / α)) b = (α - s) * dist a c := by
      rw [hγ₁.dist_apply_target hs', ← hα_eq]; field_simp [hα0.ne']
    have hle2 : dist b (γ₂ ((t - α) / (1 - α))) = (t - α) * dist a c := by
      rw [hγ₂.dist_source_apply ht', ← h1α_eq]; field_simp [h1α.ne']
    linarith [dist_triangle (γ₁ (s / α)) b (γ₂ ((t - α) / (1 - α)))]
  · exact False.elim (hsα (hst.trans htα))
  · simp only [hsα, htα, ↓reduceIte]
    have hs' : (s - α) / (1 - α) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) h1α.le, (div_le_one h1α).mpr (by linarith [hs.2])⟩
    have ht' : (t - α) / (1 - α) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) h1α.le, (div_le_one h1α).mpr (by linarith [ht.2])⟩
    rw [hγ₂.dist_eq _ hs' _ ht', ← sub_div, show (s - α) - (t - α) = s - t by ring, abs_div,
      abs_of_pos h1α, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub, ← h1α_eq]
    have heq : (t - s) / (1 - α) * ((1 - α) * dist a c) = (t - s) * dist a c := by
      field_simp [h1α.ne']
    linarith

private lemma exists_geodesic_edgeArc_sub {i : I} (hi : i ≠ D.tree.root) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) (D.edgeLen i)) (hb : b ∈ Icc (0 : ℝ) (D.edgeLen i)) :
    ∃ γ, TauCeti.IsGeodesicSegment γ (edgeArc D i hi a) (edgeArc D i hi b) := by
  refine ⟨fun t ↦ edgeArc D i hi ((1 - t) * a + t * b),
    ⟨by simp, by simp, fun s hs t ht ↦ ?_⟩⟩
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) * a + r * b ∈ Icc (0 : ℝ) (D.edgeLen i) := fun r hr ↦
    ⟨by nlinarith [ha.1, hb.1, hr.1, hr.2], by nlinarith [ha.2, hb.2, hr.1, hr.2]⟩
  rw [dist_edgeArc D hi (hmem s hs) (hmem t ht), dist_edgeArc D hi ha hb,
    show ((1 - s) * a + s * b) - ((1 - t) * a + t * b) = (s - t) * (b - a) by ring,
    abs_mul, abs_sub_comm b a]

private lemma dist_piecePt_upWalk (u : Σ j, D.X j) {k : ℕ} (hk : k ≤ D.tree.depth u.1) :
    dist (piecePt (D := D) u.1 u.2)
      (piecePt (upWalk D u.1 u.2 k).2.1 (upWalk D u.1 u.2 k).2.2) =
      (upWalk D u.1 u.2 k).1 := by
  rw [dist_piecePt_piecePt, vertDist_def]
  have hfst : (upWalk D u.1 u.2 k).2.1 = D.tree.anc k u.1 := upWalk_vert_fst D u.1 u.2 k
  have hdk : D.tree.depth (upWalk D u.1 u.2 k).2.1 = D.tree.depth u.1 - k := by
    rw [hfst, D.tree.depth_anc]
  have hlca : D.tree.lcaDepth u.1 (upWalk D u.1 u.2 k).2.1 = D.tree.depth u.1 - k := by
    rw [D.tree.lcaDepth_comm, D.tree.lcaDepth_eq_left_iff.mpr ⟨k, hfst.symm⟩, hdk]
  simp only [hlca, show D.tree.depth u.1 - (D.tree.depth u.1 - k) = k by omega,
    hdk, Nat.sub_self, upWalk_zero, add_zero]
  rw [show (⟨(upWalk D u.1 u.2 k).2.1, (upWalk D u.1 u.2 k).2.2⟩ : Σ j, D.X j) =
    (upWalk D u.1 u.2 k).2 from rfl, sigmaPieceDist_self, add_zero]

private lemma exists_geodesic_upWalk [∀ i, TauCeti.IsGeodesicSpace (D.X i)]
    (i : I) (x : D.X i) : ∀ (n : ℕ), n ≤ D.tree.depth i →
      ∃ γ, TauCeti.IsGeodesicSegment γ (piecePt (D := D) i x)
        (piecePt (upWalk D i x n).2.1 (upWalk D i x n).2.2) := by
  intro n
  induction n generalizing i x with
  | zero => intro _; exact ⟨fun _ ↦ piecePt i x, TauCeti.isGeodesicSegment_const _⟩
  | succ n ih =>
    intro hn
    have hi : i ≠ D.tree.root := D.tree.ne_root_of_depth_pos (by omega)
    have hdp := D.tree.depth_parent i hi
    set v := (upWalk D (D.tree.parent i) (D.attachParent i) n).2 with hv_def
    have hv_eq : (upWalk D i x (n + 1)).2 = v := by rw [upWalk_succ_left]
    have h1 : ∃ γ, TauCeti.IsGeodesicSegment γ (piecePt (D := D) i x)
        (piecePt i (D.attachChild i)) := by
      obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x (D.attachChild i)
      exact ⟨pieceIncl D i ∘ γ, hγ.comp_isometry (isometry_pieceIncl D i)⟩
    have h2 : ∃ γ, TauCeti.IsGeodesicSegment γ (piecePt (D := D) i (D.attachChild i))
        (piecePt (D.tree.parent i) (D.attachParent i)) :=
      ⟨fun t ↦ edgeCurve D i hi (1 - t), (isGeodesicSegment_edgeCurve D i hi).reverse⟩
    have h3 : ∃ γ, TauCeti.IsGeodesicSegment γ
        (piecePt (D := D) (D.tree.parent i) (D.attachParent i)) (piecePt v.1 v.2) :=
      ih (D.tree.parent i) (D.attachParent i) (by omega)
    have h12_dist : dist (piecePt (D := D) i x) (piecePt (D.tree.parent i) (D.attachParent i)) =
        dist (piecePt (D := D) i x) (piecePt i (D.attachChild i)) +
          dist (piecePt (D := D) i (D.attachChild i))
            (piecePt (D.tree.parent i) (D.attachParent i)) := by
      rw [dist_piecePt_piecePt, dist_piecePt_piecePt, dist_piecePt_piecePt,
        vertDist_same_piece, show (⟨i, D.attachChild i⟩ : Σ j, D.X j) = chEnd D i from rfl,
        show (⟨D.tree.parent i, D.attachParent i⟩ : Σ j, D.X j) = parEnd D i from rfl,
        vertDist_comm D (chEnd D i), vertDist_parEnd_chEnd D hi,
        vertDist_split_edge D hi (p := ⟨i, x⟩) (q := parEnd D i) (D.tree.isAnc_refl i)
          (not_isAnc_parent D hi), vertDist_self, add_zero, chEnd_def, vertDist_same_piece]
    have h12 := exists_isGeodesicSegment_of_dist_eq_add h12_dist h1 h2
    have h123_dist : dist (piecePt (D := D) i x) (piecePt v.1 v.2) =
        dist (piecePt (D := D) i x) (piecePt (D.tree.parent i) (D.attachParent i)) +
          dist (piecePt (D := D) (D.tree.parent i) (D.attachParent i)) (piecePt v.1 v.2) := by
      have ha : dist (piecePt (D := D) i x) (piecePt v.1 v.2) = (upWalk D i x (n + 1)).1 := by
        rw [← hv_eq]; exact dist_piecePt_upWalk D ⟨i, x⟩ hn
      have hb : dist (piecePt (D := D) (D.tree.parent i) (D.attachParent i)) (piecePt v.1 v.2) =
          (upWalk D (D.tree.parent i) (D.attachParent i) n).1 :=
        dist_piecePt_upWalk D ⟨D.tree.parent i, D.attachParent i⟩ (by dsimp only; omega)
      rw [ha, hb, h12_dist, dist_piecePt_piecePt, vertDist_same_piece, dist_piecePt_piecePt,
        show (⟨i, D.attachChild i⟩ : Σ j, D.X j) = chEnd D i from rfl,
        show (⟨D.tree.parent i, D.attachParent i⟩ : Σ j, D.X j) = parEnd D i from rfl,
        vertDist_comm D (chEnd D i), vertDist_parEnd_chEnd D hi, upWalk_succ_left]
    rw [hv_eq]
    exact exists_isGeodesicSegment_of_dist_eq_add h123_dist h12 h3

/-- If every piece `D.X i` is a geodesic space, then `Metric.TreeGluedSpace D` is a geodesic
metric space. -/
theorem isGeodesicSpace [∀ i, TauCeti.IsGeodesicSpace (D.X i)] :
    TauCeti.IsGeodesicSpace (TreeGluedSpace D) where
  exists_isGeodesicSegment x y := by
    have hvert : ∀ (p q : Σ j, D.X j),
        ∃ γ, TauCeti.IsGeodesicSegment γ (piecePt (D := D) p.1 p.2) (piecePt q.1 q.2) := by
      intro p q
      set d := D.tree.lcaDepth p.1 q.1
      set upP := upWalk D p.1 p.2 (D.tree.depth p.1 - d)
      set upQ := upWalk D q.1 q.2 (D.tree.depth q.1 - d)
      have h1 := exists_geodesic_upWalk D p.1 p.2 (D.tree.depth p.1 - d) (Nat.sub_le _ _)
      have h3' := exists_geodesic_upWalk D q.1 q.2 (D.tree.depth q.1 - d) (Nat.sub_le _ _)
      have h3 : ∃ γ, TauCeti.IsGeodesicSegment γ (piecePt (D := D) upQ.2.1 upQ.2.2)
          (piecePt q.1 q.2) := let ⟨γ, hγ⟩ := h3'; ⟨fun t ↦ γ (1 - t), hγ.reverse⟩
      have hfst : upP.2.1 = upQ.2.1 := by
        simp only [upP, upQ, upWalk_vert_fst]; exact D.tree.ancAt_lcaDepth p.1 q.1
      have h2 : ∃ γ, TauCeti.IsGeodesicSegment γ (piecePt (D := D) upP.2.1 upP.2.2)
          (piecePt upQ.2.1 upQ.2.2) := by
        rcases hupP : upP.2 with ⟨a, px⟩; rcases hupQ : upQ.2 with ⟨b, qx⟩
        rw [hupP, hupQ] at hfst; dsimp only at hfst; subst hfst
        obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment px qx
        exact ⟨pieceIncl D a ∘ γ, hγ.comp_isometry (isometry_pieceIncl D a)⟩
      have hdp : dist (piecePt (D := D) p.1 p.2) (piecePt upP.2.1 upP.2.2) = upP.1 :=
        dist_piecePt_upWalk D p (Nat.sub_le _ _)
      have hdq : dist (piecePt (D := D) upQ.2.1 upQ.2.2) (piecePt q.1 q.2) = upQ.1 := by
        rw [dist_comm]; exact dist_piecePt_upWalk D q (Nat.sub_le _ _)
      have hdmid : dist (piecePt (D := D) upP.2.1 upP.2.2) (piecePt upQ.2.1 upQ.2.2) =
          sigmaPieceDist D upP.2 upQ.2 := by
        rcases hupP : upP.2 with ⟨a, px⟩; rcases hupQ : upQ.2 with ⟨b, qx⟩
        rw [hupP, hupQ] at hfst; dsimp only at hfst; subst hfst; simp
      have hd_pq : dist (piecePt (D := D) p.1 p.2) (piecePt q.1 q.2) =
          upP.1 + sigmaPieceDist D upP.2 upQ.2 + upQ.1 := by
        rw [dist_piecePt_piecePt, vertDist_def]
      have ht1 := dist_triangle (piecePt (D := D) p.1 p.2) (piecePt upP.2.1 upP.2.2)
        (piecePt upQ.2.1 upQ.2.2)
      have ht2 := dist_triangle (piecePt (D := D) p.1 p.2) (piecePt upQ.2.1 upQ.2.2)
        (piecePt q.1 q.2)
      have hd_p_uq : dist (piecePt (D := D) p.1 p.2) (piecePt upQ.2.1 upQ.2.2) =
          upP.1 + sigmaPieceDist D upP.2 upQ.2 :=
        le_antisymm (by linarith) (by linarith)
      exact exists_isGeodesicSegment_of_dist_eq_add (by linarith)
        (exists_isGeodesicSegment_of_dist_eq_add (by linarith) h1 h2) h3
    have hport : ∀ (z : TreeGluedSpace D) (b : Bool),
        dist z (piecePt (portal D z b).2.1 (portal D z b).2.2) = (portal D z b).1 ∧
        ∃ γ, TauCeti.IsGeodesicSegment γ z (piecePt (portal D z b).2.1 (portal D z b).2.2) := by
      intro z b
      cases z with
      | piecePt i p =>
        simp only [portal_piecePt, dist_self, true_and]
        exact ⟨fun _ ↦ piecePt i p, TauCeti.isGeodesicSegment_const _⟩
      | edgePt i hi t ht =>
        have hlen := D.edgeLen_pos i hi
        cases b
        · simp only [portal_edgePt_false, parEnd_def]
          rw [← edgeArc_of_mem_Ioo D hi ht, ← edgeArc_zero D hi,
            dist_edgeArc D hi ⟨ht.1.le, ht.2.le⟩ ⟨le_rfl, hlen.le⟩, sub_zero, abs_of_pos ht.1]
          exact ⟨rfl, exists_geodesic_edgeArc_sub D hi ⟨ht.1.le, ht.2.le⟩ ⟨le_rfl, hlen.le⟩⟩
        · simp only [portal_edgePt_true, chEnd_def]
          rw [← edgeArc_of_mem_Ioo D hi ht, ← edgeArc_edgeLen D hi,
            dist_edgeArc D hi ⟨ht.1.le, ht.2.le⟩ ⟨hlen.le, le_rfl⟩, abs_sub_comm,
            abs_of_pos (sub_pos.mpr ht.2)]
          exact ⟨rfl, exists_geodesic_edgeArc_sub D hi ⟨ht.1.le, ht.2.le⟩ ⟨hlen.le, le_rfl⟩⟩
    by_cases hsame : ∃ i hi t ht s hs, x = edgePt i hi t ht ∧ y = edgePt i hi s hs
    · rcases hsame with ⟨i, hi, t, ht, s, hs, rfl, rfl⟩
      rw [← edgeArc_of_mem_Ioo D hi ht, ← edgeArc_of_mem_Ioo D hi hs]
      exact exists_geodesic_edgeArc_sub D hi ⟨ht.1.le, ht.2.le⟩ ⟨hs.1.le, hs.2.le⟩
    · have hne : ∀ i hi t ht s hs, x = edgePt i hi t ht → y = edgePt i hi s hs → False :=
        fun i hi t ht s hs hx hy ↦ hsame ⟨i, hi, t, ht, s, hs, hx, hy⟩
      set a := selectPortal D x y; set b := selectPortal D y x
      have hdist := dist_eq_selectPortal D hne
      rw [portalPairDist_def] at hdist
      obtain ⟨hdx, hgx⟩ := hport x a; obtain ⟨hdy, hgy'⟩ := hport y b
      have hgy : ∃ γ, TauCeti.IsGeodesicSegment γ
          (piecePt (portal D y b).2.1 (portal D y b).2.2) y :=
        let ⟨γ, hγ⟩ := hgy'; ⟨fun t ↦ γ (1 - t), hγ.reverse⟩
      have hv := hvert (portal D x a).2 (portal D y b).2
      have hdv : dist (piecePt (D := D) (portal D x a).2.1 (portal D x a).2.2)
          (piecePt (portal D y b).2.1 (portal D y b).2.2) =
          vertDist D (portal D x a).2 (portal D y b).2 := dist_piecePt_piecePt D _ _ _ _
      have ht1 := dist_triangle x (piecePt (portal D x a).2.1 (portal D x a).2.2)
        (piecePt (portal D y b).2.1 (portal D y b).2.2)
      have ht2 := dist_triangle x (piecePt (portal D y b).2.1 (portal D y b).2.2) y
      have hdy' : dist (piecePt (portal D y b).2.1 (portal D y b).2.2) y = (portal D y b).1 := by
        rw [dist_comm]; exact hdy
      have hdxv : dist x (piecePt (portal D y b).2.1 (portal D y b).2.2) =
          (portal D x a).1 + vertDist D (portal D x a).2 (portal D y b).2 :=
        le_antisymm (by linarith) (by linarith)
      exact exists_isGeodesicSegment_of_dist_eq_add (by linarith)
        (exists_isGeodesicSegment_of_dist_eq_add (by linarith) hgx hv) hgy

/-! ### Edge Cut-Point Separation and Tree-Graded Permanence -/

private def IsBelow (i : I) (t : ℝ) : TreeGluedSpace D → Prop
  | piecePt j _ => D.tree.IsAnc i j
  | edgePt j _ s _ => (j = i ∧ t < s) ∨ (j ≠ i ∧ D.tree.IsAnc i j)

private def IsAbove (i : I) (t : ℝ) : TreeGluedSpace D → Prop
  | piecePt j _ => ¬ D.tree.IsAnc i j
  | edgePt j _ s _ => (j = i ∧ s < t) ∨ ¬ D.tree.IsAnc i j

private lemma below_or_eq_or_above {i : I} (hi : i ≠ D.tree.root) {t : ℝ}
    (ht : 0 < t ∧ t < D.edgeLen i) (x : TreeGluedSpace D) :
    IsBelow D i t x ∨ x = edgePt i hi t ht ∨ IsAbove D i t x := by
  cases x with
  | piecePt j p =>
    by_cases h : D.tree.IsAnc i j
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  | edgePt j hj s hs =>
    by_cases hij : j = i
    · subst hij
      rcases lt_trichotomy t s with hlt | rfl | hgt
      · exact Or.inl (Or.inl ⟨rfl, hlt⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hgt⟩))
    · by_cases h : D.tree.IsAnc i j
      · exact Or.inl (Or.inr ⟨hij, h⟩)
      · exact Or.inr (Or.inr (Or.inr h))

private lemma dist_eq_add_of_below_above {i : I} (hi : i ≠ D.tree.root) {t : ℝ}
    (ht : 0 < t ∧ t < D.edgeLen i) {u v : TreeGluedSpace D}
    (hu : IsBelow D i t u) (hv : IsAbove D i t v) :
    dist u v = dist u (edgePt i hi t ht) + dist (edgePt i hi t ht) v := by
  have hbelow_anc : D.tree.IsAnc i (lowerIdx D u) := by
    cases u with
    | piecePt j _ => exact hu
    | edgePt j _ _ _ =>
      rcases hu with ⟨rfl, _⟩ | ⟨_, h⟩
      · exact D.tree.isAnc_refl _
      · exact h
  have hnot_eq : ∀ s hs, u = edgePt i hi s hs → t < s := by
    intro s hs h; subst h
    rcases hu with ⟨_, hlt⟩ | ⟨hne, _⟩
    · exact hlt
    · exact False.elim (hne rfl)
  have habove_eq : ∀ s hs, v = edgePt i hi s hs → s < t := by
    intro s hs h; subst h
    rcases hv with ⟨_, hlt⟩ | hna
    · exact hlt
    · exact False.elim (hna (D.tree.isAnc_refl i))
  have hv_not_same : (∀ s hs, v ≠ edgePt i hi s hs) → ¬ D.tree.IsAnc i (lowerIdx D v) := by
    intro hns; cases v with
    | piecePt j _ => exact hv
    | edgePt j hj s hs =>
      rcases hv with ⟨rfl, _⟩ | hna
      · exact False.elim (hns s hs rfl)
      · exact hna
  by_cases hue : ∃ s hs, u = edgePt i hi s hs <;> by_cases hve : ∃ r hr, v = edgePt i hi r hr
  · rcases hue with ⟨s, hs, rfl⟩; rcases hve with ⟨r, hr, rfl⟩
    have hts := hnot_eq s hs rfl; have hrt := habove_eq r hr rfl
    simp only [dist_edgePt_same, abs_of_pos (by linarith : 0 < s - r),
      abs_of_pos (by linarith : 0 < s - t), abs_of_pos (by linarith : 0 < t - r)]; ring
  · rcases hue with ⟨s, hs, rfl⟩
    have hts := hnot_eq s hs rfl
    have hna : ¬ D.tree.IsAnc i (lowerIdx D v) := hv_not_same fun r hr h ↦ hve ⟨r, hr, h⟩
    have hne1 : ∀ k hk a ha b hb, edgePt (D := D) i hi s hs = edgePt k hk a ha →
        v = edgePt k hk b hb → False := by rintro k hk a ha b hb ⟨⟩ h2; exact hve ⟨b, hb, h2⟩
    have hne2 : ∀ k hk a ha b hb, edgePt (D := D) i hi t ht = edgePt k hk a ha →
        v = edgePt k hk b hb → False := by rintro k hk a ha b hb ⟨⟩ h2; exact hve ⟨b, hb, h2⟩
    rw [dist_eq_selectPortal D hne1, dist_eq_selectPortal D hne2, dist_edgePt_same,
      abs_of_pos (by linarith : 0 < s - t)]
    have hsel : selectPortal D v (edgePt i hi s hs) = selectPortal D v (edgePt i hi t ht) := by
      cases v with
      | piecePt _ _ => rfl
      | edgePt j _ _ _ =>
        by_cases h : D.tree.IsAnc j i <;>
          simp only [selectPortal_edgePt, lowerIdx_edgePt, h, decide_true, decide_false]
    simp only [portalPairDist_def, selectPortal_edgePt, hna, decide_false, portal_edgePt_false,
      hsel]
    ring
  · rcases hve with ⟨r, hr, rfl⟩
    have hrt := habove_eq r hr rfl
    have hne1 : ∀ k hk a ha b hb, u = edgePt k hk a ha →
        edgePt (D := D) i hi r hr = edgePt k hk b hb → False := by
      rintro k hk a ha b hb h1 ⟨⟩; exact hue ⟨a, ha, h1⟩
    have hne2 : ∀ k hk a ha b hb, u = edgePt k hk a ha →
        edgePt (D := D) i hi t ht = edgePt k hk b hb → False := by
      rintro k hk a ha b hb h1 ⟨⟩; exact hue ⟨a, ha, h1⟩
    rw [dist_eq_selectPortal D hne1, dist_eq_selectPortal D hne2, dist_edgePt_same,
      abs_of_pos (by linarith : 0 < t - r)]
    have hsel : selectPortal D u (edgePt i hi r hr) = selectPortal D u (edgePt i hi t ht) := by
      cases u with
      | piecePt _ _ => rfl
      | edgePt j _ _ _ =>
        by_cases h : D.tree.IsAnc j i <;>
          simp only [selectPortal_edgePt, lowerIdx_edgePt, h, decide_true, decide_false]
    simp only [portalPairDist_def, selectPortal_edgePt, hbelow_anc, decide_true,
      portal_edgePt_true, hsel]
    ring
  · have hna : ¬ D.tree.IsAnc i (lowerIdx D v) := hv_not_same fun r hr h ↦ hve ⟨r, hr, h⟩
    have hne_ue : ∀ k hk a ha b hb, u = edgePt k hk a ha →
        edgePt (D := D) i hi t ht = edgePt k hk b hb → False := by
      rintro k hk a ha b hb h1 ⟨⟩; exact hue ⟨a, ha, h1⟩
    have hne_ev : ∀ k hk a ha b hb, edgePt (D := D) i hi t ht = edgePt k hk a ha →
        v = edgePt k hk b hb → False := by
      rintro k hk a ha b hb ⟨⟩ h2; exact hve ⟨b, hb, h2⟩
    have hne_uv : ∀ k hk a ha b hb, u = edgePt k hk a ha → v = edgePt k hk b hb → False := by
      rintro k hk a ha b hb rfl rfl; exact hna hbelow_anc
    rw [dist_eq_selectPortal D hne_uv, dist_eq_selectPortal D hne_ue,
      dist_eq_selectPortal D hne_ev]
    have hsel_u : selectPortal D u (edgePt i hi t ht) = selectPortal D u v := by
      cases u with
      | piecePt _ _ => rfl
      | edgePt j hj a ha =>
        have hji : j ≠ i := fun h ↦ by subst h; exact hue ⟨a, ha, rfl⟩
        have hij : D.tree.IsAnc i j := hbelow_anc
        have hnj_i : ¬ D.tree.IsAnc j i := fun h ↦ hji (D.tree.isAnc_antisymm h hij)
        have hnj_v : ¬ D.tree.IsAnc j (lowerIdx D v) := fun h ↦ hna (D.tree.isAnc_trans hij h)
        simp only [selectPortal_edgePt, lowerIdx_edgePt, hnj_i, hnj_v, decide_false]
    have hsel_v : selectPortal D v (edgePt i hi t ht) = selectPortal D v u := by
      cases v with
      | piecePt _ _ => rfl
      | edgePt j hj b hb =>
        have hna' : ¬ D.tree.IsAnc i j := by simpa only [lowerIdx_edgePt] using hna
        have hiff : D.tree.IsAnc j i ↔ D.tree.IsAnc j (lowerIdx D u) := by
          refine ⟨fun h ↦ D.tree.isAnc_trans h hbelow_anc, fun h ↦ ?_⟩
          by_cases hle : D.tree.depth j ≤ D.tree.depth i
          · refine D.tree.isAnc_iff_ancAt.mpr ⟨hle, ?_⟩
            have h1 := (D.tree.isAnc_iff_ancAt.mp hbelow_anc).2
            have h2 := (D.tree.isAnc_iff_ancAt.mp h).2
            rw [← h1, RootedTreeIndex.ancAt_def, D.tree.depth_ancAt hbelow_anc.depth_le,
              D.tree.anc_ancAt hle hbelow_anc.depth_le]; exact h2
          · exfalso
            have h1 := (D.tree.isAnc_iff_ancAt.mp hbelow_anc).2
            have h2 := (D.tree.isAnc_iff_ancAt.mp h).2
            exact hna' (D.tree.isAnc_iff_ancAt.mpr ⟨by omega, by
              rw [← h2, RootedTreeIndex.ancAt_def, D.tree.depth_ancAt h.depth_le,
                D.tree.anc_ancAt (by omega) h.depth_le]; exact h1⟩)
        by_cases h : D.tree.IsAnc j i
        · simp only [selectPortal_edgePt, lowerIdx_edgePt, h, hiff.mp h, decide_true]
        · have h' : ¬ D.tree.IsAnc j (lowerIdx D u) := fun h2 ↦ h (hiff.mpr h2)
          simp only [selectPortal_edgePt, lowerIdx_edgePt, h, h', decide_false]
    have hu_port_anc : D.tree.IsAnc i (portal D u (selectPortal D u v)).2.1 := by
      cases u with
      | piecePt j _ => exact hbelow_anc
      | edgePt j hj a ha =>
        have hji : j ≠ i := fun h ↦ by subst h; exact hue ⟨a, ha, rfl⟩
        have hnj : ¬ D.tree.IsAnc j (lowerIdx D v) := fun h ↦ hna (D.tree.isAnc_trans hbelow_anc h)
        simp only [selectPortal_edgePt, hnj, decide_false, portal_edgePt_false, parEnd_def]
        exact D.tree.isAnc_parent_of_ne hbelow_anc hji.symm
    have hv_port_not_anc : ¬ D.tree.IsAnc i (portal D v (selectPortal D v u)).2.1 := by
      cases v with
      | piecePt j _ => exact hna
      | edgePt j hj b hb =>
        by_cases hju : D.tree.IsAnc j (lowerIdx D u)
        · simp only [selectPortal_edgePt, hju, decide_true, portal_edgePt_true, chEnd_def]
          exact hna
        · simp only [selectPortal_edgePt, hju, decide_false, portal_edgePt_false, parEnd_def]
          exact fun h ↦ hna (D.tree.isAnc_trans h ⟨1, rfl⟩)
    simp only [portalPairDist_def, selectPortal_edgePt, hbelow_anc, hna, decide_true,
      decide_false, portal_edgePt_true, portal_edgePt_false, hsel_u, hsel_v]
    rw [vertDist_split_edge D hi hu_port_anc hv_port_not_anc]; ring

private lemma mem_Ioo_of_below_above {i : I} (hi : i ≠ D.tree.root) {t : ℝ}
    (ht : 0 < t ∧ t < D.edgeLen i) {γ : ℝ → TreeGluedSpace D} {u v : TreeGluedSpace D}
    (hγ : TauCeti.IsGeodesicSegment γ u v) (hu : IsBelow D i t u) (hv : IsAbove D i t v) :
    edgePt i hi t ht ∈ γ '' Ioo (0 : ℝ) 1 := by
  set e := edgePt (D := D) i hi t ht
  have hsum := dist_eq_add_of_below_above D hi ht hu hv
  have hue : u ≠ e := fun h ↦ by
    subst h; rcases hu with ⟨_, hlt⟩ | ⟨hne, _⟩
    · linarith
    · exact hne rfl
  have hev : e ≠ v := fun h ↦ by
    subst h; rcases hv with ⟨_, hlt⟩ | hna
    · linarith
    · exact hna (D.tree.isAnc_refl i)
  have hdu : 0 < dist u e := dist_pos.mpr hue
  have hdv : 0 < dist e v := dist_pos.mpr hev
  have hduv : 0 < dist u v := by linarith
  let s₀ : ℝ := dist u e / dist u v
  have hs₀ : s₀ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hdu hduv, (div_lt_one hduv).mpr (by linarith)⟩
  have hs₀c : s₀ ∈ Icc (0 : ℝ) 1 := ⟨hs₀.1.le, hs₀.2.le⟩
  have h1 : dist u (γ s₀) = dist u e := by
    rw [hγ.dist_source_apply hs₀c, div_mul_cancel₀ _ hduv.ne']
  have h2 : dist (γ s₀) v = dist e v := by
    rw [hγ.dist_apply_target hs₀c]; dsimp only [s₀]; field_simp [hduv.ne']; linarith
  refine ⟨s₀, hs₀, ?_⟩
  rcases below_or_eq_or_above D hi ht (γ s₀) with hwb | hwe | hwa
  · have hsp := dist_eq_add_of_below_above D hi ht hwb hv
    exact dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg)
  · exact hwe
  · have hsp := dist_eq_add_of_below_above D hi ht hu hwa
    exact (dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg)).symm

private lemma not_split_triangle {i : I} (hi : i ≠ D.tree.root) {t : ℝ}
    (ht : 0 < t ∧ t < D.edgeLen i) {γ₁ γ₂ γ₃ : ℝ → TreeGluedSpace D}
    {x y z : TreeGluedSpace D} (htri : IsSimpleGeodesicTriangle γ₁ γ₂ γ₃ x y z)
    (hx : IsBelow D i t x) (hy : IsAbove D i t y) : False := by
  have hm1 := mem_Ioo_of_below_above D hi ht htri.isGeodesicSegment₁ hx hy
  rcases below_or_eq_or_above D hi ht z with hzb | rfl | hza
  · obtain ⟨s, hs, hse⟩ := mem_Ioo_of_below_above D hi ht htri.isGeodesicSegment₂.reverse hzb hy
    exact Set.disjoint_left.mp htri.disjoint₁₂ hm1
      ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, hse⟩
  · exact Set.disjoint_left.mp htri.disjoint_vertices₁ hm1 (by simp)
  · obtain ⟨s, hs, hse⟩ := mem_Ioo_of_below_above D hi ht htri.isGeodesicSegment₃.reverse hx hza
    exact Set.disjoint_left.mp htri.disjoint₃₁
      ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, hse⟩ hm1

private lemma not_edgePt_vertex {i : I} (hi : i ≠ D.tree.root) {t : ℝ}
    (ht : 0 < t ∧ t < D.edgeLen i) {γ₁ γ₂ γ₃ : ℝ → TreeGluedSpace D}
    {y z : TreeGluedSpace D}
    (htri : IsSimpleGeodesicTriangle γ₁ γ₂ γ₃ (edgePt i hi t ht) y z) : False := by
  rcases below_or_eq_or_above D hi ht y with hyb | hy_eq | hya
  · rcases below_or_eq_or_above D hi ht z with hzb | hz_eq | hza
    · let cap : TreeGluedSpace D → ℝ := fun w ↦ match w with
        | edgePt j _ s _ => @ite _ (j = i) (Classical.propDecidable _) s (D.edgeLen i)
        | piecePt _ _ => D.edgeLen i
      have hcap : ∀ w, IsBelow D i t w → t < cap w ∧ cap w ≤ D.edgeLen i := fun w hw ↦ by
        cases w with
        | piecePt _ _ => exact ⟨ht.2, le_rfl⟩
        | edgePt j hj s hs =>
          dsimp only [cap]; by_cases hji : j = i
          · subst hji; simp only [↓reduceIte]
            rcases hw with ⟨_, hlt⟩ | ⟨hne, _⟩
            · exact ⟨hlt, hs.2.le⟩
            · exact False.elim (hne rfl)
          · simp only [hji, ↓reduceIte]; exact ⟨ht.2, le_rfl⟩
      let t' : ℝ := (t + min (cap y) (cap z)) / 2
      have hcy := hcap y hyb; have hcz := hcap z hzb
      have ht' : 0 < t' ∧ t' < D.edgeLen i :=
        ⟨by dsimp only [t']; linarith [ht.1, lt_min hcy.1 hcz.1],
         by dsimp only [t']; linarith [ht.2, min_le_left (cap y) (cap z), hcy.2]⟩
      have hx_ab : IsAbove D i t' (edgePt i hi t ht) :=
        Or.inl ⟨rfl, by dsimp only [t']; linarith [lt_min hcy.1 hcz.1]⟩
      have hy_bl : IsBelow D i t' y := by
        cases y with
        | piecePt _ _ => exact hyb
        | edgePt j hj s hs =>
          by_cases hji : j = i
          · subst hji; refine Or.inl ⟨rfl, ?_⟩
            have hcs : cap (edgePt j hj s hs) = s := by simp [cap]
            dsimp only [t']; linarith [min_le_left (cap (edgePt j hj s hs)) (cap z)]
          · exact Or.inr ⟨hji, hyb.elim (fun h ↦ absurd h.1 hji) (fun h ↦ h.2)⟩
      exact not_split_triangle D hi ht' htri.reverse hy_bl hx_ab
    · exact htri.ne_zx hz_eq
    · exact not_split_triangle D hi ht htri.rotate hyb hza
  · exact htri.ne_xy hy_eq.symm
  · rcases below_or_eq_or_above D hi ht z with hzb | hz_eq | hza
    · exact not_split_triangle D hi ht htri.rotate.reverse hzb hya
    · exact htri.ne_zx hz_eq
    · let flr : TreeGluedSpace D → ℝ := fun w ↦ match w with
        | edgePt j _ s _ => @ite _ (j = i) (Classical.propDecidable _) s 0
        | piecePt _ _ => 0
      have hflr : ∀ w, IsAbove D i t w → 0 ≤ flr w ∧ flr w < t := fun w hw ↦ by
        cases w with
        | piecePt _ _ => exact ⟨le_rfl, ht.1⟩
        | edgePt j hj s hs =>
          dsimp only [flr]; by_cases hji : j = i
          · subst hji; simp only [↓reduceIte]
            rcases hw with ⟨_, hlt⟩ | hna
            · exact ⟨hs.1.le, hlt⟩
            · exact False.elim (hna (D.tree.isAnc_refl j))
          · simp only [hji, ↓reduceIte]; exact ⟨le_rfl, ht.1⟩
      let t' : ℝ := (max (flr y) (flr z) + t) / 2
      have hfy := hflr y hya; have hfz := hflr z hza
      have ht' : 0 < t' ∧ t' < D.edgeLen i :=
        ⟨by dsimp only [t']; linarith [ht.1, le_max_left (flr y) (flr z), hfy.1],
         by dsimp only [t']; linarith [ht.2, max_lt hfy.2 hfz.2]⟩
      have hx_bl : IsBelow D i t' (edgePt i hi t ht) :=
        Or.inl ⟨rfl, by dsimp only [t']; linarith [max_lt hfy.2 hfz.2]⟩
      have hy_ab : IsAbove D i t' y := by
        cases y with
        | piecePt _ _ => exact hya
        | edgePt j hj s hs =>
          by_cases hji : j = i
          · subst hji; refine Or.inl ⟨rfl, ?_⟩
            have hfs : flr (edgePt j hj s hs) = s := by simp [flr]
            dsimp only [t']; linarith [le_max_left (flr (edgePt j hj s hs)) (flr z)]
          · exact Or.inr (hya.elim (fun h ↦ absurd h.1 hji) id)
      exact not_split_triangle D hi ht' htri hx_bl hy_ab

private lemma mem_range_pieceIncl_of_geodesic {i : I} {a b : D.X i}
    {γ : ℝ → TreeGluedSpace D} (hγ : TauCeti.IsGeodesicSegment γ (piecePt i a) (piecePt i b))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : γ s ∈ range (pieceIncl D i) := by
  have hsum : dist (piecePt (D := D) i a) (γ s) + dist (γ s) (piecePt i b) =
      dist (piecePt (D := D) i a) (piecePt i b) := by
    rw [hγ.dist_source_apply hs, hγ.dist_apply_target hs]; ring
  have hno_sep : ∀ (k : I) (hk : k ≠ D.tree.root) (t : ℝ) (ht : 0 < t ∧ t < D.edgeLen k),
      (IsBelow D k t (γ s) ∧ IsAbove D k t (piecePt i a) ∧ IsAbove D k t (piecePt i b)) ∨
      (IsAbove D k t (γ s) ∧ IsBelow D k t (piecePt i a) ∧ IsBelow D k t (piecePt i b)) →
      False := by
    intro k hk t ht hcases
    set e := edgePt (D := D) k hk t ht
    have h12 : dist (piecePt (D := D) i a) (γ s) = dist (piecePt i a) e + dist e (γ s) ∧
        dist (γ s) (piecePt i b) = dist (γ s) e + dist e (piecePt i b) := by
      rcases hcases with ⟨hwb, haa, hba⟩ | ⟨hwa, hab, hbb⟩
      · refine ⟨?_, dist_eq_add_of_below_above D hk ht hwb hba⟩
        rw [dist_comm (piecePt i a), dist_eq_add_of_below_above D hk ht hwb haa,
          dist_comm (γ s) e, dist_comm e (piecePt i a)]; ring
      · refine ⟨dist_eq_add_of_below_above D hk ht hab hwa, ?_⟩
        rw [dist_comm (γ s), dist_eq_add_of_below_above D hk ht hbb hwa,
          dist_comm (piecePt i b) e, dist_comm e (γ s)]; ring
    have htri := dist_triangle (piecePt (D := D) i a) e (piecePt i b)
    have hzero : dist e (γ s) = 0 :=
      le_antisymm (by rw [dist_comm (γ s) e] at h12; linarith) dist_nonneg
    have heq : γ s = e := (dist_eq_zero.mp hzero).symm
    rcases hcases with ⟨hwb, _, _⟩ | ⟨hwa, _, _⟩
    · rw [heq] at hwb; rcases hwb with ⟨_, hlt⟩ | ⟨hne, _⟩
      · linarith
      · exact hne rfl
    · rw [heq] at hwa; rcases hwa with ⟨_, hlt⟩ | hna
      · linarith
      · exact hna (D.tree.isAnc_refl k)
  cases hw : γ s with
  | piecePt j q =>
    by_cases hji : j = i
    · subst hji; exact ⟨q, rfl⟩
    · exfalso; by_cases hij : D.tree.IsAnc i j
      · have hjne : j ≠ D.tree.root := fun h ↦ hji (by
          have := hij.depth_le; rw [h, D.tree.depth_root] at this
          exact h.trans (D.tree.eq_root_of_depth_zero i (by omega)).symm)
        have hnj : ¬ D.tree.IsAnc j i := fun h ↦ hji (D.tree.isAnc_antisymm h hij)
        exact hno_sep j hjne (D.edgeLen j / 2) ⟨half_pos (D.edgeLen_pos j hjne),
          half_lt_self (D.edgeLen_pos j hjne)⟩
          (Or.inl ⟨by rw [hw]; exact D.tree.isAnc_refl j, hnj, hnj⟩)
      · have hine : i ≠ D.tree.root := fun h ↦ hij (h ▸ D.tree.isAnc_root j)
        exact hno_sep i hine (D.edgeLen i / 2) ⟨half_pos (D.edgeLen_pos i hine),
          half_lt_self (D.edgeLen_pos i hine)⟩
          (Or.inr ⟨by rw [hw]; exact hij, D.tree.isAnc_refl i, D.tree.isAnc_refl i⟩)
  | edgePt k hk t ht =>
    exfalso; by_cases hki : D.tree.IsAnc k i
    · have ht' : 0 < (t + D.edgeLen k) / 2 ∧ (t + D.edgeLen k) / 2 < D.edgeLen k :=
        ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩
      exact hno_sep k hk ((t + D.edgeLen k) / 2) ht'
        (Or.inr ⟨by rw [hw]; exact Or.inl ⟨rfl, by linarith [ht.2]⟩, hki, hki⟩)
    · have ht' : 0 < t / 2 ∧ t / 2 < D.edgeLen k := ⟨half_pos ht.1, by linarith [ht.1, ht.2]⟩
      exact hno_sep k hk (t / 2) ht'
        (Or.inl ⟨by rw [hw]; exact Or.inl ⟨rfl, half_lt_self ht.1⟩, hki, hki⟩)

/-- If every piece `D.X i` is a geodesic space, then `Metric.TreeGluedSpace D` is tree-graded
with respect to the family of piece images `Set.range (pieceIncl D i)`. -/
theorem isTreeGradedSpace [∀ i, TauCeti.IsGeodesicSpace (D.X i)] :
    IsTreeGradedSpace (TreeGluedSpace D) (fun i ↦ range (pieceIncl D i)) := by
  refine ⟨⟨isGeodesicSpace D, fun i ↦ ⟨isClosed_range_pieceIncl D i,
      ⟨pieceIncl D i (D.attachChild i), ⟨D.attachChild i, rfl⟩⟩, ?_⟩⟩,
    fun i j hij ↦ (disjoint_range_pieceIncl D hij).inter_eq ▸ Set.subsingleton_empty,
    fun γ₁ γ₂ γ₃ x y z htri ↦ ?_⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment a b
    exact ⟨pieceIncl D i ∘ γ, hγ.comp_isometry (isometry_pieceIncl D i), fun t _ ↦ ⟨γ t, rfl⟩⟩
  · have hnot_e : ∀ p, (p = x ∨ p = y ∨ p = z) → ∃ i a, p = piecePt i a := by
      intro p hp
      cases p with
      | piecePt i a => exact ⟨i, a, rfl⟩
      | edgePt i hi t ht =>
        exfalso; rcases hp with rfl | rfl | rfl
        · exact not_edgePt_vertex D hi ht htri
        · exact not_edgePt_vertex D hi ht htri.rotate
        · exact not_edgePt_vertex D hi ht htri.rotate.rotate
    obtain ⟨i₁, a₁, hx⟩ := hnot_e x (Or.inl rfl)
    obtain ⟨i₂, a₂, hy⟩ := hnot_e y (Or.inr (Or.inl rfl))
    obtain ⟨i₃, a₃, hz⟩ := hnot_e z (Or.inr (Or.inr rfl))
    subst hx; subst hy; subst hz
    have hsame_idx : ∀ {j₁ j₂ : I} {b₁ : D.X j₁} {b₂ : D.X j₂} {w : TreeGluedSpace D}
        {δ₁ δ₂ δ₃ : ℝ → TreeGluedSpace D},
        IsSimpleGeodesicTriangle δ₁ δ₂ δ₃ (piecePt j₁ b₁) (piecePt j₂ b₂) w → j₁ = j₂ := by
      intro j₁ j₂ b₁ b₂ w δ₁ δ₂ δ₃ ht'
      by_contra hne
      by_cases h12 : D.tree.IsAnc j₁ j₂
      · have hj₂ : j₂ ≠ D.tree.root := fun h ↦ hne (by
          have := h12.depth_le; rw [h, D.tree.depth_root] at this
          exact (D.tree.eq_root_of_depth_zero j₁ (by omega)).trans h.symm)
        have hn21 : ¬ D.tree.IsAnc j₂ j₁ := fun h ↦ hne (D.tree.isAnc_antisymm h12 h)
        exact not_split_triangle D hj₂ ⟨half_pos (D.edgeLen_pos j₂ hj₂),
          half_lt_self (D.edgeLen_pos j₂ hj₂)⟩ ht'.reverse (D.tree.isAnc_refl j₂) hn21
      · have hj₁ : j₁ ≠ D.tree.root := fun h ↦ h12 (h ▸ D.tree.isAnc_root j₂)
        exact not_split_triangle D hj₁ ⟨half_pos (D.edgeLen_pos j₁ hj₁),
          half_lt_self (D.edgeLen_pos j₁ hj₁)⟩ ht' (D.tree.isAnc_refl j₁) h12
    have h12 : i₁ = i₂ := hsame_idx htri; subst h12
    have h23 : i₁ = i₃ := hsame_idx htri.rotate; subst h23
    refine ⟨i₁, fun p hp ↦ ?_⟩
    rcases hp with (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩
    · exact mem_range_pieceIncl_of_geodesic D htri.isGeodesicSegment₁ hs
    · exact mem_range_pieceIncl_of_geodesic D htri.isGeodesicSegment₂ hs
    · exact mem_range_pieceIncl_of_geodesic D htri.isGeodesicSegment₃ hs

end TreeGluedSpace

end Metric
