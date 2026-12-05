module

public import PaperLib.Geometry.EuclideanConeSurface.ConvexPolyhedral

import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Metric Geometry, Nonnegative Curvature, and Topology of Planar Convex Body Doubles

This module establishes the global metric, curvature, and topological properties of the metric
double `PolyhedralSurface.PlanarBodyDouble K₂` obtained by gluing two isometric copies of a
compact planar convex body $K_2 \subset \mathbb{R}^2$ along its boundary $\partial K_2$, under
standard Lean axioms:

1. **Compactness (`PolyhedralSurface.PlanarBodyDouble.compactSpace`)**:
   - `PlanarBodyDouble K₂` is covered by the isometric images of two compact sheets and is
     therefore compact.
2. **Geodesic structure (`PolyhedralSurface.PlanarBodyDouble.isGeodesicSpace`)**:
   - Convexity makes $K_2$ a geodesic space and compactness of $\partial K_2$ gives properness of
     the seam, so `PaperLib.Metric.MetricGlue.isGeodesicSpace_of_properSpace` yields a geodesic
     metric.
3. **Nonnegative Alexandrov curvature (`PolyhedralSurface.PlanarBodyDouble.isCBBZeroSpace`,
   `PolyhedralSurface.PlanarBodyDouble.isAlexandrovZero`)**:
   - Using supporting-line reflections across seam-minimizing boundary points, we verify the
     reverse CN midpoint inequality globally on `PlanarBodyDouble K₂` and deduce
     `Metric.IsAlexandrovSpace 0 (PlanarBodyDouble K₂)`.
4. **Spherical topology (`PolyhedralSurface.PlanarBodyDouble.homeomorphSphere`)**:
   - Radial gauge rescaling identifies $K_2$ with the closed unit disk $\overline{B}(0, 1) \subset
     \mathbb{R}^2$ preserving $\partial K_2$, and hemisphere lifting produces a homeomorphism
     `PlanarBodyDouble K₂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`.

## Main declarations

- `PolyhedralSurface.PlanarBodyDouble.instMetricSpace`
- `PolyhedralSurface.PlanarBodyDouble.compactSpace`
- `PolyhedralSurface.PlanarBodyDouble.isGeodesicSpace`
- `PolyhedralSurface.PlanarBodyDouble.isCBBZeroSpace`
- `PolyhedralSurface.PlanarBodyDouble.isAlexandrovZero`
- `PolyhedralSurface.PlanarBodyDouble.homeomorphSphere`
-/

public section

open Set Metric Topology
open scoped RealInnerProductSpace

namespace PolyhedralSurface.PlanarBodyDouble

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Compactness and Geodesic Structure -/

/-- Metric space structure on `PlanarBodyDouble K₂`, induced by completeness of the closed
boundary seam `frontier K₂`. -/
noncomputable scoped instance instMetricSpace (K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    [Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))] :
    MetricSpace (PlanarBodyDouble K₂) :=
  have : CompleteSpace (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isClosed_frontier.completeSpace_coe
  PaperLib.Metric.MetricGlue.instMetricSpace (isometry_frontierToBody K₂)
    (isometry_frontierToBody K₂)

/-- The metric double of a planar convex body with nonempty boundary is compact. -/
theorem compactSpace (K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    [Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))] :
    CompactSpace (PlanarBodyDouble K₂) := by
  have : CompactSpace (K₂ : Set E2) := isCompact_iff_compactSpace.mp K₂.isCompact
  refine ⟨?_⟩
  have huniv : (Set.univ : Set (PlanarBodyDouble K₂)) =
      Set.range (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂)) ∪
      Set.range (PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂)) := by
    ext p
    simp only [Set.mem_univ, Set.mem_union, Set.mem_range, true_iff]
    induction p using PaperLib.Metric.MetricGlue.ind with
    | hl x => exact Or.inl ⟨x, rfl⟩
    | hr y => exact Or.inr ⟨y, rfl⟩
  rw [huniv]
  exact (isCompact_range (PaperLib.Metric.MetricGlue.isometry_inl _ _).continuous).union
    (isCompact_range (PaperLib.Metric.MetricGlue.isometry_inr _ _).continuous)

private lemma isGeodesicSpace_convexBody (K₂ : ConvexBody E2) :
    TauCeti.IsGeodesicSpace (K₂ : Set E2) where
  exists_isGeodesicSegment x y := by
    classical
    refine ⟨fun t ↦ if ht : t ∈ Icc (0 : ℝ) 1 then
      ⟨AffineMap.lineMap x.1 y.1 t, K₂.convex.lineMap_mem x.2 y.2 ht⟩ else x,
      by simp [left_mem_Icc.2 zero_le_one],
      by simp [right_mem_Icc.2 zero_le_one], fun s hs t ht ↦ ?_⟩
    simp only [hs, ht, dite_true, Subtype.dist_eq, dist_eq_norm]
    have hdiff : AffineMap.lineMap x.1 y.1 s - AffineMap.lineMap x.1 y.1 t =
        (s - t) • (y.1 - x.1) := by
      simp only [AffineMap.lineMap_apply_module]
      module
    rw [hdiff, norm_smul, Real.norm_eq_abs, norm_sub_rev]

/-- The metric double of a planar convex body with nonempty boundary is a geodesic metric space. -/
theorem isGeodesicSpace (K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    [Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))] :
    TauCeti.IsGeodesicSpace (PlanarBodyDouble K₂) := by
  have hfr_compact : IsCompact (frontier (K₂ : Set E2)) :=
    K₂.isCompact.of_isClosed_subset isClosed_frontier K₂.isClosed.frontier_subset
  have : CompactSpace (frontier (K₂ : Set E2)) := isCompact_iff_compactSpace.mp hfr_compact
  have : ProperSpace (frontier (K₂ : Set E2)) := inferInstance
  have : TauCeti.IsGeodesicSpace (K₂ : Set E2) := isGeodesicSpace_convexBody K₂
  exact PaperLib.Metric.MetricGlue.isGeodesicSpace_of_properSpace
    (isometry_frontierToBody K₂) (isometry_frontierToBody K₂)

/-! ### 2. Seam Identification and Euclidean Helpers -/

private lemma norm_sq_e2 (u : E2) : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma inner_e2 (u v : E2) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

private lemma inl_eq_inr_of_mem_frontier (K₂ : ConvexBody E2) {x : (K₂ : Set E2)}
    (hx : x.1 ∈ frontier (K₂ : Set E2)) :
    PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂) (isometry_frontierToBody K₂) x =
      PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂) x := by
  let a : frontier (K₂ : Set E2) := ⟨x.1, hx⟩
  have ha : frontierToBody K₂ a = x := Subtype.ext (coe_frontierToBody K₂ a)
  rw [← ha]
  exact PaperLib.Metric.MetricGlue.inl_map_eq_inr_map
    (isometry_frontierToBody K₂) (isometry_frontierToBody K₂) a

private lemma seamDist_le_of_mem_frontier (K₂ : ConvexBody E2) (x y : (K₂ : Set E2))
    {w : E2} (hw : w ∈ frontier (K₂ : Set E2)) :
    PaperLib.Metric.MetricGlue.seamDist (frontierToBody K₂) (frontierToBody K₂) x y ≤
      ‖x.1 - w‖ + ‖w - y.1‖ := by
  have hle := PaperLib.Metric.MetricGlue.seamDist_le (i₁ := frontierToBody K₂) (i₂ :=
    frontierToBody K₂)
    x y ⟨w, hw⟩
  simpa only [Subtype.dist_eq, dist_eq_norm, coe_frontierToBody] using hle

private lemma exists_frontier_minimizer (K₂ : ConvexBody E2)
    [Nonempty (frontier (K₂ : Set E2))] (x y : (K₂ : Set E2)) :
    ∃ w ∈ frontier (K₂ : Set E2),
      ‖x.1 - w‖ + ‖w - y.1‖ =
        PaperLib.Metric.MetricGlue.seamDist (frontierToBody K₂) (frontierToBody K₂) x y ∧
      ∀ u ∈ frontier (K₂ : Set E2), ‖x.1 - w‖ + ‖w - y.1‖ ≤ ‖x.1 - u‖ + ‖u - y.1‖ := by
  have hfr_compact : IsCompact (frontier (K₂ : Set E2)) :=
    K₂.isCompact.of_isClosed_subset isClosed_frontier K₂.isClosed.frontier_subset
  have : CompactSpace (frontier (K₂ : Set E2)) := isCompact_iff_compactSpace.mp hfr_compact
  have : ProperSpace (frontier (K₂ : Set E2)) := inferInstance
  obtain ⟨a, ha⟩ := PaperLib.Metric.MetricGlue.exists_seamMinimizer_of_properSpace
    (isometry_frontierToBody K₂) (isometry_frontierToBody K₂) x y
  have ha' : ‖x.1 - a.1‖ + ‖a.1 - y.1‖ =
      PaperLib.Metric.MetricGlue.seamDist (frontierToBody K₂) (frontierToBody K₂) x y := by
    simpa only [Subtype.dist_eq, dist_eq_norm, coe_frontierToBody] using ha
  refine ⟨a.1, a.2, ha', fun u hu ↦ ?_⟩
  rw [ha']
  exact seamDist_le_of_mem_frontier K₂ x y hu

/-! ### 3. Supporting-Line Reflection and Euclidean Comparison Lemmas -/

private noncomputable def reflectLine (w u p : E2) : E2 :=
  p - (2 * ⟪p - w, u⟫) • u

private lemma reflectLine_self (w u : E2) : reflectLine w u w = w := by
  simp [reflectLine]

private lemma norm_reflectLine_sub_reflectLine {w u : E2} (hu : ‖u‖ = 1) (p q : E2) :
    ‖reflectLine w u p - reflectLine w u q‖ = ‖p - q‖ := by
  have hdiff : reflectLine w u p - reflectLine w u q =
      (p - q) - (2 * ⟪p - q, u⟫) • u := by
    simp only [reflectLine]
    have h1 : ⟪p - w, u⟫ - ⟪q - w, u⟫ = ⟪p - q, u⟫ := by
      rw [← inner_sub_left, sub_sub_sub_cancel_right]
    rw [← h1]
    module
  have hsq : ‖reflectLine w u p - reflectLine w u q‖ ^ 2 = ‖p - q‖ ^ 2 := by
    rw [hdiff, norm_sub_sq_real, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs,
      inner_smul_right]
    ring
  nlinarith [norm_nonneg (reflectLine w u p - reflectLine w u q), norm_nonneg (p - q)]

private lemma inner_reflectLine_sub {w u : E2} (hu : ‖u‖ = 1) (p : E2) :
    ⟪reflectLine w u p - w, u⟫ = -⟪p - w, u⟫ := by
  simp only [reflectLine, sub_right_comm p _ w, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hu]
  ring

private lemma norm_reflectLine_sub_self {w u : E2} (hu : ‖u‖ = 1) (p : E2) :
    ‖reflectLine w u p - w‖ = ‖p - w‖ := by
  have h := norm_reflectLine_sub_reflectLine (w := w) hu p w
  rw [reflectLine_self] at h
  exact h

private lemma norm_sub_le_norm_sub_reflectLine {w u p q : E2} (hu : ‖u‖ = 1)
    (hp : ⟪p - w, u⟫ ≤ 0) (hq : ⟪q - w, u⟫ ≤ 0) :
    ‖p - q‖ ≤ ‖p - reflectLine w u q‖ := by
  have hnorm_q : ‖reflectLine w u q - w‖ = ‖q - w‖ := norm_reflectLine_sub_self hu q
  have hdiff : ‖p - reflectLine w u q‖ ^ 2 - ‖p - q‖ ^ 2 =
      4 * ⟪p - w, u⟫ * ⟪q - w, u⟫ := by
    have h1 : p - reflectLine w u q = (p - w) - (reflectLine w u q - w) := by abel
    have h2 : p - q = (p - w) - (q - w) := by abel
    rw [h1, h2, norm_sub_sq_real (p - w) (reflectLine w u q - w),
      norm_sub_sq_real (p - w) (q - w), hnorm_q]
    have h3 : (q - w) - (reflectLine w u q - w) = (2 * ⟪q - w, u⟫) • u := by
      simp only [reflectLine]; abel
    have h4 : ⟪p - w, q - w⟫ - ⟪p - w, reflectLine w u q - w⟫ =
        2 * ⟪q - w, u⟫ * ⟪p - w, u⟫ := by
      rw [← inner_sub_right, h3, inner_smul_right]
    linarith
  have hnn : 0 ≤ 4 * ⟪p - w, u⟫ * ⟪q - w, u⟫ := by nlinarith
  nlinarith [norm_nonneg (p - q), norm_nonneg (p - reflectLine w u q)]

private lemma weighted_euclidean_sq (p a b : E2) (t : ℝ) :
    ‖p - ((1 - t) • a + t • b)‖ ^ 2 =
      (1 - t) * ‖p - a‖ ^ 2 + t * ‖p - b‖ ^ 2 - t * (1 - t) * ‖a - b‖ ^ 2 := by
  have h1 : p - ((1 - t) • a + t • b) = (1 - t) • (p - a) + t • (p - b) := by
    rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, sub_add_cancel, one_smul]
  rw [h1, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, inner_smul_right]
  have h2 : 2 * ⟪p - a, p - b⟫ = ‖p - a‖ ^ 2 + ‖p - b‖ ^ 2 - ‖a - b‖ ^ 2 := by
    have := norm_sub_sq_real (p - a) (p - b)
    rw [show (p - a) - (p - b) = b - a by abel, norm_sub_rev] at this
    linarith
  have h3 : 2 * ((1 - t) * (t * ⟪p - a, p - b⟫)) =
      t * (1 - t) * (2 * ⟪p - a, p - b⟫) := by ring
  rw [h3, h2]
  ring

private lemma eq_combo_of_norm_add_eq {a b m : E2} (hab : a ≠ b)
    (heq : ‖a - m‖ + ‖m - b‖ = ‖a - b‖) :
    m = (1 - ‖a - m‖ / ‖a - b‖) • a + (‖a - m‖ / ‖a - b‖) • b := by
  have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  set t := ‖a - m‖ / ‖a - b‖
  have hm1 : ‖m - a‖ = t * ‖a - b‖ := by
    rw [norm_sub_rev]; simp only [t]; field_simp [hpos.ne']
  have hm2 : ‖m - b‖ = (1 - t) * ‖a - b‖ := by
    have : ‖m - b‖ = ‖a - b‖ - ‖a - m‖ := by linarith
    rw [this]; simp only [t]; field_simp [hpos.ne']
  have hsq := weighted_euclidean_sq m a b t
  rw [hm1, hm2] at hsq
  have h0 : ‖m - ((1 - t) • a + t • b)‖ ^ 2 = 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (m - ((1 - t) • a + t • b))]))

private lemma combo_mem_interior_of_mem_interior_left (K₂ : ConvexBody E2) {a b : E2}
    (ha : a ∈ interior (K₂ : Set E2)) (hb : b ∈ (K₂ : Set E2)) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) :
    (1 - t) • a + t • b ∈ interior (K₂ : Set E2) := by
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds ha)
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  refine mem_interior.mpr ⟨Metric.ball ((1 - t) • a + t • b) ((1 - t) * r), ?_,
    Metric.isOpen_ball, Metric.mem_ball_self (mul_pos h1t hr_pos)⟩
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  let z : E2 := a + (1 - t)⁻¹ • (y - ((1 - t) • a + t • b))
  have hz_ball : z ∈ Metric.ball a r := by
    rw [Metric.mem_ball, dist_eq_norm, show z - a = (1 - t)⁻¹ • (y - ((1 - t) • a + t • b)) by
      simp [z], norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1t.le)]
    exact (inv_mul_lt_iff₀ h1t).mpr hy
  have hy_eq : y = (1 - t) • z + t • b := by
    simp only [z, smul_add, smul_smul, mul_inv_cancel₀ h1t.ne', one_smul]
    abel
  rw [hy_eq]
  exact K₂.convex (interior_subset (hball hz_ball)) hb h1t.le ht0 (sub_add_cancel 1 t)

private lemma combo_mem_interior_of_mem_interior_right (K₂ : ConvexBody E2) {a b : E2}
    (ha : a ∈ (K₂ : Set E2)) (hb : b ∈ interior (K₂ : Set E2)) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 1) :
    (1 - t) • a + t • b ∈ interior (K₂ : Set E2) := by
  have h := combo_mem_interior_of_mem_interior_left K₂ hb ha (sub_nonneg.mpr ht1) (by linarith)
  simpa only [sub_sub_cancel, add_comm] using h

private lemma exists_frontier_on_segment_of_notMem (K₂ : ConvexBody E2) {x y : E2}
    (hx : x ∈ (K₂ : Set E2)) (hy : y ∉ (K₂ : Set E2)) :
    ∃ t ∈ Ico (0 : ℝ) 1, (1 - t) • x + t • y ∈ frontier (K₂ : Set E2) := by
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | (1 - t) • x + t • y ∈ (K₂ : Set E2)}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simpa using hx⟩
  have hS_ne : S.Nonempty := ⟨0, h0S⟩
  have hS_bdd : BddAbove S := ⟨1, fun t ht ↦ ht.1.2⟩
  set t₀ := sSup S
  have ht₀_0 : 0 ≤ t₀ := le_csSup hS_bdd h0S
  have ht₀_1 : t₀ ≤ 1 := csSup_le hS_ne fun t ht ↦ ht.1.2
  have hmem_cl : (1 - t₀) • x + t₀ • y ∈ closure (K₂ : Set E2) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hxy : x = y
    · exact absurd (hxy ▸ hx) hy
    have hxy_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
    obtain ⟨t, htS, hlt⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self t₀ (div_pos hε hxy_pos))
    refine ⟨(1 - t) • x + t • y, htS.2, ?_⟩
    have hle : t ≤ t₀ := le_csSup hS_bdd htS
    rw [dist_eq_norm,
      show ((1 - t₀) • x + t₀ • y) - ((1 - t) • x + t • y) = (t₀ - t) • (y - x) by module,
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hle)]
    exact (lt_div_iff₀ hxy_pos).mp (by linarith)
  have hmem_K : (1 - t₀) • x + t₀ • y ∈ (K₂ : Set E2) := K₂.isClosed.closure_eq ▸ hmem_cl
  have ht₀_lt : t₀ < 1 := by
    rcases lt_or_eq_of_le ht₀_1 with hlt | h1
    · exact hlt
    · rw [h1] at hmem_K
      simp only [sub_self, zero_smul, one_smul, zero_add] at hmem_K
      exact absurd hmem_K hy
  have hnot_int : (1 - t₀) • x + t₀ • y ∉ interior (K₂ : Set E2) := by
    intro hint
    obtain ⟨δ, hδ_pos, hδball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
    have hxy_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hy (h ▸ hx))
    set η := min ((1 - t₀) / 2) (δ / (2 * ‖y - x‖))
    have hη_pos : 0 < η := lt_min (by linarith) (by positivity)
    have ht₁S : t₀ + η ∈ S := by
      refine ⟨⟨by linarith, by linarith [min_le_left ((1 - t₀) / 2) (δ / (2 * ‖y - x‖))]⟩,
        interior_subset (hδball ?_)⟩
      rw [Metric.mem_ball, dist_eq_norm,
        show ((1 - (t₀ + η)) • x + (t₀ + η) • y) - ((1 - t₀) • x + t₀ • y) = η • (y - x) by module,
        norm_smul, Real.norm_of_nonneg hη_pos.le]
      have hη_le : η ≤ δ / (2 * ‖y - x‖) := min_le_right _ _
      have hmul : η * ‖y - x‖ ≤ δ / 2 := by
        calc η * ‖y - x‖ ≤ (δ / (2 * ‖y - x‖)) * ‖y - x‖ :=
              mul_le_mul_of_nonneg_right hη_le hxy_pos.le
          _ = δ / 2 := by field_simp [hxy_pos.ne']
      linarith
    have hle : t₀ + η ≤ t₀ := le_csSup hS_bdd ht₁S
    linarith
  exact ⟨t₀, ⟨ht₀_0, ht₀_lt⟩, ⟨hmem_cl, hnot_int⟩⟩

private lemma seamDist_le_norm_sub_reflectLine (K₂ : ConvexBody E2)
    {w u : E2} (hu : ‖u‖ = 1)
    (hsupp_int : ∀ x ∈ interior (K₂ : Set E2), ⟪x - w, u⟫ < 0)
    (hsupp : ∀ x ∈ (K₂ : Set E2), ⟪x - w, u⟫ ≤ 0)
    (x q : (K₂ : Set E2)) :
    PaperLib.Metric.MetricGlue.seamDist (frontierToBody K₂) (frontierToBody K₂) x q ≤
      ‖x.1 - reflectLine w u q.1‖ := by
  rcases (hsupp q.1 q.2).eq_or_lt with hq0 | hq_lt
  · have hq_fr : q.1 ∈ frontier (K₂ : Set E2) :=
      ⟨subset_closure q.2, fun hqi ↦ (hsupp_int q.1 hqi).ne hq0⟩
    have href : reflectLine w u q.1 = q.1 := by simp [reflectLine, hq0]
    rw [href]
    simpa only [sub_self, norm_zero, add_zero] using
      seamDist_le_of_mem_frontier K₂ x q hq_fr
  · have href_not_K : reflectLine w u q.1 ∉ (K₂ : Set E2) := by
      intro hmem
      have h1 := hsupp (reflectLine w u q.1) hmem
      rw [inner_reflectLine_sub hu] at h1
      linarith
    obtain ⟨t, ht, hfr⟩ := exists_frontier_on_segment_of_notMem K₂ x.2 href_not_K
    set wx := (1 - t) • x.1 + t • reflectLine w u q.1
    have hwx_K : wx ∈ (K₂ : Set E2) := K₂.isClosed.frontier_subset hfr
    have h1 := seamDist_le_of_mem_frontier K₂ x q hfr
    have h2 : ‖wx - q.1‖ ≤ ‖wx - reflectLine w u q.1‖ :=
      norm_sub_le_norm_sub_reflectLine hu (hsupp wx hwx_K) hq_lt.le
    have h3 : ‖x.1 - wx‖ + ‖wx - reflectLine w u q.1‖ = ‖x.1 - reflectLine w u q.1‖ := by
      have hx_wx : x.1 - wx = t • (x.1 - reflectLine w u q.1) := by simp only [wx]; module
      have hwx_q : wx - reflectLine w u q.1 = (1 - t) • (x.1 - reflectLine w u q.1) := by
        simp only [wx]; module
      rw [hx_wx, hwx_q, norm_smul, norm_smul, Real.norm_of_nonneg ht.1,
        Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le)]
      ring
    linarith

private lemma sublevel_subset_interior (K₂ : ConvexBody E2) {a b w : E2}
    (ha : a ∈ interior (K₂ : Set E2))
    (hmin : ∀ u ∈ frontier (K₂ : Set E2), ‖a - w‖ + ‖w - b‖ ≤ ‖a - u‖ + ‖u - b‖)
    (hlt_ab : ‖a - b‖ < ‖a - w‖ + ‖w - b‖) :
    {z : E2 | ‖a - z‖ + ‖z - b‖ < ‖a - w‖ + ‖w - b‖} ⊆ interior (K₂ : Set E2) := by
  intro z hz
  by_contra hz_not
  have hz_conv : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖a - ((1 - t) • a + t • z)‖ + ‖((1 - t) • a + t • z) - b‖ < ‖a - w‖ + ‖w - b‖ := by
    intro t ht
    have h1 : ‖a - ((1 - t) • a + t • z)‖ ≤ (1 - t) * ‖a - a‖ + t * ‖a - z‖ := by
      have : a - ((1 - t) • a + t • z) = (1 - t) • (a - a) + t • (a - z) := by module
      rw [this]
      exact (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
          Real.norm_of_nonneg ht.1])
    have h2 : ‖((1 - t) • a + t • z) - b‖ ≤ (1 - t) * ‖a - b‖ + t * ‖z - b‖ := by
      have : ((1 - t) • a + t • z) - b = (1 - t) • (a - b) + t • (z - b) := by module
      rw [this]
      exact (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
          Real.norm_of_nonneg ht.1])
    have h3 : ‖a - a‖ + ‖a - b‖ < ‖a - w‖ + ‖w - b‖ := by simpa using hlt_ab
    have h4 : ‖a - z‖ + ‖z - b‖ < ‖a - w‖ + ‖w - b‖ := hz
    have h5 : (1 - t) * (‖a - a‖ + ‖a - b‖) + t * (‖a - z‖ + ‖z - b‖) <
        (1 - t) * (‖a - w‖ + ‖w - b‖) + t * (‖a - w‖ + ‖w - b‖) := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp only [sub_zero, one_mul, zero_mul, add_zero]; exact h3
      · have h5a : (1 - t) * (‖a - a‖ + ‖a - b‖) ≤ (1 - t) * (‖a - w‖ + ‖w - b‖) :=
          mul_le_mul_of_nonneg_left h3.le (sub_nonneg.mpr ht.2)
        have h5b : t * (‖a - z‖ + ‖z - b‖) < t * (‖a - w‖ + ‖w - b‖) :=
          mul_lt_mul_of_pos_left h4 ht_pos
        linarith
    linarith
  by_cases hzK : z ∈ (K₂ : Set E2)
  · have hzfr : z ∈ frontier (K₂ : Set E2) := ⟨subset_closure hzK, hz_not⟩
    have h1 := hmin z hzfr
    have h2 : ‖a - z‖ + ‖z - b‖ < ‖a - w‖ + ‖w - b‖ := hz
    linarith
  · obtain ⟨t, ht, hfr⟩ := exists_frontier_on_segment_of_notMem K₂ (interior_subset ha) hzK
    have h1 := hmin _ hfr
    have h2 := hz_conv t ⟨ht.1, ht.2.le⟩
    linarith

private lemma supporting_normal_of_halfspace (K₂ : ConvexBody E2) {a w n : E2}
    (ha : a ∈ interior (K₂ : Set E2)) (hw_not_int : w ∉ interior (K₂ : Set E2))
    (hn_ne : n ≠ 0)
    (hhalf : ∀ v : E2, ⟪v, n⟫ < 0 → ∃ t : ℝ, 0 < t ∧ w + t • v ∈ interior (K₂ : Set E2)) :
    (∀ x ∈ interior (K₂ : Set E2), ⟪x - w, ‖n‖⁻¹ • n⟫ < 0) ∧
      (∀ x ∈ (K₂ : Set E2), ⟪x - w, ‖n‖⁻¹ • n⟫ ≤ 0) := by
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point K₂.convex.interior isOpen_interior hw_not_int
  let ν : E2 := (InnerProductSpace.toDual ℝ E2).symm φ
  have hν_int : ∀ x ∈ interior (K₂ : Set E2), ⟪x - w, ν⟫ < 0 := by
    intro x hx
    have h1 := hφ x hx
    have h2 : ∀ y : E2, φ y = ⟪y, ν⟫ := fun y ↦ by
      rw [real_inner_comm]
      exact (InnerProductSpace.toDual_symm_apply (x := y) (y := φ)).symm
    rw [h2 x, h2 w] at h1
    rw [inner_sub_left]
    linarith
  have hν_ne : ν ≠ 0 := by
    intro h0
    have h1 := hν_int a ha
    simp [h0] at h1
  have hhalf_space : ∀ v : E2, ⟪v, n⟫ < 0 → ⟪v, ν⟫ ≤ 0 := by
    intro v hv_neg
    obtain ⟨t, ht_pos, hmem⟩ := hhalf v hv_neg
    have hneg : ⟪(w + t • v) - w, ν⟫ < 0 := hν_int _ hmem
    rw [add_sub_cancel_left, real_inner_smul_left] at hneg
    nlinarith
  let nperp : E2 := WithLp.toLp 2 ![-n 1, n 0]
  have hperp_inner : ⟪nperp, n⟫ = 0 := by
    rw [inner_e2]
    simp only [nperp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hperp_ν : ⟪nperp, ν⟫ = 0 := by
    by_contra hne
    let M : ℝ := (|⟪n, ν⟫| + 1) / ⟪nperp, ν⟫
    have hv_neg : ⟪-n + M • nperp, n⟫ < 0 := by
      rw [inner_add_left, inner_neg_left, real_inner_smul_left, hperp_inner, mul_zero, add_zero,
        real_inner_self_eq_norm_sq]
      nlinarith [sq_pos_of_pos hn_pos]
    have hle := hhalf_space (-n + M • nperp) hv_neg
    rw [inner_add_left, inner_neg_left, real_inner_smul_left] at hle
    have hmul : M * ⟪nperp, ν⟫ = |⟪n, ν⟫| + 1 := by
      simp only [M]; field_simp [hne]
    linarith [le_abs_self (⟪n, ν⟫)]
  have hν_eq : ν = (⟪n, ν⟫ / ‖n‖ ^ 2) • n := by
    ext i
    rw [PiLp.smul_apply, smul_eq_mul]
    have h1 : -n 1 * ν 0 + n 0 * ν 1 = 0 := by
      rw [inner_e2] at hperp_ν
      simpa only [nperp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] using hperp_ν
    have hnsq : ‖n‖ ^ 2 = n 0 ^ 2 + n 1 ^ 2 := norm_sq_e2 n
    have hnν : ⟪n, ν⟫ = n 0 * ν 0 + n 1 * ν 1 := inner_e2 n ν
    have hn2_ne : ‖n‖ ^ 2 ≠ 0 := (sq_pos_of_pos hn_pos).ne'
    fin_cases i
    · change ν 0 = ⟪n, ν⟫ / ‖n‖ ^ 2 * n 0
      field_simp [hn2_ne]; rw [hnsq, hnν]; linear_combination -n 1 * h1
    · change ν 1 = ⟪n, ν⟫ / ‖n‖ ^ 2 * n 1
      field_simp [hn2_ne]; rw [hnsq, hnν]; linear_combination n 0 * h1
  have hc_nonneg : 0 ≤ ⟪n, ν⟫ := by
    have hv_neg : ⟪-n, n⟫ < 0 := by
      rw [inner_neg_left, real_inner_self_eq_norm_sq]; nlinarith [sq_pos_of_pos hn_pos]
    have hle := hhalf_space (-n) hv_neg
    rw [inner_neg_left] at hle
    linarith
  have hc_pos : 0 < ⟪n, ν⟫ / ‖n‖ ^ 2 := by
    rcases hc_nonneg.eq_or_lt with h0 | hpos
    · exfalso
      rw [← h0, zero_div, zero_smul] at hν_eq
      exact hν_ne hν_eq
    · exact div_pos hpos (sq_pos_of_pos hn_pos)
  set u : E2 := ‖n‖⁻¹ • n
  have hsupp_int : ∀ x ∈ interior (K₂ : Set E2), ⟪x - w, u⟫ < 0 := by
    intro x hx
    have h1 := hν_int x hx
    rw [hν_eq, inner_smul_right] at h1
    have h2 : ⟪x - w, n⟫ < 0 := by nlinarith
    simp only [u, inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hn_pos) h2
  have hsupp : ∀ x ∈ (K₂ : Set E2), ⟪x - w, u⟫ ≤ 0 := by
    intro x hx
    by_contra hpos
    push Not at hpos
    have hlt_a : ⟪a - w, u⟫ < 0 := hsupp_int a ha
    have hneg_combo : ∀ t ∈ Ioo (0 : ℝ) 1, ⟪((1 - t) • a + t • x) - w, u⟫ < 0 := fun t ht ↦
      hsupp_int _ (combo_mem_interior_of_mem_interior_left K₂ ha hx ht.1.le ht.2)
    let t₀ : ℝ := 1 - ⟪x - w, u⟫ / (2 * (⟪x - w, u⟫ - ⟪a - w, u⟫))
    have hden : 0 < ⟪x - w, u⟫ - ⟪a - w, u⟫ := by linarith
    have ht₀_mem : t₀ ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · simp only [t₀]
        have : ⟪x - w, u⟫ / (2 * (⟪x - w, u⟫ - ⟪a - w, u⟫)) < 1 := by
          rw [div_lt_one (by linarith)]
          linarith
        linarith
      · simp only [t₀]
        have : 0 < ⟪x - w, u⟫ / (2 * (⟪x - w, u⟫ - ⟪a - w, u⟫)) := by positivity
        linarith
    have hval := hneg_combo t₀ ht₀_mem
    have hlin : ⟪((1 - t₀) • a + t₀ • x) - w, u⟫ =
        (1 - t₀) * ⟪a - w, u⟫ + t₀ * ⟪x - w, u⟫ := by
      rw [show ((1 - t₀) • a + t₀ • x) - w = (1 - t₀) • (a - w) + t₀ • (x - w) by module,
        inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rw [hlin] at hval
    have hcalc : (1 - t₀) * ⟪a - w, u⟫ + t₀ * ⟪x - w, u⟫ = ⟪x - w, u⟫ / 2 := by
      simp only [t₀]; field_simp [hden.ne']; ring
    linarith
  exact ⟨hsupp_int, hsupp⟩

private lemma exists_small_step_in_sublevel {a b w v : E2}
    (hra : 0 < ‖w - a‖) (hrb : 0 < ‖w - b‖)
    (hv_neg : ⟪v, ‖w - a‖⁻¹ • (w - a) + ‖w - b‖⁻¹ • (w - b)⟫ < 0) :
    ∃ t : ℝ, 0 < t ∧ ‖a - (w + t • v)‖ + ‖(w + t • v) - b‖ < ‖a - w‖ + ‖w - b‖ := by
  set ea : E2 := ‖w - a‖⁻¹ • (w - a)
  set eb : E2 := ‖w - b‖⁻¹ • (w - b)
  set ε := -⟪v, ea + eb⟫ / 4
  have hε_pos : 0 < ε := by simp only [ε]; linarith
  have hinner_a : ⟪w - a, v⟫ = ‖w - a‖ * ⟪ea, v⟫ := by
    simp only [ea, real_inner_smul_left]; field_simp [hra.ne']
  have hinner_b : ⟪w - b, v⟫ = ‖w - b‖ * ⟪eb, v⟫ := by
    simp only [eb, real_inner_smul_left]; field_simp [hrb.ne']
  let M : ℝ := max (|⟪ea, v⟫| + ε) (max (|⟪eb, v⟫| + ε) (‖v‖ ^ 2 + 1))
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity)
    ((le_max_right _ _).trans (le_max_right _ _))
  set t := min (min (‖w - a‖ / (2 * M)) (‖w - b‖ / (2 * M)))
    (min (‖w - a‖ * ε / M) (‖w - b‖ * ε / M))
  have ht_pos : 0 < t := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))
  have ht_ra : t * (|⟪ea, v⟫| + ε) < ‖w - a‖ := by
    have h1 : t ≤ ‖w - a‖ / (2 * M) := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : |⟪ea, v⟫| + ε ≤ M := le_max_left _ _
    calc t * (|⟪ea, v⟫| + ε) ≤ (‖w - a‖ / (2 * M)) * M :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = ‖w - a‖ / 2 := by field_simp [hM_pos.ne']
      _ < ‖w - a‖ := half_lt_self hra
  have ht_rb : t * (|⟪eb, v⟫| + ε) < ‖w - b‖ := by
    have h1 : t ≤ ‖w - b‖ / (2 * M) := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : |⟪eb, v⟫| + ε ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    calc t * (|⟪eb, v⟫| + ε) ≤ (‖w - b‖ / (2 * M)) * M :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = ‖w - b‖ / 2 := by field_simp [hM_pos.ne']
      _ < ‖w - b‖ := half_lt_self hrb
  have ht_va : t * ‖v‖ ^ 2 < 2 * ‖w - a‖ * ε := by
    have h1 : t ≤ ‖w - a‖ * ε / M := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : ‖v‖ ^ 2 < M := lt_of_lt_of_le (lt_add_one _)
      ((le_max_right _ _).trans (le_max_right _ _))
    calc t * ‖v‖ ^ 2 ≤ (‖w - a‖ * ε / M) * M :=
          mul_le_mul h1 h2.le (sq_nonneg _) (by positivity)
      _ = ‖w - a‖ * ε := by field_simp [hM_pos.ne']
      _ < 2 * ‖w - a‖ * ε := by nlinarith [mul_pos hra hε_pos]
  have ht_vb : t * ‖v‖ ^ 2 < 2 * ‖w - b‖ * ε := by
    have h1 : t ≤ ‖w - b‖ * ε / M := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : ‖v‖ ^ 2 < M := lt_of_lt_of_le (lt_add_one _)
      ((le_max_right _ _).trans (le_max_right _ _))
    calc t * ‖v‖ ^ 2 ≤ (‖w - b‖ * ε / M) * M :=
          mul_le_mul h1 h2.le (sq_nonneg _) (by positivity)
      _ = ‖w - b‖ * ε := by field_simp [hM_pos.ne']
      _ < 2 * ‖w - b‖ * ε := by nlinarith [mul_pos hrb hε_pos]
  have hpos_a : 0 < ‖w - a‖ + t * (⟪ea, v⟫ + ε) := by
    have : -(⟪ea, v⟫ + ε) ≤ |⟪ea, v⟫| + ε := by linarith [neg_le_abs (⟪ea, v⟫)]
    nlinarith
  have hpos_b : 0 < ‖w - b‖ + t * (⟪eb, v⟫ + ε) := by
    have : -(⟪eb, v⟫ + ε) ≤ |⟪eb, v⟫| + ε := by linarith [neg_le_abs (⟪eb, v⟫)]
    nlinarith
  have hlt_a : ‖a - (w + t • v)‖ < ‖w - a‖ + t * (⟪ea, v⟫ + ε) := by
    have hsq : ‖a - (w + t • v)‖ ^ 2 < (‖w - a‖ + t * (⟪ea, v⟫ + ε)) ^ 2 := by
      rw [norm_sub_rev, show (w + t • v) - a = (w - a) + t • v by abel, norm_add_sq_real,
        norm_smul, Real.norm_of_nonneg ht_pos.le, inner_smul_right, hinner_a]
      nlinarith [sq_nonneg (t * (⟪ea, v⟫ + ε))]
    nlinarith [norm_nonneg (a - (w + t • v))]
  have hlt_b : ‖(w + t • v) - b‖ < ‖w - b‖ + t * (⟪eb, v⟫ + ε) := by
    have hsq : ‖(w + t • v) - b‖ ^ 2 < (‖w - b‖ + t * (⟪eb, v⟫ + ε)) ^ 2 := by
      rw [show (w + t • v) - b = (w - b) + t • v by abel, norm_add_sq_real,
        norm_smul, Real.norm_of_nonneg ht_pos.le, inner_smul_right, hinner_b]
      nlinarith [sq_nonneg (t * (⟪eb, v⟫ + ε))]
    nlinarith [norm_nonneg ((w + t • v) - b)]
  refine ⟨t, ht_pos, ?_⟩
  have hsum_inner : ⟪ea, v⟫ + ⟪eb, v⟫ = ⟪v, ea + eb⟫ :=
    (inner_add_left ea eb v).symm.trans (real_inner_comm v (ea + eb))
  have hε_eq : 2 * ε = -⟪v, ea + eb⟫ / 2 := by simp only [ε]; ring
  rw [norm_sub_rev a w]
  nlinarith

/-- Key supporting-line reflection lemma at a seam-minimizing boundary point `w` for two interior
points `a, b ∈ interior K₂`. -/
private lemma exists_supporting_reflection (K₂ : ConvexBody E2) {a b w : E2}
    (ha : a ∈ interior (K₂ : Set E2)) (hb : b ∈ interior (K₂ : Set E2))
    (hw : w ∈ frontier (K₂ : Set E2))
    (hmin : ∀ u ∈ frontier (K₂ : Set E2), ‖a - w‖ + ‖w - b‖ ≤ ‖a - u‖ + ‖u - b‖) :
    ∃ u : E2, ‖u‖ = 1 ∧
      (∀ x ∈ interior (K₂ : Set E2), ⟪x - w, u⟫ < 0) ∧
      (∀ x ∈ (K₂ : Set E2), ⟪x - w, u⟫ ≤ 0) ∧
      ‖a - reflectLine w u b‖ = ‖a - w‖ + ‖w - b‖ ∧
      w = (1 - ‖a - w‖ / (‖a - w‖ + ‖w - b‖)) • a +
        (‖a - w‖ / (‖a - w‖ + ‖w - b‖)) • reflectLine w u b := by
  have hw_not_int : w ∉ interior (K₂ : Set E2) := hw.2
  have hra : 0 < ‖w - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hw_not_int (h ▸ ha)))
  have hrb : 0 < ‖w - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hw_not_int (h ▸ hb)))
  set ea : E2 := ‖w - a‖⁻¹ • (w - a)
  set eb : E2 := ‖w - b‖⁻¹ • (w - b)
  have hea_norm : ‖ea‖ = 1 := by
    simp only [ea, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hra.le), inv_mul_cancel₀ hra.ne']
  have heb_norm : ‖eb‖ = 1 := by
    simp only [eb, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrb.le), inv_mul_cancel₀ hrb.ne']
  set n : E2 := ea + eb
  have hn_ne : n ≠ 0 := by
    intro h0
    have heb_eq : eb = -ea := eq_neg_of_add_eq_zero_right h0
    have hwb_eq : w - b = -(‖w - b‖ / ‖w - a‖) • (w - a) := by
      calc w - b = ‖w - b‖ • eb := by
            simp only [eb, smul_smul, mul_inv_cancel₀ hrb.ne', one_smul]
        _ = ‖w - b‖ • (-ea) := by rw [heb_eq]
        _ = -(‖w - b‖ / ‖w - a‖) • (w - a) := by
            simp only [ea, smul_neg, smul_smul, div_eq_mul_inv, neg_smul]
    have hsum_pos : 0 < ‖w - a‖ + ‖w - b‖ := by linarith
    have hw_combo : w = (‖w - b‖ / (‖w - a‖ + ‖w - b‖)) • a +
        (‖w - a‖ / (‖w - a‖ + ‖w - b‖)) • b := by
      have hmul : (‖w - a‖ + ‖w - b‖) • w = ‖w - b‖ • a + ‖w - a‖ • b := by
        have h1 : ‖w - a‖ • (w - b) = -(‖w - b‖ • (w - a)) := by
          conv_lhs => rw [hwb_eq]
          rw [smul_smul, mul_neg, mul_div_cancel₀ _ hra.ne', neg_smul]
        have h2 : ‖w - a‖ • (w - b) + ‖w - b‖ • (w - a) = 0 := by rw [h1, neg_add_cancel]
        have h3 : (‖w - a‖ + ‖w - b‖) • w - (‖w - b‖ • a + ‖w - a‖ • b) = 0 := by
          calc (‖w - a‖ + ‖w - b‖) • w - (‖w - b‖ • a + ‖w - a‖ • b)
              = ‖w - a‖ • (w - b) + ‖w - b‖ • (w - a) := by module
            _ = 0 := h2
        exact sub_eq_zero.mp h3
      calc w = (‖w - a‖ + ‖w - b‖)⁻¹ • ((‖w - a‖ + ‖w - b‖) • w) := by
            rw [smul_smul, inv_mul_cancel₀ hsum_pos.ne', one_smul]
        _ = (‖w - a‖ + ‖w - b‖)⁻¹ • (‖w - b‖ • a + ‖w - a‖ • b) := by rw [hmul]
        _ = (‖w - b‖ / (‖w - a‖ + ‖w - b‖)) • a + (‖w - a‖ / (‖w - a‖ + ‖w - b‖)) • b := by
            simp only [smul_add, smul_smul, div_eq_inv_mul]
    exact hw_not_int (hw_combo ▸ K₂.convex.interior ha hb (by positivity) (by positivity)
      (by rw [← add_div, add_comm, div_self hsum_pos.ne']))
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne
  have hlt_ab : ‖a - b‖ < ‖a - w‖ + ‖w - b‖ := by
    have hsq_lt : ‖a - b‖ ^ 2 < (‖a - w‖ + ‖w - b‖) ^ 2 := by
      have h1 : a - b = (w - b) - (w - a) := by abel
      rw [h1, norm_sub_sq_real, norm_sub_rev a w]
      have hinner_ea_eb : ⟪w - b, w - a⟫ = ‖w - b‖ * ‖w - a‖ * ⟪eb, ea⟫ := by
        simp only [eb, ea, real_inner_smul_left, inner_smul_right]
        field_simp [hra.ne', hrb.ne']
      have hlt_one : -1 < ⟪eb, ea⟫ := by
        have hnsq : 0 < ‖ea + eb‖ ^ 2 := sq_pos_of_pos hn_pos
        rw [norm_add_sq_real, hea_norm, heb_norm, real_inner_comm eb ea] at hnsq
        linarith
      nlinarith [mul_pos hrb hra]
    rw [norm_sub_rev a w] at hsq_lt ⊢
    nlinarith [norm_nonneg (a - b), hra, hrb]
  have hU_sub := sublevel_subset_interior K₂ ha hmin hlt_ab
  obtain ⟨hsupp_int, hsupp⟩ := supporting_normal_of_halfspace K₂ ha hw_not_int hn_ne fun v hv ↦ by
    obtain ⟨t, ht_pos, ht_mem⟩ := exists_small_step_in_sublevel hra hrb hv
    exact ⟨t, ht_pos, hU_sub ht_mem⟩
  set u : E2 := ‖n‖⁻¹ • n
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le),
      inv_mul_cancel₀ hn_pos.ne']
  have h2eb_n : 2 * ⟪eb, n⟫ = ‖n‖ ^ 2 := by
    have : ‖n‖ ^ 2 = ‖ea + eb‖ ^ 2 := rfl
    rw [this, norm_add_sq_real, hea_norm, heb_norm, show ⟪eb, n⟫ = ⟪eb, ea + eb⟫ from rfl,
      inner_add_right, real_inner_self_eq_norm_sq, heb_norm, real_inner_comm eb ea]
    ring
  have href_b_sub : reflectLine w u b - w = ‖w - b‖ • ea := by
    have hb_sub : b - w = (-‖w - b‖) • eb := by
      simp only [eb, smul_smul, neg_mul, mul_inv_cancel₀ hrb.ne', neg_one_smul, neg_sub]
    have h1 : ⟪b - w, u⟫ = -(‖w - b‖ * (‖n‖ / 2)) := by
      rw [hb_sub, real_inner_smul_left, show u = ‖n‖⁻¹ • n from rfl, inner_smul_right]
      have h2 : ⟪eb, n⟫ = ‖n‖ ^ 2 / 2 := by linarith
      rw [h2]
      field_simp [hn_pos.ne']
    have h2 : (-(2 * -(‖w - b‖ * (‖n‖ / 2)))) • u = ‖w - b‖ • n := by
      simp only [u, smul_smul]
      congr 1
      field_simp [hn_pos.ne']
    have hstep1 : reflectLine w u b - w = (b - w) - (2 * ⟪b - w, u⟫) • u := by
      unfold reflectLine; abel
    have hstep2 : (b - w) - (2 * ⟪b - w, u⟫) • u =
        (-‖w - b‖) • eb + (-(2 * -(‖w - b‖ * (‖n‖ / 2)))) • u := by
      rw [h1, hb_sub]; module
    rw [hstep1, hstep2, h2]
    have hn_eq : n = ea + eb := rfl
    rw [hn_eq]; module
  have hwa_eq : w - a = ‖w - a‖ • ea := by
    simp only [ea, smul_smul, mul_inv_cancel₀ hra.ne', one_smul]
  have hba_eq : reflectLine w u b - a = (‖w - a‖ + ‖w - b‖) • ea := by
    have h1 : reflectLine w u b - a = (reflectLine w u b - w) + (w - a) := by abel
    rw [h1, href_b_sub]
    conv_lhs => rhs; rw [hwa_eq]
    rw [← add_smul, add_comm]
  have hdist_ab' : ‖a - reflectLine w u b‖ = ‖a - w‖ + ‖w - b‖ := by
    rw [norm_sub_rev a _, hba_eq, norm_smul, hea_norm, mul_one,
      Real.norm_of_nonneg (by linarith), norm_sub_rev a w]
  have hw_combo : w = (1 - ‖a - w‖ / (‖a - w‖ + ‖w - b‖)) • a +
      (‖a - w‖ / (‖a - w‖ + ‖w - b‖)) • reflectLine w u b := by
    have hsum_pos : 0 < ‖a - w‖ + ‖w - b‖ := by rw [norm_sub_rev]; linarith
    set t := ‖a - w‖ / (‖a - w‖ + ‖w - b‖)
    have h1 : (1 - t) • a + t • reflectLine w u b = a + t • (reflectLine w u b - a) := by module
    rw [h1, hba_eq, smul_smul]
    have h2 : t * (‖w - a‖ + ‖w - b‖) = ‖w - a‖ := by
      simp only [t, norm_sub_rev a w]; field_simp [hsum_pos.ne']
    rw [h2, ← hwa_eq, add_sub_cancel]
  exact ⟨u, hu_norm, hsupp_int, hsupp, hdist_ab', hw_combo⟩

/-! ### 4. Proof of `IsCBBZeroSpace` and `IsAlexandrovSpace 0` -/

private lemma weighted_inl_le_dist_sq (K₂ : ConvexBody E2)
    [Nonempty (frontier (K₂ : Set E2))]
    {x₀ y₀ m₀ : (K₂ : Set E2)} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hm : m₀.1 = (1 - t) • x₀.1 + t • y₀.1) (z : PlanarBodyDouble K₂) :
    (1 - t) * dist z (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂) x₀) ^ 2 +
      t * dist z (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂) y₀) ^ 2 -
      t * (1 - t) * ‖x₀.1 - y₀.1‖ ^ 2 ≤
      dist z (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂) m₀) ^ 2 := by
  let hi := isometry_frontierToBody K₂
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · have hmx : m₀ = x₀ := Subtype.ext (by simpa using hm)
    simp [hmx]
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · have hmy : m₀ = y₀ := Subtype.ext (by simpa using hm)
    simp [hmy]
  induction z using PaperLib.Metric.MetricGlue.ind with
  | hl z₀ =>
    simp only [PaperLib.Metric.MetricGlue.dist_inl_inl, Subtype.dist_eq, dist_eq_norm, hm]
    exact le_of_eq (weighted_euclidean_sq z₀.1 x₀.1 y₀.1 t).symm
  | hr z₀ =>
    by_cases hzfr : z₀.1 ∈ frontier (K₂ : Set E2)
    · rw [← inl_eq_inr_of_mem_frontier K₂ hzfr]
      simp only [PaperLib.Metric.MetricGlue.dist_inl_inl, Subtype.dist_eq, dist_eq_norm, hm]
      exact le_of_eq (weighted_euclidean_sq z₀.1 x₀.1 y₀.1 t).symm
    have hzi : z₀.1 ∈ interior (K₂ : Set E2) := by
      by_contra hni
      exact hzfr ⟨subset_closure z₀.2, hni⟩
    by_cases hmfr : m₀.1 ∈ frontier (K₂ : Set E2)
    · have hxfr : x₀.1 ∈ frontier (K₂ : Set E2) := by
        refine ⟨subset_closure x₀.2, fun hxi ↦ hmfr.2 ?_⟩
        rw [hm]
        exact combo_mem_interior_of_mem_interior_left K₂ hxi y₀.2 ht.1 ht1
      have hyfr : y₀.1 ∈ frontier (K₂ : Set E2) := by
        refine ⟨subset_closure y₀.2, fun hyi ↦ hmfr.2 ?_⟩
        rw [hm]
        exact combo_mem_interior_of_mem_interior_right K₂ x₀.2 hyi ht0 ht.2
      rw [inl_eq_inr_of_mem_frontier K₂ hxfr,
        inl_eq_inr_of_mem_frontier K₂ hyfr,
        inl_eq_inr_of_mem_frontier K₂ hmfr]
      simp only [PaperLib.Metric.MetricGlue.dist_inr_inr, Subtype.dist_eq, dist_eq_norm, hm]
      exact le_of_eq (weighted_euclidean_sq z₀.1 x₀.1 y₀.1 t).symm
    have hmi : m₀.1 ∈ interior (K₂ : Set E2) := by
      by_contra hni
      exact hmfr ⟨subset_closure m₀.2, hni⟩
    obtain ⟨w, hwfr, hw_eq, hw_min⟩ := exists_frontier_minimizer K₂ m₀ z₀
    obtain ⟨u, hu, hsupp_int, hsupp, hdist_mz', _⟩ :=
      exists_supporting_reflection K₂ hmi hzi hwfr hw_min
    set z' := reflectLine w u z₀.1
    have hdm : dist (PaperLib.Metric.MetricGlue.inr hi hi z₀)
      (PaperLib.Metric.MetricGlue.inl hi hi m₀) =
        ‖z' - m₀.1‖ := by
      rw [PaperLib.Metric.MetricGlue.dist_inr_inl, ← hw_eq, ← hdist_mz', norm_sub_rev]
    have hdx : dist (PaperLib.Metric.MetricGlue.inr hi hi z₀)
      (PaperLib.Metric.MetricGlue.inl hi hi x₀) ≤
        ‖z' - x₀.1‖ := by
      rw [PaperLib.Metric.MetricGlue.dist_inr_inl, norm_sub_rev]
      exact seamDist_le_norm_sub_reflectLine K₂ hu hsupp_int hsupp x₀ z₀
    have hdy : dist (PaperLib.Metric.MetricGlue.inr hi hi z₀)
      (PaperLib.Metric.MetricGlue.inl hi hi y₀) ≤
        ‖z' - y₀.1‖ := by
      rw [PaperLib.Metric.MetricGlue.dist_inr_inl, norm_sub_rev]
      exact seamDist_le_norm_sub_reflectLine K₂ hu hsupp_int hsupp y₀ z₀
    have hdx2 : dist (PaperLib.Metric.MetricGlue.inr hi hi z₀)
      (PaperLib.Metric.MetricGlue.inl hi hi x₀) ^ 2 ≤
        ‖z' - x₀.1‖ ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hdx 2
    have hdy2 : dist (PaperLib.Metric.MetricGlue.inr hi hi z₀)
      (PaperLib.Metric.MetricGlue.inl hi hi y₀) ^ 2 ≤
        ‖z' - y₀.1‖ ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hdy 2
    have heuc := weighted_euclidean_sq z' x₀.1 y₀.1 t
    rw [← hm, ← hdm] at heuc
    nlinarith [sub_nonneg.mpr ht.2, ht.1]

private lemma cbb_midpoint_inl_inl (K₂ : ConvexBody E2)
    [Nonempty (frontier (K₂ : Set E2))]
    {x₀ y₀ m₀ : (K₂ : Set E2)}
    (hx : dist (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
      (isometry_frontierToBody K₂) x₀)
        (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
          (isometry_frontierToBody K₂) m₀) =
      dist (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂) x₀)
        (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
          (isometry_frontierToBody K₂) y₀) / 2)
    (hy : dist (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
      (isometry_frontierToBody K₂) m₀)
        (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
          (isometry_frontierToBody K₂) y₀) =
      dist (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂) x₀)
        (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
          (isometry_frontierToBody K₂) y₀) / 2)
    (z : PlanarBodyDouble K₂) :
    (dist z (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
      (isometry_frontierToBody K₂) x₀) ^ 2 +
      dist z (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂) y₀) ^ 2) /
      2 -
      dist (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂) x₀)
        (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
          (isometry_frontierToBody K₂) y₀) ^ 2 /
      4 ≤
      dist z (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂) m₀) ^ 2 := by
  simp only [PaperLib.Metric.MetricGlue.dist_inl_inl, Subtype.dist_eq, dist_eq_norm] at hx hy ⊢
  have hm : m₀.1 = (1 - (1 / 2 : ℝ)) • x₀.1 + (1 / 2 : ℝ) • y₀.1 := by
    by_cases hxy : x₀.1 = y₀.1
    · rw [hxy, sub_self, norm_zero, zero_div, norm_eq_zero, sub_eq_zero] at hx
      rw [← hx, hxy]; module
    · have hadd : ‖x₀.1 - m₀.1‖ + ‖m₀.1 - y₀.1‖ = ‖x₀.1 - y₀.1‖ := by linarith
      have heq := eq_combo_of_norm_add_eq hxy hadd
      have hpos : 0 < ‖x₀.1 - y₀.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hdiv : ‖x₀.1 - m₀.1‖ / ‖x₀.1 - y₀.1‖ = 1 / 2 := by
        rw [hx]; field_simp [hpos.ne']
      rwa [hdiv] at heq
  have h := weighted_inl_le_dist_sq K₂ (t := (1 / 2 : ℝ)) (by norm_num) hm z
  linarith

private lemma cbb_midpoint_inl_inr (K₂ : ConvexBody E2)
    [Nonempty (frontier (K₂ : Set E2))]
    {x₀ y₀ m₀ : (K₂ : Set E2)}
    (hx : dist (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
      (isometry_frontierToBody K₂) x₀)
        (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
          (isometry_frontierToBody K₂) m₀) =
      dist (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂) x₀)
        (PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂)
          (isometry_frontierToBody K₂) y₀) / 2)
    (hy : dist (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
      (isometry_frontierToBody K₂) m₀)
        (PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂)
          (isometry_frontierToBody K₂) y₀) =
      dist (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂) x₀)
        (PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂)
          (isometry_frontierToBody K₂) y₀) / 2)
    (z : PlanarBodyDouble K₂) :
    (dist z (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
      (isometry_frontierToBody K₂) x₀) ^ 2 +
      dist z (PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂) y₀) ^ 2) /
      2 -
      dist (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂) x₀)
        (PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂)
          (isometry_frontierToBody K₂) y₀) ^ 2 /
      4 ≤
      dist z (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂) m₀) ^ 2 := by
  let hi := isometry_frontierToBody K₂
  by_cases hyfr : y₀.1 ∈ frontier (K₂ : Set E2)
  · rw [← inl_eq_inr_of_mem_frontier K₂ hyfr] at hx hy ⊢
    exact cbb_midpoint_inl_inl K₂ hx hy z
  have hyi : y₀.1 ∈ interior (K₂ : Set E2) := by
    by_contra hni; exact hyfr ⟨subset_closure y₀.2, hni⟩
  by_cases hxfr : x₀.1 ∈ frontier (K₂ : Set E2)
  · obtain ⟨w', hw'fr, hw'_eq, _⟩ := exists_frontier_minimizer K₂ m₀ y₀
    have hxy_dist : dist (PaperLib.Metric.MetricGlue.inl hi hi x₀)
      (PaperLib.Metric.MetricGlue.inr hi hi y₀) =
        ‖x₀.1 - y₀.1‖ := by
      rw [inl_eq_inr_of_mem_frontier K₂ hxfr, PaperLib.Metric.MetricGlue.dist_inr_inr,
        Subtype.dist_eq, dist_eq_norm]
    have hxm : ‖x₀.1 - m₀.1‖ = ‖x₀.1 - y₀.1‖ / 2 := by
      simpa only [PaperLib.Metric.MetricGlue.dist_inl_inl, Subtype.dist_eq, dist_eq_norm,
        hxy_dist] using hx
    have hmy : ‖m₀.1 - w'‖ + ‖w' - y₀.1‖ = ‖x₀.1 - y₀.1‖ / 2 := by
      rw [hw'_eq]; simpa only [PaperLib.Metric.MetricGlue.dist_inl_inr, hxy_dist] using hy
    have htri1 : ‖x₀.1 - w'‖ ≤ ‖x₀.1 - m₀.1‖ + ‖m₀.1 - w'‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (x₀.1 - m₀.1) (m₀.1 - w')
    have htri2 : ‖x₀.1 - y₀.1‖ ≤ ‖x₀.1 - w'‖ + ‖w' - y₀.1‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (x₀.1 - w') (w' - y₀.1)
    have hadd_w' : ‖x₀.1 - w'‖ + ‖w' - y₀.1‖ = ‖x₀.1 - y₀.1‖ := by linarith
    have hx_ne_y : x₀.1 ≠ y₀.1 := fun h ↦ hxfr.2 (h ▸ hyi)
    have hw'_combo := eq_combo_of_norm_add_eq hx_ne_y hadd_w'
    have hxy_pos : 0 < ‖x₀.1 - y₀.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne_y)
    have hw'_ne_y : w' ≠ y₀.1 := fun h ↦ hw'fr.2 (h ▸ hyi)
    have hwy_pos : 0 < ‖w' - y₀.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw'_ne_y)
    have hw'_eq_x : w' = x₀.1 := by
      by_contra hne
      have hxw_pos : 0 < ‖x₀.1 - w'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
      have ht_pos : 0 < ‖x₀.1 - w'‖ / ‖x₀.1 - y₀.1‖ := div_pos hxw_pos hxy_pos
      have ht_le : ‖x₀.1 - w'‖ / ‖x₀.1 - y₀.1‖ ≤ 1 := (div_le_one hxy_pos).mpr (by linarith)
      have hw'_int : w' ∈ interior (K₂ : Set E2) := by
        rw [hw'_combo]
        exact combo_mem_interior_of_mem_interior_right K₂ x₀.2 hyi ht_pos ht_le
      exact hw'fr.2 hw'_int
    subst hw'_eq_x
    have : ‖x₀.1 - m₀.1‖ = 0 := by
      have : ‖x₀.1 - m₀.1‖ + ‖m₀.1 - x₀.1‖ ≤ ‖x₀.1 - x₀.1‖ := by linarith
      rw [sub_self, norm_zero, norm_sub_rev m₀.1 x₀.1] at this
      linarith [norm_nonneg (x₀.1 - m₀.1)]
    linarith
  have hxi : x₀.1 ∈ interior (K₂ : Set E2) := by
    by_contra hni; exact hxfr ⟨subset_closure x₀.2, hni⟩
  set L := dist (PaperLib.Metric.MetricGlue.inl hi hi x₀) (PaperLib.Metric.MetricGlue.inr hi hi y₀)
  obtain ⟨w', hw'fr, hw'_eq, _⟩ := exists_frontier_minimizer K₂ m₀ y₀
  have hxm : ‖x₀.1 - m₀.1‖ = L / 2 := by
    simpa only [PaperLib.Metric.MetricGlue.dist_inl_inl, Subtype.dist_eq, dist_eq_norm] using hx
  have hmy : ‖m₀.1 - w'‖ + ‖w' - y₀.1‖ = L / 2 := by
    rw [hw'_eq]; simpa only [PaperLib.Metric.MetricGlue.dist_inl_inr] using hy
  have htri_xw : ‖x₀.1 - w'‖ ≤ ‖x₀.1 - m₀.1‖ + ‖m₀.1 - w'‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (x₀.1 - m₀.1) (m₀.1 - w')
  have hL_le : L ≤ ‖x₀.1 - w'‖ + ‖w' - y₀.1‖ := by
    simpa only [L,
      PaperLib.Metric.MetricGlue.dist_inl_inr] using seamDist_le_of_mem_frontier K₂ x₀ y₀ hw'fr
  have hxw_add : ‖x₀.1 - m₀.1‖ + ‖m₀.1 - w'‖ = ‖x₀.1 - w'‖ := by linarith
  have hw'_L : ‖x₀.1 - w'‖ + ‖w' - y₀.1‖ = L := by linarith
  have hw'_min_xy : ∀ u ∈ frontier (K₂ : Set E2), ‖x₀.1 - w'‖ + ‖w' - y₀.1‖ ≤
    ‖x₀.1 - u‖ + ‖u - y₀.1‖ := by
    intro u hu
    rw [hw'_L]
    simpa only [L,
      PaperLib.Metric.MetricGlue.dist_inl_inr] using seamDist_le_of_mem_frontier K₂ x₀ y₀ hu
  obtain ⟨u, hu, hsupp_int, hsupp, hdist_xy', hw'_combo⟩ :=
    exists_supporting_reflection K₂ hxi hyi hw'fr hw'_min_xy
  set y' := reflectLine w' u y₀.1
  have hxw_pos : 0 < ‖x₀.1 - w'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hw'fr.2 (h ▸ hxi))
  have hwy_pos : 0 < ‖w' - y₀.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hw'fr.2 (h ▸ hyi))
  have hL_pos : 0 < L := by linarith
  have hxw_ne : x₀.1 ≠ w' := fun h ↦ hw'fr.2 (h ▸ hxi)
  set lam := ‖x₀.1 - m₀.1‖ / ‖x₀.1 - w'‖
  set t₀ := ‖x₀.1 - w'‖ / L
  have hlam_pos : 0 < lam := by
    have : 0 < ‖x₀.1 - m₀.1‖ := by linarith
    exact div_pos this hxw_pos
  have hlam_le : lam ≤ 1 := (div_le_one hxw_pos).mpr (by linarith [norm_nonneg (m₀.1 - w')])
  have ht₀_pos : 0 < t₀ := div_pos hxw_pos hL_pos
  have ht₀_lt : t₀ < 1 := (div_lt_one hL_pos).mpr (by linarith)
  have hlam_t₀ : lam * t₀ = 1 / 2 := by
    simp only [lam, t₀, hxm]; field_simp [hxw_pos.ne', hL_pos.ne']
  have hm₀_xw : m₀.1 = (1 - lam) • x₀.1 + lam • w' := eq_combo_of_norm_add_eq hxw_ne hxw_add
  have hw'_xy' : w' = (1 - t₀) • x₀.1 + t₀ • y' := by
    simpa only [hw'_L, t₀, y'] using hw'_combo
  have hm₀_xy' : m₀.1 = (1 - (1 / 2 : ℝ)) • x₀.1 + (1 / 2 : ℝ) • y' := by
    rw [hm₀_xw, hw'_xy', ← hlam_t₀]
    module
  have hxy'_norm : ‖x₀.1 - y'‖ = L := by rw [hdist_xy', hw'_L]
  induction z using PaperLib.Metric.MetricGlue.ind with
  | hl z₀ =>
    have hzx : dist (PaperLib.Metric.MetricGlue.inl hi hi z₀)
      (PaperLib.Metric.MetricGlue.inl hi hi x₀) =
        ‖z₀.1 - x₀.1‖ := by
      simp only [PaperLib.Metric.MetricGlue.dist_inl_inl, Subtype.dist_eq, dist_eq_norm]
    have hzm : dist (PaperLib.Metric.MetricGlue.inl hi hi z₀)
      (PaperLib.Metric.MetricGlue.inl hi hi m₀) =
        ‖z₀.1 - m₀.1‖ := by
      simp only [PaperLib.Metric.MetricGlue.dist_inl_inl, Subtype.dist_eq, dist_eq_norm]
    have hzy : dist (PaperLib.Metric.MetricGlue.inl hi hi z₀)
      (PaperLib.Metric.MetricGlue.inr hi hi y₀) ≤
        ‖z₀.1 - y'‖ := by
      rw [PaperLib.Metric.MetricGlue.dist_inl_inr]
      exact seamDist_le_norm_sub_reflectLine K₂ hu hsupp_int hsupp z₀ y₀
    have hzy2 : dist (PaperLib.Metric.MetricGlue.inl hi hi z₀)
      (PaperLib.Metric.MetricGlue.inr hi hi y₀) ^ 2 ≤
        ‖z₀.1 - y'‖ ^ 2 := pow_le_pow_left₀ dist_nonneg hzy 2
    have heuc := weighted_euclidean_sq z₀.1 x₀.1 y' (1 / 2 : ℝ)
    rw [← hm₀_xy', hxy'_norm] at heuc
    rw [hzx, hzm]
    linarith
  | hr z₀ =>
    let w'pt : (K₂ : Set E2) := ⟨w', K₂.isClosed.frontier_subset hw'fr⟩
    have h1 := weighted_inl_le_dist_sq K₂ (x₀ := x₀) (y₀ := w'pt) (m₀ := m₀)
      (t := lam) ⟨hlam_pos.le, hlam_le⟩ hm₀_xw (PaperLib.Metric.MetricGlue.inr hi hi z₀)
    set z' := reflectLine w' u z₀.1
    have hzw : dist (PaperLib.Metric.MetricGlue.inr hi hi z₀)
      (PaperLib.Metric.MetricGlue.inl hi hi w'pt) =
        ‖z' - w'‖ := by
      rw [inl_eq_inr_of_mem_frontier K₂ hw'fr, PaperLib.Metric.MetricGlue.dist_inr_inr,
        Subtype.dist_eq, dist_eq_norm]
      exact (norm_reflectLine_sub_self hu z₀.1).symm
    have hzy : dist (PaperLib.Metric.MetricGlue.inr hi hi z₀)
      (PaperLib.Metric.MetricGlue.inr hi hi y₀) =
        ‖z' - y'‖ := by
      rw [PaperLib.Metric.MetricGlue.dist_inr_inr, Subtype.dist_eq, dist_eq_norm]
      exact (norm_reflectLine_sub_reflectLine hu z₀.1 y₀.1).symm
    have hzx : dist (PaperLib.Metric.MetricGlue.inr hi hi z₀)
      (PaperLib.Metric.MetricGlue.inl hi hi x₀) ≤
        ‖z' - x₀.1‖ := by
      rw [PaperLib.Metric.MetricGlue.dist_inr_inl, norm_sub_rev]
      exact seamDist_le_norm_sub_reflectLine K₂ hu hsupp_int hsupp x₀ z₀
    have hzx2 : dist (PaperLib.Metric.MetricGlue.inr hi hi z₀)
      (PaperLib.Metric.MetricGlue.inl hi hi x₀) ^ 2 ≤
        ‖z' - x₀.1‖ ^ 2 := pow_le_pow_left₀ dist_nonneg hzx 2
    have heuc := weighted_euclidean_sq z' x₀.1 y' t₀
    rw [← hw'_xy', hxy'_norm, ← hzw, ← hzy] at heuc
    have h2 : (1 - t₀) * dist (PaperLib.Metric.MetricGlue.inr hi hi z₀)
        (PaperLib.Metric.MetricGlue.inl hi hi x₀) ^ 2 +
        t₀ * dist (PaperLib.Metric.MetricGlue.inr hi hi z₀)
          (PaperLib.Metric.MetricGlue.inr hi hi y₀) ^ 2 -
        t₀ * (1 - t₀) * L ^ 2 ≤
        dist (PaperLib.Metric.MetricGlue.inr hi hi z₀)
          (PaperLib.Metric.MetricGlue.inl hi hi w'pt) ^ 2 := by
      nlinarith [sub_nonneg.mpr ht₀_lt.le]
    have h2m := mul_le_mul_of_nonneg_left h2 hlam_pos.le
    have hxw_eq : ‖x₀.1 - w'pt.1‖ = t₀ * L := by
      change ‖x₀.1 - w'‖ = t₀ * L
      simp only [t₀]; field_simp [hL_pos.ne']
    rw [hxw_eq] at h1
    have hcomb : (1 - lam) * dist (PaperLib.Metric.MetricGlue.inr hi hi z₀)
          (PaperLib.Metric.MetricGlue.inl hi hi x₀) ^ 2 +
        lam * ((1 - t₀) * dist (PaperLib.Metric.MetricGlue.inr hi hi z₀)
            (PaperLib.Metric.MetricGlue.inl hi hi x₀) ^ 2 +
          t₀ * dist (PaperLib.Metric.MetricGlue.inr hi hi z₀)
            (PaperLib.Metric.MetricGlue.inr hi hi y₀) ^ 2 -
          t₀ * (1 - t₀) * L ^ 2) -
        lam * (1 - lam) * (t₀ * L) ^ 2 =
        (dist (PaperLib.Metric.MetricGlue.inr hi hi z₀)
          (PaperLib.Metric.MetricGlue.inl hi hi x₀) ^ 2 +
          dist (PaperLib.Metric.MetricGlue.inr hi hi z₀)
            (PaperLib.Metric.MetricGlue.inr hi hi y₀) ^ 2) / 2 -
          L ^ 2 / 4 := by
      set A := dist (PaperLib.Metric.MetricGlue.inr hi hi z₀)
        (PaperLib.Metric.MetricGlue.inl hi hi x₀) ^ 2
      set B := dist (PaperLib.Metric.MetricGlue.inr hi hi z₀)
        (PaperLib.Metric.MetricGlue.inr hi hi y₀) ^ 2
      linear_combination (-A + B + (lam * t₀ - 1 / 2) * L ^ 2) * hlam_t₀
    linarith

private lemma cbb_midpoint_inr_inr_inl (K₂ : ConvexBody E2)
    [Nonempty (frontier (K₂ : Set E2))]
    {x₀ y₀ m₀ : (K₂ : Set E2)}
    (hx : dist (PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂)
      (isometry_frontierToBody K₂) x₀)
        (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
          (isometry_frontierToBody K₂) m₀) =
      dist (PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂) x₀)
        (PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂)
          (isometry_frontierToBody K₂) y₀) / 2)
    (hy : dist (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
      (isometry_frontierToBody K₂) m₀)
        (PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂)
          (isometry_frontierToBody K₂) y₀) =
      dist (PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂) x₀)
        (PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂)
          (isometry_frontierToBody K₂) y₀) / 2)
    (z : PlanarBodyDouble K₂) :
    (dist z (PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂)
      (isometry_frontierToBody K₂) x₀) ^ 2 +
      dist z (PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂) y₀) ^ 2) /
      2 -
      dist (PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂) x₀)
        (PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂)
          (isometry_frontierToBody K₂) y₀) ^ 2 /
      4 ≤
      dist z (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂) m₀) ^ 2 := by
  let hi := isometry_frontierToBody K₂
  by_cases hxy : x₀.1 = y₀.1
  · have hxy' : x₀ = y₀ := Subtype.ext hxy
    subst hxy'
    rw [dist_self, zero_div] at hx
    have hdz : dist z (PaperLib.Metric.MetricGlue.inr hi hi x₀) =
        dist z (PaperLib.Metric.MetricGlue.inl hi hi m₀) := by
      have h1 := dist_triangle z (PaperLib.Metric.MetricGlue.inr hi hi x₀)
        (PaperLib.Metric.MetricGlue.inl hi hi m₀)
      have h2 := dist_triangle z (PaperLib.Metric.MetricGlue.inl hi hi m₀)
        (PaperLib.Metric.MetricGlue.inr hi hi x₀)
      rw [dist_comm (PaperLib.Metric.MetricGlue.inl hi hi m₀)] at h2
      linarith
    rw [hdz, dist_self]
    ring_nf
    exact le_rfl
  by_cases hmfr : m₀.1 ∈ frontier (K₂ : Set E2)
  · rw [inl_eq_inr_of_mem_frontier K₂ hmfr] at hx hy ⊢
    let s := swapSheets K₂
    have hx' : dist (PaperLib.Metric.MetricGlue.inl hi hi x₀)
      (PaperLib.Metric.MetricGlue.inl hi hi m₀) =
        dist (PaperLib.Metric.MetricGlue.inl hi hi x₀)
          (PaperLib.Metric.MetricGlue.inl hi hi y₀) / 2 := by
      rw [← swapSheets_inr K₂ x₀, ← swapSheets_inr K₂ m₀, ← swapSheets_inr K₂ y₀,
        (swapSheets K₂).isometry.dist_eq, (swapSheets K₂).isometry.dist_eq]
      exact hx
    have hy' : dist (PaperLib.Metric.MetricGlue.inl hi hi m₀)
      (PaperLib.Metric.MetricGlue.inl hi hi y₀) =
        dist (PaperLib.Metric.MetricGlue.inl hi hi x₀)
          (PaperLib.Metric.MetricGlue.inl hi hi y₀) / 2 := by
      rw [← swapSheets_inr K₂ x₀, ← swapSheets_inr K₂ m₀, ← swapSheets_inr K₂ y₀,
        (swapSheets K₂).isometry.dist_eq, (swapSheets K₂).isometry.dist_eq]
      exact hy
    have h1 := cbb_midpoint_inl_inl K₂ hx' hy' (s z)
    rw [← swapSheets_inr K₂ x₀, ← swapSheets_inr K₂ m₀, ← swapSheets_inr K₂ y₀] at h1
    simpa only [s, (swapSheets K₂).isometry.dist_eq] using h1
  have hmi : m₀.1 ∈ interior (K₂ : Set E2) := by
    by_contra hni; exact hmfr ⟨subset_closure m₀.2, hni⟩
  obtain ⟨w₁, hw₁fr, hw₁_eq, _⟩ := exists_frontier_minimizer K₂ m₀ x₀
  obtain ⟨w₂, hw₂fr, hw₂_eq, _⟩ := exists_frontier_minimizer K₂ m₀ y₀
  have hd_xy : dist (PaperLib.Metric.MetricGlue.inr hi hi x₀)
    (PaperLib.Metric.MetricGlue.inr hi hi y₀) =
      ‖x₀.1 - y₀.1‖ := by
    simp only [PaperLib.Metric.MetricGlue.dist_inr_inr, Subtype.dist_eq, dist_eq_norm]
  have hd_xm : ‖m₀.1 - w₁‖ + ‖w₁ - x₀.1‖ = ‖x₀.1 - y₀.1‖ / 2 := by
    rw [hw₁_eq]; simpa only [PaperLib.Metric.MetricGlue.dist_inr_inl, hd_xy] using hx
  have hd_my : ‖m₀.1 - w₂‖ + ‖w₂ - y₀.1‖ = ‖x₀.1 - y₀.1‖ / 2 := by
    rw [hw₂_eq]; simpa only [PaperLib.Metric.MetricGlue.dist_inl_inr, hd_xy] using hy
  have htri1 : ‖x₀.1 - m₀.1‖ ≤ ‖x₀.1 - w₁‖ + ‖w₁ - m₀.1‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (x₀.1 - w₁) (w₁ - m₀.1)
  have htri2 : ‖m₀.1 - y₀.1‖ ≤ ‖m₀.1 - w₂‖ + ‖w₂ - y₀.1‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (m₀.1 - w₂) (w₂ - y₀.1)
  have htri3 : ‖x₀.1 - y₀.1‖ ≤ ‖x₀.1 - m₀.1‖ + ‖m₀.1 - y₀.1‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (x₀.1 - m₀.1) (m₀.1 - y₀.1)
  rw [norm_sub_rev m₀.1 w₁, norm_sub_rev w₁ x₀.1] at hd_xm
  have heq1 : ‖x₀.1 - w₁‖ + ‖w₁ - m₀.1‖ = ‖x₀.1 - m₀.1‖ := by linarith
  have heq2 : ‖m₀.1 - w₂‖ + ‖w₂ - y₀.1‖ = ‖m₀.1 - y₀.1‖ := by linarith
  have hxm_pos : 0 < ‖x₀.1 - m₀.1‖ := by
    have : 0 < ‖x₀.1 - y₀.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    linarith
  have hmy_pos : 0 < ‖m₀.1 - y₀.1‖ := by
    have : 0 < ‖x₀.1 - y₀.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    linarith
  have hx_eq_w₁ : x₀.1 = w₁ := by
    by_contra hne
    have h1 := eq_combo_of_norm_add_eq (fun h ↦ hxm_pos.ne' (by simp [h])) heq1
    have ht_pos : 0 < ‖x₀.1 - w₁‖ / ‖x₀.1 - m₀.1‖ :=
      div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hxm_pos
    have ht_le : ‖x₀.1 - w₁‖ / ‖x₀.1 - m₀.1‖ ≤ 1 :=
      (div_le_one hxm_pos).mpr (by linarith [norm_nonneg (w₁ - m₀.1)])
    have hw₁i : w₁ ∈ interior (K₂ : Set E2) := by
      rw [h1]
      exact combo_mem_interior_of_mem_interior_right K₂ x₀.2 hmi ht_pos ht_le
    exact hw₁fr.2 hw₁i
  have hy_eq_w₂ : y₀.1 = w₂ := by
    by_contra hne
    have h2 := eq_combo_of_norm_add_eq (fun h ↦ hmy_pos.ne' (by simp [h])) heq2
    have ht_nn : 0 ≤ ‖m₀.1 - w₂‖ / ‖m₀.1 - y₀.1‖ := by positivity
    have ht_lt : ‖m₀.1 - w₂‖ / ‖m₀.1 - y₀.1‖ < 1 :=
      (div_lt_one hmy_pos).mpr (by linarith [norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))])
    have hw₂i : w₂ ∈ interior (K₂ : Set E2) := by
      rw [h2]
      exact combo_mem_interior_of_mem_interior_left K₂ hmi y₀.2 ht_nn ht_lt
    exact hw₂fr.2 hw₂i
  have hxfr : x₀.1 ∈ frontier (K₂ : Set E2) := hx_eq_w₁ ▸ hw₁fr
  have hyfr : y₀.1 ∈ frontier (K₂ : Set E2) := hy_eq_w₂ ▸ hw₂fr
  rw [← inl_eq_inr_of_mem_frontier K₂ hxfr,
    ← inl_eq_inr_of_mem_frontier K₂ hyfr] at hx hy ⊢
  exact cbb_midpoint_inl_inl K₂ hx hy z

/-- **Nonnegative Alexandrov curvature (`CBB(0)`) for metric doubles of planar convex bodies**:
for every compact planar convex body $K_2 \subset \mathbb{R}^2$ with nonempty boundary, its metric
double `PlanarBodyDouble K₂` is a `TauCeti.IsCBBZeroSpace`. -/
theorem isCBBZeroSpace (K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    [Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))] :
    TauCeti.IsCBBZeroSpace (PlanarBodyDouble K₂) := by
  refine
    { toIsGeodesicSpace := isGeodesicSpace K₂
      le_dist_sq_of_dist_eq_half := fun {x y m} hx hy z ↦ ?_ }
  have hmain : ∀ (x y : PlanarBodyDouble K₂) (m₀ : (K₂ : Set E2)),
      dist x (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂) m₀) =
        dist x y / 2 →
      dist (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂) m₀) y =
        dist x y / 2 →
      ∀ z : PlanarBodyDouble K₂,
        (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 ≤
          dist z (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
            (isometry_frontierToBody K₂) m₀) ^ 2 := by
    intro x y m₀ hx' hy' z'
    induction x using PaperLib.Metric.MetricGlue.ind with
    | hl x₀ =>
      induction y using PaperLib.Metric.MetricGlue.ind with
      | hl y₀ => exact cbb_midpoint_inl_inl K₂ hx' hy' z'
      | hr y₀ => exact cbb_midpoint_inl_inr K₂ hx' hy' z'
    | hr x₀ =>
      induction y using PaperLib.Metric.MetricGlue.ind with
      | hl y₀ =>
        have h1 : dist (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
              (isometry_frontierToBody K₂) y₀)
            (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
              (isometry_frontierToBody K₂) m₀) =
            dist (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
              (isometry_frontierToBody K₂) y₀)
              (PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂)
                (isometry_frontierToBody K₂) x₀) /
              2 := by
          rw [dist_comm (PaperLib.Metric.MetricGlue.inl _ _ y₀)
            (PaperLib.Metric.MetricGlue.inl _ _ m₀),
            dist_comm (PaperLib.Metric.MetricGlue.inl _ _ y₀)
              (PaperLib.Metric.MetricGlue.inr _ _ x₀)]
          exact hy'
        have h2 : dist (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
              (isometry_frontierToBody K₂) m₀)
            (PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂)
              (isometry_frontierToBody K₂) x₀) =
            dist (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
              (isometry_frontierToBody K₂) y₀)
              (PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂)
                (isometry_frontierToBody K₂) x₀) /
              2 := by
          rw [dist_comm (PaperLib.Metric.MetricGlue.inl _ _ m₀)
            (PaperLib.Metric.MetricGlue.inr _ _ x₀),
            dist_comm (PaperLib.Metric.MetricGlue.inl _ _ y₀)
              (PaperLib.Metric.MetricGlue.inr _ _ x₀)]
          exact hx'
        have h := cbb_midpoint_inl_inr K₂ h1 h2 z'
        rw [add_comm (dist z' _ ^ 2), dist_comm (PaperLib.Metric.MetricGlue.inr _ _ x₀)]
        exact h
      | hr y₀ => exact cbb_midpoint_inr_inr_inl K₂ hx' hy' z'
  induction m using PaperLib.Metric.MetricGlue.ind with
  | hl m₀ => exact hmain x y m₀ hx hy z
  | hr m₀ =>
    let s := swapSheets K₂
    have hx' : dist (s x) (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂) m₀) = dist (s x) (s y) / 2 := by
      rw [← swapSheets_inr K₂ m₀]
      simpa only [s, (swapSheets K₂).isometry.dist_eq] using hx
    have hy' : dist (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂) m₀) (s y) = dist (s x) (s y) / 2 := by
      rw [← swapSheets_inr K₂ m₀]
      simpa only [s, (swapSheets K₂).isometry.dist_eq] using hy
    have h := hmain (s x) (s y) m₀ hx' hy' (s z)
    rw [← swapSheets_inr K₂ m₀] at h
    simpa only [s, (swapSheets K₂).isometry.dist_eq] using h

/-- **Alexandrov space of curvature $\ge 0$**: the metric double of a planar convex body with
nonempty boundary satisfies `Metric.IsAlexandrovSpace 0`. -/
theorem isAlexandrovZero (K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    [Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))] :
    Metric.IsAlexandrovSpace 0 (PlanarBodyDouble K₂) := by
  have : CompactSpace (PlanarBodyDouble K₂) := compactSpace K₂
  have : TauCeti.IsGeodesicSpace (PlanarBodyDouble K₂) := isGeodesicSpace K₂
  have : TauCeti.IsCBBZeroSpace (PlanarBodyDouble K₂) := isCBBZeroSpace K₂
  exact Metric.isAlexandrovSpace_iff.mpr
    ⟨inferInstance, inferInstance, inferInstance,
      Metric.isCBB_zero_iff_isCBBZeroSpace.mpr inferInstance⟩

/-! ### 5. Homeomorphism to the Unit $2$-Sphere -/

private lemma norm_sq_e3 (p : E3) : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

/-- **Spherical topology of planar convex body doubles**: whenever `interior K₂` is nonempty,
`PlanarBodyDouble K₂` is homeomorphic to the unit $2$-sphere in $\mathbb{R}^3$. -/
theorem homeomorphSphere (K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    [Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))]
    (hint : (interior (K₂ : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    Nonempty (PlanarBodyDouble K₂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have : CompactSpace (PlanarBodyDouble K₂) := compactSpace K₂
  have : CompactSpace (K₂ : Set E2) := isCompact_iff_compactSpace.mp K₂.isCompact
  obtain ⟨h, _, hh_cl, hh_fr⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall
      K₂.convex hint K₂.isCompact.isBounded
  rw [K₂.isClosed.closure_eq] at hh_cl
  have hh_norm_le : ∀ x : (K₂ : Set E2), ‖h x.1‖ ≤ 1 := fun x ↦ by
    have hmem : h x.1 ∈ Metric.closedBall (0 : E2) 1 := by
      rw [← hh_cl]; exact ⟨x.1, x.2, rfl⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using hmem
  have hh_fr_iff : ∀ x : (K₂ : Set E2), x.1 ∈ frontier (K₂ : Set E2) ↔ ‖h x.1‖ = 1 := by
    intro x
    have : h x.1 ∈ Metric.sphere (0 : E2) 1 ↔ h x.1 ∈ h '' frontier (K₂ : Set E2) := by
      rw [hh_fr]
    rw [Metric.mem_sphere, dist_zero_right, h.injective.mem_set_image] at this
    exact this.symm
  have h1_sub_nn : ∀ x : (K₂ : Set E2), 0 ≤ 1 - ‖h x.1‖ ^ 2 := fun x ↦ by
    have hle := hh_norm_le x
    nlinarith [norm_nonneg (h x.1)]
  let liftVec (sgn : ℝ) (x : (K₂ : Set E2)) : E3 :=
    WithLp.toLp 2 ![h x.1 0, h x.1 1, sgn * Real.sqrt (1 - ‖h x.1‖ ^ 2)]
  have hlift_mem : ∀ (sgn : ℝ), sgn ^ 2 = 1 → ∀ x : (K₂ : Set E2),
      liftVec sgn x ∈ Metric.sphere (0 : E3) 1 := by
    intro sgn hsgn x
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖liftVec sgn x‖ ^ 2 = 1 := by
      rw [norm_sq_e3]
      simp only [liftVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [mul_pow, hsgn, one_mul, Real.sq_sqrt (h1_sub_nn x), ← norm_sq_e2 (h x.1)]
      ring
    nlinarith [norm_nonneg (liftVec sgn x)]
  let fl (x : (K₂ : Set E2)) : Metric.sphere (0 : E3) 1 :=
    ⟨liftVec 1 x, hlift_mem 1 (by norm_num) x⟩
  let fr (x : (K₂ : Set E2)) : Metric.sphere (0 : E3) 1 :=
    ⟨liftVec (-1) x, hlift_mem (-1) (by norm_num) x⟩
  have hagree : ∀ a : frontier (K₂ : Set E2), fl (frontierToBody K₂ a) =
    fr (frontierToBody K₂ a) := by
    intro a
    have hfr : (frontierToBody K₂ a).1 ∈ frontier (K₂ : Set E2) := by
      rw [coe_frontierToBody]; exact a.2
    have hnorm1 : ‖h (frontierToBody K₂ a).1‖ = 1 := (hh_fr_iff _).mp hfr
    apply Subtype.ext
    ext i
    simp only [fl, fr, liftVec, hnorm1, one_pow, sub_self, Real.sqrt_zero, mul_zero]
  let hi := isometry_frontierToBody K₂
  let toSphere : PlanarBodyDouble K₂ → Metric.sphere (0 : E3) 1 :=
    PaperLib.Metric.MetricGlue.lift hi hi fl fr hagree
  have hproj_mem : ∀ p : Metric.sphere (0 : E3) 1,
      h.symm (WithLp.toLp 2 ![p.1 0, p.1 1]) ∈ (K₂ : Set E2) := by
    intro p
    have hp1 : ‖p.1‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using p.2
    have hu_le : ‖(WithLp.toLp 2 ![p.1 0, p.1 1] : E2)‖ ≤ 1 := by
      have hsq : ‖(WithLp.toLp 2 ![p.1 0, p.1 1] : E2)‖ ^ 2 ≤ 1 := by
        rw [norm_sq_e2]
        have hp_sq := norm_sq_e3 p.1
        rw [hp1, one_pow] at hp_sq
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        nlinarith [sq_nonneg (p.1 2)]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![p.1 0, p.1 1] : E2)]
    have hmem : (WithLp.toLp 2 ![p.1 0, p.1 1] : E2) ∈ h '' (K₂ : Set E2) := by
      rw [hh_cl, Metric.mem_closedBall, dist_zero_right]
      exact hu_le
    rcases hmem with ⟨x, hx, hxe⟩
    rwa [← hxe, h.symm_apply_apply]
  let invSphere (p : Metric.sphere (0 : E3) 1) : PlanarBodyDouble K₂ :=
    let x : (K₂ : Set E2) := ⟨h.symm (WithLp.toLp 2 ![p.1 0, p.1 1]), hproj_mem p⟩
    if 0 ≤ p.1 2 then PaperLib.Metric.MetricGlue.inl hi hi x
    else PaperLib.Metric.MetricGlue.inr hi hi x
  have hleft : Function.LeftInverse invSphere toSphere := by
    intro q
    induction q using PaperLib.Metric.MetricGlue.ind with
    | hl x =>
      have hproj : (WithLp.toLp 2 ![(fl x).1 0, (fl x).1 1] : E2) = h x.1 := by
        ext i; fin_cases i <;> simp [fl, liftVec]
      have hz_nn : 0 ≤ (fl x).1 2 := by
        simp [fl, liftVec, Real.sqrt_nonneg]
      simp only [toSphere, PaperLib.Metric.MetricGlue.lift_inl, invSphere, hz_nn, ite_true]
      congr 1
      exact Subtype.ext (by dsimp only; rw [hproj, h.symm_apply_apply])
    | hr x =>
      have hproj : (WithLp.toLp 2 ![(fr x).1 0, (fr x).1 1] : E2) = h x.1 := by
        ext i; fin_cases i <;> simp [fr, liftVec]
      have hz_val : (fr x).1 2 = -Real.sqrt (1 - ‖h x.1‖ ^ 2) := by
        simp [fr, liftVec]
      simp only [toSphere, PaperLib.Metric.MetricGlue.lift_inr, invSphere]
      split_ifs with hpos
      · rw [hz_val] at hpos
        have hsqrt0 : Real.sqrt (1 - ‖h x.1‖ ^ 2) = 0 :=
          le_antisymm (by linarith) (Real.sqrt_nonneg _)
        have h10 : 1 - ‖h x.1‖ ^ 2 = 0 := by
          have := congrArg (· ^ 2) hsqrt0
          rwa [Real.sq_sqrt (h1_sub_nn x), zero_pow (by norm_num)] at this
        have hnorm1 : ‖h x.1‖ = 1 := by nlinarith [norm_nonneg (h x.1)]
        have hxfr : x.1 ∈ frontier (K₂ : Set E2) := (hh_fr_iff x).mpr hnorm1
        have hxeq : (⟨h.symm (WithLp.toLp 2 ![(fr x).1 0, (fr x).1 1]), hproj_mem (fr x)⟩ :
            (K₂ : Set E2)) = x := Subtype.ext (by dsimp only; rw [hproj, h.symm_apply_apply])
        rw [hxeq]
        exact inl_eq_inr_of_mem_frontier K₂ hxfr
      · congr 1
        exact Subtype.ext (by dsimp only; rw [hproj, h.symm_apply_apply])
  have hright : Function.RightInverse invSphere toSphere := by
    intro p
    have hp1 : ‖p.1‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using p.2
    have h1sub : 1 - ‖(WithLp.toLp 2 ![p.1 0, p.1 1] : E2)‖ ^ 2 = (p.1 2) ^ 2 := by
      have hp_sq := norm_sq_e3 p.1
      rw [hp1, one_pow] at hp_sq
      rw [norm_sq_e2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith
    simp only [invSphere]
    split_ifs with hpos
    · simp only [toSphere, PaperLib.Metric.MetricGlue.lift_inl]
      apply Subtype.ext
      ext i
      simp only [fl, liftVec, h.apply_symm_apply, h1sub, Real.sqrt_sq hpos, one_mul]
      fin_cases i <;> simp
    · simp only [toSphere, PaperLib.Metric.MetricGlue.lift_inr]
      apply Subtype.ext
      ext i
      have hneg : p.1 2 ≤ 0 := le_of_not_ge hpos
      simp only [fr, liftVec, h.apply_symm_apply, h1sub, Real.sqrt_sq_eq_abs, abs_of_nonpos hneg]
      fin_cases i <;> simp
  have hcont_lift : ∀ sgn : ℝ, Continuous (liftVec sgn) := fun sgn ↦ by
    have hcomp : Continuous (fun x : (K₂ : Set E2) ↦
        (![h x.1 0, h x.1 1, sgn * Real.sqrt (1 - ‖h x.1‖ ^ 2)] : Fin 3 → ℝ)) := by
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · exact (PiLp.continuous_apply 2 _ 0).comp (h.continuous.comp continuous_subtype_val)
      · exact (PiLp.continuous_apply 2 _ 1).comp (h.continuous.comp continuous_subtype_val)
      · exact continuous_const.mul (Real.continuous_sqrt.comp
          (continuous_const.sub ((h.continuous.comp continuous_subtype_val).norm.pow 2)))
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp hcomp
  have hfl_cont : Continuous fl := (hcont_lift 1).subtype_mk _
  have hfr_cont : Continuous fr := (hcont_lift (-1)).subtype_mk _
  have hcont : Continuous toSphere := by
    rw [continuous_iff_isClosed]
    intro s hs
    have hpre : toSphere ⁻¹' s =
        (PaperLib.Metric.MetricGlue.inl hi hi '' (fl ⁻¹' s)) ∪
        (PaperLib.Metric.MetricGlue.inr hi hi '' (fr ⁻¹' s)) := by
      ext q
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_image]
      induction q using PaperLib.Metric.MetricGlue.ind with
      | hl x =>
        constructor
        · intro hx
          exact Or.inl ⟨x, by simpa only [toSphere, PaperLib.Metric.MetricGlue.lift_inl] using hx,
            rfl⟩
        · rintro (⟨x', hx', heq⟩ | ⟨y', hy', heq⟩)
          · rw [← heq]; simpa only [toSphere, PaperLib.Metric.MetricGlue.lift_inl] using hx'
          · rw [← heq]; simpa only [toSphere, PaperLib.Metric.MetricGlue.lift_inr] using hy'
      | hr y =>
        constructor
        · intro hy
          exact Or.inr ⟨y, by simpa only [toSphere, PaperLib.Metric.MetricGlue.lift_inr] using hy,
            rfl⟩
        · rintro (⟨x', hx', heq⟩ | ⟨y', hy', heq⟩)
          · rw [← heq]; simpa only [toSphere, PaperLib.Metric.MetricGlue.lift_inl] using hx'
          · rw [← heq]; simpa only [toSphere, PaperLib.Metric.MetricGlue.lift_inr] using hy'
    rw [hpre]
    have hc1 : IsClosed (PaperLib.Metric.MetricGlue.inl hi hi '' (fl ⁻¹' s)) :=
      ((hs.preimage hfl_cont).isCompact.image
        (PaperLib.Metric.MetricGlue.isometry_inl hi hi).continuous).isClosed
    have hc2 : IsClosed (PaperLib.Metric.MetricGlue.inr hi hi '' (fr ⁻¹' s)) :=
      ((hs.preimage hfr_cont).isCompact.image
        (PaperLib.Metric.MetricGlue.isometry_inr hi hi).continuous).isClosed
    exact hc1.union hc2
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := ⟨toSphere, invSphere, hleft, hright⟩)⟩

end PolyhedralSurface.PlanarBodyDouble
