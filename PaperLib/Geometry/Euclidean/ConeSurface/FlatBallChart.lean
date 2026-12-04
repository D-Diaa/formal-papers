module

public import PaperLib.Geometry.EuclideanConeSurface.ConeSector
public import PaperLib.Geometry.EuclideanConeSurface.ConvexPolyhedral
public import PaperLib.Geometry.Polygon.Convex.Basic
public import PaperLib.Geometry.Polygon.SignedArea

import PaperLib.Geometry.Polygon.Convex.WeylMinkowski

/-!
# Flat Ball Charts and Polar Sector Transfers on Convex Polyhedral Spheres

This module develops vertex-avoiding flat Euclidean ball charts, geodesic-segment evaluation
lemmas on `Metric.flatBallChartSegment`, and local cone-sector transfer lemmas on metric spaces and
intrinsic convex polyhedral spheres (`PolyhedralSurface.ConvexPolyhedralSphere`), together with the
standard axis-aligned square polygon in $\mathbb{R}^2$.

## Main definitions

- `PaperLib.PolyhedralSurface.axisSquarePolygon`: counterclockwise axis-aligned square
  $[0, s]^2$ in `EuclideanSpace ℝ (Fin 2)` as a $4$-sided `Polygon`.

## Main results

- `PaperLib.PolyhedralSurface.exists_notMem_vertices` and
  `PaperLib.PolyhedralSurface.exists_flatBallChart_disjoint_vertices`: every intrinsic convex
  polyhedral sphere admits a non-vertex point and a closed flat Euclidean ball chart disjoint from
  its finite vertex set.
- `PaperLib.PolyhedralSurface.flatBallChartSegment_apply_of_le_third`: evaluation of
  `Metric.flatBallChartSegment` on `t ∈ [0, 1]` for endpoints inside `closedBall 0 (r / 3)`.
- `PaperLib.PolyhedralSurface.hasConeSectorAngles_of_flatRayPred`: flat-chart transfer of planar
  polar ray-sector conditions to intrinsic cone-sector charts on any metric space.
- `PaperLib.PolyhedralSurface.axisSquarePolygon_zero`,
  `PaperLib.PolyhedralSurface.axisSquarePolygon_one`,
  `PaperLib.PolyhedralSurface.axisSquarePolygon_two`,
  `PaperLib.PolyhedralSurface.axisSquarePolygon_three`,
  `PaperLib.PolyhedralSurface.isStrictlyPosConvex_axisSquarePolygon`,
  `PaperLib.PolyhedralSurface.mem_hull_axisSquarePolygon_iff`,
  `PaperLib.PolyhedralSurface.mem_interior_hull_axisSquarePolygon_iff`, and
  `PaperLib.PolyhedralSurface.axisSquarePolygon_local_sector`: vertex evaluation, strict positive
  convexity, half-plane characterization, and boundary local sector characterization for
  `axisSquarePolygon`.

## References

- D. Burago, Yu. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics, vol. 33, American Mathematical Society, Providence, RI, 2001, Chapters 2--3.
- R. Schneider, *Convex Bodies: The Brunn--Minkowski Theory*, 2nd expanded ed., Encyclopedia of
  Mathematics and its Applications, vol. 151, Cambridge University Press, Cambridge, 2014,
  Chapters 1--2.
-/

public section

universe u

open Set Metric Topology
open scoped EuclideanGeometry

namespace PaperLib.PolyhedralSurface

private lemma ray_mem_closedBall {Y : Type*} [PseudoMetricSpace Y] {r ρ : ℝ} (x : Y)
    (hρ : 0 < ρ) (hle : ρ ≤ r) :
    Metric.MetricCone.ray x ρ hρ ∈ Metric.closedBall (.vertex : Metric.MetricCone Y) r := by
  rw [Metric.mem_closedBall, Metric.MetricCone.dist_ray_vertex]; exact hle

/-- Every intrinsic convex polyhedral sphere contains a point outside its finite vertex set. -/
theorem exists_notMem_vertices (P : _root_.PolyhedralSurface.ConvexPolyhedralSphere.{u}) :
    ∃ p : P, p ∉ P.vertices := by
  obtain ⟨v₀, _⟩ : P.vertices.Nonempty :=
    Finset.card_pos.mp (by linarith [P.three_le_card_vertices])
  have : Fact (0 < P.coneAngle v₀) := ⟨P.coneAngle_pos v₀⟩
  obtain ⟨r, hr, φ, hφ, _, _⟩ := P.hasConeNeighborhood v₀
  let f : Set.Ioo (0 : ℝ) r → P := fun t ↦
    φ ⟨.ray (0 : AddCircle (P.coneAngle v₀)) t.1 t.2.1, ray_mem_closedBall _ t.2.1 t.2.2.le⟩
  have hf_inj : Function.Injective f := fun t₁ t₂ h ↦ Subtype.ext <|
    (Metric.MetricCone.ray_inj.mp (congrArg Subtype.val (hφ.injective h))).2
  have : Infinite (Set.Ioo (0 : ℝ) r) := (Set.Ioo_infinite hr).to_subtype
  obtain ⟨p, hp⟩ :=
    ((Set.infinite_range_of_injective hf_inj).sdiff P.vertices.finite_toSet).nonempty
  exact ⟨p, hp.2⟩

private lemma restrict_coneChart_twoPi {X : Type*} [MetricSpace X] {p : X} {θ r₀ r : ℝ}
    (hθ : θ = 2 * Real.pi) [Fact (0 < θ)] (hr : 0 < r) (hrr₀ : r ≤ r₀)
    {φ₀ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ)) r₀ → X}
    (hφ₀ : Isometry φ₀) (hv₀ : φ₀ ⟨.vertex, Metric.mem_closedBall_self (hr.trans_le hrr₀).le⟩ = p)
    (hrng₀ : Set.range φ₀ = Metric.closedBall p r₀) :
    ∃ φ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle (2 * Real.pi))) r → X,
      Isometry φ ∧ φ ⟨.vertex, Metric.mem_closedBall_self hr.le⟩ = p ∧
      Set.range φ = Metric.closedBall p r := by
  subst hθ
  refine ⟨fun z ↦ φ₀ ⟨z.1, Metric.closedBall_subset_closedBall hrr₀ z.2⟩,
    Isometry.of_dist_eq fun _ _ ↦ hφ₀.dist_eq _ _, hv₀, ?_⟩
  ext x; constructor
  · rintro ⟨z, rfl⟩
    rw [Metric.mem_closedBall, ← hv₀, hφ₀.dist_eq]; exact Metric.mem_closedBall.mp z.2
  · intro hx
    obtain ⟨w, rfl⟩ := hrng₀ ▸ Metric.closedBall_subset_closedBall hrr₀ hx
    have hw : dist w.1 .vertex ≤ r := by
      have h := Metric.mem_closedBall.mp hx; rwa [← hv₀, hφ₀.dist_eq] at h
    exact ⟨⟨w.1, Metric.mem_closedBall.mpr hw⟩, rfl⟩

/-- Every intrinsic convex polyhedral sphere admits a flat Euclidean closed-ball isometric chart
centered at a non-vertex point and completely disjoint from `P.vertices`. -/
theorem exists_flatBallChart_disjoint_vertices
    (P : _root_.PolyhedralSurface.ConvexPolyhedralSphere.{u}) :
    ∃ (p : P) (r : ℝ) (hr : 0 < r) (ψ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r → P),
      Isometry ψ ∧ ψ ⟨0, Metric.mem_closedBall_self hr.le⟩ = p ∧
      Set.range ψ = Metric.closedBall p r ∧
      Disjoint (P.vertices : Set P) (Metric.closedBall p r) := by
  obtain ⟨p, hpV⟩ := exists_notMem_vertices P
  have hca : P.coneAngle p = 2 * Real.pi :=
    le_antisymm (P.coneAngle_le_two_pi p) (not_lt.mp fun h ↦ hpV ((P.mem_vertices_iff p).mpr h))
  have : Fact (0 < P.coneAngle p) := ⟨P.coneAngle_pos p⟩
  obtain ⟨r₀, hr₀, φ₀, hφ₀, hv₀, hrng₀⟩ := P.hasConeNeighborhood p
  have hneV : P.vertices.Nonempty := Finset.card_pos.mp (by linarith [P.three_le_card_vertices])
  let dists : Finset ℝ := P.vertices.image (dist p ·)
  have hneD : dists.Nonempty := hneV.image _
  have hdmin_pos : 0 < dists.min' hneD := by
    obtain ⟨v, hvV, hdv⟩ := Finset.mem_image.mp (Finset.min'_mem dists hneD)
    rw [← hdv]; exact dist_pos.mpr fun h ↦ hpV (h ▸ hvV)
  set r : ℝ := min r₀ (dists.min' hneD / 2)
  have hr : 0 < r := lt_min hr₀ (by positivity)
  obtain ⟨φ, hφ, hφ_vert, hφ_rng⟩ :=
    restrict_coneChart_twoPi hca hr (min_le_left _ _) hφ₀ hv₀ hrng₀
  refine ⟨p, r, hr, Metric.flatConeChartToPlaneChart φ,
    Metric.isometry_flatConeChartToPlaneChart hφ,
    Metric.flatConeChartToPlaneChart_zero hr hφ_vert,
    Metric.range_flatConeChartToPlaneChart hφ_rng, Set.disjoint_left.mpr fun v hvV hvb ↦ ?_⟩
  have hle : dists.min' hneD ≤ dist p v :=
    Finset.min'_le dists (dist p v) (Finset.mem_image.mpr ⟨v, hvV, rfl⟩)
  have hdv : dist p v ≤ r := by rwa [dist_comm, ← Metric.mem_closedBall]
  linarith [min_le_right r₀ (dists.min' hneD / 2)]

/-- Evaluation of the canonical `Metric.flatBallChartSegment` on `t ∈ [0, 1]` when both endpoints
lie inside `Metric.closedBall 0 ρ` (`0 ≤ ρ ≤ r / 3`). -/
theorem flatBallChartSegment_apply_of_le_third {X : Type*} [MetricSpace X] {p : X}
    {r ρ : ℝ} (hr : 0 < r) (hρ_nn : 0 ≤ ρ) (hρ : ρ ≤ r / 3)
    {ψ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r → X}
    (hψ : Isometry ψ) (hψ0 : ψ ⟨0, Metric.mem_closedBall_self hr.le⟩ = p)
    (hψ_rng : Set.range ψ = Metric.closedBall p r)
    {u v : EuclideanSpace ℝ (Fin 2)}
    (huρ : u ∈ Metric.closedBall 0 ρ) (hvρ : v ∈ Metric.closedBall 0 ρ)
    (hu : u ∈ Metric.closedBall 0 r) (hv : v ∈ Metric.closedBall 0 r)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Metric.flatBallChartSegment ψ hu hv t =
      ψ ⟨AffineMap.lineMap u v t, Metric.lineMap_mem_closedBall_zero hu hv ht⟩ :=
  Metric.eq_lineMap_of_flatBallChart hr hρ_nn hρ hψ hψ0 hψ_rng huρ hvρ hu hv
    (Metric.isGeodesicSegment_flatBallChartSegment hψ hu hv) ht

private noncomputable def polarTwoPi :
    Metric.MetricCone (AddCircle (2 * Real.pi)) → EuclideanSpace ℝ (Fin 2)
  | .vertex => 0
  | .ray θ r _ =>
      WithLp.toLp 2 ![r * Real.Angle.cos (θ : Real.Angle), r * Real.Angle.sin (θ : Real.Angle)]

private lemma polarTwoPi_ray_eq (t ρ : ℝ) (hρ : 0 < ρ) :
    polarTwoPi (.ray (t : AddCircle (2 * Real.pi)) ρ hρ) =
      WithLp.toLp 2 ![ρ * Real.cos t, ρ * Real.sin t] := by
  ext j; fin_cases j
  · change ρ * Real.Angle.cos (t : Real.Angle) = ρ * Real.cos t
    rw [Real.Angle.cos_coe]
  · change ρ * Real.Angle.sin (t : Real.Angle) = ρ * Real.sin t
    rw [Real.Angle.sin_coe]

private lemma norm_polarTwoPi (z : Metric.MetricCone (AddCircle (2 * Real.pi))) :
    ‖polarTwoPi z‖ = z.rad := by
  cases z with
  | vertex => simp [polarTwoPi]
  | ray θ r hr =>
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Metric.MetricCone.rad_ray]
    simp only [polarTwoPi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    rw [show (r * Real.Angle.cos θ) ^ 2 + (r * Real.Angle.sin θ) ^ 2 = r ^ 2 by
      linear_combination r ^ 2 * Real.Angle.cos_sq_add_sin_sq (θ : Real.Angle), Real.sqrt_sq hr.le]

private lemma isometry_polarTwoPi : Isometry polarTwoPi := Isometry.of_dist_eq fun x₁ x₂ ↦ by
  cases x₁ with
  | vertex => cases x₂ with
    | vertex => simp [polarTwoPi]
    | ray θ₂ r₂ h₂ =>
      simpa [polarTwoPi, dist_zero_left, Metric.MetricCone.dist_vertex_ray] using
        norm_polarTwoPi (.ray θ₂ r₂ h₂)
  | ray θ₁ r₁ h₁ => cases x₂ with
    | vertex =>
      simpa [polarTwoPi, dist_zero_right, Metric.MetricCone.dist_ray_vertex] using
        norm_polarTwoPi (.ray θ₁ r₁ h₁)
    | ray θ₂ r₂ h₂ =>
      let α₁ : Real.Angle := θ₁; let α₂ : Real.Angle := θ₂; let δ : Real.Angle := α₁ - α₂
      have hd : dist θ₁ θ₂ = |δ.toReal| := by
        rw [dist_eq_norm]
        have habs : |δ.toReal| ≤ |2 * Real.pi| / 2 := by
          rw [abs_of_pos Real.two_pi_pos, mul_div_cancel_left₀ Real.pi two_ne_zero]
          exact Real.Angle.abs_toReal_le_pi δ
        have hnorm := (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').mpr habs
        rwa [show (δ.toReal : AddCircle (2 * Real.pi)) = θ₁ - θ₂ from Real.Angle.coe_toReal δ]
          at hnorm
      have hca : Metric.coneAngle θ₁ θ₂ = |δ.toReal| := by
        rw [Metric.coneAngle_def, hd]; exact min_eq_left (Real.Angle.abs_toReal_le_pi δ)
      have hsub := Real.Angle.cos_add α₁ (-α₂)
      rw [← sub_eq_add_neg, Real.Angle.cos_neg, Real.Angle.sin_neg] at hsub
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Metric.MetricCone.dist_ray_ray, hca,
        Real.cos_abs, Real.Angle.cos_toReal]
      congr 1
      simp only [polarTwoPi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Real.dist_eq, sq_abs]
      linear_combination r₁ ^ 2 * Real.Angle.cos_sq_add_sin_sq α₁ +
        r₂ ^ 2 * Real.Angle.cos_sq_add_sin_sq α₂ + 2 * r₁ * r₂ * hsub

private lemma surjective_polarTwoPi : Function.Surjective polarTwoPi := fun v ↦ by
  by_cases hv : v = 0
  · exact ⟨.vertex, by simp [polarTwoPi, hv]⟩
  · let z : ℂ := ⟨v 0, v 1⟩
    have hz : ‖z‖ = ‖v‖ := by
      rw [Complex.norm_def, Complex.normSq_mk, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      congr 1; simp [sq]
    refine ⟨.ray ((Complex.arg z : ℝ) : AddCircle (2 * Real.pi)) ‖v‖ (norm_pos_iff.mpr hv), ?_⟩
    ext i; fin_cases i
    · change ‖v‖ * Real.Angle.cos (Complex.arg z : Real.Angle) = v 0
      rw [Real.Angle.cos_coe, ← hz]; exact Complex.norm_mul_cos_arg z
    · change ‖v‖ * Real.Angle.sin (Complex.arg z : Real.Angle) = v 1
      rw [Real.Angle.sin_coe, ← hz]; exact Complex.norm_mul_sin_arg z

private lemma sin_half_and_quad_iff {u₀ t : ℝ} (ht : t ∈ Ico u₀ (u₀ + 2 * Real.pi)) :
    (0 ≤ Real.sin (t - u₀) ↔ t ≤ u₀ + Real.pi) ∧
    (0 < Real.sin (t - u₀) ↔ u₀ < t ∧ t < u₀ + Real.pi) ∧
    ((0 ≤ Real.sin (t - u₀) ∧ 0 ≤ Real.cos (t - u₀)) ↔ t ≤ u₀ + Real.pi / 2) ∧
    ((0 < Real.sin (t - u₀) ∧ 0 < Real.cos (t - u₀)) ↔ u₀ < t ∧ t < u₀ + Real.pi / 2) := by
  have h1 : 0 ≤ Real.sin (t - u₀) ↔ t ≤ u₀ + Real.pi := by
    constructor
    · intro hs; by_contra hgt
      have hp : 0 < Real.sin (t - u₀ - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.2])
      rw [Real.sin_sub_pi] at hp; linarith
    · intro hle
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith)
  have h2 : 0 < Real.sin (t - u₀) ↔ u₀ < t ∧ t < u₀ + Real.pi := by
    constructor
    · intro hs
      refine ⟨lt_of_le_of_ne ht.1 fun h ↦ by subst h; simp at hs, ?_⟩
      by_contra hge
      have hn : 0 ≤ Real.sin (t - u₀ - Real.pi) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [ht.2])
      rw [Real.sin_sub_pi] at hn; linarith
    · rintro ⟨a, b⟩
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine ⟨h1, h2, ⟨fun ⟨hs, hc⟩ ↦ ?_, fun hle ↦
      ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [Real.pi_pos]),
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], by linarith⟩⟩⟩,
    ⟨fun ⟨hs, hc⟩ ↦ ⟨(h2.mp hs).1, ?_⟩, fun ⟨a, b⟩ ↦
      ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith [a]) (by linarith [b, Real.pi_pos]),
        Real.cos_pos_of_mem_Ioo ⟨by linarith [a, Real.pi_pos], by linarith [b]⟩⟩⟩⟩
  · have := h1.mp hs; by_contra hgt
    have hp : 0 < Real.sin (t - u₀ - Real.pi / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi_div_two] at hp; linarith [hc]
  · have := (h2.mp hs).2; by_contra hge
    have hn : 0 ≤ Real.sin (t - u₀ - Real.pi / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi_div_two] at hn; linarith [hc]

private lemma mem_addCircle_twoPi_arc_iff {u₀ θ t : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < 2 * Real.pi)
    (ht : t ∈ Ico u₀ (u₀ + 2 * Real.pi)) :
    ((t : AddCircle (2 * Real.pi)) ∈
      (fun u : ℝ ↦ (u : AddCircle (2 * Real.pi))) '' Icc u₀ (u₀ + θ) ↔ t ≤ u₀ + θ) ∧
    ((t : AddCircle (2 * Real.pi)) ∈
      (fun u : ℝ ↦ (u : AddCircle (2 * Real.pi))) '' Icc (u₀ + θ) (u₀ + 2 * Real.pi) ↔
        t = u₀ ∨ u₀ + θ ≤ t) := by
  refine ⟨⟨?_, fun hle ↦ ⟨t, ⟨ht.1, hle⟩, rfl⟩⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨s, hs, hst⟩
    obtain ⟨k, hk⟩ := QuotientAddGroup.eq.mp hst; dsimp at hk; rw [zsmul_eq_mul] at hk
    have : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith [ht.2, hs.1, Real.pi_pos])
    have : -1 < k := by
      exact_mod_cast (show (-1 : ℝ) < k by nlinarith [ht.1, hs.2, hθ_lt, Real.pi_pos])
    have hk0 : k = 0 := by omega
    subst hk0; simp at hk; linarith [hs.2]
  · rintro ⟨s, hs, hst⟩
    obtain ⟨k, hk⟩ := QuotientAddGroup.eq.mp hst; dsimp at hk; rw [zsmul_eq_mul] at hk
    have : k < 1 := by
      exact_mod_cast (show (k : ℝ) < 1 by nlinarith [ht.2, hs.1, hθ_pos, Real.pi_pos])
    have : -1 ≤ k := by exact_mod_cast (show (-1 : ℝ) ≤ k by nlinarith [ht.1, hs.2, Real.pi_pos])
    rcases (by omega : k = 0 ∨ k = -1) with rfl | rfl
    · right; simp at hk; linarith [hs.1]
    · left; simp at hk; linarith [hs.2, ht.1]
  · rintro (ht0 | hge)
    · refine ⟨u₀ + 2 * Real.pi, ⟨by linarith, le_rfl⟩, ?_⟩
      subst ht0; dsimp only; rw [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
    · exact ⟨t, ⟨hge, ht.2.le⟩, rfl⟩

/-- **Flat-chart cone-sector transfer**: given a flat closed-ball chart `ψ` of radius `r` around
`p : X` (`MetricSpace X`) and a planar subset `A ⊆ ℝ²` whose polar rays from
`q₀ ∈ closedBall 0 (r / 4)` characterize membership in `A` and `interior A` on `[u₀, u₀ + θ]`
(for `0 < θ < 2π`), construct a local cone chart at `q = ψ q₀` pulling `ψ '' A` and
`(ψ '' interior A)ᶜ` back to complementary closed sectors of angles `θ` and `2π - θ`. -/
theorem hasConeSectorAngles_of_flatRayPred
    {X : Type*} [MetricSpace X]
    {p q : X} {r θc : ℝ} (hr : 0 < r) (hθc_eq : θc = 2 * Real.pi)
    {ψ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r → X}
    (hψ : Isometry ψ) (hψ0 : ψ ⟨0, Metric.mem_closedBall_self hr.le⟩ = p)
    (hψ_rng : Set.range ψ = Metric.closedBall p r)
    {A : Set (EuclideanSpace ℝ (Fin 2))} {q₀ : EuclideanSpace ℝ (Fin 2)}
    (hq₀_ball : q₀ ∈ Metric.closedBall 0 (r / 4)) (hq₀_mem : q₀ ∈ A) (hq₀_not_int : q₀ ∉ interior A)
    (hq_eq : q = ψ ⟨q₀, Metric.closedBall_subset_closedBall (by linarith) hq₀_ball⟩)
    {u₀ θ R : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < 2 * Real.pi) (hR : 0 < R) (hR_le : R ≤ r / 2)
    (hA_ray : ∀ (t ρ : ℝ), t ∈ Ico u₀ (u₀ + 2 * Real.pi) → 0 < ρ → ρ ≤ R →
      (q₀ + WithLp.toLp 2 ![ρ * Real.cos t, ρ * Real.sin t] ∈ A ↔ t ≤ u₀ + θ) ∧
      (q₀ + WithLp.toLp 2 ![ρ * Real.cos t, ρ * Real.sin t] ∈ interior A ↔
        u₀ < t ∧ t < u₀ + θ)) :
    ∃ (φ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θc)) R → X),
      Isometry φ ∧ φ ⟨.vertex, Metric.mem_closedBall_self hR.le⟩ = q ∧
      Set.range φ = Metric.closedBall q R ∧
      φ ⁻¹' (ψ '' {w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r | w.1 ∈ A}) =
        {z | z.1 ∈ _root_.PolyhedralSurface.coneSector θc u₀ (u₀ + θ)} ∧
      φ ⁻¹' (ψ '' {w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r | w.1 ∈ interior A})ᶜ =
        {z | z.1 ∈ _root_.PolyhedralSurface.coneSector θc (u₀ + θ) (u₀ + θc)} := by
  subst hθc_eq; subst hq_eq
  have hq₀_norm : ‖q₀‖ ≤ r / 4 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hq₀_ball
  have hpt_r : ∀ z : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle (2 * Real.pi))) R,
      q₀ + polarTwoPi z.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r := fun z ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hz : z.1.rad ≤ R := by
      have := Metric.mem_closedBall.mp z.2; rwa [Metric.MetricCone.dist_left_vertex] at this
    calc ‖q₀ + polarTwoPi z.1‖ ≤ ‖q₀‖ + ‖polarTwoPi z.1‖ := norm_add_le _ _
      _ = ‖q₀‖ + z.1.rad := by rw [norm_polarTwoPi]
      _ ≤ r := by linarith
  let φ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle (2 * Real.pi))) R → X :=
    fun z ↦ ψ ⟨q₀ + polarTwoPi z.1, hpt_r z⟩
  have hφ_iso : Isometry φ := Isometry.of_dist_eq fun z₁ z₂ ↦ by
    dsimp only [φ]
    rw [hψ.dist_eq, Subtype.dist_eq, dist_add_left, isometry_polarTwoPi.dist_eq]; rfl
  have hφ_vert : φ ⟨.vertex, Metric.mem_closedBall_self hR.le⟩ =
      ψ ⟨q₀, Metric.closedBall_subset_closedBall (by linarith) hq₀_ball⟩ := by
    dsimp only [φ]; congr 1; exact Subtype.ext (by simp [polarTwoPi])
  have himg : ∀ (S : Set (EuclideanSpace ℝ (Fin 2)))
      (z : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle (2 * Real.pi))) R),
      φ z ∈ ψ '' {w : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r | w.1 ∈ S} ↔
        q₀ + polarTwoPi z.1 ∈ S := fun S z ↦
    ⟨fun ⟨w, hwS, hweq⟩ ↦ by
      have h : w.1 = q₀ + polarTwoPi z.1 := congrArg Subtype.val (hψ.injective hweq)
      exact h ▸ (hwS : w.1 ∈ S),
     fun h ↦ ⟨⟨q₀ + polarTwoPi z.1, hpt_r z⟩, h, rfl⟩⟩
  have hlift : ∀ v : AddCircle (2 * Real.pi),
      ∃ t ∈ Ico u₀ (u₀ + 2 * Real.pi), (t : AddCircle (2 * Real.pi)) = v := fun v ↦ by
    obtain ⟨s, _, rfl⟩ := QuotientAddGroup.mk_surjective v
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let k : ℤ := ⌊(s - u₀) / (2 * Real.pi)⌋
    exact ⟨s - k * (2 * Real.pi),
      ⟨by have := (le_div_iff₀ h2pi).mp (Int.floor_le ((s - u₀) / (2 * Real.pi))); linarith,
        by
          have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((s - u₀) / (2 * Real.pi)))
          linarith⟩,
      QuotientAddGroup.eq.mpr ⟨k, by dsimp; rw [zsmul_eq_mul]; ring⟩⟩
  refine ⟨φ, hφ_iso, hφ_vert, ?_, ?_, ?_⟩
  · ext x; constructor
    · rintro ⟨z, rfl⟩
      rw [Metric.mem_closedBall, ← hφ_vert, hφ_iso.dist_eq]; exact Metric.mem_closedBall.mp z.2
    · intro hx
      have hxp : dist x p ≤ r := by
        have hqp : dist (ψ ⟨q₀, Metric.closedBall_subset_closedBall (by linarith) hq₀_ball⟩) p ≤
            r / 4 := by rw [← hψ0, hψ.dist_eq, Subtype.dist_eq, dist_zero_right]; exact hq₀_norm
        linarith [Metric.mem_closedBall.mp hx,
          dist_triangle x (ψ ⟨q₀, Metric.closedBall_subset_closedBall (by linarith) hq₀_ball⟩) p]
      obtain ⟨w, rfl⟩ := hψ_rng ▸ Metric.mem_closedBall.mpr hxp
      obtain ⟨z0, hz0⟩ := surjective_polarTwoPi (w.1 - q₀)
      have hz0_rad : dist z0 .vertex ≤ R := by
        rw [Metric.MetricCone.dist_left_vertex, ← norm_polarTwoPi, hz0, ← dist_eq_norm]
        have h := Metric.mem_closedBall.mp hx; rwa [hψ.dist_eq, Subtype.dist_eq] at h
      refine ⟨⟨z0, Metric.mem_closedBall.mpr hz0_rad⟩, ?_⟩
      dsimp only [φ]; congr 1; apply Subtype.ext
      change q₀ + polarTwoPi z0 = w.1; rw [hz0, add_sub_cancel]
  · ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, himg]
    cases hz1 : z.1 with
    | vertex => simp [polarTwoPi, hq₀_mem, _root_.PolyhedralSurface.vertex_mem_coneSector]
    | ray v ρ hρ =>
      have hρ_le : ρ ≤ R := by
        have h := Metric.mem_closedBall.mp z.2; rwa [hz1, Metric.MetricCone.dist_ray_vertex] at h
      obtain ⟨t, ht, rfl⟩ := hlift v
      rw [_root_.PolyhedralSurface.ray_mem_coneSector_iff hρ, polarTwoPi_ray_eq t ρ hρ,
        (hA_ray t ρ ht hρ hρ_le).1, (mem_addCircle_twoPi_arc_iff hθ_pos hθ_lt ht).1]
  · ext z; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, himg]
    cases hz1 : z.1 with
    | vertex => simp [polarTwoPi, hq₀_not_int, _root_.PolyhedralSurface.vertex_mem_coneSector]
    | ray v ρ hρ =>
      have hρ_le : ρ ≤ R := by
        have h := Metric.mem_closedBall.mp z.2; rwa [hz1, Metric.MetricCone.dist_ray_vertex] at h
      obtain ⟨t, ht, rfl⟩ := hlift v
      rw [_root_.PolyhedralSurface.ray_mem_coneSector_iff hρ, polarTwoPi_ray_eq t ρ hρ,
        (hA_ray t ρ ht hρ hρ_le).2, (mem_addCircle_twoPi_arc_iff hθ_pos hθ_lt ht).2]
      exact ⟨fun hnot ↦ by
        by_contra h; push Not at h; exact hnot ⟨lt_of_le_of_ne ht.1 (Ne.symm h.1), h.2⟩,
        fun h ⟨h1, h2⟩ ↦ by rcases h with rfl | hge <;> linarith⟩

/-- Counterclockwise axis-aligned square $[0, s]^2 \subseteq \mathbb{R}^2$ as a $4$-sided
`Polygon`. -/
noncomputable def axisSquarePolygon (s : ℝ) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![s, 0],
     WithLp.toLp 2 ![s, s], WithLp.toLp 2 ![0, s]]⟩

/-- Zeroth vertex of `axisSquarePolygon s`: `(0, 0)`. -/
@[simp] theorem axisSquarePolygon_zero (s : ℝ) :
    axisSquarePolygon s 0 = WithLp.toLp 2 ![0, 0] := by
  dsimp [axisSquarePolygon]

/-- First vertex of `axisSquarePolygon s`: `(s, 0)`. -/
@[simp] theorem axisSquarePolygon_one (s : ℝ) :
    axisSquarePolygon s 1 = WithLp.toLp 2 ![s, 0] := by
  dsimp [axisSquarePolygon]

/-- Second vertex of `axisSquarePolygon s`: `(s, s)`. -/
@[simp] theorem axisSquarePolygon_two (s : ℝ) :
    axisSquarePolygon s 2 = WithLp.toLp 2 ![s, s] := by
  dsimp [axisSquarePolygon]

/-- Third vertex of `axisSquarePolygon s`: `(0, s)`. -/
@[simp] theorem axisSquarePolygon_three (s : ℝ) :
    axisSquarePolygon s 3 = WithLp.toLp 2 ![0, s] := by
  dsimp [axisSquarePolygon]

private lemma axisSquarePolygon_coords (s : ℝ) :
    ((axisSquarePolygon s 0) 0 = 0 ∧ (axisSquarePolygon s 0) 1 = 0) ∧
    ((axisSquarePolygon s 1) 0 = s ∧ (axisSquarePolygon s 1) 1 = 0) ∧
    ((axisSquarePolygon s 2) 0 = s ∧ (axisSquarePolygon s 2) 1 = s) ∧
    ((axisSquarePolygon s 3) 0 = 0 ∧ (axisSquarePolygon s 3) 1 = s) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

private lemma axisSquarePolygon_areaForm (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 4) :
    EuclideanGeometry.stdPlaneOrientation.areaForm
        ((axisSquarePolygon s).edgeVec i) (x -ᵥ axisSquarePolygon s i) =
      match i with
      | 0 => s * x 1
      | 1 => s * (s - x 0)
      | 2 => s * (s - x 1)
      | 3 => s * x 0 := by
  have hc := axisSquarePolygon_coords s
  rw [Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub,
    EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
  match i with
  | 0 =>
    change (((axisSquarePolygon s 1) 0 - (axisSquarePolygon s 0) 0) *
        (x 1 - (axisSquarePolygon s 0) 1) -
      ((axisSquarePolygon s 1) 1 - (axisSquarePolygon s 0) 1) *
        (x 0 - (axisSquarePolygon s 0) 0)) = s * x 1
    rw [hc.1.1, hc.1.2, hc.2.1.1, hc.2.1.2]; ring
  | 1 =>
    change (((axisSquarePolygon s 2) 0 - (axisSquarePolygon s 1) 0) *
        (x 1 - (axisSquarePolygon s 1) 1) -
      ((axisSquarePolygon s 2) 1 - (axisSquarePolygon s 1) 1) *
        (x 0 - (axisSquarePolygon s 1) 0)) = s * (s - x 0)
    rw [hc.2.1.1, hc.2.1.2, hc.2.2.1.1, hc.2.2.1.2]; ring
  | 2 =>
    change (((axisSquarePolygon s 3) 0 - (axisSquarePolygon s 2) 0) *
        (x 1 - (axisSquarePolygon s 2) 1) -
      ((axisSquarePolygon s 3) 1 - (axisSquarePolygon s 2) 1) *
        (x 0 - (axisSquarePolygon s 2) 0)) = s * (s - x 1)
    rw [hc.2.2.1.1, hc.2.2.1.2, hc.2.2.2.1, hc.2.2.2.2]; ring
  | 3 =>
    change (((axisSquarePolygon s 0) 0 - (axisSquarePolygon s 3) 0) *
        (x 1 - (axisSquarePolygon s 3) 1) -
      ((axisSquarePolygon s 0) 1 - (axisSquarePolygon s 3) 1) *
        (x 0 - (axisSquarePolygon s 3) 0)) = s * x 0
    rw [hc.2.2.2.1, hc.2.2.2.2, hc.1.1, hc.1.2]; ring

/-- For $s > 0$, `axisSquarePolygon s` is strictly positively convex with respect to
`EuclideanGeometry.stdPlaneOrientation`. -/
theorem isStrictlyPosConvex_axisSquarePolygon {s : ℝ} (hs : 0 < s) :
    (axisSquarePolygon s).IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation := by
  rw [Polygon.isStrictlyPosConvex_iff]
  refine ⟨by omega, fun i k hki hkr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, axisSquarePolygon_areaForm]
  have hc := axisSquarePolygon_coords s
  match i, k with
  | 0, 0 | 0, 1 | 1, 1 | 1, 2 | 2, 2 | 2, 3 | 3, 3 | 3, 0 =>
    simp [finRotate_apply] at hki hkr
  | 0, 2 => rw [hc.2.2.1.2]; nlinarith
  | 0, 3 => rw [hc.2.2.2.2]; nlinarith
  | 1, 0 => rw [hc.1.1]; nlinarith
  | 1, 3 => rw [hc.2.2.2.1]; nlinarith
  | 2, 0 => rw [hc.1.2]; nlinarith
  | 2, 1 => rw [hc.2.1.2]; nlinarith
  | 3, 1 => rw [hc.2.1.1]; nlinarith
  | 3, 2 => rw [hc.2.2.1.1]; nlinarith

/-- Half-plane coordinate characterization of the convex hull of `axisSquarePolygon s`. -/
theorem mem_hull_axisSquarePolygon_iff {s : ℝ} (hs : 0 < s) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ (axisSquarePolygon s).hull ℝ ↔ 0 ≤ x 0 ∧ x 0 ≤ s ∧ 0 ≤ x 1 ∧ x 1 ≤ s := by
  have hconv := isStrictlyPosConvex_axisSquarePolygon hs
  rw [hconv.hull_eq_iInter_closedEdgeHalfPlane, Set.mem_iInter]
  refine ⟨fun hx ↦ ?_, fun ⟨a, b, c, d⟩ i ↦ ?_⟩
  · have a0 := Polygon.mem_closedEdgeHalfPlane_iff.mp (hx 0)
    have a1 := Polygon.mem_closedEdgeHalfPlane_iff.mp (hx 1)
    have a2 := Polygon.mem_closedEdgeHalfPlane_iff.mp (hx 2)
    have a3 := Polygon.mem_closedEdgeHalfPlane_iff.mp (hx 3)
    rw [axisSquarePolygon_areaForm] at a0 a1 a2 a3
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rw [Polygon.mem_closedEdgeHalfPlane_iff, axisSquarePolygon_areaForm]
    match i with
    | 0 | 1 | 2 | 3 => nlinarith [a, b, c, d]

/-- Coordinate characterization of the interior of the convex hull of `axisSquarePolygon s`. -/
theorem mem_interior_hull_axisSquarePolygon_iff {s : ℝ} (hs : 0 < s)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ interior ((axisSquarePolygon s).hull ℝ) ↔ 0 < x 0 ∧ x 0 < s ∧ 0 < x 1 ∧ x 1 < s := by
  have hconv := isStrictlyPosConvex_axisSquarePolygon hs
  rw [hconv.interior_hull_eq_iInter_openEdgeHalfPlane, Set.mem_iInter]
  refine ⟨fun hx ↦ ?_, fun ⟨a, b, c, d⟩ i ↦ ?_⟩
  · have a0 := Polygon.mem_openEdgeHalfPlane_iff.mp (hx 0)
    have a1 := Polygon.mem_openEdgeHalfPlane_iff.mp (hx 1)
    have a2 := Polygon.mem_openEdgeHalfPlane_iff.mp (hx 2)
    have a3 := Polygon.mem_openEdgeHalfPlane_iff.mp (hx 3)
    rw [axisSquarePolygon_areaForm] at a0 a1 a2 a3
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rw [Polygon.mem_openEdgeHalfPlane_iff, axisSquarePolygon_areaForm]
    match i with
    | 0 | 1 | 2 | 3 => nlinarith [a, b, c, d]

private def AxisSquareSectorAt (s θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ u₀ R : ℝ, 0 < R ∧ R ≤ s / 4 ∧
    ∀ (t ρ : ℝ), t ∈ Ico u₀ (u₀ + 2 * Real.pi) → 0 < ρ → ρ ≤ R →
      ((0 ≤ (x + WithLp.toLp 2 ![ρ * Real.cos t, ρ * Real.sin t]) 0 ∧
        (x + WithLp.toLp 2 ![ρ * Real.cos t, ρ * Real.sin t]) 0 ≤ s ∧
        0 ≤ (x + WithLp.toLp 2 ![ρ * Real.cos t, ρ * Real.sin t]) 1 ∧
        (x + WithLp.toLp 2 ![ρ * Real.cos t, ρ * Real.sin t]) 1 ≤ s) ↔ t ≤ u₀ + θ) ∧
      ((0 < (x + WithLp.toLp 2 ![ρ * Real.cos t, ρ * Real.sin t]) 0 ∧
        (x + WithLp.toLp 2 ![ρ * Real.cos t, ρ * Real.sin t]) 0 < s ∧
        0 < (x + WithLp.toLp 2 ![ρ * Real.cos t, ρ * Real.sin t]) 1 ∧
        (x + WithLp.toLp 2 ![ρ * Real.cos t, ρ * Real.sin t]) 1 < s) ↔
          u₀ < t ∧ t < u₀ + θ)

private lemma axisSquarePolygon_corner_sector {s : ℝ} (hs : 0 < s) (i : Fin 4) :
    AxisSquareSectorAt s (Real.pi / 2) (axisSquarePolygon s i) := by
  have hmk : ∀ (x : EuclideanSpace ℝ (Fin 2)) (u₀ : ℝ) (a b : ℝ → ℝ),
      (∀ t, a t = Real.cos (t - u₀) ∧ b t = Real.sin (t - u₀)) →
      (∀ t ρ, 0 < ρ → ρ ≤ s / 4 →
        ((0 ≤ x 0 + ρ * Real.cos t ∧ x 0 + ρ * Real.cos t ≤ s ∧
          0 ≤ x 1 + ρ * Real.sin t ∧ x 1 + ρ * Real.sin t ≤ s) ↔ 0 ≤ a t ∧ 0 ≤ b t) ∧
        ((0 < x 0 + ρ * Real.cos t ∧ x 0 + ρ * Real.cos t < s ∧
          0 < x 1 + ρ * Real.sin t ∧ x 1 + ρ * Real.sin t < s) ↔ 0 < a t ∧ 0 < b t)) →
      AxisSquareSectorAt s (Real.pi / 2) x := fun x u₀ a b hab hiff ↦
    ⟨u₀, s / 4, by positivity, le_rfl, fun t ρ ht hρ hρR ↦ by
      simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [(hiff t ρ hρ hρR).1, (hiff t ρ hρ hρR).2, (hab t).1, (hab t).2,
        and_comm (a := 0 ≤ Real.cos _), and_comm (a := 0 < Real.cos _)]
      exact ⟨(sin_half_and_quad_iff ht).2.2.1, (sin_half_and_quad_iff ht).2.2.2⟩⟩
  have hneg_le : ∀ {ρ c : ℝ}, 0 < ρ → (s + ρ * c ≤ s ↔ 0 ≤ -c) := fun {ρ c} hρ ↦ by
    constructor
    · intro h; exact neg_nonneg.mpr (nonpos_of_mul_nonpos_right (by linarith) hρ)
    · intro h; linarith [mul_nonneg hρ.le h]
  have hneg_lt : ∀ {ρ c : ℝ}, 0 < ρ → (s + ρ * c < s ↔ 0 < -c) := fun {ρ c} hρ ↦ by
    constructor
    · intro h; exact neg_pos.mpr (neg_of_mul_neg_right (by linarith) hρ.le)
    · intro h; linarith [mul_pos hρ h]
  have hc := axisSquarePolygon_coords s
  match i with
  | 0 =>
    refine hmk (axisSquarePolygon s 0) 0 Real.cos Real.sin (fun t ↦ by simp) fun t ρ hρ hρR ↦ ?_
    rw [hc.1.1, hc.1.2, zero_add, zero_add]
    have h1 : ρ * Real.cos t < s := by nlinarith [Real.cos_le_one t]
    have h2 : ρ * Real.sin t < s := by nlinarith [Real.sin_le_one t]
    exact ⟨⟨fun ⟨a, _, b, _⟩ ↦ ⟨nonneg_of_mul_nonneg_right a hρ, nonneg_of_mul_nonneg_right b hρ⟩,
        fun ⟨a, b⟩ ↦ ⟨mul_nonneg hρ.le a, h1.le, mul_nonneg hρ.le b, h2.le⟩⟩,
      ⟨fun ⟨a, _, b, _⟩ ↦ ⟨pos_of_mul_pos_right a hρ.le, pos_of_mul_pos_right b hρ.le⟩,
        fun ⟨a, b⟩ ↦ ⟨mul_pos hρ a, h1, mul_pos hρ b, h2⟩⟩⟩
  | 1 =>
    refine hmk (axisSquarePolygon s 1) (Real.pi / 2) Real.sin (fun t ↦ -Real.cos t)
      (fun t ↦ ⟨(Real.cos_sub_pi_div_two t).symm, (Real.sin_sub_pi_div_two t).symm⟩)
      fun t ρ hρ hρR ↦ ?_
    rw [hc.2.1.1, hc.2.1.2, zero_add]
    have h1 : 0 < s + ρ * Real.cos t := by nlinarith [Real.neg_one_le_cos t]
    have h2 : ρ * Real.sin t < s := by nlinarith [Real.sin_le_one t]
    exact ⟨⟨fun ⟨_, a, b, _⟩ ↦ ⟨nonneg_of_mul_nonneg_right b hρ, (hneg_le hρ).mp a⟩,
        fun ⟨a, b⟩ ↦ ⟨h1.le, (hneg_le hρ).mpr b, mul_nonneg hρ.le a, h2.le⟩⟩,
      ⟨fun ⟨_, a, b, _⟩ ↦ ⟨pos_of_mul_pos_right b hρ.le, (hneg_lt hρ).mp a⟩,
        fun ⟨a, b⟩ ↦ ⟨h1, (hneg_lt hρ).mpr b, mul_pos hρ a, h2⟩⟩⟩
  | 2 =>
    refine hmk (axisSquarePolygon s 2) Real.pi (fun t ↦ -Real.cos t) (fun t ↦ -Real.sin t)
      (fun t ↦ ⟨(Real.cos_sub_pi t).symm, (Real.sin_sub_pi t).symm⟩) fun t ρ hρ hρR ↦ ?_
    rw [hc.2.2.1.1, hc.2.2.1.2]
    have h1 : 0 < s + ρ * Real.cos t := by nlinarith [Real.neg_one_le_cos t]
    have h2 : 0 < s + ρ * Real.sin t := by nlinarith [Real.neg_one_le_sin t]
    exact ⟨⟨fun ⟨_, a, _, b⟩ ↦ ⟨(hneg_le hρ).mp a, (hneg_le hρ).mp b⟩,
        fun ⟨a, b⟩ ↦ ⟨h1.le, (hneg_le hρ).mpr a, h2.le, (hneg_le hρ).mpr b⟩⟩,
      ⟨fun ⟨_, a, _, b⟩ ↦ ⟨(hneg_lt hρ).mp a, (hneg_lt hρ).mp b⟩,
        fun ⟨a, b⟩ ↦ ⟨h1, (hneg_lt hρ).mpr a, h2, (hneg_lt hρ).mpr b⟩⟩⟩
  | 3 =>
    refine hmk (axisSquarePolygon s 3) (-Real.pi / 2) (fun t ↦ -Real.sin t) Real.cos
      (fun t ↦ ⟨by rw [show t - -Real.pi / 2 = t + Real.pi / 2 by ring, Real.cos_add_pi_div_two],
        by rw [show t - -Real.pi / 2 = t + Real.pi / 2 by ring, Real.sin_add_pi_div_two]⟩)
      fun t ρ hρ hρR ↦ ?_
    rw [hc.2.2.2.1, hc.2.2.2.2, zero_add]
    have h1 : ρ * Real.cos t < s := by nlinarith [Real.cos_le_one t]
    have h2 : 0 < s + ρ * Real.sin t := by nlinarith [Real.neg_one_le_sin t]
    exact ⟨⟨fun ⟨a, _, _, b⟩ ↦ ⟨(hneg_le hρ).mp b, nonneg_of_mul_nonneg_right a hρ⟩,
        fun ⟨a, b⟩ ↦ ⟨mul_nonneg hρ.le b, h1.le, h2.le, (hneg_le hρ).mpr a⟩⟩,
      ⟨fun ⟨a, _, _, b⟩ ↦ ⟨(hneg_lt hρ).mp b, pos_of_mul_pos_right a hρ.le⟩,
        fun ⟨a, b⟩ ↦ ⟨mul_pos hρ b, h1, h2, (hneg_lt hρ).mpr a⟩⟩⟩

private lemma axisSquarePolygon_edge_sector {s : ℝ} (hs : 0 < s) {x : EuclideanSpace ℝ (Fin 2)}
    (hm : 0 ≤ x 0 ∧ x 0 ≤ s ∧ 0 ≤ x 1 ∧ x 1 ≤ s) (hb : x 0 = 0 ∨ x 0 = s ∨ x 1 = 0 ∨ x 1 = s)
    (hmem : x ∉ Set.range (axisSquarePolygon s)) :
    AxisSquareSectorAt s Real.pi x := by
  have hc := axisSquarePolygon_coords s
  have hnv : ∀ i : Fin 4, x ≠ axisSquarePolygon s i := fun i h ↦ hmem ⟨i, h.symm⟩
  have hnot : ∀ a b : ℝ, (a = 0 ∨ a = s) → (b = 0 ∨ b = s) → ¬(x 0 = a ∧ x 1 = b) := by
    rintro a b (rfl | rfl) (rfl | rfl) ⟨h0, h1⟩
    · exact hnv 0 (by ext j; fin_cases j <;> simp [h0, h1])
    · exact hnv 3 (by ext j; fin_cases j <;> simp [h0, h1])
    · exact hnv 1 (by ext j; fin_cases j <;> simp [h0, h1])
    · exact hnv 2 (by ext j; fin_cases j <;> simp [h0, h1])
  have hneg_le : ∀ {ρ c : ℝ}, 0 < ρ → (s + ρ * c ≤ s ↔ 0 ≤ -c) := fun {ρ c} hρ ↦
    ⟨fun h ↦ neg_nonneg.mpr (nonpos_of_mul_nonpos_right (by linarith) hρ),
     fun h ↦ by linarith [mul_nonneg hρ.le h]⟩
  have hneg_lt : ∀ {ρ c : ℝ}, 0 < ρ → (s + ρ * c < s ↔ 0 < -c) := fun {ρ c} hρ ↦
    ⟨fun h ↦ neg_pos.mpr (neg_of_mul_neg_right (by linarith) hρ.le),
     fun h ↦ by linarith [mul_pos hρ h]⟩
  have hedge : ∀ (u₀ R : ℝ) (f : ℝ → ℝ), 0 < R → R ≤ s / 4 →
      (∀ t, f t = Real.sin (t - u₀)) →
      (∀ t ρ, 0 < ρ → ρ ≤ R →
        ((0 ≤ x 0 + ρ * Real.cos t ∧ x 0 + ρ * Real.cos t ≤ s ∧
          0 ≤ x 1 + ρ * Real.sin t ∧ x 1 + ρ * Real.sin t ≤ s) ↔ 0 ≤ f t) ∧
        ((0 < x 0 + ρ * Real.cos t ∧ x 0 + ρ * Real.cos t < s ∧
          0 < x 1 + ρ * Real.sin t ∧ x 1 + ρ * Real.sin t < s) ↔ 0 < f t)) →
      AxisSquareSectorAt s Real.pi x := fun u₀ R f hR0 hRs hf hiff ↦
    ⟨u₀, R, hR0, hRs, fun t ρ ht hρ hρR ↦ by
      simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [(hiff t ρ hρ hρR).1, (hiff t ρ hρ hρR).2, hf t]
      exact ⟨(sin_half_and_quad_iff ht).1, (sin_half_and_quad_iff ht).2.1⟩⟩
  rcases hb with hx0 | hx0 | hx1 | hx1
  · have h1p : 0 < x 1 :=
      lt_of_le_of_ne hm.2.2.1 fun h ↦ hnot 0 0 (Or.inl rfl) (Or.inl rfl) ⟨hx0, h.symm⟩
    have h1l : x 1 < s :=
      lt_of_le_of_ne hm.2.2.2 fun h ↦ hnot 0 s (Or.inl rfl) (Or.inr rfl) ⟨hx0, h⟩
    refine hedge (-Real.pi / 2) (min (s / 4) (min (x 1 / 2) ((s - x 1) / 2))) Real.cos
      (lt_min (by positivity) (lt_min (by positivity) (by linarith))) (min_le_left _ _)
      (fun t ↦ by rw [show t - -Real.pi / 2 = t + Real.pi / 2 by ring, Real.sin_add_pi_div_two])
      fun t ρ hρ hρR ↦ ?_
    rw [hx0, zero_add]
    have ha : ρ * Real.cos t < s := by
      have hρs : ρ ≤ s / 4 := hρR.trans (min_le_left _ _)
      nlinarith [Real.cos_le_one t]
    have hb1 : 0 < x 1 + ρ * Real.sin t := by
      have hρx : ρ ≤ x 1 / 2 := (hρR.trans (min_le_right _ _)).trans (min_le_left _ _)
      nlinarith [Real.neg_one_le_sin t]
    have hb2 : x 1 + ρ * Real.sin t < s := by
      have hρsx : ρ ≤ (s - x 1) / 2 := (hρR.trans (min_le_right _ _)).trans (min_le_right _ _)
      nlinarith [Real.sin_le_one t]
    exact ⟨⟨fun ⟨a, _, _, _⟩ ↦ nonneg_of_mul_nonneg_right a hρ,
        fun a ↦ ⟨mul_nonneg hρ.le a, ha.le, hb1.le, hb2.le⟩⟩,
      ⟨fun ⟨a, _, _, _⟩ ↦ pos_of_mul_pos_right a hρ.le, fun a ↦ ⟨mul_pos hρ a, ha, hb1, hb2⟩⟩⟩
  · have h1p : 0 < x 1 :=
      lt_of_le_of_ne hm.2.2.1 fun h ↦ hnot s 0 (Or.inr rfl) (Or.inl rfl) ⟨hx0, h.symm⟩
    have h1l : x 1 < s :=
      lt_of_le_of_ne hm.2.2.2 fun h ↦ hnot s s (Or.inr rfl) (Or.inr rfl) ⟨hx0, h⟩
    refine hedge (Real.pi / 2) (min (s / 4) (min (x 1 / 2) ((s - x 1) / 2))) (fun t ↦ -Real.cos t)
      (lt_min (by positivity) (lt_min (by positivity) (by linarith))) (min_le_left _ _)
      (fun t ↦ (Real.sin_sub_pi_div_two t).symm) fun t ρ hρ hρR ↦ ?_
    rw [hx0]
    have ha : 0 < s + ρ * Real.cos t := by
      have hρs : ρ ≤ s / 4 := hρR.trans (min_le_left _ _)
      nlinarith [Real.neg_one_le_cos t]
    have hb1 : 0 < x 1 + ρ * Real.sin t := by
      have hρx : ρ ≤ x 1 / 2 := (hρR.trans (min_le_right _ _)).trans (min_le_left _ _)
      nlinarith [Real.neg_one_le_sin t]
    have hb2 : x 1 + ρ * Real.sin t < s := by
      have hρsx : ρ ≤ (s - x 1) / 2 := (hρR.trans (min_le_right _ _)).trans (min_le_right _ _)
      nlinarith [Real.sin_le_one t]
    exact ⟨⟨fun ⟨_, a, _, _⟩ ↦ (hneg_le hρ).mp a,
        fun a ↦ ⟨ha.le, (hneg_le hρ).mpr a, hb1.le, hb2.le⟩⟩,
      ⟨fun ⟨_, a, _, _⟩ ↦ (hneg_lt hρ).mp a, fun a ↦ ⟨ha, (hneg_lt hρ).mpr a, hb1, hb2⟩⟩⟩
  · have h0p : 0 < x 0 :=
      lt_of_le_of_ne hm.1 fun h ↦ hnot 0 0 (Or.inl rfl) (Or.inl rfl) ⟨h.symm, hx1⟩
    have h0l : x 0 < s :=
      lt_of_le_of_ne hm.2.1 fun h ↦ hnot s 0 (Or.inr rfl) (Or.inl rfl) ⟨h, hx1⟩
    refine hedge 0 (min (s / 4) (min (x 0 / 2) ((s - x 0) / 2))) Real.sin
      (lt_min (by positivity) (lt_min (by positivity) (by linarith))) (min_le_left _ _)
      (fun t ↦ by simp) fun t ρ hρ hρR ↦ ?_
    rw [hx1, zero_add]
    have ha1 : 0 < x 0 + ρ * Real.cos t := by
      have hρx : ρ ≤ x 0 / 2 := (hρR.trans (min_le_right _ _)).trans (min_le_left _ _)
      nlinarith [Real.neg_one_le_cos t]
    have ha2 : x 0 + ρ * Real.cos t < s := by
      have hρsx : ρ ≤ (s - x 0) / 2 := (hρR.trans (min_le_right _ _)).trans (min_le_right _ _)
      nlinarith [Real.cos_le_one t]
    have hb' : ρ * Real.sin t < s := by
      have hρs : ρ ≤ s / 4 := hρR.trans (min_le_left _ _)
      nlinarith [Real.sin_le_one t]
    exact ⟨⟨fun ⟨_, _, a, _⟩ ↦ nonneg_of_mul_nonneg_right a hρ,
        fun a ↦ ⟨ha1.le, ha2.le, mul_nonneg hρ.le a, hb'.le⟩⟩,
      ⟨fun ⟨_, _, a, _⟩ ↦ pos_of_mul_pos_right a hρ.le, fun a ↦ ⟨ha1, ha2, mul_pos hρ a, hb'⟩⟩⟩
  · have h0p : 0 < x 0 :=
      lt_of_le_of_ne hm.1 fun h ↦ hnot 0 s (Or.inl rfl) (Or.inr rfl) ⟨h.symm, hx1⟩
    have h0l : x 0 < s :=
      lt_of_le_of_ne hm.2.1 fun h ↦ hnot s s (Or.inr rfl) (Or.inr rfl) ⟨h, hx1⟩
    refine hedge Real.pi (min (s / 4) (min (x 0 / 2) ((s - x 0) / 2))) (fun t ↦ -Real.sin t)
      (lt_min (by positivity) (lt_min (by positivity) (by linarith))) (min_le_left _ _)
      (fun t ↦ (Real.sin_sub_pi t).symm) fun t ρ hρ hρR ↦ ?_
    rw [hx1]
    have ha1 : 0 < x 0 + ρ * Real.cos t := by
      have hρx : ρ ≤ x 0 / 2 := (hρR.trans (min_le_right _ _)).trans (min_le_left _ _)
      nlinarith [Real.neg_one_le_cos t]
    have ha2 : x 0 + ρ * Real.cos t < s := by
      have hρsx : ρ ≤ (s - x 0) / 2 := (hρR.trans (min_le_right _ _)).trans (min_le_right _ _)
      nlinarith [Real.cos_le_one t]
    have hb' : 0 < s + ρ * Real.sin t := by
      have hρs : ρ ≤ s / 4 := hρR.trans (min_le_left _ _)
      nlinarith [Real.neg_one_le_sin t]
    exact ⟨⟨fun ⟨_, _, _, a⟩ ↦ (hneg_le hρ).mp a,
        fun a ↦ ⟨ha1.le, ha2.le, hb'.le, (hneg_le hρ).mpr a⟩⟩,
      ⟨fun ⟨_, _, _, a⟩ ↦ (hneg_lt hρ).mp a, fun a ↦ ⟨ha1, ha2, hb', (hneg_lt hρ).mpr a⟩⟩⟩

/-- Local polar-sector characterization at every boundary point of `axisSquarePolygon s`
(opening angle $\pi/2$ at the four corners and $\pi$ along the four open edges). -/
theorem axisSquarePolygon_local_sector {s : ℝ} (hs : 0 < s) {x : EuclideanSpace ℝ (Fin 2)}
    (hm : 0 ≤ x 0 ∧ x 0 ≤ s ∧ 0 ≤ x 1 ∧ x 1 ≤ s) (hb : x 0 = 0 ∨ x 0 = s ∨ x 1 = 0 ∨ x 1 = s) :
    let θ : ℝ := if x ∈ Set.range (axisSquarePolygon s) then Real.pi / 2 else Real.pi
    ∃ u₀ R : ℝ, 0 < R ∧ R ≤ s / 4 ∧
      ∀ (t ρ : ℝ), t ∈ Ico u₀ (u₀ + 2 * Real.pi) → 0 < ρ → ρ ≤ R →
        ((0 ≤ (x + WithLp.toLp 2 ![ρ * Real.cos t, ρ * Real.sin t]) 0 ∧
          (x + WithLp.toLp 2 ![ρ * Real.cos t, ρ * Real.sin t]) 0 ≤ s ∧
          0 ≤ (x + WithLp.toLp 2 ![ρ * Real.cos t, ρ * Real.sin t]) 1 ∧
          (x + WithLp.toLp 2 ![ρ * Real.cos t, ρ * Real.sin t]) 1 ≤ s) ↔ t ≤ u₀ + θ) ∧
        ((0 < (x + WithLp.toLp 2 ![ρ * Real.cos t, ρ * Real.sin t]) 0 ∧
          (x + WithLp.toLp 2 ![ρ * Real.cos t, ρ * Real.sin t]) 0 < s ∧
          0 < (x + WithLp.toLp 2 ![ρ * Real.cos t, ρ * Real.sin t]) 1 ∧
          (x + WithLp.toLp 2 ![ρ * Real.cos t, ρ * Real.sin t]) 1 < s) ↔
            u₀ < t ∧ t < u₀ + θ) := by
  dsimp only
  by_cases hmem : x ∈ Set.range (axisSquarePolygon s)
  · simp only [hmem, ↓reduceIte]
    rcases hmem with ⟨i, rfl⟩
    exact axisSquarePolygon_corner_sector hs i
  · simp only [hmem, ↓reduceIte]
    exact axisSquarePolygon_edge_sector hs hm hb hmem

end PaperLib.PolyhedralSurface
