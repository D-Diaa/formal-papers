module

public import PaperLib.Geometry.Metric.GeodesicConvexity
public import PaperLib.Geometry.Metric.MetricCone
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Euclidean Cone Sectors, Apex Avoidance, and Geodesic Compactness

This module establishes general metric and convex-geometric theorems for two-dimensional Euclidean
cones `Metric.MetricCone (AddCircle θ)`, local cone-chart balls, sequential compactness of geodesic
segments, cylindrical collar rims, and removable boundary local geodesic arcs:

1. **Geodesically convex subspaces (`Metric.IsGeodesicallyConvex`)**:
   - Subtype shortest-path equivalence `isGeodesicSegment_subtype_iff`, preimage convexity
     equivalence `IsGeodesicallyConvex.isGeodesicallyConvex_preimage_subtype_iff`, and
     ambient-vs-intrinsic geodesic convex hull identity
     `IsGeodesicallyConvex.geodesicConvexHull_eq_image_subtype`.
2. **Radial convexity and positive-curvature cone apex avoidance**:
   - `Metric.IsGeodesicSegment.rad_le_affine`: along any shortest geodesic segment in
     `Metric.MetricCone Y`, `(γ t).rad ≤ (1 - t) * x.rad + t * y.rad` for `t ∈ [0, 1]`.
   - Geodesic convexity of open and closed apex balls
     (`Metric.isGeodesicallyConvex_closedBall_vertex`,
     `Metric.isGeodesicallyConvex_ball_vertex`).
   - Positive-curvature apex avoidance (`MetricCone.vertex_notMem_geodesicSegment_Ioo_of_lt_two_pi`,
     `Metric.not_geodesicSegment_interior_through_coneApex`,
     `Metric.mem_geodesicExtremePoints_of_coneChart_lt_two_pi`,
     `Metric.IsGeodesicallyConvex.diff_coneApex_of_lt_two_pi`): when $0 < \theta < 2\pi$, no
     shortest geodesic segment between distinct points passes through the cone apex at
     $t \in (0, 1)$.
3. **Flat cone polar isometry, sector embeddings, and small-ball (`r / 3`) convexity transfer**:
   - `Metric.metricConeTwoPiIsometryEquivPlane`: global polar isometric equivalence
     `Metric.MetricCone (AddCircle (2 * Real.pi)) ≃ᵢ EuclideanSpace ℝ (Fin 2)`.
   - `Metric.isometry_coneSectorToAddCircle` and `Metric.isometry_coneSectorToPlane`: global
     isometries of `Metric.MetricCone (Icc a (a + Δ))` into `Metric.MetricCone (AddCircle θ)` and
     `EuclideanSpace ℝ (Fin 2)` when $0 \le \Delta \le \min(\theta / 2, \pi)$.
   - Small-ball (`ρ ≤ r / 3`) shortest-path confinement, geodesic convexity of local cone-chart
     balls, and Euclidean `Convex ℝ` transfer in flat charts (`θ = 2π`).
4. **Arzelà--Ascoli sequential compactness of geodesic segments, collar rims, and boundary arcs**:
   - `Metric.exists_subseq_isGeodesicSegment_of_tendsto` and
     `Metric.IsWeaklyGeodesicallyConvex.closure` on compact metric spaces.
   - Geodesic convexity of cylindrical collar rims `Y × {0} ⊆ WithLp 2 (Y × Ici 0)` and half-spaces
     `{p : WithLp 2 (Y × ℝ) | p.snd ≤ 0}`.
   - Subdivision counterexample (`Metric.exists_subdivision_hull_eq_not_subset`) and removable-arc
     exclusion (`Metric.disjoint_openArc_geodesicConvexHull_of_sdiff_convex`) for boundary local
     geodesic arcs.

## Main declarations

- `Metric.isGeodesicSegment_subtype_iff`,
  `Metric.IsGeodesicallyConvex.geodesicConvexHull_eq_image_subtype`
- `Metric.IsGeodesicSegment.rad_le_affine`,
  `Metric.isGeodesicallyConvex_closedBall_vertex`,
  `Metric.isGeodesicallyConvex_ball_vertex`
- `Metric.MetricCone.vertex_notMem_geodesicSegment_Ioo_of_lt_two_pi`,
  `Metric.not_geodesicSegment_interior_through_coneApex`,
  `Metric.mem_geodesicExtremePoints_of_coneChart_lt_two_pi`,
  `Metric.IsGeodesicallyConvex.diff_coneApex_of_lt_two_pi`
- `Metric.metricConeTwoPiIsometryEquivPlane`,
  `Metric.isometry_coneSectorToAddCircle`,
  `Metric.isometry_coneSectorToPlane`,
  `Metric.isGeodesicallyConvex_closedBall_of_coneChart`,
  `Metric.convex_preimage_of_flatBallChart`
- `Metric.exists_subseq_isGeodesicSegment_of_tendsto`,
  `Metric.IsWeaklyGeodesicallyConvex.closure`,
  `Metric.isGeodesicallyConvex_rim_withLp_ici`,
  `Metric.isGeodesicallyConvex_nonpos_withLp_real`,
  `Metric.exists_subdivision_hull_eq_not_subset`,
  `Metric.disjoint_openArc_geodesicConvexHull_of_sdiff_convex`
-/

public section

open Set Filter Topology
open scoped ENNReal NNReal

namespace Metric

/-! ### 1. Geodesic Convexity on Geodesically Convex Subspaces -/

section SubtypeGeodesicConvex

variable {X : Type*} [PseudoMetricSpace X]

/-- A curve in a subset $A \subseteq X$ is a shortest geodesic segment in the subtype `A` iff its
composition with `Subtype.val` is a shortest geodesic segment in `X`. -/
theorem isGeodesicSegment_subtype_iff {A : Set X} {σ : ℝ → A} {a b : A} :
    TauCeti.IsGeodesicSegment σ a b ↔
      TauCeti.IsGeodesicSegment (Subtype.val ∘ σ) a.1 b.1 := by
  constructor
  · exact fun h ↦ h.comp_isometry isometry_subtype_coe
  · intro h
    refine ⟨Subtype.ext h.source, Subtype.ext h.target, fun s hs t ht ↦ ?_⟩
    exact h.dist_eq s hs t ht

/-- Restricting a shortest geodesic segment in `X` with endpoints in a geodesically convex set `A`
produces a shortest geodesic segment in the subtype `A`. -/
noncomputable def IsGeodesicallyConvex.restrictSegment {A : Set X} (hA : IsGeodesicallyConvex A)
    {γ : ℝ → X} {a b : A} (hγ : TauCeti.IsGeodesicSegment γ a.1 b.1) (t : ℝ) : A :=
  by
    classical
    exact if ht : t ∈ Icc (0 : ℝ) 1 then ⟨γ t, isGeodesicallyConvex_iff.mp hA hγ a.2 b.2 t ht⟩
    else a

theorem IsGeodesicallyConvex.coe_restrictSegment_of_mem {A : Set X} (hA : IsGeodesicallyConvex A)
    {γ : ℝ → X} {a b : A} (hγ : TauCeti.IsGeodesicSegment γ a.1 b.1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (hA.restrictSegment hγ t).1 = γ t := by
  classical
  simp [IsGeodesicallyConvex.restrictSegment, ht]

theorem IsGeodesicallyConvex.isGeodesicSegment_restrictSegment {A : Set X}
    (hA : IsGeodesicallyConvex A) {γ : ℝ → X} {a b : A}
    (hγ : TauCeti.IsGeodesicSegment γ a.1 b.1) :
    TauCeti.IsGeodesicSegment (hA.restrictSegment hγ) a b := by
  rw [isGeodesicSegment_subtype_iff]
  exact hγ.congr fun t ht ↦ hA.coe_restrictSegment_of_mem hγ ht

/-- If $B \subseteq A$ and $A$ is geodesically convex in `X`, then $B$ is geodesically convex in `X`
iff `Subtype.val ⁻¹' B` is geodesically convex in the subtype `A`. -/
theorem IsGeodesicallyConvex.isGeodesicallyConvex_preimage_subtype_iff {A B : Set X}
    (hA : IsGeodesicallyConvex A) (hBA : B ⊆ A) :
    IsGeodesicallyConvex B ↔ IsGeodesicallyConvex (Subtype.val ⁻¹' B : Set A) := by
  rw [isGeodesicallyConvex_iff, isGeodesicallyConvex_iff]
  constructor
  · intro hB σ a b hσ ha hb t ht
    exact hB (isGeodesicSegment_subtype_iff.mp hσ) ha hb t ht
  · intro hpre γ x y hγ hx hy t ht
    let a : A := ⟨x, hBA hx⟩
    let b : A := ⟨y, hBA hy⟩
    have hmem : hA.restrictSegment hγ t ∈ (Subtype.val ⁻¹' B : Set A) :=
      hpre (hA.isGeodesicSegment_restrictSegment (a := a) (b := b) hγ) hx hy t ht
    simpa [hA.coe_restrictSegment_of_mem (a := a) (b := b) hγ ht] using hmem

/-- **Intrinsic subspace hull reduction**: if $A \subseteq X$ is geodesically convex and
$S \subseteq A$, then `geodesicConvexHull S` in `X` equals the image of the intrinsic geodesic
convex hull of `Subtype.val ⁻¹' S` computed inside `A`. -/
theorem IsGeodesicallyConvex.geodesicConvexHull_eq_image_subtype {A S : Set X}
    (hA : IsGeodesicallyConvex A) (hSA : S ⊆ A) :
    geodesicConvexHull S =
      Subtype.val '' geodesicConvexHull (Subtype.val ⁻¹' S : Set A) := by
  let K : Set X := Subtype.val '' geodesicConvexHull (Subtype.val ⁻¹' S : Set A)
  have hKA : K ⊆ A := by
    rintro _ ⟨z, _, rfl⟩
    exact z.2
  have hpreK : (Subtype.val ⁻¹' K : Set A) = geodesicConvexHull (Subtype.val ⁻¹' S : Set A) :=
    preimage_image_eq _ Subtype.val_injective
  have hK_conv : IsGeodesicallyConvex K := by
    rw [hA.isGeodesicallyConvex_preimage_subtype_iff hKA, hpreK]
    exact isGeodesicallyConvex_geodesicConvexHull _
  apply Subset.antisymm
  · refine geodesicConvexHull_min (fun x hx ↦ ?_) hK_conv
    exact ⟨⟨x, hSA hx⟩, subset_geodesicConvexHull _ hx, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hCA : geodesicConvexHull S ⊆ A := geodesicConvexHull_min hSA hA
    have hpreC : IsGeodesicallyConvex (Subtype.val ⁻¹' geodesicConvexHull S : Set A) :=
      (hA.isGeodesicallyConvex_preimage_subtype_iff hCA).mp
        (isGeodesicallyConvex_geodesicConvexHull S)
    have hsub : (Subtype.val ⁻¹' S : Set A) ⊆ Subtype.val ⁻¹' geodesicConvexHull S :=
      preimage_mono (subset_geodesicConvexHull S)
    exact geodesicConvexHull_min hsub hpreC hz

end SubtypeGeodesicConvex

/-! ### 2. Radial Convexity and Positive-Curvature Apex Avoidance on `MetricCone` -/

section ConeRadAndApex

private lemma dist_euclidean_planar_cos' (r₁ r₂ θ : ℝ) :
    dist (WithLp.toLp 2 ![r₁ * Real.cos θ, r₁ * Real.sin θ] : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![r₂, 0]) =
      Real.sqrt (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.dist_eq, sq_abs, sub_zero]
  linear_combination r₁ ^ 2 * Real.sin_sq_add_cos_sq θ

private lemma dist_euclidean_planar_neg_sin' (r₁ r₂ θ : ℝ) :
    dist (WithLp.toLp 2 ![r₁, 0] : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![r₂ * Real.cos θ, -(r₂ * Real.sin θ)]) =
      Real.sqrt (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.dist_eq, sq_abs, zero_sub]
  linear_combination r₂ ^ 2 * Real.sin_sq_add_cos_sq θ

private lemma dist_euclidean_planar_add' (r₁ r₃ α β : ℝ) :
    dist (WithLp.toLp 2 ![r₁ * Real.cos α, r₁ * Real.sin α] : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![r₃ * Real.cos β, -(r₃ * Real.sin β)]) =
      Real.sqrt (r₁ ^ 2 + r₃ ^ 2 - 2 * r₁ * r₃ * Real.cos (α + β)) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.dist_eq, sq_abs, Real.cos_add]
  linear_combination r₁ ^ 2 * Real.sin_sq_add_cos_sq α + r₃ ^ 2 * Real.sin_sq_add_cos_sq β

private lemma norm_euclidean_polar {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![r * Real.cos θ, sgn * (r * Real.sin θ)] : EuclideanSpace ℝ (Fin 2))‖ = r := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.norm_eq_abs, sq_abs]
  have hsq : (r * Real.cos θ) ^ 2 + (sgn * (r * Real.sin θ)) ^ 2 = r ^ 2 := by
    calc (r * Real.cos θ) ^ 2 + (sgn * (r * Real.sin θ)) ^ 2
      _ = r ^ 2 * (Real.cos θ ^ 2 + sgn ^ 2 * Real.sin θ ^ 2) := by ring
      _ = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [hsgn, one_mul]
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [hsq, Real.sqrt_sq hr]

/-- **Radial convexity along geodesic segments in `Metric.MetricCone Y`**: for every shortest
geodesic segment `γ` from `x` to `y` in `MetricCone Y` and every `t ∈ [0, 1]`,
`(γ t).rad ≤ (1 - t) * x.rad + t * y.rad`. -/
theorem IsGeodesicSegment.rad_le_affine {Y : Type*} [PseudoMetricSpace Y]
    {γ : ℝ → MetricCone Y} {x y : MetricCone Y} (hγ : TauCeti.IsGeodesicSegment γ x y)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (γ t).rad ≤ (1 - t) * x.rad + t * y.rad := by
  cases x with
  | vertex =>
    have hd := hγ.dist_source_apply ht
    simp only [MetricCone.dist_vertex_left, MetricCone.rad_vertex, mul_zero, zero_add] at hd ⊢
    exact hd.le
  | ray y₁ r₁ hr₁ =>
    cases y with
    | vertex =>
      have hd := hγ.dist_apply_target ht
      simp only [MetricCone.dist_left_vertex, MetricCone.rad_vertex, mul_zero, add_zero,
        MetricCone.rad_ray] at hd ⊢
      exact hd.le
    | ray y₂ r₂ hr₂ =>
      simp only [MetricCone.rad_ray]
      cases hgt : γ t with
      | vertex =>
        rw [MetricCone.rad_vertex]
        nlinarith [ht.1, ht.2, hr₁, hr₂]
      | ray yt rt hrt =>
        rw [MetricCone.rad_ray]
        set L := dist (MetricCone.ray y₁ r₁ hr₁) (MetricCone.ray y₂ r₂ hr₂)
        set α := coneAngle y₁ y₂
        set α₁ := coneAngle y₁ yt
        set α₂ := coneAngle yt y₂
        have hd1 : dist (MetricCone.ray y₁ r₁ hr₁) (MetricCone.ray yt rt hrt) = t * L := by
          rw [← hgt]
          exact hγ.dist_source_apply ht
        have hd2 : dist (MetricCone.ray yt rt hrt) (MetricCone.ray y₂ r₂ hr₂) = (1 - t) * L := by
          rw [← hgt]
          exact hγ.dist_apply_target ht
        let u₁ : EuclideanSpace ℝ (Fin 2) :=
          WithLp.toLp 2 ![r₁ * Real.cos α₁, r₁ * Real.sin α₁]
        let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![rt, 0]
        have hu1_m : dist u₁ m = t * L := by
          rw [dist_euclidean_planar_cos', ← MetricCone.dist_ray_ray y₁ yt r₁ rt hr₁ hrt, hd1]
        have hsum_le_pi : α₁ + α₂ ≤ Real.pi := by
          by_contra hgt_pi
          have hgt' : Real.pi < α₁ + α₂ := lt_of_not_ge hgt_pi
          set α₂' := Real.pi - α₁
          have hmem' : α₂' ∈ Icc 0 Real.pi :=
            ⟨sub_nonneg.mpr (coneAngle_le_pi y₁ yt), by linarith [coneAngle_nonneg y₁ yt]⟩
          have hlt' : α₂' < α₂ := by linarith
          have hcos_lt : Real.cos α₂ < Real.cos α₂' :=
            Real.strictAntiOn_cos hmem' (coneAngle_mem_Icc yt y₂) hlt'
          let u₂' : EuclideanSpace ℝ (Fin 2) :=
            WithLp.toLp 2 ![r₂ * Real.cos α₂', -(r₂ * Real.sin α₂')]
          have hm_u2' : dist m u₂' < (1 - t) * L := by
            rw [dist_euclidean_planar_neg_sin', ← hd2, MetricCone.dist_ray_ray yt y₂ rt r₂ hrt hr₂]
            refine Real.sqrt_lt_sqrt ?_ ?_
            · have hc1 : Real.cos α₂' ≤ 1 := Real.cos_le_one _
              have hp : 0 ≤ 2 * rt * r₂ := by positivity
              nlinarith [sq_nonneg (rt - r₂)]
            · have hp : 0 < 2 * rt * r₂ := by positivity
              nlinarith
          have hu1_u2' : dist u₁ u₂' = r₁ + r₂ := by
            rw [dist_euclidean_planar_add', show α₁ + α₂' = Real.pi by simp [α₂'], Real.cos_pi,
              ← Real.sqrt_sq (add_pos hr₁ hr₂).le]
            congr 1
            ring
          have htri := dist_triangle u₁ m u₂'
          have hL_le : L ≤ r₁ + r₂ :=
            (MetricCone.dist_le_add_rad (MetricCone.ray y₁ r₁ hr₁) (MetricCone.ray y₂ r₂ hr₂))
          linarith
        let u₂ : EuclideanSpace ℝ (Fin 2) :=
          WithLp.toLp 2 ![r₂ * Real.cos α₂, -(r₂ * Real.sin α₂)]
        have hm_u2 : dist m u₂ = (1 - t) * L := by
          rw [dist_euclidean_planar_neg_sin', ← MetricCone.dist_ray_ray yt y₂ rt r₂ hrt hr₂, hd2]
        have hL_le_ab : L ≤ dist u₁ u₂ := by
          rw [dist_euclidean_planar_add']
          change dist (MetricCone.ray y₁ r₁ hr₁) (MetricCone.ray y₂ r₂ hr₂) ≤ _
          rw [MetricCone.dist_ray_ray]
          have hcos : Real.cos (α₁ + α₂) ≤ Real.cos α :=
            Real.strictAntiOn_cos.antitoneOn (coneAngle_mem_Icc y₁ y₂)
              ⟨add_nonneg (coneAngle_nonneg _ _) (coneAngle_nonneg _ _), hsum_le_pi⟩
              (coneAngle_triangle y₁ yt y₂)
          refine Real.sqrt_le_sqrt ?_
          have hp : 0 ≤ 2 * r₁ * r₂ := by positivity
          nlinarith
        have hab_le_L : dist u₁ u₂ ≤ L := by
          calc dist u₁ u₂ ≤ dist u₁ m + dist m u₂ := dist_triangle u₁ m u₂
            _ = t * L + (1 - t) * L := by rw [hu1_m, hm_u2]
            _ = L := by ring
        have hab_eq : dist u₁ u₂ = L := le_antisymm hab_le_L hL_le_ab
        have hm_eq : m = AffineMap.lineMap u₁ u₂ t :=
          eq_lineMap_of_dist_eq_mul_of_dist_eq_mul
            (by rw [hu1_m, hab_eq]) (by rw [hm_u2, hab_eq])
        have hm_comb : m = (1 - t) • u₁ + t • u₂ := by
          rw [hm_eq, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
          module
        have hnorm_m : ‖m‖ = rt := by
          simpa [m] using norm_euclidean_polar hrt.le 0 1 (by norm_num)
        have hnorm_u1 : ‖u₁‖ = r₁ := by
          simpa [u₁] using norm_euclidean_polar hr₁.le α₁ 1 (by norm_num)
        have hnorm_u2 : ‖u₂‖ = r₂ := by
          simpa [u₂] using norm_euclidean_polar hr₂.le α₂ (-1) (by norm_num)
        calc rt = ‖(1 - t) • u₁ + t • u₂‖ := by rw [← hnorm_m, hm_comb]
          _ ≤ ‖(1 - t) • u₁‖ + ‖t • u₂‖ := norm_add_le _ _
          _ = (1 - t) * r₁ + t * r₂ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
              Real.norm_of_nonneg ht.1, hnorm_u1, hnorm_u2]

/-- Dot-notation alias for `Metric.IsGeodesicSegment.rad_le_affine`. -/
theorem _root_.TauCeti.IsGeodesicSegment.rad_le_affine {Y : Type*} [PseudoMetricSpace Y]
    {γ : ℝ → MetricCone Y} {x y : MetricCone Y} (hγ : TauCeti.IsGeodesicSegment γ x y)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (γ t).rad ≤ (1 - t) * x.rad + t * y.rad :=
  Metric.IsGeodesicSegment.rad_le_affine hγ ht

/-- Every closed ball centered at `MetricCone.vertex` is geodesically convex in `MetricCone Y`. -/
theorem isGeodesicallyConvex_closedBall_vertex {Y : Type*} [PseudoMetricSpace Y] (r : ℝ) :
    IsGeodesicallyConvex (closedBall (.vertex : MetricCone Y) r) := by
  rw [isGeodesicallyConvex_iff]
  intro γ x y hγ hx hy t ht
  rw [mem_closedBall, dist_comm, MetricCone.dist_vertex_left] at hx hy ⊢
  calc (γ t).rad ≤ (1 - t) * x.rad + t * y.rad := hγ.rad_le_affine ht
    _ ≤ (1 - t) * r + t * r := by nlinarith [ht.1, ht.2]
    _ = r := by ring

/-- Every open ball centered at `MetricCone.vertex` is geodesically convex in `MetricCone Y`. -/
theorem isGeodesicallyConvex_ball_vertex {Y : Type*} [PseudoMetricSpace Y] (r : ℝ) :
    IsGeodesicallyConvex (ball (.vertex : MetricCone Y) r) := by
  rw [isGeodesicallyConvex_iff]
  intro γ x y hγ hx hy t ht
  rw [mem_ball, dist_comm, MetricCone.dist_vertex_left] at hx hy ⊢
  have h1 : (γ t).rad ≤ (1 - t) * x.rad + t * y.rad := hγ.rad_le_affine ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · linarith
  · nlinarith [ht.2]

/-- On `AddCircle θ` with $0 < \theta < 2\pi$, every truncated cone angle is strictly less than
$\pi$. -/
theorem coneAngle_addCircle_lt_pi_of_lt_two_pi {θ : ℝ} (hθ_pos : 0 < θ)
    (hθ_lt : θ < 2 * Real.pi) (y₁ y₂ : AddCircle θ) :
    coneAngle y₁ y₂ < Real.pi := by
  have hd : dist y₁ y₂ ≤ θ / 2 := by
    rw [dist_eq_norm]
    simpa [abs_of_pos hθ_pos] using AddCircle.norm_le_half_period θ hθ_pos.ne' (x := y₁ - y₂)
  exact (coneAngle_le_dist y₁ y₂).trans_lt (hd.trans_lt (by linarith))

/-- **Positive-curvature cone apex avoidance**: when $0 < \theta < 2\pi$, no shortest geodesic
segment in `Metric.MetricCone (AddCircle θ)` between distinct points passes through
`MetricCone.vertex` at an interior time $t \in (0, 1)$. -/
theorem MetricCone.vertex_notMem_geodesicSegment_Ioo_of_lt_two_pi {θ : ℝ} (hθ_pos : 0 < θ)
    (hθ_lt : θ < 2 * Real.pi) {x y : MetricCone (AddCircle θ)} (hxy : x ≠ y)
    {γ : ℝ → MetricCone (AddCircle θ)} (hγ : TauCeti.IsGeodesicSegment γ x y) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    γ t ≠ .vertex := by
  intro hvert
  have hL_pos : 0 < dist x y := dist_pos.mpr hxy
  have hx_dist : dist x .vertex = t * dist x y := by
    rw [← hvert]
    exact hγ.dist_source_apply ⟨ht.1.le, ht.2.le⟩
  have hy_dist : dist .vertex y = (1 - t) * dist x y := by
    rw [← hvert]
    exact hγ.dist_apply_target ⟨ht.1.le, ht.2.le⟩
  cases x with
  | vertex =>
    rw [dist_self] at hx_dist
    nlinarith [ht.1]
  | ray y₁ r₁ hr₁ =>
    cases y with
    | vertex =>
      rw [dist_self] at hy_dist
      nlinarith [ht.2]
    | ray y₂ r₂ hr₂ =>
      rw [MetricCone.dist_ray_vertex] at hx_dist
      rw [MetricCone.dist_vertex_ray] at hy_dist
      have hsum : dist (MetricCone.ray y₁ r₁ hr₁) (MetricCone.ray y₂ r₂ hr₂) = r₁ + r₂ := by
        linarith
      have hpi : coneAngle y₁ y₂ = Real.pi :=
        (MetricCone.dist_ray_ray_eq_add_iff hr₁ hr₂).mp hsum
      exact (coneAngle_addCircle_lt_pi_of_lt_two_pi hθ_pos hθ_lt y₁ y₂).ne hpi

/-- **Local cone-chart apex avoidance**: if $v \in X$ has a closed ball of radius $r > 0$ isometric
(fixing $v$) to the closed apex ball of radius $r$ in `MetricCone (AddCircle θ)` with
$0 < \theta < 2\pi$, then no shortest geodesic segment in `X` between distinct points passes through
$v$ at $t \in (0, 1)$. -/
theorem not_geodesicSegment_interior_through_coneApex {X : Type*} [MetricSpace X] {v : X}
    {θ r : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < 2 * Real.pi) (hr : 0 < r)
    {φ : closedBall (.vertex : MetricCone (AddCircle θ)) r → X}
    (hφ : Isometry φ) (hφ_vert : φ ⟨.vertex, mem_closedBall_self hr.le⟩ = v)
    (hφ_range : range φ = closedBall v r)
    {x y : X} (hxy : x ≠ y) {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ x y)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    γ t ≠ v := by
  intro hγt
  have hL : 0 < dist x y := dist_pos.mpr hxy
  set δ := min (min (t / 2) ((1 - t) / 2)) (r / (2 * dist x y))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (half_pos ht.1) (half_pos (sub_pos.mpr ht.2)))
      (div_pos hr (mul_pos two_pos hL))
  have hδ_t : δ ≤ t / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_1t : δ ≤ (1 - t) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_r : δ * dist x y ≤ r / 2 := by
    have h1 : δ ≤ r / (2 * dist x y) := min_le_right _ _
    calc δ * dist x y ≤ (r / (2 * dist x y)) * dist x y :=
          mul_le_mul_of_nonneg_right h1 hL.le
      _ = r / 2 := by field_simp [hL.ne']
  set a := t - δ
  set b := t + δ
  have ha : a ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hb : b ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let σ : ℝ → X := fun s ↦ γ (AffineMap.lineMap a b s)
  have hσ : TauCeti.IsGeodesicSegment σ (γ a) (γ b) := hγ.comp_lineMap ha hb
  have hσ_mem : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ range φ := by
    intro s hs
    rw [hφ_range, mem_closedBall]
    have hu_mem : AffineMap.lineMap a b s ∈ Icc (0 : ℝ) 1 := by
      rw [AffineMap.lineMap_apply_ring']
      exact ⟨by nlinarith [hs.1, hs.2, ha.1, hb.1], by nlinarith [hs.1, hs.2, ha.2, hb.2]⟩
    have hdiff : |AffineMap.lineMap a b s - t| ≤ δ := by
      rw [AffineMap.lineMap_apply_ring']
      simp only [a, b]
      rw [abs_le]
      exact ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
    rw [← hγt]
    change dist (γ (AffineMap.lineMap a b s)) (γ t) ≤ r
    rw [hγ.dist_eq _ hu_mem t ⟨ht.1.le, ht.2.le⟩]
    calc |AffineMap.lineMap a b s - t| * dist x y ≤ δ * dist x y :=
          mul_le_mul_of_nonneg_right hdiff hL.le
      _ ≤ r / 2 := hδ_r
      _ ≤ r := by linarith
  classical
  let liftPt : ∀ z ∈ range φ, closedBall (.vertex : MetricCone (AddCircle θ)) r :=
    fun z hz ↦ Classical.choose hz
  have hlift_spec : ∀ z (hz : z ∈ range φ), φ (liftPt z hz) = z :=
    fun z hz ↦ Classical.choose_spec hz
  let h0_I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  let h1_I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let σ_cone : ℝ → MetricCone (AddCircle θ) := fun s ↦
    if hs : s ∈ Icc (0 : ℝ) 1 then (liftPt (σ s) (hσ_mem s hs)).1
    else (liftPt (σ 0) (hσ_mem 0 h0_I)).1
  have hσ_cone_seg : TauCeti.IsGeodesicSegment σ_cone
      (liftPt (σ 0) (hσ_mem 0 h0_I)).1
      (liftPt (σ 1) (hσ_mem 1 h1_I)).1 := by
    refine ⟨by simp [σ_cone], by simp [σ_cone], fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
    simp only [σ_cone, dite_eq_left hs₁, dite_eq_left hs₂]
    have hd_sub : ∀ p q : closedBall (.vertex : MetricCone (AddCircle θ)) r,
        dist p.1 q.1 = dist (φ p) (φ q) := fun p q ↦ (hφ.dist_eq p q).symm
    rw [hd_sub, hd_sub, hlift_spec, hlift_spec, hlift_spec, hlift_spec]
    simpa [σ] using hσ.dist_eq s₁ hs₁ s₂ hs₂
  have hne_end : (liftPt (σ 0) (hσ_mem 0 h0_I)).1 ≠
      (liftPt (σ 1) (hσ_mem 1 h1_I)).1 := by
    intro heq
    have hgab : γ a = γ b := by
      have hsub : liftPt (σ 0) (hσ_mem 0 h0_I) =
          liftPt (σ 1) (hσ_mem 1 h1_I) := Subtype.ext heq
      have hval := congrArg φ hsub
      rw [hlift_spec, hlift_spec] at hval
      simpa [σ] using hval
    have hdab := hγ.dist_eq a ha b hb
    rw [hgab, dist_self] at hdab
    have hab_ne : |a - b| ≠ 0 := by
      simp only [a, b]
      have : a - b = -(2 * δ) := by ring
      rw [this, abs_neg, abs_of_pos (by positivity)]
      positivity
    exact hab_ne ((mul_eq_zero.mp hdab.symm).resolve_right hL.ne')
  have hhalf_mem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hhalf_vert : σ_cone (1 / 2) = .vertex := by
    have hI : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    simp only [σ_cone, dite_eq_left hI]
    have hsub : liftPt (σ (1 / 2)) (hσ_mem (1 / 2) hI) = ⟨.vertex, mem_closedBall_self hr.le⟩ := by
      apply hφ.injective
      rw [hlift_spec, hφ_vert]
      have hlm : AffineMap.lineMap a b (1 / 2 : ℝ) = t := by
        rw [AffineMap.lineMap_apply_ring']
        simp only [a, b]
        ring
      dsimp only [σ]
      rw [hlm]
      exact hγt
    exact congrArg Subtype.val hsub
  exact MetricCone.vertex_notMem_geodesicSegment_Ioo_of_lt_two_pi hθ_pos hθ_lt hne_end
    hσ_cone_seg hhalf_mem hhalf_vert

/-- Any point $v \in S$ admitting a cone-angle-$< 2\pi$ closed-ball chart is an intrinsic extreme
point of `S`. -/
theorem mem_geodesicExtremePoints_of_coneChart_lt_two_pi {X : Type*} [MetricSpace X] {v : X}
    {θ r : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < 2 * Real.pi) (hr : 0 < r)
    {φ : closedBall (.vertex : MetricCone (AddCircle θ)) r → X}
    (hφ : Isometry φ) (hφ_vert : φ ⟨.vertex, mem_closedBall_self hr.le⟩ = v)
    (hφ_range : range φ = closedBall v r) {S : Set X} (hv : v ∈ S) :
    v ∈ geodesicExtremePoints S :=
  mem_geodesicExtremePoints_iff.mpr ⟨hv, fun _ _ _ _ hxy _ hγ _ ht ↦
    not_geodesicSegment_interior_through_coneApex hθ_pos hθ_lt hr hφ hφ_vert hφ_range hxy hγ ht⟩

/-- Removing any positive-curvature cone apex ($0 < \theta < 2\pi$) from an all-geodesics convex set
preserves all-geodesics convexity. -/
theorem IsGeodesicallyConvex.diff_coneApex_of_lt_two_pi {X : Type*} [MetricSpace X] {v : X}
    {θ r : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < 2 * Real.pi) (hr : 0 < r)
    {φ : closedBall (.vertex : MetricCone (AddCircle θ)) r → X}
    (hφ : Isometry φ) (hφ_vert : φ ⟨.vertex, mem_closedBall_self hr.le⟩ = v)
    (hφ_range : range φ = closedBall v r) {S : Set X} (hS : IsGeodesicallyConvex S) :
    IsGeodesicallyConvex (S \ {v}) := by
  by_cases hv : v ∈ S
  · exact hS.diff_singleton_of_mem_geodesicExtremePoints
      (mem_geodesicExtremePoints_of_coneChart_lt_two_pi hθ_pos hθ_lt hr hφ hφ_vert hφ_range hv)
  · have heq : S \ {v} = S := sdiff_eq_left.mpr (disjoint_singleton_right.mpr hv)
    rwa [heq]

end ConeRadAndApex

/-! ### 3. Polar Isometry for $\theta = 2\pi$, Sector Embeddings, and Small-Ball Convexity -/

section PolarAndSectors

private lemma norm_angle_eq_abs_toReal (θ : Real.Angle) :
    ‖(θ : AddCircle (2 * Real.pi))‖ = |θ.toReal| := by
  have habs : |θ.toReal| ≤ |2 * Real.pi| / 2 := by
    rw [abs_of_pos Real.two_pi_pos, mul_div_cancel_left₀ Real.pi two_ne_zero]
    exact Real.Angle.abs_toReal_le_pi θ
  have hnorm : ‖(θ.toReal : AddCircle (2 * Real.pi))‖ = |θ.toReal| :=
    (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').mpr habs
  have hcoe : (θ.toReal : AddCircle (2 * Real.pi)) = (θ : AddCircle (2 * Real.pi)) :=
    Real.Angle.coe_toReal θ
  rwa [hcoe] at hnorm

private lemma coneAngle_two_pi_cos (θ₁ θ₂ : AddCircle (2 * Real.pi)) :
    Real.cos (coneAngle θ₁ θ₂) =
      Real.Angle.cos (θ₁ : Real.Angle) * Real.Angle.cos (θ₂ : Real.Angle) +
        Real.Angle.sin (θ₁ : Real.Angle) * Real.Angle.sin (θ₂ : Real.Angle) := by
  let α₁ : Real.Angle := θ₁
  let α₂ : Real.Angle := θ₂
  let δ : Real.Angle := α₁ - α₂
  have hd : dist θ₁ θ₂ = |δ.toReal| := by
    rw [dist_eq_norm]
    exact norm_angle_eq_abs_toReal δ
  have hca : coneAngle θ₁ θ₂ = |δ.toReal| := by
    rw [coneAngle_def, hd]
    exact min_eq_left (Real.Angle.abs_toReal_le_pi δ)
  rw [hca, Real.cos_abs, Real.Angle.cos_toReal]
  have hadd := Real.Angle.cos_add α₁ (-α₂)
  rw [← sub_eq_add_neg, Real.Angle.cos_neg, Real.Angle.sin_neg] at hadd
  linarith

/-- Polar coordinate map from `Metric.MetricCone (AddCircle (2 * Real.pi))` to
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def coneTwoPiToPlane :
    MetricCone (AddCircle (2 * Real.pi)) → EuclideanSpace ℝ (Fin 2)
  | .vertex => 0
  | .ray θ r _ =>
      WithLp.toLp 2 ![r * Real.Angle.cos (θ : Real.Angle), r * Real.Angle.sin (θ : Real.Angle)]

/-- Inverse polar map from `EuclideanSpace ℝ (Fin 2)` to
`Metric.MetricCone (AddCircle (2 * Real.pi))`. -/
noncomputable def planeToConeTwoPi (v : EuclideanSpace ℝ (Fin 2)) :
    MetricCone (AddCircle (2 * Real.pi)) :=
  if hv : 0 < ‖v‖ then
    .ray ((Complex.arg ⟨v 0, v 1⟩ : ℝ) : AddCircle (2 * Real.pi)) ‖v‖ hv
  else .vertex

theorem isometry_coneTwoPiToPlane : Isometry coneTwoPiToPlane := by
  refine Isometry.of_dist_eq fun x₁ x₂ ↦ ?_
  cases x₁ with
  | vertex =>
    cases x₂ with
    | vertex => simp [coneTwoPiToPlane]
    | ray θ₂ r₂ h₂ =>
      simp only [coneTwoPiToPlane, dist_zero_left, MetricCone.dist_vertex_ray]
      rw [← Real.Angle.cos_toReal (θ₂ : Real.Angle), ← Real.Angle.sin_toReal (θ₂ : Real.Angle)]
      simpa using norm_euclidean_polar h₂.le (Real.Angle.toReal θ₂) 1 (by norm_num)
  | ray θ₁ r₁ h₁ =>
    cases x₂ with
    | vertex =>
      simp only [coneTwoPiToPlane, dist_zero_right, MetricCone.dist_ray_vertex]
      rw [← Real.Angle.cos_toReal (θ₁ : Real.Angle), ← Real.Angle.sin_toReal (θ₁ : Real.Angle)]
      simpa using norm_euclidean_polar h₁.le (Real.Angle.toReal θ₁) 1 (by norm_num)
    | ray θ₂ r₂ h₂ =>
      simp only [coneTwoPiToPlane, MetricCone.dist_ray_ray]
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      congr 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.dist_eq, sq_abs, coneAngle_two_pi_cos]
      set c₁ := Real.Angle.cos (θ₁ : Real.Angle)
      set s₁ := Real.Angle.sin (θ₁ : Real.Angle)
      set c₂ := Real.Angle.cos (θ₂ : Real.Angle)
      set s₂ := Real.Angle.sin (θ₂ : Real.Angle)
      have hc1 : c₁ ^ 2 + s₁ ^ 2 = 1 := Real.Angle.cos_sq_add_sin_sq (θ₁ : Real.Angle)
      have hc2 : c₂ ^ 2 + s₂ ^ 2 = 1 := Real.Angle.cos_sq_add_sin_sq (θ₂ : Real.Angle)
      linear_combination r₁ ^ 2 * hc1 + r₂ ^ 2 * hc2

private lemma coneTwoPiToPlane_planeToConeTwoPi (v : EuclideanSpace ℝ (Fin 2)) :
    coneTwoPiToPlane (planeToConeTwoPi v) = v := by
  by_cases hv : 0 < ‖v‖
  · simp only [planeToConeTwoPi, dite_eq_left hv, coneTwoPiToPlane]
    let z : ℂ := ⟨v 0, v 1⟩
    have hz_norm : ‖z‖ = ‖v‖ := by
      rw [Complex.norm_def, Complex.normSq_mk, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      congr 1
      simp [sq]
    have hcos : Real.Angle.cos (((Complex.arg z : ℝ) : AddCircle (2 * Real.pi)) : Real.Angle) =
        Real.cos (Complex.arg z) := Real.Angle.cos_coe _
    have hsin : Real.Angle.sin (((Complex.arg z : ℝ) : AddCircle (2 * Real.pi)) : Real.Angle) =
        Real.sin (Complex.arg z) := Real.Angle.sin_coe _
    ext i
    fin_cases i
    · change ‖v‖ * Real.Angle.cos _ = v 0
      rw [hcos, ← hz_norm]
      exact Complex.norm_mul_cos_arg z
    · change ‖v‖ * Real.Angle.sin _ = v 1
      rw [hsin, ← hz_norm]
      exact Complex.norm_mul_sin_arg z
  · have hv0 : v = 0 := norm_le_zero_iff.mp (not_lt.mp hv)
    subst hv0
    simp [planeToConeTwoPi, coneTwoPiToPlane]

/-- **Global polar isometric equivalence** between the flat cone
`Metric.MetricCone (AddCircle (2 * Real.pi))` and the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def metricConeTwoPiIsometryEquivPlane :
    MetricCone (AddCircle (2 * Real.pi)) ≃ᵢ EuclideanSpace ℝ (Fin 2) where
  toFun := coneTwoPiToPlane
  invFun := planeToConeTwoPi
  left_inv x :=
    isometry_coneTwoPiToPlane.injective (coneTwoPiToPlane_planeToConeTwoPi (coneTwoPiToPlane x))
  right_inv := coneTwoPiToPlane_planeToConeTwoPi
  isometry_toFun := isometry_coneTwoPiToPlane

@[simp]
theorem metricConeTwoPiIsometryEquivPlane_vertex :
    metricConeTwoPiIsometryEquivPlane .vertex = 0 := by
  rfl

@[simp]
theorem norm_metricConeTwoPiIsometryEquivPlane (x : MetricCone (AddCircle (2 * Real.pi))) :
    ‖metricConeTwoPiIsometryEquivPlane x‖ = x.rad := by
  rw [← dist_zero_left, ← metricConeTwoPiIsometryEquivPlane_vertex,
    metricConeTwoPiIsometryEquivPlane.dist_eq, MetricCone.dist_vertex_left]

/-- Map from a Euclidean sector `MetricCone (Icc a (a + Δ))` to `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def coneSectorToPlane {a Δ : ℝ} :
    MetricCone (Icc a (a + Δ)) → EuclideanSpace ℝ (Fin 2)
  | .vertex => 0
  | .ray s r _ => WithLp.toLp 2 ![r * Real.cos s.1, r * Real.sin s.1]

@[simp]
theorem coneSectorToPlane_vertex {a Δ : ℝ} :
    coneSectorToPlane (a := a) (Δ := Δ) .vertex = 0 := by
  rfl

@[simp]
theorem coneSectorToPlane_ray {a Δ : ℝ} (s : Icc a (a + Δ)) (r : ℝ) (hr : 0 < r) :
    coneSectorToPlane (a := a) (Δ := Δ) (.ray s r hr) =
      WithLp.toLp 2 ![r * Real.cos s.1, r * Real.sin s.1] := by
  rfl

/-- For $0 < \theta$ and $\Delta \le \theta / 2$, the angular quotient map induces a global
isometry `MetricCone (Icc a (a + Δ)) → MetricCone (AddCircle θ)`. -/
theorem isometry_coneSectorToAddCircle {θ a Δ : ℝ} (hθ : 0 < θ) (hΔ_half : Δ ≤ θ / 2) :
    Isometry (MetricCone.map (fun s : Icc a (a + Δ) ↦ (s.1 : AddCircle θ))) := by
  refine Isometry.metricCone_map (Isometry.of_dist_eq fun s₁ s₂ ↦ ?_)
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, Subtype.dist_eq, Real.dist_eq]
  have habs : |s₁.1 - s₂.1| ≤ |θ| / 2 := by
    rw [abs_of_pos hθ, abs_le]
    exact ⟨by linarith [s₁.2.1, s₂.2.2, hΔ_half], by linarith [s₁.2.2, s₂.2.1, hΔ_half]⟩
  exact (AddCircle.norm_coe_eq_abs_iff θ hθ.ne').mpr habs

/-- For $\Delta \le \pi$, `coneSectorToPlane` is a global isometry from
`MetricCone (Icc a (a + Δ))` into `EuclideanSpace ℝ (Fin 2)`. -/
theorem isometry_coneSectorToPlane {a Δ : ℝ} (hΔ_pi : Δ ≤ Real.pi) :
    Isometry (coneSectorToPlane (a := a) (Δ := Δ)) := by
  refine Isometry.of_dist_eq fun x₁ x₂ ↦ ?_
  cases x₁ with
  | vertex =>
    cases x₂ with
    | vertex => simp [coneSectorToPlane]
    | ray s₂ r₂ h₂ =>
      simpa [coneSectorToPlane] using norm_euclidean_polar h₂.le s₂.1 1 (by norm_num)
  | ray s₁ r₁ h₁ =>
    cases x₂ with
    | vertex =>
      simpa [coneSectorToPlane, dist_zero_right] using
        norm_euclidean_polar h₁.le s₁.1 1 (by norm_num)
    | ray s₂ r₂ h₂ =>
      simp only [coneSectorToPlane, MetricCone.dist_ray_ray]
      have habs_pi : |s₁.1 - s₂.1| ≤ Real.pi := by
        rw [abs_le]
        exact ⟨by linarith [s₁.2.1, s₂.2.2, hΔ_pi], by linarith [s₁.2.2, s₂.2.1, hΔ_pi]⟩
      have hca : coneAngle s₁ s₂ = |s₁.1 - s₂.1| := by
        rw [coneAngle_def, Subtype.dist_eq, Real.dist_eq]
        exact min_eq_left habs_pi
      rw [hca, Real.cos_abs, Real.cos_sub, EuclideanSpace.dist_eq, Fin.sum_univ_two]
      congr 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.dist_eq, sq_abs]
      linear_combination
        r₁ ^ 2 * Real.sin_sq_add_cos_sq s₁.1 + r₂ ^ 2 * Real.sin_sq_add_cos_sq s₂.1

/-- **Small-ball shortest-path confinement**: if $x, y \in \overline{B}(p, \rho)$ with
$\rho \le r / 3$, then every shortest geodesic segment in `X` from `x` to `y` stays inside
$\overline{B}(p, r)$. -/
theorem geodesicSegment_mem_closedBall_of_le_third {X : Type*} [PseudoMetricSpace X]
    {p x y : X} {r ρ : ℝ} (hρ_pos : 0 ≤ ρ) (hρ : ρ ≤ r / 3)
    (hx : x ∈ closedBall p ρ) (hy : y ∈ closedBall p ρ)
    {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    γ t ∈ closedBall p r := by
  rw [mem_closedBall] at hx hy ⊢
  have hxy : dist x y ≤ 2 * ρ := by
    calc dist x y ≤ dist x p + dist p y := dist_triangle x p y
      _ = dist x p + dist y p := by rw [dist_comm p y]
      _ ≤ ρ + ρ := add_le_add hx hy
      _ = 2 * ρ := by ring
  calc dist (γ t) p ≤ dist (γ t) x + dist x p := dist_triangle (γ t) x p
    _ = t * dist x y + dist x p := by rw [dist_comm (γ t) x, hγ.dist_source_apply ht]
    _ ≤ 1 * (2 * ρ) + ρ := by nlinarith [ht.1, ht.2, dist_nonneg (x := x) (y := y), hρ_pos]
    _ ≤ r := by linarith

/-- **Local cone-chart ball convexity**: if $p \in X$ has a closed-ball chart of radius $r > 0$
modeled on `MetricCone Y`, then for every $0 \le \rho \le r / 3$, `closedBall p ρ` is geodesically
convex in `X`. -/
theorem isGeodesicallyConvex_closedBall_of_coneChart {X Y : Type*} [MetricSpace X]
    [PseudoMetricSpace Y] {p : X} {r ρ : ℝ} (hr : 0 < r) (hρ_nn : 0 ≤ ρ) (hρ : ρ ≤ r / 3)
    {φ : closedBall (.vertex : MetricCone Y) r → X}
    (hφ : Isometry φ) (hφ_vert : φ ⟨.vertex, mem_closedBall_self hr.le⟩ = p)
    (hφ_range : range φ = closedBall p r) :
    IsGeodesicallyConvex (closedBall p ρ) := by
  rw [isGeodesicallyConvex_iff]
  intro γ x y hγ hx hy t ht
  have hmem_r : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ range φ := fun s hs ↦ by
    rw [hφ_range]
    exact geodesicSegment_mem_closedBall_of_le_third hρ_nn hρ hx hy hγ hs
  classical
  let liftPt : ∀ z ∈ range φ, closedBall (.vertex : MetricCone Y) r :=
    fun z hz ↦ Classical.choose hz
  have hlift_spec : ∀ z (hz : z ∈ range φ), φ (liftPt z hz) = z :=
    fun z hz ↦ Classical.choose_spec hz
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let σ : ℝ → MetricCone Y := fun s ↦
    if hs : s ∈ Icc (0 : ℝ) 1 then (liftPt (γ s) (hmem_r s hs)).1
    else (liftPt (γ 0) (hmem_r 0 h0)).1
  have hσ : TauCeti.IsGeodesicSegment σ (liftPt (γ 0) (hmem_r 0 h0)).1
      (liftPt (γ 1) (hmem_r 1 h1)).1 := by
    refine ⟨by simp [σ], by simp [σ], fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
    simp only [σ, dite_eq_left hs₁, dite_eq_left hs₂]
    have hd : ∀ a b : closedBall (.vertex : MetricCone Y) r,
        dist a.1 b.1 = dist (φ a) (φ b) := fun a b ↦ (hφ.dist_eq a b).symm
    rw [hd, hd, hlift_spec, hlift_spec, hlift_spec, hlift_spec, hγ.source, hγ.target]
    exact hγ.dist_eq s₁ hs₁ s₂ hs₂
  have hrad_pt : ∀ z (hz : z ∈ range φ), (liftPt z hz).1.rad = dist z p := by
    intro z hz
    rw [← MetricCone.dist_left_vertex,
      show dist (liftPt z hz).1 .vertex =
        dist (liftPt z hz) ⟨.vertex, mem_closedBall_self hr.le⟩ from rfl,
      ← hφ.dist_eq, hlift_spec, hφ_vert]
  have hx_rad : dist x p ≤ ρ := mem_closedBall.mp hx
  have hy_rad : dist y p ≤ ρ := mem_closedBall.mp hy
  have ht_rad := hσ.rad_le_affine ht
  simp only [σ, dite_eq_left ht, hrad_pt, hγ.source, hγ.target] at ht_rad
  rw [mem_closedBall]
  calc dist (γ t) p ≤ (1 - t) * dist x p + t * dist y p := ht_rad
    _ ≤ (1 - t) * ρ + t * ρ := by nlinarith [ht.1, ht.2]
    _ = ρ := by ring

/-- Every flat cone-chart point ($\theta = 2\pi$) admits an explicit closed-disk Euclidean chart
`closedBall (0 : EuclideanSpace ℝ (Fin 2)) r → X` sending `0 ↦ p`. -/
noncomputable def flatConeChartToPlaneChart {X : Type*} {r : ℝ}
    (φ : closedBall (.vertex : MetricCone (AddCircle (2 * Real.pi))) r → X)
    (u : closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) : X :=
  φ ⟨metricConeTwoPiIsometryEquivPlane.symm u.1, by
    rw [mem_closedBall, dist_comm, MetricCone.dist_vertex_left,
      ← norm_metricConeTwoPiIsometryEquivPlane,
      metricConeTwoPiIsometryEquivPlane.apply_symm_apply]
    have hu := u.2
    rwa [mem_closedBall, dist_zero_right] at hu⟩

theorem isometry_flatConeChartToPlaneChart {X : Type*} [PseudoMetricSpace X] {r : ℝ}
    {φ : closedBall (.vertex : MetricCone (AddCircle (2 * Real.pi))) r → X} (hφ : Isometry φ) :
    Isometry (flatConeChartToPlaneChart φ) := by
  refine Isometry.of_dist_eq fun u₁ u₂ ↦ ?_
  rw [flatConeChartToPlaneChart, flatConeChartToPlaneChart, hφ.dist_eq]
  exact metricConeTwoPiIsometryEquivPlane.symm.dist_eq u₁.1 u₂.1

theorem flatConeChartToPlaneChart_zero {X : Type*} {r : ℝ} (hr : 0 < r)
    {p : X} {φ : closedBall (.vertex : MetricCone (AddCircle (2 * Real.pi))) r → X}
    (hφ_vert : φ ⟨.vertex, mem_closedBall_self hr.le⟩ = p) :
    flatConeChartToPlaneChart φ ⟨0, mem_closedBall_self hr.le⟩ = p := by
  have hsymm : metricConeTwoPiIsometryEquivPlane.symm 0 = .vertex := by
    apply metricConeTwoPiIsometryEquivPlane.injective
    simp
  simpa [flatConeChartToPlaneChart, hsymm] using hφ_vert

theorem range_flatConeChartToPlaneChart {X : Type*} [PseudoMetricSpace X] {r : ℝ} {p : X}
    {φ : closedBall (.vertex : MetricCone (AddCircle (2 * Real.pi))) r → X}
    (hφ_range : range φ = closedBall p r) :
    range (flatConeChartToPlaneChart φ) = closedBall p r := by
  rw [← hφ_range]
  ext z
  simp only [mem_range]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨w, rfl⟩
    refine ⟨⟨metricConeTwoPiIsometryEquivPlane w.1, ?_⟩, ?_⟩
    · rw [mem_closedBall, dist_zero_right, norm_metricConeTwoPiIsometryEquivPlane]
      have hw := w.2
      rwa [mem_closedBall, dist_comm, MetricCone.dist_vertex_left] at hw
    · simp [flatConeChartToPlaneChart]

theorem lineMap_mem_closedBall_zero {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E} {r t : ℝ} (hu : u ∈ closedBall (0 : E) r) (hv : v ∈ closedBall (0 : E) r)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap u v t ∈ closedBall (0 : E) r := by
  rw [AffineMap.lineMap_apply_module]
  exact convex_closedBall (0 : E) r hu hv (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- Image in `X` of the affine segment between `u` and `v` in `closedBall (0 : ℝ²) r`, clamped to
`[0, 1]` via `Set.projIcc`. -/
noncomputable def flatBallChartSegment {X : Type*} {r : ℝ}
    (ψ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) r → X)
    {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ closedBall 0 r) (hv : v ∈ closedBall 0 r)
    (t : ℝ) : X :=
  let s := projIcc (0 : ℝ) 1 zero_le_one t
  ψ ⟨AffineMap.lineMap u v s.1, lineMap_mem_closedBall_zero hu hv s.2⟩

/-- Every affine line segment inside `closedBall 0 r` pushes forward via `ψ` to a shortest geodesic
segment in `X`. -/
theorem isGeodesicSegment_flatBallChartSegment {X : Type*} [PseudoMetricSpace X] {r : ℝ}
    {ψ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) r → X} (hψ : Isometry ψ)
    {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ closedBall 0 r) (hv : v ∈ closedBall 0 r) :
    TauCeti.IsGeodesicSegment (flatBallChartSegment ψ hu hv) (ψ ⟨u, hu⟩) (ψ ⟨v, hv⟩) := by
  have h0 : (projIcc (0 : ℝ) 1 zero_le_one 0).1 = 0 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩)
  have h1 : (projIcc (0 : ℝ) 1 zero_le_one 1).1 = 1 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩)
  refine ⟨?_, ?_, fun s hs t ht ↦ ?_⟩
  · dsimp only [flatBallChartSegment]
    congr 1
    apply Subtype.ext
    change AffineMap.lineMap u v (projIcc (0 : ℝ) 1 zero_le_one 0).1 = u
    rw [h0, AffineMap.lineMap_apply_zero]
  · dsimp only [flatBallChartSegment]
    congr 1
    apply Subtype.ext
    change AffineMap.lineMap u v (projIcc (0 : ℝ) 1 zero_le_one 1).1 = v
    rw [h1, AffineMap.lineMap_apply_one]
  · dsimp only [flatBallChartSegment]
    rw [hψ.dist_eq, hψ.dist_eq]
    have hs' : (projIcc (0 : ℝ) 1 zero_le_one s).1 = s :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one hs)
    have ht' : (projIcc (0 : ℝ) 1 zero_le_one t).1 = t :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
    change dist (AffineMap.lineMap u v (projIcc (0 : ℝ) 1 zero_le_one s).1)
      (AffineMap.lineMap u v (projIcc (0 : ℝ) 1 zero_le_one t).1) = |s - t| * dist u v
    rw [hs', ht', dist_lineMap_lineMap, Real.dist_eq]

theorem eq_lineMap_of_flatBallChart {X : Type*} [MetricSpace X] {p : X} {r ρ : ℝ}
    (hr : 0 < r) (hρ_nn : 0 ≤ ρ) (hρ : ρ ≤ r / 3)
    {ψ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) r → X}
    (hψ : Isometry ψ) (hψ0 : ψ ⟨0, mem_closedBall_self hr.le⟩ = p)
    (hψ_range : range ψ = closedBall p r)
    {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ closedBall 0 ρ) (hv : v ∈ closedBall 0 ρ)
    (hu_r : u ∈ closedBall 0 r) (hv_r : v ∈ closedBall 0 r)
    {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ (ψ ⟨u, hu_r⟩) (ψ ⟨v, hv_r⟩))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    γ t = ψ ⟨AffineMap.lineMap u v t, lineMap_mem_closedBall_zero hu_r hv_r ht⟩ := by
  have hpu : ψ ⟨u, hu_r⟩ ∈ closedBall p ρ := by
    rw [mem_closedBall, ← hψ0, hψ.dist_eq]
    exact hu
  have hpv : ψ ⟨v, hv_r⟩ ∈ closedBall p ρ := by
    rw [mem_closedBall, ← hψ0, hψ.dist_eq]
    exact hv
  have hmem : γ t ∈ range ψ := by
    rw [hψ_range]
    exact geodesicSegment_mem_closedBall_of_le_third hρ_nn hρ hpu hpv hγ ht
  rcases hmem with ⟨w, hw⟩
  have huv : dist u v =
      dist (⟨u, hu_r⟩ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) ⟨v, hv_r⟩ := rfl
  have hd1 : dist u w.1 = t * dist u v := by
    change dist (⟨u, hu_r⟩ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) w = _
    rw [← hψ.dist_eq, hw, huv, ← hψ.dist_eq ⟨u, hu_r⟩ ⟨v, hv_r⟩]
    exact hγ.dist_source_apply ht
  have hd2 : dist w.1 v = (1 - t) * dist u v := by
    change dist w (⟨v, hv_r⟩ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) = _
    rw [← hψ.dist_eq, hw, huv, ← hψ.dist_eq ⟨u, hu_r⟩ ⟨v, hv_r⟩]
    exact hγ.dist_apply_target ht
  have hw_eq : w.1 = AffineMap.lineMap u v t :=
    eq_lineMap_of_dist_eq_mul_of_dist_eq_mul hd1 hd2
  rw [← hw]
  congr 1
  exact Subtype.ext hw_eq

/-- **Euclidean `Convex ℝ` transfer in small flat charts**: if `ψ : closedBall (0 : ℝ²) r → X` is
an isometry, then for every $\rho \le r$ and every geodesically convex set `S ⊆ X`,
`{u ∈ closedBall 0 ρ | ψ u ∈ S}` is Euclidean convex in `ℝ²`. -/
theorem convex_preimage_of_flatBallChart {X : Type*} [PseudoMetricSpace X] {r ρ : ℝ}
    (hρ : ρ ≤ r) {ψ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) r → X} (hψ : Isometry ψ)
    {S : Set X} (hS : IsGeodesicallyConvex S) :
    Convex ℝ {u : EuclideanSpace ℝ (Fin 2) |
      ∃ hu : u ∈ closedBall 0 ρ, ψ ⟨u, closedBall_subset_closedBall hρ hu⟩ ∈ S} := by
  rw [convex_iff_forall_pos]
  rintro u ⟨hu, huS⟩ v ⟨hv, hvS⟩ a b ha hb hab
  have hcomb_ρ : a • u + b • v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ :=
    convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ hu hv ha.le hb.le hab
  refine ⟨hcomb_ρ, ?_⟩
  have hb_mem : b ∈ Icc (0 : ℝ) 1 := ⟨hb.le, by linarith⟩
  have hseg := isGeodesicSegment_flatBallChartSegment hψ
    (closedBall_subset_closedBall hρ hu) (closedBall_subset_closedBall hρ hv)
  have hmem := isGeodesicallyConvex_iff.mp hS hseg huS hvS b hb_mem
  have hb_proj : (projIcc (0 : ℝ) 1 zero_le_one b).1 = b :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hb_mem)
  have hlm : AffineMap.lineMap u v (projIcc (0 : ℝ) 1 zero_le_one b).1 = a • u + b • v := by
    rw [hb_proj, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, show a = 1 - b by linarith]
    module
  dsimp only [flatBallChartSegment] at hmem
  convert hmem using 2
  exact Subtype.ext hlm.symm

end PolarAndSectors

/-! ### 4. Arzelà--Ascoli Geodesic Compactness, Collar Rims, and Boundary Arcs -/

section CompactnessRimAndArcs

/-- **Sequential compactness of geodesic segments**: in any compact metric space `X`, if
$x_n \to x$, $y_n \to y$, and $\gamma_n$ is a shortest geodesic segment from $x_n$ to $y_n$ for each
$n \in \mathbb{N}$, then there exist a shortest geodesic segment $\gamma$ from $x$ to $y$ and a
strictly monotone index extraction $\varphi : \mathbb{N} \to \mathbb{N}$ such that
$\gamma_{\varphi(k)} \to \gamma$ uniformly on $[0, 1]$. -/
theorem exists_subseq_isGeodesicSegment_of_tendsto {X : Type*} [MetricSpace X] [CompactSpace X]
    {x y : X} {xn yn : ℕ → X} {γn : ℕ → ℝ → X}
    (hx : Tendsto xn atTop (𝓝 x)) (hy : Tendsto yn atTop (𝓝 y))
    (hγ : ∀ n : ℕ, TauCeti.IsGeodesicSegment (γn n) (xn n) (yn n)) :
    ∃ (γ : ℝ → X) (φ : ℕ → ℕ),
      StrictMono φ ∧ TauCeti.IsGeodesicSegment γ x y ∧
      ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ Icc (0 : ℝ) 1, dist (γn (φ k) t) (γ t) < ε := by
  let I := Icc (0 : ℝ) 1
  set M := diam (univ : Set X)
  have hM_nn : 0 ≤ M := diam_nonneg
  have hdist_le_M : ∀ n : ℕ, dist (xn n) (yn n) ≤ M := fun n ↦
    dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
  let fn : ℕ → BoundedContinuousFunction I X := fun n ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t : I ↦ γn n t.1, (hγ n).continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
  have hfn_apply : ∀ (n : ℕ) (t : I), fn n t = γn n t.1 := fun _ _ ↦ rfl
  have hfn_lip : ∀ (n : ℕ) (s t : I), dist (fn n s) (fn n t) ≤ M * dist s t := by
    intro n s t
    rw [hfn_apply, hfn_apply, (hγ n).dist_eq s.1 s.2 t.1 t.2, Subtype.dist_eq, Real.dist_eq]
    nlinarith [abs_nonneg (s.1 - t.1), hdist_le_M n]
  let A : Set (BoundedContinuousFunction I X) := range fn
  have hequi : Equicontinuous ((↑) : A → I → X) := by
    intro t₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    rw [Metric.eventually_nhds_iff]
    refine ⟨ε / (M + 1), div_pos hε (by linarith), fun t ht ⟨_, ⟨n, rfl⟩⟩ ↦ ?_⟩
    calc dist (fn n t₀) (fn n t) ≤ M * dist t₀ t := hfn_lip n t₀ t
      _ ≤ (M + 1) * dist t₀ t := by nlinarith [dist_nonneg (x := t₀) (y := t)]
      _ < (M + 1) * (ε / (M + 1)) := by
          rw [dist_comm t₀ t]
          exact mul_lt_mul_of_pos_left ht (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hcomp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli univ isCompact_univ A (fun _ _ _ ↦ mem_univ _) hequi
  obtain ⟨g, _, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq fun n ↦ subset_closure ⟨n, rfl⟩
  classical
  let γ : ℝ → X := fun t ↦ if ht : t ∈ Icc (0 : ℝ) 1 then g ⟨t, ht⟩ else x
  have hpt_tend : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1),
      Tendsto (fun k ↦ γn (φ k) t) atTop (𝓝 (γ t)) := by
    intro t ht
    simp only [γ, dite_eq_left ht]
    rw [Metric.tendsto_atTop] at hφ_tend ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := hφ_tend ε hε
    exact ⟨K, fun k hk ↦ (BoundedContinuousFunction.dist_coe_le_dist ⟨t, ht⟩).trans_lt (hK k hk)⟩
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hγ0 : γ 0 = x := by
    have ht1 := hpt_tend 0 h0_mem
    have hcomp_x : Tendsto (fun k ↦ xn (φ k)) atTop (𝓝 x) := hx.comp hφ_mono.tendsto_atTop
    have ht2 : Tendsto (fun k ↦ γn (φ k) 0) atTop (𝓝 x) := by
      have heq_x : (fun k ↦ γn (φ k) 0) = fun k ↦ xn (φ k) := funext fun k ↦ (hγ (φ k)).source
      rwa [heq_x]
    exact tendsto_nhds_unique ht1 ht2
  have hγ1 : γ 1 = y := by
    have ht1 := hpt_tend 1 h1_mem
    have hcomp_y : Tendsto (fun k ↦ yn (φ k)) atTop (𝓝 y) := hy.comp hφ_mono.tendsto_atTop
    have ht2 : Tendsto (fun k ↦ γn (φ k) 1) atTop (𝓝 y) := by
      have heq_y : (fun k ↦ γn (φ k) 1) = fun k ↦ yn (φ k) := funext fun k ↦ (hγ (φ k)).target
      rwa [heq_y]
    exact tendsto_nhds_unique ht1 ht2
  have hγ_seg : TauCeti.IsGeodesicSegment γ x y := by
    refine ⟨hγ0, hγ1, fun s hs t ht ↦ ?_⟩
    have hlhs : Tendsto (fun k ↦ dist (γn (φ k) s) (γn (φ k) t)) atTop (𝓝 (dist (γ s) (γ t))) :=
      (hpt_tend s hs).dist (hpt_tend t ht)
    have hrhs : Tendsto (fun k ↦ |s - t| * dist (xn (φ k)) (yn (φ k))) atTop
        (𝓝 (|s - t| * dist x y)) :=
      tendsto_const_nhds.mul ((hx.comp hφ_mono.tendsto_atTop).dist (hy.comp hφ_mono.tendsto_atTop))
    have heq_fn : (fun k ↦ dist (γn (φ k) s) (γn (φ k) t)) =
        (fun k ↦ |s - t| * dist (xn (φ k)) (yn (φ k))) :=
      funext fun k ↦ (hγ (φ k)).dist_eq s hs t ht
    rw [heq_fn] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  refine ⟨γ, φ, hφ_mono, hγ_seg, fun ε hε ↦ ?_⟩
  rw [Metric.tendsto_atTop] at hφ_tend
  obtain ⟨K, hK⟩ := hφ_tend ε hε
  refine ⟨K, fun k hk t ht ↦ ?_⟩
  simp only [γ, dite_eq_left ht]
  exact (BoundedContinuousFunction.dist_coe_le_dist ⟨t, ht⟩).trans_lt (hK k hk)

/-- In a compact metric space, the topological closure of any weakly geodesically convex subset is
weakly geodesically convex. -/
theorem IsWeaklyGeodesicallyConvex.closure {X : Type*} [MetricSpace X] [CompactSpace X]
    {S : Set X} (hS : IsWeaklyGeodesicallyConvex S) :
    IsWeaklyGeodesicallyConvex (_root_.closure S) := by
  rw [isWeaklyGeodesicallyConvex_iff]
  intro x hx y hy
  obtain ⟨xn, hxn_mem, hxn_tend⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨yn, hyn_mem, hyn_tend⟩ := mem_closure_iff_seq_limit.mp hy
  choose γn hγn_seg hγn_in using fun n ↦
    isWeaklyGeodesicallyConvex_iff.mp hS (xn n) (hxn_mem n) (yn n) (hyn_mem n)
  obtain ⟨γ, φ, _, hγ_seg, hunif⟩ :=
    exists_subseq_isGeodesicSegment_of_tendsto hxn_tend hyn_tend hγn_seg
  refine ⟨γ, hγ_seg, fun t ht ↦ ?_⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := hunif ε hε
  exact ⟨γn (φ K) t, hγn_in (φ K) t ht, by rw [dist_comm]; exact hK K le_rfl t ht⟩

private lemma prod_dist_two_eq_sqrt {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (x y : WithLp 2 (α × β)) :
    dist x y = Real.sqrt (dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2) := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [WithLp.prod_dist_eq_add hp x y]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow]

/-- **Cylindrical collar rim geodesic convexity**: for any pseudometric space `Y`, the rim
`{p : WithLp 2 (Y × Ici (0 : ℝ)) | p.snd.1 = 0}` is geodesically convex. -/
theorem isGeodesicallyConvex_rim_withLp_ici {Y : Type*} [PseudoMetricSpace Y] :
    IsGeodesicallyConvex {p : WithLp 2 (Y × Ici (0 : ℝ)) | p.snd.1 = 0} := by
  rw [isGeodesicallyConvex_iff]
  intro γ x y hγ hx hy t ht
  change (γ t).snd.1 = 0
  have hnn : 0 ≤ (γ t).snd.1 := (γ t).snd.2
  by_contra hne
  have hpos : 0 < (γ t).snd.1 := lt_of_le_of_ne hnn (Ne.symm hne)
  have hdxy : dist x y = dist x.fst y.fst := by
    rw [prod_dist_two_eq_sqrt, Subtype.dist_eq, hx, hy, dist_self, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq dist_nonneg]
  have hdxt : dist x.fst (γ t).fst < dist x (γ t) := by
    calc dist x.fst (γ t).fst
      _ = Real.sqrt (dist x.fst (γ t).fst ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ < Real.sqrt (dist x.fst (γ t).fst ^ 2 + dist x.snd (γ t).snd ^ 2) := by
          refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
          rw [Subtype.dist_eq, hx, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hpos]
          nlinarith [sq_pos_of_pos hpos]
      _ = dist x (γ t) := (prod_dist_two_eq_sqrt x (γ t)).symm
  have hdty : dist (γ t).fst y.fst ≤ dist (γ t) y := WithLp.dist_fst_le (γ t) y
  have htri : dist x.fst y.fst ≤ dist x.fst (γ t).fst + dist (γ t).fst y.fst :=
    dist_triangle x.fst (γ t).fst y.fst
  have hsum : dist x (γ t) + dist (γ t) y = dist x y := by
    rw [hγ.dist_source_apply ht, hγ.dist_apply_target ht]
    ring
  linarith

/-- For any pseudometric space `Y`, the nonpositive height half-space
`{p : WithLp 2 (Y × ℝ) | p.snd ≤ 0}` is geodesically convex. -/
theorem isGeodesicallyConvex_nonpos_withLp_real {Y : Type*} [PseudoMetricSpace Y] :
    IsGeodesicallyConvex {p : WithLp 2 (Y × ℝ) | p.snd ≤ 0} := by
  rw [isGeodesicallyConvex_iff]
  intro γ x y hγ hx hy t ht
  change (γ t).snd ≤ 0
  by_contra hgt_pos
  have hpos : 0 < (γ t).snd := not_le.mp hgt_pos
  set a : ℝ := -x.snd
  set b : ℝ := -y.snd
  set c : ℝ := (γ t).snd
  have ha : 0 ≤ a := neg_nonneg.mpr hx
  have hb : 0 ≤ b := neg_nonneg.mpr hy
  have hdxy : dist x y = Real.sqrt (dist x.fst y.fst ^ 2 + (a - b) ^ 2) := by
    rw [prod_dist_two_eq_sqrt, Real.dist_eq, sq_abs]
    congr 2
    simp only [a, b]
    ring
  have hdxt : Real.sqrt (dist x.fst (γ t).fst ^ 2 + a ^ 2) < dist x (γ t) := by
    rw [prod_dist_two_eq_sqrt, Real.dist_eq, sq_abs]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have h1 : x.snd - (γ t).snd = -(a + c) := by simp only [a, c]; ring
    rw [h1]
    nlinarith [sq_pos_of_pos hpos]
  have hdty : Real.sqrt (dist (γ t).fst y.fst ^ 2 + b ^ 2) < dist (γ t) y := by
    rw [prod_dist_two_eq_sqrt, Real.dist_eq, sq_abs]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have h1 : (γ t).snd - y.snd = c + b := by simp only [b, c]; ring
    rw [h1]
    nlinarith [sq_pos_of_pos hpos]
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, a]
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![dist x.fst (γ t).fst, 0]
  let u₂ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![dist x.fst (γ t).fst + dist (γ t).fst y.fst, b]
  have hu1_m : dist u₁ m = Real.sqrt (dist x.fst (γ t).fst ^ 2 + a ^ 2) := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    congr 1
    simp only [u₁, m, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.dist_eq, sq_abs]
    ring
  have hm_u2 : dist m u₂ = Real.sqrt (dist (γ t).fst y.fst ^ 2 + b ^ 2) := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    congr 1
    simp only [m, u₂, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.dist_eq, sq_abs]
    ring
  have hxy_le_u1u2 : dist x y ≤ dist u₁ u₂ := by
    rw [hdxy, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_sqrt ?_
    simp only [u₁, u₂, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.dist_eq, sq_abs]
    have htri := dist_triangle x.fst (γ t).fst y.fst
    have hnn1 : 0 ≤ dist x.fst y.fst := dist_nonneg
    nlinarith
  have htri2 := dist_triangle u₁ m u₂
  have hsum : dist x (γ t) + dist (γ t) y = dist x y := by
    rw [hγ.dist_source_apply ht, hγ.dist_apply_target ht]
    ring
  linarith

/-- **Lebesgue-mesh subdivision of a local geodesic arc**: every `IsLocalGeodesicArc γ x y L` on
$[0, 1]$ admits a positive mesh count $N \ge 2$ such that `γ` restricted to each subinterval
$[k / N, (k + 1) / N]$ is a shortest geodesic segment (`TauCeti.IsGeodesicSegment`). -/
theorem IsLocalGeodesicArc.exists_nat_subdivision_isGeodesicSegment {X : Type*}
    [PseudoMetricSpace X] {γ : ℝ → X} {x y : X} {L : ℝ} (hγ : IsLocalGeodesicArc γ x y L) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ k : Fin N,
      TauCeti.IsGeodesicSegment
        (fun s ↦ γ (AffineMap.lineMap ((k.1 : ℝ) / N) (((k.1 : ℝ) + 1) / N) s))
        (γ ((k.1 : ℝ) / N)) (γ (((k.1 : ℝ) + 1) / N)) := by
  rcases isLocalGeodesicArc_iff.mp hγ with ⟨hL_nn, _, _, hloc⟩
  choose ε hε_pos hε_dist using fun t : Icc (0 : ℝ) 1 ↦ hloc t.1 t.2
  have hcov : (Icc (0 : ℝ) 1 : Set ℝ) ⊆
      ⋃ t : Icc (0 : ℝ) 1, Ioo (t.1 - ε t / 2) (t.1 + ε t / 2) := fun u hu ↦
    mem_iUnion.mpr ⟨⟨u, hu⟩, by linarith [hε_pos ⟨u, hu⟩], by linarith [hε_pos ⟨u, hu⟩]⟩
  obtain ⟨F, hF_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : Icc (0 : ℝ) 1 ↦ Ioo (t.1 - ε t / 2) (t.1 + ε t / 2))
    (fun _ ↦ isOpen_Ioo) hcov
  have hF_ne : F.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 := hF_cov (left_mem_Icc.mpr zero_le_one)
    simp [hemp] at h0
  let δ : ℝ := F.inf' hF_ne fun t ↦ ε t / 2
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hF_ne).mpr fun t _ ↦ half_pos (hε_pos t)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  let N := max N₀ 2
  have hN2 : 2 ≤ N := le_max_right N₀ 2
  have hN_pos : (0 : ℝ) < N := by positivity
  have hmesh : (1 : ℝ) / N < δ := by
    have hgt : 1 / δ < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_max_left N₀ 2)
    rwa [div_lt_iff₀ hδ_pos, mul_comm, ← div_lt_iff₀ hN_pos] at hgt
  refine ⟨N, hN2, fun k ↦ ?_⟩
  set a : ℝ := (k.1 : ℝ) / N
  set b : ℝ := ((k.1 : ℝ) + 1) / N
  have hk_lt : (k.1 : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt k.2
  have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hN_pos).mpr (by linarith)⟩
  have hb_mem : b ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hN_pos).mpr hk_lt⟩
  obtain ⟨t₀, ht₀F, ha_in⟩ := mem_iUnion₂.mp (hF_cov ha_mem)
  have hδ_le : δ ≤ ε t₀ / 2 := Finset.inf'_le (fun t ↦ ε t / 2) ht₀F
  have hb_sub_a : b - a = 1 / N := by simp only [a, b]; ring
  have hsub_ball : ∀ s ∈ Icc (0 : ℝ) 1,
      AffineMap.lineMap a b s ∈ Icc (0 : ℝ) 1 ∩ Icc (t₀.1 - ε t₀) (t₀.1 + ε t₀) := by
    intro s hs
    rw [AffineMap.lineMap_apply_ring', hb_sub_a]
    have hsN_nn : 0 ≤ s * (1 / N) := mul_nonneg hs.1 (by positivity)
    have hsN_le : s * (1 / N) ≤ 1 / N := by
      simpa using mul_le_mul_of_nonneg_right hs.2 (by positivity : (0 : ℝ) ≤ 1 / N)
    exact ⟨⟨by linarith [ha_mem.1], by linarith [hb_mem.2, hb_sub_a]⟩,
      ⟨by linarith [ha_in.1, hmesh, hδ_le], by linarith [ha_in.2, hmesh, hδ_le]⟩⟩
  have hd_ab : dist (γ a) (γ b) = L * (1 / N) := by
    have h0 := hsub_ball 0 ⟨le_rfl, zero_le_one⟩
    have h1 := hsub_ball 1 ⟨zero_le_one, le_rfl⟩
    simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at h0 h1
    rw [hε_dist t₀ a h0 b h1, show a - b = -(1 / N) by linarith [hb_sub_a], abs_neg,
      abs_of_pos (by positivity)]
  refine ⟨by rw [AffineMap.lineMap_apply_zero], by rw [AffineMap.lineMap_apply_one],
    fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  rw [hε_dist t₀ _ (hsub_ball s₁ hs₁) _ (hsub_ball s₂ hs₂), hd_ab]
  have hdiff : AffineMap.lineMap a b s₁ - AffineMap.lineMap a b s₂ = (s₁ - s₂) * (1 / N) := by
    rw [AffineMap.lineMap_apply_ring', AffineMap.lineMap_apply_ring', hb_sub_a]
    ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / N)]
  ring

/-- **Subdivision counterexample for boundary local geodesic arcs**: in any `MetricSpace X`, if
`K ⊆ X` is geodesically convex and `γ` is a positive-speed `IsLocalGeodesicArc γ x y L` ($0 < L$)
with `γ '' Icc 0 1 ⊆ K`, subdividing `γ` into finitely many geodesic subsegments produces a subset
`S ⊆ K` satisfying `geodesicConvexHull S = K` yet `¬ (γ '' Icc 0 1 ⊆ S)`. -/
theorem exists_subdivision_hull_eq_not_subset {X : Type*} [MetricSpace X] {K : Set X}
    (hK : IsGeodesicallyConvex K) {γ : ℝ → X} {x y : X} {L : ℝ}
    (hγ : IsLocalGeodesicArc γ x y L) (hL : 0 < L) (hγK : γ '' Icc 0 1 ⊆ K) :
    ∃ S : Set X, S ⊆ K ∧ geodesicConvexHull S = K ∧ ¬ (γ '' Icc 0 1 ⊆ S) := by
  obtain ⟨N, hN2, hseg⟩ := hγ.exists_nat_subdivision_isGeodesicSegment
  have hN_pos : (0 : ℝ) < N := by positivity
  let grid : Set X := (fun k : Fin (N + 1) ↦ γ ((k.1 : ℝ) / N)) '' univ
  let S : Set X := (K \ γ '' Ioo 0 1) ∪ grid
  have hgrid_K : grid ⊆ K := by
    rintro _ ⟨k, _, rfl⟩
    refine hγK ⟨(k.1 : ℝ) / N, ⟨by positivity, (div_le_one hN_pos).mpr ?_⟩, rfl⟩
    exact_mod_cast Nat.le_of_lt_succ k.2
  have hSK : S ⊆ K := union_subset sdiff_subset hgrid_K
  have hγ_hull : γ '' Icc 0 1 ⊆ geodesicConvexHull S := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases ht1 : t = 1
    · subst ht1
      refine subset_geodesicConvexHull S (Or.inr ⟨⟨N, Nat.lt_succ_self N⟩, mem_univ _, ?_⟩)
      simp [div_self hN_pos.ne']
    · have ht_lt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
      have hNt_lt : t * N < N := by nlinarith
      let m : ℕ := ⌊t * N⌋₊
      have hm_nn : 0 ≤ t * N := mul_nonneg ht.1 hN_pos.le
      have hm_lt : m < N := (Nat.floor_lt hm_nn).mpr hNt_lt
      let k : Fin N := ⟨m, hm_lt⟩
      have hk0 : γ ((k.1 : ℝ) / N) ∈ S :=
        Or.inr ⟨⟨m, Nat.lt_succ_of_lt hm_lt⟩, mem_univ _, rfl⟩
      have hk1 : γ (((k.1 : ℝ) + 1) / N) ∈ S := by
        refine Or.inr ⟨⟨m + 1, Nat.succ_lt_succ hm_lt⟩, mem_univ _, ?_⟩
        simp [k]
      set s : ℝ := t * N - m
      have hs_mem : s ∈ Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Nat.floor_le hm_nn),
          by linarith [Nat.lt_floor_add_one (t * N)]⟩
      have hlm : AffineMap.lineMap ((k.1 : ℝ) / N) (((k.1 : ℝ) + 1) / N) s = t := by
        rw [AffineMap.lineMap_apply_ring']
        simp only [k, s]
        field_simp [hN_pos.ne']
        ring
      rw [← hlm]
      exact isGeodesicallyConvex_iff.mp (isGeodesicallyConvex_geodesicConvexHull S) (hseg k)
        (subset_geodesicConvexHull S hk0) (subset_geodesicConvexHull S hk1) s hs_mem
  have hK_sub : K ⊆ geodesicConvexHull S := by
    intro z hz
    by_cases hz_arc : z ∈ γ '' Ioo 0 1
    · exact hγ_hull ((image_mono Ioo_subset_Icc_self) hz_arc)
    · exact subset_geodesicConvexHull S (Or.inl ⟨hz, hz_arc⟩)
  have hhull_eq : geodesicConvexHull S = K :=
    Subset.antisymm (geodesicConvexHull_min hSK hK) hK_sub
  refine ⟨S, hSK, hhull_eq, fun hsub ↦ ?_⟩
  have hinj0 : InjOn γ (Ioo 0 (1 / (N : ℝ))) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have hs₁' : s₁ * N ∈ Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [hs₁.1], by linarith [(lt_div_iff₀ hN_pos).mp hs₁.2]⟩
    have hs₂' : s₂ * N ∈ Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [hs₂.1], by linarith [(lt_div_iff₀ hN_pos).mp hs₂.2]⟩
    let k0 : Fin N := ⟨0, by omega⟩
    have hd := (hseg k0).dist_eq (s₁ * N) hs₁' (s₂ * N) hs₂'
    have hlm_z : ∀ u : ℝ,
        AffineMap.lineMap ((k0.1 : ℝ) / N) (((k0.1 : ℝ) + 1) / N) (u * N) = u := by
      intro u
      rw [AffineMap.lineMap_apply_ring']
      simp only [k0, Nat.cast_zero, zero_div, zero_add]
      field_simp [hN_pos.ne']
      ring
    rw [hlm_z s₁, hlm_z s₂, heq, dist_self] at hd
    have hd01 := (hseg k0).dist_eq 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
    simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, zero_sub, abs_neg,
      abs_one, one_mul] at hd01
    have hpos_seg : 0 < dist (γ ((k0.1 : ℝ) / N)) (γ (((k0.1 : ℝ) + 1) / N)) := by
      rcases isLocalGeodesicArc_iff.mp hγ with ⟨_, _, _, hloc⟩
      by_contra hle
      have hle' : dist (γ 0) (γ (1 / (N : ℝ))) ≤ 0 := by
        simpa [k0] using not_lt.mp hle
      have h0d : dist (γ 0) (γ (1 / (N : ℝ))) = 0 :=
        le_antisymm hle' dist_nonneg
      obtain ⟨ε₀, hε₀, hloc₀⟩ := hloc 0 ⟨le_rfl, zero_le_one⟩
      set δ₀ := min (1 / (2 * (N : ℝ))) (ε₀ / 2)
      have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (half_pos hε₀)
      have hδ₀_N : δ₀ * N ∈ Icc (0 : ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        have hle1 : δ₀ ≤ 1 / (2 * (N : ℝ)) := min_le_left _ _
        calc δ₀ * N ≤ (1 / (2 * (N : ℝ))) * N := mul_le_mul_of_nonneg_right hle1 hN_pos.le
          _ = 1 / 2 := by field_simp [hN_pos.ne']
          _ ≤ 1 := by norm_num
      have hd_sub := (hseg k0).dist_eq 0 ⟨le_rfl, zero_le_one⟩ (δ₀ * N) hδ₀_N
      rw [AffineMap.lineMap_apply_zero, hlm_z δ₀] at hd_sub
      simp only [k0, Nat.cast_zero, zero_div, zero_add] at hd_sub
      rw [h0d, mul_zero] at hd_sub
      have hd_loc := hloc₀ 0 ⟨⟨le_rfl, zero_le_one⟩, ⟨by linarith, by linarith⟩⟩ δ₀
        ⟨⟨hδ₀_pos.le, by
          have : δ₀ * N ≤ 1 := hδ₀_N.2
          have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
          nlinarith⟩,
        ⟨by linarith [min_le_right (1 / (2 * (N : ℝ))) (ε₀ / 2)],
          by linarith [min_le_right (1 / (2 * (N : ℝ))) (ε₀ / 2)]⟩⟩
      rw [hd_sub, zero_sub, abs_neg, abs_of_pos hδ₀_pos] at hd_loc
      nlinarith
    have hzero : |s₁ * N - s₂ * N| = 0 := (mul_eq_zero.mp hd.symm).resolve_right hpos_seg.ne'
    have heqN : s₁ * N = s₂ * N := sub_eq_zero.mp (abs_eq_zero.mp hzero)
    exact mul_right_cancel₀ hN_pos.ne' heqN
  have hinf_Ioo : (Ioo (0 : ℝ) (1 / (N : ℝ))).Infinite :=
    Ioo_infinite (by positivity)
  have hinf_img : (γ '' Ioo 0 (1 / (N : ℝ))).Infinite := hinf_Ioo.image hinj0
  have hgrid_fin : grid.Finite := (finite_univ.image _)
  have hsub_grid : γ '' Ioo 0 (1 / (N : ℝ)) ⊆ grid := by
    intro z hz
    have hz_Ioo : z ∈ γ '' Ioo 0 1 := by
      refine image_mono (Ioo_subset_Ioo_right ?_) hz
      exact (div_le_one hN_pos).mpr (by exact_mod_cast (by omega : 1 ≤ N))
    have hzS : z ∈ S := hsub ((image_mono Ioo_subset_Icc_self) hz_Ioo)
    rcases hzS with ⟨_, hnot⟩ | hmem_g
    · exact absurd hz_Ioo hnot
    · exact hmem_g
  exact hinf_img (hgrid_fin.subset hsub_grid)

/-- **Concrete subdivision counterexample on the flat cylinder `WithLp 2 (AddCircle 4 × ℝ)`**:
for $K = \{p \mid 0 \le p.\mathrm{snd}\}$ and the non-segment boundary local geodesic arc
$\gamma(t) = ([3t], 0)$ of speed $3 > 1 = d(\gamma(0), \gamma(1))$, there exists $S \subseteq K$
with `geodesicConvexHull S = K`, `γ '' Icc 0 1 ⊆ frontier (geodesicConvexHull S)`, and
`¬ (γ '' Icc 0 1 ⊆ S)`. -/
theorem exists_cylinder_boundary_arc_not_subset_witness :
    ∃ (K S : Set (WithLp 2 (AddCircle (4 : ℝ) × ℝ)))
      (γ : ℝ → WithLp 2 (AddCircle (4 : ℝ) × ℝ)),
        IsGeodesicallyConvex K ∧
        S ⊆ K ∧
        geodesicConvexHull S = K ∧
        IsLocalGeodesicArc γ (γ 0) (γ 1) 3 ∧
        ¬ TauCeti.IsGeodesicSegment γ (γ 0) (γ 1) ∧
        γ '' Icc 0 1 ⊆ K ∩ frontier K ∧
        ¬ (γ '' Icc 0 1 ⊆ S) := by
  let flip : WithLp 2 (AddCircle (4 : ℝ) × ℝ) ≃ᵢ WithLp 2 (AddCircle (4 : ℝ) × ℝ) :=
    { toFun := fun p ↦ WithLp.toLp 2 (p.fst, -p.snd)
      invFun := fun p ↦ WithLp.toLp 2 (p.fst, -p.snd)
      left_inv := fun p ↦ by
        simp only [WithLp.toLp_fst, WithLp.toLp_snd, neg_neg]
        exact WithLp.toLp_ofLp 2 p
      right_inv := fun p ↦ by
        simp only [WithLp.toLp_fst, WithLp.toLp_snd, neg_neg]
        exact WithLp.toLp_ofLp 2 p
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
        rw [prod_dist_two_eq_sqrt, prod_dist_two_eq_sqrt]
        simp }
  let K : Set (WithLp 2 (AddCircle (4 : ℝ) × ℝ)) := {p | 0 ≤ p.snd}
  have hK_eq : K = flip '' {p : WithLp 2 (AddCircle (4 : ℝ) × ℝ) | p.snd ≤ 0} := by
    ext p
    simp only [K, mem_ofPred_eq, mem_image]
    constructor
    · intro hp
      refine ⟨flip p, by simpa [flip] using neg_nonpos.mpr hp, flip.apply_symm_apply p⟩
    · rintro ⟨q, hq, rfl⟩
      simpa [flip] using neg_nonneg.mpr hq
  have hK_conv : IsGeodesicallyConvex K := by
    rw [hK_eq]
    exact flip.isGeodesicallyConvex_image isGeodesicallyConvex_nonpos_withLp_real
  let γ : ℝ → WithLp 2 (AddCircle (4 : ℝ) × ℝ) :=
    fun t ↦ WithLp.toLp 2 (((3 * t : ℝ) : AddCircle (4 : ℝ)), 0)
  have hγ_loc : IsLocalGeodesicArc γ (γ 0) (γ 1) 3 := by
    rw [isLocalGeodesicArc_iff]
    refine ⟨by norm_num, rfl, rfl, fun t _ ↦ ⟨1 / 4, by norm_num, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩⟩
    rw [prod_dist_two_eq_sqrt]
    simp only [γ, WithLp.toLp_fst, WithLp.toLp_snd, dist_self, zero_pow two_ne_zero, add_zero,
      dist_eq_norm, ← QuotientAddGroup.mk_sub]
    have hsub : (3 * s₁ - 3 * s₂ : ℝ) = 3 * (s₁ - s₂) := by ring
    rw [hsub]
    have habs : |3 * (s₁ - s₂)| ≤ |(4 : ℝ)| / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hdiff : |s₁ - s₂| ≤ 1 / 2 := by
        rw [abs_le]
        exact ⟨by linarith [hs₁.2.1, hs₂.2.2], by linarith [hs₁.2.2, hs₂.2.1]⟩
      have hhalf : |(4 : ℝ)| / 2 = 2 := by norm_num
      linarith
    rw [(AddCircle.norm_coe_eq_abs_iff (4 : ℝ) (by norm_num)).mpr habs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    exact Real.sqrt_sq (by positivity)
  have hnot_seg : ¬ TauCeti.IsGeodesicSegment γ (γ 0) (γ 1) := by
    intro hseg
    have hd01 : dist (γ 0) (γ 1) = 1 := by
      rw [prod_dist_two_eq_sqrt]
      simp only [γ, WithLp.toLp_fst, WithLp.toLp_snd, mul_zero, mul_one, dist_self,
        zero_pow two_ne_zero, add_zero, QuotientAddGroup.mk_zero, dist_zero_left]
      have heq : ((3 : ℝ) : AddCircle (4 : ℝ)) = ((-1 : ℝ) : AddCircle (4 : ℝ)) := by
        rw [show (3 : ℝ) = (-1 : ℝ) + 4 by norm_num]
        exact AddCircle.coe_add_period (4 : ℝ) (-1 : ℝ)
      have habs1 : |(-1 : ℝ)| ≤ |(4 : ℝ)| / 2 := by norm_num
      rw [heq, (AddCircle.norm_coe_eq_abs_iff (4 : ℝ) (by norm_num)).mpr habs1,
        abs_neg, abs_one, one_pow, Real.sqrt_one]
    have hd_half : dist (γ 0) (γ (1 / 2)) = 3 / 2 := by
      rw [prod_dist_two_eq_sqrt]
      simp only [γ, WithLp.toLp_fst, WithLp.toLp_snd, mul_zero, dist_self,
        zero_pow two_ne_zero, add_zero, QuotientAddGroup.mk_zero, dist_zero_left]
      have h32 : (3 * (1 / 2 : ℝ)) = 3 / 2 := by ring
      have habs2 : |(3 / 2 : ℝ)| ≤ |(4 : ℝ)| / 2 := by norm_num
      rw [h32, (AddCircle.norm_coe_eq_abs_iff (4 : ℝ) (by norm_num)).mpr habs2,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), Real.sqrt_sq (by norm_num)]
    have hmid := hseg.dist_source_apply (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    linarith
  have hγ_K : γ '' Icc 0 1 ⊆ K := by
    rintro _ ⟨t, _, rfl⟩
    simp [K, γ]
  have hγ_front : γ '' Icc 0 1 ⊆ K ∩ frontier K := by
    rintro _ ⟨t, ht, rfl⟩
    have hmemK : γ t ∈ K := hγ_K ⟨t, ht, rfl⟩
    refine ⟨hmemK, subset_closure hmemK, fun hint ↦ ?_⟩
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (IsOpen.mem_nhds isOpen_interior hint)
    let q : WithLp 2 (AddCircle (4 : ℝ) × ℝ) := WithLp.toLp 2 ((γ t).fst, -(r / 2))
    have hq_dist : dist q (γ t) < r := by
      rw [prod_dist_two_eq_sqrt]
      simp only [q, γ, WithLp.toLp_fst, WithLp.toLp_snd, dist_self, zero_pow two_ne_zero, zero_add,
        Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hr_pos),
        Real.sqrt_sq (half_pos hr_pos).le]
      exact half_lt_self hr_pos
    have hq_in : q ∈ K := interior_subset (hball hq_dist)
    change 0 ≤ -(r / 2) at hq_in
    linarith
  obtain ⟨S, hSK, hhull, hnot_sub⟩ :=
    exists_subdivision_hull_eq_not_subset hK_conv hγ_loc (by norm_num) hγ_K
  exact ⟨K, S, γ, hK_conv, hSK, hhull, hγ_loc, hnot_seg, hγ_front, hnot_sub⟩

/-- **Removable-arc exclusion from `Metric.geodesicConvexHull`**: if $S$ is disjoint from an arc
subset $A$ (for instance $A = \gamma((0, 1))$) and removing $A$ from `geodesicConvexHull S`
preserves geodesic convexity, then `geodesicConvexHull S` is disjoint from $A$ (so $A \not\subseteq
\mathrm{geodesicConvexHull}(S)$ whenever $A$ is nonempty). -/
theorem disjoint_openArc_geodesicConvexHull_of_sdiff_convex {X : Type*} [PseudoMetricSpace X]
    {S A : Set X} (hdisj : Disjoint S A)
    (hconv : IsGeodesicallyConvex (geodesicConvexHull S \ A)) :
    Disjoint A (geodesicConvexHull S) := by
  have hS_sub : S ⊆ geodesicConvexHull S \ A :=
    subset_sdiff.mpr ⟨subset_geodesicConvexHull S, hdisj⟩
  have hhull_sub : geodesicConvexHull S ⊆ geodesicConvexHull S \ A :=
    geodesicConvexHull_min hS_sub hconv
  exact disjoint_left.mpr fun _ hxA hxH ↦ (hhull_sub hxH).2 hxA

end CompactnessRimAndArcs

end Metric
