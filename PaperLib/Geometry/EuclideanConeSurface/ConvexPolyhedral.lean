module

public import PaperLib.Geometry.Convex.Blaschke
public import PaperLib.Geometry.Convex.Zonotope
public import PaperLib.Geometry.ConvexBoundary.ConvexPerimeter
public import PaperLib.Geometry.Metric.Alexandrov.Basic
public import PaperLib.Geometry.Metric.GeodesicConvexity
public import PaperLib.Geometry.Metric.MetricCone
public import PaperLib.Geometry.Metric.ReshetnyakGluing.MetricGlue
public import TauCeti.Topology.JordanCurve.Basic

import Mathlib.Analysis.Convex.Measure

/-!
# Intrinsic Convex Polyhedral Spheres, Extrinsic Polyhedra, Quasigeodesics, and Metric Doubles

This module defines canonical intrinsic and extrinsic carriers for three-dimensional convex
polyhedra and polyhedral surfaces under standard Lean axioms:

1. **Intrinsic convex polyhedral spheres (`PolyhedralSurface.ConvexPolyhedralSphere`)**:
   - Compact geodesic metric spheres (`Metric.IsAlexandrovSpace 0`) modeled locally around every
     point $p$ on the apex neighborhood of `Metric.MetricCone (AddCircle (coneAngle p))` with
     $0 < \omega_p \le 2\pi$, finite positive-curvature vertex set `vertices`, and Gauss--Bonnet
     total defect $\sum_{v \in V} (2\pi - \omega_v) = 4\pi$.
   - Defines intrinsic Euclidean Hausdorff surface area `surfaceArea := (μHE[2] Set.univ).toReal`
     (matching 2D Lebesgue area and 3D boundary Euclidean Hausdorff measure), proves isometry
     invariance `surfaceArea_eq_of_isometryEquiv`, and proves `3 ≤ P.vertices.card`, existence of a
     mergeable vertex pair `curvature v₁ + curvature v₂ < 2π` whenever `5 ≤ P.vertices.card`, and
     equicurvature `∀ v ∈ P.vertices, curvature v = π` when `P.vertices.card = 4` admits no
     mergeable pair.
2. **Metric doubles of planar convex bodies (`PolyhedralSurface.PlanarBodyDouble`)**:
   - Glues two isometric copies of a compact planar convex body $K \subset \mathbb{R}^2$ along
     `frontier K` via `PaperLib.Metric.MetricGlue`, with isometric sheet embeddings, sheet-swap
     isometry, and exact doubled Euclidean area
     `ConvexPolyhedralSphere.surfaceArea_eq_two_mul_volume_of_planarDouble`.
3. **Extrinsic convex polyhedra, homothets, surface-area monotonicity, and moduli**:
   - `PolyhedralSurface.IsExtrinsicConvexPolyhedron`, `PolyhedralSurface.PolyhedronModuliSpace n`
     (inheriting the Pompeiu--Hausdorff metric from `ConvexBody`), congruence `IsCongruentSet`,
     positive homothets `IsPositiveHomothet`, homothetic containment inside any body with nonempty
     interior (`exists_isPositiveHomothet_subset`), and surface-area monotonicity
     (`frontierArea_le_of_subset`).
4. **Geodesic polygons, simple closed quasigeodesics, and flat cylinders**:
   - `PolyhedralSurface.coneSector`, `PolyhedralSurface.ConvexPolyhedralSphere.HasConeSectorAngles`
     (with symmetry and uniqueness of intrinsic sector angles under apex-preserving cone charts),
     `PolyhedralSurface.GeodesicPolygon`, `PolyhedralSurface.SimpleClosedQuasigeodesic` (coupled to
     local cone-sector charts and half-surface Gauss--Bonnet, proving partial-curvature
     decomposition $\omega^+(q) + \omega^-(q) = \omega(q)$, vertex-free angle rigidity
     $\alpha(q) = \beta(q) = \pi$, flat-corner impossibility `not_of_flat_strict_corner`, and
     absence of vertex-free closed geodesics on $3$-vertex spheres), and
     `PolyhedralSurface.FlatCylinder`.

## Main declarations

- `PolyhedralSurface.ConvexPolyhedralSphere`,
  `PolyhedralSurface.ConvexPolyhedralSphere.curvature`,
  `PolyhedralSurface.ConvexPolyhedralSphere.surfaceArea`,
  `PolyhedralSurface.ConvexPolyhedralSphere.surfaceArea_eq_of_isometryEquiv`,
  `PolyhedralSurface.ConvexPolyhedralSphere.surfaceArea_eq_two_mul_volume_of_planarDouble`,
  `PolyhedralSurface.ConvexPolyhedralSphere.isometryEquiv_coneAngle_eq`,
  `PolyhedralSurface.ConvexPolyhedralSphere.three_le_card_vertices`,
  `PolyhedralSurface.ConvexPolyhedralSphere.exists_mergeable_pair_of_five_le`,
  `PolyhedralSurface.ConvexPolyhedralSphere.curvature_eq_pi_of_card_four`
- `PolyhedralSurface.coneSector`,
  `PolyhedralSurface.ConvexPolyhedralSphere.HasConeSectorAngles`,
  `PolyhedralSurface.ConvexPolyhedralSphere.HasConeSectorAngles.symm`,
  `PolyhedralSurface.ConvexPolyhedralSphere.HasConeSectorAngles.unique`
- `PolyhedralSurface.PlanarBodyDouble`, `PolyhedralSurface.PlanarBodyDouble.swapSheets`
- `PolyhedralSurface.IsExtrinsicConvexPolyhedron`, `PolyhedralSurface.PolyhedronModuliSpace`,
  `PolyhedralSurface.IsCongruentSet`, `PolyhedralSurface.IsPositiveHomothet`,
  `PolyhedralSurface.exists_isPositiveHomothet_subset`,
  `PolyhedralSurface.frontierArea_le_of_subset`
- `PolyhedralSurface.GeodesicPolygon`, `PolyhedralSurface.SimpleClosedQuasigeodesic`,
  `PolyhedralSurface.SimpleClosedQuasigeodesic.not_of_flat_strict_corner`,
  `PolyhedralSurface.SimpleClosedQuasigeodesic.not_verticesOn_empty_of_card_three`,
  `PolyhedralSurface.FlatCylinder`,
  `PolyhedralSurface.RealizesPolyhedralSphere.surfaceArea_eq_frontierArea_of_nonempty_interior`
-/

public section

universe u

open Set Metric Topology BigOperators MeasureTheory

namespace PolyhedralSurface

/-! ### 1. Intrinsic Convex Polyhedral Spheres and Vertex-Curvature Combinatorics -/

/-- An **intrinsic convex polyhedral sphere**: a compact non-negatively curved geodesic metric
space homeomorphic to $S^2$ in which every point $p$ has a closed metric ball isometric (fixing
the apex) to a closed apex ball in the $2$-dimensional Euclidean cone
`Metric.MetricCone (AddCircle (coneAngle p))` of cone angle $0 < \theta_p \le 2\pi$, with finite
singular vertex set `vertices = {p | coneAngle p < 2π}` satisfying Gauss--Bonnet
$\sum_{v \in \mathrm{vertices}} (2\pi - \theta_v) = 4\pi$. -/
structure ConvexPolyhedralSphere : Type (u + 1) where
  /-- Underlying point type of the polyhedral surface. -/
  Carrier : Type u
  /-- Intrinsic metric on `Carrier`. -/
  [metricSpace : MetricSpace Carrier]
  /-- Borel measurable space on `Carrier`. -/
  [measurableSpace : MeasurableSpace Carrier]
  /-- Compatibility of `measurableSpace` with the metric topology on `Carrier`. -/
  [borelSpace : BorelSpace Carrier]
  /-- Compactness of `Carrier`. -/
  [compactSpace : CompactSpace Carrier]
  /-- Global shortest-path geodesic structure on `Carrier`. -/
  [isGeodesicSpace : TauCeti.IsGeodesicSpace Carrier]
  /-- Non-negative Alexandrov curvature (`CBB(0)`). -/
  isAlexandrovZero : Metric.IsAlexandrovSpace 0 Carrier
  /-- Topological homeomorphism to the unit $2$-sphere in $\mathbb{R}^3$. -/
  isTopologicalSphere : Nonempty (Carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  /-- Total intrinsic cone angle $\theta_p \in (0, 2\pi]$ at each point $p$. -/
  coneAngle : Carrier → ℝ
  /-- Strict positivity of every cone angle. -/
  coneAngle_pos : ∀ p : Carrier, 0 < coneAngle p
  /-- Convexity (non-negative curvature) upper bound $\theta_p \le 2\pi$ at every point. -/
  coneAngle_le_two_pi : ∀ p : Carrier, coneAngle p ≤ 2 * Real.pi
  /-- Around every $p$, a closed ball of radius $r > 0$ is isometric to the apex ball of radius $r$
  in `Metric.MetricCone (AddCircle (coneAngle p))`. -/
  hasConeNeighborhood : ∀ p : Carrier,
    have : Fact (0 < coneAngle p) := ⟨coneAngle_pos p⟩
    ∃ (r : ℝ) (hr : 0 < r) (φ : Metric.closedBall
        (.vertex : Metric.MetricCone (AddCircle (coneAngle p))) r → Carrier),
      Isometry φ ∧
      φ ⟨.vertex, Metric.mem_closedBall_self hr.le⟩ = p ∧
      Set.range φ = Metric.closedBall p r
  /-- Finite set of true vertices (points of cone angle strictly less than $2\pi$). -/
  vertices : Finset Carrier
  /-- Membership in `vertices` characterizes strict angle defect $\theta_p < 2\pi$. -/
  mem_vertices_iff : ∀ p : Carrier, p ∈ vertices ↔ coneAngle p < 2 * Real.pi
  /-- Polyhedral Gauss--Bonnet formula $\sum_{v \in V} (2\pi - \theta_v) = 4\pi$. -/
  gauss_bonnet : ∑ v ∈ vertices, (2 * Real.pi - coneAngle v) = 4 * Real.pi

attribute [instance] ConvexPolyhedralSphere.metricSpace
attribute [instance] ConvexPolyhedralSphere.measurableSpace
attribute [instance] ConvexPolyhedralSphere.borelSpace
attribute [instance] ConvexPolyhedralSphere.compactSpace
attribute [instance] ConvexPolyhedralSphere.isGeodesicSpace

instance ConvexPolyhedralSphere.instCoeSort : CoeSort ConvexPolyhedralSphere.{u} (Type u) :=
  ⟨ConvexPolyhedralSphere.Carrier⟩

namespace ConvexPolyhedralSphere

section Curvature

variable (P : ConvexPolyhedralSphere.{u})

/-- Discrete Gaussian curvature (angle deficit) $\omega(p) = 2\pi - \theta_p$ at $p \in P$. -/
noncomputable def curvature (p : P) : ℝ :=
  2 * Real.pi - P.coneAngle p

theorem curvature_def (p : P) :
    P.curvature p = 2 * Real.pi - P.coneAngle p := by
  rfl

theorem curvature_nonneg (p : P) : 0 ≤ P.curvature p := by
  rw [curvature_def]
  linarith [P.coneAngle_le_two_pi p]

theorem curvature_lt_two_pi (p : P) : P.curvature p < 2 * Real.pi := by
  rw [curvature_def]
  linarith [P.coneAngle_pos p]

@[simp, grind =]
theorem curvature_pos_iff_mem_vertices {p : P} :
    0 < P.curvature p ↔ p ∈ P.vertices := by
  rw [curvature_def, P.mem_vertices_iff]
  constructor <;> intro h <;> linarith

@[simp, grind =]
theorem curvature_eq_zero_iff_not_mem_vertices {p : P} :
    P.curvature p = 0 ↔ p ∉ P.vertices := by
  rw [P.mem_vertices_iff, curvature_def]
  have hle := P.coneAngle_le_two_pi p
  constructor <;> intro h <;> linarith

@[simp]
theorem sum_curvature_vertices :
    ∑ v ∈ P.vertices, P.curvature v = 4 * Real.pi :=
  P.gauss_bonnet

/-- Intrinsic $2$-dimensional Euclidean Hausdorff surface area of `P`. -/
noncomputable def surfaceArea : ℝ :=
  (μHE[2] (Set.univ : Set P)).toReal

theorem surfaceArea_def :
    P.surfaceArea = (μHE[2] (Set.univ : Set P)).toReal := by
  rfl

theorem surfaceArea_nonneg : 0 ≤ P.surfaceArea := by
  rw [surfaceArea_def]
  exact ENNReal.toReal_nonneg

section
universe v

/-- **Intrinsic metric invariance of `surfaceArea`**: any global isometry `f : P₁ ≃ᵢ P₂` between
intrinsic convex polyhedral spheres preserves $2$-dimensional Euclidean Hausdorff surface area. -/
theorem surfaceArea_eq_of_isometryEquiv {P₁ : ConvexPolyhedralSphere.{u}}
    {P₂ : ConvexPolyhedralSphere.{v}} (f : P₁ ≃ᵢ P₂) :
    P₁.surfaceArea = P₂.surfaceArea := by
  rw [surfaceArea_def, surfaceArea_def,
    ← f.isometry.euclideanHausdorffMeasure_image (d := 2) Set.univ,
    Set.image_univ, f.surjective.range_eq]

end

/-- **Minimum vertex count**: every convex polyhedral sphere has at least $3$ true vertices. -/
theorem three_le_card_vertices : 3 ≤ P.vertices.card := by
  by_contra hlt
  have hle2 : P.vertices.card ≤ 2 := by omega
  have hsum_lt : (∑ v ∈ P.vertices, P.curvature v) < (P.vertices.card : ℝ) * (2 * Real.pi) ∨
      P.vertices = ∅ := by
    by_cases hemp : P.vertices = ∅
    · exact Or.inr hemp
    · left
      have hne : P.vertices.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      calc ∑ v ∈ P.vertices, P.curvature v
        _ < ∑ _v ∈ P.vertices, (2 * Real.pi) :=
            Finset.sum_lt_sum_of_nonempty hne fun v _ ↦ P.curvature_lt_two_pi v
        _ = (P.vertices.card : ℝ) * (2 * Real.pi) := by simp
  rw [P.sum_curvature_vertices] at hsum_lt
  rcases hsum_lt with hlt_card | hemp
  · have hcard_r : (P.vertices.card : ℝ) ≤ 2 := by exact_mod_cast hle2
    nlinarith [Real.pi_pos]
  · have hgb := P.sum_curvature_vertices
    rw [hemp, Finset.sum_empty] at hgb
    linarith [Real.pi_pos]

/-- **Pigeonhole vertex-merging existence for $n \ge 5$ vertices**: every convex polyhedral sphere
with at least $5$ vertices admits two distinct vertices whose curvatures sum to strictly less than
$2\pi$. -/
theorem exists_mergeable_pair_of_five_le (h5 : 5 ≤ P.vertices.card) :
    ∃ v₁ ∈ P.vertices, ∃ v₂ ∈ P.vertices,
      v₁ ≠ v₂ ∧ P.curvature v₁ + P.curvature v₂ < 2 * Real.pi := by
  classical
  by_contra hno
  push Not at hno
  have hcard_pos : 0 < P.vertices.card := by omega
  have hne : P.vertices.Nonempty := Finset.card_pos.mp hcard_pos
  obtain ⟨v₀, hv₀, hmin⟩ := P.vertices.exists_min_image P.curvature hne
  have herase_card : (P.vertices.erase v₀).card = P.vertices.card - 1 :=
    Finset.card_erase_of_mem hv₀
  have herase_ge : 4 ≤ (P.vertices.erase v₀).card := by omega
  have hpair_sum : ∀ w ∈ P.vertices.erase v₀, 2 * Real.pi ≤ P.curvature v₀ + P.curvature w := by
    intro w hw
    exact hno v₀ hv₀ w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm
  have hsum_erase : (P.vertices.erase v₀).card * (2 * Real.pi) ≤
      ∑ w ∈ P.vertices.erase v₀, (P.curvature v₀ + P.curvature w) := by
    simpa using Finset.sum_le_sum fun w hw ↦ hpair_sum w hw
  have hle_twice : ∀ w ∈ P.vertices.erase v₀,
      P.curvature v₀ + P.curvature w ≤ 2 * P.curvature w := by
    intro w hw
    linarith [hmin w (Finset.mem_of_mem_erase hw)]
  have hsum_le : (∑ w ∈ P.vertices.erase v₀, (P.curvature v₀ + P.curvature w)) ≤
      P.curvature v₀ + 2 * ∑ w ∈ P.vertices.erase v₀, P.curvature w := by
    have h1 : (∑ w ∈ P.vertices.erase v₀, (P.curvature v₀ + P.curvature w)) ≤
        ∑ w ∈ P.vertices.erase v₀, (2 * P.curvature w) :=
      Finset.sum_le_sum hle_twice
    rw [← Finset.mul_sum] at h1
    linarith [P.curvature_nonneg v₀]
  have hdecomp : P.curvature v₀ + (∑ w ∈ P.vertices.erase v₀, P.curvature w) = 4 * Real.pi := by
    rw [Finset.add_sum_erase _ _ hv₀, P.sum_curvature_vertices]
  have hv₀_pos : 0 < P.curvature v₀ := P.curvature_pos_iff_mem_vertices.mpr hv₀
  have hcard_r : (4 : ℝ) ≤ (P.vertices.erase v₀).card := by exact_mod_cast herase_ge
  nlinarith [Real.pi_pos]

/-- **Four-vertex equicurvature rigidity**: if `P.vertices.card = 4` and every pair of distinct
vertices has curvature sum at least $2\pi$, then every vertex of `P` has curvature exactly $\pi$. -/
theorem curvature_eq_pi_of_card_four (h4 : P.vertices.card = 4)
    (hno : ∀ v₁ ∈ P.vertices, ∀ v₂ ∈ P.vertices, v₁ ≠ v₂ →
      2 * Real.pi ≤ P.curvature v₁ + P.curvature v₂) :
    ∀ v ∈ P.vertices, P.curvature v = Real.pi := by
  classical
  intro v hv
  have herase1 : (P.vertices.erase v).card = 3 := by
    rw [Finset.card_erase_of_mem hv, h4]
  obtain ⟨u, hu_mem⟩ : (P.vertices.erase v).Nonempty := Finset.card_pos.mp (by omega)
  have huV : u ∈ P.vertices := Finset.mem_of_mem_erase hu_mem
  have huv : u ≠ v := Finset.ne_of_mem_erase hu_mem
  let R := (P.vertices.erase v).erase u
  have hR_card : R.card = 2 := by
    dsimp [R]
    rw [Finset.card_erase_of_mem hu_mem, herase1]
  rw [Finset.card_eq_two] at hR_card
  rcases hR_card with ⟨w₁, w₂, hw₁₂, hR_eq⟩
  have hw₁R : w₁ ∈ R := by rw [hR_eq]; simp
  have hw₂R : w₂ ∈ R := by rw [hR_eq]; simp
  have hw₁_ev : w₁ ∈ P.vertices.erase v := Finset.mem_of_mem_erase hw₁R
  have hw₂_ev : w₂ ∈ P.vertices.erase v := Finset.mem_of_mem_erase hw₂R
  have hw₁V : w₁ ∈ P.vertices := Finset.mem_of_mem_erase hw₁_ev
  have hw₂V : w₂ ∈ P.vertices := Finset.mem_of_mem_erase hw₂_ev
  have hw₁v : w₁ ≠ v := Finset.ne_of_mem_erase hw₁_ev
  have hw₂v : w₂ ≠ v := Finset.ne_of_mem_erase hw₂_ev
  have hw₁u : w₁ ≠ u := Finset.ne_of_mem_erase hw₁R
  have hw₂u : w₂ ≠ u := Finset.ne_of_mem_erase hw₂R
  have hsum4 : P.curvature v + P.curvature u + P.curvature w₁ + P.curvature w₂ = 4 * Real.pi := by
    have h1 := P.sum_curvature_vertices
    rw [← Finset.add_sum_erase _ _ hv, ← Finset.add_sum_erase _ _ hu_mem] at h1
    change P.curvature v + (P.curvature u + ∑ x ∈ R, P.curvature x) = 4 * Real.pi at h1
    rw [hR_eq, Finset.sum_pair hw₁₂] at h1
    linarith
  have hi1 := hno v hv u huV huv.symm
  have hi2 := hno w₁ hw₁V w₂ hw₂V hw₁₂
  have hi3 := hno v hv w₁ hw₁V hw₁v.symm
  have hi4 := hno u huV w₂ hw₂V hw₂u.symm
  have hi5 := hno v hv w₂ hw₂V hw₂v.symm
  have hi6 := hno u huV w₁ hw₁V hw₁u.symm
  linarith

end Curvature

end ConvexPolyhedralSphere

/-! ### 1b. Intrinsic Cone Sectors, Angle Uniqueness, and Isometry Invariance -/

section ConeSectors

/-- Closed cone sector in `Metric.MetricCone (AddCircle θ)` spanned by the angular interval
`[a, b] ⊆ ℝ` (together with `.vertex`). -/
def coneSector (θ a b : ℝ) : Set (Metric.MetricCone (AddCircle θ)) :=
  {.vertex} ∪ {z | ∃ u ∈ Icc a b, ∃ (ρ : ℝ) (hρ : 0 < ρ), z = .ray (u : AddCircle θ) ρ hρ}

theorem coneSector_def (θ a b : ℝ) :
    coneSector θ a b =
      {.vertex} ∪
        {z | ∃ u ∈ Icc a b, ∃ (ρ : ℝ) (hρ : 0 < ρ), z = .ray (u : AddCircle θ) ρ hρ} := by
  rfl

@[simp]
theorem vertex_mem_coneSector (θ a b : ℝ) :
    (.vertex : Metric.MetricCone (AddCircle θ)) ∈ coneSector θ a b :=
  Or.inl rfl

theorem ray_mem_coneSector_iff {θ a b : ℝ} {v : AddCircle θ} {ρ : ℝ} (hρ : 0 < ρ) :
    Metric.MetricCone.ray v ρ hρ ∈ coneSector θ a b ↔
      v ∈ (fun u : ℝ ↦ (u : AddCircle θ)) '' Icc a b := by
  simp only [coneSector_def, Set.mem_union, Set.mem_singleton_iff,
    Metric.MetricCone.ray_ne_vertex, false_or, Set.mem_ofPred_eq, Metric.MetricCone.ray_inj,
    Set.mem_image]
  constructor
  · rintro ⟨u, hu, ρ', _, rfl, _⟩
    exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, ρ, hρ, rfl, rfl⟩

private lemma norm_coe_addCircle_le_abs {θ : ℝ} [hθ : Fact (0 < θ)] (u : ℝ) :
    ‖(u : AddCircle θ)‖ ≤ |u| := by
  have hθ_pos : 0 < θ := hθ.out
  by_cases hle : |u| ≤ |θ| / 2
  · rw [(AddCircle.norm_coe_eq_abs_iff θ hθ_pos.ne').mpr hle]
  · exact (AddCircle.norm_le_half_period θ hθ_pos.ne').trans (le_of_not_ge hle)

private lemma coneAngle_addCircle_eq_dist {θ : ℝ} [hθ : Fact (0 < θ)] (hθ_le : θ ≤ 2 * Real.pi)
    (v w : AddCircle θ) :
    Metric.coneAngle v w = dist v w := by
  have hθ_pos : 0 < θ := hθ.out
  rw [Metric.coneAngle_def, min_eq_left_iff, dist_eq_norm]
  calc ‖v - w‖ ≤ |θ| / 2 := AddCircle.norm_le_half_period θ hθ_pos.ne'
    _ = θ / 2 := by rw [abs_of_pos hθ_pos]
    _ ≤ Real.pi := by linarith

private lemma coe_add_period_addCircle {θ : ℝ} (u : ℝ) :
    ((u + θ : ℝ) : AddCircle θ) = (u : AddCircle θ) := by
  rw [QuotientAddGroup.eq]
  exact ⟨-1, by dsimp; rw [zsmul_eq_mul]; ring⟩

private lemma arc_inter_compl_eq_pair {θ α β u₀ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hsum : α + β = θ) :
    ((fun u : ℝ ↦ (u : AddCircle θ)) '' Icc u₀ (u₀ + α)) ∩
      ((fun u : ℝ ↦ (u : AddCircle θ)) '' Icc (u₀ + α) (u₀ + θ)) =
      {(u₀ : AddCircle θ), ((u₀ + α : ℝ) : AddCircle θ)} := by
  have hθ : 0 < θ := by linarith
  ext z
  simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, ⟨t, ht, hts⟩⟩
    obtain ⟨k, hk⟩ := QuotientAddGroup.eq.mp hts
    dsimp at hk
    rw [zsmul_eq_mul] at hk
    have hdiff_nonneg : 0 ≤ t - s := by linarith [hs.2, ht.1]
    have hdiff_le : t - s ≤ θ := by linarith [hs.1, ht.2]
    have hk_eq : (-(k : ℝ)) * θ = t - s := by linarith
    have hk_gt : (-2 : ℝ) < k := by nlinarith
    have hk_lt : (k : ℝ) < 1 := by nlinarith
    have hk_int1 : -2 < k := by exact_mod_cast hk_gt
    have hk_int2 : k < 1 := by exact_mod_cast hk_lt
    have hk01 : k = 0 ∨ k = -1 := by omega
    rcases hk01 with rfl | rfl
    · right
      have hst : s = u₀ + α := by simp at hk_eq; linarith [hs.2, ht.1]
      rw [hst]
    · left
      have hs0 : s = u₀ := by simp at hk_eq; linarith [hs.1, ht.2]
      rw [hs0]
  · rintro (rfl | rfl)
    · exact ⟨⟨u₀, ⟨le_rfl, by linarith⟩, rfl⟩,
        ⟨u₀ + θ, ⟨by linarith, le_rfl⟩, coe_add_period_addCircle u₀⟩⟩
    · exact ⟨⟨u₀ + α, ⟨by linarith, le_rfl⟩, rfl⟩,
        ⟨u₀ + α, ⟨le_rfl, by linarith⟩, rfl⟩⟩

private lemma dist_arc_endpoints {θ α β u₀ : ℝ} [hθ : Fact (0 < θ)] (hα : 0 < α) (hβ : 0 < β)
    (hsum : α + β = θ) :
    dist (u₀ : AddCircle θ) ((u₀ + α : ℝ) : AddCircle θ) = min α β := by
  have hθ_pos : 0 < θ := hθ.out
  have hsub : (u₀ : AddCircle θ) - ((u₀ + α : ℝ) : AddCircle θ) = -((α : ℝ) : AddCircle θ) := by
    rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_neg]
    congr 1
    ring
  rw [dist_eq_norm, hsub, norm_neg]
  by_cases hle : α ≤ β
  · rw [min_eq_left hle]
    have hnorm : ‖(α : AddCircle θ)‖ = |α| :=
      (AddCircle.norm_coe_eq_abs_iff θ hθ_pos.ne').mpr
        (by rw [abs_of_pos hα, abs_of_pos hθ_pos]; linarith)
    rw [hnorm, abs_of_pos hα]
  · have hlt : β < α := lt_of_not_ge hle
    rw [min_eq_right hlt.le]
    have hcoe : ((α : ℝ) : AddCircle θ) = -((β : ℝ) : AddCircle θ) := by
      rw [← QuotientAddGroup.mk_neg, QuotientAddGroup.eq]
      exact ⟨-1, by dsimp; rw [neg_one_smul]; linarith⟩
    rw [hcoe, norm_neg]
    have hnorm : ‖(β : AddCircle θ)‖ = |β| :=
      (AddCircle.norm_coe_eq_abs_iff θ hθ_pos.ne').mpr
        (by rw [abs_of_pos hβ, abs_of_pos hθ_pos]; linarith)
    rw [hnorm, abs_of_pos hβ]

private lemma isometryEquiv_arc_eq_imp_angle_eq {θ α₁ β₁ α₂ β₂ u₁ u₂ : ℝ} [hθ : Fact (0 < θ)]
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hsum₁ : α₁ + β₁ = θ)
    (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hsum₂ : α₂ + β₂ = θ)
    (e : AddCircle θ ≃ᵢ AddCircle θ)
    (hA : e '' ((fun u : ℝ ↦ (u : AddCircle θ)) '' Icc u₁ (u₁ + α₁)) =
      (fun u : ℝ ↦ (u : AddCircle θ)) '' Icc u₂ (u₂ + α₂))
    (hB : e '' ((fun u : ℝ ↦ (u : AddCircle θ)) '' Icc (u₁ + α₁) (u₁ + θ)) =
      (fun u : ℝ ↦ (u : AddCircle θ)) '' Icc (u₂ + α₂) (u₂ + θ)) :
    α₁ = α₂ ∧ β₁ = β₂ := by
  have hθ_pos : 0 < θ := hθ.out
  have hinter : e '' {(u₁ : AddCircle θ), ((u₁ + α₁ : ℝ) : AddCircle θ)} =
      {(u₂ : AddCircle θ), ((u₂ + α₂ : ℝ) : AddCircle θ)} := by
    rw [← arc_inter_compl_eq_pair hα₁ hβ₁ hsum₁, ← arc_inter_compl_eq_pair hα₂ hβ₂ hsum₂,
      Set.image_inter e.injective, hA, hB]
  set p₁ : AddCircle θ := (u₁ : AddCircle θ)
  set q₁ : AddCircle θ := ((u₁ + α₁ : ℝ) : AddCircle θ)
  set p₂ : AddCircle θ := (u₂ : AddCircle θ)
  set q₂ : AddCircle θ := ((u₂ + α₂ : ℝ) : AddCircle θ)
  have hd₁ : dist p₁ q₁ = min α₁ β₁ := dist_arc_endpoints hα₁ hβ₁ hsum₁
  have hd₂ : dist p₂ q₂ = min α₂ β₂ := dist_arc_endpoints hα₂ hβ₂ hsum₂
  have hp₁_ne : e p₁ ≠ e q₁ := fun h ↦ by
    have hpq : p₁ = q₁ := e.injective h
    have hmin_pos : 0 < min α₁ β₁ := lt_min hα₁ hβ₁
    rw [hpq, dist_self] at hd₁
    linarith
  have hep₁ : e p₁ ∈ ({p₂, q₂} : Set (AddCircle θ)) := by
    rw [← hinter]; exact ⟨p₁, by simp, rfl⟩
  have heq₁ : e q₁ ∈ ({p₂, q₂} : Set (AddCircle θ)) := by
    rw [← hinter]; exact ⟨q₁, by simp, rfl⟩
  have hdist_eq : dist p₁ q₁ = dist p₂ q₂ := by
    rw [← e.isometry.dist_eq p₁ q₁]
    rcases hep₁ with h1 | h1 <;> rcases heq₁ with h2 | h2
    · exact absurd (h1.trans h2.symm) hp₁_ne
    · rw [h1, h2]
    · rw [h1, h2, dist_comm]
    · exact absurd (h1.trans h2.symm) hp₁_ne
  have hmin_eq : min α₁ β₁ = min α₂ β₂ := hd₁.symm.trans (hdist_eq.trans hd₂)
  have hno_cross : ∀ {a₁ b₁ a₂ b₂ v₁ v₂ : ℝ} (f : AddCircle θ ≃ᵢ AddCircle θ),
      0 < a₁ → a₁ + b₁ = θ → a₂ + b₂ = θ →
      f '' ((fun u : ℝ ↦ (u : AddCircle θ)) '' Icc v₁ (v₁ + a₁)) =
        (fun u : ℝ ↦ (u : AddCircle θ)) '' Icc v₂ (v₂ + a₂) →
      a₁ < θ / 2 → θ / 2 ≤ a₂ → False := by
    intro a₁ b₁ a₂ b₂ v₁ v₂ f ha₁ _ _ hf ha₁_lt ha₂_ge
    let x₂ : AddCircle θ := (v₂ : AddCircle θ)
    let y₂ : AddCircle θ := ((v₂ + θ / 2 : ℝ) : AddCircle θ)
    have hx₂ : x₂ ∈ f '' ((fun u : ℝ ↦ (u : AddCircle θ)) '' Icc v₁ (v₁ + a₁)) := by
      rw [hf]; exact ⟨v₂, ⟨le_rfl, by linarith⟩, rfl⟩
    have hy₂ : y₂ ∈ f '' ((fun u : ℝ ↦ (u : AddCircle θ)) '' Icc v₁ (v₁ + a₁)) := by
      rw [hf]; exact ⟨v₂ + θ / 2, ⟨by linarith, by linarith⟩, rfl⟩
    rcases hx₂ with ⟨_, ⟨s, hs, rfl⟩, hfs⟩
    rcases hy₂ with ⟨_, ⟨t, ht, rfl⟩, hft⟩
    have hd_xy : dist x₂ y₂ = θ / 2 := by
      have hsub : y₂ - x₂ = ((θ / 2 : ℝ) : AddCircle θ) := by
        dsimp [x₂, y₂]
        exact add_sub_cancel_left _ _
      rw [dist_comm, dist_eq_norm, hsub, AddCircle.norm_half_period_eq, abs_of_pos hθ_pos]
    have hd_st : dist (s : AddCircle θ) (t : AddCircle θ) ≤ a₁ := by
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
      refine (norm_coe_addCircle_le_abs (s - t)).trans ?_
      exact abs_sub_le_iff.mpr ⟨by linarith [hs.2, ht.1], by linarith [ht.2, hs.1]⟩
    have hiso : dist (s : AddCircle θ) (t : AddCircle θ) = dist x₂ y₂ := by
      rw [← f.isometry.dist_eq, hfs, hft]
    linarith
  have hα_eq : α₁ = α₂ := by
    by_cases h1 : α₁ ≤ β₁ <;> by_cases h2 : α₂ ≤ β₂
    · rwa [min_eq_left h1, min_eq_left h2] at hmin_eq
    · exfalso
      have hα₁_lt : α₁ < θ / 2 := by
        rcases eq_or_lt_of_le h1 with heq | hlt
        · have : min α₁ β₁ = θ / 2 := by rw [min_eq_left h1]; linarith
          have : min α₂ β₂ = β₂ := min_eq_right (le_of_not_ge h2)
          linarith
        · linarith
      exact hno_cross e hα₁ hsum₁ hsum₂ hA hα₁_lt (by linarith)
    · exfalso
      have hα₂_lt : α₂ < θ / 2 := by
        rcases eq_or_lt_of_le h2 with heq | hlt
        · have : min α₂ β₂ = θ / 2 := by rw [min_eq_left h2]; linarith
          have : min α₁ β₁ = β₁ := min_eq_right (le_of_not_ge h1)
          linarith
        · linarith
      have hAsym : e.symm '' ((fun u : ℝ ↦ (u : AddCircle θ)) '' Icc u₂ (u₂ + α₂)) =
          (fun u : ℝ ↦ (u : AddCircle θ)) '' Icc u₁ (u₁ + α₁) := by
        rw [← hA]; ext x; simp
      exact hno_cross e.symm hα₂ hsum₂ hsum₁ hAsym hα₂_lt (by linarith)
    · rw [min_eq_right (le_of_not_ge h1), min_eq_right (le_of_not_ge h2)] at hmin_eq
      linarith
  exact ⟨hα_eq, by linarith⟩

private lemma ray_min_mem_closedBall_left {Y : Type*} [PseudoMetricSpace Y] {r₁ r₂ : ℝ} (y : Y)
    (hρ : 0 < min r₁ r₂) :
    Metric.MetricCone.ray y (min r₁ r₂) hρ ∈
      Metric.closedBall (.vertex : Metric.MetricCone Y) r₁ := by
  rw [Metric.mem_closedBall, Metric.MetricCone.dist_ray_vertex]
  exact min_le_left r₁ r₂

private lemma ray_min_mem_closedBall_right {Y : Type*} [PseudoMetricSpace Y] {r₁ r₂ : ℝ} (y : Y)
    (hρ : 0 < min r₁ r₂) :
    Metric.MetricCone.ray y (min r₁ r₂) hρ ∈
      Metric.closedBall (.vertex : Metric.MetricCone Y) r₂ := by
  rw [Metric.mem_closedBall, Metric.MetricCone.dist_ray_vertex]
  exact min_le_right r₁ r₂

private noncomputable def coneBallRayIsometryEquiv {X₁ : Type u} {X₂ : Type*}
    [MetricSpace X₁] [MetricSpace X₂] {θ₁ θ₂ r₁ r₂ : ℝ}
    [hθ₁ : Fact (0 < θ₁)] [hθ₂ : Fact (0 < θ₂)]
    (hθ₁_le : θ₁ ≤ 2 * Real.pi) (hθ₂_le : θ₂ ≤ 2 * Real.pi)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {p₁ : X₁} {p₂ : X₂}
    (φ₁ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ₁)) r₁ → X₁)
    (φ₂ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ₂)) r₂ → X₂)
    (hφ₁ : Isometry φ₁) (hφ₂ : Isometry φ₂)
    (hv₁ : φ₁ ⟨.vertex, Metric.mem_closedBall_self hr₁.le⟩ = p₁)
    (hv₂ : φ₂ ⟨.vertex, Metric.mem_closedBall_self hr₂.le⟩ = p₂)
    (hrng₁ : Set.range φ₁ = Metric.closedBall p₁ r₁)
    (hrng₂ : Set.range φ₂ = Metric.closedBall p₂ r₂)
    (f : X₁ ≃ᵢ X₂) (hfp : f p₁ = p₂) :
    {e : AddCircle θ₁ ≃ᵢ AddCircle θ₂ //
      ∀ v : AddCircle θ₁,
        φ₂ ⟨.ray (e v) (min r₁ r₂) (lt_min hr₁ hr₂),
            ray_min_mem_closedBall_right (e v) (lt_min hr₁ hr₂)⟩ =
          f (φ₁ ⟨.ray v (min r₁ r₂) (lt_min hr₁ hr₂),
            ray_min_mem_closedBall_left v (lt_min hr₁ hr₂)⟩)} := by
  have hρ : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  have hρ₁ : min r₁ r₂ ≤ r₁ := min_le_left r₁ r₂
  have hρ₂ : min r₁ r₂ ≤ r₂ := min_le_right r₁ r₂
  have hf_mem : ∀ v : AddCircle θ₁,
      ∃ w : AddCircle θ₂,
        φ₂ ⟨.ray w (min r₁ r₂) hρ, ray_min_mem_closedBall_right w hρ⟩ =
          f (φ₁ ⟨.ray v (min r₁ r₂) hρ, ray_min_mem_closedBall_left v hρ⟩) := by
    intro v
    let x₁ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ₁)) r₁ :=
      ⟨.ray v (min r₁ r₂) hρ, ray_min_mem_closedBall_left v hρ⟩
    have hd_p₂ : dist (f (φ₁ x₁)) p₂ = min r₁ r₂ := by
      rw [← hfp, f.isometry.dist_eq, ← hv₁, hφ₁.dist_eq]
      exact Metric.MetricCone.dist_ray_vertex v (min r₁ r₂) hρ
    have hmem₂ : f (φ₁ x₁) ∈ Set.range φ₂ := by
      rw [hrng₂, Metric.mem_closedBall, hd_p₂]
      exact hρ₂
    rcases hmem₂ with ⟨z₂, hz₂⟩
    have hd_z₂ : dist z₂.1 .vertex = min r₁ r₂ := by
      have h1 : dist (φ₂ z₂) (φ₂ ⟨.vertex, Metric.mem_closedBall_self hr₂.le⟩) = min r₁ r₂ := by
        rw [hz₂, hv₂, hd_p₂]
      rwa [hφ₂.dist_eq] at h1
    rcases z₂ with ⟨z, hz_ball⟩
    cases z with
    | vertex =>
      simp only [Metric.MetricCone.dist_vertex_self] at hd_z₂
      linarith
    | ray w r' hr' =>
      simp only [Metric.MetricCone.dist_ray_vertex] at hd_z₂
      subst hd_z₂
      exact ⟨w, hz₂⟩
  have hg_mem : ∀ w : AddCircle θ₂,
      ∃ v : AddCircle θ₁,
        φ₁ ⟨.ray v (min r₁ r₂) hρ, ray_min_mem_closedBall_left v hρ⟩ =
          f.symm (φ₂ ⟨.ray w (min r₁ r₂) hρ, ray_min_mem_closedBall_right w hρ⟩) := by
    intro w
    let x₂ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ₂)) r₂ :=
      ⟨.ray w (min r₁ r₂) hρ, ray_min_mem_closedBall_right w hρ⟩
    have hd_p₁ : dist (f.symm (φ₂ x₂)) p₁ = min r₁ r₂ := by
      have hsymm : f.symm p₂ = p₁ := f.symm_apply_eq.mpr hfp.symm
      rw [← hsymm, f.symm.isometry.dist_eq, ← hv₂, hφ₂.dist_eq]
      exact Metric.MetricCone.dist_ray_vertex w (min r₁ r₂) hρ
    have hmem₁ : f.symm (φ₂ x₂) ∈ Set.range φ₁ := by
      rw [hrng₁, Metric.mem_closedBall, hd_p₁]
      exact hρ₁
    rcases hmem₁ with ⟨z₁, hz₁⟩
    have hd_z₁ : dist z₁.1 .vertex = min r₁ r₂ := by
      have h1 : dist (φ₁ z₁) (φ₁ ⟨.vertex, Metric.mem_closedBall_self hr₁.le⟩) = min r₁ r₂ := by
        rw [hz₁, hv₁, hd_p₁]
      rwa [hφ₁.dist_eq] at h1
    rcases z₁ with ⟨z, hz_ball⟩
    cases z with
    | vertex =>
      simp only [Metric.MetricCone.dist_vertex_self] at hd_z₁
      linarith
    | ray v r' hr' =>
      simp only [Metric.MetricCone.dist_ray_vertex] at hd_z₁
      subst hd_z₁
      exact ⟨v, hz₁⟩
  let toFun : AddCircle θ₁ → AddCircle θ₂ := fun v ↦ Classical.choose (hf_mem v)
  have htoFun : ∀ v : AddCircle θ₁,
      φ₂ ⟨.ray (toFun v) (min r₁ r₂) hρ, ray_min_mem_closedBall_right (toFun v) hρ⟩ =
        f (φ₁ ⟨.ray v (min r₁ r₂) hρ, ray_min_mem_closedBall_left v hρ⟩) :=
    fun v ↦ Classical.choose_spec (hf_mem v)
  let invFun : AddCircle θ₂ → AddCircle θ₁ := fun w ↦ Classical.choose (hg_mem w)
  have hinvFun : ∀ w : AddCircle θ₂,
      φ₁ ⟨.ray (invFun w) (min r₁ r₂) hρ, ray_min_mem_closedBall_left (invFun w) hρ⟩ =
        f.symm (φ₂ ⟨.ray w (min r₁ r₂) hρ, ray_min_mem_closedBall_right w hρ⟩) :=
    fun w ↦ Classical.choose_spec (hg_mem w)
  have hleft : Function.LeftInverse invFun toFun := by
    intro v
    have h1 := hinvFun (toFun v)
    rw [htoFun v, f.symm_apply_apply] at h1
    have hinj := hφ₁.injective h1
    have hray := congrArg Subtype.val hinj
    exact (Metric.MetricCone.ray_inj.mp hray).1
  have hright : Function.RightInverse invFun toFun := by
    intro w
    have h1 := congrArg f (hinvFun w)
    rw [f.apply_symm_apply, ← htoFun (invFun w)] at h1
    have hinj := hφ₂.injective h1.symm
    have hray := congrArg Subtype.val hinj
    exact ((Metric.MetricCone.ray_inj.mp hray).1).symm
  have hiso : Isometry toFun := by
    refine Isometry.of_dist_eq fun v₁ v₂ ↦ ?_
    set ρ : ℝ := min r₁ r₂
    have hd_cone :
        dist (Metric.MetricCone.ray (toFun v₁) ρ hρ) (.ray (toFun v₂) ρ hρ) =
          dist (Metric.MetricCone.ray v₁ ρ hρ) (.ray v₂ ρ hρ) := by
      change dist
          (⟨.ray (toFun v₁) ρ hρ, ray_min_mem_closedBall_right (toFun v₁) hρ⟩ :
            Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ₂)) r₂)
          ⟨.ray (toFun v₂) ρ hρ, ray_min_mem_closedBall_right (toFun v₂) hρ⟩ =
        dist
          (⟨.ray v₁ ρ hρ, ray_min_mem_closedBall_left v₁ hρ⟩ :
            Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ₁)) r₁)
          ⟨.ray v₂ ρ hρ, ray_min_mem_closedBall_left v₂ hρ⟩
      rw [← hφ₂.dist_eq, htoFun v₁, htoFun v₂, f.isometry.dist_eq, hφ₁.dist_eq]
    rw [Metric.MetricCone.dist_ray_ray, Metric.MetricCone.dist_ray_ray] at hd_cone
    have hsq := congrArg (· ^ 2) hd_cone
    have hc₁ : 0 ≤ ρ ^ 2 + ρ ^ 2 - 2 * ρ * ρ * Real.cos (Metric.coneAngle (toFun v₁) (toFun v₂)) :=
      by nlinarith [Real.cos_le_one (Metric.coneAngle (toFun v₁) (toFun v₂)), sq_nonneg ρ]
    have hc₂ : 0 ≤ ρ ^ 2 + ρ ^ 2 - 2 * ρ * ρ * Real.cos (Metric.coneAngle v₁ v₂) :=
      by nlinarith [Real.cos_le_one (Metric.coneAngle v₁ v₂), sq_nonneg ρ]
    rw [Real.sq_sqrt hc₁, Real.sq_sqrt hc₂] at hsq
    have hρ2 : 2 * ρ * ρ ≠ 0 := by positivity
    have hcos_eq : Real.cos (Metric.coneAngle (toFun v₁) (toFun v₂)) =
        Real.cos (Metric.coneAngle v₁ v₂) := by
      apply mul_left_cancel₀ hρ2
      linarith
    have hang_eq : Metric.coneAngle (toFun v₁) (toFun v₂) = Metric.coneAngle v₁ v₂ :=
      Real.injOn_cos (Metric.coneAngle_mem_Icc _ _) (Metric.coneAngle_mem_Icc _ _) hcos_eq
    rwa [coneAngle_addCircle_eq_dist hθ₂_le, coneAngle_addCircle_eq_dist hθ₁_le] at hang_eq
  exact ⟨{ toFun := toFun, invFun := invFun, left_inv := hleft, right_inv := hright,
           isometry_toFun := hiso }, htoFun⟩

namespace ConvexPolyhedralSphere

/-- **Intrinsic metric invariance of `coneAngle`**: any global isometry `f : P₁ ≃ᵢ P₂` between
intrinsic convex polyhedral spheres preserves cone angles at every point. -/
theorem isometryEquiv_coneAngle_eq {P₁ : ConvexPolyhedralSphere.{u}}
    {P₂ : ConvexPolyhedralSphere} (f : P₁ ≃ᵢ P₂) (p : P₁) :
    P₂.coneAngle (f p) = P₁.coneAngle p := by
  have : Fact (0 < P₁.coneAngle p) := ⟨P₁.coneAngle_pos p⟩
  have : Fact (0 < P₂.coneAngle (f p)) := ⟨P₂.coneAngle_pos (f p)⟩
  obtain ⟨r₁, hr₁, φ₁, hφ₁, hv₁, hrng₁⟩ := P₁.hasConeNeighborhood p
  obtain ⟨r₂, hr₂, φ₂, hφ₂, hv₂, hrng₂⟩ := P₂.hasConeNeighborhood (f p)
  obtain ⟨e, _⟩ := coneBallRayIsometryEquiv (P₁.coneAngle_le_two_pi p)
    (P₂.coneAngle_le_two_pi (f p)) hr₁ hr₂ φ₁ φ₂ hφ₁ hφ₂ hv₁ hv₂ hrng₁ hrng₂ f rfl
  have hle12 : P₁.coneAngle p / 2 ≤ P₂.coneAngle (f p) / 2 := by
    let w₁ : AddCircle (P₁.coneAngle p) := ((P₁.coneAngle p / 2 : ℝ) : AddCircle _)
    have hd1 : dist (0 : AddCircle (P₁.coneAngle p)) w₁ = P₁.coneAngle p / 2 := by
      rw [dist_zero_left, AddCircle.norm_half_period_eq, abs_of_pos (P₁.coneAngle_pos p)]
    have hd2 : dist (e 0) (e w₁) ≤ P₂.coneAngle (f p) / 2 := by
      rw [dist_eq_norm]
      calc ‖e 0 - e w₁‖ ≤ |P₂.coneAngle (f p)| / 2 :=
            AddCircle.norm_le_half_period _ (P₂.coneAngle_pos (f p)).ne'
        _ = P₂.coneAngle (f p) / 2 := by rw [abs_of_pos (P₂.coneAngle_pos (f p))]
    rwa [e.isometry.dist_eq, hd1] at hd2
  have hle21 : P₂.coneAngle (f p) / 2 ≤ P₁.coneAngle p / 2 := by
    let w₂ : AddCircle (P₂.coneAngle (f p)) := ((P₂.coneAngle (f p) / 2 : ℝ) : AddCircle _)
    have hd2 : dist (0 : AddCircle (P₂.coneAngle (f p))) w₂ = P₂.coneAngle (f p) / 2 := by
      rw [dist_zero_left, AddCircle.norm_half_period_eq, abs_of_pos (P₂.coneAngle_pos (f p))]
    have hd1 : dist (e.symm 0) (e.symm w₂) ≤ P₁.coneAngle p / 2 := by
      rw [dist_eq_norm]
      calc ‖e.symm 0 - e.symm w₂‖ ≤ |P₁.coneAngle p| / 2 :=
            AddCircle.norm_le_half_period _ (P₁.coneAngle_pos p).ne'
        _ = P₁.coneAngle p / 2 := by rw [abs_of_pos (P₁.coneAngle_pos p)]
    rwa [e.symm.isometry.dist_eq, hd2] at hd1
  linarith

/-- Intrinsic cone-sector angle coupling at `q : P` for a half-surface partition `(Hpos, Hneg)`:
`0 < α`, `0 < β`, `α + β = P.coneAngle q`, and there exists an apex-fixing isometric cone chart
`φ : closedBall .vertex r → P` around `q` (`0 < r`) and base direction `u₀ : ℝ` pulling `Hpos` and
`Hneg` back to the complementary closed cone sectors `[u₀, u₀ + α]` and
`[u₀ + α, u₀ + P.coneAngle q]`. -/
def HasConeSectorAngles (P : ConvexPolyhedralSphere.{u}) (Hpos Hneg : Set P) (q : P)
    (α β : ℝ) : Prop :=
  have : Fact (0 < P.coneAngle q) := ⟨P.coneAngle_pos q⟩
  0 < α ∧ 0 < β ∧ α + β = P.coneAngle q ∧
    ∃ (r : ℝ) (hr : 0 < r)
      (φ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle (P.coneAngle q))) r → P)
      (u₀ : ℝ),
      Isometry φ ∧
      φ ⟨.vertex, Metric.mem_closedBall_self hr.le⟩ = q ∧
      Set.range φ = Metric.closedBall q r ∧
      φ ⁻¹' Hpos = {x | x.1 ∈ coneSector (P.coneAngle q) u₀ (u₀ + α)} ∧
      φ ⁻¹' Hneg = {x | x.1 ∈ coneSector (P.coneAngle q) (u₀ + α) (u₀ + P.coneAngle q)}

theorem hasConeSectorAngles_iff {P : ConvexPolyhedralSphere.{u}} {Hpos Hneg : Set P} {q : P}
    {α β : ℝ} :
    P.HasConeSectorAngles Hpos Hneg q α β ↔
      have : Fact (0 < P.coneAngle q) := ⟨P.coneAngle_pos q⟩
      0 < α ∧ 0 < β ∧ α + β = P.coneAngle q ∧
        ∃ (r : ℝ) (hr : 0 < r)
          (φ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle (P.coneAngle q))) r → P)
          (u₀ : ℝ),
          Isometry φ ∧
          φ ⟨.vertex, Metric.mem_closedBall_self hr.le⟩ = q ∧
          Set.range φ = Metric.closedBall q r ∧
          φ ⁻¹' Hpos = {x | x.1 ∈ coneSector (P.coneAngle q) u₀ (u₀ + α)} ∧
          φ ⁻¹' Hneg =
            {x | x.1 ∈ coneSector (P.coneAngle q) (u₀ + α) (u₀ + P.coneAngle q)} := by
  rfl

/-- **Symmetry of `HasConeSectorAngles`**: swapping `(Hpos, Hneg)` swaps the intrinsic sector
angles `(α, β)`. -/
theorem HasConeSectorAngles.symm {P : ConvexPolyhedralSphere.{u}} {Hpos Hneg : Set P} {q : P}
    {α β : ℝ} (h : P.HasConeSectorAngles Hpos Hneg q α β) :
    P.HasConeSectorAngles Hneg Hpos q β α := by
  have : Fact (0 < P.coneAngle q) := ⟨P.coneAngle_pos q⟩
  rcases h with ⟨hα, hβ, hsum, r, hr, φ, u₀, hφ, hv, hrng, hpre_pos, hpre_neg⟩
  refine ⟨hβ, hα, by linarith, r, hr, φ, u₀ + α, hφ, hv, hrng, ?_, ?_⟩
  · have heq : u₀ + α + β = u₀ + P.coneAngle q := by linarith
    rwa [heq]
  · rw [hpre_pos]
    ext x
    simp only [Set.mem_ofPred_eq, coneSector_def, Set.mem_union, Set.mem_singleton_iff]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨u, hu, ρ, hρ, hx⟩
      refine ⟨u + P.coneAngle q, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ρ, hρ, ?_⟩
      rwa [coe_add_period_addCircle]
    · rintro ⟨u, hu, ρ, hρ, hx⟩
      refine ⟨u - P.coneAngle q, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ρ, hρ, ?_⟩
      have hsub : ((u - P.coneAngle q : ℝ) : AddCircle (P.coneAngle q)) =
          (u : AddCircle (P.coneAngle q)) := by
        have hper := coe_add_period_addCircle (θ := P.coneAngle q) (u - P.coneAngle q)
        rw [sub_add_cancel] at hper
        exact hper.symm
      rwa [hsub]

/-- **Uniqueness of intrinsic cone-sector angles**: the sector angles `(α, β)` of a partition
`(Hpos, Hneg)` at `q : P` are uniquely determined by the intrinsic metric of `P` and `(Hpos, Hneg)`
independently of the choice of local cone chart `(r, φ, u₀)`. -/
theorem HasConeSectorAngles.unique {P : ConvexPolyhedralSphere.{u}} {Hpos Hneg : Set P} {q : P}
    {α₁ β₁ α₂ β₂ : ℝ} (h₁ : P.HasConeSectorAngles Hpos Hneg q α₁ β₁)
    (h₂ : P.HasConeSectorAngles Hpos Hneg q α₂ β₂) :
    α₁ = α₂ ∧ β₁ = β₂ := by
  have : Fact (0 < P.coneAngle q) := ⟨P.coneAngle_pos q⟩
  rcases h₁ with ⟨hα₁, hβ₁, hsum₁, r₁, hr₁, φ₁, u₁, hφ₁, hv₁, hrng₁, hpos₁, hneg₁⟩
  rcases h₂ with ⟨hα₂, hβ₂, hsum₂, r₂, hr₂, φ₂, u₂, hφ₂, hv₂, hrng₂, hpos₂, hneg₂⟩
  obtain ⟨e, he⟩ := coneBallRayIsometryEquiv (P.coneAngle_le_two_pi q)
    (P.coneAngle_le_two_pi q) hr₁ hr₂ φ₁ φ₂ hφ₁ hφ₂ hv₁ hv₂ hrng₁ hrng₂ (IsometryEquiv.refl P) rfl
  have hρ : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  have hA : e '' ((fun u : ℝ ↦ (u : AddCircle (P.coneAngle q))) '' Icc u₁ (u₁ + α₁)) =
      (fun u : ℝ ↦ (u : AddCircle (P.coneAngle q))) '' Icc u₂ (u₂ + α₂) := by
    ext w
    constructor
    · rintro ⟨v, hv_arc, rfl⟩
      have hmem₁ : (⟨.ray v (min r₁ r₂) hρ, ray_min_mem_closedBall_left v hρ⟩ :
          Metric.closedBall (.vertex : Metric.MetricCone (AddCircle (P.coneAngle q))) r₁) ∈
          φ₁ ⁻¹' Hpos := by
        rw [hpos₁, Set.mem_ofPred_eq, ray_mem_coneSector_iff hρ]
        exact hv_arc
      have hmem₂ : (⟨.ray (e v) (min r₁ r₂) hρ, ray_min_mem_closedBall_right (e v) hρ⟩ :
          Metric.closedBall (.vertex : Metric.MetricCone (AddCircle (P.coneAngle q))) r₂) ∈
          φ₂ ⁻¹' Hpos := by
        simp only [Set.mem_preimage] at hmem₁ ⊢
        rw [he v]
        exact hmem₁
      rw [hpos₂, Set.mem_ofPred_eq, ray_mem_coneSector_iff hρ] at hmem₂
      exact hmem₂
    · intro hw_arc
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      have hmem₂ : (⟨.ray w (min r₁ r₂) hρ, ray_min_mem_closedBall_right w hρ⟩ :
          Metric.closedBall (.vertex : Metric.MetricCone (AddCircle (P.coneAngle q))) r₂) ∈
          φ₂ ⁻¹' Hpos := by
        rw [hpos₂, Set.mem_ofPred_eq, ray_mem_coneSector_iff hρ]
        exact hw_arc
      have hmem₁ : (⟨.ray (e.symm w) (min r₁ r₂) hρ, ray_min_mem_closedBall_left (e.symm w) hρ⟩ :
          Metric.closedBall (.vertex : Metric.MetricCone (AddCircle (P.coneAngle q))) r₁) ∈
          φ₁ ⁻¹' Hpos := by
        simp only [Set.mem_preimage] at hmem₂ ⊢
        change (IsometryEquiv.refl P)
          (φ₁ ⟨.ray (e.symm w) (min r₁ r₂) hρ, ray_min_mem_closedBall_left (e.symm w) hρ⟩) ∈ Hpos
        rw [← he (e.symm w), e.apply_symm_apply]
        exact hmem₂
      rw [hpos₁, Set.mem_ofPred_eq, ray_mem_coneSector_iff hρ] at hmem₁
      exact hmem₁
  have hB : e '' ((fun u : ℝ ↦ (u : AddCircle (P.coneAngle q))) ''
        Icc (u₁ + α₁) (u₁ + P.coneAngle q)) =
      (fun u : ℝ ↦ (u : AddCircle (P.coneAngle q))) '' Icc (u₂ + α₂) (u₂ + P.coneAngle q) := by
    ext w
    constructor
    · rintro ⟨v, hv_arc, rfl⟩
      have hmem₁ : (⟨.ray v (min r₁ r₂) hρ, ray_min_mem_closedBall_left v hρ⟩ :
          Metric.closedBall (.vertex : Metric.MetricCone (AddCircle (P.coneAngle q))) r₁) ∈
          φ₁ ⁻¹' Hneg := by
        rw [hneg₁, Set.mem_ofPred_eq, ray_mem_coneSector_iff hρ]
        exact hv_arc
      have hmem₂ : (⟨.ray (e v) (min r₁ r₂) hρ, ray_min_mem_closedBall_right (e v) hρ⟩ :
          Metric.closedBall (.vertex : Metric.MetricCone (AddCircle (P.coneAngle q))) r₂) ∈
          φ₂ ⁻¹' Hneg := by
        simp only [Set.mem_preimage] at hmem₁ ⊢
        rw [he v]
        exact hmem₁
      rw [hneg₂, Set.mem_ofPred_eq, ray_mem_coneSector_iff hρ] at hmem₂
      exact hmem₂
    · intro hw_arc
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      have hmem₂ : (⟨.ray w (min r₁ r₂) hρ, ray_min_mem_closedBall_right w hρ⟩ :
          Metric.closedBall (.vertex : Metric.MetricCone (AddCircle (P.coneAngle q))) r₂) ∈
          φ₂ ⁻¹' Hneg := by
        rw [hneg₂, Set.mem_ofPred_eq, ray_mem_coneSector_iff hρ]
        exact hw_arc
      have hmem₁ : (⟨.ray (e.symm w) (min r₁ r₂) hρ, ray_min_mem_closedBall_left (e.symm w) hρ⟩ :
          Metric.closedBall (.vertex : Metric.MetricCone (AddCircle (P.coneAngle q))) r₁) ∈
          φ₁ ⁻¹' Hneg := by
        simp only [Set.mem_preimage] at hmem₂ ⊢
        change (IsometryEquiv.refl P)
          (φ₁ ⟨.ray (e.symm w) (min r₁ r₂) hρ, ray_min_mem_closedBall_left (e.symm w) hρ⟩) ∈ Hneg
        rw [← he (e.symm w), e.apply_symm_apply]
        exact hmem₂
      rw [hneg₁, Set.mem_ofPred_eq, ray_mem_coneSector_iff hρ] at hmem₁
      exact hmem₁
  exact isometryEquiv_arc_eq_imp_angle_eq hα₁ hβ₁ hsum₁ hα₂ hβ₂ hsum₂ e hA hB

end ConvexPolyhedralSphere

end ConeSectors

/-! ### 2. Metric Double of a Planar Convex Body -/

section PlanarDouble

/-- Canonical inclusion of the boundary `frontier (K : Set (EuclideanSpace ℝ (Fin 2)))` into `K`
for a compact convex body `K`. -/
def frontierToBody (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (x : frontier (K : Set (EuclideanSpace ℝ (Fin 2)))) : (K : Set (EuclideanSpace ℝ (Fin 2))) :=
  ⟨x.1, K.isClosed.frontier_subset x.2⟩

@[simp]
theorem coe_frontierToBody (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (x : frontier (K : Set (EuclideanSpace ℝ (Fin 2)))) :
    (frontierToBody K x : EuclideanSpace ℝ (Fin 2)) = x.1 := by
  rfl

theorem isometry_frontierToBody (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    Isometry (frontierToBody K) :=
  fun _ _ ↦ rfl

/-- The **metric double** (doubly-covered convex planar domain) obtained by gluing two isometric
copies of a planar `ConvexBody` `K` along `frontier (K : Set _)`. -/
abbrev PlanarBodyDouble (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) : Type :=
  PaperLib.Metric.MetricGlue (isometry_frontierToBody K) (isometry_frontierToBody K)

namespace PlanarBodyDouble

/-- Sheet-exchange involutive isometry swapping the front and back faces of `PlanarBodyDouble K`. -/
noncomputable def swapSheets (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    [Nonempty (frontier (K : Set (EuclideanSpace ℝ (Fin 2))))] :
    PlanarBodyDouble K ≃ᵢ PlanarBodyDouble K :=
  PaperLib.Metric.MetricGlue.swapIsometryEquiv
    (isometry_frontierToBody K) (isometry_frontierToBody K)

@[simp]
theorem swapSheets_inl (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    [Nonempty (frontier (K : Set (EuclideanSpace ℝ (Fin 2))))]
    (x : (K : Set (EuclideanSpace ℝ (Fin 2)))) :
    swapSheets K
      (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K) (isometry_frontierToBody K) x) =
      PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K) (isometry_frontierToBody K) x :=
  PaperLib.Metric.MetricGlue.swapIsometryEquiv_inl _ _ x

@[simp]
theorem swapSheets_inr (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    [Nonempty (frontier (K : Set (EuclideanSpace ℝ (Fin 2))))]
    (x : (K : Set (EuclideanSpace ℝ (Fin 2)))) :
    swapSheets K
      (PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K) (isometry_frontierToBody K) x) =
      PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K) (isometry_frontierToBody K) x :=
  PaperLib.Metric.MetricGlue.swapIsometryEquiv_inr _ _ x

@[simp]
theorem swapSheets_symm (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    [Nonempty (frontier (K : Set (EuclideanSpace ℝ (Fin 2))))] :
    (swapSheets K).symm = swapSheets K :=
  PaperLib.Metric.MetricGlue.swapIsometryEquiv_symm _ _

end PlanarBodyDouble

/-- **Exact doubled Euclidean area of a planar metric double**: if an intrinsic convex polyhedral
sphere `P` is globally isometric to `PlanarBodyDouble K`, then `P.surfaceArea` equals twice the
$2$-dimensional Lebesgue area `(volume (K : Set _)).toReal` of `K`, matching Euclidean Hausdorff
normalization `μHE[2]`. -/
theorem ConvexPolyhedralSphere.surfaceArea_eq_two_mul_volume_of_planarDouble
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    [Nonempty (frontier (K : Set (EuclideanSpace ℝ (Fin 2))))]
    {P : ConvexPolyhedralSphere.{u}} (f : P ≃ᵢ PlanarBodyDouble K) :
    P.surfaceArea = 2 * (volume (K : Set (EuclideanSpace ℝ (Fin 2)))).toReal := by
  have : CompleteSpace (frontier (K : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isClosed_frontier.completeSpace_coe
  have : CompactSpace (K : Set (EuclideanSpace ℝ (Fin 2))) :=
    isCompact_iff_compactSpace.mp K.isCompact
  let : MetricSpace (PlanarBodyDouble K) :=
    PaperLib.Metric.MetricGlue.instMetricSpace
      (isometry_frontierToBody K) (isometry_frontierToBody K)
  let : MeasurableSpace (PlanarBodyDouble K) := borel (PlanarBodyDouble K)
  have : BorelSpace (PlanarBodyDouble K) := ⟨rfl⟩
  let ιL := PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K) (isometry_frontierToBody K)
  let ιR := PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K) (isometry_frontierToBody K)
  have hιL : Isometry ιL :=
    PaperLib.Metric.MetricGlue.isometry_inl (isometry_frontierToBody K) (isometry_frontierToBody K)
  have hιR : Isometry ιR :=
    PaperLib.Metric.MetricGlue.isometry_inr (isometry_frontierToBody K) (isometry_frontierToBody K)
  have huniv : (Set.univ : Set (PlanarBodyDouble K)) = Set.range ιL ∪ Set.range ιR := by
    ext p
    simp only [Set.mem_univ, Set.mem_union, Set.mem_range, true_iff]
    induction p using PaperLib.Metric.MetricGlue.ind with
    | hl x => exact Or.inl ⟨x, rfl⟩
    | hr y => exact Or.inr ⟨y, rfl⟩
  have hinter : Set.range ιL ∩ Set.range ιR =
      ιL '' {x : (K : Set (EuclideanSpace ℝ (Fin 2))) |
        x.1 ∈ frontier (K : Set (EuclideanSpace ℝ (Fin 2)))} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
      obtain ⟨a, ha1, _⟩ :=
        (PaperLib.Metric.MetricGlue.inl_eq_inr_iff (isometry_frontierToBody K)
          (isometry_frontierToBody K) x y).mp hy.symm
      exact ⟨x, ha1 ▸ a.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, rfl⟩, ⟨x, ?_⟩⟩
      let a : frontier (K : Set (EuclideanSpace ℝ (Fin 2))) := ⟨x.1, hx⟩
      have ha : frontierToBody K a = x := Subtype.ext rfl
      rw [← ha]
      exact (PaperLib.Metric.MetricGlue.inl_map_eq_inr_map
        (isometry_frontierToBody K) (isometry_frontierToBody K) a).symm
  have hL_meas : μHE[2] (Set.range ιL) = volume (K : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← Set.image_univ, hιL.euclideanHausdorffMeasure_image,
      ← isometry_subtype_coe.euclideanHausdorffMeasure_image,
      Subtype.coe_image_univ, EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]
  have hR_meas : μHE[2] (Set.range ιR) = volume (K : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← Set.image_univ, hιR.euclideanHausdorffMeasure_image,
      ← isometry_subtype_coe.euclideanHausdorffMeasure_image,
      Subtype.coe_image_univ, EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]
  have hI_meas : μHE[2] (Set.range ιL ∩ Set.range ιR) = 0 := by
    rw [hinter, hιL.euclideanHausdorffMeasure_image,
      ← isometry_subtype_coe.euclideanHausdorffMeasure_image]
    have himg : Subtype.val '' {x : (K : Set (EuclideanSpace ℝ (Fin 2))) |
        x.1 ∈ frontier (K : Set (EuclideanSpace ℝ (Fin 2)))} =
        frontier (K : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨K.isClosed.frontier_subset hy, hy⟩⟩
    rw [himg, EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]
    exact K.convex.addHaar_frontier volume
  have hR_closed : IsClosed (Set.range ιR) := (isCompact_range hιR.continuous).isClosed
  have hsum := measure_union_add_inter (μ := (μHE[2] : Measure (PlanarBodyDouble K)))
    (Set.range ιL) hR_closed.measurableSet
  rw [← huniv, hI_meas, add_zero, hL_meas, hR_meas, ← two_mul] at hsum
  have hP_eq : μHE[2] (Set.univ : Set P) = μHE[2] (Set.univ : Set (PlanarBodyDouble K)) := by
    rw [← f.isometry.euclideanHausdorffMeasure_image (d := 2) Set.univ,
      Set.image_univ, f.surjective.range_eq]
  rw [ConvexPolyhedralSphere.surfaceArea_def, hP_eq, hsum, ENNReal.toReal_mul]
  norm_num

end PlanarDouble

/-! ### 3. Extrinsic Convex Polyhedra, Congruence, Homothets, Area, and Moduli Space -/

section Extrinsic

/-- A `ConvexBody` $K \subset \mathbb{R}^3$ is an **extrinsic convex polyhedron** if `(K : Set _)`
is a non-collinear polytope (convex hull of finitely many points spanning at least an affine plane,
encompassing both $3$-dimensional convex polytopes and planar convex polygons in $\mathbb{R}^3$). -/
def IsExtrinsicConvexPolyhedron (K : ConvexBody (EuclideanSpace ℝ (Fin 3))) : Prop :=
  Convex.IsPolytope (K : Set (EuclideanSpace ℝ (Fin 3))) ∧
    ¬ Collinear ℝ (K : Set (EuclideanSpace ℝ (Fin 3)))

theorem isExtrinsicConvexPolyhedron_def (K : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    IsExtrinsicConvexPolyhedron K =
      (Convex.IsPolytope (K : Set (EuclideanSpace ℝ (Fin 3))) ∧
        ¬ Collinear ℝ (K : Set (EuclideanSpace ℝ (Fin 3)))) := by
  rfl

@[simp, grind =]
theorem isExtrinsicConvexPolyhedron_iff {K : ConvexBody (EuclideanSpace ℝ (Fin 3))} :
    IsExtrinsicConvexPolyhedron K ↔
      Convex.IsPolytope (K : Set (EuclideanSpace ℝ (Fin 3))) ∧
        ¬ Collinear ℝ (K : Set (EuclideanSpace ℝ (Fin 3))) := by
  rfl

/-- Pompeiu--Hausdorff moduli space $\mathcal{P}_n$ of $n$-vertex extrinsic convex polyhedra in
$\mathbb{R}^3$, inheriting `MetricSpace` directly from `ConvexBody (EuclideanSpace ℝ (Fin 3))`. -/
abbrev PolyhedronModuliSpace (n : ℕ) : Type :=
  {K : ConvexBody (EuclideanSpace ℝ (Fin 3)) //
    IsExtrinsicConvexPolyhedron K ∧
      Set.ncard ((K : Set (EuclideanSpace ℝ (Fin 3))).extremePoints ℝ) = n}

/-- Euclidean congruence of subsets in $\mathbb{R}^d$ up to rigid motion and reflection
(`EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)`). -/
def IsCongruentSet {d : ℕ} (A B : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d), f '' A = B

theorem isCongruentSet_def {d : ℕ} (A B : Set (EuclideanSpace ℝ (Fin d))) :
    IsCongruentSet A B =
      ∃ f : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d), f '' A = B := by
  rfl

@[simp, grind =]
theorem isCongruentSet_iff {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin d))} :
    IsCongruentSet A B ↔
      ∃ f : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d), f '' A = B := by
  rfl

theorem IsCongruentSet.refl {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d))) : IsCongruentSet A A :=
  isCongruentSet_iff.mpr ⟨AffineIsometryEquiv.refl ℝ _, by simp⟩

theorem IsCongruentSet.symm {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsCongruentSet A B) : IsCongruentSet B A := by
  rcases isCongruentSet_iff.mp h with ⟨f, rfl⟩
  refine isCongruentSet_iff.mpr ⟨f.symm, ?_⟩
  ext x
  simp [AffineIsometryEquiv.symm_apply_eq]

theorem IsCongruentSet.trans {d : ℕ} {A B C : Set (EuclideanSpace ℝ (Fin d))}
    (h₁ : IsCongruentSet A B) (h₂ : IsCongruentSet B C) : IsCongruentSet A C := by
  rcases isCongruentSet_iff.mp h₁ with ⟨f₁, rfl⟩
  rcases isCongruentSet_iff.mp h₂ with ⟨f₂, rfl⟩
  exact isCongruentSet_iff.mpr ⟨f₁.trans f₂, (Set.image_image f₂ f₁ A).symm⟩

/-- `B` is a **positive homothet** (similarity image under rigid motion/reflection, scaling by
$c > 0$, and translation) of `A` in $\mathbb{R}^d$. -/
def IsPositiveHomothet {d : ℕ} (A B : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (c : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)),
      0 < c ∧ (fun x ↦ v + c • f x) '' A = B

theorem isPositiveHomothet_def {d : ℕ} (A B : Set (EuclideanSpace ℝ (Fin d))) :
    IsPositiveHomothet A B =
      ∃ (c : ℝ) (v : EuclideanSpace ℝ (Fin d))
        (f : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)),
          0 < c ∧ (fun x ↦ v + c • f x) '' A = B := by
  rfl

@[simp, grind =]
theorem isPositiveHomothet_iff {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin d))} :
    IsPositiveHomothet A B ↔
      ∃ (c : ℝ) (v : EuclideanSpace ℝ (Fin d))
        (f : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)),
          0 < c ∧ (fun x ↦ v + c • f x) '' A = B := by
  rfl

theorem IsCongruentSet.isPositiveHomothet {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsCongruentSet A B) : IsPositiveHomothet A B := by
  rcases isCongruentSet_iff.mp h with ⟨f, rfl⟩
  exact isPositiveHomothet_iff.mpr ⟨1, 0, f, one_pos, by simp⟩

/-- **Homothetic fitting inside a body with nonempty interior**: every bounded subset
$Q \subseteq \mathbb{R}^d$ admits a positive homothet $Q'$ contained in the interior of (and hence
inside) any subset $P \subseteq \mathbb{R}^d$ with `(interior P).Nonempty`. -/
theorem exists_isPositiveHomothet_subset {d : ℕ} {P Q : Set (EuclideanSpace ℝ (Fin d))}
    (hP : (interior P).Nonempty) (hQ : Bornology.IsBounded Q) :
    ∃ Q' : Set (EuclideanSpace ℝ (Fin d)), IsPositiveHomothet Q Q' ∧ Q' ⊆ interior P := by
  obtain ⟨p₀, hp₀⟩ := hP
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (IsOpen.mem_nhds isOpen_interior hp₀)
  obtain ⟨R, hR⟩ := hQ.subset_closedBall 0
  let M : ℝ := max R 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right R 1)
  let c : ℝ := r / (2 * M)
  have hc_pos : 0 < c := div_pos hr_pos (mul_pos two_pos hM_pos)
  refine ⟨(fun x ↦ p₀ + c • x) '' Q, ?_, ?_⟩
  · exact isPositiveHomothet_iff.mpr ⟨c, p₀, AffineIsometryEquiv.refl ℝ _, hc_pos, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hc_pos.le]
    have hq_norm : ‖q‖ ≤ M := by
      have h1 : dist q 0 ≤ R := Metric.mem_closedBall.mp (hR hq)
      rw [dist_zero_right] at h1
      exact h1.trans (le_max_left R 1)
    calc c * ‖q‖ ≤ (r / (2 * M)) * M := mul_le_mul_of_nonneg_left hq_norm hc_pos.le
      _ = r / 2 := by field_simp [hM_pos.ne']
      _ < r := half_lt_self hr_pos

/-- **Archimedes surface-area monotonicity for nested $3$-dimensional convex bodies**: if
$Q, P \subset \mathbb{R}^3$ are convex, $P$ is bounded, `(interior Q).Nonempty`, and
$Q \subseteq P$, then $\mathcal{H}^2(\partial Q) \le \mathcal{H}^2(\partial P)$. -/
theorem frontierArea_le_of_subset {Q P : Set (EuclideanSpace ℝ (Fin 3))}
    (hQ : Convex ℝ Q) (hP : Convex ℝ P) (hQi : (interior Q).Nonempty)
    (hPb : Bornology.IsBounded P) (hQP : Q ⊆ P) :
    μHE[2] (frontier Q) ≤ μHE[2] (frontier P) := by
  have h := Convex.euclideanHausdorffMeasure_frontier_le_of_subset hQ hP hQi hPb hQP
  simpa [finrank_euclideanSpace, Fintype.card_fin] using h

end Extrinsic

/-! ### 4. Geodesic Polygons, Simple Closed Quasigeodesics, and Flat Cylinders -/

section Quasigeodesics

/-- A closed $m$-sided **geodesic polygon** on a pseudometric space $X$: a cyclic sequence of $m$
corners joined by local geodesic arcs (`Metric.IsLocalGeodesicArc`). -/
structure GeodesicPolygon (X : Type u) [PseudoMetricSpace X] (m : ℕ) where
  /-- Cyclic corner sequence $v_0, \dots, v_{m-1} \in X$. -/
  corner : Fin m → X
  /-- Parametrized edge arcs $\gamma_i : \mathbb{R} \to X$ on $[0, 1]$. -/
  edgeArc : Fin m → ℝ → X
  /-- Non-negative length $L_i$ of each edge arc. -/
  edgeLen : Fin m → ℝ
  /-- Each edge arc is a local geodesic arc from `corner i` to `corner (finRotate m i)`. -/
  isLocalGeodesicArc : ∀ i : Fin m,
    Metric.IsLocalGeodesicArc (edgeArc i) (corner i) (corner (finRotate m i)) (edgeLen i)

namespace GeodesicPolygon

variable {X : Type u} [PseudoMetricSpace X] {m : ℕ}

/-- Total perimeter $\ell(G) = \sum_{i=0}^{m-1} L_i$ of a geodesic polygon. -/
def perimeter (G : GeodesicPolygon X m) : ℝ :=
  ∑ i : Fin m, G.edgeLen i

theorem perimeter_def (G : GeodesicPolygon X m) :
    G.perimeter = ∑ i : Fin m, G.edgeLen i := by
  rfl

theorem perimeter_nonneg (G : GeodesicPolygon X m) : 0 ≤ G.perimeter :=
  Finset.sum_nonneg fun i _ ↦ (Metric.isLocalGeodesicArc_iff.mp (G.isLocalGeodesicArc i)).1

/-- Point-set trace $\bigcup_i \gamma_i([0, 1]) \subseteq X$ of a geodesic polygon. -/
def trace (G : GeodesicPolygon X m) : Set X :=
  ⋃ i : Fin m, G.edgeArc i '' Icc 0 1

theorem trace_def (G : GeodesicPolygon X m) :
    G.trace = ⋃ i : Fin m, G.edgeArc i '' Icc 0 1 := by
  rfl

/-- A geodesic polygon is a **geodesic-segment polygon** if every edge arc is a global shortest
path (`TauCeti.IsGeodesicSegment`). -/
def IsSegmentPolygon (G : GeodesicPolygon X m) : Prop :=
  ∀ i : Fin m, TauCeti.IsGeodesicSegment (G.edgeArc i) (G.corner i) (G.corner (finRotate m i))

theorem isSegmentPolygon_def (G : GeodesicPolygon X m) :
    G.IsSegmentPolygon =
      ∀ i : Fin m,
        TauCeti.IsGeodesicSegment (G.edgeArc i) (G.corner i) (G.corner (finRotate m i)) := by
  rfl

end GeodesicPolygon

/-- A **simple closed quasigeodesic** $Q$ on an intrinsic convex polyhedral sphere `P`: a polygonal
Jordan curve partitioning `P` into two closed half-surfaces `posHalf` and `negHalf` meeting along
`Q`, with positive left and right sector angles $\alpha(q), \beta(q) \le \pi$ summing to
`P.coneAngle q` at every point $q \in Q$, authentically coupled to the local intrinsic cone-sector
charts of `P` via `P.HasConeSectorAngles` and satisfying half-surface Gauss--Bonnet. -/
structure SimpleClosedQuasigeodesic (P : ConvexPolyhedralSphere.{u}) where
  /-- Number of geodesic-arc sides of $Q$. -/
  numSides : ℕ
  /-- Underlying geodesic polygon on `P`. -/
  polygon : GeodesicPolygon P numSides
  /-- `polygon.trace` is a topological Jordan curve on `P`. -/
  isJordan : TauCeti.IsJordanCurve polygon.trace
  /-- Closed positive (left) half-surface $P^+ \subseteq P$. -/
  posHalf : Set P
  /-- Closed negative (right) half-surface $P^- \subseteq P$. -/
  negHalf : Set P
  /-- Closedness of $P^+$. -/
  isClosed_posHalf : IsClosed posHalf
  /-- Closedness of $P^-$. -/
  isClosed_negHalf : IsClosed negHalf
  /-- $P^+$ and $P^-$ cover $P$. -/
  union_eq_univ : posHalf ∪ negHalf = Set.univ
  /-- $P^+$ and $P^-$ intersect precisely along `polygon.trace`. -/
  inter_eq_trace : posHalf ∩ negHalf = polygon.trace
  /-- Surface sector angle $\alpha(q)$ on the $P^+$-side at $q \in Q$
  (defaulting to $\pi$ off $Q$). -/
  leftAngle : P → ℝ
  /-- Surface sector angle $\beta(q)$ on the $P^-$-side at $q \in Q$
  (defaulting to $\pi$ off $Q$). -/
  rightAngle : P → ℝ
  /-- Strictly positive left angle along $Q$. -/
  leftAngle_pos : ∀ q ∈ polygon.trace, 0 < leftAngle q
  /-- Strictly positive right angle along $Q$. -/
  rightAngle_pos : ∀ q ∈ polygon.trace, 0 < rightAngle q
  /-- Left convexity $\alpha(q) \le \pi$ along $Q$. -/
  leftAngle_le_pi : ∀ q ∈ polygon.trace, leftAngle q ≤ Real.pi
  /-- Right convexity $\beta(q) \le \pi$ along $Q$. -/
  rightAngle_le_pi : ∀ q ∈ polygon.trace, rightAngle q ≤ Real.pi
  /-- Sector angles on the two sides sum to the full cone angle at every $q \in Q$. -/
  angle_sum : ∀ q ∈ polygon.trace, leftAngle q + rightAngle q = P.coneAngle q
  /-- Intrinsic cone-sector chart coupling: at every $q \in Q$, `(posHalf, negHalf)` pulls back in
  an apex-fixing cone chart around $q$ to complementary cone sectors of angles `leftAngle q` and
  `rightAngle q`. -/
  hasConeSectorAngles : ∀ q ∈ polygon.trace,
    P.HasConeSectorAngles posHalf negHalf q (leftAngle q) (rightAngle q)
  /-- Intrinsic Gauss--Bonnet identity on the half-surface disk `posHalf`: interior vertex
  curvatures plus boundary geodesic turns `π - leftAngle v` sum to `2π`. -/
  posHalf_gauss_bonnet :
    by
      classical
      exact ∑ v ∈ P.vertices,
        (if v ∈ polygon.trace then Real.pi - leftAngle v
         else if v ∈ posHalf then P.curvature v else 0) = 2 * Real.pi

namespace SimpleClosedQuasigeodesic

variable {P : ConvexPolyhedralSphere.{u}} (Q : SimpleClosedQuasigeodesic P)

/-- Point-set carrier of the simple closed quasigeodesic `Q`. -/
def carrier : Set P :=
  Q.polygon.trace

theorem carrier_def : Q.carrier = Q.polygon.trace := by
  rfl

/-- Finite set $V(Q) = P.\mathrm{vertices} \cap Q$ of polyhedron vertices lying on `Q`. -/
noncomputable def verticesOn : Finset P :=
  by classical exact P.vertices.filter (· ∈ Q.carrier)

@[simp]
theorem mem_verticesOn_iff {p : P} :
    p ∈ Q.verticesOn ↔ p ∈ P.vertices ∧ p ∈ Q.carrier := by
  classical simp [verticesOn]

/-- Partial curvature $\omega^+(q) = \pi - \alpha(q)$ toward $P^+$ at $q \in Q$. -/
noncomputable def posPartialCurvature (q : P) : ℝ :=
  Real.pi - Q.leftAngle q

theorem posPartialCurvature_def (q : P) :
    Q.posPartialCurvature q = Real.pi - Q.leftAngle q := by
  rfl

/-- Partial curvature $\omega^-(q) = \pi - \beta(q)$ toward $P^-$ at $q \in Q$. -/
noncomputable def negPartialCurvature (q : P) : ℝ :=
  Real.pi - Q.rightAngle q

theorem negPartialCurvature_def (q : P) :
    Q.negPartialCurvature q = Real.pi - Q.rightAngle q := by
  rfl

theorem posPartialCurvature_nonneg {q : P} (hq : q ∈ Q.carrier) :
    0 ≤ Q.posPartialCurvature q := by
  rw [posPartialCurvature]
  linarith [Q.leftAngle_le_pi q hq]

theorem negPartialCurvature_nonneg {q : P} (hq : q ∈ Q.carrier) :
    0 ≤ Q.negPartialCurvature q := by
  rw [negPartialCurvature]
  linarith [Q.rightAngle_le_pi q hq]

/-- **Partial-curvature decomposition**: at every $q \in Q$,
$\omega^+(q) + \omega^-(q) = \omega(q)$. -/
theorem posPartialCurvature_add_negPartialCurvature {q : P} (hq : q ∈ Q.carrier) :
    Q.posPartialCurvature q + Q.negPartialCurvature q = P.curvature q := by
  rw [posPartialCurvature, negPartialCurvature, ConvexPolyhedralSphere.curvature_def,
    ← Q.angle_sum q hq]
  ring

/-- At every non-vertex point $q \in Q \setminus V(P)$, both sector angles equal $\pi$. -/
theorem angles_eq_pi_of_notMem_vertices {q : P} (hq : q ∈ Q.carrier) (hnotV : q ∉ P.vertices) :
    Q.leftAngle q = Real.pi ∧ Q.rightAngle q = Real.pi := by
  have hcurv0 : P.curvature q = 0 := P.curvature_eq_zero_iff_not_mem_vertices.mpr hnotV
  have hsum := Q.posPartialCurvature_add_negPartialCurvature hq
  have hp := Q.posPartialCurvature_nonneg hq
  have hn := Q.negPartialCurvature_nonneg hq
  rw [posPartialCurvature_def] at hsum hp
  rw [negPartialCurvature_def] at hsum hn
  exact ⟨by linarith, by linarith⟩

/-- A simple closed quasigeodesic passing through zero vertices is a **simple closed geodesic**:
$\alpha(q) = \pi$ and $\beta(q) = \pi$ at every point $q \in Q$. -/
theorem angles_eq_pi_of_verticesOn_empty (hemp : Q.verticesOn = ∅) {q : P}
    (hq : q ∈ Q.carrier) :
    Q.leftAngle q = Real.pi ∧ Q.rightAngle q = Real.pi := by
  refine Q.angles_eq_pi_of_notMem_vertices hq fun hqV ↦ ?_
  have hmem : q ∈ Q.verticesOn := Q.mem_verticesOn_iff.mpr ⟨hqV, hq⟩
  rw [hemp] at hmem
  exact Finset.notMem_empty q hmem

/-- **Flat-corner impossibility for simple closed quasigeodesics**: if a half-surface partition
`(Hpos, Hneg)` makes a strict Euclidean corner of sector angle $\gamma < \pi$ (with complementary
reflex angle $2\pi - \gamma > \pi$) inside a flat chart at $q \in P$, then no
`SimpleClosedQuasigeodesic` passing through $q$ can bound `(Hpos, Hneg)` under either
orientation. -/
theorem not_of_flat_strict_corner {Hpos Hneg : Set P} {q : P} {γ : ℝ}
    (hq_mem : q ∈ Q.carrier) (hγ_lt : γ < Real.pi)
    (hsec : P.HasConeSectorAngles Hpos Hneg q γ (2 * Real.pi - γ)) :
    ¬ ((Q.posHalf = Hpos ∧ Q.negHalf = Hneg) ∨ (Q.posHalf = Hneg ∧ Q.negHalf = Hpos)) := by
  have hQsec := Q.hasConeSectorAngles q hq_mem
  rintro (⟨hpos, hneg⟩ | ⟨hpos, hneg⟩)
  · rw [hpos, hneg] at hQsec
    have ⟨_, hright⟩ := hQsec.unique hsec
    have hle := Q.rightAngle_le_pi q hq_mem
    linarith
  · rw [hpos, hneg] at hQsec
    have ⟨hleft, _⟩ := hQsec.unique hsec.symm
    have hle := Q.leftAngle_le_pi q hq_mem
    linarith

/-- **No vertex-free closed geodesic on a $3$-vertex sphere**: if `P.vertices.card = 3`, then every
simple closed quasigeodesic `Q` on `P` passes through at least one vertex (`Q.verticesOn ≠ ∅`). -/
theorem not_verticesOn_empty_of_card_three (h3 : P.vertices.card = 3) :
    Q.verticesOn ≠ ∅ := by
  classical
  intro hemp
  have hnot_trace : ∀ v ∈ P.vertices, v ∉ Q.polygon.trace := by
    intro v hv htr
    have hmem : v ∈ Q.verticesOn := Q.mem_verticesOn_iff.mpr ⟨hv, htr⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty v hmem
  let Vpos := P.vertices.filter (· ∈ Q.posHalf)
  let Vneg := P.vertices.filter (· ∉ Q.posHalf)
  have hgb_pos : ∑ v ∈ Vpos, P.curvature v = 2 * Real.pi := by
    have h1 := Q.posHalf_gauss_bonnet
    have h2 : (∑ v ∈ P.vertices,
        (if v ∈ Q.polygon.trace then Real.pi - Q.leftAngle v
         else if v ∈ Q.posHalf then P.curvature v else 0)) =
        ∑ v ∈ P.vertices, (if v ∈ Q.posHalf then P.curvature v else 0) :=
      Finset.sum_congr rfl fun v hv ↦ by simp [hnot_trace v hv]
    rw [h2, ← Finset.sum_filter] at h1
    exact h1
  have hdisj : Disjoint Vpos Vneg := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_filter.mp hv2).2 (Finset.mem_filter.mp hv1).2
  have hunion : Vpos ∪ Vneg = P.vertices := by
    ext v
    simp only [Finset.mem_union, Vpos, Vneg, Finset.mem_filter]
    by_cases hp : v ∈ Q.posHalf <;> simp [hp]
  have hcard_sum : Vpos.card + Vneg.card = 3 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, h3]
  have hcurv_sum : (∑ v ∈ Vpos, P.curvature v) + ∑ v ∈ Vneg, P.curvature v = 4 * Real.pi := by
    rw [← Finset.sum_union hdisj, hunion, P.sum_curvature_vertices]
  have hgb_neg : ∑ v ∈ Vneg, P.curvature v = 2 * Real.pi := by linarith
  have hlt_of_le_one : ∀ S : Finset P, S.card ≤ 1 → ∑ v ∈ S, P.curvature v < 2 * Real.pi := by
    intro S hS
    have h01 : S.card = 0 ∨ S.card = 1 := by omega
    rcases h01 with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
      linarith [Real.pi_pos]
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      rw [Finset.sum_singleton]
      exact P.curvature_lt_two_pi v
  by_cases hle : Vpos.card ≤ 1
  · linarith [hlt_of_le_one Vpos hle]
  · have hneg_le : Vneg.card ≤ 1 := by omega
    linarith [hlt_of_le_one Vneg hneg_le]

end SimpleClosedQuasigeodesic

/-- Flat Euclidean cylinder $\mathbb{R}/L\mathbb{Z} \times \mathbb{R}$ of circumference $L$,
carrying the `WithLp 2` product metric. -/
abbrev FlatCylinder (L : ℝ) : Type :=
  WithLp 2 (AddCircle L × ℝ)

/-- Semi-infinite flat Euclidean cylinder $\mathbb{R}/L\mathbb{Z} \times [0, \infty)$ of
circumference $L$, used when gluing an unbounded cylindrical collar onto a boundary curve of
perimeter $L$ ($P^\#$). -/
abbrev HalfFlatCylinder (L : ℝ) : Type :=
  WithLp 2 (AddCircle L × Set.Ici (0 : ℝ))

/-- An extrinsic convex polyhedron `K : ConvexBody (EuclideanSpace ℝ (Fin 3))` **realizes** an
intrinsic convex polyhedral sphere `P` if either:
1. `(interior (K : Set _)).Nonempty` ($3$-dimensional polytope) and there is a `1`-Lipschitz
   homeomorphism `e : P ≃ₜ frontier (K : Set _)` mapping `(P.vertices : Set P)` onto
   `(K : Set _).extremePoints ℝ`, realizing `dist x y` as the exact infimal Euclidean variation of
   continuous boundary paths on `frontier (K : Set _)` between `e x` and `e y` (attained along
   geodesic segments of `P`), with `P.surfaceArea = (μHE[2] (frontier (K : Set _))).toReal`; or
2. `Module.finrank ℝ (affineSpan ℝ (K : Set _)).direction = 2` (planar convex polygon) and `K` is
   the affine-isometric image of a planar polytope `K₂` with `(interior (K₂ : Set _)).Nonempty`
   whose metric double `PlanarBodyDouble K₂` is globally isometric (`≃ᵢ`) to `P` with matching
   vertex cardinality. -/
def RealizesPolyhedralSphere (K : ConvexBody (EuclideanSpace ℝ (Fin 3)))
    (P : ConvexPolyhedralSphere.{u}) : Prop :=
  ((interior (K : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty ∧
    ∃ e : P ≃ₜ frontier (K : Set (EuclideanSpace ℝ (Fin 3))),
      Subtype.val '' (e '' (P.vertices : Set P)) =
        (K : Set (EuclideanSpace ℝ (Fin 3))).extremePoints ℝ ∧
      (∀ x y : P, dist (e x : EuclideanSpace ℝ (Fin 3)) (e y) ≤ dist x y) ∧
      (∀ (x y : P) (γ : ℝ → P), TauCeti.IsGeodesicSegment γ x y →
        eVariationOn (fun t ↦ (e (γ t) : EuclideanSpace ℝ (Fin 3))) (Icc 0 1) =
          ENNReal.ofReal (dist x y)) ∧
      (∀ (x y : P) (σ : ℝ → frontier (K : Set (EuclideanSpace ℝ (Fin 3)))),
        ContinuousOn σ (Icc 0 1) → σ 0 = e x → σ 1 = e y →
        ENNReal.ofReal (dist x y) ≤
          eVariationOn (fun t ↦ (σ t : EuclideanSpace ℝ (Fin 3))) (Icc 0 1)) ∧
      P.surfaceArea = (μHE[2] (frontier (K : Set (EuclideanSpace ℝ (Fin 3))))).toReal) ∨
  (Module.finrank ℝ (affineSpan ℝ (K : Set (EuclideanSpace ℝ (Fin 3)))).direction = 2 ∧
    ∃ (ι : EuclideanSpace ℝ (Fin 2) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3))
      (K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2)))
      (_ : Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))),
        Convex.IsPolytope (K₂ : Set (EuclideanSpace ℝ (Fin 2))) ∧
        (interior (K₂ : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧
        ι '' (K₂ : Set (EuclideanSpace ℝ (Fin 2))) = (K : Set (EuclideanSpace ℝ (Fin 3))) ∧
        Set.ncard ((K : Set (EuclideanSpace ℝ (Fin 3))).extremePoints ℝ) = P.vertices.card ∧
        Nonempty (P ≃ᵢ PlanarBodyDouble K₂))

theorem realizesPolyhedralSphere_def (K : ConvexBody (EuclideanSpace ℝ (Fin 3)))
    (P : ConvexPolyhedralSphere.{u}) :
    RealizesPolyhedralSphere K P =
      (((interior (K : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty ∧
        ∃ e : P ≃ₜ frontier (K : Set (EuclideanSpace ℝ (Fin 3))),
          Subtype.val '' (e '' (P.vertices : Set P)) =
            (K : Set (EuclideanSpace ℝ (Fin 3))).extremePoints ℝ ∧
          (∀ x y : P, dist (e x : EuclideanSpace ℝ (Fin 3)) (e y) ≤ dist x y) ∧
          (∀ (x y : P) (γ : ℝ → P), TauCeti.IsGeodesicSegment γ x y →
            eVariationOn (fun t ↦ (e (γ t) : EuclideanSpace ℝ (Fin 3))) (Icc 0 1) =
              ENNReal.ofReal (dist x y)) ∧
          (∀ (x y : P) (σ : ℝ → frontier (K : Set (EuclideanSpace ℝ (Fin 3)))),
            ContinuousOn σ (Icc 0 1) → σ 0 = e x → σ 1 = e y →
            ENNReal.ofReal (dist x y) ≤
              eVariationOn (fun t ↦ (σ t : EuclideanSpace ℝ (Fin 3))) (Icc 0 1)) ∧
          P.surfaceArea = (μHE[2] (frontier (K : Set (EuclideanSpace ℝ (Fin 3))))).toReal) ∨
      (Module.finrank ℝ (affineSpan ℝ (K : Set (EuclideanSpace ℝ (Fin 3)))).direction = 2 ∧
        ∃ (ι : EuclideanSpace ℝ (Fin 2) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3))
          (K₂ : ConvexBody (EuclideanSpace ℝ (Fin 2)))
          (_ : Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2))))),
            Convex.IsPolytope (K₂ : Set (EuclideanSpace ℝ (Fin 2))) ∧
            (interior (K₂ : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧
            ι '' (K₂ : Set (EuclideanSpace ℝ (Fin 2))) = (K : Set (EuclideanSpace ℝ (Fin 3))) ∧
            Set.ncard ((K : Set (EuclideanSpace ℝ (Fin 3))).extremePoints ℝ) = P.vertices.card ∧
            Nonempty (P ≃ᵢ PlanarBodyDouble K₂))) := by
  rfl

/-- On the $3$-dimensional regime `(interior K).Nonempty`, `RealizesPolyhedralSphere K P`
forces `P.surfaceArea = (μHE[2] (frontier K)).toReal`. -/
theorem RealizesPolyhedralSphere.surfaceArea_eq_frontierArea_of_nonempty_interior
    {K : ConvexBody (EuclideanSpace ℝ (Fin 3))} {P : ConvexPolyhedralSphere.{u}}
    (hR : RealizesPolyhedralSphere K P)
    (hint : (interior (K : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty) :
    P.surfaceArea = (μHE[2] (frontier (K : Set (EuclideanSpace ℝ (Fin 3))))).toReal := by
  rcases hR with ⟨_, _, _, _, _, _, harea⟩ | ⟨hdim, _⟩
  · exact harea
  · rcases hint with ⟨x, hx⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have htop : vectorSpan ℝ (K : Set (EuclideanSpace ℝ (Fin 3))) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      set c : ℝ := r / (2 * (‖v‖ + 1))
      have hc : 0 < c := div_pos hr (by positivity)
      have hxv : x + c • v ∈ (K : Set (EuclideanSpace ℝ (Fin 3))) := by
        apply interior_subset (hball _)
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hc.le]
        have h1 : c * ‖v‖ ≤ c * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hc.le
        have h2 : c * (‖v‖ + 1) = r / 2 := by dsimp [c]; field_simp
        linarith
      have hmem := Submodule.smul_mem _ c⁻¹
        (by simpa [vsub_eq_sub, add_sub_cancel_left] using
          vsub_mem_vectorSpan ℝ hxv (interior_subset hx))
      rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hmem
    rw [direction_affineSpan, htop, finrank_top, finrank_euclideanSpace_fin] at hdim
    omega

end Quasigeodesics

end PolyhedralSurface
