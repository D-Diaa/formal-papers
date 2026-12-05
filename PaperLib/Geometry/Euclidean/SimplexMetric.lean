module

public import PaperLib.Geometry.Euclidean.MedialAxis
public import PaperLib.LinearAlgebra.AffineSpace.SimplexChart
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Euclidean Simplex Aspect Ratios, Inspheres, Ball-Packing Bounds, and Orientation

Metric, volumetric, projection, and orientation geometry of Euclidean $d$-simplices in
$\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), built directly on `Affine.Simplex.closedSimplex`,
`Affine.Simplex.coordLinear`, `Affine.Simplex.coordMap`, `Affine.Simplex.stdEuclideanSimplex`, and
`Metric.nearestPointProj`.

## Main declarations

- `Affine.Simplex.openSimplex`, `Affine.Simplex.coordLinearEquiv`,
  `Affine.Simplex.coordHomeomorph`, `Affine.Simplex.openSimplex_eq_image_coordMap_interior`,
  `Affine.Simplex.centroid_mem_openSimplex`, `Affine.Simplex.closure_openSimplex`.
- `Affine.Simplex.vertexMaxEdgeLength`, `Affine.Simplex.maxEdgeLength`,
  `Affine.Simplex.diam_closedSimplex_eq_maxEdgeLength`,
  `Affine.Simplex.dist_centroid_lt_maxEdgeLength`.
- `Set.insphereDiam`, `Affine.Simplex.insphereDiam`, `Affine.Simplex.aspectRatio`,
  `Affine.Simplex.exists_ball_subset_openSimplex_insphereDiam`, `Affine.Simplex.one_le_aspectRatio`.
- `EuclideanSpace.card_le_pow_of_pairwise_disjoint_balls`,
  `Affine.Simplex.card_disjoint_simplices_in_ball_le`,
  `Affine.Simplex.card_vertexStar_le_pow_aspectRatio`.
- `Affine.Simplex.closestPoint`, `Affine.Simplex.closestPoint_mem_frontier_of_notMem`,
  `Affine.Simplex.orientationDet`, `Affine.Simplex.IsPositivelyOriented`,
  `Affine.Simplex.reflectedStdSimplexTwo`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Closed and open Euclidean simplex bridge -/

namespace Affine.Simplex

section OpenSimplexGeneral

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {n : ℕ}

/-- The open simplex $\Delta^\circ(s) = \mathrm{int}(\Delta(s))$ of a real $n$-simplex $s$. -/
def openSimplex (s : Affine.Simplex ℝ V n) : Set V := interior s.closedSimplex

/-- Definitional unfolding of `Affine.Simplex.openSimplex`. -/
theorem openSimplex_def (s : Affine.Simplex ℝ V n) :
    s.openSimplex = interior s.closedSimplex := rfl

/-- Every point of $\Delta^\circ(s)$ belongs to $\Delta(s)$. -/
theorem openSimplex_subset_closedSimplex (s : Affine.Simplex ℝ V n) :
    s.openSimplex ⊆ s.closedSimplex := interior_subset

/-- The open simplex $\Delta^\circ(s)$ is open in $V$. -/
theorem isOpen_openSimplex (s : Affine.Simplex ℝ V n) : IsOpen s.openSimplex := isOpen_interior

/-- In a space where open sets are measurable, $\Delta^\circ(s)$ is measurable. -/
theorem measurableSet_openSimplex [MeasurableSpace V] [OpensMeasurableSpace V]
    (s : Affine.Simplex ℝ V n) : MeasurableSet s.openSimplex := s.isOpen_openSimplex.measurableSet

/-- In a real topological vector space, $\Delta^\circ(s)$ is convex. -/
theorem convex_openSimplex [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    (s : Affine.Simplex ℝ V n) : Convex ℝ s.openSimplex := s.convex_closedSimplex.interior

end OpenSimplexGeneral

section OpenSimplexEuclidean

variable {d : ℕ}

/-- For a $d$-simplex $s$ in $\mathbb{R}^d$, `Affine.Simplex.coordLinear` is bijective. -/
theorem coordLinear_bijective (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    Function.Bijective s.coordLinear :=
  ⟨s.coordLinear_injective, LinearMap.injective_iff_surjective.mp s.coordLinear_injective⟩

/-- The canonical edge-vector continuous linear equivalence of a $d$-simplex in $\mathbb{R}^d$. -/
noncomputable def coordLinearEquiv (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (LinearEquiv.ofBijective s.coordLinear s.coordLinear_bijective).toContinuousLinearEquiv

/-- Definitional unfolding of `Affine.Simplex.coordLinearEquiv`. -/
theorem coordLinearEquiv_def (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    s.coordLinearEquiv =
      (LinearEquiv.ofBijective s.coordLinear s.coordLinear_bijective).toContinuousLinearEquiv := rfl

@[simp, grind =] theorem coordLinearEquiv_apply (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (α : EuclideanSpace ℝ (Fin d)) : s.coordLinearEquiv α = s.coordLinear α := rfl

/-- The canonical affine coordinate homeomorphism $\alpha \mapsto \varphi_s(\alpha)$ on
$\mathbb{R}^d$ of a $d$-simplex $s$. -/
noncomputable def coordHomeomorph (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
  s.coordLinearEquiv.toHomeomorph.trans (Homeomorph.addLeft (s.points 0))

/-- Definitional unfolding of `Affine.Simplex.coordHomeomorph`. -/
theorem coordHomeomorph_def (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    s.coordHomeomorph =
      s.coordLinearEquiv.toHomeomorph.trans (Homeomorph.addLeft (s.points 0)) := rfl

@[simp, grind =] theorem coordHomeomorph_apply (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (α : EuclideanSpace ℝ (Fin d)) : s.coordHomeomorph α = s.coordMap α := rfl

/-- For a $d$-simplex $s$ in $\mathbb{R}^d$, $\Delta^\circ(s) = \varphi_s(\mathrm{int}(E_d))$. -/
theorem openSimplex_eq_image_coordMap_interior (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    s.openSimplex = s.coordMap '' interior (TauCeti.fullSimplex d) := by
  have hcoe : (s.coordHomeomorph : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      s.coordMap := funext s.coordHomeomorph_apply
  rw [openSimplex_def, ← s.image_coordMap_fullSimplex, ← hcoe, Homeomorph.image_interior]

/-- A point $x \in \mathbb{R}^d$ lies in $\Delta^\circ(s)$ iff $x = \varphi_s(\alpha)$ for some
$\alpha$ with $\alpha_i > 0$ and $\sum_i \alpha_i < 1$. -/
@[grind =] theorem mem_openSimplex_iff (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ s.openSimplex ↔
      ∃ α : EuclideanSpace ℝ (Fin d), (∀ i, 0 < α i) ∧ ∑ i, α i < 1 ∧ s.coordMap α = x := by
  rw [s.openSimplex_eq_image_coordMap_interior]
  simp only [mem_image, TauCeti.mem_interior_fullSimplex_iff, and_assoc]

/-- The centroid of a $d$-simplex $s$ in $\mathbb{R}^d$ lies in $\Delta^\circ(s)$. -/
theorem centroid_mem_openSimplex (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    s.centroid ∈ s.openSimplex := by
  rw [s.mem_openSimplex_iff]
  let α : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (d + 1 : ℝ)⁻¹)
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  refine ⟨α, fun _ ↦ inv_pos.mpr hd1, ?_, ?_⟩
  · simp only [α, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← div_eq_mul_inv, div_lt_one hd1]; linarith
  · rw [s.coordMap_eq_sum_coordBarycentric, s.centroid_eq_smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (· • s.points i) ?_
    cases i using Fin.cases with
    | zero =>
      simp only [coordBarycentric_zero, α, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; field_simp [hd1.ne']; ring
    | succ j => simp [α]

/-- Every $d$-simplex $s$ in $\mathbb{R}^d$ has nonempty open simplex $\Delta^\circ(s)$. -/
theorem openSimplex_nonempty (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    s.openSimplex.Nonempty := ⟨s.centroid, s.centroid_mem_openSimplex⟩

/-- Any convex combination $(1 - t) x + t y$ with $x \in \Delta(s)$, $y \in \Delta^\circ(s)$, and
$t \in (0, 1]$ lies in $\Delta^\circ(s)$. -/
theorem combo_mem_openSimplex_of_mem_closedSimplex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (s : Affine.Simplex ℝ E n) {x y : E}
    (hx : x ∈ s.closedSimplex) (hy : y ∈ s.openSimplex) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • y ∈ s.openSimplex := by
  rw [openSimplex_def, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy ⊢
  obtain ⟨ε, hε, hball⟩ := hy
  refine ⟨t * ε, mul_pos ht0 hε, fun w hw ↦ ?_⟩
  let y' : E := y + t⁻¹ • (w - ((1 - t) • x + t • y))
  have hy'_mem : y' ∈ s.closedSimplex := hball (by
    rw [Metric.mem_ball, dist_eq_norm,
      show y' - y = t⁻¹ • (w - ((1 - t) • x + t • y)) by dsimp [y']; abel,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le), ← dist_eq_norm]
    exact (mul_lt_mul_of_pos_left (Metric.mem_ball.mp hw) (inv_pos.mpr ht0)).trans_eq
      (inv_mul_cancel_left₀ ht0.ne' ε))
  have hw_eq : (1 - t) • x + t • y' = w := by
    dsimp [y']; rw [smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]; abel
  exact hw_eq ▸ s.convex_closedSimplex hx hy'_mem (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)

/-- The closure of $\Delta^\circ(s)$ recovers $\Delta(s)$. -/
@[simp, grind =] theorem closure_openSimplex (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    closure s.openSimplex = s.closedSimplex := by
  refine Subset.antisymm
    (closure_minimal s.openSimplex_subset_closedSimplex s.isClosed_closedSimplex)
    fun x hx ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  have hden : 0 < dist x s.centroid + 1 := by linarith [dist_nonneg (x := x) (y := s.centroid)]
  let δ : ℝ := min 1 (ε / (dist x s.centroid + 1))
  have hδ0 : 0 < δ := lt_min zero_lt_one (div_pos hε hden)
  refine ⟨(1 - δ) • x + δ • s.centroid,
    s.combo_mem_openSimplex_of_mem_closedSimplex hx s.centroid_mem_openSimplex hδ0
      (min_le_left _ _), ?_⟩
  rw [dist_eq_norm, show x - ((1 - δ) • x + δ • s.centroid) = δ • (x - s.centroid) by
      rw [sub_smul, one_smul, smul_sub]; abel,
    norm_smul, Real.norm_of_nonneg hδ0.le, ← dist_eq_norm]
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg).trans_lt <|
    (mul_lt_mul_of_pos_left (by linarith) (div_pos hε hden)).trans_eq (div_mul_cancel₀ ε hden.ne')

end OpenSimplexEuclidean

/-! ### Longest edge length and simplex diameter -/

section VertexMaxEdge

variable {d : ℕ} {E : Type*} [PseudoMetricSpace E]

/-- The longest pairwise distance among a vertex tuple $v \colon \mathrm{Fin}(d + 1) \to E$. -/
def vertexMaxEdgeLength (v : Fin (d + 1) → E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : Fin (d + 1) × Fin (d + 1) ↦ dist (v p.1) (v p.2))

/-- Definitional unfolding of `Affine.Simplex.vertexMaxEdgeLength`. -/
theorem vertexMaxEdgeLength_def (v : Fin (d + 1) → E) :
    vertexMaxEdgeLength v =
      Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin (d + 1) × Fin (d + 1) ↦ dist (v p.1) (v p.2)) := rfl

/-- Every pairwise distance $d(v_i, v_j)$ is at most `vertexMaxEdgeLength v`. -/
theorem dist_le_vertexMaxEdgeLength (v : Fin (d + 1) → E) (i j : Fin (d + 1)) :
    dist (v i) (v j) ≤ vertexMaxEdgeLength v :=
  Finset.le_sup' (f := fun p : Fin (d + 1) × Fin (d + 1) ↦ dist (v p.1) (v p.2))
    (Finset.mem_univ (i, j))

/-- `vertexMaxEdgeLength v` is nonnegative. -/
theorem vertexMaxEdgeLength_nonneg (v : Fin (d + 1) → E) : 0 ≤ vertexMaxEdgeLength v :=
  dist_nonneg.trans (dist_le_vertexMaxEdgeLength v 0 0)

@[simp, grind =] theorem vertexMaxEdgeLength_le_iff (v : Fin (d + 1) → E) {M : ℝ} :
    vertexMaxEdgeLength v ≤ M ↔ ∀ i j : Fin (d + 1), dist (v i) (v j) ≤ M := by
  rw [vertexMaxEdgeLength_def, Finset.sup'_le_iff]
  exact ⟨fun h i j ↦ h (i, j) (Finset.mem_univ _), fun h ⟨i, j⟩ _ ↦ h i j⟩

/-- Some pair of vertices attains `vertexMaxEdgeLength v`. -/
theorem exists_dist_eq_vertexMaxEdgeLength (v : Fin (d + 1) → E) :
    ∃ i j : Fin (d + 1), dist (v i) (v j) = vertexMaxEdgeLength v := by
  obtain ⟨⟨i, j⟩, -, hij⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun p : Fin (d + 1) × Fin (d + 1) ↦ dist (v p.1) (v p.2))
  exact ⟨i, j, hij.symm⟩

/-- Composing a vertex tuple with an isometry preserves `vertexMaxEdgeLength`. -/
@[simp, grind =] theorem vertexMaxEdgeLength_comp_isometry {F : Type*} [PseudoMetricSpace F]
    {f : E → F} (hf : Isometry f) (v : Fin (d + 1) → E) :
    vertexMaxEdgeLength (f ∘ v) = vertexMaxEdgeLength v :=
  le_antisymm (vertexMaxEdgeLength_le_iff _ |>.mpr fun i j ↦ by
    rw [Function.comp_apply, Function.comp_apply, hf.dist_eq]; exact
      dist_le_vertexMaxEdgeLength v i j)
    (vertexMaxEdgeLength_le_iff _ |>.mpr fun i j ↦ by
      rw [← hf.dist_eq]; exact dist_le_vertexMaxEdgeLength (f ∘ v) i j)

end VertexMaxEdge

section SimplexMaxEdge

variable {d : ℕ}

/-- Translating all vertices by a constant preserves `vertexMaxEdgeLength`. -/
@[simp] theorem vertexMaxEdgeLength_add_const {E : Type*} [NormedAddCommGroup E]
    (v : Fin (d + 1) → E) (c : E) :
    vertexMaxEdgeLength (fun i ↦ v i + c) = vertexMaxEdgeLength v :=
  vertexMaxEdgeLength_comp_isometry (isometry_add_right c) v

/-- Scaling all vertices by $c \in \mathbb{R}$ multiplies `vertexMaxEdgeLength` by $|c|$. -/
@[simp] theorem vertexMaxEdgeLength_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (v : Fin (d + 1) → E) :
    vertexMaxEdgeLength (fun i ↦ c • v i) = |c| * vertexMaxEdgeLength v := by
  refine le_antisymm (vertexMaxEdgeLength_le_iff _ |>.mpr fun i j ↦ by
    rw [dist_smul₀, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (dist_le_vertexMaxEdgeLength v i j) (abs_nonneg c)) ?_
  obtain ⟨i, j, hij⟩ := exists_dist_eq_vertexMaxEdgeLength v
  rw [← hij, ← Real.norm_eq_abs, ← dist_smul₀]
  exact dist_le_vertexMaxEdgeLength (fun k ↦ c • v k) i j

/-- The longest edge length $L(s) = \max_{i, j} d(x_i, x_j)$ of a real $d$-simplex $s$. -/
def maxEdgeLength {E : Type*} [AddCommGroup E] [Module ℝ E] [PseudoMetricSpace E]
    (s : Affine.Simplex ℝ E d) : ℝ := vertexMaxEdgeLength s.points

/-- Definitional unfolding of `Affine.Simplex.maxEdgeLength`. -/
theorem maxEdgeLength_def {E : Type*} [AddCommGroup E] [Module ℝ E] [PseudoMetricSpace E]
    (s : Affine.Simplex ℝ E d) : s.maxEdgeLength = vertexMaxEdgeLength s.points := rfl

/-- The longest edge length of any simplex is nonnegative. -/
theorem maxEdgeLength_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E] [PseudoMetricSpace E]
    (s : Affine.Simplex ℝ E d) : 0 ≤ s.maxEdgeLength := vertexMaxEdgeLength_nonneg s.points

/-- Every pairwise vertex distance of $s$ is at most `s.maxEdgeLength`. -/
theorem dist_points_le_maxEdgeLength {E : Type*} [AddCommGroup E] [Module ℝ E] [PseudoMetricSpace E]
    (s : Affine.Simplex ℝ E d) (i j : Fin (d + 1)) :
    dist (s.points i) (s.points j) ≤ s.maxEdgeLength := dist_le_vertexMaxEdgeLength s.points i j

/-- For $d \ge 1$, every $d$-simplex in a metric real vector space has positive `maxEdgeLength`. -/
theorem maxEdgeLength_pos [NeZero d] {E : Type*} [AddCommGroup E] [Module ℝ E] [MetricSpace E]
    (s : Affine.Simplex ℝ E d) : 0 < s.maxEdgeLength := by
  have hne : (0 : Fin (d + 1)) ≠ Fin.last d := fun h ↦ (NeZero.ne d) (congrArg Fin.val h).symm
  exact (dist_pos.mpr (s.independent.injective.ne hne)).trans_le
    (s.dist_points_le_maxEdgeLength 0 (Fin.last d))

/-- Pushing a real simplex forward along an injective affine map transforms $\Delta(s)$ by image. -/
@[simp, grind =] theorem map_closedSimplex {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (s : Affine.Simplex ℝ E d) (f : E →ᵃ[ℝ] F)
    (hf : Function.Injective f) : (s.map f hf).closedSimplex = f '' s.closedSimplex := by
  rw [closedSimplex_def, closedSimplex_def, Affine.Simplex.map_points, Set.range_comp,
    ← f.image_convexHull]

end SimplexMaxEdge

section SimplexNormedDiameter

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every pair of points $x, y \in \Delta(s)$ satisfies $d(x, y) \le L(s)$. -/
theorem dist_le_maxEdgeLength_of_mem_closedSimplex (s : Affine.Simplex ℝ E d) {x y : E}
    (hx : x ∈ s.closedSimplex) (hy : y ∈ s.closedSimplex) : dist x y ≤ s.maxEdgeLength := by
  have hball_pt : ∀ z : E, (∀ i, dist (s.points i) z ≤ s.maxEdgeLength) →
      ∀ w ∈ s.closedSimplex, dist w z ≤ s.maxEdgeLength := fun z hz w hw ↦ by
    have hsub : s.closedSimplex ⊆ Metric.closedBall z s.maxEdgeLength := by
      rw [s.closedSimplex_def]
      exact convexHull_min (by rintro _ ⟨i, rfl⟩; exact hz i) (convex_closedBall _ _)
    exact hsub hw
  exact hball_pt y (fun i ↦ by
    rw [dist_comm]; exact hball_pt (s.points i) (fun j ↦ s.dist_points_le_maxEdgeLength j i) y hy)
    x hx

/-- The metric diameter of $\Delta(s)$ equals its longest edge length $L(s)$. -/
@[simp, grind =] theorem diam_closedSimplex_eq_maxEdgeLength (s : Affine.Simplex ℝ E d) :
    Metric.diam s.closedSimplex = s.maxEdgeLength := by
  refine le_antisymm
    (Metric.diam_le_of_forall_dist_le s.maxEdgeLength_nonneg
      fun _ hx _ hy ↦ s.dist_le_maxEdgeLength_of_mem_closedSimplex hx hy) ?_
  obtain ⟨i, j, hij⟩ := exists_dist_eq_vertexMaxEdgeLength s.points
  rw [maxEdgeLength_def, ← hij]
  exact Metric.dist_le_diam_of_mem s.isCompact_closedSimplex.isBounded
    (s.point_mem_closedSimplex i) (s.point_mem_closedSimplex j)

/-- Sharp centroid distance bound: every $x \in \Delta(s)$ satisfies
$d(x, G(s)) \le \frac{d}{d + 1} L(s)$. -/
theorem dist_centroid_le_mul_maxEdgeLength (s : Affine.Simplex ℝ E d) {x : E}
    (hx : x ∈ s.closedSimplex) :
    dist x s.centroid ≤ ((d : ℝ) / (d + 1 : ℝ)) * s.maxEdgeLength := by
  have hsub : s.closedSimplex ⊆
      Metric.closedBall s.centroid (((d : ℝ) / (d + 1 : ℝ)) * s.maxEdgeLength) := by
    rw [s.closedSimplex_def]
    refine convexHull_min ?_ (convex_closedBall _ _)
    rintro _ ⟨i, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hd1 : (0 : ℝ) < d + 1 := by positivity
    have hdiff : s.points i - s.centroid =
        (d + 1 : ℝ)⁻¹ • ∑ j : Fin (d + 1), (s.points i - s.points j) := by
      rw [s.centroid_eq_smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_add,
        Nat.cast_one, inv_mul_cancel₀ hd1.ne', one_smul]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd1.le)]
    have hsum : ‖∑ j : Fin (d + 1), (s.points i - s.points j)‖ ≤ (d : ℝ) * s.maxEdgeLength := by
      refine (norm_sum_le _ _).trans ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, norm_zero, zero_add]
      exact (Finset.sum_le_sum (g := fun _ ↦ s.maxEdgeLength) fun j _ ↦ by
        rw [← dist_eq_norm]; exact s.dist_points_le_maxEdgeLength i j).trans_eq
          (by simp [Finset.card_erase_of_mem (Finset.mem_univ i)])
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hd1.le)).trans_eq (by ring)
  exact hsub hx

/-- Every point $x \in \Delta(s)$ satisfies $d(x, G(s)) \le L(s)$. -/
theorem dist_centroid_le_maxEdgeLength (s : Affine.Simplex ℝ E d) {x : E}
    (hx : x ∈ s.closedSimplex) : dist x s.centroid ≤ s.maxEdgeLength :=
  s.dist_le_maxEdgeLength_of_mem_closedSimplex hx s.centroid_mem_closedSimplex

/-- For $d \ge 1$, every point $x \in \Delta(s)$ satisfies $d(x, G(s)) < L(s)$. -/
theorem dist_centroid_lt_maxEdgeLength [NeZero d] (s : Affine.Simplex ℝ E d) {x : E}
    (hx : x ∈ s.closedSimplex) : dist x s.centroid < s.maxEdgeLength :=
  (s.dist_centroid_le_mul_maxEdgeLength hx).trans_lt <|
    mul_lt_of_lt_one_left s.maxEdgeLength_pos ((div_lt_one (by positivity)).mpr (by linarith))

/-- If $\Delta(s_1) \cap \Delta(s_2) \ne \emptyset$, then
$d(G(s_1), G(s_2)) \le L(s_1) + L(s_2)$. -/
theorem dist_centroid_le_add_maxEdgeLength_of_nonempty_inter {s₁ s₂ : Affine.Simplex ℝ E d}
    (hinter : (s₁.closedSimplex ∩ s₂.closedSimplex).Nonempty) :
    dist s₁.centroid s₂.centroid ≤ s₁.maxEdgeLength + s₂.maxEdgeLength := by
  obtain ⟨x, hx₁, hx₂⟩ := hinter
  exact (dist_triangle s₁.centroid x s₂.centroid).trans <| by
    rw [dist_comm s₁.centroid x]
    exact add_le_add (s₁.dist_centroid_le_maxEdgeLength hx₁) (s₂.dist_centroid_le_maxEdgeLength hx₂)

/-- For $d \ge 1$, if $\Delta(s_1) \cap \Delta(s_2) \ne \emptyset$, then
$d(G(s_1), G(s_2)) < L(s_1) + L(s_2)$. -/
theorem dist_centroid_lt_add_maxEdgeLength_of_nonempty_inter [NeZero d]
    {s₁ s₂ : Affine.Simplex ℝ E d} (hinter : (s₁.closedSimplex ∩ s₂.closedSimplex).Nonempty) :
    dist s₁.centroid s₂.centroid < s₁.maxEdgeLength + s₂.maxEdgeLength := by
  obtain ⟨x, hx₁, hx₂⟩ := hinter
  exact (dist_triangle s₁.centroid x s₂.centroid).trans_lt <| by
    rw [dist_comm s₁.centroid x]
    exact add_lt_add (s₁.dist_centroid_lt_maxEdgeLength hx₁) (s₂.dist_centroid_lt_maxEdgeLength hx₂)

/-- Mapping a simplex along an affine isometry preserves `maxEdgeLength`. -/
@[simp, grind =] theorem maxEdgeLength_map_isometry {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (s : Affine.Simplex ℝ E d) (e : E ≃ᵃⁱ[ℝ] F) :
    (s.map e.toAffineMap e.injective).maxEdgeLength = s.maxEdgeLength :=
  vertexMaxEdgeLength_comp_isometry e.isometry s.points

/-- Mapping a simplex along a nonzero homothety scales `maxEdgeLength` by $|c|$. -/
@[simp, grind =] theorem maxEdgeLength_map_homothety (s : Affine.Simplex ℝ E d) (x₀ : E) {c : ℝ}
    (hc : c ≠ 0) :
    (s.map (AffineMap.homothety x₀ c) (AffineMap.homothety_injective x₀ hc)).maxEdgeLength =
      |c| * s.maxEdgeLength := by
  have hpts : (s.map (AffineMap.homothety x₀ c) (AffineMap.homothety_injective x₀ hc)).points =
      fun i ↦ c • (s.points i + (-x₀)) + x₀ := by
    ext i; simp [AffineMap.homothety_apply, vadd_eq_add, vsub_eq_sub, sub_eq_add_neg]
  rw [maxEdgeLength_def, hpts, vertexMaxEdgeLength_add_const, vertexMaxEdgeLength_smul,
    vertexMaxEdgeLength_add_const, maxEdgeLength_def]

end SimplexNormedDiameter

end Affine.Simplex

/-! ### Insphere diameter and simplex aspect ratio -/

namespace Set

/-- The insphere diameter $\rho(S) = \sup\{\rho \in \mathbb{R} \mid \rho = 0 \lor (\rho > 0 \wedge
\exists c,\; B(c, \rho / 2) \subseteq S)\}$ of a subset $S$ of a pseudometric space. -/
noncomputable def insphereDiam {E : Type*} [PseudoMetricSpace E] (S : Set E) : ℝ :=
  sSup {ρ : ℝ | ρ = 0 ∨ (0 < ρ ∧ ∃ c : E, Metric.ball c (ρ / 2) ⊆ S)}

/-- Definitional unfolding of `Set.insphereDiam`. -/
theorem insphereDiam_def {E : Type*} [PseudoMetricSpace E] (S : Set E) :
    Set.insphereDiam S =
      sSup {ρ : ℝ | ρ = 0 ∨ (0 < ρ ∧ ∃ c : E, Metric.ball c (ρ / 2) ⊆ S)} := rfl

/-- The insphere diameter of any subset is nonnegative. -/
theorem insphereDiam_nonneg {E : Type*} [PseudoMetricSpace E] (S : Set E) :
    0 ≤ Set.insphereDiam S := by
  rw [insphereDiam_def]
  by_cases hbdd : BddAbove {ρ : ℝ | ρ = 0 ∨ (0 < ρ ∧ ∃ c : E, Metric.ball c (ρ / 2) ⊆ S)}
  · exact le_csSup hbdd (Or.inl rfl)
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Taking the topological interior leaves `Set.insphereDiam` unchanged. -/
@[simp, grind =] theorem insphereDiam_interior {E : Type*} [PseudoMetricSpace E] (S : Set E) :
    Set.insphereDiam (interior S) = Set.insphereDiam S := by
  rw [insphereDiam_def, insphereDiam_def]; congr 1; ext ρ
  simp only [mem_ofPred_eq, Metric.isOpen_ball.subset_interior_iff]

/-- Any surjective metric isometry preserves `Set.insphereDiam`. -/
@[simp, grind =] theorem insphereDiam_image_isometryEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) (S : Set X) :
    Set.insphereDiam (e '' S) = Set.insphereDiam S := by
  rw [insphereDiam_def, insphereDiam_def]; congr 1; ext ρ; simp only [mem_ofPred_eq]
  refine or_congr_right (and_congr_right fun _ ↦ ⟨?_, fun ⟨c, hc⟩ ↦
    ⟨e c, by rw [← e.image_ball]; exact Set.image_mono hc⟩⟩)
  rintro ⟨c, hc⟩; refine ⟨e.symm c, fun x hx ↦ ?_⟩
  obtain ⟨y, hyS, hy⟩ := hc (Metric.mem_ball.mpr (by
    simpa [e.apply_symm_apply] using (e.dist_eq x (e.symm c)).trans_lt (Metric.mem_ball.mp hx)))
  exact e.injective hy ▸ hyS

/-- Translating a set in a normed group preserves `Set.insphereDiam`. -/
theorem insphereDiam_image_add_right {E : Type*} [NormedAddCommGroup E] (S : Set E)
    (v : E) : Set.insphereDiam ((fun x ↦ x + v) '' S) = Set.insphereDiam S :=
  insphereDiam_image_isometryEquiv (IsometryEquiv.vaddConst v) S

section NormedInsphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma le_diam_of_mem_insphereDiam_set [Nontrivial E] {S : Set E}
    (hS : Bornology.IsBounded S) {ρ : ℝ}
    (hρ : ρ ∈ {r : ℝ | r = 0 ∨ (0 < r ∧ ∃ c : E, Metric.ball c (r / 2) ⊆ S)}) :
    ρ ≤ Metric.diam S := by
  rcases hρ with rfl | ⟨hρpos, c, hball⟩
  · exact Metric.diam_nonneg
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    let u : E := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := min (ρ / 4) (ε / 2)
    have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ1 : δ < ρ / 2 := (min_le_left _ _).trans_lt (by linarith)
    have hx : c + (ρ / 2 - δ) • u ∈ S := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
        Real.norm_of_nonneg (by linarith)]; linarith)
    have hy : c - (ρ / 2 - δ) • u ∈ S := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hu, mul_one,
        Real.norm_of_nonneg (by linarith)]; linarith)
    have hdist : dist (c + (ρ / 2 - δ) • u) (c - (ρ / 2 - δ) • u) = ρ - 2 * δ := by
      rw [dist_eq_norm, show c + (ρ / 2 - δ) • u - (c - (ρ / 2 - δ) • u) = (ρ - 2 * δ) • u by
          rw [show ρ - 2 * δ = (ρ / 2 - δ) + (ρ / 2 - δ) by ring, add_smul]; abel,
        norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith [Metric.dist_le_diam_of_mem hS hx hy, min_le_right (ρ / 4) (ε / 2)]

/-- For bounded $S$, the insphere-diameter candidate set is bounded above by $\mathrm{diam}(S)$. -/
theorem bddAbove_insphereDiam_set [Nontrivial E] {S : Set E} (hS : Bornology.IsBounded S) :
    BddAbove {ρ : ℝ | ρ = 0 ∨ (0 < ρ ∧ ∃ c : E, Metric.ball c (ρ / 2) ⊆ S)} :=
  ⟨Metric.diam S, fun _ hρ ↦ le_diam_of_mem_insphereDiam_set hS hρ⟩

/-- If $B(c, \rho / 2) \subseteq S$ ($\rho > 0$) for bounded $S$, then $\rho \le \rho(S)$. -/
theorem le_insphereDiam [Nontrivial E] {S : Set E} (hS : Bornology.IsBounded S) {ρ : ℝ}
    (hρ : 0 < ρ) {c : E} (hball : Metric.ball c (ρ / 2) ⊆ S) : ρ ≤ Set.insphereDiam S :=
  le_csSup (bddAbove_insphereDiam_set hS) (Or.inr ⟨hρ, c, hball⟩)

/-- For bounded $S$ in a nontrivial real normed space, $\rho(S) \le \mathrm{diam}(S)$. -/
theorem insphereDiam_le_diam [Nontrivial E] {S : Set E} (hS : Bornology.IsBounded S) :
    Set.insphereDiam S ≤ Metric.diam S :=
  csSup_le ⟨0, Or.inl rfl⟩ fun _ hρ ↦ le_diam_of_mem_insphereDiam_set hS hρ

/-- Monotonicity of `Set.insphereDiam` under inclusion into a bounded set. -/
theorem insphereDiam_mono [Nontrivial E] {S T : Set E} (hST : S ⊆ T) (hT : Bornology.IsBounded T) :
    Set.insphereDiam S ≤ Set.insphereDiam T :=
  csSup_le_csSup (bddAbove_insphereDiam_set hT) ⟨0, Or.inl rfl⟩ fun _ h ↦
    h.imp id fun ⟨hρ, c, hball⟩ ↦ ⟨hρ, c, hball.trans hST⟩

/-- Scaling a set by a nonzero scalar $c$ multiplies `Set.insphereDiam` by $|c|$. -/
@[simp] theorem insphereDiam_image_smul {c : ℝ} (hc : c ≠ 0) (S : Set E) :
    Set.insphereDiam ((fun x ↦ c • x) '' S) = |c| * Set.insphereDiam S := by
  have habs : 0 < |c| := abs_pos.mpr hc
  let A : Set ℝ := {ρ : ℝ | ρ = 0 ∨ (0 < ρ ∧ ∃ y : E, Metric.ball y (ρ / 2) ⊆ S)}
  let B : Set ℝ := {ρ : ℝ | ρ = 0 ∨ (0 < ρ ∧ ∃ y : E, Metric.ball y (ρ / 2) ⊆ (c • ·) '' S)}
  have hB : B = (|c| * ·) '' A := by
    ext ρ; constructor
    · rintro (rfl | ⟨hρ, y, hball⟩)
      · exact ⟨0, Or.inl rfl, mul_zero _⟩
      · refine ⟨ρ / |c|, Or.inr ⟨div_pos hρ habs, c⁻¹ • y, fun z hz ↦ ?_⟩,
          mul_div_cancel₀ ρ habs.ne'⟩
        obtain ⟨w, hwS, hw⟩ := hball (Metric.mem_ball.mpr (by
          rw [← smul_inv_smul₀ hc y, dist_smul₀, Real.norm_eq_abs]
          exact (mul_lt_mul_of_pos_left (Metric.mem_ball.mp hz) habs).trans_eq
            (by field_simp [habs.ne'])))
        exact smul_right_injective E hc hw ▸ hwS
    · rintro ⟨σ, rfl | ⟨hσ, y, hball⟩, rfl⟩
      · exact Or.inl (mul_zero _)
      · exact Or.inr ⟨mul_pos habs hσ, c • y, fun z hz ↦
          ⟨c⁻¹ • z, hball (Metric.mem_ball.mpr (by
            rw [← inv_smul_smul₀ hc y, dist_smul₀, Real.norm_eq_abs, abs_inv]
            exact (mul_lt_mul_of_pos_left (Metric.mem_ball.mp hz) (inv_pos.mpr habs)).trans_eq
              (by field_simp [habs.ne']))), smul_inv_smul₀ hc z⟩⟩
  change sSup B = |c| * sSup A
  rw [hB]; simpa [← Set.image_smul, smul_eq_mul] using Real.sSup_smul_of_nonneg habs.le A

end NormedInsphere

end Set

namespace Affine.Simplex

section InsphereAndAspectRatio

variable {d : ℕ}

/-- The insphere diameter $\rho(s) = \mathrm{insphereDiam}(\Delta(s))$ of a Euclidean
$d$-simplex. -/
noncomputable def insphereDiam (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : ℝ :=
  Set.insphereDiam s.closedSimplex

/-- Definitional unfolding of `Affine.Simplex.insphereDiam`. -/
theorem insphereDiam_def (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    s.insphereDiam = Set.insphereDiam s.closedSimplex := rfl

/-- The insphere diameter of any Euclidean $d$-simplex is nonnegative. -/
theorem insphereDiam_nonneg (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    0 ≤ s.insphereDiam := Set.insphereDiam_nonneg s.closedSimplex

/-- The aspect ratio $\mathrm{AR}(s) = L(s) / \rho(s)$ of a Euclidean $d$-simplex. -/
noncomputable def aspectRatio (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : ℝ :=
  s.maxEdgeLength / s.insphereDiam

/-- Definitional unfolding of `Affine.Simplex.aspectRatio`. -/
theorem aspectRatio_def (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    s.aspectRatio = s.maxEdgeLength / s.insphereDiam := rfl

private lemma nontrivial_euclideanSpace_fin [NeZero d] : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ), 0, fun h ↦ by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, NeZero.pos d⟩) h⟩⟩

/-- Every Euclidean $d$-simplex ($d \ge 1$) has strictly positive insphere diameter. -/
theorem insphereDiam_pos [NeZero d] (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    0 < s.insphereDiam := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin
  obtain ⟨r, hr, hball⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp s.centroid_mem_openSimplex)
  exact (by linarith : (0 : ℝ) < 2 * r).trans_le (Set.le_insphereDiam
    s.isCompact_closedSimplex.isBounded (by linarith)
    (by simpa [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] using hball))

/-- For $d \ge 1$, the insphere diameter satisfies $\rho(s) \le L(s)$. -/
theorem insphereDiam_le_maxEdgeLength [NeZero d]
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : s.insphereDiam ≤ s.maxEdgeLength := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin
  rw [insphereDiam_def, ← s.diam_closedSimplex_eq_maxEdgeLength]
  exact Set.insphereDiam_le_diam s.isCompact_closedSimplex.isBounded

/-- Compactness attainment of a maximal open inball: for $d \ge 1$, there exists
$c \in \Delta(s)$ such that $B(c, \rho(s) / 2) \subseteq \Delta^\circ(s)$. -/
theorem exists_ball_subset_openSimplex_insphereDiam [NeZero d]
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    ∃ c ∈ s.closedSimplex, Metric.ball c (s.insphereDiam / 2) ⊆ s.openSimplex := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin
  set ρ := s.insphereDiam
  have hρ : 0 < ρ := s.insphereDiam_pos
  let A : Set ℝ := {r : ℝ | r = 0 ∨ (0 < r ∧ ∃ c : EuclideanSpace ℝ (Fin d),
    Metric.ball c (r / 2) ⊆ s.closedSimplex)}
  have hρ_eq : ρ = sSup A := rfl
  have hbdd : BddAbove A := Set.bddAbove_insphereDiam_set s.isCompact_closedSimplex.isBounded
  choose r hrA hr_gt using fun n : ℕ ↦
    exists_lt_of_lt_csSup (s := A) (b := ρ - ρ / (n + 2 : ℝ)) ⟨0, Or.inl rfl⟩
      (by linarith [div_pos hρ (by positivity : (0 : ℝ) < n + 2), hρ_eq])
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by
    linarith [div_lt_self hρ (by norm_cast; omega : (1 : ℝ) < n + 2), hr_gt n]
  choose c hc_ball using fun n ↦ ((hrA n).resolve_left (hr_pos n).ne').2
  obtain ⟨c₀, hc₀_mem, φ, hφ_mono, hφ_tendsto⟩ :=
    s.isCompact_closedSimplex.tendsto_subseq fun n ↦
      hc_ball n (Metric.mem_ball_self (half_pos (hr_pos n)))
  have hr_tendsto : Tendsto (fun n ↦ r (φ n)) atTop (𝓝 ρ) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n ↦ ρ - ρ / (φ n + 2 : ℝ))
      (h := fun _ ↦ ρ) (by
        simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := ρ)).div_atTop
          ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add
            (tendsto_const_nhds (x := (2 : ℝ))))))
      tendsto_const_nhds (fun n ↦ (hr_gt (φ n)).le) (fun n ↦ hρ_eq ▸ le_csSup hbdd (hrA (φ n)))
  refine ⟨c₀, hc₀_mem, Metric.isOpen_ball.subset_interior_iff.mpr fun x hx ↦ ?_⟩
  set δ := ρ / 2 - dist x c₀
  have hδ : 0 < δ := sub_pos.mpr (Metric.mem_ball.mp hx)
  obtain ⟨n, hn₁, hn₂⟩ :=
    ((Metric.tendsto_nhds.mp hφ_tendsto (δ / 2) (half_pos hδ)).and
      ((hr_tendsto.div_const 2).eventually
        (Ioi_mem_nhds (show ρ / 2 - δ / 2 < ρ / 2 by linarith)))).exists
  exact hc_ball (φ n) (Metric.mem_ball.mpr <|
    (dist_triangle x c₀ (c (φ n))).trans_lt
      (by linarith [show dist c₀ (c (φ n)) < δ / 2 from dist_comm (c (φ n)) c₀ ▸ hn₁,
        show dist x c₀ = ρ / 2 - δ by dsimp [δ]; ring]))

/-- For $d \ge 1$, every Euclidean $d$-simplex has aspect ratio at least $1$. -/
theorem one_le_aspectRatio [NeZero d] (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    1 ≤ s.aspectRatio := by
  rw [aspectRatio_def, one_le_div s.insphereDiam_pos]; exact s.insphereDiam_le_maxEdgeLength

/-- If $\mathrm{AR}(s) \le C$ with $C > 0$, then $L(s) / C \le \rho(s)$. -/
theorem div_aspectRatio_le_insphereDiam [NeZero d]
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {C : ℝ}
    (hAR : s.aspectRatio ≤ C) (hC : 0 < C) : s.maxEdgeLength / C ≤ s.insphereDiam := by
  rw [aspectRatio_def, div_le_iff₀ s.insphereDiam_pos] at hAR; rw [div_le_iff₀ hC]; linarith

/-- Affine isometries of $\mathbb{R}^d$ preserve `Affine.Simplex.insphereDiam`. -/
@[simp, grind =] theorem insphereDiam_map_isometry
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (s.map e.toAffineMap e.injective).insphereDiam = s.insphereDiam := by
  rw [insphereDiam_def, map_closedSimplex s e.toAffineMap e.injective, insphereDiam_def]
  exact Set.insphereDiam_image_isometryEquiv e.toIsometryEquiv s.closedSimplex

/-- Affine isometries of $\mathbb{R}^d$ preserve `Affine.Simplex.aspectRatio`. -/
@[simp, grind =] theorem aspectRatio_map_isometry
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (s.map e.toAffineMap e.injective).aspectRatio = s.aspectRatio := by
  rw [aspectRatio_def, maxEdgeLength_map_isometry, insphereDiam_map_isometry, aspectRatio_def]

/-- Nonzero homotheties scale `Affine.Simplex.insphereDiam` by $|c|$. -/
@[simp, grind =] theorem insphereDiam_map_homothety
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (x₀ : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : c ≠ 0) :
    (s.map (AffineMap.homothety x₀ c) (AffineMap.homothety_injective x₀ hc)).insphereDiam =
      |c| * s.insphereDiam := by
  rw [insphereDiam_def, map_closedSimplex, insphereDiam_def]
  have himg : (AffineMap.homothety x₀ c) '' s.closedSimplex =
      (fun y ↦ y + x₀) '' ((fun y ↦ c • y) '' ((fun y ↦ y + (-x₀)) '' s.closedSimplex)) := by
    ext z; simp only [mem_image, AffineMap.homothety_apply, vadd_eq_add, vsub_eq_sub]
    exact ⟨fun ⟨w, hw, h⟩ ↦ ⟨c • (w + -x₀), ⟨w + -x₀, ⟨w, hw, rfl⟩, rfl⟩, by
        simpa [sub_eq_add_neg] using h⟩,
      fun ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, h⟩ ↦ ⟨w, hw, by simpa [sub_eq_add_neg] using h⟩⟩
  rw [himg, Set.insphereDiam_image_add_right, Set.insphereDiam_image_smul hc,
    Set.insphereDiam_image_add_right]

/-- Nonzero homotheties preserve `Affine.Simplex.aspectRatio`. -/
@[simp, grind =] theorem aspectRatio_map_homothety
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (x₀ : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : c ≠ 0) :
    (s.map (AffineMap.homothety x₀ c) (AffineMap.homothety_injective x₀ hc)).aspectRatio =
      s.aspectRatio := by
  rw [aspectRatio_def, maxEdgeLength_map_homothety s x₀ hc,
    insphereDiam_map_homothety s x₀ hc, mul_div_mul_left _ _ (abs_pos.mpr hc).ne', aspectRatio_def]

end InsphereAndAspectRatio

end Affine.Simplex

/-! ### Volume and ball-packing cardinality bounds -/

section BallPacking

/-- **General disjoint ball-packing cardinality bound in $\mathbb{R}^d$**: if pairwise disjoint
sets $U_i \subseteq \overline{B}(x_0, R)$ ($R \ge 0$) each contain an open ball $B(c_i, r)$ of
radius $r > 0$, then $|A| \le (R / r)^d$. -/
theorem EuclideanSpace.card_le_pow_of_pairwise_disjoint_balls {d : ℕ} [NeZero d] {ι : Type*}
    (A : Finset ι) (U : ι → Set (EuclideanSpace ℝ (Fin d)))
    (c : ι → EuclideanSpace ℝ (Fin d)) (x₀ : EuclideanSpace ℝ (Fin d)) {r R : ℝ}
    (hr : 0 < r) (hR : 0 ≤ R) (hdisj : (A : Set ι).PairwiseDisjoint U)
    (hball : ∀ i ∈ A, Metric.ball (c i) r ⊆ U i)
    (hsub : ∀ i ∈ A, U i ⊆ Metric.closedBall x₀ R) : (A.card : ℝ) ≤ (R / r) ^ d := by
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  have hvol_le : ∑ i ∈ A, volume (Metric.ball (c i) r) ≤ volume (Metric.closedBall x₀ R) := by
    rw [← MeasureTheory.measure_biUnion_finset
      (fun i hi j hj hij ↦ (hdisj hi hj hij).mono (hball i hi) (hball j hj))
      (fun _ _ ↦ measurableSet_ball)]
    exact measure_mono (Set.iUnion₂_subset fun i hi ↦ (hball i hi).trans (hsub i hi))
  set ω : ℝ := Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  have hω_pos : 0 < ω := div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d)
    (Real.Gamma_pos_of_pos (by positivity))
  have hbv : ∀ i : ι, volume (Metric.ball (c i) r) = ENNReal.ofReal (r ^ d) * ENNReal.ofReal ω :=
    fun i ↦ by rw [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_pow hr.le]
  have hcv : volume (Metric.closedBall x₀ R) = ENNReal.ofReal (R ^ d) * ENNReal.ofReal ω := by
    rw [EuclideanSpace.volume_closedBall, Fintype.card_fin, ENNReal.ofReal_pow hR]
  simp_rw [hbv] at hvol_le
  rw [Finset.sum_const, nsmul_eq_mul, hcv, ← mul_assoc, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr.le d)),
    ← ENNReal.ofReal_mul (pow_nonneg hR d)] at hvol_le
  rw [div_pow, le_div_iff₀ (pow_pos hr d)]
  exact le_of_mul_le_mul_right
    ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg hR d) hω_pos.le)).mp hvol_le) hω_pos

namespace Affine.Simplex

/-- If $B(c, \rho(s) / 2) \subseteq \Delta^\circ(s)$, then its volume is at most
$\mathrm{vol}(\Delta^\circ(s))$. -/
theorem volume_ball_le_volume_openSimplex {d : ℕ}
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {c : EuclideanSpace ℝ (Fin d)}
    (hball : Metric.ball c (s.insphereDiam / 2) ⊆ s.openSimplex) :
    volume (Metric.ball c (s.insphereDiam / 2)) ≤ volume s.openSimplex := measure_mono hball

/-- For $d \ge 1$, every Euclidean $d$-simplex contains a maximal open inball whose volume is at
most $\mathrm{vol}(\Delta^\circ(s))$. -/
theorem exists_volume_ball_le_volume_openSimplex {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    ∃ c ∈ s.closedSimplex, volume (Metric.ball c (s.insphereDiam / 2)) ≤ volume s.openSimplex := by
  obtain ⟨c, hc, hball⟩ := s.exists_ball_subset_openSimplex_insphereDiam
  exact ⟨c, hc, volume_ball_le_volume_openSimplex hball⟩

/-- **Disjoint simplex packing in a ball**: if pairwise open-disjoint Euclidean $d$-simplices
($d \ge 1$) lie in $\overline{B}(x_0, R)$ ($R \ge 0$) with $\rho(s_i) \ge \rho_{\min} > 0$, then
$|A| \le (2 R / \rho_{\min})^d$. -/
theorem card_disjoint_simplices_in_ball_le {d : ℕ} [NeZero d] {ι : Type*}
    (A : Finset ι) (s : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (x₀ : EuclideanSpace ℝ (Fin d)) {ρ_min R : ℝ} (hρ : 0 < ρ_min) (hR : 0 ≤ R)
    (hdisj : (A : Set ι).PairwiseDisjoint (fun i ↦ (s i).openSimplex))
    (hinsph : ∀ i ∈ A, ρ_min ≤ (s i).insphereDiam)
    (hsub : ∀ i ∈ A, (s i).closedSimplex ⊆ Metric.closedBall x₀ R) :
    (A.card : ℝ) ≤ (2 * R / ρ_min) ^ d := by
  choose c _ hc_ball using fun i ↦ (s i).exists_ball_subset_openSimplex_insphereDiam
  have hle := EuclideanSpace.card_le_pow_of_pairwise_disjoint_balls A
    (fun i ↦ (s i).openSimplex) c x₀ (half_pos hρ) hR hdisj
    (fun i hi ↦ (Metric.ball_subset_ball (by linarith [hinsph i hi])).trans (hc_ball i))
    (fun i hi ↦ (s i).openSimplex_subset_closedSimplex.trans (hsub i hi))
  rwa [show R / (ρ_min / 2) = 2 * R / ρ_min by ring] at hle

/-- **Scale-independent vertex-star cardinality bound**: if pairwise open-disjoint Euclidean
$d$-simplices ($d \ge 1$) share a point $v \in \Delta(s_i)$ and satisfy
$\mathrm{AR}(s_i) \le C_{\mathrm{AR}}$ ($C_{\mathrm{AR}} > 0$), then
$|A| \le (2 C_{\mathrm{AR}})^d$. -/
theorem card_vertexStar_le_pow_aspectRatio {d : ℕ} [NeZero d] {ι : Type*}
    (A : Finset ι) (s : ι → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (v : EuclideanSpace ℝ (Fin d)) {C_AR : ℝ} (hC : 0 < C_AR)
    (hdisj : (A : Set ι).PairwiseDisjoint (fun i ↦ (s i).openSimplex))
    (hv : ∀ i ∈ A, v ∈ (s i).closedSimplex) (har : ∀ i ∈ A, (s i).aspectRatio ≤ C_AR) :
    (A.card : ℝ) ≤ (2 * C_AR) ^ d := by
  let L : ι → ℝ := fun i ↦ (s i).maxEdgeLength
  have hL : ∀ i, 0 < L i := fun i ↦ (s i).maxEdgeLength_pos
  let φ : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun i x ↦ v + (L i)⁻¹ • (x - v)
  let U : ι → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ φ i '' (s i).openSimplex
  choose c _ hc_ball using fun i ↦ (s i).exists_ball_subset_openSimplex_insphereDiam
  have hcone : ∀ {i j : ι} {xi xj : EuclideanSpace ℝ (Fin d)},
      j ∈ A → L i ≤ L j → xj ∈ (s j).openSimplex →
      (L i)⁻¹ • (xi - v) = (L j)⁻¹ • (xj - v) → xi ∈ (s j).openSimplex := by
    intro i j xi xj hj hle hxj hvec
    have hstep : xi - v = (L i / L j) • (xj - v) := by
      rw [← one_smul ℝ (xi - v), ← mul_inv_cancel₀ (hL i).ne', mul_smul, hvec, smul_smul,
        div_eq_mul_inv]
    have hxi_eq : xi = (1 - L i / L j) • v + (L i / L j) • xj := by
      rw [smul_sub] at hstep; rw [sub_smul, one_smul]
      calc xi = v + (xi - v) := by abel
        _ = v + ((L i / L j) • xj - (L i / L j) • v) := by rw [hstep]
        _ = v - (L i / L j) • v + (L i / L j) • xj := by abel
    exact hxi_eq ▸ (s j).combo_mem_openSimplex_of_mem_closedSimplex (hv j hj) hxj
      (div_pos (hL i) (hL j)) ((div_le_one (hL j)).mpr hle)
  have hU_disj : (A : Set ι).PairwiseDisjoint U := fun i hi j hj hij ↦
    Set.disjoint_left.mpr fun _ ⟨xi, hxi, hzi⟩ ⟨xj, hxj, hzj⟩ ↦ by
      have hvec : (L i)⁻¹ • (xi - v) = (L j)⁻¹ • (xj - v) := add_left_cancel (hzi.trans hzj.symm)
      rcases le_total (L i) (L j) with hle | hle
      · exact Set.disjoint_left.mp (hdisj hi hj hij) hxi (hcone hj hle hxj hvec)
      · exact Set.disjoint_left.mp (hdisj hi hj hij) (hcone hi hle hxi hvec.symm) hxj
  have hU_ball : ∀ i ∈ A, Metric.ball (φ i (c i)) (2 * C_AR)⁻¹ ⊆ U i := fun i hi y hy ↦
    ⟨v + L i • (y - v), hc_ball i (Metric.mem_ball.mpr <| by
      rw [dist_eq_norm, show v + L i • (y - v) - c i = L i • (y - φ i (c i)) by
          dsimp [φ]; rw [smul_sub, smul_sub, smul_add, smul_smul, mul_inv_cancel₀ (hL i).ne',
            one_smul]; abel,
        norm_smul, Real.norm_of_nonneg (hL i).le]
      have hlt := mul_lt_mul_of_pos_left (Metric.mem_ball.mp hy) (hL i)
      rw [dist_eq_norm] at hlt
      linarith [div_aspectRatio_le_insphereDiam (har i hi) hC,
        show L i * (2 * C_AR)⁻¹ = (L i / C_AR) / 2 by ring]),
    by dsimp [φ]; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hL i).ne', one_smul,
        add_sub_cancel]⟩
  have hU_sub : ∀ i ∈ A, U i ⊆ Metric.closedBall v 1 := fun i hi _ ⟨x, hx, h⟩ ↦ h ▸ by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hL i).le), ← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left ((s i).dist_le_maxEdgeLength_of_mem_closedSimplex
      ((s i).openSimplex_subset_closedSimplex hx) (hv i hi))
      (inv_nonneg.mpr (hL i).le)).trans_eq (inv_mul_cancel₀ (hL i).ne')
  simpa using EuclideanSpace.card_le_pow_of_pairwise_disjoint_balls A U (fun i ↦ φ i (c i)) v
    (inv_pos.mpr (by positivity)) zero_le_one hU_disj hU_ball hU_sub

end Affine.Simplex

end BallPacking

/-! ### Simplex closest-point projection and orientation sign -/

namespace Affine.Simplex

section ClosestPointDef

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [PseudoMetricSpace E] {d : ℕ}

/-- The closest-point projection $\pi_{\Delta(s)} \colon E \to E$ onto $\Delta(s)$. -/
noncomputable def closestPoint (s : Affine.Simplex ℝ E d) (x : E) : E :=
  Metric.nearestPointProj s.closedSimplex x

/-- Definitional unfolding of `Affine.Simplex.closestPoint`. -/
theorem closestPoint_def (s : Affine.Simplex ℝ E d) (x : E) :
    s.closestPoint x = Metric.nearestPointProj s.closedSimplex x := rfl

end ClosestPointDef

section ClosestPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {d : ℕ}

/-- Every point $x \in E$ has a unique nearest point in $\Delta(s)$. -/
theorem mem_unpSet_closedSimplex (s : Affine.Simplex ℝ E d) (x : E) :
    x ∈ Metric.unpSet s.closedSimplex := by
  rw [Metric.unpSet_eq_univ_of_isClosed_convex s.closedSimplex_nonempty
    s.isClosed_closedSimplex s.convex_closedSimplex]; exact Set.mem_univ x

/-- The closest point `s.closestPoint x` always belongs to $\Delta(s)$. -/
theorem closestPoint_mem (s : Affine.Simplex ℝ E d) (x : E) :
    s.closestPoint x ∈ s.closedSimplex :=
  Metric.nearestPointProj_mem_of_mem_unpSet (s.mem_unpSet_closedSimplex x)

/-- The distance from $x$ to `s.closestPoint x` equals `Metric.infDist x s.closedSimplex`. -/
@[simp, grind =] theorem dist_closestPoint (s : Affine.Simplex ℝ E d) (x : E) :
    dist x (s.closestPoint x) = Metric.infDist x s.closedSimplex :=
  Metric.dist_nearestPointProj_of_mem_unpSet (s.mem_unpSet_closedSimplex x)

/-- `s.closestPoint x` minimizes distance to $x$ over all points of $\Delta(s)$. -/
theorem dist_closestPoint_le (s : Affine.Simplex ℝ E d) (x : E) {y : E}
    (hy : y ∈ s.closedSimplex) : dist x (s.closestPoint x) ≤ dist x y := by
  obtain ⟨p, hp, -⟩ := Metric.hasUniqueNearestPoint_iff.mp
    (Metric.mem_unpSet_iff.mp (s.mem_unpSet_closedSimplex x))
  exact (Metric.mem_metricProjSet_iff.mp (Metric.nearestPointProj_mem_metricProjSet ⟨p, hp⟩)).2 y hy

/-- Any minimizer $p \in \Delta(s)$ of $d(x, \cdot)$ on $\Delta(s)$ equals `s.closestPoint x`. -/
theorem eq_closestPoint_of_dist_le (s : Affine.Simplex ℝ E d) {x p : E}
    (hp : p ∈ s.closedSimplex) (hmin : ∀ y ∈ s.closedSimplex, dist x p ≤ dist x y) :
    p = s.closestPoint x :=
  Metric.eq_nearestPointProj_of_mem_unpSet (s.mem_unpSet_closedSimplex x)
    (Metric.mem_metricProjSet_iff.mpr ⟨hp, hmin⟩)

/-- Every point $x \in \Delta(s)$ is fixed by `Affine.Simplex.closestPoint`. -/
theorem closestPoint_eq_self_of_mem (s : Affine.Simplex ℝ E d) {x : E}
    (hx : x ∈ s.closedSimplex) : s.closestPoint x = x :=
  (s.eq_closestPoint_of_dist_le hx fun _ _ ↦ by simp).symm

/-- In a proper complete real inner product space, `Affine.Simplex.closestPoint` is continuous. -/
theorem continuous_closestPoint [ProperSpace E] (s : Affine.Simplex ℝ E d) :
    Continuous s.closestPoint :=
  continuous_iff_continuousAt.mpr fun x ↦
    Metric.continuousAt_nearestPointProj s.closedSimplex_nonempty s.isClosed_closedSimplex
      (s.mem_unpSet_closedSimplex x)

/-- If $x \notin \Delta(s)$, then `s.closestPoint x` lies on the frontier $\partial \Delta(s)$. -/
theorem closestPoint_mem_frontier_of_notMem (s : Affine.Simplex ℝ E d) {x : E}
    (hx : x ∉ s.closedSimplex) : s.closestPoint x ∈ frontier s.closedSimplex := by
  refine ⟨subset_closure (s.closestPoint_mem x), fun hint ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  set p := s.closestPoint x
  have hnorm : 0 < ‖x - p‖ := norm_sub_pos_iff.mpr fun h ↦ hx (h ▸ s.closestPoint_mem x)
  let t : ℝ := min (1 / 2) (r / (2 * ‖x - p‖))
  have ht0 : 0 < t := lt_min (by positivity) (div_pos hr (by positivity))
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hq : p + t • (x - p) ∈ s.closedSimplex := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm.le).trans_lt <|
      (show r / (2 * ‖x - p‖) * ‖x - p‖ = r / 2 by field_simp [hnorm.ne']) ▸ half_lt_self hr)
  exact (show dist x (p + t • (x - p)) < dist x p by
    rw [dist_eq_norm, dist_eq_norm,
      show x - (p + t • (x - p)) = (1 - t) • (x - p) by rw [sub_smul, one_smul]; abel,
      norm_smul, Real.norm_of_nonneg (by linarith)]
    exact mul_lt_of_lt_one_left hnorm (by linarith)).not_ge (s.dist_closestPoint_le x hq)

end ClosestPoint

section Orientation

variable {d : ℕ}

/-- The orientation determinant $\det(L_s) \in \mathbb{R}$ of a Euclidean $d$-simplex $s$. -/
noncomputable def orientationDet (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : ℝ :=
  LinearMap.det s.coordLinear

/-- Definitional unfolding of `Affine.Simplex.orientationDet`. -/
theorem orientationDet_def (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    s.orientationDet = LinearMap.det s.coordLinear := rfl

/-- Every Euclidean $d$-simplex in $\mathbb{R}^d$ has nonzero orientation determinant. -/
theorem orientationDet_ne_zero (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    s.orientationDet ≠ 0 := by
  let e := LinearEquiv.ofBijective s.coordLinear s.coordLinear_bijective
  exact (show IsUnit (LinearMap.det (e : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin d))) by rw [← LinearEquiv.coe_det]; exact Units.isUnit _).ne_zero

/-- A Euclidean $d$-simplex is positively oriented if its orientation determinant is positive. -/
def IsPositivelyOriented (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : Prop :=
  0 < s.orientationDet

/-- Definitional unfolding of `Affine.Simplex.IsPositivelyOriented`. -/
theorem isPositivelyOriented_def (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    s.IsPositivelyOriented = (0 < s.orientationDet) := rfl

@[simp, grind =] theorem isPositivelyOriented_iff
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    s.IsPositivelyOriented ↔ 0 < s.orientationDet := Iff.rfl

/-- A Euclidean $d$-simplex fails to be positively oriented iff its determinant is negative. -/
theorem not_isPositivelyOriented_iff (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    ¬ s.IsPositivelyOriented ↔ s.orientationDet < 0 := by
  rw [isPositivelyOriented_iff, not_lt]
  exact ⟨fun h ↦ lt_of_le_of_ne h s.orientationDet_ne_zero, le_of_lt⟩

/-- The canonical Euclidean $d$-simplex has orientation determinant $1$. -/
@[simp, grind =] theorem orientationDet_stdEuclideanSimplex (d : ℕ) :
    (stdEuclideanSimplex d).orientationDet = 1 := by
  have hid : (stdEuclideanSimplex d).coordLinear = LinearMap.id := by
    ext α j
    simpa [coordMap_eq_add_coordLinear] using
      congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) (stdEuclideanSimplex_coordMap_apply α)
  rw [orientationDet_def, hid, LinearMap.det_id]

/-- For every $d \in \mathbb{N}$, the canonical Euclidean $d$-simplex is positively oriented. -/
theorem isPositivelyOriented_stdEuclideanSimplex (d : ℕ) :
    (stdEuclideanSimplex d).IsPositivelyOriented := by
  rw [isPositivelyOriented_iff, orientationDet_stdEuclideanSimplex]; exact zero_lt_one

end Orientation

/-! ### Two-dimensional concrete witnesses -/

section PlanarWitnesses

/-- The canonical Euclidean $2$-simplex in $\mathbb{R}^2$ has longest edge length $\sqrt{2}$. -/
@[simp, grind =] theorem stdEuclideanSimplex_two_maxEdgeLength :
    (stdEuclideanSimplex 2).maxEdgeLength = Real.sqrt 2 := by
  have h12 : dist ((stdEuclideanSimplex 2).points 1) ((stdEuclideanSimplex 2).points 2) =
      Real.sqrt 2 := by
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
      stdEuclideanSimplex_points_succ, stdEuclideanSimplex_points_succ, dist_eq_norm,
      EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte, Fin.zero_ne_one,
      one_ne_zero, sub_zero, zero_sub, norm_one, norm_neg]; norm_num
  have h01 : dist ((stdEuclideanSimplex 2).points 0) ((stdEuclideanSimplex 2).points 1) = 1 := by
    change dist (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 (1 : ℝ)) = 1
    simp [dist_eq_norm]
  have h02 : dist ((stdEuclideanSimplex 2).points 0) ((stdEuclideanSimplex 2).points 2) = 1 := by
    change dist (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 1 (1 : ℝ)) = 1
    simp [dist_eq_norm]
  have h1le : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  refine le_antisymm ?_ (h12 ▸ (stdEuclideanSimplex 2).dist_points_le_maxEdgeLength 1 2)
  rw [maxEdgeLength_def, vertexMaxEdgeLength_le_iff]
  intro i j; fin_cases i <;> fin_cases j <;> dsimp only
  all_goals first
    | (simp; done)
    | exact h01.trans_le h1le
    | exact h02.trans_le h1le
    | exact h12.le
    | (rw [dist_comm]; first | exact h01.trans_le h1le | exact h02.trans_le h1le | exact h12.le)

/-- The canonical Euclidean $2$-simplex has strictly positive insphere diameter. -/
theorem stdEuclideanSimplex_two_insphereDiam_pos :
    0 < (stdEuclideanSimplex 2).insphereDiam := (stdEuclideanSimplex 2).insphereDiam_pos

/-- The canonical Euclidean $2$-simplex has aspect ratio at least $1$. -/
theorem one_le_aspectRatio_stdEuclideanSimplex_two :
    1 ≤ (stdEuclideanSimplex 2).aspectRatio := (stdEuclideanSimplex 2).one_le_aspectRatio

/-- Vertices $(0, (-1, 0), (0, 1))$ in $\mathbb{R}^2$ of a reflected standard $2$-simplex. -/
noncomputable def reflectedStdVerticesTwo : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  Fin.cases 0 (Fin.cases (EuclideanSpace.single 0 (-1 : ℝ))
    (fun _ ↦ EuclideanSpace.single 1 (1 : ℝ)))

/-- Definitional unfolding of `Affine.Simplex.reflectedStdVerticesTwo`. -/
theorem reflectedStdVerticesTwo_def :
    reflectedStdVerticesTwo =
      Fin.cases 0 (Fin.cases (EuclideanSpace.single 0 (-1 : ℝ))
        (fun _ ↦ EuclideanSpace.single 1 (1 : ℝ))) := rfl

@[simp, grind =] theorem reflectedStdVerticesTwo_zero : reflectedStdVerticesTwo 0 = 0 := rfl

@[simp, grind =] theorem reflectedStdVerticesTwo_one :
    reflectedStdVerticesTwo 1 = EuclideanSpace.single 0 (-1 : ℝ) := rfl

@[simp, grind =] theorem reflectedStdVerticesTwo_two :
    reflectedStdVerticesTwo 2 = EuclideanSpace.single 1 (1 : ℝ) := rfl

/-- Linear independence of the edge vectors of `reflectedStdVerticesTwo`. -/
theorem linearIndependent_reflectedStdVerticesTwo :
    LinearIndependent ℝ
      (fun i : Fin 2 ↦ reflectedStdVerticesTwo i.succ - reflectedStdVerticesTwo 0) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
  have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
  have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
  simp only [Fin.sum_univ_two, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
    smul_eq_mul, reflectedStdVerticesTwo_zero, sub_zero, show (0 : Fin 2).succ = 1 from rfl,
    show (1 : Fin 2).succ = 2 from rfl, reflectedStdVerticesTwo_one, reflectedStdVerticesTwo_two,
    PiLp.single_apply, ↓reduceIte, Fin.zero_ne_one, one_ne_zero] at hc0 hc1
  fin_cases i
  · exact show g 0 = 0 by linarith
  · exact show g 1 = 0 by linarith

/-- The reflected standard $2$-simplex in $\mathbb{R}^2$ with vertices $(0, 0)$, $(-1, 0)$, and
$(0, 1)$. -/
noncomputable def reflectedStdSimplexTwo : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 :=
  ofLinearIndependentSubZero reflectedStdVerticesTwo linearIndependent_reflectedStdVerticesTwo

/-- Definitional unfolding of `Affine.Simplex.reflectedStdSimplexTwo`. -/
theorem reflectedStdSimplexTwo_def :
    reflectedStdSimplexTwo =
      ofLinearIndependentSubZero reflectedStdVerticesTwo
        linearIndependent_reflectedStdVerticesTwo := rfl

/-- The reflected standard $2$-simplex has orientation determinant $-1$. -/
@[simp, grind =] theorem orientationDet_reflectedStdSimplexTwo :
    reflectedStdSimplexTwo.orientationDet = -1 := by
  rw [orientationDet_def]
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp [b, LinearMap.toMatrix_apply, reflectedStdSimplexTwo_def, coordLinear_apply,
    show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl]

/-- The reflected standard $2$-simplex is not positively oriented. -/
theorem not_isPositivelyOriented_reflectedStdSimplexTwo :
    ¬ reflectedStdSimplexTwo.IsPositivelyOriented := by
  rw [not_isPositivelyOriented_iff, orientationDet_reflectedStdSimplexTwo]; norm_num

/-- Non-vacuity and non-tautology witness on $\mathbb{R}^2$: there exist both a positively oriented
and a negatively oriented $2$-simplex. -/
theorem exists_isPositivelyOriented_and_not_two :
    (∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2, s.IsPositivelyOriented) ∧
    (∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2, ¬ s.IsPositivelyOriented) :=
  ⟨⟨stdEuclideanSimplex 2, isPositivelyOriented_stdEuclideanSimplex 2⟩,
   ⟨reflectedStdSimplexTwo, not_isPositivelyOriented_reflectedStdSimplexTwo⟩⟩

end PlanarWitnesses

end Affine.Simplex
