module

public import PaperLib.Geometry.Convex.MixedVolume.CauchyProjection
public import PaperLib.Geometry.Convex.ProjectionBody
public import PaperLib.NumberTheory.GeometryOfNumbers.MahlerTransference

import PaperLib.Geometry.Convex.MixedVolume.SurfaceAreaMeasure
import PaperLib.Geometry.Convex.PolarSection

/-!
# Origin-Symmetric Zonotopes, Zonoids, and Projection Bodies

This module develops origin-symmetric zonotopes and zonoids in real inner product spaces and proves
that the projection body $\Pi K = (\Pi^* K)^\circ$ of every convex body with nonempty interior in a
finite-dimensional real inner product space is a zonoid:

- **Origin-symmetric zonotopes and zonoids** (`ConvexBody.IsOriginSymmetricZonotope`,
  `ConvexBody.IsCenteredZonoid`): finite Minkowski sums $\sum_{j=1}^m [-v_j, v_j]$ and their
  Hausdorff-metric closure, support-function characterization, permanence under continuous linear
  maps, Minkowski addition, and scaling, origin symmetry, Hlawka's quadrilateral inequality on
  inner-product support functions, and Hausdorff-radial sandwich bounds.
- **Projection bodies** (`ConvexBody.projectionBody`): $\Pi K = (\Pi^* K)^\circ$ for a convex body
  $K$ with nonempty interior, satisfying $h_{\Pi K}(u) = K.\mathrm{projArea}(u)$, translation
  invariance, isometric equivariance, polytope zonotope representation via Cauchy's facet formula,
  and `ConvexBody.isCenteredZonoid_projectionBody`.
- **Nontrivial positive and negative witnesses**:
  `ConvexBody.isOriginSymmetricZonotope_euclideanUnitCube`,
  `ConvexBody.isCenteredZonoid_euclideanUnitCube`,
  `ConvexBody.not_isCenteredZonoid_singleton_add_closedBall`,
  `ConvexBody.not_isCenteredZonoid_euclideanUnitCrosspolytope_three`, and
  `ConvexBody.euclideanUnitCube_three_zonoid_witness`.

## Main declarations

- `ConvexBody.IsOriginSymmetricZonotope`, `ConvexBody.isOriginSymmetricZonotope_def`,
  `ConvexBody.isOriginSymmetricZonotope_iff`,
  `ConvexBody.isOriginSymmetricZonotope_iff_innerSupportFun_eq_sum_abs_inner`,
  `ConvexBody.isOriginSymmetricZonotope_euclideanUnitCube`: origin-symmetric zonotopes and their
  support-function characterization.
- `ConvexBody.IsCenteredZonoid`, `ConvexBody.isCenteredZonoid_def`,
  `ConvexBody.isCenteredZonoid_iff_mem_closure`, `ConvexBody.isCenteredZonoid_iff_forall_dist_lt`,
  `ConvexBody.isCenteredZonoid_euclideanUnitCube`, `ConvexBody.IsCenteredZonoid.map`,
  `ConvexBody.IsCenteredZonoid.add`, `ConvexBody.IsCenteredZonoid.smul`,
  `ConvexBody.IsCenteredZonoid.isOriginSymmetric`,
  `ConvexBody.IsCenteredZonoid.innerSupportFun_hlawka_le`:
  zonoids, functorial closure properties, origin symmetry, and Hlawka's quadrilateral inequality.
- `ConvexBody.map_finset_sum`, `ConvexBody.map_symmSegment`,
  `ConvexBody.smul_le_and_le_smul_of_dist_le`, `ConvexBody.zero_mem_interior_of_smul_le`:
  linear-map distribution over Minkowski sums/segments and Hausdorff-radial sandwich bounds.
- `ConvexBody.projectionBody`, `ConvexBody.projectionBody_def`, `ConvexBody.coe_projectionBody`,
  `ConvexBody.mem_projectionBody`, `ConvexBody.mem_projectionBody_iff_forall_inner_le_projArea`,
  `ConvexBody.zero_mem_interior_projectionBody`, `ConvexBody.polarBody_projectionBody`,
  `ConvexBody.innerSupportFun_projectionBody`, `ConvexBody.isOriginSymmetric_projectionBody`,
  `ConvexBody.projectionBody_singleton_add`, `ConvexBody.projArea_map_linearIsometryEquiv`,
  `ConvexBody.projectionBody_map_linearIsometryEquiv`,
  `ConvexBody.projVol_orthHyperplane_eq_projArea`: projection body API and equivariance.
- `ConvexBody.isOriginSymmetricZonotope_projectionBody_of_isPolytope`,
  `ConvexBody.isCenteredZonoid_projectionBody`: $\Pi P$ is an origin-symmetric zonotope for every
  full-dimensional polytope $P$, and $\Pi K$ is a zonoid with $0 \in \mathrm{int}(\Pi K)$ for every
  convex body $K$ with nonempty interior.
- `ConvexBody.not_isCenteredZonoid_singleton_add_closedBall`,
  `ConvexBody.not_isCenteredZonoid_euclideanUnitCrosspolytope_three`,
  `ConvexBody.euclideanUnitCube_three_zonoid_witness`: positive and negative zonoid witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Submodule Topology
open scoped BigOperators ENNReal Pointwise RealInnerProductSpace

/-! ### Section 1: Origin-Symmetric Zonotopes and Zonoids -/

namespace ConvexBody

section ZonotopesAndZonoids

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A convex body `Z : ConvexBody E` is an *origin-symmetric zonotope* if it is a finite Minkowski
sum `∑ j : Fin m, symmSegment (v j)` of origin-symmetric line segments `[-v_j, v_j]`. -/
def IsOriginSymmetricZonotope (Z : ConvexBody E) : Prop :=
  ∃ (m : ℕ) (v : Fin m → E), Z = ∑ j : Fin m, symmSegment (v j)

/-- Definitional unfolding of `ConvexBody.IsOriginSymmetricZonotope`. -/
theorem isOriginSymmetricZonotope_def (Z : ConvexBody E) :
    Z.IsOriginSymmetricZonotope ↔ ∃ (m : ℕ) (v : Fin m → E), Z = ∑ j : Fin m, symmSegment (v j) :=
  Iff.rfl

/-- Characterization of `ConvexBody.IsOriginSymmetricZonotope`. -/
@[simp, grind =]
theorem isOriginSymmetricZonotope_iff {Z : ConvexBody E} :
    Z.IsOriginSymmetricZonotope ↔ ∃ (m : ℕ) (v : Fin m → E), Z = ∑ j : Fin m, symmSegment (v j) :=
  Iff.rfl

/-- The zero convex body `{0}` is an origin-symmetric zonotope (`m = 0`). -/
theorem isOriginSymmetricZonotope_zero : (0 : ConvexBody E).IsOriginSymmetricZonotope :=
  ⟨0, Fin.elim0, by simp⟩

/-- Every origin-symmetric segment `[-v, v]` is an origin-symmetric zonotope (`m = 1`). -/
theorem isOriginSymmetricZonotope_symmSegment (v : E) :
    (symmSegment v).IsOriginSymmetricZonotope := ⟨1, fun _ ↦ v, by simp⟩

/-- Continuous linear maps distribute over finite Minkowski sums of convex bodies. -/
theorem map_finset_sum {ι : Type*} (T : E →L[ℝ] F) (I : Finset ι) (K : ι → ConvexBody E) :
    (∑ i ∈ I, K i).map T = ∑ i ∈ I, (K i).map T := by
  classical
  induction I using Finset.induction_on with
  | empty => ext y; simp [coe_map]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    ext y; simp only [coe_map, coe_add, Set.mem_image, Set.mem_add]
    exact ⟨fun ⟨_, ⟨u, hu, v, hv, rfl⟩, h⟩ ↦
        ⟨T u, ⟨u, hu, rfl⟩, T v, ⟨v, hv, rfl⟩, by rw [← map_add, h]⟩,
      fun ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, h⟩ ↦
        ⟨u + v, ⟨u, hu, v, hv, rfl⟩, by rw [map_add, h]⟩⟩

/-- Continuous linear image of an origin-symmetric segment `symmSegment v`. -/
@[simp, grind =]
theorem map_symmSegment (T : E →L[ℝ] F) (v : E) :
    (symmSegment v).map T = symmSegment (T v) := by
  ext y; simp only [coe_map, coe_symmSegment, Set.mem_image]
  exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, h⟩ ↦ ⟨s, hs, by rw [← h, map_smul]⟩,
    fun ⟨s, hs, h⟩ ↦ ⟨s • v, ⟨s, hs, rfl⟩, by rw [map_smul, h]⟩⟩

/-- Minkowski sums of origin-symmetric zonotopes are origin-symmetric zonotopes. -/
theorem IsOriginSymmetricZonotope.add {Z₁ Z₂ : ConvexBody E}
    (h₁ : Z₁.IsOriginSymmetricZonotope) (h₂ : Z₂.IsOriginSymmetricZonotope) :
    (Z₁ + Z₂).IsOriginSymmetricZonotope := by
  rcases h₁ with ⟨m₁, v₁, rfl⟩; rcases h₂ with ⟨m₂, v₂, rfl⟩
  refine ⟨m₁ + m₂, Fin.append v₁ v₂, ?_⟩; rw [Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by simp

/-- Scaling an origin-symmetric zonotope by any `c : ℝ` yields an origin-symmetric zonotope. -/
theorem IsOriginSymmetricZonotope.smul {Z : ConvexBody E} (hZ : Z.IsOriginSymmetricZonotope)
    (c : ℝ) : (c • Z).IsOriginSymmetricZonotope := by
  rcases hZ with ⟨m, v, rfl⟩; refine ⟨m, fun j ↦ c • v j, ?_⟩
  rw [show c • (∑ j : Fin m, symmSegment (v j)) =
    (∑ j : Fin m, symmSegment (v j)).map (c • ContinuousLinearMap.id ℝ E) by
      ext y; simp [coe_map, coe_smul], map_finset_sum]
  exact Finset.sum_congr rfl fun j _ ↦ map_symmSegment _ (v j)

/-- Continuous linear images of origin-symmetric zonotopes are origin-symmetric zonotopes. -/
theorem IsOriginSymmetricZonotope.map {Z : ConvexBody E} (hZ : Z.IsOriginSymmetricZonotope)
    (T : E →L[ℝ] F) : (Z.map T).IsOriginSymmetricZonotope := by
  rcases hZ with ⟨m, v, rfl⟩; refine ⟨m, fun j ↦ T (v j), ?_⟩
  rw [map_finset_sum]; exact Finset.sum_congr rfl fun j _ ↦ map_symmSegment T (v j)

/-- Every origin-symmetric zonotope is origin-symmetric (`-Z = Z`). -/
theorem IsOriginSymmetricZonotope.isOriginSymmetric {Z : ConvexBody E}
    (hZ : Z.IsOriginSymmetricZonotope) : Z.IsOriginSymmetric := by
  rcases hZ with ⟨m, v, rfl⟩; induction m with
  | zero =>
    rw [isOriginSymmetric_iff]; intro x hx
    rw [Finset.univ_eq_empty, Finset.sum_empty, ← SetLike.mem_coe, coe_zero,
      Set.mem_zero] at hx ⊢; rw [hx, neg_zero]
  | succ m ih =>
    rw [isOriginSymmetric_iff]; intro x hx
    rw [Fin.sum_univ_succ, ← SetLike.mem_coe, coe_add, Set.mem_add] at hx ⊢
    rcases hx with ⟨a, ha, b, hb, rfl⟩; rw [coe_symmSegment] at ha ⊢
    rcases ha with ⟨s, hs, rfl⟩
    exact ⟨-(s • v 0), ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, neg_smul s (v 0)⟩,
      -b, SetLike.mem_coe.mpr ((ih (fun i ↦ v i.succ)).neg_mem (SetLike.mem_coe.mp hb)), by abel⟩

/-- Support-function characterization of origin-symmetric zonotopes: `Z.innerSupportFun u =
∑ j, |⟪v j, u⟫|`. -/
theorem isOriginSymmetricZonotope_iff_innerSupportFun_eq_sum_abs_inner [CompleteSpace E]
    {Z : ConvexBody E} :
    Z.IsOriginSymmetricZonotope ↔
      ∃ (m : ℕ) (v : Fin m → E), ∀ u : E, Z.innerSupportFun u = ∑ j : Fin m, |⟪v j, u⟫| := by
  refine ⟨fun ⟨m, v, hZ⟩ ↦ ⟨m, v, fun u ↦ ?_⟩, fun ⟨m, v, hZ⟩ ↦ ⟨m, v, ?_⟩⟩
  · rw [hZ, innerSupportFun_finset_sum]
    exact Finset.sum_congr rfl fun j _ ↦ innerSupportFun_symmSegment (v j) u
  · refine eq_iff_innerSupportFun_eq.mpr (funext fun u ↦ ?_)
    rw [hZ u, innerSupportFun_finset_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (innerSupportFun_symmSegment (v j) u).symm

/-- The unit $L^\infty$-cube `euclideanUnitCube n` is an origin-symmetric zonotope. -/
theorem isOriginSymmetricZonotope_euclideanUnitCube (n : ℕ) :
    (euclideanUnitCube n).IsOriginSymmetricZonotope := by
  rw [isOriginSymmetricZonotope_iff_innerSupportFun_eq_sum_abs_inner]
  refine ⟨n, fun i ↦ EuclideanSpace.single i (1 : ℝ), fun u ↦ le_antisymm ?_ ?_⟩
  · refine (euclideanUnitCube n).innerSupportFun_le_iff.mpr fun x hx ↦ ?_
    rw [mem_euclideanUnitCube] at hx
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, conj_trivial]
    calc ∑ i : Fin n, x i * u i ≤ ∑ i : Fin n, |x i| * |u i| :=
          Finset.sum_le_sum fun i _ ↦ abs_mul (x i) (u i) ▸ le_abs_self _
      _ ≤ ∑ i : Fin n, 1 * |u i| := by gcongr with i; exact hx i
      _ = ∑ i : Fin n, |⟪EuclideanSpace.single i (1 : ℝ), u⟫| :=
          Finset.sum_congr rfl fun i _ ↦ by simp [EuclideanSpace.inner_single_left]
  · let x : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i : Fin n ↦ if 0 ≤ u i then (1 : ℝ) else -1
    have hx : x ∈ euclideanUnitCube n := by
      rw [mem_euclideanUnitCube]; intro i; dsimp [x]; split_ifs <;> simp
    have hle := (euclideanUnitCube n).inner_le_innerSupportFun u hx
    have hval : ⟪x, u⟫ = ∑ i : Fin n, |⟪EuclideanSpace.single i (1 : ℝ), u⟫| := by
      rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, conj_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
      dsimp [x]; split_ifs with h <;>
        [rw [one_mul, abs_of_nonneg h]; rw [neg_one_mul, abs_of_neg (not_le.mp h)]]
    linarith

/-- A convex body `Z : ConvexBody E` is a *zonoid* if it lies in the Hausdorff-metric closure of
origin-symmetric zonotopes in `E`. -/
def IsCenteredZonoid (Z : ConvexBody E) : Prop :=
  Z ∈ closure {P : ConvexBody E | P.IsOriginSymmetricZonotope}

/-- Definitional unfolding of `ConvexBody.IsCenteredZonoid`. -/
theorem isCenteredZonoid_def (Z : ConvexBody E) :
    Z.IsCenteredZonoid ↔ Z ∈ closure {P : ConvexBody E | P.IsOriginSymmetricZonotope} := Iff.rfl

/-- Membership characterization of `ConvexBody.IsCenteredZonoid`. -/
@[simp, grind =]
theorem isCenteredZonoid_iff_mem_closure {Z : ConvexBody E} :
    Z.IsCenteredZonoid ↔ Z ∈ closure {P : ConvexBody E | P.IsOriginSymmetricZonotope} := Iff.rfl

/-- Epsilon-Hausdorff characterization of `ConvexBody.IsCenteredZonoid`. -/
theorem isCenteredZonoid_iff_forall_dist_lt {Z : ConvexBody E} :
    Z.IsCenteredZonoid ↔
      ∀ ε > 0, ∃ P : ConvexBody E, P.IsOriginSymmetricZonotope ∧ dist P Z < ε := by
  rw [isCenteredZonoid_iff_mem_closure, Metric.mem_closure_iff]; simp [dist_comm]

/-- Every origin-symmetric zonotope is a zonoid. -/
theorem IsOriginSymmetricZonotope.isCenteredZonoid {Z : ConvexBody E}
    (hZ : Z.IsOriginSymmetricZonotope) :
    Z.IsCenteredZonoid := subset_closure hZ

/-- The zero convex body `{0}` is a zonoid. -/
theorem isCenteredZonoid_zero : (0 : ConvexBody E).IsCenteredZonoid :=
  isOriginSymmetricZonotope_zero.isCenteredZonoid

/-- The unit cube `euclideanUnitCube n` is a zonoid. -/
theorem isCenteredZonoid_euclideanUnitCube (n : ℕ) : (euclideanUnitCube n).IsCenteredZonoid :=
  (isOriginSymmetricZonotope_euclideanUnitCube n).isCenteredZonoid

/-- The set of zonoids in `ConvexBody E` is closed in the Hausdorff metric. -/
theorem isClosed_isCenteredZonoid : IsClosed {Z : ConvexBody E | Z.IsCenteredZonoid} :=
  isClosed_closure

private lemma continuous_map_convexBody (T : E →L[ℝ] F) :
    Continuous (fun K : ConvexBody E ↦ K.map T) := by
  refine (LipschitzWith.of_dist_le_mul (K := ‖T‖₊) fun K L ↦ ?_).continuous
  rw [← isometry_radstromEmbedding.dist_eq, ← isometry_radstromEmbedding.dist_eq,
    BoundedContinuousFunction.dist_eq_iSup, BoundedContinuousFunction.dist_eq_iSup]
  refine ciSup_le fun f ↦ ?_
  rw [Real.dist_eq, radstromEmbedding_apply, radstromEmbedding_apply, supportFun_map,
    supportFun_map]
  by_cases hTf : f.1.comp T = 0
  · simp [hTf, mul_nonneg (norm_nonneg T) (Real.iSup_nonneg fun _ ↦ dist_nonneg)]
  have hTf_pos : 0 < ‖f.1.comp T‖ := norm_pos_iff.mpr hTf
  have hTf_le : ‖f.1.comp T‖ ≤ ‖T‖ := (ContinuousLinearMap.opNorm_comp_le f.1 T).trans
    (by simpa using mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp f.2) (norm_nonneg T))
  let g : StrongDual ℝ E := ‖f.1.comp T‖⁻¹ • (f.1.comp T)
  let g' : Metric.closedBall (0 : StrongDual ℝ E) 1 := ⟨g, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hTf_pos.ne']⟩
  rw [show f.1.comp T = ‖f.1.comp T‖ • g by simp [g, smul_smul, mul_inv_cancel₀ hTf_pos.ne'],
    K.supportFun_smul_of_nonneg g hTf_pos.le, L.supportFun_smul_of_nonneg g hTf_pos.le,
    ← mul_sub, abs_mul, abs_of_pos hTf_pos, ← Real.dist_eq]
  refine mul_le_mul hTf_le ?_ dist_nonneg (norm_nonneg T)
  rw [← radstromEmbedding_apply K g', ← radstromEmbedding_apply L g']
  exact le_ciSup ⟨dist K.radstromEmbedding L.radstromEmbedding,
    Set.forall_mem_range.mpr fun h ↦ BoundedContinuousFunction.dist_coe_le_dist h⟩ g'

/-- Continuous linear images of zonoids are zonoids. -/
theorem IsCenteredZonoid.map {Z : ConvexBody E} (hZ : Z.IsCenteredZonoid) (T : E →L[ℝ] F) :
    (Z.map T).IsCenteredZonoid := by
  rw [isCenteredZonoid_iff_mem_closure] at hZ ⊢
  exact closure_mono (by rintro _ ⟨P, hP, rfl⟩; exact hP.map T)
    (image_closure_subset_closure_image (continuous_map_convexBody T) ⟨Z, hZ, rfl⟩)

/-- Minkowski sums of zonoids are zonoids. -/
theorem IsCenteredZonoid.add {Z₁ Z₂ : ConvexBody E}
    (h₁ : Z₁.IsCenteredZonoid) (h₂ : Z₂.IsCenteredZonoid) :
    (Z₁ + Z₂).IsCenteredZonoid := by
  rw [isCenteredZonoid_iff_forall_dist_lt] at h₁ h₂ ⊢; intro ε hε
  obtain ⟨P₁, hP₁, hd₁⟩ := h₁ (ε / 2) (half_pos hε)
  obtain ⟨P₂, hP₂, hd₂⟩ := h₂ (ε / 2) (half_pos hε)
  refine ⟨P₁ + P₂, hP₁.add hP₂, ?_⟩
  rw [← isometry_radstromEmbedding.dist_eq, radstromEmbedding_add, radstromEmbedding_add]
  have hle : dist (P₁.radstromEmbedding + P₂.radstromEmbedding)
      (Z₁.radstromEmbedding + Z₂.radstromEmbedding) ≤
      dist P₁.radstromEmbedding Z₁.radstromEmbedding +
        dist P₂.radstromEmbedding Z₂.radstromEmbedding := by
    simpa [dist_eq_norm, add_sub_add_comm] using norm_add_le
      (P₁.radstromEmbedding - Z₁.radstromEmbedding) (P₂.radstromEmbedding - Z₂.radstromEmbedding)
  rw [isometry_radstromEmbedding.dist_eq, isometry_radstromEmbedding.dist_eq] at hle; linarith

/-- Scaling a zonoid by any `c : ℝ` yields a zonoid. -/
theorem IsCenteredZonoid.smul {Z : ConvexBody E} (hZ : Z.IsCenteredZonoid) (c : ℝ) :
    (c • Z).IsCenteredZonoid := by
  rw [show c • Z = Z.map (c • ContinuousLinearMap.id ℝ E) by ext y; simp [coe_map, coe_smul]]
  exact hZ.map _

/-- Every zonoid is origin-symmetric (`-Z = Z`). -/
theorem IsCenteredZonoid.isOriginSymmetric {Z : ConvexBody E} (hZ : Z.IsCenteredZonoid) :
    Z.IsOriginSymmetric := by
  have hneg : (-1 : ℝ) • Z = Z := by
    rw [isCenteredZonoid_iff_forall_dist_lt] at hZ; refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨P, hP, hd⟩ := hZ (ε / 2) (half_pos hε)
    have hP_neg : (-1 : ℝ) • P = P := by
      ext x; simp only [coe_smul, Set.mem_smul_set, neg_smul, one_smul]
      exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ hP.isOriginSymmetric.neg_mem hy,
        fun hx ↦ ⟨-x, hP.isOriginSymmetric.neg_mem hx, neg_neg x⟩⟩
    have hd_neg : dist ((-1 : ℝ) • Z) ((-1 : ℝ) • P) ≤ dist Z P := by
      rw [← isometry_radstromEmbedding.dist_eq, ← isometry_radstromEmbedding.dist_eq,
        BoundedContinuousFunction.dist_eq_iSup, BoundedContinuousFunction.dist_eq_iSup]
      refine ciSup_le fun f ↦ ?_
      have hsub : ∀ K : ConvexBody E, ((-1 : ℝ) • K).supportFun f.1 = K.supportFun (-f.1) :=
        fun K ↦ by
          rw [show (-1 : ℝ) • K = K.map ((-1 : ℝ) • ContinuousLinearMap.id ℝ E) by
            ext y; simp [coe_map, coe_smul], supportFun_map]; congr 1; ext x; simp
      rw [Real.dist_eq, radstromEmbedding_apply, radstromEmbedding_apply, hsub Z, hsub P,
        ← Real.dist_eq]
      let g : Metric.closedBall (0 : StrongDual ℝ E) 1 :=
        ⟨-f.1, mem_closedBall_zero_iff.mpr (by simpa using mem_closedBall_zero_iff.mp f.2)⟩
      rw [← radstromEmbedding_apply Z g, ← radstromEmbedding_apply P g]
      exact le_ciSup ⟨dist Z.radstromEmbedding P.radstromEmbedding,
        Set.forall_mem_range.mpr fun h ↦ BoundedContinuousFunction.dist_coe_le_dist h⟩ g
    have hd1 : dist ((-1 : ℝ) • Z) P = dist ((-1 : ℝ) • Z) ((-1 : ℝ) • P) := by rw [hP_neg]
    rw [dist_comm Z P] at hd_neg; linarith [dist_triangle ((-1 : ℝ) • Z) P Z]
  rw [isOriginSymmetric_iff]; intro x hx
  have hx' : -x ∈ (-1 : ℝ) • Z := by rw [← SetLike.mem_coe, coe_smul]; exact ⟨x, hx, by simp⟩
  rwa [hneg] at hx'

private lemma abs_hlawka (a b c : ℝ) :
    |a + b| + |b + c| + |c + a| ≤ |a + b + c| + |a| + |b| + |c| := by
  suffices h : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y →
      |x + y| + |y + z| + |z + x| ≤ |x + y + z| + |x| + |y| + |z| by
    have hneg : ∀ p q r : ℝ, 0 ≤ -p → 0 ≤ -q →
        |p + q| + |q + r| + |r + p| ≤ |p + q + r| + |p| + |q| + |r| := fun p q r hp hq ↦ by
      have h1 := h (-p) (-q) (-r) hp hq
      rw [show -p + -q = -(p + q) by ring, show -q + -r = -(q + r) by ring,
        show -r + -p = -(r + p) by ring, show -(p + q) + -r = -(p + q + r) by ring,
        abs_neg, abs_neg, abs_neg, abs_neg, abs_neg, abs_neg, abs_neg] at h1; exact h1
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
      rcases le_total 0 c with hc | hc
    · exact h a b c ha hb
    · exact h a b c ha hb
    · simpa [add_comm, add_left_comm, add_assoc] using h a c b ha hc
    · simpa [add_comm, add_left_comm, add_assoc] using
        hneg b c a (neg_nonneg.mpr hb) (neg_nonneg.mpr hc)
    · simpa [add_comm, add_left_comm, add_assoc] using h b c a hb hc
    · simpa [add_comm, add_left_comm, add_assoc] using
        hneg a c b (neg_nonneg.mpr ha) (neg_nonneg.mpr hc)
    · exact hneg a b c (neg_nonneg.mpr ha) (neg_nonneg.mpr hb)
    · exact hneg a b c (neg_nonneg.mpr ha) (neg_nonneg.mpr hb)
  intro x y z hx hy
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg (add_nonneg hx hy), abs_of_nonneg (add_nonneg hy hz),
      abs_of_nonneg (add_nonneg hz hx), abs_of_nonneg (add_nonneg (add_nonneg hx hy) hz),
      abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg hz]; linarith
  · rw [abs_of_nonneg (add_nonneg hx hy), abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonpos hz]
    rcases le_total 0 (y + z) with hyz | hyz <;> rcases le_total 0 (z + x) with hzx | hzx
    · rw [abs_of_nonneg hyz, abs_of_nonneg hzx, abs_of_nonneg (by linarith : 0 ≤ x + y + z)]
      linarith
    · rw [abs_of_nonneg hyz, abs_of_nonpos hzx]; linarith [le_abs_self (x + y + z)]
    · rw [abs_of_nonpos hyz, abs_of_nonneg hzx]; linarith [le_abs_self (x + y + z)]
    · rw [abs_of_nonpos hyz, abs_of_nonpos hzx]; linarith [neg_le_abs (x + y + z)]

/-- Every zonoid satisfies Hlawka's quadrilateral inequality on its inner-product support function.
-/
theorem IsCenteredZonoid.innerSupportFun_hlawka_le [CompleteSpace E] {Z : ConvexBody E}
    (hZ : Z.IsCenteredZonoid) (x y z : E) :
    Z.innerSupportFun (x + y) + Z.innerSupportFun (y + z) + Z.innerSupportFun (z + x) ≤
      Z.innerSupportFun (x + y + z) + Z.innerSupportFun x + Z.innerSupportFun y +
        Z.innerSupportFun z := by
  rw [isCenteredZonoid_iff_forall_dist_lt] at hZ
  suffices happrox : ∀ ε > 0,
      Z.innerSupportFun (x + y) + Z.innerSupportFun (y + z) + Z.innerSupportFun (z + x) ≤
        Z.innerSupportFun (x + y + z) + Z.innerSupportFun x + Z.innerSupportFun y +
          Z.innerSupportFun z + ε by
    by_contra hlt; push Not at hlt
    linarith [happrox (((Z.innerSupportFun (x + y) + Z.innerSupportFun (y + z) +
      Z.innerSupportFun (z + x)) - (Z.innerSupportFun (x + y + z) + Z.innerSupportFun x +
      Z.innerSupportFun y + Z.innerSupportFun z)) / 2) (half_pos (sub_pos.mpr hlt))]
  intro ε hε
  let M : ℝ := ‖x + y‖ + ‖y + z‖ + ‖z + x‖ + ‖x + y + z‖ + ‖x‖ + ‖y‖ + ‖z‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨P, hP_zono, hd⟩ := hZ (ε / M) (div_pos hε hM)
  obtain ⟨m, v, hP_eq⟩ := isOriginSymmetricZonotope_iff_innerSupportFun_eq_sum_abs_inner.mp hP_zono
  have hP_hlawka :
      P.innerSupportFun (x + y) + P.innerSupportFun (y + z) + P.innerSupportFun (z + x) ≤
        P.innerSupportFun (x + y + z) + P.innerSupportFun x + P.innerSupportFun y +
          P.innerSupportFun z := by
    rw [hP_eq, hP_eq, hP_eq, hP_eq, hP_eq, hP_eq, hP_eq, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by
      simpa [inner_add_right, add_assoc] using abs_hlawka ⟪v j, x⟫ ⟪v j, y⟫ ⟪v j, z⟫
  have hdiff : ∀ w : E, |P.innerSupportFun w - Z.innerSupportFun w| ≤ ‖w‖ * (ε / M) := fun w ↦ by
    by_cases hw : w = 0; · subst hw; simp
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let f : StrongDual ℝ E := ‖w‖⁻¹ • InnerProductSpace.toDual ℝ E w
    have hf_mem : f ∈ Metric.closedBall (0 : StrongDual ℝ E) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        LinearIsometryEquiv.norm_map, inv_mul_cancel₀ hw_pos.ne']
    have hK_eq : ∀ K : ConvexBody E, K.innerSupportFun w = ‖w‖ * K.supportFun f := fun K ↦ by
      rw [innerSupportFun_eq_supportFun_toDual,
        show InnerProductSpace.toDual ℝ E w = ‖w‖ • f by
          simp [f, smul_smul, mul_inv_cancel₀ hw_pos.ne'],
        K.supportFun_smul_of_nonneg f hw_pos.le]
    rw [hK_eq P, hK_eq Z, ← mul_sub, abs_mul, abs_of_pos hw_pos]
    refine mul_le_mul_of_nonneg_left ?_ hw_pos.le
    let f' : Metric.closedBall (0 : StrongDual ℝ E) 1 := ⟨f, hf_mem⟩
    rw [← Real.dist_eq, ← radstromEmbedding_apply P f', ← radstromEmbedding_apply Z f']
    exact (BoundedContinuousFunction.dist_coe_le_dist f').trans
      (by rw [isometry_radstromEmbedding.dist_eq]; exact hd.le)
  have hM_bound : (‖x + y‖ + ‖y + z‖ + ‖z + x‖ + ‖x + y + z‖ + ‖x‖ + ‖y‖ + ‖z‖) *
      (ε / M) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hM]
    nlinarith [norm_nonneg (x + y), norm_nonneg (y + z), norm_nonneg (z + x),
      norm_nonneg (x + y + z), norm_nonneg x, norm_nonneg y, norm_nonneg z]
  linarith [(abs_sub_le_iff.mp (hdiff (x + y))).2, (abs_sub_le_iff.mp (hdiff (y + z))).2,
    (abs_sub_le_iff.mp (hdiff (z + x))).2, (abs_sub_le_iff.mp (hdiff (x + y + z))).1,
    (abs_sub_le_iff.mp (hdiff x)).1, (abs_sub_le_iff.mp (hdiff y)).1,
    (abs_sub_le_iff.mp (hdiff z)).1]

private lemma le_of_supportFun_unit {A B : ConvexBody E}
    (h : ∀ g : StrongDual ℝ E, ‖g‖ = 1 → A.supportFun g ≤ B.supportFun g) : A ≤ B := by
  refine le_iff_forall_supportFun_le.mpr fun f ↦ ?_
  by_cases hf : f = 0; · simp [hf]
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  let g : StrongDual ℝ E := ‖f‖⁻¹ • f
  have hg : ‖g‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hf_pos.ne']
  rw [show f = ‖f‖ • g by simp [g, smul_smul, mul_inv_cancel₀ hf_pos.ne'],
    supportFun_smul_of_nonneg A g hf_pos.le, supportFun_smul_of_nonneg B g hf_pos.le]
  exact mul_le_mul_of_nonneg_left (h g hg) hf_pos.le

/-- Hausdorff-radial sandwich lemma: if `Metric.closedBall 0 r ⊆ K` (`0 < r`) and
`dist P K ≤ δ * r` (`0 ≤ δ < 1`), then `(1 - δ) • K ≤ P` and `P ≤ (1 + δ) • K`. -/
theorem smul_le_and_le_smul_of_dist_le [FiniteDimensional ℝ E] {K P : ConvexBody E} {r δ : ℝ}
    (hr : 0 < r) (hball : Metric.closedBall (0 : E) r ⊆ (K : Set E)) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hd : dist P K ≤ δ * r) : (1 - δ) • K ≤ P ∧ P ≤ (1 + δ) • K := by
  have hball' : closedBall (0 : E) _ hr.le ≤ K := by
    change (closedBall (0 : E) _ hr.le : Set E) ⊆ (K : Set E); rwa [coe_closedBall]
  have hsupp : ∀ g : StrongDual ℝ E, ‖g‖ = 1 →
      (1 - δ) * K.supportFun g ≤ P.supportFun g ∧ P.supportFun g ≤ (1 + δ) * K.supportFun g := by
    intro g hg
    have hrK : r ≤ K.supportFun g := by
      simpa [supportFun_closedBall, hg] using (le_iff_forall_supportFun_le.mp hball') g
    have hdiff : |P.supportFun g - K.supportFun g| ≤ δ * K.supportFun g := by
      have hle_dist : |P.supportFun g - K.supportFun g| ≤ dist P K := by
        rw [← Real.dist_eq, ← isometry_radstromEmbedding.dist_eq,
          ← radstromEmbedding_apply P ⟨g, by simp [hg]⟩,
          ← radstromEmbedding_apply K ⟨g, by simp [hg]⟩]
        exact BoundedContinuousFunction.dist_coe_le_dist _
      exact hle_dist.trans (hd.trans (mul_le_mul_of_nonneg_left hrK hδ0))
    rw [abs_sub_le_iff] at hdiff; exact ⟨by linarith, by linarith⟩
  refine ⟨le_of_supportFun_unit fun g hg ↦ ?_, le_of_supportFun_unit fun g hg ↦ ?_⟩
  · rw [supportFun_smul_eq_mul_of_nonneg (by linarith : 0 ≤ 1 - δ)]; exact (hsupp g hg).1
  · rw [supportFun_smul_eq_mul_of_nonneg (by linarith : 0 ≤ 1 + δ)]; exact (hsupp g hg).2

/-- If `Metric.closedBall 0 r ⊆ K` (`0 < r`) and `c • K ≤ P` (`0 < c`), then `0 ∈ interior P`. -/
theorem zero_mem_interior_of_smul_le {K P : ConvexBody E}
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (hcb : Metric.closedBall (0 : E) r ⊆ (K : Set E))
    (hle : c • K ≤ P) : (0 : E) ∈ interior (P : Set E) := by
  refine interior_maximal (fun x hx ↦ hle (SetLike.mem_coe.mp ?_)) isOpen_ball
    (mem_ball_self (mul_pos hc hr))
  rw [coe_smul, Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
  exact hcb (mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), inv_mul_le_iff₀ hc]
    exact (mem_ball_zero_iff.mp hx).le))

end ZonotopesAndZonoids

/-! ### Section 2: Projection Bodies Are Zonoids -/

section ProjectionBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **projection body** $\Pi K = (\Pi^* K)^\circ$ of a convex body `K : ConvexBody E` with
nonempty interior, satisfying $h_{\Pi K}(u) = K.\mathrm{projArea}(u)$. -/
def projectionBody (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) : ConvexBody E :=
  (K.polarProjectionBody hK).polarBody (K.zero_mem_interior_polarProjectionBody hK)

/-- Definitional unfolding of `ConvexBody.projectionBody`. -/
theorem projectionBody_def (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) :
    K.projectionBody hK =
      (K.polarProjectionBody hK).polarBody (K.zero_mem_interior_polarProjectionBody hK) := (rfl)

/-- The underlying set of `K.projectionBody hK`. -/
@[simp, grind =]
theorem coe_projectionBody (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) :
    (K.projectionBody hK : Set E) =
      ((K.polarProjectionBody hK).polarBody
        (K.zero_mem_interior_polarProjectionBody hK) : Set E) := (rfl)

/-- Membership criterion for `ConvexBody.projectionBody`: `x ∈ K.projectionBody hK` if and only if
`⟪u, x⟫ ≤ 1` whenever `K.projArea u ≤ 1`. -/
@[simp, grind =]
theorem mem_projectionBody {K : ConvexBody E} {hK : (interior (K : Set E)).Nonempty} {x : E} :
    x ∈ K.projectionBody hK ↔ ∀ u : E, K.projArea u ≤ 1 → ⟪u, x⟫ ≤ 1 := by
  rw [projectionBody_def, mem_polarBody]
  simp only [mem_polarProjectionBody]

/-- Support-inequality characterization of membership in `ConvexBody.projectionBody`:
`x ∈ K.projectionBody hK` if and only if `⟪x, u⟫ ≤ K.projArea u` for every `u : E`. -/
theorem mem_projectionBody_iff_forall_inner_le_projArea {K : ConvexBody E}
    {hK : (interior (K : Set E)).Nonempty} {x : E} :
    x ∈ K.projectionBody hK ↔ ∀ u : E, ⟪x, u⟫ ≤ K.projArea u := by
  rw [mem_projectionBody]
  refine ⟨fun hx u ↦ ?_, fun hx u hu ↦ by rw [real_inner_comm]; exact (hx u).trans hu⟩
  by_cases hu : u = 0
  · subst hu; simp
  · have hpos : 0 < K.projArea u := K.projArea_pos_of_nonempty_interior hK hu
    have hle := hx ((K.projArea u)⁻¹ • u) (by
      rw [projArea_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne'])
    rw [real_inner_smul_left, real_inner_comm, inv_mul_le_iff₀ hpos, mul_one] at hle
    exact hle

/-- The origin `0` lies in the interior of `K.projectionBody hK`. -/
theorem zero_mem_interior_projectionBody (K : ConvexBody E)
    (hK : (interior (K : Set E)).Nonempty) :
    (0 : E) ∈ interior (K.projectionBody hK : Set E) :=
  (K.polarProjectionBody hK).zero_mem_interior_polarBody
    (K.zero_mem_interior_polarProjectionBody hK)

/-- The polar body of `K.projectionBody hK` equals `K.polarProjectionBody hK`. -/
@[simp, grind =]
theorem polarBody_projectionBody (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) :
    (K.projectionBody hK).polarBody (K.zero_mem_interior_projectionBody hK) =
      K.polarProjectionBody hK :=
  (K.polarProjectionBody hK).polarBody_polarBody (K.zero_mem_interior_polarProjectionBody hK)

/-- Support function of `K.projectionBody hK`: `h_{Π K}(u) = K.projArea u`. -/
@[simp, grind =]
theorem innerSupportFun_projectionBody (K : ConvexBody E)
    (hK : (interior (K : Set E)).Nonempty) (u : E) :
    (K.projectionBody hK).innerSupportFun u = K.projArea u := by
  rw [projectionBody_def,
    ← (K.polarProjectionBody hK).gauge_eq_innerSupportFun_polarBody
      (K.zero_mem_interior_polarProjectionBody hK) u,
    K.gauge_polarProjectionBody_eq_projArea hK u]

/-- The projection body `K.projectionBody hK` is origin-symmetric. -/
theorem isOriginSymmetric_projectionBody (K : ConvexBody E)
    (hK : (interior (K : Set E)).Nonempty) : (K.projectionBody hK).IsOriginSymmetric := by
  rw [isOriginSymmetric_iff]; intro x hx
  rw [← SetLike.mem_coe, projectionBody_def, coe_polarBody,
    InnerProductSpace.mem_oneSidedPolar] at hx ⊢
  intro y hy; rw [inner_neg_right, ← inner_neg_left]
  exact hx (-y) (by
    rw [SetLike.mem_coe, mem_polarProjectionBody, projArea_neg]
    exact mem_polarProjectionBody.mp (SetLike.mem_coe.mp hy))

/-- Translation invariance of `ConvexBody.projectionBody`. -/
theorem projectionBody_singleton_add (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty)
    (v : E) :
    (singleton v + K).projectionBody (by
      obtain ⟨x, hx⟩ := hK; refine ⟨v + x, ?_⟩
      rw [coe_add, coe_singleton, Set.singleton_add]
      exact interior_maximal (Set.vadd_set_mono interior_subset)
        (IsOpen.vadd isOpen_interior v) ⟨x, hx, rfl⟩) = K.projectionBody hK := by
  refine eq_iff_innerSupportFun_eq.mpr (funext fun u ↦ ?_)
  rw [innerSupportFun_projectionBody, innerSupportFun_projectionBody, projArea_vadd]

/-- Isometric invariance of `ConvexBody.projArea` under linear isometric equivalences. -/
theorem projArea_map_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (U : E ≃ₗᵢ[ℝ] F) (K : ConvexBody E) (u : E) :
    (K.map U.toContinuousLinearEquiv.toContinuousLinearMap).projArea (U u) = K.projArea u := by
  rw [projArea_def, projArea_def, U.norm_map]; congr 1
  have horth : (ℝ ∙ u)ᗮ.map U.toLinearEquiv.toLinearMap = (ℝ ∙ U u)ᗮ := by
    ext y; simp only [Submodule.mem_map, Submodule.mem_orthogonal_singleton_iff_inner_right,
      LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, U.inner_map_map, hx], fun hy ↦
      ⟨U.symm y, by rw [← U.inner_map_map, U.apply_symm_apply, hy], U.apply_symm_apply y⟩⟩
  let V : (ℝ ∙ u)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ U u)ᗮ :=
    { toFun := fun x ↦ ⟨U x, by rw [← horth]; exact ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨U.symm y, by
        have hy : (y : F) ∈ (ℝ ∙ u)ᗮ.map U.toLinearEquiv.toLinearMap := horth.symm ▸ y.2
        rcases hy with ⟨x, hx, hxy⟩
        rwa [show U.symm (y : F) = x from by rw [← hxy]; exact U.symm_apply_apply x]⟩
      map_add' := fun x y ↦ Subtype.ext (map_add U x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul U c x.1)
      left_inv := fun x ↦ Subtype.ext (U.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (U.apply_symm_apply y.1)
      norm_map' := fun x ↦ U.norm_map x.1 }
  have hstar : ∀ x : E, U ((ℝ ∙ u)ᗮ.starProjection x) = (ℝ ∙ U u)ᗮ.starProjection (U x) := by
    intro x
    have hm : U ((ℝ ∙ u)ᗮ.starProjection x) ∈ (ℝ ∙ U u)ᗮ := by
      rw [← horth]; exact ⟨_, Submodule.starProjection_apply_mem _ x, rfl⟩
    have ho : U x - U ((ℝ ∙ u)ᗮ.starProjection x) ∈ ((ℝ ∙ U u)ᗮ)ᗮ := by
      rw [← map_sub, Submodule.orthogonal_orthogonal,
        show (ℝ ∙ U u) = (ℝ ∙ u).map U.toLinearEquiv.toLinearMap by
          rw [Submodule.map_span, Set.image_singleton]; rfl]
      exact ⟨x - (ℝ ∙ u)ᗮ.starProjection x, by
        have := (ℝ ∙ u)ᗮ.sub_starProjection_mem_orthogonal x
        rwa [Submodule.orthogonal_orthogonal] at this, rfl⟩
    have hdiff : (ℝ ∙ U u)ᗮ.starProjection (U x) - U ((ℝ ∙ u)ᗮ.starProjection x) ∈
        (ℝ ∙ U u)ᗮ ⊓ ((ℝ ∙ U u)ᗮ)ᗮ := by
      refine ⟨(ℝ ∙ U u)ᗮ.sub_mem (Submodule.starProjection_apply_mem _ _) hm, ?_⟩
      rw [show (ℝ ∙ U u)ᗮ.starProjection (U x) - U ((ℝ ∙ u)ᗮ.starProjection x) =
          (U x - U ((ℝ ∙ u)ᗮ.starProjection x)) - (U x - (ℝ ∙ U u)ᗮ.starProjection (U x)) by abel]
      exact ((ℝ ∙ U u)ᗮ)ᗮ.sub_mem ho ((ℝ ∙ U u)ᗮ.sub_starProjection_mem_orthogonal (U x))
    rw [inf_orthogonal_eq_bot, Submodule.mem_bot] at hdiff; exact (sub_eq_zero.mp hdiff).symm
  have hpre : V.symm.toMeasurableEquiv ⁻¹'
      (Subtype.val ⁻¹' ((ℝ ∙ u)ᗮ.starProjection '' (K : Set E))) =
      Subtype.val ⁻¹' ((ℝ ∙ U u)ᗮ.starProjection ''
        ((K.map U.toContinuousLinearEquiv.toContinuousLinearMap : ConvexBody F) : Set F)) := by
    ext y; simp only [Set.mem_preimage, LinearIsometryEquiv.coe_toMeasurableEquiv, Set.mem_image,
      coe_map, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨U x, ⟨x, hx, rfl⟩, by
        rw [← hstar x, hxy]; exact U.apply_symm_apply y.1⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, by
        change (ℝ ∙ u)ᗮ.starProjection x = U.symm (y : F)
        apply U.injective; rw [U.apply_symm_apply, hstar x, hxy]⟩⟩
  rw [← hpre, measureReal_def, measureReal_def,
    V.symm.measurePreserving.measure_preimage_equiv (f := V.symm.toMeasurableEquiv)]

/-- Equivariance of `ConvexBody.projectionBody` under linear isometric equivalences. -/
theorem projectionBody_map_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (U : E ≃ₗᵢ[ℝ] F) (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) :
    (K.map U.toContinuousLinearEquiv.toContinuousLinearMap).projectionBody (by
      obtain ⟨x, hx⟩ := hK; refine ⟨U x, ?_⟩
      rw [coe_map]; change U x ∈ interior (U.toHomeomorph '' (K : Set E))
      rw [← U.toHomeomorph.image_interior]; exact ⟨x, hx, rfl⟩) =
      (K.projectionBody hK).map U.toContinuousLinearEquiv.toContinuousLinearMap := by
  refine eq_iff_innerSupportFun_eq.mpr (funext fun w ↦ ?_)
  rw [innerSupportFun_projectionBody]
  have hmap : ((K.projectionBody hK).map
      U.toContinuousLinearEquiv.toContinuousLinearMap).innerSupportFun w =
      (K.projectionBody hK).innerSupportFun (U.symm w) := by
    rw [innerSupportFun_def, innerSupportFun_def, coe_map]; congr 1; ext r
    simp only [Set.mem_image]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hx'⟩ ↦ ⟨x, hx, by simpa [← U.symm.inner_map_map] using hx'⟩,
      fun ⟨x, hx, hx'⟩ ↦ ⟨U x, ⟨x, hx, rfl⟩, by simpa [← U.symm.inner_map_map] using hx'⟩⟩
  rw [hmap, innerSupportFun_projectionBody,
    ← projArea_map_linearIsometryEquiv U K (U.symm w), U.apply_symm_apply]

/-- Compatibility between `ConvexBody.projVol` along `orthHyperplaneProj hv` and
`ConvexBody.projArea` for a unit vector `v` in `EuclideanSpace ℝ (Fin n)`. -/
theorem projVol_orthHyperplane_eq_projArea {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    K.projVol (orthHyperplaneProj hv) = K.projArea v := by
  rw [projVol_def, projArea_def, hv, one_mul, coe_orthHyperplaneProj]
  let e := LinearIsometryEquiv.ofEq _ _ (Submodule.range_starProjection (ℝ ∙ v)ᗮ)
  have hpre : e.toMeasurableEquiv ⁻¹'
      (Subtype.val ⁻¹' ((ℝ ∙ v)ᗮ.starProjection '' (K : Set (EuclideanSpace ℝ (Fin n))))) =
      Subtype.val ⁻¹' ((ℝ ∙ v)ᗮ.starProjection '' (K : Set (EuclideanSpace ℝ (Fin n)))) := rfl
  rw [← hpre, measureReal_def, measureReal_def,
    e.measurePreserving.measure_preimage_equiv (f := e.toMeasurableEquiv)]

/-- For every polytope `P` in `EuclideanSpace ℝ (Fin n)` with nonempty interior, its projection
body `P.projectionBody hP` is an origin-symmetric zonotope. -/
theorem isOriginSymmetricZonotope_projectionBody_of_isPolytope {n : ℕ}
    (P : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hP : (interior (P : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (hP_poly : Convex.IsPolytope (P : Set (EuclideanSpace ℝ (Fin n)))) :
    (P.projectionBody hP).IsOriginSymmetricZonotope := by
  rcases n with _ | m
  · exact ⟨0, Fin.elim0, eq_iff_innerSupportFun_eq.mpr (funext fun u ↦ by
      simp [Subsingleton.elim u 0])⟩
  obtain ⟨U, hU⟩ := Convex.exists_finset_mixedSurfaceAreaMeasure_polytope_eq_sum_dirac
    (fun _ : Fin m ↦ P) (fun _ ↦ hP_poly)
  let w : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ := fun u ↦
    Convex.mixedVolume (fun _ : Fin m ↦
      ((Convex.facetBody (mem_sphere_zero_iff_norm.mp u.2) P : ConvexBody _) : Set _))
  have hw_nonneg : ∀ u, 0 ≤ w u := fun _ ↦ Convex.mixedVolume_nonneg _
  let equiv : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  refine isOriginSymmetricZonotope_iff_innerSupportFun_eq_sum_abs_inner.mpr
    ⟨U.card, fun j ↦ (w (equiv j).1 / 2) • (equiv j).1.1, fun u ↦ ?_⟩
  rw [innerSupportFun_projectionBody]
  by_cases hu : u = 0; · subst hu; simp
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let u₀ : EuclideanSpace ℝ (Fin (m + 1)) := ‖u‖⁻¹ • u
  have hu₀ : ‖u₀‖ = 1 := norm_smul_inv_norm hu
  have hu_eq : u = ‖u‖ • u₀ := by simp [u₀, smul_smul, mul_inv_cancel₀ hu_pos.ne']
  have hcauchy := cauchy_projection_formula P hu₀ (orthHyperplaneProj_apply_self hu₀)
  rw [projVol_orthHyperplane_eq_projArea P hu₀] at hcauchy
  have hperm : mixedVolume (fun r : Fin (m + 1) ↦
        if r.1 < m + 1 - 1 then P else symmSegment u₀) =
      mixedVolume (consBody (symmSegment u₀) (fun _ : Fin m ↦ P)) := by
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    rw [← mixedVolume_comp_perm (consBody (symmSegment u₀) (fun _ : Fin m ↦ P))
      (Equiv.swap ⟨0, Nat.succ_pos m⟩ last)]
    congr 1; funext r; simp only [Function.comp_apply]
    by_cases hr : r = last
    · subst hr; rw [Equiv.swap_apply_right, consBody_zero (Nat.succ_pos m)]; simp [last]
    · have hlt : r.1 < m + 1 - 1 := by have : r.1 ≠ m := fun h ↦ hr (Fin.ext h); omega
      simp only [hlt, ↓reduceIte]
      by_cases hr0 : r = ⟨0, Nat.succ_pos m⟩
      · subst hr0; have hm0 : m ≠ 0 := fun h ↦ hr (by ext; simp [last, h])
        rw [Equiv.swap_apply_left]; simp [consBody_def, hm0, last]
      · rw [Equiv.swap_apply_of_ne_of_ne hr0 hr]
        have hr0' : r.1 ≠ 0 := fun h ↦ hr0 (Fin.ext h); simp [consBody_def, hr0']
  have hcons : consBody (symmSegment u₀) (fun _ : Fin m ↦ P) =
      Fin.cons (symmSegment u₀) (fun _ : Fin m ↦ P) :=
    funext fun r ↦ Fin.cases (consBody_zero (Nat.succ_pos m) _ _) (fun _ ↦ by simp [consBody_def]) r
  have hfin_cons : (fun i : Fin (m + 1) ↦ ((Fin.cons (α := fun _ ↦
        ConvexBody (EuclideanSpace ℝ (Fin (m + 1)))) (symmSegment u₀) (fun _ : Fin m ↦ P) i :
        ConvexBody (EuclideanSpace ℝ (Fin (m + 1)))) : Set (EuclideanSpace ℝ (Fin (m + 1))))) =
      Fin.cons (symmSegment u₀ : Set _) (fun _ : Fin m ↦ (P : Set _)) :=
    funext fun j ↦ Fin.cases (by simp) (fun _ ↦ by simp) j
  rw [hperm, hcons, mixedVolume_eq_convex_mixedVolume, hfin_cons,
    Convex.mixedVolume_eq_inv_mul_integral_mixedSurfaceAreaMeasure (symmSegment u₀) (fun _ ↦ P)]
    at hcauchy
  have hcancel : ((m + 1 : ℕ) : ℝ) * (((m : ℝ) + 1)⁻¹ *
      ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        (symmSegment u₀).innerSupportFun v.1 ∂Convex.mixedSurfaceAreaMeasure (fun _ : Fin m ↦ P)) =
      ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        (symmSegment u₀).innerSupportFun v.1
          ∂Convex.mixedSurfaceAreaMeasure (fun _ : Fin m ↦ P) := by
    push_cast; rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [hcancel, hU] at hcauchy
  have hint_sum : ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      (symmSegment u₀).innerSupportFun v.1
      ∂(∑ u ∈ U, ENNReal.ofReal (w u) • Measure.dirac u) =
      ∑ v ∈ U, w v * (symmSegment u₀).innerSupportFun v.1 := by
    have hcont : Continuous fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
        (symmSegment u₀).innerSupportFun v.1 := by
      simp_rw [fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
        show (symmSegment u₀).innerSupportFun v.1 = |⟪v.1, u₀⟫| by
          rw [innerSupportFun_symmSegment, real_inner_comm]]
      exact (continuous_subtype_val.inner continuous_const).abs
    have : ∀ v, IsFiniteMeasure (ENNReal.ofReal (w v) • Measure.dirac v) := fun v ↦ ⟨by simp⟩
    rw [integral_finsetSum_measure fun v _ ↦
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw_nonneg v), smul_eq_mul]
  rw [hint_sum] at hcauchy
  rw [show P.projArea u = ‖u‖ * P.projArea u₀ by
      conv_lhs => rw [hu_eq, P.projArea_smul, abs_of_pos hu_pos],
    show P.projArea u₀ = (1 / 2 : ℝ) * (2 * P.projArea u₀) by ring, ← hcauchy]
  calc ‖u‖ * ((1 / 2 : ℝ) * ∑ v ∈ U, w v * (symmSegment u₀).innerSupportFun v.1)
      = ‖u‖ * ((1 / 2 : ℝ) * ∑ v ∈ U, w v * |⟪u₀, v.1⟫|) := by
        congr 2; exact Finset.sum_congr rfl fun v _ ↦ by rw [innerSupportFun_symmSegment]
    _ = ∑ v ∈ U, (w v / 2) * |⟪v.1, u⟫| := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by
          have hvu : ‖u‖ * |⟪u₀, v.1⟫| = |⟪v.1, u⟫| := by
            rw [← abs_of_pos hu_pos, ← abs_mul, ← real_inner_smul_left, ← hu_eq, real_inner_comm]
          rw [← hvu]; ring
    _ = ∑ v : U, (w v.1 / 2) * |⟪v.1.1, u⟫| := (Finset.sum_coe_sort U _).symm
    _ = ∑ j : Fin U.card, |⟪(w (equiv j).1 / 2) • (equiv j).1.1, u⟫| := by
        rw [← equiv.sum_comp fun v : U ↦ (w v.1 / 2) * |⟪v.1.1, u⟫|]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [real_inner_smul_left, abs_mul, abs_of_nonneg (div_nonneg (hw_nonneg _) (by norm_num))]

private lemma isCenteredZonoid_projectionBody_euclidean {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _)) :
    (K.projectionBody ⟨0, hK⟩).IsCenteredZonoid := by
  rcases n with _ | m
  · exact IsOriginSymmetricZonotope.isCenteredZonoid
      ⟨0, Fin.elim0, eq_iff_innerSupportFun_eq.mpr (funext fun u ↦ by simp [Subsingleton.elim u 0])⟩
  rw [isCenteredZonoid_iff_forall_dist_lt]; intro ε hε
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK)
  have hr_cb : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2) ⊆ (K : Set _) :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hball
  obtain ⟨R, hR_pos, hKR⟩ := K.isBounded.exists_pos_norm_le
  have hKR' : (K : Set _) ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R :=
    fun x hx ↦ mem_closedBall_zero_iff.mpr (hKR x hx)
  let C : ℝ := R ^ m * (Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1))
  have hC_nonneg : 0 ≤ C := mul_nonneg (pow_nonneg hR_pos.le _)
    (div_nonneg (Real.rpow_pos_of_pos Real.pi_pos _).le (Real.Gamma_pos_of_pos (by positivity)).le)
  have htend : Tendsto (fun δ : ℝ ↦ (1 - (1 - δ) ^ m) * C) (𝓝[>] 0) (𝓝 0) := by
    have h0 : (1 - (1 - (0 : ℝ)) ^ m) * C = 0 := by simp
    conv_rhs => rw [← h0]
    exact (by fun_prop : Continuous fun δ : ℝ ↦ (1 - (1 - δ) ^ m) * C).continuousWithinAt.tendsto
  obtain ⟨δ, hδ_lt, hδ_mem⟩ := (htend.eventually (gt_mem_nhds hε)).and
    (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) |>.exists
  have hδ0 : 0 < δ := hδ_mem.1
  have hδ1 : δ < 1 := hδ_mem.2.trans (by norm_num)
  obtain ⟨P, hP_poly, hPK_sub, hd_le⟩ := Convex.exists_polytope_subset_dist_le K
    (mul_pos hδ0 (half_pos hr_pos))
  obtain ⟨hsand1, _⟩ := smul_le_and_le_smul_of_dist_le (half_pos hr_pos) hr_cb hδ0.le hδ1 hd_le
  have hP0 : (interior (P : Set (EuclideanSpace ℝ (Fin (m + 1))))).Nonempty :=
    ⟨0, zero_mem_interior_of_smul_le (half_pos hr_pos) (by linarith) hr_cb hsand1⟩
  refine ⟨P.projectionBody hP0,
    isOriginSymmetricZonotope_projectionBody_of_isPolytope P hP0 hP_poly, ?_⟩
  rw [← isometry_radstromEmbedding.dist_eq, BoundedContinuousFunction.dist_eq_iSup]
  refine (ciSup_le fun f ↦ ?_).trans_lt hδ_lt
  let u : EuclideanSpace ℝ (Fin (m + 1)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm f.1
  have hu_norm : ‖u‖ ≤ 1 := by
    simpa [u, LinearIsometryEquiv.norm_map] using mem_closedBall_zero_iff.mp f.2
  have hsupp_eq : ∀ L : ConvexBody (EuclideanSpace ℝ (Fin (m + 1))),
      L.supportFun f.1 = L.innerSupportFun u := fun L ↦ by
    rw [show f.1 = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1))) u from
      (LinearIsometryEquiv.apply_symm_apply _ _).symm, ← L.innerSupportFun_eq_supportFun_toDual]
  rw [Real.dist_eq, radstromEmbedding_apply, radstromEmbedding_apply, hsupp_eq, hsupp_eq,
    innerSupportFun_projectionBody P hP0 u, innerSupportFun_projectionBody K ⟨0, hK⟩ u]
  have hlow : (1 - δ) ^ m * K.projArea u ≤ P.projArea u := by
    have hsm := projArea_mono hsand1 u
    rw [projArea_smul_left, abs_of_nonneg (by linarith : 0 ≤ 1 - δ),
      finrank_euclideanSpace_fin] at hsm; simpa using hsm
  have hP_le : P.projArea u ≤ K.projArea u := projArea_mono hPK_sub u
  have hK_le : K.projArea u ≤ C := by
    have h1 := projArea_le_norm_mul hR_pos.le hKR' u
    simp only [finrank_euclideanSpace_fin, Nat.add_sub_cancel] at h1
    exact h1.trans (by simpa [C] using mul_le_mul_of_nonneg_right hu_norm hC_nonneg)
  have h_nonneg : 0 ≤ (1 - (1 - δ) ^ m) * C :=
    mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))) hC_nonneg
  rw [abs_sub_le_iff]; refine ⟨by linarith, ?_⟩
  calc K.projArea u - P.projArea u ≤ (1 - (1 - δ) ^ m) * K.projArea u := by linarith
    _ ≤ (1 - (1 - δ) ^ m) * C :=
        mul_le_mul_of_nonneg_left hK_le (sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith)))

/-- **Projection Bodies Are Zonoids**: for every convex body `K` with nonempty interior in `E`,
`K.projectionBody hK` is a zonoid containing `0` in its interior. -/
theorem isCenteredZonoid_projectionBody (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) :
    (K.projectionBody hK).IsCenteredZonoid ∧ (0 : E) ∈ interior (K.projectionBody hK : Set E) := by
  refine ⟨?_, K.zero_mem_interior_projectionBody hK⟩
  obtain ⟨x₀, hx₀⟩ := hK
  let K₀ : ConvexBody E := singleton (-x₀) + K
  have hK₀ : (0 : E) ∈ interior (K₀ : Set E) := by
    rw [coe_add, coe_singleton, Set.singleton_add]
    exact interior_maximal (Set.vadd_set_mono interior_subset)
      (IsOpen.vadd isOpen_interior (-x₀)) ⟨x₀, hx₀, by simp⟩
  rw [← K.projectionBody_singleton_add ⟨x₀, hx₀⟩ (-x₀)]
  let U : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := (stdOrthonormalBasis ℝ E).repr
  let K₁ : ConvexBody (EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
    K₀.map U.toContinuousLinearEquiv.toContinuousLinearMap
  have hK₁ : (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) ∈ interior (K₁ : Set _) :=
    K₀.zero_mem_interior_map_linearIsometryEquiv' U hK₀
  have heq : K₀.projectionBody ⟨0, hK₀⟩ =
      (K₁.projectionBody ⟨0, hK₁⟩).map U.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    rw [projectionBody_map_linearIsometryEquiv U K₀ ⟨0, hK₀⟩]; ext x; simp [coe_map, Set.mem_image]
  rw [heq]; exact (isCenteredZonoid_projectionBody_euclidean K₁ hK₁).map _

end ProjectionBody

/-! ### Section 3: Zonoid Witnesses -/

section Witnesses

/-- Negative witness in any `[Nontrivial E]`: `singleton v + closedBall 0 1` (`v ≠ 0`) is not
a zonoid. -/
theorem not_isCenteredZonoid_singleton_add_closedBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {v : E} (hv : v ≠ 0) :
    ¬ (singleton v + closedBall (0 : E) 1 zero_le_one).IsCenteredZonoid := by
  intro hzon
  have hy : v + ‖v‖⁻¹ • v ∈ singleton v + closedBall (0 : E) 1 zero_le_one := by
    rw [← SetLike.mem_coe, coe_add, coe_singleton, coe_closedBall, Set.singleton_add]
    exact ⟨‖v‖⁻¹ • v, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]), rfl⟩
  have hny := hzon.isOriginSymmetric.neg_mem hy
  rw [← SetLike.mem_coe, coe_add, coe_singleton, coe_closedBall, Set.singleton_add] at hny
  rcases hny with ⟨z, hz, hzy⟩
  have hnorm_z : ‖z‖ ≤ 1 := by simpa using hz
  have hnorm_eq : z = -((2 : ℝ) • v + ‖v‖⁻¹ • v) := by
    have h1 : v + z = -(v + ‖v‖⁻¹ • v) := hzy
    rw [← add_right_inj v, h1, two_smul]; abel
  have hz_norm_val : ‖z‖ = 2 * ‖v‖ + 1 := by
    rw [hnorm_eq, norm_neg, ← add_smul, norm_smul, Real.norm_of_nonneg (by positivity), add_mul,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  linarith [norm_pos_iff.mpr hv]

/-- Origin-symmetric negative witness in `EuclideanSpace ℝ (Fin 3)`:
`euclideanUnitCrosspolytope 3` is not a zonoid. -/
theorem not_isCenteredZonoid_euclideanUnitCrosspolytope_three :
    ¬ (euclideanUnitCrosspolytope 3).IsCenteredZonoid := by
  intro hzon
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, -1]
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -1, 1]
  let z : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 1, 1]
  have hC_le_one : ∀ u : EuclideanSpace ℝ (Fin 3), (∀ i, |u i| ≤ 1) →
      (euclideanUnitCrosspolytope 3).innerSupportFun u ≤ 1 := fun u hu ↦ by
    refine (euclideanUnitCrosspolytope 3).innerSupportFun_le_iff.mpr fun v hv ↦ ?_
    rw [mem_euclideanUnitCrosspolytope] at hv
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, conj_trivial]
    calc ∑ i : Fin 3, v i * u i ≤ ∑ i : Fin 3, |v i| * |u i| :=
          Finset.sum_le_sum fun i _ ↦ abs_mul (v i) (u i) ▸ le_abs_self _
      _ ≤ ∑ i : Fin 3, |v i| * 1 := by gcongr with i; exact hu i
      _ ≤ 1 := by simpa using hv
  have h1 : (euclideanUnitCrosspolytope 3).innerSupportFun (x + y + z) ≤ 1 :=
    hC_le_one _ fun i ↦ by fin_cases i <;> simp [x, y, z]
  have h2 : (euclideanUnitCrosspolytope 3).innerSupportFun x ≤ 1 :=
    hC_le_one _ fun i ↦ by fin_cases i <;> simp [x]
  have h3 : (euclideanUnitCrosspolytope 3).innerSupportFun y ≤ 1 :=
    hC_le_one _ fun i ↦ by fin_cases i <;> simp [y]
  have h4 : (euclideanUnitCrosspolytope 3).innerSupportFun z ≤ 1 :=
    hC_le_one _ fun i ↦ by fin_cases i <;> simp [z]
  have hge2 : ∀ (k : Fin 3) (u : EuclideanSpace ℝ (Fin 3)), 2 ≤ u k →
      2 ≤ (euclideanUnitCrosspolytope 3).innerSupportFun u := fun k u huk ↦ by
    let ek : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single k 1
    have hek : ek ∈ euclideanUnitCrosspolytope 3 := by
      rw [mem_euclideanUnitCrosspolytope]
      have : (∑ i : Fin 3, |ek i|) = 1 := by fin_cases k <;> simp [ek, Fin.sum_univ_three]
      linarith
    have hle := (euclideanUnitCrosspolytope 3).inner_le_innerSupportFun u hek
    have hinner : ⟪ek, u⟫ = u k := by simp [ek, EuclideanSpace.inner_single_left]
    linarith
  have hxy : 2 ≤ (euclideanUnitCrosspolytope 3).innerSupportFun (x + y) :=
    hge2 0 (x + y) (by simp [x, y]; norm_num)
  have hyz : 2 ≤ (euclideanUnitCrosspolytope 3).innerSupportFun (y + z) :=
    hge2 2 (y + z) (by simp [y, z]; norm_num)
  have hzx : 2 ≤ (euclideanUnitCrosspolytope 3).innerSupportFun (z + x) :=
    hge2 1 (z + x) (by simp [z, x]; norm_num)
  linarith [hzon.innerSupportFun_hlawka_le x y z]

/-- Positive and polarity-obstruction witness in `EuclideanSpace ℝ (Fin 3)`: `euclideanUnitCube 3`
is an origin-symmetric zonotope and zonoid, whereas its polar body is not a zonoid. -/
theorem euclideanUnitCube_three_zonoid_witness :
    (euclideanUnitCube 3).IsOriginSymmetricZonotope ∧ (euclideanUnitCube 3).IsCenteredZonoid ∧
      ¬ ((euclideanUnitCube 3).polarBody
          (zero_mem_interior_euclideanUnitCube 3)).IsCenteredZonoid := by
  rw [polarBody_euclideanUnitCube]
  exact ⟨isOriginSymmetricZonotope_euclideanUnitCube 3, isCenteredZonoid_euclideanUnitCube 3,
    not_isCenteredZonoid_euclideanUnitCrosspolytope_three⟩

end Witnesses

end ConvexBody
