module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Weighted Orthogonal Projections, Subspace Coercivity, and Connected Graph Laplacian Surjectivity

This module develops positive-semidefinite weighted seminorms on real inner product spaces,
weighted sums of orthogonal projections, Rayleigh-quotient subspace coercivity and
positive-eigenspace duality inequalities, and finite-graph closed-neighborhood combinatorics
together with zero-sum surjectivity of the connected graph Laplacian.

## Main declarations

* `ContinuousLinearMap.weightedNormSq`, `ContinuousLinearMap.weightedNorm`: quadratic form
  `⟪x, W x⟫_ℝ` and weighted seminorm `√⟪x, W x⟫_ℝ` associated with `W : H →L[ℝ] H`.
* `ContinuousLinearMap.sq_inner_apply_le_weightedNormSq_mul`,
  `ContinuousLinearMap.apply_eq_zero_iff_weightedNormSq_eq_zero`,
  `ContinuousLinearMap.weightedNorm_eq_zero_iff`: PSD Cauchy--Schwarz and kernel characterization.
* `ContinuousLinearMap.weightedProjSum`, `ContinuousLinearMap.isSymmetric_weightedProjSum`,
  `ContinuousLinearMap.weightedNormSq_weightedProjSum_eq`,
  `ContinuousLinearMap.weightedProjSum_apply_eq_zero_iff`,
  `ContinuousLinearMap.weightedProjSum_apply_eq_zero_iff_mem_orthogonal_iSup`,
  `ContinuousLinearMap.ker_weightedProjSum_eq_orthogonal_iSup`,
  `ContinuousLinearMap.range_weightedProjSum_eq_iSup`: weighted sums of orthogonal projections and
  their kernel and range characterizations.
* `ContinuousLinearMap.subspaceMinEigenvalue`,
  `ContinuousLinearMap.exists_mem_sphere_inner_eq_subspaceMinEigenvalue`,
  `ContinuousLinearMap.subspaceMinEigenvalue_mul_norm_sq_le`,
  `ContinuousLinearMap.subspaceMinEigenvalue_pos_of_pos_on_ne_zero`,
  `ContinuousLinearMap.subspaceMinEigenvalue_weightedProjSum_pos`: Rayleigh-quotient coercivity.
* `ContinuousLinearMap.weightedNormSq_eq_starProjection`,
  `ContinuousLinearMap.norm_starProjection_sq_le_div_weightedNormSq`,
  `ContinuousLinearMap.abs_inner_le_div_sqrt_mul_weightedNorm`,
  `ContinuousLinearMap.weightedNormSq_weightedProjSum_eq_starProjection`,
  `ContinuousLinearMap.norm_starProjection_iSup_sq_le_div_weightedNormSq`,
  `ContinuousLinearMap.abs_inner_le_div_sqrt_subspaceMinEigenvalue_mul_weightedNorm`,
  `ContinuousLinearMap.exists_weightedProjSum_subspaceMinEigenvalue_pos`: positive-eigenspace
  duality inequalities and `ℝ²` non-vacuity witness.
* `SimpleGraph.closedNeighborhood`, `SimpleGraph.maxClosedNeighborhoodCard`,
  `SimpleGraph.degreeReciprocalWeight`,
  `SimpleGraph.sum_degreeReciprocalWeight_closedNeighborhood_le_one`,
  `SimpleGraph.sum_closedNeighborhood_comm`: closed neighborhoods and degree-reciprocal weights.
* `SimpleGraph.lapMatrix_apply_eq_zero_of_not_mem_closedNeighborhood`,
  `SimpleGraph.sum_closedNeighborhood_lapMatrix_eq_zero`,
  `SimpleGraph.exists_lapMatrix_mulVec_eq_of_sum_eq_zero`,
  `SimpleGraph.exists_lapMatrix_sum_smul_eq_of_sum_eq_zero`,
  `SimpleGraph.not_exists_lapMatrix_bot_finTwo_mulVec_eq`: connected graph Laplacian surjectivity
  and disconnected two-vertex sharpness counterexample.
-/

@[expose] public section
noncomputable section

open scoped InnerProductSpace Matrix

namespace ContinuousLinearMap

section WeightedSeminorm

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The quadratic form `x ↦ ⟪x, W x⟫_ℝ` associated with a continuous linear operator `W` on a real
inner product space. -/
def weightedNormSq (W : H →L[ℝ] H) (x : H) : ℝ :=
  ⟪x, W x⟫_ℝ

theorem weightedNormSq_def (W : H →L[ℝ] H) (x : H) : weightedNormSq W x = ⟪x, W x⟫_ℝ :=
  rfl

/-- The weighted seminorm `x ↦ √⟪x, W x⟫_ℝ` associated with a continuous linear operator `W` on a
real inner product space. -/
def weightedNorm (W : H →L[ℝ] H) (x : H) : ℝ :=
  Real.sqrt (weightedNormSq W x)

theorem weightedNorm_def (W : H →L[ℝ] H) (x : H) :
    weightedNorm W x = Real.sqrt (weightedNormSq W x) :=
  rfl

/-- The weighted seminorm is always nonnegative. -/
theorem weightedNorm_nonneg (W : H →L[ℝ] H) (x : H) : 0 ≤ weightedNorm W x :=
  Real.sqrt_nonneg _

/-- Squaring `weightedNorm W x` recovers `weightedNormSq W x` when the quadratic form is
nonnegative at `x`. -/
theorem sq_weightedNorm {W : H →L[ℝ] H} {x : H} (hx : 0 ≤ weightedNormSq W x) :
    weightedNorm W x ^ 2 = weightedNormSq W x :=
  Real.sq_sqrt hx

/-- The weighted quadratic form vanishes at `0`. -/
@[simp, grind =]
theorem weightedNormSq_zero (W : H →L[ℝ] H) : weightedNormSq W 0 = 0 := by
  simp [weightedNormSq_def]

/-- The weighted seminorm vanishes at `0`. -/
@[simp, grind =]
theorem weightedNorm_zero (W : H →L[ℝ] H) : weightedNorm W 0 = 0 := by
  simp [weightedNorm_def]

/-- Scalar homogeneity of degree `2` for the weighted quadratic form. -/
theorem weightedNormSq_smul (W : H →L[ℝ] H) (c : ℝ) (x : H) :
    weightedNormSq W (c • x) = c ^ 2 * weightedNormSq W x := by
  simp only [weightedNormSq_def, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  ring

/-- Absolute homogeneity of the weighted seminorm. -/
theorem weightedNorm_smul (W : H →L[ℝ] H) (c : ℝ) (x : H) :
    weightedNorm W (c • x) = |c| * weightedNorm W x := by
  rw [weightedNorm_def, weightedNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    ← weightedNorm_def]

/-- Cauchy--Schwarz inequality for the bilinear form `(x, y) ↦ ⟪x, W y⟫_ℝ` of a symmetric positive
semidefinite operator `W`. -/
theorem sq_inner_apply_le_weightedNormSq_mul {W : H →L[ℝ] H} (hSymm : W.IsSymmetric)
    (hPSD : ∀ u, 0 ≤ ⟪u, W u⟫_ℝ) (x y : H) :
    ⟪x, W y⟫_ℝ ^ 2 ≤ weightedNormSq W x * weightedNormSq W y := by
  have hquad : ∀ t : ℝ,
      0 ≤ ⟪y, W y⟫_ℝ * t ^ 2 + 2 * ⟪x, W y⟫_ℝ * t + ⟪x, W x⟫_ℝ := by
    intro t
    have hnonneg := hPSD (x + t • y)
    have hxy : ⟪y, W x⟫_ℝ = ⟪x, W y⟫_ℝ := by
      rw [real_inner_comm, hSymm.apply_clm x y]
    have hexp : ⟪x + t • y, W (x + t • y)⟫_ℝ =
        ⟪y, W y⟫_ℝ * t ^ 2 + 2 * ⟪x, W y⟫_ℝ * t + ⟪x, W x⟫_ℝ := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, hxy]
      ring
    linarith
  simp only [weightedNormSq_def]
  by_cases hy : ⟪y, W y⟫_ℝ = 0
  · have hb : ⟪x, W y⟫_ℝ = 0 := by
      by_contra hne
      have hval := hquad (-(⟪x, W x⟫_ℝ + 1) / (2 * ⟪x, W y⟫_ℝ))
      rw [hy, zero_mul, zero_add] at hval
      have h2ne : 2 * ⟪x, W y⟫_ℝ ≠ 0 := mul_ne_zero two_ne_zero hne
      have hcancel :
          2 * ⟪x, W y⟫_ℝ * (-(⟪x, W x⟫_ℝ + 1) / (2 * ⟪x, W y⟫_ℝ)) = -(⟪x, W x⟫_ℝ + 1) :=
        mul_div_cancel₀ _ h2ne
      linarith
    rw [hb, hy]
    norm_num
  · have hy_pos : 0 < ⟪y, W y⟫_ℝ := lt_of_le_of_ne (hPSD y) (Ne.symm hy)
    have hval := hquad (-⟪x, W y⟫_ℝ / ⟪y, W y⟫_ℝ)
    have hsimp :
        ⟪y, W y⟫_ℝ * (-⟪x, W y⟫_ℝ / ⟪y, W y⟫_ℝ) ^ 2 +
            2 * ⟪x, W y⟫_ℝ * (-⟪x, W y⟫_ℝ / ⟪y, W y⟫_ℝ) + ⟪x, W x⟫_ℝ =
          (⟪x, W x⟫_ℝ * ⟪y, W y⟫_ℝ - ⟪x, W y⟫_ℝ ^ 2) / ⟪y, W y⟫_ℝ := by
      field_simp [hy]
      ring
    rw [hsimp, div_nonneg_iff] at hval
    rcases hval with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

end WeightedSeminorm

section WeightedSeminormNormed

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For a symmetric positive semidefinite operator `W` on a real inner product space, `W x = 0`
if and only if `weightedNormSq W x = 0`. -/
theorem apply_eq_zero_iff_weightedNormSq_eq_zero {W : H →L[ℝ] H} (hSymm : W.IsSymmetric)
    (hPSD : ∀ u, 0 ≤ ⟪u, W u⟫_ℝ) {x : H} :
    W x = 0 ↔ weightedNormSq W x = 0 := by
  constructor
  · intro hx
    simp [weightedNormSq_def, hx]
  · intro hx
    have hcs := sq_inner_apply_le_weightedNormSq_mul hSymm hPSD x (W x)
    rw [hx, zero_mul] at hcs
    have hinner : ⟪x, W (W x)⟫_ℝ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
    rw [← hSymm.apply_clm x (W x)] at hinner
    exact inner_self_eq_zero.mp hinner

/-- For a symmetric positive semidefinite operator `W` on a real inner product space,
`weightedNorm W x = 0` if and only if `W x = 0`. -/
theorem weightedNorm_eq_zero_iff {W : H →L[ℝ] H} (hSymm : W.IsSymmetric)
    (hPSD : ∀ u, 0 ≤ ⟪u, W u⟫_ℝ) {x : H} :
    weightedNorm W x = 0 ↔ W x = 0 := by
  rw [weightedNorm_def, Real.sqrt_eq_zero (show 0 ≤ weightedNormSq W x from hPSD x),
    ← apply_eq_zero_iff_weightedNormSq_eq_zero hSymm hPSD]

end WeightedSeminormNormed

section WeightedProjSum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ι : Type*} [Fintype ι]

/-- The weighted sum `∑ i, w i • P_{S i}` of orthogonal projections onto a finite family of
subspaces `S i`. -/
def weightedProjSum (w : ι → ℝ) (S : ι → Submodule ℝ H)
    [∀ i, (S i).HasOrthogonalProjection] : H →L[ℝ] H :=
  ∑ i : ι, w i • (S i).starProjection

theorem weightedProjSum_def (w : ι → ℝ) (S : ι → Submodule ℝ H)
    [∀ i, (S i).HasOrthogonalProjection] :
    weightedProjSum w S = ∑ i : ι, w i • (S i).starProjection :=
  rfl

@[simp, grind =]
theorem weightedProjSum_apply (w : ι → ℝ) (S : ι → Submodule ℝ H)
    [∀ i, (S i).HasOrthogonalProjection] (x : H) :
    weightedProjSum w S x = ∑ i : ι, w i • (S i).starProjection x := by
  simp [weightedProjSum_def]

/-- Any real-weighted sum of orthogonal projections is symmetric. -/
theorem isSymmetric_weightedProjSum (w : ι → ℝ) (S : ι → Submodule ℝ H)
    [∀ i, (S i).HasOrthogonalProjection] :
    (weightedProjSum w S).IsSymmetric := by
  intro u v
  simp only [coe_coe, weightedProjSum_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Submodule.inner_starProjection_left_eq_right]

/-- The quadratic form of `weightedProjSum w S` decomposes as the weighted sum of squared norms of
the orthogonal projections. -/
theorem weightedNormSq_weightedProjSum_eq (w : ι → ℝ) (S : ι → Submodule ℝ H)
    [∀ i, (S i).HasOrthogonalProjection] (x : H) :
    weightedNormSq (weightedProjSum w S) x = ∑ i : ι, w i * ‖(S i).starProjection x‖ ^ 2 := by
  simp only [weightedNormSq_def, weightedProjSum_apply, inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hproj : ⟪x, (S i).starProjection x⟫_ℝ = ‖(S i).starProjection x‖ ^ 2 := by
    have hsub : ⟪x - (S i).starProjection x, (S i).starProjection x⟫_ℝ = 0 :=
      Submodule.starProjection_inner_eq_zero x _ ((S i).starProjection_apply_mem x)
    rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at hsub
    exact hsub
  rw [hproj]

/-- A nonnegatively weighted sum of orthogonal projections has a nonnegative quadratic form. -/
theorem weightedNormSq_weightedProjSum_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (S : ι → Submodule ℝ H) [∀ i, (S i).HasOrthogonalProjection] (x : H) :
    0 ≤ weightedNormSq (weightedProjSum w S) x := by
  rw [weightedNormSq_weightedProjSum_eq]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)

/-- For strictly positive weights, `weightedProjSum w S x = 0` if and only if every individual
orthogonal projection `(S i).starProjection x` vanishes. -/
theorem weightedProjSum_apply_eq_zero_iff {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (S : ι → Submodule ℝ H) [∀ i, (S i).HasOrthogonalProjection] {x : H} :
    weightedProjSum w S x = 0 ↔ ∀ i, (S i).starProjection x = 0 := by
  have hPSD : ∀ u, 0 ≤ ⟪u, weightedProjSum w S u⟫_ℝ :=
    weightedNormSq_weightedProjSum_nonneg (fun i ↦ (hw i).le) S
  rw [apply_eq_zero_iff_weightedNormSq_eq_zero (isSymmetric_weightedProjSum w S) hPSD,
    weightedNormSq_weightedProjSum_eq,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg _))]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ i)
    have hsq : ‖(S i).starProjection x‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hi).resolve_left (hw i).ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h i _
    simp [h i]

/-- For strictly positive weights, `weightedProjSum w S x = 0` if and only if `x` is orthogonal
to the supremum `⨆ i, S i`. -/
theorem weightedProjSum_apply_eq_zero_iff_mem_orthogonal_iSup {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (S : ι → Submodule ℝ H) [∀ i, (S i).HasOrthogonalProjection] {x : H} :
    weightedProjSum w S x = 0 ↔ x ∈ (⨆ i, S i)ᗮ := by
  rw [weightedProjSum_apply_eq_zero_iff hw, ← Submodule.iInf_orthogonal, Submodule.mem_iInf]
  exact forall_congr' fun i ↦ Submodule.starProjection_apply_eq_zero_iff (S i)

/-- For strictly positive weights, the kernel of `weightedProjSum w S` equals `(⨆ i, S i)ᗮ`. -/
theorem ker_weightedProjSum_eq_orthogonal_iSup {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (S : ι → Submodule ℝ H) [∀ i, (S i).HasOrthogonalProjection] :
    LinearMap.ker (weightedProjSum w S).toLinearMap = (⨆ i, S i)ᗮ := by
  ext x
  exact weightedProjSum_apply_eq_zero_iff_mem_orthogonal_iSup hw S

/-- On a finite-dimensional real inner product space, the range of a positively weighted sum of
orthogonal projections equals `⨆ i, S i`. -/
theorem range_weightedProjSum_eq_iSup [FiniteDimensional ℝ H] {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (S : ι → Submodule ℝ H) [∀ i, (S i).HasOrthogonalProjection] :
    LinearMap.range (weightedProjSum w S).toLinearMap = ⨆ i, S i := by
  have hsymm : (weightedProjSum w S).toLinearMap.IsSymmetric := isSymmetric_weightedProjSum w S
  have hker := ker_weightedProjSum_eq_orthogonal_iSup hw S
  calc LinearMap.range (weightedProjSum w S).toLinearMap
      = LinearMap.range (weightedProjSum w S).toLinearMap.adjoint := by
        rw [hsymm.adjoint_eq]
    _ = (LinearMap.ker (weightedProjSum w S).toLinearMap)ᗮ :=
        (LinearMap.orthogonal_ker (weightedProjSum w S).toLinearMap).symm
    _ = (⨆ i, S i)ᗮᗮ := by rw [hker]
    _ = ⨆ i, S i := Submodule.orthogonal_orthogonal (⨆ i, S i)

end WeightedProjSum

section SubspaceCoercivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The infimum of the Rayleigh quotient `u ↦ ⟪u, W u⟫_ℝ` over unit vectors in a subspace `K`. -/
def subspaceMinEigenvalue (W : H →L[ℝ] H) (K : Submodule ℝ H) : ℝ :=
  sInf ((fun u : H ↦ ⟪u, W u⟫_ℝ) '' ((K : Set H) ∩ Metric.sphere 0 1))

theorem subspaceMinEigenvalue_def (W : H →L[ℝ] H) (K : Submodule ℝ H) :
    subspaceMinEigenvalue W K =
      sInf ((fun u : H ↦ ⟪u, W u⟫_ℝ) '' ((K : Set H) ∩ Metric.sphere 0 1)) :=
  rfl

/-- The intersection of a subspace `K` with the unit sphere is nonempty if and only if `K` is
nontrivial. -/
theorem nonempty_coe_inter_sphere_iff_nontrivial (K : Submodule ℝ H) :
    ((K : Set H) ∩ Metric.sphere (0 : H) 1).Nonempty ↔ Nontrivial K := by
  constructor
  · rintro ⟨u, huK, huS⟩
    rw [Metric.mem_sphere, dist_zero_right] at huS
    have hu0 : u ≠ 0 := fun h ↦ by simp [h] at huS
    exact ⟨⟨⟨u, huK⟩, 0, fun h ↦ hu0 (congrArg Subtype.val h)⟩⟩
  · intro hN
    obtain ⟨⟨v, hvK⟩, hv0⟩ := exists_ne (0 : K)
    have hv' : v ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
    refine ⟨‖v‖⁻¹ • v, K.smul_mem ‖v‖⁻¹ hvK, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv')]

/-- In a finite-dimensional real inner product space, the unit sphere of any subspace `K` is
compact. -/
theorem isCompact_coe_inter_sphere [FiniteDimensional ℝ H] (K : Submodule ℝ H) :
    IsCompact ((K : Set H) ∩ Metric.sphere (0 : H) 1) :=
  (isCompact_sphere (0 : H) 1).inter_left K.isClosed_of_finiteDimensional

/-- In a finite-dimensional real inner product space, the infimum `subspaceMinEigenvalue W K` is
attained at a unit vector in any nontrivial subspace `K`. -/
theorem exists_mem_sphere_inner_eq_subspaceMinEigenvalue [FiniteDimensional ℝ H]
    (W : H →L[ℝ] H) (K : Submodule ℝ H) [Nontrivial K] :
    ∃ u ∈ K, ‖u‖ = 1 ∧ ⟪u, W u⟫_ℝ = subspaceMinEigenvalue W K := by
  have hcomp : IsCompact ((K : Set H) ∩ Metric.sphere (0 : H) 1) :=
    isCompact_coe_inter_sphere K
  have hne : ((K : Set H) ∩ Metric.sphere (0 : H) 1).Nonempty :=
    (nonempty_coe_inter_sphere_iff_nontrivial K).mpr inferInstance
  have hcont : Continuous (fun u : H ↦ ⟪u, W u⟫_ℝ) := continuous_id.inner W.continuous
  have hmem :
      subspaceMinEigenvalue W K ∈
        (fun u : H ↦ ⟪u, W u⟫_ℝ) '' ((K : Set H) ∩ Metric.sphere 0 1) :=
    (hcomp.image hcont).sInf_mem (hne.image _)
  rcases hmem with ⟨u, ⟨huK, huS⟩, hu_eq⟩
  rw [Metric.mem_sphere, dist_zero_right] at huS
  exact ⟨u, huK, huS, hu_eq⟩

/-- Subspace coercivity inequality: every vector `u ∈ K` satisfies
`subspaceMinEigenvalue W K * ‖u‖ ^ 2 ≤ ⟪u, W u⟫_ℝ`. -/
theorem subspaceMinEigenvalue_mul_norm_sq_le [FiniteDimensional ℝ H] (W : H →L[ℝ] H)
    (K : Submodule ℝ H) {u : H} (hu : u ∈ K) :
    subspaceMinEigenvalue W K * ‖u‖ ^ 2 ≤ ⟪u, W u⟫_ℝ := by
  by_cases hu0 : u = 0
  · simp [hu0]
  · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hcomp : IsCompact ((K : Set H) ∩ Metric.sphere (0 : H) 1) :=
      isCompact_coe_inter_sphere K
    have hcont : Continuous (fun v : H ↦ ⟪v, W v⟫_ℝ) := continuous_id.inner W.continuous
    have hbdd :
        BddBelow ((fun v : H ↦ ⟪v, W v⟫_ℝ) '' ((K : Set H) ∩ Metric.sphere 0 1)) :=
      (hcomp.image hcont).bddBelow
    set v : H := ‖u‖⁻¹ • u
    have hvK : v ∈ K := K.smul_mem ‖u‖⁻¹ hu
    have hvS : v ∈ Metric.sphere (0 : H) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hnorm_pos.ne']
    have hle : subspaceMinEigenvalue W K ≤ ⟪v, W v⟫_ℝ :=
      csInf_le hbdd ⟨v, ⟨hvK, hvS⟩, rfl⟩
    have hv_quad : ⟪v, W v⟫_ℝ = (‖u‖⁻¹) ^ 2 * ⟪u, W u⟫_ℝ :=
      weightedNormSq_smul W ‖u‖⁻¹ u
    rw [hv_quad] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖u‖)
    have hcancel : (‖u‖⁻¹) ^ 2 * ⟪u, W u⟫_ℝ * ‖u‖ ^ 2 = ⟪u, W u⟫_ℝ := by
      field_simp [hnorm_pos.ne']
    linarith

/-- If `⟪u, W u⟫_ℝ > 0` for every nonzero `u ∈ K` in a nontrivial subspace `K` of a
finite-dimensional real inner product space, then `0 < subspaceMinEigenvalue W K`. -/
theorem subspaceMinEigenvalue_pos_of_pos_on_ne_zero [FiniteDimensional ℝ H] (W : H →L[ℝ] H)
    (K : Submodule ℝ H) [Nontrivial K] (hpos : ∀ u ∈ K, u ≠ 0 → 0 < ⟪u, W u⟫_ℝ) :
    0 < subspaceMinEigenvalue W K := by
  obtain ⟨u, huK, hu_norm, hu_eq⟩ := exists_mem_sphere_inner_eq_subspaceMinEigenvalue W K
  rw [← hu_eq]
  exact hpos u huK (fun h ↦ by simp [h] at hu_norm)

/-- On a finite-dimensional real inner product space, a positively weighted sum of orthogonal
projections has strictly positive minimum Rayleigh quotient on `⨆ i, S i` whenever `⨆ i, S i`
is nontrivial. -/
theorem subspaceMinEigenvalue_weightedProjSum_pos [FiniteDimensional ℝ H] {ι : Type*} [Fintype ι]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (S : ι → Submodule ℝ H)
    [∀ i, (S i).HasOrthogonalProjection] [Nontrivial ↥(⨆ i, S i)] :
    0 < subspaceMinEigenvalue (weightedProjSum w S) (⨆ i, S i) := by
  refine subspaceMinEigenvalue_pos_of_pos_on_ne_zero (weightedProjSum w S) (⨆ i, S i)
    fun u hu hu0 ↦ ?_
  have hnonneg : 0 ≤ ⟪u, weightedProjSum w S u⟫_ℝ :=
    weightedNormSq_weightedProjSum_nonneg (fun i ↦ (hw i).le) S u
  refine lt_of_le_of_ne hnonneg fun hzero ↦ ?_
  have hPSD : ∀ v, 0 ≤ ⟪v, weightedProjSum w S v⟫_ℝ :=
    weightedNormSq_weightedProjSum_nonneg (fun i ↦ (hw i).le) S
  have hWu : weightedProjSum w S u = 0 :=
    (apply_eq_zero_iff_weightedNormSq_eq_zero (isSymmetric_weightedProjSum w S) hPSD).mpr
      hzero.symm
  have hu_orth : u ∈ (⨆ i, S i)ᗮ :=
    (weightedProjSum_apply_eq_zero_iff_mem_orthogonal_iSup hw S).mp hWu
  exact hu0 (inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hu hu_orth))

end SubspaceCoercivity

section DualityInequalities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If a symmetric operator `W` vanishes on `Kᗮ`, then its quadratic form depends only on the
orthogonal projection onto `K`. -/
theorem weightedNormSq_eq_starProjection {W : H →L[ℝ] H} {K : Submodule ℝ H}
    [K.HasOrthogonalProjection] (hSymm : W.IsSymmetric) (hKer : ∀ u ∈ Kᗮ, W u = 0) (g : H) :
    weightedNormSq W g = weightedNormSq W (K.starProjection g) := by
  set p : H := K.starProjection g
  set q : H := g - p
  have hWq : W q = 0 := hKer q (K.sub_starProjection_mem_orthogonal g)
  have hg : g = p + q := (add_sub_cancel p g).symm
  have hWg : W g = W p := by
    rw [hg, map_add, hWq, add_zero]
  have hqWp : ⟪q, W p⟫_ℝ = 0 := by
    rw [← hSymm.apply_clm q p, hWq, inner_zero_left]
  simp only [weightedNormSq_def]
  conv_lhs => rw [hWg, hg]
  rw [inner_add_left, hqWp, add_zero]

/-- Elementary squared-norm bound on `K.starProjection g` in terms of `weightedNormSq W g` and a
subspace coercivity constant `lam > 0`. -/
theorem norm_starProjection_sq_le_div_weightedNormSq {W : H →L[ℝ] H} {K : Submodule ℝ H}
    [K.HasOrthogonalProjection] (hSymm : W.IsSymmetric) (hKer : ∀ u ∈ Kᗮ, W u = 0)
    {lam : ℝ} (hlam : 0 < lam) (hCoerc : ∀ v ∈ K, lam * ‖v‖ ^ 2 ≤ ⟪v, W v⟫_ℝ) (g : H) :
    ‖K.starProjection g‖ ^ 2 ≤ weightedNormSq W g / lam := by
  rw [le_div_iff₀ hlam, mul_comm, weightedNormSq_eq_starProjection hSymm hKer g]
  exact hCoerc (K.starProjection g) (K.starProjection_apply_mem g)

/-- Positive-eigenspace duality inequality: for every `u ∈ K`,
`|⟪g, u⟫_ℝ| ≤ (‖u‖ / √lam) * weightedNorm W g`. -/
theorem abs_inner_le_div_sqrt_mul_weightedNorm {W : H →L[ℝ] H} {K : Submodule ℝ H}
    [K.HasOrthogonalProjection] (hSymm : W.IsSymmetric) (hKer : ∀ u ∈ Kᗮ, W u = 0)
    {lam : ℝ} (hlam : 0 < lam) (hCoerc : ∀ v ∈ K, lam * ‖v‖ ^ 2 ≤ ⟪v, W v⟫_ℝ) (g : H)
    {u : H} (hu : u ∈ K) :
    |⟪g, u⟫_ℝ| ≤ (‖u‖ / Real.sqrt lam) * weightedNorm W g := by
  have hinner : ⟪g, u⟫_ℝ = ⟪K.starProjection g, u⟫_ℝ := by
    have hsub : ⟪g - K.starProjection g, u⟫_ℝ = 0 :=
      Submodule.starProjection_inner_eq_zero g u hu
    rw [inner_sub_left] at hsub
    linarith
  have hsq : ‖K.starProjection g‖ ^ 2 ≤ weightedNormSq W g / lam :=
    norm_starProjection_sq_le_div_weightedNormSq hSymm hKer hlam hCoerc g
  have hw_nonneg : 0 ≤ weightedNormSq W g := by
    rw [weightedNormSq_eq_starProjection hSymm hKer g]
    exact le_trans (mul_nonneg hlam.le (sq_nonneg _))
      (hCoerc (K.starProjection g) (K.starProjection_apply_mem g))
  have hproj_le : ‖K.starProjection g‖ ≤ weightedNorm W g / Real.sqrt lam := by
    calc ‖K.starProjection g‖
        = Real.sqrt (‖K.starProjection g‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (weightedNormSq W g / lam) := Real.sqrt_le_sqrt hsq
      _ = weightedNorm W g / Real.sqrt lam := by
          rw [Real.sqrt_div hw_nonneg, weightedNorm_def]
  calc |⟪g, u⟫_ℝ|
      = |⟪K.starProjection g, u⟫_ℝ| := by rw [hinner]
    _ ≤ ‖K.starProjection g‖ * ‖u‖ := abs_real_inner_le_norm _ _
    _ ≤ (weightedNorm W g / Real.sqrt lam) * ‖u‖ :=
        mul_le_mul_of_nonneg_right hproj_le (norm_nonneg u)
    _ = (‖u‖ / Real.sqrt lam) * weightedNorm W g := by ring

/-- Specialization of `weightedNormSq_eq_starProjection` to a positively weighted sum of
orthogonal projections on `K = ⨆ i, S i`. -/
theorem weightedNormSq_weightedProjSum_eq_starProjection {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (S : ι → Submodule ℝ H) [∀ i, (S i).HasOrthogonalProjection]
    [(⨆ i, S i).HasOrthogonalProjection] (g : H) :
    weightedNormSq (weightedProjSum w S) g =
      weightedNormSq (weightedProjSum w S) ((⨆ i, S i).starProjection g) :=
  weightedNormSq_eq_starProjection (isSymmetric_weightedProjSum w S)
    (fun _ hu ↦ (weightedProjSum_apply_eq_zero_iff_mem_orthogonal_iSup hw S).mpr hu) g

/-- Specialization of `norm_starProjection_sq_le_div_weightedNormSq` to `weightedProjSum w S` on
`⨆ i, S i` with `lam = subspaceMinEigenvalue (weightedProjSum w S) (⨆ i, S i)`. -/
theorem norm_starProjection_iSup_sq_le_div_weightedNormSq [FiniteDimensional ℝ H] {ι : Type*}
    [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) (S : ι → Submodule ℝ H)
    [∀ i, (S i).HasOrthogonalProjection] [Nontrivial ↥(⨆ i, S i)] (g : H) :
    ‖(⨆ i, S i).starProjection g‖ ^ 2 ≤
      weightedNormSq (weightedProjSum w S) g /
        subspaceMinEigenvalue (weightedProjSum w S) (⨆ i, S i) :=
  norm_starProjection_sq_le_div_weightedNormSq (isSymmetric_weightedProjSum w S)
    (fun _ hu ↦ (weightedProjSum_apply_eq_zero_iff_mem_orthogonal_iSup hw S).mpr hu)
    (subspaceMinEigenvalue_weightedProjSum_pos hw S)
    (fun _ hv ↦ subspaceMinEigenvalue_mul_norm_sq_le (weightedProjSum w S) (⨆ i, S i) hv) g

/-- Specialization of `abs_inner_le_div_sqrt_mul_weightedNorm` to `weightedProjSum w S` on
`⨆ i, S i` with `lam = subspaceMinEigenvalue (weightedProjSum w S) (⨆ i, S i)`. -/
theorem abs_inner_le_div_sqrt_subspaceMinEigenvalue_mul_weightedNorm [FiniteDimensional ℝ H]
    {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) (S : ι → Submodule ℝ H)
    [∀ i, (S i).HasOrthogonalProjection] [Nontrivial ↥(⨆ i, S i)] (g : H) {u : H}
    (hu : u ∈ ⨆ i, S i) :
    |⟪g, u⟫_ℝ| ≤
      (‖u‖ / Real.sqrt (subspaceMinEigenvalue (weightedProjSum w S) (⨆ i, S i))) *
        weightedNorm (weightedProjSum w S) g :=
  abs_inner_le_div_sqrt_mul_weightedNorm (isSymmetric_weightedProjSum w S)
    (fun _ hu' ↦ (weightedProjSum_apply_eq_zero_iff_mem_orthogonal_iSup hw S).mpr hu')
    (subspaceMinEigenvalue_weightedProjSum_pos hw S)
    (fun _ hv ↦ subspaceMinEigenvalue_mul_norm_sq_le (weightedProjSum w S) (⨆ i, S i) hv) g hu

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the positively weighted sum of coordinate
projections has a nontrivial supremum subspace and strictly positive minimum Rayleigh quotient. -/
theorem exists_weightedProjSum_subspaceMinEigenvalue_pos :
    ∃ (w : Fin 2 → ℝ) (S : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      (∀ i, 0 < w i) ∧ Nontrivial ↥(⨆ i, S i) ∧
        0 < subspaceMinEigenvalue (weightedProjSum w S) (⨆ i, S i) := by
  let S : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ Submodule.span ℝ {EuclideanSpace.single i (1 : ℝ)}
  have hnt : Nontrivial ↥(⨆ i, S i) := by
    have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ ⨆ i, S i :=
      le_iSup S 0 (Submodule.subset_span (Set.mem_singleton _))
    have hne : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := by
      intro h
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
      simp at h0
    refine ⟨⟨⟨EuclideanSpace.single 0 1, hmem⟩, 0, ?_⟩⟩
    intro h
    exact hne (congrArg Subtype.val h)
  refine ⟨fun _ ↦ 1, S, fun _ ↦ one_pos, hnt,
    subspaceMinEigenvalue_weightedProjSum_pos (fun _ ↦ one_pos) S⟩

end DualityInequalities

end ContinuousLinearMap

namespace SimpleGraph

section ClosedNeighborhood

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The closed neighborhood `N[i] = {i} ∪ N(i)` of a vertex `i` in a finite simple graph `G`. -/
def closedNeighborhood (i : V) : Finset V :=
  insert i (G.neighborFinset i)

theorem closedNeighborhood_def (i : V) :
    G.closedNeighborhood i = insert i (G.neighborFinset i) :=
  rfl

@[simp, grind =]
theorem mem_closedNeighborhood {i j : V} :
    j ∈ G.closedNeighborhood i ↔ j = i ∨ G.Adj i j := by
  simp [closedNeighborhood_def]

/-- Every vertex lies in its own closed neighborhood. -/
theorem self_mem_closedNeighborhood (i : V) : i ∈ G.closedNeighborhood i := by
  simp

/-- Closed-neighborhood membership is symmetric. -/
theorem mem_closedNeighborhood_symm {i j : V} :
    j ∈ G.closedNeighborhood i ↔ i ∈ G.closedNeighborhood j := by
  simp only [mem_closedNeighborhood, eq_comm, G.adj_comm]

@[simp, grind =]
theorem card_closedNeighborhood_eq_degree_add_one (i : V) :
    (G.closedNeighborhood i).card = G.degree i + 1 := by
  rw [closedNeighborhood_def, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self i),
    card_neighborFinset_eq_degree]

/-- Every closed neighborhood has strictly positive cardinality. -/
theorem card_closedNeighborhood_pos (i : V) : 0 < (G.closedNeighborhood i).card := by
  simp

@[simp, grind =]
theorem closedNeighborhood_eq_univ_iff (i : V) :
    G.closedNeighborhood i = Finset.univ ↔ ∀ j : V, j = i ∨ G.Adj i j := by
  simp [Finset.ext_iff]

/-- The maximum closed-neighborhood cardinality `max_{ℓ ∈ N[j]} |N[ℓ]|` over vertices `ℓ` in the
closed neighborhood of `j`. -/
def maxClosedNeighborhoodCard (j : V) : ℕ :=
  ((G.closedNeighborhood j).image fun ℓ ↦ (G.closedNeighborhood ℓ).card).max'
    (Finset.Nonempty.image ⟨j, G.self_mem_closedNeighborhood j⟩ _)

theorem maxClosedNeighborhoodCard_def (j : V) :
    G.maxClosedNeighborhoodCard j =
      ((G.closedNeighborhood j).image fun ℓ ↦ (G.closedNeighborhood ℓ).card).max'
        (Finset.Nonempty.image ⟨j, G.self_mem_closedNeighborhood j⟩ _) :=
  rfl

/-- For every `ℓ ∈ N[j]`, the cardinality `|N[ℓ]|` is at most `maxClosedNeighborhoodCard j`. -/
theorem card_closedNeighborhood_le_maxClosedNeighborhoodCard {j ℓ : V}
    (h : ℓ ∈ G.closedNeighborhood j) :
    (G.closedNeighborhood ℓ).card ≤ G.maxClosedNeighborhoodCard j :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem (fun v ↦ (G.closedNeighborhood v).card) h)

/-- `maxClosedNeighborhoodCard j` is strictly positive for every vertex `j`. -/
theorem maxClosedNeighborhoodCard_pos (j : V) : 0 < G.maxClosedNeighborhoodCard j :=
  lt_of_lt_of_le (G.card_closedNeighborhood_pos j)
    (G.card_closedNeighborhood_le_maxClosedNeighborhoodCard (G.self_mem_closedNeighborhood j))

/-- The degree-reciprocal weight `w_j = 1 / max_{ℓ ∈ N[j]} |N[ℓ]|`. -/
def degreeReciprocalWeight (j : V) : ℝ :=
  1 / (G.maxClosedNeighborhoodCard j : ℝ)

theorem degreeReciprocalWeight_def (j : V) :
    G.degreeReciprocalWeight j = 1 / (G.maxClosedNeighborhoodCard j : ℝ) :=
  rfl

/-- Every degree-reciprocal weight is strictly positive. -/
theorem degreeReciprocalWeight_pos (j : V) : 0 < G.degreeReciprocalWeight j :=
  div_pos one_pos (Nat.cast_pos.mpr (G.maxClosedNeighborhoodCard_pos j))

/-- Whenever `j ∈ N[i]`, the weight `degreeReciprocalWeight j` is bounded above by `1 / |N[i]|`. -/
theorem degreeReciprocalWeight_le_inv_card_of_mem {i j : V} (h : j ∈ G.closedNeighborhood i) :
    G.degreeReciprocalWeight j ≤ 1 / ((G.closedNeighborhood i).card : ℝ) := by
  have hi : i ∈ G.closedNeighborhood j := G.mem_closedNeighborhood_symm.mp h
  have hcard : ((G.closedNeighborhood i).card : ℝ) ≤ (G.maxClosedNeighborhoodCard j : ℝ) :=
    Nat.cast_le.mpr (G.card_closedNeighborhood_le_maxClosedNeighborhoodCard hi)
  exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (G.card_closedNeighborhood_pos i)) hcard

/-- The sum of degree-reciprocal weights over any closed neighborhood is at most `1`. -/
theorem sum_degreeReciprocalWeight_closedNeighborhood_le_one (i : V) :
    ∑ j ∈ G.closedNeighborhood i, G.degreeReciprocalWeight j ≤ 1 := by
  calc ∑ j ∈ G.closedNeighborhood i, G.degreeReciprocalWeight j
      ≤ ∑ _j ∈ G.closedNeighborhood i, (1 / ((G.closedNeighborhood i).card : ℝ)) :=
        Finset.sum_le_sum fun j hj ↦ G.degreeReciprocalWeight_le_inv_card_of_mem hj
    _ = ((G.closedNeighborhood i).card : ℝ) * (1 / ((G.closedNeighborhood i).card : ℝ)) := by
        simp
    _ = 1 := mul_one_div_cancel (Nat.cast_ne_zero.mpr (G.card_closedNeighborhood_pos i).ne')

/-- Symmetry of summation over closed neighborhoods. -/
theorem sum_closedNeighborhood_comm {M : Type*} [AddCommMonoid M] (f : V → V → M) :
    ∑ i : V, ∑ j ∈ G.closedNeighborhood i, f i j =
      ∑ i : V, ∑ j ∈ G.closedNeighborhood i, f j i := by
  calc ∑ i : V, ∑ j ∈ G.closedNeighborhood i, f i j
      = ∑ i : V, ∑ j : V, if j ∈ G.closedNeighborhood i then f i j else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ∑ j : V, ∑ i : V, if i ∈ G.closedNeighborhood j then f i j else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [G.mem_closedNeighborhood_symm]
    _ = ∑ j : V, ∑ i ∈ G.closedNeighborhood j, f i j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

end ClosedNeighborhood

section ConnectedLaplacian

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Entries of the graph Laplacian vanish outside closed neighborhoods. -/
theorem lapMatrix_apply_eq_zero_of_not_mem_closedNeighborhood {R : Type*} [AddGroupWithOne R]
    {i j : V} (h : j ∉ G.closedNeighborhood i) :
    G.lapMatrix R j i = 0 := by
  simp only [mem_closedNeighborhood, not_or] at h
  rcases h with ⟨hne, hnadj⟩
  have hnadj' : ¬ G.Adj j i := fun hadj ↦ hnadj ((G.adj_comm j i).mp hadj)
  simp [lapMatrix, degMatrix, Matrix.diagonal_apply_ne _ hne, adjMatrix_apply, hnadj']

/-- Each column of the real graph Laplacian sums to `0` over the closed neighborhood of its
vertex. -/
theorem sum_closedNeighborhood_lapMatrix_eq_zero (i : V) :
    ∑ j ∈ G.closedNeighborhood i, G.lapMatrix ℝ j i = 0 := by
  calc ∑ j ∈ G.closedNeighborhood i, G.lapMatrix ℝ j i
      = ∑ j : V, G.lapMatrix ℝ j i :=
        Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦
          G.lapMatrix_apply_eq_zero_of_not_mem_closedNeighborhood hj
    _ = ∑ j : V, G.lapMatrix ℝ i j :=
        Finset.sum_congr rfl fun j _ ↦ (G.isSymm_lapMatrix ℝ).apply i j
    _ = (G.lapMatrix ℝ *ᵥ 1) i := by
        simp [Matrix.mulVec, dotProduct]
    _ = 0 := by
        rw [G.lapMatrix_mulVec_one_eq_zero ℝ, Pi.zero_apply]

/-- For a connected finite simple graph `G`, the real graph Laplacian is surjective onto the
hyperplane of zero-sum vertex functions. -/
theorem exists_lapMatrix_mulVec_eq_of_sum_eq_zero (hG : G.Connected) {y : V → ℝ}
    (hy : ∑ i : V, y i = 0) :
    ∃ z : V → ℝ, (G.lapMatrix ℝ).mulVec z = y := by
  let L : (V → ℝ) →ₗ[ℝ] (V → ℝ) := Matrix.toLin' (G.lapMatrix ℝ)
  let sumMap : (V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ i : V, x i
      map_add' := fun x₁ x₂ ↦ Finset.sum_add_distrib
      map_smul' := fun c x ↦ by simp [Finset.mul_sum] }
  have hle : LinearMap.range L ≤ LinearMap.ker sumMap := by
    rintro _ ⟨z, rfl⟩
    change ∑ i : V, (G.lapMatrix ℝ *ᵥ z) i = 0
    have hdot : ∑ i : V, (G.lapMatrix ℝ *ᵥ z) i = (1 : V → ℝ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ z) := by
      simp [dotProduct]
    rw [hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (G.isSymm_lapMatrix ℝ).eq, G.lapMatrix_mulVec_one_eq_zero ℝ, zero_dotProduct]
  have hker_dim : Module.finrank ℝ (LinearMap.ker L) = 1 := by
    rw [← G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix, ← Nat.card_eq_fintype_card,
      G.card_connectedComponent_eq_one_iff.mpr hG]
  have hL_rn := LinearMap.finrank_range_add_finrank_ker L
  have hsum_surj : Function.Surjective sumMap := by
    intro r
    obtain ⟨v₀⟩ := hG.nonempty
    refine ⟨Pi.single v₀ r, ?_⟩
    change ∑ i : V, Pi.single v₀ r i = r
    simp
  have hsum_range : LinearMap.range sumMap = ⊤ := LinearMap.range_eq_top.mpr hsum_surj
  have hsum_rn := LinearMap.finrank_range_add_finrank_ker sumMap
  rw [hsum_range, finrank_top, Module.finrank_self] at hsum_rn
  have hdim_eq :
      Module.finrank ℝ (LinearMap.range L) = Module.finrank ℝ (LinearMap.ker sumMap) := by
    omega
  have hrange_eq : LinearMap.range L = LinearMap.ker sumMap :=
    Submodule.eq_of_le_of_finrank_eq hle hdim_eq
  have hy_mem : y ∈ LinearMap.range L := by
    rw [hrange_eq]
    exact hy
  exact hy_mem

/-- Vector-valued extension of `exists_lapMatrix_mulVec_eq_of_sum_eq_zero`: on a connected finite
graph `G`, every zero-sum assignment `y : V → EuclideanSpace ℝ (Fin m)` lies in the image of the
Kronecker-extended graph Laplacian. -/
theorem exists_lapMatrix_sum_smul_eq_of_sum_eq_zero {m : ℕ} (hG : G.Connected)
    {y : V → EuclideanSpace ℝ (Fin m)} (hy : ∑ i : V, y i = 0) :
    ∃ z : V → EuclideanSpace ℝ (Fin m), ∀ j : V, ∑ i : V, G.lapMatrix ℝ j i • z i = y j := by
  have hcoord : ∀ k : Fin m, ∃ z : V → ℝ, (G.lapMatrix ℝ).mulVec z = fun i ↦ y i k := by
    intro k
    refine G.exists_lapMatrix_mulVec_eq_of_sum_eq_zero hG ?_
    have hk := congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x k) hy
    simpa only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply] using hk
  choose z hz using hcoord
  refine ⟨fun i ↦ WithLp.toLp 2 (fun k ↦ z k i), fun j ↦ ?_⟩
  ext k
  have hjk := congrFun (hz k) j
  simpa only [Matrix.mulVec, dotProduct, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    smul_eq_mul, WithLp.ofLp_toLp] using hjk

/-- Sharpness counterexample: on the disconnected two-vertex graph `⊥ : SimpleGraph (Fin 2)`, the
zero-sum vector `![1, -1]` is not in the range of the graph Laplacian. -/
theorem not_exists_lapMatrix_bot_finTwo_mulVec_eq :
    (∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i = 0) ∧
      ¬ ∃ z : Fin 2 → ℝ, ((⊥ : SimpleGraph (Fin 2)).lapMatrix ℝ).mulVec z = ![1, -1] := by
  refine ⟨by simp [Fin.sum_univ_two], ?_⟩
  rintro ⟨z, hz⟩
  rw [lapMatrix_bot, Matrix.zero_mulVec] at hz
  have h0 := congrFun hz 0
  norm_num at h0

end ConnectedLaplacian

end SimpleGraph
