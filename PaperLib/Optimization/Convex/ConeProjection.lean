module

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Closed Convex Cones, Moreau Projection, Polyhedral KKT, and Weighted Least Squares

Hilbert-space geometry of closed convex cones, Moreau's orthogonal projection characterization,
Karush–Kuhn–Tucker optimality conditions for projections onto finitely generated cones, and
weighted finite-dimensional Euclidean least squares:

1. **Closed convex cones (`Optimization.IsClosedConvexCone`)**: closedness, convexity, origin
   membership, nonnegative scaling, closure under addition, and closedness/convexity of
   `Optimization.polarCone`.
2. **Finitely generated cones (`Optimization.finitelyGeneratedCone`)**: nonnegative conical hulls
   of finite families of vectors, closed under zero, addition, nonnegative scaling, and convexity.
3. **Moreau cone projection characterization**: in a complete real inner product space `H`,
   `p = metricProj K y` holds iff `p ∈ K`, `⟪v, y - p⟫_ℝ ≤ 0` for all `v ∈ K`, and
   `⟪p, y - p⟫_ℝ = 0`, yielding the Pythagorean identity, polar residual membership, Moreau's
   orthogonal decomposition `metricProj K y + metricProj (polarCone K) y = y`, and positive
   homogeneity of `metricProj`.
4. **Finitely generated cone KKT characterization**: primal feasibility, dual nonpositivity on all
   generators, and complementary slackness characterizing `metricProj (finitelyGeneratedCone v) y`.
5. **Weighted finite-dimensional Euclidean least squares**: `weightedDot`, `weightedSqDist`, and
   `IsWeightedMinimizer`, with variational characterization on convex sets for nonnegative weights,
   uniqueness and existence (via `Real.sqrt` diagonal rescaling) for strictly positive weights,
   identification of unweighted minimizers with `metricProj` on `EuclideanSpace ℝ (Fin n)`, and a
   concrete `ℝ²` projection witness.

All results are proved under standard Lean axioms.

## Main declarations

* `Optimization.IsClosedConvexCone`, `Optimization.polarCone_isClosedConvexCone`,
  `Optimization.finitelyGeneratedCone`, `Optimization.convex_finitelyGeneratedCone`,
  `Optimization.isClosedConvexCone_finitelyGeneratedCone`.
* `Optimization.eq_metricProj_cone_iff`, `Optimization.inner_metricProj_sub_eq_zero`,
  `Optimization.inner_le_zero_of_mem_cone`, `Optimization.norm_metricProj_sq_add_norm_sub_sq_eq`,
  `Optimization.metricProj_sub_mem_polarCone`, `Optimization.metricProj_add_metricProj_polarCone`,
  `Optimization.inner_metricProj_metricProj_polarCone_eq_zero`,
  `Optimization.metricProj_polarCone_eq_sub`, `Optimization.metricProj_smul_of_nonneg`,
  `Optimization.eq_metricProj_finitelyGeneratedCone_iff`.
* `Optimization.weightedDot`, `Optimization.weightedSqDist`, `Optimization.IsWeightedMinimizer`,
  `Optimization.isWeightedMinimizer_iff_weightedInner_le_zero`,
  `Optimization.isWeightedMinimizer_unique_of_pos`,
  `Optimization.isWeightedMinimizer_ones_iff_eq_metricProj`,
  `Optimization.exists_isWeightedMinimizer_of_isClosed_convex`,
  `Optimization.existsUnique_isWeightedMinimizer_of_pos`,
  `Optimization.existsUnique_isWeightedMinimizer_ones`,
  `Optimization.isWeightedMinimizer_nonneg_fin2_witness`.
-/

public section

open scoped InnerProductSpace

namespace Optimization

/-! ### Closed convex cones -/

section ClosedConvexCone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A subset `K : Set H` of a real inner product space is a closed convex cone if it is closed,
convex, contains `0`, and is closed under scaling by nonnegative real scalars. -/
def IsClosedConvexCone (K : Set H) : Prop :=
  IsClosed K ∧ Convex ℝ K ∧ (0 : H) ∈ K ∧ ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K

/-- Definitional unfolding of `Optimization.IsClosedConvexCone`. -/
theorem isClosedConvexCone_def (K : Set H) :
    IsClosedConvexCone K =
      (IsClosed K ∧ Convex ℝ K ∧ (0 : H) ∈ K ∧ ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K) := by
  rfl

/-- Characterization of `Optimization.IsClosedConvexCone`. -/
@[simp]
theorem isClosedConvexCone_iff {K : Set H} :
    IsClosedConvexCone K ↔
      IsClosed K ∧ Convex ℝ K ∧ (0 : H) ∈ K ∧ ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, c • x ∈ K := by
  rfl

/-- A closed convex cone is topologically closed. -/
theorem IsClosedConvexCone.isClosed {K : Set H} (hK : IsClosedConvexCone K) : IsClosed K :=
  hK.1

/-- A closed convex cone is convex over `ℝ`. -/
theorem IsClosedConvexCone.convex {K : Set H} (hK : IsClosedConvexCone K) : Convex ℝ K :=
  hK.2.1

/-- A closed convex cone contains the origin `0`. -/
theorem IsClosedConvexCone.zero_mem {K : Set H} (hK : IsClosedConvexCone K) : (0 : H) ∈ K :=
  hK.2.2.1

/-- A closed convex cone is nonempty (it contains `0`). -/
theorem IsClosedConvexCone.nonempty {K : Set H} (hK : IsClosedConvexCone K) : K.Nonempty :=
  ⟨0, hK.zero_mem⟩

/-- A closed convex cone is closed under nonnegative scalar multiplication. -/
theorem IsClosedConvexCone.smul_mem {K : Set H} (hK : IsClosedConvexCone K) {c : ℝ} (hc : 0 ≤ c)
    {x : H} (hx : x ∈ K) : c • x ∈ K :=
  hK.2.2.2 c hc x hx

/-- A closed convex cone is closed under vector addition. -/
theorem IsClosedConvexCone.add_mem {K : Set H} (hK : IsClosedConvexCone K) {x y : H}
    (hx : x ∈ K) (hy : y ∈ K) : x + y ∈ K := by
  have hmid : (2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y ∈ K :=
    hK.convex hx hy (by norm_num) (by norm_num) (by norm_num)
  simpa [smul_add, smul_smul] using hK.smul_mem (c := (2 : ℝ)) (by norm_num) hmid

/-- The polar cone of any subset `S : Set H` is a closed convex cone. -/
theorem polarCone_isClosedConvexCone (S : Set H) : IsClosedConvexCone (polarCone S) :=
  ⟨isClosed_polarCone S, convex_polarCone S, zero_mem_polarCone S,
    fun _ hc _ hx ↦ smul_mem_polarCone hc hx⟩

end ClosedConvexCone

/-! ### Finitely generated cones -/

section FinitelyGeneratedCone

variable {H ι : Type*} [AddCommMonoid H] [Module ℝ H] [Fintype ι]

/-- The finitely generated convex cone spanned by a finite family of vectors `v : ι → H`,
consisting of all nonnegative linear combinations `∑ i, l i • v i` with `0 ≤ l i`. -/
def finitelyGeneratedCone (v : ι → H) : Set H :=
  {x | ∃ l : ι → ℝ, (∀ i, 0 ≤ l i) ∧ x = ∑ i, l i • v i}

/-- Definitional unfolding of `Optimization.finitelyGeneratedCone`. -/
theorem finitelyGeneratedCone_def (v : ι → H) :
    finitelyGeneratedCone v = {x | ∃ l : ι → ℝ, (∀ i, 0 ≤ l i) ∧ x = ∑ i, l i • v i} := by
  rfl

/-- Membership characterization for `Optimization.finitelyGeneratedCone`. -/
@[simp]
theorem mem_finitelyGeneratedCone_iff {v : ι → H} {x : H} :
    x ∈ finitelyGeneratedCone v ↔ ∃ l : ι → ℝ, (∀ i, 0 ≤ l i) ∧ x = ∑ i, l i • v i := by
  rfl

/-- The origin `0` belongs to every finitely generated cone. -/
theorem zero_mem_finitelyGeneratedCone (v : ι → H) : (0 : H) ∈ finitelyGeneratedCone v :=
  ⟨0, fun _ ↦ le_rfl, by simp⟩

/-- A finitely generated cone is closed under addition. -/
theorem add_mem_finitelyGeneratedCone {v : ι → H} {x y : H}
    (hx : x ∈ finitelyGeneratedCone v) (hy : y ∈ finitelyGeneratedCone v) :
    x + y ∈ finitelyGeneratedCone v := by
  obtain ⟨l₁, hl₁, rfl⟩ := hx
  obtain ⟨l₂, hl₂, rfl⟩ := hy
  refine ⟨fun i ↦ l₁ i + l₂ i, fun i ↦ add_nonneg (hl₁ i) (hl₂ i), ?_⟩
  simp [add_smul, Finset.sum_add_distrib]

/-- A finitely generated cone is closed under nonnegative scalar multiplication. -/
theorem smul_mem_finitelyGeneratedCone {v : ι → H} {c : ℝ} (hc : 0 ≤ c) {x : H}
    (hx : x ∈ finitelyGeneratedCone v) : c • x ∈ finitelyGeneratedCone v := by
  obtain ⟨l, hl, rfl⟩ := hx
  refine ⟨fun i ↦ c * l i, fun i ↦ mul_nonneg hc (hl i), ?_⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (mul_smul c (l i) (v i)).symm

/-- Every finitely generated cone is convex over `ℝ`. -/
theorem convex_finitelyGeneratedCone (v : ι → H) : Convex ℝ (finitelyGeneratedCone v) := by
  intro x hx y hy a b ha hb _
  exact add_mem_finitelyGeneratedCone (smul_mem_finitelyGeneratedCone ha hx)
    (smul_mem_finitelyGeneratedCone hb hy)

/-- Each generator `v i` belongs to `finitelyGeneratedCone v`. -/
theorem generator_mem_finitelyGeneratedCone (v : ι → H) (i : ι) :
    v i ∈ finitelyGeneratedCone v := by
  classical
  refine ⟨fun j ↦ if j = i then (1 : ℝ) else 0, fun j ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp

end FinitelyGeneratedCone

section FinitelyGeneratedClosedCone

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]

/-- A closed finitely generated cone is a closed convex cone. -/
theorem isClosedConvexCone_finitelyGeneratedCone {v : ι → H}
    (hclosed : IsClosed (finitelyGeneratedCone v)) :
    IsClosedConvexCone (finitelyGeneratedCone v) :=
  ⟨hclosed, convex_finitelyGeneratedCone v, zero_mem_finitelyGeneratedCone v,
    fun _ hc _ hx ↦ smul_mem_finitelyGeneratedCone hc hx⟩

end FinitelyGeneratedClosedCone

/-! ### Moreau cone projection characterization -/

section MoreauConeProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Moreau cone projection characterization**: for a closed convex cone `K` in a Hilbert space
`H`, `p = metricProj K y` holds if and only if `p ∈ K`, `⟪v, y - p⟫_ℝ ≤ 0` for every `v ∈ K`, and
`⟪p, y - p⟫_ℝ = 0`. -/
theorem eq_metricProj_cone_iff {K : Set H} (hK : IsClosedConvexCone K) {y p : H} :
    p = metricProj K y ↔ p ∈ K ∧ (∀ v ∈ K, ⟪v, y - p⟫_ℝ ≤ 0) ∧ ⟪p, y - p⟫_ℝ = 0 := by
  rw [eq_metricProj_iff hK.nonempty hK.isClosed hK.convex]
  constructor
  · rintro ⟨hp, hvi⟩
    have h0 : 0 ≤ ⟪p, y - p⟫_ℝ := by
      have h := hvi 0 hK.zero_mem
      rw [zero_sub, inner_neg_right, real_inner_comm] at h
      linarith
    have h2 : ⟪p, y - p⟫_ℝ ≤ 0 := by
      have h := hvi ((2 : ℝ) • p) (hK.smul_mem (by norm_num) hp)
      have hsub : (2 : ℝ) • p - p = p := by rw [two_smul, add_sub_cancel_right]
      rw [hsub, real_inner_comm] at h
      exact h
    refine ⟨hp, fun v hv ↦ ?_, le_antisymm h2 h0⟩
    have hvp := hvi (v + p) (hK.add_mem hv hp)
    rw [add_sub_cancel_right, real_inner_comm] at hvp
    exact hvp
  · rintro ⟨hp, hpolar, horth⟩
    refine ⟨hp, fun v hv ↦ ?_⟩
    rw [real_inner_comm, inner_sub_left, horth, sub_zero]
    exact hpolar v hv

/-- Orthogonality of a closed convex cone projection `metricProj K y` to its residual
`y - metricProj K y`. -/
theorem inner_metricProj_sub_eq_zero {K : Set H} (hK : IsClosedConvexCone K) (y : H) :
    ⟪metricProj K y, y - metricProj K y⟫_ℝ = 0 :=
  ((eq_metricProj_cone_iff hK).mp rfl).2.2

/-- Every element `v ∈ K` of a closed convex cone forms an obtuse angle with the projection
residual `y - metricProj K y`. -/
theorem inner_le_zero_of_mem_cone {K : Set H} (hK : IsClosedConvexCone K) (y : H) {v : H}
    (hv : v ∈ K) : ⟪v, y - metricProj K y⟫_ℝ ≤ 0 :=
  ((eq_metricProj_cone_iff hK).mp rfl).2.1 v hv

/-- **Pythagorean identity for cone projections**:
`‖metricProj K y‖ ^ 2 + ‖y - metricProj K y‖ ^ 2 = ‖y‖ ^ 2`. -/
theorem norm_metricProj_sq_add_norm_sub_sq_eq {K : Set H} (hK : IsClosedConvexCone K) (y : H) :
    ‖metricProj K y‖ ^ 2 + ‖y - metricProj K y‖ ^ 2 = ‖y‖ ^ 2 := by
  have hy : y = metricProj K y + (y - metricProj K y) := (add_sub_cancel _ _).symm
  conv_rhs => rw [hy]
  rw [norm_add_sq_real, inner_metricProj_sub_eq_zero hK y]
  ring

/-- The projection residual `y - metricProj K y` lies in the polar cone `polarCone K`. -/
theorem metricProj_sub_mem_polarCone {K : Set H} (hK : IsClosedConvexCone K) (y : H) :
    y - metricProj K y ∈ polarCone K := by
  rw [mem_polarCone_iff]
  intro v hv
  rw [real_inner_comm]
  exact inner_le_zero_of_mem_cone hK y hv

/-- **Moreau orthogonal decomposition**: every `y : H` decomposes as
`metricProj K y + metricProj (polarCone K) y = y`. -/
theorem metricProj_add_metricProj_polarCone {K : Set H} (hK : IsClosedConvexCone K) (y : H) :
    metricProj K y + metricProj (polarCone K) y = y :=
  add_polarCone_metricProj_eq_self hK.nonempty hK.isClosed hK.convex
    (fun _ hc _ hx ↦ hK.smul_mem hc hx) y

/-- Orthogonality of the cone projection `metricProj K y` and polar cone projection
`metricProj (polarCone K) y`. -/
theorem inner_metricProj_metricProj_polarCone_eq_zero {K : Set H} (hK : IsClosedConvexCone K)
    (y : H) : ⟪metricProj K y, metricProj (polarCone K) y⟫_ℝ = 0 :=
  inner_metricProj_polarCone_metricProj hK.nonempty hK.isClosed hK.convex
    (fun _ hc _ hx ↦ hK.smul_mem hc hx) y

/-- The polar cone projection equals the residual `y - metricProj K y`. -/
theorem metricProj_polarCone_eq_sub {K : Set H} (hK : IsClosedConvexCone K) (y : H) :
    metricProj (polarCone K) y = y - metricProj K y :=
  eq_sub_of_add_eq' (metricProj_add_metricProj_polarCone hK y)

/-- Positive homogeneity of the metric projection onto a closed convex cone: for `0 ≤ c`,
`metricProj K (c • y) = c • metricProj K y`. -/
theorem metricProj_smul_of_nonneg {K : Set H} (hK : IsClosedConvexCone K) {c : ℝ} (hc : 0 ≤ c)
    (y : H) : metricProj K (c • y) = c • metricProj K y := by
  symm
  rw [eq_metricProj_cone_iff hK]
  refine ⟨hK.smul_mem hc (metricProj_mem hK.nonempty hK.isClosed hK.convex y), ?_, ?_⟩
  · intro v hv
    rw [← smul_sub, inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos hc (inner_le_zero_of_mem_cone hK y hv)
  · rw [← smul_sub, inner_smul_left, inner_smul_right, inner_metricProj_sub_eq_zero hK y]
    ring

/-- The metric projection of `0` onto any closed convex cone is `0`. -/
theorem metricProj_cone_zero {K : Set H} (hK : IsClosedConvexCone K) :
    metricProj K 0 = 0 :=
  metricProj_eq_self hK.zero_mem

end MoreauConeProjection

/-! ### KKT characterization for finitely generated cones -/

section FinitelyGeneratedKKT

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [Fintype ι]

/-- **Karush–Kuhn–Tucker characterization for finitely generated cones**: when
`finitelyGeneratedCone v` is closed, `p = metricProj (finitelyGeneratedCone v) y` holds if and
only if there exist nonnegative multipliers `l : ι → ℝ` representing `p = ∑ i, l i • v i` such
that `⟪v i, y - p⟫_ℝ ≤ 0` for all `i` and complementary slackness `0 < l i → ⟪v i, y - p⟫_ℝ = 0`
holds. -/
theorem eq_metricProj_finitelyGeneratedCone_iff {v : ι → H}
    (hclosed : IsClosed (finitelyGeneratedCone v)) {y p : H} :
    p = metricProj (finitelyGeneratedCone v) y ↔
      ∃ l : ι → ℝ, (∀ i, 0 ≤ l i) ∧ p = ∑ i, l i • v i ∧
        (∀ i, ⟪v i, y - p⟫_ℝ ≤ 0) ∧ (∀ i, 0 < l i → ⟪v i, y - p⟫_ℝ = 0) := by
  have hK : IsClosedConvexCone (finitelyGeneratedCone v) :=
    isClosedConvexCone_finitelyGeneratedCone hclosed
  rw [eq_metricProj_cone_iff hK]
  constructor
  · rintro ⟨⟨l, hl, hp_eq⟩, hpolar, horth⟩
    have hdual : ∀ i, ⟪v i, y - p⟫_ℝ ≤ 0 := fun i ↦
      hpolar (v i) (generator_mem_finitelyGeneratedCone v i)
    refine ⟨l, hl, hp_eq, hdual, fun i hli ↦ ?_⟩
    have hsum_zero : ∑ j, -(l j * ⟪v j, y - p⟫_ℝ) = 0 := by
      have hinner : ∑ j, l j * ⟪v j, y - p⟫_ℝ = 0 := by
        have horth' : ⟪∑ j, l j • v j, y - p⟫_ℝ = 0 := by
          rw [← congrArg (fun u ↦ ⟪u, y - p⟫_ℝ) hp_eq]; exact horth
        simpa [sum_inner, real_inner_smul_left] using horth'
      rw [Finset.sum_neg_distrib, hinner, neg_zero]
    have hnonneg : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ -(l j * ⟪v j, y - p⟫_ℝ) := fun j _ ↦
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hl j) (hdual j))
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero i (Finset.mem_univ i)
    exact (mul_eq_zero.mp (neg_eq_zero.mp hterm)).resolve_left (ne_of_gt hli)
  · rintro ⟨l, hl, hp_eq, hdual, hcs⟩
    refine ⟨⟨l, hl, hp_eq⟩, ?_, ?_⟩
    · rintro u ⟨c, hc, rfl⟩
      rw [sum_inner]
      exact Finset.sum_nonpos fun i _ ↦ by
        rw [real_inner_smul_left]
        exact mul_nonpos_of_nonneg_of_nonpos (hc i) (hdual i)
    · rw [congrArg (fun u ↦ ⟪u, y - p⟫_ℝ) hp_eq, sum_inner]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [real_inner_smul_left]
      rcases eq_or_lt_of_le (hl i) with hzero | hpos
      · rw [← hzero, zero_mul]
      · rw [hcs i hpos, mul_zero]

end FinitelyGeneratedKKT

/-! ### Weighted finite-dimensional Euclidean least squares -/

section WeightedLeastSquares

/-- Weighted inner product `∑ i, w i * x i * y i` on `Fin n → ℝ`. -/
def weightedDot {n : ℕ} (w x y : Fin n → ℝ) : ℝ := ∑ i, w i * x i * y i

/-- Definitional unfolding of `Optimization.weightedDot`. -/
theorem weightedDot_def {n : ℕ} (w : Fin n → ℝ) :
    weightedDot w = fun x y ↦ ∑ i, w i * x i * y i := by rfl

/-- Evaluation formula for `Optimization.weightedDot`. -/
@[simp] theorem weightedDot_apply {n : ℕ} (w x y : Fin n → ℝ) :
    weightedDot w x y = ∑ i, w i * x i * y i := by rfl

/-- Symmetry of `Optimization.weightedDot`. -/
theorem weightedDot_comm {n : ℕ} (w x y : Fin n → ℝ) :
    weightedDot w x y = weightedDot w y x := by
  simp only [weightedDot_apply]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Left additivity of `Optimization.weightedDot`. -/
theorem weightedDot_add_left {n : ℕ} (w x₁ x₂ y : Fin n → ℝ) :
    weightedDot w (x₁ + x₂) y = weightedDot w x₁ y + weightedDot w x₂ y := by
  simp only [weightedDot_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Right additivity of `Optimization.weightedDot`. -/
theorem weightedDot_add_right {n : ℕ} (w x y₁ y₂ : Fin n → ℝ) :
    weightedDot w x (y₁ + y₂) = weightedDot w x y₁ + weightedDot w x y₂ := by
  rw [weightedDot_comm, weightedDot_add_left, weightedDot_comm, weightedDot_comm w y₂ x]

/-- Left subtractivity of `Optimization.weightedDot`. -/
theorem weightedDot_sub_left {n : ℕ} (w x₁ x₂ y : Fin n → ℝ) :
    weightedDot w (x₁ - x₂) y = weightedDot w x₁ y - weightedDot w x₂ y := by
  simp only [weightedDot_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Right subtractivity of `Optimization.weightedDot`. -/
theorem weightedDot_sub_right {n : ℕ} (w x y₁ y₂ : Fin n → ℝ) :
    weightedDot w x (y₁ - y₂) = weightedDot w x y₁ - weightedDot w x y₂ := by
  rw [weightedDot_comm, weightedDot_sub_left, weightedDot_comm, weightedDot_comm w y₂ x]

/-- Left homogeneity of `Optimization.weightedDot`. -/
theorem weightedDot_smul_left {n : ℕ} (w : Fin n → ℝ) (c : ℝ) (x y : Fin n → ℝ) :
    weightedDot w (c • x) y = c * weightedDot w x y := by
  simp only [weightedDot_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Right homogeneity of `Optimization.weightedDot`. -/
theorem weightedDot_smul_right {n : ℕ} (w : Fin n → ℝ) (c : ℝ) (x y : Fin n → ℝ) :
    weightedDot w x (c • y) = c * weightedDot w x y := by
  rw [weightedDot_comm, weightedDot_smul_left, weightedDot_comm]

/-- Left vanishing of `Optimization.weightedDot` at `0`. -/
theorem weightedDot_zero_left {n : ℕ} (w y : Fin n → ℝ) : weightedDot w 0 y = 0 := by simp

/-- Right vanishing of `Optimization.weightedDot` at `0`. -/
theorem weightedDot_zero_right {n : ℕ} (w x : Fin n → ℝ) : weightedDot w x 0 = 0 := by simp

/-- Nonnegativity of `weightedDot w x x` for nonnegative weights `w`. -/
theorem weightedDot_self_nonneg {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (x : Fin n → ℝ) :
    0 ≤ weightedDot w x x := by
  simp only [weightedDot_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [show w i * x i * x i = w i * (x i) ^ 2 by ring]; exact mul_nonneg (hw i) (sq_nonneg _)

/-- Positive definiteness of `weightedDot w` when all weights are strictly positive. -/
theorem weightedDot_self_eq_zero_iff {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {x : Fin n → ℝ} : weightedDot w x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    simp only [weightedDot_apply] at h
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w i * x i * x i := fun i _ ↦ by
      rw [show w i * x i * x i = w i * (x i) ^ 2 by ring]; exact mul_nonneg (hw i).le (sq_nonneg _)
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h i (Finset.mem_univ i)
    have hsq : w i * (x i) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left (ne_of_gt (hw i)))
  · rintro rfl; exact weightedDot_zero_left w 0

/-- Weighted squared Euclidean distance `∑ i, w i * (x i - y i) ^ 2` on `Fin n → ℝ`. -/
def weightedSqDist {n : ℕ} (w x y : Fin n → ℝ) : ℝ := ∑ i, w i * (x i - y i) ^ 2

/-- Definitional unfolding of `Optimization.weightedSqDist`. -/
theorem weightedSqDist_def {n : ℕ} (w : Fin n → ℝ) :
    weightedSqDist w = fun x y ↦ ∑ i, w i * (x i - y i) ^ 2 := by rfl

/-- Evaluation formula for `Optimization.weightedSqDist`. -/
@[simp] theorem weightedSqDist_apply {n : ℕ} (w x y : Fin n → ℝ) :
    weightedSqDist w x y = ∑ i, w i * (x i - y i) ^ 2 := by rfl

/-- Symmetry of `Optimization.weightedSqDist`. -/
theorem weightedSqDist_comm {n : ℕ} (w x y : Fin n → ℝ) :
    weightedSqDist w x y = weightedSqDist w y x := by
  simp only [weightedSqDist_apply]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Vanishing of `Optimization.weightedSqDist` on identical arguments. -/
theorem weightedSqDist_self {n : ℕ} (w x : Fin n → ℝ) : weightedSqDist w x x = 0 := by simp

/-- Nonnegativity of `Optimization.weightedSqDist` for nonnegative weights `w`. -/
theorem weightedSqDist_nonneg {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (x y : Fin n → ℝ) :
    0 ≤ weightedSqDist w x y := by
  simp only [weightedSqDist_apply]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)

/-- Identification of `weightedSqDist w x y` with `weightedDot w (x - y) (x - y)`. -/
theorem weightedSqDist_eq_weightedDot {n : ℕ} (w x y : Fin n → ℝ) :
    weightedSqDist w x y = weightedDot w (x - y) (x - y) := by
  simp only [weightedSqDist_apply, weightedDot_apply, Pi.sub_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Separation of points by `weightedSqDist w` for strictly positive weights. -/
theorem weightedSqDist_eq_zero_iff {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {x y : Fin n → ℝ} : weightedSqDist w x y = 0 ↔ x = y := by
  rw [weightedSqDist_eq_weightedDot, weightedDot_self_eq_zero_iff hw, sub_eq_zero]

/-- Quadratic expansion of `weightedSqDist` around a reference point `p`. -/
theorem weightedSqDist_expand {n : ℕ} (w y p θ : Fin n → ℝ) :
    weightedSqDist w y θ =
      weightedSqDist w y p - 2 * weightedDot w (y - p) (θ - p) + weightedSqDist w θ p := by
  simp only [weightedSqDist_apply, weightedDot_apply, Pi.sub_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- `p` is a weighted least-squares minimizer of `y` over `Θ ⊆ (Fin n → ℝ)` with weights `w` if
`p ∈ Θ` and `weightedSqDist w y p ≤ weightedSqDist w y θ` for all `θ ∈ Θ`. -/
def IsWeightedMinimizer {n : ℕ} (Θ : Set (Fin n → ℝ)) (w y p : Fin n → ℝ) : Prop :=
  p ∈ Θ ∧ ∀ θ ∈ Θ, weightedSqDist w y p ≤ weightedSqDist w y θ

/-- Definitional unfolding of `Optimization.IsWeightedMinimizer`. -/
theorem isWeightedMinimizer_def {n : ℕ} (Θ : Set (Fin n → ℝ)) (w y p : Fin n → ℝ) :
    IsWeightedMinimizer Θ w y p =
      (p ∈ Θ ∧ ∀ θ ∈ Θ, weightedSqDist w y p ≤ weightedSqDist w y θ) := by rfl

/-- Characterization of `Optimization.IsWeightedMinimizer`. -/
@[simp]
theorem isWeightedMinimizer_iff {n : ℕ} {Θ : Set (Fin n → ℝ)} {w y p : Fin n → ℝ} :
    IsWeightedMinimizer Θ w y p ↔
      p ∈ Θ ∧ ∀ θ ∈ Θ, weightedSqDist w y p ≤ weightedSqDist w y θ := by
  rfl

/-- **Variational characterization of weighted least squares**: on a convex set `Θ` with
nonnegative weights `w`, `p` minimizes `weightedSqDist w y ·` over `Θ` if and only if `p ∈ Θ` and
`∑ i, w i * (y i - p i) * (θ i - p i) ≤ 0` for all `θ ∈ Θ`. -/
theorem isWeightedMinimizer_iff_weightedInner_le_zero {n : ℕ} {Θ : Set (Fin n → ℝ)}
    (hΘ : Convex ℝ Θ) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {y p : Fin n → ℝ} :
    IsWeightedMinimizer Θ w y p ↔
      p ∈ Θ ∧ ∀ θ ∈ Θ, ∑ i, w i * (y i - p i) * (θ i - p i) ≤ 0 := by
  rw [isWeightedMinimizer_iff]
  constructor
  · rintro ⟨hp, hmin⟩
    refine ⟨hp, fun θ hθ ↦ ?_⟩
    by_contra hpos
    push Not at hpos
    set A : ℝ := ∑ i, w i * (y i - p i) * (θ i - p i)
    set B : ℝ := weightedSqDist w θ p
    have hB : 0 ≤ B := weightedSqDist_nonneg hw θ p
    set t : ℝ := min 1 (A / (B + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos (by linarith))
    have ht_le_one : t ≤ 1 := min_le_left _ _
    have ht_le_div : t ≤ A / (B + 1) := min_le_right _ _
    have hθt_mem : (1 - t) • p + t • θ ∈ Θ := hΘ hp hθ (by linarith) ht_pos.le (by ring)
    have hdiff : ((1 - t) • p + t • θ) - p = t • (θ - p) := by ext i; simp; ring
    have hexp := weightedSqDist_expand w y p ((1 - t) • p + t • θ)
    have hsq_t : weightedSqDist w ((1 - t) • p + t • θ) p = t ^ 2 * B := by
      rw [weightedSqDist_eq_weightedDot, hdiff, weightedDot_smul_left,
        weightedDot_smul_right, ← weightedSqDist_eq_weightedDot]; ring
    have hinner_t : weightedDot w (y - p) (((1 - t) • p + t • θ) - p) = t * A := by
      rw [hdiff, weightedDot_smul_right]; simp [A, weightedDot_apply]
    have hle := hmin _ hθt_mem
    rw [hexp, hsq_t, hinner_t] at hle
    have h2A : 2 * A ≤ t * B := by
      have hmul : 0 ≤ t * (t * B - 2 * A) := by nlinarith
      linarith [nonneg_of_mul_nonneg_right hmul ht_pos]
    have htB : t * B ≤ A * (B / (B + 1)) := by
      have := mul_le_mul_of_nonneg_right ht_le_div hB
      linarith [show A / (B + 1) * B = A * (B / (B + 1)) by ring]
    have hfrac : B / (B + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    nlinarith
  · rintro ⟨hp, hvi⟩
    refine ⟨hp, fun θ hθ ↦ ?_⟩
    rw [weightedSqDist_expand w y p θ]
    have hinner : weightedDot w (y - p) (θ - p) ≤ 0 := by
      simpa [weightedDot_apply] using hvi θ hθ
    linarith [weightedSqDist_nonneg hw θ p]

/-- Uniqueness of the weighted least-squares minimizer on a convex set when all weights are
strictly positive. -/
theorem isWeightedMinimizer_unique_of_pos {n : ℕ} {Θ : Set (Fin n → ℝ)} (hΘ : Convex ℝ Θ)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) {y p₁ p₂ : Fin n → ℝ}
    (h₁ : IsWeightedMinimizer Θ w y p₁) (h₂ : IsWeightedMinimizer Θ w y p₂) : p₁ = p₂ := by
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦ (hw i).le
  obtain ⟨hp₁, hvi₁⟩ := (isWeightedMinimizer_iff_weightedInner_le_zero hΘ hw0).mp h₁
  obtain ⟨hp₂, hvi₂⟩ := (isWeightedMinimizer_iff_weightedInner_le_zero hΘ hw0).mp h₂
  have hsum : weightedSqDist w p₂ p₁ ≤ 0 := by
    have hadd :
        weightedSqDist w p₂ p₁ =
          (∑ i, w i * (y i - p₁ i) * (p₂ i - p₁ i)) +
            ∑ i, w i * (y i - p₂ i) * (p₁ i - p₂ i) := by
      simp only [weightedSqDist_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith [hvi₁ p₂ hp₂, hvi₂ p₁ hp₁]
  have hzero : weightedSqDist w p₂ p₁ = 0 :=
    le_antisymm hsum (weightedSqDist_nonneg hw0 p₂ p₁)
  exact ((weightedSqDist_eq_zero_iff hw).mp hzero).symm

/-- Identification of unweighted least-squares minimizers on `Fin n → ℝ` with the Hilbert metric
projection `metricProj` on `EuclideanSpace ℝ (Fin n)`. -/
theorem isWeightedMinimizer_ones_iff_eq_metricProj {n : ℕ} {Θ : Set (Fin n → ℝ)}
    (hne : Θ.Nonempty) (hclosed : IsClosed Θ) (hconv : Convex ℝ Θ) {y p : Fin n → ℝ} :
    IsWeightedMinimizer Θ (fun _ ↦ 1) y p ↔
      WithLp.toLp 2 p = metricProj (WithLp.toLp 2 '' Θ) (WithLp.toLp 2 y) := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  have himage : (WithLp.toLp 2 '' Θ : Set (EuclideanSpace ℝ (Fin n))) = e ⁻¹' Θ := by
    ext z; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx, fun hz ↦ ⟨e z, hz, rfl⟩⟩
  have hne' : (WithLp.toLp 2 '' Θ : Set (EuclideanSpace ℝ (Fin n))).Nonempty := hne.image _
  have hclosed' : IsClosed (WithLp.toLp 2 '' Θ : Set (EuclideanSpace ℝ (Fin n))) :=
    himage ▸ hclosed.preimage e.continuous
  have hconv' : Convex ℝ (WithLp.toLp 2 '' Θ : Set (EuclideanSpace ℝ (Fin n))) :=
    himage ▸ hconv.linear_preimage e.toLinearMap
  rw [isWeightedMinimizer_iff_weightedInner_le_zero hconv (fun _ ↦ zero_le_one),
    eq_metricProj_iff hne' hclosed' hconv']
  constructor
  · rintro ⟨hp, hvi⟩
    refine ⟨⟨p, hp, rfl⟩, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    rw [PiLp.inner_apply]; simpa [mul_comm] using hvi θ hθ
  · rintro ⟨⟨p', hp', hp'_eq⟩, hvi⟩
    have hp : p ∈ Θ := (WithLp.toLp_injective 2 hp'_eq) ▸ hp'
    refine ⟨hp, fun θ hθ ↦ ?_⟩
    have h := hvi (WithLp.toLp 2 θ) ⟨θ, hθ, rfl⟩
    rw [PiLp.inner_apply] at h; simpa [mul_comm] using h

private noncomputable def sqrtWeightEquiv {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) :
    (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let scale : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x i ↦ Real.sqrt (w i) * x i
      invFun := fun z i ↦ z i / Real.sqrt (w i)
      left_inv := fun x ↦ by
        ext i; have hne := ne_of_gt (Real.sqrt_pos.mpr (hw i)); field_simp [hne]
      right_inv := fun z ↦ by
        ext i; have hne := ne_of_gt (Real.sqrt_pos.mpr (hw i)); field_simp [hne]
      map_add' := fun _ _ ↦ by ext i; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; simp [mul_left_comm] }
  scale.toContinuousLinearEquiv.trans (EuclideanSpace.equiv (Fin n) ℝ).symm

/-- Existence of a weighted least-squares minimizer on any nonempty closed convex subset `Θ` of
`Fin n → ℝ` for strictly positive weights `w`. -/
theorem exists_isWeightedMinimizer_of_isClosed_convex {n : ℕ} {Θ : Set (Fin n → ℝ)}
    (hne : Θ.Nonempty) (hclosed : IsClosed Θ) (hconv : Convex ℝ Θ) {w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (y : Fin n → ℝ) : ∃ p, IsWeightedMinimizer Θ w y p := by
  let S := sqrtWeightEquiv hw
  let Ω : Set (EuclideanSpace ℝ (Fin n)) := S '' Θ
  have hΩ_eq : Ω = S.symm ⁻¹' Θ := by
    ext z; simp only [Ω, Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨_, hx, h⟩ ↦ by simpa [← h] using hx, fun hz ↦ ⟨S.symm z, hz, S.apply_symm_apply z⟩⟩
  have hne' : Ω.Nonempty := hne.image S
  have hclosed' : IsClosed Ω := hΩ_eq ▸ hclosed.preimage S.symm.continuous
  have hconv' : Convex ℝ Ω := hΩ_eq ▸ hconv.linear_preimage S.symm.toLinearMap
  let q : EuclideanSpace ℝ (Fin n) := metricProj Ω (S y)
  have hq_mem : q ∈ Ω := metricProj_mem hne' hclosed' hconv' (S y)
  refine ⟨S.symm q, ?_⟩
  rw [isWeightedMinimizer_iff_weightedInner_le_zero hconv (fun i ↦ (hw i).le)]
  refine ⟨by rwa [hΩ_eq] at hq_mem, fun θ hθ ↦ ?_⟩
  have hvi := inner_sub_metricProj_le_zero hne' hclosed' hconv' (S y) (⟨θ, hθ, rfl⟩ : S θ ∈ Ω)
  have hq_eq : q = S (S.symm q) := (S.apply_symm_apply q).symm
  rw [show metricProj Ω (S y) = q from rfl, hq_eq, PiLp.inner_apply] at hvi
  have hsum :
      ∑ i, w i * (y i - S.symm q i) * (θ i - S.symm q i) =
        ∑ i, ⟪(S y - S (S.symm q)) i, (S θ - S (S.symm q)) i⟫_ℝ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq : Real.sqrt (w i) * Real.sqrt (w i) = w i := Real.mul_self_sqrt (hw i).le
    simp only [S, sqrtWeightEquiv, ContinuousLinearEquiv.trans_apply, PiLp.sub_apply,
      real_inner_eq_re_inner, RCLike.re_to_real]
    change w i * (y i - S.symm q i) * (θ i - S.symm q i) =
      (Real.sqrt (w i) * θ i - Real.sqrt (w i) * S.symm q i) *
        (Real.sqrt (w i) * y i - Real.sqrt (w i) * S.symm q i)
    calc
      w i * (y i - S.symm q i) * (θ i - S.symm q i)
          = (Real.sqrt (w i) * Real.sqrt (w i)) * (y i - S.symm q i) * (θ i - S.symm q i) := by
            rw [hsq]
      _ = (Real.sqrt (w i) * θ i - Real.sqrt (w i) * S.symm q i) *
            (Real.sqrt (w i) * y i - Real.sqrt (w i) * S.symm q i) := by ring
  linarith

/-- Existence and uniqueness of the weighted least-squares minimizer on any nonempty closed convex
subset of `Fin n → ℝ` for strictly positive weights `w`. -/
theorem existsUnique_isWeightedMinimizer_of_pos {n : ℕ} {Θ : Set (Fin n → ℝ)}
    (hne : Θ.Nonempty) (hclosed : IsClosed Θ) (hconv : Convex ℝ Θ) {w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (y : Fin n → ℝ) : ∃! p, IsWeightedMinimizer Θ w y p := by
  obtain ⟨p, hp⟩ := exists_isWeightedMinimizer_of_isClosed_convex hne hclosed hconv hw y
  exact ⟨p, hp, fun q hq ↦ isWeightedMinimizer_unique_of_pos hconv hw hq hp⟩

/-- Existence and uniqueness of the unweighted Euclidean least-squares minimizer on any nonempty
closed convex subset of `Fin n → ℝ`. -/
theorem existsUnique_isWeightedMinimizer_ones {n : ℕ} {Θ : Set (Fin n → ℝ)}
    (hne : Θ.Nonempty) (hclosed : IsClosed Θ) (hconv : Convex ℝ Θ) (y : Fin n → ℝ) :
    ∃! p, IsWeightedMinimizer Θ (fun _ ↦ 1) y p :=
  existsUnique_isWeightedMinimizer_of_pos hne hclosed hconv (fun _ ↦ zero_lt_one) y

/-- Non-degenerate witness on the nonnegative orthant in `Fin 2 → ℝ`: with weights `(2, 3)` and
target `(-1, 4)`, the unique weighted least-squares minimizer is `(0, 4)`. -/
theorem isWeightedMinimizer_nonneg_fin2_witness :
    IsWeightedMinimizer {θ : Fin 2 → ℝ | ∀ i, 0 ≤ θ i} ![2, 3] ![-1, 4] ![0, 4] := by
  have hconv : Convex ℝ {θ : Fin 2 → ℝ | ∀ i, 0 ≤ θ i} := fun _ hx _ hy _ _ ha hb _ i ↦
    add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  rw [isWeightedMinimizer_iff_weightedInner_le_zero hconv (by intro i; fin_cases i <;> norm_num)]
  refine ⟨by intro i; fin_cases i <;> norm_num, fun θ hθ ↦ ?_⟩
  rw [Fin.sum_univ_two]
  have h0 : 0 ≤ θ 0 := hθ 0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

end WeightedLeastSquares

end Optimization
