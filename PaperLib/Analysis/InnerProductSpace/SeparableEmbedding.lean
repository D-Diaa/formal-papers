module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import TauCeti.Analysis.Normed.Lp.Basic

import Mathlib.Analysis.Real.Cardinality

/-!
# Countable Hilbert Bases and Canonical `ℓ²(ℕ, 𝕜)` Embeddings of Separable Hilbert Spaces

Every orthonormal family in a separable inner product space over `𝕜 ∈ {ℝ, ℂ}` is countable,
since distinct orthonormal vectors lie at distance `√2` and therefore admit pairwise disjoint open
balls of radius `1 / 2`. Consequently, every separable complete Hilbert space `E` over `𝕜` admits a
Hilbert basis indexed by a subset `s : Set ℕ`
(`InnerProductSpace.exists_hilbertBasis_nat_subtype`), hence by a countable type in universe `0`
(`InnerProductSpace.exists_countable_hilbertBasis`), and when `E` is infinite-dimensional it admits
a Hilbert basis indexed by `ℕ` itself (`InnerProductSpace.exists_hilbertBasis_nat_of_not_finite`).

Composing the coordinate representation `E ≃ₗᵢ[𝕜] ℓ²(s, 𝕜)` with the canonical isometric embedding
`ℓ²(s, 𝕜) →ₗᵢ[𝕜] ℓ²(ℕ, 𝕜)` yields a uniform linear isometric embedding
`InnerProductSpace.separableLpEmbedding 𝕜 E : E →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2` for every separable
Hilbert space (including finite-dimensional and zero-dimensional spaces). We supply the complete
isometric, topological, Borel-measurable, coordinatewise Parseval-series, and closed-range
orthogonal projection API (`InnerProductSpace.separableLpProj`), together with concrete finite-,
zero-, and infinite-dimensional positive witnesses and a non-separable witness on `ℓ²(ℝ, ℝ)`.

## Main declarations

* `InnerProductSpace.exists_hilbertBasis_nat_subtype`,
  `InnerProductSpace.exists_countable_hilbertBasis`,
  `InnerProductSpace.exists_hilbertBasis_nat_of_not_finite`: countable and `ℕ`-indexed Hilbert
  bases on separable complete Hilbert spaces.
* `InnerProductSpace.separableLpEmbedding`: canonical linear isometric embedding of any separable
  complete Hilbert space `E` over `𝕜` into `lp (fun _ : ℕ ↦ 𝕜) 2`.
* `InnerProductSpace.inner_separableLpEmbedding`, `InnerProductSpace.norm_separableLpEmbedding`,
  `InnerProductSpace.dist_separableLpEmbedding`,
  `InnerProductSpace.separableLpEmbedding_injective`,
  `InnerProductSpace.continuous_separableLpEmbedding`,
  `InnerProductSpace.measurable_separableLpEmbedding`,
  `InnerProductSpace.continuous_separableLpEmbedding_apply`,
  `InnerProductSpace.measurable_separableLpEmbedding_apply`: isometric, continuity, and Borel
  measurability API for `separableLpEmbedding`.
* `InnerProductSpace.hasSum_inner_separableLpEmbedding`,
  `InnerProductSpace.tsum_inner_separableLpEmbedding`,
  `InnerProductSpace.hasSum_norm_sq_separableLpEmbedding`,
  `InnerProductSpace.tsum_norm_sq_separableLpEmbedding`,
  `InnerProductSpace.tsum_norm_sq_sub_separableLpEmbedding`,
  `InnerProductSpace.hasSum_mul_separableLpEmbedding_real`,
  `InnerProductSpace.tsum_mul_separableLpEmbedding_real`,
  `InnerProductSpace.hasSum_sq_sub_separableLpEmbedding_real`,
  `InnerProductSpace.tsum_sq_sub_separableLpEmbedding_real`: Parseval and coordinate inner-product
  series identities.
* `InnerProductSpace.isClosed_range_separableLpEmbedding`,
  `InnerProductSpace.separableLpProj`, `InnerProductSpace.separableLpProj_separableLpEmbedding`,
  `InnerProductSpace.continuous_separableLpProj`,
  `InnerProductSpace.measurable_separableLpProj`,
  `InnerProductSpace.mem_range_separableLpEmbedding_iff`,
  `InnerProductSpace.norm_separableLpProj_le`,
  `InnerProductSpace.inner_separableLpEmbedding_sub_separableLpProj`,
  `InnerProductSpace.norm_sq_separableLpEmbedding_sub_eq`,
  `InnerProductSpace.norm_sub_separableLpProj_le`: closed range and orthogonal retraction from
  `lp (fun _ : ℕ ↦ 𝕜) 2` onto `E`.
* `InnerProductSpace.witness_separableLpEmbedding_finThree`,
  `InnerProductSpace.witness_separableLpEmbedding_finZero`,
  `InnerProductSpace.witness_separableLpEmbedding_lpNat`,
  `InnerProductSpace.witness_not_separableSpace_lp_real`: finite-, zero-, and
  infinite-dimensional positive witnesses and non-separability of `lp (fun _ : ℝ ↦ ℝ) 2`.
-/

public section

noncomputable section

open scoped ENNReal InnerProductSpace lp

/-! ### Countability of Orthonormal Families in Separable Spaces -/

namespace Orthonormal

/-- Every orthonormal family in a separable inner product space has a countable index type. -/
private theorem countable_of_separableSpace {𝕜 E ι : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] [TopologicalSpace.SeparableSpace E]
    {v : ι → E} (hv : Orthonormal 𝕜 v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint
    (s := fun i ↦ Metric.ball (v i) (1 / 2)) ?_
    (fun _ ↦ Metric.isOpen_ball)
    (fun _ ↦ Metric.nonempty_ball.mpr (by norm_num))
  intro i j hij
  change Disjoint (Metric.ball (v i) (1 / 2)) (Metric.ball (v j) (1 / 2))
  rw [Set.disjoint_left]
  intro z hzi hzj
  have hdist_lt : dist (v i) (v j) < 1 := by
    calc dist (v i) (v j) ≤ dist (v i) z + dist z (v j) := dist_triangle _ _ _
      _ = dist z (v i) + dist z (v j) := by rw [dist_comm]
      _ < 1 / 2 + 1 / 2 := add_lt_add hzi hzj
      _ = 1 := by norm_num
  have hdist_sq : dist (v i) (v j) ^ 2 = 2 := by
    rw [dist_eq_norm, sub_eq_add_neg, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) (v i) (-v j)
        (by rw [inner_neg_right, hv.2 hij, neg_zero]),
      norm_neg, hv.1 i, hv.1 j]
    norm_num
  have hsq_lt : dist (v i) (v j) ^ 2 < 1 := by
    nlinarith [dist_nonneg (x := v i) (y := v j)]
  linarith

end Orthonormal

namespace InnerProductSpace

/-! ### Countable Hilbert Bases on Separable Hilbert Spaces -/

section HilbertBasis

private def reindexHilbertBasis {ι ι' 𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (b : HilbertBasis ι 𝕜 E) (e : ι ≃ ι') : HilbertBasis ι' 𝕜 E := by
  refine HilbertBasis.mk (b.orthonormal.comp e.symm e.symm.injective) ?_
  rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]
  exact b.dense_span.ge

/-- Every separable Hilbert space over `𝕜` admits a Hilbert basis indexed by a subset of `ℕ`. -/
theorem exists_hilbertBasis_nat_subtype {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] :
    ∃ s : Set ℕ, Nonempty (HilbertBasis s 𝕜 E) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 E
  have hw : Countable w := b.orthonormal.countable_of_separableSpace
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat w
  exact ⟨Set.range f, ⟨reindexHilbertBasis b (Equiv.ofInjective f hf)⟩⟩

/-- Every separable Hilbert space over `𝕜` admits a Hilbert basis indexed by a countable type in
universe `0`. -/
theorem exists_countable_hilbertBasis {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] :
    ∃ (ι : Type) (_ : Countable ι), Nonempty (HilbertBasis ι 𝕜 E) := by
  obtain ⟨s, hs⟩ := exists_hilbertBasis_nat_subtype (𝕜 := 𝕜) (E := E)
  exact ⟨s, inferInstance, hs⟩

/-- Every infinite-dimensional separable Hilbert space over `𝕜` admits a Hilbert basis indexed by
`ℕ`. -/
theorem exists_hilbertBasis_nat_of_not_finite {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] (hinf : ¬ Module.Finite 𝕜 E) :
    Nonempty (HilbertBasis ℕ 𝕜 E) := by
  obtain ⟨ι, hcount, ⟨b⟩⟩ := exists_countable_hilbertBasis (𝕜 := 𝕜) (E := E)
  have hnotfin : ¬ Finite ι := by
    intro hfin
    have : Fintype ι := Fintype.ofFinite ι
    exact hinf (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  have hinfι : Infinite ι := not_finite_iff_infinite.mp hnotfin
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ι) (β := ℕ)
  exact ⟨reindexHilbertBasis b e⟩

end HilbertBasis

/-! ### Canonical Isometric Embedding into `ℓ²(ℕ, 𝕜)` -/

section EmbeddingDef

private lemma orthonormal_lp_single_subtype (𝕜 : Type*) [RCLike 𝕜] (s : Set ℕ) :
    Orthonormal 𝕜 (fun i : s ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 i.1 (1 : 𝕜)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left, lp.single_apply, Pi.single_apply, RCLike.inner_apply']
  simp only [map_one]
  by_cases hij : i = j
  · subst hij; simp
  · have hval : i.1 ≠ j.1 := Subtype.coe_ne_coe.mpr hij
    simp [hij, hval]

/-- Canonical linear isometric embedding of a separable complete Hilbert space `E` over `𝕜` into
`ℓ²(ℕ, 𝕜)`. This construction handles finite-dimensional, infinite-dimensional, and
zero-dimensional spaces uniformly. -/
def separableLpEmbedding (𝕜 E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] :
    E →ₗᵢ[𝕜] ℓ²(ℕ, 𝕜) :=
  let s : Set ℕ := (exists_hilbertBasis_nat_subtype (𝕜 := 𝕜) (E := E)).choose
  let b : HilbertBasis s 𝕜 E :=
    Classical.choice (exists_hilbertBasis_nat_subtype (𝕜 := 𝕜) (E := E)).choose_spec
  (orthonormal_lp_single_subtype 𝕜 s).orthogonalFamily.linearIsometry.comp
    b.repr.toLinearIsometry

end EmbeddingDef

section EmbeddingAPI

variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E]

/-- `separableLpEmbedding` preserves inner products. -/
@[grind =]
theorem inner_separableLpEmbedding (x y : E) :
    ⟪separableLpEmbedding 𝕜 E x, separableLpEmbedding 𝕜 E y⟫_𝕜 = ⟪x, y⟫_𝕜 :=
  (separableLpEmbedding 𝕜 E).inner_map_map x y

/-- `separableLpEmbedding` preserves norms. -/
@[grind =]
theorem norm_separableLpEmbedding (x : E) :
    ‖separableLpEmbedding 𝕜 E x‖ = ‖x‖ :=
  (separableLpEmbedding 𝕜 E).norm_map x

/-- `separableLpEmbedding` preserves distances. -/
@[grind =]
theorem dist_separableLpEmbedding (x y : E) :
    dist (separableLpEmbedding 𝕜 E x) (separableLpEmbedding 𝕜 E y) = dist x y :=
  (separableLpEmbedding 𝕜 E).dist_map x y

/-- `separableLpEmbedding` is injective. -/
theorem separableLpEmbedding_injective :
    Function.Injective (separableLpEmbedding 𝕜 E) :=
  (separableLpEmbedding 𝕜 E).injective

/-- `separableLpEmbedding` is continuous. -/
@[continuity, fun_prop]
theorem continuous_separableLpEmbedding :
    Continuous (separableLpEmbedding 𝕜 E) :=
  (separableLpEmbedding 𝕜 E).continuous

/-- Each coordinate functional `x ↦ separableLpEmbedding 𝕜 E x n` is continuous. -/
@[continuity, fun_prop]
theorem continuous_separableLpEmbedding_apply (n : ℕ) :
    Continuous fun x : E ↦ separableLpEmbedding 𝕜 E x n :=
  (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 n).continuous.comp continuous_separableLpEmbedding

/-- `separableLpEmbedding` is Borel measurable for any Borel structure on `ℓ²(ℕ, 𝕜)`. -/
@[fun_prop]
theorem measurable_separableLpEmbedding
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace ℓ²(ℕ, 𝕜)] [BorelSpace ℓ²(ℕ, 𝕜)] :
    Measurable (separableLpEmbedding 𝕜 E) :=
  (continuous_separableLpEmbedding (𝕜 := 𝕜) (E := E)).measurable

/-- Each coordinate map `x ↦ separableLpEmbedding 𝕜 E x n` is Borel measurable. -/
@[fun_prop]
theorem measurable_separableLpEmbedding_apply [MeasurableSpace E] [BorelSpace E] (n : ℕ) :
    Measurable fun x : E ↦ separableLpEmbedding 𝕜 E x n :=
  (continuous_separableLpEmbedding_apply (𝕜 := 𝕜) (E := E) n).measurable

/-- Polarized Parseval identity for `separableLpEmbedding` (`HasSum` form). -/
theorem hasSum_inner_separableLpEmbedding (x y : E) :
    HasSum
      (fun n : ℕ ↦ starRingEnd 𝕜 (separableLpEmbedding 𝕜 E x n) * separableLpEmbedding 𝕜 E y n)
      ⟪x, y⟫_𝕜 := by
  have h := lp.hasSum_inner (𝕜 := 𝕜) (separableLpEmbedding 𝕜 E x) (separableLpEmbedding 𝕜 E y)
  rw [inner_separableLpEmbedding] at h
  simpa only [RCLike.inner_apply'] using h

/-- Polarized Parseval identity for `separableLpEmbedding` (`tsum` form). -/
theorem tsum_inner_separableLpEmbedding (x y : E) :
    ∑' n : ℕ, starRingEnd 𝕜 (separableLpEmbedding 𝕜 E x n) * separableLpEmbedding 𝕜 E y n =
      ⟪x, y⟫_𝕜 :=
  (hasSum_inner_separableLpEmbedding x y).tsum_eq

/-- Norm-square Parseval identity for `separableLpEmbedding` (`HasSum` form). -/
theorem hasSum_norm_sq_separableLpEmbedding (x : E) :
    HasSum (fun n : ℕ ↦ ‖separableLpEmbedding 𝕜 E x n‖ ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (separableLpEmbedding 𝕜 E x)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, norm_separableLpEmbedding] using h

/-- Norm-square Parseval identity for `separableLpEmbedding` (`tsum` form). -/
theorem tsum_norm_sq_separableLpEmbedding (x : E) :
    ∑' n : ℕ, ‖separableLpEmbedding 𝕜 E x n‖ ^ 2 = ‖x‖ ^ 2 :=
  (hasSum_norm_sq_separableLpEmbedding x).tsum_eq

/-- Coordinatewise squared-distance Parseval identity for `separableLpEmbedding`. -/
theorem tsum_norm_sq_sub_separableLpEmbedding (x y : E) :
    ∑' n : ℕ, ‖separableLpEmbedding 𝕜 E x n - separableLpEmbedding 𝕜 E y n‖ ^ 2 =
      ‖x - y‖ ^ 2 := by
  have h := tsum_norm_sq_separableLpEmbedding (𝕜 := 𝕜) (x - y)
  simpa only [map_sub, lp.coeFn_sub, Pi.sub_apply] using h

end EmbeddingAPI

section RealParseval

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace.SeparableSpace F]

/-- Inner-product series identity for `separableLpEmbedding ℝ F` (`HasSum` form). -/
theorem hasSum_mul_separableLpEmbedding_real (x y : F) :
    HasSum (fun n : ℕ ↦ separableLpEmbedding ℝ F x n * separableLpEmbedding ℝ F y n) ⟪x, y⟫_ℝ := by
  have h := hasSum_inner_separableLpEmbedding (𝕜 := ℝ) x y
  simp only [starRingEnd_apply, star_trivial] at h
  exact h

/-- Inner-product series identity for `separableLpEmbedding ℝ F` (`tsum` form). -/
theorem tsum_mul_separableLpEmbedding_real (x y : F) :
    ∑' n : ℕ, separableLpEmbedding ℝ F x n * separableLpEmbedding ℝ F y n = ⟪x, y⟫_ℝ :=
  (hasSum_mul_separableLpEmbedding_real x y).tsum_eq

/-- Squared-distance series identity for `separableLpEmbedding ℝ F` (`HasSum` form). -/
theorem hasSum_sq_sub_separableLpEmbedding_real (x y : F) :
    HasSum (fun n : ℕ ↦ (separableLpEmbedding ℝ F x n - separableLpEmbedding ℝ F y n) ^ 2)
      (‖x - y‖ ^ 2) := by
  have h := hasSum_norm_sq_separableLpEmbedding (𝕜 := ℝ) (x - y)
  simpa only [map_sub, lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs] using h

/-- Squared-distance series identity for `separableLpEmbedding ℝ F` (`tsum` form). -/
theorem tsum_sq_sub_separableLpEmbedding_real (x y : F) :
    ∑' n : ℕ, (separableLpEmbedding ℝ F x n - separableLpEmbedding ℝ F y n) ^ 2 = ‖x - y‖ ^ 2 :=
  (hasSum_sq_sub_separableLpEmbedding_real x y).tsum_eq

end RealParseval

/-! ### Closed Range and Orthogonal Retraction -/

section ProjectionDef

/-- The range of `separableLpEmbedding 𝕜 E` is a closed subspace of `ℓ²(ℕ, 𝕜)`. -/
theorem isClosed_range_separableLpEmbedding (𝕜 E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] :
    IsClosed (LinearMap.range (separableLpEmbedding 𝕜 E).toLinearMap : Set ℓ²(ℕ, 𝕜)) :=
  (separableLpEmbedding 𝕜 E).isometry.isUniformInducing.isComplete_range.isClosed

/-- Orthogonal projection retraction from `ℓ²(ℕ, 𝕜)` onto `E`, defined by projecting
orthogonally onto the closed range of `separableLpEmbedding 𝕜 E` and inverting the isometry. -/
def separableLpProj (𝕜 E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] :
    ℓ²(ℕ, 𝕜) →L[𝕜] E :=
  have : CompleteSpace ↥(LinearMap.range (separableLpEmbedding 𝕜 E).toLinearMap) :=
    (isClosed_range_separableLpEmbedding 𝕜 E).completeSpace_coe
  (separableLpEmbedding 𝕜 E).equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (LinearMap.range (separableLpEmbedding 𝕜 E).toLinearMap).orthogonalProjectionOnto

end ProjectionDef

section ProjectionAPI

variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E]

/-- `separableLpProj 𝕜 E` is a left inverse of `separableLpEmbedding 𝕜 E`. -/
@[simp, grind =]
theorem separableLpProj_separableLpEmbedding (x : E) :
    separableLpProj 𝕜 E (separableLpEmbedding 𝕜 E x) = x := by
  have : CompleteSpace ↥(LinearMap.range (separableLpEmbedding 𝕜 E).toLinearMap) :=
    (isClosed_range_separableLpEmbedding 𝕜 E).completeSpace_coe
  let Φ := separableLpEmbedding 𝕜 E
  let R := LinearMap.range Φ.toLinearMap
  have hmem : Φ x ∈ R := ⟨x, rfl⟩
  have hproj : R.orthogonalProjectionOnto (Φ x) = ⟨Φ x, hmem⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨Φ x, hmem⟩
  change Φ.equivRange.symm (R.orthogonalProjectionOnto (Φ x)) = x
  rw [hproj]
  exact Φ.equivRange.symm_apply_apply x

/-- `separableLpProj 𝕜 E` is continuous. -/
@[continuity, fun_prop]
theorem continuous_separableLpProj : Continuous (separableLpProj 𝕜 E) :=
  (separableLpProj 𝕜 E).continuous

/-- `separableLpProj 𝕜 E` is Borel measurable for any Borel structure on `ℓ²(ℕ, 𝕜)`. -/
@[fun_prop]
theorem measurable_separableLpProj
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace ℓ²(ℕ, 𝕜)] [BorelSpace ℓ²(ℕ, 𝕜)] :
    Measurable (separableLpProj 𝕜 E) :=
  (continuous_separableLpProj (𝕜 := 𝕜) (E := E)).measurable

/-- Membership in the range of `separableLpEmbedding 𝕜 E` is characterized by being fixed by
`separableLpEmbedding 𝕜 E ∘ separableLpProj 𝕜 E`. -/
theorem mem_range_separableLpEmbedding_iff (y : ℓ²(ℕ, 𝕜)) :
    y ∈ LinearMap.range (separableLpEmbedding 𝕜 E).toLinearMap ↔
      separableLpEmbedding 𝕜 E (separableLpProj 𝕜 E y) = y := by
  refine ⟨fun hy ↦ ?_, fun h ↦ ⟨separableLpProj 𝕜 E y, h⟩⟩
  rcases hy with ⟨x, rfl⟩
  rw [LinearIsometry.coe_toLinearMap, separableLpProj_separableLpEmbedding]

/-- `separableLpProj 𝕜 E` is a contraction (`‖separableLpProj 𝕜 E y‖ ≤ ‖y‖`). -/
theorem norm_separableLpProj_le (y : ℓ²(ℕ, 𝕜)) :
    ‖separableLpProj 𝕜 E y‖ ≤ ‖y‖ := by
  have : CompleteSpace ↥(LinearMap.range (separableLpEmbedding 𝕜 E).toLinearMap) :=
    (isClosed_range_separableLpEmbedding 𝕜 E).completeSpace_coe
  let Φ := separableLpEmbedding 𝕜 E
  let R := LinearMap.range Φ.toLinearMap
  change ‖Φ.equivRange.symm (R.orthogonalProjectionOnto y)‖ ≤ ‖y‖
  rw [Φ.equivRange.symm.norm_map]
  exact R.norm_orthogonalProjectionOnto_apply_le y

/-- Re-embedding `separableLpProj 𝕜 E y` gives the closest point in the range of
`separableLpEmbedding 𝕜 E` to `y`, orthogonal to
`y - separableLpEmbedding 𝕜 E (separableLpProj 𝕜 E y)`. -/
theorem inner_separableLpEmbedding_sub_separableLpProj (x : E) (y : ℓ²(ℕ, 𝕜)) :
    ⟪separableLpEmbedding 𝕜 E x,
        y - separableLpEmbedding 𝕜 E (separableLpProj 𝕜 E y)⟫_𝕜 = 0 := by
  have : CompleteSpace ↥(LinearMap.range (separableLpEmbedding 𝕜 E).toLinearMap) :=
    (isClosed_range_separableLpEmbedding 𝕜 E).completeSpace_coe
  let Φ := separableLpEmbedding 𝕜 E
  let R := LinearMap.range Φ.toLinearMap
  have hcoe : Φ (separableLpProj 𝕜 E y) = R.starProjection y := by
    change (Φ.equivRange (Φ.equivRange.symm (R.orthogonalProjectionOnto y)) : ℓ²(ℕ, 𝕜)) =
      R.starProjection y
    rw [Φ.equivRange.apply_symm_apply]
    rfl
  rw [hcoe, inner_eq_zero_symm]
  exact R.starProjection_inner_eq_zero y (Φ x) ⟨x, rfl⟩

/-- Pythagorean identity for approximation in `ℓ²(ℕ, 𝕜)` by `separableLpEmbedding`:
for every `x : E` and `y : ℓ²(ℕ, 𝕜)`,
`‖separableLpEmbedding 𝕜 E x - y‖ ^ 2` splits as
`‖x - separableLpProj 𝕜 E y‖ ^ 2 + ‖separableLpEmbedding 𝕜 E (separableLpProj 𝕜 E y) - y‖ ^ 2`. -/
theorem norm_sq_separableLpEmbedding_sub_eq (x : E) (y : ℓ²(ℕ, 𝕜)) :
    ‖separableLpEmbedding 𝕜 E x - y‖ ^ 2 =
      ‖x - separableLpProj 𝕜 E y‖ ^ 2 +
        ‖separableLpEmbedding 𝕜 E (separableLpProj 𝕜 E y) - y‖ ^ 2 := by
  let Φ := separableLpEmbedding 𝕜 E
  let c := separableLpProj 𝕜 E y
  have horth : ⟪Φ x - Φ c, Φ c - y⟫_𝕜 = 0 := by
    have h1 := inner_separableLpEmbedding_sub_separableLpProj (x - c) y
    rw [map_sub] at h1
    rw [← neg_eq_zero, ← inner_neg_right, neg_sub]
    exact h1
  have hsplit : Φ x - y = (Φ x - Φ c) + (Φ c - y) := by abel
  rw [hsplit, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth,
    ← map_sub, ← sq, ← sq, ← sq, norm_separableLpEmbedding]

/-- Projecting an arbitrary `y : ℓ²(ℕ, 𝕜)` back to `E` does not increase the distance
to any `x : E`. -/
theorem norm_sub_separableLpProj_le (x : E) (y : ℓ²(ℕ, 𝕜)) :
    ‖x - separableLpProj 𝕜 E y‖ ≤ ‖separableLpEmbedding 𝕜 E x - y‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_separableLpEmbedding_sub_eq]
  linarith [sq_nonneg ‖separableLpEmbedding 𝕜 E (separableLpProj 𝕜 E y) - y‖]

end ProjectionAPI

/-! ### Domain-Authentic Witnesses -/

section Witnesses

/-- Finite-dimensional positive witness on `EuclideanSpace ℝ (Fin 3)`: the space admits a
countable Hilbert basis indexed by a subset of `ℕ`, does not admit a `HilbertBasis ℕ`, and its
`separableLpEmbedding` preserves distinctness, distances, and the Parseval squared-distance sum. -/
theorem witness_separableLpEmbedding_finThree :
    (∃ s : Set ℕ, Nonempty (HilbertBasis s ℝ (EuclideanSpace ℝ (Fin 3)))) ∧
    ¬ Nonempty (HilbertBasis ℕ ℝ (EuclideanSpace ℝ (Fin 3))) ∧
    ∃ x y : EuclideanSpace ℝ (Fin 3), x ≠ y ∧
      separableLpEmbedding ℝ (EuclideanSpace ℝ (Fin 3)) x ≠
        separableLpEmbedding ℝ (EuclideanSpace ℝ (Fin 3)) y ∧
      ∑' n : ℕ,
        (separableLpEmbedding ℝ (EuclideanSpace ℝ (Fin 3)) x n -
          separableLpEmbedding ℝ (EuclideanSpace ℝ (Fin 3)) y n) ^ 2 = 2 := by
  refine ⟨exists_hilbertBasis_nat_subtype, ?_, ?_⟩
  · rintro ⟨b⟩
    have : Finite ℕ := b.orthonormal.linearIndependent.finite
    exact not_finite ℕ
  · let e := EuclideanSpace.basisFun (Fin 3) ℝ
    refine ⟨e 0, e 1, ?_, ?_, ?_⟩
    · intro h
      have h01 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h
      simp [e] at h01
    · intro h
      have hxy := separableLpEmbedding_injective h
      have h01 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) hxy
      simp [e] at h01
    · rw [tsum_sq_sub_separableLpEmbedding_real]
      rw [sub_eq_add_neg, sq,
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) (e 0) (-e 1)
          (by rw [inner_neg_right, e.orthonormal.2 (by decide), neg_zero]),
        norm_neg, e.orthonormal.1 0, e.orthonormal.1 1]
      norm_num

/-- Zero-dimensional positive witness on `EuclideanSpace ℝ (Fin 0)`: `separableLpEmbedding`
exists uniformly and maps every vector to `0`. -/
theorem witness_separableLpEmbedding_finZero :
    (∃ s : Set ℕ, Nonempty (HilbertBasis s ℝ (EuclideanSpace ℝ (Fin 0)))) ∧
    ∀ x : EuclideanSpace ℝ (Fin 0),
      separableLpEmbedding ℝ (EuclideanSpace ℝ (Fin 0)) x = 0 := by
  refine ⟨exists_hilbertBasis_nat_subtype, fun x ↦ ?_⟩
  rw [Subsingleton.elim x 0, map_zero]

/-- Infinite-dimensional positive witness on `ℓ²(ℕ, ℝ)`: the space is separable,
not finite-dimensional, admits a `HilbertBasis ℕ ℝ`, and its `separableLpEmbedding` preserves the
orthonormal pair `lp.single 2 0 1` and `lp.single 2 1 1`. -/
theorem witness_separableLpEmbedding_lpNat :
    let : TopologicalSpace.SeparableSpace ℓ²(ℕ, ℝ) := lp.separableSpace (by norm_num)
    TopologicalSpace.SeparableSpace ℓ²(ℕ, ℝ) ∧
    ¬ Module.Finite ℝ ℓ²(ℕ, ℝ) ∧
    Nonempty (HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ)) ∧
    let Φ := separableLpEmbedding ℝ ℓ²(ℕ, ℝ)
    let e₀ : ℓ²(ℕ, ℝ) := lp.single 2 0 1
    let e₁ : ℓ²(ℕ, ℝ) := lp.single 2 1 1
    ‖Φ e₀‖ = 1 ∧ ‖Φ e₁‖ = 1 ∧ ⟪Φ e₀, Φ e₁⟫_ℝ = 0 ∧ ‖Φ e₀ - Φ e₁‖ ^ 2 = 2 := by
  let : TopologicalSpace.SeparableSpace ℓ²(ℕ, ℝ) := lp.separableSpace (by norm_num)
  have hnotfin : ¬ Module.Finite ℝ ℓ²(ℕ, ℝ) := by
    intro hfin
    let b : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ) := default
    have : Finite ℕ := b.orthonormal.linearIndependent.finite
    exact not_finite ℕ
  refine ⟨inferInstance, hnotfin, exists_hilbertBasis_nat_of_not_finite hnotfin, ?_⟩
  dsimp only
  let Φ := separableLpEmbedding ℝ ℓ²(ℕ, ℝ)
  let e₀ : ℓ²(ℕ, ℝ) := lp.single 2 0 1
  let e₁ : ℓ²(ℕ, ℝ) := lp.single 2 1 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, lp.norm_single]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, lp.norm_single]
  have horth : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, lp.inner_single_left, lp.single_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [norm_separableLpEmbedding, he₀]
  · rw [norm_separableLpEmbedding, he₁]
  · rw [inner_separableLpEmbedding, horth]
  · rw [← map_sub, norm_separableLpEmbedding, sub_eq_add_neg, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) e₀ (-e₁)
        (by rw [inner_neg_right, horth, neg_zero]),
      norm_neg, he₀, he₁]
    norm_num

/-- Negative non-separable witness: `ℓ²(ℝ, ℝ)` is not separable, because its
standard orthonormal family `{lp.single 2 x 1 | x : ℝ}` is indexed by the uncountable type `ℝ`.
-/
theorem witness_not_separableSpace_lp_real :
    ¬ TopologicalSpace.SeparableSpace ℓ²(ℝ, ℝ) := by
  intro hsep
  let v : ℝ → ℓ²(ℝ, ℝ) := fun x ↦ lp.single 2 x (1 : ℝ)
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro x y
    simp only [v, lp.inner_single_left, lp.single_apply, Pi.single_apply, RCLike.inner_apply',
      map_one]
    by_cases h : x = y <;> simp [h]
  have hcount : Countable ℝ := hv.countable_of_separableSpace
  exact Cardinal.not_countable_real Set.countable_univ

end Witnesses

end InnerProductSpace
