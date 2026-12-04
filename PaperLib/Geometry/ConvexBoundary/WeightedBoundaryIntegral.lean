module

public import PaperLib.Geometry.ConvexBoundary.ConvexPerimeter
public import PaperLib.Geometry.ConvexBoundary.LipschitzCover
public import PaperLib.Geometry.ConvexBoundary.WeightedGraphIntegral

import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Weighted Power-of-Norm Integrals on Boundaries of Open Convex Sets

This module establishes global weighted power-of-norm boundary integral estimates for arbitrary
open convex sets `Ω ⊆ EuclideanSpace ℝ (Fin (n + 1))` with respect to `n`-dimensional Euclidean
Hausdorff measure `μHE[n]`.

## Overview

Combining the exact `2 * (n + 1)`-chart `√n`-Lipschitz graph cover of `frontier Ω` from
`LipschitzCover`, the single-graph Hardy–Littlewood rearrangement and exterior dyadic bounds from
`WeightedGraphIntegral`, and convex boundary perimeter monotonicity from `ConvexPerimeter`, we
prove:

1. **Chart–graph bridge and union bound**: every chart image
   `(coordSplitEquiv n i).symm '' (TauCeti.normalGraphEmbedding g '' D)` equals
   `graphMap n i g '' D` and hence lies in `Set.range (graphMap n i g)`, giving a finite cover
   inequality for `∫⁻` with no measurability assumption on the integrand or domain.
2. **Global weighted boundary integral inequality (`0 ≤ β < n`)**: there exists a universal finite
   positive constant `C = ConvexBoundary.weightedBoundaryConstant n β` depending only on `n` and
   `β` such that for every open convex `Ω ⊆ EuclideanSpace ℝ (Fin (n + 1))` and every subset
   `E ⊆ frontier Ω` (with no measurability assumption),
   `∫⁻ x in E, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] ≤ C * (μHE[n] E) ^ (((n : ℝ) - β) / (n : ℝ))`.
3. **Exterior ball-complement bound (`n < β`)**: there exists a universal finite positive constant
   `C = ConvexBoundary.exteriorBoundaryConstant n β` depending only on `n` and `β` such that for
   every open convex `Ω`,
   `∫⁻ x in frontier Ω \ Metric.ball 0 1, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] ≤ C`.
4. **Interior unit-ball bound (`β < n`)**: there exists a universal finite positive constant `C`
   depending only on `n` and `β` such that for every open convex `Ω`,
   `∫⁻ x in frontier Ω ∩ Metric.ball 0 1, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] ≤ C`.
5. **Real-power `ENNReal.ofReal` variants, non-vacuity, and sharpness witnesses**: matching bounds
   for `ENNReal.ofReal (‖x‖ ^ (-β))`, positive witnesses on an open half-space and the open unit
   disk in `EuclideanSpace ℝ (Fin 2)`, and critical-exponent divergence witnesses (`β = n`, `n ≥ 1`)
   showing `= ⊤` on both `frontier H ∩ ball 0 1` and `frontier H \ ball 0 1`.

## Main declarations

- `ConvexBoundary.symm_coordSplitEquiv_normalGraphEmbedding`,
  `ConvexBoundary.symm_coordSplitEquiv_image_normalGraphEmbedding`,
  `ConvexBoundary.symm_coordSplitEquiv_image_normalGraphEmbedding_subset_range`,
  `ConvexBoundary.setLIntegral_le_sum_of_subset_iUnion_union`,
  `ConvexBoundary.setLIntegral_ofReal_norm_rpow_eq_setLIntegral_norm_rpow`:
  chart–graph bridge, finite-cover `lintegral` bound, and `ofReal` power equivalence.
- `ConvexBoundary.weightedBoundaryConstant`, `ConvexBoundary.weightedBoundaryConstant_def`,
  `ConvexBoundary.weightedBoundaryConstant_pos`, `ConvexBoundary.weightedBoundaryConstant_lt_top`,
  `ConvexBoundary.setLIntegral_norm_rpow_frontier_subset_le_const`,
  `ConvexBoundary.setLIntegral_norm_rpow_frontier_subset_le`,
  `ConvexBoundary.setLIntegral_ofReal_norm_rpow_frontier_subset_le`:
  universal weighted boundary integral inequality for `0 ≤ β < n`.
- `ConvexBoundary.exteriorBoundaryConstant`, `ConvexBoundary.exteriorBoundaryConstant_def`,
  `ConvexBoundary.exteriorBoundaryConstant_pos`, `ConvexBoundary.exteriorBoundaryConstant_lt_top`,
  `ConvexBoundary.setLIntegral_norm_rpow_frontier_sdiff_ball_le_const`,
  `ConvexBoundary.setLIntegral_norm_rpow_frontier_sdiff_ball_le`,
  `ConvexBoundary.setLIntegral_ofReal_norm_rpow_frontier_sdiff_ball_le`:
  exterior ball-complement weighted integral bound for `n < β`.
- `ConvexBoundary.setLIntegral_norm_rpow_frontier_inter_ball_le`,
  `ConvexBoundary.setLIntegral_ofReal_norm_rpow_frontier_inter_ball_le`:
  interior unit-ball weighted integral bound for `β < n`.
- `ConvexBoundary.halfSpace_weighted_boundary_integral_witness`,
  `ConvexBoundary.unitBall_weighted_boundary_integral_witness`,
  `ConvexBoundary.halfSpace_weighted_boundary_integral_critical_eq_top`:
  non-vacuity and critical-exponent sharpness witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal

namespace ConvexBoundary

/-! ### 1. Chart–Graph Bridge and Finite-Cover Integral Bound -/

section Bridge

@[simp, grind =]
theorem symm_coordSplitEquiv_normalGraphEmbedding (n : ℕ) (i : Fin (n + 1))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    (coordSplitEquiv n i).symm (TauCeti.normalGraphEmbedding g z) = graphMap n i g z := by
  rw [graphMap_def]
  congr 1
  exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))

/-- The image of a vertical graph `TauCeti.normalGraphEmbedding g '' D` under
`(coordSplitEquiv n i).symm` equals `graphMap n i g '' D`. -/
theorem symm_coordSplitEquiv_image_normalGraphEmbedding (n : ℕ) (i : Fin (n + 1))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n))) :
    (coordSplitEquiv n i).symm '' (TauCeti.normalGraphEmbedding g '' D) = graphMap n i g '' D := by
  rw [Set.image_image]
  exact Set.image_congr fun z _ ↦ symm_coordSplitEquiv_normalGraphEmbedding n i g z

/-- Every Lipschitz cover chart image `(coordSplitEquiv n i).symm '' (normalGraphEmbedding g '' D)`
is contained in `Set.range (graphMap n i g)`. -/
theorem symm_coordSplitEquiv_image_normalGraphEmbedding_subset_range (n : ℕ) (i : Fin (n + 1))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n))) :
    (coordSplitEquiv n i).symm '' (TauCeti.normalGraphEmbedding g '' D) ⊆
      Set.range (graphMap n i g) := by
  rw [symm_coordSplitEquiv_image_normalGraphEmbedding]
  exact Set.image_subset_range _ _

/-- Finite-cover subadditivity for Lebesgue set integrals over a two-family finite union, without
any measurability assumptions on `E`, `S₁`, `S₂`, or `f`. -/
theorem setLIntegral_le_sum_of_subset_iUnion_union {α ι₁ ι₂ : Type*} [MeasurableSpace α]
    [Fintype ι₁] [Fintype ι₂] (μ : Measure α) (f : α → ℝ≥0∞) {E : Set α}
    {S₁ : ι₁ → Set α} {S₂ : ι₂ → Set α}
    (hE : E ⊆ (⋃ i, S₁ i) ∪ (⋃ j, S₂ j)) :
    ∫⁻ x in E, f x ∂μ ≤
      (∑ i : ι₁, ∫⁻ x in E ∩ S₁ i, f x ∂μ) + ∑ j : ι₂, ∫⁻ x in E ∩ S₂ j, f x ∂μ := by
  have hcov : E ⊆ (⋃ i : ι₁, E ∩ S₁ i) ∪ (⋃ j : ι₂, E ∩ S₂ j) := by
    intro x hx
    rcases hE hx with h1 | h2
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
      exact Or.inl (mem_iUnion.2 ⟨i, hx, hi⟩)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h2
      exact Or.inr (mem_iUnion.2 ⟨j, hx, hj⟩)
  calc ∫⁻ x in E, f x ∂μ
      ≤ ∫⁻ x in (⋃ i : ι₁, E ∩ S₁ i) ∪ (⋃ j : ι₂, E ∩ S₂ j), f x ∂μ :=
        lintegral_mono_set hcov
    _ ≤ (∫⁻ x in ⋃ i : ι₁, E ∩ S₁ i, f x ∂μ) + ∫⁻ x in ⋃ j : ι₂, E ∩ S₂ j, f x ∂μ :=
        lintegral_union_le _ _ _
    _ ≤ (∑' i : ι₁, ∫⁻ x in E ∩ S₁ i, f x ∂μ) + ∑' j : ι₂, ∫⁻ x in E ∩ S₂ j, f x ∂μ :=
        add_le_add (lintegral_iUnion_le _ _) (lintegral_iUnion_le _ _)
    _ = (∑ i : ι₁, ∫⁻ x in E ∩ S₁ i, f x ∂μ) + ∑ j : ι₂, ∫⁻ x in E ∩ S₂ j, f x ∂μ := by
        rw [tsum_fintype, tsum_fintype]

private lemma euclideanHausdorffMeasure_singleton_eq_zero' {X : Type*}
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ} (hn : 1 ≤ n) (x : X) :
    μHE[n] ({x} : Set X) = 0 := by
  rcases Measure.euclideanHausdorffMeasure_zero_or_top (show 0 < n by omega) ({x} : Set X) with
    h0 | htop
  · exact h0
  · exfalso
    rw [Measure.euclideanHausdorffMeasure_zero, Measure.hausdorffMeasure_zero_singleton] at htop
    exact ENNReal.one_ne_top htop

/-- For `1 ≤ n`, `μHE[n] {0} = 0`, so the real-valued power `ENNReal.ofReal (‖x‖ ^ γ)` and the
extended-nonnegative power `(ENNReal.ofReal ‖x‖) ^ γ` have identical set `lintegral`s on any set
`E` and any exponent `γ : ℝ`. -/
theorem setLIntegral_ofReal_norm_rpow_eq_setLIntegral_norm_rpow {X : Type*}
    [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X] {n : ℕ} (hn : 1 ≤ n)
    (γ : ℝ) (E : Set X) :
    ∫⁻ x in E, ENNReal.ofReal (‖x‖ ^ γ) ∂μHE[n] =
      ∫⁻ x in E, (ENNReal.ofReal ‖x‖) ^ γ ∂μHE[n] := by
  have hzeroE : (μHE[n].restrict E) ({0} : Set X) = 0 :=
    le_antisymm ((Measure.restrict_le_self _).trans_eq
      (euclideanHausdorffMeasure_singleton_eq_zero' hn 0)) zero_le
  have hne : ∀ᵐ x ∂(μHE[n].restrict E), x ≠ 0 := by
    rw [ae_iff]
    simpa [Set.ofPred_eq_eq_singleton'] using hzeroE
  refine lintegral_congr_ae ?_
  filter_upwards [hne] with x hx
  exact (ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hx)).symm

private lemma setLIntegral_ofReal_norm_rpow_eq_of_subset_compl_ball {X : Type*}
    [NormedAddCommGroup X] [MeasurableSpace X] {μ : Measure X}
    {E : Set X} (hE_meas : MeasurableSet E) (hE : E ⊆ (ball (0 : X) 1)ᶜ) (γ : ℝ) :
    ∫⁻ x in E, ENNReal.ofReal (‖x‖ ^ γ) ∂μ =
      ∫⁻ x in E, (ENNReal.ofReal ‖x‖) ^ γ ∂μ := by
  refine setLIntegral_congr_fun hE_meas fun x hx ↦ ?_
  have hx1 : 1 ≤ ‖x‖ := by simpa [mem_ball_zero_iff] using hE hx
  exact (ENNReal.ofReal_rpow_of_pos (zero_lt_one.trans_le hx1)).symm

end Bridge

/-! ### 2. Weighted Boundary Integral Bound (`0 ≤ β < n`) -/

section WeightedBoundary

/-- Explicit universal constant bounding the weighted boundary integral
`∫⁻ x in E, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n]` for `E ⊆ frontier Ω` when `0 ≤ β < n`. -/
def weightedBoundaryConstant (n : ℕ) (β : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * ((n : ℝ) + 1) * √((n : ℝ) + 1) ^ n * ((n : ℝ) / ((n : ℝ) - β)) *
    (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (β / (n : ℝ)))

/-- Definitional unfolding of `ConvexBoundary.weightedBoundaryConstant`. -/
theorem weightedBoundaryConstant_def (n : ℕ) (β : ℝ) :
    weightedBoundaryConstant n β =
      ENNReal.ofReal (2 * ((n : ℝ) + 1) * √((n : ℝ) + 1) ^ n * ((n : ℝ) / ((n : ℝ) - β)) *
        (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (β / (n : ℝ))) := by
  rfl

/-- `ConvexBoundary.weightedBoundaryConstant n β` is strictly positive whenever `0 ≤ β < n`. -/
theorem weightedBoundaryConstant_pos {n : ℕ} {β : ℝ} (hβ₀ : 0 ≤ β) (hβn : β < n) :
    0 < weightedBoundaryConstant n β := by
  rw [weightedBoundaryConstant_def, ENNReal.ofReal_pos]
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt hβ₀ hβn
  have hden : 0 < (n : ℝ) - β := sub_pos.2 hβn
  have hω : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) one_pos).ne'
      measure_ball_lt_top.ne
  positivity

/-- `ConvexBoundary.weightedBoundaryConstant n β` is always finite. -/
theorem weightedBoundaryConstant_lt_top (n : ℕ) (β : ℝ) :
    weightedBoundaryConstant n β < ⊤ :=
  ENNReal.ofReal_lt_top

/-- **Global weighted boundary integral inequality (explicit constant).** For `0 ≤ β < n`, any
open convex set `Ω ⊆ EuclideanSpace ℝ (Fin (n + 1))`, and any subset `E ⊆ frontier Ω` (with no
measurability assumption),
`∫⁻ x in E, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] ≤`
`weightedBoundaryConstant n β * (μHE[n] E) ^ (((n : ℝ) - β) / (n : ℝ))`. -/
theorem setLIntegral_norm_rpow_frontier_subset_le_const {n : ℕ} {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβn : β < n) {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : E ⊆ frontier Ω) :
    ∫⁻ x in E, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] ≤
      weightedBoundaryConstant n β * (μHE[n] E) ^ (((n : ℝ) - β) / (n : ℝ)) := by
  obtain ⟨gLow, gHigh, hgLow_lip, hgHigh_lip, _, _, hcov⟩ :=
    exists_exact_lipschitzCover hopen hconv (le_refl (Real.sqrt n))
  let S₁ : Fin (n + 1) → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun i ↦
    (coordSplitEquiv n i).symm ''
      (TauCeti.normalGraphEmbedding (gLow i) '' lowerChartDomain Ω i (Real.sqrt n))
  let S₂ : Fin (n + 1) → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun i ↦
    (coordSplitEquiv n i).symm ''
      (TauCeti.normalGraphEmbedding (gHigh i) '' upperChartDomain Ω i (Real.sqrt n))
  have hE_cov : E ⊆ (⋃ i, S₁ i) ∪ (⋃ i, S₂ i) := hE.trans hcov.subset
  have hexp_nonneg : 0 ≤ ((n : ℝ) - β) / (n : ℝ) :=
    div_nonneg (sub_nonneg.2 hβn.le) (Nat.cast_nonneg n)
  have hL_sq : (Real.toNNReal (Real.sqrt n) : ℝ) ^ 2 = (n : ℝ) := by
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg n), Real.sq_sqrt (Nat.cast_nonneg n)]
  set c₁ : ℝ≥0∞ := ENNReal.ofReal (√((n : ℝ) + 1) ^ n * ((n : ℝ) / ((n : ℝ) - β)) *
    (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (β / (n : ℝ)))
  have hc₁_eq :
      ENNReal.ofReal (√(1 + ((Real.sqrt n).toNNReal : ℝ) ^ 2) ^ n * ((n : ℝ) / ((n : ℝ) - β)) *
        (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (β / (n : ℝ))) = c₁ := by
    rw [hL_sq, add_comm 1 (n : ℝ)]
  have hterm₁ : ∀ i : Fin (n + 1),
      ∫⁻ x in E ∩ S₁ i, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] ≤
        c₁ * (μHE[n] E) ^ (((n : ℝ) - β) / (n : ℝ)) := by
    intro i
    have hsub : E ∩ S₁ i ⊆ Set.range (graphMap n i (gLow i)) :=
      inter_subset_right.trans
        (symm_coordSplitEquiv_image_normalGraphEmbedding_subset_range n i (gLow i) _)
    calc ∫⁻ x in E ∩ S₁ i, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n]
        ≤ c₁ * (μHE[n] (E ∩ S₁ i)) ^ (((n : ℝ) - β) / (n : ℝ)) := by
          rw [← hc₁_eq]
          exact setLIntegral_norm_rpow_le_of_subset_range_graphMap i (hgLow_lip i) hβ₀ hβn hsub
      _ ≤ c₁ * (μHE[n] E) ^ (((n : ℝ) - β) / (n : ℝ)) :=
          mul_le_mul_right
            (ENNReal.rpow_le_rpow (measure_mono inter_subset_left) hexp_nonneg) c₁
  have hterm₂ : ∀ i : Fin (n + 1),
      ∫⁻ x in E ∩ S₂ i, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] ≤
        c₁ * (μHE[n] E) ^ (((n : ℝ) - β) / (n : ℝ)) := by
    intro i
    have hsub : E ∩ S₂ i ⊆ Set.range (graphMap n i (gHigh i)) :=
      inter_subset_right.trans
        (symm_coordSplitEquiv_image_normalGraphEmbedding_subset_range n i (gHigh i) _)
    calc ∫⁻ x in E ∩ S₂ i, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n]
        ≤ c₁ * (μHE[n] (E ∩ S₂ i)) ^ (((n : ℝ) - β) / (n : ℝ)) := by
          rw [← hc₁_eq]
          exact setLIntegral_norm_rpow_le_of_subset_range_graphMap i (hgHigh_lip i) hβ₀ hβn hsub
      _ ≤ c₁ * (μHE[n] E) ^ (((n : ℝ) - β) / (n : ℝ)) :=
          mul_le_mul_right
            (ENNReal.rpow_le_rpow (measure_mono inter_subset_left) hexp_nonneg) c₁
  have hsum_eq :
      (((n + 1 : ℕ) : ℝ≥0∞) * (c₁ * (μHE[n] E) ^ (((n : ℝ) - β) / (n : ℝ))) +
        ((n + 1 : ℕ) : ℝ≥0∞) * (c₁ * (μHE[n] E) ^ (((n : ℝ) - β) / (n : ℝ)))) =
        weightedBoundaryConstant n β * (μHE[n] E) ^ (((n : ℝ) - β) / (n : ℝ)) := by
    have hfac :
        ((n + 1 : ℕ) : ℝ≥0∞) + ((n + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 * ((n : ℝ) + 1)) := by
      rw [← two_mul, Nat.cast_add, Nat.cast_one,
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
        ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]
    have hc_nonneg :
        0 ≤ √((n : ℝ) + 1) ^ n * ((n : ℝ) / ((n : ℝ) - β)) *
          (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (β / (n : ℝ)) := by
      have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hden : 0 ≤ (n : ℝ) - β := sub_nonneg.2 hβn.le
      positivity
    calc (((n + 1 : ℕ) : ℝ≥0∞) * (c₁ * (μHE[n] E) ^ (((n : ℝ) - β) / (n : ℝ))) +
          ((n + 1 : ℕ) : ℝ≥0∞) * (c₁ * (μHE[n] E) ^ (((n : ℝ) - β) / (n : ℝ))))
        = (((n + 1 : ℕ) : ℝ≥0∞) + ((n + 1 : ℕ) : ℝ≥0∞)) * c₁ *
            (μHE[n] E) ^ (((n : ℝ) - β) / (n : ℝ)) := by ring
      _ = ENNReal.ofReal (2 * ((n : ℝ) + 1)) * c₁ *
            (μHE[n] E) ^ (((n : ℝ) - β) / (n : ℝ)) := by rw [hfac]
      _ = weightedBoundaryConstant n β * (μHE[n] E) ^ (((n : ℝ) - β) / (n : ℝ)) := by
          rw [weightedBoundaryConstant_def]
          congr 1
          dsimp [c₁]
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  calc ∫⁻ x in E, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n]
      ≤ (∑ i : Fin (n + 1), ∫⁻ x in E ∩ S₁ i, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n]) +
          ∑ i : Fin (n + 1), ∫⁻ x in E ∩ S₂ i, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] :=
        setLIntegral_le_sum_of_subset_iUnion_union μHE[n] _ hE_cov
    _ ≤ (∑ _ : Fin (n + 1), c₁ * (μHE[n] E) ^ (((n : ℝ) - β) / (n : ℝ))) +
          ∑ _ : Fin (n + 1), c₁ * (μHE[n] E) ^ (((n : ℝ) - β) / (n : ℝ)) :=
        add_le_add (Finset.sum_le_sum fun i _ ↦ hterm₁ i)
          (Finset.sum_le_sum fun i _ ↦ hterm₂ i)
    _ = ((n + 1 : ℕ) : ℝ≥0∞) * (c₁ * (μHE[n] E) ^ (((n : ℝ) - β) / (n : ℝ))) +
          ((n + 1 : ℕ) : ℝ≥0∞) * (c₁ * (μHE[n] E) ^ (((n : ℝ) - β) / (n : ℝ))) := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = weightedBoundaryConstant n β * (μHE[n] E) ^ (((n : ℝ) - β) / (n : ℝ)) := hsum_eq

/-- **Global weighted boundary integral inequality (`0 ≤ β < n`).** There exists a universal finite
positive constant `C` depending only on `n` and `β` such that for every open convex set
`Ω ⊆ EuclideanSpace ℝ (Fin (n + 1))` and every subset `E ⊆ frontier Ω` (with no measurability
assumption),
`∫⁻ x in E, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] ≤ C * (μHE[n] E) ^ (((n : ℝ) - β) / (n : ℝ))`. -/
theorem setLIntegral_norm_rpow_frontier_subset_le {n : ℕ} {β : ℝ} (hβ₀ : 0 ≤ β) (hβn : β < n) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), IsOpen Ω → Convex ℝ Ω →
        ∀ E ⊆ frontier Ω,
          ∫⁻ x in E, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] ≤
            C * (μHE[n] E) ^ (((n : ℝ) - β) / (n : ℝ)) :=
  ⟨weightedBoundaryConstant n β, weightedBoundaryConstant_pos hβ₀ hβn,
    (weightedBoundaryConstant_lt_top n β).ne,
    fun _ hopen hconv _ hE ↦ setLIntegral_norm_rpow_frontier_subset_le_const hβ₀ hβn hopen hconv hE⟩

/-- Real-power `ENNReal.ofReal (‖x‖ ^ (-β))` version of
`ConvexBoundary.setLIntegral_norm_rpow_frontier_subset_le` for `0 ≤ β < n`. -/
theorem setLIntegral_ofReal_norm_rpow_frontier_subset_le {n : ℕ} {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβn : β < n) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), IsOpen Ω → Convex ℝ Ω →
        ∀ E ⊆ frontier Ω,
          ∫⁻ x in E, ENNReal.ofReal (‖x‖ ^ (-β)) ∂μHE[n] ≤
            C * (μHE[n] E) ^ (((n : ℝ) - β) / (n : ℝ)) := by
  have hn : 1 ≤ n := by
    have : 0 < n := by exact_mod_cast lt_of_le_of_lt hβ₀ hβn
    omega
  refine ⟨weightedBoundaryConstant n β, weightedBoundaryConstant_pos hβ₀ hβn,
    (weightedBoundaryConstant_lt_top n β).ne, fun Ω hopen hconv E hE ↦ ?_⟩
  rw [setLIntegral_ofReal_norm_rpow_eq_setLIntegral_norm_rpow hn (-β) E]
  exact setLIntegral_norm_rpow_frontier_subset_le_const hβ₀ hβn hopen hconv hE

end WeightedBoundary

/-! ### 3. Exterior Ball-Complement Bound (`n < β`) -/

section ExteriorBallComplement

/-- Explicit universal constant bounding the exterior weighted boundary integral
`∫⁻ x in frontier Ω \ Metric.ball 0 1, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n]` for `n < β`. -/
def exteriorBoundaryConstant (n : ℕ) (β : ℝ) : ℝ≥0∞ :=
  2 * ((n : ℝ≥0∞) + 1) * exteriorGraphConstant n (Real.sqrt n).toNNReal β

/-- Definitional unfolding of `ConvexBoundary.exteriorBoundaryConstant`. -/
theorem exteriorBoundaryConstant_def (n : ℕ) (β : ℝ) :
    exteriorBoundaryConstant n β =
      2 * ((n : ℝ≥0∞) + 1) * exteriorGraphConstant n (Real.sqrt n).toNNReal β := by
  rfl

/-- `ConvexBoundary.exteriorBoundaryConstant n β` is strictly positive whenever `n < β`. -/
theorem exteriorBoundaryConstant_pos {n : ℕ} {β : ℝ} (hβ : (n : ℝ) < β) :
    0 < exteriorBoundaryConstant n β := by
  rw [exteriorBoundaryConstant_def]
  have h1 : (0 : ℝ≥0∞) < 2 * ((n : ℝ≥0∞) + 1) := by positivity
  exact ENNReal.mul_pos h1.ne' (exteriorGraphConstant_pos _ hβ).ne'

/-- `ConvexBoundary.exteriorBoundaryConstant n β` is always finite. -/
theorem exteriorBoundaryConstant_lt_top (n : ℕ) (β : ℝ) :
    exteriorBoundaryConstant n β < ⊤ := by
  rw [exteriorBoundaryConstant_def]
  have hfin : 2 * ((n : ℝ≥0∞) + 1) ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.ofNat_ne_top ?_
    exact ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩
  exact ENNReal.mul_lt_top hfin.lt_top (exteriorGraphConstant_lt_top _ _ β)

/-- **Exterior ball-complement bound (explicit constant).** For `(n : ℝ) < β` and any open convex
set `Ω ⊆ EuclideanSpace ℝ (Fin (n + 1))`,
`∫⁻ x in frontier Ω \ ball 0 1, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] ≤`
`exteriorBoundaryConstant n β`. -/
theorem setLIntegral_norm_rpow_frontier_sdiff_ball_le_const {n : ℕ} {β : ℝ} (hβ : (n : ℝ) < β)
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω) :
    ∫⁻ x in frontier Ω \ ball 0 1, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] ≤
      exteriorBoundaryConstant n β := by
  obtain ⟨gLow, gHigh, hgLow_lip, hgHigh_lip, _, _, hcov⟩ :=
    exists_exact_lipschitzCover hopen hconv (le_refl (Real.sqrt n))
  let S₁ : Fin (n + 1) → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun i ↦
    Set.range (graphMap n i (gLow i))
  let S₂ : Fin (n + 1) → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun i ↦
    Set.range (graphMap n i (gHigh i))
  have hcov_range : frontier Ω \ ball 0 1 ⊆ (⋃ i, S₁ i) ∪ (⋃ i, S₂ i) := by
    refine sdiff_subset.trans (hcov.subset.trans ?_)
    exact union_subset_union
      (iUnion_mono fun i ↦ symm_coordSplitEquiv_image_normalGraphEmbedding_subset_range n i _ _)
      (iUnion_mono fun i ↦ symm_coordSplitEquiv_image_normalGraphEmbedding_subset_range n i _ _)
  have hterm₁ : ∀ i : Fin (n + 1),
      ∫⁻ x in (frontier Ω \ ball 0 1) ∩ S₁ i, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] ≤
        exteriorGraphConstant n (Real.sqrt n).toNNReal β := by
    intro i
    have hsub : (frontier Ω \ ball 0 1) ∩ S₁ i ⊆ S₁ i \ ball 0 1 :=
      fun _ hx ↦ ⟨hx.2, hx.1.2⟩
    exact (lintegral_mono_set hsub).trans
      (setLIntegral_norm_rpow_range_graphMap_sdiff_ball_le i (hgLow_lip i) hβ)
  have hterm₂ : ∀ i : Fin (n + 1),
      ∫⁻ x in (frontier Ω \ ball 0 1) ∩ S₂ i, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] ≤
        exteriorGraphConstant n (Real.sqrt n).toNNReal β := by
    intro i
    have hsub : (frontier Ω \ ball 0 1) ∩ S₂ i ⊆ S₂ i \ ball 0 1 :=
      fun _ hx ↦ ⟨hx.2, hx.1.2⟩
    exact (lintegral_mono_set hsub).trans
      (setLIntegral_norm_rpow_range_graphMap_sdiff_ball_le i (hgHigh_lip i) hβ)
  calc ∫⁻ x in frontier Ω \ ball 0 1, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n]
      ≤ (∑ i : Fin (n + 1),
            ∫⁻ x in (frontier Ω \ ball 0 1) ∩ S₁ i, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n]) +
          ∑ i : Fin (n + 1),
            ∫⁻ x in (frontier Ω \ ball 0 1) ∩ S₂ i, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] :=
        setLIntegral_le_sum_of_subset_iUnion_union μHE[n] _ hcov_range
    _ ≤ (∑ _ : Fin (n + 1), exteriorGraphConstant n (Real.sqrt n).toNNReal β) +
          ∑ _ : Fin (n + 1), exteriorGraphConstant n (Real.sqrt n).toNNReal β :=
        add_le_add (Finset.sum_le_sum fun i _ ↦ hterm₁ i)
          (Finset.sum_le_sum fun i _ ↦ hterm₂ i)
    _ = exteriorBoundaryConstant n β := by
        rw [exteriorBoundaryConstant_def]
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- **Exterior ball-complement bound (`n < β`).** There exists a universal finite positive constant
`C` depending only on `n` and `β` such that for every open convex set
`Ω ⊆ EuclideanSpace ℝ (Fin (n + 1))`,
`∫⁻ x in frontier Ω \ ball 0 1, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] ≤ C`. -/
theorem setLIntegral_norm_rpow_frontier_sdiff_ball_le {n : ℕ} {β : ℝ} (hβ : (n : ℝ) < β) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), IsOpen Ω → Convex ℝ Ω →
        ∫⁻ x in frontier Ω \ ball 0 1, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] ≤ C :=
  ⟨exteriorBoundaryConstant n β, exteriorBoundaryConstant_pos hβ,
    (exteriorBoundaryConstant_lt_top n β).ne,
    fun _ hopen hconv ↦ setLIntegral_norm_rpow_frontier_sdiff_ball_le_const hβ hopen hconv⟩

/-- Real-power `ENNReal.ofReal (‖x‖ ^ (-β))` version of
`ConvexBoundary.setLIntegral_norm_rpow_frontier_sdiff_ball_le` for `n < β`. -/
theorem setLIntegral_ofReal_norm_rpow_frontier_sdiff_ball_le {n : ℕ} {β : ℝ} (hβ : (n : ℝ) < β) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), IsOpen Ω → Convex ℝ Ω →
        ∫⁻ x in frontier Ω \ ball 0 1, ENNReal.ofReal (‖x‖ ^ (-β)) ∂μHE[n] ≤ C := by
  refine ⟨exteriorBoundaryConstant n β, exteriorBoundaryConstant_pos hβ,
    (exteriorBoundaryConstant_lt_top n β).ne, fun Ω hopen hconv ↦ ?_⟩
  rw [setLIntegral_ofReal_norm_rpow_eq_of_subset_compl_ball
    (isClosed_frontier.measurableSet.diff measurableSet_ball)
    (fun _ hx ↦ hx.2) (-β)]
  exact setLIntegral_norm_rpow_frontier_sdiff_ball_le_const hβ hopen hconv

end ExteriorBallComplement

/-! ### 4. Interior Unit-Ball Bound (`β < n`) -/

section InteriorUnitBall

private lemma hausdorffMeasure_frontier_inter_ball_le_ball {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω) :
    μHE[n] (frontier Ω ∩ ball 0 1) ≤
      μHE[n] (frontier (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by
    rw [finrank_euclideanSpace_fin, Nat.add_sub_cancel]
  simpa only [hdim] using
    hconv.euclideanHausdorffMeasure_frontier_inter_ball_le_frontier_ball hopen 0 1

private lemma hausdorffMeasure_frontier_unitBall_lt_top (n : ℕ) :
    μHE[n] (frontier (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) < ⊤ := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by
    rw [finrank_euclideanSpace_fin, Nat.add_sub_cancel]
  have hball := Convex.euclideanHausdorffMeasure_frontier_lt_top_of_isOpen
    (convex_ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) isOpen_ball isBounded_ball
  simpa only [hdim] using hball

/-- **Interior unit-ball bound (`β < n`).** There exists a universal finite positive constant `C`
depending only on `n` and `β` such that for every open convex set
`Ω ⊆ EuclideanSpace ℝ (Fin (n + 1))`,
`∫⁻ x in frontier Ω ∩ ball 0 1, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] ≤ C`. -/
theorem setLIntegral_norm_rpow_frontier_inter_ball_le {n : ℕ} {β : ℝ} (hβ : β < (n : ℝ)) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), IsOpen Ω → Convex ℝ Ω →
        ∫⁻ x in frontier Ω ∩ ball 0 1, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] ≤ C := by
  set M : ℝ≥0∞ := μHE[n] (frontier (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
  have hM_lt : M < ⊤ := hausdorffMeasure_frontier_unitBall_lt_top n
  by_cases hβ₀ : 0 ≤ β
  · have hexp_nonneg : 0 ≤ ((n : ℝ) - β) / (n : ℝ) :=
      div_nonneg (sub_nonneg.2 hβ.le) (Nat.cast_nonneg n)
    set C₀ : ℝ≥0∞ := weightedBoundaryConstant n β
    set C : ℝ≥0∞ := max 1 (C₀ * M ^ (((n : ℝ) - β) / (n : ℝ)))
    have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
    have hC_lt : C < ⊤ :=
      max_lt ENNReal.one_lt_top
        (ENNReal.mul_lt_top (weightedBoundaryConstant_lt_top n β)
          (ENNReal.rpow_lt_top_of_nonneg hexp_nonneg hM_lt.ne))
    refine ⟨C, hC_pos, hC_lt.ne, fun Ω hopen hconv ↦ ?_⟩
    have hle := setLIntegral_norm_rpow_frontier_subset_le_const hβ₀ hβ
      (hopen.inter isOpen_ball) (hconv.inter (convex_ball 0 1))
      (frontier_inter_isOpen_subset isOpen_ball)
    calc ∫⁻ x in frontier Ω ∩ ball 0 1, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n]
        ≤ C₀ * (μHE[n] (frontier Ω ∩ ball 0 1)) ^ (((n : ℝ) - β) / (n : ℝ)) := hle
      _ ≤ C₀ * M ^ (((n : ℝ) - β) / (n : ℝ)) :=
          mul_le_mul_right
            (ENNReal.rpow_le_rpow (hausdorffMeasure_frontier_inter_ball_le_ball hopen hconv)
              hexp_nonneg) C₀
      _ ≤ C := le_max_right _ _
  · have hneg_nonneg : 0 ≤ -β := neg_nonneg.2 (le_of_not_ge hβ₀)
    set C : ℝ≥0∞ := max 1 M
    have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
    have hC_lt : C < ⊤ := max_lt ENNReal.one_lt_top hM_lt
    refine ⟨C, hC_pos, hC_lt.ne, fun Ω hopen hconv ↦ ?_⟩
    have hmeas : MeasurableSet (frontier Ω ∩ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      isClosed_frontier.measurableSet.inter measurableSet_ball
    calc ∫⁻ x in frontier Ω ∩ ball 0 1, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n]
        ≤ ∫⁻ _ in frontier Ω ∩ ball 0 1, (1 : ℝ≥0∞) ∂μHE[n] := by
          refine setLIntegral_mono' hmeas fun x hx ↦ ?_
          have h1 : ENNReal.ofReal ‖x‖ ≤ 1 := by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.1 hx.2).le
          calc (ENNReal.ofReal ‖x‖) ^ (-β)
              ≤ (1 : ℝ≥0∞) ^ (-β) := ENNReal.rpow_le_rpow h1 hneg_nonneg
            _ = 1 := ENNReal.one_rpow (-β)
      _ = μHE[n] (frontier Ω ∩ ball 0 1) := by simp
      _ ≤ M := hausdorffMeasure_frontier_inter_ball_le_ball hopen hconv
      _ ≤ C := le_max_right _ _

/-- Real-power `ENNReal.ofReal (‖x‖ ^ (-β))` version of
`ConvexBoundary.setLIntegral_norm_rpow_frontier_inter_ball_le` for `β < n`. -/
theorem setLIntegral_ofReal_norm_rpow_frontier_inter_ball_le {n : ℕ} {β : ℝ} (hβ : β < (n : ℝ)) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), IsOpen Ω → Convex ℝ Ω →
        ∫⁻ x in frontier Ω ∩ ball 0 1, ENNReal.ofReal (‖x‖ ^ (-β)) ∂μHE[n] ≤ C := by
  obtain ⟨C, hC_pos, hC_top, hbound⟩ := setLIntegral_norm_rpow_frontier_inter_ball_le hβ
  refine ⟨C, hC_pos, hC_top, fun Ω hopen hconv ↦ ?_⟩
  by_cases hβ₀ : 0 ≤ β
  · have hn : 1 ≤ n := by
      have : 0 < n := by exact_mod_cast lt_of_le_of_lt hβ₀ hβ
      omega
    rw [setLIntegral_ofReal_norm_rpow_eq_setLIntegral_norm_rpow hn (-β)]
    exact hbound Ω hopen hconv
  · have hneg_nonneg : 0 ≤ -β := neg_nonneg.2 (le_of_not_ge hβ₀)
    have hpt :
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ENNReal.ofReal (‖x‖ ^ (-β))) =
          fun x ↦ (ENNReal.ofReal ‖x‖) ^ (-β) :=
      funext fun x ↦ (ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) hneg_nonneg).symm
    rw [hpt]
    exact hbound Ω hopen hconv

end InteriorUnitBall

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma isOpen_lowerHalfSpace (n : ℕ) :
    IsOpen {x : EuclideanSpace ℝ (Fin (n + 1)) | x 0 < 0} :=
  isOpen_lt (EuclideanSpace.proj (0 : Fin (n + 1))).continuous continuous_const

private lemma convex_lowerHalfSpace (n : ℕ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin (n + 1)) | x 0 < 0} := by
  intro x hx y hy a b ha hb hab
  change (a • x + b • y) 0 < 0
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hx' : x 0 < 0 := hx
  have hy' : y 0 < 0 := hy
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab; rw [hab, zero_mul, zero_add, one_mul]; exact hy'
  · have : b * y 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hy'.le
    linarith [mul_neg_of_pos_of_neg ha' hx']

private lemma frontier_lowerHalfSpace (n : ℕ) :
    frontier {x : EuclideanSpace ℝ (Fin (n + 1)) | x 0 < 0} =
      Set.range (graphMap n 0 (fun _ ↦ 0)) := by
  set H : Set (EuclideanSpace ℝ (Fin (n + 1))) := {x | x 0 < 0}
  have hcl : closure H = {x : EuclideanSpace ℝ (Fin (n + 1)) | x 0 ≤ 0} := by
    refine Subset.antisymm
      (closure_minimal (fun _ hx ↦ show _ ≤ 0 from le_of_lt hx)
        (isClosed_le (EuclideanSpace.proj (0 : Fin (n + 1))).continuous continuous_const))
      fun x hx ↦ Metric.mem_closure_iff.2 fun ε hε ↦ ?_
    set e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 (1 : ℝ)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    refine ⟨x - (ε / 2) • e₀, ?_, ?_⟩
    · change (x - (ε / 2) • e₀) 0 < 0
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e₀, PiLp.single_apply,
        ite_true, mul_one]
      have hx' : x 0 ≤ 0 := hx
      linarith
    · rw [dist_eq_norm, sub_sub_cancel, norm_smul, he₀, mul_one,
        Real.norm_of_nonneg (half_pos hε).le]
      exact half_lt_self hε
  ext x
  rw [frontier, (isOpen_lowerHalfSpace n).interior_eq, hcl, Set.mem_sdiff, mem_range_graphMap_iff]
  change (x 0 ≤ 0 ∧ ¬ x 0 < 0) ↔ x 0 = 0
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 (not_lt.1 h2), fun h ↦ ⟨h.le, not_lt.2 h.ge⟩⟩

private lemma frontier_lowerHalfSpace_inter_ball (n : ℕ) :
    frontier {x : EuclideanSpace ℝ (Fin (n + 1)) | x 0 < 0} ∩ ball 0 1 =
      graphMap n 0 (fun _ ↦ 0) '' ball 0 1 := by
  rw [frontier_lowerHalfSpace]
  ext x
  constructor
  · rintro ⟨⟨z, rfl⟩, hx⟩
    refine ⟨z, ?_, rfl⟩
    rw [mem_ball_zero_iff] at hx ⊢
    rwa [← sq_lt_sq₀ (norm_nonneg z) zero_le_one,
      ← show ‖graphMap n 0 (fun _ ↦ 0) z‖ ^ 2 = ‖z‖ ^ 2 by
        rw [graphMap_norm_sq]; simp,
      sq_lt_sq₀ (norm_nonneg _) zero_le_one]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨z, rfl⟩, ?_⟩
    rw [mem_ball_zero_iff] at hz ⊢
    rwa [← sq_lt_sq₀ (norm_nonneg _) zero_le_one, graphMap_norm_sq,
      show ((0 : ℝ) ^ 2 + ‖z‖ ^ 2) = ‖z‖ ^ 2 by simp,
      sq_lt_sq₀ (norm_nonneg z) zero_le_one]

/-- Positive non-vacuity witness on the open convex half-space `H = {x : ℝ² | x 0 < 0}`:
both the interior weighted integral (`β = 1 / 2`) over `frontier H ∩ ball 0 1` and the exterior
weighted integral (`β = 2`) over `frontier H \ ball 0 1` are strictly positive and finite. -/
theorem halfSpace_weighted_boundary_integral_witness :
    let H : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 < 0}
    IsOpen H ∧ Convex ℝ H ∧
      0 < μHE[1] (frontier H ∩ ball 0 1) ∧ μHE[1] (frontier H ∩ ball 0 1) < ⊤ ∧
      0 < ∫⁻ x in frontier H ∩ ball 0 1, (ENNReal.ofReal ‖x‖) ^ (-(1 / 2 : ℝ)) ∂μHE[1] ∧
      ∫⁻ x in frontier H ∩ ball 0 1, (ENNReal.ofReal ‖x‖) ^ (-(1 / 2 : ℝ)) ∂μHE[1] < ⊤ ∧
      0 < ∫⁻ x in frontier H \ ball 0 1, (ENNReal.ofReal ‖x‖) ^ (-(2 : ℝ)) ∂μHE[1] ∧
      ∫⁻ x in frontier H \ ball 0 1, (ENNReal.ofReal ‖x‖) ^ (-(2 : ℝ)) ∂μHE[1] < ⊤ := by
  set H : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 < 0}
  obtain ⟨_, hmu_pos, hmu_lt, hint_pos, hint_lt, hext_pos, hext_le, hext_const_lt⟩ :=
    flatLine_graphMap_weighted_integral_witness
  have hfront_eq : frontier H = Set.range (graphMap 1 0 (fun _ ↦ 0)) :=
    frontier_lowerHalfSpace 1
  have hinter_eq : frontier H ∩ ball 0 1 = graphMap 1 0 (fun _ ↦ 0) '' ball 0 1 :=
    frontier_lowerHalfSpace_inter_ball 1
  refine ⟨isOpen_lowerHalfSpace 1, convex_lowerHalfSpace 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hinter_eq] using hmu_pos
  · simpa only [hinter_eq] using hmu_lt
  · simpa only [hinter_eq] using hint_pos
  · simpa only [hinter_eq] using hint_lt
  · simpa only [hfront_eq] using hext_pos
  · simpa only [hfront_eq] using hext_le.trans_lt hext_const_lt

/-- Positive non-vacuity witness on the bounded open convex unit disk `B = ball 0 1 ⊆ ℝ²`:
for every `β : ℝ`,
`∫⁻ x in frontier B, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[1] = ENNReal.ofReal (2 * π)`,
providing a concrete positive finite evaluation for both `β = 1 / 2` and `β = 2` (since
`frontier B \ ball 0 1 = frontier B`). -/
theorem unitBall_weighted_boundary_integral_witness :
    let B : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    IsOpen B ∧ Convex ℝ B ∧
      frontier B \ ball 0 1 = frontier B ∧
      ∫⁻ x in frontier B, (ENNReal.ofReal ‖x‖) ^ (-(1 / 2 : ℝ)) ∂μHE[1] =
        ENNReal.ofReal (2 * Real.pi) ∧
      ∫⁻ x in frontier B \ ball 0 1, (ENNReal.ofReal ‖x‖) ^ (-(2 : ℝ)) ∂μHE[1] =
        ENNReal.ofReal (2 * Real.pi) := by
  set B : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
  have hfr : frontier B = sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := frontier_ball 0 one_ne_zero
  have hsdiff : frontier B \ ball 0 1 = frontier B := by
    rw [hfr]
    exact sdiff_eq_left.2 (Set.disjoint_left.2 fun x hx1 hx2 ↦
      ne_of_lt (mem_ball_zero_iff.1 hx2) (mem_sphere_zero_iff_norm.1 hx1))
  have heval : ∀ β : ℝ,
      ∫⁻ x in frontier B, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[1] = ENNReal.ofReal (2 * Real.pi) := by
    intro β
    have hcongr :
        ∫⁻ x in frontier B, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[1] =
          ∫⁻ _ in frontier B, (1 : ℝ≥0∞) ∂μHE[1] := by
      refine setLIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ ?_
      rw [hfr, mem_sphere_zero_iff_norm] at hx
      rw [hx, ENNReal.ofReal_one, ENNReal.one_rpow]
    rw [hcongr, setLIntegral_one]
    exact Convex.perimeter_eq_euclideanHausdorffMeasure_frontier_ball_euclideanFinTwo.2.1
  refine ⟨isOpen_ball, convex_ball 0 1, hsdiff, heval (1 / 2), ?_⟩
  rw [hsdiff]
  exact heval 2

/-- **Sharpness witness at the critical exponent `β = n` (`n ≥ 1`).** For the open convex
half-space `H = {x : EuclideanSpace ℝ (Fin (n + 1)) | x 0 < 0}`, both the interior weighted
integral over `frontier H ∩ ball 0 1` and the exterior weighted integral over
`frontier H \ ball 0 1` diverge to `⊤`, certifying that neither `β < n` nor `n < β` can be
relaxed to `β = n`. -/
theorem halfSpace_weighted_boundary_integral_critical_eq_top {n : ℕ} (hn : 1 ≤ n) :
    let H : Set (EuclideanSpace ℝ (Fin (n + 1))) := {x | x 0 < 0}
    IsOpen H ∧ Convex ℝ H ∧
      ∫⁻ x in frontier H ∩ ball 0 1, (ENNReal.ofReal ‖x‖) ^ (-(n : ℝ)) ∂μHE[n] = ⊤ ∧
      ∫⁻ x in frontier H \ ball 0 1, (ENNReal.ofReal ‖x‖) ^ (-(n : ℝ)) ∂μHE[n] = ⊤ := by
  set H : Set (EuclideanSpace ℝ (Fin (n + 1))) := {x | x 0 < 0}
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ 0
  have hinter_eq : frontier H ∩ ball 0 1 = graphMap n 0 g '' ball 0 1 :=
    frontier_lowerHalfSpace_inter_ball n
  have hfront_eq : frontier H = Set.range (graphMap n 0 g) :=
    frontier_lowerHalfSpace n
  have hnorm_eq : ∀ z : EuclideanSpace ℝ (Fin n), ‖graphMap n 0 g z‖ = ‖z‖ := fun z ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), graphMap_norm_sq]; simp [g]
  have hinter_top :
      ∫⁻ x in frontier H ∩ ball 0 1, (ENNReal.ofReal ‖x‖) ^ (-(n : ℝ)) ∂μHE[n] = ⊤ := by
    have hzeroE : (μHE[n].restrict (frontier H ∩ ball 0 1)) ({0} : Set _) = 0 :=
      le_antisymm ((Measure.restrict_le_self _).trans_eq
        (euclideanHausdorffMeasure_singleton_eq_zero' hn 0)) zero_le
    have hne : ∀ᵐ x ∂(μHE[n].restrict (frontier H ∩ ball 0 1)), x ≠ 0 := by
      rw [ae_iff]
      simpa [Set.ofPred_eq_eq_singleton'] using hzeroE
    have hcongr :
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ (ENNReal.ofReal ‖x‖) ^ (-(n : ℝ)))
          =ᵐ[μHE[n].restrict (frontier H ∩ ball 0 1)]
            fun x ↦ ENNReal.ofReal (‖x‖ ^ (-(n : ℝ))) := by
      filter_upwards [hne] with x hx
      exact ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hx)
    have hvol_zero :
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ({0} : Set _) = 0 := by
      refine le_antisymm ((Measure.restrict_le_self _).trans_eq ?_) zero_le
      rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume n]
      exact euclideanHausdorffMeasure_singleton_eq_zero' hn 0
    have hne_vol : ∀ᵐ z ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)), z ≠ 0 := by
      rw [ae_iff]
      simpa [Set.ofPred_eq_eq_singleton'] using hvol_zero
    have hcongr_vol :
        (fun z : EuclideanSpace ℝ (Fin n) ↦ (ENNReal.ofReal ‖z‖) ^ (-(n : ℝ)))
          =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)]
            fun z ↦ ENNReal.ofReal (‖z‖ ^ (-(n : ℝ))) := by
      filter_upwards [hne_vol] with z hz
      exact ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hz)
    have hlayer_mu :
        ∫⁻ x in frontier H ∩ ball 0 1, (ENNReal.ofReal ‖x‖) ^ (-(n : ℝ)) ∂μHE[n] =
          ∫⁻ t in Ioi (0 : ℝ),
            μHE[n] ({x : EuclideanSpace ℝ (Fin (n + 1)) | t < ‖x‖ ^ (-(n : ℝ))} ∩
              (frontier H ∩ ball 0 1)) := by
      rw [lintegral_congr_ae hcongr,
        lintegral_eq_lintegral_meas_lt _
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (continuous_norm.measurable.pow_const (-(n : ℝ))).aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ Measure.restrict_apply ?_
      exact measurableSet_lt measurable_const (continuous_norm.measurable.pow_const (-(n : ℝ)))
    have hlayer_vol :
        ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
            (ENNReal.ofReal ‖z‖) ^ (-(n : ℝ)) ∂volume =
          ∫⁻ t in Ioi (0 : ℝ),
            volume ({z : EuclideanSpace ℝ (Fin n) | t < ‖z‖ ^ (-(n : ℝ))} ∩ ball 0 1) := by
      rw [lintegral_congr_ae hcongr_vol,
        lintegral_eq_lintegral_meas_lt _
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (continuous_norm.measurable.pow_const (-(n : ℝ))).aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ Measure.restrict_apply ?_
      exact measurableSet_lt measurable_const (continuous_norm.measurable.pow_const (-(n : ℝ)))
    have hle :
        ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
            (ENNReal.ofReal ‖z‖) ^ (-(n : ℝ)) ∂volume ≤
          ∫⁻ x in frontier H ∩ ball 0 1, (ENNReal.ofReal ‖x‖) ^ (-(n : ℝ)) ∂μHE[n] := by
      rw [hlayer_mu, hlayer_vol]
      refine setLIntegral_mono' measurableSet_Ioi fun t _ ↦ ?_
      have himg_sub :
          graphMap n 0 g '' ({z : EuclideanSpace ℝ (Fin n) | t < ‖z‖ ^ (-(n : ℝ))} ∩ ball 0 1) ⊆
            {x : EuclideanSpace ℝ (Fin (n + 1)) | t < ‖x‖ ^ (-(n : ℝ))} ∩
              (frontier H ∩ ball 0 1) := by
        rintro _ ⟨z, ⟨hz_t, hz_b⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · change t < ‖graphMap n 0 g z‖ ^ (-(n : ℝ))
          rwa [hnorm_eq]
        · rw [hinter_eq]
          exact ⟨z, hz_b, rfl⟩
      exact (volume_preimage_le_hausdorffMeasure_graphMap n 0 g _).trans (measure_mono himg_sub)
    rw [setLIntegral_norm_rpow_neg_dim_ball_eq_top hn] at hle
    exact top_unique hle
  refine ⟨isOpen_lowerHalfSpace n, convex_lowerHalfSpace n, hinter_top, ?_⟩
  rw [hfront_eq]
  exact setLIntegral_norm_rpow_neg_dim_range_graphMap_zero_sdiff_ball_eq_top hn 0

end Witnesses

end ConvexBoundary

end
