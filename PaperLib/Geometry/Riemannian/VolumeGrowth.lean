/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Homogeneous
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Completeness
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Metric
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow

/-!
# Controlled Ball-Volume Bounds and Riemannian Product Distances

This module proves under standard Lean axioms uniform two-sided ball-volume bounds on homogeneous
metric measure spaces and Riemannian manifolds, stability under products and equivalent product
metrics, and the comparison between the Riemannian product distance on `M × N` and the factor
Riemannian distances.

## Main results

* `PaperLib.Riemannian.measure_ball_eq_of_isometry_measurePreserving`,
  `PaperLib.Riemannian.uniform_ball_measure_bounds_of_isPretransitive`,
  `PaperLib.Riemannian.uniform_ball_measure_bounds_of_compact`,
  `PaperLib.Riemannian.riemannianVolume_ball_eq_of_isPretransitive_isom`,
  `PaperLib.Riemannian.uniform_ball_riemannianVolume_bounds_of_homogeneous`,
  `PaperLib.Riemannian.uniform_ball_riemannianVolume_bounds_of_compact`,
  `PaperLib.Riemannian.uniform_ball_volume_bounds_euclideanSpace`,
  `PaperLib.Riemannian.uniform_ball_riemannianVolume_bounds_upperHalfSpace`,
  `PaperLib.Riemannian.uniform_ball_measure_bounds_prod_max`,
  `PaperLib.Riemannian.uniform_ball_measure_bounds_of_le_add_of_max_le`: uniform positive lower
  and finite upper bounds on `r`-ball measures for homogeneous spaces, compact spaces, and
  products.
* `PaperLib.Riemannian.riemannianEDist_prod_ge_fst`,
  `PaperLib.Riemannian.riemannianEDist_prod_ge_snd`,
  `PaperLib.Riemannian.riemannianEDist_prod_le_add`: two-sided comparison of the Riemannian product
  distance with the factor distances.
* `PaperLib.Riemannian.isRiemannianManifold_prod_ofRiemannianMetric`,
  `PaperLib.Riemannian.completeSpace_prod_ofRiemannianMetric`: induced Riemannian distance and
  completeness on products.

## References

* P. Petersen, *Riemannian Geometry*, Springer, 1998 (DOI: `10.1007/978-1-4757-6434-5`).
* J. Jost, *Riemannian Geometry and Geometric Analysis*, Springer, 1998
  (DOI: `10.1007/978-3-662-22385-7`).
* P. Li and S.-T. Yau, "On the parabolic kernel of the Schrödinger operator", *Acta Mathematica*
  **156** (1986), 153--201 (DOI: `10.1007/bf02399203`).
* P. Buser, "A note on the isoperimetric constant", *Annales scientifiques de l'École normale
  supérieure* **15** (1982), 213--230 (DOI: `10.24033/asens.1426`).
-/

public section

open Bundle Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold NNReal TauCeti Topology

noncomputable section

namespace PaperLib.Riemannian

/-! ### 1. Uniform Ball-Volume Bounds on Homogeneous Spaces and Products -/

section VolumeGrowth

/-- A measure-preserving isometry sends a metric ball to a ball of the same measure. -/
theorem measure_ball_eq_of_isometry_measurePreserving {M : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} (Φ : M ≃ᵢ M)
    (hΦ : MeasurePreserving Φ μ μ) (x : M) (r : ℝ) :
    μ (Metric.ball (Φ x) r) = μ (Metric.ball x r) := by
  rw [← show Φ ⁻¹' Metric.ball (Φ x) r = Metric.ball x r from
    ext fun y ↦ by simp [Metric.mem_ball], hΦ.measure_preimage measurableSet_ball.nullMeasurableSet]

/-- A proper metric measure space with a locally finite, open-positive measure and a transitive
action by measure-preserving isometries has uniform positive lower and finite upper bounds on the
measure of every open ball of fixed positive radius `r`. -/
theorem uniform_ball_measure_bounds_of_isPretransitive {M : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] [BorelSpace M] [ProperSpace M] {μ : Measure M}
    [Measure.IsOpenPosMeasure μ] [IsLocallyFiniteMeasure μ]
    (htrans : ∀ x y : M, ∃ Φ : M ≃ᵢ M, Φ x = y ∧ MeasurePreserving Φ μ μ)
    {r : ℝ} (hr : 0 < r) :
    (∃ c : ℝ≥0∞, 0 < c ∧ ∀ x : M, c ≤ μ (Metric.ball x r)) ∧
      (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : M, μ (Metric.ball x r) ≤ C) := by
  by_cases hM : IsEmpty M
  · exact ⟨⟨1, one_pos, hM.elim⟩, ⟨1, ENNReal.one_lt_top, hM.elim⟩⟩
  · obtain ⟨x₀⟩ := not_isEmpty_iff.mp hM
    have hpos : 0 < μ (Metric.ball x₀ r) :=
      Metric.isOpen_ball.measure_pos μ ⟨x₀, Metric.mem_ball_self hr⟩
    have hlt : μ (Metric.ball x₀ r) < ⊤ :=
      (measure_mono Metric.ball_subset_closedBall).trans_lt
        (isCompact_closedBall x₀ r).measure_lt_top
    have heq : ∀ x : M, μ (Metric.ball x r) = μ (Metric.ball x₀ r) := fun x ↦ by
      obtain ⟨Φ, hΦx, hΦμ⟩ := htrans x₀ x
      exact hΦx ▸ measure_ball_eq_of_isometry_measurePreserving Φ hΦμ x₀ r
    exact ⟨⟨μ (Metric.ball x₀ r), hpos, fun x ↦ (heq x).ge⟩,
      ⟨μ (Metric.ball x₀ r), hlt, fun x ↦ (heq x).le⟩⟩

/-- Every compact metric measure space with a locally finite, open-positive measure satisfies
uniform positive lower and finite upper bounds on the measure of `r`-balls for every `r > 0`. -/
theorem uniform_ball_measure_bounds_of_compact {M : Type*} [PseudoMetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    [Measure.IsOpenPosMeasure μ] [IsLocallyFiniteMeasure μ]
    {r : ℝ} (hr : 0 < r) :
    (∃ c : ℝ≥0∞, 0 < c ∧ ∀ x : M, c ≤ μ (Metric.ball x r)) ∧
      (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : M, μ (Metric.ball x r) ≤ C) := by
  by_cases hM : IsEmpty M
  · exact ⟨⟨1, one_pos, hM.elim⟩, ⟨1, ENNReal.one_lt_top, hM.elim⟩⟩
  · obtain ⟨x₀⟩ := not_isEmpty_iff.mp hM
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : M ↦ Metric.ball x (r / 2))
      (fun _ ↦ Metric.isOpen_ball)
      fun x _ ↦ Set.mem_iUnion.2 ⟨x, Metric.mem_ball_self (half_pos hr)⟩
    have hsn : s.Nonempty := by
      have hx₀ : x₀ ∈ ⋃ i ∈ s, Metric.ball i (r / 2) := hs (Set.mem_univ x₀)
      simp only [Set.mem_iUnion, exists_prop] at hx₀
      obtain ⟨i, hi, _⟩ := hx₀
      exact ⟨i, hi⟩
    refine ⟨⟨s.inf' hsn fun i ↦ μ (Metric.ball i (r / 2)), ?_, fun x ↦ ?_⟩,
      ⟨μ Set.univ, isCompact_univ.measure_lt_top, fun x ↦ measure_mono (Set.subset_univ _)⟩⟩
    · rw [Finset.lt_inf'_iff]
      exact fun i _ ↦ Metric.isOpen_ball.measure_pos μ ⟨i, Metric.mem_ball_self (half_pos hr)⟩
    · have hx : x ∈ ⋃ i ∈ s, Metric.ball i (r / 2) := hs (Set.mem_univ x)
      simp only [Set.mem_iUnion, exists_prop] at hx
      obtain ⟨i, hi, hxi⟩ := hx
      have hsub : Metric.ball i (r / 2) ⊆ Metric.ball x r := fun y hy ↦ by
        rw [Metric.mem_ball] at hy hxi ⊢
        calc dist y x ≤ dist y i + dist i x := dist_triangle y i x
          _ = dist y i + dist x i := by rw [dist_comm i x]
          _ < r / 2 + r / 2 := add_lt_add hy hxi
          _ = r := add_halves r
      exact (Finset.inf'_le (fun j ↦ μ (Metric.ball j (r / 2))) hi).trans (measure_mono hsub)

/-- On a homogeneous Riemannian manifold, all Riemannian balls of the same radius have the same
Riemannian volume. -/
theorem riemannianVolume_ball_eq_of_isPretransitive_isom
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [MulAction.IsPretransitive (Isom I M) M]
    (x y : M) (r : ℝ) :
    riemannianVolume I M (Metric.ball x r) = riemannianVolume I M (Metric.ball y r) := by
  obtain ⟨Φ, hΦ⟩ := MulAction.exists_smul_eq (Isom I M) y x
  exact (show Φ y = x from hΦ) ▸ measure_ball_eq_of_isometry_measurePreserving (Φ : M ≃ᵢ M)
    Φ.measurePreserving_riemannianVolume y r

private def upperHalfSpaceHomeomorph (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    UpperHalfSpace E ≃ₜ upperHalfSpaceOpens E where
  toFun x := ⟨(x : WithLp 2 (E × ℝ)),
    mem_upperHalfSpaceOpens.2 (UpperHalfSpace.snd_coe x ▸ UpperHalfSpace.height_pos x)⟩
  invFun x := UpperHalfSpace.mk x.1 (mem_upperHalfSpaceOpens.1 x.2)
  left_inv x := UpperHalfSpace.ext (UpperHalfSpace.coe_mk _ _)
  right_inv x := Subtype.ext (UpperHalfSpace.coe_mk _ _)
  continuous_toFun := (UpperHalfSpace.contMDiff_coe (E := E)).continuous.subtype_mk _
  continuous_invFun := ((UpperHalfSpace.contMDiff_coe_comp_iff (n := ∞)
    (I := 𝓘(ℝ, WithLp 2 (E × ℝ)))).1 (by
      convert (contMDiff_subtype_val (U := upperHalfSpaceOpens E)) using 1
      ext x; exact UpperHalfSpace.coe_mk x.1 _)).continuous

local instance instSecondCountableTopologyUpperHalfSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SecondCountableTopology E] :
    SecondCountableTopology (UpperHalfSpace E) :=
  let _ : SecondCountableTopology (WithLp 2 (E × ℝ)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).toHomeomorph.secondCountableTopology
  (upperHalfSpaceHomeomorph E).secondCountableTopology

local instance instIsManifoldOneOfInfty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    IsManifold I 1 M :=
  IsManifold.of_le (n := ∞) (by simp)

/-- Every complete, finite-dimensional homogeneous Riemannian manifold satisfies uniform positive
lower and finite upper bounds on the Riemannian volume of `r`-balls for every `r > 0`. -/
theorem uniform_ball_riemannianVolume_bounds_of_homogeneous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    [MulAction.IsPretransitive (Isom I M) M]
    {r : ℝ} (hr : 0 < r) :
    (∃ c : ℝ≥0∞, 0 < c ∧ ∀ x : M, c ≤ riemannianVolume I M (Metric.ball x r)) ∧
      (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : M, riemannianVolume I M (Metric.ball x r) ≤ C) := by
  by_cases hM : IsEmpty M
  · exact ⟨⟨1, one_pos, hM.elim⟩, ⟨1, ENNReal.one_lt_top, hM.elim⟩⟩
  · obtain ⟨x₀⟩ := not_isEmpty_iff.mp hM
    have _ : ProperSpace M :=
      ((TauCeti.Manifold.tfae_expDomain_eq_univ (I := I) x₀).out 3 2).1
        (inferInstance : CompleteSpace M)
    exact uniform_ball_measure_bounds_of_isPretransitive (fun x y ↦ by
      obtain ⟨Φ, hΦ⟩ := MulAction.exists_smul_eq (Isom I M) x y
      exact ⟨(Φ : M ≃ᵢ M), hΦ, Φ.measurePreserving_riemannianVolume⟩) hr

/-- Every compact, smooth, finite-dimensional Riemannian manifold satisfies uniform positive lower
and finite upper bounds on the Riemannian volume of `r`-balls for every `r > 0`. -/
theorem uniform_ball_riemannianVolume_bounds_of_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [CompactSpace M] {r : ℝ} (hr : 0 < r) :
    (∃ c : ℝ≥0∞, 0 < c ∧ ∀ x : M, c ≤ riemannianVolume I M (Metric.ball x r)) ∧
      (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : M, riemannianVolume I M (Metric.ball x r) ≤ C) :=
  uniform_ball_measure_bounds_of_compact hr

/-- Euclidean space `ℝ^n` equipped with Lebesgue measure has uniform positive lower and finite
upper bounds on `r`-ball volumes for every `r > 0`. -/
theorem uniform_ball_volume_bounds_euclideanSpace (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (∃ c : ℝ≥0∞, 0 < c ∧ ∀ x : EuclideanSpace ℝ (Fin n), c ≤ volume (Metric.ball x r)) ∧
      (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : EuclideanSpace ℝ (Fin n), volume (Metric.ball x r) ≤ C) :=
  uniform_ball_measure_bounds_of_isPretransitive (fun x y ↦
    ⟨{ toEquiv := Equiv.addLeft (y - x),
       isometry_toFun := Isometry.of_dist_eq fun a b ↦ by simp }, by simp,
     by simpa using (MeasureTheory.measurePreserving_add_left
       (volume : Measure (EuclideanSpace ℝ (Fin n))) (y - x))⟩) hr

/-- The real hyperbolic upper half-space `ℍ^{d+1}` equipped with its Riemannian distance and
Riemannian volume measure has uniform ball-volume bounds for every `r > 0`. -/
theorem uniform_ball_riemannianVolume_bounds_upperHalfSpace (d : ℕ)
    [MeasurableSpace (UpperHalfSpace (EuclideanSpace ℝ (Fin d)))]
    [BorelSpace (UpperHalfSpace (EuclideanSpace ℝ (Fin d)))]
    {r : ℝ} (hr : 0 < r) :
    (∃ c : ℝ≥0∞, 0 < c ∧ ∀ x : UpperHalfSpace (EuclideanSpace ℝ (Fin d)),
        c ≤ riemannianVolume 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
          (UpperHalfSpace (EuclideanSpace ℝ (Fin d)))
          (@Metric.ball _ (MetricSpace.ofRiemannianMetric
            𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
            (UpperHalfSpace (EuclideanSpace ℝ (Fin d)))).toPseudoMetricSpace x r)) ∧
      (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : UpperHalfSpace (EuclideanSpace ℝ (Fin d)),
        riemannianVolume 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
          (UpperHalfSpace (EuclideanSpace ℝ (Fin d)))
          (@Metric.ball _ (MetricSpace.ofRiemannianMetric
            𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
            (UpperHalfSpace (EuclideanSpace ℝ (Fin d)))).toPseudoMetricSpace x r) ≤ C) := by
  let _ : MetricSpace (UpperHalfSpace (EuclideanSpace ℝ (Fin d))) :=
    MetricSpace.ofRiemannianMetric
      𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
      (UpperHalfSpace (EuclideanSpace ℝ (Fin d)))
  have _ : CompleteSpace (UpperHalfSpace (EuclideanSpace ℝ (Fin d))) :=
    UpperHalfSpace.completeSpace_of_riemannianMetric
  exact uniform_ball_riemannianVolume_bounds_of_homogeneous
    (I := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)))
    (M := UpperHalfSpace (EuclideanSpace ℝ (Fin d))) hr

/-- Uniform ball-measure bounds are preserved by products equipped with the `ℓ^∞` product metric
and product measure. -/
theorem uniform_ball_measure_bounds_prod_max
    {M N : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N]
    [MeasurableSpace M] [MeasurableSpace N] {μ : Measure M} {ν : Measure N} [SFinite ν]
    (hM : ∀ r : ℝ, 0 < r →
      (∃ c : ℝ≥0∞, 0 < c ∧ ∀ x : M, c ≤ μ (Metric.ball x r)) ∧
      (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : M, μ (Metric.ball x r) ≤ C))
    (hN : ∀ r : ℝ, 0 < r →
      (∃ c : ℝ≥0∞, 0 < c ∧ ∀ y : N, c ≤ ν (Metric.ball y r)) ∧
      (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ y : N, ν (Metric.ball y r) ≤ C))
    {r : ℝ} (hr : 0 < r) :
    (∃ c : ℝ≥0∞, 0 < c ∧ ∀ p : M × N, c ≤ (μ.prod ν) (Metric.ball p r)) ∧
      (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ p : M × N, (μ.prod ν) (Metric.ball p r) ≤ C) := by
  obtain ⟨⟨cM, hcM, hMc⟩, ⟨CM, hCM, hMC⟩⟩ := hM r hr
  obtain ⟨⟨cN, hcN, hNc⟩, ⟨CN, hCN, hNC⟩⟩ := hN r hr
  exact ⟨⟨cM * cN, ENNReal.mul_pos hcM.ne' hcN.ne', fun p ↦ by
      rw [← ball_prod_same, Measure.prod_prod]; exact mul_le_mul' (hMc p.1) (hNc p.2)⟩,
    ⟨CM * CN, ENNReal.mul_lt_top hCM hCN, fun p ↦ by
      rw [← ball_prod_same, Measure.prod_prod]; exact mul_le_mul' (hMC p.1) (hNC p.2)⟩⟩

/-- Uniform ball-measure bounds transfer from factor spaces to any product metric satisfying
`α * max (dist p.1 q.1) (dist p.2 q.2) ≤ d p q ≤ β * (dist p.1 q.1 + dist p.2 q.2)`. -/
theorem uniform_ball_measure_bounds_of_le_add_of_max_le
    {M N : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N]
    [MeasurableSpace M] [MeasurableSpace N] {μ : Measure M} {ν : Measure N} [SFinite ν]
    (mProd : PseudoMetricSpace (M × N)) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hcomp : ∀ p q : M × N,
      α * max (dist p.1 q.1) (dist p.2 q.2) ≤ @dist (M × N) mProd.toDist p q ∧
      @dist (M × N) mProd.toDist p q ≤ β * (dist p.1 q.1 + dist p.2 q.2))
    (hM : ∀ r : ℝ, 0 < r →
      (∃ c : ℝ≥0∞, 0 < c ∧ ∀ x : M, c ≤ μ (Metric.ball x r)) ∧
      (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : M, μ (Metric.ball x r) ≤ C))
    (hN : ∀ r : ℝ, 0 < r →
      (∃ c : ℝ≥0∞, 0 < c ∧ ∀ y : N, c ≤ ν (Metric.ball y r)) ∧
      (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ y : N, ν (Metric.ball y r) ≤ C))
    {r : ℝ} (hr : 0 < r) :
    (∃ c : ℝ≥0∞, 0 < c ∧ ∀ p : M × N,
        c ≤ (μ.prod ν) (@Metric.ball (M × N) mProd p r)) ∧
      (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ p : M × N,
        (μ.prod ν) (@Metric.ball (M × N) mProd p r) ≤ C) := by
  obtain ⟨⟨cM, hcM, hMc⟩, -⟩ := hM (r / (2 * β)) (by positivity)
  obtain ⟨⟨cN, hcN, hNc⟩, -⟩ := hN (r / (2 * β)) (by positivity)
  obtain ⟨-, ⟨CM, hCM, hMC⟩⟩ := hM (r / α) (by positivity)
  obtain ⟨-, ⟨CN, hCN, hNC⟩⟩ := hN (r / α) (by positivity)
  refine ⟨⟨cM * cN, ENNReal.mul_pos hcM.ne' hcN.ne', fun p ↦ ?_⟩,
    ⟨CM * CN, ENNReal.mul_lt_top hCM hCN, fun p ↦ ?_⟩⟩
  · have hsub : Metric.ball p.1 (r / (2 * β)) ×ˢ Metric.ball p.2 (r / (2 * β)) ⊆
        @Metric.ball (M × N) mProd p r := fun q hq ↦ (hcomp q p).2.trans_lt (by
      have h1 : dist q.1 p.1 < r / (2 * β) := hq.1
      have h2 : dist q.2 p.2 < r / (2 * β) := hq.2
      calc β * (dist q.1 p.1 + dist q.2 p.2) < β * (r / (2 * β) + r / (2 * β)) := by gcongr
        _ = r := by field_simp; ring)
    exact (mul_le_mul' (hMc p.1) (hNc p.2)).trans
      ((Measure.prod_prod _ _).symm.trans_le (measure_mono hsub))
  · have hsub : @Metric.ball (M × N) mProd p r ⊆
        Metric.ball p.1 (r / α) ×ˢ Metric.ball p.2 (r / α) := fun q hq ↦ by
      have hmax := ((hcomp q p).1.trans_lt (show @dist (M × N) mProd.toDist q p < r from hq))
      rw [← lt_div_iff₀' hα] at hmax
      exact ⟨(le_max_left _ _).trans_lt hmax, (le_max_right _ _).trans_lt hmax⟩
    exact ((measure_mono hsub).trans_eq (Measure.prod_prod _ _)).trans
      (mul_le_mul' (hMC p.1) (hNC p.2))

/-! ### 2. Riemannian Product Distance Comparison and Completeness -/

section ProductDistance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- In a Riemannian product `M × N`, the Riemannian distance dominates the first factor's
Riemannian distance. -/
theorem riemannianEDist_prod_ge_fst (p q : M × N) :
    Manifold.riemannianEDist I p.1 q.1 ≤ Manifold.riemannianEDist (I.prod J) p q := by
  refine Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦
    (Manifold.riemannianEDist_le_pathELength (contMDiff_fst.comp_contMDiffOn hγ)
      (by simp [h0]) (by simp [h1]) zero_le_one).trans ?_
  simp only [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
  refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
  have h1 := mfderivWithin_comp (I := 𝓘(ℝ)) (I' := I.prod J) (I'' := I)
    (g := Prod.fst) (f := γ) (s := Icc 0 1) (u := univ) t
    (mdifferentiableAt_fst (I := I) (I' := J) (x := γ t)).mdifferentiableWithinAt
    (hγ.mdifferentiableOn one_ne_zero t ht) (subset_univ _)
    (uniqueDiffOn_Icc_zero_one t ht).uniqueMDiffWithinAt
  have hcomp : mfderiv[Icc 0 1] (Prod.fst ∘ γ) t 1 =
      (Manifold.tangentSpaceProdEquiv (I := I) (J := J) (γ t) (mfderiv[Icc 0 1] γ t 1)).1 := by
    rw [show (Prod.fst : M × N → M) ∘ γ = fun s ↦ (γ s).1 from rfl] at h1 ⊢
    rw [h1, ContinuousLinearMap.comp_apply, mfderivWithin_univ]; simp [mfderiv_fst]; rfl
  rw [← ofReal_norm, ← ofReal_norm, hcomp, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  linarith [Manifold.inner_tangentSpace_prod (I := I) (J := J) (γ t)
    (mfderiv[Icc 0 1] γ t 1) (mfderiv[Icc 0 1] γ t 1),
    real_inner_self_nonneg (x := (Manifold.tangentSpaceProdEquiv (I := I) (J := J)
      (γ t) (mfderiv[Icc 0 1] γ t 1)).2)]

/-- In a Riemannian product `M × N`, the Riemannian distance dominates the second factor's
Riemannian distance. -/
theorem riemannianEDist_prod_ge_snd (p q : M × N) :
    Manifold.riemannianEDist J p.2 q.2 ≤ Manifold.riemannianEDist (I.prod J) p q := by
  refine Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦
    (Manifold.riemannianEDist_le_pathELength (contMDiff_snd.comp_contMDiffOn hγ)
      (by simp [h0]) (by simp [h1]) zero_le_one).trans ?_
  simp only [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
  refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
  have h1 := mfderivWithin_comp (I := 𝓘(ℝ)) (I' := I.prod J) (I'' := J)
    (g := Prod.snd) (f := γ) (s := Icc 0 1) (u := univ) t
    (mdifferentiableAt_snd (I := I) (I' := J) (x := γ t)).mdifferentiableWithinAt
    (hγ.mdifferentiableOn one_ne_zero t ht) (subset_univ _)
    (uniqueDiffOn_Icc_zero_one t ht).uniqueMDiffWithinAt
  have hcomp : mfderiv[Icc 0 1] (Prod.snd ∘ γ) t 1 =
      (Manifold.tangentSpaceProdEquiv (I := I) (J := J) (γ t) (mfderiv[Icc 0 1] γ t 1)).2 := by
    rw [show (Prod.snd : M × N → N) ∘ γ = fun s ↦ (γ s).2 from rfl] at h1 ⊢
    rw [h1, ContinuousLinearMap.comp_apply, mfderivWithin_univ]; simp [mfderiv_snd]; rfl
  rw [← ofReal_norm, ← ofReal_norm, hcomp, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  linarith [Manifold.inner_tangentSpace_prod (I := I) (J := J) (γ t)
    (mfderiv[Icc 0 1] γ t 1) (mfderiv[Icc 0 1] γ t 1),
    real_inner_self_nonneg (x := (Manifold.tangentSpaceProdEquiv (I := I) (J := J)
      (γ t) (mfderiv[Icc 0 1] γ t 1)).1)]

private theorem riemannianEDist_prod_mk_left_le (x₁ x₂ : M) (y : N) :
    Manifold.riemannianEDist (I.prod J) (x₁, y) (x₂, y) ≤ Manifold.riemannianEDist I x₁ x₂ := by
  by_contra hlt; rw [not_le] at hlt
  obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hr1
  have hpath : Manifold.pathELength (I.prod J) (fun t ↦ (γ t, y)) 0 1 =
      Manifold.pathELength I γ 0 1 := by
    simp only [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
    refine setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    have hvel : mfderiv[Icc 0 1] (fun s ↦ (γ s, y)) t 1 = (Manifold.tangentSpaceProdEquiv
        (I := I) (J := J) (γ t, y)).symm (mfderiv[Icc 0 1] γ t 1, 0) := by
      rw [mfderivWithin_prodMk (I := 𝓘(ℝ)) (I' := I) (I'' := J)
        (hγ.mdifferentiableOn one_ne_zero t ht) mdifferentiableWithinAt_const
        (uniqueDiffOn_Icc_zero_one t ht).uniqueMDiffWithinAt,
        mfderivWithin_const (I := 𝓘(ℝ)) (I' := J), Manifold.tangentSpaceProdEquiv_symm_apply]; rfl
    rw [← ofReal_norm, ← ofReal_norm, hvel, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
      Manifold.inner_tangentSpace_prod]
    simp
  exact absurd ((Manifold.riemannianEDist_le_pathELength (x := (x₁, y)) (y := (x₂, y))
    (hγ.prodMk contMDiffOn_const) (by simp [h0]) (by simp [h1]) zero_le_one).trans_eq
    hpath |>.trans_lt hlen) (not_lt.2 hr2.le)

private theorem riemannianEDist_prod_mk_right_le (x : M) (y₁ y₂ : N) :
    Manifold.riemannianEDist (I.prod J) (x, y₁) (x, y₂) ≤ Manifold.riemannianEDist J y₁ y₂ := by
  by_contra hlt; rw [not_le] at hlt
  obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hr1
  have hpath : Manifold.pathELength (I.prod J) (fun t ↦ (x, γ t)) 0 1 =
      Manifold.pathELength J γ 0 1 := by
    simp only [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
    refine setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    have hvel : mfderiv[Icc 0 1] (fun s ↦ (x, γ s)) t 1 = (Manifold.tangentSpaceProdEquiv
        (I := I) (J := J) (x, γ t)).symm (0, mfderiv[Icc 0 1] γ t 1) := by
      rw [mfderivWithin_prodMk (I := 𝓘(ℝ)) (I' := I) (I'' := J)
        mdifferentiableWithinAt_const (hγ.mdifferentiableOn one_ne_zero t ht)
        (uniqueDiffOn_Icc_zero_one t ht).uniqueMDiffWithinAt,
        mfderivWithin_const (I := 𝓘(ℝ)) (I' := I), Manifold.tangentSpaceProdEquiv_symm_apply]; rfl
    rw [← ofReal_norm, ← ofReal_norm, hvel, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
      Manifold.inner_tangentSpace_prod]
    simp
  exact absurd ((Manifold.riemannianEDist_le_pathELength (x := (x, y₁)) (y := (x, y₂))
    (contMDiffOn_const.prodMk hγ) (by simp [h0]) (by simp [h1]) zero_le_one).trans_eq
    hpath |>.trans_lt hlen) (not_lt.2 hr2.le)

/-- In a Riemannian product `M × N`, the Riemannian extended distance is at most the sum of the
factor Riemannian extended distances. -/
theorem riemannianEDist_prod_le_add (p q : M × N) :
    Manifold.riemannianEDist (I.prod J) p q ≤
      Manifold.riemannianEDist I p.1 q.1 + Manifold.riemannianEDist J p.2 q.2 :=
  (Manifold.riemannianEDist_triangle (I := I.prod J) (x := p) (y := (q.1, p.2))
    (z := q)).trans (add_le_add (riemannianEDist_prod_mk_left_le p.1 q.1 p.2)
      (riemannianEDist_prod_mk_right_le q.1 p.2 q.2))

/-- The product Riemannian metric induces the Riemannian distance on `M × N`. -/
theorem isRiemannianManifold_prod_ofRiemannianMetric
    [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [T3Space M] [PreconnectedSpace M]
    [IsManifold J 1 N] [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
    [T3Space N] [PreconnectedSpace N] :
    let _ : MetricSpace (M × N) := MetricSpace.ofRiemannianMetric (I.prod J) (M × N)
    IsRiemannianManifold (I.prod J) (M × N) := by
  let _ : MetricSpace (M × N) := MetricSpace.ofRiemannianMetric (I.prod J) (M × N)
  exact inferInstance

end ProductDistance

/-- A Riemannian product of two complete preconnected Riemannian manifolds is complete with
respect to `MetricSpace.ofRiemannianMetric`. -/
theorem completeSpace_prod_ofRiemannianMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [PreconnectedSpace M] [CompleteSpace M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [MetricSpace N] [ChartedSpace G N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsManifold J 1 N] [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
    [IsRiemannianManifold J N] [PreconnectedSpace N] [CompleteSpace N] :
    @CompleteSpace (M × N)
      (MetricSpace.ofRiemannianMetric (I.prod J) (M × N)).toPseudoMetricSpace.toUniformSpace := by
  let mProd : MetricSpace (M × N) := MetricSpace.ofRiemannianMetric (I.prod J) (M × N)
  have hmProd := isRiemannianManifold_prod_ofRiemannianMetric (I := I) (J := J) (M := M) (N := N)
  have hdist : ∀ p q : M × N, @dist (M × N) mProd.toDist p q =
      (Manifold.riemannianEDist (I.prod J) p q).toReal := fun p q ↦
    (@dist_edist (M × N) mProd.toPseudoMetricSpace p q).trans
      (congrArg ENNReal.toReal (hmProd.out p q))
  have hge1 : ∀ p q : M × N, dist p.1 q.1 ≤ @dist (M × N) mProd.toDist p q := fun p q ↦ by
    rw [IsRiemannianManifold.dist_eq_toReal_riemannianEDist (I := I), hdist]
    exact ENNReal.toReal_mono (Manifold.riemannianEDist_ne_top _ p q)
      (riemannianEDist_prod_ge_fst p q)
  have hge2 : ∀ p q : M × N, dist p.2 q.2 ≤ @dist (M × N) mProd.toDist p q := fun p q ↦ by
    rw [IsRiemannianManifold.dist_eq_toReal_riemannianEDist (I := J), hdist]
    exact ENNReal.toReal_mono (Manifold.riemannianEDist_ne_top _ p q)
      (riemannianEDist_prod_ge_snd p q)
  have hle : ∀ p q : M × N, @dist (M × N) mProd.toDist p q ≤ dist p.1 q.1 + dist p.2 q.2 :=
    fun p q ↦ by
      rw [hdist, IsRiemannianManifold.dist_eq_toReal_riemannianEDist (I := I),
        IsRiemannianManifold.dist_eq_toReal_riemannianEDist (I := J), ← ENNReal.toReal_add
          (Manifold.riemannianEDist_ne_top I p.1 q.1) (Manifold.riemannianEDist_ne_top J p.2 q.2)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
        ⟨Manifold.riemannianEDist_ne_top I p.1 q.1, Manifold.riemannianEDist_ne_top J p.2 q.2⟩)
        (riemannianEDist_prod_le_add p q)
  refine @Metric.complete_of_cauchySeq_tendsto (M × N) mProd.toPseudoMetricSpace fun f hf ↦ ?_
  have hf' := (@Metric.cauchySeq_iff (M × N) ℕ mProd.toPseudoMetricSpace _ _ f).1 hf
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦
    let ⟨N₀, hN₀⟩ := hf' ε hε; ⟨N₀, fun m hm n hn ↦ (hge1 _ _).trans_lt (hN₀ m hm n hn)⟩)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦
    let ⟨N₀, hN₀⟩ := hf' ε hε; ⟨N₀, fun m hm n hn ↦ (hge2 _ _).trans_lt (hN₀ m hm n hn)⟩)
  refine ⟨(x, y), (@Metric.tendsto_atTop (M × N) ℕ mProd.toPseudoMetricSpace _ _ f (x, y)).2
    fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hx (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hy (ε / 2) (half_pos hε)
  exact ⟨max N₁ N₂, fun n hn ↦ (hle _ _).trans_lt
    (by linarith [hN₁ n (le_of_max_le_left hn), hN₂ n (le_of_max_le_right hn)])⟩

end VolumeGrowth

end PaperLib.Riemannian
