/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.QuantitativeRectifiability.SawtoothGeometry
import PaperLib.Analysis.QuantitativeRectifiability.PullbackSawtooth
import PaperLib.Analysis.QuantitativeRectifiability.RieszHarmonic

/-!
# Sawtooth $L^2$ Stopping-Time Estimate for Flat Trees

This module connects the Dahlberg–Kenig–Stein (DKS) harmonic pullback inequality, the harmonicity
and orthogonal covariance of the off-set vector Riesz difference field, and the sawtooth geometry
in `SawtoothGeometry` to prove one-sided and two-sided stopping-cube Hausdorff measure estimates
for flat stopping-time trees on general closed subsets `K ⊆ E` of an Ahlfors–David regular set
`E ⊆ ℝ^{n+1}`.

## Main Results

- `PaperLib.MeasureTheory.SawtoothThresholds`: admissible flatness, angular, constancy, oscillation,
  and shell-depth thresholds for the DKS sawtooth argument.
- `PaperLib.MeasureTheory.FlatTreeOneSideSlab`, `PaperLib.MeasureTheory.FlatTreeOneSideStop`,
  `PaperLib.MeasureTheory.FlatTreeTwoSideSlab`, `PaperLib.MeasureTheory.FlatTreeTwoSideStop`:
  slab constancy and stopping-cube oscillation hypotheses on flat trees.
- `PaperLib.MeasureTheory.flatTree_oneSide_stop_measure_le`: one-sided sawtooth measure bound
  controlling stopping cubes where `rieszDiff` at the upper reference point deviates by more than
  `δV` from the root reference value.
- `PaperLib.MeasureTheory.flatTree_stop2_measure_le`: two-sided stopping-cube measure bound
  obtained by applying the one-sided estimate to `T` and `T.flip`.
-/

open scoped BigOperators NNReal ENNReal RealInnerProductSpace
open _root_.MeasureTheory Set Filter Topology

namespace PaperLib.MeasureTheory

public section

/-! ## 1. Admissible Thresholds and Slab/Stopping Predicates -/

/-- Admissible geometric, constancy, oscillation, and Carleson shell-depth thresholds for the
Dahlberg–Kenig–Stein sawtooth stopping-time estimate in ambient dimension `n + 1`. -/
@[ext] structure SawtoothThresholds (n : ℕ) where
  /-- Bilateral flatness tolerance of the flat tree. -/
  ε₂ : ℝ
  /-- Angular oscillation tolerance of the flat tree. -/
  α : ℝ
  /-- Local slab-thickness parameter on tree nodes. -/
  εSlab : ℝ
  /-- Local constancy tolerance for the Riesz difference field on each slab half-space. -/
  δErr : ℝ
  /-- Root-to-node oscillation stopping threshold for the Riesz difference field. -/
  δV : ℝ
  /-- Carleson shell depth parameter. -/
  MShell : ℕ
  /-- Nonnegativity of the tree bilateral flatness threshold. -/
  hε₂_nn : 0 ≤ ε₂
  /-- Tree bilateral flatness is dominated by the angular tolerance. -/
  hεα : 2000 * ε₂ ≤ α
  /-- Strict positivity of the angular tolerance. -/
  hα_pos : 0 < α
  /-- Dimensional smallness ensuring the lifted sawtooth graph satisfies the DKS Lipschitz bound. -/
  hα_dim : 1004 * α * Real.sqrt (2 * (n : ℝ)) ≤ 1 / 4
  /-- Absolute smallness of the angular tolerance. -/
  hα_small : 31100 * α ≤ 1
  /-- Nonnegativity of the local slab-thickness parameter. -/
  hεSlab_nn : 0 ≤ εSlab
  /-- Local slab thickness is dominated by the angular tolerance. -/
  hεSlab_α : 2000 * εSlab ≤ α
  /-- Nonnegativity of the local constancy error tolerance. -/
  hδErr_nn : 0 ≤ δErr
  /-- Strict positivity of the oscillation stopping threshold. -/
  hδV_pos : 0 < δV
  /-- Local constancy error is small compared to the oscillation stopping threshold. -/
  hδ_ratio : 2 * δErr ≤ δV / 2
  /-- Carleson shell scale is bounded by the angular tolerance. -/
  hMShell : tenScale MShell ≤ α

/-- One-sided slab flatness, upper half-ball constancy, and root-to-node reference oscillation
bounds on every node of a flat tree `T`. -/
@[expose] def FlatTreeOneSideSlab {n : ℕ} {E K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} {k₀ : ℕ} {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (θ : SawtoothThresholds n) (T : FlatTree (E := E) H k₀ x₀ ν₀ θ.ε₂ θ.α) : Prop :=
  ∀ k q, T.mem k q →
    ∃ ν_q : EuclideanSpace ℝ (Fin (n + 1)), ‖ν_q‖ = 1 ∧ ‖ν_q - ν₀‖ ≤ θ.α ∧
      (∀ y ∈ E ∩ Metric.closedBall q (81 * tenScale k),
        |⟪y - q, ν_q⟫| ≤ 10 * θ.εSlab * tenScale k) ∧
      (∀ w ∈ Metric.closedBall q (79 * tenScale k),
        (10 * θ.εSlab + θ.α) * tenScale k ≤ ⟪w - q, ν_q⟫ →
        ‖rieszDiff n (μH[n].restrict E) w (q + (50 * tenScale k) • ν_q)‖ ≤ θ.δErr) ∧
      ‖rieszDiff n (μH[n].restrict E) (q + (50 * tenScale k) • ν₀)
        (x₀ + (50 * tenScale k₀) • ν₀)‖ ≤ θ.δV

/-- One-sided stopping-cube condition: every cube in `S_bad` is a stopping cube of `T` with upper
half-ball constancy and strict upper-side deviation `> θ.δV` from the root reference value. -/
@[expose] def FlatTreeOneSideStop {n : ℕ} {E K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} {k₀ : ℕ} {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (θ : SawtoothThresholds n) (T : FlatTree (E := E) H k₀ x₀ ν₀ θ.ε₂ θ.α)
    (S_bad : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → Prop) : Prop :=
  (∀ k q, S_bad k q → T.IsStop k q) ∧
  (∀ k q, S_bad k q →
    ∃ ν_q : EuclideanSpace ℝ (Fin (n + 1)), ‖ν_q‖ = 1 ∧ ‖ν_q - ν₀‖ ≤ θ.α ∧
      (∀ w ∈ Metric.closedBall q (79 * tenScale k),
        (10 * θ.εSlab + θ.α) * tenScale k ≤ ⟪w - q, ν_q⟫ →
        ‖rieszDiff n (μH[n].restrict E) w (q + (50 * tenScale k) • ν_q)‖ ≤ θ.δErr) ∧
      θ.δV < ‖rieszDiff n (μH[n].restrict E) (q + (50 * tenScale k) • ν₀)
        (x₀ + (50 * tenScale k₀) • ν₀)‖)

/-- Two-sided slab flatness, upper/lower half-ball constancy, and two-sided root-to-node reference
oscillation bounds on every node of a flat tree `T`. -/
@[expose] def FlatTreeTwoSideSlab {n : ℕ} {E K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} {k₀ : ℕ} {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (θ : SawtoothThresholds n) (T : FlatTree (E := E) H k₀ x₀ ν₀ θ.ε₂ θ.α) : Prop :=
  ∀ k q, T.mem k q →
    ∃ ν_q : EuclideanSpace ℝ (Fin (n + 1)), ‖ν_q‖ = 1 ∧ ‖ν_q - ν₀‖ ≤ θ.α ∧
      (∀ y ∈ E ∩ Metric.closedBall q (81 * tenScale k),
        |⟪y - q, ν_q⟫| ≤ 10 * θ.εSlab * tenScale k) ∧
      (∀ w ∈ Metric.closedBall q (79 * tenScale k),
        (10 * θ.εSlab + θ.α) * tenScale k ≤ ⟪w - q, ν_q⟫ →
        ‖rieszDiff n (μH[n].restrict E) w (q + (50 * tenScale k) • ν_q)‖ ≤ θ.δErr) ∧
      (∀ w ∈ Metric.closedBall q (79 * tenScale k),
        ⟪w - q, ν_q⟫ ≤ -((10 * θ.εSlab + θ.α) * tenScale k) →
        ‖rieszDiff n (μH[n].restrict E) w (q + (-(50 * tenScale k)) • ν_q)‖ ≤ θ.δErr) ∧
      ‖rieszDiff n (μH[n].restrict E) (q + (50 * tenScale k) • ν₀)
        (x₀ + (50 * tenScale k₀) • ν₀)‖ ≤ θ.δV ∧
      ‖rieszDiff n (μH[n].restrict E) (q + (-(50 * tenScale k)) • ν₀)
        (x₀ + (-(50 * tenScale k₀)) • ν₀)‖ ≤ θ.δV

/-- Two-sided stopping-cube condition: every cube in `S_bad` is a stopping cube of `T` with
two-sided half-ball constancy and strict deviation `> θ.δV` on at least one side. -/
@[expose] def FlatTreeTwoSideStop {n : ℕ} {E K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} {k₀ : ℕ} {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (θ : SawtoothThresholds n) (T : FlatTree (E := E) H k₀ x₀ ν₀ θ.ε₂ θ.α)
    (S_bad : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → Prop) : Prop :=
  (∀ k q, S_bad k q → T.IsStop k q) ∧
  (∀ k q, S_bad k q →
    ∃ ν_q : EuclideanSpace ℝ (Fin (n + 1)), ‖ν_q‖ = 1 ∧ ‖ν_q - ν₀‖ ≤ θ.α ∧
      (∀ w ∈ Metric.closedBall q (79 * tenScale k),
        (10 * θ.εSlab + θ.α) * tenScale k ≤ ⟪w - q, ν_q⟫ →
        ‖rieszDiff n (μH[n].restrict E) w (q + (50 * tenScale k) • ν_q)‖ ≤ θ.δErr) ∧
      (∀ w ∈ Metric.closedBall q (79 * tenScale k),
        ⟪w - q, ν_q⟫ ≤ -((10 * θ.εSlab + θ.α) * tenScale k) →
        ‖rieszDiff n (μH[n].restrict E) w (q + (-(50 * tenScale k)) • ν_q)‖ ≤ θ.δErr) ∧
      (θ.δV < ‖rieszDiff n (μH[n].restrict E) (q + (50 * tenScale k) • ν₀)
          (x₀ + (50 * tenScale k₀) • ν₀)‖ ∨
        θ.δV < ‖rieszDiff n (μH[n].restrict E) (q + (-(50 * tenScale k)) • ν₀)
          (x₀ + (-(50 * tenScale k₀)) • ν₀)‖))

/-- Restricting a two-sided slab constancy hypothesis to the positive side `+ν₀`. -/
lemma FlatTreeTwoSideSlab.toOneSide {n : ℕ} {E K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} {k₀ : ℕ} {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))}
    {θ : SawtoothThresholds n} {T : FlatTree (E := E) H k₀ x₀ ν₀ θ.ε₂ θ.α}
    (h : FlatTreeTwoSideSlab θ T) : FlatTreeOneSideSlab θ T := fun k q hq ↦ by
  obtain ⟨ν_q, h1, h2, h3, h4, _, h6, _⟩ := h k q hq
  exact ⟨ν_q, h1, h2, h3, h4, h6⟩

/-- Restricting a two-sided slab constancy hypothesis to the flipped tree `T.flip` (`-ν₀`). -/
lemma FlatTreeTwoSideSlab.toFlippedOneSide {n : ℕ} {E K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} {k₀ : ℕ} {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))}
    {θ : SawtoothThresholds n} {T : FlatTree (E := E) H k₀ x₀ ν₀ θ.ε₂ θ.α}
    (h : FlatTreeTwoSideSlab θ T) : FlatTreeOneSideSlab θ T.flip := fun k q hq ↦ by
  obtain ⟨ν_q, h1, h2, h3, _, h5, _, h7⟩ := h k q hq
  refine ⟨-ν_q, by rw [norm_neg]; exact h1, by
    simpa [sub_neg_eq_add, neg_add_eq_sub, norm_sub_rev] using h2,
    fun y hy ↦ by simpa [inner_neg_right, abs_neg] using h3 y hy,
    fun w hw hwin ↦ ?_, by simpa [smul_neg, neg_smul] using h7⟩
  have hwin' : ⟪w - q, ν_q⟫ ≤ -((10 * θ.εSlab + θ.α) * tenScale k) := by
    rw [inner_neg_right] at hwin; linarith
  simpa [smul_neg, neg_smul] using h5 w hw hwin'

/-! ## 2. Private Geometric and Pointwise Sawtooth Helpers -/

section SawtoothHelpers

variable {n : ℕ}

private lemma rieszDiff_symm (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (z₁ z₂ : EuclideanSpace ℝ (Fin (n + 1))) :
    rieszDiff n μ z₂ z₁ = -rieszDiff n μ z₁ z₂ := by
  rw [rieszDiff_def, rieszDiff_def, ← integral_neg]
  congr 1; ext y; abel_nf

private lemma restrict_ball_infDist_eq_zero {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {z : EuclideanSpace ℝ (Fin (n + 1))} :
    (μH[n].restrict E) (Metric.ball z (Metric.infDist z E)) = 0 := by
  rw [Measure.restrict_apply measurableSet_ball]
  have hemp : Metric.ball z (Metric.infDist z E) ∩ E = ∅ := by
    ext y; simp only [mem_inter_iff, Metric.mem_ball, mem_empty_iff_false, iff_false, not_and]
    intro hlt hyE
    have hle : Metric.infDist z E ≤ dist z y := Metric.infDist_le_dist_of_mem hyE
    rw [dist_comm] at hlt; linarith
  rw [hemp, measure_empty]

private lemma norm_rieszDiff_triangle_of_infDist {C : ℝ} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : HasUpperGrowth n C (μH[n].restrict E))
    {z₁ z₂ z₃ : EuclideanSpace ℝ (Fin (n + 1))}
    (h1 : 0 < Metric.infDist z₁ E) (h2 : 0 < Metric.infDist z₂ E) (h3 : 0 < Metric.infDist z₃ E) :
    ‖rieszDiff n (μH[n].restrict E) z₁ z₃‖ ≤
      ‖rieszDiff n (μH[n].restrict E) z₁ z₂‖ + ‖rieszDiff n (μH[n].restrict E) z₂ z₃‖ := by
  let δ := min (Metric.infDist z₁ E) (min (Metric.infDist z₂ E) (Metric.infDist z₃ E))
  have hδ : 0 < δ := lt_min h1 (lt_min h2 h3)
  have hb1 : (μH[n].restrict E) (Metric.ball z₁ δ) = 0 :=
    measure_mono_null (Metric.ball_subset_ball (min_le_left _ _)) restrict_ball_infDist_eq_zero
  have hb2 : (μH[n].restrict E) (Metric.ball z₂ δ) = 0 :=
    measure_mono_null (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)))
      restrict_ball_infDist_eq_zero
  have hb3 : (μH[n].restrict E) (Metric.ball z₃ δ) = 0 :=
    measure_mono_null (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)))
      restrict_ball_infDist_eq_zero
  rw [← rieszDiff_add_rieszDiff hμ hδ hb1 hb2 hb3]
  exact norm_add_le _ _

private lemma infDist_pos_of_slab_ref {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hE_ne : E.Nonempty) {q ν ν₀ : EuclideanSpace ℝ (Fin (n + 1))} {r ε_slab α : ℝ}
    (hr : 0 < r) (hν : ‖ν‖ = 1) (_hν₀ : ‖ν₀‖ = 1) (hα : α ≤ 1 / 8) (hε : 10 * ε_slab ≤ 1)
    (hflat : ∀ y ∈ E ∩ Metric.closedBall q (81 * r), |⟪y - q, ν⟫| ≤ 10 * ε_slab * r)
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : ‖u‖ = 1) (hu_ang : ‖u - ν‖ ≤ 2 * α) :
    0 < Metric.infDist (q + (50 * r) • u) E := by
  have hinner_u : (1 / 2 : ℝ) ≤ ⟪u, ν⟫ := by
    have hsq : ‖u - ν‖ ^ 2 = 2 - 2 * ⟪u, ν⟫ := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hν, real_inner_comm ν u]
      ring
    nlinarith [norm_nonneg (u - ν)]
  have hge : ∀ y ∈ E, r ≤ dist (q + (50 * r) • u) y := fun y hyE ↦ by
    rw [dist_eq_norm]
    by_cases hyB : y ∈ Metric.closedBall q (81 * r)
    · have h1 := hflat y ⟨hyE, hyB⟩
      have h2 : ⟪(q + (50 * r) • u) - y, ν⟫ = 50 * r * ⟪u, ν⟫ - ⟪y - q, ν⟫ := by
        have heq : (q + (50 * r) • u) - y = (50 * r) • u - (y - q) := by abel
        rw [heq, inner_sub_left, inner_smul_left]; simp
      have hcs : ⟪(q + (50 * r) • u) - y, ν⟫ ≤ ‖(q + (50 * r) • u) - y‖ := by
        have := (le_abs_self _).trans (abs_real_inner_le_norm ((q + (50 * r) • u) - y) ν)
        rwa [hν, mul_one] at this
      have hlow : 25 * r ≤ 50 * r * ⟪u, ν⟫ := by nlinarith
      have hhi : ⟪y - q, ν⟫ ≤ r := (le_abs_self _).trans (h1.trans (by nlinarith))
      linarith
    · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hyB
      have htri : ‖y - q‖ ≤ ‖y - (q + (50 * r) • u)‖ + ‖(50 * r) • u‖ := by
        have h : y - q = (y - (q + (50 * r) • u)) + (50 * r) • u := by abel
        rw [h]; exact norm_add_le _ _
      rw [norm_sub_rev y (q + (50 * r) • u), norm_smul, Real.norm_of_nonneg (by positivity),
        hu, mul_one] at htri
      linarith
  have hinf := (Metric.le_infDist hE_ne).mpr hge
  linarith

private lemma hausdorffMeasure_cube_upper {C : ℝ} {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} (hE : IsADRegularSetWith n C E)
    (hK_cl : IsClosed K) (hKE : K ⊆ E) {k₀ k : ℕ} (hk₀ : k₀ ≤ k)
    (hdiam : ENNReal.ofReal (2 * tenScale k₀) ≤ Metric.ediam E)
    {q : EuclideanSpace ℝ (Fin (n + 1))} (hq : q ∈ H.net k) :
    μH[n] (H.cube k q) ≤ ENNReal.ofReal (C * (2 * tenScale k) ^ n) := by
  have hqE : q ∈ E := hKE (H.subset k hq)
  have hsc : tenScale k ≤ tenScale k₀ := dyadicScale_antitone hk₀
  have hsub : H.cube k q ⊆ E ∩ Metric.ball q (2 * tenScale k) := fun z hz ↦
    ⟨hKE (H.cube_subset_K hK_cl k q hz),
      Metric.mem_ball.mpr (by
        have hcb : dist z q ≤ (10 / 9 : ℝ) * tenScale k :=
          Metric.mem_closedBall.mp (H.cube_subset_closedBall k q hz)
        linarith [tenScale_pos k])⟩
  have hr_diam : ENNReal.ofReal (2 * tenScale k) ≤ Metric.ediam E :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans hdiam
  exact (measure_mono hsub).trans (hE.upper_bound hqE (by positivity [tenScale_pos k]) hr_diam)

private lemma sawtooth_pointwise_geom {C : ℝ} {E K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} {k₀ N : ℕ} {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))}
    {θ : SawtoothThresholds n}
    (hK_cl : IsClosed K) (hKE : K ⊆ E) (hE_ne : E.Nonempty)
    (hμ_ug : HasUpperGrowth n ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C) (μH[n].restrict E))
    (T : FlatTree (E := E) H k₀ x₀ ν₀ θ.ε₂ θ.α)
    (hN : k₀ ≤ N)
    (hmem_slab : FlatTreeOneSideSlab θ T)
    (hz₀_inf : 0 < Metric.infDist (x₀ + (50 * tenScale k₀) • ν₀) E)
    {A : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA_lip : ∀ u v, |A u - A v| ≤ 4 * θ.α * ‖u - v‖)
    (hA_eq : ∀ q, q ∈ T.goodSet ∨ (∃ k, T.IsStop k q) →
      A (horizProj T.hν₀ q) = vertCoord T.hν₀ q)
    {x' : EuclideanSpace ℝ (Fin n)} (hx' : x' ∈ Metric.closedBall (horizProj T.hν₀ x₀)
      (2 * ((5 / 2 : ℝ) * tenScale k₀)))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (2 * ((5 / 2 : ℝ) * tenScale k₀))) :
    let A_lift : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ A u + 1000 * θ.α * stopDist T N hN u
    let ε₀ : ℝ := θ.α * tenScale N
    let w := (coordIsoOfUnitVec T.hν₀).symm (heatGraphMap n A_lift ε₀ x' s)
    (1 / 3 : ℝ) * (s + ε₀) ≤ Metric.infDist w E ∧
    100 * θ.α * stopDist T N hN x' ≤ Metric.infDist w E ∧
    w ∈ treeCarlesonSet H E T.mem θ.MShell ∧
    ‖rieszDiff n (μH[n].restrict E) w (x₀ + (50 * tenScale k₀) • ν₀)‖ ≤ 2 * θ.δV ∧
    ((5 / 2 : ℝ) * tenScale k₀ ≤ s →
      ‖rieszDiff n (μH[n].restrict E) w (x₀ + (50 * tenScale k₀) • ν₀)‖ ≤ 2 * θ.δErr) := by
  intro A_lift ε₀ w
  have hε₂ := θ.hε₂_nn
  have hεα := θ.hεα
  have hα_pos := θ.hα_pos
  have hα_dim := θ.hα_dim
  have hα_small := θ.hα_small
  have hα_18 : θ.α ≤ 1 / 8 := by linarith only [hα_small]
  have hε_slab_10 : 10 * θ.εSlab ≤ θ.α := by linarith only [θ.hεSlab_nn, θ.hεSlab_α]
  have hδ_V_pos := θ.hδV_pos
  have hδ_ratio := θ.hδ_ratio
  have hM_shell := θ.hMShell
  set μ := μH[n].restrict E
  set r₀ := tenScale k₀
  have hr₀_pos : 0 < r₀ := tenScale_pos k₀
  set R : ℝ := (5 / 2 : ℝ) * r₀
  set Q := coordIsoOfUnitVec T.hν₀
  set x₀' := horizProj T.hν₀ x₀
  set z₀ := x₀ + (50 * r₀) • ν₀
  set S_car := treeCarlesonSet H E T.mem θ.MShell
  have hε₀_pos : 0 < ε₀ := mul_pos hα_pos (tenScale_pos N)
  have hslab_only : ∀ k q, T.mem k q →
      ∃ ν_q : EuclideanSpace ℝ (Fin (n + 1)), ‖ν_q‖ = 1 ∧ ‖ν_q - ν₀‖ ≤ θ.α ∧
        ∀ y ∈ E ∩ Metric.closedBall q (81 * tenScale k),
          |⟪y - q, ν_q⟫| ≤ 10 * θ.εSlab * tenScale k := fun k q hq ↦ by
    obtain ⟨ν_q, h1, h2, h3, _, _⟩ := hmem_slab k q hq; exact ⟨ν_q, h1, h2, h3⟩
  have hAlift_lip : ∀ u v, |A_lift u - A_lift v| ≤ (1004 * θ.α) * ‖u - v‖ := fun u v ↦ by
    have heq : A_lift u - A_lift v =
        (A u - A v) + 1000 * θ.α * (stopDist T N hN u - stopDist T N hN v) := by
      dsimp only [A_lift]; ring
    rw [heq]
    have h1 := hA_lip u v
    have h2 := abs_stopDist_sub_le T hN u v
    calc |(A u - A v) + 1000 * θ.α * (stopDist T N hN u - stopDist T N hN v)|
        ≤ |A u - A v| + |1000 * θ.α * (stopDist T N hN u - stopDist T N hN v)| := abs_add_le _ _
      _ = |A u - A v| + 1000 * θ.α * |stopDist T N hN u - stopDist T N hN v| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1000 * θ.α by positivity)]
      _ ≤ 4 * θ.α * ‖u - v‖ + 1000 * θ.α * ‖u - v‖ := by gcongr
      _ = 1004 * θ.α * ‖u - v‖ := by ring
  have hx'_bd : ‖x' - x₀'‖ ≤ 5 * r₀ := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx'
    dsimp only [R] at hx'
    linarith only [hx']
  have hs_bd : 0 ≤ s ∧ s ≤ 5 * r₀ := by
    dsimp only [R] at hs
    exact ⟨hs.1, by linarith only [hs.2]⟩
  have hsε_bd : s + ε₀ ≤ 6 * r₀ := by
    have h1 : tenScale N ≤ r₀ := dyadicScale_antitone hN
    dsimp only [ε₀]; nlinarith only [hs_bd.2, h1, hα_18, hα_pos, hr₀_pos]
  have hd_bd : stopDist T N hN x' ≤ 6 * r₀ :=
    (stopDist_le_of_mem T hN hN T.root_mem x').trans (by linarith only [hx'_bd])
  obtain ⟨k, q, hk0, hkN, hTq, hd_eq⟩ := exists_minimizer_stopDist T hN x'
  set t : ℝ := max (s + ε₀) (stopDist T N hN x')
  have ht_lo : tenScale k ≤ t :=
    (by linarith only [hd_eq, norm_nonneg (x' - horizProj T.hν₀ q)] :
      tenScale k ≤ stopDist T N hN x').trans (le_max_right _ _)
  have ht_hi : t ≤ 6 * r₀ := max_le hsε_bd hd_bd
  obtain ⟨j, hj0, hjk, hrj_lo, hrj_hi, hj_top⟩ := exists_matched_ancestor hk0 ht_lo ht_hi
  set a := H.ancUp j k q
  have ha_mem : T.mem j a := T.ancestor_closed k q j hTq hj0 hjk
  have hrj_pos : 0 < tenScale j := tenScale_pos j
  have hw_hor : horizProj T.hν₀ w = x' := by
    simp only [w, heatGraphMap_def, horizProj_coordIso_symm_snocCoords]
  have hw_vert : vertCoord T.hν₀ w = heatGraphHeight n A_lift ε₀ x' s := by
    simp only [w, heatGraphMap_def, vertCoord_coordIso_symm_snocCoords]
  have hsand := heatGraphHeight_sandwich (by positivity) hα_dim hAlift_lip hε₀_pos hs.1 x'
  have hqa : ‖q - a‖ ≤ 2 * tenScale j := by
    have hq_in : q ∈ H.cube j a :=
      H.cube_subset_ancUp hjk (T.net_mem k q hTq) (H.self_mem_cube hK_cl (T.net_mem k q hTq))
    have hcb := H.cube_subset_closedBall j a hq_in
    rw [Metric.mem_closedBall, dist_eq_norm] at hcb; linarith only [hcb, hrj_pos]
  have hhor_wa : ‖horizProj T.hν₀ w - horizProj T.hν₀ a‖ ≤ 8 * tenScale j := by
    rw [hw_hor]
    have htri : ‖x' - horizProj T.hν₀ a‖ ≤
        ‖x' - horizProj T.hν₀ q‖ + ‖horizProj T.hν₀ q - horizProj T.hν₀ a‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (x' - horizProj T.hν₀ q) (horizProj T.hν₀ q - horizProj T.hν₀ a)
    have h1 : ‖x' - horizProj T.hν₀ q‖ ≤ 6 * tenScale j := by
      have : ‖x' - horizProj T.hν₀ q‖ ≤ t :=
        (by linarith only [hd_eq, tenScale_pos k] :
          ‖x' - horizProj T.hν₀ q‖ ≤ stopDist T N hN x').trans (le_max_right _ _)
      linarith only [this, hrj_lo]
    have h2 : ‖horizProj T.hν₀ q - horizProj T.hν₀ a‖ ≤ 2 * tenScale j := by
      rw [← horizProj_sub]; exact (norm_horizProj_le T.hν₀ (q - a)).trans hqa
    linarith only [htri, h1, h2]
  have hA_diff_a : |A x' - vertCoord T.hν₀ a| ≤ 43 * θ.α * tenScale j := by
    have h1 : |A x' - A (horizProj T.hν₀ a)| ≤ 32 * θ.α * tenScale j := by
      calc |A x' - A (horizProj T.hν₀ a)|
          ≤ 4 * θ.α * ‖x' - horizProj T.hν₀ a‖ := hA_lip x' (horizProj T.hν₀ a)
        _ ≤ 4 * θ.α * (8 * tenScale j) := by rw [← hw_hor]; gcongr
        _ = 32 * θ.α * tenScale j := by ring
    have h2 := abs_vertCoord_sub_graph_of_mem hK_cl hKE hε₂ hεα T hA_lip hA_eq ha_mem
    have hsp : A x' - vertCoord T.hν₀ a =
        (A x' - A (horizProj T.hν₀ a)) - (vertCoord T.hν₀ a - A (horizProj T.hν₀ a)) := by ring
    rw [hsp]; exact (abs_sub _ _).trans (by linarith only [h1, h2])
  have hvert_wa_abs : |vertCoord T.hν₀ w - vertCoord T.hν₀ a| ≤ 8 * tenScale j := by
    rw [hw_vert]
    have hlo : -43 * θ.α * tenScale j ≤
        heatGraphHeight n A_lift ε₀ x' s - vertCoord T.hν₀ a := by
      have hd_nn : 0 ≤ stopDist T N hN x' :=
        (tenScale_pos N).le.trans (dyadicScale_le_stopDist T hN x')
      have h1 := (abs_le.mp hA_diff_a).1
      dsimp only [A_lift] at hsand
      nlinarith only [hsand.1, h1, hd_nn, hs.1, hε₀_pos, hα_pos]
    have hhi : heatGraphHeight n A_lift ε₀ x' s - vertCoord T.hν₀ a ≤ 8 * tenScale j := by
      have h1 := (abs_le.mp hA_diff_a).2
      have hd_le_t : stopDist T N hN x' ≤ 6 * tenScale j := by
        linarith only [le_max_right (s + ε₀) (stopDist T N hN x'), hrj_lo]
      have hs_le_t : s + ε₀ ≤ 6 * tenScale j := by
        linarith only [le_max_left (s + ε₀) (stopDist T N hN x'), hrj_lo]
      dsimp only [A_lift] at hsand
      have hαd : 1000 * θ.α * stopDist T N hN x' ≤ 6000 * θ.α * tenScale j := by
        have := mul_le_mul_of_nonneg_left hd_le_t (show (0 : ℝ) ≤ 1000 * θ.α by positivity)
        linarith only [this]
      have hαr : 6043 * θ.α * tenScale j ≤ (1 / 2 : ℝ) * tenScale j :=
        mul_le_mul_of_nonneg_right (by linarith only [hα_small]) hrj_pos.le
      linarith only [hsand.2, h1, hαd, hs_le_t, hαr]
    have hlo2 : -(8 * tenScale j) ≤ -43 * θ.α * tenScale j := by
      have : 43 * θ.α * tenScale j ≤ 8 * tenScale j :=
        mul_le_mul_of_nonneg_right (by linarith only [hα_small]) hrj_pos.le
      linarith only [this]
    exact abs_le.mpr ⟨hlo2.trans hlo, hhi⟩
  have hwa_norm : ‖w - a‖ ≤ 16 * tenScale j := by
    have hsq := norm_sq_eq_horizProj_add_vertCoord T.hν₀ (w - a)
    have hv_eq : vertCoord T.hν₀ (w - a) = vertCoord T.hν₀ w - vertCoord T.hν₀ a := by
      rw [vertCoord_eq_inner, vertCoord_eq_inner, vertCoord_eq_inner, inner_sub_left]
    rw [horizProj_sub, hv_eq] at hsq
    nlinarith only [hsq, hhor_wa, hvert_wa_abs, hrj_pos, norm_nonneg (w - a),
      norm_nonneg (horizProj T.hν₀ w - horizProj T.hν₀ a),
      abs_nonneg (vertCoord T.hν₀ w - vertCoord T.hν₀ a),
      sq_abs (vertCoord T.hν₀ w - vertCoord T.hν₀ a)]
  have hwx₀ : ‖w - x₀‖ ≤ 18 * r₀ := by
    have ha_root : a ∈ H.cube k₀ x₀ := by
      have h1 := H.cube_subset_ancUp hj0 (T.net_mem j a ha_mem)
      rw [T.ancestor_root j a ha_mem] at h1
      exact h1 (H.self_mem_cube hK_cl (T.net_mem j a ha_mem))
    have hax₀ : ‖a - x₀‖ ≤ 2 * r₀ := by
      have hcb := H.cube_subset_closedBall k₀ x₀ ha_root
      rw [Metric.mem_closedBall, dist_eq_norm] at hcb; linarith only [hcb, hr₀_pos]
    have htri : ‖w - x₀‖ ≤ ‖w - a‖ + ‖a - x₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (w - a) (a - x₀)
    have hrj_r0 : tenScale j ≤ r₀ := dyadicScale_antitone hj0
    linarith only [htri, hwa_norm, hax₀, hrj_r0]
  have hdist_y : ∀ y ∈ E,
      max ((1 / 3 : ℝ) * (s + ε₀)) (100 * θ.α * stopDist T N hN x') ≤ dist w y := fun y hyE ↦ by
    rw [dist_eq_norm]
    by_cases hy20 : y ∈ Metric.closedBall x₀ (20 * r₀)
    · have hgr := abs_vertCoord_sub_graph_le hK_cl hKE hε₂ hεα hα_18 hε_slab_10 T
        hslab_only hA_lip hA_eq hN ⟨hyE, hy20⟩
      set h := ‖x' - horizProj T.hν₀ y‖
      have hh_le : h ≤ ‖w - y‖ := by
        have h1 := norm_horizProj_le T.hν₀ (w - y)
        rwa [horizProj_sub, hw_hor] at h1
      have hv_le : vertCoord T.hν₀ w - vertCoord T.hν₀ y ≤ ‖w - y‖ := by
        rw [vertCoord_eq_inner, vertCoord_eq_inner, ← inner_sub_left]
        have := (le_abs_self _).trans (abs_real_inner_le_norm (w - y) ν₀)
        rwa [T.hν₀, mul_one] at this
      have hd_lip : stopDist T N hN (horizProj T.hν₀ y) ≤ stopDist T N hN x' + h := by
        have h1 := (abs_le.mp (abs_stopDist_sub_le T hN (horizProj T.hν₀ y) x')).2
        rw [norm_sub_rev] at h1; linarith only [h1]
      have hA_xy := (abs_le.mp (hA_lip x' (horizProj T.hν₀ y))).1
      have hgr_lo := (abs_le.mp hgr).2
      have hcomb : (3 / 4 : ℝ) * (s + ε₀) + 969 * θ.α * stopDist T N hN x' ≤
          (1 + 35 * θ.α) * ‖w - y‖ := by
        rw [hw_vert] at hv_le; dsimp only [A_lift] at hsand
        nlinarith only [hsand.1, hv_le, hA_xy, hgr_lo, hd_lip, hh_le, hα_pos]
      have h32 : (1 + 35 * θ.α) * ‖w - y‖ ≤ (3 / 2 : ℝ) * ‖w - y‖ :=
        mul_le_mul_of_nonneg_right (by linarith only [hα_small]) (norm_nonneg _)
      have hd_nn : 0 ≤ stopDist T N hN x' :=
        (tenScale_pos N).le.trans (dyadicScale_le_stopDist T hN x')
      exact max_le (by nlinarith only [hcomb, h32, hs.1, hε₀_pos, hα_pos, hd_nn])
        (by nlinarith only [hcomb, h32, hs.1, hε₀_pos, hα_pos, hd_nn])
    · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy20
      have htri : ‖y - x₀‖ ≤ ‖y - w‖ + ‖w - x₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (y - w) (w - x₀)
      rw [norm_sub_rev y w] at htri
      exact max_le (by linarith only [hy20, htri, hwx₀, hsε_bd])
        (by nlinarith only [hy20, htri, hwx₀, hd_bd, hα_small, hα_pos, hr₀_pos])
  have hinf_ge := (Metric.le_infDist hE_ne).mpr hdist_y
  have hinf1 : (1 / 3 : ℝ) * (s + ε₀) ≤ Metric.infDist w E := (le_max_left _ _).trans hinf_ge
  have hinf2 : 100 * θ.α * stopDist T N hN x' ≤ Metric.infDist w E :=
    (le_max_right _ _).trans hinf_ge
  have hw_Scar : w ∈ S_car := by
    refine (mem_treeCarlesonSet_iff H E T.mem θ.MShell).mpr ⟨j, a, T.net_mem j a ha_mem, ha_mem,
      ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]; linarith only [hwa_norm, hrj_pos]
    · have hinf_t : 100 * θ.α * t ≤ Metric.infDist w E := by
        dsimp only [t]
        rcases max_choice (s + ε₀) (stopDist T N hN x') with h | h <;> rw [h]
        · nlinarith only [hinf1, hα_small, hs.1, hε₀_pos]
        · exact hinf2
      have h1 : tenScale θ.MShell * tenScale j ≤ θ.α * tenScale j :=
        mul_le_mul_of_nonneg_right hM_shell hrj_pos.le
      nlinarith only [hinf_t, hrj_hi, h1, hα_pos, hrj_pos]
  obtain ⟨ν_a, hνa, hνa_ang, hνa_flat, hνa_const, hνa_val⟩ := hmem_slab j a ha_mem
  have hinner_wa : (10 * θ.εSlab + θ.α) * tenScale j ≤ ⟪w - a, ν_a⟫ := by
    have hv_lo : (3 / 4 : ℝ) * (s + ε₀) + 1000 * θ.α * stopDist T N hN x' -
        43 * θ.α * tenScale j ≤ vertCoord T.hν₀ w - vertCoord T.hν₀ a := by
      rw [hw_vert]; dsimp only [A_lift] at hsand
      linarith only [hsand.1, (abs_le.mp hA_diff_a).1]
    have hmain : 100 * θ.α * tenScale j ≤
        (3 / 4 : ℝ) * (s + ε₀) + 1000 * θ.α * stopDist T N hN x' := by
      have hd_nn : 0 ≤ stopDist T N hN x' :=
        (tenScale_pos N).le.trans (dyadicScale_le_stopDist T hN x')
      have hrj_hi' : tenScale j ≤ 10 * max (s + ε₀) (stopDist T N hN x') := hrj_hi
      rcases max_choice (s + ε₀) (stopDist T N hN x') with h | h
      · rw [h] at hrj_hi'; nlinarith only [hrj_hi', hα_small, hα_pos, hd_nn, hrj_pos]
      · rw [h] at hrj_hi'; nlinarith only [hrj_hi', hα_pos, hs.1, hε₀_pos, hrj_pos]
    have hcs : |⟪w - a, ν_a - ν₀⟫| ≤ 16 * θ.α * tenScale j :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul hwa_norm hνa_ang (norm_nonneg _) (by positivity)).trans (by ring_nf; rfl))
    have heq : ⟪w - a, ν_a⟫ = (vertCoord T.hν₀ w - vertCoord T.hν₀ a) + ⟪w - a, ν_a - ν₀⟫ := by
      rw [vertCoord_eq_inner, vertCoord_eq_inner, ← inner_sub_left, ← inner_add_right]
      congr 1; abel
    have hα10 : (10 * θ.εSlab + θ.α) * tenScale j ≤ 2 * θ.α * tenScale j :=
      mul_le_mul_of_nonneg_right (by linarith only [hε_slab_10]) hrj_pos.le
    rw [heq]; nlinarith only [hv_lo, hmain, (abs_le.mp hcs).1, hα10, hα_pos, hrj_pos]
  have hz_a_slab : ‖rieszDiff n μ (a + (50 * tenScale j) • ν₀)
      (a + (50 * tenScale j) • ν_a)‖ ≤ θ.δErr := by
    refine hνa_const (a + (50 * tenScale j) • ν₀) ?_ ?_
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), T.hν₀, mul_one]
      linarith only [hrj_pos]
    · rw [add_sub_cancel_left, inner_smul_left]
      have h1 : (1 / 2 : ℝ) ≤ ⟪ν₀, ν_a⟫ := by
        have hsq : ‖ν_a - ν₀‖ ^ 2 = 2 - 2 * ⟪ν₀, ν_a⟫ := by
          rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hνa, T.hν₀,
            real_inner_comm ν_a ν₀]
          ring
        nlinarith only [hsq, hνa_ang, hα_18, norm_nonneg (ν_a - ν₀)]
      simp only [conj_trivial]
      nlinarith only [h1, hrj_pos, hε_slab_10, hα_18]
  have hw_inf : 0 < Metric.infDist w E := by linarith only [hinf1, hs.1, hε₀_pos]
  have hza0_inf : 0 < Metric.infDist (a + (50 * tenScale j) • ν₀) E :=
    infDist_pos_of_slab_ref hE_ne hrj_pos hνa T.hν₀ hα_18 (by linarith only [hε_slab_10, hα_18])
      hνa_flat T.hν₀ (by rw [norm_sub_rev]; linarith only [hνa_ang, hα_pos])
  have hza_inf : 0 < Metric.infDist (a + (50 * tenScale j) • ν_a) E :=
    infDist_pos_of_slab_ref hE_ne hrj_pos hνa T.hν₀ hα_18 (by linarith only [hε_slab_10, hα_18])
      hνa_flat hνa (by rw [sub_self, norm_zero]; positivity)
  have hw_za : ‖rieszDiff n μ w (a + (50 * tenScale j) • ν₀)‖ ≤ 2 * θ.δErr := by
    have h1 := hνa_const w (Metric.mem_closedBall.mpr (by
      rw [dist_eq_norm]; linarith only [hwa_norm, hrj_pos])) hinner_wa
    have h2 := norm_rieszDiff_triangle_of_infDist hμ_ug hw_inf hza_inf hza0_inf
    rw [rieszDiff_symm μ (a + (50 * tenScale j) • ν₀) (a + (50 * tenScale j) • ν_a),
      norm_neg] at h2
    linarith only [h1, h2, hz_a_slab]
  have hw_z0 : ‖rieszDiff n μ w z₀‖ ≤ 2 * θ.δV := by
    have htri := norm_rieszDiff_triangle_of_infDist hμ_ug hw_inf hza0_inf hz₀_inf
    linarith only [htri, hw_za, hνa_val, hδ_ratio, hδ_V_pos]
  refine ⟨hinf1, hinf2, hw_Scar, hw_z0, fun hsR ↦ ?_⟩
  have hj_eq : j = k₀ := hj_top (by
    dsimp only [R] at hsR
    have : r₀ ≤ s + ε₀ := by linarith only [hsR, hε₀_pos, hr₀_pos]
    exact this.trans (le_max_left _ _))
  have ha_eq : a = x₀ := by dsimp only [a]; rw [hj_eq]; exact T.ancestor_root k q hTq
  simpa [hj_eq, ha_eq, z₀, r₀] using hw_za

end SawtoothHelpers

/-! ## 3. One-Sided and Two-Sided Sawtooth Measure Estimates -/

/-- One-sided DKS sawtooth stopping-cube measure estimate for a `FlatTree`: controls the total
`μH[n]` measure of stopping cubes `S_bad` where the upper reference value of `rieszDiff` deviates
by more than `θ.δV` from the root reference value, for any closed subset `K ⊆ E` containing
`E ∩ B(x₀, 10^{-k₀} / 3)` with `2 * 10^{-k₀} ≤ ediam E`. -/
theorem flatTree_oneSide_stop_measure_le (n : ℕ) (hn : 1 ≤ n) {C : ℝ} (hC : 0 < C) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {E K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
        {H : NetHierarchy K} {k₀ : ℕ} {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))}
        {θ : SawtoothThresholds n},
        IsADRegularSetWith n C E → IsClosed K → K ⊆ E →
        E ∩ Metric.ball x₀ ((1 / 3 : ℝ) * tenScale k₀) ⊆ K →
        ENNReal.ofReal (2 * tenScale k₀) ≤ Metric.ediam E →
        ∀ (T : FlatTree (E := E) H k₀ x₀ ν₀ θ.ε₂ θ.α),
        FlatTreeOneSideSlab θ T →
        ∀ (S_bad : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → Prop),
        FlatTreeOneSideStop θ T S_bad →
        (∫⁻ w in treeCarlesonSet H E T.mem θ.MShell,
          ENNReal.ofReal (Metric.infDist w E *
            ‖rieszFieldGrad n (μH[n].restrict E) w‖ ^ 2) ∂volume < ⊤) →
        μH[n] (⋃ (k : ℕ) (q : EuclideanSpace ℝ (Fin (n + 1))) (_ : S_bad k q), H.cube k q) ≤
          ENNReal.ofReal (C₁ * (θ.α ^ 2 + (θ.δErr / θ.δV) ^ 2)) * μH[n] (H.cube k₀ x₀) +
          ENNReal.ofReal (C₂ / θ.δV ^ 2) *
            ∫⁻ w in treeCarlesonSet H E T.mem θ.MShell,
              ENNReal.ofReal (Metric.infDist w E *
                ‖rieszFieldGrad n (μH[n].restrict E) w‖ ^ 2) ∂volume := by
  obtain ⟨C_DKS, hC_DKS, hdks⟩ := dks_sawtooth_l2_bound_pullback n
  let ω_n : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hω_pos : 0 < ω_n :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne'
      (measure_ball_lt_top.ne)
  let ω_cb : ℝ := ω_n
  have hωcb_pos : 0 < ω_cb := hω_pos
  let K_vol : ℝ := C * (80 : ℝ) ^ n / ω_n * 4
  have hKvol_pos : 0 < K_vol := by positivity
  let C₁ : ℝ := K_vol * C_DKS * ((n : ℝ) + 1) * C * (3 : ℝ) ^ n *
    max ((1004 : ℝ) ^ 2 * 4 * (5 / 2 : ℝ) ^ n) (4 * ω_cb * (5 : ℝ) ^ n)
  let C₂ : ℝ := K_vol * C_DKS * (3 * ((n : ℝ) + 1))
  refine ⟨C₁, C₂, by positivity, by positivity, ?_⟩
  intro E K H k₀ x₀ ν₀ θ hE hK_cl hKE hK_ball hdiam T hmem_slab S_bad hS_all hE_fin
  obtain ⟨hS_stop, hS_constancy⟩ := hS_all
  rcases θ with ⟨ε₂, α, ε_slab, δ_err, δ_V, M_shell, hε₂, hεα, hα_pos, hα_dim, hα_small,
    hε_slab_nn, hε_slab_α, hδ_err_nn, hδ_V_pos, hδ_ratio, hM_shell⟩
  have hα_18 : α ≤ 1 / 8 := by linarith only [hα_small]
  have hε_slab_10 : 10 * ε_slab ≤ α := by linarith only [hε_slab_nn, hε_slab_α]
  have hx₀E : x₀ ∈ E := hKE (H.subset k₀ T.root_net)
  have hE_ne : E.Nonempty := ⟨x₀, hx₀E⟩
  have hμ_ug : HasUpperGrowth n ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C) (μH[n].restrict E) :=
    hE.hasUpperGrowth_restrict hn
  set μ := μH[n].restrict E
  set r₀ := tenScale k₀
  have hr₀_pos : 0 < r₀ := tenScale_pos k₀
  set R : ℝ := (5 / 2 : ℝ) * r₀
  have hR_pos : 0 < R := by positivity
  set Q := coordIsoOfUnitVec T.hν₀
  set x₀' := horizProj T.hν₀ x₀
  set z₀ := x₀ + (50 * r₀) • ν₀
  set S_car := treeCarlesonSet H E T.mem M_shell
  have hS_car_meas : MeasurableSet S_car := measurableSet_treeCarlesonSet H E T.mem M_shell
  have hslab_only : ∀ k q, T.mem k q →
      ∃ ν_q : EuclideanSpace ℝ (Fin (n + 1)), ‖ν_q‖ = 1 ∧ ‖ν_q - ν₀‖ ≤ α ∧
        ∀ y ∈ E ∩ Metric.closedBall q (81 * tenScale k),
          |⟪y - q, ν_q⟫| ≤ 10 * ε_slab * tenScale k := fun k q hq ↦ by
    obtain ⟨ν_q, h1, h2, h3, _, _⟩ := hmem_slab k q hq
    exact ⟨ν_q, h1, h2, h3⟩
  have hz₀_inf : 0 < Metric.infDist z₀ E := by
    obtain ⟨ν_r, hνr, hνr_ang, hνr_flat, _, _⟩ := hmem_slab k₀ x₀ T.root_mem
    exact infDist_pos_of_slab_ref hE_ne hr₀_pos hνr T.hν₀ hα_18 (by linarith) hνr_flat T.hν₀
      (by rw [norm_sub_rev]; linarith)
  -- Lipschitz graph A from FlatTree.exists_lipschitz_graph
  obtain ⟨A, hA_lip_w, hA_eq⟩ := T.exists_lipschitz_graph hK_cl hKE hε₂ hεα hα_18
  have hA_lip : ∀ u v, |A u - A v| ≤ 4 * α * ‖u - v‖ := fun u v ↦ by
    have h := hA_lip_w.dist_le_mul u v
    rwa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at h
  -- Rotated measure μ', set E', domain U' = E'ᶜ, Carleson region S' = Q '' S_car
  set μ' := μ.map Q
  set E' := Q '' E
  set S' := Q '' S_car
  set z₀' := Q z₀
  have hμ'_ug : HasUpperGrowth n ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C) μ' :=
    hasUpperGrowth_map_linearIsometryEquiv hμ_ug Q
  have hE'_cl : IsClosed E' := Q.toHomeomorph.isClosed_image.mpr hE.isClosed
  have hU'_open : IsOpen E'ᶜ := hE'_cl.isOpen_compl
  have hS'_meas : MeasurableSet S' := Q.toHomeomorph.measurableEmbedding.measurableSet_image.mpr
    hS_car_meas
  have hinf_eq : ∀ w' : EuclideanSpace ℝ (Fin (n + 1)),
      Metric.infDist w' E' = Metric.infDist (Q.symm w') E := fun w' ↦ by
    refine le_antisymm ?_ ?_
    · refine (Metric.le_infDist hE_ne).mpr fun y hy ↦
        (Metric.infDist_le_dist_of_mem (s := E') ⟨y, hy, rfl⟩).trans_eq
          (by rw [← Q.dist_map (Q.symm w') y, Q.apply_symm_apply])
    · refine (Metric.le_infDist (hE_ne.image Q)).mpr ?_
      rintro _ ⟨y, hy, rfl⟩
      exact (Metric.infDist_le_dist_of_mem hy).trans_eq
        (by rw [← Q.dist_map (Q.symm w') y, Q.apply_symm_apply])
  have hU'_null : ∀ w' ∈ E'ᶜ, ∃ δ > 0, μ' (Metric.ball w' δ) = 0 := fun w' hw' ↦ by
    refine ⟨Metric.infDist w' E', hE'_cl.notMem_iff_infDist_pos (hE_ne.image Q) |>.mp hw', ?_⟩
    rw [Measure.map_apply Q.continuous.measurable measurableSet_ball]
    have hpre : Q ⁻¹' Metric.ball w' (Metric.infDist w' E') =
        Metric.ball (Q.symm w') (Metric.infDist (Q.symm w') E) := by
      ext y; simp only [mem_preimage, Metric.mem_ball, dist_eq_norm, hinf_eq w']
      rw [← Q.norm_map (y - Q.symm w'), map_sub, Q.apply_symm_apply]
    rw [hpre]; exact restrict_ball_infDist_eq_zero
  have hz₀'_inf : 0 < Metric.infDist z₀' E' := by
    rw [hinf_eq, Q.symm_apply_apply]; exact hz₀_inf
  have hz₀'_null : μ' (Metric.ball z₀' (Metric.infDist z₀' E')) = 0 := by
    rw [Measure.map_apply Q.continuous.measurable measurableSet_ball]
    have hpre : Q ⁻¹' Metric.ball z₀' (Metric.infDist z₀' E') =
        Metric.ball z₀ (Metric.infDist z₀ E) := by
      ext y; simp only [mem_preimage, Metric.mem_ball, dist_eq_norm, hinf_eq z₀', z₀']
      rw [Q.symm_apply_apply, ← Q.norm_map (y - z₀), map_sub]
    rw [hpre]; exact restrict_ball_infDist_eq_zero
  -- Integrability of the Carleson energy on S'
  have hcar_int_S : IntegrableOn
      (fun w ↦ Metric.infDist w E * ‖rieszFieldGrad n μ w‖ ^ 2) S_car := by
    have hcont : ContinuousOn (fun w ↦ Metric.infDist w E * ‖rieszFieldGrad n μ w‖ ^ 2) Eᶜ :=
      (Metric.continuous_infDist_pt E).continuousOn.mul ((ContinuousOn.pow (fun w hw ↦
        (continuousAt_rieszFieldGrad hμ_ug (hE.isClosed.notMem_iff_infDist_pos hE_ne |>.mp hw)
          restrict_ball_infDist_eq_zero).norm.continuousWithinAt) 2))
    refine ⟨(hcont.mono (treeCarlesonSet_subset_compl H E T.mem M_shell)).aestronglyMeasurable
        hS_car_meas, ?_⟩
    rw [HasFiniteIntegral]
    have hEq : ∫⁻ w in S_car, ‖Metric.infDist w E * ‖rieszFieldGrad n μ w‖ ^ 2‖ₑ ∂volume =
        ∫⁻ w in S_car,
          ENNReal.ofReal (Metric.infDist w E * ‖rieszFieldGrad n μ w‖ ^ 2) ∂volume :=
      lintegral_congr fun w ↦ Real.eNorm_eq_ofReal (mul_nonneg Metric.infDist_nonneg (sq_nonneg _))
    exact hEq ▸ hE_fin
  have hgrad_norm_eq : ∀ w' ∈ S',
      ‖rieszFieldGrad n μ' w'‖ = ‖rieszFieldGrad n μ (Q.symm w')‖ := fun w' hw' ↦ by
    obtain ⟨w, hwS, rfl⟩ := hw'
    have hpos : 0 < Metric.infDist w E := hE.isClosed.notMem_iff_infDist_pos hE_ne |>.mp
      (treeCarlesonSet_subset_compl H E T.mem M_shell hwS)
    have hint := integrable_rieszKernelDeriv_of_measure_ball_zero hμ_ug hpos
      restrict_ball_infDist_eq_zero
    simpa [Q.symm_apply_apply] using norm_rieszFieldGrad_map_linearIsometryEquiv Q hint
  have hmp_Q : MeasurePreserving Q volume volume := Q.measurePreserving
  have hpre_S' : Q ⁻¹' S' = S_car := Q.injective.preimage_image S_car
  have hcar_int_S' : IntegrableOn
      (fun w' ↦ Metric.infDist w' E' * ‖rieszFieldGrad n μ' w'‖ ^ 2) S' := by
    have h1 : IntegrableOn
        ((fun w' ↦ Metric.infDist w' E' * ‖rieszFieldGrad n μ' w'‖ ^ 2) ∘ Q) S_car :=
      hcar_int_S.congr_fun (fun w hw ↦ by
        simp [hinf_eq (Q w), hgrad_norm_eq (Q w) ⟨w, hw, rfl⟩, Q.symm_apply_apply]) hS_car_meas
    rw [IntegrableOn, ← hpre_S'] at h1
    exact (hmp_Q.integrableOn_comp_preimage Q.toHomeomorph.measurableEmbedding).mp h1
  have hcar_eq_int : ∫ w' in S', Metric.infDist w' E' * ‖rieszFieldGrad n μ' w'‖ ^ 2 =
      (∫⁻ w in S_car, ENNReal.ofReal (Metric.infDist w E * ‖rieszFieldGrad n μ w‖ ^ 2)
        ∂volume).toReal := by
    have h1 : ∫ w' in S', Metric.infDist w' E' * ‖rieszFieldGrad n μ' w'‖ ^ 2 =
        ∫ w in S_car, Metric.infDist w E * ‖rieszFieldGrad n μ w‖ ^ 2 := by
      rw [← hmp_Q.setIntegral_preimage_emb Q.toHomeomorph.measurableEmbedding _ S', hpre_S']
      refine setIntegral_congr_fun hS_car_meas fun w hw ↦ ?_
      rw [hinf_eq (Q w), hgrad_norm_eq (Q w) ⟨w, hw, rfl⟩, Q.symm_apply_apply]
    rw [h1, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun w ↦ mul_nonneg Metric.infDist_nonneg (sq_nonneg _))
      hcar_int_S.aestronglyMeasurable]
  have hS'_sub : S' ⊆ E'ᶜ := fun w' hw' ↦ by
    obtain ⟨w, hwS, rfl⟩ := hw'
    rintro ⟨y, hyE, hyq⟩
    exact treeCarlesonSet_subset_compl H E T.mem M_shell hwS (Q.injective hyq ▸ hyE)
  have hint_coord : ∀ i : Fin (n + 1), IntegrableOn
      (fun w' ↦ Metric.infDist w' E' *
        ∑ m : Fin (n + 1), ((rieszFieldGrad n μ' w' (EuclideanSpace.single m 1)) i) ^ 2) S' := by
    intro i
    have hharm := isHarmonicOn_rieszDiff_coord hμ'_ug hU'_open hU'_null hz₀'_inf hz₀'_null i
    have hcont_c : ContinuousOn (fun w' ↦ Metric.infDist w' E' *
        ∑ m : Fin (n + 1), ((rieszFieldGrad n μ' w' (EuclideanSpace.single m 1)) i) ^ 2) E'ᶜ :=
      (Metric.continuous_infDist_pt E').continuousOn.mul
        (continuousOn_finset_sum' Finset.univ _ _ fun m _ ↦ (hharm.Du_cont m).pow 2)
    refine (hcar_int_S'.const_mul ((n : ℝ) + 1)).mono'
      ((hcont_c.mono hS'_sub).aestronglyMeasurable hS'_meas) (Eventually.of_forall fun w' ↦ ?_)
    have hnn : 0 ≤ Metric.infDist w' E' *
        ∑ m : Fin (n + 1), ((rieszFieldGrad n μ' w' (EuclideanSpace.single m 1)) i) ^ 2 :=
      mul_nonneg Metric.infDist_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    have h1 : ∑ m : Fin (n + 1),
        ((rieszFieldGrad n μ' w' (EuclideanSpace.single m 1)) i) ^ 2 ≤
        ((n : ℝ) + 1) * ‖rieszFieldGrad n μ' w'‖ ^ 2 :=
      (Finset.single_le_sum (f := fun j ↦ ∑ m : Fin (n + 1),
        ((rieszFieldGrad n μ' w' (EuclideanSpace.single m 1)) j) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
        (sum_rieszFieldGrad_coord_sq_le μ' w')
    calc Metric.infDist w' E' *
          ∑ m : Fin (n + 1), ((rieszFieldGrad n μ' w' (EuclideanSpace.single m 1)) i) ^ 2
        ≤ Metric.infDist w' E' * (((n : ℝ) + 1) * ‖rieszFieldGrad n μ' w'‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 Metric.infDist_nonneg
      _ = ((n : ℝ) + 1) * (Metric.infDist w' E' * ‖rieszFieldGrad n μ' w'‖ ^ 2) := by ring
  -- Finite-depth bound for each N ≥ k₀
  have hfinite : ∀ N : ℕ, k₀ ≤ N →
      let F_N : Finset (ℕ × EuclideanSpace ℝ (Fin (n + 1))) :=
        (Finset.Icc k₀ N).biUnion fun k ↦
          ((H.net k).filter fun q ↦ @Decidable.decide (S_bad k q) (Classical.propDecidable _)).image
            (fun q ↦ (k, q))
      μH[n] (⋃ p ∈ F_N, H.cube p.1 p.2) ≤
        ENNReal.ofReal (C₁ * (α ^ 2 + (δ_err / δ_V) ^ 2)) * μH[n] (H.cube k₀ x₀) +
        ENNReal.ofReal (C₂ / δ_V ^ 2) *
          ∫⁻ w in S_car,
            ENNReal.ofReal (Metric.infDist w E * ‖rieszFieldGrad n μ w‖ ^ 2) ∂volume := by
    intro N hN F_N
    set ε₀ : ℝ := α * tenScale N
    have hε₀_pos : 0 < ε₀ := mul_pos hα_pos (tenScale_pos N)
    have hε₀_le_R : ε₀ ≤ R := by
      have h1 : tenScale N ≤ r₀ := dyadicScale_antitone hN
      dsimp only [ε₀, R]; nlinarith
    let A_lift : EuclideanSpace ℝ (Fin n) → ℝ := fun x' ↦ A x' + 1000 * α * stopDist T N hN x'
    have hAlift_lip : ∀ u v, |A_lift u - A_lift v| ≤ (1004 * α) * ‖u - v‖ := fun u v ↦ by
      have heq : A_lift u - A_lift v =
          (A u - A v) + 1000 * α * (stopDist T N hN u - stopDist T N hN v) := by
        dsimp only [A_lift]; ring
      rw [heq]
      have h1 := hA_lip u v
      have h2 := abs_stopDist_sub_le T hN u v
      calc |(A u - A v) + 1000 * α * (stopDist T N hN u - stopDist T N hN v)|
          ≤ |A u - A v| + |1000 * α * (stopDist T N hN u - stopDist T N hN v)| := abs_add_le _ _
        _ = |A u - A v| + 1000 * α * |stopDist T N hN u - stopDist T N hN v| := by
            rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1000 * α by positivity)]
        _ ≤ 4 * α * ‖u - v‖ + 1000 * α * ‖u - v‖ := by gcongr
        _ = 1004 * α * ‖u - v‖ := by ring
    have hL_14 : 1004 * α ≤ 1 / 4 := by linarith only [hα_small]
    -- Geometry of Φ(x', s) := Q.symm (heatGraphMap n A_lift ε₀ x' s) on
    -- closedBall x₀' (2R) × [0, 2R]
    have hgeom : ∀ x' ∈ Metric.closedBall x₀' (2 * R), ∀ s ∈ Icc (0 : ℝ) (2 * R),
        let w := Q.symm (heatGraphMap n A_lift ε₀ x' s)
        (1 / 3 : ℝ) * (s + ε₀) ≤ Metric.infDist w E ∧
        100 * α * stopDist T N hN x' ≤ Metric.infDist w E ∧
        w ∈ S_car ∧
        ‖rieszDiff n μ w z₀‖ ≤ 2 * δ_V ∧
        (R ≤ s → ‖rieszDiff n μ w z₀‖ ≤ 2 * δ_err) := fun x' hx' s hs ↦
      sawtooth_pointwise_geom
        (θ := ⟨ε₂, α, ε_slab, δ_err, δ_V, M_shell, hε₂, hεα, hα_pos, hα_dim, hα_small,
          hε_slab_nn, hε_slab_α, hδ_err_nn, hδ_V_pos, hδ_ratio, hM_shell⟩)
        hK_cl hKE hE_ne hμ_ug T hN hmem_slab hz₀_inf hA_lip hA_eq hx' hs
    have hlinA : HasLinearGrowth A_lift :=
      hasLinearGrowth_of_lipschitz (by positivity) hAlift_lip
    have hΦ0_cont : ContinuousOn (fun x' ↦ heatGraphMap n A_lift ε₀ x' 0)
        (Metric.closedBall x₀' R) :=
      (continuousOn_heatGraphMap hlinA hε₀_pos).comp
        (g := fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ heatGraphMap n A_lift ε₀ p.1 p.2)
        (f := fun x' : EuclideanSpace ℝ (Fin n) ↦ (x', (0 : ℝ)))
        (continuousOn_id.prodMk continuousOn_const) fun _ _ ↦ ⟨trivial, le_rfl⟩
    have hΦ0_U' : ∀ x' ∈ Metric.closedBall x₀' R, heatGraphMap n A_lift ε₀ x' 0 ∈ E'ᶜ :=
      fun x' hx' ↦ by
        have hx'2 : x' ∈ Metric.closedBall x₀' (2 * R) :=
          Metric.closedBall_subset_closedBall (by linarith only [hR_pos]) hx'
        have hw := (hgeom x' hx'2 0 ⟨le_rfl, by linarith only [hR_pos]⟩).2.2.1
        rintro ⟨y, hyE, hyq⟩
        exact treeCarlesonSet_subset_compl H E T.mem M_shell hw
          (by rw [← hyq, Q.symm_apply_apply]; exact hyE)
    -- Apply dks_sawtooth_l2_bound_pullback to each coordinate j : Fin (n + 1)
    have hcoord_bd : ∀ i : Fin (n + 1),
        ∫ x' in Metric.closedBall x₀' R,
            ((rieszDiff n μ' (heatGraphMap n A_lift ε₀ x' 0) z₀') i) ^ 2 ≤
          C_DKS * ((1004 * α) ^ 2 * (2 * δ_V) ^ 2 * R ^ n +
            3 * (∫ w' in S', Metric.infDist w' E' *
              ∑ m : Fin (n + 1),
                ((rieszFieldGrad n μ' w' (EuclideanSpace.single m 1)) i) ^ 2) +
            (1 / R) * (∫ s in R..(2 * R), ∫ x' in Metric.closedBall x₀' (2 * R),
              ((rieszDiff n μ' (heatGraphMap n A_lift ε₀ x' s) z₀') i) ^ 2)) := fun i ↦ by
      have hharm := isHarmonicOn_rieszDiff_coord hμ'_ug hU'_open hU'_null hz₀'_inf hz₀'_null i
      have hΦ_S' : ∀ x' ∈ Metric.closedBall x₀' (2 * R), ∀ s ∈ Icc (0 : ℝ) (2 * R),
          heatGraphMap n A_lift ε₀ x' s ∈ S' := fun x' hx' s hs ↦ by
        have hw := (hgeom x' hx' s hs).2.2.1
        exact ⟨Q.symm (heatGraphMap n A_lift ε₀ x' s), hw, Q.apply_symm_apply _⟩
      have hΦ_U' : ∀ x' ∈ Metric.closedBall x₀' (2 * R), ∀ s ∈ Icc (0 : ℝ) (2 * R),
          heatGraphMap n A_lift ε₀ x' s ∈ E'ᶜ := fun x' hx' s hs ↦
        hS'_sub (hΦ_S' x' hx' s hs)
      have hMu_bd : ∀ x' ∈ Metric.closedBall x₀' (2 * R), ∀ s ∈ Icc (0 : ℝ) (2 * R),
          |(rieszDiff n μ' (heatGraphMap n A_lift ε₀ x' s) z₀') i| ≤ 2 * δ_V := fun x' hx' s hs ↦ by
        set w := Q.symm (heatGraphMap n A_lift ε₀ x' s)
        have hw_inf : 0 < Metric.infDist w E := by
          have := (hgeom x' hx' s hs).1; linarith only [this, hs.1, hε₀_pos]
        have hδ_m : 0 < min (Metric.infDist w E) (Metric.infDist z₀ E) := lt_min hw_inf hz₀_inf
        have hint_d := integrable_rieszDiff_of_measure_ball_zero hμ_ug hδ_m
          (measure_mono_null (Metric.ball_subset_ball (min_le_left _ _))
            restrict_ball_infDist_eq_zero)
          (measure_mono_null (Metric.ball_subset_ball (min_le_right _ _))
            restrict_ball_infDist_eq_zero)
        have hdiff_eq : rieszDiff n μ' (heatGraphMap n A_lift ε₀ x' s) z₀' =
            Q (rieszDiff n μ w z₀) := by
          have h1 := rieszDiff_map_linearIsometryEquiv Q hint_d
          simpa [w, Q.apply_symm_apply, μ', z₀'] using h1
        calc |(rieszDiff n μ' (heatGraphMap n A_lift ε₀ x' s) z₀') i|
            ≤ ‖rieszDiff n μ' (heatGraphMap n A_lift ε₀ x' s) z₀'‖ := by
                simpa only [Real.norm_eq_abs] using
                  PiLp.norm_apply_le (rieszDiff n μ' (heatGraphMap n A_lift ε₀ x' s) z₀') i
          _ = ‖rieszDiff n μ w z₀‖ := by rw [hdiff_eq, Q.norm_map]
          _ ≤ 2 * δ_V := (hgeom x' hx' s hs).2.2.2.1
      have hs_le : ∀ x' ∈ Metric.closedBall x₀' (2 * R), ∀ s ∈ Icc (0 : ℝ) (2 * R),
          s ≤ 3 * Metric.infDist (heatGraphMap n A_lift ε₀ x' s) E' := fun x' hx' s hs ↦ by
        rw [hinf_eq]; linarith only [(hgeom x' hx' s hs).1, hε₀_pos]
      exact hdks x₀' (by positivity) hα_dim hL_14 hR_pos hε₀_pos hε₀_le_R (by positivity)
        (by norm_num) hAlift_lip hharm hΦ_U' hS'_meas hΦ_S' hMu_bd
        (fun _ ↦ Metric.infDist_nonneg) (Metric.continuous_infDist_pt E').continuousOn
        hs_le (hint_coord i)
    -- Helper: norm-squared identity for rieszDiff under Q
    have hnorm_diff : ∀ x' ∈ Metric.closedBall x₀' (2 * R), ∀ s ∈ Icc (0 : ℝ) (2 * R),
        ∑ i : Fin (n + 1), ((rieszDiff n μ' (heatGraphMap n A_lift ε₀ x' s) z₀') i) ^ 2 =
        ‖rieszDiff n μ (Q.symm (heatGraphMap n A_lift ε₀ x' s)) z₀‖ ^ 2 := fun x' hx' s hs ↦ by
      set w := Q.symm (heatGraphMap n A_lift ε₀ x' s)
      have hw_inf : 0 < Metric.infDist w E := by
        have := (hgeom x' hx' s hs).1; linarith [hs.1]
      have hδ_m : 0 < min (Metric.infDist w E) (Metric.infDist z₀ E) := lt_min hw_inf hz₀_inf
      have hint_d := integrable_rieszDiff_of_measure_ball_zero hμ_ug hδ_m
        (measure_mono_null (Metric.ball_subset_ball (min_le_left _ _))
          restrict_ball_infDist_eq_zero)
        (measure_mono_null (Metric.ball_subset_ball (min_le_right _ _))
          restrict_ball_infDist_eq_zero)
      have hdiff_eq : rieszDiff n μ' (heatGraphMap n A_lift ε₀ x' s) z₀' =
          Q (rieszDiff n μ w z₀) := by
        simpa [w, Q.apply_symm_apply, μ', z₀'] using rieszDiff_map_linearIsometryEquiv Q hint_d
      rw [hdiff_eq, ← Q.norm_map (rieszDiff n μ w z₀), EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    -- Sum hcoord_bd over i : Fin (n + 1)
    have hsum_dks :
        ∫ x' in Metric.closedBall x₀' R,
            ‖rieszDiff n μ (Q.symm (heatGraphMap n A_lift ε₀ x' 0)) z₀‖ ^ 2 ≤
          C_DKS * (((n : ℝ) + 1) * (1004 * α) ^ 2 * (2 * δ_V) ^ 2 * R ^ n +
            3 * ((n : ℝ) + 1) *
              (∫ w' in S', Metric.infDist w' E' * ‖rieszFieldGrad n μ' w'‖ ^ 2) +
            ((n : ℝ) + 1) * (2 * δ_err) ^ 2 * (ω_cb * (2 * R) ^ n)) := by
      have hLHS_sum :
          ∫ x' in Metric.closedBall x₀' R,
              ‖rieszDiff n μ (Q.symm (heatGraphMap n A_lift ε₀ x' 0)) z₀‖ ^ 2 =
          ∑ i : Fin (n + 1), ∫ x' in Metric.closedBall x₀' R,
              ((rieszDiff n μ' (heatGraphMap n A_lift ε₀ x' 0) z₀') i) ^ 2 := by
        rw [← integral_finsetSum]
        · refine setIntegral_congr_fun measurableSet_closedBall fun x' hx' ↦ ?_
          exact (hnorm_diff x' (Metric.closedBall_subset_closedBall (by linarith only [hR_pos]) hx')
            0 ⟨le_rfl, by linarith only [hR_pos]⟩).symm
        · intro i _
          have hharm := isHarmonicOn_rieszDiff_coord hμ'_ug hU'_open hU'_null hz₀'_inf hz₀'_null i
          exact ((hharm.u_cont.comp
            (g := fun w' ↦ (rieszDiff n μ' w' z₀') i)
            (f := fun x' ↦ heatGraphMap n A_lift ε₀ x' 0)
            hΦ0_cont hΦ0_U').pow 2).integrableOn_compact
            (isCompact_closedBall x₀' R)
      have htop_i : ∀ i : Fin (n + 1),
          (1 / R) * ∫ s in R..(2 * R), ∫ x' in Metric.closedBall x₀' (2 * R),
              ((rieszDiff n μ' (heatGraphMap n A_lift ε₀ x' s) z₀') i) ^ 2 ≤
            (2 * δ_err) ^ 2 * (ω_cb * (2 * R) ^ n) := fun i ↦ by
        have hharm := isHarmonicOn_rieszDiff_coord hμ'_ug hU'_open hU'_null hz₀'_inf hz₀'_null i
        have hΦ_cont : ContinuousOn
            (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ heatGraphMap n A_lift ε₀ p.1 p.2)
            (Metric.closedBall x₀' (2 * R) ×ˢ Icc (0 : ℝ) (2 * R)) :=
          (continuousOn_heatGraphMap hlinA hε₀_pos).mono fun p hp ↦ ⟨trivial, hp.2.1⟩
        have hsq_cont : ContinuousOn
            (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
              ((rieszDiff n μ' (heatGraphMap n A_lift ε₀ p.1 p.2) z₀') i) ^ 2)
            (Metric.closedBall x₀' (2 * R) ×ˢ Icc (0 : ℝ) (2 * R)) :=
          (hharm.u_cont.comp
            (g := fun w' ↦ (rieszDiff n μ' w' z₀') i)
            (f := fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ heatGraphMap n A_lift ε₀ p.1 p.2)
            hΦ_cont fun p hp ↦ by
              have hw := (hgeom p.1 hp.1 p.2 hp.2).2.2.1
              rintro ⟨y, hyE, hyq⟩
              exact treeCarlesonSet_subset_compl H E T.mem M_shell hw
                (by dsimp only at hyq; rw [← hyq, Q.symm_apply_apply]; exact hyE)).pow 2
        have hslice : ∀ s ∈ Icc R (2 * R),
            ∫ x' in Metric.closedBall x₀' (2 * R),
              ((rieszDiff n μ' (heatGraphMap n A_lift ε₀ x' s) z₀') i) ^ 2 ≤
              (2 * δ_err) ^ 2 * (ω_cb * (2 * R) ^ n) := fun s hs ↦ by
          have hs0 : s ∈ Icc (0 : ℝ) (2 * R) := ⟨by linarith only [hs.1, hR_pos], hs.2⟩
          have hpt : ∀ x' ∈ Metric.closedBall x₀' (2 * R),
              ((rieszDiff n μ' (heatGraphMap n A_lift ε₀ x' s) z₀') i) ^ 2 ≤ (2 * δ_err) ^ 2 := by
            intro x' hx'
            have h1 : ((rieszDiff n μ' (heatGraphMap n A_lift ε₀ x' s) z₀') i) ^ 2 ≤
                ∑ j : Fin (n + 1), ((rieszDiff n μ' (heatGraphMap n A_lift ε₀ x' s) z₀') j) ^ 2 :=
              Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
            rw [hnorm_diff x' hx' s hs0] at h1
            have h2 := (hgeom x' hx' s hs0).2.2.2.2 hs.1
            exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) h2 2)
          have hint_x : IntegrableOn
              (fun x' ↦ ((rieszDiff n μ' (heatGraphMap n A_lift ε₀ x' s) z₀') i) ^ 2)
              (Metric.closedBall x₀' (2 * R)) :=
            (hsq_cont.comp
              (g := fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
                ((rieszDiff n μ' (heatGraphMap n A_lift ε₀ p.1 p.2) z₀') i) ^ 2)
              (f := fun x' : EuclideanSpace ℝ (Fin n) ↦ (x', s))
              (continuousOn_id.prodMk continuousOn_const) fun x' hx' ↦
                ⟨hx', hs0⟩).integrableOn_compact (isCompact_closedBall x₀' (2 * R))
          have hvol_cb : volume.real (Metric.closedBall x₀' (2 * R)) = ω_cb * (2 * R) ^ n := by
            rw [Measure.real,
              Measure.addHaar_closedBall volume x₀' (by positivity : (0 : ℝ) ≤ 2 * R),
              finrank_euclideanSpace_fin, ENNReal.toReal_mul,
              ENNReal.toReal_ofReal (by positivity)]
            dsimp only [ω_cb, ω_n]; ring
          calc ∫ x' in Metric.closedBall x₀' (2 * R),
                  ((rieszDiff n μ' (heatGraphMap n A_lift ε₀ x' s) z₀') i) ^ 2
              ≤ ∫ _x' in Metric.closedBall x₀' (2 * R), (2 * δ_err) ^ 2 :=
                setIntegral_mono_on hint_x
                  (integrableOn_const (hs := measure_closedBall_lt_top.ne))
                  measurableSet_closedBall hpt
            _ = (2 * δ_err) ^ 2 * (ω_cb * (2 * R) ^ n) := by
                rw [setIntegral_const, smul_eq_mul, hvol_cb]; ring
        have hII : IntervalIntegrable
            (fun s ↦ ∫ x' in Metric.closedBall x₀' (2 * R),
              ((rieszDiff n μ' (heatGraphMap n A_lift ε₀ x' s) z₀') i) ^ 2)
            volume R (2 * R) := by
          have hp : Integrable
              (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
                ((rieszDiff n μ' (heatGraphMap n A_lift ε₀ p.1 p.2) z₀') i) ^ 2)
              ((volume.restrict (Metric.closedBall x₀' (2 * R))).prod
                (volume.restrict (Icc R (2 * R)))) := by
            rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
            exact (hsq_cont.mono (Set.prod_mono Subset.rfl
              (Icc_subset_Icc_left hR_pos.le))).integrableOn_compact
              ((isCompact_closedBall x₀' (2 * R)).prod isCompact_Icc)
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith only [hR_pos])]
          exact IntegrableOn.mono_set hp.integral_prod_right Ioc_subset_Icc_self
        have hint_s := intervalIntegral.integral_mono_on (by linarith only [hR_pos] : R ≤ 2 * R)
          hII (intervalIntegrable_const (μ := volume)) hslice
        rw [intervalIntegral.integral_const, smul_eq_mul,
          show 2 * R - R = R by ring] at hint_s
        have hmul := mul_le_mul_of_nonneg_left hint_s (by positivity : (0 : ℝ) ≤ 1 / R)
        have hcancel : (1 / R) * (R * ((2 * δ_err) ^ 2 * (ω_cb * (2 * R) ^ n))) =
            (2 * δ_err) ^ 2 * (ω_cb * (2 * R) ^ n) := by field_simp [hR_pos.ne']
        linarith only [hmul, hcancel]
      have hgrad_sum :
          ∑ i : Fin (n + 1), ∫ w' in S', Metric.infDist w' E' *
              ∑ m : Fin (n + 1), ((rieszFieldGrad n μ' w' (EuclideanSpace.single m 1)) i) ^ 2 ≤
            ((n : ℝ) + 1) * ∫ w' in S', Metric.infDist w' E' * ‖rieszFieldGrad n μ' w'‖ ^ 2 := by
        rw [← integral_finsetSum _ (fun i _ ↦ hint_coord i), ← integral_const_mul]
        refine setIntegral_mono_on (integrable_finsetSum _ fun i _ ↦ hint_coord i)
          (hcar_int_S'.const_mul ((n : ℝ) + 1)) hS'_meas fun w' _ ↦ ?_
        rw [← Finset.mul_sum]
        calc Metric.infDist w' E' * ∑ i : Fin (n + 1), ∑ m : Fin (n + 1),
              ((rieszFieldGrad n μ' w' (EuclideanSpace.single m 1)) i) ^ 2
            ≤ Metric.infDist w' E' * (((n : ℝ) + 1) * ‖rieszFieldGrad n μ' w'‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (sum_rieszFieldGrad_coord_sq_le μ' w') Metric.infDist_nonneg
          _ = ((n : ℝ) + 1) * (Metric.infDist w' E' * ‖rieszFieldGrad n μ' w'‖ ^ 2) := by ring
      rw [hLHS_sum]
      calc ∑ i : Fin (n + 1), ∫ x' in Metric.closedBall x₀' R,
              ((rieszDiff n μ' (heatGraphMap n A_lift ε₀ x' 0) z₀') i) ^ 2
          ≤ ∑ i : Fin (n + 1), C_DKS * ((1004 * α) ^ 2 * (2 * δ_V) ^ 2 * R ^ n +
              3 * (∫ w' in S', Metric.infDist w' E' *
                ∑ m : Fin (n + 1),
                  ((rieszFieldGrad n μ' w' (EuclideanSpace.single m 1)) i) ^ 2) +
              (2 * δ_err) ^ 2 * (ω_cb * (2 * R) ^ n)) := by
            refine Finset.sum_le_sum fun i _ ↦ (hcoord_bd i).trans ?_
            exact mul_le_mul_of_nonneg_left (by linarith only [htop_i i]) hC_DKS.le
        _ = C_DKS * (((n : ℝ) + 1) * (1004 * α) ^ 2 * (2 * δ_V) ^ 2 * R ^ n +
              3 * (∑ i : Fin (n + 1), ∫ w' in S', Metric.infDist w' E' *
                ∑ m : Fin (n + 1),
                  ((rieszFieldGrad n μ' w' (EuclideanSpace.single m 1)) i) ^ 2) +
              ((n : ℝ) + 1) * (2 * δ_err) ^ 2 * (ω_cb * (2 * R) ^ n)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
              Finset.sum_const, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, nsmul_eq_mul,
              ← Finset.mul_sum]
            push_cast; ring
        _ ≤ C_DKS * (((n : ℝ) + 1) * (1004 * α) ^ 2 * (2 * δ_V) ^ 2 * R ^ n +
              3 * ((n : ℝ) + 1) *
                (∫ w' in S', Metric.infDist w' E' * ‖rieszFieldGrad n μ' w'‖ ^ 2) +
              ((n : ℝ) + 1) * (2 * δ_err) ^ 2 * (ω_cb * (2 * R) ^ n)) := by
            exact mul_le_mul_of_nonneg_left (by linarith only [hgrad_sum]) hC_DKS.le
    -- Lower bound on LHS by summing over disjoint projected balls B_p for p ∈ F_N
    have hF_mem : ∀ p ∈ F_N, k₀ ≤ p.1 ∧ p.1 ≤ N ∧ p.2 ∈ H.net p.1 ∧ S_bad p.1 p.2 := by
      intro p hp
      simp only [F_N, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
        Finset.mem_filter] at hp
      rcases hp with ⟨k, ⟨hk1, hk2⟩, q, ⟨hq_net, hq_bad⟩, rfl⟩
      exact ⟨hk1, hk2, hq_net, by simpa using hq_bad⟩
    have hball_sub : ∀ p ∈ F_N,
        Metric.ball (horizProj T.hν₀ p.2) (tenScale p.1 / 40) ⊆ Metric.closedBall x₀' R := by
      intro p hp x' hx'
      have hst := hS_stop p.1 p.2 (hF_mem p hp).2.2.2
      have hp_root : p.2 ∈ H.cube k₀ x₀ :=
        T.isStop_subset_root hst (H.self_mem_cube hK_cl hst.2.1)
      have hp_dist : ‖p.2 - x₀‖ ≤ 2 * r₀ := by
        have hcb := H.cube_subset_closedBall k₀ x₀ hp_root
        rw [Metric.mem_closedBall, dist_eq_norm] at hcb; linarith
      have hrp_le : tenScale p.1 ≤ r₀ := dyadicScale_antitone (le_of_lt hst.1)
      have hx'_lt : ‖x' - horizProj T.hν₀ p.2‖ < tenScale p.1 / 40 := by
        simpa [dist_eq_norm] using Metric.mem_ball.mp hx'
      have htri : ‖x' - x₀'‖ ≤
          ‖x' - horizProj T.hν₀ p.2‖ + ‖horizProj T.hν₀ p.2 - x₀'‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (x' - horizProj T.hν₀ p.2) (horizProj T.hν₀ p.2 - x₀')
      have hhor : ‖horizProj T.hν₀ p.2 - x₀'‖ ≤ ‖p.2 - x₀‖ := by
        dsimp only [x₀']; rw [← horizProj_sub]; exact norm_horizProj_le T.hν₀ (p.2 - x₀)
      rw [Metric.mem_closedBall, dist_eq_norm]; dsimp only [R]; linarith
    have hball_disj : (F_N : Set (ℕ × EuclideanSpace ℝ (Fin (n + 1)))).PairwiseDisjoint
        (fun p ↦ Metric.ball (horizProj T.hν₀ p.2) (tenScale p.1 / 40)) := by
      have hdisj := (T.stop_proj_balls_disjoint hK_cl hKE hε₂ hεα hα_18).1
      intro p₁ hp₁ p₂ hp₂ hne
      refine Set.disjoint_left.mpr fun x' hx1 hx2 ↦ ?_
      have hsep := hdisj p₁.1 p₁.2 p₂.1 p₂.2
        (hS_stop p₁.1 p₁.2 (hF_mem p₁ hp₁).2.2.2)
        (hS_stop p₂.1 p₂.2 (hF_mem p₂ hp₂).2.2.2)
        (by intro hEq; exact hne (Prod.ext (Prod.mk.inj hEq).1 (Prod.mk.inj hEq).2))
      have hd1 : ‖x' - horizProj T.hν₀ p₁.2‖ < tenScale p₁.1 / 40 := by
        simpa [dist_eq_norm] using Metric.mem_ball.mp hx1
      have hd2 : ‖x' - horizProj T.hν₀ p₂.2‖ < tenScale p₂.1 / 40 := by
        simpa [dist_eq_norm] using Metric.mem_ball.mp hx2
      have htri : ‖horizProj T.hν₀ p₁.2 - horizProj T.hν₀ p₂.2‖ ≤
          ‖x' - horizProj T.hν₀ p₁.2‖ + ‖x' - horizProj T.hν₀ p₂.2‖ := by
        have h := norm_add_le (horizProj T.hν₀ p₁.2 - x') (x' - horizProj T.hν₀ p₂.2)
        rw [sub_add_sub_cancel, norm_sub_rev (horizProj T.hν₀ p₁.2) x'] at h; exact h
      linarith [le_max_left (tenScale p₁.1) (tenScale p₂.1),
        le_max_right (tenScale p₁.1) (tenScale p₂.1)]
    have hbot_ge : ∀ p ∈ F_N,
        ∀ x' ∈ Metric.ball (horizProj T.hν₀ p.2) (tenScale p.1 / 40),
          (δ_V / 2) ^ 2 ≤
            ‖rieszDiff n μ (Q.symm (heatGraphMap n A_lift ε₀ x' 0)) z₀‖ ^ 2 := by
      intro p hp x' hx'
      obtain ⟨_, hkN, _, hSbad⟩ := hF_mem p hp
      have hst := hS_stop p.1 p.2 hSbad
      set q := p.2
      set rq := tenScale p.1
      have hrq_pos : 0 < rq := tenScale_pos p.1
      set w := Q.symm (heatGraphMap n A_lift ε₀ x' 0)
      have hx'_R : x' ∈ Metric.closedBall x₀' (2 * R) :=
        Metric.closedBall_subset_closedBall (by linarith) (hball_sub p hp hx')
      have hw_inf : 0 < Metric.infDist w E := by
        have := (hgeom x' hx'_R 0 ⟨le_rfl, by linarith only [hR_pos]⟩).1
        linarith only [this, hε₀_pos]
      obtain ⟨ν_q, hνq, hνq_ang, hνq_const, hνq_jump⟩ := hS_constancy p.1 q hSbad
      have hsand_d := stopDist_bounds_on_stopBall hK_cl hKE hα_18 hε_slab_α T hslab_only
        hN hkN hst hx'
      have hsand_h := heatGraphHeight_sandwich (by positivity) hα_dim hAlift_lip hε₀_pos le_rfl x'
      have hw_hor : horizProj T.hν₀ w = x' := by
        simp only [w, Q, heatGraphMap_def, horizProj_coordIso_symm_snocCoords]
      have hw_vert : vertCoord T.hν₀ w = heatGraphHeight n A_lift ε₀ x' 0 := by
        simp only [w, Q, heatGraphMap_def, vertCoord_coordIso_symm_snocCoords]
      have hAq : A (horizProj T.hν₀ q) = vertCoord T.hν₀ q := hA_eq q (Or.inr ⟨p.1, hst⟩)
      have hx'_lt : ‖x' - horizProj T.hν₀ q‖ < rq / 40 := by
        simpa [dist_eq_norm] using Metric.mem_ball.mp hx'
      have hA_diff : |A x' - vertCoord T.hν₀ q| ≤ (α / 10) * rq := by
        rw [← hAq]
        calc |A x' - A (horizProj T.hν₀ q)| ≤ 4 * α * ‖x' - horizProj T.hν₀ q‖ :=
              hA_lip x' (horizProj T.hν₀ q)
          _ ≤ 4 * α * (rq / 40) := by gcongr
          _ = (α / 10) * rq := by ring
      have hε₀_le_rq : ε₀ ≤ α * rq := by
        have : tenScale N ≤ rq := dyadicScale_antitone hkN
        dsimp only [ε₀]; gcongr
      have hvert_lo : 24 * α * rq ≤ vertCoord T.hν₀ w - vertCoord T.hν₀ q := by
        rw [hw_vert]; dsimp only [A_lift] at hsand_h
        nlinarith only [hsand_h.1, (abs_le.mp hA_diff).1, hsand_d.1, hε₀_pos, hα_pos, hrq_pos]
      have hvert_hi : vertCoord T.hν₀ w - vertCoord T.hν₀ q ≤ rq := by
        rw [hw_vert]; dsimp only [A_lift] at hsand_h
        nlinarith only [hsand_h.2, (abs_le.mp hA_diff).2, hsand_d.2, hε₀_le_rq, hα_small,
          hα_pos, hrq_pos]
      have hwq_norm : ‖w - q‖ ≤ 2 * rq := by
        have hsq := norm_sq_eq_horizProj_add_vertCoord T.hν₀ (w - q)
        have hv_eq : vertCoord T.hν₀ (w - q) = vertCoord T.hν₀ w - vertCoord T.hν₀ q := by
          rw [vertCoord_eq_inner, vertCoord_eq_inner, vertCoord_eq_inner, inner_sub_left]
        have hv_nn : 0 ≤ vertCoord T.hν₀ w - vertCoord T.hν₀ q := by
          nlinarith only [hvert_lo, hα_pos, hrq_pos]
        rw [horizProj_sub, hv_eq, hw_hor] at hsq
        nlinarith only [hsq, hx'_lt, hv_nn, hvert_hi, hrq_pos,
          norm_nonneg (w - q), norm_nonneg (x' - horizProj T.hν₀ q)]
      have hinner_wq : (10 * ε_slab + α) * rq ≤ ⟪w - q, ν_q⟫ := by
        have heq : ⟪w - q, ν_q⟫ = (vertCoord T.hν₀ w - vertCoord T.hν₀ q) + ⟪w - q, ν_q - ν₀⟫ := by
          rw [vertCoord_eq_inner, vertCoord_eq_inner, ← inner_sub_left, ← inner_add_right]
          congr 1; abel
        have hcs : |⟪w - q, ν_q - ν₀⟫| ≤ 2 * α * rq :=
          (abs_real_inner_le_norm _ _).trans
            ((mul_le_mul hwq_norm hνq_ang (norm_nonneg _) (by positivity)).trans (by ring_nf; rfl))
        have hα10 : (10 * ε_slab + α) * rq ≤ 2 * α * rq :=
          mul_le_mul_of_nonneg_right (by linarith only [hε_slab_10]) hrq_pos.le
        rw [heq]; nlinarith only [hvert_lo, (abs_le.mp hcs).1, hα10, hα_pos, hrq_pos]
      -- Parent slab guarantees infDist > 0 for z_q0 = q + 50 rq ν₀ and z_qq = q + 50 rq ν_q
      set par := H.ancUp (p.1 - 1) p.1 q
      obtain ⟨ν_p, hνp, hνp_ang, hνp_flat, _, _⟩ := hmem_slab (p.1 - 1) par hst.2.2.2
      have hpar_flat_q : ∀ y ∈ E ∩ Metric.closedBall q (81 * rq), |⟪y - q, ν_p⟫| ≤
          10 * (20 * ε_slab) * rq := fun y hy ↦ by
        have hsc : tenScale (p.1 - 1) = 10 * rq := by
          have hk_pos : 1 ≤ p.1 := by have := hst.1; omega
          have hk_eq : p.1 = (p.1 - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
          have h1 : rq = tenScale (p.1 - 1) / 10 := by
            dsimp only [rq]; conv_lhs => rw [hk_eq, tenScale_succ]
          linarith only [h1]
        have hqp : ‖q - par‖ ≤ 20 * rq := by
          have hq_in : q ∈ H.cube (p.1 - 1) par :=
            H.cube_subset_ancUp (Nat.sub_le p.1 1) hst.2.1 (H.self_mem_cube hK_cl hst.2.1)
          have hcb := H.cube_subset_closedBall (p.1 - 1) par hq_in
          rw [Metric.mem_closedBall, dist_eq_norm] at hcb; linarith only [hcb, hsc, hrq_pos]
        have hy_par : y ∈ Metric.closedBall par (81 * tenScale (p.1 - 1)) := by
          have hyq : ‖y - q‖ ≤ 81 * rq := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hy.2
          rw [Metric.mem_closedBall, dist_eq_norm]
          have htri : ‖y - par‖ ≤ ‖y - q‖ + ‖q - par‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (y - q) (q - par)
          linarith only [htri, hyq, hqp, hsc, hrq_pos]
        have h1 := hνp_flat y ⟨hy.1, hy_par⟩
        have h2 := hνp_flat q ⟨hKE (H.subset p.1 hst.2.1),
          Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith only [hqp, hsc, hrq_pos])⟩
        have heq : ⟪y - q, ν_p⟫ = ⟪y - par, ν_p⟫ - ⟪q - par, ν_p⟫ := by
          rw [← inner_sub_left]; congr 1; abel
        rw [hsc] at h1 h2
        rw [heq]; exact (abs_sub _ _).trans (by linarith only [h1, h2])
      have hzq0_inf : 0 < Metric.infDist (q + (50 * rq) • ν₀) E :=
        infDist_pos_of_slab_ref hE_ne hrq_pos hνp T.hν₀ hα_18
          (by linarith only [hε_slab_α, hα_18]) hpar_flat_q T.hν₀
          (by rw [norm_sub_rev]; linarith only [hνp_ang, hα_pos])
      have hzqq_inf : 0 < Metric.infDist (q + (50 * rq) • ν_q) E := by
        have hang : ‖ν_q - ν_p‖ ≤ 2 * α := by
          have htri : ‖ν_q - ν_p‖ ≤ ‖ν_q - ν₀‖ + ‖ν₀ - ν_p‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (ν_q - ν₀) (ν₀ - ν_p)
          rw [norm_sub_rev ν₀ ν_p] at htri; linarith only [htri, hνq_ang, hνp_ang]
        exact infDist_pos_of_slab_ref hE_ne hrq_pos hνp T.hν₀ hα_18
          (by linarith only [hε_slab_α, hα_18]) hpar_flat_q hνq hang
      have hw_zq0 : ‖rieszDiff n μ w (q + (50 * rq) • ν₀)‖ ≤ 2 * δ_err := by
        have h1 := hνq_const w (Metric.mem_closedBall.mpr (by
          rw [dist_eq_norm]; linarith only [hwq_norm, hrq_pos])) hinner_wq
        have h2 : ‖rieszDiff n μ (q + (50 * rq) • ν₀) (q + (50 * rq) • ν_q)‖ ≤ δ_err := by
          refine hνq_const (q + (50 * rq) • ν₀) ?_ ?_
          · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (by positivity), T.hν₀, mul_one]; linarith only [hrq_pos]
          · rw [add_sub_cancel_left, inner_smul_left]
            have h1' : (1 / 2 : ℝ) ≤ ⟪ν₀, ν_q⟫ := by
              have hsq : ‖ν_q - ν₀‖ ^ 2 = 2 - 2 * ⟪ν₀, ν_q⟫ := by
                rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
                  real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hνq, T.hν₀,
                  real_inner_comm ν_q ν₀]
                ring
              nlinarith only [hsq, hνq_ang, hα_18, norm_nonneg (ν_q - ν₀)]
            simp only [conj_trivial]; nlinarith only [h1', hrq_pos, hε_slab_10, hα_18]
        have htri := norm_rieszDiff_triangle_of_infDist hμ_ug hw_inf hzqq_inf hzq0_inf
        rw [rieszDiff_symm μ (q + (50 * rq) • ν₀) (q + (50 * rq) • ν_q), norm_neg] at htri
        linarith only [h1, h2, htri]
      have hw_z0_ge : δ_V / 2 ≤ ‖rieszDiff n μ w z₀‖ := by
        have htri := norm_rieszDiff_triangle_of_infDist hμ_ug hzq0_inf hw_inf hz₀_inf
        rw [rieszDiff_symm μ w (q + (50 * rq) • ν₀), norm_neg] at htri
        linarith only [htri, hw_zq0, hνq_jump, hδ_ratio]
      exact pow_le_pow_left₀ (by positivity) hw_z0_ge 2
    -- Integrate bottom lower bound over ⋃_{p ∈ F_N} B_p ⊆ closedBall x₀' R
    have hsum_balls_le :
        (δ_V / 2) ^ 2 * ω_n * (1 / 40 : ℝ) ^ n * ∑ p ∈ F_N, (tenScale p.1) ^ n ≤
          ∫ x' in Metric.closedBall x₀' R,
            ‖rieszDiff n μ (Q.symm (heatGraphMap n A_lift ε₀ x' 0)) z₀‖ ^ 2 := by
      have hLHS_int : IntegrableOn
          (fun x' ↦ ‖rieszDiff n μ (Q.symm (heatGraphMap n A_lift ε₀ x' 0)) z₀‖ ^ 2)
          (Metric.closedBall x₀' R) := by
        have h1 : IntegrableOn (fun x' ↦ ∑ i : Fin (n + 1),
            ((rieszDiff n μ' (heatGraphMap n A_lift ε₀ x' 0) z₀') i) ^ 2)
            (Metric.closedBall x₀' R) := by
          refine integrable_finsetSum _ fun i _ ↦ ?_
          have hharm := isHarmonicOn_rieszDiff_coord hμ'_ug hU'_open hU'_null hz₀'_inf hz₀'_null i
          exact ((hharm.u_cont.comp
            (g := fun w' ↦ (rieszDiff n μ' w' z₀') i)
            (f := fun x' ↦ heatGraphMap n A_lift ε₀ x' 0)
            hΦ0_cont hΦ0_U').pow 2).integrableOn_compact (isCompact_closedBall x₀' R)
        exact h1.congr_fun (fun x' hx' ↦ hnorm_diff x'
          (Metric.closedBall_subset_closedBall (by linarith only [hR_pos] : R ≤ 2 * R) hx')
          0 ⟨le_rfl, by linarith only [hR_pos]⟩)
          measurableSet_closedBall
      let U_B : Set (EuclideanSpace ℝ (Fin n)) :=
        ⋃ p ∈ F_N, Metric.ball (horizProj T.hν₀ p.2) (tenScale p.1 / 40)
      have hU_B_sub : U_B ⊆ Metric.closedBall x₀' R := Set.iUnion₂_subset hball_sub
      have hU_B_meas : MeasurableSet U_B :=
        Finset.measurableSet_biUnion F_N fun _ _ ↦ measurableSet_ball
      have hstep1 : ∫ x' in U_B,
            ‖rieszDiff n μ (Q.symm (heatGraphMap n A_lift ε₀ x' 0)) z₀‖ ^ 2 ≤
          ∫ x' in Metric.closedBall x₀' R,
            ‖rieszDiff n μ (Q.symm (heatGraphMap n A_lift ε₀ x' 0)) z₀‖ ^ 2 :=
        setIntegral_mono_set hLHS_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
          hU_B_sub.eventuallySubset
      have hstep2 : ∫ x' in U_B,
            ‖rieszDiff n μ (Q.symm (heatGraphMap n A_lift ε₀ x' 0)) z₀‖ ^ 2 =
          ∑ p ∈ F_N, ∫ x' in Metric.ball (horizProj T.hν₀ p.2) (tenScale p.1 / 40),
            ‖rieszDiff n μ (Q.symm (heatGraphMap n A_lift ε₀ x' 0)) z₀‖ ^ 2 :=
        integral_biUnion_finset F_N (fun _ _ ↦ measurableSet_ball) hball_disj
          (fun p hp ↦ hLHS_int.mono_set (hball_sub p hp))
      have hstep3 : ∀ p ∈ F_N,
          (δ_V / 2) ^ 2 * (ω_n * (1 / 40 : ℝ) ^ n * (tenScale p.1) ^ n) ≤
          ∫ x' in Metric.ball (horizProj T.hν₀ p.2) (tenScale p.1 / 40),
            ‖rieszDiff n μ (Q.symm (heatGraphMap n A_lift ε₀ x' 0)) z₀‖ ^ 2 := fun p hp ↦ by
        have hvol : volume.real (Metric.ball (horizProj T.hν₀ p.2) (tenScale p.1 / 40)) =
            ω_n * (1 / 40 : ℝ) ^ n * (tenScale p.1) ^ n := by
          rw [Measure.real,
            Measure.addHaar_ball_of_pos volume (horizProj T.hν₀ p.2)
              (div_pos (tenScale_pos p.1) (by norm_num)),
            finrank_euclideanSpace_fin, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (by positivity [tenScale_pos p.1]),
            show tenScale p.1 / 40 = (1 / 40 : ℝ) * tenScale p.1 by ring, mul_pow]
          dsimp only [ω_n]; ring
        calc (δ_V / 2) ^ 2 * (ω_n * (1 / 40 : ℝ) ^ n * (tenScale p.1) ^ n)
            = ∫ _x' in Metric.ball (horizProj T.hν₀ p.2) (tenScale p.1 / 40),
                (δ_V / 2) ^ 2 := by
              rw [setIntegral_const, smul_eq_mul, hvol]; ring
          _ ≤ ∫ x' in Metric.ball (horizProj T.hν₀ p.2) (tenScale p.1 / 40),
                ‖rieszDiff n μ (Q.symm (heatGraphMap n A_lift ε₀ x' 0)) z₀‖ ^ 2 :=
              setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
                (hLHS_int.mono_set (hball_sub p hp)) measurableSet_ball (hbot_ge p hp)
      calc (δ_V / 2) ^ 2 * ω_n * (1 / 40 : ℝ) ^ n * ∑ p ∈ F_N, (tenScale p.1) ^ n
          = ∑ p ∈ F_N, (δ_V / 2) ^ 2 * (ω_n * (1 / 40 : ℝ) ^ n * (tenScale p.1) ^ n) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ p ∈ F_N, ∫ x' in Metric.ball (horizProj T.hν₀ p.2) (tenScale p.1 / 40),
              ‖rieszDiff n μ (Q.symm (heatGraphMap n A_lift ε₀ x' 0)) z₀‖ ^ 2 :=
            Finset.sum_le_sum hstep3
        _ ≤ ∫ x' in Metric.closedBall x₀' R,
              ‖rieszDiff n μ (Q.symm (heatGraphMap n A_lift ε₀ x' 0)) z₀‖ ^ 2 := by
            rw [← hstep2]; exact hstep1
    -- Convert ∑_{p ∈ F_N} r_p^n bound into μH[n](⋃ p ∈ F_N, cube p) bound
    have hsum_real : C * (2 : ℝ) ^ n * ∑ p ∈ F_N, (tenScale p.1) ^ n ≤
        C₁ * (α ^ 2 + (δ_err / δ_V) ^ 2) * (C⁻¹ * ((1 / 3 : ℝ) * r₀) ^ n) +
        (C₂ / δ_V ^ 2) * (∫⁻ w in S_car,
          ENNReal.ofReal (Metric.infDist w E * ‖rieszFieldGrad n μ w‖ ^ 2) ∂volume).toReal := by
      have hcomb := hsum_balls_le.trans hsum_dks
      rw [hcar_eq_int] at hcomb
      set E_real := (∫⁻ w in S_car,
        ENNReal.ofReal (Metric.infDist w E * ‖rieszFieldGrad n μ w‖ ^ 2) ∂volume).toReal
      have hE_nn : 0 ≤ E_real := ENNReal.toReal_nonneg
      have hfac_pos : 0 < (δ_V / 2) ^ 2 * ω_n * (1 / 40 : ℝ) ^ n := by positivity
      have hmul_id : C * (2 : ℝ) ^ n / ((δ_V / 2) ^ 2 * ω_n * (1 / 40 : ℝ) ^ n) =
          K_vol / δ_V ^ 2 := by
        dsimp only [K_vol]
        have h40 : (80 : ℝ) ^ n = (2 : ℝ) ^ n / (1 / 40 : ℝ) ^ n := by
          rw [← div_pow]; norm_num
        rw [h40]; field_simp; ring
      have hdiv : C * (2 : ℝ) ^ n * ∑ p ∈ F_N, (tenScale p.1) ^ n ≤
          (K_vol / δ_V ^ 2) *
            (C_DKS * (((n : ℝ) + 1) * (1004 * α) ^ 2 * (2 * δ_V) ^ 2 * R ^ n +
              3 * ((n : ℝ) + 1) * E_real +
              ((n : ℝ) + 1) * (2 * δ_err) ^ 2 * (ω_cb * (2 * R) ^ n))) := by
        have hstep := mul_le_mul_of_nonneg_left hcomb
          (div_nonneg (by positivity : (0 : ℝ) ≤ C * (2 : ℝ) ^ n) hfac_pos.le)
        have hLHS_eq : C * (2 : ℝ) ^ n / ((δ_V / 2) ^ 2 * ω_n * (1 / 40 : ℝ) ^ n) *
            ((δ_V / 2) ^ 2 * ω_n * (1 / 40 : ℝ) ^ n * ∑ p ∈ F_N, (tenScale p.1) ^ n) =
            C * (2 : ℝ) ^ n * ∑ p ∈ F_N, (tenScale p.1) ^ n := by
          field_simp [hfac_pos.ne']
        rw [hLHS_eq, hmul_id] at hstep
        exact hstep
      refine hdiv.trans ?_
      have hR_pow : R ^ n = (5 / 2 : ℝ) ^ n * r₀ ^ n := by dsimp only [R]; rw [mul_pow]
      have h2R_pow : (2 * R) ^ n = (5 : ℝ) ^ n * r₀ ^ n := by
        have : 2 * R = 5 * r₀ := by dsimp only [R]; ring
        rw [this, mul_pow]
      have hC_cancel : C * (3 : ℝ) ^ n * (C⁻¹ * ((1 / 3 : ℝ) * r₀) ^ n) = r₀ ^ n := by
        rw [mul_pow]
        have h3 : (3 : ℝ) ^ n * (1 / 3 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
        have hC_c : C * C⁻¹ = 1 := mul_inv_cancel₀ hC.ne'
        calc C * (3 : ℝ) ^ n * (C⁻¹ * ((1 / 3 : ℝ) ^ n * r₀ ^ n))
            = (C * C⁻¹) * ((3 : ℝ) ^ n * (1 / 3 : ℝ) ^ n) * r₀ ^ n := by ring
          _ = r₀ ^ n := by rw [hC_c, h3]; ring
      rw [hR_pow, h2R_pow]
      set M_max := max ((1004 : ℝ) ^ 2 * 4 * (5 / 2 : ℝ) ^ n) (4 * ω_cb * (5 : ℝ) ^ n)
      have hM1 : (1004 : ℝ) ^ 2 * 4 * (5 / 2 : ℝ) ^ n ≤ M_max := le_max_left _ _
      have hM2 : 4 * ω_cb * (5 : ℝ) ^ n ≤ M_max := le_max_right _ _
      have hRHS_eq : C₁ * (α ^ 2 + (δ_err / δ_V) ^ 2) * (C⁻¹ * ((1 / 3 : ℝ) * r₀) ^ n) =
          K_vol * C_DKS * ((n : ℝ) + 1) * M_max * (α ^ 2 + (δ_err / δ_V) ^ 2) * r₀ ^ n := by
        dsimp only [C₁, M_max]
        calc K_vol * C_DKS * ((n : ℝ) + 1) * C * (3 : ℝ) ^ n * M_max *
              (α ^ 2 + (δ_err / δ_V) ^ 2) * (C⁻¹ * ((1 / 3 : ℝ) * r₀) ^ n)
            = K_vol * C_DKS * ((n : ℝ) + 1) * M_max * (α ^ 2 + (δ_err / δ_V) ^ 2) *
                (C * (3 : ℝ) ^ n * (C⁻¹ * ((1 / 3 : ℝ) * r₀) ^ n)) := by ring
          _ = K_vol * C_DKS * ((n : ℝ) + 1) * M_max * (α ^ 2 + (δ_err / δ_V) ^ 2) * r₀ ^ n := by
              rw [hC_cancel]
      rw [hRHS_eq]
      have hLHS_exp : (K_vol / δ_V ^ 2) * (C_DKS * (((n : ℝ) + 1) * (1004 * α) ^ 2 *
            (2 * δ_V) ^ 2 * ((5 / 2 : ℝ) ^ n * r₀ ^ n) + 3 * ((n : ℝ) + 1) * E_real +
            ((n : ℝ) + 1) * (2 * δ_err) ^ 2 * (ω_cb * ((5 : ℝ) ^ n * r₀ ^ n)))) =
          K_vol * C_DKS * ((n : ℝ) + 1) *
            (((1004 : ℝ) ^ 2 * 4 * (5 / 2 : ℝ) ^ n) * α ^ 2 +
              (4 * ω_cb * (5 : ℝ) ^ n) * (δ_err / δ_V) ^ 2) * r₀ ^ n +
          (C₂ / δ_V ^ 2) * E_real := by
        dsimp only [C₂]; field_simp [hδ_V_pos.ne']; ring
      rw [hLHS_exp]
      have hbrack : ((1004 : ℝ) ^ 2 * 4 * (5 / 2 : ℝ) ^ n) * α ^ 2 +
            (4 * ω_cb * (5 : ℝ) ^ n) * (δ_err / δ_V) ^ 2 ≤
          M_max * (α ^ 2 + (δ_err / δ_V) ^ 2) := by
        have h1 := mul_le_mul_of_nonneg_right hM1 (sq_nonneg α)
        have h2 := mul_le_mul_of_nonneg_right hM2 (sq_nonneg (δ_err / δ_V))
        linarith only [h1, h2]
      have hpre_nn : 0 ≤ K_vol * C_DKS * ((n : ℝ) + 1) := by positivity
      have hr0_nn : 0 ≤ r₀ ^ n := pow_nonneg hr₀_pos.le n
      have hprod := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbrack hpre_nn) hr0_nn
      linarith only [hprod]
    -- Lift real inequality to ENNReal
    have hroot_lo : ENNReal.ofReal (C⁻¹ * ((1 / 3 : ℝ) * r₀) ^ n) ≤ μH[n] (H.cube k₀ x₀) := by
      have hsub_ball : E ∩ Metric.ball x₀ ((1 / 3 : ℝ) * r₀) ⊆ H.cube k₀ x₀ := fun z hz ↦
        H.inter_ball_subset_cube hK_cl k₀ T.root_net ⟨hK_ball hz, hz.2⟩
      have hr_diam : ENNReal.ofReal ((1 / 3 : ℝ) * r₀) ≤ Metric.ediam E :=
        (ENNReal.ofReal_le_ofReal (by linarith only [hr₀_pos])).trans hdiam
      exact (hE.lower_bound hx₀E (by positivity) hr_diam).trans (measure_mono hsub_ball)
    calc μH[n] (⋃ p ∈ F_N, H.cube p.1 p.2)
        ≤ ∑ p ∈ F_N, μH[n] (H.cube p.1 p.2) := measure_biUnion_finset_le F_N _
      _ ≤ ∑ p ∈ F_N, ENNReal.ofReal (C * (2 * tenScale p.1) ^ n) :=
          Finset.sum_le_sum fun p hp ↦
            hausdorffMeasure_cube_upper hE hK_cl hKE (hF_mem p hp).1 hdiam (hF_mem p hp).2.2.1
      _ = ENNReal.ofReal (C * (2 : ℝ) ^ n * ∑ p ∈ F_N, (tenScale p.1) ^ n) := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ by
            positivity [tenScale_pos p.1])]
          refine Finset.sum_congr rfl fun p _ ↦ by rw [mul_pow]; congr 1; ring
      _ ≤ ENNReal.ofReal (C₁ * (α ^ 2 + (δ_err / δ_V) ^ 2) * (C⁻¹ * ((1 / 3 : ℝ) * r₀) ^ n) +
            (C₂ / δ_V ^ 2) * (∫⁻ w in S_car,
              ENNReal.ofReal (Metric.infDist w E * ‖rieszFieldGrad n μ w‖ ^ 2) ∂volume).toReal) :=
          ENNReal.ofReal_le_ofReal hsum_real
      _ = ENNReal.ofReal (C₁ * (α ^ 2 + (δ_err / δ_V) ^ 2)) *
            ENNReal.ofReal (C⁻¹ * ((1 / 3 : ℝ) * r₀) ^ n) +
          ENNReal.ofReal (C₂ / δ_V ^ 2) *
            ∫⁻ w in S_car,
              ENNReal.ofReal (Metric.infDist w E * ‖rieszFieldGrad n μ w‖ ^ 2) ∂volume := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          · exact ENNReal.ofReal_mul (by positivity)
          · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hE_fin.ne]
      _ ≤ ENNReal.ofReal (C₁ * (α ^ 2 + (δ_err / δ_V) ^ 2)) * μH[n] (H.cube k₀ x₀) +
          ENNReal.ofReal (C₂ / δ_V ^ 2) *
            ∫⁻ w in S_car,
              ENNReal.ofReal (Metric.infDist w E * ‖rieszFieldGrad n μ w‖ ^ 2) ∂volume := by
          gcongr
  -- Pass from finite truncation N ≥ k₀ to the full infinite union over all k
  let U_N : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun N ↦
    ⋃ p ∈ (Finset.Icc k₀ (k₀ + N)).biUnion (fun k ↦
      ((H.net k).filter fun q ↦ @Decidable.decide (S_bad k q) (Classical.propDecidable _)).image
        (fun q ↦ (k, q))), H.cube p.1 p.2
  have hmono : Monotone U_N := by
    intro m₁ m₂ hm z hz
    simp only [U_N, mem_iUnion, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
      Finset.mem_filter] at hz ⊢
    rcases hz with ⟨p, ⟨k, ⟨hk1, hk2⟩, q, ⟨hqn, hqb⟩, rfl⟩, hzc⟩
    exact ⟨(k, q), ⟨k, ⟨hk1, by omega⟩, q, ⟨hqn, hqb⟩, rfl⟩, hzc⟩
  have hcov : (⋃ (k : ℕ) (q : EuclideanSpace ℝ (Fin (n + 1))) (_ : S_bad k q), H.cube k q) ⊆
      ⋃ N : ℕ, U_N N := by
    intro z hz
    rcases mem_iUnion.mp hz with ⟨k, hz1⟩
    rcases mem_iUnion.mp hz1 with ⟨q, hz2⟩
    rcases mem_iUnion.mp hz2 with ⟨hSbad, hzc⟩
    have hst := hS_stop k q hSbad
    refine mem_iUnion.mpr ⟨k - k₀, ?_⟩
    simp only [U_N, mem_iUnion, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
      Finset.mem_filter]
    exact ⟨(k, q), ⟨k, ⟨le_of_lt hst.1, by omega⟩, q, ⟨hst.2.1, by simp [hSbad]⟩, rfl⟩, hzc⟩
  calc μH[n] (⋃ (k : ℕ) (q : EuclideanSpace ℝ (Fin (n + 1))) (_ : S_bad k q), H.cube k q)
      ≤ μH[n] (⋃ N : ℕ, U_N N) := measure_mono hcov
    _ = ⨆ N : ℕ, μH[n] (U_N N) := hmono.measure_iUnion
    _ ≤ ENNReal.ofReal (C₁ * (α ^ 2 + (δ_err / δ_V) ^ 2)) * μH[n] (H.cube k₀ x₀) +
        ENNReal.ofReal (C₂ / δ_V ^ 2) *
          ∫⁻ w in S_car,
            ENNReal.ofReal (Metric.infDist w E * ‖rieszFieldGrad n μ w‖ ^ 2) ∂volume :=
        iSup_le fun N ↦ hfinite (k₀ + N) (Nat.le_add_right k₀ N)

/-- Two-sided `Stop_2` measure bound for a `FlatTree`, obtained by applying
`flatTree_oneSide_stop_measure_le` to both `T` (`+ν₀`) and `T.flip` (`-ν₀`). -/
theorem flatTree_stop2_measure_le (n : ℕ) (hn : 1 ≤ n) {C : ℝ} (hC : 0 < C) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {E K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
        {H : NetHierarchy K} {k₀ : ℕ} {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))}
        {θ : SawtoothThresholds n},
        IsADRegularSetWith n C E → IsClosed K → K ⊆ E →
        E ∩ Metric.ball x₀ ((1 / 3 : ℝ) * tenScale k₀) ⊆ K →
        ENNReal.ofReal (2 * tenScale k₀) ≤ Metric.ediam E →
        ∀ (T : FlatTree (E := E) H k₀ x₀ ν₀ θ.ε₂ θ.α),
        FlatTreeTwoSideSlab θ T →
        ∀ (S_bad : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → Prop),
        FlatTreeTwoSideStop θ T S_bad →
        (∫⁻ w in treeCarlesonSet H E T.mem θ.MShell,
          ENNReal.ofReal (Metric.infDist w E *
            ‖rieszFieldGrad n (μH[n].restrict E) w‖ ^ 2) ∂volume < ⊤) →
        μH[n] (⋃ (k : ℕ) (q : EuclideanSpace ℝ (Fin (n + 1))) (_ : S_bad k q), H.cube k q) ≤
          ENNReal.ofReal (C₁ * (θ.α ^ 2 + (θ.δErr / θ.δV) ^ 2)) * μH[n] (H.cube k₀ x₀) +
          ENNReal.ofReal (C₂ / θ.δV ^ 2) *
            ∫⁻ w in treeCarlesonSet H E T.mem θ.MShell,
              ENNReal.ofReal (Metric.infDist w E *
                ‖rieszFieldGrad n (μH[n].restrict E) w‖ ^ 2) ∂volume := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hone⟩ := flatTree_oneSide_stop_measure_le n hn hC
  refine ⟨2 * C₁, 2 * C₂, by positivity, by positivity, ?_⟩
  intro E K H k₀ x₀ ν₀ θ hE hK_cl hKE hK_ball hdiam T hmem_slab S_bad hS_all hE_fin
  obtain ⟨hS_stop, hS_constancy⟩ := hS_all
  let S_pos : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → Prop := fun k q ↦
    S_bad k q ∧ θ.δV < ‖rieszDiff n (μH[n].restrict E) (q + (50 * tenScale k) • ν₀)
      (x₀ + (50 * tenScale k₀) • ν₀)‖
  let S_neg : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → Prop := fun k q ↦
    S_bad k q ∧ θ.δV < ‖rieszDiff n (μH[n].restrict E) (q + (-(50 * tenScale k)) • ν₀)
      (x₀ + (-(50 * tenScale k₀)) • ν₀)‖
  have hpos_stop : FlatTreeOneSideStop θ T S_pos :=
    ⟨fun k q h ↦ hS_stop k q h.1, fun k q h ↦ by
      obtain ⟨ν_q, h1, h2, h3, _, _⟩ := hS_constancy k q h.1
      exact ⟨ν_q, h1, h2, h3, h.2⟩⟩
  have hneg_stop : FlatTreeOneSideStop θ T.flip S_neg :=
    ⟨fun k q h ↦ (T.isStop_flip_iff k q).mpr (hS_stop k q h.1), fun k q h ↦ by
      obtain ⟨ν_q, h1, h2, _, h4, _⟩ := hS_constancy k q h.1
      refine ⟨-ν_q, by rw [norm_neg]; exact h1, by
        simpa [sub_neg_eq_add, neg_add_eq_sub, norm_sub_rev] using h2,
        fun w hw hwin ↦ ?_, by simpa [smul_neg, neg_smul] using h.2⟩
      have hwin' : ⟪w - q, ν_q⟫ ≤ -((10 * θ.εSlab + θ.α) * tenScale k) := by
        rw [inner_neg_right] at hwin; linarith
      simpa [smul_neg, neg_smul] using h4 w hw hwin'⟩
  have hpos_bd := hone hE hK_cl hKE hK_ball hdiam T hmem_slab.toOneSide S_pos hpos_stop hE_fin
  have hneg_bd := hone hE hK_cl hKE hK_ball hdiam T.flip hmem_slab.toFlippedOneSide S_neg
    hneg_stop hE_fin
  have hsub_union :
      (⋃ (k : ℕ) (q : EuclideanSpace ℝ (Fin (n + 1))) (_ : S_bad k q), H.cube k q) ⊆
      (⋃ (k : ℕ) (q : EuclideanSpace ℝ (Fin (n + 1))) (_ : S_pos k q), H.cube k q) ∪
      (⋃ (k : ℕ) (q : EuclideanSpace ℝ (Fin (n + 1))) (_ : S_neg k q), H.cube k q) := by
    intro z hz
    rcases mem_iUnion.mp hz with ⟨k, hz1⟩
    rcases mem_iUnion.mp hz1 with ⟨q, hz2⟩
    rcases mem_iUnion.mp hz2 with ⟨hSbad, hzc⟩
    obtain ⟨_, _, _, _, _, hdisj⟩ := hS_constancy k q hSbad
    rcases hdisj with hp | hn'
    · exact Or.inl (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨⟨hSbad, hp⟩, hzc⟩⟩⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨⟨hSbad, hn'⟩, hzc⟩⟩⟩)
  calc μH[n] (⋃ (k : ℕ) (q : EuclideanSpace ℝ (Fin (n + 1))) (_ : S_bad k q), H.cube k q)
      ≤ μH[n] (⋃ (k : ℕ) (q : EuclideanSpace ℝ (Fin (n + 1))) (_ : S_pos k q), H.cube k q) +
        μH[n] (⋃ (k : ℕ) (q : EuclideanSpace ℝ (Fin (n + 1))) (_ : S_neg k q), H.cube k q) :=
        (measure_mono hsub_union).trans (measure_union_le _ _)
    _ ≤ (ENNReal.ofReal (C₁ * (θ.α ^ 2 + (θ.δErr / θ.δV) ^ 2)) * μH[n] (H.cube k₀ x₀) +
          ENNReal.ofReal (C₂ / θ.δV ^ 2) * ∫⁻ w in treeCarlesonSet H E T.mem θ.MShell,
            ENNReal.ofReal (Metric.infDist w E *
              ‖rieszFieldGrad n (μH[n].restrict E) w‖ ^ 2) ∂volume) +
        (ENNReal.ofReal (C₁ * (θ.α ^ 2 + (θ.δErr / θ.δV) ^ 2)) * μH[n] (H.cube k₀ x₀) +
          ENNReal.ofReal (C₂ / θ.δV ^ 2) * ∫⁻ w in treeCarlesonSet H E T.mem θ.MShell,
            ENNReal.ofReal (Metric.infDist w E *
              ‖rieszFieldGrad n (μH[n].restrict E) w‖ ^ 2) ∂volume) :=
        add_le_add hpos_bd hneg_bd
    _ = ENNReal.ofReal (2 * C₁ * (θ.α ^ 2 + (θ.δErr / θ.δV) ^ 2)) * μH[n] (H.cube k₀ x₀) +
        ENNReal.ofReal (2 * C₂ / θ.δV ^ 2) *
          ∫⁻ w in treeCarlesonSet H E T.mem θ.MShell,
            ENNReal.ofReal (Metric.infDist w E *
              ‖rieszFieldGrad n (μH[n].restrict E) w‖ ^ 2) ∂volume := by
        have h1 : ENNReal.ofReal (C₁ * (θ.α ^ 2 + (θ.δErr / θ.δV) ^ 2)) +
            ENNReal.ofReal (C₁ * (θ.α ^ 2 + (θ.δErr / θ.δV) ^ 2)) =
            ENNReal.ofReal (2 * C₁ * (θ.α ^ 2 + (θ.δErr / θ.δV) ^ 2)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
        have h2 : ENNReal.ofReal (C₂ / θ.δV ^ 2) + ENNReal.ofReal (C₂ / θ.δV ^ 2) =
            ENNReal.ofReal (2 * C₂ / θ.δV ^ 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
        rw [← h1, ← h2, add_mul, add_mul]
        ac_rfl

end

/-- Non-vacuity witness: admissible sawtooth thresholds exist in every dimension `n`. -/
example (n : ℕ) : Nonempty (SawtoothThresholds n) := by
  let α : ℝ := min (1 / 31100 : ℝ) (1 / (4016 * Real.sqrt (2 * (n : ℝ)) + 1))
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_small : 31100 * α ≤ 1 := by
    have h1 : α ≤ 1 / 31100 := min_le_left _ _
    linarith
  have hα_dim : 1004 * α * Real.sqrt (2 * (n : ℝ)) ≤ 1 / 4 := by
    have h1 : α ≤ 1 / (4016 * Real.sqrt (2 * (n : ℝ)) + 1) := min_le_right _ _
    have hden : 0 < 4016 * Real.sqrt (2 * (n : ℝ)) + 1 := by positivity
    have h2 : α * (4016 * Real.sqrt (2 * (n : ℝ)) + 1) ≤ 1 := (le_div_iff₀ hden).mp h1
    nlinarith
  obtain ⟨M, hM⟩ := exists_dyadicScale_le hα_pos
  exact ⟨⟨0, α, 0, 0, 1, M, le_rfl, by linarith, hα_pos, hα_dim, hα_small, le_rfl,
    by linarith, le_rfl, zero_lt_one, by norm_num, hM⟩⟩

end PaperLib.MeasureTheory
