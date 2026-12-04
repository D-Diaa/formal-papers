module

public import PaperLib.Geometry.ConvexBoundary.ProjectionGraph
public import Mathlib.Geometry.Euclidean.Volume.Measure

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Weighted Power-of-Norm Integrals on Euclidean Spaces and Lipschitz Graphs

This module provides reusable Layer 3 weighted integral estimates for negative powers
`‖x‖ ^ (-β)` with respect to Lebesgue measure on `EuclideanSpace ℝ (Fin n)` and `n`-dimensional
Euclidean Hausdorff measure `μHE[n]` on Lipschitz coordinate graphs in
`EuclideanSpace ℝ (Fin (n + 1))`.

## Overview

1. **Euclidean Hardy–Littlewood rearrangement bound (`0 ≤ β < n`)**:
   Using the layer-cake identity (`MeasureTheory.lintegral_eq_lintegral_meas_lt`), any subset
   `F ⊆ EuclideanSpace ℝ (Fin n)` (with no measurability assumption) satisfies the sharp
   Schwarz-rearrangement bound
   `∫⁻ z in F, (ENNReal.ofReal ‖z‖) ^ (-β) ∂volume ≤ C(n, β) * (volume F) ^ ((n - β) / n)`
   where `C(n, β) = (n / (n - β)) * ω_n ^ (β / n)` and `ω_n = volume.real (Metric.ball 0 1)`.
2. **Coordinate Lipschitz graph map and weighted integral bound (`0 ≤ β < n`)**:
   Given `i : Fin (n + 1)` and `g : EuclideanSpace ℝ (Fin n) → ℝ`, the graph map
   `ConvexBoundary.graphMap n i g z := (coordSplitEquiv n i).symm (WithLp.toLp 2 (g z, z))`
   is injective, satisfies `‖z‖ ≤ ‖graphMap n i g z‖`, is `√(1 + L ^ 2)`-Lipschitz whenever `g`
   is `L`-Lipschitz, and satisfies the two-sided Hausdorff measure bounds
   `volume F ≤ μHE[n] (graphMap n i g '' F) ≤ √(1 + L ^ 2) ^ n * volume F`.
   Applying the layer-cake identity directly to `μHE[n].restrict E` transfers the weighted integral
   on any subset `E ⊆ Set.range (graphMap n i g)` to the horizontal base `graphMap n i g ⁻¹' E`
   without invoking Rademacher's theorem or the area formula, yielding
   `∫⁻ x in E, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] ≤ C(n, L, β) * (μHE[n] E) ^ ((n - β) / n)`.
3. **Exterior ball-complement bound (`n < β`)**:
   Splitting `Set.range (graphMap n i g) \ Metric.ball 0 1` into the unit-cylinder piece
   `‖z‖ < 1` (where `‖x‖ ≥ 1`) and dyadic horizontal annuli `2 ^ k ≤ ‖z‖ < 2 ^ (k + 1)`
   (where `‖x‖ ≥ 2 ^ k`), summing the geometric series yields an explicit finite upper bound
   `ConvexBoundary.exteriorGraphConstant n L β < ⊤` independent of `g`.
4. **Non-vacuity and sharpness witnesses**:
   A flat horizontal line `g = 0` in `EuclideanSpace ℝ (Fin 2)` witnesses non-vacuity for both
   the interior (`β = 1 / 2`) and exterior (`β = 2`) regimes, while the critical exponent `β = n`
   diverges to `⊤` on both the unit ball and the exterior of the unit ball in any dimension
   `1 ≤ n`.

## Main declarations

- `ConvexBoundary.setLIntegral_norm_rpow_le`: sharp Hardy–Littlewood rearrangement bound on
  `EuclideanSpace ℝ (Fin n)` for `0 ≤ β < n`.
- `ConvexBoundary.graphMap`, `ConvexBoundary.graphMap_def`, `ConvexBoundary.graphMap_injective`,
  `ConvexBoundary.norm_le_norm_graphMap`, `ConvexBoundary.lipschitzWith_graphMap`,
  `ConvexBoundary.volume_preimage_le_hausdorffMeasure_graphMap`,
  `ConvexBoundary.hausdorffMeasure_graphMap_image_le`: coordinate graph map API and Hausdorff
  measure bounds.
- `ConvexBoundary.setLIntegral_norm_rpow_le_graphMap_pullback`,
  `ConvexBoundary.setLIntegral_norm_rpow_le_of_subset_range_graphMap`: layer-cake pullback and
  single Lipschitz graph weighted integral bound for `0 ≤ β < n`.
- `ConvexBoundary.exteriorGraphConstant`, `ConvexBoundary.exteriorGraphConstant_def`,
  `ConvexBoundary.exteriorGraphConstant_lt_top`, `ConvexBoundary.exteriorGraphConstant_pos`,
  `ConvexBoundary.setLIntegral_norm_rpow_range_graphMap_sdiff_ball_le`: exterior ball-complement
  weighted integral bound for `n < β`.
- `ConvexBoundary.flatLine_graphMap_weighted_integral_witness`,
  `ConvexBoundary.setLIntegral_norm_rpow_neg_dim_ball_eq_top`,
  `ConvexBoundary.setLIntegral_norm_rpow_neg_dim_range_graphMap_zero_sdiff_ball_eq_top`:
  non-vacuity and critical-exponent sharpness witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace ConvexBoundary

/-! ### Private measure and layer-cake helpers -/

private lemma euclideanHausdorffMeasure_singleton_eq_zero {X : Type*}
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ} (hn : 1 ≤ n) (x : X) :
    μHE[n] ({x} : Set X) = 0 := by
  rcases Measure.euclideanHausdorffMeasure_zero_or_top (show 0 < n by omega) ({x} : Set X) with
    h0 | htop
  · exact h0
  · exfalso
    rw [Measure.euclideanHausdorffMeasure_zero, Measure.hausdorffMeasure_zero_singleton] at htop
    exact ENNReal.one_ne_top htop

private lemma volume_singleton_euclideanSpace_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    volume ({x} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume n]
  exact euclideanHausdorffMeasure_singleton_eq_zero hn x

private lemma ofReal_norm_rpow_ae_eq {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
    {μ : Measure X} (hzero : μ ({0} : Set X) = 0) (β : ℝ) :
    (fun x : X ↦ (ENNReal.ofReal ‖x‖) ^ (-β)) =ᵐ[μ] fun x : X ↦ ENNReal.ofReal (‖x‖ ^ (-β)) := by
  have hne : ∀ᵐ x ∂μ, x ≠ 0 := by
    rw [ae_iff]
    simpa [Set.ofPred_eq_eq_singleton'] using hzero
  filter_upwards [hne] with x hx
  exact ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hx)

private lemma setLIntegral_norm_rpow_eq_layercake {X : Type*} [NormedAddCommGroup X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (hzero : μ ({0} : Set X) = 0)
    (β : ℝ) (E : Set X) :
    ∫⁻ x in E, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μ =
      ∫⁻ t in Ioi (0 : ℝ), μ ({x : X | t < ‖x‖ ^ (-β)} ∩ E) := by
  have hzeroE : (μ.restrict E) ({0} : Set X) = 0 :=
    le_antisymm ((Measure.restrict_le_self _).trans_eq hzero) zero_le
  have hae := ofReal_norm_rpow_ae_eq hzeroE β
  have hnn : 0 ≤ᵐ[μ.restrict E] fun x : X ↦ ‖x‖ ^ (-β) :=
    Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg x) (-β)
  have hmeas : AEMeasurable (fun x : X ↦ ‖x‖ ^ (-β)) (μ.restrict E) :=
    (continuous_norm.measurable.pow_const (-β)).aemeasurable
  rw [lintegral_congr_ae hae, lintegral_eq_lintegral_meas_lt (μ.restrict E) hnn hmeas]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hset : MeasurableSet {x : X | t < ‖x‖ ^ (-β)} :=
    measurableSet_lt measurable_const (continuous_norm.measurable.pow_const (-β))
  exact Measure.restrict_apply hset

private lemma volume_ball_euclideanSpace {n : ℕ} {r : ℝ} (hr : 0 < r) :
    volume (ball (0 : EuclideanSpace ℝ (Fin n)) r) =
      ENNReal.ofReal (r ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  rw [Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin n)) hr,
    finrank_euclideanSpace_fin,
    ENNReal.ofReal_mul (pow_nonneg hr.le n), Measure.real_def,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne]

private lemma setOf_lt_norm_rpow_neg_subset_ball {X : Type*} [NormedAddCommGroup X]
    {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    {x : X | t < ‖x‖ ^ (-β)} ⊆ ball (0 : X) (t ^ (-β⁻¹)) := by
  intro x hx
  have hx' : t < ‖x‖ ^ (-β) := hx
  have hx0 : 0 < ‖x‖ := by
    by_contra h
    have h0 : ‖x‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg x)
    rw [h0, Real.zero_rpow (neg_ne_zero.2 hβ.ne')] at hx'
    exact not_lt_of_ge hx'.le ht
  rw [mem_ball_zero_iff]
  have hpow : t ^ β⁻¹ < (‖x‖ ^ (-β)) ^ β⁻¹ :=
    Real.rpow_lt_rpow ht.le hx' (inv_pos.2 hβ)
  rw [← Real.rpow_mul hx0.le, neg_mul, mul_inv_cancel₀ hβ.ne', Real.rpow_neg_one] at hpow
  have hinv : (‖x‖⁻¹)⁻¹ < (t ^ β⁻¹)⁻¹ :=
    inv_strictAnti₀ (Real.rpow_pos_of_pos ht β⁻¹) hpow
  rwa [inv_inv, ← Real.rpow_neg ht.le] at hinv

/-! ### 1. Euclidean Hardy–Littlewood Rearrangement Bound -/

/-- **Euclidean Hardy–Littlewood rearrangement inequality.** For `0 ≤ β < n` and any subset
`F ⊆ EuclideanSpace ℝ (Fin n)` (with no measurability assumption), the Lebesgue integral of
`‖z‖ ^ (-β)` over `F` is bounded by the integral over the centered ball of the same volume:
`∫⁻ z in F, (ENNReal.ofReal ‖z‖) ^ (-β) ∂volume ≤`
`ENNReal.ofReal ((n / (n - β)) * (volume.real (ball 0 1)) ^ (β / n)) * (volume F) ^ ((n - β) / n)`.
-/
theorem setLIntegral_norm_rpow_le {n : ℕ} {β : ℝ} (hβ₀ : 0 ≤ β) (hβn : β < n)
    (F : Set (EuclideanSpace ℝ (Fin n))) :
    ∫⁻ z in F, (ENNReal.ofReal ‖z‖) ^ (-β) ∂volume ≤
      ENNReal.ofReal ((n / (n - β)) *
        (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (β / n)) *
        (volume F) ^ ((n - β) / n) := by
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt hβ₀ hβn
  have hn : 1 ≤ n := by
    have : 0 < n := by exact_mod_cast hn_pos_real
    omega
  have hnβ_pos : 0 < (n : ℝ) - β := sub_pos.2 hβn
  have hexp_pos : 0 < ((n : ℝ) - β) / (n : ℝ) := div_pos hnβ_pos hn_pos_real
  set ω : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) one_pos).ne'
      measure_ball_lt_top.ne
  -- Case `β = 0`: both sides equal `volume F`.
  rcases eq_or_lt_of_le hβ₀ with rfl | hβ_pos
  · simp only [neg_zero, ENNReal.rpow_zero, lintegral_const, Measure.restrict_apply_univ, one_mul,
      sub_zero, zero_div, Real.rpow_zero, mul_one, div_self hn_pos_real.ne', ENNReal.ofReal_one,
      ENNReal.rpow_one, le_refl]
  -- Case `volume F = 0`: the integral vanishes.
  by_cases hF0 : volume F = 0
  · rw [setLIntegral_measure_zero F _ hF0]
    exact zero_le
  -- Case `volume F = ⊤`: the RHS equals `⊤`.
  by_cases hFtop : volume F = ⊤
  · have hC_pos : 0 < ENNReal.ofReal ((n / (n - β)) * ω ^ (β / n)) :=
      ENNReal.ofReal_pos.2 (mul_pos (div_pos hn_pos_real hnβ_pos) (Real.rpow_pos_of_pos hω_pos _))
    rw [hFtop, ENNReal.top_rpow_of_pos hexp_pos, ENNReal.mul_top hC_pos.ne']
    exact le_top
  -- Main case: `0 < β < n` and `0 < volume F < ⊤`.
  set V : ℝ := (volume F).toReal
  have hV_pos : 0 < V := ENNReal.toReal_pos hF0 hFtop
  have hV_eq : ENNReal.ofReal V = volume F := ENNReal.ofReal_toReal hFtop
  set R : ℝ := (V / ω) ^ ((n : ℝ)⁻¹)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hV_pos hω_pos) _
  have hRn : R ^ (n : ℝ) = V / ω := by
    dsimp [R]
    rw [← Real.rpow_mul (div_pos hV_pos hω_pos).le, inv_mul_cancel₀ hn_pos_real.ne', Real.rpow_one]
  have hV_mul : ω * R ^ (n : ℝ) = V := by
    rw [hRn, mul_div_cancel₀ _ hω_pos.ne']
  set T : ℝ := R ^ (-β)
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hR_pos (-β)
  -- Split the layer-cake integral at the rearrangement threshold `T = R ^ (-β)`.
  rw [setLIntegral_norm_rpow_eq_layercake (volume_singleton_euclideanSpace_eq_zero hn 0) β F]
  have hIoi : Ioi (0 : ℝ) = Ioc (0 : ℝ) T ∪ Ioi T := (Ioc_union_Ioi_eq_Ioi hT_pos.le).symm
  rw [hIoi, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  -- Piece 1: on `(0, T]`, bound the slice measure by `volume F = ENNReal.ofReal V`.
  have hpiece1 :
      ∫⁻ t in Ioc (0 : ℝ) T, volume ({z | t < ‖z‖ ^ (-β)} ∩ F) ≤
        ENNReal.ofReal (ω * R ^ ((n : ℝ) - β)) := by
    calc ∫⁻ t in Ioc (0 : ℝ) T, volume ({z | t < ‖z‖ ^ (-β)} ∩ F)
        ≤ ∫⁻ _ in Ioc (0 : ℝ) T, volume F :=
          setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ measure_mono inter_subset_right
      _ = ENNReal.ofReal V * ENNReal.ofReal T := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, hV_eq]
      _ = ENNReal.ofReal (V * T) := (ENNReal.ofReal_mul hV_pos.le).symm
      _ = ENNReal.ofReal (ω * R ^ ((n : ℝ) - β)) := by
          congr 1
          rw [← hV_mul, mul_assoc]
          congr 1
          dsimp [T]
          rw [← Real.rpow_add hR_pos, sub_eq_add_neg]
  -- Piece 2: on `(T, ∞)`, bound the slice measure by the ball volume `ω * t ^ (-(n / β))`.
  have ha_lt : -((n : ℝ) / β) < -1 := by
    rw [neg_lt_neg_iff, one_lt_div hβ_pos]
    exact hβn
  have hpiece2 :
      ∫⁻ t in Ioi T, volume ({z | t < ‖z‖ ^ (-β)} ∩ F) ≤
        ENNReal.ofReal (ω * (β / (n - β)) * R ^ ((n : ℝ) - β)) := by
    have hball_bound : ∀ t ∈ Ioi T,
        volume ({z : EuclideanSpace ℝ (Fin n) | t < ‖z‖ ^ (-β)} ∩ F) ≤
          ENNReal.ofReal ω * ENNReal.ofReal (t ^ (-((n : ℝ) / β))) := by
      intro t ht
      have ht_pos : 0 < t := hT_pos.trans ht
      have hr_pos : 0 < t ^ (-β⁻¹) := Real.rpow_pos_of_pos ht_pos (-β⁻¹)
      calc volume ({z : EuclideanSpace ℝ (Fin n) | t < ‖z‖ ^ (-β)} ∩ F)
          ≤ volume (ball (0 : EuclideanSpace ℝ (Fin n)) (t ^ (-β⁻¹))) :=
            measure_mono
              (inter_subset_left.trans (setOf_lt_norm_rpow_neg_subset_ball hβ_pos ht_pos))
        _ = ENNReal.ofReal ((t ^ (-β⁻¹)) ^ n * ω) := volume_ball_euclideanSpace hr_pos
        _ = ENNReal.ofReal ω * ENNReal.ofReal (t ^ (-((n : ℝ) / β))) := by
            rw [mul_comm, ENNReal.ofReal_mul hω_pos.le]
            congr 2
            rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le, neg_mul, inv_mul_eq_div]
    have hlint_rpow :
        ∫⁻ t in Ioi T, ENNReal.ofReal (t ^ (-((n : ℝ) / β))) =
          ENNReal.ofReal ((β / (n - β)) * R ^ ((n : ℝ) - β)) := by
      have hint := integrableOn_Ioi_rpow_of_lt ha_lt hT_pos
      have hnn : 0 ≤ᵐ[volume.restrict (Ioi T)] fun t : ℝ ↦ t ^ (-((n : ℝ) / β)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact Real.rpow_nonneg (hT_pos.trans ht).le _
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Ioi_rpow_of_lt ha_lt hT_pos]
      congr 1
      have hexp1 : -((n : ℝ) / β) + 1 = -((n - β) / β) := by
        field_simp [hβ_pos.ne']
        ring
      have hTrpow : T ^ (-((n : ℝ) - β) / β) = R ^ ((n : ℝ) - β) := by
        dsimp [T]
        rw [← Real.rpow_mul hR_pos.le]
        congr 1
        field_simp [hβ_pos.ne']
      rw [hexp1, neg_div_neg_eq, div_div_eq_mul_div, mul_comm, ← neg_div, hTrpow,
        mul_div_right_comm]
    calc ∫⁻ t in Ioi T, volume ({z | t < ‖z‖ ^ (-β)} ∩ F)
        ≤ ∫⁻ t in Ioi T, ENNReal.ofReal ω * ENNReal.ofReal (t ^ (-((n : ℝ) / β))) :=
          setLIntegral_mono' measurableSet_Ioi hball_bound
      _ = ENNReal.ofReal ω * ∫⁻ t in Ioi T, ENNReal.ofReal (t ^ (-((n : ℝ) / β))) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal ω * ENNReal.ofReal ((β / (n - β)) * R ^ ((n : ℝ) - β)) := by
          rw [hlint_rpow]
      _ = ENNReal.ofReal (ω * (β / (n - β)) * R ^ ((n : ℝ) - β)) := by
          rw [← ENNReal.ofReal_mul hω_pos.le, mul_assoc]
  -- Combine both pieces and rewrite in terms of `V = (volume F).toReal`.
  calc (∫⁻ t in Ioc (0 : ℝ) T, volume ({z | t < ‖z‖ ^ (-β)} ∩ F)) +
          ∫⁻ t in Ioi T, volume ({z | t < ‖z‖ ^ (-β)} ∩ F)
      ≤ ENNReal.ofReal (ω * R ^ ((n : ℝ) - β)) +
          ENNReal.ofReal (ω * (β / (n - β)) * R ^ ((n : ℝ) - β)) :=
        add_le_add hpiece1 hpiece2
    _ = ENNReal.ofReal (((n : ℝ) / (n - β)) * ω ^ (β / n) * V ^ (((n : ℝ) - β) / n)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        have hRpow : R ^ ((n : ℝ) - β) = V ^ (((n : ℝ) - β) / n) / ω ^ (((n : ℝ) - β) / n) := by
          dsimp [R]
          rw [← Real.rpow_mul (div_pos hV_pos hω_pos).le, inv_mul_eq_div,
            Real.div_rpow hV_pos.le hω_pos.le]
        have hωpow : ω / ω ^ (((n : ℝ) - β) / n) = ω ^ (β / n) := by
          calc ω / ω ^ (((n : ℝ) - β) / n)
              = ω ^ (1 : ℝ) / ω ^ (((n : ℝ) - β) / n) := by rw [Real.rpow_one]
            _ = ω ^ (1 - ((n : ℝ) - β) / n) := (Real.rpow_sub hω_pos _ _).symm
            _ = ω ^ (β / n) := by
                congr 1
                field_simp [hn_pos_real.ne']
                ring
        have hcoeff : (1 : ℝ) + β / (n - β) = (n : ℝ) / (n - β) := by
          field_simp [hnβ_pos.ne']
          ring
        calc ω * R ^ ((n : ℝ) - β) + ω * (β / (n - β)) * R ^ ((n : ℝ) - β)
            = (1 + β / (n - β)) * (ω * R ^ ((n : ℝ) - β)) := by ring
          _ = ((n : ℝ) / (n - β)) * (ω * (V ^ (((n : ℝ) - β) / n) /
                ω ^ (((n : ℝ) - β) / n))) := by rw [hcoeff, hRpow]
          _ = ((n : ℝ) / (n - β)) * ((ω / ω ^ (((n : ℝ) - β) / n)) *
                V ^ (((n : ℝ) - β) / n)) := by ring
          _ = ((n : ℝ) / (n - β)) * ω ^ (β / n) * V ^ (((n : ℝ) - β) / n) := by
              rw [hωpow, mul_assoc]
    _ = ENNReal.ofReal ((n / (n - β)) * ω ^ (β / n)) * (volume F) ^ (((n : ℝ) - β) / n) := by
        rw [ENNReal.ofReal_mul (by positivity), ← hV_eq, ENNReal.ofReal_rpow_of_pos hV_pos]

/-! ### 2. Coordinate Lipschitz Graph Map and Weighted Integral Bound (`0 ≤ β < n`) -/

/-- The coordinate graph embedding `z ↦ (coordSplitEquiv n i).symm (g z, z)` of a real-valued
function `g : EuclideanSpace ℝ (Fin n) → ℝ` along coordinate `i : Fin (n + 1)`. -/
def graphMap (n : ℕ) (i : Fin (n + 1)) (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
  fun z ↦ (coordSplitEquiv n i).symm (WithLp.toLp 2 (g z, z))

/-- Definitional unfolding of `ConvexBoundary.graphMap`. -/
theorem graphMap_def (n : ℕ) (i : Fin (n + 1)) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    graphMap n i g z = (coordSplitEquiv n i).symm (WithLp.toLp 2 (g z, z)) := by
  rfl

@[simp, grind =]
theorem coordSplitEquiv_graphMap (n : ℕ) (i : Fin (n + 1)) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    coordSplitEquiv n i (graphMap n i g z) = WithLp.toLp 2 (g z, z) := by
  rw [graphMap_def, LinearIsometryEquiv.apply_symm_apply]

@[simp, grind =]
theorem graphMap_apply_same (n : ℕ) (i : Fin (n + 1)) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    graphMap n i g z i = g z := by
  rw [graphMap_def, coordSplitEquiv_symm_apply_same]
  rfl

@[simp, grind =]
theorem graphMap_apply_succAbove (n : ℕ) (i : Fin (n + 1)) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    graphMap n i g z (i.succAbove j) = z j := by
  rw [graphMap_def, coordSplitEquiv_symm_apply_succAbove]
  rfl

/-- Squared Euclidean norm of a coordinate graph point `graphMap n i g z`. -/
theorem graphMap_norm_sq (n : ℕ) (i : Fin (n + 1)) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    ‖graphMap n i g z‖ ^ 2 = (g z) ^ 2 + ‖z‖ ^ 2 := by
  rw [graphMap_def, LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

/-- Membership characterization for the range of `ConvexBoundary.graphMap`. -/
theorem mem_range_graphMap_iff (n : ℕ) (i : Fin (n + 1)) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    x ∈ Set.range (graphMap n i g) ↔ x i = g (coordSplitEquiv n i x).snd := by
  constructor
  · rintro ⟨z, rfl⟩
    simp
  · intro hx
    refine ⟨(coordSplitEquiv n i x).snd, ?_⟩
    rw [graphMap_def, ← hx]
    have hsplit : WithLp.toLp 2 (x i, (coordSplitEquiv n i x).snd) = coordSplitEquiv n i x := by
      apply WithLp.ofLp_injective
      ext
      · exact (coordSplitEquiv_apply_fst n i x).symm
      · rfl
    rw [hsplit, LinearIsometryEquiv.symm_apply_apply]

/-- Every coordinate graph embedding `graphMap n i g` is injective. -/
theorem graphMap_injective (n : ℕ) (i : Fin (n + 1)) (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    Function.Injective (graphMap n i g) := by
  intro z₁ z₂ h
  have h' := congrArg (fun x ↦ (coordSplitEquiv n i x).snd) h
  simpa only [coordSplitEquiv_graphMap, WithLp.toLp_snd] using h'

/-- Every graph point `graphMap n i g z` has Euclidean norm at least `‖z‖`. -/
theorem norm_le_norm_graphMap (n : ℕ) (i : Fin (n + 1)) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    ‖z‖ ≤ ‖graphMap n i g z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg z) (norm_nonneg _), graphMap_norm_sq]
  nlinarith [sq_nonneg (g z)]

/-- The graph of a continuous function `g` is a closed subset of
`EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem isClosed_range_graphMap (n : ℕ) (i : Fin (n + 1)) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) :
    IsClosed (Set.range (graphMap n i g)) := by
  have heq : Set.range (graphMap n i g) =
      {x : EuclideanSpace ℝ (Fin (n + 1)) | x i = g (coordSplitEquiv n i x).snd} := by
    ext x
    exact mem_range_graphMap_iff n i g x
  rw [heq]
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x i) := by
    have hfst : (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x i) =
        fun x ↦ (coordSplitEquiv n i x).fst :=
      funext fun x ↦ (coordSplitEquiv_apply_fst n i x).symm
    rw [hfst]
    exact (WithLp.continuous_fst 2 ℝ _).comp (coordSplitEquiv n i).continuous
  have h2 : Continuous (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ g (coordSplitEquiv n i x).snd) :=
    hg.comp ((WithLp.continuous_snd 2 ℝ _).comp (coordSplitEquiv n i).continuous)
  exact isClosed_eq h1 h2

/-- If `g : EuclideanSpace ℝ (Fin n) → ℝ` is `L`-Lipschitz, then `graphMap n i g` is Lipschitz
with constant `Real.toNNReal √(1 + (L : ℝ) ^ 2)`. -/
theorem lipschitzWith_graphMap (n : ℕ) (i : Fin (n + 1)) {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : LipschitzWith L g) :
    LipschitzWith (Real.toNNReal √(1 + (L : ℝ) ^ 2)) (graphMap n i g) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  have hsqrt_nonneg : 0 ≤ √(1 + (L : ℝ) ^ 2) := Real.sqrt_nonneg _
  rw [Real.coe_toNNReal _ hsqrt_nonneg, dist_eq_norm, dist_eq_norm]
  have hsub : graphMap n i g z₁ - graphMap n i g z₂ =
      (coordSplitEquiv n i).symm (WithLp.toLp 2 (g z₁ - g z₂, z₁ - z₂)) := by
    rw [graphMap_def, graphMap_def, ← map_sub]
    rfl
  rw [hsub, LinearIsometryEquiv.norm_map,
    ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hsqrt_nonneg (norm_nonneg _)),
    WithLp.prod_norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by positivity)]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  have hg_dist : ‖g z₁ - g z₂‖ ≤ (L : ℝ) * ‖z₁ - z₂‖ := by
    simpa [dist_eq_norm] using hg.dist_le_mul z₁ z₂
  have hsq : ‖g z₁ - g z₂‖ ^ 2 ≤ ((L : ℝ) * ‖z₁ - z₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hg_dist 2
  nlinarith

private lemma lipschitzWith_coordSplit_snd (n : ℕ) (i : Fin (n + 1)) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ (coordSplitEquiv n i x).snd) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsub : (coordSplitEquiv n i x).snd - (coordSplitEquiv n i y).snd =
      (coordSplitEquiv n i (x - y)).snd := by
    rw [map_sub]
    rfl
  rw [hsub, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← (coordSplitEquiv n i).norm_map (x - y),
    WithLp.prod_norm_sq_eq_of_L2]
  nlinarith [sq_nonneg ‖(coordSplitEquiv n i (x - y)).fst‖]

/-- **Lower Hausdorff measure bound for a coordinate graph.** Because horizontal projection along
coordinate `i` is `1`-Lipschitz, the Lebesgue volume of any base set `F` is at most the
`n`-dimensional Euclidean Hausdorff measure of its graph image `graphMap n i g '' F`. -/
theorem volume_preimage_le_hausdorffMeasure_graphMap (n : ℕ) (i : Fin (n + 1))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (F : Set (EuclideanSpace ℝ (Fin n))) :
    volume F ≤ μHE[n] (graphMap n i g '' F) := by
  let π : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ (coordSplitEquiv n i x).snd
  have himg : π '' (graphMap n i g '' F) = F := by
    ext z
    simp only [Set.mem_image, π, exists_exists_and_eq_and, coordSplitEquiv_graphMap,
      WithLp.toLp_snd, exists_eq_right]
  calc volume F = μHE[n] F := (EuclideanSpace.euclideanHausdorffMeasure_eq_volume n).symm ▸ rfl
    _ = μHE[n] (π '' (graphMap n i g '' F)) := by rw [himg]
    _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ n * μHE[n] (graphMap n i g '' F) :=
        (lipschitzWith_coordSplit_snd n i).lipschitzOnWith.euclideanHausdorffMeasure_image_le n
    _ = μHE[n] (graphMap n i g '' F) := by simp

/-- For any subset `E ⊆ Set.range (graphMap n i g)`, the Lebesgue volume of its preimage
`graphMap n i g ⁻¹' E` is bounded above by `μHE[n] E`. -/
theorem volume_preimage_graphMap_le (n : ℕ) (i : Fin (n + 1))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hE : E ⊆ Set.range (graphMap n i g)) :
    volume (graphMap n i g ⁻¹' E) ≤ μHE[n] E := by
  have himg : graphMap n i g '' (graphMap n i g ⁻¹' E) = E :=
    Set.image_preimage_eq_iff.2 hE
  simpa only [himg] using
    volume_preimage_le_hausdorffMeasure_graphMap n i g (graphMap n i g ⁻¹' E)

/-- **Upper Hausdorff measure bound for a Lipschitz coordinate graph.** If `g` is `L`-Lipschitz,
then `μHE[n] (graphMap n i g '' F) ≤ ENNReal.ofReal (√(1 + L ^ 2) ^ n) * volume F`. -/
theorem hausdorffMeasure_graphMap_image_le (n : ℕ) (i : Fin (n + 1)) {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : LipschitzWith L g)
    (F : Set (EuclideanSpace ℝ (Fin n))) :
    μHE[n] (graphMap n i g '' F) ≤
      ENNReal.ofReal (√(1 + (L : ℝ) ^ 2) ^ n) * volume F := by
  have hlip := (lipschitzWith_graphMap n i hg).lipschitzOnWith.euclideanHausdorffMeasure_image_le
    (s := F) n
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume n] at hlip
  have hK : ((Real.toNNReal √(1 + (L : ℝ) ^ 2) : ℝ≥0) : ℝ≥0∞) ^ n =
      ENNReal.ofReal (√(1 + (L : ℝ) ^ 2) ^ n) := by
    rw [ENNReal.ofReal_pow (Real.sqrt_nonneg _), ENNReal.ofReal_eq_coe_nnreal (Real.sqrt_nonneg _)]
    congr 2
    ext
    simp [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  rwa [hK] at hlip

/-- **Layer-cake pullback estimate for weighted graph integrals.** For `1 ≤ n`, an `L`-Lipschitz
function `g : EuclideanSpace ℝ (Fin n) → ℝ`, any `β ≥ 0`, and any subset
`E ⊆ Set.range (graphMap n i g)`,
`∫⁻ x in E, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] ≤`
`ENNReal.ofReal (√(1 + L ^ 2) ^ n) * ∫⁻ z in graphMap n i g ⁻¹' E, (ENNReal.ofReal ‖z‖) ^ (-β)`.
-/
theorem setLIntegral_norm_rpow_le_graphMap_pullback {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1))
    {L : ℝ≥0} {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : LipschitzWith L g) {β : ℝ} (hβ : 0 ≤ β)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : E ⊆ Set.range (graphMap n i g)) :
    ∫⁻ x in E, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] ≤
      ENNReal.ofReal (√(1 + (L : ℝ) ^ 2) ^ n) *
        ∫⁻ z in graphMap n i g ⁻¹' E, (ENNReal.ofReal ‖z‖) ^ (-β) ∂volume := by
  set F : Set (EuclideanSpace ℝ (Fin n)) := graphMap n i g ⁻¹' E
  have hFE : graphMap n i g '' F = E := Set.image_preimage_eq_iff.2 hE
  -- Handle `β = 0` directly via `hausdorffMeasure_graphMap_image_le`.
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · simp only [neg_zero, ENNReal.rpow_zero, lintegral_const, Measure.restrict_apply_univ, one_mul]
    rw [← hFE]
    exact hausdorffMeasure_graphMap_image_le n i hg F
  -- For `β > 0`, compare layer-cake superlevel slices point by point.
  rw [setLIntegral_norm_rpow_eq_layercake (euclideanHausdorffMeasure_singleton_eq_zero hn 0) β E,
    setLIntegral_norm_rpow_eq_layercake (volume_singleton_euclideanSpace_eq_zero hn 0) β F,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun t _ ↦ ?_
  have hslice_sub :
      {x : EuclideanSpace ℝ (Fin (n + 1)) | t < ‖x‖ ^ (-β)} ∩ E ⊆
        (graphMap n i g '' ({z : EuclideanSpace ℝ (Fin n) | t < ‖z‖ ^ (-β)} ∩ F)) ∪
          {graphMap n i g 0} := by
    rintro x ⟨hxt, hxE⟩
    obtain ⟨z, rfl⟩ := hE hxE
    by_cases hz : z = 0
    · subst hz
      exact Or.inr rfl
    · refine Or.inl ⟨z, ⟨?_, hxE⟩, rfl⟩
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz
      have hle : ‖graphMap n i g z‖ ^ (-β) ≤ ‖z‖ ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos hz_pos (norm_le_norm_graphMap n i g z) (neg_nonpos.2 hβ)
      exact lt_of_lt_of_le hxt hle
  calc μHE[n] ({x | t < ‖x‖ ^ (-β)} ∩ E)
      ≤ μHE[n] ((graphMap n i g '' ({z | t < ‖z‖ ^ (-β)} ∩ F)) ∪ {graphMap n i g 0}) :=
        measure_mono hslice_sub
    _ ≤ μHE[n] (graphMap n i g '' ({z | t < ‖z‖ ^ (-β)} ∩ F)) + μHE[n] {graphMap n i g 0} :=
        measure_union_le _ _
    _ = μHE[n] (graphMap n i g '' ({z | t < ‖z‖ ^ (-β)} ∩ F)) := by
        rw [euclideanHausdorffMeasure_singleton_eq_zero hn, add_zero]
    _ ≤ ENNReal.ofReal (√(1 + (L : ℝ) ^ 2) ^ n) * volume ({z | t < ‖z‖ ^ (-β)} ∩ F) :=
        hausdorffMeasure_graphMap_image_le n i hg _

/-- **Single Lipschitz graph weighted integral bound (`0 ≤ β < n`).** For any `L`-Lipschitz
function `g : EuclideanSpace ℝ (Fin n) → ℝ`, any `0 ≤ β < n`, and any subset
`E ⊆ Set.range (graphMap n i g)` (with no measurability assumption),
`∫⁻ x in E, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] ≤`
`ENNReal.ofReal (√(1 + L ^ 2) ^ n * (n / (n - β)) * ω_n ^ (β / n)) * (μHE[n] E) ^ ((n - β) / n)`.
-/
theorem setLIntegral_norm_rpow_le_of_subset_range_graphMap {n : ℕ} (i : Fin (n + 1)) {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : LipschitzWith L g) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβn : β < n) {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hE : E ⊆ Set.range (graphMap n i g)) :
    ∫⁻ x in E, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] ≤
      ENNReal.ofReal (√(1 + (L : ℝ) ^ 2) ^ n * (n / (n - β)) *
        (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (β / n)) *
        (μHE[n] E) ^ ((n - β) / n) := by
  have hn : 1 ≤ n := by
    have : 0 < n := by exact_mod_cast (lt_of_le_of_lt hβ₀ hβn : (0 : ℝ) < n)
    omega
  have hexp_nonneg : 0 ≤ ((n : ℝ) - β) / (n : ℝ) :=
    div_nonneg (sub_nonneg.2 hβn.le) (Nat.cast_nonneg n)
  calc ∫⁻ x in E, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n]
      ≤ ENNReal.ofReal (√(1 + (L : ℝ) ^ 2) ^ n) *
          ∫⁻ z in graphMap n i g ⁻¹' E, (ENNReal.ofReal ‖z‖) ^ (-β) ∂volume :=
        setLIntegral_norm_rpow_le_graphMap_pullback hn i hg hβ₀ hE
    _ ≤ ENNReal.ofReal (√(1 + (L : ℝ) ^ 2) ^ n) *
          (ENNReal.ofReal ((n / (n - β)) *
            (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (β / n)) *
            (volume (graphMap n i g ⁻¹' E)) ^ ((n - β) / n)) :=
        mul_le_mul_right (setLIntegral_norm_rpow_le hβ₀ hβn _) _
    _ ≤ ENNReal.ofReal (√(1 + (L : ℝ) ^ 2) ^ n) *
          (ENNReal.ofReal ((n / (n - β)) *
            (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (β / n)) *
            (μHE[n] E) ^ ((n - β) / n)) :=
        mul_le_mul_right
          (mul_le_mul_right
            (ENNReal.rpow_le_rpow (volume_preimage_graphMap_le n i g hE) hexp_nonneg) _) _
    _ = ENNReal.ofReal (√(1 + (L : ℝ) ^ 2) ^ n * (n / (n - β)) *
          (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (β / n)) *
          (μHE[n] E) ^ ((n - β) / n) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg _) n), mul_assoc]

/-! ### 3. Single Lipschitz Graph Exterior Ball-Complement Bound (`n < β`) -/

/-- Explicit finite constant bounding the exterior weighted integral
`∫⁻ x in Set.range (graphMap n i g) \ Metric.ball 0 1, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n]`
for any `L`-Lipschitz graph `g : EuclideanSpace ℝ (Fin n) → ℝ` and any exponent `β > n`. -/
def exteriorGraphConstant (n : ℕ) (L : ℝ≥0) (β : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (√(1 + (L : ℝ) ^ 2) ^ n *
    (1 + (2 : ℝ) ^ n / (1 - (2 : ℝ) ^ ((n : ℝ) - β))) *
    volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))

/-- Definitional unfolding of `ConvexBoundary.exteriorGraphConstant`. -/
theorem exteriorGraphConstant_def (n : ℕ) (L : ℝ≥0) (β : ℝ) :
    exteriorGraphConstant n L β =
      ENNReal.ofReal (√(1 + (L : ℝ) ^ 2) ^ n *
        (1 + (2 : ℝ) ^ n / (1 - (2 : ℝ) ^ ((n : ℝ) - β))) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  rfl

/-- `ConvexBoundary.exteriorGraphConstant n L β` is always finite. -/
theorem exteriorGraphConstant_lt_top (n : ℕ) (L : ℝ≥0) (β : ℝ) :
    exteriorGraphConstant n L β < ⊤ :=
  ENNReal.ofReal_lt_top

/-- Whenever `(n : ℝ) < β`, `ConvexBoundary.exteriorGraphConstant n L β` is strictly positive. -/
theorem exteriorGraphConstant_pos {n : ℕ} (L : ℝ≥0) {β : ℝ} (hβ : (n : ℝ) < β) :
    0 < exteriorGraphConstant n L β := by
  rw [exteriorGraphConstant_def, ENNReal.ofReal_pos]
  have hsqrt : 0 < √(1 + (L : ℝ) ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hr_lt : (2 : ℝ) ^ ((n : ℝ) - β) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.2 hβ)
  have hden : 0 < 1 - (2 : ℝ) ^ ((n : ℝ) - β) := sub_pos.2 hr_lt
  have hω : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) one_pos).ne'
      measure_ball_lt_top.ne
  exact mul_pos (mul_pos (pow_pos hsqrt n) (by positivity)) hω

private lemma exists_dyadic_bracket {r : ℝ} (hr : 1 ≤ r) :
    ∃ k : ℕ, (2 : ℝ) ^ k ≤ r ∧ r < (2 : ℝ) ^ (k + 1) := by
  have hlog_nonneg : 0 ≤ Real.logb 2 r := Real.logb_nonneg one_lt_two hr
  refine ⟨⌊Real.logb 2 r⌋₊, ?_, ?_⟩
  · have hle : (⌊Real.logb 2 r⌋₊ : ℝ) ≤ Real.logb 2 r := Nat.floor_le hlog_nonneg
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle
    rwa [Real.rpow_natCast,
      Real.rpow_logb zero_lt_two (by norm_num) (zero_lt_one.trans_le hr)] at hpow
  · have hlt : Real.logb 2 r < (⌊Real.logb 2 r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hpow := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt
    rwa [Real.rpow_logb zero_lt_two (by norm_num) (zero_lt_one.trans_le hr),
      ← Nat.cast_add_one, Real.rpow_natCast] at hpow

/-- **Single Lipschitz graph exterior ball-complement integral bound (`n < β`).** For any
`L`-Lipschitz function `g : EuclideanSpace ℝ (Fin n) → ℝ` and any exponent `(n : ℝ) < β`,
`∫⁻ x in Set.range (graphMap n i g) \ Metric.ball 0 1, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] ≤`
`exteriorGraphConstant n L β`. -/
theorem setLIntegral_norm_rpow_range_graphMap_sdiff_ball_le {n : ℕ} (i : Fin (n + 1)) {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : LipschitzWith L g) {β : ℝ} (hβ : (n : ℝ) < β) :
    ∫⁻ x in Set.range (graphMap n i g) \ ball 0 1,
        (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] ≤
      exteriorGraphConstant n L β := by
  have hβ_pos : 0 < β := lt_of_le_of_lt (Nat.cast_nonneg n) hβ
  set E : Set (EuclideanSpace ℝ (Fin (n + 1))) := Set.range (graphMap n i g) \ ball 0 1
  set E₀ : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    E ∩ {x | ‖(coordSplitEquiv n i x).snd‖ < 1}
  set A : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun k ↦
    E ∩ {x | (2 : ℝ) ^ k ≤ ‖(coordSplitEquiv n i x).snd‖ ∧
      ‖(coordSplitEquiv n i x).snd‖ < (2 : ℝ) ^ (k + 1)}
  have hE_meas : MeasurableSet E :=
    (isClosed_range_graphMap n i hg.continuous).measurableSet.diff measurableSet_ball
  have hsnd_cont :
      Continuous (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖(coordSplitEquiv n i x).snd‖) :=
    continuous_norm.comp ((WithLp.continuous_snd 2 ℝ _).comp (coordSplitEquiv n i).continuous)
  have hE₀_meas : MeasurableSet E₀ :=
    hE_meas.inter (isOpen_lt hsnd_cont continuous_const).measurableSet
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦
    hE_meas.inter ((isClosed_le continuous_const hsnd_cont).measurableSet.inter
      (isOpen_lt hsnd_cont continuous_const).measurableSet)
  -- Cover `E` by the unit-cylinder piece `E₀` and dyadic annuli `A k`.
  have hcover : E ⊆ E₀ ∪ ⋃ k : ℕ, A k := by
    intro x hx
    by_cases hr : ‖(coordSplitEquiv n i x).snd‖ < 1
    · exact Or.inl ⟨hx, hr⟩
    · obtain ⟨k, hk1, hk2⟩ := exists_dyadic_bracket (not_lt.1 hr)
      exact Or.inr (mem_iUnion.2 ⟨k, hx, hk1, hk2⟩)
  set K : ℝ := √(1 + (L : ℝ) ^ 2) ^ n
  have hK_nonneg : 0 ≤ K := pow_nonneg (Real.sqrt_nonneg _) n
  set ω : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω_nonneg : 0 ≤ ω := ENNReal.toReal_nonneg
  -- Bound piece `E₀`: on `E₀`, `‖x‖ ≥ 1` so `‖x‖ ^ (-β) ≤ 1`, and `E₀ ⊆ graphMap '' ball 0 1`.
  have hE₀_bound : ∫⁻ x in E₀, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] ≤
      ENNReal.ofReal (K * ω) := by
    have hE₀_sub : E₀ ⊆ graphMap n i g '' ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rintro x ⟨⟨hxR, _⟩, hxsnd⟩
      obtain ⟨z, rfl⟩ := hxR
      refine ⟨z, ?_, rfl⟩
      simpa only [mem_ofPred_eq, mem_ball_zero_iff, coordSplitEquiv_graphMap,
        WithLp.toLp_snd] using hxsnd
    calc ∫⁻ x in E₀, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n]
        ≤ ∫⁻ _ in E₀, (1 : ℝ≥0∞) ∂μHE[n] := by
          refine setLIntegral_mono' hE₀_meas fun x hx ↦ ?_
          have h1 : (1 : ℝ) ≤ ‖x‖ := by
            simpa [mem_ball_zero_iff] using hx.1.2
          have h1e : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ‖x‖ := by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal h1
          calc (ENNReal.ofReal ‖x‖) ^ (-β)
              ≤ (ENNReal.ofReal ‖x‖) ^ (0 : ℝ) :=
                ENNReal.rpow_le_rpow_of_exponent_le h1e (neg_nonpos.2 hβ_pos.le)
            _ = 1 := ENNReal.rpow_zero
      _ = μHE[n] E₀ := by simp
      _ ≤ μHE[n] (graphMap n i g '' ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
          measure_mono hE₀_sub
      _ ≤ ENNReal.ofReal K * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
          hausdorffMeasure_graphMap_image_le n i hg _
      _ = ENNReal.ofReal (K * ω) := by
          rw [ENNReal.ofReal_mul hK_nonneg]
          dsimp [ω]
          rw [Measure.real_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  -- Bound each dyadic annulus `A k`.
  set r : ℝ := (2 : ℝ) ^ ((n : ℝ) - β)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
  have hr_lt_one : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.2 hβ)
  have hA_bound : ∀ k : ℕ, ∫⁻ x in A k, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] ≤
      ENNReal.ofReal (K * (2 : ℝ) ^ n * ω) * (ENNReal.ofReal r) ^ k := by
    intro k
    have hA_sub :
        A k ⊆ graphMap n i g '' ball (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ) ^ (k + 1)) := by
      rintro x ⟨⟨hxR, _⟩, _, hxlt⟩
      obtain ⟨z, rfl⟩ := hxR
      refine ⟨z, ?_, rfl⟩
      simpa only [mem_ball_zero_iff, coordSplitEquiv_graphMap, WithLp.toLp_snd] using hxlt
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h2k1_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    have hpt : ∀ x ∈ A k, (ENNReal.ofReal ‖x‖) ^ (-β) ≤ ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-β)) := by
      intro x hx
      obtain ⟨z, rfl⟩ := hx.1.1
      have hzk : (2 : ℝ) ^ k ≤ ‖z‖ := by
        simpa only [coordSplitEquiv_graphMap, WithLp.toLp_snd] using hx.2.1
      have hxk : (2 : ℝ) ^ k ≤ ‖graphMap n i g z‖ := hzk.trans (norm_le_norm_graphMap n i g z)
      rw [ENNReal.ofReal_rpow_of_pos (h2k_pos.trans_le hxk)]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos h2k_pos hxk (neg_nonpos.2 hβ_pos.le))
    have hexp_eq :
        ((2 : ℝ) ^ k) ^ (-β) * (K * (((2 : ℝ) ^ (k + 1)) ^ n * ω)) =
          K * (2 : ℝ) ^ n * ω * r ^ k := by
      have hpow1 : ((2 : ℝ) ^ k) ^ (-β) = ((2 : ℝ) ^ (-β)) ^ k := by
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two, mul_comm,
          Real.rpow_mul zero_le_two, Real.rpow_natCast]
      have hpow2 : ((2 : ℝ) ^ (k + 1)) ^ n = (2 : ℝ) ^ n * ((2 : ℝ) ^ (n : ℝ)) ^ k := by
        rw [pow_succ, mul_pow, mul_comm, Real.rpow_natCast, ← pow_mul, ← pow_mul, mul_comm k n]
      have hrk : r ^ k = ((2 : ℝ) ^ (n : ℝ)) ^ k * ((2 : ℝ) ^ (-β)) ^ k := by
        dsimp [r]
        rw [sub_eq_add_neg, Real.rpow_add zero_lt_two, mul_pow]
      rw [hpow1, hpow2, hrk]
      ring
    calc ∫⁻ x in A k, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n]
        ≤ ∫⁻ _ in A k, ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-β)) ∂μHE[n] :=
          setLIntegral_mono' (hA_meas k) hpt
      _ = ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-β)) * μHE[n] (A k) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-β)) *
            μHE[n] (graphMap n i g '' ball (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ) ^ (k + 1))) :=
          mul_le_mul_right (measure_mono hA_sub) _
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-β)) *
            (ENNReal.ofReal K * volume (ball (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ) ^ (k + 1)))) :=
          mul_le_mul_right (hausdorffMeasure_graphMap_image_le n i hg _) _
      _ = ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-β)) *
            (ENNReal.ofReal K * ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ n * ω)) := by
          rw [volume_ball_euclideanSpace h2k1_pos]
      _ = ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-β) * (K * (((2 : ℝ) ^ (k + 1)) ^ n * ω))) := by
          rw [← ENNReal.ofReal_mul hK_nonneg,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg h2k_pos.le _)]
      _ = ENNReal.ofReal (K * (2 : ℝ) ^ n * ω * r ^ k) := by rw [hexp_eq]
      _ = ENNReal.ofReal (K * (2 : ℝ) ^ n * ω) * (ENNReal.ofReal r) ^ k := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr_pos.le]
  -- Sum the geometric series over `k : ℕ` and combine with `E₀`.
  have hsum : ∑' k : ℕ, ∫⁻ x in A k, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] ≤
      ENNReal.ofReal (K * (2 : ℝ) ^ n / (1 - r) * ω) := by
    calc ∑' k : ℕ, ∫⁻ x in A k, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n]
        ≤ ∑' k : ℕ, ENNReal.ofReal (K * (2 : ℝ) ^ n * ω) * (ENNReal.ofReal r) ^ k :=
          tsum_le_tsum hA_bound
      _ = ENNReal.ofReal (K * (2 : ℝ) ^ n * ω) * ∑' k : ℕ, (ENNReal.ofReal r) ^ k :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (K * (2 : ℝ) ^ n * ω) * (1 - ENNReal.ofReal r)⁻¹ := by
          rw [ENNReal.tsum_geometric]
      _ = ENNReal.ofReal (K * (2 : ℝ) ^ n * ω) * ENNReal.ofReal (1 - r)⁻¹ := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hr_pos.le,
            ← ENNReal.ofReal_inv_of_pos (sub_pos.2 hr_lt_one)]
      _ = ENNReal.ofReal (K * (2 : ℝ) ^ n / (1 - r) * ω) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  calc ∫⁻ x in E, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n]
      ≤ ∫⁻ x in E₀ ∪ ⋃ k : ℕ, A k, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] :=
        lintegral_mono_set hcover
    _ ≤ ∫⁻ x in E₀, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] +
          ∫⁻ x in ⋃ k : ℕ, A k, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] :=
        lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (K * ω) +
          ∑' k : ℕ, ∫⁻ x in A k, (ENNReal.ofReal ‖x‖) ^ (-β) ∂μHE[n] :=
        add_le_add hE₀_bound (lintegral_iUnion_le A _)
    _ ≤ ENNReal.ofReal (K * ω) + ENNReal.ofReal (K * (2 : ℝ) ^ n / (1 - r) * ω) :=
        add_le_add le_rfl hsum
    _ = exteriorGraphConstant n L β := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), exteriorGraphConstant_def]
        congr 1
        dsimp [K, ω, r]
        ring

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

private lemma graphMap_zero_norm_eq (n : ℕ) (i : Fin (n + 1)) (z : EuclideanSpace ℝ (Fin n)) :
    ‖graphMap n i (fun _ ↦ 0) z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), graphMap_norm_sq]
  simp

/-- Positive non-vacuity witness on the flat line `g = 0` in `EuclideanSpace ℝ (Fin 2)`:
for `n = 1`, `i = 0`, and `E := graphMap 1 0 0 '' ball 0 1`, `E` has strictly positive finite
`1`-dimensional Euclidean Hausdorff measure, the interior weighted integral for `β = 1 / 2` is
strictly positive and bounded by `setLIntegral_norm_rpow_le_of_subset_range_graphMap` (hence
finite), and the exterior weighted integral for `β = 2` is strictly positive and bounded by
`exteriorGraphConstant 1 0 2 < ⊤`. -/
theorem flatLine_graphMap_weighted_integral_witness :
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let E : Set (EuclideanSpace ℝ (Fin 2)) := graphMap 1 0 g '' ball 0 1
    E ⊆ Set.range (graphMap 1 0 g) ∧
      0 < μHE[1] E ∧ μHE[1] E < ⊤ ∧
      0 < ∫⁻ x in E, (ENNReal.ofReal ‖x‖) ^ (-(1 / 2 : ℝ)) ∂μHE[1] ∧
      ∫⁻ x in E, (ENNReal.ofReal ‖x‖) ^ (-(1 / 2 : ℝ)) ∂μHE[1] < ⊤ ∧
      0 < ∫⁻ x in Set.range (graphMap 1 0 g) \ ball 0 1,
        (ENNReal.ofReal ‖x‖) ^ (-(2 : ℝ)) ∂μHE[1] ∧
      ∫⁻ x in Set.range (graphMap 1 0 g) \ ball 0 1,
        (ENNReal.ofReal ‖x‖) ^ (-(2 : ℝ)) ∂μHE[1] ≤ exteriorGraphConstant 1 0 2 ∧
      exteriorGraphConstant 1 0 2 < ⊤ := by
  set g : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
  set E : Set (EuclideanSpace ℝ (Fin 2)) := graphMap 1 0 g '' ball 0 1
  have hg : LipschitzWith 0 g := LipschitzWith.const 0
  have hE_sub : E ⊆ Set.range (graphMap 1 0 g) := Set.image_subset_range _ _
  have hball_pos : 0 < volume (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    measure_ball_pos volume 0 one_pos
  have hE_pos : 0 < μHE[1] E :=
    lt_of_lt_of_le hball_pos (volume_preimage_le_hausdorffMeasure_graphMap 1 0 g _)
  have hE_lt_top : μHE[1] E < ⊤ := by
    refine lt_of_le_of_lt (hausdorffMeasure_graphMap_image_le 1 0 hg _) ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hE_int_pos : 0 < ∫⁻ x in E, (ENNReal.ofReal ‖x‖) ^ (-(1 / 2 : ℝ)) ∂μHE[1] := by
    have hE_meas : MeasurableSet E := by
      have heq : E = Set.range (graphMap 1 0 g) ∩ ball 0 1 := by
        ext x
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨⟨z, rfl⟩,
            by rw [mem_ball_zero_iff, graphMap_zero_norm_eq]; exact mem_ball_zero_iff.1 hz⟩
        · rintro ⟨⟨z, rfl⟩, hx⟩
          exact ⟨z,
            by rw [mem_ball_zero_iff, ← graphMap_zero_norm_eq 1 0 z]; exact mem_ball_zero_iff.1 hx,
            rfl⟩
      rw [heq]
      exact (isClosed_range_graphMap 1 0 hg.continuous).measurableSet.inter measurableSet_ball
    have hge1 : μHE[1] E ≤ ∫⁻ x in E, (ENNReal.ofReal ‖x‖) ^ (-(1 / 2 : ℝ)) ∂μHE[1] := by
      calc μHE[1] E = ∫⁻ _ in E, (1 : ℝ≥0∞) ∂μHE[1] := by simp
        _ ≤ ∫⁻ x in E, (ENNReal.ofReal ‖x‖) ^ (-(1 / 2 : ℝ)) ∂μHE[1] := by
            refine setLIntegral_mono' hE_meas fun x hx ↦ ?_
            obtain ⟨z, hz, rfl⟩ := hx
            have hnorm : ‖graphMap 1 0 g z‖ ≤ 1 := by
              rw [graphMap_zero_norm_eq]
              exact (mem_ball_zero_iff.1 hz).le
            have h1e : ENNReal.ofReal ‖graphMap 1 0 g z‖ ≤ 1 := by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal hnorm
            calc (1 : ℝ≥0∞) = (ENNReal.ofReal ‖graphMap 1 0 g z‖) ^ (0 : ℝ) :=
                  ENNReal.rpow_zero.symm
              _ ≤ (ENNReal.ofReal ‖graphMap 1 0 g z‖) ^ (-(1 / 2 : ℝ)) :=
                  ENNReal.rpow_le_rpow_of_exponent_ge h1e (by norm_num)
    exact lt_of_lt_of_le hE_pos hge1
  have hE_int_lt_top : ∫⁻ x in E, (ENNReal.ofReal ‖x‖) ^ (-(1 / 2 : ℝ)) ∂μHE[1] < ⊤ := by
    have hbound := setLIntegral_norm_rpow_le_of_subset_range_graphMap (n := 1) 0 hg
      (β := 1 / 2) (by norm_num) (by norm_num) hE_sub
    refine lt_of_le_of_lt hbound (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hE_lt_top.ne
  have hext_pos :
      0 < ∫⁻ x in Set.range (graphMap 1 0 g) \ ball 0 1,
        (ENNReal.ofReal ‖x‖) ^ (-(2 : ℝ)) ∂μHE[1] := by
    set S : Set (EuclideanSpace ℝ (Fin 1)) := {z | 1 ≤ ‖z‖ ∧ ‖z‖ < 2}
    set T : Set (EuclideanSpace ℝ (Fin 2)) := graphMap 1 0 g '' S
    have hT_sub : T ⊆ Set.range (graphMap 1 0 g) \ ball 0 1 := by
      rintro x ⟨z, hz, rfl⟩
      refine ⟨⟨z, rfl⟩, ?_⟩
      rw [mem_ball_zero_iff, not_lt]
      exact hz.1.trans (norm_le_norm_graphMap 1 0 g z)
    have hT_meas : MeasurableSet T := by
      have heq : T = Set.range (graphMap 1 0 g) ∩ (ball 0 2 \ ball 0 1) := by
        ext x
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨⟨z, rfl⟩, by rw [mem_ball_zero_iff, graphMap_zero_norm_eq]; exact hz.2,
            by rw [mem_ball_zero_iff, graphMap_zero_norm_eq, not_lt]; exact hz.1⟩
        · rintro ⟨⟨z, rfl⟩, hx2, hx1⟩
          rw [mem_ball_zero_iff, graphMap_zero_norm_eq] at hx2 hx1
          exact ⟨z, ⟨not_lt.1 hx1, hx2⟩, rfl⟩
      rw [heq]
      exact (isClosed_range_graphMap 1 0 hg.continuous).measurableSet.inter
        (measurableSet_ball.diff measurableSet_ball)
    have hS_pos : 0 < volume S := by
      set z₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (3 / 2 : ℝ))
      have hsub : ball z₀ (1 / 4) ⊆ S := by
        intro z hz
        rw [mem_ball, dist_eq_norm] at hz
        have hz₀_norm : ‖z₀‖ = 3 / 2 := by
          rw [EuclideanSpace.norm_eq]
          simpa [z₀] using Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)
        refine ⟨?_, ?_⟩
        · have := norm_sub_norm_le z₀ z
          rw [norm_sub_rev] at this
          linarith
        · have := norm_sub_norm_le z z₀
          linarith
      exact lt_of_lt_of_le (measure_ball_pos volume z₀ (by norm_num)) (measure_mono hsub)
    have hT_pos : 0 < μHE[1] T :=
      lt_of_lt_of_le hS_pos (volume_preimage_le_hausdorffMeasure_graphMap 1 0 g S)
    have hlow : ENNReal.ofReal ((2 : ℝ) ^ (-(2 : ℝ))) * μHE[1] T ≤
        ∫⁻ x in Set.range (graphMap 1 0 g) \ ball 0 1,
          (ENNReal.ofReal ‖x‖) ^ (-(2 : ℝ)) ∂μHE[1] := by
      calc ENNReal.ofReal ((2 : ℝ) ^ (-(2 : ℝ))) * μHE[1] T
          = ∫⁻ _ in T, ENNReal.ofReal ((2 : ℝ) ^ (-(2 : ℝ))) ∂μHE[1] :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in T, (ENNReal.ofReal ‖x‖) ^ (-(2 : ℝ)) ∂μHE[1] := by
            refine setLIntegral_mono' hT_meas fun x hx ↦ ?_
            obtain ⟨z, hz, rfl⟩ := hx
            have hpos : 0 < ‖graphMap 1 0 g z‖ := by
              rw [graphMap_zero_norm_eq]
              linarith [hz.1]
            rw [ENNReal.ofReal_rpow_of_pos hpos]
            exact ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow_of_nonpos hpos
                (by rw [graphMap_zero_norm_eq]; exact hz.2.le) (by norm_num))
        _ ≤ ∫⁻ x in Set.range (graphMap 1 0 g) \ ball 0 1,
              (ENNReal.ofReal ‖x‖) ^ (-(2 : ℝ)) ∂μHE[1] :=
            lintegral_mono_set hT_sub
    exact lt_of_lt_of_le
      (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' hT_pos.ne') hlow
  refine ⟨hE_sub, hE_pos, hE_lt_top, hE_int_pos, hE_int_lt_top, hext_pos,
    setLIntegral_norm_rpow_range_graphMap_sdiff_ball_le 0 hg (by norm_num),
    exteriorGraphConstant_lt_top 1 0 2⟩

/-- **Sharpness witness at the critical exponent `β = n` (interior).** For every `1 ≤ n`, the
weighted integral of `‖z‖ ^ (-n)` over the finite-volume unit ball of `EuclideanSpace ℝ (Fin n)`
equals `⊤`, certifying that the hypothesis `β < n` in `setLIntegral_norm_rpow_le` and
`setLIntegral_norm_rpow_le_of_subset_range_graphMap` cannot be weakened to `β ≤ n`. -/
theorem setLIntegral_norm_rpow_neg_dim_ball_eq_top {n : ℕ} (hn : 1 ≤ n) :
    ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        (ENNReal.ofReal ‖z‖) ^ (-(n : ℝ)) ∂volume = ⊤ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  set ω : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) one_pos).ne'
      measure_ball_lt_top.ne
  rw [setLIntegral_norm_rpow_eq_layercake (volume_singleton_euclideanSpace_eq_zero hn 0) (n : ℝ)]
  have hge_Ioi :
      ENNReal.ofReal ω * ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-1 : ℝ)) ≤
        ∫⁻ t in Ioi (0 : ℝ),
          volume ({z : EuclideanSpace ℝ (Fin n) | t < ‖z‖ ^ (-(n : ℝ))} ∩ ball 0 1) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ (lintegral_mono_set (Ioi_subset_Ioi zero_le_one))
    refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
    have ht1 : (1 : ℝ) < t := ht
    have ht_pos : 0 < t := zero_lt_one.trans ht1
    set r : ℝ := t ^ (-(n : ℝ)⁻¹)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos ht_pos _
    have hr_lt1 : r < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg ht1 (neg_neg_of_pos (inv_pos.2 hn_pos))
    have hsub : ball (0 : EuclideanSpace ℝ (Fin n)) r \ {0} ⊆
        {z : EuclideanSpace ℝ (Fin n) | t < ‖z‖ ^ (-(n : ℝ))} ∩ ball 0 1 := by
      rintro z ⟨hzr, hz0⟩
      rw [mem_ball_zero_iff] at hzr
      refine ⟨?_, ?_⟩
      · have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz0
        have hpow : r ^ (-(n : ℝ)) < ‖z‖ ^ (-(n : ℝ)) := by
          have h1 : ‖z‖ ^ (n : ℝ) < r ^ (n : ℝ) := Real.rpow_lt_rpow hz_pos.le hzr hn_pos
          have h2 : (r ^ (n : ℝ))⁻¹ < (‖z‖ ^ (n : ℝ))⁻¹ :=
            inv_strictAnti₀ (Real.rpow_pos_of_pos hz_pos _) h1
          rwa [← Real.rpow_neg hr_pos.le, ← Real.rpow_neg hz_pos.le] at h2
        have hrn : r ^ (-(n : ℝ)) = t := by
          dsimp [r]
          rw [← Real.rpow_mul ht_pos.le, neg_mul_neg, inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]
        rwa [hrn] at hpow
      · rw [mem_ball_zero_iff]
        exact hzr.trans hr_lt1
    have hvol_eq : volume (ball (0 : EuclideanSpace ℝ (Fin n)) r \ {0}) =
        ENNReal.ofReal ω * ENNReal.ofReal (t ^ (-1 : ℝ)) := by
      rw [measure_sdiff_null (volume_singleton_euclideanSpace_eq_zero hn 0),
        volume_ball_euclideanSpace hr_pos, mul_comm, ENNReal.ofReal_mul hω_pos.le]
      congr 2
      dsimp [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le, neg_mul, inv_mul_cancel₀ hn_pos.ne']
    rw [← hvol_eq]
    exact measure_mono hsub
  have hdiv : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-1 : ℝ)) = ⊤ := by
    by_contra hne
    have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioi (1 : ℝ)) := by
      refine ⟨(measurable_id.pow_const (-1 : ℝ)).aestronglyMeasurable, ?_⟩
      have hae : (fun t : ℝ ↦ ‖t ^ (-1 : ℝ)‖ₑ) =ᵐ[volume.restrict (Ioi (1 : ℝ))]
          fun t : ℝ ↦ ENNReal.ofReal (t ^ (-1 : ℝ)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hpos : 0 ≤ t ^ (-1 : ℝ) := Real.rpow_nonneg (zero_lt_one.trans ht).le _
        rw [Real.eNorm_eq_ofReal hpos]
      rw [HasFiniteIntegral, lintegral_congr_ae hae]
      exact lt_top_iff_ne_top.2 hne
    exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := 1) le_rfl hint
  rw [hdiv, ENNReal.mul_top (ENNReal.ofReal_pos.2 hω_pos).ne'] at hge_Ioi
  exact top_unique hge_Ioi

/-- **Sharpness witness at the critical exponent `β = n` (exterior).** For every `1 ≤ n` and
coordinate `i : Fin (n + 1)`, the exterior weighted integral of `‖x‖ ^ (-n)` over the flat
hyperplane `Set.range (graphMap n i 0) \ Metric.ball 0 1` equals `⊤`, certifying that the
hypothesis `(n : ℝ) < β` in `setLIntegral_norm_rpow_range_graphMap_sdiff_ball_le` is sharp. -/
theorem setLIntegral_norm_rpow_neg_dim_range_graphMap_zero_sdiff_ball_eq_top {n : ℕ}
    (hn : 1 ≤ n) (i : Fin (n + 1)) :
    ∫⁻ x in Set.range (graphMap n i (fun _ ↦ 0)) \ ball 0 1,
        (ENNReal.ofReal ‖x‖) ^ (-(n : ℝ)) ∂μHE[n] = ⊤ := by
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ 0
  set ω : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) one_pos).ne'
      measure_ball_lt_top.ne
  have hnorm_eq : ∀ z : EuclideanSpace ℝ (Fin n), ‖graphMap n i g z‖ = ‖z‖ :=
    graphMap_zero_norm_eq n i
  -- Pairwise disjoint dyadic annuli `B k := graphMap '' {2^k ≤ ‖z‖ < 2^(k+1)}` each contribute a
  -- uniform positive constant `c = ω * (1 - 2 ^ (-n))`.
  set S : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
    ball (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ) ^ (k + 1)) \
      ball (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ) ^ k)
  set B : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun k ↦ graphMap n i g '' S k
  have hB_meas : ∀ k : ℕ, MeasurableSet (B k) := by
    intro k
    have heq : B k = Set.range (graphMap n i g) ∩
        (ball 0 ((2 : ℝ) ^ (k + 1)) \ ball 0 ((2 : ℝ) ^ k)) := by
      ext x
      constructor
      · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
        rw [mem_ball_zero_iff] at hz1 hz2
        exact ⟨⟨z, rfl⟩, by rw [mem_ball_zero_iff, hnorm_eq]; exact hz1,
          by rw [mem_ball_zero_iff, hnorm_eq]; exact hz2⟩
      · rintro ⟨⟨z, rfl⟩, hx1, hx2⟩
        rw [mem_ball_zero_iff, hnorm_eq] at hx1 hx2
        exact ⟨z, ⟨mem_ball_zero_iff.2 hx1, by simpa [mem_ball_zero_iff] using hx2⟩, rfl⟩
    rw [heq]
    exact (isClosed_range_graphMap n i continuous_const).measurableSet.inter
      (measurableSet_ball.diff measurableSet_ball)
  have hB_disj : Pairwise (Function.onFun Disjoint B) := by
    intro j k hjk
    refine Set.disjoint_left.2 ?_
    rintro x ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
    have hzz : z₁ = z₂ := graphMap_injective n i g heq.symm
    subst hzz
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ k :=
        pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hlt)
      have h1 : ‖z₁‖ < (2 : ℝ) ^ (j + 1) := mem_ball_zero_iff.1 hz₁.1
      have h2 : ¬ ‖z₁‖ < (2 : ℝ) ^ k := by simpa [mem_ball_zero_iff] using hz₂.2
      exact h2 (h1.trans_le hpow)
    · have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ j :=
        pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hgt)
      have h1 : ‖z₁‖ < (2 : ℝ) ^ (k + 1) := mem_ball_zero_iff.1 hz₂.1
      have h2 : ¬ ‖z₁‖ < (2 : ℝ) ^ j := by simpa [mem_ball_zero_iff] using hz₁.2
      exact h2 (h1.trans_le hpow)
  have hB_sub : (⋃ k : ℕ, B k) ⊆ Set.range (graphMap n i g) \ ball 0 1 := by
    refine iUnion_subset fun k ↦ ?_
    rintro x ⟨z, hz, rfl⟩
    refine ⟨⟨z, rfl⟩, ?_⟩
    rw [mem_ball_zero_iff, hnorm_eq, not_lt]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
    have h2 : (2 : ℝ) ^ k ≤ ‖z‖ := not_lt.1 (by simpa [mem_ball_zero_iff] using hz.2)
    exact h1.trans h2
  set c : ℝ := (1 - (2 : ℝ)⁻¹ ^ n) * ω
  have hc_pos : 0 < c := by
    have hpow_lt : ((2 : ℝ)⁻¹) ^ n < 1 := by
      refine pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    exact mul_pos (sub_pos.2 hpow_lt) hω_pos
  have hterm : ∀ k : ℕ, ENNReal.ofReal c ≤
      ∫⁻ x in B k, (ENNReal.ofReal ‖x‖) ^ (-(n : ℝ)) ∂μHE[n] := by
    intro k
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h2k1_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    have hS_vol :
        volume (S k) = ENNReal.ofReal ((((2 : ℝ) ^ (k + 1)) ^ n - ((2 : ℝ) ^ k) ^ n) * ω) := by
      have hsub : ball (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ) ^ k) ⊆
          ball (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ) ^ (k + 1)) :=
        Metric.ball_subset_ball (pow_le_pow_right₀ one_le_two (Nat.le_succ k))
      rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
        volume_ball_euclideanSpace h2k1_pos, volume_ball_euclideanSpace h2k_pos,
        ← ENNReal.ofReal_sub _ (by positivity)]
      congr 1
      ring
    have hcal : ((2 : ℝ) ^ (k + 1)) ^ (-(n : ℝ)) *
        ((((2 : ℝ) ^ (k + 1)) ^ n - ((2 : ℝ) ^ k) ^ n) * ω) = c := by
      have hne : ((2 : ℝ) ^ (k + 1)) ^ n ≠ 0 := by positivity
      rw [Real.rpow_neg h2k1_pos.le, Real.rpow_natCast]
      have hratio : ((2 : ℝ) ^ k) ^ n / ((2 : ℝ) ^ (k + 1)) ^ n = ((2 : ℝ)⁻¹) ^ n := by
        rw [← div_pow, pow_succ, div_mul_eq_div_div, div_self h2k_pos.ne', one_div]
      calc (((2 : ℝ) ^ (k + 1)) ^ n)⁻¹ * ((((2 : ℝ) ^ (k + 1)) ^ n - ((2 : ℝ) ^ k) ^ n) * ω)
          = (1 - ((2 : ℝ) ^ k) ^ n / ((2 : ℝ) ^ (k + 1)) ^ n) * ω := by
            field_simp [hne]
        _ = c := by rw [hratio]
    calc ENNReal.ofReal c
        = ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ (-(n : ℝ))) * volume (S k) := by
          rw [hS_vol, ← ENNReal.ofReal_mul (Real.rpow_nonneg h2k1_pos.le _), hcal]
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ (-(n : ℝ))) * μHE[n] (B k) :=
          mul_le_mul_right (volume_preimage_le_hausdorffMeasure_graphMap n i g (S k)) _
      _ = ∫⁻ _ in B k, ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ (-(n : ℝ))) ∂μHE[n] :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in B k, (ENNReal.ofReal ‖x‖) ^ (-(n : ℝ)) ∂μHE[n] := by
          refine setLIntegral_mono' (hB_meas k) fun x hx ↦ ?_
          obtain ⟨z, hz, rfl⟩ := hx
          have hz_ge : (2 : ℝ) ^ k ≤ ‖z‖ := not_lt.1 (by simpa [mem_ball_zero_iff] using hz.2)
          have hz_lt : ‖z‖ < (2 : ℝ) ^ (k + 1) := mem_ball_zero_iff.1 hz.1
          have hx_pos : 0 < ‖graphMap n i g z‖ := by
            rw [hnorm_eq]
            exact h2k_pos.trans_le hz_ge
          rw [ENNReal.ofReal_rpow_of_pos hx_pos]
          exact ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow_of_nonpos hx_pos (by rw [hnorm_eq]; exact hz_lt.le)
              (neg_nonpos.2 (Nat.cast_nonneg n)))
  have hsum_top : ∑' _ : ℕ, ENNReal.ofReal c = ⊤ :=
    ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.2 hc_pos).ne'
  refine top_unique ?_
  calc ⊤ = ∑' _ : ℕ, ENNReal.ofReal c := hsum_top.symm
    _ ≤ ∑' k : ℕ, ∫⁻ x in B k, (ENNReal.ofReal ‖x‖) ^ (-(n : ℝ)) ∂μHE[n] :=
        tsum_le_tsum hterm
    _ = ∫⁻ x in ⋃ k : ℕ, B k, (ENNReal.ofReal ‖x‖) ^ (-(n : ℝ)) ∂μHE[n] :=
        (lintegral_iUnion hB_meas hB_disj _).symm
    _ ≤ ∫⁻ x in Set.range (graphMap n i g) \ ball 0 1,
          (ENNReal.ofReal ‖x‖) ^ (-(n : ℝ)) ∂μHE[n] :=
        lintegral_mono_set hB_sub

end ConvexBoundary
