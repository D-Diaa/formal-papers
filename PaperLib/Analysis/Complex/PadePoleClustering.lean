/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Polynomial.ZeroClustering
public import PaperLib.NumericalAnalysis.Approximation.PadeToeplitz
public import PaperLib.RingTheory.PowerSeries.NaturalBoundary
public import Mathlib.Analysis.Meromorphic.Divisor

import PaperLib.Analysis.Complex.MeromorphicDecomposition
import PaperLib.Analysis.Complex.MeromorphicRescaling
import PaperLib.Analysis.Complex.PadeDeterminantLower
import PaperLib.Analysis.Polynomial.ErdosTuran.Discrepancy
import PaperLib.Analysis.Polynomial.ExteriorCoercivity
import PaperLib.NumericalAnalysis.Approximation.PadeDeterminant
import PaperLib.NumericalAnalysis.Approximation.PadeRational
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Polynomial.L1Norm
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Edrei's Padé Pole-Clustering Theorem

This module completes the unconditional proof of Edrei's Padé pole-clustering theorem under
standard Lean axioms:

1. **Subexponential `l¹` and leading-coefficient criterion**
   (`PaperLib.PowerSeries.clustersUniformlyAt_of_l1Norm_subexp_one`): any polynomial sequence `P l`
   of strictly increasing degree `m l ≥ 1` with constant nonzero `coeff 0`, subexponential
   `l¹`-norm growth relative to `((1 + ε) ^ (n + 1) / (1 - 1 / (l + 2))) ^ (m l)`, and matching
   leading coefficient lower bound satisfies
   `Real.log (P l).erdosTuranRatio / (P l).natDegree → 0`, hence
   `Polynomial.ClustersUniformlyAt P 1` by the Rosenbloom--Jensen annulus bound and the
   Soundararajan--Erdős--Turán sector discrepancy bound.
2. **Normalized Edrei clustering** (`PaperLib.PowerSeries.edrei_pade_pole_clustering_unit`): when
   `0 < g.radius`, `g.coeff 0 ≠ 0`, `g` admits a meromorphic witness with at most `n` poles on every
   `Metric.ball 0 r` (`0 < r < 1`), and `g` admits no such witness on `Metric.ball 0 R` (`1 < R`),
   the Baker `[m l / n]`-Padé numerators along the sequence from
   `PaperLib.PowerSeries.exists_strictMono_norm_det_padeAMatrix_pair_ge` satisfy the subexponential
   `l¹` and leading-coefficient bounds, hence cluster uniformly on the unit circle.
3. **General Edrei clustering** (`PaperLib.PowerSeries.edrei_pade_pole_clustering_proved`):
   rescaling by a threshold radius `σ > 0` separating `r < σ` (with `≤ n`-pole meromorphic
   witnesses) from `R > σ` (with none) and factoring out any zero at the origin yields the full
   pole-clustering theorem around the circle of radius `σ`.

## Main results

* `PaperLib.PowerSeries.clustersUniformlyAt_of_l1Norm_subexp_one`
* `PaperLib.PowerSeries.edrei_pade_pole_clustering_unit`
* `PaperLib.PowerSeries.edrei_pade_pole_clustering_proved`

## References

* A. Edrei, *Angular distribution of the zeros of Padé polynomials*, J. Approx. Theory **24**
  (1978), no. 3, 251–265.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal Polynomial PowerSeries
open PowerSeries

namespace PaperLib.PowerSeries

open PaperLib

private lemma log_add_div_lt_of_large {m : ℕ} {n : ℕ} {δ : ℝ} (hm : 1 ≤ m) (hδ : 0 < δ)
    (hm_large : (8 * Real.sqrt ((n : ℝ) + 2) / δ) ^ 2 < (m : ℝ)) :
    Real.log ((m : ℝ) + n + 1) / (m : ℝ) < δ / 4 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hsum_pos : 0 < (m : ℝ) + n + 1 := by positivity
  have hsqrt_sum_pos : 0 < Real.sqrt ((m : ℝ) + n + 1) := Real.sqrt_pos.mpr hsum_pos
  have hlog_le : Real.log ((m : ℝ) + n + 1) ≤ 2 * Real.sqrt ((m : ℝ) + n + 1) := by
    have hsq : (m : ℝ) + n + 1 = Real.sqrt ((m : ℝ) + n + 1) ^ 2 :=
      (Real.sq_sqrt hsum_pos.le).symm
    have hlog_sq : Real.log ((m : ℝ) + n + 1) = 2 * Real.log (Real.sqrt ((m : ℝ) + n + 1)) := by
      conv_lhs => rw [hsq]
      rw [Real.log_pow]; norm_num
    have h1 := Real.log_le_sub_one_of_pos hsqrt_sum_pos
    linarith
  have hsum_le : (m : ℝ) + n + 1 ≤ ((n : ℝ) + 2) * (m : ℝ) := by
    have hn1_nn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    nlinarith
  have hsqrt_le : Real.sqrt ((m : ℝ) + n + 1) ≤ Real.sqrt ((n : ℝ) + 2) * Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_mul hn2_pos.le]
    exact Real.sqrt_le_sqrt hsum_le
  have hsqrt_m_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsqrt_m_gt : 8 * Real.sqrt ((n : ℝ) + 2) / δ < Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 * Real.sqrt ((n : ℝ) + 2) / δ)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hm_large
  have hmul_lt : 8 * Real.sqrt ((n : ℝ) + 2) < δ * Real.sqrt (m : ℝ) :=
    (div_lt_iff₀ hδ).mp hsqrt_m_gt |>.trans_eq (mul_comm _ _)
  have hdiv_le : Real.log ((m : ℝ) + n + 1) / (m : ℝ) ≤
      2 * Real.sqrt ((n : ℝ) + 2) / Real.sqrt (m : ℝ) := by
    rw [div_le_div_iff₀ hm_pos hsqrt_m_pos]
    have hsq_m : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    calc
      Real.log ((m : ℝ) + n + 1) * Real.sqrt (m : ℝ)
        ≤ (2 * Real.sqrt ((m : ℝ) + n + 1)) * Real.sqrt (m : ℝ) :=
          mul_le_mul_of_nonneg_right hlog_le hsqrt_m_pos.le
      _ ≤ (2 * (Real.sqrt ((n : ℝ) + 2) * Real.sqrt (m : ℝ))) * Real.sqrt (m : ℝ) := by
          gcongr
      _ = 2 * Real.sqrt ((n : ℝ) + 2) * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by ring
      _ = 2 * Real.sqrt ((n : ℝ) + 2) * (m : ℝ) := by rw [hsq_m]
  refine hdiv_le.trans_lt ?_
  rw [div_lt_div_iff₀ hsqrt_m_pos (by norm_num : (0 : ℝ) < 4)]
  linarith

private lemma tendsto_log_erdosTuranRatio_div_natDegree_zero
    {P : ℕ → ℂ[X]} {m : ℕ → ℕ} {c₀ : ℂ} (hc₀ : c₀ ≠ 0)
    (hm_mono : StrictMono m) (hm_pos : ∀ l, 1 ≤ m l)
    (hdeg : ∀ l, (P l).natDegree = m l) (h0 : ∀ l, (P l).coeff 0 = c₀) (n : ℕ)
    (hl1 : ∀ ε > 0, ∃ C > 0, ∀ l : ℕ,
      (P l).l1Norm ≤ C * ((m l : ℝ) + n + 1) *
        ((1 + ε) ^ (n + 1) / (1 - 1 / ((l : ℝ) + 2))) ^ m l)
    (hlc : ∀ ε > 0, ∃ C > 0, ∀ l : ℕ,
      C * ((1 - 1 / ((l : ℝ) + 2)) / (1 + ε) ^ n) ^ m l ≤ ‖(P l).leadingCoeff‖) :
    Tendsto (fun l ↦ Real.log (P l).erdosTuranRatio / ((P l).natDegree : ℝ)) atTop (𝓝 0) := by
  have hnonneg : ∀ l, 0 ≤ Real.log (P l).erdosTuranRatio / ((P l).natDegree : ℝ) := fun l ↦ by
    refine div_nonneg (Real.log_nonneg (Polynomial.one_le_erdosTuranRatio ?_)) (Nat.cast_nonneg _)
    rw [h0 l]; exact hc₀
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hM_pos : (0 : ℝ) < 3 * (n : ℝ) / 2 + 1 := by positivity
  let ε : ℝ := δ / (4 * (3 * (n : ℝ) / 2 + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨C_u, hCu, hCu_bd⟩ := hl1 ε hε
  obtain ⟨C_l, hCl, hCl_bd⟩ := hlc ε hε
  have hc₀_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc₀
  let K : ℝ := Real.log C_u - (1 / 2 : ℝ) * Real.log (‖c₀‖ * C_l)
  have hm_tend : Tendsto (fun l ↦ (m l : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm_mono.tendsto_atTop
  have hK_ev : ∀ᶠ l in atTop, K / (m l : ℝ) < δ / 4 :=
    (tendsto_const_nhds.div_atTop hm_tend).eventually (gt_mem_nhds (by positivity : 0 < δ / 4))
  have hlogm_ev : ∀ᶠ l in atTop, Real.log ((m l : ℝ) + n + 1) / (m l : ℝ) < δ / 4 := by
    filter_upwards [hm_tend.eventually_gt_atTop ((8 * Real.sqrt ((n : ℝ) + 2) / δ) ^ 2)] with
      l hl
    exact log_add_div_lt_of_large (hm_pos l) hδ hl
  have hη_tend : Tendsto (fun l : ℕ ↦ (1 : ℝ) - 1 / ((l : ℝ) + 2)) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun l : ℕ ↦ (1 : ℝ) / ((l : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub hdiv
  have hlogη_tend :
      Tendsto (fun l : ℕ ↦ -(3 / 2 : ℝ) * Real.log (1 - 1 / ((l : ℝ) + 2))) atTop (𝓝 0) := by
    have hcont : ContinuousAt Real.log 1 := Real.continuousAt_log one_ne_zero
    have hlog1 : Tendsto (fun l : ℕ ↦ Real.log (1 - 1 / ((l : ℝ) + 2))) atTop (𝓝 (Real.log 1)) :=
      hcont.tendsto.comp hη_tend
    rw [Real.log_one] at hlog1
    simpa using hlog1.const_mul (-(3 / 2 : ℝ))
  have hη_ev : ∀ᶠ l : ℕ in atTop, -(3 / 2 : ℝ) * Real.log (1 - 1 / ((l : ℝ) + 2)) < δ / 4 :=
    hlogη_tend.eventually (gt_mem_nhds (by positivity : 0 < δ / 4))
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hK_ev.and (hlogm_ev.and hη_ev))
  refine ⟨L, fun l hl ↦ ?_⟩
  obtain ⟨hK_l, hlogm_l, hη_l⟩ := hL l hl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg l)]
  let η : ℝ := 1 - 1 / ((l : ℝ) + 2)
  have hη_pos : 0 < η := by
    have hle : 1 / ((l : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) l])
    dsimp [η]; linarith
  have h1ε_pos : 0 < 1 + ε := by linarith
  have hden_pos : 0 < ‖c₀‖ * C_l * (η / (1 + ε) ^ n) ^ m l := by positivity
  have hsqrt_den :
      Real.sqrt (‖c₀‖ * C_l * (η / (1 + ε) ^ n) ^ m l) ≤
        Real.sqrt (‖(P l).coeff 0‖ * ‖(P l).leadingCoeff‖) := by
    rw [h0 l]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hCl_bd l) hc₀_pos.le
  have hratio_pos : 0 < (P l).erdosTuranRatio :=
    lt_of_lt_of_le zero_lt_one (Polynomial.one_le_erdosTuranRatio (h0 l ▸ hc₀))
  have hratio_le :
      (P l).erdosTuranRatio ≤
        (C_u * ((m l : ℝ) + n + 1) * ((1 + ε) ^ (n + 1) / η) ^ m l) /
          Real.sqrt (‖c₀‖ * C_l * (η / (1 + ε) ^ n) ^ m l) := by
    rw [Polynomial.erdosTuranRatio_def]
    exact div_le_div₀ (by positivity) (hCu_bd l) (Real.sqrt_pos.mpr hden_pos) hsqrt_den
  have hlog_ratio :
      Real.log (P l).erdosTuranRatio ≤
        Real.log (C_u * ((m l : ℝ) + n + 1) * ((1 + ε) ^ (n + 1) / η) ^ m l) -
          Real.log (Real.sqrt (‖c₀‖ * C_l * (η / (1 + ε) ^ n) ^ m l)) := by
    rw [← Real.log_div (by positivity) (Real.sqrt_pos.mpr hden_pos).ne']
    exact Real.log_le_log hratio_pos hratio_le
  have hlog_num :
      Real.log (C_u * ((m l : ℝ) + n + 1) * ((1 + ε) ^ (n + 1) / η) ^ m l) =
        Real.log C_u + Real.log ((m l : ℝ) + n + 1) +
          (m l : ℝ) * (((n : ℝ) + 1) * Real.log (1 + ε) - Real.log η) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul hCu.ne' (by positivity), Real.log_pow,
      Real.log_div (pow_pos h1ε_pos _).ne' hη_pos.ne', Real.log_pow]
    push_cast; ring
  have hlog_sqrt :
      Real.log (Real.sqrt (‖c₀‖ * C_l * (η / (1 + ε) ^ n) ^ m l)) =
        (1 / 2 : ℝ) * (Real.log (‖c₀‖ * C_l) +
          (m l : ℝ) * (Real.log η - (n : ℝ) * Real.log (1 + ε))) := by
    have hsq_eq :
        Real.log (‖c₀‖ * C_l * (η / (1 + ε) ^ n) ^ m l) =
          2 * Real.log (Real.sqrt (‖c₀‖ * C_l * (η / (1 + ε) ^ n) ^ m l)) := by
      conv_lhs => rw [← Real.sq_sqrt hden_pos.le]
      rw [Real.log_pow]; norm_num
    have hlog_inner :
        Real.log (‖c₀‖ * C_l * (η / (1 + ε) ^ n) ^ m l) =
          Real.log (‖c₀‖ * C_l) + (m l : ℝ) * (Real.log η - (n : ℝ) * Real.log (1 + ε)) := by
      rw [Real.log_mul (mul_pos hc₀_pos hCl).ne' (by positivity), Real.log_pow,
        Real.log_div hη_pos.ne' (pow_pos h1ε_pos n).ne', Real.log_pow]
    linarith
  have hlog_tot :
      Real.log (P l).erdosTuranRatio ≤
        K + Real.log ((m l : ℝ) + n + 1) +
          (m l : ℝ) * ((3 * (n : ℝ) / 2 + 1) * Real.log (1 + ε) - (3 / 2 : ℝ) * Real.log η) := by
    calc
      Real.log (P l).erdosTuranRatio
        ≤ Real.log (C_u * ((m l : ℝ) + n + 1) * ((1 + ε) ^ (n + 1) / η) ^ m l) -
            Real.log (Real.sqrt (‖c₀‖ * C_l * (η / (1 + ε) ^ n) ^ m l)) := hlog_ratio
      _ = K + Real.log ((m l : ℝ) + n + 1) +
            (m l : ℝ) * ((3 * (n : ℝ) / 2 + 1) * Real.log (1 + ε) -
              (3 / 2 : ℝ) * Real.log η) := by
          rw [hlog_num, hlog_sqrt]; dsimp [K]; ring
  have hm_pos_r : (0 : ℝ) < m l := Nat.cast_pos.mpr (hm_pos l)
  have hdiv_tot :
      Real.log (P l).erdosTuranRatio / ((P l).natDegree : ℝ) ≤
        K / (m l : ℝ) + Real.log ((m l : ℝ) + n + 1) / (m l : ℝ) +
          (3 * (n : ℝ) / 2 + 1) * Real.log (1 + ε) + (-(3 / 2 : ℝ) * Real.log η) := by
    rw [hdeg l]
    refine (div_le_div_of_nonneg_right hlog_tot hm_pos_r.le).trans_eq ?_
    field_simp [hm_pos_r.ne']; ring
  have hlog_eps : (3 * (n : ℝ) / 2 + 1) * Real.log (1 + ε) ≤ δ / 4 := by
    have h1 := Real.log_le_sub_one_of_pos h1ε_pos
    have h2 : (3 * (n : ℝ) / 2 + 1) * ε = δ / 4 := by
      dsimp [ε]; field_simp [hM_pos.ne']
    calc
      (3 * (n : ℝ) / 2 + 1) * Real.log (1 + ε)
        ≤ (3 * (n : ℝ) / 2 + 1) * ((1 + ε) - 1) := mul_le_mul_of_nonneg_left h1 hM_pos.le
      _ = δ / 4 := by simpa using h2
  linarith

/-- **Subexponential `l¹` and leading-coefficient clustering criterion**: a sequence of polynomials
`P l` of strictly increasing degree `m l ≥ 1` with constant nonzero `coeff 0`, subexponential `l¹`
upper bound `hl1`, and matching leading-coefficient lower bound `hlc` satisfies
`Polynomial.ClustersUniformlyAt P 1`. -/
theorem clustersUniformlyAt_of_l1Norm_subexp_one
    {P : ℕ → ℂ[X]} {m : ℕ → ℕ} {c₀ : ℂ} (hc₀ : c₀ ≠ 0)
    (hm_mono : StrictMono m) (hm_pos : ∀ l, 1 ≤ m l)
    (hdeg : ∀ l, (P l).natDegree = m l) (h0 : ∀ l, (P l).coeff 0 = c₀) (n : ℕ)
    (hl1 : ∀ ε > 0, ∃ C > 0, ∀ l : ℕ,
      (P l).l1Norm ≤ C * ((m l : ℝ) + n + 1) *
        ((1 + ε) ^ (n + 1) / (1 - 1 / ((l : ℝ) + 2))) ^ m l)
    (hlc : ∀ ε > 0, ∃ C > 0, ∀ l : ℕ,
      C * ((1 - 1 / ((l : ℝ) + 2)) / (1 + ε) ^ n) ^ m l ≤ ‖(P l).leadingCoeff‖) :
    Polynomial.ClustersUniformlyAt P 1 := by
  have htend_log :
      Tendsto (fun l ↦ Real.log (P l).erdosTuranRatio / ((P l).natDegree : ℝ)) atTop (𝓝 0) :=
    tendsto_log_erdosTuranRatio_div_natDegree_zero hc₀ hm_mono hm_pos hdeg h0 n hl1 hlc
  rw [Polynomial.clustersUniformlyAt_iff]
  refine ⟨fun ρ hρ ↦ ?_, fun θ φ hθ hθφ hφ ↦ ?_⟩
  · let ρ' : ℝ := min ρ 1
    have hρ'0 : 0 < ρ' := lt_min hρ zero_lt_one
    have hρ'1 : ρ' ≤ 1 := min_le_right ρ 1
    have hlow_tend :
        Tendsto (fun l ↦ 1 - (3 / ρ') * (Real.log (P l).erdosTuranRatio / ((P l).natDegree : ℝ)))
          atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (htend_log.const_mul (3 / ρ'))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_tend tendsto_const_nhds (fun l ↦ ?_)
      (fun l ↦ ?_)
    · have hprob : IsProbabilityMeasure (P l).zeroCountingMeasure :=
        Polynomial.isProbabilityMeasure_zeroCountingMeasure (hdeg l ▸ hm_pos l)
      have hmono :
          (P l).zeroCountingMeasure.real (Complex.circleAnnulus 1 ρ') ≤
            (P l).zeroCountingMeasure.real (Complex.circleAnnulus 1 ρ) :=
        MeasureTheory.measureReal_mono (Complex.circleAnnulus_mono zero_le_one (min_le_left ρ 1))
      have hrj := Polynomial.one_sub_zeroCountingMeasure_circleAnnulus_le (h0 l ▸ hc₀)
        (hdeg l ▸ hm_pos l) hρ'0 hρ'1
      have heq : 3 * Real.log (P l).erdosTuranRatio / (ρ' * (P l).natDegree) =
          (3 / ρ') * (Real.log (P l).erdosTuranRatio / ((P l).natDegree : ℝ)) := by
        ring
      linarith
    · have hprob : IsProbabilityMeasure (P l).zeroCountingMeasure :=
        Polynomial.isProbabilityMeasure_zeroCountingMeasure (hdeg l ▸ hm_pos l)
      exact MeasureTheory.measureReal_le_one
  · have hsqrt_tend :
        Tendsto (fun l ↦ (4 / Real.sqrt Real.pi) *
          Real.sqrt (Real.log (P l).erdosTuranRatio / ((P l).natDegree : ℝ))) atTop (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.continuousAt.tendsto.comp htend_log).const_mul
        (4 / Real.sqrt Real.pi))
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt_tend
      (fun _ ↦ dist_nonneg) (fun l ↦ ?_)
    rw [Real.dist_eq, abs_sub_comm]
    have hsec := Polynomial.abs_sector_sub_zeroCountingMeasure_le (h0 l ▸ hc₀)
      (hdeg l ▸ hm_pos l) hθ hθφ hφ.le
    have hH2 : 2 ≤ (P l).erdosTuranHeight :=
      Polynomial.two_le_erdosTuranHeight (h0 l ▸ hc₀) (hdeg l ▸ hm_pos l)
    have hlog_le : Real.log (P l).erdosTuranHeight ≤ Real.log (P l).erdosTuranRatio :=
      Real.log_le_log (by linarith) (Polynomial.erdosTuranHeight_le_erdosTuranRatio (P l))
    have hdeg_nn : (0 : ℝ) ≤ (P l).natDegree := Nat.cast_nonneg _
    exact hsec.trans (by gcongr)

private lemma coeff_mul_eq_zero_of_lt' {R : Type*} [CommRing R] {N : ℕ} (h g : R⟦X⟧)
    (hg : ∀ k < N, g.coeff k = 0) {k : ℕ} (hk : k < N) : (h * g).coeff k = 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mem_range] at hx
  rw [hg (k - x) (by omega), mul_zero]

private lemma norm_coeff_poly_mul_le_pow' {R : Type*} [NormedCommRing R] (P : R[X]) {f : R⟦X⟧}
    {C β : ℝ} (hC : 0 ≤ C) (hβ : 1 ≤ β) (hf : ∀ k, ‖f.coeff k‖ ≤ C * β ^ k) (j : ℕ) :
    ‖((P : R⟦X⟧) * f).coeff j‖ ≤ (P.l1Norm * C) * β ^ j := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [Polynomial.coeff_coe]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range (j + 1),
      ‖P.coeff k * f.coeff (j - k)‖ ≤ ‖P.coeff k‖ * (C * β ^ j) := fun k _ ↦
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((hf (j - k)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hβ (Nat.sub_le j k)) hC))
      (norm_nonneg _))
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hsum : (∑ k ∈ Finset.range (j + 1), ‖P.coeff k‖) ≤ P.l1Norm := by
    rw [Polynomial.l1Norm_eq_sum_support, ← Finset.sum_filter_of_ne (p := (· ∈ P.support))
      fun k _ hk ↦ Polynomial.mem_support_iff.mpr (norm_ne_zero_iff.mp hk)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hk ↦ (Finset.mem_filter.mp hk).2)
      fun _ _ _ ↦ norm_nonneg _
  exact (mul_le_mul_of_nonneg_right hsum
    (mul_nonneg hC (pow_nonneg (zero_le_one.trans hβ) j))).trans_eq (by ring)

private lemma pole_clearing_coeff_bound' {g h : ℂ⟦X⟧} {A B : ℂ[X]}
    (hBh_eq : (B : ℂ⟦X⟧) * h = (B : ℂ⟦X⟧) * g - (A : ℂ⟦X⟧))
    (hBh_rad : 1 ≤ ((B : ℂ⟦X⟧) * h).radius) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, ‖((B : ℂ⟦X⟧) * g).coeff j‖ ≤ C * (1 + ε) ^ j := by
  obtain ⟨C₁, hC₁, hbd⟩ := norm_coeff_le_of_radius_ge_one hBh_rad (by linarith : 1 < 1 + ε)
  refine ⟨C₁ + A.l1Norm, add_nonneg hC₁ A.l1Norm_nonneg, fun j ↦ ?_⟩
  have hBg : (B : ℂ⟦X⟧) * g = (B : ℂ⟦X⟧) * h + (A : ℂ⟦X⟧) := by rw [hBh_eq]; ring
  have hA_bd : ‖(A : ℂ⟦X⟧).coeff j‖ ≤ A.l1Norm * (1 + ε) ^ j := by
    rw [Polynomial.coeff_coe]
    exact (A.norm_coeff_le_l1Norm j).trans
      (le_mul_of_one_le_right A.l1Norm_nonneg (one_le_pow₀ (by linarith)))
  rw [hBg, map_add]
  exact (norm_add_le _ _).trans ((add_le_add (hbd j) hA_bd).trans_eq (by ring))

private lemma prod_min_norm_eq_of_le {q n : ℕ} (hqn : q ≤ n) (lam : Fin q → ℂ) :
    (∏ t : Fin (min n q), ‖lam ⟨t, lt_of_lt_of_le t.isLt (min_le_right _ _)⟩‖) =
      ∏ i : Fin q, ‖lam i‖ :=
  Equiv.prod_comp (finCongr (min_eq_right hqn)) (fun i : Fin q ↦ ‖lam i‖)

/-- **Normalized Edrei Padé pole-clustering theorem**: if `g : ℂ⟦X⟧` has `0 < g.radius`,
`g.coeff 0 ≠ 0`, admits a meromorphic witness with at most `n` poles on every `Metric.ball 0 r`
(`0 < r < 1`), and admits no such witness on `Metric.ball 0 R` for any `R > 1`, then there
exists a strictly increasing sequence `m l` and Baker `[m l / n]`-Padé approximants `(P l, Q l)`
of `g` such that `(P l).natDegree → ∞` and `Polynomial.ClustersUniformlyAt P 1`. -/
theorem edrei_pade_pole_clustering_unit (g : ℂ⟦X⟧) (hg_rad : 0 < g.radius)
    (hg0 : g.coeff 0 ≠ 0) {n : ℕ}
    (hm_lt : ∀ r : ℝ, 0 < r → r < 1 →
      ∃ P : ℂ[X], P ≠ 0 ∧ ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball 0 r) ∧
        (∃ r₀ > 0, r₀ ≤ r ∧ ENNReal.ofReal r₀ ≤ g.radius ∧
          ∀ z ∈ Metric.ball 0 r₀, P.eval z * g.evalSeries z = h z) ∧
        (∑ᶠ z ∈ Metric.ball (0 : ℂ) r, (-min (MeromorphicOn.divisor
          (fun w ↦ h w / P.eval w) (Metric.ball 0 r) z) 0).toNat) ≤ n)
    (hm_gt : ∀ R : ℝ, 1 < R →
      ¬ ∃ P : ℂ[X], P ≠ 0 ∧ ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball 0 R) ∧
        (∃ r₀ > 0, r₀ ≤ R ∧ ENNReal.ofReal r₀ ≤ g.radius ∧
          ∀ z ∈ Metric.ball 0 r₀, P.eval z * g.evalSeries z = h z) ∧
        (∑ᶠ z ∈ Metric.ball (0 : ℂ) R, (-min (MeromorphicOn.divisor
          (fun w ↦ h w / P.eval w) (Metric.ball 0 R) z) 0).toNat) ≤ n) :
    ∃ (m : ℕ → ℕ) (P Q : ℕ → ℂ[X]), StrictMono m ∧
      (∀ l, IsBakerPadeApprox g (m l) n (P l) (Q l)) ∧
      Filter.Tendsto (fun l ↦ (P l).natDegree) Filter.atTop Filter.atTop ∧
      Polynomial.ClustersUniformlyAt P 1 := by
  obtain ⟨q, lam, A, B, h, hqn, hlam_anti, hlam_gt1, hB, _, hB_deg, hA_deg, hcop, hg_eq,
    hh_rad, hBh_eq, hBh_rad, hh_an⟩ :=
    exists_meromorphic_poly_splitting zero_lt_one hg_rad
      (fun r hr0 hr1 ↦ hasMeromorphicBallWitness_iff.mpr (hm_lt r hr0 hr1))
      (fun R hR hw ↦ hm_gt R hR (hasMeromorphicBallWitness_iff.mp hw))
  simp only [inv_one, ENNReal.ofReal_one] at hlam_gt1 hh_rad hBh_rad
  obtain ⟨m, hm_mono, hm_ge, hm_det⟩ := exists_strictMono_norm_det_padeAMatrix_pair_ge hg0 hqn
    hg_rad hm_gt hlam_anti hlam_gt1 hB (by simp [hB, Polynomial.eval_prod]) hA_deg hcop hg_eq
    hh_rad hBh_eq hBh_rad hh_an
  let a : ℕ → ℂ := fun j ↦ g.coeff j
  have ha_mk : PowerSeries.mk a = g := PowerSeries.ext fun j ↦ PowerSeries.coeff_mk j _
  let P : ℕ → ℂ[X] := fun l ↦ padeNumPoly a (m l) n
  let Q : ℕ → ℂ[X] := fun l ↦ padeDenPoly a (m l) n
  let Pi_q : ℝ := ∏ i : Fin q, ‖lam i‖
  have hPi_pos : 0 < Pi_q := Finset.prod_pos fun i _ ↦ zero_lt_one.trans (hlam_gt1 i)
  let η : ℕ → ℝ := fun l ↦ (1 : ℝ) - 1 / ((l : ℝ) + 2)
  have hη_pos : ∀ l, 0 < η l := fun l ↦ by
    have hle : 1 / ((l : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) l])
    dsimp [η]; linarith
  have hdet_n_ne : ∀ l, (padeAMatrix a (m l) n).det ≠ 0 := fun l h0 ↦ by
    have hge := (hm_det l).1
    rw [h0, norm_zero] at hge
    linarith [pow_pos (mul_pos (hη_pos l) hPi_pos) (m l)]
  have hdet_n1_ne : ∀ l, (padeAMatrix a (m l) (n + 1)).det ≠ 0 := fun l h0 ↦ by
    have hge := (hm_det l).2
    rw [h0, norm_zero] at hge
    linarith [pow_pos (mul_pos (hη_pos l) hPi_pos) (m l)]
  have hm_pos : ∀ l, 1 ≤ m l := fun l ↦ by have := hm_ge l; omega
  have hdeg : ∀ l, (P l).natDegree = m l := fun l ↦
    natDegree_padeNumPoly (hdet_n_ne l) (hdet_n1_ne l)
  have h0 : ∀ l, (P l).coeff 0 = g.coeff 0 := fun l ↦
    coeff_zero_padeNumPoly (hdet_n_ne l)
  have hPade : ∀ l, IsBakerPadeApprox g (m l) n (P l) (Q l) := fun l ↦ by
    have hbak := isBakerPadeApprox_padeNumPoly_padeDenPoly (hdet_n_ne l)
    rwa [ha_mk] at hbak
  have hdeg_tend : Tendsto (fun l ↦ (P l).natDegree) atTop atTop :=
    hm_mono.tendsto_atTop.congr (fun l ↦ (hdeg l).symm)
  obtain ⟨C_B, hCB_pos, hCB_bd⟩ := PaperLib.Polynomial.l1Norm_le_of_mul_poly hlam_gt1 hB
  have hlc : ∀ ε > 0, ∃ C > 0, ∀ l : ℕ,
      C * (η l / (1 + ε) ^ n) ^ m l ≤ ‖(P l).leadingCoeff‖ := fun ε hε ↦ by
    obtain ⟨C₀, hC₀, hbd⟩ := pole_clearing_coeff_bound' hBh_eq hBh_rad.ge hε
    obtain ⟨C_d, hCd, hdet_bd⟩ := norm_det_padeAMatrix_le_of_pole_clearing a lam hlam_anti
      hlam_gt1 hC₀ hε (by simpa [hB, ha_mk] using hbd) (k := n)
    let C_d' : ℝ := max C_d 1
    have hCd'_pos : 0 < C_d' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨C_d'⁻¹, inv_pos.mpr hCd'_pos, fun l ↦ ?_⟩
    have hlc_eq : (P l).leadingCoeff =
        (padeAMatrix a (m l) (n + 1)).det / (padeAMatrix a (m l) n).det := by
      rw [Polynomial.leadingCoeff, hdeg l, coeff_m_padeNumPoly]
    have hden_le : ‖(padeAMatrix a (m l) n).det‖ ≤ C_d' * ((1 + ε) ^ n * Pi_q) ^ m l := by
      refine (hdet_bd (m l)).trans ?_
      rw [prod_min_norm_eq_of_le hqn lam]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hden_pos : 0 < ‖(padeAMatrix a (m l) n).det‖ := norm_pos_iff.mpr (hdet_n_ne l)
    rw [hlc_eq, norm_div]
    calc
      C_d'⁻¹ * (η l / (1 + ε) ^ n) ^ m l
        = (η l * Pi_q) ^ m l / (C_d' * ((1 + ε) ^ n * Pi_q) ^ m l) := by
            rw [mul_pow, mul_pow, div_pow]
            field_simp [hCd'_pos.ne', hPi_pos.ne', (by positivity : (1 + ε) ^ n ≠ 0)]
      _ ≤ ‖(padeAMatrix a (m l) (n + 1)).det‖ / ‖(padeAMatrix a (m l) n).det‖ :=
          div_le_div₀ (by positivity) (hm_det l).2 hden_pos hden_le
  have hl1 : ∀ ε > 0, ∃ C > 0, ∀ l : ℕ,
      (P l).l1Norm ≤ C * ((m l : ℝ) + n + 1) * ((1 + ε) ^ (n + 1) / η l) ^ m l := fun ε hε ↦ by
    obtain ⟨C₀, hC₀, hbd⟩ := pole_clearing_coeff_bound' hBh_eq hBh_rad.ge hε
    obtain ⟨C_Q, hCQ, hQnum_bd⟩ := l1Norm_padeDenNum_le_of_pole_clearing a lam hlam_anti
      hlam_gt1 hC₀ hε (by simpa [hB, ha_mk] using hbd) (k := n)
    obtain ⟨C_h, hCh, hBh_bd⟩ := norm_coeff_le_of_radius_ge_one hBh_rad.ge (by linarith : 1 < 1 + ε)
    let C_u : ℝ := C_B * (C_Q * (A.l1Norm + C_h) * (1 + ε) ^ n)
    let C : ℝ := max C_u 1
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨C, hC_pos, fun l ↦ ?_⟩
    have hQ_l1 : (Q l).l1Norm ≤ C_Q * ((1 + ε) ^ n / η l) ^ m l := by
      dsimp [Q]
      rw [l1Norm_padeDenPoly_eq_div_norm_det (hdet_n_ne l)]
      have hnum_le : (padeDenNum a (m l) n).l1Norm ≤ C_Q * ((1 + ε) ^ n * Pi_q) ^ m l := by
        simpa [prod_min_norm_eq_of_le hqn lam] using hQnum_bd (m l)
      calc
        (padeDenNum a (m l) n).l1Norm / ‖(padeAMatrix a (m l) n).det‖
          ≤ (C_Q * ((1 + ε) ^ n * Pi_q) ^ m l) / (η l * Pi_q) ^ m l :=
              div_le_div₀ (by positivity) hnum_le (pow_pos (mul_pos (hη_pos l) hPi_pos) _)
                (hm_det l).1
        _ = C_Q * ((1 + ε) ^ n / η l) ^ m l := by
              rw [mul_pow, mul_pow, div_pow]
              field_simp [hPi_pos.ne', (hη_pos l).ne']
    let R_l : ℂ[X] := B * P l - Q l * A
    have hmq : q ≤ m l := by have := hm_ge l; omega
    have hdeg_R : R_l.natDegree ≤ m l + n := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_mul_le.trans (by rw [hB_deg, hdeg l]; omega)
      · rcases hA_deg with ⟨_, rfl⟩ | ⟨_, hA_lt⟩
        · simp
        · have hQdeg : (Q l).natDegree ≤ n := natDegree_padeDenPoly_le a (m l) n
          exact Polynomial.natDegree_mul_le.trans (by omega)
    have hsupp_R : R_l.support ⊆ Finset.range (m l + n + 1) := fun j hj ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le <| by
        by_contra! hgt
        exact (Polynomial.mem_support_iff.mp hj)
          (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_R hgt)))
    have hsplit_ser :
        (Q l : ℂ⟦X⟧) * ((B : ℂ⟦X⟧) * h) =
          (B : ℂ⟦X⟧) * ((Q l : ℂ⟦X⟧) * g - (P l : ℂ⟦X⟧)) + (R_l : ℂ⟦X⟧) := by
      rw [hBh_eq]; dsimp [R_l]; rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul]
      ring
    have hvan_D : ∀ j < m l + n + 1,
        ((B : ℂ⟦X⟧) * ((Q l : ℂ⟦X⟧) * g - (P l : ℂ⟦X⟧))).coeff j = 0 := fun j hj ↦
      coeff_mul_eq_zero_of_lt' _ _ (fun i hi ↦ (hPade l).coeff_sub_eq_zero hi) hj
    have hR_coeff : ∀ j ∈ Finset.range (m l + n + 1),
        ‖R_l.coeff j‖ ≤ (Q l).l1Norm * C_h * (1 + ε) ^ (m l + n) := fun j hj ↦ by
      have hj_lt : j < m l + n + 1 := Finset.mem_range.mp hj
      have hceq : (R_l.coeff j) = ((Q l : ℂ⟦X⟧) * ((B : ℂ⟦X⟧) * h)).coeff j := by
        have hc := congrArg (fun s : ℂ⟦X⟧ ↦ s.coeff j) hsplit_ser
        rw [map_add, hvan_D j hj_lt, zero_add, Polynomial.coeff_coe] at hc
        exact hc.symm
      rw [hceq]
      have h1ε : (1 : ℝ) ≤ 1 + ε := by linarith
      refine (norm_coeff_poly_mul_le_pow' (Q l) hCh h1ε hBh_bd j).trans ?_
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ h1ε (Nat.lt_succ_iff.mp hj_lt)) hCh)
        (Q l).l1Norm_nonneg
    have hR_l1 : R_l.l1Norm ≤ ((m l : ℝ) + n + 1) * ((Q l).l1Norm * C_h * (1 + ε) ^ (m l + n)) := by
      rw [Polynomial.l1Norm_eq_sum_of_support_subset _ hsupp_R]
      refine (Finset.sum_le_sum hR_coeff).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring_nf; rfl
    have hQA_l1 :
        (Q l * A).l1Norm ≤
          ((m l : ℝ) + n + 1) * ((Q l).l1Norm * A.l1Norm * (1 + ε) ^ (m l + n)) := by
      have h1 : (1 : ℝ) ≤ (m l : ℝ) + n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (m l + n)]
      have h2 : (1 : ℝ) ≤ (1 + ε) ^ (m l + n) := one_le_pow₀ (by linarith)
      have hQA_nn : 0 ≤ (Q l).l1Norm * A.l1Norm := mul_nonneg (Q l).l1Norm_nonneg A.l1Norm_nonneg
      calc
        (Q l * A).l1Norm ≤ (Q l).l1Norm * A.l1Norm := Polynomial.l1Norm_mul_le (Q l) A
        _ ≤ ((m l : ℝ) + n + 1) * ((Q l).l1Norm * A.l1Norm) := le_mul_of_one_le_left hQA_nn h1
        _ ≤ ((m l : ℝ) + n + 1) * ((Q l).l1Norm * A.l1Norm) * (1 + ε) ^ (m l + n) :=
            le_mul_of_one_le_right (mul_nonneg (by positivity) hQA_nn) h2
        _ = ((m l : ℝ) + n + 1) * ((Q l).l1Norm * A.l1Norm * (1 + ε) ^ (m l + n)) := by ring
    have hBP_l1 : (B * P l).l1Norm ≤
        (C_Q * (A.l1Norm + C_h) * (1 + ε) ^ n) * ((m l : ℝ) + n + 1) *
          ((1 + ε) ^ (n + 1) / η l) ^ m l := by
      have hsum : B * P l = Q l * A + R_l := by dsimp [R_l]; ring
      have htri : (B * P l).l1Norm ≤ (Q l * A).l1Norm + R_l.l1Norm := by
        rw [hsum]; exact Polynomial.l1Norm_add_le _ _
      have hstep1 :
          (Q l * A).l1Norm + R_l.l1Norm ≤
            ((m l : ℝ) + n + 1) * (Q l).l1Norm * (A.l1Norm + C_h) * (1 + ε) ^ (m l + n) := by
        linarith
      refine htri.trans (hstep1.trans ?_)
      have hpow_eq :
          ((1 + ε) ^ n / η l) ^ m l * (1 + ε) ^ (m l + n) =
            (1 + ε) ^ n * ((1 + ε) ^ (n + 1) / η l) ^ m l := by
        rw [pow_add, div_pow, div_pow, pow_add (1 + ε) n 1, pow_one, mul_pow, ← pow_mul]
        rw [pow_mul]
        ring
      have hAC_nn : 0 ≤ A.l1Norm + C_h := add_nonneg A.l1Norm_nonneg hCh
      calc
        ((m l : ℝ) + n + 1) * (Q l).l1Norm * (A.l1Norm + C_h) * (1 + ε) ^ (m l + n)
          ≤ ((m l : ℝ) + n + 1) * (C_Q * ((1 + ε) ^ n / η l) ^ m l) *
              (A.l1Norm + C_h) * (1 + ε) ^ (m l + n) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hQ_l1 (by positivity)) hAC_nn)
                (by positivity)
        _ = (C_Q * (A.l1Norm + C_h) * (1 + ε) ^ n) * ((m l : ℝ) + n + 1) *
              ((1 + ε) ^ (n + 1) / η l) ^ m l := by
              calc
                ((m l : ℝ) + n + 1) * (C_Q * ((1 + ε) ^ n / η l) ^ m l) *
                    (A.l1Norm + C_h) * (1 + ε) ^ (m l + n)
                  = C_Q * (A.l1Norm + C_h) * ((m l : ℝ) + n + 1) *
                      (((1 + ε) ^ n / η l) ^ m l * (1 + ε) ^ (m l + n)) := by ring
                _ = C_Q * (A.l1Norm + C_h) * ((m l : ℝ) + n + 1) *
                      ((1 + ε) ^ n * ((1 + ε) ^ (n + 1) / η l) ^ m l) := by rw [hpow_eq]
                _ = (C_Q * (A.l1Norm + C_h) * (1 + ε) ^ n) * ((m l : ℝ) + n + 1) *
                      ((1 + ε) ^ (n + 1) / η l) ^ m l := by ring
    calc
      (P l).l1Norm ≤ C_B * (B * P l).l1Norm := hCB_bd (P l)
      _ ≤ C_B * ((C_Q * (A.l1Norm + C_h) * (1 + ε) ^ n) * ((m l : ℝ) + n + 1) *
            ((1 + ε) ^ (n + 1) / η l) ^ m l) := mul_le_mul_of_nonneg_left hBP_l1 hCB_pos.le
      _ = C_u * ((m l : ℝ) + n + 1) * ((1 + ε) ^ (n + 1) / η l) ^ m l := by dsimp [C_u]; ring
      _ ≤ C * ((m l : ℝ) + n + 1) * ((1 + ε) ^ (n + 1) / η l) ^ m l :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
            (pow_nonneg (div_nonneg (pow_nonneg (by linarith) _) (hη_pos l).le) _)
  exact ⟨m, P, Q, hm_mono, hPade, hdeg_tend,
    clustersUniformlyAt_of_l1Norm_subexp_one hg0 hm_mono hm_pos hdeg h0 n hl1 hlc⟩

private lemma radius_pos_of_X_pow_mul {r : ℕ} {g₀ : ℂ⟦X⟧}
    (hg : 0 < (X ^ r * g₀).radius) : 0 < g₀.radius := by
  obtain ⟨s, hs_pos, hs_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hg
  have hs_pos' : 0 < (s : ℝ) := NNReal.coe_pos.mpr (by simpa using hs_pos)
  have hres : (X ^ r * g₀).IsRestricted (s : ℝ) := isRestricted_of_lt_radius (by simpa using hs_lt)
  have hdisc : (X ^ r * g₀).OnOpenDisc (s : ℝ) := hres.onOpenDisc
  let t : ℝ := (s : ℝ) / 2
  have ht_pos : 0 < t := half_pos hs_pos'
  have ht_lt : ‖(t : ℂ)‖ < (s : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    dsimp [t]; linarith
  have hsum : Summable fun k : ℕ ↦ ‖coeff k (X ^ r * g₀)‖ * t ^ k := by
    have h0 := hdisc.summable_norm_smul_pow ht_lt
    refine h0.congr fun k ↦ ?_
    rw [smul_eq_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
  have hsum_shift : Summable fun k : ℕ ↦ ‖coeff (k + r) (X ^ r * g₀)‖ * t ^ (k + r) :=
    (summable_nat_add_iff r).mpr hsum
  have hlim : Tendsto (fun k : ℕ ↦ ‖coeff k g₀‖ * t ^ k) atTop (𝓝 0) := by
    have h0 := hsum_shift.tendsto_atTop_zero
    have hpow_pos : 0 < t ^ r := pow_pos ht_pos r
    have hdiv := h0.div_const (t ^ r)
    rw [zero_div] at hdiv
    refine hdiv.congr fun k ↦ ?_
    rw [coeff_X_pow_mul, pow_add, ← mul_assoc, mul_div_cancel_right₀ _ hpow_pos.ne']
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  let C : ℝ := max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    fun k ↦ ‖coeff k g₀‖ * t ^ k)
  have hbd : ∀ k : ℕ, ‖coeff k g₀‖ * (((s / 2 : ℝ≥0) : ℝ) ^ k) ≤ C := fun k ↦ by
    change ‖coeff k g₀‖ * t ^ k ≤ C
    by_cases hk : k < N + 1
    · exact (Finset.le_sup' (fun j ↦ ‖coeff j g₀‖ * t ^ j)
        (Finset.mem_range.mpr hk)).trans (le_max_right _ _)
    · have hdist := hN k (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _)
        (pow_nonneg ht_pos.le k))] at hdist
      exact hdist.le.trans (le_max_left _ _)
  have hs2_nn_pos : (0 : ℝ≥0∞) < ((s / 2 : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast (half_pos (by simpa using hs_pos : 0 < s))
  exact lt_of_lt_of_le hs2_nn_pos (le_radius_of_bound C hbd)

/-- **Edrei's Padé Pole-Clustering Theorem** (unconditional under standard Lean axioms): for every
nonzero formal power series `g : ℂ⟦X⟧` with `0 < g.radius`, `n : ℕ`, and threshold `σ > 0` such
that `g` admits a meromorphic witness with at most `n` poles on every `Metric.ball 0 r`
(`0 < r < σ`) and none on `Metric.ball 0 R` (`σ < R`), there exist a strictly increasing sequence
`m : ℕ → ℕ` and polynomials `P Q : ℕ → ℂ[X]` such that each `(P l, Q l)` is a Baker
`[m l, n]`-Padé approximant of `g`, `0 < (P l).natDegree` eventually, and `P` clusters uniformly
(`Polynomial.ClustersUniformlyAt P σ`) around the circle of radius `σ`. -/
theorem edrei_pade_pole_clustering_proved (g : ℂ⟦X⟧) {n : ℕ} {σ : ℝ}
    (hσ_pos : 0 < σ) (hg_rad : 0 < g.radius) (hg_ne : g ≠ 0)
    (hm_lt : ∀ r : ℝ, 0 < r → r < σ →
      ∃ P : ℂ[X], P ≠ 0 ∧ ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball 0 r) ∧
        (∃ r₀ > 0, r₀ ≤ r ∧ ENNReal.ofReal r₀ ≤ g.radius ∧
          ∀ z ∈ Metric.ball 0 r₀, P.eval z * g.evalSeries z = h z) ∧
        (∑ᶠ z ∈ Metric.ball (0 : ℂ) r, (-min (MeromorphicOn.divisor
          (fun w ↦ h w / P.eval w) (Metric.ball 0 r) z) 0).toNat) ≤ n)
    (hm_gt : ∀ R : ℝ, σ < R →
      ¬ ∃ P : ℂ[X], P ≠ 0 ∧ ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball 0 R) ∧
        (∃ r₀ > 0, r₀ ≤ R ∧ ENNReal.ofReal r₀ ≤ g.radius ∧
          ∀ z ∈ Metric.ball 0 r₀, P.eval z * g.evalSeries z = h z) ∧
        (∑ᶠ z ∈ Metric.ball (0 : ℂ) R, (-min (MeromorphicOn.divisor
          (fun w ↦ h w / P.eval w) (Metric.ball 0 R) z) 0).toNat) ≤ n) :
    ∃ (m : ℕ → ℕ) (P Q : ℕ → ℂ[X]), StrictMono m ∧
      (∀ l, IsBakerPadeApprox g (m l) n (P l) (Q l)) ∧
      (∀ᶠ l in Filter.atTop, 0 < (P l).natDegree) ∧
      Polynomial.ClustersUniformlyAt P σ := by
  obtain ⟨r, g₀, hg_eq, hg₀_0⟩ := exists_X_pow_mul_coeff_zero_ne_zero hg_ne
  have hg₀_rad : 0 < g₀.radius := radius_pos_of_X_pow_mul (hg_eq ▸ hg_rad)
  let g₁ : ℂ⟦X⟧ := g₀.rescale (σ : ℂ)
  have hg₁_0 : g₁.coeff 0 ≠ 0 := by
    dsimp [g₁]; rw [coeff_rescale, pow_zero, one_mul]; exact hg₀_0
  have hm_lt₁ : ∀ r' : ℝ, 0 < r' → r' < 1 →
      ∃ P : ℂ[X], P ≠ 0 ∧ ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball 0 r') ∧
        (∃ r₀ > 0, r₀ ≤ r' ∧ ENNReal.ofReal r₀ ≤ g₁.radius ∧
          ∀ z ∈ Metric.ball 0 r₀, P.eval z * g₁.evalSeries z = h z) ∧
        (∑ᶠ z ∈ Metric.ball (0 : ℂ) r', (-min (MeromorphicOn.divisor
          (fun w ↦ h w / P.eval w) (Metric.ball 0 r') z) 0).toNat) ≤ n := by
    intro r' hr'_pos hr'_lt1
    have hσr'_pos : 0 < σ * r' := mul_pos hσ_pos hr'_pos
    have hσr'_lt : σ * r' < σ := (mul_lt_iff_lt_one_right hσ_pos).mpr hr'_lt1
    have hwg := hm_lt (σ * r') hσr'_pos hσr'_lt
    rw [hg_eq] at hwg
    exact hasMeromorphicWitness_rescale_mp hσ_pos hr'_pos
      (hasMeromorphicWitness_X_pow_mul_mp hg₀_rad hσr'_pos hwg)
  have hg₁_rad : 0 < g₁.radius := by
    obtain ⟨_, _, _, _, ⟨r₀, hr₀, _, hr₀rad, _⟩, _⟩ := hm_lt₁ (1 / 2) (by norm_num) (by norm_num)
    exact (ENNReal.ofReal_pos.mpr hr₀).trans_le hr₀rad
  have hm_gt₁ : ∀ R : ℝ, 1 < R →
      ¬ ∃ P : ℂ[X], P ≠ 0 ∧ ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball 0 R) ∧
        (∃ r₀ > 0, r₀ ≤ R ∧ ENNReal.ofReal r₀ ≤ g₁.radius ∧
          ∀ z ∈ Metric.ball 0 r₀, P.eval z * g₁.evalSeries z = h z) ∧
        (∑ᶠ z ∈ Metric.ball (0 : ℂ) R, (-min (MeromorphicOn.divisor
          (fun w ↦ h w / P.eval w) (Metric.ball 0 R) z) 0).toNat) ≤ n := by
    intro R hR hmR
    have hR_pos : 0 < R := zero_lt_one.trans hR
    have hσR_pos : 0 < σ * R := mul_pos hσ_pos hR_pos
    have hσR_gt : σ < σ * R := (lt_mul_iff_one_lt_right hσ_pos).mpr hR
    have hwg := hasMeromorphicWitness_X_pow_mul_of (r := r) hg₀_rad hσR_pos
      (hasMeromorphicWitness_rescale_of hσ_pos hR_pos hmR)
    rw [← hg_eq] at hwg
    exact hm_gt (σ * R) hσR_gt hwg
  obtain ⟨m₁, P₁, Q₁, hm₁, hPade₁, hdeg₁, hclust₁⟩ :=
    edrei_pade_pole_clustering_unit g₁ hg₁_rad hg₁_0 hm_lt₁ hm_gt₁
  let m : ℕ → ℕ := fun l ↦ m₁ l + r
  let P₁_scaled : ℕ → ℂ[X] := fun l ↦ (P₁ l).comp (Polynomial.C (σ⁻¹ : ℂ) * Polynomial.X)
  let P : ℕ → ℂ[X] := fun l ↦ Polynomial.X ^ r * P₁_scaled l
  let Q : ℕ → ℂ[X] := fun l ↦ (Q₁ l).comp (Polynomial.C (σ⁻¹ : ℂ) * Polynomial.X)
  have hσ_inv : (σ⁻¹ : ℂ) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hσ_pos.ne')
  have hCX_deg : (Polynomial.C (σ⁻¹ : ℂ) * Polynomial.X).natDegree = 1 := by
    rw [Polynomial.C_mul_X_eq_monomial, Polynomial.natDegree_monomial, ite_eq_right hσ_inv]
  have hdeg_scaled : ∀ l, (P₁_scaled l).natDegree = (P₁ l).natDegree := fun l ↦ by
    dsimp [P₁_scaled]; rw [Polynomial.natDegree_comp, hCX_deg, mul_one]
  refine ⟨m, P, Q, fun _ _ h ↦ Nat.add_lt_add_right (hm₁ h) r, fun l ↦ ?_, ?_, ?_⟩
  · rw [hg_eq]
    exact isBakerPadeApprox_X_pow_mul_comp hσ_pos (hPade₁ l)
  · filter_upwards [hdeg₁.eventually_ge_atTop 1] with l hl
    have hP₁s_pos : 0 < (P₁_scaled l).natDegree := by rwa [hdeg_scaled l]
    have hP₁s_ne : P₁_scaled l ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hP₁s_pos
    have hXr_ne : (Polynomial.X ^ r : ℂ[X]) ≠ 0 := pow_ne_zero r Polynomial.X_ne_zero
    dsimp [P]
    rw [Polynomial.natDegree_mul hXr_ne hP₁s_ne, Polynomial.natDegree_X_pow]
    omega
  · have hclust_scaled : Polynomial.ClustersUniformlyAt P₁_scaled σ :=
      PaperLib.Polynomial.clustersUniformlyAt_comp_C_mul_X hσ_pos hclust₁
    have hdeg_scaled_tend : Tendsto (fun l ↦ (P₁_scaled l).natDegree) atTop atTop :=
      hdeg₁.congr (fun l ↦ (hdeg_scaled l).symm)
    exact PaperLib.Polynomial.clustersUniformlyAt_X_pow_mul hσ_pos hdeg_scaled_tend hclust_scaled

end PaperLib.PowerSeries
