/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Polynomial.ZeroClustering
public import PaperLib.NumericalAnalysis.Approximation.PadeToeplitz
public import PaperLib.RingTheory.PowerSeries.NaturalBoundary
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Meromorphic.Divisor
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import PaperLib.Analysis.Complex.PadePoleClustering
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.RingTheory.PowerSeries.Restricted
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Zero-Counting Integrals, Log-Circle Convergence, and Meromorphicity Radius

This module develops analytic complex-variable and power-series infrastructure for Jensen's
counting-integral formula, stability of logarithmic circle averages under locally uniform
convergence, meromorphicity radii of complex power series, and Edrei's Padé pole-clustering
theorem proved unconditionally under standard Lean axioms:

1. **Zero-counting integral and log-circle convergence** (`Complex.zeroCount`, `Complex.zeroRadius`,
   `Complex.integral_zeroCount_div_eq_finsum`,
   `Complex.circleAverage_log_norm_sub_log_zero_eq_integral_zeroCount`,
   `Complex.tendsto_circleAverage_log_norm_of_tendstoLocallyUniformlyOn`): Jensen's counting
   integral formula and stability of `circleAverage (log ‖F_n ·‖) 0 r` under locally uniform
   convergence on the unit disc, even when the limit has zeros on the circle `‖z‖ = r`.
2. **Meromorphicity radius and reciprocal lemma** (`PowerSeries.IsMeromorphicOnBall`,
   `PowerSeries.meromorphicityRadius`, `PowerSeries.poleCount`,
   `PowerSeries.meromorphicPoleRadius`, `PowerSeries.HasNaturalBoundary.meromorphicityRadius_eq`,
   `PowerSeries.meromorphicityRadius_inv_eq_one_of_hasNaturalBoundary`): every power series with
   natural boundary on `|z| = 1` and nonzero constant term has reciprocal meromorphicity radius
   `1`, paired with rational and Mahler series witnesses.
3. **Edrei's Padé pole-clustering theorem, corollary, base case, and sharpness witnesses**
   (`PowerSeries.edrei_pade_pole_clustering`,
   `PowerSeries.exists_pade_of_inv_hasNaturalBoundary`,
   `PowerSeries.meromorphicPoleRadius_geomSeries_zero`,
   `PowerSeries.exists_bakerPade_geomSeries_zero`, `PowerSeries.exists_bakerPade_geomSeries`,
   `PowerSeries.not_exists_bakerPade_pos_natDegree_geomSeries_one`,
   `PowerSeries.not_uniformAnnulusClustering_ne`): Edrei's (1978) Padé pole-clustering theorem
   around `meromorphicPoleRadius g n` proved via
   `PaperLib.PowerSeries.edrei_pade_pole_clustering_proved`, its specialization to reciprocals of
   natural-boundary series, and concrete base-case and hypothesis-sharpness theorems.

## Main declarations

* `Complex.zeroCount`, `Complex.zeroRadius`, `Complex.zeroCount_mono`,
  `Complex.integral_zeroCount_div_eq_finsum`,
  `Complex.circleAverage_log_norm_sub_log_zero_eq_integral_zeroCount`,
  `Complex.tendsto_circleAverage_log_norm_of_tendstoLocallyUniformlyOn`
* `PowerSeries.IsMeromorphicOnBall`, `PowerSeries.meromorphicityRadius`, `PowerSeries.poleCount`,
  `PowerSeries.meromorphicPoleRadius`, `PowerSeries.HasNaturalBoundary.meromorphicityRadius_eq`,
  `PowerSeries.meromorphicityRadius_inv_eq_one_of_hasNaturalBoundary`
* `PowerSeries.edrei_pade_pole_clustering`, `PowerSeries.exists_pade_of_inv_hasNaturalBoundary`,
  `PowerSeries.meromorphicPoleRadius_geomSeries_zero`,
  `PowerSeries.exists_bakerPade_geomSeries_zero`, `PowerSeries.exists_bakerPade_geomSeries`,
  `PowerSeries.not_exists_bakerPade_pos_natDegree_geomSeries_one`,
  `PowerSeries.not_uniformAnnulusClustering_ne`

## References

* A. Edrei, *Angular distribution of the zeros of Padé polynomials*, J. Approx. Theory **24**
  (1978), no. 3, 251–265.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal Polynomial PowerSeries

/-! ### 1. Zero-counting integral and log-circle convergence -/

namespace Complex

open Real (circleAverage)

/-- Total zero multiplicity of `f : ℂ → ℂ` in `Metric.ball 0 r`, via `analyticOrderNatAt`. -/
@[expose]
noncomputable def zeroCount (f : ℂ → ℂ) (r : ℝ) : ℕ :=
  ∑ᶠ z ∈ Metric.ball (0 : ℂ) r, analyticOrderNatAt f z

/-- Definitional unfolding of `Complex.zeroCount`. -/
theorem zeroCount_def (f : ℂ → ℂ) (r : ℝ) :
    zeroCount f r = ∑ᶠ z ∈ Metric.ball (0 : ℂ) r, analyticOrderNatAt f z := rfl

/-- `zeroCount f r` vanishes whenever `r ≤ 0`. -/
@[simp]
theorem zeroCount_of_nonpos {f : ℂ → ℂ} {r : ℝ} (hr : r ≤ 0) : zeroCount f r = 0 := by
  simp [zeroCount, Metric.ball_eq_empty.mpr hr]

/-- Largest radius (in `ℝ≥0∞`) of a disc centered at `0` containing at most `m` zeros of `f`. -/
@[expose]
noncomputable def zeroRadius (f : ℂ → ℂ) (m : ℕ) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∃ r' : ℝ, 0 < r' ∧ r = ENNReal.ofReal r' ∧ zeroCount f r' ≤ m}

/-- Definitional unfolding of `Complex.zeroRadius`. -/
theorem zeroRadius_def (f : ℂ → ℂ) (m : ℕ) :
    zeroRadius f m =
      sSup {r : ℝ≥0∞ | ∃ r' : ℝ, 0 < r' ∧ r = ENNReal.ofReal r' ∧ zeroCount f r' ≤ m} := rfl

/-- `zeroRadius` is monotone in the zero-count threshold `m`. -/
theorem zeroRadius_mono (f : ℂ → ℂ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    zeroRadius f m₁ ≤ zeroRadius f m₂ :=
  sSup_le fun _ ⟨r', hr', hreq, hcnt⟩ ↦ le_sSup ⟨r', hr', hreq, hcnt.trans hm⟩

private lemma finsum_analyticOrderNatAt_ball_eq_filter {f : ℂ → ℂ} {R : ℝ} {S : Finset ℂ}
    (hS : ∀ z, z ∈ S ↔ z ∈ ball (0 : ℂ) R ∧ f z = 0)
    {s : Set ℂ} [DecidablePred (· ∈ s)] (hs : s ⊆ ball (0 : ℂ) R) :
    (∑ᶠ z ∈ s, analyticOrderNatAt f z) = ∑ z ∈ S with z ∈ s, analyticOrderNatAt f z :=
  finsum_mem_eq_sum_of_subset _ (fun z ⟨hzs, hzf⟩ ↦ by
    simp only [Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨(hS z).mpr ⟨hs hzs, apply_eq_zero_of_analyticOrderNatAt_ne_zero hzf⟩, hzs⟩)
    fun _ hz ↦ (Finset.mem_filter.mp hz).2

private lemma finsum_ball_ord_log_eq_sum {f : ℂ → ℂ} {r R : ℝ} (hrR : r ≤ R)
    {S : Finset ℂ} [DecidablePred (· ∈ ball (0 : ℂ) r)]
    (hS : ∀ z, z ∈ S ↔ z ∈ ball (0 : ℂ) R ∧ f z = 0) :
    (∑ᶠ u ∈ ball (0 : ℂ) r, (analyticOrderNatAt f u : ℝ) * Real.log (r / ‖u‖)) =
      ∑ u ∈ S.filter (· ∈ ball (0 : ℂ) r),
        (analyticOrderNatAt f u : ℝ) * Real.log (r / ‖u‖) :=
  finsum_mem_eq_sum_of_subset _ (fun u ⟨hur, hus⟩ ↦ by
    simp only [Function.mem_support, ne_eq, mul_eq_zero, Nat.cast_eq_zero, not_or] at hus
    simp only [Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨(hS u).mpr
      ⟨ball_subset_ball hrR hur, apply_eq_zero_of_analyticOrderNatAt_ne_zero hus.1⟩, hur⟩)
    fun _ hu ↦ (Finset.mem_filter.mp hu).2

/-- `zeroCount f` is monotone in the radius when `f` is analytic on the larger closed disc and
nonzero at some point of it. -/
theorem zeroCount_mono {f : ℂ → ℂ} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r₂)) (hne : ∃ z ∈ closedBall 0 r₂, f z ≠ 0) :
    zeroCount f r₁ ≤ zeroCount f r₂ := by
  classical
  obtain ⟨w, hw, hfw⟩ := hne
  obtain ⟨S, hS_mem, hS_sum⟩ := hf.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum hw hfw
  rw [zeroCount_def, zeroCount_def,
    finsum_analyticOrderNatAt_ball_eq_filter hS_mem (Metric.ball_subset_ball hr), hS_sum]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)

/-- **Jensen's counting-function integral identity**: for `f` analytic on `closedBall 0 r` with
`r > 0` and `f 0 ≠ 0`, the integral `∫ t in 0..r, zeroCount f t / t` equals
`∑ᶠ u ∈ ball 0 r, ord(f, u) * log (r / ‖u‖)`. -/
theorem integral_zeroCount_div_eq_finsum {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (hf0 : f 0 ≠ 0) :
    ∫ t in (0 : ℝ)..r, (zeroCount f t : ℝ) / t =
      ∑ᶠ u ∈ ball (0 : ℂ) r, (analyticOrderNatAt f u : ℝ) * Real.log (r / ‖u‖) := by
  classical
  obtain ⟨S, hS_mem, _⟩ :=
    hf.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum (mem_closedBall_self hr.le) hf0
  let g : ℂ → ℝ → ℝ := fun u t ↦ (analyticOrderNatAt f u : ℝ) * (if ‖u‖ < t then t⁻¹ else 0)
  have hu_pos : ∀ u ∈ S, 0 < ‖u‖ ∧ ‖u‖ < r := fun u hu ↦
    ⟨norm_pos_iff.mpr fun h ↦ hf0 (h ▸ ((hS_mem u).mp hu).2),
      by simpa [mem_ball, dist_zero_right] using ((hS_mem u).mp hu).1⟩
  have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) r, (zeroCount f t : ℝ) / t = ∑ u ∈ S, g u t := fun t ht ↦ by
    rw [Set.uIcc_of_le hr.le] at ht
    rw [zeroCount_def, finsum_analyticOrderNatAt_ball_eq_filter hS_mem (ball_subset_ball ht.2),
      Finset.sum_filter]
    push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun u _ ↦ by
      simp only [g, mem_ball, dist_zero_right]; split_ifs <;> ring
  have hg_piece : ∀ u ∈ S, IntervalIntegrable (g u) volume 0 ‖u‖ ∧
      IntervalIntegrable (g u) volume ‖u‖ r := fun u hu ↦ by
    obtain ⟨hnu0, hnur⟩ := hu_pos u hu
    refine ⟨(intervalIntegrable_const (c := (0 : ℝ))).congr fun t ht ↦ by
        rw [Set.uIoc_of_le hnu0.le] at ht; simp [g, not_lt.mpr ht.2],
      (show ContinuousOn (fun t ↦ (analyticOrderNatAt f u : ℝ) * t⁻¹) (Set.uIcc ‖u‖ r) from by
        rw [Set.uIcc_of_le hnur.le]; exact fun t ht ↦ (continuousAt_const.mul
          (continuousAt_inv₀ (hnu0.trans_le ht.1).ne')).continuousWithinAt
      ).intervalIntegrable.congr_ae ?_⟩
    rw [Set.uIoc_of_le hnur.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; simp [g, ht.1]
  have hg_val : ∀ u ∈ S,
      ∫ t in (0 : ℝ)..r, g u t = (analyticOrderNatAt f u : ℝ) * Real.log (r / ‖u‖) := fun u hu ↦ by
    obtain ⟨hnu0, hnur⟩ := hu_pos u hu; obtain ⟨h1, h2⟩ := hg_piece u hu
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
      intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
        rw [Set.uIcc_of_le hnu0.le] at ht; simp [g, not_lt.mpr ht.2],
      intervalIntegral.integral_zero, zero_add, intervalIntegral.integral_of_le hnur.le,
      setIntegral_congr_fun measurableSet_Ioc
        (fun t ht ↦ show g u t = (analyticOrderNatAt f u : ℝ) * t⁻¹ by simp [g, ht.1]),
      ← intervalIntegral.integral_of_le hnur.le, intervalIntegral.integral_const_mul,
      integral_inv_of_pos hnu0 hr]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_of_le hr.le,
    integral_finsetSum S fun u hu ↦ ((hg_piece u hu).1.trans (hg_piece u hu).2).1,
    finsum_ball_ord_log_eq_sum le_rfl hS_mem,
    Finset.filter_true_of_mem fun u hu ↦ ((hS_mem u).mp hu).1]
  exact Finset.sum_congr rfl fun u hu ↦ by rw [← intervalIntegral.integral_of_le hr.le, hg_val u hu]

/-- **Jensen's formula in counting-integral form**: for `f` analytic on `closedBall 0 r` with
`r > 0` and `f 0 ≠ 0`,
`circleAverage (log ‖f ·‖) 0 r - log ‖f 0‖ = ∫ t in 0..r, zeroCount f t / t`. -/
theorem circleAverage_log_norm_sub_log_zero_eq_integral_zeroCount {f : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (hf0 : f 0 ≠ 0) :
    circleAverage (fun z ↦ Real.log ‖f z‖) 0 r - Real.log ‖f 0‖ =
      ∫ t in (0 : ℝ)..r, (zeroCount f t : ℝ) / t := by
  have hjensen :=
    (by rwa [abs_of_pos hr] : AnalyticOnNhd ℂ f (closedBall 0 |r|)).circleAverage_log_norm hf0
  rw [abs_of_pos hr] at hjensen
  have hfin_eq : ∑ᶠ u, (MeromorphicOn.divisor f (closedBall 0 r) u : ℝ) *
        Real.log (r * ‖0 - u‖⁻¹) =
      ∑ᶠ u ∈ ball (0 : ℂ) r, (analyticOrderNatAt f u : ℝ) * Real.log (r / ‖u‖) := by
    refine finsum_congr fun u ↦ ?_
    by_cases hu_cb : u ∈ closedBall (0 : ℂ) r
    · have hntop : analyticOrderAt f u ≠ ⊤ :=
        hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall 0 r).isPreconnected
          (mem_closedBall_self hr.le) hu_cb
          (by simp [(hf 0 (mem_closedBall_self hr.le)).analyticOrderAt_eq_zero.2 hf0])
      have hdiv_eq : MeromorphicOn.divisor f (closedBall 0 r) u =
          (analyticOrderNatAt f u : ℤ) := by
        have hord := (hf u hu_cb).meromorphicOrderAt_eq
        rw [← Nat.cast_analyticOrderNatAt hntop] at hord
        simp [hf.meromorphicOn.divisor_apply hu_cb, hord]
      by_cases hu_ball : u ∈ ball (0 : ℂ) r
      · simp [hu_ball, hdiv_eq, div_eq_mul_inv]
      · have hur : ‖u‖ = r := le_antisymm
          (by simpa [mem_closedBall, dist_zero_right] using hu_cb)
          (by simpa [mem_ball, dist_zero_right] using hu_ball)
        simp [hu_ball, norm_neg, hur, mul_inv_cancel₀ hr.ne', Real.log_one]
    · have hu_b : u ∉ ball (0 : ℂ) r := fun h ↦ hu_cb (ball_subset_closedBall h)
      rw [MeromorphicOn.divisor_def, ite_eq_right fun ⟨_, h⟩ ↦ hu_cb h]
      simp [hu_b]
  linarith [hjensen, hfin_eq, integral_zeroCount_div_eq_finsum hr hf hf0]

private lemma exists_zero_isolation_radius {f : ℂ → ℂ} {r R η : ℝ} (hr0 : 0 < r) (hη : 0 < η)
    (hf0 : f 0 ≠ 0) {S : Finset ℂ} (hS_mem : ∀ z, z ∈ S ↔ z ∈ ball (0 : ℂ) R ∧ f z = 0) :
    ∃ δ > 0, ∀ u ∈ S, closedBall u δ ⊆ ball (0 : ℂ) R ∧
      (∀ v ∈ S, u ≠ v → Disjoint (closedBall u δ) (closedBall v δ)) ∧
      (‖u‖ < r → closedBall u δ ⊆ ball (0 : ℂ) r) ∧
      (r < ‖u‖ → Disjoint (closedBall u δ) (ball (0 : ℂ) r)) ∧
      (∀ z ∈ ball u δ, |Real.log (r / ‖z‖) - Real.log (r / ‖u‖)| ≤ η) := by
  have hpt : ∀ u : ℂ, ∃ δu > 0, u ∈ S → closedBall u δu ⊆ ball (0 : ℂ) R ∧
      (∀ v ∈ S, u ≠ v → δu < ‖u - v‖ / 2) ∧ (‖u‖ < r → closedBall u δu ⊆ ball (0 : ℂ) r) ∧
      (r < ‖u‖ → Disjoint (closedBall u δu) (ball (0 : ℂ) r)) ∧
      (∀ z ∈ ball u δu, |Real.log (r / ‖z‖) - Real.log (r / ‖u‖)| ≤ η) := by
    intro u; by_cases hu : u ∈ S
    · obtain ⟨huB, hfu⟩ := (hS_mem u).mp hu
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun h ↦ hf0 (h ▸ hfu)
      have hu_ltR : ‖u‖ < R := by simpa [mem_ball, dist_zero_right] using huB
      obtain ⟨δ_log, hδ_log, hlog_bd⟩ := Metric.continuousAt_iff.mp
        ((Real.continuousAt_log (div_pos hr0 hu_pos).ne').comp (f := fun z : ℂ ↦ r / ‖z‖)
          (continuousAt_const.div continuous_norm.continuousAt hu_pos.ne')) η hη
      obtain ⟨δ_sep, hδ_sep, hsep_bd⟩ :
          ∃ δ_sep > 0, ∀ v ∈ S, u ≠ v → δ_sep < ‖u - v‖ / 2 := by
        by_cases hne : (S.erase u).Nonempty
        · refine ⟨((S.erase u).inf' hne fun w ↦ ‖u - w‖ / 2) / 2, half_pos ((Finset.lt_inf'_iff
            hne).mpr fun v hv ↦ half_pos (norm_sub_pos_iff.mpr (Finset.mem_erase.mp hv).1.symm)),
            fun v hv huv ↦ ?_⟩
          have := norm_sub_pos_iff.mpr huv
          linarith [Finset.inf'_le (fun w ↦ ‖u - w‖ / 2) (Finset.mem_erase.mpr ⟨huv.symm, hv⟩)]
        · exact ⟨1, zero_lt_one, fun v hv huv ↦ absurd ⟨v, Finset.mem_erase.mpr ⟨huv.symm, hv⟩⟩ hne⟩
      let δ_r : ℝ := if ‖u‖ = r then 1 else |r - ‖u‖| / 2
      have hδ_r : 0 < δ_r := by
        simp only [δ_r]; split_ifs with h <;>
          [exact zero_lt_one; exact half_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm h)))]
      let δu := min (min ((R - ‖u‖) / 2) (‖u‖ / 2)) (min (min δ_log δ_sep) δ_r)
      have hδu : 0 < δu := lt_min (lt_min (half_pos (sub_pos.mpr hu_ltR)) (half_pos hu_pos))
        (lt_min (lt_min hδ_log hδ_sep) hδ_r)
      refine ⟨δu, hδu, fun _ ↦ ⟨fun z hz ↦ ?_,
        fun v hv huv ↦ (hsep_bd v hv huv).trans_le' ((min_le_right _ _).trans
          ((min_le_left _ _).trans (min_le_right _ _))),
        fun hur z hz ↦ ?_, fun hru ↦ ?_,
        fun z hz ↦ (hlog_bd ((mem_ball.mp hz).trans_le ((min_le_right _ _).trans
          ((min_le_left _ _).trans (min_le_left _ _))))).le⟩⟩
      · rw [mem_closedBall, dist_eq_norm] at hz; rw [mem_ball, dist_zero_right]
        have hδ_R : δu ≤ (R - ‖u‖) / 2 := (min_le_left _ _).trans (min_le_left _ _)
        linarith [hδ_R, norm_add_le (z - u) u, show ‖z - u + u‖ = ‖z‖ by ring_nf]
      · rw [mem_closedBall, dist_eq_norm] at hz; rw [mem_ball, dist_zero_right]
        have hδ_r' : δu ≤ (r - ‖u‖) / 2 := ((min_le_right _ _).trans (min_le_right _ _)).trans_eq
          (by simp [δ_r, hur.ne, abs_of_pos (sub_pos.mpr hur)])
        linarith [norm_add_le (z - u) u, show ‖z - u + u‖ = ‖z‖ by ring_nf]
      · rw [Set.disjoint_left]; intro z hzu hzr
        rw [mem_closedBall, dist_eq_norm] at hzu; rw [mem_ball, dist_zero_right] at hzr
        have hδ_r' : δu ≤ (‖u‖ - r) / 2 := ((min_le_right _ _).trans (min_le_right _ _)).trans_eq
          (by simp only [δ_r, hru.ne', ↓reduceIte, abs_of_neg (sub_neg.mpr hru)]; ring)
        have := norm_add_le (u - z) z; rw [sub_add_cancel, norm_sub_rev] at this; linarith
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hu⟩
  choose δu hδu_pos hδu_prop using hpt
  by_cases hS_ne : S.Nonempty
  · refine ⟨S.inf' hS_ne δu, (Finset.lt_inf'_iff hS_ne).mpr fun u _ ↦ hδu_pos u, fun u hu ↦ ?_⟩
    have hle : S.inf' hS_ne δu ≤ δu u := Finset.inf'_le δu hu
    obtain ⟨hcR, hsep, hlt, hgt, hlog⟩ := hδu_prop u hu
    refine ⟨(closedBall_subset_closedBall hle).trans hcR, fun v hv huv ↦ ?_,
      fun hur ↦ (closedBall_subset_closedBall hle).trans (hlt hur),
      fun hru ↦ (hgt hru).mono_left (closedBall_subset_closedBall hle),
      fun z hz ↦ hlog z (ball_subset_ball hle hz)⟩
    rw [Set.disjoint_left]; intro z hzu hzv; rw [mem_closedBall, dist_eq_norm] at hzu hzv
    have h1 := hsep v hv huv; have h2 := (hδu_prop v hv).2.1 u hu huv.symm; rw [norm_sub_rev] at h2
    have htri := norm_add_le (u - z) (z - v); simp only [sub_add_sub_cancel] at htri
    rw [norm_sub_rev u z] at htri; linarith
  · exact ⟨1, zero_lt_one, fun u hu ↦ absurd ⟨u, hu⟩ hS_ne⟩

private lemma tn_cover_of_count_eq {f F : ℂ → ℂ} {R δ : ℝ} (hcb_R : closedBall (0 : ℂ) R ⊆ ball 0 1)
    (hF : AnalyticOnNhd ℂ F (ball 0 1)) (hF0 : F 0 ≠ 0) (hR_pos : 0 < R) {S Tn : Finset ℂ}
    {s : ℂ → Finset ℂ} (hs_sub : ∀ u ∈ S, s u ⊆ Tn) (hs_mem : ∀ u ∈ S, ∀ w ∈ s u, w ∈ ball u δ)
    (hTn_mem : ∀ z, z ∈ Tn ↔ z ∈ ball (0 : ℂ) R ∧ F z = 0)
    (hTn_sum : (∑ᶠ z ∈ ball (0 : ℂ) R, analyticOrderNatAt F z) = ∑ z ∈ Tn, analyticOrderNatAt F z)
    (hnR : (∑ᶠ z ∈ ball (0 : ℂ) R, analyticOrderNatAt F z) = ∑ u ∈ S, analyticOrderNatAt f u)
    (hord_u : ∀ u ∈ S, ∑ z ∈ s u, analyticOrderNatAt F z = analyticOrderNatAt f u)
    (hdisj : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (closedBall u δ) (closedBall v δ)) :
    ∀ z ∈ Tn, ∃ u ∈ S, z ∈ ball u δ := by
  intro z hz; by_contra hnot; push Not at hnot
  have hzR : z ∈ ball (0 : ℂ) R := ((hTn_mem z).mp hz).1
  have hntop : analyticOrderAt F z ≠ ⊤ :=
    (hF.mono hcb_R).analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall 0 R).isPreconnected
      (mem_closedBall_self hR_pos.le) (ball_subset_closedBall hzR)
      (by simp [(hF 0 (by simp)).analyticOrderAt_eq_zero.2 hF0])
  have hord_pos : 0 < analyticOrderNatAt F z := Nat.pos_iff_ne_zero.mpr fun h0 ↦
    ((hF z (hcb_R (ball_subset_closedBall hzR))).analyticOrderAt_eq_zero.mp
      (by rw [← Nat.cast_analyticOrderNatAt hntop, h0, Nat.cast_zero])) ((hTn_mem z).mp hz).2
  have hbiU_sum : ∑ u ∈ S, ∑ w ∈ s u, analyticOrderNatAt F w =
      ∑ w ∈ S.biUnion s, analyticOrderNatAt F w :=
    (Finset.sum_biUnion fun u hu v hv huv ↦ Finset.disjoint_left.mpr fun w hwu hwv ↦
      (hdisj u hu v hv huv).notMem_of_mem_left
        (ball_subset_closedBall (hs_mem u hu w hwu))
        (ball_subset_closedBall (hs_mem v hv w hwv))).symm
  have hz_not : z ∉ S.biUnion s := by
    simp only [Finset.mem_biUnion, not_exists]
    exact fun u ⟨hu, hzu⟩ ↦ hnot u hu (hs_mem u hu z hzu)
  have hsub : insert z (S.biUnion s) ⊆ Tn := fun w hw ↦ by
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hz
    · rcases Finset.mem_biUnion.mp hw' with ⟨u, hu, hwu⟩; exact hs_sub u hu hwu
  have hle : ∑ u ∈ S, analyticOrderNatAt f u + analyticOrderNatAt F z ≤
      ∑ u ∈ S, analyticOrderNatAt f u := calc
    _ = ∑ u ∈ S, ∑ w ∈ s u, analyticOrderNatAt F w + analyticOrderNatAt F z := by
        simp_rw [Finset.sum_congr rfl hord_u]
    _ = ∑ w ∈ insert z (S.biUnion s), analyticOrderNatAt F w := by
        rw [hbiU_sum, Finset.sum_insert hz_not, add_comm]
    _ ≤ ∑ w ∈ Tn, analyticOrderNatAt F w :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
    _ = _ := hTn_sum.symm.trans hnR
  omega

private lemma abs_sum_ord_log_sub_le_mul {f F : ℂ → ℂ} {r R δ η : ℝ} (hr0 : 0 < r) (hrR : r < R)
    (hcb_R : closedBall (0 : ℂ) R ⊆ ball 0 1) (hF : AnalyticOnNhd ℂ F (ball 0 1)) (hF0 : F 0 ≠ 0)
    (hR_pos : 0 < R) {S Tn : Finset ℂ} (hS_mem : ∀ z, z ∈ S ↔ z ∈ ball (0 : ℂ) R ∧ f z = 0)
    (hTn_mem : ∀ z, z ∈ Tn ↔ z ∈ ball (0 : ℂ) R ∧ F z = 0)
    (hTn_sum : (∑ᶠ z ∈ ball (0 : ℂ) R, analyticOrderNatAt F z) = ∑ z ∈ Tn, analyticOrderNatAt F z)
    (hnR : (∑ᶠ z ∈ ball (0 : ℂ) R, analyticOrderNatAt F z) = ∑ u ∈ S, analyticOrderNatAt f u)
    (hnu : ∀ u ∈ S, (∑ᶠ z ∈ ball u δ, analyticOrderNatAt F z) = analyticOrderNatAt f u)
    (hη : 0 ≤ η) (hδ_prop : ∀ u ∈ S, closedBall u δ ⊆ ball (0 : ℂ) R ∧
      (∀ v ∈ S, u ≠ v → Disjoint (closedBall u δ) (closedBall v δ)) ∧
      (‖u‖ < r → closedBall u δ ⊆ ball (0 : ℂ) r) ∧
      (r < ‖u‖ → Disjoint (closedBall u δ) (ball (0 : ℂ) r)) ∧
      (∀ z ∈ ball u δ, |Real.log (r / ‖z‖) - Real.log (r / ‖u‖)| ≤ η)) :
    |(∑ᶠ z ∈ ball (0 : ℂ) r, (analyticOrderNatAt F z : ℝ) * Real.log (r / ‖z‖)) -
      (∑ᶠ z ∈ ball (0 : ℂ) r, (analyticOrderNatAt f z : ℝ) * Real.log (r / ‖z‖))| ≤
      (∑ u ∈ S, (analyticOrderNatAt f u : ℝ)) * η := by
  classical
  have hord_u : ∀ u ∈ S,
      ∑ z ∈ Tn.filter (· ∈ ball u δ), analyticOrderNatAt F z = analyticOrderNatAt f u :=
    fun u hu ↦ by
      rw [← hnu u hu, finsum_analyticOrderNatAt_ball_eq_filter (s := ball u δ) hTn_mem
        (ball_subset_closedBall.trans (hδ_prop u hu).1)]
  have hTn_cover := tn_cover_of_count_eq hcb_R hF hF0 hR_pos
    (s := fun u ↦ Tn.filter (· ∈ ball u δ)) (fun _ _ ↦ Finset.filter_subset _ _)
    (fun _ _ _ hw ↦ (Finset.mem_filter.mp hw).2) hTn_mem hTn_sum hnR hord_u
    fun u hu v hv huv ↦ (hδ_prop u hu).2.1 v hv huv
  have hsum_F_r : (∑ᶠ z ∈ ball (0 : ℂ) r,
      (analyticOrderNatAt F z : ℝ) * Real.log (r / ‖z‖)) =
      ∑ u ∈ S, ∑ z ∈ Tn.filter (fun z ↦ z ∈ ball u δ ∧ z ∈ ball (0 : ℂ) r),
        (analyticOrderNatAt F z : ℝ) * Real.log (r / ‖z‖) := by
    rw [finsum_ball_ord_log_eq_sum hrR.le hTn_mem]
    have hpart : Tn.filter (· ∈ ball (0 : ℂ) r) =
        S.biUnion (fun u ↦ Tn.filter (fun z ↦ z ∈ ball u δ ∧ z ∈ ball (0 : ℂ) r)) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun ⟨h1, h2⟩ ↦ let ⟨u, hu, hzu⟩ := hTn_cover z h1; ⟨u, hu, h1, hzu, h2⟩,
        fun ⟨_, _, h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [hpart, Finset.sum_biUnion]
    exact fun u hu v hv huv ↦ Finset.disjoint_left.mpr fun z hzu hzv ↦
      ((hδ_prop u hu).2.1 v hv huv).notMem_of_mem_left
        (ball_subset_closedBall (Finset.mem_filter.mp hzu).2.1)
        (ball_subset_closedBall (Finset.mem_filter.mp hzv).2.1)
  have hsum_f_r : (∑ᶠ z ∈ ball (0 : ℂ) r,
      (analyticOrderNatAt f z : ℝ) * Real.log (r / ‖z‖)) =
      ∑ u ∈ S, (if ‖u‖ < r then (analyticOrderNatAt f u : ℝ) * Real.log (r / ‖u‖) else 0) := by
    rw [finsum_ball_ord_log_eq_sum hrR.le hS_mem, Finset.sum_filter]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [mem_ball, dist_zero_right]
  have hterm_bd : ∀ u ∈ S,
      |(∑ z ∈ Tn.filter (fun z ↦ z ∈ ball u δ ∧ z ∈ ball (0 : ℂ) r),
          (analyticOrderNatAt F z : ℝ) * Real.log (r / ‖z‖)) -
        (if ‖u‖ < r then (analyticOrderNatAt f u : ℝ) * Real.log (r / ‖u‖) else 0)| ≤
      (analyticOrderNatAt f u : ℝ) * η := fun u hu ↦ by
    rcases lt_trichotomy ‖u‖ r with hur | hur | hru
    · have hfeq : Tn.filter (fun z ↦ z ∈ ball u δ ∧ z ∈ ball (0 : ℂ) r) =
          Tn.filter (· ∈ ball u δ) := by
        ext z; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, h2, (hδ_prop u hu).2.2.1 hur (ball_subset_closedBall h2)⟩⟩
      have hcast : (analyticOrderNatAt f u : ℝ) =
          ∑ z ∈ Tn.filter (· ∈ ball u δ), (analyticOrderNatAt F z : ℝ) := by
        exact_mod_cast (hord_u u hu).symm
      simp only [hfeq, hur, ↓reduceIte, hcast, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun z hz ↦ ?_).trans_eq
        (by rw [← Finset.sum_mul, ← hcast]))
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        ((hδ_prop u hu).2.2.2.2 z (Finset.mem_filter.mp hz).2) (Nat.cast_nonneg _)
    · have hlog0 : Real.log (r / ‖u‖) = 0 := by rw [hur, div_self hr0.ne', Real.log_one]
      simp only [hur.symm.not_gt, ↓reduceIte, sub_zero]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
        (g := fun z ↦ (analyticOrderNatAt F z : ℝ) * η) fun z hz ↦ ?_).trans ?_)
      · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hbd := (hδ_prop u hu).2.2.2.2 z (Finset.mem_filter.mp hz).2.1
        rw [hlog0, sub_zero] at hbd
        exact mul_le_mul_of_nonneg_left hbd (Nat.cast_nonneg _)
      · refine (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.1⟩)
          fun _ _ _ ↦ by positivity).trans_eq ?_
        rw [← Finset.sum_mul]; congr 1; exact_mod_cast hord_u u hu
    · have hfeq : Tn.filter (fun z ↦ z ∈ ball u δ ∧ z ∈ ball (0 : ℂ) r) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun z _ ⟨hzu, hzr⟩ ↦
          ((hδ_prop u hu).2.2.2.1 hru).notMem_of_mem_left (ball_subset_closedBall hzu) hzr
      simp only [hfeq, Finset.sum_empty, hru.not_gt, ↓reduceIte, sub_zero, abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hη
  rw [hsum_F_r, hsum_f_r, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum hterm_bd).trans_eq (Finset.sum_mul S _ η).symm)

/-- **Log-circle convergence under locally uniform convergence**: if `f` and `F n` (`n : ℕ`) are
analytic on `Metric.ball 0 1`, `f 0 ≠ 0`, and `F n → f` locally uniformly on `Metric.ball 0 1`, then
for every `r ∈ (0, 1)`, `circleAverage (log ‖F n ·‖) 0 r → circleAverage (log ‖f ·‖) 0 r`.
This holds even if `f` has zeros on the circle `‖z‖ = r`. -/
theorem tendsto_circleAverage_log_norm_of_tendstoLocallyUniformlyOn
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hf : AnalyticOnNhd ℂ f (ball 0 1)) (hf0 : f 0 ≠ 0)
    (hF : ∀ n, AnalyticOnNhd ℂ (F n) (ball 0 1))
    (hconv : TendstoLocallyUniformlyOn F f atTop (ball 0 1)) :
    Tendsto (fun n ↦ circleAverage (fun z ↦ Real.log ‖F n z‖) 0 r) atTop
      (𝓝 (circleAverage (fun z ↦ Real.log ‖f z‖) 0 r)) := by
  classical
  let R₀ : ℝ := (r + 1) / 2
  have hrR₀ : r < R₀ := by simp only [R₀]; linarith
  have hR₀_lt : R₀ < 1 := by simp only [R₀]; linarith
  obtain ⟨S₀, hS₀_mem, _⟩ := (hf.mono (closedBall_subset_ball hR₀_lt))
    |>.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum (mem_closedBall_self (by linarith)) hf0
  obtain ⟨R, ⟨hrR, hRR₀⟩, hR_not_mem⟩ :=
    ((Set.Ioo_infinite hrR₀).sdiff (S₀.image (‖·‖)).finite_toSet).nonempty
  have hR_pos : 0 < R := hr0.trans hrR
  have hcb_R : closedBall (0 : ℂ) R ⊆ ball 0 1 := closedBall_subset_ball (hRR₀.trans hR₀_lt)
  have hsph_ne : ∀ z ∈ sphere (0 : ℂ) R, f z ≠ 0 := fun z hz hfz ↦ hR_not_mem <| by
    have hzn : ‖z‖ = R := by simpa [mem_sphere_iff_norm, sub_zero] using hz
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z, (hS₀_mem z).mpr
      ⟨by simpa [mem_ball, dist_zero_right, hzn] using hRR₀, hfz⟩, hzn⟩)
  obtain ⟨S, hS_mem, hS_sum⟩ := (hf.mono hcb_R).exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
    (mem_closedBall_self hR_pos.le) hf0
  have htend0 : Tendsto (fun n ↦ F n 0) atTop (𝓝 (f 0)) := hconv.tendsto_at (by simp)
  have htend_log0 : Tendsto (fun n ↦ Real.log ‖F n 0‖) atTop (𝓝 (Real.log ‖f 0‖)) :=
    (Real.continuousAt_log (norm_ne_zero_iff.mpr hf0)).tendsto.comp htend0.norm
  rw [Metric.tendsto_atTop]; intro ε hε
  let N : ℕ := ∑ u ∈ S, analyticOrderNatAt f u
  let η : ℝ := ε / (2 * ((N : ℝ) + 1))
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := exists_zero_isolation_radius hr0 hη hf0 hS_mem
  have hev_count_R : ∀ᶠ n in atTop, (∑ᶠ z ∈ ball (0 : ℂ) R, analyticOrderNatAt (F n) z) = N := by
    have hc := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_sphere (0 : ℂ) R)).mp (hconv.mono (sphere_subset_closedBall.trans hcb_R))
    exact (TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq (hf.mono hcb_R)
      (Eventually.of_forall fun n ↦ (hF n).mono hcb_R) hc hsph_ne).mono fun _ hn ↦ hn.trans hS_sum
  have hev_count_u : ∀ᶠ n in atTop, ∀ u ∈ S,
      (∑ᶠ z ∈ ball u δ, analyticOrderNatAt (F n) z) = analyticOrderNatAt f u := by
    refine S.eventually_all.mpr fun u hu ↦ ?_
    have hc_u : closedBall u δ ⊆ ball (0 : ℂ) 1 :=
      (hδ_prop u hu).1.trans (ball_subset_closedBall.trans hcb_R)
    have hsph_u : ∀ z ∈ sphere u δ, f z ≠ 0 := fun z hz hfz ↦
      ((hδ_prop u hu).2.1 z ((hS_mem z).mpr ⟨(hδ_prop u hu).1 (sphere_subset_closedBall hz), hfz⟩)
        fun heq ↦ by have := mem_sphere.mp hz; rw [← heq, dist_self] at this; linarith)
      |>.notMem_of_mem_left (sphere_subset_closedBall hz) (mem_closedBall_self hδ_pos.le)
    have hc := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_sphere u δ)).mp (hconv.mono (sphere_subset_closedBall.trans hc_u))
    have hball_f : (∑ᶠ z ∈ ball u δ, analyticOrderNatAt f z) = analyticOrderNatAt f u := by
      have hsupp : ball u δ ∩ Function.support (analyticOrderNatAt f) ⊆ ({u} : Set ℂ) :=
        fun z ⟨hzb, hzf⟩ ↦ by
          have hzS : z ∈ S := (hS_mem z).mpr ⟨(hδ_prop u hu).1 (ball_subset_closedBall hzb),
            apply_eq_zero_of_analyticOrderNatAt_ne_zero hzf⟩
          by_contra hne
          exact ((hδ_prop u hu).2.1 z hzS (Ne.symm hne)).notMem_of_mem_left
            (ball_subset_closedBall hzb) (mem_closedBall_self hδ_pos.le)
      rw [finsum_mem_eq_sum_of_subset _ (t := ({u} : Finset ℂ))
        (by simpa using hsupp) (by simp [hδ_pos]), Finset.sum_singleton]
    exact (TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq (hf.mono hc_u)
      (Eventually.of_forall fun n ↦ (hF n).mono hc_u) hc hsph_u).mono fun _ hn ↦ hn.trans hball_f
  refine eventually_atTop.mp ?_
  filter_upwards [htend0.eventually_ne hf0, hev_count_R, hev_count_u,
    htend_log0.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with n hn0 hnR hnu hnlog0
  have hcb_r : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr1
  have hdiff_avg : circleAverage (fun z ↦ Real.log ‖F n z‖) 0 r -
      circleAverage (fun z ↦ Real.log ‖f z‖) 0 r =
      (∑ᶠ z ∈ ball (0 : ℂ) r, (analyticOrderNatAt (F n) z : ℝ) * Real.log (r / ‖z‖)) -
      (∑ᶠ z ∈ ball (0 : ℂ) r, (analyticOrderNatAt f z : ℝ) * Real.log (r / ‖z‖)) +
      (Real.log ‖F n 0‖ - Real.log ‖f 0‖) := by
    linarith [circleAverage_log_norm_sub_log_zero_eq_integral_zeroCount hr0 (hf.mono hcb_r) hf0,
      circleAverage_log_norm_sub_log_zero_eq_integral_zeroCount hr0 ((hF n).mono hcb_r) hn0,
      integral_zeroCount_div_eq_finsum hr0 (hf.mono hcb_r) hf0,
      integral_zeroCount_div_eq_finsum hr0 ((hF n).mono hcb_r) hn0]
  obtain ⟨Tn, hTn_mem, hTn_sum⟩ := ((hF n).mono hcb_R)
    |>.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum (mem_closedBall_self hR_pos.le) hn0
  have hsum_bd : |(∑ᶠ z ∈ ball (0 : ℂ) r, (analyticOrderNatAt (F n) z : ℝ) * Real.log (r / ‖z‖)) -
      (∑ᶠ z ∈ ball (0 : ℂ) r, (analyticOrderNatAt f z : ℝ) * Real.log (r / ‖z‖))| < ε / 2 :=
    (abs_sum_ord_log_sub_le_mul hr0 hrR hcb_R (hF n) hn0 hR_pos hS_mem hTn_mem hTn_sum hnR hnu
      hη.le hδ_prop).trans_lt (calc (∑ u ∈ S, (analyticOrderNatAt f u : ℝ)) * η
      _ = (N : ℝ) * η := by simp [N]
      _ < ((N : ℝ) + 1) * η := mul_lt_mul_of_pos_right (lt_add_one (N : ℝ)) hη
      _ = ε / 2 := by simp only [η]; field_simp [show (N : ℝ) + 1 ≠ 0 by positivity])
  rw [Real.dist_eq, hdiff_avg]
  exact (abs_add_le _ _).trans_lt (add_lt_add hsum_bd hnlog0) |>.trans_eq (add_halves ε)

end Complex

/-! ### 2. Meromorphicity radius and reciprocal lemma -/

namespace PowerSeries

section MeromorphicityRadius

/-- A complex power series `g : ℂ⟦X⟧` is *meromorphic on `Metric.ball 0 r`* if `0 < g.radius`
and there exist `P : ℂ[X]` (`P ≠ 0`) and an analytic `h : ℂ → ℂ` on `Metric.ball 0 r` such that
`P.eval z * g.evalSeries z = h z` on some `Metric.ball 0 r₀` inside `Metric.ball 0 r` and the
convergence disc of `g`. -/
@[expose]
def IsMeromorphicOnBall (g : ℂ⟦X⟧) (r : ℝ) : Prop :=
  0 < g.radius ∧
    ∃ P : ℂ[X], P ≠ 0 ∧ ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball 0 r) ∧
      ∃ r₀ > 0, r₀ ≤ r ∧ ENNReal.ofReal r₀ ≤ g.radius ∧
        ∀ z ∈ Metric.ball 0 r₀, P.eval z * g.evalSeries z = h z

/-- Definitional unfolding of `PowerSeries.IsMeromorphicOnBall`. -/
theorem isMeromorphicOnBall_def {g : ℂ⟦X⟧} {r : ℝ} :
    g.IsMeromorphicOnBall r ↔
      0 < g.radius ∧
        ∃ P : ℂ[X], P ≠ 0 ∧ ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball 0 r) ∧
          ∃ r₀ > 0, r₀ ≤ r ∧ ENNReal.ofReal r₀ ≤ g.radius ∧
            ∀ z ∈ Metric.ball 0 r₀, P.eval z * g.evalSeries z = h z := Iff.rfl

/-- `IsMeromorphicOnBall` is antitone on positive radii. -/
theorem IsMeromorphicOnBall.mono {g : ℂ⟦X⟧} {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (hle : r₁ ≤ r₂)
    (hg : g.IsMeromorphicOnBall r₂) : g.IsMeromorphicOnBall r₁ := by
  obtain ⟨hpos, P, hP, h, hh, r₀, hr₀, _, hr₀rad, heq⟩ := hg
  exact ⟨hpos, P, hP, h, hh.mono (Metric.ball_subset_ball hle), min r₀ r₁, lt_min hr₀ h₁,
    min_le_right _ _, (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hr₀rad,
    fun z hz ↦ heq z (Metric.ball_subset_ball (min_le_left _ _) hz)⟩

/-- The *meromorphicity radius* of `g : ℂ⟦X⟧` in `ℝ≥0∞`. -/
@[expose]
noncomputable def meromorphicityRadius (g : ℂ⟦X⟧) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∃ r' : ℝ, 0 < r' ∧ r = ENNReal.ofReal r' ∧ g.IsMeromorphicOnBall r'}

/-- Definitional unfolding of `PowerSeries.meromorphicityRadius`. -/
theorem meromorphicityRadius_def (g : ℂ⟦X⟧) : g.meromorphicityRadius =
    sSup {r : ℝ≥0∞ | ∃ r' : ℝ, 0 < r' ∧ r = ENNReal.ofReal r' ∧ g.IsMeromorphicOnBall r'} :=
  rfl

private lemma onOpenDisc_of_ennreal_le_radius {g : ℂ⟦X⟧} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hle : ENNReal.ofReal r₀ ≤ g.radius) : g.OnOpenDisc r₀ := by
  rw [onOpenDisc_iff]; intro s hs hsr
  refine isRestricted_of_lt_radius (lt_of_lt_of_le ?_ hle)
  rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_of_nonneg hs.le]
  exact (ENNReal.ofReal_lt_ofReal_iff hr₀).mpr hsr

private lemma hasFPowerSeriesOnBall_evalSeries_of_le_radius {g : ℂ⟦X⟧} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hle : ENNReal.ofReal r₀ ≤ g.radius) :
    HasFPowerSeriesOnBall g.evalSeries
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n g) 0 (ENNReal.ofReal r₀) := by
  have hrad_pos : 0 < g.radius := (ENNReal.ofReal_pos.mpr hr₀).trans_le hle
  have hrad : ENNReal.ofReal r₀ ≤
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n g).radius := by
    rwa [← radius_eq_radius_ofScalars ℂ g]
  have hball := (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n g).hasFPowerSeriesOnBall
    (by rw [← radius_eq_radius_ofScalars ℂ g]; exact hrad_pos)
  have hfun : (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n g).sum = g.evalSeries := by
    ext z; exact (evalSeries_eq_ofScalarsSum g z).symm
  rw [hfun] at hball; exact hball.mono (ENNReal.ofReal_pos.mpr hr₀) hrad

/-- Every complex power series has meromorphicity radius at least its convergence radius. -/
theorem radius_le_meromorphicityRadius (g : ℂ⟦X⟧) : g.radius ≤ g.meromorphicityRadius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  by_cases hr0 : r = 0
  · subst hr0; simp
  have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
  have hle_rad : ENNReal.ofReal (r : ℝ) ≤ g.radius := by simpa using hr.le
  have hset : Metric.ball (0 : ℂ) (r : ℝ) = Metric.eball (0 : ℂ) (ENNReal.ofReal r) := by
    ext z; simp [Metric.mem_ball]
  have han : AnalyticOnNhd ℂ g.evalSeries (Metric.ball 0 (r : ℝ)) := by
    rw [hset]; exact (hasFPowerSeriesOnBall_evalSeries_of_le_radius hr_pos hle_rad).analyticOnNhd
  exact le_sSup ⟨r, hr_pos, by simp, ⟨lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hr_pos) hle_rad, 1,
    one_ne_zero, g.evalSeries, han, r, hr_pos, le_rfl, hle_rad, fun _ _ ↦ by simp⟩⟩

/-- If `g` has positive convergence radius, then `g.meromorphicityRadius > 0`. -/
theorem meromorphicityRadius_pos_of_radius_pos {g : ℂ⟦X⟧} (hg : 0 < g.radius) :
    0 < g.meromorphicityRadius :=
  lt_of_lt_of_le hg g.radius_le_meromorphicityRadius

/-- Every rational complex power series with positive convergence radius has meromorphicity
radius `⊤`. -/
theorem IsRational.meromorphicityRadius_eq_top {g : ℂ⟦X⟧} (hrat : g.IsRational)
    (hg : 0 < g.radius) : g.meromorphicityRadius = ⊤ := by
  rw [isRational_def] at hrat; obtain ⟨p, q, hq, hmul⟩ := hrat
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  by_cases hr0 : r = 0
  · subst hr0; simp
  have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
    (lt_min hg (ENNReal.ofReal_pos.mpr hr_pos))
  have h0_pos : 0 < (r₀ : ℝ) := NNReal.coe_pos.mpr (by simpa using hr₀_pos)
  have hr₀_rad : ENNReal.ofReal (r₀ : ℝ) ≤ g.radius := by
    simpa using (hr₀_lt.trans_le (min_le_left _ _)).le
  have hr₀_r : (r₀ : ℝ) ≤ (r : ℝ) := ((ENNReal.ofReal_lt_ofReal_iff hr_pos).mp
    (by simpa using hr₀_lt.trans_le (min_le_right _ _))).le
  have hq_disc : (q : ℂ⟦X⟧).OnOpenDisc (r₀ : ℝ) :=
    (TauCeti.PowerSeries.isRestricted_polynomial q (c := (r₀ : ℝ))).onOpenDisc
  have hg_disc : g.OnOpenDisc (r₀ : ℝ) := onOpenDisc_of_ennreal_le_radius h0_pos hr₀_rad
  refine le_sSup ⟨r, hr_pos, by simp, ⟨hg, q, hq, p.eval,
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) p).mono (Set.subset_univ _),
    r₀, h0_pos, hr₀_r, hr₀_rad, fun z hz ↦ ?_⟩⟩
  have hev := hq_disc.evalAt_mul hg_disc (by simpa [mem_ball, dist_zero_right] using hz)
  rw [hmul] at hev; simpa [evalSeries_eq_evalAt, evalAt_coe] using hev.symm

/-- Total pole multiplicity of the meromorphic continuation of `g` on `Metric.ball 0 r` (`⊤` when
`¬ g.IsMeromorphicOnBall r`). -/
@[expose]
noncomputable def poleCount (g : ℂ⟦X⟧) (r : ℝ) : ℕ∞ := by
  classical
  exact if h : g.IsMeromorphicOnBall r then
    let P := h.2.choose; let hfn := h.2.choose_spec.2.choose
    ((∑ᶠ z ∈ Metric.ball (0 : ℂ) r,
      (-min (MeromorphicOn.divisor (fun z ↦ hfn z / P.eval z) (Metric.ball 0 r) z) 0).toNat :
        ℕ) : ℕ∞)
  else ⊤

/-- When `g` is not meromorphic on `Metric.ball 0 r`, `g.poleCount r = ⊤`. -/
theorem poleCount_of_not_isMeromorphicOnBall {g : ℂ⟦X⟧} {r : ℝ}
    (h : ¬ g.IsMeromorphicOnBall r) : g.poleCount r = ⊤ := by
  dsimp only [poleCount]; exact dite_eq_right h

private lemma eventually_eval_ne_zero_nhdsNE {Q : ℂ[X]} (hQ : Q ≠ 0) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, Q.eval w ≠ 0 := by
  let S : Finset ℂ := Q.roots.toFinset.erase z
  have hopen : IsOpen ((S : Set ℂ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
  have hz_mem : z ∈ (S : Set ℂ)ᶜ := by simp [S]
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hopen.mem_nhds hz_mem),
    self_mem_nhdsWithin] with w hw hne hroot
  exact hw (Finset.mem_erase.mpr
    ⟨hne, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ).mpr hroot)⟩)

/-- Any polynomial-analytic witness `(P, h)` for `g.IsMeromorphicOnBall r` (`0 < r`) computes
`g.poleCount r`. -/
theorem poleCount_eq_of_isMeromorphicOnBall {g : ℂ⟦X⟧} {r : ℝ} (hr : 0 < r)
    (hg_rad : 0 < g.radius) {P : ℂ[X]} (hP : P ≠ 0) {h : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (Metric.ball 0 r)) {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀r : r₀ ≤ r)
    (hr₀rad : ENNReal.ofReal r₀ ≤ g.radius)
    (heq : ∀ z ∈ Metric.ball 0 r₀, P.eval z * g.evalSeries z = h z) :
    g.poleCount r = ((∑ᶠ z ∈ Metric.ball (0 : ℂ) r,
      (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w) (Metric.ball 0 r) z) 0).toNat :
        ℕ) : ℕ∞) := by
  have hm : g.IsMeromorphicOnBall r := ⟨hg_rad, P, hP, h, hh, r₀, hr₀, hr₀r, hr₀rad, heq⟩
  dsimp only [poleCount]; rw [dite_eq_left hm]; congr 1
  set P₁ := hm.2.choose
  have hP₁ : P₁ ≠ 0 := hm.2.choose_spec.1
  set h₁ := hm.2.choose_spec.2.choose
  have hh₁ : AnalyticOnNhd ℂ h₁ (Metric.ball 0 r) := hm.2.choose_spec.2.choose_spec.1
  obtain ⟨r₁, hr₁, _, _, heq₁⟩ := hm.2.choose_spec.2.choose_spec.2
  have hfreq : ∃ᶠ z in 𝓝[≠] 0, P₁.eval z * h z = P.eval z * h₁ z := by
    refine (eventually_nhdsWithin_of_eventually_nhds (Eventually.mono
      (Metric.ball_mem_nhds 0 (lt_min hr₀ hr₁)) fun z hz ↦ ?_)).frequently
    calc P₁.eval z * h z = P₁.eval z * (P.eval z * g.evalSeries z) := by
          rw [heq z (Metric.ball_subset_ball (min_le_left _ _) hz)]
      _ = P.eval z * (P₁.eval z * g.evalSeries z) := by ring
      _ = P.eval z * h₁ z := by rw [heq₁ z (Metric.ball_subset_ball (min_le_right _ _) hz)]
  have hid : Set.EqOn (fun z ↦ P₁.eval z * h z) (fun z ↦ P.eval z * h₁ z) (Metric.ball 0 r) :=
    (((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P₁).mono (Set.subset_univ _)).mul hh)
      |>.eqOn_of_preconnected_of_frequently_eq
        (((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P).mono (Set.subset_univ _)).mul hh₁)
        (convex_ball 0 r).isPreconnected (Metric.mem_ball_self hr) hfreq
  have hmero : MeromorphicOn (fun w ↦ h w / P.eval w) (Metric.ball 0 r) := hh.meromorphicOn.div
    ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P).mono (Set.subset_univ _)).meromorphicOn
  have hmero₁ : MeromorphicOn (fun w ↦ h₁ w / P₁.eval w) (Metric.ball 0 r) := hh₁.meromorphicOn.div
    ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P₁).mono (Set.subset_univ _)).meromorphicOn
  refine finsum_mem_congr rfl fun z hz ↦ ?_
  have hev_eq : (fun w ↦ h₁ w / P₁.eval w) =ᶠ[𝓝[≠] z] fun w ↦ h w / P.eval w := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Metric.isOpen_ball.mem_nhds hz),
      eventually_eval_ne_zero_nhdsNE hP z, eventually_eval_ne_zero_nhdsNE hP₁ z] with
      w hw hPw hP₁w
    have hidw := hid hw; dsimp only at hidw
    rw [div_eq_div_iff hP₁w hPw, mul_comm (h₁ w), ← hidw, mul_comm]
  rw [hmero₁.divisor_apply hz, hmero.divisor_apply hz, meromorphicOrderAt_congr hev_eq]

private lemma support_poleOrder_subset_roots {P : ℂ[X]} (hP : P ≠ 0) {h : ℂ → ℂ} {r r₂ : ℝ}
    [DecidablePred (· ∈ Metric.ball (0 : ℂ) r)]
    (hle : r ≤ r₂) (hh : AnalyticOnNhd ℂ h (Metric.ball 0 r₂))
    (hm : MeromorphicOn (fun w ↦ h w / P.eval w) (Metric.ball 0 r₂)) :
    Metric.ball (0 : ℂ) r ∩ Function.support (fun z ↦
      (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w) (Metric.ball 0 r₂) z) 0).toNat) ⊆
      (P.roots.toFinset.filter (· ∈ Metric.ball (0 : ℂ) r) : Set ℂ) := fun z ⟨hzb, hznz⟩ ↦ by
  have hz2 : z ∈ Metric.ball (0 : ℂ) r₂ := Metric.ball_subset_ball hle hzb
  have hPz : P.eval z = 0 := by
    by_contra hne
    have hnn : 0 ≤ MeromorphicOn.divisor (fun w ↦ h w / P.eval w) (Metric.ball 0 r₂) z := by
      rw [hm.divisor_apply hz2]
      exact WithTop.untop₀_nonneg.mpr (((hh z hz2).div ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P)
        z (Set.mem_univ _)) hne).meromorphicOrderAt_nonneg)
    simp only [Function.mem_support, ne_eq] at hznz; omega
  exact Finset.mem_coe.mpr
    (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hPz), hzb⟩)

/-- `poleCount` is monotone in the radius while `g` remains meromorphic on the larger disc. -/
theorem poleCount_mono {g : ℂ⟦X⟧} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂)
    (hg : g.IsMeromorphicOnBall r₂) : g.poleCount r₁ ≤ g.poleCount r₂ := by
  classical
  obtain ⟨hpos, P, hP, h, hh, r₀, hr₀, hr₀r₂, hr₀rad, heq⟩ := hg
  rw [poleCount_eq_of_isMeromorphicOnBall hr₁ hpos hP (hh.mono (Metric.ball_subset_ball hle))
    (lt_min hr₀ hr₁) (min_le_right _ _) ((ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hr₀rad)
    (fun z hz ↦ heq z (Metric.ball_subset_ball (min_le_left _ _) hz)),
    poleCount_eq_of_isMeromorphicOnBall (hr₁.trans_le hle) hpos hP hh hr₀ hr₀r₂ hr₀rad heq]
  norm_cast
  have hmero2 : MeromorphicOn (fun w ↦ h w / P.eval w) (Metric.ball 0 r₂) := hh.meromorphicOn.div
    ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P).mono (Set.subset_univ _)).meromorphicOn
  have hsum_eq : ∀ r ≤ r₂, (∑ᶠ z ∈ Metric.ball (0 : ℂ) r,
      (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w) (Metric.ball 0 r) z) 0).toNat) =
      ∑ z ∈ P.roots.toFinset with z ∈ Metric.ball (0 : ℂ) r,
        (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w) (Metric.ball 0 r₂) z) 0).toNat := by
    intro r hr
    have hm_r : MeromorphicOn (fun w ↦ h w / P.eval w) (Metric.ball 0 r) :=
      (hh.mono (Metric.ball_subset_ball hr)).meromorphicOn.div
        ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P).mono (Set.subset_univ _)).meromorphicOn
    have hcongr : (∑ᶠ z ∈ Metric.ball (0 : ℂ) r,
        (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w) (Metric.ball 0 r) z) 0).toNat) =
        ∑ᶠ z ∈ Metric.ball (0 : ℂ) r,
          (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w) (Metric.ball 0 r₂) z) 0).toNat :=
      finsum_mem_congr rfl fun z hz ↦ by
        rw [hm_r.divisor_apply hz, hmero2.divisor_apply (Metric.ball_subset_ball hr hz)]
    rw [hcongr]
    exact finsum_mem_eq_sum_of_subset _ (support_poleOrder_subset_roots hP hr hh hmero2)
      fun z hz ↦ (Finset.mem_filter.mp hz).2
  rw [hsum_eq r₁ hle, hsum_eq r₂ le_rfl]
  exact Finset.sum_le_sum_of_subset fun z hz ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
      Metric.ball_subset_ball hle (Finset.mem_filter.mp hz).2⟩

/-- Largest radius (in `ℝ≥0∞`) on which `g` is meromorphic with at most `n` poles. -/
@[expose]
noncomputable def meromorphicPoleRadius (g : ℂ⟦X⟧) (n : ℕ) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∃ r' : ℝ,
    0 < r' ∧ r = ENNReal.ofReal r' ∧ g.IsMeromorphicOnBall r' ∧ g.poleCount r' ≤ n}

/-- Definitional unfolding of `PowerSeries.meromorphicPoleRadius`. -/
theorem meromorphicPoleRadius_def (g : ℂ⟦X⟧) (n : ℕ) : g.meromorphicPoleRadius n =
    sSup {r : ℝ≥0∞ | ∃ r' : ℝ, 0 < r' ∧ r = ENNReal.ofReal r' ∧
      g.IsMeromorphicOnBall r' ∧ g.poleCount r' ≤ n} := rfl

/-- `meromorphicPoleRadius` is monotone in the pole-count bound `n`. -/
theorem meromorphicPoleRadius_mono (g : ℂ⟦X⟧) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    g.meromorphicPoleRadius n₁ ≤ g.meromorphicPoleRadius n₂ :=
  sSup_le fun _ ⟨r', hr', hreq, hm, hcnt⟩ ↦
    le_sSup ⟨r', hr', hreq, hm, hcnt.trans (Nat.cast_le.mpr hn)⟩

/-- For every `n : ℕ`, `g.meromorphicPoleRadius n ≤ g.meromorphicityRadius`. -/
theorem meromorphicPoleRadius_le_meromorphicityRadius (g : ℂ⟦X⟧) (n : ℕ) :
    g.meromorphicPoleRadius n ≤ g.meromorphicityRadius :=
  sSup_le fun _ ⟨r', hr', hreq, hm, _⟩ ↦ le_sSup ⟨r', hr', hreq, hm⟩

private lemma infinite_circle_pos {R : ℝ} (hR : 0 < R) : {z : ℂ | ‖z‖ = R}.Infinite := by
  let γ : ℝ → ℂ := fun t ↦ (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  have hsub : γ '' Set.Icc 0 1 ⊆ {z : ℂ | ‖z‖ = R} := by
    rintro _ ⟨t, -, rfl⟩
    simp [γ, Complex.norm_real, Real.norm_of_nonneg hR.le, Complex.norm_exp_ofReal_mul_I]
  have hinj : Set.InjOn γ (Set.Icc 0 1) := fun s hs t ht hst ↦ by
    have him := congrArg Complex.im hst
    simp only [γ, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im] at him
    have hmono : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := fun x hx ↦
      ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_gt_three]⟩
    exact Real.strictMonoOn_sin.injOn (hmono hs) (hmono ht) (mul_left_cancel₀ hR.ne' him)
  exact ((Set.Icc_infinite (zero_lt_one' ℝ)).image hinj).mono hsub

/-- Any complex power series with convergence radius `R` and natural boundary on `{‖z‖ = R}` has
meromorphicity radius `ENNReal.ofReal R`. -/
theorem HasNaturalBoundary.meromorphicityRadius_eq {f : ℂ⟦X⟧} {R : ℝ}
    (hfR : f.HasConvergenceRadius R) (hfnb : f.HasNaturalBoundary) :
    f.meromorphicityRadius = ENNReal.ofReal R := by
  refine le_antisymm ?_ (hfR.radius_eq ▸ f.radius_le_meromorphicityRadius)
  by_contra hlt; push Not at hlt
  obtain ⟨r_mid, hRr, hmr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  obtain ⟨r_w, ⟨r', hr', hreq, hm⟩, hlt_w⟩ := lt_sSup_iff.mp hmr; subst hreq
  have hrR' : R < r' := (ENNReal.ofReal_lt_ofReal_iff hr').mp (hRr.trans hlt_w)
  obtain ⟨_, P, hP, h, hh, r₀, hr₀, _, _, heq⟩ := hm
  have hfreq : ∃ᶠ z in 𝓝[≠] 0, P.eval z * f.evalSeries z = h z :=
    (eventually_nhdsWithin_of_eventually_nhds
      (Eventually.mono (Metric.ball_mem_nhds 0 hr₀) heq)).frequently
  have hid : Set.EqOn (fun z ↦ P.eval z * f.evalSeries z) h (Metric.ball 0 R) :=
    (((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P).mono (Set.subset_univ _)).mul
      hfR.analyticOnNhd_ball).eqOn_of_preconnected_of_frequently_eq
      (hh.mono (Metric.ball_subset_ball hrR'.le)) (convex_ball 0 R).isPreconnected
      (Metric.mem_ball_self hfR.pos) hfreq
  obtain ⟨z₀, hz₀_norm, hz₀_nroot⟩ :=
    (infinite_circle_pos hfR.pos).exists_notMem_finset P.roots.toFinset
  have hPz₀ : P.eval z₀ ≠ 0 := fun hz ↦
    hz₀_nroot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hz))
  have hcont : f.HasAnalyticContinuationAt R z₀ := by
    rw [hasAnalyticContinuationAt_def]
    refine ⟨Metric.ball 0 r' ∩ {z | P.eval z ≠ 0}, fun z ↦ h z / P.eval z,
      Metric.isOpen_ball.inter (isOpen_ne.preimage P.continuous),
      ⟨by rw [Metric.mem_ball, dist_zero_right, show ‖z₀‖ = R from hz₀_norm]; exact hrR', hPz₀⟩,
      (hh.mono Set.inter_subset_left).div
        ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P).mono (Set.subset_univ _)) fun _ hz ↦ hz.2,
      fun z ⟨hzU, hzB⟩ ↦ by rw [div_eq_iff hzU.2, mul_comm]; exact (hid hzB).symm⟩
  rw [hasNaturalBoundary_def] at hfnb; obtain ⟨R', hR', hnb⟩ := hfnb
  have hReq : R = R' := hfR.unique hR'; subst hReq; exact hnb z₀ hz₀_norm hcont

private lemma exists_ball_evalSeries_inv_eq {f : ℂ⟦X⟧} {R : ℝ}
    (hf0 : f.coeff 0 ≠ 0) (hfR : f.HasConvergenceRadius R) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ < R ∧ ENNReal.ofReal r₁ ≤ (f⁻¹).radius ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r₁,
        f.evalSeries z ≠ 0 ∧ (f⁻¹).evalSeries z = (f.evalSeries z)⁻¹ := by
  let g_inv : ℂ → ℂ := fun z ↦ (f.evalSeries z)⁻¹
  have hf_an0 := hfR.analyticOnNhd_ball 0 (Metric.mem_ball_self hfR.pos)
  have hf_ev0 : f.evalSeries 0 ≠ 0 := by simpa [evalSeries_at_zero] using hf0
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.nhds_basis_ball.eventually_iff.mp
    ((hf_an0.inv hf_ev0).eventually_analyticAt.and (hf_an0.continuousAt.eventually_ne hf_ev0))
  let r₁ : ℝ := min r₀ (R / 2)
  have hr₁_pos : 0 < r₁ := lt_min hr₀_pos (half_pos hfR.pos)
  have hr₁_ltR : r₁ < R := (min_le_right _ _).trans_lt (half_lt_self hfR.pos)
  have hr₀_sub := Metric.ball_subset_ball (x := (0 : ℂ)) (min_le_left r₀ (R / 2))
  have hginv_an : AnalyticOnNhd ℂ g_inv (Metric.ball 0 r₁) := fun z hz ↦ (hr₀_ball (hr₀_sub hz)).1
  have hf_ne_r₁ : ∀ z ∈ Metric.ball 0 r₁, f.evalSeries z ≠ 0 := fun z hz ↦ (hr₀_ball (hr₀_sub hz)).2
  let T : ℂ⟦X⟧ := mk fun n ↦ (Nat.factorial n : ℂ)⁻¹ * iteratedDeriv n g_inv 0
  have hT_hasSum : ∀ z ∈ Metric.ball 0 r₁, HasSum (fun n ↦ coeff n T * z ^ n) (g_inv z) :=
    fun z hz ↦ (Complex.hasSum_taylorSeries_on_ball hginv_an.differentiableOn hz).congr_fun
      fun n ↦ by simp only [T, coeff_mk, sub_zero, smul_eq_mul]; ring
  have hr₁_le_T : ENNReal.ofReal r₁ ≤ T.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun s hs ↦ ?_
    have hs_lt : (s : ℝ) < r₁ := (ENNReal.ofReal_lt_ofReal_iff hr₁_pos).mp (by simpa using hs)
    have hlim : Tendsto (fun n ↦ ‖coeff n T * (s : ℂ) ^ n‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using (hT_hasSum (s : ℂ)
        (by simpa [Metric.mem_ball, dist_zero_right] using hs_lt)).summable.tendsto_atTop_zero.norm
    simpa using le_radius_of_isRestricted ((PowerSeries.isRestricted_iff' (s : ℝ) T).mpr
      (hlim.congr fun n ↦ by simp [norm_pow]))
  have hT_disc : T.OnOpenDisc r₁ := onOpenDisc_of_ennreal_le_radius hr₁_pos hr₁_le_T
  have hf_disc : f.OnOpenDisc r₁ := hfR.onOpenDisc.mono hr₁_ltR.le
  have hTf_eq : T * f = 1 := by
    have hr₁_le_Tf : ENNReal.ofReal r₁ ≤ (T * f).radius := ENNReal.le_of_forall_nnreal_lt fun s hs ↦
      by
        have hs_lt : (s : ℝ) < r₁ := (ENNReal.ofReal_lt_ofReal_iff hr₁_pos).mp (by simpa using hs)
        simpa using le_radius_of_isRestricted ((hT_disc.mul hf_disc).isRestricted
          (r := (s : ℝ)) (by simpa [abs_of_nonneg s.2] using hs_lt))
    have h1_coe : (1 : ℂ⟦X⟧) = ((1 : ℂ[X]) : ℂ⟦X⟧) := by simp
    have hev1 : (T * f).evalSeries =ᶠ[𝓝 0] (1 : ℂ⟦X⟧).evalSeries :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr₁_pos) fun z hz ↦ by
        rw [evalSeries_eq_evalAt, hT_disc.evalAt_mul hf_disc
          (by simpa [Metric.mem_ball, dist_zero_right] using hz), ← evalSeries_eq_evalAt,
          ← evalSeries_eq_evalAt, evalSeries_def, (hT_hasSum z hz).tsum_eq,
          inv_mul_cancel₀ (hf_ne_r₁ z hz), h1_coe, evalSeries_coe]; simp
    ext n; exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
      (((hasFPowerSeriesOnBall_evalSeries_of_le_radius hr₁_pos hr₁_le_Tf).hasFPowerSeriesAt.congr
        hev1).eq_formalMultilinearSeries (hasFPowerSeriesOnBall_evalSeries_of_le_radius
          (g := (1 : ℂ⟦X⟧)) hr₁_pos (by rw [h1_coe, radius_coe]; exact le_top)).hasFPowerSeriesAt))
      n
  have hT_eq_inv : T = f⁻¹ := (eq_inv_iff_mul_eq_one (by simpa using hf0)).mpr hTf_eq
  refine ⟨r₁, hr₁_pos, hr₁_ltR, hT_eq_inv ▸ hr₁_le_T, fun z hz ↦ ⟨hf_ne_r₁ z hz, ?_⟩⟩
  rw [← hT_eq_inv, evalSeries_def, (hT_hasSum z hz).tsum_eq]

private lemma eqOn_poly_mul_evalSeries_of_inv {f : ℂ⟦X⟧} {R R' r₁ r₂ : ℝ}
    (hfR : f.HasConvergenceRadius R) (hR'0 : 0 < R') (hR'R : R' ≤ R) (hr₁ : 0 < r₁)
    (heval₁ : ∀ z ∈ Metric.ball (0 : ℂ) r₁,
      f.evalSeries z ≠ 0 ∧ (f⁻¹).evalSeries z = (f.evalSeries z)⁻¹)
    {P : ℂ[X]} {h : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h (Metric.ball 0 R')) (hr₂ : 0 < r₂)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) r₂, P.eval z * (f⁻¹).evalSeries z = h z) :
    Set.EqOn P.eval (fun z ↦ h z * f.evalSeries z) (Metric.ball 0 R') := by
  have hfreq : ∃ᶠ z in 𝓝[≠] 0, P.eval z = h z * f.evalSeries z := by
    refine (eventually_nhdsWithin_of_eventually_nhds (Eventually.mono
      (Metric.ball_mem_nhds 0 (lt_min hr₁ hr₂)) fun z hz ↦ ?_)).frequently
    have hz1 := Metric.ball_subset_ball (min_le_left _ _) hz
    have hmul := heq z (Metric.ball_subset_ball (min_le_right _ _) hz)
    rw [(heval₁ z hz1).2] at hmul
    have hfz := (heval₁ z hz1).1
    calc P.eval z = (P.eval z * (f.evalSeries z)⁻¹) * f.evalSeries z := by field_simp [hfz]
      _ = h z * f.evalSeries z := by rw [hmul]
  exact ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P).mono (Set.subset_univ _))
    |>.eqOn_of_preconnected_of_frequently_eq
      (hh.mul (hfR.analyticOnNhd_ball.mono (Metric.ball_subset_ball hR'R)))
      (convex_ball 0 R').isPreconnected (Metric.mem_ball_self hR'0) hfreq

/-- For `f : ℂ⟦X⟧` with `f.coeff 0 ≠ 0` and convergence radius `R`, `f⁻¹` is meromorphic on
`Metric.ball 0 r` for every `0 < r < R`. -/
theorem isMeromorphicOnBall_inv_of_lt {f : ℂ⟦X⟧} {R r : ℝ}
    (hf0 : f.coeff 0 ≠ 0) (hfR : f.HasConvergenceRadius R) (hr0 : 0 < r) (hrR : r < R) :
    (f⁻¹).IsMeromorphicOnBall r := by
  obtain ⟨r₁, hr₁_pos, _, hrad_inv, heval₁⟩ := exists_ball_evalSeries_inv_eq hf0 hfR
  have hf_ev0 : f.evalSeries 0 ≠ 0 := by simpa [evalSeries_at_zero] using hf0
  let r' : ℝ := (r + R) / 2
  have hrr' : r < r' := by dsimp only [r']; linarith
  have hr'_ltR : r' < R := by dsimp only [r']; linarith
  have hcb_r' : Metric.closedBall (0 : ℂ) r' ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball hr'_ltR
  obtain ⟨S, hS_mem, _⟩ := (hfR.analyticOnNhd_ball.mono hcb_r')
    |>.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
      (Metric.mem_closedBall_self (by linarith)) hf_ev0
  let P : ℂ[X] := ∏ u ∈ S, (Polynomial.X - Polynomial.C u) ^ analyticOrderNatAt f.evalSeries u
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ ↦
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero u)
  let q : ℂ → ℂ := fun z ↦ P.eval z / f.evalSeries z
  let h := toMeromorphicNFOn q (Metric.ball 0 r')
  have hP_an (z : ℂ) : AnalyticAt ℂ P.eval z :=
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P) z (Set.mem_univ _)
  have hq_mero : MeromorphicOn q (Metric.ball 0 r') :=
    ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P).mono (Set.subset_univ _)).meromorphicOn.div
      (hfR.analyticOnNhd_ball.mono (Metric.ball_subset_ball hr'_ltR.le)).meromorphicOn
  have hdiv_nn : 0 ≤ MeromorphicOn.divisor h (Metric.ball 0 r') := by
    rw [MeromorphicOn.divisor_of_toMeromorphicNFOn hq_mero]
    intro z; by_cases hz : z ∈ Metric.ball (0 : ℂ) r'
    · simp only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply,
        hq_mero.divisor_apply hz, WithTop.untop₀_nonneg]
      by_cases hfz : f.evalSeries z = 0
      · have hzS : z ∈ S := (hS_mem z).mpr ⟨hz, hfz⟩
        have hf_ntop : analyticOrderAt f.evalSeries z ≠ ⊤ :=
          (hfR.analyticOnNhd_ball.mono hcb_r').analyticOrderAt_ne_top_of_isPreconnected
            (convex_closedBall 0 r').isPreconnected (Metric.mem_closedBall_self (by linarith))
            (Metric.ball_subset_closedBall hz) (by simp [(hfR.analyticOnNhd_ball 0
              (Metric.mem_ball_self hfR.pos)).analyticOrderAt_eq_zero.2 hf_ev0])
        obtain ⟨g₀, hg₀_an, hg₀_ne, hg₀_eq⟩ := (hfR.analyticOnNhd_ball z
          (Metric.ball_subset_ball hr'_ltR.le hz)).analyticOrderAt_ne_top.mp hf_ntop
        let Q : ℂ[X] :=
          ∏ u ∈ S.erase z, (Polynomial.X - Polynomial.C u) ^ analyticOrderNatAt f.evalSeries u
        have hP_eq : P = (Polynomial.X - Polynomial.C z) ^
            analyticOrderNatAt f.evalSeries z * Q := (Finset.mul_prod_erase S _ hzS).symm
        have hq_ne_eq : q =ᶠ[𝓝[≠] z] fun w ↦ Q.eval w / g₀ w := by
          filter_upwards [eventually_nhdsWithin_of_eventually_nhds hg₀_eq,
            self_mem_nhdsWithin] with w hw hne
          simp only [q, hP_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C, hw, smul_eq_mul]
          field_simp [pow_ne_zero _ (sub_ne_zero.mpr hne)]
        rw [meromorphicOrderAt_congr hq_ne_eq]
        exact (((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) Q) z
          (Set.mem_univ _)).div hg₀_an hg₀_ne).meromorphicOrderAt_nonneg
      · exact ((hP_an z).div
          (hfR.analyticOnNhd_ball z (Metric.ball_subset_ball hr'_ltR.le hz))
          hfz).meromorphicOrderAt_nonneg
    · simp [hz]
  have hh_an : AnalyticOnNhd ℂ h (Metric.ball 0 r) :=
    ((meromorphicNFOn_toMeromorphicNFOn q (Metric.ball 0 r')).divisor_nonneg_iff_analyticOnNhd.mp
      hdiv_nn).mono (Metric.ball_subset_ball hrr'.le)
  refine ⟨(ENNReal.ofReal_pos.mpr hr₁_pos).trans_le hrad_inv, P, hP_ne, h, hh_an, min r₁ r,
    lt_min hr₁_pos hr0, min_le_right _ _, (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans
      hrad_inv, fun z hz ↦ ?_⟩
  have hz1 : z ∈ Metric.ball (0 : ℂ) r₁ := Metric.ball_subset_ball (min_le_left _ _) hz
  have hzr' : z ∈ Metric.ball (0 : ℂ) r' :=
    Metric.ball_subset_ball ((min_le_right _ _).trans hrr'.le) hz
  have hhq_eq : h z = q z := ((hh_an z (Metric.ball_subset_ball (min_le_right _ _)
    hz)).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE ((hP_an z).div
      (hfR.analyticOnNhd_ball z (Metric.ball_subset_ball hr'_ltR.le hzr'))
      (heval₁ z hz1).1).continuousAt).mp
      (hq_mero.toMeromorphicNFOn_eq_self_on_nhdsNE hzr') |>.eq_of_nhds
  rw [hhq_eq, (heval₁ z hz1).2]; simp [q, div_eq_mul_inv]

/-- On any disc `Metric.ball 0 r` (`0 < r ≤ R`) where `f⁻¹` is meromorphic, `(f⁻¹).poleCount r`
equals `Complex.zeroCount f.evalSeries r`. -/
theorem poleCount_inv_eq_zeroCount_of_isMeromorphicOnBall {f : ℂ⟦X⟧} {R r : ℝ}
    (hf0 : f.coeff 0 ≠ 0) (hfR : f.HasConvergenceRadius R) (hr0 : 0 < r) (hrR : r ≤ R)
    (hm : (f⁻¹).IsMeromorphicOnBall r) :
    (f⁻¹).poleCount r = (Complex.zeroCount f.evalSeries r : ℕ∞) := by
  obtain ⟨hinv_rad, P, hP, h, hh, r₀, hr₀, hr₀r, hr₀rad, heq⟩ := hm
  obtain ⟨r₁, hr₁, _, _, heval₁⟩ := exists_ball_evalSeries_inv_eq hf0 hfR
  have hid := eqOn_poly_mul_evalSeries_of_inv hfR hr0 hrR hr₁ heval₁ hh hr₀ heq
  have hmero : MeromorphicOn (fun w ↦ h w / P.eval w) (Metric.ball 0 r) := hh.meromorphicOn.div
    ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P).mono (Set.subset_univ _)).meromorphicOn
  have hf_ev0 : f.evalSeries 0 ≠ 0 := by simpa [evalSeries_at_zero] using hf0
  rw [poleCount_eq_of_isMeromorphicOnBall hr0 hinv_rad hP hh hr₀ hr₀r hr₀rad heq,
    Complex.zeroCount_def]
  congr 1; refine finsum_mem_congr rfl fun z hz ↦ ?_
  have hzR : z ∈ Metric.ball (0 : ℂ) R := Metric.ball_subset_ball hrR hz
  have hf_an_z : AnalyticAt ℂ f.evalSeries z := hfR.analyticOnNhd_ball z hzR
  have hf_ntop : analyticOrderAt f.evalSeries z ≠ ⊤ :=
    hfR.analyticOnNhd_ball.analyticOrderAt_ne_top_of_isPreconnected
      (convex_ball 0 R).isPreconnected (Metric.mem_ball_self hfR.pos) hzR
      (by simp [(hfR.analyticOnNhd_ball 0
        (Metric.mem_ball_self hfR.pos)).analyticOrderAt_eq_zero.2 hf_ev0])
  obtain ⟨g₀, hg₀_an, hg₀_ne, hg₀_eq⟩ := hf_an_z.analyticOrderAt_ne_top.mp hf_ntop
  have hev_eq : (fun w ↦ h w / P.eval w) =ᶠ[𝓝[≠] z] fun w ↦ (f.evalSeries w)⁻¹ := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Metric.isOpen_ball.mem_nhds hz),
      eventually_eval_ne_zero_nhdsNE hP z, eventually_nhdsWithin_of_eventually_nhds hg₀_eq,
      eventually_nhdsWithin_of_eventually_nhds (hg₀_an.continuousAt.eventually_ne hg₀_ne),
      self_mem_nhdsWithin] with w hw hPw hweq hgw hne
    have hfw : f.evalSeries w ≠ 0 := by
      rw [hweq, smul_eq_mul]; exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hne)) hgw
    have hidw := hid hw; dsimp only at hidw
    rw [div_eq_iff hPw, hidw, mul_comm (h w), inv_mul_cancel_left₀ hfw]
  have hord : meromorphicOrderAt (fun w ↦ h w / P.eval w) z =
      ((-(analyticOrderNatAt f.evalSeries z : ℤ) : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_congr hev_eq,
      show (fun w ↦ (f.evalSeries w)⁻¹) = f.evalSeries⁻¹ from rfl,
      meromorphicOrderAt_inv, hf_an_z.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hf_ntop]
    rfl
  rw [hmero.divisor_apply hz, hord, WithTop.untop₀_coe, min_eq_left (by omega)]; omega

/-- For `f : ℂ⟦X⟧` with `f.coeff 0 ≠ 0`, convergence radius `R`, and `0 < r < R`,
`(f⁻¹).poleCount r = Complex.zeroCount f.evalSeries r`. -/
theorem poleCount_inv_eq_zeroCount_of_lt {f : ℂ⟦X⟧} {R r : ℝ}
    (hf0 : f.coeff 0 ≠ 0) (hfR : f.HasConvergenceRadius R) (hr0 : 0 < r) (hrR : r < R) :
    (f⁻¹).poleCount r = (Complex.zeroCount f.evalSeries r : ℕ∞) :=
  poleCount_inv_eq_zeroCount_of_isMeromorphicOnBall hf0 hfR hr0 hrR.le
    (isMeromorphicOnBall_inv_of_lt hf0 hfR hr0 hrR)

/-- If `f.coeff 0 ≠ 0`, `f.HasConvergenceRadius R`, and `(f⁻¹).meromorphicityRadius` equals
`ENNReal.ofReal R`, then for every `n : ℕ`, `(f⁻¹).meromorphicPoleRadius n` equals the supremum
of `ENNReal.ofReal r'` over `r' ∈ (0, R)` with `Complex.zeroCount f.evalSeries r' ≤ n`. -/
theorem meromorphicPoleRadius_inv_eq_sSup_zeroCount {f : ℂ⟦X⟧} {R : ℝ}
    (hf0 : f.coeff 0 ≠ 0) (hfR : f.HasConvergenceRadius R)
    (hm : (f⁻¹).meromorphicityRadius = ENNReal.ofReal R) (n : ℕ) :
    (f⁻¹).meromorphicPoleRadius n =
      sSup {r : ℝ≥0∞ | ∃ r' : ℝ, 0 < r' ∧ r' < R ∧ r = ENNReal.ofReal r' ∧
        Complex.zeroCount f.evalSeries r' ≤ n} := by
  refine le_antisymm (sSup_le fun r ⟨r', hr'0, hreq, hmero, hcnt⟩ ↦ ?_)
    (sSup_le fun r ⟨r', hr'0, hr'R, hreq, hcnt⟩ ↦ le_sSup ⟨r', hr'0, hreq,
      isMeromorphicOnBall_inv_of_lt hf0 hfR hr'0 hr'R, by
        rw [poleCount_inv_eq_zeroCount_of_lt hf0 hfR hr'0 hr'R]; exact_mod_cast hcnt⟩)
  have hr'_le_mer : ENNReal.ofReal r' ≤ (f⁻¹).meromorphicityRadius :=
    le_sSup ⟨r', hr'0, rfl, hmero⟩
  rw [hm, ENNReal.ofReal_le_ofReal_iff hfR.pos.le] at hr'_le_mer
  rcases lt_or_eq_of_le hr'_le_mer with hr'R | hr'R
  · rw [poleCount_inv_eq_zeroCount_of_lt hf0 hfR hr'0 hr'R, Nat.cast_le] at hcnt
    exact le_sSup ⟨r', hr'0, hr'R, hreq, hcnt⟩
  · subst hreq; rw [hr'R]; refine ENNReal.le_of_forall_nnreal_lt fun t ht ↦ ?_
    let r₁ : ℝ := max (t : ℝ) (R / 2)
    have hr₁_pos : 0 < r₁ := lt_max_of_lt_right (half_pos hfR.pos)
    have hr₁_ltR : r₁ < R := max_lt ((ENNReal.ofReal_lt_ofReal_iff hfR.pos).mp (by simpa using ht))
      (half_lt_self hfR.pos)
    have hcnt₁ : (f⁻¹).poleCount r₁ ≤ n :=
      (poleCount_mono hr₁_pos (hr₁_ltR.le.trans hr'R.symm.le) hmero).trans hcnt
    rw [poleCount_inv_eq_zeroCount_of_lt hf0 hfR hr₁_pos hr₁_ltR, Nat.cast_le] at hcnt₁
    have ht_le : (t : ℝ≥0∞) ≤ ENNReal.ofReal r₁ :=
      ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_le_ofReal (le_max_left (t : ℝ) (R / 2))
    exact ht_le.trans (le_sSup ⟨r₁, hr₁_pos, hr₁_ltR, rfl, hcnt₁⟩)

/-- **Reciprocal meromorphicity radius**: if `f : ℂ⟦X⟧` has `f.coeff 0 ≠ 0`, convergence radius `1`,
and natural boundary on `{‖z‖ = 1}`, then `(f⁻¹).meromorphicityRadius = 1`. -/
theorem meromorphicityRadius_inv_eq_one_of_hasNaturalBoundary {f : ℂ⟦X⟧}
    (hf0 : f.coeff 0 ≠ 0) (hf1 : f.HasConvergenceRadius 1) (hfnb : f.HasNaturalBoundary) :
    (f⁻¹).meromorphicityRadius = 1 := by
  obtain ⟨r₁, hr₁_pos, hr₁_lt1, _, heval₁⟩ := exists_ball_evalSeries_inv_eq hf0 hf1
  refine le_antisymm ?_ (ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_)
  · by_contra hlt; push Not at hlt
    obtain ⟨r_w, ⟨r, hr_pos, hreq, hm⟩, hr_gt⟩ := lt_sSup_iff.mp hlt; subst hreq
    have hr1 : 1 < r := (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp (by simpa using hr_gt)
    obtain ⟨_, P, hP, h, hh, r₂, hr₂, _, _, heq⟩ := hm
    let r₃ := min r₁ r₂; have hr₃_pos : 0 < r₃ := lt_min hr₁_pos hr₂
    have hid := eqOn_poly_mul_evalSeries_of_inv hf1 zero_lt_one le_rfl hr₁_pos heval₁
      (hh.mono (Metric.ball_subset_ball hr1.le)) hr₂ heq
    have h_nz : ∃ w ∈ Metric.ball (0 : ℂ) r, h w ≠ 0 := by
      by_contra hzero; push Not at hzero
      have hP_zero : ∀ z ∈ Metric.ball (0 : ℂ) r₃, P.eval z = 0 := fun z hz ↦ by
        have hidz := hid (Metric.ball_subset_ball ((min_le_left _ _).trans hr₁_lt1.le) hz)
        dsimp only at hidz
        rw [hidz, hzero z (Metric.ball_subset_ball ((min_le_left _ _).trans
          (hr₁_lt1.le.trans hr1.le)) hz), zero_mul]
      have hinf : (Metric.ball (0 : ℂ) r₃).Infinite :=
        ((Set.Ioo_infinite hr₃_pos).image (f := fun t : ℝ ↦ (t : ℂ))
          fun _ _ _ _ h ↦ by simpa using h).mono
          (by rintro _ ⟨t, ht, rfl⟩; simp [Metric.mem_ball, Real.norm_of_nonneg ht.1.le, ht.2])
      obtain ⟨z, hz_ball, hz_nroot⟩ := hinf.exists_notMem_finset P.roots.toFinset
      exact hz_nroot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (hP_zero z hz_ball)))
    obtain ⟨w, hw_ball, hhw⟩ := h_nz
    have hw_lt : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw_ball
    let R₂ : ℝ := max ((1 + r) / 2) ((‖w‖ + r) / 2)
    have h1R₂ : 1 < R₂ := lt_max_of_lt_left (by linarith)
    obtain ⟨S_h, hS_h_mem, _⟩ := (hh.mono (Metric.closedBall_subset_ball (max_lt (by linarith)
      (by linarith)))).exists_finset_finsum_analyticOrderNatAt_ball_eq_sum (by
        simp only [Metric.mem_closedBall, dist_zero_right]
        exact (le_of_lt (by linarith : ‖w‖ < (‖w‖ + r) / 2)).trans (le_max_right _ _) :
        w ∈ Metric.closedBall (0 : ℂ) R₂) hhw
    obtain ⟨z₀, hz₀_norm, hz₀_not⟩ := (infinite_circle_pos zero_lt_one).exists_notMem_finset S_h
    have hhz₀ : h z₀ ≠ 0 := fun hz ↦ hz₀_not ((hS_h_mem z₀).mpr
      ⟨by rw [Metric.mem_ball, dist_zero_right, hz₀_norm]; exact h1R₂, hz⟩)
    have hcont : f.HasAnalyticContinuationAt 1 z₀ := by
      rw [hasAnalyticContinuationAt_def]
      refine ⟨Metric.ball 0 r ∩ h ⁻¹' {0}ᶜ, fun z ↦ P.eval z / h z,
        hh.continuousOn.isOpen_inter_preimage Metric.isOpen_ball isOpen_compl_singleton,
        ⟨by rw [Metric.mem_ball, dist_zero_right, hz₀_norm]; exact hr1, hhz₀⟩,
        ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P).mono (Set.subset_univ _)).div
          (hh.mono Set.inter_subset_left) fun _ hz ↦ hz.2,
        fun z ⟨hzU, hzB⟩ ↦ by rw [div_eq_iff hzU.2, mul_comm]; exact hid hzB⟩
    rw [hasNaturalBoundary_def] at hfnb; obtain ⟨R', hR', hnb⟩ := hfnb
    have hReq : (1 : ℝ) = R' := hf1.unique hR'; subst hReq; exact hnb z₀ hz₀_norm hcont
  · by_cases hr0 : r = 0
    · subst hr0; simp
    have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
    have hr_lt1 : (r : ℝ) < 1 := by simpa using hr
    exact le_sSup ⟨r, hr_pos, by simp, isMeromorphicOnBall_inv_of_lt hf0 hf1 hr_pos hr_lt1⟩

/-- **Witness**: the geometric series has meromorphicity radius `⊤`. -/
theorem meromorphicityRadius_geomSeries : geomSeries.meromorphicityRadius = ⊤ :=
  isRational_geomSeries.meromorphicityRadius_eq_top
    (by rw [hasConvergenceRadius_geomSeries.radius_eq]; norm_num)

/-- **Witness**: Mahler's series has meromorphicity radius `1`. -/
theorem meromorphicityRadius_mahlerSeries : mahlerSeries.meromorphicityRadius = 1 := by
  simpa using
    hasNaturalBoundary_mahlerSeries.meromorphicityRadius_eq hasConvergenceRadius_mahlerSeries

private lemma hasConvergenceRadius_one_add_mahlerSeries :
    (1 + mahlerSeries).HasConvergenceRadius 1 := by
  rw [hasConvergenceRadius_def]
  have h1s (z : ℂ) : Summable fun n : ℕ ↦ coeff n (1 : ℂ⟦X⟧) * z ^ n :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp [coeff_one, show n ≠ 0 from by simpa using hn]
  refine ⟨zero_lt_one, fun z hz ↦ ?_, fun z hz hsum ↦ ?_⟩
  · simpa [map_add, add_mul] using
      (h1s z).add (hasConvergenceRadius_mahlerSeries.summable_of_norm_lt hz)
  · exact hasConvergenceRadius_mahlerSeries.not_summable_of_lt_norm hz
      ((hsum.sub (h1s z)).congr fun n ↦ by simp [map_add, add_mul])

private lemma hasNaturalBoundary_one_add_mahlerSeries :
    (1 + mahlerSeries).HasNaturalBoundary := by
  rw [hasNaturalBoundary_def]
  refine ⟨1, hasConvergenceRadius_one_add_mahlerSeries, fun z₀ hz₀ hcont ↦ ?_⟩
  obtain ⟨U, g, hU, hz₀U, hg, hge⟩ := hasAnalyticContinuationAt_def.mp hcont
  obtain ⟨R, hR, hnb⟩ := hasNaturalBoundary_def.mp hasNaturalBoundary_mahlerSeries
  obtain rfl : R = 1 := hR.unique hasConvergenceRadius_mahlerSeries
  refine hnb z₀ hz₀ (hasAnalyticContinuationAt_def.mpr
    ⟨U, fun z ↦ g z - 1, hU, hz₀U, hg.sub analyticOnNhd_const, fun z ⟨hzU, hzB⟩ ↦ ?_⟩)
  have h1s : HasSum (fun n : ℕ ↦ coeff n (1 : ℂ⟦X⟧) * z ^ n) 1 := by
    simpa using hasSum_single (0 : ℕ) (f := fun n ↦ coeff n (1 : ℂ⟦X⟧) * z ^ n)
      fun n hn ↦ by simp [coeff_one, hn]
  have hms := (hasConvergenceRadius_mahlerSeries.summable_of_norm_lt
    (by simpa [Metric.mem_ball, dist_zero_right] using hzB)).hasSum
  have h1 : (1 + mahlerSeries).evalSeries z = 1 + mahlerSeries.evalSeries z := by
    simpa [evalSeries_def, map_add, add_mul] using (h1s.add hms).tsum_eq
  dsimp only; rw [hge z ⟨hzU, hzB⟩, h1]; ring

/-- **Witness**: `(1 + mahlerSeries)⁻¹` has meromorphicity radius `1`. -/
theorem meromorphicityRadius_one_add_mahlerSeries_inv :
    ((1 + mahlerSeries)⁻¹).meromorphicityRadius = 1 :=
  meromorphicityRadius_inv_eq_one_of_hasNaturalBoundary (by
      rw [map_add (coeff 0) 1 mahlerSeries, coeff_one, coeff_mahlerSeries_eq_zero_of_ne_pow_two
        fun k h ↦ by have := Nat.one_le_two_pow (n := k); omega]
      simp)
    hasConvergenceRadius_one_add_mahlerSeries hasNaturalBoundary_one_add_mahlerSeries

end MeromorphicityRadius

/-! ### 3. Edrei's Padé pole-clustering theorem, corollary, base case, and sharpness -/

section EdreiClustering

private lemma poleCount_eq_zero_of_le_radius {g : ℂ⟦X⟧} {r : ℝ} (hr : 0 < r)
    (hle : ENNReal.ofReal r ≤ g.radius) :
    g.IsMeromorphicOnBall r ∧ g.poleCount r = 0 := by
  have hrad_pos : 0 < g.radius := (ENNReal.ofReal_pos.mpr hr).trans_le hle
  have han : AnalyticOnNhd ℂ g.evalSeries (Metric.ball 0 r) := by
    rw [show Metric.ball (0 : ℂ) r = Metric.eball (0 : ℂ) (ENNReal.ofReal r) by
      ext z; simp [Metric.mem_ball]]
    exact (hasFPowerSeriesOnBall_evalSeries_of_le_radius hr hle).analyticOnNhd
  refine ⟨⟨hrad_pos, 1, one_ne_zero, g.evalSeries, han, r, hr, le_rfl, hle, fun _ _ ↦ by simp⟩, ?_⟩
  rw [poleCount_eq_of_isMeromorphicOnBall hr hrad_pos one_ne_zero han hr le_rfl hle
    (fun _ _ ↦ by simp), Nat.cast_eq_zero]
  refine finsum_mem_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
  have hmero : MeromorphicOn (fun w ↦ g.evalSeries w / (1 : ℂ[X]).eval w)
      (Metric.ball 0 r) := by simpa using han.meromorphicOn
  have hnn : 0 ≤ MeromorphicOn.divisor (fun w ↦ g.evalSeries w / (1 : ℂ[X]).eval w)
      (Metric.ball 0 r) z := by
    rw [hmero.divisor_apply hz]
    exact WithTop.untop₀_nonneg.mpr (by simpa using (han z hz).meromorphicOrderAt_nonneg)
  omega

/-- **Edrei's Padé Pole-Clustering Theorem** (A. Edrei, *Angular distribution of the zeros of
Padé polynomials*, J. Approx. Theory **24** (1978), no. 3, 251–265, Theorem 1): for every formal
power series `g : ℂ⟦X⟧` with finite positive meromorphicity radius `τ > 0`
(`g.meromorphicityRadius = ENNReal.ofReal τ`), and every `n : ℕ`, there exist a strictly
increasing sequence `m : ℕ → ℕ` and polynomials `P Q : ℕ → ℂ[X]` such that each `(P l, Q l)` is
a Baker `[m l, n]`-Padé approximant of `g` (`IsBakerPadeApprox g (m l) n (P l) (Q l)`),
`0 < (P l).natDegree` eventually, and `P` clusters uniformly (`Polynomial.ClustersUniformlyAt P σ`)
around the circle of radius `σ` where `ENNReal.ofReal σ = g.meromorphicPoleRadius n`. -/
theorem edrei_pade_pole_clustering (g : ℂ⟦X⟧) {τ : ℝ} (hτ : 0 < τ)
    (hmer : g.meromorphicityRadius = ENNReal.ofReal τ) (n : ℕ) :
    ∃ (m : ℕ → ℕ) (P Q : ℕ → ℂ[X]), StrictMono m ∧
      (∀ l, IsBakerPadeApprox g (m l) n (P l) (Q l)) ∧
      (∀ᶠ l in atTop, 0 < (P l).natDegree) ∧
      ∃ σ : ℝ, ENNReal.ofReal σ = g.meromorphicPoleRadius n ∧
        Polynomial.ClustersUniformlyAt P σ := by
  have hrad_pos : 0 < g.radius := by
    by_contra! hrad0
    have hset : {r : ℝ≥0∞ | ∃ r' : ℝ, 0 < r' ∧ r = ENNReal.ofReal r' ∧ g.IsMeromorphicOnBall r'}
        = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, _, hm⟩ ↦ hrad0.not_gt hm.1
    exact (ENNReal.ofReal_pos.mpr hτ).ne' (hmer ▸ by rw [meromorphicityRadius_def, hset]; simp)
  have hg_ne : g ≠ 0 := fun hg0 ↦ by
    subst hg0
    exact ENNReal.ofReal_ne_top (hmer ▸ isRational_zero.meromorphicityRadius_eq_top (by simp))
  have hrad_le : g.radius ≤ g.meromorphicPoleRadius n := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr0; · simp
    have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
    obtain ⟨hmr, hc⟩ := poleCount_eq_zero_of_le_radius hr_pos (by simpa using hr.le)
    exact le_sSup ⟨r, hr_pos, by simp, hmr, by simp [hc]⟩
  let σ : ℝ := (g.meromorphicPoleRadius n).toReal
  have hpos_pole : 0 < g.meromorphicPoleRadius n := lt_of_lt_of_le hrad_pos hrad_le
  have hne_top : g.meromorphicPoleRadius n ≠ ⊤ :=
    (((g.meromorphicPoleRadius_le_meromorphicityRadius n).trans_eq hmer).trans_lt
      ENNReal.ofReal_lt_top).ne
  have hσ_pos : 0 < σ := ENNReal.toReal_pos hpos_pole.ne' hne_top
  have hσ_eq : ENNReal.ofReal σ = g.meromorphicPoleRadius n := ENNReal.ofReal_toReal hne_top
  have hm_lt : ∀ r : ℝ, 0 < r → r < σ →
      ∃ P : ℂ[X], P ≠ 0 ∧ ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball 0 r) ∧
        (∃ r₀ > 0, r₀ ≤ r ∧ ENNReal.ofReal r₀ ≤ g.radius ∧
          ∀ z ∈ Metric.ball 0 r₀, P.eval z * g.evalSeries z = h z) ∧
        (∑ᶠ z ∈ Metric.ball (0 : ℂ) r, (-min (MeromorphicOn.divisor
          (fun w ↦ h w / P.eval w) (Metric.ball 0 r) z) 0).toNat) ≤ n := fun r hr0 hrσ ↦ by
    obtain ⟨_, ⟨r', hr'0, rfl, hm', hcnt'⟩, hr_lt⟩ := lt_sSup_iff.mp
      (meromorphicPoleRadius_def g n ▸ hσ_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hσ_pos).mpr hrσ)
    have hrr' : r ≤ r' := ((ENNReal.ofReal_lt_ofReal_iff hr'0).mp hr_lt).le
    obtain ⟨_, P, hP, h, hh, r₀, hr₀, hr₀r, hr₀rad, heq⟩ := hm'.mono hr0 hrr'
    have hcntr := (poleCount_mono hr0 hrr' hm').trans hcnt'
    rw [poleCount_eq_of_isMeromorphicOnBall hr0 hrad_pos hP hh hr₀ hr₀r hr₀rad heq, Nat.cast_le]
      at hcntr
    exact ⟨P, hP, h, hh, ⟨r₀, hr₀, hr₀r, hr₀rad, heq⟩, hcntr⟩
  have hm_gt : ∀ R : ℝ, σ < R →
      ¬ ∃ P : ℂ[X], P ≠ 0 ∧ ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball 0 R) ∧
        (∃ r₀ > 0, r₀ ≤ R ∧ ENNReal.ofReal r₀ ≤ g.radius ∧
          ∀ z ∈ Metric.ball 0 r₀, P.eval z * g.evalSeries z = h z) ∧
        (∑ᶠ z ∈ Metric.ball (0 : ℂ) R, (-min (MeromorphicOn.divisor
          (fun w ↦ h w / P.eval w) (Metric.ball 0 R) z) 0).toNat) ≤ n :=
    fun R hσR ⟨P, hP, h, hh, ⟨r₀, hr₀, hr₀R, hr₀rad, heq⟩, hcnt⟩ ↦ by
      have hR0 : 0 < R := hσ_pos.trans hσR
      have hcntR : g.poleCount R ≤ n := by
        rw [poleCount_eq_of_isMeromorphicOnBall hR0 hrad_pos hP hh hr₀ hr₀R hr₀rad heq]
        exact_mod_cast hcnt
      exact not_lt_of_ge ((ENNReal.ofReal_le_ofReal_iff hσ_pos.le).mp (hσ_eq.symm ▸
        le_sSup ⟨R, hR0, rfl, ⟨hrad_pos, P, hP, h, hh, r₀, hr₀, hr₀R, hr₀rad, heq⟩,
          hcntR⟩)) hσR
  obtain ⟨m, P, Q, hm, hPade, hdeg, hcl⟩ :=
    PaperLib.PowerSeries.edrei_pade_pole_clustering_proved g hσ_pos hrad_pos hg_ne hm_lt hm_gt
  exact ⟨m, P, Q, hm, hPade, hdeg, σ, hσ_eq, hcl⟩

/-- Corollary of `PowerSeries.edrei_pade_pole_clustering` for reciprocals of power series with
unit convergence radius and natural boundary on `{‖z‖ = 1}`. -/
theorem exists_pade_of_inv_hasNaturalBoundary {f : ℂ⟦X⟧}
    (hf0 : f.coeff 0 ≠ 0) (hf1 : f.HasConvergenceRadius 1) (hfnb : f.HasNaturalBoundary)
    (n : ℕ) :
    ∃ (m : ℕ → ℕ) (P Q : ℕ → ℂ[X]), StrictMono m ∧
      (∀ l, IsBakerPadeApprox f⁻¹ (m l) n (P l) (Q l)) ∧
      (∀ᶠ l in atTop, P l ≠ 0 ∧ 0 < (P l).natDegree) ∧
      ∃ σ : ℝ, ENNReal.ofReal σ = (f⁻¹).meromorphicPoleRadius n ∧
        Polynomial.ClustersUniformlyAt P σ := by
  obtain ⟨m, P, Q, hm, hPade, hdeg, σ, hσ, hcl⟩ :=
    edrei_pade_pole_clustering f⁻¹ zero_lt_one
      ((meromorphicityRadius_inv_eq_one_of_hasNaturalBoundary hf0 hf1 hfnb).trans
        ENNReal.ofReal_one.symm) n
  exact ⟨m, P, Q, hm, hPade, hdeg.mono fun l hl ↦ ⟨fun h ↦ by simp [h] at hl, hl⟩, σ, hσ, hcl⟩

/-- **Base case (under standard Lean axioms)**: `geomSeries` has `0`-pole meromorphicity radius
`1`. -/
theorem meromorphicPoleRadius_geomSeries_zero : geomSeries.meromorphicPoleRadius 0 = 1 := by
  classical
  refine le_antisymm (sSup_le fun _ ⟨r, hr0, hreq, hm, hcnt⟩ ↦ ?_)
    (ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_)
  · subst hreq; by_contra! hlt
    have hr1 : 1 < r := (ENNReal.ofReal_lt_ofReal_iff hr0).mp (by simpa using hlt)
    obtain ⟨hpos, P, hP, h, hh, r₀, hr₀, hr₀r, hr₀rad, heq⟩ := hm
    have hmero : MeromorphicOn (fun w ↦ h w / P.eval w) (Metric.ball 0 r) :=
      hh.meromorphicOn.div
        ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P).mono (Set.subset_univ _)).meromorphicOn
    have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), P.eval z = (1 - z) * h z := by
      refine (eventually_nhdsWithin_of_eventually_nhds (Eventually.mono
        (Metric.ball_mem_nhds 0 (lt_min hr₀ zero_lt_one)) fun z hz ↦ ?_)).frequently
      have hgeom : (1 - z) * geomSeries.evalSeries z = 1 := by
        simpa using hasConvergenceRadius_geomSeries.evalSeries_eq_of_poly_mul
          (by rw [geomSeries_def, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
              exact PowerSeries.mul_inv_cancel (1 - X : ℂ⟦X⟧) (by simp) :
            ((1 - Polynomial.X : ℂ[X]) : ℂ⟦X⟧) * geomSeries = ((1 : ℂ[X]) : ℂ⟦X⟧))
          (by simpa [Metric.mem_ball, dist_zero_right] using
            Metric.ball_subset_ball (min_le_right _ _) hz)
      calc P.eval z = P.eval z * ((1 - z) * geomSeries.evalSeries z) := by rw [hgeom, mul_one]
        _ = (1 - z) * h z := by rw [← heq z (Metric.ball_subset_ball (min_le_left _ _) hz)]; ring
    have hid : Set.EqOn P.eval (fun z ↦ (1 - z) * h z) (Metric.ball 0 r) :=
      ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P).mono (Set.subset_univ _))
        |>.eqOn_of_preconnected_of_frequently_eq ((analyticOnNhd_const.sub analyticOnNhd_id).mul hh)
          (convex_ball 0 r).isPreconnected (Metric.mem_ball_self hr0) hfreq
    have h1b : (1 : ℂ) ∈ Metric.ball (0 : ℂ) r := by simp [Metric.mem_ball, dist_zero_right, hr1]
    have hev1 : (fun w ↦ h w / P.eval w) =ᶠ[𝓝[≠] (1 : ℂ)] fun w ↦ (1 - w)⁻¹ := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Metric.isOpen_ball.mem_nhds h1b),
        eventually_eval_ne_zero_nhdsNE hP 1] with w hw hPw
      have hidw := hid hw; dsimp only at hidw
      rw [hidw, mul_comm (1 - w), div_mul_cancel_left₀ (right_ne_zero_of_mul (hidw ▸ hPw))]
    have hord1 : meromorphicOrderAt (fun w ↦ h w / P.eval w) 1 = (-1 : ℤ) := by
      rw [meromorphicOrderAt_congr hev1,
        show (fun w : ℂ ↦ (1 - w)⁻¹) = (fun w ↦ -(w - 1 : ℂ))⁻¹ by ext w; congr 1; ring,
        meromorphicOrderAt_inv, ← meromorphicOrderAt_fun_neg, meromorphicOrderAt_id_sub_const]; rfl
    have hdiv1 : (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w)
        (Metric.ball 0 r) 1) 0).toNat = 1 := by
      rw [hmero.divisor_apply h1b, hord1, WithTop.untop₀_coe]; simp
    have hsupp := support_poleOrder_subset_roots hP le_rfl hh hmero
    rw [poleCount_eq_of_isMeromorphicOnBall hr0 hpos hP hh hr₀ hr₀r hr₀rad heq, Nat.cast_zero,
      le_zero_iff, Nat.cast_eq_zero] at hcnt
    have hle_sum := Finset.single_le_sum (f := fun z ↦
        (-min (MeromorphicOn.divisor (fun w ↦ h w / P.eval w) (Metric.ball 0 r) z) 0).toNat)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_coe.mp (hsupp ⟨h1b, by simp [hdiv1]⟩))
    rw [← finsum_mem_eq_sum_of_subset _ hsupp fun _ hz ↦ (Finset.mem_filter.mp hz).2,
      hcnt] at hle_sum
    omega
  · rcases eq_or_ne r 0 with rfl | hr0; · simp
    have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
    obtain ⟨hmr, hcnt0⟩ := poleCount_eq_zero_of_le_radius hr_pos
      (by rw [hasConvergenceRadius_geomSeries.radius_eq]; exact_mod_cast hr.le)
    exact le_sSup ⟨r, hr_pos, by simp, hmr, by simp [hcnt0]⟩

/-- **Base case (under standard Lean axioms)**: `geomSeries` has finite positive `0`-pole
meromorphicity radius `1` and admits the Baker `[l + 1, 0]`-Padé approximants
`(∑ k ∈ Finset.range (l + 2), Polynomial.X ^ k, 1)`, whose roots cluster uniformly around
`‖z‖ = 1` in both radial annuli and angular sectors. -/
theorem exists_bakerPade_geomSeries_zero :
    ∃ (m : ℕ → ℕ) (P Q : ℕ → ℂ[X]), StrictMono m ∧
      (∀ l, IsBakerPadeApprox geomSeries (m l) 0 (P l) (Q l)) ∧
      (∀ᶠ l in atTop, 0 < (P l).natDegree) ∧
      ∃ σ : ℝ, ENNReal.ofReal σ = geomSeries.meromorphicPoleRadius 0 ∧
        Polynomial.ClustersUniformlyAt P σ := by
  classical
  let P : ℕ → ℂ[X] := fun l ↦ ∑ k ∈ Finset.range (l + 2), Polynomial.X ^ k
  have hP_coeff : ∀ l k, (P l).coeff k = if k < l + 2 then 1 else 0 := fun l k ↦ by simp [P]
  have hP_deg : ∀ l, (P l).natDegree = l + 1 := fun l ↦
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
        (Polynomial.natDegree_X_pow_le k).trans (by have := Finset.mem_range.mp hk; omega))
      (by rw [hP_coeff]; simp)
  have hP_ne : ∀ l, P l ≠ 0 := fun l h ↦ by have := hP_coeff l 0; rw [h] at this; simp at this
  have hroots_eq : ∀ l, (Polynomial.X ^ (l + 2) - 1 : ℂ[X]).roots = (1 : ℂ) ::ₘ (P l).roots :=
    fun l ↦ by
      rw [← show (Polynomial.X - 1 : ℂ[X]) * P l = Polynomial.X ^ (l + 2) - 1 by
          simpa [P, mul_comm] using geom_sum_mul (Polynomial.X : ℂ[X]) (l + 2),
        Polynomial.roots_mul (mul_ne_zero
          (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℂ)) (hP_ne l)),
        show (Polynomial.X - 1 : ℂ[X]) = Polynomial.X - Polynomial.C 1 by simp,
        Polynomial.roots_X_sub_C]; rfl
  refine ⟨fun l ↦ l + 1, P, fun _ ↦ 1, fun _ _ h ↦ Nat.add_lt_add_right h 1,
    fun l ↦ ⟨(hP_deg l).le, by simp, by simp, fun k hk ↦ by
      simp [geomSeries_eq_mk_one, hP_coeff, show k < l + 2 by omega]⟩,
    Eventually.of_forall fun l ↦ by rw [hP_deg l]; omega,
    1, by rw [meromorphicPoleRadius_geomSeries_zero, ENNReal.ofReal_one], ?_⟩
  rw [Polynomial.clustersUniformlyAt_iff]; refine ⟨fun ρ hρ ↦ ?_, fun θ φ hθ hθφ hφ ↦ ?_⟩
  · refine tendsto_const_nhds.congr fun l ↦ ?_
    rw [Polynomial.zeroCountingMeasure_real_apply]
    refine ((div_eq_one_iff_eq (Nat.cast_ne_zero.mpr (by rw [hP_deg l]; omega))).mpr ?_).symm
    rw [(IsAlgClosed.splits (P l)).natDegree_eq_card_roots, Multiset.countP_eq_card_filter,
      Multiset.filter_eq_self.mpr]
    intro z hz
    have hne_pow : (Polynomial.X ^ (l + 2) - 1 : ℂ[X]) ≠ 0 := by
      simpa using Polynomial.X_pow_sub_C_ne_zero (by omega : 0 < l + 2) (1 : ℂ)
    have hpow : z ^ (l + 2) = 1 := sub_eq_zero.mp (by
      simpa [Polynomial.IsRoot] using
        (Polynomial.mem_roots hne_pow).mp (hroots_eq l ▸ Multiset.mem_cons_of_mem hz))
    have hnz : ‖z‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg z) (Nat.succ_ne_zero _)).mp
      (by rw [← norm_pow, hpow, norm_one])
    rw [Complex.mem_circleAnnulus_iff, hnz]; constructor <;> linarith
  · have hnot1 : (1 : ℂ) ∉ Complex.circleSector θ φ := by
      rw [Complex.mem_circleSector_iff]
      rintro ⟨t, ⟨htθ, htφ⟩, r, hr, h1⟩
      have hr1 : r = 1 := by
        simpa [Complex.norm_real, Real.norm_of_nonneg hr.le,
          Complex.norm_exp_ofReal_mul_I] using congrArg norm h1.symm
      rw [hr1, Complex.ofReal_one, one_mul] at h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (h1.symm.trans Complex.exp_zero.symm)
      have him : t = k * (2 * Real.pi) := by simpa using congrArg Complex.im hk
      have hk0 : k = 0 := by
        by_contra hkne; rcases lt_or_gt_of_ne hkne with hneg | hpos
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
          nlinarith [Real.two_pi_pos, hθ.trans_lt htθ]
        · have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
          nlinarith [Real.two_pi_pos, htφ.trans_lt hφ]
      rw [hk0, Int.cast_zero, zero_mul] at him; linarith [hθ.trans_lt htθ]
    have hshift := (tendsto_add_atTop_iff_nat 1).mpr
      (Polynomial.clustersUniformlyAt_X_pow_sub_one.2 θ φ hθ hθφ hφ)
    have hratio : Tendsto (fun l : ℕ ↦ ((l + 2 : ℕ) : ℝ) / ((l + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have ht : Tendsto (fun l : ℕ ↦ 1 + (1 : ℝ) / ((l : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
      rw [add_zero] at ht
      refine ht.congr fun l ↦ ?_
      push_cast; field_simp [show (l : ℝ) + 1 ≠ 0 by positivity]; ring
    refine ((hratio.mul hshift).congr fun l ↦ ?_).trans (by rw [one_mul])
    rw [Polynomial.zeroCountingMeasure_real_apply, Polynomial.zeroCountingMeasure_real_apply,
      hroots_eq l, Multiset.countP_cons, ite_eq_right hnot1, add_zero,
      show (Polynomial.X ^ (l + 2) - 1 : ℂ[X]).natDegree = l + 2 by
        simpa using Polynomial.natDegree_X_pow_sub_C (1 : ℂ) (n := l + 2), hP_deg l]
    field_simp [show ((l + 1 : ℕ) : ℝ) ≠ 0 by positivity,
      show ((l + 2 : ℕ) : ℝ) ≠ 0 by positivity]

/-- **Sharpness (under standard Lean axioms) witness**: `geomSeries` admits exact constant Baker
`[m, 1]`-Padé approximants `(1, 1 - X)` for every `m`, with `geomSeries.meromorphicityRadius = ⊤`,
illustrating why `edrei_pade_pole_clustering` requires a finite meromorphicity radius. -/
theorem exists_bakerPade_geomSeries :
    geomSeries.meromorphicityRadius = ⊤ ∧
      ∀ m : ℕ, IsBakerPadeApprox geomSeries m 1 1 (1 - Polynomial.X) := by
  refine ⟨meromorphicityRadius_geomSeries, fun m ↦ ⟨by simp,
    Polynomial.natDegree_sub_le_of_le (Polynomial.natDegree_one.trans_le (Nat.zero_le 1))
      Polynomial.natDegree_X_le, by simp, fun k _ ↦ ?_⟩⟩
  rw [show ((1 - Polynomial.X : ℂ[X]) : ℂ⟦X⟧) * geomSeries = 1 by
    rw [geomSeries_def, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
    exact PowerSeries.mul_inv_cancel (1 - X : ℂ⟦X⟧) (by simp),
    Polynomial.coe_one, sub_self, map_zero]

/-- **Sharpness (under standard Lean axioms) refutation**: for `geomSeries` (which has
`meromorphicityRadius = ⊤`), no strictly increasing `m` admits Baker `[m l, 1]`-Padé approximants
`(P l, Q l)` with `0 < (P l).natDegree` eventually — refuting the conclusion of
`edrei_pade_pole_clustering` when finite meromorphicity radius is dropped. -/
theorem not_exists_bakerPade_pos_natDegree_geomSeries_one :
    ¬ ∃ (m : ℕ → ℕ) (P Q : ℕ → ℂ[X]), StrictMono m ∧
      (∀ l, IsBakerPadeApprox geomSeries (m l) 1 (P l) (Q l)) ∧
      (∀ᶠ l in atTop, 0 < (P l).natDegree) := by
  rintro ⟨m, P, Q, _, hPade, hdeg⟩
  obtain ⟨l, hl_deg⟩ := hdeg.exists; obtain ⟨hP_deg, hQ_deg, _, hvan⟩ := hPade l
  have h1X_mul : ((1 - Polynomial.X : ℂ[X]) : ℂ⟦X⟧) * geomSeries = 1 := by
    rw [geomSeries_def, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
    exact PowerSeries.mul_inv_cancel (1 - X : ℂ⟦X⟧) (by simp)
  let R : ℂ[X] := Q l - (1 - Polynomial.X) * P l
  have hR_coe : (R : ℂ⟦X⟧) = ((1 - Polynomial.X : ℂ[X]) : ℂ⟦X⟧) *
      ((Q l : ℂ⟦X⟧) * geomSeries - (P l : ℂ⟦X⟧)) := by
    dsimp only [R]; rw [Polynomial.coe_sub, Polynomial.coe_mul, mul_sub, mul_left_comm, h1X_mul,
      mul_one]
  have hR_coeff : ∀ k < m l + 2, R.coeff k = 0 := fun k hk ↦ by
    rw [← Polynomial.coeff_coe R k, hR_coe, PowerSeries.coeff_mul]
    exact Finset.sum_eq_zero fun x hx ↦ by
      have hadd : x.1 + x.2 = k := by simpa using hx
      rw [hvan x.2 (by omega), mul_zero]
  have h1X_deg : (1 - Polynomial.X : ℂ[X]).natDegree = 1 := by
    rw [show (1 - Polynomial.X : ℂ[X]) = -(Polynomial.X - Polynomial.C 1) by simp,
      Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
  have hR_deg : R.natDegree ≤ m l + 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (hQ_deg.trans (by omega))
      (Polynomial.natDegree_mul_le.trans (by rw [h1X_deg]; omega)))
  have hR_zero : R = 0 := by
    ext k; exact if hk : k ≤ R.natDegree then hR_coeff k (by omega)
      else Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have h1X_ne : (1 - Polynomial.X : ℂ[X]) ≠ 0 := fun h ↦ by
    have := congrArg Polynomial.natDegree h; rw [h1X_deg, Polynomial.natDegree_zero] at this; omega
  have hP_ne : P l ≠ 0 := fun h ↦ by rw [h, Polynomial.natDegree_zero] at hl_deg; omega
  have hdeg_eq : (Q l).natDegree = 1 + (P l).natDegree := by
    rw [sub_eq_zero.mp hR_zero, Polynomial.natDegree_mul h1X_ne hP_ne, h1X_deg]
  omega

private lemma multiset_countP_add_le_card {α : Type*} (s : Multiset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ a ∈ s, ¬ (p a ∧ q a)) :
    s.countP p + s.countP q ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ih' := ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.countP_cons, Multiset.card_cons]
    by_cases hp : p a <;> by_cases hq : q a
    · exact absurd ⟨hp, hq⟩ (h a (Multiset.mem_cons_self a s))
    all_goals simp only [hp, ↓reduceIte, hq]; omega

/-- **Sharpness (under standard Lean axioms) lemma**: a polynomial sequence `P : ℕ → ℂ[X]` with
`0 < (P l).natDegree` eventually cannot cluster radially around two distinct positive radii
`σ₁ ≠ σ₂`. -/
theorem not_uniformAnnulusClustering_ne {P : ℕ → ℂ[X]} {σ₁ σ₂ : ℝ}
    (h1 : 0 < σ₁) (h2 : 0 < σ₂) (hne : σ₁ ≠ σ₂) (hdeg : ∀ᶠ l in atTop, 0 < (P l).natDegree)
    (hc1 : ∀ ρ > 0, Tendsto (fun l ↦ (P l).zeroCountingMeasure.real (Complex.circleAnnulus σ₁ ρ))
      atTop (𝓝 1))
    (hc2 : ∀ ρ > 0, Tendsto (fun l ↦ (P l).zeroCountingMeasure.real (Complex.circleAnnulus σ₂ ρ))
      atTop (𝓝 1)) :
    False := by
  classical
  let ρ : ℝ := |σ₁ - σ₂| / (2 * (σ₁ + σ₂))
  have hρ : 0 < ρ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by linarith)
  have hdisj : ∀ z : ℂ, ¬ (z ∈ Complex.circleAnnulus σ₁ ρ ∧ z ∈ Complex.circleAnnulus σ₂ ρ) :=
    fun z ⟨ha, hb⟩ ↦ by
      rw [Complex.mem_circleAnnulus_iff] at ha hb
      have hsum : ρ * (σ₁ + σ₂) = |σ₁ - σ₂| / 2 := by
        simp only [ρ]; field_simp [show (σ₁ + σ₂) ≠ 0 by linarith]
      rcases lt_or_gt_of_ne hne with h12 | h21
      · rw [abs_of_neg (sub_neg.mpr h12)] at hsum; linarith [ha.2, hb.1]
      · rw [abs_of_pos (sub_pos.mpr h21)] at hsum; linarith [ha.1, hb.2]
  have hle : ∀ᶠ l in atTop,
      (P l).zeroCountingMeasure.real (Complex.circleAnnulus σ₁ ρ) +
        (P l).zeroCountingMeasure.real (Complex.circleAnnulus σ₂ ρ) ≤ 1 := by
    filter_upwards [hdeg] with l hl
    rw [Polynomial.zeroCountingMeasure_real_apply, Polynomial.zeroCountingMeasure_real_apply,
      ← add_div, div_le_one (Nat.cast_pos.mpr hl)]
    exact_mod_cast (multiset_countP_add_le_card (P l).roots (· ∈ Complex.circleAnnulus σ₁ ρ)
      (· ∈ Complex.circleAnnulus σ₂ ρ) fun z _ ↦ hdisj z).trans (Polynomial.card_roots' (P l))
  linarith [le_of_tendsto (by simpa [one_add_one_eq_two] using (hc1 ρ hρ).add (hc2 ρ hρ)) hle]

end EdreiClustering

end PowerSeries
