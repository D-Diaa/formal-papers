/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Compact

/-!
# Truncated Ratio Estimator Consistency and Riemann-Sum Convergence in Probability

Provides reusable probability and analysis infrastructure for high-frequency variation estimators
of parabolic SPDE diffusivity coefficients: $L^1$ and countable-filter almost-sure convergence
implying convergence in measure (`MeasureTheory.TendstoInMeasure`), consistency of truncated
ratio estimators along arbitrary filters (including single-index `atTop` and product-index
`atTop ×ˢ atTop`), and one- and two-dimensional Riemann-sum convergence for continuous functions
and almost-surely continuous random fields.

## Main declarations

* `tendstoInMeasure_of_tendsto_integral_abs_sub`: $L^1$ convergence $\mathbb{E}|X_i - Y| \to 0$
  implies convergence in measure `TendstoInMeasure P X l Y`.
* `tendstoInMeasure_of_tendsto_ae_of_countable`: almost-sure convergence along a countably
  generated filter on a countable index set implies convergence in measure on a finite measure
  space (covering `atTop ×ˢ atTop` on $\mathbb{N} \times \mathbb{N}$).
* `tendstoInMeasure_ratio_estimator_mul`, `tendstoInMeasure_ratio_estimator`: consistency of the
  zero-truncated ratio estimator $\mathbf{1}_{\{D_i > 0\}} \kappa N_i / D_i \to \kappa / c$ in
  measure whenever $N_i \to N$, $D_i \to c N$, $c > 0$, and $N > 0$ almost surely.
* `tendsto_riemannSum_Icc_of_shift`, `tendsto_riemannSum_Icc`, `tendsto_riemannSum_left_Icc`:
  convergence of uniform-grid Riemann sums on $[a, b]$ for continuous functions.
* `tendsto_riemannSum_rect_of_shift`, `tendsto_riemannSum_rect`: joint convergence along
  `atTop ×ˢ atTop` of two-dimensional uniform-grid Riemann sums on $[a, b] \times [c, d]$.
* `tendstoInMeasure_riemannSum_Icc`, `tendstoInMeasure_riemannSum_rect`: convergence in measure
  of one- and two-dimensional Riemann sums for almost-surely continuous random fields.
-/

@[expose] public section

open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Convergence in Measure from $L^1$ and Countable-Filter Almost-Sure Convergence -/

section ConvergenceInMeasure

/-- Convergence in $L^1$ ($\int |X_i - Y|\,dP \to 0$) along any filter implies convergence in
measure. -/
theorem tendstoInMeasure_of_tendsto_integral_abs_sub {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {l : Filter ι} {X : ι → Ω → ℝ} {Y : Ω → ℝ}
    (hmeas : ∀ i, AEStronglyMeasurable (X i - Y) P)
    (hint : ∀ i, Integrable (fun ω ↦ |X i ω - Y ω|) P)
    (htend : Tendsto (fun i ↦ ∫ ω, |X i ω - Y ω| ∂P) l (𝓝 0)) :
    TendstoInMeasure P X l Y := by
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
  have heq : (fun i ↦ eLpNorm (X i - Y) 1 P) =
      fun i ↦ ENNReal.ofReal (∫ ω, |X i ω - Y ω| ∂P) := funext fun i ↦ by
    rw [eLpNorm_one_eq_lintegral_eNorm (hmeas i)]
    have hnorm : Integrable (fun ω ↦ ‖(X i - Y) ω‖) P := by
      simpa [Real.norm_eq_abs] using hint i
    have h1 := ofReal_integral_norm_eq_lintegral_eNorm (f := X i - Y) (μ := P)
      ((integrable_norm_iff (hmeas i)).1 hnorm)
    simpa [Real.norm_eq_abs] using h1.symm
  rw [heq]
  have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp htend
  rw [ENNReal.ofReal_zero] at hcomp
  exact hcomp

/-- On a finite measure space, almost-sure convergence along a countably generated filter on a
countable index type implies convergence in measure. -/
theorem tendstoInMeasure_of_tendsto_ae_of_countable {ι Ω E : Type*} [Countable ι]
    [MeasurableSpace Ω] [PseudoEMetricSpace E] {P : Measure Ω} [IsFiniteMeasure P]
    {l : Filter ι} [IsCountablyGenerated l] {f : ι → Ω → E} {g : Ω → E}
    (hf : ∀ i, AEStronglyMeasurable (f i) P) (hg : AEStronglyMeasurable g P)
    (hfg : ∀ᵐ ω ∂P, Tendsto (fun i ↦ f i ω) l (𝓝 (g ω))) :
    TendstoInMeasure P f l g := by
  obtain ⟨s, hs⟩ := l.exists_antitone_basis
  intro ε hε
  let B : ℕ → Set Ω := fun k ↦ ⋃ i ∈ s k, {ω | ε ≤ edist (f i ω) (g ω)}
  have hB_anti : Antitone B := fun k₁ k₂ hle ↦
    Set.biUnion_subset_biUnion_left (hs.antitone hle)
  have hB_meas : ∀ k, NullMeasurableSet (B k) P := fun k ↦ by
    refine NullMeasurableSet.biUnion (to_countable (s k)) fun i _ ↦ ?_
    exact ((hf i).edist hg).nullMeasurable measurableSet_Ici
  have hB_inter : P (⋂ k, B k) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hfg)
    intro hconv
    have hev : ∀ᶠ i in l, edist (f i ω) (g ω) < ε :=
      (EMetric.tendsto_nhds.1 hconv) ε hε
    obtain ⟨k, _, hk⟩ := hs.toHasBasis.eventually_iff.1 hev
    obtain ⟨i, hi_mem, hi_ge⟩ := Set.mem_iUnion₂.1 (Set.mem_iInter.1 hω k)
    exact not_lt_of_ge hi_ge (hk hi_mem)
  have hB_tend : Tendsto (fun k ↦ P (B k)) atTop (𝓝 0) := by
    rw [← hB_inter]
    exact tendsto_measure_iInter_atTop hB_meas hB_anti ⟨0, measure_ne_top P _⟩
  rw [ENNReal.tendsto_nhds_zero] at hB_tend ⊢
  intro δ hδ
  obtain ⟨k, hk⟩ := (hB_tend δ hδ).exists
  refine Filter.mem_of_superset (hs.mem k) fun i hi ↦ ?_
  have hsub : {ω | ε ≤ edist (f i ω) (g ω)} ⊆ B k :=
    Set.subset_biUnion_of_mem (u := fun j ↦ {ω | ε ≤ edist (f j ω) (g ω)}) hi
  exact (measure_mono hsub).trans hk

end ConvergenceInMeasure

/-! ### Consistency of Truncated Ratio Estimators -/

section RatioEstimator

/-- Consistency in measure of the zero-truncated ratio estimator
$\mathbf{1}_{\{D_i > 0\}} \kappa N_i / D_i$ along an arbitrary filter `l`: if $N_i \to N$ and
$D_i \to D$ in measure with $D = c N$ almost surely, $c > 0$, and $N > 0$ almost surely, then the
truncated ratio converges in measure to $\kappa / c$. -/
theorem tendstoInMeasure_ratio_estimator_mul {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {l : Filter ι}
    {N_n D_n : ι → Ω → ℝ} {N D : Ω → ℝ} {κ c : ℝ}
    (hc : 0 < c)
    (hN_meas : AEMeasurable N P)
    (hN : TendstoInMeasure P N_n l N)
    (hD : TendstoInMeasure P D_n l D)
    (hDN : D =ᵐ[P] fun ω ↦ c * N ω)
    (hN_pos : ∀ᵐ ω ∂P, 0 < N ω) :
    TendstoInMeasure P
      (fun i ω ↦ if 0 < D_n i ω then κ * N_n i ω / D_n i ω else 0) l
      (fun _ ↦ κ / c) := by
  let N' : Ω → ℝ := hN_meas.mk N
  have hN'_meas : Measurable N' := hN_meas.measurable_mk
  have hN_ae : N =ᵐ[P] N' := hN_meas.ae_eq_mk
  have hN'_pos : ∀ᵐ ω ∂P, 0 < N' ω := by
    filter_upwards [hN_pos, hN_ae] with ω hpos heq using heq ▸ hpos
  have hN' : TendstoInMeasure P N_n l N' := hN.congr_right hN_ae
  have hD' : TendstoInMeasure P D_n l (fun ω ↦ c * N' ω) := by
    refine hD.congr_right (hDN.trans ?_)
    filter_upwards [hN_ae] with ω heq using congrArg (c * ·) heq
  rw [tendstoInMeasure_iff_dist] at hN' hD' ⊢
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ3 : 0 < δ / 3 := ENNReal.div_pos hδ.ne' (by norm_num)
  let A : ℕ → Set Ω := fun k ↦ {ω | N' ω ≤ ((k : ℝ) + 1)⁻¹}
  have hA_anti : Antitone A := fun k₁ k₂ hle ω hω ↦ by
    have hinv : ((k₂ : ℝ) + 1)⁻¹ ≤ ((k₁ : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by gcongr)
    exact hω.trans hinv
  have hA_meas : ∀ k, NullMeasurableSet (A k) P := fun k ↦
    (hN'_meas measurableSet_Iic).nullMeasurableSet
  have hA_inter : P (⋂ k, A k) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hN'_pos)
    intro hpos
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
    have hmem : N' ω ≤ ((k : ℝ) + 1)⁻¹ := Set.mem_iInter.1 hω k
    rw [one_div] at hk
    linarith
  have hA_tend : Tendsto (fun k ↦ P (A k)) atTop (𝓝 0) := by
    rw [← hA_inter]
    exact tendsto_measure_iInter_atTop hA_meas hA_anti ⟨0, measure_ne_top P _⟩
  obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.1 hA_tend (δ / 3) hδ3).exists
  let η : ℝ := ((k : ℝ) + 1)⁻¹
  have hη : 0 < η := by positivity
  let γ : ℝ := min (c * η / 2) (ε * c * (c * η / 2) / ((|κ| + 1) * (c + 1)))
  have hγ : 0 < γ := lt_min (by positivity) (by positivity)
  have hγ₁ : γ ≤ c * η / 2 := min_le_left _ _
  have hγ₂ : γ ≤ ε * c * (c * η / 2) / ((|κ| + 1) * (c + 1)) := min_le_right _ _
  have hevN := ENNReal.tendsto_nhds_zero.1 (hN' γ hγ) (δ / 3) hδ3
  have hevD := ENNReal.tendsto_nhds_zero.1 (hD' γ hγ) (δ / 3) hδ3
  filter_upwards [hevN, hevD] with i hiN hiD
  have hsub : {ω | ε ≤ dist (if 0 < D_n i ω then κ * N_n i ω / D_n i ω else 0) (κ / c)} ⊆
      A k ∪ ({ω | γ ≤ dist (N_n i ω) (N' ω)} ∪ {ω | γ ≤ dist (D_n i ω) (c * N' ω)}) := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le, A] at hnot
    obtain ⟨hωη, hωN, hωD⟩ := hnot
    rw [Real.dist_eq] at hωN hωD
    have hDn_lb : c * η / 2 < D_n i ω := by
      have h1 : c * N' ω - D_n i ω < γ :=
        (le_abs_self _).trans_lt (by simpa [abs_sub_comm] using hωD)
      have h2 : c * η < c * N' ω := mul_lt_mul_of_pos_left hωη hc
      linarith
    have hDn_pos : 0 < D_n i ω := lt_trans (by positivity) hDn_lb
    have hdiff : (if 0 < D_n i ω then κ * N_n i ω / D_n i ω else 0) - κ / c =
        κ * (c * (N_n i ω - N' ω) - (D_n i ω - c * N' ω)) / (c * D_n i ω) := by
      rw [ite_eq_left hDn_pos]
      field_simp [hDn_pos.ne', hc.ne']
      ring
    have habs_num : |κ * (c * (N_n i ω - N' ω) - (D_n i ω - c * N' ω))| <
        (|κ| + 1) * (c + 1) * γ := by
      calc
        |κ * (c * (N_n i ω - N' ω) - (D_n i ω - c * N' ω))|
            = |κ| * |c * (N_n i ω - N' ω) - (D_n i ω - c * N' ω)| := abs_mul _ _
        _ ≤ |κ| * (|c * (N_n i ω - N' ω)| + |D_n i ω - c * N' ω|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
        _ = |κ| * (c * |N_n i ω - N' ω| + |D_n i ω - c * N' ω|) := by
            rw [abs_mul, abs_of_pos hc]
        _ ≤ |κ| * (c * γ + γ) := by
            gcongr
        _ < (|κ| + 1) * (c + 1) * γ := by
            have h1 : |κ| * (c * γ + γ) = |κ| * (c + 1) * γ := by ring
            rw [h1]
            have h2 : |κ| < |κ| + 1 := lt_add_one _
            have h3 : 0 < (c + 1) * γ := by positivity
            nlinarith
    have hden_lb : c * (c * η / 2) < c * D_n i ω := mul_lt_mul_of_pos_left hDn_lb hc
    have hdist_lt : dist (if 0 < D_n i ω then κ * N_n i ω / D_n i ω else 0) (κ / c) < ε := by
      rw [Real.dist_eq, hdiff, abs_div, abs_of_pos (mul_pos hc hDn_pos)]
      calc
        |κ * (c * (N_n i ω - N' ω) - (D_n i ω - c * N' ω))| / (c * D_n i ω)
            < ((|κ| + 1) * (c + 1) * γ) / (c * D_n i ω) :=
            div_lt_div_of_pos_right habs_num (mul_pos hc hDn_pos)
        _ ≤ ((|κ| + 1) * (c + 1) * γ) / (c * (c * η / 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb.le
        _ ≤ ε := by
            rw [div_le_iff₀ (by positivity)]
            have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < (|κ| + 1) * (c + 1))).1 hγ₂
            linarith
    exact not_lt_of_ge hω hdist_lt
  calc
    P {ω | ε ≤ dist (if 0 < D_n i ω then κ * N_n i ω / D_n i ω else 0) (κ / c)}
        ≤ P (A k ∪ ({ω | γ ≤ dist (N_n i ω) (N' ω)} ∪ {ω | γ ≤ dist (D_n i ω) (c * N' ω)})) :=
        measure_mono hsub
    _ ≤ P (A k) + (P {ω | γ ≤ dist (N_n i ω) (N' ω)} + P {ω | γ ≤ dist (D_n i ω) (c * N' ω)}) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
    _ ≤ δ / 3 + (δ / 3 + δ / 3) := add_le_add hk (add_le_add hiN hiD)
    _ = δ := by
        rw [← add_assoc, ENNReal.add_thirds]

/-- Consistency in measure of the unit-scaled zero-truncated ratio estimator
$\mathbf{1}_{\{D_i > 0\}} N_i / D_i \to c^{-1}$. -/
theorem tendstoInMeasure_ratio_estimator {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {l : Filter ι}
    {N_n D_n : ι → Ω → ℝ} {N D : Ω → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hN_meas : AEMeasurable N P)
    (hN : TendstoInMeasure P N_n l N)
    (hD : TendstoInMeasure P D_n l D)
    (hDN : D =ᵐ[P] fun ω ↦ c * N ω)
    (hN_pos : ∀ᵐ ω ∂P, 0 < N ω) :
    TendstoInMeasure P
      (fun i ω ↦ if 0 < D_n i ω then N_n i ω / D_n i ω else 0) l
      (fun _ ↦ c⁻¹) := by
  simpa only [one_mul, one_div] using
    tendstoInMeasure_ratio_estimator_mul (κ := 1) hc hN_meas hN hD hDN hN_pos

end RatioEstimator

/-! ### Uniform-Grid 1D and 2D Riemann Sum Convergence -/

section RiemannSums

private lemma intervalIntegral_uniform_grid {a b : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hab : a ≤ b) {n : ℕ} (hn : 0 < n) :
    ∫ r in a..b, g r =
      ∑ i ∈ Finset.range n,
        ∫ r in (a + (i : ℝ) * ((b - a) / n))..(a + ((i : ℝ) + 1) * ((b - a) / n)), g r := by
  let h : ℝ := (b - a) / n
  have hh_nonneg : 0 ≤ h := div_nonneg (sub_nonneg.2 hab) (Nat.cast_nonneg n)
  have hsub : ∀ k ≤ n, ∫ r in a..(a + (k : ℝ) * h), g r =
      ∑ i ∈ Finset.range k, ∫ r in (a + (i : ℝ) * h)..(a + ((i : ℝ) + 1) * h), g r := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hk)]
      have h1_le : a + (k : ℝ) * h ≤ a + ((k + 1 : ℕ) : ℝ) * h := by
        push_cast; linarith
      have h2_le : a + ((k + 1 : ℕ) : ℝ) * h ≤ b := by
        have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hk
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
        have hmul : ((k + 1 : ℕ) : ℝ) * h ≤ (n : ℝ) * h :=
          mul_le_mul_of_nonneg_right hk_le hh_nonneg
        have hnh : (n : ℝ) * h = b - a := mul_div_cancel₀ (b - a) hn_pos.ne'
        linarith
      have hint1 : IntervalIntegrable g volume a (a + (k : ℝ) * h) :=
        (hg.mono (by
          rw [Set.uIcc_of_le (by linarith [mul_nonneg (Nat.cast_nonneg k) hh_nonneg])]
          exact Set.Icc_subset_Icc le_rfl (h1_le.trans h2_le))).intervalIntegrable
      have hint2 : IntervalIntegrable g volume (a + (k : ℝ) * h) (a + ((k + 1 : ℕ) : ℝ) * h) :=
        (hg.mono (by
          rw [Set.uIcc_of_le h1_le]
          exact Set.Icc_subset_Icc (by linarith [mul_nonneg (Nat.cast_nonneg k) hh_nonneg])
            h2_le)).intervalIntegrable
      simpa [Nat.cast_add, Nat.cast_one] using
        (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hnb : a + (n : ℝ) * h = b := by
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
    simp [h, mul_div_cancel₀ (b - a) hn_ne]
  simpa [hnb] using hsub n le_rfl

/-- Convergence of uniform-grid shifted Riemann sums on $[a, b]$ with shift $\theta \in [0, 1]$
for any function continuous on $[a, b]$. -/
theorem tendsto_riemannSum_Icc_of_shift {a b θ : ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (hθ : θ ∈ Icc (0 : ℝ) 1) (hg : ContinuousOn g (Icc a b)) :
    Tendsto
      (fun n : ℕ ↦ ((b - a) / n) * ∑ i ∈ Finset.range n,
        g (a + ((i : ℝ) + θ) * ((b - a) / n)))
      atTop (𝓝 (∫ r in a..b, g r)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hba : 0 < b - a := sub_pos.2 hlt
  have huc : UniformContinuousOn g (Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous hg
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_spec⟩ :=
    Metric.uniformContinuousOn_iff.1 huc (ε / (2 * (b - a))) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le one_pos (le_trans (le_max_right N 1) hn)
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
  have hh_pos : 0 < (b - a) / n := div_pos hba hn_real
  have hh_lt : (b - a) / n < δ := by
    rw [div_lt_iff₀ hn_real]
    have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 (le_trans (le_max_left N 1) hn)
    have h1 := (div_lt_iff₀ hδ).1 (hN.trans_le hN_le)
    linarith
  let h : ℝ := (b - a) / n
  have hint_eq := intervalIntegral_uniform_grid hg hab hn_pos
  have hsum_eq : h * ∑ i ∈ Finset.range n, g (a + ((i : ℝ) + θ) * h) =
      ∑ i ∈ Finset.range n, ∫ _ in (a + (i : ℝ) * h)..(a + ((i : ℝ) + 1) * h),
        g (a + ((i : ℝ) + θ) * h) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [Real.dist_eq]
  change |h * ∑ i ∈ Finset.range n, g (a + ((i : ℝ) + θ) * h) - ∫ r in a..b, g r| < ε
  rw [hsum_eq, hint_eq, ← Finset.sum_sub_distrib]
  have hcell : ∀ i ∈ Finset.range n,
      |(∫ _ in (a + (i : ℝ) * h)..(a + ((i : ℝ) + 1) * h), g (a + ((i : ℝ) + θ) * h)) -
        (∫ r in (a + (i : ℝ) * h)..(a + ((i : ℝ) + 1) * h), g r)| ≤
      (ε / (2 * (b - a))) * h := fun i hi ↦ by
    have hi_lt : i < n := Finset.mem_range.1 hi
    have hi1_le : ((i : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi_lt
    have hl_le_r : a + (i : ℝ) * h ≤ a + ((i : ℝ) + 1) * h := by linarith
    have hr_le_b : a + ((i : ℝ) + 1) * h ≤ b := by
      have hnh : (n : ℝ) * h = b - a := mul_div_cancel₀ (b - a) hn_real.ne'
      have hmul : ((i : ℝ) + 1) * h ≤ (n : ℝ) * h := mul_le_mul_of_nonneg_right hi1_le hh_pos.le
      linarith
    have hcell_sub : Icc (a + (i : ℝ) * h) (a + ((i : ℝ) + 1) * h) ⊆ Icc a b :=
      Set.Icc_subset_Icc (by nlinarith [Nat.cast_nonneg (α := ℝ) i]) hr_le_b
    have hξ_mem : a + ((i : ℝ) + θ) * h ∈ Icc a b :=
      hcell_sub ⟨by nlinarith [hθ.1], by nlinarith [hθ.2]⟩
    have hint_g : IntervalIntegrable g volume (a + (i : ℝ) * h) (a + ((i : ℝ) + 1) * h) :=
      (hg.mono (by rwa [Set.uIcc_of_le hl_le_r])).intervalIntegrable
    rw [← intervalIntegral.integral_sub intervalIntegrable_const hint_g]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * (b - a)))
      (a := a + (i : ℝ) * h) (b := a + ((i : ℝ) + 1) * h)
      (f := fun r ↦ g (a + ((i : ℝ) + θ) * h) - g r) fun r hr ↦ by
      rw [Set.uIoc_of_le hl_le_r] at hr
      have hr_mem : r ∈ Icc a b := hcell_sub ⟨hr.1.le, hr.2⟩
      have hdist_lt : dist (a + ((i : ℝ) + θ) * h) r < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> nlinarith [hθ.1, hθ.2, hr.1, hr.2, hh_lt]
      have hval := hδ_spec (a + ((i : ℝ) + θ) * h) hξ_mem r hr_mem hdist_lt
      simpa [Real.norm_eq_abs, Real.dist_eq] using hval.le
    have hwid : |(a + ((i : ℝ) + 1) * h) - (a + (i : ℝ) * h)| = h := by
      rw [show (a + ((i : ℝ) + 1) * h) - (a + (i : ℝ) * h) = h by ring, abs_of_pos hh_pos]
    rw [Real.norm_eq_abs, hwid] at hbd
    exact hbd
  calc
    |∑ i ∈ Finset.range n,
        ((∫ _ in (a + (i : ℝ) * h)..(a + ((i : ℝ) + 1) * h), g (a + ((i : ℝ) + θ) * h)) -
          ∫ r in (a + (i : ℝ) * h)..(a + ((i : ℝ) + 1) * h), g r)|
        ≤ ∑ i ∈ Finset.range n,
            |(∫ _ in (a + (i : ℝ) * h)..(a + ((i : ℝ) + 1) * h), g (a + ((i : ℝ) + θ) * h)) -
              ∫ r in (a + (i : ℝ) * h)..(a + ((i : ℝ) + 1) * h), g r| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range n, (ε / (2 * (b - a))) * h := Finset.sum_le_sum hcell
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        dsimp [h]
        field_simp [hn_real.ne', hba.ne']
    _ < ε := half_lt_self hε

/-- Convergence of right-endpoint uniform-grid Riemann sums on $[a, b]$ for continuous
functions. -/
theorem tendsto_riemannSum_Icc {a b : ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) :
    Tendsto
      (fun n : ℕ ↦ ((b - a) / n) * ∑ i ∈ Finset.range n,
        g (a + ((i : ℝ) + 1) * ((b - a) / n)))
      atTop (𝓝 (∫ r in a..b, g r)) :=
  tendsto_riemannSum_Icc_of_shift hab ⟨zero_le_one, le_rfl⟩ hg

/-- Convergence of left-endpoint uniform-grid Riemann sums on $[a, b]$ for continuous
functions. -/
theorem tendsto_riemannSum_left_Icc {a b : ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) :
    Tendsto
      (fun n : ℕ ↦ ((b - a) / n) * ∑ i ∈ Finset.range n,
        g (a + (i : ℝ) * ((b - a) / n)))
      atTop (𝓝 (∫ r in a..b, g r)) := by
  simpa only [add_zero] using tendsto_riemannSum_Icc_of_shift hab ⟨le_rfl, zero_le_one⟩ hg

private lemma continuousOn_intervalIntegral_rect {a b c d : ℝ} {g : ℝ × ℝ → ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun y : ℝ ↦ ∫ r in a..b, g (r, y)) (Icc c d) := by
  have huc : UniformContinuousOn g (Icc a b ×ˢ Icc c d) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg
  rw [Metric.continuousOn_iff]
  intro y hy ε hε
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ⟨1, one_pos, fun y' _ _ ↦ by simpa using hε⟩
  have hba : 0 < b - a := sub_pos.2 hlt
  obtain ⟨δ, hδ, hδ_spec⟩ :=
    Metric.uniformContinuousOn_iff.1 huc (ε / (2 * (b - a))) (by positivity)
  refine ⟨δ, hδ, fun y' hy' hyy' ↦ ?_⟩
  have hint_y : IntervalIntegrable (fun r ↦ g (r, y)) volume a b :=
    (hg.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun r hr ↦ ⟨by rwa [Set.uIcc_of_le hab] at hr, hy⟩)).intervalIntegrable
  have hint_y' : IntervalIntegrable (fun r ↦ g (r, y')) volume a b :=
    (hg.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun r hr ↦ ⟨by rwa [Set.uIcc_of_le hab] at hr, hy'⟩)).intervalIntegrable
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hint_y' hint_y]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * (b - a)))
    (a := a) (b := b) (f := fun r ↦ g (r, y') - g (r, y)) fun r hr ↦ by
    rw [Set.uIoc_of_le hab] at hr
    have hr_mem : r ∈ Icc a b := ⟨hr.1.le, hr.2⟩
    have hdist : dist (r, y') (r, y) < δ := by
      simpa [Prod.dist_eq, max_eq_right (dist_nonneg)] using hyy'
    have hval := hδ_spec (r, y') ⟨hr_mem, hy'⟩ (r, y) ⟨hr_mem, hy⟩ hdist
    simpa [Real.norm_eq_abs, Real.dist_eq] using hval.le
  rw [Real.norm_eq_abs, abs_of_pos hba] at hbd
  calc
    |∫ r in a..b, (g (r, y') - g (r, y))| ≤ (ε / (2 * (b - a))) * (b - a) := hbd
    _ = ε / 2 := by field_simp [hba.ne']
    _ < ε := half_lt_self hε

private lemma abs_grid_sample_sub_lt {a h θ r δ : ℝ} {i : ℕ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hr1 : a + (i : ℝ) * h < r) (hr2 : r ≤ a + ((i : ℝ) + 1) * h)
    (hh : h < δ) : |a + ((i : ℝ) + θ) * h - r| < δ := by
  have hh_pos : 0 < h := by linarith
  have h1 : a + (i : ℝ) * h ≤ a + ((i : ℝ) + θ) * h := by nlinarith [hθ.1]
  have h2 : a + ((i : ℝ) + θ) * h ≤ a + ((i : ℝ) + 1) * h := by nlinarith [hθ.2]
  rw [abs_lt]
  constructor <;> linarith

/-- Joint convergence along `atTop ×ˢ atTop` of two-dimensional uniform-grid shifted Riemann sums
on $[a, b] \times [c, d]$ for jointly continuous functions. -/
theorem tendsto_riemannSum_rect_of_shift {a b c d θ₁ θ₂ : ℝ} {g : ℝ × ℝ → ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hθ₁ : θ₁ ∈ Icc (0 : ℝ) 1) (hθ₂ : θ₂ ∈ Icc (0 : ℝ) 1)
    (hg : ContinuousOn g (Icc a b ×ˢ Icc c d)) :
    Tendsto
      (fun p : ℕ × ℕ ↦ ((b - a) / p.1) * ((d - c) / p.2) *
        ∑ j ∈ Finset.range p.2, ∑ i ∈ Finset.range p.1,
          g (a + ((i : ℝ) + θ₁) * ((b - a) / p.1), c + ((j : ℝ) + θ₂) * ((d - c) / p.2)))
      (atTop ×ˢ atTop) (𝓝 (∫ y in c..d, ∫ r in a..b, g (r, y))) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  rcases eq_or_lt_of_le hcd with rfl | hcd_lt
  · simp
  have hba : 0 < b - a := sub_pos.2 hab_lt
  have hdc : 0 < d - c := sub_pos.2 hcd_lt
  have huc : UniformContinuousOn g (Icc a b ×ˢ Icc c d) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg
  have hcont_outer : ContinuousOn (fun y : ℝ ↦ ∫ r in a..b, g (r, y)) (Icc c d) :=
    continuousOn_intervalIntegral_rect hab hg
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_spec⟩ :=
    Metric.uniformContinuousOn_iff.1 huc (ε / (2 * (b - a) * (d - c))) (by positivity)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((b - a) / δ)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((d - c) / δ)
  have hmem : Set.Ici (max N₁ 1) ×ˢ Set.Ici (max N₂ 1) ∈ (atTop ×ˢ atTop : Filter (ℕ × ℕ)) :=
    Filter.prod_mem_prod (Filter.Ici_mem_atTop _) (Filter.Ici_mem_atTop _)
  refine Filter.mem_of_superset hmem fun ⟨n, m⟩ ⟨hn, hm⟩ ↦ ?_
  have hn_pos : 0 < n := lt_of_lt_of_le one_pos (le_trans (le_max_right N₁ 1) hn)
  have hm_pos : 0 < m := lt_of_lt_of_le one_pos (le_trans (le_max_right N₂ 1) hm)
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
  let hx : ℝ := (b - a) / n
  let hy : ℝ := (d - c) / m
  have hhx_pos : 0 < hx := div_pos hba hn_real
  have hhy_pos : 0 < hy := div_pos hdc hm_real
  have hhx_lt : hx < δ := by
    rw [div_lt_iff₀ hn_real]
    have h1 := (div_lt_iff₀ hδ).1 (hN₁.trans_le (Nat.cast_le.2 (le_trans (le_max_left N₁ 1) hn)))
    linarith
  have hhy_lt : hy < δ := by
    rw [div_lt_iff₀ hm_real]
    have h1 := (div_lt_iff₀ hδ).1 (hN₂.trans_le (Nat.cast_le.2 (le_trans (le_max_left N₂ 1) hm)))
    linarith
  have houter := intervalIntegral_uniform_grid hcont_outer hcd hm_pos
  have hsum_eq : hx * hy * ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range n,
        g (a + ((i : ℝ) + θ₁) * hx, c + ((j : ℝ) + θ₂) * hy) =
      ∑ j ∈ Finset.range m,
        ∫ _ in (c + (j : ℝ) * hy)..(c + ((j : ℝ) + 1) * hy),
          ∑ i ∈ Finset.range n,
            ∫ _ in (a + (i : ℝ) * hx)..(a + ((i : ℝ) + 1) * hx),
              g (a + ((i : ℝ) + θ₁) * hx, c + ((j : ℝ) + θ₂) * hy) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  change dist (hx * hy * ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range n,
      g (a + ((i : ℝ) + θ₁) * hx, c + ((j : ℝ) + θ₂) * hy))
      (∫ y in c..d, ∫ r in a..b, g (r, y)) < ε
  rw [Real.dist_eq, hsum_eq, houter, ← Finset.sum_sub_distrib]
  have hcell_y : ∀ j ∈ Finset.range m,
      |(∫ _ in (c + (j : ℝ) * hy)..(c + ((j : ℝ) + 1) * hy),
          ∑ i ∈ Finset.range n,
            ∫ _ in (a + (i : ℝ) * hx)..(a + ((i : ℝ) + 1) * hx),
              g (a + ((i : ℝ) + θ₁) * hx, c + ((j : ℝ) + θ₂) * hy)) -
        (∫ y in (c + (j : ℝ) * hy)..(c + ((j : ℝ) + 1) * hy),
          ∫ r in a..b, g (r, y))| ≤
      (ε / (2 * (d - c))) * hy := fun j hj ↦ by
    have hj_lt : j < m := Finset.mem_range.1 hj
    have hj1_le : ((j : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj_lt
    have hyl_le_yr : c + (j : ℝ) * hy ≤ c + ((j : ℝ) + 1) * hy := by linarith
    have hyr_le_d : c + ((j : ℝ) + 1) * hy ≤ d := by
      have hmh : (m : ℝ) * hy = d - c := mul_div_cancel₀ (d - c) hm_real.ne'
      have hmul : ((j : ℝ) + 1) * hy ≤ (m : ℝ) * hy := mul_le_mul_of_nonneg_right hj1_le hhy_pos.le
      linarith
    have hy_sub : Icc (c + (j : ℝ) * hy) (c + ((j : ℝ) + 1) * hy) ⊆ Icc c d :=
      Set.Icc_subset_Icc (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hhy_pos.le]) hyr_le_d
    have hη_mem : c + ((j : ℝ) + θ₂) * hy ∈ Icc c d :=
      hy_sub ⟨by linarith [mul_nonneg hθ₂.1 hhy_pos.le],
        by linarith [mul_le_mul_of_nonneg_right hθ₂.2 hhy_pos.le]⟩
    have hint_outer : IntervalIntegrable (fun y ↦ ∫ r in a..b, g (r, y)) volume
        (c + (j : ℝ) * hy) (c + ((j : ℝ) + 1) * hy) :=
      (hcont_outer.mono (by rwa [Set.uIcc_of_le hyl_le_yr])).intervalIntegrable
    rw [← intervalIntegral.integral_sub intervalIntegrable_const hint_outer]
    have hbd_y := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * (d - c)))
      (a := c + (j : ℝ) * hy) (b := c + ((j : ℝ) + 1) * hy)
      (f := fun y ↦ (∑ i ∈ Finset.range n,
          ∫ _ in (a + (i : ℝ) * hx)..(a + ((i : ℝ) + 1) * hx),
            g (a + ((i : ℝ) + θ₁) * hx, c + ((j : ℝ) + θ₂) * hy)) -
        ∫ r in a..b, g (r, y)) fun y hy_mem ↦ by
      rw [Set.uIoc_of_le hyl_le_yr] at hy_mem
      have hy_Icc : y ∈ Icc c d := hy_sub ⟨hy_mem.1.le, hy_mem.2⟩
      have hgy_cont : ContinuousOn (fun r ↦ g (r, y)) (Icc a b) :=
        hg.comp (continuous_id.prodMk continuous_const).continuousOn fun r hr ↦ ⟨hr, hy_Icc⟩
      rw [intervalIntegral_uniform_grid hgy_cont hab hn_pos, ← Finset.sum_sub_distrib,
        Real.norm_eq_abs]
      have hcell_x : ∀ i ∈ Finset.range n,
          |(∫ _ in (a + (i : ℝ) * hx)..(a + ((i : ℝ) + 1) * hx),
              g (a + ((i : ℝ) + θ₁) * hx, c + ((j : ℝ) + θ₂) * hy)) -
            (∫ r in (a + (i : ℝ) * hx)..(a + ((i : ℝ) + 1) * hx), g (r, y))| ≤
          (ε / (2 * (b - a) * (d - c))) * hx := fun i hi ↦ by
        have hi_lt : i < n := Finset.mem_range.1 hi
        have hi1_le : ((i : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi_lt
        have hxl_le_xr : a + (i : ℝ) * hx ≤ a + ((i : ℝ) + 1) * hx := by linarith
        have hxr_le_b : a + ((i : ℝ) + 1) * hx ≤ b := by
          have hnh : (n : ℝ) * hx = b - a := mul_div_cancel₀ (b - a) hn_real.ne'
          have hmul : ((i : ℝ) + 1) * hx ≤ (n : ℝ) * hx :=
            mul_le_mul_of_nonneg_right hi1_le hhx_pos.le
          linarith
        have hx_sub : Icc (a + (i : ℝ) * hx) (a + ((i : ℝ) + 1) * hx) ⊆ Icc a b :=
          Set.Icc_subset_Icc
            (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hhx_pos.le]) hxr_le_b
        have hξ_mem : a + ((i : ℝ) + θ₁) * hx ∈ Icc a b :=
          hx_sub ⟨by linarith [mul_nonneg hθ₁.1 hhx_pos.le],
            by linarith [mul_le_mul_of_nonneg_right hθ₁.2 hhx_pos.le]⟩
        have hint_x : IntervalIntegrable (fun r ↦ g (r, y)) volume
            (a + (i : ℝ) * hx) (a + ((i : ℝ) + 1) * hx) :=
          (hgy_cont.mono (by rwa [Set.uIcc_of_le hxl_le_xr])).intervalIntegrable
        rw [← intervalIntegral.integral_sub intervalIntegrable_const hint_x]
        have hbd_x := intervalIntegral.norm_integral_le_of_norm_le_const
          (C := ε / (2 * (b - a) * (d - c)))
          (a := a + (i : ℝ) * hx) (b := a + ((i : ℝ) + 1) * hx)
          (f := fun r ↦ g (a + ((i : ℝ) + θ₁) * hx, c + ((j : ℝ) + θ₂) * hy) - g (r, y))
          fun r hr ↦ by
          rw [Set.uIoc_of_le hxl_le_xr] at hr
          have hr_Icc : r ∈ Icc a b := hx_sub ⟨hr.1.le, hr.2⟩
          have hdist : dist (a + ((i : ℝ) + θ₁) * hx, c + ((j : ℝ) + θ₂) * hy) (r, y) < δ := by
            rw [Prod.dist_eq, max_lt_iff]
            exact ⟨by rw [Real.dist_eq]; exact abs_grid_sample_sub_lt hθ₁ hr.1 hr.2 hhx_lt,
              by rw [Real.dist_eq]; exact abs_grid_sample_sub_lt hθ₂ hy_mem.1 hy_mem.2 hhy_lt⟩
          have hval := hδ_spec _ ⟨hξ_mem, hη_mem⟩ _ ⟨hr_Icc, hy_Icc⟩ hdist
          simpa [Real.norm_eq_abs, Real.dist_eq] using hval.le
        have hwid_x : |(a + ((i : ℝ) + 1) * hx) - (a + (i : ℝ) * hx)| = hx := by
          rw [show (a + ((i : ℝ) + 1) * hx) - (a + (i : ℝ) * hx) = hx by ring, abs_of_pos hhx_pos]
        rw [Real.norm_eq_abs, hwid_x] at hbd_x
        exact hbd_x
      calc
        |∑ i ∈ Finset.range n,
            ((∫ _ in (a + (i : ℝ) * hx)..(a + ((i : ℝ) + 1) * hx),
                g (a + ((i : ℝ) + θ₁) * hx, c + ((j : ℝ) + θ₂) * hy)) -
              ∫ r in (a + (i : ℝ) * hx)..(a + ((i : ℝ) + 1) * hx), g (r, y))|
            ≤ ∑ i ∈ Finset.range n,
                |(∫ _ in (a + (i : ℝ) * hx)..(a + ((i : ℝ) + 1) * hx),
                    g (a + ((i : ℝ) + θ₁) * hx, c + ((j : ℝ) + θ₂) * hy)) -
                  ∫ r in (a + (i : ℝ) * hx)..(a + ((i : ℝ) + 1) * hx), g (r, y)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range n, (ε / (2 * (b - a) * (d - c))) * hx :=
            Finset.sum_le_sum hcell_x
        _ = ε / (2 * (d - c)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            dsimp [hx]
            field_simp [hn_real.ne', hba.ne', hdc.ne']
    have hwid_y : |(c + ((j : ℝ) + 1) * hy) - (c + (j : ℝ) * hy)| = hy := by
      rw [show (c + ((j : ℝ) + 1) * hy) - (c + (j : ℝ) * hy) = hy by ring, abs_of_pos hhy_pos]
    rw [Real.norm_eq_abs, hwid_y] at hbd_y
    exact hbd_y
  calc
    |∑ j ∈ Finset.range m,
        ((∫ _ in (c + (j : ℝ) * hy)..(c + ((j : ℝ) + 1) * hy),
            ∑ i ∈ Finset.range n,
              ∫ _ in (a + (i : ℝ) * hx)..(a + ((i : ℝ) + 1) * hx),
                g (a + ((i : ℝ) + θ₁) * hx, c + ((j : ℝ) + θ₂) * hy)) -
          ∫ y in (c + (j : ℝ) * hy)..(c + ((j : ℝ) + 1) * hy),
            ∫ r in a..b, g (r, y))|
        ≤ ∑ j ∈ Finset.range m,
            |(∫ _ in (c + (j : ℝ) * hy)..(c + ((j : ℝ) + 1) * hy),
                ∑ i ∈ Finset.range n,
                  ∫ _ in (a + (i : ℝ) * hx)..(a + ((i : ℝ) + 1) * hx),
                    g (a + ((i : ℝ) + θ₁) * hx, c + ((j : ℝ) + θ₂) * hy)) -
              ∫ y in (c + (j : ℝ) * hy)..(c + ((j : ℝ) + 1) * hy),
                ∫ r in a..b, g (r, y)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range m, (ε / (2 * (d - c))) * hy := Finset.sum_le_sum hcell_y
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        dsimp [hy]
        field_simp [hm_real.ne', hdc.ne']
    _ < ε := half_lt_self hε

/-- Joint convergence along `atTop ×ˢ atTop` of two-dimensional Riemann sums on
$[a, b] \times [c, d]$ using right endpoints in the first coordinate and left endpoints in the
second coordinate. -/
theorem tendsto_riemannSum_rect {a b c d : ℝ} {g : ℝ × ℝ → ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hg : ContinuousOn g (Icc a b ×ˢ Icc c d)) :
    Tendsto
      (fun p : ℕ × ℕ ↦ ((b - a) / p.1) * ((d - c) / p.2) *
        ∑ j ∈ Finset.range p.2, ∑ i ∈ Finset.range p.1,
          g (a + ((i : ℝ) + 1) * ((b - a) / p.1), c + (j : ℝ) * ((d - c) / p.2)))
      (atTop ×ˢ atTop) (𝓝 (∫ y in c..d, ∫ r in a..b, g (r, y))) := by
  simpa only [add_zero] using
    tendsto_riemannSum_rect_of_shift hab hcd ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ hg

/-- Convergence in measure of right-endpoint Riemann sums for an almost-surely continuous random
process on $[a, b]$. -/
theorem tendstoInMeasure_riemannSum_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {a b : ℝ} {X : Ω → ℝ → ℝ}
    (hab : a ≤ b)
    (hmeas : ∀ t ∈ Icc a b, AEStronglyMeasurable (fun ω ↦ X ω t) P)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X ω) (Icc a b)) :
    TendstoInMeasure P
      (fun (n : ℕ) (ω : Ω) ↦ ((b - a) / n) * ∑ i ∈ Finset.range n,
        X ω (a + ((i : ℝ) + 1) * ((b - a) / n)))
      atTop (fun ω ↦ ∫ r in a..b, X ω r) := by
  have hsum_meas : ∀ n : ℕ, AEStronglyMeasurable
      (fun ω ↦ ((b - a) / n) * ∑ i ∈ Finset.range n,
        X ω (a + ((i : ℝ) + 1) * ((b - a) / n))) P := fun n ↦ by
    refine AEStronglyMeasurable.const_mul ?_ _
    refine Finset.aestronglyMeasurable_fun_sum (Finset.range n) fun i hi ↦ ?_
    have hi_lt : i < n := Finset.mem_range.1 hi
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
    have hmem : a + ((i : ℝ) + 1) * ((b - a) / n) ∈ Icc a b := by
      have hh : 0 ≤ (b - a) / n := div_nonneg (sub_nonneg.2 hab) hn_pos.le
      have hi1_le : ((i : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi_lt
      refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) i], ?_⟩
      have hmul : ((i : ℝ) + 1) * ((b - a) / n) ≤ (n : ℝ) * ((b - a) / n) :=
        mul_le_mul_of_nonneg_right hi1_le hh
      rw [mul_div_cancel₀ (b - a) hn_pos.ne'] at hmul
      linarith
    exact hmeas _ hmem
  have hae : ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ ((b - a) / n) * ∑ i ∈ Finset.range n,
        X ω (a + ((i : ℝ) + 1) * ((b - a) / n)))
      atTop (𝓝 (∫ r in a..b, X ω r)) := by
    filter_upwards [hcont] with ω hω using tendsto_riemannSum_Icc hab hω
  exact tendstoInMeasure_of_tendsto_ae hsum_meas hae

/-- Joint convergence in measure along `atTop ×ˢ atTop` of two-dimensional Riemann sums for an
almost-surely jointly continuous random field on $[a, b] \times [c, d]$. -/
theorem tendstoInMeasure_riemannSum_rect {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {a b c d : ℝ} {X : Ω → ℝ → ℝ → ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hmeas : ∀ t ∈ Icc a b, ∀ y ∈ Icc c d, AEStronglyMeasurable (fun ω ↦ X ω t y) P)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun p : ℝ × ℝ ↦ X ω p.1 p.2) (Icc a b ×ˢ Icc c d)) :
    TendstoInMeasure P
      (fun (p : ℕ × ℕ) (ω : Ω) ↦ ((b - a) / p.1) * ((d - c) / p.2) *
        ∑ j ∈ Finset.range p.2, ∑ i ∈ Finset.range p.1,
          X ω (a + ((i : ℝ) + 1) * ((b - a) / p.1)) (c + (j : ℝ) * ((d - c) / p.2)))
      (atTop ×ˢ atTop) (fun ω ↦ ∫ y in c..d, ∫ r in a..b, X ω r y) := by
  have hsum_meas : ∀ p : ℕ × ℕ, AEStronglyMeasurable
      (fun ω ↦ ((b - a) / p.1) * ((d - c) / p.2) *
        ∑ j ∈ Finset.range p.2, ∑ i ∈ Finset.range p.1,
          X ω (a + ((i : ℝ) + 1) * ((b - a) / p.1)) (c + (j : ℝ) * ((d - c) / p.2))) P := by
    rintro ⟨n, m⟩
    refine AEStronglyMeasurable.const_mul ?_ _
    refine Finset.aestronglyMeasurable_fun_sum (Finset.range m) fun j hj ↦
      Finset.aestronglyMeasurable_fun_sum (Finset.range n) fun i hi ↦ ?_
    have hi_lt : i < n := Finset.mem_range.1 hi
    have hj_lt : j < m := Finset.mem_range.1 hj
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
    have ht_mem : a + ((i : ℝ) + 1) * ((b - a) / n) ∈ Icc a b := by
      have hh : 0 ≤ (b - a) / n := div_nonneg (sub_nonneg.2 hab) hn_pos.le
      have hi1_le : ((i : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi_lt
      refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) i], ?_⟩
      have hmul := mul_le_mul_of_nonneg_right hi1_le hh
      rw [mul_div_cancel₀ (b - a) hn_pos.ne'] at hmul
      linarith
    have hy_mem : c + (j : ℝ) * ((d - c) / m) ∈ Icc c d := by
      have hh : 0 ≤ (d - c) / m := div_nonneg (sub_nonneg.2 hcd) hm_pos.le
      have hj_le : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hj_lt.le
      refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) j], ?_⟩
      have hmul := mul_le_mul_of_nonneg_right hj_le hh
      rw [mul_div_cancel₀ (d - c) hm_pos.ne'] at hmul
      linarith
    exact hmeas _ ht_mem _ hy_mem
  have hae : ∀ᵐ ω ∂P, Tendsto
      (fun p : ℕ × ℕ ↦ ((b - a) / p.1) * ((d - c) / p.2) *
        ∑ j ∈ Finset.range p.2, ∑ i ∈ Finset.range p.1,
          X ω (a + ((i : ℝ) + 1) * ((b - a) / p.1)) (c + (j : ℝ) * ((d - c) / p.2)))
      (atTop ×ˢ atTop) (𝓝 (∫ y in c..d, ∫ r in a..b, X ω r y)) := by
    filter_upwards [hcont] with ω hω
    exact tendsto_riemannSum_rect (g := fun p : ℝ × ℝ ↦ X ω p.1 p.2) hab hcd hω
  have hlim_meas : AEStronglyMeasurable (fun ω ↦ ∫ y in c..d, ∫ r in a..b, X ω r y) P := by
    obtain ⟨u, hu⟩ := exists_seq_tendsto (atTop ×ˢ atTop : Filter (ℕ × ℕ))
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ hsum_meas (u k)) ?_
    filter_upwards [hae] with ω hω using hω.comp hu
  exact tendstoInMeasure_of_tendsto_ae_of_countable hsum_meas hlim_meas hae

end RiemannSums

end ProbabilityTheory
