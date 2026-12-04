module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import PaperLib.Probability.SingularSPDE.WholeLineSHE.HeatEstimates
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshShift

/-!
# Smooth Cutoffs, Heat-Kernel Domination, and $L^1$ Mollification for Duhamel Testing

This module collects the analytic prerequisites for the backward heat-kernel Duhamel testing
argument: $L^1$/$L^2$ convergence helpers, compactly supported smooth radial cutoffs $\chi_R$,
truncated backward heat-kernel test functions and their PDE error bounds, and $L^1$ convergence
of Gaussian spatial mollification as $\delta \downarrow 0$.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace ProbabilityTheory

section L1AndCutoffHelpers

/-- Almost-everywhere equality of $L^1$ limits of almost-everywhere equal sequences. -/
public theorem ae_eq_of_tendsto_L1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : ℕ → Ω → ℝ} {X Y : Ω → ℝ}
    (hfg : ∀ n, f n =ᵐ[μ] g n)
    (hfX : ∀ n, Integrable (fun om ↦ |f n om - X om|) μ)
    (hgY : ∀ n, Integrable (fun om ↦ |g n om - Y om|) μ)
    (hXY : Integrable (fun om ↦ |X om - Y om|) μ)
    (htf : Tendsto (fun n ↦ ∫ om, |f n om - X om| ∂μ) atTop (𝓝 0))
    (htg : Tendsto (fun n ↦ ∫ om, |g n om - Y om| ∂μ) atTop (𝓝 0)) :
    X =ᵐ[μ] Y := by
  have hle : ∀ n, ∫ om, |X om - Y om| ∂μ ≤
      (∫ om, |f n om - X om| ∂μ) + ∫ om, |g n om - Y om| ∂μ := fun n ↦ by
    rw [← integral_add (hfX n) (hgY n)]
    refine integral_mono_ae hXY ((hfX n).add (hgY n)) ?_
    filter_upwards [hfg n] with om h
    have : X om - Y om = (X om - f n om) + (g n om - Y om) := by rw [h]; ring
    rw [this]
    calc |(X om - f n om) + (g n om - Y om)|
        ≤ |X om - f n om| + |g n om - Y om| := abs_add_le _ _
      _ = |f n om - X om| + |g n om - Y om| := by rw [abs_sub_comm]
  have h0_le : ∫ om, |X om - Y om| ∂μ ≤ 0 :=
    ge_of_tendsto (by simpa using htf.add htg) (Eventually.of_forall hle)
  have h0 : ∫ om, |X om - Y om| ∂μ = 0 :=
    le_antisymm h0_le (integral_nonneg fun _ ↦ abs_nonneg _)
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ abs_nonneg _) hXY).mp h0
  exact hae0.mono fun om h ↦ sub_eq_zero.mp (abs_eq_zero.mp h)

/-- On a probability space, $L^2$-bounded sequences converging a.e. to $0$ converge to $0$ in
$L^1$. -/
public theorem tendsto_integral_abs_of_ae_tendsto_L2_bdd {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hlp : ∀ n, MemLp (f n) 2 μ)
    (hbd : ∀ n, ∫ om, (f n om) ^ 2 ∂μ ≤ M)
    (htend : ∀ᵐ om ∂μ, Tendsto (fun n ↦ f n om) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ om, |f n om| ∂μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K : ℝ := max 1 (4 * M / ε)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMK : M / K ≤ ε / 4 := by
    by_cases hM0 : M = 0
    · rw [hM0, zero_div]; linarith
    · have hK_ge : 4 * M / ε ≤ K := le_max_right _ _
      rw [div_le_iff₀ hK_pos]
      calc M = (ε / 4) * (4 * M / ε) := by field_simp [hε.ne']
        _ ≤ (ε / 4) * K := mul_le_mul_of_nonneg_left hK_ge (by positivity)
  have htrunc : Tendsto (fun n ↦ ∫ om, min |f n om| K ∂μ) atTop (𝓝 0) := by
    have h0 : (∫ _ : Ω, (0 : ℝ) ∂μ) = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ K)
      (fun n ↦ (hlp n).abs.aestronglyMeasurable.inf aestronglyMeasurable_const) (integrable_const K)
      (fun n ↦ .of_forall fun om ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) hK_pos.le)]
      exact min_le_right _ _
    · filter_upwards [htend] with om hom
      have habs : Tendsto (fun n ↦ |f n om|) atTop (𝓝 0) := by simpa [abs_zero] using hom.abs
      simpa [min_eq_left hK_pos.le] using habs.min (tendsto_const_nhds (x := K))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htrunc) (ε / 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hpt : ∀ om, |f n om| ≤ min |f n om| K + (f n om) ^ 2 / K := fun om ↦ by
    by_cases hle : |f n om| ≤ K
    · rw [min_eq_left hle]; linarith [div_nonneg (sq_nonneg (f n om)) hK_pos.le]
    · have hgt : K < |f n om| := not_le.mp hle
      have h1 : 0 ≤ min |f n om| K := le_min (abs_nonneg _) hK_pos.le
      have h2 : |f n om| ≤ (f n om) ^ 2 / K := by
        rw [le_div_iff₀ hK_pos, ← sq_abs, sq]
        exact mul_le_mul_of_nonneg_left hgt.le (abs_nonneg _)
      linarith
  have hmin_int : Integrable (fun om ↦ min |f n om| K) μ :=
    (integrable_const K).mono' ((hlp n).abs.aestronglyMeasurable.inf aestronglyMeasurable_const)
      (.of_forall fun om ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) hK_pos.le)]
        exact min_le_right _ _)
  have hsq_int : Integrable (fun om ↦ (f n om) ^ 2 / K) μ := (hlp n).integrable_sq.div_const K
  have hint_le : ∫ om, |f n om| ∂μ ≤ (∫ om, min |f n om| K ∂μ) + M / K := by
    calc ∫ om, |f n om| ∂μ
        ≤ ∫ om, (min |f n om| K + (f n om) ^ 2 / K) ∂μ :=
          integral_mono ((hlp n).integrable one_le_two).abs (hmin_int.add hsq_int) hpt
      _ = (∫ om, min |f n om| K ∂μ) + (∫ om, (f n om) ^ 2 ∂μ) / K := by
          rw [integral_add hmin_int hsq_int, integral_div]
      _ ≤ (∫ om, min |f n om| K ∂μ) + M / K :=
          add_le_add le_rfl (div_le_div_of_nonneg_right (hbd n) hK_pos.le)
  have hmin_lt : ∫ om, min |f n om| K ∂μ < ε / 2 := by
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (integral_nonneg fun om ↦ le_min (abs_nonneg _) hK_pos.le)] at hdist
    exact hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  linarith

/-- Cauchy–Schwarz bound $\int |f|\,d\mu \le \sqrt{\int f^2\,d\mu}$ on a probability space. -/
public lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ∫ om, |f om| ∂μ ≤ √(∫ om, (f om) ^ 2 ∂μ) := by
  set t : ℝ := √(∫ om, (f om) ^ 2 ∂μ)
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le ht_nn with ht0 | ht_pos
  · have hsq0 : ∫ om, (f om) ^ 2 ∂μ = 0 := by
      have hsq : t ^ 2 = ∫ om, (f om) ^ 2 ∂μ :=
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
      rw [← ht0, zero_pow two_ne_zero] at hsq; exact hsq.symm
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      hf.integrable_sq).mp hsq0
    have habs0 : ∫ om, |f om| ∂μ = 0 := by
      refine integral_eq_zero_of_ae (hae0.mono fun om h ↦ ?_)
      simp [sq_eq_zero_iff.mp h]
    rw [habs0, ← ht0]
  · have hpt : ∀ om, 2 * t * |f om| ≤ t ^ 2 + (f om) ^ 2 := fun om ↦ by
      have := sq_nonneg (t - |f om|); rw [sub_sq, sq_abs] at this; linarith
    have hint := integral_mono ((hf.integrable one_le_two).abs.const_mul (2 * t))
      ((integrable_const (t ^ 2)).add hf.integrable_sq) hpt
    simp only [Pi.add_apply] at hint
    rw [integral_const_mul, integral_add (integrable_const _) hf.integrable_sq, integral_const,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul] at hint
    have htsq : t ^ 2 = ∫ om, (f om) ^ 2 ∂μ :=
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
    nlinarith

/-- On a probability space, $L^2$-convergence to $0$ implies $L^1$-convergence to $0$. -/
public theorem tendsto_L1_of_tendsto_L2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ}
    (hlp : ∀ n, MemLp (f n) 2 μ)
    (htend : Tendsto (fun n ↦ ∫ om, (f n om) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ om, |f n om| ∂μ) atTop (𝓝 0) :=
  squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    (fun n ↦ integral_abs_le_sqrt_integral_sq (hlp n))
    (by simpa [Real.sqrt_zero] using htend.sqrt)

private noncomputable def bump0 : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Smooth compactly supported radial cutoff $\chi_R(y) = \mathrm{bump}_0(y / R)$ equal to $1$
on $[-R, R]$ and vanishing outside $(-2R, 2R)$. -/
@[expose] public noncomputable def cutoffChi (R y : ℝ) : ℝ :=
  (⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : ℝ)) (y / R)

/-- Pointwise characterization of `cutoffChi` via the unit bump function. -/
public lemma cutoffChi_def (R y : ℝ) :
    cutoffChi R y = (⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : ℝ)) (y / R) := rfl

public lemma cutoffChi_contDiff (R : ℝ) : ContDiff ℝ ∞ (cutoffChi R) :=
  bump0.contDiff.comp (contDiff_id.div_const R)

public lemma cutoffChi_nonneg (R y : ℝ) : 0 ≤ cutoffChi R y := bump0.nonneg

public lemma cutoffChi_le_one (R y : ℝ) : cutoffChi R y ≤ 1 := bump0.le_one

@[simp] public lemma cutoffChi_zero (R : ℝ) : cutoffChi R 0 = 1 := by
  refine bump0.one_of_mem_closedBall ?_
  simp [bump0, zero_div]

public lemma cutoffChi_eq_one_of_abs_le {R y : ℝ} (hR : 0 < R) (hy : |y| ≤ R) :
    cutoffChi R y = 1 := by
  refine bump0.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hR]
  exact (div_le_one hR).mpr hy

public lemma cutoffChi_eq_zero_of_abs_ge {R y : ℝ} (hR : 0 < R) (hy : 2 * R ≤ |y|) :
    cutoffChi R y = 0 := by
  refine bump0.zero_of_le_dist ?_
  rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hR]
  exact (le_div_iff₀ hR).mpr hy

public lemma cutoffChi_hasCompactSupport {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (cutoffChi R) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(2 * R)) (b := 2 * R))
    fun y hy ↦ by
      by_contra hnot
      have hge : 2 * R ≤ |y| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact hy (cutoffChi_eq_zero_of_abs_ge hR hge)

/-- Existence of a smooth compactly supported cutoff function $\chi \in C_c^\infty(\mathbb{R})$
with $0 \le \chi \le 1$, $\chi = 1$ on $[-R, R]$, and $\chi = 0$ outside $(-2R, 2R)$. -/
public theorem exists_smooth_cutoff_radius {R : ℝ} (hR : 0 < R) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ y, 0 ≤ χ y) ∧ (∀ y, χ y ≤ 1) ∧
      (∀ y, |y| ≤ R → χ y = 1) ∧ (∀ y, 2 * R ≤ |y| → χ y = 0) :=
  ⟨cutoffChi R, cutoffChi_contDiff R, cutoffChi_hasCompactSupport hR, cutoffChi_nonneg R,
    cutoffChi_le_one R, fun _ ↦ cutoffChi_eq_one_of_abs_le hR,
    fun _ ↦ cutoffChi_eq_zero_of_abs_ge hR⟩

private lemma hasDerivAt_cutoffChi {R : ℝ} (y : ℝ) :
    HasDerivAt (cutoffChi R) (R⁻¹ * deriv bump0 (y / R)) y := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u / R) R⁻¹ y := by
    simpa [one_div] using (hasDerivAt_id y).div_const R
  have h2 : HasDerivAt bump0 (deriv bump0 (y / R)) (y / R) :=
    ((bump0.contDiff (n := (1 : ℕ∞))).differentiable (by simp) (y / R)).hasDerivAt
  exact (h2.comp y h1).congr_deriv (mul_comm _ _)

private lemma hasDerivAt_deriv_cutoffChi {R : ℝ} (y : ℝ) :
    HasDerivAt (deriv (cutoffChi R)) (R⁻¹ ^ 2 * deriv (deriv bump0) (y / R)) y := by
  have heq : deriv (cutoffChi R) = fun u ↦ R⁻¹ * deriv bump0 (u / R) := by
    ext u; exact (hasDerivAt_cutoffChi u).deriv
  rw [heq]
  have h1 : HasDerivAt (fun u : ℝ ↦ u / R) R⁻¹ y := by
    simpa [one_div] using (hasDerivAt_id y).div_const R
  have hdb : ContDiff ℝ (1 : ℕ) (deriv bump0) :=
    (contDiff_succ_iff_deriv.mp (bump0.contDiff (n := (2 : ℕ∞)))).2.2
  have h2 : HasDerivAt (deriv bump0) (deriv (deriv bump0) (y / R)) (y / R) :=
    (hdb.differentiable (by simp) (y / R)).hasDerivAt
  have hcomp := h2.comp y h1
  exact (hcomp.const_mul R⁻¹).congr_deriv (by ring)

public lemma exists_cutoffChi_deriv_bound :
    ∃ Cb ≥ (0 : ℝ), ∀ R ≥ (1 : ℝ), ∀ y : ℝ,
      |deriv (cutoffChi R) y| ≤ Cb ∧
      |deriv (deriv (cutoffChi R)) y| ≤ Cb ∧
      (|y| < R → deriv (cutoffChi R) y = 0 ∧ deriv (deriv (cutoffChi R)) y = 0) ∧
      (2 * R < |y| → deriv (cutoffChi R) y = 0 ∧ deriv (deriv (cutoffChi R)) y = 0) := by
  have hdb1_cd : ContDiff ℝ (2 : ℕ) (deriv bump0) :=
    (contDiff_succ_iff_deriv.mp (bump0.contDiff (n := (3 : ℕ∞)))).2.2
  have hdb2_cd : ContDiff ℝ (1 : ℕ) (deriv (deriv bump0)) :=
    (contDiff_succ_iff_deriv.mp hdb1_cd).2.2
  obtain ⟨C1, hC1⟩ := hdb1_cd.continuous.bounded_above_of_compact_support
    bump0.hasCompactSupport.deriv
  obtain ⟨C2, hC2⟩ := hdb2_cd.continuous.bounded_above_of_compact_support
    bump0.hasCompactSupport.deriv.deriv
  let Cb : ℝ := max 0 (max C1 C2)
  have hdb_in : ∀ u : ℝ, |u| < 1 → deriv bump0 u = 0 ∧ deriv (deriv bump0) u = 0 := fun u hu ↦ by
    have hmem : u ∈ Metric.ball (0 : ℝ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; exact hu
    have hev : bump0 =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hmem) fun v hv ↦
        bump0.one_of_mem_closedBall (Metric.ball_subset_closedBall hv)
    have hd1 : deriv bump0 =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hmem) fun v hv ↦ by
        have hv' : bump0 =ᶠ[𝓝 v] fun _ ↦ (1 : ℝ) :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hv) fun w hw ↦
            bump0.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)
        rw [hv'.deriv_eq, deriv_const]
    exact ⟨by rw [hev.deriv_eq, deriv_const], by rw [hd1.deriv_eq, deriv_const]⟩
  have hdb_out : ∀ u : ℝ, 2 < |u| → deriv bump0 u = 0 ∧ deriv (deriv bump0) u = 0 := fun u hu ↦ by
    have hopen : IsOpen {v : ℝ | 2 < |v|} := isOpen_lt continuous_const continuous_abs
    have hev : bump0 =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hu) fun v hv ↦
        bump0.zero_of_le_dist (by rw [dist_zero_right, Real.norm_eq_abs]; exact le_of_lt hv)
    have hd1 : deriv bump0 =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hu) fun v hv ↦ by
        have hv' : bump0 =ᶠ[𝓝 v] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (hopen.mem_nhds hv) fun w hw ↦
            bump0.zero_of_le_dist (by rw [dist_zero_right, Real.norm_eq_abs]; exact le_of_lt hw)
        rw [hv'.deriv_eq, deriv_const]
    exact ⟨by rw [hev.deriv_eq, deriv_const], by rw [hd1.deriv_eq, deriv_const]⟩
  refine ⟨Cb, le_max_left _ _, fun R hR y ↦ ?_⟩
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hRinv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have hd1 := (hasDerivAt_cutoffChi (R := R) y).deriv
  have hd2 := (hasDerivAt_deriv_cutoffChi (R := R) y).deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hd1, abs_mul, abs_of_pos (inv_pos.mpr hRpos)]
    calc R⁻¹ * |deriv bump0 (y / R)| ≤ 1 * C1 :=
          mul_le_mul hRinv (by simpa [Real.norm_eq_abs] using hC1 (y / R)) (abs_nonneg _)
            zero_le_one
      _ ≤ Cb := by rw [one_mul]; exact (le_max_left C1 C2).trans (le_max_right 0 _)
  · rw [hd2, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hRpos) 2)]
    have hsq : R⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_nonneg.mpr hRpos.le]
    calc R⁻¹ ^ 2 * |deriv (deriv bump0) (y / R)| ≤ 1 * C2 :=
          mul_le_mul hsq (by simpa [Real.norm_eq_abs] using hC2 (y / R)) (abs_nonneg _)
            zero_le_one
      _ ≤ Cb := by rw [one_mul]; exact (le_max_right C1 C2).trans (le_max_right 0 _)
  · intro hy
    have hu : |y / R| < 1 := by rw [abs_div, abs_of_pos hRpos]; exact (div_lt_one hRpos).mpr hy
    rw [hd1, hd2, (hdb_in _ hu).1, (hdb_in _ hu).2, mul_zero, mul_zero]; exact ⟨rfl, rfl⟩
  · intro hy
    have hu : 2 < |y / R| := by rw [abs_div, abs_of_pos hRpos]; exact (lt_div_iff₀ hRpos).mpr hy
    rw [hd1, hd2, (hdb_out _ hu).1, (hdb_out _ hu).2, mul_zero, mul_zero]; exact ⟨rfl, rfl⟩

/-- Uniform Gaussian comparison for heat kernels with time in $[\delta, r_1]$:
$G_\alpha(r, u) \le \sqrt{r_1 / \delta} \, G_\alpha(r_1, u)$. -/
public theorem lineHeatKernel_le_of_Icc {α δ r r₁ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hδr : δ ≤ r) (hrr₁ : r ≤ r₁) (u : ℝ) :
    lineHeatKernel α r u ≤ √(r₁ / δ) * lineHeatKernel α r₁ u := by
  have hr : 0 < r := hδ.trans_le hδr
  have hr₁ : 0 < r₁ := hr.trans_le hrr₁
  rw [lineHeatKernel_of_pos hα hr, lineHeatKernel_of_pos hα hr₁]
  have hexp : Real.exp (-(u ^ 2) / (2 * α * r)) ≤ Real.exp (-(u ^ 2) / (2 * α * r₁)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg u) (by positivity)
      (mul_le_mul_of_nonneg_left hrr₁ (by positivity))
  have hpref : (2 * Real.pi * α * r) ^ (-(1 / 2 : ℝ)) ≤
      √(r₁ / δ) * (2 * Real.pi * α * r₁) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_div hr₁.le]
    have h1 : (√(2 * Real.pi * α * r))⁻¹ ≤ (√(2 * Real.pi * α * δ))⁻¹ :=
      inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hδr (by positivity)))
    refine h1.trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi * α),
      Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi * α)]
    have hne1 : √(2 * Real.pi * α) ≠ 0 := by positivity
    have hne2 : √r₁ ≠ 0 := by positivity
    have hne3 : √δ ≠ 0 := by positivity
    field_simp [hne1, hne2, hne3]
  rw [← mul_assoc]
  exact mul_le_mul hpref hexp (Real.exp_pos _).le (by positivity)

private lemma abs_mul_lineHeatKernel_le_double {α r₁ : ℝ} (hα : 0 < α) (hr₁ : 0 < r₁) (u : ℝ) :
    |u| * lineHeatKernel α r₁ u ≤ √(8 * α * r₁) * lineHeatKernel α (2 * r₁) u := by
  rw [lineHeatKernel_of_pos hα hr₁, lineHeatKernel_of_pos hα (by positivity : 0 < 2 * r₁)]
  have hw : |u| / √(4 * α * r₁) ≤ Real.exp (u ^ 2 / (4 * α * r₁)) := by
    let w : ℝ := |u| / √(4 * α * r₁)
    have hw_nn : 0 ≤ w := by positivity
    have hw_sq : w ^ 2 = u ^ 2 / (4 * α * r₁) := by
      dsimp only [w]; rw [div_pow, sq_abs, Real.sq_sqrt (by positivity)]
    rw [← hw_sq]
    by_cases h1 : w ≤ 1
    · exact h1.trans (Real.one_le_exp (sq_nonneg w))
    · have hgt : 1 ≤ w := le_of_not_ge h1
      calc w ≤ w * w := le_mul_of_one_le_right hw_nn hgt
        _ = w ^ 2 := (sq w).symm
        _ ≤ Real.exp (w ^ 2) := by linarith [Real.add_one_le_exp (w ^ 2)]
  have h1 : |u| * Real.exp (-(u ^ 2) / (4 * α * r₁)) ≤ √(4 * α * r₁) := by
    rw [show -(u ^ 2) / (4 * α * r₁) = -(u ^ 2 / (4 * α * r₁)) by ring, Real.exp_neg]
    have hdiv := (div_le_iff₀ (by positivity : 0 < √(4 * α * r₁))).mp hw
    calc |u| * (Real.exp (u ^ 2 / (4 * α * r₁)))⁻¹
        ≤ (Real.exp (u ^ 2 / (4 * α * r₁)) * √(4 * α * r₁)) *
            (Real.exp (u ^ 2 / (4 * α * r₁)))⁻¹ :=
          mul_le_mul_of_nonneg_right hdiv (inv_nonneg.mpr (Real.exp_pos _).le)
      _ = √(4 * α * r₁) := by
          rw [mul_comm (Real.exp _), mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
  have hexp_split : Real.exp (-(u ^ 2) / (2 * α * r₁)) =
      Real.exp (-(u ^ 2) / (4 * α * r₁)) * Real.exp (-(u ^ 2) / (2 * α * (2 * r₁))) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpref : (2 * Real.pi * α * r₁) ^ (-(1 / 2 : ℝ)) * √(4 * α * r₁) =
      √(8 * α * r₁) * (2 * Real.pi * α * (2 * r₁)) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      show 2 * Real.pi * α * (2 * r₁) = 2 * (2 * Real.pi * α * r₁) by ring,
      show 8 * α * r₁ = 2 * (4 * α * r₁) by ring,
      Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]
    have hne1 : √2 ≠ 0 := by positivity
    have hne2 : √(2 * Real.pi * α * r₁) ≠ 0 := by positivity
    field_simp [hne1, hne2]
  rw [hexp_split]
  calc |u| * ((2 * Real.pi * α * r₁) ^ (-(1 / 2 : ℝ)) *
          (Real.exp (-(u ^ 2) / (4 * α * r₁)) * Real.exp (-(u ^ 2) / (2 * α * (2 * r₁)))))
      = ((2 * Real.pi * α * r₁) ^ (-(1 / 2 : ℝ)) * (|u| * Real.exp (-(u ^ 2) / (4 * α * r₁)))) *
          Real.exp (-(u ^ 2) / (2 * α * (2 * r₁))) := by ring
    _ ≤ ((2 * Real.pi * α * r₁) ^ (-(1 / 2 : ℝ)) * √(4 * α * r₁)) *
          Real.exp (-(u ^ 2) / (2 * α * (2 * r₁))) := by gcongr
    _ = √(8 * α * r₁) * ((2 * Real.pi * α * (2 * r₁)) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(u ^ 2) / (2 * α * (2 * r₁)))) := by rw [hpref]; ring

/-- Uniform squared heat-kernel domination on $[\delta, r_1]$ by a multiple of
$G_\alpha(r_1 / 2, u)$. -/
public theorem lineHeatKernel_sq_le_half {α δ r r₁ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hδr : δ ≤ r) (hrr₁ : r ≤ r₁) (u : ℝ) :
    lineHeatKernel α r u ^ 2 ≤ (√(r₁ / (4 * Real.pi * α)) / δ) *
      lineHeatKernel α (r₁ / 2) u := by
  have hr : 0 < r := hδ.trans_le hδr
  have hr₁ : 0 < r₁ := hr.trans_le hrr₁
  calc lineHeatKernel α r u ^ 2
      ≤ (√(r₁ / δ) * lineHeatKernel α r₁ u) ^ 2 :=
        pow_le_pow_left₀ (lineHeatKernel_nonneg _ _ _) (lineHeatKernel_le_of_Icc hα hδ hδr hrr₁ u) 2
    _ = (r₁ / δ) * lineHeatKernel α r₁ u ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
    _ = (r₁ / δ) * ((2 * √(Real.pi * α * r₁))⁻¹ * lineHeatKernel α (r₁ / 2) u) := by
        rw [lineHeatKernel_sq_eq hα hr₁ u]
        congr 2
        rw [lineHeatKernel_of_pos (half_pos hα) hr₁, lineHeatKernel_of_pos hα (half_pos hr₁)]
        congr 2 <;> ring
    _ = (√(r₁ / (4 * Real.pi * α)) / δ) * lineHeatKernel α (r₁ / 2) u := by
        rw [← mul_assoc]; congr 1
        have h4 : √(4 * Real.pi * α) = 2 * √(Real.pi * α) := by
          rw [show 4 * Real.pi * α = 2 ^ 2 * (Real.pi * α) by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
        rw [Real.sqrt_div hr₁.le, h4, Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α)]
        have hne1 : √(Real.pi * α) ≠ 0 := by positivity
        have hne2 : √r₁ ≠ 0 := by positivity
        have hne3 : δ ≠ 0 := hδ.ne'
        have hsq : √r₁ ^ 2 = r₁ := Real.sq_sqrt hr₁.le
        field_simp [hne1, hne2, hne3]
        nlinarith [hsq]

/-- Truncated backward heat-kernel test function $\chi_R(y) G_\alpha(t + \delta - s, x - y)$. -/
@[expose] public noncomputable def truncHeatPhi (α t δ x R s y : ℝ) : ℝ :=
  cutoffChi R y * lineHeatKernel α (t + δ - s) (x - y)

/-- Unfolding lemma for `truncHeatPhi`. -/
public lemma truncHeatPhi_def (α t δ x R s y : ℝ) :
    truncHeatPhi α t δ x R s y = cutoffChi R y * lineHeatKernel α (t + δ - s) (x - y) := rfl

/-- Time derivative $\partial_s \Phi_{R}(s, y)$ of `truncHeatPhi`. -/
@[expose] public noncomputable def truncHeatDs (α t δ x R s y : ℝ) : ℝ :=
  cutoffChi R y * ((1 / (2 * (t + δ - s)) - (x - y) ^ 2 / (2 * α * (t + δ - s) ^ 2)) *
    lineHeatKernel α (t + δ - s) (x - y))

/-- Unfolding lemma for `truncHeatDs`. -/
public lemma truncHeatDs_def (α t δ x R s y : ℝ) :
    truncHeatDs α t δ x R s y = cutoffChi R y *
      ((1 / (2 * (t + δ - s)) - (x - y) ^ 2 / (2 * α * (t + δ - s) ^ 2)) *
        lineHeatKernel α (t + δ - s) (x - y)) := rfl

/-- Second spatial derivative $\partial_{yy} \Phi_R(s, y)$ of `truncHeatPhi`. -/
@[expose] public noncomputable def truncHeatDyy (α t δ x R s y : ℝ) : ℝ :=
  deriv (deriv (cutoffChi R)) y * lineHeatKernel α (t + δ - s) (x - y) +
    2 * deriv (cutoffChi R) y *
      ((x - y) / (α * (t + δ - s)) * lineHeatKernel α (t + δ - s) (x - y)) +
    cutoffChi R y * (((x - y) ^ 2 / (α ^ 2 * (t + δ - s) ^ 2) - 1 / (α * (t + δ - s))) *
      lineHeatKernel α (t + δ - s) (x - y))

/-- Unfolding lemma for `truncHeatDyy`. -/
public lemma truncHeatDyy_def (α t δ x R s y : ℝ) :
    truncHeatDyy α t δ x R s y =
      deriv (deriv (cutoffChi R)) y * lineHeatKernel α (t + δ - s) (x - y) +
        2 * deriv (cutoffChi R) y *
          ((x - y) / (α * (t + δ - s)) * lineHeatKernel α (t + δ - s) (x - y)) +
        cutoffChi R y * (((x - y) ^ 2 / (α ^ 2 * (t + δ - s) ^ 2) - 1 / (α * (t + δ - s))) *
          lineHeatKernel α (t + δ - s) (x - y)) := rfl

/-- Backward heat-equation cutoff error $(\partial_s + \frac{\alpha}{2} \partial_{yy}) \Phi_R$. -/
@[expose] public noncomputable def truncHeatErr (α t δ x R s y : ℝ) : ℝ :=
  (α / 2) * (deriv (deriv (cutoffChi R)) y * lineHeatKernel α (t + δ - s) (x - y) +
    2 * deriv (cutoffChi R) y *
      ((x - y) / (α * (t + δ - s)) * lineHeatKernel α (t + δ - s) (x - y)))

/-- Unfolding lemma for `truncHeatErr`. -/
public lemma truncHeatErr_def (α t δ x R s y : ℝ) :
    truncHeatErr α t δ x R s y =
      (α / 2) * (deriv (deriv (cutoffChi R)) y * lineHeatKernel α (t + δ - s) (x - y) +
        2 * deriv (cutoffChi R) y *
          ((x - y) / (α * (t + δ - s)) * lineHeatKernel α (t + δ - s) (x - y))) := rfl

public lemma truncHeat_pde {α t δ x R s y : ℝ} (hα : 0 < α) (hs : s < t + δ) :
    truncHeatDs α t δ x R s y + (α / 2) * truncHeatDyy α t δ x R s y =
      truncHeatErr α t δ x R s y := by
  dsimp only [truncHeatDs, truncHeatDyy, truncHeatErr]
  have hr : t + δ - s ≠ 0 := (sub_pos.mpr hs).ne'
  have hα' : α ≠ 0 := hα.ne'
  field_simp [hα', hr]; ring

public lemma truncHeatPhi_contDiff_y {α t δ x R s : ℝ} (hα : 0 < α) (hs : s < t + δ) :
    ContDiff ℝ ∞ (truncHeatPhi α t δ x R s) := by
  have hr : 0 < t + δ - s := sub_pos.mpr hs
  have heq : truncHeatPhi α t δ x R s = fun y ↦ cutoffChi R y *
      ((2 * Real.pi * α * (t + δ - s)) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((x - y) ^ 2) / (2 * α * (t + δ - s)))) := by
    ext y; dsimp only [truncHeatPhi]; rw [lineHeatKernel_of_pos hα hr]
  rw [heq]
  exact (cutoffChi_contDiff R).mul
    (contDiff_const.mul (Real.contDiff_exp.comp
      ((((contDiff_const.sub contDiff_id).pow 2).neg).div_const _)))

public lemma hasDerivAt_truncHeatPhi_s {α t δ x R s y : ℝ} (hα : 0 < α) (hs : s < t + δ) :
    HasDerivAt (fun s' ↦ truncHeatPhi α t δ x R s' y) (truncHeatDs α t δ x R s y) s := by
  have hr : 0 < t + δ - s := sub_pos.mpr hs
  let f : ℝ → ℝ := fun s' ↦ cutoffChi R y * ((2 * Real.pi * α * (t + δ - s')) ^ (-(1 / 2 : ℝ)) *
    Real.exp (-((x - y) ^ 2) / (2 * α * (t + δ - s'))))
  have hev : (fun s' ↦ truncHeatPhi α t δ x R s' y) =ᶠ[𝓝 s] f :=
    Filter.eventually_of_mem ((isOpen_gt' (t + δ)).mem_nhds hs) fun s' hs' ↦ by
      dsimp only [truncHeatPhi, f]; rw [lineHeatKernel_of_pos hα (sub_pos.mpr hs')]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hr_d : HasDerivAt (fun s' : ℝ ↦ t + δ - s') (-1) s :=
    ((hasDerivAt_const s (t + δ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun s' : ℝ ↦ (2 * Real.pi * α * (t + δ - s')) ^ (-(1 / 2 : ℝ)))
      ((-(1 / 2 : ℝ)) * (2 * Real.pi * α * (t + δ - s)) ^ (-(1 / 2 : ℝ) - 1) *
        (2 * Real.pi * α * (-1))) s :=
    ((hr_d.const_mul (2 * Real.pi * α)).rpow_const (p := -(1 / 2 : ℝ))
      (Or.inl (by positivity))).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s' : ℝ ↦ Real.exp (-((x - y) ^ 2) / (2 * α * (t + δ - s'))))
      (Real.exp (-((x - y) ^ 2) / (2 * α * (t + δ - s))) *
        (-((x - y) ^ 2 / (2 * α * (t + δ - s) ^ 2)))) s := by
    have hq : HasDerivAt (fun s' : ℝ ↦ -((x - y) ^ 2) / (2 * α * (t + δ - s')))
        (-((x - y) ^ 2 / (2 * α * (t + δ - s) ^ 2))) s := by
      have hden := (hr_d.const_mul (2 * α)).inv (by positivity)
      refine (hden.const_mul (-((x - y) ^ 2))).congr_deriv ?_
      have hne : α * (t + δ - s) ≠ 0 := by positivity
      field_simp [hne]
    simpa [mul_comm] using hq.exp
  refine ((h1.mul h2).const_mul (cutoffChi R y)).congr_deriv ?_
  dsimp only [truncHeatDs]; rw [lineHeatKernel_of_pos hα hr]
  have hpow : (2 * Real.pi * α * (t + δ - s)) ^ (-(1 / 2 : ℝ) - 1) =
      (2 * Real.pi * α * (t + δ - s)) ^ (-(1 / 2 : ℝ)) * (2 * Real.pi * α * (t + δ - s))⁻¹ := by
    rw [Real.rpow_sub (by positivity), Real.rpow_one, div_eq_mul_inv]
  rw [hpow]
  have hne1 : 2 * Real.pi * α * (t + δ - s) ≠ 0 := by positivity
  have hne2 : t + δ - s ≠ 0 := hr.ne'
  field_simp [hne1, hne2]; ring

public lemma deriv_deriv_truncHeatPhi_y {α t δ x R s y : ℝ} (hα : 0 < α) (_hR : 0 < R)
    (hs : s < t + δ) :
    deriv (deriv (truncHeatPhi α t δ x R s)) y = truncHeatDyy α t δ x R s y := by
  have hr : 0 < t + δ - s := sub_pos.mpr hs
  let g : ℝ → ℝ := fun u ↦ lineHeatKernel α (t + δ - s) (x - u)
  have hg_d1 : ∀ u : ℝ, HasDerivAt g ((x - u) / (α * (t + δ - s)) * g u) u := fun u ↦ by
    have hge : g = fun v ↦ (2 * Real.pi * α * (t + δ - s)) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((x - v) ^ 2) / (2 * α * (t + δ - s))) := by
      ext v; dsimp only [g]; rw [lineHeatKernel_of_pos hα hr]
    rw [hge]
    have hq : HasDerivAt (fun v : ℝ ↦ -((x - v) ^ 2) / (2 * α * (t + δ - s)))
        ((x - u) / (α * (t + δ - s))) u := by
      have hsub : HasDerivAt (fun v : ℝ ↦ x - v) (-1) u :=
        ((hasDerivAt_const u x).sub (hasDerivAt_id u)).congr_deriv (by ring)
      have hsq : HasDerivAt (fun v : ℝ ↦ (x - v) ^ 2) (2 * (x - u) * (-1)) u :=
        (hsub.pow 2).congr_deriv (by ring)
      refine (hsq.neg.div_const (2 * α * (t + δ - s))).congr_deriv ?_
      have hne : α * (t + δ - s) ≠ 0 := by positivity
      field_simp [hne]
    exact (hq.exp.const_mul _).congr_deriv (by ring)
  have hg_d2 : ∀ u : ℝ, HasDerivAt (fun v ↦ (x - v) / (α * (t + δ - s)) * g v)
      (((x - u) ^ 2 / (α ^ 2 * (t + δ - s) ^ 2) - 1 / (α * (t + δ - s))) * g u) u := fun u ↦ by
    have hlin : HasDerivAt (fun v : ℝ ↦ (x - v) / (α * (t + δ - s)))
        ((-1) / (α * (t + δ - s))) u := by
      simpa using ((hasDerivAt_const u x).sub (hasDerivAt_id u)).div_const (α * (t + δ - s))
    refine (hlin.mul (hg_d1 u)).congr_deriv ?_
    have hne : α * (t + δ - s) ≠ 0 := by positivity
    field_simp [hne]; ring
  have hΦ_d1 : ∀ u : ℝ, HasDerivAt (truncHeatPhi α t δ x R s)
      (deriv (cutoffChi R) u * g u + cutoffChi R u * ((x - u) / (α * (t + δ - s)) * g u)) u :=
    fun u ↦ (((cutoffChi_contDiff R).differentiable (by simp) u).hasDerivAt).mul (hg_d1 u)
  have hd1_eq : deriv (truncHeatPhi α t δ x R s) = fun u ↦
      deriv (cutoffChi R) u * g u + cutoffChi R u * ((x - u) / (α * (t + δ - s)) * g u) := by
    ext u; exact (hΦ_d1 u).deriv
  rw [hd1_eq]
  have hχ1 : HasDerivAt (deriv (cutoffChi R)) (deriv (deriv (cutoffChi R)) y) y := by
    have hd := hasDerivAt_deriv_cutoffChi (R := R) y
    rw [hd.deriv]; exact hd
  have hχ0 : HasDerivAt (cutoffChi R) (deriv (cutoffChi R) y) y :=
    ((cutoffChi_contDiff R).differentiable (by simp) y).hasDerivAt
  have htot := (hχ1.mul (hg_d1 y)).add (hχ0.mul (hg_d2 y))
  have hfun : (fun u ↦ deriv (cutoffChi R) u * g u +
      cutoffChi R u * ((x - u) / (α * (t + δ - s)) * g u)) =
      (deriv (cutoffChi R) * g + cutoffChi R * fun v ↦ (x - v) / (α * (t + δ - s)) * g v) := rfl
  rw [hfun, htot.deriv]
  dsimp only [truncHeatDyy, g]; ring

public lemma exists_truncHeatErr_bound {α t δ x : ℝ} (hα : 0 < α) (ht : 0 < t) (hδ : 0 < δ) :
    ∃ K ≥ (0 : ℝ), ∀ R ≥ (1 : ℝ), ∀ s ∈ Icc (0 : ℝ) t, ∀ y : ℝ,
      |truncHeatErr α t δ x R s y| ≤
        (if R ≤ |y| then K * lineHeatKernel α (2 * (t + δ)) (x - y) else 0) := by
  obtain ⟨Cb, hCb, hCb_bd⟩ := exists_cutoffChi_deriv_bound
  let r₁ : ℝ := t + δ
  have hr₁ : 0 < r₁ := by positivity
  let K : ℝ := (α / 2) * Cb * √(r₁ / δ) * (√2 + 2 / (α * δ) * √(8 * α * r₁))
  refine ⟨K, by positivity, fun R hR s hs y ↦ ?_⟩
  have hsr : δ ≤ t + δ - s := by linarith [hs.2]
  have hsr₁ : t + δ - s ≤ r₁ := by dsimp only [r₁]; linarith [hs.1]
  have hsr_pos : 0 < t + δ - s := hδ.trans_le hsr
  by_cases hy : R ≤ |y|
  · rw [ite_eq_left hy]
    have hbd := hCb_bd R hR y
    have hG1 : lineHeatKernel α (t + δ - s) (x - y) ≤
        √(r₁ / δ) * lineHeatKernel α r₁ (x - y) :=
      lineHeatKernel_le_of_Icc hα hδ hsr hsr₁ (x - y)
    have hG2 : lineHeatKernel α r₁ (x - y) ≤ √2 * lineHeatKernel α (2 * r₁) (x - y) := by
      have h := lineHeatKernel_le_of_Icc hα hr₁ le_rfl (by linarith : r₁ ≤ 2 * r₁) (x - y)
      rwa [show 2 * r₁ / r₁ = 2 by field_simp [hr₁.ne']] at h
    have hG3 : |x - y| * lineHeatKernel α r₁ (x - y) ≤
        √(8 * α * r₁) * lineHeatKernel α (2 * r₁) (x - y) :=
      abs_mul_lineHeatKernel_le_double hα hr₁ (x - y)
    dsimp only [truncHeatErr]
    rw [abs_mul, abs_of_pos (by positivity : 0 < α / 2)]
    calc (α / 2) * |deriv (deriv (cutoffChi R)) y * lineHeatKernel α (t + δ - s) (x - y) +
            2 * deriv (cutoffChi R) y *
              ((x - y) / (α * (t + δ - s)) * lineHeatKernel α (t + δ - s) (x - y))|
        ≤ (α / 2) * (|deriv (deriv (cutoffChi R)) y| * lineHeatKernel α (t + δ - s) (x - y) +
            2 * |deriv (cutoffChi R) y| *
              (|x - y| / (α * (t + δ - s)) * lineHeatKernel α (t + δ - s) (x - y))) := by
          refine mul_le_mul_of_nonneg_left
            ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
          · rw [abs_mul, abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
          · rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos zero_lt_two,
              abs_of_pos (mul_pos hα hsr_pos), abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
      _ ≤ (α / 2) * (Cb * (√(r₁ / δ) * (√2 * lineHeatKernel α (2 * r₁) (x - y))) +
            2 * Cb * (1 / (α * δ) * (√(r₁ / δ) *
              (√(8 * α * r₁) * lineHeatKernel α (2 * r₁) (x - y))))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · exact mul_le_mul hbd.2.1 (hG1.trans (mul_le_mul_of_nonneg_left hG2 (by positivity)))
              (lineHeatKernel_nonneg _ _ _) hCb
          · have hinv : (α * (t + δ - s))⁻¹ ≤ (α * δ)⁻¹ :=
              inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hsr hα.le)
            have hmid : |x - y| / (α * (t + δ - s)) * lineHeatKernel α (t + δ - s) (x - y) ≤
                1 / (α * δ) * (√(r₁ / δ) *
                  (√(8 * α * r₁) * lineHeatKernel α (2 * r₁) (x - y))) := by
              rw [div_eq_mul_inv, one_div]
              calc |x - y| * (α * (t + δ - s))⁻¹ * lineHeatKernel α (t + δ - s) (x - y)
                  = (α * (t + δ - s))⁻¹ * (|x - y| * lineHeatKernel α (t + δ - s) (x - y)) := by
                    ring
                _ ≤ (α * δ)⁻¹ * (√(r₁ / δ) * (|x - y| * lineHeatKernel α r₁ (x - y))) :=
                    mul_le_mul hinv (by
                      calc |x - y| * lineHeatKernel α (t + δ - s) (x - y)
                          ≤ |x - y| * (√(r₁ / δ) * lineHeatKernel α r₁ (x - y)) :=
                            mul_le_mul_of_nonneg_left hG1 (abs_nonneg _)
                        _ = √(r₁ / δ) * (|x - y| * lineHeatKernel α r₁ (x - y)) := by ring)
                      (mul_nonneg (abs_nonneg _) (lineHeatKernel_nonneg _ _ _)) (by positivity)
                _ ≤ (α * δ)⁻¹ * (√(r₁ / δ) *
                      (√(8 * α * r₁) * lineHeatKernel α (2 * r₁) (x - y))) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left hG3 (by positivity)) (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hbd.1 zero_le_two) hmid
              (mul_nonneg (div_nonneg (abs_nonneg _) (by positivity)) (lineHeatKernel_nonneg _ _ _))
              (by positivity)
      _ = K * lineHeatKernel α (2 * (t + δ)) (x - y) := by dsimp only [K, r₁]; ring
  · rw [ite_eq_right hy]
    have h0 := (hCb_bd R hR y).2.2.1 (not_le.mp hy)
    dsimp only [truncHeatErr]; rw [h0.1, h0.2]; simp


/-- Product integrability of $(y, \omega) \mapsto F(\omega, y) G_\alpha(r, x - y)$ under an
exponential second-moment bound on $F$. -/
public lemma integrable_pairing_heatKernel {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α r C c : ℝ} (hα : 0 < α) (hr : 0 < r) (hC : 0 ≤ C) (_hc : 0 ≤ c) (x : ℝ)
    {F : Ω → C(ℝ, ℝ)} (hFm : Measurable F)
    (hbd : ∀ y : ℝ, MemLp (fun om ↦ F om y) 2 μ ∧ ∫ om, (F om y) ^ 2 ∂μ ≤ C * Real.exp (c * |y|)) :
    Integrable (Function.uncurry fun (y : ℝ) (om : Ω) ↦ F om y * lineHeatKernel α r (x - y))
      ((volume : Measure ℝ).prod μ) := by
  have hmeas : Measurable (Function.uncurry fun (y : ℝ) (om : Ω) ↦
      F om y * lineHeatKernel α r (x - y)) := by
    have hev : Measurable (fun p : ℝ × Ω ↦ F p.2 p.1) :=
      ((continuous_eval (X := ℝ) (Y := ℝ)).measurable.comp
        ((hFm.comp measurable_snd).prodMk measurable_fst))
    exact hev.mul ((measurable_lineHeatKernel α).comp
      (measurable_const.prodMk (measurable_const.sub measurable_fst)))
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [← hasFiniteIntegral_norm_iff, hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ norm_nonneg _)]
  have hlint_eq : ∫⁻ p : ℝ × Ω, ENNReal.ofReal ‖F p.2 p.1 * lineHeatKernel α r (x - p.1)‖
      ∂((volume : Measure ℝ).prod μ) ≤
      ENNReal.ofReal (√C * ∫ y : ℝ, lineHeatKernel α r (x - y) * Real.exp ((c / 2) * |y|)) := by
    have hmeas' : AEMeasurable (fun p : ℝ × Ω ↦
        ENNReal.ofReal ‖F p.2 p.1 * lineHeatKernel α r (x - p.1)‖) ((volume : Measure ℝ).prod μ) :=
      hmeas.norm.ennreal_ofReal.aemeasurable
    rw [lintegral_prod _ hmeas']
    have hinner : ∀ y : ℝ, ∫⁻ om, ENNReal.ofReal ‖F om y * lineHeatKernel α r (x - y)‖ ∂μ ≤
        ENNReal.ofReal (√C * (lineHeatKernel α r (x - y) * Real.exp ((c / 2) * |y|))) := fun y ↦ by
      have hint_om : Integrable (fun om ↦ |F om y| * lineHeatKernel α r (x - y)) μ :=
        ((hbd y).1.integrable one_le_two).abs.mul_const _
      have hcongr : (fun om ↦ ENNReal.ofReal ‖F om y * lineHeatKernel α r (x - y)‖) =
          fun om ↦ ENNReal.ofReal (|F om y| * lineHeatKernel α r (x - y)) := by
        ext om; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_om
        (.of_forall fun _ ↦ mul_nonneg (abs_nonneg _) (lineHeatKernel_nonneg _ _ _)),
        integral_mul_const]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcs : ∫ om, |F om y| ∂μ ≤ √C * Real.exp ((c / 2) * |y|) := by
        have hle := (integral_abs_le_sqrt_integral_sq (hbd y).1).trans
          (Real.sqrt_le_sqrt (hbd y).2)
        rw [Real.sqrt_mul hC, show √(Real.exp (c * |y|)) = Real.exp ((c / 2) * |y|) by
          rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring] at hle
        exact hle
      calc (∫ om, |F om y| ∂μ) * lineHeatKernel α r (x - y)
          ≤ (√C * Real.exp ((c / 2) * |y|)) * lineHeatKernel α r (x - y) :=
            mul_le_mul_of_nonneg_right hcs (lineHeatKernel_nonneg _ _ _)
        _ = √C * (lineHeatKernel α r (x - y) * Real.exp ((c / 2) * |y|)) := by ring
    calc ∫⁻ y : ℝ, ∫⁻ om, ENNReal.ofReal ‖F om y * lineHeatKernel α r (x - y)‖ ∂μ
        ≤ ∫⁻ y : ℝ, ENNReal.ofReal
            (√C * (lineHeatKernel α r (x - y) * Real.exp ((c / 2) * |y|))) :=
          lintegral_mono hinner
      _ = ENNReal.ofReal (√C * ∫ y : ℝ, lineHeatKernel α r (x - y) * Real.exp ((c / 2) * |y|)) := by
          rw [← integral_const_mul, ← ofReal_integral_eq_lintegral_ofReal
            ((integrable_lineHeatKernel_mul_exp_abs hα hr (c / 2) x).const_mul (√C))
            (.of_forall fun y ↦ mul_nonneg (Real.sqrt_nonneg _)
              (mul_nonneg (lineHeatKernel_nonneg _ _ _) (Real.exp_pos _).le))]
  exact hlint_eq.trans_lt ENNReal.ofReal_lt_top


/-- Compact support from vanishing outside $[-R, R]$. -/
public lemma hasCompactSupport_of_zero_outside {R : ℝ} (hR : 0 ≤ R) {f : ℝ → ℝ}
    (hf : ∀ y : ℝ, R < |y| → f y = 0) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun y hy ↦ by
    by_contra hnot
    have hgt : R < |y| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact hy (hf y hgt)

/-- $L^1$-convergence of Gaussian spatial mollification $\int_{\mathbb{R}} F(\omega, y)
G_\alpha(\delta_n, x - y)\,dy \to F(\omega, x)$ as $\delta_n \downarrow 0^+$ under an exponential
second-moment growth bound on $F : \Omega \to C(\mathbb{R}, \mathbb{R})$. -/
public theorem tendsto_mollify_L1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {α C c : ℝ} (hα : 0 < α) (hC : 0 ≤ C) (hc : 0 ≤ c) (x : ℝ)
    {F : Ω → C(ℝ, ℝ)} (hFm : Measurable F)
    (hbd : ∀ y : ℝ, MemLp (fun om ↦ F om y) 2 μ ∧ ∫ om, (F om y) ^ 2 ∂μ ≤ C * Real.exp (c * |y|))
    {δ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n) (hδ_le : ∀ n, δ n ≤ 1)
    (hδ_tend : Tendsto δ atTop (𝓝 0)) :
    (∀ n, Integrable (fun om ↦ ∫ y, F om y * lineHeatKernel α (δ n) (x - y)) μ) ∧
    Tendsto (fun n ↦ ∫ om, |(∫ y, F om y * lineHeatKernel α (δ n) (x - y)) - F om x| ∂μ)
      atTop (𝓝 0) := by
  have hprod : ∀ n, Integrable (Function.uncurry fun (y : ℝ) (om : Ω) ↦
      F om y * lineHeatKernel α (δ n) (x - y)) ((volume : Measure ℝ).prod μ) :=
    fun n ↦ integrable_pairing_heatKernel hα (hδ_pos n) hC hc x hFm hbd
  refine ⟨fun n ↦ (hprod n).integral_prod_right, ?_⟩
  have hcs : ∀ y : ℝ, ∫ om, |F om y| ∂μ ≤ √C * Real.exp ((c / 2) * |y|) := fun y ↦ by
    have hle := (integral_abs_le_sqrt_integral_sq (hbd y).1).trans (Real.sqrt_le_sqrt (hbd y).2)
    rw [Real.sqrt_mul hC, show √(Real.exp (c * |y|)) = Real.exp ((c / 2) * |y|) by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring] at hle
    exact hle
  have hexp_u_int : Integrable (fun u : ℝ ↦
      lineHeatKernel 1 1 u * Real.exp ((c / 2 * √α) * |u|)) := by
    have h := integrable_lineHeatKernel_mul_exp_abs one_pos one_pos (c / 2 * √α) 0
    refine h.congr (.of_forall fun u ↦ ?_)
    dsimp only; congr 1
    rw [zero_sub, lineHeatKernel_of_pos one_pos one_pos (-u),
      lineHeatKernel_of_pos one_pos one_pos u, neg_sq]
  have habs_shift : ∀ (n : ℕ) (u : ℝ), |x - √(α * δ n) * u| ≤ |x| + √α * |u| := fun n u ↦ by
    have hsq_le : √(α * δ n) ≤ √α := Real.sqrt_le_sqrt (by nlinarith [hδ_le n])
    calc |x - √(α * δ n) * u|
        ≤ |x| + |√(α * δ n) * u| := abs_sub x _
      _ = |x| + √(α * δ n) * |u| := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ |x| + √α * |u| :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hsq_le (abs_nonneg _))
  have hg_int : ∀ n, Integrable (Function.uncurry fun (u : ℝ) (om : Ω) ↦
      F om (x - √(α * δ n) * u) * lineHeatKernel 1 1 u) ((volume : Measure ℝ).prod μ) := fun n ↦ by
    have hmeas : Measurable (Function.uncurry fun (u : ℝ) (om : Ω) ↦
        F om (x - √(α * δ n) * u) * lineHeatKernel 1 1 u) := by
      have hev : Measurable (fun p : ℝ × Ω ↦ F p.2 (x - √(α * δ n) * p.1)) :=
        (continuous_eval (X := ℝ) (Y := ℝ)).measurable.comp
          ((hFm.comp measurable_snd).prodMk
            (measurable_const.sub (measurable_const.mul measurable_fst)))
      exact hev.mul ((measurable_lineHeatKernel 1).comp
        (measurable_const.prodMk measurable_fst))
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [← hasFiniteIntegral_norm_iff,
      hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ norm_nonneg _)]
    have hlint_le : ∫⁻ p : ℝ × Ω,
          ENNReal.ofReal ‖F p.2 (x - √(α * δ n) * p.1) * lineHeatKernel 1 1 p.1‖
          ∂((volume : Measure ℝ).prod μ) ≤
        ENNReal.ofReal (√C * Real.exp ((c / 2) * |x|) *
          ∫ u : ℝ, lineHeatKernel 1 1 u * Real.exp ((c / 2 * √α) * |u|)) := by
      have hmeas' : AEMeasurable (fun p : ℝ × Ω ↦
          ENNReal.ofReal ‖F p.2 (x - √(α * δ n) * p.1) * lineHeatKernel 1 1 p.1‖)
          ((volume : Measure ℝ).prod μ) := hmeas.norm.ennreal_ofReal.aemeasurable
      rw [lintegral_prod _ hmeas']
      have hinner : ∀ u : ℝ, ∫⁻ om,
          ENNReal.ofReal ‖F om (x - √(α * δ n) * u) * lineHeatKernel 1 1 u‖ ∂μ ≤
          ENNReal.ofReal (√C * Real.exp ((c / 2) * |x|) *
            (lineHeatKernel 1 1 u * Real.exp ((c / 2 * √α) * |u|))) := fun u ↦ by
        have hint_om : Integrable (fun om ↦
            |F om (x - √(α * δ n) * u)| * lineHeatKernel 1 1 u) μ :=
          ((hbd _).1.integrable one_le_two).abs.mul_const _
        have hcongr : (fun om ↦
            ENNReal.ofReal ‖F om (x - √(α * δ n) * u) * lineHeatKernel 1 1 u‖) =
            fun om ↦ ENNReal.ofReal (|F om (x - √(α * δ n) * u)| * lineHeatKernel 1 1 u) := by
          ext om; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
        rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_om
          (.of_forall fun _ ↦ mul_nonneg (abs_nonneg _) (lineHeatKernel_nonneg _ _ _)),
          integral_mul_const]
        refine ENNReal.ofReal_le_ofReal ?_
        have hexp_le : Real.exp ((c / 2) * |x - √(α * δ n) * u|) ≤
            Real.exp ((c / 2) * |x|) * Real.exp ((c / 2 * √α) * |u|) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have := mul_le_mul_of_nonneg_left (habs_shift n u) (by positivity : 0 ≤ c / 2)
          linarith
        calc (∫ om, |F om (x - √(α * δ n) * u)| ∂μ) * lineHeatKernel 1 1 u
            ≤ (√C * Real.exp ((c / 2) * |x - √(α * δ n) * u|)) * lineHeatKernel 1 1 u :=
              mul_le_mul_of_nonneg_right (hcs _) (lineHeatKernel_nonneg _ _ _)
          _ ≤ (√C * (Real.exp ((c / 2) * |x|) * Real.exp ((c / 2 * √α) * |u|))) *
                lineHeatKernel 1 1 u :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg _))
                (lineHeatKernel_nonneg _ _ _)
          _ = √C * Real.exp ((c / 2) * |x|) *
                (lineHeatKernel 1 1 u * Real.exp ((c / 2 * √α) * |u|)) := by ring
      calc ∫⁻ u : ℝ, ∫⁻ om,
              ENNReal.ofReal ‖F om (x - √(α * δ n) * u) * lineHeatKernel 1 1 u‖ ∂μ
          ≤ ∫⁻ u : ℝ, ENNReal.ofReal (√C * Real.exp ((c / 2) * |x|) *
              (lineHeatKernel 1 1 u * Real.exp ((c / 2 * √α) * |u|))) := lintegral_mono hinner
        _ = ENNReal.ofReal (√C * Real.exp ((c / 2) * |x|) *
              ∫ u : ℝ, lineHeatKernel 1 1 u * Real.exp ((c / 2 * √α) * |u|)) := by
            rw [← integral_const_mul, ← ofReal_integral_eq_lintegral_ofReal
              (hexp_u_int.const_mul _) (.of_forall fun u ↦ mul_nonneg (by positivity)
                (mul_nonneg (lineHeatKernel_nonneg _ _ _) (Real.exp_pos _).le))]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  have hh0_int : Integrable (Function.uncurry fun (u : ℝ) (om : Ω) ↦
      F om x * lineHeatKernel 1 1 u) ((volume : Measure ℝ).prod μ) := by
    have h := (integrable_lineHeatKernel one_pos one_pos).mul_prod
      ((hbd x).1.integrable one_le_two)
    refine h.congr (.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry]; ring
  have hD_int : ∀ n, Integrable (Function.uncurry fun (u : ℝ) (om : Ω) ↦
      (F om (x - √(α * δ n) * u) - F om x) * lineHeatKernel 1 1 u)
      ((volume : Measure ℝ).prod μ) := fun n ↦ by
    refine ((hg_int n).sub hh0_int).congr (.of_forall fun p ↦ ?_)
    change F p.2 (x - √(α * δ n) * p.1) * lineHeatKernel 1 1 p.1 -
      F p.2 x * lineHeatKernel 1 1 p.1 =
      (F p.2 (x - √(α * δ n) * p.1) - F p.2 x) * lineHeatKernel 1 1 p.1; ring
  -- Rewrite mollification error via standard-Gaussian change of variables
  have hstd_eq : ∀ n, ∀ᵐ om ∂μ,
      (∫ y, F om y * lineHeatKernel α (δ n) (x - y)) - F om x =
        ∫ u : ℝ, (F om (x - √(α * δ n) * u) - F om x) * lineHeatKernel 1 1 u := fun n ↦ by
    filter_upwards [(hg_int n).prod_left_ae] with om hom
    have hmul_comm : ∫ y, F om y * lineHeatKernel α (δ n) (x - y) =
        lineHeatPropagator α (δ n) (F om) x := by
      rw [lineHeatPropagator_def]; congr 1 with y; ring
    rw [hmul_comm, lineHeatPropagator_eq_integral_std hα (hδ_pos n) (F om) x]
    have h1 : ∫ u : ℝ, lineHeatKernel 1 1 u * F om (x - √(α * δ n) * u) =
        ∫ u : ℝ, F om (x - √(α * δ n) * u) * lineHeatKernel 1 1 u := by
      congr 1 with u; ring
    have h2 : F om x = ∫ u : ℝ, F om x * lineHeatKernel 1 1 u := by
      rw [integral_const_mul, integral_lineHeatKernel one_pos one_pos, mul_one]
    rw [h1]
    conv_lhs => rhs; rw [h2]
    have hom' : Integrable (fun u : ℝ ↦ F om (x - √(α * δ n) * u) * lineHeatKernel 1 1 u) := hom
    rw [← integral_sub hom' ((integrable_lineHeatKernel one_pos one_pos).const_mul (F om x))]
    congr 1 with u; ring
  -- Upper bound by Fubini + DCT in u
  have hub : ∀ n, ∫ om, |(∫ y, F om y * lineHeatKernel α (δ n) (x - y)) - F om x| ∂μ ≤
      ∫ u : ℝ, lineHeatKernel 1 1 u * ∫ om, |F om (x - √(α * δ n) * u) - F om x| ∂μ := fun n ↦ by
    have hcongr : ∫ om, |(∫ y, F om y * lineHeatKernel α (δ n) (x - y)) - F om x| ∂μ =
        ∫ om, |∫ u : ℝ, (F om (x - √(α * δ n) * u) - F om x) * lineHeatKernel 1 1 u| ∂μ :=
      integral_congr_ae ((hstd_eq n).mono fun om h ↦ by dsimp only; rw [h])
    rw [hcongr]
    have habs_int := (hD_int n).abs
    calc ∫ om, |∫ u : ℝ, (F om (x - √(α * δ n) * u) - F om x) * lineHeatKernel 1 1 u| ∂μ
        ≤ ∫ om, (∫ u : ℝ,
            |(F om (x - √(α * δ n) * u) - F om x) * lineHeatKernel 1 1 u|) ∂μ :=
          integral_mono (((hD_int n).integral_prod_right).abs) (habs_int.integral_prod_right)
            fun om ↦ abs_integral_le_integral_abs
      _ = ∫ u : ℝ, ∫ om,
            |(F om (x - √(α * δ n) * u) - F om x) * lineHeatKernel 1 1 u| ∂μ :=
          (integral_integral_swap habs_int).symm
      _ = ∫ u : ℝ, lineHeatKernel 1 1 u * ∫ om, |F om (x - √(α * δ n) * u) - F om x| ∂μ := by
          congr 1 with u
          have heq : (fun om ↦ |(F om (x - √(α * δ n) * u) - F om x) * lineHeatKernel 1 1 u|) =
              fun om ↦ lineHeatKernel 1 1 u * |F om (x - √(α * δ n) * u) - F om x| := by
            ext om; rw [abs_mul, abs_of_nonneg (lineHeatKernel_nonneg _ _ _), mul_comm]
          rw [heq, integral_const_mul]
  have htend_ub : Tendsto (fun n ↦ ∫ u : ℝ,
      lineHeatKernel 1 1 u * ∫ om, |F om (x - √(α * δ n) * u) - F om x| ∂μ) atTop (𝓝 0) := by
    have h0 : (∫ _ : ℝ, (0 : ℝ)) = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence
      (fun u ↦ 2 * √C * Real.exp ((c / 2) * |x|) *
        (lineHeatKernel 1 1 u * Real.exp ((c / 2 * √α) * |u|)))
      (fun n ↦ ?_) (hexp_u_int.const_mul _) (fun n ↦ .of_forall fun u ↦ ?_) (.of_forall fun u ↦ ?_)
    · have h1 := ((hD_int n).abs.integral_prod_left).1
      refine h1.congr (.of_forall fun u ↦ ?_)
      dsimp only [Function.uncurry]
      have heq : (fun om ↦ |(F om (x - √(α * δ n) * u) - F om x) * lineHeatKernel 1 1 u|) =
          fun om ↦ lineHeatKernel 1 1 u * |F om (x - √(α * δ n) * u) - F om x| := by
        ext om; rw [abs_mul, abs_of_nonneg (lineHeatKernel_nonneg _ _ _), mul_comm]
      rw [heq, integral_const_mul]
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (lineHeatKernel_nonneg _ _ _)
        (integral_nonneg fun _ ↦ abs_nonneg _))]
      have htri : ∫ om, |F om (x - √(α * δ n) * u) - F om x| ∂μ ≤
          (∫ om, |F om (x - √(α * δ n) * u)| ∂μ) + ∫ om, |F om x| ∂μ := by
        rw [← integral_add ((hbd _).1.integrable one_le_two).abs
          ((hbd x).1.integrable one_le_two).abs]
        exact integral_mono (((hbd _).1.sub (hbd x).1).integrable one_le_two).abs
          (((hbd _).1.integrable one_le_two).abs.add ((hbd x).1.integrable one_le_two).abs)
          fun om ↦ abs_sub _ _
      have hexp_le : Real.exp ((c / 2) * |x - √(α * δ n) * u|) ≤
          Real.exp ((c / 2) * |x|) * Real.exp ((c / 2 * √α) * |u|) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_left (habs_shift n u) (by positivity : 0 ≤ c / 2)
        linarith
      have hexp_ge1 : (1 : ℝ) ≤ Real.exp ((c / 2 * √α) * |u|) := Real.one_le_exp (by positivity)
      have hsum_le : ∫ om, |F om (x - √(α * δ n) * u) - F om x| ∂μ ≤
          2 * √C * Real.exp ((c / 2) * |x|) * Real.exp ((c / 2 * √α) * |u|) := by
        calc ∫ om, |F om (x - √(α * δ n) * u) - F om x| ∂μ
            ≤ √C * Real.exp ((c / 2) * |x - √(α * δ n) * u|) +
                √C * Real.exp ((c / 2) * |x|) := htri.trans (add_le_add (hcs _) (hcs x))
          _ ≤ √C * (Real.exp ((c / 2) * |x|) * Real.exp ((c / 2 * √α) * |u|)) +
                √C * (Real.exp ((c / 2) * |x|) * Real.exp ((c / 2 * √α) * |u|)) :=
              add_le_add (mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg _))
                (mul_le_mul_of_nonneg_left
                  (le_mul_of_one_le_right (Real.exp_pos _).le hexp_ge1) (Real.sqrt_nonneg _))
          _ = 2 * √C * Real.exp ((c / 2) * |x|) * Real.exp ((c / 2 * √α) * |u|) := by ring
      calc lineHeatKernel 1 1 u * ∫ om, |F om (x - √(α * δ n) * u) - F om x| ∂μ
          ≤ lineHeatKernel 1 1 u *
              (2 * √C * Real.exp ((c / 2) * |x|) * Real.exp ((c / 2 * √α) * |u|)) :=
            mul_le_mul_of_nonneg_left hsum_le (lineHeatKernel_nonneg _ _ _)
        _ = 2 * √C * Real.exp ((c / 2) * |x|) *
              (lineHeatKernel 1 1 u * Real.exp ((c / 2 * √α) * |u|)) := by ring
    · have hinner0 : Tendsto (fun n ↦ ∫ om, |F om (x - √(α * δ n) * u) - F om x| ∂μ)
          atTop (𝓝 0) := by
        let M : ℝ := 2 * C * Real.exp (c * (|x| + √α * |u|)) + 2 * C * Real.exp (c * |x|)
        refine tendsto_integral_abs_of_ae_tendsto_L2_bdd (M := M) (by positivity)
          (fun n ↦ (hbd _).1.sub (hbd x).1) (fun n ↦ ?_) (.of_forall fun om ↦ ?_)
        · have hpt : ∀ om, (F om (x - √(α * δ n) * u) - F om x) ^ 2 ≤
              2 * (F om (x - √(α * δ n) * u)) ^ 2 + 2 * (F om x) ^ 2 := fun om ↦ by
            nlinarith [sq_nonneg (F om (x - √(α * δ n) * u) + F om x)]
          have hi1 := (hbd (x - √(α * δ n) * u)).1.integrable_sq.const_mul 2
          have hi2 := (hbd x).1.integrable_sq.const_mul 2
          calc ∫ om, (F om (x - √(α * δ n) * u) - F om x) ^ 2 ∂μ
              ≤ ∫ om, (2 * (F om (x - √(α * δ n) * u)) ^ 2 + 2 * (F om x) ^ 2) ∂μ :=
                integral_mono (((hbd _).1.sub (hbd x).1).integrable_sq) (hi1.add hi2) hpt
            _ = 2 * (∫ om, (F om (x - √(α * δ n) * u)) ^ 2 ∂μ) +
                  2 * (∫ om, (F om x) ^ 2 ∂μ) := by
                rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
            _ ≤ 2 * (C * Real.exp (c * |x - √(α * δ n) * u|)) +
                  2 * (C * Real.exp (c * |x|)) :=
                add_le_add (mul_le_mul_of_nonneg_left (hbd _).2 zero_le_two)
                  (mul_le_mul_of_nonneg_left (hbd x).2 zero_le_two)
            _ ≤ M := by
                dsimp only [M]
                have hex : Real.exp (c * |x - √(α * δ n) * u|) ≤
                    Real.exp (c * (|x| + √α * |u|)) :=
                  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (habs_shift n u) hc)
                nlinarith
        · have harg : Tendsto (fun n ↦ x - √(α * δ n) * u) atTop (𝓝 x) := by
            have h1 : Tendsto (fun n ↦ α * δ n) atTop (𝓝 0) := by
              simpa using hδ_tend.const_mul α
            have h2 : Tendsto (fun n ↦ √(α * δ n)) atTop (𝓝 0) := by
              simpa [Real.sqrt_zero] using h1.sqrt
            simpa using tendsto_const_nhds.sub (h2.mul_const u)
          simpa using (((F om).continuous.tendsto x).comp harg).sub
            (tendsto_const_nhds (x := F om x))
      simpa using hinner0.const_mul (lineHeatKernel 1 1 u)
  exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hub htend_ub

/-- A real-valued strongly measurable function with finite squared `lintegral` lies in $L^2$. -/
public lemma memLp_two_of_lintegral_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hlint : ∫⁻ a, ENNReal.ofReal ((f a) ^ 2) ∂μ < ⊤) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq hf).mpr
    ⟨(hf.aemeasurable.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr hlint⟩

end L1AndCutoffHelpers

end ProbabilityTheory
