/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.InformationTheory.KullbackLeibler.Talagrand
public import PaperLib.MeasureTheory.Integral.StrongLogConcave.Basic
public import PaperLib.MeasureTheory.OptimalTransport.PowerHopfLax
public import PaperLib.Probability.LogSobolev.BakryEmery
public import PaperLib.Probability.LogSobolev.Herbst

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.OptimalTransport.Duality.LowerSemicontinuous

/-!
# The Otto–Villani Theorem (`LSI ⟹ T₂`) via Bobkov–Gentil–Ledoux Hopf–Lax Semigroup

This module formalizes the Otto–Villani theorem in Lean under standard Lean axioms on any
finite-dimensional real inner product space `E`: any probability measure `μ ≪ volume` satisfying a
logarithmic Sobolev inequality `μ.LogSobolevInequality C` (`C : ℝ≥0`) satisfies Talagrand's
quadratic transportation–entropy inequality `InformationTheory.HasQuadraticTransportEntropy μ C`:
`W₂(ν, μ) ^ 2 ≤ 2 * C * klDiv ν μ`.

The proof follows Bobkov–Gentil–Ledoux via the quadratic metric Hopf–Lax semigroup
`TauCeti.metricHopfLaxReal 2 t`:
1. **Lipschitz exponential LSI**: mollifying bounded `K`-Lipschitz potentials `w` with shrinking
   `ContDiffBump` kernels, using Rademacher's theorem and `stdOrthonormalBasis ℝ E` Parseval
   convergence of Fréchet derivative norms, extends `μ.LogSobolevInequality C` to
   `μ.entropy (exp ∘ w) ≤ (C / 2) * ∫ exp(w x) * ‖fderiv ℝ w x‖ ^ 2 ∂μ`.
2. **Bobkov–Gentil–Ledoux monotonicity**: for bounded measurable `g`,
   `Φ(t) = (C / t) * log ∫ exp((t / C) * Q_t g) dμ` has nonpositive sequential right upper slope
   along `h_n = 1 / (n + 1)` via the Hamilton–Jacobi bound
   `Q_{t+h} g(x) ≤ Q_t g(x - h v) + (h / 2) ‖v‖^2` and Fatou's lemma, yielding
   `C * log ∫ exp(Q_1 f / C) dμ ≤ ∫ f dμ` for all bounded measurable `f`.
3. **Kantorovich + Donsker–Varadhan duality**: pairing
   `TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv` with
   `TauCeti.isLUB_ofReal_kantorovichDualValue_boundedContinuous_of_lowerSemicontinuous` for
   `edist ^ 2` concludes `HasQuadraticTransportEntropy μ C`.

## Main declarations

* `MeasureTheory.Measure.LogSobolevInequality.entropy_exp_le_of_lipschitzWith`
* `MeasureTheory.Measure.LogSobolevInequality.log_integral_exp_metricHopfLaxReal_le`
* `MeasureTheory.Measure.LogSobolevInequality.hasQuadraticTransportEntropy`
* `StrongConvexOn.hasQuadraticTransportEntropy_tilted_neg`
* `StrongConvexOn.hasQuadraticTransportEntropy_logConcaveMeasure`
* `MeasureTheory.Measure.hasQuadraticTransportEntropy_tilted_norm_sq`
* `MeasureTheory.Measure.not_hasQuadraticTransportEntropy_tilted_sqrt_one_add_sq`
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BoundedContinuousFunction ContDiff Convolution ENNReal InnerProductSpace NNReal
  Topology

namespace MeasureTheory.Measure

section LipschitzExpLSI

private lemma norm_sq_clm_eq_sum_orthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (L : E →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = ∑ i : ι, (L (b i)) ^ 2 := by
  let y : E := (InnerProductSpace.toDual ℝ E).symm L
  have hy_norm : ‖y‖ = ‖L‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map L
  have hy_apply (v : E) : ⟪y, v⟫_ℝ = L v := by
    change (InnerProductSpace.toDual ℝ E y) v = L v
    simp [y]
  rw [← hy_norm, b.sum_sq_norm_inner_right y |>.symm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, real_inner_comm, hy_apply (b i)]

private lemma integrable_exp_mul_log_exp {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasure μ] {g : E → ℝ} {M : ℝ} (hg : Measurable g) (hM : ∀ x, |g x| ≤ M) :
    Integrable (fun x ↦ Real.exp (g x)) μ ∧
      Integrable (fun x ↦ Real.exp (g x) * Real.log (Real.exp (g x))) μ := by
  have h1 : Integrable (fun x ↦ Real.exp (g x)) μ :=
    .of_bound hg.exp.aestronglyMeasurable (Real.exp M) (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (abs_le.mp (hM x)).2)
  have h2 : Integrable (fun x ↦ Real.exp (g x) * Real.log (Real.exp (g x))) μ := by
    simp_rw [Real.log_exp]
    refine .of_bound (hg.exp.mul hg).aestronglyMeasurable (Real.exp M * M) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp (hM x)).2) (hM x) (abs_nonneg _)
      (Real.exp_pos _).le
  exact ⟨h1, h2⟩

private lemma entropy_tendsto_of_bounded_tendsto {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {gseq : ℕ → E → ℝ} {g : E → ℝ} {M : ℝ}
    (hgseq : ∀ n, Measurable (gseq n)) (hg : Measurable g)
    (hM_seq : ∀ n x, |gseq n x| ≤ M) (hM : ∀ x, |g x| ≤ M)
    (htend : ∀ x, Tendsto (fun n ↦ gseq n x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ μ.entropy (fun x ↦ Real.exp (gseq n x))) atTop
      (𝓝 (μ.entropy (fun x ↦ Real.exp (g x)))) := by
  have ht1 : Tendsto (fun n ↦ ∫ x, Real.exp (gseq n x) * gseq n x ∂μ) atTop
      (𝓝 (∫ x, Real.exp (g x) * g x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp M * M)
      (fun n ↦ ((hgseq n).exp.mul (hgseq n)).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ .of_forall fun x ↦ ?_)
      (.of_forall fun x ↦ (continuous_exp.tendsto _ |>.comp (htend x)).mul (htend x))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp (hM_seq n x)).2) (hM_seq n x) (abs_nonneg _)
      (Real.exp_pos _).le
  have ht2 : Tendsto (fun n ↦ ∫ x, Real.exp (gseq n x) ∂μ) atTop
      (𝓝 (∫ x, Real.exp (g x) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp M)
      (fun n ↦ (hgseq n).exp.aestronglyMeasurable) (integrable_const _)
      (fun n ↦ .of_forall fun x ↦ ?_)
      (.of_forall fun x ↦ continuous_exp.tendsto _ |>.comp (htend x))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (abs_le.mp (hM_seq n x)).2
  have hZ_pos : 0 < ∫ x, Real.exp (g x) ∂μ :=
    integral_exp_pos (integrable_exp_mul_log_exp hg hM).1
  have hlim := ht1.sub (ht2.mul ((continuousAt_log hZ_pos.ne').tendsto.comp ht2))
  rw [Measure.entropy_def]
  simp_rw [Real.log_exp]
  refine hlim.congr' (.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Measure.entropy_def]
  simp_rw [Real.log_exp]

private lemma entropy_exp_conv_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ] {C : ℝ}
    (hLSI : μ.LogSobolevInequality C) {K : ℝ≥0} {M : ℝ} {w : E → ℝ}
    (hw_smooth : ContDiff ℝ ∞ w) (hw_lip : LipschitzWith K w) (hw_bdd : ∀ x, |w x| ≤ M) :
    μ.entropy (fun x ↦ Real.exp (w x)) ≤
      (C / 2) * ∫ x, Real.exp (w x) * ‖fderiv ℝ w x‖ ^ 2 ∂μ := by
  let fn : E → ℝ := fun x ↦ Real.exp (w x / 2)
  have hfn_smooth : ContDiff ℝ ∞ fn := (hw_smooth.div_const 2).exp
  have hfn_sq (x : E) : fn x ^ 2 = Real.exp (w x) := by
    dsimp [fn]; rw [pow_two, ← Real.exp_add]; congr 1; ring
  have hfn_fderiv (x : E) :
      ‖fderiv ℝ fn x‖ ^ 2 = (1 / 4 : ℝ) * Real.exp (w x) * ‖fderiv ℝ w x‖ ^ 2 := by
    have hwd : DifferentiableAt ℝ w x := (hw_smooth.differentiable (by simp)).differentiableAt
    have hd : DifferentiableAt ℝ (fun y ↦ w y / 2) x :=
      ((hw_smooth.div_const 2).differentiable (by simp)).differentiableAt
    have hfd : fderiv ℝ fn x = Real.exp (w x / 2) • ((1 / 2 : ℝ) • fderiv ℝ w x) := by
      have h1 := fderiv_exp hd
      have h2 : fderiv ℝ (fun y ↦ w y / 2) x = (1 / 2 : ℝ) • fderiv ℝ w x := by
        simpa [div_eq_inv_mul] using fderiv_const_mul hwd (1 / 2 : ℝ)
      exact h1.trans (congrArg (Real.exp (w x / 2) • ·) h2)
    rw [hfd, norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow, mul_pow, ← Real.exp_nat_mul]
    have he : ((2 : ℕ) : ℝ) * (w x / 2) = w x := by ring
    rw [he]; ring
  have hfn_df_mem : MemLp (fun x ↦ ‖fderiv ℝ fn x‖) 2 μ := by
    refine MemLp.of_bound ((hfn_smooth.continuous_fderiv (by simp)).norm.aestronglyMeasurable)
      (Real.exp (M / 2) * (1 / 2) * (K : ℝ)) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hsq : ‖fderiv ℝ fn x‖ ^ 2 ≤ (Real.exp (M / 2) * (1 / 2) * (K : ℝ)) ^ 2 := by
      rw [hfn_fderiv]
      have hexp : Real.exp (w x) ≤ Real.exp M := Real.exp_le_exp.mpr (abs_le.mp (hw_bdd x)).2
      have hK2 : ‖fderiv ℝ w x‖ ^ 2 ≤ (K : ℝ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hw_lip) 2
      calc (1 / 4 : ℝ) * Real.exp (w x) * ‖fderiv ℝ w x‖ ^ 2
          ≤ (1 / 4 : ℝ) * Real.exp M * (K : ℝ) ^ 2 := by gcongr
        _ = (Real.exp (M / 2) * (1 / 2) * (K : ℝ)) ^ 2 := by
            rw [mul_pow, mul_pow, ← Real.exp_nat_mul,
              show ((2 : ℕ) : ℝ) * (M / 2) = M by ring]
            ring
    exact le_of_sq_le_sq hsq (by positivity)
  obtain ⟨hfn2, hfn2log⟩ :=
    integrable_exp_mul_log_exp (μ := μ) hw_smooth.continuous.measurable hw_bdd
  have hlsi := hLSI.apply fn hfn_smooth hfn_df_mem
    (by simpa only [hfn_sq] using hfn2) (by simpa only [hfn_sq] using hfn2log)
  simp_rw [hfn_sq, hfn_fderiv] at hlsi
  calc μ.entropy (fun x ↦ Real.exp (w x))
      ≤ 2 * C * ∫ x, (1 / 4 : ℝ) * Real.exp (w x) * ‖fderiv ℝ w x‖ ^ 2 ∂μ := hlsi
    _ = 2 * C * ((1 / 4 : ℝ) * ∫ x, Real.exp (w x) * ‖fderiv ℝ w x‖ ^ 2 ∂μ) := by
        congr 1; simp_rw [mul_assoc]; exact integral_const_mul _ _
    _ = (C / 2) * ∫ x, Real.exp (w x) * ‖fderiv ℝ w x‖ ^ 2 ∂μ := by ring

/-- **Lipschitz exponential logarithmic Sobolev inequality**: if `μ ≪ volume` is a probability
measure on a finite-dimensional real inner product space `E` satisfying `μ.LogSobolevInequality C`,
and `w : E → ℝ` is bounded and `K`-Lipschitz, then
`μ.entropy (exp ∘ w) ≤ (C / 2) * ∫ x, exp (w x) * ‖fderiv ℝ w x‖ ^ 2 ∂μ`. -/
theorem LogSobolevInequality.entropy_exp_le_of_lipschitzWith {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : μ ≪ volume) {C : ℝ}
    (hLSI : μ.LogSobolevInequality C) {K : ℝ≥0} {M : ℝ} {w : E → ℝ}
    (hLip : LipschitzWith K w) (hM : ∀ x, |w x| ≤ M) :
    μ.entropy (fun x ↦ Real.exp (w x)) ≤
      (C / 2) * ∫ x, Real.exp (w x) * ‖fderiv ℝ w x‖ ^ 2 ∂μ := by
  let ρ : ℕ → ContDiffBump (0 : E) := fun n ↦
    { rIn := 1 / (2 * ((n : ℝ) + 1))
      rOut := 1 / ((n : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := one_div_lt_one_div_of_lt (by positivity) (by linarith) }
  have hρ_out : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) := by
    simpa [ρ, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hρ_ratio : ∀ᶠ n in atTop, (ρ n).rOut ≤ 2 * (ρ n).rIn := .of_forall fun n ↦ by
    dsimp [ρ]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact le_of_eq (by field_simp [hn.ne'])
  let wseq : ℕ → E → ℝ := fun n ↦
    (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w
  have hwseq_smooth (n : ℕ) : ContDiff ℝ ∞ (wseq n) :=
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ n).contDiff_normed hLip.continuous.locallyIntegrable
  have hwseq_lip (n : ℕ) : LipschitzWith K (wseq n) := hLip.normed_convolution (ρ n)
  have hwseq_bdd (n : ℕ) (x : E) : |wseq n x| ≤ M := by
    simpa only [Real.norm_eq_abs] using
      (ρ n).norm_normed_convolution_le (g := w)
        (fun y ↦ by simpa only [Real.norm_eq_abs] using hM y) x
  have hwseq_pt (x : E) : Tendsto (fun n ↦ wseq n x) atTop (𝓝 (w x)) :=
    (ContDiffBump.tendstoUniformly_normed_convolution hρ_out hLip.uniformContinuous).tendsto_at x
  let b := stdOrthonormalBasis ℝ E
  have hae_all : ∀ᵐ x ∂μ, DifferentiableAt ℝ w x ∧ ∀ i : Fin (Module.finrank ℝ E),
      Tendsto (fun n ↦ fderiv ℝ (wseq n) x (b i)) atTop (𝓝 (lineDeriv ℝ w x (b i))) :=
    hμ.ae_le (hLip.ae_differentiableAt.and (ae_all_iff.mpr fun i ↦
      hLip.ae_tendsto_fderiv_normed_convolution_apply hρ_out hρ_ratio (b i)))
  have hae_norm_sq : ∀ᵐ x ∂μ,
      Tendsto (fun n ↦ ‖fderiv ℝ (wseq n) x‖ ^ 2) atTop (𝓝 (‖fderiv ℝ w x‖ ^ 2)) := by
    filter_upwards [hae_all] with x ⟨hxdiff, hxi⟩
    simp_rw [norm_sq_clm_eq_sum_orthonormalBasis b]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    have hlim := (hxi i).pow 2
    rwa [hxdiff.lineDeriv_eq_fderiv] at hlim
  have hlhs := entropy_tendsto_of_bounded_tendsto (μ := μ)
    (fun n ↦ (hwseq_smooth n).continuous.measurable) hLip.continuous.measurable
    hwseq_bdd hM hwseq_pt
  have hrhs_int : Tendsto (fun n ↦ ∫ x, Real.exp (wseq n x) * ‖fderiv ℝ (wseq n) x‖ ^ 2 ∂μ)
      atTop (𝓝 (∫ x, Real.exp (w x) * ‖fderiv ℝ w x‖ ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp M * (K : ℝ) ^ 2)
      (fun n ↦ ((Real.continuous_exp.comp (hwseq_smooth n).continuous).mul
        (((hwseq_smooth n).continuous_fderiv (by simp)).norm.pow 2)).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ .of_forall fun x ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
      have hexp : Real.exp (wseq n x) ≤ Real.exp M :=
        Real.exp_le_exp.mpr (abs_le.mp (hwseq_bdd n x)).2
      have hK2 : ‖fderiv ℝ (wseq n) x‖ ^ 2 ≤ (K : ℝ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ (hwseq_lip n)) 2
      gcongr
    · filter_upwards [hae_norm_sq] with x hx
      exact (continuous_exp.tendsto _ |>.comp (hwseq_pt x)).mul hx
  exact le_of_tendsto_of_tendsto hlhs (hrhs_int.const_mul (C / 2))
    (.of_forall fun n ↦ entropy_exp_conv_step hLSI (hwseq_smooth n) (hwseq_lip n) (hwseq_bdd n))

end LipschitzExpLSI

section HopfLaxProperties

private lemma metricHopfLaxReal_two_eq {E : Type*} [PseudoMetricSpace E] {t : ℝ} (ht : 0 < t)
    (g : E → ℝ) (x : E) :
    TauCeti.metricHopfLaxReal 2 t g x = ⨅ y : E, g y + dist x y ^ 2 / (2 * t) := by
  rw [TauCeti.metricHopfLaxReal_of_pos ht]
  refine iInf_congr fun y ↦ ?_
  have h1 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [Real.rpow_two, h1, Real.rpow_one]

private lemma metricHopfLaxReal_two_bddBelow {E : Type*} [PseudoMetricSpace E] {t : ℝ} (ht : 0 < t)
    {g : E → ℝ} {M : ℝ} (hM : ∀ x, |g x| ≤ M) (x : E) :
    BddBelow (range fun y : E ↦ g y + dist x y ^ 2 / (2 * t)) :=
  ⟨-M, forall_mem_range.2 fun y ↦ by
    linarith [(abs_le.mp (hM y)).1, show 0 ≤ dist x y ^ 2 / (2 * t) by positivity]⟩

private lemma metricHopfLaxReal_two_le {E : Type*} [PseudoMetricSpace E] {t : ℝ} (ht : 0 < t)
    {g : E → ℝ} {M : ℝ} (hM : ∀ x, |g x| ≤ M) (x y : E) :
    TauCeti.metricHopfLaxReal 2 t g x ≤ g y + dist x y ^ 2 / (2 * t) := by
  rw [metricHopfLaxReal_two_eq ht]
  exact ciInf_le (metricHopfLaxReal_two_bddBelow ht hM x) y

private lemma metricHopfLaxReal_two_le_add_norm_sq_div {E : Type*} [NormedAddCommGroup E]
    {t h : ℝ} (ht : 0 < t) (hh : 0 < h) {g : E → ℝ} {M : ℝ} (hM : ∀ z, |g z| ≤ M) (x y : E) :
    TauCeti.metricHopfLaxReal 2 (t + h) g x ≤
      TauCeti.metricHopfLaxReal 2 t g y + ‖x - y‖ ^ 2 / (2 * h) := by
  rw [metricHopfLaxReal_two_eq (add_pos ht hh), metricHopfLaxReal_two_eq ht]
  refine le_ciInf_add fun z ↦ ?_
  have htri : dist x z ≤ dist y z + ‖x - y‖ := by
    rw [← dist_eq_norm x y]
    exact (dist_triangle x y z).trans_eq (add_comm _ _)
  have hpow : dist x z ^ 2 ≤ (dist y z + ‖x - y‖) ^ 2 := pow_le_pow_left₀ dist_nonneg htri 2
  have hscale := TauCeti.add_rpow_div_le_of_pos (p := 2) one_lt_two ht hh
    (dist_nonneg (x := y) (y := z)) (norm_nonneg (x - y))
  simp only [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at hscale
  have h2 : dist x z ^ 2 / (2 * (t + h)) ≤ dist y z ^ 2 / (2 * t) + ‖x - y‖ ^ 2 / (2 * h) :=
    calc dist x z ^ 2 / (2 * (t + h))
        ≤ (dist y z + ‖x - y‖) ^ 2 / (t + h) / 2 := by
          rw [div_div, mul_comm (t + h) 2]
          exact div_le_div_of_nonneg_right hpow (by positivity)
      _ ≤ (dist y z ^ 2 / t + ‖x - y‖ ^ 2 / h) / 2 :=
          div_le_div_of_nonneg_right hscale zero_le_two
      _ = dist y z ^ 2 / (2 * t) + ‖x - y‖ ^ 2 / (2 * h) := by ring
  have hci : ⨅ z', g z' + dist x z' ^ 2 / (2 * (t + h)) ≤ g z + dist x z ^ 2 / (2 * (t + h)) :=
    ciInf_le (metricHopfLaxReal_two_bddBelow (add_pos ht hh) hM x) z
  linarith

private lemma metricHopfLaxReal_two_antitone_time {E : Type*} [PseudoMetricSpace E] {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht : t₁ ≤ t₂) {g : E → ℝ} {M : ℝ} (hM : ∀ z, |g z| ≤ M) (x : E) :
    TauCeti.metricHopfLaxReal 2 t₂ g x ≤ TauCeti.metricHopfLaxReal 2 t₁ g x := by
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ ht
  have : Nonempty E := ⟨x⟩
  rw [metricHopfLaxReal_two_eq ht₁, metricHopfLaxReal_two_eq ht₂]
  refine le_ciInf fun y ↦ ?_
  have hle : g y + dist x y ^ 2 / (2 * t₂) ≤ g y + dist x y ^ 2 / (2 * t₁) := by gcongr
  exact (ciInf_le (metricHopfLaxReal_two_bddBelow ht₂ hM x) y).trans hle

private lemma metricHopfLaxReal_two_abs_le {E : Type*} [PseudoMetricSpace E] {t : ℝ} (ht : 0 < t)
    {g : E → ℝ} {M : ℝ} (hM : ∀ x, |g x| ≤ M) (x : E) :
    |TauCeti.metricHopfLaxReal 2 t g x| ≤ M := by
  have : Nonempty E := ⟨x⟩
  have hup : TauCeti.metricHopfLaxReal 2 t g x ≤ M := by
    have h1 := metricHopfLaxReal_two_le ht hM x x
    simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      add_zero] at h1
    exact h1.trans (abs_le.mp (hM x)).2
  have hlo : -M ≤ TauCeti.metricHopfLaxReal 2 t g x := by
    rw [metricHopfLaxReal_two_eq ht]
    refine le_ciInf fun y ↦ ?_
    have h1 : -M ≤ g y := (abs_le.mp (hM y)).1
    have h2 : 0 ≤ dist x y ^ 2 / (2 * t) := by positivity
    linarith
  exact abs_le.mpr ⟨hlo, hup⟩

private lemma metricHopfLaxReal_two_le_self {E : Type*} [PseudoMetricSpace E] {t : ℝ} (ht : 0 < t)
    {g : E → ℝ} {M : ℝ} (hM : ∀ x, |g x| ≤ M) (x : E) :
    TauCeti.metricHopfLaxReal 2 t g x ≤ g x := by
  simpa using metricHopfLaxReal_two_le ht hM x x

private lemma metricHopfLaxReal_two_lipschitzWith {E : Type*} [PseudoMetricSpace E] {t : ℝ}
    (ht : 0 < t) {g : E → ℝ} {M : ℝ} (hM : ∀ x, |g x| ≤ M) :
    ∃ K : ℝ≥0, LipschitzWith K (TauCeti.metricHopfLaxReal 2 t g) := by
  by_cases hE : IsEmpty E
  · exact ⟨0, LipschitzWith.of_dist_le_mul fun x _ ↦ hE.elim x⟩
  have : Nonempty E := not_isEmpty_iff.mp hE
  obtain ⟨x₀⟩ := ‹Nonempty E›
  have hM0 : 0 ≤ M := (abs_nonneg (g x₀)).trans (hM x₀)
  let R : ℝ := Real.sqrt (2 * t * (2 * M + 1))
  let L : ℝ := max (2 * M) ((2 * R + 1) / (2 * t))
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hL : 0 ≤ L := le_max_of_le_left (by positivity)
  refine ⟨Real.toNNReal L, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
  rw [Real.coe_toNNReal L hL]
  have hone (u v : E) :
      TauCeti.metricHopfLaxReal 2 t g u - TauCeti.metricHopfLaxReal 2 t g v ≤ L * dist u v := by
    by_cases huv : 1 ≤ dist u v
    · have hdiff : TauCeti.metricHopfLaxReal 2 t g u - TauCeti.metricHopfLaxReal 2 t g v ≤ 2 * M :=
        by
        linarith [(abs_le.mp (metricHopfLaxReal_two_abs_le ht hM u)).2,
          (abs_le.mp (metricHopfLaxReal_two_abs_le ht hM v)).1]
      exact hdiff.trans ((le_max_left _ _).trans (le_mul_of_one_le_right hL huv))
    · push Not at huv
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      let ε : ℝ := min δ (1 / 2)
      have hε : 0 < ε := lt_min hδ (by norm_num)
      have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
      have hlt : ⨅ y : E, g y + dist v y ^ 2 / (2 * t) <
          TauCeti.metricHopfLaxReal 2 t g v + ε := by
        rw [← metricHopfLaxReal_two_eq ht]; linarith
      obtain ⟨y, hy⟩ := exists_lt_of_ciInf_lt hlt
      have hv_ub : TauCeti.metricHopfLaxReal 2 t g v ≤ M :=
        (abs_le.mp (metricHopfLaxReal_two_abs_le ht hM v)).2
      have hgy_lb : -M ≤ g y := (abs_le.mp (hM y)).1
      have hdist_sq : dist v y ^ 2 ≤ R ^ 2 := by
        have hdiv : dist v y ^ 2 / (2 * t) ≤ 2 * M + 1 := by linarith
        have hmul : dist v y ^ 2 ≤ 2 * t * (2 * M + 1) := (div_le_iff₀' (by positivity)).mp hdiv
        exact hmul.trans (Real.sq_sqrt (by positivity)).ge
      have hvy_le : dist v y ≤ R := by
        nlinarith [sq_nonneg (dist v y - R), dist_nonneg (x := v) (y := y)]
      have huy_le : dist u y ≤ dist v y + dist u v :=
        (dist_triangle u v y).trans_eq (add_comm _ _)
      have hsum_le : dist u y + dist v y ≤ 2 * R + 1 := by linarith
      have hdiff_le : dist u y - dist v y ≤ dist u v := by linarith
      have hsq_diff : dist u y ^ 2 - dist v y ^ 2 ≤ (2 * R + 1) * dist u v := by
        calc dist u y ^ 2 - dist v y ^ 2
            = (dist u y - dist v y) * (dist u y + dist v y) := by ring
          _ ≤ dist u v * (dist u y + dist v y) :=
              mul_le_mul_of_nonneg_right hdiff_le (add_nonneg dist_nonneg dist_nonneg)
          _ ≤ dist u v * (2 * R + 1) := mul_le_mul_of_nonneg_left hsum_le dist_nonneg
          _ = (2 * R + 1) * dist u v := by ring
      have hu_le := metricHopfLaxReal_two_le ht hM u y
      have hdiv_diff : (dist u y ^ 2 - dist v y ^ 2) / (2 * t) ≤ L * dist u v := by
        calc (dist u y ^ 2 - dist v y ^ 2) / (2 * t)
            ≤ ((2 * R + 1) * dist u v) / (2 * t) :=
              div_le_div_of_nonneg_right hsq_diff (by positivity)
          _ = ((2 * R + 1) / (2 * t)) * dist u v := by ring
          _ ≤ L * dist u v := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
      have hεδ : ε ≤ δ := min_le_left _ _
      have heq_sub : g y + dist u y ^ 2 / (2 * t) =
          (g y + dist v y ^ 2 / (2 * t)) + (dist u y ^ 2 - dist v y ^ 2) / (2 * t) := by ring
      linarith
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨hone x₁ x₂, by simpa only [dist_comm x₂ x₁] using hone x₂ x₁⟩

private lemma metricHopfLaxReal_two_sub_le_of_le {E : Type*} [PseudoMetricSpace E] {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht : t₁ ≤ t₂) {g : E → ℝ} {M : ℝ} (hM : ∀ z, |g z| ≤ M) (x : E) :
    TauCeti.metricHopfLaxReal 2 t₁ g x - TauCeti.metricHopfLaxReal 2 t₂ g x ≤
      ((2 * M + 1) / t₁) * (t₂ - t₁) := by
  have : Nonempty E := ⟨x⟩
  have hM0 : 0 ≤ M := (abs_nonneg (g x)).trans (hM x)
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ ht
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := min δ (1 / 2)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hlt : ⨅ y : E, g y + dist x y ^ 2 / (2 * t₂) <
      TauCeti.metricHopfLaxReal 2 t₂ g x + ε := by
    rw [← metricHopfLaxReal_two_eq ht₂]; linarith
  obtain ⟨y, hy⟩ := exists_lt_of_ciInf_lt hlt
  have ht2_ub : TauCeti.metricHopfLaxReal 2 t₂ g x ≤ M :=
    (abs_le.mp (metricHopfLaxReal_two_abs_le ht₂ hM x)).2
  have hgy_lb : -M ≤ g y := (abs_le.mp (hM y)).1
  have hdiv : dist x y ^ 2 / (2 * t₂) ≤ 2 * M + 1 := by linarith
  have ht1_le := metricHopfLaxReal_two_le ht₁ hM x y
  have hratio : dist x y ^ 2 / (2 * t₁) - dist x y ^ 2 / (2 * t₂) =
      (dist x y ^ 2 / (2 * t₂)) * ((t₂ - t₁) / t₁) := by
    field_simp [ht₁.ne', ht₂.ne']
  have hbound : (dist x y ^ 2 / (2 * t₂)) * ((t₂ - t₁) / t₁) ≤
      ((2 * M + 1) / t₁) * (t₂ - t₁) := by
    calc (dist x y ^ 2 / (2 * t₂)) * ((t₂ - t₁) / t₁)
        ≤ (2 * M + 1) * ((t₂ - t₁) / t₁) :=
          mul_le_mul_of_nonneg_right hdiv (div_nonneg (sub_nonneg.mpr ht) ht₁.le)
      _ = ((2 * M + 1) / t₁) * (t₂ - t₁) := by ring
  have hεδ : ε ≤ δ := min_le_left _ _
  linarith

end HopfLaxProperties

section OttoVillani

private lemma abs_exp_sub_exp_le_of_le {L a b : ℝ} (ha : a ≤ L) (hb : b ≤ L) :
    |Real.exp a - Real.exp b| ≤ Real.exp L * |a - b| := by
  have hle {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ L) :
      Real.exp y - Real.exp x ≤ Real.exp L * (y - x) := by
    have h1 : x - y + 1 ≤ Real.exp (x - y) := Real.add_one_le_exp (x - y)
    have h2 : 1 - Real.exp (x - y) ≤ y - x := by linarith
    have hmul : Real.exp y * (1 - Real.exp (x - y)) ≤ Real.exp y * (y - x) :=
      mul_le_mul_of_nonneg_left h2 (Real.exp_pos y).le
    have hsub : Real.exp y * (1 - Real.exp (x - y)) = Real.exp y - Real.exp x := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    have hexp : Real.exp y ≤ Real.exp L := Real.exp_le_exp.mpr hy
    exact hsub ▸ hmul.trans (mul_le_mul_of_nonneg_right hexp (sub_nonneg.mpr hxy))
  rcases le_total a b with hab | hab
  · rw [abs_sub_comm (Real.exp a) (Real.exp b),
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)),
      abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hle hab hb
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)),
      abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hle hab ha

private lemma antitoneOn_of_seq_limsup_le_zero {Φ : ℝ → ℝ}
    (hcont : ContinuousOn Φ (Ioi 0))
    (hstep : ∀ t > 0, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      Φ (t + 1 / ((n : ℝ) + 1)) - Φ t ≤ ε * (1 / ((n : ℝ) + 1))) :
    AntitoneOn Φ (Ioi 0) := by
  have hlin : ∀ a ∈ Ioi (0 : ℝ), ∀ b ∈ Ioi (0 : ℝ), a ≤ b → ∀ ε > 0,
      Φ b - Φ a ≤ ε * (b - a) := by
    intro a ha b hb hab ε hε
    let S : Set ℝ := {t ∈ Icc a b | Φ t - Φ a ≤ ε * (t - a)}
    have haS : a ∈ S := ⟨⟨le_rfl, hab⟩, by simp⟩
    have hS_bdd : BddAbove S := ⟨b, fun _ ht ↦ ht.1.2⟩
    have hIcc_cont : ContinuousOn Φ (Icc a b) := hcont.mono fun _ hx ↦ lt_of_lt_of_le ha hx.1
    have hS_closed : IsClosed S := by
      have hg_cont : ContinuousOn (fun t ↦ Φ t - Φ a - ε * (t - a)) (Icc a b) :=
        (hIcc_cont.sub continuousOn_const).sub
          (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
      have heq : S = Icc a b ∩ (fun t ↦ Φ t - Φ a - ε * (t - a)) ⁻¹' Iic 0 := by
        ext t
        simp only [S, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic, sub_nonpos]
      rw [heq]
      exact hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let s := sSup S
    have hsS : s ∈ S := hS_closed.csSup_mem ⟨a, haS⟩ hS_bdd
    by_cases hsb : s = b
    · rw [hsb] at hsS; exact hsS.2
    · exfalso
      have hs_lt : s < b := lt_of_le_of_ne hsS.1.2 hsb
      have hs_pos : 0 < s := lt_of_lt_of_le ha hsS.1.1
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hstep s hs_pos ε hε)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hs_lt)
      let n := max N k
      let hn : ℝ := 1 / ((n : ℝ) + 1)
      have hn_lt : hn < b - s := by
        have hk_le : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by
          exact_mod_cast Nat.succ_le_succ (le_max_right N k)
        exact (one_div_le_one_div_of_le (by positivity) hk_le).trans_lt hk
      have hs_step := hN n (le_max_left N k)
      let t' := s + hn
      have hn_pos : 0 < hn := one_div_pos.mpr (by positivity)
      have ht'_mem : t' ∈ Icc a b :=
        ⟨le_trans hsS.1.1 (le_add_of_nonneg_right hn_pos.le), by dsimp [t']; linarith⟩
      have ht'_ineq : Φ t' - Φ a ≤ ε * (t' - a) := by
        dsimp only [t', hn] at hs_step ⊢
        linarith [hsS.2]
      have ht'_le : t' ≤ s := le_csSup hS_bdd ⟨ht'_mem, ht'_ineq⟩
      dsimp only [t'] at ht'_le
      linarith
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · rfl
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h1 := hlin a ha b hb hab (ε / (b - a)) (div_pos hε (sub_pos.mpr hab_lt))
  rw [div_mul_cancel₀ _ (sub_pos.mpr hab_lt).ne'] at h1
  linarith

private lemma ofReal_le_liminf_of_forall_add {f : ℕ → ℝ} {A : ℝ}
    (_hf : ∀ n, 0 ≤ f n) (hbound : ∀ γ > 0, ∀ᶠ n : ℕ in atTop, A ≤ f n + γ) :
    ENNReal.ofReal A ≤ Filter.liminf (fun n ↦ ENNReal.ofReal (f n)) atTop := by
  by_contra hlt
  push Not at hlt
  have hA_pos : 0 < A := by
    by_contra hA0
    push Not at hA0
    rw [ENNReal.ofReal_of_nonpos hA0] at hlt
    exact not_lt_bot hlt
  let L := Filter.liminf (fun n ↦ ENNReal.ofReal (f n)) atTop
  have hL_lt : L < ENNReal.ofReal A := hlt
  have hL_ne_top : L ≠ ⊤ := hL_lt.ne_top
  have hL_real : L.toReal < A := by
    have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hL_lt
    rwa [ENNReal.toReal_ofReal hA_pos.le] at this
  let m : ℝ := (L.toReal + A) / 2
  have hLm : L.toReal < m := by dsimp [m]; linarith
  have hmA : m < A := by dsimp [m]; linarith
  have hm_pos : 0 < m := by
    have : 0 ≤ L.toReal := ENNReal.toReal_nonneg
    dsimp [m]; linarith
  have hL_lt_m : L < ENNReal.ofReal m := by
    rw [← ENNReal.ofReal_toReal hL_ne_top]
    exact ENNReal.ofReal_lt_ofReal_iff hm_pos |>.mpr hLm
  have hfreq : ∃ᶠ n in atTop, ENNReal.ofReal (f n) < ENNReal.ofReal m := by
    by_contra hev
    rw [Filter.not_frequently] at hev
    have hle : ENNReal.ofReal m ≤ L := Filter.le_liminf_of_le (by isBoundedDefault)
      (hev.mono fun n hn ↦ le_of_not_gt hn)
    exact (lt_of_lt_of_le hL_lt_m hle).false
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hbound (A - m) (sub_pos.mpr hmA))
  obtain ⟨n, hfn_lt, hnN⟩ := (hfreq.and_eventually (eventually_ge_atTop N)).exists
  have hfn_real_lt : f n < m := (ENNReal.ofReal_lt_ofReal_iff hm_pos).mp hfn_lt
  have hfn_ge : m ≤ f n := by linarith [hN n hnN]
  linarith

/-- **Bobkov–Gentil–Ledoux Hopf–Lax semigroup inequality**: if `μ ≪ volume` is a probability
measure on a finite-dimensional real inner product space `E` satisfying `μ.LogSobolevInequality C`
with `0 < C`, then for every bounded measurable `g : E → ℝ`,
`C * Real.log (∫ x, Real.exp (TauCeti.metricHopfLaxReal 2 1 g x / C) ∂μ) ≤ ∫ x, g x ∂μ`. -/
theorem LogSobolevInequality.log_integral_exp_metricHopfLaxReal_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ] (hμ : μ ≪ volume) {C : ℝ}
    (hC : 0 < C) (hLSI : μ.LogSobolevInequality C) {g : E → ℝ} {M : ℝ} (hg : Measurable g)
    (hM : ∀ x, |g x| ≤ M) :
    C * Real.log (∫ x, Real.exp (TauCeti.metricHopfLaxReal 2 1 g x / C) ∂μ) ≤ ∫ x, g x ∂μ := by
  have : Nonempty E := nonempty_of_isProbabilityMeasure μ
  obtain ⟨x₀⟩ := ‹Nonempty E›
  have hM0 : 0 ≤ M := (abs_nonneg (g x₀)).trans (hM x₀)
  let u : ℝ → E → ℝ := fun t ↦ TauCeti.metricHopfLaxReal 2 t g
  let v : ℝ → E → ℝ := fun t x ↦ (t / C) * u t x
  let Z : ℝ → ℝ := fun t ↦ ∫ x, Real.exp (v t x) ∂μ
  let Φ : ℝ → ℝ := fun t ↦ (C / t) * Real.log (Z t)
  have hu_lip (t : ℝ) (ht : 0 < t) : ∃ K : ℝ≥0, LipschitzWith K (u t) :=
    metricHopfLaxReal_two_lipschitzWith ht hM
  have hu_bdd (t : ℝ) (ht : 0 < t) (x : E) : |u t x| ≤ M :=
    metricHopfLaxReal_two_abs_le ht hM x
  have hv_bdd (t : ℝ) (ht : 0 < t) (x : E) : |v t x| ≤ (t / C) * M := by
    rw [show v t x = (t / C) * u t x from rfl, abs_mul, abs_of_pos (div_pos ht hC)]
    exact mul_le_mul_of_nonneg_left (hu_bdd t ht x) (div_nonneg ht.le hC.le)
  have hv_int (t : ℝ) (ht : 0 < t) : Integrable (fun x ↦ Real.exp (v t x)) μ := by
    obtain ⟨K, hLip⟩ := hu_lip t ht
    have hcont : Continuous (fun x ↦ Real.exp (v t x)) :=
      Real.continuous_exp.comp (continuous_const.mul hLip.continuous)
    refine .of_bound hcont.aestronglyMeasurable (Real.exp ((t / C) * M)) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (abs_le.mp (hv_bdd t ht x)).2
  have hZ_pos (t : ℝ) (ht : 0 < t) : 0 < Z t := integral_exp_pos (hv_int t ht)
  have hZ_cont : ContinuousOn Z (Ioi 0) := by
    rw [Metric.continuousOn_iff]
    intro t₀ ht₀ ε hε
    have ht0 : 0 < t₀ := ht₀
    let K_u := (2 * M + 1) / (t₀ / 2)
    let K_v := M / C + (t₀ / C) * K_u
    let L_top := ((t₀ + 1) / C) * M
    let L_lip := Real.exp L_top * K_v + 1
    have hL_lip_pos : 0 < L_lip := by positivity
    refine ⟨min (t₀ / 2) (min 1 (ε / L_lip)), lt_min (by positivity) (lt_min one_pos
      (div_pos hε hL_lip_pos)), fun t ht_pos hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have ht_lo : t₀ / 2 < t := by linarith [(abs_lt.mp (lt_of_lt_of_le hdist (min_le_left _ _))).1]
    have ht_hi : t < t₀ + 1 := by
      linarith [(abs_lt.mp (lt_of_lt_of_le hdist
        ((min_le_right _ _).trans (min_le_left _ _)))).2]
    have hpt (x : E) : |Real.exp (v t x) - Real.exp (v t₀ x)| ≤ L_lip * |t - t₀| := by
      have hv1 : v t x ≤ L_top := by
        calc v t x ≤ (t / C) * M := (abs_le.mp (hv_bdd t ht_pos x)).2
          _ ≤ ((t₀ + 1) / C) * M := by gcongr
      have hv0 : v t₀ x ≤ L_top := by
        calc v t₀ x ≤ (t₀ / C) * M := (abs_le.mp (hv_bdd t₀ ht0 x)).2
          _ ≤ ((t₀ + 1) / C) * M := by gcongr; linarith
      have hu_diff : |u t x - u t₀ x| ≤ K_u * |t - t₀| := by
        rcases le_total t t₀ with hle | hle
        · have hsub := metricHopfLaxReal_two_sub_le_of_le ht_pos hle hM x
          have hanti := metricHopfLaxReal_two_antitone_time ht_pos hle hM x
          dsimp only [u]
          rw [abs_of_nonneg (sub_nonneg.mpr hanti),
            abs_sub_comm t t₀, abs_of_nonneg (sub_nonneg.mpr hle)]
          refine hsub.trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hle))
          dsimp only [K_u]; gcongr
        · have hsub := metricHopfLaxReal_two_sub_le_of_le ht0 hle hM x
          have hanti := metricHopfLaxReal_two_antitone_time ht0 hle hM x
          dsimp only [u]
          rw [abs_sub_comm (TauCeti.metricHopfLaxReal 2 t g x),
            abs_of_nonneg (sub_nonneg.mpr hanti), abs_of_nonneg (sub_nonneg.mpr hle)]
          refine hsub.trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hle))
          dsimp only [K_u]; gcongr; linarith
      have hv_diff : |v t x - v t₀ x| ≤ K_v * |t - t₀| := by
        have hsplit : v t x - v t₀ x = ((t - t₀) / C) * u t x + (t₀ / C) * (u t x - u t₀ x) := by
          dsimp [v]; ring
        calc |v t x - v t₀ x|
            ≤ |((t - t₀) / C) * u t x| + |(t₀ / C) * (u t x - u t₀ x)| := by
              rw [hsplit]; exact abs_add_le _ _
          _ = (|t - t₀| / C) * |u t x| + (t₀ / C) * |u t x - u t₀ x| := by
              rw [abs_mul, abs_mul, abs_div, abs_of_pos hC, abs_of_pos (div_pos ht0 hC)]
          _ ≤ (|t - t₀| / C) * M + (t₀ / C) * (K_u * |t - t₀|) := by
              gcongr; exact hu_bdd t ht_pos x
          _ = K_v * |t - t₀| := by dsimp [K_v]; ring
      calc |Real.exp (v t x) - Real.exp (v t₀ x)|
          ≤ Real.exp L_top * |v t x - v t₀ x| := abs_exp_sub_exp_le_of_le hv1 hv0
        _ ≤ Real.exp L_top * (K_v * |t - t₀|) :=
            mul_le_mul_of_nonneg_left hv_diff (Real.exp_pos _).le
        _ ≤ L_lip * |t - t₀| := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (by dsimp [L_lip]; linarith) (abs_nonneg _)
    calc |Z t - Z t₀|
        = |∫ x, (Real.exp (v t x) - Real.exp (v t₀ x)) ∂μ| := by
          rw [integral_sub (hv_int t ht_pos) (hv_int t₀ ht0)]
      _ ≤ ∫ x, |Real.exp (v t x) - Real.exp (v t₀ x)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _, L_lip * |t - t₀| ∂μ :=
          integral_mono ((hv_int t ht_pos).sub (hv_int t₀ ht0)).abs (integrable_const _) hpt
      _ = L_lip * |t - t₀| := by simp
      _ < L_lip * (ε / L_lip) :=
          mul_lt_mul_of_pos_left (lt_of_lt_of_le hdist
            ((min_le_right _ _).trans (min_le_right _ _))) hL_lip_pos
      _ = ε := mul_div_cancel₀ _ hL_lip_pos.ne'
  have hΦ_cont : ContinuousOn Φ (Ioi 0) :=
    (continuousOn_const.div continuousOn_id fun _ hx ↦ ne_of_gt hx).mul
      (hZ_cont.log fun t ht ↦ (hZ_pos t ht).ne')
  have hΦ_step : ∀ t > 0, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      Φ (t + 1 / ((n : ℝ) + 1)) - Φ t ≤ ε * (1 / ((n : ℝ) + 1)) := by
    intro t ht ε hε
    obtain ⟨K_u, hLip_u⟩ := hu_lip t ht
    have hLip_v : LipschitzWith (Real.toNNReal (t / C) * K_u) (v t) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      dsimp only [v]
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (div_nonneg ht.le hC.le), Real.dist_eq, ← mul_sub,
        abs_mul, abs_of_nonneg (div_nonneg ht.le hC.le), mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hLip_u.dist_le_mul x y)
        (div_nonneg ht.le hC.le)
    have hLSI_v := hLSI.entropy_exp_le_of_lipschitzWith hμ hLip_v (hv_bdd t ht)
    have hfd_v (x : E) : fderiv ℝ (v t) x = (t / C) • fderiv ℝ (u t) x := by
      by_cases hdx : DifferentiableAt ℝ (u t) x
      · exact fderiv_const_smul hdx (t / C)
      · have hndx : ¬ DifferentiableAt ℝ (v t) x := fun hdv ↦ hdx (by
          have heq : u t = (C / t) • v t := by
            ext y; simp [v, div_eq_inv_mul]; field_simp [ht.ne', hC.ne']
          rw [heq]; exact hdv.const_smul (C / t))
        rw [fderiv_zero_of_not_differentiableAt hdx,
          fderiv_zero_of_not_differentiableAt hndx, smul_zero]
    have hfd_norm (x : E) : ‖fderiv ℝ (v t) x‖ ^ 2 = (t / C) ^ 2 * ‖fderiv ℝ (u t) x‖ ^ 2 := by
      rw [hfd_v, norm_smul, Real.norm_of_nonneg (div_nonneg ht.le hC.le), mul_pow]
    let RHS : E → ℝ := fun x ↦
      Real.exp (v t x) * (u t x / C - (t / (2 * C)) * ‖fderiv ℝ (u t) x‖ ^ 2)
    have hRHS_eq : RHS = fun x ↦
        (Real.exp (v t x) * v t x - (C / 2) * (Real.exp (v t x) * ‖fderiv ℝ (v t) x‖ ^ 2)) / t := by
      ext x
      dsimp only [RHS, v]
      rw [hfd_norm]
      field_simp [ht.ne', hC.ne']
    have hu_meas : Measurable (u t) := hLip_u.continuous.measurable
    have hRHS_meas : Measurable RHS := by
      dsimp only [RHS]
      have hv_meas : Measurable (v t) := measurable_const.mul hu_meas
      have hfd_meas : Measurable (fun x ↦ ‖fderiv ℝ (u t) x‖ ^ 2) :=
        ((measurable_fderiv (𝕜 := ℝ) (u t)).norm).pow_const 2
      exact hv_meas.exp.mul ((hu_meas.div_const C).sub (measurable_const.mul hfd_meas))
    have hRHS_int_le : ∫ x, RHS x ∂μ ≤ (Z t * Real.log (Z t)) / t := by
      have hi1 : Integrable (fun x ↦ Real.exp (v t x) * v t x) μ := by
        refine .of_bound (hu_meas.const_mul (t / C) |>.exp.mul
          (hu_meas.const_mul (t / C))).aestronglyMeasurable
          (Real.exp ((t / C) * M) * ((t / C) * M)) (.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp (hv_bdd t ht x)).2) (hv_bdd t ht x)
          (abs_nonneg _) (Real.exp_pos _).le
      have hfd_bdd (x : E) : ‖fderiv ℝ (u t) x‖ ≤ (K_u : ℝ) := by
        by_cases hdx : DifferentiableAt ℝ (u t) x
        · exact norm_fderiv_le_of_lipschitz ℝ hLip_u
        · rw [fderiv_zero_of_not_differentiableAt hdx, norm_zero]; exact K_u.coe_nonneg
      have hi2 : Integrable (fun x ↦ Real.exp (v t x) * ‖fderiv ℝ (v t) x‖ ^ 2) μ := by
        refine .of_bound ((hu_meas.const_mul (t / C) |>.exp).mul
          ((measurable_fderiv (𝕜 := ℝ) (v t)).norm.pow_const 2)).aestronglyMeasurable
          (Real.exp ((t / C) * M) * ((t / C) ^ 2 * (K_u : ℝ) ^ 2)) (.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)), hfd_norm]
        have h1 : Real.exp (v t x) ≤ Real.exp ((t / C) * M) :=
          Real.exp_le_exp.mpr (abs_le.mp (hv_bdd t ht x)).2
        have h2 : ‖fderiv ℝ (u t) x‖ ^ 2 ≤ (K_u : ℝ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hfd_bdd x) 2
        gcongr
      rw [Measure.entropy_def] at hLSI_v
      simp_rw [Real.log_exp] at hLSI_v
      rw [hRHS_eq, integral_div, integral_sub hi1 (hi2.const_mul (C / 2)), integral_const_mul]
      exact div_le_div_of_nonneg_right (by linarith) ht.le
    let h : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hh_pos (n : ℕ) : 0 < h n := by dsimp [h]; positivity
    have hh_le_one (n : ℕ) : h n ≤ 1 := by
      dsimp [h]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have hh_tend : Tendsto h atTop (𝓝 0) := by
      simpa [h, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    let f : ℕ → E → ℝ := fun n x ↦ (Real.exp (v (t + h n) x) - Real.exp (v t x)) / h n
    let B₁ : ℝ := ((t + 1) / C) * ((2 * M + 1) / t) + M / C
    have hB₁_pos : 0 ≤ B₁ := by positivity
    let L_exp : ℝ := Real.exp (((t + 1) / C) * M)
    let B_f : ℝ := L_exp * B₁
    have hdv_abs (n : ℕ) (x : E) : |v (t + h n) x - v t x| ≤ B₁ * h n := by
      have hsplit : v (t + h n) x - v t x =
          ((t + h n) / C) * (u (t + h n) x - u t x) + (h n / C) * u t x := by
        dsimp [v]; ring
      have hu_sub_le : |u (t + h n) x - u t x| ≤ ((2 * M + 1) / t) * h n := by
        have h1 :=
          metricHopfLaxReal_two_antitone_time ht (le_add_of_nonneg_right (hh_pos n).le) hM x
        have h2 :=
          metricHopfLaxReal_two_sub_le_of_le ht (le_add_of_nonneg_right (hh_pos n).le) hM x
        dsimp only [u]
        rw [abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
        simpa [add_sub_cancel_left] using h2
      calc |v (t + h n) x - v t x|
          ≤ |((t + h n) / C) * (u (t + h n) x - u t x)| + |(h n / C) * u t x| := by
            rw [hsplit]; exact abs_add_le _ _
        _ = ((t + h n) / C) * |u (t + h n) x - u t x| + (h n / C) * |u t x| := by
            rw [abs_mul, abs_mul, abs_of_pos (div_pos (add_pos ht (hh_pos n)) hC),
              abs_of_pos (div_pos (hh_pos n) hC)]
        _ ≤ ((t + 1) / C) * (((2 * M + 1) / t) * h n) + (h n / C) * M := by
            gcongr
            · exact hh_le_one n
            · exact hu_bdd t ht x
        _ = B₁ * h n := by dsimp [B₁]; ring
    have hf_abs (n : ℕ) (x : E) : |f n x| ≤ B_f := by
      have hv1 : v (t + h n) x ≤ ((t + 1) / C) * M := by
        calc v (t + h n) x ≤ ((t + h n) / C) * M :=
              (abs_le.mp (hv_bdd (t + h n) (add_pos ht (hh_pos n)) x)).2
          _ ≤ ((t + 1) / C) * M := by gcongr; exact hh_le_one n
      have hv0 : v t x ≤ ((t + 1) / C) * M := by
        calc v t x ≤ (t / C) * M := (abs_le.mp (hv_bdd t ht x)).2
          _ ≤ ((t + 1) / C) * M := by gcongr; linarith
      dsimp only [f]
      rw [abs_div, abs_of_pos (hh_pos n), div_le_iff₀ (hh_pos n)]
      exact (abs_exp_sub_exp_le_of_le hv1 hv0).trans
        ((mul_le_mul_of_nonneg_left (hdv_abs n x) (Real.exp_pos _).le).trans_eq (by ring))
    have hRHS_abs (x : E) : |RHS x| ≤ L_exp * (M / C + (t / (2 * C)) * (K_u : ℝ) ^ 2) := by
      have hfd_bdd : ‖fderiv ℝ (u t) x‖ ≤ (K_u : ℝ) := by
        by_cases hdx : DifferentiableAt ℝ (u t) x
        · exact norm_fderiv_le_of_lipschitz ℝ hLip_u
        · rw [fderiv_zero_of_not_differentiableAt hdx, norm_zero]; exact K_u.coe_nonneg
      have hexp : Real.exp (v t x) ≤ L_exp := by
        refine Real.exp_le_exp.mpr ((abs_le.mp (hv_bdd t ht x)).2.trans ?_)
        gcongr; linarith
      dsimp only [RHS]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul hexp ?_ (abs_nonneg _) (Real.exp_pos _).le
      calc |u t x / C - (t / (2 * C)) * ‖fderiv ℝ (u t) x‖ ^ 2|
          ≤ |u t x / C| + |(t / (2 * C)) * ‖fderiv ℝ (u t) x‖ ^ 2| := abs_sub _ _
        _ = |u t x| / C + (t / (2 * C)) * ‖fderiv ℝ (u t) x‖ ^ 2 := by
            rw [abs_div, abs_of_pos hC, abs_of_nonneg
              (mul_nonneg (div_nonneg ht.le (mul_pos two_pos hC).le) (sq_nonneg _))]
        _ ≤ M / C + (t / (2 * C)) * (K_u : ℝ) ^ 2 := by
            gcongr; exact hu_bdd t ht x
    let B₀ : ℝ := max B_f (L_exp * (M / C + (t / (2 * C)) * (K_u : ℝ) ^ 2)) + 1
    have hBf_le : ∀ n x, 0 ≤ B₀ - f n x := fun n x ↦ by
      have := (abs_le.mp (hf_abs n x)).2
      linarith [le_max_left B_f (L_exp * (M / C + (t / (2 * C)) * (K_u : ℝ) ^ 2))]
    have hBRHS_le : ∀ x, 0 ≤ B₀ - RHS x := fun x ↦ by
      have := (abs_le.mp (hRHS_abs x)).2
      linarith [le_max_right B_f (L_exp * (M / C + (t / (2 * C)) * (K_u : ℝ) ^ 2))]
    have hae_diff : ∀ᵐ x ∂μ, DifferentiableAt ℝ (u t) x := hμ.ae_le hLip_u.ae_differentiableAt
    have hae_liminf : ∀ᵐ x ∂μ,
        ENNReal.ofReal (B₀ - RHS x) ≤
          Filter.liminf (fun n ↦ ENNReal.ofReal (B₀ - f n x)) atTop := by
      filter_upwards [hae_diff] with x hx
      refine ofReal_le_liminf_of_forall_add (fun n ↦ hBf_le n x) fun γ hγ ↦ ?_
      let q : E := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (u t) x)
      have hq_norm : ‖q‖ = ‖fderiv ℝ (u t) x‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map _
      have hq_apply : fderiv ℝ (u t) x q = ‖fderiv ℝ (u t) x‖ ^ 2 := by
        have h1 : (InnerProductSpace.toDual ℝ E q) q = ⟪q, q⟫_ℝ := rfl
        rw [LinearIsometryEquiv.apply_symm_apply] at h1
        rw [h1, real_inner_self_eq_norm_sq, hq_norm]
      have h_littleo : Tendsto
          (fun n ↦ (u t (x - h n • q) - u t x) / h n) atTop
          (𝓝 (-‖fderiv ℝ (u t) x‖ ^ 2)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hlo := Asymptotics.isLittleO_iff.mp hx.hasFDerivAt.isLittleO
          (by positivity : 0 < ε / (‖q‖ + 1))
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hlo
        have hinc : Tendsto (fun n ↦ (-h n) • q) atTop (𝓝 (0 : E)) := by
          simpa only [neg_zero, zero_smul] using (hh_tend.neg).smul_const q
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hinc.eventually (Metric.ball_mem_nhds 0 hδ))
        refine ⟨N, fun n hn ↦ ?_⟩
        have hdist : dist (x + (-h n) • q) x < δ := by
          simpa [dist_eq_norm, dist_zero_right] using hN n hn
        have hbound := hball hdist
        simp only [add_sub_cancel_left, Real.norm_eq_abs, norm_smul, norm_neg,
          Real.norm_of_nonneg (hh_pos n).le] at hbound
        have hsub_eq : x - h n • q = x + (-h n) • q := by rw [sub_eq_add_neg, neg_smul]
        have hfd_smul : fderiv ℝ (u t) x ((-h n) • q) = -h n * ‖fderiv ℝ (u t) x‖ ^ 2 := by
          rw [(fderiv ℝ (u t) x).map_smul (-h n) q, smul_eq_mul, hq_apply]
        rw [Real.dist_eq, sub_neg_eq_add, hsub_eq]
        have hdiff_eq : (u t (x + (-h n) • q) - u t x) / h n + ‖fderiv ℝ (u t) x‖ ^ 2 =
            (u t (x + (-h n) • q) - u t x - fderiv ℝ (u t) x ((-h n) • q)) / h n := by
          rw [hfd_smul]; field_simp [(hh_pos n).ne']; ring
        rw [hdiff_eq, abs_div, abs_of_pos (hh_pos n), div_lt_iff₀ (hh_pos n)]
        calc |u t (x + (-h n) • q) - u t x - fderiv ℝ (u t) x ((-h n) • q)|
            ≤ ε / (‖q‖ + 1) * (h n * ‖q‖) := hbound
          _ = (ε * h n) * (‖q‖ / (‖q‖ + 1)) := by ring
          _ < (ε * h n) * 1 := mul_lt_mul_of_pos_left
              ((div_lt_one (by positivity)).mpr (by linarith)) (mul_pos hε (hh_pos n))
          _ = ε * h n := mul_one _
      let upper : ℕ → ℝ := fun n ↦
        (t / C) * ((u t (x - h n • q) - u t x) / h n + (1 / 2) * ‖fderiv ℝ (u t) x‖ ^ 2) +
          u t x / C
      have hupper_tend : Tendsto upper atTop
          (𝓝 (u t x / C - (t / (2 * C)) * ‖fderiv ℝ (u t) x‖ ^ 2)) := by
        have h1 := (((h_littleo.add_const ((1 / 2) * ‖fderiv ℝ (u t) x‖ ^ 2)).const_mul
          (t / C)).add_const (u t x / C))
        convert h1 using 2
        ring
      have hseq_tend : Tendsto (fun n ↦ Real.exp (v t x) * (upper n + B₁ ^ 2 * h n)) atTop
          (𝓝 (RHS x)) := by
        have h2 := ((hupper_tend.add (hh_tend.const_mul (B₁ ^ 2))).const_mul (Real.exp (v t x)))
        convert h2 using 2
        dsimp only [RHS]; ring
      have hev_small : ∀ᶠ n : ℕ in atTop, B₁ * h n ≤ 1 := by
        rcases eq_or_lt_of_le hB₁_pos with hB0 | hB_pos
        · exact .of_forall fun n ↦ by rw [← hB0, zero_mul]; exact zero_le_one
        · exact (hh_tend.const_mul B₁).eventually
            (Iic_mem_nhds (by rw [mul_zero]; exact zero_lt_one))
      have hev_γ : ∀ᶠ n : ℕ in atTop, Real.exp (v t x) * (upper n + B₁ ^ 2 * h n) ≤ RHS x + γ :=
        hseq_tend.eventually (Iic_mem_nhds (lt_add_of_pos_right _ hγ))
      filter_upwards [hev_small, hev_γ] with n hn_small hn_γ
      have hj : u (t + h n) x - u t x ≤
          (u t (x - h n • q) - u t x) + (h n / 2) * ‖fderiv ℝ (u t) x‖ ^ 2 := by
        have hle := metricHopfLaxReal_two_le_add_norm_sq_div ht (hh_pos n) hM x (x - h n • q)
        have hnorm_eq : ‖x - (x - h n • q)‖ ^ 2 / (2 * h n) =
            (h n / 2) * ‖fderiv ℝ (u t) x‖ ^ 2 := by
          rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg (hh_pos n).le, mul_pow, hq_norm]
          field_simp [(hh_pos n).ne']
        linarith
      have hdv_le : (v (t + h n) x - v t x) / h n ≤ upper n := by
        have hanti : u (t + h n) x ≤ u t x :=
          metricHopfLaxReal_two_antitone_time ht (le_add_of_nonneg_right (hh_pos n).le) hM x
        have heq_dv : (v (t + h n) x - v t x) / h n =
            (t / C) * ((u (t + h n) x - u t x) / h n) + u (t + h n) x / C := by
          dsimp [v]; field_simp [(hh_pos n).ne', hC.ne']; ring
        have hq_hj : (u (t + h n) x - u t x) / h n ≤
            (u t (x - h n • q) - u t x) / h n + (1 / 2) * ‖fderiv ℝ (u t) x‖ ^ 2 := by
          rw [div_le_iff₀ (hh_pos n)]
          calc u (t + h n) x - u t x
              ≤ (u t (x - h n • q) - u t x) + (h n / 2) * ‖fderiv ℝ (u t) x‖ ^ 2 := hj
            _ = ((u t (x - h n • q) - u t x) / h n + (1 / 2) * ‖fderiv ℝ (u t) x‖ ^ 2) * h n := by
                field_simp [(hh_pos n).ne']
        rw [heq_dv]
        dsimp only [upper]
        gcongr
      have hΔ_abs : |v (t + h n) x - v t x| ≤ 1 := (hdv_abs n x).trans hn_small
      have hexp_bound : Real.exp (v (t + h n) x - v t x) - 1 ≤
          (v (t + h n) x - v t x) + (v (t + h n) x - v t x) ^ 2 := by
        have h1 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hΔ_abs)).2
        linarith
      have hf_ub : f n x ≤ Real.exp (v t x) * (upper n + B₁ ^ 2 * h n) := by
        have hf_eq : f n x = Real.exp (v t x) * ((Real.exp (v (t + h n) x - v t x) - 1) / h n) := by
          dsimp only [f]
          rw [mul_div_assoc', mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
        have hsq_le : (v (t + h n) x - v t x) ^ 2 / h n ≤ B₁ ^ 2 * h n := by
          have h1 : (v (t + h n) x - v t x) ^ 2 ≤ (B₁ * h n) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hdv_abs n x) 2
          rw [div_le_iff₀ (hh_pos n)]
          exact h1.trans_eq (by ring)
        rw [hf_eq]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        calc (Real.exp (v (t + h n) x - v t x) - 1) / h n
            ≤ ((v (t + h n) x - v t x) + (v (t + h n) x - v t x) ^ 2) / h n :=
              div_le_div_of_nonneg_right hexp_bound (hh_pos n).le
          _ = (v (t + h n) x - v t x) / h n + (v (t + h n) x - v t x) ^ 2 / h n := add_div _ _ _
          _ ≤ upper n + B₁ ^ 2 * h n := add_le_add hdv_le hsq_le
      have hf_γ : f n x ≤ RHS x + γ := hf_ub.trans hn_γ
      linarith
    have hmeas_g (n : ℕ) : Measurable (fun x ↦ ENNReal.ofReal (B₀ - f n x)) := by
      have hf_meas : Measurable (f n) := by
        dsimp only [f]
        have hm1 : Measurable (v (t + h n)) :=
          measurable_const.mul
            (hu_lip (t + h n) (add_pos ht (hh_pos n))).choose_spec.continuous.measurable
        have hm2 : Measurable (v t) := measurable_const.mul hu_meas
        exact (hm1.exp.sub hm2.exp).div_const (h n)
      exact (measurable_const.sub hf_meas).ennreal_ofReal
    have hfatou := (lintegral_mono_ae hae_liminf).trans (lintegral_liminf_le hmeas_g)
    have hlhs_eq : ∫⁻ x, ENNReal.ofReal (B₀ - RHS x) ∂μ =
        ENNReal.ofReal (B₀ - ∫ x, RHS x ∂μ) := by
      have hRHS_int : Integrable RHS μ :=
        .of_bound hRHS_meas.aestronglyMeasurable
          (L_exp * (M / C + (t / (2 * C)) * (K_u : ℝ) ^ 2)) (.of_forall hRHS_abs)
      have h_int : Integrable (fun x ↦ B₀ - RHS x) μ := (integrable_const B₀).sub hRHS_int
      rw [← ofReal_integral_eq_lintegral_ofReal h_int (.of_forall hBRHS_le),
        integral_sub (integrable_const B₀) hRHS_int, integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    have hrhs_eq (n : ℕ) : ∫⁻ x, ENNReal.ofReal (B₀ - f n x) ∂μ =
        ENNReal.ofReal (B₀ - (Z (t + h n) - Z t) / h n) := by
      have hf_meas : Measurable (f n) := by
        dsimp only [f]
        have hm1 : Measurable (v (t + h n)) :=
          measurable_const.mul
            (hu_lip (t + h n) (add_pos ht (hh_pos n))).choose_spec.continuous.measurable
        have hm2 : Measurable (v t) := measurable_const.mul hu_meas
        exact (hm1.exp.sub hm2.exp).div_const (h n)
      have hf_int : Integrable (f n) μ :=
        .of_bound hf_meas.aestronglyMeasurable B_f (.of_forall (hf_abs n))
      have h_int : Integrable (fun x ↦ B₀ - f n x) μ := (integrable_const B₀).sub hf_int
      have hZ_diff : ∫ x, f n x ∂μ = (Z (t + h n) - Z t) / h n := by
        dsimp only [f, Z]
        rw [integral_div, integral_sub (hv_int (t + h n) (add_pos ht (hh_pos n))) (hv_int t ht)]
      rw [← ofReal_integral_eq_lintegral_ofReal h_int (.of_forall (hBf_le n)),
        integral_sub (integrable_const B₀) hf_int, integral_const, probReal_univ,
        smul_eq_mul, one_mul, hZ_diff]
    rw [hlhs_eq] at hfatou
    simp_rw [hrhs_eq] at hfatou
    let δ := ε * t * Z t / (2 * C)
    have hδ : 0 < δ := div_pos (mul_pos (mul_pos hε ht) (hZ_pos t ht)) (by positivity)
    have hlt_lhs : ENNReal.ofReal (B₀ - (∫ x, RHS x ∂μ + δ)) <
        ENNReal.ofReal (B₀ - ∫ x, RHS x ∂μ) := by
      have hB_pos : 0 < B₀ - ∫ x, RHS x ∂μ := by
        have h_mono : ∫ x, RHS x ∂μ ≤ B₀ - 1 := by
          have : Integrable RHS μ :=
            .of_bound hRHS_meas.aestronglyMeasurable
              (L_exp * (M / C + (t / (2 * C)) * (K_u : ℝ) ^ 2)) (.of_forall hRHS_abs)
          calc ∫ x, RHS x ∂μ
              ≤ ∫ _, (B₀ - 1) ∂μ := integral_mono this (integrable_const _) fun x ↦ by
                have := (abs_le.mp (hRHS_abs x)).2
                dsimp only [B₀]
                linarith [le_max_right B_f (L_exp * (M / C + (t / (2 * C)) * (K_u : ℝ) ^ 2))]
            _ = B₀ - 1 := by simp
        linarith
      exact ENNReal.ofReal_lt_ofReal_iff hB_pos |>.mpr (by linarith)
    have hev_Z := eventually_lt_of_lt_liminf (hlt_lhs.trans_le hfatou)
    filter_upwards [hev_Z] with n hn_lt
    have hZ_lt : (Z (t + h n) - Z t) / h n < (Z t * Real.log (Z t)) / t + δ := by
      have hB_sub : B₀ - (∫ x, RHS x ∂μ + δ) < B₀ - (Z (t + h n) - Z t) / h n := by
        by_contra hnot
        push Not at hnot
        exact (ENNReal.ofReal_le_ofReal hnot).not_gt hn_lt
      linarith
    have hlog_conc : Real.log (Z (t + h n)) - Real.log (Z t) ≤ (Z (t + h n) - Z t) / Z t := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos (hZ_pos (t + h n) (add_pos ht (hh_pos n)))
        (hZ_pos t ht))
      rw [Real.log_div (hZ_pos (t + h n) (add_pos ht (hh_pos n))).ne' (hZ_pos t ht).ne'] at h1
      calc Real.log (Z (t + h n)) - Real.log (Z t)
          ≤ Z (t + h n) / Z t - 1 := h1
        _ = (Z (t + h n) - Z t) / Z t := by field_simp [(hZ_pos t ht).ne']
    have hΦ_diff : Φ (t + h n) - Φ t ≤
        (C / ((t + h n) * Z t)) * ((Z (t + h n) - Z t) - h n * (Z t * Real.log (Z t) / t)) := by
      have heq_sub : Φ (t + h n) - Φ t =
          (C / (t + h n)) * (Real.log (Z (t + h n)) - Real.log (Z t)) -
            (C * h n / (t * (t + h n))) * Real.log (Z t) := by
        dsimp only [Φ]
        field_simp [ht.ne', (add_pos ht (hh_pos n)).ne']
        ring
      have hfac : (C / (t + h n)) * ((Z (t + h n) - Z t) / Z t) -
          (C * h n / (t * (t + h n))) * Real.log (Z t) =
          (C / ((t + h n) * Z t)) * ((Z (t + h n) - Z t) - h n * (Z t * Real.log (Z t) / t)) := by
        field_simp [ht.ne', (add_pos ht (hh_pos n)).ne', (hZ_pos t ht).ne']
      rw [heq_sub, ← hfac]
      gcongr
    have hΦ_quot : (Φ (t + h n) - Φ t) ≤
        ((C / ((t + h n) * Z t)) * ((Z (t + h n) - Z t) / h n - Z t * Real.log (Z t) / t)) *
          h n := by
      refine hΦ_diff.trans_eq ?_
      field_simp [(hh_pos n).ne']
    have hcoef_le : (C / ((t + h n) * Z t)) *
        ((Z (t + h n) - Z t) / h n - Z t * Real.log (Z t) / t) ≤ ε := by
      have h1 : (Z (t + h n) - Z t) / h n - Z t * Real.log (Z t) / t ≤ δ := by linarith
      have h2 : C / ((t + h n) * Z t) ≤ C / (t * Z t) :=
        div_le_div_of_nonneg_left hC.le (mul_pos ht (hZ_pos t ht))
          (mul_le_mul_of_nonneg_right (by linarith [hh_pos n]) (hZ_pos t ht).le)
      calc (C / ((t + h n) * Z t)) * ((Z (t + h n) - Z t) / h n - Z t * Real.log (Z t) / t)
          ≤ (C / ((t + h n) * Z t)) * δ := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (C / (t * Z t)) * δ := mul_le_mul_of_nonneg_right h2 hδ.le
        _ = ε / 2 := by
            dsimp only [δ]
            field_simp [ht.ne', (hZ_pos t ht).ne', hC.ne']
        _ ≤ ε := by linarith
    exact hΦ_quot.trans (mul_le_mul_of_nonneg_right hcoef_le (hh_pos n).le)
  have hΦ_anti : AntitoneOn Φ (Ioi 0) := antitoneOn_of_seq_limsup_le_zero hΦ_cont hΦ_step
  have hg_int : Integrable g μ :=
    .of_bound hg.aestronglyMeasurable M (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x)
  have hΦ1_eq : Φ 1 = C * Real.log (∫ x, Real.exp (TauCeti.metricHopfLaxReal 2 1 g x / C) ∂μ) := by
    dsimp only [Φ, Z, v, u]
    simp only [div_one, one_div, inv_mul_eq_div]
  rw [← hΦ1_eq]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let t : ℝ := min (1 / 2 : ℝ) (min (C / (M + 1)) (ε * C / (M ^ 2 + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (div_pos hC (by linarith))
    (div_pos (mul_pos hε hC) (by positivity)))
  have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have ht_le_C : t ≤ C / (M + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have ht_le_eps : t ≤ ε * C / (M ^ 2 + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have h_mono : Φ 1 ≤ Φ t := hΦ_anti ht_pos one_pos ht_le_one
  have hlog_le : Real.log (Z t) ≤ Z t - 1 := Real.log_le_sub_one_of_pos (hZ_pos t ht_pos)
  have hΦt_le : Φ t ≤ (C / t) * (Z t - 1) :=
    mul_le_mul_of_nonneg_left hlog_le (div_nonneg hC.le ht_pos.le)
  have hv_abs_one (x : E) : |v t x| ≤ 1 := by
    calc |v t x| ≤ (t / C) * M := hv_bdd t ht_pos x
      _ ≤ ((C / (M + 1)) / C) * M := by gcongr
      _ = M / (M + 1) := by field_simp [hC.ne']
      _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hexp_pt (x : E) : Real.exp (v t x) - 1 ≤ (t / C) * g x + (t / C) ^ 2 * M ^ 2 := by
    have h1 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hv_abs_one x))).2
    have h2 : v t x ≤ (t / C) * g x :=
      mul_le_mul_of_nonneg_left (metricHopfLaxReal_two_le_self ht_pos hM x)
        (div_nonneg ht_pos.le hC.le)
    have h3 : (v t x) ^ 2 ≤ ((t / C) * M) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hv_bdd t ht_pos x) 2
    linarith [h3.trans_eq (mul_pow (t / C) M 2)]
  have hZ_sub : Z t - 1 ≤ (t / C) * ∫ x, g x ∂μ + (t / C) ^ 2 * M ^ 2 := by
    have h1_int : Integrable (fun _ : E ↦ (1 : ℝ)) μ := integrable_const 1
    have hrhs_int : Integrable (fun x ↦ (t / C) * g x + (t / C) ^ 2 * M ^ 2) μ :=
      (hg_int.const_mul (t / C)).add (integrable_const _)
    have hmono := integral_mono ((hv_int t ht_pos).sub h1_int) hrhs_int hexp_pt
    dsimp only [Pi.sub_apply] at hmono
    have hlhs : ∫ x, (Real.exp (v t x) - 1) ∂μ = Z t - 1 := by
      rw [integral_sub (hv_int t ht_pos) h1_int, integral_const, probReal_univ, smul_eq_mul,
        one_mul]
    have hrhs : ∫ x, ((t / C) * g x + (t / C) ^ 2 * M ^ 2) ∂μ =
        (t / C) * ∫ x, g x ∂μ + (t / C) ^ 2 * M ^ 2 := by
      rw [integral_add (hg_int.const_mul (t / C)) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith
  have hmul_C : (C / t) * (Z t - 1) ≤ ∫ x, g x ∂μ + (M ^ 2 / C) * t := by
    have h1 := mul_le_mul_of_nonneg_left hZ_sub (div_nonneg hC.le ht_pos.le)
    have h2 : (C / t) * ((t / C) * ∫ x, g x ∂μ + (t / C) ^ 2 * M ^ 2) =
        ∫ x, g x ∂μ + (M ^ 2 / C) * t := by
      field_simp [ht_pos.ne', hC.ne']
    linarith
  have herr : (M ^ 2 / C) * t ≤ ε := by
    calc (M ^ 2 / C) * t ≤ (M ^ 2 / C) * (ε * C / (M ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left ht_le_eps (by positivity)
      _ = ε * (M ^ 2 / (M ^ 2 + 1)) := by field_simp [hC.ne']
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity)).mpr (by linarith)) hε.le
      _ = ε := mul_one ε
  linarith

private lemma hasQuadraticTransportEntropy_of_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : μ ≪ volume) {C : ℝ≥0} (hC : 0 < C)
    (hLSI : μ.LogSobolevInequality C) :
    InformationTheory.HasQuadraticTransportEntropy μ C := by
  rw [InformationTheory.hasQuadraticTransportEntropy_iff]
  intro ν hν _
  have hd_meas : Measurable fun z : E × E ↦ edist z.1 z.2 := continuous_edist.measurable
  rw [← ENNReal.rpow_two (TauCeti.wassersteinEDist 2 ν μ)]
  have hp_eq : ((2 : ℝ≥0∞).toReal) = 2 := by simp
  have hrpow := TauCeti.wassersteinEDist_rpow_eq_transportCost (p := 2) hd_meas
    two_ne_zero ENNReal.ofNat_ne_top ν μ
  rw [hp_eq] at hrpow
  rw [hrpow]
  have hcost_lsc : LowerSemicontinuous (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) := by
    have hcont : Continuous (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) :=
      (ENNReal.continuous_ofReal.comp (continuous_dist.pow 2)).congr fun z ↦ by
        dsimp only [Function.comp_apply, Pi.pow_apply]
        rw [edist_dist, ← Real.rpow_two (dist z.1 z.2),
          ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two]
    exact hcont.lowerSemicontinuous
  have hlub := TauCeti.isLUB_ofReal_kantorovichDualValue_boundedContinuous_of_lowerSemicontinuous
    (μ := ν) (ν := μ) hcost_lsc
  refine hlub.2 ?_
  rintro r ⟨φ, ψ, hfeas, rfl⟩
  have hfeas_real : ∀ x y : E, φ x + ψ y ≤ dist x y ^ 2 := by
    have hreal : ∀ z : E × E, ((edist z.1 z.2 ^ (2 : ℝ) : ℝ≥0∞) : EReal) =
        ((ENNReal.ofReal (dist z.1 z.2 ^ 2) : ℝ≥0∞) : EReal) := by
      intro z
      rw [edist_dist, ← Real.rpow_two (dist z.1 z.2),
        ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two]
    simp_rw [hreal] at hfeas
    exact (TauCeti.dualFeasible_ofReal_iff (fun z ↦ sq_nonneg _) φ ψ).mp hfeas
  let f : E → ℝ := fun y ↦ -(ψ y) / 2
  let M : ℝ := ‖ψ‖
  have hf_bdd (y : E) : |f y| ≤ M / 2 := by
    dsimp only [f, M]
    rw [neg_div, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (by simpa [Real.norm_eq_abs] using ψ.norm_coe_le_norm y)
      zero_le_two
  have hQ_ge (x : E) : φ x / 2 ≤ TauCeti.metricHopfLaxReal 2 1 f x := by
    rw [metricHopfLaxReal_two_eq one_pos]
    refine le_ciInf fun y ↦ ?_
    have h1 := hfeas_real x y
    dsimp only [f]
    linarith
  obtain ⟨K_Q, hLip_Q⟩ := metricHopfLaxReal_two_lipschitzWith one_pos hf_bdd
  have hQ_meas : Measurable (TauCeti.metricHopfLaxReal 2 1 f) := hLip_Q.continuous.measurable
  have hf_meas : Measurable f := (ψ.continuous.neg.div_const 2).measurable
  have hBGL :=
    hLSI.log_integral_exp_metricHopfLaxReal_le hμ (NNReal.coe_pos.mpr hC) hf_meas hf_bdd
  have hQ_int_ν : Integrable (fun x ↦ TauCeti.metricHopfLaxReal 2 1 f x / (C : ℝ)) ν := by
    refine .of_bound (hQ_meas.div_const (C : ℝ)).aestronglyMeasurable ((M / 2) / (C : ℝ))
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (NNReal.coe_pos.mpr hC)]
    exact div_le_div_of_nonneg_right (metricHopfLaxReal_two_abs_le one_pos hf_bdd x) C.coe_nonneg
  have hexp_int_μ :
      Integrable (fun x ↦ Real.exp (TauCeti.metricHopfLaxReal 2 1 f x / (C : ℝ))) μ := by
    refine .of_bound (hQ_meas.div_const (C : ℝ)).exp.aestronglyMeasurable
      (Real.exp ((M / 2) / (C : ℝ))) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    exact div_le_div_of_nonneg_right
      (abs_le.mp (metricHopfLaxReal_two_abs_le one_pos hf_bdd x)).2 C.coe_nonneg
  have hDV := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hQ_int_ν hexp_int_μ
  have hC_DV : ENNReal.ofReal
      (∫ x, TauCeti.metricHopfLaxReal 2 1 f x ∂ν -
        (C : ℝ) * Real.log
          (∫ y, Real.exp (TauCeti.metricHopfLaxReal 2 1 f y / (C : ℝ)) ∂μ)) ≤
      (C : ℝ≥0∞) * klDiv ν μ := by
    calc ENNReal.ofReal
          (∫ x, TauCeti.metricHopfLaxReal 2 1 f x ∂ν -
            (C : ℝ) * Real.log
              (∫ y, Real.exp (TauCeti.metricHopfLaxReal 2 1 f y / (C : ℝ)) ∂μ))
        = ENNReal.ofReal (C : ℝ) * ENNReal.ofReal
            (∫ x, TauCeti.metricHopfLaxReal 2 1 f x / (C : ℝ) ∂ν -
              Real.log (∫ y, Real.exp (TauCeti.metricHopfLaxReal 2 1 f y / (C : ℝ)) ∂μ)) := by
          rw [← ENNReal.ofReal_mul C.coe_nonneg, mul_sub, integral_div,
            mul_div_cancel₀ _ (NNReal.coe_pos.mpr hC).ne']
      _ ≤ ENNReal.ofReal (C : ℝ) * klDiv ν μ := mul_le_mul_right hDV _
      _ = (C : ℝ≥0∞) * klDiv ν μ := by rw [ENNReal.ofReal_coe_nnreal]
  have hφ_int : Integrable (fun x ↦ φ x / 2) ν := (φ.integrable ν).div_const 2
  have hQ_int_ν' : Integrable (TauCeti.metricHopfLaxReal 2 1 f) ν :=
    .of_bound hQ_meas.aestronglyMeasurable (M / 2) (.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using metricHopfLaxReal_two_abs_le one_pos hf_bdd x)
  have hf_int_μ : Integrable f μ := (ψ.integrable μ).neg.div_const 2
  have hhalf_le : (TauCeti.kantorovichDualValue ν μ φ ψ) / 2 ≤
      ∫ x, TauCeti.metricHopfLaxReal 2 1 f x ∂ν -
        (C : ℝ) * Real.log (∫ y, Real.exp (TauCeti.metricHopfLaxReal 2 1 f y / (C : ℝ)) ∂μ) := by
    rw [TauCeti.kantorovichDualValue_def, add_div]
    have h1 : (∫ x, φ x ∂ν) / 2 ≤ ∫ x, TauCeti.metricHopfLaxReal 2 1 f x ∂ν := by
      rw [← integral_div]; exact integral_mono hφ_int hQ_int_ν' hQ_ge
    have h2 : (∫ y, ψ y ∂μ) / 2 = -∫ y, f y ∂μ := by
      dsimp only [f]; rw [integral_div, integral_neg]; ring
    linarith
  have hhalf_enn : ENNReal.ofReal ((TauCeti.kantorovichDualValue ν μ φ ψ) / 2) ≤
      (C : ℝ≥0∞) * klDiv ν μ :=
    (ENNReal.ofReal_le_ofReal hhalf_le).trans hC_DV
  have h2 := mul_le_mul_right hhalf_enn (2 : ℝ≥0∞)
  rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul zero_le_two] at h2
  calc ENNReal.ofReal (TauCeti.kantorovichDualValue ν μ φ ψ)
      = ENNReal.ofReal (2 * (TauCeti.kantorovichDualValue ν μ φ ψ / 2)) := by
        congr 1; ring
    _ ≤ ENNReal.ofReal 2 * ((C : ℝ≥0∞) * klDiv ν μ) := h2
    _ = 2 * (C : ℝ≥0∞) * klDiv ν μ := by rw [ENNReal.ofReal_ofNat]; ring

/-- **Otto–Villani theorem (`LSI ⟹ T₂`)**: on any finite-dimensional real inner product space `E`,
every probability measure `μ ≪ volume` satisfying a logarithmic Sobolev inequality
`μ.LogSobolevInequality C` (`C : ℝ≥0`) satisfies Talagrand's quadratic transportation–entropy
inequality `InformationTheory.HasQuadraticTransportEntropy μ C`. -/
private theorem LogSobolevInequality.hasQuadraticTransportEntropy {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : μ ≪ volume) {C : ℝ≥0}
    (hLSI : μ.LogSobolevInequality C) :
    InformationTheory.HasQuadraticTransportEntropy μ C := by
  rcases eq_or_ne C 0 with rfl | hC0
  · rw [InformationTheory.hasQuadraticTransportEntropy_iff]
    intro ν hν hkl
    rw [ENNReal.coe_zero, mul_zero, zero_mul]
    have hzero : ∀ δ : ℝ, 0 < δ → TauCeti.wassersteinEDist 2 ν μ ^ 2 ≤ ENNReal.ofReal δ := by
      intro δ hδ
      let c : ℝ≥0 := Real.toNNReal (δ / (2 * ((klDiv ν μ).toReal + 1)))
      have hc_pos : 0 < c := Real.toNNReal_pos.mpr
        (div_pos hδ (mul_pos zero_lt_two (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos)))
      have hT2c := hasQuadraticTransportEntropy_of_pos hμ hc_pos (hLSI.mono c.coe_nonneg)
      have hkl_eq : ENNReal.ofReal (klDiv ν μ).toReal = klDiv ν μ := ENNReal.ofReal_toReal hkl
      calc TauCeti.wassersteinEDist 2 ν μ ^ 2
          ≤ 2 * (c : ℝ≥0∞) * klDiv ν μ := hT2c.wassersteinEDist_sq_le ν hkl
        _ = ENNReal.ofReal (2 * (c : ℝ) * (klDiv ν μ).toReal) := by
            conv_lhs =>
              rw [← hkl_eq, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_ofNat,
                ← ENNReal.ofReal_mul zero_le_two,
                ← ENNReal.ofReal_mul (mul_nonneg zero_le_two c.coe_nonneg)]
        _ ≤ ENNReal.ofReal δ := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [Real.coe_toNNReal _ (by positivity)]
            calc 2 * (δ / (2 * ((klDiv ν μ).toReal + 1))) * (klDiv ν μ).toReal
                = δ * ((klDiv ν μ).toReal / ((klDiv ν μ).toReal + 1)) := by
                  field_simp
              _ ≤ δ * 1 := mul_le_mul_of_nonneg_left
                  ((div_le_one (by positivity)).mpr (by linarith)) hδ.le
              _ = δ := mul_one δ
    by_contra hpos
    push Not at hpos
    have hpos' : 0 < TauCeti.wassersteinEDist 2 ν μ ^ 2 :=
      pos_iff_ne_zero.mpr (by simpa using hpos.ne')
    have hne_top : TauCeti.wassersteinEDist 2 ν μ ^ 2 ≠ ⊤ := by
      let c1 : ℝ≥0 := 1
      have h1 := (hasQuadraticTransportEntropy_of_pos hμ one_pos
        (hLSI.mono c1.coe_nonneg)).wassersteinEDist_sq_le ν hkl
      exact ne_top_of_le_ne_top
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top) hkl) h1
    let r := (TauCeti.wassersteinEDist 2 ν μ ^ 2).toReal
    have hr_pos : 0 < r := ENNReal.toReal_pos hpos'.ne' hne_top
    have hr_le := hzero (r / 2) (half_pos hr_pos)
    rw [← ENNReal.ofReal_toReal hne_top] at hr_le
    have := (ENNReal.ofReal_le_ofReal_iff (half_pos hr_pos).le).mp hr_le
    linarith
  · exact hasQuadraticTransportEntropy_of_pos hμ (pos_iff_ne_zero.mpr hC0) hLSI

end OttoVillani

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Positive witness**: on any finite-dimensional real inner product space `E`, the isotropic
Gaussian Gibbs measure `volume.tilted (fun x ↦ -‖x‖ ^ 2)` satisfies `T₂(1 / 2)`. -/
theorem hasQuadraticTransportEntropy_tilted_norm_sq :
    InformationTheory.HasQuadraticTransportEntropy
      ((volume : Measure E).tilted (fun x ↦ -‖x‖ ^ 2)) (Real.toNNReal (1 / 2)) := by
  have : IsProbabilityMeasure ((volume : Measure E).tilted (fun x ↦ -‖x‖ ^ 2)) :=
    isProbabilityMeasure_tilted_neg_of_strongConvexOn
      (strongConvexOn_univ_of_fderiv2_ge (contDiff_norm_sq ℝ) fun x v ↦ by
        have hinner_val (a b : E) : ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) a) b = ⟪a, b⟫_ℝ := rfl
        have hfd : fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2) = fun y ↦ (2 : ℝ) • innerSL ℝ y := by
          ext y w; rw [fderiv_norm_sq]; simp [two_smul]
        rw [hfd]
        change 2 * ‖v‖ ^ 2 ≤
          ((fderiv ℝ (fun y : E ↦ (2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) y) x) v) v
        have hd : HasFDerivAt (fun y : E ↦ (2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) y)
            ((2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) x :=
          (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt.const_smul (2 : ℝ)
        rw [hd.fderiv]; simp [hinner_val])
      two_pos
  have hLSI := logSobolevInequality_tilted_norm_sq (E := E)
  rw [show (1 / 2 : ℝ) = ((Real.toNNReal (1 / 2) : ℝ≥0) : ℝ) by norm_num] at hLSI
  exact hLSI.hasQuadraticTransportEntropy (tilted_absolutelyContinuous volume _)

/-- **Negative sharpness witness**: on `ℝ`, the `C^∞` strictly convex sub-quadratic Gibbs
measure `volume.tilted (fun x ↦ -√(1 + x ^ 2))` fails `HasQuadraticTransportEntropy · C` for
every `C : ℝ≥0`, showing that `LSI` / quadratic strong convexity cannot be weakened to strict
convexity. -/
theorem not_hasQuadraticTransportEntropy_tilted_sqrt_one_add_sq (C : ℝ≥0) :
    ¬ InformationTheory.HasQuadraticTransportEntropy
      ((volume : Measure ℝ).tilted (fun x ↦ -Real.sqrt (1 + x ^ 2))) C := by
  intro hT2
  have : IsProbabilityMeasure ((volume : Measure ℝ).tilted (fun x ↦ -Real.sqrt (1 + x ^ 2))) :=
    isProbabilityMeasure_tilted_sqrt_one_add_sq
  have hT1 := hT2.hasTransportEntropy
  have h_int : Integrable (fun x : ℝ ↦ Real.exp (-Real.sqrt (1 + x ^ 2))) volume := by
    have hexp : Integrable (fun x : ℝ ↦ Real.exp (-|x|)) volume := by
      simpa [Real.norm_eq_abs] using
        TauCeti.integrable_exp_neg_mul_norm (volume : Measure ℝ) one_pos
    exact hexp.mono' (Real.continuous_exp.comp
      ((continuous_const.add (continuous_pow 2)).sqrt.neg)).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        have hle : |x| ≤ Real.sqrt (1 + x ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
        exact Real.exp_le_exp.mpr (by linarith))
  have hmem : TauCeti.HasFiniteMoment 1
      ((volume : Measure ℝ).tilted (fun x ↦ -Real.sqrt (1 + x ^ 2))) := by
    rw [TauCeti.hasFiniteMoment_def]
    refine ⟨0, ?_⟩
    rw [← memLp_dist_iff_memLp_edist, memLp_one_iff_integrable, integrable_tilted_iff h_int]
    have hexp_abs : Integrable (fun x : ℝ ↦ |x| * Real.exp (-|x|)) volume := by
      have hhalf : Integrable (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * |x|)) volume := by
        simpa [Real.norm_eq_abs] using
          TauCeti.integrable_exp_neg_mul_norm (volume : Measure ℝ) (by positivity : (0 : ℝ) < 1 / 2)
      refine (hhalf.const_mul 2).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
      have hlin : |x| / 2 ≤ Real.exp (|x| / 2) := by linarith [Real.add_one_le_exp (|x| / 2)]
      have heq : Real.exp (-(1 / 2 : ℝ) * |x|) = Real.exp (|x| / 2) * Real.exp (-|x|) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith [Real.exp_pos (-|x|)]
    refine hexp_abs.mono' (by fun_prop) (.of_forall fun x ↦ ?_)
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg dist_nonneg, Real.dist_eq, sub_zero, mul_comm]
    have hle : |x| ≤ Real.sqrt (1 + x ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg x)
  have hsub := hT1.hasSubgaussianMGF_of_lipschitzWith hmem (K := 1) LipschitzWith.id
  have hexp_int : Integrable (fun x : ℝ ↦ Real.exp (2 * x))
      ((volume : Measure ℝ).tilted (fun x ↦ -Real.sqrt (1 + x ^ 2))) := by
    let μ := (volume : Measure ℝ).tilted (fun x ↦ -Real.sqrt (1 + x ^ 2))
    have h1 := hsub.integrable_exp_mul 2
    have h2 : (fun x : ℝ ↦ Real.exp (2 * x)) =
        fun x ↦ Real.exp (2 * (∫ y, y ∂μ)) * Real.exp (2 * (x - ∫ y, y ∂μ)) := by
      ext x; rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    exact h1.const_mul _
  have hvol_int : Integrable (fun x ↦ Real.exp (-Real.sqrt (1 + x ^ 2)) * Real.exp (2 * x))
      volume :=
    (integrable_tilted_iff h_int (fun x ↦ Real.exp (2 * x))).mp hexp_int
  have hge1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ici 1) volume := by
    refine hvol_int.integrableOn.mono' measurable_const.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ici fun x (hx : 1 ≤ x) ↦ ?_)
    simp only [Real.norm_eq_abs, abs_one, ← Real.exp_add]
    have hsqrt : Real.sqrt (1 + x ^ 2) ≤ 1 + x :=
      (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
    exact Real.one_le_exp (by linarith)
  exact (by simpa [HasFiniteIntegral] using hge1.2 : volume (Ici (1 : ℝ)) < ⊤).ne Real.volume_Ici

end Witnesses

end MeasureTheory.Measure

section BakryEmeryT2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Bakry–Émery–Otto–Villani `T₂` theorem for Gibbs tilts**: if `V : E → ℝ` is `α`-strongly
convex (`0 < α`), then `(volume : Measure E).tilted (fun x ↦ -V x)` satisfies Talagrand's
quadratic transportation–entropy inequality `T₂(α⁻¹)`. -/
theorem StrongConvexOn.hasQuadraticTransportEntropy_tilted_neg {V : E → ℝ} {α : ℝ}
    (hV : StrongConvexOn Set.univ α V) (hα : 0 < α) :
    InformationTheory.HasQuadraticTransportEntropy
      ((volume : Measure E).tilted (fun x ↦ -V x)) (Real.toNNReal α⁻¹) := by
  have : IsProbabilityMeasure ((volume : Measure E).tilted (fun x ↦ -V x)) :=
    MeasureTheory.Measure.isProbabilityMeasure_tilted_neg_of_strongConvexOn hV hα
  have hLSI := MeasureTheory.Measure.logSobolevInequality_tilted_of_strongConvexOn hV hα
  rw [one_div, ← Real.coe_toNNReal α⁻¹ (inv_nonneg.mpr hα.le)] at hLSI
  exact hLSI.hasQuadraticTransportEntropy (tilted_absolutelyContinuous volume _)

/-- **Bakry–Émery–Otto–Villani `T₂` theorem for `logConcaveMeasure`**: if `V : E → ℝ` is
`α`-strongly convex (`0 < α`), then `logConcaveMeasure V` satisfies Talagrand's quadratic
transportation–entropy inequality `T₂(α⁻¹)`. -/
theorem StrongConvexOn.hasQuadraticTransportEntropy_logConcaveMeasure {V : E → ℝ} {α : ℝ}
    (hV : StrongConvexOn Set.univ α V) (hα : 0 < α) :
    InformationTheory.HasQuadraticTransportEntropy (logConcaveMeasure V) (Real.toNNReal α⁻¹) := by
  have heq : logConcaveMeasure V = (volume : Measure E).tilted (fun x ↦ -V x) := by
    rw [logConcaveMeasure_eq_withDensity_of_integral_eq rfl, Measure.tilted]
    congr 1 with x
    rw [div_eq_inv_mul]
  rw [heq]
  exact hV.hasQuadraticTransportEntropy_tilted_neg hα

end BakryEmeryT2
