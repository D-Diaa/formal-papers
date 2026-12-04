module

public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.StrongLaw
import PaperLib.Probability.Gaussian.Hilbert.WeightedChiSquared
import TauCeti.MeasureTheory.Measure.Atom

/-!
# Empirical Lindeberg Verification, Uniform Resampling, and Bootstrap Quantile Calibration

This module establishes the three domain-agnostic probability and quantile calibration pillars
underlying Efron's nonparametric bootstrap:

1. **Almost-sure empirical Lindeberg condition and empirical covariance convergence**:
   for a pairwise independent, identically distributed sequence `(X i)_{i ∈ ℕ}` in a real Banach
   space `E` with `X 0 ∈ L²(P)`, Etemadi's strong law of large numbers and dominated convergence
   imply that for `P`-almost every `ω`, simultaneously for all `ε > 0`, the empirical Lindeberg
   tail sum `n⁻¹ ∑_{i < n} ‖X i ω - X̄_n ω‖² 1_{‖X i ω - X̄_n ω‖ > ε √n}` converges to `0` as
   `n → ∞` (`PaperLib.ProbabilityTheory.ae_tendsto_empiricalLindeberg`). Likewise, for scalar
   observables `f, g` with `f ∘ X 0, g ∘ X 0 ∈ L²(P)`, the sample covariance converges `P`-almost
   surely to `cov[f ∘ X 0, g ∘ X 0; P]` (`PaperLib.ProbabilityTheory.ae_tendsto_sampleCov`).
2. **Uniform index resampling and conditional quantile measurability**:
   given mutually independent uniform random indices `ι : κ → Ω' → Fin n` on `(Ω', P')` (`0 < n`),
   the resampled variables `ξ k ω' := x (ι k ω')` are mutually independent with common marginal
   law equal to the canonical empirical measure
   `(TauCeti.Probability.empiricalMeasureOfFintype x : Measure 𝒳)`, joint product law
   `Measure.pi (fun _ ↦ (TauCeti.Probability.empiricalMeasureOfFintype x : Measure 𝒳))`, and
   Bochner expectation `n⁻¹ • ∑ j, v j`; moreover, for any jointly measurable `W : Ω × Ω' → ℝ`,
   the conditional quantile map `ω ↦ (P'.map (fun ω' ↦ W (ω, ω'))).quantile t` is measurable
   (`PaperLib.ProbabilityTheory.measurable_quantile_map_snd`).
3. **Shorack quantile convergence and bootstrap level-`α` calibration**:
   pointwise convergence of CDFs to a limit law `μ` strictly increasing to the right of
   `μ.quantile t` implies convergence of quantiles at `t`
   (`PaperLib.ProbabilityTheory.tendsto_quantile_of_tendsto_cdf`); combining this with Slutsky's
   theorem yields almost-sure quantile consistency, shifted distributional convergence, and
   asymptotic rejection probability `α` for bootstrap tests
   (`PaperLib.ProbabilityTheory.ae_tendsto_quantile_and_tendsto_measureReal_gt`), accompanied by
   non-degenerate weighted chi-squared and degenerate `Measure.dirac 0` sharpness witnesses.

## Main declarations

* `PaperLib.ProbabilityTheory.empiricalLindeberg`,
  `PaperLib.ProbabilityTheory.ae_tendsto_empiricalLindeberg`,
  `PaperLib.ProbabilityTheory.sampleCov`, `PaperLib.ProbabilityTheory.ae_tendsto_sampleCov`:
  almost-sure empirical Lindeberg tail vanishing and sample covariance convergence.
* `PaperLib.ProbabilityTheory.iIndepFun_comp_uniformIndex`,
  `PaperLib.ProbabilityTheory.hasLaw_comp_uniformIndex`,
  `PaperLib.ProbabilityTheory.map_pi_comp_uniformIndex`,
  `PaperLib.ProbabilityTheory.integrable_comp_uniformIndex`,
  `PaperLib.ProbabilityTheory.integral_comp_uniformIndex`,
  `PaperLib.ProbabilityTheory.measurable_map_snd`,
  `PaperLib.ProbabilityTheory.measurable_quantile_map_snd`: uniform selection resampling and
  conditional quantile measurability.
* `PaperLib.ProbabilityTheory.tendsto_quantile_of_tendsto_cdf`,
  `PaperLib.ProbabilityTheory.tendsto_quantile_of_tendsto_cdf_of_strictMonoOn_Ici`,
  `PaperLib.ProbabilityTheory.ae_tendsto_quantile_of_tendsto_kolmogorovCdfDist`,
  `PaperLib.ProbabilityTheory.ae_tendsto_quantile_and_tendsto_measureReal_gt`: Shorack quantile
  convergence and bootstrap level-`α` calibration.
* `PaperLib.ProbabilityTheory.exists_not_tendsto_measureReal_gt_of_dirac`: degenerate Dirac
  calibration sharpness witness.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Almost-sure empirical Lindeberg condition and sample covariance -/

section EmpiricalLindeberg

/-- Empirical Lindeberg tail sum
`(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if ε * √n < ‖X i ω - X̄_n ω‖ then ‖X i ω - X̄_n ω‖ ^ 2 else 0`
for a sequence `X : ℕ → Ω → E` in a normed space `E`. -/
noncomputable def empiricalLindeberg {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : ℕ → Ω → E) (n : ℕ) (ε : ℝ) (ω : Ω) : ℝ :=
  let m := (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, X j ω
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
    if ε * Real.sqrt n < ‖X i ω - m‖ then ‖X i ω - m‖ ^ 2 else 0

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.empiricalLindeberg`. -/
theorem empiricalLindeberg_apply {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : ℕ → Ω → E) (n : ℕ) (ε : ℝ) (ω : Ω) :
    empiricalLindeberg X n ε ω =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        if ε * Real.sqrt n < ‖X i ω - (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, X j ω‖ then
          ‖X i ω - (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, X j ω‖ ^ 2
        else 0 := by
  rfl

private lemma empiricalLindeberg_sub_const {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : ℕ → Ω → E) (c : E) {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) (ω : Ω) :
    empiricalLindeberg (fun i ω' ↦ X i ω' - c) n ε ω = empiricalLindeberg X n ε ω := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hmean :
      (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, (X j ω - c) =
        ((n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, X j ω) - c := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℝ n c, smul_sub, smul_smul, inv_mul_cancel₀ hn0, one_smul]
  simp only [empiricalLindeberg_apply, hmean, sub_sub_sub_cancel_right]

/-- **Almost-sure empirical Lindeberg condition in a Banach space**: if `(X i)_{i ∈ ℕ}` are
pairwise independent, identically distributed random elements in a real Banach space `E` with
`MemLp (X 0) 2 P`, then for `P`-almost every `ω`, simultaneously for every real `ε > 0`,
`empiricalLindeberg X n ε ω → 0` as `n → ∞`. -/
theorem ae_tendsto_empiricalLindeberg {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] {X : ℕ → Ω → E} (hX2 : MemLp (X 0) 2 P)
    (hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) X))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ empiricalLindeberg X n ε ω) atTop (𝓝 0) := by
  let μ₀ : E := ∫ ω, X 0 ω ∂P
  let Y : ℕ → Ω → E := fun i ω ↦ X i ω - μ₀
  have hY_meas : Measurable (fun x : E ↦ x - μ₀) :=
    (continuous_id.sub continuous_const).measurable
  have hY_int : Integrable (Y 0) P := (hX2.integrable one_le_two).sub (integrable_const μ₀)
  have hY_mean : ∫ ω, Y 0 ω ∂P = 0 := by
    dsimp only [Y, μ₀]
    rw [integral_sub (hX2.integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  have hY2 : MemLp (Y 0) 2 P := hX2.sub (memLp_const μ₀)
  have hY_indep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) Y) := fun i j hij ↦
    (hindep hij).comp hY_meas hY_meas
  have hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i ↦
    (hident i).comp hY_meas
  have hsl0 : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω)
      atTop (𝓝 0) := by
    simpa only [hY_mean] using strong_law_ae Y hY_int hY_indep hY_ident
  let trunc (m i : ℕ) (ω : Ω) : ℝ :=
    if (m : ℝ) / 2 < ‖Y i ω‖ then ‖Y i ω‖ ^ 2 else 0
  have htrunc_meas (m : ℕ) :
      Measurable (fun x : E ↦ if (m : ℝ) / 2 < ‖x‖ then ‖x‖ ^ 2 else 0) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_norm)
      (by fun_prop) measurable_const
  have htrunc_int (m : ℕ) : Integrable (trunc m 0) P := by
    refine hY2.norm.integrable_sq.mono'
      ((htrunc_meas m).comp_aemeasurable hY2.aemeasurable).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    dsimp only [trunc]
    split_ifs <;> simp
  have hsl_m (m : ℕ) :
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, trunc m i ω)
        atTop (𝓝 (∫ ω', trunc m 0 ω' ∂P)) := by
    simpa only [smul_eq_mul] using
      strong_law_ae (trunc m) (htrunc_int m)
        (fun i j hij ↦ (hY_indep hij).comp (htrunc_meas m) (htrunc_meas m))
        (fun i ↦ (hY_ident i).comp (htrunc_meas m))
  have hE_lim : Tendsto (fun m : ℕ ↦ ∫ ω', trunc m 0 ω' ∂P) atTop (𝓝 0) := by
    have hpt : ∀ ω', Tendsto (fun m : ℕ ↦ trunc m 0 ω') atTop (𝓝 0) := by
      intro ω'
      obtain ⟨M, hM⟩ := exists_nat_gt (2 * ‖Y 0 ω'‖)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop M] with m hm
      have hle : ‖Y 0 ω'‖ ≤ (m : ℝ) / 2 := by
        have hm' : (M : ℝ) ≤ m := Nat.cast_le.mpr hm
        linarith
      simp [trunc, not_lt.mpr hle]
    simpa using tendsto_integral_of_dominated_convergence (fun ω' ↦ ‖Y 0 ω'‖ ^ 2)
      (fun m ↦ (htrunc_int m).aestronglyMeasurable) hY2.norm.integrable_sq
      (fun m ↦ .of_forall fun ω' ↦ by
        dsimp only [trunc]
        split_ifs <;> simp)
      (.of_forall hpt)
  filter_upwards [hsl0, ae_all_iff.mpr hsl_m] with ω hω0 hωm
  intro ε hε
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (f := fun n ↦ ‖empiricalLindeberg X n ε ω‖)
    (g := fun n ↦ empiricalLindeberg X n ε ω) (fun _ ↦ norm_nonneg _) ?_ ?_
  · intro n
    rw [Real.norm_of_nonneg]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨m, hm_ge1, hmE⟩ :=
    (eventually_ge_atTop 1 |>.and
      (hE_lim.eventually (gt_mem_nhds (by positivity : 0 < δ / 8)))).exists
  let yBar (n : ℕ) : E := (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, Y j ω
  have hnorm_lim : Tendsto (fun n ↦ ‖yBar n‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hω0
  have hev_mean : ∀ᶠ n in atTop, ‖yBar n‖ ≤ 1 / 2 :=
    hnorm_lim.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  have hev_mean_sq : ∀ᶠ n in atTop, 2 * ‖yBar n‖ ^ 2 < δ / 4 := by
    have hsq : Tendsto (fun n ↦ 2 * ‖yBar n‖ ^ 2) atTop (𝓝 0) := by
      simpa using (hnorm_lim.pow 2).const_mul 2
    exact hsq.eventually (gt_mem_nhds (by positivity))
  have hev_sqrt : ∀ᶠ n : ℕ in atTop, (m : ℝ) ≤ ε * Real.sqrt n := by
    have hsqrt : Tendsto (fun n : ℕ ↦ ε * Real.sqrt n) atTop atTop :=
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).congr
        fun n : ℕ ↦ (Real.sqrt_eq_rpow (n : ℝ)).symm).const_mul_atTop hε
    exact hsqrt.eventually_ge_atTop (m : ℝ)
  have hev_slln : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, trunc m i ω < δ / 4 := by
    have hlt : ∫ ω', trunc m 0 ω' ∂P < δ / 4 := by linarith
    exact (hωm m).eventually (gt_mem_nhds hlt)
  filter_upwards [eventually_ge_atTop 1, hev_mean, hev_mean_sq, hev_sqrt, hev_slln] with
    n hn1 hy_half hy_sq h_sqrt h_slln
  rw [← empiricalLindeberg_sub_const X μ₀ hn1 ε ω, empiricalLindeberg_apply, Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity))]
  change (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      (if ε * Real.sqrt n < ‖Y i ω - yBar n‖ then ‖Y i ω - yBar n‖ ^ 2 else 0) < δ
  have hterm (i : ℕ) :
      (if ε * Real.sqrt n < ‖Y i ω - yBar n‖ then ‖Y i ω - yBar n‖ ^ 2 else 0) ≤
        2 * trunc m i ω + 2 * ‖yBar n‖ ^ 2 := by
    split_ifs with hgt
    · have htri : ‖Y i ω - yBar n‖ ≤ ‖Y i ω‖ + ‖yBar n‖ := norm_sub_le _ _
      have hm_lt : (m : ℝ) / 2 < ‖Y i ω‖ := by
        have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm_ge1
        linarith
      have htrunc_eq : trunc m i ω = ‖Y i ω‖ ^ 2 := by simp [trunc, hm_lt]
      rw [htrunc_eq]
      have hsq_le : ‖Y i ω - yBar n‖ ^ 2 ≤ 2 * ‖Y i ω‖ ^ 2 + 2 * ‖yBar n‖ ^ 2 := by
        nlinarith [norm_nonneg (Y i ω - yBar n), norm_nonneg (Y i ω), norm_nonneg (yBar n),
          sq_nonneg (‖Y i ω‖ - ‖yBar n‖)]
      exact hsq_le
    · positivity
  have hsum_le :
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          (if ε * Real.sqrt n < ‖Y i ω - yBar n‖ then ‖Y i ω - yBar n‖ ^ 2 else 0) ≤
        2 * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, trunc m i ω) + 2 * ‖yBar n‖ ^ 2 := by
    calc
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          (if ε * Real.sqrt n < ‖Y i ω - yBar n‖ then ‖Y i ω - yBar n‖ ^ 2 else 0)
          ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (2 * trunc m i ω + 2 * ‖yBar n‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
      _ = 2 * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, trunc m i ω) + 2 * ‖yBar n‖ ^ 2 := by
            have hn0 : (n : ℝ) ≠ 0 := by positivity
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← Finset.mul_sum]
            field_simp [hn0]
  linarith

/-- Sample covariance
`(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (f (X i ω) - f̄_n ω) * (g (X i ω) - ḡ_n ω)`
of two real observables `f, g : 𝒳 → ℝ` along a sequence `X : ℕ → Ω → 𝒳`. -/
noncomputable def sampleCov {Ω 𝒳 : Type*} (X : ℕ → Ω → 𝒳) (f g : 𝒳 → ℝ) (n : ℕ) (ω : Ω) :
    ℝ :=
  let mf := (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, f (X j ω)
  let mg := (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, g (X j ω)
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (f (X i ω) - mf) * (g (X i ω) - mg)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.sampleCov`. -/
theorem sampleCov_apply {Ω 𝒳 : Type*} (X : ℕ → Ω → 𝒳) (f g : 𝒳 → ℝ) (n : ℕ) (ω : Ω) :
    sampleCov X f g n ω =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        (f (X i ω) - (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, f (X j ω)) *
          (g (X i ω) - (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, g (X j ω)) := by
  rfl

private lemma sampleCov_eq_average_sub {Ω 𝒳 : Type*} (X : ℕ → Ω → 𝒳) (f g : 𝒳 → ℝ)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    sampleCov X f g n ω =
      ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (X i ω) * g (X i ω)) -
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (X i ω)) *
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  let mf := (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, f (X j ω)
  let mg := (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, g (X j ω)
  have hsum :
      ∑ i ∈ Finset.range n, (f (X i ω) - mf) * (g (X i ω) - mg) =
        (∑ i ∈ Finset.range n, f (X i ω) * g (X i ω)) -
          mg * (∑ i ∈ Finset.range n, f (X i ω)) -
          mf * (∑ i ∈ Finset.range n, g (X i ω)) + (n : ℝ) * (mf * mg) := by
    calc
      ∑ i ∈ Finset.range n, (f (X i ω) - mf) * (g (X i ω) - mg)
          = ∑ i ∈ Finset.range n,
              (f (X i ω) * g (X i ω) - mg * f (X i ω) - mf * g (X i ω) + mf * mg) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i ∈ Finset.range n, f (X i ω) * g (X i ω)) -
            mg * (∑ i ∈ Finset.range n, f (X i ω)) -
            mf * (∑ i ∈ Finset.range n, g (X i ω)) + (n : ℝ) * (mf * mg) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
  rw [sampleCov_apply]
  change (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (f (X i ω) - mf) * (g (X i ω) - mg) =
    ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (X i ω) * g (X i ω)) - mf * mg
  rw [hsum]
  dsimp only [mf, mg]
  field_simp [hn0]
  ring

/-- **Almost-sure sample covariance convergence**: for pairwise independent, identically
distributed random elements `(X i)_{i ∈ ℕ}` and measurable `f, g : 𝒳 → ℝ` with
`MemLp (f ∘ X 0) 2 P` and `MemLp (g ∘ X 0) 2 P`, `sampleCov X f g n ω` converges `P`-almost
surely to `cov[f ∘ X 0, g ∘ X 0; P]`. -/
theorem ae_tendsto_sampleCov {Ω 𝒳 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace 𝒳] {X : ℕ → Ω → 𝒳}
    (hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) X))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {f g : 𝒳 → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf2 : MemLp (f ∘ X 0) 2 P) (hg2 : MemLp (g ∘ X 0) 2 P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ sampleCov X f g n ω) atTop
      (𝓝 cov[f ∘ X 0, g ∘ X 0; P]) := by
  have hsl_f := strong_law_ae (fun i ω ↦ f (X i ω)) (hf2.integrable one_le_two)
    (fun i j hij ↦ (hindep hij).comp hf hf) (fun i ↦ (hident i).comp hf)
  have hsl_g := strong_law_ae (fun i ω ↦ g (X i ω)) (hg2.integrable one_le_two)
    (fun i j hij ↦ (hindep hij).comp hg hg) (fun i ↦ (hident i).comp hg)
  have hsl_fg := strong_law_ae (fun i ω ↦ f (X i ω) * g (X i ω)) (hf2.integrable_mul hg2)
    (fun i j hij ↦ (hindep hij).comp (hf.mul hg) (hf.mul hg))
    (fun i ↦ (hident i).comp (hf.mul hg))
  filter_upwards [hsl_f, hsl_g, hsl_fg] with ω hωf hωg hωfg
  simp only [smul_eq_mul] at hωf hωg hωfg
  rw [covariance_eq_sub hf2 hg2]
  refine (hωfg.sub (hωf.mul hωg)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (sampleCov_eq_average_sub X f g hn ω).symm

end EmpiricalLindeberg

/-! ### Section 2: Uniform selection resampling and conditional quantile measurability -/

section UniformResampling

/-- Composing mutually independent random indices `ι : κ → Ω' → Fin n` with any sample tuple
`x : Fin n → 𝒳` preserves mutual independence under `P'`. -/
theorem iIndepFun_comp_uniformIndex {n : ℕ} {κ Ω' 𝒳 : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [MeasurableSpace 𝒳]
    {ι : κ → Ω' → Fin n} (hindep : iIndepFun ι P') (x : Fin n → 𝒳) :
    iIndepFun (fun k ω' ↦ x (ι k ω')) P' :=
  hindep.comp (fun _ ↦ x) (fun _ ↦ measurable_of_finite x)

/-- If `ι : Ω' → Fin n` (`0 < n`) assigns probability `n⁻¹` to every `j : Fin n`, then
`ω' ↦ x (ι ω')` has law `(TauCeti.Probability.empiricalMeasureOfFintype x : Measure 𝒳)` under
`P'`. -/
theorem hasLaw_comp_uniformIndex {n : ℕ} [NeZero n] {Ω' 𝒳 : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [MeasurableSpace 𝒳]
    {ι : Ω' → Fin n} (hmeas : Measurable ι)
    (hunif : ∀ j : Fin n, P' {ω' | ι ω' = j} = (n : ℝ≥0∞)⁻¹) (x : Fin n → 𝒳) :
    HasLaw (fun ω' ↦ x (ι ω'))
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure 𝒳) P' := by
  classical
  refine ⟨(measurable_of_finite x).comp_aemeasurable hmeas.aemeasurable, ?_⟩
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply (f := fun ω' ↦ x (ι ω')) ((measurable_of_finite x).comp hmeas) hA,
    TauCeti.Probability.empiricalMeasureOfFintype_apply hA, Fintype.card_fin]
  have hpre : (fun ω' ↦ x (ι ω')) ⁻¹' A =
      ⋃ j ∈ Finset.univ.filter (fun j : Fin n ↦ x j ∈ A), {ω' | ι ω' = j} := by
    ext ω'
    simp only [mem_preimage, Finset.mem_filter, Finset.mem_univ, true_and, mem_iUnion,
      exists_prop, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨ι ω', h, rfl⟩, fun ⟨_, hj, hι⟩ ↦ hι ▸ hj⟩
  rw [hpre, measure_biUnion_finset]
  · simp_rw [hunif]
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj <;> simp [hj]
  · intro i _ j _ hij
    exact Set.disjoint_left.mpr fun ω' h1 h2 ↦ hij (h1.symm.trans h2)
  · intro j _
    exact hmeas (measurableSet_singleton j)

/-- Joint law of `(ω' ↦ fun k : κ ↦ x (ι k ω'))` under mutually independent uniform selection
indices `ι : κ → Ω' → Fin n` (`0 < n`) equals the product measure
`Measure.pi (fun _ : κ ↦ (TauCeti.Probability.empiricalMeasureOfFintype x : Measure 𝒳))`. -/
theorem map_pi_comp_uniformIndex {n : ℕ} [NeZero n] {κ Ω' 𝒳 : Type*} [Fintype κ]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace 𝒳]
    {ι : κ → Ω' → Fin n} (hmeas : ∀ k, Measurable (ι k)) (hindep : iIndepFun ι P')
    (hunif : ∀ k (j : Fin n), P' {ω' | ι k ω' = j} = (n : ℝ≥0∞)⁻¹) (x : Fin n → 𝒳) :
    P'.map (fun ω' (k : κ) ↦ x (ι k ω')) =
      Measure.pi (fun _ : κ ↦ (TauCeti.Probability.empiricalMeasureOfFintype x : Measure 𝒳)) := by
  have hξ_indep := iIndepFun_comp_uniformIndex hindep x
  have hξ_law (k : κ) := hasLaw_comp_uniformIndex (hmeas k) (hunif k) x
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun k ↦ (hξ_law k).aemeasurable).mp hξ_indep]
  congr 1
  funext k
  exact (hξ_law k).map_eq

/-- For any normed group `E` and tuple `v : Fin n → E`, `ω' ↦ v (ι ω')` is Bochner integrable
under `P'`. -/
theorem integrable_comp_uniformIndex {n : ℕ} {Ω' E : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsFiniteMeasure P'] [NormedAddCommGroup E]
    {ι : Ω' → Fin n} (hmeas : Measurable ι) (v : Fin n → E) :
    Integrable (fun ω' ↦ v (ι ω')) P' := by
  have hsum : (fun ω' ↦ v (ι ω')) =
      fun ω' ↦ ∑ j : Fin n, ({ω' | ι ω' = j}).indicator (fun _ ↦ v j) ω' := by
    ext ω'
    rw [Finset.sum_eq_single (ι ω')]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [hsum]
  exact integrable_finsetSum Finset.univ fun j _ ↦
    (integrable_const (v j)).indicator (hmeas (measurableSet_singleton j))

/-- Under a uniform selection index `ι : Ω' → Fin n`, the Bochner expectation of `ω' ↦ v (ι ω')`
equals the sample average `(n : ℝ)⁻¹ • ∑ j : Fin n, v j`. -/
theorem integral_comp_uniformIndex {n : ℕ} {Ω' E : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ι : Ω' → Fin n} (hmeas : Measurable ι)
    (hunif : ∀ j : Fin n, P' {ω' | ι ω' = j} = (n : ℝ≥0∞)⁻¹) (v : Fin n → E) :
    ∫ ω', v (ι ω') ∂P' = (n : ℝ)⁻¹ • ∑ j : Fin n, v j := by
  have hsum : (fun ω' ↦ v (ι ω')) =
      fun ω' ↦ ∑ j : Fin n, (ι ⁻¹' {j}).indicator (fun _ ↦ v j) ω' := by
    ext ω'
    rw [Finset.sum_eq_single (ι ω')]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [hsum, integral_finsetSum Finset.univ fun j _ ↦
    (integrable_const (v j)).indicator (hmeas (measurableSet_singleton j))]
  have hterm (j : Fin n) :
      ∫ ω', (ι ⁻¹' {j}).indicator (fun _ ↦ v j) ω' ∂P' = (n : ℝ)⁻¹ • v j := by
    rw [integral_indicator_const (v j) (hmeas (measurableSet_singleton j)), Measure.real]
    change (P' {ω' | ι ω' = j}).toReal • v j = (n : ℝ)⁻¹ • v j
    rw [hunif j, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hterm, ← Finset.smul_sum]

/-- For a jointly measurable map `W : Ω × Ω' → 𝒳` and a probability measure `P'` on `Ω'`,
`ω ↦ P'.map (fun ω' ↦ W (ω, ω'))` is measurable into `Measure 𝒳`. -/
theorem measurable_map_snd {Ω Ω' 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace 𝒳] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω × Ω' → 𝒳} (hW : Measurable W) :
    Measurable fun ω : Ω ↦ P'.map (fun ω' ↦ W (ω, ω')) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have hsec : (fun ω : Ω ↦ (P'.map (fun ω' ↦ W (ω, ω'))) A) =
      fun ω : Ω ↦ P' {ω' | (ω, ω') ∈ W ⁻¹' A} := by
    ext ω
    exact Measure.map_apply (hW.comp measurable_prodMk_left) hA
  rw [hsec]
  exact (ProbabilityTheory.Kernel.const Ω P').measurable_kernel_prodMk_left (hW hA)

/-- For a jointly measurable map `W : Ω × Ω' → ℝ`, a probability measure `P'` on `Ω'`, and any
level `t : ℝ`, the conditional quantile `ω ↦ (P'.map (fun ω' ↦ W (ω, ω'))).quantile t` is
measurable. -/
theorem measurable_quantile_map_snd {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {W : Ω × Ω' → ℝ} (hW : Measurable W) (t : ℝ) :
    Measurable fun ω : Ω ↦ (P'.map (fun ω' ↦ W (ω, ω'))).quantile t := by
  have hprob (ω : Ω) : IsProbabilityMeasure (P'.map (fun ω' ↦ W (ω, ω'))) :=
    (Measure.isProbabilityMeasure_map_iff (hW.comp measurable_prodMk_left).aemeasurable).mpr
      inferInstance
  by_cases ht_le0 : t ≤ 0
  · simp_rw [Measure.quantile_of_nonpos _ ht_le0]
    exact measurable_const
  by_cases ht_gt1 : 1 < t
  · simp_rw [Measure.quantile_of_one_lt _ ht_gt1]
    exact measurable_const
  have ht0 : 0 < t := lt_of_not_ge ht_le0
  have ht_le1 : t ≤ 1 := le_of_not_gt ht_gt1
  rcases eq_or_lt_of_le ht_le1 with rfl | ht1
  · apply measurable_of_Iic
    intro x
    have hcdf_meas (y : ℝ) :
        Measurable fun ω : Ω ↦ cdf (P'.map (fun ω' ↦ W (ω, ω'))) y := by
      have heq : (fun ω : Ω ↦ cdf (P'.map (fun ω' ↦ W (ω, ω'))) y) =
          fun ω ↦ ((P'.map (fun ω' ↦ W (ω, ω'))) (Iic y)).toReal := by
        ext ω
        rw [cdf_eq_real, Measure.real]
      rw [heq]
      exact ((Measure.measurable_coe measurableSet_Iic).comp (measurable_map_snd hW)).ennreal_toReal
    have hset :
        (fun ω : Ω ↦ (P'.map (fun ω' ↦ W (ω, ω'))).quantile 1) ⁻¹' Iic x =
          {ω : Ω | 1 ≤ cdf (P'.map (fun ω' ↦ W (ω, ω'))) x} ∪
            ((⋂ q : ℚ, {ω : Ω | cdf (P'.map (fun ω' ↦ W (ω, ω'))) q < 1}) ∩
              {_ω : Ω | (0 : ℝ) ≤ x}) := by
      ext ω
      let μ := P'.map (fun ω' ↦ W (ω, ω'))
      let _ : IsProbabilityMeasure μ := hprob ω
      simp only [mem_preimage, mem_Iic, mem_union, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      constructor
      · intro hq
        by_cases hemp : {y : ℝ | 1 ≤ cdf μ y}.Nonempty
        · left
          have hmem : μ.quantile 1 ∈ {y : ℝ | 1 ≤ cdf μ y} := by
            rw [Measure.quantile_def]
            let s₀ := sInf {y : ℝ | 1 ≤ cdf μ y}
            have hbdd := Measure.bddBelow_setOf_le_cdf μ zero_lt_one
            have hrc := (cdf μ).right_continuous s₀
            by_contra hnot
            simp only [mem_ofPred_eq, not_le] at hnot
            obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hrc
              ((1 - cdf μ s₀) / 2) (by linarith)
            obtain ⟨y, hy1, hylt⟩ := exists_lt_of_csInf_lt hemp (lt_add_of_pos_right s₀ hδ_pos)
            have hle_s0 : s₀ ≤ y := csInf_le hbdd hy1
            have hdist := hδ hle_s0
              (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle_s0)]; linarith)
            rw [Real.dist_eq, abs_lt] at hdist
            linarith [show (1 : ℝ) ≤ cdf μ y from hy1]
          exact hmem.trans (monotone_cdf μ hq)
        · right
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          have hq0 : μ.quantile 1 = 0 := by
            rw [Measure.quantile_def, hemp, Real.sInf_empty]
          refine ⟨fun q ↦ ?_, hq0 ▸ hq⟩
          by_contra! hge
          have hmem : (q : ℝ) ∈ {y : ℝ | 1 ≤ cdf μ y} := hge
          rw [hemp] at hmem
          exact hmem
      · rintro (hx1 | ⟨h_all_lt, hx0⟩)
        · rw [Measure.quantile_def]
          exact csInf_le (Measure.bddBelow_setOf_le_cdf μ zero_lt_one) hx1
        · have hemp : {y : ℝ | 1 ≤ cdf μ y} = ∅ := by
            ext y
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
            obtain ⟨q, hq⟩ := exists_rat_gt y
            exact (monotone_cdf μ hq.le).trans_lt (h_all_lt q)
          rw [Measure.quantile_def, hemp, Real.sInf_empty]
          exact hx0
    rw [hset]
    exact (measurableSet_le measurable_const (hcdf_meas x)).union
      ((MeasurableSet.iInter fun q : ℚ ↦ measurableSet_lt (hcdf_meas q) measurable_const).inter
        (MeasurableSet.const (p := (0 : ℝ) ≤ x)))
  · exact (Measure.measurable_quantile_cdf_family _ (measurable_map_snd hW) hprob).comp
      (measurable_id.prodMk
        (measurable_const : Measurable fun _ : Ω ↦ (⟨t, ⟨ht0, ht1⟩⟩ : Ioo (0 : ℝ) 1)))

end UniformResampling

/-! ### Section 3: Shorack quantile convergence and bootstrap level-`α` calibration -/

section BootstrapCalibration

/-- **Shorack quantile convergence**: if `μ` and `(νs n)_{n ∈ ℕ}` are Borel measures on `ℝ`,
`t ∈ Ioo (0 : ℝ) 1` satisfies `t < cdf μ (μ.quantile t + ε)` for every `ε > 0`, and
`cdf (νs n) x → cdf μ x` for every `x : ℝ`, then `(νs n).quantile t → μ.quantile t` as `n → ∞`.
-/
theorem tendsto_quantile_of_tendsto_cdf {μ : Measure ℝ} {νs : ℕ → Measure ℝ} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1)
    (hstrict : ∀ ε : ℝ, 0 < ε → t < cdf μ (μ.quantile t + ε))
    (hcdf : ∀ x : ℝ, Tendsto (fun n ↦ cdf (νs n) x) atTop (𝓝 (cdf μ x))) :
    Tendsto (fun n ↦ (νs n).quantile t) atTop (𝓝 (μ.quantile t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let q := μ.quantile t
  have hlo : cdf μ (q - ε / 2) < t :=
    (Measure.lt_quantile_iff μ ht0 ht1).mp (sub_lt_self q (half_pos hε))
  have hhi : t < cdf μ (q + ε / 2) := hstrict (ε / 2) (half_pos hε)
  filter_upwards [(hcdf (q - ε / 2)).eventually (gt_mem_nhds hlo),
    (hcdf (q + ε / 2)).eventually (lt_mem_nhds hhi)] with n hn_lo hn_hi
  have hq_lo : q - ε / 2 < (νs n).quantile t :=
    (Measure.lt_quantile_iff (νs n) ht0 ht1).mpr hn_lo
  have hq_hi : (νs n).quantile t ≤ q + ε / 2 :=
    (Measure.quantile_le_iff (νs n) ht0 ht1).mpr hn_hi.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Specialization of `PaperLib.ProbabilityTheory.tendsto_quantile_of_tendsto_cdf` when
`cdf μ 0 = 0` and `cdf μ` is strictly increasing on `Set.Ici 0`. -/
theorem tendsto_quantile_of_tendsto_cdf_of_strictMonoOn_Ici {μ : Measure ℝ}
    (h0 : cdf μ 0 = 0)
    (hmono : StrictMonoOn (cdf μ) (Set.Ici 0))
    {νs : ℕ → Measure ℝ} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1)
    (hcdf : ∀ x : ℝ, Tendsto (fun n ↦ cdf (νs n) x) atTop (𝓝 (cdf μ x))) :
    Tendsto (fun n ↦ (νs n).quantile t) atTop (𝓝 (μ.quantile t)) := by
  refine tendsto_quantile_of_tendsto_cdf ht0 ht1 (fun ε hε ↦ ?_) hcdf
  have hq_nonneg : 0 ≤ μ.quantile t := by
    by_contra! hneg
    have hle : cdf μ (μ.quantile t) ≤ 0 := h0 ▸ monotone_cdf μ hneg.le
    linarith [Measure.le_cdf_quantile μ ht1]
  have hlt := hmono hq_nonneg (by linarith : 0 ≤ μ.quantile t + ε) (by linarith)
  exact (Measure.le_cdf_quantile μ ht1).trans_lt hlt

/-- **Almost-sure quantile consistency from uniform CDF convergence**: if `μ` is atomless with
`cdf μ 0 = 0` and `StrictMonoOn (cdf μ) (Set.Ici 0)`, and
`kolmogorovCdfDist (cdf (Q n ω)) (cdf μ) → 0` for `P`-almost every `ω`, then
`(Q n ω).quantile (1 - α) → μ.quantile (1 - α)` for `P`-almost every `ω` and all `α ∈ (0, 1)`. -/
theorem ae_tendsto_quantile_of_tendsto_kolmogorovCdfDist {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ}
    (h0 : cdf μ 0 = 0) (hmono : StrictMonoOn (cdf μ) (Set.Ici 0))
    {Q : ℕ → Ω → Measure ℝ}
    (hunif : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ kolmogorovCdfDist (cdf (Q n ω)) (cdf μ)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ α : ℝ, 0 < α → α < 1 →
      Tendsto (fun n ↦ (Q n ω).quantile (1 - α)) atTop (𝓝 (μ.quantile (1 - α))) := by
  filter_upwards [hunif] with ω hω
  intro α hα0 hα1
  refine tendsto_quantile_of_tendsto_cdf_of_strictMonoOn_Ici h0 hmono
    (sub_pos.mpr hα1) (sub_lt_self 1 hα0) fun x ↦ ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hω
  rw [Real.norm_eq_abs]
  exact abs_sub_le_kolmogorovCdfDist
    (bddAbove_range_abs_cdf_sub (Q n ω) μ) x

/-- **Bootstrap level-`α` calibration**: if `V n →ᵈ μ` where `μ` is an atomless Borel probability
measure on `ℝ` with `cdf μ 0 = 0` and `StrictMonoOn (cdf μ) (Set.Ici 0)`, and the bootstrap
quantiles `c*_{n,α}(ω) := (Q n ω).quantile (1 - α)` are `P`-a.e. measurable and satisfy
`kolmogorovCdfDist (cdf (Q n ω)) (cdf μ) → 0` `P`-almost surely, then for every `α ∈ (0, 1)`:
1. `c*_{n,α}(ω) → μ.quantile (1 - α)` `P`-almost surely;
2. `V n - c*_{n,α}` converges in distribution to `μ.map (fun x ↦ x - μ.quantile (1 - α))`;
3. `P.real {ω | (Q n ω).quantile (1 - α) < V n ω} → α` as `n → ∞`. -/
theorem ae_tendsto_quantile_and_tendsto_measureReal_gt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (h0 : cdf μ 0 = 0)
    (hmono : StrictMonoOn (cdf μ) (Set.Ici 0))
    {V : ℕ → Ω → ℝ} {Q : ℕ → Ω → Measure ℝ}
    (hV : TendstoInDistribution V atTop id (fun _ ↦ P) μ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hc_meas : ∀ n, AEMeasurable (fun ω ↦ (Q n ω).quantile (1 - α)) P)
    (hunif : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ kolmogorovCdfDist (cdf (Q n ω)) (cdf μ)) atTop (𝓝 0)) :
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ (Q n ω).quantile (1 - α)) atTop (𝓝 (μ.quantile (1 - α)))) ∧
      TendstoInDistribution (fun n ω ↦ V n ω - (Q n ω).quantile (1 - α)) atTop
        (fun x : ℝ ↦ x - μ.quantile (1 - α)) (fun _ ↦ P) μ ∧
      Tendsto (fun n ↦ P.real {ω | (Q n ω).quantile (1 - α) < V n ω}) atTop (𝓝 α) := by
  let c : ℝ := μ.quantile (1 - α)
  let cStar (n : ℕ) (ω : Ω) : ℝ := (Q n ω).quantile (1 - α)
  have hae_q : ∀ᵐ ω ∂P, Tendsto (fun n ↦ cStar n ω) atTop (𝓝 c) := by
    filter_upwards [ae_tendsto_quantile_of_tendsto_kolmogorovCdfDist h0 hmono hunif] with ω hω
    exact hω α hα0 hα1
  have hprob_q : TendstoInMeasure P cStar atTop (fun _ ↦ c) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hc_meas n).aestronglyMeasurable) hae_q
  have hslutsky :
      TendstoInDistribution (fun n ω ↦ V n ω - cStar n ω) atTop (fun x : ℝ ↦ x - c)
        (fun _ ↦ P) μ := by
    have hneg : TendstoInMeasure P (fun n ω ↦ -cStar n ω) atTop (fun _ ↦ -c) := by
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      simpa only [Pi.neg_apply, neg_sub_neg, norm_neg, norm_sub_rev] using
        tendstoInMeasure_iff_norm.mp hprob_q ε hε
    have hslutsky' := hV.add_of_tendstoInMeasure_const hneg fun n ↦ (hc_meas n).neg
    have hfn_eq : (fun n ω ↦ V n ω - cStar n ω) = fun n ↦ V n + fun ω ↦ -cStar n ω := by
      funext n ω
      exact sub_eq_add_neg _ _
    have hlim_eq : (fun x : ℝ ↦ x - c) = fun ω : ℝ ↦ id ω + -c := by
      funext x
      exact sub_eq_add_neg _ _
    rwa [hfn_eq, hlim_eq]
  let μShift : Measure ℝ := μ.map (fun x : ℝ ↦ x - c)
  have hshift_noatom : NullSingletonClass μShift :=
    Measure.nullSingletonClass_map_of_injective (measurable_id.sub measurable_const)
      sub_left_injective
  have hcdf_shift_zero : cdf μShift 0 = 1 - α := by
    have hpre : (fun x : ℝ ↦ x - c) ⁻¹' Iic 0 = Iic c := by
      ext x
      simp
    rw [Measure.cdf_map μ (fun x : ℝ ↦ x - c) (by fun_prop), hpre, ← cdf_eq_real]
    exact Measure.cdf_quantile_of_noAtoms μ (sub_pos.mpr hα1) (sub_lt_self 1 hα0)
  have hslutsky_shift :
      TendstoInDistribution (fun n ω ↦ V n ω - cStar n ω) atTop id (fun _ ↦ P) μShift :=
    ⟨hslutsky.forall_aemeasurable, aemeasurable_id, by
      simpa [μShift, Measure.map_id] using hslutsky.tendsto⟩
  have : NullSingletonClass (μShift.map id) := by rwa [Measure.map_id]
  have hpolya := (tendstoInDistribution_iff_tendsto_sSup_abs_measureReal_le_sub
    (P' := μShift) hslutsky_shift.forall_aemeasurable aemeasurable_id).mp hslutsky_shift
  have hzero_lim :
      Tendsto (fun n ↦ P.real {ω | V n ω - cStar n ω ≤ 0}) atTop (𝓝 (1 - α)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hpolya
    rw [Real.norm_eq_abs]
    have hsub_eq :
        |(P.real {ω | V n ω - cStar n ω ≤ 0}) - (1 - α)| =
          |(P.real {ω | V n ω - cStar n ω ≤ 0}) - (μShift.real (Iic 0))| := by
      congr 2
      rw [← cdf_eq_real, hcdf_shift_zero]
    rw [hsub_eq]
    exact le_csSup (bddAbove_range_abs_measureReal_le_sub P μShift
      (fun ω ↦ V n ω - cStar n ω) id) ⟨0, rfl⟩
  have hrej_lim : Tendsto (fun n ↦ P.real {ω | cStar n ω < V n ω}) atTop (𝓝 α) := by
    have heq (n : ℕ) :
        P.real {ω | cStar n ω < V n ω} = 1 - P.real {ω | V n ω - cStar n ω ≤ 0} := by
      have hcompl : {ω | cStar n ω < V n ω} = {ω | V n ω - cStar n ω ≤ 0}ᶜ := by
        ext ω
        simp
      have hm : NullMeasurableSet {ω | V n ω - cStar n ω ≤ 0} P :=
        nullMeasurableSet_le ((hV.forall_aemeasurable n).sub (hc_meas n)) aemeasurable_const
      rw [hcompl, probReal_compl_eq_one_sub₀ hm]
    simp_rw [heq]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hzero_lim
  exact ⟨hae_q, hslutsky, hrej_lim⟩

end BootstrapCalibration

/-! ### Section 4: Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness for
`PaperLib.ProbabilityTheory.ae_tendsto_quantile_and_tendsto_measureReal_gt`:
using the non-degenerate geometric weighted chi-squared law `μ = weightedChiSqSeriesLaw (2⁻¹ ^ ·)`,
stationary `V n = id`, and `Q n ω = μ`, all hypotheses hold and the asymptotic rejection
probability equals `α` for every `α ∈ (0, 1)`. -/
private theorem exists_bootstrapCalibration_witness :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : NullSingletonClass μ)
      (V : ℕ → ℝ → ℝ) (Q : ℕ → ℝ → Measure ℝ),
      (∀ n ω, IsProbabilityMeasure (Q n ω)) ∧
      cdf μ 0 = 0 ∧
      StrictMonoOn (cdf μ) (Set.Ici 0) ∧
      TendstoInDistribution V atTop id (fun _ ↦ μ) μ ∧
      (∀ α ∈ Set.Ioo (0 : ℝ) 1,
        Tendsto (fun n ↦ μ.real {ω | (Q n ω).quantile (1 - α) < V n ω}) atTop (𝓝 α)) := by
  let lam : ℕ → ℝ := fun i ↦ ((1 : ℝ) / 2) ^ i
  have hlam0 : ∀ i, 0 ≤ lam i := fun _ ↦ by positivity
  have hlam_sum : Summable lam := summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hlam_pos : ∃ i, 0 < lam i := ⟨0, by norm_num [lam]⟩
  let μ : Measure ℝ := weightedChiSqSeriesLaw lam
  let _ : NullSingletonClass μ := nullSingletonClass_weightedChiSqSeriesLaw hlam0 hlam_sum hlam_pos
  let V : ℕ → ℝ → ℝ := fun _ x ↦ x
  let Q : ℕ → ℝ → Measure ℝ := fun _ _ ↦ μ
  refine ⟨μ, inferInstance, inferInstance, V, Q, fun _ _ ↦ inferInstance,
    cdf_weightedChiSqSeriesLaw_of_nonpos hlam0 hlam_sum hlam_pos le_rfl,
    strictMonoOn_cdf_weightedChiSqSeriesLaw hlam0 hlam_sum hlam_pos,
    tendstoInDistribution_const (μ' := μ) aemeasurable_id, fun α hα ↦ ?_⟩
  exact (ae_tendsto_quantile_and_tendsto_measureReal_gt
    (cdf_weightedChiSqSeriesLaw_of_nonpos hlam0 hlam_sum hlam_pos le_rfl)
    (strictMonoOn_cdf_weightedChiSqSeriesLaw hlam0 hlam_sum hlam_pos)
    (tendstoInDistribution_const (μ' := μ) aemeasurable_id) hα.1 hα.2
    (fun _ ↦ aemeasurable_const)
    (.of_forall fun _ ↦ by simp)).2.2

/-- Sharpness witness for
`PaperLib.ProbabilityTheory.ae_tendsto_quantile_and_tendsto_measureReal_gt`:
for the degenerate Dirac law `μ = Measure.dirac 0` (which fails `NullSingletonClass`), `V n = 0`,
and `Q n ω = Measure.dirac 0`, uniform CDF convergence holds identically (`0`), yet for every
`α ∈ (0, 1)` the rejection probability is `0 ≠ α`. -/
theorem exists_not_tendsto_measureReal_gt_of_dirac :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ)
      (V : ℕ → ℝ → ℝ) (Q : ℕ → ℝ → Measure ℝ),
      (∀ n ω, IsProbabilityMeasure (Q n ω)) ∧
      TendstoInDistribution V atTop id (fun _ ↦ μ) μ ∧
      (∀ ω, Tendsto (fun n ↦ kolmogorovCdfDist (cdf (Q n ω)) (cdf μ)) atTop (𝓝 0)) ∧
      ∀ α ∈ Set.Ioo (0 : ℝ) 1,
        ¬ Tendsto (fun n ↦ μ.real {ω | (Q n ω).quantile (1 - α) < V n ω}) atTop (𝓝 α) := by
  let μ : Measure ℝ := Measure.dirac 0
  let V : ℕ → ℝ → ℝ := fun _ _ ↦ 0
  let Q : ℕ → ℝ → Measure ℝ := fun _ _ ↦ Measure.dirac 0
  have hV : TendstoInDistribution V atTop id (fun _ ↦ μ) μ := by
    refine ⟨fun _ ↦ aemeasurable_const, aemeasurable_id, ?_⟩
    have hmap : μ.map (fun _ : ℝ ↦ (0 : ℝ)) = μ.map id := by
      rw [Measure.map_const, measure_univ, one_smul, Measure.map_id]
    simp_rw [V, hmap]
    exact tendsto_const_nhds
  refine ⟨μ, inferInstance, V, Q, fun _ _ ↦ inferInstance, hV,
    fun _ ↦ by simp [Q, μ], fun α hα hlim ↦ ?_⟩
  have hq : (Measure.dirac (0 : ℝ)).quantile (1 - α) = 0 :=
    Measure.quantile_dirac_zero (1 - α)
  have hzero : (fun n : ℕ ↦ μ.real {ω | (Q n ω).quantile (1 - α) < V n ω}) = fun _ ↦ 0 := by
    ext n
    simp [Q, V, hq]
  rw [hzero] at hlim
  have h0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  exact hα.1.ne (tendsto_nhds_unique h0 hlim)

end Witnesses

end PaperLib.ProbabilityTheory
