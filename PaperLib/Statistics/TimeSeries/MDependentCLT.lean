/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Statistics.TimeSeries.MixingMoments

import PaperLib.Probability.CentralLimitTheorem.CharFunApproximation
import PaperLib.Statistics.TimeSeries.MixingCLT

/-!
# Central Limit Theorem for Strictly Stationary $m$-Dependent Processes

This module defines $m$-dependence for $\mathbb{N}$-indexed stochastic processes on one-sided
past and future block $\sigma$-algebras (`PaperLib.ProbabilityTheory.IsProcessMDependent`),
establishes its equivalence with vanishing of the one-sided Rosenblatt strong ($\alpha$-) mixing
coefficient at lag $m + 1$ (and hence at all lags $k \ge m + 1$, giving $\alpha_X(n) = O(n^{-5})$
and finite truncation of the long-run covariance series), and proves the Central Limit Theorem for
strictly stationary $m$-dependent real processes covering both positive ($v > 0$) and degenerate
($v = 0$) long-run variances under standard Lean axioms, accompanied by a sharpness counterexample
on a `[Nontrivial]` probability space.

## Main definitions

- `PaperLib.ProbabilityTheory.IsProcessMDependent`: one-sided $m$-dependence for an
  $\mathbb{N}$-indexed stochastic process `X` with respect to `μ`.

## Main results

- `PaperLib.ProbabilityTheory.isProcessMDependent_iff_natProcessAlphaMixing_eq_zero`,
  `PaperLib.ProbabilityTheory.isProcessMDependent_zero_of_iIndepFun`,
  `PaperLib.ProbabilityTheory.IsProcessMDependent.mono`,
  `PaperLib.ProbabilityTheory.IsProcessMDependent.indep`,
  `PaperLib.ProbabilityTheory.IsProcessMDependent.indepFun_of_add_le`,
  `PaperLib.ProbabilityTheory.IsProcessMDependent.covariance_eq_zero_of_add_le`,
  `PaperLib.ProbabilityTheory.IsProcessMDependent.tsum_cov_eq_sum`,
  `PaperLib.ProbabilityTheory.IsProcessMDependent.natProcessAlphaMixing_eq_zero`,
  `PaperLib.ProbabilityTheory.IsProcessMDependent.isBigO_natProcessAlphaMixing`:
  characterizations, monotonicity, lag-covariance truncation, and polynomial $\alpha$-mixing decay.
- `PaperLib.ProbabilityTheory.IsProcessMDependent.tendstoInDistribution_sum_range_div`,
  `PaperLib.ProbabilityTheory.IsProcessMDependent.tendstoInDistribution_sum_Icc_div`,
  `PaperLib.ProbabilityTheory.IsProcessMDependent.tendstoInDistribution_sum_Icc_div_of_bdd`:
  Central Limit Theorems (`range N` and `Icc 1 N` forms, under $L^{12}$ or uniform boundedness)
  for centered strictly stationary $m$-dependent processes, covering both $v > 0$ and $v = 0$.
- `PaperLib.ProbabilityTheory.exists_not_tendstoInDistribution_stationary_without_mDependence`:
  sharpness counterexample showing failure of asymptotic normality without $m$-dependence on a
  `[Nontrivial]` probability space.

## References

- Patrick Billingsley, *Convergence of Probability Measures*, 2nd ed., John Wiley & Sons,
  New York, 1999, ISBN 0-471-19745-9, `doi:10.1002/9780470316962`.
- Peter J. Brockwell and Richard A. Davis, *Time Series: Theory and Methods*, Springer,
  New York, 1991, `doi:10.1007/978-1-4419-0320-4`.
- James Davidson, *Stochastic Limit Theory: An Introduction for Econometricians*,
  Oxford University Press, Oxford, 1994, `doi:10.1093/0198774036.001.0001`.
- Wassily Hoeffding and Herbert Robbins, *The central limit theorem for dependent random
  variables*, Duke Math. J. 15(3) (1948), 773–780, `doi:10.1215/s0012-7094-48-01568-3`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

section MDependentMixing

/-- A discrete-time stochastic process `X : ℕ → Ω → E` is `m`-dependent with respect to `μ` if
for every time `t : ℕ`, the past block $\sigma$-algebra `natPastSigma X t` and the future block
$\sigma$-algebra `natFutureSigma X (t + (m + 1))` are independent under `μ`. -/
@[expose]
def IsProcessMDependent {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (μ : Measure Ω) (m : ℕ) : Prop :=
  ∀ t : ℕ, @Indep Ω (natPastSigma X t) (natFutureSigma X (t + (m + 1))) mΩ μ

/-- Definitional expansion of `IsProcessMDependent`. -/
lemma isProcessMDependent_def {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (μ : Measure Ω) (m : ℕ) :
    IsProcessMDependent X μ m =
      ∀ t : ℕ, @Indep Ω (natPastSigma X t) (natFutureSigma X (t + (m + 1))) mΩ μ := rfl

/-- Characterization of `IsProcessMDependent` via past-future $\sigma$-algebra independence. -/
@[grind =]
lemma isProcessMDependent_iff {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℕ → Ω → E} {μ : Measure Ω} {m : ℕ} :
    IsProcessMDependent X μ m ↔
      ∀ t : ℕ, @Indep Ω (natPastSigma X t) (natFutureSigma X (t + (m + 1))) mΩ μ := Iff.rfl

/-- Past-future block $\sigma$-algebra independence extracted from `IsProcessMDependent`. -/
lemma IsProcessMDependent.indep {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℕ → Ω → E} {μ : Measure Ω} {m : ℕ} (hX : IsProcessMDependent X μ m) (t : ℕ) :
    @Indep Ω (natPastSigma X t) (natFutureSigma X (t + (m + 1))) mΩ μ :=
  hX t

/-- On a probability space, a process `X` is `m`-dependent if and only if its one-sided Rosenblatt
strong ($\alpha$-) mixing coefficient vanishes at lag `m + 1`. -/
theorem isProcessMDependent_iff_natProcessAlphaMixing_eq_zero {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → E} {m : ℕ} :
    IsProcessMDependent X μ m ↔ natProcessAlphaMixing X μ (m + 1) = 0 := by
  constructor
  · intro hX
    refine le_antisymm (natProcessAlphaMixing_le_iff.mpr fun t ↦ ?_)
      (natProcessAlphaMixing_nonneg X μ (m + 1))
    rw [alphaMixing_eq_zero_iff_indep.mpr (hX t)]
  · intro h0 t
    refine alphaMixing_eq_zero_iff_indep.mp (le_antisymm ?_ (alphaMixing_nonneg _ _ μ))
    exact (alphaMixing_natPastSigma_natFutureSigma_le X μ t (m + 1)).trans_eq h0

/-- Any mutually independent sequence of measurable random variables on a probability space is
`0`-dependent. -/
theorem isProcessMDependent_zero_of_iIndepFun {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → E} (hX : ∀ s : ℕ, Measurable (X s)) (hindep : iIndepFun X μ) :
    IsProcessMDependent X μ 0 := by
  rw [isProcessMDependent_iff_natProcessAlphaMixing_eq_zero]
  exact natProcessAlphaMixing_eq_zero_of_iIndepFun hX hindep le_rfl

/-- Monotonicity of `m`-dependence in the dependence horizon `m`: every `m₁`-dependent process is
`m₂`-dependent for all `m₁ ≤ m₂`. -/
theorem IsProcessMDependent.mono {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℕ → Ω → E} {μ : Measure Ω} {m₁ m₂ : ℕ}
    (hX : IsProcessMDependent X μ m₁) (hm : m₁ ≤ m₂) :
    IsProcessMDependent X μ m₂ := fun t ↦
  indep_of_indep_of_le_right (hX t) (natFutureSigma_anti X (by omega))

/-- For an `m`-dependent process `X`, coordinates `X i` and `X j` separated by `i + (m + 1) ≤ j`
are independent. -/
theorem IsProcessMDependent.indepFun_of_add_le {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {X : ℕ → Ω → E} {μ : Measure Ω} {m : ℕ}
    (hX : IsProcessMDependent X μ m) {i j : ℕ} (hij : i + (m + 1) ≤ j) :
    IndepFun (X i) (X j) μ :=
  (IndepFun_iff_Indep (X i) (X j) μ).mpr <|
    indep_of_indep_of_le_right
      (indep_of_indep_of_le_left (hX i) (measurable_natPastSigma_self X i).comap_le)
      (measurable_natFutureSigma_of_le X hij).comap_le

/-- For an `L^2` `m`-dependent real process `X`, the covariance `cov[X i, X j; μ]` vanishes
whenever `i + (m + 1) ≤ j`. -/
theorem IsProcessMDependent.covariance_eq_zero_of_add_le {Ω : Type*}
    [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {μ : Measure Ω} {m : ℕ}
    (hX : IsProcessMDependent X μ m) (hX2 : ∀ n, MemLp (X n) 2 μ)
    {i j : ℕ} (hij : i + (m + 1) ≤ j) :
    cov[X i, X j; μ] = 0 :=
  (hX.indepFun_of_add_le hij).covariance_eq_zero (hX2 i) (hX2 j)

/-- For an `L^2` `m`-dependent real process `X`, the infinite lag-covariance series
`∑' k, cov[X i, X (i + (k + 1)); μ]` reduces to the finite sum over `k ∈ Finset.range m`. -/
theorem IsProcessMDependent.tsum_cov_eq_sum {Ω : Type*}
    [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {μ : Measure Ω} {m : ℕ}
    (hX : IsProcessMDependent X μ m) (hX2 : ∀ n, MemLp (X n) 2 μ) (i : ℕ) :
    ∑' k : ℕ, cov[X i, X (i + (k + 1)); μ] =
      ∑ k ∈ Finset.range m, cov[X i, X (i + (k + 1)); μ] :=
  tsum_eq_sum fun k hk ↦ hX.covariance_eq_zero_of_add_le hX2 <| by
    simp only [Finset.mem_range, not_lt] at hk
    omega

/-- For an `m`-dependent process `X` on a probability space, the one-sided Rosenblatt strong
($\alpha$-) mixing coefficient `natProcessAlphaMixing X μ k` vanishes for every lag `k ≥ m + 1`. -/
theorem IsProcessMDependent.natProcessAlphaMixing_eq_zero {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → E} {m : ℕ} (hX : IsProcessMDependent X μ m)
    {k : ℕ} (hk : m + 1 ≤ k) :
    natProcessAlphaMixing X μ k = 0 := by
  refine le_antisymm (natProcessAlphaMixing_le_iff.mpr fun t ↦ ?_)
    (natProcessAlphaMixing_nonneg X μ k)
  have hind : Indep (natPastSigma X t) (natFutureSigma X (t + k)) μ :=
    indep_of_indep_of_le_right (hX t) (natFutureSigma_anti X (Nat.add_le_add_left hk t))
  rw [alphaMixing_eq_zero_iff_indep.mpr hind]

/-- Every `m`-dependent process `X` on a probability space satisfies the polynomial $\alpha$-mixing
decay condition `natProcessAlphaMixing X μ =O[atTop] fun n ↦ (n : ℝ) ^ (-5 : ℝ)`. -/
theorem IsProcessMDependent.isBigO_natProcessAlphaMixing {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → E} {m : ℕ} (hX : IsProcessMDependent X μ m) :
    (natProcessAlphaMixing X μ) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℝ) := by
  refine Asymptotics.isBigO_iff.mpr ⟨0, ?_⟩
  filter_upwards [eventually_ge_atTop (m + 1)] with n hn
  rw [hX.natProcessAlphaMixing_eq_zero hn]
  simp

end MDependentMixing

section MDependentCLT

/-- **Central Limit Theorem for strictly stationary $m$-dependent processes (`range N` form)**:
for a centered strictly stationary $m$-dependent real process `X` with measurable coordinates and
`X 0 ∈ L^{12}(μ)`, if `v : ℝ≥0` satisfies
`(v : ℝ) = Var[X 0; μ] + 2 * ∑' k : ℕ, cov[X 0, X (k + 1); μ]`, then the normalized partial sums
`(∑ i ∈ Finset.range N, X i ω) / Real.sqrt N` converge in distribution to `Z ~ gaussianReal 0 v`
(covering both `v > 0` and the degenerate case `v = 0`). -/
theorem IsProcessMDependent.tendstoInDistribution_sum_range_div {Ω Ω' : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : ℕ → Ω → ℝ} {m : ℕ}
    (hstat : IsStationaryProcess X μ) (hmdep : IsProcessMDependent X μ m)
    (hmeas : ∀ n, Measurable (X n)) (hmean : ∫ ω, X 0 ω ∂μ = 0)
    (hLp12 : MemLp (X 0) 12 μ) {v : ℝ≥0}
    (hv : (v : ℝ) = Var[X 0; μ] + 2 * ∑' k : ℕ, cov[X 0, X (k + 1); μ])
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 v) μ') :
    TendstoInDistribution (fun N ω ↦ (∑ i ∈ Finset.range N, X i ω) / Real.sqrt N)
      atTop Z (fun _ ↦ μ) μ' := by
  have hα := hmdep.isBigO_natProcessAlphaMixing
  have hLp12' : MemLp (X 0) (ENNReal.ofReal 12) μ :=
    (by norm_num : (12 : ℝ≥0∞) = ENNReal.ofReal 12) ▸ hLp12
  have hX2 : MemLp (X 0) 2 μ := hLp12'.mono_exponent
    (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal (by norm_num))
  have hXn2 : ∀ n, MemLp (X n) 2 μ := fun n ↦ (hstat.memLp_iff n 2).mpr hX2
  have hXn_mean : ∀ n, ∫ ω, X n ω ∂μ = 0 := fun n ↦ (hstat.integral_eq n).trans hmean
  have hsum_meas : ∀ N, Measurable (fun ω ↦ (∑ i ∈ Finset.range N, X i ω) / Real.sqrt N) :=
    fun N ↦ (Finset.measurable_sum _ fun i _ ↦ hmeas i).div_const _
  rcases eq_or_lt_of_le v.2 with hv0 | hvpos
  · have hv_eq0 : v = 0 := Subtype.ext hv0.symm
    have hvar_lim : Tendsto (fun N : ℕ ↦
        Var[fun ω ↦ ∑ i ∈ Finset.range N, X i ω; μ] / (N : ℝ)) atTop (𝓝 0) := by
      have hlim := IsStationaryProcess.tendsto_variance_sum_range_div_of_alphaMixing
        hstat hmeas (by norm_num) hLp12'
        (summable_natProcessAlphaMixing_rpow hmeas hα (by norm_num : (5 / 2 : ℝ) < 12))
      rwa [← hv, hv_eq0, NNReal.coe_zero] at hlim
    have hsq_lim : Tendsto
        (fun N : ℕ ↦ ∫ ω, ((∑ i ∈ Finset.range N, X i ω) / Real.sqrt N) ^ 2 ∂μ)
        atTop (𝓝 0) := by
      refine hvar_lim.congr' ((eventually_gt_atTop 0).mono fun N hN ↦ ?_)
      have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hS2 : MemLp (fun ω ↦ ∑ i ∈ Finset.range N, X i ω) 2 μ :=
        memLp_finsetSum (Finset.range N) fun i _ ↦ hXn2 i
      have hS0 : ∫ ω, ∑ i ∈ Finset.range N, X i ω ∂μ = 0 := by
        rw [integral_finsetSum _ fun i _ ↦ (hXn2 i).integrable one_le_two]
        exact Finset.sum_eq_zero fun i _ ↦ hXn_mean i
      have hvar_eq : ∫ ω, (∑ i ∈ Finset.range N, X i ω) ^ 2 ∂μ =
          Var[fun ω ↦ ∑ i ∈ Finset.range N, X i ω; μ] := by
        rw [variance_eq_integral hS2.aemeasurable, hS0]; simp
      dsimp only
      rw [show (fun ω ↦ ((∑ i ∈ Finset.range N, X i ω) / Real.sqrt N) ^ 2) =
          fun ω ↦ (∑ i ∈ Finset.range N, X i ω) ^ 2 / (N : ℝ) by
            ext ω; rw [div_pow, Real.sq_sqrt hN0.le],
        integral_div, hvar_eq]
    refine TendstoInDistribution.of_tendsto_charFun_filter
      (fun N ↦ (hsum_meas N).aemeasurable) hZ.aemeasurable fun t ↦ ?_
    have hZ_char : charFun (μ'.map Z) t = charFun (μ.map (fun _ : Ω ↦ (0 : ℝ))) t := by
      rw [hZ.map_eq, hv_eq0, gaussianReal_zero_var, Measure.map_const, measure_univ, one_smul]
    rw [hZ_char, ← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun N : ℕ ↦ |t| * Real.sqrt
        (∫ ω, ((∑ i ∈ Finset.range N, X i ω) / Real.sqrt N) ^ 2 ∂μ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := |t|)).mul
        ((Real.continuous_sqrt.tendsto 0).comp hsq_lim)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun N ↦ ?_)
    have hdiff_lp : MemLp
        (fun ω ↦ (∑ i ∈ Finset.range N, X i ω) / Real.sqrt N - (0 : ℝ)) 2 μ := by
      simpa only [sub_zero, div_eq_inv_mul] using
        (memLp_finsetSum (Finset.range N) fun i _ ↦ hXn2 i).const_mul (Real.sqrt N)⁻¹
    simpa only [sub_zero] using norm_charFun_map_real_sub_le_sqrt_integral_sq
      aemeasurable_const (hsum_meas N).aemeasurable hdiff_lp t
  · set γ : ℝ := Real.sqrt (v : ℝ)
    have hγ_pos : 0 < γ := Real.sqrt_pos.mpr hvpos
    have hγ_sq : γ ^ 2 = (v : ℝ) := Real.sq_sqrt hvpos.le
    have hZ₀ : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨aemeasurable_id, Measure.map_id⟩
    have hclt0 := hstat.tendstoInDistribution_sum_range_div_of_alphaMixing hmeas hmean hLp12 hα
      hγ_pos (hγ_sq.trans hv) hZ₀
    refine TendstoInDistribution.of_tendsto_charFun_filter
      (fun N ↦ (hsum_meas N).aemeasurable) hZ.aemeasurable fun t ↦ ?_
    have hchar_eq : ∀ N : ℕ,
        charFun (μ.map (fun ω ↦ (∑ i ∈ Finset.range N, X i ω) / Real.sqrt N)) t =
          charFun (μ.map (fun ω ↦ (∑ i ∈ Finset.range N, X i ω) / (γ * Real.sqrt N))) (γ * t) := by
      intro N
      rw [charFun_apply_real, charFun_apply_real,
        integral_map (hsum_meas N).aemeasurable (by fun_prop),
        integral_map ((Finset.measurable_sum _ fun i _ ↦ hmeas i).div_const _).aemeasurable
          (by fun_prop)]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      push_cast
      field_simp [hγ_pos.ne']
    have hlim_eq : charFun ((gaussianReal 0 1).map id) (γ * t) = charFun (μ'.map Z) t := by
      rw [Measure.map_id, hZ.map_eq, charFun_gaussianReal, charFun_gaussianReal]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
        Complex.ofReal_one, one_mul]
      congr 3
      have hv_cast : ((γ : ℂ) ^ 2) = ((v : ℝ) : ℂ) := by exact_mod_cast hγ_sq
      push_cast
      rw [← hv_cast]
      ring
    simp_rw [hchar_eq]
    rw [← hlim_eq]
    exact hclt0.tendsto_charFun_filter (γ * t)

/-- **Central Limit Theorem for strictly stationary $m$-dependent processes (`Icc 1 N` form)**:
1-indexed counterpart of `IsProcessMDependent.tendstoInDistribution_sum_range_div` for partial sums
`∑ i ∈ Finset.Icc 1 N, X i ω`, covering both `v > 0` and `v = 0`. -/
theorem IsProcessMDependent.tendstoInDistribution_sum_Icc_div {Ω Ω' : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : ℕ → Ω → ℝ} {m : ℕ}
    (hstat : IsStationaryProcess X μ) (hmdep : IsProcessMDependent X μ m)
    (hmeas : ∀ n, Measurable (X n)) (hmean : ∫ ω, X 1 ω ∂μ = 0)
    (hLp12 : MemLp (X 1) 12 μ) {v : ℝ≥0}
    (hv : (v : ℝ) = Var[X 1; μ] + 2 * ∑' k : ℕ, cov[X 1, X (1 + (k + 1)); μ])
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 v) μ') :
    TendstoInDistribution (fun N ω ↦ (∑ i ∈ Finset.Icc 1 N, X i ω) / Real.sqrt N)
      atTop Z (fun _ ↦ μ) μ' := by
  have hmean0 : ∫ ω, X 0 ω ∂μ = 0 := (hstat.integral_eq 1).symm.trans hmean
  have hLp12_0 : MemLp (X 0) 12 μ := (hstat.memLp_iff 1 12).mp hLp12
  have hX2 : MemLp (X 0) 2 μ := hLp12_0.mono_exponent (by norm_num)
  have hX1_2 : MemLp (X 1) 2 μ := (hstat.memLp_iff 1 2).mpr hX2
  have hv0 : (v : ℝ) = Var[X 0; μ] + 2 * ∑' k : ℕ, cov[X 0, X (k + 1); μ] := by
    rw [hv, show Var[X 1; μ] = Var[X 0; μ] by
        simpa [covariance_self hX1_2.aemeasurable, covariance_self hX2.aemeasurable] using
          stationary_cov_add_eq hstat hX2 1 0,
      tsum_congr fun k ↦ stationary_cov_add_eq hstat hX2 1 (k + 1)]
  have hbase := hmdep.tendstoInDistribution_sum_range_div hstat hmeas hmean0 hLp12_0 hv0 hZ
  refine TendstoInDistribution.of_tendsto_charFun_filter
    (fun N ↦ ((Finset.measurable_sum _ fun i _ ↦ hmeas _).div_const _).aemeasurable)
    hZ.aemeasurable fun t ↦ (hbase.tendsto_charFun_filter t).congr fun N ↦ ?_
  have hIcc : (fun ω ↦ (∑ i ∈ Finset.Icc 1 N, X i ω) / Real.sqrt N) =
      fun ω ↦ (∑ i ∈ Finset.range N, X (1 + i) ω) / Real.sqrt N := by
    ext ω; congr 1
    rw [show Finset.Icc 1 N = Finset.Ico 1 (1 + N) by ext x; simp; omega,
      Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hid := (IsStationaryProcess.identDistrib_sum_add_range hstat 1 N).comp
    (measurable_id.div_const (Real.sqrt N))
  rw [hIcc]
  change charFun (Measure.map ((fun x ↦ id x / Real.sqrt N) ∘
      fun ω ↦ ∑ i ∈ Finset.range N, X i ω) μ) t =
    charFun (Measure.map ((fun x ↦ id x / Real.sqrt N) ∘
      fun ω ↦ ∑ i ∈ Finset.range N, X (1 + i) ω) μ) t
  rw [hid.map_eq]

/-- **Central Limit Theorem for uniformly bounded strictly stationary $m$-dependent processes**:
specialization of `IsProcessMDependent.tendstoInDistribution_sum_Icc_div` where `MemLp (X 1) 12 μ`
is supplied from a uniform bound `∃ B, ∀ n ω, |X n ω| ≤ B`. -/
theorem IsProcessMDependent.tendstoInDistribution_sum_Icc_div_of_bdd {Ω Ω' : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : ℕ → Ω → ℝ} {m : ℕ}
    (hstat : IsStationaryProcess X μ) (hmdep : IsProcessMDependent X μ m)
    (hmeas : ∀ n, Measurable (X n)) (hmean : ∫ ω, X 1 ω ∂μ = 0)
    (hbdd : ∃ B : ℝ, ∀ n ω, |X n ω| ≤ B) {v : ℝ≥0}
    (hv : (v : ℝ) = Var[X 1; μ] + 2 * ∑' k : ℕ, cov[X 1, X (1 + (k + 1)); μ])
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 v) μ') :
    TendstoInDistribution (fun N ω ↦ (∑ i ∈ Finset.Icc 1 N, X i ω) / Real.sqrt N)
      atTop Z (fun _ ↦ μ) μ' := by
  obtain ⟨B, hB⟩ := hbdd
  have hLp12 : MemLp (X 1) 12 μ := MemLp.of_bound (hmeas 1).aestronglyMeasurable B
    (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hB 1 ω)
  exact hmdep.tendstoInDistribution_sum_Icc_div hstat hmeas hmean hLp12 hv hZ

end MDependentCLT

section Witnesses

open TauCeti.Probability

private lemma nontrivial_rademacherSeq_nat : Nontrivial (RademacherSeq ℕ) :=
  ⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ zero_ne_one (congrFun h 0)⟩

private lemma isStationaryProcess_rademacherCoord :
    IsStationaryProcess (fun (n : ℕ) (ω : RademacherSeq ℕ) ↦ ω n) (rademacherSeqMeasure ℕ) := by
  let W : ℕ → RademacherSeq ℕ → ℝ := fun n ω ↦ ω n
  have hW_meas : ∀ n, Measurable (W n) := fun n ↦ measurable_pi_apply n
  have hW_ident : ∀ n, IdentDistrib (W n) (W 0)
      (rademacherSeqMeasure ℕ) (rademacherSeqMeasure ℕ) := fun n ↦
    { aemeasurable_fst := (hW_meas n).aemeasurable
      aemeasurable_snd := (hW_meas 0).aemeasurable
      map_eq := (measure_map_eval_rademacherSeq ℕ n).trans
        (measure_map_eval_rademacherSeq ℕ 0).symm }
  exact (isErgodicProcess_of_iIndepFun_identDistrib (iIndepFun_rademacherSeq ℕ)
    hW_ident).isStationaryProcess

private lemma isProcessMDependent_one_of_twoStep_rademacher {X : ℕ → RademacherSeq ℕ → ℝ}
    (hX_past : ∀ i k : ℕ, i ≤ k →
      Measurable[natPastSigma (fun n (ω : RademacherSeq ℕ) ↦ ω n) (k + 1)] (X i))
    (hX_fut : ∀ j k : ℕ, k + 2 ≤ j →
      Measurable[natFutureSigma (fun n (ω : RademacherSeq ℕ) ↦ ω n) (k + 2)] (X j)) :
    IsProcessMDependent X (rademacherSeqMeasure ℕ) 1 := by
  let W : ℕ → RademacherSeq ℕ → ℝ := fun n ω ↦ ω n
  intro k
  have hdisj : Disjoint (Set.Iic (k + 1)) (Set.Ici (k + 2)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [Set.mem_Iic, Set.mem_Ici] at h1 h2; omega
  have hindW : Indep (natPastSigma W (k + 1)) (natFutureSigma W (k + 2))
      (rademacherSeqMeasure ℕ) := by
    have hp : natPastSigma W (k + 1) =
        ⨆ s ∈ Set.Iic (k + 1), MeasurableSpace.comap (W s) inferInstance :=
      le_antisymm (sSup_le fun _ ⟨s, hs, hm⟩ ↦ hm ▸ le_biSup (f := fun s ↦
        MeasurableSpace.comap (W s) inferInstance) hs) (iSup₂_le fun s hs ↦ le_sSup ⟨s, hs, rfl⟩)
    have hf : natFutureSigma W (k + 2) =
        ⨆ s ∈ Set.Ici (k + 2), MeasurableSpace.comap (W s) inferInstance :=
      le_antisymm (sSup_le fun _ ⟨s, hs, hm⟩ ↦ hm ▸ le_biSup (f := fun s ↦
        MeasurableSpace.comap (W s) inferInstance) hs) (iSup₂_le fun s hs ↦ le_sSup ⟨s, hs, rfl⟩)
    rw [hp, hf]
    exact indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le)
      (iIndepFun_rademacherSeq ℕ) hdisj
  exact indep_of_indep_of_le_right
    (indep_of_indep_of_le_left hindW
      (sSup_le fun _ ⟨i, hi, hm⟩ ↦ hm ▸ (hX_past i k hi).comap_le))
    (sSup_le fun _ ⟨j, hj, hm⟩ ↦ hm ▸ (hX_fut j k hj).comap_le)

private lemma memLp_rademacherCoord (p : ℝ≥0∞) (n : ℕ) :
    MemLp (fun ω : RademacherSeq ℕ ↦ ω n) p (rademacherSeqMeasure ℕ) :=
  MemLp.of_bound (measurable_pi_apply n).aestronglyMeasurable 1
    ((ae_abs_eval_rademacherSeq_eq_one ℕ n).mono fun _ hω ↦ by
      simpa [Real.norm_eq_abs] using hω.le)

private lemma integral_rademacher_pair_sq (a b : ℝ) :
    ∫ ω : RademacherSeq ℕ, (a * ω 1 + b * ω 2) ^ 2 ∂(rademacherSeqMeasure ℕ) = a ^ 2 + b ^ 2 := by
  let P := rademacherSeqMeasure ℕ
  let W : ℕ → RademacherSeq ℕ → ℝ := fun n ω ↦ ω n
  have hsq : (fun ω : RademacherSeq ℕ ↦ (a * ω 1 + b * ω 2) ^ 2) =
      fun ω ↦ a ^ 2 * W 1 ω ^ 2 + (2 * a * b * (W 1 ω * W 2 ω) + b ^ 2 * W 2 ω ^ 2) := by
    ext ω; dsimp only [W]; ring
  have h12 : Integrable (fun ω ↦ W 1 ω * W 2 ω) P :=
    (memLp_rademacherCoord 2 1).integrable_mul (memLp_rademacherCoord 2 2)
  rw [hsq, integral_add (f := fun ω ↦ a ^ 2 * W 1 ω ^ 2)
      (g := fun ω ↦ 2 * a * b * (W 1 ω * W 2 ω) + b ^ 2 * W 2 ω ^ 2)
      ((integrable_sq_eval_rademacherSeq ℕ 1).const_mul _)
      ((h12.const_mul _).add ((integrable_sq_eval_rademacherSeq ℕ 2).const_mul _)),
    integral_add (f := fun ω ↦ 2 * a * b * (W 1 ω * W 2 ω)) (g := fun ω ↦ b ^ 2 * W 2 ω ^ 2)
      (h12.const_mul _) ((integrable_sq_eval_rademacherSeq ℕ 2).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sq_eval_rademacherSeq ℕ 1, integral_sq_eval_rademacherSeq ℕ 2,
    integral_mul_eval_rademacherSeq (by decide : (1 : ℕ) ≠ 2)]
  ring

private lemma integral_rademacher_pair_prod (a b c d : ℝ) :
    ∫ ω : RademacherSeq ℕ, (a * ω 1 + b * ω 2) * (c * ω 2 + d * ω 3)
      ∂(rademacherSeqMeasure ℕ) = b * c := by
  let P := rademacherSeqMeasure ℕ
  let W : ℕ → RademacherSeq ℕ → ℝ := fun n ω ↦ ω n
  have hprod : (fun ω : RademacherSeq ℕ ↦ (a * ω 1 + b * ω 2) * (c * ω 2 + d * ω 3)) =
      fun ω ↦ (a * c * (W 1 ω * W 2 ω) + a * d * (W 1 ω * W 3 ω)) +
        (b * c * W 2 ω ^ 2 + b * d * (W 2 ω * W 3 ω)) := by
    ext ω; dsimp only [W]; ring
  have h12 : Integrable (fun ω ↦ W 1 ω * W 2 ω) P :=
    (memLp_rademacherCoord 2 1).integrable_mul (memLp_rademacherCoord 2 2)
  have h13 : Integrable (fun ω ↦ W 1 ω * W 3 ω) P :=
    (memLp_rademacherCoord 2 1).integrable_mul (memLp_rademacherCoord 2 3)
  have h23 : Integrable (fun ω ↦ W 2 ω * W 3 ω) P :=
    (memLp_rademacherCoord 2 2).integrable_mul (memLp_rademacherCoord 2 3)
  rw [hprod, integral_add (f := fun ω ↦ a * c * (W 1 ω * W 2 ω) + a * d * (W 1 ω * W 3 ω))
      (g := fun ω ↦ b * c * W 2 ω ^ 2 + b * d * (W 2 ω * W 3 ω))
      ((h12.const_mul _).add (h13.const_mul _))
      (((integrable_sq_eval_rademacherSeq ℕ 2).const_mul _).add (h23.const_mul _)),
    integral_add (f := fun ω ↦ a * c * (W 1 ω * W 2 ω)) (g := fun ω ↦ a * d * (W 1 ω * W 3 ω))
      (h12.const_mul _) (h13.const_mul _),
    integral_add (f := fun ω ↦ b * c * W 2 ω ^ 2) (g := fun ω ↦ b * d * (W 2 ω * W 3 ω))
      ((integrable_sq_eval_rademacherSeq ℕ 2).const_mul _) (h23.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_mul_eval_rademacherSeq (by decide : (1 : ℕ) ≠ 2),
    integral_mul_eval_rademacherSeq (by decide : (1 : ℕ) ≠ 3),
    integral_sq_eval_rademacherSeq ℕ 2,
    integral_mul_eval_rademacherSeq (by decide : (2 : ℕ) ≠ 3)]
  ring

private lemma rademacherTwoStep_props (a b : ℝ) :
    let P := rademacherSeqMeasure ℕ
    let X : ℕ → RademacherSeq ℕ → ℝ := fun n ω ↦ a * ω n + b * ω (n + 1)
    IsStationaryProcess X P ∧
      IsProcessMDependent X P 1 ∧
      (∀ n, Measurable (X n)) ∧
      ∫ ω, X 1 ω ∂P = 0 ∧
      MemLp (X 1) 12 P ∧
      Var[X 1; P] = a ^ 2 + b ^ 2 ∧
      Var[X 1; P] + 2 * ∑' k : ℕ, cov[X 1, X (1 + (k + 1)); P] = (a + b) ^ 2 := by
  let P := rademacherSeqMeasure ℕ
  let W : ℕ → RademacherSeq ℕ → ℝ := fun n ω ↦ ω n
  let X : ℕ → RademacherSeq ℕ → ℝ := fun n ω ↦ a * ω n + b * ω (n + 1)
  have hX_meas : ∀ n, Measurable (X n) := fun n ↦ by dsimp only [X]; fun_prop
  have hstat : IsStationaryProcess X P := by
    have hfac : ProbabilityTheory.slidingBlockFactor
        (fun x : ℕ → ℝ ↦ a * x 0 + b * x 1) W = X := by ext n ω; simp [W, X]
    exact hfac ▸ isStationaryProcess_rademacherCoord.slidingBlockFactor (by fun_prop)
  have hmdep : IsProcessMDependent X P 1 := isProcessMDependent_one_of_twoStep_rademacher
    (fun i k hik ↦ Measurable.add
      ((measurable_natPastSigma_of_le W (by omega : i ≤ k + 1)).const_mul a)
      ((measurable_natPastSigma_of_le W (by omega : i + 1 ≤ k + 1)).const_mul b))
    (fun j k hkj ↦ Measurable.add
      ((measurable_natFutureSigma_of_le W hkj).const_mul a)
      ((measurable_natFutureSigma_of_le W (by omega : k + 2 ≤ j + 1)).const_mul b))
  have hmean1 : ∫ ω, X 1 ω ∂P = 0 := by
    dsimp only [X]
    rw [integral_add ((integrable_eval_rademacherSeq ℕ 1).const_mul a)
        ((integrable_eval_rademacherSeq ℕ 2).const_mul b),
      integral_const_mul, integral_const_mul,
      integral_eval_rademacherSeq ℕ 1, integral_eval_rademacherSeq ℕ 2,
      mul_zero, mul_zero, add_zero]
  have hLp12 : MemLp (X 1) 12 P :=
    ((memLp_rademacherCoord 12 1).const_mul a).add ((memLp_rademacherCoord 12 2).const_mul b)
  have hX2 : ∀ n, MemLp (X n) 2 P :=
    fun n ↦ ((memLp_rademacherCoord 2 n).const_mul a).add
      ((memLp_rademacherCoord 2 (n + 1)).const_mul b)
  have hX_mean : ∀ n, ∫ ω, X n ω ∂P = 0 := fun n ↦ (hstat.integral_eq n).trans
    ((hstat.integral_eq 1).symm.trans hmean1)
  have hvar1 : Var[X 1; P] = a ^ 2 + b ^ 2 := by
    rw [variance_eq_integral (hX2 1).aemeasurable, hmean1]
    simpa [X] using integral_rademacher_pair_sq a b
  have hcov1 : cov[X 1, X 2; P] = a * b := by
    rw [covariance_eq_sub (hX2 1) (hX2 2), hX_mean 1, hX_mean 2]
    simpa [X, Pi.mul_apply, mul_comm] using integral_rademacher_pair_prod a b a b
  have hv_eq : Var[X 1; P] + 2 * ∑' k : ℕ, cov[X 1, X (1 + (k + 1)); P] = (a + b) ^ 2 := by
    rw [hmdep.tsum_cov_eq_sum hX2 1, Finset.sum_range_one, show 1 + (0 + 1) = 2 by rfl,
      hvar1, hcov1]
    ring
  exact ⟨hstat, hmdep, hX_meas, hmean1, hLp12, hvar1, hv_eq⟩

private theorem exists_nontrivial_mDependent_clt_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : ℕ → Ω → ℝ),
      IsStationaryProcess X μ ∧
      IsProcessMDependent X μ 1 ∧
      (∀ n, Measurable (X n)) ∧
      ∫ ω, X 1 ω ∂μ = 0 ∧
      MemLp (X 1) 12 μ ∧
      Var[X 1; μ] + 2 * ∑' k : ℕ, cov[X 1, X (1 + (k + 1)); μ] = 4 ∧
      TendstoInDistribution
        (fun N ω ↦ (∑ i ∈ Finset.Icc 1 N, X i ω) / Real.sqrt N) atTop id
        (fun _ ↦ μ) (gaussianReal 0 4) := by
  obtain ⟨hstat, hmdep, hX_meas, hmean1, hLp12, _, hv_eq⟩ := rademacherTwoStep_props 1 1
  have hv4 : Var[fun ω : RademacherSeq ℕ ↦ 1 * ω 1 + 1 * ω (1 + 1); rademacherSeqMeasure ℕ] +
      2 * ∑' k : ℕ, cov[fun ω ↦ 1 * ω 1 + 1 * ω (1 + 1),
        fun ω ↦ 1 * ω (1 + (k + 1)) + 1 * ω (1 + (k + 1) + 1); rademacherSeqMeasure ℕ] = 4 :=
    hv_eq.trans (by norm_num)
  have hZ : HasLaw (id : ℝ → ℝ) (gaussianReal 0 4) (gaussianReal 0 4) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hclt := hmdep.tendstoInDistribution_sum_Icc_div (v := 4) hstat hX_meas hmean1 hLp12
    (by simpa using hv4.symm) hZ
  exact ⟨RademacherSeq ℕ, inferInstance, nontrivial_rademacherSeq_nat, rademacherSeqMeasure ℕ,
    inferInstance, _, hstat, hmdep, hX_meas, hmean1, hLp12, hv4, hclt⟩

private theorem exists_nontrivial_mDependent_zero_var_clt_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : ℕ → Ω → ℝ),
      IsStationaryProcess X μ ∧
      IsProcessMDependent X μ 1 ∧
      (∀ n, Measurable (X n)) ∧
      ∫ ω, X 1 ω ∂μ = 0 ∧
      MemLp (X 1) 12 μ ∧
      Var[X 1; μ] = 2 ∧
      Var[X 1; μ] + 2 * ∑' k : ℕ, cov[X 1, X (1 + (k + 1)); μ] = 0 ∧
      TendstoInDistribution
        (fun N ω ↦ (∑ i ∈ Finset.Icc 1 N, X i ω) / Real.sqrt N) atTop id
        (fun _ ↦ μ) (gaussianReal 0 0) := by
  obtain ⟨hstat, hmdep, hX_meas, hmean1, hLp12, hvar1, hv_eq⟩ := rademacherTwoStep_props (-1) 1
  have hvar2 : Var[fun ω : RademacherSeq ℕ ↦ (-1) * ω 1 + 1 * ω (1 + 1);
      rademacherSeqMeasure ℕ] = 2 :=
    hvar1.trans (by norm_num)
  have hv0 : Var[fun ω : RademacherSeq ℕ ↦ (-1) * ω 1 + 1 * ω (1 + 1); rademacherSeqMeasure ℕ] +
      2 * ∑' k : ℕ, cov[fun ω ↦ (-1) * ω 1 + 1 * ω (1 + 1),
        fun ω ↦ (-1) * ω (1 + (k + 1)) + 1 * ω (1 + (k + 1) + 1); rademacherSeqMeasure ℕ] = 0 :=
    hv_eq.trans (by norm_num)
  have hZ : HasLaw (id : ℝ → ℝ) (gaussianReal 0 0) (gaussianReal 0 0) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hclt := hmdep.tendstoInDistribution_sum_Icc_div (v := 0) hstat hX_meas hmean1 hLp12
    (by simpa using hv0.symm) hZ
  exact ⟨RademacherSeq ℕ, inferInstance, nontrivial_rademacherSeq_nat, rademacherSeqMeasure ℕ,
    inferInstance, _, hstat, hmdep, hX_meas, hmean1, hLp12, hvar2, hv0, hclt⟩

private lemma not_tendsto_cos_sqrt_one :
    ¬ Tendsto (fun N : ℕ ↦ Real.cos (Real.sqrt N)) atTop (𝓝 1) := by
  intro hlim
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  let k : ℕ := M + 1
  let a : ℝ := 2 * Real.pi * k + Real.pi / 2
  let b : ℝ := 2 * Real.pi * k + 3 * Real.pi / 2
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have ha_ge : 5 ≤ a := by dsimp [a]; nlinarith
  have hab_sq : a ^ 2 + 1 ≤ b ^ 2 := by
    have hdiff : 2 ≤ b - a := by dsimp [a, b]; linarith
    nlinarith [sq_nonneg a, sq_nonneg b]
  let N : ℕ := Nat.ceil (a ^ 2)
  have hN_ge : M ≤ N := by
    have hM_le : (M : ℝ) ≤ N := by
      have hk_le : (M : ℝ) ≤ k := by exact_mod_cast (by omega : M ≤ k)
      have hka : (k : ℝ) ≤ a := by dsimp [a]; nlinarith
      have hka2 : (k : ℝ) ≤ a ^ 2 := by nlinarith
      exact (hk_le.trans hka2).trans (Nat.le_ceil _)
    exact_mod_cast hM_le
  have hsqrt_lo : a ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (Nat.le_ceil _)
  have hsqrt_hi : Real.sqrt N ≤ b := by
    refine Real.sqrt_le_iff.mpr ⟨by dsimp [b]; positivity, ?_⟩
    exact (Nat.ceil_lt_add_one (sq_nonneg a)).le.trans hab_sq
  have hcos_nonpos : Real.cos (Real.sqrt N) ≤ 0 := by
    rw [← Real.cos_sub_nat_mul_two_pi (Real.sqrt N) k]
    refine Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_
    · dsimp [a] at hsqrt_lo; linarith
    · dsimp [b] at hsqrt_hi; linarith
  linarith [hM N hN_ge]

/-- **Sharpness `[Nontrivial]` counterexample without $m$-dependence**: on `RademacherSeq ℕ`
equipped with `rademacherSeqMeasure ℕ`, the stationary constant-coordinate Rademacher process
`X n ω = ω 0` is strictly stationary, centered, and in `L^{12}` with `Var[X 1] = 1 > 0`, yet
fails `IsProcessMDependent` for every `m : ℕ` and `(∑ i ∈ Finset.Icc 1 N, X i ω) / Real.sqrt N`
fails to converge in distribution to `gaussianReal 0 v` for every `v : ℝ≥0`. -/
theorem exists_not_tendstoInDistribution_stationary_without_mDependence :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : ℕ → Ω → ℝ),
      IsStationaryProcess X μ ∧
      (∀ n, Measurable (X n)) ∧
      ∫ ω, X 1 ω ∂μ = 0 ∧
      MemLp (X 1) 12 μ ∧
      Var[X 1; μ] = 1 ∧
      (∀ m : ℕ, ¬ IsProcessMDependent X μ m) ∧
      (∀ v : ℝ≥0,
        ¬ TendstoInDistribution
            (fun N ω ↦ (∑ i ∈ Finset.Icc 1 N, X i ω) / Real.sqrt N) atTop id
            (fun _ ↦ μ) (gaussianReal 0 v)) := by
  let P := rademacherSeqMeasure ℕ
  let X : ℕ → RademacherSeq ℕ → ℝ := fun _ ω ↦ ω 0
  have hX_meas : ∀ n, Measurable (X n) := fun _ ↦ measurable_pi_apply 0
  have hstat : IsStationaryProcess X P := by
    simpa [X] using isStationaryProcess_orbit (MeasurePreserving.id P) (measurable_pi_apply 0)
  have hmean1 : ∫ ω, X 1 ω ∂P = 0 := integral_eval_rademacherSeq ℕ 0
  have hLp12 : MemLp (X 1) 12 P := memLp_rademacherCoord 12 0
  have hid0 : IdentDistrib (X 1) id P rademacherMeasure :=
    { aemeasurable_fst := (hX_meas 1).aemeasurable
      aemeasurable_snd := measurable_id.aemeasurable
      map_eq := (measure_map_eval_rademacherSeq ℕ 0).trans Measure.map_id.symm }
  have hvar1 : Var[X 1; P] = 1 := hid0.variance_eq.trans variance_id_rademacherMeasure
  refine ⟨RademacherSeq ℕ, inferInstance, nontrivial_rademacherSeq_nat, P, inferInstance, X,
    hstat, hX_meas, hmean1, hLp12, hvar1, fun m hmdep ↦ ?_, fun v hclt ↦ ?_⟩
  · have hcov0 : cov[X 0, X (m + 1); P] = 0 :=
      hmdep.covariance_eq_zero_of_add_le (fun _ ↦ memLp_rademacherCoord 2 0) (i := 0)
        (j := m + 1) (by omega)
    change cov[X 1, X 1; P] = 0 at hcov0
    rw [covariance_self (hX_meas 1).aemeasurable, hvar1] at hcov0
    norm_num at hcov0
  · have hcos_at : ∀ m : ℝ, Tendsto (fun N : ℕ ↦ Real.cos (m * Real.sqrt N)) atTop
        (𝓝 (Real.exp (-(v : ℝ) * m ^ 2 / 2))) := by
      intro m
      have hchar := hclt.tendsto_charFun_filter m
      have hlhs : ∀ᶠ N : ℕ in atTop,
          charFun (P.map (fun ω : RademacherSeq ℕ ↦
            (∑ i ∈ Finset.Icc 1 N, X i ω) / Real.sqrt N)) m =
          (Real.cos (m * Real.sqrt N) : ℂ) := by
        filter_upwards [eventually_gt_atTop 0] with N hN
        have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hsqrt_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN0).ne'
        have hfn : (fun ω : RademacherSeq ℕ ↦
              (∑ i ∈ Finset.Icc 1 N, X i ω) / Real.sqrt N) =
            (fun x : ℝ ↦ Real.sqrt N * x) ∘ fun ω : RademacherSeq ℕ ↦ ω 0 := by
          ext ω; dsimp only [X, Function.comp_apply]
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hN0.le
          field_simp [hsqrt_ne]
          rw [← sq] at hsq; rw [hsq]; ring
        rw [hfn, ← Measure.map_map (by fun_prop : Measurable fun x : ℝ ↦ Real.sqrt N * x)
            (measurable_pi_apply 0),
          measure_map_eval_rademacherSeq ℕ 0, charFun_apply_real,
          integral_map (by fun_prop : AEMeasurable (fun x : ℝ ↦ Real.sqrt N * x) _)
            (by fun_prop)]
        have hexp : (fun x : ℝ ↦
              Complex.exp (((m : ℂ) * ((Real.sqrt N * x : ℝ) : ℂ)) * Complex.I)) =
            fun x : ℝ ↦ Complex.exp ((((m * Real.sqrt N : ℝ) : ℂ) * (x : ℂ)) * Complex.I) := by
          ext x; congr 2; push_cast; ring
        rw [hexp, ← charFun_apply_real, charFun_rademacherMeasure]
      have hrhs : charFun ((gaussianReal 0 v).map id) m =
          Complex.exp (-((v : ℝ) : ℂ) * (m : ℂ) ^ 2 / 2) := by
        rw [Measure.map_id, charFun_gaussianReal]; simp [neg_div]
      rw [hrhs] at hchar
      have hclim : Tendsto (fun N : ℕ ↦ (Real.cos (m * Real.sqrt N) : ℂ)) atTop
          (𝓝 (Complex.exp (-((v : ℝ) : ℂ) * (m : ℂ) ^ 2 / 2))) :=
        hchar.congr' hlhs
      have hre := (Complex.continuous_re.tendsto _).comp hclim
      have hexp_re : (Complex.exp (-((v : ℝ) : ℂ) * (m : ℂ) ^ 2 / 2)).re =
          Real.exp (-(v : ℝ) * m ^ 2 / 2) := by
        rw [show (-((v : ℝ) : ℂ) * (m : ℂ) ^ 2 / 2) =
            (((-(v : ℝ) * m ^ 2 / 2 : ℝ)) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp, Complex.ofReal_re]
      exact (hre.congr' (.of_forall fun _ ↦ Complex.ofReal_re _)).trans (by rw [hexp_re])
    have hre1 : Tendsto (fun N : ℕ ↦ Real.cos (Real.sqrt N)) atTop
        (𝓝 (Real.exp (-(v : ℝ) / 2))) := by
      simpa using hcos_at 1
    have hre2 : Tendsto (fun N : ℕ ↦ Real.cos (2 * Real.sqrt N)) atTop
        (𝓝 (Real.exp (-2 * (v : ℝ)))) := by
      convert hcos_at 2 using 3
      ring
    have hdouble : Tendsto (fun N : ℕ ↦ Real.cos (2 * Real.sqrt N)) atTop
        (𝓝 (2 * (Real.exp (-(v : ℝ) / 2)) ^ 2 - 1)) :=
      (((hre1.pow 2).const_mul 2).sub tendsto_const_nhds).congr fun N ↦
        (Real.cos_two_mul (Real.sqrt N)).symm
    have heq_lim := tendsto_nhds_unique hre2 hdouble
    have hexp_sq : (Real.exp (-(v : ℝ) / 2)) ^ 2 = Real.exp (-(v : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hexp_2sq : Real.exp (-2 * (v : ℝ)) = (Real.exp (-(v : ℝ))) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hexp_sq, hexp_2sq] at heq_lim
    have hv_zero : -(v : ℝ) = 0 := (Real.exp_eq_one_iff _).mp (by
      have hsq0 : (Real.exp (-(v : ℝ)) - 1) ^ 2 = 0 := by nlinarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
    rw [hv_zero, zero_div, Real.exp_zero] at hre1
    exact not_tendsto_cos_sqrt_one hre1

end Witnesses

end PaperLib.ProbabilityTheory
