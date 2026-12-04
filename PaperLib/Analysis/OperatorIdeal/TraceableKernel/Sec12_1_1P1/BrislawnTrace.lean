/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_1_1P1.Smoothening
public import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_1_1P1.StrongConvergence

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Brislawn Trace Formula on Locally Compact Groups with $D'$-Sequences

This module proves the unweighted Brislawn trace theorem on a locally compact, second-countable
topological group `G` equipped with a locally finite left-invariant measure `μ` and a
$D'$-sequence `U : DPrimeSequence G μ`.

For every trace-class operator `T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ` (`T.nuclearENorm ≠ ∞`) with unique
Hilbert–Schmidt kernel `K : Lp ℂ 2 (μ.prod μ)` (`hilbertSchmidtIntegralCLM K = T`):

1. **Schmidt termwise averaging and maximal domination**: the product averages of `K` over
   `(x, y) • U.prodSelf.sets k` expand as an unconditional sum of products of one-variable averages
   along the Schmidt expansion `K = ∑' i, σ i • rankOneKernelL2 (u i) (e i)`, and the product
   maximal function is bounded pointwise everywhere by
   `∑' i, ENNReal.ofReal (σ i) * M_U (u i) x * M_U (e i) y`.
2. **Strong-type `(2, 2)` diagonal control**: applying the strong-type `(2, 2)` maximal inequality
   for `U` shows that the diagonal majorant has finite `μ`-integral, hence `μ`-almost every diagonal
   point `(x, x)` has finite product maximal function and is a $D'$-regular point of `K` with
   `U.prodSelf.smoothening K (x, x) = ∑' i, (σ i : ℂ) * u i x * conj (e i x)`.
3. **Brislawn trace and multiplier formulas**: `x ↦ U.prodSelf.smoothening K (x, x)` is
   `μ`-integrable with `L¹` norm bounded by `T.nuclearENorm.toReal`,
   `T.operatorTrace = ∫ x, U.prodSelf.smoothening K (x, x) ∂μ`, and for every `ρ : Lp ℂ ∞ μ`,
   `(Lp.mulOp ρ ∘L T).operatorTrace = ∫ x, ρ x * U.prodSelf.smoothening K (x, x) ∂μ`.
4. **Continuous left-multiplier commutation and continuous-kernel specialization**: left
   multiplication of `K` by a continuous `L∞` function `ρ : G → ℂ` commutes with
   `U.prodSelf.smoothening` at every point of finite product maximal function (and preserves
   regularity wherever `ρ x ≠ 0`), and when `K` has a continuous representative `k₀`, the trace
   formulas hold directly with `k₀ (x, x)`.

## Main declarations

* `MeasureTheory.hasSum_setAverage_prodSelf_of_schmidt`: termwise Schmidt expansion of product
  translate averages of an `L²(μ ⊗ μ)` kernel.
* `MeasureTheory.dSequenceMaximalFunction_prodSelf_le_tsum_schmidt`: pointwise Schmidt maximal
  domination for the product D-sequence.
* `MeasureTheory.ae_dSequenceMaximalFunction_diag_lt_top_of_nuclearENorm_ne_top`: almost-everywhere
  finiteness of the product maximal function on the diagonal for trace-class kernels.
* `MeasureTheory.ae_isDPrimeRegularPoint_diag_of_nuclearENorm_ne_top`: almost-everywhere
  $D'$-regularity on the diagonal for trace-class kernels.
* `MeasureTheory.integrable_diag_dPrimeSmoothening_of_nuclearENorm_ne_top`,
  `MeasureTheory.integral_norm_diag_dPrimeSmoothening_le`: diagonal `L¹(μ)` integrability and sharp
  trace-norm bound.
* `MeasureTheory.operatorTrace_eq_integral_diag_dPrimeSmoothening`,
  `MeasureTheory.operatorTrace_mulOp_eq_integral_diag_dPrimeSmoothening`: unweighted Brislawn trace
  and `L∞`-multiplier trace formulas.
* `MeasureTheory.isDPrimeRegularPoint_mulLeftKernel_iff_of_continuous`,
  `MeasureTheory.dPrimeSmoothening_mulLeftKernel_of_continuous`,
  `MeasureTheory.dPrimeSmoothening_diag_mulLeftKernel_ae_eq_of_continuous`: commutation of
  `DPrimeSequence.smoothening` with continuous left multipliers.
* `MeasureTheory.dPrimeSmoothening_eq_of_continuous_kernel`,
  `MeasureTheory.integrable_diag_of_continuous_kernel`,
  `MeasureTheory.integral_norm_diag_le_of_continuous_kernel`,
  `MeasureTheory.operatorTrace_eq_integral_diag_of_continuous_kernel`,
  `MeasureTheory.operatorTrace_mulOp_eq_integral_diag_of_continuous_kernel`: continuous-kernel
  specializations of Brislawn's trace formulas.

## Source correspondence

Formalizes the unweighted Haar-measure Brislawn diagonal smoothening, maximal domination,
continuous left-multiplier commutation, and trace formulas on locally compact second-countable
groups equipped with $D'$-sequences.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Measure Set Topology InnerProductSpace
open scoped ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

/-! ### 1. Product translate sets, Schmidt averaging, and maximal domination -/

section SchmidtAveraging

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G}

private lemma smul_prodSelf_sets [SFinite μ] (U : DPrimeSequence G μ) (x y : G) (k : ℕ) :
    (x, y) • U.prodSelf.sets k = (x • U.sets k) ×ˢ (y • U.sets k) := by
  rw [DPrimeSequence.prodSelf_sets]
  ext ⟨a, b⟩
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, hab⟩
    cases hab
    exact ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
  · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
    exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩

private lemma prod_measure_smul_prodSelf [SFinite μ] (U : DPrimeSequence G μ) (x y : G) (k : ℕ) :
    (μ.prod μ) ((x, y) • U.prodSelf.sets k) = μ (x • U.sets k) * μ (y • U.sets k) := by
  rw [smul_prodSelf_sets, Measure.prod_prod]

private lemma prod_measureReal_smul_prodSelf [SFinite μ] (U : DPrimeSequence G μ)
    (x y : G) (k : ℕ) :
    (μ.prod μ).real ((x, y) • U.prodSelf.sets k) =
      μ.real (x • U.sets k) * μ.real (y • U.sets k) := by
  rw [measureReal_def, prod_measure_smul_prodSelf, ENNReal.toReal_mul, measureReal_def,
    measureReal_def]

private lemma inner_indicatorConstLp_eq_setIntegral {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {S : Set α} (hS : MeasurableSet S) (hSfin : ν S ≠ ∞) (F : Lp ℂ 2 ν) :
    ⟪indicatorConstLp (μ := ν) 2 hS hSfin (1 : ℂ), F⟫_ℂ = ∫ p in S, F p ∂ν := by
  rw [L2.inner_def, ← integral_indicator hS]
  refine integral_congr_ae ?_
  filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := ν) (hs := hS) (hμs := hSfin) (c := (1 : ℂ))]
    with p hp
  rw [hp, RCLike.inner_apply]
  by_cases hpS : p ∈ S
  · simp [hpS]
  · simp [hpS]

private lemma setLIntegral_enorm_le_rpow_mul_enorm {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {S : Set α} (F : Lp ℂ 2 ν) :
    ∫⁻ p in S, ‖F p‖ₑ ∂ν ≤ (ν S) ^ (1 / 2 : ℝ) * ‖F‖ₑ := by
  have hpq : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (ν.restrict S) hpq
    (f := fun _ : α ↦ (1 : ℝ≥0∞)) aemeasurable_const
    (Lp.aestronglyMeasurable F).restrict.eNorm
  have h1 : (∫⁻ p in S, (fun _ : α ↦ (1 : ℝ≥0∞)) p * ‖F p‖ₑ ∂ν) =
      ∫⁻ p in S, ‖F p‖ₑ ∂ν := by
    simp only [one_mul]
  have h2 : (∫⁻ _ in S, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) = (ν S) ^ (1 / 2 : ℝ) := by
    simp
  have h3 : (∫⁻ p in S, ‖F p‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) ≤ ‖F‖ₑ := by
    have hle : ∫⁻ p in S, ‖F p‖ₑ ^ (2 : ℝ) ∂ν ≤ ∫⁻ p, ‖F p‖ₑ ^ (2 : ℝ) ∂ν :=
      setLIntegral_le_lintegral S _
    calc (∫⁻ p in S, ‖F p‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)
        ≤ (∫⁻ p, ‖F p‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by gcongr
      _ = eLpNorm (⇑F) 2 ν := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            (Lp.aestronglyMeasurable F)]
          simp
      _ = ‖F‖ₑ := by
          rw [← ofReal_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top F)]
  rw [← h1]
  refine hcs.trans ?_
  rw [h2]
  exact mul_le_mul_right h3 _

private lemma lintegral_mul_enorm_le_one {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {u v : Lp ℂ 2 ν} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∫⁻ x, ‖u x‖ₑ * ‖v x‖ₑ ∂ν ≤ 1 := by
  have hpq : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq
    (Lp.aestronglyMeasurable u).eNorm (Lp.aestronglyMeasurable v).eNorm
  have hnorm (w : Lp ℂ 2 ν) (hw : ‖w‖ = 1) :
      (∫⁻ x, ‖w x‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) = 1 := by
    have heq : (∫⁻ x, ‖w x‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) = eLpNorm (⇑w) 2 ν := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable w)]
      simp
    rw [heq, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top w), ← Lp.norm_def, hw, ENNReal.ofReal_one]
  exact hcs.trans (by rw [hnorm u hu, hnorm v hv, mul_one])

/-- Termwise Schmidt expansion of the product translate average of an `L²(μ ⊗ μ)` kernel `K`:
if `K = ∑' i, (σ i : ℂ) • rankOneKernelL2 (u i) (e i)` unconditionally in `Lp ℂ 2 (μ.prod μ)`,
then for every `x y : G` and every `k : ℕ`, the average of `K` over `(x, y) • U.prodSelf.sets k`
equals the unconditional sum of `(σ i : ℂ) * (⨍ u i on x•U_k) * conj (⨍ e i on y•U_k)`. -/
theorem hasSum_setAverage_prodSelf_of_schmidt [SFinite μ] [μ.IsMulLeftInvariant]
    [MeasurableMul G] (U : DPrimeSequence G μ)
    {ι : Type*} {e u : ι → Lp ℂ 2 μ} {σ : ι → ℝ} {K : Lp ℂ 2 (μ.prod μ)}
    (hsum : HasSum (fun i : ι ↦ (σ i : ℂ) • rankOneKernelL2 (u i) (e i)) K)
    (x y : G) (k : ℕ) :
    HasSum
      (fun i : ι ↦ (σ i : ℂ) * (⨍ x' in x • U.sets k, u i x' ∂μ) *
        starRingEnd ℂ (⨍ y' in y • U.sets k, e i y' ∂μ))
      (⨍ p in (x, y) • U.prodSelf.sets k, K p ∂(μ.prod μ)) := by
  let S : Set (G × G) := (x, y) • U.prodSelf.sets k
  have hS_eq : S = (x • U.sets k) ×ˢ (y • U.sets k) := smul_prodSelf_sets U x y k
  have hS_meas : MeasurableSet S :=
    hS_eq ▸ (U.measurableSet_smul x k).prod (U.measurableSet_smul y k)
  have hS_fin : (μ.prod μ) S ≠ ∞ := by
    rw [prod_measure_smul_prodSelf, U.measure_smul x k, U.measure_smul y k]
    exact ENNReal.mul_ne_top (U.measure_ne_top k) (U.measure_ne_top k)
  let indS : Lp ℂ 2 (μ.prod μ) := indicatorConstLp (μ := μ.prod μ) 2 hS_meas hS_fin (1 : ℂ)
  have hsum_int : HasSum (fun i : ι ↦
      ⟪indS, (σ i : ℂ) • rankOneKernelL2 (u i) (e i)⟫_ℂ) ⟪indS, K⟫_ℂ :=
    hsum.mapL (innerSL ℂ indS)
  have hsum_avg : HasSum (fun i : ι ↦
      (((μ.prod μ).real S)⁻¹ : ℂ) * ⟪indS, (σ i : ℂ) • rankOneKernelL2 (u i) (e i)⟫_ℂ)
      ((((μ.prod μ).real S)⁻¹ : ℂ) * ⟪indS, K⟫_ℂ) :=
    hsum_int.mul_left (((μ.prod μ).real S)⁻¹ : ℂ)
  have hrhs : (((μ.prod μ).real S)⁻¹ : ℂ) * ⟪indS, K⟫_ℂ =
      ⨍ p in S, K p ∂(μ.prod μ) := by
    rw [inner_indicatorConstLp_eq_setIntegral hS_meas hS_fin K, setAverage_eq, Complex.real_smul,
      Complex.ofReal_inv]
  rw [hrhs] at hsum_avg
  refine hsum_avg.congr_fun fun i ↦ ?_
  rw [inner_smul_right, inner_indicatorConstLp_eq_setIntegral hS_meas hS_fin]
  have hprod_int : ∫ p in S, rankOneKernelL2 (u i) (e i) p ∂(μ.prod μ) =
      (∫ x' in x • U.sets k, u i x' ∂μ) * starRingEnd ℂ (∫ y' in y • U.sets k, e i y' ∂μ) := by
    rw [integral_congr_ae (ae_restrict_of_ae (coeFn_rankOneKernelL2 (u i) (e i))), hS_eq,
      setIntegral_prod_mul (⇑(u i)) (fun y' ↦ starRingEnd ℂ (e i y')) (x • U.sets k) (y • U.sets k),
      integral_conj]
  rw [hprod_int, prod_measureReal_smul_prodSelf, Complex.ofReal_mul, mul_inv,
    setAverage_eq, setAverage_eq, Complex.real_smul, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_inv, map_mul, map_inv₀, Complex.conj_ofReal]
  ring

/-- Pointwise Schmidt maximal domination for the product D-sequence: if
`K = ∑' i, (σ i : ℂ) • rankOneKernelL2 (u i) (e i)` in `Lp ℂ 2 (μ.prod μ)` with `0 ≤ σ i`, then
at **every** point `(x, y) : G × G`, the product maximal function of `K` is bounded by
`∑' i, ENNReal.ofReal (σ i) * M_U (u i) x * M_U (e i) y`. -/
theorem dSequenceMaximalFunction_prodSelf_le_tsum_schmidt [SFinite μ] [μ.IsMulLeftInvariant]
    [MeasurableMul G] (U : DPrimeSequence G μ)
    {ι : Type*} {e u : ι → Lp ℂ 2 μ} {σ : ι → ℝ} (hσ : ∀ i, 0 ≤ σ i) {K : Lp ℂ 2 (μ.prod μ)}
    (hsum : HasSum (fun i : ι ↦ (σ i : ℂ) • rankOneKernelL2 (u i) (e i)) K) (x y : G) :
    dSequenceMaximalFunction U.prodSelf.toDSequence (K : G × G → ℂ) (x, y) ≤
      ∑' i : ι, ENNReal.ofReal (σ i) *
        dSequenceMaximalFunction U.toDSequence (u i : G → ℂ) x *
        dSequenceMaximalFunction U.toDSequence (e i : G → ℂ) y := by
  refine dSequenceMaximalFunction_le fun k ↦ ?_
  let S : Set (G × G) := (x, y) • U.prodSelf.sets k
  have hS_eq : S = (x • U.sets k) ×ˢ (y • U.sets k) := smul_prodSelf_sets U x y k
  have hS_fin : (μ.prod μ) S ≠ ∞ := by
    rw [prod_measure_smul_prodSelf, U.measure_smul x k, U.measure_smul y k]
    exact ENNReal.mul_ne_top (U.measure_ne_top k) (U.measure_ne_top k)
  let B : ℝ≥0∞ := ∑' i : ι, ENNReal.ofReal (σ i) *
    (∫⁻ a in x • U.sets k, ‖u i a‖ₑ ∂μ) * (∫⁻ b in y • U.sets k, ‖e i b‖ₑ ∂μ)
  have hlint_le : ∫⁻ p in S, ‖K p‖ₑ ∂(μ.prod μ) ≤ B := by
    let term : ι → Lp ℂ 2 (μ.prod μ) := fun i ↦ (σ i : ℂ) • rankOneKernelL2 (u i) (e i)
    let L : Filter (Finset ι) := (SummationFilter.unconditional ι).filter
    have hlim_sub : Tendsto (fun s : Finset ι ↦ ‖K - ∑ i ∈ s, term i‖ₑ) L (𝓝 0) := by
      have hsub : Tendsto (fun s : Finset ι ↦ K - ∑ i ∈ s, term i) L (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := K)).sub hsum
      simpa only [Function.comp_def, eNorm_zero] using
        (continuous_eNorm (E := Lp ℂ 2 (μ.prod μ)).tendsto 0).comp hsub
    have hlim_rhs : Tendsto (fun s : Finset ι ↦
        ((μ.prod μ) S) ^ (1 / 2 : ℝ) * ‖K - ∑ i ∈ s, term i‖ₑ + B) L (𝓝 B) := by
      have hmul : Tendsto (fun s : Finset ι ↦
          ((μ.prod μ) S) ^ (1 / 2 : ℝ) * ‖K - ∑ i ∈ s, term i‖ₑ) L (𝓝 0) := by
        have hfin_pow : ((μ.prod μ) S) ^ (1 / 2 : ℝ) ≠ ∞ :=
          ENNReal.rpow_ne_top_of_nonneg (by norm_num) hS_fin
        simpa only [mul_zero] using
          ENNReal.Tendsto.const_mul hlim_sub (Or.inr hfin_pow)
      simpa only [zero_add] using hmul.add tendsto_const_nhds
    refine ge_of_tendsto hlim_rhs (Eventually.of_forall fun s ↦ ?_)
    have htri : ∫⁻ p in S, ‖K p‖ₑ ∂(μ.prod μ) ≤
        ∫⁻ p in S, ‖(K - ∑ i ∈ s, term i) p‖ₑ ∂(μ.prod μ) +
          ∫⁻ p in S, ‖(∑ i ∈ s, term i) p‖ₑ ∂(μ.prod μ) := by
      have hsum_ae : ∀ᵐ p ∂(μ.prod μ).restrict S,
          ‖K p‖ₑ ≤ ‖(K - ∑ i ∈ s, term i) p‖ₑ + ‖(∑ i ∈ s, term i) p‖ₑ := by
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub K (∑ i ∈ s, term i))] with p hp
        rw [hp, Pi.sub_apply]
        simpa only [sub_add_cancel] using eNorm_add_le (K p - (∑ i ∈ s, term i) p)
          ((∑ i ∈ s, term i) p)
      exact (lintegral_mono_ae hsum_ae).trans_eq
        (lintegral_add_left' (Lp.aestronglyMeasurable _).restrict.eNorm _)
    have hpart1 : ∫⁻ p in S, ‖(K - ∑ i ∈ s, term i) p‖ₑ ∂(μ.prod μ) ≤
        ((μ.prod μ) S) ^ (1 / 2 : ℝ) * ‖K - ∑ i ∈ s, term i‖ₑ :=
      setLIntegral_enorm_le_rpow_mul_enorm (K - ∑ i ∈ s, term i)
    have hpart2 : ∫⁻ p in S, ‖(∑ i ∈ s, term i) p‖ₑ ∂(μ.prod μ) ≤ B := by
      have hfin_ae : ∀ᵐ p ∂(μ.prod μ).restrict S,
          ‖(∑ i ∈ s, term i) p‖ₑ ≤ ∑ i ∈ s, ‖term i p‖ₑ := by
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_fun_finsetSum s term)] with p hp
        rw [hp]
        exact eNorm_sum_le s fun i ↦ term i p
      have hterm_lint (i : ι) : ∫⁻ p in S, ‖term i p‖ₑ ∂(μ.prod μ) =
          ENNReal.ofReal (σ i) * (∫⁻ a in x • U.sets k, ‖u i a‖ₑ ∂μ) *
            (∫⁻ b in y • U.sets k, ‖e i b‖ₑ ∂μ) := by
        have hae : ∀ᵐ p ∂(μ.prod μ).restrict S,
            ‖term i p‖ₑ = ENNReal.ofReal (σ i) * (‖u i p.1‖ₑ * ‖e i p.2‖ₑ) := by
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul (σ i : ℂ) (rankOneKernelL2 (u i) (e i))),
            ae_restrict_of_ae (coeFn_rankOneKernelL2 (u i) (e i))] with p hsmul hrk
          rw [hsmul, Pi.smul_apply, smul_eq_mul, hrk, eNorm_mul, eNorm_mul, ← ofReal_norm,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hσ i), RCLike.eNorm_conj]
        rw [lintegral_congr_ae hae, lintegral_const_mul' (ENNReal.ofReal (σ i)) _
            ENNReal.ofReal_ne_top,
          hS_eq, ← Measure.prod_restrict,
          lintegral_prod_mul (Lp.aestronglyMeasurable (u i)).restrict.eNorm
            (Lp.aestronglyMeasurable (e i)).restrict.eNorm, mul_assoc]
      calc ∫⁻ p in S, ‖(∑ i ∈ s, term i) p‖ₑ ∂(μ.prod μ)
          ≤ ∫⁻ p in S, ∑ i ∈ s, ‖term i p‖ₑ ∂(μ.prod μ) := lintegral_mono_ae hfin_ae
        _ = ∑ i ∈ s, ∫⁻ p in S, ‖term i p‖ₑ ∂(μ.prod μ) :=
            lintegral_finsetSum' s fun i _ ↦ (Lp.aestronglyMeasurable (term i)).restrict.eNorm
        _ = ∑ i ∈ s, ENNReal.ofReal (σ i) * (∫⁻ a in x • U.sets k, ‖u i a‖ₑ ∂μ) *
              (∫⁻ b in y • U.sets k, ‖e i b‖ₑ ∂μ) := Finset.sum_congr rfl fun i _ ↦ hterm_lint i
        _ ≤ B := sum_le_tsum s
    exact htri.trans (add_le_add hpart1 hpart2)
  change ⨍⁻ p in S, ‖K p‖ₑ ∂(μ.prod μ) ≤ _
  rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
  calc ((μ.prod μ) S)⁻¹ * ∫⁻ p in S, ‖K p‖ₑ ∂(μ.prod μ)
      ≤ ((μ.prod μ) S)⁻¹ * B := mul_le_mul_right hlint_le _
    _ = ∑' i : ι, ENNReal.ofReal (σ i) *
          (⨍⁻ a in x • U.sets k, ‖u i a‖ₑ ∂μ) * (⨍⁻ b in y • U.sets k, ‖e i b‖ₑ ∂μ) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun i ↦ ?_
        rw [prod_measure_smul_prodSelf, ENNReal.mul_inv (Or.inl (by
            rw [U.measure_smul x k]; exact U.measure_ne_zero k)) (Or.inl (by
            rw [U.measure_smul x k]; exact U.measure_ne_top k)),
          setLAverage_eq, setLAverage_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
        ring
    _ ≤ ∑' i : ι, ENNReal.ofReal (σ i) *
          dSequenceMaximalFunction U.toDSequence (u i : G → ℂ) x *
          dSequenceMaximalFunction U.toDSequence (e i : G → ℂ) y := by
        refine _root_.tsum_le_tsum fun i ↦ ?_
        gcongr
        · exact setLAverage_le_dSequenceMaximalFunction U.toDSequence (u i : G → ℂ) x k
        · exact setLAverage_le_dSequenceMaximalFunction U.toDSequence (e i : G → ℂ) y k

end SchmidtAveraging

/-! ### 2. Unweighted Brislawn trace theorems on `(G, μ)` -/

section UnweightedBrislawn

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsLocallyFiniteMeasure μ] [μ.IsMulLeftInvariant]

private lemma mul_le_rpow_two_add_rpow_two (a b : ℝ≥0∞) :
    a * b ≤ a ^ (2 : ℝ) + b ^ (2 : ℝ) := by
  rcases le_total a b with h | h
  · calc a * b ≤ b * b := mul_le_mul_left h b
      _ = b ^ (2 : ℝ) := by rw [ENNReal.rpow_two, sq]
      _ ≤ a ^ (2 : ℝ) + b ^ (2 : ℝ) := le_add_self
  · calc a * b ≤ a * a := mul_le_mul_right h a
      _ = a ^ (2 : ℝ) := by rw [ENNReal.rpow_two, sq]
      _ ≤ a ^ (2 : ℝ) + b ^ (2 : ℝ) := le_self_add

omit [LocallyCompactSpace G] in
private lemma lintegral_dSequenceMaximalFunction_sq_le_of_norm_eq_one
    (U : DPrimeSequence G μ) {w : Lp ℂ 2 μ} (hw : ‖w‖ = 1) :
    ∫⁻ x, dSequenceMaximalFunction U.toDSequence (w : G → ℂ) x ^ (2 : ℝ) ∂μ ≤
      ENNReal.ofReal (2 * (2⁻¹ : ℝ) ^ (1 - (2 : ℝ)) / (2 - 1)) *
        (ENNReal.ofReal 2 * ENNReal.ofReal U.doublingConst) := by
  have hstrong := lintegral_rpow_dSequenceMaximalFunction_le U.toDSequence (p := 2) (by norm_num)
    (Lp.aestronglyMeasurable w).aemeasurable
  have hw_sq : ∫⁻ x, ‖w x‖ₑ ^ (2 : ℝ) ∂μ = 1 := by
    have hnorm := eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable w)
    simp only [ENNReal.toReal_ofNat] at hnorm
    have h1 : (∫⁻ x, ‖w x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = 1 := by
      rw [← hnorm, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top w), ← Lp.norm_def, hw,
        ENNReal.ofReal_one]
    have hsq := congrArg (· ^ (2 : ℝ)) h1
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
      ENNReal.one_rpow] at hsq
    exact hsq
  simpa only [hw_sq, mul_one] using hstrong

/-- Internal core engine assembling all diagonal properties of a trace-class kernel `K` on
`(G, μ)` from a single Schmidt expansion. -/
private theorem brislawn_core (U : DPrimeSequence G μ)
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : T.nuclearENorm ≠ ∞)
    {K : Lp ℂ 2 (μ.prod μ)} (hK : hilbertSchmidtIntegralCLM K = T) :
    (∀ᵐ x ∂μ, dSequenceMaximalFunction U.prodSelf.toDSequence (K : G × G → ℂ) (x, x) < ⊤) ∧
    (∀ᵐ x ∂μ, IsDPrimeRegularPoint U.prodSelf (K : G × G → ℂ) (x, x)) ∧
    Integrable (fun x ↦ U.prodSelf.smoothening (K : G × G → ℂ) (x, x)) μ ∧
    (∫ x, ‖U.prodSelf.smoothening (K : G × G → ℂ) (x, x)‖ ∂μ ≤ T.nuclearENorm.toReal) ∧
    (T.operatorTrace = ∫ x, U.prodSelf.smoothening (K : G × G → ℂ) (x, x) ∂μ) ∧
    (∀ ρ : Lp ℂ ∞ μ,
      Integrable (fun x ↦ ρ x * U.prodSelf.smoothening (K : G × G → ℂ) (x, x)) μ ∧
      (Lp.mulOp ρ ∘L T).operatorTrace =
        ∫ x, ρ x * U.prodSelf.smoothening (K : G × G → ℂ) (x, x) ∂μ) := by
  obtain ⟨ι, hcount, e, u, σ, he, hu, hσ_pos, hσ_sum, htsum_σ, hsum_ker, -, htr_mul⟩ :=
    exists_schmidt_kernel_expansion hT hK
  have hσ0 (i : ι) : 0 ≤ σ i := (hσ_pos i).le
  -- Step 1: Diagonal maximal majorant `H` has finite `μ`-lintegral.
  let M_u : ι → G → ℝ≥0∞ := fun i x ↦ dSequenceMaximalFunction U.toDSequence (u i : G → ℂ) x
  let M_e : ι → G → ℝ≥0∞ := fun i x ↦ dSequenceMaximalFunction U.toDSequence (e i : G → ℂ) x
  let H : G → ℝ≥0∞ := fun x ↦ ∑' i : ι, ENNReal.ofReal (σ i) * M_u i x * M_e i x
  have hMu_meas (i : ι) : Measurable (M_u i) :=
    measurable_dSequenceMaximalFunction U.toDSequence (Lp.aestronglyMeasurable (u i)).eNorm
  have hMe_meas (i : ι) : Measurable (M_e i) :=
    measurable_dSequenceMaximalFunction U.toDSequence (Lp.aestronglyMeasurable (e i)).eNorm
  have hH_meas : Measurable H :=
    Measurable.tsum fun i ↦ ((measurable_const.mul (hMu_meas i)).mul (hMe_meas i))
  let C₂ : ℝ≥0∞ := ENNReal.ofReal (2 * (2⁻¹ : ℝ) ^ (1 - (2 : ℝ)) / (2 - 1)) *
    (ENNReal.ofReal 2 * ENNReal.ofReal U.doublingConst)
  have hC₂_ne : C₂ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hH_lint_ne : ∫⁻ x, H x ∂μ ≠ ∞ := by
    have htsum_eq : ∫⁻ x, H x ∂μ =
        ∑' i : ι, ENNReal.ofReal (σ i) * ∫⁻ x, M_u i x * M_e i x ∂μ := by
      dsimp only [H]
      rw [lintegral_tsum (f := fun i x ↦ ENNReal.ofReal (σ i) * M_u i x * M_e i x)
        fun i ↦ ((measurable_const.mul (hMu_meas i)).mul (hMe_meas i)).aemeasurable]
      refine tsum_congr fun i ↦ ?_
      simp_rw [mul_assoc]
      exact lintegral_const_mul _ ((hMu_meas i).mul (hMe_meas i))
    have hterm_le (i : ι) : ∫⁻ x, M_u i x * M_e i x ∂μ ≤ C₂ + C₂ := by
      calc ∫⁻ x, M_u i x * M_e i x ∂μ
          ≤ ∫⁻ x, (M_u i x ^ (2 : ℝ) + M_e i x ^ (2 : ℝ)) ∂μ :=
            lintegral_mono fun x ↦ mul_le_rpow_two_add_rpow_two (M_u i x) (M_e i x)
        _ = (∫⁻ x, M_u i x ^ (2 : ℝ) ∂μ) + ∫⁻ x, M_e i x ^ (2 : ℝ) ∂μ :=
            lintegral_add_left ((hMu_meas i).pow_const (2 : ℝ)) _
        _ ≤ C₂ + C₂ := add_le_add
            (lintegral_dSequenceMaximalFunction_sq_le_of_norm_eq_one U (hu.1 i))
            (lintegral_dSequenceMaximalFunction_sq_le_of_norm_eq_one U (he.1 i))
    have hle : ∫⁻ x, H x ∂μ ≤ (C₂ + C₂) * ∑' i : ι, ENNReal.ofReal (σ i) := by
      rw [htsum_eq, ← ENNReal.tsum_mul_left]
      exact _root_.tsum_le_tsum fun i ↦ by
        rw [mul_comm]
        exact mul_le_mul_left (hterm_le i) _
    have hsum_σ_ne : (∑' i : ι, ENNReal.ofReal (σ i)) ≠ ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hσ0 hσ_sum]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨hC₂_ne, hC₂_ne⟩) hsum_σ_ne)
      hle
  have hH_ae : ∀ᵐ x ∂μ, H x < ∞ := ae_lt_top hH_meas hH_lint_ne
  -- Step 2: Maximal function on the diagonal is finite μ-a.e.
  have hM_diag : ∀ᵐ x ∂μ,
      dSequenceMaximalFunction U.prodSelf.toDSequence (K : G × G → ℂ) (x, x) < ⊤ :=
    hH_ae.mono fun x hx ↦
      (dSequenceMaximalFunction_prodSelf_le_tsum_schmidt U hσ0 hsum_ker x x).trans_lt hx
  -- Step 3: Lebesgue differentiation for every u_i and e_i, plus Tannery domination.
  have hu_diff : ∀ᵐ x ∂μ, ∀ i : ι,
      Tendsto (fun k : ℕ ↦ ⨍ x' in x • U.sets k, u i x' ∂μ) atTop (𝓝 (u i x)) :=
    ae_all_iff.2 fun i ↦
      ae_tendsto_setAverage_dPrimeSequence U ((Lp.memLp (u i)).locallyIntegrable (by norm_num))
  have he_diff : ∀ᵐ x ∂μ, ∀ i : ι,
      Tendsto (fun k : ℕ ↦ ⨍ y' in x • U.sets k, e i y' ∂μ) atTop (𝓝 (e i x)) :=
    ae_all_iff.2 fun i ↦
      ae_tendsto_setAverage_dPrimeSequence U ((Lp.memLp (e i)).locallyIntegrable (by norm_num))
  have hdiag_tendsto : ∀ᵐ x ∂μ,
      Tendsto (fun k : ℕ ↦ ⨍ p in (x, x) • U.prodSelf.sets k, K p ∂(μ.prod μ))
        atTop (𝓝 (∑' i : ι, (σ i : ℂ) * u i x * starRingEnd ℂ (e i x))) := by
    filter_upwards [hH_ae, hu_diff, he_diff] with x hHx hux hex
    have hterm_lt (i : ι) : ENNReal.ofReal (σ i) * M_u i x * M_e i x < ∞ :=
      (le_tsum (f := fun j : ι ↦ ENNReal.ofReal (σ j) * M_u j x * M_e j x) i).trans_lt hHx
    let b : ι → ℝ := fun i ↦ (ENNReal.ofReal (σ i) * M_u i x * M_e i x).toReal
    have hb_sum : Summable b := ENNReal.summable_toReal hHx.ne
    have hpt (i : ι) :
        Tendsto (fun k : ℕ ↦ (σ i : ℂ) * (⨍ x' in x • U.sets k, u i x' ∂μ) *
            starRingEnd ℂ (⨍ y' in x • U.sets k, e i y' ∂μ))
          atTop (𝓝 ((σ i : ℂ) * u i x * starRingEnd ℂ (e i x))) :=
      (tendsto_const_nhds.mul (hux i)).mul
        ((Complex.continuous_conj.tendsto _).comp (hex i))
    have hbound : ∀ k : ℕ, ∀ i : ι,
        ‖(σ i : ℂ) * (⨍ x' in x • U.sets k, u i x' ∂μ) *
            starRingEnd ℂ (⨍ y' in x • U.sets k, e i y' ∂μ)‖ ≤ b i := fun k i ↦ by
      have hmeas_top : μ (x • U.sets k) ≠ ∞ := by rw [U.measure_smul x k]; exact U.measure_ne_top k
      have : IsFiniteMeasure (μ.restrict (x • U.sets k)) := ⟨by simpa using hmeas_top.lt_top⟩
      have hu_on : IntegrableOn (u i : G → ℂ) (x • U.sets k) μ :=
        ((Lp.memLp (u i)).restrict (s := x • U.sets k)).integrable (by norm_num)
      have he_on : IntegrableOn (e i : G → ℂ) (x • U.sets k) μ :=
        ((Lp.memLp (e i)).restrict (s := x • U.sets k)).integrable (by norm_num)
      have havg_enorm (w : Lp ℂ 2 μ) (hw_on : IntegrableOn (w : G → ℂ) (x • U.sets k) μ) :
          ‖⨍ z in x • U.sets k, w z ∂μ‖ₑ ≤
            dSequenceMaximalFunction U.toDSequence (w : G → ℂ) x := by
        have hmeas_pos : μ (x • U.sets k) ≠ 0 := by
          rw [U.measure_smul x k]; exact U.measure_ne_zero k
        have hreal_pos : 0 < μ.real (x • U.sets k) := ENNReal.toReal_pos hmeas_pos hmeas_top
        have h1 : ‖⨍ z in x • U.sets k, w z ∂μ‖ ≤
            (μ.real (x • U.sets k))⁻¹ * ∫ z in x • U.sets k, ‖w z‖ ∂μ := by
          rw [setAverage_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 measureReal_nonneg)]
          exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
            (inv_nonneg.2 measureReal_nonneg)
        have h2 : ⨍⁻ z in x • U.sets k, ‖w z‖ₑ ∂μ =
            ENNReal.ofReal ((μ.real (x • U.sets k))⁻¹ * ∫ z in x • U.sets k, ‖w z‖ ∂μ) := by
          rw [setLAverage_eq, ENNReal.div_eq_inv_mul,
            ← ofReal_integral_norm_eq_lintegral_eNorm hw_on,
            ENNReal.ofReal_mul (inv_nonneg.2 hreal_pos.le), ENNReal.ofReal_inv_of_pos hreal_pos,
            measureReal_def, ENNReal.ofReal_toReal hmeas_top]
        rw [← ofReal_norm]
        exact (ENNReal.ofReal_le_ofReal h1).trans
          (h2 ▸ setLAverage_le_dSequenceMaximalFunction U.toDSequence (w : G → ℂ) x k)
      have he_le : ‖(σ i : ℂ) * (⨍ x' in x • U.sets k, u i x' ∂μ) *
            starRingEnd ℂ (⨍ y' in x • U.sets k, e i y' ∂μ)‖ₑ ≤
          ENNReal.ofReal (σ i) * M_u i x * M_e i x := by
        rw [eNorm_mul, eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hσ0 i), RCLike.eNorm_conj]
        exact mul_le_mul (mul_le_mul_right (havg_enorm (u i) hu_on) _)
          (havg_enorm (e i) he_on) bot_le bot_le
      have hto := ENNReal.toReal_mono (hterm_lt i).ne he_le
      simpa only [toReal_eNorm] using hto
    have htsum_lim := tendsto_tsum_of_dominated_convergence hb_sum hpt (Eventually.of_forall hbound)
    exact htsum_lim.congr fun k ↦ (hasSum_setAverage_prodSelf_of_schmidt U hsum_ker x x k).tsum_eq
  -- Step 4: Extract diagonal regularity and Schmidt diagonal identity.
  have hreg_diag : ∀ᵐ x ∂μ, IsDPrimeRegularPoint U.prodSelf (K : G × G → ℂ) (x, x) :=
    hdiag_tendsto.mono fun _ hx ↦ hx.isDPrimeRegularPoint
  have hdiag_eq : (fun x : G ↦ U.prodSelf.smoothening (K : G × G → ℂ) (x, x)) =ᵐ[μ]
      fun x : G ↦ ∑' i : ι, (σ i : ℂ) * u i x * starRingEnd ℂ (e i x) :=
    hdiag_tendsto.mono fun _ hx ↦ hx.dPrimeSmoothening_eq
  -- Step 5: `L¹` integrability and trace-norm bound of the diagonal smoothening.
  let g : ι → G → ℂ := fun i x ↦ (σ i : ℂ) * u i x * starRingEnd ℂ (e i x)
  have hg_meas (i : ι) : AEStronglyMeasurable (g i) μ :=
    ((aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable (u i))).mul
      (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (e i))))
  have hg_lint (i : ι) : ∫⁻ x, ‖g i x‖ₑ ∂μ ≤ ENNReal.ofReal (σ i) := by
    have hpt : (fun x ↦ ‖g i x‖ₑ) = fun x ↦ ENNReal.ofReal (σ i) * (‖u i x‖ₑ * ‖e i x‖ₑ) := by
      ext x
      dsimp only [g]
      rw [eNorm_mul, eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hσ0 i), RCLike.eNorm_conj, mul_assoc]
    rw [hpt, lintegral_const_mul' (ENNReal.ofReal (σ i)) _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal (σ i) * ∫⁻ x, ‖u i x‖ₑ * ‖e i x‖ₑ ∂μ
        ≤ ENNReal.ofReal (σ i) * 1 :=
          mul_le_mul_right (lintegral_mul_enorm_le_one (hu.1 i) (he.1 i)) _
      _ = ENNReal.ofReal (σ i) := mul_one _
  have hg_tsum_lint : ∑' i : ι, ∫⁻ x, ‖g i x‖ₑ ∂μ ≤ ENNReal.ofReal T.nuclearENorm.toReal := by
    rw [← htsum_σ, ENNReal.ofReal_tsum_of_nonneg hσ0 hσ_sum]
    exact _root_.tsum_le_tsum hg_lint
  have hg_tsum_ne : (∑' i : ι, ∫⁻ x, ‖g i x‖ₑ ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hg_tsum_lint
  have hdiag_meas : AEStronglyMeasurable
      (fun x : G ↦ U.prodSelf.smoothening (K : G × G → ℂ) (x, x)) μ :=
    (measurable_diag_dPrimeSmoothening U (Lp.aestronglyMeasurable K)).aestronglyMeasurable
  have hdiag_lint_le : ∫⁻ x, ‖U.prodSelf.smoothening (K : G × G → ℂ) (x, x)‖ₑ ∂μ ≤
      ENNReal.ofReal T.nuclearENorm.toReal := by
    calc ∫⁻ x, ‖U.prodSelf.smoothening (K : G × G → ℂ) (x, x)‖ₑ ∂μ
        = ∫⁻ x, ‖∑' i : ι, g i x‖ₑ ∂μ :=
          lintegral_congr_ae (hdiag_eq.mono fun _ hx ↦ congrArg (‖·‖ₑ) hx)
      _ ≤ ∫⁻ x, ∑' i : ι, ‖g i x‖ₑ ∂μ :=
          lintegral_mono fun x ↦ eNorm_tsum_le_tsum_eNorm
      _ = ∑' i : ι, ∫⁻ x, ‖g i x‖ₑ ∂μ :=
          lintegral_tsum fun i ↦ (hg_meas i).eNorm
      _ ≤ ENNReal.ofReal T.nuclearENorm.toReal := hg_tsum_lint
  have hdiag_int : Integrable (fun x : G ↦ U.prodSelf.smoothening (K : G × G → ℂ) (x, x)) μ :=
    ⟨hdiag_meas, hdiag_lint_le.trans_lt ENNReal.ofReal_lt_top⟩
  have hdiag_norm_le :
      ∫ x, ‖U.prodSelf.smoothening (K : G × G → ℂ) (x, x)‖ ∂μ ≤ T.nuclearENorm.toReal := by
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiag_lint_le
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hdiag_int,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg] at hto
    exact hto
  -- Step 6: Multiplier trace formula and unit-symbol trace formula.
  have hmul_formula : ∀ ρ : Lp ℂ ∞ μ,
      Integrable (fun x ↦ ρ x * U.prodSelf.smoothening (K : G × G → ℂ) (x, x)) μ ∧
      (Lp.mulOp ρ ∘L T).operatorTrace =
        ∫ x, ρ x * U.prodSelf.smoothening (K : G × G → ℂ) (x, x) ∂μ := by
    intro ρ
    have hρ_int : Integrable
        (fun x ↦ ρ x * U.prodSelf.smoothening (K : G × G → ℂ) (x, x)) μ := by
      refine (hdiag_int.norm.const_mul ‖ρ‖).mono'
        ((Lp.aestronglyMeasurable ρ).mul hdiag_meas) ?_
      filter_upwards [Lp.ae_norm_le_norm_top ρ] with x hρ
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hρ (norm_nonneg _)
    refine ⟨hρ_int, ?_⟩
    let ρg : ι → G → ℂ := fun i x ↦ ρ x * g i x
    have hρg_meas (i : ι) : AEStronglyMeasurable (ρg i) μ :=
      (Lp.aestronglyMeasurable ρ).mul (hg_meas i)
    have hρg_lint (i : ι) : ∫⁻ x, ‖ρg i x‖ₑ ∂μ ≤ ‖ρ‖ₑ * ∫⁻ x, ‖g i x‖ₑ ∂μ := by
      calc ∫⁻ x, ‖ρg i x‖ₑ ∂μ
          ≤ ∫⁻ x, ‖ρ‖ₑ * ‖g i x‖ₑ ∂μ := by
            refine lintegral_mono_ae ?_
            filter_upwards [Lp.ae_norm_le_norm_top ρ] with x hx
            rw [eNorm_mul]
            exact mul_le_mul_left
              (by rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hx) _
        _ = ‖ρ‖ₑ * ∫⁻ x, ‖g i x‖ₑ ∂μ := lintegral_const_mul' ‖ρ‖ₑ _ eNorm_ne_top
    have hρg_tsum_ne : (∑' i : ι, ∫⁻ x, ‖ρg i x‖ₑ ∂μ) ≠ ∞ := by
      have hle : (∑' i : ι, ∫⁻ x, ‖ρg i x‖ₑ ∂μ) ≤ ‖ρ‖ₑ * ∑' i : ι, ∫⁻ x, ‖g i x‖ₑ ∂μ := by
        rw [← ENNReal.tsum_mul_left]
        exact _root_.tsum_le_tsum hρg_lint
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top eNorm_ne_top hg_tsum_ne) hle
    have hsum_ae : (fun x ↦ ρ x * U.prodSelf.smoothening (K : G × G → ℂ) (x, x)) =ᵐ[μ]
        fun x ↦ ∑' i : ι, ρg i x := by
      filter_upwards [hdiag_eq] with x hx
      rw [hx, ← tsum_mul_left]
    rw [htr_mul ρ, integral_congr_ae hsum_ae, integral_tsum hρg_meas hρg_tsum_ne]
    refine tsum_congr fun i ↦ ?_
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_mulOp ρ (u i)] with x hmul
    dsimp only [ρg, g]
    rw [RCLike.inner_apply, hmul, smul_eq_mul, RCLike.ofReal_eq_complex_ofReal]
    ring
  have htr_eq : T.operatorTrace = ∫ x, U.prodSelf.smoothening (K : G × G → ℂ) (x, x) ∂μ := by
    have h1 := (hmul_formula (1 : Lp ℂ ∞ μ)).2
    rw [Lp.mulOp_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] at h1
    refine h1.trans (integral_congr_ae ?_)
    filter_upwards [Lp.coeFn_one (E := ℂ) (μ := μ)] with x hx
    rw [hx, Pi.one_apply, one_mul]
  exact ⟨hM_diag, hreg_diag, hdiag_int, hdiag_norm_le, htr_eq, hmul_formula⟩

/-- For any trace-class integral operator `T = hilbertSchmidtIntegralCLM K` on `Lp ℂ 2 μ`,
the product D-sequence maximal function of `K` is finite `μ`-almost everywhere along the diagonal.
-/
theorem ae_dSequenceMaximalFunction_diag_lt_top_of_nuclearENorm_ne_top
    (U : DPrimeSequence G μ) {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : T.nuclearENorm ≠ ∞)
    {K : Lp ℂ 2 (μ.prod μ)} (hK : hilbertSchmidtIntegralCLM K = T) :
    ∀ᵐ x ∂μ, dSequenceMaximalFunction U.prodSelf.toDSequence (K : G × G → ℂ) (x, x) < ⊤ :=
  (brislawn_core U hT hK).1

/-- For any trace-class integral operator `T = hilbertSchmidtIntegralCLM K` on `Lp ℂ 2 μ`,
`μ`-almost every diagonal point `(x, x)` is a $D'$-regular point of `K` along `U.prodSelf`. -/
theorem ae_isDPrimeRegularPoint_diag_of_nuclearENorm_ne_top
    (U : DPrimeSequence G μ) {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : T.nuclearENorm ≠ ∞)
    {K : Lp ℂ 2 (μ.prod μ)} (hK : hilbertSchmidtIntegralCLM K = T) :
    ∀ᵐ x ∂μ, IsDPrimeRegularPoint U.prodSelf (K : G × G → ℂ) (x, x) :=
  (brislawn_core U hT hK).2.1

/-- For any trace-class integral operator `T = hilbertSchmidtIntegralCLM K` on `Lp ℂ 2 μ`,
the diagonal smoothening `x ↦ U.prodSelf.smoothening K (x, x)` is `μ`-integrable. -/
theorem integrable_diag_dPrimeSmoothening_of_nuclearENorm_ne_top
    (U : DPrimeSequence G μ) {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : T.nuclearENorm ≠ ∞)
    {K : Lp ℂ 2 (μ.prod μ)} (hK : hilbertSchmidtIntegralCLM K = T) :
    Integrable (fun x : G ↦ U.prodSelf.smoothening (K : G × G → ℂ) (x, x)) μ :=
  (brislawn_core U hT hK).2.2.1

/-- Sharp `L¹(μ)` norm bound for the diagonal smoothening of a trace-class kernel:
`∫ x, ‖U.prodSelf.smoothening K (x, x)‖ ∂μ ≤ T.nuclearENorm.toReal`. -/
theorem integral_norm_diag_dPrimeSmoothening_le
    (U : DPrimeSequence G μ) {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : T.nuclearENorm ≠ ∞)
    {K : Lp ℂ 2 (μ.prod μ)} (hK : hilbertSchmidtIntegralCLM K = T) :
    ∫ x : G, ‖U.prodSelf.smoothening (K : G × G → ℂ) (x, x)‖ ∂μ ≤
      T.nuclearENorm.toReal :=
  (brislawn_core U hT hK).2.2.2.1

/-- **Brislawn's trace formula on `(G, μ)`**: the canonical operator trace of a trace-class
integral operator `T = hilbertSchmidtIntegralCLM K` equals the integral of the diagonal
$D'$-smoothening `x ↦ U.prodSelf.smoothening K (x, x)`. -/
theorem operatorTrace_eq_integral_diag_dPrimeSmoothening
    (U : DPrimeSequence G μ) {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : T.nuclearENorm ≠ ∞)
    {K : Lp ℂ 2 (μ.prod μ)} (hK : hilbertSchmidtIntegralCLM K = T) :
    T.operatorTrace = ∫ x : G, U.prodSelf.smoothening (K : G × G → ℂ) (x, x) ∂μ :=
  (brislawn_core U hT hK).2.2.2.2.1

/-- **Brislawn's multiplier trace formula on `(G, μ)`**: for every `ρ : Lp ℂ ∞ μ`,
`x ↦ ρ x * U.prodSelf.smoothening K (x, x)` is `μ`-integrable and
`(Lp.mulOp ρ ∘L T).operatorTrace = ∫ x, ρ x * U.prodSelf.smoothening K (x, x) ∂μ`. -/
theorem operatorTrace_mulOp_eq_integral_diag_dPrimeSmoothening
    (U : DPrimeSequence G μ) {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : T.nuclearENorm ≠ ∞)
    {K : Lp ℂ 2 (μ.prod μ)} (hK : hilbertSchmidtIntegralCLM K = T) (ρ : Lp ℂ ∞ μ) :
    Integrable (fun x : G ↦ ρ x * U.prodSelf.smoothening (K : G × G → ℂ) (x, x)) μ ∧
    (Lp.mulOp ρ ∘L T).operatorTrace =
      ∫ x : G, ρ x * U.prodSelf.smoothening (K : G × G → ℂ) (x, x) ∂μ :=
  (brislawn_core U hT hK).2.2.2.2.2 ρ

/-! ### 3. Continuous left-multiplier commutation and continuous-kernel specialization -/

omit [LocallyCompactSpace G] [IsTopologicalGroup G] [BorelSpace G]
  [μ.IsMulLeftInvariant] in
private lemma dSequenceMaximalFunction_mulLeftKernel_lt_top (U : DPrimeSequence G μ)
    {ρ : G → ℂ} {ρ_Lp : Lp ℂ ∞ μ} (hρ_ae : (ρ_Lp : G → ℂ) =ᵐ[μ] ρ)
    (K : Lp ℂ 2 (μ.prod μ)) {p : G × G}
    (hM : dSequenceMaximalFunction U.prodSelf.toDSequence (K : G × G → ℂ) p < ⊤) :
    dSequenceMaximalFunction U.prodSelf.toDSequence
      ((fun q : G × G ↦ ρ q.1) • (K : G × G → ℂ)) p < ⊤ := by
  have hae : ∀ᵐ q ∂(μ.prod μ), ‖ρ q.1 * K q‖ₑ ≤ ‖ρ_Lp‖ₑ * ‖K q‖ₑ := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hρ_ae,
      Measure.quasiMeasurePreserving_fst.ae (Lp.ae_norm_le_norm_top ρ_Lp)] with q hq hle
    rw [eNorm_mul, ← hq]
    exact mul_le_mul_left
      (by rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hle) _
  have hle : dSequenceMaximalFunction U.prodSelf.toDSequence
        ((fun q : G × G ↦ ρ q.1) • (K : G × G → ℂ)) p ≤
      ‖ρ_Lp‖ₑ * dSequenceMaximalFunction U.prodSelf.toDSequence (K : G × G → ℂ) p := by
    calc dSequenceMaximalFunction U.prodSelf.toDSequence
            ((fun q : G × G ↦ ρ q.1) • (K : G × G → ℂ)) p
        ≤ dSequenceMaximalFunction U.prodSelf.toDSequence
            (‖ρ_Lp‖ • (K : G × G → ℂ)) p := by
          refine dSequenceMaximalFunction_mono_ae (hae.mono fun q hq ↦ ?_)
          change ‖ρ q.1 * K q‖ₑ ≤ ‖‖ρ_Lp‖ • K q‖ₑ
          rw [eNorm_smul, ← ofReal_norm (‖ρ_Lp‖), Real.norm_of_nonneg (norm_nonneg ρ_Lp),
            ofReal_norm]
          exact hq
      _ = ‖ρ_Lp‖ₑ * dSequenceMaximalFunction U.prodSelf.toDSequence (K : G × G → ℂ) p := by
          rw [dSequenceMaximalFunction_const_smul]
          simp [← ofReal_norm]
  exact hle.trans_lt (ENNReal.mul_lt_top eNorm_lt_top hM)

omit [LocallyCompactSpace G] in
/-- Equivalence of $D'$-regularity under left multiplication by a continuous function `ρ`
admitting an `Lp ℂ ∞` representative `ρ_Lp` at any point `p = (x, y)` where `ρ x ≠ 0` and the
product maximal function of `K` is finite. -/
theorem isDPrimeRegularPoint_mulLeftKernel_iff_of_continuous (U : DPrimeSequence G μ)
    {ρ : G → ℂ} (hρ_cont : Continuous ρ) {ρ_Lp : Lp ℂ ∞ μ} (hρ_ae : (ρ_Lp : G → ℂ) =ᵐ[μ] ρ)
    (K : Lp ℂ 2 (μ.prod μ)) {p : G × G} (hρ0 : ρ p.1 ≠ 0)
    (hM : dSequenceMaximalFunction U.prodSelf.toDSequence (K : G × G → ℂ) p < ⊤) :
    IsDPrimeRegularPoint U.prodSelf (mulLeftKernel ρ_Lp K : G × G → ℂ) p ↔
      IsDPrimeRegularPoint U.prodSelf (K : G × G → ℂ) p := by
  have hae_ker : (mulLeftKernel ρ_Lp K : G × G → ℂ) =ᵐ[μ.prod μ]
      (fun q : G × G ↦ ρ q.1) • (K : G × G → ℂ) := by
    filter_upwards [coeFn_mulLeftKernel ρ_Lp K, Measure.quasiMeasurePreserving_fst.ae hρ_ae]
      with q hmk hq
    rw [hmk, hq]; rfl
  rw [isDPrimeRegularPoint_congr U.prodSelf hae_ker p]
  have hρ_fst : Continuous fun q : G × G ↦ ρ q.1 := hρ_cont.comp continuous_fst
  have hρ_inv_meas : StronglyMeasurableAtFilter (fun q : G × G ↦ (ρ q.1)⁻¹) (𝓝 p) (μ.prod μ) :=
    (measurable_inv.comp hρ_fst.measurable).stronglyMeasurable.stronglyMeasurableAtFilter
  have hK_int : IntegrableAtFilter (K : G × G → ℂ) (𝓝 p) (μ.prod μ) :=
    (Lp.memLp K).locallyIntegrable (by norm_num) p
  have hρK_int : IntegrableAtFilter ((fun q : G × G ↦ ρ q.1) • (K : G × G → ℂ))
      (𝓝 p) (μ.prod μ) := by
    obtain ⟨s, hs, hsint⟩ := (Lp.memLp (mulLeftKernel ρ_Lp K)).locallyIntegrable (by norm_num) p
    exact ⟨s, hs, hsint.congr_fun_ae (ae_restrict_of_ae hae_ker)⟩
  exact isDPrimeRegularPoint_smul_iff_of_continuousAt U.prodSelf hρ_fst.continuousAt hρ0
    hρ_fst.stronglyMeasurable.stronglyMeasurableAtFilter hρ_inv_meas hK_int hρK_int hM
    (dSequenceMaximalFunction_mulLeftKernel_lt_top U hρ_ae K hM)

omit [LocallyCompactSpace G] in
/-- Commutation of `U.prodSelf.smoothening` with continuous `L∞` left multiplication at every
point `p = (x, y)` of finite product maximal function:
`U.prodSelf.smoothening (mulLeftKernel ρ_Lp K) p = ρ p.1 * U.prodSelf.smoothening K p`.
-/
theorem dPrimeSmoothening_mulLeftKernel_of_continuous (U : DPrimeSequence G μ)
    {ρ : G → ℂ} (hρ_cont : Continuous ρ) {ρ_Lp : Lp ℂ ∞ μ} (hρ_ae : (ρ_Lp : G → ℂ) =ᵐ[μ] ρ)
    (K : Lp ℂ 2 (μ.prod μ)) {p : G × G}
    (hM : dSequenceMaximalFunction U.prodSelf.toDSequence (K : G × G → ℂ) p < ⊤) :
    U.prodSelf.smoothening (mulLeftKernel ρ_Lp K : G × G → ℂ) p =
      ρ p.1 * U.prodSelf.smoothening (K : G × G → ℂ) p := by
  have hae_ker : (mulLeftKernel ρ_Lp K : G × G → ℂ) =ᵐ[μ.prod μ]
      (fun q : G × G ↦ ρ q.1) • (K : G × G → ℂ) := by
    filter_upwards [coeFn_mulLeftKernel ρ_Lp K, Measure.quasiMeasurePreserving_fst.ae hρ_ae]
      with q hmk hq
    rw [hmk, hq]; rfl
  have hρ_fst : Continuous fun q : G × G ↦ ρ q.1 := hρ_cont.comp continuous_fst
  have hK_int : IntegrableAtFilter (K : G × G → ℂ) (𝓝 p) (μ.prod μ) :=
    (Lp.memLp K).locallyIntegrable (by norm_num) p
  by_cases hρ0 : ρ p.1 = 0
  · rw [dPrimeSmoothening_congr U.prodSelf hae_ker, hρ0, zero_mul]
    have hdiff := tendsto_setAverage_smul_sub_smul_setAverage U.prodSelf hρ_fst.continuousAt
      hρ_fst.stronglyMeasurable.stronglyMeasurableAtFilter hK_int hM
    simp only [hρ0, zero_smul, sub_zero] at hdiff
    exact hdiff.dPrimeSmoothening_eq
  · by_cases hreg : IsDPrimeRegularPoint U.prodSelf (K : G × G → ℂ) p
    · rw [dPrimeSmoothening_congr U.prodSelf hae_ker]
      exact dPrimeSmoothening_smul_of_continuousAt hreg hρ_fst.continuousAt
        hρ_fst.stronglyMeasurable.stronglyMeasurableAtFilter hK_int hM
    · have hnotreg : ¬ IsDPrimeRegularPoint U.prodSelf (mulLeftKernel ρ_Lp K : G × G → ℂ) p :=
        mt (isDPrimeRegularPoint_mulLeftKernel_iff_of_continuous U hρ_cont hρ_ae K hρ0 hM).1 hreg
      rw [dPrimeSmoothening_of_not_isDPrimeRegularPoint hnotreg,
        dPrimeSmoothening_of_not_isDPrimeRegularPoint hreg, mul_zero]

/-- Almost-everywhere diagonal commutation of `U.prodSelf.smoothening` with continuous left
multiplication for trace-class kernels. -/
theorem dPrimeSmoothening_diag_mulLeftKernel_ae_eq_of_continuous (U : DPrimeSequence G μ)
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : T.nuclearENorm ≠ ∞)
    {K : Lp ℂ 2 (μ.prod μ)} (hK : hilbertSchmidtIntegralCLM K = T)
    {ρ : G → ℂ} (hρ_cont : Continuous ρ) {ρ_Lp : Lp ℂ ∞ μ} (hρ_ae : (ρ_Lp : G → ℂ) =ᵐ[μ] ρ) :
    (fun x : G ↦ U.prodSelf.smoothening (mulLeftKernel ρ_Lp K : G × G → ℂ) (x, x)) =ᵐ[μ]
      fun x : G ↦ ρ x * U.prodSelf.smoothening (K : G × G → ℂ) (x, x) :=
  (ae_dSequenceMaximalFunction_diag_lt_top_of_nuclearENorm_ne_top U hT hK).mono fun _ hM ↦
    dPrimeSmoothening_mulLeftKernel_of_continuous U hρ_cont hρ_ae K hM

/-- If an `L²(μ ⊗ μ)` kernel `K` agrees `(μ ⊗ μ)`-almost everywhere with a continuous function
`k₀ : G × G → ℂ`, then `U.prodSelf.smoothening K p = k₀ p` at every point `p : G × G`. -/
theorem dPrimeSmoothening_eq_of_continuous_kernel (U : DPrimeSequence G μ)
    {K : Lp ℂ 2 (μ.prod μ)} {k₀ : G × G → ℂ} (hk₀_cont : Continuous k₀)
    (hk₀_ae : (K : G × G → ℂ) =ᵐ[μ.prod μ] k₀) (p : G × G) :
    U.prodSelf.smoothening (K : G × G → ℂ) p = k₀ p := by
  rw [dPrimeSmoothening_congr U.prodSelf hk₀_ae]
  exact hk₀_cont.dPrimeSmoothening_eq U.prodSelf p

/-- If a trace-class operator `T = hilbertSchmidtIntegralCLM K` on `Lp ℂ 2 μ` admits a continuous
kernel representative `k₀ : G × G → ℂ`, then the diagonal `x ↦ k₀ (x, x)` is `μ`-integrable. -/
theorem integrable_diag_of_continuous_kernel (U : DPrimeSequence G μ)
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : T.nuclearENorm ≠ ∞)
    {K : Lp ℂ 2 (μ.prod μ)} (hK : hilbertSchmidtIntegralCLM K = T)
    {k₀ : G × G → ℂ} (hk₀_cont : Continuous k₀) (hk₀_ae : (K : G × G → ℂ) =ᵐ[μ.prod μ] k₀) :
    Integrable (fun x : G ↦ k₀ (x, x)) μ := by
  have heq : (fun x : G ↦ U.prodSelf.smoothening (K : G × G → ℂ) (x, x)) =
      fun x : G ↦ k₀ (x, x) :=
    funext fun x ↦ dPrimeSmoothening_eq_of_continuous_kernel U hk₀_cont hk₀_ae (x, x)
  exact heq ▸ integrable_diag_dPrimeSmoothening_of_nuclearENorm_ne_top U hT hK

/-- If a trace-class operator `T = hilbertSchmidtIntegralCLM K` on `Lp ℂ 2 μ` admits a continuous
kernel representative `k₀`, then `∫ x, ‖k₀ (x, x)‖ ∂μ ≤ T.nuclearENorm.toReal`. -/
theorem integral_norm_diag_le_of_continuous_kernel (U : DPrimeSequence G μ)
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : T.nuclearENorm ≠ ∞)
    {K : Lp ℂ 2 (μ.prod μ)} (hK : hilbertSchmidtIntegralCLM K = T)
    {k₀ : G × G → ℂ} (hk₀_cont : Continuous k₀) (hk₀_ae : (K : G × G → ℂ) =ᵐ[μ.prod μ] k₀) :
    ∫ x : G, ‖k₀ (x, x)‖ ∂μ ≤ T.nuclearENorm.toReal := by
  have heq (x : G) : U.prodSelf.smoothening (K : G × G → ℂ) (x, x) = k₀ (x, x) :=
    dPrimeSmoothening_eq_of_continuous_kernel U hk₀_cont hk₀_ae (x, x)
  simpa only [heq] using integral_norm_diag_dPrimeSmoothening_le U hT hK

/-- Continuous-kernel specialization of Brislawn's trace formula on `(G, μ)`:
`T.operatorTrace = ∫ x, k₀ (x, x) ∂μ`. -/
theorem operatorTrace_eq_integral_diag_of_continuous_kernel (U : DPrimeSequence G μ)
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : T.nuclearENorm ≠ ∞)
    {K : Lp ℂ 2 (μ.prod μ)} (hK : hilbertSchmidtIntegralCLM K = T)
    {k₀ : G × G → ℂ} (hk₀_cont : Continuous k₀) (hk₀_ae : (K : G × G → ℂ) =ᵐ[μ.prod μ] k₀) :
    T.operatorTrace = ∫ x : G, k₀ (x, x) ∂μ := by
  have heq (x : G) : U.prodSelf.smoothening (K : G × G → ℂ) (x, x) = k₀ (x, x) :=
    dPrimeSmoothening_eq_of_continuous_kernel U hk₀_cont hk₀_ae (x, x)
  simpa only [heq] using operatorTrace_eq_integral_diag_dPrimeSmoothening U hT hK

/-- Continuous-kernel specialization of Brislawn's multiplier trace formula on `(G, μ)`:
for every `ρ : Lp ℂ ∞ μ`, `(Lp.mulOp ρ ∘L T).operatorTrace = ∫ x, ρ x * k₀ (x, x) ∂μ`. -/
theorem operatorTrace_mulOp_eq_integral_diag_of_continuous_kernel (U : DPrimeSequence G μ)
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : T.nuclearENorm ≠ ∞)
    {K : Lp ℂ 2 (μ.prod μ)} (hK : hilbertSchmidtIntegralCLM K = T)
    {k₀ : G × G → ℂ} (hk₀_cont : Continuous k₀) (hk₀_ae : (K : G × G → ℂ) =ᵐ[μ.prod μ] k₀)
    (ρ : Lp ℂ ∞ μ) :
    Integrable (fun x : G ↦ ρ x * k₀ (x, x)) μ ∧
    (Lp.mulOp ρ ∘L T).operatorTrace = ∫ x : G, ρ x * k₀ (x, x) ∂μ := by
  have heq (x : G) : U.prodSelf.smoothening (K : G × G → ℂ) (x, x) = k₀ (x, x) :=
    dPrimeSmoothening_eq_of_continuous_kernel U hk₀_cont hk₀_ae (x, x)
  simpa only [heq] using operatorTrace_mulOp_eq_integral_diag_dPrimeSmoothening U hT hK ρ

end UnweightedBrislawn

end MeasureTheory
