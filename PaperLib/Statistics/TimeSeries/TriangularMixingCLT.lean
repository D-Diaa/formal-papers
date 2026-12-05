/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import PaperLib.Statistics.TimeSeries.TriangularMixing
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.MomentConvergence
import PaperLib.Statistics.TimeSeries.MixingBernstein
import PaperLib.Statistics.TimeSeries.MixingCovariance
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Normed.Ring.ProdSubProd
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Ekström's Triangular-Array Strong-Mixing Central Limit Theorem

This module proves Magnus Ekström's (2014) general central limit theorem for triangular arrays of
$\alpha$-mixing real random variables satisfying `ProbabilityTheory.IsTriangularMixingArray`,
building on `PaperLib.Statistics.TimeSeries.TriangularMixing`. The proof applies Bernstein's
big-block/small-block decomposition to the $L^{2+\delta}$-truncated array, bounds inter-block
characteristic-function coupling via `MixingBernstein`, applies the single-summand Taylor estimate
from `LindebergFeller`, and removes truncation uniformly in $L^2$.

## Main declarations

- `ProbabilityTheory.IsTriangularMixingArray.tendsto_charFun_sub_gaussianReal`: characteristic
  function convergence `‖charFun (P_N.map S_N) t - charFun (gaussianReal 0 σ_N^2) t‖ → 0`.
- `ProbabilityTheory.IsTriangularMixingArray.tendsto_levyProkhorovDist_gaussianReal`:
  Lévy–Prokhorov convergence `levyProkhorovDist (P_N.map S_N) (gaussianReal 0 σ_N^2) → 0`
  without requiring convergence of row variances.
- `ProbabilityTheory.IsTriangularMixingArray.tendstoInDistribution_of_tendsto_variance`: fixed-limit
  convergence in distribution when row variances converge.
- `ProbabilityTheory.IsTriangularMixingArray.tendstoInDistribution_div_sqrt_variance`,
  `ProbabilityTheory.IsTriangularMixingArray.tendsto_kolmogorovSmirnovDist_gaussianReal_one`:
  convergence in distribution and in Kolmogorov–Smirnov distance to `gaussianReal 0 1` under a
  uniform variance lower bound.
- `ProbabilityTheory.IsTriangularMixingArray.tendsto_levyProkhorovDist_Icc_gaussianReal`,
  `ProbabilityTheory.IsTriangularMixingArray.tendstoInDistribution_Icc_div_sqrt_variance`:
  1-indexed `Finset.Icc 1 (d N)` formulations.
- `ProbabilityTheory.exists_nontrivial_triangularMixing_clt_witness`,
  `ProbabilityTheory.exists_nontrivial_triangular_not_mixing_clt`: positive and sharpness witnesses.
-/

public section

open Filter Finset MeasureTheory PaperLib.ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section Helpers

private noncomputable def bernsteinP (N : ℕ) : ℕ := Nat.floor ((N : ℝ) ^ (1 / 3 : ℝ))

private noncomputable def bernsteinQ (N : ℕ) : ℕ := Nat.floor ((N : ℝ) ^ (1 / 4 : ℝ))

private noncomputable def bernsteinK (N : ℕ) : ℕ := N / (bernsteinP N + bernsteinQ N)

private lemma bernstein_params_asymptotics :
    (∀ᶠ N in atTop, 1 ≤ bernsteinP N ∧ 1 ≤ bernsteinQ N ∧ 1 ≤ bernsteinK N ∧
      bernsteinK N * (bernsteinP N + bernsteinQ N) ≤ N) ∧
      Tendsto (fun N : ℕ ↦ ((bernsteinK N : ℝ) * (bernsteinQ N : ℝ)) / (N : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦
        ((N - bernsteinK N * (bernsteinP N + bernsteinQ N) : ℕ) : ℝ) / (N : ℝ))
        atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ (bernsteinP N : ℝ) / Real.sqrt N) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ (bernsteinP N : ℝ) / ((bernsteinQ N : ℝ) + 1) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ (bernsteinK N : ℝ) * ((bernsteinQ N : ℝ) + 1) ^ (-3 : ℝ))
        atTop (𝓝 0) := by
  have hhalf : ∀ {a : ℝ}, 0 < a → ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ a / 2 ≤ (Nat.floor ((N : ℝ) ^ a) : ℝ) ∧
        (Nat.floor ((N : ℝ) ^ a) : ℝ) ≤ (N : ℝ) ^ a ∧ 1 ≤ Nat.floor ((N : ℝ) ^ a) :=
    fun {a} ha ↦ by
      filter_upwards
        [((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2] with
        N hN
      dsimp only [Function.comp_apply] at hN
      exact ⟨(by linarith : (N : ℝ) ^ a / 2 ≤ (N : ℝ) ^ a - 1).trans (Nat.sub_one_lt_floor _).le,
        Nat.floor_le (by positivity), Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ _ by norm_num; linarith)⟩
  have hbounds : ∀ᶠ N in atTop, 1 ≤ bernsteinP N ∧ 1 ≤ bernsteinQ N ∧ 1 ≤ bernsteinK N ∧
      bernsteinK N * (bernsteinP N + bernsteinQ N) ≤ N ∧ 0 < N ∧
      (bernsteinK N : ℝ) ≤ 2 * (N : ℝ) ^ (2 / 3 : ℝ) ∧ (bernsteinP N : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) ∧
      (bernsteinQ N : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) ∧
      (N : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ (bernsteinQ N : ℝ) + 1 ∧
      ((N - bernsteinK N * (bernsteinP N + bernsteinQ N) : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 3 : ℝ) := by
    filter_upwards [eventually_ge_atTop 8, hhalf (by norm_num : (0 : ℝ) < 1 / 3),
      hhalf (by norm_num : (0 : ℝ) < 1 / 4)] with N hN8 hp hq
    change (N : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (bernsteinP N : ℝ) ∧
      (bernsteinP N : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) ∧ 1 ≤ bernsteinP N at hp
    change (N : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ (bernsteinQ N : ℝ) ∧
      (bernsteinQ N : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) ∧ 1 ≤ bernsteinQ N at hq
    rcases hp with ⟨hp_lo, hp_hi, hp1⟩; rcases hq with ⟨hq_lo, hq_hi, hq1⟩
    have hN0 : (0 : ℝ) < N := by positivity
    have hq_le_p : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    have hpq_le_N : bernsteinP N + bernsteinQ N ≤ N := by
      rw [← Nat.cast_le (α := ℝ), Nat.cast_add]
      refine (by linarith : (bernsteinP N : ℝ) + (bernsteinQ N : ℝ) ≤
          2 * (N : ℝ) ^ (1 / 3 : ℝ)).trans
        (le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hN0.le ?_)
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hN0.le]
      have hN8r : (8 : ℝ) ≤ N := by exact_mod_cast hN8
      norm_num; nlinarith [show (8 : ℝ) * N ≤ N ^ 2 by nlinarith]
    have hkpq : bernsteinK N * (bernsteinP N + bernsteinQ N) ≤ N :=
      Nat.div_mul_le_self N (bernsteinP N + bernsteinQ N)
    have hk_le : (bernsteinK N : ℝ) ≤ 2 * (N : ℝ) ^ (2 / 3 : ℝ) := by
      have hkp_le : (bernsteinK N : ℝ) * (bernsteinP N : ℝ) ≤ N :=
        by exact_mod_cast (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) hkpq)
      have hNsplit : (N : ℝ) / ((N : ℝ) ^ (1 / 3 : ℝ) / 2) = 2 * (N : ℝ) ^ (2 / 3 : ℝ) := by
        have hN23 : (N : ℝ) = (N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_add hN0]; norm_num
        nth_rw 1 [hN23]; field_simp [(Real.rpow_pos_of_pos hN0 (1 / 3 : ℝ)).ne']
      exact (le_div_iff₀ (Nat.cast_pos.mpr hp1) |>.mpr hkp_le).trans
        ((div_le_div_of_nonneg_left hN0.le (by positivity) hp_lo).trans_eq hNsplit)
    have hrem : ((N - bernsteinK N * (bernsteinP N + bernsteinQ N) : ℕ) : ℝ) ≤
        2 * (N : ℝ) ^ (1 / 3 : ℝ) := by
      have hmod_eq : N - bernsteinK N * (bernsteinP N + bernsteinQ N) =
          N % (bernsteinP N + bernsteinQ N) := by
        have hdm := Nat.div_add_mod N (bernsteinP N + bernsteinQ N)
        dsimp only [bernsteinK] at hdm ⊢; rw [Nat.mul_comm] at hdm; omega
      exact (Nat.cast_le.mpr (hmod_eq ▸ (Nat.mod_lt N (by omega)).le)).trans
        (by rw [Nat.cast_add]; linarith)
    exact ⟨hp1, hq1, Nat.div_pos hpq_le_N (by omega), hkpq, by omega, hk_le, hp_hi, hq_hi,
      by linarith, hrem⟩
  have hsqueeze : ∀ (f : ℕ → ℝ) (c a : ℝ), 0 < a → (∀ N, 0 ≤ f N) →
      (∀ᶠ N in atTop, f N ≤ c * (N : ℝ) ^ (-a)) → Tendsto f atTop (𝓝 0) :=
    fun f c a ha h0 hle ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ((tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop).const_mul c)
      (.of_forall h0) hle
  refine ⟨hbounds.mono fun N h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩,
    hsqueeze _ 2 (1 / 12) (by norm_num) (fun _ ↦ by positivity) (hbounds.mono fun N h ↦ ?_),
    hsqueeze _ 2 (2 / 3) (by norm_num) (fun _ ↦ by positivity) (hbounds.mono fun N h ↦ ?_),
    hsqueeze _ 1 (1 / 6) (by norm_num) (fun _ ↦ by positivity) (hbounds.mono fun N h ↦ ?_),
    hsqueeze _ 4 (1 / 6) (by norm_num) (fun _ ↦ by positivity) (hbounds.mono fun N h ↦ ?_),
    hsqueeze _ 16 (1 / 12) (by norm_num) (fun _ ↦ by positivity) (hbounds.mono fun N h ↦ ?_)⟩
  · have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr h.2.2.2.2.1
    refine (div_le_div_of_nonneg_right (mul_le_mul h.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1
      (Nat.cast_nonneg _) (by positivity)) hN0.le).trans_eq ?_
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, mul_assoc, mul_assoc, ← Real.rpow_add hN0,
      ← Real.rpow_add hN0]; norm_num
  · have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr h.2.2.2.2.1
    refine (div_le_div_of_nonneg_right h.2.2.2.2.2.2.2.2.2 hN0.le).trans_eq ?_
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, mul_assoc, ← Real.rpow_add hN0]; norm_num
  · have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr h.2.2.2.2.1
    refine (div_le_div_of_nonneg_right h.2.2.2.2.2.2.1 (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.sqrt_eq_rpow, one_mul, ← Real.rpow_sub hN0]; norm_num
  · have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr h.2.2.2.2.1
    have hq2 : (N : ℝ) ^ (1 / 2 : ℝ) / 4 ≤ ((bernsteinQ N : ℝ) + 1) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h.2.2.2.2.2.2.2.2.1 2
      rw [div_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hN0.le] at this
      norm_num at this; exact this
    refine ((div_le_div_of_nonneg_right h.2.2.2.2.2.2.1 (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hq2)).trans_eq ?_
    rw [div_div_eq_mul_div, mul_comm _ (4 : ℝ), mul_div_assoc, ← Real.rpow_sub hN0]; norm_num
  · have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr h.2.2.2.2.1
    have hq3 : ((bernsteinQ N : ℝ) + 1) ^ (-3 : ℝ) ≤ 8 * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
      have := Real.rpow_le_rpow_of_nonpos (by positivity) h.2.2.2.2.2.2.2.2.1
        (by norm_num : (-3 : ℝ) ≤ 0)
      rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hN0.le,
        show (1 / 4 : ℝ) * (-3) = -(3 / 4) by norm_num, div_eq_mul_inv,
        show ((2 : ℝ) ^ (-3 : ℝ))⁻¹ = 8 by norm_num] at this
      exact this.trans_eq (mul_comm _ _)
    refine (mul_le_mul h.2.2.2.2.2.1 hq3 (by positivity) (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm, ← Real.rpow_add hN0]; norm_num

private lemma finset_sum_range_bernstein_split (f : ℕ → ℝ) {N p q k : ℕ}
    (hkpq : k * (p + q) ≤ N) :
    ∑ i ∈ Finset.range N, f i =
      (∑ j ∈ Finset.range k, ∑ i ∈ Finset.range p, f (j * (p + q) + i)) +
      (∑ j ∈ Finset.range k, ∑ i ∈ Finset.range q, f (j * (p + q) + p + i)) +
      (∑ i ∈ Finset.range (N - k * (p + q)), f (k * (p + q) + i)) := by
  have h1 : ∑ i ∈ Finset.range N, f i = (∑ i ∈ Finset.range (k * (p + q)), f i) +
      ∑ i ∈ Finset.range (N - k * (p + q)), f (k * (p + q) + i) := by
    conv_lhs => rw [show N = k * (p + q) + (N - k * (p + q)) by omega]
    exact Finset.sum_range_add f (k * (p + q)) (N - k * (p + q))
  have h2 : ∀ m : ℕ, ∑ i ∈ Finset.range (m * (p + q)), f i =
      (∑ j ∈ Finset.range m, ∑ i ∈ Finset.range p, f (j * (p + q) + i)) +
        ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range q, f (j * (p + q) + p + i) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_add,
        Finset.sum_range_succ, Finset.sum_range_succ]
      simp_rw [Nat.add_assoc]; abel
  rw [h1, h2 k, add_assoc]

private lemma norm_cexp_mul_I_sub_cexp_mul_I_le (u v : ℝ) :
    ‖Complex.exp ((u : ℂ) * Complex.I) - Complex.exp ((v : ℂ) * Complex.I)‖ ≤ |u - v| := by
  rw [show Complex.exp ((u : ℂ) * Complex.I) - Complex.exp ((v : ℂ) * Complex.I) =
      Complex.exp ((v : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((u - v : ℝ) : ℂ)) - 1) by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring,
    norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := u - v)

private lemma abs_charFun_sub_charFun_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : Ω → ℝ} (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) (t : ℝ) :
    ‖charFun (μ.map A) t - charFun (μ.map B) t‖ ≤
      |t| * Real.sqrt (∫ ω, (A ω - B ω) ^ 2 ∂μ) := by
  have hcont : Continuous (fun x : ℝ ↦ Complex.exp (((t : ℂ) * (x : ℂ)) * Complex.I)) := by fun_prop
  rw [charFun_apply_real, charFun_apply_real, integral_map hA.aemeasurable
    hcont.aestronglyMeasurable, integral_map hB.aemeasurable hcont.aestronglyMeasurable]
  have hint : ∀ {f : Ω → ℝ}, MemLp f 2 μ →
      Integrable (fun ω ↦ Complex.exp (((t : ℂ) * (f ω : ℂ)) * Complex.I)) μ := fun hf ↦
    Integrable.mono' (integrable_const (1 : ℝ)) (hcont.comp_aestronglyMeasurable
      hf.aestronglyMeasurable) (.of_forall fun _ ↦ by
        rw [← Complex.ofReal_mul]; exact (Complex.norm_exp_ofReal_mul_I _).le)
  have hintA := hint hA; have hintB := hint hB; rw [← integral_sub hintA hintB]
  have hAB : MemLp (fun ω ↦ A ω - B ω) 2 μ := hA.sub hB
  have hcs : (∫ ω, |t| * |A ω - B ω| ∂μ) ^ 2 ≤ (|t| * Real.sqrt (∫ ω, (A ω - B ω) ^ 2 ∂μ)) ^ 2 := by
    rw [show ∫ ω, |t| * |A ω - B ω| ∂μ = |t| * ∫ ω, |A ω - B ω| * 1 ∂μ by
      simp_rw [mul_one, integral_const_mul], mul_pow, mul_pow,
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    simpa [sq_abs] using
      TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hAB.abs (memLp_const (1 : ℝ))
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (hintA.sub hintB).norm
    ((hAB.integrable one_le_two).abs.const_mul |t|) fun ω ↦ by
      dsimp only [Pi.sub_apply]; rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      exact (norm_cexp_mul_I_sub_cexp_mul_I_le (t * A ω) (t * B ω)).trans_eq
        (by rw [← mul_sub, abs_mul])).trans (le_of_sq_le_sq hcs (by positivity)))

private lemma abs_integral_sq_sub_integral_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : Ω → ℝ} (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) :
    |∫ ω, A ω ^ 2 ∂μ - ∫ ω, B ω ^ 2 ∂μ| ≤
      Real.sqrt (∫ ω, (A ω - B ω) ^ 2 ∂μ) *
        (Real.sqrt (∫ ω, A ω ^ 2 ∂μ) + Real.sqrt (∫ ω, B ω ^ 2 ∂μ)) := by
  have hdiff : ∫ ω, A ω ^ 2 ∂μ - ∫ ω, B ω ^ 2 ∂μ = ∫ ω, (A ω - B ω) * (A ω + B ω) ∂μ := by
    rw [← integral_sub hA.integrable_sq hB.integrable_sq]
    exact integral_congr_ae (.of_forall fun ω ↦ by ring)
  have hcsAB : ∫ ω, A ω * B ω ∂μ ≤ Real.sqrt (∫ ω, A ω ^ 2 ∂μ) * Real.sqrt (∫ ω, B ω ^ 2 ∂μ) :=
    le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]; exact
      TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hA hB) (by positivity)
  have hAB_sq : Real.sqrt (∫ ω, (A ω + B ω) ^ 2 ∂μ) ≤
      Real.sqrt (∫ ω, A ω ^ 2 ∂μ) + Real.sqrt (∫ ω, B ω ^ 2 ∂μ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1 : Integrable (fun ω ↦ A ω ^ 2) μ := hA.integrable_sq
    have h3 : Integrable (fun ω ↦ B ω ^ 2) μ := hB.integrable_sq
    have h2 : Integrable (fun ω ↦ 2 * (A ω * B ω)) μ := (hA.integrable_mul hB).const_mul 2
    have h12 : Integrable (fun ω ↦ A ω ^ 2 + 2 * (A ω * B ω)) μ := h1.add h2
    have hexp : ∫ ω, (A ω + B ω) ^ 2 ∂μ =
        ∫ ω, A ω ^ 2 ∂μ + 2 * ∫ ω, A ω * B ω ∂μ + ∫ ω, B ω ^ 2 ∂μ := by
      rw [show (fun ω ↦ (A ω + B ω) ^ 2) = fun ω ↦ (A ω ^ 2 + 2 * (A ω * B ω)) + B ω ^ 2 by
          ext ω; ring, integral_add h12 h3, integral_add h1 h2, integral_const_mul]
    rw [hexp, add_sq, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]; linarith
  have hmain : |∫ ω, (A ω - B ω) * (A ω + B ω) ∂μ| ≤
      Real.sqrt (∫ ω, (A ω - B ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (A ω + B ω) ^ 2 ∂μ) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact Real.sqrt_le_sqrt
      (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (hA.sub hB) (hA.add hB))
  rw [hdiff]; exact hmain.trans (mul_le_mul_of_nonneg_left hAB_sq (Real.sqrt_nonneg _))

private lemma norm_cexp_neg_sub_cexp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖Complex.exp (-(a : ℂ)) - Complex.exp (-(b : ℂ))‖ ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [norm_sub_rev, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  have hcast : Complex.exp (-(a : ℂ)) - Complex.exp (-(b : ℂ)) =
      ((Real.exp (-a) - Real.exp (-b) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub]; congr 1 <;> rw [← Complex.ofReal_neg, Complex.ofReal_exp]
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  have hu : 0 ≤ b - a := sub_nonneg.mpr hab
  have hexp_eq : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  have h0 : 0 ≤ 1 - Real.exp (-(b - a)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  rw [abs_of_nonneg (hexp_eq ▸ mul_nonneg (Real.exp_pos _).le h0), abs_sub_comm,
    abs_of_nonneg hu, hexp_eq]
  exact (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(b - a))])
    (Real.exp_pos _).le).trans
    (mul_le_of_le_one_left hu (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)))

private lemma sum_finset_offDiag_abs_le (I : Finset ℕ) (f : ℕ → ℕ → ℝ) {B : ℝ} {g : ℕ → ℝ}
    (hB : 0 ≤ B) (hg : ∀ m, 0 ≤ g m) (hsum : Summable g) (hdiag : ∀ j, f j j = 0)
    (hoff : ∀ {a b : ℕ}, a < b → |f a b| ≤ B * g (b - a - 1))
    (hsym : ∀ a b, |f a b| = |f b a|) :
    |∑ i ∈ I, ∑ j ∈ I, f i j| ≤ (I.card : ℝ) * (2 * B * ∑' m : ℕ, g m) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
  have hsplit : ∀ j, |f i j| ≤ (if j < i then B * g (i - j - 1) else 0) +
      (if i < j then B * g (j - i - 1) else 0) := fun j ↦ by
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · simp only [hlt, ↓reduceIte, not_lt.mpr hlt.le, add_zero]; rw [hsym]; exact hoff hlt
    · simp [hdiag j]
    · simp only [not_lt.mpr hgt.le, ↓reduceIte, hgt, zero_add]; exact hoff hgt
  refine (Finset.sum_le_sum fun j _ ↦ hsplit j).trans ?_
  rw [Finset.sum_add_distrib]
  have hsub : ∀ (p : ℕ → Prop) [DecidablePred p] (φ : ℕ → ℕ),
      Set.InjOn φ (I.filter p : Set ℕ) →
      ∑ j ∈ I, (if p j then B * g (φ j) else 0) ≤ B * ∑' m : ℕ, g m := fun p _ φ hφ ↦ by
    rw [← Finset.sum_filter, ← Finset.mul_sum, ← Finset.sum_image hφ]
    exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ fun _ _ ↦ hg _) hB
  have h1 := hsub (· < i) (fun j ↦ i - j - 1) fun a ha b hb hab ↦ by
    have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; dsimp at hab; omega
  have h2 := hsub (i < ·) (fun j ↦ j - i - 1) fun a ha b hb hab ↦ by
    have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; dsimp at hab; omega
  linarith

private lemma exists_strictMono_of_frequently {p : ℕ → Prop} (hp : ∃ᶠ N in atTop, p N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, p (φ k) := by
  choose next hnext_le hnext_p using fun m : ℕ ↦ frequently_atTop.mp hp m
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
  exact ⟨φ, strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hnext_le (φ k + 1)),
    fun k ↦ by cases k with | zero => exact hnext_p 0 | succ k => exact hnext_p (φ k + 1)⟩

private lemma variance_centeredSum_eq {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {X : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] (hmeas : ∀ N, ∀ i < d N, Measurable (X N i)) (N : ℕ) :
    Var[fun ω ↦ (∑ i ∈ Finset.range (d N), (X N i ω - ∫ ω', X N i ω' ∂P N)) /
        Real.sqrt (d N); P N] =
      Var[fun ω ↦ (∑ i ∈ Finset.range (d N), X N i ω) / Real.sqrt (d N); P N] := by
  let c : ℝ := (∑ i ∈ Finset.range (d N), ∫ ω', X N i ω' ∂P N) / Real.sqrt (d N)
  have hfn : (fun ω ↦ (∑ i ∈ Finset.range (d N), (X N i ω - ∫ ω', X N i ω' ∂P N)) /
        Real.sqrt (d N)) = fun ω ↦ ((∑ i ∈ Finset.range (d N), X N i ω) / Real.sqrt (d N)) - c := by
    ext ω; dsimp only [c]; rw [← sub_div, ← Finset.sum_sub_distrib]
  exact hfn ▸ variance_sub_const ((Finset.measurable_sum _ fun i hi ↦
    hmeas N i (Finset.mem_range.mp hi)).div_const _).aestronglyMeasurable c

private lemma charFun_gaussianReal_zero_mean (v : ℝ≥0) (t : ℝ) :
    charFun (gaussianReal 0 v) t = Complex.exp (-((t : ℂ) ^ 2 * ((v : ℝ) : ℂ) / 2)) := by
  rw [charFun_gaussianReal]; congr 1; simp [mul_comm]

private lemma integral_sq_le_two_mul_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : Ω → ℝ} (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) :
    ∫ ω, B ω ^ 2 ∂μ ≤ 2 * ∫ ω, A ω ^ 2 ∂μ + 2 * ∫ ω, (A ω - B ω) ^ 2 ∂μ := by
  have h2A : Integrable (fun ω ↦ 2 * A ω ^ 2) μ := hA.integrable_sq.const_mul 2
  have h2D : Integrable (fun ω ↦ 2 * (A ω - B ω) ^ 2) μ := (hA.sub hB).integrable_sq.const_mul 2
  have hsum : Integrable (fun ω ↦ 2 * A ω ^ 2 + 2 * (A ω - B ω) ^ 2) μ := h2A.add h2D
  exact (integral_mono hB.integrable_sq hsum fun ω ↦ by
    nlinarith [sq_nonneg (2 * A ω - B ω)]).trans_eq
    (by rw [integral_add h2A h2D, integral_const_mul, integral_const_mul])

private lemma norm_cexp_neg_sq_mul_sub_le {t T v₁ v₂ K : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (ht : |t| ≤ T) (hdiff : |v₁ - v₂| ≤ K) :
    ‖Complex.exp (-((t : ℂ) ^ 2 * (v₁ : ℂ) / 2)) - Complex.exp (-((t : ℂ) ^ 2 * (v₂ : ℂ) / 2))‖ ≤
      (T ^ 2 / 2) * K := by
  rw [show -((t : ℂ) ^ 2 * (v₁ : ℂ) / 2) = -((t ^ 2 * v₁ / 2 : ℝ) : ℂ) by push_cast; ring,
    show -((t : ℂ) ^ 2 * (v₂ : ℂ) / 2) = -((t ^ 2 * v₂ / 2 : ℝ) : ℂ) by push_cast; ring]
  have ht2 : t ^ 2 ≤ T ^ 2 := (sq_abs t) ▸ pow_le_pow_left₀ (abs_nonneg _) ht 2
  refine (norm_cexp_neg_sub_cexp_neg_le (by positivity) (by positivity)).trans ?_
  rw [show t ^ 2 * v₁ / 2 - t ^ 2 * v₂ / 2 = (t ^ 2 / 2) * (v₁ - v₂) by ring, abs_mul,
    abs_of_nonneg (by positivity)]
  exact mul_le_mul (div_le_div_of_nonneg_right ht2 (by norm_num)) hdiff
    (abs_nonneg _) (by positivity)

private lemma integral_sq_eq_var_of_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) (hm : ∫ ω, f ω ∂μ = 0) :
    ∫ ω, f ω ^ 2 ∂μ = Var[f; μ] := by rw [variance_eq_sub hf, hm]; simp

end Helpers

section BernsteinProof

private noncomputable def bernBlockW {Ω : ℕ → Type*}
    (U : (N : ℕ) → ℕ → Ω N → ℝ) (d : ℕ → ℕ) (N j : ℕ) (ω : Ω N) : ℝ :=
  (∑ i ∈ Finset.range (bernsteinP (d N)),
    U N (j * (bernsteinP (d N) + bernsteinQ (d N)) + i) ω) / Real.sqrt (d N)

private noncomputable def bernBigU {Ω : ℕ → Type*}
    (U : (N : ℕ) → ℕ → Ω N → ℝ) (d : ℕ → ℕ) (N : ℕ) (ω : Ω N) : ℝ :=
  ∑ j ∈ Finset.range (bernsteinK (d N)), bernBlockW U d N j ω

private noncomputable def bernSmallSet (d : ℕ → ℕ) (N : ℕ) : Finset ℕ :=
  (Finset.range (bernsteinK (d N))).biUnion fun j ↦
    (Finset.range (bernsteinQ (d N))).image fun i ↦
      j * (bernsteinP (d N) + bernsteinQ (d N)) + bernsteinP (d N) + i

private noncomputable def bernRemSet (d : ℕ → ℕ) (N : ℕ) : Finset ℕ :=
  Finset.Ico (bernsteinK (d N) * (bernsteinP (d N) + bernsteinQ (d N))) (d N)

private noncomputable def bernTau {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (U : (N : ℕ) → ℕ → Ω N → ℝ) (d : ℕ → ℕ) (P : (N : ℕ) → Measure (Ω N)) (N j : ℕ) : ℝ :=
  ∫ ω, bernBlockW U d N j ω ^ 2 ∂P N

private noncomputable def bernTsum {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (U : (N : ℕ) → ℕ → Ω N → ℝ) (d : ℕ → ℕ) (P : (N : ℕ) → Measure (Ω N)) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (bernsteinK (d N)), bernTau U d P N j

private lemma bernSmallSet_sum {Ω : ℕ → Type*} (U : (N : ℕ) → ℕ → Ω N → ℝ) (d : ℕ → ℕ) (N : ℕ)
    (ω : Ω N) :
    ∑ x ∈ bernSmallSet d N, U N x ω =
      ∑ j ∈ Finset.range (bernsteinK (d N)), ∑ i ∈ Finset.range (bernsteinQ (d N)),
        U N (j * (bernsteinP (d N) + bernsteinQ (d N)) + bernsteinP (d N) + i) ω := by
  let p := bernsteinP (d N); let q := bernsteinQ (d N); let k := bernsteinK (d N)
  have hdisj : (Finset.range k : Set ℕ).PairwiseDisjoint
      fun j ↦ (Finset.range q).image fun i ↦ j * (p + q) + p + i := by
    intro j₁ _ j₂ _ hj; refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rcases Finset.mem_image.mp hx₁ with ⟨i₁, hi₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨i₂, hi₂, heq⟩
    have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have h := Nat.mul_le_mul_right (p + q) hlt; rw [Nat.succ_mul] at h; omega
    · exact hj rfl
    · have h := Nat.mul_le_mul_right (p + q) hgt; rw [Nat.succ_mul] at h; omega
  change ∑ x ∈ (Finset.range k).biUnion (fun j ↦ (Finset.range q).image
      (fun i ↦ j * (p + q) + p + i)), U N x ω = _
  rw [Finset.sum_biUnion hdisj]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_image fun _ _ _ _ hab ↦ by omega

private lemma bernSmallSet_card_le (d : ℕ → ℕ) (N : ℕ) :
    ((bernSmallSet d N).card : ℝ) ≤ (bernsteinK (d N) : ℝ) * (bernsteinQ (d N) : ℝ) := by
  exact_mod_cast (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le).trans_eq (by
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul])))

private lemma bern_mem2 {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {U : (N : ℕ) → ℕ → Ω N → ℝ} {M : ℝ}
    (hU_meas : ∀ N i, Measurable (U N i)) (hU_bdd : ∀ N i ω, |U N i ω| ≤ 2 * M)
    (N i : ℕ) : MemLp (U N i) 2 (P N) :=
  MemLp.of_bound (hU_meas N i).aestronglyMeasurable (2 * M)
    (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hU_bdd N i ω)

private lemma bern_sum_div_mem2 {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {U : (N : ℕ) → ℕ → Ω N → ℝ} {M : ℝ} (hU_meas : ∀ N i, Measurable (U N i))
    (hU_bdd : ∀ N i ω, |U N i ω| ≤ 2 * M) (N : ℕ) (r : ℝ) (I : Finset ℕ) :
    MemLp (fun ω ↦ (∑ i ∈ I, U N i ω) / r) 2 (P N) := by
  rw [show (fun ω ↦ (∑ i ∈ I, U N i ω) / r) = fun ω ↦ r⁻¹ * ∑ i ∈ I, U N i ω by
    ext ω; rw [div_eq_inv_mul]]
  exact (memLp_finsetSum I fun i _ ↦ bern_mem2 hU_meas hU_bdd N i).const_mul _

private lemma bern_blockW_bdd {Ω : ℕ → Type*} (U : (N : ℕ) → ℕ → Ω N → ℝ) (d : ℕ → ℕ)
    {M : ℝ} (hU_bdd : ∀ N i ω, |U N i ω| ≤ 2 * M) (N j : ℕ) (ω : Ω N) :
    |bernBlockW U d N j ω| ≤ 2 * M * (bernsteinP (d N) : ℝ) / Real.sqrt (d N) := by
  dsimp only [bernBlockW]; rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ hU_bdd N _ ω).trans_eq (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring))) (Real.sqrt_nonneg _)

private lemma bern_blockW_mem2 {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {U : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ} {M : ℝ}
    (hU_meas : ∀ N i, Measurable (U N i)) (hU_bdd : ∀ N i ω, |U N i ω| ≤ 2 * M)
    (N j : ℕ) : MemLp (bernBlockW U d N j) 2 (P N) :=
  MemLp.of_bound
    (((Finset.measurable_sum _ fun _ _ ↦ hU_meas N _).div_const _).aestronglyMeasurable)
    (2 * M * (bernsteinP (d N) : ℝ) / Real.sqrt (d N))
    (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using bern_blockW_bdd U d hU_bdd N j ω)

private lemma bern_sum_div_var_le {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {U : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ} {M C₂ : ℝ}
    (hU_meas : ∀ N i, Measurable (U N i)) (hM : 0 < M)
    (hU_bdd : ∀ N i ω, |U N i ω| ≤ 2 * M)
    (hU_sum : ∀ N, Summable fun k : ℕ ↦ natProcessAlphaMixing (U N) (P N) k)
    (hU_tsum : ∀ N, ∑' k : ℕ, natProcessAlphaMixing (U N) (P N) k ≤ max C₂ 0)
    {N : ℕ} (hd1 : 1 ≤ d N) (I : Finset ℕ) :
    Var[fun ω ↦ (∑ i ∈ I, U N i ω) / Real.sqrt (d N); P N] ≤
      ((I.card : ℝ) / (d N : ℝ)) * ((1 + 8 * max C₂ 0) * (2 * M) ^ 2) := by
  have hd0 : (0 : ℝ) < d N := Nat.cast_pos.mpr hd1
  have hvar := variance_sum_mem_le_of_alphaMixing_bdd (hU_meas N) (by positivity)
    (hU_bdd N) (hU_sum N) I
  have hbd : (I.card : ℝ) * (1 + 8 * ∑' k, natProcessAlphaMixing (U N) (P N) k) * (2 * M) ^ 2 ≤
      (I.card : ℝ) * ((1 + 8 * max C₂ 0) * (2 * M) ^ 2) := by
    rw [mul_assoc]; gcongr; exact hU_tsum N
  rw [show (fun ω ↦ (∑ i ∈ I, U N i ω) / Real.sqrt (d N)) =
      fun ω ↦ (Real.sqrt (d N))⁻¹ * (∑ i ∈ I, U N i) ω by
        ext ω; rw [Finset.sum_apply, div_eq_inv_mul],
    variance_const_mul, inv_pow, Real.sq_sqrt hd0.le, ← div_eq_inv_mul]
  exact ((div_le_div_of_nonneg_right (hvar.trans hbd) hd0.le).trans_eq (by ring))

private lemma bern_big_sub_su_L2 {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {U : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ} {M C₂ : ℝ}
    (hd_top : Tendsto d atTop atTop) (hU_meas : ∀ N i, Measurable (U N i)) (hM : 0 < M)
    (hU_mean : ∀ N i, ∫ ω, U N i ω ∂P N = 0) (hU_bdd : ∀ N i ω, |U N i ω| ≤ 2 * M)
    (hU_sum : ∀ N, Summable fun k : ℕ ↦ natProcessAlphaMixing (U N) (P N) k)
    (hU_tsum : ∀ N, ∑' k : ℕ, natProcessAlphaMixing (U N) (P N) k ≤ max C₂ 0) :
    Tendsto (fun N ↦ ∫ ω, ((∑ i ∈ Finset.range (d N), U N i ω) / Real.sqrt (d N) -
        bernBigU U d N ω) ^ 2 ∂P N) atTop (𝓝 0) := by
  obtain ⟨hev_p, hkq_d, hrem_d, _, _, _⟩ := bernstein_params_asymptotics
  let B_U : ℝ := (1 + 8 * max C₂ 0) * (2 * M) ^ 2
  have hev_all : ∀ᶠ N in atTop, 1 ≤ d N ∧ bernsteinK (d N) *
      (bernsteinP (d N) + bernsteinQ (d N)) ≤ d N :=
    (hd_top.eventually_ge_atTop 1).and ((hd_top.eventually hev_p).mono fun _ h ↦ h.2.2.2)
  have hmean : ∀ N (I : Finset ℕ), ∫ ω, (∑ i ∈ I, U N i ω) / Real.sqrt (d N) ∂P N = 0 := by
    intro N I; rw [integral_div, integral_finsetSum _
      fun i _ ↦ (bern_mem2 hU_meas hU_bdd N i).integrable one_le_two]; simp [hU_mean]
  have hSmall_L2 : Tendsto (fun N ↦
      ∫ ω, ((∑ x ∈ bernSmallSet d N, U N x ω) / Real.sqrt (d N)) ^ 2 ∂P N) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hkq_d.comp hd_top).mul_const B_U)
      (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (hev_all.mono fun N ⟨hd1, _⟩ ↦ ?_)
    rw [integral_sq_eq_var_of_mean (bern_sum_div_mem2 hU_meas hU_bdd N _ _) (hmean N _)]
    exact (bern_sum_div_var_le hU_meas hM hU_bdd hU_sum hU_tsum hd1 _).trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (bernSmallSet_card_le d N) (Nat.cast_nonneg _)) (by positivity))
  have hRem_L2 : Tendsto (fun N ↦
      ∫ ω, ((∑ x ∈ bernRemSet d N, U N x ω) / Real.sqrt (d N)) ^ 2 ∂P N) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hrem_d.comp hd_top).mul_const B_U)
      (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (hev_all.mono fun N ⟨hd1, _⟩ ↦ ?_)
    rw [integral_sq_eq_var_of_mean (bern_sum_div_mem2 hU_meas hU_bdd N _ _) (hmean N _)]
    exact (bern_sum_div_var_le hU_meas hM hU_bdd hU_sum hU_tsum hd1 _).trans_eq
      (by dsimp [B_U]; simp [bernRemSet, Nat.card_Ico])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hSmall_L2.const_mul 2).add (hRem_L2.const_mul 2))
    (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (hev_all.mono fun N ⟨_, hkpq⟩ ↦ ?_)
  have hsplit : ∀ ω, (∑ i ∈ Finset.range (d N), U N i ω) / Real.sqrt (d N) - bernBigU U d N ω =
      (∑ x ∈ bernSmallSet d N, U N x ω) / Real.sqrt (d N) +
        (∑ x ∈ bernRemSet d N, U N x ω) / Real.sqrt (d N) := fun ω ↦ by
    have hrm : ∑ x ∈ bernRemSet d N, U N x ω =
        ∑ i ∈ Finset.range (d N - bernsteinK (d N) * (bernsteinP (d N) + bernsteinQ (d N))),
          U N (bernsteinK (d N) * (bernsteinP (d N) + bernsteinQ (d N)) + i) ω := by
      dsimp only [bernRemSet]; rw [Finset.sum_Ico_eq_sum_range]
    dsimp only [bernBigU, bernBlockW]
    rw [bernSmallSet_sum, hrm, ← Finset.sum_div,
      finset_sum_range_bernstein_split (fun i ↦ U N i ω) hkpq, add_div, add_div]; ring
  have h2S : Integrable (fun ω ↦
      2 * ((∑ x ∈ bernSmallSet d N, U N x ω) / Real.sqrt (d N)) ^ 2) (P N) :=
    (bern_sum_div_mem2 (P := P) hU_meas hU_bdd N _ (bernSmallSet d N)).integrable_sq.const_mul 2
  have h2R : Integrable (fun ω ↦
      2 * ((∑ x ∈ bernRemSet d N, U N x ω) / Real.sqrt (d N)) ^ 2) (P N) :=
    (bern_sum_div_mem2 (P := P) hU_meas hU_bdd N _ (bernRemSet d N)).integrable_sq.const_mul 2
  have h2SR : Integrable (fun ω ↦
      2 * ((∑ x ∈ bernSmallSet d N, U N x ω) / Real.sqrt (d N)) ^ 2 +
        2 * ((∑ x ∈ bernRemSet d N, U N x ω) / Real.sqrt (d N)) ^ 2) (P N) := h2S.add h2R
  have hSU := bern_sum_div_mem2 (P := P) hU_meas hU_bdd N (Real.sqrt (d N)) (Finset.range (d N))
  have hBig : MemLp (bernBigU U d N) 2 (P N) := memLp_finsetSum
    (Finset.range (bernsteinK (d N))) fun j _ ↦ bern_blockW_mem2 (P := P) hU_meas hU_bdd N j
  refine (integral_mono (hSU.sub hBig).integrable_sq h2SR fun ω ↦ ?_).trans_eq
    (by rw [integral_add h2S h2R, integral_const_mul, integral_const_mul])
  dsimp only [Pi.sub_apply]; rw [hsplit ω]; nlinarith [sq_nonneg
    ((∑ x ∈ bernSmallSet d N, U N x ω) / Real.sqrt (d N) -
      (∑ x ∈ bernRemSet d N, U N x ω) / Real.sqrt (d N))]

private lemma bern_char_blocks_tendsto {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {X : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {δ C₂ : ℝ} (hδ : 0 < δ)
    (hsum : ∀ N, Summable fun k : ℕ ↦
      ((k : ℝ) + 1) ^ 2 * (triangularAlphaMixing X d P N k) ^ (δ / (4 + δ)))
    (hC₂ : ∀ N, ∑' k : ℕ,
      ((k : ℝ) + 1) ^ 2 * (triangularAlphaMixing X d P N k) ^ (δ / (4 + δ)) ≤ C₂)
    (hd_top : Tendsto d atTop atTop) {U : (N : ℕ) → ℕ → Ω N → ℝ}
    (hU_meas : ∀ N i, Measurable (U N i))
    (hU_α : ∀ N l, natProcessAlphaMixing (U N) (P N) l ≤ triangularAlphaMixing X d P N l)
    (tSeq : ℕ → ℝ) :
    Tendsto (fun N ↦ ‖charFun ((P N).map (bernBigU U d N)) (tSeq N) -
        ∏ j ∈ Finset.range (bernsteinK (d N)),
          charFun ((P N).map (bernBlockW U d N j)) (tSeq N)‖) atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, _, hkq3⟩ := bernstein_params_asymptotics
  let Cα : ℝ := 16 * (3 * max C₂ 0) ^ ((4 + δ) / δ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using (hkq3.comp hd_top).const_mul Cα)
    (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun N ↦ ?_)
  let Ys : ℕ → Ω N → ℝ := fun i ω ↦ U N i ω / Real.sqrt (d N)
  have hYs_meas : ∀ i, Measurable (Ys i) := fun i ↦ (hU_meas N i).div_const _
  have hYs_α : natProcessAlphaMixing Ys (P N) (bernsteinQ (d N)) ≤
      triangularAlphaMixing X d P N (bernsteinQ (d N)) :=
    (natProcessAlphaMixing_comp_le (P N) (fun i ↦
      ⟨fun x ↦ x / Real.sqrt (d N), measurable_id.div_const _, rfl⟩) (bernsteinQ (d N))).trans
      (hU_α N (bernsteinQ (d N)))
  have hBig_eq : (fun ω ↦ ∑ j ∈ Finset.range (bernsteinK (d N)),
      ∑ i ∈ Finset.range (bernsteinP (d N)),
        Ys (j * (bernsteinP (d N) + bernsteinQ (d N)) + i) ω) = bernBigU U d N := by
    ext ω; exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [Ys, bernBlockW]; rw [← Finset.sum_div]
  have hW_eq : ∀ j, (fun ω ↦ ∑ i ∈ Finset.range (bernsteinP (d N)),
      Ys (j * (bernsteinP (d N) + bernsteinQ (d N)) + i) ω) = bernBlockW U d N j :=
    fun j ↦ by ext ω; dsimp only [Ys, bernBlockW]; rw [← Finset.sum_div]
  have hblk := norm_charFun_sum_blocks_sub_prod_le (μ := P N) hYs_meas
    (bernsteinP (d N)) (bernsteinQ (d N)) (tSeq N) (bernsteinK (d N))
  rw [hBig_eq] at hblk; simp_rw [hW_eq] at hblk
  have hlag := hYs_α.trans (triangularAlphaMixing_le_of_sq_mul_rpow_tsum_le hδ hsum hC₂ N _)
  have hk_sub : ((bernsteinK (d N) - 1 : ℕ) : ℝ) ≤ (bernsteinK (d N) : ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le _ 1)
  have hnn_α : 0 ≤ natProcessAlphaMixing Ys (P N) (bernsteinQ (d N)) :=
    natProcessAlphaMixing_nonneg _ _ _
  calc ‖charFun ((P N).map (bernBigU U d N)) (tSeq N) -
        ∏ j ∈ Finset.range (bernsteinK (d N)), charFun ((P N).map (bernBlockW U d N j)) (tSeq N)‖
      ≤ 16 * ((bernsteinK (d N) - 1 : ℕ) : ℝ) *
          natProcessAlphaMixing Ys (P N) (bernsteinQ (d N)) := hblk
    _ ≤ 16 * (bernsteinK (d N) : ℝ) *
          ((3 * max C₂ 0) ^ ((4 + δ) / δ) * ((bernsteinQ (d N) : ℝ) + 1) ^ (-3 : ℝ)) := by gcongr
    _ = Cα * ((bernsteinK (d N) : ℝ) * ((bernsteinQ (d N) : ℝ) + 1) ^ (-3 : ℝ)) := by
        dsimp only [Cα]; ac_rfl

private lemma bern_char_prod_tendsto {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {U : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ} {M C₂ T : ℝ}
    (hd_top : Tendsto d atTop atTop) (hU_meas : ∀ N i, Measurable (U N i)) (hM : 0 < M)
    (hU_mean : ∀ N i, ∫ ω, U N i ω ∂P N = 0) (hU_bdd : ∀ N i ω, |U N i ω| ≤ 2 * M)
    (hU_sum : ∀ N, Summable fun k : ℕ ↦ natProcessAlphaMixing (U N) (P N) k)
    (hU_tsum : ∀ N, ∑' k : ℕ, natProcessAlphaMixing (U N) (P N) k ≤ max C₂ 0)
    (hT : 0 ≤ T) (tSeq : ℕ → ℝ) (ht : ∀ N, |tSeq N| ≤ T) :
    Tendsto (fun N ↦ ‖(∏ j ∈ Finset.range (bernsteinK (d N)),
          charFun ((P N).map (bernBlockW U d N j)) (tSeq N)) -
        Complex.exp (-(((tSeq N) ^ 2 * bernTsum U d P N / 2 : ℝ) : ℂ))‖) atTop (𝓝 0) := by
  obtain ⟨hev_p, _, _, hp_sqrt, _, _⟩ := bernstein_params_asymptotics
  let B_U : ℝ := (1 + 8 * max C₂ 0) * (2 * M) ^ 2
  have hev_all : ∀ᶠ N in atTop, 1 ≤ d N ∧
      bernsteinK (d N) * (bernsteinP (d N) + bernsteinQ (d N)) ≤ d N :=
    (hd_top.eventually_ge_atTop 1).and ((hd_top.eventually hev_p).mono fun _ h ↦ h.2.2.2)
  let ε : ℕ → ℝ := fun N ↦ 2 * M * (bernsteinP (d N) : ℝ) / Real.sqrt (d N) + ((d N : ℝ) + 1)⁻¹
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h1 := (hp_sqrt.comp hd_top).const_mul (2 * M)
    have h2 : Tendsto (fun N : ℕ ↦ ((d N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp hd_top).atTop_add tendsto_const_nhds)
    simpa [ε, mul_div_assoc] using h1.add h2
  have hlim_rhs : Tendsto (fun N ↦ (T ^ 3 / 6) * ε N * B_U +
      (T ^ 4 / 8) * (((bernsteinP (d N) : ℝ) / Real.sqrt (d N)) * B_U ^ 2)) atTop (𝓝 0) := by
    simpa using ((hε_lim.const_mul (T ^ 3 / 6)).mul_const B_U).add
      (((hp_sqrt.comp hd_top).mul_const (B_U ^ 2)).const_mul (T ^ 4 / 8))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (.of_forall fun _ ↦ norm_nonneg _) (hev_all.mono fun N ⟨hd1, hkpq⟩ ↦ ?_)
  have hW_mean : ∀ j, ∫ ω, bernBlockW U d N j ω ∂P N = 0 := fun j ↦ by
    dsimp only [bernBlockW]; rw [integral_div, integral_finsetSum _ fun i _ ↦
      (bern_mem2 hU_meas hU_bdd N _).integrable one_le_two]; simp [hU_mean]
  have hτ_le : ∀ j, bernTau U d P N j ≤ ((bernsteinP (d N) : ℝ) / (d N : ℝ)) * B_U := fun j ↦ by
    let p := bernsteinP (d N); let q := bernsteinQ (d N)
    let Iw : Finset ℕ := Finset.Ico (j * (p + q)) (j * (p + q) + p)
    have hW_eq : bernBlockW U d N j = fun ω ↦ (∑ x ∈ Iw, U N x ω) / Real.sqrt (d N) := by
      ext ω; dsimp only [bernBlockW, Iw]; congr 1
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    rw [show bernTau U d P N j = Var[bernBlockW U d N j; P N] from
      integral_sq_eq_var_of_mean (bern_blockW_mem2 hU_meas hU_bdd N j) (hW_mean j), hW_eq]
    exact (bern_sum_div_var_le hU_meas hM hU_bdd hU_sum hU_tsum hd1 Iw).trans_eq
      (by dsimp [B_U]; simp [Iw, Nat.card_Ico, p])
  have hT_sum_le : bernTsum U d P N ≤ B_U := by
    have hkp : (bernsteinK (d N) : ℝ) * (bernsteinP (d N) : ℝ) ≤ d N :=
      by exact_mod_cast (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) hkpq)
    have h1 : bernTsum U d P N ≤
        ((bernsteinK (d N) : ℝ) * (bernsteinP (d N) : ℝ) / (d N : ℝ)) * B_U :=
      (Finset.sum_le_sum fun j _ ↦ hτ_le j).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
    exact h1.trans (mul_le_of_le_one_left (by positivity)
      ((div_le_one (Nat.cast_pos.mpr hd1)).mpr hkp))
  have hexp_prod : Complex.exp (-(((tSeq N) ^ 2 * bernTsum U d P N / 2 : ℝ) : ℂ)) =
      ∏ j ∈ Finset.range (bernsteinK (d N)),
        Complex.exp (-(((tSeq N) ^ 2 * bernTau U d P N j / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_sum]; congr 1; dsimp only [bernTsum]; push_cast
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_neg_distrib]
  have hprod_le := TauCeti.norm_prod_sub_prod_le_sum_norm_sub (Finset.range (bernsteinK (d N)))
    (a := fun j ↦ charFun ((P N).map (bernBlockW U d N j)) (tSeq N))
    (b := fun j ↦ Complex.exp (-(((tSeq N) ^ 2 * bernTau U d P N j / 2 : ℝ) : ℂ)))
    (fun _ _ ↦ norm_charFun_le_one (tSeq N)) (fun j _ ↦ by
      rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
      exact Real.exp_le_one_iff.mpr (by
        have hτ_nn : 0 ≤ bernTau U d P N j := integral_nonneg fun _ ↦ sq_nonneg _
        nlinarith [sq_nonneg (tSeq N)]))
  have hterm : ∀ j, ‖charFun ((P N).map (bernBlockW U d N j)) (tSeq N) -
        Complex.exp (-(((tSeq N) ^ 2 * bernTau U d P N j / 2 : ℝ) : ℂ))‖ ≤
      (T ^ 3 / 6) * ε N * bernTau U d P N j + (T ^ 4 / 8) * bernTau U d P N j ^ 2 := fun j ↦ by
    have hempty : {ω : Ω N | ε N < |bernBlockW U d N j ω|} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (bern_blockW_bdd U d hU_bdd N j ω).trans
        (by dsimp [ε]; linarith [show (0 : ℝ) < ((d N : ℝ) + 1)⁻¹ by positivity])
    have hlf := norm_charFun_map_sub_exp_le (bern_blockW_mem2 hU_meas hU_bdd N j)
      (hW_mean j) (tSeq N) (ε := ε N) (by dsimp only [ε]; positivity)
    rw [hempty, MeasureTheory.setIntegral_empty, mul_zero, add_zero] at hlf
    have hτ_nn : 0 ≤ bernTau U d P N j := integral_nonneg fun _ ↦ sq_nonneg _
    have ht3 : |tSeq N| ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (ht N) 3
    have ht4 : (tSeq N) ^ 4 ≤ T ^ 4 := by
      have h2 : (tSeq N) ^ 2 ≤ T ^ 2 :=
        (sq_abs (tSeq N)) ▸ pow_le_pow_left₀ (abs_nonneg _) (ht N) 2
      nlinarith [sq_nonneg (tSeq N), sq_nonneg T]
    dsimp only [bernTau] at hτ_nn ⊢
    rw [show -(((tSeq N) ^ 2 * (∫ ω, bernBlockW U d N j ω ^ 2 ∂P N) / 2 : ℝ) : ℂ) =
      -((tSeq N : ℂ) ^ 2 * ((∫ ω, bernBlockW U d N j ω ^ 2 ∂P N : ℝ) : ℂ) / 2) by push_cast; ring]
    have hm1 : |tSeq N| ^ 3 * ε N * ∫ ω, bernBlockW U d N j ω ^ 2 ∂P N ≤
        T ^ 3 * ε N * ∫ ω, bernBlockW U d N j ω ^ 2 ∂P N := by gcongr
    have hm2 : (tSeq N) ^ 4 * (∫ ω, bernBlockW U d N j ω ^ 2 ∂P N) ^ 2 ≤
        T ^ 4 * (∫ ω, bernBlockW U d N j ω ^ 2 ∂P N) ^ 2 := by gcongr
    linarith
  have hd_sqrt_le : Real.sqrt (d N) ≤ d N := Real.sqrt_le_iff.mpr ⟨by positivity, by
    have hd1r : (1 : ℝ) ≤ d N := by exact_mod_cast hd1
    nlinarith⟩
  have hτ_sq_le : ∑ j ∈ Finset.range (bernsteinK (d N)), bernTau U d P N j ^ 2 ≤
      ((bernsteinP (d N) : ℝ) / Real.sqrt (d N)) * B_U ^ 2 := by
    have hτ_hi : ∀ j, bernTau U d P N j ≤ ((bernsteinP (d N) : ℝ) / Real.sqrt (d N)) * B_U :=
      fun j ↦ (hτ_le j).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
        (Nat.cast_nonneg _) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd1)) hd_sqrt_le) (by positivity))
    calc ∑ j ∈ Finset.range (bernsteinK (d N)), bernTau U d P N j ^ 2
        ≤ ∑ j ∈ Finset.range (bernsteinK (d N)),
            (((bernsteinP (d N) : ℝ) / Real.sqrt (d N)) * B_U) * bernTau U d P N j :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hτ_hi j)
              (integral_nonneg fun _ ↦ sq_nonneg _)
      _ = (((bernsteinP (d N) : ℝ) / Real.sqrt (d N)) * B_U) * bernTsum U d P N := by
          rw [← Finset.mul_sum]; rfl
      _ ≤ ((bernsteinP (d N) : ℝ) / Real.sqrt (d N)) * B_U ^ 2 :=
          (mul_le_mul_of_nonneg_left hT_sum_le (by positivity)).trans_eq (by ring)
  rw [hexp_prod]
  refine hprod_le.trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  change (T ^ 3 / 6) * ε N * bernTsum U d P N +
    (T ^ 4 / 8) * ∑ j ∈ Finset.range (bernsteinK (d N)), bernTau U d P N j ^ 2 ≤ _
  gcongr

private lemma bern_var_sub_diag_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : ℕ → Ω → ℝ) (k : ℕ) (hW_mem2 : ∀ j, MemLp (W j) 2 μ)
    (hW_mean : ∀ j, ∫ ω, W j ω ∂μ = 0) :
    Var[fun ω ↦ ∑ j ∈ Finset.range k, W j ω; μ] - (∑ j ∈ Finset.range k, ∫ ω, W j ω ^ 2 ∂μ) =
      ∑ j₁ ∈ Finset.range k, ∑ j₂ ∈ Finset.range k,
        (if j₁ = j₂ then 0 else cov[W j₁, W j₂; μ]) := by
  have hvar_eq : Var[fun ω ↦ ∑ j ∈ Finset.range k, W j ω; μ] =
      ∑ j₁ ∈ Finset.range k, ∑ j₂ ∈ Finset.range k, cov[W j₁, W j₂; μ] := by
    rw [show (fun ω ↦ ∑ j ∈ Finset.range k, W j ω) = ∑ j ∈ Finset.range k, W j by ext; simp,
      variance_sum' fun j _ ↦ hW_mem2 j]
  have hT_eq : (∑ j ∈ Finset.range k, ∫ ω, W j ω ^ 2 ∂μ) =
      ∑ j₁ ∈ Finset.range k, ∑ j₂ ∈ Finset.range k,
        (if j₁ = j₂ then cov[W j₁, W j₂; μ] else 0) := Finset.sum_congr rfl fun j₁ hj₁ ↦ by
    rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd hj₁ h,
      covariance_self (hW_mem2 j₁).aemeasurable,
      ← integral_sq_eq_var_of_mean (hW_mem2 j₁) (hW_mean j₁)]
  rw [hvar_eq, hT_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [← Finset.sum_sub_distrib (s := Finset.range k) (f := fun j₂ ↦ cov[W j₁, W j₂; μ])
    (g := fun j₂ ↦ if j₁ = j₂ then cov[W j₁, W j₂; μ] else 0)]
  exact Finset.sum_congr rfl fun j₂ _ ↦ by split_ifs <;> ring

private lemma bern_block_cov_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} {M : ℝ} {dN p q j₁ j₂ : ℕ}
    (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hj : j₁ < j₂) (hY_meas : ∀ i, Measurable (Y i))
    (hY_bdd : ∀ i ω, |Y i ω| ≤ 2 * M) (hM : 0 < M) :
    |cov[fun ω ↦ (∑ i ∈ Finset.range p, Y (j₁ * (p + q) + i) ω) / Real.sqrt dN,
        fun ω ↦ (∑ i ∈ Finset.range p, Y (j₂ * (p + q) + i) ω) / Real.sqrt dN; μ]| ≤
      4 * (2 * M * (p : ℝ) / Real.sqrt dN) ^ 2 *
        natProcessAlphaMixing Y μ (q + (j₂ - j₁ - 1) + 1) := by
  let Bw : ℝ := 2 * M * (p : ℝ) / Real.sqrt dN
  have hW_bdd : ∀ j ω, |(∑ i ∈ Finset.range p, Y (j * (p + q) + i) ω) / Real.sqrt dN| ≤ Bw :=
    fun j ω ↦ by
      rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ hY_bdd _ ω).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring))) (Real.sqrt_nonneg _)
  let t₁ : ℕ := j₁ * (p + q) + (p - 1); let lag : ℕ := j₂ * (p + q) - t₁
  have hmul_le : j₁ * (p + q) + p + q ≤ j₂ * (p + q) := by
    have := Nat.mul_le_mul_right (p + q) hj; rw [Nat.succ_mul] at this; omega
  have hlag_ge : q + (j₂ - j₁ - 1) + 1 ≤ lag := by
    have : j₂ - j₁ - 1 ≤ (j₂ - j₁ - 1) * (p + q) := Nat.le_mul_of_pos_right _ (by omega)
    have hdiff : j₁ * (p + q) + (p + q) + (j₂ - j₁ - 1) * (p + q) = j₂ * (p + q) := by
      rw [show j₁ * (p + q) + (p + q) + (j₂ - j₁ - 1) * (p + q) =
        (j₁ + 1 + (j₂ - j₁ - 1)) * (p + q) by ring, show j₁ + 1 + (j₂ - j₁ - 1) = j₂ by omega]
    dsimp only [lag, t₁]; omega
  have ht1_add : t₁ + lag = j₂ * (p + q) := by dsimp only [lag, t₁]; omega
  have hc := abs_covariance_le_four_mul_alphaMixing (μ := μ)
    (natPastSigma_le hY_meas t₁) (natFutureSigma_le hY_meas (t₁ + lag))
    ((Finset.measurable_sum _ fun i hi ↦ measurable_natPastSigma_of_le Y
      (by have := Finset.mem_range.mp hi; dsimp only [t₁]; omega)).div_const _).stronglyMeasurable
    ((Finset.measurable_sum _ fun _ _ ↦ measurable_natFutureSigma_of_le Y
      (by rw [ht1_add]; omega)).div_const _).stronglyMeasurable
    (.of_forall (hW_bdd j₁)) (.of_forall (hW_bdd j₂))
  have hα_m := (alphaMixing_natPastSigma_natFutureSigma_le Y μ t₁ lag).trans
    (natProcessAlphaMixing_anti Y μ hlag_ge)
  exact hc.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hα_m (by norm_num)) (by dsimp [Bw]; positivity))
    (by dsimp [Bw]; positivity)).trans_eq (by ring))

private lemma bern_Tsum_sub_varBig_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} {M C₂ : ℝ} {dN p q k : ℕ}
    (hd1 : 1 ≤ dN) (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hkpq : k * (p + q) ≤ dN)
    (hY_meas : ∀ i, Measurable (Y i)) (hM : 0 < M)
    (hY_mean : ∀ i, ∫ ω, Y i ω ∂μ = 0) (hY_bdd : ∀ i ω, |Y i ω| ≤ 2 * M)
    (hY_sum : Summable fun m : ℕ ↦ natProcessAlphaMixing Y μ m)
    (hY_tail : ∑' m : ℕ, natProcessAlphaMixing Y μ (q + m + 1) ≤
      ((q : ℝ) + 1) ^ (-2 : ℝ) * max C₂ 0) :
    |(∑ j ∈ Finset.range k, ∫ ω, ((∑ i ∈ Finset.range p, Y (j * (p + q) + i) ω) /
          Real.sqrt dN) ^ 2 ∂μ) -
        Var[fun ω ↦ ∑ j ∈ Finset.range k,
          (∑ i ∈ Finset.range p, Y (j * (p + q) + i) ω) / Real.sqrt dN; μ]| ≤
      32 * M ^ 2 * max C₂ 0 * ((p : ℝ) / ((q : ℝ) + 1) ^ 2) := by
  have hd0 : (0 : ℝ) < dN := Nat.cast_pos.mpr hd1
  let W : ℕ → Ω → ℝ := fun j ω ↦ (∑ i ∈ Finset.range p, Y (j * (p + q) + i) ω) / Real.sqrt dN
  let Bw : ℝ := 2 * M * (p : ℝ) / Real.sqrt dN
  have hW_mem2 : ∀ j, MemLp (W j) 2 μ := fun j ↦ MemLp.of_bound
    (((Finset.measurable_sum _ fun _ _ ↦ hY_meas _).div_const _).aestronglyMeasurable) Bw
    (.of_forall fun ω ↦ by
      simp only [Real.norm_eq_abs, W, Bw, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ hY_bdd _ ω).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring))) (Real.sqrt_nonneg _))
  have hW_mean : ∀ j, ∫ ω, W j ω ∂μ = 0 := fun j ↦ by
    have hY_int : ∀ i, Integrable (Y i) μ := fun i ↦ Integrable.of_bound
      (hY_meas i).aestronglyMeasurable (2 * M)
      (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hY_bdd i ω)
    dsimp only [W]; rw [integral_div, integral_finsetSum _ fun i _ ↦ hY_int _]; simp [hY_mean]
  let f : ℕ → ℕ → ℝ := fun j₁ j₂ ↦ if j₁ = j₂ then 0 else cov[W j₁, W j₂; μ]
  have hoff_tot := sum_finset_offDiag_abs_le (Finset.range k) f (B := 4 * Bw ^ 2)
    (g := fun m ↦ natProcessAlphaMixing Y μ (q + m + 1)) (by positivity)
    (fun _ ↦ natProcessAlphaMixing_nonneg _ _ _)
    (hY_sum.comp_injective (i := fun m : ℕ ↦ q + m + 1) fun a b hab ↦ by dsimp only at hab; omega)
    (fun j ↦ ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
    (fun {j₁ j₂} hj ↦ by
      change |if j₁ = j₂ then 0 else cov[W j₁, W j₂; μ]| ≤ _
      rw [ite_eq_right_iff.mpr (by omega)]; exact bern_block_cov_le hp1 hq1 hj hY_meas hY_bdd hM)
    (fun a b ↦ by dsimp only [f]; split_ifs <;> first | rfl | omega | rw [covariance_comm])
  change |(∑ j ∈ Finset.range k, ∫ ω, W j ω ^ 2 ∂μ) -
    Var[fun ω ↦ ∑ j ∈ Finset.range k, W j ω; μ]| ≤ _
  rw [abs_sub_comm, bern_var_sub_diag_eq W k hW_mem2 hW_mean]
  rw [Finset.card_range] at hoff_tot
  have hkp : (k : ℝ) * (p : ℝ) ≤ dN :=
    by exact_mod_cast (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) hkpq)
  have hBw_sq : Bw ^ 2 = 4 * M ^ 2 * (p : ℝ) ^ 2 / (dN : ℝ) := by
    dsimp [Bw]; rw [div_pow, Real.sq_sqrt hd0.le]; ring
  refine (hoff_tot.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    hY_tail (by positivity)) (Nat.cast_nonneg _))).trans ?_
  rw [hBw_sq, show ((q : ℝ) + 1) ^ (-2 : ℝ) = (((q : ℝ) + 1) ^ 2)⁻¹ by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]]
  calc (k : ℝ) * (2 * (4 * (4 * M ^ 2 * (p : ℝ) ^ 2 / (dN : ℝ))) *
          ((((q : ℝ) + 1) ^ 2)⁻¹ * max C₂ 0))
      = 32 * M ^ 2 * max C₂ 0 * (((k : ℝ) * (p : ℝ)) / (dN : ℝ)) *
          ((p : ℝ) / ((q : ℝ) + 1) ^ 2) := by ring
    _ ≤ 32 * M ^ 2 * max C₂ 0 * 1 * ((p : ℝ) / ((q : ℝ) + 1) ^ 2) := by
        gcongr; exact (div_le_one hd0).mpr hkp
    _ = 32 * M ^ 2 * max C₂ 0 * ((p : ℝ) / ((q : ℝ) + 1) ^ 2) := by ring

private lemma bern_Tsum_sub_varBig_tendsto {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {U : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ} {M C₂ : ℝ}
    (hd_top : Tendsto d atTop atTop) (hU_meas : ∀ N i, Measurable (U N i)) (hM : 0 < M)
    (hU_mean : ∀ N i, ∫ ω, U N i ω ∂P N = 0) (hU_bdd : ∀ N i ω, |U N i ω| ≤ 2 * M)
    (hU_sum : ∀ N, Summable fun k : ℕ ↦ natProcessAlphaMixing (U N) (P N) k)
    (hU_tail : ∀ N (q : ℕ), ∑' m : ℕ, natProcessAlphaMixing (U N) (P N) (q + m + 1) ≤
      ((q : ℝ) + 1) ^ (-2 : ℝ) * max C₂ 0) :
    Tendsto (fun N ↦ |bernTsum U d P N - Var[bernBigU U d N; P N]|) atTop (𝓝 0) := by
  obtain ⟨hev_p, _, _, _, hp_q2, _⟩ := bernstein_params_asymptotics
  have hev_all : ∀ᶠ N in atTop, 1 ≤ d N ∧ 1 ≤ bernsteinP (d N) ∧ 1 ≤ bernsteinQ (d N) ∧
      bernsteinK (d N) * (bernsteinP (d N) + bernsteinQ (d N)) ≤ d N :=
    (hd_top.eventually_ge_atTop 1).and
      ((hd_top.eventually hev_p).mono fun _ h ↦ ⟨h.1, h.2.1, h.2.2.2⟩)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hp_q2.comp hd_top).const_mul (32 * M ^ 2 * max C₂ 0))
    (.of_forall fun _ ↦ abs_nonneg _) (hev_all.mono fun N ⟨hd1, hp1, hq1, hkpq⟩ ↦
      bern_Tsum_sub_varBig_bound hd1 hp1 hq1 hkpq (hU_meas N) hM (hU_mean N) (hU_bdd N)
        (hU_sum N) (hU_tail N (bernsteinQ (d N))))

private lemma bern_varBig_sub_varSU_tendsto {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {U : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ} {M C₂ : ℝ}
    (hd_top : Tendsto d atTop atTop) (hU_meas : ∀ N i, Measurable (U N i)) (hM : 0 < M)
    (hU_mean : ∀ N i, ∫ ω, U N i ω ∂P N = 0) (hU_bdd : ∀ N i ω, |U N i ω| ≤ 2 * M)
    (hU_sum : ∀ N, Summable fun k : ℕ ↦ natProcessAlphaMixing (U N) (P N) k)
    (hU_tsum : ∀ N, ∑' k : ℕ, natProcessAlphaMixing (U N) (P N) k ≤ max C₂ 0)
    (hdiff_L2 : Tendsto (fun N ↦ ∫ ω, ((∑ i ∈ Finset.range (d N), U N i ω) / Real.sqrt (d N) -
        bernBigU U d N ω) ^ 2 ∂P N) atTop (𝓝 0)) :
    Tendsto (fun N ↦ |Var[bernBigU U d N; P N] -
        Var[fun ω ↦ (∑ i ∈ Finset.range (d N), U N i ω) / Real.sqrt (d N); P N]|) atTop (𝓝 0) := by
  let B_U : ℝ := (1 + 8 * max C₂ 0) * (2 * M) ^ 2
  let S_U : (N : ℕ) → Ω N → ℝ := fun N ω ↦ (∑ i ∈ Finset.range (d N), U N i ω) / Real.sqrt (d N)
  have hSU_mem2 : ∀ N, MemLp (S_U N) 2 (P N) := fun N ↦ bern_sum_div_mem2 hU_meas hU_bdd N _ _
  have hBig_mem2 : ∀ N, MemLp (bernBigU U d N) 2 (P N) := fun N ↦ memLp_finsetSum
    (Finset.range (bernsteinK (d N))) fun j _ ↦ bern_blockW_mem2 (P := P) hU_meas hU_bdd N j
  have hSU_mean : ∀ N, ∫ ω, S_U N ω ∂P N = 0 := fun N ↦ by
    dsimp only [S_U]; rw [integral_div, integral_finsetSum _ fun i _ ↦
      (bern_mem2 hU_meas hU_bdd N i).integrable one_le_two]; simp [hU_mean]
  have hBig_mean : ∀ N, ∫ ω, bernBigU U d N ω ∂P N = 0 := fun N ↦ by
    dsimp only [bernBigU]; rw [integral_finsetSum _ fun j _ ↦
      (bern_blockW_mem2 (P := P) hU_meas hU_bdd N j).integrable one_le_two]
    exact Finset.sum_eq_zero fun j _ ↦ by
      dsimp only [bernBlockW]; rw [integral_div, integral_finsetSum _ fun i _ ↦
        (bern_mem2 hU_meas hU_bdd N _).integrable one_le_two]; simp [hU_mean]
  have hev_bd : ∀ᶠ N in atTop, ∫ ω, S_U N ω ^ 2 ∂P N ≤ B_U ∧
      ∫ ω, bernBigU U d N ω ^ 2 ∂P N ≤ 2 * B_U + 1 := by
    filter_upwards [hd_top.eventually_ge_atTop 1,
      (tendsto_order.mp hdiff_L2).2 (1 / 2) (by norm_num)] with N hd1 _
    have hd0 : (d N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hSU_le : ∫ ω, S_U N ω ^ 2 ∂P N ≤ B_U := by
      rw [integral_sq_eq_var_of_mean (hSU_mem2 N) (hSU_mean N)]
      exact (bern_sum_div_var_le hU_meas hM hU_bdd hU_sum hU_tsum hd1 _).trans_eq
        (by dsimp [B_U]; simp [hd0])
    have hi := integral_sq_le_two_mul_add (hSU_mem2 N) (hBig_mem2 N)
    exact ⟨hSU_le, by dsimp only [S_U] at hi ⊢; linarith⟩
  set K_sq : ℝ := Real.sqrt (2 * B_U + 1) + Real.sqrt B_U
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ((Real.continuous_sqrt.tendsto 0).comp hdiff_L2).mul_const K_sq)
    (.of_forall fun _ ↦ abs_nonneg _) (hev_bd.mono fun N ⟨hSU_le, hBig_le⟩ ↦ ?_)
  rw [← integral_sq_eq_var_of_mean (hBig_mem2 N) (hBig_mean N),
    ← integral_sq_eq_var_of_mean (hSU_mem2 N) (hSU_mean N)]
  refine (abs_integral_sq_sub_integral_sq_le (hBig_mem2 N) (hSU_mem2 N)).trans ?_
  rw [show (∫ ω, (bernBigU U d N ω - S_U N ω) ^ 2 ∂P N) =
    ∫ ω, (S_U N ω - bernBigU U d N ω) ^ 2 ∂P N from integral_congr_ae (.of_forall fun ω ↦ by ring)]
  exact mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt hBig_le)
    (Real.sqrt_le_sqrt hSU_le)) (Real.sqrt_nonneg _)

private lemma bernstein_trunc_charFun_sub_exp_tendsto {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {X : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    (hX : IsTriangularMixingArray X d P) {M T : ℝ} (hM : 0 < M) (hT : 0 ≤ T)
    (tSeq : ℕ → ℝ) (ht : ∀ N, |tSeq N| ≤ T) :
    Tendsto (fun N ↦ ‖charFun ((P N).map fun ω ↦
        (∑ i ∈ Finset.range (d N), triangularTruncArray X d P M N i ω) / Real.sqrt (d N))
          (tSeq N) -
      Complex.exp (-((tSeq N : ℂ) ^ 2 * (Var[fun ω ↦
        (∑ i ∈ Finset.range (d N), triangularTruncArray X d P M N i ω) / Real.sqrt (d N);
        P N] : ℂ) / 2))‖) atTop (𝓝 0) := by
  rcases isTriangularMixingArray_iff.mp hX with ⟨hd_top, hmeas, δ, _, C₂, hδ, _, _, hsum, hC₂⟩
  let U := triangularTruncArray X d P M
  let S_U : (N : ℕ) → Ω N → ℝ := fun N ω ↦ (∑ i ∈ Finset.range (d N), U N i ω) / Real.sqrt (d N)
  have hU_meas : ∀ N i, Measurable (U N i) :=
    fun N i ↦ triangularTruncArray_measurable hmeas hM.le N i
  have hU_mean : ∀ N i, ∫ ω, U N i ω ∂P N = 0 :=
    fun N i ↦ triangularTruncArray_integral_eq_zero hmeas hM.le N i
  have hU_bdd : ∀ N i ω, |U N i ω| ≤ 2 * M :=
    fun N i ω ↦ abs_triangularTruncArray_le hmeas hM.le N i ω
  have hU_α : ∀ N k, natProcessAlphaMixing (U N) (P N) k ≤ triangularAlphaMixing X d P N k :=
    fun N k ↦ natProcessAlphaMixing_triangularTruncArray_le hmeas hM.le N k
  have hα_U := fun N ↦ summable_alphaMixing_and_tail_of_sq_mul hδ hsum hC₂ N (hU_meas N) (hU_α N)
  have hdiff_L2 := bern_big_sub_su_L2 hd_top hU_meas hM hU_mean hU_bdd (fun N ↦ (hα_U N).1)
    (fun N ↦ (hα_U N).2.1)
  have hchar_diff : Tendsto (fun N ↦
      ‖charFun ((P N).map (S_U N)) (tSeq N) - charFun ((P N).map (bernBigU U d N)) (tSeq N)‖)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ((Real.continuous_sqrt.tendsto 0).comp hdiff_L2).const_mul T)
      (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun N ↦ ?_)
    have hBig_mem : MemLp (bernBigU U d N) 2 (P N) := memLp_finsetSum
      (Finset.range (bernsteinK (d N))) fun j _ ↦ bern_blockW_mem2 (P := P) hU_meas hU_bdd N j
    exact (abs_charFun_sub_charFun_le (bern_sum_div_mem2 hU_meas hU_bdd N _ _)
      hBig_mem (tSeq N)).trans (mul_le_mul_of_nonneg_right (ht N) (Real.sqrt_nonneg _))
  have hchar_blocks := bern_char_blocks_tendsto hδ hsum hC₂ hd_top hU_meas hU_α tSeq
  have hchar_prod := bern_char_prod_tendsto hd_top hU_meas hM hU_mean hU_bdd
    (fun N ↦ (hα_U N).1) (fun N ↦ (hα_U N).2.1) hT tSeq ht
  have hT_varBig := bern_Tsum_sub_varBig_tendsto hd_top hU_meas hM hU_mean hU_bdd
    (fun N ↦ (hα_U N).1) (fun N ↦ (hα_U N).2.2)
  have hvarBig_SU := bern_varBig_sub_varSU_tendsto hd_top hU_meas hM hU_mean hU_bdd
    (fun N ↦ (hα_U N).1) (fun N ↦ (hα_U N).2.1) hdiff_L2
  have hexp_diff : Tendsto (fun N ↦
      ‖Complex.exp (-(((tSeq N) ^ 2 * bernTsum U d P N / 2 : ℝ) : ℂ)) -
        Complex.exp (-((tSeq N : ℂ) ^ 2 * (Var[S_U N; P N] : ℂ) / 2))‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hT_varBig.add hvarBig_SU).const_mul (T ^ 2 / 2))
      (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun N ↦ ?_)
    rw [show -(((tSeq N) ^ 2 * bernTsum U d P N / 2 : ℝ) : ℂ) =
      -((tSeq N : ℂ) ^ 2 * (bernTsum U d P N : ℂ) / 2) by push_cast; ring]
    exact norm_cexp_neg_sq_mul_sub_le (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
      sq_nonneg _) (variance_nonneg _ _) (ht N) (abs_sub_le _ _ _)
  have hsum_tend := ((hchar_diff.add hchar_blocks).add hchar_prod).add hexp_diff
  simp only [add_zero] at hsum_tend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
    (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun N ↦ ?_)
  dsimp only [S_U, U]
  have t1 := norm_sub_le_norm_sub_add_norm_sub (charFun ((P N).map (S_U N)) (tSeq N))
    (charFun ((P N).map (bernBigU U d N)) (tSeq N))
    (Complex.exp (-((tSeq N : ℂ) ^ 2 * (Var[S_U N; P N] : ℂ) / 2)))
  have t2 := norm_sub_le_norm_sub_add_norm_sub (charFun ((P N).map (bernBigU U d N)) (tSeq N))
    (∏ j ∈ Finset.range (bernsteinK (d N)), charFun ((P N).map (bernBlockW U d N j)) (tSeq N))
    (Complex.exp (-((tSeq N : ℂ) ^ 2 * (Var[S_U N; P N] : ℂ) / 2)))
  have t3 := norm_sub_le_norm_sub_add_norm_sub
    (∏ j ∈ Finset.range (bernsteinK (d N)), charFun ((P N).map (bernBlockW U d N j)) (tSeq N))
    (Complex.exp (-(((tSeq N) ^ 2 * bernTsum U d P N / 2 : ℝ) : ℂ)))
    (Complex.exp (-((tSeq N : ℂ) ^ 2 * (Var[S_U N; P N] : ℂ) / 2)))
  linarith

end BernsteinProof

section MainTheorems

private lemma triangularAlphaMixing_comp {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {X : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ} {P : (N : ℕ) → Measure (Ω N)}
    (η : ℕ → ℕ) (k m : ℕ) :
    triangularAlphaMixing (fun j ↦ X (η j)) (d ∘ η) (fun j ↦ P (η j)) k m =
      triangularAlphaMixing X d P (η k) m := by
  simp only [triangularAlphaMixing_def, Function.comp_apply]

private lemma isTriangularMixingArray_comp {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {X : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ} {P : (N : ℕ) → Measure (Ω N)}
    (hX : IsTriangularMixingArray X d P) {η : ℕ → ℕ} (hη : Tendsto η atTop atTop) :
    IsTriangularMixingArray (fun k ↦ X (η k)) (d ∘ η) (fun k ↦ P (η k)) := by
  rcases isTriangularMixingArray_iff.mp hX with ⟨hd, hm, δ, C₁, C₂, hδ, hLp, hmom, hsum, hC₂⟩
  exact isTriangularMixingArray_iff.mpr ⟨hd.comp hη, fun k i hi ↦ hm (η k) i hi, δ, C₁, C₂, hδ,
    fun k i hi ↦ hLp (η k) i hi, fun k i hi ↦ hmom (η k) i hi,
    fun k ↦ by simpa only [triangularAlphaMixing_comp η k] using hsum (η k),
    fun k ↦ by simpa only [triangularAlphaMixing_comp η k] using hC₂ (η k)⟩

private lemma tendsto_charFun_sub_exp_of_bdd {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {X : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] (hX : IsTriangularMixingArray X d P)
    {T : ℝ} (hT : 0 ≤ T) (tSeq : ℕ → ℝ) (ht : ∀ N, |tSeq N| ≤ T) :
    Tendsto (fun N ↦ ‖charFun ((P N).map fun ω ↦
        (∑ i ∈ Finset.range (d N), (X N i ω - ∫ ω', X N i ω' ∂P N)) / Real.sqrt (d N)) (tSeq N) -
      Complex.exp (-((tSeq N : ℂ) ^ 2 * (Var[fun ω ↦
        (∑ i ∈ Finset.range (d N), X N i ω) / Real.sqrt (d N); P N] : ℂ) / 2))‖)
      atTop (𝓝 0) := by
  obtain ⟨_, hmeas, δ, _, _, hδ, hLp, _, _, _⟩ := isTriangularMixingArray_iff.mp hX
  obtain ⟨α, K_tr, hα, hK_tr, htrunc⟩ := hX.exists_truncation_sq_integral_bound
  obtain ⟨K_var, _, hvar_le⟩ := hX.variance_sum_div_sqrt_le
  let S : (N : ℕ) → Ω N → ℝ := fun N ω ↦
    (∑ i ∈ Finset.range (d N), (X N i ω - ∫ ω', X N i ω' ∂P N)) / Real.sqrt (d N)
  let S_U : ℝ → (N : ℕ) → Ω N → ℝ := fun M N ω ↦
    (∑ i ∈ Finset.range (d N), triangularTruncArray X d P M N i ω) / Real.sqrt (d N)
  have hS_mem2 : ∀ N, MemLp (S N) 2 (P N) := fun N ↦ by
    have h2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ) :=
      (ENNReal.ofReal_ofNat (n := 2)).symm ▸ ENNReal.ofReal_le_ofReal (by linarith)
    rw [show S N = fun ω ↦ (Real.sqrt (d N))⁻¹ * ∑ i ∈ Finset.range (d N),
        (X N i ω - ∫ ω', X N i ω' ∂P N) by ext ω; simp [S, div_eq_inv_mul]]
    exact (memLp_finsetSum (Finset.range (d N)) fun i hi ↦
      ((hLp N i (Finset.mem_range.mp hi)).sub (memLp_const _)).mono_exponent h2).const_mul _
  have hS_mean : ∀ N, ∫ ω, S N ω ∂P N = 0 := fun N ↦ by
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ) :=
      ENNReal.ofReal_one.symm ▸ ENNReal.ofReal_le_ofReal (by linarith)
    have hint : ∀ i ∈ Finset.range (d N), Integrable (X N i) (P N) := fun i hi ↦
      ((hLp N i (Finset.mem_range.mp hi)).mono_exponent h1).integrable le_rfl
    dsimp only [S]; rw [integral_div, integral_finsetSum _
      (f := fun i ω ↦ X N i ω - ∫ ω', X N i ω' ∂P N)
      fun i hi ↦ (hint i hi).sub (integrable_const _)]
    rw [Finset.sum_eq_zero fun i hi ↦ by
      rw [integral_sub (hint i hi) (integrable_const _), integral_const, probReal_univ,
        one_smul, sub_self], zero_div]
  have hS_sq : ∀ N, ∫ ω, S N ω ^ 2 ∂P N =
      Var[fun ω ↦ (∑ i ∈ Finset.range (d N), X N i ω) / Real.sqrt (d N); P N] := fun N ↦
    (integral_sq_eq_var_of_mean (hS_mem2 N) (hS_mean N)).trans (variance_centeredSum_eq hmeas N)
  let K_sum : ℝ := Real.sqrt K_var + Real.sqrt (2 * K_var + 2 * K_tr)
  have herr_tend : Tendsto (fun M : ℝ ↦ (T + (T ^ 2 / 2) * K_sum) *
      Real.sqrt (K_tr * M ^ (-α))) atTop (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp
      (by simpa using (tendsto_rpow_neg_atTop hα).const_mul K_tr)).const_mul
        (T + (T ^ 2 / 2) * K_sum)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M₀, hM₀⟩ :=
    (tendsto_order.mp herr_tend).2 (ε / 2) (by positivity) |>.exists_forall_of_atTop
  set M := max M₀ 1; have hM_pos : 0 < M := by positivity
  have hM_err := hM₀ M (le_max_left _ _)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (bernstein_trunc_charFun_sub_exp_tendsto hX hM_pos hT tSeq ht) (ε / 2) (by positivity)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hU_meas : ∀ n i, Measurable (triangularTruncArray X d P M n i) :=
    fun n i ↦ triangularTruncArray_measurable hmeas hM_pos.le n i
  have hU_bdd : ∀ n i ω, |triangularTruncArray X d P M n i ω| ≤ 2 * M :=
    fun n i ω ↦ abs_triangularTruncArray_le hmeas hM_pos.le n i ω
  have hU_mem2 : MemLp (S_U M N) 2 (P N) :=
    bern_sum_div_mem2 hU_meas hU_bdd N (Real.sqrt (d N)) (Finset.range (d N))
  have hU_mean : ∫ ω, S_U M N ω ∂P N = 0 := by
    dsimp only [S_U]; rw [integral_div, integral_finsetSum _
      (f := fun i ω ↦ triangularTruncArray X d P M N i ω)
      fun i _ ↦ (bern_mem2 hU_meas hU_bdd N i).integrable one_le_two]
    simp [triangularTruncArray_integral_eq_zero hmeas hM_pos.le N]
  have hU_sq : ∫ ω, S_U M N ω ^ 2 ∂P N = Var[S_U M N; P N] :=
    integral_sq_eq_var_of_mean hU_mem2 hU_mean
  have htruncN : ∫ ω, (S N ω - S_U M N ω) ^ 2 ∂P N ≤ K_tr * M ^ (-α) := htrunc hM_pos N
  have hSU_sq_le : ∫ ω, S_U M N ω ^ 2 ∂P N ≤ 2 * K_var + 2 * K_tr := by
    have hm1 : M ^ (-α) ≤ 1 := by
      simpa [Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos zero_lt_one (le_max_right M₀ 1) (by linarith)
    have hi := integral_sq_le_two_mul_add (hS_mem2 N) hU_mem2
    rw [hS_sq N] at hi; nlinarith [hvar_le N, htruncN, mul_le_mul_of_nonneg_left hm1 hK_tr]
  have hvar_diff : |Var[S_U M N; P N] -
        Var[fun ω ↦ (∑ i ∈ Finset.range (d N), X N i ω) / Real.sqrt (d N); P N]| ≤
      K_sum * Real.sqrt (K_tr * M ^ (-α)) := by
    rw [← hU_sq, ← hS_sq N]
    refine (abs_integral_sq_sub_integral_sq_le hU_mem2 (hS_mem2 N)).trans ?_
    rw [show (∫ ω, (S_U M N ω - S N ω) ^ 2 ∂P N) = ∫ ω, (S N ω - S_U M N ω) ^ 2 ∂P N from
      integral_congr_ae (.of_forall fun ω ↦ by ring)]
    exact (mul_le_mul (Real.sqrt_le_sqrt htruncN) (add_le_add (Real.sqrt_le_sqrt hSU_sq_le)
      (Real.sqrt_le_sqrt ((hS_sq N).symm ▸ hvar_le N))) (by positivity) (by positivity)).trans_eq
      (by dsimp only [K_sum]; ring)
  have h1 : ‖charFun ((P N).map (S N)) (tSeq N) - charFun ((P N).map (S_U M N)) (tSeq N)‖ ≤
      T * Real.sqrt (K_tr * M ^ (-α)) := (abs_charFun_sub_charFun_le (hS_mem2 N) hU_mem2 _).trans
    (mul_le_mul (ht N) (Real.sqrt_le_sqrt htruncN) (Real.sqrt_nonneg _) hT)
  have h2 : ‖charFun ((P N).map (S_U M N)) (tSeq N) -
        Complex.exp (-((tSeq N : ℂ) ^ 2 * (Var[S_U M N; P N] : ℂ) / 2))‖ < ε / 2 := by
    have hN' := hN₀ N hN; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hN'
  have h3 : ‖Complex.exp (-((tSeq N : ℂ) ^ 2 * (Var[S_U M N; P N] : ℂ) / 2)) -
        Complex.exp (-((tSeq N : ℂ) ^ 2 * (Var[fun ω ↦
          (∑ i ∈ Finset.range (d N), X N i ω) / Real.sqrt (d N); P N] : ℂ) / 2))‖ ≤
      (T ^ 2 / 2) * K_sum * Real.sqrt (K_tr * M ^ (-α)) :=
    (norm_cexp_neg_sq_mul_sub_le (variance_nonneg _ _) (variance_nonneg _ _)
      (ht N) hvar_diff).trans_eq (by ring)
  exact ((norm_sub_le_norm_sub_add_norm_sub _ (charFun ((P N).map (S_U M N)) (tSeq N))
    _).trans (add_le_add h1 ((norm_sub_le_norm_sub_add_norm_sub _
      (Complex.exp (-((tSeq N : ℂ) ^ 2 * (Var[S_U M N; P N] : ℂ) / 2))) _).trans
      (add_le_add h2.le h3)))).trans_lt (by linarith)

/-- **Ekström's (2014) triangular-array CLT (characteristic-function Gaussian coupling form)**:
for any array satisfying `IsTriangularMixingArray X d P` and any `t : ℝ`, the characteristic
function of the centered partial sum `(∑ i < d N, (X N i - E[X N i])) / √(d N)` approaches
the characteristic function of `gaussianReal 0 (Var[S_N; P N]).toNNReal` as `N → ∞`. -/
theorem IsTriangularMixingArray.tendsto_charFun_sub_gaussianReal {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {X : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    (hX : IsTriangularMixingArray X d P) (t : ℝ) :
    Tendsto (fun N ↦ ‖charFun ((P N).map fun ω ↦
        (∑ i ∈ Finset.range (d N), (X N i ω - ∫ ω', X N i ω' ∂P N)) / Real.sqrt (d N)) t -
      charFun (gaussianReal 0 (Var[fun ω ↦
        (∑ i ∈ Finset.range (d N), X N i ω) / Real.sqrt (d N); P N]).toNNReal) t‖)
      atTop (𝓝 0) :=
  (tendsto_charFun_sub_exp_of_bdd hX (abs_nonneg t) (fun _ ↦ t) (fun _ ↦ le_rfl)).congr fun N ↦
    by rw [charFun_gaussianReal_zero_mean, Real.coe_toNNReal _ (variance_nonneg _ _)]

/-- **Ekström's (2014) triangular-array CLT (Lévy–Prokhorov distance form)**:
under `IsTriangularMixingArray X d P`, the Lévy–Prokhorov distance between the law of the
centered partial sum `S_N = (∑ i < d N, (X N i - E[X N i])) / √(d N)` and
`gaussianReal 0 (Var[S_N; P N]).toNNReal` converges to `0` without assuming variance
convergence. -/
theorem IsTriangularMixingArray.tendsto_levyProkhorovDist_gaussianReal {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {X : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    (hX : IsTriangularMixingArray X d P) :
    Tendsto (fun N ↦ levyProkhorovDist ((P N).map fun ω ↦
        (∑ i ∈ Finset.range (d N), (X N i ω - ∫ ω', X N i ω' ∂P N)) / Real.sqrt (d N))
      (gaussianReal 0 (Var[fun ω ↦
        (∑ i ∈ Finset.range (d N), X N i ω) / Real.sqrt (d N); P N]).toNNReal))
      atTop (𝓝 0) := by
  let S : (N : ℕ) → Ω N → ℝ := fun N ω ↦
    (∑ i ∈ Finset.range (d N), (X N i ω - ∫ ω', X N i ω' ∂P N)) / Real.sqrt (d N)
  let v : ℕ → ℝ≥0 := fun N ↦
    (Var[fun ω ↦ (∑ i ∈ Finset.range (d N), X N i ω) / Real.sqrt (d N); P N]).toNNReal
  have hmeas_S : ∀ N, Measurable (S N) := fun N ↦ (Finset.measurable_sum _ fun i hi ↦
    ((isTriangularMixingArray_iff.mp hX).2.1 N i (Finset.mem_range.mp hi)).sub
      measurable_const).div_const _
  have hlp_nn : ∀ μ ν : Measure ℝ, 0 ≤ levyProkhorovDist μ ν := fun _ _ ↦ ENNReal.toReal_nonneg
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot; obtain ⟨ε, hε, hfreq⟩ := hnot
  obtain ⟨φ, hφ_mono, hφ_eps⟩ := exists_strictMono_of_frequently (frequently_atTop.mpr fun n ↦ by
    obtain ⟨N, hNn, hN⟩ := hfreq n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hlp_nn _ _)] at hN; exact ⟨N, hNn, hN⟩)
  obtain ⟨K, _, hK⟩ := hX.variance_sum_div_sqrt_le
  obtain ⟨v₀, hv₀, ψ, hψ_mono, hψ_lim⟩ := isCompact_Icc.tendsto_subseq
    (fun k ↦ ⟨variance_nonneg _ _, hK (φ k)⟩ : ∀ k, Var[fun ω ↦
      (∑ i ∈ Finset.range (d (φ k)), X (φ k) i ω) / Real.sqrt (d (φ k)); P (φ k)] ∈ Set.Icc 0 K)
  let η : ℕ → ℕ := φ ∘ ψ; let v₀nn : ℝ≥0 := ⟨v₀, hv₀.1⟩
  have hXη := isTriangularMixingArray_comp hX (hφ_mono.comp hψ_mono).tendsto_atTop
  have hchar_G : ∀ t : ℝ, Tendsto (fun k ↦ charFun (gaussianReal 0 (v (η k))) t)
      atTop (𝓝 (charFun (gaussianReal 0 v₀nn) t)) := fun t ↦ by
    simp_rw [charFun_gaussianReal_zero_mean]
    exact ((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-((t : ℂ) ^ 2 * (x : ℂ) / 2))).tendsto
      v₀).comp (hψ_lim.congr fun k ↦ (Real.coe_toNNReal _ (variance_nonneg _ _)).symm)
  have hchar_S : ∀ t : ℝ, Tendsto (fun k ↦ charFun ((P (η k)).map (S (η k))) t)
      atTop (𝓝 (charFun (gaussianReal 0 v₀nn) t)) := fun t ↦ by
    have hdiff0 := tendsto_zero_iff_norm_tendsto_zero.mpr (hXη.tendsto_charFun_sub_gaussianReal t)
    dsimp only [S, v, η] at hchar_G ⊢
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hdiff0.add (hchar_G t)
  have hlp_of : ∀ (μ : ℕ → ProbabilityMeasure ℝ) (μ₀ : ProbabilityMeasure ℝ),
      (∀ t : ℝ, Tendsto (fun k ↦ charFun (μ k : Measure ℝ) t) atTop
        (𝓝 (charFun (μ₀ : Measure ℝ) t))) →
      Tendsto (fun k ↦ levyProkhorovDist (μ k : Measure ℝ) (μ₀ : Measure ℝ)) atTop (𝓝 0) := by
    intro μ μ₀ hch
    have hlp := (LevyProkhorov.continuous_ofMeasure_probabilityMeasure.tendsto μ₀).comp
      (ProbabilityMeasure.tendsto_of_tendsto_charFun hch)
    rw [tendsto_iff_dist_tendsto_zero] at hlp
    exact hlp.congr fun k ↦ by dsimp; rw [LevyProkhorov.dist_probabilityMeasure_def]
  have hlpS := hlp_of (fun k ↦ ⟨(P (η k)).map (S (η k)),
    (Measure.isProbabilityMeasure_map_iff (hmeas_S (η k)).aemeasurable).mpr inferInstance⟩)
    ⟨gaussianReal 0 v₀nn, inferInstance⟩ hchar_S
  have hlpG := hlp_of (fun k ↦ ⟨gaussianReal 0 (v (η k)), inferInstance⟩)
    ⟨gaussianReal 0 v₀nn, inferInstance⟩ hchar_G
  have htri : Tendsto (fun k ↦ levyProkhorovDist ((P (η k)).map (S (η k)))
      (gaussianReal 0 (v (η k)))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hlpS.add hlpG) (.of_forall fun _ ↦ hlp_nn _ _) (.of_forall fun k ↦ ?_)
    have h_le := levyProkhorovDist_triangle ((P (η k)).map (S (η k))) (gaussianReal 0 v₀nn)
      (gaussianReal 0 (v (η k)))
    rwa [levyProkhorovDist_comm (gaussianReal 0 v₀nn) (gaussianReal 0 (v (η k)))] at h_le
  obtain ⟨k₀, hk₀⟩ := (tendsto_order.mp htri).2 ε hε |>.exists_forall_of_atTop
  exact absurd (hφ_eps (ψ k₀)) (not_le_of_gt (hk₀ k₀ le_rfl))

/-- **Ekström's (2014) triangular-array CLT (fixed-variance convergence in distribution)**:
if `IsTriangularMixingArray X d P` holds and the row variances `Var[S_N; P N]` converge to
`v : ℝ≥0`, then `(∑ i < d N, (X N i - E[X N i])) / √(d N)` converges in distribution to
`gaussianReal 0 v`. -/
theorem IsTriangularMixingArray.tendstoInDistribution_of_tendsto_variance {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {X : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)] {v : ℝ≥0}
    (hX : IsTriangularMixingArray X d P)
    (hvar : Tendsto (fun N ↦ Var[fun ω ↦ (∑ i ∈ Finset.range (d N), X N i ω) /
        Real.sqrt (d N); P N]) atTop (𝓝 (v : ℝ))) :
    TendstoInDistribution (fun N ω ↦
        (∑ i ∈ Finset.range (d N), (X N i ω - ∫ ω', X N i ω' ∂P N)) / Real.sqrt (d N))
      atTop (id : ℝ → ℝ) P (gaussianReal 0 v) := by
  have hmeas : ∀ N, AEMeasurable (fun ω ↦
      (∑ i ∈ Finset.range (d N), (X N i ω - ∫ ω', X N i ω' ∂P N)) / Real.sqrt (d N)) (P N) :=
    fun N ↦ ((Finset.measurable_sum _ fun i hi ↦
      ((isTriangularMixingArray_iff.mp hX).2.1 N i (Finset.mem_range.mp hi)).sub
        measurable_const).div_const _).aemeasurable
  refine TendstoInDistribution.of_tendsto_charFun hmeas aemeasurable_id fun t ↦ ?_
  rw [Measure.map_id]
  have hgauss : Tendsto (fun N ↦ charFun (gaussianReal 0 (Var[fun ω ↦
        (∑ i ∈ Finset.range (d N), X N i ω) / Real.sqrt (d N); P N]).toNNReal) t)
      atTop (𝓝 (charFun (gaussianReal 0 v) t)) := by
    simp_rw [charFun_gaussianReal_zero_mean]
    have hcont : Continuous fun x : ℝ ↦ Complex.exp (-((t : ℂ) ^ 2 * (x : ℂ) / 2)) := by fun_prop
    exact (hcont.tendsto (v : ℝ)).comp
      (hvar.congr fun N ↦ (Real.coe_toNNReal _ (variance_nonneg _ _)).symm)
  simpa only [sub_add_cancel, zero_add] using
    (tendsto_zero_iff_norm_tendsto_zero.mpr (hX.tendsto_charFun_sub_gaussianReal t)).add hgauss

/-- **Ekström's (2014) triangular-array CLT (variance-normalized convergence in distribution)**:
under `IsTriangularMixingArray X d P` and a uniform positive lower bound `v₀ > 0` on
`Var[S_N; P N]`, the studentized sums
`((∑ i < d N, (X N i - E[X N i])) / √(d N)) / √Var[S_N; P N]` converge in distribution to
`gaussianReal 0 1`. -/
theorem IsTriangularMixingArray.tendstoInDistribution_div_sqrt_variance {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {X : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    (hX : IsTriangularMixingArray X d P)
    (hv₀ : ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ᶠ N in atTop,
      v₀ ≤ Var[fun ω ↦ (∑ i ∈ Finset.range (d N), X N i ω) / Real.sqrt (d N); P N]) :
    TendstoInDistribution (fun N ω ↦
        ((∑ i ∈ Finset.range (d N), (X N i ω - ∫ ω', X N i ω' ∂P N)) / Real.sqrt (d N)) /
          Real.sqrt Var[fun ω ↦
            (∑ i ∈ Finset.range (d N), X N i ω) / Real.sqrt (d N); P N])
      atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
  obtain ⟨v₀, hv₀_pos, hv₀_ev⟩ := hv₀
  let S : (N : ℕ) → Ω N → ℝ := fun N ω ↦
    (∑ i ∈ Finset.range (d N), (X N i ω - ∫ ω', X N i ω' ∂P N)) / Real.sqrt (d N)
  let σ : ℕ → ℝ := fun N ↦
    Real.sqrt Var[fun ω ↦ (∑ i ∈ Finset.range (d N), X N i ω) / Real.sqrt (d N); P N]
  have hS_meas : ∀ N, Measurable (S N) := fun N ↦ (Finset.measurable_sum _ fun i hi ↦
    ((isTriangularMixingArray_iff.mp hX).2.1 N i (Finset.mem_range.mp hi)).sub
      measurable_const).div_const _
  refine TendstoInDistribution.of_tendsto_charFun
    (fun N ↦ (hS_meas N).div_const _ |>.aemeasurable) aemeasurable_id fun t ↦ ?_
  rw [Measure.map_id]
  let tSeq : ℕ → ℝ := fun N ↦ if Real.sqrt v₀ ≤ σ N then t / σ N else 0
  have ht_bdd : ∀ N, |tSeq N| ≤ |t| / Real.sqrt v₀ := fun N ↦ by
    dsimp only [tSeq]; split_ifs with hσ
    · rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (Real.sqrt_pos.mpr hv₀_pos) hσ
    · rw [abs_zero]; positivity
  have hchar := tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_charFun_sub_exp_of_bdd hX (by positivity) tSeq ht_bdd)
  rw [show charFun (gaussianReal 0 1) t = Complex.exp (-((t : ℂ) ^ 2 / 2)) by
    rw [charFun_gaussianReal_zero_mean]; simp]
  have hdiff0 : Tendsto (fun N ↦ charFun ((P N).map fun ω ↦ S N ω / σ N) t -
      Complex.exp (-((t : ℂ) ^ 2 / 2))) atTop (𝓝 0) := by
    refine hchar.congr' (hv₀_ev.mono fun N hN ↦ ?_)
    have hσ_ge : Real.sqrt v₀ ≤ σ N := Real.sqrt_le_sqrt hN
    have hσ_pos : 0 < σ N := (Real.sqrt_pos.mpr hv₀_pos).trans_le hσ_ge
    have htSeq_eq : tSeq N = t / σ N := by simp only [tSeq, hσ_ge, ↓reduceIte]
    have hdiv_m : Measurable (fun y : ℝ ↦ y / σ N) := measurable_id'.div_const _
    have hcf_scale : charFun ((P N).map fun ω ↦ S N ω / σ N) t =
        charFun ((P N).map (S N)) (t / σ N) := by
      rw [show ((P N).map fun ω ↦ S N ω / σ N) = (((P N).map (S N)).map (fun y ↦ y / σ N)) from
          (Measure.map_map hdiv_m (hS_meas N)).symm, charFun_apply_real, charFun_apply_real,
        integral_map hdiv_m.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
      congr 1 with x; congr 2; push_cast; ring
    have hvar_eq : (tSeq N : ℂ) ^ 2 * (Var[fun ω ↦
        (∑ i ∈ Finset.range (d N), X N i ω) / Real.sqrt (d N); P N] : ℂ) / 2 = (t : ℂ) ^ 2 / 2 := by
      rw [htSeq_eq, show Var[fun ω ↦ (∑ i ∈ Finset.range (d N), X N i ω) / Real.sqrt (d N); P N] =
        σ N ^ 2 from (Real.sq_sqrt (variance_nonneg _ _)).symm]
      push_cast; field_simp [hσ_pos.ne']
    dsimp only; change _ = charFun ((P N).map fun ω ↦ S N ω / σ N) t - _
    rw [hcf_scale, ← htSeq_eq, hvar_eq]
  have hsum := hdiff0.add (tendsto_const_nhds (x := Complex.exp (-((t : ℂ) ^ 2 / 2))))
  simp only [sub_add_cancel, zero_add] at hsum; exact hsum

/-- **Ekström's (2014) triangular-array CLT (Kolmogorov–Smirnov convergence to `N(0, 1)`)**:
under `IsTriangularMixingArray X d P` and a uniform positive variance lower bound, the
Kolmogorov–Smirnov distance between the normalized partial sum and `gaussianReal 0 1` converges
to `0`. -/
theorem IsTriangularMixingArray.tendsto_kolmogorovSmirnovDist_gaussianReal_one {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {X : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    (hX : IsTriangularMixingArray X d P)
    (hv₀ : ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ᶠ N in atTop,
      v₀ ≤ Var[fun ω ↦ (∑ i ∈ Finset.range (d N), X N i ω) / Real.sqrt (d N); P N]) :
    Tendsto (fun N ↦ kolmogorovSmirnovDist ((P N).map fun ω ↦
        ((∑ i ∈ Finset.range (d N), (X N i ω - ∫ ω', X N i ω' ∂P N)) / Real.sqrt (d N)) /
          Real.sqrt Var[fun ω ↦
            (∑ i ∈ Finset.range (d N), X N i ω) / Real.sqrt (d N); P N])
      (gaussianReal 0 1)) atTop (𝓝 0) :=
  (tendstoInDistribution_gaussianReal_iff_tendsto_kolmogorovSmirnovDist fun N ↦
    (((Finset.measurable_sum _ fun i hi ↦ ((isTriangularMixingArray_iff.mp hX).2.1 N i
      (Finset.mem_range.mp hi)).sub measurable_const).div_const _).div_const _).aemeasurable).mp
    (hX.tendstoInDistribution_div_sqrt_variance hv₀)

private lemma sum_Icc_one_eq_sum_range (m : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 m, f i = ∑ i ∈ Finset.range m, f (i + 1) := by
  rw [show Finset.Icc 1 m = Finset.Ico 1 (1 + m) by ext x; simp; omega,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [add_comm]

/-- 1-indexed `Finset.Icc 1 (d N)` Lévy–Prokhorov formulation of Ekström's (2014) triangular-array
strong-mixing central limit theorem. -/
theorem IsTriangularMixingArray.tendsto_levyProkhorovDist_Icc_gaussianReal {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {X : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    (hX : IsTriangularMixingArray (fun N i ↦ X N (i + 1)) d P) :
    Tendsto (fun N ↦ levyProkhorovDist ((P N).map fun ω ↦
        (∑ i ∈ Finset.Icc 1 (d N), (X N i ω - ∫ ω', X N i ω' ∂P N)) / Real.sqrt (d N))
      (gaussianReal 0 (Var[fun ω ↦
        (∑ i ∈ Finset.Icc 1 (d N), X N i ω) / Real.sqrt (d N); P N]).toNNReal))
      atTop (𝓝 0) := by
  simpa [sum_Icc_one_eq_sum_range] using hX.tendsto_levyProkhorovDist_gaussianReal

/-- 1-indexed `Finset.Icc 1 (d N)` variance-normalized convergence in distribution formulation of
Ekström's (2014) triangular-array strong-mixing central limit theorem. -/
theorem IsTriangularMixingArray.tendstoInDistribution_Icc_div_sqrt_variance {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {X : (N : ℕ) → ℕ → Ω N → ℝ} {d : ℕ → ℕ}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    (hX : IsTriangularMixingArray (fun N i ↦ X N (i + 1)) d P)
    (hv₀ : ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ᶠ N in atTop,
      v₀ ≤ Var[fun ω ↦ (∑ i ∈ Finset.Icc 1 (d N), X N i ω) / Real.sqrt (d N); P N]) :
    TendstoInDistribution (fun N ω ↦
        ((∑ i ∈ Finset.Icc 1 (d N), (X N i ω - ∫ ω', X N i ω' ∂P N)) / Real.sqrt (d N)) /
          Real.sqrt Var[fun ω ↦
            (∑ i ∈ Finset.Icc 1 (d N), X N i ω) / Real.sqrt (d N); P N])
      atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
  simp only [sum_Icc_one_eq_sum_range] at hv₀ ⊢
  exact hX.tendstoInDistribution_div_sqrt_variance hv₀

end MainTheorems

section Witnesses

open TauCeti.Probability

private lemma l3_moment_le_one_of_ae_abs_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f (ENNReal.ofReal 3) μ)
    (hm : ∫ ω, f ω ∂μ = 0) (hbdd : ∀ᵐ ω ∂μ, |f ω| ≤ 1) :
    ∫ ω, |f ω - ∫ ω', f ω' ∂μ| ^ (3 : ℝ) ∂μ ≤ 1 := by
  simp_rw [hm, sub_zero]; rw [show (3 : ℝ) = (ENNReal.ofReal 3).toReal by simp]
  exact (integral_mono_ae (hf.integrable_norm_rpow (by simp) (by simp)) (integrable_const 1)
    (hbdd.mono fun _ hω ↦ (Real.rpow_le_rpow (abs_nonneg _) hω (by positivity)).trans_eq
      (Real.one_rpow _))).trans_eq (by rw [integral_const, probReal_univ, smul_eq_mul, mul_one])

/-- **Positive `[Nontrivial]` witness for Ekström's triangular-array mixing CLT**:
on `ℕ → ℝ` with infinite Rademacher product measure, `X N i ω = ω i` with `d N = N + 1` satisfies
`IsTriangularMixingArray`, has variance `1` per row, and converges in distribution to `N(0, 1)`. -/
theorem exists_nontrivial_triangularMixing_clt_witness :
    ∃ (Ω : ℕ → Type) (_ : ∀ N, MeasurableSpace (Ω N)) (_ : ∀ N, Nontrivial (Ω N))
      (P : (N : ℕ) → Measure (Ω N)) (_ : ∀ N, IsProbabilityMeasure (P N))
      (X : (N : ℕ) → ℕ → Ω N → ℝ) (d : ℕ → ℕ),
      IsTriangularMixingArray X d P ∧
      (∀ N, ∀ i < d N, ∫ ω, X N i ω ∂P N = 0) ∧
      (∀ N, Var[fun ω ↦ (∑ i ∈ Finset.range (d N), X N i ω) / Real.sqrt (d N); P N] = 1) ∧
      TendstoInDistribution (fun N ω ↦
          (∑ i ∈ Finset.range (d N), (X N i ω - ∫ ω', X N i ω' ∂P N)) / Real.sqrt (d N))
        atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
  let Q : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure
  let X : (N : ℕ) → ℕ → (ℕ → ℝ) → ℝ := fun _ n ω ↦ ω n
  let d : ℕ → ℕ := fun N ↦ N + 1; let P : (N : ℕ) → Measure (ℕ → ℝ) := fun _ ↦ Q
  have hX_meas : ∀ n, Measurable (X 0 n) := measurable_pi_apply
  have hX_indep : iIndepFun (X 0) Q := iIndepFun_infinitePi
    (P := fun _ : ℕ ↦ rademacherMeasure) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hX_law : ∀ n, Measure.map (X 0 n) Q = rademacherMeasure :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ rademacherMeasure)
  have hid : ∀ n, IdentDistrib (X 0 n) id Q rademacherMeasure := fun n ↦
    ⟨(hX_meas n).aemeasurable, measurable_id.aemeasurable, (hX_law n).trans Measure.map_id.symm⟩
  have hmean : ∀ N i, ∫ ω, X N i ω ∂P N = 0 := fun _ i ↦
    (hid i).integral_eq.trans integral_id_rademacherMeasure
  have hbdd : ∀ N i, ∀ᵐ ω ∂P N, |X N i ω| ≤ 1 := fun _ i ↦
    (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hX_law i)).mono fun _ hω ↦ by
      rcases hω with h1 | h1 <;> simp [X, h1]
  have hLp : ∀ N i, MemLp (X N i) (ENNReal.ofReal 3) (P N) := fun N i ↦ MemLp.of_bound
    (hX_meas i).aestronglyMeasurable 1 ((hbdd N i).mono fun _ h ↦ by simpa [Real.norm_eq_abs])
  have hmom : ∀ N i, ∫ ω, |X N i ω - ∫ ω', X N i ω' ∂P N| ^ (3 : ℝ) ∂P N ≤ 1 := fun N i ↦
    l3_moment_le_one_of_ae_abs_le_one (hLp N i) (hmean N i) (hbdd N i)
  have hα0 : ∀ N k, 1 ≤ k → triangularAlphaMixing X d P N k = 0 := fun N k hk ↦
    triangularAlphaMixing_eq_zero_of_iIndepFun N (fun i _ ↦ hX_meas i)
      (iIndepFun.precomp (g := (Subtype.val : ↥(Finset.range (d N)) → ℕ))
        Subtype.val_injective hX_indep) hk
  have hα_tsum : ∀ N, (Summable fun k : ℕ ↦
        ((k : ℝ) + 1) ^ 2 * (triangularAlphaMixing X d P N k) ^ ((1 : ℝ) / (4 + 1))) ∧
      ∑' k : ℕ, ((k : ℝ) + 1) ^ 2 *
        (triangularAlphaMixing X d P N k) ^ ((1 : ℝ) / (4 + 1)) ≤ 1 := fun N ↦ by
    have hz : ∀ k : ℕ, k ≠ 0 →
        ((k : ℝ) + 1) ^ 2 * (triangularAlphaMixing X d P N k) ^ ((1 : ℝ) / (4 + 1)) = 0 :=
      fun k hk ↦ by rw [hα0 N k (Nat.pos_of_ne_zero hk), Real.zero_rpow (by norm_num), mul_zero]
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun k hk ↦ hz k (by simpa using hk), ?_⟩
    rw [tsum_eq_single 0 fun k hk ↦ hz k hk, Nat.cast_zero, zero_add, one_pow, one_mul]
    exact (Real.rpow_le_rpow (triangularAlphaMixing_nonneg _ _ _ _ _)
      ((triangularAlphaMixing_le_natProcessAlphaMixing X d P N 0).trans
        (natProcessAlphaMixing_le_quarter hX_meas 0)) (by norm_num)).trans
      (Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num))
  have hX_mix : IsTriangularMixingArray X d P := isTriangularMixingArray_iff.mpr
    ⟨tendsto_add_atTop_nat 1, fun _ i _ ↦ hX_meas i, 1, 1, 1, zero_lt_one,
      fun N i _ ↦ by simpa [show (2 : ℝ) + 1 = 3 by norm_num] using hLp N i,
      fun N i _ ↦ by simpa [show (2 : ℝ) + 1 = 3 by norm_num] using hmom N i,
      fun N ↦ (hα_tsum N).1, fun N ↦ (hα_tsum N).2⟩
  have hvar : ∀ N,
      Var[fun ω ↦ (∑ i ∈ Finset.range (d N), X N i ω) / Real.sqrt (d N); P N] = 1 := fun N ↦ by
    have hd0 : (0 : ℝ) < d N := Nat.cast_pos.mpr (Nat.succ_pos N)
    have hvi : ∀ i, Var[X N i; P N] = 1 := fun i ↦
      (hid i).variance_eq.trans variance_id_rademacherMeasure
    have h2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal 3 :=
      (ENNReal.ofReal_ofNat (n := 2)).symm ▸ ENNReal.ofReal_le_ofReal (by norm_num)
    rw [show (fun ω ↦ (∑ i ∈ Finset.range (d N), X N i ω) / Real.sqrt (d N)) =
        fun ω ↦ (Real.sqrt (d N))⁻¹ * (∑ i ∈ Finset.range (d N), X N i) ω by
          ext ω; simp [div_eq_inv_mul],
      variance_const_mul, inv_pow, Real.sq_sqrt hd0.le, IndepFun.variance_sum
        (fun i _ ↦ (hLp N i).mono_exponent h2) (fun i _ j _ hij ↦ hX_indep.indepFun hij)]
    simp [hvi]
  exact ⟨fun _ ↦ ℕ → ℝ, fun _ ↦ inferInstance, fun _ ↦ inferInstance, P, fun _ ↦ inferInstance,
    X, d, hX_mix, fun N i _ ↦ hmean N i, hvar,
    hX_mix.tendstoInDistribution_of_tendsto_variance (by simp [hvar])⟩

/-- **Sharpness `[Nontrivial]` witness refuting Ekström's CLT without mixing decay**:
on `ℝ` with `rademacherMeasure`, the repeated array `X N i ω = ω` satisfies `d N → ∞`,
uniform `L^3` moment `≤ 1`, and `Var[S_N] = d N ≥ 1`, yet the studentized sum equals `ω` and
fails to converge in distribution to `gaussianReal 0 1`. -/
theorem exists_nontrivial_triangular_not_mixing_clt :
    ∃ (Ω : ℕ → Type) (_ : ∀ N, MeasurableSpace (Ω N)) (_ : ∀ N, Nontrivial (Ω N))
      (P : (N : ℕ) → Measure (Ω N)) (_ : ∀ N, IsProbabilityMeasure (P N))
      (X : (N : ℕ) → ℕ → Ω N → ℝ) (d : ℕ → ℕ),
      Tendsto d atTop atTop ∧
      (∀ N, ∀ i < d N, Measurable (X N i)) ∧
      (∀ N, ∀ i < d N, MemLp (X N i) (ENNReal.ofReal 3) (P N)) ∧
      (∀ N, ∀ i < d N, ∫ ω, |X N i ω - ∫ ω', X N i ω' ∂P N| ^ (3 : ℝ) ∂P N ≤ 1) ∧
      (∀ N, 1 ≤ Var[fun ω ↦ (∑ i ∈ Finset.range (d N), X N i ω) / Real.sqrt (d N); P N]) ∧
      ¬ TendstoInDistribution (fun N ω ↦
          ((∑ i ∈ Finset.range (d N), (X N i ω - ∫ ω', X N i ω' ∂P N)) / Real.sqrt (d N)) /
            Real.sqrt Var[fun ω ↦
              (∑ i ∈ Finset.range (d N), X N i ω) / Real.sqrt (d N); P N])
        atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
  let X : (N : ℕ) → ℕ → ℝ → ℝ := fun _ _ ω ↦ ω
  let d : ℕ → ℕ := fun N ↦ N + 1; let P : (N : ℕ) → Measure ℝ := fun _ ↦ rademacherMeasure
  have hae : ∀ᵐ ω ∂rademacherMeasure, |ω| ≤ 1 :=
    (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id).mono fun ω hω ↦ by
      rcases hω with rfl | rfl <;> simp
  have hLp : ∀ N i, MemLp (X N i) (ENNReal.ofReal 3) (P N) := fun _ _ ↦
    MemLp.of_bound aestronglyMeasurable_id 1 (hae.mono fun _ hω ↦ by simpa [Real.norm_eq_abs])
  have hmom : ∀ N i, ∫ ω, |X N i ω - ∫ ω', X N i ω' ∂P N| ^ (3 : ℝ) ∂P N ≤ 1 := fun N i ↦
    l3_moment_le_one_of_ae_abs_le_one (hLp N i) integral_id_rademacherMeasure hae
  have hvar : ∀ N, Var[fun ω ↦ (∑ i ∈ Finset.range (d N), X N i ω) / Real.sqrt (d N); P N] =
      (d N : ℝ) := fun N ↦ by
    have hd0 : (0 : ℝ) < d N := Nat.cast_pos.mpr (Nat.succ_pos N)
    rw [show (fun ω ↦ (∑ i ∈ Finset.range (d N), X N i ω) / Real.sqrt (d N)) =
        fun ω ↦ Real.sqrt (d N) * ω by
          ext ω; simp [X, nsmul_eq_mul, mul_div_right_comm, Real.div_sqrt],
      variance_const_mul, show (fun ω : ℝ ↦ ω) = id from rfl]
    simp [P, variance_id_rademacherMeasure, Real.sq_sqrt hd0.le]
  refine ⟨fun _ ↦ ℝ, fun _ ↦ inferInstance, fun _ ↦ inferInstance, P, fun _ ↦ inferInstance,
    X, d, tendsto_add_atTop_nat 1, fun _ _ _ ↦ measurable_id,
    fun N i _ ↦ hLp N i, fun N i _ ↦ hmom N i,
    fun N ↦ by rw [hvar N]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le N), fun hclt ↦ ?_⟩
  have hfn : ∀ N, (fun ω : ℝ ↦ ((∑ i ∈ Finset.range (d N),
        (X N i ω - ∫ ω', X N i ω' ∂P N)) / Real.sqrt (d N)) / Real.sqrt Var[fun ω ↦
        (∑ i ∈ Finset.range (d N), X N i ω) / Real.sqrt (d N); P N]) = id := fun N ↦ by
    ext ω; have hd0 : (0 : ℝ) < d N := Nat.cast_pos.mpr (Nat.succ_pos N)
    simp_rw [X, P, integral_id_rademacherMeasure, sub_zero, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, show Var[fun ω : ℝ ↦ (d N * ω) / Real.sqrt (d N); rademacherMeasure] =
        (d N : ℝ) from by simpa [X, P] using hvar N]
    rw [div_div, Real.mul_self_sqrt hd0.le, mul_div_cancel_left₀ _ hd0.ne', id_eq]
  have hchar := hclt.tendsto_charFun Real.pi; dsimp only [P] at hchar
  rw [show (fun n ↦ charFun (Measure.map _ rademacherMeasure) Real.pi) = fun _ ↦ (-1 : ℂ) from
      funext fun N ↦ by
        rw [hfn N, Measure.map_id, charFun_rademacherMeasure, Real.cos_pi]; norm_cast,
    Measure.map_id, charFun_gaussianReal_zero_mean] at hchar
  have hlim := tendsto_nhds_unique hchar tendsto_const_nhds
  rw [show Complex.exp (-((Real.pi : ℂ) ^ 2 * ((1 : ℝ≥0) : ℂ) / 2)) =
      ((Real.exp (-(Real.pi ^ 2 / 2)) : ℝ) : ℂ) by rw [Complex.ofReal_exp]; push_cast; simp] at hlim
  have hre := congrArg Complex.re hlim
  simp only [Complex.neg_re, Complex.one_re, Complex.ofReal_re] at hre
  linarith [Real.exp_pos (-(Real.pi ^ 2 / 2))]

end Witnesses

end ProbabilityTheory
