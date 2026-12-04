/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Nonparametric.BromwichDecompounding.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic

import PaperLib.Statistics.Nonparametric.BromwichDecompounding.BranchBounds
import PaperLib.Statistics.Nonparametric.BromwichDecompounding.Concentration

/-!
# Bromwich Decompounding: $L^1$ Convergence Rates

This module proves, under standard Lean axioms, the unconditional $O(m^{-1/2} \log(m + 1))$
mean absolute error convergence rate (Den Boer and Mandjes, 2017, Theorem 3) for both the
fixed-rate truncated Bromwich decompounding estimator `Statistics.bromwichDecompoundEst` and its
data-driven counterpart `Statistics.dataDrivenBromwichDecompoundEst` using
$\widehat{\lambda}_m = -\log \widehat{p}_0$. The theorems hold when the jump-size distribution
$\nu$ is supported on $(0, \infty)$ with a $C^1([0, \infty))$ cumulative distribution function
twice differentiable at the evaluation point $w > 0$ and the abscissa satisfies
$\lambda \int \mathrm{e}^{-c t}\,\mathrm{d}\nu(t) < \pi$ (or for all sufficiently large
$c \ge c_0$), without requiring finite second moments of $\nu$.

## Main results

- `Statistics.bromwichDecompounding_pi_rate`, `Statistics.bromwichDecompounding_rate`,
  `Statistics.exists_bromwichDecompounding_rate`: $O(m^{-1/2} \log(m + 1))$ $L^1$ convergence
  rates for the fixed-rate Bromwich decompounding estimator on product measures and arbitrary
  i.i.d. compound Poisson sequences.
- `Statistics.dataDrivenBromwichDecompounding_pi_rate`,
  `Statistics.dataDrivenBromwichDecompounding_rate`,
  `Statistics.exists_dataDrivenBromwichDecompounding_rate`: $O(m^{-1/2} \log(m + 1))$ $L^1$
  convergence rates for the data-driven estimator plugging in $-\log \widehat{p}_0(x, m)$.

## References

- Arnoud V. den Boer and Michel Mandjes, *Convergence rates of Laplace-transform based
  estimators*, Bernoulli **23** (2017), no. 4B, 3440--3463, `doi:10.3150/16-BEJ818`
  (`arXiv:1409.7187`), Theorem 3.
- Boris Buchmann and Rudolf Grübel, *Decompounding: an estimation problem for Poisson random
  sums*, The Annals of Statistics **31** (2003), no. 4, 1054--1074, `doi:10.1214/aos/1059655905`.
-/

public section

namespace Statistics

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Interval NNReal ENNReal Nat

private lemma measurable_pZero_fin (m : ℕ) :
    Measurable fun y : Fin m → ℝ ↦
      LaplaceTransform.pZero (fun j ↦ if h : j < m then y ⟨j, h⟩ else 0) m := by
  have heq : (fun y : Fin m → ℝ ↦
      LaplaceTransform.pZero (fun j ↦ if h : j < m then y ⟨j, h⟩ else 0) m) =
      fun y : Fin m → ℝ ↦
        (∑ j : Fin m, if y j = 0 then (1 : ℝ) else 0) / (m : ℝ) := by
    ext y
    rw [LaplaceTransform.pZero_def, Finset.card_filter, Nat.cast_sum]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [j.isLt]
  rw [heq]
  refine (Finset.measurable_fun_sum Finset.univ fun j _ ↦ ?_).div_const _
  exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply j) measurable_const)
    measurable_const measurable_const

private lemma measurable_expSampleSum_fin (m : ℕ) (c u : ℝ) :
    Measurable fun y : Fin m → ℝ ↦
      LaplaceTransform.expSampleSum (fun j ↦ if h : j < m then y ⟨j, h⟩ else 0) m
        ((c : ℂ) + (u : ℂ) * Complex.I) := by
  have heq : (fun y : Fin m → ℝ ↦
      LaplaceTransform.expSampleSum (fun j ↦ if h : j < m then y ⟨j, h⟩ else 0) m
        ((c : ℂ) + (u : ℂ) * Complex.I)) =
      fun y : Fin m → ℝ ↦ (1 / (m : ℂ)) * ∑ j : Fin m,
        Complex.exp (-((c : ℂ) + (u : ℂ) * Complex.I) * (y j : ℂ)) := by
    ext y
    rw [LaplaceTransform.expSampleSum_def, ← Fin.sum_univ_eq_sum_range]
    simp
  rw [heq]
  exact measurable_const.mul (Finset.measurable_fun_sum _ fun j _ ↦
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply j))))

private lemma ae_nonneg_extY_pi {lam : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0) (m : ℕ) :
    ∀ᵐ y ∂(Measure.pi fun _ : Fin m ↦
        TauCeti.Probability.compoundPoissonMeasure lam.toNNReal ν),
      ∀ j < m, 0 ≤ (if h : j < m then y ⟨j, h⟩ else 0) := by
  have hμ₀_nn : ∀ᵐ t ∂(TauCeti.Probability.compoundPoissonMeasure lam.toNNReal ν), 0 ≤ t :=
    ae_nonneg_compoundPoisson hν0 lam.toNNReal
  have hae_fin : ∀ᵐ y ∂(Measure.pi fun _ : Fin m ↦
      TauCeti.Probability.compoundPoissonMeasure lam.toNNReal ν), ∀ j : Fin m, 0 ≤ y j := by
    rw [ae_all_iff]
    exact fun j ↦ (measurePreserving_eval _ j).quasiMeasurePreserving.ae hμ₀_nn
  filter_upwards [hae_fin] with y hy j hj
  simp [hj, hy ⟨j, hj⟩]

private lemma continuous_laplaceMeasure {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0) {c : ℝ} (hc : 0 ≤ c) :
    Continuous fun y : ℝ ↦
      ∫ t : ℝ, Complex.exp (-((c : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) ∂ν := by
  have hν_nn : ∀ᵐ t ∂ν, 0 ≤ t := by
    rw [ae_iff]; convert measure_mono_null Set.Iio_subset_Iic_self hν0 using 2; ext t; simp
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
    (fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop)) ?_ (integrable_const _) ?_
  · intro y
    filter_upwards [hν_nn] with t ht
    rw [Complex.norm_exp, (show (-((c : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)).re = -c * t by
      simp [Complex.mul_re])]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) ht)
  · exact Eventually.of_forall fun t ↦ Continuous.comp Complex.continuous_exp (by fun_prop)

private lemma norm_laplaceMeasure_le_one {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0) {c : ℝ} (hc : 0 ≤ c) (y : ℝ) :
    ‖∫ t : ℝ, Complex.exp (-((c : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) ∂ν‖ ≤ 1 := by
  have hν_nn : ∀ᵐ t ∂ν, 0 ≤ t := by
    rw [ae_iff]; convert measure_mono_null Set.Iio_subset_Iic_self hν0 using 2; ext t; simp
  calc ‖∫ t : ℝ, Complex.exp (-((c : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) ∂ν‖
      ≤ ∫ t : ℝ, ‖Complex.exp (-((c : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ))‖ ∂ν :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂ν := by
        refine integral_mono_ae ?_ (integrable_const _) ?_
        · refine (integrable_const (1 : ℝ)).mono'
            (Continuous.aestronglyMeasurable (by fun_prop)) ?_
          filter_upwards [hν_nn] with t ht
          rw [Real.norm_of_nonneg (norm_nonneg _), Complex.norm_exp,
            (show (-((c : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)).re = -c * t by
              simp [Complex.mul_re])]
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) ht)
        · filter_upwards [hν_nn] with t ht
          rw [Complex.norm_exp, (show (-((c : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)).re = -c * t by
            simp [Complex.mul_re])]
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) ht)
    _ = 1 := by simp

private lemma pZero_le_one_sub_inv_of_lt {x : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hp : LaplaceTransform.pZero x m < 1) :
    LaplaceTransform.pZero x m ≤ 1 - 1 / (m : ℝ) := by
  rw [LaplaceTransform.pZero_def] at hp ⊢
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcard : ((Finset.range m).filter (fun j ↦ x j = 0)).card < m := by
    by_contra hge
    push Not at hge
    have heq : ((Finset.range m).filter (fun j ↦ x j = 0)).card = m :=
      le_antisymm ((Finset.card_filter_le _ _).trans_eq (Finset.card_range m)) hge
    rw [heq, div_self hm_pos.ne'] at hp
    exact lt_irrefl 1 hp
  have hle : (((Finset.range m).filter (fun j ↦ x j = 0)).card : ℝ) ≤ (m : ℝ) - 1 := by
    have : ((Finset.range m).filter (fun j ↦ x j = 0)).card ≤ m - 1 := by omega
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := Nat.cast_pred hm
    exact hcast ▸ (Nat.cast_le.mpr this)
  calc (((Finset.range m).filter (fun j ↦ x j = 0)).card : ℝ) / (m : ℝ)
      ≤ ((m : ℝ) - 1) / (m : ℝ) := div_le_div_of_nonneg_right hle hm_pos.le
    _ = 1 - 1 / (m : ℝ) := by field_simp [hm_pos.ne']

private lemma inv_le_neg_log_pZero {x : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hp_pos : 0 < LaplaceTransform.pZero x m) (hp_lt : LaplaceTransform.pZero x m < 1) :
    1 / (m : ℝ) ≤ -Real.log (LaplaceTransform.pZero x m) := by
  have h1 := Real.log_le_sub_one_of_pos hp_pos
  have h2 := pZero_le_one_sub_inv_of_lt hm hp_lt
  linarith

private lemma pow_six_mul_exp_neg_le {c_min x : ℝ} (hc_min : 0 < c_min) (hx : 0 ≤ x) :
    x ^ 6 * Real.exp (-c_min * x) ≤ (6 / c_min) ^ 6 := by
  have h1 : (c_min * x / 6) ^ 6 ≤ Real.exp (c_min * x) := by
    have h0 := Real.add_one_le_exp (c_min * x / 6)
    have hlin : c_min * x / 6 ≤ Real.exp (c_min * x / 6) := by linarith
    calc (c_min * x / 6) ^ 6 ≤ (Real.exp (c_min * x / 6)) ^ 6 :=
          pow_le_pow_left₀ (by positivity) hlin 6
      _ = Real.exp (6 * (c_min * x / 6)) := (Real.exp_nat_mul _ 6).symm
      _ = Real.exp (c_min * x) := by ring_nf
  calc x ^ 6 * Real.exp (-c_min * x)
      = (6 / c_min) ^ 6 * (c_min * x / 6) ^ 6 * Real.exp (-c_min * x) := by
        field_simp [hc_min.ne']
    _ ≤ (6 / c_min) ^ 6 * Real.exp (c_min * x) * Real.exp (-c_min * x) := by gcongr
    _ = (6 / c_min) ^ 6 := by
        rw [mul_assoc, ← Real.exp_add, show c_min * x + -c_min * x = 0 by ring,
          Real.exp_zero, mul_one]

private lemma kernel_log_bound_le {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : 1 ≤ m) :
    2 + 2 * Real.log (1 + Real.sqrt m / c) ≤
      ((2 + 2 * Real.log (max 1 (1 / c))) / Real.log 2 + 2) * Real.log ((m : ℝ) + 1) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsqrt_le : Real.sqrt m ≤ m := Real.sqrt_le_iff.mpr ⟨hm_pos.le, by nlinarith⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_m1_ge : Real.log 2 ≤ Real.log ((m : ℝ) + 1) :=
    Real.log_le_log zero_lt_two (by linarith)
  have hK_ker_nn : 0 ≤ 2 + 2 * Real.log (max 1 (1 / c)) := by
    have hnn : 0 ≤ Real.log (max 1 (1 / c)) := Real.log_nonneg (le_max_left 1 (1 / c))
    positivity
  have h1 : 1 + Real.sqrt m / c ≤ max 1 (1 / c) * ((m : ℝ) + 1) := by
    have h_le1 : (1 : ℝ) ≤ max 1 (1 / c) := le_max_left _ _
    have h_lec : 1 / c ≤ max 1 (1 / c) := le_max_right _ _
    calc 1 + Real.sqrt m / c
        = 1 + (1 / c) * Real.sqrt m := by ring
      _ ≤ max 1 (1 / c) * 1 + max 1 (1 / c) * (m : ℝ) := add_le_add (by linarith)
          (mul_le_mul h_lec hsqrt_le (Real.sqrt_nonneg _) (by positivity))
      _ = max 1 (1 / c) * ((m : ℝ) + 1) := by ring
  have h2 :
      Real.log (1 + Real.sqrt m / c) ≤ Real.log (max 1 (1 / c)) + Real.log ((m : ℝ) + 1) := by
    calc Real.log (1 + Real.sqrt m / c)
        ≤ Real.log (max 1 (1 / c) * ((m : ℝ) + 1)) :=
          Real.log_le_log (by positivity) h1
      _ = Real.log (max 1 (1 / c)) + Real.log ((m : ℝ) + 1) :=
          Real.log_mul (by positivity) (by positivity)
  have h3 : 2 + 2 * Real.log (max 1 (1 / c)) ≤
      ((2 + 2 * Real.log (max 1 (1 / c))) / Real.log 2) * Real.log ((m : ℝ) + 1) := by
    calc 2 + 2 * Real.log (max 1 (1 / c))
        = ((2 + 2 * Real.log (max 1 (1 / c))) / Real.log 2) * Real.log 2 := by
          field_simp [hlog2_pos.ne']
      _ ≤ ((2 + 2 * Real.log (max 1 (1 / c))) / Real.log 2) * Real.log ((m : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hlog_m1_ge (by positivity)
  linarith

private lemma integral_good_em_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {E : Set α} (hE : MeasurableSet E) {g F₁ F₂ : α → ℝ}
    {a₀ a₁ a₂ b₁ b₂ B₀ B₁ B₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hg_int : IntegrableOn g E μ) (hF₁_int : IntegrableOn F₁ E μ) (hF₂_int : IntegrableOn F₂ E μ)
    (hpt : ∀ y ∈ E, g y ≤ a₀ + a₁ * F₁ y + a₂ * F₂ y)
    (hm₀ : μ.real E * a₀ ≤ B₀)
    (hI₁ : ∫ y in E, F₁ y ∂μ ≤ b₁) (hm₁ : a₁ * b₁ ≤ B₁)
    (hI₂ : ∫ y in E, F₂ y ∂μ ≤ b₂) (hm₂ : a₂ * b₂ ≤ B₂) :
    ∫ y in E, g y ∂μ ≤ B₀ + B₁ + B₂ := by
  have hrhs : IntegrableOn (fun y ↦ a₀ + a₁ * F₁ y + a₂ * F₂ y) E μ :=
    ((integrableOn_const (hs := measure_ne_top μ _)).add (hF₁_int.const_mul _)).add
      (hF₂_int.const_mul _)
  have hmono := setIntegral_mono_on hg_int hrhs hE hpt
  have hsum1 : ∫ y in E, (a₀ + a₁ * F₁ y) + a₂ * F₂ y ∂μ =
      (∫ y in E, a₀ + a₁ * F₁ y ∂μ) + ∫ y in E, a₂ * F₂ y ∂μ :=
    integral_add ((integrableOn_const (hs := measure_ne_top μ _)).add (hF₁_int.const_mul _))
      (hF₂_int.const_mul _)
  have hsum2 : ∫ y in E, a₀ + a₁ * F₁ y ∂μ =
      (∫ _ in E, a₀ ∂μ) + ∫ y in E, a₁ * F₁ y ∂μ :=
    integral_add (integrableOn_const (hs := measure_ne_top μ _)) (hF₁_int.const_mul _)
  rw [hsum1, hsum2, setIntegral_const, smul_eq_mul, integral_const_mul, integral_const_mul] at hmono
  have h1 : a₁ * ∫ y in E, F₁ y ∂μ ≤ B₁ := (mul_le_mul_of_nonneg_left hI₁ ha₁).trans hm₁
  have h2 : a₂ * ∫ y in E, F₂ y ∂μ ≤ B₂ := (mul_le_mul_of_nonneg_left hI₂ ha₂).trans hm₂
  linarith

private lemma integrable_and_swap_H_le {lam c ε₀ K_log : ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hlam : 0 < lam) (hν0 : ν (Set.Iic 0) = 0) (hc : 0 < c)
    {m : ℕ} (hm : 1 ≤ m)
    (hker_log : 2 + 2 * Real.log (1 + Real.sqrt m / c) ≤ K_log * Real.log ((m : ℝ) + 1))
    (E : Set (Fin m → ℝ)) (hE_meas : MeasurableSet E)
    (hE_bd : ∀ y ∈ E, ∀ u ∈ Set.Icc (-Real.sqrt m) (Real.sqrt m),
      ‖LaplaceTransform.expSampleSum (fun j ↦ if h : j < m then y ⟨j, h⟩ else 0) m
          ((c : ℂ) + (u : ℂ) * Complex.I) -
        Complex.exp (-(lam : ℂ) * (1 - ∫ t : ℝ,
          Complex.exp (-((c : ℂ) + (u : ℂ) * Complex.I) * (t : ℂ)) ∂ν))‖ ≤ ε₀) :
    let μ₀ := TauCeti.Probability.compoundPoissonMeasure lam.toNNReal ν
    let μ_pi := Measure.pi fun _ : Fin m ↦ μ₀
    let extY : (Fin m → ℝ) → ℕ → ℝ := fun y j ↦ if h : j < m then y ⟨j, h⟩ else 0
    let phiPop : ℝ → ℂ := fun u ↦ Complex.exp (-(lam : ℂ) *
      (1 - ∫ t : ℝ, Complex.exp (-((c : ℂ) + (u : ℂ) * Complex.I) * (t : ℂ)) ∂ν))
    let H : (Fin m → ℝ) × ℝ → ℝ := fun p ↦
      (Real.sqrt (c ^ 2 + p.2 ^ 2))⁻¹ *
        ‖LaplaceTransform.expSampleSum (extY p.1) m ((c : ℂ) + (p.2 : ℂ) * Complex.I) -
          phiPop p.2‖
    let I_s : Set ℝ := Set.Ioc (-Real.sqrt m) (Real.sqrt m)
    Integrable (fun y : Fin m → ℝ ↦ ∫ u in I_s, H (y, u)) (μ_pi.restrict E) ∧
      ∫ y in E, (∫ u in I_s, H (y, u)) ∂μ_pi ≤
        2 * K_log * Real.log ((m : ℝ) + 1) / Real.sqrt m := by
  intro μ₀ μ_pi extY phiPop H I_s
  have hae_nn : ∀ᵐ y ∂μ_pi, ∀ j < m, 0 ≤ extY y j := ae_nonneg_extY_pi hν0 m
  have hH_int : Integrable H ((μ_pi.restrict E).prod (volume.restrict I_s)) := by
    have : IsFiniteMeasure (μ_pi.restrict E) := ⟨measure_lt_top _ _⟩
    have : IsFiniteMeasure (volume.restrict I_s) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    have hH_cont : Continuous H := by
      have hker : Continuous fun p : (Fin m → ℝ) × ℝ ↦ (Real.sqrt (c ^ 2 + p.2 ^ 2))⁻¹ :=
        Continuous.inv₀ (by fun_prop) fun p ↦
          (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hc) (sq_nonneg p.2))).ne'
      have hsum : Continuous fun p : (Fin m → ℝ) × ℝ ↦
          LaplaceTransform.expSampleSum (extY p.1) m ((c : ℂ) + (p.2 : ℂ) * Complex.I) := by
        have heq : (fun p : (Fin m → ℝ) × ℝ ↦
            LaplaceTransform.expSampleSum (extY p.1) m ((c : ℂ) + (p.2 : ℂ) * Complex.I)) =
            fun p : (Fin m → ℝ) × ℝ ↦ (1 / (m : ℂ)) * ∑ j : Fin m,
              Complex.exp (-((c : ℂ) + (p.2 : ℂ) * Complex.I) * (p.1 j : ℂ)) := by
          ext p
          rw [LaplaceTransform.expSampleSum_def, ← Fin.sum_univ_eq_sum_range]
          simp [extY]
        rw [heq]
        exact continuous_const.mul (continuous_finsetSum _ fun j _ ↦
          Complex.continuous_exp.comp
            (((continuous_const.add (Complex.continuous_ofReal.comp continuous_snd |>.mul
              continuous_const)).neg).mul
              (Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_fst))))
      have hφ_cont : Continuous fun p : (Fin m → ℝ) × ℝ ↦ phiPop p.2 :=
        (Complex.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub (continuous_laplaceMeasure hν0 hc.le)))).comp continuous_snd
      exact hker.mul (hsum.sub hφ_cont).norm
    refine (integrable_const (ε₀ / c)).mono' hH_cont.aestronglyMeasurable ?_
    have hae_fst : ∀ᵐ p : (Fin m → ℝ) × ℝ ∂((μ_pi.restrict E).prod (volume.restrict I_s)),
        p.1 ∈ E ∧ p.2 ∈ I_s := by
      have h1 := Measure.quasiMeasurePreserving_fst (μ := μ_pi.restrict E)
        (ν := volume.restrict I_s) |>.ae (ae_restrict_mem hE_meas)
      have h2 := Measure.quasiMeasurePreserving_snd (μ := μ_pi.restrict E)
        (ν := volume.restrict I_s) |>.ae (ae_restrict_mem measurableSet_Ioc)
      exact h1.and h2
    filter_upwards [hae_fst] with p hp
    have hnorm_sum : ‖LaplaceTransform.expSampleSum (extY p.1) m
          ((c : ℂ) + (p.2 : ℂ) * Complex.I) - phiPop p.2‖ ≤ ε₀ :=
      hE_bd p.1 hp.1 p.2 ⟨hp.2.1.le, hp.2.2⟩
    have hden_ge : c ≤ Real.sqrt (c ^ 2 + p.2 ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg p.2])
    have hinv_le : (Real.sqrt (c ^ 2 + p.2 ^ 2))⁻¹ ≤ c⁻¹ := inv_anti₀ hc hden_ge
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _))]
    calc H p ≤ c⁻¹ * ε₀ := mul_le_mul hinv_le hnorm_sum (norm_nonneg _) (by positivity)
      _ = ε₀ / c := by ring
  refine ⟨hH_int.integral_prod_left, ?_⟩
  have hinner_bd : ∀ u : ℝ,
      ∫ y in E, H (y, u) ∂μ_pi ≤ (Real.sqrt (c ^ 2 + u ^ 2))⁻¹ * (2 / Real.sqrt m) := by
    intro u
    have heq : ∫ y in E, H (y, u) ∂μ_pi =
        (Real.sqrt (c ^ 2 + u ^ 2))⁻¹ *
          ∫ y in E, ‖LaplaceTransform.expSampleSum (extY y) m
            ((c : ℂ) + (u : ℂ) * Complex.I) - phiPop u‖ ∂μ_pi := by
      dsimp [H]; exact integral_const_mul _ _
    have h_full_int : Integrable (fun y : Fin m → ℝ ↦
        ‖LaplaceTransform.expSampleSum (extY y) m
          ((c : ℂ) + (u : ℂ) * Complex.I) - phiPop u‖) μ_pi := by
      have hs := measurable_expSampleSum_fin m c u
      refine (integrable_const 2).mono' (hs.sub measurable_const).norm.aestronglyMeasurable ?_
      filter_upwards [hae_nn] with y hy
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have h1 := LaplaceTransform.norm_expSampleSum_le_one hy
        (by simp [Complex.mul_re, hc.le] : 0 ≤ ((c : ℂ) + (u : ℂ) * Complex.I).re)
      have h2 : ‖phiPop u‖ ≤ 1 := by
        dsimp [phiPop]
        set Iu : ℂ :=
          ∫ t : ℝ, Complex.exp (-((c : ℂ) + (u : ℂ) * Complex.I) * (t : ℂ)) ∂ν
        have hle1 : ‖Iu‖ ≤ 1 := norm_laplaceMeasure_le_one hν0 hc.le u
        have hre1 : Iu.re ≤ 1 := (Complex.re_le_norm _).trans hle1
        rw [Complex.norm_exp,
          (show (-(lam : ℂ) * (1 - Iu)).re = -lam * (1 - Iu.re) by simp [Complex.mul_re])]
        exact Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) (sub_nonneg.mpr hre1))
      exact (norm_sub_le _ _).trans (add_le_add h1 h2 |>.trans_eq (by norm_num))
    have h_set_le : ∫ y in E, ‖LaplaceTransform.expSampleSum (extY y) m
          ((c : ℂ) + (u : ℂ) * Complex.I) - phiPop u‖ ∂μ_pi ≤
        ∫ y : Fin m → ℝ, ‖LaplaceTransform.expSampleSum (extY y) m
          ((c : ℂ) + (u : ℂ) * Complex.I) - phiPop u‖ ∂μ_pi :=
      setIntegral_le_integral h_full_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
    have hL1 : ∫ y : Fin m → ℝ, ‖LaplaceTransform.expSampleSum (extY y) m
          ((c : ℂ) + (u : ℂ) * Complex.I) - phiPop u‖ ∂μ_pi ≤ 2 / Real.sqrt m := by
      dsimp only [extY, phiPop, μ_pi, μ₀]
      exact integral_norm_expSampleSum_sub_le hν0 hlam hc.le hm u
    rw [heq]
    exact mul_le_mul_of_nonneg_left (h_set_le.trans hL1)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hker_int_Is :
      IntegrableOn (fun u : ℝ ↦ (Real.sqrt (c ^ 2 + u ^ 2))⁻¹ * (2 / Real.sqrt m))
        I_s volume := by
    have hcont_inv : Continuous fun u : ℝ ↦ (Real.sqrt (c ^ 2 + u ^ 2))⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun u ↦
        (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hc) (sq_nonneg u))).ne'
    have hint :=
      (hcont_inv.intervalIntegrable (μ := volume) (-Real.sqrt m) (Real.sqrt m)).mul_const
        (2 / Real.sqrt m)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (by linarith [Real.sqrt_nonneg m])).mp hint
  calc ∫ y in E, (∫ u in I_s, H (y, u)) ∂μ_pi
      = ∫ u in I_s, (∫ y in E, H (y, u) ∂μ_pi) := integral_integral_swap hH_int
    _ ≤ ∫ u in I_s, (Real.sqrt (c ^ 2 + u ^ 2))⁻¹ * (2 / Real.sqrt m) :=
        setIntegral_mono_on hH_int.integral_prod_right hker_int_Is
          measurableSet_Ioc fun u _ ↦ hinner_bd u
    _ = (2 / Real.sqrt m) *
          ∫ u in (-Real.sqrt m)..(Real.sqrt m), (Real.sqrt (c ^ 2 + u ^ 2))⁻¹ := by
        rw [← intervalIntegral.integral_of_le (by linarith [Real.sqrt_nonneg m]),
          intervalIntegral.integral_mul_const, mul_comm]
    _ ≤ (2 / Real.sqrt m) * (2 + 2 * Real.log (1 + Real.sqrt m / c)) :=
        mul_le_mul_of_nonneg_left
          (LaplaceTransform.integral_inv_sqrt_add_sq_le hc (Real.sqrt_nonneg m))
          (by positivity)
    _ ≤ (2 / Real.sqrt m) * (K_log * Real.log ((m : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hker_log (by positivity)
    _ = 2 * K_log * Real.log ((m : ℝ) + 1) / Real.sqrt m := by ring

private lemma bromwichDecompounding_pi_rate_aux {lam c w : ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hlam : 0 < lam) (hν0 : ν (Set.Iic 0) = 0)
    (hc : 0 < c) (hc_branch : lam * ∫ t : ℝ, Real.exp (-c * t) ∂ν < Real.pi)
    (hw : 0 < w)
    (hF_contDiff : ContDiffOn ℝ 1 (ProbabilityTheory.cdf ν) (Set.Ici 0))
    (hF_twice : DifferentiableAt ℝ (deriv (ProbabilityTheory.cdf ν)) w)
    (lamEst : (ℕ → ℝ) → ℕ → ℝ)
    {B_lam a_min C_lam_diff : ℝ} (hB_lam : 0 ≤ B_lam) (ha_min : 0 < a_min)
    (hC_lam_diff : 0 ≤ C_lam_diff)
    (h_meas : ∀ m : ℕ, Measurable fun y : Fin m → ℝ ↦
      bromwichDecompoundEst
        (lamEst (fun j ↦ if h : j < m then y ⟨j, h⟩ else 0) m) c
        (fun j ↦ if h : j < m then y ⟨j, h⟩ else 0) m w)
    (h_worst : ∀ m : ℕ, ∀ x : ℕ → ℝ, 1 ≤ m → (∀ j < m, 0 ≤ x j) →
      0 < LaplaceTransform.pZero x m ∧ LaplaceTransform.pZero x m < 1 →
      0 < lamEst x m ∧ 1 / lamEst x m ≤ B_lam * (m : ℝ))
    (h_good : ∀ m : ℕ, ∀ x : ℕ → ℝ, 1 ≤ m →
      |LaplaceTransform.pZero x m - Real.exp (-lam)| ≤
        min (Real.exp (-lam) / 2) ((1 - Real.exp (-lam)) / 2) →
      a_min ≤ lamEst x m ∧
        |1 - lam / lamEst x m| ≤ C_lam_diff * |LaplaceTransform.pZero x m - Real.exp (-lam)|) :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m →
      ∫ y : Fin m → ℝ,
        |bromwichDecompoundEst
            (lamEst (fun j ↦ if h : j < m then y ⟨j, h⟩ else 0) m) c
            (fun j ↦ if h : j < m then y ⟨j, h⟩ else 0) m w -
          ProbabilityTheory.cdf ν w|
        ∂(Measure.pi fun _ : Fin m ↦
          TauCeti.Probability.compoundPoissonMeasure lam.toNNReal ν) ≤
        C * Real.log ((m : ℝ) + 1) / Real.sqrt (m : ℝ) := by
  let μ₀ := TauCeti.Probability.compoundPoissonMeasure lam.toNNReal ν
  -- Step 1: Set up truncation, worst-case, grid-covering, and tail-decay constants.
  obtain ⟨C_tr, hC_tr_nn, h_tr⟩ := LaplaceTransform.abs_truncatedBromwich_sub_le hc hw
    (fun t _ ↦ ProbabilityTheory.cdf_nonneg ν t) (fun t _ ↦ ProbabilityTheory.cdf_le_one ν t)
    ((ProbabilityTheory.monotone_cdf ν).monotoneOn _) hF_contDiff hF_twice
  obtain ⟨C_bad, hC_bad_pos, h_bad⟩ :=
    abs_bromwichDecompoundEst_sub_cdf_le (ν := ν) hc hB_lam (w := w)
  let θ₀ : ℝ := lam * ∫ t : ℝ, Real.exp (-c * t) ∂ν
  let ε₀ : ℝ := (1 / 4) * min 1 (Real.pi - θ₀) * Real.exp (-2 * lam)
  have hε₀_pos : 0 < ε₀ := by
    have : 0 < Real.pi - θ₀ := sub_pos.mpr hc_branch
    dsimp [ε₀]; positivity
  let δ_lam : ℝ := min (Real.exp (-lam) / 2) ((1 - Real.exp (-lam)) / 2)
  have hδ_pos : 0 < δ_lam := by
    have h1 : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
    dsimp [δ_lam]; positivity
  let L : ℝ := (1 + lam) / c
  let h_step : ℝ := ε₀ / (2 * L)
  let c_min : ℝ := min (2 * δ_lam ^ 2) (ε₀ ^ 2 / 32)
  have hc_min_pos : 0 < c_min := by dsimp [c_min]; positivity
  let K_ker : ℝ := 2 + 2 * Real.log (max 1 (1 / c))
  let K_log : ℝ := K_ker / Real.log 2 + 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let K₁ : ℝ := Real.exp (c * w) / (2 * Real.pi)
  let K₂ : ℝ := (3 / 2) * Real.exp (2 * lam) / a_min
  let C_good : ℝ := C_tr / Real.log 2 + K₁ * (2 * C_lam_diff + 2 * K₂) * K_log
  let C_prob : ℝ := 2 + 4 * (4 * L / ε₀ + 2)
  let C_tail : ℝ := C_bad * C_prob * (6 / c_min) ^ 6 / Real.log 2
  let C : ℝ := max (1 / Real.log 2) (C_good + C_tail)
  refine ⟨C, by dsimp [C]; positivity, fun m hm ↦ ?_⟩
  let μ_pi := Measure.pi fun _ : Fin m ↦ μ₀
  let extY : (Fin m → ℝ) → ℕ → ℝ := fun y j ↦ if h : j < m then y ⟨j, h⟩ else 0
  let g : (Fin m → ℝ) → ℝ := fun y ↦
    |bromwichDecompoundEst (lamEst (extY y) m) c (extY y) m w - ProbabilityTheory.cdf ν w|
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsqrt_le : Real.sqrt m ≤ m := Real.sqrt_le_iff.mpr ⟨hm_pos.le, by nlinarith⟩
  have hlog_m1_ge : Real.log 2 ≤ Real.log ((m : ℝ) + 1) :=
    Real.log_le_log zero_lt_two (by linarith)
  have hlog_m1_pos : 0 < Real.log ((m : ℝ) + 1) := hlog2_pos.trans_le hlog_m1_ge
  have hker_log : 2 + 2 * Real.log (1 + Real.sqrt m / c) ≤ K_log * Real.log ((m : ℝ) + 1) :=
    kernel_log_bound_le hc hm
  have hg_meas : Measurable g :=
    continuous_abs.measurable.comp ((h_meas m).sub measurable_const)
  have hae_nn : ∀ᵐ y ∂μ_pi, ∀ j < m, 0 ≤ extY y j := ae_nonneg_extY_pi hν0 m
  have hg_ae_bad : ∀ᵐ y ∂μ_pi, g y ≤ C_bad * (m : ℝ) ^ 4 := by
    filter_upwards [hae_nn] with y hy
    exact h_bad hm hy (h_worst m (extY y) hm hy)
  have hg_int : Integrable g μ_pi := by
    refine (integrable_const (C_bad * (m : ℝ) ^ 4)).mono' hg_meas.aestronglyMeasurable ?_
    filter_upwards [hg_ae_bad] with y hy
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact hy
  -- Step 2: Partition the sample space into the good event `E_m` and its tail `E_mᶜ`.
  let N : ℕ := Nat.ceil (2 * Real.sqrt m / h_step) + 1
  let yGrid : Fin N → ℝ := fun k ↦ -Real.sqrt m + (k : ℝ) * h_step
  let phiPop : ℝ → ℂ := fun u ↦ Complex.exp (-(lam : ℂ) *
    (1 - ∫ t : ℝ, Complex.exp (-((c : ℂ) + (u : ℂ) * Complex.I) * (t : ℂ)) ∂ν))
  let E_p : Set (Fin m → ℝ) := {y | |LaplaceTransform.pZero (extY y) m - Real.exp (-lam)| ≤ δ_lam}
  let E_g : Set (Fin m → ℝ) := {y |
    ∀ k : Fin N, ‖LaplaceTransform.expSampleSum (extY y) m
      ((c : ℂ) + (yGrid k : ℂ) * Complex.I) - phiPop (yGrid k)‖ ≤ ε₀ / 2}
  let E_n : Set (Fin m → ℝ) := {y | ∀ j < m, 0 ≤ extY y j}
  let E_m : Set (Fin m → ℝ) := E_n ∩ (E_p ∩ E_g)
  have hEn_meas : MeasurableSet E_n := by
    have heq : E_n = ⋂ j : Fin m, {y : Fin m → ℝ | 0 ≤ y j} := by
      ext y; simp only [E_n, Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h j ↦ by simpa [extY, j.isLt] using h j.1 j.isLt,
        fun h j hj ↦ by simpa [extY, hj] using h ⟨j, hj⟩⟩
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le measurable_const (measurable_pi_apply j)
  have hEp_meas : MeasurableSet E_p :=
    measurableSet_le
      (continuous_abs.measurable.comp ((measurable_pZero_fin m).sub measurable_const))
      measurable_const
  have hEg_meas : MeasurableSet E_g := by
    have heq : E_g = ⋂ k : Fin N, {y : Fin m → ℝ |
        ‖LaplaceTransform.expSampleSum (extY y) m
          ((c : ℂ) + (yGrid k : ℂ) * Complex.I) - phiPop (yGrid k)‖ ≤ ε₀ / 2} := by
      ext y; simp [E_g]
    rw [heq]
    exact MeasurableSet.iInter fun k ↦
      measurableSet_le ((measurable_expSampleSum_fin m c (yGrid k)).sub measurable_const).norm
        measurable_const
  have hEm_meas : MeasurableSet E_m := hEn_meas.inter (hEp_meas.inter hEg_meas)
  have h_split : ∫ y : Fin m → ℝ, g y ∂μ_pi =
      (∫ y in E_m, g y ∂μ_pi) + ∫ y in E_mᶜ, g y ∂μ_pi :=
    (integral_add_compl hEm_meas hg_int).symm
  -- Step 3: Bound the tail probability `μ_pi.real E_mᶜ` and tail integral on `E_mᶜ`.
  obtain ⟨hgrid_imp, hgrid_prob⟩ := grid_covering_bad_prob_le hν0 hlam hc hε₀_pos hm
  have hEp_prob : μ_pi.real E_pᶜ ≤ 2 * Real.exp (-2 * δ_lam ^ 2 * (m : ℝ)) := by
    have hsub : E_pᶜ ⊆ {y : Fin m → ℝ |
        δ_lam ≤ |LaplaceTransform.pZero (extY y) m - Real.exp (-lam)|} := by
      intro y hy
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, E_p, not_le] at hy
      exact hy.le
    calc μ_pi.real E_pᶜ
        ≤ μ_pi.real {y : Fin m → ℝ |
            δ_lam ≤ |LaplaceTransform.pZero (extY y) m - Real.exp (-lam)|} :=
          measureReal_mono hsub
      _ ≤ 2 * Real.exp (-2 * (m : ℝ) * δ_lam ^ 2) :=
          prob_abs_pZero_sub_ge_le hν0 hlam hm hδ_pos.le
      _ = 2 * Real.exp (-2 * δ_lam ^ 2 * (m : ℝ)) := by ring_nf
  have hEn_prob : μ_pi.real E_nᶜ = 0 := by
    have hnull : μ_pi E_nᶜ = 0 := by
      rw [show E_nᶜ = {y | ¬ ∀ j < m, 0 ≤ extY y j} from rfl, ← ae_iff]
      exact hae_nn
    simp [Measure.real, hnull]
  have hEm_prob : μ_pi.real E_mᶜ ≤ C_prob * (m : ℝ) * Real.exp (-c_min * (m : ℝ)) := by
    have hdecomp : E_mᶜ = E_nᶜ ∪ (E_pᶜ ∪ E_gᶜ) := by
      dsimp [E_m]; rw [Set.compl_inter, Set.compl_inter]
    have h1 : Real.exp (-2 * δ_lam ^ 2 * (m : ℝ)) ≤ Real.exp (-c_min * (m : ℝ)) :=
      Real.exp_le_exp.mpr (by
        have : c_min ≤ 2 * δ_lam ^ 2 := min_le_left _ _
        nlinarith)
    have h2 : Real.exp (-(ε₀ ^ 2 / 32) * (m : ℝ)) ≤ Real.exp (-c_min * (m : ℝ)) :=
      Real.exp_le_exp.mpr (by
        have : c_min ≤ ε₀ ^ 2 / 32 := min_le_right _ _
        nlinarith)
    have hN_bd : (N : ℝ) ≤ (4 * L / ε₀ + 2) * (m : ℝ) := by
      have hL_pos : 0 < L := by dsimp [L]; positivity
      have hh_pos : 0 < h_step := by dsimp [h_step]; positivity
      have hceil_lt :
          (Nat.ceil (2 * Real.sqrt m / h_step) : ℝ) < 2 * Real.sqrt m / h_step + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (by positivity) hh_pos.le)
      have hN_le : (N : ℝ) ≤ 2 * Real.sqrt m / h_step + 2 := by
        dsimp [N]; push_cast; linarith
      have hdiv_eq : 2 * Real.sqrt m / h_step = (4 * L / ε₀) * Real.sqrt m := by
        dsimp [h_step]; field_simp [hL_pos.ne', hε₀_pos.ne']; ring
      rw [hdiv_eq] at hN_le
      calc (N : ℝ) ≤ (4 * L / ε₀) * Real.sqrt m + 2 := hN_le
        _ ≤ (4 * L / ε₀) * (m : ℝ) + 2 * (m : ℝ) := by
            gcongr; exact le_mul_of_one_le_right zero_le_two hm_ge1
        _ = (4 * L / ε₀ + 2) * (m : ℝ) := by ring
    calc μ_pi.real E_mᶜ
        ≤ μ_pi.real E_nᶜ + (μ_pi.real E_pᶜ + μ_pi.real E_gᶜ) := by
          rw [hdecomp]
          exact (measureReal_union_le _ _).trans
            (add_le_add le_rfl (measureReal_union_le E_pᶜ E_gᶜ))
      _ ≤ 0 + (2 * Real.exp (-c_min * (m : ℝ)) +
            ((4 * L / ε₀ + 2) * (m : ℝ)) * (4 * Real.exp (-c_min * (m : ℝ)))) := by
          gcongr
          · exact hEn_prob.le
          · exact hEp_prob.trans (by gcongr)
          · exact hgrid_prob.trans (mul_le_mul hN_bd (by gcongr) (by positivity) (by positivity))
      _ ≤ 2 * (m : ℝ) * Real.exp (-c_min * (m : ℝ)) +
            4 * (4 * L / ε₀ + 2) * (m : ℝ) * Real.exp (-c_min * (m : ℝ)) := by
          have hexp_nn : 0 ≤ Real.exp (-c_min * (m : ℝ)) := (Real.exp_pos _).le
          have hm1 : 2 * Real.exp (-c_min * (m : ℝ)) ≤
              2 * (m : ℝ) * Real.exp (-c_min * (m : ℝ)) := by
            nlinarith
          linarith
      _ = C_prob * (m : ℝ) * Real.exp (-c_min * (m : ℝ)) := by
          dsimp [C_prob]; ring
  have h_bad_int : ∫ y in E_mᶜ, g y ∂μ_pi ≤ C_tail * Real.log ((m : ℝ) + 1) / Real.sqrt m := by
    have hset_mono : ∫ y in E_mᶜ, g y ∂μ_pi ≤ ∫ _ in E_mᶜ, C_bad * (m : ℝ) ^ 4 ∂μ_pi := by
      refine setIntegral_mono_ae_restrict (hg_int.integrableOn)
        (integrableOn_const (hs := measure_ne_top μ_pi _)) ?_
      filter_upwards [ae_restrict_of_ae hg_ae_bad] with y hy
      exact hy
    rw [setIntegral_const, smul_eq_mul] at hset_mono
    have h_et := pow_six_mul_exp_neg_le hc_min_pos hm_pos.le
    calc ∫ y in E_mᶜ, g y ∂μ_pi
        ≤ μ_pi.real E_mᶜ * (C_bad * (m : ℝ) ^ 4) := hset_mono
      _ ≤ (C_prob * (m : ℝ) * Real.exp (-c_min * (m : ℝ))) * (C_bad * (m : ℝ) ^ 4) := by
          gcongr
      _ = C_bad * C_prob * ((m : ℝ) ^ 6 * Real.exp (-c_min * (m : ℝ))) / (m : ℝ) := by
          field_simp [hm_pos.ne']
      _ ≤ C_bad * C_prob * (6 / c_min) ^ 6 / Real.sqrt m := by
          refine div_le_div₀ (by positivity) (by gcongr) (Real.sqrt_pos.mpr hm_pos) hsqrt_le
      _ ≤ (C_bad * C_prob * (6 / c_min) ^ 6 / Real.log 2) *
            Real.log ((m : ℝ) + 1) / Real.sqrt m := by
          have h1 : C_bad * C_prob * (6 / c_min) ^ 6 ≤
              (C_bad * C_prob * (6 / c_min) ^ 6 / Real.log 2) * Real.log ((m : ℝ) + 1) := by
            calc C_bad * C_prob * (6 / c_min) ^ 6
                = (C_bad * C_prob * (6 / c_min) ^ 6 / Real.log 2) * Real.log 2 := by
                  field_simp [hlog2_pos.ne']
              _ ≤ (C_bad * C_prob * (6 / c_min) ^ 6 / Real.log 2) * Real.log ((m : ℝ) + 1) :=
                  mul_le_mul_of_nonneg_left hlog_m1_ge (by positivity)
          exact div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)
  -- Step 4: Bound the good-event integral on `E_m` via branch stability and Fubini--Tonelli.
  let H : (Fin m → ℝ) × ℝ → ℝ := fun p ↦
    (Real.sqrt (c ^ 2 + p.2 ^ 2))⁻¹ *
      ‖LaplaceTransform.expSampleSum (extY p.1) m ((c : ℂ) + (p.2 : ℂ) * Complex.I) -
        phiPop p.2‖
  let I_s : Set ℝ := Set.Ioc (-Real.sqrt m) (Real.sqrt m)
  obtain ⟨hH_outer_int, h_swap_bd⟩ :=
    integrable_and_swap_H_le hlam hν0 hc hm hker_log E_m hEm_meas
      fun y hy u hu ↦ hgrid_imp y hy.2.2 hy.1 u hu
  have h_good_int : ∫ y in E_m, g y ∂μ_pi ≤ C_good * Real.log ((m : ℝ) + 1) / Real.sqrt m := by
    have hpt_good : ∀ y ∈ E_m, g y ≤
        C_tr / Real.sqrt m +
          K₁ * (2 * C_lam_diff * K_log * Real.log ((m : ℝ) + 1)) *
            |LaplaceTransform.pZero (extY y) m - Real.exp (-lam)| +
          (K₁ * K₂) * ∫ u in I_s, H (y, u) := by
      intro y hy
      obtain ⟨hy_nn, hy_p, hy_g⟩ := hy
      have hy_p' : |LaplaceTransform.pZero (extY y) m - Real.exp (-lam)| ≤
          min (Real.exp (-lam) / 2) ((1 - Real.exp (-lam)) / 2) := hy_p
      have hadm_y : 0 < LaplaceTransform.pZero (extY y) m ∧
          LaplaceTransform.pZero (extY y) m < 1 := by
        have h1 : Real.exp (-lam) / 2 ≤ LaplaceTransform.pZero (extY y) m := by
          have := (abs_le.mp (hy_p'.trans (min_le_left _ _))).1; linarith
        have h2 : LaplaceTransform.pZero (extY y) m ≤ (1 + Real.exp (-lam)) / 2 := by
          have := (abs_le.mp (hy_p'.trans (min_le_right _ _))).2; linarith
        exact ⟨lt_of_lt_of_le (by positivity) h1,
          h2.trans_lt (by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)])⟩
      obtain ⟨hlam_ge, hlam_diff⟩ := h_good m (extY y) hm hy_p
      have hdet := abs_bromwichDecompoundEst_sub_cdf_of_uniform (w := w)
        hν0 hlam hc ha_min hc_branch hadm_y hlam_ge (hgrid_imp y hy_g hy_nn)
      have htr_m := h_tr (Real.sqrt m) (Real.sqrt_pos.mpr hm_pos)
      have hI_eq : ∫ u in (-Real.sqrt m)..(Real.sqrt m), (Real.sqrt (c ^ 2 + u ^ 2))⁻¹ *
          ‖LaplaceTransform.expSampleSum (extY y) m ((c : ℂ) + (u : ℂ) * Complex.I) -
            phiPop u‖ =
          ∫ u in I_s, H (y, u) :=
        intervalIntegral.integral_of_le (by linarith [Real.sqrt_nonneg m])
      rw [hI_eq] at hdet
      have hker_nn : 0 ≤ 2 + 2 * Real.log (1 + Real.sqrt m / c) := by
        have hlog_nn : 0 ≤ Real.log (1 + Real.sqrt m / c) :=
          Real.log_nonneg (by linarith [show 0 ≤ Real.sqrt m / c by positivity])
        linarith
      have h_lam_term : K₁ * (2 * |1 - lam / lamEst (extY y) m| *
            (2 + 2 * Real.log (1 + Real.sqrt m / c))) ≤
          K₁ * (2 * C_lam_diff * K_log * Real.log ((m : ℝ) + 1)) *
            |LaplaceTransform.pZero (extY y) m - Real.exp (-lam)| := by
        have hA : 2 * |1 - lam / lamEst (extY y) m| * (2 + 2 * Real.log (1 + Real.sqrt m / c)) ≤
            2 * (C_lam_diff * |LaplaceTransform.pZero (extY y) m - Real.exp (-lam)|) *
              (K_log * Real.log ((m : ℝ) + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlam_diff zero_le_two) hker_log
            hker_nn (by positivity)
        calc K₁ * (2 * |1 - lam / lamEst (extY y) m| *
              (2 + 2 * Real.log (1 + Real.sqrt m / c)))
            ≤ K₁ * (2 * (C_lam_diff * |LaplaceTransform.pZero (extY y) m - Real.exp (-lam)|) *
                (K_log * Real.log ((m : ℝ) + 1))) := mul_le_mul_of_nonneg_left hA (by positivity)
          _ = K₁ * (2 * C_lam_diff * K_log * Real.log ((m : ℝ) + 1)) *
                |LaplaceTransform.pZero (extY y) m - Real.exp (-lam)| := by ring
      dsimp [g]
      linarith
    have h_pZero_int : Integrable (fun y : Fin m → ℝ ↦
        |LaplaceTransform.pZero (extY y) m - Real.exp (-lam)|) μ_pi := by
      refine (integrable_const 2).mono'
        ((continuous_abs.measurable.comp
          ((measurable_pZero_fin m).sub measurable_const)).aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      have h1 := LaplaceTransform.pZero_nonneg (extY y) m
      have h2 := LaplaceTransform.pZero_le_one (extY y) m
      have h3 : 0 ≤ Real.exp (-lam) := (Real.exp_pos _).le
      have h4 : Real.exp (-lam) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h_pZero_L1 : ∫ y : Fin m → ℝ,
        |LaplaceTransform.pZero (extY y) m - Real.exp (-lam)| ∂μ_pi ≤ 1 / Real.sqrt m :=
      integral_abs_pZero_sub_le hν0 hlam hm
    have h_pZero_Em : ∫ y in E_m,
        |LaplaceTransform.pZero (extY y) m - Real.exp (-lam)| ∂μ_pi ≤ 1 / Real.sqrt m :=
      (setIntegral_le_integral h_pZero_int (Eventually.of_forall fun _ ↦ abs_nonneg _)).trans
        h_pZero_L1
    have h_term1 : μ_pi.real E_m * (C_tr / Real.sqrt m) ≤
        (C_tr / Real.log 2) * Real.log ((m : ℝ) + 1) / Real.sqrt m := by
      have hprob_le : μ_pi.real E_m ≤ 1 := measureReal_le_one
      calc μ_pi.real E_m * (C_tr / Real.sqrt m)
          ≤ 1 * (C_tr / Real.sqrt m) :=
            mul_le_mul_of_nonneg_right hprob_le (by positivity)
        _ = (C_tr / Real.log 2) * Real.log 2 / Real.sqrt m := by
            field_simp [hlog2_pos.ne']
        _ ≤ (C_tr / Real.log 2) * Real.log ((m : ℝ) + 1) / Real.sqrt m := by
            gcongr
    have hK_log_nn : 0 ≤ K_log := by
      have : 0 ≤ Real.log (max 1 (1 / c)) := Real.log_nonneg (le_max_left _ _)
      dsimp [K_log, K_ker]; positivity
    have h_int_bound := integral_good_em_le hEm_meas
      (by positivity : 0 ≤ K₁ * (2 * C_lam_diff * K_log * Real.log ((m : ℝ) + 1)))
      (by positivity : 0 ≤ K₁ * K₂)
      hg_int.integrableOn h_pZero_int.integrableOn hH_outer_int
      hpt_good h_term1 h_pZero_Em le_rfl h_swap_bd le_rfl
    refine h_int_bound.trans_eq ?_
    dsimp [C_good]; ring
  -- Step 5: Combine the good-event and tail bounds.
  calc ∫ y : Fin m → ℝ, g y ∂μ_pi
      = (∫ y in E_m, g y ∂μ_pi) + ∫ y in E_mᶜ, g y ∂μ_pi := h_split
    _ ≤ C_good * Real.log ((m : ℝ) + 1) / Real.sqrt m +
          C_tail * Real.log ((m : ℝ) + 1) / Real.sqrt m := add_le_add h_good_int h_bad_int
    _ = (C_good + C_tail) * Real.log ((m : ℝ) + 1) / Real.sqrt m := by ring
    _ ≤ C * Real.log ((m : ℝ) + 1) / Real.sqrt m := by
        gcongr; exact le_max_right _ _

private lemma neg_log_ratio_sub_one_le {lam p : ℝ} (hlam : 0 < lam)
    (hp : |p - Real.exp (-lam)| ≤ min (Real.exp (-lam) / 2) ((1 - Real.exp (-lam)) / 2)) :
    let a_min : ℝ := -Real.log ((1 + Real.exp (-lam)) / 2)
    a_min ≤ -Real.log p ∧
      |1 - lam / (-Real.log p)| ≤ (2 * Real.exp lam / a_min) * |p - Real.exp (-lam)| := by
  intro a_min
  have h1 : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
  have ha_min : 0 < a_min := by
    have hpos : 0 < (1 + Real.exp (-lam)) / 2 := by positivity
    have hlt1 : (1 + Real.exp (-lam)) / 2 < 1 := by linarith
    dsimp [a_min]; linarith [Real.log_neg hpos hlt1]
  have hp_lo : Real.exp (-lam) / 2 ≤ p := by
    have := (abs_le.mp (hp.trans (min_le_left _ _))).1; linarith
  have hp_hi : p ≤ (1 + Real.exp (-lam)) / 2 := by
    have := (abs_le.mp (hp.trans (min_le_right _ _))).2; linarith
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_lo
  have hlog_ge : a_min ≤ -Real.log p := by
    dsimp [a_min]
    linarith [Real.log_le_log hp_pos hp_hi]
  have hlog_diff : |-Real.log p - lam| ≤ (2 * Real.exp lam) * |p - Real.exp (-lam)| := by
    rw [show -Real.log p - lam = -(Real.log p - Real.log (Real.exp (-lam))) by
      rw [Real.log_exp]; ring, abs_neg]
    rcases le_total (Real.exp (-lam)) p with hle | hge
    · have hsub : 0 ≤ Real.log p - Real.log (Real.exp (-lam)) :=
        sub_nonneg.mpr (Real.log_le_log (Real.exp_pos (-lam)) hle)
      rw [abs_of_nonneg hsub, ← Real.log_div hp_pos.ne' (Real.exp_pos (-lam)).ne']
      have hlog1 := Real.log_le_sub_one_of_pos (div_pos hp_pos (Real.exp_pos (-lam)))
      rw [div_sub_one (Real.exp_pos (-lam)).ne'] at hlog1
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      have h2 : (p - Real.exp (-lam)) / Real.exp (-lam) ≤
          (2 * Real.exp lam) * (p - Real.exp (-lam)) := by
        have hsub_nn : 0 ≤ p - (Real.exp lam)⁻¹ := by
          rw [← Real.exp_neg]; exact sub_nonneg.mpr hle
        rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
        nlinarith [Real.exp_pos lam, hsub_nn]
      exact hlog1.trans h2
    · have hsub : 0 ≤ Real.log (Real.exp (-lam)) - Real.log p :=
        sub_nonneg.mpr (Real.log_le_log hp_pos hge)
      rw [abs_sub_comm, abs_of_nonneg hsub, ← Real.log_div (Real.exp_pos (-lam)).ne' hp_pos.ne']
      have hlog1 := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-lam)) hp_pos)
      rw [div_sub_one hp_pos.ne'] at hlog1
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge)]
      have h2 : (Real.exp (-lam) - p) / p ≤ (2 * Real.exp lam) * (Real.exp (-lam) - p) := by
        calc (Real.exp (-lam) - p) / p
            ≤ (Real.exp (-lam) - p) / (Real.exp (-lam) / 2) :=
              div_le_div_of_nonneg_left (sub_nonneg.mpr hge) (by positivity) hp_lo
          _ = (2 * Real.exp lam) * (Real.exp (-lam) - p) := by
              rw [Real.exp_neg]; field_simp [(Real.exp_pos lam).ne']
      exact hlog1.trans h2
  have hlam_pos_est : 0 < -Real.log p := ha_min.trans_le hlog_ge
  have hlog_ne : Real.log p ≠ 0 := by linarith
  have hratio : |1 - lam / (-Real.log p)| ≤
      (2 * Real.exp lam / a_min) * |p - Real.exp (-lam)| := by
    rw [show 1 - lam / (-Real.log p) = (-Real.log p - lam) / (-Real.log p) by
      field_simp [hlog_ne]; ring, abs_div, abs_of_pos hlam_pos_est]
    calc |-Real.log p - lam| / (-Real.log p)
        ≤ |-Real.log p - lam| / a_min :=
          div_le_div_of_nonneg_left (abs_nonneg _) ha_min hlog_ge
      _ ≤ ((2 * Real.exp lam) * |p - Real.exp (-lam)|) / a_min :=
          div_le_div_of_nonneg_right hlog_diff ha_min.le
      _ = (2 * Real.exp lam / a_min) * |p - Real.exp (-lam)| := by ring
  exact ⟨hlog_ge, hratio⟩

private lemma rate_of_pi_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {lam w : ℝ} {ν : Measure ℝ}
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_law : ∀ j : ℕ, ProbabilityTheory.HasLaw (X j)
      (TauCeti.Probability.compoundPoissonMeasure lam.toNNReal ν) P)
    (est : (ℕ → ℝ) → ℕ → ℝ → ℝ)
    (h_meas : ∀ m : ℕ, Measurable fun y : Fin m → ℝ ↦
      est (fun j ↦ if h : j < m then y ⟨j, h⟩ else 0) m w)
    (h_congr : ∀ {m : ℕ} {x₁ x₂ : ℕ → ℝ}, (∀ j < m, x₁ j = x₂ j) → est x₁ m w = est x₂ m w)
    (h_pi : ∃ C > 0, ∀ m : ℕ, 1 ≤ m →
      ∫ y : Fin m → ℝ,
        |est (fun j ↦ if h : j < m then y ⟨j, h⟩ else 0) m w - ProbabilityTheory.cdf ν w|
        ∂(Measure.pi fun _ : Fin m ↦
          TauCeti.Probability.compoundPoissonMeasure lam.toNNReal ν) ≤
        C * Real.log ((m : ℝ) + 1) / Real.sqrt (m : ℝ)) :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m →
      ∫ ω : Ω, |est (fun j ↦ X j ω) m w - ProbabilityTheory.cdf ν w| ∂P ≤
        C * Real.log ((m : ℝ) + 1) / Real.sqrt (m : ℝ) := by
  obtain ⟨C, hC_pos, hrate⟩ := h_pi
  refine ⟨C, hC_pos, fun m hm ↦ ?_⟩
  let g : (Fin m → ℝ) → ℝ := fun y ↦
    |est (fun j ↦ if h : j < m then y ⟨j, h⟩ else 0) m w - ProbabilityTheory.cdf ν w|
  have hg_meas : Measurable g :=
    continuous_abs.measurable.comp ((h_meas m).sub measurable_const)
  have hlaw_pi : ProbabilityTheory.HasLaw (fun ω (i : Fin m) ↦ X i ω)
      (Measure.pi fun _ : Fin m ↦
        TauCeti.Probability.compoundPoissonMeasure lam.toNNReal ν) P :=
    (hX_indep.precomp Fin.val_injective).hasLaw_pi (fun i ↦ hX_law i)
  have heq : (fun ω : Ω ↦
      |est (fun j ↦ X j ω) m w - ProbabilityTheory.cdf ν w|) =
      g ∘ (fun ω (i : Fin m) ↦ X i ω) := by
    ext ω
    dsimp [g, Function.comp]
    congr 2
    exact h_congr fun j hj ↦ by simp [hj]
  rw [heq, hlaw_pi.integral_comp hg_meas.aestronglyMeasurable]
  exact hrate m hm

private lemma exists_rate_of_forall_branch {lam : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0)
    (P_rate : ℝ → Prop)
    (h_rate : ∀ c > 0, lam * ∫ t : ℝ, Real.exp (-c * t) ∂ν < Real.pi → P_rate c) :
    ∃ c₀ > 0, ∀ c ≥ c₀, P_rate c := by
  have htend : Tendsto (fun c : ℝ ↦ lam * ∫ t : ℝ, Real.exp (-c * t) ∂ν) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (LaplaceTransform.tendsto_integral_exp_neg_mul_atTop hν0)
  obtain ⟨C₀, hC₀⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds Real.pi_pos))
  refine ⟨max C₀ 1, by positivity, fun c hc ↦ ?_⟩
  exact h_rate c (lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hc))
    (hC₀ c ((le_max_left _ _).trans hc))

/-!
## Main Convergence Rate Theorems (Den Boer & Mandjes 2017, Theorem 3)
-/

/-- Fixed-rate Den Boer & Mandjes (2017) Theorem 3 on product probability spaces: the truncated
Bromwich decompounding estimator converges in $L^1$ at rate $O(m^{-1/2} \log(m + 1))$ when the
jump distribution $\nu$ is supported on $(0, \infty)$ with a $C^1([0, \infty))$ cumulative
distribution function twice differentiable at $w > 0$ and the abscissa $c > 0$ satisfies the
branch-cut margin $\lambda \int \mathrm{e}^{-c t}\,\mathrm{d}\nu(t) < \pi$. -/
theorem bromwichDecompounding_pi_rate {lam c w : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hlam : 0 < lam) (hν0 : ν (Set.Iic 0) = 0)
    (hc : 0 < c) (hc_branch : lam * ∫ t : ℝ, Real.exp (-c * t) ∂ν < Real.pi)
    (hw : 0 < w)
    (hF_contDiff : ContDiffOn ℝ 1 (ProbabilityTheory.cdf ν) (Set.Ici 0))
    (hF_twice : DifferentiableAt ℝ (deriv (ProbabilityTheory.cdf ν)) w) :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m →
      ∫ y : Fin m → ℝ,
        |bromwichDecompoundEst lam c (fun j ↦ if h : j < m then y ⟨j, h⟩ else 0) m w -
          ProbabilityTheory.cdf ν w|
        ∂(Measure.pi fun _ : Fin m ↦
          TauCeti.Probability.compoundPoissonMeasure lam.toNNReal ν) ≤
        C * Real.log ((m : ℝ) + 1) / Real.sqrt (m : ℝ) := by
  refine bromwichDecompounding_pi_rate_aux hlam hν0 hc hc_branch hw hF_contDiff hF_twice
    (fun _ _ ↦ lam) (B_lam := 1 / lam) (a_min := lam) (C_lam_diff := 0)
    (by positivity) hlam le_rfl
    (fun m ↦ measurable_bromwichDecompoundEst lam c m w)
    (fun m x hm _ _ ↦ ⟨hlam, le_mul_of_one_le_right (by positivity) (by exact_mod_cast hm)⟩)
    (fun m x _ _ ↦ ⟨le_rfl, by simp [hlam.ne']⟩)

/-- Fixed-rate Den Boer & Mandjes (2017) Theorem 3 for an arbitrary i.i.d. sequence of compound
Poisson random variables `X : ℕ → Ω → ℝ` with rate `lam > 0` and jump law `ν`. -/
theorem bromwichDecompounding_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {lam c w : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hlam : 0 < lam) (hν0 : ν (Set.Iic 0) = 0)
    (hc : 0 < c) (hc_branch : lam * ∫ t : ℝ, Real.exp (-c * t) ∂ν < Real.pi)
    (hw : 0 < w)
    (hF_contDiff : ContDiffOn ℝ 1 (ProbabilityTheory.cdf ν) (Set.Ici 0))
    (hF_twice : DifferentiableAt ℝ (deriv (ProbabilityTheory.cdf ν)) w)
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_law : ∀ j : ℕ, ProbabilityTheory.HasLaw (X j)
      (TauCeti.Probability.compoundPoissonMeasure lam.toNNReal ν) P) :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m →
      ∫ ω : Ω, |bromwichDecompoundEst lam c (fun j ↦ X j ω) m w - ProbabilityTheory.cdf ν w| ∂P ≤
        C * Real.log ((m : ℝ) + 1) / Real.sqrt (m : ℝ) :=
  rate_of_pi_rate hX_indep hX_law (bromwichDecompoundEst lam c)
    (fun m ↦ measurable_bromwichDecompoundEst lam c m w)
    (fun h ↦ bromwichDecompoundEst_congr_lt h)
    (bromwichDecompounding_pi_rate hlam hν0 hc hc_branch hw hF_contDiff hF_twice)

/-- Existence of a threshold abscissa `c₀ > 0` above which the fixed-rate Bromwich decompounding
estimator achieves the $O(m^{-1/2} \log(m + 1))$ $L^1$ convergence rate for every `c ≥ c₀`. -/
theorem exists_bromwichDecompounding_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {lam w : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hlam : 0 < lam) (hν0 : ν (Set.Iic 0) = 0)
    (hw : 0 < w)
    (hF_contDiff : ContDiffOn ℝ 1 (ProbabilityTheory.cdf ν) (Set.Ici 0))
    (hF_twice : DifferentiableAt ℝ (deriv (ProbabilityTheory.cdf ν)) w)
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_law : ∀ j : ℕ, ProbabilityTheory.HasLaw (X j)
      (TauCeti.Probability.compoundPoissonMeasure lam.toNNReal ν) P) :
    ∃ c₀ > 0, ∀ c ≥ c₀, ∃ C > 0, ∀ m : ℕ, 1 ≤ m →
      ∫ ω : Ω, |bromwichDecompoundEst lam c (fun j ↦ X j ω) m w - ProbabilityTheory.cdf ν w| ∂P ≤
        C * Real.log ((m : ℝ) + 1) / Real.sqrt (m : ℝ) :=
  exists_rate_of_forall_branch hν0 _ fun _ hc hc_branch ↦
    bromwichDecompounding_rate hlam hν0 hc hc_branch hw hF_contDiff hF_twice hX_indep hX_law

/-- Data-driven Den Boer & Mandjes (2017) Theorem 3 on product probability spaces: replacing the
unknown Poisson rate $\lambda$ with $\widehat{\lambda}_m = -\log \widehat{p}_0(x, m)$ preserves
the unconditional $O(m^{-1/2} \log(m + 1))$ $L^1$ convergence rate. -/
theorem dataDrivenBromwichDecompounding_pi_rate {lam c w : ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν]
    (hlam : 0 < lam) (hν0 : ν (Set.Iic 0) = 0)
    (hc : 0 < c) (hc_branch : lam * ∫ t : ℝ, Real.exp (-c * t) ∂ν < Real.pi)
    (hw : 0 < w)
    (hF_contDiff : ContDiffOn ℝ 1 (ProbabilityTheory.cdf ν) (Set.Ici 0))
    (hF_twice : DifferentiableAt ℝ (deriv (ProbabilityTheory.cdf ν)) w) :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m →
      ∫ y : Fin m → ℝ,
        |dataDrivenBromwichDecompoundEst c (fun j ↦ if h : j < m then y ⟨j, h⟩ else 0) m w -
          ProbabilityTheory.cdf ν w|
        ∂(Measure.pi fun _ : Fin m ↦
          TauCeti.Probability.compoundPoissonMeasure lam.toNNReal ν) ≤
        C * Real.log ((m : ℝ) + 1) / Real.sqrt (m : ℝ) := by
  let a_min : ℝ := -Real.log ((1 + Real.exp (-lam)) / 2)
  have ha_min : 0 < a_min := by
    have h1 : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
    have hpos : 0 < (1 + Real.exp (-lam)) / 2 := by positivity
    have hlt1 : (1 + Real.exp (-lam)) / 2 < 1 := by linarith
    dsimp [a_min]; linarith [Real.log_neg hpos hlt1]
  have hres := bromwichDecompounding_pi_rate_aux hlam hν0 hc hc_branch hw hF_contDiff hF_twice
    (fun x m ↦ -Real.log (LaplaceTransform.pZero x m))
    (B_lam := 1) (a_min := a_min) (C_lam_diff := 2 * Real.exp lam / a_min)
    zero_le_one ha_min (by positivity)
    (fun m ↦ by
      simpa only [dataDrivenBromwichDecompoundEst_eq_bromwichDecompoundEst] using
        measurable_dataDrivenBromwichDecompoundEst c m w)
    (fun m x hm _ hadm ↦ by
      have hinv := inv_le_neg_log_pZero hm hadm.1 hadm.2
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hlog_pos : 0 < -Real.log (LaplaceTransform.pZero x m) :=
        lt_of_lt_of_le (one_div_pos.mpr hm_pos) hinv
      refine ⟨hlog_pos, ?_⟩
      calc 1 / (-Real.log (LaplaceTransform.pZero x m))
          ≤ 1 / (1 / (m : ℝ)) := one_div_le_one_div_of_le (one_div_pos.mpr hm_pos) hinv
        _ = 1 * (m : ℝ) := by simp)
    (fun _ x _ hp ↦ neg_log_ratio_sub_one_le hlam hp)
  simpa only [dataDrivenBromwichDecompoundEst_eq_bromwichDecompoundEst] using hres

/-- Data-driven Den Boer & Mandjes (2017) Theorem 3 for an arbitrary i.i.d. sequence of compound
Poisson random variables `X : ℕ → Ω → ℝ` with rate `lam > 0` and jump law `ν`. -/
theorem dataDrivenBromwichDecompounding_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {lam c w : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hlam : 0 < lam) (hν0 : ν (Set.Iic 0) = 0)
    (hc : 0 < c) (hc_branch : lam * ∫ t : ℝ, Real.exp (-c * t) ∂ν < Real.pi)
    (hw : 0 < w)
    (hF_contDiff : ContDiffOn ℝ 1 (ProbabilityTheory.cdf ν) (Set.Ici 0))
    (hF_twice : DifferentiableAt ℝ (deriv (ProbabilityTheory.cdf ν)) w)
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_law : ∀ j : ℕ, ProbabilityTheory.HasLaw (X j)
      (TauCeti.Probability.compoundPoissonMeasure lam.toNNReal ν) P) :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m →
      ∫ ω : Ω, |dataDrivenBromwichDecompoundEst c (fun j ↦ X j ω) m w -
          ProbabilityTheory.cdf ν w| ∂P ≤
        C * Real.log ((m : ℝ) + 1) / Real.sqrt (m : ℝ) :=
  rate_of_pi_rate hX_indep hX_law (dataDrivenBromwichDecompoundEst c)
    (fun m ↦ measurable_dataDrivenBromwichDecompoundEst c m w)
    (fun h ↦ dataDrivenBromwichDecompoundEst_congr_lt h)
    (dataDrivenBromwichDecompounding_pi_rate hlam hν0 hc hc_branch hw hF_contDiff hF_twice)

/-- Existence of a threshold abscissa `c₀ > 0` above which the data-driven Bromwich decompounding
estimator achieves the $O(m^{-1/2} \log(m + 1))$ $L^1$ convergence rate for every `c ≥ c₀`. -/
theorem exists_dataDrivenBromwichDecompounding_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {lam w : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hlam : 0 < lam) (hν0 : ν (Set.Iic 0) = 0)
    (hw : 0 < w)
    (hF_contDiff : ContDiffOn ℝ 1 (ProbabilityTheory.cdf ν) (Set.Ici 0))
    (hF_twice : DifferentiableAt ℝ (deriv (ProbabilityTheory.cdf ν)) w)
    (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_law : ∀ j : ℕ, ProbabilityTheory.HasLaw (X j)
      (TauCeti.Probability.compoundPoissonMeasure lam.toNNReal ν) P) :
    ∃ c₀ > 0, ∀ c ≥ c₀, ∃ C > 0, ∀ m : ℕ, 1 ≤ m →
      ∫ ω : Ω, |dataDrivenBromwichDecompoundEst c (fun j ↦ X j ω) m w -
          ProbabilityTheory.cdf ν w| ∂P ≤
        C * Real.log ((m : ℝ) + 1) / Real.sqrt (m : ℝ) :=
  exists_rate_of_forall_branch hν0 _ fun _ hc hc_branch ↦
    dataDrivenBromwichDecompounding_rate hlam hν0 hc hc_branch hw hF_contDiff hF_twice hX_indep
      hX_law

end Statistics
