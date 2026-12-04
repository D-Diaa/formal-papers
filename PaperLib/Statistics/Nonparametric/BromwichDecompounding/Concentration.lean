module

public import PaperLib.Analysis.LaplaceTransform.EmpiricalLaplaceLog
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Probability.Moments.SubGaussian

/-!
# Bromwich Decompounding: Compound Poisson Transforms, Variance Bounds, and Grid Covering

This module proves probabilistic concentration and moment estimates for i.i.d. compound Poisson
samples from `TauCeti.Probability.compoundPoissonMeasure` supported on `[0, ∞)` when the jump
law `ν` satisfies `ν (Set.Iic 0) = 0`. It derives the zero-atom probability `exp (-r)`, the
compound Poisson Laplace--Stieltjes transform, $L^1$ estimation rates for the empirical exponential
sum and empirical zero-atom proportion, Hoeffding tail bounds for `pZero`, and a Lipschitz grid
covering bound on `[-√m, √m]`.

## Main declarations

- `Statistics.ae_nonneg_compoundPoisson`, `Statistics.compoundPoisson_real_singleton_zero`,
  `Statistics.integral_exp_neg_mul_compoundPoisson`: nonnegativity, zero-atom probability, and
  Laplace--Stieltjes transform of `compoundPoissonMeasure`.
- `Statistics.integral_norm_expSampleSum_sub_le`, `Statistics.integral_abs_pZero_sub_le`:
  $O(m^{-1/2})$ $L^1$ concentration bounds for the empirical Laplace--Stieltjes sum and zero-atom
  proportion.
- `Statistics.prob_abs_pZero_sub_ge_le`, `Statistics.grid_covering_bad_prob_le`: Hoeffding tail
  bound for `pZero` and uniform Lipschitz grid covering probability bound on `[-√m, √m]`.
-/

public section

namespace Statistics

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Interval NNReal ENNReal Nat

/-!
## Compound Poisson Support, Zero Atom, and Laplace--Stieltjes Transform
-/

private lemma convolutionPower_Iio_zero_eq_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0) (n : ℕ) : (ν.convolutionPower n) (Set.Iio 0) = 0 := by
  have hν_iio : ν (Set.Iio 0) = 0 := measure_mono_null Set.Iio_subset_Iic_self hν0
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Measure.convolutionPower_succ, Measure.conv,
      Measure.map_apply measurable_add measurableSet_Iio]
    have hnull : ((ν.convolutionPower k).prod ν)
        ((Set.Iio (0 : ℝ) ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iio (0 : ℝ))) = 0 :=
      measure_union_null (by rw [Measure.prod_prod, ih, zero_mul])
        (by rw [Measure.prod_prod, hν_iio, mul_zero])
    refine measure_mono_null (fun p hp ↦ ?_) hnull
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_union, Set.mem_prod, Set.mem_univ,
      and_true, true_and] at hp ⊢
    by_contra hneg
    push Not at hneg
    linarith [hneg.1, hneg.2]

private lemma compoundPoissonMeasure_Iio_zero_eq_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0) (r : ℝ≥0) :
    TauCeti.Probability.compoundPoissonMeasure r ν (Set.Iio 0) = 0 := by
  rw [TauCeti.Probability.compoundPoissonMeasure_apply_eq_tsum]
  simp [convolutionPower_Iio_zero_eq_zero hν0]

/-- The compound Poisson measure `compoundPoissonMeasure r ν` is almost surely nonnegative
whenever `ν (Set.Iic 0) = 0`. -/
theorem ae_nonneg_compoundPoisson {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0) (r : ℝ≥0) :
    ∀ᵐ x ∂(TauCeti.Probability.compoundPoissonMeasure r ν), 0 ≤ x := by
  rw [ae_iff]
  convert compoundPoissonMeasure_Iio_zero_eq_zero hν0 r using 2
  ext x; simp

private lemma convolutionPower_succ_Iic_zero_eq_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0) :
    ∀ n : ℕ, (ν.convolutionPower (n + 1)) (Set.Iic 0) = 0
  | 0 => by simpa [Measure.convolutionPower_one] using hν0
  | n + 1 => by
    have ih := convolutionPower_succ_Iic_zero_eq_zero hν0 n
    rw [Measure.convolutionPower_succ, Measure.conv,
      Measure.map_apply measurable_add measurableSet_Iic]
    have hnull : ((ν.convolutionPower (n + 1)).prod ν)
        ((Set.Iic (0 : ℝ) ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iic (0 : ℝ))) = 0 :=
      measure_union_null (by rw [Measure.prod_prod, ih, zero_mul])
        (by rw [Measure.prod_prod, hν0, mul_zero])
    refine measure_mono_null (fun p hp ↦ ?_) hnull
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_prod, Set.mem_univ,
      and_true, true_and] at hp ⊢
    by_contra hneg
    push Not at hneg
    linarith [hneg.1, hneg.2]

/-- Zero-atom probability for `compoundPoissonMeasure r ν`: when `ν (Set.Iic 0) = 0`, the measure
assigns real mass `Real.exp (-r)` to `{0}`. -/
theorem compoundPoisson_real_singleton_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0) (r : ℝ≥0) :
    (TauCeti.Probability.compoundPoissonMeasure r ν).real {0} = Real.exp (-(r : ℝ)) := by
  rw [TauCeti.Probability.compoundPoissonMeasure_real_singleton, tsum_eq_single 0]
  · simp [Measure.convolutionPower_zero]
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hz : (ν.convolutionPower k ∗ ν) {0} = 0 := by
      rw [← Measure.convolutionPower_succ]
      exact measure_mono_null (Set.singleton_subset_iff.mpr (le_refl 0))
        (convolutionPower_succ_Iic_zero_eq_zero hν0 k)
    simp [Measure.real, hz]

private lemma integrable_exp_neg_mul_of_ae_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) {z : ℂ} (hz : 0 ≤ z.re) :
    Integrable (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ))) μ := by
  refine (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [hμ] with x hx
  rw [Complex.norm_exp, (show (-z * (x : ℂ)).re = -z.re * x by simp [Complex.mul_re])]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hx)

private lemma integral_exp_neg_mul_conv (μ₁ μ₂ : Measure ℝ) [SFinite μ₁] [SFinite μ₂] (z : ℂ) :
    ∫ t : ℝ, Complex.exp (-z * (t : ℂ)) ∂(μ₁ ∗ μ₂) =
      (∫ x : ℝ, Complex.exp (-z * (x : ℂ)) ∂μ₁) *
        (∫ y : ℝ, Complex.exp (-z * (y : ℂ)) ∂μ₂) := by
  rw [Measure.conv, integral_map measurable_add.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  have heq : (fun p : ℝ × ℝ ↦ Complex.exp (-z * ((p.1 + p.2 : ℝ) : ℂ))) =
      fun p : ℝ × ℝ ↦ Complex.exp (-z * (p.1 : ℂ)) * Complex.exp (-z * (p.2 : ℂ)) := by
    ext p; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [heq]
  exact integral_prod_mul (μ := μ₁) (ν := μ₂) (fun x ↦ Complex.exp (-z * (x : ℂ)))
    (fun y ↦ Complex.exp (-z * (y : ℂ)))

private lemma integral_exp_neg_mul_convolutionPower (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (z : ℂ) (n : ℕ) :
    ∫ t : ℝ, Complex.exp (-z * (t : ℂ)) ∂(ν.convolutionPower n) =
      (∫ t : ℝ, Complex.exp (-z * (t : ℂ)) ∂ν) ^ n := by
  induction n with
  | zero => simp [Measure.convolutionPower_zero]
  | succ k ih =>
    rw [Measure.convolutionPower_succ, integral_exp_neg_mul_conv, ih, pow_succ]

/-- Laplace--Stieltjes transform of `compoundPoissonMeasure r ν` on `0 ≤ z.re` when
`ν (Set.Iic 0) = 0`. -/
theorem integral_exp_neg_mul_compoundPoisson {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0) (r : ℝ≥0) {z : ℂ} (hz : 0 ≤ z.re) :
    ∫ x : ℝ, Complex.exp (-z * (x : ℂ)) ∂(TauCeti.Probability.compoundPoissonMeasure r ν) =
      Complex.exp (-(r : ℂ) * (1 - ∫ t : ℝ, Complex.exp (-z * (t : ℂ)) ∂ν)) := by
  have hint : Integrable (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)))
      (TauCeti.Probability.compoundPoissonMeasure r ν) :=
    integrable_exp_neg_mul_of_ae_nonneg (ae_nonneg_compoundPoisson hν0 r) hz
  rw [TauCeti.Probability.compoundPoissonMeasure_eq_sum] at hint ⊢
  rw [integral_sum_measure hint]
  simp_rw [integral_smul_measure, integral_exp_neg_mul_convolutionPower]
  calc ∑' n : ℕ, (ENNReal.ofReal (Real.exp (-r) * (r : ℝ) ^ n / n !)).toReal •
        (∫ t : ℝ, Complex.exp (-z * (t : ℂ)) ∂ν) ^ n
      = ∑' n : ℕ, (Real.exp (-(r : ℝ)) : ℂ) *
          (((r : ℂ) * ∫ t : ℝ, Complex.exp (-z * (t : ℂ)) ∂ν) ^ n / n !) := by
        congr with n
        rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
        push_cast; ring
    _ = (Real.exp (-(r : ℝ)) : ℂ) *
          Complex.exp ((r : ℂ) * ∫ t : ℝ, Complex.exp (-z * (t : ℂ)) ∂ν) := by
        rw [tsum_mul_left,
          (NormedSpace.expSeries_div_hasSum_exp
            ((r : ℂ) * ∫ t : ℝ, Complex.exp (-z * (t : ℂ)) ∂ν)).tsum_eq,
          Complex.exp_eq_exp_ℂ]
    _ = Complex.exp (-(r : ℂ) * (1 - ∫ t : ℝ, Complex.exp (-z * (t : ℂ)) ∂ν)) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        push_cast; ring_nf

/-!
## $L^1$ Variance Bounds, Hoeffding Concentration, and Grid Covering
-/

private lemma norm_laplaceMeasure_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0) {c : ℝ} (hc : 0 ≤ c) (y : ℝ) :
    ‖∫ t : ℝ, Complex.exp (-((c : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) ∂ν‖ ≤
      ∫ t : ℝ, Real.exp (-c * t) ∂ν := by
  have hν_nn : ∀ᵐ t ∂ν, 0 ≤ t := by
    rw [ae_iff]; convert measure_mono_null Set.Iio_subset_Iic_self hν0 using 2; ext t; simp
  have hint_exp : Integrable (fun t : ℝ ↦ Real.exp (-c * t)) ν := by
    refine (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [hν_nn] with t ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) ht)
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_exp (Eventually.of_forall fun t ↦ ?_))
  dsimp only
  rw [Complex.norm_exp, (show (-((c : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)).re = -c * t by
    simp [Complex.mul_re])]

private lemma integral_exp_neg_mul_le_one {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0) {c : ℝ} (hc : 0 ≤ c) :
    ∫ t : ℝ, Real.exp (-c * t) ∂ν ≤ 1 := by
  have hν_nn : ∀ᵐ t ∂ν, 0 ≤ t := by
    rw [ae_iff]; convert measure_mono_null Set.Iio_subset_Iic_self hν0 using 2; ext t; simp
  calc ∫ t : ℝ, Real.exp (-c * t) ∂ν
      ≤ ∫ _ : ℝ, (1 : ℝ) ∂ν := by
        refine integral_mono_ae ?_ (integrable_const _) ?_
        · refine (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
          filter_upwards [hν_nn] with t ht
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) ht)
        · filter_upwards [hν_nn] with t ht
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) ht)
    _ = 1 := by simp

private lemma integral_abs_mean_sub_le {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    {f : ℝ → ℝ} (hf_meas : Measurable f) {B : ℝ} (hB : 0 ≤ B)
    (hf_bd : ∀ᵐ t ∂μ₀, f t ∈ Set.Icc (-B) B) {m : ℕ} (hm : 1 ≤ m) :
    ∫ y : Fin m → ℝ, |(1 / (m : ℝ)) * ∑ j : Fin m, f (y j) - ∫ t : ℝ, f t ∂μ₀|
        ∂(Measure.pi fun _ : Fin m ↦ μ₀) ≤ B / Real.sqrt m := by
  let μ_pi := Measure.pi fun _ : Fin m ↦ μ₀
  let S : (Fin m → ℝ) → ℝ := fun y ↦ (1 / (m : ℝ)) * ∑ j : Fin m, f (y j)
  let c₀ : ℝ := ∫ t : ℝ, f t ∂μ₀
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hf_memLp : MemLp f 2 μ₀ := by
    refine MemLp.of_bound hf_meas.aestronglyMeasurable B ?_
    filter_upwards [hf_bd] with t ht
    rw [Real.norm_eq_abs, abs_le]
    exact ht
  have hS_meas : Measurable S :=
    measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun j _ ↦
      hf_meas.comp (measurable_pi_apply j))
  have hcoord_memLp : ∀ j : Fin m, MemLp (fun y : Fin m → ℝ ↦ f (y j)) 2 μ_pi := fun j ↦
    hf_memLp.comp_measurePreserving (measurePreserving_eval (fun _ : Fin m ↦ μ₀) j)
  have hS_memLp : MemLp S 2 μ_pi := by
    have heq : S = (1 / (m : ℝ)) • fun y : Fin m → ℝ ↦ ∑ j : Fin m, f (y j) := by
      ext y; simp [S]
    rw [heq]
    exact (memLp_finsetSum Finset.univ fun j _ ↦ hcoord_memLp j).const_smul (1 / (m : ℝ))
  have hS_mean : μ_pi[S] = c₀ := by
    have hint_j : ∀ j : Fin m, Integrable (fun y : Fin m → ℝ ↦ f (y j)) μ_pi := fun j ↦
      (hcoord_memLp j).integrable one_le_two
    have hmean_j : ∀ j : Fin m, ∫ y : Fin m → ℝ, f (y j) ∂μ_pi = c₀ := fun j ↦ by
      calc ∫ y : Fin m → ℝ, f (y j) ∂μ_pi
          = ∫ t : ℝ, f t ∂(μ_pi.map (Function.eval j)) :=
            (integral_map (measurable_pi_apply j).aemeasurable hf_meas.aestronglyMeasurable).symm
        _ = c₀ := by rw [(measurePreserving_eval (fun _ : Fin m ↦ μ₀) j).map_eq]
    dsimp [S]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
    simp_rw [hmean_j, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hm_pos.ne']
  have hvar_f : Var[f; μ₀] ≤ B ^ 2 := by
    calc Var[f; μ₀] ≤ ((B - (-B)) / 2) ^ 2 :=
          variance_le_sq_of_bounded hf_bd hf_meas.aemeasurable
      _ = B ^ 2 := by ring
  have hvar_S : Var[S; μ_pi] ≤ B ^ 2 / (m : ℝ) := by
    have hsum_eq : (fun y : Fin m → ℝ ↦ ∑ j : Fin m, f (y j)) =
        ∑ j : Fin m, fun y : Fin m → ℝ ↦ f (y j) := by
      ext y; simp
    calc Var[S; μ_pi]
        = (1 / (m : ℝ)) ^ 2 * Var[∑ j : Fin m, fun y : Fin m → ℝ ↦ f (y j); μ_pi] := by
          dsimp [S]; rw [← hsum_eq, variance_const_mul]
      _ = (1 / (m : ℝ)) ^ 2 * ∑ _j : Fin m, Var[f; μ₀] := by
          rw [variance_sum_pi (fun _ ↦ hf_memLp)]
      _ ≤ (1 / (m : ℝ)) ^ 2 * ((m : ℝ) * B ^ 2) := by
          gcongr
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left hvar_f hm_pos.le
      _ = B ^ 2 / (m : ℝ) := by field_simp [hm_pos.ne']
  have hZ_memLp : MemLp (fun y : Fin m → ℝ ↦ |S y - c₀|) 2 μ_pi :=
    (hS_memLp.sub (memLp_const c₀)).abs
  have hcs : (∫ y : Fin m → ℝ, |S y - c₀| ∂μ_pi) ^ 2 ≤ Var[S; μ_pi] := by
    have hvar_nonneg : 0 ≤ Var[fun y : Fin m → ℝ ↦ |S y - c₀|; μ_pi] := variance_nonneg _ _
    rw [variance_eq_sub hZ_memLp] at hvar_nonneg
    have hsq_eq : μ_pi[(fun y : Fin m → ℝ ↦ |S y - c₀|) ^ 2] = Var[S; μ_pi] := by
      rw [variance_eq_integral hS_meas.aemeasurable, hS_mean]
      congr 1; ext y; simp [sq_abs]
    linarith
  have hsq_le : (∫ y : Fin m → ℝ, |S y - c₀| ∂μ_pi) ^ 2 ≤ (B / Real.sqrt m) ^ 2 := by
    calc (∫ y : Fin m → ℝ, |S y - c₀| ∂μ_pi) ^ 2
        ≤ B ^ 2 / (m : ℝ) := hcs.trans hvar_S
      _ = (B / Real.sqrt m) ^ 2 := by rw [div_pow, Real.sq_sqrt hm_pos.le]
  have hint_nn : 0 ≤ ∫ y : Fin m → ℝ, |S y - c₀| ∂μ_pi :=
    integral_nonneg fun _ ↦ abs_nonneg _
  exact (sq_le_sq₀ hint_nn (by positivity)).mp hsq_le

/-- $L^1$ estimation error bound for the empirical Laplace--Stieltjes sum of an i.i.d.
compound Poisson sample of size `m ≥ 1` at `z = c + i u` (`0 ≤ c`). -/
theorem integral_norm_expSampleSum_sub_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0) {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c)
    {m : ℕ} (hm : 1 ≤ m) (u : ℝ) :
    ∫ y : Fin m → ℝ,
        ‖LaplaceTransform.expSampleSum (fun j ↦ if h : j < m then y ⟨j, h⟩ else 0) m
            ((c : ℂ) + (u : ℂ) * Complex.I) -
          Complex.exp (-(lam : ℂ) *
            (1 - ∫ t : ℝ, Complex.exp (-((c : ℂ) + (u : ℂ) * Complex.I) * (t : ℂ)) ∂ν))‖
        ∂(Measure.pi fun _ : Fin m ↦
          TauCeti.Probability.compoundPoissonMeasure lam.toNNReal ν) ≤
      2 / Real.sqrt m := by
  let μ₀ := TauCeti.Probability.compoundPoissonMeasure lam.toNNReal ν
  let μ_pi := Measure.pi fun _ : Fin m ↦ μ₀
  let z : ℂ := (c : ℂ) + (u : ℂ) * Complex.I
  let fC : ℝ → ℂ := fun t ↦ Complex.exp (-z * (t : ℂ))
  let fR : ℝ → ℝ := fun t ↦ (fC t).re
  let fI : ℝ → ℝ := fun t ↦ (fC t).im
  have hz_re : 0 ≤ z.re := by simp [z, Complex.mul_re, hc]
  have hμ₀_nn : ∀ᵐ t ∂μ₀, 0 ≤ t := ae_nonneg_compoundPoisson hν0 lam.toNNReal
  have hfC_int : Integrable fC μ₀ := integrable_exp_neg_mul_of_ae_nonneg hμ₀_nn hz_re
  have hφ_eq : Complex.exp (-(lam : ℂ) *
      (1 - ∫ t : ℝ, Complex.exp (-z * (t : ℂ)) ∂ν)) = ∫ t : ℝ, fC t ∂μ₀ := by
    have hlam_nn : ((lam.toNNReal : ℝ) : ℂ) = (lam : ℂ) := by
      simp [Real.coe_toNNReal lam hlam.le]
    rw [integral_exp_neg_mul_compoundPoisson hν0 lam.toNNReal hz_re, hlam_nn]
  have hfR_meas : Measurable fR :=
    Complex.continuous_re.measurable.comp (Complex.continuous_exp.measurable.comp (by fun_prop))
  have hfI_meas : Measurable fI :=
    Complex.continuous_im.measurable.comp (Complex.continuous_exp.measurable.comp (by fun_prop))
  have hfC_bd : ∀ᵐ t ∂μ₀, ‖fC t‖ ≤ 1 := by
    filter_upwards [hμ₀_nn] with t ht
    rw [Complex.norm_exp, (show (-z * (t : ℂ)).re = -c * t by simp [z, Complex.mul_re])]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) ht)
  have hfR_bd : ∀ᵐ t ∂μ₀, fR t ∈ Set.Icc (-1) 1 := by
    filter_upwards [hfC_bd] with t ht
    exact abs_le.mp ((Complex.abs_re_le_norm _).trans ht)
  have hfI_bd : ∀ᵐ t ∂μ₀, fI t ∈ Set.Icc (-1) 1 := by
    filter_upwards [hfC_bd] with t ht
    exact abs_le.mp ((Complex.abs_im_le_norm _).trans ht)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hR_int_val : (∫ t : ℝ, fC t ∂μ₀).re = ∫ t : ℝ, fR t ∂μ₀ :=
    (RCLike.reCLM.integral_comp_comm hfC_int).symm
  have hI_int_val : (∫ t : ℝ, fC t ∂μ₀).im = ∫ t : ℝ, fI t ∂μ₀ :=
    (RCLike.imCLM.integral_comp_comm hfC_int).symm
  have hbd_R := integral_abs_mean_sub_le hfR_meas zero_le_one hfR_bd hm
  have hbd_I := integral_abs_mean_sub_le hfI_meas zero_le_one hfI_bd hm
  have hpt : ∀ y : Fin m → ℝ,
      ‖LaplaceTransform.expSampleSum (fun j ↦ if h : j < m then y ⟨j, h⟩ else 0) m z -
          ∫ t : ℝ, fC t ∂μ₀‖ ≤
        |(1 / (m : ℝ)) * ∑ j : Fin m, fR (y j) - ∫ t : ℝ, fR t ∂μ₀| +
          |(1 / (m : ℝ)) * ∑ j : Fin m, fI (y j) - ∫ t : ℝ, fI t ∂μ₀| := fun y ↦ by
    have hsum_eq : LaplaceTransform.expSampleSum
        (fun j ↦ if h : j < m then y ⟨j, h⟩ else 0) m z =
        ((1 / (m : ℝ) : ℝ) : ℂ) * ∑ j : Fin m, fC (y j) := by
      rw [LaplaceTransform.expSampleSum_def, ← Fin.sum_univ_eq_sum_range]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [fC, j.isLt]
    have hre_eq : (LaplaceTransform.expSampleSum
        (fun j ↦ if h : j < m then y ⟨j, h⟩ else 0) m z - ∫ t : ℝ, fC t ∂μ₀).re =
        (1 / (m : ℝ)) * ∑ j : Fin m, fR (y j) - ∫ t : ℝ, fR t ∂μ₀ := by
      rw [Complex.sub_re, hsum_eq, Complex.re_ofReal_mul, Complex.re_sum, hR_int_val]
    have him_eq : (LaplaceTransform.expSampleSum
        (fun j ↦ if h : j < m then y ⟨j, h⟩ else 0) m z - ∫ t : ℝ, fC t ∂μ₀).im =
        (1 / (m : ℝ)) * ∑ j : Fin m, fI (y j) - ∫ t : ℝ, fI t ∂μ₀ := by
      rw [Complex.sub_im, hsum_eq, Complex.im_ofReal_mul, Complex.im_sum, hI_int_val]
    rw [← hre_eq, ← him_eq]
    exact Complex.norm_le_abs_re_add_abs_im _
  have hmeas_lhs : Measurable fun y : Fin m → ℝ ↦
      ‖LaplaceTransform.expSampleSum (fun j ↦ if h : j < m then y ⟨j, h⟩ else 0) m z -
          ∫ t : ℝ, fC t ∂μ₀‖ := by
    have hs : Measurable fun y : Fin m → ℝ ↦
        LaplaceTransform.expSampleSum (fun j ↦ if h : j < m then y ⟨j, h⟩ else 0) m z := by
      simp_rw [LaplaceTransform.expSampleSum_def]
      refine measurable_const.mul (Finset.measurable_fun_sum _ fun j _ ↦ ?_)
      by_cases hj : j < m
      · simp only [hj, ↓reduceDIte]
        exact Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
            (measurable_pi_apply (⟨j, hj⟩ : Fin m))))
      · simp only [hj, ↓reduceDIte, measurable_const]
    exact (hs.sub measurable_const).norm
  have hint_R : Integrable (fun y : Fin m → ℝ ↦
      |(1 / (m : ℝ)) * ∑ j : Fin m, fR (y j) - ∫ t : ℝ, fR t ∂μ₀|) μ_pi := by
    refine (integrable_const (1 + |∫ t : ℝ, fR t ∂μ₀|)).mono' ?_ ?_
    · exact (continuous_abs.measurable.comp ((measurable_const.mul
        (Finset.measurable_fun_sum _ fun j _ ↦ hfR_meas.comp (measurable_pi_apply j))).sub
        measurable_const)).aestronglyMeasurable
    · have hae : ∀ᵐ y ∂μ_pi, ∀ j : Fin m, fR (y j) ∈ Set.Icc (-1) 1 := by
        rw [ae_all_iff]
        exact fun j ↦ (measurePreserving_eval (fun _ : Fin m ↦ μ₀) j).quasiMeasurePreserving.ae
          hfR_bd
      filter_upwards [hae] with y hy
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      have hs1 : |(1 / (m : ℝ)) * ∑ j : Fin m, fR (y j)| ≤ 1 := by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hm_pos)]
        calc (1 / (m : ℝ)) * |∑ j : Fin m, fR (y j)|
            ≤ (1 / (m : ℝ)) * ∑ j : Fin m, |fR (y j)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (1 / (m : ℝ)) * ∑ _j : Fin m, (1 : ℝ) := by
              gcongr with j _
              exact abs_le.mpr (hy j)
          _ = 1 := by simp [hm_pos.ne']
      exact (abs_sub _ _).trans (by linarith)
  have hint_I : Integrable (fun y : Fin m → ℝ ↦
      |(1 / (m : ℝ)) * ∑ j : Fin m, fI (y j) - ∫ t : ℝ, fI t ∂μ₀|) μ_pi := by
    refine (integrable_const (1 + |∫ t : ℝ, fI t ∂μ₀|)).mono' ?_ ?_
    · exact (continuous_abs.measurable.comp ((measurable_const.mul
        (Finset.measurable_fun_sum _ fun j _ ↦ hfI_meas.comp (measurable_pi_apply j))).sub
        measurable_const)).aestronglyMeasurable
    · have hae : ∀ᵐ y ∂μ_pi, ∀ j : Fin m, fI (y j) ∈ Set.Icc (-1) 1 := by
        rw [ae_all_iff]
        exact fun j ↦ (measurePreserving_eval (fun _ : Fin m ↦ μ₀) j).quasiMeasurePreserving.ae
          hfI_bd
      filter_upwards [hae] with y hy
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      have hs1 : |(1 / (m : ℝ)) * ∑ j : Fin m, fI (y j)| ≤ 1 := by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hm_pos)]
        calc (1 / (m : ℝ)) * |∑ j : Fin m, fI (y j)|
            ≤ (1 / (m : ℝ)) * ∑ j : Fin m, |fI (y j)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (1 / (m : ℝ)) * ∑ _j : Fin m, (1 : ℝ) := by
              gcongr with j _
              exact abs_le.mpr (hy j)
          _ = 1 := by simp [hm_pos.ne']
      exact (abs_sub _ _).trans (by linarith)
  simp_rw [← hφ_eq] at hpt hmeas_lhs
  calc ∫ y : Fin m → ℝ,
        ‖LaplaceTransform.expSampleSum (fun j ↦ if h : j < m then y ⟨j, h⟩ else 0) m z -
          Complex.exp (-(lam : ℂ) *
            (1 - ∫ t : ℝ, Complex.exp (-z * (t : ℂ)) ∂ν))‖ ∂μ_pi
      ≤ ∫ y : Fin m → ℝ,
          (|(1 / (m : ℝ)) * ∑ j : Fin m, fR (y j) - ∫ t : ℝ, fR t ∂μ₀| +
            |(1 / (m : ℝ)) * ∑ j : Fin m, fI (y j) - ∫ t : ℝ, fI t ∂μ₀|) ∂μ_pi :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hint_R.add hint_I) (Eventually.of_forall hpt)
    _ = (∫ y : Fin m → ℝ,
            |(1 / (m : ℝ)) * ∑ j : Fin m, fR (y j) - ∫ t : ℝ, fR t ∂μ₀| ∂μ_pi) +
          (∫ y : Fin m → ℝ,
            |(1 / (m : ℝ)) * ∑ j : Fin m, fI (y j) - ∫ t : ℝ, fI t ∂μ₀| ∂μ_pi) :=
        integral_add hint_R hint_I
    _ ≤ 1 / Real.sqrt m + 1 / Real.sqrt m := add_le_add hbd_R hbd_I
    _ = 2 / Real.sqrt m := by ring

/-- $L^1$ estimation error bound for the empirical zero-atom proportion `pZero` of an i.i.d.
compound Poisson sample of size `m ≥ 1`. -/
theorem integral_abs_pZero_sub_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0) {lam : ℝ} (hlam : 0 < lam) {m : ℕ} (hm : 1 ≤ m) :
    ∫ y : Fin m → ℝ,
        |LaplaceTransform.pZero (fun j ↦ if h : j < m then y ⟨j, h⟩ else 0) m -
          Real.exp (-lam)|
        ∂(Measure.pi fun _ : Fin m ↦
          TauCeti.Probability.compoundPoissonMeasure lam.toNNReal ν) ≤
      1 / Real.sqrt m := by
  let μ₀ := TauCeti.Probability.compoundPoissonMeasure lam.toNNReal ν
  have hμ₀_zero : μ₀.real {0} = Real.exp (-lam) := by
    have h := compoundPoisson_real_singleton_zero hν0 lam.toNNReal
    simpa [Real.coe_toNNReal lam hlam.le] using h
  let ind0 : ℝ → ℝ := fun t ↦ if t = 0 then 1 else 0
  have hind_meas : Measurable ind0 :=
    Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const measurable_const
  have hind_bd : ∀ᵐ t ∂μ₀, ind0 t ∈ Set.Icc (-1) 1 := Eventually.of_forall fun t ↦ by
    dsimp [ind0]; split_ifs <;> norm_num
  have hind_int : ∫ t : ℝ, ind0 t ∂μ₀ = Real.exp (-lam) := by
    have heq : ind0 = Set.indicator ({(0 : ℝ)}) (fun _ ↦ (1 : ℝ)) := by
      ext t; simp [ind0, Set.indicator_apply]
    rw [heq, integral_indicator (measurableSet_singleton 0), setIntegral_const,
      smul_eq_mul, mul_one, hμ₀_zero]
  have hp_eq : ∀ y : Fin m → ℝ,
      LaplaceTransform.pZero (fun j ↦ if h : j < m then y ⟨j, h⟩ else 0) m =
        (1 / (m : ℝ)) * ∑ j : Fin m, ind0 (y j) := fun y ↦ by
    rw [LaplaceTransform.pZero_def, Finset.card_filter, Nat.cast_sum,
      ← Fin.sum_univ_eq_sum_range, one_div_mul_eq_div]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by simp [ind0, j.isLt]
  simpa only [hp_eq, hind_int] using integral_abs_mean_sub_le hind_meas zero_le_one hind_bd hm

private lemma hoeffding_abs_mean_sub_ge_le {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    {f : ℝ → ℝ} (hf_meas : Measurable f) {a b : ℝ} (hab : a < b)
    (hf_bd : ∀ᵐ t ∂μ₀, f t ∈ Set.Icc a b) {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin m ↦ μ₀).real {y : Fin m → ℝ |
        ε ≤ |(1 / (m : ℝ)) * ∑ j : Fin m, f (y j) - ∫ t : ℝ, f t ∂μ₀|} ≤
      2 * Real.exp (-2 * (m : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  let μ_pi := Measure.pi fun _ : Fin m ↦ μ₀
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have h_one_side : ∀ {g : ℝ → ℝ} {a' b' : ℝ}, Measurable g → a' < b' →
      (∀ᵐ t ∂μ₀, g t ∈ Set.Icc a' b') →
      μ_pi.real {y : Fin m → ℝ |
          ε ≤ (1 / (m : ℝ)) * ∑ j : Fin m, g (y j) - ∫ t : ℝ, g t ∂μ₀} ≤
        Real.exp (-2 * (m : ℝ) * ε ^ 2 / (b' - a') ^ 2) := by
    intro g a' b' hg_meas hab' hg_bd
    let Z : Fin m → (Fin m → ℝ) → ℝ := fun j y ↦ g (y j) - ∫ t : ℝ, g t ∂μ₀
    have hZ_indep : iIndepFun Z μ_pi :=
      (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp
        (fun _ t ↦ g t - ∫ s : ℝ, g s ∂μ₀) (fun _ ↦ hg_meas.sub_const _)
    have hZ_subG : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        HasSubgaussianMGF (Z j) ((‖b' - a'‖₊ / 2) ^ 2) μ_pi := fun j _ ↦ by
      have heq_mean : μ_pi[fun y : Fin m → ℝ ↦ g (y j)] = ∫ t : ℝ, g t ∂μ₀ := by
        calc ∫ y : Fin m → ℝ, g (y j) ∂μ_pi
            = ∫ t : ℝ, g t ∂(μ_pi.map (Function.eval j)) :=
              (integral_map (measurable_pi_apply j).aemeasurable
                hg_meas.aestronglyMeasurable).symm
          _ = ∫ t : ℝ, g t ∂μ₀ := by
              rw [(measurePreserving_eval (fun _ : Fin m ↦ μ₀) j).map_eq]
      have hZ_eq : Z j = fun y : Fin m → ℝ ↦ g (y j) - μ_pi[fun y ↦ g (y j)] := by
        ext y; simp [Z, heq_mean]
      rw [hZ_eq]
      exact hasSubgaussianMGF_of_mem_Icc (hg_meas.comp (measurable_pi_apply j)).aemeasurable
        ((measurePreserving_eval (fun _ : Fin m ↦ μ₀) j).quasiMeasurePreserving.ae hg_bd)
    have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ_indep hZ_subG
      (mul_nonneg hm_pos.le hε)
    have hset : {y : Fin m → ℝ |
          ε ≤ (1 / (m : ℝ)) * ∑ j : Fin m, g (y j) - ∫ t : ℝ, g t ∂μ₀} =
        {y : Fin m → ℝ | (m : ℝ) * ε ≤ ∑ j : Fin m, Z j y} := by
      ext y
      simp only [Set.mem_ofPred_eq, Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul]
      constructor
      · intro h
        calc (m : ℝ) * ε
            ≤ (m : ℝ) * ((1 / (m : ℝ)) * ∑ j : Fin m, g (y j) - ∫ t : ℝ, g t ∂μ₀) :=
              mul_le_mul_of_nonneg_left h hm_pos.le
          _ = ∑ j : Fin m, g (y j) - (m : ℝ) * ∫ t : ℝ, g t ∂μ₀ := by
              field_simp [hm_pos.ne']
      · intro h
        have h1 : ε ≤ ((∑ j : Fin m, g (y j)) - (m : ℝ) * ∫ t : ℝ, g t ∂μ₀) / (m : ℝ) :=
          (le_div_iff₀' hm_pos).mpr h
        exact h1.trans_eq (by field_simp [hm_pos.ne'])
    have hexp_eq : -((m : ℝ) * ε) ^ 2 /
          (2 * ((∑ _j : Fin m, (‖b' - a'‖₊ / 2 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ)) =
        -2 * (m : ℝ) * ε ^ 2 / (b' - a') ^ 2 := by
      have hnn : (‖b' - a'‖₊ : ℝ) = b' - a' := by
        rw [coe_nnNorm, Real.norm_of_nonneg (sub_pos.mpr hab').le]
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, NNReal.coe_mul,
        NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, hnn]
      field_simp [hm_pos.ne', (sub_pos.mpr hab').ne']
    simpa only [hset, hexp_eq] using hhoeff
  have hpos := h_one_side hf_meas hab hf_bd
  have hf_neg_bd : ∀ᵐ t ∂μ₀, (-f) t ∈ Set.Icc (-b) (-a) := by
    filter_upwards [hf_bd] with t ht
    exact ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
  have hneg := h_one_side hf_meas.neg (neg_lt_neg hab) hf_neg_bd
  have heq_neg : {y : Fin m → ℝ |
        ε ≤ (1 / (m : ℝ)) * ∑ j : Fin m, (-f) (y j) - ∫ t : ℝ, (-f) t ∂μ₀} =
      {y : Fin m → ℝ | ε ≤ -((1 / (m : ℝ)) * ∑ j : Fin m, f (y j) - ∫ t : ℝ, f t ∂μ₀)} := by
    ext y
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, Finset.sum_neg_distrib, integral_neg]
    constructor <;> intro h <;> linarith
  have h_union : {y : Fin m → ℝ |
        ε ≤ |(1 / (m : ℝ)) * ∑ j : Fin m, f (y j) - ∫ t : ℝ, f t ∂μ₀|} =
      {y : Fin m → ℝ | ε ≤ (1 / (m : ℝ)) * ∑ j : Fin m, f (y j) - ∫ t : ℝ, f t ∂μ₀} ∪
        {y : Fin m → ℝ |
          ε ≤ (1 / (m : ℝ)) * ∑ j : Fin m, (-f) (y j) - ∫ t : ℝ, (-f) t ∂μ₀} := by
    rw [heq_neg]
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs]
  rw [h_union]
  refine (measureReal_union_le _ _).trans ?_
  have hden_eq : (-a - -b) ^ 2 = (b - a) ^ 2 := by ring
  rw [hden_eq] at hneg
  linarith

/-- Hoeffding exponential tail bound for the empirical zero-atom proportion `pZero` of an i.i.d.
compound Poisson sample of size `m ≥ 1`. -/
theorem prob_abs_pZero_sub_ge_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0) {lam : ℝ} (hlam : 0 < lam) {m : ℕ} (hm : 1 ≤ m)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (Measure.pi fun _ : Fin m ↦
        TauCeti.Probability.compoundPoissonMeasure lam.toNNReal ν).real
      {y : Fin m → ℝ |
        δ ≤ |LaplaceTransform.pZero (fun j ↦ if h : j < m then y ⟨j, h⟩ else 0) m -
          Real.exp (-lam)|} ≤
      2 * Real.exp (-2 * (m : ℝ) * δ ^ 2) := by
  let μ₀ := TauCeti.Probability.compoundPoissonMeasure lam.toNNReal ν
  have hμ₀_zero : μ₀.real {0} = Real.exp (-lam) := by
    have h := compoundPoisson_real_singleton_zero hν0 lam.toNNReal
    simpa [Real.coe_toNNReal lam hlam.le] using h
  let ind0 : ℝ → ℝ := fun t ↦ if t = 0 then 1 else 0
  have hind_meas : Measurable ind0 :=
    Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const measurable_const
  have hind_bd : ∀ᵐ t ∂μ₀, ind0 t ∈ Set.Icc 0 1 := Eventually.of_forall fun t ↦ by
    dsimp [ind0]; split_ifs <;> norm_num
  have hind_int : ∫ t : ℝ, ind0 t ∂μ₀ = Real.exp (-lam) := by
    have heq : ind0 = Set.indicator ({(0 : ℝ)}) (fun _ ↦ (1 : ℝ)) := by
      ext t; simp [ind0, Set.indicator_apply]
    rw [heq, integral_indicator (measurableSet_singleton 0), setIntegral_const,
      smul_eq_mul, mul_one, hμ₀_zero]
  have hp_eq : ∀ y : Fin m → ℝ,
      LaplaceTransform.pZero (fun j ↦ if h : j < m then y ⟨j, h⟩ else 0) m =
        (1 / (m : ℝ)) * ∑ j : Fin m, ind0 (y j) := fun y ↦ by
    rw [LaplaceTransform.pZero_def, Finset.card_filter, Nat.cast_sum,
      ← Fin.sum_univ_eq_sum_range, one_div_mul_eq_div]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by simp [ind0, j.isLt]
  have hhoeff := hoeffding_abs_mean_sub_ge_le hind_meas zero_lt_one hind_bd hm hδ
  simpa only [hp_eq, hind_int, sub_zero, one_pow, div_one] using hhoeff

private lemma norm_cpLaplace_sub_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0) {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) (y₁ y₂ : ℝ) :
    ‖Complex.exp (-(lam : ℂ) *
          (1 - ∫ t : ℝ, Complex.exp (-((c : ℂ) + (y₁ : ℂ) * Complex.I) * (t : ℂ)) ∂ν)) -
        Complex.exp (-(lam : ℂ) *
          (1 - ∫ t : ℝ, Complex.exp (-((c : ℂ) + (y₂ : ℂ) * Complex.I) * (t : ℂ)) ∂ν))‖ ≤
      (lam / c) * |y₁ - y₂| := by
  let Yh : ℝ → ℂ := fun y ↦
    ∫ t : ℝ, Complex.exp (-((c : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) ∂ν
  let W : ℝ → ℂ := fun y ↦ -(lam : ℂ) * (1 - Yh y)
  have hν_nn : ∀ᵐ t ∂ν, 0 ≤ t := by
    rw [ae_iff]; convert measure_mono_null Set.Iio_subset_Iic_self hν0 using 2; ext t; simp
  have hW_re : ∀ y : ℝ, W y ∈ {z : ℂ | z.re ≤ 0} := fun y ↦ by
    have hle1 : ‖Yh y‖ ≤ 1 :=
      (norm_laplaceMeasure_le hν0 hc.le y).trans (integral_exp_neg_mul_le_one hν0 hc.le)
    have hre1 : (Yh y).re ≤ 1 := (Complex.re_le_norm _).trans hle1
    change (W y).re ≤ 0
    have hre : (W y).re = -lam * (1 - (Yh y).re) := by simp [W, Complex.mul_re]
    nlinarith
  have hconv : Convex ℝ {z : ℂ | z.re ≤ 0} := by
    intro x hx y hy a b ha hb _
    change (a • x + b • y).re ≤ 0
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith [show x.re ≤ 0 from hx, show y.re ≤ 0 from hy]
  have hexp_lip : ‖Complex.exp (W y₁) - Complex.exp (W y₂)‖ ≤ ‖W y₁ - W y₂‖ := by
    have hle := hconv.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := Complex.exp)
      (C := 1) (fun z _ ↦ Complex.differentiableAt_exp)
      (fun z hz ↦ by
        rw [Complex.deriv_exp, Complex.norm_exp]
        exact Real.exp_le_one_iff.mpr hz)
      (hW_re y₂) (hW_re y₁)
    simpa only [one_mul] using hle
  have hYh_lip : ‖Yh y₁ - Yh y₂‖ ≤ |y₁ - y₂| / c := by
    have h1 : Integrable (fun t : ℝ ↦
        Complex.exp (-((c : ℂ) + (y₁ : ℂ) * Complex.I) * (t : ℂ))) ν :=
      integrable_exp_neg_mul_of_ae_nonneg hν_nn (by simp [Complex.mul_re, hc.le])
    have h2 : Integrable (fun t : ℝ ↦
        Complex.exp (-((c : ℂ) + (y₂ : ℂ) * Complex.I) * (t : ℂ))) ν :=
      integrable_exp_neg_mul_of_ae_nonneg hν_nn (by simp [Complex.mul_re, hc.le])
    rw [← integral_sub h1 h2]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ t : ℝ, ‖Complex.exp (-((c : ℂ) + (y₁ : ℂ) * Complex.I) * (t : ℂ)) -
            Complex.exp (-((c : ℂ) + (y₂ : ℂ) * Complex.I) * (t : ℂ))‖ ∂ν
        ≤ ∫ _ : ℝ, |y₁ - y₂| / c ∂ν := by
          refine integral_mono_ae ((h1.sub h2).norm) (integrable_const _) ?_
          filter_upwards [hν_nn] with t ht
          have hpt := LaplaceTransform.norm_expSampleSum_sub_expSampleSum_le
            (x := fun _ ↦ t) (m := 1) (fun _ _ ↦ ht) hc y₁ y₂
          simpa [LaplaceTransform.expSampleSum_def] using hpt
      _ = |y₁ - y₂| / c := by simp
  have hW_lip : ‖W y₁ - W y₂‖ ≤ (lam / c) * |y₁ - y₂| := by
    rw [show W y₁ - W y₂ = (lam : ℂ) * (Yh y₁ - Yh y₂) by dsimp [W]; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
    exact (mul_le_mul_of_nonneg_left hYh_lip hlam.le).trans_eq (by ring)
  exact hexp_lip.trans hW_lip

/-- Grid-covering Lipschitz approximation and union-bound Hoeffding tail probability for the
empirical Laplace--Stieltjes transform on `[-√m, √m]`. -/
theorem grid_covering_bad_prob_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0) {lam c ε₀ : ℝ} (hlam : 0 < lam) (hc : 0 < c) (hε₀ : 0 < ε₀)
    {m : ℕ} (hm : 1 ≤ m) :
    let L : ℝ := (1 + lam) / c
    let h : ℝ := ε₀ / (2 * L)
    let N : ℕ := Nat.ceil (2 * Real.sqrt m / h) + 1
    let yGrid : Fin N → ℝ := fun k ↦ -Real.sqrt m + (k : ℝ) * h
    let extY : (Fin m → ℝ) → ℕ → ℝ := fun y j ↦ if hj : j < m then y ⟨j, hj⟩ else 0
    let laplaceCP : ℝ → ℂ := fun u ↦ Complex.exp (-(lam : ℂ) *
      (1 - ∫ t : ℝ, Complex.exp (-((c : ℂ) + (u : ℂ) * Complex.I) * (t : ℂ)) ∂ν))
    let Ggrid : Set (Fin m → ℝ) := {y |
      ∀ k : Fin N, ‖LaplaceTransform.expSampleSum (extY y) m
        ((c : ℂ) + (yGrid k : ℂ) * Complex.I) - laplaceCP (yGrid k)‖ ≤ ε₀ / 2}
    (∀ y ∈ Ggrid, (∀ j < m, 0 ≤ extY y j) →
      ∀ u ∈ Set.Icc (-Real.sqrt m) (Real.sqrt m),
        ‖LaplaceTransform.expSampleSum (extY y) m
          ((c : ℂ) + (u : ℂ) * Complex.I) - laplaceCP u‖ ≤ ε₀) ∧
    (Measure.pi fun _ : Fin m ↦
        TauCeti.Probability.compoundPoissonMeasure lam.toNNReal ν).real Ggridᶜ ≤
      (N : ℝ) * (4 * Real.exp (-(ε₀ ^ 2 / 32) * (m : ℝ))) := by
  intro L h N yGrid extY laplaceCP Ggrid
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hμ₀_nn : ∀ᵐ t ∂(TauCeti.Probability.compoundPoissonMeasure lam.toNNReal ν), 0 ≤ t :=
    ae_nonneg_compoundPoisson hν0 lam.toNNReal
  refine ⟨?_, ?_⟩
  · intro y hy_grid hy_nn u hu
    let kNat : ℕ := Nat.floor ((u + Real.sqrt m) / h)
    have hdiv_nn : 0 ≤ (u + Real.sqrt m) / h := div_nonneg (by linarith [hu.1]) hh_pos.le
    have hk_lt_N : kNat < N := by
      have hk_le : kNat ≤ Nat.ceil (2 * Real.sqrt m / h) := by
        exact (Nat.floor_le_ceil _).trans (Nat.ceil_mono
          (div_le_div_of_nonneg_right (by linarith [hu.2]) hh_pos.le))
      omega
    let k : Fin N := ⟨kNat, hk_lt_N⟩
    have hk_le_div : (kNat : ℝ) ≤ (u + Real.sqrt m) / h := Nat.floor_le hdiv_nn
    have hdiv_lt_hk : (u + Real.sqrt m) / h < (kNat : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdist_u : |u - yGrid k| ≤ h := by
      have h1 : 0 ≤ u - yGrid k := by
        dsimp [yGrid, k]
        linarith [(le_div_iff₀ hh_pos).mp hk_le_div]
      have h2 : u - yGrid k < h := by
        dsimp [yGrid, k]
        linarith [(div_lt_iff₀ hh_pos).mp hdiv_lt_hk]
      rw [abs_of_nonneg h1]; exact h2.le
    have h_emp_lip := LaplaceTransform.norm_expSampleSum_sub_expSampleSum_le hy_nn hc u (yGrid k)
    have h_phi_lip := norm_cpLaplace_sub_le hν0 hlam hc u (yGrid k)
    have htri1 := norm_sub_le (LaplaceTransform.expSampleSum (extY y) m
        ((c : ℂ) + (u : ℂ) * Complex.I) -
      LaplaceTransform.expSampleSum (extY y) m ((c : ℂ) + (yGrid k : ℂ) * Complex.I))
      (laplaceCP u - laplaceCP (yGrid k))
    have htri2 := norm_add_le (LaplaceTransform.expSampleSum (extY y) m
        ((c : ℂ) + (yGrid k : ℂ) * Complex.I) - laplaceCP (yGrid k))
      ((LaplaceTransform.expSampleSum (extY y) m ((c : ℂ) + (u : ℂ) * Complex.I) -
        LaplaceTransform.expSampleSum (extY y) m ((c : ℂ) + (yGrid k : ℂ) * Complex.I)) -
        (laplaceCP u - laplaceCP (yGrid k)))
    have hsum_eq : (LaplaceTransform.expSampleSum (extY y) m
          ((c : ℂ) + (yGrid k : ℂ) * Complex.I) - laplaceCP (yGrid k)) +
        ((LaplaceTransform.expSampleSum (extY y) m ((c : ℂ) + (u : ℂ) * Complex.I) -
          LaplaceTransform.expSampleSum (extY y) m ((c : ℂ) + (yGrid k : ℂ) * Complex.I)) -
          (laplaceCP u - laplaceCP (yGrid k))) =
        LaplaceTransform.expSampleSum (extY y) m ((c : ℂ) + (u : ℂ) * Complex.I) -
          laplaceCP u := by ring
    rw [hsum_eq] at htri2
    have hL_bd : |u - yGrid k| / c + (lam / c) * |u - yGrid k| ≤ ε₀ / 2 := by
      calc |u - yGrid k| / c + (lam / c) * |u - yGrid k|
          = L * |u - yGrid k| := by dsimp [L]; ring
        _ ≤ L * h := mul_le_mul_of_nonneg_left hdist_u hL_pos.le
        _ = ε₀ / 2 := by dsimp [h]; field_simp [hL_pos.ne']
    linarith [hy_grid k]
  · let μ₀ := TauCeti.Probability.compoundPoissonMeasure lam.toNNReal ν
    let μ_pi := Measure.pi fun _ : Fin m ↦ μ₀
    have hcov : Ggridᶜ ⊆ ⋃ k : Fin N, {y : Fin m → ℝ |
        ε₀ / 2 < ‖LaplaceTransform.expSampleSum (extY y) m
          ((c : ℂ) + (yGrid k : ℂ) * Complex.I) - laplaceCP (yGrid k)‖} := by
      intro y hy
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Ggrid, not_forall, not_le] at hy
      obtain ⟨k, hk⟩ := hy
      exact Set.mem_iUnion.mpr ⟨k, hk⟩
    have hpoint : ∀ k : Fin N, μ_pi.real {y : Fin m → ℝ |
        ε₀ / 2 < ‖LaplaceTransform.expSampleSum (extY y) m
          ((c : ℂ) + (yGrid k : ℂ) * Complex.I) - laplaceCP (yGrid k)‖} ≤
        4 * Real.exp (-(ε₀ ^ 2 / 32) * (m : ℝ)) := fun k ↦ by
      let z : ℂ := (c : ℂ) + (yGrid k : ℂ) * Complex.I
      let fC : ℝ → ℂ := fun t ↦ Complex.exp (-z * (t : ℂ))
      let fR : ℝ → ℝ := fun t ↦ (fC t).re
      let fI : ℝ → ℝ := fun t ↦ (fC t).im
      have hz_re : 0 ≤ z.re := by simp [z, Complex.mul_re, hc.le]
      have hfC_int : Integrable fC μ₀ := integrable_exp_neg_mul_of_ae_nonneg hμ₀_nn hz_re
      have hφ_eq : laplaceCP (yGrid k) = ∫ t : ℝ, fC t ∂μ₀ := by
        have hlam_nn : ((lam.toNNReal : ℝ) : ℂ) = (lam : ℂ) := by
          simp [Real.coe_toNNReal lam hlam.le]
        dsimp [laplaceCP, fC, z]
        rw [integral_exp_neg_mul_compoundPoisson hν0 lam.toNNReal hz_re, hlam_nn]
      have hfR_meas : Measurable fR :=
        Complex.continuous_re.measurable.comp (Complex.continuous_exp.measurable.comp (by fun_prop))
      have hfI_meas : Measurable fI :=
        Complex.continuous_im.measurable.comp (Complex.continuous_exp.measurable.comp (by fun_prop))
      have hfC_bd : ∀ᵐ t ∂μ₀, ‖fC t‖ ≤ 1 := by
        filter_upwards [hμ₀_nn] with t ht
        rw [Complex.norm_exp, (show (-z * (t : ℂ)).re = -c * t by simp [z, Complex.mul_re])]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) ht)
      have hfR_bd : ∀ᵐ t ∂μ₀, fR t ∈ Set.Icc (-1) 1 := by
        filter_upwards [hfC_bd] with t ht
        exact abs_le.mp ((Complex.abs_re_le_norm _).trans ht)
      have hfI_bd : ∀ᵐ t ∂μ₀, fI t ∈ Set.Icc (-1) 1 := by
        filter_upwards [hfC_bd] with t ht
        exact abs_le.mp ((Complex.abs_im_le_norm _).trans ht)
      have hR_int_val : (∫ t : ℝ, fC t ∂μ₀).re = ∫ t : ℝ, fR t ∂μ₀ :=
        (RCLike.reCLM.integral_comp_comm hfC_int).symm
      have hI_int_val : (∫ t : ℝ, fC t ∂μ₀).im = ∫ t : ℝ, fI t ∂μ₀ :=
        (RCLike.imCLM.integral_comp_comm hfC_int).symm
      have hsub_union : {y : Fin m → ℝ |
            ε₀ / 2 < ‖LaplaceTransform.expSampleSum (extY y) m z - laplaceCP (yGrid k)‖} ⊆
          {y : Fin m → ℝ |
              ε₀ / 4 ≤ |(1 / (m : ℝ)) * ∑ j : Fin m, fR (y j) - ∫ t : ℝ, fR t ∂μ₀|} ∪
            {y : Fin m → ℝ |
              ε₀ / 4 ≤ |(1 / (m : ℝ)) * ∑ j : Fin m, fI (y j) - ∫ t : ℝ, fI t ∂μ₀|} := by
        intro y hy
        rw [Set.mem_ofPred_eq, hφ_eq] at hy
        have hsum_eq : LaplaceTransform.expSampleSum (extY y) m z =
            ((1 / (m : ℝ) : ℝ) : ℂ) * ∑ j : Fin m, fC (y j) := by
          rw [LaplaceTransform.expSampleSum_def, ← Fin.sum_univ_eq_sum_range]
          push_cast
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [extY, fC, j.isLt]
        have hre_eq : (LaplaceTransform.expSampleSum (extY y) m z - ∫ t : ℝ, fC t ∂μ₀).re =
            (1 / (m : ℝ)) * ∑ j : Fin m, fR (y j) - ∫ t : ℝ, fR t ∂μ₀ := by
          rw [Complex.sub_re, hsum_eq, Complex.re_ofReal_mul, Complex.re_sum, hR_int_val]
        have him_eq : (LaplaceTransform.expSampleSum (extY y) m z - ∫ t : ℝ, fC t ∂μ₀).im =
            (1 / (m : ℝ)) * ∑ j : Fin m, fI (y j) - ∫ t : ℝ, fI t ∂μ₀ := by
          rw [Complex.sub_im, hsum_eq, Complex.im_ofReal_mul, Complex.im_sum, hI_int_val]
        have hnorm := (Complex.norm_le_abs_re_add_abs_im
          (LaplaceTransform.expSampleSum (extY y) m z - ∫ t : ℝ, fC t ∂μ₀))
        rw [hre_eq, him_eq] at hnorm
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
        linarith
      have hR_tail := hoeffding_abs_mean_sub_ge_le hfR_meas (by norm_num : (-1 : ℝ) < 1)
        hfR_bd hm (by positivity : 0 ≤ ε₀ / 4)
      have hI_tail := hoeffding_abs_mean_sub_ge_le hfI_meas (by norm_num : (-1 : ℝ) < 1)
        hfI_bd hm (by positivity : 0 ≤ ε₀ / 4)
      have hexp_eq : -2 * (m : ℝ) * (ε₀ / 4) ^ 2 / (1 - -1) ^ 2 = -(ε₀ ^ 2 / 32) * (m : ℝ) := by
        ring
      rw [hexp_eq] at hR_tail hI_tail
      calc μ_pi.real {y : Fin m → ℝ |
              ε₀ / 2 < ‖LaplaceTransform.expSampleSum (extY y) m z - laplaceCP (yGrid k)‖}
          ≤ μ_pi.real ({y | ε₀ / 4 ≤ |(1 / (m : ℝ)) * ∑ j : Fin m, fR (y j) - _|} ∪
              {y | ε₀ / 4 ≤ |(1 / (m : ℝ)) * ∑ j : Fin m, fI (y j) - _|}) :=
            measureReal_mono hsub_union
        _ ≤ μ_pi.real _ + μ_pi.real _ := measureReal_union_le _ _
        _ ≤ 4 * Real.exp (-(ε₀ ^ 2 / 32) * (m : ℝ)) := by linarith
    calc μ_pi.real Ggridᶜ
        ≤ μ_pi.real (⋃ k : Fin N, {y : Fin m → ℝ |
            ε₀ / 2 < ‖LaplaceTransform.expSampleSum (extY y) m
              ((c : ℂ) + (yGrid k : ℂ) * Complex.I) - laplaceCP (yGrid k)‖}) :=
          measureReal_mono hcov
      _ ≤ ∑ k : Fin N, μ_pi.real {y : Fin m → ℝ |
            ε₀ / 2 < ‖LaplaceTransform.expSampleSum (extY y) m
              ((c : ℂ) + (yGrid k : ℂ) * Complex.I) - laplaceCP (yGrid k)‖} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _k : Fin N, (4 * Real.exp (-(ε₀ ^ 2 / 32) * (m : ℝ))) :=
          Finset.sum_le_sum fun k _ ↦ hpoint k
      _ = (N : ℝ) * (4 * Real.exp (-(ε₀ ^ 2 / 32) * (m : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]

end Statistics
