/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Countable
public import TauCeti.Analysis.SpecialFunctions.Gaussian.LatticeSum
public import TauCeti.Probability.Distributions.DiscreteGaussian.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Discrete Gaussian Partition Function and Second-Moment Entropy Upper Bounds

This module establishes an integral-comparison upper bound for TauCeti's discrete Gaussian
partition function `Real.gaussianLatticeSum` on `ℤ` and non-asymptotic discrete Gaussian upper
bounds on the Shannon entropy of square-integrable integer-valued random variables:

1. **Discrete Gaussian partition function upper bound
   (`InformationTheory.gaussianLatticeSum_sqrt_eq`,
   `InformationTheory.gaussianLatticeSum_sqrt_le`)**: expresses
   `Real.gaussianLatticeSum μ (√v) = ∑' k : ℤ, exp (-(k - μ)^2 / (2 v))` and proves the
   integral-comparison upper bound `Real.gaussianLatticeSum μ (√v) ≤ √(2 π v) + 2` for every
   `μ : ℝ` and `v > 0`.
2. **Discrete Gaussian second-moment Shannon entropy upper bounds
   (`InformationTheory.toReal_shannonEntropyRV_eq_tsum_int`,
   `InformationTheory.shannonEntropyRV_int_le_log_add_secondMoment`,
   `InformationTheory.shannonEntropyRV_int_le_log_add_secondMoment_of_aemeasurable`,
   `InformationTheory.shannonEntropyRV_int_le_half_log`,
   `InformationTheory.shannonEntropyRV_int_le_half_log_of_aemeasurable`,
   `InformationTheory.shannonEntropyRV_seq_le_half_log`)**: applies Gibbs' inequality against
   `TauCeti.Probability.discreteGaussianMeasure μ (√v)` on `ℤ` to bound
   `(shannonEntropyRV Y P).toReal ≤ (1 / 2) * log (2 π e v) + log (1 + 2 / √(2 π v))` whenever
   `𝔼[(Y - μ)^2] ≤ v`.
3. **Concrete `[Nontrivial]` witness (`InformationTheory.discrete_gaussian_entropy_witness`)**:
   instantiates `Real.gaussianLatticeSum`, `TauCeti.Probability.discreteGaussianMeasure`, and the
   second-moment entropy bounds on a uniform Rademacher `{0, 1}`-valued random variable on `Bool`.

## Main declarations

- `InformationTheory.gaussianLatticeSum_sqrt_eq`,
  `InformationTheory.gaussianLatticeSum_sqrt_le`: discrete Gaussian normalizing identity and
  `√(2 π v) + 2` upper bound on `ℤ` for `Real.gaussianLatticeSum μ (√v)`.
- `InformationTheory.toReal_shannonEntropyRV_eq_tsum_int`: `tsum` formula for the real-valued
  Shannon entropy of a square-integrable integer random variable.
- `InformationTheory.shannonEntropyRV_int_le_log_add_secondMoment`,
  `InformationTheory.shannonEntropyRV_int_le_log_add_secondMoment_of_aemeasurable`,
  `InformationTheory.shannonEntropyRV_int_le_half_log`,
  `InformationTheory.shannonEntropyRV_int_le_half_log_of_aemeasurable`,
  `InformationTheory.shannonEntropyRV_seq_le_half_log`: non-asymptotic discrete Gaussian Shannon
  entropy upper bounds for square-integrable integer random variables.
- `InformationTheory.discrete_gaussian_entropy_witness`: concrete `[Nontrivial]` witness on `Bool`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace InformationTheory

/-! ### 1. Discrete Gaussian Partition Function Bound on `ℤ` -/

section DiscreteGaussianPartition

private def gaussKernel (μ v x : ℝ) : ℝ :=
  Real.exp (-(x - μ) ^ 2 / (2 * v))

private lemma gaussKernel_pos (μ v x : ℝ) : 0 < gaussKernel μ v x := Real.exp_pos _

private lemma gaussKernel_le_one (μ : ℝ) {v : ℝ} (hv : 0 < v) (x : ℝ) :
    gaussKernel μ v x ≤ 1 := by
  dsimp only [gaussKernel]
  exact Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

private lemma gaussKernel_mono_left (μ : ℝ) {v : ℝ} (hv : 0 < v) {x y : ℝ}
    (hxy : x ≤ y) (hy : y ≤ μ) : gaussKernel μ v x ≤ gaussKernel μ v y := by
  dsimp only [gaussKernel]
  refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by positivity))
  have hsq : (μ - y) ^ 2 ≤ (μ - x) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hy) (sub_le_sub_left hxy μ) 2
  nlinarith

private lemma gaussKernel_anti_right (μ : ℝ) {v : ℝ} (hv : 0 < v) {x y : ℝ}
    (hx : μ ≤ x) (hxy : x ≤ y) : gaussKernel μ v y ≤ gaussKernel μ v x := by
  dsimp only [gaussKernel]
  refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by positivity))
  have hsq : (x - μ) ^ 2 ≤ (y - μ) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hx) (sub_le_sub_right hxy μ) 2
  nlinarith

private lemma integrable_gaussKernel (μ : ℝ) {v : ℝ} (hv : 0 < v) :
    Integrable (gaussKernel μ v) := by
  have h0 : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2 / (2 * v))) :=
    (integrable_exp_neg_mul_sq (inv_pos.mpr (mul_pos two_pos hv))).congr
      (ae_of_all _ fun x ↦ by ring_nf)
  exact (Integrable.comp_sub_right (μ := volume) h0 μ).congr
    (ae_of_all _ fun x ↦ by simp [gaussKernel])

private lemma integral_gaussKernel (μ v : ℝ) :
    ∫ x : ℝ, gaussKernel μ v x = √(2 * Real.pi * v) := by
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun x : ℝ ↦ Real.exp (-x ^ 2 / (2 * v))) μ
  have heq : (fun x : ℝ ↦ Real.exp (-x ^ 2 / (2 * v))) =
      fun x : ℝ ↦ Real.exp (-(2 * v)⁻¹ * x ^ 2) := by ext x; ring_nf
  change ∫ x : ℝ, Real.exp (-(x - μ) ^ 2 / (2 * v)) = √(2 * Real.pi * v)
  rw [hshift, heq, integral_gaussian (2 * v)⁻¹]; congr 1; rw [div_inv_eq_mul]; ring

private lemma sum_range_gaussKernel_left_le (μ : ℝ) {v : ℝ} (hv : 0 < v) (M : ℕ) :
    ∑ k ∈ Finset.range M, gaussKernel μ v (((⌊μ⌋ : ℤ) - 1 - (k : ℤ) : ℤ) : ℝ) ≤
      ∫ x in Set.Iic ((⌊μ⌋ : ℤ) : ℝ), gaussKernel μ v x := by
  let m₀ : ℝ := ((⌊μ⌋ : ℤ) : ℝ)
  have hm₀ : m₀ ≤ μ := Int.floor_le μ
  have hint := integrable_gaussKernel μ hv
  have hind : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, gaussKernel μ v (((⌊μ⌋ : ℤ) - 1 - (k : ℤ) : ℤ) : ℝ) ≤
        ∫ x in (m₀ - (n : ℝ))..m₀, gaussKernel μ v x := by
    intro n; induction n with
    | zero => simp [intervalIntegral.integral_same]
    | succ n ih =>
      rw [Finset.sum_range_succ, add_comm]
      have hconst : gaussKernel μ v (((⌊μ⌋ : ℤ) - 1 - (n : ℤ) : ℤ) : ℝ) =
          ∫ _ in (m₀ - ((n + 1 : ℕ) : ℝ))..(m₀ - (n : ℝ)),
            gaussKernel μ v (((⌊μ⌋ : ℤ) - 1 - (n : ℤ) : ℤ) : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
      have hstep : gaussKernel μ v (((⌊μ⌋ : ℤ) - 1 - (n : ℤ) : ℤ) : ℝ) ≤
          ∫ x in (m₀ - ((n + 1 : ℕ) : ℝ))..(m₀ - (n : ℝ)), gaussKernel μ v x := by
        rw [hconst]
        refine intervalIntegral.integral_mono_on (by push_cast; linarith) intervalIntegrable_const
          hint.intervalIntegrable fun x hx ↦ ?_
        rw [Set.mem_Icc] at hx
        rw [show (((⌊μ⌋ : ℤ) - 1 - (n : ℤ) : ℤ) : ℝ) = m₀ - ((n + 1 : ℕ) : ℝ)
          by dsimp only [m₀]; push_cast; ring]
        exact gaussKernel_mono_left μ hv hx.1
          (hx.2.trans (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hint.intervalIntegrable (a := m₀ - ((n + 1 : ℕ) : ℝ)) (b := m₀ - (n : ℝ)))
        (hint.intervalIntegrable (a := m₀ - (n : ℝ)) (b := m₀))
      linarith
  refine (hind M).trans ?_
  rw [intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) M])]
  exact setIntegral_mono_set hint.integrableOn
    (ae_of_all _ fun _ ↦ (gaussKernel_pos _ _ _).le) (Eventually.of_forall fun _ hx ↦ hx.2)

private lemma sum_range_gaussKernel_right_le (μ : ℝ) {v : ℝ} (hv : 0 < v) (M : ℕ) :
    ∑ k ∈ Finset.range M, gaussKernel μ v (((⌊μ⌋ : ℤ) + 2 + (k : ℤ) : ℤ) : ℝ) ≤
      ∫ x in Set.Ioi (((⌊μ⌋ : ℤ) : ℝ) + 1), gaussKernel μ v x := by
  let m₁ : ℝ := ((⌊μ⌋ : ℤ) : ℝ) + 1
  have hm₁ : μ ≤ m₁ := (Int.lt_floor_add_one μ).le
  have hint := integrable_gaussKernel μ hv
  have hind : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, gaussKernel μ v (((⌊μ⌋ : ℤ) + 2 + (k : ℤ) : ℤ) : ℝ) ≤
        ∫ x in m₁..(m₁ + (n : ℝ)), gaussKernel μ v x := by
    intro n; induction n with
    | zero => simp [intervalIntegral.integral_same]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hconst : gaussKernel μ v (((⌊μ⌋ : ℤ) + 2 + (n : ℤ) : ℤ) : ℝ) =
          ∫ _ in (m₁ + (n : ℝ))..(m₁ + ((n + 1 : ℕ) : ℝ)),
            gaussKernel μ v (((⌊μ⌋ : ℤ) + 2 + (n : ℤ) : ℤ) : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
      have hstep : gaussKernel μ v (((⌊μ⌋ : ℤ) + 2 + (n : ℤ) : ℤ) : ℝ) ≤
          ∫ x in (m₁ + (n : ℝ))..(m₁ + ((n + 1 : ℕ) : ℝ)), gaussKernel μ v x := by
        rw [hconst]
        refine intervalIntegral.integral_mono_on (by push_cast; linarith) intervalIntegrable_const
          hint.intervalIntegrable fun x hx ↦ ?_
        rw [Set.mem_Icc] at hx
        rw [show (((⌊μ⌋ : ℤ) + 2 + (n : ℤ) : ℤ) : ℝ) = m₁ + ((n + 1 : ℕ) : ℝ)
          by dsimp only [m₁]; push_cast; ring]
        exact gaussKernel_anti_right μ hv
          (hm₁.trans ((le_add_of_nonneg_right (Nat.cast_nonneg n)).trans hx.1)) hx.2
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hint.intervalIntegrable (a := m₁) (b := m₁ + (n : ℝ)))
        (hint.intervalIntegrable (a := m₁ + (n : ℝ)) (b := m₁ + ((n + 1 : ℕ) : ℝ)))
      linarith
  refine (hind M).trans ?_
  rw [intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) M])]
  exact setIntegral_mono_set hint.integrableOn
    (ae_of_all _ fun _ ↦ (gaussKernel_pos _ _ _).le) (Eventually.of_forall fun _ hx ↦ hx.1)

/-- Variance parameterization of TauCeti's discrete Gaussian partition function:
`Real.gaussianLatticeSum μ (√v) = ∑' k : ℤ, exp (-(k - μ)^2 / (2 v))` for `v > 0`. -/
theorem gaussianLatticeSum_sqrt_eq (μ : ℝ) {v : ℝ} (hv : 0 < v) :
    Real.gaussianLatticeSum μ (√v) = ∑' k : ℤ, Real.exp (-((k : ℝ) - μ) ^ 2 / (2 * v)) := by
  rw [Real.gaussianLatticeSum_def, Real.sq_sqrt hv.le]

/-- Upper bound `Real.gaussianLatticeSum μ (√v) ≤ √(2 π v) + 2` for the discrete Gaussian
partition function on `ℤ` for all `μ : ℝ` and `v > 0`. -/
theorem gaussianLatticeSum_sqrt_le (μ : ℝ) {v : ℝ} (hv : 0 < v) :
    Real.gaussianLatticeSum μ (√v) ≤ √(2 * Real.pi * v) + 2 := by
  let m₀ : ℤ := ⌊μ⌋
  let f : ℤ → ℝ := fun z ↦ gaussKernel μ v ((m₀ + z : ℤ) : ℝ)
  have hnnL : ∀ k : ℕ, 0 ≤ f (-(k + 1 : ℤ)) := fun _ ↦ (gaussKernel_pos _ _ _).le
  have hnnR2 : ∀ k : ℕ, 0 ≤ f ((k + 2 : ℕ) : ℤ) := fun _ ↦ (gaussKernel_pos _ _ _).le
  have hbdL : ∀ M : ℕ, ∑ k ∈ Finset.range M, f (-(k + 1 : ℤ)) ≤
      ∫ x in Set.Iic (m₀ : ℝ), gaussKernel μ v x := fun M ↦ by
    simpa [f, sub_eq_add_neg, add_assoc] using sum_range_gaussKernel_left_le μ hv M
  have hbdR2 : ∀ M : ℕ, ∑ k ∈ Finset.range M, f ((k + 2 : ℕ) : ℤ) ≤
      ∫ x in Set.Ioi ((m₀ : ℝ) + 1), gaussKernel μ v x := fun M ↦ by
    have h := sum_range_gaussKernel_right_le μ hv M
    have heq : ∀ k : ℕ, gaussKernel μ v (((⌊μ⌋ : ℤ) + 2 + (k : ℤ) : ℤ) : ℝ) =
        f ((k + 2 : ℕ) : ℤ) := fun k ↦ by dsimp only [f, m₀]; congr 1; push_cast; ring
    simpa only [Finset.sum_congr rfl fun k _ ↦ heq k] using h
  have hsumL := summable_of_sum_range_le hnnL hbdL
  have hsumR2 := summable_of_sum_range_le hnnR2 hbdR2
  have hsumNat : Summable fun n : ℕ ↦ f (n : ℤ) :=
    (summable_nat_add_iff 2).mp (by simpa using hsumR2)
  have hleL := tsum_le_of_sum_range_le hnnL hbdL
  have hleR2 := tsum_le_of_sum_range_le hnnR2 hbdR2
  have hleNat : ∑' n : ℕ, f (n : ℤ) ≤ 2 + ∫ x in Set.Ioi ((m₀ : ℝ) + 1), gaussKernel μ v x := by
    have hsplit := hsumNat.sum_add_tsum_nat_add 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hsplit
    have hf0 : f ((0 : ℕ) : ℤ) ≤ 1 := gaussKernel_le_one μ hv _
    have hf1 : f ((1 : ℕ) : ℤ) ≤ 1 := gaussKernel_le_one μ hv _
    linarith
  have hdisj : Disjoint (Set.Iic (m₀ : ℝ)) (Set.Ioi ((m₀ : ℝ) + 1)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [Set.mem_Iic.mp hx1, Set.mem_Ioi.mp hx2]
  have hint := integrable_gaussKernel μ hv
  have hunion : (∫ x in Set.Iic (m₀ : ℝ), gaussKernel μ v x) +
      (∫ x in Set.Ioi ((m₀ : ℝ) + 1), gaussKernel μ v x) ≤ √(2 * Real.pi * v) := by
    rw [← setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn,
      ← integral_gaussKernel μ v]
    exact setIntegral_le_integral hint (ae_of_all _ fun _ ↦ (gaussKernel_pos _ _ _).le)
  have hreindex : Real.gaussianLatticeSum μ (√v) = ∑' z : ℤ, f z := by
    rw [gaussianLatticeSum_sqrt_eq μ hv]
    exact ((Equiv.addLeft m₀).tsum_eq (fun k : ℤ ↦ gaussKernel μ v (k : ℝ))).symm
  rw [hreindex, tsum_of_nat_of_neg_add_one hsumNat hsumL]
  linarith

end DiscreteGaussianPartition

/-! ### 2. Non-Asymptotic Discrete Gaussian Entropy Upper Bounds on `ℤ` -/

section DiscreteGaussianEntropyBound

private lemma negMulLog_le_mul_neg_log_add_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Real.negMulLog a ≤ a * (-Real.log b) + b - a := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [hb.le]
  · have h := Real.negMulLog_le_one_sub_self (div_nonneg ha hb.le)
    rw [Real.negMulLog, Real.log_div ha_pos.ne' hb.ne'] at h
    have hmul := mul_le_mul_of_nonneg_left h hb.le
    have hid1 : b * (-(a / b) * (Real.log a - Real.log b)) =
        Real.negMulLog a - a * (-Real.log b) := by
      rw [Real.negMulLog]; field_simp [hb.ne']; ring
    have hid2 : b * (1 - a / b) = b - a := by field_simp [hb.ne']
    linarith

private lemma summable_sq_sub_mul_prob_int {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℤ} (hY : AEMeasurable Y P)
    (hY2 : MemLp (fun ω ↦ (Y ω : ℝ)) 2 P) (μ : ℝ) :
    Summable (fun k : ℤ ↦ ((k : ℝ) - μ) ^ 2 * (P.map Y).real {k}) ∧
      ∑' k : ℤ, ((k : ℝ) - μ) ^ 2 * (P.map Y).real {k} = ∫ ω, ((Y ω : ℝ) - μ) ^ 2 ∂P := by
  let Y' : Ω → ℤ := hY.mk Y
  have hY'_meas : Measurable Y' := hY.measurable_mk
  have hYY' : Y =ᵐ[P] Y' := hY.ae_eq_mk
  have hint_eq : ∫ ω, ((Y ω : ℝ) - μ) ^ 2 ∂P = ∫ ω, ((Y' ω : ℝ) - μ) ^ 2 ∂P :=
    integral_congr_ae (by filter_upwards [hYY'] with ω hω; simp [hω])
  have hint : Integrable (fun ω ↦ ((Y' ω : ℝ) - μ) ^ 2) P :=
    ((hY2.ae_eq (hYY'.fun_comp (fun k : ℤ ↦ (k : ℝ)))).sub (memLp_const μ)).integrable_sq
  have hlint_eq : ∫⁻ ω, ENNReal.ofReal (((Y' ω : ℝ) - μ) ^ 2) ∂P =
      ∑' k : ℤ, ENNReal.ofReal (((k : ℝ) - μ) ^ 2) * P (Y' ⁻¹' {k}) := by
    rw [← setLIntegral_univ, ← (by ext ω; simp : (⋃ k : ℤ, Y' ⁻¹' {k}) = Set.univ),
      lintegral_iUnion (fun k ↦ hY'_meas (measurableSet_singleton k))
        (fun j k hjk ↦ (Set.disjoint_singleton.2 hjk).preimage Y')]
    refine tsum_congr fun k ↦ ?_
    have hcongr : ∫⁻ ω in Y' ⁻¹' {k}, ENNReal.ofReal (((Y' ω : ℝ) - μ) ^ 2) ∂P =
        ∫⁻ _ in Y' ⁻¹' {k}, ENNReal.ofReal (((k : ℝ) - μ) ^ 2) ∂P := by
      refine setLIntegral_congr_fun (hY'_meas (measurableSet_singleton k)) fun ω hω ↦ ?_
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω; simp [hω]
    rw [hcongr, setLIntegral_const, mul_comm]
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)
  rw [hlint_eq] at hofReal
  have hsum_top : ∑' k : ℤ, ENNReal.ofReal (((k : ℝ) - μ) ^ 2) * P (Y' ⁻¹' {k}) ≠ ⊤ := by
    rw [← hofReal]; exact ENNReal.ofReal_ne_top
  have hterm : ∀ k : ℤ, (ENNReal.ofReal (((k : ℝ) - μ) ^ 2) * P (Y' ⁻¹' {k})).toReal =
      ((k : ℝ) - μ) ^ 2 * (P.map Y).real {k} := fun k ↦ by
    rw [Measure.map_congr hYY', ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
      Measure.real, Measure.map_apply hY'_meas (measurableSet_singleton k)]
  refine ⟨(ENNReal.summable_toReal hsum_top).congr hterm, ?_⟩
  have hto := congrArg ENNReal.toReal hofReal
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
    ENNReal.tsum_toReal_eq fun k ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)] at hto
  exact (tsum_congr hterm).symm.trans (hto.symm.trans hint_eq.symm)

/-- Summability and `tsum` representation of `(shannonEntropyRV Y P).toReal` for any
almost-everywhere measurable square-integrable integer random variable `Y : Ω → ℤ`. -/
theorem toReal_shannonEntropyRV_eq_tsum_int {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℤ} (hY : AEMeasurable Y P)
    (hY2 : MemLp (fun ω ↦ (Y ω : ℝ)) 2 P) :
    Summable (fun k : ℤ ↦ Real.negMulLog ((P.map Y).real {k})) ∧
      (shannonEntropyRV Y P).toReal = ∑' k : ℤ, Real.negMulLog ((P.map Y).real {k}) := by
  let Y' : Ω → ℤ := hY.mk Y
  have hYY' : Y =ᵐ[P] Y' := hY.ae_eq_mk
  have hne : shannonEntropyRV Y' P ≠ ⊤ := shannonEntropyRV_ne_top_of_memLp_two_int
    hY.measurable_mk (hY2.ae_eq (hYY'.fun_comp (fun k : ℤ ↦ (k : ℝ))))
  have hnn : ∀ k : ℤ, 0 ≤ Real.negMulLog ((P.map Y).real {k}) := fun k ↦
    Real.negMulLog_nonneg measureReal_nonneg (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one)
  have hsum_top : ∑' k : ℤ, ENNReal.ofReal (Real.negMulLog ((P.map Y).real {k})) ≠ ⊤ := by
    simpa [shannonEntropyRV_def, shannonEntropy_def, Measure.map_congr hYY'] using hne
  have hsummable : Summable (fun k : ℤ ↦ Real.negMulLog ((P.map Y).real {k})) :=
    (ENNReal.summable_toReal hsum_top).congr fun k ↦ ENNReal.toReal_ofReal (hnn k)
  refine ⟨hsummable, ?_⟩
  rw [shannonEntropyRV_def, shannonEntropy_def, ← ENNReal.ofReal_tsum_of_nonneg hnn hsummable,
    ENNReal.toReal_ofReal (tsum_nonneg hnn)]

/-- **Discrete Gaussian second-moment entropy bound on `ℤ` (`AEMeasurable` form)**: for any
`AEMeasurable` square-integrable `Y : Ω → ℤ`, `μ : ℝ`, and `v > 0`,
`(shannonEntropyRV Y P).toReal ≤ log (√(2 π v) + 2) + 𝔼[(Y - μ)^2] / (2 v)`. -/
theorem shannonEntropyRV_int_le_log_add_secondMoment_of_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℤ}
    (hY : AEMeasurable Y P) (hY2 : MemLp (fun ω ↦ (Y ω : ℝ)) 2 P)
    (μ : ℝ) {v : ℝ} (hv : 0 < v) :
    (shannonEntropyRV Y P).toReal ≤
      Real.log (√(2 * Real.pi * v) + 2) + (∫ ω, ((Y ω : ℝ) - μ) ^ 2 ∂P) / (2 * v) := by
  let s : ℝ := √v
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hv
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = v := Real.sq_sqrt hv.le
  let Z : ℝ := Real.gaussianLatticeSum μ s
  have hZ_pos : 0 < Z := Real.gaussianLatticeSum_pos μ hs_ne
  let dg : Measure ℤ := TauCeti.Probability.discreteGaussianMeasure μ s
  let p : ℤ → ℝ := fun k ↦ (P.map Y).real {k}
  let q : ℤ → ℝ := fun k ↦ dg.real {k}
  have hmap_prob : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).2 inferInstance
  have hp_sum : Summable p :=
    summable_real_singleton (P.map Y) (hasCountableSupport_of_countable _)
  have hp_one : ∑' k : ℤ, p k = 1 :=
    tsum_real_singleton_eq_one (P.map Y) (hasCountableSupport_of_countable _)
  have hq_eq : ∀ k : ℤ, q k = TauCeti.Probability.discreteGaussianWeightReal μ s k := fun k ↦
    TauCeti.Probability.discreteGaussianMeasure_real_singleton μ hs_pos k
  have hq_hasSum : HasSum q 1 :=
    (funext hq_eq) ▸ TauCeti.Probability.hasSum_discreteGaussianWeightReal μ hs_ne
  have hq_sum : Summable q := hq_hasSum.summable
  have hq_one : ∑' k : ℤ, q k = 1 := hq_hasSum.tsum_eq
  have hq_pos : ∀ k : ℤ, 0 < q k := fun k ↦ by
    rw [hq_eq]
    exact TauCeti.Probability.discreteGaussianWeightReal_pos μ hs_ne k
  obtain ⟨hmom_sum, hmom_eq⟩ := summable_sq_sub_mul_prob_int hY hY2 μ
  obtain ⟨hent_sum, hent_eq⟩ := toReal_shannonEntropyRV_eq_tsum_int hY hY2
  have hlog_q : ∀ k : ℤ, -Real.log (q k) = Real.log Z + ((k : ℝ) - μ) ^ 2 / (2 * v) :=
    fun k ↦ by
      rw [hq_eq, TauCeti.Probability.discreteGaussianWeightReal_def,
        Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp, hs_sq]
      ring
  have hrhs_eq : ∀ k : ℤ, p k * (-Real.log (q k)) + q k - p k =
      (Real.log Z - 1) * p k + (((k : ℝ) - μ) ^ 2 * p k) / (2 * v) + q k := fun k ↦ by
    rw [hlog_q k]; ring
  have hrhs_sum : Summable (fun k : ℤ ↦ p k * (-Real.log (q k)) + q k - p k) := by
    simp_rw [hrhs_eq]
    exact ((hp_sum.mul_left (Real.log Z - 1)).add (hmom_sum.div_const (2 * v))).add hq_sum
  have hpt : ∀ k : ℤ, Real.negMulLog (p k) ≤ p k * (-Real.log (q k)) + q k - p k := fun k ↦
    negMulLog_le_mul_neg_log_add_sub measureReal_nonneg (hq_pos k)
  calc (shannonEntropyRV Y P).toReal
    _ = ∑' k : ℤ, Real.negMulLog (p k) := hent_eq
    _ ≤ ∑' k : ℤ, (p k * (-Real.log (q k)) + q k - p k) :=
        Summable.tsum_le_tsum hpt hent_sum hrhs_sum
    _ = (Real.log Z - 1) * (∑' k : ℤ, p k) +
          (∑' k : ℤ, ((k : ℝ) - μ) ^ 2 * p k) / (2 * v) + ∑' k : ℤ, q k := by
        rw [tsum_congr hrhs_eq,
          Summable.tsum_add ((hp_sum.mul_left _).add (hmom_sum.div_const _)) hq_sum,
          Summable.tsum_add (hp_sum.mul_left _) (hmom_sum.div_const _),
          tsum_mul_left, tsum_div_const]
    _ = Real.log Z + (∫ ω, ((Y ω : ℝ) - μ) ^ 2 ∂P) / (2 * v) := by
        rw [hp_one, hmom_eq, hq_one]; ring
    _ ≤ Real.log (√(2 * Real.pi * v) + 2) + (∫ ω, ((Y ω : ℝ) - μ) ^ 2 ∂P) / (2 * v) := by
        linarith [Real.log_le_log hZ_pos (gaussianLatticeSum_sqrt_le μ hv)]

/-- **Discrete Gaussian second-moment entropy bound on `ℤ`**: for any measurable
square-integrable `Y : Ω → ℤ`, `μ : ℝ`, and `v > 0`,
`(shannonEntropyRV Y P).toReal ≤ log (√(2 π v) + 2) + 𝔼[(Y - μ)^2] / (2 v)`. -/
theorem shannonEntropyRV_int_le_log_add_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℤ} (hY : Measurable Y)
    (hY2 : MemLp (fun ω ↦ (Y ω : ℝ)) 2 P) (μ : ℝ) {v : ℝ} (hv : 0 < v) :
    (shannonEntropyRV Y P).toReal ≤
      Real.log (√(2 * Real.pi * v) + 2) + (∫ ω, ((Y ω : ℝ) - μ) ^ 2 ∂P) / (2 * v) :=
  shannonEntropyRV_int_le_log_add_secondMoment_of_aemeasurable hY.aemeasurable hY2 μ hv

private lemma log_sqrt_add_two_eq {v : ℝ} (hv : 0 < v) :
    Real.log (√(2 * Real.pi * v) + 2) =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * v) - 1 / 2 +
        Real.log (1 + 2 / √(2 * Real.pi * v)) := by
  have hsq_pos : 0 < √(2 * Real.pi * v) := Real.sqrt_pos.mpr (by positivity)
  have hprod : √(2 * Real.pi * v) + 2 = √(2 * Real.pi * v) * (1 + 2 / √(2 * Real.pi * v)) := by
    field_simp [hsq_pos.ne']
  have hlog2 : Real.log (2 * Real.pi * Real.exp 1 * v) = Real.log (2 * Real.pi * v) + 1 := by
    rw [show 2 * Real.pi * Real.exp 1 * v = (2 * Real.pi * v) * Real.exp 1 by ring,
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  rw [hprod, Real.log_mul hsq_pos.ne' (by positivity), Real.sqrt_eq_rpow,
    Real.log_rpow (by positivity), hlog2]
  ring

/-- **Discrete Gaussian `(1 / 2) log (2 π e v)` entropy bound on `ℤ` (`AEMeasurable` form)**:
whenever `Y : Ω → ℤ` is `AEMeasurable` with `𝔼[(Y - μ)^2] ≤ v` (`v > 0`),
`(shannonEntropyRV Y P).toReal ≤ (1 / 2) * log (2 π e v) + log (1 + 2 / √(2 π v))`. -/
theorem shannonEntropyRV_int_le_half_log_of_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℤ} (hY : AEMeasurable Y P)
    (hY2 : MemLp (fun ω ↦ (Y ω : ℝ)) 2 P) (μ : ℝ) {v : ℝ} (hv : 0 < v)
    (hvar : ∫ ω, ((Y ω : ℝ) - μ) ^ 2 ∂P ≤ v) :
    (shannonEntropyRV Y P).toReal ≤
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * v) +
        Real.log (1 + 2 / √(2 * Real.pi * v)) := by
  have h1 := shannonEntropyRV_int_le_log_add_secondMoment_of_aemeasurable hY hY2 μ hv
  have hdiv : (∫ ω, ((Y ω : ℝ) - μ) ^ 2 ∂P) / (2 * v) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
  linarith [log_sqrt_add_two_eq hv]

/-- **Discrete Gaussian `(1 / 2) log (2 π e v)` entropy bound on `ℤ`**: whenever `Y : Ω → ℤ`
is measurable with `𝔼[(Y - μ)^2] ≤ v` (`v > 0`),
`(shannonEntropyRV Y P).toReal ≤ (1 / 2) * log (2 π e v) + log (1 + 2 / √(2 π v))`. -/
theorem shannonEntropyRV_int_le_half_log {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℤ} (hY : Measurable Y)
    (hY2 : MemLp (fun ω ↦ (Y ω : ℝ)) 2 P) (μ : ℝ) {v : ℝ} (hv : 0 < v)
    (hvar : ∫ ω, ((Y ω : ℝ) - μ) ^ 2 ∂P ≤ v) :
    (shannonEntropyRV Y P).toReal ≤
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * v) +
        Real.log (1 + 2 / √(2 * Real.pi * v)) :=
  shannonEntropyRV_int_le_half_log_of_aemeasurable hY.aemeasurable hY2 μ hv hvar

/-- Specialization of `shannonEntropyRV_int_le_half_log` to a sequence `S : ℕ → Ω → ℤ` with
`∫ ω, ((S N ω : ℝ) - N * m)^2 ∂P = N * v₀` (`1 ≤ N`, `0 < v₀`). -/
theorem shannonEntropyRV_seq_le_half_log {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} {N : ℕ} (hN : 1 ≤ N)
    (hSN : Measurable (S N)) (hSN2 : MemLp (fun ω ↦ (S N ω : ℝ)) 2 P) {m v₀ : ℝ}
    (hv₀ : 0 < v₀) (hvar : ∫ ω, ((S N ω : ℝ) - (N : ℝ) * m) ^ 2 ∂P = (N : ℝ) * v₀) :
    (shannonEntropyRV (S N) P).toReal ≤
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * (N : ℝ) * v₀) +
        Real.log (1 + 2 / √(2 * Real.pi * (N : ℝ) * v₀)) := by
  simpa only [mul_assoc] using shannonEntropyRV_int_le_half_log hSN hSN2 ((N : ℝ) * m)
    (mul_pos (Nat.cast_pos.mpr hN) hv₀) hvar.le

end DiscreteGaussianEntropyBound

/-! ### 3. Concrete `[Nontrivial]` Witness -/

section ConcreteWitness

private noncomputable def boolUniformMeasure : Measure Bool :=
  ENNReal.ofReal (1 / 2) • Measure.dirac false +
    ENNReal.ofReal (1 / 2) • Measure.dirac true

private lemma boolUniformMeasure_isProbability : IsProbabilityMeasure boolUniformMeasure := by
  constructor
  simp only [boolUniformMeasure, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

private lemma integral_boolUniformMeasure (f : Bool → ℝ) :
    ∫ b : Bool, f b ∂boolUniformMeasure = (1 / 2 : ℝ) * f false + (1 / 2 : ℝ) * f true := by
  have h1 : IsFiniteMeasure (ENNReal.ofReal (1 / 2) • Measure.dirac false) :=
    (Measure.dirac false).smul_finite ENNReal.ofReal_ne_top
  have h2 : IsFiniteMeasure (ENNReal.ofReal (1 / 2) • Measure.dirac true) :=
    (Measure.dirac true).smul_finite ENNReal.ofReal_ne_top
  have hf_int : ∀ μ : Measure Bool, IsFiniteMeasure μ → Integrable f μ :=
    fun μ _ ↦ Integrable.of_finite
  dsimp only [boolUniformMeasure]
  rw [integral_add_measure (hf_int _ h1) (hf_int _ h2),
    integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (by norm_num)]

/-- Concrete `[Nontrivial]` witness on `Bool`: a uniform `{0, 1}`-valued random variable `Y`
satisfies `0 < Real.gaussianLatticeSum (1 / 2) (√(1 / 4)) ≤ √(2 π (1 / 4)) + 2`,
`IsProbabilityMeasure (TauCeti.Probability.discreteGaussianMeasure (1 / 2) (√(1 / 4)))`,
`𝔼[(Y - 1/2)^2] = 1/4`, and `(shannonEntropyRV Y P).toReal ≤ (1/2) log (2 π e (1/4)) +
log (1 + 2 / √(2 π (1/4)))`. -/
theorem discrete_gaussian_entropy_witness :
    Nontrivial Bool ∧
      0 < Real.gaussianLatticeSum (1 / 2) (√(1 / 4)) ∧
      Real.gaussianLatticeSum (1 / 2) (√(1 / 4)) ≤ √(2 * Real.pi * (1 / 4)) + 2 ∧
      IsProbabilityMeasure (TauCeti.Probability.discreteGaussianMeasure (1 / 2) (√(1 / 4))) ∧
      ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (Y : Bool → ℤ),
        Measurable Y ∧
        MemLp (fun b ↦ (Y b : ℝ)) 2 P ∧
        ∫ b, ((Y b : ℝ) - 1 / 2) ^ 2 ∂P = 1 / 4 ∧
        (shannonEntropyRV Y P).toReal ≤
          (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * (1 / 4)) +
            Real.log (1 + 2 / √(2 * Real.pi * (1 / 4))) := by
  let P : Measure Bool := boolUniformMeasure
  have _ : IsProbabilityMeasure P := boolUniformMeasure_isProbability
  let Y : Bool → ℤ := fun b ↦ if b then 1 else 0
  have hY : Measurable Y := fun _ _ ↦ trivial
  have hY2 : MemLp (fun b : Bool ↦ (Y b : ℝ)) 2 P := by
    refine MemLp.of_bound (measurable_from_top.comp hY).aestronglyMeasurable 2
      (ae_of_all _ fun b ↦ ?_)
    cases b <;> norm_num [Y]
  have hvar : ∫ b, ((Y b : ℝ) - 1 / 2) ^ 2 ∂P = 1 / 4 := by
    dsimp only [P]
    rw [integral_boolUniformMeasure]
    norm_num [Y]
  have hs_pos : 0 < √(1 / 4 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  exact ⟨inferInstance,
    Real.gaussianLatticeSum_pos (1 / 2) hs_pos.ne',
    gaussianLatticeSum_sqrt_le (1 / 2) (by norm_num),
    TauCeti.Probability.isProbabilityMeasure_discreteGaussianMeasure (1 / 2) hs_pos,
    P, inferInstance, Y, hY, hY2, hvar,
    shannonEntropyRV_int_le_half_log hY hY2 (1 / 2) (by norm_num) hvar.le⟩

end ConcreteWitness

end InformationTheory
end
