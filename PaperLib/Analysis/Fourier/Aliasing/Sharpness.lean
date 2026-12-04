module

public import PaperLib.Analysis.Fourier.Aliasing.Basic
public import PaperLib.Analysis.Fourier.Aliasing.MultiDeriv
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.LatticePartition

/-!
# Sharpness of the Sobolev Threshold `Fintype.card ι < ϱ`

This module proves that the strict inequality `Fintype.card ι < ϱ` in the distributional
`W^{ϱ,1}` Fourier aliasing theorem cannot be weakened to `ϱ ≤ Fintype.card ι`, even for
compactly supported continuous functions in `L^2 ∩ W^{1,1}`:

* `MeasureTheory.exists_sharpness_aliasing_of_le_finrank`: constructs a concrete continuous,
  compactly supported `u : ℝ → ℂ` in `L^2(ℝ)` with an integrable distributional first derivative
  `g` (`HasDistributionalMultiDeriv b₁ u (fun _ ↦ 1) g`) such that the dual-lattice series
  `j ↦ continuousFourierPhys u (latticePoint b₁ (2π) j)` fails to be summable, and
  `semiDiscreteFourier b₁ u 1 0 = 1 ≠ 0 = ∑' j, continuousFourierPhys u (latticePoint b₁ (2π) j)`.
* `MeasureTheory.exists_sharpness_aliasing_euclidean_of_pos`: lifts the 1D construction to
  `EuclideanSpace ℝ (Fin d)` for every `1 ≤ d` (`d ≥ 1`), showing sharpness for `ϱ = 1 ≤ d` in
  every positive dimension.

## Construction overview

We form an `L^1`-convergent weighted series of `1`-periodic Fejér kernels
`fejerKernel (2 ^ (k^3 + 1))` with weights `(k + 1)^{-2}`, subtract its unit-period mean `m₀` to
obtain a zero-mean `1`-periodic `L^1_loc(ℝ)` function `G₀`, and take its primitive
`F x = ∫ t in 0..x, G₀ t`. Then `F` is continuous, `1`-periodic, vanishes on `ℤ`, has weak
derivative `G₀`, and has Fourier coefficients satisfying a `k^3 / (k + 1)^2` dyadic harmonic
lower bound so `∑' n, ‖F̂(n)‖ = ∞`. Multiplying `F + 1` by the smooth compactly supported unit
bump `TauCeti.latticeBump₁` yields `u ∈ C_c(ℝ) ∩ L^2(ℝ) ∩ W^{1,1}(ℝ)` with `u(0) = 1`, `u(m) = 0`
for `m ∈ ℤ \ {0}`, and `continuousFourierPhys u (2π n) = ∫_0^1 (F x + 1) e^{-2π i n x} dx`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Module Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace MeasureTheory

section FejerCounterexample

private def fejerKernel (N : ℕ) (x : ℝ) : ℝ :=
  (N : ℝ)⁻¹ *
    ‖∑ j ∈ Finset.range N, Complex.exp (2 * Real.pi * (j : ℂ) * (x : ℂ) * Complex.I)‖ ^ 2

private lemma fejerKernel_nonneg (N : ℕ) (x : ℝ) : 0 ≤ fejerKernel N x := by
  unfold fejerKernel
  positivity

private lemma fejerKernel_continuous (N : ℕ) : Continuous (fejerKernel N) := by
  have hcs : ∀ m : ℕ, Continuous fun x : ℝ ↦
      ∑ j ∈ Finset.range m, Complex.exp (2 * Real.pi * (j : ℂ) * (x : ℂ) * Complex.I) := by
    intro m
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact continuous_const
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (Complex.continuous_exp.comp (by fun_prop))
  unfold fejerKernel
  exact continuous_const.mul ((continuous_norm.comp (hcs N)).pow 2)

private lemma fejerKernel_add_one (N : ℕ) (x : ℝ) : fejerKernel N (x + 1) = fejerKernel N x := by
  dsimp only [fejerKernel]
  congr 3
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : 2 * (Real.pi : ℂ) * (j : ℂ) * ((x + 1 : ℝ) : ℂ) * Complex.I =
      2 * (Real.pi : ℂ) * (j : ℂ) * (x : ℂ) * Complex.I +
        (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [heq, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private lemma integral_cexp_two_pi_mul_int (k : ℤ) :
    ∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * (k : ℂ) * (x : ℂ) * Complex.I) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    let c : ℂ := 2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I
    have hc0 : c ≠ 0 := by
      simp [c, Real.pi_ne_zero, hk, Complex.I_ne_zero]
    have hderiv (x : ℝ) : HasDerivAt (fun t : ℝ ↦ c⁻¹ * Complex.exp (c * (t : ℂ)))
        (Complex.exp (c * (x : ℂ))) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h2 : HasDerivAt (fun t : ℝ ↦ c⁻¹ * Complex.exp (c * (t : ℂ)))
          (c⁻¹ * (Complex.exp (c * (x : ℂ)) * c)) x :=
        ((Complex.hasDerivAt_exp (c * (x : ℂ))).comp x h1).const_mul c⁻¹
      convert h2 using 1
      rw [mul_comm (Complex.exp _) c, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
    have heq : (fun x : ℝ ↦ Complex.exp (2 * (Real.pi : ℂ) * (k : ℂ) * (x : ℂ) * Complex.I)) =
        fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) := by
      ext x; congr 1; simp only [c]; ring
    have hc_int : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))) volume 0 1 :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x) hc_int]
    have h1 : Complex.exp c = 1 := by
      have : c = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        simp [c]; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp [h1]

private lemma integral_fejerKernel_mul_cexp (N : ℕ) (_hN : 0 < N) (n : ℕ) :
    ∫ x in (0 : ℝ)..1, (fejerKernel N x : ℂ) *
        Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I)) =
      if n ≤ N then (((N - n : ℕ) : ℂ) / (N : ℂ)) else 0 := by
  have hcast (x : ℝ) : (fejerKernel N x : ℂ) =
      (N : ℂ)⁻¹ *
        ((∑ j ∈ Finset.range N, Complex.exp (2 * Real.pi * (j : ℂ) * (x : ℂ) * Complex.I)) *
          ∑ l ∈ Finset.range N, Complex.exp (-(2 * Real.pi * (l : ℂ) * (x : ℂ) * Complex.I))) := by
    let S := ∑ j ∈ Finset.range N, Complex.exp (2 * Real.pi * (j : ℂ) * (x : ℂ) * Complex.I)
    have hnormSq : ((‖S‖ : ℂ) ^ 2) = S * starRingEnd ℂ S := by
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    have hconj : starRingEnd ℂ S =
        ∑ l ∈ Finset.range N, Complex.exp (-(2 * Real.pi * (l : ℂ) * (x : ℂ) * Complex.I)) := by
      simp only [S, map_sum, ← Complex.exp_conj]
      refine Finset.sum_congr rfl fun l _ ↦ congrArg Complex.exp ?_
      simp [Complex.conj_ofReal, map_ofNat, mul_comm]
    dsimp only [fejerKernel]
    push_cast
    rw [hnormSq, hconj]
  have hsum_eq (x : ℝ) : (fejerKernel N x : ℂ) *
      Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I)) =
      (N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N,
        Complex.exp (2 * Real.pi * ((j : ℤ) - l - n : ℤ) * (x : ℂ) * Complex.I) := by
    rw [hcast x, mul_assoc, Finset.sum_mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hsum_eq]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · have hinner (j : ℕ) : (∫ x in (0 : ℝ)..1, ∑ l ∈ Finset.range N,
        Complex.exp (2 * Real.pi * (((j : ℤ) - l - n : ℤ) : ℂ) * (x : ℂ) * Complex.I)) =
        ∑ l ∈ Finset.range N, (if (j : ℤ) - l - n = 0 then (1 : ℂ) else 0) := by
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun l _ ↦ integral_cexp_two_pi_mul_int _
      · intro l _
        exact (Complex.continuous_exp.comp (by fun_prop)).intervalIntegrable 0 1
    simp_rw [hinner]
    by_cases hn : n ≤ N
    · simp only [hn, ↓reduceIte]
      have hcount : ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N,
          (if (j : ℤ) - l - n = 0 then (1 : ℂ) else 0) = ((N - n : ℕ) : ℂ) := by
        rw [Finset.sum_comm]
        have hrow (l : ℕ) : (∑ j ∈ Finset.range N,
            if (j : ℤ) - l - n = 0 then (1 : ℂ) else 0) =
            if l + n < N then 1 else 0 := by
          have heq : (fun j : ℕ ↦ if (j : ℤ) - l - n = 0 then (1 : ℂ) else 0) =
              fun j : ℕ ↦ if j = l + n then 1 else 0 := by
            ext j
            by_cases hj : j = l + n
            · subst hj; simp
            · have hne : (j : ℤ) - l - n ≠ 0 := by omega
              simp [hj, hne]
          simp_rw [heq, Finset.sum_ite_eq', Finset.mem_range]
        simp_rw [hrow]
        have hfilt : (Finset.range N).filter (fun l ↦ l + n < N) = Finset.range (N - n) := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [← Finset.sum_filter, hfilt]
        simp
      rw [hcount, inv_mul_eq_div]
    · simp only [hn, ↓reduceIte]
      have hzero : ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N,
          (if (j : ℤ) - l - n = 0 then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun l _ ↦ ?_
        rw [Finset.mem_range] at hj
        have hne : (j : ℤ) - l - n ≠ 0 := by omega
        simp [hne]
      rw [hzero, mul_zero]
  · intro j _
    exact (by fun_prop : Continuous fun x : ℝ ↦ ∑ l ∈ Finset.range N,
      Complex.exp (2 * Real.pi * (((j : ℤ) - l - n : ℤ) : ℂ) * (x : ℂ) *
        Complex.I)).intervalIntegrable 0 1

private def fejerSeriesTerm (k : ℕ) (x : ℝ) : ℝ :=
  ((k + 1 : ℝ) ^ 2)⁻¹ * fejerKernel (2 ^ (k ^ 3 + 1)) x

private lemma fejerSeriesTerm_nonneg (k : ℕ) (x : ℝ) : 0 ≤ fejerSeriesTerm k x :=
  mul_nonneg (by positivity) (fejerKernel_nonneg _ _)

private lemma fejerSeriesTerm_continuous (k : ℕ) : Continuous (fejerSeriesTerm k) :=
  continuous_const.mul (fejerKernel_continuous _)

private lemma fejerSeriesTerm_add_one (k : ℕ) (x : ℝ) :
    fejerSeriesTerm k (x + 1) = fejerSeriesTerm k x := by
  simp [fejerSeriesTerm, fejerKernel_add_one]

private def fejerSeriesENN (x : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (fejerSeriesTerm k x)

private def fejerSeriesReal (x : ℝ) : ℝ :=
  (fejerSeriesENN x).toReal

private lemma fejerSeriesReal_nonneg (x : ℝ) : 0 ≤ fejerSeriesReal x :=
  ENNReal.toReal_nonneg

private lemma fejerSeriesReal_add_one (x : ℝ) :
    fejerSeriesReal (x + 1) = fejerSeriesReal x := by
  simp [fejerSeriesReal, fejerSeriesENN, fejerSeriesTerm_add_one]

private lemma fejerSeriesReal_measurable : Measurable fejerSeriesReal := by
  refine ENNReal.measurable_toReal.comp ?_
  exact Measurable.tsum fun k ↦ (fejerSeriesTerm_continuous k).measurable.ennreal_ofReal

private lemma summable_inv_succ_sq : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2)⁻¹ := by
  have hs := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
  have h1 : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2)⁻¹ :=
    (hs.comp_injective Nat.succ_injective).congr fun k ↦ by
      simp [Function.comp_apply, Nat.cast_succ]
  exact h1

private lemma integral_fejerKernel_unit (N : ℕ) (hN : 0 < N) :
    ∫ x in (0 : ℝ)..1, fejerKernel N x = 1 := by
  have hc := integral_fejerKernel_mul_cexp N hN 0
  have h1 : (if 0 ≤ N then ((N - 0 : ℕ) : ℂ) / (N : ℂ) else 0) = 1 := by
    simp [hN.ne']
  rw [h1] at hc
  simp only [Nat.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one] at hc
  have hre := congrArg Complex.re hc
  have hre_int := Complex.reCLM.intervalIntegral_comp_comm (μ := volume)
    ((Complex.continuous_ofReal.comp (fejerKernel_continuous N)).intervalIntegrable 0 1)
  simp only [Complex.reCLM_apply, Function.comp_apply, Complex.ofReal_re,
    Complex.one_re] at hre_int hre
  rwa [hre_int]

private lemma lintegral_fejerSeriesENN_Ioc :
    ∫⁻ x in Set.Ioc (0 : ℝ) 1, fejerSeriesENN x < ⊤ := by
  have hm (k : ℕ) : Measurable fun x : ℝ ↦ ENNReal.ofReal (fejerSeriesTerm k x) :=
    (fejerSeriesTerm_continuous k).measurable.ennreal_ofReal
  dsimp only [fejerSeriesENN]
  have htsum : (∫⁻ x in Set.Ioc (0 : ℝ) 1, ∑' k : ℕ, ENNReal.ofReal (fejerSeriesTerm k x)) =
      ∑' k : ℕ, ∫⁻ x in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (fejerSeriesTerm k x) :=
    lintegral_tsum fun k ↦ (hm k).aemeasurable
  rw [htsum]
  have hterm (k : ℕ) :
      ∫⁻ x in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (fejerSeriesTerm k x) =
        ENNReal.ofReal ((k + 1 : ℝ) ^ 2)⁻¹ := by
    have hint : IntegrableOn (fejerSeriesTerm k) (Set.Ioc 0 1) volume :=
      (fejerSeriesTerm_continuous k).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall (fejerSeriesTerm_nonneg k))]
    have h1 : ∫ x in Set.Ioc (0 : ℝ) 1, fejerSeriesTerm k x =
        ((k + 1 : ℝ) ^ 2)⁻¹ * ∫ x in (0 : ℝ)..1, fejerKernel (2 ^ (k ^ 3 + 1)) x := by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      simp [fejerSeriesTerm, intervalIntegral.integral_const_mul]
    rw [h1, integral_fejerKernel_unit _ (by positivity), mul_one]
  simp_rw [hterm]
  exact ENNReal.tsum_coe_ne_top_iff_summable.mpr (by
    simpa [Real.toNNReal_coe] using summable_inv_succ_sq.toNNReal) |>.lt_top

private lemma integrableOn_fejerSeriesReal_Ioc :
    IntegrableOn fejerSeriesReal (Set.Ioc (0 : ℝ) 1) volume := by
  refine ⟨fejerSeriesReal_measurable.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine (lintegral_mono fun x ↦ ?_).trans_lt lintegral_fejerSeriesENN_Ioc
  rw [Real.eNorm_of_nonneg (fejerSeriesReal_nonneg x)]
  exact ENNReal.ofReal_toReal_le

private lemma integral_fejerSeriesReal_mul_eq (ψ : ℝ → ℂ) (hψ : Continuous ψ) :
    ∫ x in (0 : ℝ)..1, (fejerSeriesReal x : ℂ) * ψ x =
      ∑' k : ℕ, ∫ x in (0 : ℝ)..1, (fejerSeriesTerm k x : ℂ) * ψ x := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hae : ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      fejerSeriesENN x ≠ ⊤ := by
    have hlt := ae_lt_top (Measurable.tsum fun k ↦
      (fejerSeriesTerm_continuous k).measurable.ennreal_ofReal) lintegral_fejerSeriesENN_Ioc.ne
    filter_upwards [hlt] with x hx
    exact hx.ne
  have hae_eq : ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      (fejerSeriesReal x : ℂ) * ψ x = ∑' k : ℕ, (fejerSeriesTerm k x : ℂ) * ψ x := by
    filter_upwards [hae] with x hx
    have hsum_nn : Summable fun k : ℕ ↦ (fejerSeriesTerm k x).toNNReal :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp hx
    have hsum_k : Summable fun k : ℕ ↦ fejerSeriesTerm k x := by
      refine (NNReal.summable_coe.mpr hsum_nn).congr fun k ↦ ?_
      exact Real.coe_toNNReal _ (fejerSeriesTerm_nonneg k x)
    have hreal_eq : fejerSeriesReal x = ∑' k : ℕ, fejerSeriesTerm k x := by
      dsimp only [fejerSeriesReal, fejerSeriesENN]
      rw [ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.ofReal_ne_top]
      simp [ENNReal.toReal_ofReal (fejerSeriesTerm_nonneg _ x)]
    have hofReal : ((∑' k : ℕ, fejerSeriesTerm k x : ℝ) : ℂ) =
        ∑' k : ℕ, (fejerSeriesTerm k x : ℂ) := by
      change Complex.ofRealCLM (∑' k : ℕ, fejerSeriesTerm k x) = _
      rw [Complex.ofRealCLM.map_tsum hsum_k]
      rfl
    rw [hreal_eq, hofReal, ← tsum_mul_right]
  rw [integral_congr_ae hae_eq]
  have hf_meas (k : ℕ) :
      AEStronglyMeasurable (fun x : ℝ ↦ (fejerSeriesTerm k x : ℂ) * ψ x)
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ((Complex.continuous_ofReal.comp (fejerSeriesTerm_continuous k)).mul hψ).aestronglyMeasurable
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuousOn
  have htsum_enorm : ∑' k : ℕ,
      ∫⁻ x in Set.Ioc (0 : ℝ) 1, ‖(fejerSeriesTerm k x : ℂ) * ψ x‖ₑ ≠ ⊤ := by
    have hbd (k : ℕ) :
        ∫⁻ x in Set.Ioc (0 : ℝ) 1, ‖(fejerSeriesTerm k x : ℂ) * ψ x‖ₑ ≤
          ENNReal.ofReal (|M| * ((k + 1 : ℝ) ^ 2)⁻¹) := by
      have hint : IntegrableOn (fun x : ℝ ↦ (fejerSeriesTerm k x : ℂ) * ψ x)
          (Set.Ioc 0 1) volume :=
        ((Complex.continuous_ofReal.comp (fejerSeriesTerm_continuous k)).mul hψ
          ).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hterm_le : ∫ x in Set.Ioc (0 : ℝ) 1, ‖(fejerSeriesTerm k x : ℂ) * ψ x‖ ≤
          |M| * ((k + 1 : ℝ) ^ 2)⁻¹ := by
        have h1 : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
            ‖(fejerSeriesTerm k x : ℂ) * ψ x‖ ≤ |M| * fejerSeriesTerm k x := by
          intro x hx
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fejerSeriesTerm_nonneg k x)]
          have hMx : ‖ψ x‖ ≤ |M| := (hM x (Set.Ioc_subset_Icc_self hx)).trans (le_abs_self M)
          nlinarith [fejerSeriesTerm_nonneg k x]
        have h2 : IntegrableOn (fun x ↦ |M| * fejerSeriesTerm k x) (Set.Ioc 0 1) volume :=
          ((fejerSeriesTerm_continuous k).const_mul |M|).continuousOn.integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self
        refine (setIntegral_mono_on hint.norm h2 measurableSet_Ioc h1).trans_eq ?_
        rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one]
        have h3 : ∫ x in (0 : ℝ)..1, fejerSeriesTerm k x = ((k + 1 : ℝ) ^ 2)⁻¹ := by
          rw [show fejerSeriesTerm k = fun x ↦
              ((k + 1 : ℝ) ^ 2)⁻¹ * fejerKernel (2 ^ (k ^ 3 + 1)) x from rfl,
            intervalIntegral.integral_const_mul,
            integral_fejerKernel_unit (2 ^ (k ^ 3 + 1)) (by positivity), mul_one]
        rw [h3]
      calc ∫⁻ x in Set.Ioc (0 : ℝ) 1, ‖(fejerSeriesTerm k x : ℂ) * ψ x‖ₑ
          = ENNReal.ofReal (∫ x in Set.Ioc (0 : ℝ) 1, ‖(fejerSeriesTerm k x : ℂ) * ψ x‖) := by
            simp_rw [← ofReal_norm]
            exact (ofReal_integral_eq_lintegral_ofReal hint.norm
              (.of_forall fun _ ↦ norm_nonneg _)).symm
        _ ≤ ENNReal.ofReal (|M| * ((k + 1 : ℝ) ^ 2)⁻¹) := ENNReal.ofReal_le_ofReal hterm_le
    refine ne_of_lt ((tsum_le_tsum hbd).trans_lt ?_)
    exact (ENNReal.tsum_coe_ne_top_iff_summable.mpr (by
      simpa using (summable_inv_succ_sq.mul_left |M|).toNNReal)).lt_top
  rw [integral_tsum hf_meas htsum_enorm]
  refine tsum_congr fun k ↦ ?_
  rw [intervalIntegral.integral_of_le zero_le_one]

private lemma locallyIntegrable_of_periodic {f : ℝ → ℝ} (hf_per : ∀ x, f (x + 1) = f x)
    (hf_int : IntegrableOn f (Set.Ioc 0 1) volume) : LocallyIntegrable f volume := by
  have hf_int_m (m : ℤ) : IntegrableOn f (Set.Ioc (m : ℝ) ((m : ℝ) + 1)) volume := by
    have hper_m : ∀ x : ℝ, f (x + m) = f x := by
      intro x
      induction m using Int.induction_on with
      | zero => simp
      | succ k ih =>
        have : x + ((k + 1 : ℤ) : ℝ) = (x + (k : ℝ)) + 1 := by push_cast; ring
        rw [this, hf_per]
        exact ih
      | pred k ih =>
        have : x + ((-k - 1 : ℤ) : ℝ) + 1 = x + (-k : ℤ) := by push_cast; ring
        rw [← hf_per (x + ((-k - 1 : ℤ) : ℝ)), this]
        exact ih
    have hpre : (fun x ↦ x + (m : ℝ)) ⁻¹' Set.Ioc (m : ℝ) ((m : ℝ) + 1) = Set.Ioc 0 1 := by
      ext x; simp [Set.mem_Ioc]
    rw [← (measurePreserving_add_right volume (m : ℝ)).integrableOn_comp_preimage
      (Homeomorph.addRight (m : ℝ)).measurableEmbedding]
    simpa [Function.comp_def, hper_m, hpre] using hf_int
  intro x
  refine ⟨Set.Icc ((Int.floor x : ℝ) - 1) ((Int.floor x : ℝ) + 2),
    Icc_mem_nhds (by linarith [Int.floor_le x]) (by linarith [Int.lt_floor_add_one x]), ?_⟩
  have hsub : Set.Icc ((Int.floor x : ℝ) - 1) ((Int.floor x : ℝ) + 2) ⊆
      Set.Ioc ((Int.floor x - 2 : ℤ) : ℝ) (((Int.floor x - 2 : ℤ) : ℝ) + 1) ∪
      Set.Ioc ((Int.floor x - 1 : ℤ) : ℝ) (((Int.floor x - 1 : ℤ) : ℝ) + 1) ∪
      Set.Ioc ((Int.floor x : ℤ) : ℝ) (((Int.floor x : ℤ) : ℝ) + 1) ∪
      Set.Ioc ((Int.floor x + 1 : ℤ) : ℝ) (((Int.floor x + 1 : ℤ) : ℝ) + 1) := by
    intro y ⟨hy1, hy2⟩
    by_cases h0 : y ≤ (Int.floor x : ℝ) - 1
    · left; left; left; push_cast; exact ⟨by linarith, by linarith⟩
    · by_cases h1 : y ≤ Int.floor x
      · left; left; right; push_cast; exact ⟨by linarith, by linarith⟩
      · by_cases h2 : y ≤ (Int.floor x : ℝ) + 1
        · left; right; exact ⟨not_le.mp h1, h2⟩
        · right; push_cast; exact ⟨not_le.mp h2, by linarith⟩
  exact ((((hf_int_m _).union (hf_int_m _)).union (hf_int_m _)).union
    (hf_int_m _)).mono_set hsub

private lemma sum_inv_Icc_two_pow_ge (M : ℕ) :
    (M : ℝ) / 2 ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ M), (n : ℝ)⁻¹ := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (M + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ M) ∪ Finset.Icc (2 ^ M + 1) (2 ^ (M + 1)) := by
      ext n
      simp only [Finset.mem_union, Finset.mem_Icc]
      have hpow : 1 ≤ 2 ^ M := Nat.one_le_two_pow
      have hpow2 : 2 ^ M ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ M)
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ M)) (Finset.Icc (2 ^ M + 1) (2 ^ (M + 1))) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hblock : (1 / 2 : ℝ) ≤ ∑ n ∈ Finset.Icc (2 ^ M + 1 : ℕ) (2 ^ (M + 1)), (n : ℝ)⁻¹ := by
      have hle (n : ℕ) (hn : n ∈ Finset.Icc (2 ^ M + 1 : ℕ) (2 ^ (M + 1))) :
          ((2 ^ (M + 1) : ℕ) : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ := by
        rw [Finset.mem_Icc] at hn
        exact inv_anti₀ (by exact_mod_cast Nat.pos_of_ne_zero (by omega)) (by exact_mod_cast hn.2)
      have hcard : (Finset.Icc (2 ^ M + 1 : ℕ) (2 ^ (M + 1))).card = 2 ^ M := by
        rw [Nat.card_Icc, pow_succ]; omega
      calc (1 / 2 : ℝ) = ((2 ^ M : ℕ) : ℝ) * ((2 ^ (M + 1) : ℕ) : ℝ)⁻¹ := by
            push_cast [pow_succ]; field_simp
        _ = ∑ _n ∈ Finset.Icc (2 ^ M + 1 : ℕ) (2 ^ (M + 1)), ((2 ^ (M + 1) : ℕ) : ℝ)⁻¹ := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Finset.Icc (2 ^ M + 1 : ℕ) (2 ^ (M + 1)), (n : ℝ)⁻¹ := Finset.sum_le_sum hle
    have hcast : ((M + 1 : ℕ) : ℝ) / 2 = (M : ℝ) / 2 + 1 / 2 := by push_cast; ring
    linarith

private lemma latticeBump1_add_sub_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    TauCeti.latticeBump₁ (t - 1) + TauCeti.latticeBump₁ t = 1 := by
  rw [TauCeti.latticeBump₁_def, TauCeti.latticeBump₁_def]
  have h1 : Real.smoothTransition (t - 1 + 1) = Real.smoothTransition t := by ring_nf
  have h2 : Real.smoothTransition (t + 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have h3 : Real.smoothTransition (t - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [h1, h2, h3]
  ring

private lemma integral_latticeBump1_mul_periodic {ψ : ℝ → ℂ} (hψ_cont : Continuous ψ)
    (hψ_per : ∀ x, ψ (x + 1) = ψ x) :
    ∫ x : ℝ, (TauCeti.latticeBump₁ x : ℂ) * ψ x = ∫ x in (0 : ℝ)..1, ψ x := by
  let χ := TauCeti.latticeBump₁
  have hzero_out : ∀ x ∉ Set.Ioc (-1 : ℝ) 1, (χ x : ℂ) * ψ x = 0 := by
    intro x hx
    simp only [Set.mem_Ioc, not_and, not_le] at hx
    have h1 : 1 ≤ |x| := by
      by_cases hle : x ≤ -1
      · exact le_trans (by linarith) (neg_le_abs x)
      · exact le_trans (by linarith [hx (lt_of_not_ge hle)]) (le_abs_self x)
    simp [χ, TauCeti.latticeBump₁_eq_zero_of_one_le_abs h1]
  have hcont_f : Continuous fun x : ℝ ↦ (χ x : ℂ) * ψ x :=
    (Complex.continuous_ofReal.comp (TauCeti.contDiff_latticeBump₁ (k := 0)).continuous).mul hψ_cont
  have hIoc_eq : ∫ x : ℝ, (χ x : ℂ) * ψ x = ∫ x in (-1 : ℝ)..1, (χ x : ℂ) * ψ x := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out).symm
  rw [hIoc_eq, ← intervalIntegral.integral_add_adjacent_intervals
    (hcont_f.intervalIntegrable (-1) 0) (hcont_f.intervalIntegrable 0 1)]
  have hshift := intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ (χ x : ℂ) * ψ x) 1
    (a := 0) (b := 1)
  simp only [zero_sub, sub_self] at hshift
  rw [← hshift, ← intervalIntegral.integral_add]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hper' : ψ (t - 1) = ψ t := by simpa using (hψ_per (t - 1)).symm
    rw [hper', ← add_mul]
    have hsum1 : ((χ (t - 1) : ℂ) + (χ t : ℂ)) = 1 := by
      exact_mod_cast latticeBump1_add_sub_one ht.1 ht.2
    rw [hsum1, one_mul]
  · exact (hcont_f.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 1
  · exact hcont_f.intervalIntegrable 0 1

private lemma Ioc_inter_Ici_ae_eq_Ioc {a b t : ℝ} (ht : t ∈ Set.Ioc a b) :
    (Set.Ioc a b ∩ Set.Ici t : Set ℝ) =ᵐ[volume] Set.Ioc t b := by
  refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
  · have hsub : (Set.Ioc a b ∩ Set.Ici t) \ Set.Ioc t b ⊆ {t} := by
      intro x hx
      rcases hx with ⟨⟨⟨_, hx1⟩, htx⟩, hx2⟩
      simp only [Set.mem_Ioc, not_and, not_le] at hx2
      have hxt : x ≤ t := by
        by_contra hlt
        exact absurd hx1 (not_le.mpr (hx2 (lt_of_not_ge hlt)))
      exact Set.mem_singleton_iff.mpr (le_antisymm hxt htx)
    exact measure_mono_null hsub (measure_singleton t)
  · have hsub : Set.Ioc t b \ (Set.Ioc a b ∩ Set.Ici t) = ∅ := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_inter_iff, Set.mem_Ici,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, h2⟩, hnot⟩
      exact hnot ⟨⟨ht.1.trans h1, h2⟩, h1.le⟩
    simp [hsub]

private lemma continuous_deriv_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (deriv f) := by
  have h : deriv f = fun x ↦ fderiv ℝ f x 1 := funext fun x ↦ by
    have hd := (hf.differentiable one_ne_zero x).hasDerivAt
    rw [hd.hasFDerivAt.fderiv]
    simp
  rw [h]
  exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Full 1D sharpness witness exposing pointwise integer-lattice values and non-summability
along `ℕ` for lifting to arbitrary positive dimensions. -/
theorem exists_sharpness_1d_witness :
    let b₁ := OrthonormalBasis.singleton (Fin 1) ℝ
    ∃ u g : ℝ → ℂ, Continuous u ∧ HasCompactSupport u ∧ Integrable u volume ∧
      MemLp u 2 volume ∧ HasDistributionalMultiDeriv b₁ u (fun _ ↦ 1) g ∧
      Integrable g volume ∧ u 0 = 1 ∧ (∀ m : ℤ, m ≠ 0 → u (m : ℝ) = 0) ∧
      ¬ Summable (fun n : ℕ ↦
        continuousFourierPhys u (latticePoint b₁ (2 * Real.pi) (fun _ ↦ (n : ℤ)))) ∧
      ¬ Summable (fun j : Fin 1 → ℤ ↦
        continuousFourierPhys u (latticePoint b₁ (2 * Real.pi) j)) ∧
      semiDiscreteFourier b₁ u 1 0 ≠
        ∑' j : Fin 1 → ℤ, continuousFourierPhys u (latticePoint b₁ (2 * Real.pi) j) := by
  let b₁ := OrthonormalBasis.singleton (Fin 1) ℝ
  let m₀ : ℝ := ∫ x in (0 : ℝ)..1, fejerSeriesReal x
  let G₀ : ℝ → ℝ := fun x ↦ fejerSeriesReal x - m₀
  have hG₀_per (x : ℝ) : G₀ (x + 1) = G₀ x := by
    simp [G₀, fejerSeriesReal_add_one]
  have hG₀_loc : LocallyIntegrable G₀ volume := by
    have hG_loc : LocallyIntegrable fejerSeriesReal volume :=
      locallyIntegrable_of_periodic fejerSeriesReal_add_one integrableOn_fejerSeriesReal_Ioc
    exact hG_loc.sub (locallyIntegrable_const m₀)
  have hG₀_ii (a b : ℝ) : IntervalIntegrable G₀ volume a b :=
    (hG₀_loc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hG₀_Icc (a b : ℝ) : IntegrableOn G₀ (Set.Icc a b) volume :=
    hG₀_loc.integrableOn_isCompact isCompact_Icc
  have hG₀_mean : ∫ x in (0 : ℝ)..1, G₀ x = 0 := by
    rw [intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        integrableOn_fejerSeriesReal_Ioc) intervalIntegrable_const]
    simp [m₀]
  let F : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, G₀ t
  have hF_cont : Continuous F :=
    intervalIntegral.continuous_primitive hG₀_ii 0
  have hF_per (x : ℝ) : F (x + 1) = F x := by
    dsimp only [F]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hG₀_ii 0 1) (hG₀_ii 1 (x + 1)),
      hG₀_mean, zero_add]
    have hshift := intervalIntegral.integral_comp_add_right G₀ 1 (a := 0) (b := x)
    simp only [zero_add, hG₀_per] at hshift
    exact hshift.symm
  have hF_int (m : ℤ) : F (m : ℝ) = 0 := by
    induction m using Int.induction_on with
    | zero => simp [F]
    | succ k ih =>
      have : ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [this, hF_per]
      exact ih
    | pred k ih =>
      have : ((-k - 1 : ℤ) : ℝ) + 1 = (-k : ℤ) := by push_cast; ring
      rw [← hF_per, this]
      exact ih
  have hF_fourier (n : ℕ) (hn : 1 ≤ n) :
      ∫ x in (0 : ℝ)..1, (F x : ℂ) *
          Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I)) =
        (2 * Real.pi * (n : ℂ) * Complex.I)⁻¹ *
          ∫ t in (0 : ℝ)..1, (G₀ t : ℂ) *
            Complex.exp (-(2 * Real.pi * (n : ℂ) * (t : ℂ) * Complex.I)) := by
    let e : ℝ → ℂ := fun x ↦ Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))
    have he_cont : Continuous e := Complex.continuous_exp.comp (by fun_prop)
    have hG_Ioc : IntegrableOn G₀ (Set.Ioc 0 1) volume :=
      (hG₀_Icc 0 1).mono_set Set.Ioc_subset_Icc_self
    have hF_Ioc (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
        (F x : ℂ) = ∫ t in Set.Ioc (0 : ℝ) 1, (if t ≤ x then (G₀ t : ℂ) else 0) := by
      rw [show F x = ∫ t in Set.Ioc (0 : ℝ) x, G₀ t by
        simpa [F] using intervalIntegral.integral_of_le hx.1.le]
      rw [← integral_indicator measurableSet_Ioc]
      have hind : (Set.Ioc (0 : ℝ) x).indicator G₀ =
          (Set.Ioc (0 : ℝ) 1).indicator fun t ↦ if t ≤ x then G₀ t else 0 := by
        ext t
        by_cases h1 : 0 < t <;> by_cases h2 : t ≤ x
        · have hx1 : t ≤ 1 := h2.trans hx.2
          simp [Set.mem_Ioc, h1, h2, hx1]
        · by_cases h3 : t ≤ 1 <;> simp [Set.mem_Ioc, h1, h2, h3]
        · simp [Set.mem_Ioc, h1]
        · simp [Set.mem_Ioc, h1]
      have hint_ind : IntegrableOn (fun t ↦ if t ≤ x then G₀ t else 0) (Set.Ioc 0 1) volume := by
        have hind2 : (fun t ↦ if t ≤ x then G₀ t else 0) = (Set.Iic x).indicator G₀ := by
          ext t; by_cases h2 : t ≤ x <;> simp [Set.mem_Iic, h2]
        rw [hind2]
        exact hG_Ioc.indicator measurableSet_Iic
      have hcomm := Complex.ofRealCLM.integral_comp_comm hint_ind
      simp only [Complex.ofRealCLM_apply] at hcomm
      rw [hind, integral_indicator measurableSet_Ioc, ← hcomm]
      congr 1; ext t; split_ifs <;> simp
    have hLHS_fub :
        ∫ x in Set.Ioc (0 : ℝ) 1, (F x : ℂ) * e x =
          ∫ t in Set.Ioc (0 : ℝ) 1, (G₀ t : ℂ) * ∫ x in t..1, e x := by
      have hG_int : IntegrableOn (fun t : ℝ ↦ (G₀ t : ℂ)) (Set.Ioc 0 1) volume :=
        Complex.ofRealCLM.integrable_comp hG_Ioc
      have he_int : IntegrableOn e (Set.Ioc 0 1) volume :=
        he_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hprod_int : Integrable (fun p : ℝ × ℝ ↦
          if p.2 ≤ p.1 then (G₀ p.2 : ℂ) * e p.1 else 0)
          ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
        have hfull : Integrable (fun p : ℝ × ℝ ↦ (G₀ p.2 : ℂ) * e p.1)
            ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
          simpa [mul_comm] using he_int.integrable.mul_prod hG_int.integrable
        have hmeas : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
          isClosed_le continuous_snd continuous_fst |>.measurableSet
        have hind_eq : {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p ↦ (G₀ p.2 : ℂ) * e p.1) =
            fun p ↦ if p.2 ≤ p.1 then (G₀ p.2 : ℂ) * e p.1 else 0 := rfl
        rw [← hind_eq]
        exact hfull.indicator hmeas
      have heq1 : ∫ x in Set.Ioc (0 : ℝ) 1, (F x : ℂ) * e x =
          ∫ x in Set.Ioc (0 : ℝ) 1, ∫ t in Set.Ioc (0 : ℝ) 1,
            (if t ≤ x then (G₀ t : ℂ) * e x else 0) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
        rw [hF_Ioc x hx, ← integral_mul_const]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        by_cases htx : t ≤ x <;> simp [htx]
      rw [heq1, integral_integral_swap hprod_int]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have hpull : (fun x ↦ if t ≤ x then (G₀ t : ℂ) * e x else 0) =
          fun x ↦ (G₀ t : ℂ) * (if t ≤ x then e x else 0) := by
        ext x; split_ifs <;> simp
      rw [hpull, integral_const_mul, intervalIntegral.integral_of_le ht.2]
      have hset : (fun x ↦ if t ≤ x then e x else 0) =
          (Set.Ici t).indicator e := by
        ext x; by_cases htx : t ≤ x <;> simp [Set.mem_Ici, htx]
      rw [hset, setIntegral_indicator measurableSet_Ici,
        setIntegral_congr_set (Ioc_inter_Ici_ae_eq_Ioc ht)]
    have he_int (t : ℝ) :
        ∫ x in t..1, e x = (2 * Real.pi * (n : ℂ) * Complex.I)⁻¹ * (e t - 1) := by
      let c : ℂ := -(2 * Real.pi * (n : ℂ) * Complex.I)
      have hc0 : c ≠ 0 := by
        simp [c, Real.pi_ne_zero, Nat.pos_iff_ne_zero.mp hn, Complex.I_ne_zero]
      have he_eq : e = fun y : ℝ ↦ Complex.exp (c * (y : ℂ)) := by
        ext y; simp [e, c]; ring_nf
      have hd (x : ℝ) : HasDerivAt (fun y : ℝ ↦ c⁻¹ * Complex.exp (c * (y : ℂ)))
          (Complex.exp (c * (x : ℂ))) x := by
        have h1 : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) c x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
        have h2 : HasDerivAt (fun y : ℝ ↦ c⁻¹ * Complex.exp (c * (y : ℂ)))
            (c⁻¹ * (Complex.exp (c * (x : ℂ)) * c)) x :=
          ((Complex.hasDerivAt_exp (c * (x : ℂ))).comp x h1).const_mul c⁻¹
        convert h2 using 1
        rw [mul_comm (Complex.exp _) c, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
        ((Complex.continuous_exp.comp (by fun_prop)).intervalIntegrable t 1)
      have he1 : Complex.exp (c * ((1 : ℝ) : ℂ)) = 1 := by
        have : c * ((1 : ℝ) : ℂ) = ((-n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          push_cast [c]; ring
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      rw [he_eq, hsub, he1]
      simp only [c]
      ring
    rw [intervalIntegral.integral_of_le zero_le_one, hLHS_fub]
    simp_rw [he_int, mul_left_comm _ (2 * (Real.pi : ℂ) * (n : ℂ) * Complex.I)⁻¹]
    rw [integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hint1 : IntegrableOn (fun t : ℝ ↦ (G₀ t : ℂ) * e t) (Set.Ioc 0 1) volume := by
      have hG_Icc : IntegrableOn (fun t : ℝ ↦ (G₀ t : ℂ)) (Set.Icc 0 1) volume :=
        Complex.ofRealCLM.integrable_comp (hG₀_Icc 0 1)
      have hbd : ∀ x : ℝ, ‖e x‖ ≤ 1 := fun x ↦ by
        simp [e, Complex.norm_exp]
      have hprod_Icc : IntegrableOn (fun t : ℝ ↦ (G₀ t : ℂ) * e t) (Set.Icc 0 1) volume :=
        (hG_Icc.integrable.bdd_mul he_cont.aestronglyMeasurable
          (.of_forall hbd)).congr (ae_of_all _ fun t ↦ mul_comm _ _)
      exact hprod_Icc.mono_set Set.Ioc_subset_Icc_self
    have hint2 : IntegrableOn (fun t : ℝ ↦ (G₀ t : ℂ)) (Set.Ioc 0 1) volume :=
      Complex.ofRealCLM.integrable_comp hG_Ioc
    have hsplit : (fun t : ℝ ↦ (G₀ t : ℂ) * (e t - 1)) =
        fun t : ℝ ↦ (G₀ t : ℂ) * e t - (G₀ t : ℂ) := by
      ext t; ring
    rw [hsplit, integral_sub hint1.integrable hint2.integrable]
    have hmean0 : ∫ t in Set.Ioc (0 : ℝ) 1, (G₀ t : ℂ) = 0 := by
      have hcomm := Complex.ofRealCLM.integral_comp_comm hG_Ioc
      simp only [Complex.ofRealCLM_apply] at hcomm
      rw [hcomm, ← intervalIntegral.integral_of_le zero_le_one, hG₀_mean, Complex.ofReal_zero]
    rw [hmean0, sub_zero]
  have hF_not_summable :
      ¬ Summable fun n : ℕ ↦ ‖∫ x in (0 : ℝ)..1, (F x : ℂ) *
        Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))‖ := by
    intro hsum
    let S := ∑' n : ℕ, ‖∫ x in (0 : ℝ)..1, (F x : ℂ) *
      Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))‖
    obtain ⟨k, hk⟩ := exists_nat_gt (100 * Real.pi * (S + 1))
    have hk1 : 1 ≤ k := by
      have hpos : (0 : ℝ) < 100 * Real.pi * (S + 1) := by
        have hS0 : 0 ≤ S := tsum_nonneg fun _ ↦ norm_nonneg _
        positivity
      exact_mod_cast (Nat.succ_le_of_lt (by exact_mod_cast hpos.trans hk))
    have hterm_bd : ∀ n ∈ Finset.Icc (1 : ℕ) (2 ^ (k ^ 3)),
        (2 * Real.pi * (n : ℝ))⁻¹ * (((k + 1 : ℝ) ^ 2)⁻¹ * (1 / 2)) ≤
          ‖∫ x in (0 : ℝ)..1, (F x : ℂ) *
            Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))‖ := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      rw [hF_fourier n hn.1, norm_mul, norm_inv]
      have hnorm_c : ‖2 * (Real.pi : ℂ) * (n : ℂ) * Complex.I‖ = 2 * Real.pi * n := by
        simp [abs_of_pos Real.pi_pos]
      rw [hnorm_c]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hm₀ : ∫ t in (0 : ℝ)..1, (m₀ : ℂ) *
          Complex.exp (-(2 * Real.pi * (n : ℂ) * (t : ℂ) * Complex.I)) = 0 := by
        rw [intervalIntegral.integral_const_mul]
        have hc := integral_cexp_two_pi_mul_int (-(n : ℤ))
        have hne : (-(n : ℤ)) ≠ 0 := by omega
        simp only [hne, ↓reduceIte] at hc
        have heq : (fun t : ℝ ↦ Complex.exp (2 * (Real.pi : ℂ) * ((-(n : ℤ) : ℤ) : ℂ) *
            (t : ℂ) * Complex.I)) = fun t : ℝ ↦ Complex.exp
            (-(2 * (Real.pi : ℂ) * (n : ℂ) * (t : ℂ) * Complex.I)) := by
          ext t; congr 1; push_cast; ring
        rw [heq] at hc
        rw [hc, mul_zero]
      have hG₀_eq : ∫ t in (0 : ℝ)..1, (G₀ t : ℂ) *
          Complex.exp (-(2 * Real.pi * (n : ℂ) * (t : ℂ) * Complex.I)) =
          ∫ t in (0 : ℝ)..1, (fejerSeriesReal t : ℂ) *
            Complex.exp (-(2 * Real.pi * (n : ℂ) * (t : ℂ) * Complex.I)) := by
        have hsp : (fun t : ℝ ↦ (G₀ t : ℂ) *
            Complex.exp (-(2 * Real.pi * (n : ℂ) * (t : ℂ) * Complex.I))) =
            fun t : ℝ ↦ (fejerSeriesReal t : ℂ) *
              Complex.exp (-(2 * Real.pi * (n : ℂ) * (t : ℂ) * Complex.I)) -
              (m₀ : ℂ) * Complex.exp (-(2 * Real.pi * (n : ℂ) * (t : ℂ) * Complex.I)) := by
          ext t; simp [G₀]; ring
        have h1 : IntervalIntegrable (fun t : ℝ ↦ (fejerSeriesReal t : ℂ) *
            Complex.exp (-(2 * Real.pi * (n : ℂ) * (t : ℂ) * Complex.I))) volume 0 1 := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
          have hfe_int : IntegrableOn (fun t : ℝ ↦ (fejerSeriesReal t : ℂ)) (Set.Ioc 0 1) volume :=
            Complex.ofRealCLM.integrable_comp integrableOn_fejerSeriesReal_Ioc
          have hbd : ∀ t : ℝ, ‖Complex.exp
              (-(2 * (Real.pi : ℂ) * (n : ℂ) * (t : ℂ) * Complex.I))‖ ≤ 1 := fun t ↦ by
            simp [Complex.norm_exp]
          exact (hfe_int.integrable.bdd_mul
            (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
            (.of_forall hbd)).congr (ae_of_all _ fun t ↦ mul_comm _ _)
        have h2 : IntervalIntegrable (fun t : ℝ ↦ (m₀ : ℂ) *
            Complex.exp (-(2 * Real.pi * (n : ℂ) * (t : ℂ) * Complex.I))) volume 0 1 :=
          (continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))).intervalIntegrable 0 1
        rw [hsp, intervalIntegral.integral_sub h1 h2, hm₀, sub_zero]
      rw [hG₀_eq]
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [integral_fejerSeriesReal_mul_eq
        (fun t ↦ Complex.exp (-(2 * Real.pi * (n : ℂ) * (t : ℂ) * Complex.I)))
        (Complex.continuous_exp.comp (by fun_prop))]
      have hterm_val (j : ℕ) :
          (∫ x in (0 : ℝ)..1, (fejerSeriesTerm j x : ℂ) *
            Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))) =
            ((((j + 1 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
              (if n ≤ 2 ^ (j ^ 3 + 1) then
                ((((2 ^ (j ^ 3 + 1) - n : ℕ) : ℝ) / ((2 ^ (j ^ 3 + 1) : ℕ) : ℝ) : ℝ) : ℂ)
              else 0) := by
        have heq : (fun x : ℝ ↦ (fejerSeriesTerm j x : ℂ) *
            Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))) =
            fun x : ℝ ↦ ((((j + 1 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
              ((fejerKernel (2 ^ (j ^ 3 + 1)) x : ℂ) *
                Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))) := by
          ext x; simp [fejerSeriesTerm, mul_assoc]
        rw [heq, intervalIntegral.integral_const_mul,
          integral_fejerKernel_mul_cexp (2 ^ (j ^ 3 + 1)) (by positivity) n]
        split_ifs <;> simp
      simp_rw [hterm_val]
      have hsumm_term : Summable fun j : ℕ ↦
          ((((j + 1 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
            (if n ≤ 2 ^ (j ^ 3 + 1) then
              ((((2 ^ (j ^ 3 + 1) - n : ℕ) : ℝ) / ((2 ^ (j ^ 3 + 1) : ℕ) : ℝ) : ℝ) : ℂ)
            else 0) := by
        refine Summable.of_norm_bounded summable_inv_succ_sq fun j ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        refine mul_le_of_le_one_right (by positivity) ?_
        split_ifs with hjn
        · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le _ _) (by positivity)
        · simp
      rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsumm_term]
      have hnonneg_re (j : ℕ) : 0 ≤ (Complex.reCLM (((((j + 1 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
          (if n ≤ 2 ^ (j ^ 3 + 1) then
            ((((2 ^ (j ^ 3 + 1) - n : ℕ) : ℝ) / ((2 ^ (j ^ 3 + 1) : ℕ) : ℝ) : ℝ) : ℂ)
          else 0))) := by
        simp only [Complex.reCLM_apply]
        split_ifs
        · rw [← Complex.ofReal_mul, Complex.ofReal_re]
          positivity
        · simp
      have hsumm_re : Summable fun j : ℕ ↦ Complex.reCLM (((((j + 1 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
          (if n ≤ 2 ^ (j ^ 3 + 1) then
            ((((2 ^ (j ^ 3 + 1) - n : ℕ) : ℝ) / ((2 ^ (j ^ 3 + 1) : ℕ) : ℝ) : ℝ) : ℂ)
          else 0)) :=
        hsumm_term.map Complex.reCLM Complex.reCLM.continuous
      refine le_trans ?_ (hsumm_re.le_tsum k fun j _ ↦ hnonneg_re j)
      have hkn : n ≤ 2 ^ (k ^ 3 + 1) := hn.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      simp only [Complex.reCLM_apply, hkn, ↓reduceIte]
      have hre_cast : (((((k + 1 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
          ((((2 ^ (k ^ 3 + 1) - n : ℕ) : ℝ) / ((2 ^ (k ^ 3 + 1) : ℕ) : ℝ) : ℝ) : ℂ)).re =
          ((k + 1 : ℝ) ^ 2)⁻¹ *
            (((2 ^ (k ^ 3 + 1) - n : ℕ) : ℝ) / ((2 ^ (k ^ 3 + 1) : ℕ) : ℝ)) := by
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hre_cast]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [le_div_iff₀ (by positivity)]
      have h2n : 2 * n ≤ 2 ^ (k ^ 3 + 1) := by rw [pow_succ]; omega
      have hsub_cast : ((2 ^ (k ^ 3 + 1) - n : ℕ) : ℝ) =
          ((2 ^ (k ^ 3 + 1) : ℕ) : ℝ) - (n : ℝ) := by
        rw [Nat.cast_sub hkn]
      rw [hsub_cast]
      have h2nr : 2 * (n : ℝ) ≤ ((2 ^ (k ^ 3 + 1) : ℕ) : ℝ) := by exact_mod_cast h2n
      linarith
    have hsum_ge : (k ^ 3 : ℝ) / (8 * Real.pi * (k + 1 : ℝ) ^ 2) ≤ S := by
      have hfin := hsum.sum_le_tsum (Finset.Icc (1 : ℕ) (2 ^ (k ^ 3))) (fun _ _ ↦ norm_nonneg _)
      have hharm := sum_inv_Icc_two_pow_ge (k ^ 3)
      have h1 : (∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ (k ^ 3)),
          (2 * Real.pi * (n : ℝ))⁻¹ * (((k + 1 : ℝ) ^ 2)⁻¹ * (1 / 2))) =
          (2 * Real.pi)⁻¹ * (((k + 1 : ℝ) ^ 2)⁻¹ * (1 / 2)) *
            ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ (k ^ 3)), (n : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        ring
      have h2 : (k ^ 3 : ℝ) / (8 * Real.pi * (k + 1 : ℝ) ^ 2) ≤
          (2 * Real.pi)⁻¹ * (((k + 1 : ℝ) ^ 2)⁻¹ * (1 / 2)) *
            ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ (k ^ 3)), (n : ℝ)⁻¹ := by
        have hpi0 : 0 < Real.pi := Real.pi_pos
        calc (k ^ 3 : ℝ) / (8 * Real.pi * (k + 1 : ℝ) ^ 2)
            = (2 * Real.pi)⁻¹ * (((k + 1 : ℝ) ^ 2)⁻¹ * (1 / 2)) * ((k ^ 3 : ℕ) / 2 : ℝ) := by
              push_cast; field_simp; ring
          _ ≤ (2 * Real.pi)⁻¹ * (((k + 1 : ℝ) ^ 2)⁻¹ * (1 / 2)) *
                ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ (k ^ 3)), (n : ℝ)⁻¹ := by
              gcongr
      exact h2.trans (h1.symm.trans_le ((Finset.sum_le_sum hterm_bd).trans hfin))
    have hS0 : 0 ≤ S := tsum_nonneg fun _ ↦ norm_nonneg _
    have hcontra : S < (k ^ 3 : ℝ) / (8 * Real.pi * (k + 1 : ℝ) ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]
      have hk_r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hkp : (k + 1 : ℝ) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by nlinarith
      have h1 : S * (8 * Real.pi * (k + 1 : ℝ) ^ 2) ≤
          S * (8 * Real.pi * (4 * (k : ℝ) ^ 2)) := by
        gcongr
      have h2 : S * (8 * Real.pi * (4 * (k : ℝ) ^ 2)) = 32 * Real.pi * S * (k : ℝ) ^ 2 := by ring
      have h3 : 32 * Real.pi * S * (k : ℝ) ^ 2 < (k : ℝ) * (k : ℝ) ^ 2 := by
        refine mul_lt_mul_of_pos_right ?_ (by positivity)
        nlinarith [Real.pi_pos]
      linarith [show (k : ℝ) * (k : ℝ) ^ 2 = (k : ℝ) ^ 3 by ring]
    linarith
  let χ := TauCeti.latticeBump₁
  let u : ℝ → ℂ := fun x ↦ ((χ x * (F x + 1) : ℝ) : ℂ)
  let g : ℝ → ℂ := fun x ↦ ((deriv χ x * (F x + 1) + χ x * G₀ x : ℝ) : ℂ)
  have hu_cont : Continuous u :=
    Complex.continuous_ofReal.comp ((TauCeti.contDiff_latticeBump₁ (k := 0)).continuous.mul
      (hF_cont.add continuous_const))
  have hu_cpt : HasCompactSupport u := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    have hχne : χ x ≠ 0 := fun h0 ↦ hx (by simp [u, χ, h0])
    exact abs_le.mp (TauCeti.abs_lt_one_of_latticeBump₁_ne_zero hχne).le
  have hu_int : Integrable u volume := hu_cont.integrable_of_hasCompactSupport hu_cpt
  have hu_l2 : MemLp u 2 volume := hu_cont.memLp_of_hasCompactSupport hu_cpt
  have hχ_cont : Continuous χ := (TauCeti.contDiff_latticeBump₁ (k := 0)).continuous
  have hdχ_cont : Continuous (deriv χ) :=
    continuous_deriv_of_contDiff (TauCeti.contDiff_latticeBump₁ (k := 1))
  have hχ_cpt : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      fun x hx ↦
        abs_le.mp (TauCeti.abs_lt_one_of_latticeBump₁_ne_zero (Function.mem_support.mp hx)).le
  have hg_int : Integrable g volume := by
    have h1 : Integrable (fun x : ℝ ↦ ((deriv χ x * (F x + 1) : ℝ) : ℂ)) volume := by
      have hc : Continuous fun x : ℝ ↦ ((deriv χ x * (F x + 1) : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp (hdχ_cont.mul (hF_cont.add continuous_const))
      have hcs : HasCompactSupport fun x : ℝ ↦ ((deriv χ x * (F x + 1) : ℝ) : ℂ) := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun x hx ↦ ?_
        rw [Function.mem_support] at hx
        by_contra hnot
        have hlt : 1 < |x| := by
          rw [Set.mem_Icc, not_and, not_le] at hnot
          by_cases h1 : x < -1
          · exact lt_of_lt_of_le (by linarith) (neg_le_abs x)
          · exact lt_of_lt_of_le (by linarith [hnot (by linarith)]) (le_abs_self x)
        have hev : χ =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hlt] with y hy
          exact TauCeti.latticeBump₁_eq_zero_of_one_le_abs (le_of_lt hy)
        have hd0 : deriv χ x = 0 := by rw [hev.deriv_eq]; simp
        exact hx (by simp [χ, hd0])
      exact hc.integrable_of_hasCompactSupport hcs
    have h2 : Integrable (fun x : ℝ ↦ ((χ x * G₀ x : ℝ) : ℂ)) volume := by
      have hreal : Integrable (fun x : ℝ ↦ χ x * G₀ x) volume := by
        simpa [smul_eq_mul] using
          hG₀_loc.integrable_smul_left_of_hasCompactSupport hχ_cont hχ_cpt
      exact Complex.ofRealCLM.integrable_comp hreal
    have hsum_eq : g = fun x : ℝ ↦
        ((deriv χ x * (F x + 1) : ℝ) : ℂ) + ((χ x * G₀ x : ℝ) : ℂ) := by
      ext x; simp [g]
    rw [hsum_eq]
    exact h1.add h2
  have hdist : HasDistributionalMultiDeriv b₁ u (fun _ ↦ 1) g := by
    refine ⟨hu_int.locallyIntegrable, hg_int.locallyIntegrable, fun φ hφ hφc ↦ ?_⟩
    have hderiv_φ (x : ℝ) : basisMultiDeriv (A := ℝ) b₁ (fun _ ↦ 1) φ x = deriv φ x := by
      have h1 : (fun _ : Fin 1 ↦ (1 : ℕ)) = Pi.single 0 1 := by ext i; fin_cases i; simp
      rw [h1, basisMultiDeriv_single, OrthonormalBasis.singleton_apply]
      have hd := ((hφ.differentiable (by decide)) x).hasDerivAt
      rw [hd.hasFDerivAt.fderiv]
      simp
    simp_rw [hderiv_φ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unique, smul_eq_mul, mul_one,
      pow_one]
    obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_closedBall (0 : ℝ)
    let M : ℝ := max R 1 + 1
    have hM_pos : 0 < M := by positivity
    have hφ_zero : ∀ x : ℝ, M ≤ |x| → φ x = 0 := by
      intro x hx
      refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
      have hx_le := mem_closedBall_zero_iff.mp (hR hmem)
      rw [Real.norm_eq_abs] at hx_le
      linarith [le_max_left R 1]
    let ψ : ℝ → ℝ := fun x ↦ φ x * χ x
    have hψ_cd : ContDiff ℝ ∞ ψ := hφ.mul (TauCeti.contDiff_latticeBump₁ (k := ⊤))
    have hdψ_cont : Continuous (deriv ψ) :=
      continuous_deriv_of_contDiff (hψ_cd.of_le (by simp))
    have hψ_M : ψ (-M) = 0 ∧ ψ M = 0 :=
      ⟨by simp [ψ, hφ_zero (-M) (by simp [abs_of_pos hM_pos])],
        by simp [ψ, hφ_zero M (by simp [abs_of_pos hM_pos])]⟩
    have hF_diff_eq (x : ℝ) : F x + 1 = (F (-M) + 1) + ∫ t in (-M)..x, G₀ t := by
      dsimp only [F]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hG₀_ii 0 (-M)) (hG₀_ii (-M) x)
      linarith
    have hibp_real : ∫ x in (-M)..M, deriv ψ x * (F x + 1) =
        - ∫ x in (-M)..M, ψ x * G₀ x := by
      have hpart1 : ∫ x in (-M)..M, deriv ψ x * (F (-M) + 1) = 0 := by
        rw [intervalIntegral.integral_mul_const]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ ↦ ((hψ_cd.differentiable (by simp)) x).hasDerivAt)
          (hdψ_cont.intervalIntegrable (-M) M)
        rw [hftc, hψ_M.1, hψ_M.2, sub_self, zero_mul]
      have hpart2 : ∫ x in (-M)..M, deriv ψ x * (∫ t in (-M)..x, G₀ t) =
          - ∫ t in (-M)..M, ψ t * G₀ t := by
        have hG_int_M : IntegrableOn G₀ (Set.Ioc (-M) M) volume :=
          (hG₀_Icc (-M) M).mono_set Set.Ioc_subset_Icc_self
        have hdψ_int_M : IntegrableOn (deriv ψ) (Set.Ioc (-M) M) volume :=
          hdψ_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
        have hprod_int : Integrable (fun p : ℝ × ℝ ↦
            if p.2 ≤ p.1 then deriv ψ p.1 * G₀ p.2 else 0)
            ((volume.restrict (Set.Ioc (-M) M)).prod (volume.restrict (Set.Ioc (-M) M))) := by
          have hfull := hdψ_int_M.integrable.mul_prod hG_int_M.integrable
          have hmeas : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
            isClosed_le continuous_snd continuous_fst |>.measurableSet
          have hind_eq : {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p ↦ deriv ψ p.1 * G₀ p.2) =
              fun p ↦ if p.2 ≤ p.1 then deriv ψ p.1 * G₀ p.2 else 0 := rfl
          rw [← hind_eq]
          exact hfull.indicator hmeas
        have hI_eq (x : ℝ) (hx : x ∈ Set.Ioc (-M) M) :
            ∫ t in (-M)..x, G₀ t = ∫ t in Set.Ioc (-M) M, (if t ≤ x then G₀ t else 0) := by
          rw [intervalIntegral.integral_of_le hx.1.le, ← integral_indicator measurableSet_Ioc]
          have hind : (Set.Ioc (-M) x).indicator G₀ =
              (Set.Ioc (-M) M).indicator fun t ↦ if t ≤ x then G₀ t else 0 := by
            ext t
            by_cases h1 : -M < t <;> by_cases h2 : t ≤ x
            · simp [Set.mem_Ioc, h1, h2, h2.trans hx.2]
            · by_cases h3 : t ≤ M <;> simp [Set.mem_Ioc, h1, h2, h3]
            · simp [Set.mem_Ioc, h1]
            · simp [Set.mem_Ioc, h1]
          rw [hind, integral_indicator measurableSet_Ioc]
        rw [intervalIntegral.integral_of_le (by linarith)]
        have hLHS_eq : ∫ x in Set.Ioc (-M) M, deriv ψ x * (∫ t in (-M)..x, G₀ t) =
            ∫ x in Set.Ioc (-M) M, ∫ t in Set.Ioc (-M) M,
              (if t ≤ x then deriv ψ x * G₀ t else 0) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
          rw [hI_eq x hx, ← integral_const_mul]
          refine integral_congr_ae (.of_forall fun t ↦ ?_)
          by_cases htx : t ≤ x <;> simp [htx]
        rw [hLHS_eq, integral_integral_swap hprod_int,
          intervalIntegral.integral_of_le (by linarith), ← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        have hset : (fun x ↦ if t ≤ x then deriv ψ x * G₀ t else 0) =
            (Set.Ici t).indicator fun x ↦ deriv ψ x * G₀ t := by
          ext x; by_cases htx : t ≤ x <;> simp [Set.mem_Ici, htx]
        rw [hset, setIntegral_indicator measurableSet_Ici,
          setIntegral_congr_set (Ioc_inter_Ici_ae_eq_Ioc ht),
          ← intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_mul_const]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ ↦ ((hψ_cd.differentiable (by simp)) x).hasDerivAt)
          (hdψ_cont.intervalIntegrable t M)
        rw [hftc, hψ_M.2, zero_sub, neg_mul]
      have heq_f : (fun x : ℝ ↦ deriv ψ x * (F x + 1)) =
          fun x : ℝ ↦ deriv ψ x * (F (-M) + 1) + deriv ψ x * ∫ t in (-M)..x, G₀ t := by
        ext x; rw [hF_diff_eq x, mul_add]
      have hi_a : IntervalIntegrable (fun x : ℝ ↦ deriv ψ x * (F (-M) + 1)) volume (-M) M :=
        (hdψ_cont.mul continuous_const).intervalIntegrable (-M) M
      have hi_b : IntervalIntegrable (fun x : ℝ ↦ deriv ψ x * ∫ t in (-M)..x, G₀ t)
          volume (-M) M := by
        have hcont_int : Continuous fun x : ℝ ↦ ∫ t in (-M)..x, G₀ t :=
          intervalIntegral.continuous_primitive hG₀_ii (-M)
        exact (hdψ_cont.mul hcont_int).intervalIntegrable (-M) M
      rw [heq_f, intervalIntegral.integral_add hi_a hi_b, hpart1, zero_add, hpart2]
    have hsplit_real : ∫ x in (-M)..M, deriv φ x * (χ x * (F x + 1)) =
        - ∫ x in (-M)..M, φ x * (deriv χ x * (F x + 1) + χ x * G₀ x) := by
      have hd_prod (x : ℝ) : deriv ψ x = deriv φ x * χ x + φ x * deriv χ x := by
        have h1 := ((hφ.differentiable (by simp)) x).hasDerivAt
        have h2 := (((TauCeti.contDiff_latticeBump₁ (k := 1)).differentiable
          (by simp)) x).hasDerivAt
        exact (h1.mul h2).deriv
      have heq_sub : (fun x : ℝ ↦ deriv φ x * (χ x * (F x + 1))) =
          fun x : ℝ ↦ deriv ψ x * (F x + 1) - φ x * (deriv χ x * (F x + 1)) := by
        ext x; rw [hd_prod x]; ring
      have hi_sub1 : IntervalIntegrable (fun x : ℝ ↦ deriv ψ x * (F x + 1)) volume (-M) M :=
        (hdψ_cont.mul (hF_cont.add continuous_const)).intervalIntegrable (-M) M
      have hi_sub2 : IntervalIntegrable (fun x : ℝ ↦ φ x * (deriv χ x * (F x + 1))) volume (-M) M :=
        (hφ.continuous.mul (hdχ_cont.mul (hF_cont.add continuous_const))).intervalIntegrable (-M) M
      rw [heq_sub, intervalIntegral.integral_sub hi_sub1 hi_sub2, hibp_real]
      have heq_rhs : (fun x : ℝ ↦ φ x * (deriv χ x * (F x + 1) + χ x * G₀ x)) =
          fun x : ℝ ↦ φ x * (χ x * G₀ x) + φ x * (deriv χ x * (F x + 1)) := by
        ext x; ring
      have hi1 : IntervalIntegrable (fun x : ℝ ↦ φ x * (χ x * G₀ x)) volume (-M) M := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
        obtain ⟨B, hB⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
          (hφ.continuous.mul hχ_cont).continuousOn
        have h1 : IntegrableOn (fun x : ℝ ↦ (φ x * χ x) * G₀ x) (Set.Icc (-M) M) volume :=
          ((hG₀_Icc (-M) M).integrable.bdd_mul
            (hφ.continuous.mul hχ_cont).aestronglyMeasurable
            (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦
              (hB x hx).trans (le_abs_self B)))
        exact (h1.mono_set Set.Ioc_subset_Icc_self).congr (ae_of_all _ fun x ↦ by ring)
      rw [heq_rhs, intervalIntegral.integral_add hi1 hi_sub2]
      have hψ_G : (fun x : ℝ ↦ ψ x * G₀ x) = fun x : ℝ ↦ φ x * (χ x * G₀ x) := by
        ext x; simp [ψ, mul_assoc]
      rw [hψ_G]; ring
    have hcomp_L : ∫ x : ℝ, (φ x : ℂ) * g x =
        ((∫ x in (-M)..M, φ x * (deriv χ x * (F x + 1) + χ x * G₀ x) : ℝ) : ℂ) := by
      have hprod : (fun x : ℝ ↦ (φ x : ℂ) * g x) =
          fun x : ℝ ↦ ((φ x * (deriv χ x * (F x + 1) + χ x * G₀ x) : ℝ) : ℂ) := by
        ext x; simp [g]
      have hint_real : Integrable (fun x : ℝ ↦ φ x * (deriv χ x * (F x + 1) + χ x * G₀ x))
          volume := by
        have him_int : Integrable (fun x : ℝ ↦ (φ x : ℂ) * g x) volume := by
          simpa [Complex.real_smul] using
            hg_int.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
              hφ.continuous hφc
        simpa [g] using Complex.reCLM.integrable_comp him_int
      have hcomm := Complex.ofRealCLM.integral_comp_comm hint_real
      simp only [Complex.ofRealCLM_apply] at hcomm
      rw [hprod, hcomm]
      congr 1
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
      simp only [Set.mem_Ioc, not_and, not_le] at hx
      have hxM : M ≤ |x| := by
        by_cases h1 : x ≤ -M
        · exact le_trans (by linarith) (neg_le_abs x)
        · exact le_trans (by linarith [hx (lt_of_not_ge h1)]) (le_abs_self x)
      simp [hφ_zero x hxM]
    have hcomp_R : ∫ x : ℝ, ((deriv φ x : ℝ) : ℂ) * u x =
        ((∫ x in (-M)..M, deriv φ x * (χ x * (F x + 1)) : ℝ) : ℂ) := by
      have hprod : (fun x : ℝ ↦ ((deriv φ x : ℝ) : ℂ) * u x) =
          fun x : ℝ ↦ ((deriv φ x * (χ x * (F x + 1)) : ℝ) : ℂ) := by
        ext x; simp [u]
      have hint_real : Integrable (fun x : ℝ ↦ deriv φ x * (χ x * (F x + 1))) volume := by
        have hc : Continuous fun x : ℝ ↦ deriv φ x :=
          continuous_deriv_of_contDiff (hφ.of_le (by simp))
        exact (hc.mul (hχ_cont.mul (hF_cont.add continuous_const))).integrable_of_hasCompactSupport
          (μ := volume) (by
            refine HasCompactSupport.of_support_subset_isCompact
              (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun x hx ↦ ?_
            rw [Function.mem_support] at hx
            have hχne : χ x ≠ 0 := fun h0 ↦ hx (by simp [χ, h0])
            exact abs_le.mp (TauCeti.abs_lt_one_of_latticeBump₁_ne_zero hχne).le)
      have hcomm := Complex.ofRealCLM.integral_comp_comm hint_real
      simp only [Complex.ofRealCLM_apply] at hcomm
      rw [hprod, hcomm]
      congr 1
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
      simp only [Set.mem_Ioc, not_and, not_le] at hx
      have hxM : M ≤ |x| := by
        by_cases h1 : x ≤ -M
        · exact le_trans (by linarith) (neg_le_abs x)
        · exact le_trans (by linarith [hx (lt_of_not_ge h1)]) (le_abs_self x)
      have hev : φ =ᶠ[𝓝 x] 0 := by
        have hlt : R < |x| := by
          have : R ≤ max R 1 := le_max_left R 1
          linarith
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hlt] with y hy
        refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
        have hy_le := mem_closedBall_zero_iff.mp (hR hmem)
        rw [Real.norm_eq_abs] at hy_le
        linarith
      have hd0 : deriv φ x = 0 := by rw [hev.deriv_eq]; simp
      simp [hd0]
    rw [hcomp_L, hcomp_R, hsplit_real, Complex.ofReal_neg]
    ring
  have hu_fourier (n : ℕ) (hn : 1 ≤ n) :
      continuousFourierPhys u (latticePoint b₁ (2 * Real.pi) (fun _ ↦ n)) =
        ∫ x in (0 : ℝ)..1, (F x : ℂ) *
          Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I)) := by
    have hlat : latticePoint b₁ (2 * Real.pi) (fun _ ↦ (n : ℤ)) = 2 * Real.pi * (n : ℝ) := by
      have h1 : b₁ (0 : Fin 1) = 1 := OrthonormalBasis.singleton_apply (i := (0 : Fin 1))
      rw [latticePoint_eq_smul_sum]; simp [h1]
    rw [hlat, continuousFourierPhys_def]
    let ψ : ℝ → ℂ := fun x ↦ ((F x + 1 : ℝ) : ℂ) *
      Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I))
    have hψ_cont : Continuous ψ :=
      (Complex.continuous_ofReal.comp (hF_cont.add continuous_const)).mul
        (Complex.continuous_exp.comp (by fun_prop))
    have hψ_per (x : ℝ) : ψ (x + 1) = ψ x := by
      dsimp only [ψ]
      rw [hF_per]
      congr 1
      have heq : -(2 * (Real.pi : ℂ) * (n : ℂ) * ((x + 1 : ℝ) : ℂ) * Complex.I) =
          -(2 * (Real.pi : ℂ) * (n : ℂ) * (x : ℂ) * Complex.I) +
            ((-n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast; ring
      rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hswap : (fun x : ℝ ↦
        Complex.exp (-((⟪x, 2 * Real.pi * (n : ℝ)⟫_ℝ : ℂ) * Complex.I)) * u x) =
        fun x : ℝ ↦ (χ x : ℂ) * ψ x := by
      ext x
      have hinner : ((⟪x, 2 * Real.pi * (n : ℝ)⟫_ℝ : ℂ) * Complex.I) =
          2 * (Real.pi : ℂ) * (n : ℂ) * (x : ℂ) * Complex.I := by
        simp only [RCLike.inner_apply, conj_trivial]
        push_cast; ring
      rw [hinner]
      simp only [u, ψ, Complex.ofReal_mul]
      ring
    rw [hswap, integral_latticeBump1_mul_periodic hψ_cont hψ_per]
    have h1_zero : ∫ x in (0 : ℝ)..1,
        Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I)) = 0 := by
      have hc := integral_cexp_two_pi_mul_int (-(n : ℤ))
      have hne : (-(n : ℤ)) ≠ 0 := by omega
      simp only [hne, ↓reduceIte] at hc
      have heq : (fun x : ℝ ↦ Complex.exp (2 * (Real.pi : ℂ) * ((-(n : ℤ) : ℤ) : ℂ) *
          (x : ℂ) * Complex.I)) = fun x : ℝ ↦ Complex.exp
          (-(2 * (Real.pi : ℂ) * (n : ℂ) * (x : ℂ) * Complex.I)) := by
        ext x; congr 1; push_cast; ring
      rwa [heq] at hc
    have hadd : (fun x : ℝ ↦ ψ x) = fun x : ℝ ↦
        (F x : ℂ) * Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I)) +
        Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I)) := by
      ext x; simp [ψ]; ring
    have hc1 : Continuous fun x : ℝ ↦
        (F x : ℂ) * Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I)) :=
      (Complex.continuous_ofReal.comp hF_cont).mul (Complex.continuous_exp.comp (by fun_prop))
    have hc2 : Continuous fun x : ℝ ↦
        Complex.exp (-(2 * Real.pi * (n : ℂ) * (x : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp (by fun_prop)
    rw [hadd, intervalIntegral.integral_add (hc1.intervalIntegrable 0 1)
      (hc2.intervalIntegrable 0 1), h1_zero, add_zero]
  have hnot_nat : ¬ Summable fun n : ℕ ↦
      continuousFourierPhys u (latticePoint b₁ (2 * Real.pi) (fun _ ↦ (n : ℤ))) := by
    intro hsum
    apply hF_not_summable
    have hnat : Summable fun n : ℕ ↦
        ‖continuousFourierPhys u (latticePoint b₁ (2 * Real.pi) (fun _ ↦ (n : ℤ)))‖ :=
      hsum.norm
    refine hnat.congr_cofinite ?_
    have hcof : ({0} : Set ℕ)ᶜ ∈ Filter.cofinite := by
      rw [Filter.mem_cofinite, compl_compl]
      exact Set.finite_singleton 0
    filter_upwards [hcof] with n hn
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (Set.mem_compl_singleton_iff.mp hn)
    rw [hu_fourier n hn1]
  have hnot_summ : ¬ Summable fun j : Fin 1 → ℤ ↦
      continuousFourierPhys u (latticePoint b₁ (2 * Real.pi) j) := by
    intro hsum
    apply hnot_nat
    exact hsum.comp_injective fun m n hmn ↦ by
      have := congrFun hmn 0
      exact_mod_cast this
  have hχ0 : χ 0 = 1 := by
    simp [χ, TauCeti.latticeBump₁_def, Real.smoothTransition.one_of_one_le le_rfl,
      Real.smoothTransition.zero_of_nonpos le_rfl]
  have hu0 : u 0 = 1 := by
    have hF0 : F 0 = 0 := by simpa using hF_int 0
    simp [u, hχ0, hF0]
  have hum : ∀ m : ℤ, m ≠ 0 → u (m : ℝ) = 0 := fun m hm ↦ by
    have h1le : 1 ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    simp [u, χ, TauCeti.latticeBump₁_eq_zero_of_one_le_abs h1le]
  have hsemi : semiDiscreteFourier b₁ u 1 0 = 1 := by
    rw [semiDiscreteFourier_def, Fintype.card_unique, one_pow, Complex.ofReal_one, one_mul]
    have hsingle : ∀ m : Fin 1 → ℤ, m ≠ 0 →
        u (latticePoint b₁ 1 m) *
          Complex.exp (-((⟪latticePoint b₁ 1 m, (0 : ℝ)⟫_ℝ : ℂ) * Complex.I)) = 0 := by
      intro m hm
      have hm0 : m 0 ≠ 0 := by
        intro h0; apply hm; ext i; fin_cases i; exact h0
      have hlat : latticePoint b₁ 1 m = (m 0 : ℝ) := by
        have h1 : b₁ (0 : Fin 1) = 1 := OrthonormalBasis.singleton_apply (i := (0 : Fin 1))
        rw [latticePoint_eq_smul_sum]; simp [h1]
      rw [hlat, hum (m 0) hm0, zero_mul]
    rw [tsum_eq_single (0 : Fin 1 → ℤ) hsingle]
    have hlat0 : latticePoint b₁ 1 (0 : Fin 1 → ℤ) = 0 := by simp
    simp [hlat0, hu0]
  have hne : semiDiscreteFourier b₁ u 1 0 ≠
      ∑' j : Fin 1 → ℤ, continuousFourierPhys u (latticePoint b₁ (2 * Real.pi) j) := by
    rw [hsemi, tsum_eq_zero_of_not_summable hnot_summ]
    exact one_ne_zero
  exact ⟨u, g, hu_cont, hu_cpt, hu_int, hu_l2, hdist, hg_int, hu0, hum, hnot_nat, hnot_summ, hne⟩

/-- **Sharpness of `Fintype.card ι < ϱ` in 1D**: there exists a continuous, compactly supported
`u : ℝ → ℂ` in `L²(ℝ)` whose distributional first derivative `g` is integrable, yet the
dual-lattice Fourier series fails to be summable and `semiDiscreteFourier b₁ u 1 0 ≠ ∑' j, ...`. -/
theorem exists_sharpness_aliasing_of_le_finrank :
    let b₁ := OrthonormalBasis.singleton (Fin 1) ℝ
    ∃ u g : ℝ → ℂ, Continuous u ∧ HasCompactSupport u ∧ Integrable u volume ∧
      MemLp u 2 volume ∧ HasDistributionalMultiDeriv b₁ u (fun _ ↦ 1) g ∧
      Integrable g volume ∧
      ¬ Summable (fun j : Fin 1 → ℤ ↦
        continuousFourierPhys u (latticePoint b₁ (2 * Real.pi) j)) ∧
      semiDiscreteFourier b₁ u 1 0 ≠
        ∑' j : Fin 1 → ℤ, continuousFourierPhys u (latticePoint b₁ (2 * Real.pi) j) := by
  obtain ⟨u, g, h1, h2, h3, h4, h5, h6, _, _, _, h7, h8⟩ := exists_sharpness_1d_witness
  exact ⟨u, g, h1, h2, h3, h4, h5, h6, h7, h8⟩

end FejerCounterexample

end MeasureTheory
