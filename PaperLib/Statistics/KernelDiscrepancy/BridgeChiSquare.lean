module

public import PaperLib.Statistics.KernelDiscrepancy.BridgeIsometry

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Infinite-Rank Weighted Chi-Square Limit for the Independence Copula Bridge

This module proves the infinite-rank Karhunen--Loève weighted chi-square series representation
(`ProbabilityTheory.exists_pos_summable_map_norm_sq_eq_indepBridge`) for the Hilbert-embedded
empirical copula bridge under the independence copula `MultivariateCopula.indep d` (`2 ≤ d`).

1. **Gram-matrix invertibility for all ranks `N`**: constructs `N` antisymmetric Gaussian test
   functions and proves positive definiteness of the `N × N` covariance Gram matrix via the
   Wiener isometry in `BridgeIsometry` and `RKHS.isStrictPdKernel_gaussianKernel`.
2. **Infinite-rank weighted chi-square limit**: combines the Hilbert-space Gaussian pushforward
   criterion `exists_pos_summable_map_norm_sq_eq_of_tendsto_l2_of_gram` with Bernstein
   approximation and full-rank Gram matrices.
-/

public section

noncomputable section

open Filter Finset MeasureTheory InnerProductSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory Matrix

namespace ProbabilityTheory

section BridgeChiSquare

private def testEta0 (σ c w : ℝ) : ℝ :=
  Real.exp (-(w - c) ^ 2 / σ ^ 2) - Real.exp (-(1 - w - c) ^ 2 / σ ^ 2)

private def testEta1 (w : ℝ) : ℝ :=
  Set.indicator (Set.Icc (1 / 2 : ℝ) 1) (fun _ ↦ (1 : ℝ)) w -
    Set.indicator (Set.Icc (0 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ)) w

private def testChi (w : ℝ) : ℝ :=
  Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) w

private def testCenter (N : ℕ) (a : Fin N) : ℝ :=
  1 / 2 + ((a : ℝ) + 1) / (2 * ((N : ℝ) + 1))

private lemma integrable_testEta0 {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    Integrable (testEta0 σ c) volume := by
  have h1 : Integrable (fun w : ℝ ↦ Real.exp (-(1 / σ ^ 2) * (w - c) ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity)).comp_sub_right c
  have h2 : Integrable (fun w : ℝ ↦ Real.exp (-(1 / σ ^ 2) * (w - (1 - c)) ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity)).comp_sub_right (1 - c)
  have heq : testEta0 σ c = fun w ↦
      Real.exp (-(1 / σ ^ 2) * (w - c) ^ 2) - Real.exp (-(1 / σ ^ 2) * (w - (1 - c)) ^ 2) := by
    ext w; simp only [testEta0]; congr 2 <;> ring
  rw [heq]
  exact h1.sub h2

private lemma memLp_testEta0 {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    MemLp (testEta0 σ c) 2 volume := by
  have h1 : MemLp (fun w : ℝ ↦ Real.exp (-(1 / σ ^ 2) * (w - c) ^ 2)) 2 volume := by
    refine (memLp_two_iff_integrable_sq
      (by fun_prop : Continuous fun w : ℝ ↦ _).aestronglyMeasurable).mpr ?_
    have heq : (fun w : ℝ ↦ (Real.exp (-(1 / σ ^ 2) * (w - c) ^ 2)) ^ 2) =
        fun w ↦ Real.exp (-(2 / σ ^ 2) * (w - c) ^ 2) := by
      ext w; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [heq]
    exact (integrable_exp_neg_mul_sq (by positivity)).comp_sub_right c
  have h2 : MemLp (fun w : ℝ ↦ Real.exp (-(1 / σ ^ 2) * (w - (1 - c)) ^ 2)) 2 volume := by
    refine (memLp_two_iff_integrable_sq
      (by fun_prop : Continuous fun w : ℝ ↦ _).aestronglyMeasurable).mpr ?_
    have heq : (fun w : ℝ ↦ (Real.exp (-(1 / σ ^ 2) * (w - (1 - c)) ^ 2)) ^ 2) =
        fun w ↦ Real.exp (-(2 / σ ^ 2) * (w - (1 - c)) ^ 2) := by
      ext w; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [heq]
    exact (integrable_exp_neg_mul_sq (by positivity)).comp_sub_right (1 - c)
  have heq : testEta0 σ c = fun w ↦
      Real.exp (-(1 / σ ^ 2) * (w - c) ^ 2) - Real.exp (-(1 / σ ^ 2) * (w - (1 - c)) ^ 2) := by
    ext w; simp only [testEta0]; congr 2 <;> ring
  rw [heq]
  exact h1.sub h2

private lemma integrable_testEta1 : Integrable testEta1 volume :=
  ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))
      |>.integrable_indicator measurableSet_Icc).sub
    ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))
      |>.integrable_indicator measurableSet_Icc)

private lemma memLp_testEta1 : MemLp testEta1 2 volume := by
  refine (memLp_two_iff_integrable_sq ?_).mpr ?_
  · exact ((measurable_const.indicator measurableSet_Icc).sub
      (measurable_const.indicator measurableSet_Icc)).aestronglyMeasurable
  · have hdom : Integrable (Set.Icc (0 : ℝ) 1 |>.indicator (fun _ ↦ (1 : ℝ))) volume :=
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))
    |>.integrable_indicator measurableSet_Icc
    refine hdom.mono' (((measurable_const.indicator measurableSet_Icc).sub
      (measurable_const.indicator measurableSet_Icc)).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hw : w ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hw]
      have hbd : |testEta1 w| ≤ 1 := by
        simp only [testEta1, Set.indicator_apply]
        split_ifs <;> norm_num
      rw [← sq_abs]
      nlinarith [abs_nonneg (testEta1 w)]
    · rw [Set.indicator_of_notMem hw]
      have h1 : w ∉ Set.Icc (1 / 2 : ℝ) 1 := fun h ↦ hw ⟨by linarith [h.1], h.2⟩
      have h2 : w ∉ Set.Icc (0 : ℝ) (1 / 2) := fun h ↦ hw ⟨h.1, by linarith [h.2]⟩
      rw [testEta1, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]; norm_num

private lemma integrable_testChi : Integrable testChi volume :=
  (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))
    |>.integrable_indicator measurableSet_Icc

private lemma memLp_testChi : MemLp testChi 2 volume := by
  refine (memLp_two_iff_integrable_sq
    (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable).mpr ?_
  refine integrable_testChi.congr (ae_of_all _ fun w ↦ ?_)
  by_cases hw : w ∈ Set.Icc (0 : ℝ) 1 <;> simp [testChi, hw]

private lemma testEta0_antisymm (σ c w : ℝ) : testEta0 σ c (1 - w) = -testEta0 σ c w := by
  have h : -(1 - (1 - w) - c) ^ 2 / σ ^ 2 = -(w - c) ^ 2 / σ ^ 2 := by ring
  simp only [testEta0, h]; ring

private lemma testEta1_antisymm (w : ℝ) : testEta1 (1 - w) = -testEta1 w := by
  simp only [testEta1]
  have h1 : (1 - w ∈ Set.Icc (1 / 2 : ℝ) 1) ↔ (w ∈ Set.Icc (0 : ℝ) (1 / 2)) := by
    simp only [Set.mem_Icc]; constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
  have h2 : (1 - w ∈ Set.Icc (0 : ℝ) (1 / 2)) ↔ (w ∈ Set.Icc (1 / 2 : ℝ) 1) := by
    simp only [Set.mem_Icc]; constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
  simp only [Set.indicator_apply, h1, h2]
  split_ifs <;> ring

private lemma ibpGaussConv_exp_sq {σ : ℝ} (hσ : 0 < σ) (t c : ℝ) :
    ∫ w : ℝ, Real.exp (-(t - w) ^ 2 / σ ^ 2) * Real.exp (-(w - c) ^ 2 / σ ^ 2) =
      (σ * Real.sqrt (Real.pi / 2)) * RKHS.gaussianKernel (E := ℝ) (Real.sqrt 2 * σ) t c := by
  have hsq (w : ℝ) :
      -(t - w) ^ 2 / σ ^ 2 + -(w - c) ^ 2 / σ ^ 2 =
        -(2 / σ ^ 2) * (w - (t + c) / 2) ^ 2 + -(t - c) ^ 2 / (2 * σ ^ 2) := by
    field_simp [hσ.ne']
    ring
  have heq (w : ℝ) :
      Real.exp (-(t - w) ^ 2 / σ ^ 2) * Real.exp (-(w - c) ^ 2 / σ ^ 2) =
        Real.exp (-(t - c) ^ 2 / (2 * σ ^ 2)) *
          Real.exp (-(2 / σ ^ 2) * (w - (t + c) / 2) ^ 2) := by
    rw [← Real.exp_add, hsq, Real.exp_add]
    ring
  simp_rw [heq, integral_const_mul]
  rw [integral_sub_right_eq_self (fun x : ℝ ↦ Real.exp (-(2 / σ ^ 2) * x ^ 2)) ((t + c) / 2),
    integral_gaussian]
  have hsqrt : Real.sqrt (Real.pi / (2 / σ ^ 2)) = σ * Real.sqrt (Real.pi / 2) := by
    have h1 : Real.pi / (2 / σ ^ 2) = σ ^ 2 * (Real.pi / 2) := by field_simp [hσ.ne']
    rw [h1, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  have hkern : Real.exp (-(t - c) ^ 2 / (2 * σ ^ 2)) =
      RKHS.gaussianKernel (E := ℝ) (Real.sqrt 2 * σ) t c := by
    rw [RKHS.gaussianKernel_def, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt zero_le_two]
    congr 1; ring
  rw [hsqrt, hkern, mul_comm]

private lemma ibpGaussConv_testEta0 {σ : ℝ} (hσ : 0 < σ) (c t : ℝ) :
    ibpGaussConv σ (testEta0 σ c) t =
      (σ * Real.sqrt (Real.pi / 2)) *
        (RKHS.gaussianKernel (E := ℝ) (Real.sqrt 2 * σ) t c -
          RKHS.gaussianKernel (E := ℝ) (Real.sqrt 2 * σ) t (1 - c)) := by
  have hint (a : ℝ) : Integrable
      (fun w : ℝ ↦ Real.exp (-(t - w) ^ 2 / σ ^ 2) * Real.exp (-(w - a) ^ 2 / σ ^ 2)) volume := by
    have h1 : Integrable (fun w : ℝ ↦ Real.exp (-(1 / σ ^ 2) * (w - a) ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by positivity)).comp_sub_right a
    refine h1.mono' (by fun_prop) (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    have hexp : Real.exp (-(t - w) ^ 2 / σ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (sq_nonneg σ))
    calc Real.exp (-(t - w) ^ 2 / σ ^ 2) * Real.exp (-(w - a) ^ 2 / σ ^ 2)
        ≤ 1 * Real.exp (-(w - a) ^ 2 / σ ^ 2) := mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
      _ = Real.exp (-(1 / σ ^ 2) * (w - a) ^ 2) := by rw [one_mul]; congr 1; ring
  have heq : (fun w : ℝ ↦ Real.exp (-(t - w) ^ 2 / σ ^ 2) * testEta0 σ c w) =
      fun w ↦
        Real.exp (-(t - w) ^ 2 / σ ^ 2) * Real.exp (-(w - c) ^ 2 / σ ^ 2) -
        Real.exp (-(t - w) ^ 2 / σ ^ 2) * Real.exp (-(w - (1 - c)) ^ 2 / σ ^ 2) := by
    ext w
    have h : -(1 - w - c) ^ 2 / σ ^ 2 = -(w - (1 - c)) ^ 2 / σ ^ 2 := by ring
    simp only [testEta0, mul_sub, h]
  rw [ibpGaussConv_def, heq, integral_sub (hint c) (hint (1 - c)), ibpGaussConv_exp_sq hσ t c,
    ibpGaussConv_exp_sq hσ t (1 - c), mul_sub]

private lemma integral_sq_ibpGaussConv_testEta1_pos {σ : ℝ} (hσ : 0 < σ) :
    0 < ∫ t : unitInterval, (ibpGaussConv σ testEta1 (t : ℝ)) ^ 2 := by
  rw [← TauCeti.intervalIntegral_eq_integral_unitInterval
    (f := fun t : ℝ ↦ (ibpGaussConv σ testEta1 t) ^ 2)]
  have hcont : Continuous (fun t : ℝ ↦ (ibpGaussConv σ testEta1 t) ^ 2) :=
    (continuous_ibpGaussConv σ integrable_testEta1).pow 2
  have hpos_on : ∀ t ∈ Set.Icc (5 / 8 : ℝ) (7 / 8), 0 < ibpGaussConv σ testEta1 t := by
    intro t ht
    have hsplit : ibpGaussConv σ testEta1 t =
        (∫ w in (1 / 2 : ℝ)..1, Real.exp (-(t - w) ^ 2 / σ ^ 2)) -
          ∫ w in (0 : ℝ)..(1 / 2), Real.exp (-(t - w) ^ 2 / σ ^ 2) := by
      let f1 := Set.indicator (Set.Icc (1 / 2 : ℝ) 1) (fun w ↦ Real.exp (-(t - w) ^ 2 / σ ^ 2))
      let f2 := Set.indicator (Set.Icc (0 : ℝ) (1 / 2)) (fun w ↦ Real.exp (-(t - w) ^ 2 / σ ^ 2))
      have hi1 : Integrable f1 volume :=
        ((by fun_prop : Continuous fun w ↦
          Real.exp (-(t - w) ^ 2 / σ ^ 2)).continuousOn.integrableOn_Icc)
          |>.integrable_indicator
          measurableSet_Icc
      have hi2 : Integrable f2 volume :=
        ((by fun_prop : Continuous fun w ↦
          Real.exp (-(t - w) ^ 2 / σ ^ 2)).continuousOn.integrableOn_Icc)
          |>.integrable_indicator
          measurableSet_Icc
      have heq : (fun w ↦ Real.exp (-(t - w) ^ 2 / σ ^ 2) * testEta1 w) = fun w ↦ f1 w - f2 w := by
        ext w
        simp only [testEta1, f1, f2, mul_sub, Set.indicator_apply]
        split_ifs <;> ring
      rw [ibpGaussConv_def, heq, integral_sub hi1 hi2]
      have hI1 : ∫ w, f1 w = ∫ w in (1 / 2 : ℝ)..1, Real.exp (-(t - w) ^ 2 / σ ^ 2) := by
        rw [integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le (by norm_num),
          setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm]
      have hI2 : ∫ w, f2 w = ∫ w in (0 : ℝ)..(1 / 2), Real.exp (-(t - w) ^ 2 / σ ^ 2) := by
        rw [integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le (by norm_num),
          setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm]
      rw [hI1, hI2]
    have hcomp : ∫ w in (1 / 2 : ℝ)..1, Real.exp (-(t - w) ^ 2 / σ ^ 2) =
        ∫ u in (0 : ℝ)..(1 / 2), Real.exp (-(t - (1 - u)) ^ 2 / σ ^ 2) := by
      have h := intervalIntegral.integral_comp_sub_left
        (fun w ↦ Real.exp (-(t - w) ^ 2 / σ ^ 2)) (1 : ℝ) (a := (0 : ℝ)) (b := 1 / 2)
      norm_num at h
      exact h.symm
    rw [hsplit, hcomp, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun u ↦
        Real.exp (-(t - (1 - u)) ^ 2 / σ ^ 2)).intervalIntegrable 0 (1 / 2))
      ((by fun_prop : Continuous fun u ↦
        Real.exp (-(t - u) ^ 2 / σ ^ 2)).intervalIntegrable 0 (1 / 2))]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ ?_ (by norm_num)
    · exact ((by fun_prop : Continuous fun u ↦
        Real.exp (-(t - (1 - u)) ^ 2 / σ ^ 2) -
          Real.exp (-(t - u) ^ 2 / σ ^ 2)).intervalIntegrable _ _)
    · intro u hu
      have hgt : -(t - u) ^ 2 / σ ^ 2 < -(t - (1 - u)) ^ 2 / σ ^ 2 := by
        refine div_lt_div_of_pos_right ?_ (sq_pos_of_pos hσ)
        have hdiff : (t - u) ^ 2 - (t - (1 - u)) ^ 2 = (1 - 2 * u) * (2 * t - 1) := by ring
        have hp1 : 0 < 1 - 2 * u := by linarith [hu.2]
        have hp2 : 0 < 2 * t - 1 := by linarith [ht.1]
        linarith [mul_pos hp1 hp2]
      linarith [Real.exp_lt_exp.mpr hgt]
  have h1 : 0 < ∫ t in (5 / 8 : ℝ)..(7 / 8), (ibpGaussConv σ testEta1 t) ^ 2 :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hcont.intervalIntegrable _ _)
      (fun t ht ↦ sq_pos_of_pos (hpos_on t (Set.Ioo_subset_Icc_self ht))) (by norm_num)
  have hle : ∫ t in (5 / 8 : ℝ)..(7 / 8), (ibpGaussConv σ testEta1 t) ^ 2 ≤
      ∫ t in (0 : ℝ)..1, (ibpGaussConv σ testEta1 t) ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_mono_set
      (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (ae_of_all _ fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (Set.Ioc_subset_Ioc (by norm_num) (by norm_num)))
  exact h1.trans_le hle

private lemma integral_sq_ibpGaussConv_testChi_pos {σ : ℝ} (_hσ : 0 < σ) :
    0 < ∫ t : unitInterval, (ibpGaussConv σ testChi (t : ℝ)) ^ 2 := by
  rw [← TauCeti.intervalIntegral_eq_integral_unitInterval
    (f := fun t : ℝ ↦ (ibpGaussConv σ testChi t) ^ 2)]
  have hcont : Continuous (fun t : ℝ ↦ (ibpGaussConv σ testChi t) ^ 2) :=
    (continuous_ibpGaussConv σ integrable_testChi).pow 2
  refine intervalIntegral.intervalIntegral_pos_of_pos (hcont.intervalIntegrable _ _) ?_ zero_lt_one
  intro t
  refine sq_pos_of_pos ?_
  let f1 := Set.indicator (Set.Icc (0 : ℝ) 1) (fun w ↦ Real.exp (-(t - w) ^ 2 / σ ^ 2))
  have heq : (fun w ↦ Real.exp (-(t - w) ^ 2 / σ ^ 2) * testChi w) = f1 := by
    ext w
    by_cases hw : w ∈ Set.Icc (0 : ℝ) 1 <;> simp [testChi, f1, hw]
  rw [ibpGaussConv_def, heq, integral_indicator measurableSet_Icc,
    setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.intervalIntegral_pos_of_pos
    ((by fun_prop : Continuous fun w ↦ Real.exp (-(t - w) ^ 2 / σ ^ 2)).intervalIntegrable _ _)
    (fun w ↦ Real.exp_pos _) zero_lt_one

private lemma testCenter_mem_Ioo {N : ℕ} (a : Fin N) :
    testCenter N a ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
  have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have haN : (a : ℝ) + 1 < (N : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ a.isLt
  have h1 : 0 < ((a : ℝ) + 1) / (2 * ((N : ℝ) + 1)) := by positivity
  have h2 : ((a : ℝ) + 1) / (2 * ((N : ℝ) + 1)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
    linarith
  simp only [testCenter]
  exact ⟨by linarith, by linarith⟩

private lemma testCenter_injective (N : ℕ) :
    Function.Injective (Sum.elim (testCenter N) (fun a ↦ 1 - testCenter N a)) := by
  intro x y hxy
  rcases x with a | a <;> rcases y with b | b
  · have heq : ((a : ℝ) + 1) / (2 * ((N : ℝ) + 1)) = ((b : ℝ) + 1) / (2 * ((N : ℝ) + 1)) := by
      simp only [Sum.elim_inl, testCenter] at hxy; linarith
    have hN : (2 * ((N : ℝ) + 1)) ≠ 0 := by positivity
    have hab : (a : ℝ) = (b : ℝ) := by
      have := (div_left_inj₀ hN).mp heq
      linarith
    exact congrArg Sum.inl (Fin.ext (Nat.cast_injective hab))
  · exfalso
    have ha := (testCenter_mem_Ioo a).1
    have hb := (testCenter_mem_Ioo b).1
    simp only [Sum.elim_inl, Sum.elim_inr] at hxy
    linarith
  · exfalso
    have ha := (testCenter_mem_Ioo a).1
    have hb := (testCenter_mem_Ioo b).1
    simp only [Sum.elim_inr, Sum.elim_inl] at hxy
    linarith
  · have hxy' : testCenter N a = testCenter N b := by
      simp only [Sum.elim_inr] at hxy; linarith
    have heq : ((a : ℝ) + 1) / (2 * ((N : ℝ) + 1)) = ((b : ℝ) + 1) / (2 * ((N : ℝ) + 1)) := by
      simp only [testCenter] at hxy'; linarith
    have hN : (2 * ((N : ℝ) + 1)) ≠ 0 := by positivity
    have hab : (a : ℝ) = (b : ℝ) := by
      have := (div_left_inj₀ hN).mp heq
      linarith
    exact congrArg Sum.inr (Fin.ext (Nat.cast_injective hab))

private lemma integral_sq_ibpGaussConv_testEta0_sum_pos {σ : ℝ} (hσ : 0 < σ) (N : ℕ)
    (v : Fin N → ℝ) (hv : v ≠ 0) :
    0 < ∫ t : unitInterval,
      (ibpGaussConv σ (fun w ↦ ∑ a : Fin N, v a * testEta0 σ (testCenter N a) w) (t : ℝ)) ^ 2 := by
  let φ₀ : ℝ → ℝ := fun w ↦ ∑ a : Fin N, v a * testEta0 σ (testCenter N a) w
  have hφ₀_int : Integrable φ₀ volume :=
    integrable_finsetSum Finset.univ fun a _ ↦ (integrable_testEta0 hσ _).const_mul _
  have h_nn : 0 ≤ ∫ t : unitInterval, (ibpGaussConv σ φ₀ (t : ℝ)) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  refine lt_of_le_of_ne h_nn ?_
  intro hzero
  change 0 = ∫ t : unitInterval, (ibpGaussConv σ φ₀ (t : ℝ)) ^ 2 at hzero
  rw [← TauCeti.intervalIntegral_eq_integral_unitInterval
    (f := fun t : ℝ ↦ (ibpGaussConv σ φ₀ t) ^ 2),
    intervalIntegral.integral_of_le zero_le_one] at hzero
  have hcont := (continuous_ibpGaussConv σ hφ₀_int).pow 2
  have hae0 : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), (ibpGaussConv σ φ₀ t) ^ 2 = 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)).mp hzero.symm
  have hIoo_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ibpGaussConv σ φ₀ t = 0 := by
    have hsub : volume.restrict (Set.Ioo (0 : ℝ) 1) ≤ volume.restrict (Set.Ioc (0 : ℝ) 1) :=
      Measure.restrict_mono Set.Ioo_subset_Ioc_self le_rfl
    filter_upwards [ae_mono hsub hae0] with t ht
    exact sq_eq_zero_iff.mp ht
  have h_on_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ibpGaussConv σ φ₀ t = 0 := by
    intro t ht
    by_contra hne
    let U : Set ℝ := Set.Ioo (0 : ℝ) 1 ∩ {x | ibpGaussConv σ φ₀ x ≠ 0}
    have hU_open : IsOpen U :=
      isOpen_Ioo.inter (isOpen_ne_fun (continuous_ibpGaussConv σ hφ₀_int) continuous_const)
    have hU_pos : 0 < (volume : Measure ℝ) U := hU_open.measure_pos volume ⟨t, ht, hne⟩
    have hU_zero : volume U = 0 := by
      have h0 : volume.restrict (Set.Ioo (0 : ℝ) 1) {x | ibpGaussConv σ φ₀ x ≠ 0} = 0 :=
        ae_iff.mp hIoo_ae
      rw [Measure.restrict_apply' measurableSet_Ioo, Set.inter_comm] at h0
      exact h0
    exact hU_pos.ne' hU_zero
  let pts : Fin N ⊕ Fin N → ℝ := Sum.elim (testCenter N) (fun a ↦ 1 - testCenter N a)
  let w : Fin N ⊕ Fin N → ℝ := Sum.elim v (fun a ↦ -v a)
  have hconv_eq (t : ℝ) : ibpGaussConv σ φ₀ t = (σ * Real.sqrt (Real.pi / 2)) *
      ∑ x : Fin N ⊕ Fin N, w x * RKHS.gaussianKernel (E := ℝ) (Real.sqrt 2 * σ) t (pts x) := by
    have hsum_int : ∀ a ∈ (Finset.univ : Finset (Fin N)),
        Integrable (fun u : ℝ ↦ Real.exp (-(t - u) ^ 2 / σ ^ 2) *
          (v a * testEta0 σ (testCenter N a) u)) volume := fun a _ ↦ by
      have hbd := (integrable_testEta0 hσ (testCenter N a)).const_mul (v a)
      refine hbd.abs.mono' ((by fun_prop : Continuous fun u ↦
        Real.exp (-(t - u) ^ 2 / σ ^ 2)).aestronglyMeasurable.mul hbd.aestronglyMeasurable)
        (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg σ)))
    have h1 : ibpGaussConv σ φ₀ t =
        ∑ a : Fin N, v a * ibpGaussConv σ (testEta0 σ (testCenter N a)) t := by
      simp only [ibpGaussConv_def, φ₀, Finset.mul_sum]; rw [integral_finsetSum Finset.univ hsum_int]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun u ↦ by ring)
    rw [h1, Fintype.sum_sum_type, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    simp_rw [ibpGaussConv_testEta0 hσ, pts, w, Sum.elim_inl, Sum.elim_inr]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpts_Ioo (x : Fin N ⊕ Fin N) : pts x ∈ Set.Ioo (0 : ℝ) 1 := by
    rcases x with a | a <;> have ha := testCenter_mem_Ioo a <;>
      simp only [pts, Sum.elim_inl, Sum.elim_inr] <;>
      exact ⟨by linarith [ha.1, ha.2], by linarith [ha.1, ha.2]⟩
  have hquad : star w ⬝ᵥ
      (RKHS.gramMatrix (RKHS.gaussianKernel (E := ℝ) (Real.sqrt 2 * σ)) pts).mulVec w = 0 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hzero_x := h_on_Ioo (pts x) (hpts_Ioo x); rw [hconv_eq (pts x)] at hzero_x
    have hinner := (mul_eq_zero.mp hzero_x).resolve_left
      (by positivity : (σ * Real.sqrt (Real.pi / 2)) ≠ 0)
    have hcomm : ∑ y : Fin N ⊕ Fin N,
        RKHS.gramMatrix (RKHS.gaussianKernel (E := ℝ) (Real.sqrt 2 * σ)) pts x y * w y = 0 := by
      simp_rw [RKHS.gramMatrix_apply]
      simpa only [mul_comm (RKHS.gaussianKernel (E := ℝ) (Real.sqrt 2 * σ) (pts x) _) (w _)]
        using hinner
    rw [hcomm, mul_zero]
  have hspd := RKHS.isStrictPdKernel_gaussianKernel (E := ℝ) (σ := Real.sqrt 2 * σ) (by positivity)
  have hw0 : w = 0 := by
    by_contra hw_ne
    linarith [(hspd.posDef_gramMatrix (testCenter_injective N)).dotProduct_mulVec_pos hw_ne]
  exact hv (funext fun a ↦ by simpa [w] using congrFun hw0 (Sum.inl a))

private lemma gram_isUnit_indepBridge {d : ℕ} (hd : 2 ≤ d) [NeZero d] {σ : ℝ} (hσ : 0 < σ)
    (N : ℕ) :
    let P_W : Measure C(Cube01 d, ℝ) :=
      ((pinnedBridgeLaw ((MultivariateCopula.indep d).unitProbMeasure : Measure (Cube01 d))
        (continuous_cubeCdf_indep d)) : Measure C(Cube01 d, ℝ))
    let X : C(Cube01 d, ℝ) → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      fun f ↦ ibpGaussianL2OpCont σ hσ (indepBridgeProjCont d f)
    ∃ h_m : Fin N → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      IsUnit (Matrix.of fun a b : Fin N ↦ ∫ f, ⟪X f, h_m a⟫_ℝ * ⟪X f, h_m b⟫_ℝ ∂P_W).det := by
  intro P_W X
  let μ_ind : Measure (Cube01 d) := (MultivariateCopula.indep d).unitProbMeasure
  have hX_lp : MemLp X 2 P_W :=
    memLp_ibpGaussianL2OpCont_indep_pinnedBridgeLaw hσ μ_ind (continuous_cubeCdf_indep d)
  let φ_m (a : Fin N) (r : Fin d) : ℝ → ℝ :=
    if r = ⟨0, by omega⟩ then testEta0 σ (testCenter N a)
    else if r = ⟨1, by omega⟩ then testEta1 else testChi
  have hφ_mem (a : Fin N) : MemLp (piProdFun (φ_m a)) 2 volume :=
    memLp_piProdFun fun r ↦ by
      dsimp only [φ_m]; split_ifs
      · exact memLp_testEta0 hσ _
      · exact memLp_testEta1
      · exact memLp_testChi
  let h_m : Fin N → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun a ↦ (hφ_mem a).toLp (piProdFun (φ_m a))
  refine ⟨h_m, ?_⟩
  let M : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun a b : Fin N ↦ ∫ f, ⟪X f, h_m a⟫_ℝ * ⟪X f, h_m b⟫_ℝ ∂P_W
  by_cases hN : N = 0
  · subst hN; simp
  · have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
    have hsymm : M.IsHermitian := by
      ext a b; simp only [M, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, mul_comm]
    have hpos : M.PosDef := by
      refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun v hv ↦ ?_⟩
      let φ_v (r : Fin d) : ℝ → ℝ :=
        if r = ⟨0, by omega⟩ then fun w ↦ ∑ a : Fin N, v a * testEta0 σ (testCenter N a) w
        else if r = ⟨1, by omega⟩ then testEta1 else testChi
      have hφv_int (r : Fin d) : Integrable (φ_v r) volume := by
        dsimp only [φ_v]; split_ifs
        · exact integrable_finsetSum Finset.univ fun a _ ↦ (integrable_testEta0 hσ _).const_mul _
        · exact integrable_testEta1
        · exact integrable_testChi
      have hφv_mem : MemLp (piProdFun φ_v) 2 volume :=
        memLp_piProdFun fun r ↦ by
          dsimp only [φ_v]; split_ifs
          · have hsum : ∀ s : Finset (Fin N),
                MemLp (fun w ↦ ∑ a ∈ s, v a * testEta0 σ (testCenter N a) w) 2 volume := fun s ↦ by
              induction s using Finset.induction_on with
              | empty => simp
              | insert a t ha ih =>
                exact (((memLp_testEta0 hσ (testCenter N a)).const_mul (v a)).add ih).ae_eq
                  (ae_of_all _ fun w ↦ by simp [Finset.sum_insert ha])
            exact hsum Finset.univ
          · exact memLp_testEta1
          · exact memLp_testChi
      let h_v := hφv_mem.toLp (piProdFun φ_v)
      have hlin : h_v = ∑ a : Fin N, v a • h_m a := by
        have hsum_fn : ∀ s : Finset (Fin N), ∀ᵐ w ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
            ((∑ a ∈ s, v a • h_m a : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) w =
              ∑ a ∈ s, ((v a • h_m a : Lp ℝ 2 volume) :
                EuclideanSpace ℝ (Fin d) → ℝ) w := fun s ↦ by
          induction s using Finset.induction_on with
          | empty =>
            filter_upwards
              [Lp.coeFn_zero ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))] with w hw
            simpa only [Finset.sum_empty, Pi.zero_apply] using hw
          | insert a s ha ih =>
            filter_upwards [Lp.coeFn_add (v a • h_m a) (∑ b ∈ s, v b • h_m b), ih] with w hadd hih
            simp only [Finset.sum_insert ha, hadd, Pi.add_apply, hih]
        have h2 : ∀ a : Fin N, ∀ᵐ w ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
            ((v a • h_m a : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) w =
              v a * piProdFun (φ_m a) w := fun a ↦ by
          filter_upwards [Lp.coeFn_smul (v a) (h_m a), (hφ_mem a).coeFn_toLp] with w hw1 hw2
          simp only [hw1, Pi.smul_apply, smul_eq_mul, h_m, hw2]
        refine Lp.ext ?_
        filter_upwards
          [hφv_mem.coeFn_toLp, hsum_fn Finset.univ, ae_all_iff.mpr h2] with w hw1 hw2 hw3
        rw [hw1, hw2, Finset.sum_congr rfl fun a _ ↦ hw3 a, piProdFun_apply]
        let r0 : Fin d := ⟨0, by omega⟩
        rw [← Finset.mul_prod_erase Finset.univ (fun r : Fin d ↦ φ_v r (w r)) (Finset.mem_univ r0)]
        simp only [φ_v, r0, ↓reduceIte, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [piProdFun_apply, ← Finset.mul_prod_erase Finset.univ
          (fun r : Fin d ↦ φ_m a r (w r)) (Finset.mem_univ r0), mul_assoc]
        have hhead : φ_m a r0 (w r0) = testEta0 σ (testCenter N a) (w r0) := by
          simp only [φ_m, r0, ↓reduceIte]
        rw [hhead]; dsimp only [r0]
        refine congrArg (v a * ·) (congrArg (testEta0 σ (testCenter N a) (w ⟨0, by omega⟩) * ·)
          (Finset.prod_congr rfl fun r hr ↦ ?_))
        have hr0 : r ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hr).1
        simp only [φ_m, hr0, ↓reduceIte]
      have hX_inner (a : Fin N) : MemLp (fun f : C(Cube01 d, ℝ) ↦ ⟪X f, h_m a⟫_ℝ) 2 P_W :=
        have hc : Continuous (fun f : C(Cube01 d, ℝ) ↦ ⟪h_m a, X f⟫_ℝ) :=
          (innerSL ℝ (h_m a)).continuous.comp
            ((ibpGaussianL2OpCont σ hσ).comp (indepBridgeProjCont d)).continuous
        (hX_lp.norm.const_mul ‖h_m a‖).mono'
          (hc.aestronglyMeasurable.congr (ae_of_all _ fun f ↦ real_inner_comm (X f) (h_m a)))
          (ae_of_all _ fun f ↦ by
            simpa [Real.norm_eq_abs, mul_comm] using abs_real_inner_le_norm (X f) (h_m a))
      have hint_ab (a b : Fin N) :
          Integrable (fun f : C(Cube01 d, ℝ) ↦ ⟪X f, h_m a⟫_ℝ * ⟪X f, h_m b⟫_ℝ) P_W :=
        (hX_inner a).integrable_mul (hX_inner b)
      have hdot_eq : star v ⬝ᵥ M *ᵥ v = ∫ f, ⟪X f, h_v⟫_ℝ ^ 2 ∂P_W := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, M, Matrix.of_apply]
        have hint_abv (a b : Fin N) :
            Integrable (fun f ↦ (v a * ⟪X f, h_m a⟫_ℝ) * (v b * ⟪X f, h_m b⟫_ℝ)) P_W :=
          ((hint_ab a b).const_mul (v a * v b)).congr (ae_of_all _ fun f ↦ by ring)
        have h1 : ∑ a : Fin N, v a *
              ∑ b : Fin N, (∫ f, ⟪X f, h_m a⟫_ℝ * ⟪X f, h_m b⟫_ℝ ∂P_W) * v b =
            ∑ a : Fin N, ∫ f, ∑ b : Fin N,
              (v a * ⟪X f, h_m a⟫_ℝ) * (v b * ⟪X f, h_m b⟫_ℝ) ∂P_W := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum, integral_finsetSum Finset.univ fun b _ ↦ hint_abv a b]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← integral_mul_const, ← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun f ↦ by ring)
        rw [h1, ← integral_finsetSum Finset.univ fun a _ ↦
            integrable_finsetSum Finset.univ fun b _ ↦ hint_abv a b]
        refine integral_congr_ae (ae_of_all _ fun f ↦ ?_)
        dsimp only; rw [hlin, inner_sum, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by
            rw [inner_smul_right, inner_smul_right]
      rw [hdot_eq]
      have hanti0 : ∀ w : ℝ, φ_v ⟨0, by omega⟩ (1 - w) = -φ_v ⟨0, by omega⟩ w := fun w ↦ by
        simp only [φ_v, ↓reduceIte, testEta0_antisymm, mul_neg, Finset.sum_neg_distrib]
      have hanti1 : ∀ w : ℝ, φ_v ⟨1, by omega⟩ (1 - w) = -φ_v ⟨1, by omega⟩ w := fun w ↦ by
        have h01 : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
        simp only [φ_v, h01, ↓reduceIte, testEta1_antisymm]
      rw [integral_sq_inner_ibpGaussianL2OpCont_indep hd hσ φ_v hφv_int hφv_mem hanti0 hanti1]
      refine mul_pos (sq_pos_of_pos (pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) d))
        (Finset.prod_pos fun r _ ↦ ?_)
      dsimp only [φ_v]; split_ifs
      · exact integral_sq_ibpGaussConv_testEta0_sum_pos hσ N v hv
      · exact integral_sq_ibpGaussConv_testEta1_pos hσ
      · exact integral_sq_ibpGaussConv_testChi_pos hσ
    exact isUnit_iff_ne_zero.mpr hpos.det_pos.ne'

/-- **Infinite-rank chi-square limit under `MultivariateCopula.indep d` (`2 ≤ d`)**:
under `P_W := pinnedBridgeLaw (MultivariateCopula.indep d).unitProbMeasure`, the projected
Hilbert-embedded bridge `X f := ibpGaussianL2OpCont σ hσ (indepBridgeProjCont d f)` admits a
strictly positive summable weight sequence `lam : ℕ → ℝ` whose weighted chi-square series law
matches `P_W.map (fun f ↦ c * ‖X f‖^2)` for all `c > 0`. -/
theorem exists_pos_summable_map_norm_sq_eq_indepBridge {d : ℕ} (hd : 2 ≤ d) {σ : ℝ} (hσ : 0 < σ) :
    let _ : NeZero d := ⟨by omega⟩
    let P_W : Measure C(Cube01 d, ℝ) :=
      ((pinnedBridgeLaw ((MultivariateCopula.indep d).unitProbMeasure : Measure (Cube01 d))
        (continuous_cubeCdf_indep d)) : Measure C(Cube01 d, ℝ))
    let X : C(Cube01 d, ℝ) → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      fun f ↦ ibpGaussianL2OpCont σ hσ (indepBridgeProjCont d f)
    ∃ lam : ℕ → ℝ, (∀ i : ℕ, 0 < lam i) ∧ Summable lam ∧
      (∑' i : ℕ, lam i) = ∫ f, ‖X f‖ ^ 2 ∂P_W ∧
      P_W.map (fun f ↦ ‖X f‖ ^ 2) =
        stdNormalSeqMeasure.map (fun z : ℕ → ℝ ↦ ∑' i : ℕ, lam i * (z i) ^ 2) ∧
      ∀ {c : ℝ}, 0 < c → (∀ i : ℕ, 0 < c * lam i) ∧
        P_W.map (fun f ↦ c * ‖X f‖ ^ 2) =
          stdNormalSeqMeasure.map (fun z : ℕ → ℝ ↦ ∑' i : ℕ, (c * lam i) * (z i) ^ 2) := by
  intro _ P_W X
  let μ_ind : Measure (Cube01 d) := (MultivariateCopula.indep d).unitProbMeasure
  have hX_lp : MemLp X 2 P_W :=
    memLp_ibpGaussianL2OpCont_indep_pinnedBridgeLaw hσ μ_ind (continuous_cubeCdf_indep d)
  have hX0 : ∫ f, X f ∂P_W = 0 :=
    integral_ibpGaussianL2OpCont_indep_pinnedBridgeLaw hσ μ_ind (continuous_cubeCdf_indep d)
  let T : C(Cube01 d, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (ibpGaussianL2OpCont σ hσ).comp (indepBridgeProjCont d)
  let S : Submodule ℝ (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    (LinearMap.range T.toLinearMap).topologicalClosure
  have : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : SecondCountableTopology S := by
    have hr : TopologicalSpace.IsSeparable (SetLike.coe S) := by
      rw [Submodule.topologicalClosure_coe]
      exact (TopologicalSpace.isSeparable_range T.continuous).closure
    exact hr.secondCountableTopology
  let : MeasurableSpace S := borel S
  have : BorelSpace S := ⟨rfl⟩
  let X_S : C(Cube01 d, ℝ) → S := fun f ↦ ⟨T f, Submodule.le_topologicalClosure _ ⟨f, rfl⟩⟩
  have hX_S_cont : Continuous X_S := T.continuous.subtype_mk _
  have hX_S_lp : MemLp X_S 2 P_W :=
    hX_lp.norm.mono' hX_S_cont.aestronglyMeasurable (ae_of_all _ fun _ ↦ le_rfl)
  have hX_S0 : ∫ f, X_S f ∂P_W = 0 := Subtype.ext (by
    change S.subtypeL (∫ f, X_S f ∂P_W) = 0
    rw [← ContinuousLinearMap.integral_comp_comm S.subtypeL (hX_S_lp.integrable one_le_two)]
    exact hX0)
  have hL2_S (h : S) : ∃ Y : ℕ → C(Cube01 d, ℝ) → ℝ,
      (∀ m, HasGaussianLaw (Y m) P_W) ∧ (∀ m, ∫ f, Y m f ∂P_W = 0) ∧
      Tendsto (fun m ↦ ∫ f, (Y m f - ⟪X_S f, h⟫_ℝ) ^ 2 ∂P_W) atTop (𝓝 0) := by
    let ℓ : C(Cube01 d, ℝ) →L[ℝ] ℝ := (innerSL ℝ (h : Lp ℝ 2 _)).comp T
    refine ⟨fun m f ↦ ℓ (cubeBernsteinApprox d m f),
      fun m ↦ (hasGaussianLaw_continuousLinear_pinnedBridgeLaw μ_ind (continuous_cubeCdf_indep d)
        (ℓ.comp (cubeBernsteinApprox d m))).1,
      fun m ↦ (hasGaussianLaw_continuousLinear_pinnedBridgeLaw μ_ind (continuous_cubeCdf_indep d)
        (ℓ.comp (cubeBernsteinApprox d m))).2.1, ?_⟩
    have ht := tendsto_l2_cubeBernsteinApprox_of_isGaussianProcess (B := id) aemeasurable_id
      (isGaussianProcess_eval_pinnedBridgeLaw μ_ind (continuous_cubeCdf_indep d))
      (integral_eval_pinnedBridgeLaw μ_ind (continuous_cubeCdf_indep d)) ℓ
    refine ht.congr fun m ↦ integral_congr_ae (ae_of_all _ fun f ↦ ?_)
    simp only [ℓ, X_S, T, ContinuousLinearMap.comp_apply, innerSL_apply_apply, Submodule.coe_inner,
      id_eq]
    rw [real_inner_comm ((ibpGaussianL2OpCont σ hσ) ((indepBridgeProjCont d) f)) (h : Lp ℝ 2 _)]
  have hgram_S (N : ℕ) : ∃ h_m : Fin N → S,
      IsUnit (Matrix.of fun a b : Fin N ↦ ∫ f, ⟪X_S f, h_m a⟫_ℝ * ⟪X_S f, h_m b⟫_ℝ ∂P_W).det := by
    obtain ⟨h_m, hdet⟩ := gram_isUnit_indepBridge hd hσ N
    refine ⟨fun a ↦ S.orthogonalProjectionOnto (h_m a), ?_⟩
    have heq : (Matrix.of fun a b : Fin N ↦
        ∫ f, ⟪X_S f, S.orthogonalProjectionOnto (h_m a)⟫_ℝ *
          ⟪X_S f, S.orthogonalProjectionOnto (h_m b)⟫_ℝ ∂P_W) =
        Matrix.of fun a b : Fin N ↦ ∫ f, ⟪X f, h_m a⟫_ℝ * ⟪X f, h_m b⟫_ℝ ∂P_W := by
      ext a b; refine integral_congr_ae (ae_of_all _ fun f ↦ ?_)
      simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]; rfl
    rw [heq]; exact hdet
  have hres := exists_pos_summable_map_norm_sq_eq_of_tendsto_l2_of_gram hX_S_lp hX_S0 hL2_S hgram_S
  have hnorm_eq (f : C(Cube01 d, ℝ)) : ‖X_S f‖ = ‖X f‖ := rfl
  simpa only [hnorm_eq] using hres

end BridgeChiSquare

end ProbabilityTheory
