module

public import PaperLib.Analysis.LaplaceTransform.EmpiricalLaplaceLog
public import Mathlib.Probability.CDF

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bromwich Decompounding Estimators: Definitions, Measurability, and Worst-Case Bounds

This module defines the truncated Bromwich decompounding cumulative distribution function
estimator `Statistics.bromwichDecompoundEst` (for a known Poisson jump rate $\lambda > 0$) and its
data-driven counterpart `Statistics.dataDrivenBromwichDecompoundEst` (plugging in the empirical
rate estimator $-\log \widehat{p}_0(x, m)$ from the empirical zero-atom proportion). It establishes
congruence on the first $m$ coordinates, Borel measurability, interval integrability of the
regularized Bromwich integrand, and a worst-case $O(m^4)$ deterministic error envelope for
arbitrary nonnegative sample sequences.

## Main declarations

- `Statistics.bromwichDecompoundEst`, `Statistics.bromwichDecompoundEst_def`,
  `Statistics.bromwichDecompoundEst_of_not_admissible`, `Statistics.bromwichDecompoundEst_congr_lt`,
  `Statistics.measurable_bromwichDecompoundEst`: fixed-rate truncated Bromwich decompounding
  estimator, unfolding/support/congruence API, and Borel measurability.
- `Statistics.dataDrivenBromwichDecompoundEst`,
  `Statistics.dataDrivenBromwichDecompoundEst_eq_bromwichDecompoundEst`,
  `Statistics.dataDrivenBromwichDecompoundEst_def`,
  `Statistics.dataDrivenBromwichDecompoundEst_of_not_admissible`,
  `Statistics.dataDrivenBromwichDecompoundEst_congr_lt`,
  `Statistics.measurable_dataDrivenBromwichDecompoundEst`: data-driven truncated Bromwich
  decompounding estimator using $\widehat{\lambda}_m = -\log \widehat{p}_0(x, m)$ and its API.
- `Statistics.intervalIntegrable_bromwichIntegrand`: interval integrability of the Bromwich
  decompounding integrand along `[-U, U]`.
- `Statistics.abs_bromwichDecompoundEst_sub_cdf_le`: deterministic $O(m^4)$ worst-case error
  envelope for nonnegative sample vectors.
-/

public section

namespace Statistics

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Interval NNReal ENNReal Nat

/-!
## Bromwich Decompounding Estimators and Measurability
-/

/-- Fixed-rate truncated Bromwich decompounding estimator for the jump-size cumulative distribution
function at `w`, evaluated from a sample sequence `x : ℕ → ℝ` of size `m` along abscissa `c` with
known Poisson rate `lam`. Returns `0` unless `0 < pZero x m < 1`. -/
noncomputable def bromwichDecompoundEst (lam c : ℝ) (x : ℕ → ℝ) (m : ℕ) (w : ℝ) : ℝ :=
  if 0 < LaplaceTransform.pZero x m ∧ LaplaceTransform.pZero x m < 1 then
    ((1 / (2 * Real.pi)) *
      ∫ y in (-Real.sqrt m)..(Real.sqrt m),
        Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * (w : ℂ)) *
          ((1 / ((c : ℂ) + (y : ℂ) * Complex.I)) *
            (1 + (1 / (lam : ℂ)) *
              Complex.log (LaplaceTransform.expSampleSum x m
                ((c : ℂ) + (y : ℂ) * Complex.I))))).re
  else 0

/-- Unfolding lemma for `Statistics.bromwichDecompoundEst`. -/
theorem bromwichDecompoundEst_def (lam c : ℝ) (x : ℕ → ℝ) (m : ℕ) (w : ℝ) :
    bromwichDecompoundEst lam c x m w =
      if 0 < LaplaceTransform.pZero x m ∧ LaplaceTransform.pZero x m < 1 then
        ((1 / (2 * Real.pi)) *
          ∫ y in (-Real.sqrt m)..(Real.sqrt m),
            Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * (w : ℂ)) *
              ((1 / ((c : ℂ) + (y : ℂ) * Complex.I)) *
                (1 + (1 / (lam : ℂ)) *
                  Complex.log (LaplaceTransform.expSampleSum x m
                    ((c : ℂ) + (y : ℂ) * Complex.I))))).re
      else 0 := by
  unfold bromwichDecompoundEst; rfl

/-- Outside the admissible region `0 < pZero x m < 1`, `bromwichDecompoundEst` evaluates to `0`. -/
@[simp, grind =]
theorem bromwichDecompoundEst_of_not_admissible {lam c : ℝ} {x : ℕ → ℝ} {m : ℕ} {w : ℝ}
    (h : ¬ (0 < LaplaceTransform.pZero x m ∧ LaplaceTransform.pZero x m < 1)) :
    bromwichDecompoundEst lam c x m w = 0 := by
  rw [bromwichDecompoundEst_def, ite_eq_right_iff.mpr fun ha ↦ absurd ha h]

/-- `bromwichDecompoundEst` depends on the sample sequence `x` only through `x j` for `j < m`. -/
theorem bromwichDecompoundEst_congr_lt {lam c : ℝ} {x₁ x₂ : ℕ → ℝ} {m : ℕ} {w : ℝ}
    (h : ∀ j < m, x₁ j = x₂ j) :
    bromwichDecompoundEst lam c x₁ m w = bromwichDecompoundEst lam c x₂ m w := by
  have hp : LaplaceTransform.pZero x₁ m = LaplaceTransform.pZero x₂ m := by
    simp only [LaplaceTransform.pZero_def]
    congr 3
    exact Finset.filter_congr fun j hj ↦ by simp [h j (Finset.mem_range.mp hj)]
  have hs : ∀ z : ℂ,
      LaplaceTransform.expSampleSum x₁ m z = LaplaceTransform.expSampleSum x₂ m z := fun z ↦ by
    simp only [LaplaceTransform.expSampleSum_def]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.mem_range.mp hj)]
  simp only [bromwichDecompoundEst_def, hp]
  split_ifs
  · congr 2
    exact intervalIntegral.integral_congr fun y _ ↦ by rw [hs]
  · rfl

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

private lemma measurable_bromwichDecompoundEst_of_measurable {m : ℕ} (c w : ℝ)
    {lamFn : (Fin m → ℝ) → ℝ} (hlam : Measurable lamFn) :
    Measurable fun y : Fin m → ℝ ↦
      bromwichDecompoundEst (lamFn y) c (fun j ↦ if h : j < m then y ⟨j, h⟩ else 0) m w := by
  let extY : (Fin m → ℝ) → ℕ → ℝ := fun y j ↦ if h : j < m then y ⟨j, h⟩ else 0
  let s : Set ℝ := Set.Ioc (-Real.sqrt m) (Real.sqrt m)
  let G : (Fin m → ℝ) × ℝ → ℂ := fun p ↦
    Complex.exp (((c : ℂ) + (p.2 : ℂ) * Complex.I) * (w : ℂ)) *
      ((1 / ((c : ℂ) + (p.2 : ℂ) * Complex.I)) *
        (1 + (1 / (lamFn p.1 : ℂ)) *
          Complex.log (LaplaceTransform.expSampleSum (extY p.1) m
            ((c : ℂ) + (p.2 : ℂ) * Complex.I))))
  have hG_meas : Measurable G := by
    have hz : Measurable fun p : (Fin m → ℝ) × ℝ ↦ (c : ℂ) + (p.2 : ℂ) * Complex.I :=
      measurable_const.add ((Complex.continuous_ofReal.measurable.comp measurable_snd).mul
        measurable_const)
    have hsum : Measurable fun p : (Fin m → ℝ) × ℝ ↦
        LaplaceTransform.expSampleSum (extY p.1) m ((c : ℂ) + (p.2 : ℂ) * Complex.I) := by
      have heq : (fun p : (Fin m → ℝ) × ℝ ↦
          LaplaceTransform.expSampleSum (extY p.1) m ((c : ℂ) + (p.2 : ℂ) * Complex.I)) =
          fun p : (Fin m → ℝ) × ℝ ↦ (1 / (m : ℂ)) * ∑ j : Fin m,
            Complex.exp (-((c : ℂ) + (p.2 : ℂ) * Complex.I) * (p.1 j : ℂ)) := by
        ext p
        rw [LaplaceTransform.expSampleSum_def, ← Fin.sum_univ_eq_sum_range]
        simp [extY]
      rw [heq]
      refine measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun j _ ↦ ?_)
      exact Complex.continuous_exp.measurable.comp
        ((hz.neg).mul (Complex.continuous_ofReal.measurable.comp
          ((measurable_pi_apply j).comp measurable_fst)))
    have hlamC : Measurable fun p : (Fin m → ℝ) × ℝ ↦ (lamFn p.1 : ℂ) :=
      Complex.continuous_ofReal.measurable.comp (hlam.comp measurable_fst)
    exact (Complex.continuous_exp.measurable.comp (hz.mul measurable_const)).mul
      ((measurable_const.div hz).mul (measurable_const.add
        ((measurable_const.div hlamC).mul (Complex.measurable_log.comp hsum))))
  have hI_meas : Measurable fun y : Fin m → ℝ ↦ ∫ t in s, G (y, t) := by
    have : IsFiniteMeasure (volume.restrict s) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    exact hG_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hAdm_meas : MeasurableSet {y : Fin m → ℝ |
      0 < LaplaceTransform.pZero (extY y) m ∧ LaplaceTransform.pZero (extY y) m < 1} :=
    (measurableSet_lt measurable_const (measurable_pZero_fin m)).inter
      (measurableSet_lt (measurable_pZero_fin m) measurable_const)
  have heq : (fun y : Fin m → ℝ ↦ bromwichDecompoundEst (lamFn y) c (extY y) m w) =
      fun y : Fin m → ℝ ↦
        if 0 < LaplaceTransform.pZero (extY y) m ∧ LaplaceTransform.pZero (extY y) m < 1 then
          ((1 / (2 * (Real.pi : ℂ))) * ∫ t in s, G (y, t)).re
        else 0 := by
    ext y
    rw [bromwichDecompoundEst_def]
    split_ifs
    · rw [intervalIntegral.integral_of_le (by linarith [Real.sqrt_nonneg m])]
    · rfl
  rw [heq]
  exact Measurable.ite hAdm_meas
    (Complex.continuous_re.measurable.comp (measurable_const.mul hI_meas)) measurable_const

/-- Borel measurability of `bromwichDecompoundEst` with respect to the first `m` sample
coordinates. -/
@[fun_prop]
theorem measurable_bromwichDecompoundEst (lam c : ℝ) (m : ℕ) (w : ℝ) :
    Measurable fun y : Fin m → ℝ ↦
      bromwichDecompoundEst lam c (fun j ↦ if h : j < m then y ⟨j, h⟩ else 0) m w :=
  measurable_bromwichDecompoundEst_of_measurable c w measurable_const

/-- Data-driven truncated Bromwich decompounding estimator obtained by substituting the empirical
rate estimator `-Real.log (LaplaceTransform.pZero x m)` into `Statistics.bromwichDecompoundEst`. -/
noncomputable def dataDrivenBromwichDecompoundEst (c : ℝ) (x : ℕ → ℝ) (m : ℕ) (w : ℝ) : ℝ :=
  bromwichDecompoundEst (-Real.log (LaplaceTransform.pZero x m)) c x m w

/-- Expression of `Statistics.dataDrivenBromwichDecompoundEst` via
`Statistics.bromwichDecompoundEst`. -/
theorem dataDrivenBromwichDecompoundEst_eq_bromwichDecompoundEst
    (c : ℝ) (x : ℕ → ℝ) (m : ℕ) (w : ℝ) :
    dataDrivenBromwichDecompoundEst c x m w =
      bromwichDecompoundEst (-Real.log (LaplaceTransform.pZero x m)) c x m w := by
  unfold dataDrivenBromwichDecompoundEst; rfl

/-- Unfolding lemma for `Statistics.dataDrivenBromwichDecompoundEst`. -/
theorem dataDrivenBromwichDecompoundEst_def (c : ℝ) (x : ℕ → ℝ) (m : ℕ) (w : ℝ) :
    dataDrivenBromwichDecompoundEst c x m w =
      if 0 < LaplaceTransform.pZero x m ∧ LaplaceTransform.pZero x m < 1 then
        ((1 / (2 * Real.pi)) *
          ∫ y in (-Real.sqrt m)..(Real.sqrt m),
            Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * (w : ℂ)) *
              ((1 / ((c : ℂ) + (y : ℂ) * Complex.I)) *
                (1 + (1 / ((-Real.log (LaplaceTransform.pZero x m) : ℝ) : ℂ)) *
                  Complex.log (LaplaceTransform.expSampleSum x m
                    ((c : ℂ) + (y : ℂ) * Complex.I))))).re
      else 0 := by
  rw [dataDrivenBromwichDecompoundEst_eq_bromwichDecompoundEst, bromwichDecompoundEst_def]

/-- Outside the admissible region `0 < pZero x m < 1`, `dataDrivenBromwichDecompoundEst` evaluates
to `0`. -/
@[simp, grind =]
theorem dataDrivenBromwichDecompoundEst_of_not_admissible
    {c : ℝ} {x : ℕ → ℝ} {m : ℕ} {w : ℝ}
    (h : ¬ (0 < LaplaceTransform.pZero x m ∧ LaplaceTransform.pZero x m < 1)) :
    dataDrivenBromwichDecompoundEst c x m w = 0 := by
  rw [dataDrivenBromwichDecompoundEst_eq_bromwichDecompoundEst,
    bromwichDecompoundEst_of_not_admissible h]

/-- `dataDrivenBromwichDecompoundEst` depends on `x` only through `x j` for `j < m`. -/
theorem dataDrivenBromwichDecompoundEst_congr_lt {c : ℝ} {x₁ x₂ : ℕ → ℝ} {m : ℕ} {w : ℝ}
    (h : ∀ j < m, x₁ j = x₂ j) :
    dataDrivenBromwichDecompoundEst c x₁ m w = dataDrivenBromwichDecompoundEst c x₂ m w := by
  have hp : LaplaceTransform.pZero x₁ m = LaplaceTransform.pZero x₂ m := by
    simp only [LaplaceTransform.pZero_def]
    congr 3
    exact Finset.filter_congr fun j hj ↦ by simp [h j (Finset.mem_range.mp hj)]
  rw [dataDrivenBromwichDecompoundEst_eq_bromwichDecompoundEst,
    dataDrivenBromwichDecompoundEst_eq_bromwichDecompoundEst, hp]
  exact bromwichDecompoundEst_congr_lt h

/-- Borel measurability of `dataDrivenBromwichDecompoundEst` with respect to the first `m` sample
coordinates. -/
@[fun_prop]
theorem measurable_dataDrivenBromwichDecompoundEst (c : ℝ) (m : ℕ) (w : ℝ) :
    Measurable fun y : Fin m → ℝ ↦
      dataDrivenBromwichDecompoundEst c (fun j ↦ if h : j < m then y ⟨j, h⟩ else 0) m w := by
  simp_rw [dataDrivenBromwichDecompoundEst_eq_bromwichDecompoundEst]
  exact measurable_bromwichDecompoundEst_of_measurable c w
    ((Real.measurable_log.comp (measurable_pZero_fin m)).neg)

/-!
## Integrability and Worst-Case Polynomial Envelope
-/

/-- The complex Bromwich decompounding integrand is interval integrable on `[-U, U]` for every
`c > 0`, `lam`, `w`, `x`, `m`, and `U`. -/
theorem intervalIntegrable_bromwichIntegrand (lam c w : ℝ) (hc : 0 < c)
    (x : ℕ → ℝ) (m : ℕ) (U : ℝ) :
    IntervalIntegrable (fun y : ℝ ↦
      Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * (w : ℂ)) *
        ((1 / ((c : ℂ) + (y : ℂ) * Complex.I)) *
          (1 + (1 / (lam : ℂ)) *
            Complex.log (LaplaceTransform.expSampleSum x m
              ((c : ℂ) + (y : ℂ) * Complex.I))))) volume (-U) U := by
  let f₁ : ℝ → ℂ := fun y ↦
    Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * (w : ℂ)) *
      (1 / ((c : ℂ) + (y : ℂ) * Complex.I))
  let f₂ : ℝ → ℂ := fun y ↦
    1 + (1 / (lam : ℂ)) *
      Complex.log (LaplaceTransform.expSampleSum x m ((c : ℂ) + (y : ℂ) * Complex.I))
  have hf₁_cont : Continuous f₁ := by
    refine (Complex.continuous_exp.comp (by fun_prop)).mul (continuous_const.div (by fun_prop) ?_)
    intro y hy
    have hre := congrArg Complex.re hy
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, Complex.zero_re] at hre
    linarith
  have hlog_int : IntervalIntegrable (fun y : ℝ ↦
      1 + ‖(1 / (lam : ℂ))‖ *
        ‖Complex.log (LaplaceTransform.expSampleSum x m
          ((c : ℂ) + (y : ℂ) * Complex.I))‖) volume (-U) U :=
    intervalIntegrable_const.add
      ((LaplaceTransform.intervalIntegrable_norm_complexLog_expSampleSum x m c U).const_mul _)
  have hf₂_meas : Measurable f₂ := by
    have hsum : Measurable fun y : ℝ ↦
        LaplaceTransform.expSampleSum x m ((c : ℂ) + (y : ℂ) * Complex.I) := by
      simp_rw [LaplaceTransform.expSampleSum_def]
      refine measurable_const.mul (Finset.measurable_fun_sum _ fun j _ ↦ ?_)
      exact Complex.continuous_exp.measurable.comp (by fun_prop)
    exact measurable_const.add (measurable_const.mul (Complex.measurable_log.comp hsum))
  have hf₂_int : IntervalIntegrable f₂ volume (-U) U := by
    refine hlog_int.mono_fun hf₂_meas.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (by positivity)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul]
  have hf_eq : (fun y : ℝ ↦ f₁ y * f₂ y) = fun y : ℝ ↦
      Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * (w : ℂ)) *
        ((1 / ((c : ℂ) + (y : ℂ) * Complex.I)) * f₂ y) := by
    ext y; ring
  rw [← hf_eq]
  exact hf₂_int.continuousOn_mul hf₁_cont.continuousOn

private lemma ofReal_one_div_two_pi : ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 / (2 * (Real.pi : ℂ)) := by
  push_cast; rfl

private lemma pZero_ge_inv_of_pos {x : ℕ → ℝ} {m : ℕ} (hp : 0 < LaplaceTransform.pZero x m) :
    1 / (m : ℝ) ≤ LaplaceTransform.pZero x m := by
  rw [LaplaceTransform.pZero_def] at hp ⊢
  have hm : 0 < m := by
    by_contra h0
    have : m = 0 := by omega
    subst this; simp at hp
  have hcard : 0 < ((Finset.range m).filter (fun j ↦ x j = 0)).card := by
    by_contra h0
    have : ((Finset.range m).filter (fun j ↦ x j = 0)).card = 0 := by omega
    rw [this] at hp; simp at hp
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg m)

/-- Deterministic worst-case polynomial envelope for `bromwichDecompoundEst`: whenever `1 ≤ m`,
all first `m` observations are nonnegative, and `lam'` satisfies `0 < lam'` and `1 / lam' ≤
B_lam * m` on admissible samples, `|bromwichDecompoundEst lam' c x m w - cdf ν w| ≤ C_bad * m^4`
for a positive constant `C_bad` depending only on `c`, `w`, and `B_lam`. -/
theorem abs_bromwichDecompoundEst_sub_cdf_le {c w B_lam : ℝ} (hc : 0 < c) (hB : 0 ≤ B_lam)
    {ν : Measure ℝ} :
    ∃ C_bad > 0, ∀ {m : ℕ} {x : ℕ → ℝ} {lam' : ℝ},
      1 ≤ m → (∀ j < m, 0 ≤ x j) →
      (0 < LaplaceTransform.pZero x m ∧ LaplaceTransform.pZero x m < 1 →
        0 < lam' ∧ 1 / lam' ≤ B_lam * (m : ℝ)) →
      |bromwichDecompoundEst lam' c x m w - ProbabilityTheory.cdf ν w| ≤ C_bad * (m : ℝ) ^ 4 := by
  let C_log : ℝ := (2 * (2 + 8 / c ^ 2) + (14 + 32 / c ^ 2) * (7 * c / 2 + 8 / c)) +
    2 * Real.pi
  let C_bad : ℝ := 1 + (Real.exp (c * w) / (2 * Real.pi * c)) * (2 + B_lam * C_log)
  refine ⟨C_bad, by positivity, fun {m x lam'} hm hx hlam_bd ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge_one : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcdf_bd : |ProbabilityTheory.cdf ν w| ≤ 1 := by
    rw [abs_of_nonneg (ProbabilityTheory.cdf_nonneg ν w)]
    exact ProbabilityTheory.cdf_le_one ν w
  by_cases hadm : 0 < LaplaceTransform.pZero x m ∧ LaplaceTransform.pZero x m < 1
  · obtain ⟨hlam'_pos, hinv_lam'⟩ := hlam_bd hadm
    have hp0_ge : 1 / (m : ℝ) ≤ LaplaceTransform.pZero x m := pZero_ge_inv_of_pos hadm.1
    have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
    have hsqrt_le : Real.sqrt m ≤ m :=
      Real.sqrt_le_iff.mpr ⟨hm_pos.le, by nlinarith⟩
    have hlog_int := LaplaceTransform.integral_norm_complexLog_expSampleSum_le
      hm hx hc hsqrt_pos (one_div_pos.mpr hm_pos) hp0_ge
    rw [Real.sq_sqrt hm_pos.le, one_div_one_div] at hlog_int
    have hlog_m : Real.log (m : ℝ) ≤ m := by linarith [Real.log_le_sub_one_of_pos hm_pos]
    have hlog_bd : ∫ y in (-Real.sqrt m)..(Real.sqrt m),
        ‖Complex.log (LaplaceTransform.expSampleSum x m ((c : ℂ) + (y : ℂ) * Complex.I))‖ ≤
        C_log * (m : ℝ) ^ 3 := by
      have h1 : 2 * Real.sqrt m * (2 + 8 * (m : ℝ) / c ^ 2) ≤
          2 * (2 + 8 / c ^ 2) * (m : ℝ) ^ 2 := by
        calc 2 * Real.sqrt m * (2 + 8 * (m : ℝ) / c ^ 2)
            ≤ 2 * (m : ℝ) * (2 * (m : ℝ) + 8 * (m : ℝ) / c ^ 2) := by
              gcongr; exact le_mul_of_one_le_right zero_le_two hm_ge_one
          _ = 2 * (2 + 8 / c ^ 2) * (m : ℝ) ^ 2 := by ring
      have h2 : (14 + 32 * (m : ℝ) / c ^ 2) * (7 * c / 2 + 8 * (m : ℝ) / c) ≤
          (14 + 32 / c ^ 2) * (7 * c / 2 + 8 / c) * (m : ℝ) ^ 2 := by
        calc (14 + 32 * (m : ℝ) / c ^ 2) * (7 * c / 2 + 8 * (m : ℝ) / c)
            ≤ (14 * (m : ℝ) + 32 * (m : ℝ) / c ^ 2) *
                (7 * c / 2 * (m : ℝ) + 8 * (m : ℝ) / c) := by
              gcongr
              · exact le_mul_of_one_le_right (by positivity) hm_ge_one
              · exact le_mul_of_one_le_right (by positivity) hm_ge_one
          _ = (14 + 32 / c ^ 2) * (7 * c / 2 + 8 / c) * (m : ℝ) ^ 2 := by ring
      have h3 : (2 * (2 + 8 / c ^ 2) * (m : ℝ) ^ 2 +
            (14 + 32 / c ^ 2) * (7 * c / 2 + 8 / c) * (m : ℝ) ^ 2) * Real.log (m : ℝ) ≤
          (2 * (2 + 8 / c ^ 2) + (14 + 32 / c ^ 2) * (7 * c / 2 + 8 / c)) * (m : ℝ) ^ 3 := by
        have hlnn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm_ge_one
        calc (2 * (2 + 8 / c ^ 2) * (m : ℝ) ^ 2 +
              (14 + 32 / c ^ 2) * (7 * c / 2 + 8 / c) * (m : ℝ) ^ 2) * Real.log (m : ℝ)
            ≤ (2 * (2 + 8 / c ^ 2) + (14 + 32 / c ^ 2) * (7 * c / 2 + 8 / c)) *
                (m : ℝ) ^ 2 * (m : ℝ) := by
              rw [add_mul (2 * (2 + 8 / c ^ 2)) _ ((m : ℝ) ^ 2)]
              exact mul_le_mul_of_nonneg_left hlog_m (by positivity)
          _ = (2 * (2 + 8 / c ^ 2) + (14 + 32 / c ^ 2) * (7 * c / 2 + 8 / c)) *
                (m : ℝ) ^ 3 := by ring
      have h4 : 2 * Real.sqrt m * Real.pi ≤ (2 * Real.pi) * (m : ℝ) ^ 3 := by
        have hm13 : (m : ℝ) ≤ (m : ℝ) ^ 3 := by nlinarith
        nlinarith [Real.pi_pos]
      have h12 : (2 * Real.sqrt m * (2 + 8 * (m : ℝ) / c ^ 2) +
            (14 + 32 * (m : ℝ) / c ^ 2) * (7 * c / 2 + 8 * (m : ℝ) / c)) * Real.log (m : ℝ) ≤
          (2 * (2 + 8 / c ^ 2) * (m : ℝ) ^ 2 +
            (14 + 32 / c ^ 2) * (7 * c / 2 + 8 / c) * (m : ℝ) ^ 2) * Real.log (m : ℝ) :=
        mul_le_mul_of_nonneg_right (add_le_add h1 h2) (Real.log_nonneg hm_ge_one)
      dsimp [C_log]
      linarith
    have hint := intervalIntegrable_bromwichIntegrand lam' c w hc x m (Real.sqrt m)
    have hpt_bd : ∀ y : ℝ,
        ‖Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * (w : ℂ)) *
          ((1 / ((c : ℂ) + (y : ℂ) * Complex.I)) *
            (1 + (1 / (lam' : ℂ)) *
              Complex.log (LaplaceTransform.expSampleSum x m
                ((c : ℂ) + (y : ℂ) * Complex.I))))‖ ≤
        (Real.exp (c * w) / c) *
          (1 + (1 / lam') *
            ‖Complex.log (LaplaceTransform.expSampleSum x m
              ((c : ℂ) + (y : ℂ) * Complex.I))‖) := fun y ↦ by
      rw [norm_mul, norm_mul, Complex.norm_exp,
        (show (((c : ℂ) + (y : ℂ) * Complex.I) * (w : ℂ)).re = c * w by simp [Complex.mul_re]),
        norm_div, norm_one]
      have hden_ge : c ≤ ‖(c : ℂ) + (y : ℂ) * Complex.I‖ := by
        have hre : ((c : ℂ) + (y : ℂ) * Complex.I).re = c := by simp [Complex.mul_re]
        calc c = ((c : ℂ) + (y : ℂ) * Complex.I).re := hre.symm
          _ ≤ ‖(c : ℂ) + (y : ℂ) * Complex.I‖ := Complex.re_le_norm _
      have hinv_le : 1 / ‖(c : ℂ) + (y : ℂ) * Complex.I‖ ≤ 1 / c :=
        one_div_le_one_div_of_le hc hden_ge
      have hlog_term : ‖1 + (1 / (lam' : ℂ)) *
            Complex.log (LaplaceTransform.expSampleSum x m
              ((c : ℂ) + (y : ℂ) * Complex.I))‖ ≤
          1 + (1 / lam') *
            ‖Complex.log (LaplaceTransform.expSampleSum x m
              ((c : ℂ) + (y : ℂ) * Complex.I))‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, norm_mul, norm_div, norm_one, Complex.norm_real,
          Real.norm_of_nonneg hlam'_pos.le]
      have hmul := mul_le_mul hinv_le hlog_term (norm_nonneg _) (by positivity)
      calc Real.exp (c * w) * (1 / ‖(c : ℂ) + (y : ℂ) * Complex.I‖ *
              ‖1 + (1 / (lam' : ℂ)) * _‖)
          ≤ Real.exp (c * w) * ((1 / c) * (1 + (1 / lam') * ‖Complex.log _‖)) :=
            mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
        _ = (Real.exp (c * w) / c) * (1 + (1 / lam') * ‖Complex.log _‖) := by ring
    have hrhs_int : IntervalIntegrable (fun y : ℝ ↦
        (Real.exp (c * w) / c) * (1 + (1 / lam') *
          ‖Complex.log (LaplaceTransform.expSampleSum x m
            ((c : ℂ) + (y : ℂ) * Complex.I))‖)) volume (-Real.sqrt m) (Real.sqrt m) :=
      (intervalIntegrable_const.add
        ((LaplaceTransform.intervalIntegrable_norm_complexLog_expSampleSum x m c
          (Real.sqrt m)).const_mul _)).const_mul _
    have h_int_bd : ∫ y in (-Real.sqrt m)..(Real.sqrt m),
        ‖Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * (w : ℂ)) *
          ((1 / ((c : ℂ) + (y : ℂ) * Complex.I)) *
            (1 + (1 / (lam' : ℂ)) *
              Complex.log (LaplaceTransform.expSampleSum x m
                ((c : ℂ) + (y : ℂ) * Complex.I))))‖ ≤
        (Real.exp (c * w) / c) * (2 * Real.sqrt m + (1 / lam') * (C_log * (m : ℝ) ^ 3)) := by
      calc ∫ y in (-Real.sqrt m)..(Real.sqrt m), ‖_‖
          ≤ ∫ y in (-Real.sqrt m)..(Real.sqrt m), (Real.exp (c * w) / c) *
              (1 + (1 / lam') * ‖Complex.log (LaplaceTransform.expSampleSum x m
                ((c : ℂ) + (y : ℂ) * Complex.I))‖) :=
            intervalIntegral.integral_mono_on (by linarith) hint.norm hrhs_int
              fun y _ ↦ hpt_bd y
        _ = (Real.exp (c * w) / c) * (2 * Real.sqrt m + (1 / lam') *
              ∫ y in (-Real.sqrt m)..(Real.sqrt m),
                ‖Complex.log (LaplaceTransform.expSampleSum x m
                  ((c : ℂ) + (y : ℂ) * Complex.I))‖) := by
            rw [intervalIntegral.integral_const_mul,
              intervalIntegral.integral_add intervalIntegrable_const
                ((LaplaceTransform.intervalIntegrable_norm_complexLog_expSampleSum x m c
                  (Real.sqrt m)).const_mul _),
              intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
            simp only [smul_eq_mul, sub_neg_eq_add]
            congr 1; ring
        _ ≤ (Real.exp (c * w) / c) * (2 * Real.sqrt m + (1 / lam') * (C_log * (m : ℝ) ^ 3)) := by
            gcongr
    have hest_bd : |bromwichDecompoundEst lam' c x m w| ≤
        (Real.exp (c * w) / (2 * Real.pi * c)) * (2 + B_lam * C_log) * (m : ℝ) ^ 4 := by
      rw [bromwichDecompoundEst_def, ite_eq_left_iff.mpr (fun h ↦ absurd hadm h),
        ← ofReal_one_div_two_pi, Complex.re_ofReal_mul,
        abs_mul, abs_of_pos (one_div_pos.mpr (by positivity : 0 < 2 * Real.pi))]
      have hnorm : |(∫ y in (-Real.sqrt m)..(Real.sqrt m),
            Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * (w : ℂ)) *
              ((1 / ((c : ℂ) + (y : ℂ) * Complex.I)) *
                (1 + (1 / (lam' : ℂ)) *
                  Complex.log (LaplaceTransform.expSampleSum x m
                    ((c : ℂ) + (y : ℂ) * Complex.I))))).re| ≤
          ∫ y in (-Real.sqrt m)..(Real.sqrt m),
            ‖Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * (w : ℂ)) *
              ((1 / ((c : ℂ) + (y : ℂ) * Complex.I)) *
                (1 + (1 / (lam' : ℂ)) *
                  Complex.log (LaplaceTransform.expSampleSum x m
                    ((c : ℂ) + (y : ℂ) * Complex.I))))‖ :=
        (Complex.abs_re_le_norm _).trans
          (intervalIntegral.norm_integral_le_integral_norm
            (by linarith : -Real.sqrt m ≤ Real.sqrt m))
      have hcomb : 1 / (2 * Real.pi) * ((Real.exp (c * w) / c) *
            (2 * Real.sqrt m + (1 / lam') * (C_log * (m : ℝ) ^ 3))) ≤
          (Real.exp (c * w) / (2 * Real.pi * c)) * (2 + B_lam * C_log) * (m : ℝ) ^ 4 := by
        have hm14 : Real.sqrt m ≤ (m : ℝ) ^ 4 := hsqrt_le.trans (by
          calc (m : ℝ) = (m : ℝ) * 1 := (mul_one _).symm
            _ ≤ (m : ℝ) * (m : ℝ) ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hm_ge_one) hm_pos.le
            _ = (m : ℝ) ^ 4 := by ring)
        have hlam_m4 : (1 / lam') * (C_log * (m : ℝ) ^ 3) ≤ B_lam * C_log * (m : ℝ) ^ 4 := by
          calc (1 / lam') * (C_log * (m : ℝ) ^ 3)
              ≤ (B_lam * (m : ℝ)) * (C_log * (m : ℝ) ^ 3) := by gcongr
            _ = B_lam * C_log * (m : ℝ) ^ 4 := by ring
        calc 1 / (2 * Real.pi) * ((Real.exp (c * w) / c) *
              (2 * Real.sqrt m + (1 / lam') * (C_log * (m : ℝ) ^ 3)))
            = (Real.exp (c * w) / (2 * Real.pi * c)) *
                (2 * Real.sqrt m + (1 / lam') * (C_log * (m : ℝ) ^ 3)) := by ring
          _ ≤ (Real.exp (c * w) / (2 * Real.pi * c)) *
                (2 * (m : ℝ) ^ 4 + B_lam * C_log * (m : ℝ) ^ 4) := by gcongr
          _ = (Real.exp (c * w) / (2 * Real.pi * c)) * (2 + B_lam * C_log) * (m : ℝ) ^ 4 := by
              ring
      exact (mul_le_mul_of_nonneg_left (hnorm.trans h_int_bd) (by positivity)).trans hcomb
    have hm14 : (1 : ℝ) ≤ (m : ℝ) ^ 4 := one_le_pow₀ hm_ge_one
    calc |bromwichDecompoundEst lam' c x m w - ProbabilityTheory.cdf ν w|
        ≤ |bromwichDecompoundEst lam' c x m w| + |ProbabilityTheory.cdf ν w| := abs_sub _ _
      _ ≤ (Real.exp (c * w) / (2 * Real.pi * c)) * (2 + B_lam * C_log) * (m : ℝ) ^ 4 +
            (m : ℝ) ^ 4 := by linarith
      _ = C_bad * (m : ℝ) ^ 4 := by simp only [C_bad]; ring
  · rw [bromwichDecompoundEst_of_not_admissible hadm, zero_sub, abs_neg]
    have hm14 : (1 : ℝ) ≤ (m : ℝ) ^ 4 := one_le_pow₀ hm_ge_one
    have hcb : (1 : ℝ) ≤ C_bad := by
      simp only [C_bad]
      linarith [show 0 ≤ (Real.exp (c * w) / (2 * Real.pi * c)) * (2 + B_lam * C_log) by
        positivity]
    nlinarith

end Statistics
