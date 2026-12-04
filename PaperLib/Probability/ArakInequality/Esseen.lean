module

public import PaperLib.Probability.ArakInequality.Concentration
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Kernel
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Multivariate Esseen Concentration Inequality

Proves the classical multivariate Esseen concentration inequality (both upper bound and reverse
lower bound for nonnegative characteristic functions) strictly in Lean with standard axioms.

## Main declarations

* `ProbabilityTheory.concFunc_le_integral_charFun_euclidean`: multivariate Esseen inequality
  $Q(F, \tau) \le C_d\,\tau^d \int_{\|t\| \le 1/\tau} |\widehat{F}(t)|\,dt$.
* `ProbabilityTheory.concFunc_le_integral_charFun_euclidean_scale`: scaled multivariate Esseen
  inequality over $\{\|t\| \le a / \tau\}$ for arbitrary $a > 0$.
* `ProbabilityTheory.integral_charFun_le_concFunc_euclidean`: reverse Esseen bound for probability
  measures with real nonnegative characteristic functions,
  $\tau^d \int_{\|t\| \le 1/\tau} (\widehat{F}(t)).\mathrm{re}\,dt \le C_d\,Q(F, \tau)$.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma continuous_prod_finset {α ι M : Type*} [TopologicalSpace α] [CommMonoid M]
    [TopologicalSpace M] [ContinuousMul M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∏ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### 1. Univariate and Tensor-Product Fejér--Sinc Helpers -/

section TensorFejer

private lemma two_div_pi_le_sinc_of_abs_le_pi_div_two {u : ℝ} (hu : |u| ≤ Real.pi / 2) :
    2 / Real.pi ≤ Real.sinc u := by
  have haux : ∀ {t : ℝ}, 0 ≤ t → t ≤ Real.pi / 2 → 2 / Real.pi ≤ Real.sinc t := by
    intro t ht0 ht
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · rw [Real.sinc_zero]
      exact (div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    · rw [Real.sinc_of_ne_zero ht_pos.ne', le_div_iff₀ ht_pos]
      exact Real.mul_le_sin ht0 ht
  rcases le_total 0 u with hu0 | hu0
  · exact haux hu0 ((abs_of_nonneg hu0) ▸ hu)
  · rw [← Real.sinc_neg]
    exact haux (neg_nonneg.mpr hu0) (by rwa [abs_of_nonpos hu0] at hu)

private lemma one_div_two_le_sinc_of_abs_le_pi_div_two {u : ℝ} (hu : |u| ≤ Real.pi / 2) :
    (1 / 2 : ℝ) ≤ Real.sinc u := by
  calc (1 / 2 : ℝ) = 2 / 4 := by norm_num
    _ ≤ 2 / Real.pi := div_le_div_of_nonneg_left zero_le_two Real.pi_pos Real.pi_lt_four.le
    _ ≤ Real.sinc u := two_div_pi_le_sinc_of_abs_le_pi_div_two hu

/-- Triangular weight $\psi_T(t) = \max(0, 1 - |t|/T)$ supported on $[-T, T]$. -/
private def tentWeight (T t : ℝ) : ℝ :=
  max 0 (1 - |t| / T)

private lemma continuous_tentWeight (T : ℝ) : Continuous (tentWeight T) := by
  unfold tentWeight; fun_prop

private lemma tentWeight_nonneg (T t : ℝ) : 0 ≤ tentWeight T t := le_max_left _ _

private lemma tentWeight_le_one {T : ℝ} (hT : 0 < T) (t : ℝ) : tentWeight T t ≤ 1 :=
  max_le zero_le_one (sub_le_self 1 (div_nonneg (abs_nonneg t) hT.le))

private lemma tentWeight_eq_zero_of_abs_ge {T t : ℝ} (hT : 0 < T) (ht : T ≤ |t|) :
    tentWeight T t = 0 := by
  unfold tentWeight
  exact max_eq_left (sub_nonpos.mpr ((one_le_div hT).mpr ht))

/-- Complex Fourier representation of `fejerSincKernel T y`:
`fejerSincKernel T y = (2π)⁻¹ * ∫ t in Icc (-T) T, tentWeight T t * exp(i t y)`. -/
private lemma fejerSincKernel_eq_inv_two_pi_mul_integral_cexp {T : ℝ} (hT : 0 < T) (y : ℝ) :
    ((fejerSincKernel T y : ℝ) : ℂ) =
      ((2 * Real.pi)⁻¹ : ℂ) *
        ∫ t in Set.Icc (-T) T,
          ((tentWeight T t : ℝ) : ℂ) * Complex.exp ((t * y : ℝ) * Complex.I) := by
  have hcos : fejerSincKernel T y =
      (2 * Real.pi)⁻¹ * ∫ t in Set.Icc (-T) T, tentWeight T t * Real.cos (t * y) := by
    rw [fejerSincKernel_eq_inv_pi_mul_intervalIntegral_cos T y,
      intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]
    have hcont : Continuous fun t : ℝ ↦ tentWeight T t * Real.cos (t * y) :=
      (continuous_tentWeight T).mul (by fun_prop)
    have hsplit : ∫ t in Set.Icc (-T) T, tentWeight T t * Real.cos (t * y) =
        (∫ t in (-T)..(0 : ℝ), tentWeight T t * Real.cos (t * y)) +
        (∫ t in (0 : ℝ)..T, tentWeight T t * Real.cos (t * y)) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (-T) 0) (hcont.intervalIntegrable 0 T)]
    have heven : ∫ t in (-T)..(0 : ℝ), tentWeight T t * Real.cos (t * y) =
        ∫ t in (0 : ℝ)..T, tentWeight T t * Real.cos (t * y) := by
      have hneg := intervalIntegral.integral_comp_neg (a := -T) (b := 0)
        (fun t ↦ tentWeight T t * Real.cos (t * y))
      simp only [neg_zero, neg_neg] at hneg
      rw [← hneg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp [tentWeight, abs_neg, neg_mul, Real.cos_neg]
    have hpos : ∫ t in (0 : ℝ)..T, tentWeight T t * Real.cos (t * y) =
        ∫ t in Set.Icc 0 T, (1 - t / T) * Real.cos (t * y) := by
      rw [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
      have htw : tentWeight T t = 1 - t / T := by
        unfold tentWeight
        rw [abs_of_nonneg ht.1]
        exact max_eq_right (sub_nonneg.mpr ((div_le_one hT).mpr ht.2))
      rw [htw]
    rw [hsplit, heven, hpos]
    have h2 : (2 * Real.pi)⁻¹ * ((∫ t in Set.Icc 0 T, (1 - t / T) * Real.cos (t * y)) +
        ∫ t in Set.Icc 0 T, (1 - t / T) * Real.cos (t * y)) =
        Real.pi⁻¹ * ∫ t in Set.Icc 0 T, (1 - t / T) * Real.cos (t * y) := by
      rw [← two_mul]
      set I := ∫ t in Set.Icc 0 T, (1 - t / T) * Real.cos (t * y)
      field_simp [Real.pi_pos.ne']
    exact h2.symm
  have hsin_zero : ∫ t in Set.Icc (-T) T, tentWeight T t * Real.sin (t * y) = 0 := by
    have hcont : Continuous fun t : ℝ ↦ tentWeight T t * Real.sin (t * y) :=
      (continuous_tentWeight T).mul (by fun_prop)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hneg := intervalIntegral.integral_comp_neg (a := -T) (b := T)
      (fun t ↦ tentWeight T t * Real.sin (t * y))
    simp only [neg_neg] at hneg
    have hodd : ∫ t in (-T)..T, tentWeight T (-t) * Real.sin (-t * y) =
        -(∫ t in (-T)..T, tentWeight T t * Real.sin (t * y)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp [tentWeight, abs_neg, neg_mul, Real.sin_neg]
    rw [hodd] at hneg
    linarith
  have hcexp : ∫ t in Set.Icc (-T) T,
        ((tentWeight T t : ℝ) : ℂ) * Complex.exp ((t * y : ℝ) * Complex.I) =
      ((∫ t in Set.Icc (-T) T, tentWeight T t * Real.cos (t * y) : ℝ) : ℂ) := by
    have hre_int :
        IntegrableOn (fun t : ℝ ↦ ((tentWeight T t * Real.cos (t * y) : ℝ) : ℂ))
          (Set.Icc (-T) T) :=
      (Complex.continuous_ofReal.comp
        ((continuous_tentWeight T).mul (by fun_prop))).integrableOn_Icc
    have him_int : IntegrableOn (fun t : ℝ ↦
        ((tentWeight T t * Real.sin (t * y) : ℝ) : ℂ) * Complex.I) (Set.Icc (-T) T) :=
      ((Complex.continuous_ofReal.comp ((continuous_tentWeight T).mul (by fun_prop))).mul
        continuous_const).integrableOn_Icc
    have hsplit : ∀ t : ℝ,
        ((tentWeight T t : ℝ) : ℂ) * Complex.exp ((t * y : ℝ) * Complex.I) =
          ((tentWeight T t * Real.cos (t * y) : ℝ) : ℂ) +
            ((tentWeight T t * Real.sin (t * y) : ℝ) : ℂ) * Complex.I := fun t ↦ by
      rw [Complex.exp_ofReal_mul_I]
      push_cast; ring
    simp_rw [hsplit]
    rw [integral_add hre_int him_int, integral_mul_const, integral_complex_ofReal,
      integral_complex_ofReal, hsin_zero]
    simp
  rw [hcos, hcexp]
  push_cast
  rfl

/-- Tensor-product Fejér--sinc kernel on $\mathbb{R}^d$:
$K_T(y) = \prod_{j=1}^d \mathrm{fejerSincKernel}(T, y_j)$. -/
private def tensorFejerKernel {d : ℕ} (T : ℝ) (y : Euc d) : ℝ :=
  ∏ j : Fin d, fejerSincKernel T (y j)

private lemma tensorFejerKernel_nonneg {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (y : Euc d) :
    0 ≤ tensorFejerKernel T y :=
  Finset.prod_nonneg fun j _ ↦ fejerSincKernel_nonneg hT (y j)

private lemma tensorFejerKernel_le {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (y : Euc d) :
    tensorFejerKernel T y ≤ (T / (2 * Real.pi)) ^ d := by
  unfold tensorFejerKernel
  calc ∏ j : Fin d, fejerSincKernel T (y j)
      ≤ ∏ _j : Fin d, (T / (2 * Real.pi)) :=
        Finset.prod_le_prod₀ (fun j _ ↦ fejerSincKernel_nonneg hT (y j))
          fun j _ ↦ fejerSincKernel_le_div_two_pi hT (y j)
    _ = (T / (2 * Real.pi)) ^ d := by simp [div_pow]

private lemma continuous_tensorFejerKernel {d : ℕ} (T : ℝ) :
    Continuous (tensorFejerKernel (d := d) T) := by
  unfold tensorFejerKernel
  exact continuous_prod_finset _ fun j _ ↦
    (continuous_fejerSincKernel T).comp (EuclideanSpace.proj j).continuous

/-- Tensor-product Fourier integral representation of `tensorFejerKernel T y` on `Euc d`. -/
private lemma tensorFejerKernel_eq_integral_cexp {d : ℕ} {T : ℝ} (hT : 0 < T) (y : Euc d) :
    ((tensorFejerKernel T y : ℝ) : ℂ) =
      ((2 * Real.pi)⁻¹ : ℂ) ^ d *
        ∫ t in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-T) T),
          (((∏ j : Fin d, tentWeight T (t j)) : ℝ) : ℂ) *
            Complex.exp ((inner ℝ y (WithLp.toLp 2 t) : ℝ) * Complex.I) := by
  unfold tensorFejerKernel
  push_cast
  simp_rw [fejerSincKernel_eq_inv_two_pi_mul_integral_cexp hT]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have hpi : Measure.pi (fun _ : Fin d ↦ volume.restrict (Set.Icc (-T) T)) =
      (volume : Measure (Fin d → ℝ)).restrict
        (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-T) T) := by
    rw [← Measure.restrict_pi_pi]
    rfl
  rw [← hpi, ← integral_fintype_prod_eq_prod]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
  congr 2
  rw [PiLp.inner_apply, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

/-- Key Parseval/Fubini identity for a probability measure `F` on `Euc d` against the
tensor Fejér--sinc kernel `tensorFejerKernel T`. -/
private lemma integral_tensorFejerKernel_shift_eq {d : ℕ} (F : Measure (Euc d))
    [IsProbabilityMeasure F] {T : ℝ} (hT : 0 < T) (x : Euc d) :
    ∫ y : Euc d, tensorFejerKernel T (y - x) ∂F =
      (2 * Real.pi)⁻¹ ^ d *
        ∫ t : Euc d in {t : Euc d | ∀ j, t j ∈ Set.Icc (-T) T},
          (∏ j : Fin d, tentWeight T (t j)) *
            (Complex.exp (-(inner ℝ x t : ℝ) * Complex.I) * charFun F t).re := by
  let Qbox : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-T) T
  let QboxE : Set (Euc d) := {t : Euc d | ∀ j, t j ∈ Set.Icc (-T) T}
  have hQbox_meas : MeasurableSet Qbox := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hQbox_comp : IsCompact Qbox := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hQbox_fin : volume Qbox < ⊤ := hQbox_comp.measure_lt_top
  let ν : Measure (Fin d → ℝ) := volume.restrict Qbox
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact hQbox_fin⟩
  let g : Euc d → (Fin d → ℝ) → ℂ := fun y t ↦
    (((∏ j : Fin d, tentWeight T (t j)) : ℝ) : ℂ) *
      Complex.exp ((inner ℝ (y - x) (WithLp.toLp 2 t) : ℝ) * Complex.I)
  have hg_cont : Continuous (uncurry g) := by
    unfold uncurry g
    refine (Complex.continuous_ofReal.comp
      (continuous_prod_finset _ fun j _ ↦
        (continuous_tentWeight T).comp ((continuous_apply j).comp continuous_snd))).mul ?_
    have hinner : Continuous fun p : Euc d × (Fin d → ℝ) ↦
        inner ℝ (p.1 - x) (WithLp.toLp 2 p.2) :=
      continuous_inner.comp
        ((continuous_fst.sub continuous_const).prodMk
          ((PiLp.continuous_toLp 2 _).comp continuous_snd))
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hinner).mul continuous_const)
  have hg_bound : ∀ p : Euc d × (Fin d → ℝ), ‖uncurry g p‖ ≤ 1 := fun p ↦ by
    dsimp only [uncurry, g]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (Finset.prod_nonneg fun j _ ↦ tentWeight_nonneg T (p.2 j)),
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact Finset.prod_le_one₀ (fun j _ ↦ tentWeight_nonneg T (p.2 j))
      fun j _ ↦ tentWeight_le_one hT (p.2 j)
  have hg_int : Integrable (uncurry g) (F.prod ν) :=
    (integrable_const (1 : ℝ)).mono' hg_cont.aestronglyMeasurable (ae_of_all _ hg_bound)
  have hcomplex : ((∫ y : Euc d, tensorFejerKernel T (y - x) ∂F : ℝ) : ℂ) =
      ((2 * Real.pi)⁻¹ : ℂ) ^ d *
        ∫ t : Fin d → ℝ,
          (((∏ j : Fin d, tentWeight T (t j)) : ℝ) : ℂ) *
            (Complex.exp (-(inner ℝ x (WithLp.toLp 2 t) : ℝ) * Complex.I) *
              charFun F (WithLp.toLp 2 t)) ∂ν := by
    rw [← integral_complex_ofReal]
    simp_rw [tensorFejerKernel_eq_integral_cexp hT, integral_const_mul]
    congr 1
    change ∫ y : Euc d, (∫ t : Fin d → ℝ, g y t ∂ν) ∂F = _
    rw [integral_integral_swap hg_int]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only [g]
    rw [integral_const_mul]
    congr 1
    have hexp_sub : ∀ y : Euc d,
        Complex.exp ((inner ℝ (y - x) (WithLp.toLp 2 t) : ℝ) * Complex.I) =
          Complex.exp (-(inner ℝ x (WithLp.toLp 2 t) : ℝ) * Complex.I) *
            Complex.exp ((inner ℝ y (WithLp.toLp 2 t) : ℝ) * Complex.I) := fun y ↦ by
      rw [← Complex.exp_add, inner_sub_left]
      congr 1; push_cast; ring
    simp_rw [hexp_sub, integral_const_mul, ← charFun_apply]
  have hre_eq := congrArg Complex.re hcomplex
  simp only [Complex.ofReal_re] at hre_eq
  have hpow_re : (((2 * Real.pi)⁻¹ : ℂ) ^ d) = (((2 * Real.pi)⁻¹ ^ d : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hpow_re, Complex.re_ofReal_mul] at hre_eq
  have hint_t : Integrable (fun t : Fin d → ℝ ↦
      (((∏ j : Fin d, tentWeight T (t j)) : ℝ) : ℂ) *
        (Complex.exp (-(inner ℝ x (WithLp.toLp 2 t) : ℝ) * Complex.I) *
          charFun F (WithLp.toLp 2 t))) ν := by
    have hcont_t : Continuous fun t : Fin d → ℝ ↦
        (((∏ j : Fin d, tentWeight T (t j)) : ℝ) : ℂ) *
          (Complex.exp (-(inner ℝ x (WithLp.toLp 2 t) : ℝ) * Complex.I) *
            charFun F (WithLp.toLp 2 t)) := by
      refine (Complex.continuous_ofReal.comp (continuous_prod_finset _ fun j _ ↦
        (continuous_tentWeight T).comp (continuous_apply j))).mul ?_
      refine (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp
          (continuous_inner.comp (continuous_const.prodMk (PiLp.continuous_toLp 2 _)))).neg).mul
          continuous_const)).mul ?_
      exact continuous_charFun.comp (PiLp.continuous_toLp 2 _)
    refine (integrable_const (1 : ℝ)).mono' hcont_t.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ tentWeight_nonneg T (t j)),
      show -((inner ℝ x (WithLp.toLp 2 t) : ℝ) : ℂ) * Complex.I =
        ((-(inner ℝ x (WithLp.toLp 2 t)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    calc (∏ j : Fin d, tentWeight T (t j)) * ‖charFun F (WithLp.toLp 2 t)‖
        ≤ 1 * 1 := mul_le_mul
          (Finset.prod_le_one₀ (fun j _ ↦ tentWeight_nonneg T (t j))
            fun j _ ↦ tentWeight_le_one hT (t j))
          (norm_charFun_le_one _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  change _ = (2 * Real.pi)⁻¹ ^ d * Complex.reCLM _ at hre_eq
  rw [← Complex.reCLM.integral_comp_comm hint_t] at hre_eq
  rw [hre_eq]
  congr 1
  have hmp : MeasurePreserving (WithLp.toLp (p := 2) (V := Fin d → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin d)
  let e : (Fin d → ℝ) ≃ᵐ Euc d := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hQboxE_meas : MeasurableSet QboxE := by
    have : QboxE = ⋂ j : Fin d, (fun t : Euc d ↦ t j) ⁻¹' Set.Icc (-T) T := by ext t; simp [QboxE]
    rw [this]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_Icc.preimage (EuclideanSpace.proj j).continuous.measurable
  have hpre : e ⁻¹' QboxE = Qbox := by
    ext t; simp only [Set.mem_preimage, QboxE, Qbox, Set.mem_univ_pi]; rfl
  have he_mp : MeasurePreserving e volume volume := hmp
  have hres := he_mp.restrict_preimage hQboxE_meas
  rw [hpre] at hres
  have hchg := hres.integral_comp' (fun t : Euc d ↦
      (∏ j : Fin d, tentWeight T (t j)) *
        (Complex.exp (-(inner ℝ x t : ℝ) * Complex.I) * charFun F t).re)
  rw [← hchg]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  change ((((∏ j : Fin d, tentWeight T (t j)) : ℝ) : ℂ) *
      (Complex.exp (-(inner ℝ x (WithLp.toLp 2 t) : ℝ) * Complex.I) *
        charFun F (WithLp.toLp 2 t))).re = _
  rw [Complex.re_ofReal_mul]
  rfl

end TensorFejer

/-! ### 2. Multivariate Esseen Upper and Reverse Lower Bounds -/

section MultivariateEsseen

/-- **Multivariate Esseen concentration inequality**: for any Borel probability measure `F` on
$\mathbb{R}^d$ and any $\tau > 0$,
$Q(F, \tau) \le (4 \max(1, \sqrt{d}))^d \tau^d \int_{\|t\| \le 1/\tau} \|\widehat{F}(t)\|\,dt$. -/
theorem concFunc_le_integral_charFun_euclidean {d : ℕ} (F : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure F] {τ : ℝ} (hτ : 0 < τ) :
    concFunc F τ ≤
      (4 * max 1 (Real.sqrt d)) ^ d * τ ^ d *
        ∫ t in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / τ), ‖charFun F t‖ := by
  rcases eq_or_ne d 0 with rfl | hd
  · have hcb : Metric.closedBall (0 : Euc 0) (1 / τ) = Set.univ := by
      ext t; simp [Subsingleton.elim t 0, hτ.le]
    have hvol : (volume : Measure (Euc 0)).real Set.univ = 1 := by
      have hmp : MeasurePreserving (WithLp.toLp (p := 2) (V := Fin 0 → ℝ)) volume volume :=
        PiLp.volume_preserving_toLp (Fin 0)
      rw [measureReal_def, ← hmp.map_eq, Measure.map_apply (PiLp.continuous_toLp 2 _).measurable
        MeasurableSet.univ, Set.preimage_univ]
      change ((Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ).toReal = 1
      rw [Measure.pi_univ]
      simp
    have hchar : ∀ t : Euc 0, ‖charFun F t‖ = 1 := fun t ↦ by
      rw [Subsingleton.elim t 0, charFun_zero, probReal_univ, Complex.ofReal_one, norm_one]
    simp only [pow_zero, hcb, hchar, integral_const, smul_eq_mul, mul_one,
      Measure.restrict_univ, hvol]
    exact concFunc_le_one F τ
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
    have hsd_ge_one : 1 ≤ Real.sqrt d := by
      have h1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
      simpa using Real.sqrt_le_sqrt h1
    set T : ℝ := 1 / (Real.sqrt d * τ)
    have hT : 0 < T := by positivity
    refine concFunc_le_of_forall fun x ↦ ?_
    let B : Set (Euc d) := Metric.closedBall x (τ / 2)
    have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
    have hker_lb : ∀ y ∈ B, (T / (8 * Real.pi)) ^ d ≤ tensorFejerKernel T (y - x) := fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      unfold tensorFejerKernel
      calc (T / (8 * Real.pi)) ^ d
          = ∏ _j : Fin d, (T / (8 * Real.pi)) := by simp [div_pow]
        _ ≤ ∏ j : Fin d, fejerSincKernel T ((y - x) j) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
            rw [fejerSincKernel_def]
            have hcoord : |(y - x) j| ≤ τ / 2 := by
              simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (y - x) j).trans hy
            have hu : |T * (y - x) j / 2| ≤ Real.pi / 2 := by
              rw [abs_div, abs_mul, abs_of_pos hT, abs_two]
              have hle : T * |(y - x) j| / 2 ≤ 1 / (4 * Real.sqrt d) := by
                have h1 : T * |(y - x) j| ≤ T * (τ / 2) :=
                  mul_le_mul_of_nonneg_left hcoord hT.le
                have h2 : T * (τ / 2) = 1 / (2 * Real.sqrt d) := by
                  dsimp only [T]; field_simp [hsd_pos.ne', hτ.ne']
                calc T * |(y - x) j| / 2
                    ≤ (T * (τ / 2)) / 2 := by linarith
                  _ = (1 / (2 * Real.sqrt d)) / 2 := by rw [h2]
                  _ = 1 / (4 * Real.sqrt d) := by ring
              have h4 : (1 : ℝ) / (4 * Real.sqrt d) ≤ 1 / 4 :=
                div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
              linarith [Real.pi_gt_three]
            have hsinc : (1 / 4 : ℝ) ≤ Real.sinc (T * (y - x) j / 2) ^ 2 := by
              have h1 := one_div_two_le_sinc_of_abs_le_pi_div_two hu
              nlinarith
            have hcoef : T / (2 * Real.pi) * (1 / 4) = T / (8 * Real.pi) := by ring
            rw [← hcoef]
            exact mul_le_mul_of_nonneg_left hsinc (by positivity)
    have hint_K : Integrable (fun y : Euc d ↦ tensorFejerKernel T (y - x)) F :=
      (integrable_const ((T / (2 * Real.pi)) ^ d)).mono'
        ((continuous_tensorFejerKernel T).comp
          (continuous_id.sub continuous_const)).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (tensorFejerKernel_nonneg hT.le _)]
          exact tensorFejerKernel_le hT.le _)
    have hpt : ∀ y : Euc d, B.indicator (fun _ ↦ (T / (8 * Real.pi)) ^ d) y ≤
        tensorFejerKernel T (y - x) := fun y ↦ by
      by_cases hy : y ∈ B
      · rw [Set.indicator_of_mem hy]; exact hker_lb y hy
      · rw [Set.indicator_of_notMem hy]; exact tensorFejerKernel_nonneg hT.le _
    have h1 : (T / (8 * Real.pi)) ^ d * F.real B ≤
        ∫ y : Euc d, tensorFejerKernel T (y - x) ∂F := by
      have hm := integral_mono ((integrable_const _).indicator hB_meas) hint_K hpt
      rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_comm] at hm
      exact hm
    rw [integral_tensorFejerKernel_shift_eq F hT x] at h1
    let QboxE : Set (Euc d) := {t : Euc d | ∀ j, t j ∈ Set.Icc (-T) T}
    have hQbox_sub : QboxE ⊆ Metric.closedBall (0 : Euc d) (1 / τ) := fun t ht ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      have hsq : ∑ j : Fin d, ‖t j‖ ^ 2 ≤ (1 / τ) ^ 2 := by
        calc ∑ j : Fin d, ‖t j‖ ^ 2
            ≤ ∑ _j : Fin d, T ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              rw [Real.norm_eq_abs, sq_abs]
              have habs : |t j| ≤ T := abs_le.mpr (ht j)
              have := pow_le_pow_left₀ (abs_nonneg _) habs 2
              rwa [sq_abs] at this
          _ = (d : ℝ) * T ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = (1 / τ) ^ 2 := by
              dsimp only [T]
              rw [div_pow, mul_pow, Real.sq_sqrt hd_pos.le]
              field_simp [hd_pos.ne', hτ.ne']
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hball_int : IntegrableOn (fun t : Euc d ↦ ‖charFun F t‖)
        (Metric.closedBall (0 : Euc d) (1 / τ)) volume :=
      continuous_charFun.norm.continuousOn.integrableOn_compact (isCompact_closedBall 0 (1 / τ))
    have hbox_int : IntegrableOn (fun t : Euc d ↦
        (∏ j : Fin d, tentWeight T (t j)) *
          (Complex.exp (-(inner ℝ x t : ℝ) * Complex.I) * charFun F t).re) QboxE volume := by
      have hQbox_cl : IsClosed QboxE := by
        have : QboxE = ⋂ j : Fin d, (fun t : Euc d ↦ t j) ⁻¹' Set.Icc (-T) T := by
          ext t; simp [QboxE]
        rw [this]
        exact isClosed_iInter fun j ↦ isClosed_Icc.preimage (EuclideanSpace.proj j).continuous
      have hQbox_comp : IsCompact QboxE :=
        (isCompact_closedBall (0 : Euc d) (1 / τ)).of_isClosed_subset hQbox_cl hQbox_sub
      have hcont : Continuous fun t : Euc d ↦
          (∏ j : Fin d, tentWeight T (t j)) *
            (Complex.exp (-(inner ℝ x t : ℝ) * Complex.I) * charFun F t).re := by
        refine (continuous_prod_finset _ fun j _ ↦
          (continuous_tentWeight T).comp (EuclideanSpace.proj j).continuous).mul ?_
        exact Complex.continuous_re.comp
          ((Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp
            (continuous_inner.comp (continuous_const.prodMk continuous_id))).neg).mul
            continuous_const)).mul continuous_charFun)
      exact hcont.continuousOn.integrableOn_compact hQbox_comp
    have h2 : ∫ t in QboxE, (∏ j : Fin d, tentWeight T (t j)) *
          (Complex.exp (-(inner ℝ x t : ℝ) * Complex.I) * charFun F t).re ≤
        ∫ t in Metric.closedBall (0 : Euc d) (1 / τ), ‖charFun F t‖ := by
      have hstep1 : ∫ t in QboxE, (∏ j : Fin d, tentWeight T (t j)) *
            (Complex.exp (-(inner ℝ x t : ℝ) * Complex.I) * charFun F t).re ≤
          ∫ t in QboxE, ‖charFun F t‖ := by
        refine setIntegral_mono hbox_int (hball_int.mono_set hQbox_sub) fun t ↦ ?_
        have htw_le : ∏ j : Fin d, tentWeight T (t j) ≤ 1 :=
          Finset.prod_le_one₀ (fun j _ ↦ tentWeight_nonneg T (t j))
            fun j _ ↦ tentWeight_le_one hT (t j)
        have htw_nn : 0 ≤ ∏ j : Fin d, tentWeight T (t j) :=
          Finset.prod_nonneg fun j _ ↦ tentWeight_nonneg T (t j)
        have hre_le : (Complex.exp (-(inner ℝ x t : ℝ) * Complex.I) * charFun F t).re ≤
            ‖charFun F t‖ := by
          refine (Complex.re_le_norm _).trans_eq ?_
          rw [norm_mul, show -((inner ℝ x t : ℝ) : ℂ) * Complex.I =
              ((-(inner ℝ x t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul]
        exact (mul_le_mul_of_nonneg_left hre_le htw_nn).trans
          (mul_le_of_le_one_left (norm_nonneg _) htw_le)
      have hstep2 : ∫ t in QboxE, ‖charFun F t‖ ≤
          ∫ t in Metric.closedBall (0 : Euc d) (1 / τ), ‖charFun F t‖ :=
        setIntegral_mono_set hball_int (ae_of_all _ fun _ ↦ norm_nonneg _)
          (Eventually.of_forall hQbox_sub)
      exact hstep1.trans hstep2
    have h3 : (T / (8 * Real.pi)) ^ d * F.real B ≤
        (2 * Real.pi)⁻¹ ^ d * ∫ t in Metric.closedBall (0 : Euc d) (1 / τ), ‖charFun F t‖ :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hcoeff_pos : 0 < (T / (8 * Real.pi)) ^ d := by positivity
    have hdiv := (le_div_iff₀' hcoeff_pos).mpr h3
    refine hdiv.trans_eq ?_
    rw [max_eq_right hsd_ge_one]
    have hratio : (2 * Real.pi)⁻¹ ^ d / (T / (8 * Real.pi)) ^ d =
        (4 * Real.sqrt d) ^ d * τ ^ d := by
      rw [← div_pow, ← mul_pow]
      congr 1
      dsimp only [T]
      field_simp [Real.pi_pos.ne', hsd_pos.ne', hτ.ne']
      ring
    calc ((2 * Real.pi)⁻¹ ^ d * ∫ t in Metric.closedBall (0 : Euc d) (1 / τ), ‖charFun F t‖) /
            (T / (8 * Real.pi)) ^ d
        = ((2 * Real.pi)⁻¹ ^ d / (T / (8 * Real.pi)) ^ d) *
            ∫ t in Metric.closedBall (0 : Euc d) (1 / τ), ‖charFun F t‖ := by ring
      _ = (4 * Real.sqrt d) ^ d * τ ^ d *
            ∫ t in Metric.closedBall (0 : Euc d) (1 / τ), ‖charFun F t‖ := by rw [hratio]

/-- Scaled multivariate Esseen inequality over $\{\|t\| \le a / \tau\}$ for arbitrary $a > 0$:
combines `concFunc_scale_le_euclidean` with `concFunc_le_integral_charFun_euclidean`. -/
theorem concFunc_le_integral_charFun_euclidean_scale {d : ℕ}
    (F : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure F] {a τ : ℝ} (ha : 0 < a)
    (hτ : 0 < τ) :
    concFunc F τ ≤
      ((max 1 (Nat.ceil (Real.sqrt d)) : ℝ) * (1 + (⌊a⌋₊ : ℝ))) ^ d *
        (4 * max 1 (Real.sqrt d)) ^ d * (τ / a) ^ d *
          ∫ t in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (a / τ), ‖charFun F t‖ := by
  have h1 := concFunc_scale_le_euclidean F ha (div_pos hτ ha)
  rw [mul_div_cancel₀ τ ha.ne'] at h1
  have h2 := concFunc_le_integral_charFun_euclidean F (div_pos hτ ha)
  rw [one_div_div] at h2
  calc concFunc F τ
      ≤ ((max 1 (Nat.ceil (Real.sqrt d)) : ℝ) * (1 + (⌊a⌋₊ : ℝ))) ^ d * concFunc F (τ / a) := h1
    _ ≤ ((max 1 (Nat.ceil (Real.sqrt d)) : ℝ) * (1 + (⌊a⌋₊ : ℝ))) ^ d *
          ((4 * max 1 (Real.sqrt d)) ^ d * (τ / a) ^ d *
            ∫ t in Metric.closedBall (0 : Euc d) (a / τ), ‖charFun F t‖) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- **Reverse multivariate Esseen bound** for probability measures with nonnegative real part of
the characteristic function: for any `F` with `∀ t, 0 ≤ (charFun F t).re` and `τ > 0`,
$\tau^d \int_{\|t\| \le 1/\tau} (\widehat{F}(t)).\mathrm{re}\,dt \le C_d\,Q(F, \tau)$. -/
theorem integral_charFun_le_concFunc_euclidean {d : ℕ} (F : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure F]
    (hchar_re : ∀ t : EuclideanSpace ℝ (Fin d), 0 ≤ (charFun F t).re)
    {τ : ℝ} (hτ : 0 < τ) :
    τ ^ d *
        ∫ t in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / τ), (charFun F t).re ≤
      (12 * Real.pi * (1 + (d : ℝ))) ^ d * concFunc F τ := by
  rcases eq_or_ne d 0 with rfl | hd
  · have hcb : Metric.closedBall (0 : Euc 0) (1 / τ) = Set.univ := by
      ext t; simp [Subsingleton.elim t 0, hτ.le]
    have hvol : (volume : Measure (Euc 0)).real Set.univ = 1 := by
      have hmp : MeasurePreserving (WithLp.toLp (p := 2) (V := Fin 0 → ℝ)) volume volume :=
        PiLp.volume_preserving_toLp (Fin 0)
      rw [measureReal_def, ← hmp.map_eq, Measure.map_apply (PiLp.continuous_toLp 2 _).measurable
        MeasurableSet.univ, Set.preimage_univ]
      change ((Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ).toReal = 1
      rw [Measure.pi_univ]
      simp
    have hcf : ∀ t : Euc 0, (charFun F t).re = 1 := fun t ↦ by
      rw [Subsingleton.elim t 0, charFun_zero, probReal_univ, Complex.ofReal_one, Complex.one_re]
    have hq : concFunc F τ = 1 := by
      refine le_antisymm (concFunc_le_one F τ) ?_
      have hb : Metric.closedBall (0 : Euc 0) (τ / 2) = Set.univ := by
        ext t
        simp only [Metric.mem_closedBall, Subsingleton.elim t 0, dist_self, Set.mem_univ, iff_true]
        linarith
      have h1 : F.real (Metric.closedBall (0 : Euc 0) (τ / 2)) = 1 := by rw [hb]; simp
      rw [← h1]; exact measureReal_closedBall_le_concFunc F 0 τ
    have hfun : (fun t : Euc 0 ↦ (charFun F t).re) = fun _ ↦ (1 : ℝ) := funext hcf
    rw [hcb, Measure.restrict_univ, hfun, integral_const, smul_eq_mul, hvol, mul_one,
      pow_zero, pow_zero, one_mul, one_mul, hq]
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
    set T : ℝ := 2 / τ
    have hT : 0 < T := by positivity
    let QboxE : Set (Euc d) := {t : Euc d | ∀ j, t j ∈ Set.Icc (-T) T}
    have hball_sub : Metric.closedBall (0 : Euc d) (1 / τ) ⊆ QboxE := fun t ht j ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at ht
      have hj : |t j| ≤ 1 / τ := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le t j).trans ht
      exact abs_le.mp (hj.trans (show (1 / τ : ℝ) ≤ T from
        div_le_div_of_nonneg_right (by norm_num) hτ.le))
    have hparseval := integral_tensorFejerKernel_shift_eq F hT 0
    simp only [sub_zero, inner_zero_left, Complex.ofReal_zero, neg_zero, zero_mul,
      Complex.exp_zero, one_mul] at hparseval
    have htw_ball : ∀ t ∈ Metric.closedBall (0 : Euc d) (1 / τ),
        (1 / 2 : ℝ) ^ d ≤ ∏ j : Fin d, tentWeight T (t j) := fun t ht ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at ht
      calc (1 / 2 : ℝ) ^ d = ∏ _j : Fin d, (1 / 2 : ℝ) := by simp
        _ ≤ ∏ j : Fin d, tentWeight T (t j) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun j _ ↦ ?_
          have hj : |t j| ≤ 1 / τ := by
            simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le t j).trans ht
          have hdiv : |t j| / T ≤ 1 / 2 := by
            calc |t j| / T ≤ (1 / τ) / T := div_le_div_of_nonneg_right hj hT.le
              _ = 1 / 2 := by dsimp only [T]; field_simp [hτ.ne']
          exact le_max_of_le_right (by linarith)
    have hQbox_cl : IsClosed QboxE := by
      have : QboxE = ⋂ j : Fin d, (fun t : Euc d ↦ t j) ⁻¹' Set.Icc (-T) T := by ext t; simp [QboxE]
      rw [this]
      exact isClosed_iInter fun j ↦ isClosed_Icc.preimage (EuclideanSpace.proj j).continuous
    have hQbox_comp : IsCompact QboxE := by
      have hsub_big : QboxE ⊆ Metric.closedBall (0 : Euc d) (Real.sqrt d * T) := fun t ht ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
        have hsq : ∑ j : Fin d, ‖t j‖ ^ 2 ≤ (Real.sqrt d * T) ^ 2 := by
          calc ∑ j : Fin d, ‖t j‖ ^ 2
              ≤ ∑ _j : Fin d, T ^ 2 := Finset.sum_le_sum fun j _ ↦ by
                rw [Real.norm_eq_abs, sq_abs]
                have := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (ht j)) 2
                rwa [sq_abs] at this
            _ = (d : ℝ) * T ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
            _ = (Real.sqrt d * T) ^ 2 := by rw [mul_pow, Real.sq_sqrt hd_pos.le]
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
      exact (isCompact_closedBall 0 (Real.sqrt d * T)).of_isClosed_subset hQbox_cl hsub_big
    have hcont_re : Continuous fun t : Euc d ↦ (charFun F t).re :=
      Complex.continuous_re.comp continuous_charFun
    have hcont_tw : Continuous fun t : Euc d ↦
        (∏ j : Fin d, tentWeight T (t j)) * (charFun F t).re :=
      (continuous_prod_finset _ fun j _ ↦
        (continuous_tentWeight T).comp (EuclideanSpace.proj j).continuous).mul hcont_re
    have hlower : (4 * Real.pi)⁻¹ ^ d *
        ∫ t in Metric.closedBall (0 : Euc d) (1 / τ), (charFun F t).re ≤
        ∫ y : Euc d, tensorFejerKernel T y ∂F := by
      rw [hparseval]
      have hstep1 : (1 / 2 : ℝ) ^ d *
            ∫ t in Metric.closedBall (0 : Euc d) (1 / τ), (charFun F t).re ≤
          ∫ t in Metric.closedBall (0 : Euc d) (1 / τ),
            (∏ j : Fin d, tentWeight T (t j)) * (charFun F t).re := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on
          ((hcont_re.continuousOn.integrableOn_compact
            (isCompact_closedBall 0 (1 / τ))).const_mul _)
          (hcont_tw.continuousOn.integrableOn_compact (isCompact_closedBall 0 (1 / τ)))
          Metric.isClosed_closedBall.measurableSet fun t ht ↦ ?_
        exact mul_le_mul_of_nonneg_right (htw_ball t ht) (hchar_re t)
      have hstep2 : ∫ t in Metric.closedBall (0 : Euc d) (1 / τ),
            (∏ j : Fin d, tentWeight T (t j)) * (charFun F t).re ≤
          ∫ t in QboxE, (∏ j : Fin d, tentWeight T (t j)) * (charFun F t).re :=
        setIntegral_mono_set (hcont_tw.continuousOn.integrableOn_compact hQbox_comp)
          (ae_of_all _ fun t ↦ mul_nonneg
            (Finset.prod_nonneg fun j _ ↦ tentWeight_nonneg T (t j)) (hchar_re t))
          (Eventually.of_forall hball_sub)
      calc (4 * Real.pi)⁻¹ ^ d *
            ∫ t in Metric.closedBall (0 : Euc d) (1 / τ), (charFun F t).re
          = (2 * Real.pi)⁻¹ ^ d * ((1 / 2 : ℝ) ^ d *
              ∫ t in Metric.closedBall (0 : Euc d) (1 / τ), (charFun F t).re) := by
            rw [← mul_assoc, ← mul_pow]; congr 2; ring
        _ ≤ (2 * Real.pi)⁻¹ ^ d *
              ∫ t in QboxE, (∏ j : Fin d, tentWeight T (t j)) * (charFun F t).re :=
            mul_le_mul_of_nonneg_left (hstep1.trans hstep2) (by positivity)
    -- Upper bound `∫ y, tensorFejerKernel T y ∂F` by partitioning `ℝ^d` into grid cubes
    -- of side `τ`: on cube `k ∈ ℤ^d`, `tensorFejerKernel T y ≤ ∏_j w(k_j)`, `∑ w(m) ≤ 3 / τ`.
    let w : ℤ → ℝ := fun m ↦
      if |m| ≤ 1 then T / (2 * Real.pi) else 2 / (Real.pi * T * (((|m| - 1 : ℤ) : ℝ) * τ) ^ 2)
    have hw_nn : ∀ m : ℤ, 0 ≤ w m := fun m ↦ by
      dsimp only [w]; split_ifs <;> positivity
    have hcell_bound : ∀ (m : ℤ) (u : ℝ),
        (m : ℝ) * τ - τ / 2 ≤ u → u ≤ (m : ℝ) * τ + τ / 2 →
        fejerSincKernel T u ≤ w m := fun m u hu1 hu2 ↦ by
      dsimp only [w]
      split_ifs with hm
      · exact fejerSincKernel_le_div_two_pi hT.le u
      · push Not at hm
        have hm2 : (2 : ℤ) ≤ |m| := by omega
        have hm1_pos : (0 : ℝ) < ((|m| - 1 : ℤ) : ℝ) := by
          have : (1 : ℤ) ≤ |m| - 1 := by omega
          exact_mod_cast (by omega : (0 : ℤ) < |m| - 1)
        have hu_abs : ((|m| - 1 : ℤ) : ℝ) * τ ≤ |u| := by
          rcases le_or_gt 0 m with hm0 | hm0
          · have habs_m : |m| = m := abs_of_nonneg hm0
            have hm_ge2 : (2 : ℤ) ≤ m := habs_m ▸ hm2
            have hm_eq : ((|m| - 1 : ℤ) : ℝ) = (m : ℝ) - 1 := by
              rw [habs_m]; push_cast; ring
            have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ m)
            have hu_pos : 0 ≤ u := by nlinarith
            rw [hm_eq, abs_of_nonneg hu_pos]; nlinarith
          · have habs_m : |m| = -m := abs_of_neg hm0
            have hm_le2 : m ≤ -2 := by rw [habs_m] at hm2; omega
            have hm_eq : ((|m| - 1 : ℤ) : ℝ) = -(m : ℝ) - 1 := by
              rw [habs_m]; push_cast; ring
            have hm1r : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
            have hu_neg : u ≤ 0 := by nlinarith
            rw [hm_eq, abs_of_nonpos hu_neg]; nlinarith
        have hu_pos : 0 < |u| := lt_of_lt_of_le (mul_pos hm1_pos hτ) hu_abs
        refine (fejerSincKernel_le_two_div hT (abs_pos.mp hu_pos)).trans ?_
        have hsq : (((|m| - 1 : ℤ) : ℝ) * τ) ^ 2 ≤ u ^ 2 := by
          rw [← sq_abs u]
          exact pow_le_pow_left₀ (by positivity) hu_abs 2
        exact div_le_div_of_nonneg_left zero_le_two (by positivity)
          (mul_le_mul_of_nonneg_left hsq (by positivity))
    -- Cover each grid cube of side `τ` by `Metric.closedBall (k • τ) (√d * τ / 2)`.
    have hcube_sub : ∀ k : Fin d → ℤ,
        {y : Euc d | ∀ j, (k j : ℝ) * τ - τ / 2 ≤ y j ∧ y j ≤ (k j : ℝ) * τ + τ / 2} ⊆
          Metric.closedBall (WithLp.toLp 2 fun j ↦ (k j : ℝ) * τ) (Real.sqrt d * τ / 2) := by
      intro k y hy
      rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
      have hsq : ∑ j : Fin d, ‖(y - WithLp.toLp 2 fun j ↦ (k j : ℝ) * τ) j‖ ^ 2 ≤
          (Real.sqrt d * τ / 2) ^ 2 := by
        calc ∑ j : Fin d, ‖(y - WithLp.toLp 2 fun j ↦ (k j : ℝ) * τ) j‖ ^ 2
            ≤ ∑ _j : Fin d, (τ / 2) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              rw [PiLp.sub_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
              have habs : |y j - (k j : ℝ) * τ| ≤ τ / 2 := abs_le.mpr
                ⟨by linarith [(hy j).1], by linarith [(hy j).2]⟩
              have := pow_le_pow_left₀ (abs_nonneg _) habs 2
              rwa [sq_abs] at this
          _ = (d : ℝ) * (τ / 2) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = (Real.sqrt d * τ / 2) ^ 2 := by
              ring_nf; rw [Real.sq_sqrt hd_pos.le]; ring
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    -- Bound the 1D sum `∑' m : ℤ, w m ≤ 3 / τ`
    have hw_sum : Summable w ∧ ∑' m : ℤ, w m ≤ 3 / τ := by
      have htail_val : ∀ k : ℕ, 1 ≤ k →
          2 / (Real.pi * T * ((k : ℝ) * τ) ^ 2) = 1 / (Real.pi * τ) * ((k : ℝ) ^ 2)⁻¹ := by
        intro k _
        dsimp only [T]
        field_simp [Real.pi_pos.ne', hτ.ne']
      have hsum_nat : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) :=
        Iff.mpr Real.summable_nat_pow_inv (by norm_num : 1 < 2)
      have htsum_sq_le : ∑' k : ℕ, (if k = 0 then (0 : ℝ) else ((k : ℝ) ^ 2)⁻¹) ≤ 2 := by
        have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N,
            (if k = 0 then (0 : ℝ) else ((k : ℝ) ^ 2)⁻¹) ≤ 2 := fun N ↦ by
          have hind : ∀ n : ℕ, 1 ≤ n →
              ∑ k ∈ Finset.range (n + 1), (if k = 0 then (0 : ℝ) else ((k : ℝ) ^ 2)⁻¹) ≤
                2 - 1 / (n : ℝ) := fun n hn ↦ by
            induction n, hn using Nat.le_induction with
            | base => simp [Finset.sum_range_succ]; norm_num
            | succ m hm ih =>
              rw [Finset.sum_range_succ]
              simp only [Nat.succ_ne_zero, ↓reduceIte]
              have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
              have hstep : (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
                push_cast
                have hdiff : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
                  field_simp; ring
                rw [hdiff, one_div]
                exact inv_anti₀ (by positivity) (by nlinarith)
              linarith
          rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hN
          · simp
          · have := hind N hN
            have hle : ∑ k ∈ Finset.range N, (if k = 0 then (0 : ℝ) else ((k : ℝ) ^ 2)⁻¹) ≤
                ∑ k ∈ Finset.range (N + 1), (if k = 0 then (0 : ℝ) else ((k : ℝ) ^ 2)⁻¹) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
                (fun k _ _ ↦ by split_ifs <;> positivity)
            linarith [div_nonneg zero_le_one (Nat.cast_nonneg (α := ℝ) N)]
        have hs : Summable (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else ((k : ℝ) ^ 2)⁻¹) :=
          hsum_nat.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
            (fun k ↦ by split_ifs <;> simp)
        exact hs.tsum_le_of_sum_range_le hpart
      have hw_even : ∀ m : ℤ, w (-m) = w m := fun m ↦ by simp [w, abs_neg]
      have hw_nat_summable : Summable (fun n : ℕ ↦ w (n : ℤ)) := by
        have hdom : Summable (fun n : ℕ ↦
            if n ≤ 1 then T / (2 * Real.pi)
            else 1 / (Real.pi * τ) * (((n - 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
          have hshift : Summable (fun n : ℕ ↦ 1 / (Real.pi * τ) * (((n - 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
            have h1 : Summable (fun n : ℕ ↦ (((n : ℕ) : ℝ) ^ 2)⁻¹) := hsum_nat
            rw [← summable_nat_add_iff 1]
            simpa using h1.mul_left (1 / (Real.pi * τ))
          refine Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) (fun n ↦ ?_)
            ((summable_of_ne_finset_zero (f := fun n : ℕ ↦ if n ≤ 1 then T / (2 * Real.pi) else 0)
              (s := {0, 1}) (fun n hn ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
                have hgt : ¬ n ≤ 1 := by omega
                simp [hgt])).add hshift)
          · split_ifs with hn
            · exact le_add_of_nonneg_right (by positivity)
            · exact le_add_of_nonneg_left (by positivity)
        refine hdom.of_nonneg_of_le (fun n ↦ hw_nn n) fun n ↦ ?_
        dsimp only [w]
        have habs_n : |(n : ℤ)| = (n : ℤ) := abs_of_nonneg (Int.natCast_nonneg n)
        rw [habs_n]
        by_cases hn : n ≤ 1
        · have h1 : (n : ℤ) ≤ 1 := by omega
          simp [hn, h1]
        · have h1 : ¬ (n : ℤ) ≤ 1 := by omega
          simp only [hn, h1, ↓reduceIte]
          have hsub : (((n : ℤ) - 1 : ℤ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
            have : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
            exact_mod_cast this
          rw [hsub, htail_val (n - 1) (by omega)]
      have hw_summable : Summable w := by
        rw [summable_int_iff_summable_nat_and_neg]
        exact ⟨hw_nat_summable, by simpa [hw_even] using hw_nat_summable⟩
      refine ⟨hw_summable, ?_⟩
      -- Sum `w` over `ℤ`: `w 0 + 2 * ∑_{n ≥ 1} w n`
      have hsplit_int : ∑' m : ℤ, w m = w 0 + 2 * ∑' n : ℕ, w ((n + 1 : ℕ) : ℤ) := by
        rw [tsum_int_eq_zero_add_tsum_pnat hw_summable]
        have hpos_sum : ∑' n : ℕ+, w (n : ℤ) = ∑' n : ℕ, w ((n + 1 : ℕ) : ℤ) :=
          (Equiv.pnatEquivNat.symm.tsum_eq fun n : ℕ+ ↦ w (n : ℤ)).symm
        have hneg_sum : ∑' n : ℕ+, w (-(n : ℤ)) = ∑' n : ℕ, w ((n + 1 : ℕ) : ℤ) := by
          simp_rw [hw_even]; exact hpos_sum
        rw [hpos_sum, hneg_sum]; ring
      rw [hsplit_int]
      have hw0 : w 0 = 1 / (Real.pi * τ) := by
        simp only [w, abs_zero, zero_le_one, ↓reduceIte, T]; field_simp [Real.pi_pos.ne', hτ.ne']
      have hw1 : w 1 = 1 / (Real.pi * τ) := by
        simp only [w, abs_one, le_refl, ↓reduceIte, T]; field_simp [Real.pi_pos.ne', hτ.ne']
      have htail_sum : ∑' n : ℕ, w ((n + 1 : ℕ) : ℤ) =
          w 1 + ∑' k : ℕ, w ((k + 2 : ℕ) : ℤ) := by
        have hs1 : Summable fun n : ℕ ↦ w ((n + 1 : ℕ) : ℤ) :=
          (summable_nat_add_iff 1).mpr hw_nat_summable
        have hstep := hs1.tsum_eq_zero_add
        simp only [zero_add, Nat.cast_one] at hstep
        exact hstep
      have htail2 : ∑' k : ℕ, w ((k + 2 : ℕ) : ℤ) ≤ 2 / (Real.pi * τ) := by
        have hterm : ∀ k : ℕ, w ((k + 2 : ℕ) : ℤ) =
            1 / (Real.pi * τ) * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := fun k ↦ by
          dsimp only [w]
          have habs_k : |((k + 2 : ℕ) : ℤ)| = ((k + 2 : ℕ) : ℤ) :=
            abs_of_nonneg (Int.natCast_nonneg (k + 2))
          rw [habs_k]
          have hgt : ¬ ((k + 2 : ℕ) : ℤ) ≤ 1 := by omega
          simp only [hgt, ↓reduceIte]
          have hsub : ((((k + 2 : ℕ) : ℤ) - 1 : ℤ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
            have : ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by omega
            exact_mod_cast this
          rw [hsub, htail_val (k + 1) (by omega)]
        simp_rw [hterm, tsum_mul_left]
        have hshift_eq : ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ =
            ∑' k : ℕ, (if k = 0 then (0 : ℝ) else ((k : ℝ) ^ 2)⁻¹) := by
          have hs : Summable fun k : ℕ ↦ (if k = 0 then (0 : ℝ) else ((k : ℝ) ^ 2)⁻¹) :=
            hsum_nat.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
              (fun k ↦ by split_ifs <;> simp)
          rw [hs.tsum_eq_zero_add]
          simp
        rw [hshift_eq]
        calc 1 / (Real.pi * τ) * ∑' k : ℕ, (if k = 0 then (0 : ℝ) else ((k : ℝ) ^ 2)⁻¹)
            ≤ 1 / (Real.pi * τ) * 2 := mul_le_mul_of_nonneg_left htsum_sq_le (by positivity)
          _ = 2 / (Real.pi * τ) := by ring
      rw [hw0, htail_sum, hw1]
      have h7pi : 7 / Real.pi ≤ 3 := by
        rw [div_le_iff₀ Real.pi_pos]
        linarith [Real.pi_gt_three]
      calc 1 / (Real.pi * τ) + 2 * (1 / (Real.pi * τ) + ∑' k : ℕ, w ((k + 2 : ℕ) : ℤ))
          ≤ 1 / (Real.pi * τ) + 2 * (1 / (Real.pi * τ) + 2 / (Real.pi * τ)) := by linarith
        _ = (7 / Real.pi) / τ := by field_simp [Real.pi_pos.ne', hτ.ne']; ring
        _ ≤ 3 / τ := div_le_div_of_nonneg_right h7pi hτ.le
    -- Now bound `∫ y, tensorFejerKernel T y ∂F ≤ (3 / τ)^d * concFunc F (√d * τ)`
    have hupper : ∫ y : Euc d, tensorFejerKernel T y ∂F ≤
        (3 / τ) ^ d * concFunc F (Real.sqrt d * τ) := by
      let cell : (Fin d → ℤ) → Set (Euc d) := fun k ↦
        {y : Euc d | ∀ j, (k j : ℝ) * τ - τ / 2 ≤ y j ∧ y j < (k j : ℝ) * τ + τ / 2}
      have hcell_meas : ∀ k : Fin d → ℤ, MeasurableSet (cell k) := fun k ↦ by
        have : cell k = ⋂ j : Fin d, (fun y : Euc d ↦ y j) ⁻¹'
            Set.Ico ((k j : ℝ) * τ - τ / 2) ((k j : ℝ) * τ + τ / 2) := by
          ext y; simp [cell, Set.mem_Ico]
        rw [this]
        exact MeasurableSet.iInter fun j ↦
          measurableSet_Ico.preimage (EuclideanSpace.proj j).continuous.measurable
      have hcell_cov : ∀ y : Euc d, ∃ k : Fin d → ℤ, y ∈ cell k := fun y ↦ by
        refine ⟨fun j ↦ ⌊y j / τ + 1 / 2⌋, fun j ↦ ?_⟩
        have hfl := Int.floor_le (y j / τ + 1 / 2)
        have hfl' := Int.lt_floor_add_one (y j / τ + 1 / 2)
        have h1 : ((⌊y j / τ + 1 / 2⌋ : ℤ) : ℝ) * τ ≤ (y j / τ + 1 / 2) * τ :=
          mul_le_mul_of_nonneg_right hfl hτ.le
        have h2 : (y j / τ + 1 / 2) * τ < (((⌊y j / τ + 1 / 2⌋ : ℤ) : ℝ) + 1) * τ :=
          mul_lt_mul_of_pos_right hfl' hτ
        rw [add_mul, div_mul_cancel₀ _ hτ.ne'] at h1 h2
        exact ⟨by linarith, by linarith⟩
      have hcell_val : ∀ (k : Fin d → ℤ) (y : Euc d), y ∈ cell k →
          tensorFejerKernel T y ≤ ∏ j : Fin d, w (k j) := fun k y hy ↦ by
        unfold tensorFejerKernel
        exact Finset.prod_le_prod₀ (fun j _ ↦ fejerSincKernel_nonneg hT.le (y j))
          fun j _ ↦ hcell_bound (k j) (y j) (hy j).1 (hy j).2.le
      have hF_cell : ∀ k : Fin d → ℤ, F.real (cell k) ≤ concFunc F (Real.sqrt d * τ) := fun k ↦ by
        have hsub : cell k ⊆
            Metric.closedBall (WithLp.toLp 2 fun j ↦ (k j : ℝ) * τ) (Real.sqrt d * τ / 2) :=
          fun y hy ↦ hcube_sub k fun j ↦ ⟨(hy j).1, (hy j).2.le⟩
        exact (measureReal_mono hsub (measure_ne_top F _)).trans
          (measureReal_closedBall_le_concFunc F _ (Real.sqrt d * τ))
      have htsum_enn_prod : ∀ m : ℕ,
          ∑' k : Fin m → ℤ, ENNReal.ofReal (∏ j : Fin m, w (k j)) =
            (∑' x : ℤ, ENNReal.ofReal (w x)) ^ m := by
        intro m
        induction m with
        | zero => simp [pow_zero]
        | succ m ih =>
          let e : (ℤ × (Fin m → ℤ)) ≃ (Fin (m + 1) → ℤ) :=
            { toFun := fun p ↦ Fin.cons p.1 p.2
              invFun := fun f ↦ (f 0, Fin.tail f)
              left_inv := fun ⟨x, g⟩ ↦ by ext <;> simp
              right_inv := fun f ↦ Fin.cons_self_tail f }
          have he : ∑' k : Fin (m + 1) → ℤ, ENNReal.ofReal (∏ j : Fin (m + 1), w (k j)) =
              ∑' p : ℤ × (Fin m → ℤ), ENNReal.ofReal (∏ j : Fin (m + 1), w (e p j)) :=
            (e.tsum_eq fun k : Fin (m + 1) → ℤ ↦ ENNReal.ofReal (∏ j : Fin (m + 1), w (k j))).symm
          rw [he]
          have hterm_eq : ∀ p : ℤ × (Fin m → ℤ),
              ENNReal.ofReal (∏ j : Fin (m + 1), w (e p j)) =
                ENNReal.ofReal (w p.1) * ENNReal.ofReal (∏ j : Fin m, w (p.2 j)) := fun p ↦ by
            simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
            exact ENNReal.ofReal_mul (hw_nn p.1)
          simp_rw [hterm_eq]
          rw [tsum_prod']
          dsimp only
          simp_rw [ENNReal.tsum_mul_left, ih]
          rw [ENNReal.tsum_mul_right, pow_succ']
      -- Compare Bochner integral via lintegral and countable union
      have hint_K : Integrable (tensorFejerKernel (d := d) T) F :=
        (integrable_const ((T / (2 * Real.pi)) ^ d)).mono'
          (continuous_tensorFejerKernel T).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_of_nonneg (tensorFejerKernel_nonneg hT.le y)]
            exact tensorFejerKernel_le hT.le y)
      rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun y ↦ tensorFejerKernel_nonneg hT.le y) hint_K.aestronglyMeasurable]
      have hpt_enn : ∀ y : Euc d, ENNReal.ofReal (tensorFejerKernel T y) ≤
          ∑' k : Fin d → ℤ,
            (cell k).indicator (fun _ ↦ ENNReal.ofReal (∏ j : Fin d, w (k j))) y := by
        intro y
        obtain ⟨k₀, hk₀⟩ := hcell_cov y
        calc ENNReal.ofReal (tensorFejerKernel T y)
            ≤ ENNReal.ofReal (∏ j : Fin d, w (k₀ j)) :=
              ENNReal.ofReal_le_ofReal (hcell_val k₀ y hk₀)
          _ = (cell k₀).indicator (fun _ ↦ ENNReal.ofReal (∏ j : Fin d, w (k₀ j))) y := by
              rw [Set.indicator_of_mem hk₀]
          _ ≤ ∑' k : Fin d → ℤ,
                (cell k).indicator (fun _ ↦ ENNReal.ofReal (∏ j : Fin d, w (k j))) y :=
              le_tsum (f := fun k : Fin d → ℤ ↦
                (cell k).indicator (fun _ ↦ ENNReal.ofReal (∏ j : Fin d, w (k j))) y) k₀
      have hlint : ∫⁻ y : Euc d, ENNReal.ofReal (tensorFejerKernel T y) ∂F ≤
          ENNReal.ofReal ((3 / τ) ^ d * concFunc F (Real.sqrt d * τ)) := by
        calc ∫⁻ y : Euc d, ENNReal.ofReal (tensorFejerKernel T y) ∂F
            ≤ ∫⁻ y : Euc d, ∑' k : Fin d → ℤ,
                (cell k).indicator (fun _ ↦ ENNReal.ofReal (∏ j : Fin d, w (k j))) y ∂F :=
              lintegral_mono hpt_enn
          _ = ∑' k : Fin d → ℤ, ∫⁻ y : Euc d,
                (cell k).indicator (fun _ ↦ ENNReal.ofReal (∏ j : Fin d, w (k j))) y ∂F :=
              lintegral_tsum fun k ↦ (measurable_const.indicator (hcell_meas k)).aemeasurable
          _ = ∑' k : Fin d → ℤ, ENNReal.ofReal (∏ j : Fin d, w (k j)) * F (cell k) := by
              refine tsum_congr fun k ↦ ?_
              rw [lintegral_indicator (hcell_meas k), lintegral_const, Measure.restrict_apply_univ]
          _ ≤ ∑' k : Fin d → ℤ,
                ENNReal.ofReal (∏ j : Fin d, w (k j)) *
                  ENNReal.ofReal (concFunc F (Real.sqrt d * τ)) := by
              refine tsum_le_tsum fun k ↦ mul_le_mul_of_nonneg_left ?_ zero_le
              rw [← ENNReal.ofReal_toReal (measure_ne_top F _)]
              exact ENNReal.ofReal_le_ofReal (hF_cell k)
          _ = (∑' k : Fin d → ℤ, ENNReal.ofReal (∏ j : Fin d, w (k j))) *
                ENNReal.ofReal (concFunc F (Real.sqrt d * τ)) := ENNReal.tsum_mul_right
          _ = (∑' x : ℤ, ENNReal.ofReal (w x)) ^ d *
                ENNReal.ofReal (concFunc F (Real.sqrt d * τ)) := by rw [htsum_enn_prod]
          _ = ENNReal.ofReal ((∑' m : ℤ, w m) ^ d) *
                ENNReal.ofReal (concFunc F (Real.sqrt d * τ)) := by
              rw [← ENNReal.ofReal_tsum_of_nonneg hw_nn hw_sum.1,
                ENNReal.ofReal_pow (tsum_nonneg hw_nn)]
          _ ≤ ENNReal.ofReal ((3 / τ) ^ d) *
                ENNReal.ofReal (concFunc F (Real.sqrt d * τ)) := by
              refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
              exact pow_le_pow_left₀ (tsum_nonneg hw_nn) hw_sum.2 d
          _ = ENNReal.ofReal ((3 / τ) ^ d * concFunc F (Real.sqrt d * τ)) :=
              (ENNReal.ofReal_mul (by positivity)).symm
      rw [← ENNReal.toReal_ofReal (mul_nonneg (by positivity) (concFunc_nonneg F _))]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
    -- Combine `hlower`, `hupper`, and covering `concFunc F (√d * τ) ≤ (1 + d)^d * concFunc F τ`
    have hcov_sd : concFunc F (Real.sqrt d * τ) ≤ (1 + (d : ℝ)) ^ d * concFunc F τ := by
      have h1 := concFunc_le_mul_euclidean F (mul_pos hsd_pos hτ) hτ
      have hmul : Real.sqrt d * (Real.sqrt d * τ) / τ = (d : ℝ) := by
        field_simp [hτ.ne']
        exact Real.sq_sqrt hd_pos.le
      rw [hmul, Nat.floor_natCast] at h1
      exact h1
    have hcomb : (4 * Real.pi)⁻¹ ^ d *
        ∫ t in Metric.closedBall (0 : Euc d) (1 / τ), (charFun F t).re ≤
        (3 / τ) ^ d * ((1 + (d : ℝ)) ^ d * concFunc F τ) :=
      hlower.trans (hupper.trans (mul_le_mul_of_nonneg_left hcov_sd (by positivity)))
    have hmul_both := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ (4 * Real.pi * τ) ^ d by positivity)
    have hlhs : (4 * Real.pi * τ) ^ d * ((4 * Real.pi)⁻¹ ^ d *
        ∫ t in Metric.closedBall (0 : Euc d) (1 / τ), (charFun F t).re) =
        τ ^ d * ∫ t in Metric.closedBall (0 : Euc d) (1 / τ), (charFun F t).re := by
      rw [← mul_assoc, ← mul_pow]
      have hcancel : 4 * Real.pi * τ * (4 * Real.pi)⁻¹ = τ := by
        field_simp [Real.pi_pos.ne']
      rw [hcancel]
    have hrhs : (4 * Real.pi * τ) ^ d * ((3 / τ) ^ d * ((1 + (d : ℝ)) ^ d * concFunc F τ)) =
        (12 * Real.pi * (1 + (d : ℝ))) ^ d * concFunc F τ := by
      rw [← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow]
      congr 2
      field_simp [hτ.ne']
      ring
    linarith

end MultivariateEsseen

end ProbabilityTheory
