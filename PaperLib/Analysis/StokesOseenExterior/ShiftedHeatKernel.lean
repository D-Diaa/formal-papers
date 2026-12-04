module

public import PaperLib.Analysis.StokesOseenExterior.OseenMultipliers
public import PaperLib.Analysis.StokesOseenExterior.OseenPotentialBounds

import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Shifted 3D Heat Kernel Time-Integral Bounds and Fourier Transforms

This module defines the shifted 3D heat kernel $H_t(x) = (4\pi t)^{-3/2} e^{-\|x + t e_0\|^2/(4t)}$
and its spatial partial derivatives $\partial_{x_j} H_t(x)$, and proves:

1. Pointwise time-integral domination of $H_t(x)$ and $|\partial_{x_j} H_t(x)|$ over
   $t \in (0,\infty)$ by the anisotropic Oseen wake kernels `oseenWakeKernel0` and
   `oseenWakeKernel1`.
2. $L^1(\mathbb{R}^3)$ integrability and explicit Fourier transforms
   $\widehat{H_t}(\xi) = e^{-t a(\xi)}$ and
   $\widehat{\partial_{x_j} H_t}(\xi) = 2\pi i \xi_j e^{-t a(\xi)}$,
   where $a(\xi) = 4\pi^2 \|\xi\|^2 - 2\pi i \xi_0$ is `stationaryOseenDisp3D 1 ξ`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform RealInnerProductSpace

section ShiftedHeatKernelDefs

/-- Shifted 3D heat kernel $H_t(x) = (4\pi t)^{-3/2} \exp(-\|x + t e_0\|^2 / (4t))$. -/
def shiftedHeatKernel (t : ℝ) (x : Euclid3) : ℝ :=
  (4 * Real.pi * t) ^ (-3 / 2 : ℝ) *
    Real.exp (-‖x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ^ 2 / (4 * t))

/-- Spatial partial derivative $\partial_{x_j} H_t(x) = -\frac{(x + t e_0)_j}{2t} H_t(x)$ of the
shifted 3D heat kernel. -/
def shiftedHeatKernelDeriv (j : Fin 3) (t : ℝ) (x : Euclid3) : ℝ :=
  -((x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) j / (2 * t)) * shiftedHeatKernel t x

/-- Nonnegativity of `shiftedHeatKernel` for $t > 0$. -/
lemma shiftedHeatKernel_nonneg {t : ℝ} (ht : 0 < t) (x : Euclid3) :
    0 ≤ shiftedHeatKernel t x := by
  unfold shiftedHeatKernel
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)

/-- Joint measurability of `(t, y) ↦ shiftedHeatKernel t (x - y)` on
$\mathbb{R} \times \mathbb{R}^3$. -/
lemma measurable_shiftedHeatKernel_sub (x : Euclid3) :
    Measurable (fun p : ℝ × Euclid3 ↦ shiftedHeatKernel p.1 (x - p.2)) := by
  unfold shiftedHeatKernel
  refine ((measurable_const.mul measurable_fst).pow_const _).mul ?_
  refine Real.continuous_exp.measurable.comp ?_
  have hc : Continuous (fun p : ℝ × Euclid3 ↦
      ‖x - p.2 + p.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ^ 2) :=
    (((continuous_const.sub continuous_snd).add
      (continuous_fst.smul continuous_const)).norm).pow 2
  exact hc.measurable.neg.div (measurable_const.mul measurable_fst)

/-- Joint measurability of `(t, y) ↦ shiftedHeatKernelDeriv j t (x - y)`. -/
lemma measurable_shiftedHeatKernelDeriv_sub (j : Fin 3) (x : Euclid3) :
    Measurable (fun p : ℝ × Euclid3 ↦ shiftedHeatKernelDeriv j p.1 (x - p.2)) := by
  unfold shiftedHeatKernelDeriv
  have hc : Continuous (fun p : ℝ × Euclid3 ↦
      (x - p.2 + p.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp
      ((continuous_const.sub continuous_snd).add (continuous_fst.smul continuous_const))
  exact (hc.measurable.div (measurable_const.mul measurable_fst)).neg.mul
    (measurable_shiftedHeatKernel_sub x)

/-- Time measurability of `shiftedHeatKernel · x`. -/
lemma measurable_shiftedHeatKernel_time (x : Euclid3) :
    Measurable (fun t : ℝ ↦ shiftedHeatKernel t x) := by
  unfold shiftedHeatKernel
  refine ((measurable_const.mul measurable_id).pow_const _).mul ?_
  refine Real.continuous_exp.measurable.comp ?_
  have hcont : Continuous (fun t : ℝ ↦
      ‖x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ^ 2) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).norm).pow 2
  exact hcont.measurable.neg.div (measurable_const.mul measurable_id)

/-- Time measurability of `shiftedHeatKernelDeriv j · x`. -/
lemma measurable_shiftedHeatKernelDeriv_time (j : Fin 3) (x : Euclid3) :
    Measurable (fun t : ℝ ↦ shiftedHeatKernelDeriv j t x) := by
  unfold shiftedHeatKernelDeriv
  have hcoord : Continuous (fun t : ℝ ↦
      (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  exact (hcoord.measurable.div (measurable_const.mul measurable_id)).neg.mul
    (measurable_shiftedHeatKernel_time x)

end ShiftedHeatKernelDefs

section TimeIntegralBounds

private lemma shifted_norm_sq_div_eq {t : ℝ} (ht : 0 < t) (x : Euclid3) :
    ‖x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ^ 2 / (4 * t) =
      (‖x‖ + x 0) / 2 + (Real.sqrt t / 2 - ‖x‖ / (2 * Real.sqrt t)) ^ 2 := by
  set e0 : Euclid3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hinner : ⟪x, e0⟫ = x 0 := by
    rw [real_inner_comm]; simp [e0, EuclideanSpace.inner_single_left]
  have hnorm_sq : ‖x + t • e0‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * x 0 + t ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, hinner, norm_smul, Real.norm_of_nonneg ht.le,
      he0_norm, mul_one]
    ring
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  rw [hnorm_sq]
  field_simp [ht.ne', hst]
  rw [hsq]
  ring

private lemma shifted_exponent_neg_eq {t : ℝ} (ht : 0 < t) (x : Euclid3) :
    -‖x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ^ 2 / (4 * t) =
      -(‖x‖ + x 0) / 2 - (Real.sqrt t / 2 - ‖x‖ / (2 * Real.sqrt t)) ^ 2 := by
  have h := shifted_norm_sq_div_eq ht x
  rw [neg_div, h]
  ring

private lemma mul_exp_neg_half_sq_le_one (w : ℝ) :
    w * Real.exp (-(w ^ 2 / 2)) ≤ 1 := by
  have h1 : w ≤ Real.exp (w ^ 2 / 2) := by
    have h2 := Real.add_one_le_exp (w ^ 2 / 2)
    have h3 : 0 ≤ (w - 1) ^ 2 / 2 := by positivity
    linarith
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos _)).2 h1

private lemma hasDerivAt_wakeSub {r t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ Real.sqrt s / 2 - r / (2 * Real.sqrt s))
      (1 / (4 * Real.sqrt t) + r / (4 * t * Real.sqrt t)) t := by
  have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := Real.hasDerivAt_sqrt ht.ne'
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.sqrt s / 2) (1 / (2 * Real.sqrt t) / 2) t :=
    hsq.div_const 2
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have h2a : HasDerivAt (fun s : ℝ ↦ 2 * Real.sqrt s) (2 * (1 / (2 * Real.sqrt t))) t :=
    hsq.const_mul 2
  have h2b : HasDerivAt (fun s : ℝ ↦ (2 * Real.sqrt s)⁻¹)
      (-(2 * (1 / (2 * Real.sqrt t))) / (2 * Real.sqrt t) ^ 2) t :=
    h2a.inv (mul_ne_zero two_ne_zero hst)
  have h2 : HasDerivAt (fun s : ℝ ↦ r / (2 * Real.sqrt s))
      (r * (-(2 * (1 / (2 * Real.sqrt t))) / (2 * Real.sqrt t) ^ 2)) t := by
    simpa only [div_eq_mul_inv] using h2b.const_mul r
  convert h1.sub h2 using 1
  have htsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  field_simp [ht.ne', hst]
  rw [htsq]
  ring

private lemma rpow_neg_three_halves_eq {t : ℝ} (ht : 0 < t) :
    t ^ (-3 / 2 : ℝ) = (t * Real.sqrt t)⁻¹ := by
  rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg ht.le,
    show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

private lemma continuousOn_wakeSub {r a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun s : ℝ ↦ Real.sqrt s / 2 - r / (2 * Real.sqrt s)) (Set.Icc a b) := by
  refine ContinuousOn.sub (Real.continuous_sqrt.continuousOn.div_const 2) ?_
  refine continuousOn_const.div
    (continuousOn_const.mul Real.continuous_sqrt.continuousOn) ?_
  intro s hs
  exact mul_ne_zero two_ne_zero (Real.sqrt_pos.2 (lt_of_lt_of_le ha hs.1)).ne'

private lemma continuousOn_wakeSubDeriv {r a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun s : ℝ ↦ 1 / (4 * Real.sqrt s) + r / (4 * s * Real.sqrt s))
      (Set.Icc a b) := by
  refine ContinuousOn.add ?_ ?_
  · refine continuousOn_const.div
      (continuousOn_const.mul Real.continuous_sqrt.continuousOn) ?_
    intro s hs
    exact mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (lt_of_lt_of_le ha hs.1)).ne'
  · refine continuousOn_const.div
      ((continuousOn_const.mul continuousOn_id).mul Real.continuous_sqrt.continuousOn) ?_
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le ha hs.1
    exact mul_ne_zero (mul_ne_zero (by norm_num) hs0.ne') (Real.sqrt_pos.2 hs0).ne'

private lemma integral_wakeSub_gaussian_le {c r a b : ℝ} (hc : 0 < c) (hr : 0 < r)
    (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b,
      Real.exp (-c * (Real.sqrt t / 2 - r / (2 * Real.sqrt t)) ^ 2) *
        (1 / (4 * Real.sqrt t) + r / (4 * t * Real.sqrt t)) ≤ Real.sqrt (Real.pi / c) := by
  let u : ℝ → ℝ := fun s ↦ Real.sqrt s / 2 - r / (2 * Real.sqrt s)
  let u' : ℝ → ℝ := fun s ↦ 1 / (4 * Real.sqrt s) + r / (4 * s * Real.sqrt s)
  have hu_deriv : ∀ s ∈ Set.uIcc a b, HasDerivAt u (u' s) s := by
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    exact hasDerivAt_wakeSub (lt_of_lt_of_le ha hs.1)
  have hu'_cont : ContinuousOn u' (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact continuousOn_wakeSubDeriv ha
  have hg_cont : Continuous (fun y : ℝ ↦ Real.exp (-c * y ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
  have hsub := intervalIntegral.integral_comp_mul_deriv hu_deriv hu'_cont hg_cont
  change (∫ t in a..b, ((fun y : ℝ ↦ Real.exp (-c * y ^ 2)) ∘ u) t * u' t) ≤ _
  rw [hsub]
  have hu_le : u a ≤ u b := by
    have hsq_le : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
    have hsq_pos : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
    have h1 : Real.sqrt a / 2 ≤ Real.sqrt b / 2 := by linarith
    have h2 : r / (2 * Real.sqrt b) ≤ r / (2 * Real.sqrt a) :=
      div_le_div_of_nonneg_left hr.le (by positivity) (by linarith)
    dsimp only [u]; linarith
  rw [intervalIntegral.integral_of_le hu_le]
  have hint : Integrable (fun y : ℝ ↦ Real.exp (-c * y ^ 2)) volume :=
    integrable_exp_neg_mul_sq hc
  have hle : ∫ y in Set.Ioc (u a) (u b), Real.exp (-c * y ^ 2) ≤
      ∫ y : ℝ, Real.exp (-c * y ^ 2) :=
    setIntegral_le_integral hint (Eventually.of_forall fun y ↦ (Real.exp_pos _).le)
  have hgauss : ∫ y : ℝ, Real.exp (-c * y ^ 2) = Real.sqrt (Real.pi / c) :=
    integral_gaussian c
  linarith

private lemma lintegral_set_of_exhaustion {S : Set ℝ} (hS : MeasurableSet S)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) {A : ℕ → Set ℝ}
    (hAm : ∀ n, MeasurableSet (A n)) (hmono : Monotone A)
    (hunion : S = ⋃ n : ℕ, A n) {M : ℝ≥0∞}
    (hbound : ∀ n : ℕ, ∫⁻ t in A n, f t ≤ M) :
    ∫⁻ t in S, f t ≤ M := by
  have hind : ∀ t : ℝ, S.indicator f t = ⨆ n : ℕ, (A n).indicator f t := by
    intro t
    by_cases ht : t ∈ S
    · rw [Set.indicator_of_mem ht]
      have ht' : t ∈ ⋃ n, A n := hunion ▸ ht
      rcases Set.mem_iUnion.1 ht' with ⟨n₀, hn₀⟩
      apply le_antisymm
      · exact le_iSup_of_le n₀ (by rw [Set.indicator_of_mem hn₀])
      · refine iSup_le fun n ↦ ?_
        by_cases h : t ∈ A n
        · rw [Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h]; exact zero_le
    · rw [Set.indicator_of_notMem ht]
      symm
      refine le_antisymm (iSup_le fun n ↦ ?_) zero_le
      have hnot : t ∉ A n := fun h ↦ ht (hunion.symm ▸ Set.mem_iUnion.2 ⟨n, h⟩)
      rw [Set.indicator_of_notMem hnot]
  have hmono_ind : Monotone (fun n : ℕ ↦ (A n).indicator f) := by
    intro m n hmn t
    dsimp only
    by_cases hm : t ∈ A m
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hmono hmn hm)]
    · rw [Set.indicator_of_notMem hm]; exact zero_le
  rw [← lintegral_indicator hS]
  simp_rw [hind]
  rw [lintegral_iSup (fun n ↦ hf.indicator (hAm n)) hmono_ind]
  refine iSup_le fun n ↦ ?_
  rw [lintegral_indicator (hAm n)]
  exact hbound n

/-- Time integral bound of the shifted heat kernel by `oseenWakeKernel0`. -/
lemma lintegral_shiftedHeatKernel_le {x : Euclid3} (hx : x ≠ 0) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (shiftedHeatKernel t x) ≤
      ENNReal.ofReal ((4 * Real.pi) ^ (-3 / 2 : ℝ) * (4 * Real.sqrt Real.pi)) *
        ENNReal.ofReal (oseenWakeKernel0 x) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  let A : ℕ → Set ℝ := fun n ↦ Set.Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)
  have hAm : ∀ n, MeasurableSet (A n) := fun _ ↦ measurableSet_Ioc
  have hmono : Monotone A := by
    intro m n hmn t ht
    have hcast : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hcast
    exact ⟨lt_of_le_of_lt hdiv ht.1, ht.2.trans hcast⟩
  have hunion : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, A n := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_iUnion, A, Set.mem_Ioc]
    constructor
    · intro ht
      obtain ⟨n1, hn1⟩ := exists_nat_gt t⁻¹
      obtain ⟨n2, hn2⟩ := exists_nat_gt t
      refine ⟨max n1 n2, ?_, ?_⟩
      · have h1 : t⁻¹ < ((max n1 n2 : ℕ) : ℝ) + 1 := by
          have : (n1 : ℝ) ≤ (max n1 n2 : ℕ) := by exact_mod_cast le_max_left n1 n2
          linarith
        rw [one_div, inv_lt_comm₀ (by positivity) ht]
        exact h1
      · have : (n2 : ℝ) ≤ (max n1 n2 : ℕ) := by exact_mod_cast le_max_right n1 n2
        linarith
    · rintro ⟨n, h1, _⟩
      exact lt_trans (by positivity) h1
  refine lintegral_set_of_exhaustion measurableSet_Ioi
    (measurable_shiftedHeatKernel_time x).ennreal_ofReal hAm hmono hunion fun n ↦ ?_
  set a : ℝ := 1 / ((n : ℝ) + 1)
  set b : ℝ := (n : ℝ) + 1
  have ha : 0 < a := by positivity
  have hab : a ≤ b := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : a ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
    linarith
  let c0 : ℝ := (4 * Real.pi) ^ (-3 / 2 : ℝ) * Real.exp (-(‖x‖ + x 0) / 2) * (4 / ‖x‖)
  have hc0_nn : 0 ≤ c0 := by positivity
  let g : ℝ → ℝ := fun t ↦
    c0 * (Real.exp (-((Real.sqrt t / 2 - ‖x‖ / (2 * Real.sqrt t)) ^ 2)) *
      (1 / (4 * Real.sqrt t) + ‖x‖ / (4 * t * Real.sqrt t)))
  have hpt : ∀ t ∈ Set.Ioc a b,
      ENNReal.ofReal (shiftedHeatKernel t x) ≤ ENNReal.ofReal (g t) := by
    intro t ht
    have ht0 : 0 < t := lt_trans ha ht.1
    refine ENNReal.ofReal_le_ofReal ?_
    unfold shiftedHeatKernel
    rw [Real.mul_rpow (by positivity) ht0.le, rpow_neg_three_halves_eq ht0,
      shifted_exponent_neg_eq ht0 x, Real.exp_sub]
    have hstep : (t * Real.sqrt t)⁻¹ ≤
        (4 / ‖x‖) * (1 / (4 * Real.sqrt t) + ‖x‖ / (4 * t * Real.sqrt t)) := by
      have hnonneg : 0 ≤ 1 / (4 * Real.sqrt t) := by positivity
      have h4 : (t * Real.sqrt t)⁻¹ = (4 / ‖x‖) * (‖x‖ / (4 * t * Real.sqrt t)) := by
        field_simp [hr.ne', ht0.ne', (Real.sqrt_pos.2 ht0).ne']
      rw [h4]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hfac : 0 ≤ (4 * Real.pi) ^ (-3 / 2 : ℝ) *
        (Real.exp (-(‖x‖ + x 0) / 2) *
          Real.exp (-((Real.sqrt t / 2 - ‖x‖ / (2 * Real.sqrt t)) ^ 2))) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hstep hfac
    have hrew1 : (4 * Real.pi) ^ (-3 / 2 : ℝ) * (t * Real.sqrt t)⁻¹ *
        (Real.exp (-(‖x‖ + x 0) / 2) /
          Real.exp ((Real.sqrt t / 2 - ‖x‖ / (2 * Real.sqrt t)) ^ 2)) =
        (4 * Real.pi) ^ (-3 / 2 : ℝ) *
          (Real.exp (-(‖x‖ + x 0) / 2) *
            Real.exp (-((Real.sqrt t / 2 - ‖x‖ / (2 * Real.sqrt t)) ^ 2))) *
          (t * Real.sqrt t)⁻¹ := by
      rw [Real.exp_neg, div_eq_mul_inv]; ring
    have hrew2 : (4 * Real.pi) ^ (-3 / 2 : ℝ) *
        (Real.exp (-(‖x‖ + x 0) / 2) *
          Real.exp (-((Real.sqrt t / 2 - ‖x‖ / (2 * Real.sqrt t)) ^ 2))) *
        ((4 / ‖x‖) * (1 / (4 * Real.sqrt t) + ‖x‖ / (4 * t * Real.sqrt t))) = g t := by
      dsimp only [g, c0]; ring
    linarith
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    ContinuousOn.mul continuousOn_const
      (ContinuousOn.mul
        (Real.continuous_exp.continuousOn.comp
          (ContinuousOn.neg (ContinuousOn.pow (continuousOn_wakeSub ha) 2)) (mapsTo_univ _ _))
        (continuousOn_wakeSubDeriv ha))
  have hg_int : IntegrableOn g (Set.Ioc a b) volume :=
    (hg_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hg_nn : ∀ t ∈ Set.Ioc a b, 0 ≤ g t := by
    intro t ht
    have ht0 : 0 < t := lt_trans ha ht.1
    dsimp only [g]
    exact mul_nonneg hc0_nn (mul_nonneg (Real.exp_nonneg _) (by positivity))
  have hg_rew : (∫ t in a..b, g t) = c0 * ∫ t in a..b,
      Real.exp (-1 * (Real.sqrt t / 2 - ‖x‖ / (2 * Real.sqrt t)) ^ 2) *
        (1 / (4 * Real.sqrt t) + ‖x‖ / (4 * t * Real.sqrt t)) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext t; dsimp only [g]; simp only [neg_mul, one_mul]
  calc ∫⁻ t in A n, ENNReal.ofReal (shiftedHeatKernel t x)
      ≤ ∫⁻ t in Set.Ioc a b, ENNReal.ofReal (g t) :=
        setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall hpt)
    _ = ENNReal.ofReal (∫ t in Set.Ioc a b, g t) :=
        (ofReal_integral_eq_lintegral_ofReal hg_int
          (ae_restrict_of_forall_mem measurableSet_Ioc hg_nn)).symm
    _ = ENNReal.ofReal (c0 * ∫ t in a..b,
          Real.exp (-1 * (Real.sqrt t / 2 - ‖x‖ / (2 * Real.sqrt t)) ^ 2) *
            (1 / (4 * Real.sqrt t) + ‖x‖ / (4 * t * Real.sqrt t))) := by
        rw [← intervalIntegral.integral_of_le hab, hg_rew]
    _ ≤ ENNReal.ofReal (c0 * Real.sqrt (Real.pi / 1)) := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hc0_nn)
        exact integral_wakeSub_gaussian_le zero_lt_one hr ha hab
    _ = ENNReal.ofReal ((4 * Real.pi) ^ (-3 / 2 : ℝ) * (4 * Real.sqrt Real.pi)) *
          ENNReal.ofReal (oseenWakeKernel0 x) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [oseenWakeKernel0_of_ne_zero hx, div_one]
        dsimp only [c0]
        rw [div_eq_mul_inv]
        ring

/-- Simplified constant form of `lintegral_shiftedHeatKernel_le`, using
`(4 * Real.pi) ^ (-3 / 2 : ℝ) * (4 * Real.sqrt Real.pi) = (2 * Real.pi)⁻¹`. -/
lemma lintegral_shiftedHeatKernel_le_inv_two_pi {x : Euclid3} (hx : x ≠ 0) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (shiftedHeatKernel t x) ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹) * ENNReal.ofReal (oseenWakeKernel0 x) := by
  have hconst :
      (4 * Real.pi) ^ (-3 / 2 : ℝ) * (4 * Real.sqrt Real.pi) = (2 * Real.pi)⁻¹ := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have h4pi : 0 < 4 * Real.pi := by positivity
    have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 hpi).ne'
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [rpow_neg_three_halves_eq h4pi, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
    calc (4 * Real.pi * (2 * Real.sqrt Real.pi))⁻¹ * (4 * Real.sqrt Real.pi)
        = (2 * Real.pi)⁻¹ * ((4 * Real.sqrt Real.pi)⁻¹ * (4 * Real.sqrt Real.pi)) := by
          rw [show 4 * Real.pi * (2 * Real.sqrt Real.pi) =
            2 * Real.pi * (4 * Real.sqrt Real.pi) by ring, mul_inv_rev]
          ring
      _ = (2 * Real.pi)⁻¹ := by
          rw [inv_mul_cancel₀ (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hsqpi), mul_one]
  have h := lintegral_shiftedHeatKernel_le hx
  rwa [hconst] at h

private lemma abs_shiftedHeatKernelDeriv_le {j : Fin 3} {t : ℝ} (ht : 0 < t) (x : Euclid3) :
    |shiftedHeatKernelDeriv j t x| ≤
      (4 * Real.pi) ^ (-3 / 2 : ℝ) * Real.exp (-(‖x‖ + x 0) / 4) *
        (t ^ (-2 : ℝ) *
          Real.exp (-(1 / 2 : ℝ) * (Real.sqrt t / 2 - ‖x‖ / (2 * Real.sqrt t)) ^ 2)) := by
  set y : Euclid3 := x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hyj : |y j| ≤ ‖y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y j
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hst_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  set w : ℝ := ‖y‖ / (2 * Real.sqrt t)
  have hw_sq : w ^ 2 / 2 = ‖y‖ ^ 2 / (8 * t) := by
    dsimp only [w]
    field_simp [ht.ne', hst.ne']
    rw [hst_sq]; ring
  have hw_bound : w * Real.exp (-(‖y‖ ^ 2 / (8 * t))) ≤ 1 := by
    rw [← hw_sq]
    exact mul_exp_neg_half_sq_le_one w
  have hexp_split : Real.exp (-‖y‖ ^ 2 / (4 * t)) =
      Real.exp (-(‖y‖ ^ 2 / (8 * t))) * Real.exp (-(‖y‖ ^ 2 / (8 * t))) := by
    rw [← Real.exp_add]
    congr 1; ring
  have hexp_half : -(‖y‖ ^ 2 / (8 * t)) =
      -(‖x‖ + x 0) / 4 +
        -(1 / 2 : ℝ) * (Real.sqrt t / 2 - ‖x‖ / (2 * Real.sqrt t)) ^ 2 := by
    have h := shifted_norm_sq_div_eq ht x
    have h8 : ‖y‖ ^ 2 / (8 * t) = (1 / 2 : ℝ) * (‖y‖ ^ 2 / (4 * t)) := by ring
    rw [h8, h]
    ring
  have htpow : (Real.sqrt t)⁻¹ * t ^ (-3 / 2 : ℝ) = t ^ (-2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]
    norm_num
  have hcoord_le : |y j / (2 * t)| ≤ (Real.sqrt t)⁻¹ * w := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * t)]
    have h1 : |y j| / (2 * t) ≤ ‖y‖ / (2 * t) :=
      div_le_div_of_nonneg_right hyj (by positivity)
    have h2 : ‖y‖ / (2 * t) = (Real.sqrt t)⁻¹ * w := by
      dsimp only [w]
      field_simp [ht.ne', hst.ne']
      rw [hst_sq]
    linarith
  unfold shiftedHeatKernelDeriv shiftedHeatKernel
  rw [abs_mul, abs_neg, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.exp_nonneg _)), Real.mul_rpow (by positivity) ht.le, hexp_split]
  have hstep1 : |y j / (2 * t)| *
      ((4 * Real.pi) ^ (-3 / 2 : ℝ) * t ^ (-3 / 2 : ℝ) *
        (Real.exp (-(‖y‖ ^ 2 / (8 * t))) * Real.exp (-(‖y‖ ^ 2 / (8 * t))))) ≤
      (4 * Real.pi) ^ (-3 / 2 : ℝ) * ((Real.sqrt t)⁻¹ * t ^ (-3 / 2 : ℝ)) *
        (w * Real.exp (-(‖y‖ ^ 2 / (8 * t)))) * Real.exp (-(‖y‖ ^ 2 / (8 * t))) := by
    have hnn : 0 ≤ (4 * Real.pi) ^ (-3 / 2 : ℝ) * t ^ (-3 / 2 : ℝ) *
        (Real.exp (-(‖y‖ ^ 2 / (8 * t))) * Real.exp (-(‖y‖ ^ 2 / (8 * t)))) := by positivity
    calc |y j / (2 * t)| *
          ((4 * Real.pi) ^ (-3 / 2 : ℝ) * t ^ (-3 / 2 : ℝ) *
            (Real.exp (-(‖y‖ ^ 2 / (8 * t))) * Real.exp (-(‖y‖ ^ 2 / (8 * t)))))
        ≤ ((Real.sqrt t)⁻¹ * w) *
          ((4 * Real.pi) ^ (-3 / 2 : ℝ) * t ^ (-3 / 2 : ℝ) *
            (Real.exp (-(‖y‖ ^ 2 / (8 * t))) * Real.exp (-(‖y‖ ^ 2 / (8 * t))))) :=
          mul_le_mul_of_nonneg_right hcoord_le hnn
      _ = (4 * Real.pi) ^ (-3 / 2 : ℝ) * ((Real.sqrt t)⁻¹ * t ^ (-3 / 2 : ℝ)) *
          (w * Real.exp (-(‖y‖ ^ 2 / (8 * t)))) * Real.exp (-(‖y‖ ^ 2 / (8 * t))) := by ring
  refine hstep1.trans ?_
  rw [htpow]
  have hstep2 : (4 * Real.pi) ^ (-3 / 2 : ℝ) * t ^ (-2 : ℝ) *
      (w * Real.exp (-(‖y‖ ^ 2 / (8 * t)))) * Real.exp (-(‖y‖ ^ 2 / (8 * t))) ≤
      (4 * Real.pi) ^ (-3 / 2 : ℝ) * t ^ (-2 : ℝ) * 1 *
        Real.exp (-(‖y‖ ^ 2 / (8 * t))) := by
    gcongr
  refine hstep2.trans_eq ?_
  rw [mul_one, hexp_half, Real.exp_add]
  ring

private lemma measurable_ofReal_wakeDerivMaj (r : ℝ) :
    Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-2 : ℝ) *
      Real.exp (-(1 / 2 : ℝ) * (Real.sqrt t / 2 - r / (2 * Real.sqrt t)) ^ 2))) := by
  refine ((measurable_id.pow_const (-2 : ℝ)).mul ?_).ennreal_ofReal
  refine Real.continuous_exp.measurable.comp ?_
  refine measurable_const.mul ((Measurable.sub (Real.continuous_sqrt.measurable.div_const 2)
    (measurable_const.div (measurable_const.mul Real.continuous_sqrt.measurable))).pow_const 2)

private lemma lintegral_small_time_deriv_le {r : ℝ} (hr : 0 < r) :
    ∫⁻ t in Set.Ioc (0 : ℝ) (r / 2),
      ENNReal.ofReal (t ^ (-2 : ℝ) *
        Real.exp (-(1 / 2 : ℝ) * (Real.sqrt t / 2 - r / (2 * Real.sqrt t)) ^ 2)) ≤
      ENNReal.ofReal (32 * r ^ (-2 : ℝ)) := by
  let f : ℝ → ℝ := fun t ↦
    t ^ (-2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (Real.sqrt t / 2 - r / (2 * Real.sqrt t)) ^ 2)
  have hf_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal (f t)) :=
    measurable_ofReal_wakeDerivMaj r
  let A : ℕ → Set ℝ := fun n ↦ Set.Ioc (r / (2 * ((n : ℝ) + 2))) (r / 2)
  have hAm : ∀ n, MeasurableSet (A n) := fun _ ↦ measurableSet_Ioc
  have hmono : Monotone A := by
    intro m n hmn t ht
    have hcast : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    have hdiv : r / (2 * ((n : ℝ) + 2)) ≤ r / (2 * ((m : ℝ) + 2)) :=
      div_le_div_of_nonneg_left hr.le (by positivity) (by linarith)
    exact ⟨lt_of_le_of_lt hdiv ht.1, ht.2⟩
  have hunion : Set.Ioc (0 : ℝ) (r / 2) = ⋃ n : ℕ, A n := by
    ext t
    simp only [Set.mem_Ioc, Set.mem_iUnion, A]
    constructor
    · rintro ⟨ht0, htr⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (r / (2 * t))
      refine ⟨n, ?_, htr⟩
      rw [div_lt_iff₀ (by positivity)]
      have h1 : r / (2 * t) < (n : ℝ) + 2 := by linarith
      have h2 : r < ((n : ℝ) + 2) * (2 * t) := (div_lt_iff₀ (by positivity)).1 h1
      linarith
    · rintro ⟨n, h1, h2⟩
      exact ⟨lt_trans (by positivity) h1, h2⟩
  refine lintegral_set_of_exhaustion measurableSet_Ioc hf_meas hAm hmono hunion fun n ↦ ?_
  set a : ℝ := r / (2 * ((n : ℝ) + 2))
  set b : ℝ := r / 2
  have ha : 0 < a := by positivity
  have hab : a ≤ b := by
    have h1 : (2 : ℝ) ≤ 2 * ((n : ℝ) + 2) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact div_le_div_of_nonneg_left hr.le (by positivity) h1
  let F : ℝ → ℝ := fun t ↦ (32 / r ^ 2) * Real.exp (-(r ^ 2 / (32 * t)))
  let F' : ℝ → ℝ := fun t ↦ t ^ (-2 : ℝ) * Real.exp (-(r ^ 2 / (32 * t)))
  have hF_deriv : ∀ t ∈ Set.uIcc a b, HasDerivAt F (F' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    have h1 : HasDerivAt (fun s : ℝ ↦ (32 * s)⁻¹) (-(32 * 1) / (32 * t) ^ 2) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 32 * s) (32 * 1) t :=
        (hasDerivAt_id t).const_mul 32
      exact hlin.inv (mul_ne_zero (by norm_num) ht0.ne')
    have h2 : HasDerivAt (fun s : ℝ ↦ -(r ^ 2 / (32 * s)))
        (-(r ^ 2 * (-(32 * 1) / (32 * t) ^ 2))) t := by
      have h2' := (h1.const_mul (r ^ 2)).neg
      convert h2' using 1
      funext s; simp only [Pi.neg_apply, div_eq_mul_inv]
    have h3 : HasDerivAt F
        ((32 / r ^ 2) *
          (Real.exp (-(r ^ 2 / (32 * t))) * (-(r ^ 2 * (-(32 * 1) / (32 * t) ^ 2))))) t :=
      (h2.exp).const_mul (32 / r ^ 2)
    convert h3 using 1
    dsimp only [F']
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
    field_simp [hr.ne', ht0.ne']
  have hpt : ∀ t ∈ Set.Ioc a b, ENNReal.ofReal (f t) ≤ ENNReal.ofReal (F' t) := by
    intro t ht
    have ht0 : 0 < t := lt_trans ha ht.1
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
    have hst_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [f, F']
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg ht0.le _)
    have ht_le : t ≤ r / 2 := ht.2
    have hle : Real.sqrt t / 2 ≤ r / (4 * Real.sqrt t) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have h2t : 2 * t ≤ r := by linarith
      nlinarith [hst_sq]
    have hhalf : r / (2 * Real.sqrt t) = r / (4 * Real.sqrt t) + r / (4 * Real.sqrt t) := by
      field_simp [hst.ne']; ring
    have hsub : r / (4 * Real.sqrt t) ≤ r / (2 * Real.sqrt t) - Real.sqrt t / 2 := by
      linarith [hhalf, hle]
    have hsq : (r / (4 * Real.sqrt t)) ^ 2 ≤ (Real.sqrt t / 2 - r / (2 * Real.sqrt t)) ^ 2 := by
      have hnonneg : 0 ≤ r / (4 * Real.sqrt t) := by positivity
      have hneg : (Real.sqrt t / 2 - r / (2 * Real.sqrt t)) ^ 2 =
          (r / (2 * Real.sqrt t) - Real.sqrt t / 2) ^ 2 := by ring
      rw [hneg]
      nlinarith
    have hval : (1 / 2 : ℝ) * (r / (4 * Real.sqrt t)) ^ 2 = r ^ 2 / (32 * t) := by
      field_simp [ht0.ne', hst.ne']
      rw [hst_sq]; ring
    linarith
  have hF'_cont : ContinuousOn F' (Set.Icc a b) := by
    refine ContinuousOn.mul ?_ ?_
    · refine continuousOn_id.rpow_const fun s hs ↦ Or.inl (lt_of_lt_of_le ha hs.1).ne'
    · refine Real.continuous_exp.continuousOn.comp ?_ (mapsTo_univ _ _)
      refine ContinuousOn.neg
        (continuousOn_const.div (continuousOn_const.mul continuousOn_id) ?_)
      intro s hs
      exact mul_ne_zero (by norm_num) (lt_of_lt_of_le ha hs.1).ne'
  have hF'_int : IntegrableOn F' (Set.Ioc a b) volume :=
    (hF'_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hF'_nn : ∀ t ∈ Set.Ioc a b, 0 ≤ F' t := fun t ht ↦
    mul_nonneg (Real.rpow_nonneg (lt_trans ha ht.1).le _) (Real.exp_nonneg _)
  calc ∫⁻ t in A n, ENNReal.ofReal (f t)
      ≤ ∫⁻ t in Set.Ioc a b, ENNReal.ofReal (F' t) :=
        setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall hpt)
    _ = ENNReal.ofReal (∫ t in Set.Ioc a b, F' t) :=
        (ofReal_integral_eq_lintegral_ofReal hF'_int
          (ae_restrict_of_forall_mem measurableSet_Ioc hF'_nn)).symm
    _ = ENNReal.ofReal (F b - F a) := by
        rw [← intervalIntegral.integral_of_le hab,
          intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
            (hF'_cont.intervalIntegrable_of_Icc hab)]
    _ ≤ ENNReal.ofReal (32 * r ^ (-2 : ℝ)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hFb : F b ≤ 32 / r ^ 2 := by
          dsimp only [F]
          have hexp : Real.exp (-(r ^ 2 / (32 * b))) ≤ 1 :=
            Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
          have h1 : (32 / r ^ 2) * Real.exp (-(r ^ 2 / (32 * b))) ≤ (32 / r ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
          linarith
        have hFa : 0 ≤ F a := by dsimp only [F]; positivity
        have hrpow : 32 / r ^ 2 = 32 * r ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le,
            Real.rpow_natCast, div_eq_mul_inv]
        linarith

private lemma lintegral_large_time_deriv_le {r : ℝ} (hr : 0 < r) :
    ∫⁻ t in Set.Ioi (r / 2),
      ENNReal.ofReal (t ^ (-2 : ℝ) *
        Real.exp (-(1 / 2 : ℝ) * (Real.sqrt t / 2 - r / (2 * Real.sqrt t)) ^ 2)) ≤
      ENNReal.ofReal (8 * Real.sqrt Real.pi * r ^ (-3 / 2 : ℝ)) := by
  let f : ℝ → ℝ := fun t ↦
    t ^ (-2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (Real.sqrt t / 2 - r / (2 * Real.sqrt t)) ^ 2)
  have hf_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal (f t)) :=
    measurable_ofReal_wakeDerivMaj r
  let B : ℕ → Set ℝ := fun n ↦ Set.Ioc (r / 2) (r / 2 + (n : ℝ) + 1)
  have hBm : ∀ n, MeasurableSet (B n) := fun _ ↦ measurableSet_Ioc
  have hmono : Monotone B := by
    intro m n hmn t ht
    have hcast : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    exact ⟨ht.1, by linarith [ht.2]⟩
  have hunion : Set.Ioi (r / 2) = ⋃ n : ℕ, B n := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_iUnion, B, Set.mem_Ioc]
    constructor
    · intro ht
      obtain ⟨n, hn⟩ := exists_nat_gt (t - r / 2)
      exact ⟨n, ht, by linarith⟩
    · rintro ⟨n, h1, _⟩; exact h1
  refine lintegral_set_of_exhaustion measurableSet_Ioi hf_meas hBm hmono hunion fun n ↦ ?_
  set a : ℝ := r / 2
  set b : ℝ := r / 2 + (n : ℝ) + 1
  have ha : 0 < a := by positivity
  have hab : a ≤ b := by linarith [Nat.cast_nonneg (α := ℝ) n]
  let c1 : ℝ := 4 * Real.sqrt 2 * r ^ (-3 / 2 : ℝ)
  have hc1_nn : 0 ≤ c1 := by positivity
  let g : ℝ → ℝ := fun t ↦
    c1 * (Real.exp (-(1 / 2 : ℝ) * (Real.sqrt t / 2 - r / (2 * Real.sqrt t)) ^ 2) *
      (1 / (4 * Real.sqrt t) + r / (4 * t * Real.sqrt t)))
  have hpt : ∀ t ∈ Set.Ioc a b, ENNReal.ofReal (f t) ≤ ENNReal.ofReal (g t) := by
    intro t ht
    have ht0 : 0 < t := lt_trans ha ht.1
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
    have hsr : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [f, g, c1]
    have hpow : t ^ (-2 : ℝ) ≤ 4 * Real.sqrt 2 * r ^ (-3 / 2 : ℝ) *
        (1 / (4 * Real.sqrt t) + r / (4 * t * Real.sqrt t)) := by
      have ht2 : t ^ (-2 : ℝ) = (Real.sqrt t)⁻¹ * (t * Real.sqrt t)⁻¹ := by
        rw [← rpow_neg_three_halves_eq ht0, Real.sqrt_eq_rpow, ← Real.rpow_neg ht0.le,
          ← Real.rpow_add ht0]
        norm_num
      have hst_ge : Real.sqrt r / Real.sqrt 2 ≤ Real.sqrt t := by
        rw [← Real.sqrt_div hr.le]
        exact Real.sqrt_le_sqrt ht.1.le
      have hinv_le : (Real.sqrt t)⁻¹ ≤ Real.sqrt 2 / Real.sqrt r := by
        have hpos : 0 < Real.sqrt r / Real.sqrt 2 := by positivity
        have h1 := inv_anti₀ hpos hst_ge
        rwa [inv_div] at h1
      have h32 : (t * Real.sqrt t)⁻¹ ≤
          (4 / r) * (1 / (4 * Real.sqrt t) + r / (4 * t * Real.sqrt t)) := by
        have h4 : (t * Real.sqrt t)⁻¹ = (4 / r) * (r / (4 * t * Real.sqrt t)) := by
          field_simp [hr.ne', ht0.ne', hst.ne']
        rw [h4]
        exact mul_le_mul_of_nonneg_left
          (by linarith [show 0 ≤ 1 / (4 * Real.sqrt t) by positivity]) (by positivity)
      have hprod := mul_le_mul hinv_le h32 (by positivity) (by positivity)
      have hcoeff : (Real.sqrt 2 / Real.sqrt r) * (4 / r) =
          4 * Real.sqrt 2 * r ^ (-3 / 2 : ℝ) := by
        rw [rpow_neg_three_halves_eq hr]
        field_simp [hr.ne', hsr.ne']
      rw [ht2]
      calc (Real.sqrt t)⁻¹ * (t * Real.sqrt t)⁻¹
          ≤ (Real.sqrt 2 / Real.sqrt r) *
              ((4 / r) * (1 / (4 * Real.sqrt t) + r / (4 * t * Real.sqrt t))) := hprod
        _ = 4 * Real.sqrt 2 * r ^ (-3 / 2 : ℝ) *
              (1 / (4 * Real.sqrt t) + r / (4 * t * Real.sqrt t)) := by rw [← mul_assoc, hcoeff]
    have hmul := mul_le_mul_of_nonneg_right hpow
      (Real.exp_nonneg (-(1 / 2 : ℝ) * (Real.sqrt t / 2 - r / (2 * Real.sqrt t)) ^ 2))
    linarith
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    ContinuousOn.mul continuousOn_const
      (ContinuousOn.mul
        (Real.continuous_exp.continuousOn.comp
          (continuousOn_const.mul (ContinuousOn.pow (continuousOn_wakeSub ha) 2))
          (mapsTo_univ _ _))
        (continuousOn_wakeSubDeriv ha))
  have hg_int : IntegrableOn g (Set.Ioc a b) volume :=
    (hg_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hg_nn : ∀ t ∈ Set.Ioc a b, 0 ≤ g t := fun t ht ↦ by
    have ht0 : 0 < t := lt_trans ha ht.1
    dsimp only [g]
    exact mul_nonneg hc1_nn (mul_nonneg (Real.exp_nonneg _) (by positivity))
  calc ∫⁻ t in B n, ENNReal.ofReal (f t)
      ≤ ∫⁻ t in Set.Ioc a b, ENNReal.ofReal (g t) :=
        setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall hpt)
    _ = ENNReal.ofReal (∫ t in Set.Ioc a b, g t) :=
        (ofReal_integral_eq_lintegral_ofReal hg_int
          (ae_restrict_of_forall_mem measurableSet_Ioc hg_nn)).symm
    _ = ENNReal.ofReal (c1 * ∫ t in a..b,
          Real.exp (-(1 / 2 : ℝ) * (Real.sqrt t / 2 - r / (2 * Real.sqrt t)) ^ 2) *
            (1 / (4 * Real.sqrt t) + r / (4 * t * Real.sqrt t))) := by
        rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul]
    _ ≤ ENNReal.ofReal (c1 * Real.sqrt (Real.pi / (1 / 2 : ℝ))) := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hc1_nn)
        exact integral_wakeSub_gaussian_le (by norm_num) hr ha hab
    _ = ENNReal.ofReal (8 * Real.sqrt Real.pi * r ^ (-3 / 2 : ℝ)) := by
        congr 1
        dsimp only [c1]
        rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        calc 4 * Real.sqrt 2 * r ^ (-3 / 2 : ℝ) * (Real.sqrt 2 * Real.sqrt Real.pi)
            = 4 * (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt Real.pi * r ^ (-3 / 2 : ℝ) := by ring
          _ = 8 * Real.sqrt Real.pi * r ^ (-3 / 2 : ℝ) := by rw [hsq2]; ring

/-- Time integral bound of $|\partial_{x_j} H_t(x)|$ by `oseenWakeKernel1`. -/
lemma lintegral_abs_shiftedHeatKernelDeriv_le (j : Fin 3) {x : Euclid3} (hx : x ≠ 0) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal |shiftedHeatKernelDeriv j t x| ≤
      ENNReal.ofReal ((4 * Real.pi) ^ (-3 / 2 : ℝ) * max 32 (8 * Real.sqrt Real.pi)) *
        ENNReal.ofReal (oseenWakeKernel1 x) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  let K : ℝ := (4 * Real.pi) ^ (-3 / 2 : ℝ) * Real.exp (-(‖x‖ + x 0) / 4)
  have hK_nn : 0 ≤ K := by positivity
  let f : ℝ → ℝ := fun t ↦
    t ^ (-2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (Real.sqrt t / 2 - ‖x‖ / (2 * Real.sqrt t)) ^ 2)
  have hf_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal (f t)) :=
    measurable_ofReal_wakeDerivMaj ‖x‖
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal |shiftedHeatKernelDeriv j t x| ≤
        ENNReal.ofReal K * ENNReal.ofReal (f t) := by
    intro t ht
    rw [← ENNReal.ofReal_mul hK_nn]
    exact ENNReal.ofReal_le_ofReal (abs_shiftedHeatKernelDeriv_le ht x)
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 (‖x‖ / 2) ∪ Set.Ioi (‖x‖ / 2) :=
    (Set.Ioc_union_Ioi_eq_Ioi (by positivity)).symm
  calc ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal |shiftedHeatKernelDeriv j t x|
      ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal K * ENNReal.ofReal (f t) :=
        setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall hpt)
    _ = ENNReal.ofReal K * ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (f t) :=
        lintegral_const_mul _ hf_meas
    _ = ENNReal.ofReal K *
          ((∫⁻ t in Set.Ioc 0 (‖x‖ / 2), ENNReal.ofReal (f t)) +
            ∫⁻ t in Set.Ioi (‖x‖ / 2), ENNReal.ofReal (f t)) := by
        rw [hunion, lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
    _ ≤ ENNReal.ofReal K *
          (ENNReal.ofReal (32 * ‖x‖ ^ (-2 : ℝ)) +
            ENNReal.ofReal (8 * Real.sqrt Real.pi * ‖x‖ ^ (-3 / 2 : ℝ))) := by
        gcongr
        · exact lintegral_small_time_deriv_le hr
        · exact lintegral_large_time_deriv_le hr
    _ ≤ ENNReal.ofReal ((4 * Real.pi) ^ (-3 / 2 : ℝ) * max 32 (8 * Real.sqrt Real.pi)) *
          ENNReal.ofReal (oseenWakeKernel1 x) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hK_nn,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [oseenWakeKernel1_of_ne_zero hx]
        dsimp only [K]
        set M : ℝ := max 32 (8 * Real.sqrt Real.pi)
        have h1 : 32 * ‖x‖ ^ (-2 : ℝ) ≤ M * ‖x‖ ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        have h2 : 8 * Real.sqrt Real.pi * ‖x‖ ^ (-3 / 2 : ℝ) ≤
            M * ‖x‖ ^ (-3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        have hsum : 32 * ‖x‖ ^ (-2 : ℝ) + 8 * Real.sqrt Real.pi * ‖x‖ ^ (-3 / 2 : ℝ) ≤
            M * (‖x‖ ^ (-2 : ℝ) + ‖x‖ ^ (-3 / 2 : ℝ)) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hsum (by positivity :
          0 ≤ (4 * Real.pi) ^ (-3 / 2 : ℝ) * Real.exp (-(‖x‖ + x 0) / 4))
        linarith

end TimeIntegralBounds

section ShiftedHeatFourier

private lemma integrable_exp_neg_mul_norm_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : Euclid3 ↦ Real.exp (-a * ‖x‖ ^ 2)) volume := by
  have hc : Integrable (fun x : Euclid3 ↦
      Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * (⟪(0 : Euclid3), x⟫ : ℂ))) volume :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
      (b := (a : ℂ)) (by simpa using ha) 0 0
  refine hc.norm.congr (Eventually.of_forall fun x ↦ ?_)
  simp only [zero_mul, add_zero, Complex.norm_exp]
  congr 1
  norm_cast

/-- $L^1(\mathbb{R}^3)$ integrability of `shiftedHeatKernel t` for $t > 0$. -/
lemma integrable_shiftedHeatKernel {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : Euclid3 ↦ (shiftedHeatKernel t x : ℂ)) volume := by
  set e0 : Euclid3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hbase : Integrable (fun u : Euclid3 ↦ Real.exp (-(1 / (4 * t)) * ‖u‖ ^ 2)) volume :=
    integrable_exp_neg_mul_norm_sq (by positivity)
  have hshift : Integrable (fun x : Euclid3 ↦
      Real.exp (-(1 / (4 * t)) * ‖x + t • e0‖ ^ 2)) volume :=
    hbase.comp_add_right (t • e0)
  have hreal : Integrable (fun x : Euclid3 ↦ shiftedHeatKernel t x) volume := by
    refine (hshift.const_mul ((4 * Real.pi * t) ^ (-3 / 2 : ℝ))).congr
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [e0]
    unfold shiftedHeatKernel
    congr 2; ring
  exact Complex.ofRealCLM.integrable_comp hreal

/-- Fourier transform of the shifted 3D heat kernel:
$\widehat{H_t}(\xi) = \exp(-t (4\pi^2 \|\xi\|^2 - 2\pi i \xi_0))$. -/
lemma fourier_shiftedHeatKernel {t : ℝ} (ht : 0 < t) (ξ : Euclid3) :
    𝓕 (fun x : Euclid3 ↦ (shiftedHeatKernel t x : ℂ)) ξ =
      Complex.exp (-(t : ℂ) * stationaryOseenDisp3D 1 ξ) := by
  set e0 : Euclid3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  rw [Real.fourier_eq']
  have hshift := MeasureTheory.integral_add_right_eq_self
    (μ := (volume : Measure Euclid3))
    (fun x : Euclid3 ↦ Complex.exp ((↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I)) •
      (shiftedHeatKernel t x : ℂ)) (-(t • e0))
  rw [← hshift]
  have hinner_e0 : ⟪e0, ξ⟫ = ξ 0 := by simp [e0, EuclideanSpace.inner_single_left]
  have hrew : (fun u : Euclid3 ↦
      Complex.exp ((↑(-2 * Real.pi * ⟪u + -(t • e0), ξ⟫) * Complex.I)) •
        (shiftedHeatKernel t (u + -(t • e0)) : ℂ)) =
      fun u : Euclid3 ↦
        (((4 * Real.pi * t) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp ((2 * Real.pi * t * ξ 0 : ℝ) * Complex.I) *
          Complex.exp (-((1 / (4 * t) : ℝ) : ℂ) * (‖u‖ : ℂ) ^ 2 +
            (-(2 * Real.pi * Complex.I)) * (⟪ξ, u⟫ : ℂ)) := by
    ext u
    have hcancel :
        u + -(t • e0) + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = u := by
      dsimp only [e0]; abel
    have hinn : ⟪u + -(t • e0), ξ⟫ = ⟪ξ, u⟫ - t * ξ 0 := by
      rw [inner_add_left, inner_neg_left, inner_smul_left, real_inner_comm u ξ, hinner_e0]
      simp [sub_eq_add_neg]
    simp only [shiftedHeatKernel, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp]
    rw [hcancel, hinn, mul_left_comm (Complex.exp _), ← Complex.exp_add,
      mul_assoc ((((4 * Real.pi * t) ^ (-3 / 2 : ℝ) : ℝ) : ℂ)), ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hrew, integral_const_mul]
  have hb : 0 < (((1 / (4 * t) : ℝ) : ℂ)).re := by
    simpa using (by positivity : 0 < 1 / (4 * t))
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace hb
    (-(2 * Real.pi * Complex.I)) ξ]
  simp only [Fintype.card_fin]
  have hpi : ((Real.pi : ℂ) / ((1 / (4 * t) : ℝ) : ℂ)) = ((4 * Real.pi * t : ℝ) : ℂ) := by
    push_cast; field_simp [ht.ne']
  rw [hpi]
  have hpow_cancel : (((4 * Real.pi * t) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) *
      (((4 * Real.pi * t : ℝ) : ℂ) ^ ((3 : ℕ) / 2 : ℂ)) = 1 := by
    rw [show ((3 : ℕ) / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 4 * Real.pi * t),
      ← Complex.ofReal_mul, ← Real.rpow_add (by positivity : 0 < 4 * Real.pi * t)]
    norm_num
  rw [show (((4 * Real.pi * t) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) *
      Complex.exp ((2 * Real.pi * t * ξ 0 : ℝ) * Complex.I) *
      ((((4 * Real.pi * t : ℝ) : ℂ) ^ ((3 : ℕ) / 2 : ℂ)) *
        Complex.exp ((-(2 * Real.pi * Complex.I)) ^ 2 * (‖ξ‖ : ℂ) ^ 2 /
          (4 * ((1 / (4 * t) : ℝ) : ℂ)))) =
      ((((4 * Real.pi * t) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) *
        (((4 * Real.pi * t : ℝ) : ℂ) ^ ((3 : ℕ) / 2 : ℂ))) *
      (Complex.exp ((2 * Real.pi * t * ξ 0 : ℝ) * Complex.I) *
        Complex.exp ((-(2 * Real.pi * Complex.I)) ^ 2 * (‖ξ‖ : ℂ) ^ 2 /
          (4 * ((1 / (4 * t) : ℝ) : ℂ)))) by ring]
  rw [hpow_cancel, one_mul, ← Complex.exp_add]
  congr 1
  rw [stationaryOseenDisp3D_def]
  have h4t : (4 : ℂ) * ((1 / (4 * t) : ℝ) : ℂ) = ((t : ℂ))⁻¹ := by
    push_cast; field_simp [ht.ne']
  rw [h4t, div_inv_eq_mul]
  push_cast
  linear_combination (4 * (Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 * (t : ℂ)) * Complex.I_sq

private lemma hasFDerivAt_shiftedHeatKernel {t : ℝ} (ht : 0 < t) (x : Euclid3) :
    HasFDerivAt (fun z : Euclid3 ↦ (shiftedHeatKernel t z : ℂ))
      (((-((2 * t : ℝ)⁻¹ : ℂ) * (shiftedHeatKernel t x : ℂ))) •
        (Complex.ofRealCLM.comp
          (innerSL ℝ (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))))) x := by
  set e0 : Euclid3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hadd :
      HasFDerivAt (fun z : Euclid3 ↦ z + t • e0) (ContinuousLinearMap.id ℝ Euclid3) x :=
    (hasFDerivAt_id x).add_const (t • e0)
  have hnsq : HasFDerivAt (fun z : Euclid3 ↦ ‖z + t • e0‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (x + t • e0)) x := by
    have h1 := hadd.inner ℝ hadd
    have hfun : (fun z : Euclid3 ↦ ⟪z + t • e0, z + t • e0⟫) =
        fun z : Euclid3 ↦ ‖z + t • e0‖ ^ 2 :=
      funext fun z ↦ real_inner_self_eq_norm_sq _
    rw [hfun] at h1
    refine h1.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply,
      smul_apply, smul_eq_mul]
    rw [real_inner_comm v (x + t • e0)]
    ring
  have harg : HasFDerivAt (fun z : Euclid3 ↦ -‖z + t • e0‖ ^ 2 / (4 * t))
      ((-((2 * t : ℝ)⁻¹)) • innerSL ℝ (x + t • e0)) x := by
    have h1 := (hnsq.neg).mul_const (4 * t)⁻¹
    dsimp only [Pi.neg_apply] at h1
    have hfun : (fun z : Euclid3 ↦ -‖z + t • e0‖ ^ 2 * (4 * t)⁻¹) =
        fun z : Euclid3 ↦ -‖z + t • e0‖ ^ 2 / (4 * t) :=
      funext fun z ↦ (div_eq_mul_inv _ _).symm
    rw [hfun] at h1
    refine h1.congr_fderiv ?_
    ext v
    simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [ht.ne']; ring
  have hexp : HasFDerivAt (fun z : Euclid3 ↦ Real.exp (-‖z + t • e0‖ ^ 2 / (4 * t)))
      (Real.exp (-‖x + t • e0‖ ^ 2 / (4 * t)) •
        ((-((2 * t : ℝ)⁻¹)) • innerSL ℝ (x + t • e0))) x :=
    harg.exp
  have hreal : HasFDerivAt (fun z : Euclid3 ↦ shiftedHeatKernel t z)
      (((4 * Real.pi * t) ^ (-3 / 2 : ℝ)) •
        (Real.exp (-‖x + t • e0‖ ^ 2 / (4 * t)) •
          ((-((2 * t : ℝ)⁻¹)) • innerSL ℝ (x + t • e0)))) x :=
    hexp.const_mul ((4 * Real.pi * t) ^ (-3 / 2 : ℝ))
  have hc := Complex.ofRealCLM.hasFDerivAt.comp x hreal
  have hderiv_eq : Complex.ofRealCLM.comp
      (((4 * Real.pi * t) ^ (-3 / 2 : ℝ)) •
        (Real.exp (-‖x + t • e0‖ ^ 2 / (4 * t)) •
          ((-((2 * t : ℝ)⁻¹)) • innerSL ℝ (x + t • e0)))) =
      (((-((2 * t : ℝ)⁻¹ : ℂ) * (shiftedHeatKernel t x : ℂ))) •
        (Complex.ofRealCLM.comp (innerSL ℝ (x + t • e0)))) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, Complex.ofRealCLM_apply,
      smul_eq_mul, innerSL_apply_apply, shiftedHeatKernel, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_inv]
    ring
  rw [hderiv_eq] at hc
  exact hc

private lemma fderiv_shiftedHeatKernel_apply {t : ℝ} (ht : 0 < t) (x : Euclid3) (j : Fin 3) :
    fderiv ℝ (fun z : Euclid3 ↦ (shiftedHeatKernel t z : ℂ)) x
        (EuclideanSpace.single j (1 : ℝ)) =
      (shiftedHeatKernelDeriv j t x : ℂ) := by
  rw [(hasFDerivAt_shiftedHeatKernel ht x).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    innerSL_apply_apply, smul_eq_mul, EuclideanSpace.inner_single_right, one_mul,
    conj_trivial, shiftedHeatKernelDeriv, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_div]
  ring

private lemma integrable_fderiv_shiftedHeatKernel {t : ℝ} (ht : 0 < t) :
    Integrable (fderiv ℝ (fun z : Euclid3 ↦ (shiftedHeatKernel t z : ℂ))) volume := by
  set e0 : Euclid3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hbase : Integrable (fun u : Euclid3 ↦ Real.exp (-(1 / (8 * t)) * ‖u‖ ^ 2)) volume :=
    integrable_exp_neg_mul_norm_sq (by positivity)
  have hshift : Integrable (fun x : Euclid3 ↦
      Real.exp (-(1 / (8 * t)) * ‖x + t • e0‖ ^ 2)) volume :=
    hbase.comp_add_right (t • e0)
  let C : ℝ := (4 * Real.pi * t) ^ (-3 / 2 : ℝ) * (Real.sqrt t)⁻¹
  have hdom : Integrable (fun x : Euclid3 ↦
      C * Real.exp (-(1 / (8 * t)) * ‖x + t • e0‖ ^ 2)) volume :=
    hshift.const_mul C
  have hcont : Continuous (fderiv ℝ (fun z : Euclid3 ↦ (shiftedHeatKernel t z : ℂ))) := by
    have heq : fderiv ℝ (fun z : Euclid3 ↦ (shiftedHeatKernel t z : ℂ)) =
        fun x ↦ ((-((2 * t : ℝ)⁻¹ : ℂ) * (shiftedHeatKernel t x : ℂ))) •
          (Complex.ofRealCLM.comp (innerSL ℝ (x + t • e0))) :=
      funext fun x ↦ (hasFDerivAt_shiftedHeatKernel ht x).fderiv
    rw [heq]
    have hcontH : Continuous (fun x : Euclid3 ↦ (shiftedHeatKernel t x : ℂ)) :=
      Complex.continuous_ofReal.comp
        (continuous_const.mul (Real.continuous_exp.comp
          ((((continuous_id.add continuous_const).norm).pow 2).neg.div_const (4 * t))))
    have hcontL : Continuous (fun x : Euclid3 ↦
        Complex.ofRealCLM.comp (innerSL ℝ (x + t • e0))) :=
      (ContinuousLinearMap.compL ℝ Euclid3 ℝ ℂ Complex.ofRealCLM).continuous.comp
        ((innerSL ℝ).continuous.comp (continuous_id.add continuous_const))
    exact (continuous_const.mul hcontH).smul hcontL
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [(hasFDerivAt_shiftedHeatKernel ht x).fderiv]
  have hnorm_inner :
      ‖Complex.ofRealCLM.comp (innerSL ℝ (x + t • e0))‖ ≤ ‖x + t • e0‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      Complex.norm_real, innerSL_apply_apply]
    exact abs_real_inner_le_norm (x + t • e0) v
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hst_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  set w : ℝ := ‖x + t • e0‖ / (2 * Real.sqrt t)
  have hw_sq : w ^ 2 / 2 = ‖x + t • e0‖ ^ 2 / (8 * t) := by
    dsimp only [w]; field_simp [ht.ne', hst.ne']; rw [hst_sq]; ring
  have hw_le : w * Real.exp (-(‖x + t • e0‖ ^ 2 / (8 * t))) ≤ 1 := by
    rw [← hw_sq]; exact mul_exp_neg_half_sq_le_one w
  have hexp_split : Real.exp (-‖x + t • e0‖ ^ 2 / (4 * t)) =
      Real.exp (-(‖x + t • e0‖ ^ 2 / (8 * t))) *
        Real.exp (-(‖x + t • e0‖ ^ 2 / (8 * t))) := by
    rw [← Real.exp_add]; congr 1; ring
  have hHnn : 0 ≤ shiftedHeatKernel t x := shiftedHeatKernel_nonneg ht x
  calc ‖((-((2 * t : ℝ)⁻¹ : ℂ) * (shiftedHeatKernel t x : ℂ))) •
          (Complex.ofRealCLM.comp (innerSL ℝ (x + t • e0)))‖
      = ‖(-((2 * t : ℝ)⁻¹ : ℂ) * (shiftedHeatKernel t x : ℂ))‖ *
          ‖Complex.ofRealCLM.comp (innerSL ℝ (x + t • e0))‖ := norm_smul _ _
    _ ≤ ((2 * t)⁻¹ * shiftedHeatKernel t x) * ‖x + t • e0‖ := by
        refine mul_le_mul ?_ hnorm_inner (norm_nonneg _) (mul_nonneg (by positivity) hHnn)
        rw [norm_mul, norm_neg, norm_inv, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * t),
          abs_of_nonneg hHnn]
    _ = C * (w * Real.exp (-(‖x + t • e0‖ ^ 2 / (8 * t)))) *
          Real.exp (-(1 / (8 * t)) * ‖x + t • e0‖ ^ 2) := by
        unfold shiftedHeatKernel
        rw [hexp_split]
        dsimp only [C, w]
        rw [show -(1 / (8 * t)) * ‖x + t • e0‖ ^ 2 =
            -(‖x + t • e0‖ ^ 2 / (8 * t)) by ring]
        field_simp [ht.ne', hst.ne']
        rw [hst_sq]; ring
    _ ≤ C * 1 * Real.exp (-(1 / (8 * t)) * ‖x + t • e0‖ ^ 2) := by gcongr
    _ = C * Real.exp (-(1 / (8 * t)) * ‖x + t • e0‖ ^ 2) := by ring

/-- $L^1(\mathbb{R}^3)$ integrability of `shiftedHeatKernelDeriv j t` for $t > 0$. -/
lemma integrable_shiftedHeatKernelDeriv {t : ℝ} (ht : 0 < t) (j : Fin 3) :
    Integrable (fun x : Euclid3 ↦ (shiftedHeatKernelDeriv j t x : ℂ)) volume := by
  have hev :=
    (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j (1 : ℝ))).integrable_comp
      (integrable_fderiv_shiftedHeatKernel ht)
  exact hev.congr (Eventually.of_forall fun x ↦ fderiv_shiftedHeatKernel_apply ht x j)

/-- Fourier transform of $\partial_{x_j} H_t$:
$\widehat{\partial_{x_j} H_t}(\xi) = 2\pi i \xi_j \exp(-t (4\pi^2 \|\xi\|^2 - 2\pi i \xi_0))$. -/
lemma fourier_shiftedHeatKernelDeriv {t : ℝ} (ht : 0 < t) (j : Fin 3) (ξ : Euclid3) :
    𝓕 (fun x : Euclid3 ↦ (shiftedHeatKernelDeriv j t x : ℂ)) ξ =
      (2 * Real.pi * Complex.I * (ξ j : ℂ)) *
        Complex.exp (-(t : ℂ) * stationaryOseenDisp3D 1 ξ) := by
  have hdiff : Differentiable ℝ (fun z : Euclid3 ↦ (shiftedHeatKernel t z : ℂ)) :=
    fun z ↦ (hasFDerivAt_shiftedHeatKernel ht z).differentiableAt
  have hff := Real.fourier_fderiv (integrable_shiftedHeatKernel ht) hdiff
    (integrable_fderiv_shiftedHeatKernel ht)
  have hclm := Real.fourierIntegral_continuousLinearMap_apply'
    (L := innerSL ℝ) (a := EuclideanSpace.single j (1 : ℝ)) (w := ξ)
    (integrable_fderiv_shiftedHeatKernel ht)
  have heval : 𝓕 (fun z : Euclid3 ↦ (shiftedHeatKernelDeriv j t z : ℂ)) ξ =
      𝓕 (fderiv ℝ (fun z : Euclid3 ↦ (shiftedHeatKernel t z : ℂ))) ξ
        (EuclideanSpace.single j (1 : ℝ)) := by
    have hfun : (fun z : Euclid3 ↦ (shiftedHeatKernelDeriv j t z : ℂ)) =
        fun z ↦ fderiv ℝ (fun w : Euclid3 ↦ (shiftedHeatKernel t w : ℂ)) z
          (EuclideanSpace.single j (1 : ℝ)) :=
      funext fun z ↦ (fderiv_shiftedHeatKernel_apply ht z j).symm
    rw [hfun]
    exact hclm.symm
  rw [heval, hff, VectorFourier.fourierSMulRight_apply, fourier_shiftedHeatKernel ht ξ]
  have hinner : ((innerSL ℝ) ξ) (EuclideanSpace.single j (1 : ℝ)) = ξ j := by
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  simp only [neg_apply, neg_smul, Complex.real_smul, smul_eq_mul, hinner]
  ring

end ShiftedHeatFourier

end TauCeti.PDE
