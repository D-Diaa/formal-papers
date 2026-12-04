/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.DunklTransform.IntegralRep
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Temperate Growth and the 1D Dunkl Differential-Difference Operator on Schwartz Space

Proves that the one-dimensional Dunkl measure `MeasureTheory.dunklMeasure1D k` has temperate growth
for all `-1 / 2 ≤ k`, defines the one-dimensional Dunkl differential-difference operator
`MeasureTheory.dunklDiffOp` and its continuous linear endomorphism `MeasureTheory.dunklDiffOpCLM`
on `𝓢(ℝ, ℂ)`, and establishes integration by parts for `dunklDiffOp` against `dunklMeasure1D k`.

## Main declarations

* `MeasureTheory.hasTemperateGrowth_dunklMeasure1D`, `SchwartzMap.memLp_dunklMeasure1D`,
  `SchwartzMap.integrable_dunklMeasure1D`: temperate growth of `dunklMeasure1D k` (`-1 / 2 ≤ k`)
  and `Lᵖ` / `L¹` membership of Schwartz functions.
* `MeasureTheory.dunklDiffOp`, `MeasureTheory.dunklDiffOp_def`, `MeasureTheory.dunklDiffOp_zero`,
  `MeasureTheory.dunklDiffOp_of_ne_zero`, `MeasureTheory.dunklDiffOp_neg`: pointwise
  one-dimensional Dunkl differential-difference operator `T_k`.
* `MeasureTheory.dunklDiffOpCLM`, `MeasureTheory.dunklDiffOpCLM_apply`,
  `MeasureTheory.dunklDiffOpCLM_neg`: continuous linear action of `T_k` on `𝓢(ℝ, ℂ)` and parity
  reversal.
* `MeasureTheory.integral_odd_dunklMeasure1D`,
  `MeasureTheory.integral_dunklDiffOp_mul_of_bounded_deriv`,
  `MeasureTheory.integral_dunklDiffOp_mul_dunklMeasure1D`: vanishing of odd integrals and
  skew-symmetry (`∫ T_k f · g dμ_k = -∫ f · T_k g dμ_k`) on `𝓢(ℝ, ℂ)`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval NNReal Nat Real SchwartzMap

namespace MeasureTheory

/-! ### 1. Temperate Growth of `dunklMeasure1D k` -/

/-- For every `-1 / 2 ≤ k`, `dunklMeasure1D k` has temperate growth. -/
theorem hasTemperateGrowth_dunklMeasure1D {k : ℝ} (hk : -1 / 2 ≤ k) :
    (dunklMeasure1D k).HasTemperateGrowth := by
  let n : ℕ := Nat.ceil (2 * k + 3)
  have hn_ge : (2 : ℝ) * k + 3 ≤ (n : ℝ) := Nat.le_ceil _
  have hΓ : 0 < Real.Gamma (k + 1) := Real.Gamma_pos_of_pos (by linarith)
  let c : ℝ := (2 * (2 ^ k * Real.Gamma (k + 1)))⁻¹
  have hc_nn : 0 ≤ c := by positivity
  have hIoi : IntegrableOn (fun x : ℝ ↦ dunklWeight1D k x * (1 + x) ^ (-(n : ℝ)))
      (Set.Ioi 0) volume := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
    have hm : AEStronglyMeasurable
        (fun x : ℝ ↦ dunklWeight1D k x * (1 + x) ^ (-(n : ℝ))) volume :=
      ((measurable_dunklWeight1D k).mul
        ((continuous_const.add continuous_id).measurable.pow_const
          (-(n : ℝ)))).aestronglyMeasurable
    refine ⟨?_, ?_⟩
    · have hint_rpow : IntegrableOn (fun x : ℝ ↦ x ^ (2 * k + 1)) (Set.Ioc 0 1) volume :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < 2 * k + 1)).1
      refine (hint_rpow.const_mul c).mono' hm.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx0 : 0 < x := hx.1
      rw [dunklWeight1D_of_pos hx0, norm_mul,
        Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hx0.le _) (by positivity)),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      have hle1 : (1 + x) ^ (-(n : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by simp)
      calc (x ^ (2 * k + 1) / (2 * (2 ^ k * Real.Gamma (k + 1)))) * (1 + x) ^ (-(n : ℝ))
          ≤ (x ^ (2 * k + 1) / (2 * (2 ^ k * Real.Gamma (k + 1)))) * 1 := by gcongr
        _ = c * x ^ (2 * k + 1) := by dsimp [c]; ring
    · have hint_rpow : IntegrableOn (fun x : ℝ ↦ x ^ (2 * k + 1 - (n : ℝ)))
          (Set.Ioi 1) volume :=
        integrableOn_Ioi_rpow_of_lt (by linarith : 2 * k + 1 - (n : ℝ) < -1) zero_lt_one
      refine (hint_rpow.const_mul c).mono' hm.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx1 : 1 < x := hx
      have hx0 : 0 < x := by linarith
      rw [dunklWeight1D_of_pos hx0, norm_mul,
        Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hx0.le _) (by positivity)),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      have hpow : (1 + x) ^ (-(n : ℝ)) ≤ x ^ (-(n : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by simp)
      calc (x ^ (2 * k + 1) / (2 * (2 ^ k * Real.Gamma (k + 1)))) * (1 + x) ^ (-(n : ℝ))
          ≤ (x ^ (2 * k + 1) / (2 * (2 ^ k * Real.Gamma (k + 1)))) * x ^ (-(n : ℝ)) := by gcongr
        _ = c * (x ^ (2 * k + 1) * x ^ (-(n : ℝ))) := by dsimp [c]; ring
        _ = c * x ^ (2 * k + 1 - (n : ℝ)) := by
            rw [← Real.rpow_add hx0]; ring_nf
  refine ⟨⟨n, ?_⟩⟩
  rw [dunklMeasure1D_def, integrable_withDensity_iff_integrable_smul'
    (measurable_dunklWeight1D k).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun x : ℝ ↦ (ENNReal.ofReal (dunklWeight1D k x)).toReal •
      (1 + ‖x‖) ^ (-(n : ℝ))) =
      fun x : ℝ ↦ dunklWeight1D k x * (1 + |x|) ^ (-(n : ℝ)) := by
    ext x
    rw [smul_eq_mul, ENNReal.toReal_ofReal (dunklWeight1D_nonneg hk x), Real.norm_eq_abs]
  rw [heq, ← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  refine ⟨?_, hIoi.congr_fun (fun x hx ↦ by rw [abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi⟩
  rw [integrableOn_congr_set_ae Iio_ae_eq_Iic.symm]
  have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (f := fun x : ℝ ↦ dunklWeight1D k x * (1 + |x|) ^ (-(n : ℝ)))
    (s := Set.Ioi (0 : ℝ)) (MeasurableEquiv.neg ℝ).measurableEmbedding
  rw [show Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) from by ext x; simp] at hmp
  have heq_neg : ((fun x : ℝ ↦ dunklWeight1D k x * (1 + |x|) ^ (-(n : ℝ))) ∘ Neg.neg) =
      fun x : ℝ ↦ dunklWeight1D k x * (1 + |x|) ^ (-(n : ℝ)) := by
    ext x
    simp only [Function.comp_apply, dunklWeight1D_neg, abs_neg]
  rw [heq_neg] at hmp
  exact hmp.mpr (hIoi.congr_fun (fun x hx ↦ by rw [abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi)

end MeasureTheory

namespace SchwartzMap

/-- Every Schwartz function on `ℝ` lies in `Lp ℂ p (dunklMeasure1D k)` for `-1 / 2 ≤ k`. -/
theorem memLp_dunklMeasure1D {k : ℝ} (hk : -1 / 2 ≤ k) (f : 𝓢(ℝ, ℂ)) (p : ℝ≥0∞) :
    MemLp (f : ℝ → ℂ) p (MeasureTheory.dunklMeasure1D k) := by
  let _ : (MeasureTheory.dunklMeasure1D k).HasTemperateGrowth :=
    MeasureTheory.hasTemperateGrowth_dunklMeasure1D hk
  exact f.memLp p (MeasureTheory.dunklMeasure1D k)

/-- Every Schwartz function on `ℝ` is integrable with respect to `dunklMeasure1D k` for
`-1 / 2 ≤ k`. -/
theorem integrable_dunklMeasure1D {k : ℝ} (hk : -1 / 2 ≤ k) (f : 𝓢(ℝ, ℂ)) :
    Integrable (f : ℝ → ℂ) (MeasureTheory.dunklMeasure1D k) := by
  let _ : (MeasureTheory.dunklMeasure1D k).HasTemperateGrowth :=
    MeasureTheory.hasTemperateGrowth_dunklMeasure1D hk
  exact f.integrable

end SchwartzMap

namespace MeasureTheory

/-! ### 2. The One-Dimensional Dunkl Differential-Difference Operator on `𝓢(ℝ, ℂ)` -/

/-- One-dimensional Dunkl differential-difference operator `T_k`:
`(T_k f)(x) = f'(x) + (k + 1 / 2) (f(x) - f(-x)) / x` for `x ≠ 0`, and
`(T_k f)(0) = 2 (k + 1) f'(0)`. -/
@[expose] def dunklDiffOp (k : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  if x = 0 then (2 * (k + 1) : ℂ) * deriv f 0
  else deriv f x + ((k + 1 / 2 : ℝ) : ℂ) * ((f x - f (-x)) / (x : ℂ))

/-- Definitional unfolding of `dunklDiffOp`. -/
theorem dunklDiffOp_def (k : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    dunklDiffOp k f x =
      if x = 0 then (2 * (k + 1) : ℂ) * deriv f 0
      else deriv f x + ((k + 1 / 2 : ℝ) : ℂ) * ((f x - f (-x)) / (x : ℂ)) := rfl

/-- Evaluation of `dunklDiffOp` at `0`. -/
@[simp]
theorem dunklDiffOp_zero (k : ℝ) (f : ℝ → ℂ) :
    dunklDiffOp k f 0 = (2 * (k + 1) : ℂ) * deriv f 0 :=
  ite_eq_left rfl

/-- Evaluation of `dunklDiffOp` away from `0`. -/
@[simp]
theorem dunklDiffOp_of_ne_zero (k : ℝ) (f : ℝ → ℂ) {x : ℝ} (hx : x ≠ 0) :
    dunklDiffOp k f x = deriv f x + ((k + 1 / 2 : ℝ) : ℂ) * ((f x - f (-x)) / (x : ℂ)) :=
  ite_eq_right hx

/-- Parity-reversal identity for `dunklDiffOp`: `T_k (x ↦ f (-x)) y = -(T_k f)(-y)`. -/
theorem dunklDiffOp_neg (k : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    dunklDiffOp k (fun y ↦ f (-y)) x = -dunklDiffOp k f (-x) := by
  by_cases hx : x = 0
  · subst hx
    simp only [dunklDiffOp_zero, neg_zero, deriv_comp_neg, mul_neg]
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    rw [dunklDiffOp_of_ne_zero k _ hx, dunklDiffOp_of_ne_zero k f hnx, deriv_comp_neg, neg_neg]
    push_cast
    ring

private noncomputable def dunklQuotOp (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  if x = 0 then 2 * deriv f 0 else (f x - f (-x)) / (x : ℂ)

private lemma dunklDiffOp_eq_deriv_add_dunklQuotOp (k : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    dunklDiffOp k f x = deriv f x + ((k + 1 / 2 : ℝ) : ℂ) * dunklQuotOp f x := by
  by_cases hx : x = 0
  · subst hx
    simp only [dunklDiffOp_zero, dunklQuotOp, ↓reduceIte]
    push_cast
    ring
  · rw [dunklDiffOp_of_ne_zero k f hx, dunklQuotOp, ite_eq_right hx]

private lemma dunklQuotOp_eq_integral {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (x : ℝ) :
    dunklQuotOp f x = ∫ t in (-1 : ℝ)..1, deriv f (t * x) := by
  by_cases hx : x = 0
  · subst hx
    simp only [dunklQuotOp, ↓reduceIte, mul_zero, intervalIntegral.integral_const,
      sub_neg_eq_add, one_add_one_eq_two, Complex.real_smul, Complex.ofReal_ofNat]
  · rw [dunklQuotOp, ite_eq_right hx]
    have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
    have hcont : Continuous (deriv f) := (contDiff_one_iff_deriv.mp hf).2
    have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ f (s * x)) ((x : ℂ) * deriv f (t * x)) t := by
      intro t _
      exact (hdiff (t * x)).hasDerivAt.scomp_of_eq t
        (((hasDerivAt_id t).mul_const x).congr_deriv (one_mul x)) (by simp [mul_comm])
    have hint : IntervalIntegrable (fun t : ℝ ↦ (x : ℂ) * deriv f (t * x)) volume (-1) 1 :=
      (continuous_const.mul (hcont.comp (continuous_id.mul_const x))).intervalIntegrable (-1) 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simp only [one_mul, neg_mul] at hftc
    rw [intervalIntegral.integral_const_mul] at hftc
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    rw [← hftc, mul_div_cancel_left₀ _ hxc]

private lemma hasDerivAt_dunklQuotOp_iter (f : 𝓢(ℝ, ℂ)) (n : ℕ) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ ∫ t in (-1 : ℝ)..1, (t : ℂ) ^ n * iteratedDeriv (n + 1) f (t * y))
      (∫ t in (-1 : ℝ)..1, (t : ℂ) ^ (n + 1) * iteratedDeriv (n + 2) f (t * x)) x := by
  let F : ℝ → ℝ → ℂ := fun y t ↦ (t : ℂ) ^ n * iteratedDeriv (n + 1) f (t * y)
  let F' : ℝ → ℝ → ℂ := fun y t ↦ (t : ℂ) ^ (n + 1) * iteratedDeriv (n + 2) f (t * y)
  have hc1 : Continuous (iteratedDeriv (n + 1) f) :=
    (f.smooth (n + 1)).continuous_iteratedDeriv (n + 1) (Nat.cast_le.mpr le_rfl)
  have hc2 : Continuous (iteratedDeriv (n + 2) f) :=
    (f.smooth (n + 2)).continuous_iteratedDeriv (n + 2) (Nat.cast_le.mpr le_rfl)
  have hd1 : Differentiable ℝ (iteratedDeriv (n + 1) f) :=
    (f.smooth (n + 2)).differentiable_iteratedDeriv (n + 1)
      (Nat.cast_lt.mpr (Nat.lt_succ_self (n + 1)))
  let M : ℝ := SchwartzMap.seminorm ℝ 0 (n + 2) f
  have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) (volume.restrict (Ι (-1 : ℝ) 1)) :=
    Eventually.of_forall fun y ↦
      ((by fun_prop : Continuous fun t : ℝ ↦
        (t : ℂ) ^ n * iteratedDeriv (n + 1) f (t * y))).aestronglyMeasurable.restrict
  have hF_int : IntervalIntegrable (F x) volume (-1) 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ F x t).intervalIntegrable (-1) 1
  have hF'_meas : AEStronglyMeasurable (F' x) (volume.restrict (Ι (-1 : ℝ) 1)) :=
    (by fun_prop : Continuous fun t : ℝ ↦ F' x t).aestronglyMeasurable.restrict
  have h_bound : ∀ᵐ t ∂volume, t ∈ Ι (-1 : ℝ) 1 → ∀ y ∈ (Set.univ : Set ℝ), ‖F' y t‖ ≤ M := by
    refine ae_of_all _ fun t ht y _ ↦ ?_
    rw [uIoc_of_le (by norm_num)] at ht
    have ht_le : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2⟩
    have hpow_le : |t| ^ (n + 1) ≤ 1 := pow_le_one₀ (abs_nonneg t) ht_le
    have hsem : ‖iteratedDeriv (n + 2) f (t * y)‖ ≤ M := by
      simpa [M] using f.le_seminorm' ℝ 0 (n + 2) (t * y)
    calc ‖F' y t‖
        = |t| ^ (n + 1) * ‖iteratedDeriv (n + 2) f (t * y)‖ := by
          dsimp only [F']
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 * M := mul_le_mul hpow_le hsem (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have h_diff : ∀ᵐ t ∂volume, t ∈ Ι (-1 : ℝ) 1 → ∀ y ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun u ↦ F u t) (F' y t) y := by
    refine ae_of_all _ fun t _ y _ ↦ ?_
    have h1 : HasDerivAt (fun u : ℝ ↦ iteratedDeriv (n + 1) f (t * u))
        ((t : ℂ) * iteratedDeriv (n + 2) f (t * y)) y := by
      have h1' : HasDerivAt (fun u : ℝ ↦ iteratedDeriv (n + 1) f (t * u))
          (t • deriv (iteratedDeriv (n + 1) f) (t * y)) y :=
        (hd1 (t * y)).hasDerivAt.scomp y (((hasDerivAt_id y).const_mul t).congr_deriv (mul_one t))
      rwa [Complex.real_smul, ← iteratedDeriv_succ] at h1'
    simpa [F, F', pow_succ, mul_assoc, mul_left_comm] using h1.const_mul ((t : ℂ) ^ n)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem
    hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2

private lemma dunklQuotOp_contDiff_and_iteratedDeriv (f : 𝓢(ℝ, ℂ)) (n : ℕ) :
    ContDiff ℝ (n : ℕ∞) (dunklQuotOp f) ∧
      ∀ x : ℝ, iteratedDeriv n (dunklQuotOp f) x =
        ∫ t in (-1 : ℝ)..1, (t : ℂ) ^ n * iteratedDeriv (n + 1) f (t * x) := by
  have h_aux : ∀ m k : ℕ,
      ContDiff ℝ (m : ℕ∞)
        (fun x : ℝ ↦ ∫ t in (-1 : ℝ)..1, (t : ℂ) ^ k * iteratedDeriv (k + 1) f (t * x)) ∧
      ∀ x : ℝ, iteratedDeriv m
        (fun y : ℝ ↦ ∫ t in (-1 : ℝ)..1, (t : ℂ) ^ k * iteratedDeriv (k + 1) f (t * y)) x =
        ∫ t in (-1 : ℝ)..1, (t : ℂ) ^ (k + m) * iteratedDeriv (k + m + 1) f (t * x) := by
    intro m
    induction m with
    | zero =>
      intro k
      refine ⟨contDiff_zero.mpr ?_, fun x ↦ by simp⟩
      exact continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_dunklQuotOp_iter f k x).continuousAt
    | succ m ih =>
      intro k
      obtain ⟨hcd, hderiv_eq⟩ := ih (k + 1)
      have hderiv_fn : deriv
          (fun y : ℝ ↦ ∫ t in (-1 : ℝ)..1, (t : ℂ) ^ k * iteratedDeriv (k + 1) f (t * y)) =
          fun y : ℝ ↦ ∫ t in (-1 : ℝ)..1, (t : ℂ) ^ (k + 1) * iteratedDeriv (k + 2) f (t * y) := by
        ext y
        exact (hasDerivAt_dunklQuotOp_iter f k y).deriv
      have hdiff_fn : Differentiable ℝ
          (fun y : ℝ ↦ ∫ t in (-1 : ℝ)..1, (t : ℂ) ^ k * iteratedDeriv (k + 1) f (t * y)) :=
        fun y ↦ (hasDerivAt_dunklQuotOp_iter f k y).differentiableAt
      refine ⟨contDiff_succ_iff_deriv.mpr ⟨hdiff_fn, fun h ↦ absurd h (WithTop.natCast_ne_top m),
        by rwa [hderiv_fn]⟩, fun x ↦ ?_⟩
      rw [iteratedDeriv_succ', hderiv_fn, hderiv_eq x, add_assoc, add_comm 1 m, ← add_assoc]
  obtain ⟨hcd, heq⟩ := h_aux n 0
  have hfun : dunklQuotOp f = fun x : ℝ ↦
      ∫ t in (-1 : ℝ)..1, (t : ℂ) ^ 0 * iteratedDeriv 1 f (t * x) := by
    ext x
    simp only [pow_zero, one_mul, iteratedDeriv_one]
    exact dunklQuotOp_eq_integral (f.smooth 1) x
  rw [hfun]
  exact ⟨hcd, fun x ↦ by simpa using heq x⟩

private lemma iteratedDeriv_inv_ofReal {j : ℕ} {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv j (fun u : ℝ ↦ ((u : ℂ)⁻¹)) x =
      (-1 : ℂ) ^ j * (j ! : ℂ) * (x : ℂ) ^ (-(j : ℤ) - 1) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have hev : iteratedDeriv j (fun u : ℝ ↦ ((u : ℂ)⁻¹)) =ᶠ[𝓝 x]
        fun u : ℝ ↦ (-1 : ℂ) ^ j * (j ! : ℂ) * (u : ℂ) ^ (-(j : ℤ) - 1) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with u hu
      exact ih hu
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    have hderiv : HasDerivAt
        (fun u : ℝ ↦ (-1 : ℂ) ^ j * (j ! : ℂ) * (u : ℂ) ^ (-(j : ℤ) - 1))
        ((-1 : ℂ) ^ (j + 1) * ((j + 1)! : ℂ) * (x : ℂ) ^ (-((j + 1 : ℕ) : ℤ) - 1)) x := by
      have hzpow : HasDerivAt (fun u : ℂ ↦ u ^ (-(j : ℤ) - 1))
          (((-(j : ℤ) - 1 : ℤ) : ℂ) * (x : ℂ) ^ (-(j : ℤ) - 1 - 1)) (x : ℂ) :=
        hasDerivAt_zpow (-(j : ℤ) - 1) (x : ℂ) (Or.inl hxc)
      have hcomp := (hzpow.comp_ofReal).const_mul ((-1 : ℂ) ^ j * (j ! : ℂ))
      convert hcomp using 1
      have hexp : (-(j : ℤ) - 1 - 1) = (-((j + 1 : ℕ) : ℤ) - 1) := by omega
      rw [hexp]
      push_cast [Nat.factorial_succ]
      ring
    exact hderiv.deriv

private lemma iteratedDeriv_comp_neg_complex {r : ℕ} (f : ℝ → ℂ) (x : ℝ) :
    iteratedDeriv r (fun u : ℝ ↦ f (-u)) x = (-1 : ℂ) ^ r * iteratedDeriv r f (-x) := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    have hev : iteratedDeriv r (fun u : ℝ ↦ f (-u)) =
        fun u : ℝ ↦ (-1 : ℂ) ^ r * iteratedDeriv r f (-u) :=
      funext ih
    rw [iteratedDeriv_succ, hev, deriv_const_mul_field, deriv_comp_neg, iteratedDeriv_succ,
      pow_succ]
    ring

private lemma dunklQuotOp_seminorm_bound (m n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : 𝓢(ℝ, ℂ)) (x : ℝ),
      ‖x‖ ^ m * ‖iteratedDeriv n (dunklQuotOp f) x‖ ≤
        C * ((Finset.Iic (m, n + 1)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f) := by
  let S : 𝓢(ℝ, ℂ) → ℝ := fun f ↦ (Finset.Iic (m, n + 1)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f
  have hS_le : ∀ (f : 𝓢(ℝ, ℂ)) (p q : ℕ), p ≤ m → q ≤ n + 1 →
      SchwartzMap.seminorm ℂ p q f ≤ S f := by
    intro f p q hp hq
    have hle : schwartzSeminormFamily ℂ ℝ ℂ (p, q) ≤
        (Finset.Iic (m, n + 1)).sup (schwartzSeminormFamily ℂ ℝ ℂ) :=
      Finset.le_sup (f := schwartzSeminormFamily ℂ ℝ ℂ)
        (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨hp, hq⟩))
    exact Seminorm.le_def.mp hle f
  let C : ℝ := 2 + ∑ j ∈ Finset.range (n + 1), 2 * (n.choose j : ℝ) * (j ! : ℝ)
  refine ⟨C, by positivity, fun f x ↦ ?_⟩
  by_cases hx1 : ‖x‖ ≤ 1
  · rw [(dunklQuotOp_contDiff_and_iteratedDeriv f n).2 x]
    have hint_le : ‖∫ t in (-1 : ℝ)..1, (t : ℂ) ^ n * iteratedDeriv (n + 1) f (t * x)‖ ≤
        2 * SchwartzMap.seminorm ℂ 0 (n + 1) f := by
      have h1 : ‖∫ t in (-1 : ℝ)..1, (t : ℂ) ^ n * iteratedDeriv (n + 1) f (t * x)‖ ≤
          SchwartzMap.seminorm ℂ 0 (n + 1) f * |(1 : ℝ) - (-1)| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
        rw [uIoc_of_le (by norm_num)] at ht
        have ht_le : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2⟩
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        have hsem : ‖iteratedDeriv (n + 1) f (t * x)‖ ≤ SchwartzMap.seminorm ℂ 0 (n + 1) f := by
          simpa using f.le_seminorm' ℂ 0 (n + 1) (t * x)
        calc |t| ^ n * ‖iteratedDeriv (n + 1) f (t * x)‖
            ≤ 1 * SchwartzMap.seminorm ℂ 0 (n + 1) f :=
              mul_le_mul (pow_le_one₀ (abs_nonneg t) ht_le) hsem (norm_nonneg _) zero_le_one
          _ = SchwartzMap.seminorm ℂ 0 (n + 1) f := one_mul _
      rw [show |(1 : ℝ) - (-1)| = 2 by norm_num, mul_comm] at h1
      exact h1
    have hS : SchwartzMap.seminorm ℂ 0 (n + 1) f ≤ S f := hS_le f 0 (n + 1) (Nat.zero_le m) le_rfl
    have hC2 : (2 : ℝ) ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have h1 : ‖x‖ ^ m * ‖∫ t in (-1 : ℝ)..1, (t : ℂ) ^ n * iteratedDeriv (n + 1) f (t * x)‖ ≤
        2 * SchwartzMap.seminorm ℂ 0 (n + 1) f := by
      calc ‖x‖ ^ m * ‖∫ t in (-1 : ℝ)..1, (t : ℂ) ^ n * iteratedDeriv (n + 1) f (t * x)‖
          ≤ 1 * (2 * SchwartzMap.seminorm ℂ 0 (n + 1) f) :=
            mul_le_mul (pow_le_one₀ (norm_nonneg x) hx1) hint_le (norm_nonneg _) zero_le_one
        _ = 2 * SchwartzMap.seminorm ℂ 0 (n + 1) f := one_mul _
    have hsem_nn : 0 ≤ SchwartzMap.seminorm ℂ 0 (n + 1) f := apply_nonneg _ _
    nlinarith
  · push Not at hx1
    have hx_ne : x ≠ 0 := by rintro rfl; norm_num at hx1
    have hev : dunklQuotOp f =ᶠ[𝓝 x] fun u : ℝ ↦ (u : ℂ)⁻¹ * (f u - f (-u)) := by
      filter_upwards [isOpen_ne.mem_nhds hx_ne] with u hu
      rw [dunklQuotOp, ite_eq_right hu, div_eq_inv_mul]
    rw [hev.iteratedDeriv_eq]
    have hcd1 : ContDiffAt ℝ n (fun u : ℝ ↦ (u : ℂ)⁻¹) x := by
      have h1 : ContDiffAt ℝ n (fun u : ℂ ↦ u⁻¹) (x : ℂ) :=
        contDiffAt_inv _ (Complex.ofReal_ne_zero.mpr hx_ne)
      exact h1.comp x Complex.ofRealCLM.contDiff.contDiffAt
    have hcd2 : ContDiffAt ℝ n (fun u : ℝ ↦ f u - f (-u)) x :=
      (f.smooth n).contDiffAt.sub ((f.smooth n).contDiffAt.comp x contDiff_neg.contDiffAt)
    change ‖x‖ ^ m *
        ‖iteratedDeriv n ((fun u : ℝ ↦ (u : ℂ)⁻¹) * fun u : ℝ ↦ f u - f (-u)) x‖ ≤
      C * ((Finset.Iic (m, n + 1)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f)
    rw [iteratedDeriv_mul hcd1 hcd2]
    have hsum_le : ‖x‖ ^ m * ‖∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) * iteratedDeriv j (fun u : ℝ ↦ (u : ℂ)⁻¹) x *
          iteratedDeriv (n - j) (fun u : ℝ ↦ f u - f (-u)) x‖ ≤
        (∑ j ∈ Finset.range (n + 1), 2 * (n.choose j : ℝ) * (j ! : ℝ)) * S f := by
      let term : ℕ → ℝ := fun j ↦
        ‖x‖ ^ m * ‖(n.choose j : ℂ) * iteratedDeriv j (fun u : ℝ ↦ (u : ℂ)⁻¹) x *
          iteratedDeriv (n - j) (fun u : ℝ ↦ f u - f (-u)) x‖
      let rhsTerm : ℕ → ℝ := fun j ↦ 2 * (n.choose j : ℝ) * (j ! : ℝ) * S f
      have hterm_le : ∀ j ∈ Finset.range (n + 1), term j ≤ rhsTerm j := by
        intro j hj
        dsimp only [term, rhsTerm]
        have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [iteratedDeriv_inv_ofReal hx_ne]
        have hsub_deriv : iteratedDeriv (n - j) (fun u : ℝ ↦ f u - f (-u)) x =
            iteratedDeriv (n - j) f x - (-1 : ℂ) ^ (n - j) * iteratedDeriv (n - j) f (-x) := by
          have h1 : ContDiffAt ℝ (n - j) (f : ℝ → ℂ) x := (f.smooth (n - j)).contDiffAt
          have h2 : ContDiffAt ℝ (n - j) (fun u : ℝ ↦ f (-u)) x :=
            (f.smooth (n - j)).contDiffAt.comp x contDiff_neg.contDiffAt
          rw [iteratedDeriv_fun_sub h1 h2, iteratedDeriv_comp_neg_complex]
        rw [hsub_deriv]
        have hzpow_norm : ‖(x : ℂ) ^ (-(j : ℤ) - 1)‖ ≤ 1 := by
          rw [norm_zpow, Complex.norm_real,
            show -(j : ℤ) - 1 = -((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ hx1.le)
        have hdiff_norm : ‖x‖ ^ m *
            ‖iteratedDeriv (n - j) f x - (-1 : ℂ) ^ (n - j) * iteratedDeriv (n - j) f (-x)‖ ≤
            2 * S f := by
          calc ‖x‖ ^ m *
                ‖iteratedDeriv (n - j) f x - (-1 : ℂ) ^ (n - j) * iteratedDeriv (n - j) f (-x)‖
              ≤ ‖x‖ ^ m *
                  (‖iteratedDeriv (n - j) f x‖ +
                    ‖(-1 : ℂ) ^ (n - j) * iteratedDeriv (n - j) f (-x)‖) := by
                gcongr; exact norm_sub_le _ _
            _ = ‖x‖ ^ m * ‖iteratedDeriv (n - j) f x‖ +
                  ‖-x‖ ^ m * ‖iteratedDeriv (n - j) f (-x)‖ := by
                rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_neg, mul_add]
            _ ≤ SchwartzMap.seminorm ℂ m (n - j) f + SchwartzMap.seminorm ℂ m (n - j) f :=
                add_le_add (f.le_seminorm' ℂ m (n - j) x) (f.le_seminorm' ℂ m (n - j) (-x))
            _ = 2 * SchwartzMap.seminorm ℂ m (n - j) f := by ring
            _ ≤ 2 * S f := by gcongr; exact hS_le f m (n - j) le_rfl (by omega)
        calc ‖x‖ ^ m * ‖(n.choose j : ℂ) * ((-1 : ℂ) ^ j * (j ! : ℂ) * (x : ℂ) ^ (-(j : ℤ) - 1)) *
                (iteratedDeriv (n - j) f x - (-1 : ℂ) ^ (n - j) * iteratedDeriv (n - j) f (-x))‖
            = (n.choose j : ℝ) * (j ! : ℝ) * ‖(x : ℂ) ^ (-(j : ℤ) - 1)‖ *
                (‖x‖ ^ m * ‖iteratedDeriv (n - j) f x -
                  (-1 : ℂ) ^ (n - j) * iteratedDeriv (n - j) f (-x)‖) := by
              simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
                Complex.norm_natCast]
              ring
          _ ≤ (n.choose j : ℝ) * (j ! : ℝ) * 1 * (2 * S f) := by
              gcongr
          _ = 2 * (n.choose j : ℝ) * (j ! : ℝ) * S f := by ring
      calc ‖x‖ ^ m * ‖∑ j ∈ Finset.range (n + 1),
              (n.choose j : ℂ) * iteratedDeriv j (fun u : ℝ ↦ (u : ℂ)⁻¹) x *
                iteratedDeriv (n - j) (fun u : ℝ ↦ f u - f (-u)) x‖
          ≤ ∑ j ∈ Finset.range (n + 1), term j := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (norm_nonneg x) m)
        _ ≤ ∑ j ∈ Finset.range (n + 1), rhsTerm j := Finset.sum_le_sum hterm_le
        _ = (∑ j ∈ Finset.range (n + 1), 2 * (n.choose j : ℝ) * (j ! : ℝ)) * S f := by
            dsimp only [rhsTerm]
            rw [← Finset.sum_mul]
    have hS_nn : 0 ≤ S f := apply_nonneg _ _
    have hC_ge : ∑ j ∈ Finset.range (n + 1), 2 * (n.choose j : ℝ) * (j ! : ℝ) ≤ C :=
      le_add_of_nonneg_left zero_le_two
    nlinarith

private noncomputable def negSchwartzCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv

private lemma negSchwartzCLM_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    negSchwartzCLM f x = f (-x) := rfl

private noncomputable def dunklQuotCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := by
  refine SchwartzMap.mkCLM (fun f ↦ dunklQuotOp f) ?_ ?_ ?_ ?_
  · intro f g x
    change dunklQuotOp (⇑f + ⇑g) x = dunklQuotOp f x + dunklQuotOp g x
    by_cases hx : x = 0
    · subst hx
      simp only [dunklQuotOp, ↓reduceIte]
      rw [deriv_add f.differentiableAt g.differentiableAt]
      ring
    · rw [dunklQuotOp, ite_eq_right hx, dunklQuotOp, ite_eq_right hx, dunklQuotOp,
        ite_eq_right hx]
      simp only [Pi.add_apply]
      ring
  · intro a f x
    change dunklQuotOp (a • ⇑f) x = a * dunklQuotOp f x
    by_cases hx : x = 0
    · subst hx
      simp only [dunklQuotOp, ↓reduceIte]
      change 2 * deriv (fun y : ℝ ↦ a * f y) 0 = a * (2 * deriv f 0)
      rw [deriv_const_mul a f.differentiableAt]
      ring
    · rw [dunklQuotOp, ite_eq_right hx, dunklQuotOp, ite_eq_right hx]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  · exact fun f ↦ contDiff_infty.2 fun n ↦ (dunklQuotOp_contDiff_and_iteratedDeriv f n).1
  · rintro ⟨m, n⟩
    obtain ⟨C, hC, hbd⟩ := dunklQuotOp_seminorm_bound m n
    refine ⟨Finset.Iic (m, n + 1), C, hC, fun f x ↦ ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hbd f x

/-- Continuous linear action of the 1D Dunkl differential-difference operator `T_k` on
`𝓢(ℝ, ℂ)`. -/
def dunklDiffOpCLM (k : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.derivCLM ℂ ℂ + ((k + 1 / 2 : ℝ) : ℂ) • dunklQuotCLM

/-- Pointwise evaluation formula for `dunklDiffOpCLM`. -/
@[simp]
theorem dunklDiffOpCLM_apply (k : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    dunklDiffOpCLM k f x = dunklDiffOp k f x := by
  change (SchwartzMap.derivCLM ℂ ℂ f x) + ((k + 1 / 2 : ℝ) : ℂ) * dunklQuotCLM f x =
    dunklDiffOp k f x
  rw [SchwartzMap.derivCLM_apply, dunklDiffOp_eq_deriv_add_dunklQuotOp]
  rfl

/-- Parity-reversal identity on `𝓢(ℝ, ℂ)`:
`dunklDiffOpCLM k (comp neg f) = -(comp neg (dunklDiffOpCLM k f))`. -/
theorem dunklDiffOpCLM_neg (k : ℝ) (f : 𝓢(ℝ, ℂ)) :
    dunklDiffOpCLM k (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv f) =
    -(SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv
      (dunklDiffOpCLM k f)) := by
  ext x
  change dunklDiffOpCLM k (negSchwartzCLM f) x = -(negSchwartzCLM (dunklDiffOpCLM k f) x)
  rw [dunklDiffOpCLM_apply, negSchwartzCLM_apply, dunklDiffOpCLM_apply]
  exact dunklDiffOp_neg k f x

/-! ### 3. Integration by Parts on `𝓢(ℝ, ℂ)` -/

/-- The integral of any odd function with respect to `dunklMeasure1D k` vanishes. -/
theorem integral_odd_dunklMeasure1D (k : ℝ) {u : ℝ → ℂ} (hodd : ∀ x : ℝ, u (-x) = -u x) :
    ∫ x, u x ∂(dunklMeasure1D k) = 0 := by
  have h1 : ∫ x, u x ∂(dunklMeasure1D k) = -∫ x, u x ∂(dunklMeasure1D k) := by
    calc ∫ x, u x ∂(dunklMeasure1D k)
        = ∫ x, u (-x) ∂(dunklMeasure1D k) := (integral_dunklMeasure1D_neg k u).symm
      _ = ∫ x, -u x ∂(dunklMeasure1D k) := by simp_rw [hodd]
      _ = -∫ x, u x ∂(dunklMeasure1D k) := integral_neg u
  rw [eq_neg_iff_add_eq_zero, add_self_eq_zero] at h1
  exact h1

private lemma norm_dunklDiffOp_le_of_bounded_deriv (k : ℝ) (hk : -1 / 2 ≤ k)
    {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g) {C₁ : ℝ} (hg₁ : ∀ x : ℝ, ‖deriv g x‖ ≤ C₁) (x : ℝ) :
    ‖dunklDiffOp k g x‖ ≤ 2 * (k + 1) * C₁ := by
  have hC₁ : (0 : ℝ) ≤ C₁ := le_trans (norm_nonneg (deriv g 0)) (hg₁ 0)
  rw [dunklDiffOp_eq_deriv_add_dunklQuotOp, dunklQuotOp_eq_integral hg]
  have hint_le : ‖∫ t in (-1 : ℝ)..1, deriv g (t * x)‖ ≤ 2 * C₁ := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
      (C := C₁) fun t _ ↦ hg₁ (t * x)
    rw [show |(1 : ℝ) - (-1)| = 2 by norm_num, mul_comm] at h1
    exact h1
  have hk_nn : 0 ≤ k + 1 / 2 := by linarith
  calc ‖deriv g x + ((k + 1 / 2 : ℝ) : ℂ) * ∫ t in (-1 : ℝ)..1, deriv g (t * x)‖
      ≤ ‖deriv g x‖ + ‖((k + 1 / 2 : ℝ) : ℂ)‖ * ‖∫ t in (-1 : ℝ)..1, deriv g (t * x)‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul])
    _ = ‖deriv g x‖ + (k + 1 / 2) * ‖∫ t in (-1 : ℝ)..1, deriv g (t * x)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hk_nn]
    _ ≤ C₁ + (k + 1 / 2) * (2 * C₁) := by
        gcongr
        exact hg₁ x
    _ = 2 * (k + 1) * C₁ := by ring

private lemma integrable_mul_bounded_dunklMeasure1D {k : ℝ} (hk : -1 / 2 ≤ k)
    (u : 𝓢(ℝ, ℂ)) {v : ℝ → ℂ} (hv_m : AEStronglyMeasurable v (dunklMeasure1D k))
    (B : ℝ) (hv : ∀ x : ℝ, ‖v x‖ ≤ B) :
    Integrable (fun x : ℝ ↦ u x * v x) (dunklMeasure1D k) := by
  refine ((u.integrable_dunklMeasure1D hk).norm.const_mul B).mono'
    (u.continuous.aestronglyMeasurable.mul hv_m) (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hv x) (norm_nonneg _)

private lemma aestronglyMeasurable_dunklDiffOp {k : ℝ} {v : ℝ → ℂ} (hv : ContDiff ℝ 1 v) :
    AEStronglyMeasurable (dunklDiffOp k v) (dunklMeasure1D k) := by
  have h1 : AEStronglyMeasurable (deriv v) (dunklMeasure1D k) :=
    (contDiff_one_iff_deriv.mp hv).2.aestronglyMeasurable
  have h2 : AEStronglyMeasurable
      (fun x : ℝ ↦ ((k + 1 / 2 : ℝ) : ℂ) * ((v x - v (-x)) / (x : ℂ)))
      (dunklMeasure1D k) :=
    (measurable_const.mul
      (((hv.continuous.measurable.sub (hv.continuous.measurable.comp measurable_neg)).div
        Complex.continuous_ofReal.measurable))).aestronglyMeasurable
  have hae : ∀ᵐ x : ℝ ∂(dunklMeasure1D k), x ≠ 0 := by
    have hset : {a : ℝ | ¬ a ≠ 0} = {0} := by ext a; simp
    rw [ae_iff, hset, dunklMeasure1D_def, withDensity_apply _ (measurableSet_singleton 0)]
    exact setLIntegral_measure_zero _ _ (measure_singleton 0)
  refine (h1.add h2).congr ?_
  filter_upwards [hae] with x hx
  exact (dunklDiffOp_of_ne_zero k v hx).symm

private lemma integral_dunklDiffOp_mul_opposite_parity {k : ℝ} (hk : -1 / 2 ≤ k)
    (u : 𝓢(ℝ, ℂ)) {v : ℝ → ℂ} (hv : ContDiff ℝ 1 v)
    {C₀ C₁ : ℝ} (hv₀ : ∀ x : ℝ, ‖v x‖ ≤ C₀) (hv₁ : ∀ x : ℝ, ‖deriv v x‖ ≤ C₁)
    (hopp : (∀ x : ℝ, u (-x) = u x ∧ v (-x) = -v x) ∨
            (∀ x : ℝ, u (-x) = -u x ∧ v (-x) = v x)) :
    ∫ x, dunklDiffOp k u x * v x ∂(dunklMeasure1D k) =
      -∫ x, u x * dunklDiffOp k v x ∂(dunklMeasure1D k) := by
  have hC₀ : (0 : ℝ) ≤ C₀ := le_trans (norm_nonneg (v 0)) (hv₀ 0)
  have hC₁ : (0 : ℝ) ≤ C₁ := le_trans (norm_nonneg (deriv v 0)) (hv₁ 0)
  have hΓ : 0 < Real.Gamma (k + 1) := Real.Gamma_pos_of_pos (by linarith)
  let c : ℝ := 2 * (2 ^ k * Real.Gamma (k + 1))
  have hc_pos : 0 < c := by positivity
  let F : ℝ → ℂ := fun x ↦ if x = 0 then 0 else ((x ^ (2 * k + 1) : ℝ) : ℂ) * u x * v x
  let F' : ℝ → ℂ := fun x ↦ (c : ℂ) *
    ((dunklWeight1D k x : ℂ) * (dunklDiffOp k u x * v x + u x * dunklDiffOp k v x))
  have hF0 : F 0 = 0 := ite_eq_left rfl
  have hcont_within : ContinuousWithinAt F (Set.Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, hF0,
      Metric.tendsto_nhdsWithin_nhds]
    have hprod_le : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 0 < x → ‖u x * v x‖ ≤ M * x := by
      rcases hopp with h1 | h2
      · have hv_zero : v 0 = 0 := by
          have h := (h1 0).2
          rw [neg_zero, eq_neg_iff_add_eq_zero, add_self_eq_zero] at h
          exact h
        refine ⟨SchwartzMap.seminorm ℝ 0 0 u * C₁, mul_nonneg (apply_nonneg _ _) hC₁,
          fun x hx ↦ ?_⟩
        have hmvt : ‖v x‖ ≤ C₁ * x := by
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := x)
            (fun y _ ↦ (hv.differentiable one_ne_zero y).hasDerivAt)
            ((contDiff_one_iff_deriv.mp hv).2.intervalIntegrable 0 x)
          rw [hv_zero, sub_zero] at hftc
          have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x)
            (C := C₁) fun y _ ↦ hv₁ y
          rw [hftc, sub_zero, abs_of_pos hx] at hle
          exact hle
        have hu_le : ‖u x‖ ≤ SchwartzMap.seminorm ℝ 0 0 u := by
          simpa using u.le_seminorm' ℝ 0 0 x
        rw [norm_mul]
        calc ‖u x‖ * ‖v x‖ ≤ SchwartzMap.seminorm ℝ 0 0 u * (C₁ * x) :=
              mul_le_mul hu_le hmvt (norm_nonneg _) (apply_nonneg _ _)
          _ = SchwartzMap.seminorm ℝ 0 0 u * C₁ * x := by ring
      · have hu_zero : u 0 = 0 := by
          have h := (h2 0).1
          rw [neg_zero, eq_neg_iff_add_eq_zero, add_self_eq_zero] at h
          exact h
        refine ⟨SchwartzMap.seminorm ℝ 0 1 u * C₀, mul_nonneg (apply_nonneg _ _) hC₀,
          fun x hx ↦ ?_⟩
        have hmvt : ‖u x‖ ≤ SchwartzMap.seminorm ℝ 0 1 u * x := by
          have hderiv_cont : Continuous (deriv (u : ℝ → ℂ)) :=
            (contDiff_one_iff_deriv.mp (u.smooth 1)).2
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := x)
            (fun y _ ↦ u.differentiableAt.hasDerivAt) (hderiv_cont.intervalIntegrable 0 x)
          rw [hu_zero, sub_zero] at hftc
          have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x)
            (C := SchwartzMap.seminorm ℝ 0 1 u) fun y _ ↦ by
              simpa using u.le_seminorm' ℝ 0 1 y
          rw [hftc, sub_zero, abs_of_pos hx] at hle
          exact hle
        rw [norm_mul]
        calc ‖u x‖ * ‖v x‖ ≤ (SchwartzMap.seminorm ℝ 0 1 u * x) * C₀ :=
              mul_le_mul hmvt (hv₀ x) (norm_nonneg _)
                (mul_nonneg (apply_nonneg _ _) hx.le)
          _ = SchwartzMap.seminorm ℝ 0 1 u * C₀ * x := by ring
    obtain ⟨M, hM_nn, hM⟩ := hprod_le
    have hexp_pos : (0 : ℝ) < 2 * k + 2 := by linarith
    have htend0 : Tendsto (fun x : ℝ ↦ (M + 1) * x ^ (2 * k + 2)) (𝓝[>] 0) (𝓝 0) := by
      have hc0 : ContinuousAt (fun x : ℝ ↦ (M + 1) * x ^ (2 * k + 2)) 0 :=
        continuousAt_const.mul (Real.continuousAt_rpow_const 0 (2 * k + 2) (Or.inr hexp_pos.le))
      have hval : (M + 1) * (0 : ℝ) ^ (2 * k + 2) = 0 := by
        rw [Real.zero_rpow hexp_pos.ne', mul_zero]
      exact (hc0.tendsto.mono_left nhdsWithin_le_nhds).trans (by rw [hval])
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend0 ε hε
    refine ⟨δ, hδ_pos, fun x hx_ioi hx_dist ↦ ?_⟩
    have hx0 : 0 < x := mem_Ioi.mp hx_ioi
    have hx_dist' : dist x 0 < δ := by simpa [Real.dist_eq] using hx_dist
    rw [dist_zero_right]
    dsimp only [F]
    rw [ite_eq_right hx0.ne']
    have hpow2 : x ^ (2 * k + 1) * x = x ^ (2 * k + 2) := by
      conv_lhs => rhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx0, show (2 * k + 1 : ℝ) + 1 = 2 * k + 2 by ring]
    have h1 : ‖((x ^ (2 * k + 1) : ℝ) : ℂ) * u x * v x‖ ≤ (M + 1) * x ^ (2 * k + 2) := by
      rw [mul_assoc, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
      calc x ^ (2 * k + 1) * ‖u x * v x‖
          ≤ x ^ (2 * k + 1) * (M * x) := by gcongr; exact hM x hx0
        _ = M * (x ^ (2 * k + 1) * x) := by ring
        _ = M * x ^ (2 * k + 2) := by rw [hpow2]
        _ ≤ (M + 1) * x ^ (2 * k + 2) := by
            gcongr; linarith
    refine h1.trans_lt ?_
    have hpos_rhs : 0 ≤ (M + 1) * x ^ (2 * k + 2) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hx0.le _)
    simpa [Real.norm_of_nonneg hpos_rhs] using hδ hx_ioi hx_dist'
  have hderiv_Ioi : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt F (F' x) x := by
    intro x hx
    have hx0 : 0 < x := mem_Ioi.mp hx
    have hev : F =ᶠ[𝓝 x] fun y : ℝ ↦ ((y ^ (2 * k + 1) : ℝ) : ℂ) * u y * v y := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact ite_eq_right (mem_Ioi.mp hy).ne'
    have hpow_deriv : HasDerivAt (fun y : ℝ ↦ ((y ^ (2 * k + 1) : ℝ) : ℂ))
        (((2 * k + 1 : ℝ) * x ^ (2 * k) : ℝ) : ℂ) x := by
      have h1 := (Real.hasDerivAt_rpow_const (p := 2 * k + 1) (Or.inl hx0.ne')).ofReal_comp
      exact h1.congr_deriv (by simp [show (2 * k + 1 : ℝ) - 1 = 2 * k by ring])
    have hmul_deriv := (hpow_deriv.mul u.differentiableAt.hasDerivAt).mul
      (hv.differentiable one_ne_zero x).hasDerivAt
    refine (hmul_deriv.congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [F']
    have hxpow : x ^ (2 * k + 1) = x ^ (2 * k) * x := by
      rw [Real.rpow_add hx0, Real.rpow_one]
    have hcx : c * dunklWeight1D k x = x ^ (2 * k + 1) := by
      rw [dunklWeight1D_of_pos hx0]
      dsimp only [c]
      field_simp [hΓ.ne', (Real.rpow_pos_of_pos zero_lt_two k).ne']
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← Complex.ofReal_mul, hcx, hxpow,
      dunklDiffOp_of_ne_zero k u hx0.ne', dunklDiffOp_of_ne_zero k v hx0.ne']
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    rcases hopp with h1 | h2
    · obtain ⟨hue, hvo⟩ := h1 x
      rw [hue, hvo]
      push_cast
      field_simp [hxc]
      ring
    · obtain ⟨huo, hve⟩ := h2 x
      rw [huo, hve]
      push_cast
      field_simp [hxc]
      ring
  have hsum_int : Integrable (fun x : ℝ ↦ dunklDiffOp k u x * v x + u x * dunklDiffOp k v x)
      (dunklMeasure1D k) := by
    have h1 : Integrable (fun x : ℝ ↦ dunklDiffOp k u x * v x) (dunklMeasure1D k) := by
      simpa only [dunklDiffOpCLM_apply] using
        integrable_mul_bounded_dunklMeasure1D hk (dunklDiffOpCLM k u)
          ((ContDiff.continuous hv).aestronglyMeasurable) C₀ hv₀
    have h2 : Integrable (fun x : ℝ ↦ u x * dunklDiffOp k v x) (dunklMeasure1D k) :=
      integrable_mul_bounded_dunklMeasure1D hk u (aestronglyMeasurable_dunklDiffOp hv)
        (2 * (k + 1) * C₁) (norm_dunklDiffOp_le_of_bounded_deriv k hk hv hv₁)
    exact h1.add h2
  have hF'_int : IntegrableOn F' (Set.Ioi 0) volume := by
    have hint_wd : Integrable
        (fun x : ℝ ↦ dunklDiffOp k u x * v x + u x * dunklDiffOp k v x)
        ((dunklMeasure1D k).restrict (Set.Ioi 0)) := hsum_int.integrableOn
    rw [dunklMeasure1D_def, restrict_withDensity measurableSet_Ioi] at hint_wd
    have hint_smul : IntegrableOn
        (fun x : ℝ ↦ (ENNReal.ofReal (dunklWeight1D k x)).toReal •
          (dunklDiffOp k u x * v x + u x * dunklDiffOp k v x))
        (Set.Ioi 0) volume :=
      (integrable_withDensity_iff_integrable_smul'
        (measurable_dunklWeight1D k).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp hint_wd
    have hint_mul : IntegrableOn
        (fun x : ℝ ↦ (c : ℂ) * ((ENNReal.ofReal (dunklWeight1D k x)).toReal •
          (dunklDiffOp k u x * v x + u x * dunklDiffOp k v x)))
        (Set.Ioi 0) volume := hint_smul.const_mul (c : ℂ)
    refine hint_mul.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only [F']
    rw [Complex.real_smul, ENNReal.toReal_ofReal (dunklWeight1D_nonneg hk x)]
  have hF_top : Tendsto F atTop (𝓝 0) := by
    let N : ℕ := Nat.ceil (2 * k + 2)
    have hN : 2 * k + 2 ≤ (N : ℝ) := Nat.le_ceil _
    have htend_inv : Tendsto (fun x : ℝ ↦ (SchwartzMap.seminorm ℝ N 0 u * C₀) * x⁻¹)
        atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.const_mul (SchwartzMap.seminorm ℝ N 0 u * C₀))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_inv
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
    have hx0 : 0 < x := by linarith
    dsimp only [F]
    rw [ite_eq_right hx0.ne', mul_assoc, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), norm_mul]
    have hpow_le : x ^ (2 * k + 1) ≤ x⁻¹ * x ^ (N : ℝ) := by
      rw [← Real.rpow_neg_one x, ← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hsem : x ^ (N : ℝ) * ‖u x‖ ≤ SchwartzMap.seminorm ℝ N 0 u := by
      have h := u.le_seminorm' ℝ N 0 x
      rw [abs_of_pos hx0, iteratedDeriv_zero, ← Real.rpow_natCast] at h
      exact h
    calc x ^ (2 * k + 1) * (‖u x‖ * ‖v x‖)
        ≤ (x⁻¹ * x ^ (N : ℝ)) * (‖u x‖ * C₀) := by gcongr; exact hv₀ x
      _ = (x ^ (N : ℝ) * ‖u x‖) * C₀ * x⁻¹ := by ring
      _ ≤ (SchwartzMap.seminorm ℝ N 0 u * C₀) * x⁻¹ := by gcongr
  have hIoi_zero : ∫ x in Set.Ioi (0 : ℝ), F' x = 0 := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont_within hderiv_Ioi hF'_int hF_top
    simpa [hF0] using h
  have hneg_prod : ∀ x : ℝ,
      dunklDiffOp k u (-x) * v (-x) + u (-x) * dunklDiffOp k v (-x) =
        dunklDiffOp k u x * v x + u x * dunklDiffOp k v x := by
    intro x
    rcases hopp with h1 | h2
    · have hu_eq : (fun y : ℝ ↦ u (-y)) = u := funext fun y ↦ (h1 y).1
      have hTu : dunklDiffOp k u (-x) = -dunklDiffOp k u x := by
        have h := dunklDiffOp_neg k u x
        rw [hu_eq] at h
        exact neg_eq_iff_eq_neg.mp h.symm
      have hv_eq : (fun y : ℝ ↦ v (-y)) = fun y ↦ -v y := funext fun y ↦ (h1 y).2
      have hTv_neg : dunklDiffOp k (fun y ↦ -v y) x = -dunklDiffOp k v x := by
        by_cases hx0 : x = 0
        · subst hx0; simp
        · simp [hx0]; ring
      have hTv : dunklDiffOp k v (-x) = dunklDiffOp k v x := by
        have h := dunklDiffOp_neg k v x
        rw [hv_eq, hTv_neg] at h
        exact neg_inj.mp h.symm
      rw [hTu, (h1 x).2, (h1 x).1, hTv]
      ring
    · have hu_eq : (fun y : ℝ ↦ u (-y)) = fun y ↦ -u y := funext fun y ↦ (h2 y).1
      have hTu_neg : dunklDiffOp k (fun y ↦ -u y) x = -dunklDiffOp k u x := by
        by_cases hx0 : x = 0
        · subst hx0; simp
        · simp [hx0]; ring
      have hTu : dunklDiffOp k u (-x) = dunklDiffOp k u x := by
        have h := dunklDiffOp_neg k u x
        rw [hu_eq, hTu_neg] at h
        exact neg_inj.mp h.symm
      have hv_eq : (fun y : ℝ ↦ v (-y)) = v := funext fun y ↦ (h2 y).2
      have hTv : dunklDiffOp k v (-x) = -dunklDiffOp k v x := by
        have h := dunklDiffOp_neg k v x
        rw [hv_eq] at h
        exact neg_eq_iff_eq_neg.mp h.symm
      rw [hTu, (h2 x).2, (h2 x).1, hTv]
      ring
  have hint_full : ∫ x, (dunklDiffOp k u x * v x + u x * dunklDiffOp k v x)
      ∂(dunklMeasure1D k) = 0 := by
    rw [integral_dunklMeasure1D_eq_setIntegral_Ioi hk hsum_int]
    have hcongr : ∫ x in Set.Ioi (0 : ℝ), (dunklWeight1D k x : ℂ) *
        ((dunklDiffOp k u x * v x + u x * dunklDiffOp k v x) +
         (dunklDiffOp k u (-x) * v (-x) + u (-x) * dunklDiffOp k v (-x))) =
        ∫ x in Set.Ioi (0 : ℝ), ((2 : ℂ) * (c : ℂ)⁻¹) * F' x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [hneg_prod x]
      dsimp only [F']
      have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
      field_simp [hcc]
      ring
    simp only [Complex.real_smul]
    rw [hcongr, integral_const_mul, hIoi_zero, mul_zero]
  have h1' : Integrable (fun x : ℝ ↦ dunklDiffOp k u x * v x) (dunklMeasure1D k) := by
    simpa only [dunklDiffOpCLM_apply] using
      integrable_mul_bounded_dunklMeasure1D hk (dunklDiffOpCLM k u)
        ((ContDiff.continuous hv).aestronglyMeasurable) C₀ hv₀
  have h2' : Integrable (fun x : ℝ ↦ u x * dunklDiffOp k v x) (dunklMeasure1D k) :=
    integrable_mul_bounded_dunklMeasure1D hk u (aestronglyMeasurable_dunklDiffOp hv)
      (2 * (k + 1) * C₁) (norm_dunklDiffOp_le_of_bounded_deriv k hk hv hv₁)
  rw [integral_add h1' h2'] at hint_full
  exact eq_neg_of_add_eq_zero_left hint_full

/-- **General integration by parts for `dunklDiffOp`**: for `-1 / 2 ≤ k`, `f : 𝓢(ℝ, ℂ)`, and any
`C¹` function `g : ℝ → ℂ` with bounded value and bounded first derivative,
`∫ x, dunklDiffOp k f x * g x ∂(dunklMeasure1D k) =
  -∫ x, f x * dunklDiffOp k g x ∂(dunklMeasure1D k)`. -/
theorem integral_dunklDiffOp_mul_of_bounded_deriv {k : ℝ} (hk : -1 / 2 ≤ k)
    (f : 𝓢(ℝ, ℂ)) {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g)
    {C₀ C₁ : ℝ} (hg₀ : ∀ x : ℝ, ‖g x‖ ≤ C₀) (hg₁ : ∀ x : ℝ, ‖deriv g x‖ ≤ C₁) :
    ∫ x, dunklDiffOp k f x * g x ∂(dunklMeasure1D k) =
      -∫ x, f x * dunklDiffOp k g x ∂(dunklMeasure1D k) := by
  let fe : 𝓢(ℝ, ℂ) := (1 / 2 : ℂ) • (f + negSchwartzCLM f)
  let fo : 𝓢(ℝ, ℂ) := (1 / 2 : ℂ) • (f - negSchwartzCLM f)
  let ge : ℝ → ℂ := fun x ↦ (g x + g (-x)) / 2
  let go : ℝ → ℂ := fun x ↦ (g x - g (-x)) / 2
  have hfe_even : ∀ x : ℝ, fe (-x) = fe x := fun x ↦ by
    change (1 / 2 : ℂ) * (f (-x) + f (-(-x))) = (1 / 2 : ℂ) * (f x + f (-x))
    rw [neg_neg, add_comm]
  have hfo_odd : ∀ x : ℝ, fo (-x) = -fo x := fun x ↦ by
    change (1 / 2 : ℂ) * (f (-x) - f (-(-x))) = -((1 / 2 : ℂ) * (f x - f (-x)))
    rw [neg_neg]
    ring
  have hge_even : ∀ x : ℝ, ge (-x) = ge x := fun x ↦ by simp only [ge, neg_neg, add_comm]
  have hgo_odd : ∀ x : ℝ, go (-x) = -go x := fun x ↦ by simp only [go, neg_neg]; ring
  have hge_cd : ContDiff ℝ 1 ge := (hg.add (hg.comp contDiff_neg)).div_const 2
  have hgo_cd : ContDiff ℝ 1 go := (hg.sub (hg.comp contDiff_neg)).div_const 2
  have hge₀ : ∀ x : ℝ, ‖ge x‖ ≤ C₀ := fun x ↦ by
    calc ‖(g x + g (-x)) / 2‖
        = ‖g x + g (-x)‖ / 2 := by rw [norm_div, RCLike.norm_ofNat]
      _ ≤ (‖g x‖ + ‖g (-x)‖) / 2 := by gcongr; exact norm_add_le _ _
      _ ≤ (C₀ + C₀) / 2 := by gcongr <;> exact hg₀ _
      _ = C₀ := by ring
  have hgo₀ : ∀ x : ℝ, ‖go x‖ ≤ C₀ := fun x ↦ by
    calc ‖(g x - g (-x)) / 2‖
        = ‖g x - g (-x)‖ / 2 := by rw [norm_div, RCLike.norm_ofNat]
      _ ≤ (‖g x‖ + ‖g (-x)‖) / 2 := by gcongr; exact norm_sub_le _ _
      _ ≤ (C₀ + C₀) / 2 := by gcongr <;> exact hg₀ _
      _ = C₀ := by ring
  have hg_diff : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hge₁ : ∀ x : ℝ, ‖deriv ge x‖ ≤ C₁ := fun x ↦ by
    have hd : deriv ge x = (deriv g x - deriv g (-x)) / 2 := by
      have hneg : HasDerivAt (fun y : ℝ ↦ g (-y)) (-deriv g (-x)) x :=
        ((hg_diff (-x)).hasDerivAt.scomp x (hasDerivAt_neg x)).congr_deriv
          (by simp only [neg_smul, one_smul])
      simpa [ge, sub_eq_add_neg] using (((hg_diff x).hasDerivAt.add hneg).div_const 2).deriv
    rw [hd, norm_div, RCLike.norm_ofNat]
    calc ‖deriv g x - deriv g (-x)‖ / 2
        ≤ (‖deriv g x‖ + ‖deriv g (-x)‖) / 2 := by gcongr; exact norm_sub_le _ _
      _ ≤ (C₁ + C₁) / 2 := by gcongr <;> exact hg₁ _
      _ = C₁ := by ring
  have hgo₁ : ∀ x : ℝ, ‖deriv go x‖ ≤ C₁ := fun x ↦ by
    have hd : deriv go x = (deriv g x + deriv g (-x)) / 2 := by
      have hneg : HasDerivAt (fun y : ℝ ↦ g (-y)) (-deriv g (-x)) x :=
        ((hg_diff (-x)).hasDerivAt.scomp x (hasDerivAt_neg x)).congr_deriv
          (by simp only [neg_smul, one_smul])
      simpa [go, sub_eq_add_neg, neg_neg] using
        (((hg_diff x).hasDerivAt.sub hneg).div_const 2).deriv
    rw [hd, norm_div, RCLike.norm_ofNat]
    calc ‖deriv g x + deriv g (-x)‖ / 2
        ≤ (‖deriv g x‖ + ‖deriv g (-x)‖) / 2 := by gcongr; exact norm_add_le _ _
      _ ≤ (C₁ + C₁) / 2 := by gcongr <;> exact hg₁ _
      _ = C₁ := by ring
  have hee : ∫ x, dunklDiffOp k fe x * ge x ∂(dunklMeasure1D k) = 0 := by
    refine integral_odd_dunklMeasure1D k fun x ↦ ?_
    have hT : dunklDiffOp k fe (-x) = -dunklDiffOp k fe x := by
      have h := dunklDiffOp_neg k fe x
      have hfn : (fun y : ℝ ↦ fe (-y)) = fe := funext hfe_even
      rw [hfn] at h
      exact neg_eq_iff_eq_neg.mp h.symm
    rw [hT, hge_even, neg_mul]
  have hoo : ∫ x, dunklDiffOp k fo x * go x ∂(dunklMeasure1D k) = 0 := by
    refine integral_odd_dunklMeasure1D k fun x ↦ ?_
    have hT : dunklDiffOp k fo (-x) = dunklDiffOp k fo x := by
      have h := dunklDiffOp_neg k fo x
      have hfn : (fun y : ℝ ↦ fo (-y)) = ⇑(-fo) := funext hfo_odd
      have hneg_op : dunklDiffOp k ⇑(-fo) x = -dunklDiffOp k fo x := by
        rw [← dunklDiffOpCLM_apply k (-fo), (dunklDiffOpCLM k).map_neg]
        change -(dunklDiffOpCLM k fo x) = -dunklDiffOp k fo x
        rw [dunklDiffOpCLM_apply]
      rw [hfn, hneg_op] at h
      exact neg_inj.mp h.symm
    rw [hT, hgo_odd, mul_neg]
  have hee' : ∫ x, fe x * dunklDiffOp k ge x ∂(dunklMeasure1D k) = 0 := by
    refine integral_odd_dunklMeasure1D k fun x ↦ ?_
    have hT : dunklDiffOp k ge (-x) = -dunklDiffOp k ge x := by
      have h := dunklDiffOp_neg k ge x
      have hfn : (fun y : ℝ ↦ ge (-y)) = ge := funext hge_even
      rw [hfn] at h
      exact neg_eq_iff_eq_neg.mp h.symm
    rw [hfe_even, hT, mul_neg]
  have hoo' : ∫ x, fo x * dunklDiffOp k go x ∂(dunklMeasure1D k) = 0 := by
    refine integral_odd_dunklMeasure1D k fun x ↦ ?_
    have hT : dunklDiffOp k go (-x) = dunklDiffOp k go x := by
      have h := dunklDiffOp_neg k go x
      have hgn : (fun y ↦ go (-y)) = fun y ↦ -go y := funext hgo_odd
      have hneg_op : dunklDiffOp k (fun y ↦ -go y) x = -dunklDiffOp k go x := by
        by_cases hx0 : x = 0
        · subst hx0
          simp
        · simp [hx0]; ring
      rw [hgn, hneg_op] at h
      exact neg_inj.mp h.symm
    rw [hfo_odd, hT, neg_mul]
  have heo := integral_dunklDiffOp_mul_opposite_parity hk fe hgo_cd hgo₀ hgo₁
    (Or.inl fun x ↦ ⟨hfe_even x, hgo_odd x⟩)
  have hoe := integral_dunklDiffOp_mul_opposite_parity hk fo hge_cd hge₀ hge₁
    (Or.inr fun x ↦ ⟨hfo_odd x, hge_even x⟩)
  have hf_split : f = fe + fo := by
    ext x
    change f x = (1 / 2 : ℂ) * (f x + f (-x)) + (1 / 2 : ℂ) * (f x - f (-x))
    ring
  have hg_split : ∀ x : ℝ, g x = ge x + go x := fun x ↦ by dsimp only [ge, go]; ring
  have hTf_split : ∀ x : ℝ, dunklDiffOp k f x = dunklDiffOp k fe x + dunklDiffOp k fo x := by
    intro x
    rw [← dunklDiffOpCLM_apply k f, hf_split, (dunklDiffOpCLM k).map_add]
    change dunklDiffOpCLM k fe x + dunklDiffOpCLM k fo x =
      dunklDiffOp k fe x + dunklDiffOp k fo x
    rw [dunklDiffOpCLM_apply, dunklDiffOpCLM_apply]
  have hTg_split : ∀ x : ℝ, dunklDiffOp k g x = dunklDiffOp k ge x + dunklDiffOp k go x := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      have hd : deriv g 0 = deriv ge 0 + deriv go 0 := by
        have hfn : (g : ℝ → ℂ) = ge + go := funext hg_split
        rw [hfn, deriv_add (hge_cd.differentiable one_ne_zero 0)
          (hgo_cd.differentiable one_ne_zero 0)]
      simp only [dunklDiffOp_zero, hd]
      ring
    · have hd : deriv g x = deriv ge x + deriv go x := by
        have hfn : (g : ℝ → ℂ) = ge + go := funext hg_split
        rw [hfn, deriv_add (hge_cd.differentiable one_ne_zero x)
          (hgo_cd.differentiable one_ne_zero x)]
      simp only [dunklDiffOp_of_ne_zero k _ hx0, hd, hg_split x, hg_split (-x)]
      ring
  have hint_prod : ∀ (u : 𝓢(ℝ, ℂ)) (v : ℝ → ℂ) (hv : Continuous v)
      {B : ℝ} (hvB : ∀ x : ℝ, ‖v x‖ ≤ B),
      Integrable (fun x : ℝ ↦ u x * v x) (dunklMeasure1D k) := fun u v hv B hvB ↦
    integrable_mul_bounded_dunklMeasure1D hk u hv.aestronglyMeasurable B hvB
  have hint_Tprod : ∀ (u : 𝓢(ℝ, ℂ)) (v : ℝ → ℂ) (hv : ContDiff ℝ 1 v)
      (C₁v : ℝ) (hv1 : ∀ x : ℝ, ‖deriv v x‖ ≤ C₁v),
      Integrable (fun x : ℝ ↦ u x * dunklDiffOp k v x) (dunklMeasure1D k) := fun u v hv C₁v hv1 ↦
    integrable_mul_bounded_dunklMeasure1D hk u (aestronglyMeasurable_dunklDiffOp hv)
      (2 * (k + 1) * C₁v) (norm_dunklDiffOp_le_of_bounded_deriv k hk hv hv1)
  have hLHS : ∫ x, dunklDiffOp k f x * g x ∂(dunklMeasure1D k) =
      (∫ x, dunklDiffOp k fe x * ge x ∂(dunklMeasure1D k) +
       ∫ x, dunklDiffOp k fe x * go x ∂(dunklMeasure1D k)) +
      (∫ x, dunklDiffOp k fo x * ge x ∂(dunklMeasure1D k) +
       ∫ x, dunklDiffOp k fo x * go x ∂(dunklMeasure1D k)) := by
    have hfee : Integrable (fun x : ℝ ↦ dunklDiffOp k fe x * ge x) (dunklMeasure1D k) := by
      simpa only [dunklDiffOpCLM_apply] using
        hint_prod (dunklDiffOpCLM k fe) ge hge_cd.continuous hge₀
    have hfeo : Integrable (fun x : ℝ ↦ dunklDiffOp k fe x * go x) (dunklMeasure1D k) := by
      simpa only [dunklDiffOpCLM_apply] using
        hint_prod (dunklDiffOpCLM k fe) go hgo_cd.continuous hgo₀
    have hfoe : Integrable (fun x : ℝ ↦ dunklDiffOp k fo x * ge x) (dunklMeasure1D k) := by
      simpa only [dunklDiffOpCLM_apply] using
        hint_prod (dunklDiffOpCLM k fo) ge hge_cd.continuous hge₀
    have hfoo : Integrable (fun x : ℝ ↦ dunklDiffOp k fo x * go x) (dunklMeasure1D k) := by
      simpa only [dunklDiffOpCLM_apply] using
        hint_prod (dunklDiffOpCLM k fo) go hgo_cd.continuous hgo₀
    calc ∫ x, dunklDiffOp k f x * g x ∂(dunklMeasure1D k)
        = ∫ x, (dunklDiffOp k fe x * ge x + dunklDiffOp k fe x * go x) +
            (dunklDiffOp k fo x * ge x + dunklDiffOp k fo x * go x) ∂(dunklMeasure1D k) := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [hTf_split x, hg_split x]
          ring
      _ = ∫ x, dunklDiffOp k fe x * ge x + dunklDiffOp k fe x * go x ∂(dunklMeasure1D k) +
            ∫ x, dunklDiffOp k fo x * ge x + dunklDiffOp k fo x * go x ∂(dunklMeasure1D k) :=
          integral_add (hfee.add hfeo) (hfoe.add hfoo)
      _ = (∫ x, dunklDiffOp k fe x * ge x ∂(dunklMeasure1D k) +
             ∫ x, dunklDiffOp k fe x * go x ∂(dunklMeasure1D k)) +
            (∫ x, dunklDiffOp k fo x * ge x ∂(dunklMeasure1D k) +
             ∫ x, dunklDiffOp k fo x * go x ∂(dunklMeasure1D k)) :=
          congr_arg₂ (· + ·) (integral_add hfee hfeo) (integral_add hfoe hfoo)
  have hRHS : ∫ x, f x * dunklDiffOp k g x ∂(dunklMeasure1D k) =
      (∫ x, fe x * dunklDiffOp k ge x ∂(dunklMeasure1D k) +
       ∫ x, fe x * dunklDiffOp k go x ∂(dunklMeasure1D k)) +
      (∫ x, fo x * dunklDiffOp k ge x ∂(dunklMeasure1D k) +
       ∫ x, fo x * dunklDiffOp k go x ∂(dunklMeasure1D k)) := by
    calc ∫ x, f x * dunklDiffOp k g x ∂(dunklMeasure1D k)
        = ∫ x, (fe x * dunklDiffOp k ge x + fe x * dunklDiffOp k go x) +
            (fo x * dunklDiffOp k ge x + fo x * dunklDiffOp k go x) ∂(dunklMeasure1D k) := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          have hfx : f x = fe x + fo x := by rw [hf_split]; rfl
          dsimp only
          rw [hfx, hTg_split x]
          ring
      _ = ∫ x, fe x * dunklDiffOp k ge x + fe x * dunklDiffOp k go x ∂(dunklMeasure1D k) +
            ∫ x, fo x * dunklDiffOp k ge x + fo x * dunklDiffOp k go x ∂(dunklMeasure1D k) :=
          integral_add
            ((hint_Tprod fe ge hge_cd C₁ hge₁).add (hint_Tprod fe go hgo_cd C₁ hgo₁))
            ((hint_Tprod fo ge hge_cd C₁ hge₁).add (hint_Tprod fo go hgo_cd C₁ hgo₁))
      _ = (∫ x, fe x * dunklDiffOp k ge x ∂(dunklMeasure1D k) +
             ∫ x, fe x * dunklDiffOp k go x ∂(dunklMeasure1D k)) +
            (∫ x, fo x * dunklDiffOp k ge x ∂(dunklMeasure1D k) +
             ∫ x, fo x * dunklDiffOp k go x ∂(dunklMeasure1D k)) :=
          congr_arg₂ (· + ·)
            (integral_add (hint_Tprod fe ge hge_cd C₁ hge₁) (hint_Tprod fe go hgo_cd C₁ hgo₁))
            (integral_add (hint_Tprod fo ge hge_cd C₁ hge₁) (hint_Tprod fo go hgo_cd C₁ hgo₁))
  rw [hLHS, hRHS, hee, hoo, hee', hoo', heo, hoe]
  ring

/-- **Integration by parts on `𝓢(ℝ, ℂ)`**: for `-1 / 2 ≤ k` and `f, g : 𝓢(ℝ, ℂ)`,
`∫ x, dunklDiffOp k f x * g x ∂(dunklMeasure1D k) =
  -∫ x, f x * dunklDiffOp k g x ∂(dunklMeasure1D k)`. -/
theorem integral_dunklDiffOp_mul_dunklMeasure1D {k : ℝ} (hk : -1 / 2 ≤ k)
    (f g : 𝓢(ℝ, ℂ)) :
    ∫ x, dunklDiffOp k f x * g x ∂(dunklMeasure1D k) =
      -∫ x, f x * dunklDiffOp k g x ∂(dunklMeasure1D k) :=
  integral_dunklDiffOp_mul_of_bounded_deriv hk f (g.smooth 1)
    (fun x ↦ by simpa using g.le_seminorm' ℝ 0 0 x)
    (fun x ↦ by simpa using g.le_seminorm' ℝ 0 1 x)

end MeasureTheory
