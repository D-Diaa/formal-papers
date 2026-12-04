module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.NavierStokesBilinear
public import PaperLib.Analysis.UpperHalfSpaceCarleson.NavierStokesLower

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Full Second-Iterate Lower Bound and Mild-Solution Bridge for Norm Inflation

This module combines the driving `(0, 0, 1)` lower bound from `NavierStokesLower` with
`r`-independent upper bounds on the remaining eight Oseen–Duhamel terms at `t_* = 1 / 2`, and
bridges Hermitian `WienerPath` fixed points of `weightedOseenBilinear` to genuine jointly continuous
physical-space mild Navier–Stokes solutions (`\label{thm:uhc-ns-well-ill-posed}`(ii)):

1. **`r`-independent upper bounds at `t_* = 1 / 2` and combined second-iterate lower bound**:
   splitting `(0, 1 / 2)` at `s = 1 / 4` bounds the eight non-driving Oseen–Duhamel terms of
   `U₂(1/2, 0)` and proves `eval_weightedOseenBilinear_inflationLinearPath_half_lower`.
2. **Physical-space mild-solution bridge**: unweighting any Hermitian `WienerPath` fixed point
   `Y = weightedOseenBilinear hβ (U₁ + Y) (U₁ + Y)` produces a jointly continuous physical-space
   mild Navier–Stokes solution `unweightedVelocity hβ (U₁ + Y)` on `ℝ³ × (0, 1)` for initial datum
   `inflationDataVec α₀ γ hβ r`.

## Main declarations

* `MeasureTheory.norm_inflationLinearPath_half_zero_le`
* `MeasureTheory.norm_weightedOseenTerm_002_half_le`
* `MeasureTheory.eval_weightedOseenBilinear_inflationLinearPath_half_lower`
* `MeasureTheory.unweightedVelocity`
* `MeasureTheory.unweightedVelocity_apply`
* `MeasureTheory.continuous_uncurry_unweightedVelocity_coord`
* `MeasureTheory.isMildNavierStokesSolution_unweightedVelocity`
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open PaperLib.Analysis.UpperHalfSpaceCarleson
open scoped Convolution ENNReal FourierTransform NNReal Pointwise Real RealInnerProductSpace
  SchwartzMap

namespace MeasureTheory

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. `r`-independent upper bounds at `t_* = 1 / 2` and combined second-iterate lower bound -/

section HalfTimeBounds

private lemma sum_shellFreq_exp_quarter_le (r : ℕ) {s : ℝ} (hs : 1 / 4 ≤ s) :
    ∑ m ∈ Finset.range r, shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2)) ≤ 1 := by
  have hterm (m : ℕ) : shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2)) ≤
      (shellFreq m)⁻¹ := by
    rw [Real.exp_neg, ← div_eq_mul_inv, ← one_div,
      div_le_div_iff₀ (Real.exp_pos _) (shellFreq_pos m)]
    have hadd := Real.add_one_le_exp (Real.pi ^ 2 * s * shellFreq m ^ 2)
    have hpi : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have h1 : (2 : ℝ) * shellFreq m ^ 2 ≤ Real.pi ^ 2 * s * shellFreq m ^ 2 := by
      have hps : (2 : ℝ) ≤ Real.pi ^ 2 * s := by nlinarith
      exact mul_le_mul_of_nonneg_right hps (sq_nonneg _)
    have hsq : shellFreq m * shellFreq m = shellFreq m ^ 2 := (sq _).symm
    nlinarith [sq_nonneg (shellFreq m)]
  exact (Finset.sum_le_sum fun m _ ↦ hterm m).trans (sum_inv_shellFreq_le r)

private lemma sum_exp_quarter_le (r : ℕ) {s : ℝ} (hs : 1 / 4 ≤ s) :
    ∑ m ∈ Finset.range r, Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2)) ≤ 1 :=
  (Finset.sum_le_sum fun m _ ↦ le_mul_of_one_le_left (Real.exp_pos _).le
    (by linarith [four_le_shellFreq m])).trans (sum_shellFreq_exp_quarter_le r hs)

private lemma norm_inflationLinearPath_zero_at_le {α₀ γ β : ℝ} (hα₀ : 0 ≤ α₀)
    (hβ : 1 ≤ β) (r : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    ‖inflationLinearPath α₀ γ (lt_of_lt_of_le zero_lt_one hβ) r t 0‖ ≤
      α₀ * gaussExpWeightConst *
        (3 * (∑ m ∈ Finset.range r,
          shellFreq m * Real.exp (-(Real.pi ^ 2 * t.1 * shellFreq m ^ 2))) + 8 * β⁻¹) := by
  have hβ0 : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hψ_nn (u : ℝ) : 0 ≤ u * ∑ m ∈ Finset.range r,
      (gauss1D β (u - shellFreq m) - gauss1D β (u + shellFreq m)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_nonneg fun m _ ↦ mul_gauss1D_sub_gauss1D_nonneg hβ0 (shellFreq_pos m).le u
  set f₂ : ℝ → ℝ := fun u ↦ Real.exp (-(4 * Real.pi ^ 2 * t.1 * u ^ 2)) *
    (u * ∑ m ∈ Finset.range r, (gauss1D β (u - shellFreq m) - gauss1D β (u + shellFreq m)))
  rw [inflationLinearPath_apply, L1.norm_eq_integral_norm]
  have hnorm_eq : ∫ ξ : E3, ‖(inflationLinearLp α₀ γ hβ0 r t 0 : E3 → ℂ) ξ‖ =
      ∫ ξ : E3, ‖inflationLinearFun α₀ γ hβ0 r t.1 0 ξ‖ :=
    integral_congr_ae ((coeFn_inflationLinearLp α₀ γ hβ0 r t 0).mono fun ξ hξ ↦ by
      dsimp only; rw [hξ])
  rw [hnorm_eq]
  have hpt (ξ : E3) : ‖inflationLinearFun α₀ γ hβ0 r t.1 0 ξ‖ ≤
      α₀ * ((Real.exp (2 * β * |ξ 0|) * gauss1D β (ξ 0)) * gauss1D 1 (ξ 1) * f₂ (ξ 2)) := by
    rw [inflationLinearFun_apply]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      inflationFreqSchwartz_zero_apply, Complex.norm_real, Real.norm_eq_abs]
    have hprod_nn : 0 ≤ α₀ * (gauss1D β (ξ 0) * gauss1D 1 (ξ 1)) *
        (ξ 2 * ∑ m ∈ Finset.range r,
          (gauss1D β (ξ 2 - shellFreq m) - gauss1D β (ξ 2 + shellFreq m))) :=
      mul_nonneg (mul_nonneg hα₀ (mul_nonneg (gauss1D_nonneg hβ0.le _)
        (gauss1D_nonneg zero_le_one _))) (hψ_nn (ξ 2))
    rw [show α₀ * ξ 2 * (gauss1D β (ξ 0) * gauss1D 1 (ξ 1) *
          ∑ m ∈ Finset.range r, (gauss1D β (ξ 2 - shellFreq m) - gauss1D β (ξ 2 + shellFreq m))) =
        α₀ * (gauss1D β (ξ 0) * gauss1D 1 (ξ 1)) *
          (ξ 2 * ∑ m ∈ Finset.range r,
            (gauss1D β (ξ 2 - shellFreq m) - gauss1D β (ξ 2 + shellFreq m))) by ring,
      abs_of_nonneg hprod_nn]
    have hexp : Real.exp ((2 - t.1) * β * |ξ 0| - 4 * Real.pi ^ 2 * t.1 * ‖ξ‖ ^ 2) ≤
        Real.exp (2 * β * |ξ 0|) * Real.exp (-(4 * Real.pi ^ 2 * t.1 * ξ 2 ^ 2)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hnorm : ξ 2 ^ 2 ≤ ‖ξ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
      have h1 : 0 ≤ t.1 * β * |ξ 0| := by positivity [t.2.1]
      have h2 := mul_le_mul_of_nonneg_left hnorm
        (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4) (sq_nonneg Real.pi)) t.2.1)
      linarith
    exact (mul_le_mul_of_nonneg_right hexp hprod_nn).trans_eq (by dsimp only [f₂]; ring)
  have hdom := (integrable_euclideanSpace_fin3_prod (integrable_exp_two_mul_gauss1D hβ0)
    (integrable_gauss1D one_pos) (integrable_f2_aux hβ0 t.2.1 r)).const_mul α₀
  refine (integral_mono (integrable_inflationLinearFun α₀ γ hβ0 t.2.1 r 0).norm hdom hpt).trans ?_
  rw [integral_const_mul, integral_euclideanSpace_fin3_prod
    (fun x₀ ↦ Real.exp (2 * β * |x₀|) * gauss1D β x₀) (fun x₁ ↦ gauss1D 1 x₁) f₂,
    integral_exp_mul_gauss1D hβ0, integral_gauss1D one_pos, mul_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (integral_f2_le hβ r t.2.1)
    (mul_nonneg hα₀ gaussExpWeightConst_pos.le)

private lemma norm_inflationLinearPath_two_at_le {α₀ γ β : ℝ} (hα₀ : 0 ≤ α₀) (hγ0 : 0 ≤ γ)
    (hβ : 1 ≤ β) (r : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    ‖inflationLinearPath α₀ γ (lt_of_lt_of_le zero_lt_one hβ) r t 2‖ ≤
      α₀ * (β⁻¹ * gaussAbsExpWeightConst + 2 * γ * gaussExpWeightConst) *
        (2 * (∑ m ∈ Finset.range r, Real.exp (-(Real.pi ^ 2 * t.1 * shellFreq m ^ 2))) +
          4 * β⁻¹) := by
  have hβ0 : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hint_sh (k : ℝ) : Integrable (fun u : ℝ ↦
      Real.exp (-(4 * Real.pi ^ 2 * t.1 * u ^ 2)) * gauss1D β (u - k)) volume :=
    ((integrable_gauss1D hβ0).comp_sub_right k).mono'
      (by simp_rw [gauss1D_def]; fun_prop : Continuous fun u : ℝ ↦
        Real.exp (-(4 * Real.pi ^ 2 * t.1 * u ^ 2)) * gauss1D β (u - k)).aestronglyMeasurable
      (.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (gauss1D_nonneg hβ0.le _))]
        exact mul_le_of_le_one_left (gauss1D_nonneg hβ0.le _)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity [t.2.1]))))
  have hint_m (m : ℕ) : Integrable (fun u : ℝ ↦
      Real.exp (-(4 * Real.pi ^ 2 * t.1 * u ^ 2)) * gauss1D β (u - shellFreq m) +
      Real.exp (-(4 * Real.pi ^ 2 * t.1 * u ^ 2)) * gauss1D β (u + shellFreq m)) volume :=
    (hint_sh (shellFreq m)).add ((hint_sh (-shellFreq m)).congr
      (.of_forall fun _ ↦ by simp [sub_neg_eq_add]))
  set gPlain : ℝ → ℝ := fun u ↦ ∑ m ∈ Finset.range r,
    (Real.exp (-(4 * Real.pi ^ 2 * t.1 * u ^ 2)) * gauss1D β (u - shellFreq m) +
     Real.exp (-(4 * Real.pi ^ 2 * t.1 * u ^ 2)) * gauss1D β (u + shellFreq m))
  have hgPlain_int : Integrable gPlain volume := integrable_finsetSum _ fun m _ ↦ hint_m m
  have hx2_plain : ∫ u : ℝ, gPlain u ≤
      2 * (∑ m ∈ Finset.range r, Real.exp (-(Real.pi ^ 2 * t.1 * shellFreq m ^ 2))) + 4 * β⁻¹ := by
    rw [integral_finsetSum _ fun m _ ↦ hint_m m]
    calc ∑ m ∈ Finset.range r, ∫ u : ℝ,
          (Real.exp (-(4 * Real.pi ^ 2 * t.1 * u ^ 2)) * gauss1D β (u - shellFreq m) +
           Real.exp (-(4 * Real.pi ^ 2 * t.1 * u ^ 2)) * gauss1D β (u + shellFreq m))
      _ = ∑ m ∈ Finset.range r, 2 * ∫ u : ℝ,
            Real.exp (-(4 * Real.pi ^ 2 * t.1 * u ^ 2)) * gauss1D β (u - shellFreq m) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [integral_add (hint_sh (shellFreq m))
            ((hint_sh (-shellFreq m)).congr (.of_forall fun _ ↦ by simp [sub_neg_eq_add]))]
          have hsym : ∫ u : ℝ, Real.exp (-(4 * Real.pi ^ 2 * t.1 * u ^ 2)) *
                gauss1D β (u + shellFreq m) =
              ∫ u : ℝ, Real.exp (-(4 * Real.pi ^ 2 * t.1 * u ^ 2)) *
                gauss1D β (u - shellFreq m) := by
            rw [← integral_neg_eq_self (fun u : ℝ ↦
              Real.exp (-(4 * Real.pi ^ 2 * t.1 * u ^ 2)) * gauss1D β (u - shellFreq m)) volume]
            refine integral_congr_ae (.of_forall fun u ↦ ?_)
            have h1 : gauss1D β (-u - shellFreq m) = gauss1D β (u + shellFreq m) := by
              rw [← gauss1D_neg]; congr 1; ring
            simp [h1]
          rw [hsym]; ring
      _ ≤ ∑ m ∈ Finset.range r, 2 * (Real.exp (-(Real.pi ^ 2 * t.1 * shellFreq m ^ 2)) +
            2 * (β * shellFreq m)⁻¹) :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
            (integral_exp_mul_gauss1D_shift_le hβ (four_le_shellFreq m) t.2.1) zero_le_two
      _ = 2 * (∑ m ∈ Finset.range r, Real.exp (-(Real.pi ^ 2 * t.1 * shellFreq m ^ 2))) +
            4 * β⁻¹ * (∑ m ∈ Finset.range r, (shellFreq m)⁻¹) := by
          simp_rw [mul_add, Finset.sum_add_distrib, mul_inv]
          congr 1
          · exact (Finset.mul_sum _ _ _).symm
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 2 * (∑ m ∈ Finset.range r, Real.exp (-(Real.pi ^ 2 * t.1 * shellFreq m ^ 2))) + 4 * β⁻¹ :=
          by
            linarith [mul_le_of_le_one_right (by positivity : 0 ≤ 4 * β⁻¹) (sum_inv_shellFreq_le r)]
  have hx1_abs_le : ∫ x₁ : ℝ, |x₁| * gauss1D 1 x₁ ≤ 2 := by
    calc ∫ x₁ : ℝ, |x₁| * gauss1D 1 x₁
      _ = ∫ x₁ in {x₁ : ℝ | (0 : ℝ) ≤ |x₁|}, |x₁| * gauss1D 1 x₁ := by simp [abs_nonneg]
      _ ≤ 2 * (1 : ℝ)⁻¹ * Real.exp (-(Real.pi / 4) * (1 * 0) ^ 2) :=
          setIntegral_abs_mul_gauss1D_tail_le one_pos le_rfl
      _ = 2 := by simp
  rw [inflationLinearPath_apply, L1.norm_eq_integral_norm]
  have hnorm_eq : ∫ ξ : E3, ‖(inflationLinearLp α₀ γ hβ0 r t 2 : E3 → ℂ) ξ‖ =
      ∫ ξ : E3, ‖inflationLinearFun α₀ γ hβ0 r t.1 2 ξ‖ :=
    integral_congr_ae ((coeFn_inflationLinearLp α₀ γ hβ0 r t 2).mono fun ξ hξ ↦ by
      dsimp only; rw [hξ])
  rw [hnorm_eq]
  have hpt2 (ξ : E3) : ‖inflationLinearFun α₀ γ hβ0 r t.1 2 ξ‖ ≤
      α₀ * ((|ξ 0| * Real.exp (2 * β * |ξ 0|) * gauss1D β (ξ 0)) * gauss1D 1 (ξ 1) * gPlain (ξ 2)) +
      α₀ * γ * ((Real.exp (2 * β * |ξ 0|) * gauss1D β (ξ 0)) * (|ξ 1| * gauss1D 1 (ξ 1)) *
        gPlain (ξ 2)) := by
    rw [inflationLinearFun_apply]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      inflationFreqSchwartz_two_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_mul, abs_mul, abs_neg, abs_of_nonneg hα₀, abs_of_nonneg (gauss1D_nonneg hβ0.le _),
      abs_of_nonneg (gauss1D_nonneg zero_le_one _)]
    have hlin : |ξ 0 + γ * ξ 1| ≤ |ξ 0| + γ * |ξ 1| := by
      simpa [abs_mul, abs_of_nonneg hγ0] using abs_add_le (ξ 0) (γ * ξ 1)
    have hsum_le : |∑ m ∈ Finset.range r,
        (gauss1D β (ξ 2 - shellFreq m) - gauss1D β (ξ 2 + shellFreq m))| ≤
        ∑ m ∈ Finset.range r, (gauss1D β (ξ 2 - shellFreq m) + gauss1D β (ξ 2 + shellFreq m)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ (abs_sub _ _).trans_eq
        (by rw [abs_of_nonneg (gauss1D_nonneg hβ0.le _), abs_of_nonneg (gauss1D_nonneg hβ0.le _)]))
    have hexp : Real.exp ((2 - t.1) * β * |ξ 0| - 4 * Real.pi ^ 2 * t.1 * ‖ξ‖ ^ 2) ≤
        Real.exp (2 * β * |ξ 0|) * Real.exp (-(4 * Real.pi ^ 2 * t.1 * ξ 2 ^ 2)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hnorm : ξ 2 ^ 2 ≤ ‖ξ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
      have h1 : 0 ≤ t.1 * β * |ξ 0| := by positivity [t.2.1]
      have h2 := mul_le_mul_of_nonneg_left hnorm
        (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4) (sq_nonneg Real.pi)) t.2.1)
      linarith
    have hg01 : 0 ≤ gauss1D β (ξ 0) * gauss1D 1 (ξ 1) :=
      mul_nonneg (gauss1D_nonneg hβ0.le _) (gauss1D_nonneg zero_le_one _)
    have h1 := mul_le_mul_of_nonneg_left hsum_le hg01
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hlin hα₀) h1 (mul_nonneg hg01 (abs_nonneg _))
      (by positivity)
    refine (mul_le_mul hexp h2 (by positivity [hg01]) (by positivity)).trans_eq ?_
    dsimp only [gPlain]; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdom0 := (integrable_euclideanSpace_fin3_prod (integrable_abs_exp_two_mul_gauss1D hβ0)
    (integrable_gauss1D one_pos) hgPlain_int).const_mul α₀
  have hdom1 := (integrable_euclideanSpace_fin3_prod (integrable_exp_two_mul_gauss1D hβ0)
    (integrable_abs_mul_gauss1D one_pos) hgPlain_int).const_mul (α₀ * γ)
  refine (integral_mono (integrable_inflationLinearFun α₀ γ hβ0 t.2.1 r 2).norm
    (hdom0.add hdom1) hpt2).trans ?_
  refine (integral_add hdom0 hdom1).trans_le ?_
  rw [integral_const_mul, integral_const_mul,
    integral_euclideanSpace_fin3_prod (fun x₀ ↦ |x₀| * Real.exp (2 * β * |x₀|) * gauss1D β x₀)
      (fun x₁ ↦ gauss1D 1 x₁) gPlain,
    integral_euclideanSpace_fin3_prod (fun x₀ ↦ Real.exp (2 * β * |x₀|) * gauss1D β x₀)
      (fun x₁ ↦ |x₁| * gauss1D 1 x₁) gPlain,
    integral_abs_mul_exp_mul_gauss1D hβ0, integral_exp_mul_gauss1D hβ0,
    integral_gauss1D one_pos, mul_one]
  have hx2_nn : 0 ≤ ∫ u, gPlain u := integral_nonneg fun u ↦ Finset.sum_nonneg fun m _ ↦
    add_nonneg (mul_nonneg (Real.exp_pos _).le (gauss1D_nonneg hβ0.le _))
      (mul_nonneg (Real.exp_pos _).le (gauss1D_nonneg hβ0.le _))
  have hK := gaussExpWeightConst_pos.le; have hK1 := gaussAbsExpWeightConst_nonneg
  have h1 : α₀ * (β⁻¹ * gaussAbsExpWeightConst * ∫ u, gPlain u) +
      α₀ * γ * (gaussExpWeightConst * (∫ x₁, |x₁| * gauss1D 1 x₁) * ∫ u, gPlain u) ≤
      α₀ * (β⁻¹ * gaussAbsExpWeightConst + 2 * γ * gaussExpWeightConst) * ∫ u, gPlain u := by
    linarith [mul_le_mul_of_nonneg_left hx1_abs_le
      (by positivity : 0 ≤ α₀ * γ * gaussExpWeightConst * ∫ u, gPlain u)]
  exact h1.trans (mul_le_mul_of_nonneg_left hx2_plain (by positivity))

/-- `r`-independent bound on `‖U₁ (1 / 2) 0‖`. -/
theorem norm_inflationLinearPath_half_zero_le {α₀ γ β : ℝ} (hα₀ : 0 ≤ α₀)
    (hβ : 1 ≤ β) (r : ℕ) :
    ‖inflationLinearPath α₀ γ (lt_of_lt_of_le zero_lt_one hβ) r
        ⟨1 / 2, by norm_num, by norm_num⟩ 0‖ ≤
      11 * α₀ * gaussExpWeightConst := by
  have hb := norm_inflationLinearPath_zero_at_le (γ := γ) hα₀ hβ r ⟨1 / 2, by norm_num, by norm_num⟩
  have hS1 := sum_shellFreq_exp_quarter_le r (s := 1 / 2) (by norm_num)
  have hβinv : β⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr hβ)
  have hK := gaussExpWeightConst_pos.le
  refine hb.trans ?_
  have h2 := mul_le_mul_of_nonneg_left (show 3 * (∑ m ∈ Finset.range r,
      shellFreq m * Real.exp (-(Real.pi ^ 2 * (1 / 2 : ℝ) * shellFreq m ^ 2))) + 8 * β⁻¹ ≤ 11 by
    linarith) (mul_nonneg hα₀ hK)
  linarith

private lemma ae_eq_Ioo_half_union :
    Ioo (0 : ℝ) (1 / 2) =ᵐ[volume] Ioo (0 : ℝ) (1 / 4) ∪ Ioo (1 / 4 : ℝ) (1 / 2) := by
  rw [ae_eq_set]
  have hdiff : Ioo (0 : ℝ) (1 / 2) \ (Ioo (0 : ℝ) (1 / 4) ∪ Ioo (1 / 4 : ℝ) (1 / 2)) = {1 / 4} := by
    ext s; simp only [Set.mem_sdiff, mem_Ioo, mem_union, mem_singleton_iff]
    constructor
    · intro ⟨⟨h1, h2⟩, hnot⟩
      by_cases hlt : s < 1 / 4
      · exact absurd (Or.inl ⟨h1, hlt⟩) hnot
      · by_cases hgt : 1 / 4 < s
        · exact absurd (Or.inr ⟨hgt, h2⟩) hnot
        · linarith
    · rintro rfl; norm_num
  have hsub : Ioo (0 : ℝ) (1 / 4) ∪ Ioo (1 / 4 : ℝ) (1 / 2) ⊆ Ioo (0 : ℝ) (1 / 2) :=
    union_subset (Ioo_subset_Ioo_right (by norm_num)) (Ioo_subset_Ioo_left (by norm_num))
  exact ⟨by rw [hdiff]; simp, by rw [Set.sdiff_eq_empty.mpr hsub]; simp⟩

private lemma integrableOn_rpow_half_Ioo_half :
    IntegrableOn (fun s : ℝ ↦ (1 / 2 - s) ^ (-1 / 2 : ℝ)) (Ioo (0 : ℝ) (1 / 2)) volume := by
  have hu : IntegrableOn (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) (Ioo (0 : ℝ) (1 / 2)) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).1.mono_set Ioo_subset_Ioc_self
  have hpre : (fun s : ℝ ↦ (1 / 2 : ℝ) - s) ⁻¹' Ioo (0 : ℝ) (1 / 2) = Ioo (0 : ℝ) (1 / 2) := by
    ext s; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;>
      linarith
  have hmap : MeasurePreserving (fun s : ℝ ↦ (1 / 2 : ℝ) - s)
      (volume.restrict (Ioo (0 : ℝ) (1 / 2))) (volume.restrict (Ioo (0 : ℝ) (1 / 2))) := by
    have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) (1 / 2)
      ).restrict_preimage_emb (Homeomorph.subLeft (1 / 2 : ℝ)).measurableEmbedding
      (Ioo (0 : ℝ) (1 / 2))
    rwa [hpre] at h
  exact (hmap.integrable_comp_emb (Homeomorph.subLeft (1 / 2 : ℝ)).measurableEmbedding).mpr hu

private lemma integral_rpow_half_Ioo_quarter_half :
    IntegrableOn (fun s : ℝ ↦ (1 / 2 - s) ^ (-1 / 2 : ℝ)) (Ioo (1 / 4 : ℝ) (1 / 2)) volume ∧
    ∫ s in Ioo (1 / 4 : ℝ) (1 / 2), (1 / 2 - s) ^ (-1 / 2 : ℝ) = 1 := by
  have hu : IntegrableOn (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) (Ioo (0 : ℝ) (1 / 4)) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).1.mono_set Ioo_subset_Ioc_self
  have hpre : (fun s : ℝ ↦ (1 / 2 : ℝ) - s) ⁻¹' Ioo (0 : ℝ) (1 / 4) =
      Ioo (1 / 4 : ℝ) (1 / 2) := by
    ext s; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;>
      linarith
  have hmap : MeasurePreserving (fun s : ℝ ↦ (1 / 2 : ℝ) - s)
      (volume.restrict (Ioo (1 / 4 : ℝ) (1 / 2))) (volume.restrict (Ioo (0 : ℝ) (1 / 4))) := by
    have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) (1 / 2)
      ).restrict_preimage_emb (Homeomorph.subLeft (1 / 2 : ℝ)).measurableEmbedding
      (Ioo (0 : ℝ) (1 / 4))
    rwa [hpre] at h
  refine ⟨(hmap.integrable_comp_emb
    (Homeomorph.subLeft (1 / 2 : ℝ)).measurableEmbedding).mpr hu, ?_⟩
  rw [hmap.integral_comp (Homeomorph.subLeft (1 / 2 : ℝ)).measurableEmbedding
    (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4),
    integral_rpow (Or.inl (by norm_num)), show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow,
    show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
  norm_num

private lemma integrableOn_rpow_half_prod_half (F : WienerPath) (k l : Fin 3) :
    IntegrableOn (fun s : ℝ ↦ (1 / 2 - s) ^ (-1 / 2 : ℝ) *
      ‖F (clamp01Icc s) k‖ * ‖F (clamp01Icc s) l‖) (Ioo (0 : ℝ) (1 / 2)) volume := by
  have hc : ContinuousOn (fun s : ℝ ↦ (1 / 2 - s) ^ (-1 / 2 : ℝ) *
      ‖F (clamp01Icc s) k‖ * ‖F (clamp01Icc s) l‖) (Ioo (0 : ℝ) (1 / 2)) := fun s hs ↦
    (((ContinuousAt.rpow_const (continuous_const.sub continuous_id).continuousAt
      (Or.inl (sub_pos.mpr hs.2).ne')).mul (continuous_norm.comp
      ((continuous_apply k).comp (F.continuous.comp continuous_clamp01Icc))).continuousAt).mul
      (continuous_norm.comp ((continuous_apply l).comp
        (F.continuous.comp continuous_clamp01Icc))).continuousAt).continuousWithinAt
  refine (integrableOn_rpow_half_Ioo_half.const_mul (‖F‖ * ‖F‖)).mono'
    (hc.aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity [sub_pos.mpr hs.2])]
  have hk : ‖F (clamp01Icc s) k‖ ≤ ‖F‖ :=
    (norm_le_pi_norm _ k).trans (ContinuousMap.norm_coe_le_norm F _)
  have hl : ‖F (clamp01Icc s) l‖ ≤ ‖F‖ :=
    (norm_le_pi_norm _ l).trans (ContinuousMap.norm_coe_le_norm F _)
  have hnn := Real.rpow_nonneg (sub_pos.mpr hs.2).le (-1 / 2 : ℝ)
  calc (1 / 2 - s) ^ (-1 / 2 : ℝ) * ‖F (clamp01Icc s) k‖ * ‖F (clamp01Icc s) l‖
    _ ≤ (1 / 2 - s) ^ (-1 / 2 : ℝ) * ‖F‖ * ‖F‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hk hnn) hl (norm_nonneg _)
          (mul_nonneg hnn (norm_nonneg F))
    _ = ‖F‖ * ‖F‖ * (1 / 2 - s) ^ (-1 / 2 : ℝ) := by ring

private lemma integral_rpow_half_norm_0_2_half_le {α₀ γ β : ℝ} (hα₀ : 0 ≤ α₀) (hγ0 : 0 ≤ γ)
    (hβ : 1 ≤ β) (r : ℕ) :
    let hβ0 : 0 < β := lt_of_lt_of_le zero_lt_one hβ
    let U₁ := inflationLinearPath α₀ γ hβ0 r
    ∫ s in Ioo (0 : ℝ) (1 / 2), (1 / 2 - s) ^ (-1 / 2 : ℝ) *
        ‖U₁ (clamp01Icc s) 0‖ * ‖U₁ (clamp01Icc s) 2‖ ≤
      154 * α₀ ^ 2 * gaussExpWeightConst *
        (β⁻¹ * gaussAbsExpWeightConst + 2 * γ * gaussExpWeightConst) := by
  intro hβ0 U₁
  set K := gaussExpWeightConst; set K₁ := gaussAbsExpWeightConst
  have hK : 0 ≤ K := gaussExpWeightConst_pos.le
  have hK₁ : 0 ≤ K₁ := gaussAbsExpWeightConst_nonneg
  have hβinv : β⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr hβ)
  set C := α₀ ^ 2 * K * (β⁻¹ * K₁ + 2 * γ * K)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  set S₁ : ℝ → ℝ := fun s ↦ ∑ m ∈ Finset.range r,
    shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))
  set S₀ : ℝ → ℝ := fun s ↦ ∑ m ∈ Finset.range r, Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))
  have hint_lhs := integrableOn_rpow_half_prod_half U₁ 0 2
  rw [setIntegral_congr_set ae_eq_Ioo_half_union,
    setIntegral_union (disjoint_left.mpr fun s h1 h2 ↦ by linarith [h1.2, h2.1])
      measurableSet_Ioo (hint_lhs.mono_set (Ioo_subset_Ioo_right (by norm_num)))
      (hint_lhs.mono_set (Ioo_subset_Ioo_left (by norm_num)))]
  have hpart1 : ∫ s in Ioo (0 : ℝ) (1 / 4),
      (1 / 2 - s) ^ (-1 / 2 : ℝ) * ‖U₁ (clamp01Icc s) 0‖ * ‖U₁ (clamp01Icc s) 2‖ ≤ 88 * C := by
    have hdom1 : IntegrableOn (fun s : ℝ ↦ (2 * C) * ((3 * S₁ s + 8) * (2 * S₀ s + 4)))
        (Ioo (0 : ℝ) (1 / 4)) volume :=
      (((by dsimp only [S₁, S₀]; fun_prop :
        Continuous fun s ↦ (2 * C) * ((3 * S₁ s + 8) * (2 * S₀ s + 4))).integrableOn_Icc)
        ).mono_set Ioo_subset_Icc_self
    have h1 : ∫ s in Ioo (0 : ℝ) (1 / 4),
        (1 / 2 - s) ^ (-1 / 2 : ℝ) * ‖U₁ (clamp01Icc s) 0‖ * ‖U₁ (clamp01Icc s) 2‖ ≤
      ∫ s in Ioo (0 : ℝ) (1 / 4), (2 * C) * ((3 * S₁ s + 8) * (2 * S₀ s + 4)) := by
      refine setIntegral_mono_on (hint_lhs.mono_set (Ioo_subset_Ioo_right (by norm_num)))
        hdom1 measurableSet_Ioo fun s hs ↦ ?_
      have hcl : (clamp01Icc s).1 = s := clamp01_eq_of_mem ⟨hs.1.le, hs.2.le.trans (by norm_num)⟩
      have hrp : (1 / 2 - s) ^ (-1 / 2 : ℝ) ≤ 2 := by
        calc (1 / 2 - s) ^ (-1 / 2 : ℝ) ≤ (1 / 4 : ℝ) ^ (-1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hs.2]) (by norm_num)
          _ = 2 := by
              rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
                ← Real.sqrt_eq_rpow, show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
                  rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]; norm_num
      have h0 := norm_inflationLinearPath_zero_at_le (γ := γ) hα₀ hβ r (clamp01Icc s)
      have h2 := norm_inflationLinearPath_two_at_le hα₀ hγ0 hβ r (clamp01Icc s)
      rw [hcl] at h0 h2
      have h0' : ‖U₁ (clamp01Icc s) 0‖ ≤ α₀ * K * (3 * S₁ s + 8) :=
        h0.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      have h2' : ‖U₁ (clamp01Icc s) 2‖ ≤ α₀ * (β⁻¹ * K₁ + 2 * γ * K) * (2 * S₀ s + 4) :=
        h2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      have hS1_nn : 0 ≤ S₁ s := Finset.sum_nonneg fun m _ ↦ by positivity [shellFreq_pos m]
      have hS0_nn : 0 ≤ S₀ s := Finset.sum_nonneg fun m _ ↦ (Real.exp_pos _).le
      have hprod := mul_le_mul h0' h2' (norm_nonneg _) (by positivity)
      calc (1 / 2 - s) ^ (-1 / 2 : ℝ) * ‖U₁ (clamp01Icc s) 0‖ * ‖U₁ (clamp01Icc s) 2‖
        _ = (1 / 2 - s) ^ (-1 / 2 : ℝ) * (‖U₁ (clamp01Icc s) 0‖ * ‖U₁ (clamp01Icc s) 2‖) := by ring
        _ ≤ 2 * (α₀ * K * (3 * S₁ s + 8) * (α₀ * (β⁻¹ * K₁ + 2 * γ * K) * (2 * S₀ s + 4))) :=
            mul_le_mul hrp hprod (by positivity) (by norm_num)
        _ = (2 * C) * ((3 * S₁ s + 8) * (2 * S₀ s + 4)) := by dsimp only [C]; ring
    refine h1.trans ?_
    rw [integral_const_mul]
    have hS1_int : IntegrableOn S₁ (Ioo (0 : ℝ) (1 / 4)) volume :=
      ((by dsimp only [S₁]; fun_prop : Continuous S₁).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hS0_int : IntegrableOn S₀ (Ioo (0 : ℝ) (1 / 4)) volume :=
      ((by dsimp only [S₀]; fun_prop : Continuous S₀).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hcr_int : IntegrableOn (fun s ↦ S₁ s * S₀ s) (Ioo (0 : ℝ) (1 / 4)) volume :=
      ((by dsimp only [S₁, S₀]; fun_prop : Continuous fun s ↦ S₁ s * S₀ s).integrableOn_Icc
        ).mono_set Ioo_subset_Icc_self
    have hIcr : ∫ s in Ioo (0 : ℝ) (1 / 4), S₁ s * S₀ s ≤ 1 := by
      refine (setIntegral_mono_set
        (((by dsimp only [S₁, S₀]; fun_prop : Continuous fun s ↦ S₁ s * S₀ s).integrableOn_Icc
          ).mono_set Ioo_subset_Icc_self)
        (.of_forall fun s ↦ mul_nonneg (Finset.sum_nonneg fun m _ ↦ by positivity [shellFreq_pos m])
          (Finset.sum_nonneg fun m _ ↦ (Real.exp_pos _).le))
        (Eventually.of_forall (Ioo_subset_Ioo_right (by norm_num)))).trans
        (integral_sum_lacunary_cross_le r)
    have hIS1 : ∫ s in Ioo (0 : ℝ) (1 / 4), S₁ s ≤ 1 := by
      have hm_int (m : ℕ) : IntegrableOn (fun s : ℝ ↦
          shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2)))
          (Ioo (0 : ℝ) (1 / 4)) volume :=
        ((by fun_prop : Continuous fun s : ℝ ↦
          shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))).integrableOn_Icc).mono_set
          Ioo_subset_Icc_self
      rw [integral_finsetSum _ fun m _ ↦ hm_int m]
      have hm_le (m : ℕ) : ∫ s in Ioo (0 : ℝ) (1 / 4),
          shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2)) ≤
          (Real.pi ^ 2 * shellFreq m)⁻¹ := by
        set a := Real.pi ^ 2 * shellFreq m ^ 2
        have ha : 0 < a := by positivity [shellFreq_pos m]
        rw [show (fun s : ℝ ↦ shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))) =
            fun s ↦ shellFreq m * Real.exp (-a * s) from funext fun s ↦ by dsimp only [a]; ring_nf,
          integral_const_mul]
        have hle : ∫ s in Ioo (0 : ℝ) (1 / 4), Real.exp (-a * s) ≤
            ∫ s in Ioi (0 : ℝ), Real.exp (-a * s) :=
          setIntegral_mono_set (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0)
            (.of_forall fun _ ↦ (Real.exp_pos _).le) Ioo_subset_Ioi_self.eventuallySubset
        rw [integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0] at hle
        simp only [mul_zero, Real.exp_zero, neg_div_neg_eq] at hle
        calc shellFreq m * ∫ s in Ioo (0 : ℝ) (1 / 4), Real.exp (-a * s)
          _ ≤ shellFreq m * (1 / a) := mul_le_mul_of_nonneg_left hle (shellFreq_pos m).le
          _ = (Real.pi ^ 2 * shellFreq m)⁻¹ := by
              dsimp only [a]; field_simp [Real.pi_ne_zero, (shellFreq_pos m).ne']
      calc ∑ m ∈ Finset.range r, ∫ s in Ioo (0 : ℝ) (1 / 4),
            shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))
        _ ≤ ∑ m ∈ Finset.range r, (Real.pi ^ 2 * shellFreq m)⁻¹ :=
            Finset.sum_le_sum fun m _ ↦ hm_le m
        _ = (Real.pi ^ 2)⁻¹ * ∑ m ∈ Finset.range r, (shellFreq m)⁻¹ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_inv _ _
        _ ≤ (Real.pi ^ 2)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left (sum_inv_shellFreq_le r) (by positivity)
        _ ≤ 1 := by rw [mul_one, inv_le_one_iff₀]; right; nlinarith [Real.pi_gt_three]
    have hIS0 : ∫ s in Ioo (0 : ℝ) (1 / 4), S₀ s ≤ 1 :=
      (setIntegral_mono_on hS0_int hS1_int measurableSet_Ioo fun s _ ↦
        Finset.sum_le_sum fun m _ ↦ le_mul_of_one_le_left (Real.exp_pos _).le
          (by linarith [four_le_shellFreq m])).trans hIS1
    have hsplit_int : ∫ s in Ioo (0 : ℝ) (1 / 4), (3 * S₁ s + 8) * (2 * S₀ s + 4) =
        6 * (∫ s in Ioo (0 : ℝ) (1 / 4), S₁ s * S₀ s) +
        12 * (∫ s in Ioo (0 : ℝ) (1 / 4), S₁ s) +
        (16 * (∫ s in Ioo (0 : ℝ) (1 / 4), S₀ s) + (1 / 4 - 0) * 32) := by
      have ha1 : IntegrableOn (fun s ↦ 6 * (S₁ s * S₀ s) + 12 * S₁ s)
          (Ioo (0 : ℝ) (1 / 4)) volume := (hcr_int.const_mul 6).add (hS1_int.const_mul 12)
      have ha2 : IntegrableOn (fun s ↦ 16 * S₀ s + (32 : ℝ))
          (Ioo (0 : ℝ) (1 / 4)) volume :=
        (hS0_int.const_mul 16).add
          (integrableOn_const (C := (32 : ℝ)) (hs := measure_Ioo_lt_top.ne))
      rw [show (fun s ↦ (3 * S₁ s + 8) * (2 * S₀ s + 4)) =
          fun s ↦ (6 * (S₁ s * S₀ s) + 12 * S₁ s) + (16 * S₀ s + (32 : ℝ)) from
            funext fun _ ↦ by ring,
        integral_add ha1 ha2,
        integral_add (hcr_int.const_mul 6) (hS1_int.const_mul 12),
        integral_add (hS0_int.const_mul 16)
          (integrableOn_const (C := (32 : ℝ)) (hs := measure_Ioo_lt_top.ne)),
        integral_const_mul, integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    rw [hsplit_int]
    have hmul := mul_le_mul_of_nonneg_left (show 6 * (∫ s in Ioo (0 : ℝ) (1 / 4), S₁ s * S₀ s) +
        12 * (∫ s in Ioo (0 : ℝ) (1 / 4), S₁ s) +
        (16 * (∫ s in Ioo (0 : ℝ) (1 / 4), S₀ s) + (1 / 4 - 0) * 32) ≤ 44 by linarith)
      (by positivity : 0 ≤ 2 * C)
    linarith
  have hpart2 : ∫ s in Ioo (1 / 4 : ℝ) (1 / 2),
      (1 / 2 - s) ^ (-1 / 2 : ℝ) * ‖U₁ (clamp01Icc s) 0‖ * ‖U₁ (clamp01Icc s) 2‖ ≤ 66 * C := by
    have ⟨hr2_int, hr2_eq⟩ := integral_rpow_half_Ioo_quarter_half
    have h1 : ∫ s in Ioo (1 / 4 : ℝ) (1 / 2),
        (1 / 2 - s) ^ (-1 / 2 : ℝ) * ‖U₁ (clamp01Icc s) 0‖ * ‖U₁ (clamp01Icc s) 2‖ ≤
      ∫ s in Ioo (1 / 4 : ℝ) (1 / 2), (66 * C) * (1 / 2 - s) ^ (-1 / 2 : ℝ) := by
      refine setIntegral_mono_on (hint_lhs.mono_set (Ioo_subset_Ioo_left (by norm_num)))
        (hr2_int.const_mul (66 * C)) measurableSet_Ioo fun s hs ↦ ?_
      have hcl : (clamp01Icc s).1 = s := clamp01_eq_of_mem ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have h0 := norm_inflationLinearPath_zero_at_le (γ := γ) hα₀ hβ r (clamp01Icc s)
      have h2 := norm_inflationLinearPath_two_at_le hα₀ hγ0 hβ r (clamp01Icc s)
      rw [hcl] at h0 h2
      have hS1_le := sum_shellFreq_exp_quarter_le r hs.1.le
      have hS0_le := sum_exp_quarter_le r hs.1.le
      have h0' : ‖U₁ (clamp01Icc s) 0‖ ≤ 11 * α₀ * K := by
        refine h0.trans ?_
        have := mul_le_mul_of_nonneg_left (show 3 * S₁ s + 8 * β⁻¹ ≤ 11 by linarith)
          (mul_nonneg hα₀ hK)
        linarith
      have h2' : ‖U₁ (clamp01Icc s) 2‖ ≤ 6 * α₀ * (β⁻¹ * K₁ + 2 * γ * K) := by
        refine h2.trans ?_
        have := mul_le_mul_of_nonneg_left (show 2 * S₀ s + 4 * β⁻¹ ≤ 6 by linarith)
          (by positivity : 0 ≤ α₀ * (β⁻¹ * K₁ + 2 * γ * K))
        linarith
      have hprod := mul_le_mul h0' h2' (norm_nonneg _) (by positivity)
      have hnn := Real.rpow_nonneg (sub_pos.mpr hs.2).le (-1 / 2 : ℝ)
      calc (1 / 2 - s) ^ (-1 / 2 : ℝ) * ‖U₁ (clamp01Icc s) 0‖ * ‖U₁ (clamp01Icc s) 2‖
        _ = (1 / 2 - s) ^ (-1 / 2 : ℝ) * (‖U₁ (clamp01Icc s) 0‖ * ‖U₁ (clamp01Icc s) 2‖) := by ring
        _ ≤ (1 / 2 - s) ^ (-1 / 2 : ℝ) * (11 * α₀ * K * (6 * α₀ * (β⁻¹ * K₁ + 2 * γ * K))) :=
            mul_le_mul_of_nonneg_left hprod hnn
        _ = (66 * C) * (1 / 2 - s) ^ (-1 / 2 : ℝ) := by dsimp only [C]; ring
    refine h1.trans ?_; rw [integral_const_mul, hr2_eq, mul_one]
  linarith

/-- `r`-independent bound on the `(0, 0, 2)` second-iterate term at `t_* = 1 / 2`. -/
theorem norm_weightedOseenTerm_002_half_le {α₀ γ β : ℝ} (hα₀ : 0 ≤ α₀) (hγ0 : 0 ≤ γ)
    (hβ : 1 ≤ β) (r : ℕ) :
    let hβ0 : 0 < β := lt_of_lt_of_le zero_lt_one hβ
    let U₁ := inflationLinearPath α₀ γ hβ0 r
    let tHalf : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    ‖weightedOseenTerm hβ0.le 0 0 2 U₁ U₁ tHalf‖ ≤
      154 * α₀ ^ 2 * gaussExpWeightConst *
        (β⁻¹ * gaussAbsExpWeightConst + 2 * γ * gaussExpWeightConst) :=
  (norm_weightedOseenTerm_le (lt_of_lt_of_le zero_lt_one hβ).le 0 0 2 _ _
    ⟨1 / 2, by norm_num, by norm_num⟩).trans (integral_rpow_half_norm_0_2_half_le hα₀ hγ0 hβ r)

private lemma norm_inflationLinearPath_one_eq {α₀ γ β : ℝ} (hγ0 : 0 ≤ γ) (hβ0 : 0 < β) (r : ℕ)
    (s : Set.Icc (0 : ℝ) 1) :
    ‖inflationLinearPath α₀ γ hβ0 r s 1‖ = γ * ‖inflationLinearPath α₀ γ hβ0 r s 0‖ := by
  rw [inflationLinearPath_apply, inflationLinearPath_apply,
    L1.norm_eq_integral_norm, L1.norm_eq_integral_norm, ← integral_const_mul]
  refine integral_congr_ae ((coeFn_inflationLinearLp α₀ γ hβ0 r s 1).and
    (coeFn_inflationLinearLp α₀ γ hβ0 r s 0) |>.mono fun ξ ⟨h1, h0⟩ ↦ ?_)
  dsimp only; rw [h1, h0]
  rw [inflationLinearFun_apply, inflationLinearFun_apply]
  rw [inflationFreqSchwartz_one_apply, inflationFreqSchwartz_zero_apply]
  have hmul : (Real.exp ((2 - s.1) * β * |ξ 0| - 4 * Real.pi ^ 2 * s.1 * ‖ξ‖ ^ 2) : ℂ) *
      ((α₀ * γ * ξ 2 * (gauss1D β (ξ 0) * gauss1D 1 (ξ 1) * ∑ m ∈ Finset.range r,
        (gauss1D β (ξ 2 - shellFreq m) - gauss1D β (ξ 2 + shellFreq m))) : ℝ) : ℂ) =
      (γ : ℂ) * ((Real.exp ((2 - s.1) * β * |ξ 0| - 4 * Real.pi ^ 2 * s.1 * ‖ξ‖ ^ 2) : ℂ) *
        ((α₀ * ξ 2 * (gauss1D β (ξ 0) * gauss1D 1 (ξ 1) * ∑ m ∈ Finset.range r,
          (gauss1D β (ξ 2 - shellFreq m) - gauss1D β (ξ 2 + shellFreq m))) : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hmul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ0]

private lemma norm_weightedOseenTerm_011_half_le {α₀ γ β : ℝ} (hα₀ : 0 ≤ α₀) (hγ0 : 0 ≤ γ)
    (hβ : 1 ≤ β) (r : ℕ) :
    let hβ0 : 0 < β := lt_of_lt_of_le zero_lt_one hβ
    let U₁ := inflationLinearPath α₀ γ hβ0 r
    let tHalf : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    ‖weightedOseenTerm hβ0.le 0 1 1 U₁ U₁ tHalf‖ ≤
      2 * α₀ ^ 2 * γ ^ 2 * gaussExpWeightConst ^ 2 * (18 * (r : ℝ) + 128 * β⁻¹ ^ 2 + 61) := by
  intro hβ0 U₁ tHalf
  set K := gaussExpWeightConst
  have hK : 0 ≤ K := gaussExpWeightConst_pos.le
  have hβinv : β⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr hβ)
  set S₁ : ℝ → ℝ := fun s ↦ ∑ m ∈ Finset.range r,
    shellFreq m * Real.exp (-(Real.pi ^ 2 * s * shellFreq m ^ 2))
  have hint_prod := integrableOn_rpow_half_prod_half U₁ 1 1
  refine (norm_weightedOseenTerm_le hβ0.le 0 1 1 U₁ U₁ tHalf).trans ?_
  rw [setIntegral_congr_set ae_eq_Ioo_half_union,
    setIntegral_union (disjoint_left.mpr fun s h1 h2 ↦ by linarith [h1.2, h2.1])
      measurableSet_Ioo (hint_prod.mono_set (Ioo_subset_Ioo_right (by norm_num)))
      (hint_prod.mono_set (Ioo_subset_Ioo_left (by norm_num)))]
  have hp1 : ∫ s in Ioo (0 : ℝ) (1 / 4), (1 / 2 - s) ^ (-1 / 2 : ℝ) *
      ‖U₁ (clamp01Icc s) 1‖ * ‖U₁ (clamp01Icc s) 1‖ ≤
      2 * α₀ ^ 2 * γ ^ 2 * K ^ 2 * (18 * (r : ℝ) + 128 * β⁻¹ ^ 2) := by
    have hdom : IntegrableOn (fun s : ℝ ↦
        (2 * α₀ ^ 2 * γ ^ 2 * K ^ 2) * (3 * S₁ s + 8 * β⁻¹) ^ 2) (Ioo (0 : ℝ) (1 / 4)) volume :=
      (((by dsimp only [S₁]; fun_prop : Continuous fun s ↦
        (2 * α₀ ^ 2 * γ ^ 2 * K ^ 2) * (3 * S₁ s + 8 * β⁻¹) ^ 2).integrableOn_Icc)).mono_set
        Ioo_subset_Icc_self
    have h1 : ∫ s in Ioo (0 : ℝ) (1 / 4), (1 / 2 - s) ^ (-1 / 2 : ℝ) *
        ‖U₁ (clamp01Icc s) 1‖ * ‖U₁ (clamp01Icc s) 1‖ ≤
      ∫ s in Ioo (0 : ℝ) (1 / 4), (2 * α₀ ^ 2 * γ ^ 2 * K ^ 2) * (3 * S₁ s + 8 * β⁻¹) ^ 2 := by
      refine setIntegral_mono_on (hint_prod.mono_set (Ioo_subset_Ioo_right (by norm_num)))
        hdom measurableSet_Ioo fun s hs ↦ ?_
      have hcl : (clamp01Icc s).1 = s := clamp01_eq_of_mem ⟨hs.1.le, hs.2.le.trans (by norm_num)⟩
      have hrp : (1 / 2 - s) ^ (-1 / 2 : ℝ) ≤ 2 := by
        calc (1 / 2 - s) ^ (-1 / 2 : ℝ) ≤ (1 / 4 : ℝ) ^ (-1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hs.2]) (by norm_num)
          _ = 2 := by
              rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
                ← Real.sqrt_eq_rpow, show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
                  rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]; norm_num
      have h0 := norm_inflationLinearPath_zero_at_le (γ := γ) hα₀ hβ r (clamp01Icc s)
      rw [hcl] at h0
      have hb1 : ‖U₁ (clamp01Icc s) 1‖ ≤ α₀ * γ * K * (3 * S₁ s + 8 * β⁻¹) := by
        rw [norm_inflationLinearPath_one_eq hγ0]
        exact (mul_le_mul_of_nonneg_left h0 hγ0).trans_eq (by ring)
      have hS1_nn : 0 ≤ S₁ s := Finset.sum_nonneg fun m _ ↦ by positivity [shellFreq_pos m]
      have hsq := mul_le_mul hb1 hb1 (norm_nonneg _) (by positivity)
      calc (1 / 2 - s) ^ (-1 / 2 : ℝ) * ‖U₁ (clamp01Icc s) 1‖ * ‖U₁ (clamp01Icc s) 1‖
        _ = (1 / 2 - s) ^ (-1 / 2 : ℝ) * (‖U₁ (clamp01Icc s) 1‖ * ‖U₁ (clamp01Icc s) 1‖) := by ring
        _ ≤ 2 * ((α₀ * γ * K * (3 * S₁ s + 8 * β⁻¹)) * (α₀ * γ * K * (3 * S₁ s + 8 * β⁻¹))) :=
            mul_le_mul hrp hsq (by positivity) (by norm_num)
        _ = (2 * α₀ ^ 2 * γ ^ 2 * K ^ 2) * (3 * S₁ s + 8 * β⁻¹) ^ 2 := by ring
    refine h1.trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_sq_S1_shift_half_le β r (by norm_num)) (by positivity)
  have hp2 : ∫ s in Ioo (1 / 4 : ℝ) (1 / 2), (1 / 2 - s) ^ (-1 / 2 : ℝ) *
      ‖U₁ (clamp01Icc s) 1‖ * ‖U₁ (clamp01Icc s) 1‖ ≤ 121 * α₀ ^ 2 * γ ^ 2 * K ^ 2 := by
    have ⟨hr2_int, hr2_eq⟩ := integral_rpow_half_Ioo_quarter_half
    have h1 : ∫ s in Ioo (1 / 4 : ℝ) (1 / 2), (1 / 2 - s) ^ (-1 / 2 : ℝ) *
        ‖U₁ (clamp01Icc s) 1‖ * ‖U₁ (clamp01Icc s) 1‖ ≤
      ∫ s in Ioo (1 / 4 : ℝ) (1 / 2), (121 * α₀ ^ 2 * γ ^ 2 * K ^ 2) *
        (1 / 2 - s) ^ (-1 / 2 : ℝ) := by
      refine setIntegral_mono_on (hint_prod.mono_set (Ioo_subset_Ioo_left (by norm_num)))
        (hr2_int.const_mul _) measurableSet_Ioo fun s hs ↦ ?_
      have hcl : (clamp01Icc s).1 = s := clamp01_eq_of_mem ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have h0 := norm_inflationLinearPath_zero_at_le (γ := γ) hα₀ hβ r (clamp01Icc s)
      rw [hcl] at h0
      have hS1_le := sum_shellFreq_exp_quarter_le r hs.1.le
      have h0' : ‖U₁ (clamp01Icc s) 0‖ ≤ 11 * α₀ * K := by
        refine h0.trans ?_
        have := mul_le_mul_of_nonneg_left (show 3 * S₁ s + 8 * β⁻¹ ≤ 11 by linarith)
          (mul_nonneg hα₀ hK)
        linarith
      have h1' : ‖U₁ (clamp01Icc s) 1‖ ≤ 11 * α₀ * γ * K := by
        rw [norm_inflationLinearPath_one_eq hγ0]
        exact (mul_le_mul_of_nonneg_left h0' hγ0).trans_eq (by ring)
      have hsq := mul_le_mul h1' h1' (norm_nonneg _) (by positivity)
      have hnn := Real.rpow_nonneg (sub_pos.mpr hs.2).le (-1 / 2 : ℝ)
      calc (1 / 2 - s) ^ (-1 / 2 : ℝ) * ‖U₁ (clamp01Icc s) 1‖ * ‖U₁ (clamp01Icc s) 1‖
        _ = (1 / 2 - s) ^ (-1 / 2 : ℝ) * (‖U₁ (clamp01Icc s) 1‖ * ‖U₁ (clamp01Icc s) 1‖) := by ring
        _ ≤ (1 / 2 - s) ^ (-1 / 2 : ℝ) * ((11 * α₀ * γ * K) * (11 * α₀ * γ * K)) :=
            mul_le_mul_of_nonneg_left hsq hnn
        _ = (121 * α₀ ^ 2 * γ ^ 2 * K ^ 2) * (1 / 2 - s) ^ (-1 / 2 : ℝ) := by ring
    refine h1.trans ?_; rw [integral_const_mul, hr2_eq, mul_one]
  have hnn : 0 ≤ α₀ ^ 2 * γ ^ 2 * K ^ 2 := by positivity
  linarith

/-- Combined quantitative lower bound on the physical-space evaluation of the full second Picard
iterate `U₂(1/2, 0)` at `x₀ = EuclideanSpace.single 1 (1 / 8)`. -/
theorem eval_weightedOseenBilinear_inflationLinearPath_half_lower {α₀ γ β : ℝ} (hα₀ : 0 ≤ α₀)
    (hγ0 : 0 ≤ γ) (hβ : 10 ≤ β) (r : ℕ) :
    let hβ0 : 0 < β := by linarith
    let U₁ := inflationLinearPath α₀ γ hβ0 r
    let tHalf : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    let x₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 (1 / 8)
    let K := gaussExpWeightConst
    let K₁ := gaussAbsExpWeightConst
    let M₀ := α₀ * K * (3 * (4 : ℝ) ^ (r + 1) + 8)
    let M₁₂ := α₀ * γ * K * (3 * (4 : ℝ) ^ (r + 1) + 8) +
      α₀ * (β⁻¹ * K₁ + 2 * γ * K) * (2 * (r : ℝ) + 4)
    let M₂ := α₀ * (β⁻¹ * K₁ + 2 * γ * K) * (2 * (r : ℝ) + 4)
    let cβ := 4 * Real.sqrt (2 * Real.pi / β)
    (Real.exp (-9) / (12288000 * Real.pi ^ 2)) * α₀ ^ 2 * γ * (r : ℝ) -
      (4 * Real.pi * β⁻¹ * α₀ ^ 2 * γ * (18 * (r : ℝ) + 128 * β⁻¹ ^ 2) +
        2 * cβ * (M₀ + M₁₂) * M₀ +
        2 * α₀ ^ 2 * γ ^ 2 * K ^ 2 * (18 * (r : ℝ) + 128 * β⁻¹ ^ 2 + 61) +
        154 * α₀ ^ 2 * (1 + γ) * K * (β⁻¹ * K₁ + 2 * γ * K) +
        (58 * α₀ * γ * K + 12 * α₀ * β⁻¹ * K₁) * M₂) ≤
      (evalUnweightedFourierInvCLM hβ0.le (tHalf.2.2.trans (by norm_num)) x₀
        (weightedOseenBilinear hβ0.le U₁ U₁ tHalf 0)).re := by
  intro hβ0 U₁ tHalf x₀ K K₁ M₀ M₁₂ M₂ cβ
  have hβ1 : 1 ≤ β := by linarith
  have hβinv : β⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr hβ1)
  have hK : 0 ≤ K := gaussExpWeightConst_pos.le
  have hK₁ : 0 ≤ K₁ := gaussAbsExpWeightConst_nonneg
  set L := evalUnweightedFourierInvCLM hβ0.le (tHalf.2.2.trans (by norm_num)) x₀
  have hsum : (L (weightedOseenBilinear hβ0.le U₁ U₁ tHalf 0)).re =
      (L (weightedOseenTerm hβ0.le 0 0 1 U₁ U₁ tHalf)).re +
      ((L (weightedOseenTerm hβ0.le 0 0 0 U₁ U₁ tHalf)).re +
       (L (weightedOseenTerm hβ0.le 0 1 0 U₁ U₁ tHalf)).re +
       (L (weightedOseenTerm hβ0.le 0 2 0 U₁ U₁ tHalf)).re +
       (L (weightedOseenTerm hβ0.le 0 0 2 U₁ U₁ tHalf)).re +
       (L (weightedOseenTerm hβ0.le 0 1 1 U₁ U₁ tHalf)).re +
       (L (weightedOseenTerm hβ0.le 0 2 1 U₁ U₁ tHalf)).re +
       (L (weightedOseenTerm hβ0.le 0 1 2 U₁ U₁ tHalf)).re +
       (L (weightedOseenTerm hβ0.le 0 2 2 U₁ U₁ tHalf)).re) := by
    rw [weightedOseenBilinear_apply]
    simp only [Fin.sum_univ_three, map_add, Complex.add_re]; ring
  rw [hsum]
  have hneg (k l : Fin 3) :
      -(‖weightedOseenTerm hβ0.le 0 k l U₁ U₁ tHalf‖) ≤
        (L (weightedOseenTerm hβ0.le 0 k l U₁ U₁ tHalf)).re := by
    have hab := (Complex.abs_re_le_norm _).trans (norm_evalUnweightedFourierInvCLM_apply_le
      hβ0.le (tHalf.2.2.trans (by norm_num)) x₀ (weightedOseenTerm hβ0.le 0 k l U₁ U₁ tHalf))
    linarith [(abs_le.mp hab).1]
  have hM0 (s : Set.Icc (0 : ℝ) 1) : ‖U₁ s 0‖ ≤ M₀ :=
    norm_inflationLinearPath_zero_le hα₀ hγ0 hβ1 r s
  have hM12 (s : Set.Icc (0 : ℝ) 1) : ‖U₁ s 1‖ + ‖U₁ s 2‖ ≤ M₁₂ :=
    norm_inflationLinearPath_one_add_two_le hα₀ hγ0 hβ1 r s
  have hM1 (s : Set.Icc (0 : ℝ) 1) : ‖U₁ s 1‖ ≤ M₁₂ := by linarith [hM12 s, norm_nonneg (U₁ s 2)]
  have hM2_le (s : Set.Icc (0 : ℝ) 1) : ‖U₁ s 2‖ ≤ M₁₂ := by linarith [hM12 s, norm_nonneg (U₁ s 1)]
  have h00 := norm_weightedOseenTerm_gain_le (j := 0) (k := 0) (l := 0) (Or.inl rfl)
    hβ0 hM0 hM0 tHalf
  have h10 := norm_weightedOseenTerm_gain_le (j := 0) (k := 1) (l := 0) (Or.inl rfl)
    hβ0 hM1 hM0 tHalf
  have h20 := norm_weightedOseenTerm_gain_le (j := 0) (k := 2) (l := 0) (Or.inl rfl)
    hβ0 hM2_le hM0 tHalf
  have h02 := norm_weightedOseenTerm_002_half_le hα₀ hγ0 hβ1 r
  have h11 := norm_weightedOseenTerm_011_half_le hα₀ hγ0 hβ1 r
  have h21 : ‖weightedOseenTerm hβ0.le 0 2 1 U₁ U₁ tHalf‖ ≤
      154 * α₀ ^ 2 * γ * K * (β⁻¹ * K₁ + 2 * γ * K) := by
    refine (norm_weightedOseenTerm_le hβ0.le 0 2 1 U₁ U₁ tHalf).trans ?_
    have heq : (∫ s in Ioo (0 : ℝ) (1 / 2), (1 / 2 - s) ^ (-1 / 2 : ℝ) *
        ‖U₁ (clamp01Icc s) 2‖ * ‖U₁ (clamp01Icc s) 1‖) =
      γ * ∫ s in Ioo (0 : ℝ) (1 / 2), (1 / 2 - s) ^ (-1 / 2 : ℝ) *
        ‖U₁ (clamp01Icc s) 0‖ * ‖U₁ (clamp01Icc s) 2‖ := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
        rw [norm_inflationLinearPath_one_eq hγ0]; ring
    rw [heq]
    exact (mul_le_mul_of_nonneg_left (integral_rpow_half_norm_0_2_half_le hα₀ hγ0 hβ1 r) hγ0
      ).trans_eq (by ring)
  have hM2_at (s : Set.Icc (0 : ℝ) 1) : ‖U₁ s 2‖ ≤ M₂ := by
    have hb := norm_inflationLinearPath_two_at_le hα₀ hγ0 hβ1 r s
    have hS0 : ∑ m ∈ Finset.range r, Real.exp (-(Real.pi ^ 2 * s.1 * shellFreq m ^ 2)) ≤ (r : ℝ) :=
      (Finset.sum_le_sum fun m _ ↦
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity [s.2.1]))).trans (by simp)
    exact hb.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have h12_22 : ‖weightedOseenTerm hβ0.le 0 1 2 U₁ U₁ tHalf‖ +
      ‖weightedOseenTerm hβ0.le 0 2 2 U₁ U₁ tHalf‖ ≤
      (58 * α₀ * γ * K + 12 * α₀ * β⁻¹ * K₁) * M₂ := by
    have hint_k (k : Fin 3) : IntegrableOn (fun s : ℝ ↦ (1 / 2 - s) ^ (-1 / 2 : ℝ) *
        ‖U₁ (clamp01Icc s) k‖) (Ioo (0 : ℝ) (1 / 2)) volume :=
      (integrableOn_rpow_half_Ioo_half.const_mul ‖U₁‖).mono'
        (((ContinuousOn.mul (fun s (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) ↦ (ContinuousAt.rpow_const
          (continuous_const.sub continuous_id).continuousAt (Or.inl (sub_pos.mpr hs.2).ne')
          ).continuousWithinAt) (continuous_norm.comp ((continuous_apply k).comp
            (U₁.continuous.comp continuous_clamp01Icc))).continuousOn)).aestronglyMeasurable
          measurableSet_Ioo)
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
          rw [Real.norm_of_nonneg (by positivity [sub_pos.mpr hs.2]), mul_comm ‖U₁‖]
          exact mul_le_mul_of_nonneg_left
            ((norm_le_pi_norm _ k).trans (ContinuousMap.norm_coe_le_norm U₁ _))
            (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))
    have hstep (k : Fin 3) : ‖weightedOseenTerm hβ0.le 0 k 2 U₁ U₁ tHalf‖ ≤
        (∫ s in Ioo (0 : ℝ) (1 / 2), (1 / 2 - s) ^ (-1 / 2 : ℝ) * ‖U₁ (clamp01Icc s) k‖) * M₂ := by
      refine (norm_weightedOseenTerm_le hβ0.le 0 k 2 U₁ U₁ tHalf).trans ?_
      rw [← integral_mul_const]
      exact setIntegral_mono_on (integrableOn_rpow_half_prod_half U₁ k 2) ((hint_k k).mul_const M₂)
        measurableSet_Ioo fun s hs ↦
          mul_le_mul_of_nonneg_left (hM2_at _) (by positivity [sub_pos.mpr hs.2])
    have hsum_I : (∫ s in Ioo (0 : ℝ) (1 / 2), (1 / 2 - s) ^ (-1 / 2 : ℝ) * ‖U₁ (clamp01Icc s) 1‖) +
        (∫ s in Ioo (0 : ℝ) (1 / 2), (1 / 2 - s) ^ (-1 / 2 : ℝ) * ‖U₁ (clamp01Icc s) 2‖) ≤
        58 * α₀ * γ * K + 12 * α₀ * β⁻¹ * K₁ := by
      rw [← integral_add (hint_k 1) (hint_k 2)]
      refine (setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ (mul_add _ _ _).symm).le.trans ?_
      exact integral_rpow_half_norm_inflationLinearPath_one_add_two_le hα₀ hγ0 hβ1 r tHalf
    have hM2_nn : 0 ≤ M₂ := by dsimp only [M₂]; positivity
    linarith [hstep 1, hstep 2, mul_le_mul_of_nonneg_right hsum_I hM2_nn]
  have h01_drv := eval_weightedOseenTerm_001_half_lower α₀ hγ0 hβ r
  have hcβ_nn : 0 ≤ cβ * M₀ * M₀ := by dsimp only [cβ, M₀]; positivity
  linarith [hneg 0 0, hneg 1 0, hneg 2 0, hneg 0 2, hneg 1 1, hneg 2 1, hneg 1 2, hneg 2 2]

end HalfTimeBounds

/-! ### 2. Physical-space mild-solution bridge and Bourgain–Pavlović norm inflation -/

section NormInflation

/-- Physical-space velocity field extracted on `ℝ³ × [0, 1]` by unweighting a `WienerPath` `W`
(clamping `t` to `[0, 1]` outside `[0, 1]`). -/
def unweightedVelocity {β : ℝ} (hβ : 0 ≤ β) (W : WienerPath)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j ↦
    (evalUnweightedFourierInvCLM hβ ((clamp01Icc t).2.2.trans (by norm_num)) x
      (W (clamp01Icc t) j)).re

theorem unweightedVelocity_def {β : ℝ} (hβ : 0 ≤ β) (W : WienerPath)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    unweightedVelocity hβ W x t =
      WithLp.toLp 2 fun j ↦
        (evalUnweightedFourierInvCLM hβ ((clamp01Icc t).2.2.trans (by norm_num)) x
          (W (clamp01Icc t) j)).re := rfl

@[simp, grind =]
theorem unweightedVelocity_apply {β : ℝ} (hβ : 0 ≤ β) (W : WienerPath)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (j : Fin 3) :
    unweightedVelocity hβ W x t j =
      (evalUnweightedFourierInvCLM hβ ((clamp01Icc t).2.2.trans (by norm_num)) x
        (W (clamp01Icc t) j)).re := rfl

/-- Joint continuity of every coordinate of `unweightedVelocity hβ W` on `ℝ³ × ℝ`. -/
theorem continuous_uncurry_unweightedVelocity_coord {β : ℝ} (hβ : 0 ≤ β) (W : WienerPath)
    (j : Fin 3) :
    Continuous (Function.uncurry fun x t ↦ unweightedVelocity hβ W x t j) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, t₀⟩
  set s₀ := clamp01Icc t₀
  have hs₀_int := L1.integrable_coeFn (W s₀ j)
  have hspatial : Continuous (fun x : E3 ↦ unweightedVelocity hβ W x t₀ j) := by
    simp only [unweightedVelocity_apply, evalUnweightedFourierInvCLM_apply]
    exact Complex.continuous_re.comp
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (-innerSL ℝ).continuous₂
        (integrable_unweightFun hβ (s₀.2.2.trans (by norm_num)) hs₀_int))
  have hdiff_tend : Tendsto (fun p : E3 × ℝ ↦
      unweightedVelocity hβ W p.1 p.2 j - unweightedVelocity hβ W p.1 t₀ j)
      (𝓝 (x₀, t₀)) (𝓝 0) := by
    have hW_cont : Continuous (fun p : E3 × ℝ ↦ W (clamp01Icc p.2) j) :=
      (continuous_apply j).comp (W.continuous.comp (continuous_clamp01Icc.comp continuous_snd))
    have hnorm_tend : Tendsto (fun p : E3 × ℝ ↦ ‖W (clamp01Icc p.2) j - W s₀ j‖)
        (𝓝 (x₀, t₀)) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hW_cont.continuousAt (x := (x₀, t₀))).tendsto
    have hwt_tend : Tendsto (fun p : E3 × ℝ ↦ ∫ ξ : E3,
        |Real.exp (-((2 - (clamp01Icc p.2).1) * β * |ξ 0|)) -
          Real.exp (-((2 - s₀.1) * β * |ξ 0|))| * ‖(W s₀ j : E3 → ℂ) ξ‖)
        (𝓝 (x₀, t₀)) (𝓝 0) := by
      have hint0 : Tendsto (fun p : E3 × ℝ ↦ ∫ ξ : E3,
          |Real.exp (-((2 - (clamp01Icc p.2).1) * β * |ξ 0|)) -
            Real.exp (-((2 - s₀.1) * β * |ξ 0|))| * ‖(W s₀ j : E3 → ℂ) ξ‖)
          (𝓝 (x₀, t₀)) (𝓝 (∫ _ξ : E3, (0 : ℝ))) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (bound := fun ξ : E3 ↦ 2 * ‖(W s₀ j : E3 → ℂ) ξ‖) ?_ ?_ (hs₀_int.norm.const_mul 2) ?_
        · exact .of_forall fun p ↦
            (((Real.continuous_exp.comp ((continuous_const.mul
              ((EuclideanSpace.proj (0 : Fin 3)).continuous.abs)).neg)).sub
              (Real.continuous_exp.comp ((continuous_const.mul
                ((EuclideanSpace.proj (0 : Fin 3)).continuous.abs)).neg))).abs
              ).aestronglyMeasurable.mul hs₀_int.norm.aestronglyMeasurable
        · exact .of_forall fun p ↦ .of_forall fun ξ ↦ by
            have he1 : Real.exp (-((2 - (clamp01Icc p.2).1) * β * |ξ 0|)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr
                (mul_nonneg (mul_nonneg (by linarith [(clamp01Icc p.2).2.2]) hβ) (abs_nonneg _)))
            have he2 : Real.exp (-((2 - s₀.1) * β * |ξ 0|)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr
                (mul_nonneg (mul_nonneg (by linarith [s₀.2.2]) hβ) (abs_nonneg _)))
            have habs : |Real.exp (-((2 - (clamp01Icc p.2).1) * β * |ξ 0|)) -
                Real.exp (-((2 - s₀.1) * β * |ξ 0|))| ≤ 2 :=
              abs_le.mpr ⟨by linarith [(Real.exp_pos (-((2 - (clamp01Icc p.2).1) * β * |ξ 0|))).le],
                by linarith [(Real.exp_pos (-((2 - s₀.1) * β * |ξ 0|))).le]⟩
            rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
            exact mul_le_mul_of_nonneg_right habs (norm_nonneg _)
        · refine .of_forall fun ξ ↦ ?_
          have hc : Continuous (fun p : E3 × ℝ ↦
              |Real.exp (-((2 - (clamp01Icc p.2).1) * β * |ξ 0|)) -
                Real.exp (-((2 - s₀.1) * β * |ξ 0|))| * ‖(W s₀ j : E3 → ℂ) ξ‖) := by
            have hcl_c : Continuous (fun p : E3 × ℝ ↦ (clamp01Icc p.2).1) :=
              continuous_subtype_val.comp (continuous_clamp01Icc.comp continuous_snd)
            fun_prop
          have ht := (hc.continuousAt (x := (x₀, t₀))).tendsto
          have hz : |Real.exp (-((2 - (clamp01Icc t₀).1) * β * |ξ 0|)) -
              Real.exp (-((2 - s₀.1) * β * |ξ 0|))| *
              ‖(W s₀ j : E3 → ℂ) ξ‖ = 0 := by
            dsimp only [s₀]; rw [sub_self, abs_zero, zero_mul]
          rwa [hz] at ht
      simpa only [integral_zero] using hint0
    have hsum_zero : Tendsto (fun p : E3 × ℝ ↦
        ‖W (clamp01Icc p.2) j - W s₀ j‖ + ∫ ξ : E3,
          |Real.exp (-((2 - (clamp01Icc p.2).1) * β * |ξ 0|)) -
            Real.exp (-((2 - s₀.1) * β * |ξ 0|))| * ‖(W s₀ j : E3 → ℂ) ξ‖)
        (𝓝 (x₀, t₀)) (𝓝 0) := by
      simpa only [add_zero] using hnorm_tend.add hwt_tend
    refine squeeze_zero_norm' (.of_forall fun p ↦ ?_) hsum_zero
    rw [Real.norm_eq_abs]
    set s := clamp01Icc p.2
    have hsplit : unweightedVelocity hβ W p.1 p.2 j - unweightedVelocity hβ W p.1 t₀ j =
        (evalUnweightedFourierInvCLM hβ (s.2.2.trans (by norm_num)) p.1 (W s j - W s₀ j)).re +
        ((evalUnweightedFourierInvCLM hβ (s.2.2.trans (by norm_num)) p.1 (W s₀ j)).re -
          (evalUnweightedFourierInvCLM hβ (s₀.2.2.trans (by norm_num)) p.1 (W s₀ j)).re) := by
      simp only [unweightedVelocity_apply, map_sub, Complex.sub_re, s, s₀]; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (Complex.abs_re_le_norm _).trans
        (norm_evalUnweightedFourierInvCLM_apply_le _ _ _ _)
    · rw [← Complex.sub_re]
      refine (Complex.abs_re_le_norm _).trans ?_
      simp only [evalUnweightedFourierInvCLM_apply, Real.fourierInv_eq]
      have hi1 : Integrable (fun ξ : E3 ↦
          𝐞 (⟪ξ, p.1⟫) • unweightFun β s.1 (W s₀ j) ξ) volume :=
        (integrable_unweightFun hβ (s.2.2.trans (by norm_num)) hs₀_int).norm.mono'
          ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)
            ).aestronglyMeasurable.smul
            (integrable_unweightFun hβ (s.2.2.trans (by norm_num)) hs₀_int).aestronglyMeasurable)
          (.of_forall fun _ ↦ by rw [Circle.norm_smul])
      have hi2 : Integrable (fun ξ : E3 ↦
          𝐞 (⟪ξ, p.1⟫) • unweightFun β s₀.1 (W s₀ j) ξ) volume :=
        (integrable_unweightFun hβ (s₀.2.2.trans (by norm_num)) hs₀_int).norm.mono'
          ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)
            ).aestronglyMeasurable.smul
            (integrable_unweightFun hβ (s₀.2.2.trans (by norm_num)) hs₀_int).aestronglyMeasurable)
          (.of_forall fun _ ↦ by rw [Circle.norm_smul])
      have hdiff_int : Integrable (fun ξ : E3 ↦
          |Real.exp (-((2 - s.1) * β * |ξ 0|)) - Real.exp (-((2 - s₀.1) * β * |ξ 0|))| *
            ‖(W s₀ j : E3 → ℂ) ξ‖) volume := by
        refine (hs₀_int.norm.const_mul 2).mono'
          ((((Real.continuous_exp.comp ((continuous_const.mul
            ((EuclideanSpace.proj (0 : Fin 3)).continuous.abs)).neg)).sub
            (Real.continuous_exp.comp ((continuous_const.mul
              ((EuclideanSpace.proj (0 : Fin 3)).continuous.abs)).neg))).abs
            ).aestronglyMeasurable.mul hs₀_int.norm.aestronglyMeasurable)
          (.of_forall fun ξ ↦ ?_)
        have he1 : Real.exp (-((2 - s.1) * β * |ξ 0|)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr
            (mul_nonneg (mul_nonneg (by linarith [s.2.2]) hβ) (abs_nonneg _)))
        have he2 : Real.exp (-((2 - s₀.1) * β * |ξ 0|)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr
            (mul_nonneg (mul_nonneg (by linarith [s₀.2.2]) hβ) (abs_nonneg _)))
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right
          (abs_le.mpr ⟨by linarith [(Real.exp_pos (-((2 - s.1) * β * |ξ 0|))).le],
            by linarith [(Real.exp_pos (-((2 - s₀.1) * β * |ξ 0|))).le]⟩) (norm_nonneg _)
      rw [← integral_sub hi1 hi2]
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono (hi1.sub hi2).norm hdiff_int fun ξ ↦ ?_)
      dsimp only [Pi.sub_apply]
      rw [← smul_sub, Circle.norm_smul]
      change ‖(Real.exp (-((2 - s.1) * β * |ξ 0|)) : ℂ) * (W s₀ j : E3 → ℂ) ξ -
          (Real.exp (-((2 - s₀.1) * β * |ξ 0|)) : ℂ) * (W s₀ j : E3 → ℂ) ξ‖ ≤ _
      rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h1 : Tendsto (fun p : E3 × ℝ ↦ unweightedVelocity hβ W p.1 t₀ j)
      (𝓝 (x₀, t₀)) (𝓝 (unweightedVelocity hβ W x₀ t₀ j)) :=
    (hspatial.comp continuous_fst).continuousAt (x := (x₀, t₀)) |>.tendsto
  have hadd := h1.add hdiff_tend
  rw [add_zero] at hadd
  refine (tendsto_congr fun p ↦ ?_).mp hadd
  dsimp only [Function.uncurry]; ring

/-- Unweighting `U₁ + Y` for a Hermitian fixed point `Y` of `weightedOseenBilinear`
produces a genuine physical-space mild Navier–Stokes solution on `ℝ³ × (0, 1)`. -/
theorem isMildNavierStokesSolution_unweightedVelocity {α₀ γ β : ℝ} (hβ0 : 0 < β) (r : ℕ)
    {Y : WienerPath} (hY_herm : IsHermitianPath Y)
    (hY_fix : Y = weightedOseenBilinear hβ0.le
      (inflationLinearPath α₀ γ hβ0 r + Y) (inflationLinearPath α₀ γ hβ0 r + Y)) :
    IsMildNavierStokesSolution 1 (inflationDataVec α₀ γ hβ0 r)
      (unweightedVelocity hβ0.le (inflationLinearPath α₀ γ hβ0 r + Y)) := by
  set U₁ := inflationLinearPath α₀ γ hβ0 r
  set W := U₁ + Y
  have hW_herm : IsHermitianPath W := (isHermitianPath_inflationLinearPath α₀ γ hβ0 r).add hY_herm
  intro x t ht ht1
  have ht_le1 : t ≤ 1 := by
    rw [← ENNReal.ofReal_one] at ht1
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp ht1 |>.le
  have hcl : clamp01Icc t = ⟨t, ht.le, ht_le1⟩ :=
    Subtype.ext (clamp01_eq_of_mem ⟨ht.le, ht_le1⟩)
  ext j
  simp only [PiLp.add_apply, unweightedVelocity_apply, hcl]
  change (evalUnweightedFourierInvCLM hβ0.le (ht_le1.trans (by norm_num)) x
      (U₁ ⟨t, ht.le, ht_le1⟩ j + Y ⟨t, ht.le, ht_le1⟩ j)).re =
    vecHeatExtension (inflationDataVec α₀ γ hβ0 r) x t j +
      oseenBilinear (unweightedVelocity hβ0.le W) (unweightedVelocity hβ0.le W) x t j
  rw [map_add, Complex.add_re,
    evalUnweightedFourierInvCLM_inflationLinearPath α₀ γ hβ0 r ⟨t, ht.le, ht_le1⟩ ht x j]
  congr 1
  have hY_apply : Y ⟨t, ht.le, ht_le1⟩ j = weightedOseenBilinear hβ0.le W W ⟨t, ht.le, ht_le1⟩ j :=
    congrArg (fun P : WienerPath ↦ P ⟨t, ht.le, ht_le1⟩ j) hY_fix
  rw [hY_apply, evalUnweightedFourierInvCLM_weightedOseenBilinear hβ0.le hW_herm hW_herm
    ⟨t, ht.le, ht_le1⟩ x j, oseenBilinear_apply]
  rfl


end NormInflation

end MeasureTheory
