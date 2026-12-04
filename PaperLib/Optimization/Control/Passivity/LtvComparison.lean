/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.Passivity.LtvRegularity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import PaperLib.Analysis.Calculus.MonotoneDerivative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Comparison Principles and Upper Fundamental Theorem for $\mathrm{AUC}_{\mathrm{loc}}$ Matrices

Comparison inequalities, matrix entrywise calculus, and an upper fundamental theorem of calculus
for locally absolutely upper semicontinuous ($\mathrm{AUC}_{\mathrm{loc}}$) Hermitian matrix
families over `ℝ` or `ℂ`:

1. **Scalar AC exponential decay comparison**: exponential Gronwall comparison for scalar
   absolutely continuous functions satisfying `deriv Φ t ≤ -γ * Φ t` almost everywhere, both on
   compact intervals `[t₀, T]` and on arbitrary order-connected domains `T ⊆ ℝ`.
2. **Scalar AC square-root ISS comparison**: via $\varepsilon$-regularization
   $\Psi_\varepsilon(t) = \sqrt{\Phi(t) + \varepsilon^2}$, square-root dissipation comparison for
   `deriv Φ t ≤ -2 * δ * Φ t + K * w t * √(Φ t)` and the $L^\infty$ input convolution bound.
3. **Matrix entrywise derivative and quadratic form chain rule**: `PaperLib.Dynamics.matrixDeriv`,
   interior and a.e. preservation of Hermitianness for `PaperLib.Dynamics.IsLocallyAUCOn` families,
   and the derivative rule for
   `t ↦ (1 / 2) * RCLike.re ⟪h t, (Q t).toEuclideanLin (h t)⟫_𝕜`.
4. **Upper fundamental theorem of calculus for $\mathrm{AUC}_{\mathrm{loc}}$**: Jordan-type
   decomposition of bounded-variation upper-variation functions into an AC part and a monotone
   part to obtain `f b - f a ≤ ∫ t in a..b, deriv f t`, lifted to `IsLocallyAUCOn` quadratic
   forms along `IsLocallyACOn` trajectories.
5. **Non-vacuity and sharpness witnesses**: equality for `t ↦ Real.exp (-γ * t)` in scalar
   exponential comparison, strict inequality for a downward step jump in $\mathrm{AUC}$, and
   failure of the bound for an upward step jump.

All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.Dynamics.ac_le_mul_exp_of_ae_deriv_le`,
  `PaperLib.Dynamics.isLocallyACOn_le_mul_exp_of_ae_deriv_le`.
* `PaperLib.Dynamics.sqrt_le_exp_add_integral_of_ae_deriv_le`,
  `PaperLib.Dynamics.integral_exp_neg_mul_norm_le_eLpNorm_top`.
* `PaperLib.Dynamics.matrixDeriv`, `PaperLib.Dynamics.matrixDeriv_def`,
  `PaperLib.Dynamics.matrixDeriv_apply`,
  `PaperLib.Dynamics.isHermitian_matrixDeriv_of_mem_interior`,
  `PaperLib.Dynamics.ae_isHermitian_matrixDeriv_of_isLocallyAUCOn`,
  `PaperLib.Dynamics.hasDerivAt_half_re_inner_matrix`.
* `PaperLib.Dynamics.intervalIntegral_deriv_ge_sub_of_auc`,
  `PaperLib.Dynamics.re_inner_sub_le_integral_of_isLocallyAUCOn`.
* `PaperLib.Dynamics.exp_neg_mul_ac_and_eq_comparison`,
  `PaperLib.Dynamics.stepDrop_auc_and_sub_lt_intervalIntegral_deriv`,
  `PaperLib.Dynamics.stepJump_not_auc_and_not_sub_le_intervalIntegral_deriv`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal Topology Interval

namespace PaperLib.Dynamics

section ScalarComparison

private lemma ac_exp_mul (γ t₀ T : ℝ) :
    AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (γ * t)) t₀ T :=
  ((contDiff_const.mul contDiff_id).exp : ContDiff ℝ 1 _).contDiffOn.absolutelyContinuousOnInterval

private lemma hasDerivAt_exp_mul (γ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (γ * s)) (γ * Real.exp (γ * t)) t := by
  simpa only [mul_one, mul_comm (Real.exp (γ * t)) γ] using ((hasDerivAt_id' t).const_mul γ).exp

/-- Scalar exponential decay comparison on a compact interval `[t₀, T]`: if `Φ` is absolutely
continuous on `[t₀, T]` and `deriv Φ t ≤ -γ * Φ t` holds almost everywhere on `Icc t₀ T`, then
`Φ T ≤ Φ t₀ * Real.exp (-γ * (T - t₀))`. -/
theorem ac_le_mul_exp_of_ae_deriv_le {Φ : ℝ → ℝ} {t₀ T γ : ℝ} (hle : t₀ ≤ T)
    (hΦ : AbsolutelyContinuousOnInterval Φ t₀ T)
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc t₀ T), deriv Φ t ≤ -γ * Φ t) :
    Φ T ≤ Φ t₀ * Real.exp (-γ * (T - t₀)) := by
  let g : ℝ → ℝ := fun t ↦ Φ t * Real.exp (γ * t)
  have hg : AbsolutelyContinuousOnInterval g t₀ T := hΦ.mul (ac_exp_mul γ t₀ T)
  have hdiff_ae : ∀ᵐ t, t ∈ Icc t₀ T → DifferentiableAt ℝ Φ t := by
    filter_upwards [hΦ.ae_differentiableAt] with t ht hmem
    exact ht (uIcc_of_le hle ▸ hmem)
  have hnonpos : ∀ᵐ t ∂volume.restrict (Icc t₀ T), deriv g t ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hdiff_ae, (ae_restrict_iff' measurableSet_Icc).mp hderiv] with t hdt hle_t hm
    have hdg := (hdt hm).hasDerivAt.mul (hasDerivAt_exp_mul γ t)
    change deriv (Φ * fun s ↦ Real.exp (γ * s)) t ≤ 0
    rw [hdg.deriv, show deriv Φ t * Real.exp (γ * t) + Φ t * (γ * Real.exp (γ * t)) =
      (deriv Φ t + γ * Φ t) * Real.exp (γ * t) by ring]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hle_t hm]) (Real.exp_pos _).le
  have hint_nonpos : ∫ t in t₀..T, deriv g t ≤ 0 := by
    simpa using intervalIntegral.integral_mono_ae_restrict hle hg.intervalIntegrable_deriv
      intervalIntegrable_const hnonpos
  rw [hg.integral_deriv_eq_sub] at hint_nonpos
  have hg_le : Φ T * Real.exp (γ * T) ≤ Φ t₀ * Real.exp (γ * t₀) := by
    dsimp only [g] at hint_nonpos; linarith
  calc Φ T = (Φ T * Real.exp (γ * T)) * Real.exp (-(γ * T)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ (Φ t₀ * Real.exp (γ * t₀)) * Real.exp (-(γ * T)) :=
        mul_le_mul_of_nonneg_right hg_le (Real.exp_pos _).le
    _ = Φ t₀ * Real.exp (-γ * (T - t₀)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Global scalar exponential decay comparison on an arbitrary order-connected set `T : Set ℝ`:
if `Φ` is locally absolutely continuous on `T` and `deriv Φ t ≤ -γ * Φ t` holds almost everywhere
on `T`, then `Φ t ≤ Φ t₀ * Real.exp (-γ * (t - t₀))` for all `t₀ ≤ t` in `T`. -/
theorem isLocallyACOn_le_mul_exp_of_ae_deriv_le {T : Set ℝ} (hT : T.OrdConnected)
    {Φ : ℝ → ℝ} {γ : ℝ} (hΦ : IsLocallyACOn T Φ)
    (hderiv : ∀ᵐ s ∂volume.restrict T, deriv Φ s ≤ -γ * Φ s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T) (hle : t₀ ≤ t) :
    Φ t ≤ Φ t₀ * Real.exp (-γ * (t - t₀)) :=
  ac_le_mul_exp_of_ae_deriv_le hle (hΦ t₀ t hle (hT.out ht₀ ht))
    (ae_restrict_of_ae_restrict_of_subset (hT.out ht₀ ht) hderiv)

/-- Sharpness witness for scalar exponential decay comparison: `Φ t = Real.exp (-γ * t)` is
absolutely continuous on `[t₀, T]`, satisfies `deriv Φ t = -γ * Φ t` everywhere, and attains
equality in `PaperLib.Dynamics.ac_le_mul_exp_of_ae_deriv_le`. -/
theorem exp_neg_mul_ac_and_eq_comparison (γ t₀ T : ℝ) :
    AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (-γ * t)) t₀ T ∧
    (∀ t : ℝ, deriv (fun s ↦ Real.exp (-γ * s)) t = -γ * Real.exp (-γ * t)) ∧
    Real.exp (-γ * T) = Real.exp (-γ * t₀) * Real.exp (-γ * (T - t₀)) := by
  refine ⟨ac_exp_mul (-γ) t₀ T, fun t ↦ (hasDerivAt_exp_mul (-γ) t).deriv, ?_⟩
  rw [← Real.exp_add]; congr 1; ring

private lemma lipschitzOnWith_sqrt_Ici {ε : ℝ} (hε : 0 < ε) :
    LipschitzOnWith (⟨(2 * ε)⁻¹, by positivity⟩ : ℝ≥0) Real.sqrt (Ici (ε ^ 2)) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hsx : ε ≤ Real.sqrt x := by simpa [Real.sqrt_sq hε.le] using Real.sqrt_le_sqrt hx
  have hsy : ε ≤ Real.sqrt y := by simpa [Real.sqrt_sq hε.le] using Real.sqrt_le_sqrt hy
  have hprod : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) = x - y := by
    nlinarith [Real.sq_sqrt ((sq_nonneg ε).trans hx), Real.sq_sqrt ((sq_nonneg ε).trans hy)]
  have habs : |Real.sqrt x - Real.sqrt y| * (Real.sqrt x + Real.sqrt y) = |x - y| := by
    rw [← abs_of_nonneg (by linarith : 0 ≤ Real.sqrt x + Real.sqrt y), ← abs_mul, hprod]
  have hdiv : |Real.sqrt x - Real.sqrt y| = |x - y| / (Real.sqrt x + Real.sqrt y) :=
    eq_div_of_mul_eq (by linarith) habs
  rw [Real.dist_eq, Real.dist_eq, hdiv, div_eq_inv_mul, mul_comm]
  change |x - y| * (Real.sqrt x + Real.sqrt y)⁻¹ ≤ (2 * ε)⁻¹ * |x - y|
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (by linarith)) (abs_nonneg _)

/-- Scalar square-root ISS comparison on `[t₀, T]`: if `Φ` is absolutely continuous and
nonnegative on `[t₀, T]`, `w` is nonnegative and integrable on `[t₀, T]`, and
`deriv Φ t ≤ -2 * δ * Φ t + K * w t * √(Φ t)` holds a.e. on `Icc t₀ T` (`0 < δ`, `0 ≤ K`),
then `√(Φ T) ≤ √(Φ t₀) * exp (-δ * (T - t₀)) + (K / 2) * ∫ τ in t₀..T, exp (-δ * (T - τ)) * w τ`.
-/
theorem sqrt_le_exp_add_integral_of_ae_deriv_le {Φ w : ℝ → ℝ} {t₀ T δ K : ℝ}
    (hle : t₀ ≤ T) (hδ : 0 < δ) (hK : 0 ≤ K)
    (hΦ : AbsolutelyContinuousOnInterval Φ t₀ T) (hΦ_nn : ∀ t ∈ Icc t₀ T, 0 ≤ Φ t)
    (hw_int : IntegrableOn w (Icc t₀ T)) (hw_nn : ∀ t ∈ Icc t₀ T, 0 ≤ w t)
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc t₀ T),
      deriv Φ t ≤ -2 * δ * Φ t + K * w t * Real.sqrt (Φ t)) :
    Real.sqrt (Φ T) ≤ Real.sqrt (Φ t₀) * Real.exp (-δ * (T - t₀)) +
      (K / 2) * ∫ τ in t₀..T, Real.exp (-δ * (T - τ)) * w τ := by
  have hreg : ∀ ε : ℝ, 0 < ε → Real.sqrt (Φ T + ε ^ 2) ≤
      Real.sqrt (Φ t₀ + ε ^ 2) * Real.exp (-δ * (T - t₀)) +
        (K / 2) * (∫ τ in t₀..T, Real.exp (-δ * (T - τ)) * w τ) +
        δ * ε * ∫ τ in t₀..T, Real.exp (-δ * (T - τ)) := by
    intro ε hε
    let Ψ : ℝ → ℝ := fun t ↦ Real.sqrt (Φ t + ε ^ 2)
    let F : ℝ → ℝ := fun t ↦ Real.exp (δ * t) * Ψ t
    have hshift_ac : AbsolutelyContinuousOnInterval (fun t ↦ Φ t + ε ^ 2) t₀ T :=
      hΦ.add ((LipschitzWith.const (ε ^ 2)).lipschitzOnWith.absolutelyContinuousOnInterval)
    have hmaps : MapsTo (fun t ↦ Φ t + ε ^ 2) (uIcc t₀ T) (Ici (ε ^ 2)) := fun t ht ↦ by
      rw [uIcc_of_le hle] at ht; change ε ^ 2 ≤ Φ t + ε ^ 2; linarith [hΦ_nn t ht]
    have hF_ac : AbsolutelyContinuousOnInterval F t₀ T :=
      (ac_exp_mul δ t₀ T).mul
        ((lipschitzOnWith_sqrt_Ici hε).comp_absolutelyContinuousOnInterval hmaps hshift_ac)
    have hdiff_ae : ∀ᵐ t, t ∈ Icc t₀ T → DifferentiableAt ℝ Φ t := by
      filter_upwards [hΦ.ae_differentiableAt] with t ht hmem
      exact ht (uIcc_of_le hle ▸ hmem)
    have hle_ae : ∀ᵐ τ ∂volume.restrict (Icc t₀ T),
        deriv F τ ≤ Real.exp (δ * τ) * (δ * ε + (K / 2) * w τ) := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hdiff_ae, (ae_restrict_iff' measurableSet_Icc).mp hderiv] with τ hdt hle_τ hτ
      have hΦτ : 0 ≤ Φ τ := hΦ_nn τ hτ
      have hwτ : 0 ≤ w τ := hw_nn τ hτ
      have hpos : 0 < Φ τ + ε ^ 2 := by positivity
      have hΨ_ge : ε ≤ Ψ τ := by
        simpa [Ψ, Real.sqrt_sq hε.le] using Real.sqrt_le_sqrt (by linarith : ε ^ 2 ≤ Φ τ + ε ^ 2)
      have hΨ_pos : 0 < Ψ τ := hε.trans_le hΨ_ge
      have hdΨ : HasDerivAt Ψ (deriv Φ τ / (2 * Ψ τ)) τ :=
        ((hdt hτ).hasDerivAt.add_const (ε ^ 2)).sqrt hpos.ne'
      have hdF : HasDerivAt F
          (δ * Real.exp (δ * τ) * Ψ τ + Real.exp (δ * τ) * (deriv Φ τ / (2 * Ψ τ))) τ :=
        (hasDerivAt_exp_mul δ τ).mul hdΨ
      rw [hdF.deriv]
      have hsq : Ψ τ * Ψ τ = Φ τ + ε ^ 2 := Real.mul_self_sqrt hpos.le
      have hcomb : δ * Real.exp (δ * τ) * Ψ τ + Real.exp (δ * τ) * (deriv Φ τ / (2 * Ψ τ)) =
          Real.exp (δ * τ) * ((2 * δ * (Φ τ + ε ^ 2) + deriv Φ τ) / (2 * Ψ τ)) := by
        field_simp [hΨ_pos.ne']; nlinarith [hsq]
      rw [hcomb]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hnum : 2 * δ * (Φ τ + ε ^ 2) + deriv Φ τ ≤ 2 * δ * ε ^ 2 + K * w τ * Ψ τ := by
        have h1 : 2 * δ * (Φ τ + ε ^ 2) + deriv Φ τ ≤
            2 * δ * ε ^ 2 + K * w τ * Real.sqrt (Φ τ) := by linarith [hle_τ hτ]
        exact h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])) (mul_nonneg hK hwτ)) _)
      have hsplit : (2 * δ * ε ^ 2 + K * w τ * Ψ τ) / (2 * Ψ τ) =
          δ * ε * (ε / Ψ τ) + (K / 2) * w τ := by field_simp [hΨ_pos.ne']
      calc (2 * δ * (Φ τ + ε ^ 2) + deriv Φ τ) / (2 * Ψ τ)
          ≤ δ * ε * (ε / Ψ τ) + (K / 2) * w τ :=
            (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq hsplit
        _ ≤ δ * ε * 1 + (K / 2) * w τ := add_le_add_left
            (mul_le_mul_of_nonneg_left ((div_le_one hΨ_pos).mpr hΨ_ge) (mul_nonneg hδ.le hε.le)) _
        _ = δ * ε + (K / 2) * w τ := by ring
    have hw_i : IntervalIntegrable w volume t₀ T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr hw_int
    have hexp_w : IntervalIntegrable (fun τ ↦ Real.exp (δ * τ) * w τ) volume t₀ T :=
      hw_i.continuousOn_mul (g := fun τ : ℝ ↦ Real.exp (δ * τ))
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hexp_c : IntervalIntegrable (fun τ ↦ Real.exp (δ * τ) * (δ * ε)) volume t₀ T :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_const).intervalIntegrable _ _
    have hrhs_fn : (fun τ ↦ Real.exp (δ * τ) * (δ * ε + (K / 2) * w τ)) =
        fun τ ↦ Real.exp (δ * τ) * (δ * ε) + (K / 2) * (Real.exp (δ * τ) * w τ) := by
      ext τ; ring
    have hrhs_int : IntervalIntegrable
        (fun τ ↦ Real.exp (δ * τ) * (δ * ε + (K / 2) * w τ)) volume t₀ T :=
      hrhs_fn ▸ hexp_c.add (hexp_w.const_mul (K / 2))
    have hint_le := intervalIntegral.integral_mono_ae_restrict hle hF_ac.intervalIntegrable_deriv
      hrhs_int hle_ae
    rw [hF_ac.integral_deriv_eq_sub, hrhs_fn,
      intervalIntegral.integral_add hexp_c (hexp_w.const_mul _),
      intervalIntegral.integral_const_mul] at hint_le
    have hmul := mul_le_mul_of_nonneg_left (show F T ≤ F t₀ +
        ((∫ τ in t₀..T, Real.exp (δ * τ) * (δ * ε)) +
          (K / 2) * ∫ τ in t₀..T, Real.exp (δ * τ) * w τ) by linarith)
      (Real.exp_pos (-(δ * T))).le
    have hlhs : Real.exp (-(δ * T)) * F T = Ψ T := by
      dsimp only [F]; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have ht0 : Real.exp (-(δ * T)) * F t₀ = Ψ t₀ * Real.exp (-δ * (T - t₀)) := by
      dsimp only [F]; rw [← mul_assoc, ← Real.exp_add, mul_comm _ (Ψ t₀)]
      congr 2; ring
    have hint1 : Real.exp (-(δ * T)) * ∫ τ in t₀..T, Real.exp (δ * τ) * (δ * ε) =
        δ * ε * ∫ τ in t₀..T, Real.exp (-δ * (T - τ)) := by
      rw [← intervalIntegral.integral_const_mul]
      calc ∫ τ in t₀..T, Real.exp (-(δ * T)) * (Real.exp (δ * τ) * (δ * ε))
          = ∫ τ in t₀..T, (δ * ε) * Real.exp (-δ * (T - τ)) := by
            congr 1; ext τ; rw [← mul_assoc, ← Real.exp_add, mul_comm _ (δ * ε)]; congr 2; ring
        _ = δ * ε * ∫ τ in t₀..T, Real.exp (-δ * (T - τ)) := intervalIntegral.integral_const_mul _ _
    have hint2 : Real.exp (-(δ * T)) * ((K / 2) * ∫ τ in t₀..T, Real.exp (δ * τ) * w τ) =
        (K / 2) * ∫ τ in t₀..T, Real.exp (-δ * (T - τ)) * w τ := by
      rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
      congr 2; ext τ; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hlhs, mul_add, mul_add, ht0, hint1, hint2] at hmul
    dsimp only [Ψ] at hmul
    linarith
  let G : ℝ → ℝ := fun ε ↦ Real.sqrt (Φ t₀ + ε ^ 2) * Real.exp (-δ * (T - t₀)) +
    (K / 2) * (∫ τ in t₀..T, Real.exp (-δ * (T - τ)) * w τ) +
    δ * ε * ∫ τ in t₀..T, Real.exp (-δ * (T - τ))
  have htend : Tendsto G (𝓝[>] 0) (𝓝 (Real.sqrt (Φ t₀) * Real.exp (-δ * (T - t₀)) +
      (K / 2) * ∫ τ in t₀..T, Real.exp (-δ * (T - τ)) * w τ)) := by
    have hG0 : G 0 = Real.sqrt (Φ t₀) * Real.exp (-δ * (T - t₀)) +
        (K / 2) * ∫ τ in t₀..T, Real.exp (-δ * (T - τ)) * w τ := by simp [G]
    rw [← hG0]
    have hG_cont : Continuous G := by
      have h1 : Continuous (fun ε : ℝ ↦ Real.sqrt (Φ t₀ + ε ^ 2) * Real.exp (-δ * (T - t₀))) :=
        (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))).mul continuous_const
      have h2 : Continuous (fun ε : ℝ ↦ δ * ε * ∫ τ in t₀..T, Real.exp (-δ * (T - τ))) :=
        (continuous_const.mul continuous_id).mul continuous_const
      exact (continuous_add.comp (h1.prodMk continuous_const)).add h2
    exact hG_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])).trans (hreg ε hε))

/-- Exponential-weighted norm integral bound by the essential supremum norm: if `t₀ ≤ T`, `0 < δ`,
and `u ∈ L^\infty([t₀, T]; E)`, then
`∫ τ in t₀..T, Real.exp (-δ * (T - τ)) * ‖u τ‖ ≤`
`(eLpNorm u ⊤ (volume.restrict (Icc t₀ T))).toReal / δ`. -/
theorem integral_exp_neg_mul_norm_le_eLpNorm_top {E : Type*} [NormedAddCommGroup E]
    {u : ℝ → E} {t₀ T δ : ℝ} (hle : t₀ ≤ T) (hδ : 0 < δ)
    (hu : MemLp u ⊤ (volume.restrict (Icc t₀ T))) :
    ∫ τ in t₀..T, Real.exp (-δ * (T - τ)) * ‖u τ‖ ≤
      (eLpNorm u ⊤ (volume.restrict (Icc t₀ T))).toReal / δ := by
  let μ := volume.restrict (Icc t₀ T)
  let M : ℝ := (eLpNorm u ⊤ μ).toReal
  have hae_le : ∀ᵐ τ ∂μ, ‖u τ‖ ≤ M := by
    have h1 := ae_le_eLpNormEssSup (f := u) (μ := μ)
    rw [← eLpNorm_exponent_top hu.aestronglyMeasurable] at h1
    filter_upwards [h1] with τ hτ
    have hτ' : ENNReal.ofReal ‖u τ‖ ≤ ENNReal.ofReal M := by
      dsimp only [M]
      rw [ofReal_norm, ENNReal.ofReal_toReal hu.eLpNorm_ne_top]
      exact hτ
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hτ'
  have h_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hlhs_int : IntervalIntegrable (fun τ ↦ Real.exp (-δ * (T - τ)) * ‖u τ‖) volume t₀ T := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr (Integrable.of_bound ?_
      (Real.exp (|δ| * (T - t₀)) * M) ?_)
    · exact ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
        hu.aestronglyMeasurable.norm)
    · filter_upwards [hae_le, ae_restrict_mem measurableSet_Icc] with τ hτ hmem
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_norm]
      have hexp_le : Real.exp (-δ * (T - τ)) ≤ Real.exp (|δ| * (T - t₀)) := Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_right (neg_le_abs δ) (sub_nonneg.mpr hmem.2)).trans
          (mul_le_mul_of_nonneg_left (sub_le_sub_left hmem.1 T) (abs_nonneg δ)))
      exact mul_le_mul hexp_le hτ (norm_nonneg _) (Real.exp_pos _).le
  have hrhs_int : IntervalIntegrable (fun τ ↦ Real.exp (-δ * (T - τ)) * M) volume t₀ T :=
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).mul
      continuous_const).intervalIntegrable _ _
  have hint_le : ∫ τ in t₀..T, Real.exp (-δ * (T - τ)) * ‖u τ‖ ≤
      ∫ τ in t₀..T, Real.exp (-δ * (T - τ)) * M :=
    intervalIntegral.integral_mono_ae_restrict hle hlhs_int hrhs_int
      (hae_le.mono fun _ h ↦ mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
  have hint_eval : ∫ τ in t₀..T, Real.exp (-δ * (T - τ)) * M =
      M * ((1 - Real.exp (-δ * (T - t₀))) / δ) := by
    rw [intervalIntegral.integral_mul_const]
    have hderiv : ∀ τ ∈ uIcc t₀ T,
        HasDerivAt (fun s ↦ Real.exp (-δ * (T - s)) / δ) (Real.exp (-δ * (T - τ))) τ := fun τ _ ↦ by
      have hlin : HasDerivAt (fun s ↦ -δ * (T - s)) δ τ := by
        simpa using ((hasDerivAt_id τ).const_sub T).const_mul (-δ)
      simpa [div_eq_inv_mul, mul_comm, hδ.ne'] using
        ((Real.hasDerivAt_exp (-δ * (T - τ))).comp τ hlin).div_const δ
    have hint_exp := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _)
    rw [hint_exp]; simp only [sub_self, mul_zero, Real.exp_zero]; ring
  calc ∫ τ in t₀..T, Real.exp (-δ * (T - τ)) * ‖u τ‖
      ≤ M * ((1 - Real.exp (-δ * (T - t₀))) / δ) := hint_le.trans_eq hint_eval
    _ ≤ M * (1 / δ) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-δ * (T - t₀))]) hδ.le)
        ENNReal.toReal_nonneg
    _ = M / δ := by ring

end ScalarComparison

section MatrixCalculus

variable {𝕜 ι κ : Type*} [RCLike 𝕜]

/-- Entrywise time derivative of a matrix-valued function `Q : ℝ → Matrix ι κ 𝕜`. -/
noncomputable def matrixDeriv (Q : ℝ → Matrix ι κ 𝕜) (t : ℝ) : Matrix ι κ 𝕜 :=
  Matrix.of fun i j ↦ deriv (fun s ↦ Q s i j) t

/-- Definitional unfolding of `PaperLib.Dynamics.matrixDeriv`. -/
theorem matrixDeriv_def (Q : ℝ → Matrix ι κ 𝕜) (t : ℝ) :
    matrixDeriv Q t = Matrix.of fun i j ↦ deriv (fun s ↦ Q s i j) t := by
  unfold matrixDeriv; rfl

@[simp, grind =]
theorem matrixDeriv_apply (Q : ℝ → Matrix ι κ 𝕜) (t : ℝ) (i : ι) (j : κ) :
    matrixDeriv Q t i j = deriv (fun s ↦ Q s i j) t := by
  rw [matrixDeriv_def, Matrix.of_apply]

/-- If `Q s` is Hermitian on `U`, `t ∈ interior U`, and every entry `s ↦ Q s i j` is
differentiable at `t`, then `matrixDeriv Q t` is Hermitian. -/
theorem isHermitian_matrixDeriv_of_mem_interior {Q : ℝ → Matrix ι ι 𝕜} {U : Set ℝ} {t : ℝ}
    (hHerm : ∀ s ∈ U, (Q s).IsHermitian) (ht : t ∈ interior U)
    (hdiff : ∀ i j : ι, DifferentiableAt ℝ (fun s ↦ Q s i j) t) :
    (matrixDeriv Q t).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, matrixDeriv_apply, matrixDeriv_apply]
  have hev : (fun s ↦ star (Q s j i)) =ᶠ[𝓝 t] (fun s ↦ Q s i j) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp ht] with s hs
    have hsym : (Q s)ᴴ i j = Q s i j := congrFun (congrFun (hHerm s hs).eq i) j
    simpa [Matrix.conjTranspose_apply] using hsym
  have hd_star : HasDerivAt (fun s ↦ star (Q s j i)) (star (deriv (fun s ↦ Q s j i) t)) t :=
    (RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hdiff j i).hasDerivAt
  rw [← (hd_star.congr_of_eventuallyEq hev.symm).deriv, (hdiff i j).hasDerivAt.deriv]

/-- Almost everywhere on any order-connected set `T ⊆ ℝ`, the entrywise derivative `matrixDeriv Q t`
of an `IsLocallyAUCOn T Q` family is Hermitian. -/
theorem ae_isHermitian_matrixDeriv_of_isLocallyAUCOn [Finite ι] [DecidableEq ι]
    {T : Set ℝ} (hT : T.OrdConnected) {Q : ℝ → Matrix ι ι 𝕜} (hQ : IsLocallyAUCOn T Q) :
    ∀ᵐ t ∂volume.restrict T, (matrixDeriv Q t).IsHermitian := by
  have hint_ae : ∀ᵐ t ∂volume.restrict T, t ∈ interior T := by
    have hsub : T \ interior T ⊆
        { t ∈ T | ∀ x ∈ T, t ≤ x } ∪ { t ∈ T | ∀ x ∈ T, x ≤ t } := by
      intro t ⟨htT, htInt⟩
      by_contra hnot
      simp only [mem_union, mem_ofPred_eq, htT, true_and, not_or, not_forall, not_le] at hnot
      rcases hnot with ⟨⟨x₁, hx₁T, hx₁lt⟩, ⟨x₂, hx₂T, hx₂gt⟩⟩
      exact htInt (mem_interior_iff_mem_nhds.mpr
        (mem_of_superset (Icc_mem_nhds hx₁lt hx₂gt) (hT.out hx₁T hx₂T)))
    have hL : { t ∈ T | ∀ x ∈ T, t ≤ x }.Subsingleton := fun a ha b hb ↦
      le_antisymm (ha.2 b hb.1) (hb.2 a ha.1)
    have hR : { t ∈ T | ∀ x ∈ T, x ≤ t }.Subsingleton := fun a ha b hb ↦
      le_antisymm (hb.2 a ha.1) (ha.2 b hb.1)
    have hnull : volume (T \ interior T) = 0 :=
      measure_mono_null hsub (measure_union_null (hL.measure_zero volume) (hR.measure_zero volume))
    rw [ae_restrict_iff' hT.measurableSet]
    have h_ae_not : ∀ᵐ t, t ∉ T \ interior T := by
      rw [ae_iff]; convert hnull using 2; ext x; simp
    filter_upwards [h_ae_not] with t ht htT
    by_contra hni; exact ht ⟨htT, hni⟩
  filter_upwards [hint_ae, hQ.ae_differentiableAt_apply hT] with t ht_int hdiff
  exact isHermitian_matrixDeriv_of_mem_interior hQ.1 ht_int hdiff

/-- Chain rule for `s ↦ (1 / 2) * RCLike.re ⟪h s, (Q s).toEuclideanLin (h s)⟫_𝕜` at a point `t`
where `(Q t).IsHermitian`, every matrix entry `s ↦ Q s i j` has derivative `dQ i j`, and `h` has
derivative `h'`. -/
theorem hasDerivAt_half_re_inner_matrix [Fintype ι] [DecidableEq ι]
    {Q : ℝ → Matrix ι ι 𝕜} {dQ : Matrix ι ι 𝕜}
    {h : ℝ → EuclideanSpace 𝕜 ι} {h' : EuclideanSpace 𝕜 ι} {t : ℝ}
    (hQ_herm : (Q t).IsHermitian)
    (hdQ : ∀ i j : ι, HasDerivAt (fun s ↦ Q s i j) (dQ i j) t)
    (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * RCLike.re ⟪h s, (Q s).toEuclideanLin (h s)⟫_𝕜)
      ((1 / 2 : ℝ) * RCLike.re ⟪h t, dQ.toEuclideanLin (h t)⟫_𝕜 +
        RCLike.re ⟪h t, (Q t).toEuclideanLin h'⟫_𝕜) t := by
  have hinner_eq : ∀ (M : Matrix ι ι 𝕜) (u v : EuclideanSpace 𝕜 ι),
      ⟪u, M.toEuclideanLin v⟫_𝕜 = ∑ i : ι, ∑ j : ι, star (u i) * M i j * v j := fun M u v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp only [dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      Finset.mul_sum, mul_assoc]
    rfl
  have hh_i : ∀ i : ι, HasDerivAt (fun s ↦ h s i) (h' i) t := fun i ↦
    (PiLp.proj 2 (fun _ : ι ↦ 𝕜) i).hasFDerivAt.comp_hasDerivAt t hh
  have hh_star : ∀ i : ι, HasDerivAt (fun s ↦ star (h s i)) (star (h' i)) t := fun i ↦
    (RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hh_i i)
  have hterm : ∀ i j : ι, HasDerivAt (fun s ↦ star (h s i) * Q s i j * h s j)
      (star (h' i) * Q t i j * h t j + star (h t i) * dQ i j * h t j +
        star (h t i) * Q t i j * h' j) t := fun i j ↦ by
    convert ((hh_star i).mul (hdQ i j)).mul (hh_i j) using 1
    simp only [Pi.mul_apply]; ring
  have hsum : HasDerivAt (fun s ↦ ∑ i : ι, ∑ j : ι, star (h s i) * Q s i j * h s j)
      (∑ i : ι, ∑ j : ι, (star (h' i) * Q t i j * h t j + star (h t i) * dQ i j * h t j +
        star (h t i) * Q t i j * h' j)) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ hterm i j
  have hsum_eq : (fun s ↦ ⟪h s, (Q s).toEuclideanLin (h s)⟫_𝕜) =
      fun s ↦ ∑ i : ι, ∑ j : ι, star (h s i) * Q s i j * h s j := by
    ext s; exact hinner_eq (Q s) (h s) (h s)
  have hd_val :
      (∑ i : ι, ∑ j : ι, (star (h' i) * Q t i j * h t j + star (h t i) * dQ i j * h t j +
        star (h t i) * Q t i j * h' j)) =
      ⟪h', (Q t).toEuclideanLin (h t)⟫_𝕜 + ⟪h t, dQ.toEuclideanLin (h t)⟫_𝕜 +
        ⟪h t, (Q t).toEuclideanLin h'⟫_𝕜 := by
    simp only [Finset.sum_add_distrib, ← hinner_eq]
  rw [← hsum_eq, hd_val] at hsum
  have hre : HasDerivAt (fun s ↦ RCLike.re ⟪h s, (Q s).toEuclideanLin (h s)⟫_𝕜)
      (RCLike.re (⟪h', (Q t).toEuclideanLin (h t)⟫_𝕜 + ⟪h t, dQ.toEuclideanLin (h t)⟫_𝕜 +
        ⟪h t, (Q t).toEuclideanLin h'⟫_𝕜)) t := by
    simpa only [Function.comp_def, RCLike.reCLM_apply] using
      RCLike.reCLM.hasFDerivAt.comp_hasDerivAt t hsum
  have hsymm : RCLike.re ⟪h', (Q t).toEuclideanLin (h t)⟫_𝕜 =
      RCLike.re ⟪h t, (Q t).toEuclideanLin h'⟫_𝕜 := by
    have hadj : ⟪h', (Q t).toEuclideanLin (h t)⟫_𝕜 =
        star ⟪h t, (Q t).toEuclideanLin h'⟫_𝕜 := by
      calc ⟪h', (Q t).toEuclideanLin (h t)⟫_𝕜
          = ⟪(Q t).toEuclideanLin.adjoint h', h t⟫_𝕜 := (LinearMap.adjoint_inner_left _ _ _).symm
        _ = ⟪(Q t).toEuclideanLin h', h t⟫_𝕜 := by
            rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hQ_herm.eq]
        _ = star ⟪h t, (Q t).toEuclideanLin h'⟫_𝕜 := (inner_conj_symm _ _).symm
    rw [hadj, RCLike.star_def, RCLike.conj_re]
  refine (hre.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  simp only [map_add, hsymm]; ring

end MatrixCalculus

section UpperFTC

private lemma sum_edist_le_eVariationOn_of_disjoint {E : Type*} [PseudoMetricSpace E]
    (f : ℝ → E) {m : ℕ} {aₖ bₖ : Fin m → ℝ} (hle : ∀ k, aₖ k ≤ bₖ k)
    (hdisj : Pairwise (fun i j ↦ Disjoint (Ioo (aₖ i) (bₖ i)) (Ioo (aₖ j) (bₖ j)))) :
    ∀ (s : Finset (Fin m)) (A B : ℝ), A ≤ B → (∀ k ∈ s, Icc (aₖ k) (bₖ k) ⊆ Icc A B) →
      ∑ k ∈ s, edist (f (bₖ k)) (f (aₖ k)) ≤ eVariationOn f (Icc A B) := by
  intro s
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    intro A B hAB hsub
    by_cases hzero : ∃ k ∈ s, aₖ k = bₖ k
    · rcases hzero with ⟨k₀, hk₀, heq⟩
      have hcard : (s.erase k₀).card < n := hn ▸ Finset.card_erase_lt_of_mem hk₀
      have hle_er := ih (s.erase k₀).card hcard (s.erase k₀) rfl A B hAB
        fun k hk ↦ hsub k (Finset.mem_of_mem_erase hk)
      calc ∑ k ∈ s, edist (f (bₖ k)) (f (aₖ k))
          = edist (f (bₖ k₀)) (f (aₖ k₀)) + ∑ k ∈ s.erase k₀, edist (f (bₖ k)) (f (aₖ k)) :=
            (Finset.add_sum_erase s _ hk₀).symm
        _ = ∑ k ∈ s.erase k₀, edist (f (bₖ k)) (f (aₖ k)) := by simp [heq]
        _ ≤ eVariationOn f (Icc A B) := hle_er
    · by_cases hs : s.Nonempty
      · push Not at hzero
        obtain ⟨k₀, hk₀, hmin⟩ := s.exists_min_image aₖ hs
        have hk₀_sub := hsub k₀ hk₀
        have hAb0 : A ≤ bₖ k₀ := (hk₀_sub (right_mem_Icc.mpr (hle k₀))).1
        have hb0B : bₖ k₀ ≤ B := (hk₀_sub (right_mem_Icc.mpr (hle k₀))).2
        have h_after : ∀ k ∈ s.erase k₀, bₖ k₀ ≤ aₖ k := fun k hk ↦ by
          have hk_s := Finset.mem_of_mem_erase hk
          have hne := (Finset.ne_of_mem_erase hk).symm
          have hlt_k := lt_of_le_of_ne (hle k) (hzero k hk_s)
          by_contra hlt; push Not at hlt
          have hx_lt_min : aₖ k < min (bₖ k₀) (bₖ k) := lt_min hlt hlt_k
          exact (hdisj hne).notMem_of_mem_left
            (a := (aₖ k + min (bₖ k₀) (bₖ k)) / 2)
            ⟨by linarith [hmin k hk_s, hx_lt_min], by linarith [min_le_left (bₖ k₀) (bₖ k)]⟩
            ⟨by linarith, by linarith [min_le_right (bₖ k₀) (bₖ k)]⟩
        have hcard : (s.erase k₀).card < n := hn ▸ Finset.card_erase_lt_of_mem hk₀
        have hle_er := ih (s.erase k₀).card hcard (s.erase k₀) rfl (bₖ k₀) B hb0B fun k hk ↦
          fun x hx ↦ ⟨(h_after k hk).trans hx.1,
            hx.2.trans (hsub k (Finset.mem_of_mem_erase hk) (right_mem_Icc.mpr (hle k))).2⟩
        have hfirst : edist (f (bₖ k₀)) (f (aₖ k₀)) ≤ eVariationOn f (Icc A (bₖ k₀)) :=
          eVariationOn.edist_le f ⟨hAb0, le_rfl⟩
            ⟨(hk₀_sub (left_mem_Icc.mpr (hle k₀))).1, hle k₀⟩
        have hjoin : eVariationOn f (Icc A (bₖ k₀)) + eVariationOn f (Icc (bₖ k₀) B) =
            eVariationOn f (Icc A B) := by
          simpa using eVariationOn.Icc_add_Icc f hAb0 hb0B (mem_univ (bₖ k₀))
        calc ∑ k ∈ s, edist (f (bₖ k)) (f (aₖ k))
            = edist (f (bₖ k₀)) (f (aₖ k₀)) + ∑ k ∈ s.erase k₀, edist (f (bₖ k)) (f (aₖ k)) :=
              (Finset.add_sum_erase s _ hk₀).symm
          _ ≤ eVariationOn f (Icc A (bₖ k₀)) + eVariationOn f (Icc (bₖ k₀) B) :=
              add_le_add hfirst hle_er
          _ = eVariationOn f (Icc A B) := hjoin
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp

private lemma eVariationOn_Icc_sub {E : Type*} [PseudoMetricSpace E]
    (f : ℝ → E) {a x y b : ℝ} (hf : BoundedVariationOn f (Icc a b))
    (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    (eVariationOn f (Icc a y)).toReal - (eVariationOn f (Icc a x)).toReal =
      (eVariationOn f (Icc x y)).toReal := by
  have h1 : eVariationOn f (Icc a x) + eVariationOn f (Icc x y) = eVariationOn f (Icc a y) := by
    simpa using eVariationOn.Icc_add_Icc f hax hxy (mem_univ x)
  have hreal : (eVariationOn f (Icc a x)).toReal + (eVariationOn f (Icc x y)).toReal =
      (eVariationOn f (Icc a y)).toReal := by
    rw [← ENNReal.toReal_add (hf.mono (Icc_subset_Icc_right (hxy.trans hyb)))
      (hf.mono (Icc_subset_Icc hax hyb)), h1]
  linarith

private lemma exists_partition_eVariationOn_gt {f : ℝ → ℝ} {c d r : ℝ}
    (hcd : c ≤ d) (hf : BoundedVariationOn f (Icc c d)) (hr : 0 < r) :
    ∃ (n : ℕ) (w : ℕ → ℝ), Monotone w ∧ (∀ k, w k ∈ Icc c d) ∧ w 0 = c ∧ w (n + 2) = d ∧
      (eVariationOn f (Icc c d)).toReal - r <
        ∑ k ∈ Finset.range (n + 2), |f (w (k + 1)) - f (w k)| := by
  by_cases hpos : (eVariationOn f (Icc c d)).toReal < r
  · let w : ℕ → ℝ := fun k ↦ if k = 0 then c else d
    refine ⟨0, w, fun i j hij ↦ ?_, fun k ↦ ?_, by simp [w], by simp [w], ?_⟩
    · dsimp only [w]; split_ifs <;> first | exact le_rfl | exact hcd | omega
    · dsimp only [w]; split_ifs <;> [exact left_mem_Icc.mpr hcd; exact right_mem_Icc.mpr hcd]
    · have hnn : 0 ≤ ∑ k ∈ Finset.range (0 + 2), |f (w (k + 1)) - f (w k)| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
  · push Not at hpos
    set L : ℝ := (eVariationOn f (Icc c d)).toReal - r
    have hlt : ENNReal.ofReal L < eVariationOn f (Icc c d) :=
      (ENNReal.ofReal_lt_iff_lt_toReal (sub_nonneg.mpr hpos) hf).mpr (by linarith)
    obtain ⟨⟨n, u, hu, hus⟩, hsum_gt⟩ := lt_iSup_iff.mp hlt
    let w : ℕ → ℝ := fun k ↦ if k = 0 then c else if k ≤ n + 1 then u (k - 1) else d
    have hw_mono : Monotone w := monotone_nat_of_le_succ fun k ↦ by
      rcases k with _ | k
      · simp [w, (hus 0).1]
      · dsimp only [w]
        rcases lt_trichotomy k n with hkn | rfl | hnk
        · simp [show k + 1 ≤ n + 1 by omega, show k + 2 ≤ n + 1 by omega, hu (Nat.le_succ k)]
        · simp [(hus k).2]
        · simp [show ¬ k + 1 ≤ n + 1 by omega, show ¬ k + 2 ≤ n + 1 by omega]
    have hw_mem : ∀ k, w k ∈ Icc c d := fun k ↦ by
      dsimp only [w]; split_ifs
      · exact left_mem_Icc.mpr hcd
      · exact hus _
      · exact right_mem_Icc.mpr hcd
    have hsum_ge : ∑ k ∈ Finset.range n, edist (f (u (k + 1))) (f (u k)) ≤
        ∑ k ∈ Finset.range (n + 2), edist (f (w (k + 1))) (f (w k)) := by
      have hshift : ∑ k ∈ Finset.range n, edist (f (u (k + 1))) (f (u k)) =
          ∑ k ∈ Finset.Ico 1 (n + 1), edist (f (w (k + 1))) (f (w k)) := by
        rw [Finset.range_eq_Ico,
          ← Finset.sum_Ico_add (fun k ↦ edist (f (w (k + 1))) (f (w k))) 0 n 1]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' := Finset.mem_Ico.mp hk
        have h1 : w (1 + k) = u k := by
          dsimp only [w]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
        have h2 : w (1 + k + 1) = u (k + 1) := by
          dsimp only [w]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
        rw [h1, h2]
      rw [hshift, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (show 0 ≤ 1 by omega)
        (show 1 ≤ n + 2 by omega)]
      exact le_add_of_nonneg_of_le bot_le
        (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega)))
    have hne_top : ∑ k ∈ Finset.range (n + 2), edist (f (w (k + 1))) (f (w k)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ ↦ edist_ne_top _ _
    have hreal_gt : L < (∑ k ∈ Finset.range (n + 2), edist (f (w (k + 1))) (f (w k))).toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal (sub_nonneg.mpr hpos) hne_top).mp
        (hsum_gt.trans_le hsum_ge)
    have htoReal : (∑ k ∈ Finset.range (n + 2), edist (f (w (k + 1))) (f (w k))).toReal =
        ∑ k ∈ Finset.range (n + 2), |f (w (k + 1)) - f (w k)| := by
      rw [ENNReal.toReal_sum (fun _ _ ↦ edist_ne_top _ _)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [edist_dist, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _)]
    exact ⟨n, w, hw_mono, hw_mem, by simp [w], by simp [w], htoReal ▸ hreal_gt⟩

/-- **Upper Fundamental Theorem of Calculus for scalar $\mathrm{AUC}$ functions**: if `a ≤ b`,
`f : ℝ → ℝ` has bounded variation on `Icc a b`, and satisfies the $\varepsilon$--$\delta$
upper-variation condition on `Icc a b`, then `deriv f` is integrable on `Icc a b` and
`f b - f a ≤ ∫ t in a..b, deriv f t`. -/
theorem intervalIntegral_deriv_ge_sub_of_auc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_bv : BoundedVariationOn f (Icc a b))
    (hf_uv : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (m : ℕ) (aₖ bₖ : Fin m → ℝ),
        (∀ i, aₖ i ≤ bₖ i) → (∀ i, Icc (aₖ i) (bₖ i) ⊆ Icc a b) →
        Pairwise (fun i j ↦ Disjoint (Ioo (aₖ i) (bₖ i)) (Ioo (aₖ j) (bₖ j))) →
        (∑ i, (bₖ i - aₖ i)) < δ → ∑ i, (f (bₖ i) - f (aₖ i)) ≤ ε) :
    IntegrableOn (deriv f) (Icc a b) ∧ f b - f a ≤ ∫ t in a..b, deriv f t := by
  let V : ℝ → ℝ := fun x ↦ (eVariationOn f (Icc a x)).toReal
  let P : ℝ → ℝ := fun x ↦ (V x + (f x - f a)) / 2
  let N : ℝ → ℝ := fun x ↦ (V x - (f x - f a)) / 2
  have hP_mono : MonotoneOn P (Icc a b) := fun x hx y hy hxy ↦ by
    have hV_sub := eVariationOn_Icc_sub f hf_bv hx.1 hxy hy.2
    have hdist : |f y - f x| ≤ V y - V x := by
      rw [hV_sub, ← Real.dist_eq]
      exact (hf_bv.mono (Icc_subset_Icc hx.1 hy.2)).dist_le (right_mem_Icc.mpr hxy)
        (left_mem_Icc.mpr hxy)
    dsimp only [P]; linarith [(abs_le.mp hdist).1]
  have hN_mono : MonotoneOn N (Icc a b) := fun x hx y hy hxy ↦ by
    have hV_sub := eVariationOn_Icc_sub f hf_bv hx.1 hxy hy.2
    have hdist : |f y - f x| ≤ V y - V x := by
      rw [hV_sub, ← Real.dist_eq]
      exact (hf_bv.mono (Icc_subset_Icc hx.1 hy.2)).dist_le (right_mem_Icc.mpr hxy)
        (left_mem_Icc.mpr hxy)
    dsimp only [N]; linarith [(abs_le.mp hdist).2]
  have hP_ac : AbsolutelyContinuousOnInterval P a b := by
    rw [absolutelyContinuousOnInterval_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ_uv⟩ := hf_uv (ε / 3) (by positivity)
    refine ⟨δ, hδ_pos, fun E hE hlen ↦ ?_⟩
    rcases E with ⟨m, I⟩
    by_cases hm : m = 0
    · simp [hm, hε]
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    let c : Fin m → ℝ := fun i ↦ min (I i.1).1 (I i.1).2
    let d : Fin m → ℝ := fun i ↦ max (I i.1).1 (I i.1).2
    have hcd : ∀ i : Fin m, c i ≤ d i := fun _ ↦ min_le_max
    have hcd_sub : ∀ i : Fin m, Icc (c i) (d i) ⊆ Icc a b := fun i x hx ↦ by
      have hi := hE.1 i (Finset.mem_range.mpr i.2); rw [uIcc_of_le hab] at hi
      exact ⟨(le_min hi.1.1 hi.2.1).trans hx.1, hx.2.trans (max_le hi.1.2 hi.2.2)⟩
    have hdisj_cd : Pairwise (fun i j : Fin m ↦ Disjoint (Ioo (c i) (d i)) (Ioo (c j) (d j))) :=
      fun i j hij ↦ (hE.2 (Finset.mem_range.mpr i.2) (Finset.mem_range.mpr j.2)
        (Fin.val_ne_of_ne hij)).mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self
    have hlen_cd : (∑ i : Fin m, (d i - c i)) < δ := by
      have heq : (∑ i : Fin m, (d i - c i)) = ∑ i ∈ Finset.range m, dist (I i).1 (I i).2 := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [c, d]; rw [Real.dist_eq, max_sub_min_eq_abs']
      rwa [heq]
    have hP_sum_eq : ∑ i ∈ Finset.range m, dist (P (I i).1) (P (I i).2) =
        ∑ i : Fin m, (P (d i) - P (c i)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := hE.1 i (Finset.mem_range.mpr i.2); rw [uIcc_of_le hab] at hi
      rcases le_total (I i.1).1 (I i.1).2 with h12 | h21
      · dsimp only [c, d]
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hP_mono hi.1 hi.2 h12)),
          min_eq_left h12, max_eq_right h12]
      · dsimp only [c, d]
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hP_mono hi.2 hi.1 h21)),
          min_eq_right h21, max_eq_left h21]
    have hpart : ∀ i : Fin m, ∃ (n : ℕ) (w : ℕ → ℝ), Monotone w ∧
        (∀ k, w k ∈ Icc (c i) (d i)) ∧ w 0 = c i ∧ w (n + 2) = d i ∧
        (eVariationOn f (Icc (c i) (d i))).toReal - ε / (3 * (m : ℝ)) <
          ∑ k ∈ Finset.range (n + 2), |f (w (k + 1)) - f (w k)| := fun i ↦
      exists_partition_eVariationOn_gt (hcd i) (hf_bv.mono (hcd_sub i)) (by positivity)
    choose n_fn w_fn hw_mono hw_mem hw_0 hw_end hw_gt using hpart
    let ι_idx := Σ i : Fin m, Fin (n_fn i + 2)
    let p_a : ι_idx → ℝ := fun ⟨i, k⟩ ↦ w_fn i k.1
    let p_b : ι_idx → ℝ := fun ⟨i, k⟩ ↦
      if f (w_fn i k.1) ≤ f (w_fn i (k.1 + 1)) then w_fn i (k.1 + 1) else w_fn i k.1
    have hp_le : ∀ z : ι_idx, p_a z ≤ p_b z := fun ⟨i, k⟩ ↦ by
      dsimp only [p_a, p_b]; split_ifs <;> [exact hw_mono i (Nat.le_succ _); exact le_rfl]
    have hp_sub : ∀ z : ι_idx, Icc (p_a z) (p_b z) ⊆ Icc a b := fun ⟨i, k⟩ x hx ↦ by
      dsimp only [p_a, p_b] at hx; apply hcd_sub i; split_ifs at hx
      · exact ⟨(hw_mem i k.1).1.trans hx.1, hx.2.trans (hw_mem i (k.1 + 1)).2⟩
      · exact ⟨(hw_mem i k.1).1.trans hx.1, hx.2.trans (hw_mem i k.1).2⟩
    have hp_disj : Pairwise (fun z₁ z₂ : ι_idx ↦
        Disjoint (Ioo (p_a z₁) (p_b z₁)) (Ioo (p_a z₂) (p_b z₂))) := by
      rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ hne
      have hsub₁ : Ioo (p_a ⟨i₁, k₁⟩) (p_b ⟨i₁, k₁⟩) ⊆
          Ioo (w_fn i₁ k₁.1) (w_fn i₁ (k₁.1 + 1)) := by
        dsimp only [p_a, p_b]; split_ifs <;> [exact Subset.rfl; simp]
      have hsub₂ : Ioo (p_a ⟨i₂, k₂⟩) (p_b ⟨i₂, k₂⟩) ⊆
          Ioo (w_fn i₂ k₂.1) (w_fn i₂ (k₂.1 + 1)) := by
        dsimp only [p_a, p_b]; split_ifs <;> [exact Subset.rfl; simp]
      refine Disjoint.mono hsub₁ hsub₂ ?_
      by_cases hi : i₁ = i₂
      · subst hi
        have hk : k₁.1 ≠ k₂.1 := fun heq ↦ hne (congrArg (Sigma.mk i₁) (Fin.ext heq))
        rcases lt_or_gt_of_ne hk with hlt | hgt
        · rw [Set.disjoint_iff]; rintro x ⟨hx1, hx2⟩; linarith [hx1.2, hx2.1, hw_mono i₁ hlt]
        · rw [Set.disjoint_iff]; rintro x ⟨hx1, hx2⟩; linarith [hx1.1, hx2.2, hw_mono i₁ hgt]
      · exact (hdisj_cd hi).mono
          (Ioo_subset_Ioo (hw_mem i₁ k₁.1).1 (hw_mem i₁ (k₁.1 + 1)).2)
          (Ioo_subset_Ioo (hw_mem i₂ k₂.1).1 (hw_mem i₂ (k₂.1 + 1)).2)
    have hp_len : (∑ z : ι_idx, (p_b z - p_a z)) < δ := by
      have hle_sum : ∑ z : ι_idx, (p_b z - p_a z) ≤
          ∑ i : Fin m, ∑ k : Fin (n_fn i + 2), (w_fn i (k.1 + 1) - w_fn i k.1) := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
        dsimp only [p_a, p_b]; split_ifs
        · exact le_rfl
        · simp only [sub_self]; exact sub_nonneg.mpr (hw_mono i (Nat.le_succ _))
      have htele : ∑ i : Fin m, ∑ k : Fin (n_fn i + 2), (w_fn i (k.1 + 1) - w_fn i k.1) =
          ∑ i : Fin m, (d i - c i) := Finset.sum_congr rfl fun i _ ↦ by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ w_fn i (k + 1) - w_fn i k),
          Finset.sum_range_sub (w_fn i), hw_end i, hw_0 i]
      exact (hle_sum.trans_eq htele).trans_lt hlen_cd
    let e := Fintype.equivFin ι_idx
    have huv := hδ_uv (Fintype.card ι_idx) (p_a ∘ e.symm) (p_b ∘ e.symm)
      (fun _ ↦ hp_le _) (fun _ ↦ hp_sub _) (fun _ _ hj ↦ hp_disj (e.symm.injective.ne hj))
      ((Fintype.sum_equiv e.symm (fun j ↦ (p_b ∘ e.symm) j - (p_a ∘ e.symm) j)
        (fun z ↦ p_b z - p_a z) fun _ ↦ rfl).trans_lt hp_len)
    have hpos_sum : ∑ i : Fin m, ∑ k ∈ Finset.range (n_fn i + 2),
        max (f (w_fn i (k + 1)) - f (w_fn i k)) 0 ≤ ε / 3 := by
      have heq : ∑ i : Fin m, ∑ k ∈ Finset.range (n_fn i + 2),
          max (f (w_fn i (k + 1)) - f (w_fn i k)) 0 =
          ∑ j : Fin (Fintype.card ι_idx), (f ((p_b ∘ e.symm) j) - f ((p_a ∘ e.symm) j)) := by
        rw [Fintype.sum_equiv e.symm (fun j ↦ f ((p_b ∘ e.symm) j) - f ((p_a ∘ e.symm) j))
          (fun z ↦ f (p_b z) - f (p_a z)) fun _ ↦ rfl, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [p_a, p_b]; split_ifs with hle_f
        · exact max_eq_left (sub_nonneg.mpr hle_f)
        · rw [sub_self]; exact max_eq_right (sub_nonpos.mpr (not_le.mp hle_f).le)
      exact heq ▸ huv
    have hV_sum : ∑ i : Fin m, (V (d i) - V (c i)) =
        ∑ i : Fin m, (eVariationOn f (Icc (c i) (d i))).toReal := Finset.sum_congr rfl fun i _ ↦
      eVariationOn_Icc_sub f hf_bv (hcd_sub i (left_mem_Icc.mpr (hcd i))).1 (hcd i)
        (hcd_sub i (right_mem_Icc.mpr (hcd i))).2
    have hP_eq : 2 * ∑ i : Fin m, (P (d i) - P (c i)) =
        ∑ i : Fin m, (V (d i) - V (c i)) + ∑ i : Fin m, (f (d i) - f (c i)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [P]; ring
    have habs_id : ∀ i : Fin m,
        ∑ k ∈ Finset.range (n_fn i + 2), |f (w_fn i (k + 1)) - f (w_fn i k)| +
          (f (d i) - f (c i)) =
        2 * ∑ k ∈ Finset.range (n_fn i + 2), max (f (w_fn i (k + 1)) - f (w_fn i k)) 0 := fun i ↦ by
      have htele_f : f (d i) - f (c i) =
          ∑ k ∈ Finset.range (n_fn i + 2), (f (w_fn i (k + 1)) - f (w_fn i k)) := by
        rw [Finset.sum_range_sub (fun k ↦ f (w_fn i k)), hw_end i, hw_0 i]
      rw [htele_f, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases le_total 0 (f (w_fn i (k + 1)) - f (w_fn i k)) with hpos | hneg
      · rw [abs_of_nonneg hpos, max_eq_left hpos]; ring
      · rw [abs_of_nonpos hneg, max_eq_right hneg]; ring
    have hlt_V : ∑ i : Fin m, (V (d i) - V (c i)) <
        ∑ i : Fin m, (∑ k ∈ Finset.range (n_fn i + 2),
          |f (w_fn i (k + 1)) - f (w_fn i k)| + ε / (3 * (m : ℝ))) := by
      rw [hV_sum]
      exact Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ fun i _ ↦ by
        linarith [hw_gt i]
    have hsum_err : ∑ _i : Fin m, (ε / (3 * (m : ℝ))) = ε / 3 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_pos]
    have h2P_bound : 2 * ∑ i : Fin m, (P (d i) - P (c i)) < 2 * ε := by
      calc 2 * ∑ i : Fin m, (P (d i) - P (c i))
          = ∑ i : Fin m, (V (d i) - V (c i)) + ∑ i : Fin m, (f (d i) - f (c i)) := hP_eq
        _ < ∑ i : Fin m, (∑ k ∈ Finset.range (n_fn i + 2),
              |f (w_fn i (k + 1)) - f (w_fn i k)| + ε / (3 * (m : ℝ))) +
            ∑ i : Fin m, (f (d i) - f (c i)) := by linarith [hlt_V]
        _ = ∑ i : Fin m, (∑ k ∈ Finset.range (n_fn i + 2),
              |f (w_fn i (k + 1)) - f (w_fn i k)| + (f (d i) - f (c i))) +
            ∑ _i : Fin m, (ε / (3 * (m : ℝ))) := by
            simp only [Finset.sum_add_distrib]; ring
        _ = 2 * ∑ i : Fin m, ∑ k ∈ Finset.range (n_fn i + 2),
              max (f (w_fn i (k + 1)) - f (w_fn i k)) 0 + ε / 3 := by
            simp_rw [habs_id, ← Finset.mul_sum, hsum_err]
        _ ≤ 2 * (ε / 3) + ε / 3 :=
            add_le_add_left (mul_le_mul_of_nonneg_left hpos_sum (by norm_num)) _
        _ < 2 * ε := by linarith
    rw [hP_sum_eq]; linarith
  have hP_int := hP_ac.intervalIntegrable_deriv
  have hN_int := PaperLib.MonotoneOn.intervalIntegrable_deriv_Icc hN_mono hab
  have hP_diff : ∀ᵐ t ∂volume.restrict (Ioo a b), DifferentiableAt ℝ P t := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hP_ac.ae_differentiableAt] with t ht hmem
    exact ht (uIcc_of_le hab ▸ Ioo_subset_Icc_self hmem)
  have hderiv_ae : ∀ᵐ t ∂volume.restrict (Ioc a b), deriv f t = deriv P t - deriv N t := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [hP_diff, PaperLib.MonotoneOn.ae_differentiableAt_Ioo hN_mono hab] with t hPt hNt
    have hf_eq : f = fun x ↦ f a + P x - N x := by ext x; dsimp only [P, N]; ring
    rw [hf_eq]
    exact ((hPt.hasDerivAt.const_add (f a)).sub hNt.hasDerivAt).deriv
  have hf_int_interval : IntervalIntegrable (deriv f) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact MeasureTheory.Integrable.congr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hP_int.sub hN_int))
      (hderiv_ae.mono fun _ h ↦ h.symm)
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hf_int_interval, ?_⟩
  have hint_eq : ∫ t in a..b, deriv f t = (∫ t in a..b, deriv P t) - ∫ t in a..b, deriv N t := by
    rw [← intervalIntegral.integral_sub hP_int hN_int]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hab]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hderiv_ae] with t ht hmem
    exact ht hmem
  have hP_ftc := hP_ac.integral_deriv_eq_sub
  have hN_saks := PaperLib.MonotoneOn.intervalIntegral_deriv_le_sub hN_mono hab
  have hf_sub : f b - f a = (P b - P a) - (N b - N a) := by dsimp only [P, N]; ring
  linarith [hint_eq, hP_ftc, hN_saks, hf_sub]

private lemma boundedVariationOn_re_inner_matrix {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] {T : Set ℝ} {Q : ℝ → Matrix ι ι 𝕜} (hQ : IsLocallyAUCOn T Q)
    {h : ℝ → EuclideanSpace 𝕜 ι} (hh : IsLocallyACOn T h)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ T) :
    BoundedVariationOn
      (fun t ↦ (1 / 2 : ℝ) * RCLike.re ⟪h t, (Q t).toEuclideanLin (h t)⟫_𝕜) (Icc a b) := by
  have hh_bv : BoundedVariationOn h (Icc a b) := by
    simpa only [uIcc_of_le hab] using (hh a b hab hsub).boundedVariationOn
  have hh_i : ∀ i : ι, BoundedVariationOn (fun t ↦ h t i) (Icc a b) := fun i ↦
    (LipschitzWith.of_dist_le_mul (K := 1) (f := fun v : EuclideanSpace 𝕜 ι ↦ v i)
      fun v w ↦ by
        rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
        exact PiLp.norm_apply_le (v - w) i).comp_boundedVariationOn hh_bv
  have hh_star : ∀ i : ι, BoundedVariationOn (fun t ↦ star (h t i)) (Icc a b) := fun i ↦
    (LipschitzWith.of_dist_le_mul (K := 1) (f := fun x : 𝕜 ↦ star x) fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← star_sub, norm_star,
        NNReal.coe_one, one_mul]).comp_boundedVariationOn (hh_i i)
  have hterm : ∀ i j : ι,
      BoundedVariationOn (fun t ↦ star (h t i) * Q t i j * h t j) (Icc a b) := fun i j ↦
    ((hh_star i).bilinear_comp (hQ.boundedVariationOn_apply hab hsub i j)
      (ContinuousLinearMap.mul ℝ 𝕜)).bilinear_comp (hh_i j) (ContinuousLinearMap.mul ℝ 𝕜)
  have hsum_bv : BoundedVariationOn
      (fun t ↦ ∑ i : ι, ∑ j : ι, star (h t i) * Q t i j * h t j) (Icc a b) := by
    have hfin : ∀ (s : Finset ι) (g : ι → ℝ → 𝕜),
        (∀ x ∈ s, BoundedVariationOn (g x) (Icc a b)) →
        BoundedVariationOn (fun t ↦ ∑ x ∈ s, g x t) (Icc a b) := by
      intro s g hg
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact ne_top_of_le_ne_top ENNReal.zero_ne_top (iSup_le fun ⟨_, _, _, _⟩ ↦ by simp)
      | @insert x s hx ih =>
        have hbv₁ := hg x (Finset.mem_insert_self x s)
        have hbv₂ := ih fun y hy ↦ hg y (Finset.mem_insert_of_mem hy)
        have hle_sum : eVariationOn (fun t ↦ g x t + ∑ y ∈ s, g y t) (Icc a b) ≤
            eVariationOn (g x) (Icc a b) + eVariationOn (fun t ↦ ∑ y ∈ s, g y t) (Icc a b) := by
          refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
          have htri : ∑ i ∈ Finset.range n,
                edist (g x (u (i + 1)) + ∑ y ∈ s, g y (u (i + 1)))
                  (g x (u i) + ∑ y ∈ s, g y (u i)) ≤
              ∑ i ∈ Finset.range n, edist (g x (u (i + 1))) (g x (u i)) +
              ∑ i ∈ Finset.range n, edist (∑ y ∈ s, g y (u (i + 1))) (∑ y ∈ s, g y (u i)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            calc edist (g x (u (i + 1)) + ∑ y ∈ s, g y (u (i + 1)))
                  (g x (u i) + ∑ y ∈ s, g y (u i))
                ≤ edist (g x (u (i + 1)) + ∑ y ∈ s, g y (u (i + 1)))
                    (g x (u i) + ∑ y ∈ s, g y (u (i + 1))) +
                  edist (g x (u i) + ∑ y ∈ s, g y (u (i + 1)))
                    (g x (u i) + ∑ y ∈ s, g y (u i)) := edist_triangle _ _ _
              _ = edist (g x (u (i + 1))) (g x (u i)) +
                  edist (∑ y ∈ s, g y (u (i + 1))) (∑ y ∈ s, g y (u i)) := by
                simp only [edist_add_right, edist_add_left]
          exact htri.trans (add_le_add (le_iSup_of_le ⟨n, u, hu, hus⟩ le_rfl)
            (le_iSup_of_le ⟨n, u, hu, hus⟩ le_rfl))
        have hadd : eVariationOn (fun t ↦ g x t + ∑ y ∈ s, g y t) (Icc a b) ≠ ⊤ :=
          ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hbv₁, hbv₂⟩) hle_sum
        refine ne_top_of_le_ne_top hadd (le_of_eq (eVariationOn.congr fun t _ ↦ ?_))
        exact Finset.sum_insert hx
    exact hfin Finset.univ _ fun i _ ↦ hfin Finset.univ _ fun j _ ↦ hterm i j
  have hinner_bv : BoundedVariationOn (fun t ↦ ⟪h t, (Q t).toEuclideanLin (h t)⟫_𝕜) (Icc a b) := by
    refine ne_top_of_le_ne_top hsum_bv (le_of_eq (eVariationOn.congr fun t _ ↦ ?_))
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp only [dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      Finset.mul_sum, mul_assoc]
    rfl
  let halfRe : 𝕜 →L[ℝ] ℝ := (1 / 2 : ℝ) • RCLike.reCLM
  have hcomp : (fun t ↦ (1 / 2 : ℝ) * RCLike.re ⟪h t, (Q t).toEuclideanLin (h t)⟫_𝕜) =
      fun t ↦ halfRe ⟪h t, (Q t).toEuclideanLin (h t)⟫_𝕜 := rfl
  rw [hcomp]
  exact halfRe.lipschitzWith.comp_boundedVariationOn hinner_bv

private lemma upperVariation_re_inner_matrix {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {T : Set ℝ} {Q : ℝ → Matrix ι ι 𝕜} (hQ : IsLocallyAUCOn T Q)
    {h : ℝ → EuclideanSpace 𝕜 ι} (hh : IsLocallyACOn T h)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ T) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (m : ℕ) (aₖ bₖ : Fin m → ℝ),
        (∀ i, aₖ i ≤ bₖ i) → (∀ i, Icc (aₖ i) (bₖ i) ⊆ Icc a b) →
        Pairwise (fun i j ↦ Disjoint (Ioo (aₖ i) (bₖ i)) (Ioo (aₖ j) (bₖ j))) →
        (∑ i, (bₖ i - aₖ i)) < δ →
        ∑ i, ((1 / 2 : ℝ) * RCLike.re ⟪h (bₖ i), (Q (bₖ i)).toEuclideanLin (h (bₖ i))⟫_𝕜 -
          (1 / 2 : ℝ) * RCLike.re ⟪h (aₖ i), (Q (aₖ i)).toEuclideanLin (h (aₖ i))⟫_𝕜) ≤ ε := by
  intro ε hε
  rcases hab.eq_or_lt with rfl | hab_lt
  · refine ⟨1, zero_lt_one, fun m aₖ bₖ hle hsubk _ _ ↦ ?_⟩
    have hzero : ∀ i : Fin m, aₖ i = a ∧ bₖ i = a := fun i ↦
      ⟨le_antisymm (hle i |>.trans (hsubk i (right_mem_Icc.mpr (hle i))).2)
          (hsubk i (left_mem_Icc.mpr (hle i))).1,
       le_antisymm (hsubk i (right_mem_Icc.mpr (hle i))).2
         ((hsubk i (left_mem_Icc.mpr (hle i))).1.trans (hle i))⟩
    have hsum0 : ∑ i : Fin m,
        ((1 / 2 : ℝ) * RCLike.re ⟪h (bₖ i), (Q (bₖ i)).toEuclideanLin (h (bₖ i))⟫_𝕜 -
          (1 / 2 : ℝ) * RCLike.re ⟪h (aₖ i), (Q (aₖ i)).toEuclideanLin (h (aₖ i))⟫_𝕜) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [(hzero i).1, (hzero i).2, sub_self]
    exact hsum0.le.trans hε.le
  · have h_ac := hh a b hab hsub
    obtain ⟨C_h0, hC_h0⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (h_ac.continuousOn.mono (by rw [uIcc_of_le hab]))
    let C_h : ℝ := max C_h0 1
    have hCh_ge : 1 ≤ C_h := le_max_right _ _
    have hCh_pos : 0 < C_h := by linarith
    have hh_bdd : ∀ t ∈ Icc a b, ‖h t‖ ≤ C_h := fun t ht ↦ (hC_h0 t ht).trans (le_max_left _ _)
    let K_dim : ℝ := Real.sqrt (Fintype.card ι * Fintype.card ι)
    let C_entry : ℝ := ∑ i : ι, ∑ j : ι,
      (‖Q a i j‖ + (eVariationOn (fun s ↦ Q s i j) (Icc a b)).toReal)
    have hC_entry_nn : 0 ≤ C_entry := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      add_nonneg (norm_nonneg _) ENNReal.toReal_nonneg
    have hQ_entry_bdd : ∀ t ∈ Icc a b, ∀ i j : ι, ‖Q t i j‖ ≤ C_entry := fun t ht i j ↦ by
      have hbv := hQ.boundedVariationOn_apply hab hsub i j
      have hed := hbv.dist_le ht (left_mem_Icc.mpr hab)
      have htri : ‖Q t i j‖ ≤ ‖Q a i j‖ + (eVariationOn (fun s ↦ Q s i j) (Icc a b)).toReal := by
        have h2 := norm_le_norm_add_norm_sub' (Q t i j) (Q a i j)
        rw [dist_eq_norm] at hed; linarith
      have h1 : ‖Q a i j‖ + (eVariationOn (fun s ↦ Q s i j) (Icc a b)).toReal ≤
          ∑ j' : ι, (‖Q a i j'‖ + (eVariationOn (fun s ↦ Q s i j') (Icc a b)).toReal) :=
        Finset.single_le_sum
          (f := fun j' ↦ ‖Q a i j'‖ + (eVariationOn (fun s ↦ Q s i j') (Icc a b)).toReal)
          (fun j' _ ↦ add_nonneg (norm_nonneg _) ENNReal.toReal_nonneg)
          (Finset.mem_univ j)
      have h2 : ∑ j' : ι, (‖Q a i j'‖ + (eVariationOn (fun s ↦ Q s i j') (Icc a b)).toReal) ≤
          C_entry :=
        Finset.single_le_sum
          (f := fun i' ↦ ∑ j' : ι,
            (‖Q a i' j'‖ + (eVariationOn (fun s ↦ Q s i' j') (Icc a b)).toReal))
          (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦
            add_nonneg (norm_nonneg _) ENNReal.toReal_nonneg)
          (Finset.mem_univ i)
      exact htri.trans (h1.trans h2)
    let C_Q : ℝ := K_dim * C_entry + 1
    have hCQ_pos : 0 < C_Q := by positivity
    have hQ_bdd : ∀ t ∈ Icc a b, matrixL2Norm (Q t) ≤ C_Q := fun t ht ↦
      (matrixL2Norm_le_card_mul_entry (Q t) hC_entry_nn (hQ_entry_bdd t ht)).trans (by linarith)
    let V_Q : ℝ := K_dim * ∑ i : ι, ∑ j : ι, (eVariationOn (fun s ↦ Q s i j) (Icc a b)).toReal
    have hVQ_nn : 0 ≤ V_Q := mul_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    let η : ℝ := ε / (3 * C_h * (V_Q + 1))
    have hη_pos : 0 < η := by positivity
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
      (by simpa only [uIcc_of_le hab] using h_ac.uniformContinuousOn) η hη_pos
    obtain ⟨M_nat, hM_nat⟩ := exists_nat_gt ((b - a) / δ₁)
    let M : ℕ := M_nat + 1
    have hM_pos : (0 : ℝ) < M := by positivity
    have hstep_lt : (b - a) / (M : ℝ) < δ₁ := by
      have h1 : (b - a) / δ₁ < (M : ℝ) := hM_nat.trans (by norm_cast; omega)
      exact (div_lt_iff₀ hM_pos).mpr ((div_lt_iff₀ hδ₁_pos).mp h1 |>.trans_eq (mul_comm _ _))
    let t_mesh : Fin M → ℝ := fun r ↦ a + (r : ℝ) * ((b - a) / (M : ℝ))
    have ht_mesh_mem : ∀ r : Fin M, t_mesh r ∈ Icc a b := fun r ↦ by
      refine ⟨by dsimp only [t_mesh]; nlinarith [show (0 : ℝ) ≤ r by positivity,
          show (0 : ℝ) ≤ (b - a) / (M : ℝ) by positivity], ?_⟩
      dsimp only [t_mesh]
      have hr_le : (r : ℝ) ≤ M := by exact_mod_cast r.isLt.le
      have := mul_le_mul_of_nonneg_right hr_le (by positivity : 0 ≤ (b - a) / (M : ℝ))
      rw [mul_div_cancel₀ _ hM_pos.ne'] at this; linarith
    have hex_mesh : ∀ x ∈ Icc a b, ∃ r : Fin M, ‖h x - h (t_mesh r)‖ < η := fun x hx ↦ by
      by_cases hxb : x = b
      · refine ⟨⟨M_nat, Nat.lt_succ_self _⟩, ?_⟩
        rw [← dist_eq_norm]
        refine hδ₁ x hx (t_mesh ⟨M_nat, Nat.lt_succ_self _⟩) (ht_mesh_mem _) ?_
        have hdiff : x - t_mesh ⟨M_nat, Nat.lt_succ_self _⟩ = (b - a) / (M : ℝ) := by
          dsimp only [t_mesh]; rw [hxb]; push_cast [M]; field_simp [hM_pos.ne']; ring
        rw [Real.dist_eq, hdiff, abs_of_nonneg (by positivity)]
        exact hstep_lt
      · have hx_lt : x < b := lt_of_le_of_ne hx.2 hxb
        let q : ℝ := (x - a) * (M : ℝ) / (b - a)
        have hq_nn : 0 ≤ q := by
          dsimp only [q]
          exact div_nonneg (mul_nonneg (sub_nonneg.mpr hx.1) hM_pos.le) (sub_pos.mpr hab_lt).le
        have hq_lt : q < M := by
          dsimp only [q]; rw [div_lt_iff₀ (sub_pos.mpr hab_lt)]
          simpa only [mul_comm (M : ℝ)] using
            mul_lt_mul_of_pos_right (sub_lt_sub_right hx_lt a) hM_pos
        have hr_lt : Nat.floor q < M := (Nat.floor_lt hq_nn).mpr hq_lt
        refine ⟨⟨Nat.floor q, hr_lt⟩, ?_⟩
        rw [← dist_eq_norm]
        refine hδ₁ x hx (t_mesh ⟨Nat.floor q, hr_lt⟩) (ht_mesh_mem _) ?_
        have hfl_le : (Nat.floor q : ℝ) ≤ q := Nat.floor_le hq_nn
        have hlt_fl : q < (Nat.floor q : ℝ) + 1 := Nat.lt_floor_add_one q
        have h0 : 0 ≤ x - t_mesh ⟨Nat.floor q, hr_lt⟩ := by
          dsimp only [t_mesh, q] at hfl_le ⊢
          have := mul_le_mul_of_nonneg_right hfl_le (by positivity : 0 ≤ (b - a) / (M : ℝ))
          have heq : ((x - a) * (M : ℝ) / (b - a)) * ((b - a) / (M : ℝ)) = x - a := by
            field_simp [(sub_pos.mpr hab_lt).ne', hM_pos.ne']
          linarith [heq]
        have h1 : x - t_mesh ⟨Nat.floor q, hr_lt⟩ < (b - a) / (M : ℝ) := by
          dsimp only [t_mesh, q] at hlt_fl ⊢
          have := mul_lt_mul_of_pos_right hlt_fl (by positivity : 0 < (b - a) / (M : ℝ))
          have heq : ((x - a) * (M : ℝ) / (b - a)) * ((b - a) / (M : ℝ)) = x - a := by
            field_simp [(sub_pos.mpr hab_lt).ne', hM_pos.ne']
          rw [heq, add_mul, one_mul] at this; linarith
        rw [Real.dist_eq, abs_of_nonneg h0]
        exact h1.trans hstep_lt
    choose r_of hr_of using fun x : Icc a b ↦ hex_mesh x.1 x.2
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
      (hQ.2 a b hab hsub).2 (ε / (3 * (M : ℝ) * C_h ^ 2)) (by positivity)
    obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := (absolutelyContinuousOnInterval_iff h a b).mp h_ac
      (ε / (3 * C_h * C_Q)) (by positivity)
    refine ⟨min δ₂ δ₃, lt_min hδ₂_pos hδ₃_pos, fun m aₖ bₖ hle hsubk hdisj hlen ↦ ?_⟩
    have hV_sum : ∑ k : Fin m, matrixL2Norm (Q (bₖ k) - Q (aₖ k)) ≤ V_Q := by
      have hterm : ∀ k : Fin m, matrixL2Norm (Q (bₖ k) - Q (aₖ k)) ≤
          K_dim * ∑ i : ι, ∑ j : ι, ‖Q (bₖ k) i j - Q (aₖ k) i j‖ := fun k ↦
        matrixL2Norm_le_card_mul_entry _ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          norm_nonneg _) fun i j ↦ (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
            (Finset.mem_univ j)).trans (Finset.single_le_sum (fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
      have hswap : ∑ k : Fin m, ∑ i : ι, ∑ j : ι, ‖Q (bₖ k) i j - Q (aₖ k) i j‖ =
          ∑ i : ι, ∑ j : ι, ∑ k : Fin m, ‖Q (bₖ k) i j - Q (aₖ k) i j‖ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      have hbv_ij : ∀ i j : ι, ∑ k : Fin m, ‖Q (bₖ k) i j - Q (aₖ k) i j‖ ≤
          (eVariationOn (fun s ↦ Q s i j) (Icc a b)).toReal := fun i j ↦ by
        have hed := sum_edist_le_eVariationOn_of_disjoint (fun s ↦ Q s i j) hle hdisj
          Finset.univ a b hab fun k _ ↦ hsubk k
        have hfin := hQ.boundedVariationOn_apply hab hsub i j
        have h1 := ENNReal.toReal_mono hfin hed
        rw [ENNReal.toReal_sum (fun _ _ ↦ edist_ne_top _ _)] at h1
        simpa only [edist_dist, dist_eq_norm, ENNReal.toReal_ofReal (norm_nonneg _)] using h1
      calc ∑ k : Fin m, matrixL2Norm (Q (bₖ k) - Q (aₖ k))
          ≤ ∑ k : Fin m, K_dim * ∑ i : ι, ∑ j : ι, ‖Q (bₖ k) i j - Q (aₖ k) i j‖ :=
            Finset.sum_le_sum fun k _ ↦ hterm k
        _ = K_dim * ∑ i : ι, ∑ j : ι, ∑ k : Fin m, ‖Q (bₖ k) i j - Q (aₖ k) i j‖ := by
            rw [← Finset.mul_sum, hswap]
        _ ≤ V_Q := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum fun j _ ↦ hbv_ij i j) (Real.sqrt_nonneg _)
    have hh_sum : ∑ k : Fin m, ‖h (bₖ k) - h (aₖ k)‖ ≤ ε / (3 * C_h * C_Q) := by
      let F : ℕ → ℝ × ℝ := fun k ↦ if hk : k < m then (aₖ ⟨k, hk⟩, bₖ ⟨k, hk⟩) else (a, a)
      have hF_mem : (m, F) ∈ AbsolutelyContinuousOnInterval.disjWithin a b := by
        refine ⟨fun k hk ↦ ?_, fun k hk l hl hkl ↦ ?_⟩
        · have hk' := Finset.mem_range.mp hk
          dsimp only [F]
          rw [dite_eq_left hk', uIcc_of_le hab]
          exact ⟨hsubk ⟨k, hk'⟩ (left_mem_Icc.mpr (hle ⟨k, hk'⟩)),
            hsubk ⟨k, hk'⟩ (right_mem_Icc.mpr (hle ⟨k, hk'⟩))⟩
        · have hk' := Finset.mem_range.mp hk
          have hl' := Finset.mem_range.mp hl
          change Disjoint (uIoc (F k).1 (F k).2) (uIoc (F l).1 (F l).2)
          dsimp only [F]
          rw [dite_eq_left hk', dite_eq_left hl',
            uIoc_of_le (hle ⟨k, hk'⟩), uIoc_of_le (hle ⟨l, hl'⟩)]
          rw [Set.disjoint_iff]; rintro x ⟨hx1, hx2⟩
          have hne_fin : (⟨k, hk'⟩ : Fin m) ≠ ⟨l, hl'⟩ := fun h ↦ hkl (congrArg Fin.val h)
          exact (hdisj hne_fin).notMem_of_mem_left
            (a := (max (aₖ ⟨k, hk'⟩) (aₖ ⟨l, hl'⟩) + x) / 2)
            ⟨by linarith [hx1.1, le_max_left (aₖ ⟨k, hk'⟩) (aₖ ⟨l, hl'⟩)],
             by linarith [hx1.2, max_lt hx1.1 hx2.1]⟩
            ⟨by linarith [hx2.1, le_max_right (aₖ ⟨k, hk'⟩) (aₖ ⟨l, hl'⟩)],
             by linarith [hx2.2, max_lt hx1.1 hx2.1]⟩
      have hF_len : ∑ k ∈ Finset.range m, dist (F k).1 (F k).2 < δ₃ := by
        have heq : ∑ k ∈ Finset.range m, dist (F k).1 (F k).2 = ∑ k : Fin m, (bₖ k - aₖ k) := by
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun k _ ↦ by
            dsimp only [F]
            rw [dite_eq_left k.2, Real.dist_eq, abs_sub_comm,
              abs_of_nonneg (sub_nonneg.mpr (hle k))]
        exact (heq ▸ hlen).trans_le (min_le_right _ _)
      have hraw := (hδ₃ (m, F) hF_mem hF_len).le
      have heq : ∑ k ∈ Finset.range m, dist (h (F k).1) (h (F k).2) =
          ∑ k : Fin m, ‖h (bₖ k) - h (aₖ k)‖ := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun k _ ↦ by
          dsimp only [F]
          rw [dite_eq_left k.2, dist_comm, dist_eq_norm]
      exact heq ▸ hraw
    let r_k : Fin m → Fin M := fun k ↦ r_of ⟨aₖ k, hsubk k (left_mem_Icc.mpr (hle k))⟩
    have hh_r_lt : ∀ k : Fin m, ‖h (aₖ k) - h (t_mesh (r_k k))‖ < η := fun k ↦
      hr_of ⟨aₖ k, hsubk k (left_mem_Icc.mpr (hle k))⟩
    have hsplit : ∀ k : Fin m,
        (1 / 2 : ℝ) * RCLike.re ⟪h (bₖ k), (Q (bₖ k)).toEuclideanLin (h (bₖ k))⟫_𝕜 -
          (1 / 2 : ℝ) * RCLike.re ⟪h (aₖ k), (Q (aₖ k)).toEuclideanLin (h (aₖ k))⟫_𝕜 =
        (1 / 2 : ℝ) * RCLike.re ⟪h (bₖ k) - h (aₖ k),
            (Q (bₖ k)).toEuclideanLin (h (bₖ k) + h (aₖ k))⟫_𝕜 +
          (1 / 2 : ℝ) *
            (RCLike.re ⟪h (aₖ k), (Q (bₖ k) - Q (aₖ k)).toEuclideanLin (h (aₖ k))⟫_𝕜 -
            RCLike.re ⟪h (t_mesh (r_k k)),
              (Q (bₖ k) - Q (aₖ k)).toEuclideanLin (h (t_mesh (r_k k)))⟫_𝕜) +
          (1 / 2 : ℝ) * RCLike.re ⟪h (t_mesh (r_k k)),
            (Q (bₖ k) - Q (aₖ k)).toEuclideanLin (h (t_mesh (r_k k)))⟫_𝕜 := fun k ↦ by
      have hQb_herm := hQ.isHermitian (hsub (hsubk k (right_mem_Icc.mpr (hle k))))
      have hdiff_h : RCLike.re ⟪h (bₖ k) - h (aₖ k),
            (Q (bₖ k)).toEuclideanLin (h (bₖ k) + h (aₖ k))⟫_𝕜 =
          RCLike.re ⟪h (bₖ k), (Q (bₖ k)).toEuclideanLin (h (bₖ k))⟫_𝕜 -
            RCLike.re ⟪h (aₖ k), (Q (bₖ k)).toEuclideanLin (h (aₖ k))⟫_𝕜 := by
        have hcross : RCLike.re ⟪h (bₖ k), (Q (bₖ k)).toEuclideanLin (h (aₖ k))⟫_𝕜 =
            RCLike.re ⟪h (aₖ k), (Q (bₖ k)).toEuclideanLin (h (bₖ k))⟫_𝕜 := by
          have hadj : ⟪h (bₖ k), (Q (bₖ k)).toEuclideanLin (h (aₖ k))⟫_𝕜 =
              star ⟪h (aₖ k), (Q (bₖ k)).toEuclideanLin (h (bₖ k))⟫_𝕜 := by
            calc ⟪h (bₖ k), (Q (bₖ k)).toEuclideanLin (h (aₖ k))⟫_𝕜
                = ⟪(Q (bₖ k)).toEuclideanLin.adjoint (h (bₖ k)), h (aₖ k)⟫_𝕜 :=
                  (LinearMap.adjoint_inner_left _ _ _).symm
              _ = ⟪(Q (bₖ k)).toEuclideanLin (h (bₖ k)), h (aₖ k)⟫_𝕜 := by
                  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hQb_herm.eq]
              _ = star ⟪h (aₖ k), (Q (bₖ k)).toEuclideanLin (h (bₖ k))⟫_𝕜 :=
                  (inner_conj_symm _ _).symm
          rw [hadj, RCLike.star_def, RCLike.conj_re]
        simp only [map_add, inner_sub_left, inner_add_right, map_sub]
        linarith [hcross]
      have hdiff_Q : ⟪h (aₖ k), (Q (bₖ k) - Q (aₖ k)).toEuclideanLin (h (aₖ k))⟫_𝕜 =
          ⟪h (aₖ k), (Q (bₖ k)).toEuclideanLin (h (aₖ k))⟫_𝕜 -
            ⟪h (aₖ k), (Q (aₖ k)).toEuclideanLin (h (aₖ k))⟫_𝕜 := by
        rw [show (Q (bₖ k) - Q (aₖ k)).toEuclideanLin =
              (Q (bₖ k)).toEuclideanLin - (Q (aₖ k)).toEuclideanLin from
            map_sub (Matrix.toEuclideanLin (𝕜 := 𝕜)) _ _,
          LinearMap.sub_apply, inner_sub_right]
      rw [hdiff_h, hdiff_Q, map_sub]; ring
    have hpart1 : ∑ k : Fin m, (1 / 2 : ℝ) * RCLike.re ⟪h (bₖ k) - h (aₖ k),
        (Q (bₖ k)).toEuclideanLin (h (bₖ k) + h (aₖ k))⟫_𝕜 ≤ ε / 3 := by
      have hterm : ∀ k : Fin m, (1 / 2 : ℝ) * RCLike.re ⟪h (bₖ k) - h (aₖ k),
          (Q (bₖ k)).toEuclideanLin (h (bₖ k) + h (aₖ k))⟫_𝕜 ≤
          C_h * C_Q * ‖h (bₖ k) - h (aₖ k)‖ := fun k ↦ by
        have hb_mem := hsubk k (right_mem_Icc.mpr (hle k))
        have ha_mem := hsubk k (left_mem_Icc.mpr (hle k))
        have hnorm_sum : ‖h (bₖ k) + h (aₖ k)‖ ≤ 2 * C_h :=
          (norm_add_le _ _).trans (by linarith [hh_bdd _ hb_mem, hh_bdd _ ha_mem])
        have hlin : ‖(Q (bₖ k)).toEuclideanLin (h (bₖ k) + h (aₖ k))‖ ≤ C_Q * (2 * C_h) :=
          (norm_toEuclideanLin_le _ _).trans
            (mul_le_mul (hQ_bdd _ hb_mem) hnorm_sum (norm_nonneg _) (by positivity))
        have hcs : RCLike.re ⟪h (bₖ k) - h (aₖ k),
            (Q (bₖ k)).toEuclideanLin (h (bₖ k) + h (aₖ k))⟫_𝕜 ≤
            ‖h (bₖ k) - h (aₖ k)‖ * (C_Q * (2 * C_h)) :=
          (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left hlin (norm_nonneg _)))
        linarith
      calc ∑ k : Fin m, (1 / 2 : ℝ) * RCLike.re ⟪h (bₖ k) - h (aₖ k),
              (Q (bₖ k)).toEuclideanLin (h (bₖ k) + h (aₖ k))⟫_𝕜
          ≤ ∑ k : Fin m, C_h * C_Q * ‖h (bₖ k) - h (aₖ k)‖ := Finset.sum_le_sum fun k _ ↦ hterm k
        _ = C_h * C_Q * ∑ k : Fin m, ‖h (bₖ k) - h (aₖ k)‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ C_h * C_Q * (ε / (3 * C_h * C_Q)) := mul_le_mul_of_nonneg_left hh_sum (by positivity)
        _ = ε / 3 := by field_simp [hCh_pos.ne', hCQ_pos.ne']
    have hpart2 : ∑ k : Fin m, (1 / 2 : ℝ) * (RCLike.re
        ⟪h (aₖ k), (Q (bₖ k) - Q (aₖ k)).toEuclideanLin (h (aₖ k))⟫_𝕜 - RCLike.re
        ⟪h (t_mesh (r_k k)), (Q (bₖ k) - Q (aₖ k)).toEuclideanLin (h (t_mesh (r_k k)))⟫_𝕜) ≤
        ε / 3 := by
      have hterm : ∀ k : Fin m, (1 / 2 : ℝ) * (RCLike.re
          ⟪h (aₖ k), (Q (bₖ k) - Q (aₖ k)).toEuclideanLin (h (aₖ k))⟫_𝕜 - RCLike.re
          ⟪h (t_mesh (r_k k)), (Q (bₖ k) - Q (aₖ k)).toEuclideanLin (h (t_mesh (r_k k)))⟫_𝕜) ≤
          C_h * η * matrixL2Norm (Q (bₖ k) - Q (aₖ k)) := fun k ↦ by
        let A := (Q (bₖ k) - Q (aₖ k)).toEuclideanLin
        let x := h (aₖ k); let y := h (t_mesh (r_k k))
        have hid : ⟪x, A x⟫_𝕜 - ⟪y, A y⟫_𝕜 = ⟪x - y, A x⟫_𝕜 + ⟪y, A (x - y)⟫_𝕜 := by
          simp only [map_sub, inner_sub_left, inner_sub_right]; abel
        have h1 : RCLike.re ⟪x - y, A x⟫_𝕜 ≤ η * (matrixL2Norm (Q (bₖ k) - Q (aₖ k)) * C_h) :=
          (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul (hh_r_lt k).le
            ((norm_toEuclideanLin_le _ _).trans (mul_le_mul_of_nonneg_left
              (hh_bdd _ (hsubk k (left_mem_Icc.mpr (hle k)))) (matrixL2Norm_nonneg _)))
            (norm_nonneg _) hη_pos.le))
        have h2 : RCLike.re ⟪y, A (x - y)⟫_𝕜 ≤ C_h * (matrixL2Norm (Q (bₖ k) - Q (aₖ k)) * η) :=
          (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul
            (hh_bdd _ (ht_mesh_mem (r_k k)))
            ((norm_toEuclideanLin_le _ _).trans (mul_le_mul (le_refl _) (hh_r_lt k).le
              (norm_nonneg _) (matrixL2Norm_nonneg _)))
            (norm_nonneg _) hCh_pos.le))
        rw [← map_sub, hid, map_add]; linarith
      calc ∑ k : Fin m, (1 / 2 : ℝ) * (RCLike.re
              ⟪h (aₖ k), (Q (bₖ k) - Q (aₖ k)).toEuclideanLin (h (aₖ k))⟫_𝕜 - RCLike.re
              ⟪h (t_mesh (r_k k)), (Q (bₖ k) - Q (aₖ k)).toEuclideanLin (h (t_mesh (r_k k)))⟫_𝕜)
          ≤ ∑ k : Fin m, C_h * η * matrixL2Norm (Q (bₖ k) - Q (aₖ k)) :=
            Finset.sum_le_sum fun k _ ↦ hterm k
        _ = C_h * η * ∑ k : Fin m, matrixL2Norm (Q (bₖ k) - Q (aₖ k)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ C_h * η * V_Q := mul_le_mul_of_nonneg_left hV_sum (by positivity)
        _ ≤ C_h * η * (V_Q + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ε / 3 := by
            dsimp only [η]
            field_simp [hCh_pos.ne', (show (0 : ℝ) < V_Q + 1 by linarith).ne']
    have hpart3 : ∑ k : Fin m, (1 / 2 : ℝ) * RCLike.re ⟪h (t_mesh (r_k k)),
        (Q (bₖ k) - Q (aₖ k)).toEuclideanLin (h (t_mesh (r_k k)))⟫_𝕜 ≤ ε / 3 := by
      have hfib : ∑ k : Fin m, (1 / 2 : ℝ) * RCLike.re ⟪h (t_mesh (r_k k)),
            (Q (bₖ k) - Q (aₖ k)).toEuclideanLin (h (t_mesh (r_k k)))⟫_𝕜 =
          ∑ r : Fin M, (1 / 2 : ℝ) * RCLike.re ⟪h (t_mesh r),
            (∑ k ∈ Finset.univ.filter (fun k ↦ r_k k = r),
              (Q (bₖ k) - Q (aₖ k))).toEuclideanLin (h (t_mesh r))⟫_𝕜 := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin M)))
          (g := r_k) (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hcon : ∀ k ∈ Finset.univ.filter (fun k ↦ r_k k = r),
            (1 / 2 : ℝ) * RCLike.re ⟪h (t_mesh (r_k k)),
              (Q (bₖ k) - Q (aₖ k)).toEuclideanLin (h (t_mesh (r_k k)))⟫_𝕜 =
            (1 / 2 : ℝ) * RCLike.re ⟪h (t_mesh r),
              (Q (bₖ k) - Q (aₖ k)).toEuclideanLin (h (t_mesh r))⟫_𝕜 := fun k hk ↦ by
          rw [(Finset.mem_filter.mp hk).2]
        rw [Finset.sum_congr rfl hcon, ← Finset.mul_sum]
        congr 1
        rw [map_sum (Matrix.toEuclideanLin (𝕜 := 𝕜)), LinearMap.sum_apply, inner_sum, map_sum]
      have hr_le : ∀ r : Fin M, (1 / 2 : ℝ) * RCLike.re ⟪h (t_mesh r),
          (∑ k ∈ Finset.univ.filter (fun k ↦ r_k k = r),
            (Q (bₖ k) - Q (aₖ k))).toEuclideanLin (h (t_mesh r))⟫_𝕜 ≤
          (1 / 2 : ℝ) * (ε / (3 * (M : ℝ) * C_h ^ 2)) * C_h ^ 2 := by
        intro r
        let S_r := Finset.univ.filter (fun k : Fin m ↦ r_k k = r)
        let e_r := (S_r.equivFin)
        have hlen_r : ∑ j : Fin S_r.card, (bₖ (e_r.symm j).1 - aₖ (e_r.symm j).1) < δ₂ := by
          change ∑ j : Fin S_r.card, (fun x : S_r ↦ bₖ x.1 - aₖ x.1) (e_r.symm j) < δ₂
          rw [Equiv.sum_comp e_r.symm (fun x : S_r ↦ bₖ x.1 - aₖ x.1),
            Finset.sum_coe_sort S_r (fun k ↦ bₖ k - aₖ k)]
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun k _ _ ↦ sub_nonneg.mpr (hle k)).trans_lt (hlen.trans_le (min_le_left _ _))
        have hQ_r := hδ₂ S_r.card (fun j ↦ aₖ (e_r.symm j).1) (fun j ↦ bₖ (e_r.symm j).1)
          (fun _ ↦ hle _) (fun _ ↦ hsubk _)
          (fun j₁ j₂ hj ↦ hdisj (fun heq ↦ hj (e_r.symm.injective (Subtype.ext heq)))) hlen_r
        have hsum_eq : ∑ j : Fin S_r.card, (Q (bₖ (e_r.symm j).1) - Q (aₖ (e_r.symm j).1)) =
            ∑ k ∈ S_r, (Q (bₖ k) - Q (aₖ k)) := by
          change ∑ j : Fin S_r.card,
              (fun x : S_r ↦ Q (bₖ x.1) - Q (aₖ x.1)) (e_r.symm j) =
            ∑ k ∈ S_r, (Q (bₖ k) - Q (aₖ k))
          rw [Equiv.sum_comp e_r.symm (fun x : S_r ↦ Q (bₖ x.1) - Q (aₖ x.1)),
            Finset.sum_coe_sort S_r (fun k ↦ Q (bₖ k) - Q (aₖ k))]
        have hre_le := re_inner_le_smul_norm_sq_of_le (hsum_eq ▸ hQ_r) (h (t_mesh r))
        have hnorm_sq : ‖h (t_mesh r)‖ ^ 2 ≤ C_h ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (h (t_mesh r)), hCh_pos])
            (hh_bdd _ (ht_mesh_mem r))
        have hmul_le := mul_le_mul_of_nonneg_left hnorm_sq
          (by positivity : 0 ≤ ε / (3 * (M : ℝ) * C_h ^ 2))
        linarith
      rw [hfib]
      calc ∑ r : Fin M, (1 / 2 : ℝ) * RCLike.re ⟪h (t_mesh r),
              (∑ k ∈ Finset.univ.filter (fun k ↦ r_k k = r),
                (Q (bₖ k) - Q (aₖ k))).toEuclideanLin (h (t_mesh r))⟫_𝕜
          ≤ ∑ _r : Fin M, ((1 / 2 : ℝ) * (ε / (3 * (M : ℝ) * C_h ^ 2)) * C_h ^ 2) :=
            Finset.sum_le_sum fun r _ ↦ hr_le r
        _ = ε / 6 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hM_pos.ne', hCh_pos.ne']; ring
        _ ≤ ε / 3 := by linarith
    calc ∑ k : Fin m,
            ((1 / 2 : ℝ) * RCLike.re ⟪h (bₖ k), (Q (bₖ k)).toEuclideanLin (h (bₖ k))⟫_𝕜 -
            (1 / 2 : ℝ) * RCLike.re ⟪h (aₖ k), (Q (aₖ k)).toEuclideanLin (h (aₖ k))⟫_𝕜)
        = (∑ k : Fin m, (1 / 2 : ℝ) * RCLike.re ⟪h (bₖ k) - h (aₖ k),
              (Q (bₖ k)).toEuclideanLin (h (bₖ k) + h (aₖ k))⟫_𝕜) +
          (∑ k : Fin m, (1 / 2 : ℝ) * (RCLike.re ⟪h (aₖ k),
              (Q (bₖ k) - Q (aₖ k)).toEuclideanLin (h (aₖ k))⟫_𝕜 - RCLike.re ⟪h (t_mesh (r_k k)),
              (Q (bₖ k) - Q (aₖ k)).toEuclideanLin (h (t_mesh (r_k k)))⟫_𝕜)) +
          (∑ k : Fin m, (1 / 2 : ℝ) * RCLike.re ⟪h (t_mesh (r_k k)),
              (Q (bₖ k) - Q (aₖ k)).toEuclideanLin (h (t_mesh (r_k k)))⟫_𝕜) := by
          simp_rw [hsplit, Finset.sum_add_distrib]
      _ ≤ ε / 3 + ε / 3 + ε / 3 := add_le_add (add_le_add hpart1 hpart2) hpart3
      _ = ε := by ring

/-- **Upper Fundamental Theorem of Calculus for `IsLocallyAUCOn` quadratic forms**: if `Q` is
`IsLocallyAUCOn` on `T`, `h` is `IsLocallyACOn` on `T` with derivative `h'` a.e. on `Icc a b ⊆ T`
(`a ≤ b`), then `(1 / 2) * Re ⟪h b, Q b (h b)⟫ - (1 / 2) * Re ⟪h a, Q a (h a)⟫` is bounded above by
`∫ t in a..b, ((1 / 2) * Re ⟪h t, (matrixDeriv Q t) (h t)⟫ + Re ⟪h t, Q t (h' t)⟫)`. -/
theorem re_inner_sub_le_integral_of_isLocallyAUCOn {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] {T : Set ℝ} {Q : ℝ → Matrix ι ι 𝕜}
    {h h' : ℝ → EuclideanSpace 𝕜 ι} {a b : ℝ}
    (hQ : IsLocallyAUCOn T Q) (hh : IsLocallyACOn T h)
    (hab : a ≤ b) (hsub : Icc a b ⊆ T)
    (hh' : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt h (h' t) t) :
    (1 / 2 : ℝ) * RCLike.re ⟪h b, (Q b).toEuclideanLin (h b)⟫_𝕜 -
      (1 / 2 : ℝ) * RCLike.re ⟪h a, (Q a).toEuclideanLin (h a)⟫_𝕜 ≤
      ∫ t in a..b, ((1 / 2 : ℝ) * RCLike.re ⟪h t, (matrixDeriv Q t).toEuclideanLin (h t)⟫_𝕜 +
        RCLike.re ⟪h t, (Q t).toEuclideanLin (h' t)⟫_𝕜) := by
  let φ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * RCLike.re ⟪h t, (Q t).toEuclideanLin (h t)⟫_𝕜
  have hftc := (intervalIntegral_deriv_ge_sub_of_auc hab
    (boundedVariationOn_re_inner_matrix hQ hh hab hsub)
    (upperVariation_re_inner_matrix hQ hh hab hsub)).2
  have hQ_diff : ∀ᵐ t ∂volume.restrict (Icc a b),
      ∀ i j : ι, HasDerivAt (fun s ↦ Q s i j) (matrixDeriv Q t i j) t := by
    have h_ij : ∀ i j : ι, ∀ᵐ t, t ∈ Icc a b → DifferentiableAt ℝ (fun s ↦ Q s i j) t :=
      fun i j ↦ by
        have hbv : BoundedVariationOn (fun s ↦ Q s i j) (uIcc a b) := by
          rw [uIcc_of_le hab]; exact hQ.boundedVariationOn_apply hab hsub i j
        filter_upwards [hbv.ae_differentiableAt_of_mem_uIcc] with t ht htmem
        exact ht (uIcc_of_le hab ▸ htmem)
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ h_ij i j] with t ht htmem i j
    exact (ht i j htmem).hasDerivAt
  have hae_eq : ∀ᵐ t ∂volume.restrict (uIoc a b),
      deriv φ t = (1 / 2 : ℝ) * RCLike.re ⟪h t, (matrixDeriv Q t).toEuclideanLin (h t)⟫_𝕜 +
        RCLike.re ⟪h t, (Q t).toEuclideanLin (h' t)⟫_𝕜 := by
    rw [uIoc_of_le hab]
    have hsub_ioc : Ioc a b ⊆ Icc a b := Ioc_subset_Icc_self
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_ioc hQ_diff,
      ae_restrict_of_ae_restrict_of_subset hsub_ioc hh',
      ae_restrict_mem measurableSet_Ioc] with t htQ hth ht_ioc
    exact (hasDerivAt_half_re_inner_matrix (dQ := matrixDeriv Q t)
      (hQ.isHermitian (hsub (Ioc_subset_Icc_self ht_ioc))) htQ hth).deriv
  have hint_eq : ∫ t in a..b, deriv φ t = ∫ t in a..b,
      ((1 / 2 : ℝ) * RCLike.re ⟪h t, (matrixDeriv Q t).toEuclideanLin (h t)⟫_𝕜 +
        RCLike.re ⟪h t, (Q t).toEuclideanLin (h' t)⟫_𝕜) :=
    intervalIntegral.integral_congr_ae (by
      rw [ae_restrict_iff' measurableSet_uIoc] at hae_eq
      exact hae_eq)
  exact hftc.trans_eq hint_eq

end UpperFTC

section Witnesses

private lemma step_deriv_eq_zero_ae (v₀ v₁ : ℝ) :
    ∀ᵐ t : ℝ, deriv (fun x : ℝ ↦ if x < (1 / 2 : ℝ) then v₀ else v₁) t = 0 := by
  have hne : ∀ᵐ t : ℝ, t ≠ (1 / 2 : ℝ) := by simp [ae_iff, measure_singleton]
  filter_upwards [hne] with t ht
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · have hev : (fun x : ℝ ↦ if x < (1 / 2 : ℝ) then v₀ else v₁) =ᶠ[𝓝 t] fun _ ↦ v₀ :=
      Filter.mem_of_superset (Iio_mem_nhds hlt) fun _ (hy : _ < 1 / 2) ↦ ite_eq_left hy
    rw [hev.deriv_eq, deriv_const]
  · have hev : (fun x : ℝ ↦ if x < (1 / 2 : ℝ) then v₀ else v₁) =ᶠ[𝓝 t] fun _ ↦ v₁ :=
      Filter.mem_of_superset (Ioi_mem_nhds hgt) fun _ (hy : 1 / 2 < _) ↦
        ite_eq_right (not_lt.mpr hy.le)
    rw [hev.deriv_eq, deriv_const]

/-- **Sharpness witness (exponential equality)**: for `Φ(t) = Real.exp (-γ * t)` and any
`t₀ T : ℝ`, both hypotheses of `ac_le_mul_exp_of_ae_deriv_le` hold and equality is attained. -/
private theorem exp_decay_comparison_equality_witness (t₀ T γ : ℝ) :
    let Φ : ℝ → ℝ := fun t ↦ Real.exp (-γ * t)
    AbsolutelyContinuousOnInterval Φ t₀ T ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ T), deriv Φ t ≤ -γ * Φ t) ∧
      Φ T = Φ t₀ * Real.exp (-γ * (T - t₀)) := by
  intro Φ
  refine ⟨ac_exp_mul (-γ) t₀ T, Eventually.of_forall fun t ↦ ?_, ?_⟩
  · rw [(hasDerivAt_exp_mul (-γ) t).deriv]
  · dsimp only [Φ]; rw [← Real.exp_add]; congr 1; ring

/-- **Strict-inequality witness (downward step jump in $\mathrm{AUC}$)**: the decreasing step
function `f x = if x < 1 / 2 then 1 else 0` has bounded variation and satisfies the upper-variation
condition on `[0, 1]`, with `f 1 - f 0 = -1 < 0 = ∫ t in (0 : ℝ)..1, deriv f t`. -/
theorem stepDrop_auc_and_sub_lt_intervalIntegral_deriv :
    let f : ℝ → ℝ := fun x ↦ if x < (1 / 2 : ℝ) then 1 else 0
    BoundedVariationOn f (Icc 0 1) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (m : ℕ) (aₖ bₖ : Fin m → ℝ),
          (∀ i, aₖ i ≤ bₖ i) → (∀ i, Icc (aₖ i) (bₖ i) ⊆ Icc 0 1) →
          Pairwise (fun i j ↦ Disjoint (Ioo (aₖ i) (bₖ i)) (Ioo (aₖ j) (bₖ j))) →
          (∑ i, (bₖ i - aₖ i)) < δ → ∑ i, (f (bₖ i) - f (aₖ i)) ≤ ε) ∧
      f 1 - f 0 < ∫ t in (0 : ℝ)..1, deriv f t := by
  intro f
  have hanti : AntitoneOn f (Icc 0 1) := fun x _ y _ hxy ↦ by
    dsimp only [f]; split_ifs <;> linarith
  have hmono : MonotoneOn (fun x ↦ -f x) (Icc 0 1) := fun x hx y hy hxy ↦
    neg_le_neg (hanti hx hy hxy)
  have hbv_neg : BoundedVariationOn (fun x ↦ -f x) (Icc 0 1) :=
    hmono.boundedVariationOn (C := 1) fun x _ ↦ by dsimp only [f]; split_ifs <;> norm_num
  have hbv : BoundedVariationOn f (Icc 0 1) := by
    have hneg := LipschitzWith.id.neg.comp_boundedVariationOn hbv_neg
    refine ne_top_of_le_ne_top hneg (le_of_eq (eVariationOn.congr fun x _ ↦ ?_))
    exact (neg_neg _).symm
  have huv : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (m : ℕ) (aₖ bₖ : Fin m → ℝ),
        (∀ i, aₖ i ≤ bₖ i) → (∀ i, Icc (aₖ i) (bₖ i) ⊆ Icc 0 1) →
        Pairwise (fun i j ↦ Disjoint (Ioo (aₖ i) (bₖ i)) (Ioo (aₖ j) (bₖ j))) →
        (∑ i, (bₖ i - aₖ i)) < δ → ∑ i, (f (bₖ i) - f (aₖ i)) ≤ ε := fun ε hε ↦ by
    refine ⟨1, zero_lt_one, fun m aₖ bₖ hle hsub _ _ ↦ ?_⟩
    have hnonpos : ∑ i : Fin m, (f (bₖ i) - f (aₖ i)) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ sub_nonpos.mpr (hanti (hsub i (left_mem_Icc.mpr (hle i)))
        (hsub i (right_mem_Icc.mpr (hle i))) (hle i))
    exact hnonpos.trans hε.le
  have hint : ∫ t in (0 : ℝ)..1, deriv f t = 0 := by
    rw [intervalIntegral.integral_congr_ae ((step_deriv_eq_zero_ae 1 0).mono fun _ h _ ↦ h)]
    simp
  have hdiff : f 1 - f 0 = -1 := by dsimp only [f]; norm_num
  exact ⟨hbv, huv, by linarith⟩

/-- **Non-$\mathrm{AUC}$ counterexample (upward step jump)**: the increasing step function
`g x = if x < 1 / 2 then 0 else 1` has bounded variation on `[0, 1]`, yet fails the upper-variation
condition and violates `g 1 - g 0 ≤ ∫ t in (0 : ℝ)..1, deriv g t`. -/
theorem stepJump_not_auc_and_not_sub_le_intervalIntegral_deriv :
    let g : ℝ → ℝ := fun x ↦ if x < (1 / 2 : ℝ) then 0 else 1
    BoundedVariationOn g (Icc 0 1) ∧
      ¬ (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (m : ℕ) (aₖ bₖ : Fin m → ℝ),
          (∀ i, aₖ i ≤ bₖ i) → (∀ i, Icc (aₖ i) (bₖ i) ⊆ Icc 0 1) →
          Pairwise (fun i j ↦ Disjoint (Ioo (aₖ i) (bₖ i)) (Ioo (aₖ j) (bₖ j))) →
          (∑ i, (bₖ i - aₖ i)) < δ → ∑ i, (g (bₖ i) - g (aₖ i)) ≤ ε) ∧
      ¬ (g 1 - g 0 ≤ ∫ t in (0 : ℝ)..1, deriv g t) := by
  intro g
  have hmono : MonotoneOn g (Icc 0 1) := fun x _ y _ hxy ↦ by
    dsimp only [g]; split_ifs <;> linarith
  have hbv : BoundedVariationOn g (Icc 0 1) :=
    hmono.boundedVariationOn (C := 1) fun x _ ↦ by dsimp only [g]; split_ifs <;> norm_num
  have hnot_uv : ¬ (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (m : ℕ) (aₖ bₖ : Fin m → ℝ),
        (∀ i, aₖ i ≤ bₖ i) → (∀ i, Icc (aₖ i) (bₖ i) ⊆ Icc 0 1) →
        Pairwise (fun i j ↦ Disjoint (Ioo (aₖ i) (bₖ i)) (Ioo (aₖ j) (bₖ j))) →
        (∑ i, (bₖ i - aₖ i)) < δ → ∑ i, (g (bₖ i) - g (aₖ i)) ≤ ε) := by
    intro h
    obtain ⟨δ, hδ, hbound⟩ := h (1 / 2) (by norm_num)
    let η := min (δ / 4) (1 / 4)
    have hη_pos : 0 < η := lt_min (by linarith) (by norm_num)
    have hval := hbound 1 (fun _ ↦ 1 / 2 - η) (fun _ ↦ 1 / 2 + η) (fun _ ↦ by linarith)
      (fun _ x hx ↦ ⟨by linarith [hx.1, min_le_right (δ / 4) (1 / 4)],
        by linarith [hx.2, min_le_right (δ / 4) (1 / 4)]⟩)
      (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          linarith [min_le_left (δ / 4) (1 / 4)])
    have hga : g (1 / 2 - η) = 0 := by dsimp only [g]; rw [ite_eq_left (by linarith)]
    have hgb : g (1 / 2 + η) = 1 := by dsimp only [g]; rw [ite_eq_right (by linarith)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hga, hgb, sub_zero] at hval
    linarith
  have hint : ∫ t in (0 : ℝ)..1, deriv g t = 0 := by
    rw [intervalIntegral.integral_congr_ae ((step_deriv_eq_zero_ae 0 1).mono fun _ h _ ↦ h)]
    simp
  have hdiff : g 1 - g 0 = 1 := by dsimp only [g]; norm_num
  exact ⟨hbv, hnot_uv, by linarith⟩

end Witnesses

end PaperLib.Dynamics
