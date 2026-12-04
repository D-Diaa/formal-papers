/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.LogarithmicNorm
public import TauCeti.Dynamics.Flow.Variational

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Gröbner--Alekseev Nonlinear Variation-of-Constants Formula

Establishes the Gröbner--Alekseev nonlinear variation-of-constants formula for globally
Lipschitz `C^1` autonomous vector fields on real Banach spaces, together with the
logarithmic-norm exponential upper bound for the flow Jacobian, the resulting Alekseev nonlinear
perturbation error estimate, and the linear specialization recovering Duhamel's formula.

## Main declarations

* `ODE.hasDerivAt_flowOfLipschitz_sub_apply`: derivative of `u ↦ φ_{t - u}(y u)` along a
  differentiable curve `y`.
* `ODE.grobnerAlekseev_eq_add_intervalIntegral`: the Gröbner--Alekseev variation-of-constants
  formula `y t = φ_t(x₀) + ∫_0^t Dφ_{t - s}(y s) (y' s - v (y s)) ds`.
* `ODE.norm_fderiv_flowOfLipschitz_le_exp_integral_logNorm`: logarithmic-norm integral exponential
  bound `‖Dφ_τ(x)‖ ≤ exp (∫_0^τ μ(Dv(φ_r(x))) dr)` for `τ ≥ 0`.
* `ODE.norm_fderiv_flowOfLipschitz_le_exp_of_logNorm_le`: uniform logarithmic-norm exponential
  bound `‖Dφ_τ(x)‖ ≤ exp (M * τ)` when `μ(Dv(φ_r(x))) ≤ M` on `[0, τ]`.
* `ODE.norm_sub_flowOfLipschitz_le_integral_exp_logNorm`: Alekseev perturbation error bound
  `‖y t - φ_t(x₀)‖ ≤ ∫_0^t exp (M * (t - s)) * ‖y' s - v (y s)‖ ds`.
* `ODE.grobnerAlekseev_linear_eq_duhamel`: linear specialization recovering Duhamel's formula.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace ODE

section GrobnerAlekseev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma hasFDerivAt_uncurry_flowOfLipschitz {v : E → E} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v) (p : ℝ × E) :
    HasFDerivAt (Function.uncurry (TauCeti.flowOfLipschitz v hv))
      (fderiv ℝ (Function.uncurry (TauCeti.flowOfLipschitz v hv)) p) p :=
  ((TauCeti.contDiff_flowOfLipschitz 0 v hv (by simpa using hvs)).differentiable
    one_ne_zero p).hasFDerivAt

private lemma fderiv_uncurry_flowOfLipschitz_inr {v : E → E} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v) (τ : ℝ) (x : E) :
    (fderiv ℝ (Function.uncurry (TauCeti.flowOfLipschitz v hv)) (τ, x)).comp
      (ContinuousLinearMap.inr ℝ ℝ E) =
      fderiv ℝ (TauCeti.flowOfLipschitz v hv τ) x := by
  have hΦ := hasFDerivAt_uncurry_flowOfLipschitz hv hvs (τ, x)
  have hι : HasFDerivAt (fun z : E ↦ (τ, z)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
    (hasFDerivAt_const τ x).prodMk (hasFDerivAt_id x)
  exact (hΦ.comp x hι).fderiv.symm

private lemma continuous_fderiv_flowOfLipschitz_uncurry {v : E → E} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v) :
    Continuous fun p : ℝ × E ↦ fderiv ℝ (TauCeti.flowOfLipschitz v hv p.1) p.2 := by
  have hcont : Continuous
      (fderiv ℝ (Function.uncurry (TauCeti.flowOfLipschitz v hv))) :=
    (TauCeti.contDiff_flowOfLipschitz 0 v hv (by simpa using hvs)).continuous_fderiv one_ne_zero
  have hcomp : Continuous fun L : ℝ × E →L[ℝ] E ↦
      L.comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip (ContinuousLinearMap.inr ℝ ℝ E) |>.continuous
  refine (hcomp.comp hcont).congr fun p ↦ ?_
  exact fderiv_uncurry_flowOfLipschitz_inr hv hvs p.1 p.2

/-- **Time-shifted flow derivative along a curve**: for a globally Lipschitz `C^1` autonomous
vector field `v` and a curve `y : ℝ → E` with `HasDerivAt y y' s`, the curve
`u ↦ TauCeti.flowOfLipschitz v hv (t - u) (y u)` has derivative
`fderiv ℝ (TauCeti.flowOfLipschitz v hv (t - s)) (y s) (y' - v (y s))` at `s`. -/
theorem hasDerivAt_flowOfLipschitz_sub_apply {v : E → E} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v)
    {y : ℝ → E} {y' : E} {t s : ℝ} (hy : HasDerivAt y y' s) :
    HasDerivAt (fun u ↦ TauCeti.flowOfLipschitz v hv (t - u) (y u))
      (fderiv ℝ (TauCeti.flowOfLipschitz v hv (t - s)) (y s) (y' - v (y s))) s := by
  have hg : HasDerivAt (fun u : ℝ ↦ (t - u, y u)) (-1, y') s :=
    ((hasDerivAt_id s).const_sub t).prodMk hy
  have hchain : HasDerivAt (fun u ↦ TauCeti.flowOfLipschitz v hv (t - u) (y u))
      (fderiv ℝ (Function.uncurry (TauCeti.flowOfLipschitz v hv)) (t - s, y s) (-1, y')) s := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      (hasFDerivAt_uncurry_flowOfLipschitz hv hvs (t - s, y s)).comp_hasDerivAt s hg
  have hι1 : HasDerivAt (fun r : ℝ ↦ (r, y s)) (1, (0 : E)) (t - s) :=
    (hasDerivAt_id (t - s)).prodMk (hasDerivAt_const (t - s) (y s))
  have htime : fderiv ℝ (Function.uncurry (TauCeti.flowOfLipschitz v hv)) (t - s, y s)
      (1, (0 : E)) = v (TauCeti.flowOfLipschitz v hv (t - s) (y s)) :=
    ((hasFDerivAt_uncurry_flowOfLipschitz hv hvs (t - s, y s)).comp_hasDerivAt
      (t - s) hι1).unique (TauCeti.hasDerivAt_flowOfLipschitz hv (y s) (t - s))
  have hspace : fderiv ℝ (Function.uncurry (TauCeti.flowOfLipschitz v hv)) (t - s, y s) (0, y') =
      fderiv ℝ (TauCeti.flowOfLipschitz v hv (t - s)) (y s) y' := by
    simpa using congrArg (fun L : E →L[ℝ] E ↦ L y')
      (fderiv_uncurry_flowOfLipschitz_inr hv hvs (t - s) (y s))
  have hvel : fderiv ℝ (TauCeti.flowOfLipschitz v hv (t - s)) (y s) (v (y s)) =
      v (TauCeti.flowOfLipschitz v hv (t - s) (y s)) := by
    have hx0 : HasDerivAt (fun r ↦ TauCeti.flowOfLipschitz v hv r (y s)) (v (y s)) 0 := by
      simpa using TauCeti.hasDerivAt_flowOfLipschitz hv (y s) 0
    have hy0 : HasDerivAt
        (fun r ↦ TauCeti.flowOfLipschitz v hv r (TauCeti.flowOfLipschitz v hv (t - s) (y s)))
        (v (TauCeti.flowOfLipschitz v hv (t - s) (y s))) 0 := by
      simpa using TauCeti.hasDerivAt_flowOfLipschitz hv
        (TauCeti.flowOfLipschitz v hv (t - s) (y s)) 0
    exact Flow.fderiv_apply_of_hasDerivAt hx0 hy0
      (TauCeti.differentiable_flowOfLipschitz_apply hv hvs (t - s) (y s))
  refine hchain.congr_deriv ?_
  have hsplit : ((-1 : ℝ), y') = (-1 : ℝ) • ((1 : ℝ), (0 : E)) + ((0 : ℝ), y') := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, htime, hspace, ← hvel, map_sub]
  simp [sub_eq_add_neg, add_comm]

/-- **Gröbner--Alekseev nonlinear variation-of-constants formula**: for a globally Lipschitz `C^1`
autonomous vector field `v` and a differentiable curve `y` on `Set.uIcc 0 t` with continuous
derivative `y'` and initial value `y 0 = x₀`,
`y t = φ_t(x₀) + ∫ s in (0 : ℝ)..t, fderiv ℝ (φ_{t - s}) (y s) (y' s - v (y s))`. -/
theorem grobnerAlekseev_eq_add_intervalIntegral {v : E → E} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v)
    {x₀ : E} {y y' : ℝ → E} {t : ℝ}
    (hy₀ : y 0 = x₀)
    (hy_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt y (y' s) s)
    (hy'_cont : ContinuousOn y' (Set.uIcc 0 t)) :
    y t = TauCeti.flowOfLipschitz v hv t x₀ +
      ∫ s in (0 : ℝ)..t,
        fderiv ℝ (TauCeti.flowOfLipschitz v hv (t - s)) (y s) (y' s - v (y s)) := by
  have hy_cont : ContinuousOn y (Set.uIcc 0 t) := fun s hs ↦
    (hy_deriv s hs).continuousAt.continuousWithinAt
  have hpair_cont : ContinuousOn (fun s : ℝ ↦ (t - s, y s)) (Set.uIcc 0 t) :=
    (continuous_const.sub continuous_id).continuousOn.prodMk hy_cont
  have hjac_cont : ContinuousOn
      (fun s : ℝ ↦ fderiv ℝ (TauCeti.flowOfLipschitz v hv (t - s)) (y s)) (Set.uIcc 0 t) :=
    (continuous_fderiv_flowOfLipschitz_uncurry hv hvs).comp_continuousOn hpair_cont
  have hres_cont : ContinuousOn (fun s : ℝ ↦ y' s - v (y s)) (Set.uIcc 0 t) :=
    hy'_cont.sub (hv.continuous.comp_continuousOn hy_cont)
  have hint_cont : ContinuousOn
      (fun s : ℝ ↦ fderiv ℝ (TauCeti.flowOfLipschitz v hv (t - s)) (y s) (y' s - v (y s)))
      (Set.uIcc 0 t) :=
    hjac_cont.clm_apply hres_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hasDerivAt_flowOfLipschitz_sub_apply hv hvs (hy_deriv s hs))
    hint_cont.intervalIntegrable
  simp only [sub_self, Flow.map_zero_apply, sub_zero, hy₀] at hftc
  exact (eq_add_of_sub_eq hftc.symm).trans (add_comm _ _)

end GrobnerAlekseev

section JacobianLogNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Logarithmic-norm exponential bound on the flow Jacobian**: for `0 ≤ τ`, the operator norm of
the spatial derivative `fderiv ℝ (TauCeti.flowOfLipschitz v hv τ) x` is bounded by the exponential
of the integral of `(fderiv ℝ v (TauCeti.flowOfLipschitz v hv r x)).logNorm` over `0..τ`. -/
theorem norm_fderiv_flowOfLipschitz_le_exp_integral_logNorm {v : E → E} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v)
    (x : E) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖fderiv ℝ (TauCeti.flowOfLipschitz v hv τ) x‖ ≤
      Real.exp (∫ r in (0 : ℝ)..τ, (fderiv ℝ v (TauCeti.flowOfLipschitz v hv r x)).logNorm) := by
  let A : ℝ → E →L[ℝ] E := fun r ↦ fderiv ℝ v (TauCeti.flowOfLipschitz v hv r x)
  have hA_cont : Continuous A :=
    (hvs.continuous_fderiv one_ne_zero).comp
      ((TauCeti.flowOfLipschitz v hv).continuous continuous_id continuous_const)
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun w ↦ ?_
  let z : ℝ → E := fun r ↦ fderiv ℝ (TauCeti.flowOfLipschitz v hv r) x w
  have hz_deriv : ∀ r : ℝ, HasDerivAt z (A r (z r)) r := fun r ↦
    TauCeti.hasDerivAt_fderiv_flowOfLipschitz_apply hv hvs x w r
  have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun r ↦ (hz_deriv r).continuousAt
  have hAz_cont : Continuous fun r ↦ A r (z r) := hA_cont.clm_apply hz_cont
  have hz_ac : AbsolutelyContinuousOnInterval z 0 τ :=
    hz_cont.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      countable_empty (fun r _ ↦ hz_deriv r) (hAz_cont.intervalIntegrable 0 τ)
  have hbound := norm_le_mul_exp_integral_logNorm hτ hA_cont.aestronglyMeasurable
    hA_cont.norm.integrableOn_Icc hz_ac (Eventually.of_forall hz_deriv) τ (right_mem_Icc.mpr hτ)
  simpa [z, A, Flow.map_zero, fderiv_id, mul_comm ‖w‖] using hbound

/-- **Uniform logarithmic-norm exponential bound on the flow Jacobian**: if
`(fderiv ℝ v (TauCeti.flowOfLipschitz v hv r x)).logNorm ≤ M` for all `r ∈ Set.Icc 0 τ` with
`0 ≤ τ`, then `‖fderiv ℝ (TauCeti.flowOfLipschitz v hv τ) x‖ ≤ Real.exp (M * τ)`. -/
theorem norm_fderiv_flowOfLipschitz_le_exp_of_logNorm_le {v : E → E} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v)
    (x : E) {τ M : ℝ} (hτ : 0 ≤ τ)
    (hM : ∀ r ∈ Set.Icc 0 τ, (fderiv ℝ v (TauCeti.flowOfLipschitz v hv r x)).logNorm ≤ M) :
    ‖fderiv ℝ (TauCeti.flowOfLipschitz v hv τ) x‖ ≤ Real.exp (M * τ) := by
  have hA_cont : Continuous fun r : ℝ ↦ fderiv ℝ v (TauCeti.flowOfLipschitz v hv r x) :=
    (hvs.continuous_fderiv one_ne_zero).comp
      ((TauCeti.flowOfLipschitz v hv).continuous continuous_id continuous_const)
  have hint_le :
      (∫ r in (0 : ℝ)..τ, (fderiv ℝ v (TauCeti.flowOfLipschitz v hv r x)).logNorm) ≤ M * τ := by
    have h1 := intervalIntegral.integral_mono_on hτ
      ((ContinuousLinearMap.continuous_logNorm.comp hA_cont).intervalIntegrable 0 τ)
      (intervalIntegrable_const (μ := volume)) hM
    simpa [intervalIntegral.integral_const, mul_comm] using h1
  exact (norm_fderiv_flowOfLipschitz_le_exp_integral_logNorm hv hvs x hτ).trans
    (Real.exp_le_exp.mpr hint_le)

/-- **Alekseev nonlinear perturbation error bound**: if `(fderiv ℝ v z).logNorm ≤ M` everywhere on
`E`, and `y` starts at `y 0 = x₀` with continuous derivative `y'` on `[0, t]` (`0 ≤ t`), then
`‖y t - φ_t(x₀)‖ ≤ ∫ s in (0 : ℝ)..t, Real.exp (M * (t - s)) * ‖y' s - v (y s)‖`. -/
theorem norm_sub_flowOfLipschitz_le_integral_exp_logNorm {v : E → E} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v)
    {x₀ : E} {y y' : ℝ → E} {t M : ℝ} (ht : 0 ≤ t)
    (hy₀ : y 0 = x₀)
    (hy_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt y (y' s) s)
    (hy'_cont : ContinuousOn y' (Set.uIcc 0 t))
    (hM : ∀ z : E, (fderiv ℝ v z).logNorm ≤ M) :
    ‖y t - TauCeti.flowOfLipschitz v hv t x₀‖ ≤
      ∫ s in (0 : ℝ)..t, Real.exp (M * (t - s)) * ‖y' s - v (y s)‖ := by
  have hga := grobnerAlekseev_eq_add_intervalIntegral hv hvs hy₀ hy_deriv hy'_cont
  rw [sub_eq_iff_eq_add'.mpr hga]
  have hy_cont : ContinuousOn y (Set.uIcc 0 t) := fun s hs ↦
    (hy_deriv s hs).continuousAt.continuousWithinAt
  have hpair_cont : ContinuousOn (fun s : ℝ ↦ (t - s, y s)) (Set.uIcc 0 t) :=
    (continuous_const.sub continuous_id).continuousOn.prodMk hy_cont
  have hjac_cont : ContinuousOn
      (fun s : ℝ ↦ fderiv ℝ (TauCeti.flowOfLipschitz v hv (t - s)) (y s)) (Set.uIcc 0 t) :=
    (continuous_fderiv_flowOfLipschitz_uncurry hv hvs).comp_continuousOn hpair_cont
  have hres_cont : ContinuousOn (fun s : ℝ ↦ y' s - v (y s)) (Set.uIcc 0 t) :=
    hy'_cont.sub (hv.continuous.comp_continuousOn hy_cont)
  have hint_cont : ContinuousOn
      (fun s : ℝ ↦ fderiv ℝ (TauCeti.flowOfLipschitz v hv (t - s)) (y s) (y' s - v (y s)))
      (Set.uIcc 0 t) :=
    hjac_cont.clm_apply hres_cont
  have hrhs_cont : ContinuousOn
      (fun s : ℝ ↦ Real.exp (M * (t - s)) * ‖y' s - v (y s)‖) (Set.uIcc 0 t) :=
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).mul
      hres_cont.norm
  refine (intervalIntegral.norm_integral_le_integral_norm ht).trans ?_
  refine intervalIntegral.integral_mono_on ht hint_cont.norm.intervalIntegrable
    hrhs_cont.intervalIntegrable fun s hs ↦ ?_
  calc ‖fderiv ℝ (TauCeti.flowOfLipschitz v hv (t - s)) (y s) (y' s - v (y s))‖
    _ ≤ ‖fderiv ℝ (TauCeti.flowOfLipschitz v hv (t - s)) (y s)‖ * ‖y' s - v (y s)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ Real.exp (M * (t - s)) * ‖y' s - v (y s)‖ :=
        mul_le_mul_of_nonneg_right
          (norm_fderiv_flowOfLipschitz_le_exp_of_logNorm_le hv hvs (y s)
            (sub_nonneg.mpr hs.2) fun _ _ ↦ hM _)
          (norm_nonneg _)

end JacobianLogNorm

section LinearSpecialization

private lemma flowOfLipschitz_clm_eq_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (τ : ℝ) (z : E) :
    TauCeti.flowOfLipschitz A A.lipschitzWith τ z = NormedSpace.exp (τ • A) z := by
  let γ : ℝ → E := fun r ↦ NormedSpace.exp (r • A) z
  have hγ : ∀ r : ℝ, HasDerivAt γ (A (γ r)) r := fun r ↦ by
    have hd := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A r).clm_apply (hasDerivAt_const r z)
    exact hd.congr_deriv (by simp [γ, ContinuousLinearMap.mul_def])
  have heq := TauCeti.eq_flowOfLipschitz A.lipschitzWith hγ τ
  simpa [γ, NormedSpace.exp_zero] using heq.symm

/-- **Linear specialization (Duhamel's variation-of-constants formula)**: applying the
Gröbner--Alekseev formula to a continuous linear autonomous vector field `x ↦ A x` recovers
Duhamel's formula
`y t = exp (t • A) x₀ + ∫ s in (0 : ℝ)..t, exp ((t - s) • A) (y' s - A (y s))`. -/
theorem grobnerAlekseev_linear_eq_duhamel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (A : E →L[ℝ] E)
    {x₀ : E} {y y' : ℝ → E} {t : ℝ}
    (hy₀ : y 0 = x₀)
    (hy_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt y (y' s) s)
    (hy'_cont : ContinuousOn y' (Set.uIcc 0 t)) :
    y t = NormedSpace.exp (t • A) x₀ +
      ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) (y' s - A (y s)) := by
  have hga := grobnerAlekseev_eq_add_intervalIntegral A.lipschitzWith
    (A.contDiff : ContDiff ℝ 1 A) hy₀ hy_deriv hy'_cont
  have hfderiv : ∀ (τ : ℝ) (z : E),
      fderiv ℝ (TauCeti.flowOfLipschitz A A.lipschitzWith τ) z =
        NormedSpace.exp (τ • A) := fun τ z ↦ by
    have hfn : TauCeti.flowOfLipschitz A A.lipschitzWith τ = NormedSpace.exp (τ • A) :=
      funext (flowOfLipschitz_clm_eq_exp A τ)
    rw [hfn, ContinuousLinearMap.fderiv]
  rw [hga, flowOfLipschitz_clm_eq_exp]
  congr 1
  exact intervalIntegral.integral_congr fun s _ ↦ by rw [hfderiv]

end LinearSpecialization

end ODE
