/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.RetardedDelayKrasovskii.DelayHistorySemiflow
public import PaperLib.Analysis.Real.DiniDeriv

import PaperLib.Analysis.ODE.Razumikhin
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lyapunov–Krasovskii Functional Decay and Razumikhin Stability

Stability theory for constant-delay retarded functional differential equations
$x'(t) = F(x(t), x(t - \tau))$ on Banach history-segment spaces `HistorySegment τ E`:

1. **Lyapunov–Krasovskii functional stability**: exponential decay under rate-based and
   norm-coercive dissipation (`PaperLib.ODE.lyapunovKrasovskii_exponentialDecay_of_upperRightDini`,
   `PaperLib.ODE.lyapunovKrasovskii_exponentialDecay_of_rate`,
   `PaperLib.ODE.lyapunovKrasovskii_exponentialDecay`), and a complete quadratic
   Lyapunov–Krasovskii functional (`PaperLib.ODE.quadraticLKFunctional`) establishing exponential
   decay for the scalar retarded equation $x'(t) = -a x(t) + b x(t - \tau)$ whenever $|b| < a$
   (`PaperLib.ODE.scalarRetarded_quadraticLK_exponentialDecay`).
2. **Razumikhin stability**: uniform stability (`PaperLib.ODE.razumikhin_uniformStability_bound`),
   asymptotic stability (`PaperLib.ODE.razumikhin_asymptoticStability`), and sharp exponential decay
   (`PaperLib.ODE.razumikhin_exponentialDecay`).

## Main definitions

* `PaperLib.ODE.quadraticLKFunctional`: weighted quadratic Lyapunov–Krasovskii functional
  $V(\varphi) = \varphi(0)^2 + q \int_{-\tau}^0 e^{\lambda \theta} \varphi(\theta)^2\,d\theta$
  on `HistorySegment τ ℝ`.

## Main results

* `PaperLib.ODE.lyapunovKrasovskii_exponentialDecay_of_upperRightDini`,
  `PaperLib.ODE.lyapunovKrasovskii_exponentialDecay_of_rate`: rate-dissipation exponential decay
  for Lyapunov–Krasovskii functionals on Banach history-segment spaces (Dini and right-derivative
  forms).
* `PaperLib.ODE.lyapunovKrasovskii_exponentialDecay`: norm-coercive exponential decay for
  Lyapunov–Krasovskii functionals on Banach history-segment spaces.
* `PaperLib.ODE.quadraticLKFunctional_def`,
  `PaperLib.ODE.quadraticLKFunctional_historySliceOfIci`,
  `PaperLib.ODE.continuous_quadraticLKFunctional`,
  `PaperLib.ODE.continuousOn_quadraticLKFunctional_historySliceOfIci`,
  `PaperLib.ODE.quadraticLKFunctional_bounds`: unfolding, trajectory evaluation, continuity,
  and coercivity sandwich bounds for `quadraticLKFunctional`.
* `PaperLib.ODE.scalarRetarded_quadraticLK_exponentialDecay`: exponential decay for the scalar
  retarded equation $x'(t) = -a x(t) + b x(t - \tau)$ when $|b| < a$.
* `PaperLib.ODE.razumikhin_uniformStability_bound`,
  `PaperLib.ODE.razumikhin_uniformStability_bound_of_hasDerivWithinAt`: Razumikhin uniform
  stability bounds (Dini and right-derivative forms).
* `PaperLib.ODE.razumikhin_asymptoticStability`: Razumikhin asymptotic stability theorem with
  amplification factor $q > 1$.
* `PaperLib.ODE.razumikhin_exponentialDecay`,
  `PaperLib.ODE.razumikhin_exponentialDecay_of_pos_delay`: sharp Razumikhin exponential decay.

## References

* [J. H. Hubbard and B. H. West, *Differential Equations: A Dynamical Systems
  Approach*][HubbardWest-ode] (1991), Springer 5, Sec. 4.5, doi:10.1007/978-1-4612-4192-8, ISBN
  978-1-4612-8693-6.
* J. K. Hale and S. M. Verduyn Lunel, *Introduction to Functional Differential Equations* (1993),
  Applied Mathematical Sciences 99, Ch. 5, Secs. 5.2–5.4, doi:10.1007/978-1-4612-4342-7, ISBN
  978-0-387-94076-2.
* N. N. Krasovskii, *Stability of Motion: Applications of Lyapunov's Second Method to Differential
  Systems and Equations with Delay*, Stanford University Press, 1963.
* A. Halanay, *Differential Equations: Stability, Oscillations, Time Lags*, Mathematics in Science
  and Engineering **23**, Academic Press, New York–London, 1966.

## Tags

delay differential equations, lyapunov-krasovskii functional, razumikhin stability, exponential
decay
-/

public section

open Filter MeasureTheory Set Analysis.DelayKrasovskiiLienard ODE
open scoped Topology

namespace PaperLib.ODE

/-! ### 1. Lyapunov–Krasovskii Functional Stability -/

section LyapunovKrasovskii

private lemma rpow_norm_bound {a c₁ c₂ p b E_factor : ℝ}
    (ha : 0 ≤ a) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp : 0 < p) (hb : 0 ≤ b) (hE : 0 ≤ E_factor)
    (hineq : c₁ * a ^ p ≤ c₂ * b ^ p * E_factor) :
    a ≤ (c₂ / c₁) ^ (1 / p) * b * E_factor ^ (1 / p) := by
  have hdiv : a ^ p ≤ (c₂ / c₁) * b ^ p * E_factor := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc₁]
    linarith
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg ha p) hdiv (by positivity : 0 ≤ 1 / p)
  have hlhs : (a ^ p) ^ (1 / p) = a := by
    rw [← Real.rpow_mul ha, mul_one_div_cancel hp.ne', Real.rpow_one]
  have hrhs : ((c₂ / c₁) * b ^ p * E_factor) ^ (1 / p) =
      (c₂ / c₁) ^ (1 / p) * b * E_factor ^ (1 / p) := by
    rw [Real.mul_rpow (mul_nonneg (div_nonneg hc₂.le hc₁.le) (Real.rpow_nonneg hb p)) hE,
      Real.mul_rpow (div_nonneg hc₂.le hc₁.le) (Real.rpow_nonneg hb p),
      ← Real.rpow_mul hb, mul_one_div_cancel hp.ne', Real.rpow_one]
  rwa [hlhs, hrhs] at hrpow

private lemma historySliceOfIci_zero_eq {E : Type*} [TopologicalSpace E] {τ : ℝ}
    {φ : HistorySegment τ E} {x : ℝ → E} (hx : ContinuousOn x (Set.Ici (-τ)))
    (hinit : ∀ θ : Set.Icc (-τ) 0, x θ.1 = φ θ) :
    historySliceOfIci hx 0 = φ := by
  ext θ
  rw [historySliceOfIci_zero_apply]
  exact hinit θ

/-- **Lyapunov–Krasovskii exponential decay (upper right Dini rate-dissipation form)**: if `V` is a
functional on `HistorySegment τ E` satisfying `c₁ ‖x t‖^p ≤ V(x_t)` for all `t ≥ 0`,
`V φ ≤ c₂ ‖φ‖^p`, and upper right Dini dissipation `D⁺ V(x_t) ≤ -α V(x_t)` along a continuous
trajectory `x` on `[-τ, ∞)` with initial segment `φ`, then both `V(x_t)` and `‖x t‖` decay
exponentially for all `t ≥ 0`. -/
theorem lyapunovKrasovskii_exponentialDecay_of_upperRightDini
    {E : Type*} [NormedAddCommGroup E]
    {τ c₁ c₂ α p : ℝ} {V : HistorySegment τ E → ℝ} {φ : HistorySegment τ E} {x : ℝ → E}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp : 0 < p)
    (hx : ContinuousOn x (Set.Ici (-τ)))
    (hinit : ∀ θ : Set.Icc (-τ) 0, x θ.1 = φ θ)
    (hV_cont : ContinuousOn (fun t ↦ V (historySliceOfIci hx t)) (Set.Ici 0))
    (hlo : ∀ t : ℝ, 0 ≤ t → c₁ * ‖x t‖ ^ p ≤ V (historySliceOfIci hx t))
    (hhi0 : V φ ≤ c₂ * ‖φ‖ ^ p)
    (hdini : ∀ t : ℝ, 0 ≤ t →
      Real.upperRightDini (fun s ↦ V (historySliceOfIci hx s)) t ≤
        ((-α * V (historySliceOfIci hx t) : ℝ) : EReal)) :
    ∀ t : ℝ, 0 ≤ t →
      V (historySliceOfIci hx t) ≤ V φ * Real.exp (-α * t) ∧
        ‖x t‖ ≤ (c₂ / c₁) ^ (1 / p) * ‖φ‖ * Real.exp (-(α / p) * t) := by
  have hslice0 : historySliceOfIci hx 0 = φ := historySliceOfIci_zero_eq hx hinit
  have hexp := Real.le_mul_exp_of_upperRightDini_le_neg_mul hV_cont fun t ht ↦ hdini t ht
  intro t ht
  have hVt : V (historySliceOfIci hx t) ≤ V φ * Real.exp (-α * t) := by
    simpa only [hslice0, sub_zero] using hexp t ht
  refine ⟨hVt, ?_⟩
  have hchain : c₁ * ‖x t‖ ^ p ≤ c₂ * ‖φ‖ ^ p * Real.exp (-α * t) :=
    (hlo t ht).trans (hVt.trans (mul_le_mul_of_nonneg_right hhi0 (Real.exp_pos _).le))
  have hnorm := rpow_norm_bound (norm_nonneg (x t)) hc₁ hc₂ hp (norm_nonneg φ)
    (Real.exp_pos (-α * t)).le hchain
  have hexp_rpow : (Real.exp (-α * t)) ^ (1 / p) = Real.exp (-(α / p) * t) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  rwa [hexp_rpow] at hnorm

/-- **Lyapunov–Krasovskii exponential decay (rate-dissipation form)**: if `V` is a functional on
`HistorySegment τ E` satisfying `c₁ ‖x t‖^p ≤ V(x_t)` for all `t ≥ 0`, `V φ ≤ c₂ ‖φ‖^p`, and
right-derivative dissipation `d/dt⁺ V(x_t) ≤ -α V(x_t)` along a continuous trajectory `x` on
`[-τ, ∞)` with initial segment `φ`, then both `V(x_t)` and `‖x t‖` decay exponentially for all
`t ≥ 0`. -/
theorem lyapunovKrasovskii_exponentialDecay_of_rate
    {E : Type*} [NormedAddCommGroup E]
    {τ c₁ c₂ α p : ℝ} {V : HistorySegment τ E → ℝ} {φ : HistorySegment τ E} {x : ℝ → E}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp : 0 < p)
    (hx : ContinuousOn x (Set.Ici (-τ)))
    (hinit : ∀ θ : Set.Icc (-τ) 0, x θ.1 = φ θ)
    (hV_cont : ContinuousOn (fun t ↦ V (historySliceOfIci hx t)) (Set.Ici 0))
    (hlo : ∀ t : ℝ, 0 ≤ t → c₁ * ‖x t‖ ^ p ≤ V (historySliceOfIci hx t))
    (hhi0 : V φ ≤ c₂ * ‖φ‖ ^ p)
    (hdiss : ∀ t : ℝ, 0 ≤ t → ∃ d : ℝ,
      HasDerivWithinAt (fun s ↦ V (historySliceOfIci hx s)) d (Set.Ici t) t ∧
        d ≤ -α * V (historySliceOfIci hx t)) :
    ∀ t : ℝ, 0 ≤ t →
      V (historySliceOfIci hx t) ≤ V φ * Real.exp (-α * t) ∧
        ‖x t‖ ≤ (c₂ / c₁) ^ (1 / p) * ‖φ‖ * Real.exp (-(α / p) * t) := by
  refine lyapunovKrasovskii_exponentialDecay_of_upperRightDini hc₁ hc₂ hp hx hinit hV_cont
    hlo hhi0 fun t ht ↦ ?_
  obtain ⟨d, hd_deriv, hd_le⟩ := hdiss t ht
  rw [Real.upperRightDini_eq_of_hasDerivWithinAt hd_deriv]
  exact EReal.coe_le_coe_iff.mpr hd_le

/-- **Lyapunov–Krasovskii exponential decay (norm-coercive form)**: if `V : HistorySegment τ E → ℝ`
satisfies `c₁ ‖x t‖^p ≤ V(x_t) ≤ c₂ ‖x_t‖^p` and right-derivative dissipation
`d/dt⁺ V(x_t) ≤ -c₃ ‖x_t‖^p` with `c₁, c₂, c₃, p > 0`, then for every `t ≥ 0`:
`V(x_t) ≤ V φ * exp (-(c₃ / c₂) * t)` and
`‖x t‖ ≤ (c₂ / c₁) ^ (1 / p) * ‖φ‖ * exp (-(c₃ / (c₂ * p)) * t)`. -/
theorem lyapunovKrasovskii_exponentialDecay
    {E : Type*} [NormedAddCommGroup E]
    {τ c₁ c₂ c₃ p : ℝ} {V : HistorySegment τ E → ℝ} {φ : HistorySegment τ E} {x : ℝ → E}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hp : 0 < p)
    (hx : ContinuousOn x (Set.Ici (-τ)))
    (hinit : ∀ θ : Set.Icc (-τ) 0, x θ.1 = φ θ)
    (hV_cont : ContinuousOn (fun t ↦ V (historySliceOfIci hx t)) (Set.Ici 0))
    (hlo : ∀ t : ℝ, 0 ≤ t → c₁ * ‖x t‖ ^ p ≤ V (historySliceOfIci hx t))
    (hhi : ∀ t : ℝ, 0 ≤ t → V (historySliceOfIci hx t) ≤ c₂ * ‖historySliceOfIci hx t‖ ^ p)
    (hdiss : ∀ t : ℝ, 0 ≤ t → ∃ d : ℝ,
      HasDerivWithinAt (fun s ↦ V (historySliceOfIci hx s)) d (Set.Ici t) t ∧
        d ≤ -c₃ * ‖historySliceOfIci hx t‖ ^ p) :
    ∀ t : ℝ, 0 ≤ t →
      V (historySliceOfIci hx t) ≤ V φ * Real.exp (-(c₃ / c₂) * t) ∧
        ‖x t‖ ≤ (c₂ / c₁) ^ (1 / p) * ‖φ‖ * Real.exp (-(c₃ / (c₂ * p)) * t) := by
  have hslice0 : historySliceOfIci hx 0 = φ := historySliceOfIci_zero_eq hx hinit
  have hhi0 : V φ ≤ c₂ * ‖φ‖ ^ p := by
    simpa only [hslice0] using hhi 0 le_rfl
  have hdiss_rate : ∀ t : ℝ, 0 ≤ t → ∃ d : ℝ,
      HasDerivWithinAt (fun s ↦ V (historySliceOfIci hx s)) d (Set.Ici t) t ∧
        d ≤ -(c₃ / c₂) * V (historySliceOfIci hx t) := by
    intro t ht
    obtain ⟨d, hd_deriv, hd_le⟩ := hdiss t ht
    refine ⟨d, hd_deriv, hd_le.trans ?_⟩
    have hV_div : V (historySliceOfIci hx t) / c₂ ≤ ‖historySliceOfIci hx t‖ ^ p :=
      (div_le_iff₀ hc₂).mpr (by linarith [hhi t ht])
    have hmul := mul_le_mul_of_nonneg_left hV_div hc₃.le
    have heq : c₃ * (V (historySliceOfIci hx t) / c₂) =
        (c₃ / c₂) * V (historySliceOfIci hx t) := by ring
    linarith
  have hres := lyapunovKrasovskii_exponentialDecay_of_rate hc₁ hc₂ hp hx hinit hV_cont hlo
    hhi0 hdiss_rate
  intro t ht
  obtain ⟨h1, h2⟩ := hres t ht
  exact ⟨h1, by simpa only [div_div] using h2⟩

/-- Concrete quadratic Lyapunov–Krasovskii functional
`V(φ) = (φ 0)² + q * ∫ θ in (-τ)..0, exp (lam * θ) * (φ θ)²` on scalar history segments
`HistorySegment τ ℝ`. -/
noncomputable def quadraticLKFunctional {τ : ℝ} (hτ : 0 ≤ τ) (q lam : ℝ)
    (φ : HistorySegment τ ℝ) : ℝ :=
  (evalZero hτ φ) ^ 2 +
    q * ∫ θ in (-τ)..0, Real.exp (lam * θ) *
      (φ ⟨max (-τ) (min θ 0), le_max_left _ _, max_le (neg_nonpos.mpr hτ) (min_le_right θ 0)⟩) ^ 2

/-- Definitional unfolding of `PaperLib.ODE.quadraticLKFunctional`. -/
theorem quadraticLKFunctional_def {τ : ℝ} (hτ : 0 ≤ τ) (q lam : ℝ) (φ : HistorySegment τ ℝ) :
    quadraticLKFunctional hτ q lam φ =
      (evalZero hτ φ) ^ 2 +
        q * ∫ θ in (-τ)..0, Real.exp (lam * θ) *
          (φ ⟨max (-τ) (min θ 0), le_max_left _ _,
            max_le (neg_nonpos.mpr hτ) (min_le_right θ 0)⟩) ^ 2 :=
  quadraticLKFunctional.eq_1 hτ q lam φ

/-- Along a continuous trajectory `x` on `[-τ, ∞)`, the quadratic Lyapunov–Krasovskii functional
evaluates to `(x t)² + q * ∫ θ in (-τ)..0, exp (lam * θ) * (x (t + θ))²` for `t ≥ 0`. -/
theorem quadraticLKFunctional_historySliceOfIci {τ : ℝ} (hτ : 0 ≤ τ) (q lam : ℝ)
    {x : ℝ → ℝ} (hx : ContinuousOn x (Set.Ici (-τ))) {t : ℝ} (ht : 0 ≤ t) :
    quadraticLKFunctional hτ q lam (historySliceOfIci hx t) =
      (x t) ^ 2 + q * ∫ θ in (-τ)..0, Real.exp (lam * θ) * (x (t + θ)) ^ 2 := by
  rw [quadraticLKFunctional_def, evalZero_historySliceOfIci hτ hx ht]
  congr 2
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [Set.uIcc_of_le (neg_nonpos.mpr hτ)] at hθ
  rw [historySliceOfIci_apply_of_nonneg hx ht]
  simp [min_eq_left hθ.2, max_eq_right hθ.1]

/-- Sandwich coercivity bounds for `PaperLib.ODE.quadraticLKFunctional` when `0 ≤ τ`, `0 ≤ q`,
and `0 ≤ lam`: `(evalZero hτ φ)² ≤ quadraticLKFunctional hτ q lam φ ≤ (1 + q * τ) * ‖φ‖²`. -/
theorem quadraticLKFunctional_bounds {τ : ℝ} (hτ : 0 ≤ τ) {q lam : ℝ}
    (hq : 0 ≤ q) (hlam : 0 ≤ lam) (φ : HistorySegment τ ℝ) :
    (evalZero hτ φ) ^ 2 ≤ quadraticLKFunctional hτ q lam φ ∧
      quadraticLKFunctional hτ q lam φ ≤ (1 + q * τ) * ‖φ‖ ^ 2 := by
  let f : ℝ → ℝ := fun θ ↦
    Real.exp (lam * θ) *
      (φ ⟨max (-τ) (min θ 0), le_max_left _ _, max_le (neg_nonpos.mpr hτ) (min_le_right θ 0)⟩) ^ 2
  have hf_cont : Continuous f := by
    refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul ?_
    exact (φ.continuous.comp (Continuous.subtype_mk
      (continuous_const.max (continuous_id.min continuous_const)) _)).pow 2
  have hint_nonneg : 0 ≤ ∫ θ in (-τ)..0, f θ :=
    intervalIntegral.integral_nonneg (neg_nonpos.mpr hτ) fun θ _ ↦
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hint_le : ∫ θ in (-τ)..0, f θ ≤ τ * ‖φ‖ ^ 2 := by
    have hconst : ∫ _ in (-τ)..0, ‖φ‖ ^ 2 = τ * ‖φ‖ ^ 2 := by
      simp [intervalIntegral.integral_const]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (neg_nonpos.mpr hτ)
      (hf_cont.intervalIntegrable _ _) intervalIntegrable_const fun θ hθ ↦ ?_
    have hexp_le : Real.exp (lam * θ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hlam hθ.2)
    have hφ_le : (φ ⟨max (-τ) (min θ 0), le_max_left _ _,
        max_le (neg_nonpos.mpr hτ) (min_le_right θ 0)⟩) ^ 2 ≤ ‖φ‖ ^ 2 := by
      have h1 := ContinuousMap.norm_coe_le_norm φ ⟨max (-τ) (min θ 0), le_max_left _ _,
        max_le (neg_nonpos.mpr hτ) (min_le_right θ 0)⟩
      rw [Real.norm_eq_abs] at h1
      exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h1 2)
    calc f θ ≤ 1 * ‖φ‖ ^ 2 :=
          mul_le_mul hexp_le hφ_le (sq_nonneg _) zero_le_one
      _ = ‖φ‖ ^ 2 := one_mul _
  have h0_sq : (evalZero hτ φ) ^ 2 ≤ ‖φ‖ ^ 2 := by
    have h1 := norm_evalZero_le hτ φ
    rw [Real.norm_eq_abs] at h1
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h1 2)
  constructor
  · rw [quadraticLKFunctional_def]
    linarith [mul_nonneg hq hint_nonneg]
  · rw [quadraticLKFunctional_def]
    nlinarith [mul_le_mul_of_nonneg_left hint_le hq]

private lemma integral_exp_sq_change_var {τ lam t : ℝ} (x : ℝ → ℝ) :
    ∫ θ in (-τ)..0, Real.exp (lam * θ) * (x (t + θ)) ^ 2 =
      Real.exp (-lam * t) * ∫ u in (t - τ)..t, Real.exp (lam * u) * (x u) ^ 2 := by
  have hshift := intervalIntegral.integral_comp_add_left
    (fun u ↦ Real.exp (lam * u) * (x u) ^ 2) t (a := -τ) (b := 0)
  rw [add_zero, show t + -τ = t - τ by ring] at hshift
  rw [← hshift]
  have hfac : ∀ θ : ℝ, Real.exp (lam * (t + θ)) * (x (t + θ)) ^ 2 =
      Real.exp (lam * t) * (Real.exp (lam * θ) * (x (t + θ)) ^ 2) := by
    intro θ
    rw [mul_add, Real.exp_add]
    ring
  simp_rw [hfac]
  rw [intervalIntegral.integral_const_mul, ← mul_assoc, ← Real.exp_add,
    show -lam * t + lam * t = 0 by ring, Real.exp_zero, one_mul]

private lemma integral_window_eq_primitive_sub {τ : ℝ} (hτ : 0 ≤ τ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ici (-τ))) {s : ℝ} (hs : 0 ≤ s) :
    ∫ u in (s - τ)..s, g u = (∫ u in (-τ)..s, g u) - ∫ u in (-τ)..(s - τ), g u := by
  have h1 : IntervalIntegrable g volume (-τ) (s - τ) :=
    (hg.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (by linarith)
  have h2 : IntervalIntegrable g volume (s - τ) s :=
    (hg.mono (Icc_subset_Ici_self.trans
      (Ici_subset_Ici.mpr (by linarith)))).intervalIntegrable_of_Icc (by linarith)
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  linarith

/-- Continuity of `PaperLib.ODE.quadraticLKFunctional` on the Banach history-segment space
`HistorySegment τ ℝ`. -/
@[fun_prop]
theorem continuous_quadraticLKFunctional {τ : ℝ} (hτ : 0 ≤ τ) (q lam : ℝ) :
    Continuous (quadraticLKFunctional hτ q lam) := by
  rw [Metric.continuous_iff]
  intro φ ε hε
  let clamp : ℝ → Set.Icc (-τ) 0 := fun θ ↦
    ⟨max (-τ) (min θ 0), le_max_left _ _, max_le (neg_nonpos.mpr hτ) (min_le_right θ 0)⟩
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _
  let M : ℝ := max 1 (Real.exp (-lam * τ))
  have hM_pos : 0 < M := lt_max_of_lt_left zero_lt_one
  let C : ℝ := (1 + |q| * τ * M) * (2 * ‖φ‖ + 1)
  have hC_pos : 0 < C := by positivity
  refine ⟨min 1 (ε / (2 * C)), lt_min zero_lt_one (by positivity), fun ψ hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  have hψφ_lt_1 : ‖ψ - φ‖ < 1 := hdist.trans_le (min_le_left _ _)
  have hψφ_lt_eps : ‖ψ - φ‖ < ε / (2 * C) := hdist.trans_le (min_le_right _ _)
  have hsum_norm : ‖ψ‖ + ‖φ‖ ≤ 2 * ‖φ‖ + 1 := by
    have htri : ‖ψ‖ ≤ ‖ψ - φ‖ + ‖φ‖ := by
      simpa only [sub_add_cancel] using norm_add_le (ψ - φ) φ
    linarith
  have h0 : |(evalZero hτ ψ) ^ 2 - (evalZero hτ φ) ^ 2| ≤ (2 * ‖φ‖ + 1) * ‖ψ - φ‖ := by
    rw [sq_sub_sq, abs_mul]
    have h1 : |evalZero hτ ψ + evalZero hτ φ| ≤ 2 * ‖φ‖ + 1 := by
      calc |evalZero hτ ψ + evalZero hτ φ|
          ≤ |evalZero hτ ψ| + |evalZero hτ φ| := abs_add_le _ _
        _ ≤ ‖ψ‖ + ‖φ‖ := add_le_add (norm_evalZero_le hτ ψ) (norm_evalZero_le hτ φ)
        _ ≤ 2 * ‖φ‖ + 1 := hsum_norm
    have h2 : |evalZero hτ ψ - evalZero hτ φ| ≤ ‖ψ - φ‖ := by
      simpa only [evalZero_apply, ContinuousMap.sub_apply, Real.norm_eq_abs] using
        ContinuousMap.norm_coe_le_norm (ψ - φ) ⟨0, neg_nonpos.mpr hτ, le_rfl⟩
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have hintegrand : ∀ χ : HistorySegment τ ℝ,
      IntervalIntegrable (fun θ ↦ Real.exp (lam * θ) * (χ (clamp θ)) ^ 2) volume (-τ) 0 := by
    intro χ
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((χ.continuous.comp hclamp_cont).pow 2)).intervalIntegrable _ _
  have hint :
      |(∫ θ in (-τ)..0, Real.exp (lam * θ) * (ψ (clamp θ)) ^ 2) -
        ∫ θ in (-τ)..0, Real.exp (lam * θ) * (φ (clamp θ)) ^ 2| ≤
        τ * M * (2 * ‖φ‖ + 1) * ‖ψ - φ‖ := by
    rw [← intervalIntegral.integral_sub (hintegrand ψ) (hintegrand φ)]
    have hpt : ∀ θ ∈ Set.uIoc (-τ) 0,
        ‖Real.exp (lam * θ) * (ψ (clamp θ)) ^ 2 - Real.exp (lam * θ) * (φ (clamp θ)) ^ 2‖ ≤
          M * (2 * ‖φ‖ + 1) * ‖ψ - φ‖ := by
      intro θ hθ
      rw [Set.uIoc_of_le (neg_nonpos.mpr hτ)] at hθ
      have hθ_icc : θ ∈ Set.Icc (-τ) 0 := Set.Ioc_subset_Icc_self hθ
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp (lam * θ) ≤ M := by
        rcases le_or_gt 0 lam with hlam | hlam
        · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hlam hθ_icc.2)).trans
            (le_max_left _ _)
        · exact (Real.exp_le_exp.mpr (by nlinarith [hθ_icc.1, hlam])).trans (le_max_right _ _)
      have hsq_le : |(ψ (clamp θ)) ^ 2 - (φ (clamp θ)) ^ 2| ≤ (2 * ‖φ‖ + 1) * ‖ψ - φ‖ := by
        rw [sq_sub_sq, abs_mul]
        have h1 : |ψ (clamp θ) + φ (clamp θ)| ≤ 2 * ‖φ‖ + 1 := by
          calc |ψ (clamp θ) + φ (clamp θ)|
              ≤ |ψ (clamp θ)| + |φ (clamp θ)| := abs_add_le _ _
            _ ≤ ‖ψ‖ + ‖φ‖ := add_le_add
                (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm ψ (clamp θ))
                (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm φ (clamp θ))
            _ ≤ 2 * ‖φ‖ + 1 := hsum_norm
        have h2 : |ψ (clamp θ) - φ (clamp θ)| ≤ ‖ψ - φ‖ := by
          simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using
            ContinuousMap.norm_coe_le_norm (ψ - φ) (clamp θ)
        exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      calc Real.exp (lam * θ) * |(ψ (clamp θ)) ^ 2 - (φ (clamp θ)) ^ 2|
          ≤ M * ((2 * ‖φ‖ + 1) * ‖ψ - φ‖) :=
            mul_le_mul hexp_le hsq_le (abs_nonneg _) hM_pos.le
        _ = M * (2 * ‖φ‖ + 1) * ‖ψ - φ‖ := by ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (neg_nonpos.mpr hτ)), zero_sub,
      neg_neg] at hnorm
    linarith [show M * (2 * ‖φ‖ + 1) * ‖ψ - φ‖ * τ = τ * M * (2 * ‖φ‖ + 1) * ‖ψ - φ‖ by ring]
  have hV_diff : |quadraticLKFunctional hτ q lam ψ - quadraticLKFunctional hτ q lam φ| ≤
      C * ‖ψ - φ‖ := by
    rw [quadraticLKFunctional_def, quadraticLKFunctional_def]
    calc |((evalZero hτ ψ) ^ 2 + q * ∫ θ in (-τ)..0, Real.exp (lam * θ) * (ψ (clamp θ)) ^ 2) -
          ((evalZero hτ φ) ^ 2 + q * ∫ θ in (-τ)..0, Real.exp (lam * θ) * (φ (clamp θ)) ^ 2)|
        = |((evalZero hτ ψ) ^ 2 - (evalZero hτ φ) ^ 2) +
            q * ((∫ θ in (-τ)..0, Real.exp (lam * θ) * (ψ (clamp θ)) ^ 2) -
              ∫ θ in (-τ)..0, Real.exp (lam * θ) * (φ (clamp θ)) ^ 2)| := by ring_nf
      _ ≤ |(evalZero hτ ψ) ^ 2 - (evalZero hτ φ) ^ 2| +
            |q| * |(∫ θ in (-τ)..0, Real.exp (lam * θ) * (ψ (clamp θ)) ^ 2) -
              ∫ θ in (-τ)..0, Real.exp (lam * θ) * (φ (clamp θ)) ^ 2| :=
          (abs_add_le _ _).trans (by rw [abs_mul])
      _ ≤ (2 * ‖φ‖ + 1) * ‖ψ - φ‖ + |q| * (τ * M * (2 * ‖φ‖ + 1) * ‖ψ - φ‖) :=
          add_le_add h0 (mul_le_mul_of_nonneg_left hint (abs_nonneg q))
      _ = C * ‖ψ - φ‖ := by dsimp [C]; ring
  have hC_lt : C * ‖ψ - φ‖ < ε / 2 := by
    have hmul := mul_lt_mul_of_pos_left hψφ_lt_eps hC_pos
    have hsimp : C * (ε / (2 * C)) = ε / 2 := by field_simp
    linarith
  rw [Real.norm_eq_abs]
  linarith

/-- Continuity of `t ↦ quadraticLKFunctional hτ q lam (historySliceOfIci hx t)` on `[0, ∞)`
for any curve `x` continuous on `[-τ, ∞)`. -/
theorem continuousOn_quadraticLKFunctional_historySliceOfIci {τ : ℝ} (hτ : 0 ≤ τ) (q lam : ℝ)
    {x : ℝ → ℝ} (hx : ContinuousOn x (Set.Ici (-τ))) :
    ContinuousOn (fun t ↦ quadraticLKFunctional hτ q lam (historySliceOfIci hx t)) (Set.Ici 0) :=
  (continuous_quadraticLKFunctional hτ q lam).comp_continuousOn (continuousOn_historySliceOfIci hx)

private lemma hasDerivWithinAt_weighted_window_integral {τ lam : ℝ} (hτ : 0 ≤ τ)
    {x : ℝ → ℝ} (hx : ContinuousOn x (Set.Ici (-τ))) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ Real.exp (-lam * s) * ∫ u in (s - τ)..s, Real.exp (lam * u) * (x u) ^ 2)
      (-lam * (Real.exp (-lam * t) * ∫ u in (t - τ)..t, Real.exp (lam * u) * (x u) ^ 2) +
        ((x t) ^ 2 - Real.exp (-lam * τ) * (x (t - τ)) ^ 2))
      (Set.Ici t) t := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (lam * u) * (x u) ^ 2
  have hg_cont : ContinuousOn g (Set.Ici (-τ)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul (hx.pow 2)
  let G : ℝ → ℝ := fun r ↦ ∫ u in (-τ)..r, g u
  have hG_deriv : ∀ r ≥ -τ, HasDerivWithinAt G (g r) (Set.Ici r) r := by
    intro r hr
    have hint_r : IntervalIntegrable g volume (-τ) r :=
      (hg_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hr
    have hmeas : StronglyMeasurableAtFilter g (𝓝[Set.Ioi r] r) volume := by
      have hg_sub : ContinuousOn g (Set.Ioi r) :=
        hg_cont.mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr hr))
      exact hg_sub.stronglyMeasurableAtFilter_nhdsWithin isOpen_Ioi.measurableSet r
    have hcont_at : ContinuousWithinAt g (Set.Ioi r) r :=
      (hg_cont r hr).mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr hr))
    exact intervalIntegral.integral_hasDerivWithinAt_right hint_r hmeas hcont_at
  have hG_t : HasDerivWithinAt G (g t) (Set.Ici t) t := hG_deriv t (by linarith)
  have hG_del : HasDerivWithinAt (fun s ↦ G (s - τ)) (g (t - τ)) (Set.Ici t) t := by
    have hlin : HasDerivWithinAt (fun s : ℝ ↦ s - τ) 1 (Set.Ici t) t :=
      ((hasDerivAt_id t).sub_const τ).hasDerivWithinAt
    have hmaps : Set.MapsTo (fun s : ℝ ↦ s - τ) (Set.Ici t) (Set.Ici (t - τ)) := by
      intro s hs
      simp only [Set.mem_Ici] at hs ⊢
      linarith
    simpa only [Function.comp_def, one_smul] using
      (hG_deriv (t - τ) (by linarith)).scomp t hlin hmaps
  have hI_deriv : HasDerivWithinAt (fun s ↦ ∫ u in (s - τ)..s, g u)
      (g t - g (t - τ)) (Set.Ici t) t :=
    (hG_t.sub hG_del).congr
      (fun s hs ↦ integral_window_eq_primitive_sub hτ hg_cont (ht.trans hs))
      (integral_window_eq_primitive_sub hτ hg_cont ht)
  have hexp_deriv : HasDerivWithinAt (fun s ↦ Real.exp (-lam * s))
      (-lam * Real.exp (-lam * t)) (Set.Ici t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) t := by
      simpa using (hasDerivAt_id t).const_mul (-lam)
    simpa [mul_comm] using h1.exp.hasDerivWithinAt (s := Set.Ici t)
  refine (hexp_deriv.mul hI_deriv).congr_deriv ?_
  dsimp [g]
  have hcancel1 : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by
    rw [← Real.exp_add, show -lam * t + lam * t = 0 by ring, Real.exp_zero]
  have hcancel2 : Real.exp (-lam * t) * Real.exp (lam * (t - τ)) = Real.exp (-lam * τ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc -lam * Real.exp (-lam * t) * (∫ u in (t - τ)..t, Real.exp (lam * u) * (x u) ^ 2) +
        Real.exp (-lam * t) * (Real.exp (lam * t) * (x t) ^ 2 -
          Real.exp (lam * (t - τ)) * (x (t - τ)) ^ 2)
      = -lam * (Real.exp (-lam * t) * ∫ u in (t - τ)..t, Real.exp (lam * u) * (x u) ^ 2) +
        ((Real.exp (-lam * t) * Real.exp (lam * t)) * (x t) ^ 2 -
          (Real.exp (-lam * t) * Real.exp (lam * (t - τ))) * (x (t - τ)) ^ 2) := by ring
    _ = -lam * (Real.exp (-lam * t) * ∫ u in (t - τ)..t, Real.exp (lam * u) * (x u) ^ 2) +
        ((x t) ^ 2 - Real.exp (-lam * τ) * (x (t - τ)) ^ 2) := by rw [hcancel1, hcancel2, one_mul]

/-- **Concrete quadratic Lyapunov–Krasovskii exponential decay theorem** for the scalar retarded
DDE `x'(t) = -a * x t + b * x (t - τ)` under the delay-independent stability condition `|b| < a`:
with `q = a`, `lam = Real.log (2 * a / (a + |b|)) / (τ + 1) > 0`, and
`α = min (a - |b|) lam > 0`, the functional `quadraticLKFunctional hτ a lam` satisfies sandwich
bounds, right-derivative dissipation `≤ -α * V(x_t)`, and exponential decay for every solution `x`
and every `t ≥ 0`. -/
theorem scalarRetarded_quadraticLK_exponentialDecay
    {a b τ : ℝ} {φ : HistorySegment τ ℝ} {x : ℝ → ℝ}
    (hτ : 0 ≤ τ) (hba : |b| < a)
    (hx : IsRetardedDelaySolution (fun y z ↦ -a * y + b * z) τ φ x) :
    let lam : ℝ := Real.log (2 * a / (a + |b|)) / (τ + 1)
    let α : ℝ := min (a - |b|) lam
    let V : HistorySegment τ ℝ → ℝ := quadraticLKFunctional hτ a lam
    0 < lam ∧ 0 < α ∧
      ∀ t : ℝ, 0 ≤ t →
        V (historySliceOfIci hx.continuousOn t) ≤ V φ * Real.exp (-α * t) ∧
          |x t| ≤ (1 + a * τ) ^ ((1 : ℝ) / 2) * ‖φ‖ * Real.exp (-(α / 2) * t) := by
  intro lam α V
  -- Step 1: Establish positivity of parameters and the exponential delay-weight lower bound.
  have ha_pos : 0 < a := (abs_nonneg b).trans_lt hba
  have hab_pos : 0 < a + |b| := by linarith [abs_nonneg b]
  have hratio_gt : 1 < 2 * a / (a + |b|) := by
    rw [one_lt_div hab_pos]
    linarith
  have hlog_pos : 0 < Real.log (2 * a / (a + |b|)) := Real.log_pos hratio_gt
  have hlam_pos : 0 < lam := div_pos hlog_pos (by linarith)
  have hα_pos : 0 < α := lt_min (sub_pos.mpr hba) hlam_pos
  have hexp_ge : (a + |b|) / (2 * a) ≤ Real.exp (-lam * τ) := by
    have hlam_τ : lam * τ ≤ Real.log (2 * a / (a + |b|)) := by
      dsimp [lam]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < τ + 1)]
      nlinarith
    have hneg : -Real.log (2 * a / (a + |b|)) ≤ -lam * τ := by linarith
    calc (a + |b|) / (2 * a)
        = (2 * a / (a + |b|))⁻¹ := by field_simp
      _ = Real.exp (-Real.log (2 * a / (a + |b|))) := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ ≤ Real.exp (-lam * τ) := Real.exp_le_exp.mpr hneg
  have ha_exp_ge : |b| ≤ a * Real.exp (-lam * τ) := by
    have h1 : (a + |b|) / 2 ≤ a * Real.exp (-lam * τ) := by
      have hmul := mul_le_mul_of_nonneg_left hexp_ge ha_pos.le
      have hsimp : a * ((a + |b|) / (2 * a)) = (a + |b|) / 2 := by field_simp
      linarith
    linarith
  -- Step 2: Evaluate `V` along `x` and compute its continuity and right derivative.
  have hV_eq : ∀ s : ℝ, 0 ≤ s →
      V (historySliceOfIci hx.continuousOn s) =
        (x s) ^ 2 + a * (Real.exp (-lam * s) *
          ∫ u in (s - τ)..s, Real.exp (lam * u) * (x u) ^ 2) := by
    intro s hs
    dsimp [V]
    rw [quadraticLKFunctional_historySliceOfIci hτ a lam hx.continuousOn hs,
      integral_exp_sq_change_var]
  have hderiv : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s ↦ V (historySliceOfIci hx.continuousOn s))
        (2 * x t * (-a * x t + b * x (t - τ)) +
          a * (-lam * (Real.exp (-lam * t) * ∫ u in (t - τ)..t, Real.exp (lam * u) * (x u) ^ 2) +
            ((x t) ^ 2 - Real.exp (-lam * τ) * (x (t - τ)) ^ 2)))
        (Set.Ici t) t := by
    intro t ht
    have hxt : HasDerivWithinAt x (-a * x t + b * x (t - τ)) (Set.Ici t) t :=
      (hx.hasDerivWithinAt ht).mono (Ici_subset_Ici.mpr ht)
    have hsq : HasDerivWithinAt (fun s ↦ (x s) ^ 2)
        (2 * x t * (-a * x t + b * x (t - τ))) (Set.Ici t) t := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hxt.fun_pow 2
    have hint := (hasDerivWithinAt_weighted_window_integral (lam := lam) hτ
      hx.continuousOn ht).const_mul a
    exact (hsq.add hint).congr (fun s hs ↦ hV_eq s (ht.trans hs)) (hV_eq t ht)
  have hV_cont : ContinuousOn (fun t ↦ V (historySliceOfIci hx.continuousOn t)) (Set.Ici 0) :=
    continuousOn_quadraticLKFunctional_historySliceOfIci hτ a lam hx.continuousOn
  -- Step 3: Verify sandwich bounds and right-derivative dissipation `d ≤ -α * V(x_t)`.
  have hlo : ∀ t : ℝ, 0 ≤ t → 1 * ‖x t‖ ^ (2 : ℝ) ≤ V (historySliceOfIci hx.continuousOn t) := by
    intro t ht
    have h1 := (quadraticLKFunctional_bounds hτ ha_pos.le hlam_pos.le
      (historySliceOfIci hx.continuousOn t)).1
    rw [evalZero_historySliceOfIci hτ hx.continuousOn ht] at h1
    simpa [Real.norm_eq_abs] using h1
  have hhi0 : V φ ≤ (1 + a * τ) * ‖φ‖ ^ (2 : ℝ) := by
    have h2 := (quadraticLKFunctional_bounds hτ ha_pos.le hlam_pos.le φ).2
    simpa using h2
  have hdiss : ∀ t : ℝ, 0 ≤ t → ∃ d : ℝ,
      HasDerivWithinAt (fun s ↦ V (historySliceOfIci hx.continuousOn s)) d (Set.Ici t) t ∧
        d ≤ -α * V (historySliceOfIci hx.continuousOn t) := by
    intro t ht
    refine ⟨_, hderiv t ht, ?_⟩
    rw [hV_eq t ht]
    set I : ℝ := Real.exp (-lam * t) * ∫ u in (t - τ)..t, Real.exp (lam * u) * (x u) ^ 2
    have hI_nonneg : 0 ≤ I := by
      refine mul_nonneg (Real.exp_pos _).le ?_
      exact intervalIntegral.integral_nonneg (by linarith) fun u _ ↦
        mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have hcross : 2 * b * x t * x (t - τ) ≤ |b| * (x t) ^ 2 + |b| * (x (t - τ)) ^ 2 := by
      have h1 : 2 * b * x t * x (t - τ) ≤ 2 * |b| * |x t| * |x (t - τ)| := by
        calc 2 * b * x t * x (t - τ)
            ≤ |2 * b * x t * x (t - τ)| := le_abs_self _
          _ = 2 * |b| * |x t| * |x (t - τ)| := by
              simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h2 : 0 ≤ |b| * (|x t| - |x (t - τ)|) ^ 2 :=
        mul_nonneg (abs_nonneg b) (sq_nonneg _)
      nlinarith [sq_abs (x t), sq_abs (x (t - τ))]
    have hα_le_diff : α ≤ a - |b| := min_le_left _ _
    have hα_le_lam : α ≤ lam := min_le_right _ _
    nlinarith [sq_nonneg (x t), sq_nonneg (x (t - τ)), mul_nonneg ha_pos.le hI_nonneg]
  -- Step 4: Conclude exponential decay from `lyapunovKrasovskii_exponentialDecay_of_rate`.
  have hdec := lyapunovKrasovskii_exponentialDecay_of_rate zero_lt_one (by positivity)
    (by norm_num : (0 : ℝ) < 2) hx.continuousOn hx.eqOn_history hV_cont hlo hhi0 hdiss
  refine ⟨hlam_pos, hα_pos, fun t ht ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hdec t ht
  exact ⟨h1, by simpa [Real.norm_eq_abs, div_one] using h2⟩

end LyapunovKrasovskii

/-! ### 2. Razumikhin Stability Theorems -/

section Razumikhin

private lemma delayWindowSup_eq_sSup_subtype {τ : ℝ} (f : ℝ → ℝ) (t : ℝ) :
    delayWindowSup f τ t =
      sSup ((fun θ : Set.Icc (-τ) 0 ↦ f (t + θ.1)) '' Set.univ) := by
  rw [delayWindowSup_def]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_univ, true_and, Subtype.exists, exists_prop]

/-- **Razumikhin uniform stability theorem**: given a continuous coercive Lyapunov function
`v : E → ℝ` with `c₁ ‖y‖^p ≤ v y ≤ c₂ ‖y‖^p`, a continuous trajectory `x` on `[-τ, ∞)` with
initial history `φ : HistorySegment τ E`, and the Razumikhin strict-dissipation condition
`D⁺(v ∘ x)(t) < 0` whenever `t ≥ 0`, `0 < v (x t)`, and `v (x t) = sup_{θ ∈ [-τ, 0]} v (x (t + θ))`,
one has `v (x t) ≤ sup_{θ ∈ [-τ, 0]} v (φ θ)` and `‖x t‖ ≤ (c₂ / c₁)^(1/p) * ‖φ‖` for all `t ≥ 0`.
-/
theorem razumikhin_uniformStability_bound
    {E : Type*} [NormedAddCommGroup E]
    {v : E → ℝ} {τ c₁ c₂ p : ℝ} {φ : HistorySegment τ E} {x : ℝ → E}
    (hτ : 0 ≤ τ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp : 0 < p)
    (hv : Continuous v)
    (hlo : ∀ y : E, c₁ * ‖y‖ ^ p ≤ v y)
    (hhi : ∀ y : E, v y ≤ c₂ * ‖y‖ ^ p)
    (hx : ContinuousOn x (Set.Ici (-τ)))
    (hinit : ∀ θ : Set.Icc (-τ) 0, x θ.1 = φ θ)
    (hraz : ∀ t : ℝ, 0 ≤ t → 0 < v (x t) →
      v (x t) = sSup ((fun θ : Set.Icc (-τ) 0 ↦ v (x (t + θ.1))) '' Set.univ) →
        Real.upperRightDini (fun s ↦ v (x s)) t < 0) :
    ∀ t : ℝ, 0 ≤ t →
      v (x t) ≤ sSup ((fun θ : Set.Icc (-τ) 0 ↦ v (φ θ)) '' Set.univ) ∧
        ‖x t‖ ≤ (c₂ / c₁) ^ (1 / p) * ‖φ‖ := by
  have hcont : ContinuousOn (fun s ↦ v (x s)) (Set.Ici (-τ)) := hv.comp_continuousOn hx
  have hnonneg : ∀ t : ℝ, -τ ≤ t → 0 ≤ v (x t) := fun t _ ↦
    (mul_nonneg hc₁.le (Real.rpow_nonneg (norm_nonneg _) p)).trans (hlo (x t))
  have hanti : AntitoneOn (delayWindowSup (fun s ↦ v (x s)) τ) (Set.Ici 0) := by
    refine antitoneOn_delayWindowSup_of_razumikhin hτ hcont hnonneg fun t ht hpos heq ↦ ?_
    rw [delayWindowSup_eq_sSup_subtype] at heq
    exact hraz t ht hpos heq
  have hsup0 : delayWindowSup (fun s ↦ v (x s)) τ 0 =
      sSup ((fun θ : Set.Icc (-τ) 0 ↦ v (φ θ)) '' Set.univ) := by
    rw [delayWindowSup_eq_sSup_subtype]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_univ, true_and, zero_add]
    exact exists_congr fun θ ↦ by rw [hinit θ]
  have hsup_le : sSup ((fun θ : Set.Icc (-τ) 0 ↦ v (φ θ)) '' Set.univ) ≤ c₂ * ‖φ‖ ^ p := by
    have hne : ((fun θ : Set.Icc (-τ) 0 ↦ v (φ θ)) '' Set.univ).Nonempty :=
      ⟨v (evalZero hτ φ), ⟨0, neg_nonpos.mpr hτ, le_rfl⟩, trivial, rfl⟩
    refine csSup_le hne ?_
    rintro _ ⟨θ, -, rfl⟩
    exact (hhi (φ θ)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (ContinuousMap.norm_coe_le_norm φ θ) hp.le) hc₂.le)
  intro t ht
  have hself : v (x t) ≤ delayWindowSup (fun s ↦ v (x s)) τ t :=
    self_le_delayWindowSup hτ (hcont.mono fun s hs ↦ mem_Ici.mpr (by linarith [ht, hs.1]))
  have hdec : delayWindowSup (fun s ↦ v (x s)) τ t ≤
      delayWindowSup (fun s ↦ v (x s)) τ 0 := hanti self_mem_Ici ht ht
  have hv_le : v (x t) ≤ sSup ((fun θ : Set.Icc (-τ) 0 ↦ v (φ θ)) '' Set.univ) :=
    hself.trans (hsup0 ▸ hdec)
  refine ⟨hv_le, ?_⟩
  have hchain : c₁ * ‖x t‖ ^ p ≤ c₂ * ‖φ‖ ^ p * 1 := by
    rw [mul_one]
    exact (hlo (x t)).trans (hv_le.trans hsup_le)
  simpa using rpow_norm_bound (norm_nonneg (x t)) hc₁ hc₂ hp (norm_nonneg φ) zero_le_one hchain

/-- Right-derivative specialization of `PaperLib.ODE.razumikhin_uniformStability_bound`. -/
theorem razumikhin_uniformStability_bound_of_hasDerivWithinAt
    {E : Type*} [NormedAddCommGroup E]
    {v : E → ℝ} {τ c₁ c₂ p : ℝ} {φ : HistorySegment τ E} {x : ℝ → E}
    (hτ : 0 ≤ τ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp : 0 < p)
    (hv : Continuous v)
    (hlo : ∀ y : E, c₁ * ‖y‖ ^ p ≤ v y)
    (hhi : ∀ y : E, v y ≤ c₂ * ‖y‖ ^ p)
    (hx : ContinuousOn x (Set.Ici (-τ)))
    (hinit : ∀ θ : Set.Icc (-τ) 0, x θ.1 = φ θ)
    (hraz : ∀ t : ℝ, 0 ≤ t → 0 < v (x t) →
      v (x t) = sSup ((fun θ : Set.Icc (-τ) 0 ↦ v (x (t + θ.1))) '' Set.univ) →
        ∃ d < 0, HasDerivWithinAt (fun s ↦ v (x s)) d (Set.Ici t) t) :
    ∀ t : ℝ, 0 ≤ t →
      v (x t) ≤ sSup ((fun θ : Set.Icc (-τ) 0 ↦ v (φ θ)) '' Set.univ) ∧
        ‖x t‖ ≤ (c₂ / c₁) ^ (1 / p) * ‖φ‖ := by
  refine razumikhin_uniformStability_bound hτ hc₁ hc₂ hp hv hlo hhi hx hinit fun t ht hpos heq ↦ ?_
  obtain ⟨d, hd_neg, hd_deriv⟩ := hraz t ht hpos heq
  rw [Real.upperRightDini_eq_of_hasDerivWithinAt hd_deriv]
  exact EReal.coe_neg'.mpr hd_neg

/-- **Razumikhin asymptotic stability theorem**: under the multiplicative Razumikhin condition
with amplification factor `q > 1` and continuous strictly positive dissipation function `w` on
`(0, ∞)`, both `v (x t)` and `x t` converge to `0` as `t → ∞`. -/
theorem razumikhin_asymptoticStability
    {E : Type*} [NormedAddCommGroup E]
    {v : E → ℝ} {w : ℝ → ℝ} {τ c₁ p q : ℝ} {x : ℝ → E}
    (hτ : 0 ≤ τ) (hc₁ : 0 < c₁) (hp : 0 < p) (hq : 1 < q)
    (hv : Continuous v)
    (hlo : ∀ y : E, c₁ * ‖y‖ ^ p ≤ v y)
    (hx : ContinuousOn x (Set.Ici (-τ)))
    (hw_cont : ContinuousOn w (Set.Ioi 0))
    (hw_pos : ∀ r : ℝ, 0 < r → 0 < w r)
    (hraz : ∀ t : ℝ, 0 ≤ t → 0 < v (x t) →
      (∀ θ : Set.Icc (-τ) 0, v (x (t + θ.1)) ≤ q * v (x t)) →
        Real.upperRightDini (fun s ↦ v (x s)) t ≤ ((-w (v (x t)) : ℝ) : EReal)) :
    Tendsto (fun t ↦ v (x t)) atTop (𝓝 0) ∧ Tendsto x atTop (𝓝 0) := by
  have hcont : ContinuousOn (fun s ↦ v (x s)) (Set.Ici (-τ)) := hv.comp_continuousOn hx
  have hnonneg : ∀ t : ℝ, -τ ≤ t → 0 ≤ v (x t) := fun t _ ↦
    (mul_nonneg hc₁.le (Real.rpow_nonneg (norm_nonneg _) p)).trans (hlo (x t))
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hκ : q⁻¹ ∈ Set.Ico (0 : ℝ) 1 := ⟨inv_nonneg.mpr hq_pos.le, inv_lt_one_of_one_lt₀ hq⟩
  have hv_tend : Tendsto (fun t ↦ v (x t)) atTop (𝓝 0) := by
    refine tendsto_zero_of_razumikhin_mul hτ hκ hcont hnonneg hw_cont hw_pos
      fun t ht hpos hsup ↦ hraz t ht hpos fun θ ↦ ?_
    have hct : ContinuousOn (fun s ↦ v (x s)) (Set.Icc (t - τ) t) :=
      hcont.mono fun s hs ↦ mem_Ici.mpr (by linarith [ht, hs.1])
    have hle : v (x (t + θ.1)) ≤ delayWindowSup (fun s ↦ v (x s)) τ t :=
      le_delayWindowSup hct θ.2
    have hmul := mul_le_mul_of_nonneg_left hsup hq_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hq_pos.ne', one_mul] at hmul
    exact hle.trans hmul
  refine ⟨hv_tend, ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hupper : Tendsto (fun t ↦ (v (x t) / c₁) ^ (1 / p)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun t ↦ v (x t) / c₁) atTop (𝓝 0) := by
      simpa using hv_tend.div_const c₁
    have hcont_rpow : Continuous (fun r : ℝ ↦ r ^ (1 / p)) :=
      Real.continuous_rpow_const (by positivity)
    have h0 : ((0 : ℝ) ^ (1 / p)) = 0 := Real.zero_rpow (by positivity)
    have hcomp : Tendsto (fun t ↦ (v (x t) / c₁) ^ (1 / p)) atTop (𝓝 ((0 : ℝ) ^ (1 / p))) :=
      (hcont_rpow.tendsto 0).comp hdiv
    rwa [h0] at hcomp
  refine squeeze_zero (fun t ↦ norm_nonneg (x t)) (fun t ↦ ?_) hupper
  have h1 : ‖x t‖ ^ p ≤ v (x t) / c₁ := (le_div_iff₀ hc₁).mpr (by linarith [hlo (x t)])
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg (x t)) p) h1
    (by positivity : 0 ≤ 1 / p)
  rwa [← Real.rpow_mul (norm_nonneg (x t)), mul_one_div_cancel hp.ne', Real.rpow_one] at h2

/-- **Razumikhin exponential decay theorem**: if `q > 1`, `α > 0`, and `D⁺(v ∘ x)(t) ≤ -α v (x t)`
whenever `t ≥ 0` and `∀ θ ∈ [-τ, 0], v (x (t + θ)) ≤ q * v (x t)`, then for every decay rate
`μ > 0` satisfying `μ ≤ α` and `μ * τ ≤ Real.log q` (equivalently `0 < μ ≤ min α (Real.log q / τ)`
when `τ > 0`, and `0 < μ ≤ α` when `τ = 0`), one has
`v (x t) ≤ sSup ((fun θ ↦ v (φ θ)) '' Set.univ) * Real.exp (-μ * t)` for all `t ≥ 0`. -/
theorem razumikhin_exponentialDecay
    {E : Type*} [TopologicalSpace E]
    {v : E → ℝ} {τ q α μ : ℝ} {φ : HistorySegment τ E} {x : ℝ → E}
    (hτ : 0 ≤ τ) (hq : 1 < q) (hμ_pos : 0 < μ) (hμ_α : μ ≤ α) (hμ_τ : μ * τ ≤ Real.log q)
    (hv : Continuous v) (hv_nonneg : ∀ y : E, 0 ≤ v y)
    (hx : ContinuousOn x (Set.Ici (-τ)))
    (hinit : ∀ θ : Set.Icc (-τ) 0, x θ.1 = φ θ)
    (hraz : ∀ t : ℝ, 0 ≤ t →
      (∀ θ : Set.Icc (-τ) 0, v (x (t + θ.1)) ≤ q * v (x t)) →
        Real.upperRightDini (fun s ↦ v (x s)) t ≤ ((-α * v (x t) : ℝ) : EReal)) :
    ∀ t : ℝ, 0 ≤ t →
      v (x t) ≤ sSup ((fun θ : Set.Icc (-τ) 0 ↦ v (φ θ)) '' Set.univ) * Real.exp (-μ * t) := by
  -- Step 1: Bound the initial supremum `M ≥ 0`.
  let u : ℝ → ℝ := fun s ↦ v (x s)
  let M : ℝ := sSup ((fun θ : Set.Icc (-τ) 0 ↦ v (φ θ)) '' Set.univ)
  have hu_cont : ContinuousOn u (Set.Ici (-τ)) := hv.comp_continuousOn hx
  have hbdd_φ : BddAbove ((fun θ : Set.Icc (-τ) 0 ↦ v (φ θ)) '' Set.univ) :=
    (isCompact_univ.image (hv.comp φ.continuous)).bddAbove
  have hM_nonneg : 0 ≤ M := by
    have h0 : v (evalZero hτ φ) ≤ M :=
      le_csSup hbdd_φ ⟨⟨0, neg_nonpos.mpr hτ, le_rfl⟩, trivial, rfl⟩
    exact (hv_nonneg _).trans h0
  -- Step 2: Establish the exponential bound for every sub-optimal rate `μ' ∈ (0, μ)`.
  have hstrict : ∀ μ' : ℝ, 0 < μ' → μ' < μ → ∀ t : ℝ, 0 ≤ t →
      u t ≤ M * Real.exp (-μ' * t) := by
    intro μ' hμ'_pos hμ'_lt
    let w : ℝ → ℝ := fun s ↦ u s * Real.exp (μ' * s)
    have hw_cont : ContinuousOn w (Set.Ici (-τ)) :=
      hu_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hw_init : ∀ s ∈ Set.Icc (-τ) 0, w s ≤ M := by
      intro s hs
      have hu_le : u s ≤ M := by
        have hxs : u s = v (φ ⟨s, hs⟩) := by dsimp [u]; rw [hinit ⟨s, hs⟩]
        rw [hxs]
        exact le_csSup hbdd_φ ⟨⟨s, hs⟩, trivial, rfl⟩
      have hexp_le : Real.exp (μ' * s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hμ'_pos.le hs.2)
      calc w s = u s * Real.exp (μ' * s) := rfl
        _ ≤ M * 1 := mul_le_mul hu_le hexp_le (Real.exp_pos _).le hM_nonneg
        _ = M := mul_one M
    have hw_raz : ∀ t : ℝ, 0 ≤ t → w t = delayWindowSup w τ t → M < w t →
        Real.upperRightDini w t < 0 := by
      intro t ht hw_eq hMw
      have hw_pos : 0 < w t := hM_nonneg.trans_lt hMw
      have hu_pos : 0 < u t := pos_of_mul_pos_left hw_pos (Real.exp_pos _).le
      have hcond : ∀ θ : Set.Icc (-τ) 0, u (t + θ.1) ≤ q * u t := by
        intro θ
        have hct : ContinuousOn w (Set.Icc (t - τ) t) :=
          hw_cont.mono fun s hs ↦ mem_Ici.mpr (by linarith [ht, hs.1])
        have hle : w (t + θ.1) ≤ w t := hw_eq ▸ le_delayWindowSup hct θ.2
        have h1 : u (t + θ.1) * Real.exp (μ' * (t + θ.1)) ≤ u t * Real.exp (μ' * t) := hle
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-μ' * (t + θ.1))).le
        have hlhs : u (t + θ.1) * Real.exp (μ' * (t + θ.1)) * Real.exp (-μ' * (t + θ.1)) =
            u (t + θ.1) := by
          rw [mul_assoc, ← Real.exp_add, show μ' * (t + θ.1) + -μ' * (t + θ.1) = 0 by ring,
            Real.exp_zero, mul_one]
        have hrhs : u t * Real.exp (μ' * t) * Real.exp (-μ' * (t + θ.1)) =
            Real.exp (-μ' * θ.1) * u t := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
        rw [hlhs, hrhs] at hmul
        have hexp_le_q : Real.exp (-μ' * θ.1) ≤ q := by
          have h1' : -μ' * θ.1 ≤ μ' * τ := by nlinarith [θ.2.1, hμ'_pos]
          have h2' : μ' * τ ≤ Real.log q := (mul_le_mul_of_nonneg_right hμ'_lt.le hτ).trans hμ_τ
          calc Real.exp (-μ' * θ.1)
              ≤ Real.exp (Real.log q) := Real.exp_le_exp.mpr (h1'.trans h2')
            _ = q := Real.exp_log (zero_lt_one.trans hq)
        exact hmul.trans (mul_le_mul_of_nonneg_right hexp_le_q hu_pos.le)
      have hd_u : Real.upperRightDini u t ≤ ((-α * u t : ℝ) : EReal) := hraz t ht hcond
      have hg_deriv : HasDerivWithinAt (fun s ↦ Real.exp (μ' * s))
          (μ' * Real.exp (μ' * t)) (Set.Ici t) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ μ' * s) μ' t := by
          simpa using (hasDerivAt_id t).const_mul μ'
        simpa [mul_comm] using h1.exp.hasDerivWithinAt (s := Set.Ici t)
      have hd_w := Real.upperRightDini_mul_le_of_hasDerivWithinAt hg_deriv (Real.exp_pos _) hd_u
      have hneg : (-α * u t) * Real.exp (μ' * t) + u t * (μ' * Real.exp (μ' * t)) < 0 := by
        have hfac : (-α * u t) * Real.exp (μ' * t) + u t * (μ' * Real.exp (μ' * t)) =
            (μ' - α) * (u t * Real.exp (μ' * t)) := by ring
        rw [hfac]
        exact mul_neg_of_neg_of_pos (by linarith) hw_pos
      exact hd_w.trans_lt (EReal.coe_neg'.mpr hneg)
    have hbound := le_of_delayWindowSup_razumikhin hτ hw_cont hw_init hw_raz
    intro t ht
    have hwt : u t * Real.exp (μ' * t) ≤ M := hbound t (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hwt (Real.exp_pos (-μ' * t)).le
    rwa [mul_assoc, ← Real.exp_add, show μ' * t + -μ' * t = 0 by ring,
      Real.exp_zero, mul_one] at hmul
  -- Step 3: Pass to the left limit `μ' → μ⁻`.
  intro t ht
  have htend :
      Tendsto (fun r : ℝ ↦ M * Real.exp (-r * t)) (𝓝[<] μ) (𝓝 (M * Real.exp (-μ * t))) :=
    ((continuous_const.mul
      (Real.continuous_exp.comp (continuous_neg.mul continuous_const))).tendsto μ).mono_left
      nhdsWithin_le_nhds
  have hev : ∀ᶠ r in 𝓝[<] μ, u t ≤ M * Real.exp (-r * t) := by
    have hmem : Set.Ioo 0 μ ∈ 𝓝[<] μ := Ioo_mem_nhdsLT hμ_pos
    filter_upwards [hmem] with r hr
    exact hstrict r hr.1 hr.2 t ht
  exact ge_of_tendsto htend hev

/-- Positive-delay specialization of `PaperLib.ODE.razumikhin_exponentialDecay` for
`0 < μ ≤ min α (Real.log q / τ)`. -/
theorem razumikhin_exponentialDecay_of_pos_delay
    {E : Type*} [TopologicalSpace E]
    {v : E → ℝ} {τ q α μ : ℝ} {φ : HistorySegment τ E} {x : ℝ → E}
    (hτ : 0 < τ) (hq : 1 < q) (hμ_pos : 0 < μ) (hμ_le : μ ≤ min α (Real.log q / τ))
    (hv : Continuous v) (hv_nonneg : ∀ y : E, 0 ≤ v y)
    (hx : ContinuousOn x (Set.Ici (-τ)))
    (hinit : ∀ θ : Set.Icc (-τ) 0, x θ.1 = φ θ)
    (hraz : ∀ t : ℝ, 0 ≤ t →
      (∀ θ : Set.Icc (-τ) 0, v (x (t + θ.1)) ≤ q * v (x t)) →
        Real.upperRightDini (fun s ↦ v (x s)) t ≤ ((-α * v (x t) : ℝ) : EReal)) :
    ∀ t : ℝ, 0 ≤ t →
      v (x t) ≤ sSup ((fun θ : Set.Icc (-τ) 0 ↦ v (φ θ)) '' Set.univ) * Real.exp (-μ * t) :=
  razumikhin_exponentialDecay hτ.le hq hμ_pos (hμ_le.trans (min_le_left _ _))
    ((le_div_iff₀ hτ).mp (hμ_le.trans (min_le_right _ _))) hv hv_nonneg hx hinit hraz

end Razumikhin

/-! ### 3. Concrete Exponential Stability Examples -/

section Examples

-- Concrete example for `PaperLib.ODE.lyapunovKrasovskii_exponentialDecay` using
-- `x(t) = exp (-t)`, delay `τ = 1`, and `V(φ) = (φ 0)²` with `c₁ = 1`, `c₂ = 1`, `c₃ = 2 / exp 2`,
-- and `p = 2`.
example :
    let x : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let hx : ContinuousOn x (Set.Ici (-1 : ℝ)) :=
      (Real.continuous_exp.comp continuous_neg).continuousOn
    let φ : HistorySegment 1 ℝ := historySliceOfIci hx 0
    let V : HistorySegment 1 ℝ → ℝ := fun ψ ↦ (evalZero zero_le_one ψ) ^ 2
    ∀ t : ℝ, 0 ≤ t →
      V (historySliceOfIci hx t) ≤ V φ * Real.exp (-(2 / Real.exp 2) * t) ∧
        ‖x t‖ ≤ ‖φ‖ * Real.exp (-((2 / Real.exp 2) / 2) * t) := by
  intro x hx φ V
  have hV_eval : ∀ t : ℝ, 0 ≤ t → V (historySliceOfIci hx t) = Real.exp (-2 * t) := by
    intro t ht
    rw [show V (historySliceOfIci hx t) = (evalZero zero_le_one (historySliceOfIci hx t)) ^ 2 from
      rfl, evalZero_historySliceOfIci zero_le_one hx ht]
    dsimp [x]
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hnorm_slice : ∀ t : ℝ, 0 ≤ t → ‖historySliceOfIci hx t‖ ≤ Real.exp (1 - t) := by
    intro t ht
    refine (ContinuousMap.norm_le _ (Real.exp_pos _).le).2 fun θ ↦ ?_
    rw [historySliceOfIci_apply_of_nonneg hx ht, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by linarith [θ.2.1])
  have hV_cont : ContinuousOn (fun t ↦ V (historySliceOfIci hx t)) (Set.Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.congr
      fun t ht ↦ hV_eval t ht
  have hlo : ∀ t : ℝ, 0 ≤ t → 1 * ‖x t‖ ^ (2 : ℝ) ≤ V (historySliceOfIci hx t) := by
    intro t ht
    rw [one_mul, Real.rpow_two, Real.norm_eq_abs, sq_abs,
      show V (historySliceOfIci hx t) = (evalZero zero_le_one (historySliceOfIci hx t)) ^ 2 from
        rfl,
      evalZero_historySliceOfIci zero_le_one hx ht]
  have hhi : ∀ t : ℝ, 0 ≤ t →
      V (historySliceOfIci hx t) ≤ 1 * ‖historySliceOfIci hx t‖ ^ (2 : ℝ) := by
    intro t ht
    rw [one_mul, Real.rpow_two,
      show V (historySliceOfIci hx t) = (evalZero zero_le_one (historySliceOfIci hx t)) ^ 2 from
        rfl]
    have h1 := norm_evalZero_le zero_le_one (historySliceOfIci hx t)
    rw [Real.norm_eq_abs] at h1
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h1 2)
  have hdiss : ∀ t : ℝ, 0 ≤ t → ∃ d : ℝ,
      HasDerivWithinAt (fun s ↦ V (historySliceOfIci hx s)) d (Set.Ici t) t ∧
        d ≤ -(2 / Real.exp 2) * ‖historySliceOfIci hx t‖ ^ (2 : ℝ) := by
    intro t ht
    refine ⟨-2 * Real.exp (-2 * t), ?_, ?_⟩
    · have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
          simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
        simpa [mul_comm] using h1.exp
      exact hd.hasDerivWithinAt.congr (fun s hs ↦ hV_eval s (ht.trans hs)) (hV_eval t ht)
    · rw [Real.rpow_two]
      have hsq : ‖historySliceOfIci hx t‖ ^ 2 ≤ Real.exp 2 * Real.exp (-2 * t) := by
        have h1 := hnorm_slice t ht
        have h2 : (Real.exp (1 - t)) ^ 2 = Real.exp 2 * Real.exp (-2 * t) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        nlinarith [norm_nonneg (historySliceOfIci hx t)]
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 / Real.exp 2)
      have hsimp : 2 / Real.exp 2 * (Real.exp 2 * Real.exp (-2 * t)) = 2 * Real.exp (-2 * t) := by
        field_simp [Real.exp_ne_zero]
      linarith
  have hdec := lyapunovKrasovskii_exponentialDecay zero_lt_one zero_lt_one
    (by positivity : 0 < 2 / Real.exp 2) (by norm_num : (0 : ℝ) < 2)
    hx (fun θ ↦ (historySliceOfIci_zero_apply hx θ).symm) hV_cont hlo hhi hdiss
  intro t ht
  simpa using hdec t ht

-- Concrete example for `PaperLib.ODE.razumikhin_uniformStability_bound` and
-- `PaperLib.ODE.razumikhin_exponentialDecay` on `x(t) = exp (-t)` with `v(y) = y²`, `τ = 1`,
-- `q = exp 2`, `α = 2`, and sharp rate `μ = 2`.
example :
    let x : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let hx : ContinuousOn x (Set.Ici (-1 : ℝ)) :=
      (Real.continuous_exp.comp continuous_neg).continuousOn
    let φ : HistorySegment 1 ℝ := historySliceOfIci hx 0
    let v : ℝ → ℝ := fun y ↦ y ^ 2
    ∀ t : ℝ, 0 ≤ t →
      v (x t) ≤ sSup ((fun θ : Set.Icc (-1 : ℝ) 0 ↦ v (φ θ)) '' Set.univ) ∧
        ‖x t‖ ≤ ‖φ‖ ∧
        v (x t) ≤ sSup ((fun θ : Set.Icc (-1 : ℝ) 0 ↦ v (φ θ)) '' Set.univ) *
          Real.exp (-2 * t) := by
  intro x hx φ v
  have hv_cont : Continuous v := continuous_pow 2
  have hlo : ∀ y : ℝ, 1 * ‖y‖ ^ (2 : ℝ) ≤ v y := fun y ↦ by
    simp [v, Real.norm_eq_abs]
  have hhi : ∀ y : ℝ, v y ≤ 1 * ‖y‖ ^ (2 : ℝ) := fun y ↦ by
    simp [v, Real.norm_eq_abs]
  have hd_eq : ∀ t : ℝ,
      Real.upperRightDini (fun s ↦ v (x s)) t = ((-2 * v (x t) : ℝ) : EReal) := by
    intro t
    have hd : HasDerivAt (fun s ↦ v (x s)) (-2 * v (x t)) t := by
      have h1 : HasDerivAt x (-x t) t := by simpa [x] using (hasDerivAt_neg t).exp
      have h2 := h1.pow 2
      refine h2.congr_deriv ?_
      dsimp [v]
      ring
    exact Real.upperRightDini_eq_of_hasDerivAt hd
  have hunif := razumikhin_uniformStability_bound zero_le_one zero_lt_one zero_lt_one
    (by norm_num : (0 : ℝ) < 2) hv_cont hlo hhi hx
    (fun θ ↦ (historySliceOfIci_zero_apply hx θ).symm) fun t _ hpos _ ↦ by
      rw [hd_eq t]
      exact EReal.coe_neg'.mpr (by linarith)
  have hexp := razumikhin_exponentialDecay_of_pos_delay zero_lt_one
    (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)) (by norm_num : (0 : ℝ) < 2)
    (by rw [Real.log_exp, div_one, min_self]) hv_cont (fun y ↦ sq_nonneg y) hx
    (fun θ ↦ (historySliceOfIci_zero_apply hx θ).symm) fun t _ _ ↦ by rw [hd_eq t]
  intro t ht
  obtain ⟨h1, h2⟩ := hunif t ht
  exact ⟨h1, by simpa using h2, hexp t ht⟩

end Examples

end PaperLib.ODE
