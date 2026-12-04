/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Basic

import PaperLib.Analysis.ODE.SecondOrderDichotomy
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# First-Order Phase-Plane Reduction, Helmholtz Far-Field Limits, and Heteroclinic Uniqueness

Reusable phase-plane reduction theory for second-order autonomous ordinary differential equations
on `(0, 1)`, combining Landau--Kolmogorov asymptotic derivative decay, Helmholtz far-field limits,
the bidirectional correspondence between `C²` monotone heteroclinic trajectories and first-order
phase-plane speed profiles `ODE.IsPhasePlaneSpeed`, and shift uniqueness of heteroclinics:

1. **Asymptotic derivative decay and Helmholtz far-field limits**:
   `ODE.tendsto_deriv_zero_of_tendsto_atTop`, `ODE.tendsto_deriv_zero_of_tendsto_atBot`,
   `ODE.tendsto_helmholtz_atTop`, and `ODE.tendsto_helmholtz_atBot`.
2. **First-order phase-plane speed predicate and heteroclinic equivalence**:
   `ODE.IsPhasePlaneSpeed` (`ODE.isPhasePlaneSpeed_def`, `ODE.isPhasePlaneSpeed_iff`, and accessor
   lemmas), forward construction `ODE.isPhasePlaneSpeed_of_heteroclinic`, backward reconstruction
   `ODE.exists_heteroclinic_of_isPhasePlaneSpeed`, and shift uniqueness
   `ODE.eq_shift_of_isPhasePlaneSpeed`.
3. **Concrete witnesses**: explicit logistic heteroclinic witness (`ODE.logisticPhaseSpeed`,
   `ODE.logisticWave`, `ODE.exists_logistic_phasePlane_witness`) and Helmholtz far-field
   exponential decay witness (`ODE.exists_helmholtz_far_field_witness`).

## Main declarations

- `ODE.tendsto_deriv_zero_of_tendsto_atTop`, `ODE.tendsto_deriv_zero_of_tendsto_atBot`,
  `ODE.tendsto_helmholtz_atTop`, `ODE.tendsto_helmholtz_atBot`.
- `ODE.IsPhasePlaneSpeed`, `ODE.isPhasePlaneSpeed_def`, `ODE.isPhasePlaneSpeed_iff`,
  `ODE.isPhasePlaneSpeed_of_heteroclinic`, `ODE.exists_heteroclinic_of_isPhasePlaneSpeed`,
  `ODE.eq_shift_of_isPhasePlaneSpeed`.
- `ODE.logisticPhaseSpeed`, `ODE.logisticPhaseSpeed_def`, `ODE.logisticWave`,
  `ODE.logisticWave_def`, `ODE.exists_logistic_phasePlane_witness`,
  `ODE.exists_helmholtz_far_field_witness`.
-/

public section

open Filter MeasureTheory Metric Real Set Topology
open scoped Topology intervalIntegral

noncomputable section

namespace ODE

/-! ### 1. Asymptotic Derivative Decay and Helmholtz Far-Field Limits -/

section HelmholtzFarField

private lemma contDiff_two_parts {f : ℝ → ℝ} (hcd : ContDiff ℝ 2 f) :
    Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧ Continuous (deriv (deriv f)) := by
  have h2 : ContDiff ℝ ((1 : ℕ) + 1) f := by exact_mod_cast hcd
  have h1 := contDiff_succ_iff_deriv.mp h2
  have h1' : ContDiff ℝ ((0 : ℕ) + 1) (deriv f) := by exact_mod_cast h1.2.2
  have h0 := contDiff_succ_iff_deriv.mp h1'
  exact ⟨h1.1, h0.1, h0.2.2.continuous⟩

private lemma contDiff_two_of_parts {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hf'' : Continuous (deriv (deriv f))) : ContDiff ℝ 2 f := by
  have h0 : ContDiff ℝ (0 : ℕ) (deriv (deriv f)) := contDiff_zero.mpr hf''
  have h1 : ContDiff ℝ ((0 : ℕ) + 1) (deriv f) :=
    contDiff_succ_iff_deriv.mpr ⟨hf', fun h ↦ absurd h (by decide), by exact_mod_cast h0⟩
  have h2 : ContDiff ℝ ((1 : ℕ) + 1) f :=
    contDiff_succ_iff_deriv.mpr ⟨hf, fun h ↦ absurd h (by decide), by exact_mod_cast h1⟩
  exact_mod_cast h2

/-- **Asymptotic derivative decay at `+∞`**: if `φ : ℝ → ℝ` is twice differentiable on `ℝ`,
converges to `L` as `t → +∞`, and has uniformly bounded second derivative `|φ''(t)| ≤ M`, then
`φ'(t) → 0` as `t → +∞`. -/
theorem tendsto_deriv_zero_of_tendsto_atTop {φ : ℝ → ℝ} {L M : ℝ}
    (hφ : Differentiable ℝ φ) (hφ' : Differentiable ℝ (deriv φ))
    (htend : Tendsto φ atTop (𝓝 L)) (hbdd : ∀ t, |deriv (deriv φ) t| ≤ M) :
    Tendsto (deriv φ) atTop (𝓝 0) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hbdd 0)
  have hlim : Tendsto (fun t ↦ φ t - L) atTop (𝓝 0) := by simpa using htend.sub_const L
  exact tendsto_deriv_zero_of_tendsto_zero_of_bounded_second_deriv
    (f := fun t ↦ φ t - L) (f' := deriv φ) (f'' := deriv (deriv φ)) (y₀ := 0) hM
    (fun x _ ↦ (hφ x).hasDerivAt.sub_const L) (fun x _ ↦ (hφ' x).hasDerivAt)
    (fun x _ ↦ by simpa [Real.norm_eq_abs] using hbdd x) hlim

/-- **Asymptotic derivative decay at `-∞`**: if `φ : ℝ → ℝ` is twice differentiable on `ℝ`,
converges to `L` as `t → -∞`, and has uniformly bounded second derivative `|φ''(t)| ≤ M`, then
`φ'(t) → 0` as `t → -∞`. -/
theorem tendsto_deriv_zero_of_tendsto_atBot {φ : ℝ → ℝ} {L M : ℝ}
    (hφ : Differentiable ℝ φ) (hφ' : Differentiable ℝ (deriv φ))
    (htend : Tendsto φ atBot (𝓝 L)) (hbdd : ∀ t, |deriv (deriv φ) t| ≤ M) :
    Tendsto (deriv φ) atBot (𝓝 0) := by
  have hψ : Differentiable ℝ (fun t ↦ φ (-t)) := hφ.fun_comp differentiable_neg
  have hψd : deriv (fun t ↦ φ (-t)) = fun t ↦ -deriv φ (-t) := funext fun t ↦ by
    simpa [Function.comp_def] using ((hφ (-t)).hasDerivAt.comp t (hasDerivAt_neg t)).deriv
  have hψ' : Differentiable ℝ (deriv (fun t ↦ φ (-t))) := by
    rw [hψd]; exact (hφ'.fun_comp differentiable_neg).neg
  have hψdd : ∀ t, deriv (deriv (fun s ↦ φ (-s))) t = deriv (deriv φ) (-t) := fun t ↦ by
    rw [hψd]
    simpa [Function.comp_def] using
      (((hφ' (-t)).hasDerivAt.comp t (hasDerivAt_neg t)).neg).deriv
  have hlim : Tendsto (deriv (fun t ↦ φ (-t))) atTop (𝓝 0) :=
    tendsto_deriv_zero_of_tendsto_atTop hψ hψ' (htend.comp tendsto_neg_atTop_atBot)
      fun t ↦ by rw [hψdd t]; exact hbdd (-t)
  rw [hψd] at hlim
  simpa using (hlim.comp tendsto_neg_atBot_atTop).neg

private lemma helmholtz_exp_integral_identity {Λ : ℝ} (hΛ : 0 < Λ) (R : ℝ) :
    ∫ u in (0 : ℝ)..R, (1 / Λ) * Real.exp (-u / Λ) = 1 - Real.exp (-R / Λ) := by
  have hd : ∀ u ∈ uIcc (0 : ℝ) R,
      HasDerivAt (fun x ↦ -Real.exp (-x / Λ)) ((1 / Λ) * Real.exp (-u / Λ)) u := fun u _ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ -x / Λ) (-1 / Λ) u := by
      simpa [neg_div] using ((hasDerivAt_id u).neg).div_const Λ
    convert (hlin.exp).neg using 1
    field_simp [hΛ.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable]
  simp only [neg_zero, zero_div, Real.exp_zero]; ring

private lemma helmholtz_tail_limit {Λ M_W L sgn_arg sgn_int : ℝ} {W h : ℝ → ℝ}
    (hΛ : 0 < Λ) (hW_bdd : ∀ t, |W t| ≤ M_W) (hcont_h : Continuous h)
    (htend : Tendsto h atTop (𝓝 L))
    (hrepr : ∀ t R : ℝ, W t = Real.exp (-R / Λ) * W (t + sgn_arg * R) +
      sgn_int * ∫ u in (0 : ℝ)..R, (1 / Λ) * Real.exp (-u / Λ) * h (t + sgn_arg * u))
    (harg : sgn_arg = 1 ∨ sgn_arg = -1) (hint_sgn : sgn_int = 1 ∨ sgn_int = -1) :
    Tendsto W atTop (𝓝 (sgn_int * L)) := by
  have hMW_nn : 0 ≤ M_W + |L| := by have := (abs_nonneg _).trans (hW_bdd 0); positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdiv : Tendsto (fun R : ℝ ↦ -R / Λ) atTop atBot := by
    simpa [neg_div, Function.comp_def] using
      tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hΛ)
  have hexp_lim : Tendsto (fun R : ℝ ↦ Real.exp (-R / Λ) * (M_W + |L|)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hdiv).mul_const (M_W + |L|)
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hexp_lim (ε / 2) (half_pos hε)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have htail : Real.exp (-R / Λ) * (M_W + |L|) < ε / 2 := by
    have h1 := hR₀ R (le_max_left R₀ 1)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (half_pos hε)
  refine ⟨T + R, fun t ht ↦ ?_⟩
  have hid : W t - sgn_int * L = Real.exp (-R / Λ) * (W (t + sgn_arg * R) - sgn_int * L) +
      sgn_int * ∫ u in (0 : ℝ)..R, (1 / Λ) * Real.exp (-u / Λ) * (h (t + sgn_arg * u) - L) := by
    have hL_int : ∫ u in (0 : ℝ)..R, (1 / Λ) * Real.exp (-u / Λ) * L =
        (1 - Real.exp (-R / Λ)) * L := by
      rw [intervalIntegral.integral_mul_const, helmholtz_exp_integral_identity hΛ R]
    have hsub_int : ∫ u in (0 : ℝ)..R, (1 / Λ) * Real.exp (-u / Λ) * (h (t + sgn_arg * u) - L) =
        (∫ u in (0 : ℝ)..R, (1 / Λ) * Real.exp (-u / Λ) * h (t + sgn_arg * u)) -
          ∫ u in (0 : ℝ)..R, (1 / Λ) * Real.exp (-u / Λ) * L := by
      rw [← intervalIntegral.integral_sub
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable]
      refine intervalIntegral.integral_congr fun u _ ↦ by ring
    rw [hrepr t R, hsub_int, hL_int]
    ring
  have hsgn_abs : |sgn_int| = 1 := by rcases hint_sgn with rfl | rfl <;> norm_num
  have hbd1 : |Real.exp (-R / Λ) * (W (t + sgn_arg * R) - sgn_int * L)| ≤
      Real.exp (-R / Λ) * (M_W + |L|) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (Real.exp_pos _).le
    rw [abs_mul, hsgn_abs, one_mul]
    gcongr; exact hW_bdd _
  have hbd2 : |sgn_int * ∫ u in (0 : ℝ)..R,
      (1 / Λ) * Real.exp (-u / Λ) * (h (t + sgn_arg * u) - L)| ≤
      (1 - Real.exp (-R / Λ)) * (ε / 2) := by
    rw [abs_mul, hsgn_abs, one_mul]
    have hmono := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun u ↦ (1 / Λ) * Real.exp (-u / Λ) * (h (t + sgn_arg * u) - L))
      (g := fun u ↦ (1 / Λ) * Real.exp (-u / Λ) * (ε / 2))
      (a := 0) (b := R) hR_pos.le (Eventually.of_forall fun u hu ↦ ?_)
      ((Continuous.continuousOn (by fun_prop)).intervalIntegrable (μ := volume))
    · rw [Real.norm_eq_abs] at hmono
      refine hmono.trans_eq ?_
      rw [intervalIntegral.integral_mul_const, helmholtz_exp_integral_identity hΛ R]
    · rw [Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : 0 < (1 / Λ) * Real.exp (-u / Λ))]
      have harg_ge : T ≤ t + sgn_arg * u := by
        rcases harg with rfl | rfl
        · linarith [hu.1]
        · linarith [hu.2]
      have hhu : |h (t + sgn_arg * u) - L| < ε / 2 := by
        simpa [Real.dist_eq] using hT (t + sgn_arg * u) harg_ge
      exact mul_le_mul_of_nonneg_left hhu.le (by positivity)
  have h2' : (1 - Real.exp (-R / Λ)) * (ε / 2) ≤ ε / 2 :=
    mul_le_of_le_one_left (half_pos hε).le (by linarith [Real.exp_pos (-R / Λ)])
  rw [Real.dist_eq]
  calc |W t - sgn_int * L|
      ≤ |Real.exp (-R / Λ) * (W (t + sgn_arg * R) - sgn_int * L)| +
          |sgn_int * ∫ u in (0 : ℝ)..R,
            (1 / Λ) * Real.exp (-u / Λ) * (h (t + sgn_arg * u) - L)| := by
        rw [hid]; exact abs_add_le _ _
    _ ≤ Real.exp (-R / Λ) * (M_W + |L|) + (1 - Real.exp (-R / Λ)) * (ε / 2) :=
        add_le_add hbd1 hbd2
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le htail h2'
    _ = ε := add_halves ε

/-- **Helmholtz far-field limit at `+∞`**: if `V ∈ C²(ℝ)` and `h` are uniformly bounded on `ℝ`
and solve `Λ² V''(t) - V(t) = h(t)` (`Λ > 0`) with `h(t) → L` as `t → +∞`, then `V(t) → -L` and
`V'(t) → 0` as `t → +∞`. -/
theorem tendsto_helmholtz_atTop {Λ M_V M_h L : ℝ} {V h : ℝ → ℝ}
    (hΛ : 0 < Λ) (hcd : ContDiff ℝ 2 V)
    (heq : ∀ t, Λ ^ 2 * deriv (deriv V) t - V t = h t)
    (hVbdd : ∀ t, |V t| ≤ M_V) (hhbdd : ∀ t, |h t| ≤ M_h)
    (htend : Tendsto h atTop (𝓝 L)) :
    Tendsto V atTop (𝓝 (-L)) ∧ Tendsto (deriv V) atTop (𝓝 0) := by
  obtain ⟨hV, hV', _⟩ := contDiff_two_parts hcd
  have hV''_bdd : ∀ t, |deriv (deriv V) t| ≤ (M_V + M_h) / Λ ^ 2 := fun t ↦ by
    have h1 : Λ ^ 2 * deriv (deriv V) t = V t + h t := by linarith [heq t]
    have h2 : Λ ^ 2 * |deriv (deriv V) t| ≤ M_V + M_h := by
      calc Λ ^ 2 * |deriv (deriv V) t|
          = |Λ ^ 2 * deriv (deriv V) t| := by rw [abs_mul, abs_of_pos (sq_pos_of_pos hΛ)]
        _ = |V t + h t| := by rw [h1]
        _ ≤ |V t| + |h t| := abs_add_le _ _
        _ ≤ M_V + M_h := add_le_add (hVbdd t) (hhbdd t)
    exact (le_div_iff₀' (sq_pos_of_pos hΛ)).mpr h2
  have hMV_nn : 0 ≤ M_V := (abs_nonneg _).trans (hVbdd 0)
  have hMh_nn : 0 ≤ M_h := (abs_nonneg _).trans (hhbdd 0)
  let M_V'' : ℝ := (M_V + M_h) / Λ ^ 2
  have hV'_bdd : ∀ t, |deriv V t| ≤ 2 * M_V + M_V'' := fun t ↦ by
    have hstep := norm_deriv_le_of_second_deriv_bound (f := V) (f' := deriv V)
      (f'' := deriv (deriv V)) (M := M_V'') zero_lt_one (by positivity)
      (fun s _ ↦ (hV s).hasDerivAt) (fun s _ ↦ (hV' s).hasDerivAt)
      (fun s _ ↦ by simpa [Real.norm_eq_abs] using hV''_bdd s) (x := t)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, inv_one, one_mul, mul_one] at hstep
    have hsub : |V (t + 1) - V t| ≤ 2 * M_V := by
      calc |V (t + 1) - V t| ≤ |V (t + 1)| + |V t| := abs_sub _ _
        _ ≤ M_V + M_V := add_le_add (hVbdd _) (hVbdd _)
        _ = 2 * M_V := by ring
    linarith
  let Wp : ℝ → ℝ := fun t ↦ Λ * deriv V t + V t
  let Wm : ℝ → ℝ := fun t ↦ Λ * deriv V t - V t
  let M_W : ℝ := Λ * (2 * M_V + M_V'') + M_V
  have hWp_bdd : ∀ t, |Wp t| ≤ M_W := fun t ↦ by
    calc |Λ * deriv V t + V t| ≤ |Λ * deriv V t| + |V t| := abs_add_le _ _
      _ = Λ * |deriv V t| + |V t| := by rw [abs_mul, abs_of_pos hΛ]
      _ ≤ Λ * (2 * M_V + M_V'') + M_V :=
          add_le_add (mul_le_mul_of_nonneg_left (hV'_bdd t) hΛ.le) (hVbdd t)
  have hWm_bdd : ∀ t, |Wm t| ≤ M_W := fun t ↦ by
    calc |Λ * deriv V t - V t| ≤ |Λ * deriv V t| + |V t| := abs_sub _ _
      _ = Λ * |deriv V t| + |V t| := by rw [abs_mul, abs_of_pos hΛ]
      _ ≤ Λ * (2 * M_V + M_V'') + M_V :=
          add_le_add (mul_le_mul_of_nonneg_left (hV'_bdd t) hΛ.le) (hVbdd t)
  have hcont_h : Continuous h := by
    have heq' : h = fun t ↦ Λ ^ 2 * deriv (deriv V) t - V t := funext fun t ↦ (heq t).symm
    rw [heq']; fun_prop
  have hWp_repr : ∀ t R : ℝ, Wp t = Real.exp (-R / Λ) * Wp (t + 1 * R) +
      (-1) * ∫ u in (0 : ℝ)..R, (1 / Λ) * Real.exp (-u / Λ) * h (t + 1 * u) := fun t R ↦ by
    have hd : ∀ s ∈ uIcc t (t + R),
        HasDerivAt (fun x ↦ Real.exp (-x / Λ) * Wp x)
          ((1 / Λ) * Real.exp (-s / Λ) * h s) s := fun s _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ -x / Λ) (-1 / Λ) s := by
        simpa [neg_div] using ((hasDerivAt_id s).neg).div_const Λ
      have hW : HasDerivAt Wp (Λ * deriv (deriv V) s + deriv V s) s :=
        ((hV' s).hasDerivAt.const_mul Λ).add (hV s).hasDerivAt
      convert (hlin.exp).mul hW using 1
      rw [← heq s]; field_simp [hΛ.ne']; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    have hsub : ∫ s in t..(t + R), (1 / Λ) * Real.exp (-s / Λ) * h s =
        Real.exp (-t / Λ) * ∫ u in (0 : ℝ)..R, (1 / Λ) * Real.exp (-u / Λ) * h (t + u) := by
      have hcomp := intervalIntegral.integral_comp_add_left
        (fun s ↦ (1 / Λ) * Real.exp (-s / Λ) * h s) t (a := 0) (b := R)
      simp only [add_zero] at hcomp
      rw [← hcomp, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [show -(t + u) / Λ = -t / Λ + -u / Λ by ring, Real.exp_add]; ring
    have hexp_mul : Real.exp (t / Λ) * Real.exp (-t / Λ) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hexp_R : Real.exp (t / Λ) * Real.exp (-(t + R) / Λ) = Real.exp (-R / Λ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmul := congrArg (Real.exp (t / Λ) * ·) hftc
    rw [hsub, ← mul_assoc, hexp_mul, one_mul, mul_sub, ← mul_assoc, hexp_R,
      ← mul_assoc, hexp_mul, one_mul] at hmul
    simp only [one_mul]; linarith
  have hWm_repr : ∀ t R : ℝ, Wm t = Real.exp (-R / Λ) * Wm (t + (-1) * R) +
      1 * ∫ u in (0 : ℝ)..R, (1 / Λ) * Real.exp (-u / Λ) * h (t + (-1) * u) := fun t R ↦ by
    have hd : ∀ s ∈ uIcc (t - R) t,
        HasDerivAt (fun x ↦ Real.exp (x / Λ) * Wm x)
          ((1 / Λ) * Real.exp (s / Λ) * h s) s := fun s _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ x / Λ) (1 / Λ) s := (hasDerivAt_id s).div_const Λ
      have hW : HasDerivAt Wm (Λ * deriv (deriv V) s - deriv V s) s :=
        ((hV' s).hasDerivAt.const_mul Λ).sub (hV s).hasDerivAt
      convert (hlin.exp).mul hW using 1
      rw [← heq s]; field_simp [hΛ.ne']; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    have hsub : ∫ s in (t - R)..t, (1 / Λ) * Real.exp (s / Λ) * h s =
        Real.exp (t / Λ) * ∫ u in (0 : ℝ)..R, (1 / Λ) * Real.exp (-u / Λ) * h (t - u) := by
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun s ↦ (1 / Λ) * Real.exp (s / Λ) * h s) t (a := 0) (b := R)
      simp only [sub_zero] at hcomp
      rw [← hcomp, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [show (t - u) / Λ = t / Λ + -u / Λ by ring, Real.exp_add]; ring
    have hexp_mul : Real.exp (-t / Λ) * Real.exp (t / Λ) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hexp_R : Real.exp (-t / Λ) * Real.exp ((t - R) / Λ) = Real.exp (-R / Λ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmul := congrArg (Real.exp (-t / Λ) * ·) hftc
    rw [hsub, ← mul_assoc, hexp_mul, one_mul, mul_sub, ← mul_assoc, hexp_mul, one_mul,
      ← mul_assoc, hexp_R] at hmul
    simp only [neg_mul, one_mul, ← sub_eq_add_neg]; linarith
  have hWp_tend :=
    helmholtz_tail_limit hΛ hWp_bdd hcont_h htend hWp_repr (Or.inl rfl) (Or.inr rfl)
  have hWm_tend :=
    helmholtz_tail_limit hΛ hWm_bdd hcont_h htend hWm_repr (Or.inr rfl) (Or.inl rfl)
  have hV_tend : Tendsto V atTop (𝓝 (-L)) := by
    have hV_eq : V = fun t ↦ (Wp t - Wm t) / 2 := funext fun t ↦ by dsimp [Wp, Wm]; ring
    rw [hV_eq]
    convert (hWp_tend.sub hWm_tend).div_const 2 using 2; ring
  exact ⟨hV_tend, tendsto_deriv_zero_of_tendsto_atTop hV hV' hV_tend hV''_bdd⟩

/-- **Helmholtz far-field limit at `-∞`**: if `V ∈ C²(ℝ)` and `h` are uniformly bounded on `ℝ`
and solve `Λ² V''(t) - V(t) = h(t)` (`Λ > 0`) with `h(t) → L` as `t → -∞`, then `V(t) → -L` and
`V'(t) → 0` as `t → -∞`. -/
theorem tendsto_helmholtz_atBot {Λ M_V M_h L : ℝ} {V h : ℝ → ℝ}
    (hΛ : 0 < Λ) (hcd : ContDiff ℝ 2 V)
    (heq : ∀ t, Λ ^ 2 * deriv (deriv V) t - V t = h t)
    (hVbdd : ∀ t, |V t| ≤ M_V) (hhbdd : ∀ t, |h t| ≤ M_h)
    (htend : Tendsto h atBot (𝓝 L)) :
    Tendsto V atBot (𝓝 (-L)) ∧ Tendsto (deriv V) atBot (𝓝 0) := by
  obtain ⟨hV, hV', hV''⟩ := contDiff_two_parts hcd
  have hVr : Differentiable ℝ (fun t ↦ V (-t)) := hV.fun_comp differentiable_neg
  have hVrd : deriv (fun t ↦ V (-t)) = fun t ↦ -deriv V (-t) := funext fun t ↦ by
    simpa [Function.comp_def] using ((hV (-t)).hasDerivAt.comp t (hasDerivAt_neg t)).deriv
  have hVr' : Differentiable ℝ (deriv (fun t ↦ V (-t))) := by
    rw [hVrd]; exact (hV'.fun_comp differentiable_neg).neg
  have hVrdd : ∀ t, deriv (deriv (fun s ↦ V (-s))) t = deriv (deriv V) (-t) := fun t ↦ by
    rw [hVrd]
    have hd := (((hV' (-t)).hasDerivAt.comp t (hasDerivAt_neg t)).neg).deriv
    simpa [Function.comp_def] using hd
  have hVr_cont2 : Continuous (deriv (deriv (fun s ↦ V (-s)))) := by
    rw [funext hVrdd]; exact hV''.comp continuous_neg
  have hVr_cd : ContDiff ℝ 2 (fun t ↦ V (-t)) := contDiff_two_of_parts hVr hVr' hVr_cont2
  have hres := tendsto_helmholtz_atTop (V := fun t ↦ V (-t)) (h := fun t ↦ h (-t)) hΛ hVr_cd
    (fun t ↦ by rw [hVrdd t]; exact heq (-t))
    (fun t ↦ hVbdd (-t)) (fun t ↦ hhbdd (-t)) (htend.comp tendsto_neg_atTop_atBot)
  refine ⟨by simpa [Function.comp_def] using hres.1.comp tendsto_neg_atBot_atTop, ?_⟩
  have h1 : Tendsto (fun t ↦ -deriv V t) atBot (𝓝 0) := by
    simpa [hVrd, Function.comp_def] using hres.2.comp tendsto_neg_atBot_atTop
  simpa using h1.neg

end HelmholtzFarField

/-! ### 2. First-Order Phase-Plane Speed Predicate and Equivalence -/

section PhasePlaneEquivalence

/-- A function `S : ℝ → ℝ` is a **first-order phase-plane speed profile** for the ODE
`dS/du = G(u, S(u))` on `(0, 1)` if `S` is continuous on `[0, 1]` with `S(0) = S(1) = 0`,
strictly positive on `(0, 1)`, continuously differentiable on `(0, 1)`, and satisfies
`S'(u) = G(u, S(u))` for all `u ∈ (0, 1)`. -/
def IsPhasePlaneSpeed (G : ℝ → ℝ → ℝ) (S : ℝ → ℝ) : Prop :=
  ContinuousOn S (Icc 0 1) ∧ S 0 = 0 ∧ S 1 = 0 ∧ (∀ u ∈ Ioo 0 1, 0 < S u) ∧
    DifferentiableOn ℝ S (Ioo 0 1) ∧ ContinuousOn (deriv S) (Ioo 0 1) ∧
    ∀ u ∈ Ioo 0 1, deriv S u = G u (S u)

/-- Explicit defining formula for `ODE.IsPhasePlaneSpeed`. -/
theorem isPhasePlaneSpeed_def (G : ℝ → ℝ → ℝ) (S : ℝ → ℝ) :
    IsPhasePlaneSpeed G S =
      (ContinuousOn S (Icc 0 1) ∧ S 0 = 0 ∧ S 1 = 0 ∧ (∀ u ∈ Ioo 0 1, 0 < S u) ∧
        DifferentiableOn ℝ S (Ioo 0 1) ∧ ContinuousOn (deriv S) (Ioo 0 1) ∧
        ∀ u ∈ Ioo 0 1, deriv S u = G u (S u)) := by
  rfl

/-- Equational characterization of `ODE.IsPhasePlaneSpeed`. -/
@[simp, grind =]
theorem isPhasePlaneSpeed_iff {G : ℝ → ℝ → ℝ} {S : ℝ → ℝ} :
    IsPhasePlaneSpeed G S ↔
      ContinuousOn S (Icc 0 1) ∧ S 0 = 0 ∧ S 1 = 0 ∧ (∀ u ∈ Ioo 0 1, 0 < S u) ∧
        DifferentiableOn ℝ S (Ioo 0 1) ∧ ContinuousOn (deriv S) (Ioo 0 1) ∧
        ∀ u ∈ Ioo 0 1, deriv S u = G u (S u) := Iff.rfl

namespace IsPhasePlaneSpeed

variable {G : ℝ → ℝ → ℝ} {S : ℝ → ℝ}

/-- Continuity of a phase-plane speed profile on `[0, 1]`. -/
theorem continuousOn (hS : IsPhasePlaneSpeed G S) : ContinuousOn S (Icc 0 1) := hS.1

/-- Left boundary vanishing `S(0) = 0`. -/
theorem zero_left (hS : IsPhasePlaneSpeed G S) : S 0 = 0 := hS.2.1

/-- Right boundary vanishing `S(1) = 0`. -/
theorem zero_right (hS : IsPhasePlaneSpeed G S) : S 1 = 0 := hS.2.2.1

/-- Strict positivity `0 < S(u)` on `(0, 1)`. -/
theorem pos (hS : IsPhasePlaneSpeed G S) {u : ℝ} (hu : u ∈ Ioo 0 1) : 0 < S u :=
  hS.2.2.2.1 u hu

/-- Differentiability on `(0, 1)`. -/
theorem differentiableOn (hS : IsPhasePlaneSpeed G S) : DifferentiableOn ℝ S (Ioo 0 1) :=
  hS.2.2.2.2.1

/-- Continuity of `deriv S` on `(0, 1)`. -/
theorem continuousOn_deriv (hS : IsPhasePlaneSpeed G S) : ContinuousOn (deriv S) (Ioo 0 1) :=
  hS.2.2.2.2.2.1

/-- First-order ODE identity `deriv S u = G u (S u)` on `(0, 1)`. -/
theorem deriv_eq (hS : IsPhasePlaneSpeed G S) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    deriv S u = G u (S u) :=
  hS.2.2.2.2.2.2 u hu

/-- Pointwise `HasDerivAt S (G u (S u)) u` on `(0, 1)`. -/
theorem hasDerivAt (hS : IsPhasePlaneSpeed G S) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    HasDerivAt S (G u (S u)) u :=
  (hS.differentiableOn.hasDerivAt (Ioo_mem_nhds hu.1 hu.2)).congr_deriv (hS.deriv_eq hu)

/-- Membership of `(u, S u)` in the open strip `(0, 1) × (0, ∞)` for `u ∈ (0, 1)`. -/
theorem mem_Ioo_pos (hS : IsPhasePlaneSpeed G S) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    (u, S u) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ) :=
  ⟨hu, hS.pos hu⟩

/-- Nonnegativity `0 ≤ S(u)` on `[0, 1]`. -/
theorem nonneg (hS : IsPhasePlaneSpeed G S) {u : ℝ} (hu : u ∈ Icc 0 1) : 0 ≤ S u := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · exact hS.zero_left.ge
  · rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · exact hS.zero_right.ge
    · exact (hS.pos ⟨hu0, hu1⟩).le

end IsPhasePlaneSpeed

private lemma strictAnti_heteroclinic_inv_props {φ : ℝ → ℝ}
    (hcont : Continuous φ) (hanti : StrictAnti φ)
    (hbot : Tendsto φ atBot (𝓝 1)) (htop : Tendsto φ atTop (𝓝 0)) :
    (∀ t, φ t ∈ Ioo (0 : ℝ) 1) ∧
    (∀ u ∈ Ioo (0 : ℝ) 1, ∃ t, φ t = u) ∧
    ContinuousOn (Function.invFun φ) (Ioo 0 1) := by
  have hmem : ∀ t, φ t ∈ Ioo (0 : ℝ) 1 := fun t ↦ by
    have hge0 : 0 ≤ φ t := le_of_tendsto htop
      ((eventually_gt_atTop t).mono fun s hs ↦ (hanti hs).le)
    have hle1 : φ t ≤ 1 := ge_of_tendsto hbot
      ((eventually_lt_atBot t).mono fun s hs ↦ (hanti hs).le)
    have hgt0 : 0 < φ t := lt_of_le_of_ne hge0 fun h0 ↦ by
      have hge' : 0 ≤ φ (t + 1) := le_of_tendsto htop
        ((eventually_gt_atTop (t + 1)).mono fun s hs ↦ (hanti hs).le)
      linarith [hanti (lt_add_one t)]
    have hlt1 : φ t < 1 := lt_of_le_of_ne hle1 fun h1 ↦ by
      have hle' : φ (t - 1) ≤ 1 := ge_of_tendsto hbot
        ((eventually_lt_atBot (t - 1)).mono fun s hs ↦ (hanti hs).le)
      linarith [hanti (sub_one_lt t)]
    exact ⟨hgt0, hlt1⟩
  have hsurj : ∀ u ∈ Ioo (0 : ℝ) 1, ∃ t, φ t = u := fun u hu ↦ by
    obtain ⟨t₁, ht₁⟩ := (hbot.eventually (Ioi_mem_nhds hu.2)).exists
    obtain ⟨t₂, ht₂⟩ := (htop.eventually (Iio_mem_nhds hu.1)).exists
    have ht12 : t₁ ≤ t₂ := le_of_not_gt fun hgt ↦ by linarith [hanti hgt]
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc' ht12 hcont.continuousOn ⟨ht₂.le, ht₁.le⟩
    exact ⟨t, ht⟩
  have hinv_cont : ContinuousOn (Function.invFun φ) (Ioo 0 1) := by
    intro u hu
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨t, rfl⟩ := hsurj u hu
    refine ⟨min (φ t - φ (t + ε)) (φ (t - ε) - φ t),
      lt_min (sub_pos.mpr (hanti (lt_add_of_pos_right t hε)))
        (sub_pos.mpr (hanti (sub_lt_self t hε))), fun v _ hv ↦ ?_⟩
    rw [Real.dist_eq] at hv ⊢
    have hm1 : min (φ t - φ (t + ε)) (φ (t - ε) - φ t) ≤ φ t - φ (t + ε) := min_le_left _ _
    have hm2 : min (φ t - φ (t + ε)) (φ (t - ε) - φ t) ≤ φ (t - ε) - φ t := min_le_right _ _
    have hv1 : φ (t + ε) < v := by linarith [(abs_lt.mp hv).1]
    have hv2 : v < φ (t - ε) := by linarith [(abs_lt.mp hv).2]
    have hvIoo : v ∈ Ioo (0 : ℝ) 1 := ⟨(hmem (t + ε)).1.trans hv1, hv2.trans (hmem (t - ε)).2⟩
    have hφg : φ (Function.invFun φ v) = v := Function.invFun_eq (hsurj v hvIoo)
    rw [Function.leftInverse_invFun hanti.injective t]
    have hg1 : t - ε < Function.invFun φ v :=
      hanti.lt_iff_gt.mp (by rw [hφg]; exact hv2)
    have hg2 : Function.invFun φ v < t + ε :=
      hanti.lt_iff_gt.mp (by rw [hφg]; exact hv1)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  exact ⟨hmem, hsurj, hinv_cont⟩

/-- **Forward phase-plane reduction**: any `C²` strictly decreasing heteroclinic trajectory `φ`
connecting `1` at `-∞` to `0` at `+∞` and solving `φ'' = G(φ, -φ')` with `φ' < 0` and
`φ'(±∞) = 0` induces a first-order phase-plane speed profile `S` satisfying
`IsPhasePlaneSpeed (fun u s ↦ G u s / s) S` and `S(φ(t)) = -φ'(t)`. -/
theorem isPhasePlaneSpeed_of_heteroclinic {G : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hGcont : Continuous (Function.uncurry G)) (hcd : ContDiff ℝ 2 φ)
    (hbot : Tendsto φ atBot (𝓝 1)) (htop : Tendsto φ atTop (𝓝 0))
    (hderiv_neg : ∀ t, deriv φ t < 0)
    (hderiv_top : Tendsto (deriv φ) atTop (𝓝 0))
    (hderiv_bot : Tendsto (deriv φ) atBot (𝓝 0))
    (hode : ∀ t, deriv (deriv φ) t = G (φ t) (-deriv φ t)) :
    ∃ S : ℝ → ℝ, IsPhasePlaneSpeed (fun u s ↦ G u s / s) S ∧ ∀ t, S (φ t) = -deriv φ t := by
  obtain ⟨hφ, hφ', _⟩ := contDiff_two_parts hcd
  have hanti : StrictAnti φ := strictAnti_of_deriv_neg hderiv_neg
  obtain ⟨hmem, hsurj, hinv_cont⟩ :=
    strictAnti_heteroclinic_inv_props hφ.continuous hanti hbot htop
  let g : ℝ → ℝ := Function.invFun φ
  let S : ℝ → ℝ := fun u ↦ if u ∈ Ioo (0 : ℝ) 1 then -deriv φ (g u) else 0
  have hS_phi : ∀ t, S (φ t) = -deriv φ t := fun t ↦ by
    simp only [S, hmem t, ↓reduceIte, g, Function.leftInverse_invFun hanti.injective t]
  have hS_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < S u := fun u hu ↦ by
    simp only [S, hu, ↓reduceIte]; exact neg_pos.mpr (hderiv_neg (g u))
  have hS_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt S (G u (S u) / S u) u := fun u hu ↦ by
    have hg_cont : ContinuousAt g u := hinv_cont.continuousAt (Ioo_mem_nhds hu.1 hu.2)
    have hfg : ∀ᶠ v in 𝓝 u, φ (g v) = v :=
      Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) fun v hv ↦ Function.invFun_eq (hsurj v hv)
    have hg_deriv : HasDerivAt g (deriv φ (g u))⁻¹ u :=
      HasDerivAt.of_local_left_inverse hg_cont (hφ (g u)).hasDerivAt (hderiv_neg (g u)).ne hfg
    have hcomp : HasDerivAt (fun v ↦ -deriv φ (g v))
        (-(deriv (deriv φ) (g u) * (deriv φ (g u))⁻¹)) u :=
      (((hφ' (g u)).hasDerivAt).comp u hg_deriv).neg
    have hSu_eq : S u = -deriv φ (g u) := by simp only [S, hu, ↓reduceIte]
    have hval : -(deriv (deriv φ) (g u) * (deriv φ (g u))⁻¹) = G u (S u) / S u := by
      rw [hode (g u), Function.invFun_eq (hsurj u hu), ← hSu_eq]
      have hne : S u ≠ 0 := (hS_pos u hu).ne'
      rw [show deriv φ (g u) = -S u by linarith]
      field_simp [hne]
    exact (hcomp.congr_deriv hval).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) fun v hv ↦ by
        simp only [S, hv, ↓reduceIte])
  have hS_diff : DifferentiableOn ℝ S (Ioo 0 1) := fun u hu ↦
    (hS_deriv u hu).differentiableAt.differentiableWithinAt
  have hS_deriv_eq : ∀ u ∈ Ioo (0 : ℝ) 1, deriv S u = G u (S u) / S u := fun u hu ↦
    (hS_deriv u hu).deriv
  have hS_deriv_cont : ContinuousOn (deriv S) (Ioo 0 1) :=
    (ContinuousOn.div (hGcont.comp_continuousOn (continuousOn_id.prodMk hS_diff.continuousOn))
      hS_diff.continuousOn fun u hu ↦ (hS_pos u hu).ne').congr fun u hu ↦ hS_deriv_eq u hu
  have hS0 : S 0 = 0 := by simp [S]
  have hS1 : S 1 = 0 := by simp [S]
  have hS_cont : ContinuousOn S (Icc 0 1) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · rw [ContinuousWithinAt, hS0, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hderiv_top ε hε
      refine ⟨φ T, (hmem T).1, fun v hvIcc hvdist ↦ ?_⟩
      rw [Real.dist_eq, sub_zero] at hvdist ⊢
      rcases eq_or_lt_of_le hvIcc.1 with rfl | hv0
      · simpa [hS0] using hε
      · have hvIoo : v ∈ Ioo (0 : ℝ) 1 :=
          ⟨hv0, lt_of_lt_of_le (abs_lt.mp hvdist).2 (hmem T).2.le⟩
        have hTv : T < g v := hanti.lt_iff_gt.mp
          (by rw [Function.invFun_eq (hsurj v hvIoo)]; exact (abs_lt.mp hvdist).2)
        have h1 : |deriv φ (g v)| < ε := by simpa [Real.dist_eq] using hT (g v) hTv.le
        simpa only [S, hvIoo, ↓reduceIte, abs_neg] using h1
    · rcases eq_or_lt_of_le hu.2 with rfl | hu1
      · rw [ContinuousWithinAt, hS1, Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        obtain ⟨T, hT⟩ := (tendsto_atBot'.mp hderiv_bot) (Metric.ball 0 ε)
          (Metric.ball_mem_nhds 0 hε)
        refine ⟨1 - φ T, sub_pos.mpr (hmem T).2, fun v hvIcc hvdist ↦ ?_⟩
        rw [Real.dist_eq, sub_zero]
        rw [Real.dist_eq] at hvdist
        rcases eq_or_lt_of_le hvIcc.2 with rfl | hv1
        · simpa [hS1] using hε
        · have hvIoo : v ∈ Ioo (0 : ℝ) 1 :=
            ⟨lt_trans (hmem T).1 (by linarith [(abs_lt.mp hvdist).1]), hv1⟩
          have hvT : g v < T := hanti.lt_iff_gt.mp
            (by rw [Function.invFun_eq (hsurj v hvIoo)]; linarith [(abs_lt.mp hvdist).1])
          have h1 : |deriv φ (g v)| < ε := by simpa [Real.dist_eq] using hT (g v) hvT.le
          simpa only [S, hvIoo, ↓reduceIte, abs_neg] using h1
      · exact (hS_diff.continuousOn u ⟨hu0, hu1⟩).mono_of_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hu0 hu1))
  exact ⟨S, ⟨hS_cont, hS0, hS1, hS_pos, hS_diff, hS_deriv_cont, hS_deriv_eq⟩, hS_phi⟩

/-- **Backward heteroclinic reconstruction**: any first-order phase-plane speed profile `S` for
`dS/du = G(u, S(u)) / S(u)` satisfying a linear endpoint bound `S(u) ≤ L min(u, 1 - u)` on
`(0, 1)` arises from a unique normalized `C²` strictly decreasing heteroclinic `φ : ℝ → (0, 1)`
with `φ(-∞) = 1`, `φ(+∞) = 0`, `φ(0) = 1/2`, `-φ'(t) = S(φ(t))`, and `φ''(t) = G(φ(t), -φ'(t))`.
-/
theorem exists_heteroclinic_of_isPhasePlaneSpeed {G : ℝ → ℝ → ℝ} {S : ℝ → ℝ} {L : ℝ}
    (hGcont : Continuous (Function.uncurry G))
    (hS : IsPhasePlaneSpeed (fun u s ↦ G u s / s) S)
    (hL : ∀ u ∈ Ioo (0 : ℝ) 1, S u ≤ L * min u (1 - u)) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 2 φ ∧ (∀ t, φ t ∈ Ioo (0 : ℝ) 1) ∧ StrictAnti φ ∧
      Tendsto φ atBot (𝓝 1) ∧ Tendsto φ atTop (𝓝 0) ∧ φ 0 = 1 / 2 ∧
      (∀ t, -deriv φ t = S (φ t)) ∧ ∀ t, deriv (deriv φ) t = G (φ t) (-deriv φ t) := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hL_pos : 0 < L := by
    have h1 : 0 < S (1 / 2) := hS.pos hhalf
    have h2 : S (1 / 2) ≤ L * min (1 / 2 : ℝ) (1 - 1 / 2) := hL (1 / 2) hhalf
    norm_num at h2; linarith
  have hinv_cont : ContinuousOn (fun x ↦ (S x)⁻¹) (Ioo 0 1) :=
    (hS.continuousOn.mono Ioo_subset_Icc_self).inv₀ fun x hx ↦ (hS.pos hx).ne'
  have hinv_int : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioo (0 : ℝ) 1,
      IntervalIntegrable (fun x ↦ (S x)⁻¹) volume a b := fun a ha b hb ↦
    (hinv_cont.mono ((convex_Ioo 0 1).ordConnected.uIcc_subset ha hb)).intervalIntegrable
  let F : ℝ → ℝ := fun u ↦ ∫ x in u..(1 / 2 : ℝ), (S x)⁻¹
  have hF_half : F (1 / 2) = 0 := intervalIntegral.integral_same
  have hF_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt F (-(S u)⁻¹) u := fun u hu ↦ by
    have hcat : ContinuousAt (fun x ↦ (S x)⁻¹) u :=
      hinv_cont.continuousAt (Ioo_mem_nhds hu.1 hu.2)
    have hprim : HasDerivAt (fun r ↦ ∫ x in (1 / 2 : ℝ)..r, (S x)⁻¹) (S u)⁻¹ u :=
      intervalIntegral.integral_hasDerivAt_right (hinv_int (1 / 2) hhalf u hu)
        (hinv_cont.stronglyMeasurableAtFilter isOpen_Ioo u hu) hcat
    exact hprim.neg.congr_of_eventuallyEq (Eventually.of_forall fun r ↦
      intervalIntegral.integral_symm (1 / 2) r)
  have hF_anti : StrictAntiOn F (Ioo 0 1) :=
    strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
      (fun u hu ↦ (hF_deriv u hu).continuousAt.continuousWithinAt)
      fun u hu ↦ by
        rw [interior_Ioo] at hu; rw [(hF_deriv u hu).deriv]
        exact neg_neg_of_pos (inv_pos.mpr (hS.pos hu))
  have hF_top : Tendsto F (𝓝[>] 0) atTop := by
    have hbound : ∀ᶠ u in 𝓝[>] (0 : ℝ), L⁻¹ * (Real.log (1 / 2) - Real.log u) ≤ F u := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
      have hd : ∀ x ∈ uIcc u (1 / 2 : ℝ), HasDerivAt Real.log x⁻¹ x := fun x hx ↦ by
        rw [uIcc_of_le hu.2.le] at hx; exact Real.hasDerivAt_log (hu.1.trans_le hx.1).ne'
      have hint1 : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume u (1 / 2 : ℝ) :=
        (continuousOn_inv₀.mono fun x hx ↦ by
          rw [uIcc_of_le hu.2.le] at hx; exact (hu.1.trans_le hx.1).ne').intervalIntegrable
      have hlog : ∫ x in u..(1 / 2 : ℝ), L⁻¹ * x⁻¹ = L⁻¹ * (Real.log (1 / 2) - Real.log u) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint1]
      rw [← hlog]
      refine intervalIntegral.integral_mono_on hu.2.le (hint1.const_mul L⁻¹)
        (hinv_int u ⟨hu.1, hu.2.trans (by norm_num)⟩ (1 / 2) hhalf) fun x hx ↦ ?_
      have hxIoo : x ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.trans_le hx.1, hx.2.trans_lt (by norm_num)⟩
      have hSx : S x ≤ L * x := (hL x hxIoo).trans
        (mul_le_mul_of_nonneg_left (min_le_left x (1 - x)) hL_pos.le)
      rw [← mul_inv]; exact inv_anti₀ (hS.pos hxIoo) hSx
    refine tendsto_atTop_mono' _ hbound ?_
    have hsub : Tendsto (fun u ↦ Real.log (1 / 2) - Real.log u) (𝓝[>] (0 : ℝ)) atTop := by
      simpa [sub_eq_add_neg] using
        tendsto_const_nhds.add_atTop (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    exact hsub.const_mul_atTop (inv_pos.mpr hL_pos)
  have hF_bot : Tendsto F (𝓝[<] 1) atBot := by
    have hbound : ∀ᶠ u in 𝓝[<] (1 : ℝ),
        F u ≤ -L⁻¹ * (Real.log (1 / 2) - Real.log (1 - u)) := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with u hu
      have hd : ∀ x ∈ uIcc (1 / 2 : ℝ) u,
          HasDerivAt (fun r ↦ -Real.log (1 - r)) (1 - x)⁻¹ x := fun x hx ↦ by
        rw [uIcc_of_le hu.1.le] at hx
        have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr (hx.2.trans_lt hu.2).ne'
        have h1 : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) x := by
          simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
        convert (h1.log hx1).neg using 1; field_simp
      have hint1 : IntervalIntegrable (fun x ↦ (1 - x)⁻¹) volume (1 / 2 : ℝ) u := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hu.1.le]
        exact continuousOn_inv₀.comp (continuous_const.sub continuous_id).continuousOn
          fun x hx ↦ sub_ne_zero.mpr (hx.2.trans_lt hu.2).ne'
      have hlog : ∫ x in (1 / 2 : ℝ)..u, L⁻¹ * (1 - x)⁻¹ =
          L⁻¹ * (Real.log (1 / 2) - Real.log (1 - u)) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint1]; ring_nf
      have hmono : ∫ x in (1 / 2 : ℝ)..u, L⁻¹ * (1 - x)⁻¹ ≤ ∫ x in (1 / 2 : ℝ)..u, (S x)⁻¹ := by
        refine intervalIntegral.integral_mono_on hu.1.le (hint1.const_mul L⁻¹)
          (hinv_int (1 / 2) hhalf u ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hu.1, hu.2⟩)
          fun x hx ↦ ?_
        have hxIoo : x ∈ Ioo (0 : ℝ) 1 :=
          ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans_le hx.1, hx.2.trans_lt hu.2⟩
        have hSx : S x ≤ L * (1 - x) := (hL x hxIoo).trans
          (mul_le_mul_of_nonneg_left (min_le_right x (1 - x)) hL_pos.le)
        rw [← mul_inv]; exact inv_anti₀ (hS.pos hxIoo) hSx
      rw [hlog] at hmono
      have hF_eq : F u = -∫ x in (1 / 2 : ℝ)..u, (S x)⁻¹ := intervalIntegral.integral_symm (1 / 2) u
      linarith
    refine tendsto_atBot_mono' _ hbound ?_
    have h1u : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin fun _ hu ↦ sub_pos.mpr hu⟩
      have h1 : ContinuousAt (fun u : ℝ ↦ 1 - u) 1 := by fun_prop
      simpa using h1.continuousWithinAt.tendsto
    have hsub : Tendsto (fun u ↦ Real.log (1 / 2) - Real.log (1 - u)) (𝓝[<] (1 : ℝ)) atTop := by
      simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atTop
        (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1u))
    exact hsub.const_mul_atTop_of_neg (neg_lt_zero.mpr (inv_pos.mpr hL_pos))
  have hsurj : ∀ t : ℝ, ∃ u ∈ Ioo (0 : ℝ) 1, F u = t := fun t ↦ by
    obtain ⟨u₁, hu₁_gt, hu₁_lt⟩ := ((hF_top.eventually_gt_atTop t).and
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
    obtain ⟨u₂, hu₂_lt, hu₂_gt, hu₂_lt1⟩ := ((hF_bot.eventually_lt_atBot t).and
      (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1))).exists
    have hsub : Icc u₁ u₂ ⊆ Ioo 0 1 := fun x hx ↦ ⟨hu₁_lt.1.trans_le hx.1, hx.2.trans_lt hu₂_lt1⟩
    obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc' (le_trans hu₁_lt.2.le hu₂_gt.le)
      (fun x hx ↦ (hF_deriv x (hsub hx)).continuousAt.continuousWithinAt) ⟨hu₂_lt.le, hu₁_gt.le⟩
    exact ⟨u, hsub hu_mem, hu_eq⟩
  let φ : ℝ → ℝ := Function.invFunOn F (Ioo 0 1)
  have hφ_mem : ∀ t, φ t ∈ Ioo (0 : ℝ) 1 := fun t ↦ Function.invFunOn_mem (hsurj t)
  have hF_phi : ∀ t, F (φ t) = t := fun t ↦ Function.invFunOn_eq (hsurj t)
  have hφ_zero : φ 0 = 1 / 2 :=
    hF_anti.injOn (hφ_mem 0) hhalf (by rw [hF_phi 0, hF_half])
  have hφ_anti : StrictAnti φ := fun t₁ t₂ ht ↦ by
    by_contra hnot
    have hF_le := hF_anti.antitoneOn (hφ_mem t₁) (hφ_mem t₂) (le_of_not_gt hnot)
    rw [hF_phi t₁, hF_phi t₂] at hF_le; linarith
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_continuousAt]; intro t₀
    rw [ContinuousAt, Metric.tendsto_nhds_nhds]; intro ε hε
    let u₀ := φ t₀; have hu₀ := hφ_mem t₀
    let δ := min (min u₀ (1 - u₀)) ε / 2
    have hδ_pos : 0 < δ := by have := hu₀.1; have := sub_pos.mpr hu₀.2; positivity
    have hδ_le_ε : δ < ε := by
      have : δ ≤ ε / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num); linarith
    have hsub1 : u₀ - δ ∈ Ioo (0 : ℝ) 1 := by
      have : δ ≤ u₀ / 2 := div_le_div_of_nonneg_right
        ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
      exact ⟨by linarith [hu₀.1], by linarith [hu₀.2]⟩
    have hadd1 : u₀ + δ ∈ Ioo (0 : ℝ) 1 := by
      have : δ ≤ (1 - u₀) / 2 := div_le_div_of_nonneg_right
        ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
      exact ⟨by linarith [hu₀.1], by linarith [hu₀.2]⟩
    have hlt_r : F (u₀ + δ) < t₀ := by
      rw [← hF_phi t₀]; exact hF_anti hu₀ hadd1 (lt_add_of_pos_right u₀ hδ_pos)
    have hlt_l : t₀ < F (u₀ - δ) := by
      rw [← hF_phi t₀]; exact hF_anti hsub1 hu₀ (sub_lt_self u₀ hδ_pos)
    refine ⟨min (t₀ - F (u₀ + δ)) (F (u₀ - δ) - t₀), by positivity, fun t ht ↦ ?_⟩
    rw [Real.dist_eq] at ht ⊢
    have ht1 : F (u₀ + δ) < t := by
      linarith [(abs_lt.mp ht).1, min_le_left (t₀ - F (u₀ + δ)) (F (u₀ - δ) - t₀)]
    have ht2 : t < F (u₀ - δ) := by
      linarith [(abs_lt.mp ht).2, min_le_right (t₀ - F (u₀ + δ)) (F (u₀ - δ) - t₀)]
    have h1 : u₀ - δ < φ t := by
      by_contra hnot
      have := hF_anti.antitoneOn (hφ_mem t) hsub1 (le_of_not_gt hnot)
      rw [hF_phi t] at this; linarith
    have h2 : φ t < u₀ + δ := by
      by_contra hnot
      have := hF_anti.antitoneOn hadd1 (hφ_mem t) (le_of_not_gt hnot)
      rw [hF_phi t] at this; linarith
    exact (abs_lt.mpr ⟨by linarith, by linarith⟩).trans hδ_le_ε
  have hφ_top : Tendsto φ atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let u₀ : ℝ := min ε (1 / 2)
    have hu₀ : u₀ ∈ Ioo (0 : ℝ) 1 := ⟨lt_min hε (by norm_num),
      (min_le_right ε (1 / 2)).trans_lt (by norm_num)⟩
    refine ⟨F u₀ + 1, fun t ht ↦ ?_⟩
    have hlt_u : φ t < u₀ := by
      by_contra hnot
      have := hF_anti.antitoneOn hu₀ (hφ_mem t) (le_of_not_gt hnot)
      rw [hF_phi t] at this; linarith
    rw [Real.dist_eq, sub_zero, abs_of_pos (hφ_mem t).1]
    exact hlt_u.trans_le (min_le_left ε (1 / 2))
  have hφ_bot : Tendsto φ atBot (𝓝 1) := by
    rw [_root_.tendsto_nhds]
    intro s hs_open hs_mem
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs_open 1 hs_mem
    let u₀ : ℝ := max (1 - ε : ℝ) (1 / 2)
    have hu₀ : u₀ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _),
      max_lt (sub_lt_self 1 hε) (by norm_num)⟩
    refine Filter.eventually_atBot.mpr ⟨F u₀ - 1, fun t ht ↦ hball ?_⟩
    have hgt_u : u₀ < φ t := by
      by_contra hnot
      have := hF_anti.antitoneOn (hφ_mem t) hu₀ (le_of_not_gt hnot)
      rw [hF_phi t] at this; linarith
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr (hφ_mem t).2)]
    have h1 : 1 - ε ≤ u₀ := le_max_left _ _; linarith
  have hφ_hasDeriv : ∀ t, HasDerivAt φ (-S (φ t)) t := fun t ↦ by
    have hne : -(S (φ t))⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (hS.pos (hφ_mem t)).ne')
    convert HasDerivAt.of_local_left_inverse hφ_cont.continuousAt
      (hF_deriv (φ t) (hφ_mem t)) hne (Eventually.of_forall hF_phi) using 1
    rw [inv_neg, inv_inv]
  have hφ_diff : Differentiable ℝ φ := fun t ↦ (hφ_hasDeriv t).differentiableAt
  have hφ_deriv_eq : ∀ t, -deriv φ t = S (φ t) := fun t ↦ by
    rw [(hφ_hasDeriv t).deriv, neg_neg]
  have hφ_hasDeriv2 : ∀ t, HasDerivAt (deriv φ) (G (φ t) (-deriv φ t)) t := fun t ↦ by
    have hu := hφ_mem t
    have hcomp := ((hS.hasDerivAt hu).comp t (hφ_hasDeriv t)).neg
    have hval : -((G (φ t) (S (φ t)) / S (φ t)) * (-S (φ t))) = G (φ t) (-deriv φ t) := by
      have hne : S (φ t) ≠ 0 := (hS.pos hu).ne'
      rw [hφ_deriv_eq t]; field_simp [hne]
    exact (hcomp.congr_deriv hval).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (hφ_hasDeriv s).deriv)
  have hφ'_diff : Differentiable ℝ (deriv φ) := fun t ↦ (hφ_hasDeriv2 t).differentiableAt
  have hφ_ode : ∀ t, deriv (deriv φ) t = G (φ t) (-deriv φ t) := fun t ↦
    (hφ_hasDeriv2 t).deriv
  have hφ''_cont : Continuous (deriv (deriv φ)) := by
    rw [funext hφ_ode]; exact hGcont.comp (hφ_cont.prodMk hφ'_diff.continuous.neg)
  exact ⟨φ, contDiff_two_of_parts hφ_diff hφ'_diff hφ''_cont, hφ_mem, hφ_anti, hφ_bot,
    hφ_top, hφ_zero, hφ_deriv_eq, hφ_ode⟩

/-- **Shift uniqueness of phase-plane heteroclinics**: any two `C²` strictly decreasing
heteroclinics `φ₁, φ₂ : ℝ → (0, 1)` connecting `1` at `-∞` to `0` at `+∞` and sharing the
same positive phase-plane speed profile `-φᵢ'(t) = S(φᵢ(t))` (`S > 0` on `(0, 1)`) are horizontal
translates of one another. -/
theorem eq_shift_of_isPhasePlaneSpeed {φ₁ φ₂ S : ℝ → ℝ}
    (hcd₁ : ContDiff ℝ 2 φ₁) (hcd₂ : ContDiff ℝ 2 φ₂)
    (hmem₂ : ∀ t, φ₂ t ∈ Ioo (0 : ℝ) 1)
    (hanti₁ : StrictAnti φ₁)
    (hbot₁ : Tendsto φ₁ atBot (𝓝 1)) (htop₁ : Tendsto φ₁ atTop (𝓝 0))
    (hSpos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < S u)
    (hspeed₁ : ∀ t, -deriv φ₁ t = S (φ₁ t)) (hspeed₂ : ∀ t, -deriv φ₂ t = S (φ₂ t)) :
    ∃ τ : ℝ, ∀ t, φ₂ t = φ₁ (t + τ) := by
  obtain ⟨hφ₁, _, _⟩ := contDiff_two_parts hcd₁
  obtain ⟨hφ₂, _, _⟩ := contDiff_two_parts hcd₂
  obtain ⟨_, hsurj₁, hinv_cont₁⟩ :=
    strictAnti_heteroclinic_inv_props hφ₁.continuous hanti₁ hbot₁ htop₁
  let g : ℝ → ℝ := Function.invFun φ₁
  have hcomp_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ g (φ₂ s)) 1 t := fun t ↦ by
    have hu := hmem₂ t
    have hfg : ∀ᶠ v in 𝓝 (φ₂ t), φ₁ (g v) = v :=
      Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) fun v hv ↦ Function.invFun_eq (hsurj₁ v hv)
    have hφ₁_d : deriv φ₁ (g (φ₂ t)) = -S (φ₂ t) := by
      have h1 : deriv φ₁ (g (φ₂ t)) = -S (φ₁ (g (φ₂ t))) := by linarith [hspeed₁ (g (φ₂ t))]
      rwa [Function.invFun_eq (hsurj₁ (φ₂ t) hu)] at h1
    have hne : deriv φ₁ (g (φ₂ t)) ≠ 0 := by
      rw [hφ₁_d]; exact neg_ne_zero.mpr (hSpos (φ₂ t) hu).ne'
    have hg_d := HasDerivAt.of_local_left_inverse
      (hinv_cont₁.continuousAt (Ioo_mem_nhds hu.1 hu.2)) (hφ₁ (g (φ₂ t))).hasDerivAt hne hfg
    have hφ₂_d : HasDerivAt φ₂ (-S (φ₂ t)) t := by
      have := (hφ₂ t).hasDerivAt
      rwa [show deriv φ₂ t = -S (φ₂ t) by linarith [hspeed₂ t]] at this
    have hcomp := hg_d.comp t hφ₂_d
    rw [hφ₁_d, inv_mul_cancel₀ (neg_ne_zero.mpr (hSpos (φ₂ t) hu).ne')] at hcomp
    simpa [Function.comp_def] using hcomp
  have hconst_d : ∀ t : ℝ, HasDerivAt (fun s ↦ g (φ₂ s) - s) 0 t := fun t ↦ by
    simpa using (hcomp_deriv t).fun_sub (hasDerivAt_id t)
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hconst_d t).differentiableAt)
    (fun t ↦ (hconst_d t).deriv)
  refine ⟨g (φ₂ 0), fun t ↦ ?_⟩
  have hgt : g (φ₂ t) = t + g (φ₂ 0) := by linarith [hconst t 0]
  rw [← hgt]
  exact (Function.invFun_eq (hsurj₁ (φ₂ t) (hmem₂ t))).symm

end PhasePlaneEquivalence

/-! ### 3. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Standard logistic phase-plane speed profile `S(u) = u (1 - u)` on `[0, 1]`. -/
def logisticPhaseSpeed (u : ℝ) : ℝ := u * (1 - u)

/-- Unapplied defining equation for `ODE.logisticPhaseSpeed`. -/
theorem logisticPhaseSpeed_def : logisticPhaseSpeed = fun u : ℝ ↦ u * (1 - u) := by
  rfl

/-- Evaluation rule for `ODE.logisticPhaseSpeed`. -/
@[simp, grind =]
theorem logisticPhaseSpeed_apply (u : ℝ) : logisticPhaseSpeed u = u * (1 - u) := by
  rfl

/-- Standard decreasing logistic heteroclinic `φ(t) = (1 + exp t)⁻¹` joining `1` at `-∞` to
`0` at `+∞` with `φ(0) = 1 / 2`. -/
def logisticWave (t : ℝ) : ℝ := (1 + Real.exp t)⁻¹

/-- Unapplied defining equation for `ODE.logisticWave`. -/
theorem logisticWave_def : logisticWave = fun t : ℝ ↦ (1 + Real.exp t)⁻¹ := by
  rfl

/-- Evaluation rule for `ODE.logisticWave`. -/
@[simp, grind =]
theorem logisticWave_apply (t : ℝ) : logisticWave t = (1 + Real.exp t)⁻¹ := by
  rfl

/-- Concrete heteroclinic phase-plane witness: `ODE.logisticWave` and `ODE.logisticPhaseSpeed`
satisfy `IsPhasePlaneSpeed` for the autonomous equation `φ'' = (1 - 2 φ)(-φ')` with linear
endpoint bound `L = 1`. -/
theorem exists_logistic_phasePlane_witness :
    IsPhasePlaneSpeed (fun u s ↦ (1 - 2 * u) * s / s) logisticPhaseSpeed ∧
      (ContDiff ℝ 2 logisticWave ∧ (∀ t, logisticWave t ∈ Ioo (0 : ℝ) 1) ∧
        StrictAnti logisticWave ∧ Tendsto logisticWave atBot (𝓝 1) ∧
        Tendsto logisticWave atTop (𝓝 0) ∧ logisticWave 0 = 1 / 2 ∧
        ∀ t, -deriv logisticWave t = logisticPhaseSpeed (logisticWave t)) := by
  have hpos_den : ∀ t : ℝ, 0 < 1 + Real.exp t := fun t ↦ by positivity
  have hmem : ∀ t : ℝ, logisticWave t ∈ Ioo (0 : ℝ) 1 := fun t ↦ by
    refine ⟨inv_pos.mpr (hpos_den t), ?_⟩
    rw [logisticWave_apply, inv_lt_one_iff₀]
    right; linarith [Real.exp_pos t]
  have hd1 : ∀ t : ℝ, HasDerivAt logisticWave (-logisticPhaseSpeed (logisticWave t)) t :=
    fun t ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp x) (Real.exp t) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (Real.hasDerivAt_exp t)
      convert hd.inv (hpos_den t).ne' using 1
      · ext x; simp [logisticWave_apply]
      · simp only [logisticWave_apply, logisticPhaseSpeed_apply]
        field_simp [(hpos_den t).ne']; ring
  have hderiv1 : ∀ t, deriv logisticWave t = -logisticPhaseSpeed (logisticWave t) := fun t ↦
    (hd1 t).deriv
  have hdiff1 : Differentiable ℝ logisticWave := fun t ↦ (hd1 t).differentiableAt
  have hd2 : ∀ t : ℝ, HasDerivAt (deriv logisticWave)
      ((1 - 2 * logisticWave t) * (-deriv logisticWave t)) t := fun t ↦ by
    have hcomp'' : HasDerivAt (fun x ↦ -(logisticWave x * (1 - logisticWave x)))
        (-(deriv logisticWave t * (1 - logisticWave t) +
          logisticWave t * (0 - deriv logisticWave t))) t :=
      (((hdiff1 t).hasDerivAt.mul
        ((hasDerivAt_const t (1 : ℝ)).sub (hdiff1 t).hasDerivAt))).neg
    exact (hcomp''.congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by rw [hderiv1 s, logisticPhaseSpeed_apply])
  have hdiff2 : Differentiable ℝ (deriv logisticWave) := fun t ↦ (hd2 t).differentiableAt
  have hcd : ContDiff ℝ 2 logisticWave := by
    refine contDiff_two_of_parts hdiff1 hdiff2 ?_
    have hcont : Continuous (fun t ↦ (1 - 2 * logisticWave t) * (-deriv logisticWave t)) :=
      (continuous_const.sub (continuous_const.mul hdiff1.continuous)).mul
        hdiff2.continuous.neg
    simpa [funext fun t ↦ (hd2 t).deriv] using hcont
  have hderiv_neg : ∀ t, deriv logisticWave t < 0 := fun t ↦ by
    rw [hderiv1 t, logisticPhaseSpeed_apply]
    nlinarith [(hmem t).1, (hmem t).2]
  have hanti : StrictAnti logisticWave := strictAnti_of_deriv_neg hderiv_neg
  have htop : Tendsto logisticWave atTop (𝓝 0) := by
    simpa [logisticWave_def, Pi.inv_def] using
      (tendsto_const_nhds.add_atTop Real.tendsto_exp_atTop).inv_tendsto_atTop
  have hbot : Tendsto logisticWave atBot (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ ↦ (1 + Real.exp t)⁻¹) atBot (𝓝 ((1 + 0 : ℝ)⁻¹)) :=
      (tendsto_const_nhds.add Real.tendsto_exp_atBot).inv₀ (by norm_num)
    simpa [logisticWave_def] using h1
  have hS : IsPhasePlaneSpeed (fun u s ↦ (1 - 2 * u) * s / s) logisticPhaseSpeed := by
    have hS_cont : Continuous logisticPhaseSpeed := by
      rw [logisticPhaseSpeed_def]; fun_prop
    have hdS : ∀ u, HasDerivAt logisticPhaseSpeed (1 - 2 * u) u := fun u ↦ by
      have h0 : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 * (1 - u) + u * (0 - 1)) u :=
        (hasDerivAt_id u).mul ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u))
      have h1 : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 - 2 * u) u :=
        h0.congr_deriv (by ring)
      simpa [logisticPhaseSpeed_def] using h1
    have hderivS : deriv logisticPhaseSpeed = fun u ↦ 1 - 2 * u :=
      funext fun u ↦ (hdS u).deriv
    refine ⟨hS_cont.continuousOn, by norm_num [logisticPhaseSpeed_apply],
      by norm_num [logisticPhaseSpeed_apply], fun u hu ↦ ?_, ?_, ?_, fun u hu ↦ ?_⟩
    · rw [logisticPhaseSpeed_apply]; exact mul_pos hu.1 (sub_pos.mpr hu.2)
    · exact fun u _ ↦ (hdS u).differentiableAt.differentiableWithinAt
    · rw [hderivS]; exact Continuous.continuousOn (by fun_prop)
    · have hSpos : logisticPhaseSpeed u ≠ 0 := by
        rw [logisticPhaseSpeed_apply]; exact (mul_pos hu.1 (sub_pos.mpr hu.2)).ne'
      rw [(hdS u).deriv]
      exact (mul_div_cancel_right₀ (1 - 2 * u) hSpos).symm
  refine ⟨hS, hcd, hmem, hanti, hbot, htop, ?_, fun t ↦ by rw [hderiv1 t, neg_neg]⟩
  rw [logisticWave_apply, Real.exp_zero]; norm_num

/-- Concrete Helmholtz far-field witness: for `V(t) = (1 + exp (-t))⁻¹` and `Λ = 1`, solving
`V'' - V = h` gives `V → 1`, `V' → 0` at `+∞` and `V → 0`, `V' → 0` at `-∞`. -/
theorem exists_helmholtz_far_field_witness :
    let V : ℝ → ℝ := fun t ↦ (1 + Real.exp (-t))⁻¹
    let h : ℝ → ℝ := fun t ↦ deriv (deriv V) t - V t
    (ContDiff ℝ 2 V ∧ (∀ t, 1 ^ 2 * deriv (deriv V) t - V t = h t) ∧
      (∀ t, |V t| ≤ 1) ∧ (∀ t, |h t| ≤ 2) ∧
      Tendsto h atTop (𝓝 (-1)) ∧ Tendsto h atBot (𝓝 0)) ∧
      (Tendsto V atTop (𝓝 1) ∧ Tendsto (deriv V) atTop (𝓝 0) ∧
        Tendsto V atBot (𝓝 0) ∧ Tendsto (deriv V) atBot (𝓝 0)) := by
  intro V h
  have hV_eq : V = fun t ↦ logisticWave (-t) := funext fun t ↦ by
    rw [logisticWave_apply]
  obtain ⟨_, hcd_w, hw_mem, _, hw_bot, hw_top, _, hw_speed⟩ :=
    exists_logistic_phasePlane_witness
  have hw_parts := contDiff_two_parts hcd_w
  have hV_diff : Differentiable ℝ V := by
    rw [hV_eq]; exact hw_parts.1.comp differentiable_neg
  have hVd : deriv V = fun t ↦ -deriv logisticWave (-t) := funext fun t ↦ by
    rw [hV_eq]
    have hd := ((hw_parts.1 (-t)).hasDerivAt.comp t (hasDerivAt_neg t)).deriv
    simpa [Function.comp_def] using hd
  have hV'_diff : Differentiable ℝ (deriv V) := by
    rw [hVd]; exact (hw_parts.2.1.comp differentiable_neg).neg
  have hVdd : ∀ t, deriv (deriv V) t = deriv (deriv logisticWave) (-t) := fun t ↦ by
    rw [hVd]
    have hd := (((hw_parts.2.1 (-t)).hasDerivAt.comp t (hasDerivAt_neg t)).neg).deriv
    simpa [Function.comp_def] using hd
  have hV_cd : ContDiff ℝ 2 V := contDiff_two_of_parts hV_diff hV'_diff (by
    rw [funext hVdd]; exact hw_parts.2.2.comp continuous_neg)
  have hV_Ioo : ∀ t, V t ∈ Ioo (0 : ℝ) 1 := fun t ↦ by
    simpa [hV_eq] using hw_mem (-t)
  have hV_bdd : ∀ t, |V t| ≤ 1 := fun t ↦ by
    rw [abs_of_pos (hV_Ioo t).1]; exact (hV_Ioo t).2.le
  have hVd_eq : ∀ t, deriv V t = V t * (1 - V t) := fun t ↦ by
    rw [hVd, hV_eq]
    simpa [logisticPhaseSpeed_apply] using hw_speed (-t)
  have hVdd_eq : ∀ t, deriv (deriv V) t = (1 - 2 * V t) * deriv V t := fun t ↦ by
    have hd : HasDerivAt (fun x ↦ V x * (1 - V x))
        (deriv V t * (1 - V t) + V t * (0 - deriv V t)) t :=
      (hV_diff t).hasDerivAt.mul ((hasDerivAt_const t (1 : ℝ)).sub (hV_diff t).hasDerivAt)
    have hd' : HasDerivAt (deriv V) ((1 - 2 * V t) * deriv V t) t :=
      (hd.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ hVd_eq s)
    exact hd'.deriv
  have hh_bdd : ∀ t, |h t| ≤ 2 := fun t ↦ by
    have hVt := hV_Ioo t
    have hVd_nn : 0 ≤ deriv V t := by rw [hVd_eq t]; nlinarith [hVt.1, hVt.2]
    have hVd_le : deriv V t ≤ 1 := by rw [hVd_eq t]; nlinarith [hVt.1, hVt.2]
    have hVdd_abs : |deriv (deriv V) t| ≤ 1 := by
      rw [hVdd_eq t, abs_mul, abs_of_nonneg hVd_nn]
      have h12 : |1 - 2 * V t| ≤ 1 := abs_le.mpr ⟨by linarith [hVt.2], by linarith [hVt.1]⟩
      nlinarith
    have hh_t : |h t| ≤ |deriv (deriv V) t| + |V t| := by
      simpa [h] using abs_sub (deriv (deriv V) t) (V t)
    linarith [hV_bdd t]
  have hV_top : Tendsto V atTop (𝓝 1) := by
    simpa [hV_eq, Function.comp_def] using hw_bot.comp tendsto_neg_atTop_atBot
  have hV_bot : Tendsto V atBot (𝓝 0) := by
    simpa [hV_eq, Function.comp_def] using hw_top.comp tendsto_neg_atBot_atTop
  have hVd_top : Tendsto (deriv V) atTop (𝓝 0) := by
    rw [funext hVd_eq]
    simpa using hV_top.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hV_top)
  have hVd_bot : Tendsto (deriv V) atBot (𝓝 0) := by
    rw [funext hVd_eq]
    simpa using hV_bot.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hV_bot)
  have hh_top : Tendsto h atTop (𝓝 (-1)) := by
    have hVdd_top : Tendsto (deriv (deriv V)) atTop (𝓝 0) := by
      rw [funext hVdd_eq]
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.mul hV_top)).mul hVd_top
    simpa [h] using hVdd_top.sub hV_top
  have hh_bot : Tendsto h atBot (𝓝 0) := by
    have hVdd_bot : Tendsto (deriv (deriv V)) atBot (𝓝 0) := by
      rw [funext hVdd_eq]
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.mul hV_bot)).mul hVd_bot
    simpa [h] using hVdd_bot.sub hV_bot
  have hres_top := tendsto_helmholtz_atTop (V := V) (h := h) zero_lt_one hV_cd
    (fun t ↦ by simp [h]) hV_bdd hh_bdd hh_top
  have hres_bot := tendsto_helmholtz_atBot (V := V) (h := h) zero_lt_one hV_cd
    (fun t ↦ by simp [h]) hV_bdd hh_bdd hh_bot
  exact ⟨⟨hV_cd, fun t ↦ by simp [h], hV_bdd, hh_bdd, hh_top, hh_bot⟩,
    by simpa using hres_top.1, hres_top.2, by simpa using hres_bot.1, hres_bot.2⟩

end Witnesses

end ODE

end

