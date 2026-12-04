/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.QuarticDissipative.Roots
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quartic Dissipative Scalar ODE: Time Integral, Global Forward Flow, and Uniqueness

Closed-form time integral, global forward ODE solution, affine-input parametric flow,
differentiability, and Grönwall uniqueness for the scalar quartic dissipative ODE
$$\frac{dT}{d\tau} = -K_4 T^4 - K_1 T + K_0 = -K_4 P(T), \qquad
  P(T) = T^4 + \frac{K_1}{K_4} T - \frac{K_0}{K_4},$$
for $K_4 > 0$, $K_0 > 0$ (including affine input $K_0 = K_0' + r \iota > 0$), and
$K_1 \in \mathbb{R}$, proved under standard Lean axioms:

1. **Closed-form time integral**: `ODE.quarticDissipativeTimeOfRoots` and
   `ODE.quarticDissipativeTime`, vanishing at `T = T₀`, cocycle additivity, exact
   `HasStrictDerivAt`/`HasDerivAt` equal to `-1 / (K₄ * P(T))`, continuity and strict
   monotonicity on `(-s₂, s₁)` and `(s₁, ∞)`, and divergence to `+∞` as `T → s₁±`.
2. **Global forward ODE flow**: `ODE.quarticDissipativeSol` and `ODE.quarticDissipativeFlow`,
   equilibrium invariance at `s₁`, initial value `T(0) = T₀`, closed-form inversion `τ(T(τ)) = τ`,
   invariant intervals `(s₁, T₀]`, `[T₀, s₁)`, and `(-s₂, ∞)`, exact `HasStrictDerivAt` and
   `HasDerivAt` on `[0, ∞)`, Grönwall uniqueness on `[0, ∞)`, global well-posedness, and the
   forward semigroup identity.

## Main declarations

* `ODE.quarticDissipativeTimeOfRoots`, `ODE.quarticDissipativeTimeOfRoots_def`,
  `ODE.quarticDissipativeTimeOfRoots_self`, `ODE.quarticDissipativeTimeOfRoots_add`,
  `ODE.hasStrictDerivAt_quarticDissipativeTimeOfRoots`
* `ODE.quarticDissipativeTime`, `ODE.quarticDissipativeTime_def`,
  `ODE.quarticDissipativeTime_self`, `ODE.quarticDissipativeTime_add`,
  `ODE.hasStrictDerivAt_quarticDissipativeTime`, `ODE.hasDerivAt_quarticDissipativeTime`,
  `ODE.continuousOn_quarticDissipativeTime_Ioi`, `ODE.continuousOn_quarticDissipativeTime_Ioo`,
  `ODE.strictAntiOn_quarticDissipativeTime_Ioi`, `ODE.strictMonoOn_quarticDissipativeTime_Ioo`,
  `ODE.tendsto_quarticDissipativeTime_nhdsGT_posRoot`,
  `ODE.tendsto_quarticDissipativeTime_nhdsLT_posRoot`
* `ODE.quarticDissipativeSol`, `ODE.quarticDissipativeSol_def`,
  `ODE.quarticDissipativeFlow`, `ODE.quarticDissipativeFlow_def`,
  `ODE.quarticDissipativeSol_posRoot`, `ODE.quarticDissipativeFlow_posRoot`,
  `ODE.quarticDissipativeSol_zero`, `ODE.quarticDissipativeFlow_zero`,
  `ODE.quarticDissipativeTime_quarticDissipativeSol`,
  `ODE.quarticDissipativeSol_mem_Ioc_of_gt`, `ODE.quarticDissipativeSol_mem_Ico_of_lt`,
  `ODE.quarticDissipativeSol_gt_negRoot`, `ODE.quarticDissipativeFlow_gt_negRoot`,
  `ODE.quarticDissipativeSol_eq_iff_quarticDissipativeTime_eq_of_gt`,
  `ODE.quarticDissipativeSol_eq_iff_quarticDissipativeTime_eq_of_lt`
* `ODE.hasStrictDerivAt_quarticDissipativeSol`, `ODE.hasDerivAt_quarticDissipativeSol`,
  `ODE.hasStrictDerivAt_quarticDissipativeFlow`, `ODE.hasDerivAt_quarticDissipativeFlow`,
  `ODE.eqOn_Ici_of_hasDerivWithinAt_quarticDissipativeODE`,
  `ODE.existsUnique_globalForward_quarticDissipativeODE`,
  `ODE.quarticDissipativeSol_add`, `ODE.quarticDissipativeFlow_add`

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace ODE

/-! ### 1. Closed-Form Time Integral, Derivative, Monotonicity, and Limits -/

section TimeIntegral

/-- Closed-form time integral `τ(T)` parameterized by `(K₄, s₁, s₂)` with `τ(T₀) = 0`. -/
def quarticDissipativeTimeOfRoots (K₄ s₁ s₂ T₀ T : ℝ) : ℝ :=
  let p := s₂ - s₁
  let q := s₁ ^ 2 - s₁ * s₂ + s₂ ^ 2
  let g₁ := 3 * s₁ ^ 2 - 2 * s₁ * s₂ + s₂ ^ 2
  let g₂ := s₁ ^ 2 - 2 * s₁ * s₂ + 3 * s₂ ^ 2
  let g₃ := 3 * s₁ ^ 2 - 2 * s₁ * s₂ + 3 * s₂ ^ 2
  (1 / K₄) * (
    -(1 / ((s₁ + s₂) * g₁)) * Real.log |(T - s₁) / (T₀ - s₁)| +
    (1 / ((s₁ + s₂) * g₂)) * Real.log ((T + s₂) / (T₀ + s₂)) +
    (p / (g₁ * g₂)) * Real.log ((T ^ 2 - p * T + q) / (T₀ ^ 2 - p * T₀ + q)) +
    (4 * s₁ * s₂ / (g₁ * g₂ * Real.sqrt g₃)) *
      (Real.arctan ((2 * T - p) / Real.sqrt g₃) -
       Real.arctan ((2 * T₀ - p) / Real.sqrt g₃)))

/-- Definitional unfolding of `ODE.quarticDissipativeTimeOfRoots`. -/
theorem quarticDissipativeTimeOfRoots_def (K₄ s₁ s₂ T₀ T : ℝ) :
    quarticDissipativeTimeOfRoots K₄ s₁ s₂ T₀ T =
      let p := s₂ - s₁
      let q := s₁ ^ 2 - s₁ * s₂ + s₂ ^ 2
      let g₁ := 3 * s₁ ^ 2 - 2 * s₁ * s₂ + s₂ ^ 2
      let g₂ := s₁ ^ 2 - 2 * s₁ * s₂ + 3 * s₂ ^ 2
      let g₃ := 3 * s₁ ^ 2 - 2 * s₁ * s₂ + 3 * s₂ ^ 2
      (1 / K₄) * (
        -(1 / ((s₁ + s₂) * g₁)) * Real.log |(T - s₁) / (T₀ - s₁)| +
        (1 / ((s₁ + s₂) * g₂)) * Real.log ((T + s₂) / (T₀ + s₂)) +
        (p / (g₁ * g₂)) * Real.log ((T ^ 2 - p * T + q) / (T₀ ^ 2 - p * T₀ + q)) +
        (4 * s₁ * s₂ / (g₁ * g₂ * Real.sqrt g₃)) *
          (Real.arctan ((2 * T - p) / Real.sqrt g₃) -
           Real.arctan ((2 * T₀ - p) / Real.sqrt g₃))) := by rfl

/-- At `T = T₀`, `ODE.quarticDissipativeTimeOfRoots` vanishes identically. -/
@[simp, grind =]
theorem quarticDissipativeTimeOfRoots_self (K₄ s₁ s₂ T₀ : ℝ) :
    quarticDissipativeTimeOfRoots K₄ s₁ s₂ T₀ T₀ = 0 := by
  rw [quarticDissipativeTimeOfRoots_def]
  have hlog : ∀ x : ℝ, Real.log (x / x) = 0 := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx <;> simp [*]
  simp [Real.log_abs, hlog]

/-- Cocycle additivity of `ODE.quarticDissipativeTimeOfRoots`. -/
theorem quarticDissipativeTimeOfRoots_add {s₁ s₂ T₀ T₁ T₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hT₀ : T₀ ≠ s₁) (hT₁ : T₁ ≠ s₁) (hT₂ : T₂ ≠ s₁)
    (hT₀' : -s₂ < T₀) (hT₁' : -s₂ < T₁) (hT₂' : -s₂ < T₂) (K₄ : ℝ) :
    quarticDissipativeTimeOfRoots K₄ s₁ s₂ T₀ T₁ +
        quarticDissipativeTimeOfRoots K₄ s₁ s₂ T₁ T₂ =
      quarticDissipativeTimeOfRoots K₄ s₁ s₂ T₀ T₂ := by
  let p := s₂ - s₁; let q := s₁ ^ 2 - s₁ * s₂ + s₂ ^ 2
  obtain ⟨-, -, -, -, -, -, hquad⟩ := quarticDissipative_quad_pos_identities hs₁ hs₂
  have h1 : Real.log |(T₁ - s₁) / (T₀ - s₁)| + Real.log |(T₂ - s₁) / (T₁ - s₁)| =
      Real.log |(T₂ - s₁) / (T₀ - s₁)| := by
    rw [Real.log_abs, Real.log_abs, Real.log_abs, ← Real.log_mul
      (div_ne_zero (sub_ne_zero.mpr hT₁) (sub_ne_zero.mpr hT₀))
      (div_ne_zero (sub_ne_zero.mpr hT₂) (sub_ne_zero.mpr hT₁))]
    congr 1; field_simp [sub_ne_zero.mpr hT₀, sub_ne_zero.mpr hT₁]
  have h2 : Real.log ((T₁ + s₂) / (T₀ + s₂)) + Real.log ((T₂ + s₂) / (T₁ + s₂)) =
      Real.log ((T₂ + s₂) / (T₀ + s₂)) := by
    rw [← Real.log_mul (div_ne_zero (by linarith) (by linarith))
      (div_ne_zero (by linarith) (by linarith))]
    congr 1; field_simp [(by linarith : T₀ + s₂ ≠ 0), (by linarith : T₁ + s₂ ≠ 0)]
  have hq₀ : T₀ ^ 2 - p * T₀ + q ≠ 0 := (hquad T₀).ne'
  have hq₁ : T₁ ^ 2 - p * T₁ + q ≠ 0 := (hquad T₁).ne'
  have hq₂ : T₂ ^ 2 - p * T₂ + q ≠ 0 := (hquad T₂).ne'
  have h3 : Real.log ((T₁ ^ 2 - p * T₁ + q) / (T₀ ^ 2 - p * T₀ + q)) +
      Real.log ((T₂ ^ 2 - p * T₂ + q) / (T₁ ^ 2 - p * T₁ + q)) =
      Real.log ((T₂ ^ 2 - p * T₂ + q) / (T₀ ^ 2 - p * T₀ + q)) := by
    rw [← Real.log_mul (div_ne_zero hq₁ hq₀) (div_ne_zero hq₂ hq₁)]
    congr 1
    rw [mul_comm, div_mul_div_cancel₀ hq₁]
  rw [quarticDissipativeTimeOfRoots_def, quarticDissipativeTimeOfRoots_def,
    quarticDissipativeTimeOfRoots_def]
  dsimp only
  linear_combination
    -(1 / K₄) * (1 / ((s₁ + s₂) * (3 * s₁ ^ 2 - 2 * s₁ * s₂ + s₂ ^ 2))) * h1 +
    (1 / K₄) * (1 / ((s₁ + s₂) * (s₁ ^ 2 - 2 * s₁ * s₂ + 3 * s₂ ^ 2))) * h2 +
    (1 / K₄) * (p / ((3 * s₁ ^ 2 - 2 * s₁ * s₂ + s₂ ^ 2) *
      (s₁ ^ 2 - 2 * s₁ * s₂ + 3 * s₂ ^ 2))) * h3

private lemma hasStrictDerivAt_log_div_const {f : ℝ → ℝ} {f' c T : ℝ}
    (hf : HasStrictDerivAt f f' T) (hfT : f T ≠ 0) (hc : c ≠ 0) :
    HasStrictDerivAt (fun x ↦ Real.log (f x / c)) (f' / f T) T := by
  have hfn : (fun x ↦ Real.log (f x / c)) = fun x ↦ Real.log (f x * c⁻¹) := by
    ext x; rw [div_eq_mul_inv]
  rw [hfn]
  refine ((Real.hasStrictDerivAt_log (mul_ne_zero hfT (inv_ne_zero hc))).comp T
    (hf.mul_const c⁻¹)).congr_deriv ?_
  field_simp [hfT, hc]

/-- Exact strict derivative of `quarticDissipativeTimeOfRoots` away from `s₁` and `-s₂`. -/
theorem hasStrictDerivAt_quarticDissipativeTimeOfRoots {K₄ s₁ s₂ T₀ T : ℝ} (hK₄ : 0 < K₄)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hT₀ : T₀ ≠ s₁) (hT₀' : -s₂ < T₀)
    (hT : T ≠ s₁) (hT' : -s₂ < T) :
    HasStrictDerivAt (fun x : ℝ ↦ quarticDissipativeTimeOfRoots K₄ s₁ s₂ T₀ x)
      (-1 / (K₄ * ((T - s₁) * (T + s₂) * (T ^ 2 - (s₂ - s₁) * T +
        (s₁ ^ 2 - s₁ * s₂ + s₂ ^ 2))))) T := by
  let p := s₂ - s₁; let q := s₁ ^ 2 - s₁ * s₂ + s₂ ^ 2
  let g₁ := 3 * s₁ ^ 2 - 2 * s₁ * s₂ + s₂ ^ 2
  let g₂ := s₁ ^ 2 - 2 * s₁ * s₂ + 3 * s₂ ^ 2
  let g₃ := 3 * s₁ ^ 2 - 2 * s₁ * s₂ + 3 * s₂ ^ 2
  obtain ⟨-, hg₁, hg₂, hg₃, hg₃_eq, -, hquad⟩ := quarticDissipative_quad_pos_identities hs₁ hs₂
  have hlog1 : HasStrictDerivAt (fun x ↦ Real.log |(x - s₁) / (T₀ - s₁)|) (1 / (T - s₁)) T := by
    have hfn : (fun x ↦ Real.log |(x - s₁) / (T₀ - s₁)|) =
        fun x ↦ Real.log ((x - s₁) / (T₀ - s₁)) := by ext x; exact Real.log_abs _
    rw [hfn]
    exact hasStrictDerivAt_log_div_const ((hasStrictDerivAt_id T).sub_const s₁)
      (sub_ne_zero.mpr hT) (sub_ne_zero.mpr hT₀)
  have hlog2 := hasStrictDerivAt_log_div_const ((hasStrictDerivAt_id T).add_const s₂)
    (by linarith : T + s₂ ≠ 0) (by linarith : T₀ + s₂ ≠ 0)
  have hquad_d : HasStrictDerivAt (fun x ↦ x ^ 2 - p * x + q) (2 * T - p) T := by
    simpa [two_mul] using
      (((hasStrictDerivAt_pow 2 T).sub ((hasStrictDerivAt_id T).const_mul p)).add_const
        q).congr_deriv (by ring)
  have hlog3 := hasStrictDerivAt_log_div_const hquad_d (hquad T).ne' (hquad T₀).ne'
  have harctan : HasStrictDerivAt
      (fun x ↦ Real.arctan ((2 * x - p) / Real.sqrt g₃) -
        Real.arctan ((2 * T₀ - p) / Real.sqrt g₃))
      (1 / (1 + ((2 * T - p) / Real.sqrt g₃) ^ 2) * (2 / Real.sqrt g₃)) T := by
    have hfn : (fun x ↦ Real.arctan ((2 * x - p) / Real.sqrt g₃) -
          Real.arctan ((2 * T₀ - p) / Real.sqrt g₃)) =
        fun x ↦ Real.arctan ((2 * x - p) * (Real.sqrt g₃)⁻¹) -
          Real.arctan ((2 * T₀ - p) / Real.sqrt g₃) := by
      ext x; rw [div_eq_mul_inv]
    rw [hfn]
    have hsub : HasStrictDerivAt (fun x : ℝ ↦ 2 * x - p) (2 * 1) T :=
      ((hasStrictDerivAt_id T).const_mul 2).sub_const p
    have harc : HasStrictDerivAt
        (fun x : ℝ ↦ Real.arctan ((2 * x - p) * (Real.sqrt g₃)⁻¹) -
          Real.arctan ((2 * T₀ - p) / Real.sqrt g₃))
        (1 / (1 + ((2 * T - p) * (Real.sqrt g₃)⁻¹) ^ 2) * (2 * 1 * (Real.sqrt g₃)⁻¹)) T :=
      (hsub.mul_const _).arctan.sub_const _
    exact harc.congr_deriv (by simp [div_eq_mul_inv])
  have htot := ((((hlog1.const_mul (-(1 / ((s₁ + s₂) * g₁)))).add
      (hlog2.const_mul (1 / ((s₁ + s₂) * g₂)))).add
      (hlog3.const_mul (p / (g₁ * g₂)))).add
      (harctan.const_mul (4 * s₁ * s₂ / (g₁ * g₂ * Real.sqrt g₃)))).const_mul (1 / K₄)
  have heq_fn : (fun x ↦ quarticDissipativeTimeOfRoots K₄ s₁ s₂ T₀ x) =
      fun x ↦ (1 / K₄) * (-(1 / ((s₁ + s₂) * g₁)) * Real.log |(x - s₁) / (T₀ - s₁)| +
        (1 / ((s₁ + s₂) * g₂)) * Real.log ((x + s₂) / (T₀ + s₂)) +
        (p / (g₁ * g₂)) * Real.log ((x ^ 2 - p * x + q) / (T₀ ^ 2 - p * T₀ + q)) +
        (4 * s₁ * s₂ / (g₁ * g₂ * Real.sqrt g₃)) *
          (Real.arctan ((2 * x - p) / Real.sqrt g₃) -
           Real.arctan ((2 * T₀ - p) / Real.sqrt g₃))) := by
    ext x; rw [quarticDissipativeTimeOfRoots_def]
  rw [heq_fn]
  dsimp only [id_eq] at htot
  refine htot.congr_deriv ?_
  have hpf := quarticDissipative_partial_fraction_of_roots hs₁ hs₂ hT (by linarith)
  have hsqrt_sq : (Real.sqrt g₃) ^ 2 = g₃ := Real.sq_sqrt hg₃.le
  have hsqrt_ne : Real.sqrt g₃ ≠ 0 := (Real.sqrt_pos.mpr hg₃).ne'
  have harctan_s : (4 * s₁ * s₂ / (g₁ * g₂ * Real.sqrt g₃)) *
      (1 / (1 + ((2 * T - p) / Real.sqrt g₃) ^ 2) * (2 / Real.sqrt g₃)) =
      2 * s₁ * s₂ / (g₁ * g₂ * (T ^ 2 - p * T + q)) := by
    have hden : (Real.sqrt g₃) ^ 2 * (1 + ((2 * T - p) / Real.sqrt g₃) ^ 2) =
        4 * (T ^ 2 - p * T + q) := by
      rw [mul_add, mul_one, div_pow, mul_div_cancel₀ _ (by rw [hsqrt_sq]; exact hg₃.ne'),
        hsqrt_sq]
      dsimp only [p, q, g₃]
      ring
    calc (4 * s₁ * s₂ / (g₁ * g₂ * Real.sqrt g₃)) *
          (1 / (1 + ((2 * T - p) / Real.sqrt g₃) ^ 2) * (2 / Real.sqrt g₃))
        = (8 * s₁ * s₂) /
            (g₁ * g₂ * ((Real.sqrt g₃) ^ 2 * (1 + ((2 * T - p) / Real.sqrt g₃) ^ 2))) := by
          field_simp [hg₁.ne', hg₂.ne', hsqrt_ne, (by positivity :
            1 + ((2 * T - p) / Real.sqrt g₃) ^ 2 ≠ 0)]; ring
      _ = 2 * s₁ * s₂ / (g₁ * g₂ * (T ^ 2 - p * T + q)) := by
          rw [hden]; field_simp [hg₁.ne', hg₂.ne', (hquad T).ne']; ring
  rw [harctan_s]
  have hcomb : -(1 / ((s₁ + s₂) * g₁)) * (1 / (T - s₁)) +
      1 / ((s₁ + s₂) * g₂) * (1 / (T + s₂)) +
      p / (g₁ * g₂) * ((2 * T - p) / (T ^ 2 - p * T + q)) +
      2 * s₁ * s₂ / (g₁ * g₂ * (T ^ 2 - p * T + q)) =
      -(1 / ((T - s₁) * (T + s₂) * (T ^ 2 - p * T + q))) := by
    rw [hpf]
    field_simp [(add_pos hs₁ hs₂).ne', hg₁.ne', hg₂.ne', sub_ne_zero.mpr hT,
      (by linarith : T + s₂ ≠ 0), (hquad T).ne']; ring
  rw [hcomb]
  field_simp [hK₄.ne', sub_ne_zero.mpr hT, (by linarith : T + s₂ ≠ 0), (hquad T).ne']
  dsimp only [p, q]
  ring

/-- Closed-form time integral `τ(T)` for parameters `(K₄, K₁, K₀)` and initial state `T₀`. -/
def quarticDissipativeTime (K₄ K₁ K₀ T₀ T : ℝ) : ℝ :=
  quarticDissipativeTimeOfRoots K₄ (quarticDissipativePosRoot K₄ K₁ K₀)
    (quarticDissipativeNegRootMag K₄ K₁ K₀) T₀ T

/-- Definitional unfolding of `ODE.quarticDissipativeTime`. -/
theorem quarticDissipativeTime_def (K₄ K₁ K₀ T₀ T : ℝ) :
    quarticDissipativeTime K₄ K₁ K₀ T₀ T =
      quarticDissipativeTimeOfRoots K₄ (quarticDissipativePosRoot K₄ K₁ K₀)
        (quarticDissipativeNegRootMag K₄ K₁ K₀) T₀ T := by rfl

/-- At `T = T₀`, `ODE.quarticDissipativeTime` vanishes identically. -/
@[simp, grind =]
theorem quarticDissipativeTime_self (K₄ K₁ K₀ T₀ : ℝ) :
    quarticDissipativeTime K₄ K₁ K₀ T₀ T₀ = 0 :=
  quarticDissipativeTimeOfRoots_self _ _ _ _

/-- Cocycle additivity of `ODE.quarticDissipativeTime`. -/
theorem quarticDissipativeTime_add {K₄ K₀ T₀ T₁ T₂ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀) (K₁ : ℝ)
    (hT₀ : T₀ ≠ quarticDissipativePosRoot K₄ K₁ K₀)
    (hT₁ : T₁ ≠ quarticDissipativePosRoot K₄ K₁ K₀)
    (hT₂ : T₂ ≠ quarticDissipativePosRoot K₄ K₁ K₀)
    (hT₀' : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀)
    (hT₁' : quarticDissipativeNegRoot K₄ K₁ K₀ < T₁)
    (hT₂' : quarticDissipativeNegRoot K₄ K₁ K₀ < T₂) :
    quarticDissipativeTime K₄ K₁ K₀ T₀ T₁ + quarticDissipativeTime K₄ K₁ K₀ T₁ T₂ =
      quarticDissipativeTime K₄ K₁ K₀ T₀ T₂ := by
  have hng : ∀ x, quarticDissipativeNegRoot K₄ K₁ K₀ < x →
      -quarticDissipativeNegRootMag K₄ K₁ K₀ < x := fun x hx ↦ by
    rwa [quarticDissipativeNegRootMag_def, neg_neg]
  rw [quarticDissipativeTime_def, quarticDissipativeTime_def, quarticDissipativeTime_def]
  exact quarticDissipativeTimeOfRoots_add (quarticDissipativePosRoot_pos hK₄ hK₀ K₁)
    (quarticDissipativeNegRootMag_pos hK₄ hK₀ K₁) hT₀ hT₁ hT₂ (hng T₀ hT₀') (hng T₁ hT₁')
    (hng T₂ hT₂') K₄

/-- Strict derivative of `quarticDissipativeTime K₄ K₁ K₀ T₀` equals `-1 / (K₄ * P(T))`. -/
theorem hasStrictDerivAt_quarticDissipativeTime {K₄ K₀ T₀ T : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ : ℝ) (hT₀ : T₀ ≠ quarticDissipativePosRoot K₄ K₁ K₀)
    (hT₀' : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀)
    (hT : T ≠ quarticDissipativePosRoot K₄ K₁ K₀)
    (hT' : quarticDissipativeNegRoot K₄ K₁ K₀ < T) :
    HasStrictDerivAt (quarticDissipativeTime K₄ K₁ K₀ T₀)
      (-1 / (K₄ * (quarticDissipativePoly K₄ K₁ K₀).eval T)) T := by
  have hng : ∀ x, quarticDissipativeNegRoot K₄ K₁ K₀ < x →
      -quarticDissipativeNegRootMag K₄ K₁ K₀ < x := fun x hx ↦ by
    rwa [quarticDissipativeNegRootMag_def, neg_neg]
  have hfn : quarticDissipativeTime K₄ K₁ K₀ T₀ =
      quarticDissipativeTimeOfRoots K₄ (quarticDissipativePosRoot K₄ K₁ K₀)
        (quarticDissipativeNegRootMag K₄ K₁ K₀) T₀ := by
    ext x; exact quarticDissipativeTime_def K₄ K₁ K₀ T₀ x
  rw [hfn, eval_quarticDissipativePoly_eq_factor hK₄ hK₀ K₁ T]
  exact hasStrictDerivAt_quarticDissipativeTimeOfRoots hK₄
    (quarticDissipativePosRoot_pos hK₄ hK₀ K₁) (quarticDissipativeNegRootMag_pos hK₄ hK₀ K₁)
    hT₀ (hng T₀ hT₀') hT (hng T hT')

/-- Derivative of `quarticDissipativeTime K₄ K₁ K₀ T₀` equals `-1 / (K₄ * P(T))`. -/
theorem hasDerivAt_quarticDissipativeTime {K₄ K₀ T₀ T : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ : ℝ) (hT₀ : T₀ ≠ quarticDissipativePosRoot K₄ K₁ K₀)
    (hT₀' : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀)
    (hT : T ≠ quarticDissipativePosRoot K₄ K₁ K₀)
    (hT' : quarticDissipativeNegRoot K₄ K₁ K₀ < T) :
    HasDerivAt (quarticDissipativeTime K₄ K₁ K₀ T₀)
      (-1 / (K₄ * (quarticDissipativePoly K₄ K₁ K₀).eval T)) T :=
  (hasStrictDerivAt_quarticDissipativeTime hK₄ hK₀ K₁ hT₀ hT₀' hT hT').hasDerivAt

/-- Continuity of `quarticDissipativeTime K₄ K₁ K₀ T₀` on `(s₁, ∞)`. -/
theorem continuousOn_quarticDissipativeTime_Ioi {K₄ K₀ T₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ : ℝ) (hT₀ : T₀ ≠ quarticDissipativePosRoot K₄ K₁ K₀)
    (hT₀' : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀) :
    ContinuousOn (quarticDissipativeTime K₄ K₁ K₀ T₀)
      (Ioi (quarticDissipativePosRoot K₄ K₁ K₀)) := fun _ hT ↦
  (hasDerivAt_quarticDissipativeTime hK₄ hK₀ K₁ hT₀ hT₀' hT.ne'
    ((quarticDissipativeNegRoot_neg hK₄ hK₀ K₁).trans
      ((quarticDissipativePosRoot_pos hK₄ hK₀ K₁).trans hT))).continuousAt.continuousWithinAt

/-- Continuity of `quarticDissipativeTime K₄ K₁ K₀ T₀` on `(-s₂, s₁)`. -/
theorem continuousOn_quarticDissipativeTime_Ioo {K₄ K₀ T₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ : ℝ) (hT₀ : T₀ ≠ quarticDissipativePosRoot K₄ K₁ K₀)
    (hT₀' : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀) :
    ContinuousOn (quarticDissipativeTime K₄ K₁ K₀ T₀)
      (Ioo (quarticDissipativeNegRoot K₄ K₁ K₀) (quarticDissipativePosRoot K₄ K₁ K₀)) :=
  fun _ hT ↦ (hasDerivAt_quarticDissipativeTime hK₄ hK₀ K₁ hT₀ hT₀' hT.2.ne
    hT.1).continuousAt.continuousWithinAt

/-- Strict antitonicity of `quarticDissipativeTime K₄ K₁ K₀ T₀` on `(s₁, ∞)`. -/
theorem strictAntiOn_quarticDissipativeTime_Ioi {K₄ K₀ T₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ : ℝ) (hT₀ : T₀ ≠ quarticDissipativePosRoot K₄ K₁ K₀)
    (hT₀' : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀) :
    StrictAntiOn (quarticDissipativeTime K₄ K₁ K₀ T₀)
      (Ioi (quarticDissipativePosRoot K₄ K₁ K₀)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi _)
    (continuousOn_quarticDissipativeTime_Ioi hK₄ hK₀ K₁ hT₀ hT₀') fun T hT ↦ ?_
  rw [interior_Ioi] at hT
  have hd := hasDerivAt_quarticDissipativeTime hK₄ hK₀ K₁ hT₀ hT₀' hT.ne'
    ((quarticDissipativeNegRoot_neg hK₄ hK₀ K₁).trans
      ((quarticDissipativePosRoot_pos hK₄ hK₀ K₁).trans hT))
  rw [hd.deriv]
  exact div_neg_of_neg_of_pos (by norm_num)
    (mul_pos hK₄ (eval_quarticDissipativePoly_pos_of_posRoot_lt hK₄ hK₀ K₁ hT))

/-- Strict monotonicity of `quarticDissipativeTime K₄ K₁ K₀ T₀` on `(-s₂, s₁)`. -/
theorem strictMonoOn_quarticDissipativeTime_Ioo {K₄ K₀ T₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ : ℝ) (hT₀ : T₀ ≠ quarticDissipativePosRoot K₄ K₁ K₀)
    (hT₀' : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀) :
    StrictMonoOn (quarticDissipativeTime K₄ K₁ K₀ T₀)
      (Ioo (quarticDissipativeNegRoot K₄ K₁ K₀) (quarticDissipativePosRoot K₄ K₁ K₀)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (continuousOn_quarticDissipativeTime_Ioo hK₄ hK₀ K₁ hT₀ hT₀') fun T hT ↦ ?_
  rw [interior_Ioo] at hT
  rw [(hasDerivAt_quarticDissipativeTime hK₄ hK₀ K₁ hT₀ hT₀' hT.2.ne hT.1).deriv]
  exact div_pos_of_neg_of_neg (by norm_num)
    (mul_neg_of_pos_of_neg hK₄ (eval_quarticDissipativePoly_neg_of_Ioo hK₄ hK₀ K₁ hT.1 hT.2))

private lemma tendsto_quarticDissipativeTime_nhdsNE_posRoot {K₄ K₀ T₀ : ℝ} (hK₄ : 0 < K₄)
    (hK₀ : 0 < K₀) (K₁ : ℝ) (hT₀ : T₀ ≠ quarticDissipativePosRoot K₄ K₁ K₀)
    (hT₀' : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀) :
    Tendsto (quarticDissipativeTime K₄ K₁ K₀ T₀)
      (𝓝[≠] (quarticDissipativePosRoot K₄ K₁ K₀)) atTop := by
  let s₁ := quarticDissipativePosRoot K₄ K₁ K₀
  let s₂ := quarticDissipativeNegRootMag K₄ K₁ K₀
  let p := s₂ - s₁; let q := s₁ ^ 2 - s₁ * s₂ + s₂ ^ 2
  let g₁ := 3 * s₁ ^ 2 - 2 * s₁ * s₂ + s₂ ^ 2
  let g₂ := s₁ ^ 2 - 2 * s₁ * s₂ + 3 * s₂ ^ 2
  let g₃ := 3 * s₁ ^ 2 - 2 * s₁ * s₂ + 3 * s₂ ^ 2
  have hs₁ := quarticDissipativePosRoot_pos hK₄ hK₀ K₁
  have hs₂ := quarticDissipativeNegRootMag_pos hK₄ hK₀ K₁
  obtain ⟨-, hg₁, hg₂, hg₃, -, -, hquad⟩ := quarticDissipative_quad_pos_identities hs₁ hs₂
  have hT₀s₂ : 0 < T₀ + s₂ := by
    have : s₂ = -quarticDissipativeNegRoot K₄ K₁ K₀ := quarticDissipativeNegRootMag_def _ _ _
    linarith
  have hcoeff : -(1 / K₄ * (1 / ((s₁ + s₂) * g₁))) < 0 := by
    have : 0 < 1 / K₄ * (1 / ((s₁ + s₂) * g₁)) := by positivity
    linarith
  have hterm1 : Tendsto (fun x : ℝ ↦
      -(1 / K₄ * (1 / ((s₁ + s₂) * g₁))) * Real.log |(x - s₁) / (T₀ - s₁)|)
      (𝓝[≠] s₁) atTop := by
    have hsub : Tendsto (fun x : ℝ ↦ (x - s₁) / (T₀ - s₁)) (𝓝[≠] s₁) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun x : ℝ ↦ (x - s₁) / (T₀ - s₁)) := by fun_prop
        simpa using (hc.continuousAt (x := s₁)).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact div_ne_zero (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hT₀)
    simp_rw [Real.log_abs]
    exact Tendsto.const_mul_atBot_of_neg hcoeff (Real.tendsto_log_nhdsNE_zero.comp hsub)
  have h1 : (s₁ + s₂) / (T₀ + s₂) ≠ 0 := div_ne_zero (add_pos hs₁ hs₂).ne' hT₀s₂.ne'
  have h2 : (s₁ ^ 2 - p * s₁ + q) / (T₀ ^ 2 - p * T₀ + q) ≠ 0 :=
    div_ne_zero (hquad s₁).ne' (hquad T₀).ne'
  have hrest : ContinuousAt (fun x : ℝ ↦
      (1 / K₄) * ((1 / ((s₁ + s₂) * g₂)) * Real.log ((x + s₂) / (T₀ + s₂)) +
        (p / (g₁ * g₂)) * Real.log ((x ^ 2 - p * x + q) / (T₀ ^ 2 - p * T₀ + q)) +
        (4 * s₁ * s₂ / (g₁ * g₂ * Real.sqrt g₃)) *
          (Real.arctan ((2 * x - p) / Real.sqrt g₃) -
           Real.arctan ((2 * T₀ - p) / Real.sqrt g₃)))) s₁ := by
    fun_prop (disch := assumption)
  have hsplit : quarticDissipativeTime K₄ K₁ K₀ T₀ =
      fun x ↦ -(1 / K₄ * (1 / ((s₁ + s₂) * g₁))) * Real.log |(x - s₁) / (T₀ - s₁)| +
        (1 / K₄) * ((1 / ((s₁ + s₂) * g₂)) * Real.log ((x + s₂) / (T₀ + s₂)) +
          (p / (g₁ * g₂)) * Real.log ((x ^ 2 - p * x + q) / (T₀ ^ 2 - p * T₀ + q)) +
          (4 * s₁ * s₂ / (g₁ * g₂ * Real.sqrt g₃)) *
            (Real.arctan ((2 * x - p) / Real.sqrt g₃) -
             Real.arctan ((2 * T₀ - p) / Real.sqrt g₃))) := by
    ext x; rw [quarticDissipativeTime_def, quarticDissipativeTimeOfRoots_def]; dsimp only; ring
  rw [hsplit]
  exact hterm1.atTop_add (hrest.tendsto.mono_left nhdsWithin_le_nhds)

/-- Divergence `τ(T) → +∞` as `T → s₁⁺`. -/
theorem tendsto_quarticDissipativeTime_nhdsGT_posRoot {K₄ K₀ T₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ : ℝ) (hT₀ : T₀ ≠ quarticDissipativePosRoot K₄ K₁ K₀)
    (hT₀' : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀) :
    Tendsto (quarticDissipativeTime K₄ K₁ K₀ T₀)
      (𝓝[>] (quarticDissipativePosRoot K₄ K₁ K₀)) atTop :=
  (tendsto_quarticDissipativeTime_nhdsNE_posRoot hK₄ hK₀ K₁ hT₀ hT₀').mono_left
    (nhdsWithin_mono _ fun _ hx ↦ ne_of_gt hx)

/-- Divergence `τ(T) → +∞` as `T → s₁⁻`. -/
theorem tendsto_quarticDissipativeTime_nhdsLT_posRoot {K₄ K₀ T₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ : ℝ) (hT₀ : T₀ ≠ quarticDissipativePosRoot K₄ K₁ K₀)
    (hT₀' : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀) :
    Tendsto (quarticDissipativeTime K₄ K₁ K₀ T₀)
      (𝓝[<] (quarticDissipativePosRoot K₄ K₁ K₀)) atTop :=
  (tendsto_quarticDissipativeTime_nhdsNE_posRoot hK₄ hK₀ K₁ hT₀ hT₀').mono_left
    (nhdsWithin_mono _ fun _ hx ↦ ne_of_lt hx)

end TimeIntegral

/-! ### 2. Global Forward ODE Flow, Inversion, Uniqueness, and Semigroup -/

section GlobalFlow

private lemma existsUnique_inv_time_gt {K₄ K₀ T₀ τ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀) (K₁ : ℝ)
    (hT₀ : quarticDissipativePosRoot K₄ K₁ K₀ < T₀)
    (hτ : quarticDissipativeTime K₄ K₁ K₀ T₀ (T₀ + 1) < τ) :
    ∃! T : ℝ, quarticDissipativePosRoot K₄ K₁ K₀ < T ∧
      quarticDissipativeTime K₄ K₁ K₀ T₀ T = τ := by
  have hT₀_neg : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀ :=
    (quarticDissipativeNegRoot_neg hK₄ hK₀ K₁).trans
      ((quarticDissipativePosRoot_pos hK₄ hK₀ K₁).trans hT₀)
  obtain ⟨a, ha_gt, ha_Ioo⟩ := (((tendsto_quarticDissipativeTime_nhdsGT_posRoot hK₄ hK₀ K₁
    hT₀.ne' hT₀_neg).eventually (eventually_gt_atTop τ)).and (Ioo_mem_nhdsGT hT₀)).exists
  have hcont : ContinuousOn (quarticDissipativeTime K₄ K₁ K₀ T₀) (Icc a (T₀ + 1)) :=
    (continuousOn_quarticDissipativeTime_Ioi hK₄ hK₀ K₁ hT₀.ne' hT₀_neg).mono
      fun _ hx ↦ ha_Ioo.1.trans_le hx.1
  obtain ⟨T, hT_mem, hT_eq⟩ := intermediate_value_Icc' (ha_Ioo.2.trans (by linarith)).le hcont
    ⟨hτ.le, ha_gt.le⟩
  exact ⟨T, ⟨ha_Ioo.1.trans_le hT_mem.1, hT_eq⟩, fun T' ⟨hT'_gt, hT'_eq⟩ ↦
    (strictAntiOn_quarticDissipativeTime_Ioi hK₄ hK₀ K₁ hT₀.ne' hT₀_neg).injOn
      hT'_gt (ha_Ioo.1.trans_le hT_mem.1) (hT'_eq.trans hT_eq.symm)⟩

private lemma existsUnique_inv_time_lt {K₄ K₀ T₀ τ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀) (K₁ : ℝ)
    (hT₀_lo : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀)
    (hT₀_hi : T₀ < quarticDissipativePosRoot K₄ K₁ K₀)
    (hτ : quarticDissipativeTime K₄ K₁ K₀ T₀
        ((quarticDissipativeNegRoot K₄ K₁ K₀ + T₀) / 2) < τ) :
    ∃! T : ℝ, quarticDissipativeNegRoot K₄ K₁ K₀ < T ∧ T < quarticDissipativePosRoot K₄ K₁ K₀ ∧
      quarticDissipativeTime K₄ K₁ K₀ T₀ T = τ := by
  let T₁ := (quarticDissipativeNegRoot K₄ K₁ K₀ + T₀) / 2
  obtain ⟨b, hb_gt, hb_Ioo⟩ := (((tendsto_quarticDissipativeTime_nhdsLT_posRoot hK₄ hK₀ K₁
    hT₀_hi.ne hT₀_lo).eventually (eventually_gt_atTop τ)).and (Ioo_mem_nhdsLT hT₀_hi)).exists
  have hcont : ContinuousOn (quarticDissipativeTime K₄ K₁ K₀ T₀) (Icc T₁ b) :=
    (continuousOn_quarticDissipativeTime_Ioo hK₄ hK₀ K₁ hT₀_hi.ne hT₀_lo).mono
      fun _ hx ↦ ⟨(by dsimp [T₁]; linarith :
        quarticDissipativeNegRoot K₄ K₁ K₀ < T₁).trans_le hx.1, hx.2.trans_lt hb_Ioo.2⟩
  obtain ⟨T, hT_mem, hT_eq⟩ := intermediate_value_Icc
    ((by dsimp [T₁]; linarith : T₁ < T₀).trans hb_Ioo.1).le hcont ⟨hτ.le, hb_gt.le⟩
  have hlo : quarticDissipativeNegRoot K₄ K₁ K₀ < T :=
    (by dsimp [T₁]; linarith : quarticDissipativeNegRoot K₄ K₁ K₀ < T₁).trans_le hT_mem.1
  exact ⟨T, ⟨hlo, hT_mem.2.trans_lt hb_Ioo.2, hT_eq⟩, fun T' ⟨hT'_lo, hT'_hi, hT'_eq⟩ ↦
    (strictMonoOn_quarticDissipativeTime_Ioo hK₄ hK₀ K₁ hT₀_hi.ne hT₀_lo).injOn
      ⟨hT'_lo, hT'_hi⟩ ⟨hlo, hT_mem.2.trans_lt hb_Ioo.2⟩ (hT'_eq.trans hT_eq.symm)⟩

/-- Global forward solution `T(τ)` of `dT/dτ = -K₄ T^4 - K₁ T + K₀` with `T(0) = T₀`. -/
def quarticDissipativeSol (K₄ K₁ K₀ T₀ τ : ℝ) : ℝ :=
  @dite ℝ (0 < K₄ ∧ 0 < K₀ ∧ quarticDissipativeNegRoot K₄ K₁ K₀ < T₀)
    (Classical.propDecidable _)
    (fun _ ↦
      @dite ℝ (quarticDissipativePosRoot K₄ K₁ K₀ < T₀) (Classical.propDecidable _)
        (fun _ ↦
          @dite ℝ (quarticDissipativeTime K₄ K₁ K₀ T₀ (T₀ + 1) < τ)
            (Classical.propDecidable _)
            (fun _ ↦
              Classical.epsilon fun T : ℝ ↦
                quarticDissipativePosRoot K₄ K₁ K₀ < T ∧
                  quarticDissipativeTime K₄ K₁ K₀ T₀ T = τ)
            (fun _ ↦ T₀))
        (fun _ ↦
          @dite ℝ (T₀ < quarticDissipativePosRoot K₄ K₁ K₀) (Classical.propDecidable _)
            (fun _ ↦
              @dite ℝ (quarticDissipativeTime K₄ K₁ K₀ T₀
                  ((quarticDissipativeNegRoot K₄ K₁ K₀ + T₀) / 2) < τ)
                (Classical.propDecidable _)
                (fun _ ↦
                  Classical.epsilon fun T : ℝ ↦
                    quarticDissipativeNegRoot K₄ K₁ K₀ < T ∧
                      T < quarticDissipativePosRoot K₄ K₁ K₀ ∧
                      quarticDissipativeTime K₄ K₁ K₀ T₀ T = τ)
                (fun _ ↦ T₀))
            (fun _ ↦ quarticDissipativePosRoot K₄ K₁ K₀)))
    (fun _ ↦ T₀)

/-- Definitional unfolding of `ODE.quarticDissipativeSol`. -/
theorem quarticDissipativeSol_def (K₄ K₁ K₀ T₀ τ : ℝ) :
    quarticDissipativeSol K₄ K₁ K₀ T₀ τ =
      @dite ℝ (0 < K₄ ∧ 0 < K₀ ∧ quarticDissipativeNegRoot K₄ K₁ K₀ < T₀)
        (Classical.propDecidable _)
        (fun _ ↦
          @dite ℝ (quarticDissipativePosRoot K₄ K₁ K₀ < T₀) (Classical.propDecidable _)
            (fun _ ↦
              @dite ℝ (quarticDissipativeTime K₄ K₁ K₀ T₀ (T₀ + 1) < τ)
                (Classical.propDecidable _)
                (fun _ ↦
                  Classical.epsilon fun T : ℝ ↦
                    quarticDissipativePosRoot K₄ K₁ K₀ < T ∧
                      quarticDissipativeTime K₄ K₁ K₀ T₀ T = τ)
                (fun _ ↦ T₀))
            (fun _ ↦
              @dite ℝ (T₀ < quarticDissipativePosRoot K₄ K₁ K₀) (Classical.propDecidable _)
                (fun _ ↦
                  @dite ℝ (quarticDissipativeTime K₄ K₁ K₀ T₀
                      ((quarticDissipativeNegRoot K₄ K₁ K₀ + T₀) / 2) < τ)
                    (Classical.propDecidable _)
                    (fun _ ↦
                      Classical.epsilon fun T : ℝ ↦
                        quarticDissipativeNegRoot K₄ K₁ K₀ < T ∧
                          T < quarticDissipativePosRoot K₄ K₁ K₀ ∧
                          quarticDissipativeTime K₄ K₁ K₀ T₀ T = τ)
                    (fun _ ↦ T₀))
                (fun _ ↦ quarticDissipativePosRoot K₄ K₁ K₀)))
        (fun _ ↦ T₀) := by rfl

/-- Affine-input global forward quartic dissipative ODE flow:
`ODE.quarticDissipativeFlow K₄ K₁ K₀' r Δ T₀ ι = T(Δ)` for `K₀ = K₀' + r * ι`. -/
def quarticDissipativeFlow (K₄ K₁ K₀' r Δ T₀ ι : ℝ) : ℝ :=
  quarticDissipativeSol K₄ K₁ (K₀' + r * ι) T₀ Δ

/-- Definitional unfolding of `ODE.quarticDissipativeFlow`. -/
theorem quarticDissipativeFlow_def (K₄ K₁ K₀' r Δ T₀ ι : ℝ) :
    quarticDissipativeFlow K₄ K₁ K₀' r Δ T₀ ι =
      quarticDissipativeSol K₄ K₁ (K₀' + r * ι) T₀ Δ := by rfl

private lemma time_gt_neg_at_succ {K₄ K₀ T₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀) (K₁ : ℝ)
    (hT₀ : quarticDissipativePosRoot K₄ K₁ K₀ < T₀) :
    quarticDissipativeTime K₄ K₁ K₀ T₀ (T₀ + 1) < 0 := by
  have hT₀_neg : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀ :=
    (quarticDissipativeNegRoot_neg hK₄ hK₀ K₁).trans
      ((quarticDissipativePosRoot_pos hK₄ hK₀ K₁).trans hT₀)
  simpa using strictAntiOn_quarticDissipativeTime_Ioi hK₄ hK₀ K₁ hT₀.ne' hT₀_neg
    hT₀ (by linarith : quarticDissipativePosRoot K₄ K₁ K₀ < T₀ + 1) (by linarith)

private lemma time_lt_neg_at_mid {K₄ K₀ T₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀) (K₁ : ℝ)
    (hT₀_lo : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀)
    (hT₀_hi : T₀ < quarticDissipativePosRoot K₄ K₁ K₀) :
    quarticDissipativeTime K₄ K₁ K₀ T₀ ((quarticDissipativeNegRoot K₄ K₁ K₀ + T₀) / 2) < 0 := by
  simpa using strictMonoOn_quarticDissipativeTime_Ioo hK₄ hK₀ K₁ hT₀_hi.ne hT₀_lo
    ⟨by linarith, by linarith⟩ ⟨hT₀_lo, hT₀_hi⟩ (by linarith)

private lemma sol_spec_gt {K₄ K₀ T₀ τ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀) (K₁ : ℝ)
    (hT₀ : quarticDissipativePosRoot K₄ K₁ K₀ < T₀)
    (hτ : quarticDissipativeTime K₄ K₁ K₀ T₀ (T₀ + 1) < τ) :
    quarticDissipativePosRoot K₄ K₁ K₀ < quarticDissipativeSol K₄ K₁ K₀ T₀ τ ∧
      quarticDissipativeTime K₄ K₁ K₀ T₀ (quarticDissipativeSol K₄ K₁ K₀ T₀ τ) = τ := by
  have hneg : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀ :=
    (quarticDissipativeNegRoot_neg hK₄ hK₀ K₁).trans
      ((quarticDissipativePosRoot_pos hK₄ hK₀ K₁).trans hT₀)
  dsimp only [quarticDissipativeSol]
  rw [dite_eq_left_of_eq_true (eq_true ⟨hK₄, hK₀, hneg⟩),
    dite_eq_left_of_eq_true (eq_true hT₀),
    dite_eq_left_of_eq_true (eq_true hτ)]
  exact Classical.epsilon_spec (existsUnique_inv_time_gt hK₄ hK₀ K₁ hT₀ hτ).exists

private lemma sol_spec_lt {K₄ K₀ T₀ τ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀) (K₁ : ℝ)
    (hT₀_lo : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀)
    (hT₀_hi : T₀ < quarticDissipativePosRoot K₄ K₁ K₀)
    (hτ : quarticDissipativeTime K₄ K₁ K₀ T₀
        ((quarticDissipativeNegRoot K₄ K₁ K₀ + T₀) / 2) < τ) :
    quarticDissipativeNegRoot K₄ K₁ K₀ < quarticDissipativeSol K₄ K₁ K₀ T₀ τ ∧
      quarticDissipativeSol K₄ K₁ K₀ T₀ τ < quarticDissipativePosRoot K₄ K₁ K₀ ∧
      quarticDissipativeTime K₄ K₁ K₀ T₀ (quarticDissipativeSol K₄ K₁ K₀ T₀ τ) = τ := by
  dsimp only [quarticDissipativeSol]
  rw [dite_eq_left_of_eq_true (eq_true ⟨hK₄, hK₀, hT₀_lo⟩),
    dite_eq_right_of_eq_false (eq_false (not_lt.mpr hT₀_hi.le)),
    dite_eq_left_of_eq_true (eq_true hT₀_hi),
    dite_eq_left_of_eq_true (eq_true hτ)]
  exact Classical.epsilon_spec (existsUnique_inv_time_lt hK₄ hK₀ K₁ hT₀_lo hT₀_hi hτ).exists

/-- Equilibrium invariance: starting at `T₀ = s₁`, the flow stays at `s₁`. -/
theorem quarticDissipativeSol_posRoot {K₄ K₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀) (K₁ τ : ℝ) :
    quarticDissipativeSol K₄ K₁ K₀ (quarticDissipativePosRoot K₄ K₁ K₀) τ =
      quarticDissipativePosRoot K₄ K₁ K₀ := by
  let s₁ := quarticDissipativePosRoot K₄ K₁ K₀
  have h1 : 0 < K₄ ∧ 0 < K₀ ∧ quarticDissipativeNegRoot K₄ K₁ K₀ < s₁ :=
    ⟨hK₄, hK₀, (quarticDissipativeNegRoot_neg hK₄ hK₀ K₁).trans
      (quarticDissipativePosRoot_pos hK₄ hK₀ K₁)⟩
  dsimp only [quarticDissipativeSol]
  rw [dite_eq_left_of_eq_true (eq_true h1),
    dite_eq_right_of_eq_false (eq_false (lt_irrefl s₁)),
    dite_eq_right_of_eq_false (eq_false (lt_irrefl s₁))]

/-- Equilibrium invariance for `ODE.quarticDissipativeFlow`. -/
theorem quarticDissipativeFlow_posRoot {K₄ K₀' r ι : ℝ} (hK₄ : 0 < K₄)
    (hK₀ : 0 < K₀' + r * ι) (K₁ Δ : ℝ) :
    quarticDissipativeFlow K₄ K₁ K₀' r Δ (quarticDissipativePosRoot K₄ K₁ (K₀' + r * ι)) ι =
      quarticDissipativePosRoot K₄ K₁ (K₀' + r * ι) := by
  rw [quarticDissipativeFlow_def]
  exact quarticDissipativeSol_posRoot hK₄ hK₀ K₁ Δ

/-- Initial-value condition `T(0) = T₀` for `T₀ > -s₂`. -/
theorem quarticDissipativeSol_zero {K₄ K₀ T₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀) (K₁ : ℝ)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀) :
    quarticDissipativeSol K₄ K₁ K₀ T₀ 0 = T₀ := by
  rcases lt_trichotomy T₀ (quarticDissipativePosRoot K₄ K₁ K₀) with hlt | rfl | hgt
  · obtain ⟨hlo, hhi, htime⟩ :=
      sol_spec_lt hK₄ hK₀ K₁ hT₀ hlt (time_lt_neg_at_mid hK₄ hK₀ K₁ hT₀ hlt)
    exact (strictMonoOn_quarticDissipativeTime_Ioo hK₄ hK₀ K₁ hlt.ne hT₀).injOn
      ⟨hlo, hhi⟩ ⟨hT₀, hlt⟩ (by simpa using htime)
  · exact quarticDissipativeSol_posRoot hK₄ hK₀ K₁ 0
  · obtain ⟨hhi, htime⟩ := sol_spec_gt hK₄ hK₀ K₁ hgt (time_gt_neg_at_succ hK₄ hK₀ K₁ hgt)
    exact (strictAntiOn_quarticDissipativeTime_Ioi hK₄ hK₀ K₁ hgt.ne' hT₀).injOn
      hhi hgt (by simpa using htime)

/-- Initial-value condition `flow(Δ = 0) = T₀`. -/
theorem quarticDissipativeFlow_zero {K₄ K₀' r T₀ ι : ℝ} (hK₄ : 0 < K₄)
    (hK₀ : 0 < K₀' + r * ι) (K₁ : ℝ)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * ι) < T₀) :
    quarticDissipativeFlow K₄ K₁ K₀' r 0 T₀ ι = T₀ := by
  rw [quarticDissipativeFlow_def]
  exact quarticDissipativeSol_zero hK₄ hK₀ K₁ hT₀

/-- Closed-form inversion `τ(T(τ)) = τ` for `T₀ ≠ s₁`, `T₀ > -s₂`, `τ ≥ 0`. -/
theorem quarticDissipativeTime_quarticDissipativeSol {K₄ K₀ T₀ τ : ℝ} (hK₄ : 0 < K₄)
    (hK₀ : 0 < K₀) (K₁ : ℝ) (hT₀_lo : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀)
    (hT₀_ne : T₀ ≠ quarticDissipativePosRoot K₄ K₁ K₀) (hτ : 0 ≤ τ) :
    quarticDissipativeTime K₄ K₁ K₀ T₀ (quarticDissipativeSol K₄ K₁ K₀ T₀ τ) = τ := by
  rcases lt_or_gt_of_ne hT₀_ne with hlt | hgt
  · exact (sol_spec_lt hK₄ hK₀ K₁ hT₀_lo hlt
      ((time_lt_neg_at_mid hK₄ hK₀ K₁ hT₀_lo hlt).trans_le hτ)).2.2
  · exact (sol_spec_gt hK₄ hK₀ K₁ hgt ((time_gt_neg_at_succ hK₄ hK₀ K₁ hgt).trans_le hτ)).2

/-- For `T₀ > s₁` and `τ ≥ 0`, `T(τ) ∈ (s₁, T₀]`. -/
theorem quarticDissipativeSol_mem_Ioc_of_gt {K₄ K₀ T₀ τ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ : ℝ) (hT₀ : quarticDissipativePosRoot K₄ K₁ K₀ < T₀) (hτ : 0 ≤ τ) :
    quarticDissipativeSol K₄ K₁ K₀ T₀ τ ∈ Ioc (quarticDissipativePosRoot K₄ K₁ K₀) T₀ := by
  have hT₀_neg : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀ :=
    (quarticDissipativeNegRoot_neg hK₄ hK₀ K₁).trans
      ((quarticDissipativePosRoot_pos hK₄ hK₀ K₁).trans hT₀)
  obtain ⟨hhi, htime⟩ :=
    sol_spec_gt hK₄ hK₀ K₁ hT₀ ((time_gt_neg_at_succ hK₄ hK₀ K₁ hT₀).trans_le hτ)
  refine ⟨hhi, by_contra fun hlt ↦ ?_⟩
  have hbad := strictAntiOn_quarticDissipativeTime_Ioi hK₄ hK₀ K₁ hT₀.ne' hT₀_neg hT₀ hhi
    (not_le.mp hlt)
  rw [quarticDissipativeTime_self, htime] at hbad; linarith

/-- For `-s₂ < T₀ < s₁` and `τ ≥ 0`, `T(τ) ∈ [T₀, s₁)`. -/
theorem quarticDissipativeSol_mem_Ico_of_lt {K₄ K₀ T₀ τ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ : ℝ) (hT₀_lo : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀)
    (hT₀_hi : T₀ < quarticDissipativePosRoot K₄ K₁ K₀) (hτ : 0 ≤ τ) :
    quarticDissipativeSol K₄ K₁ K₀ T₀ τ ∈ Ico T₀ (quarticDissipativePosRoot K₄ K₁ K₀) := by
  obtain ⟨hlo, hhi, htime⟩ := sol_spec_lt hK₄ hK₀ K₁ hT₀_lo hT₀_hi
    ((time_lt_neg_at_mid hK₄ hK₀ K₁ hT₀_lo hT₀_hi).trans_le hτ)
  refine ⟨by_contra fun hlt ↦ ?_, hhi⟩
  have hbad := strictMonoOn_quarticDissipativeTime_Ioo hK₄ hK₀ K₁ hT₀_hi.ne hT₀_lo
    ⟨hlo, hhi⟩ ⟨hT₀_lo, hT₀_hi⟩ (not_le.mp hlt)
  rw [quarticDissipativeTime_self, htime] at hbad; linarith

/-- For all `T₀ > -s₂` and `τ ≥ 0`, `T(τ) > -s₂`. -/
theorem quarticDissipativeSol_gt_negRoot {K₄ K₀ T₀ τ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ : ℝ) (hT₀ : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀) (hτ : 0 ≤ τ) :
    quarticDissipativeNegRoot K₄ K₁ K₀ < quarticDissipativeSol K₄ K₁ K₀ T₀ τ := by
  rcases lt_trichotomy T₀ (quarticDissipativePosRoot K₄ K₁ K₀) with hlt | rfl | hgt
  · exact hT₀.trans_le (quarticDissipativeSol_mem_Ico_of_lt hK₄ hK₀ K₁ hT₀ hlt hτ).1
  · rw [quarticDissipativeSol_posRoot hK₄ hK₀]
    exact (quarticDissipativeNegRoot_neg hK₄ hK₀ K₁).trans
      (quarticDissipativePosRoot_pos hK₄ hK₀ K₁)
  · exact (quarticDissipativeNegRoot_neg hK₄ hK₀ K₁).trans
      ((quarticDissipativePosRoot_pos hK₄ hK₀ K₁).trans
        (quarticDissipativeSol_mem_Ioc_of_gt hK₄ hK₀ K₁ hgt hτ).1)

/-- For all `T₀ > -s₂` and `Δ ≥ 0`, `ODE.quarticDissipativeFlow` stays strictly above `-s₂`. -/
theorem quarticDissipativeFlow_gt_negRoot {K₄ K₀' r Δ T₀ ι : ℝ} (hK₄ : 0 < K₄)
    (hK₀ : 0 < K₀' + r * ι) (K₁ : ℝ)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * ι) < T₀) (hΔ : 0 ≤ Δ) :
    quarticDissipativeNegRoot K₄ K₁ (K₀' + r * ι) <
      quarticDissipativeFlow K₄ K₁ K₀' r Δ T₀ ι := by
  rw [quarticDissipativeFlow_def]
  exact quarticDissipativeSol_gt_negRoot hK₄ hK₀ K₁ hT₀ hΔ

/-- Closed-form equivalence `sol τ = T ↔ time T = τ` when `T₀ > s₁`. -/
theorem quarticDissipativeSol_eq_iff_quarticDissipativeTime_eq_of_gt {K₄ K₀ T₀ τ T : ℝ}
    (hK₄ : 0 < K₄) (hK₀ : 0 < K₀) (K₁ : ℝ) (hT₀ : quarticDissipativePosRoot K₄ K₁ K₀ < T₀)
    (hτ : 0 ≤ τ) (hT : quarticDissipativePosRoot K₄ K₁ K₀ < T) :
    quarticDissipativeSol K₄ K₁ K₀ T₀ τ = T ↔ quarticDissipativeTime K₄ K₁ K₀ T₀ T = τ := by
  have hT₀_neg : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀ :=
    (quarticDissipativeNegRoot_neg hK₄ hK₀ K₁).trans
      ((quarticDissipativePosRoot_pos hK₄ hK₀ K₁).trans hT₀)
  refine ⟨fun h ↦ h ▸ quarticDissipativeTime_quarticDissipativeSol hK₄ hK₀ K₁ hT₀_neg hT₀.ne' hτ,
    fun heq ↦ (strictAntiOn_quarticDissipativeTime_Ioi hK₄ hK₀ K₁ hT₀.ne' hT₀_neg).injOn
      (quarticDissipativeSol_mem_Ioc_of_gt hK₄ hK₀ K₁ hT₀ hτ).1 hT ?_⟩
  rw [quarticDissipativeTime_quarticDissipativeSol hK₄ hK₀ K₁ hT₀_neg hT₀.ne' hτ, heq]

/-- Closed-form equivalence `sol τ = T ↔ time T = τ` when `-s₂ < T₀ < s₁`. -/
theorem quarticDissipativeSol_eq_iff_quarticDissipativeTime_eq_of_lt {K₄ K₀ T₀ τ T : ℝ}
    (hK₄ : 0 < K₄) (hK₀ : 0 < K₀) (K₁ : ℝ) (hT₀_lo : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀)
    (hT₀_hi : T₀ < quarticDissipativePosRoot K₄ K₁ K₀) (hτ : 0 ≤ τ)
    (hT_lo : quarticDissipativeNegRoot K₄ K₁ K₀ < T)
    (hT_hi : T < quarticDissipativePosRoot K₄ K₁ K₀) :
    quarticDissipativeSol K₄ K₁ K₀ T₀ τ = T ↔ quarticDissipativeTime K₄ K₁ K₀ T₀ T = τ := by
  refine ⟨fun h ↦ h ▸ quarticDissipativeTime_quarticDissipativeSol hK₄ hK₀ K₁ hT₀_lo hT₀_hi.ne hτ,
    fun heq ↦ ?_⟩
  have hmem := quarticDissipativeSol_mem_Ico_of_lt hK₄ hK₀ K₁ hT₀_lo hT₀_hi hτ
  refine (strictMonoOn_quarticDissipativeTime_Ioo hK₄ hK₀ K₁ hT₀_hi.ne hT₀_lo).injOn
    ⟨hT₀_lo.trans_le hmem.1, hmem.2⟩ ⟨hT_lo, hT_hi⟩ ?_
  rw [quarticDissipativeTime_quarticDissipativeSol hK₄ hK₀ K₁ hT₀_lo hT₀_hi.ne hτ, heq]

private lemma continuousAt_local_inv_of_strictAnti {f g : ℝ → ℝ} {a b τ τ₀ : ℝ}
    (hanti : StrictAntiOn f (Ioo a b)) (hτ₀ : τ₀ < τ)
    (hspec : ∀ t, τ₀ < t → g t ∈ Ioo a b ∧ f (g t) = t) : ContinuousAt g τ := by
  obtain ⟨hg_mem, hg_eq⟩ := hspec τ hτ₀
  refine Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  let ε' := min (ε / 2) (min ((g τ - a) / 2) ((b - g τ) / 2))
  have hε' : 0 < ε' := lt_min (half_pos hε)
    (lt_min (half_pos (sub_pos.mpr hg_mem.1)) (half_pos (sub_pos.mpr hg_mem.2)))
  have hε'_0 : ε' ≤ ε / 2 := min_le_left _ _
  have hε'_1 : ε' ≤ (g τ - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε'_2 : ε' ≤ (b - g τ) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hlo_mem : g τ - ε' ∈ Ioo a b := ⟨by linarith [hg_mem.1], by linarith [hg_mem.2]⟩
  have hhi_mem : g τ + ε' ∈ Ioo a b := ⟨by linarith [hg_mem.1], by linarith [hg_mem.2]⟩
  have hlt_hi : f (g τ + ε') < τ := calc
    f (g τ + ε') < f (g τ) := hanti hg_mem hhi_mem (by linarith)
    _ = τ := hg_eq
  have hlt_lo : τ < f (g τ - ε') := calc
    τ = f (g τ) := hg_eq.symm
    _ < f (g τ - ε') := hanti hlo_mem hg_mem (by linarith)
  let δ := min (τ - f (g τ + ε')) (min (f (g τ - ε') - τ) (τ - τ₀))
  refine ⟨δ, lt_min (sub_pos.mpr hlt_hi) (lt_min (sub_pos.mpr hlt_lo) (sub_pos.mpr hτ₀)),
    fun {t} ht ↦ ?_⟩
  rw [Real.dist_eq] at ht ⊢
  have ht_lb : τ₀ < t := by
    have : δ ≤ τ - τ₀ := (min_le_right _ _).trans (min_le_right _ _)
    linarith [(abs_lt.mp ht).1]
  have ht_hi : t < f (g τ - ε') := by
    have : δ ≤ f (g τ - ε') - τ := (min_le_right _ _).trans (min_le_left _ _)
    linarith [(abs_lt.mp ht).2]
  have ht_lo : f (g τ + ε') < t := by
    have : δ ≤ τ - f (g τ + ε') := min_le_left _ _
    linarith [(abs_lt.mp ht).1]
  obtain ⟨hgt_mem, hgt_eq⟩ := hspec t ht_lb
  have h1 : g τ - ε' < g t := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq, hgt_eq] at ht_hi; exact lt_irrefl _ ht_hi
    · have := hanti hgt_mem hlo_mem hlt; rw [hgt_eq] at this; linarith
  have h2 : g t < g τ + ε' := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq, hgt_eq] at ht_lo; exact lt_irrefl _ ht_lo
    · have := hanti hhi_mem hgt_mem hlt; rw [hgt_eq] at this; linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma continuousAt_local_inv_of_strictMono {f g : ℝ → ℝ} {a b τ τ₀ : ℝ}
    (hmono : StrictMonoOn f (Ioo a b)) (hτ₀ : τ₀ < τ)
    (hspec : ∀ t, τ₀ < t → g t ∈ Ioo a b ∧ f (g t) = t) : ContinuousAt g τ := by
  have hanti : StrictAntiOn (fun x ↦ f (-x)) (Ioo (-b) (-a)) := fun x hx y hy hxy ↦
    hmono ⟨by linarith [hy.2], by linarith [hy.1]⟩
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ (neg_lt_neg hxy)
  have hc : ContinuousAt (fun t ↦ -g t) τ :=
    continuousAt_local_inv_of_strictAnti hanti hτ₀ fun t ht ↦ by
      obtain ⟨hmem, heq⟩ := hspec t ht
      exact ⟨⟨by linarith [hmem.2], by linarith [hmem.1]⟩, by simp [heq]⟩
  exact hc.neg.congr (Filter.Eventually.of_forall fun x ↦ neg_neg (g x))

/-- Exact strict derivative of `τ ↦ quarticDissipativeSol K₄ K₁ K₀ T₀ τ` for `τ ≥ 0`. -/
theorem hasStrictDerivAt_quarticDissipativeSol {K₄ K₀ T₀ τ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ : ℝ) (hT₀ : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀) (hτ : 0 ≤ τ) :
    HasStrictDerivAt (quarticDissipativeSol K₄ K₁ K₀ T₀)
      (quarticDissipativeRHS K₄ K₁ K₀ (quarticDissipativeSol K₄ K₁ K₀ T₀ τ)) τ := by
  let s₁ := quarticDissipativePosRoot K₄ K₁ K₀
  rcases lt_trichotomy T₀ s₁ with hlt | rfl | hgt
  · have hlb := (time_lt_neg_at_mid hK₄ hK₀ K₁ hT₀ hlt).trans_le hτ
    have hcont := continuousAt_local_inv_of_strictMono
      (strictMonoOn_quarticDissipativeTime_Ioo hK₄ hK₀ K₁ hlt.ne hT₀) hlb
      (fun t ht ↦ let h := sol_spec_lt hK₄ hK₀ K₁ hT₀ hlt ht; ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
    obtain ⟨hg_lo, hg_hi, _⟩ := sol_spec_lt hK₄ hK₀ K₁ hT₀ hlt hlb
    have hPneg := (eval_quarticDissipativePoly_neg_of_Ioo hK₄ hK₀ K₁ hg_lo hg_hi).ne
    refine ((hasStrictDerivAt_quarticDissipativeTime hK₄ hK₀ K₁ hlt.ne hT₀ hg_hi.ne hg_lo
      ).of_local_left_inverse hcont (div_ne_zero (by norm_num) (mul_ne_zero hK₄.ne' hPneg))
      (Filter.Eventually.mono (Ioi_mem_nhds hlb) fun y hy ↦
        (sol_spec_lt hK₄ hK₀ K₁ hT₀ hlt hy).2.2)).congr_deriv ?_
    rw [← neg_mul_eval_quarticDissipativePoly hK₄.ne']; field_simp [hK₄.ne', hPneg]
  · have hfn : quarticDissipativeSol K₄ K₁ K₀ s₁ = fun _ ↦ s₁ := by
      ext t; exact quarticDissipativeSol_posRoot hK₄ hK₀ K₁ t
    rw [hfn, ← neg_mul_eval_quarticDissipativePoly hK₄.ne',
      eval_quarticDissipativePosRoot hK₄ hK₀ K₁, mul_zero]
    exact hasStrictDerivAt_const τ s₁
  · have hlb := (time_gt_neg_at_succ hK₄ hK₀ K₁ hgt).trans_le hτ
    have hT₀_neg : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀ :=
      (quarticDissipativeNegRoot_neg hK₄ hK₀ K₁).trans
        ((quarticDissipativePosRoot_pos hK₄ hK₀ K₁).trans hgt)
    have hanti : StrictAntiOn (quarticDissipativeTime K₄ K₁ K₀ T₀) (Ioo s₁ (T₀ + 2)) :=
      (strictAntiOn_quarticDissipativeTime_Ioi hK₄ hK₀ K₁ hgt.ne' hT₀_neg).mono fun _ hx ↦ hx.1
    have hspec : ∀ t, quarticDissipativeTime K₄ K₁ K₀ T₀ (T₀ + 1) < t →
        quarticDissipativeSol K₄ K₁ K₀ T₀ t ∈ Ioo s₁ (T₀ + 2) ∧
          quarticDissipativeTime K₄ K₁ K₀ T₀ (quarticDissipativeSol K₄ K₁ K₀ T₀ t) = t := by
      intro t ht
      obtain ⟨hgt_t, heq_t⟩ := sol_spec_gt hK₄ hK₀ K₁ hgt ht
      have hlt_t : quarticDissipativeSol K₄ K₁ K₀ T₀ t < T₀ + 1 := by
        by_contra hge; push Not at hge
        have := (strictAntiOn_quarticDissipativeTime_Ioi hK₄ hK₀ K₁ hgt.ne' hT₀_neg).antitoneOn
          (by linarith : s₁ < T₀ + 1) hgt_t hge
        rw [heq_t] at this; linarith
      exact ⟨⟨hgt_t, by linarith⟩, heq_t⟩
    have hcont := continuousAt_local_inv_of_strictAnti hanti hlb hspec
    obtain ⟨hg_hi, _⟩ := sol_spec_gt hK₄ hK₀ K₁ hgt hlb
    have hg_lo : quarticDissipativeNegRoot K₄ K₁ K₀ < quarticDissipativeSol K₄ K₁ K₀ T₀ τ :=
      (quarticDissipativeNegRoot_neg hK₄ hK₀ K₁).trans
        ((quarticDissipativePosRoot_pos hK₄ hK₀ K₁).trans hg_hi)
    have hPpos := (eval_quarticDissipativePoly_pos_of_posRoot_lt hK₄ hK₀ K₁ hg_hi).ne'
    refine ((hasStrictDerivAt_quarticDissipativeTime hK₄ hK₀ K₁ hgt.ne' hT₀_neg hg_hi.ne' hg_lo
      ).of_local_left_inverse hcont (div_ne_zero (by norm_num) (mul_ne_zero hK₄.ne' hPpos))
      (Filter.Eventually.mono (Ioi_mem_nhds hlb) fun y hy ↦
        (sol_spec_gt hK₄ hK₀ K₁ hgt hy).2)).congr_deriv ?_
    rw [← neg_mul_eval_quarticDissipativePoly hK₄.ne']; field_simp [hK₄.ne', hPpos]

/-- Forward derivative `HasDerivAt` of `τ ↦ quarticDissipativeSol K₄ K₁ K₀ T₀ τ` for `τ ≥ 0`. -/
theorem hasDerivAt_quarticDissipativeSol {K₄ K₀ T₀ τ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ : ℝ) (hT₀ : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀) (hτ : 0 ≤ τ) :
    HasDerivAt (quarticDissipativeSol K₄ K₁ K₀ T₀)
      (quarticDissipativeRHS K₄ K₁ K₀ (quarticDissipativeSol K₄ K₁ K₀ T₀ τ)) τ :=
  (hasStrictDerivAt_quarticDissipativeSol hK₄ hK₀ K₁ hT₀ hτ).hasDerivAt

/-- Exact strict derivative of `ODE.quarticDissipativeFlow` in time `Δ ≥ 0`. -/
theorem hasStrictDerivAt_quarticDissipativeFlow {K₄ K₀' r Δ T₀ ι : ℝ} (hK₄ : 0 < K₄)
    (hK₀ : 0 < K₀' + r * ι) (K₁ : ℝ)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * ι) < T₀) (hΔ : 0 ≤ Δ) :
    HasStrictDerivAt (fun t : ℝ ↦ quarticDissipativeFlow K₄ K₁ K₀' r t T₀ ι)
      (quarticDissipativeRHS K₄ K₁ (K₀' + r * ι)
        (quarticDissipativeFlow K₄ K₁ K₀' r Δ T₀ ι)) Δ := by
  simpa only [quarticDissipativeFlow_def] using
    hasStrictDerivAt_quarticDissipativeSol hK₄ hK₀ K₁ hT₀ hΔ

/-- Forward derivative `HasDerivAt` of `ODE.quarticDissipativeFlow` in time `Δ ≥ 0`. -/
theorem hasDerivAt_quarticDissipativeFlow {K₄ K₀' r Δ T₀ ι : ℝ} (hK₄ : 0 < K₄)
    (hK₀ : 0 < K₀' + r * ι) (K₁ : ℝ)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * ι) < T₀) (hΔ : 0 ≤ Δ) :
    HasDerivAt (fun t : ℝ ↦ quarticDissipativeFlow K₄ K₁ K₀' r t T₀ ι)
      (quarticDissipativeRHS K₄ K₁ (K₀' + r * ι)
        (quarticDissipativeFlow K₄ K₁ K₀' r Δ T₀ ι)) Δ :=
  (hasStrictDerivAt_quarticDissipativeFlow hK₄ hK₀ K₁ hT₀ hΔ).hasDerivAt

/-- Uniqueness of forward solutions on `[0, ∞)` via Grönwall comparison. -/
theorem eqOn_Ici_of_hasDerivWithinAt_quarticDissipativeODE {K₄ K₁ K₀ : ℝ} (hK₄ : 0 ≤ K₄)
    {γ₁ γ₂ : ℝ → ℝ}
    (hγ₁ : ∀ τ ∈ Ici (0 : ℝ),
      HasDerivWithinAt γ₁ (quarticDissipativeRHS K₄ K₁ K₀ (γ₁ τ)) (Ici 0) τ)
    (hγ₂ : ∀ τ ∈ Ici (0 : ℝ),
      HasDerivWithinAt γ₂ (quarticDissipativeRHS K₄ K₁ K₀ (γ₂ τ)) (Ici 0) τ)
    (h0 : γ₁ 0 = γ₂ 0) :
    EqOn γ₁ γ₂ (Ici 0) := by
  intro t ht
  have hc₁ : ContinuousOn γ₁ (Icc 0 t) :=
    fun s hs ↦ (hγ₁ s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hc₂ : ContinuousOn γ₂ (Icc 0 t) :=
    fun s hs ↦ (hγ₂ s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  obtain ⟨M₁, hM₁⟩ :=
    (isCompact_Icc.image_of_continuousOn (continuous_abs.comp_continuousOn hc₁)).bddAbove
  obtain ⟨M₂, hM₂⟩ :=
    (isCompact_Icc.image_of_continuousOn (continuous_abs.comp_continuousOn hc₂)).bddAbove
  let M : ℝ := max (max M₁ M₂) 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hb₁ : ∀ s ∈ Icc 0 t, |γ₁ s| ≤ M := fun s hs ↦
    (hM₁ ⟨s, hs, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hb₂ : ∀ s ∈ Icc 0 t, |γ₂ s| ≤ M := fun s hs ↦
    (hM₂ ⟨s, hs, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
  refine sub_eq_zero.mp (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (K := 4 * K₄ * M ^ 3 + |K₁|) (hc₁.sub hc₂)
    (fun s hs ↦ ((hγ₁ s hs.1).sub (hγ₂ s hs.1)).mono (Ici_subset_Ici.mpr hs.1))
    (sub_eq_zero.mpr h0) (fun s hs ↦ ?_) t ⟨ht, le_rfl⟩)
  have hx := hb₁ s ⟨hs.1, hs.2.le⟩
  have hy := hb₂ s ⟨hs.1, hs.2.le⟩
  have hfact : quarticDissipativeRHS K₄ K₁ K₀ (γ₁ s) - quarticDissipativeRHS K₄ K₁ K₀ (γ₂ s) =
      -(K₄ * (γ₁ s ^ 3 + γ₁ s ^ 2 * γ₂ s + γ₁ s * γ₂ s ^ 2 + γ₂ s ^ 3) + K₁) *
        (γ₁ s - γ₂ s) := by rw [quarticDissipativeRHS_def, quarticDissipativeRHS_def]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hfact, abs_mul, abs_neg]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h1 : |γ₁ s ^ 3| ≤ M ^ 3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx 3
  have h2 : |γ₂ s ^ 3| ≤ M ^ 3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hy 3
  have h3 : |γ₁ s ^ 2 * γ₂ s| ≤ M ^ 3 := by
    rw [abs_mul, abs_pow]; nlinarith [pow_le_pow_left₀ (abs_nonneg _) hx 2]
  have h4 : |γ₁ s * γ₂ s ^ 2| ≤ M ^ 3 := by
    rw [abs_mul, abs_pow]; nlinarith [pow_le_pow_left₀ (abs_nonneg _) hy 2]
  have hcub : |γ₁ s ^ 3 + γ₁ s ^ 2 * γ₂ s + γ₁ s * γ₂ s ^ 2 + γ₂ s ^ 3| ≤ 4 * M ^ 3 := by
    linarith [abs_add_le (γ₁ s ^ 3 + γ₁ s ^ 2 * γ₂ s + γ₁ s * γ₂ s ^ 2) (γ₂ s ^ 3),
      abs_add_le (γ₁ s ^ 3 + γ₁ s ^ 2 * γ₂ s) (γ₁ s * γ₂ s ^ 2),
      abs_add_le (γ₁ s ^ 3) (γ₁ s ^ 2 * γ₂ s)]
  calc |K₄ * (γ₁ s ^ 3 + γ₁ s ^ 2 * γ₂ s + γ₁ s * γ₂ s ^ 2 + γ₂ s ^ 3) + K₁|
      ≤ |K₄ * (γ₁ s ^ 3 + γ₁ s ^ 2 * γ₂ s + γ₁ s * γ₂ s ^ 2 + γ₂ s ^ 3)| + |K₁| :=
        abs_add_le _ _
    _ = K₄ * |γ₁ s ^ 3 + γ₁ s ^ 2 * γ₂ s + γ₁ s * γ₂ s ^ 2 + γ₂ s ^ 3| + |K₁| := by
        rw [abs_mul, abs_of_nonneg hK₄]
    _ ≤ 4 * K₄ * M ^ 3 + |K₁| := by nlinarith

/-- Global forward existence and uniqueness on `[0, ∞)` for `T₀ > -s₂`. -/
theorem existsUnique_globalForward_quarticDissipativeODE {K₄ K₀ T₀ : ℝ} (hK₄ : 0 < K₄)
    (hK₀ : 0 < K₀) (K₁ : ℝ) (hT₀ : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀) :
    let γ := quarticDissipativeSol K₄ K₁ K₀ T₀
    γ 0 = T₀ ∧
      (∀ τ ∈ Ici (0 : ℝ),
        quarticDissipativeNegRoot K₄ K₁ K₀ < γ τ ∧
          HasDerivAt γ (quarticDissipativeRHS K₄ K₁ K₀ (γ τ)) τ) ∧
      ∀ δ : ℝ → ℝ, δ 0 = T₀ →
        (∀ τ ∈ Ici (0 : ℝ),
          HasDerivWithinAt δ (quarticDissipativeRHS K₄ K₁ K₀ (δ τ)) (Ici 0) τ) →
        EqOn δ γ (Ici 0) :=
  ⟨quarticDissipativeSol_zero hK₄ hK₀ K₁ hT₀,
    fun _ hτ ↦ ⟨quarticDissipativeSol_gt_negRoot hK₄ hK₀ K₁ hT₀ hτ,
      hasDerivAt_quarticDissipativeSol hK₄ hK₀ K₁ hT₀ hτ⟩,
    fun _ hδ0 hδ ↦ eqOn_Ici_of_hasDerivWithinAt_quarticDissipativeODE hK₄.le hδ
      (fun _ hτ ↦ (hasDerivAt_quarticDissipativeSol hK₄ hK₀ K₁ hT₀ hτ).hasDerivWithinAt)
      (hδ0.trans (quarticDissipativeSol_zero hK₄ hK₀ K₁ hT₀).symm)⟩

/-- Semigroup property `sol (sol T₀ τ₁) τ₂ = sol T₀ (τ₁ + τ₂)` for `τ₁, τ₂ ≥ 0`. -/
theorem quarticDissipativeSol_add {K₄ K₀ T₀ τ₁ τ₂ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀) (K₁ : ℝ)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀) (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) :
    quarticDissipativeSol K₄ K₁ K₀ (quarticDissipativeSol K₄ K₁ K₀ T₀ τ₁) τ₂ =
      quarticDissipativeSol K₄ K₁ K₀ T₀ (τ₁ + τ₂) := by
  have hT₁ := quarticDissipativeSol_gt_negRoot hK₄ hK₀ K₁ hT₀ hτ₁
  let δ : ℝ → ℝ := fun t ↦ quarticDissipativeSol K₄ K₁ K₀ T₀ (τ₁ + t)
  have hδ : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt δ (quarticDissipativeRHS K₄ K₁ K₀ (δ t)) (Ici 0) t := fun t ht ↦ by
    have hc : HasDerivAt (fun s : ℝ ↦ quarticDissipativeSol K₄ K₁ K₀ T₀ (τ₁ + s))
        (quarticDissipativeRHS K₄ K₁ K₀ (δ t) * 1) t :=
      (hasDerivAt_quarticDissipativeSol hK₄ hK₀ K₁ hT₀ (add_nonneg hτ₁ ht)).comp t
        ((hasDerivAt_id t).const_add τ₁)
    rw [mul_one] at hc
    exact hc.hasDerivWithinAt
  exact ((existsUnique_globalForward_quarticDissipativeODE hK₄ hK₀ K₁ hT₁).2.2 δ
    (by simp [δ]) hδ hτ₂).symm

/-- Semigroup property for `ODE.quarticDissipativeFlow` at fixed input `ι` and `Δ₁, Δ₂ ≥ 0`. -/
theorem quarticDissipativeFlow_add {K₄ K₀' r Δ₁ Δ₂ T₀ ι : ℝ} (hK₄ : 0 < K₄)
    (hK₀ : 0 < K₀' + r * ι) (K₁ : ℝ)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * ι) < T₀)
    (hΔ₁ : 0 ≤ Δ₁) (hΔ₂ : 0 ≤ Δ₂) :
    quarticDissipativeFlow K₄ K₁ K₀' r Δ₂
        (quarticDissipativeFlow K₄ K₁ K₀' r Δ₁ T₀ ι) ι =
      quarticDissipativeFlow K₄ K₁ K₀' r (Δ₁ + Δ₂) T₀ ι := by
  simpa only [quarticDissipativeFlow_def] using
    quarticDissipativeSol_add hK₄ hK₀ K₁ hT₀ hΔ₁ hΔ₂

end GlobalFlow

end ODE

end
