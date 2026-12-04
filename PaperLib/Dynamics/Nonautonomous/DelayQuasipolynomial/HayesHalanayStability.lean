/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Nonautonomous.DelayQuasipolynomial.DelayQuasipolynomialSpectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.ODE.Halanay
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hayes's Exact Stability Criterion and Halanay's Inequality

Hayes's exact stability criterion for scalar single-delay linear differential equations
$x'(t) = a x(t) + b x(t - \tau)$ and Halanay's nonautonomous delay differential inequality, proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Dynamics.Nonautonomous.scalarDelayQuasipoly`: the scalar single-delay characteristic
  quasipolynomial $P(a, b, \tau; z) = z - a - b e^{-\tau z}$.
* `PaperLib.Dynamics.Nonautonomous.hayesCriticalAngle`: the unique angle $\zeta \in (0, \pi)$
  solving $\zeta \cos \zeta = p \sin \zeta$ for $p < 1$ (totalized to $0$ for $1 \le p$).
* `PaperLib.Dynamics.Nonautonomous.halanayDecayRate`: the exact Halanay exponential decay rate
  $\gamma = \sup \{ \gamma \in \mathbb{R} \mid \gamma + \beta e^{\gamma \tau} \le \alpha \}$.

## Main results

* `PaperLib.Dynamics.Nonautonomous.scalarDelayQuasipoly_apply`,
  `PaperLib.Dynamics.Nonautonomous.scalarDelayQuasipoly_eq_delayCharacteristicQuasipolynomial`,
  `PaperLib.Dynamics.Nonautonomous.scalarDelayQuasipoly_zero_delay`,
  `PaperLib.Dynamics.Nonautonomous.scalarDelayQuasipoly_one`,
  `PaperLib.Dynamics.Nonautonomous.scalarDelayQuasipoly_conj`,
  `PaperLib.Dynamics.Nonautonomous.differentiable_scalarDelayQuasipoly`,
  `PaperLib.Dynamics.Nonautonomous.continuous_scalarDelayQuasipoly`,
  `PaperLib.Dynamics.Nonautonomous.mul_scalarDelayQuasipoly`,
  `PaperLib.Dynamics.Nonautonomous.scalarDelayQuasipoly_eq_zero_iff_unit`: evaluation, algebraic
  laws, regularity, and rescaling interface for `scalarDelayQuasipoly`.
* `PaperLib.Dynamics.Nonautonomous.existsUnique_hayesCriticalAngle`,
  `PaperLib.Dynamics.Nonautonomous.hayesCriticalAngle_mem_Ioo`,
  `PaperLib.Dynamics.Nonautonomous.hayesCriticalAngle_eq`,
  `PaperLib.Dynamics.Nonautonomous.hayesCriticalAngle_eq_of_mem_Ioo`,
  `PaperLib.Dynamics.Nonautonomous.hayesCriticalAngle_zero`,
  `PaperLib.Dynamics.Nonautonomous.hayesCriticalAngle_sq_add_sq`,
  `PaperLib.Dynamics.Nonautonomous.neg_lt_hayesCriticalAngle_div_sin`: characterization and
  trigonometric identities for `hayesCriticalAngle`.
* `PaperLib.Dynamics.Nonautonomous.hayes_scalarDelay_hurwitzStrip_iff`: Hayes's 1950 exact
  necessary and sufficient Hurwitz stability criterion for $z - a - b e^{-\tau z}$.
* `PaperLib.Dynamics.Nonautonomous.hayes_pureDelay_criticalMargin`,
  `PaperLib.Dynamics.Nonautonomous.hayes_delayIndependent_of_abs_lt`: pure-delay critical margin
  $\tau < \pi / (2 |b|)$ and delay-independent stability under $|b| < -a$.
* `PaperLib.Dynamics.Nonautonomous.halanayDecayRate_def`,
  `PaperLib.Dynamics.Nonautonomous.halanayDecayRate_eq`,
  `PaperLib.Dynamics.Nonautonomous.halanayDecayRate_eq_iff`,
  `PaperLib.Dynamics.Nonautonomous.halanayDecayRate_pos`,
  `PaperLib.Dynamics.Nonautonomous.halanayDecayRate_zero_delay`,
  `PaperLib.Dynamics.Nonautonomous.halanayDecayRate_zero_right`,
  `PaperLib.Dynamics.Nonautonomous.halanayDecayRate_mono_left`,
  `PaperLib.Dynamics.Nonautonomous.halanayDecayRate_anti_right`,
  `PaperLib.Dynamics.Nonautonomous.halanayDecayRate_anti_delay`: characterization and comparative
  statics for `halanayDecayRate`.
* `PaperLib.Dynamics.Nonautonomous.halanay_delayDifferential_inequality_const`,
  `PaperLib.Dynamics.Nonautonomous.halanay_delayDifferential_inequality`: constant-coefficient and
  nonautonomous Halanay delay differential inequalities.

## References

* N. D. Hayes, *Roots of the transcendental equation associated with a certain
  difference-differential equation*, J. London Math. Soc. **25** (1950), 226–232.
* A. Halanay, *Differential Equations: Stability, Oscillations, Time Lags*, Mathematics in Science
  and Engineering **23**, Academic Press, New York–London, 1966.
* S. Ruan and J. Wei, *On the zeros of transcendental functions with applications to stability of
  delay differential equations with two delays*, Dyn. Contin. Discrete Impuls. Syst. Ser. A Math.
  Anal. **10** (2003), no. 6, 863–874.
* J. K. Hale and S. M. Verduyn Lunel, *Introduction to Functional Differential Equations*, Applied
  Mathematical Sciences **99**, Springer-Verlag, New York, 1993.

## Tags

delay differential equation, characteristic quasipolynomial, Hayes stability criterion,
Halanay inequality, Hurwitz stability
-/

public section

open Filter Set Topology

namespace PaperLib.Dynamics.Nonautonomous

open _root_.Analysis.DelayKrasovskiiLienard
  (delayCharacteristicQuasipolynomial delayCharacteristicQuasipolynomial_scalar
    forall_re_neg_of_no_imag_zeros)
open _root_.ODE
  (delayWindowSup_eq_sSup_Icc delayWindowSup_nonneg halanayCharFun_def
    halanayCharFun_halanayRate halanayRate halanayRate_antitone_delay halanayRate_def
    halanayRate_mono_a halanayRate_pos halanayRate_unique halanayRate_zero_coeff
    halanayRate_zero_delay le_mul_exp_of_upperRightDini_le_classical)

/-! ### Part 1: Hayes's Exact Stability Criterion for Scalar Delay Equations -/

section HayesStability

/-- The scalar single-delay characteristic quasipolynomial
$P(z) = z - a - b e^{-\tau z}$ of $x'(t) = a x(t) + b x(t - \tau)$. -/
noncomputable def scalarDelayQuasipoly (a b τ : ℝ) (z : ℂ) : ℂ :=
  z - (a : ℂ) - (b : ℂ) * Complex.exp (-z * (τ : ℂ))

/-- Pointwise evaluation identity for `scalarDelayQuasipoly`. -/
theorem scalarDelayQuasipoly_apply (a b τ : ℝ) (z : ℂ) :
    scalarDelayQuasipoly a b τ z = z - (a : ℂ) - (b : ℂ) * Complex.exp (-z * (τ : ℂ)) := by
  rfl

/-- Identification of `scalarDelayQuasipoly` with the `1 × 1` single-delay case of
`delayCharacteristicQuasipolynomial`. -/
theorem scalarDelayQuasipoly_eq_delayCharacteristicQuasipolynomial (a b τ : ℝ) (z : ℂ) :
    scalarDelayQuasipoly a b τ z = delayCharacteristicQuasipolynomial !![a] ![!![b]] ![τ] z := by
  rw [scalarDelayQuasipoly_apply, delayCharacteristicQuasipolynomial_scalar]

/-- At zero delay `τ = 0`, `scalarDelayQuasipoly a b 0 z = z - a - b`. -/
@[simp]
theorem scalarDelayQuasipoly_zero_delay (a b : ℝ) (z : ℂ) :
    scalarDelayQuasipoly a b 0 z = z - (a : ℂ) - (b : ℂ) := by
  simp [scalarDelayQuasipoly_apply]

/-- At unit delay `τ = 1`, `scalarDelayQuasipoly a b 1 z = z - a - b * Complex.exp (-z)`. -/
theorem scalarDelayQuasipoly_one (a b : ℝ) (z : ℂ) :
    scalarDelayQuasipoly a b 1 z = z - (a : ℂ) - (b : ℂ) * Complex.exp (-z) := by
  simp [scalarDelayQuasipoly_apply]

/-- Conjugate symmetry of `scalarDelayQuasipoly` for real coefficients and delay. -/
theorem scalarDelayQuasipoly_conj (a b τ : ℝ) (z : ℂ) :
    scalarDelayQuasipoly a b τ (star z) = star (scalarDelayQuasipoly a b τ z) := by
  simp only [scalarDelayQuasipoly_apply, map_sub, map_mul, Complex.star_def,
    Complex.conj_ofReal, ← Complex.exp_conj, map_neg]

/-- Every `scalarDelayQuasipoly a b τ` is complex differentiable on `ℂ`. -/
@[fun_prop]
theorem differentiable_scalarDelayQuasipoly (a b τ : ℝ) :
    Differentiable ℂ (scalarDelayQuasipoly a b τ) := by
  have h : scalarDelayQuasipoly a b τ =
      fun z ↦ z - (a : ℂ) - (b : ℂ) * Complex.exp (-z * (τ : ℂ)) :=
    funext (scalarDelayQuasipoly_apply a b τ)
  rw [h]
  exact (differentiable_id.sub (differentiable_const _)).sub
    ((differentiable_const _).mul
      (Complex.differentiable_exp.comp (differentiable_id.neg.mul_const _)))

/-- Every `scalarDelayQuasipoly a b τ` is continuous on `ℂ`. -/
@[fun_prop]
theorem continuous_scalarDelayQuasipoly (a b τ : ℝ) :
    Continuous (scalarDelayQuasipoly a b τ) :=
  (differentiable_scalarDelayQuasipoly a b τ).continuous

/-- Scaling identity relating `scalarDelayQuasipoly a b τ` to the unit-delay quasipolynomial
`scalarDelayQuasipoly (a * τ) (b * τ) 1`. -/
theorem mul_scalarDelayQuasipoly (a b τ : ℝ) (z : ℂ) :
    (τ : ℂ) * scalarDelayQuasipoly a b τ z =
      scalarDelayQuasipoly (a * τ) (b * τ) 1 ((τ : ℂ) * z) := by
  simp only [scalarDelayQuasipoly_apply, Complex.ofReal_mul, Complex.ofReal_one, mul_one]
  have hexp : -((τ : ℂ) * z) = -z * (τ : ℂ) := by ring
  rw [hexp]
  ring

/-- For nonzero delay `τ ≠ 0`, `z` is a root of `scalarDelayQuasipoly a b τ` if and only if
`τ * z` is a root of `scalarDelayQuasipoly (a * τ) (b * τ) 1`. -/
theorem scalarDelayQuasipoly_eq_zero_iff_unit {a b τ : ℝ} (hτ : τ ≠ 0) (z : ℂ) :
    scalarDelayQuasipoly a b τ z = 0 ↔
      scalarDelayQuasipoly (a * τ) (b * τ) 1 ((τ : ℂ) * z) = 0 := by
  rw [← mul_scalarDelayQuasipoly]
  exact (mul_eq_zero_iff_left (Complex.ofReal_ne_zero.mpr hτ)).symm

private noncomputable def uCot (u : ℝ) : ℝ := u * Real.cos u / Real.sin u

private lemma sin_mul_cos_lt_self {u : ℝ} (hu : u ∈ Ioo 0 Real.pi) :
    Real.sin u * Real.cos u < u := by
  let f : ℝ → ℝ := fun x ↦ x - Real.sin x * Real.cos x
  have hderiv : ∀ x, HasDerivAt f (2 * Real.sin x ^ 2) x := by
    intro x
    have h1 : HasDerivAt (fun t ↦ Real.sin t * Real.cos t)
        (Real.cos x * Real.cos x + Real.sin x * (-Real.sin x)) x :=
      (Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x)
    have h2 : HasDerivAt f (1 - (Real.cos x * Real.cos x + Real.sin x * (-Real.sin x))) x :=
      (hasDerivAt_id x).sub h1
    have htrig : 1 - (Real.cos x * Real.cos x + Real.sin x * (-Real.sin x)) =
        2 * Real.sin x ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq x
      nlinarith
    exact htrig ▸ h2
  have hmono : StrictMonoOn f (Icc 0 Real.pi) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hderiv x).deriv]
    have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
    positivity
  have h0 : f 0 < f u := hmono ⟨le_rfl, Real.pi_pos.le⟩ ⟨hu.1.le, hu.2.le⟩ hu.1
  simp only [f, Real.sin_zero, zero_mul, sub_zero] at h0
  linarith

private lemma strictAntiOn_uCot : StrictAntiOn uCot (Ioo 0 Real.pi) := by
  have hderiv : ∀ x ∈ Ioo 0 Real.pi,
      HasDerivAt uCot ((Real.sin x * Real.cos x - x) / Real.sin x ^ 2) x := by
    intro x hx
    have hsin : Real.sin x ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
    have hnum : HasDerivAt (fun t ↦ t * Real.cos t)
        (1 * Real.cos x + x * (-Real.sin x)) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_cos x)
    have hq := hnum.div (Real.hasDerivAt_sin x) hsin
    have heq : ((1 * Real.cos x + x * (-Real.sin x)) * Real.sin x -
        x * Real.cos x * Real.cos x) / Real.sin x ^ 2 =
        (Real.sin x * Real.cos x - x) / Real.sin x ^ 2 := by
      congr 1
      have hsc := Real.sin_sq_add_cos_sq x
      linear_combination -x * hsc
    exact heq ▸ hq
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 Real.pi)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  rw [(hderiv x hx).deriv]
  exact div_neg_of_neg_of_pos (sub_neg.mpr (sin_mul_cos_lt_self hx))
    (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2))

private lemma continuousOn_uCot : ContinuousOn uCot (Ioo 0 Real.pi) :=
  fun _ hx ↦ ((continuous_id.mul Real.continuous_cos).continuousAt.div
    Real.continuous_sin.continuousAt
    (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne').continuousWithinAt

private lemma tendsto_div_sin_nhdsGT_zero :
    Tendsto (fun u : ℝ ↦ u / Real.sin u) (𝓝[>] 0) (𝓝 1) := by
  have hsin_gt : Tendsto (fun u : ℝ ↦ Real.sin u / u) (𝓝[>] 0) (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  simpa [inv_div] using hsin_gt.inv₀ one_ne_zero

private lemma tendsto_uCot_nhdsGT_zero : Tendsto uCot (𝓝[>] 0) (𝓝 1) := by
  have h : uCot = fun u ↦ (u / Real.sin u) * Real.cos u := by
    ext u; simp [uCot, mul_div_right_comm]
  rw [h]
  have hcos : Tendsto Real.cos (𝓝[>] 0) (𝓝 1) := by
    simpa [Real.cos_zero] using
      (Real.continuous_cos.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  simpa using tendsto_div_sin_nhdsGT_zero.mul hcos

private lemma uCot_lt_one {u : ℝ} (hu : u ∈ Ioo 0 Real.pi) : uCot u < 1 := by
  have hsin : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
  rw [uCot, div_lt_one hsin]
  let f : ℝ → ℝ := fun x ↦ Real.sin x - x * Real.cos x
  have hderiv : ∀ x, HasDerivAt f (x * Real.sin x) x := by
    intro x
    have h1 : HasDerivAt (fun t ↦ t * Real.cos t) (1 * Real.cos x + x * (-Real.sin x)) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_cos x)
    have h2 := (Real.hasDerivAt_sin x).sub h1
    have heq : Real.cos x - (1 * Real.cos x + x * (-Real.sin x)) = x * Real.sin x := by ring
    exact heq ▸ h2
  have hmono : StrictMonoOn f (Icc 0 Real.pi) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hderiv x).deriv]
    exact mul_pos hx.1 (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)
  have h0 : f 0 < f u := hmono ⟨le_rfl, Real.pi_pos.le⟩ ⟨hu.1.le, hu.2.le⟩ hu.1
  simp only [f, Real.sin_zero, zero_mul, sub_zero] at h0
  linarith

private lemma tendsto_sin_nhdsLT_pi : Tendsto Real.sin (𝓝[<] Real.pi) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa [Real.sin_pi] using
      (Real.continuous_sin.continuousAt (x := Real.pi)).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with u hu
    exact Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2

private lemma tendsto_uCot_nhdsLT_pi : Tendsto uCot (𝓝[<] Real.pi) atBot := by
  have hinv : Tendsto (fun u : ℝ ↦ (Real.sin u)⁻¹) (𝓝[<] Real.pi) atTop :=
    tendsto_inv_nhdsGT_zero.comp tendsto_sin_nhdsLT_pi
  have hnum : Tendsto (fun u : ℝ ↦ -(u * Real.cos u)) (𝓝[<] Real.pi) (𝓝 Real.pi) := by
    have hc : Continuous (fun u : ℝ ↦ -(u * Real.cos u)) :=
      (continuous_id.mul Real.continuous_cos).neg
    simpa [Real.cos_pi] using (hc.continuousAt (x := Real.pi)).tendsto.mono_left nhdsWithin_le_nhds
  have hpos : Tendsto (fun u : ℝ ↦ -(u * Real.cos u) * (Real.sin u)⁻¹) (𝓝[<] Real.pi) atTop :=
    Filter.Tendsto.pos_mul_atTop Real.pi_pos hnum hinv
  have hneg : Tendsto (fun u : ℝ ↦ -(-(u * Real.cos u) * (Real.sin u)⁻¹)) (𝓝[<] Real.pi) atBot :=
    tendsto_neg_atTop_atBot.comp hpos
  convert hneg using 1
  ext u
  simp [uCot, div_eq_mul_inv]

/-- For every `p < 1`, there exists a unique critical angle `ζ ∈ (0, π)` solving
`ζ * Real.cos ζ = p * Real.sin ζ`. -/
theorem existsUnique_hayesCriticalAngle {p : ℝ} (hp : p < 1) :
    ∃! ζ ∈ Ioo 0 Real.pi, ζ * Real.cos ζ = p * Real.sin ζ := by
  have h1 : ∀ᶠ u in 𝓝[>] 0, p < uCot u :=
    tendsto_uCot_nhdsGT_zero.eventually (Ioi_mem_nhds hp)
  have h2 : ∀ᶠ u in 𝓝[>] 0, u ∈ Ioo 0 Real.pi := Ioo_mem_nhdsGT Real.pi_pos
  obtain ⟨u₁, hu₁_gt, hu₁_mem⟩ := (h1.and h2).exists
  have h3 : ∀ᶠ u in 𝓝[<] Real.pi, uCot u < p :=
    tendsto_uCot_nhdsLT_pi.eventually (eventually_lt_atBot p)
  have h4 : ∀ᶠ u in 𝓝[<] Real.pi, u ∈ Ioo u₁ Real.pi := Ioo_mem_nhdsLT hu₁_mem.2
  obtain ⟨u₂, hu₂_lt, hu₂_mem⟩ := (h3.and h4).exists
  have hsub : Icc u₁ u₂ ⊆ Ioo 0 Real.pi := fun x hx ↦
    ⟨lt_of_lt_of_le hu₁_mem.1 hx.1, lt_of_le_of_lt hx.2 hu₂_mem.2⟩
  have hmem : p ∈ Icc (uCot u₂) (uCot u₁) := ⟨hu₂_lt.le, hu₁_gt.le⟩
  obtain ⟨ζ, hζ_Icc, hζ_eq⟩ :=
    intermediate_value_Icc' hu₂_mem.1.le (continuousOn_uCot.mono hsub) hmem
  have hζ_Ioo : ζ ∈ Ioo 0 Real.pi := hsub hζ_Icc
  refine ⟨ζ, ⟨hζ_Ioo, ?_⟩, fun η ⟨hη_Ioo, hη_eq⟩ ↦ ?_⟩
  · have hsin : Real.sin ζ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hζ_Ioo.1 hζ_Ioo.2).ne'
    have := hζ_eq
    rw [uCot, div_eq_iff hsin] at this
    exact this
  · have hη_cot : uCot η = p := by
      rw [uCot, div_eq_iff (Real.sin_pos_of_pos_of_lt_pi hη_Ioo.1 hη_Ioo.2).ne']
      exact hη_eq
    exact strictAntiOn_uCot.injOn hη_Ioo hζ_Ioo (hη_cot.trans hζ_eq.symm)

/-- The unique critical angle `ζ ∈ (0, π)` solving `ζ * Real.cos ζ = p * Real.sin ζ` for `p < 1`
(totalized to `0` for `1 ≤ p`). -/
noncomputable def hayesCriticalAngle (p : ℝ) : ℝ :=
  if h : p < 1 then (existsUnique_hayesCriticalAngle h).choose else 0

private lemma hayesCriticalAngle_of_lt {p : ℝ} (hp : p < 1) :
    hayesCriticalAngle p = (existsUnique_hayesCriticalAngle hp).choose := by
  unfold hayesCriticalAngle
  split_ifs
  rfl

/-- For `p < 1`, `hayesCriticalAngle p` lies in `(0, π)`. -/
theorem hayesCriticalAngle_mem_Ioo {p : ℝ} (hp : p < 1) :
    hayesCriticalAngle p ∈ Ioo 0 Real.pi := by
  rw [hayesCriticalAngle_of_lt hp]
  exact (existsUnique_hayesCriticalAngle hp).choose_spec.1.1

/-- For `p < 1`, `hayesCriticalAngle p` solves `ζ * Real.cos ζ = p * Real.sin ζ`. -/
theorem hayesCriticalAngle_eq {p : ℝ} (hp : p < 1) :
    hayesCriticalAngle p * Real.cos (hayesCriticalAngle p) =
      p * Real.sin (hayesCriticalAngle p) := by
  rw [hayesCriticalAngle_of_lt hp]
  exact (existsUnique_hayesCriticalAngle hp).choose_spec.1.2

/-- Uniqueness characterization of `hayesCriticalAngle p`. -/
theorem hayesCriticalAngle_eq_of_mem_Ioo {p ζ : ℝ} (hp : p < 1)
    (hζ : ζ ∈ Ioo 0 Real.pi) (heq : ζ * Real.cos ζ = p * Real.sin ζ) :
    hayesCriticalAngle p = ζ := by
  rw [hayesCriticalAngle_of_lt hp]
  exact ((existsUnique_hayesCriticalAngle hp).choose_spec.2 ζ ⟨hζ, heq⟩).symm

/-- At `p = 0`, the Hayes critical angle is `π / 2`. -/
@[simp]
theorem hayesCriticalAngle_zero : hayesCriticalAngle 0 = Real.pi / 2 :=
  hayesCriticalAngle_eq_of_mem_Ioo zero_lt_one ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
    (by simp [Real.cos_pi_div_two])

/-- Pythagorean identity for the Hayes critical angle: for `p < 1`,
`p ^ 2 + ζ ^ 2 = (ζ / Real.sin ζ) ^ 2` where `ζ = hayesCriticalAngle p`. -/
theorem hayesCriticalAngle_sq_add_sq {p : ℝ} (hp : p < 1) :
    p ^ 2 + hayesCriticalAngle p ^ 2 =
      (hayesCriticalAngle p / Real.sin (hayesCriticalAngle p)) ^ 2 := by
  set ζ := hayesCriticalAngle p
  have hζ_Ioo := hayesCriticalAngle_mem_Ioo hp
  have hsin : Real.sin ζ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hζ_Ioo.1 hζ_Ioo.2).ne'
  have hsc := Real.sin_sq_add_cos_sq ζ
  have heq : ζ * Real.cos ζ = p * Real.sin ζ := hayesCriticalAngle_eq hp
  field_simp [hsin]
  linear_combination ζ ^ 2 * hsc + (p * Real.sin ζ + ζ * Real.cos ζ) * heq.symm

/-- For `p < 1`, `-p < hayesCriticalAngle p / Real.sin (hayesCriticalAngle p)`. -/
theorem neg_lt_hayesCriticalAngle_div_sin {p : ℝ} (hp : p < 1) :
    -p < hayesCriticalAngle p / Real.sin (hayesCriticalAngle p) := by
  set ζ := hayesCriticalAngle p
  have hζ_Ioo := hayesCriticalAngle_mem_Ioo hp
  have hsin : 0 < Real.sin ζ := Real.sin_pos_of_pos_of_lt_pi hζ_Ioo.1 hζ_Ioo.2
  have hpos : 0 < ζ / Real.sin ζ := div_pos hζ_Ioo.1 hsin
  have hsq := hayesCriticalAngle_sq_add_sq hp
  nlinarith [sq_pos_of_pos hζ_Ioo.1]

private lemma uCot_hayesCriticalAngle {p : ℝ} (hp : p < 1) :
    uCot (hayesCriticalAngle p) = p := by
  have hζ := hayesCriticalAngle_mem_Ioo hp
  rw [uCot, div_eq_iff (Real.sin_pos_of_pos_of_lt_pi hζ.1 hζ.2).ne']
  exact hayesCriticalAngle_eq hp

private noncomputable def hayesBoundaryQ (p y : ℝ) : ℝ :=
  -(y / Real.sin y) * Real.exp (p - uCot y)

private lemma scalarDelayQuasipoly_hayesBoundaryQ_eq_zero (p : ℝ) {y : ℝ}
    (hy : y ∈ Ioo 0 Real.pi) :
    scalarDelayQuasipoly p (hayesBoundaryQ p y) 1 ⟨p - uCot y, y⟩ = 0 := by
  have hsin : Real.sin y ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne'
  apply Complex.ext
  · simp only [scalarDelayQuasipoly_one, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_re, Complex.neg_re, Complex.neg_im,
      Complex.zero_re, hayesBoundaryQ]
    rw [Real.cos_neg]
    have hexp : Real.exp (p - uCot y) * Real.exp (-(p - uCot y)) = 1 := by
      rw [← Real.exp_add]; simp
    have hmul : -(y / Real.sin y) * Real.exp (p - uCot y) *
        (Real.exp (-(p - uCot y)) * Real.cos y) = -uCot y := by
      calc -(y / Real.sin y) * Real.exp (p - uCot y) * (Real.exp (-(p - uCot y)) * Real.cos y)
          = -(y / Real.sin y) * (Real.exp (p - uCot y) * Real.exp (-(p - uCot y))) * Real.cos y :=
            by ring
        _ = -(y / Real.sin y) * 1 * Real.cos y := by rw [hexp]
        _ = -uCot y := by simp [uCot]; ring
    linarith
  · simp only [scalarDelayQuasipoly_one, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.exp_im, Complex.neg_re, Complex.neg_im,
      Complex.zero_im, hayesBoundaryQ]
    rw [Real.sin_neg]
    have hexp : Real.exp (p - uCot y) * Real.exp (-(p - uCot y)) = 1 := by
      rw [← Real.exp_add]; simp
    have hmul : -(y / Real.sin y) * Real.exp (p - uCot y) *
        (Real.exp (-(p - uCot y)) * -Real.sin y) = y := by
      calc -(y / Real.sin y) * Real.exp (p - uCot y) * (Real.exp (-(p - uCot y)) * -Real.sin y)
          = (y / Real.sin y) * Real.sin y *
              (Real.exp (p - uCot y) * Real.exp (-(p - uCot y))) := by ring
        _ = y * 1 := by rw [div_mul_cancel₀ y hsin, hexp]
        _ = y := mul_one y
    linarith

private lemma continuousOn_hayesBoundaryQ (p : ℝ) :
    ContinuousOn (hayesBoundaryQ p) (Ioo 0 Real.pi) := by
  intro y hy
  have h1 : ContinuousAt (fun u : ℝ ↦ -(u / Real.sin u)) y :=
    (continuous_id.continuousAt.div Real.continuous_sin.continuousAt
      (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne').neg
  have h2 : ContinuousAt (fun u : ℝ ↦ Real.exp (p - uCot u)) y :=
    Real.continuous_exp.continuousAt.comp
      (continuousAt_const.sub (continuousOn_uCot.continuousAt (isOpen_Ioo.mem_nhds hy)))
  exact (h1.mul h2).continuousWithinAt

private lemma tendsto_hayesBoundaryQ_nhdsGT_zero (p : ℝ) :
    Tendsto (hayesBoundaryQ p) (𝓝[>] 0) (𝓝 (-Real.exp (p - 1))) := by
  have h1 : Tendsto (fun y : ℝ ↦ -(y / Real.sin y)) (𝓝[>] 0) (𝓝 (-1)) :=
    tendsto_div_sin_nhdsGT_zero.neg
  have h2 : Tendsto (fun y : ℝ ↦ Real.exp (p - uCot y)) (𝓝[>] 0) (𝓝 (Real.exp (p - 1))) :=
    (Real.continuous_exp.tendsto (p - 1)).comp (tendsto_const_nhds.sub tendsto_uCot_nhdsGT_zero)
  have hmul := h1.mul h2
  convert hmul using 1
  · ext y; simp [hayesBoundaryQ]
  · simp

private lemma tendsto_hayesBoundaryQ_nhdsLT_pi (p : ℝ) :
    Tendsto (hayesBoundaryQ p) (𝓝[<] Real.pi) atBot := by
  have hinv : Tendsto (fun y : ℝ ↦ (Real.sin y)⁻¹) (𝓝[<] Real.pi) atTop :=
    tendsto_inv_nhdsGT_zero.comp tendsto_sin_nhdsLT_pi
  have hpos : Tendsto (fun y : ℝ ↦ (Real.pi / 2 * Real.exp p) * (Real.sin y)⁻¹)
      (𝓝[<] Real.pi) atTop :=
    Filter.Tendsto.const_mul_atTop (mul_pos (half_pos Real.pi_pos) (Real.exp_pos p)) hinv
  have hdom : Tendsto (fun y : ℝ ↦ -(Real.pi / 2) * Real.exp p * (Real.sin y)⁻¹)
      (𝓝[<] Real.pi) atBot := by
    convert tendsto_neg_atTop_atBot.comp hpos using 1
    ext y; simp only [Function.comp_apply]; ring
  refine tendsto_atBot_mono' (𝓝[<] Real.pi) ?_ hdom
  filter_upwards [Ioo_mem_nhdsLT (half_lt_self Real.pi_pos)] with y hy
  have hy_Ioo : y ∈ Ioo 0 Real.pi := ⟨lt_trans (half_pos Real.pi_pos) hy.1, hy.2⟩
  have hsin : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy_Ioo.1 hy_Ioo.2
  have hcos : Real.cos y < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hy.1 (by linarith [hy.2, Real.pi_pos])
  have hcot_neg : uCot y < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hy_Ioo.1 hcos) hsin
  have hexp : Real.exp p ≤ Real.exp (p - uCot y) := Real.exp_le_exp.mpr (by linarith)
  have hdiv : Real.pi / 2 * (Real.sin y)⁻¹ ≤ y / Real.sin y := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hy.1.le (inv_nonneg.mpr hsin.le)
  have hmul : Real.pi / 2 * (Real.sin y)⁻¹ * Real.exp p ≤
      y / Real.sin y * Real.exp (p - uCot y) :=
    mul_le_mul hdiv hexp (Real.exp_pos p).le (div_nonneg hy_Ioo.1.le hsin.le)
  simp only [hayesBoundaryQ]
  linarith

private lemma exists_hayesBoundaryQ_eq_of_lt {p q a : ℝ} (ha : a ∈ Ioo 0 Real.pi)
    (hq : q < hayesBoundaryQ p a) :
    ∃ y ∈ Ioo a Real.pi, hayesBoundaryQ p y = q := by
  have h3 : ∀ᶠ y in 𝓝[<] Real.pi, hayesBoundaryQ p y < q :=
    (tendsto_hayesBoundaryQ_nhdsLT_pi p).eventually (eventually_lt_atBot q)
  have h4 : ∀ᶠ y in 𝓝[<] Real.pi, y ∈ Ioo a Real.pi := Ioo_mem_nhdsLT ha.2
  obtain ⟨y₂, hy₂_lt, hy₂_mem⟩ := (h3.and h4).exists
  have hsub : Icc a y₂ ⊆ Ioo 0 Real.pi := fun x hx ↦
    ⟨lt_of_lt_of_le ha.1 hx.1, lt_of_le_of_lt hx.2 hy₂_mem.2⟩
  obtain ⟨y, hy_Icc, hy_eq⟩ :=
    intermediate_value_Icc' hy₂_mem.1.le ((continuousOn_hayesBoundaryQ p).mono hsub)
      ⟨hy₂_lt.le, hq.le⟩
  have hy_gt : a < y := by
    rcases eq_or_lt_of_le hy_Icc.1 with rfl | h
    · linarith
    · exact h
  exact ⟨y, ⟨hy_gt, lt_of_le_of_lt hy_Icc.2 hy₂_mem.2⟩, hy_eq⟩

private lemma tendsto_realChar_atTop (p q : ℝ) :
    Tendsto (fun x : ℝ ↦ x - p - q * Real.exp (-x)) atTop atTop := by
  have hexp : Tendsto (fun x : ℝ ↦ q * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := q)).mul
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  have hlin : Tendsto (fun x : ℝ ↦ x - p) atTop atTop :=
    tendsto_id.atTop_add tendsto_const_nhds
  simpa [sub_eq_add_neg] using hlin.atTop_add hexp.neg

private lemma hayes_normalized_mp {p q : ℝ}
    (hstab : ∀ w : ℂ, scalarDelayQuasipoly p q 1 w = 0 → w.re < 0) :
    p < 1 ∧ p + q < 0 ∧
      -(hayesCriticalAngle p) / Real.sin (hayesCriticalAngle p) < q := by
  let g : ℝ → ℝ := fun x ↦ x - p - q * Real.exp (-x)
  have hg_cont : Continuous g :=
    (continuous_id.sub continuous_const).sub
      (continuous_const.mul (Real.continuous_exp.comp continuous_neg))
  have hg_ne : ∀ x : ℝ, 0 ≤ x → g x ≠ 0 := by
    intro x hx hgx
    have hw : scalarDelayQuasipoly p q 1 (x : ℂ) = 0 := by
      simp only [scalarDelayQuasipoly_one, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
        ← Complex.ofReal_mul, ← Complex.ofReal_sub]
      exact_mod_cast hgx
    have hlt := hstab (x : ℂ) hw
    simp at hlt
    linarith
  -- Step 1: Rule out `0 ≤ p + q` via a nonnegative real root.
  have hpq : p + q < 0 := by
    by_contra hnot
    push Not at hnot
    have hg0 : g 0 ≤ 0 := by simp [g]; linarith
    obtain ⟨x₁, hx₁_ge, hx₁_pos⟩ :=
      ((tendsto_realChar_atTop p q).eventually (eventually_ge_atTop (0 : ℝ))).and
        (eventually_ge_atTop (0 : ℝ)) |>.exists
    obtain ⟨x, hx_Icc, hgx⟩ :=
      intermediate_value_Icc hx₁_pos hg_cont.continuousOn ⟨hg0, hx₁_ge⟩
    exact hg_ne x hx_Icc.1 hgx
  -- Step 2: Rule out `1 ≤ p` via a positive real root (when `-e^(p-1) ≤ q`) or Hopf curve root.
  have hp1 : p < 1 := by
    by_contra hnot
    push Not at hnot
    by_cases hq : -Real.exp (p - 1) ≤ q
    · have hp_gt : 1 < p := by
        rcases eq_or_lt_of_le hnot with rfl | hlt
        · simp at hq; linarith
        · exact hlt
      have hg_pm1 : g (p - 1) ≤ 0 := by
        simp only [g]
        have hmul : -q * Real.exp (-(p - 1)) ≤ 1 := by
          calc -q * Real.exp (-(p - 1))
              ≤ Real.exp (p - 1) * Real.exp (-(p - 1)) :=
                mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add]; simp
        linarith
      obtain ⟨x₁, hx₁_val, hx₁_ge⟩ :=
        ((tendsto_realChar_atTop p q).eventually (eventually_ge_atTop (0 : ℝ))).and
          (eventually_ge_atTop (p - 1)) |>.exists
      obtain ⟨x, hx_Icc, hgx⟩ :=
        intermediate_value_Icc hx₁_ge hg_cont.continuousOn ⟨hg_pm1, hx₁_val⟩
      exact hg_ne x (by linarith [hx_Icc.1]) hgx
    · push Not at hq
      have h1 : ∀ᶠ y in 𝓝[>] 0, q < hayesBoundaryQ p y :=
        (tendsto_hayesBoundaryQ_nhdsGT_zero p).eventually (Ioi_mem_nhds hq)
      have h2 : ∀ᶠ y in 𝓝[>] 0, y ∈ Ioo 0 Real.pi := Ioo_mem_nhdsGT Real.pi_pos
      obtain ⟨y₁, hy₁_gt, hy₁_mem⟩ := (h1.and h2).exists
      obtain ⟨y, hy_Ioo, hy_eq⟩ := exists_hayesBoundaryQ_eq_of_lt hy₁_mem hy₁_gt
      have hy_top : y ∈ Ioo 0 Real.pi := ⟨lt_trans hy₁_mem.1 hy_Ioo.1, hy_Ioo.2⟩
      have hzero : scalarDelayQuasipoly p q 1 ⟨p - uCot y, y⟩ = 0 := by
        rw [← hy_eq]
        exact scalarDelayQuasipoly_hayesBoundaryQ_eq_zero p hy_top
      have hre := hstab ⟨p - uCot y, y⟩ hzero
      simp only at hre
      linarith [uCot_lt_one hy_top]
  -- Step 3: Rule out `q ≤ -ζ / sin ζ` via `w = i ζ` or a right-half-plane root with `ζ < y < π`.
  refine ⟨hp1, hpq, ?_⟩
  set ζ := hayesCriticalAngle p
  have hζ_Ioo : ζ ∈ Ioo 0 Real.pi := hayesCriticalAngle_mem_Ioo hp1
  have hcotζ : uCot ζ = p := uCot_hayesCriticalAngle hp1
  have hQζ : hayesBoundaryQ p ζ = -ζ / Real.sin ζ := by
    simp [hayesBoundaryQ, hcotζ, neg_div]
  by_contra hnot
  push Not at hnot
  rcases eq_or_lt_of_le hnot with rfl | hlt
  · have hzero : scalarDelayQuasipoly p (-ζ / Real.sin ζ) 1 ⟨p - uCot ζ, ζ⟩ = 0 := by
      rw [← hQζ]
      exact scalarDelayQuasipoly_hayesBoundaryQ_eq_zero p hζ_Ioo
    have hre := hstab ⟨p - uCot ζ, ζ⟩ hzero
    simp only [hcotζ, sub_self] at hre
    exact lt_irrefl 0 hre
  · obtain ⟨y, hy_Ioo, hy_eq⟩ :=
      exists_hayesBoundaryQ_eq_of_lt (p := p) (q := q) hζ_Ioo (by linarith [hQζ])
    have hy_top : y ∈ Ioo 0 Real.pi := ⟨lt_trans hζ_Ioo.1 hy_Ioo.1, hy_Ioo.2⟩
    have hcot_lt : uCot y < p := by
      calc uCot y < uCot ζ := strictAntiOn_uCot hζ_Ioo hy_top hy_Ioo.1
        _ = p := hcotζ
    have hzero : scalarDelayQuasipoly p q 1 ⟨p - uCot y, y⟩ = 0 := by
      rw [← hy_eq]
      exact scalarDelayQuasipoly_hayesBoundaryQ_eq_zero p hy_top
    have hre := hstab ⟨p - uCot y, y⟩ hzero
    simp only at hre
    linarith

private def IsHayesRegion (p q : ℝ) : Prop :=
  p < 1 ∧ p + q < 0 ∧ -(hayesCriticalAngle p) / Real.sin (hayesCriticalAngle p) < q

private lemma no_imag_zeros_of_isHayesRegion {p q : ℝ} (h : IsHayesRegion p q) (ω : ℝ) :
    scalarDelayQuasipoly p q 1 (Complex.I * (ω : ℂ)) ≠ 0 := by
  -- Step 1: Reduce by conjugate symmetry to `0 ≤ y`.
  suffices hnonneg : ∀ y : ℝ, 0 ≤ y → scalarDelayQuasipoly p q 1 (Complex.I * (y : ℂ)) ≠ 0 by
    rcases le_total 0 ω with hge | hle
    · exact hnonneg ω hge
    · intro h0
      have hstar : Complex.I * ((-ω : ℝ) : ℂ) = star (Complex.I * (ω : ℂ)) := by
        apply Complex.ext <;> simp
      have hconj : scalarDelayQuasipoly p q 1 (Complex.I * ((-ω : ℝ) : ℂ)) = 0 := by
        rw [hstar, scalarDelayQuasipoly_conj, h0, star_zero]
      exact hnonneg (-ω) (neg_nonneg.mpr hle) hconj
  -- Step 2: Exclude `y = 0` via `p + q < 0`, and `0 < y` via `uCot y = p` vs `ζ`.
  intro y hy h0
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · have hre := congr_arg Complex.re h0
    simp [scalarDelayQuasipoly_one] at hre
    linarith [h.2.1]
  · have hre := congr_arg Complex.re h0
    have him := congr_arg Complex.im h0
    have hreI : (Complex.I * (y : ℂ)).re = 0 := by simp
    have himI : (Complex.I * (y : ℂ)).im = y := by simp
    simp only [scalarDelayQuasipoly_one, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_re, Complex.neg_re, Complex.neg_im,
      Complex.zero_re, hreI, himI, neg_zero, Real.exp_zero, one_mul, Real.cos_neg] at hre
    simp only [scalarDelayQuasipoly_one, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, sub_zero, Complex.exp_im, Complex.neg_re,
      Complex.neg_im, Complex.zero_im, hreI, himI, neg_zero, Real.exp_zero, one_mul,
      Real.sin_neg] at him
    have hcos_eq : -p = q * Real.cos y := by linarith
    have hsin_eq : y = -q * Real.sin y := by linarith
    have hsq : p ^ 2 + y ^ 2 = q ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq y
      linear_combination q ^ 2 * hsc + (-p + q * Real.cos y) * hcos_eq +
        (y - q * Real.sin y) * hsin_eq
    rcases le_or_gt 0 q with hq_nonneg | hq_neg
    · have hq_lt : q < -p := by linarith [h.2.1]
      nlinarith
    · set ζ := hayesCriticalAngle p
      have hζ_Ioo : ζ ∈ Ioo 0 Real.pi := hayesCriticalAngle_mem_Ioo h.1
      have hq_bound : -q < ζ / Real.sin ζ := by
        have := h.2.2
        rw [neg_div] at this
        linarith
      have hζ_sq : p ^ 2 + ζ ^ 2 = (ζ / Real.sin ζ) ^ 2 := hayesCriticalAngle_sq_add_sq h.1
      have hy_lt_ζ : y < ζ := by
        have hq2 : q ^ 2 < (ζ / Real.sin ζ) ^ 2 := by
          have : 0 < -q := by linarith
          nlinarith
        have hy2 : y ^ 2 < ζ ^ 2 := by linarith
        nlinarith [hζ_Ioo.1]
      have hy_Ioo : y ∈ Ioo 0 Real.pi := ⟨hy_pos, lt_trans hy_lt_ζ hζ_Ioo.2⟩
      have hcot_y : uCot y = p := by
        rw [uCot, div_eq_iff (Real.sin_pos_of_pos_of_lt_pi hy_Ioo.1 hy_Ioo.2).ne']
        linear_combination Real.cos y * hsin_eq + Real.sin y * hcos_eq
      have hcot_ζ : uCot ζ = p := uCot_hayesCriticalAngle h.1
      have hlt_cot := strictAntiOn_uCot hy_Ioo hζ_Ioo hy_lt_ζ
      linarith

private lemma path_preserves_hurwitz {p_path q_path : ℝ → ℝ}
    (hp_cont : ContinuousOn p_path (Icc 0 1)) (hq_cont : ContinuousOn q_path (Icc 0 1))
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, IsHayesRegion (p_path t) (q_path t))
    (hinit : ∀ w : ℂ, scalarDelayQuasipoly (p_path 0) (q_path 0) 1 w = 0 → w.re < 0) :
    ∀ w : ℂ, scalarDelayQuasipoly (p_path 1) (q_path 1) 1 w = 0 → w.re < 0 := by
  let F : ℝ → ℂ → ℂ := fun t w ↦ scalarDelayQuasipoly (p_path t) (q_path t) 1 w
  -- Step 1: Establish joint continuity of `F` and `∂_w F` on `[0, 1] × ℂ`.
  have hF_diff : ∀ t ∈ Icc (0 : ℝ) 1, Differentiable ℂ (F t) :=
    fun t _ ↦ differentiable_scalarDelayQuasipoly (p_path t) (q_path t) 1
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
    have hp' : ContinuousOn (fun x : ℝ × ℂ ↦ (p_path x.1 : ℂ)) (Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
      Complex.continuous_ofReal.comp_continuousOn
        (hp_cont.comp continuous_fst.continuousOn fun x hx ↦ hx.1)
    have hq' : ContinuousOn (fun x : ℝ × ℂ ↦ (q_path x.1 : ℂ)) (Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
      Complex.continuous_ofReal.comp_continuousOn
        (hq_cont.comp continuous_fst.continuousOn fun x hx ↦ hx.1)
    have hexp : ContinuousOn (fun x : ℝ × ℂ ↦ Complex.exp (-x.2)) (Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
      (Complex.continuous_exp.comp continuous_snd.neg).continuousOn
    have hF_eq : Function.uncurry F =
        fun x : ℝ × ℂ ↦ x.2 - (p_path x.1 : ℂ) - (q_path x.1 : ℂ) * Complex.exp (-x.2) := by
      ext ⟨t, w⟩
      exact scalarDelayQuasipoly_one (p_path t) (q_path t) w
    rw [hF_eq]
    exact (continuous_snd.continuousOn.sub hp').sub (hq'.mul hexp)
  have hF_deriv : ∀ t w, deriv (F t) w = 1 + (q_path t : ℂ) * Complex.exp (-w) := by
    intro t w
    have hFt_eq : F t = fun z : ℂ ↦ z - (p_path t : ℂ) - (q_path t : ℂ) * Complex.exp (-z) :=
      funext (scalarDelayQuasipoly_one (p_path t) (q_path t))
    rw [hFt_eq]
    have hd1 : HasDerivAt (fun z : ℂ ↦ z - (p_path t : ℂ)) 1 w :=
      (hasDerivAt_id w).sub_const _
    have hd2 : HasDerivAt (fun z : ℂ ↦ (q_path t : ℂ) * Complex.exp (-z))
        ((q_path t : ℂ) * (Complex.exp (-w) * (-1))) w :=
      ((hasDerivAt_id w).neg.cexp).const_mul _
    have heq : 1 - (q_path t : ℂ) * (Complex.exp (-w) * (-1)) =
        1 + (q_path t : ℂ) * Complex.exp (-w) := by ring
    exact (heq ▸ hd1.sub hd2).deriv
  have hF'_cont : ContinuousOn (fun x : ℝ × ℂ ↦ deriv (F x.1) x.2) (Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
    have heq : (fun x : ℝ × ℂ ↦ deriv (F x.1) x.2) =
        fun x ↦ 1 + (q_path x.1 : ℂ) * Complex.exp (-x.2) := funext fun x ↦ hF_deriv x.1 x.2
    rw [heq]
    have hq' : ContinuousOn (fun x : ℝ × ℂ ↦ (q_path x.1 : ℂ)) (Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
      Complex.continuous_ofReal.comp_continuousOn
        (hq_cont.comp continuous_fst.continuousOn fun x hx ↦ hx.1)
    have hexp : ContinuousOn (fun x : ℝ × ℂ ↦ Complex.exp (-x.2)) (Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
      (Complex.continuous_exp.comp continuous_snd.neg).continuousOn
    exact continuousOn_const.add (hq'.mul hexp)
  -- Step 2: Uniformly bound right-half-plane roots on `[0, 1]`.
  obtain ⟨t₁, _, ht₁⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), le_rfl, zero_le_one⟩
    (continuous_abs.comp_continuousOn hp_cont)
  obtain ⟨t₂, _, ht₂⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), le_rfl, zero_le_one⟩
    (continuous_abs.comp_continuousOn hq_cont)
  let M : ℝ := max |p_path t₁| |q_path t₂|
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, 0 ≤ w.re → 2 * M + 1 ≤ ‖w‖ → F t w ≠ 0 := by
    intro t ht w hwre hwnorm h0
    have hp_le : |p_path t| ≤ M := le_trans (ht₁ ht) (le_max_left _ _)
    have hq_le : |q_path t| ≤ M := le_trans (ht₂ ht) (le_max_right _ _)
    have hexp : ‖Complex.exp (-w)‖ ≤ 1 := by
      rw [Complex.norm_exp, Complex.neg_re]
      exact Real.exp_le_one_iff.mpr (by linarith)
    have hw_eq : w = (p_path t : ℂ) + (q_path t : ℂ) * Complex.exp (-w) := by
      have h0' : w - (p_path t : ℂ) - (q_path t : ℂ) * Complex.exp (-w) = 0 := by
        simpa only [F, scalarDelayQuasipoly_one] using h0
      linear_combination h0'
    have hle : ‖w‖ ≤ 2 * M := by
      calc ‖w‖ = ‖(p_path t : ℂ) + (q_path t : ℂ) * Complex.exp (-w)‖ := congrArg norm hw_eq
        _ ≤ ‖(p_path t : ℂ)‖ + ‖(q_path t : ℂ) * Complex.exp (-w)‖ := norm_add_le _ _
        _ = |p_path t| + |q_path t| * ‖Complex.exp (-w)‖ := by simp
        _ ≤ M + M * 1 := by
            have : |q_path t| * ‖Complex.exp (-w)‖ ≤ M * 1 :=
              mul_le_mul hq_le hexp (norm_nonneg _) hM
            linarith
        _ = 2 * M := by ring
    linarith
  -- Step 3: Apply Ruan–Wei spectral continuation along the path.
  have himag : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ω : ℝ, F t (Complex.I * (ω : ℂ)) ≠ 0 :=
    fun t ht ω ↦ no_imag_zeros_of_isHayesRegion (hreg t ht) ω
  intro w hw
  exact forall_re_neg_of_no_imag_zeros
    (R := 2 * M + 1) (by linarith) hF_diff hF_cont hF'_cont hbound himag hinit
    ⟨zero_le_one, le_rfl⟩ hw

private lemma convex_comb_lt {t a b c : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ha : a < c) (hb : b < c) :
    (1 - t) * a + t * b < c :=
  convex_Iio c ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

private lemma convex_comb_gt {t a b c : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ha : c < a) (hb : c < b) :
    c < (1 - t) * a + t * b :=
  convex_Ioi c ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

private lemma isHayesRegion_midpoint {u : ℝ} (hu : u ∈ Ioo 0 Real.pi) :
    IsHayesRegion (uCot u) (-(uCot u + u / Real.sin u) / 2) := by
  have hp1 : uCot u < 1 := uCot_lt_one hu
  have hsin : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
  have hcos_lt : Real.cos u < 1 := by
    have hsc := Real.sin_sq_add_cos_sq u
    nlinarith [sq_pos_of_pos hsin]
  have hgap : uCot u < u / Real.sin u := by
    rw [uCot, div_lt_div_iff_of_pos_right hsin]
    nlinarith [hu.1]
  have hζ : hayesCriticalAngle (uCot u) = u := by
    refine hayesCriticalAngle_eq_of_mem_Ioo hp1 hu ?_
    rw [uCot, div_mul_cancel₀ _ hsin.ne']
  refine ⟨hp1, by linarith, ?_⟩
  rw [hζ, neg_div]
  linarith

private lemma hayes_normalized_mpr {p q : ℝ} (h : IsHayesRegion p q) :
    ∀ w : ℂ, scalarDelayQuasipoly p q 1 w = 0 → w.re < 0 := by
  let ζ₀ : ℝ := hayesCriticalAngle (-1)
  have hζ₀_Ioo : ζ₀ ∈ Ioo 0 Real.pi := hayesCriticalAngle_mem_Ioo (by norm_num)
  have hcotζ₀ : uCot ζ₀ = -1 := uCot_hayesCriticalAngle (by norm_num)
  let ζ : ℝ := hayesCriticalAngle p
  have hζ_Ioo : ζ ∈ Ioo 0 Real.pi := hayesCriticalAngle_mem_Ioo h.1
  have hcotζ : uCot ζ = p := uCot_hayesCriticalAngle h.1
  let q₀_mid : ℝ := -(uCot ζ₀ + ζ₀ / Real.sin ζ₀) / 2
  let q_mid : ℝ := -(uCot ζ + ζ / Real.sin ζ) / 2
  have hbase : ∀ w : ℂ, scalarDelayQuasipoly (-1) 0 1 w = 0 → w.re < 0 := by
    intro w hw
    have : w = -1 := by
      have h0 : w - (-1 : ℂ) - 0 * Complex.exp (-w) = 0 := by
        simpa [scalarDelayQuasipoly_one] using hw
      linear_combination h0
    rw [this]; norm_num
  have hreg_base : IsHayesRegion (-1) 0 := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    rw [neg_div]
    exact neg_lt_zero.mpr (div_pos hζ₀_Ioo.1 (Real.sin_pos_of_pos_of_lt_pi hζ₀_Ioo.1 hζ₀_Ioo.2))
  have hreg_m0 : IsHayesRegion (-1) q₀_mid := by
    have hm := isHayesRegion_midpoint hζ₀_Ioo
    change IsHayesRegion (uCot ζ₀) q₀_mid at hm
    rwa [hcotζ₀] at hm
  have hreg_m1 : IsHayesRegion p q_mid := by
    have hm := isHayesRegion_midpoint hζ_Ioo
    change IsHayesRegion (uCot ζ) q_mid at hm
    rwa [hcotζ] at hm
  -- Step 1: Segment `(-1, 0) → (-1, q₀_mid)`.
  have hseg1 : ∀ w : ℂ, scalarDelayQuasipoly (-1) q₀_mid 1 w = 0 → w.re < 0 := by
    have hres := path_preserves_hurwitz
      (p_path := fun _ ↦ -1) (q_path := fun t ↦ (1 - t) * 0 + t * q₀_mid)
      continuousOn_const
      (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)).continuousOn
      (fun t ht ↦ by
        refine ⟨hreg_base.1, ?_, ?_⟩
        · have := convex_comb_lt (a := 0) (b := q₀_mid) (c := 1) ht
            (by linarith [hreg_base.2.1]) (by linarith [hreg_m0.2.1])
          linarith
        · exact convex_comb_gt ht hreg_base.2.2 hreg_m0.2.2)
      (by simpa using hbase)
    simpa using hres
  -- Step 2: Segment `(-1, q₀_mid) → (p, q_mid)` along `u(t) = (1 - t) * ζ₀ + t * ζ`.
  have hseg2 : ∀ w : ℂ, scalarDelayQuasipoly p q_mid 1 w = 0 → w.re < 0 := by
    let u : ℝ → ℝ := fun t ↦ (1 - t) * ζ₀ + t * ζ
    have hu_cont : Continuous u :=
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    have hu_mem : ∀ t ∈ Icc (0 : ℝ) 1, u t ∈ Ioo 0 Real.pi := fun t ht ↦
      ⟨convex_comb_gt ht hζ₀_Ioo.1 hζ_Ioo.1, convex_comb_lt ht hζ₀_Ioo.2 hζ_Ioo.2⟩
    have hp_cont : ContinuousOn (fun t ↦ uCot (u t)) (Icc 0 1) :=
      continuousOn_uCot.comp hu_cont.continuousOn hu_mem
    have hq_cont : ContinuousOn (fun t ↦ -(uCot (u t) + u t / Real.sin (u t)) / 2) (Icc 0 1) := by
      have hdiv : ContinuousOn (fun t ↦ u t / Real.sin (u t)) (Icc 0 1) :=
        hu_cont.continuousOn.div (Real.continuous_sin.comp hu_cont).continuousOn
          fun t ht ↦ (Real.sin_pos_of_pos_of_lt_pi (hu_mem t ht).1 (hu_mem t ht).2).ne'
      exact ((hp_cont.add hdiv).neg).div_const 2
    have hinit2 : ∀ w : ℂ, scalarDelayQuasipoly (uCot (u 0))
        (-(uCot (u 0) + u 0 / Real.sin (u 0)) / 2) 1 w = 0 → w.re < 0 := by
      have hu0 : u 0 = ζ₀ := by simp [u]
      rw [hu0, hcotζ₀]
      simpa [q₀_mid, hcotζ₀] using hseg1
    have hres := path_preserves_hurwitz hp_cont hq_cont
      (fun t ht ↦ isHayesRegion_midpoint (hu_mem t ht)) hinit2
    have hu1 : u 1 = ζ := by simp [u]
    rw [hu1, hcotζ] at hres
    simpa [q_mid, hcotζ] using hres
  -- Step 3: Segment `(p, q_mid) → (p, q)`.
  have hseg3 := path_preserves_hurwitz
    (p_path := fun _ ↦ p) (q_path := fun t ↦ (1 - t) * q_mid + t * q)
    continuousOn_const
    (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)).continuousOn
    (fun t ht ↦ by
      refine ⟨h.1, ?_, ?_⟩
      · have := convex_comb_lt (a := q_mid) (b := q) (c := -p) ht
          (by linarith [hreg_m1.2.1]) (by linarith [h.2.1])
        linarith
      · exact convex_comb_gt ht hreg_m1.2.2 h.2.2)
    (by simpa using hseg2)
  simpa using hseg3

/-- **Hayes's Exact Stability Criterion (1950).**
For `a, b, τ ∈ ℝ` with `0 < τ`, all roots of the scalar delay characteristic quasipolynomial
$z - a - b e^{-\tau z}$ lie in the open left half-plane (`z.re < 0`) if and only if
$$a \tau < 1, \qquad a + b < 0, \qquad -\frac{\zeta}{\sin \zeta} < b \tau,$$
where $\zeta = \mathrm{hayesCriticalAngle}(a \tau) \in (0, \pi)$ is the unique solution of
$\zeta \cos \zeta = (a \tau) \sin \zeta$. -/
theorem hayes_scalarDelay_hurwitzStrip_iff {a b τ : ℝ} (hτ : 0 < τ) :
    (∀ z : ℂ, scalarDelayQuasipoly a b τ z = 0 → z.re < 0) ↔
      a * τ < 1 ∧ a + b < 0 ∧
        -(hayesCriticalAngle (a * τ)) / Real.sin (hayesCriticalAngle (a * τ)) < b * τ := by
  have hnorm_iff :
      (∀ z : ℂ, scalarDelayQuasipoly a b τ z = 0 → z.re < 0) ↔
        (∀ w : ℂ, scalarDelayQuasipoly (a * τ) (b * τ) 1 w = 0 → w.re < 0) := by
    constructor
    · intro h w hw
      let z : ℂ := w / (τ : ℂ)
      have hz_eq : (τ : ℂ) * z = w := mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr hτ.ne')
      have hsc : scalarDelayQuasipoly a b τ z = 0 :=
        (scalarDelayQuasipoly_eq_zero_iff_unit hτ.ne' z).mpr (hz_eq ▸ hw)
      have hre : w.re = τ * z.re := by rw [← hz_eq]; simp
      rw [hre]
      exact mul_neg_of_pos_of_neg hτ (h z hsc)
    · intro h z hz
      have hw : scalarDelayQuasipoly (a * τ) (b * τ) 1 ((τ : ℂ) * z) = 0 :=
        (scalarDelayQuasipoly_eq_zero_iff_unit hτ.ne' z).mp hz
      have hwre : τ * z.re < 0 := by
        simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using
          h ((τ : ℂ) * z) hw
      exact neg_of_mul_neg_right hwre hτ.le
  rw [hnorm_iff]
  have hab : a + b < 0 ↔ a * τ + b * τ < 0 := by
    have : a * τ + b * τ = (a + b) * τ := by ring
    rw [this, mul_neg_iff]
    exact ⟨fun h ↦ Or.inr ⟨h, hτ⟩, fun h ↦ h.elim (fun h1 ↦ absurd hτ h1.2.not_gt) And.left⟩
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := hayes_normalized_mp h
    exact ⟨h1, hab.mpr h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact hayes_normalized_mpr ⟨h1, hab.mp h2, h3⟩

/-- **Exact critical delay margin for pure-delay scalar equations.**
For `b < 0` and `τ > 0`, $x'(t) = b x(t - \tau)$ is Hurwitz stable if and only if
$\tau < \pi / (2 |b|)$. -/
theorem hayes_pureDelay_criticalMargin {b τ : ℝ} (hb : b < 0) (hτ : 0 < τ) :
    (∀ z : ℂ, scalarDelayQuasipoly 0 b τ z = 0 → z.re < 0) ↔
      τ < Real.pi / (2 * |b|) := by
  rw [hayes_scalarDelay_hurwitzStrip_iff hτ]
  simp only [zero_mul, zero_add, hayesCriticalAngle_zero, Real.sin_pi_div_two, div_one,
    zero_lt_one, true_and, hb, abs_of_neg hb]
  rw [lt_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- **Delay-independent stability under strict diagonal dominance (`|b| < -a`).**
If `|b| < -a`, then $z - a - b e^{-\tau z}$ is Hurwitz stable for every delay `τ ≥ 0`. -/
theorem hayes_delayIndependent_of_abs_lt {a b τ : ℝ} (hab : |b| < -a) (hτ : 0 ≤ τ) :
    ∀ z : ℂ, scalarDelayQuasipoly a b τ z = 0 → z.re < 0 := by
  have ha_neg : a < 0 := by linarith [abs_nonneg b]
  have hab_neg : a + b < 0 := by linarith [le_abs_self b]
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · intro z hz
    have hzeq : z = ((a + b : ℝ) : ℂ) := by
      simp only [scalarDelayQuasipoly_zero_delay] at hz
      push_cast
      linear_combination hz
    rw [hzeq]
    simpa using hab_neg
  · rw [hayes_scalarDelay_hurwitzStrip_iff hτ_pos]
    have haτ_neg : a * τ < 0 := mul_neg_of_neg_of_pos ha_neg hτ_pos
    have haτ_lt1 : a * τ < 1 := by linarith
    have hneg_lt := neg_lt_hayesCriticalAngle_div_sin haτ_lt1
    have ha_lt_b : a < b := by linarith [neg_le_abs b]
    have haτ_lt_bτ : a * τ < b * τ := mul_lt_mul_of_pos_right ha_lt_b hτ_pos
    refine ⟨haτ_lt1, hab_neg, ?_⟩
    rw [neg_div]
    linarith

end HayesStability

/-! ### Part 2: Halanay's Nonautonomous Delay Differential Inequality -/

section HalanayInequality

/-- The exact Halanay exponential decay rate `γ` solving `γ = α - β * Real.exp (γ * τ)`
for `0 ≤ β < α` and `0 ≤ τ`. -/
noncomputable def halanayDecayRate (α β τ : ℝ) : ℝ :=
  sSup {γ : ℝ | γ + β * Real.exp (γ * τ) ≤ α}

/-- Unfolding identity for `halanayDecayRate`. -/
theorem halanayDecayRate_def (α β τ : ℝ) :
    halanayDecayRate α β τ = sSup {γ : ℝ | γ + β * Real.exp (γ * τ) ≤ α} := by
  rfl

private lemma halanayDecayRate_eq_ode (α β τ : ℝ) :
    halanayDecayRate α β τ = halanayRate α β τ 0 := by
  rw [halanayDecayRate_def, halanayRate_def]
  congr 1
  ext γ
  simp [halanayCharFun_def, add_comm]

/-- `halanayDecayRate α β τ` solves the transcendental equation `γ + β * exp (γ * τ) = α`. -/
theorem halanayDecayRate_eq {α β τ : ℝ} (hβ : 0 ≤ β) (hτ : 0 ≤ τ) :
    halanayDecayRate α β τ + β * Real.exp (halanayDecayRate α β τ * τ) = α := by
  rw [halanayDecayRate_eq_ode]
  have h := halanayCharFun_halanayRate (a := α) (b := β) (r := τ) (α := 0) hβ hτ
  rw [halanayCharFun_def] at h
  linarith

/-- Unique characterization of `halanayDecayRate α β τ`. -/
theorem halanayDecayRate_eq_iff {α β τ γ : ℝ} (hβ : 0 ≤ β) (hτ : 0 ≤ τ) :
    γ + β * Real.exp (γ * τ) = α ↔ γ = halanayDecayRate α β τ := by
  rw [halanayDecayRate_eq_ode, ← halanayRate_unique hβ hτ, halanayCharFun_def]
  constructor <;> intro h <;> linarith

/-- Positivity of `halanayDecayRate α β τ` when `0 ≤ β < α` and `0 ≤ τ`. -/
theorem halanayDecayRate_pos {α β τ : ℝ} (hβ : 0 ≤ β) (hβα : β < α) (hτ : 0 ≤ τ) :
    0 < halanayDecayRate α β τ := by
  rw [halanayDecayRate_eq_ode]
  exact halanayRate_pos hβ hτ (by linarith)

/-- At zero delay `τ = 0`, `halanayDecayRate α β 0 = α - β`. -/
@[simp]
theorem halanayDecayRate_zero_delay (α β : ℝ) :
    halanayDecayRate α β 0 = α - β := by
  rw [halanayDecayRate_eq_ode, halanayRate_zero_delay, sub_zero]

/-- At zero delay coupling `β = 0`, `halanayDecayRate α 0 τ = α`. -/
@[simp]
theorem halanayDecayRate_zero_right (α τ : ℝ) :
    halanayDecayRate α 0 τ = α := by
  rw [halanayDecayRate_eq_ode, halanayRate_zero_coeff, sub_zero]

/-- `halanayDecayRate` is monotone in the damping coefficient `α`. -/
@[gcongr]
theorem halanayDecayRate_mono_left {α₁ α₂ β τ : ℝ} (hβ : 0 ≤ β) (hτ : 0 ≤ τ)
    (hα : α₁ ≤ α₂) : halanayDecayRate α₁ β τ ≤ halanayDecayRate α₂ β τ := by
  rw [halanayDecayRate_eq_ode, halanayDecayRate_eq_ode]
  exact halanayRate_mono_a hβ hτ hα

/-- `halanayDecayRate` is antitone in the delay coupling coefficient `β ≥ 0`. -/
@[gcongr]
theorem halanayDecayRate_anti_right {α β₁ β₂ τ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂)
    (hτ : 0 ≤ τ) : halanayDecayRate α β₂ τ ≤ halanayDecayRate α β₁ τ := by
  by_contra hlt
  push Not at hlt
  have hβ₂ : 0 ≤ β₂ := le_trans hβ₁ hβ
  have heq₁ := halanayDecayRate_eq (α := α) hβ₁ hτ
  have heq₂ := halanayDecayRate_eq (α := α) hβ₂ hτ
  have hexp : Real.exp (halanayDecayRate α β₁ τ * τ) ≤
      Real.exp (halanayDecayRate α β₂ τ * τ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlt.le hτ)
  have hmul : β₁ * Real.exp (halanayDecayRate α β₁ τ * τ) ≤
      β₂ * Real.exp (halanayDecayRate α β₂ τ * τ) :=
    mul_le_mul hβ hexp (Real.exp_pos _).le hβ₂
  linarith

/-- `halanayDecayRate` is antitone in the delay `τ ≥ 0` when `0 ≤ β ≤ α`. -/
@[gcongr]
theorem halanayDecayRate_anti_delay {α β τ₁ τ₂ : ℝ} (hβ : 0 ≤ β) (hβα : β ≤ α)
    (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) :
    halanayDecayRate α β τ₂ ≤ halanayDecayRate α β τ₁ := by
  rw [halanayDecayRate_eq_ode, halanayDecayRate_eq_ode]
  exact halanayRate_antitone_delay hβ (by linarith) hτ₁ hτ

/-- **Classical Halanay delay differential inequality (constant coefficients).**
If `0 ≤ β < α`, `0 ≤ τ`, `u` is continuous on `[-τ, ∞)` with `u(s) ≤ M` on `[-τ, 0]`, and its
right derivative satisfies $u'(t) \le -\alpha u(t) + \beta \sup_{s \in [t-\tau, t]} u(s)$ for all
$t \ge 0$, then $u(t) \le M e^{-\gamma t}$ where
$\gamma = \mathrm{halanayDecayRate}(\alpha, \beta, \tau)$. -/
theorem halanay_delayDifferential_inequality_const
    {u u' : ℝ → ℝ} {α β τ M : ℝ}
    (hβ : 0 ≤ β) (hβα : β < α) (hτ : 0 ≤ τ) (hM : 0 ≤ M)
    (hu_cont : ContinuousOn u (Ici (-τ)))
    (hu_init : ∀ s ∈ Icc (-τ) 0, u s ≤ M)
    (hu_deriv : ∀ t ≥ 0, HasDerivWithinAt u (u' t) (Ici t) t)
    (hu_ineq : ∀ t ≥ 0, u' t ≤ -α * u t + β * sSup (u '' Icc (t - τ) t)) :
    ∀ t ≥ 0, u t ≤ M * Real.exp (-halanayDecayRate α β τ * t) := by
  rw [halanayDecayRate_eq_ode]
  refine le_mul_exp_of_upperRightDini_le_classical hβ hτ hβα hM hu_cont hu_init ?_
  intro t ht
  rw [Real.upperRightDini_eq_of_hasDerivWithinAt (hu_deriv t ht), delayWindowSup_eq_sSup_Icc]
  exact_mod_cast hu_ineq t ht

/-- **Halanay's Nonautonomous Delay Differential Inequality.**
If `α(t) ≥ α₀ > β₀ ≥ β(t)` for all `t ≥ 0` with `β₀ ≥ 0`, `τ ≥ 0`, and a nonnegative continuous
function `u` on `[-τ, ∞)` satisfies `u(s) ≤ M` on `[-τ, 0]` and
$u'(t) \le -\alpha(t) u(t) + \beta(t) \sup_{s \in [t-\tau, t]} u(s)$ for all $t \ge 0$, then
$u(t) \le M e^{-\gamma t}$ for all $t \ge 0$, with
$\gamma = \mathrm{halanayDecayRate}(\alpha_0, \beta_0, \tau) > 0$. -/
theorem halanay_delayDifferential_inequality
    {u u' α β : ℝ → ℝ} {α₀ β₀ τ M : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβα : β₀ < α₀) (hτ : 0 ≤ τ) (hM : 0 ≤ M)
    (hα : ∀ t ≥ 0, α₀ ≤ α t)
    (hβ : ∀ t ≥ 0, β t ≤ β₀)
    (hu_nonneg : ∀ t ≥ -τ, 0 ≤ u t)
    (hu_cont : ContinuousOn u (Ici (-τ)))
    (hu_init : ∀ s ∈ Icc (-τ) 0, u s ≤ M)
    (hu_deriv : ∀ t ≥ 0, HasDerivWithinAt u (u' t) (Ici t) t)
    (hu_ineq : ∀ t ≥ 0, u' t ≤ -α t * u t + β t * sSup (u '' Icc (t - τ) t)) :
    ∀ t ≥ 0, u t ≤ M * Real.exp (-halanayDecayRate α₀ β₀ τ * t) := by
  refine halanay_delayDifferential_inequality_const hβ₀ hβα hτ hM hu_cont hu_init hu_deriv ?_
  intro t ht
  have hut : 0 ≤ u t := hu_nonneg t (by linarith)
  have hS_nonneg : 0 ≤ sSup (u '' Icc (t - τ) t) := by
    rw [← delayWindowSup_eq_sSup_Icc]
    exact delayWindowSup_nonneg fun s hs ↦ hu_nonneg (t + s) (by linarith [hs.1])
  have h1 : -α t * u t ≤ -α₀ * u t := by nlinarith [hα t ht]
  have h2 : β t * sSup (u '' Icc (t - τ) t) ≤ β₀ * sSup (u '' Icc (t - τ) t) :=
    mul_le_mul_of_nonneg_right (hβ t ht) hS_nonneg
  linarith [hu_ineq t ht]

end HalanayInequality

/-! ### Part 3: Sharpness and Pure-Delay Examples -/

section Examples

-- Sharpness example for Halanay's inequality: `α₀ = 2`, `β₀ = 1`, `τ = 1`, `u(t) = exp (-γ t)`.
example :
    let γ : ℝ := halanayDecayRate 2 1 1
    let u : ℝ → ℝ := fun t ↦ Real.exp (-γ * t)
    0 < γ ∧
      (∀ t ≥ 0, HasDerivAt u (-γ * u t) t) ∧
      (∀ t ≥ 0, -γ * u t = -2 * u t + 1 * sSup (u '' Icc (t - 1) t)) ∧
      (∀ t ≥ 0, u t ≤ Real.exp γ * Real.exp (-γ * t)) := by
  intro γ u
  have hγ_pos : 0 < γ := halanayDecayRate_pos (by norm_num) (by norm_num) (by norm_num)
  have hγ_eq : γ + 1 * Real.exp (γ * 1) = 2 :=
    halanayDecayRate_eq (by norm_num) (by norm_num)
  have hderiv : ∀ t ≥ 0, HasDerivAt u (-γ * u t) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ -γ * s) (-γ) t := by
      simpa using (hasDerivAt_id t).const_mul (-γ)
    simpa [u, mul_comm] using hlin.exp
  have hsup : ∀ t : ℝ, sSup (u '' Icc (t - 1) t) = Real.exp γ * u t := by
    intro t
    have hmax : IsGreatest (u '' Icc (t - 1) t) (u (t - 1)) := by
      refine ⟨⟨t - 1, ⟨le_rfl, by linarith⟩, rfl⟩, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      exact Real.exp_le_exp.mpr (by nlinarith [hs.1])
    rw [hmax.csSup_eq]
    simp only [u]
    rw [← Real.exp_add]
    congr 1; ring
  refine ⟨hγ_pos, hderiv, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · rw [hsup t]
    have h1 : Real.exp γ = 2 - γ := by simpa using eq_sub_of_add_eq' hγ_eq
    rw [h1]; ring
  · have hle : (1 : ℝ) ≤ Real.exp γ := Real.one_le_exp hγ_pos.le
    simpa [u] using mul_le_mul_of_nonneg_right hle (Real.exp_pos (-γ * t)).le

-- Pure-delay Hurwitz stability example: `z + exp (-z) = 0` is stable since `1 < π / 2`.
example : ∀ z : ℂ, scalarDelayQuasipoly 0 (-1) 1 z = 0 → z.re < 0 := by
  rw [hayes_pureDelay_criticalMargin (by norm_num) (by norm_num)]
  norm_num
  linarith [Real.pi_gt_three]

-- Pure-delay instability example: `z + 2 * exp (-z) = 0` has an unstable root since `1 > π / 4`.
example : ∃ z : ℂ, scalarDelayQuasipoly 0 (-2) 1 z = 0 ∧ 0 ≤ z.re := by
  by_contra h
  push Not at h
  have hlt := (hayes_pureDelay_criticalMargin (b := -2) (τ := 1)
    (by norm_num) (by norm_num)).mp h
  norm_num at hlt
  linarith [Real.pi_lt_four]

end Examples

end PaperLib.Dynamics.Nonautonomous

end
