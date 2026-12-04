/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.Virasoro.CoadjointOrbit

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Cotangent Field Poisson Brackets, Smeared Bol/Virasoro Generators, and Projective Involutivity

Develops the variational and Hamiltonian Poisson-bracket formalism on the smooth cotangent phase
space `SmoothCircleVect × SmoothCircleVect` of `2π`-periodic scalar fields `(u, v)` on `S¹`:

1. **`L²(S¹)` pairing nondegeneracy and unique cotangent variational gradients**:
   - `circleL2Pairing`: the periodic `L²([0, 2π])` bilinear pairing `∫_0^{2π} f(x) g(x) dx`.
   - `eq_zero_of_circleL2Pairing_self_eq_zero` and `eq_of_circleL2Pairing_eq`:
     positive-definiteness and nondegeneracy on `SmoothCircleVect`.
   - `HasCircleCotangentGrad`: directional Gâteaux derivative representation of `(δu F, δv F)` and
     its uniqueness theorem `HasCircleCotangentGrad.unique`.
   - `circleCotangentBracket`: canonical cotangent field Poisson bracket
     `∫_0^{2π} (δuF δvG - δvF δuG) dx`, `L²`-pairing decomposition
     (`circleCotangentBracket_eq_sub_circleL2Pairing`), skew-symmetry, alternating vanishing,
     and rewriting an `L²`-pairing chain-rule derivative into bracket form
     (`hasDerivAt_along_circleHamiltonianFlow`).
2. **Smeared Bol/Virasoro generator and canonical constraint brackets on `S¹`**:
   - `smearedBolFunctional`: `J_q[μ](u, v) = ∫_0^{2π} μ(x) (v(x) u'(x) + 2 v'(x) u(x) + q v'''(x))`
     together with its exact cotangent variational gradient (`hasCircleCotangentGrad_smearedBol`)
     and the Virasoro Lie–Poisson bracket `smearedBolFunctional_bracket`:
     `{J_q[μ], J_q[λ]} = -J_q[⁅μ, λ⁆]`.
   - `smearedQuadKinetic` (`∫ μ (v² / 2)`) and `smearedKineticDeriv` (`∫ η (v' v)`, equal via
     periodic integration by parts to `-smearedQuadKinetic (derivVect η)`): exact
     variational gradients, first-class closure `{K[μ], K[λ]} = 0` and
     `{K[μ], J_q[λ]} = ∫ (3 μ λ' + μ' λ) (v² / 2) = -∫ (2 λ μ' (v² / 2) + 3 μ λ (v v'))`, plus
     the inhomogeneous second-class bracket `{(v' v)[η], J_q[μ]}` and a non-vanishing witness.
3. **Projective quadratic kinetic functional: involutivity and scalar covariance**:
   - `projectiveKineticDensity`: `T_q(u, v) = (1/2) u v² - (q/4) (v')² + (q/2) v v''` satisfying
     `2 (T_q(u, v))' = v · bolOperator3 u q v`, and its smeared functional
     `smearedProjectiveKinetic`.
   - Exact cotangent variational gradient (`hasCircleCotangentGrad_smearedProjectiveKinetic`),
     **exact mutual involutivity** `{T_q[μ], T_q[λ]} = 0`
     (`smearedProjectiveKinetic_bracket_zero`), and **spatial scalar covariance**
     `{T_q[μ], J_q[ξ]} = -∫ μ ξ (T_q(u, v))'` (`smearedProjectiveKinetic_bracket_bol`).

## Main declarations

* `Dynamics.circleL2Pairing`, `Dynamics.eq_zero_of_circleL2Pairing_self_eq_zero`,
  `Dynamics.eq_of_circleL2Pairing_eq`, `Dynamics.HasCircleCotangentGrad`,
  `Dynamics.HasCircleCotangentGrad.unique`, `Dynamics.circleCotangentBracket`,
  `Dynamics.circleCotangentBracket_eq_sub_circleL2Pairing`,
  `Dynamics.circleCotangentBracket_swap`, `Dynamics.circleCotangentBracket_self`,
  `Dynamics.hasDerivAt_along_circleHamiltonianFlow`.
* `Dynamics.smearedBolFunctional`, `Dynamics.smearedBolGradU`, `Dynamics.smearedBolGradV`,
  `Dynamics.hasCircleCotangentGrad_smearedBol`, `Dynamics.smearedBolFunctional_bracket`.
* `Dynamics.smearedQuadKinetic`, `Dynamics.hasCircleCotangentGrad_smearedQuadKinetic`,
  `Dynamics.smearedQuadKinetic_bracket_self`, `Dynamics.smearedQuadKinetic_bracket_bol`,
  `Dynamics.smearedKineticDeriv`, `Dynamics.smearedKineticDeriv_eq_neg_quadKinetic`,
  `Dynamics.hasCircleCotangentGrad_smearedKineticDeriv`,
  `Dynamics.smearedKineticDeriv_bracket_bol`, `Dynamics.smearedKineticDeriv_bracket_bol_ne_zero`.
* `Dynamics.projectiveKineticDensity`, `Dynamics.deriv_projectiveKineticDensity`,
  `Dynamics.smearedProjectiveKinetic`, `Dynamics.projectiveKineticGradU`,
  `Dynamics.projectiveKineticGradV`, `Dynamics.hasCircleCotangentGrad_smearedProjectiveKinetic`,
  `Dynamics.smearedProjectiveKinetic_bracket_zero`,
  `Dynamics.smearedProjectiveKinetic_bracket_bol`.
-/

public section

open Filter Function LieAlgebra.Virasoro MeasureTheory
open scoped ContDiff Topology

namespace Dynamics

/-! ### 1. Periodic Calculus Helpers and `L²(S¹)` Nondegeneracy -/

private lemma contDiff_deriv_of_top {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) := by
  refine contDiff_of_differentiable_iteratedDeriv fun m _ ↦ ?_
  rw [iteratedDeriv_eq_iterate, ← iteratedDeriv_one, iteratedDeriv_eq_iterate,
    ← Function.iterate_add_apply, ← iteratedDeriv_eq_iterate]
  exact hf.differentiable_iteratedDeriv (m + 1)
    (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top (m + 1)))

private lemma periodic_deriv_of_periodic {f : ℝ → ℝ} (hf_per : Periodic f (2 * Real.pi)) :
    Periodic (deriv f) (2 * Real.pi) := fun x ↦ by
  have hsh : (fun y ↦ f (y + 2 * Real.pi)) = f := funext hf_per
  calc
    deriv f (x + 2 * Real.pi) = deriv (fun y ↦ f (y + 2 * Real.pi)) x :=
      (deriv_comp_add_const f (2 * Real.pi) x).symm
    _ = deriv f x := by rw [hsh]

private lemma periodic_integral_deriv_mul_smooth {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hf_per : Periodic f (2 * Real.pi)) (hg_per : Periodic g (2 * Real.pi)) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), deriv f x * g x) =
      -(∫ x in (0 : ℝ)..(2 * Real.pi), f x * deriv g x) := by
  have hfp : ContDiff ℝ ∞ (deriv f) := contDiff_deriv_of_top hf
  have hgp : ContDiff ℝ ∞ (deriv g) := contDiff_deriv_of_top hg
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := 2 * Real.pi) (u := g) (u' := deriv g) (v := f) (v' := deriv f)
    (fun x _ ↦ (hg.differentiable (by simp) x).hasDerivAt)
    (fun x _ ↦ (hf.differentiable (by simp) x).hasDerivAt)
    (hgp.continuous.intervalIntegrable _ _) (hfp.continuous.intervalIntegrable _ _)
  have hbd : g (2 * Real.pi) * f (2 * Real.pi) - g 0 * f 0 = 0 := by
    have hg0 := hg_per 0; have hf0 := hf_per 0
    simp only [zero_add] at hg0 hf0
    rw [hg0, hf0, sub_self]
  have hc1 : (∫ x in (0 : ℝ)..(2 * Real.pi), deriv f x * g x) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), g x * deriv f x :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have hc2 : (∫ x in (0 : ℝ)..(2 * Real.pi), deriv g x * f x) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), f x * deriv g x :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  rw [hc1, hibp, hbd, zero_sub, hc2]

private lemma periodic_integral_deriv_eq_zero {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf_per : Periodic f (2 * Real.pi)) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), deriv f x) = 0 := by
  have hfp : ContDiff ℝ ∞ (deriv f) := contDiff_deriv_of_top hf
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ (hf.differentiable (by simp) x).hasDerivAt)
    (hfp.continuous.intervalIntegrable _ _)]
  have h0 := hf_per 0
  simp only [zero_add] at h0
  rw [h0, sub_self]

private lemma hasDerivAt_iteratedDeriv_two (w : SmoothCircleVect) (x : ℝ) :
    HasDerivAt (deriv w) (iteratedDeriv 2 w x) x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (w.contDiff_deriv.differentiable (by simp) x).hasDerivAt

private lemma hasDerivAt_iteratedDeriv_three (w : SmoothCircleVect) (x : ℝ) :
    HasDerivAt (iteratedDeriv 2 w) (iteratedDeriv 3 w x) x := by
  have h := ((w.contDiff_iteratedDeriv 2).differentiable (by simp) x).hasDerivAt
  rwa [← iteratedDeriv_succ] at h

private lemma cont_bolOperator3 (q : ℝ) (u v : SmoothCircleVect) :
    Continuous (bolOperator3 u q v) := by
  have hfn : bolOperator3 u q v = fun x ↦
      v x * deriv u x + 2 * deriv v x * u x + q * iteratedDeriv 3 v x :=
    funext (bolOperator3_def u q v)
  rw [hfn]
  exact ((v.continuous.mul u.contDiff_deriv.continuous).add
    ((continuous_const.mul v.contDiff_deriv.continuous).mul u.continuous)).add
    (continuous_const.mul (v.contDiff_iteratedDeriv 3).continuous)

/-- Periodic `L²([0, 2π])` pairing `∫_0^{2π} f(x) g(x) dx` of two real functions on `S¹`. -/
noncomputable def circleL2Pairing (f g : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi), f x * g x

theorem circleL2Pairing_def (f g : ℝ → ℝ) :
    circleL2Pairing f g = ∫ x in (0 : ℝ)..(2 * Real.pi), f x * g x := by rfl

theorem circleL2Pairing_comm (f g : ℝ → ℝ) :
    circleL2Pairing f g = circleL2Pairing g f :=
  intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _

/-- **Positive-definiteness of `circleL2Pairing` on `SmoothCircleVect`**:
if `∫_0^{2π} g(x)² dx = 0` for `g : SmoothCircleVect`, then `g = 0`. -/
theorem eq_zero_of_circleL2Pairing_self_eq_zero {g : SmoothCircleVect}
    (h : circleL2Pairing g g = 0) : g = 0 := by
  apply SmoothCircleVect.ext
  ext x₀
  rw [SmoothCircleVect.zero_apply]
  by_contra hx₀
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let k : ℤ := ⌊x₀ / (2 * Real.pi)⌋
  let y : ℝ := x₀ - k * (2 * Real.pi)
  have hy_eq : g y = g x₀ := by
    have hp := g.periodic.zsmul (-k) x₀
    simpa [y, zsmul_eq_mul, sub_eq_add_neg] using hp
  have hy_lo : 0 ≤ y := by
    dsimp [y, k]
    have hle := (le_div_iff₀ h2pi).mp (Int.floor_le (x₀ / (2 * Real.pi)))
    linarith
  have hy_hi : y < 2 * Real.pi := by
    dsimp [y, k]
    have hlt := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (x₀ / (2 * Real.pi)))
    linarith
  have hpos_y : 0 < g y * g y := mul_self_pos.mpr (by rw [hy_eq]; exact hx₀)
  have hcont : Continuous (fun x ↦ g x * g x) := g.continuous.mul g.continuous
  have hnhds : ∀ᶠ x in 𝓝 y, 0 < g x * g x :=
    hcont.continuousAt.eventually (isOpen_Ioi.mem_nhds hpos_y)
  rcases Metric.eventually_nhds_iff.mp hnhds with ⟨ε, hε, hball⟩
  have hpos_int : 0 < circleL2Pairing g g := by
    rw [circleL2Pairing_def]
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ mul_self_nonneg (g x))
      (hcont.intervalIntegrable _ _)]
    refine ⟨h2pi, ?_⟩
    by_cases hy0 : y = 0
    · let r := min (ε / 2) Real.pi
      have hr : 0 < r := lt_min (by linarith) Real.pi_pos
      have hsub : Set.Ioo 0 r ⊆
          Function.support (fun x ↦ g x * g x) ∩ Set.Ioc 0 (2 * Real.pi) := by
        intro x hx
        refine ⟨Function.mem_support.mpr (hball ?_).ne', ⟨hx.1, ?_⟩⟩
        · rw [Real.dist_eq, hy0, sub_zero, abs_of_pos hx.1]
          exact lt_of_lt_of_le hx.2 (le_trans (min_le_left _ _) (by linarith))
        · exact le_trans hx.2.le (le_trans (min_le_right _ _) (by linarith [Real.pi_pos]))
      exact lt_of_lt_of_le ((Measure.measure_Ioo_pos volume).mpr hr) (measure_mono hsub)
    · have hy_pos : 0 < y := lt_of_le_of_ne hy_lo (Ne.symm hy0)
      let δ := min (ε / 2) (min y (2 * Real.pi - y))
      have hδ : 0 < δ := lt_min (by linarith) (lt_min hy_pos (by linarith))
      have hsub : Set.Ioo (y - δ) (y + δ) ⊆
          Function.support (fun x ↦ g x * g x) ∩ Set.Ioc 0 (2 * Real.pi) := by
        intro x hx
        have hδ1 : δ ≤ ε / 2 := min_le_left _ _
        have hδ2 : δ ≤ y := le_trans (min_le_right _ _) (min_le_left _ _)
        have hδ3 : δ ≤ 2 * Real.pi - y := le_trans (min_le_right _ _) (min_le_right _ _)
        refine ⟨Function.mem_support.mpr (hball ?_).ne', ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hlt_ab : y - δ < y + δ := by linarith
      exact lt_of_lt_of_le ((Measure.measure_Ioo_pos volume).mpr hlt_ab) (measure_mono hsub)
  linarith

/-- **Nondegeneracy of `circleL2Pairing` on `SmoothCircleVect`**:
if `∫_0^{2π} g₁(x) η(x) dx = ∫_0^{2π} g₂(x) η(x) dx` for every `η : SmoothCircleVect`,
then `g₁ = g₂`. -/
theorem eq_of_circleL2Pairing_eq {g₁ g₂ : SmoothCircleVect}
    (h : ∀ η : SmoothCircleVect, circleL2Pairing g₁ η = circleL2Pairing g₂ η) :
    g₁ = g₂ := by
  let d : SmoothCircleVect := g₁ - g₂
  have hdiff : circleL2Pairing d d = 0 := by
    have hi1 : IntervalIntegrable (fun x ↦ g₁ x * d x) volume 0 (2 * Real.pi) :=
      (g₁.continuous.mul d.continuous).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x ↦ g₂ x * d x) volume 0 (2 * Real.pi) :=
      (g₂.continuous.mul d.continuous).intervalIntegrable _ _
    have hsub : circleL2Pairing d d = circleL2Pairing g₁ d - circleL2Pairing g₂ d := by
      rw [circleL2Pairing_def, circleL2Pairing_def, circleL2Pairing_def,
        ← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        simp only [d, SmoothCircleVect.sub_apply]; ring
    rw [hsub, h d, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_circleL2Pairing_self_eq_zero hdiff)

/-! ### 2. Cotangent Variational Gradients and Canonical Circle Field Poisson Bracket -/

/-- Directional variational gradient `(δu, δv)` of a smooth circle phase-space functional
`F : SmoothCircleVect × SmoothCircleVect → ℝ` at `(u, v)` with respect to `circleL2Pairing`. -/
def HasCircleCotangentGrad (F : SmoothCircleVect × SmoothCircleVect → ℝ)
    (u v δu δv : SmoothCircleVect) : Prop :=
  ∀ du dv : SmoothCircleVect,
    HasDerivAt (fun ε : ℝ ↦ F (u + ε • du, v + ε • dv))
      (circleL2Pairing δu du + circleL2Pairing δv dv) 0

theorem hasCircleCotangentGrad_def (F : SmoothCircleVect × SmoothCircleVect → ℝ)
    (u v δu δv : SmoothCircleVect) :
    HasCircleCotangentGrad F u v δu δv ↔
      ∀ du dv : SmoothCircleVect,
        HasDerivAt (fun ε : ℝ ↦ F (u + ε • du, v + ε • dv))
          (circleL2Pairing δu du + circleL2Pairing δv dv) 0 := Iff.rfl

/-- **Uniqueness of cotangent variational gradients on `SmoothCircleVect`**:
any two pairs `(δu₁, δv₁)` and `(δu₂, δv₂)` representing the directional variation of `F` at
`(u, v)` coincide identically. -/
theorem HasCircleCotangentGrad.unique {F : SmoothCircleVect × SmoothCircleVect → ℝ}
    {u v δu₁ δv₁ δu₂ δv₂ : SmoothCircleVect}
    (h₁ : HasCircleCotangentGrad F u v δu₁ δv₁)
    (h₂ : HasCircleCotangentGrad F u v δu₂ δv₂) :
    δu₁ = δu₂ ∧ δv₁ = δv₂ := by
  have hzero : ∀ g : SmoothCircleVect, circleL2Pairing g (0 : SmoothCircleVect) = 0 := fun g ↦ by
    simp [circleL2Pairing_def]
  refine ⟨eq_of_circleL2Pairing_eq fun du ↦ ?_, eq_of_circleL2Pairing_eq fun dv ↦ ?_⟩
  · have hu := (h₁ du 0).unique (h₂ du 0)
    simpa [hzero] using hu
  · have hv := (h₁ 0 dv).unique (h₂ 0 dv)
    simpa [hzero] using hv

/-- Canonical cotangent Poisson bracket on `S¹` evaluated on variational gradient pairs
`(δuF, δvF)` and `(δuG, δvG)`:
`{F, G} = ∫_0^{2π} (δuF(x) δvG(x) - δvF(x) δuG(x)) dx`. -/
noncomputable def circleCotangentBracket (δuF δvF δuG δvG : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi), (δuF x * δvG x - δvF x * δuG x)

theorem circleCotangentBracket_def (δuF δvF δuG δvG : ℝ → ℝ) :
    circleCotangentBracket δuF δvF δuG δvG =
      ∫ x in (0 : ℝ)..(2 * Real.pi), (δuF x * δvG x - δvF x * δuG x) := by rfl

/-- Skew-symmetry of `circleCotangentBracket`. -/
theorem circleCotangentBracket_swap (δuF δvF δuG δvG : ℝ → ℝ) :
    circleCotangentBracket δuG δvG δuF δvF = -circleCotangentBracket δuF δvF δuG δvG := by
  rw [circleCotangentBracket_def, circleCotangentBracket_def, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Alternating property `{F, F} = 0` of `circleCotangentBracket`. -/
@[simp, grind =]
theorem circleCotangentBracket_self (δuF δvF : ℝ → ℝ) :
    circleCotangentBracket δuF δvF δuF δvF = 0 := by
  rw [circleCotangentBracket_def]
  have hcongr : (∫ x in (0 : ℝ)..(2 * Real.pi), (δuF x * δvF x - δvF x * δuF x)) =
      ∫ _ in (0 : ℝ)..(2 * Real.pi), (0 : ℝ) :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hcongr, intervalIntegral.integral_zero]

/-- Algebraic decomposition of `circleCotangentBracket` in terms of `circleL2Pairing`:
`{F, G} = ⟨δuF, δvG⟩ - ⟨δvF, δuG⟩`. -/
theorem circleCotangentBracket_eq_sub_circleL2Pairing (δuF δvF δuG δvG : SmoothCircleVect) :
    circleCotangentBracket δuF δvF δuG δvG =
      circleL2Pairing δuF δvG - circleL2Pairing δvF δuG := by
  have hi1 : IntervalIntegrable (fun x ↦ δuF x * δvG x) volume 0 (2 * Real.pi) :=
    (δuF.continuous.mul δvG.continuous).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x ↦ δvF x * δuG x) volume 0 (2 * Real.pi) :=
    (δvF.continuous.mul δuG.continuous).intervalIntegrable _ _
  rw [circleCotangentBracket_def, circleL2Pairing_def, circleL2Pairing_def,
    intervalIntegral.integral_sub hi1 hi2]

/-- Reformulates a chain-rule derivative in `L²`-pairing Hamiltonian form
`⟨δuF, δvH⟩ + ⟨δvF, -δuH⟩` as `circleCotangentBracket δuF δvF δuH δvH`. -/
theorem hasDerivAt_along_circleHamiltonianFlow {Φ : ℝ → ℝ}
    {δuF δvF δuH δvH : SmoothCircleVect} {t₀ : ℝ}
    (hchain : HasDerivAt Φ (circleL2Pairing δuF δvH + circleL2Pairing δvF (⇑(-δuH))) t₀) :
    HasDerivAt Φ (circleCotangentBracket δuF δvF δuH δvH) t₀ := by
  refine hchain.congr_deriv ?_
  rw [circleCotangentBracket_eq_sub_circleL2Pairing, sub_eq_add_neg]
  congr 1
  rw [circleL2Pairing_def, circleL2Pairing_def, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun _ _ ↦ by
    simp only [SmoothCircleVect.neg_apply]; ring

/-! ### 3. Smeared Bol/Virasoro Generator and Kinetic Constraint Brackets on `S¹` -/

/-- Smeared third-order Bol / Virasoro coadjoint generator on
`SmoothCircleVect × SmoothCircleVect`:
`J_q[μ](u, v) = ∫_0^{2π} μ(x) (v(x) u'(x) + 2 v'(x) u(x) + q v'''(x)) dx`. -/
noncomputable def smearedBolFunctional (q : ℝ) (μ : SmoothCircleVect)
    (z : SmoothCircleVect × SmoothCircleVect) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi), μ x * bolOperator3 z.1 q z.2 x

theorem smearedBolFunctional_def (q : ℝ) (μ u v : SmoothCircleVect) :
    smearedBolFunctional q μ (u, v) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), μ x * bolOperator3 u q v x := by rfl

/-- First variational gradient `δu(J_q[μ])(u, v) = ⁅μ, v⁆ = μ v' - μ' v`. -/
noncomputable def smearedBolGradU (μ v : SmoothCircleVect) : SmoothCircleVect :=
  ⁅μ, v⁆

@[simp, grind =]
theorem smearedBolGradU_apply (μ v : SmoothCircleVect) (x : ℝ) :
    smearedBolGradU μ v x = μ x * deriv v x - deriv μ x * v x :=
  SmoothCircleVect.lie_apply μ v x

/-- Second variational gradient `δv(J_q[μ])(u, v) = -bolOperator3 u q μ`. -/
noncomputable def smearedBolGradV (q : ℝ) (μ u : SmoothCircleVect) : SmoothCircleVect :=
  -(infinitesimalCoadjoint μ ⟨u, q⟩).potential

@[simp, grind =]
theorem smearedBolGradV_apply (q : ℝ) (μ u : SmoothCircleVect) (x : ℝ) :
    smearedBolGradV q μ u x = -bolOperator3 u q μ x := by
  simp [smearedBolGradV, infinitesimalCoadjoint_potential_apply]

/-- Periodic skew-symmetry of `bolOperator3` on `S¹` via integration by parts. -/
theorem integral_smul_bolOperator3_ibp (q : ℝ) (μ u v : SmoothCircleVect) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), μ x * bolOperator3 u q v x) =
      -(∫ x in (0 : ℝ)..(2 * Real.pi), v x * bolOperator3 u q μ x) := by
  let fprod : ℝ → ℝ := fun s ↦ μ s * u s
  have hfprod_cd : ContDiff ℝ ∞ fprod := μ.contDiff.mul u.contDiff
  have hfprod_per : Periodic fprod (2 * Real.pi) := μ.periodic.mul u.periodic
  have hd_prod : ∀ x, deriv fprod x = deriv μ x * u x + μ x * deriv u x := fun x ↦
    ((μ.differentiable x).hasDerivAt.fun_mul (u.differentiable x).hasDerivAt).deriv
  have hibp_mid : (∫ x in (0 : ℝ)..(2 * Real.pi), (2 : ℝ) * (μ x * u x) * deriv v x) =
      -(∫ x in (0 : ℝ)..(2 * Real.pi), (2 : ℝ) * (deriv μ x * u x + μ x * deriv u x) * v x) := by
    have h := periodic_integral_deriv_mul_smooth hfprod_cd v.contDiff hfprod_per v.periodic
    have hl : (∫ x in (0 : ℝ)..(2 * Real.pi), (2 : ℝ) * (μ x * u x) * deriv v x) =
        (2 : ℝ) * ∫ x in (0 : ℝ)..(2 * Real.pi), fprod x * deriv v x := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [fprod]; ring
    have hr : (∫ x in (0 : ℝ)..(2 * Real.pi),
        (2 : ℝ) * (deriv μ x * u x + μ x * deriv u x) * v x) =
        (2 : ℝ) * ∫ x in (0 : ℝ)..(2 * Real.pi), deriv fprod x * v x := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by rw [hd_prod]; ring
    rw [hl, hr]; linarith
  have hibp3a := periodic_integral_deriv_mul_smooth
    (v.contDiff_iteratedDeriv 2) μ.contDiff (v.periodic_iteratedDeriv 2) μ.periodic
  have hibp3b := periodic_integral_deriv_mul_smooth
    v.contDiff_deriv μ.contDiff_deriv v.periodic_deriv μ.periodic_deriv
  have hibp3c := periodic_integral_deriv_mul_smooth
    v.contDiff (μ.contDiff_iteratedDeriv 2) v.periodic (μ.periodic_iteratedDeriv 2)
  have h3_eq : (∫ x in (0 : ℝ)..(2 * Real.pi), μ x * iteratedDeriv 3 v x) =
      -(∫ x in (0 : ℝ)..(2 * Real.pi), v x * iteratedDeriv 3 μ x) := by
    have hL : (∫ x in (0 : ℝ)..(2 * Real.pi), μ x * iteratedDeriv 3 v x) =
        ∫ x in (0 : ℝ)..(2 * Real.pi), deriv (iteratedDeriv 2 v) x * μ x :=
      intervalIntegral.integral_congr fun x _ ↦ by rw [← iteratedDeriv_succ]; ring
    have hR : (∫ x in (0 : ℝ)..(2 * Real.pi), v x * iteratedDeriv 3 μ x) =
        ∫ x in (0 : ℝ)..(2 * Real.pi), v x * deriv (iteratedDeriv 2 μ) x :=
      intervalIntegral.integral_congr fun x _ ↦ by rw [← iteratedDeriv_succ]
    have hm1 : (∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 v x * deriv μ x) =
        ∫ x in (0 : ℝ)..(2 * Real.pi), deriv (deriv v) x * deriv μ x :=
      intervalIntegral.integral_congr fun x _ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hm2 : (∫ x in (0 : ℝ)..(2 * Real.pi), deriv v x * deriv (deriv μ) x) =
        ∫ x in (0 : ℝ)..(2 * Real.pi), deriv v x * iteratedDeriv 2 μ x :=
      intervalIntegral.integral_congr fun x _ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hL, hR]; linarith
  have hi_u1 : IntervalIntegrable (fun x ↦ μ x * (v x * deriv u x)) volume 0 (2 * Real.pi) :=
    (μ.continuous.mul (v.continuous.mul u.contDiff_deriv.continuous)).intervalIntegrable _ _
  have hi_u2 : IntervalIntegrable (fun x ↦ (2 : ℝ) * (μ x * u x) * deriv v x) volume
      0 (2 * Real.pi) :=
    ((continuous_const.mul (μ.continuous.mul u.continuous)).mul
      v.contDiff_deriv.continuous).intervalIntegrable _ _
  have hi_u3 : IntervalIntegrable (fun x ↦ q * (μ x * iteratedDeriv 3 v x)) volume
      0 (2 * Real.pi) :=
    (continuous_const.mul (μ.continuous.mul
      (v.contDiff_iteratedDeriv 3).continuous)).intervalIntegrable _ _
  have hsplitL : (∫ x in (0 : ℝ)..(2 * Real.pi), μ x * bolOperator3 u q v x) =
      (∫ x in (0 : ℝ)..(2 * Real.pi), μ x * (v x * deriv u x)) +
      (∫ x in (0 : ℝ)..(2 * Real.pi), (2 : ℝ) * (μ x * u x) * deriv v x) +
      q * (∫ x in (0 : ℝ)..(2 * Real.pi), μ x * iteratedDeriv 3 v x) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi_u1 hi_u2,
      ← intervalIntegral.integral_add (hi_u1.add hi_u2) hi_u3]
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [bolOperator3_def]; ring
  have hi_r1 : IntervalIntegrable (fun x ↦ v x * (μ x * deriv u x)) volume 0 (2 * Real.pi) :=
    (v.continuous.mul (μ.continuous.mul u.contDiff_deriv.continuous)).intervalIntegrable _ _
  have hi_r2 : IntervalIntegrable (fun x ↦ (2 : ℝ) * v x * deriv μ x * u x) volume
      0 (2 * Real.pi) :=
    (((continuous_const.mul v.continuous).mul μ.contDiff_deriv.continuous).mul
      u.continuous).intervalIntegrable _ _
  have hi_r3 : IntervalIntegrable (fun x ↦ q * (v x * iteratedDeriv 3 μ x)) volume
      0 (2 * Real.pi) :=
    (continuous_const.mul (v.continuous.mul
      (μ.contDiff_iteratedDeriv 3).continuous)).intervalIntegrable _ _
  have hsplitR : (∫ x in (0 : ℝ)..(2 * Real.pi), v x * bolOperator3 u q μ x) =
      (∫ x in (0 : ℝ)..(2 * Real.pi), v x * (μ x * deriv u x)) +
      (∫ x in (0 : ℝ)..(2 * Real.pi), (2 : ℝ) * v x * deriv μ x * u x) +
      q * (∫ x in (0 : ℝ)..(2 * Real.pi), v x * iteratedDeriv 3 μ x) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi_r1 hi_r2,
      ← intervalIntegral.integral_add (hi_r1.add hi_r2) hi_r3]
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [bolOperator3_def]; ring
  have hmid_split : (∫ x in (0 : ℝ)..(2 * Real.pi),
      (2 : ℝ) * (deriv μ x * u x + μ x * deriv u x) * v x) =
      (∫ x in (0 : ℝ)..(2 * Real.pi), (2 : ℝ) * v x * deriv μ x * u x) +
      (2 : ℝ) * (∫ x in (0 : ℝ)..(2 * Real.pi), μ x * (v x * deriv u x)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi_r2
      (hi_u1.const_mul 2)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hcomm_uv : (∫ x in (0 : ℝ)..(2 * Real.pi), v x * (μ x * deriv u x)) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), μ x * (v x * deriv u x) :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hsplitL, hsplitR, hibp_mid, hmid_split, h3_eq, hcomm_uv]
  ring

private lemma integral_bol_u_ibp (μ v du : SmoothCircleVect) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), μ x * (v x * deriv du x + 2 * deriv v x * du x)) =
      circleL2Pairing (smearedBolGradU μ v) du := by
  let mv : ℝ → ℝ := fun s ↦ μ s * v s
  have hmv_cd : ContDiff ℝ ∞ mv := μ.contDiff.mul v.contDiff
  have hmv_per : Periodic mv (2 * Real.pi) := μ.periodic.mul v.periodic
  have hibp := periodic_integral_deriv_mul_smooth du.contDiff hmv_cd du.periodic hmv_per
  have hd_mv : ∀ x, deriv mv x = deriv μ x * v x + μ x * deriv v x := fun x ↦
    ((μ.differentiable x).hasDerivAt.fun_mul (v.differentiable x).hasDerivAt).deriv
  have hi1 : IntervalIntegrable (fun x ↦ deriv du x * mv x) volume 0 (2 * Real.pi) :=
    (du.contDiff_deriv.continuous.mul hmv_cd.continuous).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x ↦ 2 * μ x * deriv v x * du x) volume 0 (2 * Real.pi) :=
    (((continuous_const.mul μ.continuous).mul v.contDiff_deriv.continuous).mul
      du.continuous).intervalIntegrable _ _
  have hsplit : (∫ x in (0 : ℝ)..(2 * Real.pi),
      μ x * (v x * deriv du x + 2 * deriv v x * du x)) =
      (∫ x in (0 : ℝ)..(2 * Real.pi), deriv du x * mv x) +
      (∫ x in (0 : ℝ)..(2 * Real.pi), 2 * μ x * deriv v x * du x) := by
    rw [← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [mv]; ring
  have hibp_rhs : (∫ x in (0 : ℝ)..(2 * Real.pi), du x * deriv mv x) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), du x * (deriv μ x * v x + μ x * deriv v x) :=
    intervalIntegral.integral_congr fun x _ ↦ by rw [hd_mv]
  have hi_neg : IntervalIntegrable
      (fun x ↦ -(du x * (deriv μ x * v x + μ x * deriv v x))) volume 0 (2 * Real.pi) :=
    (du.continuous.mul ((μ.contDiff_deriv.continuous.mul v.continuous).add
      (μ.continuous.mul v.contDiff_deriv.continuous))).neg.intervalIntegrable _ _
  rw [hsplit, hibp, hibp_rhs, ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_add hi_neg hi2, circleL2Pairing_def]
  exact intervalIntegral.integral_congr fun _ _ ↦ by
    rw [smearedBolGradU_apply]; ring

private lemma deriv_add_smul_vect (a da : SmoothCircleVect) (ε x : ℝ) :
    deriv (⇑(a + ε • da)) x = deriv a x + ε * deriv da x := by
  have hfun : (⇑(a + ε • da)) = fun s ↦ a s + ε * da s :=
    funext fun s ↦ by simp only [SmoothCircleVect.add_apply, SmoothCircleVect.smul_apply]
  rw [hfun]
  exact ((a.differentiable x).hasDerivAt.fun_add
    ((da.differentiable x).hasDerivAt.const_mul ε)).deriv

private lemma iteratedDeriv_two_add_smul_vect (a da : SmoothCircleVect) (ε x : ℝ) :
    iteratedDeriv 2 (⇑(a + ε • da)) x = iteratedDeriv 2 a x + ε * iteratedDeriv 2 da x := by
  have hd1 : deriv (⇑(a + ε • da)) = fun s ↦ deriv a s + ε * deriv da s :=
    funext (deriv_add_smul_vect a da ε)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
  exact ((hasDerivAt_iteratedDeriv_two a x).fun_add
    ((hasDerivAt_iteratedDeriv_two da x).const_mul ε)).deriv

private lemma iteratedDeriv_three_add_smul_vect (a da : SmoothCircleVect) (ε x : ℝ) :
    iteratedDeriv 3 (⇑(a + ε • da)) x = iteratedDeriv 3 a x + ε * iteratedDeriv 3 da x := by
  have hd2 : iteratedDeriv 2 (⇑(a + ε • da)) =
      fun s ↦ iteratedDeriv 2 a s + ε * iteratedDeriv 2 da s :=
    funext (iteratedDeriv_two_add_smul_vect a da ε)
  rw [iteratedDeriv_succ, hd2]
  exact ((hasDerivAt_iteratedDeriv_three a x).fun_add
    ((hasDerivAt_iteratedDeriv_three da x).const_mul ε)).deriv

/-- **Exact cotangent variational gradient of `smearedBolFunctional`**:
`δu(J_q[μ]) = ⁅μ, v⁆` and `δv(J_q[μ]) = -bolOperator3 u q μ`. -/
theorem hasCircleCotangentGrad_smearedBol (q : ℝ) (μ u v : SmoothCircleVect) :
    HasCircleCotangentGrad (smearedBolFunctional q μ) u v
      (smearedBolGradU μ v) (smearedBolGradV q μ u) := by
  intro du dv
  let c0 : ℝ := smearedBolFunctional q μ (u, v)
  let c1 : ℝ := (∫ x in (0 : ℝ)..(2 * Real.pi),
      μ x * (v x * deriv du x + 2 * deriv v x * du x)) +
    smearedBolFunctional q μ (u, dv)
  let c2 : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi),
      μ x * (dv x * deriv du x + 2 * deriv dv x * du x)
  have hexpand : (fun ε : ℝ ↦ smearedBolFunctional q μ (u + ε • du, v + ε • dv)) =
      fun ε : ℝ ↦ c0 + ε * c1 + ε ^ 2 * c2 := by
    ext ε
    dsimp only [smearedBolFunctional, c0, c1, c2]
    have hi0 : IntervalIntegrable (fun x ↦ μ x * bolOperator3 u q v x) volume 0 (2 * Real.pi) :=
      (μ.continuous.mul (cont_bolOperator3 q u v)).intervalIntegrable _ _
    have hi1a : IntervalIntegrable
        (fun x ↦ μ x * (v x * deriv du x + 2 * deriv v x * du x)) volume 0 (2 * Real.pi) :=
      (μ.continuous.mul ((v.continuous.mul du.contDiff_deriv.continuous).add
        ((continuous_const.mul v.contDiff_deriv.continuous).mul
          du.continuous))).intervalIntegrable _ _
    have hi1b : IntervalIntegrable (fun x ↦ μ x * bolOperator3 u q dv x) volume 0 (2 * Real.pi) :=
      (μ.continuous.mul (cont_bolOperator3 q u dv)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun x ↦ μ x * (dv x * deriv du x + 2 * deriv dv x * du x)) volume 0 (2 * Real.pi) :=
      (μ.continuous.mul ((dv.continuous.mul du.contDiff_deriv.continuous).add
        ((continuous_const.mul dv.contDiff_deriv.continuous).mul
          du.continuous))).intervalIntegrable _ _
    rw [mul_add ε, ← intervalIntegral.integral_const_mul ε,
      ← intervalIntegral.integral_const_mul ε,
      ← intervalIntegral.integral_const_mul (ε ^ 2),
      ← intervalIntegral.integral_add (hi1a.const_mul ε) (hi1b.const_mul ε),
      ← intervalIntegral.integral_add hi0 ((hi1a.const_mul ε).add (hi1b.const_mul ε)),
      ← intervalIntegral.integral_add
        (hi0.add ((hi1a.const_mul ε).add (hi1b.const_mul ε))) (hi2.const_mul (ε ^ 2))]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [bolOperator3_def, SmoothCircleVect.add_apply, SmoothCircleVect.smul_apply]
    rw [deriv_add_smul_vect u du ε x, deriv_add_smul_vect v dv ε x,
      iteratedDeriv_three_add_smul_vect v dv ε x]
    ring
  rw [hexpand]
  have hd : HasDerivAt (fun ε : ℝ ↦ c0 + ε * c1 + ε ^ 2 * c2)
      (0 + 1 * c1 + (2 * (0 : ℝ) ^ (2 - 1)) * c2) 0 :=
    (((hasDerivAt_const (0 : ℝ) c0).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const c1)).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c2))
  refine hd.congr_deriv ?_
  have hc1_eq : c1 = circleL2Pairing (smearedBolGradU μ v) du +
      circleL2Pairing (smearedBolGradV q μ u) dv := by
    dsimp [c1]
    rw [integral_bol_u_ibp, smearedBolFunctional_def, integral_smul_bolOperator3_ibp,
      circleL2Pairing_def]
    congr 1
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      rw [smearedBolGradV_apply]; ring
  rw [hc1_eq]; ring

/-- **Virasoro Lie–Poisson bracket of `smearedBolFunctional`**:
`{J_q[μ], J_q[λ]}(u, v) = -J_q[⁅μ, λ⁆](u, v)`. -/
theorem smearedBolFunctional_bracket (q : ℝ) (μ lam u v : SmoothCircleVect) :
    circleCotangentBracket (smearedBolGradU μ v) (smearedBolGradV q μ u)
      (smearedBolGradU lam v) (smearedBolGradV q lam u) =
      -smearedBolFunctional q ⁅μ, lam⁆ (u, v) := by
  let w : SmoothCircleVect := ⁅μ, lam⁆
  let P : SmoothCircleVect → SmoothCircleVect := fun ξ ↦
    (infinitesimalCoadjoint ξ ⟨u, q⟩).potential
  have hP_eq : ∀ ξ x, P ξ x = bolOperator3 u q ξ x := fun ξ x ↦
    infinitesimalCoadjoint_potential_apply ξ ⟨u, q⟩ x
  have hcomm : ∀ x, bolOperator3 u q w x =
      (μ x * deriv (P lam) x + 2 * deriv μ x * P lam x) -
      (lam x * deriv (P μ) x + 2 * deriv lam x * P μ x) := by
    intro x
    have h := bolOperator3_commutator μ lam ⟨u, q⟩ x
    rw [infinitesimalCoadjoint_potential_apply ⁅μ, lam⁆ ⟨u, q⟩ x] at h
    rw [infinitesimalCoadjoint_potential_apply μ (infinitesimalCoadjoint lam ⟨u, q⟩) x] at h
    rw [infinitesimalCoadjoint_potential_apply lam (infinitesimalCoadjoint μ ⟨u, q⟩) x] at h
    simp only [infinitesimalCoadjoint_central, bolOperator3_def, zero_mul, add_zero] at h
    rw [bolOperator3_def]
    dsimp only [P, w] at h ⊢
    linarith
  have hterm : ∀ a b : SmoothCircleVect,
      (∫ x in (0 : ℝ)..(2 * Real.pi), smearedBolGradU a v x * smearedBolGradV q b u x) =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        v x * (a x * deriv (P b) x + 2 * deriv a x * P b x) := by
    intro a b
    let mP : ℝ → ℝ := fun s ↦ a s * P b s
    have hmP_cd : ContDiff ℝ ∞ mP := a.contDiff.mul (P b).contDiff
    have hmP_per : Periodic mP (2 * Real.pi) := a.periodic.mul (P b).periodic
    have hibp := periodic_integral_deriv_mul_smooth v.contDiff hmP_cd v.periodic hmP_per
    have hdmP : ∀ x, deriv mP x = deriv a x * P b x + a x * deriv (P b) x := fun x ↦
      ((a.differentiable x).hasDerivAt.fun_mul ((P b).differentiable x).hasDerivAt).deriv
    have hiA : IntervalIntegrable (fun x ↦ -(deriv v x * mP x)) volume 0 (2 * Real.pi) :=
      (v.contDiff_deriv.continuous.mul hmP_cd.continuous).neg.intervalIntegrable _ _
    have hiB : IntervalIntegrable (fun x ↦ deriv a x * v x * P b x) volume 0 (2 * Real.pi) :=
      ((a.contDiff_deriv.continuous.mul v.continuous).mul (P b).continuous).intervalIntegrable _ _
    have hsp : (∫ x in (0 : ℝ)..(2 * Real.pi), smearedBolGradU a v x * smearedBolGradV q b u x) =
        -(∫ x in (0 : ℝ)..(2 * Real.pi), deriv v x * mP x) +
        (∫ x in (0 : ℝ)..(2 * Real.pi), deriv a x * v x * P b x) := by
      rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_add hiA hiB]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        rw [smearedBolGradU_apply, smearedBolGradV_apply, ← hP_eq b x]
        dsimp [mP]; ring
    rw [hsp, hibp, neg_neg]
    have hrw : (∫ x in (0 : ℝ)..(2 * Real.pi), v x * deriv mP x) =
        ∫ x in (0 : ℝ)..(2 * Real.pi), v x * (deriv a x * P b x + a x * deriv (P b) x) :=
      intervalIntegral.integral_congr fun x _ ↦ by rw [hdmP]
    have hi_v_dmP : IntervalIntegrable
        (fun x ↦ v x * (deriv a x * P b x + a x * deriv (P b) x)) volume 0 (2 * Real.pi) :=
      (v.continuous.mul ((a.contDiff_deriv.continuous.mul (P b).continuous).add
        (a.continuous.mul (P b).contDiff_deriv.continuous))).intervalIntegrable _ _
    rw [hrw, ← intervalIntegral.integral_add hi_v_dmP hiB]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hi_b1 : IntervalIntegrable
      (fun x ↦ smearedBolGradU μ v x * smearedBolGradV q lam u x) volume 0 (2 * Real.pi) :=
    ((smearedBolGradU μ v).continuous.mul (smearedBolGradV q lam u).continuous).intervalIntegrable
      _ _
  have hi_b2 : IntervalIntegrable
      (fun x ↦ smearedBolGradV q μ u x * smearedBolGradU lam v x) volume 0 (2 * Real.pi) :=
    ((smearedBolGradV q μ u).continuous.mul (smearedBolGradU lam v).continuous).intervalIntegrable
      _ _
  have hc_b2 : (∫ x in (0 : ℝ)..(2 * Real.pi),
      smearedBolGradV q μ u x * smearedBolGradU lam v x) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), smearedBolGradU lam v x * smearedBolGradV q μ u x :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have hi_r (a b : SmoothCircleVect) : IntervalIntegrable
      (fun x ↦ v x * (a x * deriv (P b) x + 2 * deriv a x * P b x)) volume 0 (2 * Real.pi) :=
    (v.continuous.mul ((a.continuous.mul (P b).contDiff_deriv.continuous).add
      ((continuous_const.mul a.contDiff_deriv.continuous).mul
        (P b).continuous))).intervalIntegrable _ _
  rw [circleCotangentBracket_def, intervalIntegral.integral_sub hi_b1 hi_b2, hc_b2,
    hterm μ lam, hterm lam μ, ← intervalIntegral.integral_sub (hi_r μ lam) (hi_r lam μ)]
  have hvw : (∫ x in (0 : ℝ)..(2 * Real.pi),
      (v x * (μ x * deriv (P lam) x + 2 * deriv μ x * P lam x) -
       v x * (lam x * deriv (P μ) x + 2 * deriv lam x * P μ x))) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), v x * bolOperator3 u q w x :=
    intervalIntegral.integral_congr fun x _ ↦ by rw [hcomm x]; ring
  rw [hvw, smearedBolFunctional_def]
  change (∫ x in (0 : ℝ)..(2 * Real.pi), v x * bolOperator3 u q w x) =
    -(∫ x in (0 : ℝ)..(2 * Real.pi), w x * bolOperator3 u q v x)
  rw [integral_smul_bolOperator3_ibp q w u v, neg_neg]

/-- Smeared standard quadratic kinetic functional `K[μ](u, v) = ∫_0^{2π} μ(x) (v(x)² / 2) dx`. -/
noncomputable def smearedQuadKinetic (μ : SmoothCircleVect)
    (z : SmoothCircleVect × SmoothCircleVect) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi), μ x * ((1 / 2 : ℝ) * z.2 x ^ 2)

theorem smearedQuadKinetic_def (μ u v : SmoothCircleVect) :
    smearedQuadKinetic μ (u, v) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), μ x * ((1 / 2 : ℝ) * v x ^ 2) := by rfl

/-- Exact cotangent variational gradient of `smearedQuadKinetic`: `δu = 0` and `δv = μ v`. -/
theorem hasCircleCotangentGrad_smearedQuadKinetic (μ u v : SmoothCircleVect) :
    HasCircleCotangentGrad (smearedQuadKinetic μ) u v 0 (SmoothCircleVect.mulVect μ v) := by
  intro du dv
  let c0 := smearedQuadKinetic μ (u, v)
  let c1 := circleL2Pairing (SmoothCircleVect.mulVect μ v) dv
  let c2 := smearedQuadKinetic μ (u, dv)
  have hexp : (fun ε : ℝ ↦ smearedQuadKinetic μ (u + ε • du, v + ε • dv)) =
      fun ε : ℝ ↦ c0 + ε * c1 + ε ^ 2 * c2 := by
    ext ε
    dsimp [smearedQuadKinetic, circleL2Pairing, c0, c1, c2]
    have hi0 : IntervalIntegrable (fun x ↦ μ x * ((1 / 2 : ℝ) * v x ^ 2)) volume 0 (2 * Real.pi) :=
      (μ.continuous.mul (continuous_const.mul (v.continuous.pow 2))).intervalIntegrable _ _
    have hi1 : IntervalIntegrable
        (fun x ↦ (SmoothCircleVect.mulVect μ v) x * dv x) volume 0 (2 * Real.pi) :=
      ((SmoothCircleVect.mulVect μ v).continuous.mul dv.continuous).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x ↦ μ x * ((1 / 2 : ℝ) * dv x ^ 2)) volume
        0 (2 * Real.pi) :=
      (μ.continuous.mul (continuous_const.mul (dv.continuous.pow 2))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul ε, ← intervalIntegral.integral_const_mul (ε ^ 2),
      ← intervalIntegral.integral_add hi0 (hi1.const_mul ε),
      ← intervalIntegral.integral_add (hi0.add (hi1.const_mul ε)) (hi2.const_mul (ε ^ 2))]
    exact intervalIntegral.integral_congr fun _ _ ↦ by
      simp only [SmoothCircleVect.add_apply, SmoothCircleVect.smul_apply,
        SmoothCircleVect.mulVect_apply]; ring
  rw [hexp]
  have hd : HasDerivAt (fun ε : ℝ ↦ c0 + ε * c1 + ε ^ 2 * c2)
      (0 + 1 * c1 + (2 * (0 : ℝ) ^ (2 - 1)) * c2) 0 :=
    (((hasDerivAt_const (0 : ℝ) c0).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const c1)).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c2))
  refine hd.congr_deriv ?_
  have hz : circleL2Pairing (0 : SmoothCircleVect) du = 0 := by simp [circleL2Pairing_def]
  rw [hz]; ring

/-- Mutual involutivity `{K[μ], K[λ]} = 0` of `smearedQuadKinetic`. -/
@[simp, grind =]
theorem smearedQuadKinetic_bracket_self (μ lam v : SmoothCircleVect) :
    circleCotangentBracket (0 : SmoothCircleVect) (SmoothCircleVect.mulVect μ v)
      (0 : SmoothCircleVect) (SmoothCircleVect.mulVect lam v) = 0 := by
  rw [circleCotangentBracket_def]
  have hcongr : (∫ x in (0 : ℝ)..(2 * Real.pi),
      ((0 : SmoothCircleVect) x * (SmoothCircleVect.mulVect lam v) x -
        (SmoothCircleVect.mulVect μ v) x * (0 : SmoothCircleVect) x)) =
      ∫ _ in (0 : ℝ)..(2 * Real.pi), (0 : ℝ) :=
    intervalIntegral.integral_congr fun _ _ ↦ by simp
  rw [hcongr, intervalIntegral.integral_zero]

/-- **First-class closure of `{K[μ], J_q[λ]}`**:
`{K[μ], J_q[λ]} = ∫_0^{2π} (3 μ λ' + μ' λ) (v² / 2) = -∫_0^{2π} (2 λ μ' (v² / 2) + 3 μ λ v v')`. -/
theorem smearedQuadKinetic_bracket_bol (q : ℝ) (μ lam u v : SmoothCircleVect) :
    circleCotangentBracket (0 : SmoothCircleVect) (SmoothCircleVect.mulVect μ v)
      (smearedBolGradU lam v) (smearedBolGradV q lam u) =
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        (3 * μ x * deriv lam x + deriv μ x * lam x) * ((1 / 2 : ℝ) * v x ^ 2)) ∧
    circleCotangentBracket (0 : SmoothCircleVect) (SmoothCircleVect.mulVect μ v)
      (smearedBolGradU lam v) (smearedBolGradV q lam u) =
      -(∫ x in (0 : ℝ)..(2 * Real.pi),
        (2 * lam x * deriv μ x * ((1 / 2 : ℝ) * v x ^ 2) +
          3 * μ x * lam x * (v x * deriv v x))) := by
  let v2 : ℝ → ℝ := fun s ↦ v s * v s
  let μl : ℝ → ℝ := fun s ↦ μ s * lam s
  have hv2_cd : ContDiff ℝ ∞ v2 := v.contDiff.mul v.contDiff
  have hμl_cd : ContDiff ℝ ∞ μl := μ.contDiff.mul lam.contDiff
  have hd_v2 : ∀ x, deriv v2 x = 2 * v x * deriv v x := fun x ↦ by
    rw [((v.differentiable x).hasDerivAt.fun_mul (v.differentiable x).hasDerivAt).deriv]; ring
  have hd_μl : ∀ x, deriv μl x = deriv μ x * lam x + μ x * deriv lam x := fun x ↦
    ((μ.differentiable x).hasDerivAt.fun_mul (lam.differentiable x).hasDerivAt).deriv
  have hibp := periodic_integral_deriv_mul_smooth hv2_cd hμl_cd
    (v.periodic.mul v.periodic) (μ.periodic.mul lam.periodic)
  have hi_f1 : IntervalIntegrable (fun x ↦ μ x * deriv lam x * v x ^ 2) volume 0 (2 * Real.pi) :=
    ((μ.continuous.mul lam.contDiff_deriv.continuous).mul
      (v.continuous.pow 2)).intervalIntegrable _ _
  have hi_f2 : IntervalIntegrable
      (fun x ↦ (1 / 2 : ℝ) * (v x ^ 2 * (deriv μ x * lam x + μ x * deriv lam x))) volume
      0 (2 * Real.pi) :=
    (continuous_const.mul ((v.continuous.pow 2).mul
      ((μ.contDiff_deriv.continuous.mul lam.continuous).add
        (μ.continuous.mul lam.contDiff_deriv.continuous)))).intervalIntegrable _ _
  have hlhs : circleCotangentBracket (0 : SmoothCircleVect) (SmoothCircleVect.mulVect μ v)
      (smearedBolGradU lam v) (smearedBolGradV q lam u) =
      (∫ x in (0 : ℝ)..(2 * Real.pi), μ x * deriv lam x * v x ^ 2) -
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..(2 * Real.pi), deriv v2 x * μl x) := by
    have hi2 : IntervalIntegrable (fun x ↦ (1 / 2 : ℝ) * (deriv v2 x * μl x)) volume
        0 (2 * Real.pi) :=
      (continuous_const.mul ((contDiff_deriv_of_top hv2_cd).continuous.mul
        hμl_cd.continuous)).intervalIntegrable _ _
    rw [circleCotangentBracket_def, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hi_f1 hi2]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      simp only [SmoothCircleVect.zero_apply, SmoothCircleVect.mulVect_apply,
        smearedBolGradU_apply, hd_v2 x, μl]; ring
  have hibp_rhs : (∫ x in (0 : ℝ)..(2 * Real.pi), v2 x * deriv μl x) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), v x ^ 2 * (deriv μ x * lam x + μ x * deriv lam x) :=
    intervalIntegral.integral_congr fun x _ ↦ by rw [hd_μl x]; dsimp [v2]; ring
  have hfirst : circleCotangentBracket (0 : SmoothCircleVect) (SmoothCircleVect.mulVect μ v)
      (smearedBolGradU lam v) (smearedBolGradV q lam u) =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        (3 * μ x * deriv lam x + deriv μ x * lam x) * ((1 / 2 : ℝ) * v x ^ 2) := by
    rw [hlhs, hibp, hibp_rhs, mul_neg, sub_neg_eq_add, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hi_f1 hi_f2]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  refine ⟨hfirst, hfirst.trans ?_⟩
  have hiA : IntervalIntegrable (fun x ↦ lam x * deriv μ x * v x ^ 2) volume 0 (2 * Real.pi) :=
    ((lam.continuous.mul μ.contDiff_deriv.continuous).mul
      (v.continuous.pow 2)).intervalIntegrable _ _
  have hi_s2 : IntervalIntegrable
      (fun x ↦ (3 / 2 : ℝ) * (v x ^ 2 * (deriv μ x * lam x + μ x * deriv lam x))) volume
      0 (2 * Real.pi) :=
    (continuous_const.mul ((v.continuous.pow 2).mul
      ((μ.contDiff_deriv.continuous.mul lam.continuous).add
        (μ.continuous.mul lam.contDiff_deriv.continuous)))).intervalIntegrable _ _
  have hsecond : -(∫ x in (0 : ℝ)..(2 * Real.pi),
      (2 * lam x * deriv μ x * ((1 / 2 : ℝ) * v x ^ 2) +
        3 * μ x * lam x * (v x * deriv v x))) =
      -(∫ x in (0 : ℝ)..(2 * Real.pi), lam x * deriv μ x * v x ^ 2) -
        (3 / 2 : ℝ) * (∫ x in (0 : ℝ)..(2 * Real.pi), deriv v2 x * μl x) := by
    have hiB : IntervalIntegrable (fun x ↦ (3 / 2 : ℝ) * (deriv v2 x * μl x)) volume
        0 (2 * Real.pi) :=
      (continuous_const.mul ((contDiff_deriv_of_top hv2_cd).continuous.mul
        hμl_cd.continuous)).intervalIntegrable _ _
    have hcongr : (∫ x in (0 : ℝ)..(2 * Real.pi),
        (2 * lam x * deriv μ x * ((1 / 2 : ℝ) * v x ^ 2) +
          3 * μ x * lam x * (v x * deriv v x))) =
        (∫ x in (0 : ℝ)..(2 * Real.pi), lam x * deriv μ x * v x ^ 2) +
        (3 / 2 : ℝ) * (∫ x in (0 : ℝ)..(2 * Real.pi), deriv v2 x * μl x) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hiA hiB]
      exact intervalIntegral.integral_congr fun x _ ↦ by rw [hd_v2 x]; dsimp [μl]; ring
    rw [hcongr]; ring
  have hiA_neg : IntervalIntegrable
      (fun x ↦ -(lam x * deriv μ x * v x ^ 2)) volume 0 (2 * Real.pi) := hiA.neg
  rw [hsecond, hibp, hibp_rhs, mul_neg, sub_neg_eq_add, ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hiA_neg hi_s2]
  exact (intervalIntegral.integral_congr fun _ _ ↦ by ring).symm

/-- Smeared kinetic-derivative functional `∫_0^{2π} η(x) v'(x) v(x) dx`.
By periodic integration by parts (`smearedKineticDeriv_eq_neg_quadKinetic`), it equals
`-smearedQuadKinetic (SmoothCircleVect.derivVect η) z`. -/
noncomputable def smearedKineticDeriv (η : SmoothCircleVect)
    (z : SmoothCircleVect × SmoothCircleVect) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi), η x * (deriv z.2 x * z.2 x)

theorem smearedKineticDeriv_def (η u v : SmoothCircleVect) :
    smearedKineticDeriv η (u, v) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), η x * (deriv v x * v x) := by rfl

/-- Periodic integration-by-parts reduction of `smearedKineticDeriv` to `smearedQuadKinetic`:
`∫_0^{2π} η(x) v'(x) v(x) dx = -∫_0^{2π} η'(x) (v(x)² / 2) dx`. -/
theorem smearedKineticDeriv_eq_neg_quadKinetic (η u v : SmoothCircleVect) :
    smearedKineticDeriv η (u, v) =
      -smearedQuadKinetic (SmoothCircleVect.derivVect η) (u, v) := by
  let v2 : ℝ → ℝ := fun s ↦ v s * v s
  have hv2_cd : ContDiff ℝ ∞ v2 := v.contDiff.mul v.contDiff
  have hd_v2 : ∀ x, deriv v2 x = 2 * v x * deriv v x := fun x ↦ by
    rw [((v.differentiable x).hasDerivAt.fun_mul (v.differentiable x).hasDerivAt).deriv]; ring
  have hibp := periodic_integral_deriv_mul_smooth hv2_cd η.contDiff
    (v.periodic.mul v.periodic) η.periodic
  have hl : smearedKineticDeriv η (u, v) =
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..(2 * Real.pi), deriv v2 x * η x := by
    rw [smearedKineticDeriv_def, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [hd_v2 x]; ring
  have hr : smearedQuadKinetic (SmoothCircleVect.derivVect η) (u, v) =
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..(2 * Real.pi), v2 x * deriv η x := by
    rw [smearedQuadKinetic_def, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by
      simp only [v2, SmoothCircleVect.derivVect_apply]; ring
  rw [hl, hr, hibp]; ring

/-- Exact cotangent variational gradient of `smearedKineticDeriv`: `δu = 0` and `δv = -η' v`. -/
theorem hasCircleCotangentGrad_smearedKineticDeriv (η u v : SmoothCircleVect) :
    HasCircleCotangentGrad (smearedKineticDeriv η) u v
      0 (-SmoothCircleVect.mulVect (SmoothCircleVect.derivVect η) v) := by
  intro du dv
  let g_neg : SmoothCircleVect := -SmoothCircleVect.mulVect (SmoothCircleVect.derivVect η) v
  change HasDerivAt _ (circleL2Pairing (0 : SmoothCircleVect) du + circleL2Pairing g_neg dv) 0
  have hfun : (fun ε : ℝ ↦ smearedKineticDeriv η (u + ε • du, v + ε • dv)) =
      fun ε : ℝ ↦ -smearedQuadKinetic (SmoothCircleVect.derivVect η) (u + ε • du, v + ε • dv) :=
    funext fun ε ↦ smearedKineticDeriv_eq_neg_quadKinetic η _ _
  rw [hfun]
  have hd := (hasCircleCotangentGrad_smearedQuadKinetic
    (SmoothCircleVect.derivVect η) u v du dv).neg
  refine hd.congr_deriv ?_
  have hz : circleL2Pairing (0 : SmoothCircleVect) du = 0 := by simp [circleL2Pairing_def]
  rw [hz, zero_add, zero_add, circleL2Pairing_def, circleL2Pairing_def,
    ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun x _ ↦ by
    simp only [g_neg, SmoothCircleVect.neg_apply, neg_mul]

/-- **Second-class bracket `{(v' v)[η], J_q[μ]}`**:
`{(v' v)[η], J_q[μ]} = ∫_0^{2π} η (μ'' v² + μ' (v' v) - μ (v' v)') dx`. -/
theorem smearedKineticDeriv_bracket_bol (q : ℝ) (η μ u v : SmoothCircleVect) :
    circleCotangentBracket (0 : SmoothCircleVect)
      (⇑(-SmoothCircleVect.mulVect (SmoothCircleVect.derivVect η) v))
      (smearedBolGradU μ v) (smearedBolGradV q μ u) =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        η x * (iteratedDeriv 2 μ x * v x ^ 2 + deriv μ x * (deriv v x * v x) -
          μ x * deriv (fun s ↦ deriv v s * v s) x) := by
  let g_neg : SmoothCircleVect := -SmoothCircleVect.mulVect (SmoothCircleVect.derivVect η) v
  change circleCotangentBracket (0 : SmoothCircleVect) g_neg
    (smearedBolGradU μ v) (smearedBolGradV q μ u) = _
  let vv' : ℝ → ℝ := fun s ↦ deriv v s * v s
  let W : ℝ → ℝ := fun s ↦ μ s * vv' s - deriv μ s * (v s * v s)
  have hvv'_cd : ContDiff ℝ ∞ vv' := v.contDiff_deriv.mul v.contDiff
  have hW_cd : ContDiff ℝ ∞ W :=
    (μ.contDiff.mul hvv'_cd).sub (μ.contDiff_deriv.mul (v.contDiff.mul v.contDiff))
  have hW_per : Periodic W (2 * Real.pi) :=
    (μ.periodic.mul (v.periodic_deriv.mul v.periodic)).sub
      (μ.periodic_deriv.mul (v.periodic.mul v.periodic))
  have hlhs : circleCotangentBracket (0 : SmoothCircleVect) g_neg
      (smearedBolGradU μ v) (smearedBolGradV q μ u) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), deriv η x * W x := by
    rw [circleCotangentBracket_def]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      simp only [g_neg, W, vv', SmoothCircleVect.zero_apply, SmoothCircleVect.neg_apply,
        SmoothCircleVect.mulVect_apply, SmoothCircleVect.derivVect_apply, smearedBolGradU_apply]
      ring
  have hibp := periodic_integral_deriv_mul_smooth η.contDiff hW_cd η.periodic hW_per
  have hdW : ∀ x, -deriv W x =
      iteratedDeriv 2 μ x * v x ^ 2 + deriv μ x * (deriv v x * v x) - μ x * deriv vv' x := by
    intro x
    have hd1 := (μ.differentiable x).hasDerivAt.fun_mul
      ((hvv'_cd.differentiable (by simp) x).hasDerivAt)
    have hd_v2 := (v.differentiable x).hasDerivAt.fun_mul (v.differentiable x).hasDerivAt
    have hd2 := (hasDerivAt_iteratedDeriv_two μ x).fun_mul hd_v2
    have hW_der := (hd1.fun_sub hd2).deriv
    dsimp only [W] at hW_der ⊢
    rw [hW_der]; dsimp only [vv']; ring
  rw [hlhs, hibp, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun x _ ↦ by rw [← mul_neg, hdW x]

/-- Concrete witness on the constraint slice `v = 1` (`v' v = 0`, `bolOperator3 0 q 1 = 0`) where
`{(v' v)[η], J_q[μ]} ≠ 0`, proving `(v' v)` and `J_q` fail to form a first-class pair when
`v ≠ 0`. -/
theorem smearedKineticDeriv_bracket_bol_ne_zero (q : ℝ) :
    ∃ η μ v : SmoothCircleVect,
      (∀ x, deriv v x * v x = 0) ∧
      (∀ x, bolOperator3 (0 : SmoothCircleVect) q v x = 0) ∧
      circleCotangentBracket (0 : SmoothCircleVect)
        (⇑(-SmoothCircleVect.mulVect (SmoothCircleVect.derivVect η) v))
        (smearedBolGradU μ v) (smearedBolGradV q μ 0) ≠ 0 := by
  let v : SmoothCircleVect := ⟨fun _ ↦ 1, contDiff_const, fun _ ↦ rfl⟩
  let cs : SmoothCircleVect := ⟨Real.cos, Real.contDiff_cos, Real.cos_periodic⟩
  refine ⟨cs, cs, v, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · have hdv : deriv v x = 0 := deriv_const x 1
    rw [hdv, zero_mul]
  · rw [bolOperator3_def]
    have hu0 : (⇑(0 : SmoothCircleVect)) = fun _ ↦ 0 := funext SmoothCircleVect.zero_apply
    have hd0 : deriv (0 : SmoothCircleVect) x = 0 := by rw [hu0]; exact deriv_const x 0
    have hdv : deriv v x = 0 := deriv_const x 1
    have hd3v : iteratedDeriv 3 v x = 0 := by
      change iteratedDeriv 3 (fun _ : ℝ ↦ (1 : ℝ)) x = 0
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
      simp
    simp [hd0, hdv, hd3v]
  · let g_neg : SmoothCircleVect := -SmoothCircleVect.mulVect (SmoothCircleVect.derivVect cs) v
    change circleCotangentBracket (0 : SmoothCircleVect) g_neg
      (smearedBolGradU cs v) (smearedBolGradV q cs 0) ≠ 0
    rw [circleCotangentBracket_def]
    have hint : (∫ x in (0 : ℝ)..(2 * Real.pi),
        ((0 : SmoothCircleVect) x * smearedBolGradV q cs 0 x -
          g_neg x * smearedBolGradU cs v x)) =
        -(∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin x ^ 2) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hd_cos : deriv cs x = -Real.sin x := (Real.hasDerivAt_cos x).deriv
      have hd_v : deriv v x = 0 := deriv_const x 1
      have hv_x : v x = 1 := rfl
      have hcs_x : cs x = Real.cos x := rfl
      simp only [g_neg, SmoothCircleVect.zero_apply, zero_mul, SmoothCircleVect.neg_apply,
        SmoothCircleVect.mulVect_apply, SmoothCircleVect.derivVect_apply, smearedBolGradU_apply,
        hd_cos, hd_v, hv_x, hcs_x]
      ring
    rw [hint]
    have hpos : 0 < ∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin x ^ 2 := by
      have hsub_pos : 0 < ∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ 2 :=
        intervalIntegral.intervalIntegral_pos_of_pos_on
          ((Real.continuous_sin.pow 2).intervalIntegrable _ _)
          (fun x hx ↦ sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2))
          Real.pi_pos
      have hmono := intervalIntegral.integral_mono_interval (μ := volume)
        (f := fun x ↦ Real.sin x ^ 2) (a := 0) (b := Real.pi) (c := 0) (d := 2 * Real.pi)
        (le_refl 0) Real.pi_pos.le (by linarith [Real.pi_pos])
        (Filter.Eventually.of_forall fun x ↦ sq_nonneg (Real.sin x))
        ((Real.continuous_sin.pow 2).intervalIntegrable _ _)
      linarith
    exact ne_of_lt (neg_lt_zero.mpr hpos)

/-! ### 4. Projective Quadratic Kinetic Functional: Exact Involutivity and Scalar Covariance -/

/-- Projective quadratic kinetic density on `S¹`:
`T_q(u, v)(x) = (1/2) u(x) v(x)² - (q/4) (v'(x))² + (q/2) v(x) v''(x)`. -/
noncomputable def projectiveKineticDensity (q : ℝ) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * u x * v x ^ 2 - (q / 4 : ℝ) * deriv v x ^ 2 +
    (q / 2 : ℝ) * v x * iteratedDeriv 2 v x

@[simp, grind =]
theorem projectiveKineticDensity_apply (q : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    projectiveKineticDensity q u v x =
      (1 / 2 : ℝ) * u x * v x ^ 2 - (q / 4 : ℝ) * deriv v x ^ 2 +
        (q / 2 : ℝ) * v x * iteratedDeriv 2 v x := by rfl

/-- **Fundamental identity `(T_q(u, v))'(x) = (1/2) v(x) · bolOperator3 u q v x`**. -/
theorem deriv_projectiveKineticDensity (q : ℝ) (u v : SmoothCircleVect) (x : ℝ) :
    deriv (projectiveKineticDensity q u v) x = (1 / 2 : ℝ) * v x * bolOperator3 u q v x := by
  have hu1 : HasDerivAt u (deriv u x) x := (u.differentiable x).hasDerivAt
  have hv1 : HasDerivAt v (deriv v x) x := (v.differentiable x).hasDerivAt
  have hv2 := hasDerivAt_iteratedDeriv_two v x
  have hv3 := hasDerivAt_iteratedDeriv_three v x
  have ht1 := (hu1.const_mul (1 / 2 : ℝ)).fun_mul (hv1.fun_mul hv1)
  have ht2 := (hv2.fun_mul hv2).const_mul (q / 4 : ℝ)
  have ht3 := (hv1.const_mul (q / 2 : ℝ)).fun_mul hv3
  have hfn : projectiveKineticDensity q u v = fun s ↦
      (1 / 2 : ℝ) * u s * (v s * v s) - (q / 4 : ℝ) * (deriv v s * deriv v s) +
        (q / 2 : ℝ) * v s * iteratedDeriv 2 v s :=
    funext fun s ↦ by rw [projectiveKineticDensity_apply]; ring
  rw [hfn, ((ht1.fun_sub ht2).fun_add ht3).deriv, bolOperator3_def]
  ring

/-- Smeared projective quadratic kinetic functional
`T_q[μ](u, v) = ∫_0^{2π} μ(x) T_q(u, v)(x) dx`. -/
noncomputable def smearedProjectiveKinetic (q : ℝ) (μ : SmoothCircleVect)
    (z : SmoothCircleVect × SmoothCircleVect) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi), μ x * projectiveKineticDensity q z.1 z.2 x

theorem smearedProjectiveKinetic_def (q : ℝ) (μ u v : SmoothCircleVect) :
    smearedProjectiveKinetic q μ (u, v) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), μ x * projectiveKineticDensity q u v x := by rfl

/-- First variational gradient `δu(T_q[μ]) = (1/2) μ v²`. -/
noncomputable def projectiveKineticGradU (μ v : SmoothCircleVect) : SmoothCircleVect :=
  (1 / 2 : ℝ) • SmoothCircleVect.mulVect μ (SmoothCircleVect.mulVect v v)

@[simp, grind =]
theorem projectiveKineticGradU_apply (μ v : SmoothCircleVect) (x : ℝ) :
    projectiveKineticGradU μ v x = (1 / 2 : ℝ) * μ x * v x ^ 2 := by
  simp only [projectiveKineticGradU, SmoothCircleVect.smul_apply, SmoothCircleVect.mulVect_apply]
  ring

/-- Second variational gradient
`δv(T_q[μ]) = μ u v + (q/2)(μ'' v + 3 μ' v' + 3 μ v'')`. -/
noncomputable def projectiveKineticGradV (q : ℝ) (μ u v : SmoothCircleVect) :
    SmoothCircleVect where
  toFun x := μ x * u x * v x +
    (q / 2 : ℝ) * (iteratedDeriv 2 μ x * v x + 3 * deriv μ x * deriv v x +
      3 * μ x * iteratedDeriv 2 v x)
  contDiff := ((μ.contDiff.mul u.contDiff).mul v.contDiff).add
    (contDiff_const.mul ((((μ.contDiff_iteratedDeriv 2).mul v.contDiff).add
      ((contDiff_const.mul μ.contDiff_deriv).mul v.contDiff_deriv)).add
      ((contDiff_const.mul μ.contDiff).mul (v.contDiff_iteratedDeriv 2))))
  periodic x := by
    simp only [μ.periodic x, u.periodic x, v.periodic x,
      μ.periodic_iteratedDeriv 2 x, μ.periodic_deriv x,
      v.periodic_deriv x, v.periodic_iteratedDeriv 2 x]

@[simp, grind =]
theorem projectiveKineticGradV_apply (q : ℝ) (μ u v : SmoothCircleVect) (x : ℝ) :
    projectiveKineticGradV q μ u v x =
      μ x * u x * v x +
        (q / 2 : ℝ) * (iteratedDeriv 2 μ x * v x + 3 * deriv μ x * deriv v x +
          3 * μ x * iteratedDeriv 2 v x) := by rfl

private lemma projectiveKinetic_v_linear_ibp (q : ℝ) (μ u v dv : SmoothCircleVect) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      (μ x * u x * v x * dv x - (q / 2 : ℝ) * μ x * deriv v x * deriv dv x +
        (q / 2 : ℝ) * μ x * iteratedDeriv 2 v x * dv x +
        (q / 2 : ℝ) * μ x * v x * iteratedDeriv 2 dv x)) =
      circleL2Pairing (projectiveKineticGradV q μ u v) dv := by
  let μv1 : ℝ → ℝ := fun s ↦ μ s * deriv v s
  let μv : ℝ → ℝ := fun s ↦ μ s * v s
  have hμv1_cd : ContDiff ℝ ∞ μv1 := μ.contDiff.mul v.contDiff_deriv
  have hμv_cd : ContDiff ℝ ∞ μv := μ.contDiff.mul v.contDiff
  have hibp1 := periodic_integral_deriv_mul_smooth dv.contDiff hμv1_cd
    dv.periodic (μ.periodic.mul v.periodic_deriv)
  have hibp2a := periodic_integral_deriv_mul_smooth dv.contDiff_deriv hμv_cd
    dv.periodic_deriv (μ.periodic.mul v.periodic)
  have hibp2b := periodic_integral_deriv_mul_smooth dv.contDiff (contDiff_deriv_of_top hμv_cd)
    dv.periodic (periodic_deriv_of_periodic (μ.periodic.mul v.periodic))
  have hd_μv1 : ∀ x, deriv μv1 x = deriv μ x * deriv v x + μ x * iteratedDeriv 2 v x := fun x ↦
    ((μ.differentiable x).hasDerivAt.fun_mul (hasDerivAt_iteratedDeriv_two v x)).deriv
  have hd_μv : ∀ x, deriv μv x = deriv μ x * v x + μ x * deriv v x := fun x ↦
    ((μ.differentiable x).hasDerivAt.fun_mul (v.differentiable x).hasDerivAt).deriv
  have hd2_μv : ∀ x, deriv (deriv μv) x =
      iteratedDeriv 2 μ x * v x + 2 * deriv μ x * deriv v x + μ x * iteratedDeriv 2 v x := by
    intro x
    rw [funext hd_μv]
    have hsum :=
      ((hasDerivAt_iteratedDeriv_two μ x).fun_mul (v.differentiable x).hasDerivAt).fun_add
        ((μ.differentiable x).hasDerivAt.fun_mul (hasDerivAt_iteratedDeriv_two v x))
    rw [hsum.deriv]; ring
  have hi_base : IntervalIntegrable
      (fun x ↦ μ x * u x * v x * dv x + (q / 2 : ℝ) * μ x * iteratedDeriv 2 v x * dv x) volume
      0 (2 * Real.pi) :=
    ((((μ.continuous.mul u.continuous).mul v.continuous).mul dv.continuous).add
      (((continuous_const.mul μ.continuous).mul (v.contDiff_iteratedDeriv 2).continuous).mul
        dv.continuous)).intervalIntegrable _ _
  have hi_p1 : IntervalIntegrable (fun x ↦ -(q / 2 : ℝ) * (deriv dv x * μv1 x)) volume
      0 (2 * Real.pi) :=
    (continuous_const.neg.mul
      (dv.contDiff_deriv.continuous.mul hμv1_cd.continuous)).intervalIntegrable _ _
  have hi_p2 : IntervalIntegrable (fun x ↦ (q / 2 : ℝ) * (deriv (deriv dv) x * μv x)) volume
      0 (2 * Real.pi) :=
    (continuous_const.mul ((contDiff_deriv_of_top dv.contDiff_deriv).continuous.mul
      hμv_cd.continuous)).intervalIntegrable _ _
  have hsplit : (∫ x in (0 : ℝ)..(2 * Real.pi),
      (μ x * u x * v x * dv x - (q / 2 : ℝ) * μ x * deriv v x * deriv dv x +
        (q / 2 : ℝ) * μ x * iteratedDeriv 2 v x * dv x +
        (q / 2 : ℝ) * μ x * v x * iteratedDeriv 2 dv x)) =
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        (μ x * u x * v x * dv x + (q / 2 : ℝ) * μ x * iteratedDeriv 2 v x * dv x)) +
      (-(q / 2 : ℝ)) * (∫ x in (0 : ℝ)..(2 * Real.pi), deriv dv x * μv1 x) +
      (q / 2 : ℝ) * (∫ x in (0 : ℝ)..(2 * Real.pi), deriv (deriv dv) x * μv x) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hi_base hi_p1,
      ← intervalIntegral.integral_add (hi_base.add hi_p1) hi_p2]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hddv : iteratedDeriv 2 dv x = deriv (deriv dv) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hddv]
    dsimp [μv1, μv]; ring
  have hcomb : (∫ x in (0 : ℝ)..(2 * Real.pi),
      (μ x * u x * v x * dv x + (q / 2 : ℝ) * μ x * iteratedDeriv 2 v x * dv x)) +
      (-(q / 2 : ℝ)) * (∫ x in (0 : ℝ)..(2 * Real.pi), deriv dv x * μv1 x) +
      (q / 2 : ℝ) * (∫ x in (0 : ℝ)..(2 * Real.pi), deriv (deriv dv) x * μv x) =
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        (μ x * u x * v x * dv x + (q / 2 : ℝ) * μ x * iteratedDeriv 2 v x * dv x)) +
      (q / 2 : ℝ) * (∫ x in (0 : ℝ)..(2 * Real.pi), dv x * deriv μv1 x) +
      (q / 2 : ℝ) * (∫ x in (0 : ℝ)..(2 * Real.pi), dv x * deriv (deriv μv) x) := by
    rw [hibp1, hibp2a, hibp2b]; ring
  have hr1 : (∫ x in (0 : ℝ)..(2 * Real.pi), dv x * deriv μv1 x) =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        dv x * (deriv μ x * deriv v x + μ x * iteratedDeriv 2 v x) :=
    intervalIntegral.integral_congr fun x _ ↦ by rw [hd_μv1 x]
  have hr2 : (∫ x in (0 : ℝ)..(2 * Real.pi), dv x * deriv (deriv μv) x) =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        dv x * (iteratedDeriv 2 μ x * v x + 2 * deriv μ x * deriv v x +
          μ x * iteratedDeriv 2 v x) :=
    intervalIntegral.integral_congr fun x _ ↦ by rw [hd2_μv x]
  have hi_r1 : IntervalIntegrable
      (fun x ↦ (q / 2 : ℝ) * (dv x * (deriv μ x * deriv v x + μ x * iteratedDeriv 2 v x)))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (dv.continuous.mul
      ((μ.contDiff_deriv.continuous.mul v.contDiff_deriv.continuous).add
        (μ.continuous.mul (v.contDiff_iteratedDeriv 2).continuous)))).intervalIntegrable _ _
  have hi_r2 : IntervalIntegrable
      (fun x ↦ (q / 2 : ℝ) * (dv x * (iteratedDeriv 2 μ x * v x +
        2 * deriv μ x * deriv v x + μ x * iteratedDeriv 2 v x))) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (dv.continuous.mul
      (((μ.contDiff_iteratedDeriv 2).continuous.mul v.continuous).add
        ((continuous_const.mul μ.contDiff_deriv.continuous).mul v.contDiff_deriv.continuous)
        |>.add (μ.continuous.mul (v.contDiff_iteratedDeriv 2).continuous)))).intervalIntegrable _ _
  rw [hsplit, hcomb, hr1, hr2, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hi_base hi_r1,
    ← intervalIntegral.integral_add (hi_base.add hi_r1) hi_r2,
    circleL2Pairing_def]
  exact intervalIntegral.integral_congr fun x _ ↦ by
    rw [projectiveKineticGradV_apply]; ring

/-- **Exact cotangent variational gradient of `smearedProjectiveKinetic`**. -/
theorem hasCircleCotangentGrad_smearedProjectiveKinetic (q : ℝ) (μ u v : SmoothCircleVect) :
    HasCircleCotangentGrad (smearedProjectiveKinetic q μ) u v
      (projectiveKineticGradU μ v) (projectiveKineticGradV q μ u v) := by
  intro du dv
  let c0 := smearedProjectiveKinetic q μ (u, v)
  let c1 := circleL2Pairing (projectiveKineticGradU μ v) du +
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      (μ x * u x * v x * dv x - (q / 2 : ℝ) * μ x * deriv v x * deriv dv x +
        (q / 2 : ℝ) * μ x * iteratedDeriv 2 v x * dv x +
        (q / 2 : ℝ) * μ x * v x * iteratedDeriv 2 dv x))
  let c2 := (∫ x in (0 : ℝ)..(2 * Real.pi), μ x * du x * v x * dv x) +
    smearedProjectiveKinetic q μ (u, dv)
  let c3 := ∫ x in (0 : ℝ)..(2 * Real.pi), (1 / 2 : ℝ) * μ x * du x * dv x ^ 2
  have hexp : (fun ε : ℝ ↦ smearedProjectiveKinetic q μ (u + ε • du, v + ε • dv)) =
      fun ε : ℝ ↦ c0 + ε * c1 + ε ^ 2 * c2 + ε ^ 3 * c3 := by
    ext ε
    dsimp [smearedProjectiveKinetic, circleL2Pairing, c0, c1, c2, c3]
    have hcont_pk (a b : SmoothCircleVect) :
        Continuous (fun x ↦ μ x * projectiveKineticDensity q a b x) := by
      have hfn : (fun x ↦ μ x * projectiveKineticDensity q a b x) = fun x ↦
          μ x * ((1 / 2 : ℝ) * a x * b x ^ 2 - (q / 4 : ℝ) * deriv b x ^ 2 +
            (q / 2 : ℝ) * b x * iteratedDeriv 2 b x) :=
        funext fun x ↦ by rw [projectiveKineticDensity_apply]
      rw [hfn]
      exact μ.continuous.mul (((continuous_const.mul a.continuous |>.mul
        (b.continuous.pow 2)).sub (continuous_const.mul (b.contDiff_deriv.continuous.pow 2))).add
        ((continuous_const.mul b.continuous).mul (b.contDiff_iteratedDeriv 2).continuous))
    have hi0 := (hcont_pk u v).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have hi1a : IntervalIntegrable
        (fun x ↦ projectiveKineticGradU μ v x * du x) volume 0 (2 * Real.pi) :=
      ((projectiveKineticGradU μ v).continuous.mul du.continuous).intervalIntegrable _ _
    have hi1b : IntervalIntegrable
        (fun x ↦ μ x * u x * v x * dv x - (q / 2 : ℝ) * μ x * deriv v x * deriv dv x +
          (q / 2 : ℝ) * μ x * iteratedDeriv 2 v x * dv x +
          (q / 2 : ℝ) * μ x * v x * iteratedDeriv 2 dv x) volume 0 (2 * Real.pi) :=
      ((((((μ.continuous.mul u.continuous).mul v.continuous).mul dv.continuous).sub
        (((continuous_const.mul μ.continuous).mul v.contDiff_deriv.continuous).mul
          dv.contDiff_deriv.continuous)).add
        (((continuous_const.mul μ.continuous).mul (v.contDiff_iteratedDeriv 2).continuous).mul
          dv.continuous)).add
        (((continuous_const.mul μ.continuous).mul v.continuous).mul
          (dv.contDiff_iteratedDeriv 2).continuous)).intervalIntegrable _ _
    have hi2a : IntervalIntegrable (fun x ↦ μ x * du x * v x * dv x) volume 0 (2 * Real.pi) :=
      (((μ.continuous.mul du.continuous).mul v.continuous).mul dv.continuous).intervalIntegrable
        _ _
    have hi2b := (hcont_pk u dv).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have hi3 : IntervalIntegrable (fun x ↦ (1 / 2 : ℝ) * μ x * du x * dv x ^ 2) volume
        0 (2 * Real.pi) :=
      (((continuous_const.mul μ.continuous).mul du.continuous).mul
        (dv.continuous.pow 2)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add hi1a hi1b,
      ← intervalIntegral.integral_add hi2a hi2b,
      ← intervalIntegral.integral_const_mul ε,
      ← intervalIntegral.integral_const_mul (ε ^ 2),
      ← intervalIntegral.integral_const_mul (ε ^ 3),
      ← intervalIntegral.integral_add hi0 ((hi1a.add hi1b).const_mul ε),
      ← intervalIntegral.integral_add (hi0.add ((hi1a.add hi1b).const_mul ε))
        ((hi2a.add hi2b).const_mul (ε ^ 2)),
      ← intervalIntegral.integral_add
        ((hi0.add ((hi1a.add hi1b).const_mul ε)).add ((hi2a.add hi2b).const_mul (ε ^ 2)))
        (hi3.const_mul (ε ^ 3))]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [projectiveKineticDensity_apply, projectiveKineticGradU_apply,
      SmoothCircleVect.add_apply, SmoothCircleVect.smul_apply]
    rw [deriv_add_smul_vect v dv ε x, iteratedDeriv_two_add_smul_vect v dv ε x]
    ring
  rw [hexp]
  have hd : HasDerivAt (fun ε : ℝ ↦ c0 + ε * c1 + ε ^ 2 * c2 + ε ^ 3 * c3)
      (0 + 1 * c1 + (2 * (0 : ℝ) ^ (2 - 1)) * c2 + (3 * (0 : ℝ) ^ (3 - 1)) * c3) 0 :=
    ((((hasDerivAt_const (0 : ℝ) c0).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const c1)).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c2)).fun_add
      ((hasDerivAt_pow 3 (0 : ℝ)).mul_const c3))
  refine hd.congr_deriv ?_
  have hc1_eq : c1 = circleL2Pairing (projectiveKineticGradU μ v) du +
      circleL2Pairing (projectiveKineticGradV q μ u v) dv := by
    dsimp [c1]; rw [projectiveKinetic_v_linear_ibp]
  rw [hc1_eq]; ring

/-- **Exact mutual involutivity `{T_q[μ], T_q[λ]} = 0`** of `smearedProjectiveKinetic` on `S¹`
for all `q : ℝ` and all `μ, λ, u, v : SmoothCircleVect`. -/
theorem smearedProjectiveKinetic_bracket_zero (q : ℝ) (μ lam u v : SmoothCircleVect) :
    circleCotangentBracket (projectiveKineticGradU μ v) (projectiveKineticGradV q μ u v)
      (projectiveKineticGradU lam v) (projectiveKineticGradV q lam u v) = 0 := by
  let W : ℝ → ℝ := fun s ↦ (μ s * deriv lam s - deriv μ s * lam s) * (v s * (v s * v s))
  have hW_cd : ContDiff ℝ ∞ W :=
    ((μ.contDiff.mul lam.contDiff_deriv).sub
      (μ.contDiff_deriv.mul lam.contDiff)).mul (v.contDiff.mul (v.contDiff.mul v.contDiff))
  have hW_per : Periodic W (2 * Real.pi) := fun x ↦ by
    dsimp [W]
    simp only [μ.periodic x, lam.periodic x, μ.periodic_deriv x,
      lam.periodic_deriv x, v.periodic x]
  have hdW : ∀ x, (q / 4 : ℝ) * deriv W x =
      projectiveKineticGradU μ v x * projectiveKineticGradV q lam u v x -
        projectiveKineticGradV q μ u v x * projectiveKineticGradU lam v x := by
    intro x
    have hml := (((μ.differentiable x).hasDerivAt.fun_mul
      (hasDerivAt_iteratedDeriv_two lam x)).fun_sub
      ((hasDerivAt_iteratedDeriv_two μ x).fun_mul (lam.differentiable x).hasDerivAt))
    have hv0 := (v.differentiable x).hasDerivAt
    have hv3 := hv0.fun_mul (hv0.fun_mul hv0)
    have hd_tot : HasDerivAt W _ x := hml.fun_mul hv3
    rw [hd_tot.deriv, projectiveKineticGradU_apply, projectiveKineticGradU_apply,
      projectiveKineticGradV_apply, projectiveKineticGradV_apply]
    ring
  rw [circleCotangentBracket_def]
  have hcongr : (∫ x in (0 : ℝ)..(2 * Real.pi),
      (projectiveKineticGradU μ v x * projectiveKineticGradV q lam u v x -
        projectiveKineticGradV q μ u v x * projectiveKineticGradU lam v x)) =
      (q / 4 : ℝ) * (∫ x in (0 : ℝ)..(2 * Real.pi), deriv W x) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ (hdW x).symm
  rw [hcongr, periodic_integral_deriv_eq_zero hW_cd hW_per, mul_zero]

/-- **Spatial scalar covariance `{T_q[μ], J_q[ξ]} = -∫_0^{2π} μ(x) ξ(x) (T_q(u, v))'(x) dx`**. -/
theorem smearedProjectiveKinetic_bracket_bol (q : ℝ) (μ ξ u v : SmoothCircleVect) :
    circleCotangentBracket (projectiveKineticGradU μ v) (projectiveKineticGradV q μ u v)
      (smearedBolGradU ξ v) (smearedBolGradV q ξ u) =
      -(∫ x in (0 : ℝ)..(2 * Real.pi),
        μ x * ξ x * deriv (projectiveKineticDensity q u v) x) := by
  let B : ℝ → ℝ := fun s ↦
    μ s * iteratedDeriv 2 ξ s * (v s * v s) -
    deriv μ s * deriv ξ s * (v s * v s) -
    2 * μ s * deriv ξ s * (v s * deriv v s) +
    deriv μ s * ξ s * (v s * deriv v s) -
    μ s * ξ s * (v s * iteratedDeriv 2 v s) +
    2 * μ s * ξ s * (deriv v s * deriv v s)
  have hB_cd : ContDiff ℝ ∞ B := by
    have hm0 := μ.contDiff; have hm1 := μ.contDiff_deriv
    have hξ0 := ξ.contDiff; have hξ1 := ξ.contDiff_deriv; have hξ2 := ξ.contDiff_iteratedDeriv 2
    have hv0 := v.contDiff; have hv1 := v.contDiff_deriv; have hv2 := v.contDiff_iteratedDeriv 2
    have hv_sq := hv0.mul hv0
    have hv_vv1 := hv0.mul hv1
    exact ((((((hm0.mul hξ2).mul hv_sq).sub ((hm1.mul hξ1).mul hv_sq)).sub
      (((contDiff_const.mul hm0).mul hξ1).mul hv_vv1)).add
      ((hm1.mul hξ0).mul hv_vv1)).sub
      ((hm0.mul hξ0).mul (hv0.mul hv2))).add
      (((contDiff_const.mul hm0).mul hξ0).mul (hv1.mul hv1))
  have hB_per : Periodic B (2 * Real.pi) := fun x ↦ by
    dsimp [B]
    simp only [μ.periodic x, μ.periodic_deriv x,
      ξ.periodic x, ξ.periodic_deriv x, ξ.periodic_iteratedDeriv 2 x,
      v.periodic x, v.periodic_deriv x, v.periodic_iteratedDeriv 2 x]
  have hdB : ∀ x, -(q / 2 : ℝ) * deriv B x -
      μ x * ξ x * deriv (projectiveKineticDensity q u v) x =
      projectiveKineticGradU μ v x * smearedBolGradV q ξ u x -
        projectiveKineticGradV q μ u v x * smearedBolGradU ξ v x := by
    intro x
    have hm0 := (μ.differentiable x).hasDerivAt
    have hm1 := hasDerivAt_iteratedDeriv_two μ x
    have hξ0 := (ξ.differentiable x).hasDerivAt
    have hξ1 := hasDerivAt_iteratedDeriv_two ξ x
    have hξ2 := hasDerivAt_iteratedDeriv_three ξ x
    have hv0 := (v.differentiable x).hasDerivAt
    have hv1 := hasDerivAt_iteratedDeriv_two v x
    have hv2 := hasDerivAt_iteratedDeriv_three v x
    have hv_sq := hv0.fun_mul hv0
    have hv_vv1 := hv0.fun_mul hv1
    have ht1 := (hm0.fun_mul hξ2).fun_mul hv_sq
    have ht2 := (hm1.fun_mul hξ1).fun_mul hv_sq
    have ht3 := (((hm0.const_mul (2 : ℝ)).fun_mul hξ1).fun_mul hv_vv1)
    have ht4 := ((hm1.fun_mul hξ0).fun_mul hv_vv1)
    have ht5 := ((hm0.fun_mul hξ0).fun_mul (hv0.fun_mul hv2))
    have ht6 := (((hm0.const_mul (2 : ℝ)).fun_mul hξ0).fun_mul (hv1.fun_mul hv1))
    have hB_hd : HasDerivAt B _ x :=
      (((((ht1.fun_sub ht2).fun_sub ht3).fun_add ht4).fun_sub ht5).fun_add ht6)
    rw [hB_hd.deriv, deriv_projectiveKineticDensity, projectiveKineticGradU_apply,
      smearedBolGradV_apply, projectiveKineticGradV_apply, smearedBolGradU_apply,
      bolOperator3_def, bolOperator3_def]
    ring
  have hi_dB : IntervalIntegrable (fun x ↦ -(q / 2 : ℝ) * deriv B x) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (contDiff_deriv_of_top hB_cd).continuous).intervalIntegrable _ _
  have hi_rhs : IntervalIntegrable
      (fun x ↦ μ x * ξ x * deriv (projectiveKineticDensity q u v) x) volume 0 (2 * Real.pi) := by
    have hfn : (fun x ↦ μ x * ξ x * deriv (projectiveKineticDensity q u v) x) =
        fun x ↦ μ x * ξ x * ((1 / 2 : ℝ) * v x * bolOperator3 u q v x) :=
      funext fun x ↦ by rw [deriv_projectiveKineticDensity]
    rw [hfn]
    exact ((μ.continuous.mul ξ.continuous).mul
      ((continuous_const.mul v.continuous).mul (cont_bolOperator3 q u v))).intervalIntegrable _ _
  rw [circleCotangentBracket_def]
  have hcongr : (∫ x in (0 : ℝ)..(2 * Real.pi),
      (projectiveKineticGradU μ v x * smearedBolGradV q ξ u x -
        projectiveKineticGradV q μ u v x * smearedBolGradU ξ v x)) =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        (-(q / 2 : ℝ) * deriv B x -
          μ x * ξ x * deriv (projectiveKineticDensity q u v) x) :=
    intervalIntegral.integral_congr fun x _ ↦ (hdB x).symm
  rw [hcongr, intervalIntegral.integral_sub hi_dB hi_rhs, intervalIntegral.integral_const_mul,
    periodic_integral_deriv_eq_zero hB_cd hB_per, mul_zero, zero_sub]

end Dynamics
