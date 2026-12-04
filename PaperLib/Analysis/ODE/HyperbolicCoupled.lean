/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.ODE.NormalMode

/-!
# Second-Order Hyperbolic Equations and Coupled Uniform-Sum Systems

This module develops the theory of the constant-coefficient second-order hyperbolic equation
`u'' = ω² u` on arbitrary real normed spaces `E`, together with coupled first-order uniform-sum
systems `t'ᵢ = ∑ j, xⱼ`, `x'ⱼ = ∑ i, tᵢ` of arbitrary signature `(s, r) : ℕ × ℕ`:

1. `ODE.IsSecondOrderHyperbolic` and `ODE.hyperbolicExpComb`: linear closure, global IVP
   uniqueness via `TauCeti.eq_of_hasDerivAt_of_hasDerivAt_apply`, general exponential solution at
   `ω ≠ 0`, unconditional cosine reconstruction, and scalar bridges to `Complex.cosh`/`sinh`.
2. `ODE.IsCoupledHyperbolic` and `ODE.coupledHyperbolicOp`: bounded linear generator on
   `(Fin s → E) × (Fin r → E)` and global IVP uniqueness via `ODE_solution_unique_univ`.
3. `ODE.coupledTimelike` and `ODE.coupledSpacelike`: explicit closed-form solutions, velocity
   profiles, coordinate-difference constancy, second-order reduction, universal characterization
   `ODE.isCoupledHyperbolic_and_initial_iff_eq_coupled`, stepwise reconstructions for `1 ≤ s`,
   `1 ≤ r`, and integral formula `ODE.IsCoupledHyperbolic.timelike_eq_integral_spacelike`.
4. `ODE.double_sum_cancel`, `ODE.IsCoupledHyperbolic.orthogonality`,
   `ODE.IsCoupledHyperbolic.quad_const`, and `ODE.quad_coupled_eq`: Lorentzian orthogonality and
   conservation of `-(∑ i, t ψ i ^ 2) + ∑ j, x ψ j ^ 2` over real normed commutative algebras.
5. Active `ℝ`/`ℂ` and negative separation witnesses for `ODE.IsSecondOrderHyperbolic` and
   `ODE.IsCoupledHyperbolic`.

## Main declarations

* `ODE.IsSecondOrderHyperbolic`, `ODE.isSecondOrderHyperbolic_def`,
  `ODE.isSecondOrderHyperbolic_iff`, `ODE.IsSecondOrderHyperbolic.eq_of_eq_at`,
  `ODE.hyperbolicExpComb`, `ODE.hyperbolicExpComb_apply`, `ODE.hyperbolicExpComb_zero`,
  `ODE.hasDerivAt_hyperbolicExpComb`, `ODE.hasDerivAt_hyperbolicExpComb_snd`,
  `ODE.isSecondOrderHyperbolic_hyperbolicExpComb`, `ODE.hyperbolicExpComb_cosh_smul`,
  `ODE.IsSecondOrderHyperbolic.eq_hyperbolicExpComb_of_initial`,
  `ODE.isSecondOrderHyperbolic_iff_exists_hyperbolicExpComb`,
  `ODE.IsSecondOrderHyperbolic.eq_cosh_smul_of_initial`, `ODE.realCosh_smul_complex`,
  `ODE.realSinh_smul_complex`.
* `ODE.IsCoupledHyperbolic`, `ODE.isCoupledHyperbolic_def`, `ODE.isCoupledHyperbolic_iff`,
  `ODE.coupledHyperbolicOp`, `ODE.IsCoupledHyperbolic.eq_of_eq_at`.
* `ODE.coupledTimelike`, `ODE.coupledSpacelike`, `ODE.coupledTimelikeVel`,
  `ODE.coupledSpacelikeVel`, `ODE.hasDerivAt_coupledTimelike`, `ODE.hasDerivAt_coupledSpacelike`,
  `ODE.hasDerivAt_coupledTimelike_eq`, `ODE.hasDerivAt_coupledSpacelike_eq`,
  `ODE.isCoupledHyperbolic_coupled`, `ODE.IsCoupledHyperbolic.spacelike_eq_of_initial_eq`,
  `ODE.IsCoupledHyperbolic.timelike_eq_of_initial_eq`,
  `ODE.IsCoupledHyperbolic.isSecondOrderHyperbolic_spacelike_of_initial_eq`,
  `ODE.IsCoupledHyperbolic.isSecondOrderHyperbolic_timelike_of_initial_eq`,
  `ODE.IsCoupledHyperbolic.eq_coupled_of_initial`,
  `ODE.isCoupledHyperbolic_and_initial_iff_eq_coupled`,
  `ODE.IsCoupledHyperbolic.spacelike_eq_hyperbolicExpComb_of_initial`,
  `ODE.IsCoupledHyperbolic.spacelike_eq_cosh_of_initial`,
  `ODE.IsCoupledHyperbolic.timelike_eq_sinh_of_initial`,
  `ODE.IsCoupledHyperbolic.timelike_eq_integral_spacelike`.
* `ODE.double_sum_cancel`, `ODE.IsCoupledHyperbolic.orthogonality`,
  `ODE.IsCoupledHyperbolic.hasDerivAt_quad`, `ODE.IsCoupledHyperbolic.quad_const`,
  `ODE.quad_coupled_eq`.
* `ODE.isSecondOrderHyperbolic_sinh_cosh`, `ODE.not_isSecondOrderHyperbolic_const`,
  `ODE.not_isCoupledHyperbolic_const`, `ODE.exists_hyperbolicCoupled_witnesses`.
-/

@[expose] public section

namespace ODE

/-! ### 1. Second-Order Hyperbolic Equations `u'' = ω² u` -/

section HyperbolicExpCombModule

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Exponential linear combination `ψ ↦ exp (ω * ψ) • a + exp (-(ω * ψ)) • b` in `E`. -/
noncomputable def hyperbolicExpComb (ω : ℝ) (a b : E) (ψ : ℝ) : E :=
  Real.exp (ω * ψ) • a + Real.exp (-(ω * ψ)) • b

/-- Function-level unfolding of `ODE.hyperbolicExpComb`. -/
theorem hyperbolicExpComb_def (ω : ℝ) (a b : E) :
    hyperbolicExpComb ω a b = fun ψ ↦ Real.exp (ω * ψ) • a + Real.exp (-(ω * ψ)) • b := rfl

/-- Pointwise evaluation of `ODE.hyperbolicExpComb`. -/
@[simp, grind =]
theorem hyperbolicExpComb_apply (ω : ℝ) (a b : E) (ψ : ℝ) :
    hyperbolicExpComb ω a b ψ = Real.exp (ω * ψ) • a + Real.exp (-(ω * ψ)) • b := rfl

/-- Evaluation of `ODE.hyperbolicExpComb` at `ψ = 0`. -/
theorem hyperbolicExpComb_zero (ω : ℝ) (a b : E) : hyperbolicExpComb ω a b 0 = a + b := by
  simp

/-- Evaluation of `ODE.hyperbolicExpComb` at frequency `ω = 0`. -/
theorem hyperbolicExpComb_zero_freq (a b : E) (ψ : ℝ) : hyperbolicExpComb 0 a b ψ = a + b := by
  simp

/-- Symmetric specialization `a = b = (2 : ℝ)⁻¹ • r₀` reduces `ODE.hyperbolicExpComb` to
`Real.cosh (ω * ψ) • r₀`. -/
theorem hyperbolicExpComb_cosh_smul (ω : ℝ) (r₀ : E) (ψ : ℝ) :
    hyperbolicExpComb ω ((2 : ℝ)⁻¹ • r₀) ((2 : ℝ)⁻¹ • r₀) ψ = Real.cosh (ω * ψ) • r₀ := by
  rw [hyperbolicExpComb_apply, Real.cosh_eq, smul_smul, smul_smul, ← add_smul]
  congr 1; ring

/-- Antisymmetric specialization `a = (2 : ℝ)⁻¹ • r₀`, `b = -((2 : ℝ)⁻¹ • r₀)` reduces
`ODE.hyperbolicExpComb` to `Real.sinh (ω * ψ) • r₀`. -/
theorem hyperbolicExpComb_sinh_smul (ω : ℝ) (r₀ : E) (ψ : ℝ) :
    hyperbolicExpComb ω ((2 : ℝ)⁻¹ • r₀) (-((2 : ℝ)⁻¹ • r₀)) ψ = Real.sinh (ω * ψ) • r₀ := by
  rw [hyperbolicExpComb_apply, Real.sinh_eq, smul_neg, ← neg_smul, smul_smul, smul_smul,
    ← add_smul]
  congr 1; ring

end HyperbolicExpCombModule

section SecondOrderHyperbolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A pair `(u, u')` of curves `ℝ → E` solves `u'' = ω² u` if `HasDerivAt u (u' ψ) ψ` and
`HasDerivAt u' ((ω ^ 2) • u ψ) ψ` for all `ψ : ℝ`. -/
def IsSecondOrderHyperbolic (ω : ℝ) (u u' : ℝ → E) : Prop :=
  (∀ ψ, HasDerivAt u (u' ψ) ψ) ∧ (∀ ψ, HasDerivAt u' ((ω ^ 2) • u ψ) ψ)

/-- Explicit defining formula for `ODE.IsSecondOrderHyperbolic`. -/
theorem isSecondOrderHyperbolic_def (ω : ℝ) (u u' : ℝ → E) :
    IsSecondOrderHyperbolic ω u u' =
      ((∀ ψ, HasDerivAt u (u' ψ) ψ) ∧ (∀ ψ, HasDerivAt u' ((ω ^ 2) • u ψ) ψ)) := rfl

/-- Characterization of `ODE.IsSecondOrderHyperbolic` by its derivative conditions. -/
@[grind =]
theorem isSecondOrderHyperbolic_iff {ω : ℝ} {u u' : ℝ → E} :
    IsSecondOrderHyperbolic ω u u' ↔
      (∀ ψ, HasDerivAt u (u' ψ) ψ) ∧ (∀ ψ, HasDerivAt u' ((ω ^ 2) • u ψ) ψ) := Iff.rfl

/-- `ODE.IsSecondOrderHyperbolic` is invariant under negating `ω`. -/
theorem isSecondOrderHyperbolic_neg {ω : ℝ} {u u' : ℝ → E} :
    IsSecondOrderHyperbolic (-ω) u u' ↔ IsSecondOrderHyperbolic ω u u' := by
  simp only [isSecondOrderHyperbolic_iff, neg_sq]

/-- The zero pair `(0, 0)` solves `u'' = ω² u` for every `ω : ℝ`. -/
theorem isSecondOrderHyperbolic_zero (ω : ℝ) :
    IsSecondOrderHyperbolic ω (fun _ ↦ (0 : E)) (fun _ ↦ 0) :=
  ⟨fun ψ ↦ hasDerivAt_const ψ (0 : E), fun ψ ↦ by
    simpa only [smul_zero] using hasDerivAt_const ψ (0 : E)⟩

/-- Scalar multiples of a solution of `u'' = ω² u` remain solutions. -/
theorem IsSecondOrderHyperbolic.smul {ω : ℝ} {u u' : ℝ → E}
    (h : IsSecondOrderHyperbolic ω u u') (c : ℝ) :
    IsSecondOrderHyperbolic ω (fun ψ ↦ c • u ψ) (fun ψ ↦ c • u' ψ) :=
  ⟨fun ψ ↦ (h.1 ψ).fun_const_smul c, fun ψ ↦ by
    simpa only [smul_comm c (ω ^ 2)] using (h.2 ψ).fun_const_smul c⟩

/-- Sums of solutions of `u'' = ω² u` remain solutions. -/
theorem IsSecondOrderHyperbolic.add {ω : ℝ} {u u' w w' : ℝ → E}
    (hu : IsSecondOrderHyperbolic ω u u') (hw : IsSecondOrderHyperbolic ω w w') :
    IsSecondOrderHyperbolic ω (fun ψ ↦ u ψ + w ψ) (fun ψ ↦ u' ψ + w' ψ) :=
  ⟨fun ψ ↦ (hu.1 ψ).fun_add (hw.1 ψ), fun ψ ↦ by
    simpa only [smul_add] using (hu.2 ψ).fun_add (hw.2 ψ)⟩

/-- Differences of solutions of `u'' = ω² u` remain solutions. -/
theorem IsSecondOrderHyperbolic.sub {ω : ℝ} {u u' w w' : ℝ → E}
    (hu : IsSecondOrderHyperbolic ω u u') (hw : IsSecondOrderHyperbolic ω w w') :
    IsSecondOrderHyperbolic ω (fun ψ ↦ u ψ - w ψ) (fun ψ ↦ u' ψ - w' ψ) :=
  ⟨fun ψ ↦ (hu.1 ψ).fun_sub (hw.1 ψ), fun ψ ↦ by
    simpa only [smul_sub] using (hu.2 ψ).fun_sub (hw.2 ψ)⟩

/-- First derivative of `ODE.hyperbolicExpComb`: `d/dψ H_ω(a, b)(ψ) = H_ω(ω • a, -(ω • b))(ψ)`. -/
theorem hasDerivAt_hyperbolicExpComb (ω : ℝ) (a b : E) (ψ : ℝ) :
    HasDerivAt (hyperbolicExpComb ω a b) (hyperbolicExpComb ω (ω • a) (-(ω • b)) ψ) ψ := by
  have h1 : HasDerivAt (fun τ ↦ Real.exp (ω * τ)) (Real.exp (ω * ψ) * ω) ψ := by
    simpa only [mul_one] using ((hasDerivAt_id' ψ).const_mul ω).exp
  have h2 : HasDerivAt (fun τ ↦ Real.exp (-(ω * τ))) (Real.exp (-(ω * ψ)) * (-ω)) ψ := by
    simpa only [mul_one, neg_mul] using ((hasDerivAt_id' ψ).const_mul (-ω)).exp
  refine ((h1.smul_const a).fun_add (h2.smul_const b)).congr_deriv ?_
  rw [hyperbolicExpComb_apply, mul_neg, neg_smul, ← smul_smul, ← smul_smul, smul_neg]

/-- Second derivative of `ODE.hyperbolicExpComb`:
`d/dψ H_ω(ω • a, -(ω • b))(ψ) = (ω ^ 2) • H_ω(a, b)(ψ)`. -/
theorem hasDerivAt_hyperbolicExpComb_snd (ω : ℝ) (a b : E) (ψ : ℝ) :
    HasDerivAt (hyperbolicExpComb ω (ω • a) (-(ω • b)))
      ((ω ^ 2) • hyperbolicExpComb ω a b ψ) ψ := by
  refine (hasDerivAt_hyperbolicExpComb ω (ω • a) (-(ω • b)) ψ).congr_deriv ?_
  simp only [hyperbolicExpComb_apply, smul_neg, neg_neg, smul_add, smul_smul, sq]
  rw [mul_comm (Real.exp (ω * ψ)), mul_comm (Real.exp (-(ω * ψ)))]

/-- Every `ODE.hyperbolicExpComb ω a b` solves `u'' = ω² u` with velocity
`ODE.hyperbolicExpComb ω (ω • a) (-(ω • b))`. -/
theorem isSecondOrderHyperbolic_hyperbolicExpComb (ω : ℝ) (a b : E) :
    IsSecondOrderHyperbolic ω (hyperbolicExpComb ω a b)
      (hyperbolicExpComb ω (ω • a) (-(ω • b))) :=
  ⟨hasDerivAt_hyperbolicExpComb ω a b, hasDerivAt_hyperbolicExpComb_snd ω a b⟩

/-- **Global IVP uniqueness for `u'' = ω² u`.** Two solutions agreeing in value and velocity at
`ψ₀ : ℝ` agree everywhere on `ℝ`. -/
theorem IsSecondOrderHyperbolic.eq_of_eq_at {ω : ℝ} {u u' w w' : ℝ → E}
    (hu : IsSecondOrderHyperbolic ω u u') (hw : IsSecondOrderHyperbolic ω w w') {ψ₀ : ℝ}
    (h₀ : u ψ₀ = w ψ₀) (h₀' : u' ψ₀ = w' ψ₀) : u = w ∧ u' = w' := by
  let A : E →L[ℝ] E := (ω ^ 2) • ContinuousLinearMap.id ℝ E
  have hu' : ∀ ψ, HasDerivAt u' (A (u ψ)) ψ := fun ψ ↦ by
    simpa only [A, smul_apply, ContinuousLinearMap.id_apply] using hu.2 ψ
  have hw' : ∀ ψ, HasDerivAt w' (A (w ψ)) ψ := fun ψ ↦ by
    simpa only [A, smul_apply, ContinuousLinearMap.id_apply] using hw.2 ψ
  have hpos : u = w := TauCeti.eq_of_hasDerivAt_of_hasDerivAt_apply hu.1 hu' hw.1 hw' h₀ h₀'
  exact ⟨hpos, funext fun ψ ↦ (hu.1 ψ).unique (hpos ▸ hw.1 ψ)⟩

/-- **Closed-form exponential representation (`ω ≠ 0`).** Every solution `(u, u')` of `u'' = ω² u`
equals `ODE.hyperbolicExpComb ω a b` with `a = 2⁻¹ • (u 0 + ω⁻¹ • u' 0)` and
`b = 2⁻¹ • (u 0 - ω⁻¹ • u' 0)`. -/
theorem IsSecondOrderHyperbolic.eq_hyperbolicExpComb_of_initial {ω : ℝ} (hω : ω ≠ 0)
    {u u' : ℝ → E} (hu : IsSecondOrderHyperbolic ω u u') :
    u = hyperbolicExpComb ω ((2 : ℝ)⁻¹ • (u 0 + ω⁻¹ • u' 0))
          ((2 : ℝ)⁻¹ • (u 0 - ω⁻¹ • u' 0)) ∧
      u' = hyperbolicExpComb ω (ω • ((2 : ℝ)⁻¹ • (u 0 + ω⁻¹ • u' 0)))
          (-(ω • ((2 : ℝ)⁻¹ • (u 0 - ω⁻¹ • u' 0)))) := by
  refine hu.eq_of_eq_at (isSecondOrderHyperbolic_hyperbolicExpComb ω _ _) (ψ₀ := 0) ?_ ?_
  · rw [hyperbolicExpComb_zero, ← smul_add]
    have hsum : u 0 + ω⁻¹ • u' 0 + (u 0 - ω⁻¹ • u' 0) = (2 : ℝ) • u 0 := by module
    rw [hsum, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  · rw [hyperbolicExpComb_zero, ← sub_eq_add_neg, ← smul_sub, ← smul_sub]
    have hdiff : u 0 + ω⁻¹ • u' 0 - (u 0 - ω⁻¹ • u' 0) = (2 : ℝ) • (ω⁻¹ • u' 0) := by module
    rw [hdiff, smul_smul, smul_smul, smul_smul]
    have hcoeff : ω * (2 : ℝ)⁻¹ * 2 * ω⁻¹ = 1 := by field_simp
    rw [hcoeff, one_smul]

/-- **Characterization of solutions of `u'' = ω² u` for `ω ≠ 0`.** -/
theorem isSecondOrderHyperbolic_iff_exists_hyperbolicExpComb {ω : ℝ} (hω : ω ≠ 0)
    {u u' : ℝ → E} :
    IsSecondOrderHyperbolic ω u u' ↔
      ∃ a b : E, u = hyperbolicExpComb ω a b ∧
        u' = hyperbolicExpComb ω (ω • a) (-(ω • b)) := by
  refine ⟨fun hu ↦ ⟨_, _, hu.eq_hyperbolicExpComb_of_initial hω⟩, ?_⟩
  rintro ⟨a, b, rfl, rfl⟩
  exact isSecondOrderHyperbolic_hyperbolicExpComb ω a b

/-- Existence-of-velocity characterization for `u'' = ω² u` when `ω ≠ 0`. -/
theorem exists_isSecondOrderHyperbolic_iff_exists_hyperbolicExpComb {ω : ℝ} (hω : ω ≠ 0)
    {u : ℝ → E} :
    (∃ u', IsSecondOrderHyperbolic ω u u') ↔ ∃ a b : E, u = hyperbolicExpComb ω a b := by
  refine ⟨?_, fun ⟨a, b, h⟩ ↦ h ▸ ⟨_, isSecondOrderHyperbolic_hyperbolicExpComb ω a b⟩⟩
  rintro ⟨u', hu⟩
  rcases (isSecondOrderHyperbolic_iff_exists_hyperbolicExpComb hω).1 hu with ⟨a, b, rfl, _⟩
  exact ⟨a, b, rfl⟩

/-- **Zero-initial-velocity cosine solution (all `ω : ℝ`).** Solutions of `u'' = ω² u` with
`u 0 = r₀` and `u' 0 = 0` satisfy `u ψ = Real.cosh (ω * ψ) • r₀` and
`u' ψ = (ω * Real.sinh (ω * ψ)) • r₀`. -/
theorem IsSecondOrderHyperbolic.eq_cosh_smul_of_initial {ω : ℝ} {u u' : ℝ → E}
    (hu : IsSecondOrderHyperbolic ω u u') {r₀ : E} (h₀ : u 0 = r₀) (h₀' : u' 0 = 0) :
    u = (fun ψ ↦ Real.cosh (ω * ψ) • r₀) ∧ u' = (fun ψ ↦ (ω * Real.sinh (ω * ψ)) • r₀) := by
  have hw : IsSecondOrderHyperbolic ω (fun ψ ↦ Real.cosh (ω * ψ) • r₀)
      (fun ψ ↦ (ω * Real.sinh (ω * ψ)) • r₀) := by
    refine ⟨fun ψ ↦ ?_, fun ψ ↦ ?_⟩
    · have hlin : HasDerivAt (fun τ ↦ ω * τ) ω ψ := by
        simpa only [mul_one] using (hasDerivAt_id' ψ).const_mul ω
      exact (((Real.hasDerivAt_cosh (ω * ψ)).comp ψ hlin).smul_const r₀).congr_deriv
        (by rw [mul_comm])
    · have hlin : HasDerivAt (fun τ ↦ ω * τ) ω ψ := by
        simpa only [mul_one] using (hasDerivAt_id' ψ).const_mul ω
      refine ((((Real.hasDerivAt_sinh (ω * ψ)).comp ψ hlin).const_mul ω).smul_const r₀).congr_deriv
        ?_
      simp only [smul_smul]; congr 1; ring
  exact hu.eq_of_eq_at hw (ψ₀ := 0) (by simp [h₀]) (by simp [h₀'])

/-- Scalar bridge: `Real.cosh x • z = Complex.cosh x * z` on `ℂ`. -/
theorem realCosh_smul_complex (x : ℝ) (z : ℂ) : Real.cosh x • z = Complex.cosh x * z := by
  rw [Complex.real_smul, Complex.ofReal_cosh]

/-- Scalar bridge: `Real.sinh x • z = Complex.sinh x * z` on `ℂ`. -/
theorem realSinh_smul_complex (x : ℝ) (z : ℂ) : Real.sinh x • z = Complex.sinh x * z := by
  rw [Complex.real_smul, Complex.ofReal_sinh]

end SecondOrderHyperbolic

/-! ### 2. Coupled First-Order Uniform-Sum Systems and Global IVP Uniqueness -/

section CoupledOp

/-- Bounded `ℝ`-linear generator on `(Fin s → E) × (Fin r → E)` mapping `(v, w)` to
`((fun _ ↦ ∑ j, w j), (fun _ ↦ ∑ i, v i))`. -/
def coupledHyperbolicOp (s r : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ((Fin s → E) × (Fin r → E)) →L[ℝ] ((Fin s → E) × (Fin r → E)) where
  toFun p := (fun _ ↦ ∑ j : Fin r, p.2 j, fun _ ↦ ∑ i : Fin s, p.1 i)
  map_add' p q := by ext <;> simp [Finset.sum_add_distrib]
  map_smul' c p := by ext <;> simp [Finset.smul_sum]
  cont := by fun_prop

/-- Explicit defining formula for `ODE.coupledHyperbolicOp`. -/
theorem coupledHyperbolicOp_def (s r : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : (Fin s → E) × (Fin r → E)) :
    coupledHyperbolicOp s r E p = (fun _ ↦ ∑ j : Fin r, p.2 j, fun _ ↦ ∑ i : Fin s, p.1 i) :=
  rfl

/-- Pointwise evaluation of `ODE.coupledHyperbolicOp` on a pair `(v, w)`. -/
@[simp, grind =]
theorem coupledHyperbolicOp_apply (s r : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Fin s → E) (w : Fin r → E) :
    coupledHyperbolicOp s r E (v, w) = (fun _ ↦ ∑ j : Fin r, w j, fun _ ↦ ∑ i : Fin s, v i) :=
  rfl

end CoupledOp

section CoupledSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A pair `(t, x)` with `t : ℝ → Fin s → E` and `x : ℝ → Fin r → E` solves the coupled
hyperbolic uniform-sum ODE system of signature `(s, r)` if `tᵢ' = ∑ j, xⱼ` and `xⱼ' = ∑ i, tᵢ`
for all `ψ : ℝ`. -/
def IsCoupledHyperbolic (s r : ℕ) (t : ℝ → Fin s → E) (x : ℝ → Fin r → E) : Prop :=
  (∀ ψ i, HasDerivAt (fun τ ↦ t τ i) (∑ j : Fin r, x ψ j) ψ) ∧
    (∀ ψ j, HasDerivAt (fun τ ↦ x τ j) (∑ i : Fin s, t ψ i) ψ)

/-- Explicit defining formula for `ODE.IsCoupledHyperbolic`. -/
theorem isCoupledHyperbolic_def (s r : ℕ) (t : ℝ → Fin s → E) (x : ℝ → Fin r → E) :
    IsCoupledHyperbolic s r t x =
      ((∀ ψ i, HasDerivAt (fun τ ↦ t τ i) (∑ j : Fin r, x ψ j) ψ) ∧
        (∀ ψ j, HasDerivAt (fun τ ↦ x τ j) (∑ i : Fin s, t ψ i) ψ)) := rfl

/-- Characterization of `ODE.IsCoupledHyperbolic` by its coordinate derivative equations. -/
@[grind =]
theorem isCoupledHyperbolic_iff {s r : ℕ} {t : ℝ → Fin s → E} {x : ℝ → Fin r → E} :
    IsCoupledHyperbolic s r t x ↔
      (∀ ψ i, HasDerivAt (fun τ ↦ t τ i) (∑ j : Fin r, x ψ j) ψ) ∧
        (∀ ψ j, HasDerivAt (fun τ ↦ x τ j) (∑ i : Fin s, t ψ i) ψ) := Iff.rfl

/-- The trivial pair `(0, 0)` solves `ODE.IsCoupledHyperbolic s r`. -/
theorem isCoupledHyperbolic_zero (s r : ℕ) :
    IsCoupledHyperbolic s r (fun _ _ ↦ (0 : E)) (fun _ _ ↦ 0) :=
  ⟨fun ψ _ ↦ by simpa only [Finset.sum_const_zero] using hasDerivAt_const ψ (0 : E),
    fun ψ _ ↦ by simpa only [Finset.sum_const_zero] using hasDerivAt_const ψ (0 : E)⟩

/-- Scalar multiples of a solution of `ODE.IsCoupledHyperbolic s r` remain solutions. -/
theorem IsCoupledHyperbolic.smul {s r : ℕ} {t : ℝ → Fin s → E} {x : ℝ → Fin r → E}
    (h : IsCoupledHyperbolic s r t x) (c : ℝ) :
    IsCoupledHyperbolic s r (fun ψ i ↦ c • t ψ i) (fun ψ j ↦ c • x ψ j) :=
  ⟨fun ψ i ↦ by simpa only [Finset.smul_sum] using (h.1 ψ i).fun_const_smul c,
    fun ψ j ↦ by simpa only [Finset.smul_sum] using (h.2 ψ j).fun_const_smul c⟩

/-- Pointwise sums of solutions of `ODE.IsCoupledHyperbolic s r` remain solutions. -/
theorem IsCoupledHyperbolic.add {s r : ℕ} {t₁ t₂ : ℝ → Fin s → E} {x₁ x₂ : ℝ → Fin r → E}
    (h₁ : IsCoupledHyperbolic s r t₁ x₁) (h₂ : IsCoupledHyperbolic s r t₂ x₂) :
    IsCoupledHyperbolic s r (fun ψ i ↦ t₁ ψ i + t₂ ψ i) (fun ψ j ↦ x₁ ψ j + x₂ ψ j) :=
  ⟨fun ψ i ↦ by simpa only [Finset.sum_add_distrib] using (h₁.1 ψ i).fun_add (h₂.1 ψ i),
    fun ψ j ↦ by simpa only [Finset.sum_add_distrib] using (h₁.2 ψ j).fun_add (h₂.2 ψ j)⟩

/-- Pointwise differences of solutions of `ODE.IsCoupledHyperbolic s r` remain solutions. -/
theorem IsCoupledHyperbolic.sub {s r : ℕ} {t₁ t₂ : ℝ → Fin s → E} {x₁ x₂ : ℝ → Fin r → E}
    (h₁ : IsCoupledHyperbolic s r t₁ x₁) (h₂ : IsCoupledHyperbolic s r t₂ x₂) :
    IsCoupledHyperbolic s r (fun ψ i ↦ t₁ ψ i - t₂ ψ i) (fun ψ j ↦ x₁ ψ j - x₂ ψ j) :=
  ⟨fun ψ i ↦ by simpa only [Finset.sum_sub_distrib] using (h₁.1 ψ i).fun_sub (h₂.1 ψ i),
    fun ψ j ↦ by simpa only [Finset.sum_sub_distrib] using (h₁.2 ψ j).fun_sub (h₂.2 ψ j)⟩

/-- Product-valued ODE formulation of `ODE.IsCoupledHyperbolic` via `ODE.coupledHyperbolicOp`. -/
theorem IsCoupledHyperbolic.hasDerivAt_prod {s r : ℕ} {t : ℝ → Fin s → E} {x : ℝ → Fin r → E}
    (h : IsCoupledHyperbolic s r t x) (ψ : ℝ) :
    HasDerivAt (fun τ ↦ (t τ, x τ)) (coupledHyperbolicOp s r E (t ψ, x ψ)) ψ :=
  (hasDerivAt_pi.2 (h.1 ψ)).prodMk (hasDerivAt_pi.2 (h.2 ψ))

/-- **Global IVP uniqueness for coupled uniform-sum hyperbolic systems.** For all `s, r : ℕ`, two
solutions of `ODE.IsCoupledHyperbolic s r` agreeing at a single point `ψ₀` coincide on `ℝ`. -/
theorem IsCoupledHyperbolic.eq_of_eq_at {s r : ℕ} {t₁ t₂ : ℝ → Fin s → E} {x₁ x₂ : ℝ → Fin r → E}
    (h₁ : IsCoupledHyperbolic s r t₁ x₁) (h₂ : IsCoupledHyperbolic s r t₂ x₂) {ψ₀ : ℝ}
    (ht₀ : t₁ ψ₀ = t₂ ψ₀) (hx₀ : x₁ ψ₀ = x₂ ψ₀) : t₁ = t₂ ∧ x₁ = x₂ := by
  let V := coupledHyperbolicOp s r E
  have h := ODE_solution_unique_univ (v := fun _ ↦ V) (s := fun _ ↦ Set.univ)
    (f := fun ψ ↦ (t₁ ψ, x₁ ψ)) (g := fun ψ ↦ (t₂ ψ, x₂ ψ)) (t₀ := ψ₀)
    (fun _ ↦ V.lipschitzWith.lipschitzOnWith)
    (fun ψ ↦ ⟨h₁.hasDerivAt_prod ψ, trivial⟩) (fun ψ ↦ ⟨h₂.hasDerivAt_prod ψ, trivial⟩)
    (Prod.ext ht₀ hx₀)
  exact ⟨funext fun ψ ↦ congrArg Prod.fst (congrFun h ψ),
    funext fun ψ ↦ congrArg Prod.snd (congrFun h ψ)⟩

end CoupledSystem

/-! ### 3. Canonical Hyperbolic Solution and Characterization under Uniform Initial Data -/

section CanonicalCoupledDefs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Canonical timelike profile `ψ ↦ fun _ ↦ (√(r / s) * sinh (√(s * r) * ψ)) • rEff`. -/
noncomputable def coupledTimelike (s r : ℕ) (rEff : E) (ψ : ℝ) : Fin s → E :=
  fun _ ↦ (Real.sqrt ((r : ℝ) / (s : ℝ)) * Real.sinh (Real.sqrt ((s : ℝ) * (r : ℝ)) * ψ)) • rEff

/-- Canonical spacelike profile `ψ ↦ fun _ ↦ cosh (√(s * r) * ψ) • rEff`. -/
noncomputable def coupledSpacelike (s r : ℕ) (rEff : E) (ψ : ℝ) : Fin r → E :=
  fun _ ↦ Real.cosh (Real.sqrt ((s : ℝ) * (r : ℝ)) * ψ) • rEff

/-- Explicit derivative profile `(r * cosh (√(s * r) * ψ)) • rEff` of `ODE.coupledTimelike`. -/
noncomputable def coupledTimelikeVel (s r : ℕ) (rEff : E) (ψ : ℝ) : Fin s → E :=
  fun _ ↦ ((r : ℝ) * Real.cosh (Real.sqrt ((s : ℝ) * (r : ℝ)) * ψ)) • rEff

/-- Explicit derivative profile `(√(s * r) * sinh (√(s * r) * ψ)) • rEff` of
`ODE.coupledSpacelike`. -/
noncomputable def coupledSpacelikeVel (s r : ℕ) (rEff : E) (ψ : ℝ) : Fin r → E :=
  fun _ ↦ (Real.sqrt ((s : ℝ) * (r : ℝ)) * Real.sinh (Real.sqrt ((s : ℝ) * (r : ℝ)) * ψ)) • rEff

/-- Function-level unfolding of `ODE.coupledTimelike`. -/
theorem coupledTimelike_def (s r : ℕ) (rEff : E) (ψ : ℝ) :
    coupledTimelike s r rEff ψ = fun _ ↦
      (Real.sqrt ((r : ℝ) / (s : ℝ)) * Real.sinh (Real.sqrt ((s : ℝ) * (r : ℝ)) * ψ)) • rEff :=
  rfl

/-- Coordinate evaluation of `ODE.coupledTimelike`. -/
@[simp, grind =]
theorem coupledTimelike_apply (s r : ℕ) (rEff : E) (ψ : ℝ) (i : Fin s) :
    coupledTimelike s r rEff ψ i =
      (Real.sqrt ((r : ℝ) / (s : ℝ)) * Real.sinh (Real.sqrt ((s : ℝ) * (r : ℝ)) * ψ)) • rEff :=
  rfl

/-- Initial value of `ODE.coupledTimelike` at `ψ = 0`. -/
@[simp]
theorem coupledTimelike_zero (s r : ℕ) (rEff : E) : coupledTimelike s r rEff 0 = 0 := by
  ext i; simp

/-- Function-level unfolding of `ODE.coupledSpacelike`. -/
theorem coupledSpacelike_def (s r : ℕ) (rEff : E) (ψ : ℝ) :
    coupledSpacelike s r rEff ψ =
      fun _ ↦ Real.cosh (Real.sqrt ((s : ℝ) * (r : ℝ)) * ψ) • rEff := rfl

/-- Coordinate evaluation of `ODE.coupledSpacelike`. -/
@[simp, grind =]
theorem coupledSpacelike_apply (s r : ℕ) (rEff : E) (ψ : ℝ) (j : Fin r) :
    coupledSpacelike s r rEff ψ j = Real.cosh (Real.sqrt ((s : ℝ) * (r : ℝ)) * ψ) • rEff :=
  rfl

/-- Initial value of `ODE.coupledSpacelike` at `ψ = 0`. -/
@[simp]
theorem coupledSpacelike_zero (s r : ℕ) (rEff : E) :
    coupledSpacelike s r rEff 0 = fun _ ↦ rEff := by
  ext j; simp

/-- Function-level unfolding of `ODE.coupledTimelikeVel`. -/
theorem coupledTimelikeVel_def (s r : ℕ) (rEff : E) (ψ : ℝ) :
    coupledTimelikeVel s r rEff ψ =
      fun _ ↦ ((r : ℝ) * Real.cosh (Real.sqrt ((s : ℝ) * (r : ℝ)) * ψ)) • rEff := rfl

/-- Coordinate evaluation of `ODE.coupledTimelikeVel`. -/
@[simp, grind =]
theorem coupledTimelikeVel_apply (s r : ℕ) (rEff : E) (ψ : ℝ) (i : Fin s) :
    coupledTimelikeVel s r rEff ψ i =
      ((r : ℝ) * Real.cosh (Real.sqrt ((s : ℝ) * (r : ℝ)) * ψ)) • rEff := rfl

/-- Function-level unfolding of `ODE.coupledSpacelikeVel`. -/
theorem coupledSpacelikeVel_def (s r : ℕ) (rEff : E) (ψ : ℝ) :
    coupledSpacelikeVel s r rEff ψ = fun _ ↦
      (Real.sqrt ((s : ℝ) * (r : ℝ)) * Real.sinh (Real.sqrt ((s : ℝ) * (r : ℝ)) * ψ)) • rEff :=
  rfl

/-- Coordinate evaluation of `ODE.coupledSpacelikeVel`. -/
@[simp, grind =]
theorem coupledSpacelikeVel_apply (s r : ℕ) (rEff : E) (ψ : ℝ) (j : Fin r) :
    coupledSpacelikeVel s r rEff ψ j =
      (Real.sqrt ((s : ℝ) * (r : ℝ)) * Real.sinh (Real.sqrt ((s : ℝ) * (r : ℝ)) * ψ)) • rEff :=
  rfl

private lemma nat_mul_sqrt_div (s r : ℕ) :
    (s : ℝ) * Real.sqrt ((r : ℝ) / (s : ℝ)) = Real.sqrt ((s : ℝ) * (r : ℝ)) := by
  by_cases hs : s = 0
  · subst hs; simp
  · have hs_pos : (0 : ℝ) < s := Nat.cast_pos.2 (Nat.pos_of_ne_zero hs)
    calc (s : ℝ) * Real.sqrt ((r : ℝ) / (s : ℝ))
        = Real.sqrt ((s : ℝ) ^ 2) * Real.sqrt ((r : ℝ) / (s : ℝ)) := by rw [Real.sqrt_sq hs_pos.le]
      _ = Real.sqrt ((s : ℝ) ^ 2 * ((r : ℝ) / (s : ℝ))) := by rw [← Real.sqrt_mul (by positivity)]
      _ = Real.sqrt ((s : ℝ) * (r : ℝ)) := by congr 1; field_simp [hs_pos.ne']

/-- `ODE.coupledTimelikeVel s r rEff ψ` equals `fun _ ↦ ∑ j : Fin r, coupledSpacelike s r rEff ψ j`.
-/
theorem coupledTimelikeVel_eq_sum_coupledSpacelike (s r : ℕ) (rEff : E) (ψ : ℝ) :
    coupledTimelikeVel s r rEff ψ = fun _ ↦ ∑ j : Fin r, coupledSpacelike s r rEff ψ j := by
  ext i
  simp only [coupledTimelikeVel_apply, coupledSpacelike_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

/-- `ODE.coupledSpacelikeVel s r rEff ψ` equals `fun _ ↦ ∑ i : Fin s, coupledTimelike s r rEff ψ i`.
-/
theorem coupledSpacelikeVel_eq_sum_coupledTimelike (s r : ℕ) (rEff : E) (ψ : ℝ) :
    coupledSpacelikeVel s r rEff ψ = fun _ ↦ ∑ i : Fin s, coupledTimelike s r rEff ψ i := by
  ext j
  simp only [coupledSpacelikeVel_apply, coupledTimelike_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    ← mul_assoc, nat_mul_sqrt_div]

end CanonicalCoupledDefs

section CanonicalCoupled

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma sqrt_div_mul_sqrt_mul {s r : ℕ} (hs : s ≠ 0) :
    Real.sqrt ((r : ℝ) / (s : ℝ)) * Real.sqrt ((s : ℝ) * (r : ℝ)) = (r : ℝ) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.2 (Nat.pos_of_ne_zero hs)
  rw [← Real.sqrt_mul (by positivity)]
  have hsq : ((r : ℝ) / (s : ℝ)) * ((s : ℝ) * (r : ℝ)) = (r : ℝ) ^ 2 := by
    field_simp [hs_pos.ne']
  rw [hsq, Real.sqrt_sq (Nat.cast_nonneg r)]

/-- Vector-valued derivative of `ODE.coupledTimelike` as `ODE.coupledTimelikeVel`. -/
theorem hasDerivAt_coupledTimelike (s r : ℕ) (rEff : E) (ψ : ℝ) :
    HasDerivAt (coupledTimelike s r rEff) (coupledTimelikeVel s r rEff ψ) ψ := by
  rw [hasDerivAt_pi]
  intro i
  have hs : s ≠ 0 := fun h ↦ by subst h; exact Fin.elim0 i
  set ω : ℝ := Real.sqrt ((s : ℝ) * (r : ℝ))
  have hlin : HasDerivAt (fun τ ↦ ω * τ) ω ψ := by
    simpa only [mul_one] using (hasDerivAt_id' ψ).const_mul ω
  refine ((((Real.hasDerivAt_sinh (ω * ψ)).comp ψ hlin).const_mul
    (Real.sqrt ((r : ℝ) / (s : ℝ)))).smul_const rEff).congr_deriv ?_
  simp only [coupledTimelikeVel_apply, ω]
  congr 1
  rw [← mul_assoc, mul_right_comm _ (Real.cosh _), sqrt_div_mul_sqrt_mul hs]

/-- Vector-valued derivative of `ODE.coupledSpacelike` as `ODE.coupledSpacelikeVel`. -/
theorem hasDerivAt_coupledSpacelike (s r : ℕ) (rEff : E) (ψ : ℝ) :
    HasDerivAt (coupledSpacelike s r rEff) (coupledSpacelikeVel s r rEff ψ) ψ := by
  rw [hasDerivAt_pi]
  intro j
  set ω : ℝ := Real.sqrt ((s : ℝ) * (r : ℝ))
  have hlin : HasDerivAt (fun τ ↦ ω * τ) ω ψ := by
    simpa only [mul_one] using (hasDerivAt_id' ψ).const_mul ω
  refine (((Real.hasDerivAt_cosh (ω * ψ)).comp ψ hlin).smul_const rEff).congr_deriv ?_
  simp only [coupledSpacelikeVel_apply, ω, mul_comm _ ω]

/-- Componentwise derivative of `ODE.coupledTimelike` as `∑ j, coupledSpacelike s r rEff ψ j`. -/
theorem hasDerivAt_coupledTimelike_eq (s r : ℕ) (rEff : E) (ψ : ℝ) (i : Fin s) :
    HasDerivAt (fun τ ↦ coupledTimelike s r rEff τ i)
      (∑ j : Fin r, coupledSpacelike s r rEff ψ j) ψ := by
  have hd := (hasDerivAt_pi.1 (hasDerivAt_coupledTimelike s r rEff ψ)) i
  rwa [coupledTimelikeVel_eq_sum_coupledSpacelike] at hd

/-- Componentwise derivative of `ODE.coupledSpacelike` as `∑ i, coupledTimelike s r rEff ψ i`. -/
theorem hasDerivAt_coupledSpacelike_eq (s r : ℕ) (rEff : E) (ψ : ℝ) (j : Fin r) :
    HasDerivAt (fun τ ↦ coupledSpacelike s r rEff τ j)
      (∑ i : Fin s, coupledTimelike s r rEff ψ i) ψ := by
  have hd := (hasDerivAt_pi.1 (hasDerivAt_coupledSpacelike s r rEff ψ)) j
  rwa [coupledSpacelikeVel_eq_sum_coupledTimelike] at hd

/-- For every `s, r : ℕ` and `rEff : E`,
`(ODE.coupledTimelike s r rEff, ODE.coupledSpacelike s r rEff)` solves
`ODE.IsCoupledHyperbolic s r`. -/
theorem isCoupledHyperbolic_coupled (s r : ℕ) (rEff : E) :
    IsCoupledHyperbolic s r (coupledTimelike s r rEff) (coupledSpacelike s r rEff) :=
  ⟨hasDerivAt_coupledTimelike_eq s r rEff, hasDerivAt_coupledSpacelike_eq s r rEff⟩

/-- Difference between any two spacelike coordinates of a solution is constant in `ψ`. -/
theorem IsCoupledHyperbolic.spacelike_sub_const {s r : ℕ} {t : ℝ → Fin s → E}
    {x : ℝ → Fin r → E} (h : IsCoupledHyperbolic s r t x) (j₁ j₂ : Fin r) (ψ ψ₀ : ℝ) :
    x ψ j₁ - x ψ j₂ = x ψ₀ j₁ - x ψ₀ j₂ := by
  have hd : ∀ τ, HasDerivAt (fun s ↦ x s j₁ - x s j₂) 0 τ := fun τ ↦ by
    simpa only [sub_self] using (h.2 τ j₁).fun_sub (h.2 τ j₂)
  exact is_const_of_deriv_eq_zero (fun τ ↦ (hd τ).differentiableAt) (fun τ ↦ (hd τ).deriv) ψ ψ₀

/-- Difference between any two timelike coordinates of a solution is constant in `ψ`. -/
theorem IsCoupledHyperbolic.timelike_sub_const {s r : ℕ} {t : ℝ → Fin s → E}
    {x : ℝ → Fin r → E} (h : IsCoupledHyperbolic s r t x) (i₁ i₂ : Fin s) (ψ ψ₀ : ℝ) :
    t ψ i₁ - t ψ i₂ = t ψ₀ i₁ - t ψ₀ i₂ := by
  have hd : ∀ τ, HasDerivAt (fun s ↦ t s i₁ - t s i₂) 0 τ := fun τ ↦ by
    simpa only [sub_self] using (h.1 τ i₁).fun_sub (h.1 τ i₂)
  exact is_const_of_deriv_eq_zero (fun τ ↦ (hd τ).differentiableAt) (fun τ ↦ (hd τ).deriv) ψ ψ₀

/-- **Coordinate equality for spacelike variables.** Equal spacelike coordinates at `ψ₀` remain
equal for all `ψ : ℝ`. -/
theorem IsCoupledHyperbolic.spacelike_eq_of_initial_eq {s r : ℕ} {t : ℝ → Fin s → E}
    {x : ℝ → Fin r → E} (h : IsCoupledHyperbolic s r t x) {ψ₀ : ℝ} {j₁ j₂ : Fin r}
    (hj : x ψ₀ j₁ = x ψ₀ j₂) (ψ : ℝ) : x ψ j₁ = x ψ j₂ :=
  sub_eq_zero.1 ((h.spacelike_sub_const j₁ j₂ ψ ψ₀).trans (sub_eq_zero.2 hj))

/-- **Coordinate equality for timelike variables.** Equal timelike coordinates at `ψ₀` remain
equal for all `ψ : ℝ`. -/
theorem IsCoupledHyperbolic.timelike_eq_of_initial_eq {s r : ℕ} {t : ℝ → Fin s → E}
    {x : ℝ → Fin r → E} (h : IsCoupledHyperbolic s r t x) {ψ₀ : ℝ} {i₁ i₂ : Fin s}
    (hi : t ψ₀ i₁ = t ψ₀ i₂) (ψ : ℝ) : t ψ i₁ = t ψ i₂ :=
  sub_eq_zero.1 ((h.timelike_sub_const i₁ i₂ ψ ψ₀).trans (sub_eq_zero.2 hi))

/-- **Second-order reduction for spacelike coordinates.** Under uniform spacelike initial data at
`ψ₀`, `(x · j, ∑ i, t · i)` solves `ODE.IsSecondOrderHyperbolic (Real.sqrt (s * r))`. -/
theorem IsCoupledHyperbolic.isSecondOrderHyperbolic_spacelike_of_initial_eq {s r : ℕ}
    {t : ℝ → Fin s → E} {x : ℝ → Fin r → E} (h : IsCoupledHyperbolic s r t x) {ψ₀ : ℝ}
    (hx₀ : ∀ j₁ j₂ : Fin r, x ψ₀ j₁ = x ψ₀ j₂) (j : Fin r) :
    IsSecondOrderHyperbolic (Real.sqrt ((s : ℝ) * (r : ℝ)))
      (fun τ ↦ x τ j) (fun τ ↦ ∑ i : Fin s, t τ i) := by
  refine ⟨fun ψ ↦ h.2 ψ j, fun ψ ↦ ?_⟩
  refine (HasDerivAt.fun_sum fun i _ ↦ h.1 ψ i).congr_deriv ?_
  have hxeq : ∀ k : Fin r, x ψ k = x ψ j := fun k ↦ h.spacelike_eq_of_initial_eq (hx₀ k j) ψ
  simp only [hxeq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ]
  rw [Real.sq_sqrt (by positivity), smul_smul, mul_comm (s : ℝ) (r : ℝ)]

/-- **Second-order reduction for timelike coordinates.** Under uniform timelike initial data at
`ψ₀`, `(t · i, ∑ j, x · j)` solves `ODE.IsSecondOrderHyperbolic (Real.sqrt (s * r))`. -/
theorem IsCoupledHyperbolic.isSecondOrderHyperbolic_timelike_of_initial_eq {s r : ℕ}
    {t : ℝ → Fin s → E} {x : ℝ → Fin r → E} (h : IsCoupledHyperbolic s r t x) {ψ₀ : ℝ}
    (ht₀ : ∀ i₁ i₂ : Fin s, t ψ₀ i₁ = t ψ₀ i₂) (i : Fin s) :
    IsSecondOrderHyperbolic (Real.sqrt ((s : ℝ) * (r : ℝ)))
      (fun τ ↦ t τ i) (fun τ ↦ ∑ j : Fin r, x τ j) := by
  refine ⟨fun ψ ↦ h.1 ψ i, fun ψ ↦ ?_⟩
  refine (HasDerivAt.fun_sum fun j _ ↦ h.2 ψ j).congr_deriv ?_
  have hteq : ∀ k : Fin s, t ψ k = t ψ i := fun k ↦ h.timelike_eq_of_initial_eq (ht₀ k i) ψ
  simp only [hteq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ]
  rw [Real.sq_sqrt (by positivity), smul_smul, mul_comm (r : ℝ) (s : ℝ)]

/-- **Universal closed-form identification under uniform initial data (all `s, r : ℕ`).** -/
theorem IsCoupledHyperbolic.eq_coupled_of_initial {s r : ℕ} {t : ℝ → Fin s → E}
    {x : ℝ → Fin r → E} (h : IsCoupledHyperbolic s r t x) {rEff : E}
    (ht₀ : t 0 = 0) (hx₀ : x 0 = fun _ ↦ rEff) :
    t = coupledTimelike s r rEff ∧ x = coupledSpacelike s r rEff :=
  h.eq_of_eq_at (isCoupledHyperbolic_coupled s r rEff) (ψ₀ := 0)
    (ht₀.trans (coupledTimelike_zero s r rEff).symm)
    (hx₀.trans (coupledSpacelike_zero s r rEff).symm)

/-- **Full characterization of coupled hyperbolic solutions with uniform initial data.** -/
theorem isCoupledHyperbolic_and_initial_iff_eq_coupled (s r : ℕ) (rEff : E)
    {t : ℝ → Fin s → E} {x : ℝ → Fin r → E} :
    (IsCoupledHyperbolic s r t x ∧ t 0 = 0 ∧ x 0 = fun _ ↦ rEff) ↔
      (t = coupledTimelike s r rEff ∧ x = coupledSpacelike s r rEff) := by
  refine ⟨fun ⟨h, ht₀, hx₀⟩ ↦ h.eq_coupled_of_initial ht₀ hx₀, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact ⟨isCoupledHyperbolic_coupled s r rEff,
    coupledTimelike_zero s r rEff, coupledSpacelike_zero s r rEff⟩

private lemma sqrt_mul_ne_zero {s r : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) :
    Real.sqrt ((s : ℝ) * (r : ℝ)) ≠ 0 :=
  (Real.sqrt_pos.2 (mul_pos (Nat.cast_pos.2 hs) (Nat.cast_pos.2 hr))).ne'

/-- **Stepwise exponential reconstruction for spacelike coordinates (`1 ≤ s`, `1 ≤ r`).** -/
theorem IsCoupledHyperbolic.spacelike_eq_hyperbolicExpComb_of_initial {s r : ℕ}
    (hs : 1 ≤ s) (hr : 1 ≤ r) {t : ℝ → Fin s → E} {x : ℝ → Fin r → E}
    (h : IsCoupledHyperbolic s r t x) {rEff : E} (ht₀ : t 0 = 0) (hx₀ : x 0 = fun _ ↦ rEff)
    (j : Fin r) :
    (fun τ ↦ x τ j) = hyperbolicExpComb (Real.sqrt ((s : ℝ) * (r : ℝ)))
      ((2 : ℝ)⁻¹ • rEff) ((2 : ℝ)⁻¹ • rEff) := by
  have hexp := ((h.isSecondOrderHyperbolic_spacelike_of_initial_eq (ψ₀ := 0)
    (fun j₁ j₂ ↦ by simp [hx₀]) j).eq_hyperbolicExpComb_of_initial (sqrt_mul_ne_zero hs hr)).1
  have hx0 : x 0 j = rEff := by simp [hx₀]
  have ht0 : ∑ i : Fin s, t 0 i = 0 := by simp [ht₀]
  simpa only [hx0, ht0, smul_zero, add_zero, sub_zero] using hexp

/-- **Stepwise hyperbolic-cosine reconstruction for spacelike coordinates (`1 ≤ s`, `1 ≤ r`).** -/
theorem IsCoupledHyperbolic.spacelike_eq_cosh_of_initial {s r : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    {t : ℝ → Fin s → E} {x : ℝ → Fin r → E} (h : IsCoupledHyperbolic s r t x) {rEff : E}
    (ht₀ : t 0 = 0) (hx₀ : x 0 = fun _ ↦ rEff) (j : Fin r) :
    (fun τ ↦ x τ j) = fun τ ↦ Real.cosh (Real.sqrt ((s : ℝ) * (r : ℝ)) * τ) • rEff := by
  ext τ
  rw [congrFun (h.spacelike_eq_hyperbolicExpComb_of_initial hs hr ht₀ hx₀ j) τ,
    hyperbolicExpComb_cosh_smul]

/-- **Stepwise hyperbolic-sine reconstruction for the timelike sum (`1 ≤ s`, `1 ≤ r`).** -/
theorem IsCoupledHyperbolic.sum_timelike_eq_sinh_of_initial {s r : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    {t : ℝ → Fin s → E} {x : ℝ → Fin r → E} (h : IsCoupledHyperbolic s r t x) {rEff : E}
    (ht₀ : t 0 = 0) (hx₀ : x 0 = fun _ ↦ rEff) :
    (fun τ ↦ ∑ i : Fin s, t τ i) =
      fun τ ↦ (Real.sqrt ((s : ℝ) * (r : ℝ)) *
        Real.sinh (Real.sqrt ((s : ℝ) * (r : ℝ)) * τ)) • rEff := by
  let j₀ : Fin r := ⟨0, hr⟩
  have hexp := ((h.isSecondOrderHyperbolic_spacelike_of_initial_eq (ψ₀ := 0)
    (fun j₁ j₂ ↦ by simp [hx₀]) j₀).eq_hyperbolicExpComb_of_initial (sqrt_mul_ne_zero hs hr)).2
  have hx0 : x 0 j₀ = rEff := by simp [hx₀]
  have ht0 : ∑ i : Fin s, t 0 i = 0 := by simp [ht₀]
  rw [hx0, ht0] at hexp
  simp only [smul_zero, add_zero, sub_zero] at hexp
  ext τ
  rw [congrFun hexp τ, hyperbolicExpComb_apply, Real.sinh_eq]
  simp only [smul_neg, smul_smul]
  rw [← neg_smul, ← add_smul]
  congr 1; ring

/-- **Stepwise antiderivative reconstruction for timelike coordinates (`1 ≤ s`, `1 ≤ r`).** -/
theorem IsCoupledHyperbolic.timelike_eq_sinh_of_initial {s r : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    {t : ℝ → Fin s → E} {x : ℝ → Fin r → E} (h : IsCoupledHyperbolic s r t x) {rEff : E}
    (ht₀ : t 0 = 0) (hx₀ : x 0 = fun _ ↦ rEff) (i : Fin s) :
    (fun τ ↦ t τ i) = fun τ ↦
      (Real.sqrt ((r : ℝ) / (s : ℝ)) * Real.sinh (Real.sqrt ((s : ℝ) * (r : ℝ)) * τ)) • rEff := by
  have hx_cosh : ∀ ψ (j : Fin r), x ψ j = Real.cosh (Real.sqrt ((s : ℝ) * (r : ℝ)) * ψ) • rEff :=
    fun ψ j ↦ congrFun (h.spacelike_eq_cosh_of_initial hs hr ht₀ hx₀ j) ψ
  have hd : ∀ ψ, HasDerivAt (fun τ ↦ t τ i - coupledTimelike s r rEff τ i) 0 ψ := fun ψ ↦ by
    have hd1 : HasDerivAt (fun τ ↦ t τ i)
        (∑ _j : Fin r, Real.cosh (Real.sqrt ((s : ℝ) * (r : ℝ)) * ψ) • rEff) ψ := by
      simpa only [hx_cosh] using h.1 ψ i
    have hd2 : HasDerivAt (fun τ ↦ coupledTimelike s r rEff τ i)
        (∑ _j : Fin r, Real.cosh (Real.sqrt ((s : ℝ) * (r : ℝ)) * ψ) • rEff) ψ :=
      hasDerivAt_coupledTimelike_eq s r rEff ψ i
    simpa only [sub_self] using hd1.fun_sub hd2
  ext τ
  have hconst := is_const_of_deriv_eq_zero (fun ψ ↦ (hd ψ).differentiableAt)
    (fun ψ ↦ (hd ψ).deriv) τ 0
  have h0 : t 0 i - coupledTimelike s r rEff 0 i = 0 := by simp [ht₀]
  exact sub_eq_zero.1 (hconst.trans h0)

section CompleteSpace

variable [CompleteSpace E]

/-- **Integral antiderivative formula for timelike coordinates.** Over any complete real normed
space `E`, every solution satisfies `t ψ i = t 0 i + ∫ τ in 0..ψ, ∑ j, x τ j`. -/
theorem IsCoupledHyperbolic.timelike_eq_integral_spacelike {s r : ℕ}
    {t : ℝ → Fin s → E} {x : ℝ → Fin r → E} (h : IsCoupledHyperbolic s r t x)
    (i : Fin s) (ψ : ℝ) :
    t ψ i = t 0 i + ∫ τ in (0 : ℝ)..ψ, ∑ j : Fin r, x τ j := by
  have hx : ∀ j : Fin r, Continuous (fun τ ↦ x τ j) :=
    fun j ↦ continuous_iff_continuousAt.2 fun τ ↦ (h.2 τ j).continuousAt
  have hcont : Continuous (fun τ ↦ ∑ j : Fin r, x τ j) := by fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ h.1 τ i) (hcont.intervalIntegrable 0 ψ)
  exact eq_add_of_sub_eq' hint.symm

end CompleteSpace

end CanonicalCoupled

/-! ### 4. Orthogonality and Quadratic Conservation Over Normed Commutative Algebras -/

section QuadraticConservation

/-- Algebraic double-sum cancellation: `-(∑ i, t i * ∑ j, x j) + ∑ j, x j * ∑ i, t i = 0`. -/
theorem double_sum_cancel {A : Type*} [CommRing A] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (t : ι → A) (x : κ → A) :
    -(∑ i : ι, t i * ∑ j : κ, x j) + ∑ j : κ, x j * ∑ i : ι, t i = 0 := by
  rw [← Finset.sum_mul, ← Finset.sum_mul, mul_comm, neg_add_cancel]

/-- **Lorentzian velocity-state orthogonality.** Along any solution `(t, x)` of
`ODE.IsCoupledHyperbolic s r` in a real normed commutative algebra `A`, the Lorentzian inner
product of `(t ψ, x ψ)` with `(t' ψ, x' ψ)` vanishes identically at every `ψ`. -/
theorem IsCoupledHyperbolic.orthogonality {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    {s r : ℕ} {t : ℝ → Fin s → A} {x : ℝ → Fin r → A}
    (h : IsCoupledHyperbolic s r t x) (ψ : ℝ) :
    -(∑ i : Fin s, t ψ i * deriv (fun τ ↦ t τ i) ψ) +
      ∑ j : Fin r, x ψ j * deriv (fun τ ↦ x τ j) ψ = 0 := by
  have ht : ∀ i : Fin s, deriv (fun τ ↦ t τ i) ψ = ∑ j : Fin r, x ψ j := fun i ↦ (h.1 ψ i).deriv
  have hx : ∀ j : Fin r, deriv (fun τ ↦ x τ j) ψ = ∑ i : Fin s, t ψ i := fun j ↦ (h.2 ψ j).deriv
  simp only [ht, hx]
  exact double_sum_cancel (t ψ) (x ψ)

/-- Zero derivative of `-(∑ i, t τ i ^ 2) + ∑ j, x τ j ^ 2` along `ODE.IsCoupledHyperbolic`. -/
theorem IsCoupledHyperbolic.hasDerivAt_quad {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    {s r : ℕ} {t : ℝ → Fin s → A} {x : ℝ → Fin r → A}
    (h : IsCoupledHyperbolic s r t x) (ψ : ℝ) :
    HasDerivAt (fun τ ↦ -(∑ i : Fin s, t τ i ^ 2) + ∑ j : Fin r, x τ j ^ 2) 0 ψ := by
  have hd_t : HasDerivAt (fun τ ↦ ∑ i : Fin s, t τ i ^ 2)
      (∑ i : Fin s, (2 : A) * t ψ i * ∑ j : Fin r, x ψ j) ψ :=
    HasDerivAt.fun_sum fun i _ ↦ by
      simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using (h.1 ψ i).fun_pow 2
  have hd_x : HasDerivAt (fun τ ↦ ∑ j : Fin r, x τ j ^ 2)
      (∑ j : Fin r, (2 : A) * x ψ j * ∑ i : Fin s, t ψ i) ψ :=
    HasDerivAt.fun_sum fun j _ ↦ by
      simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using (h.2 ψ j).fun_pow 2
  refine (hd_t.neg.add hd_x).congr_deriv ?_
  calc -(∑ i : Fin s, (2 : A) * t ψ i * ∑ j : Fin r, x ψ j) +
        ∑ j : Fin r, (2 : A) * x ψ j * ∑ i : Fin s, t ψ i
      = (2 : A) * (-(∑ i : Fin s, t ψ i * ∑ j : Fin r, x ψ j) +
          ∑ j : Fin r, x ψ j * ∑ i : Fin s, t ψ i) := by
        simp only [mul_assoc, ← Finset.mul_sum]; ring
    _ = 0 := by rw [double_sum_cancel, mul_zero]

/-- **Quadratic invariant conservation.** Along any solution `(t, x)` of
`ODE.IsCoupledHyperbolic s r` in a real normed commutative algebra `A`, the indefinite quadratic
form `-(∑ i, t ψ i ^ 2) + ∑ j, x ψ j ^ 2` equals its value at `ψ = 0`. -/
theorem IsCoupledHyperbolic.quad_const {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    {s r : ℕ} {t : ℝ → Fin s → A} {x : ℝ → Fin r → A}
    (h : IsCoupledHyperbolic s r t x) (ψ : ℝ) :
    -(∑ i : Fin s, t ψ i ^ 2) + ∑ j : Fin r, x ψ j ^ 2 =
      -(∑ i : Fin s, t 0 i ^ 2) + ∑ j : Fin r, x 0 j ^ 2 :=
  is_const_of_deriv_eq_zero (fun τ ↦ (h.hasDerivAt_quad τ).differentiableAt)
    (fun τ ↦ (h.hasDerivAt_quad τ).deriv) ψ 0

/-- **Explicit quadratic invariant of the canonical coupled hyperbolic solution.** For all
`s, r : ℕ` and `rEff` in a commutative `ℝ`-algebra `A`,
`-(∑ i, coupledTimelike s r rEff ψ i ^ 2) + ∑ j, coupledSpacelike s r rEff ψ j ^ 2` equals
`(r : A) * rEff ^ 2`. -/
theorem quad_coupled_eq {A : Type*} [CommRing A] [Algebra ℝ A]
    (s r : ℕ) (rEff : A) (ψ : ℝ) :
    -(∑ i : Fin s, coupledTimelike s r rEff ψ i ^ 2) +
      ∑ j : Fin r, coupledSpacelike s r rEff ψ j ^ 2 = (r : A) * rEff ^ 2 := by
  have hsmul_sq : ∀ c : ℝ, (c • rEff) ^ 2 = (c ^ 2) • (rEff ^ 2) := fun c ↦ by
    rw [Algebra.smul_def, mul_pow, ← map_pow, ← Algebra.smul_def]
  simp only [coupledTimelike_apply, coupledSpacelike_apply, hsmul_sq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  by_cases hs : s = 0
  · subst hs; simp [Real.cosh_zero, Nat.cast_smul_eq_nsmul]
  · have hs_pos : (0 : ℝ) < s := Nat.cast_pos.2 (Nat.pos_of_ne_zero hs)
    rw [smul_smul, smul_smul, ← neg_smul, ← add_smul]
    have hcoeff : -((s : ℝ) * (Real.sqrt ((r : ℝ) / (s : ℝ)) *
        Real.sinh (Real.sqrt ((s : ℝ) * (r : ℝ)) * ψ)) ^ 2) +
        (r : ℝ) * Real.cosh (Real.sqrt ((s : ℝ) * (r : ℝ)) * ψ) ^ 2 = (r : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_assoc,
        mul_div_cancel₀ _ hs_pos.ne', ← mul_neg, ← mul_add, add_comm, ← sub_eq_add_neg,
        Real.cosh_sq_sub_sinh_sq, mul_one]
    rw [hcoeff, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

end QuadraticConservation

/-! ### 5. Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Active witness for `ODE.IsSecondOrderHyperbolic`: `(Real.sinh, Real.cosh)` solves `u'' = u`. -/
theorem isSecondOrderHyperbolic_sinh_cosh : IsSecondOrderHyperbolic 1 Real.sinh Real.cosh :=
  ⟨Real.hasDerivAt_sinh, fun ψ ↦ by simpa only [one_pow, one_smul] using Real.hasDerivAt_cosh ψ⟩

/-- Negative witness: any nonzero constant `(c, 0)` fails `u'' = ω² u` when `ω ≠ 0`. -/
theorem not_isSecondOrderHyperbolic_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ω : ℝ} (hω : ω ≠ 0) {c : E} (hc : c ≠ 0) :
    ¬ IsSecondOrderHyperbolic ω (fun _ ↦ c) (fun _ ↦ 0) := by
  intro h
  have hzero : (ω ^ 2) • c = 0 := (h.2 0).unique (hasDerivAt_const 0 (0 : E))
  exact hc ((smul_eq_zero.1 hzero).resolve_left (pow_ne_zero 2 hω))

/-- Negative witness: `(0, c)` fails `ODE.IsCoupledHyperbolic s r` when `1 ≤ s`, `1 ≤ r`, `c ≠ 0`.
-/
theorem not_isCoupledHyperbolic_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s r : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) {c : E} (hc : c ≠ 0) :
    ¬ IsCoupledHyperbolic s r (fun _ _ ↦ 0) (fun _ _ ↦ c) := by
  intro h
  have hd : ∑ _j : Fin r, c = 0 := (h.1 0 ⟨0, hs⟩).unique (hasDerivAt_const 0 (0 : E))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ] at hd
  exact hc ((smul_eq_zero.1 hd).resolve_left (Nat.cast_ne_zero.2 (by omega)))

/-- Combined `[Nontrivial]` non-vacuity and non-tautology witness theorem on `ℝ` and `ℂ`,
exhibiting active `ODE.IsSecondOrderHyperbolic 1` and `ODE.IsCoupledHyperbolic 1 1` solutions
(with explicit `sinh`/`cosh` formulas and invariants `+1` on `ℝ` and `-1` on `ℂ`) alongside
negative separation witnesses. -/
theorem exists_hyperbolicCoupled_witnesses :
    (∃ u u' : ℝ → ℝ, IsSecondOrderHyperbolic 1 u u' ∧ u 0 = 0 ∧ u' 0 = 1) ∧
    (∃ u u' : ℝ → ℝ, ¬ IsSecondOrderHyperbolic 1 u u') ∧
    (∃ t x : ℝ → Fin 1 → ℝ, IsCoupledHyperbolic 1 1 t x ∧
      (∀ ψ, t ψ 0 = Real.sinh ψ ∧ x ψ 0 = Real.cosh ψ ∧ -(t ψ 0 ^ 2) + x ψ 0 ^ 2 = 1) ∧
      x 1 0 ≠ x 0 0) ∧
    (∃ t x : ℝ → Fin 1 → ℂ, IsCoupledHyperbolic 1 1 t x ∧
      (∀ ψ, t ψ 0 = Complex.sinh ψ * Complex.I ∧ x ψ 0 = Complex.cosh ψ * Complex.I ∧
        -(t ψ 0 ^ 2) + x ψ 0 ^ 2 = -1)) ∧
    (∃ t x : ℝ → Fin 1 → ℝ, ¬ IsCoupledHyperbolic 1 1 t x) := by
  refine ⟨⟨Real.sinh, Real.cosh, isSecondOrderHyperbolic_sinh_cosh, Real.sinh_zero,
      Real.cosh_zero⟩,
    ⟨fun _ ↦ 1, fun _ ↦ 0, not_isSecondOrderHyperbolic_const one_ne_zero one_ne_zero⟩,
    ⟨coupledTimelike 1 1 (1 : ℝ), coupledSpacelike 1 1 (1 : ℝ),
      isCoupledHyperbolic_coupled 1 1 (1 : ℝ), fun ψ ↦ ?_, ?_⟩,
    ⟨coupledTimelike 1 1 Complex.I, coupledSpacelike 1 1 Complex.I,
      isCoupledHyperbolic_coupled 1 1 Complex.I, fun ψ ↦ ?_⟩,
    ⟨fun _ _ ↦ 0, fun _ _ ↦ 1, not_isCoupledHyperbolic_const le_rfl le_rfl one_ne_zero⟩⟩
  · have hq := quad_coupled_eq 1 1 (1 : ℝ) ψ
    simp only [Fin.sum_univ_one, Nat.cast_one, one_pow, mul_one, coupledTimelike_apply,
      coupledSpacelike_apply, div_self one_ne_zero, Real.sqrt_one, one_mul, smul_eq_mul] at hq ⊢
    exact ⟨trivial, trivial, hq⟩
  · simp only [coupledSpacelike_apply, Nat.cast_one, mul_one, Real.sqrt_one, one_mul,
      Real.cosh_zero, smul_eq_mul]
    exact (Real.one_lt_cosh.2 one_ne_zero).ne'
  · have hq := quad_coupled_eq 1 1 Complex.I ψ
    simp only [Fin.sum_univ_one, Nat.cast_one, one_mul, Complex.I_sq, coupledTimelike_apply,
      coupledSpacelike_apply, div_self one_ne_zero, Real.sqrt_one] at hq ⊢
    exact ⟨by simp, by simp, hq⟩

end Witnesses

end ODE

end
