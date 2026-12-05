/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.Wronskian
public import PaperLib.Analysis.SpecialFunctions.CylindricalBesselSeries.SeriesJacobiAnger
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Bessel Differential Equation, Abel–Lommel Wronskians, Interlacing, and Lommel Orthogonality

This module develops Bessel's ODE, Abel–Lommel Wronskians on canonical `TauCeti.scalarWronskian`,
Liouville–Sturm interlacing, and Lommel orthogonality for `Complex.besselJ` and `Real.besselJ`
under standard Lean axioms:

1. **Bessel ODE and fundamental solutions**: `besselODEOp` and `realBesselODEOp`, proving `J_ν`,
   `J_{-ν}`, the non-integer Weber–Neumann combination `(cos(π ν) J_ν - J_{-ν}) / sin(π ν)`
   (`sin(π ν) ≠ 0`), and linear combinations solve Bessel's ODE on `slitPlane` and `(0, ∞)`.
2. **Abel's identity, Wronskians, and independence**: uses canonical `TauCeti.scalarWronskian` to
   prove `\frac{d}{dx}(x W(f, g)(x)) = 0`, `W(J_ν, J_{-ν})(z) = -2 sin(π ν) / (π z)`, and the
   non-integer Weber–Neumann Wronskian `2 / (π z)`, yielding linear independence.
3. **Liouville normal form and Sturm interlacing**: Liouville normal form for `√x * J_ν(x)`,
   simplicity, exhaustiveness, divergence, and Watson–Sturm interlacing
   `j_{ν, k} < j_{ν + 1, k} < j_{ν, k + 1}` for `ν > -1` (any canonical `sInf` sequence),
   with sharpness at `ν = -1`.
4. **Lommel's integrals and weighted orthogonality**: exact antiderivatives and `[0, R]` integrals
   for `x J_ν(α x) J_ν(β x)` and `x J_ν(α x)^2`, yielding orthogonality on `[0, 1]` (`ν > -1`).
-/

public section

namespace Analysis.CylindricalBesselLommel

open Filter Set Topology
open scoped Real

/-! ### Section 1: Bessel Differential Operator and Fundamental Solutions -/

/-- The second-order complex Bessel differential operator
`L_ν[w](z) = z^2 w''(z) + z w'(z) + (z^2 - ν^2) w(z)`. -/
noncomputable def besselODEOp (ν : ℂ) (w : ℂ → ℂ) (z : ℂ) : ℂ :=
  z ^ 2 * deriv (deriv w) z + z * deriv w z + (z ^ 2 - ν ^ 2) * w z

/-- Defining expansion of the complex Bessel differential operator. -/
@[simp] theorem besselODEOp_def (ν : ℂ) (w : ℂ → ℂ) (z : ℂ) :
    besselODEOp ν w z = z ^ 2 * deriv (deriv w) z + z * deriv w z + (z ^ 2 - ν ^ 2) * w z := by
  delta besselODEOp; rfl

/-- The complex Bessel differential operator annihilates the zero function. -/
theorem besselODEOp_zero (ν z : ℂ) : besselODEOp ν (fun _ ↦ 0) z = 0 := by simp [besselODEOp_def]

/-- Additivity of the complex Bessel differential operator. -/
theorem besselODEOp_add (ν : ℂ) {f g : ℂ → ℂ} {z : ℂ}
    (hf : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w) (hg : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g w)
    (hf' : DifferentiableAt ℂ (deriv f) z) (hg' : DifferentiableAt ℂ (deriv g) z) :
    besselODEOp ν (fun w ↦ f w + g w) z = besselODEOp ν f z + besselODEOp ν g z := by
  have hd1 : deriv (fun w ↦ f w + g w) z = deriv f z + deriv g z :=
    (hf.self_of_nhds.hasDerivAt.add hg.self_of_nhds.hasDerivAt).deriv
  have hd2 : deriv (deriv fun w ↦ f w + g w) z = deriv (deriv f) z + deriv (deriv g) z := by
    rw [(by filter_upwards [hf, hg] with w hfw hgw using deriv_add hfw hgw :
      deriv (fun w ↦ f w + g w) =ᶠ[𝓝 z] fun w ↦ deriv f w + deriv g w).deriv_eq]
    exact (hf'.hasDerivAt.add hg'.hasDerivAt).deriv
  rw [besselODEOp_def, besselODEOp_def, besselODEOp_def, hd1, hd2]; ring

/-- Scalar homogeneity of the complex Bessel differential operator. -/
theorem besselODEOp_smul (ν c : ℂ) (w : ℂ → ℂ) (z : ℂ) :
    besselODEOp ν (fun u ↦ c * w u) z = c * besselODEOp ν w z := by
  simp only [besselODEOp_def, show deriv (fun u ↦ c * w u) = fun u ↦ c * deriv w u from
    funext fun _ ↦ deriv_const_mul_field c, deriv_const_mul_field]; ring

/-- The second-order real Bessel differential operator
`L_ν[w](x) = x^2 w''(x) + x w'(x) + (x^2 - ν^2) w(x)`. -/
noncomputable def realBesselODEOp (ν : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  x ^ 2 * deriv (deriv w) x + x * deriv w x + (x ^ 2 - ν ^ 2) * w x

/-- Defining expansion of the real Bessel differential operator. -/
@[simp] theorem realBesselODEOp_def (ν : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    realBesselODEOp ν w x = x ^ 2 * deriv (deriv w) x + x * deriv w x + (x ^ 2 - ν ^ 2) * w x := by
  delta realBesselODEOp; rfl

/-- The real Bessel differential operator annihilates the zero function. -/
theorem realBesselODEOp_zero (ν x : ℝ) : realBesselODEOp ν (fun _ ↦ 0) x = 0 := by
  simp [realBesselODEOp_def]

/-- Additivity of the real Bessel differential operator. -/
theorem realBesselODEOp_add (ν : ℝ) {f g : ℝ → ℝ} {x : ℝ}
    (hf : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ f t) (hg : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ g t)
    (hf' : DifferentiableAt ℝ (deriv f) x) (hg' : DifferentiableAt ℝ (deriv g) x) :
    realBesselODEOp ν (fun t ↦ f t + g t) x = realBesselODEOp ν f x + realBesselODEOp ν g x := by
  have hd1 : deriv (fun t ↦ f t + g t) x = deriv f x + deriv g x :=
    (hf.self_of_nhds.hasDerivAt.add hg.self_of_nhds.hasDerivAt).deriv
  have hd2 : deriv (deriv fun t ↦ f t + g t) x = deriv (deriv f) x + deriv (deriv g) x := by
    rw [(by filter_upwards [hf, hg] with t hft hgt using deriv_add hft hgt :
      deriv (fun t ↦ f t + g t) =ᶠ[𝓝 x] fun t ↦ deriv f t + deriv g t).deriv_eq]
    exact (hf'.hasDerivAt.add hg'.hasDerivAt).deriv
  rw [realBesselODEOp_def, realBesselODEOp_def, realBesselODEOp_def, hd1, hd2]; ring

/-- Scalar homogeneity of the real Bessel differential operator. -/
theorem realBesselODEOp_smul (ν c : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    realBesselODEOp ν (fun t ↦ c * w t) x = c * realBesselODEOp ν w x := by
  simp only [realBesselODEOp_def, show deriv (fun t ↦ c * w t) = fun t ↦ c * deriv w t from
    funext fun _ ↦ deriv_const_mul_field c, deriv_const_mul_field]; ring

private lemma hasDerivAt_complex_besselJ (ν : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (Complex.besselJ ν) (ν / z * Complex.besselJ ν z - Complex.besselJ (ν + 1) z) z :=
  hasDerivAt_besselJSeries ν hz

private lemma hasDerivAt_complex_besselJ_div (ν : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (Complex.besselJ ν)
      ((Complex.besselJ (ν - 1) z - Complex.besselJ (ν + 1) z) / 2) z :=
  hasDerivAt_besselJSeries_div ν hz

private lemma diffAt_deriv_complex_besselJ (ν : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (deriv (Complex.besselJ ν)) z :=
  (((hasDerivAt_complex_besselJ (ν - 1) hz).differentiableAt.sub
    (hasDerivAt_complex_besselJ (ν + 1) hz).differentiableAt).div_const 2).congr_of_eventuallyEq
    (by filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw using
      (hasDerivAt_complex_besselJ_div ν hw).deriv)

private lemma diffAt_deriv_real_besselJ (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (deriv (Real.besselJ ν)) x :=
  (((hasDerivAt_realBesselJ (ν - 1) hx).differentiableAt.sub
    (hasDerivAt_realBesselJ (ν + 1) hx).differentiableAt).div_const 2).congr_of_eventuallyEq
    (by filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht using
      (hasDerivAt_realBesselJ_div ν ht).deriv)

/-- The complex Bessel function `J_ν` solves Bessel's second-order ODE on `Complex.slitPlane`. -/
theorem besselODEOp_besselJ (ν : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    besselODEOp ν (Complex.besselJ ν) z = 0 := by
  have hev : deriv (Complex.besselJ ν) =ᶠ[𝓝 z]
      fun w ↦ (Complex.besselJ (ν - 1) w - Complex.besselJ (ν + 1) w) / 2 := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw using
      (hasDerivAt_complex_besselJ_div ν hw).deriv
  have hd2 := (((hasDerivAt_complex_besselJ_div (ν - 1) hz).sub
    (hasDerivAt_complex_besselJ_div (ν + 1) hz)).div_const 2).congr_of_eventuallyEq hev
  have h0 := Complex.two_mul_self_mul_besselJ ν z
  have hm := Complex.two_mul_self_mul_besselJ (ν - 1) z
  have hp := Complex.two_mul_self_mul_besselJ (ν + 1) z
  rw [besselODEOp_def, hd2.deriv, (hasDerivAt_complex_besselJ_div ν hz).deriv]
  rw [show ν - 1 + 1 = ν by ring] at hm ⊢; rw [show ν + 1 - 1 = ν by ring] at hp ⊢
  linear_combination -z / 4 * hm - z / 4 * hp - ν / 2 * h0

/-- `J_{-ν}` solves Bessel's ODE of order `ν` on `Complex.slitPlane`. -/
theorem besselODEOp_besselJ_neg (ν : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    besselODEOp ν (Complex.besselJ (-ν)) z = 0 := by
  simpa [besselODEOp_def, neg_sq] using besselODEOp_besselJ (-ν) hz

/-- The real Bessel function `J_ν` solves the real Bessel ODE on `(0, ∞)`. -/
theorem realBesselODEOp_besselJ (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    realBesselODEOp ν (Real.besselJ ν) x = 0 := by
  have hev : deriv (Real.besselJ ν) =ᶠ[𝓝 x]
      fun t ↦ (Real.besselJ (ν - 1) t - Real.besselJ (ν + 1) t) / 2 := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht using (hasDerivAt_realBesselJ_div ν ht).deriv
  have hd2 := (((hasDerivAt_realBesselJ_div (ν - 1) hx).sub
    (hasDerivAt_realBesselJ_div (ν + 1) hx)).div_const 2).congr_of_eventuallyEq hev
  have h0 := realBesselJ_two_mul_self ν x
  have hm := realBesselJ_two_mul_self (ν - 1) x
  have hp := realBesselJ_two_mul_self (ν + 1) x
  rw [realBesselODEOp_def, hd2.deriv, (hasDerivAt_realBesselJ_div ν hx).deriv]
  rw [show ν - 1 + 1 = ν by ring] at hm ⊢; rw [show ν + 1 - 1 = ν by ring] at hp ⊢
  linear_combination -x / 4 * hm - x / 4 * hp - ν / 2 * h0

/-- `Real.besselJ (-ν)` solves the real Bessel ODE of order `ν` on `(0, ∞)`. -/
theorem realBesselODEOp_besselJ_neg (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    realBesselODEOp ν (Real.besselJ (-ν)) x = 0 := by
  simpa [realBesselODEOp_def, neg_sq] using realBesselODEOp_besselJ (-ν) hx

private lemma besselODEOp_linComb_J (ν a b : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    besselODEOp ν (fun w ↦ a * Complex.besselJ ν w + b * Complex.besselJ (-ν) w) z = 0 := by
  have hd (μ c : ℂ) : (∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (fun u ↦ c * Complex.besselJ μ u) w) ∧
      DifferentiableAt ℂ (deriv fun u ↦ c * Complex.besselJ μ u) z :=
    ⟨by filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw using
          (hasDerivAt_complex_besselJ μ hw).differentiableAt.const_mul c,
     by rw [show deriv (fun u ↦ c * Complex.besselJ μ u) = fun u ↦ c * deriv (Complex.besselJ μ) u
          from funext fun _ ↦ deriv_const_mul_field c]
        exact (diffAt_deriv_complex_besselJ μ hz).const_mul c⟩
  rw [besselODEOp_add ν (hd ν a).1 (hd (-ν) b).1 (hd ν a).2 (hd (-ν) b).2,
    besselODEOp_smul, besselODEOp_smul, besselODEOp_besselJ ν hz, besselODEOp_besselJ_neg ν hz]
  ring

private lemma realBesselODEOp_linComb_J (ν a b : ℝ) {x : ℝ} (hx : 0 < x) :
    realBesselODEOp ν (fun t ↦ a * Real.besselJ ν t + b * Real.besselJ (-ν) t) x = 0 := by
  have hd (μ c : ℝ) : (∀ᶠ t in 𝓝 x, DifferentiableAt ℝ (fun u ↦ c * Real.besselJ μ u) t) ∧
      DifferentiableAt ℝ (deriv fun u ↦ c * Real.besselJ μ u) x :=
    ⟨by filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht using
          (hasDerivAt_realBesselJ μ ht).differentiableAt.const_mul c,
     by rw [show deriv (fun u ↦ c * Real.besselJ μ u) = fun u ↦ c * deriv (Real.besselJ μ) u
          from funext fun _ ↦ deriv_const_mul_field c]
        exact (diffAt_deriv_real_besselJ μ hx).const_mul c⟩
  rw [realBesselODEOp_add ν (hd ν a).1 (hd (-ν) b).1 (hd ν a).2 (hd (-ν) b).2,
    realBesselODEOp_smul, realBesselODEOp_smul,
    realBesselODEOp_besselJ ν hx, realBesselODEOp_besselJ_neg ν hx]
  ring

/-- Complex linear combinations `c₁ J_ν + c₂ J_{-ν}` (for all `ν`) and `c₁ J_ν + c₂ Y_ν`
(via Weber's formula for `sin(π ν) ≠ 0`) solve Bessel's ODE on `Complex.slitPlane`. -/
theorem besselODEOp_linearComb (ν c₁ c₂ : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    besselODEOp ν (fun w ↦ c₁ * Complex.besselJ ν w + c₂ * Complex.besselJ (-ν) w) z = 0 ∧
    (Complex.sin (Real.pi * ν) ≠ 0 →
      besselODEOp ν (fun w ↦ c₁ * Complex.besselJ ν w +
        c₂ * ((Complex.cos (Real.pi * ν) * Complex.besselJ ν w -
          Complex.besselJ (-ν) w) / Complex.sin (Real.pi * ν))) z = 0) := by
  refine ⟨besselODEOp_linComb_J ν c₁ c₂ hz, fun hsin ↦ ?_⟩
  have hmul : Complex.sin (Real.pi * ν) *
      besselODEOp ν (fun w ↦ c₁ * Complex.besselJ ν w +
        c₂ * ((Complex.cos (Real.pi * ν) * Complex.besselJ ν w -
          Complex.besselJ (-ν) w) / Complex.sin (Real.pi * ν))) z = 0 := by
    rw [← besselODEOp_smul, show (fun w ↦ Complex.sin (Real.pi * ν) *
        (c₁ * Complex.besselJ ν w +
          c₂ * ((Complex.cos (Real.pi * ν) * Complex.besselJ ν w -
            Complex.besselJ (-ν) w) / Complex.sin (Real.pi * ν)))) =
      fun w ↦ (Complex.sin (Real.pi * ν) * c₁ + c₂ * Complex.cos (Real.pi * ν)) *
        Complex.besselJ ν w + (-c₂) * Complex.besselJ (-ν) w by
      ext w; field_simp [hsin]; ring]
    exact besselODEOp_linComb_J ν _ _ hz
  exact (mul_eq_zero.mp hmul).resolve_left hsin

/-- For non-integer order (`sin(π ν) ≠ 0`), Weber's Neumann function solves Bessel's ODE on
`Complex.slitPlane`. -/
theorem besselODEOp_weberNonInt {ν : ℂ} (hsin : Complex.sin (Real.pi * ν) ≠ 0)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    besselODEOp ν (fun w ↦
      (Complex.cos (Real.pi * ν) * Complex.besselJ ν w - Complex.besselJ (-ν) w) /
        Complex.sin (Real.pi * ν)) z = 0 := by
  have h := (besselODEOp_linearComb ν 0 1 hz).2 hsin
  simpa only [zero_mul, zero_add, one_mul] using h

/-- Real linear combinations `c₁ J_ν + c₂ J_{-ν}` (for all `ν`) and `c₁ J_ν + c₂ Y_ν`
(via Weber's formula for `sin(π ν) ≠ 0`) solve the real Bessel ODE on `(0, ∞)`. -/
theorem realBesselODEOp_linearComb (ν c₁ c₂ : ℝ) {x : ℝ} (hx : 0 < x) :
    realBesselODEOp ν (fun t ↦ c₁ * Real.besselJ ν t + c₂ * Real.besselJ (-ν) t) x = 0 ∧
    (Real.sin (Real.pi * ν) ≠ 0 →
      realBesselODEOp ν (fun t ↦ c₁ * Real.besselJ ν t +
        c₂ * ((Real.cos (Real.pi * ν) * Real.besselJ ν t -
          Real.besselJ (-ν) t) / Real.sin (Real.pi * ν))) x = 0) := by
  refine ⟨realBesselODEOp_linComb_J ν c₁ c₂ hx, fun hsin ↦ ?_⟩
  have hmul : Real.sin (Real.pi * ν) *
      realBesselODEOp ν (fun t ↦ c₁ * Real.besselJ ν t +
        c₂ * ((Real.cos (Real.pi * ν) * Real.besselJ ν t -
          Real.besselJ (-ν) t) / Real.sin (Real.pi * ν))) x = 0 := by
    rw [← realBesselODEOp_smul, show (fun t ↦ Real.sin (Real.pi * ν) *
        (c₁ * Real.besselJ ν t +
          c₂ * ((Real.cos (Real.pi * ν) * Real.besselJ ν t -
            Real.besselJ (-ν) t) / Real.sin (Real.pi * ν)))) =
      fun t ↦ (Real.sin (Real.pi * ν) * c₁ + c₂ * Real.cos (Real.pi * ν)) *
        Real.besselJ ν t + (-c₂) * Real.besselJ (-ν) t by
      ext t; field_simp [hsin]; ring]
    exact realBesselODEOp_linComb_J ν _ _ hx
  exact (mul_eq_zero.mp hmul).resolve_left hsin

/-- For non-integer order (`sin(π ν) ≠ 0`), Weber's real Neumann function solves the real Bessel
ODE on `(0, ∞)`. -/
theorem realBesselODEOp_weberNonInt {ν : ℝ} (hsin : Real.sin (Real.pi * ν) ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    realBesselODEOp ν (fun t ↦
      (Real.cos (Real.pi * ν) * Real.besselJ ν t - Real.besselJ (-ν) t) /
        Real.sin (Real.pi * ν)) x = 0 := by
  have h := (realBesselODEOp_linearComb ν 0 1 hx).2 hsin
  simpa only [zero_mul, zero_add, one_mul] using h

/-- Headline Bessel ODE theorem: `J_ν`, `J_{-ν}`, non-integer Weber–Neumann combinations
`(cos(π ν) J_ν - J_{-ν}) / sin(π ν)` (`sin(π ν) ≠ 0`), and all their linear combinations
satisfy Bessel's ODE. -/
theorem besselJ_neumann_secondOrderODE (ν : ℂ) (μ : ℝ) :
    (∀ z ∈ Complex.slitPlane,
      besselODEOp ν (Complex.besselJ ν) z = 0 ∧ besselODEOp ν (Complex.besselJ (-ν)) z = 0 ∧
      (Complex.sin (Real.pi * ν) ≠ 0 →
        besselODEOp ν (fun w ↦
          (Complex.cos (Real.pi * ν) * Complex.besselJ ν w - Complex.besselJ (-ν) w) /
            Complex.sin (Real.pi * ν)) z = 0) ∧
      ∀ c₁ c₂ : ℂ,
        besselODEOp ν (fun w ↦ c₁ * Complex.besselJ ν w + c₂ * Complex.besselJ (-ν) w) z = 0 ∧
        (Complex.sin (Real.pi * ν) ≠ 0 →
          besselODEOp ν (fun w ↦ c₁ * Complex.besselJ ν w +
            c₂ * ((Complex.cos (Real.pi * ν) * Complex.besselJ ν w -
              Complex.besselJ (-ν) w) / Complex.sin (Real.pi * ν))) z = 0)) ∧
    (∀ x : ℝ, 0 < x →
      realBesselODEOp μ (Real.besselJ μ) x = 0 ∧ realBesselODEOp μ (Real.besselJ (-μ)) x = 0 ∧
      (Real.sin (Real.pi * μ) ≠ 0 →
        realBesselODEOp μ (fun t ↦
          (Real.cos (Real.pi * μ) * Real.besselJ μ t - Real.besselJ (-μ) t) /
            Real.sin (Real.pi * μ)) x = 0) ∧
      ∀ c₁ c₂ : ℝ,
        realBesselODEOp μ (fun t ↦ c₁ * Real.besselJ μ t + c₂ * Real.besselJ (-μ) t) x = 0 ∧
        (Real.sin (Real.pi * μ) ≠ 0 →
          realBesselODEOp μ (fun t ↦ c₁ * Real.besselJ μ t +
            c₂ * ((Real.cos (Real.pi * μ) * Real.besselJ μ t -
              Real.besselJ (-μ) t) / Real.sin (Real.pi * μ))) x = 0)) :=
  ⟨fun _ hz ↦ ⟨besselODEOp_besselJ ν hz, besselODEOp_besselJ_neg ν hz,
      fun hsin ↦ besselODEOp_weberNonInt hsin hz, fun c₁ c₂ ↦ besselODEOp_linearComb ν c₁ c₂ hz⟩,
   fun _ hx ↦ ⟨realBesselODEOp_besselJ μ hx, realBesselODEOp_besselJ_neg μ hx,
      fun hsin ↦ realBesselODEOp_weberNonInt hsin hx,
      fun c₁ c₂ ↦ realBesselODEOp_linearComb μ c₁ c₂ hx⟩⟩

/-! ### Section 2: Abel's Identity and Exact `TauCeti.scalarWronskian` Formulas -/

/-- Abel's identity for the real Bessel ODE on `(0, ∞)` using `TauCeti.scalarWronskian`. -/
theorem abel_identity_realBesselODE (ν : ℝ) {f g : ℝ → ℝ}
    (hf : ∀ x > 0, DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x)
    (hg : ∀ x > 0, DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ (deriv g) x)
    (hODEf : ∀ x > 0, realBesselODEOp ν f x = 0) (hODEg : ∀ x > 0, realBesselODEOp ν g x = 0) :
    (∀ x > 0, deriv (fun t ↦ t * TauCeti.scalarWronskian f (deriv f) g (deriv g) t) x = 0) ∧
    (∀ x > 0, ∀ y > 0,
      x * TauCeti.scalarWronskian f (deriv f) g (deriv g) x =
        y * TauCeti.scalarWronskian f (deriv f) g (deriv g) y) := by
  have hderiv : ∀ x > 0,
      HasDerivAt (fun t ↦ t * TauCeti.scalarWronskian f (deriv f) g (deriv g) t) 0 x :=
    fun x hx ↦ by
      have hW : HasDerivAt (TauCeti.scalarWronskian f (deriv f) g (deriv g))
          (f x * deriv (deriv g) x - deriv (deriv f) x * g x) x := by
        rw [show TauCeti.scalarWronskian f (deriv f) g (deriv g) =
            fun t ↦ f t * deriv g t - deriv f t * g t from
          funext (TauCeti.scalarWronskian_deriv_apply f g)]
        convert ((hf x hx).1.hasDerivAt.mul (hg x hx).2.hasDerivAt).sub
          ((hf x hx).2.hasDerivAt.mul (hg x hx).1.hasDerivAt) using 1; ring
      refine ((hasDerivAt_id' x).mul hW).congr_deriv ?_
      have hof := hODEf x hx; have hog := hODEg x hx; simp only [realBesselODEOp_def] at hof hog
      apply mul_left_cancel₀ hx.ne'; simp only [TauCeti.scalarWronskian_deriv_apply]
      linear_combination f x * hog - g x * hof
  exact ⟨fun x hx ↦ (hderiv x hx).deriv, fun x hx y hy ↦ isOpen_Ioi.is_const_of_deriv_eq_zero
    isPreconnected_Ioi (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hderiv t ht).deriv) hx hy⟩

private lemma abel_const_complex_besselJ_neg (ν : ℂ) {z w : ℂ}
    (hz : z ∈ Complex.slitPlane) (hw : w ∈ Complex.slitPlane) :
    z * TauCeti.scalarWronskian (Complex.besselJ ν) (deriv (Complex.besselJ ν))
        (Complex.besselJ (-ν)) (deriv (Complex.besselJ (-ν))) z =
      w * TauCeti.scalarWronskian (Complex.besselJ ν) (deriv (Complex.besselJ ν))
        (Complex.besselJ (-ν)) (deriv (Complex.besselJ (-ν))) w := by
  have hderiv : ∀ u ∈ Complex.slitPlane, HasDerivAt
      (fun t ↦ t * TauCeti.scalarWronskian (Complex.besselJ ν) (deriv (Complex.besselJ ν))
        (Complex.besselJ (-ν)) (deriv (Complex.besselJ (-ν))) t) 0 u := by
    intro u hu
    have hW : HasDerivAt
        (TauCeti.scalarWronskian (Complex.besselJ ν) (deriv (Complex.besselJ ν))
          (Complex.besselJ (-ν)) (deriv (Complex.besselJ (-ν))))
        (Complex.besselJ ν u * deriv (deriv (Complex.besselJ (-ν))) u -
          deriv (deriv (Complex.besselJ ν)) u * Complex.besselJ (-ν) u) u := by
      rw [show TauCeti.scalarWronskian (Complex.besselJ ν) (deriv (Complex.besselJ ν))
          (Complex.besselJ (-ν)) (deriv (Complex.besselJ (-ν))) = fun t ↦
          Complex.besselJ ν t * deriv (Complex.besselJ (-ν)) t -
          deriv (Complex.besselJ ν) t * Complex.besselJ (-ν) t from
        funext (TauCeti.scalarWronskian_deriv_apply _ _)]
      convert ((hasDerivAt_complex_besselJ ν hu).differentiableAt.hasDerivAt.mul
        (diffAt_deriv_complex_besselJ (-ν) hu).hasDerivAt).sub
        ((diffAt_deriv_complex_besselJ ν hu).hasDerivAt.mul
        (hasDerivAt_complex_besselJ (-ν) hu).differentiableAt.hasDerivAt) using 1; ring
    refine ((hasDerivAt_id' u).mul hW).congr_deriv ?_
    have hof := besselODEOp_besselJ ν hu; have hog := besselODEOp_besselJ_neg ν hu
    simp only [besselODEOp_def] at hof hog
    apply mul_left_cancel₀ (Complex.slitPlane_ne_zero hu)
    simp only [TauCeti.scalarWronskian_deriv_apply]
    linear_combination Complex.besselJ ν u * hog - Complex.besselJ (-ν) u * hof
  have hpre : IsPreconnected Complex.slitPlane := by
    rw [show Complex.slitPlane = ({z : ℂ | 0 < z.re} ∪ {z : ℂ | 0 < z.im}) ∪ {z : ℂ | z.im < 0}
      by ext u; simp only [Complex.mem_slitPlane_iff, mem_union, mem_ofPred_eq, ne_iff_lt_or_gt]
         tauto]
    exact ((convex_halfSpace_re_gt 0).isPreconnected.union' ⟨1 + Complex.I, by simp, by simp⟩
      (convex_halfSpace_im_gt 0).isPreconnected).union'
      ⟨1 - Complex.I, Or.inl (by simp), by simp⟩ (convex_halfSpace_im_lt 0).isPreconnected
  exact Complex.isOpen_slitPlane.is_const_of_deriv_eq_zero hpre
    (fun u hu ↦ (hderiv u hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hderiv u hu).deriv) hz hw

/-- Exact Abel–Lommel Wronskian `W(J_ν, J_{-ν})(z) = -2 sin(π ν) / (π z)` on
`Complex.slitPlane`. -/
theorem scalarWronskian_besselJ_neg (ν : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    TauCeti.scalarWronskian (Complex.besselJ ν) (deriv (Complex.besselJ ν))
      (Complex.besselJ (-ν)) (deriv (Complex.besselJ (-ν))) z =
      -2 * Complex.sin (Real.pi * ν) / (Real.pi * z) := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  by_cases hν0 : ν = 0
  · subst hν0; simp; ring
  have hlim : Tendsto (fun t : ℝ ↦ (t : ℂ) * TauCeti.scalarWronskian
        (Complex.besselJ ν) (deriv (Complex.besselJ ν))
        (Complex.besselJ (-ν)) (deriv (Complex.besselJ (-ν))) t)
      (𝓝[>] 0) (𝓝 (-2 * Complex.sin (Real.pi * ν) / Real.pi)) := by
    let F : ℂ → ℝ → ℂ := fun b t ↦ Complex.regularizedHGFun 0 {b} (-((t : ℂ) / 2) ^ 2)
    have hev : (fun t : ℝ ↦ (t : ℂ) * TauCeti.scalarWronskian (Complex.besselJ ν)
          (deriv (Complex.besselJ ν)) (Complex.besselJ (-ν)) (deriv (Complex.besselJ (-ν))) t)
        =ᶠ[𝓝[>] 0] fun t : ℝ ↦ -2 * ν * F (ν + 1) t * F (-ν + 1) t +
          ((t : ℂ) / 2) ^ 2 * 2 * (F (-ν + 1) t * F (ν + 1 + 1) t -
            F (ν + 1) t * F (-ν + 1 + 1) t) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_mem := Complex.ofReal_mem_slitPlane.mpr ht
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have ht2 : (t : ℂ) / 2 ≠ 0 := div_ne_zero ht0 two_ne_zero
      rw [TauCeti.scalarWronskian_deriv_apply, (hasDerivAt_complex_besselJ ν ht_mem).deriv,
        (hasDerivAt_complex_besselJ (-ν) ht_mem).deriv]
      simp only [Complex.besselJ_def]
      have hcp : ((t : ℂ) / 2) ^ ν * ((t : ℂ) / 2) ^ (-ν) = 1 := by
        rw [← Complex.cpow_add _ _ ht2, add_neg_cancel, Complex.cpow_zero]
      have hcp1 : ((t : ℂ) / 2) ^ (ν + 1) * ((t : ℂ) / 2) ^ (-ν) = (t : ℂ) / 2 := by
        rw [← Complex.cpow_add _ _ ht2, show ν + 1 + -ν = 1 by ring, Complex.cpow_one]
      have hcp2 : ((t : ℂ) / 2) ^ ν * ((t : ℂ) / 2) ^ (-ν + 1) = (t : ℂ) / 2 := by
        rw [← Complex.cpow_add _ _ ht2, show ν + (-ν + 1) = 1 by ring, Complex.cpow_one]
      dsimp only [F]
      have hrew : (t : ℂ) * (((t : ℂ) / 2) ^ ν * F (ν + 1) t *
            ((-ν) / (t : ℂ) * (((t : ℂ) / 2) ^ (-ν) * F (-ν + 1) t) -
              ((t : ℂ) / 2) ^ (-ν + 1) * F (-ν + 1 + 1) t) -
          (ν / (t : ℂ) * (((t : ℂ) / 2) ^ ν * F (ν + 1) t) -
              ((t : ℂ) / 2) ^ (ν + 1) * F (ν + 1 + 1) t) *
            (((t : ℂ) / 2) ^ (-ν) * F (-ν + 1) t)) =
        -2 * ν * (((t : ℂ) / 2) ^ ν * ((t : ℂ) / 2) ^ (-ν)) * F (ν + 1) t * F (-ν + 1) t +
          (t : ℂ) * (((t : ℂ) / 2) ^ (ν + 1) * ((t : ℂ) / 2) ^ (-ν)) *
            (F (-ν + 1) t * F (ν + 1 + 1) t) -
          (t : ℂ) * (((t : ℂ) / 2) ^ ν * ((t : ℂ) / 2) ^ (-ν + 1)) *
            (F (ν + 1) t * F (-ν + 1 + 1) t) := by field_simp [ht0]; ring
      rw [hrew, hcp, hcp1, hcp2]; ring
    refine Filter.Tendsto.congr' hev.symm ?_
    have hlimF (b : ℂ) : Tendsto (F b) (𝓝[>] 0) (𝓝 (Complex.Gamma b)⁻¹) := by
      have h0 : F b 0 = (Complex.Gamma b)⁻¹ := by
        simp [F, Complex.regularizedHGFun_zero, Complex.regularizedHGFunCoeff_zero_singleton]
      have hcontF := continuousOn_univ.mp
        (Complex.analyticOnNhd_regularizedHGFun_zero (b := {b})).continuousOn
      rw [← h0]; exact ((hcontF.comp (((Complex.continuous_ofReal.div_const 2).pow 2).neg)).tendsto
        0).mono_left nhdsWithin_le_nhds
    have ht2_lim : Tendsto (fun t : ℝ ↦ ((t : ℂ) / 2) ^ 2 * 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((((Complex.continuous_ofReal.div_const 2).pow 2).mul_const 2).tendsto 0
        ).mono_left nhdsWithin_le_nhds
    have hsum := (((hlimF (ν + 1)).const_mul (-2 * ν)).mul (hlimF (-ν + 1))).add
      (ht2_lim.mul (((hlimF (-ν + 1)).mul (hlimF (ν + 1 + 1))).sub
        ((hlimF (ν + 1)).mul (hlimF (-ν + 1 + 1)))))
    have hval : -2 * ν * (Complex.Gamma (ν + 1))⁻¹ * (Complex.Gamma (-ν + 1))⁻¹ +
        0 * ((Complex.Gamma (-ν + 1))⁻¹ * (Complex.Gamma (ν + 1 + 1))⁻¹ -
          (Complex.Gamma (ν + 1))⁻¹ * (Complex.Gamma (-ν + 1 + 1))⁻¹) =
        -2 * Complex.sin (Real.pi * ν) / Real.pi := by
      rw [zero_mul, add_zero, Complex.Gamma_add_one ν hν0, show -ν + 1 = 1 - ν by ring]
      have hrefl := Complex.Gamma_mul_Gamma_one_sub ν
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      by_cases hsin : Complex.sin (Real.pi * ν) = 0
      · rw [hsin, mul_zero, zero_div]
        rcases mul_eq_zero.mp (by rw [hrefl, hsin, div_zero] :
          Complex.Gamma ν * Complex.Gamma (1 - ν) = 0) with hG | hG <;> simp [hG]
      · have hmul_ne : Complex.Gamma ν * Complex.Gamma (1 - ν) ≠ 0 := by
          rw [hrefl]; exact div_ne_zero hpi hsin
        rw [mul_inv, show -2 * ν * (ν⁻¹ * (Complex.Gamma ν)⁻¹) * (Complex.Gamma (1 - ν))⁻¹ =
          -2 * (Complex.Gamma ν * Complex.Gamma (1 - ν))⁻¹ by
            field_simp [hν0, (mul_ne_zero_iff.mp hmul_ne).1, (mul_ne_zero_iff.mp hmul_ne).2],
          hrefl, inv_div]; ring
    rwa [hval] at hsum
  have hconst_lim : Tendsto (fun t : ℝ ↦ (t : ℂ) * TauCeti.scalarWronskian
        (Complex.besselJ ν) (deriv (Complex.besselJ ν))
        (Complex.besselJ (-ν)) (deriv (Complex.besselJ (-ν))) t)
      (𝓝[>] 0) (𝓝 (z * TauCeti.scalarWronskian (Complex.besselJ ν) (deriv (Complex.besselJ ν))
        (Complex.besselJ (-ν)) (deriv (Complex.besselJ (-ν))) z)) :=
    tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using
      (abel_const_complex_besselJ_neg ν (Complex.ofReal_mem_slitPlane.mpr ht) hz).symm)
  apply mul_left_cancel₀ hz0; rw [tendsto_nhds_unique hconst_lim hlim]; field_simp [hz0]

/-- Exact real Abel–Lommel Wronskian `W(J_ν, J_{-ν})(x) = -2 sin(π ν) / (π x)` on `(0, ∞)`. -/
theorem real_scalarWronskian_besselJ_neg (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    TauCeti.scalarWronskian (Real.besselJ ν) (deriv (Real.besselJ ν))
      (Real.besselJ (-ν)) (deriv (Real.besselJ (-ν))) x =
      -2 * Real.sin (Real.pi * ν) / (Real.pi * x) := by
  have hz := Complex.ofReal_mem_slitPlane.mpr hx
  have hC := scalarWronskian_besselJ_neg (ν : ℂ) hz
  apply Complex.ofReal_injective
  rw [TauCeti.scalarWronskian_deriv_apply, (hasDerivAt_realBesselJ ν hx).deriv,
    (hasDerivAt_realBesselJ (-ν) hx).deriv]
  rw [TauCeti.scalarWronskian_deriv_apply, (hasDerivAt_complex_besselJ (ν : ℂ) hz).deriv,
    (hasDerivAt_complex_besselJ (-(ν : ℂ)) hz).deriv] at hC
  have h1 := ofReal_besselJ_of_nonneg ν hx.le
  have h2 := ofReal_besselJ_of_nonneg (-ν) hx.le
  have h3 := ofReal_besselJ_of_nonneg (ν + 1) hx.le
  have h4 := ofReal_besselJ_of_nonneg (-ν + 1) hx.le
  push_cast at h2 h3 h4 ⊢; rw [h1, h2, h3, h4]; exact hC

private theorem eq_zero_of_wronskian_ne_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f g : 𝕜 → 𝕜} {S : Set 𝕜} {z₀ c₁ c₂ : 𝕜} (hS : S ∈ 𝓝 z₀)
    (hf : DifferentiableAt 𝕜 f z₀) (hg : DifferentiableAt 𝕜 g z₀)
    (hW : TauCeti.scalarWronskian f (deriv f) g (deriv g) z₀ ≠ 0)
    (hlin : ∀ z ∈ S, c₁ * f z + c₂ * g z = 0) : c₁ = 0 ∧ c₂ = 0 := by
  rw [TauCeti.scalarWronskian_deriv_apply] at hW
  have hev : (fun z ↦ c₁ * f z + c₂ * g z) =ᶠ[𝓝 z₀] fun _ ↦ 0 := Filter.mem_of_superset hS hlin
  have h0 := hlin z₀ (mem_of_mem_nhds hS)
  have h1 : c₁ * deriv f z₀ + c₂ * deriv g z₀ = 0 := by
    have hd : deriv (fun z ↦ c₁ * f z + c₂ * g z) z₀ = 0 := by rw [hev.deriv_eq, deriv_const]
    rw [← hd, (show HasDerivAt (fun z ↦ c₁ * f z + c₂ * g z)
      (c₁ * deriv f z₀ + c₂ * deriv g z₀) z₀ from
      (hf.hasDerivAt.const_mul c₁).add (hg.hasDerivAt.const_mul c₂)).deriv]
  exact ⟨mul_right_cancel₀ hW (by rw [zero_mul]; linear_combination deriv g z₀ * h0 - g z₀ * h1),
    mul_right_cancel₀ hW (by rw [zero_mul]; linear_combination f z₀ * h1 - deriv f z₀ * h0)⟩

/-- Whenever `sin(π ν) ≠ 0`, `J_ν` and `J_{-ν}` are linearly independent on `slitPlane`. -/
theorem besselJ_and_neg_linearIndependent_of_sin_ne_zero {ν : ℂ}
    (hsin : Complex.sin (Real.pi * ν) ≠ 0) {c₁ c₂ : ℂ}
    (h : ∀ z ∈ Complex.slitPlane, c₁ * Complex.besselJ ν z + c₂ * Complex.besselJ (-ν) z = 0) :
    c₁ = 0 ∧ c₂ = 0 :=
  eq_zero_of_wronskian_ne_zero (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
    (hasDerivAt_complex_besselJ ν Complex.one_mem_slitPlane).differentiableAt
    (hasDerivAt_complex_besselJ (-ν) Complex.one_mem_slitPlane).differentiableAt
    (by rw [scalarWronskian_besselJ_neg ν Complex.one_mem_slitPlane]
        exact div_ne_zero (mul_ne_zero (by norm_num) hsin) (by simp)) h

/-- Whenever `sin(π ν) ≠ 0`, `Real.besselJ ν` and `Real.besselJ (-ν)` are linearly independent
on `(0, ∞)`. -/
theorem realBesselJ_and_neg_linearIndependent_of_sin_ne_zero {ν : ℝ}
    (hsin : Real.sin (Real.pi * ν) ≠ 0) {c₁ c₂ : ℝ}
    (h : ∀ x > 0, c₁ * Real.besselJ ν x + c₂ * Real.besselJ (-ν) x = 0) : c₁ = 0 ∧ c₂ = 0 :=
  eq_zero_of_wronskian_ne_zero (isOpen_Ioi.mem_nhds zero_lt_one)
    (hasDerivAt_realBesselJ ν zero_lt_one).differentiableAt
    (hasDerivAt_realBesselJ (-ν) zero_lt_one).differentiableAt
    (by rw [real_scalarWronskian_besselJ_neg ν zero_lt_one]
        exact div_ne_zero (mul_ne_zero (by norm_num) hsin) (by simp)) h

private lemma hasDerivAt_weberNonInt (ν : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (fun w ↦ (Complex.cos (Real.pi * ν) * Complex.besselJ ν w -
        Complex.besselJ (-ν) w) / Complex.sin (Real.pi * ν))
      ((Complex.cos (Real.pi * ν) * deriv (Complex.besselJ ν) z -
        deriv (Complex.besselJ (-ν)) z) / Complex.sin (Real.pi * ν)) z :=
  (((hasDerivAt_complex_besselJ ν hz).differentiableAt.hasDerivAt.const_mul _).sub
    (hasDerivAt_complex_besselJ (-ν) hz).differentiableAt.hasDerivAt).div_const _

private lemma hasDerivAt_real_weberNonInt (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ (Real.cos (Real.pi * ν) * Real.besselJ ν t -
        Real.besselJ (-ν) t) / Real.sin (Real.pi * ν))
      ((Real.cos (Real.pi * ν) * deriv (Real.besselJ ν) x -
        deriv (Real.besselJ (-ν)) x) / Real.sin (Real.pi * ν)) x :=
  (((hasDerivAt_realBesselJ ν hx).differentiableAt.hasDerivAt.const_mul _).sub
    (hasDerivAt_realBesselJ (-ν) hx).differentiableAt.hasDerivAt).div_const _

/-- Exact complex Wronskian `W(J_ν, Y_ν)(z) = 2 / (π z)` for non-integer Weber–Neumann
combinations when `sin(π ν) ≠ 0`. -/
theorem scalarWronskian_besselJ_weberNonInt {ν : ℂ} (hsin : Complex.sin (Real.pi * ν) ≠ 0)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    TauCeti.scalarWronskian (Complex.besselJ ν) (deriv (Complex.besselJ ν))
      (fun w ↦ (Complex.cos (Real.pi * ν) * Complex.besselJ ν w -
        Complex.besselJ (-ν) w) / Complex.sin (Real.pi * ν))
      (deriv fun w ↦ (Complex.cos (Real.pi * ν) * Complex.besselJ ν w -
        Complex.besselJ (-ν) w) / Complex.sin (Real.pi * ν)) z = 2 / (Real.pi * z) := by
  have hW := scalarWronskian_besselJ_neg ν hz; rw [TauCeti.scalarWronskian_deriv_apply] at hW
  rw [TauCeti.scalarWronskian_deriv_apply, (hasDerivAt_weberNonInt ν hz).deriv, show
      Complex.besselJ ν z * ((Complex.cos (Real.pi * ν) * deriv (Complex.besselJ ν) z -
        deriv (Complex.besselJ (-ν)) z) / Complex.sin (Real.pi * ν)) -
      deriv (Complex.besselJ ν) z * ((Complex.cos (Real.pi * ν) * Complex.besselJ ν z -
        Complex.besselJ (-ν) z) / Complex.sin (Real.pi * ν)) =
      -(Complex.besselJ ν z * deriv (Complex.besselJ (-ν)) z -
        deriv (Complex.besselJ ν) z * Complex.besselJ (-ν) z) / Complex.sin (Real.pi * ν) by ring,
    hW]
  field_simp [hsin, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.slitPlane_ne_zero hz]

/-- Exact real Wronskian `W(J_ν, Y_ν)(x) = 2 / (π x)` for non-integer Weber–Neumann
combinations when `sin(π ν) ≠ 0`. -/
theorem real_scalarWronskian_besselJ_weberNonInt {ν : ℝ} (hsin : Real.sin (Real.pi * ν) ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    TauCeti.scalarWronskian (Real.besselJ ν) (deriv (Real.besselJ ν))
      (fun t ↦ (Real.cos (Real.pi * ν) * Real.besselJ ν t -
        Real.besselJ (-ν) t) / Real.sin (Real.pi * ν))
      (deriv fun t ↦ (Real.cos (Real.pi * ν) * Real.besselJ ν t -
        Real.besselJ (-ν) t) / Real.sin (Real.pi * ν)) x = 2 / (Real.pi * x) := by
  have hW := real_scalarWronskian_besselJ_neg ν hx; rw [TauCeti.scalarWronskian_deriv_apply] at hW
  rw [TauCeti.scalarWronskian_deriv_apply, (hasDerivAt_real_weberNonInt ν hx).deriv, show
      Real.besselJ ν x * ((Real.cos (Real.pi * ν) * deriv (Real.besselJ ν) x -
        deriv (Real.besselJ (-ν)) x) / Real.sin (Real.pi * ν)) -
      deriv (Real.besselJ ν) x * ((Real.cos (Real.pi * ν) * Real.besselJ ν x -
        Real.besselJ (-ν) x) / Real.sin (Real.pi * ν)) =
      -(Real.besselJ ν x * deriv (Real.besselJ (-ν)) x -
        deriv (Real.besselJ ν) x * Real.besselJ (-ν) x) / Real.sin (Real.pi * ν) by ring, hW]
  field_simp [hsin, Real.pi_ne_zero, hx.ne']

/-- Whenever `sin(π ν) ≠ 0`, `J_ν` and the non-integer Weber–Neumann function are linearly
independent on `Complex.slitPlane`. -/
theorem besselJ_and_weberNonInt_linearIndependent {ν : ℂ} (hsin : Complex.sin (Real.pi * ν) ≠ 0)
    {c₁ c₂ : ℂ} (h : ∀ z ∈ Complex.slitPlane, c₁ * Complex.besselJ ν z +
      c₂ * ((Complex.cos (Real.pi * ν) * Complex.besselJ ν z -
        Complex.besselJ (-ν) z) / Complex.sin (Real.pi * ν)) = 0) : c₁ = 0 ∧ c₂ = 0 :=
  eq_zero_of_wronskian_ne_zero (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
    (hasDerivAt_complex_besselJ ν Complex.one_mem_slitPlane).differentiableAt
    (hasDerivAt_weberNonInt ν Complex.one_mem_slitPlane).differentiableAt
    (by rw [scalarWronskian_besselJ_weberNonInt hsin Complex.one_mem_slitPlane]
        exact div_ne_zero (by norm_num) (by simp)) h

/-- Whenever `sin(π ν) ≠ 0`, `Real.besselJ ν` and the real non-integer Weber–Neumann function
are linearly independent on `(0, ∞)`. -/
theorem realBesselJ_and_weberNonInt_linearIndependent {ν : ℝ} (hsin : Real.sin (Real.pi * ν) ≠ 0)
    {c₁ c₂ : ℝ} (h : ∀ x > 0, c₁ * Real.besselJ ν x +
      c₂ * ((Real.cos (Real.pi * ν) * Real.besselJ ν x -
        Real.besselJ (-ν) x) / Real.sin (Real.pi * ν)) = 0) : c₁ = 0 ∧ c₂ = 0 :=
  eq_zero_of_wronskian_ne_zero (isOpen_Ioi.mem_nhds zero_lt_one)
    (hasDerivAt_realBesselJ ν zero_lt_one).differentiableAt
    (hasDerivAt_real_weberNonInt ν zero_lt_one).differentiableAt
    (by rw [real_scalarWronskian_besselJ_weberNonInt hsin zero_lt_one]
        exact div_ne_zero (by norm_num) (by simp)) h

/-- Headline Abel–Lommel Wronskian and fundamental-solution linear independence theorem on
canonical `TauCeti.scalarWronskian`. -/
theorem besselJ_negOrder_wronskian_sinPi (ν : ℂ) :
    (∀ z ∈ Complex.slitPlane,
      TauCeti.scalarWronskian (Complex.besselJ ν) (deriv (Complex.besselJ ν))
        (Complex.besselJ (-ν)) (deriv (Complex.besselJ (-ν))) z =
        -2 * Complex.sin (Real.pi * ν) / (Real.pi * z)) ∧
    (Complex.sin (Real.pi * ν) ≠ 0 → ∀ c₁ c₂ : ℂ,
      (∀ z ∈ Complex.slitPlane, c₁ * Complex.besselJ ν z + c₂ * Complex.besselJ (-ν) z = 0) →
      c₁ = 0 ∧ c₂ = 0) ∧
    (Complex.sin (Real.pi * ν) ≠ 0 → ∀ z ∈ Complex.slitPlane,
      TauCeti.scalarWronskian (Complex.besselJ ν) (deriv (Complex.besselJ ν))
        (fun w ↦ (Complex.cos (Real.pi * ν) * Complex.besselJ ν w -
          Complex.besselJ (-ν) w) / Complex.sin (Real.pi * ν))
        (deriv fun w ↦ (Complex.cos (Real.pi * ν) * Complex.besselJ ν w -
          Complex.besselJ (-ν) w) / Complex.sin (Real.pi * ν)) z = 2 / (Real.pi * z)) ∧
    (Complex.sin (Real.pi * ν) ≠ 0 → ∀ c₁ c₂ : ℂ,
      (∀ z ∈ Complex.slitPlane, c₁ * Complex.besselJ ν z +
        c₂ * ((Complex.cos (Real.pi * ν) * Complex.besselJ ν z -
          Complex.besselJ (-ν) z) / Complex.sin (Real.pi * ν)) = 0) →
      c₁ = 0 ∧ c₂ = 0) :=
  ⟨fun _ hz ↦ scalarWronskian_besselJ_neg ν hz,
   fun hsin _ _ h ↦ besselJ_and_neg_linearIndependent_of_sin_ne_zero hsin h,
   fun hsin _ hz ↦ scalarWronskian_besselJ_weberNonInt hsin hz,
   fun hsin _ _ h ↦ besselJ_and_weberNonInt_linearIndependent hsin h⟩

/-! ### Section 3: Liouville Normal Form, Simple Positive Zeros, and Sturm Interlacing -/

private lemma hasDerivAt_sqrt_mul_besselJ (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ Real.sqrt y * Real.besselJ ν y)
      (1 / (2 * Real.sqrt x) * Real.besselJ ν x + Real.sqrt x * deriv (Real.besselJ ν) x) x :=
  (Real.hasDerivAt_sqrt hx.ne').mul (hasDerivAt_realBesselJ ν hx).differentiableAt.hasDerivAt

private lemma hasDerivAt_inv_two_sqrt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ 1 / (2 * Real.sqrt y)) (-(1 / (4 * x * Real.sqrt x))) x := by
  have hsq : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  refine ((((Real.hasDerivAt_sqrt hx.ne').const_mul 2).inv (mul_ne_zero two_ne_zero hsq)
    ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ one_div _)).congr_deriv ?_
  rw [show (2 * Real.sqrt x) ^ 2 = 4 * x by rw [mul_pow, Real.sq_sqrt hx.le]; ring]
  field_simp [hx.ne', hsq]

private lemma diffAt_deriv_sqrt_mul_besselJ (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (deriv (fun y : ℝ ↦ Real.sqrt y * Real.besselJ ν y)) x :=
  (((hasDerivAt_inv_two_sqrt hx).differentiableAt.mul
    (hasDerivAt_realBesselJ ν hx).differentiableAt).add
    ((Real.hasDerivAt_sqrt hx.ne').differentiableAt.mul
      (diffAt_deriv_real_besselJ ν hx))).congr_of_eventuallyEq
    (by filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy using
      (hasDerivAt_sqrt_mul_besselJ ν hy).deriv)

/-- Liouville normal form for `√x * J_ν(x)` on `(0, ∞)`:
`(√x J_ν(x))'' + (1 - (ν^2 - 1/4) / x^2) (√x J_ν(x)) = 0`. -/
theorem liouville_normal_form_besselJ (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 (fun y : ℝ ↦ Real.sqrt y * Real.besselJ ν y) x +
      (1 - (ν ^ 2 - 1 / 4) / x ^ 2) * (Real.sqrt x * Real.besselJ ν x) = 0 := by
  have hev : deriv (fun y : ℝ ↦ Real.sqrt y * Real.besselJ ν y) =ᶠ[𝓝 x]
      fun y ↦ 1 / (2 * Real.sqrt y) * Real.besselJ ν y +
        Real.sqrt y * deriv (Real.besselJ ν) y := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy using (hasDerivAt_sqrt_mul_besselJ ν hy).deriv
  have hsq : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hd2 := (((hasDerivAt_inv_two_sqrt hx).mul
    (hasDerivAt_realBesselJ ν hx).differentiableAt.hasDerivAt).add
    ((Real.hasDerivAt_sqrt hx.ne').mul (diffAt_deriv_real_besselJ ν hx).hasDerivAt)
    ).congr_of_eventuallyEq hev
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd2.deriv]
  have hode := realBesselODEOp_besselJ ν hx; simp only [realBesselODEOp_def] at hode
  rw [show (-(1 / (4 * x * Real.sqrt x)) * Real.besselJ ν x +
      1 / (2 * Real.sqrt x) * deriv (Real.besselJ ν) x +
      (1 / (2 * Real.sqrt x) * deriv (Real.besselJ ν) x +
        Real.sqrt x * deriv (deriv (Real.besselJ ν)) x)) +
      (1 - (ν ^ 2 - 1 / 4) / x ^ 2) * (Real.sqrt x * Real.besselJ ν x) =
      (Real.sqrt x / x ^ 2) * (x ^ 2 * deriv (deriv (Real.besselJ ν)) x +
        x * deriv (Real.besselJ ν) x + (x ^ 2 - ν ^ 2) * Real.besselJ ν x) by
    field_simp [hx.ne', hsq]; rw [Real.sq_sqrt hx.le]; ring, hode, mul_zero]

private noncomputable def besselJReduced (ν u : ℝ) : ℝ :=
  (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (((-((u / 2) ^ 2) : ℝ) : ℂ))).re

private lemma continuous_besselJReduced (ν : ℝ) : Continuous (besselJReduced ν) := by
  change Continuous ((fun p : ℝ × ℝ ↦ (Complex.regularizedHGFun 0 {(p.1 : ℂ)} (p.2 : ℂ)).re) ∘
    fun u : ℝ ↦ (ν + 1, -((u / 2) ^ 2)))
  exact Complex.continuous_regularizedHGFun_zero_singleton_ofReal_re.comp
    (continuous_const.prodMk (((continuous_id.div_const 2).pow 2).neg))

private lemma tendsto_rpow_neg_mul_besselJ_nhdsGT_zero (ν : ℝ) :
    Tendsto (fun x : ℝ ↦ (x / 2) ^ (-ν) * Real.besselJ ν x)
      (𝓝[>] 0) (𝓝 (Real.Gamma (ν + 1))⁻¹) := by
  have hev : (fun x : ℝ ↦ (x / 2) ^ (-ν) * Real.besselJ ν x) =ᶠ[𝓝[>] 0] besselJReduced ν := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.besselJ_eq_rpow_mul, ← mul_assoc, ← Real.rpow_add (half_pos hx),
      neg_add_cancel, Real.rpow_zero, one_mul, besselJReduced]
  have h0 : besselJReduced ν 0 = (Real.Gamma (ν + 1))⁻¹ := by
    simpa [besselJReduced] using Complex.regularizedHGFun_zero_singleton_ofReal_zero_re (ν + 1)
  exact ((h0 ▸ ((continuous_besselJReduced ν).tendsto 0)).mono_left
    nhdsWithin_le_nhds).congr' hev.symm

private lemma eventually_besselJ_pos_nhdsGT_zero {ν : ℝ} (hν : -1 < ν) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < Real.besselJ ν x := by
  have hev := (tendsto_rpow_neg_mul_besselJ_nhdsGT_zero ν).eventually
    (lt_mem_nhds (inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith))))
  filter_upwards [self_mem_nhdsWithin, hev] with x hx hpos using
    pos_of_mul_pos_right hpos (Real.rpow_pos_of_pos (half_pos hx) (-ν)).le

private lemma deriv_besselJ_ne_zero_of_eq_zero {ν x₀ : ℝ} (hν : -1 < ν) (hx₀ : 0 < x₀)
    (hz : Real.besselJ ν x₀ = 0) : deriv (Real.besselJ ν) x₀ ≠ 0 := by
  intro hd0; let u : ℝ → ℝ := fun y ↦ Real.sqrt y * Real.besselJ ν y
  let E : ℝ → ℝ := fun y ↦ u y ^ 2 + deriv u y ^ 2
  have hE0 : E x₀ = 0 := by
    have hu'0 : deriv u x₀ = 0 := by rw [(hasDerivAt_sqrt_mul_besselJ ν hx₀).deriv, hz, hd0]; ring
    simp [E, u, hz, hu'0]
  have hvanish : ∀ a > 0, a < x₀ → E a = 0 := by
    intro a ha hax; let M : ℝ := |ν ^ 2 - 1 / 4| / a ^ 2
    have hE_deriv : ∀ y ∈ Icc a x₀, HasDerivAt (fun t ↦ E t * Real.exp (M * t))
        ((2 * u y * deriv u y * ((ν ^ 2 - 1 / 4) / y ^ 2) + M * E y) * Real.exp (M * y)) y := by
      intro y hy; have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
      have hliouv := liouville_normal_form_besselJ ν hy0
      rw [iteratedDeriv_succ, iteratedDeriv_one] at hliouv
      have hE' : HasDerivAt E (2 * u y * deriv u y * ((ν ^ 2 - 1 / 4) / y ^ 2)) y := by
        convert (((hasDerivAt_sqrt_mul_besselJ ν hy0).differentiableAt.hasDerivAt).pow 2).add
          ((diffAt_deriv_sqrt_mul_besselJ ν hy0).hasDerivAt.pow 2) using 1
        dsimp [u]; linear_combination -2 * deriv u y * hliouv
      exact (hE'.mul ((hasDerivAt_id' y).const_mul M).exp).congr_deriv (by ring)
    have hmono : MonotoneOn (fun t ↦ E t * Real.exp (M * t)) (Icc a x₀) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a x₀)
        (fun y hy ↦ (hE_deriv y hy).continuousAt.continuousWithinAt)
        (fun y hy ↦ (hE_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      intro y hy; rw [interior_Icc] at hy; rw [(hE_deriv y (Ioo_subset_Icc_self hy)).deriv]
      apply mul_nonneg _ (Real.exp_pos _).le
      have h2ab : |2 * u y * deriv u y| ≤ E y := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]; dsimp [E]
        nlinarith [sq_nonneg (|u y| - |deriv u y|), sq_abs (u y), sq_abs (deriv u y)]
      have hbound : |(ν ^ 2 - 1 / 4) / y ^ 2| ≤ M := by
        rw [abs_div, abs_of_pos (sq_pos_of_pos (lt_trans ha hy.1))]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos ha)
          (pow_le_pow_left₀ ha.le hy.1.le 2)
      have hprod : |2 * u y * deriv u y * ((ν ^ 2 - 1 / 4) / y ^ 2)| ≤ M * E y := by
        rw [abs_mul, mul_comm M]
        exact mul_le_mul h2ab hbound (abs_nonneg _) (by dsimp [E]; positivity)
      linarith [neg_abs_le (2 * u y * deriv u y * ((ν ^ 2 - 1 / 4) / y ^ 2))]
    have hle := hmono ⟨le_rfl, hax.le⟩ ⟨hax.le, le_rfl⟩ hax.le; simp only [hE0, zero_mul] at hle
    linarith [nonpos_of_mul_nonpos_left hle (Real.exp_pos _), show 0 ≤ E a by dsimp [E]; positivity]
  obtain ⟨a, ha_pos, ha_mem⟩ :=
    ((eventually_besselJ_pos_nhdsGT_zero hν).and (Ioo_mem_nhdsGT hx₀)).exists
  have hE_pos : 0 < E a := add_pos_of_pos_of_nonneg
    (sq_pos_of_pos (mul_pos (Real.sqrt_pos.mpr ha_mem.1) ha_pos)) (sq_nonneg _)
  linarith [hvanish a ha_mem.1 ha_mem.2]

private lemma exists_besselJ_zero_in_Ioo (ν : ℝ) {a : ℝ} (ha : max 1 (2 * |ν| + 1) ≤ a) :
    ∃ x ∈ Ioo a (a + 2 * Real.pi), Real.besselJ ν x = 0 := by
  by_contra hno; push Not at hno
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) ha)
  have haν : 2 * |ν| + 1 ≤ a := le_trans (le_max_right _ _) ha
  have hcont_J : ContinuousOn (Real.besselJ ν) (Icc a (a + 2 * Real.pi)) := fun y hy ↦
    (hasDerivAt_realBesselJ ν (lt_of_lt_of_le ha0 hy.1)).continuousAt.continuousWithinAt
  have hmid : a + Real.pi ∈ Ioo a (a + 2 * Real.pi) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  let s : ℝ := if Real.besselJ ν (a + Real.pi) > 0 then 1 else -1
  have hs_pos : ∀ x ∈ Ioo a (a + 2 * Real.pi), 0 < s * Real.besselJ ν x := by
    intro x hx; by_contra hle; push Not at hle
    have hsub : uIcc (a + Real.pi) x ⊆ Ioo a (a + 2 * Real.pi) := fun z hz ↦ by
      rw [mem_uIcc] at hz; rcases hz with ⟨_, _⟩ | ⟨_, _⟩ <;>
        exact ⟨by linarith [hx.1, hmid.1], by linarith [hx.2, hmid.2]⟩
    have h0mem : (0 : ℝ) ∈ uIcc (Real.besselJ ν (a + Real.pi)) (Real.besselJ ν x) := by
      rw [mem_uIcc]; rcases lt_or_gt_of_ne (hno (a + Real.pi) hmid) with h | h
      · have hs : s = -1 := by simp [s, not_lt.mpr h.le]
        exact Or.inl ⟨h.le, by linarith [hs ▸ hle]⟩
      · have hs : s = 1 := by simp [s, h]
        exact Or.inr ⟨by linarith [hs ▸ hle], h.le⟩
    obtain ⟨c, hc, hcz⟩ :=
      intermediate_value_uIcc (hcont_J.mono (hsub.trans Ioo_subset_Icc_self)) h0mem
    exact hno c (hsub hc) hcz
  let u : ℝ → ℝ := fun y ↦ s * (Real.sqrt y * Real.besselJ ν y)
  let v : ℝ → ℝ := fun y ↦ Real.sin ((y - a) / 2)
  let W : ℝ → ℝ := fun y ↦ u y * (Real.cos ((y - a) / 2) / 2) - deriv u y * v y
  have hW_deriv : ∀ y ∈ Icc a (a + 2 * Real.pi),
      HasDerivAt W ((3 / 4 - (ν ^ 2 - 1 / 4) / y ^ 2) * u y * v y) y := by
    intro y hy; have hy0 : 0 < y := lt_of_lt_of_le ha0 hy.1
    have hu1 := ((hasDerivAt_sqrt_mul_besselJ ν hy0).const_mul s).differentiableAt.hasDerivAt
    have hu2 : HasDerivAt (deriv u)
        (s * iteratedDeriv 2 (fun r ↦ Real.sqrt r * Real.besselJ ν r) y) y := by
      have hu_eq : deriv u =ᶠ[𝓝 y] fun t ↦ s * deriv (fun r ↦ Real.sqrt r * Real.besselJ ν r) t :=
        Eventually.of_forall fun _ ↦ deriv_const_mul_field s
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((diffAt_deriv_sqrt_mul_besselJ ν hy0).hasDerivAt.const_mul s).congr_of_eventuallyEq
        hu_eq
    have harg : HasDerivAt (fun t ↦ (t - a) / 2) (1 / 2) y :=
      ((hasDerivAt_id y).sub_const a).div_const 2
    have hcs : HasDerivAt (fun t ↦ Real.cos ((t - a) / 2) / 2) (-(v y / 4)) y :=
      (harg.cos.div_const 2).congr_deriv (by dsimp [v]; ring)
    have hsn : HasDerivAt v (Real.cos ((y - a) / 2) / 2) y := harg.sin.congr_deriv (by ring)
    convert (hu1.mul hcs).sub (hu2.mul hsn) using 1
    dsimp [u]; linear_combination s * v y * liouville_normal_form_besselJ ν hy0
  have hW_strict : StrictMonoOn W (Icc a (a + 2 * Real.pi)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a (a + 2 * Real.pi))
      fun y hy ↦ (hW_deriv y hy).continuousAt.continuousWithinAt
    intro y hy; rw [interior_Icc] at hy; rw [(hW_deriv y (Ioo_subset_Icc_self hy)).deriv]
    have hy0 : 0 < y := lt_trans ha0 hy.1
    have hu_pos : 0 < u y := by
      dsimp [u]; rw [mul_left_comm]; exact mul_pos (Real.sqrt_pos.mpr hy0) (hs_pos y hy)
    have h2 : (2 * |ν|) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith [hy.1]) 2
    have hq_pos : 0 < 3 / 4 - (ν ^ 2 - 1 / 4) / y ^ 2 := by
      have hfrac : (ν ^ 2 - 1 / 4) / y ^ 2 ≤ 1 / 4 := by
        rw [div_le_iff₀ (sq_pos_of_pos hy0)]; nlinarith [sq_abs ν]
      linarith
    exact mul_pos (mul_pos hq_pos hu_pos)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2]))
  have hu_pos_ioo : ∀ y ∈ Ioo a (a + 2 * Real.pi), 0 ≤ u y := fun y hy ↦ by
    dsimp [u]; rw [mul_left_comm]; exact mul_nonneg (Real.sqrt_nonneg _) (hs_pos y hy).le
  have hu_ge_a : 0 ≤ u a := ge_of_tendsto
    (((hasDerivAt_sqrt_mul_besselJ ν ha0).continuousAt.const_mul s).tendsto.mono_left
      nhdsWithin_le_nhds)
    (Filter.mem_of_superset (Ioo_mem_nhdsGT (by linarith [Real.pi_pos])) hu_pos_ioo)
  have hu_ge_b : 0 ≤ u (a + 2 * Real.pi) := ge_of_tendsto
    (((hasDerivAt_sqrt_mul_besselJ ν (by linarith [Real.pi_pos])).continuousAt.const_mul
      s).tendsto.mono_left nhdsWithin_le_nhds)
    (Filter.mem_of_superset (Ioo_mem_nhdsLT (by linarith [Real.pi_pos])) hu_pos_ioo)
  have hW_lt := hW_strict ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩
    (by linarith [Real.pi_pos])
  have hWa : 0 ≤ W a := by dsimp [W, v]; simp; linarith
  have hWb : W (a + 2 * Real.pi) ≤ 0 := by
    dsimp [W, v]; rw [show (a + 2 * Real.pi - a) / 2 = Real.pi by ring]; simp; linarith
  linarith

private lemma besselJ_zero_isolated {ν x₀ : ℝ} (hν : -1 < ν) (hx₀ : 0 < x₀)
    (hz : Real.besselJ ν x₀ = 0) :
    ∃ δ > 0, ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), x ≠ x₀ → Real.besselJ ν x ≠ 0 := by
  have hd := hasDerivAt_realBesselJ ν hx₀
  have hlim : Tendsto (fun x ↦ (Real.besselJ ν x - Real.besselJ ν x₀) / (x - x₀))
      (𝓝[≠] x₀) (𝓝 (deriv (Real.besselJ ν) x₀)) := by
    rw [hd.deriv]; exact (hasDerivAt_iff_tendsto_slope.mp hd).congr fun x ↦ slope_def_field _ _ _
  have hev := hlim.eventually (isOpen_ne.mem_nhds (deriv_besselJ_ne_zero_of_eq_zero hν hx₀ hz))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev; obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ, hδ, fun x hx hxne hzero ↦ ?_⟩
  have hq := hball
    (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩) hxne
  rw [hzero, hz, sub_self, zero_div] at hq; exact hq rfl

private lemma exists_next_besselJ_zero {ν y : ℝ} (hν : -1 < ν) (hy : 0 ≤ y) :
    let S := {x : ℝ | y < x ∧ Real.besselJ ν x = 0}
    S.Nonempty ∧ y < sInf S ∧ Real.besselJ ν (sInf S) = 0 := by
  intro S
  have hS_ne : S.Nonempty := by
    obtain ⟨x, hx, hxz⟩ := exists_besselJ_zero_in_Ioo ν (a := max (y + 1) (max 1 (2 * |ν| + 1)))
      (le_max_right _ _)
    exact ⟨x, lt_of_lt_of_le (by linarith [le_max_left (y + 1) (max 1 (2 * |ν| + 1))]) hx.1.le, hxz⟩
  have hgap : ∃ δ > 0, ∀ x ∈ S, y + δ ≤ x := by
    rcases hy.eq_or_lt with rfl | hypos
    · obtain ⟨δ, hδ, hpos⟩ := Metric.eventually_nhds_iff.mp
        (eventually_nhdsWithin_iff.mp (eventually_besselJ_pos_nhdsGT_zero hν))
      refine ⟨δ, hδ, fun x ⟨hx0, hxz⟩ ↦ ?_⟩; by_contra hlt; push Not at hlt
      exact (hpos (by rw [Real.dist_eq, sub_zero, abs_of_pos hx0]; linarith) hx0).ne' hxz
    · by_cases hzy : Real.besselJ ν y = 0
      · obtain ⟨δ, hδ, hiso⟩ := besselJ_zero_isolated hν hypos hzy
        refine ⟨δ, hδ, fun x ⟨hxy, hxz⟩ ↦ ?_⟩; by_contra hlt; push Not at hlt
        exact hiso x ⟨by linarith, hlt⟩ hxy.ne' hxz
      · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
          ((hasDerivAt_realBesselJ ν hypos).continuousAt.eventually (isOpen_ne.mem_nhds hzy))
        refine ⟨δ, hδ, fun x ⟨hxy, hxz⟩ ↦ ?_⟩; by_contra hlt; push Not at hlt
        exact hball (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxy)]; linarith) hxz
  obtain ⟨δ, hδ, hlb⟩ := hgap; have hbdd : BddBelow S := ⟨y + δ, hlb⟩
  have hlt : y < sInf S := lt_of_lt_of_le (by linarith) (le_csInf hS_ne hlb)
  have hzero : Real.besselJ ν (sInf S) = 0 := by
    by_contra hne
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
      ((hasDerivAt_realBesselJ ν (lt_of_le_of_lt hy hlt)).continuousAt.eventually
        (isOpen_ne.mem_nhds hne))
    obtain ⟨x, hxS, hxlt⟩ := Real.lt_sInf_add_pos hS_ne hε
    exact hball
      (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hbdd hxS))]; linarith) hxS.2
  exact ⟨hS_ne, hlt, hzero⟩

private noncomputable def besselZeroSeq (ν : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => sInf {x : ℝ | besselZeroSeq ν k < x ∧ Real.besselJ ν x = 0}

private lemma besselZeroSeq_zero (ν : ℝ) : besselZeroSeq ν 0 = 0 := rfl

private lemma besselZeroSeq_succ (ν : ℝ) (k : ℕ) :
    besselZeroSeq ν (k + 1) = sInf {x : ℝ | besselZeroSeq ν k < x ∧ Real.besselJ ν x = 0} := rfl

private lemma besselZeroSeq_unique {j : ℝ → ℕ → ℝ}
    (hj : ∀ μ : ℝ, j μ 0 = 0 ∧
      ∀ k : ℕ, j μ (k + 1) = sInf {x : ℝ | j μ k < x ∧ Real.besselJ μ x = 0}) :
    j = besselZeroSeq := by
  funext μ k; induction k with
  | zero => exact (hj μ).1
  | succ m ih => rw [(hj μ).2 m, ih, besselZeroSeq_succ]

private lemma besselZeroSeq_step {ν : ℝ} (hν : -1 < ν) :
    ∀ k : ℕ, 0 ≤ besselZeroSeq ν k ∧ besselZeroSeq ν k < besselZeroSeq ν (k + 1) ∧
      Real.besselJ ν (besselZeroSeq ν (k + 1)) = 0 := by
  intro k; induction k with
  | zero =>
    have h := exists_next_besselJ_zero hν le_rfl
    rw [besselZeroSeq_zero, besselZeroSeq_succ, besselZeroSeq_zero]; exact ⟨le_rfl, h.2.1, h.2.2⟩
  | succ k ih =>
    have h := exists_next_besselJ_zero hν (le_trans ih.1 ih.2.1.le)
    rw [besselZeroSeq_succ ν (k + 1)]; exact ⟨le_trans ih.1 ih.2.1.le, h.2.1, h.2.2⟩

private lemma strictMono_besselZeroSeq {ν : ℝ} (hν : -1 < ν) : StrictMono (besselZeroSeq ν) :=
  strictMono_nat_of_lt_succ fun k ↦ (besselZeroSeq_step hν k).2.1

private lemma besselZeroSeq_pos {ν : ℝ} (hν : -1 < ν) {k : ℕ} (hk : 1 ≤ k) :
    0 < besselZeroSeq ν k := by
  simpa [besselZeroSeq_zero] using strictMono_besselZeroSeq hν (lt_of_lt_of_le zero_lt_one hk)

private lemma besselJ_besselZeroSeq {ν : ℝ} (hν : -1 < ν) {k : ℕ} (hk : 1 ≤ k) :
    Real.besselJ ν (besselZeroSeq ν k) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact (besselZeroSeq_step hν m).2.2

private lemma deriv_besselJ_besselZeroSeq_ne_zero {ν : ℝ} (hν : -1 < ν) {k : ℕ} (hk : 1 ≤ k) :
    deriv (Real.besselJ ν) (besselZeroSeq ν k) ≠ 0 :=
  deriv_besselJ_ne_zero_of_eq_zero hν (besselZeroSeq_pos hν hk) (besselJ_besselZeroSeq hν hk)

private lemma tendsto_besselZeroSeq_atTop {ν : ℝ} (hν : -1 < ν) :
    Tendsto (besselZeroSeq ν) atTop atTop := by
  by_contra hnot
  have hbdd : BddAbove (range (besselZeroSeq ν)) := by
    by_contra hunbdd
    exact hnot (tendsto_atTop_atTop_of_monotone (strictMono_besselZeroSeq hν).monotone fun b ↦ by
      rw [not_bddAbove_iff] at hunbdd; obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hunbdd b; exact ⟨k, hk.le⟩)
  set L := ⨆ k, besselZeroSeq ν k
  have hlim := tendsto_atTop_ciSup (strictMono_besselZeroSeq hν).monotone hbdd
  have hL_pos : 0 < L := lt_of_lt_of_le (besselZeroSeq_pos hν le_rfl) (le_ciSup hbdd 1)
  have hJL : Real.besselJ ν L = 0 := by
    have hev : (fun k ↦ Real.besselJ ν (besselZeroSeq ν k)) =ᶠ[atTop] fun _ ↦ 0 := by
      filter_upwards [eventually_ge_atTop 1] with k hk using besselJ_besselZeroSeq hν hk
    exact tendsto_nhds_unique
      (((hasDerivAt_realBesselJ ν hL_pos).continuousAt.tendsto.comp hlim).congr' hev)
      tendsto_const_nhds
  obtain ⟨δ, hδ, hiso⟩ := besselJ_zero_isolated hν hL_pos hJL
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim δ hδ; let k := max N 1
  have hkdist := hN k (le_max_left N 1)
  have hlt := lt_of_lt_of_le (strictMono_besselZeroSeq hν (Nat.lt_succ_self k))
    (le_ciSup hbdd (k + 1))
  rw [Real.dist_eq, abs_lt] at hkdist
  exact hiso (besselZeroSeq ν k) ⟨by linarith, by linarith⟩ hlt.ne
    (besselJ_besselZeroSeq hν (le_max_right N 1))

private lemma besselJ_eq_zero_iff_exists_besselZeroSeq {ν x : ℝ} (hν : -1 < ν) (hx : 0 < x) :
    Real.besselJ ν x = 0 ↔ ∃ k : ℕ, 1 ≤ k ∧ x = besselZeroSeq ν k := by
  constructor
  · intro hxz
    have hex : ∃ k : ℕ, x ≤ besselZeroSeq ν k :=
      ((tendsto_besselZeroSeq_atTop hν).eventually_ge_atTop x).exists
    classical
    let k := Nat.find hex
    have hk_ge : x ≤ besselZeroSeq ν k := Nat.find_spec hex
    have hk0 : k ≠ 0 := fun h0 ↦ by rw [h0, besselZeroSeq_zero] at hk_ge; linarith
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hm_lt : besselZeroSeq ν m < x := lt_of_not_ge (Nat.find_min hex (by omega : m < k))
    have hle : besselZeroSeq ν (m + 1) ≤ x := by
      rw [besselZeroSeq_succ]; exact csInf_le ⟨besselZeroSeq ν m, fun _ h ↦ h.1.le⟩ ⟨hm_lt, hxz⟩
    rw [hm] at hk_ge; exact ⟨m + 1, by omega, le_antisymm hk_ge hle⟩
  · rintro ⟨k, hk, rfl⟩; exact besselJ_besselZeroSeq hν hk

private lemma exists_besselJ_add_one_zero_between {ν a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hza : Real.besselJ ν a = 0) (hzb : Real.besselJ ν b = 0) :
    ∃ c ∈ Ioo a b, Real.besselJ (ν + 1) c = 0 := by
  let f : ℝ → ℝ := fun x ↦ x ^ (-ν) * Real.besselJ ν x
  have hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (-(x ^ (-ν) * Real.besselJ (ν + 1) x)) x := by
    intro x hx; have hx0 : 0 < x := lt_trans ha hx.1
    convert ((Real.hasDerivAt_rpow_const (x := x) (p := -ν) (Or.inl hx0.ne')).mul
      (hasDerivAt_realBesselJ ν hx0)) using 1
    rw [Real.rpow_sub hx0, Real.rpow_one]; ring
  have hcont : ContinuousOn f (Icc a b) := fun x hx ↦
    ((Real.continuousAt_rpow_const x (-ν) (Or.inl (lt_of_lt_of_le ha hx.1).ne')).mul
      (hasDerivAt_realBesselJ ν (lt_of_lt_of_le ha hx.1)).continuousAt).continuousWithinAt
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_zero hab hcont (by simp [f, hza, hzb]) hderiv
  exact ⟨c, hc, (mul_eq_zero.mp (by linarith : c ^ (-ν) * Real.besselJ (ν + 1) c = 0)).resolve_left
    (Real.rpow_pos_of_pos (lt_trans ha hc.1) _).ne'⟩

private lemma exists_besselJ_zero_between_add_one {ν a b : ℝ} (hν : -1 < ν)
    (ha : 0 ≤ a) (hab : a < b)
    (hza : a = 0 ∨ Real.besselJ (ν + 1) a = 0) (hzb : Real.besselJ (ν + 1) b = 0) :
    ∃ c ∈ Ioo a b, Real.besselJ ν c = 0 := by
  let g : ℝ → ℝ := fun x ↦ if x = 0 then 0 else x ^ (ν + 1) * Real.besselJ (ν + 1) x
  have hderiv : ∀ x ∈ Ioo a b, HasDerivAt g (x ^ (ν + 1) * Real.besselJ ν x) x := by
    intro x hx; have hx0 : 0 < x := lt_of_le_of_lt ha hx.1
    have hev : g =ᶠ[𝓝 x] fun t ↦ t ^ (ν + 1) * Real.besselJ (ν + 1) t := by
      filter_upwards [isOpen_Ioi.mem_nhds hx0] with t ht using by simp [g, ht.ne']
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (ν + 1)) ((ν + 1) * x ^ ν) x := by
      simpa [add_sub_cancel_right] using
        Real.hasDerivAt_rpow_const (x := x) (p := ν + 1) (Or.inl hx0.ne')
    have h2 : HasDerivAt (Real.besselJ (ν + 1))
        (Real.besselJ ν x - (ν + 1) / x * Real.besselJ (ν + 1) x) x := by
      refine (hasDerivAt_realBesselJ_div (ν + 1) hx0).congr_deriv ?_
      have hrec := realBesselJ_two_mul_self (ν + 1) x
      rw [add_sub_cancel_right] at hrec ⊢; field_simp [hx0.ne']; linear_combination hrec
    refine ((h1.mul h2).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [Real.rpow_add hx0, Real.rpow_one]; field_simp [hx0.ne']; ring
  have hcont : ContinuousOn g (Icc a b) := by
    intro x hx
    rcases eq_or_lt_of_le (le_trans ha hx.1) with h0 | hx0
    · subst h0
      have hlim : Tendsto (fun t : ℝ ↦ t ^ (ν + 1) * Real.besselJ (ν + 1) t) (𝓝[>] 0) (𝓝 0) := by
        have hp : 0 < 2 * (ν + 1) := by linarith
        have hpow : Tendsto (fun t : ℝ ↦ t ^ (2 * (ν + 1))) (𝓝[>] 0) (𝓝 0) := by
          simpa [Real.zero_rpow hp.ne'] using
            (Real.continuousAt_rpow_const 0 (2 * (ν + 1)) (Or.inr hp.le)).tendsto.mono_left
              nhdsWithin_le_nhds
        have hev : (fun t : ℝ ↦ t ^ (ν + 1) * Real.besselJ (ν + 1) t) =ᶠ[𝓝[>] 0]
            fun t ↦ (t ^ (2 * (ν + 1)) * (2 : ℝ) ^ (-(ν + 1))) * besselJReduced (ν + 1) t := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          rw [Real.besselJ_eq_rpow_mul, besselJReduced, Real.div_rpow ht.le two_pos.le,
            div_eq_mul_inv, ← Real.rpow_neg two_pos.le,
            show t ^ (2 * (ν + 1)) = t ^ (ν + 1) * t ^ (ν + 1) by
              rw [← Real.rpow_add ht]; congr 1; ring]; ring
        simpa using ((hpow.mul_const ((2 : ℝ) ^ (-(ν + 1)))).mul
          (((continuous_besselJReduced (ν + 1)).tendsto 0).mono_left nhdsWithin_le_nhds)).congr'
          hev.symm
      rw [ContinuousWithinAt, show g 0 = 0 by simp [g], Metric.tendsto_nhdsWithin_nhds]
      intro ε hε; obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
      refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
      rcases (le_trans ha ht.1).eq_or_lt with h0' | htpos
      · simp [g, ← h0', hε]
      · simpa [g, htpos.ne'] using hball htpos hdist
    · have hev : g =ᶠ[𝓝 x] fun t ↦ t ^ (ν + 1) * Real.besselJ (ν + 1) t := by
        filter_upwards [isOpen_Ioi.mem_nhds hx0] with t ht using by simp [g, ht.ne']
      exact (((Real.continuousAt_rpow_const x (ν + 1) (Or.inl hx0.ne')).mul
        (hasDerivAt_realBesselJ (ν + 1) hx0).continuousAt).congr hev.symm).continuousWithinAt
  have hga : g a = 0 := by rcases hza with rfl | hza' <;> [simp [g]; simp [g, hza']]
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_zero hab hcont (by rw [hga]; simp [g, hzb]) hderiv
  exact ⟨c, hc, (mul_eq_zero.mp hcd).resolve_left
    (Real.rpow_pos_of_pos (lt_of_le_of_lt ha hc.1) _).ne'⟩

private lemma besselZeroSeq_interlacing {ν : ℝ} (hν : -1 < ν) :
    ∀ k : ℕ, 1 ≤ k →
      besselZeroSeq ν k < besselZeroSeq (ν + 1) k ∧
      besselZeroSeq (ν + 1) k < besselZeroSeq ν (k + 1) := by
  have hν1 : -1 < ν + 1 := by linarith
  have hle_zero : ∀ μ (k : ℕ) (c : ℝ), besselZeroSeq μ k < c → Real.besselJ μ c = 0 →
      besselZeroSeq μ (k + 1) ≤ c := fun μ k c hc hzc ↦ by
    rw [besselZeroSeq_succ]; exact csInf_le ⟨besselZeroSeq μ k, fun _ h ↦ h.1.le⟩ ⟨hc, hzc⟩
  have hcommon : ∀ x > 0, Real.besselJ ν x = 0 → Real.besselJ (ν + 1) x ≠ 0 := fun x hx hz hz1 ↦ by
    have hd := (hasDerivAt_realBesselJ ν hx).deriv
    rw [hz, hz1, mul_zero, sub_zero] at hd; exact deriv_besselJ_ne_zero_of_eq_zero hν hx hz hd
  intro k hk; induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · have h1lt : besselZeroSeq ν 1 < besselZeroSeq (ν + 1) 1 := by
        obtain ⟨c, hc, hcz⟩ := exists_besselJ_zero_between_add_one hν le_rfl
          (besselZeroSeq_pos hν1 le_rfl) (Or.inl rfl) (besselJ_besselZeroSeq hν1 le_rfl)
        linarith [hle_zero ν 0 c (by simpa [besselZeroSeq_zero] using hc.1) hcz, hc.2]
      obtain ⟨c, hc, hcz⟩ := exists_besselJ_add_one_zero_between (besselZeroSeq_pos hν le_rfl)
        (strictMono_besselZeroSeq hν (by norm_num : 1 < 2))
        (besselJ_besselZeroSeq hν le_rfl) (besselJ_besselZeroSeq hν (by norm_num))
      have hle2 : besselZeroSeq (ν + 1) 1 ≤ c := hle_zero (ν + 1) 0 c
        (lt_of_eq_of_lt (besselZeroSeq_zero _) (lt_trans (besselZeroSeq_pos hν le_rfl) hc.1)) hcz
      exact ⟨h1lt, by linarith [hle2, hc.2]⟩
    · obtain ⟨ih1, ih2⟩ := ih hmpos
      have hlt1 : besselZeroSeq ν (m + 1) < besselZeroSeq (ν + 1) (m + 1) := by
        obtain ⟨c, hc, hcz⟩ := exists_besselJ_zero_between_add_one hν
          (besselZeroSeq_pos hν1 hmpos).le (strictMono_besselZeroSeq hν1 (Nat.lt_succ_self m))
          (Or.inr (besselJ_besselZeroSeq hν1 hmpos)) (besselJ_besselZeroSeq hν1 (by omega))
        have hle : besselZeroSeq ν (m + 1) ≤ besselZeroSeq (ν + 1) (m + 1) := by
          linarith [hle_zero ν m c (lt_trans ih1 hc.1) hcz, hc.2]
        exact lt_of_le_of_ne hle fun heq ↦ hcommon (besselZeroSeq ν (m + 1))
          (besselZeroSeq_pos hν (by omega)) (besselJ_besselZeroSeq hν (by omega))
          (heq ▸ besselJ_besselZeroSeq hν1 (by omega))
      obtain ⟨c, hc, hcz⟩ := exists_besselJ_add_one_zero_between (besselZeroSeq_pos hν (by omega))
        (strictMono_besselZeroSeq hν (Nat.lt_succ_self (m + 1)))
        (besselJ_besselZeroSeq hν (by omega)) (besselJ_besselZeroSeq hν (by omega))
      exact ⟨hlt1, by linarith [hle_zero (ν + 1) m c (lt_trans ih2 hc.1) hcz, hc.2]⟩

/-- Existence of a sequence satisfying the canonical positive-zero `sInf` recursion. -/
theorem besselJ_zero_sequence_exists :
    ∃ j : ℝ → ℕ → ℝ, ∀ μ : ℝ, j μ 0 = 0 ∧
      ∀ k : ℕ, j μ (k + 1) = sInf {x : ℝ | j μ k < x ∧ Real.besselJ μ x = 0} :=
  ⟨besselZeroSeq, fun _ ↦ ⟨rfl, fun _ ↦ rfl⟩⟩

/-- Headline Sturm–Watson interlacing theorem for positive zeros of `Real.besselJ ν` (`ν > -1`),
quantified over any canonical `sInf`-recursive zero sequence `j` (witnessed unconditionally by
`besselJ_zero_sequence_exists`). -/
theorem besselJ_positiveZeros_sturmInterlacing {ν : ℝ} (hν : -1 < ν) (j : ℝ → ℕ → ℝ)
    (hj : ∀ μ : ℝ, j μ 0 = 0 ∧
      ∀ k : ℕ, j μ (k + 1) = sInf {x : ℝ | j μ k < x ∧ Real.besselJ μ x = 0}) :
    StrictMono (j ν) ∧
    (∀ k : ℕ, 1 ≤ k → 0 < j ν k) ∧
    Filter.Tendsto (j ν) Filter.atTop Filter.atTop ∧
    (∀ k : ℕ, 1 ≤ k →
      Real.besselJ ν (j ν k) = 0 ∧ deriv (Real.besselJ ν) (j ν k) ≠ 0) ∧
    (∀ x : ℝ, 0 < x → (Real.besselJ ν x = 0 ↔ ∃ k : ℕ, 1 ≤ k ∧ x = j ν k)) ∧
    (∀ k : ℕ, 1 ≤ k → j ν k < j (ν + 1) k ∧ j (ν + 1) k < j ν (k + 1)) := by
  rcases besselZeroSeq_unique hj with rfl
  exact ⟨strictMono_besselZeroSeq hν, fun _ hk ↦ besselZeroSeq_pos hν hk,
    tendsto_besselZeroSeq_atTop hν,
    fun _ hk ↦ ⟨besselJ_besselZeroSeq hν hk, deriv_besselJ_besselZeroSeq_ne_zero hν hk⟩,
    fun _ hx ↦ besselJ_eq_zero_iff_exists_besselZeroSeq hν hx,
    fun _ hk ↦ besselZeroSeq_interlacing hν _ hk⟩

/-- Sharpness of `ν > -1` in Watson–Sturm interlacing:
at `ν = -1`, `j_{-1, 1} = j_{1, 1} > j_{0, 1}`. -/
theorem besselJ_interlacing_sharp_neg_one (j : ℝ → ℕ → ℝ)
    (hj : ∀ μ : ℝ, j μ 0 = 0 ∧
      ∀ k : ℕ, j μ (k + 1) = sInf {x : ℝ | j μ k < x ∧ Real.besselJ μ x = 0}) :
    ¬ j (-1) 1 < j (-1 + 1) 1 := by
  rcases besselZeroSeq_unique hj with rfl
  have heq_set : {x : ℝ | besselZeroSeq (-1) 0 < x ∧ Real.besselJ (-1) x = 0} =
      {x : ℝ | besselZeroSeq 1 0 < x ∧ Real.besselJ 1 x = 0} := by
    ext x; simp only [mem_ofPred_eq, besselZeroSeq_zero]
    rw [show Real.besselJ (-1) x = -Real.besselJ 1 x by simpa using realBesselJ_neg_int 1 x,
      neg_eq_zero]
  have h1 : besselZeroSeq (-1) 1 = besselZeroSeq 1 1 := by
    rw [besselZeroSeq_succ, besselZeroSeq_succ, heq_set]
  have h01 : besselZeroSeq 0 1 < besselZeroSeq 1 1 := by
    simpa using (besselZeroSeq_interlacing (ν := 0) (by norm_num) 1 le_rfl).1
  rw [h1, show (-1 : ℝ) + 1 = 0 by ring]; linarith

/-! ### Section 4: Lommel's Indefinite Integrals and Weighted Orthogonality for All `ν > -1` -/

private theorem hasDerivAt_besselJ_add_one_rec (ν : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (Real.besselJ (ν + 1))
      (Real.besselJ ν u - ((ν + 1) / u) * Real.besselJ (ν + 1) u) u := by
  refine (hasDerivAt_realBesselJ_div (ν + 1) hu).congr_deriv ?_
  have hrec := realBesselJ_two_mul_self (ν + 1) u
  rw [add_sub_cancel_right] at hrec ⊢; field_simp [hu.ne']; linear_combination hrec

private theorem hasDerivAt_besselJ_mul (ν α : ℝ) {r : ℝ} (hr : 0 < r) (hα : 0 < α) :
    HasDerivAt (fun x : ℝ ↦ Real.besselJ ν (α * x))
      ((ν / r) * Real.besselJ ν (α * r) - α * Real.besselJ (ν + 1) (α * r)) r := by
  refine ((hasDerivAt_realBesselJ ν (mul_pos hα hr)).comp r
    (by simpa using (hasDerivAt_id r).const_mul α)).congr_deriv ?_
  field_simp [hα.ne', hr.ne']

private theorem hasDerivAt_besselJ_add_one_mul (ν α : ℝ) {r : ℝ} (hr : 0 < r) (hα : 0 < α) :
    HasDerivAt (fun x : ℝ ↦ Real.besselJ (ν + 1) (α * x))
      (α * Real.besselJ ν (α * r) - ((ν + 1) / r) * Real.besselJ (ν + 1) (α * r)) r := by
  refine ((hasDerivAt_besselJ_add_one_rec ν (mul_pos hα hr)).comp r
    (by simpa using (hasDerivAt_id r).const_mul α)).congr_deriv ?_
  field_simp [hα.ne', hr.ne']

private theorem hasDerivAt_mul_besselJ_add_one_mul_besselJ (ν α β : ℝ) {r : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β) :
    HasDerivAt (fun x : ℝ ↦ x * Real.besselJ (ν + 1) (α * x) * Real.besselJ ν (β * x))
      (α * r * Real.besselJ ν (α * r) * Real.besselJ ν (β * r) -
        β * r * Real.besselJ (ν + 1) (α * r) * Real.besselJ (ν + 1) (β * r)) r := by
  refine (((hasDerivAt_id' r).mul (hasDerivAt_besselJ_add_one_mul ν α hr hα)).mul
    (hasDerivAt_besselJ_mul ν β hr hβ)).congr_deriv ?_
  simp only [Pi.mul_apply]; field_simp [hr.ne']; ring

/-- Lommel's cross-product antiderivative identity on `(0, ∞)`. -/
theorem hasDerivAt_lommel_cross (ν α β : ℝ) {r : ℝ} (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β) :
    HasDerivAt
      (fun x : ℝ ↦ x * (α * Real.besselJ (ν + 1) (α * x) * Real.besselJ ν (β * x) -
        β * Real.besselJ ν (α * x) * Real.besselJ (ν + 1) (β * x)))
      ((α ^ 2 - β ^ 2) * (r * Real.besselJ ν (α * r) * Real.besselJ ν (β * r))) r :=
  ((((hasDerivAt_mul_besselJ_add_one_mul_besselJ ν α β hr hα hβ).const_mul α).sub
    ((hasDerivAt_mul_besselJ_add_one_mul_besselJ ν β α hr hβ hα).const_mul β)
    ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      simp only [Pi.sub_apply]; ring)).congr_deriv (by ring)

/-- Lommel's diagonal (square) antiderivative identity on `(0, ∞)`. -/
theorem hasDerivAt_lommel_sq (ν α : ℝ) {r : ℝ} (hr : 0 < r) (hα : 0 < α) :
    HasDerivAt
      (fun x : ℝ ↦ (1 / 2) * (x ^ 2 * Real.besselJ ν (α * x) ^ 2 +
        x ^ 2 * Real.besselJ (ν + 1) (α * x) ^ 2 -
        (2 * ν / α) * x * Real.besselJ ν (α * x) * Real.besselJ (ν + 1) (α * x)))
      (r * Real.besselJ ν (α * r) ^ 2) r := by
  have hx2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have hcomb := (((hx2.mul ((hasDerivAt_besselJ_mul ν α hr hα).pow 2)).add
    (hx2.mul ((hasDerivAt_besselJ_add_one_mul ν α hr hα).pow 2))).sub
    ((hasDerivAt_mul_besselJ_add_one_mul_besselJ ν α α hr hα hα).const_mul (2 * ν / α))).const_mul
    (1 / 2 : ℝ)
  refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; ring)).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hr.ne', hα.ne']; ring

private theorem continuousOn_besselJ_mul_Ioi (ν α : ℝ) (hα : 0 < α) :
    ContinuousOn (fun x : ℝ ↦ Real.besselJ ν (α * x)) (Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_besselJ_mul ν α hx hα).continuousAt.continuousWithinAt

/-- Lommel's exact cross-product integral on `[a, b]` (`a, b > 0`). -/
theorem lommel_indefinite_integral_cross (ν α β : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) :
    (α ^ 2 - β ^ 2) * ∫ x in a..b, x * Real.besselJ ν (α * x) * Real.besselJ ν (β * x) =
      b * (α * Real.besselJ (ν + 1) (α * b) * Real.besselJ ν (β * b) -
        β * Real.besselJ ν (α * b) * Real.besselJ (ν + 1) (β * b)) -
      a * (α * Real.besselJ (ν + 1) (α * a) * Real.besselJ ν (β * a) -
        β * Real.besselJ ν (α * a) * Real.besselJ (ν + 1) (β * a)) := by
  have hsub : uIcc a b ⊆ Ioi (0 : ℝ) := fun _ hx ↦ lt_of_lt_of_le (lt_min ha hb) hx.1
  have hcont : ContinuousOn (fun x : ℝ ↦ (α ^ 2 - β ^ 2) *
      (x * Real.besselJ ν (α * x) * Real.besselJ ν (β * x))) (uIcc a b) :=
    continuousOn_const.mul ((continuousOn_id.mul ((continuousOn_besselJ_mul_Ioi ν α hα).mono
      hsub)).mul ((continuousOn_besselJ_mul_Ioi ν β hβ).mono hsub))
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hx ↦ hasDerivAt_lommel_cross ν α β (hsub hx) hα hβ) hcont.intervalIntegrable

/-- Lommel's exact square integral on `[a, b]` (`a, b > 0`). -/
theorem lommel_indefinite_integral_sq (ν α : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) :
    ∫ x in a..b, x * Real.besselJ ν (α * x) ^ 2 =
      (1 / 2) * (b ^ 2 * Real.besselJ ν (α * b) ^ 2 + b ^ 2 * Real.besselJ (ν + 1) (α * b) ^ 2 -
        (2 * ν / α) * b * Real.besselJ ν (α * b) * Real.besselJ (ν + 1) (α * b)) -
      (1 / 2) * (a ^ 2 * Real.besselJ ν (α * a) ^ 2 + a ^ 2 * Real.besselJ (ν + 1) (α * a) ^ 2 -
        (2 * ν / α) * a * Real.besselJ ν (α * a) * Real.besselJ (ν + 1) (α * a)) := by
  have hsub : uIcc a b ⊆ Ioi (0 : ℝ) := fun _ hx ↦ lt_of_lt_of_le (lt_min ha hb) hx.1
  have hcont : ContinuousOn (fun x : ℝ ↦ x * Real.besselJ ν (α * x) ^ 2) (uIcc a b) :=
    continuousOn_id.mul (((continuousOn_besselJ_mul_Ioi ν α hα).mono hsub).pow 2)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hx ↦ hasDerivAt_lommel_sq ν α (hsub hx) hα) hcont.intervalIntegrable

private lemma besselJ_mul_eq_rpow_factor (ν α : ℝ) {x : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.besselJ ν (α * x) = (α / 2) ^ ν * x ^ ν * besselJReduced ν (α * x) := by
  rw [Real.besselJ_eq_rpow_mul, besselJReduced,
    show α * x / 2 = (α / 2) * x by ring, Real.mul_rpow (by positivity) hx.le]

private theorem intervalIntegrable_lommel_integrand {ν α β R : ℝ}
    (hν : -1 < ν) (hα : 0 < α) (hβ : 0 < β) (hR : 0 < R) :
    IntervalIntegrable (fun x : ℝ ↦ x * Real.besselJ ν (α * x) * Real.besselJ ν (β * x))
      MeasureTheory.volume 0 R := by
  have hcont : Continuous (fun x : ℝ ↦ ((α / 2) ^ ν * (β / 2) ^ ν) *
      (besselJReduced ν (α * x) * besselJReduced ν (β * x))) :=
    continuous_const.mul (((continuous_besselJReduced ν).comp (continuous_const.mul continuous_id)
      ).mul ((continuous_besselJReduced ν).comp (continuous_const.mul continuous_id)))
  refine ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 2 * ν + 1)
    ).mul_continuousOn hcont.continuousOn).congr fun x hx ↦ ?_
  rw [uIoc_of_le hR.le] at hx
  rw [besselJ_mul_eq_rpow_factor ν α hx.1 hα, besselJ_mul_eq_rpow_factor ν β hx.1 hβ,
    show x ^ (2 * ν + 1) = x * x ^ ν * x ^ ν by
      rw [show 2 * ν + 1 = ν + ν + 1 by ring, Real.rpow_add hx.1, Real.rpow_add hx.1,
        Real.rpow_one]; ring]; ring

private theorem tendsto_rpow_mul_besselJ_prod_zero {ν₁ ν₂ p α β : ℝ}
    (hexp : 0 < p + ν₁ + ν₂) (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun x : ℝ ↦ x ^ p * Real.besselJ ν₁ (α * x) * Real.besselJ ν₂ (β * x))
      (𝓝[>] 0) (𝓝 0) := by
  have hev : (fun x : ℝ ↦ x ^ p * Real.besselJ ν₁ (α * x) * Real.besselJ ν₂ (β * x)) =ᶠ[𝓝[>] 0]
      fun x : ℝ ↦ x ^ (p + ν₁ + ν₂) * (((α / 2) ^ ν₁ * (β / 2) ^ ν₂) *
        (besselJReduced ν₁ (α * x) * besselJReduced ν₂ (β * x))) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [besselJ_mul_eq_rpow_factor ν₁ α hx hα, besselJ_mul_eq_rpow_factor ν₂ β hx hβ,
      Real.rpow_add hx, Real.rpow_add hx]; ring
  refine Filter.Tendsto.congr' hev.symm ?_
  have h1 : Tendsto (fun x : ℝ ↦ x ^ (p + ν₁ + ν₂)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hexp.ne'] using (Real.continuousAt_rpow_const 0 (p + ν₁ + ν₂)
      (Or.inr hexp.le)).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Continuous (fun x : ℝ ↦ ((α / 2) ^ ν₁ * (β / 2) ^ ν₂) *
      (besselJReduced ν₁ (α * x) * besselJReduced ν₂ (β * x))) :=
    continuous_const.mul (((continuous_besselJReduced ν₁).comp (continuous_const.mul continuous_id)
      ).mul ((continuous_besselJReduced ν₂).comp (continuous_const.mul continuous_id)))
  simpa using h1.mul ((h2.tendsto 0).mono_left nhdsWithin_le_nhds)

private theorem tendsto_intervalIntegral_right_at_zero {f : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hf : IntervalIntegrable f MeasureTheory.volume 0 R) :
    Tendsto (fun a : ℝ ↦ ∫ x in a..R, f x) (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..R, f x)) := by
  have hev : (fun a : ℝ ↦ ∫ x in a..R, f x) =ᶠ[𝓝[>] 0]
      fun a : ℝ ↦ (∫ x in (0 : ℝ)..R, f x) - (∫ x in (0 : ℝ)..a, f x) := by
    filter_upwards [Ioo_mem_nhdsGT hR] with a ha
    have ha_mem : a ∈ uIcc 0 R := by rw [uIcc_of_le hR.le]; exact ⟨ha.1.le, ha.2.le⟩
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hf.mono_set (uIcc_subset_uIcc_left ha_mem)) (hf.mono_set (uIcc_subset_uIcc_right ha_mem))]
  refine Filter.Tendsto.congr' hev.symm ?_
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[uIcc 0 R] (0 : ℝ) := nhdsWithin_le_iff.mpr <| by
    filter_upwards [Ioo_mem_nhdsGT hR] with a ha using
      by rw [uIcc_of_le hR.le]; exact ⟨ha.1.le, ha.2.le⟩
  have ht0 : Tendsto (fun a : ℝ ↦ ∫ x in (0 : ℝ)..a, f x) (𝓝[>] 0) (𝓝 0) := by
    simpa [intervalIntegral.integral_same] using
      (intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc 0
        left_mem_uIcc).mono_left hle
  simpa using tendsto_const_nhds.sub ht0

/-- Lommel's exact cross-product integral on `[0, R]` for all `ν > -1`, `α, β, R > 0`. -/
theorem lommel_integral_zero_R_cross {ν α β R : ℝ}
    (hν : -1 < ν) (hα : 0 < α) (hβ : 0 < β) (hR : 0 < R) :
    (α ^ 2 - β ^ 2) * ∫ x in (0 : ℝ)..R, x * Real.besselJ ν (α * x) * Real.besselJ ν (β * x) =
      R * (α * Real.besselJ (ν + 1) (α * R) * Real.besselJ ν (β * R) -
        β * Real.besselJ ν (α * R) * Real.besselJ (ν + 1) (β * R)) := by
  have hLHS := (tendsto_intervalIntegral_right_at_zero hR
    (intervalIntegrable_lommel_integrand hν hα hβ hR)).const_mul (α ^ 2 - β ^ 2)
  have hT1 : Tendsto (fun a : ℝ ↦ a * Real.besselJ (ν + 1) (α * a) * Real.besselJ ν (β * a))
      (𝓝[>] 0) (𝓝 0) := by simpa [Real.rpow_one] using
    tendsto_rpow_mul_besselJ_prod_zero (ν₁ := ν + 1) (ν₂ := ν) (p := 1) (by linarith) hα hβ
  have hT2 : Tendsto (fun a : ℝ ↦ a * Real.besselJ ν (α * a) * Real.besselJ (ν + 1) (β * a))
      (𝓝[>] 0) (𝓝 0) := by simpa [Real.rpow_one] using
    tendsto_rpow_mul_besselJ_prod_zero (ν₁ := ν) (ν₂ := ν + 1) (p := 1) (by linarith) hα hβ
  have hFa : Tendsto (fun a : ℝ ↦ a * (α * Real.besselJ (ν + 1) (α * a) * Real.besselJ ν (β * a) -
      β * Real.besselJ ν (α * a) * Real.besselJ (ν + 1) (β * a))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hT1.const_mul α).sub (hT2.const_mul β)).congr'
      (Eventually.of_forall fun _ ↦ by ring)
  refine tendsto_nhds_unique (hLHS.congr' ?_)
    (by simpa only [sub_zero] using tendsto_const_nhds.sub hFa)
  filter_upwards [self_mem_nhdsWithin] with a ha using
    lommel_indefinite_integral_cross ν α β ha hR hα hβ

/-- Lommel's exact square integral on `[0, R]` for all `ν > -1`, `α, R > 0`. -/
theorem lommel_integral_zero_R_sq {ν α R : ℝ} (hν : -1 < ν) (hα : 0 < α) (hR : 0 < R) :
    ∫ x in (0 : ℝ)..R, x * Real.besselJ ν (α * x) ^ 2 =
      (1 / 2) * (R ^ 2 * Real.besselJ ν (α * R) ^ 2 + R ^ 2 * Real.besselJ (ν + 1) (α * R) ^ 2 -
        (2 * ν / α) * R * Real.besselJ ν (α * R) * Real.besselJ (ν + 1) (α * R)) := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ x * Real.besselJ ν (α * x) ^ 2)
      MeasureTheory.volume 0 R := by
    simpa [sq, mul_assoc] using intervalIntegrable_lommel_integrand hν hα hα hR
  have hGa : Tendsto (fun a : ℝ ↦ (1 / 2) * (a ^ 2 * Real.besselJ ν (α * a) ^ 2 +
      a ^ 2 * Real.besselJ (ν + 1) (α * a) ^ 2 -
      (2 * ν / α) * a * Real.besselJ ν (α * a) * Real.besselJ (ν + 1) (α * a)))
      (𝓝[>] 0) (𝓝 0) := by
    have hT1 : Tendsto (fun a : ℝ ↦ a ^ 2 * Real.besselJ ν (α * a) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.rpow_two, sq, mul_assoc] using
        tendsto_rpow_mul_besselJ_prod_zero (ν₁ := ν) (ν₂ := ν) (p := 2) (by linarith) hα hα
    have hT2 : Tendsto (fun a : ℝ ↦ a ^ 2 * Real.besselJ (ν + 1) (α * a) ^ 2)
        (𝓝[>] 0) (𝓝 0) := by simpa [Real.rpow_two, sq, mul_assoc] using
      tendsto_rpow_mul_besselJ_prod_zero (ν₁ := ν + 1) (ν₂ := ν + 1) (p := 2) (by linarith) hα hα
    have hT3 : Tendsto (fun a : ℝ ↦ a * Real.besselJ ν (α * a) * Real.besselJ (ν + 1) (α * a))
        (𝓝[>] 0) (𝓝 0) := by simpa [Real.rpow_one] using
      tendsto_rpow_mul_besselJ_prod_zero (ν₁ := ν) (ν₂ := ν + 1) (p := 1) (by linarith) hα hα
    simpa using (((hT1.add hT2).sub (hT3.const_mul (2 * ν / α))).const_mul (1 / 2 : ℝ)).congr'
      (Eventually.of_forall fun _ ↦ by ring)
  refine tendsto_nhds_unique ((tendsto_intervalIntegral_right_at_zero hR hint).congr' ?_)
    (by simpa only [sub_zero] using tendsto_const_nhds.sub hGa)
  filter_upwards [self_mem_nhdsWithin] with a ha using
    lommel_indefinite_integral_sq ν α ha hR hα

/-- Headline Lommel weighted orthogonality theorem for ALL real orders `ν > -1` and any
positive zeros `α, β > 0` of `Real.besselJ ν`:
`∫₀¹ x J_ν(α x) J_ν(β x) dx = δ_{α,β} J_{ν+1}(α)² / 2`. -/
theorem besselJ_lommel_weighted_orthogonality {ν α β : ℝ} (hν : -1 < ν)
    (hα : 0 < α) (hβ : 0 < β) (hzα : Real.besselJ ν α = 0) (hzβ : Real.besselJ ν β = 0) :
    ∫ x in (0 : ℝ)..1, x * Real.besselJ ν (α * x) * Real.besselJ ν (β * x) =
      if α = β then Real.besselJ (ν + 1) α ^ 2 / 2 else 0 := by
  split_ifs with hab
  · subst hab; rw [show (fun x : ℝ ↦ x * Real.besselJ ν (α * x) * Real.besselJ ν (α * x)) =
      fun x ↦ x * Real.besselJ ν (α * x) ^ 2 by ext x; ring,
      lommel_integral_zero_R_sq hν hα zero_lt_one]; simp [hzα]; ring
  · have hsq : α ^ 2 - β ^ 2 ≠ 0 := by
      rw [sq_sub_sq]; exact mul_ne_zero (by linarith) (sub_ne_zero.mpr hab)
    have hcross := lommel_integral_zero_R_cross hν hα hβ zero_lt_one
    simp only [mul_one, hzα, hzβ, mul_zero, zero_mul, sub_self] at hcross
    exact (mul_eq_zero.mp hcross).resolve_left hsq

/-- Sequence-indexed Lommel weighted orthogonality on `[0, 1]` for any strictly increasing
sequence of positive zeros of `Real.besselJ ν` (`ν > -1`). -/
theorem besselJ_lommel_weighted_orthogonality_seq {ν : ℝ} (hν : -1 < ν)
    {j : ℕ → ℝ} (hmono : StrictMono j) (hpos : ∀ k : ℕ, 1 ≤ k → 0 < j k)
    (hzero : ∀ k : ℕ, 1 ≤ k → Real.besselJ ν (j k) = 0) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..1, x * Real.besselJ ν (j m * x) * Real.besselJ ν (j n * x) =
      if m = n then Real.besselJ (ν + 1) (j n) ^ 2 / 2 else 0 := by
  rw [besselJ_lommel_weighted_orthogonality hν (hpos m hm) (hpos n hn) (hzero m hm) (hzero n hn)]
  by_cases hmn : m = n
  · subst hmn; simp
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd (hmono.injective heq) hmn,
      ite_eq_right_iff.mpr fun heq ↦ absurd heq hmn]

/-! ### Section 5: Concrete Non-Vacuity and Special-Order Witnesses -/

/-- Unconditional non-vacuity witness for negative-order (`ν = -1 / 2`) Lommel orthogonality. -/
theorem lommel_orthogonality_witness_neg_one_half :
    ∃ α β : ℝ, 0 < α ∧ α < β ∧ Real.besselJ (-1 / 2) α = 0 ∧ Real.besselJ (-1 / 2) β = 0 ∧
      ∫ x in (0 : ℝ)..1, x * Real.besselJ (-1 / 2) (α * x) * Real.besselJ (-1 / 2) (β * x) = 0 ∧
      ∫ x in (0 : ℝ)..1, x * Real.besselJ (-1 / 2) (α * x) ^ 2 =
        Real.besselJ (1 / 2) α ^ 2 / 2 := by
  obtain ⟨j, hj⟩ := besselJ_zero_sequence_exists
  obtain ⟨hmono, hpos, _, hzero, _, _⟩ :=
    besselJ_positiveZeros_sturmInterlacing (ν := (-1 / 2 : ℝ)) (by norm_num) j hj
  have h1 := hzero 1 le_rfl; have h2 := hzero 2 (by norm_num)
  have hcross := besselJ_lommel_weighted_orthogonality (ν := (-1 / 2 : ℝ)) (by norm_num)
    (hpos 1 le_rfl) (hpos 2 (by norm_num)) h1.1 h2.1
  have hsq := besselJ_lommel_weighted_orthogonality (ν := (-1 / 2 : ℝ)) (by norm_num)
    (hpos 1 le_rfl) (hpos 1 le_rfl) h1.1 h1.1
  have hlt : j (-1 / 2) 1 < j (-1 / 2) 2 := hmono (by norm_num)
  rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hlt.ne] at hcross
  simp only [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ↓reduceIte] at hsq
  refine ⟨j (-1 / 2) 1, j (-1 / 2) 2, hpos 1 le_rfl, hlt, h1.1, h2.1, hcross,
    by simpa [sq, mul_assoc] using hsq⟩

/-- Concrete Wronskian witness at `ν = 1 / 2` on `(0, ∞)` via `TauCeti.scalarWronskian`. -/
theorem besselWronskian_witness_one_half {x : ℝ} (hx : 0 < x) :
    TauCeti.scalarWronskian (Real.besselJ (1 / 2)) (deriv (Real.besselJ (1 / 2)))
      (Real.besselJ (-1 / 2)) (deriv (Real.besselJ (-1 / 2))) x = -2 / (Real.pi * x) ∧
    TauCeti.scalarWronskian (Real.besselJ (1 / 2)) (deriv (Real.besselJ (1 / 2)))
      (fun t ↦ (Real.cos (Real.pi * (1 / 2 : ℝ)) * Real.besselJ (1 / 2) t -
        Real.besselJ (-1 / 2) t) / Real.sin (Real.pi * (1 / 2 : ℝ)))
      (deriv fun t ↦ (Real.cos (Real.pi * (1 / 2 : ℝ)) * Real.besselJ (1 / 2) t -
        Real.besselJ (-1 / 2) t) / Real.sin (Real.pi * (1 / 2 : ℝ))) x = 2 / (Real.pi * x) := by
  have hsin : Real.sin (Real.pi * (1 / 2 : ℝ)) ≠ 0 := by
    rw [mul_one_div, Real.sin_pi_div_two]; norm_num
  refine ⟨?_, by
    simpa only [show -(1 / 2 : ℝ) = -1 / 2 by ring] using
      real_scalarWronskian_besselJ_weberNonInt hsin hx⟩
  have h := real_scalarWronskian_besselJ_neg (1 / 2 : ℝ) hx
  rwa [mul_one_div, Real.sin_pi_div_two, mul_one, show -(1 / 2 : ℝ) = -1 / 2 by ring] at h

end Analysis.CylindricalBesselLommel

end
