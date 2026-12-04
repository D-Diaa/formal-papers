module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Whittaker Confluent Hypergeometric Functions `M_{κ,μ}` and `W_{κ,μ}`

Complex analytic theory of Whittaker's confluent hypergeometric functions
`Complex.Whittaker.whittakerM` ($M_{\kappa,\mu}$) and `Complex.Whittaker.whittakerW`
($W_{\kappa,\mu}$) via Kummer connection formulas on `ℂ` and `Complex.slitPlane`:
parameter-reflection symmetry, origin and exponential specializations, holomorphicity,
derivatives, Whittaker's ODE, small-argument ray asymptotics, Abel–Liouville Wronskians,
`ℂ`-linear independence, and concrete non-vacuity and sharpness witnesses under standard axioms.
-/

public section

noncomputable section

open Filter
open scoped Nat Topology

namespace Complex.Whittaker

/-! ### 1. Definitions and Elementary Evaluations -/

/-- Whittaker's confluent hypergeometric function of the first kind:
`M_{κ,μ}(z) = exp (-z / 2) * z ^ (μ + 1 / 2) * kummerM (μ - κ + 1 / 2) (1 + 2 * μ) z`. -/
def whittakerM (κ μ z : ℂ) : ℂ :=
  exp (-z / 2) * z ^ (μ + 1 / 2) * kummerM (μ - κ + 1 / 2) (1 + 2 * μ) z

/-- Function-level definitional expansion of `Complex.Whittaker.whittakerM`. -/
theorem whittakerM_def (κ μ : ℂ) :
    whittakerM κ μ = fun z ↦
      exp (-z / 2) * z ^ (μ + 1 / 2) * kummerM (μ - κ + 1 / 2) (1 + 2 * μ) z := by rfl

/-- Pointwise evaluation of `Complex.Whittaker.whittakerM`. -/
theorem whittakerM_apply (κ μ z : ℂ) :
    whittakerM κ μ z =
      exp (-z / 2) * z ^ (μ + 1 / 2) * kummerM (μ - κ + 1 / 2) (1 + 2 * μ) z := by rfl

/-- Whittaker's confluent hypergeometric function of the second kind:
`W_{κ,μ}(z) = Γ(-2μ) / Γ(1/2 - μ - κ) * M_{κ,μ}(z) + Γ(2μ) / Γ(1/2 + μ - κ) * M_{κ,-μ}(z)`. -/
def whittakerW (κ μ z : ℂ) : ℂ :=
  Gamma (-2 * μ) / Gamma (1 / 2 - μ - κ) * whittakerM κ μ z +
    Gamma (2 * μ) / Gamma (1 / 2 + μ - κ) * whittakerM κ (-μ) z

/-- Function-level definitional expansion of `Complex.Whittaker.whittakerW`. -/
theorem whittakerW_def (κ μ : ℂ) :
    whittakerW κ μ = fun z ↦
      Gamma (-2 * μ) / Gamma (1 / 2 - μ - κ) * whittakerM κ μ z +
        Gamma (2 * μ) / Gamma (1 / 2 + μ - κ) * whittakerM κ (-μ) z := by rfl

/-- Pointwise evaluation of `Complex.Whittaker.whittakerW`. -/
theorem whittakerW_apply (κ μ z : ℂ) :
    whittakerW κ μ z =
      Gamma (-2 * μ) / Gamma (1 / 2 - μ - κ) * whittakerM κ μ z +
        Gamma (2 * μ) / Gamma (1 / 2 + μ - κ) * whittakerM κ (-μ) z := by rfl

/-- Parameter-reflection symmetry
`Complex.Whittaker.whittakerW κ (-μ) z = Complex.Whittaker.whittakerW κ μ z`. -/
theorem whittakerW_symm (κ μ z : ℂ) : whittakerW κ (-μ) z = whittakerW κ μ z := by
  simp only [whittakerW_apply, mul_neg, neg_neg, sub_neg_eq_add]; rw [add_comm]; ring_nf

/-- Origin vanishing `Complex.Whittaker.whittakerM κ μ 0 = 0` when `μ + 1 / 2 ≠ 0`. -/
theorem whittakerM_zero_right (κ : ℂ) {μ : ℂ} (hμ : μ + 1 / 2 ≠ 0) : whittakerM κ μ 0 = 0 := by
  rw [whittakerM_apply, zero_cpow hμ, mul_zero, zero_mul]

/-- Origin evaluation `Complex.Whittaker.whittakerM κ (-1 / 2) 0 = 1`. -/
@[simp, grind =]
theorem whittakerM_neg_half_zero_right (κ : ℂ) : whittakerM κ (-1 / 2) 0 = 1 := by
  rw [whittakerM_apply, neg_zero, zero_div, exp_zero, one_mul,
    show (-1 / 2 : ℂ) + 1 / 2 = 0 by ring, cpow_zero, kummerM_zero_right, mul_one]

/-- Exponential specialization `M_{μ + 1/2, μ}(z) = exp (-z / 2) * z ^ (μ + 1 / 2)`. -/
theorem whittakerM_add_half_left (μ z : ℂ) :
    whittakerM (μ + 1 / 2) μ z = exp (-z / 2) * z ^ (μ + 1 / 2) := by
  rw [whittakerM_apply, show μ - (μ + 1 / 2) + 1 / 2 = 0 by ring, kummerM_zero_left, mul_one]

/-- Exponential specialization `M_{-(μ + 1/2), μ}(z) = exp (z / 2) * z ^ (μ + 1 / 2)`
whenever `1 + 2 * μ + n ≠ 0` for all `n : ℕ`. -/
theorem whittakerM_neg_add_half_left {μ : ℂ} (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0) (z : ℂ) :
    whittakerM (-(μ + 1 / 2)) μ z = exp (z / 2) * z ^ (μ + 1 / 2) := by
  rw [whittakerM_apply, show μ - -(μ + 1 / 2) + 1 / 2 = 1 + 2 * μ by ring, kummerM_self hμ z,
    mul_right_comm, ← exp_add, show -z / 2 + z = z / 2 by ring]

/-- Exponential specialization `W_{μ + 1/2, μ}(z) = exp (-z / 2) * z ^ (μ + 1 / 2)` whenever
`-2 * μ + n ≠ 0` for all `n : ℕ`. -/
theorem whittakerW_add_half_left {μ : ℂ} (hμ : ∀ n : ℕ, -2 * μ + n ≠ 0) (z : ℂ) :
    whittakerW (μ + 1 / 2) μ z = exp (-z / 2) * z ^ (μ + 1 / 2) := by
  have hΓ : Gamma (-2 * μ) ≠ 0 := Gamma_ne_zero fun k hk ↦ hμ k (by linear_combination hk)
  rw [whittakerW_apply, show 1 / 2 - μ - (μ + 1 / 2) = -2 * μ by ring,
    show 1 / 2 + μ - (μ + 1 / 2) = 0 by ring, Gamma_zero, div_zero, zero_mul, add_zero,
    div_self hΓ, one_mul, whittakerM_add_half_left]

/-! ### 2. Analyticity, Derivatives, and Whittaker's Differential Equation -/

private lemma add_nat_ne_zero_of_two_mul_ne_int {μ : ℂ} (hμ : ∀ k : ℤ, 2 * μ ≠ k) (n : ℕ) :
    1 + 2 * μ + n ≠ 0 := fun h ↦ hμ (-(n + 1 : ℤ)) (by push_cast; linear_combination h)

private lemma add_nat_ne_zero_neg_of_two_mul_ne_int {μ : ℂ} (hμ : ∀ k : ℤ, 2 * μ ≠ k)
    (n : ℕ) : 1 + 2 * (-μ) + n ≠ 0 :=
  fun h ↦ hμ ((n + 1 : ℤ)) (by push_cast; linear_combination -h)

private lemma hasDerivAt_exp_neg_div_two (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ exp (-w / 2)) (exp (-z / 2) * (-1 / 2)) z := by
  have h : (fun w : ℂ ↦ exp (-w / 2)) = fun w : ℂ ↦ exp (w * (-1 / 2)) := by
    ext w; congr 1; ring
  rw [h, show -z / 2 = z * (-1 / 2) by ring]
  simpa only [id_eq, one_mul] using ((hasDerivAt_id z).mul_const (-1 / 2 : ℂ)).cexp

/-- `Complex.Whittaker.whittakerM κ μ` is analytic on `Complex.slitPlane` whenever
`1 + 2 * μ + n ≠ 0` for all `n : ℕ`. -/
theorem analyticOnNhd_whittakerM (κ : ℂ) {μ : ℂ} (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0) :
    AnalyticOnNhd ℂ (whittakerM κ μ) slitPlane := fun z hz ↦ by
  rw [whittakerM_def]
  exact (((analyticAt_id.neg.div analyticAt_const two_ne_zero).cexp).mul
    (analyticAt_id.cpow analyticAt_const hz)).mul
    (analyticOnNhd_kummerM (μ - κ + 1 / 2) hμ z (Set.mem_univ z))

/-- `Complex.Whittaker.whittakerM κ μ` is differentiable on `Complex.slitPlane` whenever
`1 + 2 * μ + n ≠ 0` for all `n : ℕ`. -/
theorem differentiableOn_whittakerM (κ : ℂ) {μ : ℂ} (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0) :
    DifferentiableOn ℂ (whittakerM κ μ) slitPlane :=
  (analyticOnNhd_whittakerM κ hμ).differentiableOn

/-- `Complex.Whittaker.whittakerW κ μ` is analytic on `Complex.slitPlane` whenever
`2 * μ ≠ k` for all `k : ℤ`. -/
theorem analyticOnNhd_whittakerW (κ : ℂ) {μ : ℂ} (hμ : ∀ k : ℤ, 2 * μ ≠ k) :
    AnalyticOnNhd ℂ (whittakerW κ μ) slitPlane := fun z hz ↦ by
  rw [whittakerW_def]
  exact (analyticAt_const.mul
      (analyticOnNhd_whittakerM κ (add_nat_ne_zero_of_two_mul_ne_int hμ) z hz)).add
    (analyticAt_const.mul
      (analyticOnNhd_whittakerM κ (add_nat_ne_zero_neg_of_two_mul_ne_int hμ) z hz))

/-- `Complex.Whittaker.whittakerW κ μ` is differentiable on `Complex.slitPlane` whenever
`2 * μ ≠ k` for all `k : ℤ`. -/
theorem differentiableOn_whittakerW (κ : ℂ) {μ : ℂ} (hμ : ∀ k : ℤ, 2 * μ ≠ k) :
    DifferentiableOn ℂ (whittakerW κ μ) slitPlane :=
  (analyticOnNhd_whittakerW κ hμ).differentiableOn

/-- First derivative of `Complex.Whittaker.whittakerM κ μ` at `z ∈ Complex.slitPlane` in
`HasDerivAt` form, when `1 + 2 * μ + n ≠ 0` for all `n : ℕ`. -/
theorem hasDerivAt_whittakerM (κ : ℂ) {μ : ℂ} (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0)
    {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (whittakerM κ μ)
      (exp (-z / 2) * ((-1 / 2 * z ^ (μ + 1 / 2) + (μ + 1 / 2) * z ^ (μ - 1 / 2)) *
        kummerM (μ - κ + 1 / 2) (1 + 2 * μ) z +
        z ^ (μ + 1 / 2) * ((μ - κ + 1 / 2) / (1 + 2 * μ) *
          kummerM (μ - κ + 3 / 2) (2 + 2 * μ) z))) z := by
  rw [whittakerM_def]
  have hp : HasDerivAt (fun w : ℂ ↦ w ^ (μ + 1 / 2)) ((μ + 1 / 2) * z ^ (μ - 1 / 2)) z := by
    simpa only [show μ + 1 / 2 - 1 = μ - 1 / 2 by ring] using
      (hasStrictDerivAt_cpow_const (x := z) (c := μ + 1 / 2) hz).hasDerivAt
  have hk : HasDerivAt (kummerM (μ - κ + 1 / 2) (1 + 2 * μ))
      ((μ - κ + 1 / 2) / (1 + 2 * μ) * kummerM (μ - κ + 3 / 2) (2 + 2 * μ) z) z := by
    simpa only [show μ - κ + 1 / 2 + 1 = μ - κ + 3 / 2 by ring,
      show 1 + 2 * μ + 1 = 2 + 2 * μ by ring] using
      hasDerivAt_kummerM (μ - κ + 1 / 2) hμ z
  refine (((hasDerivAt_exp_neg_div_two z).mul hp).mul hk).congr_deriv ?_
  simp only [Pi.mul_apply]; ring

/-- Pointwise `deriv` formula for `Complex.Whittaker.whittakerM κ μ` at `z ∈ Complex.slitPlane`
when `1 + 2 * μ + n ≠ 0` for all `n : ℕ`. -/
theorem deriv_whittakerM (κ : ℂ) {μ : ℂ} (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0)
    {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (whittakerM κ μ) z =
      exp (-z / 2) * ((-1 / 2 * z ^ (μ + 1 / 2) + (μ + 1 / 2) * z ^ (μ - 1 / 2)) *
        kummerM (μ - κ + 1 / 2) (1 + 2 * μ) z +
        z ^ (μ + 1 / 2) * ((μ - κ + 1 / 2) / (1 + 2 * μ) *
          kummerM (μ - κ + 3 / 2) (2 + 2 * μ) z)) :=
  (hasDerivAt_whittakerM κ hμ hz).deriv

/-- **Whittaker's differential equation** for `Complex.Whittaker.whittakerM` on
`Complex.slitPlane` when `1 + 2 * μ + n ≠ 0` for all `n : ℕ`. -/
theorem whittakerM_ode (κ : ℂ) {μ : ℂ} (hμ : ∀ n : ℕ, 1 + 2 * μ + n ≠ 0)
    {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv (whittakerM κ μ)) z +
      (-z ^ 2 / 4 + κ * z + 1 / 4 - μ ^ 2) * whittakerM κ μ z = 0 := by
  let a : ℂ := μ - κ + 1 / 2; let b : ℂ := 1 + 2 * μ
  let p : ℂ := μ + 1 / 2; let M : ℂ → ℂ := kummerM a b
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hM_ana : AnalyticAt ℂ M z := analyticOnNhd_kummerM a hμ z (Set.mem_univ z)
  have hderiv_eq : deriv (whittakerM κ μ) =ᶠ[𝓝 z]
      fun w ↦ exp (-w / 2) * ((-1 / 2 * w ^ p + p * w ^ (p - 1)) * M w + w ^ p * deriv M w) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    have hw_pow := (hasStrictDerivAt_cpow_const (x := w) (c := p) hw).hasDerivAt
    have hw_M := (analyticOnNhd_kummerM a hμ w (Set.mem_univ w)).differentiableAt.hasDerivAt
    have hw_prod : HasDerivAt (whittakerM κ μ)
        (exp (-w / 2) * ((-1 / 2 * w ^ p + p * w ^ (p - 1)) * M w + w ^ p * deriv M w)) w := by
      rw [whittakerM_def]
      refine (((hasDerivAt_exp_neg_div_two w).mul hw_pow).mul hw_M).congr_deriv ?_
      simp only [Pi.mul_apply]; ring
    exact hw_prod.deriv
  have hp := (hasStrictDerivAt_cpow_const (x := z) (c := p) hz).hasDerivAt
  have hp1 : HasDerivAt (fun w : ℂ ↦ w ^ (p - 1)) ((p - 1) * z ^ (p - 2)) z := by
    simpa only [show p - 1 - 1 = p - 2 by ring] using
      (hasStrictDerivAt_cpow_const (x := z) (c := p - 1) hz).hasDerivAt
  have hterm1 := ((hp.const_mul (-1 / 2)).add (hp1.const_mul p)).mul
    hM_ana.differentiableAt.hasDerivAt
  have hterm2 := hp.mul hM_ana.deriv.differentiableAt.hasDerivAt
  have hprod : HasDerivAt
      (fun w ↦ exp (-w / 2) * ((-1 / 2 * w ^ p + p * w ^ (p - 1)) * M w + w ^ p * deriv M w))
      (exp (-z / 2) * ((1 / 4 * z ^ p - p * z ^ (p - 1) + p * (p - 1) * z ^ (p - 2)) * M z +
        (-z ^ p + 2 * p * z ^ (p - 1)) * deriv M z + z ^ p * deriv (deriv M) z)) z := by
    refine ((hasDerivAt_exp_neg_div_two z).mul (hterm1.add hterm2)).congr_deriv ?_
    simp only [Pi.add_apply, Pi.mul_apply]; ring
  have hd2 : deriv (deriv (whittakerM κ μ)) z =
      exp (-z / 2) * ((1 / 4 * z ^ p - p * z ^ (p - 1) + p * (p - 1) * z ^ (p - 2)) * M z +
        (-z ^ p + 2 * p * z ^ (p - 1)) * deriv M z + z ^ p * deriv (deriv M) z) := by
    rw [hderiv_eq.deriv_eq, hprod.deriv]
  have hz_p1 : z * z ^ (p - 1) = z ^ p := by
    nth_rw 1 [← cpow_one z]; rw [← cpow_add 1 (p - 1) hz0]; congr 1; ring
  have hz_p2 : z ^ 2 * z ^ (p - 2) = z ^ p := by
    rw [show z ^ 2 = z ^ (2 : ℂ) by rw [← cpow_natCast z 2]; norm_num,
      ← cpow_add 2 (p - 2) hz0]; congr 1; ring
  have hcoeff_M : z ^ 2 * (1 / 4 * z ^ p - p * z ^ (p - 1) + p * (p - 1) * z ^ (p - 2)) +
      (-z ^ 2 / 4 + κ * z + 1 / 4 - μ ^ 2) * z ^ p = -(a * z * z ^ p) := by
    have h1 : p * (p - 1) + (1 / 4 - μ ^ 2) = 0 := by dsimp only [p]; ring
    have h2 : -p + κ = -a := by dsimp only [p, a]; ring
    linear_combination -p * z * hz_p1 + p * (p - 1) * hz_p2 + z ^ p * h1 + z * z ^ p * h2
  have hcoeff_dM : z ^ 2 * (-z ^ p + 2 * p * z ^ (p - 1)) = (b - z) * z * z ^ p := by
    have h1 : 2 * p = b := by dsimp only [p, b]; ring
    linear_combination 2 * p * z * hz_p1 - z * z ^ p * h1
  rw [hd2, whittakerM_apply]
  change z ^ 2 * (exp (-z / 2) * ((1 / 4 * z ^ p - p * z ^ (p - 1) +
        p * (p - 1) * z ^ (p - 2)) * M z +
      (-z ^ p + 2 * p * z ^ (p - 1)) * deriv M z + z ^ p * deriv (deriv M) z)) +
    (-z ^ 2 / 4 + κ * z + 1 / 4 - μ ^ 2) * (exp (-z / 2) * z ^ p * M z) = 0
  linear_combination exp (-z / 2) * z * z ^ p * kummerM_ode a hμ z +
    exp (-z / 2) * M z * hcoeff_M + exp (-z / 2) * deriv M z * hcoeff_dM

/-- **Whittaker's differential equation** for `Complex.Whittaker.whittakerW` on
`Complex.slitPlane` when `2 * μ ≠ k` for all `k : ℤ`. -/
theorem whittakerW_ode (κ : ℂ) {μ : ℂ} (hμ : ∀ k : ℤ, 2 * μ ≠ k)
    {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv (whittakerW κ μ)) z +
      (-z ^ 2 / 4 + κ * z + 1 / 4 - μ ^ 2) * whittakerW κ μ z = 0 := by
  let c₁ : ℂ := Gamma (-2 * μ) / Gamma (1 / 2 - μ - κ)
  let c₂ : ℂ := Gamma (2 * μ) / Gamma (1 / 2 + μ - κ)
  have hμ_pos := add_nat_ne_zero_of_two_mul_ne_int hμ
  have hμ_neg := add_nat_ne_zero_neg_of_two_mul_ne_int hμ
  have hy1 := analyticOnNhd_whittakerM κ hμ_pos; have hy2 := analyticOnNhd_whittakerM κ hμ_neg
  have hderiv_eq : deriv (whittakerW κ μ) =ᶠ[𝓝 z]
      fun w ↦ c₁ * deriv (whittakerM κ μ) w + c₂ * deriv (whittakerM κ (-μ)) w := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    rw [whittakerW_def]
    exact (((hy1 w hw).differentiableAt.hasDerivAt.const_mul c₁).add
      ((hy2 w hw).differentiableAt.hasDerivAt.const_mul c₂)).deriv
  have hd2 : deriv (deriv (whittakerW κ μ)) z =
      c₁ * deriv (deriv (whittakerM κ μ)) z + c₂ * deriv (deriv (whittakerM κ (-μ))) z := by
    have hsum : HasDerivAt
        (fun w ↦ c₁ * deriv (whittakerM κ μ) w + c₂ * deriv (whittakerM κ (-μ)) w)
        (c₁ * deriv (deriv (whittakerM κ μ)) z +
          c₂ * deriv (deriv (whittakerM κ (-μ))) z) z :=
      ((hy1 z hz).deriv.differentiableAt.hasDerivAt.const_mul c₁).add
        ((hy2 z hz).deriv.differentiableAt.hasDerivAt.const_mul c₂)
    rw [hderiv_eq.deriv_eq, hsum.deriv]
  have hode2 := whittakerM_ode κ hμ_neg hz; rw [neg_sq] at hode2
  rw [hd2, whittakerW_apply]
  linear_combination c₁ * whittakerM_ode κ hμ_pos hz + c₂ * hode2

/-! ### 3. Small-Argument Ray Asymptotics -/

private lemma cpow_mul_ofReal_of_pos {c : ℂ} (hc : c ≠ 0) {x : ℝ} (hx : 0 < x) (p : ℂ) :
    (c * (x : ℂ)) ^ p = c ^ p * (x : ℂ) ^ p := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hc hx0), log_mul_ofReal x hx c hc, ofReal_log hx.le,
    add_mul, exp_add, ← cpow_def_of_ne_zero hx0, ← cpow_def_of_ne_zero hc, mul_comm]

private lemma continuous_kummerM (a b : ℂ) : Continuous (kummerM a b) := by
  by_cases hb : ∀ n : ℕ, b + n ≠ 0
  · exact continuous_iff_continuousAt.mpr fun z ↦
      (analyticOnNhd_kummerM a hb z (Set.mem_univ z)).continuousAt
  · push Not at hb; obtain ⟨N, hN⟩ := hb
    have hsum_eq : kummerM a b = fun z ↦ ∑ m ∈ Finset.range (N + 1),
        (ascPochhammer ℂ m).eval a / ((ascPochhammer ℂ m).eval b * (m ! : ℂ)) * z ^ m := by
      ext z; rw [kummerM_def, tsum_eq_sum]
      intro m hm
      have hNm : N < m := by by_contra hle; exact hm (Finset.mem_range.mpr (by omega))
      have hpoch : (ascPochhammer ℂ m).eval b = 0 := by
        rw [_root_.ascPochhammer_eval_eq_zero_iff]; exact ⟨N, hNm, by linear_combination hN⟩
      simp [hpoch]
    rw [hsum_eq]; fun_prop

private lemma tendsto_rpow_neg_mul_whittakerM_of_continuousAt (κ μ : ℂ) {c : ℂ} (hc : c ≠ 0)
    (hkum_cont : ContinuousAt (kummerM (μ - κ + 1 / 2) (1 + 2 * μ)) 0) :
    Tendsto (fun x : ℝ ↦ (x : ℂ) ^ (-(μ + 1 / 2)) * whittakerM κ μ (c * x))
      (𝓝[>] (0 : ℝ)) (𝓝 (c ^ (μ + 1 / 2))) := by
  have hcx : Tendsto (fun x : ℝ ↦ c * (x : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ ↦ c * (x : ℂ)) := continuous_const.mul continuous_ofReal
    simpa only [ofReal_zero, mul_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hexp : Tendsto (fun x : ℝ ↦ exp (-(c * (x : ℂ)) / 2)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [Function.comp_def, neg_zero, zero_div, exp_zero] using
      (continuous_exp.comp (continuous_neg.div_const 2)).continuousAt.tendsto.comp hcx
  have hkum : Tendsto (fun x : ℝ ↦ kummerM (μ - κ + 1 / 2) (1 + 2 * μ) (c * (x : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [Function.comp_def, kummerM_zero_right] using hkum_cont.tendsto.comp hcx
  have hprod : Tendsto (fun x : ℝ ↦ c ^ (μ + 1 / 2) * exp (-(c * (x : ℂ)) / 2) *
      kummerM (μ - κ + 1 / 2) (1 + 2 * μ) (c * (x : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (c ^ (μ + 1 / 2))) := by
    simpa only [mul_one] using (tendsto_const_nhds.mul hexp).mul hkum
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hpow : (x : ℂ) ^ (-(μ + 1 / 2)) * (c * (x : ℂ)) ^ (μ + 1 / 2) = c ^ (μ + 1 / 2) := by
    rw [cpow_mul_ofReal_of_pos hc hx, mul_left_comm, ← cpow_add _ _ hx0, neg_add_cancel,
      cpow_zero, mul_one]
  rw [whittakerM_apply, ← mul_assoc, mul_left_comm ((x : ℂ) ^ (-(μ + 1 / 2))), hpow]; ring

/-- **Small-argument ray asymptotic** for `Complex.Whittaker.whittakerM`: for any `κ, μ : ℂ`
and `c ≠ 0`, `(x : ℂ) ^ (-(μ + 1 / 2)) * whittakerM κ μ (c * x) → c ^ (μ + 1 / 2)`
as `x → 0⁺`. -/
theorem tendsto_rpow_neg_mul_whittakerM_nhdsGT (κ μ : ℂ) {c : ℂ} (hc : c ≠ 0) :
    Tendsto (fun x : ℝ ↦ (x : ℂ) ^ (-(μ + 1 / 2)) * whittakerM κ μ (c * x))
      (𝓝[>] (0 : ℝ)) (𝓝 (c ^ (μ + 1 / 2))) :=
  tendsto_rpow_neg_mul_whittakerM_of_continuousAt κ μ hc
    (continuous_kummerM (μ - κ + 1 / 2) (1 + 2 * μ)).continuousAt

/-- **Small-argument ray asymptotic** for `Complex.Whittaker.whittakerW` when `μ.re < 0` and
`2 * μ ≠ k` for all `k : ℤ`, along rays `c * x` (`c ≠ 0`). -/
theorem tendsto_rpow_neg_mul_whittakerW_nhdsGT (κ : ℂ) {μ : ℂ} (hμ_re : μ.re < 0)
    (hμ_int : ∀ k : ℤ, 2 * μ ≠ k) {c : ℂ} (hc : c ≠ 0) :
    Tendsto (fun x : ℝ ↦ (x : ℂ) ^ (-(μ + 1 / 2)) * whittakerW κ μ (c * x))
      (𝓝[>] (0 : ℝ)) (𝓝 (Gamma (-2 * μ) / Gamma (1 / 2 - μ - κ) * c ^ (μ + 1 / 2))) := by
  have hm1 := (tendsto_rpow_neg_mul_whittakerM_of_continuousAt κ μ hc
    (analyticOnNhd_kummerM (μ - κ + 1 / 2) (add_nat_ne_zero_of_two_mul_ne_int hμ_int)
      0 (Set.mem_univ 0)).continuousAt).const_mul (Gamma (-2 * μ) / Gamma (1 / 2 - μ - κ))
  have hm2_base := tendsto_rpow_neg_mul_whittakerM_of_continuousAt κ (-μ) hc
    (analyticOnNhd_kummerM (-μ - κ + 1 / 2) (add_nat_ne_zero_neg_of_two_mul_ne_int hμ_int)
      0 (Set.mem_univ 0)).continuousAt
  have hx_pow : Tendsto (fun x : ℝ ↦ (x : ℂ) ^ (-2 * μ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hre : 0 < (-2 * μ).re := by simp; linarith
    have hreal : Tendsto (fun x : ℝ ↦ x ^ (-2 * μ).re) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.zero_rpow hre.ne'] using
        (Real.continuousAt_rpow_const 0 (-2 * μ).re (Or.inr hre.le)).tendsto.mono_left
          nhdsWithin_le_nhds
    refine hreal.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact (Complex.norm_cpow_eq_rpow_re_of_pos hx (-2 * μ)).symm
  have hm2 : Tendsto (fun x : ℝ ↦ Gamma (2 * μ) / Gamma (1 / 2 + μ - κ) *
      ((x : ℂ) ^ (-2 * μ) * ((x : ℂ) ^ (-((-μ) + 1 / 2)) * whittakerM κ (-μ) (c * x))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using
      (hx_pow.mul hm2_base).const_mul (Gamma (2 * μ) / Gamma (1 / 2 + μ - κ))
  have hsum : Tendsto (fun x : ℝ ↦ Gamma (-2 * μ) / Gamma (1 / 2 - μ - κ) *
        ((x : ℂ) ^ (-(μ + 1 / 2)) * whittakerM κ μ (c * x)) +
      Gamma (2 * μ) / Gamma (1 / 2 + μ - κ) *
        ((x : ℂ) ^ (-2 * μ) * ((x : ℂ) ^ (-((-μ) + 1 / 2)) * whittakerM κ (-μ) (c * x))))
      (𝓝[>] (0 : ℝ)) (𝓝 (Gamma (-2 * μ) / Gamma (1 / 2 - μ - κ) * c ^ (μ + 1 / 2))) := by
    simpa only [add_zero] using hm1.add hm2
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hpow : (x : ℂ) ^ (-2 * μ) * (x : ℂ) ^ (-((-μ) + 1 / 2)) = (x : ℂ) ^ (-(μ + 1 / 2)) := by
    rw [← cpow_add _ _ hx0]; congr 1; ring
  rw [whittakerW_apply]
  linear_combination Gamma (2 * μ) / Gamma (1 / 2 + μ - κ) * whittakerM κ (-μ) (c * x) * hpow

/-- **Dual small-argument ray asymptotic** for `Complex.Whittaker.whittakerW` when `0 < μ.re`
and `2 * μ ≠ k` for all `k : ℤ`, along rays `c * x` (`c ≠ 0`). -/
theorem tendsto_rpow_sub_half_mul_whittakerW_nhdsGT (κ : ℂ) {μ : ℂ} (hμ_re : 0 < μ.re)
    (hμ_int : ∀ k : ℤ, 2 * μ ≠ k) {c : ℂ} (hc : c ≠ 0) :
    Tendsto (fun x : ℝ ↦ (x : ℂ) ^ (μ - 1 / 2) * whittakerW κ μ (c * x))
      (𝓝[>] (0 : ℝ)) (𝓝 (Gamma (2 * μ) / Gamma (1 / 2 + μ - κ) * c ^ (1 / 2 - μ))) := by
  have hneg_re : (-μ).re < 0 := by simp; linarith
  have hneg_int : ∀ k : ℤ, 2 * (-μ) ≠ k := fun k hk ↦
    hμ_int (-k) (by push_cast; linear_combination -hk)
  convert tendsto_rpow_neg_mul_whittakerW_nhdsGT κ hneg_re hneg_int hc using 2
  · rw [show -((-μ) + 1 / 2) = μ - 1 / 2 by ring, whittakerW_symm]
  · rw [show -2 * (-μ) = 2 * μ by ring, show 1 / 2 - (-μ) - κ = 1 / 2 + μ - κ by ring,
      show -μ + 1 / 2 = 1 / 2 - μ by ring]

/-! ### 4. Abel–Liouville Wronskians, Linear Independence, and Witnesses -/

/-- **Abel–Liouville Wronskian constancy theorem** for Whittaker's ODE on `Complex.slitPlane`. -/
theorem wronskian_eq_const_of_whittaker_ode (κ μ : ℂ) {y₁ y₂ : ℂ → ℂ}
    (hy₁ : ∀ z ∈ slitPlane, DifferentiableAt ℂ y₁ z)
    (hdy₁ : ∀ z ∈ slitPlane, DifferentiableAt ℂ (deriv y₁) z)
    (hy₂ : ∀ z ∈ slitPlane, DifferentiableAt ℂ y₂ z)
    (hdy₂ : ∀ z ∈ slitPlane, DifferentiableAt ℂ (deriv y₂) z)
    (hode₁ : ∀ z ∈ slitPlane, z ^ 2 * deriv (deriv y₁) z +
      (-z ^ 2 / 4 + κ * z + 1 / 4 - μ ^ 2) * y₁ z = 0)
    (hode₂ : ∀ z ∈ slitPlane, z ^ 2 * deriv (deriv y₂) z +
      (-z ^ 2 / 4 + κ * z + 1 / 4 - μ ^ 2) * y₂ z = 0) :
    ∃ C : ℂ, ∀ z ∈ slitPlane, y₁ z * deriv y₂ z - deriv y₁ z * y₂ z = C := by
  have hderiv : ∀ z ∈ slitPlane,
      HasDerivAt (fun w ↦ y₁ w * deriv y₂ w - deriv y₁ w * y₂ w) 0 z := fun z hz ↦ by
    have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 (slitPlane_ne_zero hz)
    refine (((hy₁ z hz).hasDerivAt.mul (hdy₂ z hz).hasDerivAt).sub
      ((hdy₁ z hz).hasDerivAt.mul (hy₂ z hz).hasDerivAt)).congr_deriv ?_
    have hmul : z ^ 2 * (deriv y₁ z * deriv y₂ z + y₁ z * deriv (deriv y₂) z -
        (deriv (deriv y₁) z * y₂ z + deriv y₁ z * deriv y₂ z)) = 0 := by
      linear_combination y₁ z * hode₂ z hz - y₂ z * hode₁ z hz
    exact (mul_eq_zero.mp hmul).resolve_left hz2
  have hpre : IsPreconnected slitPlane :=
    ((starConvex_ofReal_slitPlane zero_lt_one).isPathConnected
      (Or.inl zero_lt_one)).isConnected.isPreconnected
  exact isOpen_slitPlane.exists_is_const_of_deriv_eq_zero hpre
    (fun z hz ↦ (hderiv z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hderiv z hz).deriv)

/-- **Exact Wronskian of `(whittakerM κ μ, whittakerM κ (-μ))`** on `Complex.slitPlane`:
whenever `2 * μ ≠ k` for all `k : ℤ`, the Wronskian equals `-2 * μ`. -/
theorem wronskian_whittakerM_neg (κ : ℂ) {μ : ℂ} (hμ : ∀ k : ℤ, 2 * μ ≠ k)
    {z : ℂ} (hz : z ∈ slitPlane) :
    whittakerM κ μ z * deriv (whittakerM κ (-μ)) z -
      deriv (whittakerM κ μ) z * whittakerM κ (-μ) z = -2 * μ := by
  have hμ1 := add_nat_ne_zero_of_two_mul_ne_int hμ
  have hμ2 := add_nat_ne_zero_neg_of_two_mul_ne_int hμ
  have hy1 := analyticOnNhd_whittakerM κ hμ1; have hy2 := analyticOnNhd_whittakerM κ hμ2
  obtain ⟨C, hC⟩ := wronskian_eq_const_of_whittaker_ode κ μ
    (fun w hw ↦ (hy1 w hw).differentiableAt) (fun w hw ↦ (hy1 w hw).deriv.differentiableAt)
    (fun w hw ↦ (hy2 w hw).differentiableAt) (fun w hw ↦ (hy2 w hw).deriv.differentiableAt)
    (fun w hw ↦ whittakerM_ode κ hμ1 hw)
    (fun w hw ↦ by simpa only [neg_sq] using whittakerM_ode κ hμ2 hw)
  let h₁ : ℂ → ℂ := fun w ↦ exp (-w / 2) * kummerM (μ - κ + 1 / 2) (1 + 2 * μ) w
  let h₂ : ℂ → ℂ := fun w ↦ exp (-w / 2) * kummerM (-μ - κ + 1 / 2) (1 + 2 * (-μ)) w
  let d₁ : ℂ → ℂ := fun w ↦ exp (-w / 2) * (-1 / 2 * kummerM (μ - κ + 1 / 2) (1 + 2 * μ) w +
    (μ - κ + 1 / 2) / (1 + 2 * μ) * kummerM (μ - κ + 3 / 2) (2 + 2 * μ) w)
  let d₂ : ℂ → ℂ := fun w ↦ exp (-w / 2) * (-1 / 2 * kummerM (-μ - κ + 1 / 2) (1 + 2 * (-μ)) w +
    (-μ - κ + 1 / 2) / (1 + 2 * (-μ)) * kummerM (-μ - κ + 3 / 2) (2 + 2 * (-μ)) w)
  have hexp : Continuous (fun w : ℂ ↦ exp (-w / 2)) :=
    continuous_exp.comp (continuous_neg.div_const 2)
  have hofReal : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hh₁ : Tendsto (fun t : ℝ ↦ h₁ (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc : Continuous h₁ := hexp.mul (continuous_kummerM (μ - κ + 1 / 2) (1 + 2 * μ))
    simpa only [Function.comp_def, h₁, neg_zero, zero_div, exp_zero, kummerM_zero_right,
      mul_one] using hc.continuousAt.tendsto.comp hofReal
  have hh₂ : Tendsto (fun t : ℝ ↦ h₂ (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc : Continuous h₂ := hexp.mul (continuous_kummerM (-μ - κ + 1 / 2) (1 + 2 * (-μ)))
    simpa only [Function.comp_def, h₂, neg_zero, zero_div, exp_zero, kummerM_zero_right,
      mul_one] using hc.continuousAt.tendsto.comp hofReal
  have hd₁ : Tendsto (fun t : ℝ ↦ d₁ (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (d₁ 0)) :=
    ((hexp.mul ((continuous_const.mul (continuous_kummerM _ _)).add
      (continuous_const.mul (continuous_kummerM _ _)))).continuousAt.tendsto.comp
        hofReal).congr (fun _ ↦ rfl)
  have hd₂ : Tendsto (fun t : ℝ ↦ d₂ (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (d₂ 0)) :=
    ((hexp.mul ((continuous_const.mul (continuous_kummerM _ _)).add
      (continuous_const.mul (continuous_kummerM _ _)))).continuousAt.tendsto.comp
        hofReal).congr (fun _ ↦ rfl)
  have hlim : Tendsto (fun t : ℝ ↦ (-2 * μ) * (h₁ (t : ℂ) * h₂ (t : ℂ)) +
      (t : ℂ) * (h₁ (t : ℂ) * d₂ (t : ℂ) - d₁ (t : ℂ) * h₂ (t : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (-2 * μ)) := by
    simpa only [zero_mul, mul_one, add_zero] using
      ((hh₁.mul hh₂).const_mul (-2 * μ)).add
        (hofReal.mul ((hh₁.mul hd₂).sub (hd₁.mul hh₂)))
  have hC_eq : C = -2 * μ := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hw : (t : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr ht
    have hw0 : (t : ℂ) ≠ 0 := slitPlane_ne_zero hw
    have hp1 : (t : ℂ) ^ (μ + 1 / 2) * (t : ℂ) ^ (-μ - 1 / 2) = 1 := by
      rw [← cpow_add _ _ hw0, show μ + 1 / 2 + (-μ - 1 / 2) = 0 by ring, cpow_zero]
    have hp2 : (t : ℂ) ^ (μ - 1 / 2) * (t : ℂ) ^ (-μ + 1 / 2) = 1 := by
      rw [← cpow_add _ _ hw0, show μ - 1 / 2 + (-μ + 1 / 2) = 0 by ring, cpow_zero]
    have hp3 : (t : ℂ) ^ (μ + 1 / 2) * (t : ℂ) ^ (-μ + 1 / 2) = (t : ℂ) := by
      rw [← cpow_add _ _ hw0, show μ + 1 / 2 + (-μ + 1 / 2) = 1 by ring, cpow_one]
    rw [← hC (t : ℂ) hw, whittakerM_apply, whittakerM_apply, deriv_whittakerM κ hμ1 hw,
      deriv_whittakerM κ hμ2 hw]
    dsimp only [h₁, h₂, d₁, d₂]
    linear_combination
      (((-μ + 1 / 2) * exp (-(t : ℂ) / 2) * kummerM (μ - κ + 1 / 2) (1 + 2 * μ) t *
        (exp (-(t : ℂ) / 2) * kummerM (-μ - κ + 1 / 2) (1 + 2 * (-μ)) t)) * hp1) -
      (((μ + 1 / 2) * exp (-(t : ℂ) / 2) * kummerM (μ - κ + 1 / 2) (1 + 2 * μ) t *
        (exp (-(t : ℂ) / 2) * kummerM (-μ - κ + 1 / 2) (1 + 2 * (-μ)) t)) * hp2) +
      ((exp (-(t : ℂ) / 2) * kummerM (μ - κ + 1 / 2) (1 + 2 * μ) t * d₂ t -
        d₁ t * (exp (-(t : ℂ) / 2) * kummerM (-μ - κ + 1 / 2) (1 + 2 * (-μ)) t)) * hp3)
  rw [← hC_eq]; exact hC z hz

/-- **Exact Wronskian of `(whittakerM κ μ, whittakerW κ μ)`** on `Complex.slitPlane`:
whenever `2 * μ ≠ k` for all `k : ℤ`, the Wronskian equals
`-(Gamma (2 * μ + 1) / Gamma (1 / 2 + μ - κ))`. -/
theorem wronskian_whittakerM_whittakerW (κ : ℂ) {μ : ℂ} (hμ : ∀ k : ℤ, 2 * μ ≠ k)
    {z : ℂ} (hz : z ∈ slitPlane) :
    whittakerM κ μ z * deriv (whittakerW κ μ) z -
      deriv (whittakerM κ μ) z * whittakerW κ μ z =
      -(Gamma (2 * μ + 1) / Gamma (1 / 2 + μ - κ)) := by
  let c₁ : ℂ := Gamma (-2 * μ) / Gamma (1 / 2 - μ - κ)
  let c₂ : ℂ := Gamma (2 * μ) / Gamma (1 / 2 + μ - κ)
  have hdW : deriv (whittakerW κ μ) z =
      c₁ * deriv (whittakerM κ μ) z + c₂ * deriv (whittakerM κ (-μ)) z := by
    have hd1 := ((analyticOnNhd_whittakerM κ (add_nat_ne_zero_of_two_mul_ne_int hμ)
      z hz).differentiableAt.hasDerivAt).const_mul c₁
    have hd2 := ((analyticOnNhd_whittakerM κ (add_nat_ne_zero_neg_of_two_mul_ne_int hμ)
      z hz).differentiableAt.hasDerivAt).const_mul c₂
    rw [whittakerW_def]; exact (hd1.add hd2).deriv
  have h2μ : 2 * μ ≠ 0 := by simpa using hμ 0
  have hW := wronskian_whittakerM_neg κ hμ hz
  rw [hdW, whittakerW_apply, Gamma_add_one (2 * μ) h2μ]
  change whittakerM κ μ z * (c₁ * deriv (whittakerM κ μ) z + c₂ * deriv (whittakerM κ (-μ)) z) -
    deriv (whittakerM κ μ) z * (c₁ * whittakerM κ μ z + c₂ * whittakerM κ (-μ) z) =
    -(2 * μ * Gamma (2 * μ) / Gamma (1 / 2 + μ - κ))
  linear_combination c₂ * hW

private lemma linearIndependent_slitPlane_of_wronskian_ne_zero {y₁ y₂ : ℂ → ℂ}
    (hy₁ : AnalyticOnNhd ℂ y₁ slitPlane) (hy₂ : AnalyticOnNhd ℂ y₂ slitPlane)
    (hW_ne : y₁ 1 * deriv y₂ 1 - deriv y₁ 1 * y₂ 1 ≠ 0) :
    LinearIndependent ℂ (fun i : Fin 2 ↦
      fun w : {z : ℂ // z ∈ slitPlane} ↦ ![y₁ w.1, y₂ w.1] i) := by
  rw [Fintype.linearIndependent_iff]; intro α hα i
  have hzero : ∀ w ∈ slitPlane, α 0 * y₁ w + α 1 * y₂ w = 0 := fun w hw ↦ by
    simpa only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] using congrFun hα ⟨w, hw⟩
  have h1 : (1 : ℂ) ∈ slitPlane := Or.inl zero_lt_one
  have hcomb : (fun w ↦ α 0 * y₁ w + α 1 * y₂ w) =ᶠ[𝓝 (1 : ℂ)] 0 := by
    filter_upwards [isOpen_slitPlane.mem_nhds h1] with w hw using hzero w hw
  have hd_eq : α 0 * deriv y₁ 1 + α 1 * deriv y₂ 1 = 0 := by
    have hsum : HasDerivAt (fun w ↦ α 0 * y₁ w + α 1 * y₂ w)
        (α 0 * deriv y₁ 1 + α 1 * deriv y₂ 1) 1 :=
      ((hy₁ 1 h1).differentiableAt.hasDerivAt.const_mul (α 0)).add
        ((hy₂ 1 h1).differentiableAt.hasDerivAt.const_mul (α 1))
    rw [← hsum.deriv, hcomb.deriv_eq, Pi.zero_def, deriv_const]
  have hv := hzero 1 h1
  have hα0 : α 0 = 0 := (mul_eq_zero.mp (show α 0 * (y₁ 1 * deriv y₂ 1 - deriv y₁ 1 * y₂ 1) = 0
    by linear_combination deriv y₂ 1 * hv - y₂ 1 * hd_eq)).resolve_right hW_ne
  have hα1 : α 1 = 0 := (mul_eq_zero.mp (show α 1 * (y₁ 1 * deriv y₂ 1 - deriv y₁ 1 * y₂ 1) = 0
    by linear_combination y₁ 1 * hd_eq - deriv y₁ 1 * hv)).resolve_right hW_ne
  fin_cases i <;> assumption

/-- **`ℂ`-linear independence of `(whittakerM κ μ, whittakerM κ (-μ))`** on
`{z : ℂ // z ∈ Complex.slitPlane}` whenever `2 * μ ≠ k` for all `k : ℤ`. -/
theorem linearIndependent_whittakerM_neg (κ : ℂ) {μ : ℂ} (hμ : ∀ k : ℤ, 2 * μ ≠ k) :
    LinearIndependent ℂ (fun i : Fin 2 ↦
      fun w : {z : ℂ // z ∈ slitPlane} ↦ ![whittakerM κ μ w.1, whittakerM κ (-μ) w.1] i) := by
  refine linearIndependent_slitPlane_of_wronskian_ne_zero
    (analyticOnNhd_whittakerM κ (add_nat_ne_zero_of_two_mul_ne_int hμ))
    (analyticOnNhd_whittakerM κ (add_nat_ne_zero_neg_of_two_mul_ne_int hμ)) ?_
  rw [wronskian_whittakerM_neg κ hμ (Or.inl zero_lt_one)]
  exact mul_ne_zero (by norm_num) fun h ↦ hμ 0 (by push_cast; linear_combination 2 * h)

/-- **`ℂ`-linear independence of `(whittakerM κ μ, whittakerW κ μ)`** on
`{z : ℂ // z ∈ Complex.slitPlane}` whenever `2 * μ ≠ k` for all `k : ℤ` and
`1 / 2 + μ - κ + n ≠ 0` for all `n : ℕ`. -/
theorem linearIndependent_whittakerM_whittakerW (κ : ℂ) {μ : ℂ} (hμ : ∀ k : ℤ, 2 * μ ≠ k)
    (hκ : ∀ n : ℕ, 1 / 2 + μ - κ + n ≠ 0) :
    LinearIndependent ℂ (fun i : Fin 2 ↦
      fun w : {z : ℂ // z ∈ slitPlane} ↦ ![whittakerM κ μ w.1, whittakerW κ μ w.1] i) := by
  refine linearIndependent_slitPlane_of_wronskian_ne_zero
    (analyticOnNhd_whittakerM κ (add_nat_ne_zero_of_two_mul_ne_int hμ))
    (analyticOnNhd_whittakerW κ hμ) ?_
  rw [wronskian_whittakerM_whittakerW κ hμ (Or.inl zero_lt_one)]
  have hΓ1 : Gamma (2 * μ + 1) ≠ 0 := Gamma_ne_zero fun m hm ↦
    hμ (-(m + 1 : ℤ)) (by push_cast; linear_combination hm)
  have hΓ2 : Gamma (1 / 2 + μ - κ) ≠ 0 := Gamma_ne_zero fun m hm ↦ hκ m (by linear_combination hm)
  exact neg_ne_zero.mpr (div_ne_zero hΓ1 hΓ2)

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

/-- Concrete evaluation, Wronskian non-vanishing, and `μ = 0` sharpness witnesses. -/
theorem whittaker_witnesses {z : ℂ} (hz : z ∈ slitPlane) (κ : ℂ) :
    whittakerM (1 / 2) 0 z = exp (-z / 2) * z ^ (1 / 2 : ℂ) ∧
    whittakerM (-1 / 2) 0 1 = exp (1 / 2 : ℂ) ∧
    whittakerW (3 / 4) (1 / 4) z = exp (-z / 2) * z ^ (3 / 4 : ℂ) ∧
    (whittakerM (1 / 2) (1 / 4) z * deriv (whittakerM (1 / 2) (-1 / 4)) z -
      deriv (whittakerM (1 / 2) (1 / 4)) z * whittakerM (1 / 2) (-1 / 4) z = -(1 / 2 : ℂ)) ∧
    whittakerM κ 0 z * deriv (whittakerM κ (-0)) z -
      deriv (whittakerM κ 0) z * whittakerM κ (-0) z = 0 := by
  have hμ0 : ∀ n : ℕ, 1 + 2 * (0 : ℂ) + n ≠ 0 := fun n h ↦ by
    have hre := congrArg re h; norm_num at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hμ_nat : ∀ n : ℕ, -2 * (1 / 4 : ℂ) + n ≠ 0 := fun n h ↦ by
    have hre := congrArg re h; norm_num at hre
    have : (2 * n : ℕ) = 1 := by exact_mod_cast (by push_cast; linarith : ((2 * n : ℕ) : ℝ) = 1)
    omega
  have hμ_int : ∀ k : ℤ, 2 * (1 / 4 : ℂ) ≠ k := fun k hk ↦ by
    have hre := congrArg re hk; norm_num at hre
    have : (2 * k : ℤ) = 1 := by exact_mod_cast (by push_cast; linarith : ((2 * k : ℤ) : ℝ) = 1)
    omega
  have hW := wronskian_whittakerM_neg (1 / 2) hμ_int hz
  rw [show (-2 : ℂ) * (1 / 4) = -(1 / 2 : ℂ) by norm_num,
    show -(1 / 4 : ℂ) = -1 / 4 by ring] at hW
  refine ⟨by simpa only [zero_add] using whittakerM_add_half_left 0 z,
    by simpa only [zero_add, neg_zero, one_cpow, mul_one, neg_div] using
      whittakerM_neg_add_half_left hμ0 (1 : ℂ),
    by simpa only [show (1 / 4 : ℂ) + 1 / 2 = 3 / 4 by norm_num] using
      whittakerW_add_half_left hμ_nat z,
    hW, by simp only [neg_zero]; ring⟩

end Complex.Whittaker

end
