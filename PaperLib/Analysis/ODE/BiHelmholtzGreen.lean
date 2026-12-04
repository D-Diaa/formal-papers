module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Factored Fourth-Order Bi-Helmholtz Operators, Green Convolutions, and Translation Rigidity

This module develops under standard Lean axioms the classical one-dimensional theory of factored
fourth-order constant-coefficient real-rate differential operators
`L_{μ₁, μ₂} u = u⁽⁴⁾ - (μ₁² + μ₂²) u'' + μ₁² μ₂² u = (D² - μ₁²)(D² - μ₂²) u` on `ℝ` (`0 < μ₁ < μ₂`):

1. **Factorization**: `ODE.helmholtzDiff`, `ODE.biHelmholtzOp`, linearity, rate symmetry, and
   `ODE.biHelmholtzOp_eq_iterated_helmholtz` for `C⁴` functions.
2. **Homogeneous kernel**: `ODE.helmholtzDiff_eq_zero_iff`, `ODE.biHelmholtzOp_eq_zero_iff`, and
   `ODE.existsUnique_exp_of_biHelmholtzOp_eq_zero` spanning `exp(±μ₁ t)` and `exp(±μ₂ t)`.
3. **Green kernel and `C⁴` solver**: `ODE.biHelmholtzKernel`, `ODE.biHelmholtzGreenConv`,
   positivity, `L¹` integral `(μ₁² μ₂²)⁻¹`, `(1/2, 3/2)` specialization, `C⁴` regularity,
   pointwise ODE inversion, uniform `C²` norm bounds, and order preservation.
4. **Sub-exponential mode selection**: `ODE.eq_biHelmholtzGreenConv_add_modes_of_subexponential`,
   nonnegativity of `E_pos, E_neg` for `0 ≤ m`, and negative-end elimination `E_neg = 0`.
5. **Autonomous nonlinear translation rigidity**: `ODE.eq_const_of_biHelmholtzOp_eq_antitone` for
   positive bounded `C⁴` solutions of `L_{μ₁, μ₂} z = g ∘ z` with `g' ≤ 0`, plus sharpness.

## Main declarations

* `ODE.helmholtzDiff`, `ODE.biHelmholtzOp`, `ODE.biHelmholtzOp_eq_iterated_helmholtz`,
  `ODE.biHelmholtzOp_half_three_halves`
* `ODE.helmholtzDiff_eq_zero_iff`, `ODE.eq_zero_of_biHelmholtz_exp_eq_zero`,
  `ODE.biHelmholtzOp_eq_zero_iff`, `ODE.existsUnique_exp_of_biHelmholtzOp_eq_zero`
* `ODE.biHelmholtzKernel`, `ODE.biHelmholtzKernel_pos`, `ODE.biHelmholtzKernel_half_three_halves`,
  `ODE.integral_biHelmholtzKernel`, `ODE.biHelmholtzGreenConv`, `ODE.contDiff_biHelmholtzGreenConv`,
  `ODE.biHelmholtzOp_biHelmholtzGreenConv`, `ODE.abs_biHelmholtzGreenConv_le`,
  `ODE.exists_c2_bound_biHelmholtzGreenConv`, `ODE.biHelmholtzGreenConv_nonneg`
* `ODE.eq_biHelmholtzGreenConv_add_modes_of_subexponential`,
  `ODE.eq_biHelmholtzGreenConv_add_modes_of_exp_le`,
  `ODE.nonneg_modes_of_biHelmholtzGreenConv_add_modes`, `ODE.mode_neg_eq_zero_of_tendsto_atBot`
* `ODE.eq_const_of_biHelmholtzOp_eq_of_antitoneOn`, `ODE.eq_const_of_biHelmholtzOp_eq_antitone`,
  `ODE.exists_biHelmholtz_antitone_rigidity_witness`,
  `ODE.exists_nonconst_biHelmholtzOp_eq_monotone_witness`
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ContDiff Topology

namespace ODE

/-! ### 1. Bi-Helmholtz Operator and Second-Order Factorization -/

/-- The second-order **shifted Helmholtz differential operator**
`(D² - μ²) v (t) = v''(t) - μ² v(t)` on scalar functions `v : ℝ → ℝ`. -/
def helmholtzDiff (μ : ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  iteratedDeriv 2 v t - μ ^ 2 * v t

/-- Explicit function-level formula for `ODE.helmholtzDiff`. -/
theorem helmholtzDiff_def (μ : ℝ) (v : ℝ → ℝ) :
    helmholtzDiff μ v = fun t ↦ iteratedDeriv 2 v t - μ ^ 2 * v t := by rfl

@[simp, grind =]
theorem helmholtzDiff_apply (μ : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    helmholtzDiff μ v t = iteratedDeriv 2 v t - μ ^ 2 * v t := by rfl

/-- The fourth-order **bi-Helmholtz differential operator**
`L_{μ₁, μ₂} u (t) = u⁽⁴⁾(t) - (μ₁² + μ₂²) u''(t) + μ₁² μ₂² u(t)` on `ℝ`. -/
def biHelmholtzOp (μ₁ μ₂ : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  iteratedDeriv 4 u t - (μ₁ ^ 2 + μ₂ ^ 2) * iteratedDeriv 2 u t + (μ₁ ^ 2 * μ₂ ^ 2) * u t

/-- Explicit function-level formula for `ODE.biHelmholtzOp`. -/
theorem biHelmholtzOp_def (μ₁ μ₂ : ℝ) (u : ℝ → ℝ) :
    biHelmholtzOp μ₁ μ₂ u = fun t ↦ iteratedDeriv 4 u t -
      (μ₁ ^ 2 + μ₂ ^ 2) * iteratedDeriv 2 u t + (μ₁ ^ 2 * μ₂ ^ 2) * u t := by rfl

@[simp, grind =]
theorem biHelmholtzOp_apply (μ₁ μ₂ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    biHelmholtzOp μ₁ μ₂ u t = iteratedDeriv 4 u t -
      (μ₁ ^ 2 + μ₂ ^ 2) * iteratedDeriv 2 u t + (μ₁ ^ 2 * μ₂ ^ 2) * u t := by rfl

/-- Symmetry of `ODE.biHelmholtzOp` under exchanging the characteristic rates `μ₁` and `μ₂`. -/
theorem biHelmholtzOp_comm (μ₁ μ₂ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    biHelmholtzOp μ₁ μ₂ u t = biHelmholtzOp μ₂ μ₁ u t := by
  simp only [biHelmholtzOp_apply]; ring

/-- Action of `ODE.biHelmholtzOp` on constant functions. -/
theorem biHelmholtzOp_const (μ₁ μ₂ c t : ℝ) :
    biHelmholtzOp μ₁ μ₂ (fun _ ↦ c) t = μ₁ ^ 2 * μ₂ ^ 2 * c := by
  simp [biHelmholtzOp_apply, iteratedDeriv_const]

/-- Pointwise additivity of `ODE.biHelmholtzOp` for `C⁴` functions at `t`. -/
theorem biHelmholtzOp_add {u v : ℝ → ℝ} {t : ℝ} (μ₁ μ₂ : ℝ)
    (hu : ContDiffAt ℝ 4 u t) (hv : ContDiffAt ℝ 4 v t) :
    biHelmholtzOp μ₁ μ₂ (fun s ↦ u s + v s) t =
      biHelmholtzOp μ₁ μ₂ u t + biHelmholtzOp μ₁ μ₂ v t := by
  have hu2 : ContDiffAt ℝ 2 u t := hu.of_le (by decide)
  have hv2 : ContDiffAt ℝ 2 v t := hv.of_le (by decide)
  simp only [biHelmholtzOp_apply, iteratedDeriv_fun_add hu hv, iteratedDeriv_fun_add hu2 hv2]; ring

/-- Pointwise subtractivity of `ODE.biHelmholtzOp` for `C⁴` functions at `t`. -/
theorem biHelmholtzOp_sub {u v : ℝ → ℝ} {t : ℝ} (μ₁ μ₂ : ℝ)
    (hu : ContDiffAt ℝ 4 u t) (hv : ContDiffAt ℝ 4 v t) :
    biHelmholtzOp μ₁ μ₂ (fun s ↦ u s - v s) t =
      biHelmholtzOp μ₁ μ₂ u t - biHelmholtzOp μ₁ μ₂ v t := by
  have hu2 : ContDiffAt ℝ 2 u t := hu.of_le (by decide)
  have hv2 : ContDiffAt ℝ 2 v t := hv.of_le (by decide)
  simp only [biHelmholtzOp_apply, iteratedDeriv_fun_sub hu hv, iteratedDeriv_fun_sub hu2 hv2]; ring

/-- Scalar homogeneity of `ODE.biHelmholtzOp`. -/
theorem biHelmholtzOp_smul (μ₁ μ₂ c : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    biHelmholtzOp μ₁ μ₂ (fun s ↦ c * u s) t = c * biHelmholtzOp μ₁ μ₂ u t := by
  simp only [biHelmholtzOp_apply, iteratedDeriv_const_mul_field]; ring

private lemma contDiff_two_iteratedDeriv_two {u : ℝ → ℝ} (hu : ContDiff ℝ 4 u) :
    ContDiff ℝ 2 (iteratedDeriv 2 u) := by
  refine (contDiff_nat_iff_iteratedDeriv (n := 2)).mpr ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · interval_cases m
    · simpa only [iteratedDeriv_zero] using hu.continuous_iteratedDeriv 2 (by decide)
    · simpa only [iteratedDeriv_one, ← iteratedDeriv_succ] using
        hu.continuous_iteratedDeriv 3 (by decide)
    · simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
        hu.continuous_iteratedDeriv 4 (by decide)
  · interval_cases m
    · simpa only [iteratedDeriv_zero] using hu.differentiable_iteratedDeriv 2 (by decide)
    · simpa only [iteratedDeriv_one, ← iteratedDeriv_succ] using
        hu.differentiable_iteratedDeriv 3 (by decide)

/-- **Second-order factorization** `(D² - μ₁²)(D² - μ₂²) u = L_{μ₁, μ₂} u` for `C⁴` functions. -/
theorem biHelmholtzOp_eq_helmholtzDiff_comp {u : ℝ → ℝ} (μ₁ μ₂ : ℝ)
    (hu : ContDiff ℝ 4 u) (t : ℝ) :
    biHelmholtzOp μ₁ μ₂ u t = helmholtzDiff μ₁ (helmholtzDiff μ₂ u) t := by
  have hC2 := (contDiff_two_iteratedDeriv_two hu).contDiffAt (x := t)
  have h0 : ContDiffAt ℝ 2 (fun s ↦ μ₂ ^ 2 * u s) t :=
    contDiffAt_const.mul (hu.of_le (by decide)).contDiffAt
  have hiter4 : iteratedDeriv 2 (iteratedDeriv 2 u) t = iteratedDeriv 4 u t := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [biHelmholtzOp_apply, helmholtzDiff_apply, helmholtzDiff_apply, helmholtzDiff_def μ₂ u,
    iteratedDeriv_fun_sub hC2 h0, iteratedDeriv_const_mul_field, hiter4]; ring

/-- **Commuting factored representation** of `ODE.biHelmholtzOp` as both
`(D² - μ₁²)(D² - μ₂²) u` and `(D² - μ₂²)(D² - μ₁²) u` for `C⁴` functions. -/
theorem biHelmholtzOp_eq_iterated_helmholtz {u : ℝ → ℝ} (μ₁ μ₂ : ℝ)
    (hu : ContDiff ℝ 4 u) (t : ℝ) :
    biHelmholtzOp μ₁ μ₂ u t = helmholtzDiff μ₁ (helmholtzDiff μ₂ u) t ∧
      biHelmholtzOp μ₁ μ₂ u t = helmholtzDiff μ₂ (helmholtzDiff μ₁ u) t :=
  ⟨biHelmholtzOp_eq_helmholtzDiff_comp μ₁ μ₂ hu t,
    (biHelmholtzOp_comm μ₁ μ₂ u t).trans (biHelmholtzOp_eq_helmholtzDiff_comp μ₂ μ₁ hu t)⟩

/-- Explicit coefficient evaluation of `ODE.biHelmholtzOp` at `(μ₁, μ₂) = (1/2, 3/2)`:
`u⁽⁴⁾ - (5/2) u'' + (9/16) u`. -/
theorem biHelmholtzOp_half_three_halves (u : ℝ → ℝ) (t : ℝ) :
    biHelmholtzOp (1 / 2) (3 / 2) u t =
      iteratedDeriv 4 u t - (5 / 2) * iteratedDeriv 2 u t + (9 / 16) * u t := by
  simp only [biHelmholtzOp_apply]; ring

/-! ### 2. Homogeneous Four-Mode Classification -/

private lemma contDiff_exp_rate (a : ℝ) (n : ℕ) : ContDiff ℝ n (fun t ↦ Real.exp (a * t)) :=
  Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)

private lemma mul_exp_rate_mul (c a b t : ℝ) :
    c * Real.exp (a * t) * Real.exp (b * t) = c * Real.exp ((a + b) * t) := by
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma hasDerivAt_congr_fn {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t)
    (hfg : ∀ s, f s = g s) (hd : f' = g') : HasDerivAt g g' t :=
  (hf.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ (hfg s).symm)).congr_deriv hd

/-- **Second-order homogeneous Helmholtz classification**: for `μ > 0` and `v ∈ C²(ℝ)`,
`v'' - μ² v = 0` everywhere if and only if `v(t) = c₁ exp(μ t) + c₂ exp(-μ t)` for constants
`c₁, c₂ ∈ ℝ`. -/
theorem helmholtzDiff_eq_zero_iff {μ : ℝ} (hμ : 0 < μ) {v : ℝ → ℝ} (hv : ContDiff ℝ 2 v) :
    (∀ t, helmholtzDiff μ v t = 0) ↔
      ∃ c₁ c₂ : ℝ, ∀ t : ℝ, v t = c₁ * Real.exp (μ * t) + c₂ * Real.exp (-μ * t) := by
  constructor
  · intro hsol
    have hv0 : Differentiable ℝ v := hv.differentiable (by decide)
    have hv1 : Differentiable ℝ (deriv v) := by
      simpa only [iteratedDeriv_one] using hv.differentiable_iteratedDeriv 1 (by decide)
    have h2eq : ∀ t, deriv (deriv v) t = μ ^ 2 * v t := fun t ↦ by
      have ht := hsol t
      simp only [helmholtzDiff_apply, iteratedDeriv_succ, iteratedDeriv_zero] at ht; linarith
    have hφ_const (σ : ℝ) (hσ : σ ^ 2 = μ ^ 2) (t : ℝ) :
        Real.exp (-σ * t) * (deriv v t + σ * v t) = deriv v 0 + σ * v 0 := by
      let φ : ℝ → ℝ := fun s ↦ Real.exp (-σ * s) * (deriv v s + σ * v s)
      have hφd : ∀ s, HasDerivAt φ 0 s := fun s ↦ by
        have he : HasDerivAt (fun r ↦ Real.exp (-σ * r)) (-σ * Real.exp (-σ * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-σ)).exp
        have hd := (hv1 s).hasDerivAt.add ((hv0 s).hasDerivAt.const_mul σ)
        exact hasDerivAt_congr_fn (he.mul hd) (fun _ ↦ rfl)
          (by simp only [Pi.add_apply]; rw [h2eq s, ← hσ]; ring)
      simpa [φ] using is_const_of_deriv_eq_zero (fun s ↦ (hφd s).differentiableAt)
        (fun s ↦ (hφd s).deriv) t 0
    refine ⟨(deriv v 0 + μ * v 0) / (2 * μ), (μ * v 0 - deriv v 0) / (2 * μ), fun t ↦ ?_⟩
    have h1 := congrArg (Real.exp (μ * t) * ·) (hφ_const μ rfl t)
    have h2 := congrArg (Real.exp (-μ * t) * ·) (hφ_const (-μ) (neg_sq μ) t)
    rw [← mul_assoc, ← Real.exp_add, show μ * t + -μ * t = 0 by ring, Real.exp_zero, one_mul] at h1
    rw [← mul_assoc, ← Real.exp_add, show -μ * t + -(-μ) * t = 0 by ring,
      Real.exp_zero, one_mul] at h2
    have hdiff : 2 * μ * v t = (deriv v 0 + μ * v 0) * Real.exp (μ * t) +
        (μ * v 0 - deriv v 0) * Real.exp (-μ * t) := by linarith
    have hμ_ne : 2 * μ ≠ 0 := by positivity
    calc v t = (2 * μ * v t) / (2 * μ) := by field_simp [hμ_ne]
      _ = ((deriv v 0 + μ * v 0) / (2 * μ)) * Real.exp (μ * t) +
            ((μ * v 0 - deriv v 0) / (2 * μ)) * Real.exp (-μ * t) := by rw [hdiff]; ring
  · rintro ⟨c₁, c₂, hv_eq⟩ t
    rw [funext hv_eq]
    have hc1 := ((contDiff_const (c := c₁)).mul (contDiff_exp_rate μ 2)).contDiffAt (x := t)
    have hc2 := ((contDiff_const (c := c₂)).mul (contDiff_exp_rate (-μ) 2)).contDiffAt (x := t)
    simp only [helmholtzDiff_apply, iteratedDeriv_fun_add hc1 hc2,
      iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]; ring

/-- Every linear combination of `exp(±μ₂ t)` and `exp(±μ₁ t)` lies in the kernel of
`ODE.biHelmholtzOp μ₁ μ₂`. -/
theorem biHelmholtzOp_exp_mode (μ₁ μ₂ A_pos E_pos E_neg A_neg t : ℝ) :
    biHelmholtzOp μ₁ μ₂
      (fun s ↦ A_pos * Real.exp (μ₂ * s) + E_pos * Real.exp (μ₁ * s) +
        E_neg * Real.exp (-μ₁ * s) + A_neg * Real.exp (-μ₂ * s)) t = 0 := by
  have he (a c : ℝ) : ContDiffAt ℝ 4 (fun s ↦ c * Real.exp (a * s)) t :=
    ((contDiff_const (c := c)).mul (contDiff_exp_rate a 4)).contDiffAt
  have h12 := (he μ₂ A_pos).add (he μ₁ E_pos)
  rw [biHelmholtzOp_add μ₁ μ₂ (h12.add (he (-μ₁) E_neg)) (he (-μ₂) A_neg),
    biHelmholtzOp_add μ₁ μ₂ h12 (he (-μ₁) E_neg),
    biHelmholtzOp_add μ₁ μ₂ (he μ₂ A_pos) (he μ₁ E_pos),
    biHelmholtzOp_smul, biHelmholtzOp_smul, biHelmholtzOp_smul, biHelmholtzOp_smul]
  simp only [biHelmholtzOp_apply, iteratedDeriv_exp_const_mul]; ring

private lemma tendsto_exp_neg_rate_atTop {a : ℝ} (ha : a < 0) :
    Tendsto (fun t : ℝ ↦ Real.exp (a * t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg ha tendsto_id)

private lemma tendsto_mode_mul_exp_neg_mu2_atTop {μ₁ μ₂ A_pos E_pos E_neg A_neg : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ < μ₂) :
    Tendsto (fun t : ℝ ↦
      (A_pos * Real.exp (μ₂ * t) + E_pos * Real.exp (μ₁ * t) +
        E_neg * Real.exp (-μ₁ * t) + A_neg * Real.exp (-μ₂ * t)) *
          Real.exp (-μ₂ * t)) atTop (𝓝 A_pos) := by
  have hrate (c a : ℝ) (ha : a < 0) : Tendsto (fun t : ℝ ↦ c * Real.exp (a * t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_exp_neg_rate_atTop ha).const_mul c
  have hsum : Tendsto (fun t : ℝ ↦ A_pos + E_pos * Real.exp ((μ₁ + -μ₂) * t) +
      E_neg * Real.exp ((-μ₁ + -μ₂) * t) + A_neg * Real.exp ((-μ₂ + -μ₂) * t))
      atTop (𝓝 A_pos) := by
    simpa only [add_zero] using ((tendsto_const_nhds.add (hrate E_pos _ (by linarith))).add
      (hrate E_neg _ (by linarith))).add (hrate A_neg _ (by linarith))
  refine hsum.congr fun t ↦ ?_
  symm
  calc _ = A_pos * Real.exp (μ₂ * t) * Real.exp (-μ₂ * t) +
        E_pos * Real.exp (μ₁ * t) * Real.exp (-μ₂ * t) +
        E_neg * Real.exp (-μ₁ * t) * Real.exp (-μ₂ * t) +
        A_neg * Real.exp (-μ₂ * t) * Real.exp (-μ₂ * t) := by ring
    _ = _ := by
      rw [mul_exp_rate_mul, mul_exp_rate_mul, mul_exp_rate_mul, mul_exp_rate_mul,
        show μ₂ + -μ₂ = 0 by ring, zero_mul, Real.exp_zero, mul_one]

private lemma tendsto_mode_mul_exp_pos_mu2_atBot {μ₁ μ₂ A_pos E_pos E_neg A_neg : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ < μ₂) :
    Tendsto (fun t : ℝ ↦
      (A_pos * Real.exp (μ₂ * t) + E_pos * Real.exp (μ₁ * t) +
        E_neg * Real.exp (-μ₁ * t) + A_neg * Real.exp (-μ₂ * t)) *
          Real.exp (μ₂ * t)) atBot (𝓝 A_neg) := by
  have htop := (tendsto_mode_mul_exp_neg_mu2_atTop (A_pos := A_neg) (E_pos := E_neg)
    (E_neg := E_pos) (A_neg := A_pos) hμ₁ hμ₁₂).comp Filter.tendsto_neg_atBot_atTop
  refine htop.congr fun t ↦ ?_
  dsimp only [Function.comp_apply]
  rw [show μ₂ * -t = -μ₂ * t by ring, show μ₁ * -t = -μ₁ * t by ring,
    show -μ₁ * -t = μ₁ * t by ring, show -μ₂ * -t = μ₂ * t by ring]; ring

/-- **Linear independence of the four exponential modes** `exp(±μ₂ t), exp(±μ₁ t)` when
`0 < μ₁ < μ₂`. -/
theorem eq_zero_of_biHelmholtz_exp_eq_zero {μ₁ μ₂ A_pos E_pos E_neg A_neg : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ < μ₂)
    (h : ∀ t : ℝ, A_pos * Real.exp (μ₂ * t) + E_pos * Real.exp (μ₁ * t) +
      E_neg * Real.exp (-μ₁ * t) + A_neg * Real.exp (-μ₂ * t) = 0) :
    A_pos = 0 ∧ E_pos = 0 ∧ E_neg = 0 ∧ A_neg = 0 := by
  have hA_pos : A_pos = 0 := tendsto_nhds_unique
    (tendsto_mode_mul_exp_neg_mu2_atTop hμ₁ hμ₁₂)
    (tendsto_const_nhds.congr fun t ↦ by rw [h t, zero_mul])
  have hA_neg : A_neg = 0 := tendsto_nhds_unique
    (tendsto_mode_mul_exp_pos_mu2_atBot hμ₁ hμ₁₂)
    (tendsto_const_nhds.congr fun t ↦ by rw [h t, zero_mul])
  have h_slow : ∀ t : ℝ, E_pos * Real.exp (μ₁ * t) + E_neg * Real.exp (-μ₁ * t) = 0 := fun t ↦ by
    have ht := h t; rw [hA_pos, hA_neg] at ht; linarith
  have h0_eval : E_pos + E_neg = 0 := by simpa using h_slow 0
  have h1_eval : E_pos * Real.exp μ₁ + E_neg * Real.exp (-μ₁) = 0 := by simpa using h_slow 1
  have hexp_ne : Real.exp μ₁ ≠ Real.exp (-μ₁) :=
    (Real.exp_strictMono (by linarith : -μ₁ < μ₁)).ne'
  have hE_diff : E_pos * (Real.exp μ₁ - Real.exp (-μ₁)) = 0 := by
    linear_combination h1_eval - Real.exp (-μ₁) * h0_eval
  have hE_pos : E_pos = 0 := (mul_eq_zero.mp hE_diff).resolve_right (sub_ne_zero.mpr hexp_ne)
  exact ⟨hA_pos, hE_pos, by linarith, hA_neg⟩

/-- **Uniqueness of four-mode exponential coefficients** when `0 < μ₁ < μ₂`. -/
theorem eq_of_biHelmholtz_exp_eq
    {μ₁ μ₂ A_pos E_pos E_neg A_neg A_pos' E_pos' E_neg' A_neg' : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ < μ₂)
    (h : ∀ t : ℝ, A_pos * Real.exp (μ₂ * t) + E_pos * Real.exp (μ₁ * t) +
        E_neg * Real.exp (-μ₁ * t) + A_neg * Real.exp (-μ₂ * t) =
      A_pos' * Real.exp (μ₂ * t) + E_pos' * Real.exp (μ₁ * t) +
        E_neg' * Real.exp (-μ₁ * t) + A_neg' * Real.exp (-μ₂ * t)) :
    A_pos = A_pos' ∧ E_pos = E_pos' ∧ E_neg = E_neg' ∧ A_neg = A_neg' := by
  obtain ⟨h1, h2, h3, h4⟩ := eq_zero_of_biHelmholtz_exp_eq_zero hμ₁ hμ₁₂
    (A_pos := A_pos - A_pos') (E_pos := E_pos - E_pos')
    (E_neg := E_neg - E_neg') (A_neg := A_neg - A_neg') (fun t ↦ by linarith [h t])
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2, sub_eq_zero.mp h3, sub_eq_zero.mp h4⟩

/-- **Homogeneous bi-Helmholtz classification**: for `0 < μ₁ < μ₂` and `h ∈ C⁴(ℝ)`,
`biHelmholtzOp μ₁ μ₂ h = 0` everywhere if and only if `h` is a linear combination of
`exp(μ₂ t)`, `exp(μ₁ t)`, `exp(-μ₁ t)`, and `exp(-μ₂ t)`. -/
theorem biHelmholtzOp_eq_zero_iff {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ < μ₂)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 4 h) :
    (∀ t, biHelmholtzOp μ₁ μ₂ h t = 0) ↔
      ∃ A_pos E_pos E_neg A_neg : ℝ, ∀ t : ℝ,
        h t = A_pos * Real.exp (μ₂ * t) + E_pos * Real.exp (μ₁ * t) +
          E_neg * Real.exp (-μ₁ * t) + A_neg * Real.exp (-μ₂ * t) := by
  constructor
  · intro hsol
    have hμ₂ : 0 < μ₂ := hμ₁.trans hμ₁₂
    have hh2 : ContDiff ℝ 2 h := hh.of_le (by decide)
    have hv_reg : ContDiff ℝ 2 (helmholtzDiff μ₁ h) :=
      (contDiff_two_iteratedDeriv_two hh).sub (contDiff_const.mul hh2)
    have hv_sol : ∀ t, helmholtzDiff μ₂ (helmholtzDiff μ₁ h) t = 0 := fun t ↦ by
      rw [← (biHelmholtzOp_eq_iterated_helmholtz μ₁ μ₂ hh t).2, hsol t]
    obtain ⟨b₁, b₂, hb⟩ := (helmholtzDiff_eq_zero_iff hμ₂ hv_reg).mp hv_sol
    have hgap : μ₂ ^ 2 - μ₁ ^ 2 ≠ 0 := by nlinarith
    let A_pos : ℝ := b₁ / (μ₂ ^ 2 - μ₁ ^ 2)
    let A_neg : ℝ := b₂ / (μ₂ ^ 2 - μ₁ ^ 2)
    let h₀ : ℝ → ℝ := fun t ↦ h t - A_pos * Real.exp (μ₂ * t) - A_neg * Real.exp (-μ₂ * t)
    have hh₀_reg : ContDiff ℝ 2 h₀ :=
      (hh2.sub ((contDiff_const (c := A_pos)).mul (contDiff_exp_rate μ₂ 2))).sub
        ((contDiff_const (c := A_neg)).mul (contDiff_exp_rate (-μ₂) 2))
    have hh₀_sol : ∀ t, helmholtzDiff μ₁ h₀ t = 0 := fun t ↦ by
      have hc (a c : ℝ) :=
        ((contDiff_const (c := c)).mul (contDiff_exp_rate a 2)).contDiffAt (x := t)
      have hiter : iteratedDeriv 2 h₀ t =
          iteratedDeriv 2 h t - A_pos * (μ₂ ^ 2 * Real.exp (μ₂ * t)) -
            A_neg * ((-μ₂) ^ 2 * Real.exp (-μ₂ * t)) := by
        dsimp [h₀]
        rw [iteratedDeriv_fun_sub (hh2.contDiffAt.sub (hc μ₂ A_pos)) (hc (-μ₂) A_neg),
          iteratedDeriv_fun_sub hh2.contDiffAt (hc μ₂ A_pos),
          iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
          iteratedDeriv_exp_const_mul, iteratedDeriv_exp_const_mul]
      simp only [helmholtzDiff_apply, hiter, h₀]
      have hbt := hb t; simp only [helmholtzDiff_apply] at hbt
      linear_combination hbt - (div_mul_cancel₀ b₁ hgap) * Real.exp (μ₂ * t) -
        (div_mul_cancel₀ b₂ hgap) * Real.exp (-μ₂ * t)
    obtain ⟨E_pos, E_neg, hE⟩ := (helmholtzDiff_eq_zero_iff hμ₁ hh₀_reg).mp hh₀_sol
    exact ⟨A_pos, E_pos, E_neg, A_neg, fun t ↦ by have ht := hE t; dsimp [h₀] at ht; linarith⟩
  · rintro ⟨A_pos, E_pos, E_neg, A_neg, hh_eq⟩ t
    rw [funext hh_eq]; exact biHelmholtzOp_exp_mode μ₁ μ₂ A_pos E_pos E_neg A_neg t

/-- **Unique four-mode representation** of homogeneous `C⁴` solutions of
`biHelmholtzOp μ₁ μ₂ h = 0` when `0 < μ₁ < μ₂`. -/
theorem existsUnique_exp_of_biHelmholtzOp_eq_zero {μ₁ μ₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ < μ₂) {h : ℝ → ℝ} (hh : ContDiff ℝ 4 h)
    (hsol : ∀ t, biHelmholtzOp μ₁ μ₂ h t = 0) :
    ∃! c : ℝ × ℝ × ℝ × ℝ, ∀ t : ℝ,
      h t = c.1 * Real.exp (μ₂ * t) + c.2.1 * Real.exp (μ₁ * t) +
        c.2.2.1 * Real.exp (-μ₁ * t) + c.2.2.2 * Real.exp (-μ₂ * t) := by
  obtain ⟨A_pos, E_pos, E_neg, A_neg, heq⟩ :=
    (biHelmholtzOp_eq_zero_iff hμ₁ hμ₁₂ hh).mp hsol
  refine ⟨(A_pos, E_pos, E_neg, A_neg), heq, ?_⟩
  rintro ⟨A_pos', E_pos', E_neg', A_neg'⟩ heq'
  obtain ⟨h1, h2, h3, h4⟩ :=
    eq_of_biHelmholtz_exp_eq hμ₁ hμ₁₂ (fun t ↦ (heq' t).symm.trans (heq t))
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

/-! ### 3. Fundamental Green Kernel and Classical `C⁴` Convolution Solver -/

/-- The **fundamental Green kernel** of `(D² - μ₁²)(D² - μ₂²)` on `ℝ`:
`K_{μ₁, μ₂}(t) = (2 μ₁ (μ₂² - μ₁²))⁻¹ exp(-μ₁ |t|) - (2 μ₂ (μ₂² - μ₁²))⁻¹ exp(-μ₂ |t|)`. -/
def biHelmholtzKernel (μ₁ μ₂ t : ℝ) : ℝ :=
  (2 * μ₁ * (μ₂ ^ 2 - μ₁ ^ 2))⁻¹ * Real.exp (-μ₁ * |t|) -
    (2 * μ₂ * (μ₂ ^ 2 - μ₁ ^ 2))⁻¹ * Real.exp (-μ₂ * |t|)

/-- Explicit function-level formula for `ODE.biHelmholtzKernel`. -/
theorem biHelmholtzKernel_def (μ₁ μ₂ : ℝ) :
    biHelmholtzKernel μ₁ μ₂ = fun t ↦
      (2 * μ₁ * (μ₂ ^ 2 - μ₁ ^ 2))⁻¹ * Real.exp (-μ₁ * |t|) -
        (2 * μ₂ * (μ₂ ^ 2 - μ₁ ^ 2))⁻¹ * Real.exp (-μ₂ * |t|) := by rfl

@[simp, grind =]
theorem biHelmholtzKernel_apply (μ₁ μ₂ t : ℝ) :
    biHelmholtzKernel μ₁ μ₂ t =
      (2 * μ₁ * (μ₂ ^ 2 - μ₁ ^ 2))⁻¹ * Real.exp (-μ₁ * |t|) -
        (2 * μ₂ * (μ₂ ^ 2 - μ₁ ^ 2))⁻¹ * Real.exp (-μ₂ * |t|) := by rfl

/-- Evenness of `ODE.biHelmholtzKernel` in the lag variable `t`. -/
theorem biHelmholtzKernel_even (μ₁ μ₂ t : ℝ) :
    biHelmholtzKernel μ₁ μ₂ (-t) = biHelmholtzKernel μ₁ μ₂ t := by
  simp [biHelmholtzKernel_apply, abs_neg]

/-- **Strict pointwise positivity** of `ODE.biHelmholtzKernel` everywhere on `ℝ` when
`0 < μ₁ < μ₂`. -/
theorem biHelmholtzKernel_pos {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ < μ₂) (t : ℝ) :
    0 < biHelmholtzKernel μ₁ μ₂ t := by
  have hgap : 0 < μ₂ ^ 2 - μ₁ ^ 2 := by nlinarith
  have hcoef : (2 * μ₂ * (μ₂ ^ 2 - μ₁ ^ 2))⁻¹ < (2 * μ₁ * (μ₂ ^ 2 - μ₁ ^ 2))⁻¹ :=
    inv_strictAnti₀ (by positivity) (by nlinarith)
  have hexp : Real.exp (-μ₂ * |t|) ≤ Real.exp (-μ₁ * |t|) :=
    Real.exp_le_exp.mpr (by nlinarith [abs_nonneg t])
  have hlt := lt_of_lt_of_le (mul_lt_mul_of_pos_right hcoef (Real.exp_pos _))
    (mul_le_mul_of_nonneg_left hexp (by positivity))
  rw [biHelmholtzKernel_apply]; linarith

/-- Specialization of `ODE.biHelmholtzKernel` at `(μ₁, μ₂) = (1/2, 3/2)`:
`K_{1/2, 3/2}(t) = (1/2) exp(-|t|/2) - (1/6) exp(-3 |t| / 2)`. -/
theorem biHelmholtzKernel_half_three_halves (t : ℝ) :
    biHelmholtzKernel (1 / 2) (3 / 2) t =
      (1 / 2) * Real.exp (-|t| / 2) - (1 / 6) * Real.exp (-3 * |t| / 2) := by
  rw [biHelmholtzKernel_apply, show -(1 / 2 : ℝ) * |t| = -|t| / 2 by ring,
    show -(3 / 2 : ℝ) * |t| = -3 * |t| / 2 by ring]; ring

/-- The **bi-Helmholtz Green convolution** `(K_{μ₁, μ₂} * F)(t) = ∫ s, K_{μ₁, μ₂}(t - s) F(s)`
on `ℝ`. -/
def biHelmholtzGreenConv (μ₁ μ₂ : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s : ℝ, biHelmholtzKernel μ₁ μ₂ (t - s) * F s

/-- Explicit function-level formula for `ODE.biHelmholtzGreenConv`. -/
theorem biHelmholtzGreenConv_def (μ₁ μ₂ : ℝ) (F : ℝ → ℝ) :
    biHelmholtzGreenConv μ₁ μ₂ F =
      fun t ↦ ∫ s : ℝ, biHelmholtzKernel μ₁ μ₂ (t - s) * F s := by rfl

@[simp, grind =]
theorem biHelmholtzGreenConv_apply (μ₁ μ₂ : ℝ) (F : ℝ → ℝ) (t : ℝ) :
    biHelmholtzGreenConv μ₁ μ₂ F t = ∫ s : ℝ, biHelmholtzKernel μ₁ μ₂ (t - s) * F s := by rfl

private def helmholtzGreenAux (μ : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s : ℝ, (2 * μ)⁻¹ * Real.exp (-μ * |t - s|) * F s

private lemma integrableOn_exp_abs_Iic {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-μ * |t - s|)) (Iic t) := by
  refine IntegrableOn.congr_fun
    ((integrableOn_exp_mul_Iic hμ t).const_mul (Real.exp (-μ * t))) ?_ measurableSet_Iic
  intro s hs; dsimp only; rw [abs_of_nonneg (sub_nonneg.mpr hs), ← Real.exp_add]; congr 1; ring

private lemma integrableOn_exp_abs_Ioi {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-μ * |t - s|)) (Ioi t) := by
  refine IntegrableOn.congr_fun
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hμ) t).const_mul (Real.exp (μ * t))) ?_
    measurableSet_Ioi
  intro s hs; dsimp only; rw [abs_of_neg (sub_neg.mpr hs), ← Real.exp_add]; congr 1; ring

private lemma integrable_exp_abs {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    Integrable (fun s : ℝ ↦ Real.exp (-μ * |t - s|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := t)]
  exact (integrableOn_exp_abs_Iic hμ t).union (integrableOn_exp_abs_Ioi hμ t)

private lemma integral_exp_abs {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    ∫ s : ℝ, Real.exp (-μ * |t - s|) = 2 / μ := by
  rw [← intervalIntegral.integral_Iic_add_Ioi
    (integrableOn_exp_abs_Iic hμ t) (integrableOn_exp_abs_Ioi hμ t)]
  have h1 : ∫ s in Iic t, Real.exp (-μ * |t - s|) =
      Real.exp (-μ * t) * ∫ s in Iic t, Real.exp (μ * s) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hs), ← Real.exp_add]; congr 1; ring
  have h2 : ∫ s in Ioi t, Real.exp (-μ * |t - s|) =
      Real.exp (μ * t) * ∫ s in Ioi t, Real.exp (-μ * s) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [abs_of_neg (sub_neg.mpr hs), ← Real.exp_add]; congr 1; ring
  rw [h1, h2, integral_exp_mul_Iic hμ t, integral_exp_mul_Ioi (neg_lt_zero.mpr hμ) t,
    neg_div_neg_eq]
  have e1 : Real.exp (-μ * t) * (Real.exp (μ * t) / μ) = 1 / μ := by
    rw [← mul_div_assoc, ← Real.exp_add, show -μ * t + μ * t = 0 by ring, Real.exp_zero]
  have e2 : Real.exp (μ * t) * (Real.exp (-μ * t) / μ) = 1 / μ := by
    rw [← mul_div_assoc, ← Real.exp_add, show μ * t + -μ * t = 0 by ring, Real.exp_zero]
  rw [e1, e2]; ring

private lemma integrable_biHelmholtzKernel_shift {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ < μ₂)
    (t : ℝ) : Integrable (fun s : ℝ ↦ biHelmholtzKernel μ₁ μ₂ (t - s)) :=
  ((integrable_exp_abs hμ₁ t).const_mul _).sub
    ((integrable_exp_abs (hμ₁.trans hμ₁₂) t).const_mul _)

private lemma integral_biHelmholtzKernel_shift {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ < μ₂)
    (t : ℝ) : ∫ s : ℝ, biHelmholtzKernel μ₁ μ₂ (t - s) = (μ₁ ^ 2 * μ₂ ^ 2)⁻¹ := by
  have hμ₂ : 0 < μ₂ := hμ₁.trans hμ₁₂
  have hgap : μ₂ ^ 2 - μ₁ ^ 2 ≠ 0 := by nlinarith
  have heq : (fun s : ℝ ↦ biHelmholtzKernel μ₁ μ₂ (t - s)) = fun s ↦
      (2 * μ₁ * (μ₂ ^ 2 - μ₁ ^ 2))⁻¹ * Real.exp (-μ₁ * |t - s|) -
        (2 * μ₂ * (μ₂ ^ 2 - μ₁ ^ 2))⁻¹ * Real.exp (-μ₂ * |t - s|) :=
    funext fun s ↦ biHelmholtzKernel_apply μ₁ μ₂ (t - s)
  rw [heq, integral_sub ((integrable_exp_abs hμ₁ t).const_mul _)
      ((integrable_exp_abs hμ₂ t).const_mul _),
    integral_const_mul, integral_const_mul, integral_exp_abs hμ₁ t, integral_exp_abs hμ₂ t]
  have h1 : μ₁ ≠ 0 := hμ₁.ne'; have h2 : μ₂ ≠ 0 := hμ₂.ne'
  field_simp [h1, h2, hgap]

/-- Exact `L¹` integral of the positive kernel `ODE.biHelmholtzKernel`:
`∫ s, biHelmholtzKernel μ₁ μ₂ s = (μ₁² μ₂²)⁻¹` for `0 < μ₁ < μ₂`. -/
theorem integral_biHelmholtzKernel {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ < μ₂) :
    ∫ s : ℝ, biHelmholtzKernel μ₁ μ₂ s = (μ₁ ^ 2 * μ₂ ^ 2)⁻¹ := by
  simpa only [zero_sub, biHelmholtzKernel_even] using integral_biHelmholtzKernel_shift hμ₁ hμ₁₂ 0

private lemma integrable_helmholtzGreenAux_integrand {μ M : ℝ} (hμ : 0 < μ)
    {F : ℝ → ℝ} (hF : Continuous F) (hbdd : ∀ s, |F s| ≤ M) (t : ℝ) :
    Integrable (fun s : ℝ ↦ (2 * μ)⁻¹ * Real.exp (-μ * |t - s|) * F s) := by
  refine ((integrable_exp_abs hμ t).const_mul ((2 * μ)⁻¹ * M)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with s
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (2 * μ)⁻¹),
    abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (hbdd s) (by positivity)).trans_eq (by ring)

private lemma integrableOn_exp_pos_mul_Iic {μ M : ℝ} (hμ : 0 < μ)
    {F : ℝ → ℝ} (hF : Continuous F) (hbdd : ∀ s, |F s| ≤ M) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (μ * s) * F s) (Iic t) := by
  refine ((integrableOn_exp_mul_Iic hμ t).const_mul M).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with s
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hbdd s) (Real.exp_pos _).le

private lemma integrableOn_exp_neg_mul_Ioi {μ M : ℝ} (hμ : 0 < μ)
    {F : ℝ → ℝ} (hF : Continuous F) (hbdd : ∀ s, |F s| ≤ M) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-μ * s) * F s) (Ioi t) := by
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hμ) t).const_mul M).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with s
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hbdd s) (Real.exp_pos _).le

private lemma helmholtzGreenAux_split {μ M : ℝ} (hμ : 0 < μ)
    {F : ℝ → ℝ} (hF : Continuous F) (hbdd : ∀ s, |F s| ≤ M) (t : ℝ) :
    helmholtzGreenAux μ F t =
      (2 * μ)⁻¹ * (Real.exp (-μ * t) * (∫ s in Iic t, Real.exp (μ * s) * F s) +
        Real.exp (μ * t) * (∫ s in Ioi t, Real.exp (-μ * s) * F s)) := by
  have hint := integrable_helmholtzGreenAux_integrand hμ hF hbdd t
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := t)
    hint.integrableOn hint.integrableOn
  rw [helmholtzGreenAux, ← hsplit]
  have h1 : ∫ s in Iic t, (2 * μ)⁻¹ * Real.exp (-μ * |t - s|) * F s =
      (2 * μ)⁻¹ * Real.exp (-μ * t) * ∫ s in Iic t, Real.exp (μ * s) * F s := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hs), show -μ * (t - s) = -μ * t + μ * s by ring,
      Real.exp_add]; ring
  have h2 : ∫ s in Ioi t, (2 * μ)⁻¹ * Real.exp (-μ * |t - s|) * F s =
      (2 * μ)⁻¹ * Real.exp (μ * t) * ∫ s in Ioi t, Real.exp (-μ * s) * F s := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [abs_of_neg (sub_neg.mpr hs), show -μ * -(t - s) = μ * t + -μ * s by ring,
      Real.exp_add]; ring
  rw [h1, h2]; ring

private lemma hasDerivAt_integral_Iic_exp_mul {μ M : ℝ} (hμ : 0 < μ)
    {F : ℝ → ℝ} (hF : Continuous F) (hbdd : ∀ s, |F s| ≤ M) (t : ℝ) :
    HasDerivAt (fun u ↦ ∫ s in Iic u, Real.exp (μ * s) * F s)
      (Real.exp (μ * t) * F t) t := by
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (μ * s) * F s) := by fun_prop
  have hd := (hasDerivAt_const t (∫ s in Iic (0 : ℝ), Real.exp (μ * s) * F s)).add
    (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt)
  refine hasDerivAt_congr_fn hd (fun u ↦ ?_) (zero_add _)
  have hsub := intervalIntegral.integral_Iic_sub_Iic
    (integrableOn_exp_pos_mul_Iic hμ hF hbdd 0) (integrableOn_exp_pos_mul_Iic hμ hF hbdd u)
  simp only [Pi.add_apply]; linarith

private lemma hasDerivAt_integral_Ioi_exp_mul {μ M : ℝ} (hμ : 0 < μ)
    {F : ℝ → ℝ} (hF : Continuous F) (hbdd : ∀ s, |F s| ≤ M) (t : ℝ) :
    HasDerivAt (fun u ↦ ∫ s in Ioi u, Real.exp (-μ * s) * F s)
      (-(Real.exp (-μ * t) * F t)) t := by
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (-μ * s) * F s) := by fun_prop
  have hd := (hasDerivAt_const t (∫ s in Ioi (0 : ℝ), Real.exp (-μ * s) * F s)).sub
    (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt)
  refine hasDerivAt_congr_fn hd (fun u ↦ ?_) (zero_sub _)
  have hsub := intervalIntegral.integral_Ioi_sub_Ioi'
    (integrableOn_exp_neg_mul_Ioi hμ hF hbdd 0) (integrableOn_exp_neg_mul_Ioi hμ hF hbdd u)
  simp only [Pi.sub_apply]; linarith

private def helmholtzGreenAuxDeriv (μ : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * (-Real.exp (-μ * t) * (∫ s in Iic t, Real.exp (μ * s) * F s) +
    Real.exp (μ * t) * (∫ s in Ioi t, Real.exp (-μ * s) * F s))

private lemma hasDerivAt_helmholtzGreenAux {μ M : ℝ} (hμ : 0 < μ)
    {F : ℝ → ℝ} (hF : Continuous F) (hbdd : ∀ s, |F s| ≤ M) (t : ℝ) :
    HasDerivAt (helmholtzGreenAux μ F) (helmholtzGreenAuxDeriv μ F t) t := by
  have he1 : HasDerivAt (fun u ↦ Real.exp (-μ * u)) (-μ * Real.exp (-μ * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-μ)).exp
  have he2 : HasDerivAt (fun u ↦ Real.exp (μ * u)) (μ * Real.exp (μ * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul μ).exp
  have hi1 := hasDerivAt_integral_Iic_exp_mul hμ hF hbdd t
  have hi2 := hasDerivAt_integral_Ioi_exp_mul hμ hF hbdd t
  refine hasDerivAt_congr_fn (((he1.mul hi1).add (he2.mul hi2)).const_mul (2 * μ)⁻¹)
    (fun u ↦ ?_) ?_
  · simp only [Pi.add_apply, Pi.mul_apply]; exact (helmholtzGreenAux_split hμ hF hbdd u).symm
  · dsimp [helmholtzGreenAuxDeriv]
    have hc1 : Real.exp (-μ * t) * (Real.exp (μ * t) * F t) = F t := by
      rw [← mul_assoc, ← Real.exp_add, show -μ * t + μ * t = 0 by ring, Real.exp_zero, one_mul]
    have hc2 : Real.exp (μ * t) * -(Real.exp (-μ * t) * F t) = -F t := by
      rw [mul_neg, ← mul_assoc, ← Real.exp_add, show μ * t + -μ * t = 0 by ring,
        Real.exp_zero, one_mul]
    rw [hc1, hc2]; have hμ_ne : μ ≠ 0 := hμ.ne'; field_simp [hμ_ne]; ring

private lemma hasDerivAt_helmholtzGreenAuxDeriv {μ M : ℝ} (hμ : 0 < μ)
    {F : ℝ → ℝ} (hF : Continuous F) (hbdd : ∀ s, |F s| ≤ M) (t : ℝ) :
    HasDerivAt (helmholtzGreenAuxDeriv μ F)
      (μ ^ 2 * helmholtzGreenAux μ F t - F t) t := by
  have he1 : HasDerivAt (fun u ↦ -Real.exp (-μ * u)) (μ * Real.exp (-μ * t)) t :=
    hasDerivAt_congr_fn (((hasDerivAt_id t).const_mul (-μ)).exp).neg (fun _ ↦ rfl)
      (by dsimp only [id]; ring)
  have he2 : HasDerivAt (fun u ↦ Real.exp (μ * u)) (μ * Real.exp (μ * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul μ).exp
  have hi1 := hasDerivAt_integral_Iic_exp_mul hμ hF hbdd t
  have hi2 := hasDerivAt_integral_Ioi_exp_mul hμ hF hbdd t
  refine hasDerivAt_congr_fn (((he1.mul hi1).add (he2.mul hi2)).const_mul (2 : ℝ)⁻¹)
    (fun _ ↦ rfl) ?_
  rw [helmholtzGreenAux_split hμ hF hbdd t]
  have hc1 : -Real.exp (-μ * t) * (Real.exp (μ * t) * F t) = -F t := by
    rw [neg_mul, ← mul_assoc, ← Real.exp_add, show -μ * t + μ * t = 0 by ring,
      Real.exp_zero, one_mul]
  have hc2 : Real.exp (μ * t) * -(Real.exp (-μ * t) * F t) = -F t := by
    rw [mul_neg, ← mul_assoc, ← Real.exp_add, show μ * t + -μ * t = 0 by ring,
      Real.exp_zero, one_mul]
  rw [hc1, hc2]; have hμ_ne : μ ≠ 0 := hμ.ne'; field_simp [hμ_ne]; ring

private lemma contDiff_two_helmholtzGreenAux {μ M : ℝ} (hμ : 0 < μ)
    {F : ℝ → ℝ} (hF : Continuous F) (hbdd : ∀ s, |F s| ≤ M) :
    ContDiff ℝ 2 (helmholtzGreenAux μ F) := by
  have hd1 : deriv (helmholtzGreenAux μ F) = helmholtzGreenAuxDeriv μ F :=
    funext fun t ↦ (hasDerivAt_helmholtzGreenAux hμ hF hbdd t).deriv
  have hd2 : deriv (helmholtzGreenAuxDeriv μ F) =
      fun t ↦ μ ^ 2 * helmholtzGreenAux μ F t - F t :=
    funext fun t ↦ (hasDerivAt_helmholtzGreenAuxDeriv hμ hF hbdd t).deriv
  have hdiff0 : Differentiable ℝ (helmholtzGreenAux μ F) :=
    fun t ↦ (hasDerivAt_helmholtzGreenAux hμ hF hbdd t).differentiableAt
  have hdiff1 : Differentiable ℝ (helmholtzGreenAuxDeriv μ F) :=
    fun t ↦ (hasDerivAt_helmholtzGreenAuxDeriv hμ hF hbdd t).differentiableAt
  have hc1 : ContDiff ℝ 1 (helmholtzGreenAuxDeriv μ F) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨hdiff1, by simp, ?_⟩
    rw [hd2]; exact contDiff_zero.mpr ((continuous_const.mul hdiff0.continuous).sub hF)
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨hdiff0, by simp, ?_⟩
  rwa [hd1]

private lemma iteratedDeriv_two_helmholtzGreenAux {μ M : ℝ} (hμ : 0 < μ)
    {F : ℝ → ℝ} (hF : Continuous F) (hbdd : ∀ s, |F s| ≤ M) (t : ℝ) :
    iteratedDeriv 2 (helmholtzGreenAux μ F) t = μ ^ 2 * helmholtzGreenAux μ F t - F t := by
  have hd1 : deriv (helmholtzGreenAux μ F) = helmholtzGreenAuxDeriv μ F :=
    funext fun s ↦ (hasDerivAt_helmholtzGreenAux hμ hF hbdd s).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1,
    (hasDerivAt_helmholtzGreenAuxDeriv hμ hF hbdd t).deriv]

private lemma biHelmholtzGreenConv_eq_partial_fractions {μ₁ μ₂ M : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ < μ₂) {F : ℝ → ℝ} (hF : Continuous F)
    (hbdd : ∀ s, |F s| ≤ M) (t : ℝ) :
    biHelmholtzGreenConv μ₁ μ₂ F t =
      (μ₂ ^ 2 - μ₁ ^ 2)⁻¹ * (helmholtzGreenAux μ₁ F t - helmholtzGreenAux μ₂ F t) := by
  have hμ₂ : 0 < μ₂ := hμ₁.trans hμ₁₂
  have hgap : μ₂ ^ 2 - μ₁ ^ 2 ≠ 0 := by nlinarith
  have hi1 := integrable_helmholtzGreenAux_integrand hμ₁ hF hbdd t
  have hi2 := integrable_helmholtzGreenAux_integrand hμ₂ hF hbdd t
  have heq : (fun s : ℝ ↦ biHelmholtzKernel μ₁ μ₂ (t - s) * F s) =
      fun s ↦ (μ₂ ^ 2 - μ₁ ^ 2)⁻¹ *
        ((2 * μ₁)⁻¹ * Real.exp (-μ₁ * |t - s|) * F s -
          (2 * μ₂)⁻¹ * Real.exp (-μ₂ * |t - s|) * F s) := by
    funext s; rw [biHelmholtzKernel_apply]
    have h1 : μ₁ ≠ 0 := hμ₁.ne'; have h2 : μ₂ ≠ 0 := hμ₂.ne'
    field_simp [h1, h2, hgap]
  rw [biHelmholtzGreenConv_apply, heq, integral_const_mul, integral_sub hi1 hi2,
    helmholtzGreenAux, helmholtzGreenAux]

private lemma iteratedDeriv_two_biHelmholtzGreenConv {μ₁ μ₂ M : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ < μ₂) {F : ℝ → ℝ} (hF : Continuous F)
    (hbdd : ∀ s, |F s| ≤ M) (t : ℝ) :
    iteratedDeriv 2 (biHelmholtzGreenConv μ₁ μ₂ F) t =
      (μ₂ ^ 2 - μ₁ ^ 2)⁻¹ *
        (μ₁ ^ 2 * helmholtzGreenAux μ₁ F t - μ₂ ^ 2 * helmholtzGreenAux μ₂ F t) := by
  have hμ₂ : 0 < μ₂ := hμ₁.trans hμ₁₂
  have hc1 := (contDiff_two_helmholtzGreenAux hμ₁ hF hbdd).contDiffAt (x := t)
  have hc2 := (contDiff_two_helmholtzGreenAux hμ₂ hF hbdd).contDiffAt (x := t)
  rw [funext (biHelmholtzGreenConv_eq_partial_fractions hμ₁ hμ₁₂ hF hbdd),
    iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub hc1 hc2,
    iteratedDeriv_two_helmholtzGreenAux hμ₁ hF hbdd t,
    iteratedDeriv_two_helmholtzGreenAux hμ₂ hF hbdd t]
  ring

/-- **Classical `C⁴` regularity** of `ODE.biHelmholtzGreenConv μ₁ μ₂ F` for any continuous
bounded forcing `F : ℝ → ℝ` when `0 < μ₁ < μ₂`. -/
theorem contDiff_biHelmholtzGreenConv {μ₁ μ₂ M : ℝ} (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ < μ₂)
    {F : ℝ → ℝ} (hF : Continuous F) (hbdd : ∀ t, |F t| ≤ M) :
    ContDiff ℝ 4 (biHelmholtzGreenConv μ₁ μ₂ F) := by
  have hμ₂ : 0 < μ₂ := hμ₁.trans hμ₁₂
  have hc_u1 := contDiff_two_helmholtzGreenAux hμ₁ hF hbdd
  have hc_u2 := contDiff_two_helmholtzGreenAux hμ₂ hF hbdd
  have hp_c2 : ContDiff ℝ 2 (biHelmholtzGreenConv μ₁ μ₂ F) := by
    rw [funext (biHelmholtzGreenConv_eq_partial_fractions hμ₁ hμ₁₂ hF hbdd)]
    exact contDiff_const.mul (hc_u1.sub hc_u2)
  have hd2_eq : deriv (deriv (biHelmholtzGreenConv μ₁ μ₂ F)) =
      fun t ↦ (μ₂ ^ 2 - μ₁ ^ 2)⁻¹ *
        (μ₁ ^ 2 * helmholtzGreenAux μ₁ F t - μ₂ ^ 2 * helmholtzGreenAux μ₂ F t) := by
    funext t
    have h2 := iteratedDeriv_two_biHelmholtzGreenConv hμ₁ hμ₁₂ hF hbdd t
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at h2
  have hd2_c2 : ContDiff ℝ 2 (deriv (deriv (biHelmholtzGreenConv μ₁ μ₂ F))) := by
    rw [hd2_eq]
    exact contDiff_const.mul ((contDiff_const.mul hc_u1).sub (contDiff_const.mul hc_u2))
  have hd1_diff : Differentiable ℝ (deriv (biHelmholtzGreenConv μ₁ μ₂ F)) := by
    simpa only [iteratedDeriv_one] using hp_c2.differentiable_iteratedDeriv 1 (by decide)
  have hd1_c3 : ContDiff ℝ 3 (deriv (biHelmholtzGreenConv μ₁ μ₂ F)) := by
    rw [show (3 : WithTop ℕ∞) = (2 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨hd1_diff, by simp, hd2_c2⟩
  rw [show (4 : WithTop ℕ∞) = (3 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hp_c2.differentiable (by decide), by simp, hd1_c3⟩

/-- **Pointwise Green inversion**: for any continuous bounded forcing `F : ℝ → ℝ` (`0 < μ₁ < μ₂`),
`p = biHelmholtzGreenConv μ₁ μ₂ F` solves `biHelmholtzOp μ₁ μ₂ p t = F t` everywhere on `ℝ`. -/
theorem biHelmholtzOp_biHelmholtzGreenConv {μ₁ μ₂ M : ℝ} (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ < μ₂)
    {F : ℝ → ℝ} (hF : Continuous F) (hbdd : ∀ t, |F t| ≤ M) (t : ℝ) :
    biHelmholtzOp μ₁ μ₂ (biHelmholtzGreenConv μ₁ μ₂ F) t = F t := by
  have hμ₂ : 0 < μ₂ := hμ₁.trans hμ₁₂
  have hgap : μ₂ ^ 2 - μ₁ ^ 2 ≠ 0 := by nlinarith
  have hc_u1 := (contDiff_two_helmholtzGreenAux hμ₁ hF hbdd).contDiffAt (x := t)
  have hc_u2 := (contDiff_two_helmholtzGreenAux hμ₂ hF hbdd).contDiffAt (x := t)
  have hd2_fun := funext (iteratedDeriv_two_biHelmholtzGreenConv hμ₁ hμ₁₂ hF hbdd)
  have hiter4 : iteratedDeriv 4 (biHelmholtzGreenConv μ₁ μ₂ F) t =
      iteratedDeriv 2 (iteratedDeriv 2 (biHelmholtzGreenConv μ₁ μ₂ F)) t := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [biHelmholtzOp_apply, hiter4, hd2_fun,
    biHelmholtzGreenConv_eq_partial_fractions hμ₁ hμ₁₂ hF hbdd t,
    iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_sub (contDiffAt_const.mul hc_u1) (contDiffAt_const.mul hc_u2),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_two_helmholtzGreenAux hμ₁ hF hbdd t,
    iteratedDeriv_two_helmholtzGreenAux hμ₂ hF hbdd t]
  dsimp only; field_simp [hgap]; ring

private lemma abs_helmholtzGreenAux_le {μ M : ℝ} (hμ : 0 < μ)
    {F : ℝ → ℝ} (hF : Continuous F) (hbdd : ∀ s, |F s| ≤ M) (t : ℝ) :
    |helmholtzGreenAux μ F t| ≤ M / μ ^ 2 := by
  have hint := integrable_helmholtzGreenAux_integrand hμ hF hbdd t
  calc |helmholtzGreenAux μ F t|
      = ‖∫ s : ℝ, (2 * μ)⁻¹ * Real.exp (-μ * |t - s|) * F s‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ s : ℝ, ‖(2 * μ)⁻¹ * Real.exp (-μ * |t - s|) * F s‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s : ℝ, (2 * μ)⁻¹ * M * Real.exp (-μ * |t - s|) := by
        refine integral_mono hint.norm ((integrable_exp_abs hμ t).const_mul _) fun s ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (2 * μ)⁻¹),
          abs_of_pos (Real.exp_pos _)]
        calc (2 * μ)⁻¹ * Real.exp (-μ * |t - s|) * |F s|
            ≤ (2 * μ)⁻¹ * Real.exp (-μ * |t - s|) * M :=
              mul_le_mul_of_nonneg_left (hbdd s) (by positivity)
          _ = (2 * μ)⁻¹ * M * Real.exp (-μ * |t - s|) := by ring
    _ = M / μ ^ 2 := by
        rw [integral_const_mul, integral_exp_abs hμ t]
        have hμ_ne : μ ≠ 0 := hμ.ne'; field_simp [hμ_ne]

private lemma abs_helmholtzGreenAuxDeriv_le {μ M : ℝ} (hμ : 0 < μ)
    {F : ℝ → ℝ} (hF : Continuous F) (hbdd : ∀ s, |F s| ≤ M) (t : ℝ) :
    |helmholtzGreenAuxDeriv μ F t| ≤ M / μ := by
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have hb1 : |∫ s in Iic t, Real.exp (μ * s) * F s| ≤ M * (Real.exp (μ * t) / μ) := by
    calc |∫ s in Iic t, Real.exp (μ * s) * F s|
        ≤ ∫ s in Iic t, ‖Real.exp (μ * s) * F s‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ s in Iic t, M * Real.exp (μ * s) := by
          refine integral_mono (integrableOn_exp_pos_mul_Iic hμ hF hbdd t).norm
            ((integrableOn_exp_mul_Iic hμ t).const_mul M) fun s ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
          exact mul_le_mul_of_nonneg_right (hbdd s) (Real.exp_pos _).le
      _ = M * (Real.exp (μ * t) / μ) := by rw [integral_const_mul, integral_exp_mul_Iic hμ t]
  have hb2 : |∫ s in Ioi t, Real.exp (-μ * s) * F s| ≤ M * (Real.exp (-μ * t) / μ) := by
    calc |∫ s in Ioi t, Real.exp (-μ * s) * F s|
        ≤ ∫ s in Ioi t, ‖Real.exp (-μ * s) * F s‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioi t, M * Real.exp (-μ * s) := by
          refine integral_mono (integrableOn_exp_neg_mul_Ioi hμ hF hbdd t).norm
            ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hμ) t).const_mul M) fun s ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
          exact mul_le_mul_of_nonneg_right (hbdd s) (Real.exp_pos _).le
      _ = M * (Real.exp (-μ * t) / μ) := by
          rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hμ) t, neg_div_neg_eq]
  have h_a : |-Real.exp (-μ * t) * (∫ s in Iic t, Real.exp (μ * s) * F s)| ≤ M / μ := by
    rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-μ * t) * |∫ s in Iic t, Real.exp (μ * s) * F s|
        ≤ Real.exp (-μ * t) * (M * (Real.exp (μ * t) / μ)) :=
          mul_le_mul_of_nonneg_left hb1 (Real.exp_pos _).le
      _ = M * (1 * Real.exp (-μ * t) * Real.exp (μ * t)) / μ := by ring
      _ = M / μ := by rw [mul_exp_rate_mul, show -μ + μ = 0 by ring, zero_mul, Real.exp_zero]; ring
  have h_b : |Real.exp (μ * t) * (∫ s in Ioi t, Real.exp (-μ * s) * F s)| ≤ M / μ := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (μ * t) * |∫ s in Ioi t, Real.exp (-μ * s) * F s|
        ≤ Real.exp (μ * t) * (M * (Real.exp (-μ * t) / μ)) :=
          mul_le_mul_of_nonneg_left hb2 (Real.exp_pos _).le
      _ = M * (1 * Real.exp (μ * t) * Real.exp (-μ * t)) / μ := by ring
      _ = M / μ := by rw [mul_exp_rate_mul, show μ + -μ = 0 by ring, zero_mul, Real.exp_zero]; ring
  rw [helmholtzGreenAuxDeriv, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹)]
  linarith [abs_add_le (-Real.exp (-μ * t) * (∫ s in Iic t, Real.exp (μ * s) * F s))
    (Real.exp (μ * t) * (∫ s in Ioi t, Real.exp (-μ * s) * F s))]

/-- **Sharp uniform `L^∞` bound** on `ODE.biHelmholtzGreenConv μ₁ μ₂ F`:
`|biHelmholtzGreenConv μ₁ μ₂ F t| ≤ (μ₁² μ₂²)⁻¹ M` whenever `|F| ≤ M` (`0 < μ₁ < μ₂`). -/
theorem abs_biHelmholtzGreenConv_le {μ₁ μ₂ M : ℝ} (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ < μ₂)
    {F : ℝ → ℝ} (hF : Continuous F) (hbdd : ∀ s, |F s| ≤ M) (t : ℝ) :
    |biHelmholtzGreenConv μ₁ μ₂ F t| ≤ (μ₁ ^ 2 * μ₂ ^ 2)⁻¹ * M := by
  have hker := integrable_biHelmholtzKernel_shift hμ₁ hμ₁₂ t
  have hint : Integrable (fun s : ℝ ↦ biHelmholtzKernel μ₁ μ₂ (t - s) * F s) := by
    refine (hker.mul_const M).mono' (hker.aestronglyMeasurable.mul hF.aestronglyMeasurable) ?_
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (biHelmholtzKernel_pos hμ₁ hμ₁₂ (t - s))]
    exact mul_le_mul_of_nonneg_left (hbdd s) (biHelmholtzKernel_pos hμ₁ hμ₁₂ (t - s)).le
  calc |biHelmholtzGreenConv μ₁ μ₂ F t|
      ≤ ∫ s : ℝ, ‖biHelmholtzKernel μ₁ μ₂ (t - s) * F s‖ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ s : ℝ, biHelmholtzKernel μ₁ μ₂ (t - s) * M := by
        refine integral_mono hint.norm (hker.mul_const M) fun s ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (biHelmholtzKernel_pos hμ₁ hμ₁₂ (t - s))]
        exact mul_le_mul_of_nonneg_left (hbdd s) (biHelmholtzKernel_pos hμ₁ hμ₁₂ (t - s)).le
    _ = (μ₁ ^ 2 * μ₂ ^ 2)⁻¹ * M := by
        rw [integral_mul_const, integral_biHelmholtzKernel_shift hμ₁ hμ₁₂ t]

/-- **Uniform `C²` norm bound** on `p = biHelmholtzGreenConv μ₁ μ₂ F`: there exists `C > 0`
depending only on `μ₁, μ₂` (`0 < μ₁ < μ₂`) such that
`|p t| + |deriv p t| + |iteratedDeriv 2 p t| ≤ C * M` for all continuous `F` with `|F| ≤ M`. -/
theorem exists_c2_bound_biHelmholtzGreenConv {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ < μ₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : ℝ → ℝ} {M : ℝ}, Continuous F → (∀ s, |F s| ≤ M) → ∀ t : ℝ,
      |biHelmholtzGreenConv μ₁ μ₂ F t| + |deriv (biHelmholtzGreenConv μ₁ μ₂ F) t| +
        |iteratedDeriv 2 (biHelmholtzGreenConv μ₁ μ₂ F) t| ≤ C * M := by
  have hμ₂ : 0 < μ₂ := hμ₁.trans hμ₁₂
  have hgap : 0 < μ₂ ^ 2 - μ₁ ^ 2 := by nlinarith
  let C : ℝ := (μ₁ ^ 2 * μ₂ ^ 2)⁻¹ + (μ₂ ^ 2 - μ₁ ^ 2)⁻¹ * (μ₁⁻¹ + μ₂⁻¹ + 2)
  refine ⟨C, by positivity, fun {F M} hF hbdd t ↦ ?_⟩
  have h0 := abs_biHelmholtzGreenConv_le hμ₁ hμ₁₂ hF hbdd t
  have hd1 : deriv (biHelmholtzGreenConv μ₁ μ₂ F) t =
      (μ₂ ^ 2 - μ₁ ^ 2)⁻¹ *
        (helmholtzGreenAuxDeriv μ₁ F t - helmholtzGreenAuxDeriv μ₂ F t) := by
    rw [funext (biHelmholtzGreenConv_eq_partial_fractions hμ₁ hμ₁₂ hF hbdd)]
    exact (((hasDerivAt_helmholtzGreenAux hμ₁ hF hbdd t).sub
      (hasDerivAt_helmholtzGreenAux hμ₂ hF hbdd t)).const_mul (μ₂ ^ 2 - μ₁ ^ 2)⁻¹).deriv
  have h1 : |deriv (biHelmholtzGreenConv μ₁ μ₂ F) t| ≤
      (μ₂ ^ 2 - μ₁ ^ 2)⁻¹ * (μ₁⁻¹ + μ₂⁻¹) * M := by
    rw [hd1, abs_mul, abs_of_pos (inv_pos.mpr hgap)]
    have hb1 := abs_helmholtzGreenAuxDeriv_le hμ₁ hF hbdd t
    have hb2 := abs_helmholtzGreenAuxDeriv_le hμ₂ hF hbdd t
    have hsub : |helmholtzGreenAuxDeriv μ₁ F t - helmholtzGreenAuxDeriv μ₂ F t| ≤
        (μ₁⁻¹ + μ₂⁻¹) * M :=
      (abs_sub _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_left hsub (inv_pos.mpr hgap).le).trans_eq (by ring)
  have h2 : |iteratedDeriv 2 (biHelmholtzGreenConv μ₁ μ₂ F) t| ≤
      (μ₂ ^ 2 - μ₁ ^ 2)⁻¹ * 2 * M := by
    rw [iteratedDeriv_two_biHelmholtzGreenConv hμ₁ hμ₁₂ hF hbdd t,
      abs_mul, abs_of_pos (inv_pos.mpr hgap)]
    have hs1 : |μ₁ ^ 2 * helmholtzGreenAux μ₁ F t| ≤ M := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < μ₁ ^ 2)]
      exact (mul_le_mul_of_nonneg_left (abs_helmholtzGreenAux_le hμ₁ hF hbdd t)
        (by positivity)).trans_eq (mul_div_cancel₀ M (by positivity))
    have hs2 : |μ₂ ^ 2 * helmholtzGreenAux μ₂ F t| ≤ M := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < μ₂ ^ 2)]
      exact (mul_le_mul_of_nonneg_left (abs_helmholtzGreenAux_le hμ₂ hF hbdd t)
        (by positivity)).trans_eq (mul_div_cancel₀ M (by positivity))
    have hsub : |μ₁ ^ 2 * helmholtzGreenAux μ₁ F t - μ₂ ^ 2 * helmholtzGreenAux μ₂ F t| ≤
        2 * M := by
      have ht := abs_sub (μ₁ ^ 2 * helmholtzGreenAux μ₁ F t) (μ₂ ^ 2 * helmholtzGreenAux μ₂ F t)
      linarith
    exact (mul_le_mul_of_nonneg_left hsub (inv_pos.mpr hgap).le).trans_eq (by ring)
  dsimp [C]; linarith

/-- **Order preservation (positivity)** of `ODE.biHelmholtzGreenConv`: if `0 ≤ F` everywhere on
`ℝ` (`0 < μ₁ < μ₂`), then `0 ≤ biHelmholtzGreenConv μ₁ μ₂ F t` for all `t ∈ ℝ`. -/
theorem biHelmholtzGreenConv_nonneg {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ < μ₂)
    {F : ℝ → ℝ} (hF : ∀ s, 0 ≤ F s) (t : ℝ) :
    0 ≤ biHelmholtzGreenConv μ₁ μ₂ F t := by
  rw [biHelmholtzGreenConv_apply]
  exact integral_nonneg fun s ↦
    mul_nonneg (biHelmholtzKernel_pos hμ₁ hμ₁₂ (t - s)).le (hF s)

/-! ### 4. Sub-Exponential Asymptotic Mode Elimination -/

private lemma tendsto_bdd_mul_exp_neg_atTop {p : ℝ → ℝ} {B a : ℝ} (ha : 0 < a)
    (hp : ∀ t, |p t| ≤ B) :
    Tendsto (fun t : ℝ ↦ p t * Real.exp (-a * t)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ ↦ B * Real.exp (-a * t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_exp_neg_rate_atTop (neg_lt_zero.mpr ha)).const_mul B
  refine squeeze_zero_norm (fun t ↦ ?_) h0
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (hp t) (Real.exp_pos _).le

private lemma tendsto_bdd_mul_exp_pos_atBot {p : ℝ → ℝ} {B a : ℝ} (ha : 0 < a)
    (hp : ∀ t, |p t| ≤ B) :
    Tendsto (fun t : ℝ ↦ p t * Real.exp (a * t)) atBot (𝓝 0) := by
  have htop := (tendsto_bdd_mul_exp_neg_atTop (p := fun t ↦ p (-t)) ha
    (fun t ↦ hp (-t))).comp Filter.tendsto_neg_atBot_atTop
  exact htop.congr fun t ↦ by dsimp only [Function.comp_apply]; rw [neg_neg]; congr 2; ring

/-- **Sub-exponential fast-mode elimination**: if `m ∈ C⁴(ℝ)` solves `biHelmholtzOp μ₁ μ₂ m = F`
for continuous bounded `F` (`0 < μ₁ < μ₂`) and satisfies `m(t) exp(-μ₂ t) → 0` as `t → +∞` and
`m(t) exp(μ₂ t) → 0` as `t → -∞`, then `m` decomposes as
`biHelmholtzGreenConv μ₁ μ₂ F + E_pos exp(μ₁ t) + E_neg exp(-μ₁ t)`. -/
theorem eq_biHelmholtzGreenConv_add_modes_of_subexponential {μ₁ μ₂ M : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ < μ₂) {m F : ℝ → ℝ} (hm : ContDiff ℝ 4 m)
    (hF : Continuous F) (hbdd : ∀ t, |F t| ≤ M)
    (hsol : ∀ t, biHelmholtzOp μ₁ μ₂ m t = F t)
    (h_top : Tendsto (fun t ↦ m t * Real.exp (-μ₂ * t)) atTop (𝓝 0))
    (h_bot : Tendsto (fun t ↦ m t * Real.exp (μ₂ * t)) atBot (𝓝 0)) :
    ∃ E_pos E_neg : ℝ, ∀ t : ℝ,
      m t = biHelmholtzGreenConv μ₁ μ₂ F t + E_pos * Real.exp (μ₁ * t) +
        E_neg * Real.exp (-μ₁ * t) := by
  have hμ₂ : 0 < μ₂ := hμ₁.trans hμ₁₂
  let p := biHelmholtzGreenConv μ₁ μ₂ F
  have hp_c4 : ContDiff ℝ 4 p := contDiff_biHelmholtzGreenConv hμ₁ hμ₁₂ hF hbdd
  have hp_bdd := abs_biHelmholtzGreenConv_le hμ₁ hμ₁₂ hF hbdd
  have hh_sol : ∀ t, biHelmholtzOp μ₁ μ₂ (fun s ↦ m s - p s) t = 0 := fun t ↦ by
    rw [biHelmholtzOp_sub μ₁ μ₂ hm.contDiffAt hp_c4.contDiffAt, hsol t,
      biHelmholtzOp_biHelmholtzGreenConv hμ₁ hμ₁₂ hF hbdd t, sub_self]
  obtain ⟨A_pos, E_pos, E_neg, A_neg, hh_eq⟩ :=
    (biHelmholtzOp_eq_zero_iff hμ₁ hμ₁₂ (hm.sub hp_c4)).mp hh_sol
  have hh_top0 : Tendsto (fun t ↦ (m t - p t) * Real.exp (-μ₂ * t)) atTop (𝓝 0) := by
    simpa only [sub_self] using
      (h_top.sub (tendsto_bdd_mul_exp_neg_atTop hμ₂ hp_bdd)).congr fun t ↦ (sub_mul _ _ _).symm
  have hh_bot0 : Tendsto (fun t ↦ (m t - p t) * Real.exp (μ₂ * t)) atBot (𝓝 0) := by
    simpa only [sub_self] using
      (h_bot.sub (tendsto_bdd_mul_exp_pos_atBot hμ₂ hp_bdd)).congr fun t ↦ (sub_mul _ _ _).symm
  have hA_pos : A_pos = 0 := tendsto_nhds_unique
    ((tendsto_mode_mul_exp_neg_mu2_atTop hμ₁ hμ₁₂).congr fun t ↦ by rw [← hh_eq t]) hh_top0
  have hA_neg : A_neg = 0 := tendsto_nhds_unique
    ((tendsto_mode_mul_exp_pos_mu2_atBot hμ₁ hμ₁₂).congr fun t ↦ by rw [← hh_eq t]) hh_bot0
  refine ⟨E_pos, E_neg, fun t ↦ ?_⟩
  have ht := hh_eq t; rw [hA_pos, hA_neg] at ht; dsimp [p] at ht; linarith

/-- **Slow-exponential bound corollary**: if `|m(t)| ≤ C₀ exp(μ₁ |t|)` everywhere on `ℝ`
(`0 < μ₁ < μ₂`), then
`m(t) = biHelmholtzGreenConv μ₁ μ₂ F t + E_pos exp(μ₁ t) + E_neg exp(-μ₁ t)`. -/
theorem eq_biHelmholtzGreenConv_add_modes_of_exp_le {μ₁ μ₂ M C₀ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ < μ₂) {m F : ℝ → ℝ} (hm : ContDiff ℝ 4 m)
    (hF : Continuous F) (hbdd : ∀ t, |F t| ≤ M)
    (hsol : ∀ t, biHelmholtzOp μ₁ μ₂ m t = F t)
    (hm_le : ∀ t, |m t| ≤ C₀ * Real.exp (μ₁ * |t|)) :
    ∃ E_pos E_neg : ℝ, ∀ t : ℝ,
      m t = biHelmholtzGreenConv μ₁ μ₂ F t + E_pos * Real.exp (μ₁ * t) +
        E_neg * Real.exp (-μ₁ * t) := by
  have htop_maj : Tendsto (fun t : ℝ ↦ C₀ * Real.exp ((μ₁ - μ₂) * t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_exp_neg_rate_atTop (by linarith : μ₁ - μ₂ < 0)).const_mul C₀
  have h_top : Tendsto (fun t ↦ m t * Real.exp (-μ₂ * t)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ htop_maj
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right (hm_le t) (Real.exp_pos _).le).trans_eq
      (by rw [abs_of_nonneg ht, mul_exp_rate_mul]; congr 2)
  have h_bot : Tendsto (fun t ↦ m t * Real.exp (μ₂ * t)) atBot (𝓝 0) := by
    have hcomp : Tendsto (fun t : ℝ ↦ m (-t) * Real.exp (-μ₂ * t)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ htop_maj
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_right (hm_le (-t)) (Real.exp_pos _).le).trans_eq
        (by rw [abs_neg, abs_of_nonneg ht, mul_exp_rate_mul]; congr 2)
    exact (hcomp.comp Filter.tendsto_neg_atBot_atTop).congr fun t ↦ by
      dsimp only [Function.comp_apply]; rw [neg_neg]; congr 2; ring
  exact eq_biHelmholtzGreenConv_add_modes_of_subexponential hμ₁ hμ₁₂ hm hF hbdd hsol h_top h_bot

private lemma tendsto_decomp_mul_exp_neg_mu1_atTop {μ₁ μ₂ M E_pos E_neg : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ < μ₂) {m F : ℝ → ℝ} (hF : Continuous F)
    (hbdd : ∀ t, |F t| ≤ M)
    (hm_eq : ∀ t, m t = biHelmholtzGreenConv μ₁ μ₂ F t + E_pos * Real.exp (μ₁ * t) +
      E_neg * Real.exp (-μ₁ * t)) :
    Tendsto (fun t ↦ m t * Real.exp (-μ₁ * t)) atTop (𝓝 E_pos) := by
  have hp := tendsto_bdd_mul_exp_neg_atTop hμ₁ (abs_biHelmholtzGreenConv_le hμ₁ hμ₁₂ hF hbdd)
  have hneg : Tendsto (fun t ↦ E_neg * Real.exp ((-μ₁ + -μ₁) * t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_exp_neg_rate_atTop (by linarith : -μ₁ + -μ₁ < 0)).const_mul E_neg
  have hsum : Tendsto (fun t ↦ biHelmholtzGreenConv μ₁ μ₂ F t * Real.exp (-μ₁ * t) +
      E_pos + E_neg * Real.exp ((-μ₁ + -μ₁) * t)) atTop (𝓝 E_pos) := by
    simpa only [zero_add, add_zero] using (hp.add tendsto_const_nhds).add hneg
  refine hsum.congr fun t ↦ ?_
  symm; rw [hm_eq t]
  calc _ = biHelmholtzGreenConv μ₁ μ₂ F t * Real.exp (-μ₁ * t) +
        E_pos * Real.exp (μ₁ * t) * Real.exp (-μ₁ * t) +
        E_neg * Real.exp (-μ₁ * t) * Real.exp (-μ₁ * t) := by ring
    _ = _ := by
      rw [mul_exp_rate_mul, mul_exp_rate_mul, show μ₁ + -μ₁ = 0 by ring, zero_mul,
        Real.exp_zero, mul_one]

private lemma tendsto_decomp_mul_exp_pos_mu1_atBot {μ₁ μ₂ M E_pos E_neg : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ < μ₂) {m F : ℝ → ℝ} (hF : Continuous F)
    (hbdd : ∀ t, |F t| ≤ M)
    (hm_eq : ∀ t, m t = biHelmholtzGreenConv μ₁ μ₂ F t + E_pos * Real.exp (μ₁ * t) +
      E_neg * Real.exp (-μ₁ * t)) :
    Tendsto (fun t ↦ m t * Real.exp (μ₁ * t)) atBot (𝓝 E_neg) := by
  have hp := tendsto_bdd_mul_exp_pos_atBot hμ₁ (abs_biHelmholtzGreenConv_le hμ₁ hμ₁₂ hF hbdd)
  have hpos : Tendsto (fun t ↦ E_pos * Real.exp ((μ₁ + μ₁) * t)) atBot (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ ↦ E_pos * Real.exp (-(μ₁ + μ₁) * t)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_exp_neg_rate_atTop (by linarith : -(μ₁ + μ₁) < 0)).const_mul E_pos
    exact (ht.comp Filter.tendsto_neg_atBot_atTop).congr fun t ↦ by
      dsimp only [Function.comp_apply]; congr 2; ring
  have hsum : Tendsto (fun t ↦ biHelmholtzGreenConv μ₁ μ₂ F t * Real.exp (μ₁ * t) +
      E_pos * Real.exp ((μ₁ + μ₁) * t) + E_neg) atBot (𝓝 E_neg) := by
    simpa only [zero_add, add_zero] using (hp.add hpos).add tendsto_const_nhds
  refine hsum.congr fun t ↦ ?_
  symm; rw [hm_eq t]
  calc _ = biHelmholtzGreenConv μ₁ μ₂ F t * Real.exp (μ₁ * t) +
        E_pos * Real.exp (μ₁ * t) * Real.exp (μ₁ * t) +
        E_neg * Real.exp (-μ₁ * t) * Real.exp (μ₁ * t) := by ring
    _ = _ := by
      rw [mul_exp_rate_mul, mul_exp_rate_mul, show -μ₁ + μ₁ = 0 by ring, zero_mul,
        Real.exp_zero, mul_one]

/-- **Nonnegativity of slow-mode amplitudes**: if `m(t) = biHelmholtzGreenConv μ₁ μ₂ F t +
E_pos exp(μ₁ t) + E_neg exp(-μ₁ t)` is nonnegative on `ℝ`, then `0 ≤ E_pos` and `0 ≤ E_neg`. -/
theorem nonneg_modes_of_biHelmholtzGreenConv_add_modes {μ₁ μ₂ M E_pos E_neg : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ < μ₂) {m F : ℝ → ℝ} (hF : Continuous F)
    (hbdd : ∀ t, |F t| ≤ M)
    (hm_eq : ∀ t, m t = biHelmholtzGreenConv μ₁ μ₂ F t + E_pos * Real.exp (μ₁ * t) +
      E_neg * Real.exp (-μ₁ * t))
    (hm_nonneg : ∀ t, 0 ≤ m t) :
    0 ≤ E_pos ∧ 0 ≤ E_neg :=
  ⟨ge_of_tendsto' (tendsto_decomp_mul_exp_neg_mu1_atTop hμ₁ hμ₁₂ hF hbdd hm_eq)
      fun t ↦ mul_nonneg (hm_nonneg t) (Real.exp_pos _).le,
    ge_of_tendsto' (tendsto_decomp_mul_exp_pos_mu1_atBot hμ₁ hμ₁₂ hF hbdd hm_eq)
      fun t ↦ mul_nonneg (hm_nonneg t) (Real.exp_pos _).le⟩

/-- **Negative-end mode elimination**: if `exp(μ₁ t) m(t) → 0` as `t → -∞`, then `E_neg = 0`
and `m` is uniformly bounded on `(-∞, 0]`. -/
theorem mode_neg_eq_zero_of_tendsto_atBot {μ₁ μ₂ M E_pos E_neg : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ < μ₂) {m F : ℝ → ℝ} (hF : Continuous F)
    (hbdd : ∀ t, |F t| ≤ M)
    (hm_eq : ∀ t, m t = biHelmholtzGreenConv μ₁ μ₂ F t + E_pos * Real.exp (μ₁ * t) +
      E_neg * Real.exp (-μ₁ * t))
    (h_bot : Tendsto (fun t ↦ Real.exp (μ₁ * t) * m t) atBot (𝓝 0)) :
    E_neg = 0 ∧ ∃ B : ℝ, ∀ t ∈ Iic (0 : ℝ), |m t| ≤ B := by
  have hE_neg : E_neg = 0 := tendsto_nhds_unique
    (tendsto_decomp_mul_exp_pos_mu1_atBot hμ₁ hμ₁₂ hF hbdd hm_eq)
    (h_bot.congr fun t ↦ mul_comm _ _)
  refine ⟨hE_neg, ⟨(μ₁ ^ 2 * μ₂ ^ 2)⁻¹ * M + |E_pos|, fun t (ht : t ≤ 0) ↦ ?_⟩⟩
  rw [hm_eq t, hE_neg, zero_mul, add_zero]
  have hexp : Real.exp (μ₁ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have he : |E_pos * Real.exp (μ₁ * t)| ≤ |E_pos| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left hexp (abs_nonneg _)).trans_eq (mul_one _)
  exact (abs_add_le _ _).trans (add_le_add (abs_biHelmholtzGreenConv_le hμ₁ hμ₁₂ hF hbdd t) he)

/-! ### 5. Autonomous Nonlinear Translation Rigidity -/

private def polyCutoff (R t : ℝ) : ℝ := (1 - (t / R) ^ 2) ^ 3

private def polyCutoffDeriv1 (R t : ℝ) : ℝ := -6 * t / R ^ 2 * (1 - (t / R) ^ 2) ^ 2

private def polyCutoffDeriv2 (R t : ℝ) : ℝ :=
  -6 / R ^ 2 * (1 - (t / R) ^ 2) ^ 2 + 24 * t ^ 2 / R ^ 4 * (1 - (t / R) ^ 2)

private lemma hasDerivAt_polyCutoff {R : ℝ} (hR : R ≠ 0) (t : ℝ) :
    HasDerivAt (polyCutoff R) (polyCutoffDeriv1 R t) t := by
  have hd : HasDerivAt (fun s ↦ s / R) R⁻¹ t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const R⁻¹
  refine hasDerivAt_congr_fn (((hasDerivAt_const t (1 : ℝ)).sub (hd.pow 2)).pow 3)
    (fun _ ↦ rfl) ?_
  simp only [Pi.sub_apply, Pi.pow_apply]; dsimp [polyCutoffDeriv1]; field_simp [hR]; ring

private lemma hasDerivAt_polyCutoffDeriv1 {R : ℝ} (hR : R ≠ 0) (t : ℝ) :
    HasDerivAt (polyCutoffDeriv1 R) (polyCutoffDeriv2 R t) t := by
  have h1 : HasDerivAt (fun s ↦ -6 * s / R ^ 2) (-6 / R ^ 2) t :=
    hasDerivAt_congr_fn ((hasDerivAt_id t).const_mul (-6 / R ^ 2))
      (fun s ↦ by dsimp only [id]; ring) (mul_one _)
  have hd : HasDerivAt (fun s ↦ s / R) R⁻¹ t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const R⁻¹
  refine hasDerivAt_congr_fn (h1.mul (((hasDerivAt_const t (1 : ℝ)).sub (hd.pow 2)).pow 2))
    (fun _ ↦ rfl) ?_
  simp only [Pi.sub_apply, Pi.pow_apply]; dsimp [polyCutoffDeriv2]; field_simp [hR]; ring

private lemma abs_polyCutoffDeriv2_le {R t : ℝ} (hR : 0 < R) (ht : |t| ≤ R) :
    |polyCutoffDeriv2 R t| ≤ 30 / R ^ 2 := by
  have htr : |t / R| ≤ 1 := by rw [abs_div, abs_of_pos hR]; exact (div_le_one hR).mpr ht
  have hsq : (t / R) ^ 2 ≤ 1 := by
    have h := sq_le_sq.mpr (show |t / R| ≤ |1| by simpa using htr); simpa using h
  have h1m0 : 0 ≤ 1 - (t / R) ^ 2 := by linarith
  have h1m1 : 1 - (t / R) ^ 2 ≤ 1 := by linarith [sq_nonneg (t / R)]
  have ht2 : t ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hR])
  have hp1 : |-6 / R ^ 2 * (1 - (t / R) ^ 2) ^ 2| ≤ 6 / R ^ 2 := by
    rw [abs_mul, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6),
      abs_of_pos (pow_pos hR 2), abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (by nlinarith : (1 - (t / R) ^ 2) ^ 2 ≤ 1)
      (by positivity)).trans_eq (mul_one _)
  have hp2 : |24 * t ^ 2 / R ^ 4 * (1 - (t / R) ^ 2)| ≤ 24 / R ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    have hq : 24 * t ^ 2 / R ^ 4 ≤ 24 / R ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos hR 4) (pow_pos hR 2)]; nlinarith [sq_nonneg R]
    exact (mul_le_mul hq h1m1 h1m0 (by positivity)).trans_eq (mul_one _)
  rw [polyCutoffDeriv2]
  exact ((abs_add_le _ _).trans (add_le_add hp1 hp2)).trans_eq (by ring)

private def energyFlux (S R : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  polyCutoff R t * w t * iteratedDeriv 3 w t -
    (polyCutoffDeriv1 R t * w t + polyCutoff R t * deriv w t) * iteratedDeriv 2 w t +
    polyCutoffDeriv1 R t * (deriv w t) ^ 2 -
    S * (polyCutoff R t * w t * deriv w t - 2⁻¹ * polyCutoffDeriv1 R t * (w t) ^ 2)

private lemma hasDerivAt_energyFlux {S R : ℝ} (hR : R ≠ 0) {w : ℝ → ℝ}
    (hw : ContDiff ℝ 4 w) (t : ℝ) :
    HasDerivAt (energyFlux S R w)
      (polyCutoff R t * w t * (iteratedDeriv 4 w t - S * iteratedDeriv 2 w t) -
        polyCutoff R t * ((iteratedDeriv 2 w t) ^ 2 + S * (deriv w t) ^ 2) -
        polyCutoffDeriv2 R t *
          (w t * iteratedDeriv 2 w t - (deriv w t) ^ 2 - (S / 2) * (w t) ^ 2)) t := by
  have hφ0 := hasDerivAt_polyCutoff hR t
  have hφ1 := hasDerivAt_polyCutoffDeriv1 hR t
  have hw0 : HasDerivAt w (deriv w t) t := ((hw.differentiable (by decide)) t).hasDerivAt
  have hd1 : Differentiable ℝ (deriv w) := by
    simpa only [iteratedDeriv_one] using hw.differentiable_iteratedDeriv 1 (by decide)
  have hw1 : HasDerivAt (deriv w) (iteratedDeriv 2 w t) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hd1 t).hasDerivAt
  have hw2 : HasDerivAt (iteratedDeriv 2 w) (iteratedDeriv 3 w t) t := by
    rw [iteratedDeriv_succ (n := 2)]
    exact ((hw.differentiable_iteratedDeriv 2 (by decide)) t).hasDerivAt
  have hw3 : HasDerivAt (iteratedDeriv 3 w) (iteratedDeriv 4 w t) t := by
    rw [iteratedDeriv_succ (n := 3)]
    exact ((hw.differentiable_iteratedDeriv 3 (by decide)) t).hasDerivAt
  have hd := ((((hφ0.mul hw0).mul hw3).sub
    (((hφ1.mul hw0).add (hφ0.mul hw1)).mul hw2)).add (hφ1.mul (hw1.pow 2))).sub
    ((((hφ0.mul hw0).mul hw1).sub ((hφ1.mul (hw0.pow 2)).const_mul (2 : ℝ)⁻¹)).const_mul S)
  refine hasDerivAt_congr_fn hd (fun y ↦ ?_)
    (by simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]; ring)
  dsimp [energyFlux]; ring

private lemma energyFlux_endpoint {S R : ℝ} (hR : R ≠ 0) (w : ℝ → ℝ) :
    energyFlux S R w R = 0 ∧ energyFlux S R w (-R) = 0 := by
  have hpR : polyCutoff R R = 0 := by dsimp [polyCutoff]; rw [div_self hR]; ring
  have hpNR : polyCutoff R (-R) = 0 := by dsimp [polyCutoff]; rw [neg_div, div_self hR]; ring
  have hdR : polyCutoffDeriv1 R R = 0 := by dsimp [polyCutoffDeriv1]; rw [div_self hR]; ring
  have hdNR : polyCutoffDeriv1 R (-R) = 0 := by
    dsimp [polyCutoffDeriv1]; rw [neg_div, div_self hR]; ring
  exact ⟨by dsimp [energyFlux]; rw [hpR, hdR]; ring,
    by dsimp [energyFlux]; rw [hpNR, hdNR]; ring⟩

private lemma iteratedDeriv_shift {z : ℝ → ℝ} (hz : ContDiff ℝ 4 z) (τ : ℝ) :
    ∀ n ≤ 4, ∀ t, iteratedDeriv n (fun s ↦ z (s + τ)) t = iteratedDeriv n z (t + τ) := by
  intro n hn; induction n with
  | zero => intro t; simp
  | succ n ih =>
    intro t
    rw [iteratedDeriv_succ, iteratedDeriv_succ, funext (ih (Nat.le_of_succ_le hn))]
    have hdiff : Differentiable ℝ (iteratedDeriv n z) :=
      hz.differentiable_iteratedDeriv n (by exact_mod_cast Nat.lt_of_succ_le hn)
    have hd := (hdiff (t + τ)).hasDerivAt.comp t ((hasDerivAt_id t).add_const τ)
    exact (hasDerivAt_congr_fn hd (fun _ ↦ rfl) (mul_one _)).deriv

private lemma eq_zero_of_integral_sq_eq_zero {w : ℝ → ℝ} (hw : Continuous w)
    (hint : ∫ t in (-1 : ℝ)..1, (w t) ^ 2 = 0) : w 0 = 0 := by
  by_contra hne
  have hpos0 : 0 < (w 0) ^ 2 := sq_pos_of_ne_zero hne
  have hcont_sq : Continuous (fun t ↦ (w t) ^ 2) := hw.pow 2
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont_sq.continuousAt (x := 0))
    ((w 0) ^ 2 / 2) (half_pos hpos0)
  let r : ℝ := min (1 / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hδ_pos)
  have hsub_pos : (2 * r) * ((w 0) ^ 2 / 2) ≤ ∫ t in (-r)..r, (w t) ^ 2 := by
    rw [show (2 * r) * ((w 0) ^ 2 / 2) = ∫ _ in (-r)..r, (w 0) ^ 2 / 2 by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
    refine intervalIntegral.integral_mono_on (by linarith)
      intervalIntegrable_const (hcont_sq.intervalIntegrable (-r) r) fun t ht ↦ ?_
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero]
      exact (abs_le.mpr ht).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_pos))
    have hclose := hδ hdist; rw [Real.dist_eq] at hclose; linarith [(abs_lt.mp hclose).1]
  have hs1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont_sq.intervalIntegrable (-1) (-r)) (hcont_sq.intervalIntegrable (-r) 1)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont_sq.intervalIntegrable (-r) r) (hcont_sq.intervalIntegrable r 1)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hn1 : 0 ≤ ∫ t in (-1 : ℝ)..(-r), (w t) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
  have hn2 : 0 ≤ ∫ t in r..1, (w t) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
  have hpos_prod : 0 < (2 * r) * ((w 0) ^ 2 / 2) := by positivity
  linarith

/-- **Autonomous nonlinear translation rigidity (antitone-on-interval form)**: any `C⁴` solution
`z : ℝ → ℝ` with values in `[c₀, C₀]` of `biHelmholtzOp μ₁ μ₂ z = g ∘ z` (`0 < μ₁ < μ₂`) where
`g` is continuous and antitone on `[c₀, C₀]` is constant and satisfies the algebraic equilibrium
relation `μ₁² μ₂² c = g(c)`. -/
theorem eq_const_of_biHelmholtzOp_eq_of_antitoneOn {μ₁ μ₂ c₀ C₀ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ < μ₂) {g z : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc c₀ C₀)) (hg_anti : AntitoneOn g (Icc c₀ C₀))
    (hz : ContDiff ℝ 4 z) (hz_mem : ∀ t, c₀ ≤ z t ∧ z t ≤ C₀)
    (hsol : ∀ t, biHelmholtzOp μ₁ μ₂ z t = g (z t)) :
    ∃ c ∈ Icc c₀ C₀, (∀ t, z t = c) ∧ μ₁ ^ 2 * μ₂ ^ 2 * c = g c := by
  have hμ₂ : 0 < μ₂ := hμ₁.trans hμ₁₂
  let F : ℝ → ℝ := fun t ↦ g (z t)
  have hF_cont : Continuous F := hg_cont.comp_continuous hz.continuous fun t ↦ hz_mem t
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hF_bdd : ∀ t, |F t| ≤ M := fun t ↦ by
    simpa only [Real.norm_eq_abs] using hM (z t) (hz_mem t)
  have hz_abs : ∀ t, |z t| ≤ max |c₀| |C₀| := fun t ↦
    abs_le_max_abs_abs (hz_mem t).1 (hz_mem t).2
  obtain ⟨E_pos, E_neg, hz_modes⟩ :=
    eq_biHelmholtzGreenConv_add_modes_of_subexponential hμ₁ hμ₁₂ hz hF_cont hF_bdd hsol
      (tendsto_bdd_mul_exp_neg_atTop hμ₂ hz_abs) (tendsto_bdd_mul_exp_pos_atBot hμ₂ hz_abs)
  have hE_pos : E_pos = 0 := tendsto_nhds_unique
    (tendsto_decomp_mul_exp_neg_mu1_atTop hμ₁ hμ₁₂ hF_cont hF_bdd hz_modes)
    (tendsto_bdd_mul_exp_neg_atTop hμ₁ hz_abs)
  have hE_neg : E_neg = 0 := tendsto_nhds_unique
    (tendsto_decomp_mul_exp_pos_mu1_atBot hμ₁ hμ₁₂ hF_cont hF_bdd hz_modes)
    (tendsto_bdd_mul_exp_pos_atBot hμ₁ hz_abs)
  obtain ⟨C₂, hC₂_pos, hC₂_bdd⟩ := exists_c2_bound_biHelmholtzGreenConv hμ₁ hμ₁₂
  have hz_c2 : ∀ t, |z t| + |deriv z t| + |iteratedDeriv 2 z t| ≤ C₂ * M := by
    have hz_eq : z = biHelmholtzGreenConv μ₁ μ₂ F := by
      funext t; have ht := hz_modes t; rw [hE_pos, hE_neg] at ht; linarith
    intro t; rw [hz_eq]; exact hC₂_bdd hF_cont hF_bdd t
  have hM0 : 0 ≤ M := (abs_nonneg (F 0)).trans (hF_bdd 0)
  let K : ℝ := 2 * (C₂ * M)
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  let S : ℝ := μ₁ ^ 2 + μ₂ ^ 2
  let P : ℝ := μ₁ ^ 2 * μ₂ ^ 2
  have hP_pos : 0 < P := by dsimp [P]; positivity
  have hw_zero : ∀ τ : ℝ, z τ = z 0 := fun τ ↦ by
    let w : ℝ → ℝ := fun t ↦ z (t + τ) - z t
    have hz_shift_c4 : ContDiff ℝ 4 (fun s ↦ z (s + τ)) :=
      hz.comp (contDiff_id.add contDiff_const)
    have hw_c4 : ContDiff ℝ 4 w := hz_shift_c4.sub hz
    have hw_iter (n : ℕ) (hn : n ≤ 4) (t : ℝ) :
        iteratedDeriv n w t = iteratedDeriv n z (t + τ) - iteratedDeriv n z t := by
      have hle : (n : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hn
      rw [show w = fun s ↦ z (s + τ) - z s from rfl,
        iteratedDeriv_fun_sub (hz_shift_c4.of_le hle).contDiffAt (hz.of_le hle).contDiffAt,
        iteratedDeriv_shift hz τ n hn t]
    let B : ℝ := (2 + S / 2) * K ^ 2
    have hquad_bdd : ∀ t,
        |w t * iteratedDeriv 2 w t - (deriv w t) ^ 2 - (S / 2) * (w t) ^ 2| ≤ B := fun t ↦ by
      have ha := hz_c2 (t + τ); have hb := hz_c2 t
      have n0a := abs_nonneg (z (t + τ)); have n0b := abs_nonneg (z t)
      have n1a := abs_nonneg (deriv z (t + τ)); have n1b := abs_nonneg (deriv z t)
      have n2a := abs_nonneg (iteratedDeriv 2 z (t + τ))
      have n2b := abs_nonneg (iteratedDeriv 2 z t)
      have b0 : |w t| ≤ K := by have := abs_sub (z (t + τ)) (z t); dsimp [w, K]; linarith
      have b1 : |deriv w t| ≤ K := by
        rw [← iteratedDeriv_one, hw_iter 1 (by decide) t, iteratedDeriv_one]
        have := abs_sub (deriv z (t + τ)) (deriv z t); dsimp [K]; linarith
      have b2 : |iteratedDeriv 2 w t| ≤ K := by
        rw [hw_iter 2 (by decide) t]
        have := abs_sub (iteratedDeriv 2 z (t + τ)) (iteratedDeriv 2 z t); dsimp [K]; linarith
      have p1 : |w t * iteratedDeriv 2 w t| ≤ K ^ 2 := by
        rw [abs_mul]; nlinarith [abs_nonneg (w t), abs_nonneg (iteratedDeriv 2 w t)]
      have p2 : |(deriv w t) ^ 2| ≤ K ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg _)]; exact sq_le_sq.mpr (by rwa [abs_of_nonneg hK0])
      have p3 : |(S / 2) * (w t) ^ 2| ≤ (S / 2) * K ^ 2 := by
        have hS0 : 0 ≤ S / 2 := by dsimp [S]; positivity
        rw [abs_mul, abs_of_nonneg hS0, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by rwa [abs_of_nonneg hK0])) hS0
      have ht1 := abs_sub (w t * iteratedDeriv 2 w t - (deriv w t) ^ 2) ((S / 2) * (w t) ^ 2)
      have ht2 := abs_sub (w t * iteratedDeriv 2 w t) ((deriv w t) ^ 2)
      dsimp [B]; linarith
    have hw_ode : ∀ t, iteratedDeriv 4 w t - S * iteratedDeriv 2 w t =
        (g (z (t + τ)) - g (z t)) - P * w t := fun t ↦ by
      have hs1 := hsol (t + τ); have hs2 := hsol t
      simp only [biHelmholtzOp_apply] at hs1 hs2
      rw [hw_iter 4 le_rfl t, hw_iter 2 (by decide) t]; dsimp [S, P, w]; linarith
    have hw_anti : ∀ t, w t * (g (z (t + τ)) - g (z t)) ≤ 0 := fun t ↦ by
      dsimp [w]
      rcases le_total (z t) (z (t + τ)) with hle | hge
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle)
          (sub_nonpos.mpr (hg_anti (hz_mem t) (hz_mem (t + τ)) hle))
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hge)
          (sub_nonneg.mpr (hg_anti (hz_mem (t + τ)) (hz_mem t) hge))
    have h_int_bound : ∀ R : ℝ, 2 ≤ R →
        (27 / 64) * P * (∫ t in (-1 : ℝ)..1, (w t) ^ 2) ≤ 60 * B / R := fun R hR2 ↦ by
      have hR : 0 < R := by linarith
      have hR_ne : R ≠ 0 := hR.ne'
      let rhs : ℝ → ℝ := fun t ↦
        polyCutoff R t * w t * (iteratedDeriv 4 w t - S * iteratedDeriv 2 w t) -
          polyCutoff R t * ((iteratedDeriv 2 w t) ^ 2 + S * (deriv w t) ^ 2) -
          polyCutoffDeriv2 R t *
            (w t * iteratedDeriv 2 w t - (deriv w t) ^ 2 - (S / 2) * (w t) ^ 2)
      have hc_φ : Continuous (polyCutoff R) :=
        show Continuous fun t ↦ (1 - (t / R) ^ 2) ^ 3 by fun_prop
      have hc_φ2 : Continuous (polyCutoffDeriv2 R) :=
        show Continuous fun t ↦ -6 / R ^ 2 * (1 - (t / R) ^ 2) ^ 2 +
          24 * t ^ 2 / R ^ 4 * (1 - (t / R) ^ 2) by fun_prop
      have hc_w0 : Continuous w := hw_c4.continuous
      have hc_w1 : Continuous (deriv w) := by
        simpa only [iteratedDeriv_one] using hw_c4.continuous_iteratedDeriv 1 (by decide)
      have hc_w2 : Continuous (iteratedDeriv 2 w) := hw_c4.continuous_iteratedDeriv 2 (by decide)
      have hc_w4 : Continuous (iteratedDeriv 4 w) := hw_c4.continuous_iteratedDeriv 4 (by decide)
      have hrhs_cont : Continuous rhs := by dsimp [rhs]; fun_prop
      have hc_lhs : Continuous (fun t ↦ P * polyCutoff R t * (w t) ^ 2) := by fun_prop
      have hftc : ∫ t in (-R)..R, rhs t = 0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ hasDerivAt_energyFlux hR_ne hw_c4 t) (hrhs_cont.intervalIntegrable (-R) R)]
        obtain ⟨he1, he2⟩ := energyFlux_endpoint (S := S) hR_ne w
        rw [he1, he2, sub_self]
      have hφ_nonneg : ∀ t ∈ Icc (-R) R, 0 ≤ polyCutoff R t := fun t ht ↦ by
        have hdiv : |t / R| ≤ 1 := by
          rw [abs_div, abs_of_pos hR]; exact (div_le_one hR).mpr (abs_le.mpr ht)
        have hsq : (t / R) ^ 2 ≤ 1 := by
          have := sq_le_sq.mpr (show |t / R| ≤ |1| by simpa using hdiv); simpa using this
        exact pow_nonneg (by linarith) 3
      have hint_ineq : ∫ t in (-R)..R, P * polyCutoff R t * (w t) ^ 2 ≤ 60 * B / R := by
        calc ∫ t in (-R)..R, P * polyCutoff R t * (w t) ^ 2
            ≤ ∫ t in (-R)..R, (-rhs t + (30 / R ^ 2) * B) := by
              refine intervalIntegral.integral_mono_on (by linarith)
                (hc_lhs.intervalIntegrable (-R) R)
                ((hrhs_cont.neg.add continuous_const).intervalIntegrable (-R) R) fun t ht ↦ ?_
              have hφ0 := hφ_nonneg t ht
              have hrem : |polyCutoffDeriv2 R t *
                  (w t * iteratedDeriv 2 w t - (deriv w t) ^ 2 - (S / 2) * (w t) ^ 2)| ≤
                  (30 / R ^ 2) * B := by
                rw [abs_mul]
                exact mul_le_mul (abs_polyCutoffDeriv2_le hR (abs_le.mpr ht)) (hquad_bdd t)
                  (abs_nonneg _) (by positivity)
              have hdamp : 0 ≤ polyCutoff R t *
                  ((iteratedDeriv 2 w t) ^ 2 + S * (deriv w t) ^ 2) :=
                mul_nonneg hφ0 (add_nonneg (sq_nonneg _)
                  (mul_nonneg (by dsimp [S]; positivity) (sq_nonneg _)))
              have hanti := mul_nonpos_of_nonneg_of_nonpos hφ0 (hw_anti t)
              have hrhs_t : rhs t =
                  polyCutoff R t * (w t * (g (z (t + τ)) - g (z t))) -
                    P * polyCutoff R t * (w t) ^ 2 -
                    polyCutoff R t * ((iteratedDeriv 2 w t) ^ 2 + S * (deriv w t) ^ 2) -
                    polyCutoffDeriv2 R t *
                      (w t * iteratedDeriv 2 w t - (deriv w t) ^ 2 - (S / 2) * (w t) ^ 2) := by
                dsimp [rhs]; rw [hw_ode t]; ring
              linarith [(abs_le.mp hrem).1]
          _ = 60 * B / R := by
              rw [intervalIntegral.integral_add (f := fun t ↦ -rhs t)
                  (g := fun _ ↦ (30 / R ^ 2) * B) (hrhs_cont.neg.intervalIntegrable (-R) R)
                  (continuous_const.intervalIntegrable (-R) R),
                intervalIntegral.integral_neg, hftc, neg_zero, zero_add,
                intervalIntegral.integral_const, smul_eq_mul]
              field_simp [hR_ne]; ring
      have hs1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hc_lhs.intervalIntegrable (-R) (-1)) (hc_lhs.intervalIntegrable (-1) R)
      have hs2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hc_lhs.intervalIntegrable (-1) 1) (hc_lhs.intervalIntegrable 1 R)
      have hl1 : 0 ≤ ∫ t in (-R)..(-1), P * polyCutoff R t * (w t) ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun t ht ↦
          mul_nonneg (mul_nonneg hP_pos.le (hφ_nonneg t ⟨ht.1, ht.2.trans (by linarith)⟩))
            (sq_nonneg _)
      have hl2 : 0 ≤ ∫ t in (1 : ℝ)..R, P * polyCutoff R t * (w t) ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun t ht ↦
          mul_nonneg (mul_nonneg hP_pos.le (hφ_nonneg t ⟨(by linarith : -R ≤ 1).trans ht.1, ht.2⟩))
            (sq_nonneg _)
      have hmid : (27 / 64) * P * (∫ t in (-1 : ℝ)..1, (w t) ^ 2) ≤
          ∫ t in (-1 : ℝ)..1, P * polyCutoff R t * (w t) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by norm_num)
          (((hc_w0.pow 2).const_mul _).intervalIntegrable (-1) 1)
          (hc_lhs.intervalIntegrable (-1) 1) fun t ht ↦ ?_
        have hdiv2 : |t / R| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos hR]
          exact (div_le_div_of_nonneg_right (abs_le.mpr ht) hR.le).trans
            (one_div_le_one_div_of_le (by norm_num) hR2)
        have hsq4 : (t / R) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
          sq_le_sq.mpr (by rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)])
        have hφ_ge : (27 / 64 : ℝ) ≤ polyCutoff R t := by
          dsimp [polyCutoff]
          exact (show (27 / 64 : ℝ) = (3 / 4 : ℝ) ^ 3 by norm_num).trans_le
            (pow_le_pow_left₀ (by norm_num) (by linarith) 3)
        have h1 := mul_le_mul_of_nonneg_left hφ_ge hP_pos.le
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (w t))
        linarith
      linarith
    have hint_zero : ∫ t in (-1 : ℝ)..1, (w t) ^ 2 = 0 := by
      have h_nonneg : 0 ≤ ∫ t in (-1 : ℝ)..1, (w t) ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
      have htend : Tendsto (fun R : ℝ ↦ 60 * B / R) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.div_atTop tendsto_id
      have h_le := ge_of_tendsto htend ((eventually_ge_atTop (2 : ℝ)).mono h_int_bound)
      have hcoef : 0 < (27 / 64 : ℝ) * P := by positivity
      nlinarith
    have hw0 := eq_zero_of_integral_sq_eq_zero hw_c4.continuous hint_zero
    dsimp [w] at hw0; rw [zero_add] at hw0; exact sub_eq_zero.mp hw0
  refine ⟨z 0, hz_mem 0, hw_zero, ?_⟩
  have h0 := hsol 0; rw [funext hw_zero, biHelmholtzOp_const] at h0; exact h0

/-- **Autonomous nonlinear translation rigidity**: suppose `0 < μ₁ < μ₂`, `g ∈ C¹(0, ∞)` has
`deriv g x ≤ 0` for all `x > 0`, and `z ∈ C⁴(ℝ)` satisfies `0 < c₀ ≤ z(t) ≤ C₀` and solves
`biHelmholtzOp μ₁ μ₂ z t = g (z t)` for all `t ∈ ℝ`. Then `z` is identically equal to a constant
`c ∈ [c₀, C₀]` solving `μ₁² μ₂² c = g(c)`. -/
theorem eq_const_of_biHelmholtzOp_eq_antitone {μ₁ μ₂ c₀ C₀ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ < μ₂) {g z : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Ioi 0)) (hg_deriv : ∀ x > 0, deriv g x ≤ 0)
    (hz : ContDiff ℝ 4 z) (hc₀ : 0 < c₀) (hz_mem : ∀ t, c₀ ≤ z t ∧ z t ≤ C₀)
    (hsol : ∀ t, biHelmholtzOp μ₁ μ₂ z t = g (z t)) :
    ∃ c ∈ Icc c₀ C₀, (∀ t, z t = c) ∧ μ₁ ^ 2 * μ₂ ^ 2 * c = g c := by
  have hsub : Icc c₀ C₀ ⊆ Ioi 0 := fun _ hx ↦ lt_of_lt_of_le hc₀ hx.1
  have hg_anti : AntitoneOn g (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hg.continuousOn ?_ ?_
    · rw [isOpen_Ioi.interior_eq]; exact hg.differentiableOn (by decide)
    · rw [isOpen_Ioi.interior_eq]; exact fun x hx ↦ hg_deriv x hx
  exact eq_const_of_biHelmholtzOp_eq_of_antitoneOn hμ₁ hμ₁₂
    (hg.continuousOn.mono hsub) (hg_anti.mono hsub) hz hz_mem hsol

/-! ### 6. Concrete Non-Vacuity and Monotonicity-Sign Sharpness Witnesses -/

/-- **Non-vacuity witness** for `ODE.eq_const_of_biHelmholtzOp_eq_antitone` at
`(μ₁, μ₂) = (1/2, 3/2)` with strictly decreasing power nonlinearity `g(x) = (9/16) x⁻⁷` on
`(0, ∞)`: `z ≡ 1` satisfies all hypotheses with `deriv g x < 0` on `(0, ∞)`. -/
theorem exists_biHelmholtz_antitone_rigidity_witness :
    ∃ (g z : ℝ → ℝ),
      ContDiffOn ℝ 1 g (Ioi 0) ∧ (∀ x > 0, deriv g x < 0) ∧
      ContDiff ℝ 4 z ∧ (∀ t, (1 / 2 : ℝ) ≤ z t ∧ z t ≤ 2) ∧
      (∀ t, biHelmholtzOp (1 / 2) (3 / 2) z t = g (z t)) := by
  refine ⟨fun x ↦ (9 / 16 : ℝ) * x ^ (-7 : ℝ), fun _ ↦ 1,
    contDiffOn_const.mul (contDiffOn_id.rpow_const_of_ne fun _ hx ↦ ne_of_gt hx), ?_,
    contDiff_const, fun _ ↦ ⟨by norm_num, by norm_num⟩,
    fun t ↦ by rw [biHelmholtzOp_const]; norm_num⟩
  intro x (hx : 0 < x)
  have hd := (Real.hasDerivAt_rpow_const (x := x) (p := -7) (Or.inl hx.ne')).const_mul (9 / 16 : ℝ)
  rw [hd.deriv]
  exact mul_neg_of_pos_of_neg (by norm_num)
    (mul_neg_of_neg_of_pos (by norm_num) (Real.rpow_pos_of_pos hx _))

/-- **Sharpness counterexample** for the monotonicity sign in
`ODE.eq_const_of_biHelmholtzOp_eq_antitone`: when `deriv g > 0` (strictly increasing `g`),
there exists a positive bounded non-constant periodic `C⁴` solution `z(t) = 2 + cos t` of
`biHelmholtzOp μ₁ μ₂ z = g ∘ z`. -/
theorem exists_nonconst_biHelmholtzOp_eq_monotone_witness {μ₁ μ₂ : ℝ} :
    ∃ (g z : ℝ → ℝ),
      ContDiff ℝ ∞ g ∧ (∀ x, 0 < deriv g x) ∧
      ContDiff ℝ 4 z ∧ (∀ t, 1 ≤ z t ∧ z t ≤ 3) ∧
      (∀ t, biHelmholtzOp μ₁ μ₂ z t = g (z t)) ∧
      z 0 ≠ z Real.pi := by
  let a : ℝ := (1 + μ₁ ^ 2) * (1 + μ₂ ^ 2)
  let g : ℝ → ℝ := fun x ↦ a * (x - 2) + 2 * μ₁ ^ 2 * μ₂ ^ 2
  let z : ℝ → ℝ := fun t ↦ 2 + Real.cos t
  refine ⟨g, z, by dsimp [g]; fun_prop, fun x ↦ ?_, contDiff_const.add Real.contDiff_cos,
    fun t ↦ ⟨by dsimp [z]; linarith [Real.neg_one_le_cos t],
      by dsimp [z]; linarith [Real.cos_le_one t]⟩, fun t ↦ ?_,
    by dsimp [z]; rw [Real.cos_zero, Real.cos_pi]; norm_num⟩
  · have hd : HasDerivAt g a x := by
      dsimp [g]
      simpa using (((hasDerivAt_id x).sub_const 2).const_mul a).add_const (2 * μ₁ ^ 2 * μ₂ ^ 2)
    rw [hd.deriv]; dsimp [a]; positivity
  · have hcos2 : ∀ s, iteratedDeriv 2 Real.cos s = -Real.cos s := fun s ↦ by
      rw [Real.iteratedDeriv_add_one_cos 1, Pi.neg_apply, iteratedDeriv_one, Real.deriv_sin]
    have hcos4 : iteratedDeriv 4 Real.cos t = Real.cos t := by
      rw [show iteratedDeriv 4 Real.cos t = iteratedDeriv 2 (iteratedDeriv 2 Real.cos) t by
          simp only [iteratedDeriv_succ, iteratedDeriv_zero],
        funext hcos2, show (fun s ↦ -Real.cos s) = -Real.cos from rfl, iteratedDeriv_neg,
        hcos2 t, neg_neg]
    have hz2 : iteratedDeriv 2 z t = -Real.cos t := by
      dsimp [z]; rw [iteratedDeriv_fun_add contDiffAt_const Real.contDiff_cos.contDiffAt,
        iteratedDeriv_const, hcos2 t]; simp
    have hz4 : iteratedDeriv 4 z t = Real.cos t := by
      dsimp [z]; rw [iteratedDeriv_fun_add contDiffAt_const Real.contDiff_cos.contDiffAt,
        iteratedDeriv_const, hcos4]; simp
    rw [biHelmholtzOp_apply, hz4, hz2]; dsimp [g, z, a]; ring

end ODE
