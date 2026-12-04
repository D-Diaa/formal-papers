module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.ODE.NormalMode

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Module
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Constant-Coefficient Biquadratic ODEs, Harmonic Oscillators, and Helmholtz Operators

This module develops reusable Layer 3 theory for constant-coefficient linear ordinary differential
operators of orders two and four on arbitrary real normed spaces `E`:

1. **One-dimensional Helmholtz operator**: `ODE.helmholtzOp η f x = f x - η • iteratedDeriv 2 f x`,
   its linearity laws under `ContDiffAt ℝ 2`, eigenfunction identities on circular, hyperbolic, and
   exponential profiles, and `[Nontrivial E]` separation witnesses.
2. **Harmonic oscillator solutions on real normed spaces**: `ODE.IsHarmonicOscillatorSol ω f`,
   equivalence with `HasDerivAt` velocity-acceleration chains, complete classification via
   `TauCeti.normalModeMotion` valid for all `ω : ℝ` (including `ω = 0`), classical `cos`/`sin`
   classification and `2 * π / ω` periodicity for `ω ≠ 0`, and `[Nontrivial E]` witnesses.
3. **Biquadratic characteristic polynomials and hyperbolic-trigonometric spectral roots**:
   `ODE.biquadraticPoly`, `ODE.biquadraticRealPoly`, `ODE.biquadraticDisc`, positive rates
   `ODE.biquadraticHyperbolicRate a b` (`μ > 0`) and `ODE.biquadraticTrigRate a b` (`ν > 0`) for
   `b < 0`, Vieta identities, real root equations, and complete four-root complex factorization.
4. **Fourth-order biquadratic ODEs on real normed spaces**: `ODE.IsBiquadraticODESol a b f`,
   Helmholtz-style second-order operator factorization, canonical four-mode basis
   `ODE.biquadraticMode μ ν c₁ c₂ c₃ c₄` with exact derivatives through order four, global Cauchy
   uniqueness via `ODE_solution_unique_univ`, exact four-mode classification with closed-form
   coefficient inversion from `(f 0, f' 0, f'' 0, f''' 0)` when `b < 0`, linear independence of the
   four modes for `μ ≠ 0, ν ≠ 0`, and `[Nontrivial E]` positive/negative witnesses.

## Main declarations

* `ODE.helmholtzOp`, `ODE.helmholtzOp_def`, `ODE.helmholtzOp_apply`,
  `ODE.helmholtzOp_zero_param`, `ODE.helmholtzOp_zero`, `ODE.helmholtzOp_const`,
  `ODE.helmholtzOp_add`, `ODE.helmholtzOp_sub`, `ODE.helmholtzOp_neg`, `ODE.helmholtzOp_smul`,
  `ODE.helmholtzOp_cos_smul`, `ODE.helmholtzOp_sin_smul`, `ODE.helmholtzOp_cosh_smul`,
  `ODE.helmholtzOp_sinh_smul`, `ODE.helmholtzOp_exp_smul`, `ODE.helmholtzOp_cos`,
  `ODE.helmholtzOp_sin`, `ODE.helmholtzOp_cosh`, `ODE.helmholtzOp_sinh`, `ODE.helmholtzOp_exp`.
* `ODE.IsHarmonicOscillatorSol`, `ODE.isHarmonicOscillatorSol_def`,
  `ODE.isHarmonicOscillatorSol_iff`, `ODE.isHarmonicOscillatorSol_iff_hasDerivAt`,
  `ODE.isHarmonicOscillatorSol_normalModeMotion`,
  `ODE.eq_normalModeMotion_of_isHarmonicOscillatorSol`,
  `ODE.isHarmonicOscillatorSol_iff_exists_normalModeMotion`,
  `ODE.isHarmonicOscillatorSol_iff_exists_cos_sin`,
  `ODE.IsHarmonicOscillatorSol.periodic_two_pi_div`.
* `ODE.biquadraticPoly`, `ODE.biquadraticRealPoly`, `ODE.biquadraticDisc`,
  `ODE.biquadraticHyperbolicRate`, `ODE.biquadraticTrigRate`,
  `ODE.biquadraticHyperbolicRate_pos`, `ODE.biquadraticTrigRate_pos`,
  `ODE.biquadraticTrigRate_sq_sub_hyperbolicRate_sq`,
  `ODE.biquadraticHyperbolicRate_sq_mul_trigRate_sq`,
  `ODE.biquadraticHyperbolicRate_sq_add_trigRate_sq`,
  `ODE.biquadraticRealPoly_hyperbolicRate`, `ODE.biquadraticPoly_eq_prod_roots`,
  `ODE.biquadraticPoly_eq_zero_iff`.
* `ODE.IsBiquadraticODESol`, `ODE.isBiquadraticODESol_def`, `ODE.isBiquadraticODESol_iff`,
  `ODE.biquadraticOp_eq_helmholtz_comp`, `ODE.neg_sq_mul_sq_smul_helmholtzOp_comp`,
  `ODE.biquadraticMode`, `ODE.biquadraticMode_def`, `ODE.biquadraticMode_apply`,
  `ODE.contDiff_biquadraticMode`, `ODE.isBiquadraticODESol_mode`,
  `ODE.eq_of_isBiquadraticODESol`, `ODE.eq_biquadraticMode_of_isBiquadraticODESol`,
  `ODE.biquadraticMode_eq_zero_iff`, `ODE.biquadraticMode_eq_iff`,
  `ODE.isBiquadraticODESol_iff_exists_biquadraticMode`,
  `ODE.isBiquadraticODESol_iff_existsUnique_biquadraticMode`.
* `ODE.exists_helmholtzOp_witnesses`, `ODE.exists_isHarmonicOscillatorSol_witnesses`,
  `ODE.exists_isBiquadraticODESol_witnesses`.
-/

public section

namespace ODE

/-! ### 1. One-dimensional Helmholtz operator on real normed spaces -/

section Helmholtz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The one-dimensional **Helmholtz differential operator** `L_η(f)(x) = f(x) - η • f''(x)`
acting on functions `f : ℝ → E` valued in a real normed space `E`. -/
noncomputable def helmholtzOp (η : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  f x - η • iteratedDeriv 2 f x

/-- Explicit defining formula for `ODE.helmholtzOp`. -/
theorem helmholtzOp_def (η : ℝ) (f : ℝ → E) :
    helmholtzOp η f = fun x ↦ f x - η • iteratedDeriv 2 f x := by rfl

/-- Pointwise evaluation formula for `ODE.helmholtzOp`. -/
@[simp, grind =]
theorem helmholtzOp_apply (η : ℝ) (f : ℝ → E) (x : ℝ) :
    helmholtzOp η f x = f x - η • iteratedDeriv 2 f x := by rfl

/-- At parameter `η = 0`, `ODE.helmholtzOp` acts as the identity operator. -/
theorem helmholtzOp_zero_param (f : ℝ → E) (x : ℝ) : helmholtzOp 0 f x = f x := by
  simp [helmholtzOp_apply]

/-- `ODE.helmholtzOp` sends the zero function to `0`. -/
theorem helmholtzOp_zero (η : ℝ) (x : ℝ) : helmholtzOp η (0 : ℝ → E) x = 0 := by
  simp [helmholtzOp_apply]

/-- `ODE.helmholtzOp` fixes constant functions. -/
theorem helmholtzOp_const (η : ℝ) (c : E) (x : ℝ) : helmholtzOp η (fun _ ↦ c) x = c := by
  simp [helmholtzOp_apply, iteratedDeriv_const]

/-- Pointwise additivity of `ODE.helmholtzOp` for `C²` functions at `x`. -/
theorem helmholtzOp_add {f g : ℝ → E} {x : ℝ} (η : ℝ)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    helmholtzOp η (f + g) x = helmholtzOp η f x + helmholtzOp η g x := by
  simp only [helmholtzOp_apply, Pi.add_apply, iteratedDeriv_add hf hg, smul_add]; abel

/-- Pointwise additivity of `ODE.helmholtzOp` for lambda-summed `C²` functions at `x`. -/
theorem helmholtzOp_fun_add {f g : ℝ → E} {x : ℝ} (η : ℝ)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    helmholtzOp η (fun t ↦ f t + g t) x = helmholtzOp η f x + helmholtzOp η g x :=
  helmholtzOp_add η hf hg

/-- Pointwise subtractivity of `ODE.helmholtzOp` for `C²` functions at `x`. -/
theorem helmholtzOp_sub {f g : ℝ → E} {x : ℝ} (η : ℝ)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    helmholtzOp η (f - g) x = helmholtzOp η f x - helmholtzOp η g x := by
  simp only [helmholtzOp_apply, Pi.sub_apply, iteratedDeriv_sub hf hg, smul_sub]; abel

/-- Pointwise negation equivariance of `ODE.helmholtzOp`. -/
theorem helmholtzOp_neg (η : ℝ) (f : ℝ → E) (x : ℝ) :
    helmholtzOp η (-f) x = -helmholtzOp η f x := by
  simp only [helmholtzOp_apply, Pi.neg_apply, iteratedDeriv_neg, smul_neg]; abel

/-- Pointwise real-scalar homogeneity of `ODE.helmholtzOp`. -/
theorem helmholtzOp_smul (η c : ℝ) (f : ℝ → E) (x : ℝ) :
    helmholtzOp η (c • f) x = c • helmholtzOp η f x := by
  simp only [helmholtzOp_apply, Pi.smul_apply, iteratedDeriv_const_smul_field, smul_sub,
    smul_comm η c]

private lemma helmholtzOp_smul_const_eigen {φ : ℝ → ℝ} {η r x : ℝ} (v : E)
    (hφ : ContDiffAt ℝ 2 φ x) (heig : iteratedDeriv 2 φ x = r * φ x) :
    helmholtzOp η (fun t ↦ φ t • v) x = (1 - η * r) • (φ x • v) := by
  rw [helmholtzOp_apply, iteratedDeriv_smul_const hφ v, heig]
  module

/-- Eigenfunction identity of `ODE.helmholtzOp` on `t ↦ cos (ω * t) • v`
with eigenvalue `1 + η * ω ^ 2`. -/
theorem helmholtzOp_cos_smul (η ω : ℝ) (v : E) (x : ℝ) :
    helmholtzOp η (fun t ↦ Real.cos (ω * t) • v) x =
      (1 + η * ω ^ 2) • (Real.cos (ω * x) • v) := by
  have h2 : iteratedDeriv 2 (fun t ↦ Real.cos (ω * t)) x = (-(ω ^ 2)) * Real.cos (ω * x) := by
    have h := congrFun (TauCeti.iteratedDeriv_comp_mul_left 2 ω Real.cos) x
    have hc : iteratedDeriv 2 Real.cos (ω * x) = -Real.cos (ω * x) := by simp
    simpa [hc] using h
  simpa [sub_neg_eq_add] using helmholtzOp_smul_const_eigen (η := η) (r := -(ω ^ 2)) v
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffAt h2

/-- Eigenfunction identity of `ODE.helmholtzOp` on `t ↦ sin (ω * t) • v`
with eigenvalue `1 + η * ω ^ 2`. -/
theorem helmholtzOp_sin_smul (η ω : ℝ) (v : E) (x : ℝ) :
    helmholtzOp η (fun t ↦ Real.sin (ω * t) • v) x =
      (1 + η * ω ^ 2) • (Real.sin (ω * x) • v) := by
  have h2 : iteratedDeriv 2 (fun t ↦ Real.sin (ω * t)) x = (-(ω ^ 2)) * Real.sin (ω * x) := by
    have h := congrFun (TauCeti.iteratedDeriv_comp_mul_left 2 ω Real.sin) x
    have hs : iteratedDeriv 2 Real.sin (ω * x) = -Real.sin (ω * x) := by simp
    simpa [hs] using h
  simpa [sub_neg_eq_add] using helmholtzOp_smul_const_eigen (η := η) (r := -(ω ^ 2)) v
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffAt h2

/-- Eigenfunction identity of `ODE.helmholtzOp` on `t ↦ cosh (μ * t) • v`
with eigenvalue `1 - η * μ ^ 2`. -/
theorem helmholtzOp_cosh_smul (η μ : ℝ) (v : E) (x : ℝ) :
    helmholtzOp η (fun t ↦ Real.cosh (μ * t) • v) x =
      (1 - η * μ ^ 2) • (Real.cosh (μ * x) • v) := by
  have h2 : iteratedDeriv 2 (fun t ↦ Real.cosh (μ * t)) x = μ ^ 2 * Real.cosh (μ * x) := by
    have h := congrFun (TauCeti.iteratedDeriv_comp_mul_left 2 μ Real.cosh) x
    have hc : iteratedDeriv 2 Real.cosh (μ * x) = Real.cosh (μ * x) := by simp
    simpa [hc] using h
  exact helmholtzOp_smul_const_eigen (η := η) v
    (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).contDiffAt h2

/-- Eigenfunction identity of `ODE.helmholtzOp` on `t ↦ sinh (μ * t) • v`
with eigenvalue `1 - η * μ ^ 2`. -/
theorem helmholtzOp_sinh_smul (η μ : ℝ) (v : E) (x : ℝ) :
    helmholtzOp η (fun t ↦ Real.sinh (μ * t) • v) x =
      (1 - η * μ ^ 2) • (Real.sinh (μ * x) • v) := by
  have h2 : iteratedDeriv 2 (fun t ↦ Real.sinh (μ * t)) x = μ ^ 2 * Real.sinh (μ * x) := by
    have h := congrFun (TauCeti.iteratedDeriv_comp_mul_left 2 μ Real.sinh) x
    have hs : iteratedDeriv 2 Real.sinh (μ * x) = Real.sinh (μ * x) := by simp
    simpa [hs] using h
  exact helmholtzOp_smul_const_eigen (η := η) v
    (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).contDiffAt h2

/-- Eigenfunction identity of `ODE.helmholtzOp` on `t ↦ exp (α * t) • v`
with eigenvalue `1 - η * α ^ 2`. -/
theorem helmholtzOp_exp_smul (η α : ℝ) (v : E) (x : ℝ) :
    helmholtzOp η (fun t ↦ Real.exp (α * t) • v) x =
      (1 - η * α ^ 2) • (Real.exp (α * x) • v) :=
  helmholtzOp_smul_const_eigen (η := η) v
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
    (congrFun (iteratedDeriv_exp_const_mul 2 α) x)

/-- Scalar eigenfunction identity for `ODE.helmholtzOp` on `t ↦ cos (ω * t)`. -/
theorem helmholtzOp_cos (η ω x : ℝ) :
    helmholtzOp η (fun t ↦ Real.cos (ω * t)) x = (1 + η * ω ^ 2) * Real.cos (ω * x) := by
  simpa using helmholtzOp_cos_smul η ω (1 : ℝ) x

/-- Scalar eigenfunction identity for `ODE.helmholtzOp` on `t ↦ sin (ω * t)`. -/
theorem helmholtzOp_sin (η ω x : ℝ) :
    helmholtzOp η (fun t ↦ Real.sin (ω * t)) x = (1 + η * ω ^ 2) * Real.sin (ω * x) := by
  simpa using helmholtzOp_sin_smul η ω (1 : ℝ) x

/-- Scalar eigenfunction identity for `ODE.helmholtzOp` on `t ↦ cosh (μ * t)`. -/
theorem helmholtzOp_cosh (η μ x : ℝ) :
    helmholtzOp η (fun t ↦ Real.cosh (μ * t)) x = (1 - η * μ ^ 2) * Real.cosh (μ * x) := by
  simpa using helmholtzOp_cosh_smul η μ (1 : ℝ) x

/-- Scalar eigenfunction identity for `ODE.helmholtzOp` on `t ↦ sinh (μ * t)`. -/
theorem helmholtzOp_sinh (η μ x : ℝ) :
    helmholtzOp η (fun t ↦ Real.sinh (μ * t)) x = (1 - η * μ ^ 2) * Real.sinh (μ * x) := by
  simpa using helmholtzOp_sinh_smul η μ (1 : ℝ) x

/-- Scalar eigenfunction identity for `ODE.helmholtzOp` on `t ↦ exp (α * t)`. -/
theorem helmholtzOp_exp (η α x : ℝ) :
    helmholtzOp η (fun t ↦ Real.exp (α * t)) x = (1 - η * α ^ 2) * Real.exp (α * x) := by
  simpa using helmholtzOp_exp_smul η α (1 : ℝ) x

/-- Non-vacuity and non-triviality witnesses for `ODE.helmholtzOp` on any nontrivial real normed
space `E` at parameter `η = 1`: `t ↦ exp t • v` lies in the kernel, while `t ↦ v` does not. -/
theorem exists_helmholtzOp_witnesses [Nontrivial E] :
    (∃ f : ℝ → E, f ≠ 0 ∧ ∀ x, helmholtzOp 1 f x = 0) ∧
      (∃ g : ℝ → E, helmholtzOp 1 g 0 ≠ 0) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨⟨fun t ↦ Real.exp (1 * t) • v, fun h0 ↦ ?_, fun x ↦ ?_⟩,
    ⟨fun _ ↦ v, by rw [helmholtzOp_const]; exact hv⟩⟩
  · have h0' : Real.exp (1 * 0) • v = 0 := congrFun h0 0
    simp [hv] at h0'
  · rw [helmholtzOp_exp_smul]; norm_num

end Helmholtz

/-! ### 2. Harmonic oscillator solutions on real normed spaces -/

section HarmonicOscillator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function `f : ℝ → E` solves the **harmonic oscillator equation** of angular frequency `ω` on
a real normed space `E` if `f` is `C²` on `ℝ` and `f''(t) + ω² • f(t) = 0` for all `t : ℝ`. -/
def IsHarmonicOscillatorSol (ω : ℝ) (f : ℝ → E) : Prop :=
  ContDiff ℝ 2 f ∧ ∀ t : ℝ, iteratedDeriv 2 f t + (ω ^ 2) • f t = 0

/-- Explicit defining formula for `ODE.IsHarmonicOscillatorSol`. -/
theorem isHarmonicOscillatorSol_def (ω : ℝ) (f : ℝ → E) :
    IsHarmonicOscillatorSol ω f =
      (ContDiff ℝ 2 f ∧ ∀ t : ℝ, iteratedDeriv 2 f t + (ω ^ 2) • f t = 0) := by rfl

/-- Characterization of `ODE.IsHarmonicOscillatorSol` via `C²` regularity and the second-order
oscillator equation. -/
@[grind =]
theorem isHarmonicOscillatorSol_iff {ω : ℝ} {f : ℝ → E} :
    IsHarmonicOscillatorSol ω f ↔
      ContDiff ℝ 2 f ∧ ∀ t : ℝ, iteratedDeriv 2 f t + (ω ^ 2) • f t = 0 := by rfl

/-- Equivalent first-order velocity-acceleration characterization of `ODE.IsHarmonicOscillatorSol`
via `HasDerivAt`. -/
theorem isHarmonicOscillatorSol_iff_hasDerivAt {ω : ℝ} {f : ℝ → E} :
    IsHarmonicOscillatorSol ω f ↔
      ∀ t : ℝ, HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (-(ω ^ 2) • f t) t := by
  constructor
  · rintro ⟨hC2, heq⟩ t
    have hd1 : DifferentiableAt ℝ (deriv f) t := by
      simpa only [iteratedDeriv_one] using (hC2.differentiable_iteratedDeriv 1 (by decide)) t
    refine ⟨((hC2.differentiable_iteratedDeriv 0 (by decide)) t).hasDerivAt, ?_⟩
    have h2 : deriv (deriv f) t = -(ω ^ 2) • f t := by
      have h := heq t
      rw [iteratedDeriv_succ, iteratedDeriv_one] at h
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left h
    rw [← h2]
    exact hd1.hasDerivAt
  · intro h
    have hd0 : Differentiable ℝ f := fun t ↦ (h t).1.differentiableAt
    have hd1 : Differentiable ℝ (deriv f) := fun t ↦ (h t).2.differentiableAt
    have h2eq : iteratedDeriv 2 f = fun t ↦ -(ω ^ 2) • f t :=
      funext fun t ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (h t).2.deriv
    refine ⟨(contDiff_nat_iff_iteratedDeriv (n := 2)).mpr ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩,
      fun t ↦ by rw [h2eq]; simp⟩
    · interval_cases m
      · simpa using hd0.continuous
      · simpa using hd1.continuous
      · rw [h2eq]; exact continuous_const.smul hd0.continuous
    · interval_cases m
      · simpa using hd0
      · simpa using hd1

/-- Every `TauCeti.normalModeMotion ω x y` solves `ODE.IsHarmonicOscillatorSol ω` for all
`ω : ℝ` (including `ω = 0`). -/
theorem isHarmonicOscillatorSol_normalModeMotion (ω : ℝ) (x y : E) :
    IsHarmonicOscillatorSol ω (TauCeti.normalModeMotion ω x y) := by
  rw [isHarmonicOscillatorSol_iff_hasDerivAt]
  have hvel : deriv (TauCeti.normalModeMotion ω x y) =
      TauCeti.normalModeMotion ω y (-(ω ^ 2) • x) :=
    funext fun t ↦ (TauCeti.hasDerivAt_normalModeMotion ω x y t).deriv
  intro t
  rw [hvel]
  refine ⟨TauCeti.hasDerivAt_normalModeMotion ω x y t, ?_⟩
  simpa using TauCeti.hasDerivAt_normalModeMotion_of_apply_eq
    (A := -(ω ^ 2) • ContinuousLinearMap.id ℝ E) (ω := ω) (x := x) (y := y)
    (by simp) (by simp) t

/-- **Uniqueness of harmonic oscillator solutions**: every solution `f` of
`ODE.IsHarmonicOscillatorSol ω` equals `TauCeti.normalModeMotion ω (f 0) (deriv f 0)`, valid for
all `ω : ℝ` (including `ω = 0`). -/
theorem eq_normalModeMotion_of_isHarmonicOscillatorSol {ω : ℝ} {f : ℝ → E}
    (hf : IsHarmonicOscillatorSol ω f) :
    f = TauCeti.normalModeMotion ω (f 0) (deriv f 0) := by
  have hf' := isHarmonicOscillatorSol_iff_hasDerivAt.mp hf
  have hnm := isHarmonicOscillatorSol_iff_hasDerivAt.mp
    (isHarmonicOscillatorSol_normalModeMotion ω (f 0) (deriv f 0))
  have hvel0 : deriv (TauCeti.normalModeMotion ω (f 0) (deriv f 0)) 0 = deriv f 0 := by
    rw [(TauCeti.hasDerivAt_normalModeMotion ω (f 0) (deriv f 0) 0).deriv,
      TauCeti.normalModeMotion_apply_zero]
  exact TauCeti.eq_of_hasDerivAt_of_hasDerivAt_apply
    (A := -(ω ^ 2) • ContinuousLinearMap.id ℝ E)
    (fun t ↦ (hf' t).1) (fun t ↦ by simpa using (hf' t).2)
    (fun t ↦ (hnm t).1) (fun t ↦ by simpa using (hnm t).2)
    (t₀ := 0) (by simp) hvel0.symm

/-- **Complete normal-mode classification** of harmonic oscillator solutions valid for all `ω : ℝ`
(including `ω = 0`). -/
theorem isHarmonicOscillatorSol_iff_exists_normalModeMotion {ω : ℝ} {f : ℝ → E} :
    IsHarmonicOscillatorSol ω f ↔ ∃ x y : E, f = TauCeti.normalModeMotion ω x y :=
  ⟨fun hf ↦ ⟨f 0, deriv f 0, eq_normalModeMotion_of_isHarmonicOscillatorSol hf⟩,
    fun ⟨_, _, hf⟩ ↦ hf ▸ isHarmonicOscillatorSol_normalModeMotion ω _ _⟩

/-- **Classical cosine-sine classification** of harmonic oscillator solutions for `ω ≠ 0`. -/
theorem isHarmonicOscillatorSol_iff_exists_cos_sin {ω : ℝ} (hω : ω ≠ 0) {f : ℝ → E} :
    IsHarmonicOscillatorSol ω f ↔
      ∃ A B : E, ∀ t : ℝ, f t = Real.cos (ω * t) • A + Real.sin (ω * t) • B := by
  rw [isHarmonicOscillatorSol_iff_exists_normalModeMotion]
  constructor
  · rintro ⟨x, y, rfl⟩
    exact ⟨x, ω⁻¹ • y, fun t ↦ by
      rw [TauCeti.normalModeMotion_of_ne_zero hω, div_eq_mul_inv, mul_smul]⟩
  · rintro ⟨A, B, hf⟩
    exact ⟨A, ω • B, funext fun t ↦ by
      rw [hf t, TauCeti.normalModeMotion_of_ne_zero hω, smul_smul, div_mul_cancel₀ _ hω]⟩

/-- **Periodicity of harmonic oscillator solutions**: for `ω ≠ 0`, every solution `f` of
`ODE.IsHarmonicOscillatorSol ω` is periodic with period `2 * Real.pi / ω`. -/
theorem IsHarmonicOscillatorSol.periodic_two_pi_div {ω : ℝ} {f : ℝ → E}
    (hf : IsHarmonicOscillatorSol ω f) (hω : ω ≠ 0) :
    Function.Periodic f (2 * Real.pi / ω) := by
  obtain ⟨A, B, hAB⟩ := (isHarmonicOscillatorSol_iff_exists_cos_sin hω).mp hf
  intro t
  have harg : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by field_simp [hω]
  rw [hAB (t + 2 * Real.pi / ω), hAB t, harg, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Positive and negative `[Nontrivial E]` separation witnesses for `ODE.IsHarmonicOscillatorSol`
at any nonzero frequency `ω ≠ 0`. -/
theorem exists_isHarmonicOscillatorSol_witnesses [Nontrivial E] {ω : ℝ} (hω : ω ≠ 0) :
    (∃ f : ℝ → E, f ≠ 0 ∧ IsHarmonicOscillatorSol ω f) ∧
      (∃ g : ℝ → E, ¬ IsHarmonicOscillatorSol ω g) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨⟨TauCeti.normalModeMotion ω v 0, fun h0 ↦ ?_,
    isHarmonicOscillatorSol_normalModeMotion ω v 0⟩, ⟨fun _ ↦ v, ?_⟩⟩
  · have h0' := congrFun h0 0; simp [hv] at h0'
  · rintro ⟨_, heq⟩
    have h0 := heq 0
    simp only [iteratedDeriv_const, OfNat.ofNat_ne_zero, ↓reduceIte, zero_add] at h0
    rcases smul_eq_zero.mp h0 with hω0 | hv0
    · exact hω (sq_eq_zero_iff.mp hω0)
    · exact hv hv0

end HarmonicOscillator

/-! ### 3. Biquadratic characteristic polynomials and hyperbolic-trigonometric roots -/

section BiquadraticPolynomial

/-- The complex **biquadratic characteristic polynomial** `P_{a,b}(z) = z ^ 4 + a * z ^ 2 + b`
associated to `f⁽⁴⁾ + a f'' + b f = 0`. -/
def biquadraticPoly (a b : ℝ) (z : ℂ) : ℂ :=
  z ^ 4 + (a : ℂ) * z ^ 2 + (b : ℂ)

/-- Explicit defining formula for `ODE.biquadraticPoly`. -/
theorem biquadraticPoly_def (a b : ℝ) (z : ℂ) :
    biquadraticPoly a b z = z ^ 4 + (a : ℂ) * z ^ 2 + (b : ℂ) := by rfl

/-- Pointwise evaluation formula for `ODE.biquadraticPoly`. -/
@[simp, grind =]
theorem biquadraticPoly_apply (a b : ℝ) (z : ℂ) :
    biquadraticPoly a b z = z ^ 4 + (a : ℂ) * z ^ 2 + (b : ℂ) := by rfl

/-- The real **biquadratic characteristic polynomial** `p_{a,b}(r) = r ^ 4 + a * r ^ 2 + b`. -/
def biquadraticRealPoly (a b r : ℝ) : ℝ :=
  r ^ 4 + a * r ^ 2 + b

/-- Explicit defining formula for `ODE.biquadraticRealPoly`. -/
theorem biquadraticRealPoly_def (a b r : ℝ) :
    biquadraticRealPoly a b r = r ^ 4 + a * r ^ 2 + b := by rfl

/-- Pointwise evaluation formula for `ODE.biquadraticRealPoly`. -/
@[simp, grind =]
theorem biquadraticRealPoly_apply (a b r : ℝ) :
    biquadraticRealPoly a b r = r ^ 4 + a * r ^ 2 + b := by rfl

/-- The **biquadratic discriminant** `Δ(a, b) = a ^ 2 - 4 * b` of `r ^ 4 + a * r ^ 2 + b`. -/
def biquadraticDisc (a b : ℝ) : ℝ :=
  a ^ 2 - 4 * b

/-- Explicit defining formula for `ODE.biquadraticDisc`. -/
theorem biquadraticDisc_def (a b : ℝ) : biquadraticDisc a b = a ^ 2 - 4 * b := by rfl

/-- Pointwise evaluation formula for `ODE.biquadraticDisc`. -/
@[simp, grind =]
theorem biquadraticDisc_apply (a b : ℝ) : biquadraticDisc a b = a ^ 2 - 4 * b := by rfl

/-- The positive **hyperbolic decay/growth rate** `μ = √((-a + √(a² - 4b)) / 2)` for `b < 0`. -/
noncomputable def biquadraticHyperbolicRate (a b : ℝ) : ℝ :=
  Real.sqrt ((-a + Real.sqrt (biquadraticDisc a b)) / 2)

/-- Explicit defining formula for `ODE.biquadraticHyperbolicRate`. -/
theorem biquadraticHyperbolicRate_def (a b : ℝ) :
    biquadraticHyperbolicRate a b = Real.sqrt ((-a + Real.sqrt (a ^ 2 - 4 * b)) / 2) := by rfl

/-- The positive **trigonometric oscillation rate** `ν = √((a + √(a² - 4b)) / 2)` for `b < 0`. -/
noncomputable def biquadraticTrigRate (a b : ℝ) : ℝ :=
  Real.sqrt ((a + Real.sqrt (biquadraticDisc a b)) / 2)

/-- Explicit defining formula for `ODE.biquadraticTrigRate`. -/
theorem biquadraticTrigRate_def (a b : ℝ) :
    biquadraticTrigRate a b = Real.sqrt ((a + Real.sqrt (a ^ 2 - 4 * b)) / 2) := by rfl

/-- When `b < 0`, the discriminant `a ^ 2 - 4 * b` is strictly positive. -/
theorem biquadraticDisc_pos {a b : ℝ} (hb : b < 0) : 0 < biquadraticDisc a b := by
  rw [biquadraticDisc_apply]; nlinarith [sq_nonneg a]

/-- When `b < 0`, `|a| < √(a ^ 2 - 4 * b)`. -/
theorem abs_lt_sqrt_biquadraticDisc {a b : ℝ} (hb : b < 0) :
    |a| < Real.sqrt (biquadraticDisc a b) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg a) (by rw [biquadraticDisc_apply]; linarith)

/-- When `b < 0`, the hyperbolic rate `ODE.biquadraticHyperbolicRate a b` is strictly positive. -/
theorem biquadraticHyperbolicRate_pos {a b : ℝ} (hb : b < 0) :
    0 < biquadraticHyperbolicRate a b := by
  have h1 : a < Real.sqrt (a ^ 2 - 4 * b) :=
    (le_abs_self a).trans_lt (abs_lt_sqrt_biquadraticDisc (a := a) hb)
  rw [biquadraticHyperbolicRate_def]; exact Real.sqrt_pos.mpr (by linarith)

/-- When `b < 0`, the trigonometric rate `ODE.biquadraticTrigRate a b` is strictly positive. -/
theorem biquadraticTrigRate_pos {a b : ℝ} (hb : b < 0) :
    0 < biquadraticTrigRate a b := by
  have h1 : -a < Real.sqrt (a ^ 2 - 4 * b) :=
    (neg_le_abs a).trans_lt (abs_lt_sqrt_biquadraticDisc (a := a) hb)
  rw [biquadraticTrigRate_def]; exact Real.sqrt_pos.mpr (by linarith)

/-- Closed formula for the squared hyperbolic rate when `b < 0`. -/
theorem biquadraticHyperbolicRate_sq {a b : ℝ} (hb : b < 0) :
    biquadraticHyperbolicRate a b ^ 2 = (-a + Real.sqrt (a ^ 2 - 4 * b)) / 2 := by
  have h1 : a < Real.sqrt (a ^ 2 - 4 * b) :=
    (le_abs_self a).trans_lt (abs_lt_sqrt_biquadraticDisc (a := a) hb)
  rw [biquadraticHyperbolicRate_def, Real.sq_sqrt (by linarith)]

/-- Closed formula for the squared trigonometric rate when `b < 0`. -/
theorem biquadraticTrigRate_sq {a b : ℝ} (hb : b < 0) :
    biquadraticTrigRate a b ^ 2 = (a + Real.sqrt (a ^ 2 - 4 * b)) / 2 := by
  have h1 : -a < Real.sqrt (a ^ 2 - 4 * b) :=
    (neg_le_abs a).trans_lt (abs_lt_sqrt_biquadraticDisc (a := a) hb)
  rw [biquadraticTrigRate_def, Real.sq_sqrt (by linarith)]

/-- **First Vieta identity**: `ν ^ 2 - μ ^ 2 = a` when `b < 0`. -/
theorem biquadraticTrigRate_sq_sub_hyperbolicRate_sq {a b : ℝ} (hb : b < 0) :
    biquadraticTrigRate a b ^ 2 - biquadraticHyperbolicRate a b ^ 2 = a := by
  rw [biquadraticTrigRate_sq hb, biquadraticHyperbolicRate_sq hb]; ring

/-- **Sum of squared rates**: `μ ^ 2 + ν ^ 2 = √(a ^ 2 - 4 * b)` when `b < 0`. -/
theorem biquadraticHyperbolicRate_sq_add_trigRate_sq {a b : ℝ} (hb : b < 0) :
    biquadraticHyperbolicRate a b ^ 2 + biquadraticTrigRate a b ^ 2 =
      Real.sqrt (a ^ 2 - 4 * b) := by
  rw [biquadraticHyperbolicRate_sq hb, biquadraticTrigRate_sq hb]; ring

/-- **Second Vieta identity**: `μ ^ 2 * ν ^ 2 = -b` when `b < 0`. -/
theorem biquadraticHyperbolicRate_sq_mul_trigRate_sq {a b : ℝ} (hb : b < 0) :
    biquadraticHyperbolicRate a b ^ 2 * biquadraticTrigRate a b ^ 2 = -b := by
  rw [biquadraticHyperbolicRate_sq hb, biquadraticTrigRate_sq hb]
  have hsq : Real.sqrt (a ^ 2 - 4 * b) ^ 2 = a ^ 2 - 4 * b :=
    Real.sq_sqrt (biquadraticDisc_pos hb).le
  nlinarith

/-- The hyperbolic rate `μ` solves the real biquadratic equation `μ ^ 4 + a * μ ^ 2 + b = 0`. -/
theorem biquadraticRealPoly_hyperbolicRate {a b : ℝ} (hb : b < 0) :
    biquadraticRealPoly a b (biquadraticHyperbolicRate a b) = 0 := by
  rw [biquadraticRealPoly_apply]
  have h1 := biquadraticTrigRate_sq_sub_hyperbolicRate_sq (a := a) hb
  have h2 := biquadraticHyperbolicRate_sq_mul_trigRate_sq (a := a) hb
  linear_combination (biquadraticHyperbolicRate a b ^ 2) * h1.symm - h2.symm

/-- The trigonometric rate `ν` satisfies `ν ^ 4 - a * ν ^ 2 + b = 0`. -/
theorem biquadraticTrigRate_pow_four_sub {a b : ℝ} (hb : b < 0) :
    biquadraticTrigRate a b ^ 4 - a * biquadraticTrigRate a b ^ 2 + b = 0 := by
  have h1 := biquadraticTrigRate_sq_sub_hyperbolicRate_sq (a := a) hb
  have h2 := biquadraticHyperbolicRate_sq_mul_trigRate_sq (a := a) hb
  linear_combination -(biquadraticTrigRate a b ^ 2) * h1.symm - h2.symm

/-- **Complete four-root complex factorization** of `z ^ 4 + a * z ^ 2 + b` when `b < 0`:
`P_{a,b}(z) = (z - μ)(z + μ)(z - iν)(z + iν)`. -/
theorem biquadraticPoly_eq_prod_roots {a b : ℝ} (hb : b < 0) (z : ℂ) :
    biquadraticPoly a b z =
      (z - (biquadraticHyperbolicRate a b : ℂ)) * (z + (biquadraticHyperbolicRate a b : ℂ)) *
        (z - (biquadraticTrigRate a b : ℂ) * Complex.I) *
        (z + (biquadraticTrigRate a b : ℂ) * Complex.I) := by
  set μ := biquadraticHyperbolicRate a b
  set ν := biquadraticTrigRate a b
  have ha : (a : ℂ) = (ν : ℂ) ^ 2 - (μ : ℂ) ^ 2 := by
    exact_mod_cast (biquadraticTrigRate_sq_sub_hyperbolicRate_sq (a := a) hb).symm
  have hb' : (b : ℂ) = -((μ : ℂ) ^ 2 * (ν : ℂ) ^ 2) := by
    have h' : b = -(μ ^ 2 * ν ^ 2) := by
      linarith [biquadraticHyperbolicRate_sq_mul_trigRate_sq (a := a) hb]
    exact_mod_cast h'
  rw [biquadraticPoly_apply, ha, hb']
  linear_combination (z ^ 2 - (μ : ℂ) ^ 2) * (ν : ℂ) ^ 2 * Complex.I_sq

/-- **Exact complex root classification** of `z ^ 4 + a * z ^ 2 + b = 0` when `b < 0`:
the roots in `ℂ` are precisely `±μ` and `±iν`. -/
theorem biquadraticPoly_eq_zero_iff {a b : ℝ} (hb : b < 0) (z : ℂ) :
    biquadraticPoly a b z = 0 ↔
      z = (biquadraticHyperbolicRate a b : ℂ) ∨
      z = -(biquadraticHyperbolicRate a b : ℂ) ∨
      z = (biquadraticTrigRate a b : ℂ) * Complex.I ∨
      z = -((biquadraticTrigRate a b : ℂ) * Complex.I) := by
  rw [biquadraticPoly_eq_prod_roots hb z]
  simp [sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]

end BiquadraticPolynomial

/-! ### 4. Fourth-order biquadratic ODEs on real normed spaces -/

section BiquadraticODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function `f : ℝ → E` solves the **fourth-order constant-coefficient biquadratic ODE**
`f⁽⁴⁾ + a • f'' + b • f = 0` if `f` is `C⁴` on `ℝ` and satisfies the equation everywhere. -/
def IsBiquadraticODESol (a b : ℝ) (f : ℝ → E) : Prop :=
  ContDiff ℝ 4 f ∧ ∀ x : ℝ, iteratedDeriv 4 f x + a • iteratedDeriv 2 f x + b • f x = 0

/-- Explicit defining formula for `ODE.IsBiquadraticODESol`. -/
theorem isBiquadraticODESol_def (a b : ℝ) (f : ℝ → E) :
    IsBiquadraticODESol a b f =
      (ContDiff ℝ 4 f ∧
        ∀ x : ℝ, iteratedDeriv 4 f x + a • iteratedDeriv 2 f x + b • f x = 0) := by rfl

/-- Characterization of `ODE.IsBiquadraticODESol` via `C⁴` regularity and the fourth-order
biquadratic equation. -/
@[grind =]
theorem isBiquadraticODESol_iff {a b : ℝ} {f : ℝ → E} :
    IsBiquadraticODESol a b f ↔
      ContDiff ℝ 4 f ∧
        ∀ x : ℝ, iteratedDeriv 4 f x + a • iteratedDeriv 2 f x + b • f x = 0 := by rfl

/-- **Helmholtz-operator factorization** of the fourth-order biquadratic operator: for any `C⁴`
function `f : ℝ → E`, `(D² - μ² I) ∘ (D² + ν² I)` equals `f⁽⁴⁾ + (ν² - μ²) f'' - (μ² ν²) f`. -/
theorem biquadraticOp_eq_helmholtz_comp {f : ℝ → E} (hf : ContDiff ℝ 4 f) (μ ν x : ℝ) :
    iteratedDeriv 2 (fun t ↦ iteratedDeriv 2 f t + (ν ^ 2) • f t) x -
        (μ ^ 2) • (iteratedDeriv 2 f x + (ν ^ 2) • f x) =
      iteratedDeriv 4 f x + (ν ^ 2 - μ ^ 2) • iteratedDeriv 2 f x +
        (-(μ ^ 2 * ν ^ 2)) • f x := by
  have hC2 : ContDiff ℝ 2 (iteratedDeriv 2 f) := by
    refine (contDiff_nat_iff_iteratedDeriv (n := 2)).mpr ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · interval_cases m
      · simpa only [iteratedDeriv_zero] using hf.continuous_iteratedDeriv 2 (by decide)
      · simpa only [iteratedDeriv_one, ← iteratedDeriv_succ] using
          hf.continuous_iteratedDeriv 3 (by decide)
      · simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
          hf.continuous_iteratedDeriv 4 (by decide)
    · interval_cases m
      · simpa only [iteratedDeriv_zero] using hf.differentiable_iteratedDeriv 2 (by decide)
      · simpa only [iteratedDeriv_one, ← iteratedDeriv_succ] using
          hf.differentiable_iteratedDeriv 3 (by decide)
  have h0 : ContDiffAt ℝ 2 (fun t ↦ (ν ^ 2) • f t) x :=
    (hf.of_le (by decide)).contDiffAt.const_smul (ν ^ 2)
  have hiter4 : iteratedDeriv 2 (iteratedDeriv 2 f) x = iteratedDeriv 4 f x := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [iteratedDeriv_fun_add hC2.contDiffAt h0, iteratedDeriv_fun_const_smul_field, hiter4]
  module

/-- Scaled `ODE.helmholtzOp` form of the biquadratic factorization when `μ ≠ 0` and `ν ≠ 0`. -/
theorem neg_sq_mul_sq_smul_helmholtzOp_comp {f : ℝ → E} (hf : ContDiff ℝ 4 f)
    {μ ν : ℝ} (hμ : μ ≠ 0) (hν : ν ≠ 0) (x : ℝ) :
    (-(μ ^ 2 * ν ^ 2)) • helmholtzOp (μ ^ 2)⁻¹ (helmholtzOp (-(ν ^ 2)⁻¹) f) x =
      iteratedDeriv 4 f x + (ν ^ 2 - μ ^ 2) • iteratedDeriv 2 f x +
        (-(μ ^ 2 * ν ^ 2)) • f x := by
  have hinner : helmholtzOp (-(ν ^ 2)⁻¹) f =
      fun t ↦ (ν ^ 2)⁻¹ • (iteratedDeriv 2 f t + (ν ^ 2) • f t) := by
    funext t
    rw [helmholtzOp_apply, smul_add, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hν)]
    module
  rw [helmholtzOp_apply, hinner, iteratedDeriv_fun_const_smul_field,
    ← biquadraticOp_eq_helmholtz_comp hf μ ν x]
  have hμ2 : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ
  have hν2 : ν ^ 2 ≠ 0 := pow_ne_zero 2 hν
  simp only [smul_sub, smul_smul]
  rw [show -(μ ^ 2 * ν ^ 2) * (ν ^ 2)⁻¹ = -(μ ^ 2) by field_simp [hν2],
    show -(μ ^ 2 * ν ^ 2) * ((μ ^ 2)⁻¹ * (ν ^ 2)⁻¹) = -1 by field_simp [hμ2, hν2]]
  module

/-- The canonical **four-mode fundamental solution** of
`f⁽⁴⁾ + (ν² - μ²) f'' - (μ² ν²) f = 0` on a real normed space `E`:
`cosh (μ x) • c₁ + sinh (μ x) • c₂ + cos (ν x) • c₃ + sin (ν x) • c₄`. -/
noncomputable def biquadraticMode (μ ν : ℝ) (c₁ c₂ c₃ c₄ : E) (x : ℝ) : E :=
  Real.cosh (μ * x) • c₁ + Real.sinh (μ * x) • c₂ +
    Real.cos (ν * x) • c₃ + Real.sin (ν * x) • c₄

/-- Explicit defining formula for `ODE.biquadraticMode`. -/
theorem biquadraticMode_def (μ ν : ℝ) (c₁ c₂ c₃ c₄ : E) :
    biquadraticMode μ ν c₁ c₂ c₃ c₄ = fun x ↦
      Real.cosh (μ * x) • c₁ + Real.sinh (μ * x) • c₂ +
        Real.cos (ν * x) • c₃ + Real.sin (ν * x) • c₄ := by rfl

/-- Pointwise evaluation formula for `ODE.biquadraticMode`. -/
@[simp, grind =]
theorem biquadraticMode_apply (μ ν : ℝ) (c₁ c₂ c₃ c₄ : E) (x : ℝ) :
    biquadraticMode μ ν c₁ c₂ c₃ c₄ x =
      Real.cosh (μ * x) • c₁ + Real.sinh (μ * x) • c₂ +
        Real.cos (ν * x) • c₃ + Real.sin (ν * x) • c₄ := by rfl

/-- Value of `ODE.biquadraticMode` at `x = 0`. -/
theorem biquadraticMode_zero_eval (μ ν : ℝ) (c₁ c₂ c₃ c₄ : E) :
    biquadraticMode μ ν c₁ c₂ c₃ c₄ 0 = c₁ + c₃ := by
  simp [biquadraticMode_apply]

/-- Every `ODE.biquadraticMode` is smooth (`Cⁿ` for every `n : WithTop ℕ∞`). -/
theorem contDiff_biquadraticMode {n : WithTop ℕ∞} (μ ν : ℝ) (c₁ c₂ c₃ c₄ : E) :
    ContDiff ℝ n (biquadraticMode μ ν c₁ c₂ c₃ c₄) := by
  rw [biquadraticMode_def]
  exact ((((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).smul contDiff_const).add
      ((Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).smul contDiff_const)).add
      ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul contDiff_const)).add
      ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const)

/-- First derivative of `ODE.biquadraticMode`: shifts coefficients `(c₁, c₂, c₃, c₄)` to
`(μ • c₂, μ • c₁, ν • c₄, -(ν • c₃))`. -/
theorem hasDerivAt_biquadraticMode (μ ν : ℝ) (c₁ c₂ c₃ c₄ : E) (x : ℝ) :
    HasDerivAt (biquadraticMode μ ν c₁ c₂ c₃ c₄)
      (biquadraticMode μ ν (μ • c₂) (μ • c₁) (ν • c₄) (-(ν • c₃)) x) x := by
  rw [biquadraticMode_def]
  have hμ : HasDerivAt (fun t ↦ μ * t) μ x := by simpa using (hasDerivAt_id x).const_mul μ
  have hν : HasDerivAt (fun t ↦ ν * t) ν x := by simpa using (hasDerivAt_id x).const_mul ν
  refine (((hμ.cosh.smul_const c₁).add (hμ.sinh.smul_const c₂)).add
      (hν.cos.smul_const c₃)).add (hν.sin.smul_const c₄) |>.congr_deriv ?_
  rw [biquadraticMode_apply]; module

/-- Exact `deriv` formula for `ODE.biquadraticMode`. -/
theorem deriv_biquadraticMode (μ ν : ℝ) (c₁ c₂ c₃ c₄ : E) :
    deriv (biquadraticMode μ ν c₁ c₂ c₃ c₄) =
      biquadraticMode μ ν (μ • c₂) (μ • c₁) (ν • c₄) (-(ν • c₃)) :=
  funext fun x ↦ (hasDerivAt_biquadraticMode μ ν c₁ c₂ c₃ c₄ x).deriv

/-- Exact second iterated derivative of `ODE.biquadraticMode`. -/
theorem iteratedDeriv_two_biquadraticMode (μ ν : ℝ) (c₁ c₂ c₃ c₄ : E) :
    iteratedDeriv 2 (biquadraticMode μ ν c₁ c₂ c₃ c₄) =
      biquadraticMode μ ν ((μ ^ 2) • c₁) ((μ ^ 2) • c₂)
        (-((ν ^ 2) • c₃)) (-((ν ^ 2) • c₄)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_biquadraticMode, deriv_biquadraticMode]
  funext x; simp only [biquadraticMode_apply, smul_neg, smul_smul, sq]

/-- Exact third iterated derivative of `ODE.biquadraticMode`. -/
theorem iteratedDeriv_three_biquadraticMode (μ ν : ℝ) (c₁ c₂ c₃ c₄ : E) :
    iteratedDeriv 3 (biquadraticMode μ ν c₁ c₂ c₃ c₄) =
      biquadraticMode μ ν ((μ ^ 3) • c₂) ((μ ^ 3) • c₁)
        (-((ν ^ 3) • c₄)) ((ν ^ 3) • c₃) := by
  rw [iteratedDeriv_succ, iteratedDeriv_two_biquadraticMode, deriv_biquadraticMode]
  funext x
  simp only [biquadraticMode_apply, smul_neg, neg_neg, smul_smul,
    show μ * μ ^ 2 = μ ^ 3 by ring, show ν * ν ^ 2 = ν ^ 3 by ring]

/-- Exact fourth iterated derivative of `ODE.biquadraticMode`. -/
theorem iteratedDeriv_four_biquadraticMode (μ ν : ℝ) (c₁ c₂ c₃ c₄ : E) :
    iteratedDeriv 4 (biquadraticMode μ ν c₁ c₂ c₃ c₄) =
      biquadraticMode μ ν ((μ ^ 4) • c₁) ((μ ^ 4) • c₂)
        ((ν ^ 4) • c₃) ((ν ^ 4) • c₄) := by
  rw [iteratedDeriv_succ, iteratedDeriv_three_biquadraticMode, deriv_biquadraticMode]
  funext x
  simp only [biquadraticMode_apply, smul_neg, neg_neg, smul_smul,
    show μ * μ ^ 3 = μ ^ 4 by ring, show ν * ν ^ 3 = ν ^ 4 by ring]

/-- Every `ODE.biquadraticMode` solves `f⁽⁴⁾ + (ν² - μ²) f'' - (μ² ν²) f = 0`. -/
theorem isBiquadraticODESol_mode (μ ν : ℝ) (c₁ c₂ c₃ c₄ : E) :
    IsBiquadraticODESol (ν ^ 2 - μ ^ 2) (-(μ ^ 2 * ν ^ 2))
      (biquadraticMode μ ν c₁ c₂ c₃ c₄) := by
  refine ⟨contDiff_biquadraticMode μ ν c₁ c₂ c₃ c₄, fun x ↦ ?_⟩
  rw [iteratedDeriv_four_biquadraticMode, iteratedDeriv_two_biquadraticMode]
  simp only [biquadraticMode_apply]; module

/-- **Global Cauchy uniqueness for the fourth-order biquadratic ODE** on an arbitrary real normed
space `E`: two solutions whose 3-jets agree at some `x₀ : ℝ` are equal everywhere on `ℝ`. -/
theorem eq_of_isBiquadraticODESol {a b : ℝ} {f g : ℝ → E}
    (hf : IsBiquadraticODESol a b f) (hg : IsBiquadraticODESol a b g) {x₀ : ℝ}
    (h0 : f x₀ = g x₀) (h1 : deriv f x₀ = deriv g x₀)
    (h2 : iteratedDeriv 2 f x₀ = iteratedDeriv 2 g x₀)
    (h3 : iteratedDeriv 3 f x₀ = iteratedDeriv 3 g x₀) : f = g := by
  let p0 : (E × E) × (E × E) →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.fst ℝ (E × E) (E × E))
  let p1 : (E × E) × (E × E) →L[ℝ] E :=
    (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.fst ℝ (E × E) (E × E))
  let p2 : (E × E) × (E × E) →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ (E × E) (E × E))
  let p3 : (E × E) × (E × E) →L[ℝ] E :=
    (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ (E × E) (E × E))
  let V : (E × E) × (E × E) →L[ℝ] (E × E) × (E × E) :=
    (p1.prod p2).prod (p3.prod (-(a • p2) - b • p0))
  have hjet : ∀ {u : ℝ → E}, IsBiquadraticODESol a b u → ∀ x : ℝ,
      HasDerivAt (fun t ↦ ((u t, deriv u t), (iteratedDeriv 2 u t, iteratedDeriv 3 u t)))
        (V ((u x, deriv u x), (iteratedDeriv 2 u x, iteratedDeriv 3 u x))) x := by
    intro u hu x
    have hd0 : HasDerivAt u (deriv u x) x :=
      ((hu.1.differentiable_iteratedDeriv 0 (by decide)) x).hasDerivAt
    have hd1 : HasDerivAt (deriv u) (iteratedDeriv 2 u x) x := by
      have hdiff := (hu.1.differentiable_iteratedDeriv 1 (by decide)) x
      rw [iteratedDeriv_one] at hdiff
      rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hdiff.hasDerivAt
    have hd2 : HasDerivAt (iteratedDeriv 2 u) (iteratedDeriv 3 u x) x := by
      rw [iteratedDeriv_succ (n := 2)]
      exact ((hu.1.differentiable_iteratedDeriv 2 (by decide)) x).hasDerivAt
    have hd3 : HasDerivAt (iteratedDeriv 3 u)
        (-(a • iteratedDeriv 2 u x) - b • u x) x := by
      have heq4 : deriv (iteratedDeriv 3 u) x = -(a • iteratedDeriv 2 u x) - b • u x := by
        have h4 := hu.2 x
        rw [iteratedDeriv_succ] at h4
        have h4' : deriv (iteratedDeriv 3 u) x + (a • iteratedDeriv 2 u x + b • u x) = 0 := by
          simpa [add_assoc] using h4
        rw [eq_neg_of_add_eq_zero_left h4', neg_add, sub_eq_add_neg]
      rw [← heq4]
      exact ((hu.1.differentiable_iteratedDeriv 3 (by decide)) x).hasDerivAt
    exact (hd0.prodMk hd1).prodMk (hd2.prodMk hd3)
  have huniq := ODE_solution_unique_univ (v := fun _ ↦ V) (s := fun _ ↦ Set.univ)
    (f := fun t ↦ ((f t, deriv f t), (iteratedDeriv 2 f t, iteratedDeriv 3 f t)))
    (g := fun t ↦ ((g t, deriv g t), (iteratedDeriv 2 g t, iteratedDeriv 3 g t)))
    (t₀ := x₀) (fun _ ↦ V.lipschitzWith.lipschitzOnWith)
    (fun x ↦ ⟨hjet hf x, trivial⟩) (fun x ↦ ⟨hjet hg x, trivial⟩)
    (Prod.ext (Prod.ext h0 h1) (Prod.ext h2 h3))
  exact funext fun x ↦ congrArg (fun p ↦ p.1.1) (congrFun huniq x)

private lemma jet_linear_recovery {α₁ α₂ β₁ β₂ : ℝ} (u v : E)
    (h1 : α₁ + α₂ = 1) (h2 : β₁ - β₂ = 0) :
    u = (α₁ • u + β₁ • v) + (α₂ • u - β₂ • v) := by
  calc u = (1 : ℝ) • u + (0 : ℝ) • v := by simp
    _ = (α₁ + α₂) • u + (β₁ - β₂) • v := by rw [h1, h2]
    _ = (α₁ • u + β₁ • v) + (α₂ • u - β₂ • v) := by rw [add_smul, sub_smul]; abel

private lemma jet_linear_recovery_neg {α₁ α₂ β₁ β₂ : ℝ} (u v : E)
    (h1 : α₁ - α₂ = 0) (h2 : β₁ + β₂ = 1) :
    v = (α₁ • u + β₁ • v) + -(α₂ • u - β₂ • v) := by
  calc v = (0 : ℝ) • u + (1 : ℝ) • v := by simp
    _ = (α₁ - α₂) • u + (β₁ + β₂) • v := by rw [h1, h2]
    _ = (α₁ • u + β₁ • v) + -(α₂ • u - β₂ • v) := by rw [sub_smul, add_smul]; abel

/-- **Closed-form coefficient inversion** for a solution `f` of `f⁽⁴⁾ + a f'' + b f = 0` when
`b < 0`: recovers the four-mode coefficients explicitly from the initial 3-jet
`(f 0, f' 0, f'' 0, f''' 0)`. -/
theorem eq_biquadraticMode_of_isBiquadraticODESol {a b : ℝ} (hb : b < 0) {f : ℝ → E}
    (hf : IsBiquadraticODESol a b f) :
    let μ := biquadraticHyperbolicRate a b
    let ν := biquadraticTrigRate a b
    let s := μ ^ 2 + ν ^ 2
    f = biquadraticMode μ ν
      (s⁻¹ • ((ν ^ 2) • f 0 + iteratedDeriv 2 f 0))
      ((μ * s)⁻¹ • ((ν ^ 2) • deriv f 0 + iteratedDeriv 3 f 0))
      (s⁻¹ • ((μ ^ 2) • f 0 - iteratedDeriv 2 f 0))
      ((ν * s)⁻¹ • ((μ ^ 2) • deriv f 0 - iteratedDeriv 3 f 0)) := by
  intro μ ν s
  have hμ : μ ≠ 0 := (biquadraticHyperbolicRate_pos hb).ne'
  have hν : ν ≠ 0 := (biquadraticTrigRate_pos hb).ne'
  have hs : s ≠ 0 := (add_pos (sq_pos_of_ne_zero hμ) (sq_pos_of_ne_zero hν)).ne'
  have hs_def : s = μ ^ 2 + ν ^ 2 := rfl
  set c₁ := s⁻¹ • ((ν ^ 2) • f 0 + iteratedDeriv 2 f 0)
  set c₂ := (μ * s)⁻¹ • ((ν ^ 2) • deriv f 0 + iteratedDeriv 3 f 0)
  set c₃ := s⁻¹ • ((μ ^ 2) • f 0 - iteratedDeriv 2 f 0)
  set c₄ := (ν * s)⁻¹ • ((μ ^ 2) • deriv f 0 - iteratedDeriv 3 f 0)
  have hmode : IsBiquadraticODESol a b (biquadraticMode μ ν c₁ c₂ c₃ c₄) := by
    have ha : ν ^ 2 - μ ^ 2 = a := biquadraticTrigRate_sq_sub_hyperbolicRate_sq hb
    have hb' : -(μ ^ 2 * ν ^ 2) = b := by
      linarith [biquadraticHyperbolicRate_sq_mul_trigRate_sq (a := a) hb]
    simpa only [ha, hb'] using isBiquadraticODESol_mode μ ν c₁ c₂ c₃ c₄
  refine eq_of_isBiquadraticODESol hf hmode (x₀ := 0) ?_ ?_ ?_ ?_
  · rw [biquadraticMode_zero_eval]
    simp only [c₁, c₃, smul_add, smul_sub, smul_smul]
    exact jet_linear_recovery (f 0) (iteratedDeriv 2 f 0)
      (by field_simp [hs]; linarith) (sub_self _)
  · rw [deriv_biquadraticMode, biquadraticMode_zero_eval]
    simp only [c₂, c₄, smul_add, smul_sub, smul_smul]
    exact jet_linear_recovery (deriv f 0) (iteratedDeriv 3 f 0)
      (by field_simp [hμ, hν, hs]; linarith) (by field_simp [hμ, hν, hs]; ring)
  · rw [iteratedDeriv_two_biquadraticMode, biquadraticMode_zero_eval]
    simp only [c₁, c₃, smul_add, smul_sub, smul_smul]
    exact jet_linear_recovery_neg (f 0) (iteratedDeriv 2 f 0)
      (by ring) (by field_simp [hs]; linarith)
  · rw [iteratedDeriv_three_biquadraticMode, biquadraticMode_zero_eval]
    simp only [c₂, c₄, smul_add, smul_sub, smul_smul]
    exact jet_linear_recovery_neg (deriv f 0) (iteratedDeriv 3 f 0)
      (by field_simp [hμ, hν, hs]; ring) (by field_simp [hμ, hν, hs]; linarith)

/-- **Linear independence of the four fundamental modes**: when `μ ≠ 0` and `ν ≠ 0`,
`biquadraticMode μ ν c₁ c₂ c₃ c₄ = 0` iff `c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0`. -/
theorem biquadraticMode_eq_zero_iff {μ ν : ℝ} (hμ : μ ≠ 0) (hν : ν ≠ 0)
    {c₁ c₂ c₃ c₄ : E} :
    biquadraticMode μ ν c₁ c₂ c₃ c₄ = 0 ↔
      c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 := by
  constructor
  · intro h
    have hs : μ ^ 2 + ν ^ 2 ≠ 0 :=
      (add_pos (sq_pos_of_ne_zero hμ) (sq_pos_of_ne_zero hν)).ne'
    have h0 : c₁ + c₃ = 0 := by
      simpa [biquadraticMode_zero_eval] using congrFun h 0
    have h1 : μ • c₂ + ν • c₄ = 0 := by
      simpa [deriv_biquadraticMode, biquadraticMode_zero_eval] using
        congrArg (fun u : ℝ → E ↦ deriv u 0) h
    have h2 : (μ ^ 2) • c₁ - (ν ^ 2) • c₃ = 0 := by
      simpa [iteratedDeriv_two_biquadraticMode, biquadraticMode_zero_eval, sub_eq_add_neg] using
        congrArg (fun u : ℝ → E ↦ iteratedDeriv 2 u 0) h
    have h3 : (μ ^ 3) • c₂ - (ν ^ 3) • c₄ = 0 := by
      simpa [iteratedDeriv_three_biquadraticMode, biquadraticMode_zero_eval, sub_eq_add_neg] using
        congrArg (fun u : ℝ → E ↦ iteratedDeriv 3 u 0) h
    have hc₁ : c₁ = 0 := by
      have hsum : (μ ^ 2 + ν ^ 2) • c₁ = 0 := by
        calc (μ ^ 2 + ν ^ 2) • c₁
            = ((μ ^ 2) • c₁ - (ν ^ 2) • c₃) + (ν ^ 2) • (c₁ + c₃) := by module
          _ = 0 := by rw [h2, h0, smul_zero, add_zero]
      exact (smul_eq_zero.mp hsum).resolve_left hs
    have hc₃ : c₃ = 0 := by rwa [hc₁, zero_add] at h0
    have hc₂ : c₂ = 0 := by
      have hsum : (μ * (μ ^ 2 + ν ^ 2)) • c₂ = 0 := by
        calc (μ * (μ ^ 2 + ν ^ 2)) • c₂
            = ((μ ^ 3) • c₂ - (ν ^ 3) • c₄) +
                (ν ^ 2) • (μ • c₂ + ν • c₄) := by module
          _ = 0 := by rw [h3, h1, smul_zero, add_zero]
      exact (smul_eq_zero.mp hsum).resolve_left (mul_ne_zero hμ hs)
    have hc₄ : c₄ = 0 := by
      rw [hc₂, smul_zero, zero_add] at h1
      exact (smul_eq_zero.mp h1).resolve_left hν
    exact ⟨hc₁, hc₂, hc₃, hc₄⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    funext x; simp [biquadraticMode_apply]

/-- **Uniqueness of mode coefficients**: when `μ ≠ 0` and `ν ≠ 0`, two four-mode combinations
coincide as functions on `ℝ` if and only if their four coefficient vectors coincide. -/
theorem biquadraticMode_eq_iff {μ ν : ℝ} (hμ : μ ≠ 0) (hν : ν ≠ 0)
    {c₁ c₂ c₃ c₄ d₁ d₂ d₃ d₄ : E} :
    biquadraticMode μ ν c₁ c₂ c₃ c₄ = biquadraticMode μ ν d₁ d₂ d₃ d₄ ↔
      c₁ = d₁ ∧ c₂ = d₂ ∧ c₃ = d₃ ∧ c₄ = d₄ := by
  have hsub :
      biquadraticMode μ ν c₁ c₂ c₃ c₄ - biquadraticMode μ ν d₁ d₂ d₃ d₄ =
        biquadraticMode μ ν (c₁ - d₁) (c₂ - d₂) (c₃ - d₃) (c₄ - d₄) := by
    funext x; simp only [Pi.sub_apply, biquadraticMode_apply, smul_sub]; abel
  rw [← sub_eq_zero, hsub, biquadraticMode_eq_zero_iff hμ hν]
  simp [sub_eq_zero]

/-- **Exact four-mode classification** of `f⁽⁴⁾ + a f'' + b f = 0` for `b < 0` on an arbitrary
real normed space `E`. -/
theorem isBiquadraticODESol_iff_exists_biquadraticMode {a b : ℝ} (hb : b < 0) {f : ℝ → E} :
    IsBiquadraticODESol a b f ↔
      ∃ c₁ c₂ c₃ c₄ : E,
        f = biquadraticMode (biquadraticHyperbolicRate a b) (biquadraticTrigRate a b)
          c₁ c₂ c₃ c₄ := by
  constructor
  · intro hf
    exact ⟨_, _, _, _, eq_biquadraticMode_of_isBiquadraticODESol hb hf⟩
  · rintro ⟨c₁, c₂, c₃, c₄, rfl⟩
    have ha : biquadraticTrigRate a b ^ 2 - biquadraticHyperbolicRate a b ^ 2 = a :=
      biquadraticTrigRate_sq_sub_hyperbolicRate_sq hb
    have hb' : -(biquadraticHyperbolicRate a b ^ 2 * biquadraticTrigRate a b ^ 2) = b := by
      linarith [biquadraticHyperbolicRate_sq_mul_trigRate_sq (a := a) hb]
    simpa only [ha, hb'] using
      isBiquadraticODESol_mode (biquadraticHyperbolicRate a b) (biquadraticTrigRate a b)
        c₁ c₂ c₃ c₄

/-- **Unique four-mode representation** of `f⁽⁴⁾ + a f'' + b f = 0` for `b < 0`: `f` solves
`ODE.IsBiquadraticODESol a b` iff there exists a unique quadruple `(c₁, c₂, c₃, c₄)` representing
`f`. -/
theorem isBiquadraticODESol_iff_existsUnique_biquadraticMode
    {a b : ℝ} (hb : b < 0) {f : ℝ → E} :
    IsBiquadraticODESol a b f ↔
      ∃! c : E × E × E × E,
        f = biquadraticMode (biquadraticHyperbolicRate a b) (biquadraticTrigRate a b)
          c.1 c.2.1 c.2.2.1 c.2.2.2 := by
  rw [isBiquadraticODESol_iff_exists_biquadraticMode hb]
  have hμ : biquadraticHyperbolicRate a b ≠ 0 := (biquadraticHyperbolicRate_pos hb).ne'
  have hν : biquadraticTrigRate a b ≠ 0 := (biquadraticTrigRate_pos hb).ne'
  constructor
  · rintro ⟨c₁, c₂, c₃, c₄, rfl⟩
    refine ⟨(c₁, c₂, c₃, c₄), rfl, ?_⟩
    rintro ⟨d₁, d₂, d₃, d₄⟩ heq
    obtain ⟨h1, h2, h3, h4⟩ := (biquadraticMode_eq_iff hμ hν).mp heq.symm
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
  · rintro ⟨⟨c₁, c₂, c₃, c₄⟩, rfl, _⟩
    exact ⟨c₁, c₂, c₃, c₄, rfl⟩

/-- Positive and negative `[Nontrivial E]` separation witnesses for `ODE.IsBiquadraticODESol`
when `b < 0`. -/
theorem exists_isBiquadraticODESol_witnesses [Nontrivial E] {a b : ℝ} (hb : b < 0) :
    (∃ f : ℝ → E, f ≠ 0 ∧ IsBiquadraticODESol a b f) ∧
      (∃ g : ℝ → E, ¬ IsBiquadraticODESol a b g) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  set μ := biquadraticHyperbolicRate a b
  set ν := biquadraticTrigRate a b
  refine ⟨⟨biquadraticMode μ ν v 0 0 0, fun h0 ↦ ?_,
    (isBiquadraticODESol_iff_exists_biquadraticMode hb).mpr ⟨v, 0, 0, 0, rfl⟩⟩,
    ⟨fun _ ↦ v, ?_⟩⟩
  · have h0' := congrFun h0 0; simp [hv] at h0'
  · rintro ⟨_, heq⟩
    have h0 := heq 0
    simp only [iteratedDeriv_const, OfNat.ofNat_ne_zero, ↓reduceIte, smul_zero, add_zero,
      zero_add] at h0
    rcases smul_eq_zero.mp h0 with hb0 | hv0
    · exact hb.ne hb0
    · exact hv hv0

end BiquadraticODE

end ODE
