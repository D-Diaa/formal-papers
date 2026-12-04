module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Time-Amplitude Scaling and Rational Isochrony for Homogeneous ODEs

Reusable theory for the exponential time-amplitude scaling transformation reducing autonomous
homogeneous ordinary differential equations `dx/dτ = f(x)` to non-autonomous
linear-plus-homogeneous systems `dw/dt = (α / (p - 1)) • w(t) + f(w(t))` and generating exact
periodic orbits under imaginary frequency `α = i ω`:

1. **Exponential time map**: `ODE.expTimeMap α t = (Complex.exp (α * t) - 1) / α`, its initial
   value `ODE.expTimeMap_zero`, and its derivative `ODE.hasDerivAt_expTimeMap`.
2. **Isochronous scaling transformations**: `ODE.isochronousScale α p x t` (complex exponent
   `p : ℂ`) and `ODE.isochronousScaleInt α m x t` (integer exponent `m : ℤ`), with defining
   equations and initial-value identities.
3. **ODE transformation theorems**: `ODE.hasDerivAt_isochronousScale_of_exp_hom`, the
   branch-cut-free integer-exponent theorem `ODE.hasDerivAt_isochronousScaleInt`, and
   complex/rational-exponent theorems `ODE.hasDerivAt_isochronousScale_of_slitPlane`,
   `ODE.hasDerivAt_isochronousScaleRat`, and `ODE.hasDerivAt_isochronousScale_of_re_pos`.
4. **Exact rational-period isochrony**: for `α = Complex.I * ω` (`ω ≠ 0`),
   `ODE.expTimeMap_periodic`, `ODE.isochronousScale_periodic` (for `p : ℚ`, `p ≠ 1`), and
   `ODE.isochronousScaleInt_periodic` (for `m : ℤ`, `m ≠ 1`).
5. **Active witness**: `ODE.isochronousScaleInt_riccati_witness` for degree `m = 2`.

All results are proved from standard Lean axioms.
-/

public section

noncomputable section

open Set

namespace ODE

/-! ### 1. Exponential Time Reparametrization -/

/-- Exponential time-reparametrization map `τ(t) = (exp(α t) - 1) / α`. -/
@[expose] noncomputable def expTimeMap (α : ℂ) (t : ℝ) : ℂ :=
  (Complex.exp (α * (t : ℂ)) - 1) / α

/-- Explicit function-level formula for `ODE.expTimeMap`. -/
theorem expTimeMap_def (α : ℂ) :
    expTimeMap α = fun t : ℝ ↦ (Complex.exp (α * (t : ℂ)) - 1) / α := rfl

/-- Pointwise defining formula for `ODE.expTimeMap`. -/
@[simp]
theorem expTimeMap_apply (α : ℂ) (t : ℝ) :
    expTimeMap α t = (Complex.exp (α * (t : ℂ)) - 1) / α := rfl

/-- `ODE.expTimeMap` vanishes at `t = 0`. -/
theorem expTimeMap_zero (α : ℂ) : expTimeMap α 0 = 0 := by
  simp [expTimeMap_apply]

/-- Derivative of `ODE.expTimeMap α` with respect to real time `t` when `α ≠ 0`. -/
theorem hasDerivAt_expTimeMap {α : ℂ} (hα : α ≠ 0) (t : ℝ) :
    HasDerivAt (expTimeMap α) (Complex.exp (α * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun z : ℂ ↦ α * z) α (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).const_mul α
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (α * (s : ℂ)))
      (Complex.exp (α * (t : ℂ)) * α) t :=
    ((Complex.hasDerivAt_exp (α * (t : ℂ))).comp (t : ℂ) hlin).comp_ofReal
  have hdiv : HasDerivAt (expTimeMap α) ((Complex.exp (α * (t : ℂ)) * α) / α) t := by
    simpa [expTimeMap_def] using (hexp.sub_const 1).div_const α
  rwa [mul_div_cancel_right₀ _ hα] at hdiv

/-! ### 2. Isochronous Scaling Transformations -/

/-- Exponential time-amplitude scaling transformation
`w(t) = exp(α t / (p - 1)) • x(expTimeMap α t)` for complex exponent `p`. -/
@[expose] noncomputable def isochronousScale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α p : ℂ) (x : ℂ → E) (t : ℝ) : E :=
  Complex.exp (α * (t : ℂ) / (p - 1)) • x (expTimeMap α t)

/-- Explicit function-level formula for `ODE.isochronousScale`. -/
theorem isochronousScale_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α p : ℂ) (x : ℂ → E) :
    isochronousScale α p x =
      fun t : ℝ ↦ Complex.exp (α * (t : ℂ) / (p - 1)) • x (expTimeMap α t) := rfl

/-- Pointwise defining formula for `ODE.isochronousScale`. -/
@[simp]
theorem isochronousScale_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α p : ℂ) (x : ℂ → E) (t : ℝ) :
    isochronousScale α p x t = Complex.exp (α * (t : ℂ) / (p - 1)) • x (expTimeMap α t) := rfl

/-- At `t = 0`, `ODE.isochronousScale` reduces to `x 0`. -/
theorem isochronousScale_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α p : ℂ) (x : ℂ → E) :
    isochronousScale α p x 0 = x 0 := by
  simp [isochronousScale_apply]

/-- Exponential time-amplitude scaling transformation
`w(t) = exp(α t / (m - 1)) • x(expTimeMap α t)` for integer exponent `m`. -/
@[expose] noncomputable def isochronousScaleInt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (α : ℂ) (m : ℤ) (x : ℂ → E) (t : ℝ) : E :=
  Complex.exp (α * (t : ℂ) / ((m : ℂ) - 1)) • x (expTimeMap α t)

/-- Explicit function-level formula for `ODE.isochronousScaleInt`. -/
theorem isochronousScaleInt_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α : ℂ) (m : ℤ) (x : ℂ → E) :
    isochronousScaleInt α m x =
      fun t : ℝ ↦ Complex.exp (α * (t : ℂ) / ((m : ℂ) - 1)) • x (expTimeMap α t) := rfl

/-- Pointwise defining formula for `ODE.isochronousScaleInt`. -/
@[simp]
theorem isochronousScaleInt_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α : ℂ) (m : ℤ) (x : ℂ → E) (t : ℝ) :
    isochronousScaleInt α m x t =
      Complex.exp (α * (t : ℂ) / ((m : ℂ) - 1)) • x (expTimeMap α t) := rfl

/-- At `t = 0`, `ODE.isochronousScaleInt` reduces to `x 0`. -/
theorem isochronousScaleInt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α : ℂ) (m : ℤ) (x : ℂ → E) :
    isochronousScaleInt α m x 0 = x 0 := by
  simp [isochronousScaleInt_apply]

/-! ### 3. Derivative Identities Along Homogeneous ODE Trajectories -/

/-- Master derivative identity for `ODE.isochronousScale` under exponential scaling compatibility
at `t`. -/
theorem hasDerivAt_isochronousScale_of_exp_hom {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {α p : ℂ} (hα : α ≠ 0) (hp : p ≠ 1) {x : ℂ → E} {f : E → E} {t : ℝ}
    (hx : HasDerivAt x (f (x (expTimeMap α t))) (expTimeMap α t))
    (hf_scale :
      f (Complex.exp (α * (t : ℂ) / (p - 1)) • x (expTimeMap α t)) =
        Complex.exp (p * (α * (t : ℂ) / (p - 1))) • f (x (expTimeMap α t))) :
    HasDerivAt (isochronousScale α p x)
      ((α / (p - 1)) • isochronousScale α p x t + f (isochronousScale α p x t)) t := by
  have hlin : HasDerivAt (fun z : ℂ ↦ α * z / (p - 1)) (α / (p - 1)) (t : ℂ) := by
    simpa using ((hasDerivAt_id (t : ℂ)).const_mul α).div_const (p - 1)
  have hc : HasDerivAt (fun s : ℝ ↦ Complex.exp (α * (s : ℂ) / (p - 1)))
      (Complex.exp (α * (t : ℂ) / (p - 1)) * (α / (p - 1))) t :=
    ((Complex.hasDerivAt_exp (α * (t : ℂ) / (p - 1))).comp (t : ℂ) hlin).comp_ofReal
  have hy : HasDerivAt (x ∘ expTimeMap α)
      (Complex.exp (α * (t : ℂ)) • f (x (expTimeMap α t))) t :=
    HasDerivAt.scomp t hx (hasDerivAt_expTimeMap hα t)
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  have hexp_eq : α * (t : ℂ) / (p - 1) + α * (t : ℂ) = p * (α * (t : ℂ) / (p - 1)) := by
    field_simp
    ring
  have hderiv_eq :
      Complex.exp (α * (t : ℂ) / (p - 1)) •
          (Complex.exp (α * (t : ℂ)) • f (x (expTimeMap α t))) +
        (Complex.exp (α * (t : ℂ) / (p - 1)) * (α / (p - 1))) • x (expTimeMap α t) =
      (α / (p - 1)) • isochronousScale α p x t + f (isochronousScale α p x t) := by
    rw [smul_smul, ← Complex.exp_add, hexp_eq, ← hf_scale, isochronousScale_apply,
      mul_comm (Complex.exp (α * (t : ℂ) / (p - 1))) (α / (p - 1)), smul_smul, add_comm]
  exact (hc.smul hy).congr_deriv hderiv_eq

/-- Branch-cut-free derivative identity for `ODE.isochronousScaleInt` with integer homogeneity
degree `m ≠ 1`. -/
theorem hasDerivAt_isochronousScaleInt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {α : ℂ} (hα : α ≠ 0) {m : ℤ} (hm : m ≠ 1) {x : ℂ → E} {f : E → E} {t : ℝ}
    (hf_hom : ∀ (c : ℂ) (v : E), c ≠ 0 → f (c • v) = c ^ m • f v)
    (hx : HasDerivAt x (f (x (expTimeMap α t))) (expTimeMap α t)) :
    HasDerivAt (isochronousScaleInt α m x)
      ((α / ((m : ℂ) - 1)) • isochronousScaleInt α m x t +
        f (isochronousScaleInt α m x t)) t := by
  have hm' : (m : ℂ) ≠ 1 := by exact_mod_cast hm
  have hf_scale :
      f (Complex.exp (α * (t : ℂ) / ((m : ℂ) - 1)) • x (expTimeMap α t)) =
        Complex.exp ((m : ℂ) * (α * (t : ℂ) / ((m : ℂ) - 1))) • f (x (expTimeMap α t)) := by
    rw [hf_hom _ _ (Complex.exp_ne_zero _), ← Complex.exp_int_mul]
  exact hasDerivAt_isochronousScale_of_exp_hom hα hm' hx hf_scale

private theorem cexp_cpow_of_abs_im_lt_pi {z : ℂ} (hz : |z.im| < Real.pi) (p : ℂ) :
    Complex.exp z ^ p = Complex.exp (p * z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero z),
    Complex.log_exp (abs_lt.mp hz).1 (le_of_lt (abs_lt.mp hz).2), mul_comm]

private theorem cexp_mem_slitPlane_of_abs_im_lt_pi {z : ℂ} (hz : |z.im| < Real.pi) :
    Complex.exp z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : z.im = 0
  · left; rw [Complex.exp_re, him, Real.cos_zero, mul_one]; exact Real.exp_pos z.re
  · right
    rw [Complex.exp_im]
    have hsin : Real.sin z.im ≠ 0 := by
      rcases lt_or_gt_of_ne him with hlt | hgt
      · have hs : 0 < Real.sin (-z.im) :=
          Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hlt) (by linarith [neg_lt_of_abs_lt hz])
        rw [Real.sin_neg] at hs; linarith
      · exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hgt (abs_lt.mp hz).2)
    exact mul_ne_zero (ne_of_gt (Real.exp_pos z.re)) hsin

/-- Derivative identity for `ODE.isochronousScale` under slit-plane `cpow` homogeneity on a cone
`U` whenever `|(α * t / (p - 1)).im| < π`. -/
theorem hasDerivAt_isochronousScale_of_slitPlane {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {α p : ℂ} (hα : α ≠ 0) (hp : p ≠ 1) {U : Set E} {x : ℂ → E} {f : E → E}
    {t : ℝ}
    (hf_hom : ∀ (c : ℂ) (v : E), c ∈ Complex.slitPlane → v ∈ U → f (c • v) = c ^ p • f v)
    (hx_mem : x (expTimeMap α t) ∈ U)
    (ht_im : |(α * (t : ℂ) / (p - 1)).im| < Real.pi)
    (hx : HasDerivAt x (f (x (expTimeMap α t))) (expTimeMap α t)) :
    HasDerivAt (isochronousScale α p x)
      ((α / (p - 1)) • isochronousScale α p x t + f (isochronousScale α p x t)) t := by
  set z : ℂ := α * (t : ℂ) / (p - 1)
  have hf_scale :
      f (Complex.exp z • x (expTimeMap α t)) =
        Complex.exp (p * z) • f (x (expTimeMap α t)) := by
    rw [hf_hom (Complex.exp z) (x (expTimeMap α t))
      (cexp_mem_slitPlane_of_abs_im_lt_pi ht_im) hx_mem, cexp_cpow_of_abs_im_lt_pi ht_im p]
  exact hasDerivAt_isochronousScale_of_exp_hom hα hp hx hf_scale

/-- Rational-exponent slit-plane derivative identity for `ODE.isochronousScale`. -/
theorem hasDerivAt_isochronousScaleRat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {α : ℂ} (hα : α ≠ 0) {p : ℚ} (hp : p ≠ 1) {U : Set E} {x : ℂ → E} {f : E → E} {t : ℝ}
    (hf_hom :
      ∀ (c : ℂ) (v : E), c ∈ Complex.slitPlane → v ∈ U → f (c • v) = c ^ (p : ℂ) • f v)
    (hx_mem : x (expTimeMap α t) ∈ U)
    (ht_im : |(α * (t : ℂ) / ((p : ℂ) - 1)).im| < Real.pi)
    (hx : HasDerivAt x (f (x (expTimeMap α t))) (expTimeMap α t)) :
    HasDerivAt (isochronousScale α (p : ℂ) x)
      ((α / ((p : ℂ) - 1)) • isochronousScale α (p : ℂ) x t +
        f (isochronousScale α (p : ℂ) x t)) t :=
  hasDerivAt_isochronousScale_of_slitPlane hα (by exact_mod_cast hp) hf_hom hx_mem ht_im hx

/-- Derivative identity for `ODE.isochronousScale` under right-half-plane `cpow` homogeneity on
`U` whenever `|(α * t / (p - 1)).im| < π / 2`. -/
theorem hasDerivAt_isochronousScale_of_re_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {α p : ℂ} (hα : α ≠ 0) (hp : p ≠ 1) {U : Set E} {x : ℂ → E} {f : E → E}
    {t : ℝ}
    (hf_hom : ∀ (c : ℂ) (v : E), 0 < c.re → v ∈ U → f (c • v) = c ^ p • f v)
    (hx_mem : x (expTimeMap α t) ∈ U)
    (ht_im : |(α * (t : ℂ) / (p - 1)).im| < Real.pi / 2)
    (hx : HasDerivAt x (f (x (expTimeMap α t))) (expTimeMap α t)) :
    HasDerivAt (isochronousScale α p x)
      ((α / (p - 1)) • isochronousScale α p x t + f (isochronousScale α p x t)) t := by
  set z : ℂ := α * (t : ℂ) / (p - 1)
  have hz_pi : |z.im| < Real.pi := lt_trans ht_im (half_lt_self Real.pi_pos)
  have hre : 0 < (Complex.exp z).re := by
    rw [Complex.exp_re]
    exact mul_pos (Real.exp_pos z.re) (Real.cos_pos_of_mem_Ioo (abs_lt.mp ht_im))
  have hf_scale :
      f (Complex.exp z • x (expTimeMap α t)) =
        Complex.exp (p * z) • f (x (expTimeMap α t)) := by
    rw [hf_hom (Complex.exp z) (x (expTimeMap α t)) hre hx_mem, cexp_cpow_of_abs_im_lt_pi hz_pi p]
  exact hasDerivAt_isochronousScale_of_exp_hom hα hp hx hf_scale

/-! ### 4. Exact Rational-Period Isochrony Theorems -/

private theorem mul_eq_sign_mul_abs (ω : ℝ) :
    ω = ((if 0 ≤ ω then (1 : ℤ) else -1 : ℤ) : ℝ) * |ω| := by
  split_ifs with h
  · rw [Int.cast_one, one_mul, abs_of_nonneg h]
  · push Not at h; rw [Int.cast_neg, Int.cast_one, abs_of_neg h]; ring

private theorem abs_eq_sign_mul (r : ℤ) :
    |(r : ℝ)| = ((if 0 ≤ r then (1 : ℤ) else -1 : ℤ) : ℝ) * (r : ℝ) := by
  split_ifs with h
  · have hr : (0 : ℝ) ≤ (r : ℝ) := by positivity
    rw [Int.cast_one, one_mul, abs_of_nonneg hr]
  · push Not at h
    have hr : (r : ℝ) < 0 := Int.cast_lt_zero.mpr h
    rw [Int.cast_neg, Int.cast_one, abs_of_neg hr]; ring

/-- Fundamental periodicity of `ODE.expTimeMap (Complex.I * ω)` with period `2 * π / |ω|`. -/
theorem expTimeMap_periodic {ω : ℝ} (hω : ω ≠ 0) :
    Function.Periodic (expTimeMap (Complex.I * (ω : ℂ))) (2 * Real.pi / |ω|) := by
  intro t
  simp only [expTimeMap_apply]
  congr 2
  set s : ℤ := if 0 ≤ ω then 1 else -1
  have hs : (ω : ℂ) = (s : ℂ) * Complex.ofReal |ω| := by exact_mod_cast mul_eq_sign_mul_abs ω
  have habs : Complex.ofReal |ω| ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hω)
  have hexp_arg :
      Complex.I * (ω : ℂ) * ((t + 2 * Real.pi / |ω| : ℝ) : ℂ) =
        Complex.I * (ω : ℂ) * (t : ℂ) + (s : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; rw [hs]; field_simp
  rw [hexp_arg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I s, mul_one]

private theorem isochronousScale_periodic_of_rat_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {ω : ℝ} (hω : ω ≠ 0) {p : ℂ} {r q : ℤ} (hr : r ≠ 0) (hq : q ≠ 0)
    (hpq : p - 1 = (r : ℂ) / (q : ℂ)) (x : ℂ → E) :
    0 < |(r : ℝ)| * (2 * Real.pi / |ω|) ∧
      Function.Periodic (expTimeMap (Complex.I * (ω : ℂ)))
        (|(r : ℝ)| * (2 * Real.pi / |ω|)) ∧
      Function.Periodic
        (fun t : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ) / (p - 1)))
        (|(r : ℝ)| * (2 * Real.pi / |ω|)) ∧
      Function.Periodic (isochronousScale (Complex.I * (ω : ℂ)) p x)
        (|(r : ℝ)| * (2 * Real.pi / |ω|)) := by
  have hr_pos : 0 < |(r : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hr)
  have hω_pos : 0 < |ω| := abs_pos.mpr hω
  have hT_pos : 0 < |(r : ℝ)| * (2 * Real.pi / |ω|) := by positivity
  have hnat : |(r : ℝ)| = (r.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hτ : Function.Periodic (expTimeMap (Complex.I * (ω : ℂ)))
      (|(r : ℝ)| * (2 * Real.pi / |ω|)) := by
    rw [hnat]; exact (expTimeMap_periodic hω).nat_mul r.natAbs
  have hcexp : Function.Periodic
      (fun t : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ) / (p - 1)))
      (|(r : ℝ)| * (2 * Real.pi / |ω|)) := by
    intro t; dsimp only
    set sω : ℤ := if 0 ≤ ω then 1 else -1
    set sr : ℤ := if 0 ≤ r then 1 else -1
    have hsω : (ω : ℂ) = (sω : ℂ) * Complex.ofReal |ω| := by
      exact_mod_cast mul_eq_sign_mul_abs ω
    have hsr : Complex.ofReal |(r : ℝ)| = (sr : ℂ) * (r : ℂ) := by
      exact_mod_cast abs_eq_sign_mul r
    have habs : Complex.ofReal |ω| ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hω)
    have hr' : (r : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hr
    have hq' : (q : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hq
    have hexp_arg :
        Complex.I * (ω : ℂ) * ((t + |(r : ℝ)| * (2 * Real.pi / |ω|) : ℝ) : ℂ) / (p - 1) =
          Complex.I * (ω : ℂ) * (t : ℂ) / (p - 1) +
            ((sω * sr * q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; rw [hpq, hsω, hsr]; field_simp
    rw [hexp_arg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (sω * sr * q), mul_one]
  refine ⟨hT_pos, hτ, hcexp, fun t ↦ ?_⟩
  have hcexp_t := hcexp t; dsimp only at hcexp_t
  simp only [isochronousScale_apply]; rw [hτ t, hcexp_t]

/-- Exact rational-period isochrony theorem for `ODE.isochronousScale` with rational exponent
`p : ℚ` (`p ≠ 1`), using canonical period `|(p - 1).num| * (2 * π / |ω|)`. -/
theorem isochronousScale_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ω : ℝ} (hω : ω ≠ 0) {p : ℚ} (hp : p ≠ 1) (x : ℂ → E) :
    0 < |((p - 1).num : ℝ)| * (2 * Real.pi / |ω|) ∧
      Function.Periodic (expTimeMap (Complex.I * (ω : ℂ)))
        (|((p - 1).num : ℝ)| * (2 * Real.pi / |ω|)) ∧
      Function.Periodic
        (fun t : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ) / ((p : ℂ) - 1)))
        (|((p - 1).num : ℝ)| * (2 * Real.pi / |ω|)) ∧
      Function.Periodic (isochronousScale (Complex.I * (ω : ℂ)) (p : ℂ) x)
        (|((p - 1).num : ℝ)| * (2 * Real.pi / |ω|)) := by
  have hr : (p - 1).num ≠ 0 := Rat.num_ne_zero.mpr (sub_ne_zero.mpr hp)
  have hq : ((p - 1).den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (p - 1).pos.ne'
  have hpq : (p : ℂ) - 1 = ((p - 1).num : ℂ) / (((p - 1).den : ℤ) : ℂ) := by
    have hrat : ((p - 1).num : ℚ) / ((p - 1).den : ℚ) = p - 1 := Rat.num_div_den (p - 1)
    exact_mod_cast hrat.symm
  exact isochronousScale_periodic_of_rat_eq hω hr hq hpq x

/-- Exact integer-exponent isochrony theorem for `ODE.isochronousScaleInt` with period
`|m - 1| * (2 * π / |ω|)`. -/
theorem isochronousScaleInt_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ω : ℝ} (hω : ω ≠ 0) {m : ℤ} (hm : m ≠ 1) (x : ℂ → E) :
    0 < |(m - 1 : ℝ)| * (2 * Real.pi / |ω|) ∧
      Function.Periodic (expTimeMap (Complex.I * (ω : ℂ)))
        (|(m - 1 : ℝ)| * (2 * Real.pi / |ω|)) ∧
      Function.Periodic
        (fun t : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ) / ((m : ℂ) - 1)))
        (|(m - 1 : ℝ)| * (2 * Real.pi / |ω|)) ∧
      Function.Periodic (isochronousScaleInt (Complex.I * (ω : ℂ)) m x)
        (|(m - 1 : ℝ)| * (2 * Real.pi / |ω|)) := by
  have hr : m - 1 ≠ 0 := sub_ne_zero.mpr hm
  have hpq : (m : ℂ) - 1 = ((m - 1 : ℤ) : ℂ) / ((1 : ℤ) : ℂ) := by push_cast; rw [div_one]
  have hcast : |((m - 1 : ℤ) : ℝ)| = |(m : ℝ) - 1| := by push_cast; rfl
  simpa [isochronousScaleInt_def, hcast] using
    isochronousScale_periodic_of_rat_eq hω hr one_ne_zero hpq x

/-! ### 5. Active Non-Degenerate Witness -/

/-- Non-degenerate Riccati trajectory `x(τ) = (1 + (i ω / 4) τ)⁻¹` for degree `m = 2`. -/
@[expose] noncomputable def riccatiBaseTrajectory (ω : ℝ) (τ : ℂ) : ℂ :=
  (1 + (1 / 4 : ℂ) * Complex.I * (ω : ℂ) * τ)⁻¹

private theorem riccatiBase_denom_re_pos (ω : ℝ) (t : ℝ) :
    0 < (1 + (1 / 4 : ℂ) * Complex.I * (ω : ℂ) * expTimeMap (Complex.I * (ω : ℂ)) t).re := by
  rw [expTimeMap_apply]
  have h1 :
      1 + (1 / 4 : ℂ) * Complex.I * (ω : ℂ) *
          ((Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) - 1) / (Complex.I * (ω : ℂ))) =
        ((3 / 4 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
    by_cases hω : ω = 0
    · simp [hω]; norm_num
    · have hω' : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
      push_cast; field_simp; ring
  rw [h1]
  have hexp :
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) =
        Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring_nf
  rw [hexp, Complex.exp_ofReal_mul_I]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero]
  linarith [Real.neg_one_le_cos (ω * t)]

/-- Active non-degenerate witness for `ODE.hasDerivAt_isochronousScaleInt` and
`ODE.isochronousScaleInt_periodic` at `m = 2`. -/
theorem isochronousScaleInt_riccati_witness {ω : ℝ} (hω : ω ≠ 0) :
    let f : ℂ → ℂ := fun v ↦ -(1 / 4 : ℂ) * Complex.I * (ω : ℂ) * v ^ 2
    let w : ℝ → ℂ := isochronousScaleInt (Complex.I * (ω : ℂ)) 2 (riccatiBaseTrajectory ω)
    w 0 = 1 ∧
      (∀ t : ℝ, HasDerivAt w ((Complex.I * (ω : ℂ)) • w t + f (w t)) t) ∧
      Function.Periodic w (2 * Real.pi / |ω|) := by
  intro f w
  refine ⟨by simp [w, riccatiBaseTrajectory], fun t ↦ ?_, ?_⟩
  · have hIω : Complex.I * (ω : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
    have hre := riccatiBase_denom_re_pos ω t
    have hne : 1 + (1 / 4 : ℂ) * Complex.I * (ω : ℂ) *
        expTimeMap (Complex.I * (ω : ℂ)) t ≠ 0 := by
      intro h0; rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
    have hx : HasDerivAt (riccatiBaseTrajectory ω)
        (f (riccatiBaseTrajectory ω (expTimeMap (Complex.I * (ω : ℂ)) t)))
        (expTimeMap (Complex.I * (ω : ℂ)) t) := by
      have hlin : HasDerivAt (fun τ : ℂ ↦ 1 + (1 / 4 : ℂ) * Complex.I * (ω : ℂ) * τ)
          ((1 / 4 : ℂ) * Complex.I * (ω : ℂ)) (expTimeMap (Complex.I * (ω : ℂ)) t) := by
        simpa using ((hasDerivAt_id (expTimeMap (Complex.I * (ω : ℂ)) t)).const_mul
          ((1 / 4 : ℂ) * Complex.I * (ω : ℂ))).const_add 1
      have hval :
          -((1 / 4 : ℂ) * Complex.I * (ω : ℂ)) /
              (1 + (1 / 4 : ℂ) * Complex.I * (ω : ℂ) *
                expTimeMap (Complex.I * (ω : ℂ)) t) ^ 2 =
            f (riccatiBaseTrajectory ω (expTimeMap (Complex.I * (ω : ℂ)) t)) := by
        dsimp only [f, riccatiBaseTrajectory]; rw [inv_pow]; ring
      exact (hlin.inv hne).congr_deriv hval
    have hf_hom : ∀ (c v : ℂ), c ≠ 0 → f (c • v) = c ^ (2 : ℤ) • f v := by
      intro c v _; simp only [f, smul_eq_mul, zpow_two]; ring
    have hd := hasDerivAt_isochronousScaleInt hIω (by decide : (2 : ℤ) ≠ 1) hf_hom hx
    have hcoeff : Complex.I * (ω : ℂ) / (((2 : ℤ) : ℂ) - 1) = Complex.I * (ω : ℂ) := by norm_num
    rwa [hcoeff] at hd
  · have hp := (isochronousScaleInt_periodic hω (by decide : (2 : ℤ) ≠ 1)
      (riccatiBaseTrajectory ω)).2.2.2
    have hper : |(((2 : ℤ) : ℝ) - 1)| * (2 * Real.pi / |ω|) = 2 * Real.pi / |ω| := by norm_num
    rwa [hper] at hp

end ODE

end

end
