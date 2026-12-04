/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.Floquet

import PaperLib.Analysis.ODE.DirichletBVP
import PaperLib.Analysis.ODE.Sturm
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Damped Hill Non-Resonance, Zhukovskii's Criterion, and Periodic Sobolev Bounds

Oscillation, Floquet stability, and periodic non-resonance theory of the scalar damped Hill
equation `y''(t) + b(t) y'(t) + a(t) y(t) = 0` and its Liouville-conjugated canonical Hill
equation `z''(t) + Q(t) z(t) = 0` under standard Lean axioms (`propext`, `Classical.choice`, and
`Quot.sound`):

1. **Liouville conjugation & companion bridge**: `PaperLib.ODE.IsDampedHillSol`,
   `PaperLib.ODE.IsCanonicalHillSol`, `PaperLib.ODE.hillStateVec`,
   `PaperLib.ODE.liouvilleMultiplier`, `PaperLib.ODE.liouvilleHillTransform`,
   `PaperLib.ODE.canonicalHillPotential`,
   `PaperLib.ODE.deriv_deriv_liouvilleHillTransform_add_canonicalHillPotential`,
   `PaperLib.ODE.isDampedHillSol_iff_isCanonicalHillSol_liouvilleHillTransform`, and
   `PaperLib.ODE.liouvilleMultiplier_add_period`.
2. **Periodic zero-mean Sobolev bound**:
   `PaperLib.ODE.sq_sub_mean_le_div_twelve_mul_integral_deriv_sq`.
3. **Zhukovskii's elliptic stability criterion**:
   `PaperLib.ODE.not_exists_zeros_of_isCanonicalHillSol_lt_pi_div_sq`,
   `PaperLib.ODE.abs_hillDiscriminant_lt_two_of_pinching`,
   `PaperLib.ODE.exists_pos_forall_abs_le_of_canonicalHill_pinching`, and
   `PaperLib.ODE.exists_bound_of_canonicalHill_pinching`.
4. **Damped Hill non-resonance criteria**: `PaperLib.ODE.not_exists_periodic_isDampedHillSol`,
   `PaperLib.ODE.not_exists_periodic_isDampedHillSol_of_pos_a_lt_four_pi_div_sq`, and
   `PaperLib.ODE.not_exists_periodic_isDampedHillSol_of_energy_bounds`.

## Main declarations

* `PaperLib.ODE.IsDampedHillSol`, `PaperLib.ODE.isDampedHillSol_def`,
  `PaperLib.ODE.isDampedHillSol_iff`, `PaperLib.ODE.IsDampedHillSol.neg`,
  `PaperLib.ODE.IsCanonicalHillSol`, `PaperLib.ODE.isCanonicalHillSol_def`,
  `PaperLib.ODE.isCanonicalHillSol_iff`, `PaperLib.ODE.IsCanonicalHillSol.deriv_deriv_eq`,
  `PaperLib.ODE.IsCanonicalHillSol.contDiff_infty`, `PaperLib.ODE.hillStateVec`,
  `PaperLib.ODE.hillStateVec_def`, `PaperLib.ODE.hillStateVec_zero_idx`,
  `PaperLib.ODE.hillStateVec_one_idx`, `PaperLib.ODE.IsCanonicalHillSol.hasDerivAt_hillStateVec`,
  `PaperLib.ODE.isCanonicalHillSol_of_hasDerivAt_hillCompanionMatrix`,
  `PaperLib.ODE.isCanonicalHillSol_iff_hasDerivAt_hillStateVec`,
  `PaperLib.ODE.IsCanonicalHillSol.eq_zero_of_eq_zero`.
* `PaperLib.ODE.liouvilleMultiplier`, `PaperLib.ODE.liouvilleMultiplier_def`,
  `PaperLib.ODE.liouvilleMultiplier_apply`, `PaperLib.ODE.liouvilleMultiplier_zero`,
  `PaperLib.ODE.liouvilleMultiplier_pos`, `PaperLib.ODE.liouvilleMultiplier_ne_zero`,
  `PaperLib.ODE.hasDerivAt_liouvilleMultiplier`,
  `PaperLib.ODE.contDiff_one_liouvilleMultiplier`,
  `PaperLib.ODE.contDiff_two_liouvilleMultiplier`,
  `PaperLib.ODE.contDiff_infty_liouvilleMultiplier`,
  `PaperLib.ODE.liouvilleMultiplier_add_period`.
* `PaperLib.ODE.liouvilleHillTransform`, `PaperLib.ODE.liouvilleHillTransform_def`,
  `PaperLib.ODE.liouvilleHillTransform_apply`, `PaperLib.ODE.liouvilleHillTransform_zero_right`,
  `PaperLib.ODE.liouvilleHillTransform_apply_zero`,
  `PaperLib.ODE.liouvilleHillTransform_eq_zero_iff`,
  `PaperLib.ODE.contDiff_two_liouvilleHillTransform`, `PaperLib.ODE.canonicalHillPotential`,
  `PaperLib.ODE.canonicalHillPotential_def`, `PaperLib.ODE.canonicalHillPotential_apply`,
  `PaperLib.ODE.canonicalHillPotential_zero`, `PaperLib.ODE.continuous_canonicalHillPotential`,
  `PaperLib.ODE.periodic_canonicalHillPotential`,
  `PaperLib.ODE.hasDerivAt_liouvilleHillTransform`,
  `PaperLib.ODE.deriv_deriv_liouvilleHillTransform_add_canonicalHillPotential`,
  `PaperLib.ODE.isDampedHillSol_iff_isCanonicalHillSol_liouvilleHillTransform`,
  `PaperLib.ODE.IsDampedHillSol.eq_zero_of_eq_zero`.
* `PaperLib.ODE.sq_sub_mean_le_div_twelve_mul_integral_deriv_sq`.
* `PaperLib.ODE.not_exists_zeros_of_isCanonicalHillSol_lt_pi_div_sq`,
  `PaperLib.ODE.abs_hillDiscriminant_lt_two_of_pinching`,
  `PaperLib.ODE.exists_pos_forall_abs_le_of_canonicalHill_pinching`,
  `PaperLib.ODE.exists_bound_of_canonicalHill_pinching`.
* `PaperLib.ODE.not_exists_periodic_isDampedHillSol`,
  `PaperLib.ODE.not_exists_periodic_isDampedHillSol_of_pos_a_lt_four_pi_div_sq`,
  `PaperLib.ODE.not_exists_periodic_isDampedHillSol_of_energy_bounds`.

## References

* C. Chicone, *Ordinary Differential Equations with Applications*, Springer, 2006,
  DOI `10.1007/0-387-35794-7`.
* J. Weidmann, *Spectral Theory of Ordinary Differential Operators*, Springer, 1987,
  DOI `10.1007/bfb0077960`.
* K. Schmidt, *Oscillation of the perturbed Hill equation and the lower spectrum of radially
  periodic Schrödinger operators in the plane*, Proc. Amer. Math. Soc. 127 (1999), 2367–2374,
  DOI `10.1090/s0002-9939-99-05069-8`.
-/

public section

open Filter Set intervalIntegral
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

namespace PaperLib.ODE

/-! ### 1. Damped and Canonical Hill Equations, Companion Bridge, and Liouville Transform -/

section HillDefsAndLiouville

/-- Classical `C²` solution predicate for the scalar **damped Hill equation**
`y''(t) + b(t) y'(t) + a(t) y(t) = 0` on `ℝ`. -/
def IsDampedHillSol (a b y : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 y ∧ ∀ t, deriv (deriv y) t + b t * deriv y t + a t * y t = 0

/-- Definitional unfolding of `PaperLib.ODE.IsDampedHillSol`. -/
theorem isDampedHillSol_def (a b y : ℝ → ℝ) :
    IsDampedHillSol a b y =
      (ContDiff ℝ 2 y ∧ ∀ t, deriv (deriv y) t + b t * deriv y t + a t * y t = 0) := by rfl

/-- Characterization of `PaperLib.ODE.IsDampedHillSol`. -/
@[grind =]
theorem isDampedHillSol_iff {a b y : ℝ → ℝ} :
    IsDampedHillSol a b y ↔
      ContDiff ℝ 2 y ∧ ∀ t, deriv (deriv y) t + b t * deriv y t + a t * y t = 0 := by rfl

/-- Negation invariance of `PaperLib.ODE.IsDampedHillSol`. -/
theorem IsDampedHillSol.neg {a b y : ℝ → ℝ} (hy : IsDampedHillSol a b y) :
    IsDampedHillSol a b (-y) := by
  refine ⟨hy.1.neg, fun t ↦ ?_⟩
  have hd1 : deriv (-y) = -deriv y := funext fun _ ↦ deriv.neg
  rw [hd1, deriv.neg]; change -deriv (deriv y) t + b t * -deriv y t + a t * -y t = 0
  linear_combination -(hy.2 t)

private lemma cont_int {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable f MeasureTheory.volume a b := hf.intervalIntegrable a b

private lemma periodic_deriv {f : ℝ → ℝ} {T : ℝ} (hf : Function.Periodic f T) :
    Function.Periodic (deriv f) T := fun t ↦ by
  have hd := congrArg (fun g ↦ deriv g t) (funext hf)
  rwa [deriv_comp_add_const] at hd

/-- Classical `C²` solution predicate for the scalar **canonical Hill equation**
`z''(t) + Q(t) z(t) = 0` on `ℝ`. -/
def IsCanonicalHillSol (Q z : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 z ∧ ∀ t, deriv (deriv z) t + Q t * z t = 0

/-- Definitional unfolding of `PaperLib.ODE.IsCanonicalHillSol`. -/
theorem isCanonicalHillSol_def (Q z : ℝ → ℝ) :
    IsCanonicalHillSol Q z = (ContDiff ℝ 2 z ∧ ∀ t, deriv (deriv z) t + Q t * z t = 0) := by rfl

/-- Characterization of `PaperLib.ODE.IsCanonicalHillSol`. -/
@[grind =]
theorem isCanonicalHillSol_iff {Q z : ℝ → ℝ} :
    IsCanonicalHillSol Q z ↔ ContDiff ℝ 2 z ∧ ∀ t, deriv (deriv z) t + Q t * z t = 0 := by rfl

/-- Pointwise formula `z''(t) = -(Q(t) * z(t))` for a classical canonical Hill solution. -/
theorem IsCanonicalHillSol.deriv_deriv_eq {Q z : ℝ → ℝ} (hz : IsCanonicalHillSol Q z) (t : ℝ) :
    deriv (deriv z) t = -(Q t * z t) :=
  eq_neg_of_add_eq_zero_left (hz.2 t)

private lemma contDiff_two_hasDerivAt {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (t : ℝ) :
    HasDerivAt u (deriv u t) t := (hu.differentiable (by decide) t).hasDerivAt

private lemma contDiff_two_deriv_hasDerivAt {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (t : ℝ) :
    HasDerivAt (deriv u) (deriv (deriv u) t) t := by
  have h2 : ContDiff ℝ ((1 : ℕ) + 1) u := hu
  exact ((contDiff_succ_iff_deriv.1 h2).2.2.differentiable one_ne_zero t).hasDerivAt

private lemma isSturmLiouvilleSolOn_of_isCanonicalHillSol {Q z : ℝ → ℝ}
    (hz : IsCanonicalHillSol Q z) (S : Set ℝ) :
    _root_.ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) Q z (deriv z) S :=
  _root_.ODE.isSturmLiouvilleSolOn_iff.2 fun t _ ↦
    ⟨zero_lt_one, by simpa only [div_one] using (contDiff_two_hasDerivAt hz.1 t).hasDerivWithinAt,
      by simpa only [hz.deriv_deriv_eq t] using
        (contDiff_two_deriv_hasDerivAt hz.1 t).hasDerivWithinAt⟩

/-- Smoothness bootstrap: if `Q` is `C^∞`, every `C²` solution of `z'' + Q z = 0` is `C^∞`. -/
theorem IsCanonicalHillSol.contDiff_infty {Q z : ℝ → ℝ} (hQ : ContDiff ℝ ∞ Q)
    (hz : IsCanonicalHillSol Q z) : ContDiff ℝ ∞ z := by
  have hdiff_z : Differentiable ℝ z := hz.1.differentiable (by decide)
  have hdiff_dz : Differentiable ℝ (deriv z) :=
    (contDiff_succ_iff_deriv (n := 1) |>.1 hz.1).2.2.differentiable one_ne_zero
  have hddz : deriv (deriv z) = fun t ↦ -(Q t * z t) := funext hz.deriv_deriv_eq
  have hboot : ∀ n : ℕ, ContDiff ℝ (n + 2 : ℕ) z := fun n ↦ by
    induction n with
    | zero => exact hz.1
    | succ k ih =>
      have hdd_k : ContDiff ℝ (k + 1 : ℕ) (deriv (deriv z)) := by
        rw [hddz]; exact ((hQ.of_le (by simp)).mul (ih.of_le (by norm_cast; omega))).neg
      exact contDiff_succ_iff_deriv.2 ⟨hdiff_z, by simp,
        contDiff_succ_iff_deriv.2 ⟨hdiff_dz, by simp, hdd_k⟩⟩
  exact _root_.contDiff_infty.2 fun n ↦ (hboot n).of_le (by norm_cast; omega)

/-- Planar phase-space state vector `(z(t), z'(t)) : Fin 2 → ℝ` associated with `z : ℝ → ℝ`. -/
noncomputable def hillStateVec (z : ℝ → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then z t else deriv z t

/-- Definitional unfolding of `PaperLib.ODE.hillStateVec`. -/
theorem hillStateVec_def (z : ℝ → ℝ) (t : ℝ) :
    hillStateVec z t = fun i ↦ if i = 0 then z t else deriv z t := by rfl

@[simp, grind =]
theorem hillStateVec_zero_idx (z : ℝ → ℝ) (t : ℝ) : hillStateVec z t 0 = z t := by rfl

@[simp, grind =]
theorem hillStateVec_one_idx (z : ℝ → ℝ) (t : ℝ) : hillStateVec z t 1 = deriv z t := by rfl

/-- If `z` solves `z'' + Q z = 0`, then `hillStateVec z` solves
`x'(t) = Matrix.hillCompanionMatrix Q t *ᵥ x(t)` on `ℝ`. -/
theorem IsCanonicalHillSol.hasDerivAt_hillStateVec {Q z : ℝ → ℝ} (hz : IsCanonicalHillSol Q z)
    (t : ℝ) :
    HasDerivAt (hillStateVec z) (Matrix.hillCompanionMatrix Q t *ᵥ hillStateVec z t) t := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · simpa [hillStateVec_def, Matrix.mulVec, Fin.sum_univ_two] using contDiff_two_hasDerivAt hz.1 t
  · simpa [hillStateVec_def, Matrix.mulVec, Fin.sum_univ_two, hz.deriv_deriv_eq t, neg_mul] using
      contDiff_two_deriv_hasDerivAt hz.1 t

/-- For continuous `Q`, the first component `t ↦ x t 0` of any trajectory solving
`x'(t) = Matrix.hillCompanionMatrix Q t *ᵥ x(t)` solves `z'' + Q z = 0` with `z'(t) = x t 1`. -/
theorem isCanonicalHillSol_of_hasDerivAt_hillCompanionMatrix {Q : ℝ → ℝ} (hQ : Continuous Q)
    {x : ℝ → Fin 2 → ℝ} (hx : ∀ t, HasDerivAt x (Matrix.hillCompanionMatrix Q t *ᵥ x t) t) :
    IsCanonicalHillSol Q (fun t ↦ x t 0) ∧ ∀ t, deriv (fun s ↦ x s 0) t = x t 1 := by
  have hx0 : ∀ t, HasDerivAt (fun s ↦ x s 0) (x t 1) t := fun t ↦ by
    simpa [Matrix.mulVec, Fin.sum_univ_two] using (hasDerivAt_pi.1 (hx t)) 0
  have hx1 : ∀ t, HasDerivAt (fun s ↦ x s 1) (-(Q t * x t 0)) t := fun t ↦ by
    simpa [Matrix.mulVec, Fin.sum_univ_two, neg_mul] using (hasDerivAt_pi.1 (hx t)) 1
  have hderiv_eq : deriv (fun s ↦ x s 0) = fun t ↦ x t 1 := funext fun t ↦ (hx0 t).deriv
  have hd1 : ContDiff ℝ 1 (deriv (fun s ↦ x s 0)) := by
    rw [hderiv_eq]; refine contDiff_one_iff_deriv.2 ⟨fun t ↦ (hx1 t).differentiableAt, ?_⟩
    rw [funext fun t ↦ (hx1 t).deriv]
    exact (hQ.mul (continuous_iff_continuousAt.2 fun t ↦ (hx0 t).continuousAt)).neg
  refine ⟨⟨contDiff_succ_iff_deriv (n := 1) |>.2
    ⟨fun t ↦ (hx0 t).differentiableAt, by simp, hd1⟩, fun t ↦ ?_⟩, fun t ↦ (hx0 t).deriv⟩
  have hdd : deriv (deriv (fun s ↦ x s 0)) t = -(Q t * x t 0) := by rw [hderiv_eq, (hx1 t).deriv]
  linarith

/-- Equivalence between `PaperLib.ODE.IsCanonicalHillSol Q z` and planar companion-matrix
trajectories. -/
theorem isCanonicalHillSol_iff_hasDerivAt_hillStateVec {Q z : ℝ → ℝ} (hQ : Continuous Q) :
    IsCanonicalHillSol Q z ↔
      ∀ t, HasDerivAt (hillStateVec z) (Matrix.hillCompanionMatrix Q t *ᵥ hillStateVec z t) t :=
  ⟨fun hz ↦ hz.hasDerivAt_hillStateVec,
    fun hx ↦ (isCanonicalHillSol_of_hasDerivAt_hillCompanionMatrix hQ hx).1⟩

/-- Global Cauchy uniqueness for the zero canonical Hill solution when `Q` is continuous. -/
theorem IsCanonicalHillSol.eq_zero_of_eq_zero {Q z : ℝ → ℝ} (hQ : Continuous Q)
    (hz : IsCanonicalHillSol Q z) {t₀ : ℝ} (hz₀ : z t₀ = 0) (hdz₀ : deriv z t₀ = 0) : z = 0 := by
  ext t
  exact (_root_.ODE.eq_zero_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const hQ.continuousOn
    (isSturmLiouvilleSolOn_of_isCanonicalHillSol hz (Icc (min t₀ t) (max t₀ t)))
    ⟨min_le_left t₀ t, le_max_left t₀ t⟩ hz₀ hdz₀ t
    ⟨min_le_right t₀ t, le_max_right t₀ t⟩).left

/-- The **Liouville multiplier** `w(t) = exp((1 / 2) * ∫ s in 0..t, b s)`. -/
noncomputable def liouvilleMultiplier (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp ((1 / 2) * ∫ s in 0..t, b s)

/-- Function-level unfolding of `PaperLib.ODE.liouvilleMultiplier`. -/
theorem liouvilleMultiplier_def (b : ℝ → ℝ) :
    liouvilleMultiplier b = fun t ↦ Real.exp ((1 / 2) * ∫ s in 0..t, b s) := by rfl

@[grind =]
theorem liouvilleMultiplier_apply (b : ℝ → ℝ) (t : ℝ) :
    liouvilleMultiplier b t = Real.exp ((1 / 2) * ∫ s in 0..t, b s) := by rfl

@[simp, grind =]
theorem liouvilleMultiplier_zero (b : ℝ → ℝ) : liouvilleMultiplier b 0 = 1 := by
  simp [liouvilleMultiplier_def]

/-- Strict positivity of `PaperLib.ODE.liouvilleMultiplier` everywhere on `ℝ`. -/
theorem liouvilleMultiplier_pos (b : ℝ → ℝ) (t : ℝ) : 0 < liouvilleMultiplier b t :=
  Real.exp_pos _

/-- Nonvanishing of `PaperLib.ODE.liouvilleMultiplier` everywhere on `ℝ`. -/
theorem liouvilleMultiplier_ne_zero (b : ℝ → ℝ) (t : ℝ) :
    liouvilleMultiplier b t ≠ 0 := (liouvilleMultiplier_pos b t).ne'

/-- Pointwise derivative `w'(t) = (1 / 2) * b t * w(t)` for continuous `b`. -/
theorem hasDerivAt_liouvilleMultiplier {b : ℝ → ℝ} (hb : Continuous b) (t : ℝ) :
    HasDerivAt (liouvilleMultiplier b) ((1 / 2) * b t * liouvilleMultiplier b t) t := by
  have hint : HasDerivAt (fun τ ↦ ∫ s in 0..τ, b s) (b t) t :=
    (hb.integral_hasStrictDerivAt 0 t).hasDerivAt
  refine (Real.hasDerivAt_exp _).comp t (hint.const_mul (1 / 2)) |>.congr_deriv ?_
  rw [liouvilleMultiplier_apply]; ring

/-- `C¹` regularity of `PaperLib.ODE.liouvilleMultiplier` when `b` is continuous. -/
theorem contDiff_one_liouvilleMultiplier {b : ℝ → ℝ} (hb : Continuous b) :
    ContDiff ℝ 1 (liouvilleMultiplier b) := by
  refine contDiff_one_iff_deriv.2
    ⟨fun t ↦ (hasDerivAt_liouvilleMultiplier hb t).differentiableAt, ?_⟩
  rw [funext fun t ↦ (hasDerivAt_liouvilleMultiplier hb t).deriv]
  exact (continuous_const.mul hb).mul
    (continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_liouvilleMultiplier hb t).continuousAt)

/-- `C²` regularity of `PaperLib.ODE.liouvilleMultiplier` when `b` is `C¹`. -/
theorem contDiff_two_liouvilleMultiplier {b : ℝ → ℝ} (hb : ContDiff ℝ 1 b) :
    ContDiff ℝ 2 (liouvilleMultiplier b) := by
  refine contDiff_succ_iff_deriv (n := 1) |>.2
    ⟨fun t ↦ (hasDerivAt_liouvilleMultiplier hb.continuous t).differentiableAt, by simp, ?_⟩
  rw [funext fun t ↦ (hasDerivAt_liouvilleMultiplier hb.continuous t).deriv]
  exact (contDiff_const.mul hb).mul (contDiff_one_liouvilleMultiplier hb.continuous)

/-- `C^∞` regularity of `PaperLib.ODE.liouvilleMultiplier` when `b` is `C^∞`. -/
theorem contDiff_infty_liouvilleMultiplier {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (liouvilleMultiplier b) := by
  have hw_diff : Differentiable ℝ (liouvilleMultiplier b) :=
    fun t ↦ (hasDerivAt_liouvilleMultiplier hb.continuous t).differentiableAt
  have hdw := funext fun t ↦ (hasDerivAt_liouvilleMultiplier hb.continuous t).deriv
  refine contDiff_infty.2 fun n ↦ ?_
  induction n with
  | zero => exact contDiff_zero.2 hw_diff.continuous
  | succ k ih =>
    refine contDiff_succ_iff_deriv (n := (k : ℕ)) |>.2 ⟨hw_diff, by simp, ?_⟩
    rw [hdw]; exact (contDiff_const.mul (hb.of_le (by simp))).mul ih

/-- **Floquet-multiplier period shift identity for `PaperLib.ODE.liouvilleMultiplier`.** -/
theorem liouvilleMultiplier_add_period {T : ℝ} {b : ℝ → ℝ} (hb_per : Function.Periodic b T)
    (hb_cont : Continuous b) (t : ℝ) :
    liouvilleMultiplier b (t + T) =
      Real.exp ((1 / 2) * ∫ s in 0..T, b s) * liouvilleMultiplier b t := by
  have hsplit := hb_per.intervalIntegral_add_eq_add 0 t fun t₁ t₂ ↦ hb_cont.intervalIntegrable t₁ t₂
  rw [zero_add] at hsplit
  rw [liouvilleMultiplier_apply, liouvilleMultiplier_apply, hsplit, mul_add, Real.exp_add, mul_comm]

/-- The **Liouville transformation** `z(t) = y(t) * liouvilleMultiplier b t`. -/
noncomputable def liouvilleHillTransform (b y : ℝ → ℝ) (t : ℝ) : ℝ :=
  y t * liouvilleMultiplier b t

/-- Function-level unfolding of `PaperLib.ODE.liouvilleHillTransform`. -/
theorem liouvilleHillTransform_def (b y : ℝ → ℝ) :
    liouvilleHillTransform b y = fun t ↦ y t * liouvilleMultiplier b t := by rfl

@[grind =]
theorem liouvilleHillTransform_apply (b y : ℝ → ℝ) (t : ℝ) :
    liouvilleHillTransform b y t = y t * liouvilleMultiplier b t := by rfl

@[simp, grind =]
theorem liouvilleHillTransform_zero_right (b : ℝ → ℝ) (t : ℝ) :
    liouvilleHillTransform b 0 t = 0 := by simp [liouvilleHillTransform_def]

@[simp, grind =]
theorem liouvilleHillTransform_apply_zero (b y : ℝ → ℝ) :
    liouvilleHillTransform b y 0 = y 0 := by simp [liouvilleHillTransform_def]

@[simp]
theorem liouvilleHillTransform_eq_zero_iff {b y : ℝ → ℝ} {t : ℝ} :
    liouvilleHillTransform b y t = 0 ↔ y t = 0 :=
  mul_eq_zero_iff_right (liouvilleMultiplier_ne_zero b t)

/-- `C²` regularity of `PaperLib.ODE.liouvilleHillTransform b y` when `b` is `C¹` and `y` is
`C²`. -/
theorem contDiff_two_liouvilleHillTransform {b y : ℝ → ℝ} (hb : ContDiff ℝ 1 b)
    (hy : ContDiff ℝ 2 y) : ContDiff ℝ 2 (liouvilleHillTransform b y) :=
  hy.mul (contDiff_two_liouvilleMultiplier hb)

/-- The **canonical Hill potential**
`Q(t) = a(t) - (1 / 4) * b(t) ^ 2 - (1 / 2) * deriv b t`. -/
noncomputable def canonicalHillPotential (a b : ℝ → ℝ) (t : ℝ) : ℝ :=
  a t - (1 / 4) * b t ^ 2 - (1 / 2) * deriv b t

/-- Function-level unfolding of `PaperLib.ODE.canonicalHillPotential`. -/
theorem canonicalHillPotential_def (a b : ℝ → ℝ) :
    canonicalHillPotential a b =
      fun t ↦ a t - (1 / 4) * b t ^ 2 - (1 / 2) * deriv b t := by rfl

@[grind =]
theorem canonicalHillPotential_apply (a b : ℝ → ℝ) (t : ℝ) :
    canonicalHillPotential a b t =
      a t - (1 / 4) * b t ^ 2 - (1 / 2) * deriv b t := by rfl

@[simp, grind =]
theorem canonicalHillPotential_zero (a : ℝ → ℝ) (t : ℝ) :
    canonicalHillPotential a 0 t = a t := by simp [canonicalHillPotential_def]

/-- Continuity of `PaperLib.ODE.canonicalHillPotential a b` when `a` is continuous and `b` is
`C¹`. -/
theorem continuous_canonicalHillPotential {a b : ℝ → ℝ} (ha : Continuous a)
    (hb : ContDiff ℝ 1 b) : Continuous (canonicalHillPotential a b) :=
  (ha.sub (continuous_const.mul (hb.continuous.pow 2))).sub
    (continuous_const.mul (hb.continuous_deriv le_rfl))

/-- Periodicity of `PaperLib.ODE.canonicalHillPotential a b` when `a` and `b` are
`T`-periodic. -/
theorem periodic_canonicalHillPotential {T : ℝ} {a b : ℝ → ℝ} (ha : Function.Periodic a T)
    (hb : Function.Periodic b T) : Function.Periodic (canonicalHillPotential a b) T :=
  fun t ↦ by simp [canonicalHillPotential_def, ha t, hb t, periodic_deriv hb t]

/-- First-derivative identity for `PaperLib.ODE.liouvilleHillTransform`. -/
theorem hasDerivAt_liouvilleHillTransform {t : ℝ} {b y : ℝ → ℝ} (hb : Continuous b)
    (hy : DifferentiableAt ℝ y t) :
    HasDerivAt (liouvilleHillTransform b y)
      ((deriv y t + (1 / 2) * b t * y t) * liouvilleMultiplier b t) t :=
  (hy.hasDerivAt.mul (hasDerivAt_liouvilleMultiplier hb t)).congr_deriv (by ring)

/-- **Exact second-order Liouville conjugation identity.** For `b ∈ C¹(ℝ, ℝ)` and `y ∈ C²(ℝ, ℝ)`,
`z''(t) + Q(t) z(t) = (y''(t) + b(t) y'(t) + a(t) y(t)) * liouvilleMultiplier b t`. -/
theorem deriv_deriv_liouvilleHillTransform_add_canonicalHillPotential (a : ℝ → ℝ)
    {b y : ℝ → ℝ} (hb : ContDiff ℝ 1 b) (hy : ContDiff ℝ 2 y) (t : ℝ) :
    deriv (deriv (liouvilleHillTransform b y)) t +
        canonicalHillPotential a b t * liouvilleHillTransform b y t =
      (deriv (deriv y) t + b t * deriv y t + a t * y t) * liouvilleMultiplier b t := by
  have hdz_eq : deriv (liouvilleHillTransform b y) =
      fun s ↦ (deriv y s + (1 / 2) * b s * y s) * liouvilleMultiplier b s :=
    funext fun s ↦ (hasDerivAt_liouvilleHillTransform hb.continuous
      (hy.differentiable (by decide) s)).deriv
  have hb1 : HasDerivAt b (deriv b t) t := (hb.differentiable one_ne_zero t).hasDerivAt
  have hinner : HasDerivAt (fun s ↦ deriv y s + (1 / 2) * b s * y s)
      (deriv (deriv y) t + ((1 / 2) * deriv b t * y t + (1 / 2) * b t * deriv y t)) t :=
    (contDiff_two_deriv_hasDerivAt hy t).add
      ((hb1.const_mul (1 / 2)).mul (contDiff_two_hasDerivAt hy t))
  have hddz : deriv (deriv (liouvilleHillTransform b y)) t =
      (deriv (deriv y) t + ((1 / 2) * deriv b t * y t + (1 / 2) * b t * deriv y t)) *
        liouvilleMultiplier b t +
      (deriv y t + (1 / 2) * b t * y t) * ((1 / 2) * b t * liouvilleMultiplier b t) := by
    rw [hdz_eq]; exact (hinner.mul (hasDerivAt_liouvilleMultiplier hb.continuous t)).deriv
  rw [hddz, canonicalHillPotential_apply, liouvilleHillTransform_apply]; ring

/-- **Liouville equivalence between the damped and canonical Hill equations.** -/
theorem isDampedHillSol_iff_isCanonicalHillSol_liouvilleHillTransform {a b y : ℝ → ℝ}
    (hb : ContDiff ℝ 1 b) :
    IsDampedHillSol a b y ↔
      IsCanonicalHillSol (canonicalHillPotential a b) (liouvilleHillTransform b y) := by
  constructor
  · rintro ⟨hy, hode⟩
    refine ⟨contDiff_two_liouvilleHillTransform hb hy, fun t ↦ ?_⟩
    rw [deriv_deriv_liouvilleHillTransform_add_canonicalHillPotential a hb hy t, hode t, zero_mul]
  · rintro ⟨hz, hode⟩
    have hy_eq : y = fun t ↦ liouvilleHillTransform b y t * (liouvilleMultiplier b t)⁻¹ :=
      funext fun t ↦ by
        rw [liouvilleHillTransform_apply, mul_inv_cancel_right₀ (liouvilleMultiplier_ne_zero b t)]
    have hy : ContDiff ℝ 2 y := hy_eq ▸
      hz.mul ((contDiff_two_liouvilleMultiplier hb).inv (liouvilleMultiplier_ne_zero b))
    refine ⟨hy, fun t ↦ ?_⟩
    have hconj := deriv_deriv_liouvilleHillTransform_add_canonicalHillPotential a hb hy t
    rw [hode t] at hconj
    exact (mul_eq_zero.1 hconj.symm).resolve_right (liouvilleMultiplier_ne_zero b t)

/-- Global Cauchy uniqueness for the zero damped Hill solution when `a` is continuous and `b` is
`C¹`: if `y t₀ = 0` and `deriv y t₀ = 0`, then `y = 0` on `ℝ`. -/
theorem IsDampedHillSol.eq_zero_of_eq_zero {a b y : ℝ → ℝ} (ha : Continuous a)
    (hb : ContDiff ℝ 1 b) (hy : IsDampedHillSol a b y) {t₀ : ℝ} (hy₀ : y t₀ = 0)
    (hdy₀ : deriv y t₀ = 0) : y = 0 := by
  have hz := (isDampedHillSol_iff_isCanonicalHillSol_liouvilleHillTransform hb).1 hy
  have hdz₀ : deriv (liouvilleHillTransform b y) t₀ = 0 := by
    rw [(hasDerivAt_liouvilleHillTransform hb.continuous
      (hy.1.differentiable (by decide) t₀)).deriv, hy₀, hdy₀]; ring
  have hz_zero := hz.eq_zero_of_eq_zero (continuous_canonicalHillPotential ha hb)
    (by simp [liouvilleHillTransform_def, hy₀]) hdz₀
  ext t; exact liouvilleHillTransform_eq_zero_iff.1 (congrFun hz_zero t)

end HillDefsAndLiouville

/-! ### 2. Sharp Periodic Zero-Mean Sobolev Inequality -/

section PeriodicSobolev

private lemma sq_intervalIntegral_mul_le {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ s in a..b, f s * g s) ^ 2 ≤ (∫ s in a..b, f s ^ 2) * (∫ s in a..b, g s ^ 2) := by
  set F := ∫ s in a..b, f s ^ 2; set G := ∫ s in a..b, g s ^ 2; set M := ∫ s in a..b, f s * g s
  have hf2 : IntervalIntegrable (fun s ↦ f s ^ 2) MeasureTheory.volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have hg2 : IntervalIntegrable (fun s ↦ g s ^ 2) MeasureTheory.volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  have hfg : IntervalIntegrable (fun s ↦ f s * g s) MeasureTheory.volume a b :=
    (hf.mul hg).intervalIntegrable_of_Icc hab
  have hquad (r : ℝ) : 0 ≤ F - 2 * r * M + r ^ 2 * G := by
    have hnn : 0 ≤ ∫ s in a..b, (f s - r * g s) ^ 2 := integral_nonneg hab fun _ _ ↦ sq_nonneg _
    rw [show (fun s ↦ (f s - r * g s) ^ 2) =
        fun s ↦ (f s ^ 2 - (2 * r) * (f s * g s)) + r ^ 2 * g s ^ 2 from funext fun _ ↦ by ring,
      integral_add (hf2.sub (hfg.const_mul _)) (hg2.const_mul _),
      integral_sub hf2 (hfg.const_mul _), integral_const_mul, integral_const_mul] at hnn
    linarith
  have hG_nn : 0 ≤ G := integral_nonneg hab fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hG_nn with hG0 | hG_pos
  · rw [← hG0, mul_zero]; by_contra hM_pos
    have hM_ne : M ≠ 0 := fun h0 ↦ hM_pos (by simp [h0])
    have hq := hquad ((F + 1) / (2 * M))
    rw [← hG0, mul_zero, add_zero,
      show 2 * ((F + 1) / (2 * M)) * M = F + 1 by field_simp [hM_ne]] at hq
    linarith
  · have hmul := mul_nonneg (hquad (M / G)) hG_pos.le
    have hsimp : (F - 2 * (M / G) * M + (M / G) ^ 2 * G) * G = F * G - M ^ 2 := by
      field_simp [hG_pos.ne']; ring
    linarith

/-- **Sharp periodic zero-mean `L^∞–L²` Sobolev inequality.** For `T > 0` and any `C¹` `T`-periodic
function `x : ℝ → ℝ`,
`(x t - (1 / T) * ∫ s in 0..T, x s) ^ 2 ≤ (T / 12) * ∫ s in 0..T, deriv x s ^ 2`. -/
theorem sq_sub_mean_le_div_twelve_mul_integral_deriv_sq {T : ℝ} (hT : 0 < T) {x : ℝ → ℝ}
    (hx : ContDiff ℝ 1 x) (hper : Function.Periodic x T) (t : ℝ) :
    (x t - (1 / T) * ∫ s in 0..T, x s) ^ 2 ≤ (T / 12) * ∫ s in 0..T, deriv x s ^ 2 := by
  have hx_cont : Continuous x := hx.continuous
  have hdx_cont : Continuous (deriv x) := hx.continuous_deriv le_rfl
  let ker : ℝ → ℝ := fun s ↦ s - t - T / 2
  have hker_cont : Continuous ker := by fun_prop
  have hprod_cont : Continuous (fun s ↦ ker s * deriv x s) := hker_cont.mul hdx_cont
  have hftc : ∫ s in t..(t + T), (x s + ker s * deriv x s) = T * x t := by
    have hd : ∀ s ∈ uIcc t (t + T), HasDerivAt (fun u ↦ ker u * x u)
        (x s + ker s * deriv x s) s := fun s _ ↦
      ((((hasDerivAt_id s).sub_const t).sub_const (T / 2)).mul
        (hx.differentiable one_ne_zero s).hasDerivAt).congr_deriv (by dsimp [ker]; ring)
    rw [integral_eq_sub_of_hasDerivAt hd ((hx_cont.add hprod_cont).intervalIntegrable _ _), hper t]
    dsimp [ker]; ring
  have hsplit : ∫ s in t..(t + T), (x s + ker s * deriv x s) =
      (∫ s in 0..T, x s) + ∫ s in t..(t + T), ker s * deriv x s := by
    rw [integral_add (hx_cont.intervalIntegrable _ _) (hprod_cont.intervalIntegrable _ _),
      hper.intervalIntegral_add_eq t 0, zero_add]
  have hibp : ∫ s in t..(t + T), ker s * deriv x s = T * (x t - (1 / T) * ∫ s in 0..T, x s) := by
    have hmul : T * (x t - (1 / T) * ∫ s in 0..T, x s) = T * x t - ∫ s in 0..T, x s := by
      field_simp [hT.ne']
    linarith
  have hker_sq : ∫ s in t..(t + T), ker s ^ 2 = T ^ 3 / 12 := by
    have hd : ∀ s ∈ uIcc t (t + T), HasDerivAt (fun u ↦ ker u ^ 3 / 3) (ker s ^ 2) s := fun s _ ↦
      (((((hasDerivAt_id s).sub_const t).sub_const (T / 2)).pow 3).div_const 3).congr_deriv
        (by dsimp [ker]; ring)
    rw [integral_eq_sub_of_hasDerivAt hd
      ((Continuous.pow hker_cont 2).intervalIntegrable _ _)]
    dsimp [ker]; ring
  have hdx_per : ∫ s in t..(t + T), deriv x s ^ 2 = ∫ s in 0..T, deriv x s ^ 2 := by
    have hp : Function.Periodic (fun s ↦ deriv x s ^ 2) T :=
      fun s ↦ by simp [periodic_deriv hper s]
    simpa only [zero_add] using hp.intervalIntegral_add_eq t 0
  have hcs := sq_intervalIntegral_mul_le (a := t) (b := t + T) (by linarith)
    hker_cont.continuousOn hdx_cont.continuousOn
  rw [hibp, hker_sq, hdx_per, mul_pow,
    show T ^ 3 / 12 * ∫ s in 0..T, deriv x s ^ 2 =
      T ^ 2 * ((T / 12) * ∫ s in 0..T, deriv x s ^ 2) by ring] at hcs
  exact le_of_mul_le_mul_left hcs (sq_pos_of_pos hT)

end PeriodicSobolev

/-! ### 3. Zhukovskii's Elliptic Stability Criterion -/

section Zhukovskii

/-- **Sturm–Picone half-wave zero-separation obstruction.** If `Q` is continuous on `ℝ` and `z` is
a nonzero classical solution of `z'' + Q z = 0` vanishing at `u₀ < u₁`, then `Q` cannot satisfy
`Q(t) < (π / (u₁ - u₀)) ^ 2` throughout `[u₀, u₁]`. -/
theorem not_exists_zeros_of_isCanonicalHillSol_lt_pi_div_sq {Q z : ℝ → ℝ} {u₀ u₁ : ℝ}
    (hu : u₀ < u₁) (hQ : Continuous Q) (hz : IsCanonicalHillSol Q z) (hz_ne : z ≠ 0)
    (hz₀ : z u₀ = 0) (hz₁ : z u₁ = 0)
    (hlt : ∀ t ∈ Icc u₀ u₁, Q t < (Real.pi / (u₁ - u₀)) ^ 2) : False := by
  have hlen : 0 < u₁ - u₀ := sub_pos.2 hu
  set freq := Real.pi / (u₁ - u₀)
  have hfreq_pos : 0 < freq := div_pos Real.pi_pos hlen
  have hz_nontriv : ∃ t₀ ∈ Icc u₀ u₁, z t₀ ≠ 0 := by
    by_contra hall; push Not at hall
    let m := (u₀ + u₁) / 2
    have hm_ioo : m ∈ Ioo u₀ u₁ := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hev : z =ᶠ[𝓝 m] fun _ ↦ (0 : ℝ) :=
      eventually_of_mem (Icc_mem_nhds hm_ioo.1 hm_ioo.2) fun s hs ↦ hall s hs
    exact hz_ne (hz.eq_zero_of_eq_zero hQ (hall m (Ioo_subset_Icc_self hm_ioo))
      (by rw [hev.deriv_eq, deriv_const]))
  obtain ⟨t₀, ht₀, hzt₀⟩ := hz_nontriv
  let v : ℝ → ℝ := fun t ↦ Real.sin (freq * (t - u₀))
  let v₁ : ℝ → ℝ := fun t ↦ freq * Real.cos (freq * (t - u₀))
  have hv_sol :
      _root_.ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ freq ^ 2) v v₁ (Icc u₀ u₁) :=
    _root_.ODE.isSturmLiouvilleSolOn_iff.2 fun t _ ↦ by
      have hlin : HasDerivAt (fun s ↦ freq * (s - u₀)) freq t := by
        simpa using ((hasDerivAt_id t).sub_const u₀).const_mul freq
      exact ⟨zero_lt_one,
        ((Real.hasDerivAt_sin _).comp t hlin).hasDerivWithinAt.congr_deriv (by dsimp [v₁]; ring),
        (((Real.hasDerivAt_cos _).comp t hlin).const_mul freq).hasDerivWithinAt.congr_deriv
          (by dsimp [v]; ring)⟩
  obtain ⟨t, ht, hvt⟩ := _root_.ODE.exists_mem_Ioo_eq_zero_of_lt_q hu continuousOn_const
    hQ.continuousOn continuousOn_const continuousOn_const (fun _ _ ↦ le_rfl)
    (fun s hs ↦ (hlt s hs).le) (isSturmLiouvilleSolOn_of_isCanonicalHillSol hz (Icc u₀ u₁)) hv_sol
    hz₀ hz₁ ⟨t₀, ht₀, hlt t₀ ht₀, hzt₀⟩
  have harg_lt : freq * (t - u₀) < Real.pi :=
    (mul_lt_mul_of_pos_left (sub_lt_sub_right ht.2 u₀) hfreq_pos).trans_eq
      (div_mul_cancel₀ Real.pi hlen.ne')
  exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos hfreq_pos (sub_pos.2 ht.1)) harg_lt).ne' hvt

private lemma riccati_integral_eq_zero {T μ : ℝ} {Q z : ℝ → ℝ} (hQ_cont : Continuous Q)
    (hz_sol : IsCanonicalHillSol Q z) (hμ_ne : μ ≠ 0) (hz_no_zero : ∀ t, z t ≠ 0)
    (hz_twist : ∀ t, z (t + T) = μ * z t) (hdz_twist : ∀ t, deriv z (t + T) = μ * deriv z t)
    (t₀ : ℝ) : ∫ t in t₀..(t₀ + T), (Q t + (deriv z t / z t) ^ 2) = 0 := by
  let r : ℝ → ℝ := fun t ↦ deriv z t / z t
  have hr_cont : Continuous r :=
    (hz_sol.1.continuous_deriv (by decide)).div hz_sol.1.continuous hz_no_zero
  have hr_deriv : ∀ t, HasDerivAt r (-Q t - r t ^ 2) t := fun t ↦ by
    refine ((contDiff_two_deriv_hasDerivAt hz_sol.1 t).div
      (contDiff_two_hasDerivAt hz_sol.1 t) (hz_no_zero t)).congr_deriv ?_
    rw [hz_sol.deriv_deriv_eq t]; dsimp [r]; field_simp [hz_no_zero t]
  have hr_per : r (t₀ + T) = r t₀ := by
    dsimp [r]; rw [hdz_twist t₀, hz_twist t₀, mul_div_mul_left _ _ hμ_ne]
  have hftc : ∫ t in t₀..(t₀ + T), (-Q t - r t ^ 2) = 0 := by
    rw [integral_eq_sub_of_hasDerivAt (fun t _ ↦ hr_deriv t)
      ((hQ_cont.neg.sub (hr_cont.pow 2)).intervalIntegrable _ _), hr_per, sub_self]
  have hneg : ∫ t in t₀..(t₀ + T), (-Q t - r t ^ 2) = -∫ t in t₀..(t₀ + T), (Q t + r t ^ 2) := by
    rw [← integral_neg]; exact integral_congr fun _ _ ↦ by ring
  linarith

/-- **Zhukovskii's elliptic stability criterion (discriminant form).** For `T > 0` and a continuous
`T`-periodic potential `Q` satisfying `0 < Q(t) < (π / T) ^ 2`, `|Δ(Q)| < 2`. -/
theorem abs_hillDiscriminant_lt_two_of_pinching {T : ℝ} (hT : 0 < T) {Q : ℝ → ℝ}
    (hQ_cont : Continuous Q) (hQ_per : Function.Periodic Q T)
    (hQ : ∀ t, 0 < Q t ∧ Q t < (Real.pi / T) ^ 2) :
    |TauCeti.hillDiscriminant (Matrix.hillCompanionMatrix Q) T| < 2 := by
  let A := Matrix.hillCompanionMatrix Q
  have hA_cont := Matrix.continuous_hillCompanionMatrix hQ_cont
  have hA_per := Matrix.periodic_hillCompanionMatrix hQ_per
  have hA_tr : ∫ s in 0..T, (A s).trace = 0 := by simp [A]
  set Δ := TauCeti.hillDiscriminant A T
  by_contra hge; push Not at hge
  obtain ⟨μ, hμ_ne, x, hx_ne, hx_deriv, hx_twist⟩ :
      ∃ μ : ℝ, μ ≠ 0 ∧ ∃ x : ℝ → Fin 2 → ℝ, x ≠ 0 ∧
        (∀ t, HasDerivAt x (A t *ᵥ x t) t) ∧ ∀ t, x (t + T) = μ • x t := by
    rcases eq_or_lt_of_le hge with heq | hgt
    · rcases eq_or_eq_neg_of_abs_eq heq.symm with h2 | hm2
      · obtain ⟨x, hx_ne, hx_deriv, hx_per⟩ :=
          (TauCeti.hillDiscriminant_eq_two_iff hA_cont hA_per hA_tr).1 h2
        exact ⟨1, one_ne_zero, x, hx_ne, hx_deriv,
          fun t ↦ (hx_per t).trans (one_smul ℝ (x t)).symm⟩
      · obtain ⟨x, hx_ne, hx_deriv, hx_anti⟩ :=
          (TauCeti.hillDiscriminant_eq_neg_two_iff hA_cont hA_per hA_tr).1 hm2
        exact ⟨-1, by norm_num, x, hx_ne, hx_deriv,
          fun t ↦ by rw [neg_one_smul]; exact hx_anti t⟩
    · obtain ⟨_, hv_p, hv_m, hgt_p, hlt_m⟩ :=
        TauCeti.exists_eigenvalues_of_two_lt_abs_hillDiscriminant hA_cont hA_tr hgt
      rcases lt_abs.1 hgt with hpos | hneg
      · set μ := (Δ + Real.sqrt (Δ ^ 2 - 4)) / 2
        have hμ_gt : 1 < |μ| := (hgt_p hpos).left
        obtain ⟨x, hx_ne, hx_deriv, hx_twist⟩ :=
          (TauCeti.exists_ne_zero_hasDerivAt_mulVec_and_add_eq_smul_iff hA_cont hA_per μ).2 hv_p
        exact ⟨μ, fun h0 ↦ by rw [h0, abs_zero] at hμ_gt; linarith,
          x, hx_ne, hx_deriv, hx_twist⟩
      · set μ := (Δ - Real.sqrt (Δ ^ 2 - 4)) / 2
        have hμ_gt : 1 < |μ| := (hlt_m (by linarith)).left
        obtain ⟨x, hx_ne, hx_deriv, hx_twist⟩ :=
          (TauCeti.exists_ne_zero_hasDerivAt_mulVec_and_add_eq_smul_iff hA_cont hA_per μ).2 hv_m
        exact ⟨μ, fun h0 ↦ by rw [h0, abs_zero] at hμ_gt; linarith,
          x, hx_ne, hx_deriv, hx_twist⟩
  obtain ⟨hz_sol, hdz_eq⟩ := isCanonicalHillSol_of_hasDerivAt_hillCompanionMatrix hQ_cont hx_deriv
  let z : ℝ → ℝ := fun t ↦ x t 0
  have hz_ne : z ≠ 0 := fun hz0 ↦ hx_ne <| funext fun t ↦ funext fun i ↦ by
    fin_cases i
    · exact congrFun hz0 t
    · change x t 1 = 0
      rw [← hdz_eq t, show (fun s ↦ x s 0) = fun _ ↦ (0 : ℝ) from hz0, deriv_const]
  have hz_twist : ∀ t, z (t + T) = μ * z t := fun t ↦ by simpa [z] using congrFun (hx_twist t) 0
  have hdz_twist : ∀ t, deriv z (t + T) = μ * deriv z t := fun t ↦ by
    rw [hdz_eq (t + T), hdz_eq t]; simpa using congrFun (hx_twist t) 1
  by_cases hex_zero : ∃ t₀, z t₀ = 0
  · obtain ⟨t₀, hzt₀⟩ := hex_zero
    have hzt₁ : z (t₀ + T) = 0 := by rw [hz_twist t₀, hzt₀, mul_zero]
    exact not_exists_zeros_of_isCanonicalHillSol_lt_pi_div_sq (u₀ := t₀) (u₁ := t₀ + T)
      (by linarith) hQ_cont hz_sol hz_ne hzt₀ hzt₁
      fun t _ ↦ by simpa only [add_sub_cancel_left] using (hQ t).2
  · push Not at hex_zero
    have hint0 := riccati_integral_eq_zero hQ_cont hz_sol hμ_ne hex_zero hz_twist hdz_twist 0
    rw [zero_add] at hint0
    have hr_cont : Continuous (fun t ↦ Q t + (deriv z t / z t) ^ 2) := hQ_cont.add
      (((hz_sol.1.continuous_deriv (by decide)).div hz_sol.1.continuous hex_zero).pow 2)
    have hpos := intervalIntegral_pos_of_pos (hr_cont.intervalIntegrable 0 T)
      (fun t ↦ add_pos_of_pos_of_nonneg (hQ t).1 (sq_nonneg _)) hT
    dsimp only [z] at hint0 hpos; linarith

/-- **Zhukovskii's uniform linear-norm stability theorem.** -/
theorem exists_pos_forall_abs_le_of_canonicalHill_pinching {T : ℝ} (hT : 0 < T) {Q : ℝ → ℝ}
    (hQ_cont : Continuous Q) (hQ_per : Function.Periodic Q T)
    (hQ : ∀ t, 0 < Q t ∧ Q t < (Real.pi / T) ^ 2) :
    ∃ C > 0, ∀ z : ℝ → ℝ, IsCanonicalHillSol Q z →
      ∀ t : ℝ, max |z t| |deriv z t| ≤ C * max |z 0| |deriv z 0| := by
  obtain ⟨C, hC_pos, hC⟩ := TauCeti.exists_pos_forall_norm_le_of_abs_hillDiscriminant_lt_two
    (Matrix.continuous_hillCompanionMatrix hQ_cont) hT
    (Matrix.periodic_hillCompanionMatrix hQ_per) (by simp)
    (abs_hillDiscriminant_lt_two_of_pinching hT hQ_cont hQ_per hQ)
  have hnorm (z : ℝ → ℝ) (t : ℝ) : ‖hillStateVec z t‖ = max |z t| |deriv z t| := by
    rw [Pi.norm_def]; simp [Fin.univ_succ, hillStateVec_def]
  exact ⟨C, hC_pos, fun z hz t ↦ by simpa only [hnorm] using hC _ hz.hasDerivAt_hillStateVec t⟩

/-- **Zhukovskii's global boundedness criterion.** -/
theorem exists_bound_of_canonicalHill_pinching {T : ℝ} (hT : 0 < T) {Q : ℝ → ℝ}
    (hQ_cont : Continuous Q) (hQ_per : Function.Periodic Q T)
    (hQ : ∀ t, 0 < Q t ∧ Q t < (Real.pi / T) ^ 2) {z : ℝ → ℝ} (hz : IsCanonicalHillSol Q z) :
    ∃ M ≥ 0, ∀ t : ℝ, |z t| ≤ M ∧ |deriv z t| ≤ M := by
  obtain ⟨C, hC_pos, hC⟩ := exists_pos_forall_abs_le_of_canonicalHill_pinching hT hQ_cont hQ_per hQ
  exact ⟨C * max |z 0| |deriv z 0|, by positivity, fun t ↦
    ⟨(le_max_left _ _).trans (hC z hz t), (le_max_right _ _).trans (hC z hz t)⟩⟩

end Zhukovskii

/-! ### 4. Non-Resonance Criteria for the Damped Hill Equation -/

section NonResonance

/-- **Non-resonance of the damped Hill equation.** For `T > 0`, continuous `a`, `C¹` `T`-periodic
`b`, `0 ≤ 4 a(t) - b(t)² - 2 b'(t) < 4 (π / T)²`, and `∫₀ᵀ b ≠ 0`, the damped Hill equation
admits no nonzero `T`-periodic classical solution. -/
theorem not_exists_periodic_isDampedHillSol {T : ℝ} (hT : 0 < T) {a b : ℝ → ℝ}
    (ha : Continuous a) (hb : ContDiff ℝ 1 b) (hb_per : Function.Periodic b T)
    (hpinch : ∀ t, 0 ≤ 4 * a t - b t ^ 2 - 2 * deriv b t ∧
      4 * a t - b t ^ 2 - 2 * deriv b t < 4 * (Real.pi / T) ^ 2)
    (hmean : ∫ t in 0..T, b t ≠ 0) :
    ¬ ∃ y, y ≠ 0 ∧ Function.Periodic y T ∧ IsDampedHillSol a b y := by
  rintro ⟨y, hy_ne, hy_per, hy_sol⟩
  let Q := canonicalHillPotential a b
  have hQ_cont : Continuous Q := continuous_canonicalHillPotential ha hb
  have hQ_bounds : ∀ t, 0 ≤ Q t ∧ Q t < (Real.pi / T) ^ 2 := fun t ↦ by
    have h4 : 4 * Q t = 4 * a t - b t ^ 2 - 2 * deriv b t := by
      dsimp only [Q]; rw [canonicalHillPotential_apply]; ring
    exact ⟨by linarith [(hpinch t).1], by linarith [(hpinch t).2]⟩
  let z := liouvilleHillTransform b y
  have hz_sol : IsCanonicalHillSol Q z :=
    (isDampedHillSol_iff_isCanonicalHillSol_liouvilleHillTransform hb).1 hy_sol
  have hz_ne : z ≠ 0 := fun hz0 ↦ hy_ne <| funext fun t ↦
    liouvilleHillTransform_eq_zero_iff.1 (congrFun hz0 t)
  set ν := Real.exp ((1 / 2) * ∫ s in 0..T, b s)
  have hν_pos : 0 < ν := Real.exp_pos _
  have hν_ne_one : ν ≠ 1 := by
    rw [ne_eq, Real.exp_eq_one_iff]
    exact mul_ne_zero (by norm_num) hmean
  have hz_twist : ∀ t, z (t + T) = ν * z t := fun t ↦ by
    dsimp [z]; rw [liouvilleHillTransform_apply, liouvilleHillTransform_apply, hy_per t,
      liouvilleMultiplier_add_period hb_per hb.continuous t]; ring
  have hdz_twist : ∀ t, deriv z (t + T) = ν * deriv z t := fun t ↦ by
    have hd := congrArg (fun f ↦ deriv f t) (funext hz_twist)
    rwa [deriv_comp_add_const, deriv_const_mul _ (hz_sol.1.differentiable (by decide) t)] at hd
  by_cases hex_zero : ∃ t₀, z t₀ = 0
  · obtain ⟨t₀, hzt₀⟩ := hex_zero
    have hzt₁ : z (t₀ + T) = 0 := by rw [hz_twist t₀, hzt₀, mul_zero]
    exact not_exists_zeros_of_isCanonicalHillSol_lt_pi_div_sq (u₀ := t₀) (u₁ := t₀ + T)
      (by linarith) hQ_cont hz_sol hz_ne hzt₀ hzt₁
      fun t _ ↦ by simpa only [add_sub_cancel_left] using (hQ_bounds t).2
  · push Not at hex_zero
    have hdz_cont : Continuous (deriv z) := hz_sol.1.continuous_deriv (by decide)
    have hr_cont : Continuous (fun t ↦ deriv z t / z t) := hdz_cont.div hz_sol.1.continuous hex_zero
    have hsum_cont : Continuous (fun t ↦ Q t + (deriv z t / z t) ^ 2) := hQ_cont.add (hr_cont.pow 2)
    have hdz_zero : ∀ t, deriv z t = 0 := fun t₀ ↦ by
      by_contra hdz_ne
      have hrt₀ : deriv z t₀ / z t₀ ≠ 0 := div_ne_zero hdz_ne (hex_zero t₀)
      have hint0 := riccati_integral_eq_zero hQ_cont hz_sol hν_pos.ne' hex_zero hz_twist
        hdz_twist t₀
      have hpos := integral_pos (a := t₀) (b := t₀ + T) (by linarith) hsum_cont.continuousOn
        (fun t _ ↦ add_nonneg (hQ_bounds t).1 (sq_nonneg _))
        ⟨t₀, ⟨le_rfl, by linarith⟩,
          add_pos_of_nonneg_of_pos (hQ_bounds t₀).1 (sq_pos_of_ne_zero hrt₀)⟩
      linarith
    have hz_const : z T = z 0 := by
      have hdiff := integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ contDiff_two_hasDerivAt hz_sol.1 t) (hdz_cont.intervalIntegrable 0 T)
      simp only [hdz_zero, integral_zero] at hdiff; linarith
    have hzT : z T = ν * z 0 := by simpa only [zero_add] using hz_twist 0
    exact hν_ne_one (mul_right_cancel₀ (hex_zero 0) (by linarith))

private lemma periodic_apply_fract {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf : Function.Periodic f T)
    (t : ℝ) : f (t - ⌊t / T⌋ * T) = f t ∧ t - ⌊t / T⌋ * T ∈ Icc 0 T :=
  ⟨hf.sub_int_mul_eq ⌊t / T⌋,
    by have h := mul_le_mul_of_nonneg_right (Int.floor_le (t / T)) hT.le
       rw [div_mul_cancel₀ t hT.ne'] at h; linarith,
    by have h := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / T)) hT
       rw [div_mul_cancel₀ t hT.ne'] at h; linarith⟩

private lemma exists_neg_of_periodic_pos_a {T : ℝ} (hT : 0 < T) {a b y : ℝ → ℝ}
    (ha : Continuous a) (hb : ContDiff ℝ 1 b) (ha_pos : ∀ t, 0 < a t) (hy_ne : y ≠ 0)
    (hy_per : Function.Periodic y T) (hy_sol : IsDampedHillSol a b y) : ∃ t, y t < 0 := by
  obtain ⟨t_min, _, hmin_icc⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 hT.le⟩ hy_sol.1.continuous.continuousOn
  have hmin_all : ∀ t, y t_min ≤ y t := fun t ↦
    (periodic_apply_fract hT hy_per t).1 ▸ hmin_icc (periodic_apply_fract hT hy_per t).2
  obtain ⟨hdy_min, hddy_min⟩ := _root_.ODE.deriv_eq_zero_and_deriv2_nonneg_of_isLocalMin
    (Eventually.of_forall hmin_all)
    (Eventually.of_forall fun t ↦ contDiff_two_hasDerivAt hy_sol.1 t)
    (contDiff_two_deriv_hasDerivAt hy_sol.1 t_min)
  have hode := hy_sol.2 t_min; rw [hdy_min, mul_zero, add_zero] at hode
  exact ⟨t_min, lt_of_le_of_ne (nonpos_of_mul_nonpos_right (by linarith) (ha_pos t_min))
    fun hy0 ↦ hy_ne (hy_sol.eq_zero_of_eq_zero ha hb hy0 hdy_min)⟩

/-- **Positive-restoring damped Hill non-resonance up to `4 (π / T) ^ 2`.** -/
theorem not_exists_periodic_isDampedHillSol_of_pos_a_lt_four_pi_div_sq {T : ℝ} (hT : 0 < T)
    {a b : ℝ → ℝ} (ha : Continuous a) (hb : ContDiff ℝ 1 b) (ha_pos : ∀ t, 0 < a t)
    (hQ : ∀ t, canonicalHillPotential a b t < 4 * (Real.pi / T) ^ 2) :
    ¬ ∃ y, y ≠ 0 ∧ Function.Periodic y T ∧ IsDampedHillSol a b y := by
  rintro ⟨y, hy_ne, hy_per, hy_sol⟩
  obtain ⟨t_min, hy_min_neg⟩ :=
    exists_neg_of_periodic_pos_a hT ha hb ha_pos hy_ne hy_per hy_sol
  obtain ⟨t_max, hy_max_neg⟩ := exists_neg_of_periodic_pos_a hT ha hb ha_pos
    (fun hneg ↦ hy_ne (funext fun t ↦ neg_eq_zero.1 (congrFun hneg t)))
    (fun t ↦ by simp [hy_per t]) hy_sol.neg
  have hy_max_pos : 0 < y t_max := by change -y t_max < 0 at hy_max_neg; linarith
  let k : ℤ := ⌊(t_max - t_min) / T⌋
  let s_pos : ℝ := t_max - k * T
  have hs_pos_pos : 0 < y s_pos := (hy_per.sub_int_mul_eq k).symm ▸ hy_max_pos
  have hs_pos_ge : t_min ≤ s_pos := by
    have hle := mul_le_mul_of_nonneg_right (Int.floor_le ((t_max - t_min) / T)) hT.le
    rw [div_mul_cancel₀ _ hT.ne'] at hle; dsimp [s_pos]; linarith
  have hs_pos_lt : s_pos < t_min + T := by
    have hlt := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((t_max - t_min) / T)) hT
    rw [div_mul_cancel₀ _ hT.ne'] at hlt; dsimp [s_pos]; linarith
  have hy_cont : Continuous y := hy_sol.1.continuous
  obtain ⟨t₀, ht₀_mem, hyt₀⟩ := intermediate_value_Icc hs_pos_ge hy_cont.continuousOn
    ⟨hy_min_neg.le, hs_pos_pos.le⟩
  obtain ⟨t₁, ht₁_mem, hyt₁⟩ := intermediate_value_Icc' hs_pos_lt.le hy_cont.continuousOn
    ⟨by rw [hy_per t_min]; exact hy_min_neg.le, hs_pos_pos.le⟩
  have ht₀_lt_s : t₀ < s_pos := lt_of_le_of_ne ht₀_mem.2 fun h ↦ by rw [h] at hyt₀; linarith
  have hs_lt_t₁ : s_pos < t₁ := lt_of_le_of_ne ht₁_mem.1 fun h ↦ by rw [← h] at hyt₁; linarith
  have ht₀_gt_min : t_min < t₀ := lt_of_le_of_ne ht₀_mem.1 fun h ↦ by rw [← h] at hyt₀; linarith
  have ht₁_lt_minT : t₁ < t_min + T :=
    lt_of_le_of_ne ht₁_mem.2 fun h ↦ by rw [h, hy_per t_min] at hyt₁; linarith
  obtain ⟨u₀, u₁, hu_lt, hu_len, hyu₀, hyu₁⟩ :
      ∃ u₀ u₁ : ℝ, u₀ < u₁ ∧ u₁ - u₀ ≤ T / 2 ∧ y u₀ = 0 ∧ y u₁ = 0 := by
    by_cases hhalf : t₁ - t₀ ≤ T / 2
    · exact ⟨t₀, t₁, ht₀_lt_s.trans hs_lt_t₁, hhalf, hyt₀, hyt₁⟩
    · exact ⟨t₁, t₀ + T, by linarith, by linarith, hyt₁, by rw [hy_per t₀, hyt₀]⟩
  have hpi_le : 4 * (Real.pi / T) ^ 2 ≤ (Real.pi / (u₁ - u₀)) ^ 2 := by
    have hlin : 2 * (Real.pi / T) ≤ Real.pi / (u₁ - u₀) := by
      rw [show 2 * (Real.pi / T) = Real.pi / (T / 2) by ring]
      exact div_le_div_of_nonneg_left Real.pi_pos.le (sub_pos.2 hu_lt) hu_len
    calc 4 * (Real.pi / T) ^ 2 = (2 * (Real.pi / T)) ^ 2 := by ring
      _ ≤ (Real.pi / (u₁ - u₀)) ^ 2 := pow_le_pow_left₀ (by positivity) hlin 2
  exact not_exists_zeros_of_isCanonicalHillSol_lt_pi_div_sq hu_lt
    (continuous_canonicalHillPotential ha hb)
    ((isDampedHillSol_iff_isCanonicalHillSol_liouvilleHillTransform hb).1 hy_sol)
    (fun hz0 ↦ hy_ne <| funext fun t ↦ liouvilleHillTransform_eq_zero_iff.1 (congrFun hz0 t))
    (liouvilleHillTransform_eq_zero_iff.2 hyu₀) (liouvilleHillTransform_eq_zero_iff.2 hyu₁)
    fun t _ ↦ (hQ t).trans_le hpi_le

private lemma integral_sub_mid_mul_le {T lo hi : ℝ} (hT : 0 ≤ T) {f u v : ℝ → ℝ}
    (hf : Continuous f) (hu : Continuous u) (hv : Continuous v)
    (hbounds : ∀ t ∈ Icc 0 T, lo ≤ f t ∧ f t ≤ hi) :
    ∫ t in 0..T, ((lo + hi) / 2 - f t) * u t * v t ≤
      ((hi - lo) / 2) * ∫ t in 0..T, |u t| * |v t| := by
  rw [← integral_const_mul]
  refine integral_mono_on hT (cont_int (by fun_prop) _ _) (cont_int (by fun_prop) _ _)
    fun t ht ↦ ?_
  have habs : |(lo + hi) / 2 - f t| ≤ (hi - lo) / 2 :=
    abs_le.2 ⟨by linarith [(hbounds t ht).2], by linarith [(hbounds t ht).1]⟩
  calc ((lo + hi) / 2 - f t) * u t * v t ≤ |((lo + hi) / 2 - f t) * u t * v t| := le_abs_self _
    _ = |(lo + hi) / 2 - f t| * (|u t| * |v t|) := by rw [abs_mul, abs_mul]; ring
    _ ≤ ((hi - lo) / 2) * (|u t| * |v t|) := mul_le_mul_of_nonneg_right habs (by positivity)

/-- **Midpoint-centered `L²` energy non-resonance criterion for the damped Hill equation.** -/
theorem not_exists_periodic_isDampedHillSol_of_energy_bounds {T a_min a_max b_min b_max : ℝ}
    (hT : 0 < T) {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) (hb_pos : 0 < b_min)
    (ha_bounds : ∀ t ∈ Icc 0 T, a_min ≤ a t ∧ a t ≤ a_max)
    (hb_bounds : ∀ t ∈ Icc 0 T, b_min ≤ b t ∧ b t ≤ b_max)
    (henergy : ((a_max - a_min) / (2 * b_min)) ^ 2 +
      ((b_max - b_min) / 2) * ((a_max - a_min) / (2 * b_min)) < a_min) :
    ¬ ∃ y, y ≠ 0 ∧ Function.Periodic y T ∧ IsDampedHillSol a b y := by
  rintro ⟨y, hy_ne, hy_per, hy_sol⟩
  have hy_cont : Continuous y := hy_sol.1.continuous
  have hdy_cont : Continuous (deriv y) := hy_sol.1.continuous_deriv (by decide)
  have hddy_cont : Continuous (deriv (deriv y)) :=
    (contDiff_succ_iff_deriv (n := 1) |>.1 hy_sol.1).2.2.continuous_deriv le_rfl
  set Y := ∫ t in 0..T, y t ^ 2; set D := ∫ t in 0..T, deriv y t ^ 2
  have hY_pos : 0 < Y := by
    obtain ⟨t₀, ht₀⟩ := Function.ne_iff.1 hy_ne
    obtain ⟨heq, hmem⟩ := periodic_apply_fract hT hy_per t₀
    exact integral_pos hT (hy_cont.pow 2).continuousOn (fun _ _ ↦ sq_nonneg _)
      ⟨t₀ - ⌊t₀ / T⌋ * T, hmem, sq_pos_of_ne_zero (heq.trans_ne ht₀)⟩
  have hD_nn : 0 ≤ D := integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  have hyT : y T = y 0 := by simpa only [zero_add] using hy_per 0
  have hdyT : deriv y T = deriv y 0 := by
    simpa only [zero_add] using periodic_deriv hy_per 0
  have hint_yy' : ∫ t in 0..T, y t * deriv y t = 0 := by
    have hd : ∀ t ∈ uIcc 0 T, HasDerivAt (fun s ↦ y s ^ 2 / 2) (y t * deriv y t) t := fun t _ ↦
      (((contDiff_two_hasDerivAt hy_sol.1 t).pow 2).div_const 2).congr_deriv (by ring)
    rw [integral_eq_sub_of_hasDerivAt hd (cont_int (by fun_prop) 0 T), hyT, sub_self]
  have hint_y''y' : ∫ t in 0..T, deriv (deriv y) t * deriv y t = 0 := by
    have hd : ∀ t ∈ uIcc 0 T, HasDerivAt (fun s ↦ deriv y s ^ 2 / 2)
        (deriv (deriv y) t * deriv y t) t := fun t _ ↦
      (((contDiff_two_deriv_hasDerivAt hy_sol.1 t).pow 2).div_const 2).congr_deriv (by ring)
    rw [integral_eq_sub_of_hasDerivAt hd (cont_int (by fun_prop) 0 T), hdyT, sub_self]
  have hint_y''y : ∫ t in 0..T, deriv (deriv y) t * y t = -D := by
    have hf1 := cont_int (f := fun s ↦ deriv (deriv y) s * y s) (by fun_prop) 0 T
    have hf2 := cont_int (f := fun s ↦ deriv y s ^ 2) (by fun_prop) 0 T
    have hd : ∀ t ∈ uIcc 0 T, HasDerivAt (fun s ↦ deriv y s * y s)
        (deriv (deriv y) t * y t + deriv y t ^ 2) t := fun t _ ↦
      ((contDiff_two_deriv_hasDerivAt hy_sol.1 t).mul
        (contDiff_two_hasDerivAt hy_sol.1 t)).congr_deriv (by ring)
    have htot := integral_eq_sub_of_hasDerivAt hd (hf1.add hf2)
    rw [hyT, hdyT, sub_self, integral_add hf1 hf2] at htot; dsimp [D]; linarith
  set A_rad := (a_max - a_min) / 2; set B_rad := (b_max - b_min) / 2
  set R := (a_max - a_min) / (2 * b_min)
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have hA_nn : 0 ≤ A_rad := by
    dsimp [A_rad]; linarith [(ha_bounds 0 h0_mem).1, (ha_bounds 0 h0_mem).2]
  have hB_nn : 0 ≤ B_rad := by
    dsimp [B_rad]; linarith [(hb_bounds 0 h0_mem).1, (hb_bounds 0 h0_mem).2]
  set M := ∫ t in 0..T, |y t| * |deriv y t|
  have hM_le : M ≤ Real.sqrt Y * Real.sqrt D := by
    have hcs := sq_intervalIntegral_mul_le hT.le hy_cont.abs.continuousOn hdy_cont.abs.continuousOn
    simp only [sq_abs] at hcs; exact Real.sqrt_mul hY_pos.le D ▸ Real.le_sqrt_of_sq_le hcs
  have hstep1 : b_min * D ≤ A_rad * M := by
    have h1 := cont_int (f := fun t ↦ -(deriv (deriv y) t * deriv y t)) (by fun_prop) 0 T
    have h2 := cont_int (f := fun t ↦ ((a_min + a_max) / 2) * (y t * deriv y t)) (by fun_prop) 0 T
    have h3 := cont_int (f := fun t ↦ ((a_min + a_max) / 2 - a t) * y t * deriv y t)
      (by fun_prop) 0 T
    have hint1 : ∫ t in 0..T, b t * deriv y t ^ 2 =
        ∫ t in 0..T, ((a_min + a_max) / 2 - a t) * y t * deriv y t := by
      rw [funext fun t ↦ (by linear_combination (deriv y t) * (hy_sol.2 t) :
          b t * deriv y t ^ 2 = -(deriv (deriv y) t * deriv y t) -
            ((a_min + a_max) / 2) * (y t * deriv y t) +
            ((a_min + a_max) / 2 - a t) * y t * deriv y t),
        integral_add (h1.sub h2) h3, integral_sub h1 h2, integral_neg, integral_const_mul,
        hint_y''y', hint_yy']; ring
    have hlow : b_min * D ≤ ∫ t in 0..T, b t * deriv y t ^ 2 := by
      rw [← integral_const_mul]
      exact integral_mono_on hT.le (cont_int (by fun_prop) 0 T) (cont_int (by fun_prop) 0 T)
        fun t ht ↦ mul_le_mul_of_nonneg_right (hb_bounds t ht).1 (sq_nonneg _)
    have hhigh := integral_sub_mid_mul_le hT.le ha hy_cont hdy_cont ha_bounds
    dsimp only [A_rad, M]; linarith
  have hsqrtD_le : Real.sqrt D ≤ R * Real.sqrt Y := by
    rcases eq_or_lt_of_le (Real.sqrt_nonneg D) with h0 | hpos
    · rw [← h0]
      exact mul_nonneg (div_nonneg (by dsimp [A_rad] at hA_nn; linarith) (by positivity))
        (Real.sqrt_nonneg Y)
    · have hprod : b_min * (Real.sqrt D * Real.sqrt D) ≤
          A_rad * (Real.sqrt Y * Real.sqrt D) := by
        rw [Real.mul_self_sqrt hD_nn]
        exact hstep1.trans (mul_le_mul_of_nonneg_left hM_le hA_nn)
      rw [show R * Real.sqrt Y = (A_rad * Real.sqrt Y) / b_min by
        dsimp [R, A_rad]; field_simp [hb_pos.ne']]
      exact (le_div_iff₀' hb_pos).2 (le_of_mul_le_mul_right (by linarith) hpos)
  have hD_le : D ≤ R ^ 2 * Y := by
    calc D = Real.sqrt D ^ 2 := (Real.sq_sqrt hD_nn).symm
      _ ≤ (R * Real.sqrt Y) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg D) hsqrtD_le 2
      _ = R ^ 2 * Y := by rw [mul_pow, Real.sq_sqrt hY_pos.le]
  have hstep2 : a_min * Y ≤ D + B_rad * M := by
    have h1 := cont_int (f := fun t ↦ -(deriv (deriv y) t * y t)) (by fun_prop) 0 T
    have h2 := cont_int (f := fun t ↦ ((b_min + b_max) / 2) * (y t * deriv y t))
      (by fun_prop) 0 T
    have h3 := cont_int (f := fun t ↦ ((b_min + b_max) / 2 - b t) * deriv y t * y t)
      (by fun_prop) 0 T
    have hint2 : ∫ t in 0..T, a t * y t ^ 2 =
        D + ∫ t in 0..T, ((b_min + b_max) / 2 - b t) * deriv y t * y t := by
      rw [funext fun t ↦ (by linear_combination (y t) * (hy_sol.2 t) :
          a t * y t ^ 2 = -(deriv (deriv y) t * y t) -
            ((b_min + b_max) / 2) * (y t * deriv y t) +
            ((b_min + b_max) / 2 - b t) * deriv y t * y t),
        integral_add (h1.sub h2) h3, integral_sub h1 h2, integral_neg, integral_const_mul,
        hint_y''y, hint_yy']; ring
    have hlow : a_min * Y ≤ ∫ t in 0..T, a t * y t ^ 2 := by
      rw [← integral_const_mul]
      exact integral_mono_on hT.le (cont_int (by fun_prop) 0 T) (cont_int (by fun_prop) 0 T)
        fun t ht ↦ mul_le_mul_of_nonneg_right (ha_bounds t ht).1 (sq_nonneg _)
    have hhigh := integral_sub_mid_mul_le hT.le hb hdy_cont hy_cont hb_bounds
    have hcomm : ∫ t in 0..T, |deriv y t| * |y t| = M :=
      integral_congr fun _ _ ↦ mul_comm _ _
    rw [hcomm] at hhigh; dsimp only [B_rad]; linarith
  have hBM_le : B_rad * M ≤ B_rad * R * Y := by
    calc B_rad * M ≤ B_rad * (Real.sqrt Y * Real.sqrt D) := mul_le_mul_of_nonneg_left hM_le hB_nn
      _ ≤ B_rad * (Real.sqrt Y * (R * Real.sqrt Y)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsqrtD_le (Real.sqrt_nonneg Y)) hB_nn
      _ = B_rad * R * (Real.sqrt Y * Real.sqrt Y) := by ring
      _ = B_rad * R * Y := by rw [Real.mul_self_sqrt hY_pos.le]
  linarith [le_of_mul_le_mul_right (by linarith : a_min * Y ≤ (R ^ 2 + B_rad * R) * Y) hY_pos]

end NonResonance

section Witnesses

-- Non-vacuity of `PaperLib.ODE.abs_hillDiscriminant_lt_two_of_pinching`.
example : ∃ (T : ℝ) (Q : ℝ → ℝ), 0 < T ∧ Continuous Q ∧ Function.Periodic Q T ∧
    (∀ t, 0 < Q t ∧ Q t < (Real.pi / T) ^ 2) ∧
    |TauCeti.hillDiscriminant (Matrix.hillCompanionMatrix Q) T| < 2 := by
  have hQ : ∀ t : ℝ, 0 < (fun _ : ℝ ↦ (1 : ℝ)) t ∧
      (fun _ : ℝ ↦ (1 : ℝ)) t < (Real.pi / 1) ^ 2 := fun _ ↦
    ⟨one_pos, by dsimp only; rw [div_one]; nlinarith [Real.pi_gt_three]⟩
  exact ⟨1, fun _ ↦ 1, one_pos, continuous_const, fun _ ↦ rfl, hQ,
    abs_hillDiscriminant_lt_two_of_pinching one_pos continuous_const (fun _ ↦ rfl) hQ⟩

-- Non-vacuity of `PaperLib.ODE.not_exists_periodic_isDampedHillSol`.
example : ∃ (T : ℝ) (a b : ℝ → ℝ), 0 < T ∧ Continuous a ∧ ContDiff ℝ 1 b ∧
    Function.Periodic b T ∧
    (∀ t, 0 ≤ 4 * a t - b t ^ 2 - 2 * deriv b t ∧
      4 * a t - b t ^ 2 - 2 * deriv b t < 4 * (Real.pi / T) ^ 2) ∧
    (∫ t in 0..T, b t) ≠ 0 ∧
    ¬ ∃ y, y ≠ 0 ∧ Function.Periodic y T ∧ IsDampedHillSol a b y := by
  have hpinch : ∀ t : ℝ,
      0 ≤ 4 * (fun _ : ℝ ↦ (1 : ℝ)) t - (fun _ : ℝ ↦ (1 : ℝ)) t ^ 2 -
        2 * deriv (fun _ : ℝ ↦ (1 : ℝ)) t ∧
      4 * (fun _ : ℝ ↦ (1 : ℝ)) t - (fun _ : ℝ ↦ (1 : ℝ)) t ^ 2 -
        2 * deriv (fun _ : ℝ ↦ (1 : ℝ)) t < 4 * (Real.pi / 1) ^ 2 := fun t ↦ by
    dsimp only; rw [deriv_const, div_one]
    exact ⟨by norm_num, by nlinarith [Real.pi_gt_three]⟩
  have hmean : (∫ _ in (0 : ℝ)..1, (1 : ℝ)) ≠ 0 := by
    rw [integral_const, smul_eq_mul, sub_zero, mul_one]
    exact one_ne_zero
  exact ⟨1, fun _ ↦ 1, fun _ ↦ 1, one_pos, continuous_const, contDiff_const, fun _ ↦ rfl,
    hpinch, hmean, not_exists_periodic_isDampedHillSol one_pos continuous_const contDiff_const
      (fun _ ↦ rfl) hpinch hmean⟩

-- Non-vacuity of `PaperLib.ODE.not_exists_periodic_isDampedHillSol_of_pos_a_lt_four_pi_div_sq`.
example : ∃ (T : ℝ) (a b : ℝ → ℝ), 0 < T ∧ Continuous a ∧ ContDiff ℝ 1 b ∧
    (∀ t, 0 < a t) ∧ (∀ t, canonicalHillPotential a b t < 4 * (Real.pi / T) ^ 2) ∧
    ¬ ∃ y, y ≠ 0 ∧ Function.Periodic y T ∧ IsDampedHillSol a b y := by
  have ha_pos : ∀ t : ℝ, 0 < (fun _ : ℝ ↦ (2 : ℝ)) t := fun _ ↦ zero_lt_two
  have hQ : ∀ t : ℝ, canonicalHillPotential (fun _ ↦ 2) (fun _ ↦ 1) t <
      4 * (Real.pi / 1) ^ 2 := fun t ↦ by
    rw [canonicalHillPotential_apply, deriv_const, div_one]
    nlinarith [Real.pi_gt_three]
  exact ⟨1, fun _ ↦ 2, fun _ ↦ 1, one_pos, continuous_const, contDiff_const, ha_pos, hQ,
    not_exists_periodic_isDampedHillSol_of_pos_a_lt_four_pi_div_sq one_pos continuous_const
      contDiff_const ha_pos hQ⟩

-- Non-vacuity of `PaperLib.ODE.not_exists_periodic_isDampedHillSol_of_energy_bounds`.
example : ∃ (T a_min a_max b_min b_max : ℝ) (a b : ℝ → ℝ),
    0 < T ∧ Continuous a ∧ Continuous b ∧ 0 < b_min ∧
    (∀ t ∈ Icc 0 T, a_min ≤ a t ∧ a t ≤ a_max) ∧
    (∀ t ∈ Icc 0 T, b_min ≤ b t ∧ b t ≤ b_max) ∧
    ((a_max - a_min) / (2 * b_min)) ^ 2 +
      ((b_max - b_min) / 2) * ((a_max - a_min) / (2 * b_min)) < a_min ∧
    ¬ ∃ y, y ≠ 0 ∧ Function.Periodic y T ∧ IsDampedHillSol a b y := by
  have ha_bounds : ∀ t ∈ Icc (0 : ℝ) 1, (2 : ℝ) ≤ (fun _ : ℝ ↦ (5 / 2 : ℝ)) t ∧
      (fun _ : ℝ ↦ (5 / 2 : ℝ)) t ≤ 3 := fun _ _ ↦ by
    dsimp only; exact ⟨by norm_num, by norm_num⟩
  have hb_bounds : ∀ t ∈ Icc (0 : ℝ) 1, (1 : ℝ) ≤ (fun _ : ℝ ↦ (3 / 2 : ℝ)) t ∧
      (fun _ : ℝ ↦ (3 / 2 : ℝ)) t ≤ 2 := fun _ _ ↦ by
    dsimp only; exact ⟨by norm_num, by norm_num⟩
  have henergy : (((3 : ℝ) - 2) / (2 * 1)) ^ 2 +
      ((2 - 1) / 2) * ((3 - 2) / (2 * 1)) < 2 := by norm_num
  exact ⟨1, 2, 3, 1, 2, fun _ ↦ 5 / 2, fun _ ↦ 3 / 2, one_pos, continuous_const,
    continuous_const, one_pos, ha_bounds, hb_bounds, henergy,
    not_exists_periodic_isDampedHillSol_of_energy_bounds one_pos continuous_const
      continuous_const one_pos ha_bounds hb_bounds henergy⟩

end Witnesses

end PaperLib.ODE
